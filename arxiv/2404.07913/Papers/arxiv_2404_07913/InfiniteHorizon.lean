module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07913.InfiniteHorizonDefs
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Optimization.Control.Controllability.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Infinite-Horizon $L^1$-Optimal Control for Spectrally Hyperbolic Systems

Formalization of Theorem 3, Corollary 2, Lemma 3, and Theorem 4 from Section 3
(`\section{Infinite Horizon}`, lines 403–464) of Andrei Agrachev and Bettina Kazandjian,
*Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`.

## Main declarations

- `Papers.«arxiv-2404.07913».isBounded_attainableSetInf_of_antiHurwitz`,
  `Papers.«arxiv-2404.07913».mem_attainableSetInf_iff_unstable`,
  `Papers.«arxiv-2404.07913».optCostInf_eq_unstable`: reduction of infinite-horizon stabilization
  to the unstable subspace $E^+$ for spectrally hyperbolic systems (`L1.tex:399–411`).
- `Papers.«arxiv-2404.07913».exists_optimalControlInf_of_isSpectrallyHyperbolic`,
  `Papers.«arxiv-2404.07913».ae_eq_of_isOptimalInf_of_isSpectrallyHyperbolic`: Theorem 3
  (`L1.tex:403–406`), existence, finite-time support, and a.e.-uniqueness of optimal controls.
- `Papers.«arxiv-2404.07913».continuousOn_optCostInf`: Corollary 2 (`L1.tex:442–443`), continuity
  of $\mu_\infty$ on $\mathcal{A}_\infty$ when $A$ is spectrally hyperbolic.
- `Papers.«arxiv-2404.07913».isBounded_adjoint_ball`: Lemma 3 (`L1.tex:456–458`), boundedness of
  costates with $\|B^{\mathsf{T}} e^{-\tau A^{\mathsf{T}}} \xi\| \le 1$ on $[0, s]$.
- `Papers.«arxiv-2404.07913».optimalInf_iff_normalPMP_of_antiHurwitz`,
  `Papers.«arxiv-2404.07913».optimalInf_iff_isNormalExtremal_of_antiHurwitz_of_eq_zero_gt`:
  Theorem 4 (`L1.tex:447–449`), Pontryagin maximum principle and transversality characterization
  when $E^+ = \mathbb{R}^n$.

## Source correspondence

Formalizes lines 403–464 of `L1.tex` (Theorem 3, Corollary 2,
Lemma 3, and Theorem 4).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise Topology

namespace Papers.arxiv_2404_07913

private lemma ici_zero_eq_icc_union_ioi {T : ℝ} (hT : 0 ≤ T) :
    Ici (0 : ℝ) = Icc 0 T ∪ Ioi T := by
  ext t
  exact ⟨fun ht ↦ by by_cases h : t ≤ T <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)],
    fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ hT.trans h.le)⟩

/-! ### Theorem 3, Attainable Set Characterization, and Corollary 2 (`L1.tex:403–445`) -/

section TheoremThreeAndCorollaryTwo

variable {n m : ℕ}

private theorem isSpectrallyHyperbolic_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    (hanti : (-A).IsHurwitzStable) : A.IsSpectrallyHyperbolic :=
  Matrix.isSpectrallyHyperbolic_iff.mpr fun z hz ↦ by
    have hneg : Polynomial.aeval (-z) (-A).charpoly = 0 := by
      rw [Matrix.charpoly_neg, map_mul, Polynomial.aeval_comp, Polynomial.aeval_neg,
        Polynomial.aeval_X, neg_neg, hz, mul_zero]
    have hlt := (Matrix.isHurwitzStable_iff.mp hanti) (-z) hneg
    simp only [Complex.neg_re, neg_lt_zero] at hlt
    exact hlt.ne'

/-- When `(-A).IsHurwitzStable`, `attainableSetInf A B` is bounded (`L1.tex:391–402`). -/
theorem isBounded_attainableSetInf_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin m) ℝ) (hanti : (-A).IsHurwitzStable) :
    Bornology.IsBounded (attainableSetInf A B) := by
  obtain ⟨K, α, hK, hα, hdec⟩ := exists_exp_neg_decay_of_antiHurwitz hanti
  refine isBounded_iff_forall_norm_le.mpr ⟨(K * ‖matCLM B‖) / α, fun x hx ↦ ?_⟩
  obtain ⟨T, hT, hxT⟩ := mem_attainableSetInf_iff.mp hx
  obtain ⟨u, hu, rfl⟩ := mem_attainableSet_iff_integral.mp hxT
  have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hT.le hu
  have hexp_int : IntervalIntegrable (fun τ : ℝ ↦ (K * ‖matCLM B‖) * Real.exp (-α * τ))
      volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  calc ‖∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u τ)‖
      ≤ ∫ τ in (0 : ℝ)..T, ‖matCLM (exp ((-τ) • A) * B) (u τ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT.le
    _ ≤ ∫ τ in (0 : ℝ)..T, (K * ‖matCLM B‖) * Real.exp (-α * τ) := by
        refine intervalIntegral.integral_mono_on hT.le hint.norm hexp_int fun τ hτ ↦ ?_
        calc ‖matCLM (exp ((-τ) • A) * B) (u τ)‖
            = ‖matCLM (exp ((-τ) • A)) (matCLM B (u τ))‖ := by rw [matCLM_mul]
          _ ≤ ‖matCLM (exp ((-τ) • A))‖ * ‖matCLM B (u τ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * Real.exp (-α * τ)) * (‖matCLM B‖ * 1) :=
              mul_le_mul (by simpa [neg_mul] using hdec τ hτ.1)
                (((matCLM B).le_opNorm (u τ)).trans
                  (mul_le_mul_of_nonneg_left (hu.2 τ hτ) (norm_nonneg _)))
                (norm_nonneg _) (mul_nonneg hK.le (Real.exp_pos _).le)
          _ = (K * ‖matCLM B‖) * Real.exp (-α * τ) := by ring
    _ = (K * ‖matCLM B‖) * ((1 - Real.exp (-α * T)) / α) := by
        have hftc : (∫ τ in (0 : ℝ)..T, Real.exp (-α * τ)) =
            (Real.exp (-α * T) - Real.exp (-α * 0)) / (-α) := by
          have hexp_d (y : ℝ) : HasDerivAt Real.exp (Real.exp y) y := by
            simpa only [Real.exp_eq_exp_ℝ] using hasDerivAt_exp (x := y)
          have hderiv : ∀ x ∈ uIcc (0 : ℝ) T,
              HasDerivAt (fun τ : ℝ ↦ Real.exp (-α * τ) / (-α))
                (Real.exp (-α * x)) x := fun x _ ↦ by
            have h1 := ((hexp_d (-α * x)).comp x
              ((hasDerivAt_id x).const_mul (-α))).div_const (-α)
            refine h1.congr_deriv ?_
            simp only [one_mul, mul_comm (-α),
              mul_div_cancel_right₀ _ (neg_ne_zero.mpr hα.ne')]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (Continuous.intervalIntegrable (by fun_prop) 0 T), sub_div]
        rw [intervalIntegral.integral_const_mul, hftc]
        simp only [mul_zero, Real.exp_zero]; field_simp [hα.ne']; ring
    _ ≤ (K * ‖matCLM B‖) * (1 / α) := by gcongr; linarith [Real.exp_pos (-α * T)]
    _ = (K * ‖matCLM B‖) / α := mul_one_div _ _

private theorem norm_adjoint_mul_ne_one_ae'
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hnonunit : HasNonUnitAdjoint A B) {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ≠ 0) :
    ∀ᵐ t ∂volume, ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ ≠ 1 := by
  let g : ℝ → ℝ := fun t ↦
    inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (matCLM Bᵀ (adjointTrajectory A p₀ t)) - 1
  have hq_an := analyticOnNhd_adjointTrajectory_mul A B p₀
  have hg_an : AnalyticOnNhd ℝ g univ := fun t ht ↦ by
    open scoped ContDiff in
    have hcd : ContDiffAt ℝ ω (fun s ↦ matCLM Bᵀ (adjointTrajectory A p₀ s)) t :=
      (hq_an t ht).contDiffAt
    exact ((hcd.inner ℝ hcd).sub contDiffAt_const).analyticAt
  obtain ⟨t₀, ht₀⟩ := hnonunit p₀ hp₀
  have hgt₀ : g t₀ ≠ 0 := by
    dsimp only [g]; rw [real_inner_self_eq_norm_sq, sub_ne_zero]
    intro hsq; exact ht₀ (by nlinarith [norm_nonneg (matCLM Bᵀ (adjointTrajectory A p₀ t₀))])
  refine (analyticOnNhd_ne_zero_ae hg_an ⟨t₀, hgt₀⟩).mono fun t hgt hnorm1 ↦ hgt ?_
  dsimp only [g]; rw [real_inner_self_eq_norm_sq, hnorm1]; norm_num

private theorem exists_uniform_support_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    (hanti : (-A).IsHurwitzStable) {T₁ : ℝ} (hT₁ : 0 < T₁) :
    ∃ T_star : ℝ, 2 * T₁ ≤ T_star ∧
      ∀ y ∈ attainableSet A B T₁,
        (∀ T ≥ T_star, optCostFinite A B T y = optCostFinite A B T_star y) ∧
        optCostInf A B y = optCostFinite A B T_star y ∧
        ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
          IsOptimalInf A B y u ∧ (∀ t > T_star, u t = 0) ∧
          costFinite T_star u = optCostInf A B y ∧
          ∃ p_inf : EuclideanSpace ℝ (Fin n),
            ∀ᵐ t ∂volume.restrict (Ici 0), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
              normalHamiltonian A B (adjointTrajectory A p_inf t)
                (stateTrajectory A B y u t) v ≤
              normalHamiltonian A B (adjointTrajectory A p_inf t)
                (stateTrajectory A B y u t) (u t) := by
  have hnorm_p : ∀ y ∈ attainableSet A B T₁, ∀ T ≥ 2 * T₁,
      ∃ (u : ℝ → EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)),
        IsOptimalFinite A B T y u ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
          normalHamiltonian A B (adjointTrajectory A p t) (stateTrajectory A B y u t) v ≤
          normalHamiltonian A B (adjointTrajectory A p t) (stateTrajectory A B y u t) (u t) := by
    intro y hy T hT2
    have hT : 0 < T := by linarith
    obtain ⟨u, hu_opt⟩ := exists_optimalControl_finite hT.le
      (attainableSet_mono A B hT₁.le (by linarith) hy)
    have hnot_abn : ¬ IsAbnormalExtremal A B T y u := by
      rw [isAbnormalExtremal_iff_not_mem_attainableSet_lt hctrl hT hu_opt.1 hu_opt.2.1]
      push Not; exact ⟨T₁, hT₁.le, by linarith, hy⟩
    rcases exists_extremal_of_optimalFinite hctrl hT hu_opt.1 hu_opt.2.1
        (fun v hv hxv ↦ hu_opt.2.2 ▸ optCostFinite_le_costFinite hT.le hv hxv) with
        ⟨_, _, p, hp⟩ | habn
    · exact ⟨u, p, hu_opt, hp⟩
    · exact absurd habn hnot_abn
  choose u_fn p_fn hu_fn_opt hp_fn_max using fun (q : {y : EuclideanSpace ℝ (Fin n) //
      y ∈ attainableSet A B T₁} × {T : ℝ // 2 * T₁ ≤ T}) ↦ hnorm_p q.1.1 q.1.2 q.2.1 q.2.2
  have hbdd_C' : ∃ C' : ℝ, 1 ≤ C' ∧ ∀ q, ‖p_fn q‖ ≤ C' := by
    by_contra hnot; push Not at hnot
    choose q_seq hq_norm using fun k : ℕ ↦
      (hnot (max (k + 1) 1) (le_max_right _ _)).imp fun q hq ↦ lt_of_le_of_lt (le_max_left _ _) hq
    have hp_pos (k : ℕ) : 0 < ‖p_fn (q_seq k)‖ := lt_trans (by positivity) (hq_norm k)
    let ξ_seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖p_fn (q_seq k)‖⁻¹ • p_fn (q_seq k)
    have hξ_mem (k : ℕ) : ξ_seq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hp_pos k).le), inv_mul_cancel₀ (hp_pos k).ne']
    obtain ⟨ξ, hξ_sph, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hξ_mem
    have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hξ_sph; norm_num at hξ_sph
    let Z_fin : Finset ℝ := (finite_zeros_adjointTrajectory_mul_Icc hctrl hξ_ne 0 (2 * T₁)).toFinset
    let ε : ℝ := T₁ / (4 * ((Z_fin.card : ℝ) + 1))
    have hε : 0 < ε := by positivity
    let Oε : Set ℝ := ⋃ z ∈ Z_fin, Metric.ball z ε
    let S : Set ℝ := Icc 0 (2 * T₁) \ Oε
    have hS_comp : IsCompact S := isCompact_Icc.diff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
    have hvol_Oε : volume Oε ≤ ENNReal.ofReal (T₁ / 2) := by
      calc volume Oε ≤ ∑ z ∈ Z_fin, volume (Metric.ball z ε) :=
            measure_biUnion_finset_le (μ := (volume : Measure ℝ)) Z_fin fun z ↦ Metric.ball z ε
        _ = (Z_fin.card : ENNReal) * ENNReal.ofReal (2 * ε) := by simp [Real.volume_ball]
        _ = ENNReal.ofReal ((Z_fin.card : ℝ) * (2 * ε)) := by
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (T₁ / 2) := ENNReal.ofReal_le_ofReal (by
            rw [show (Z_fin.card : ℝ) * (2 * (T₁ / (4 * ((Z_fin.card : ℝ) + 1)))) =
              (T₁ / 2) * ((Z_fin.card : ℝ) / ((Z_fin.card : ℝ) + 1)) by field_simp; ring]
            exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
              (by linarith)))
    have hvol_S : ENNReal.ofReal ((3 / 2) * T₁) ≤ volume S := by
      have hcov : Icc (0 : ℝ) (2 * T₁) ⊆ S ∪ Oε := fun t ht ↦ by
        by_cases h : t ∈ Oε <;> [exact Or.inr h; exact Or.inl ⟨ht, h⟩]
      have hmeas : volume (Icc (0 : ℝ) (2 * T₁)) ≤ volume S + volume Oε :=
        (measure_mono hcov).trans (measure_union_le (μ := volume) S Oε)
      rw [Real.volume_Icc, sub_zero] at hmeas
      have h1 : ENNReal.ofReal ((3 / 2) * T₁) + ENNReal.ofReal (T₁ / 2) ≤
          volume S + ENNReal.ofReal (T₁ / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show (3 / 2) * T₁ + T₁ / 2 = 2 * T₁ by ring]
        exact hmeas.trans (add_le_add le_rfl hvol_Oε)
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1
    have hS_ne : S.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measure_empty] at hvol_S
      exact absurd hvol_S (not_le.mpr (ENNReal.ofReal_pos.mpr (by positivity)))
    let g_fn : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m) :=
      fun ξ' t ↦ matCLM Bᵀ (adjointTrajectory A ξ' t)
    obtain ⟨t_min, ht_min_S, ht_min⟩ :=
      hS_comp.exists_isMinOn hS_ne (continuous_adjointTrajectory_mul A B ξ).norm.continuousOn
    have hm_pos : 0 < ‖g_fn ξ t_min‖ := norm_pos_iff.mpr fun h0 ↦ ht_min_S.2
      (mem_iUnion.mpr ⟨t_min, mem_iUnion.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ⟨ht_min_S.1, h0⟩, Metric.mem_ball_self hε⟩⟩)
    set δ : ℝ := ‖g_fn ξ t_min‖ / 2
    have hδ_pos : 0 < δ := half_pos hm_pos
    let K_op : ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
      fun t ↦ (matCLM Bᵀ).comp (matCLM (exp ((-t) • Aᵀ)))
    have hK_cont : Continuous K_op :=
      (ContinuousLinearMap.compL ℝ _ _ _ (matCLM Bᵀ)).continuous.comp <| by
        simpa using continuous_exp_neg_smul_mul Aᵀ (1 : Matrix (Fin n) (Fin n) ℝ)
    obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * T₁)).image
      (continuous_norm.comp hK_cont)).bddAbove
    set M_op : ℝ := max M₀ 1
    have hM_op_pos : 0 < M_op := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hφ_tend (δ / M_op) (div_pos hδ_pos hM_op_pos)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_atTop.mp
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop) :
        Tendsto (fun r ↦ (φ r : ℝ)) atTop atTop) (δ⁻¹))
    let r : ℕ := max N₁ N₂
    let q := q_seq (φ r)
    have hq_norm_gt : 1 < δ * ‖p_fn q‖ := by
      have hr1 : δ⁻¹ ≤ (φ r : ℝ) := hN₂ r (le_max_right _ _)
      have hr2 : (φ r : ℝ) + 1 < ‖p_fn q‖ := hq_norm (φ r)
      calc (1 : ℝ) = δ * δ⁻¹ := (mul_inv_cancel₀ hδ_pos.ne').symm
        _ ≤ δ * (φ r : ℝ) := mul_le_mul_of_nonneg_left hr1 hδ_pos.le
        _ < δ * ‖p_fn q‖ := mul_lt_mul_of_pos_left (by linarith) hδ_pos
    have hq_gt : ∀ t ∈ S, 1 < ‖g_fn (p_fn q) t‖ := fun t ht ↦ by
      have hξ_close : ‖g_fn (ξ_seq (φ r)) t - g_fn ξ t‖ < δ := by
        rw [show g_fn (ξ_seq (φ r)) t - g_fn ξ t = K_op t (ξ_seq (φ r) - ξ) by
          simp [g_fn, K_op, adjointTrajectory_def, map_sub]]
        calc ‖K_op t (ξ_seq (φ r) - ξ)‖
            ≤ ‖K_op t‖ * ‖ξ_seq (φ r) - ξ‖ := ContinuousLinearMap.le_opNorm _ _
          _ < M_op * (δ / M_op) := mul_lt_mul' ((hM₀ ⟨t, ht.1, rfl⟩).trans (le_max_left _ _))
              (by simpa [dist_eq_norm] using hN₁ r (le_max_left _ _)) (norm_nonneg _) hM_op_pos
          _ = δ := mul_div_cancel₀ δ hM_op_pos.ne'
      have h1 := norm_sub_norm_le (g_fn ξ t) (g_fn (ξ_seq (φ r)) t)
      rw [norm_sub_rev] at h1
      have h2 : δ < ‖g_fn (ξ_seq (φ r)) t‖ := by
        have hle : ‖g_fn ξ t_min‖ ≤ ‖g_fn ξ t‖ := ht_min ht
        dsimp only [δ] at hξ_close ⊢
        linarith
      have h3 : g_fn (p_fn q) t = ‖p_fn q‖ • g_fn (ξ_seq (φ r)) t := by
        simp only [g_fn, ξ_seq, q, adjointTrajectory_def, map_smul, smul_smul,
          mul_inv_cancel₀ (hp_pos (φ r)).ne', one_smul]
      rw [h3, norm_smul, Real.norm_of_nonneg (hp_pos (φ r)).le]
      calc (1 : ℝ) < δ * ‖p_fn q‖ := hq_norm_gt
        _ ≤ ‖g_fn (ξ_seq (φ r)) t‖ * ‖p_fn q‖ := mul_le_mul_of_nonneg_right h2.le (hp_pos _).le
        _ = ‖p_fn q‖ * ‖g_fn (ξ_seq (φ r)) t‖ := mul_comm _ _
    have hT_ge : 2 * T₁ ≤ q.2.1 := q.2.2
    have hS_sub : S ⊆ Icc 0 q.2.1 := fun t ht ↦ ⟨ht.1.1, ht.1.2.trans hT_ge⟩
    have hu_norm_ae : ∀ᵐ t ∂volume.restrict S, ‖u_fn q t‖ = 1 := by
      have hsub_meas := Measure.restrict_mono hS_sub le_rfl (μ := volume)
      filter_upwards [ae_mono hsub_meas (hp_fn_max q), ae_restrict_mem hS_comp.measurableSet,
        ae_mono hsub_meas (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
          (hu_fn_opt q).1.2 t ht)] with t ht_max htS hut
      have hgt := hq_gt t htS
      have heq := ((normalHamiltonian_max_iff A B _ _ hut).mp ht_max).1 hgt
      have hqpos : 0 < ‖g_fn (p_fn q) t‖ := by linarith
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqpos.le), inv_mul_cancel₀ hqpos.ne']
    have hIcc_int : IntegrableOn (fun t ↦ ‖u_fn q t‖) (Icc 0 q.2.1) :=
      (integrableOn_Icc_of_isAdmissibleControl (hu_fn_opt q).1).norm
    have hint_S : (∫ t in S, ‖u_fn q t‖) = volume.real S := by
      calc (∫ t in S, ‖u_fn q t‖) = ∫ _ in S, (1 : ℝ) := integral_congr_ae hu_norm_ae
        _ = volume.real S := by simp
    have hint_le : volume.real S ≤ costFinite q.2.1 (u_fn q) := by
      rw [← hint_S, costFinite_def, intervalIntegral.integral_of_le (by linarith),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact setIntegral_mono_set hIcc_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ ht ↦ hS_sub ht)
    have hvol_real : (3 / 2) * T₁ ≤ volume.real S :=
      (ENNReal.ofReal_le_iff_le_toReal
        ((measure_mono hS_sub).trans_lt measure_Icc_lt_top).ne).mp hvol_S
    have hcost_le : optCostFinite A B q.2.1 q.1.1 ≤ T₁ :=
      (optCostFinite_antitone_horizon hT₁.le (by linarith) q.1.2).trans
        (optCostFinite_le_horizon hT₁.le q.1.2)
    rw [← (hu_fn_opt q).2.2] at hcost_le; linarith
  obtain ⟨C', hC'_ge, hC'⟩ := hbdd_C'
  obtain ⟨K_e, α, hKe, hα, hdecT⟩ := exists_exp_neg_transpose_decay_of_antiHurwitz hanti
  let c : ℝ := (‖matCLM Bᵀ‖ + 1) * K_e
  have hc : 0 < c := by positivity
  let T_star : ℝ := max (2 * T₁) (Real.log (c * C') / α + 1)
  have hTstar_nn : 0 ≤ T_star := le_trans (by positivity) (le_max_left _ _)
  have hadj_lt (q : {y : EuclideanSpace ℝ (Fin n) // y ∈ attainableSet A B T₁} ×
      {T : ℝ // 2 * T₁ ≤ T}) {t : ℝ} (ht : T_star ≤ t) :
      ‖matCLM Bᵀ (adjointTrajectory A (p_fn q) t)‖ < 1 := by
    have ht_log : Real.log (c * C') < α * t := by
      have h1 : Real.log (c * C') / α + 1 ≤ t := (le_max_right _ _).trans ht
      have h2 := mul_le_mul_of_nonneg_left h1 hα.le
      rw [mul_add, mul_div_cancel₀ _ hα.ne', mul_one] at h2; linarith
    have hexp_lt : Real.exp (-α * t) < (c * C')⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < c * C'), ← Real.exp_neg]
      exact Real.exp_lt_exp.mpr (by linarith)
    have ht_nn : 0 ≤ t := hTstar_nn.trans ht
    have hpos_rhs : 0 < K_e * Real.exp (-α * t) * C' := by positivity
    calc ‖matCLM Bᵀ (adjointTrajectory A (p_fn q) t)‖
        ≤ ‖matCLM Bᵀ‖ * ‖matCLM (exp ((-t) • Aᵀ)) (p_fn q)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖matCLM Bᵀ‖ * (K_e * Real.exp (-α * t) * ‖p_fn q‖) := by
          gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hdecT t ht_nn) (norm_nonneg _))
      _ ≤ ‖matCLM Bᵀ‖ * (K_e * Real.exp (-α * t) * C') := by gcongr; exact hC' q
      _ < (‖matCLM Bᵀ‖ + 1) * (K_e * Real.exp (-α * t) * C') := by gcongr; linarith
      _ = (c * C') * Real.exp (-α * t) := by dsimp only [c]; ring
      _ < (c * C') * (c * C')⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  refine ⟨T_star, le_max_left _ _, fun y hy ↦ ?_⟩
  have hT_const : ∀ T ≥ T_star, optCostFinite A B T y = optCostFinite A B T_star y := by
    intro T hT
    let q : {y : EuclideanSpace ℝ (Fin n) // y ∈ attainableSet A B T₁} ×
        {T : ℝ // 2 * T₁ ≤ T} := (⟨y, hy⟩, ⟨T, (le_max_left _ _).trans hT⟩)
    have hu_zero : ∀ᵐ τ ∂volume.restrict (Ioc T_star T), u_fn q τ = 0 := by
      have hsub := Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hTstar_nn) : Ioc T_star T ⊆ Icc 0 T)
        le_rfl (μ := volume)
      filter_upwards [ae_mono hsub (hp_fn_max q), ae_restrict_mem measurableSet_Ioc,
        ae_mono hsub (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
          (hu_fn_opt q).1.2 t ht)] with τ hmax hτ huτ
      exact ((normalHamiltonian_max_iff A B _ _ huτ).mp hmax).2.1 (hadj_lt q hτ.1.le)
    have hsteer : stateTrajectory A B y (u_fn q) T_star = 0 := by
      have h1 := stateTrajectory_eq_exp_sub_of_ae_zero A B y hTstar_nn hT
        (hu_fn_opt q).1 hu_zero
      rw [(hu_fn_opt q).2.1] at h1
      have h2 := congrArg (matCLM (exp (-(T - T_star) • A))) h1.symm
      rw [matCLM_exp_neg_cancel, map_zero] at h2
      exact h2
    have hcost_eq : costFinite T_star (u_fn q) = costFinite T (u_fn q) := by
      have hnorm := ((hu_fn_opt q).1.intervalIntegrable (hTstar_nn.trans hT)).norm
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hnorm.mono_set (by
          rw [Set.uIcc_of_le (a := 0) (b := T_star) hTstar_nn,
            Set.uIcc_of_le (a := 0) (b := T) (hTstar_nn.trans hT)]
          exact Icc_subset_Icc_right hT))
        (hnorm.mono_set (by
          rw [Set.uIcc_of_le (a := T_star) (b := T) hT,
            Set.uIcc_of_le (a := 0) (b := T) (hTstar_nn.trans hT)]
          exact Icc_subset_Icc_left hTstar_nn))
      have hr0 : (∫ τ in T_star..T, ‖u_fn q τ‖) = 0 := by
        rw [intervalIntegral.integral_of_le hT]
        exact MeasureTheory.integral_eq_zero_of_ae (hu_zero.mono fun τ hτ ↦ by simp [hτ])
      rw [costFinite_def, costFinite_def, ← hsplit, hr0, add_zero]
    have hq_opt : costFinite T (u_fn q) = optCostFinite A B T y := (hu_fn_opt q).2.2
    have hq_adm : IsAdmissibleControl T (u_fn q) := (hu_fn_opt q).1
    exact le_antisymm (optCostFinite_antitone_horizon hTstar_nn hT
        (attainableSet_mono A B hT₁.le
          (by linarith [le_max_left (2 * T₁) (Real.log (c * C') / α + 1)]) hy))
      (by
        rw [← hq_opt, ← hcost_eq]
        exact optCostFinite_le_costFinite hTstar_nn
          (hq_adm.mono_horizon (hT : T_star ≤ T)) hsteer)
  have hinf_eq : optCostInf A B y = optCostFinite A B T_star y := by
    have htend := tendsto_optCostFinite_atTop hctrl (mem_attainableSetInf_iff.mpr ⟨T₁, hT₁, hy⟩)
    exact tendsto_nhds_unique htend (tendsto_atTop_of_eventually_const (i₀ := T_star) hT_const)
  let q₀ : {y : EuclideanSpace ℝ (Fin n) // y ∈ attainableSet A B T₁} ×
      {T : ℝ // 2 * T₁ ≤ T} := (⟨y, hy⟩, ⟨T_star, le_max_left _ _⟩)
  let u₀ := extendControlByZero T_star (u_fn q₀)
  have hu₀_adm : IsAdmissibleControlInf u₀ :=
    isAdmissibleControlInf_extendControlByZero (hu_fn_opt q₀).1
  have hu₀_steer : Tendsto (stateTrajectory A B y u₀) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := T_star) fun t ht ↦
      stateTrajectory_extendControlByZero_eq_zero A B y hTstar_nn ht (hu_fn_opt q₀).1
        (hu_fn_opt q₀).2.1
  have hu₀_cost : costInf u₀ = optCostInf A B y := by
    rw [costInf_extendControlByZero hTstar_nn (u_fn q₀), (hu_fn_opt q₀).2.2, hinf_eq]
  have hpmp : ∀ᵐ t ∂volume.restrict (Ici 0), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
      normalHamiltonian A B (adjointTrajectory A (p_fn q₀) t) (stateTrajectory A B y u₀ t) v ≤
      normalHamiltonian A B (adjointTrajectory A (p_fn q₀) t) (stateTrajectory A B y u₀ t)
        (u₀ t) := by
    have hleft : ∀ᵐ t ∂volume.restrict (Icc 0 T_star), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
        normalHamiltonian A B (adjointTrajectory A (p_fn q₀) t) (stateTrajectory A B y u₀ t) v ≤
        normalHamiltonian A B (adjointTrajectory A (p_fn q₀) t) (stateTrajectory A B y u₀ t)
          (u₀ t) := by
      filter_upwards [hp_fn_max q₀, ae_restrict_mem measurableSet_Icc] with t ht_max ht v hv
      have hu_eq : u₀ t = u_fn q₀ t := extendControlByZero_of_le ht.2 _
      have hx_eq : stateTrajectory A B y u₀ t = stateTrajectory A B y (u_fn q₀) t := by
        rw [stateTrajectory_def, stateTrajectory_def]
        congr 2
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le ht.1] at hτ
        dsimp only [u₀]
        rw [extendControlByZero_of_le (hτ.2.trans ht.2)]
      rw [hu_eq, hx_eq]; exact ht_max v hv
    have hright : ∀ᵐ t ∂volume.restrict (Ioi T_star), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
        normalHamiltonian A B (adjointTrajectory A (p_fn q₀) t) (stateTrajectory A B y u₀ t) v ≤
        normalHamiltonian A B (adjointTrajectory A (p_fn q₀) t) (stateTrajectory A B y u₀ t)
          (u₀ t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T_star < t) v hv
      dsimp only [u₀]
      rw [extendControlByZero_of_gt ht]
      exact ((normalHamiltonian_max_iff A B _ _ (by simp)).mpr
        ⟨fun hgt ↦ absurd (hadj_lt q₀ ht.le) (not_lt.mpr hgt.le), fun _ ↦ rfl,
          fun heq ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩) v hv
    rw [ici_zero_eq_icc_union_ioi hTstar_nn, ae_restrict_union_iff]
    exact ⟨hleft, hright⟩
  refine ⟨hT_const, hinf_eq, u₀, ⟨hu₀_adm, hu₀_steer, hu₀_cost⟩,
    fun t ht ↦ extendControlByZero_of_gt ht _, ?_, p_fn q₀, hpmp⟩
  rw [← hu₀_cost]
  dsimp only [u₀]
  rw [costInf_extendControlByZero hTstar_nn (u_fn q₀), costFinite_def, costFinite_def]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le hTstar_nn] at ht; rw [extendControlByZero_of_le ht.2]

private theorem ae_eq_of_isOptimalInf_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    (hanti : (-A).IsHurwitzStable) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ attainableSetInf A B) {u w : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsOptimalInf A B x₀ u) (hw : IsOptimalInf A B x₀ w) :
    u =ᵐ[volume.restrict (Ici 0)] w := by
  obtain ⟨T₁, hT₁, hx₁⟩ := mem_attainableSetInf_iff.mp hx₀
  obtain ⟨T_star, _, hsupp⟩ := exists_uniform_support_of_antiHurwitz hctrl hanti hT₁
  obtain ⟨_, _, u₀, hu₀, _, _, p_inf, hpmp⟩ := hsupp x₀ hx₁
  have huniq : ∀ v, IsOptimalInf A B x₀ v → v =ᵐ[volume.restrict (Ici 0)] u₀ := by
    intro v hv
    by_cases hp0 : p_inf = 0
    · have hu₀_ae : u₀ =ᵐ[volume.restrict (Ici 0)] 0 := by
        filter_upwards [hpmp, ae_restrict_mem measurableSet_Ici] with t ht_max ht
        exact ((normalHamiltonian_max_iff A B _ _ (hu₀.1.2 t ht)).mp ht_max).2.1
          (by simp [hp0, adjointTrajectory_def])
      have hcost_0 : optCostInf A B x₀ = 0 := by
        rw [← hu₀.2.2, costInf_def]
        exact MeasureTheory.integral_eq_zero_of_ae (hu₀_ae.mono fun t ht ↦ by simp [ht])
      have hv_ae : ∀ᵐ t ∂volume.restrict (Ici 0), ‖v t‖ = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hv.1.1.norm).mp (hv.2.2.trans hcost_0)
      filter_upwards [hu₀_ae, hv_ae] with t htu htv
      exact (norm_eq_zero.mp htv).trans htu.symm
    · obtain ⟨hI_u₀, heq_u₀⟩ :=
        integral_Ici_inner_adjoint_mul_eq B hanti p_inf hu₀.1 hu₀.2.1
      obtain ⟨hI_v, heq_v⟩ :=
        integral_Ici_inner_adjoint_mul_eq B hanti p_inf hv.1 hv.2.1
      have hle : (fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p_inf t)) (v t) - ‖v t‖) ≤ᵐ[
          volume.restrict (Ici 0)]
          fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p_inf t)) (u₀ t) - ‖u₀ t‖ := by
        filter_upwards [hpmp, ae_restrict_mem measurableSet_Ici] with t ht_max ht
        have h1 := ht_max (v t) (hv.1.2 t ht)
        rw [normalHamiltonian_eq_add, normalHamiltonian_eq_add] at h1; linarith
      have hint_eq : (∫ t in Ici (0 : ℝ),
          ((inner ℝ (matCLM Bᵀ (adjointTrajectory A p_inf t)) (u₀ t) - ‖u₀ t‖) -
            (inner ℝ (matCLM Bᵀ (adjointTrajectory A p_inf t)) (v t) - ‖v t‖))) = 0 := by
        rw [integral_sub
            (f := fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p_inf t)) (u₀ t) - ‖u₀ t‖)
            (g := fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p_inf t)) (v t) - ‖v t‖)
            (hI_u₀.sub hu₀.1.1.norm) (hI_v.sub hv.1.1.norm),
          integral_sub (f := fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p_inf t)) (u₀ t))
            (g := fun t ↦ ‖u₀ t‖) hI_u₀ hu₀.1.1.norm,
          integral_sub (f := fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p_inf t)) (v t))
            (g := fun t ↦ ‖v t‖) hI_v hv.1.1.norm,
          heq_u₀, heq_v]
        change _ - costInf u₀ - (_ - costInf v) = 0
        rw [hu₀.2.2, hv.2.2]; ring
      have hdiff_ae := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun _ h ↦ sub_nonneg.mpr h)
        ((hI_u₀.sub hu₀.1.1.norm).sub (hI_v.sub hv.1.1.norm))).mp hint_eq
      have hnonunit := hasNonUnitAdjoint_of_isSpectrallyHyperbolic hctrl
        (isSpectrallyHyperbolic_of_antiHurwitz hanti)
      filter_upwards [hpmp, hdiff_ae, ae_restrict_of_ae (norm_adjoint_mul_ne_one_ae' hnonunit hp0),
        ae_restrict_mem measurableSet_Ici] with t ht_max hdiff hne1 ht
      have hdeq : inner ℝ (matCLM Bᵀ (adjointTrajectory A p_inf t)) (u₀ t) - ‖u₀ t‖ =
          inner ℝ (matCLM Bᵀ (adjointTrajectory A p_inf t)) (v t) - ‖v t‖ := sub_eq_zero.mp hdiff
      have hv_max : ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ ≤ 1 →
          normalHamiltonian A B (adjointTrajectory A p_inf t) (stateTrajectory A B x₀ u₀ t) z ≤
          normalHamiltonian A B (adjointTrajectory A p_inf t) (stateTrajectory A B x₀ u₀ t)
            (v t) := fun z hz ↦ by
        have h1 := ht_max z hz
        rw [normalHamiltonian_eq_add, normalHamiltonian_eq_add] at h1 ⊢; linarith
      obtain ⟨hu_gt, hu_lt, _⟩ := (normalHamiltonian_max_iff A B _ _ (hu₀.1.2 t ht)).mp ht_max
      obtain ⟨hv_gt, hv_lt, _⟩ := (normalHamiltonian_max_iff A B _ _ (hv.1.2 t ht)).mp hv_max
      rcases lt_trichotomy ‖matCLM Bᵀ (adjointTrajectory A p_inf t)‖ 1 with hlt | heq1 | hgt
      · exact (hv_lt hlt).trans (hu_lt hlt).symm
      · exact absurd heq1 hne1
      · exact (hv_gt hgt).trans (hu_gt hgt).symm
  exact (huniq u hu).trans (huniq w hw).symm

private theorem optCostInf_eq_plus_of_block {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {kMinus kPlus : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin kMinus) × EuclideanSpace ℝ (Fin kPlus))
    {ANeg : Matrix (Fin kMinus) (Fin kMinus) ℝ} {BNeg : Matrix (Fin kMinus) (Fin m) ℝ}
    {APlus : Matrix (Fin kPlus) (Fin kPlus) ℝ} {BPlus : Matrix (Fin kPlus) (Fin m) ℝ}
    (hANeg : ANeg.IsHurwitzStable)
    (htraj : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ),
      0 ≤ t → IsAdmissibleControl t u →
        (Φ (stateTrajectory A B x₀ u t)).1 = stateTrajectory ANeg BNeg (Φ x₀).1 u t ∧
        (Φ (stateTrajectory A B x₀ u t)).2 = stateTrajectory APlus BPlus (Φ x₀).2 u t)
    (x : EuclideanSpace ℝ (Fin n)) :
    optCostInf A B x = optCostInf APlus BPlus (Φ x).2 := by
  have hΦ0 : Φ 0 = (0, 0) := map_zero Φ
  have hΦsymm0 : Φ.symm (0, 0) = 0 := map_zero Φ.symm
  have heq_set : ∀ (v : ℝ → EuclideanSpace ℝ (Fin m)), IsAdmissibleControlInf v →
      (Tendsto (stateTrajectory A B x v) atTop (𝓝 0) ↔
        Tendsto (stateTrajectory APlus BPlus (Φ x).2 v) atTop (𝓝 0)) := fun v hv ↦ by
    constructor
    · intro hxv
      have h1 : Tendsto (fun t ↦ Φ (stateTrajectory A B x v t)) atTop (𝓝 (0, 0)) := by
        rw [← hΦ0]; exact (Φ.continuous.tendsto 0).comp hxv
      exact (continuous_snd.continuousAt.tendsto.comp h1).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          (htraj x v t ht (isAdmissibleControl_of_inf hv)).2)
    · intro hxv
      have hΦ_tend : Tendsto (fun t ↦ Φ (stateTrajectory A B x v t)) atTop (𝓝 (0, 0)) :=
        Filter.Tendsto.prodMk_nhds
          ((tendsto_stateTrajectory_zero_of_isHurwitzStable BNeg hANeg (Φ x).1 hv).congr'
            ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
              ((htraj x v t ht (isAdmissibleControl_of_inf hv)).1).symm))
          (hxv.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
            ((htraj x v t ht (isAdmissibleControl_of_inf hv)).2).symm))
      rw [← hΦsymm0]
      exact ((Φ.symm.continuous.tendsto (0, 0)).comp hΦ_tend).congr fun t ↦ Φ.symm_apply_apply _
  exact congrArg sInf (Set.ext fun c ↦
    ⟨fun ⟨v, ⟨hv, hx⟩, hEq⟩ ↦ ⟨v, ⟨hv, (heq_set v hv).mp hx⟩, hEq⟩,
     fun ⟨v, ⟨hv, hx⟩, hEq⟩ ↦ ⟨v, ⟨hv, (heq_set v hv).mpr hx⟩, hEq⟩⟩)

/-- For controllable spectrally hyperbolic `(A, B)`, `x₀ ∈ 𝒜_∞(A, B)` iff
`P x₀ ∈ 𝒜_∞(A, B⁺)` (`L1.tex:399–410`). -/
theorem mem_attainableSetInf_iff_unstable {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    (hhyp : A.IsSpectrallyHyperbolic) {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ attainableSetInf A B ↔
      hyperbolicUnstableProj A x₀ ∈ attainableSetInf A (unstableInputMatrix A B) := by
  constructor
  · intro hx
    obtain ⟨T, hT, u, hu, hxu⟩ := mem_attainableSetInf_iff.mp hx
    refine mem_attainableSetInf_iff.mpr ⟨T, hT, u, hu, ?_⟩
    rw [← hyperbolicUnstableProj_stateTrajectory hhyp B x₀ hT.le hu, hxu, map_zero]
  · intro hx
    obtain ⟨kMinus, kPlus, Φ, ANeg, BNeg, APlus, BPlus, hANeg, _, _, _, htraj⟩ :=
      exists_hyperbolic_block_reduction B hctrl hhyp
    obtain ⟨T₀, hT₀, u₀, hu₀, hxu₀⟩ := mem_attainableSetInf_iff.mp hx
    have hplus0 : stateTrajectory APlus BPlus (Φ x₀).2 u₀ T₀ = 0 :=
      ((htraj x₀ u₀ T₀ hT₀.le hu₀).2.2).mp hxu₀
    let u := extendControlByZero T₀ u₀
    have hu_adm : IsAdmissibleControlInf u :=
      isAdmissibleControlInf_extendControlByZero hu₀
    have htend : Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) := by
      have hΦ_tend : Tendsto (fun t ↦ Φ (stateTrajectory A B x₀ u t)) atTop (𝓝 (0, 0)) :=
        Filter.Tendsto.prodMk_nhds
          ((tendsto_stateTrajectory_zero_of_isHurwitzStable BNeg hANeg (Φ x₀).1 hu_adm).congr'
            ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
              ((htraj x₀ u t ht (isAdmissibleControl_of_inf hu_adm)).1).symm))
          ((tendsto_atTop_of_eventually_const (i₀ := T₀) fun t ht ↦
            stateTrajectory_extendControlByZero_eq_zero APlus BPlus (Φ x₀).2 hT₀.le ht hu₀
              hplus0).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
            ((htraj x₀ u t ht (isAdmissibleControl_of_inf hu_adm)).2.1).symm))
      rw [← map_zero Φ.symm]
      exact ((Φ.symm.continuous.tendsto (0, 0)).comp hΦ_tend).congr fun t ↦ Φ.symm_apply_apply _
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0
      (zero_mem_interior_attainableSet hctrl zero_lt_one)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds 0 hr))
    set T : ℝ := max M T₀
    have hT_nn : 0 ≤ T := hT₀.le.trans (le_max_right M T₀)
    have hmem_ball : stateTrajectory A B x₀ u T ∈ attainableSet A B 1 :=
      interior_subset (hball (hM T (le_max_left M T₀)))
    obtain ⟨w₀, hw₀, hw₀_int⟩ := mem_attainableSet_iff_integral.mp hmem_ball
    let w := fun t : ℝ ↦ -w₀ t
    have hw_adm : IsAdmissibleControl ((T + 1) - T) w := by
      rw [add_sub_cancel_left]; exact hw₀.neg
    have hw_steer : stateTrajectory A B (stateTrajectory A B x₀ u T) w ((T + 1) - T) = 0 := by
      rw [add_sub_cancel_left, stateTrajectory_eq_zero_iff]
      simp only [w, map_neg, intervalIntegral.integral_neg]; rw [← hw₀_int, neg_neg]
    refine mem_attainableSetInf_iff.mpr ⟨T + 1, by linarith,
      _, isAdmissibleControl_splice (isAdmissibleControl_of_inf hu_adm) hw_adm,
      stateTrajectory_splice_eq_zero A B x₀ hT_nn (by linarith)
        (isAdmissibleControl_of_inf hu_adm) hw_adm hw_steer⟩

/-- For controllable spectrally hyperbolic `(A, B)`, `μ_∞(x₀; A, B) = μ_∞(P x₀; A, B⁺)`. -/
theorem optCostInf_eq_unstable {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hhyp : A.IsSpectrallyHyperbolic)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    optCostInf A B x₀ = optCostInf A (unstableInputMatrix A B) (hyperbolicUnstableProj A x₀) := by
  obtain ⟨kMinus, kPlus, Φ, ANeg, BNeg, APlus, BPlus, hANeg, _, _, hproj_split, htraj⟩ :=
    exists_hyperbolic_block_reduction B hctrl hhyp
  have hΦ0 : Φ 0 = (0, 0) := map_zero Φ
  refine congrArg sInf (Set.ext fun c ↦ ?_)
  refine ⟨fun ⟨u, ⟨hu, hxu⟩, hEq⟩ ↦ ⟨u, ⟨hu, ?_⟩, hEq⟩,
    fun ⟨u, ⟨hu, hxu⟩, hEq⟩ ↦ ⟨u, ⟨hu, ?_⟩, hEq⟩⟩
  · have htend := (hyperbolicUnstableProj A).continuous.tendsto 0 |>.comp hxu
    rw [map_zero] at htend
    exact htend.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      hyperbolicUnstableProj_stateTrajectory hhyp B x₀ ht (isAdmissibleControl_of_inf hu))
  · have hΦ_tend : Tendsto (fun t ↦ Φ (stateTrajectory A B x₀ u t)) atTop (𝓝 (0, 0)) := by
      refine Filter.Tendsto.prodMk_nhds ?_ ?_
      · exact (tendsto_stateTrajectory_zero_of_isHurwitzStable BNeg hANeg (Φ x₀).1 hu).congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
            ((htraj x₀ u t ht (isAdmissibleControl_of_inf hu)).1).symm)
      · have hΦ_proj : Tendsto (fun t ↦
            Φ (stateTrajectory A (unstableInputMatrix A B) (hyperbolicUnstableProj A x₀) u t))
            atTop (𝓝 (0, 0)) := by rw [← hΦ0]; exact (Φ.continuous.tendsto 0).comp hxu
        exact (continuous_snd.continuousAt.tendsto.comp hΦ_proj).congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
            dsimp only [Function.comp_apply]
            have h1 := hyperbolicUnstableProj_stateTrajectory hhyp B x₀ ht
              (isAdmissibleControl_of_inf hu)
            rw [← h1, (hproj_split _).2]
            rfl)
    rw [← map_zero Φ.symm]
    exact ((Φ.symm.continuous.tendsto (0, 0)).comp hΦ_tend).congr fun t ↦ Φ.symm_apply_apply _

/-- **Theorem 3 (Existence & Finite Support, `L1.tex:403–406`)**: for a controllable spectrally
hyperbolic system and `x₀ ∈ 𝒜_∞(A, B)`, there exists an infinite-horizon optimal control `u` that
vanishes on `(T, ∞)` for some `T > 0` and satisfies `μ_∞(x₀) = μ_T^+(x₀^+) = J_T(u)`. -/
theorem exists_optimalControlInf_of_isSpectrallyHyperbolic
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hhyp : A.IsSpectrallyHyperbolic)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ attainableSetInf A B) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
      IsOptimalInf A B x₀ u ∧
      ∃ T : ℝ, 0 < T ∧ (∀ t > T, u t = 0) ∧
        optCostInf A B x₀ =
          optCostFinite A (unstableInputMatrix A B) T (hyperbolicUnstableProj A x₀) ∧
        costFinite T u = optCostInf A B x₀ := by
  obtain ⟨kMinus, kPlus, Φ, ANeg, BNeg, APlus, BPlus, hANeg, hAPlus, hctrl_plus, _, htraj⟩ :=
    exists_hyperbolic_block_reduction B hctrl hhyp
  have hx₀_unst : hyperbolicUnstableProj A x₀ ∈ attainableSetInf A (unstableInputMatrix A B) :=
    (mem_attainableSetInf_iff_unstable hctrl hhyp).mp hx₀
  obtain ⟨T₀, hT₀, u₀, hu₀, hxu₀⟩ := mem_attainableSetInf_iff.mp hx₀_unst
  have hplus0 : (Φ x₀).2 ∈ attainableSet APlus BPlus T₀ :=
    ⟨u₀, hu₀, ((htraj x₀ u₀ T₀ hT₀.le hu₀).2.2).mp hxu₀⟩
  obtain ⟨T_star, hT2, hsupp⟩ := exists_uniform_support_of_antiHurwitz hctrl_plus hAPlus hT₀
  obtain ⟨_, hinf_fin, u, hu_opt_plus, hu_zero, hcost_fin, _⟩ := hsupp (Φ x₀).2 hplus0
  have hT_pos : 0 < T_star := by linarith
  have heq_opt : optCostInf A B x₀ = optCostInf APlus BPlus (Φ x₀).2 :=
    optCostInf_eq_plus_of_block Φ hANeg (fun x v t ht hv ↦ ⟨(htraj x v t ht hv).1,
      (htraj x v t ht hv).2.1⟩) x₀
  have hu_tend : Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) := by
    have hΦ_tend : Tendsto (fun t ↦ Φ (stateTrajectory A B x₀ u t)) atTop (𝓝 (0, 0)) :=
      Filter.Tendsto.prodMk_nhds
        ((tendsto_stateTrajectory_zero_of_isHurwitzStable BNeg hANeg (Φ x₀).1 hu_opt_plus.1).congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
            ((htraj x₀ u t ht (isAdmissibleControl_of_inf hu_opt_plus.1)).1).symm))
        (hu_opt_plus.2.1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          ((htraj x₀ u t ht (isAdmissibleControl_of_inf hu_opt_plus.1)).2.1).symm))
    rw [← map_zero Φ.symm]
    exact ((Φ.symm.continuous.tendsto (0, 0)).comp hΦ_tend).congr fun t ↦ Φ.symm_apply_apply _
  have hfin_eq : optCostFinite A (unstableInputMatrix A B) T_star (hyperbolicUnstableProj A x₀) =
      optCostFinite APlus BPlus T_star (Φ x₀).2 :=
    congrArg sInf (Set.ext fun c ↦
      ⟨fun ⟨w, ⟨hw, hx⟩, hEq⟩ ↦ ⟨w, ⟨hw, ((htraj x₀ w T_star hT_pos.le hw).2.2).mp hx⟩, hEq⟩,
       fun ⟨w, ⟨hw, hx⟩, hEq⟩ ↦ ⟨w, ⟨hw, ((htraj x₀ w T_star hT_pos.le hw).2.2).mpr hx⟩, hEq⟩⟩)
  refine ⟨u, ⟨hu_opt_plus.1, hu_tend, hu_opt_plus.2.2.trans heq_opt.symm⟩,
    T_star, hT_pos, hu_zero, ?_, hcost_fin.trans heq_opt.symm⟩
  rw [heq_opt, hinf_fin, hfin_eq]

/-- **Theorem 3 (Uniqueness, `L1.tex:403–406, 438`)**: for a controllable spectrally hyperbolic
system, any two optimal infinite-horizon controls for `x₀` agree a.e. on `[0, ∞)`. -/
theorem ae_eq_of_isOptimalInf_of_isSpectrallyHyperbolic
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hhyp : A.IsSpectrallyHyperbolic)
    {x₀ : EuclideanSpace ℝ (Fin n)} {u w : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsOptimalInf A B x₀ u) (hw : IsOptimalInf A B x₀ w) :
    u =ᵐ[volume.restrict (Ici 0)] w := by
  obtain ⟨kMinus, kPlus, Φ, ANeg, BNeg, APlus, BPlus, hANeg, hAPlus, hctrl_plus, _, htraj⟩ :=
    exists_hyperbolic_block_reduction B hctrl hhyp
  have heq_opt : optCostInf A B x₀ = optCostInf APlus BPlus (Φ x₀).2 :=
    optCostInf_eq_plus_of_block Φ hANeg (fun x v t ht hv ↦ ⟨(htraj x v t ht hv).1,
      (htraj x v t ht hv).2.1⟩) x₀
  have hΦ0 : Φ 0 = (0, 0) := map_zero Φ
  have to_plus {v : ℝ → EuclideanSpace ℝ (Fin m)} (hv : IsOptimalInf A B x₀ v) :
      IsOptimalInf APlus BPlus (Φ x₀).2 v := by
    have h1 : Tendsto (fun t ↦ Φ (stateTrajectory A B x₀ v t)) atTop (𝓝 (0, 0)) := by
      rw [← hΦ0]; exact (Φ.continuous.tendsto 0).comp hv.2.1
    exact ⟨hv.1, (continuous_snd.continuousAt.tendsto.comp h1).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (htraj x₀ v t ht (isAdmissibleControl_of_inf hv.1)).2.1), hv.2.2.trans heq_opt⟩
  have hx₀_plus : (Φ x₀).2 ∈ attainableSetInf APlus BPlus := by
    by_contra hnot
    have heq0 : ∀ v : ℝ → EuclideanSpace ℝ (Fin m), IsAdmissibleControlInf v →
        ¬ Tendsto (stateTrajectory APlus BPlus (Φ x₀).2 v) atTop (𝓝 0) := fun v hv htend ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0
        (zero_mem_interior_attainableSet hctrl_plus zero_lt_one)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds 0 hr))
      set T : ℝ := max M 1
      have hmem := interior_subset (hball (hM T (le_max_left M 1)))
      obtain ⟨z₀, hz₀, hz₀_int⟩ := mem_attainableSet_iff_integral.mp hmem
      let w0 := fun t : ℝ ↦ -z₀ t
      have hw0_adm : IsAdmissibleControl ((T + 1) - T) w0 := by
        rw [add_sub_cancel_left]; exact hz₀.neg
      have hw0_steer : stateTrajectory APlus BPlus
          (stateTrajectory APlus BPlus (Φ x₀).2 v T) w0 ((T + 1) - T) = 0 := by
        rw [add_sub_cancel_left, stateTrajectory_eq_zero_iff]
        simp only [w0, map_neg, intervalIntegral.integral_neg]; rw [← hz₀_int, neg_neg]
      exact hnot (mem_attainableSetInf_iff.mpr ⟨T + 1, by positivity, _,
        isAdmissibleControl_splice (isAdmissibleControl_of_inf hv) hw0_adm,
        stateTrajectory_splice_eq_zero APlus BPlus (Φ x₀).2 (by positivity) (by linarith)
          (isAdmissibleControl_of_inf hv) hw0_adm hw0_steer⟩)
    exact heq0 u hu.1 (to_plus hu).2.1
  exact ae_eq_of_isOptimalInf_of_antiHurwitz hctrl_plus hAPlus hx₀_plus (to_plus hu) (to_plus hw)

private theorem continuousAt_optCostFinite_state {d r : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin r) ℝ}
    {T : ℝ} (hT : 0 < T) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ interior (attainableSet A B T)) :
    ContinuousAt (optCostFinite A B T) z := by
  have hmem : (T, z, A, B) ∈ interiorAttainableDomain d r :=
    mem_interiorAttainableDomain_iff.mpr ⟨hT, hz⟩
  have hcont_dom : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ×
      Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin r) ℝ ↦
      optCostFinite p.2.2.1 p.2.2.2 p.1 p.2.1) (T, z, A, B) :=
    (continuousOn_optCostFinite d r).continuousAt
      ((isOpen_interiorAttainableDomain d r).mem_nhds hmem)
  have hmap : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ (T, w, A, B) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  exact hcont_dom.comp (f := fun w : EuclideanSpace ℝ (Fin d) ↦ (T, w, A, B)) hmap.continuousAt

/-- **Corollary 2 (`L1.tex:442–443`)**: for a controllable spectrally hyperbolic system, the
infinite-horizon optimal cost `optCostInf A B` is continuous on `attainableSetInf A B`. -/
theorem continuousOn_optCostInf {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hhyp : A.IsSpectrallyHyperbolic) :
    ContinuousOn (optCostInf A B) (attainableSetInf A B) := by
  intro x₀ hx₀
  obtain ⟨kMinus, kPlus, Φ, ANeg, BNeg, APlus, BPlus, hANeg, hAPlus, hctrl_plus, _, htraj⟩ :=
    exists_hyperbolic_block_reduction B hctrl hhyp
  have hopt_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      optCostInf A B x = optCostInf APlus BPlus (Φ x).2 :=
    optCostInf_eq_plus_of_block Φ hANeg (fun x v t ht hv ↦ ⟨(htraj x v t ht hv).1,
      (htraj x v t ht hv).2.1⟩)
  obtain ⟨T₀, hT₀, u₀, hu₀, hxu₀⟩ :=
    mem_attainableSetInf_iff.mp ((mem_attainableSetInf_iff_unstable hctrl hhyp).mp hx₀)
  set T₁ : ℝ := T₀ + 1
  have hT₁ : 0 < T₁ := by positivity
  obtain ⟨T_star, hT2, hsupp⟩ := exists_uniform_support_of_antiHurwitz hctrl_plus hAPlus hT₁
  set U : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | (Φ x).2 ∈ interior (attainableSet APlus BPlus T₁)}
  have hU_open : IsOpen U := isOpen_interior.preimage (continuous_snd.comp Φ.continuous)
  have hx₀_U : x₀ ∈ U := attainableSet_subset_interior_add hctrl_plus hT₀.le zero_lt_one
    ⟨u₀, hu₀, ((htraj x₀ u₀ T₀ hT₀.le hu₀).2.2).mp hxu₀⟩
  have hcont_at : ContinuousAt (optCostFinite APlus BPlus T_star) (Φ x₀).2 := by
    have hT_diff : 0 < T_star - T₁ := by linarith
    have hx₁' : (Φ x₀).2 ∈ attainableSet APlus BPlus T₁ := interior_subset hx₀_U
    have hadd := attainableSet_subset_interior_add hctrl_plus hT₁.le hT_diff hx₁'
    rw [add_sub_cancel] at hadd
    exact continuousAt_optCostFinite_state (by linarith) hadd
  have hcont_x₀ : ContinuousAt (optCostInf A B) x₀ := by
    have hproj_cont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (Φ x).2 :=
      continuous_snd.comp Φ.continuous
    refine (hcont_at.comp (f := fun x : EuclideanSpace ℝ (Fin n) ↦ (Φ x).2)
      hproj_cont.continuousAt).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hx₀_U] with x hx
    simp only [Function.comp_apply]
    rw [hopt_eq x, (hsupp (Φ x).2 (interior_subset hx)).2.1]
  exact hcont_x₀.continuousWithinAt

end TheoremThreeAndCorollaryTwo

/-! ### Lemma 3 and Theorem 4 (`L1.tex:447–463`) -/

section LemmaThreeAndTheoremFour

variable {n m : ℕ}

/-- **Lemma 3 (`L1.tex:456–458`)**: for a controllable pair `(A, B)` and `s > 0`, the set
`{ξ ∈ ℝ^n : ∀ τ ∈ [0, s], ‖Bᵀ e^{-τ Aᵀ} ξ‖ ≤ 1}` is bounded. -/
theorem isBounded_adjoint_ball {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    {s : ℝ} (hs : 0 < s) :
    Bornology.IsBounded
      {ξ : EuclideanSpace ℝ (Fin n) |
        ∀ τ ∈ Icc (0 : ℝ) s, ‖matCLM Bᵀ (adjointTrajectory A ξ τ)‖ ≤ 1} := by
  rw [isBounded_iff_forall_norm_le]
  by_contra hnot; push Not at hnot
  choose ξ hξ using fun k : ℕ ↦ hnot (max ((k : ℝ) + 1) 1)
  have hξ_mem (k : ℕ) := (hξ k).1
  have hξ_gt (k : ℕ) : (k : ℝ) + 1 < ‖ξ k‖ := lt_of_le_of_lt (le_max_left _ _) (hξ k).2
  have hξ_pos (k : ℕ) : 0 < ‖ξ k‖ := lt_trans (by positivity) (hξ_gt k)
  let η_seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖ξ k‖⁻¹ • ξ k
  have hη_mem (k : ℕ) : η_seq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hξ_pos k).le), inv_mul_cancel₀ (hξ_pos k).ne']
  obtain ⟨η, hη_sph, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hη_mem
  have hη_ne : η ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hη_sph; norm_num at hη_sph
  have hzero_on : ∀ τ ∈ Icc (0 : ℝ) s, matCLM Bᵀ (adjointTrajectory A η τ) = 0 := by
    intro τ hτ
    have hcont_eval : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
        ‖matCLM Bᵀ (adjointTrajectory A v τ)‖ :=
      ((matCLM Bᵀ).comp (matCLM (exp ((-τ) • Aᵀ)))).continuous.norm
    have hlim1 : Tendsto (fun r ↦ ‖matCLM Bᵀ (adjointTrajectory A (η_seq (φ r)) τ)‖)
        atTop (𝓝 ‖matCLM Bᵀ (adjointTrajectory A η τ)‖) :=
      (hcont_eval.tendsto η).comp hφ_tend
    have hlim0 : Tendsto (fun r ↦ ((φ r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hle_seq (r : ℕ) :
        ‖matCLM Bᵀ (adjointTrajectory A (η_seq (φ r)) τ)‖ ≤ ((φ r : ℝ) + 1)⁻¹ := by
      have hsc : matCLM Bᵀ (adjointTrajectory A (η_seq (φ r)) τ) =
          ‖ξ (φ r)‖⁻¹ • matCLM Bᵀ (adjointTrajectory A (ξ (φ r)) τ) := by
        simp only [η_seq, adjointTrajectory_def, map_smul]
      rw [hsc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hξ_pos (φ r)).le)]
      calc ‖ξ (φ r)‖⁻¹ * ‖matCLM Bᵀ (adjointTrajectory A (ξ (φ r)) τ)‖
          ≤ ‖ξ (φ r)‖⁻¹ * 1 := mul_le_mul_of_nonneg_left (hξ_mem (φ r) τ hτ)
            (inv_nonneg.mpr (hξ_pos (φ r)).le)
        _ = ‖ξ (φ r)‖⁻¹ := mul_one _
        _ ≤ ((φ r : ℝ) + 1)⁻¹ := (inv_anti₀ (by positivity) (hξ_gt (φ r)).le)
    have hle0 : ‖matCLM Bᵀ (adjointTrajectory A η τ)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hlim1 hlim0 (Eventually.of_forall hle_seq)
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  have hfin := finite_zeros_adjointTrajectory_mul_Icc hctrl hη_ne 0 s
  have hsub : Icc (0 : ℝ) s ⊆ {t ∈ Icc (0 : ℝ) s | matCLM Bᵀ (adjointTrajectory A η t) = 0} :=
    fun τ hτ ↦ ⟨hτ, hzero_on τ hτ⟩
  have hinf_Icc : (Icc (0 : ℝ) s).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ s / ((k : ℝ) + 1)) ?_ ?_
    · intro a b hab
      have h1 : (a : ℝ) + 1 = (b : ℝ) + 1 := by
        have hpos_a : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        have hpos_b : (0 : ℝ) < (b : ℝ) + 1 := by positivity
        have h := hab; dsimp only at h
        field_simp [hpos_a.ne', hpos_b.ne'] at h
        exact h.symm
      exact Nat.cast_injective (add_right_cancel h1)
    · intro k; exact ⟨by positivity, div_le_self hs.le (by linarith)⟩
  exact hinf_Icc (hfin.subset hsub)

/-- **Theorem 4 (`L1.tex:447–463`)**: when `E⁺ = ℝ^n` (`(-A).IsHurwitzStable`), a control
`u ∈ 𝒰_∞` steering `x₀` to `0` at time `T > 0` with `x(t; u) ≠ 0` on `[0, T)` is optimal for the
infinite-horizon problem if and only if there exists `p₀` satisfying the normal Pontryagin Maximum
Principle on `[0, ∞)` with `‖Bᵀ p(T)‖ = 1` and `‖Bᵀ p(T + τ)‖ ≤ 1` for all `τ ≥ 0`. -/
theorem optimalInf_iff_normalPMP_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    (hanti : (-A).IsHurwitzStable) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControlInf u)
    {T : ℝ} (hT : 0 < T) (hxT : stateTrajectory A B x₀ u T = 0)
    (hxne : ∀ t ∈ Ico (0 : ℝ) T, stateTrajectory A B x₀ u t ≠ 0) :
    IsOptimalInf A B x₀ u ↔
      ∃ p₀ : EuclideanSpace ℝ (Fin n),
        (∀ᵐ t ∂volume.restrict (Ici 0), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
          normalHamiltonian A B (adjointTrajectory A p₀ t)
            (stateTrajectory A B x₀ u t) v ≤
          normalHamiltonian A B (adjointTrajectory A p₀ t)
            (stateTrajectory A B x₀ u t) (u t)) ∧
        ‖matCLM Bᵀ (adjointTrajectory A p₀ T)‖ = 1 ∧
        ∀ τ : ℝ, 0 ≤ τ → ‖matCLM Bᵀ (adjointTrajectory A p₀ (T + τ))‖ ≤ 1 := by
  have hadj_shift (p : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
      adjointTrajectory A (adjointTrajectory A p a) b = adjointTrajectory A p (a + b) := by
    simp only [adjointTrajectory_def]
    rw [add_comm a b, neg_add, ← matCLM_exp_add]
  have hnonunit : HasNonUnitAdjoint A B :=
    hasNonUnitAdjoint_of_isSpectrallyHyperbolic hctrl (isSpectrallyHyperbolic_of_antiHurwitz hanti)
  constructor
  · intro hu_opt
    have hu_zero_ae : ∀ᵐ t ∂volume.restrict (Ioi T), u t = 0 := by
      let u' := extendControlByZero T u
      have hu'_adm : IsAdmissibleControlInf u' :=
        isAdmissibleControlInf_extendControlByZero (isAdmissibleControl_of_inf hu)
      have hu'_tend : Tendsto (stateTrajectory A B x₀ u') atTop (𝓝 0) :=
        tendsto_atTop_of_eventually_const (i₀ := T) fun t ht ↦
          stateTrajectory_extendControlByZero_eq_zero A B x₀ hT.le ht
            (isAdmissibleControl_of_inf hu) hxT
      have hcost_le : costInf u ≤ costFinite T u :=
        hu_opt.2.2.le.trans ((optCostInf_le_costInf hu'_adm hu'_tend).trans_eq
          (costInf_extendControlByZero hT.le u))
      have hunorm_int : IntegrableOn (fun t ↦ ‖u t‖) (Ici 0) := hu.1.norm
      have hsplit : costInf u = costFinite T u + ∫ t in Ioi T, ‖u t‖ := by
        rw [costInf_def, costFinite_def, intervalIntegral.integral_of_le hT.le,
          setIntegral_congr_set Ioc_ae_eq_Icc, ici_zero_eq_icc_union_ioi hT.le,
          setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Icc 0 T) (h2 : _ ∈ Ioi T) ↦
              not_lt.mpr h1.2 h2)
            measurableSet_Ioi (IntegrableOn.mono_set hunorm_int fun _ h ↦ h.1)
            (IntegrableOn.mono_set hunorm_int fun _ h ↦ hT.le.trans h.le)]
      have hunorm_ioi : IntegrableOn (fun t ↦ ‖u t‖) (Ioi T) :=
        IntegrableOn.mono_set (μ := volume) hunorm_int fun _ (hx : _ ∈ Ioi T) ↦ hT.le.trans hx.le
      have hint0 : (∫ t in Ioi T, ‖u t‖) = 0 :=
        le_antisymm (by linarith) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
      exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hunorm_ioi).mp hint0).mono fun _ h ↦
          norm_eq_zero.mp h
    have hx_geT : ∀ t ≥ T, stateTrajectory A B x₀ u t = 0 := by
      intro t ht
      have hsub :=
        Measure.restrict_mono (Ioc_subset_Ioi_self : Ioc T t ⊆ Ioi T) le_rfl (μ := volume)
      rw [stateTrajectory_eq_exp_sub_of_ae_zero A B x₀ hT.le ht (isAdmissibleControl_of_inf hu)
        (ae_mono hsub hu_zero_ae), hxT, map_zero]
    have h_ext (s : ℝ) (hs : 0 < s) :
        ∃ p_s : EuclideanSpace ℝ (Fin n),
          (∀ᵐ t ∂volume.restrict (Icc 0 (T + s)), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
            normalHamiltonian A B (adjointTrajectory A p_s t)
              (stateTrajectory A B x₀ u t) v ≤
            normalHamiltonian A B (adjointTrajectory A p_s t)
              (stateTrajectory A B x₀ u t) (u t)) ∧
          ‖matCLM Bᵀ (adjointTrajectory A p_s T)‖ = 1 ∧
          ∀ τ ∈ Icc (0 : ℝ) s, ‖matCLM Bᵀ (adjointTrajectory A p_s (T + τ))‖ ≤ 1 := by
      have hTs_pos : 0 < T + s := by linarith
      have hxTs : stateTrajectory A B x₀ u (T + s) = 0 := hx_geT (T + s) (by linarith)
      have hu_opt_Ts : ∀ v : ℝ → EuclideanSpace ℝ (Fin m),
          IsAdmissibleControl (T + s) v → stateTrajectory A B x₀ v (T + s) = 0 →
          costFinite (T + s) u ≤ costFinite (T + s) v := by
        intro v hv hxv
        have hv' := isAdmissibleControlInf_extendControlByZero hv
        have hxv' : Tendsto (stateTrajectory A B x₀ (extendControlByZero (T + s) v)) atTop (𝓝 0) :=
          tendsto_atTop_of_eventually_const (i₀ := T + s) fun t ht ↦
            stateTrajectory_extendControlByZero_eq_zero A B x₀ hTs_pos.le ht hv hxv
        exact (costFinite_le_costInf hTs_pos.le hu).trans
          (hu_opt.2.2.le.trans ((optCostInf_le_costInf hv' hxv').trans_eq
            (costInf_extendControlByZero hTs_pos.le v)))
      have hnot_abn : ¬ IsAbnormalExtremal A B (T + s) x₀ u := by
        rw [isAbnormalExtremal_iff_not_mem_attainableSet_lt hctrl hTs_pos
          (isAdmissibleControl_of_inf hu) hxTs]
        push Not; exact ⟨T, hT.le, by linarith, ⟨u, isAdmissibleControl_of_inf hu, hxT⟩⟩
      obtain ⟨_, _, p_s, hp_s⟩ :=
        (exists_extremal_of_optimalFinite hctrl hTs_pos (isAdmissibleControl_of_inf hu) hxTs
          hu_opt_Ts).resolve_right hnot_abn
      have hle_Icc : ∀ τ ∈ Icc (0 : ℝ) s, ‖matCLM Bᵀ (adjointTrajectory A p_s (T + τ))‖ ≤ 1 := by
        intro τ hτ
        by_contra hgt; push Not at hgt
        let U_open : Set ℝ :=
          Ioo T (T + s) ∩ {t : ℝ | 1 < ‖matCLM Bᵀ (adjointTrajectory A p_s t)‖}
        have hU_open : IsOpen U_open := isOpen_Ioo.inter
          (isOpen_lt continuous_const (continuous_adjointTrajectory_mul A B p_s).norm)
        have hU_ne : U_open.Nonempty := by
          have hcont : Continuous fun r : ℝ ↦ ‖matCLM Bᵀ (adjointTrajectory A p_s r)‖ :=
            (continuous_adjointTrajectory_mul A B p_s).norm
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
            (isOpen_lt continuous_const hcont) (T + τ) hgt
          let r0 : ℝ := if τ ≤ s / 2 then T + τ + min (δ / 2) (s / 4)
            else T + τ - min (δ / 2) (s / 4)
          have hr0_ball : r0 ∈ Metric.ball (T + τ) δ := by
            dsimp only [r0]; split_ifs
            · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
                abs_of_pos (show 0 < min (δ / 2) (s / 4) by positivity)]
              exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
            · rw [Metric.mem_ball, Real.dist_eq,
                abs_of_neg (by linarith [show 0 < min (δ / 2) (s / 4) by positivity])]
              linarith [min_le_left (δ / 2) (s / 4), half_lt_self hδ]
          have hr0_Ioo : r0 ∈ Ioo T (T + s) := by
            dsimp only [r0]; split_ifs with hhalf
            · exact ⟨by linarith [hτ.1, show 0 < min (δ / 2) (s / 4) by positivity],
                by linarith [min_le_right (δ / 2) (s / 4)]⟩
            · push Not at hhalf
              exact ⟨by linarith [min_le_right (δ / 2) (s / 4)],
                by linarith [hτ.2, show 0 < min (δ / 2) (s / 4) by positivity]⟩
          exact ⟨r0, hr0_Ioo, hball hr0_ball⟩
        have hU_sub_Icc : U_open ⊆ Icc 0 (T + s) := fun _ h ↦ ⟨by linarith [h.1.1], h.1.2.le⟩
        have hU_sub_Ioi : U_open ⊆ Ioi T := fun _ h ↦ h.1.1
        have hsub1 := Measure.restrict_mono hU_sub_Icc le_rfl (μ := volume)
        have hsub2 := Measure.restrict_mono hU_sub_Ioi le_rfl (μ := volume)
        have hae_U : ∀ᵐ t ∂volume.restrict U_open, False := by
          filter_upwards [ae_mono hsub1 hp_s, ae_mono hsub2 hu_zero_ae,
            ae_restrict_mem hU_open.measurableSet,
            ae_mono hsub1 (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
              hu.2 t ht.1)] with t hmax hu0 htU hut
          have heq := ((normalHamiltonian_max_iff A B _ _ hut).mp hmax).1 htU.2
          have hgt_t : 1 < ‖matCLM Bᵀ (adjointTrajectory A p_s t)‖ := htU.2
          have hqpos : 0 < ‖matCLM Bᵀ (adjointTrajectory A p_s t)‖ := by linarith
          have hnorm1 : ‖u t‖ = 1 := by
            rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqpos.le),
              inv_mul_cancel₀ hqpos.ne']
          rw [hu0, norm_zero] at hnorm1; exact zero_ne_one hnorm1
        have hvol0 : volume U_open = 0 := by
          simpa [Measure.restrict_apply' hU_open.measurableSet] using ae_iff.mp hae_U
        exact hU_open.measure_ne_zero volume hU_ne hvol0
      have heq1 : ‖matCLM Bᵀ (adjointTrajectory A p_s T)‖ = 1 := by
        refine le_antisymm (by simpa using hle_Icc 0 ⟨le_rfl, hs.le⟩) ?_
        by_contra hlt; push Not at hlt
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
          (isOpen_lt (continuous_adjointTrajectory_mul A B p_s).norm continuous_const) T hlt
        let ε : ℝ := min (δ / 2) (T / 2)
        have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos hT)
        have hε_lt_T : ε < T := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hT)
        have hIoc_sub_ball : Ioc (T - ε) T ⊆ Metric.ball T δ := fun t ht ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
          linarith [ht.1, min_le_left (δ / 2) (T / 2), half_lt_self hδ]
        have hIoc_sub_Icc : Ioc (T - ε) T ⊆ Icc 0 (T + s) := fun _ h ↦
          ⟨by linarith [h.1], by linarith [h.2]⟩
        have hu_zero_Ioc : ∀ᵐ t ∂volume.restrict (Ioc (T - ε) T), u t = 0 := by
          have hsub := Measure.restrict_mono hIoc_sub_Icc le_rfl (μ := volume)
          filter_upwards [ae_mono hsub hp_s, ae_restrict_mem measurableSet_Ioc,
            ae_mono hsub (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
              hu.2 t ht.1)] with t hmax ht hut
          exact ((normalHamiltonian_max_iff A B _ _ hut).mp hmax).2.1
            (hball (hIoc_sub_ball ht))
        have hx_sub_zero : stateTrajectory A B x₀ u (T - ε) = 0 := by
          have h1 := stateTrajectory_eq_exp_sub_of_ae_zero A B x₀ (by linarith : 0 ≤ T - ε)
            (by linarith : T - ε ≤ T) (isAdmissibleControl_of_inf hu) hu_zero_Ioc
          rw [hxT] at h1
          have h2 := congrArg (matCLM (exp (-(T - (T - ε)) • A))) h1.symm
          rw [matCLM_exp_neg_cancel, map_zero] at h2
          exact h2
        exact hxne (T - ε) ⟨by linarith, by linarith⟩ hx_sub_zero
      exact ⟨p_s, hp_s, heq1, hle_Icc⟩
    choose p_seq hp_max hp_norm1 hp_le using fun k : ℕ ↦ h_ext ((k : ℝ) + 1) (by positivity)
    let q_seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ adjointTrajectory A (p_seq k) T
    have hq_mem (k : ℕ) :
        q_seq k ∈ {ξ : EuclideanSpace ℝ (Fin n) |
          ∀ τ ∈ Icc (0 : ℝ) 1, ‖matCLM Bᵀ (adjointTrajectory A ξ τ)‖ ≤ 1} := fun τ hτ ↦ by
      rw [hadj_shift]
      exact hp_le k τ ⟨hτ.1, hτ.2.trans (by linarith)⟩
    obtain ⟨q_inf, hq_inf_mem, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_iff_isSeqCompact.mp ((isBounded_adjoint_ball hctrl zero_lt_one).isCompact_closure))
        (fun k ↦ subset_closure (hq_mem k))
    let p₀ : EuclideanSpace ℝ (Fin n) := adjointTrajectory A q_inf (-T)
    have hp₀_shift (t : ℝ) : adjointTrajectory A p₀ t = adjointTrajectory A q_inf (t - T) := by
      dsimp only [p₀]; rw [hadj_shift]; ring_nf
    have hp₀_T : adjointTrajectory A p₀ T = q_inf := by
      rw [hp₀_shift, sub_self]; simp [adjointTrajectory_def]
    refine ⟨p₀, ?_, ?_, ?_⟩
    · have hleft : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
          normalHamiltonian A B (adjointTrajectory A p₀ t)
            (stateTrajectory A B x₀ u t) v ≤
          normalHamiltonian A B (adjointTrajectory A p₀ t)
            (stateTrajectory A B x₀ u t) (u t) := by
        have hsub (r : ℕ) := Measure.restrict_mono
          (Icc_subset_Icc_right (by linarith : T ≤ T + ((φ r : ℝ) + 1)) :
            Icc (0 : ℝ) T ⊆ Icc 0 (T + ((φ r : ℝ) + 1)))
          le_rfl (μ := volume)
        have hall : ∀ r : ℕ, ∀ᵐ t ∂volume.restrict (Icc 0 T),
            ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
              normalHamiltonian A B (adjointTrajectory A (p_seq (φ r)) t)
                (stateTrajectory A B x₀ u t) v ≤
              normalHamiltonian A B (adjointTrajectory A (p_seq (φ r)) t)
                (stateTrajectory A B x₀ u t) (u t) :=
          fun r ↦ ae_mono (hsub r) (hp_max (φ r))
        filter_upwards [ae_all_iff.mpr hall] with t ht v hv
        have hlim_q : Tendsto (fun r ↦ adjointTrajectory A (p_seq (φ r)) t) atTop
            (𝓝 (adjointTrajectory A p₀ t)) := by
          have heq_r (r : ℕ) : adjointTrajectory A (p_seq (φ r)) t =
              adjointTrajectory A (q_seq (φ r)) (t - T) := by
            dsimp only [q_seq]; rw [hadj_shift]; ring_nf
          simp_rw [heq_r, hp₀_shift]
          exact ((matCLM (exp ((-(t - T)) • Aᵀ))).continuous.tendsto q_inf).comp hφ_tend
        have hcont_H (w : EuclideanSpace ℝ (Fin m)) :
            Continuous fun p : EuclideanSpace ℝ (Fin n) ↦
              normalHamiltonian A B p (stateTrajectory A B x₀ u t) w := by
          simp_rw [normalHamiltonian_eq_add]
          have h1 : Continuous fun p : EuclideanSpace ℝ (Fin n) ↦
              ⟪p, matCLM A (stateTrajectory A B x₀ u t)⟫_ℝ :=
            (continuous_id (X := EuclideanSpace ℝ (Fin n))).inner
              (continuous_const (y := matCLM A (stateTrajectory A B x₀ u t)))
          have h2 : Continuous fun p : EuclideanSpace ℝ (Fin n) ↦ ⟪matCLM Bᵀ p, w⟫_ℝ :=
            (matCLM Bᵀ).continuous.inner (continuous_const (y := w))
          exact h1.add (h2.sub (continuous_const (y := ‖w‖)))
        exact le_of_tendsto_of_tendsto ((hcont_H v).continuousAt.tendsto.comp hlim_q)
          ((hcont_H (u t)).continuousAt.tendsto.comp hlim_q)
          (Eventually.of_forall fun r ↦ ht r v hv)
      have hright : ∀ᵐ t ∂volume.restrict (Ioi T), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
          normalHamiltonian A B (adjointTrajectory A p₀ t)
            (stateTrajectory A B x₀ u t) v ≤
          normalHamiltonian A B (adjointTrajectory A p₀ t)
            (stateTrajectory A B x₀ u t) (u t) := by
        filter_upwards [hu_zero_ae, ae_restrict_mem measurableSet_Ioi] with t hu0 (ht : T < t) v hv
        rw [hu0]
        have hle1 : ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ ≤ 1 := by
          have hsub_nn : 0 ≤ t - T := by linarith
          have h1 : ‖matCLM Bᵀ (adjointTrajectory A q_inf (t - T))‖ ≤ 1 := by
            have hlim : Tendsto (fun r ↦ ‖matCLM Bᵀ (adjointTrajectory A (q_seq (φ r)) (t - T))‖)
                atTop (𝓝 ‖matCLM Bᵀ (adjointTrajectory A q_inf (t - T))‖) :=
              (((matCLM Bᵀ).comp (matCLM (exp ((-(t - T)) • Aᵀ)))).continuous.norm.tendsto
                q_inf).comp hφ_tend
            refine le_of_tendsto hlim ?_
            obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp
              ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop) :
                Tendsto (fun r ↦ (φ r : ℝ)) atTop atTop) (t - T))
            filter_upwards [eventually_ge_atTop N] with r hr
            have hN' : t - T ≤ (φ r : ℝ) := hN r hr
            dsimp only [q_seq]; rw [hadj_shift]
            exact hp_le (φ r) (t - T) ⟨hsub_nn, by linarith⟩
          rwa [hp₀_shift]
        rw [normalHamiltonian_eq_add, normalHamiltonian_eq_add,
          inner_zero_right, norm_zero, sub_zero, add_le_add_iff_left]
        have h1 : inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) v ≤ ‖v‖ :=
          (real_inner_le_norm _ v).trans (mul_le_of_le_one_left (norm_nonneg v) hle1)
        linarith
      rw [ici_zero_eq_icc_union_ioi hT.le, ae_restrict_union_iff]
      exact ⟨hleft, hright⟩
    · rw [hp₀_T]
      have hlim : Tendsto (fun r ↦ ‖matCLM Bᵀ (q_seq (φ r))‖) atTop (𝓝 ‖matCLM Bᵀ q_inf‖) :=
        ((matCLM Bᵀ).continuous.norm.tendsto q_inf).comp hφ_tend
      have hconst : (fun r ↦ ‖matCLM Bᵀ (q_seq (φ r))‖) = fun _ ↦ 1 :=
        funext fun r ↦ hp_norm1 (φ r)
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · intro τ hτ
      rw [hp₀_shift, add_sub_cancel_left]
      have hlim : Tendsto (fun r ↦ ‖matCLM Bᵀ (adjointTrajectory A (q_seq (φ r)) τ)‖)
          atTop (𝓝 ‖matCLM Bᵀ (adjointTrajectory A q_inf τ)‖) :=
        (((matCLM Bᵀ).comp (matCLM (exp ((-τ) • Aᵀ)))).continuous.norm.tendsto q_inf).comp hφ_tend
      refine le_of_tendsto hlim ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop) :
          Tendsto (fun r ↦ (φ r : ℝ)) atTop atTop) τ)
      filter_upwards [eventually_ge_atTop N] with r hr
      have hN' : τ ≤ (φ r : ℝ) := hN r hr
      dsimp only [q_seq]; rw [hadj_shift]
      exact hp_le (φ r) τ ⟨hτ, by linarith⟩
  · rintro ⟨p₀, hpmp, hnorm1, hle_tail⟩
    have hp₀ : p₀ ≠ 0 := fun h0 ↦ by
      simp [h0, adjointTrajectory_def] at hnorm1
    have hu_zero_ae : ∀ᵐ t ∂volume.restrict (Ioi T), u t = 0 := by
      have hsub :=
        Measure.restrict_mono (Ioi_subset_Ici (a := T) (b := 0) hT.le) le_rfl (μ := volume)
      filter_upwards [ae_mono hsub hpmp, ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (norm_adjoint_mul_ne_one_ae' hnonunit hp₀)] with t hmax (ht : T < t) hne1
      have hle1 : ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ ≤ 1 := by
        simpa [add_sub_cancel] using hle_tail (t - T) (sub_nonneg.mpr ht.le)
      exact ((normalHamiltonian_max_iff A B _ _ (hu.2 t (hT.le.trans ht.le))).mp hmax).2.1
        (lt_of_le_of_ne hle1 hne1)
    have hx_tend : Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) :=
      tendsto_atTop_of_eventually_const (i₀ := T) fun t ht ↦
        (stateTrajectory_eq_exp_sub_of_ae_zero A B x₀ hT.le ht (isAdmissibleControl_of_inf hu)
          (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hu_zero_ae)).trans
          (by rw [hxT, map_zero])
    refine ⟨hu, hx_tend, le_antisymm ?_ (optCostInf_le_costInf hu hx_tend)⟩
    refine le_csInf ?_ ?_
    · exact ⟨costInf u, u, ⟨hu, hx_tend⟩, rfl⟩
    · rintro _ ⟨w, ⟨hw, hxw⟩, rfl⟩
      obtain ⟨hI_u, heq_u⟩ := integral_Ici_inner_adjoint_mul_eq B hanti p₀ hu hx_tend
      obtain ⟨hI_w, heq_w⟩ := integral_Ici_inner_adjoint_mul_eq B hanti p₀ hw hxw
      have hae_le : (fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (w t) - ‖w t‖) ≤ᵐ[
          volume.restrict (Ici 0)]
          fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (u t) - ‖u t‖ := by
        filter_upwards [hpmp, ae_restrict_mem measurableSet_Ici] with t hmax ht
        have h1 := hmax (w t) (hw.2 t ht)
        rw [normalHamiltonian_eq_add, normalHamiltonian_eq_add] at h1; linarith
      have hint_le := integral_mono_ae (hI_w.sub hw.1.norm) (hI_u.sub hu.1.norm) hae_le
      simp only [Pi.sub_apply] at hint_le
      rw [integral_sub hI_w hw.1.norm, integral_sub hI_u hu.1.norm, heq_w, heq_u] at hint_le
      change inner ℝ p₀ (-x₀) - costInf w ≤ inner ℝ p₀ (-x₀) - costInf u at hint_le
      linarith

/-- Corollary of Theorem 4 when `u` vanishes identically on `(T, ∞)`: infinite-horizon optimality
is equivalent to normal Pontryagin maximization on `[0, T]` with `‖Bᵀ p(T)‖ = 1` and
`‖Bᵀ p(T + τ)‖ ≤ 1` for all `τ ≥ 0`. -/
theorem optimalInf_iff_isNormalExtremal_of_antiHurwitz_of_eq_zero_gt
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hanti : (-A).IsHurwitzStable)
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControlInf u) {T : ℝ} (hT : 0 < T)
    (hxT : stateTrajectory A B x₀ u T = 0)
    (hxne : ∀ t ∈ Ico (0 : ℝ) T, stateTrajectory A B x₀ u t ≠ 0)
    (hu_zero : ∀ t > T, u t = 0) :
    IsOptimalInf A B x₀ u ↔
      ∃ p₀ : EuclideanSpace ℝ (Fin n),
        (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
          normalHamiltonian A B (adjointTrajectory A p₀ t)
            (stateTrajectory A B x₀ u t) v ≤
          normalHamiltonian A B (adjointTrajectory A p₀ t)
            (stateTrajectory A B x₀ u t) (u t)) ∧
        ‖matCLM Bᵀ (adjointTrajectory A p₀ T)‖ = 1 ∧
        ∀ τ : ℝ, 0 ≤ τ → ‖matCLM Bᵀ (adjointTrajectory A p₀ (T + τ))‖ ≤ 1 := by
  rw [optimalInf_iff_normalPMP_of_antiHurwitz hctrl hanti hu hT hxT hxne]
  constructor
  · rintro ⟨p₀, hpmp, h1, htail⟩
    have hsub := Measure.restrict_mono (show Icc (0 : ℝ) T ⊆ Ici 0 from fun _ h ↦ h.1) le_rfl
      (μ := volume)
    exact ⟨p₀, ae_mono hsub hpmp, h1, htail⟩
  · rintro ⟨p₀, hpmp_Icc, h1, htail⟩
    refine ⟨p₀, ?_, h1, htail⟩
    have hright : ∀ᵐ t ∂volume.restrict (Ioi T), ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
        normalHamiltonian A B (adjointTrajectory A p₀ t)
          (stateTrajectory A B x₀ u t) v ≤
        normalHamiltonian A B (adjointTrajectory A p₀ t)
          (stateTrajectory A B x₀ u t) (u t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T < t) v hv
      rw [hu_zero t ht, normalHamiltonian_eq_add, normalHamiltonian_eq_add,
        inner_zero_right, norm_zero, sub_zero, add_le_add_iff_left]
      have hle1 : ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ ≤ 1 := by
        simpa [add_sub_cancel] using htail (t - T) (sub_nonneg.mpr ht.le)
      have h1 : inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) v ≤ ‖v‖ :=
        (real_inner_le_norm _ v).trans (mul_le_of_le_one_left (norm_nonneg v) hle1)
      linarith
    rw [ici_zero_eq_icc_union_ioi hT.le, ae_restrict_union_iff]
    exact ⟨hpmp_Icc, hright⟩

end LemmaThreeAndTheoremFour

end Papers.arxiv_2404_07913
