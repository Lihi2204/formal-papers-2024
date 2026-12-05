module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.RAMConvergenceBase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Convergence of the Relaxed Alternating Minimization (RAM) Scheme and Algorithm 2

Sections 3–5 of the Relaxed Alternating Minimization (RAM) convergence analysis (`\label{sec: RAM}`,
`\label{th:RAM}`, `\label{alg: RAM}`, and Appendix `\label{proof:BA Convergence Approximate}` in
`main.tex` lines 436–460, 514–537, and 1047–1122):
1. Full-sequence RAM convergence (`ram_full_convergence_with`, `ram_full_convergence`, `th_RAMWith`,
   `th_RAM`) via summable Bregman errors and quasi-Fejér monotonicity under standard Lean axioms.
2. Smooth $C^2$ Bregman quadratic bound (`pmfFDivBregman_le_mul_norm_sq`,
   `pmfFDivBregman_le_mul_pi_norm_sq`), $C^2$ linear-rate convergence
   (`th_RAM_of_linear_error_rate`, `th_RAM_of_lagged_contraction`), general convex subgradient
   $\ell_1$ linear-rate convergence (`th_RAM_of_linear_error_rate_with`,
   `th_RAM_of_lagged_contraction_with`), and nonsmooth total-variation (`fTV`) instantiations
   (`th_RAM_fTV`, `th_RAM_fTV_of_linear_error_rate`).
3. Algorithm 2 (`alg: RAM`) stopping error `ramStoppingErrorWith` / `ramStoppingError`,
   nonnegativity, exact upper/lower rate gap `R_U - R_L = ω`, Bregman-repaired rate bracket
   (`ram_alg2_rate_bounds_and_gap_with`, `ram_alg2_rate_bounds_and_gap`,
   `ram_alg2_rate_bounds_and_gap_fTV`), and termination convergence.

## Formalization notes
* In `\label{th:RAM}` (`line 449`) and `\label{proof:BA Convergence Approximate}`
  (`lines 1070–1073, 1114`), the paper inconsistently omits tildes on $\tilde{q}_Y^{(n+1)}$ and
  drops the multiplier $s_P$ on line 1114; the exact error term is
  $s_P B_{f, \partial f}(\tilde{q}_Y^{(n+1)} \Vert v[\tilde{q}_Y^{(n)}]; p_X)$. Also `v` must be
  strictly positive so $p_X(y)/v(y)$ is defined, and in `alg: RAM` the general-RAM rate lower bound
  requires subtracting $s_P B_{f, \partial f}(\tilde{q}_Y \Vert v; p_X)$
  (`ram_alg2_rate_bounds_and_gap_with`). -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 3. Full-Sequence RAM Convergence (`\label{th:RAM}`, `main.tex` L439–450, 1118–1122) -/

section RAMConvergenceMain
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma tendsto_atTop_of_antitone_of_subseq_ram {a : ℕ → ℝ} {φ : ℕ → ℕ} {L : ℝ}
    (ha : Antitone a) (hφ : StrictMono φ) (hsub : Tendsto (a ∘ φ) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  rw [tendsto_order]; refine ⟨fun b hb ↦ Eventually.of_forall fun n ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsub.eventually (Ioi_mem_nhds hb))
    exact (hk₀ (max k₀ n) (le_max_left k₀ n)).trans_le
      (ha ((le_max_right k₀ n).trans (hφ.id_le (max k₀ n))))
  · obtain ⟨k, hk⟩ := (hsub.eventually (Iio_mem_nhds hb)).exists
    exact (eventually_ge_atTop (φ k)).mono fun n hn ↦ (ha hn).trans_lt hk

private lemma quasi_fejer_tendsto_zero {Δ ε : ℕ → ℝ} {φ : ℕ → ℕ}
    (hΔ_nn : ∀ n, 0 ≤ Δ n) (hε_nn : ∀ n, 0 ≤ ε n) (hstep : ∀ n, Δ (n + 1) ≤ Δ n + ε n)
    (hε_sum : Summable ε) (hφ : StrictMono φ) (hsub : Tendsto (Δ ∘ φ) atTop (𝓝 0)) :
    Tendsto Δ atTop (𝓝 0) := by
  let S : ℝ := ∑' k, ε k
  let Φ (n : ℕ) : ℝ := Δ n + (S - ∑ k ∈ Finset.range n, ε k)
  have hΦ_anti : Antitone Φ := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [Φ]; rw [Finset.sum_range_succ]; linarith [hstep n]
  have hΦ_sub : Tendsto (Φ ∘ φ) atTop (𝓝 0) := by
    have ht := hsub.add
      ((tendsto_const_nhds (x := S)).sub (hε_sum.tendsto_sum_tsum_nat.comp hφ.tendsto_atTop))
    rw [sub_self, add_zero] at ht; exact ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_atTop_of_antitone_of_subseq_ram hΦ_anti hφ hΦ_sub) hΔ_nn fun n ↦ by
      dsimp only [Φ, S]; linarith [hε_sum.sum_le_tsum (Finset.range n) fun k _ ↦ hε_nn k]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma channelMutualInfoNat_eq_negMulLog_ram (p_X : PMF X) (Q : DiscreteChannel X X) :
    channelMutualInfoNat p_X Q =
      (∑ y : X, Real.negMulLog (∑ x : X, (p_X x).toReal * (Q x y).toReal)) -
        ∑ x : X, ∑ y : X, (p_X x).toReal * Real.negMulLog (Q x y).toReal := by
  rw [channelMutualInfoNat_def, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x y ↦ (p_X x).toReal * Real.negMulLog (Q x y).toReal), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; set qy := (channelOutputPMF p_X Q y).toReal
  have hqy_sum : qy = ∑ x : X, (p_X x).toReal * (Q x y).toReal :=
    toReal_channelOutputPMF_apply p_X Q y
  rw [← hqy_sum]; by_cases hqy0 : qy = 0
  · have hterm0 (x : X) : (p_X x).toReal * (Q x y).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp (hqy_sum.symm.trans hqy0) x
        (Finset.mem_univ x)
    rw [Finset.sum_eq_zero fun x _ ↦ by rw [hterm0 x, zero_mul], Finset.sum_eq_zero fun x _ ↦ by
      rcases mul_eq_zero.mp (hterm0 x) with hp0 | hQ0 <;> [simp [hp0]; simp [hQ0]]]
    simp [hqy0]
  · have hsplit (x : X) : (p_X x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / qy) =
        -(p_X x).toReal * Real.negMulLog (Q x y).toReal -
          (p_X x).toReal * (Q x y).toReal * Real.log qy := by
      by_cases hQ0 : (Q x y).toReal = 0; · simp [hQ0]
      rw [Real.log_div hQ0 hqy0, Real.negMulLog]; ring
    simp_rw [hsplit]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hqy_sum, Real.negMulLog]
    simp only [neg_mul, Finset.sum_neg_distrib]; ring

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma tendsto_expectedDistortion_of_tendsto (p_X : PMF X) (d : X → X → ℝ)
    {QSeq : ℕ → DiscreteChannel X X} {Qlim : DiscreteChannel X X}
    (hQ : ∀ x y, Tendsto (fun n ↦ (QSeq n x y).toReal) atTop (𝓝 (Qlim x y).toReal)) :
    Tendsto (fun n ↦ expectedDistortion p_X (QSeq n) d) atTop
      (𝓝 (expectedDistortion p_X Qlim d)) := by
  simp_rw [expectedDistortion_def]
  exact tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_finsetSum Finset.univ fun y _ ↦
    (tendsto_const_nhds.mul (hQ x y)).mul tendsto_const_nhds

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma tendsto_channelMutualInfoNat_of_tendsto (p_X : PMF X)
    {QSeq : ℕ → DiscreteChannel X X} {Qlim : DiscreteChannel X X}
    (hQ : ∀ x y, Tendsto (fun n ↦ (QSeq n x y).toReal) atTop (𝓝 (Qlim x y).toReal)) :
    Tendsto (fun n ↦ channelMutualInfoNat p_X (QSeq n)) atTop
      (𝓝 (channelMutualInfoNat p_X Qlim)) := by
  simp_rw [channelMutualInfoNat_eq_negMulLog_ram p_X]
  exact (tendsto_finsetSum Finset.univ fun y _ ↦
    Real.continuous_negMulLog.continuousAt.tendsto.comp
      (tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_const_nhds.mul (hQ x y))).sub
    (tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_finsetSum Finset.univ fun y _ ↦
      tendsto_const_nhds.mul (Real.continuous_negMulLog.continuousAt.tendsto.comp (hQ x y)))

/-- **Subgradient-parameterized full-sequence RAM convergence core** (`\label{th:RAM}`):
without differentiability of `f`, extracts a globally optimal cluster point `Q_inf` and
establishes full-sequence channel convergence `ramChannelSeqWith → Q_inf`. -/
theorem ram_full_convergence_with {f df : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdf : IsConvexSubgradOn f df (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0)
    (hv : ∀ n y, 0 < v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y)
    (hsum : Summable (fun n ↦ s_P * pmfFDivBregmanWith f df p_X
      (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)))) :
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      ENNReal.ofReal s_P * pmfFDiv f p_X h_inf ≠ ⊤ ∧
      (∀ (Q : DiscreteChannel X X) (h : PMF X),
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q_inf h_inf ≤
          rdpfDoubleObj d f p_X 0 0 s_D s_P Q h) ∧
      (∀ x y, Tendsto (fun n ↦ (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y).toReal) atTop
        (𝓝 (Q_inf x y).toReal)) := by
  let _ : Nonempty X := ⟨p_X.support_nonempty.some⟩
  let S : Set (X → X → ℝ) := {W | (∀ x y, 0 ≤ W x y) ∧ ∀ x, ∑ y : X, W x y = 1}
  have hcoord (x y : X) : Continuous (fun W : X → X → ℝ ↦ W x y) :=
    (continuous_apply y).comp (continuous_apply (i := x))
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {W : X → X → ℝ | ∀ x y, 0 ≤ W x y} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le continuous_const (hcoord x y)
    have h2 : IsClosed {W : X → X → ℝ | ∀ x, ∑ y : X, W x y = 1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦
        isClosed_eq (continuous_finsetSum Finset.univ fun y _ ↦ hcoord x y) continuous_const
    exact h1.inter h2
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ : X ↦ isCompact_univ_pi fun _ : X ↦ isCompact_Icc).of_isClosed_subset
      hS_closed fun W hW x _ y _ ↦ ⟨hW.1 x y,
        (Finset.single_le_sum (fun y' _ ↦ hW.1 x y') (Finset.mem_univ y)).trans_eq (hW.2 x)⟩
  obtain ⟨W_inf, hW_inf, φ, hφ_mono, hφ_tend⟩ := hS_compact.tendsto_subseq
    fun n ↦ ⟨fun _ _ ↦ ENNReal.toReal_nonneg,
      fun x ↦ (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x).sum_toReal_eq_one⟩
  let Q_inf : DiscreteChannel X X :=
    fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (W_inf x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hW_inf.1 x y, hW_inf.2 x, ENNReal.ofReal_one])
  have hφ_coord (x y : X) :
      Tendsto (fun k ↦ (ramChannelSeqWith d f df p_X s_D s_P v h₀ (φ k) x y).toReal) atTop
        (𝓝 (Q_inf x y).toReal) := by
    have hq : (Q_inf x y).toReal = W_inf x y := ENNReal.toReal_ofReal (hW_inf.1 x y)
    rw [hq]; exact ((hcoord x y).tendsto W_inf).comp hφ_tend
  set h_inf := channelOutputPMF p_X Q_inf
  obtain ⟨Q₀, _, h₀_marg, h₀_fin, h₀_min⟩ :=
    exists_minimizer_rdpfDoubleObj hf hf1 d 0 0 s_D hsP p_X
  have h₀_fin' : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q₀) ≠ ⊤ :=
    h₀_marg ▸ h₀_fin
  have h₀_min' : ∀ Q h, rdpfDoubleObj d f p_X 0 0 s_D s_P Q₀ (channelOutputPMF p_X Q₀) ≤
      rdpfDoubleObj d f p_X 0 0 s_D s_P Q h := h₀_marg ▸ h₀_min
  set Vstar := rdpfDoubleObjReal d f p_X 0 0 s_D s_P Q₀ (channelOutputPMF p_X Q₀)
  have hW_tend := tendsto_ramWSeqWith hf hf1 hdf d s_D hsP v hp hh₀ h₀_fin' h₀_min' hv hsum
  let MSeq (n : ℕ) : ℝ := rdpfDoubleObjReal d f p_X 0 0 s_D s_P
    (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)
    (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))
  have hfin_n (n : ℕ) : ENNReal.ofReal s_P * pmfFDiv f p_X
      (channelOutputPMF p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)) ≠ ⊤ := by
    rw [channelOutputPMF_ramChannelSeqWith]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp
        (ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ (n + 1))).1
  have hM_lo (n : ℕ) : Vstar ≤ MSeq n := by
    have hKL_0 : channelKL p_X Q₀ (channelOutputPMF p_X Q₀) ≠ ⊤ := by
      rw [← channelMutualInfoENN_eq_channelKL_outputPMF]
      exact channelMutualInfoENN_ne_top p_X Q₀
    have hKL_n : channelKL p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)
        (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1)) ≠ ⊤ := by
      rw [← channelOutputPMF_ramChannelSeqWith, ← channelMutualInfoENN_eq_channelKL_outputPMF]
      exact channelMutualInfoENN_ne_top p_X _
    have hE := h₀_min' (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)
      (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))
    rwa [rdpfDoubleObj_eq_coe d f p_X 0 0 hsP hKL_0 h₀_fin',
      rdpfDoubleObj_eq_coe d f p_X 0 0 hsP hKL_n (hfin_n n), EReal.coe_le_coe_iff] at hE
  have hM_hi (n : ℕ) : MSeq n ≤ ramWSeqWith d f df p_X s_D s_P v h₀ n := by
    set Qn := ramChannelSeqWith d f df p_X s_D s_P v h₀ n
    set hn := ramMarginalSeqWith d f df p_X s_D s_P v h₀ n
    set hn1 := ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1)
    have hmarg : channelOutputPMF p_X Qn = hn1 := channelOutputPMF_ramChannelSeqWith ..
    have hkl_ne : klDiv hn1.toMeasure hn.toMeasure ≠ ⊤ := klDiv_ne_top
      (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by
        rw [hn.toMeasure_apply_singleton y (measurableSet_singleton y)]
        exact ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ n y) Integrable.of_finite
    have hgold := channelKL_eq_channelMutualInfoENN_add_klDiv p_X Qn hn
    rw [hmarg] at hgold
    have hkl_hn : (channelKL p_X Qn hn).toReal =
        (channelMutualInfoENN p_X Qn).toReal + (klDiv hn1.toMeasure hn.toMeasure).toReal := by
      rw [hgold, ENNReal.toReal_add (channelMutualInfoENN_ne_top p_X Qn) hkl_ne]
    have hkl_hn1 : (channelKL p_X Qn hn1).toReal = (channelMutualInfoENN p_X Qn).toReal := by
      rw [← hmarg, ← channelMutualInfoENN_eq_channelKL_outputPMF]
    rw [ramWSeqWith_eq_doubleObjReal df hf hf1 d s_D s_P v hp hh₀ n (hv n)]
    dsimp only [MSeq]; rw [rdpfDoubleObjReal_def, rdpfDoubleObjReal_def, hkl_hn, hkl_hn1]
    linarith [ENNReal.toReal_nonneg (a := klDiv hn1.toMeasure hn.toMeasure)]
  have hM_sub :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW_tend hM_lo hM_hi).comp
      hφ_mono.tendsto_atTop
  have hmi_sub := tendsto_channelMutualInfoNat_of_tendsto p_X hφ_coord
  have hdist_sub := tendsto_expectedDistortion_of_tendsto p_X d hφ_coord
  have hmarg_sub (y : X) :
      Tendsto (fun k ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (φ k + 1) y).toReal)
        atTop (𝓝 (h_inf y).toReal) := by
    have heq (k : ℕ) : (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (φ k + 1) y).toReal =
        ∑ x : X, (p_X x).toReal *
          (ramChannelSeqWith d f df p_X s_D s_P v h₀ (φ k) x y).toReal := by
      rw [← channelOutputPMF_ramChannelSeqWith d f df p_X s_D s_P v h₀ (φ k),
        toReal_channelOutputPMF_apply]
    simp_rw [heq]; dsimp only [h_inf]; rw [toReal_channelOutputPMF_apply]
    exact tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_const_nhds.mul (hφ_coord x y)
  have hfdiv_sub := tendsto_pmfFDiv_of_tendsto hf hf1 hp hmarg_sub
  have hinf_opt : ENNReal.ofReal s_P * pmfFDiv f p_X h_inf ≠ ⊤ ∧
      rdpfDoubleObjReal d f p_X 0 0 s_D s_P Q_inf h_inf = Vstar := by
    have hMeq (k : ℕ) : MSeq (φ k) =
        channelMutualInfoNat p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ (φ k)) +
          s_D * expectedDistortion p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ (φ k)) d +
          s_P * pmfFDivReal f p_X
            (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (φ k + 1)) := by
      have hkl_eq : (channelKL p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ (φ k))
            (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (φ k + 1))).toReal =
          channelMutualInfoNat p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ (φ k)) := by
        rw [← channelOutputPMF_ramChannelSeqWith, ← channelMutualInfoENN_eq_channelKL_outputPMF,
          toReal_channelMutualInfoENN]
      dsimp only [MSeq]
      rw [rdpfDoubleObjReal_def, hkl_eq, channelOutputPMF_ramChannelSeqWith]
      ring
    rcases hsP.eq_or_lt with rfl | hsP_pos
    · refine ⟨by simp, ?_⟩
      have hM_lim : Tendsto (MSeq ∘ φ) atTop
          (𝓝 (channelMutualInfoNat p_X Q_inf + s_D * expectedDistortion p_X Q_inf d)) :=
        (hmi_sub.add (hdist_sub.const_mul s_D)).congr fun k ↦ by
          dsimp only [Function.comp_def]; rw [hMeq k, zero_mul, add_zero]
      have hVeq := tendsto_nhds_unique hM_sub hM_lim
      rw [rdpfDoubleObjReal_def, ← channelMutualInfoENN_eq_channelKL_outputPMF,
        toReal_channelMutualInfoENN]; linarith
    · set R : ℝ := (Vstar - channelMutualInfoNat p_X Q_inf -
          s_D * expectedDistortion p_X Q_inf d) / s_P
      have hdiv_real_sub : Tendsto (fun k ↦ pmfFDivReal f p_X
          (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (φ k + 1))) atTop (𝓝 R) :=
        (((hM_sub.sub hmi_sub).sub (hdist_sub.const_mul s_D)).div_const s_P).congr fun k ↦ by
          dsimp only [Function.comp_def]; rw [hMeq k]; field_simp [hsP_pos.ne']; ring
      have henn_sub : Tendsto (fun k ↦ pmfFDiv f p_X
          (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (φ k + 1)))
          atTop (𝓝 (ENNReal.ofReal R)) :=
        ((ENNReal.continuous_ofReal.tendsto R).comp hdiv_real_sub).congr fun k ↦ by
          have hfin_k := (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp
            (ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ (φ k + 1))).1
          dsimp only [Function.comp_def]; rw [pmfFDivReal_def, ENNReal.ofReal_toReal hfin_k]
      have hdiv_eq : pmfFDiv f p_X h_inf = ENNReal.ofReal R :=
        tendsto_nhds_unique hfdiv_sub henn_sub
      have hR_nn : 0 ≤ R := ge_of_tendsto hdiv_real_sub
        (Eventually.of_forall fun _ ↦ pmfFDivReal_nonneg ..)
      refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hdiv_eq ▸ ENNReal.ofReal_ne_top), ?_⟩
      rw [rdpfDoubleObjReal_def, ← channelMutualInfoENN_eq_channelKL_outputPMF,
        toReal_channelMutualInfoENN, pmfFDivReal_def, hdiv_eq, ENNReal.toReal_ofReal hR_nn]
      dsimp only [R]; field_simp [hsP_pos.ne']; ring
  have hmin_inf : ∀ Q h, rdpfDoubleObj d f p_X 0 0 s_D s_P Q_inf h_inf ≤
      rdpfDoubleObj d f p_X 0 0 s_D s_P Q h := fun Q h ↦ by
    have hKL_inf : channelKL p_X Q_inf h_inf ≠ ⊤ := by
      rw [← channelMutualInfoENN_eq_channelKL_outputPMF]
      exact channelMutualInfoENN_ne_top p_X Q_inf
    have hKL_0 : channelKL p_X Q₀ (channelOutputPMF p_X Q₀) ≠ ⊤ := by
      rw [← channelMutualInfoENN_eq_channelKL_outputPMF]
      exact channelMutualInfoENN_ne_top p_X Q₀
    rw [rdpfDoubleObj_eq_coe d f p_X 0 0 hsP hKL_inf hinf_opt.1, hinf_opt.2,
      ← rdpfDoubleObj_eq_coe d f p_X 0 0 hsP hKL_0 h₀_fin']
    exact h₀_min' Q h
  have hkl_sub :
      Tendsto (fun k ↦ ramKlStarWith d f df p_X s_D s_P v h₀ Q_inf (φ k)) atTop (𝓝 0) := by
    have hsum_eq (k : ℕ) : ramKlStarWith d f df p_X s_D s_P v h₀ Q_inf (φ k) =
        ∑ x : X, ∑ y : X, (p_X x).toReal * (Q_inf x y).toReal *
          Real.log ((Q_inf x y).toReal /
            (ramChannelSeqWith d f df p_X s_D s_P v h₀ (φ k) x y).toReal) := by
      rw [ramKlStarWith_apply]
      exact (channelJointKL_ne_top_and_eq_sum p_X Q_inf
        (ramChannelSeqWith_pos d f df p_X s_D s_P v hh₀ (φ k))).2
    rw [show (0 : ℝ) = ∑ _x : X, (0 : ℝ) by simp]; simp_rw [hsum_eq]
    refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
    rw [show (0 : ℝ) = ∑ _y : X, (0 : ℝ) by simp]
    refine tendsto_finsetSum Finset.univ fun y _ ↦ ?_
    by_cases hQxy : Q_inf x y = 0
    · simp [hQxy]
    · have hQ_pos := ENNReal.toReal_pos hQxy ((Q_inf x).apply_ne_top y)
      have hlog : Tendsto (fun k ↦ Real.log ((Q_inf x y).toReal /
          (ramChannelSeqWith d f df p_X s_D s_P v h₀ (φ k) x y).toReal)) atTop (𝓝 0) := by
        have ht := (Real.continuousAt_log (div_pos hQ_pos hQ_pos).ne').tendsto.comp
          (tendsto_const_nhds.div (hφ_coord x y) hQ_pos.ne')
        rwa [div_self hQ_pos.ne', Real.log_one] at ht
      have hm := (tendsto_const_nhds (x := (p_X x).toReal * (Q_inf x y).toReal)).mul hlog
      rwa [mul_zero] at hm
  have hkl_tend :
      Tendsto (fun n ↦ ramKlStarWith d f df p_X s_D s_P v h₀ Q_inf n) atTop (𝓝 0) :=
    quasi_fejer_tendsto_zero (ramKlStarWith_nonneg d f df p_X s_D s_P v h₀ Q_inf)
      (fun n ↦ mul_nonneg hsP (pmfFDivBregmanWith_nonneg_of_forall_ne_zero hf hf1 hdf hp
        (ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ (n + 2)) (hv (n + 1))))
      (fun n ↦ ramKlStarWith_quasi_fejer_step hf hf1 hdf d s_D hsP v hp hh₀ hinf_opt.1
        hmin_inf n (hv (n + 1))) ((summable_nat_add_iff 1).mpr hsum) hφ_mono hkl_sub
  have hQ_tend (x y : X) :
      Tendsto (fun n ↦ (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y).toReal)
        atTop (𝓝 (Q_inf x y).toReal) := by
    have hbound (n : ℕ) : ((p_X x).toReal *
        |(Q_inf x y).toReal - (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y).toReal|) ^ 2 ≤
        2 * ramKlStarWith d f df p_X s_D s_P v h₀ Q_inf n := by
      have hinner : (p_X x).toReal *
          |(Q_inf x y).toReal - (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y).toReal| ≤
          ∑ y' : X, (p_X x).toReal *
            |(Q_inf x y').toReal -
              (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y').toReal| :=
        Finset.single_le_sum (f := fun y' ↦ (p_X x).toReal *
          |(Q_inf x y').toReal - (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y').toReal|)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (Finset.mem_univ y)
      have houter : (∑ y' : X, (p_X x).toReal *
          |(Q_inf x y').toReal - (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y').toReal|) ≤
          ∑ x' : X, ∑ y' : X, (p_X x').toReal *
            |(Q_inf x' y').toReal -
              (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x' y').toReal| :=
        Finset.single_le_sum (f := fun x' ↦ ∑ y' : X, (p_X x').toReal *
          |(Q_inf x' y').toReal - (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x' y').toReal|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (Finset.mem_univ x)
      rw [ramKlStarWith_apply]
      exact (pow_le_pow_left₀ (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
        (hinner.trans houter) 2).trans
        (channelJointPMF_sum_abs_sq_le_two_mul_channelJointKL p_X Q_inf _
          (channelJointKL_ne_top_and_eq_sum p_X Q_inf
            (ramChannelSeqWith_pos d f df p_X s_D s_P v hh₀ n)).1)
    have hsq_tend : Tendsto (fun n ↦ ((p_X x).toReal *
        |(Q_inf x y).toReal -
          (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y).toReal|) ^ 2)
        atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by rw [← mul_zero (2 : ℝ)]; exact hkl_tend.const_mul 2) (fun _ ↦ sq_nonneg _) hbound
    have habs_tend : Tendsto (fun n ↦ (p_X x).toReal *
        |(Q_inf x y).toReal - (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y).toReal|)
        atTop (𝓝 0) := by
      have ht := (continuous_sqrt.tendsto 0).comp hsq_tend; rw [Real.sqrt_zero] at ht
      exact ht.congr fun n ↦ Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    have hp_pos := ENNReal.toReal_pos (hp x) (p_X.apply_ne_top x)
    have hdiff_tend : Tendsto (fun n ↦
        |(ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y).toReal - (Q_inf x y).toReal|)
        atTop (𝓝 0) := by
      have ht := habs_tend.div_const (p_X x).toReal; rw [zero_div] at ht
      exact ht.congr fun n ↦ by rw [mul_div_cancel_left₀ _ hp_pos.ne', abs_sub_comm]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_tend)
  exact ⟨Q_inf, hinf_opt.1, hmin_inf, hQ_tend⟩

/-- **Full-sequence RAM convergence core** (`\label{th:RAM}`): extracts a globally optimal
cluster point `Q_inf` and establishes full-sequence channel convergence
`ramChannelSeq → Q_inf`. -/
theorem ram_full_convergence {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) (hv : ∀ n y, 0 < v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y)
    (hsum : Summable (fun n ↦ s_P * pmfFDivBregman f p_X
      (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeq d f p_X s_D s_P v h₀ n)))) :
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      ENNReal.ofReal s_P * pmfFDiv f p_X h_inf ≠ ⊤ ∧
      (∀ (Q : DiscreteChannel X X) (h : PMF X),
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q_inf h_inf ≤
          rdpfDoubleObj d f p_X 0 0 s_D s_P Q h) ∧
      (∀ x y, Tendsto (fun n ↦ (ramChannelSeq d f p_X s_D s_P v h₀ n x y).toReal) atTop
        (𝓝 (Q_inf x y).toReal)) := by
  simpa only [ramChannelSeqWith_deriv] using
    ram_full_convergence_with hf hf1 (isConvexSubgradOn_deriv hf hdiff) d s_D hsP v hp hh₀
      (by simpa only [ramMarginalSeqWith_deriv] using hv)
      (by simpa only [pmfFDivBregmanWith_deriv, ramMarginalSeqWith_deriv] using hsum)

/-- **Subgradient-generalized Theorem `\ref{th:RAM}` (`main.tex` lines 439–450)** without
differentiability of `f`: under `0 ≤ s_D`, `0 ≤ s_P`, `0 < s_P ∨ fRecessionSlope f ≠ ⊤`,
full-support `p_X` and `h₀`, positive `v`, and summable subgradient Bregman errors, the RAM
iterates converge to an optimal `(Q_inf, h_inf)` with $D(\tilde{Q}^{(n+1)}) \to D_s$,
$P(\tilde{Q}^{(n+1)}) \to P_s$, and $I(p_X, \tilde{Q}^{(n+1)}) \to R(D_s, P_s)$. -/
theorem th_RAMWith {f df : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdf : IsConvexSubgradOn f df (Set.Ioi 0)) (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D)
    (hsP : 0 ≤ s_P) (hs_nondeg : 0 < s_P ∨ fRecessionSlope f ≠ ⊤) (v : PMF X → X → ℝ)
    {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    (hv : ∀ n y, 0 < v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y)
    (hsum : Summable (fun n ↦ s_P * pmfFDivBregmanWith f df p_X
      (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)))) :
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      let D_s := expectedDistortion p_X Q_inf d
      let P_s := pmfFDivReal f p_X h_inf
      pmfFDiv f p_X h_inf ≠ ⊤ ∧
      Q_inf ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D_s P_s ∧
      channelMutualInfoNat p_X Q_inf = rdpfReal p_X d (pmfFDiv f) D_s P_s ∧
      (∀ x y, Tendsto (fun n ↦ (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y).toReal) atTop
        (𝓝 (Q_inf x y).toReal)) ∧
      (∀ y, Tendsto (fun n ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n y).toReal) atTop
        (𝓝 (h_inf y).toReal)) ∧
      Tendsto (fun n ↦ expectedDistortion p_X
        (ramChannelSeqWith d f df p_X s_D s_P v h₀ n) d) atTop (𝓝 D_s) ∧
      Tendsto (fun n ↦ pmfFDiv f p_X (channelOutputPMF p_X
          (ramChannelSeqWith d f df p_X s_D s_P v h₀ n))) atTop (𝓝 (pmfFDiv f p_X h_inf)) ∧
      Tendsto (fun n ↦ pmfFDivReal f p_X (channelOutputPMF p_X
          (ramChannelSeqWith d f df p_X s_D s_P v h₀ n))) atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ channelMutualInfoNat p_X
          (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)) atTop
        (𝓝 (rdpfReal p_X d (pmfFDiv f) D_s P_s)) := by
  obtain ⟨Q_inf, hfin_prod, hmin, hQ_tend⟩ :=
    ram_full_convergence_with hf hf1 hdf d s_D hsP v hp hh₀ hv hsum
  set h_inf := channelOutputPMF p_X Q_inf
  set D_s := expectedDistortion p_X Q_inf d
  set P_s := pmfFDivReal f p_X h_inf
  have hdiv_fin : pmfFDiv f p_X h_inf ≠ ⊤ := by
    rcases hs_nondeg with hsP_pos | hrec
    · exact fun htop ↦
        hfin_prod (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsP_pos).ne'])
    · exact pmfFDiv_ne_top_of_fRecessionSlope_ne_top hf hf1 hp hrec h_inf
  obtain ⟨_, hfeas, hrdpf_eq, _, _⟩ := rdpfReal_eq_doubleMin d f 0 0 hsD hsP hmin hdiv_fin
  have hh_succ_tend (y : X) :
      Tendsto (fun n ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal)
        atTop (𝓝 (h_inf y).toReal) := by
    have heq (n : ℕ) : (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal =
        ∑ x : X, (p_X x).toReal *
          (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y).toReal := by
      rw [← channelOutputPMF_ramChannelSeqWith d f df p_X s_D s_P v h₀ n,
        toReal_channelOutputPMF_apply]
    simp_rw [heq]; dsimp only [h_inf]; rw [toReal_channelOutputPMF_apply]
    exact tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_const_nhds.mul (hQ_tend x y)
  have hfdiv_tend := tendsto_pmfFDiv_of_tendsto hf hf1 hp
    (qSeq := fun n ↦ channelOutputPMF p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ n))
    fun y ↦ (hh_succ_tend y).congr fun n ↦ by rw [channelOutputPMF_ramChannelSeqWith]
  have hfdiv_real_tend : Tendsto (fun n ↦ pmfFDivReal f p_X
      (channelOutputPMF p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ n))) atTop (𝓝 P_s) := by
    dsimp only [P_s]; simp_rw [pmfFDivReal_def]
    exact ((ENNReal.tendsto_toReal hdiv_fin).comp hfdiv_tend).congr fun _ ↦ rfl
  exact ⟨Q_inf, hdiv_fin, hfeas, hrdpf_eq.symm, hQ_tend,
    fun y ↦ (tendsto_add_atTop_iff_nat 1).mp (hh_succ_tend y),
    tendsto_expectedDistortion_of_tendsto p_X d hQ_tend, hfdiv_tend, hfdiv_real_tend,
    hrdpf_eq.symm ▸ tendsto_channelMutualInfoNat_of_tendsto p_X hQ_tend⟩

/-- **Theorem `\ref{th:RAM}` (`main.tex` lines 439–450)**:
under `0 ≤ s_D`, `0 ≤ s_P`, `0 < s_P ∨ fRecessionSlope f ≠ ⊤`, full-support `p_X` and `h₀`,
positive `v`, and summable Bregman errors, the RAM iterates converge to an optimal
`(Q_inf, h_inf)` with $D(\tilde{Q}^{(n+1)}) \to D_s$, $P(\tilde{Q}^{(n+1)}) \to P_s$, and
$I(p_X, \tilde{Q}^{(n+1)}) \to R(D_s, P_s)$. -/
theorem th_RAM {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D)
    (hsP : 0 ≤ s_P) (hs_nondeg : 0 < s_P ∨ fRecessionSlope f ≠ ⊤) (v : PMF X → X → ℝ)
    {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    (hv : ∀ n y, 0 < v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y)
    (hsum : Summable (fun n ↦ s_P * pmfFDivBregman f p_X
      (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeq d f p_X s_D s_P v h₀ n)))) :
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf; let D_s := expectedDistortion p_X Q_inf d
      let P_s := pmfFDivReal f p_X h_inf
      pmfFDiv f p_X h_inf ≠ ⊤ ∧ Q_inf ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D_s P_s ∧
      channelMutualInfoNat p_X Q_inf = rdpfReal p_X d (pmfFDiv f) D_s P_s ∧
      (∀ x y, Tendsto (fun n ↦ (ramChannelSeq d f p_X s_D s_P v h₀ n x y).toReal)
        atTop (𝓝 (Q_inf x y).toReal)) ∧
      (∀ y, Tendsto (fun n ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal)
        atTop (𝓝 (h_inf y).toReal)) ∧
      Tendsto (fun n ↦ expectedDistortion p_X (ramChannelSeq d f p_X s_D s_P v h₀ n) d)
        atTop (𝓝 D_s) ∧
      Tendsto (fun n ↦ pmfFDiv f p_X
          (channelOutputPMF p_X (ramChannelSeq d f p_X s_D s_P v h₀ n)))
        atTop (𝓝 (pmfFDiv f p_X h_inf)) ∧
      Tendsto (fun n ↦ pmfFDivReal f p_X
          (channelOutputPMF p_X (ramChannelSeq d f p_X s_D s_P v h₀ n)))
        atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ channelMutualInfoNat p_X (ramChannelSeq d f p_X s_D s_P v h₀ n))
        atTop (𝓝 (rdpfReal p_X d (pmfFDiv f) D_s P_s)) := by
  simpa only [ramChannelSeqWith_deriv, ramMarginalSeqWith_deriv] using
    th_RAMWith hf hf1 (isConvexSubgradOn_deriv hf hdiff) d hsD hsP hs_nondeg v hp hh₀
      (by simpa only [ramMarginalSeqWith_deriv] using hv)
      (by simpa only [pmfFDivBregmanWith_deriv, ramMarginalSeqWith_deriv] using hsum)

end RAMConvergenceMain

/-! ### 4. Smooth $C^2$ Quadratic & Subgradient $\ell_1$ Error-Rate Bounds (`lines 449, 1118`) -/

section BregmanQuadraticAndLinearRate
variable {X : Type*} [Fintype X]

private lemma scalar_taylor_upper_of_second_deriv_le {φ φ' φ'' : ℝ → ℝ} {a b M : ℝ}
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (φ'' t) t)
    (hbd : ∀ t ∈ Set.Icc a b, φ'' t ≤ M) {x y : ℝ} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) : φ x - φ y - φ' y * (x - y) ≤ (M / 2) * (x - y) ^ 2 := by
  let ψ (t : ℝ) : ℝ := φ t - φ y - φ' y * (t - y) - (M / 2) * (t - y) ^ 2
  let ψ' (t : ℝ) : ℝ := φ' t - φ' y - M * (t - y)
  have hψ' (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt ψ (ψ' t) t :=
    (((hφ t ht).sub_const (φ y)).fun_sub
      ((((hasDerivAt_id' t).sub_const y).const_mul (φ' y)).congr_deriv (mul_one _))).fun_sub
      (((((hasDerivAt_id' t).sub_const y).pow 2).const_mul (M / 2)).congr_deriv (by ring))
  have hψ'' (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt ψ' (φ'' t - M) t :=
    ((hφ' t ht).sub_const (φ' y)).fun_sub
      ((((hasDerivAt_id' t).sub_const y).const_mul M).congr_deriv (mul_one _))
  have hψ'_anti : AntitoneOn ψ' (Set.Icc a b) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc a b) (fun t ht ↦ (hψ'' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ'' t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ sub_nonpos.mpr (hbd t (interior_subset ht)))
  have hψy : ψ y = 0 := by dsimp only [ψ]; ring
  have hψ'y : ψ' y = 0 := by dsimp only [ψ']; ring
  have hψx_le : ψ x ≤ 0 := by
    rcases le_total y x with hyx | hxy
    · have hsub : Set.Icc y x ⊆ Set.Icc a b := Set.Icc_subset_Icc hy.1 hx.2
      exact (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y x)
        (fun t ht ↦ (hψ' t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hψ' t (hsub (interior_subset ht))).hasDerivWithinAt)
        (fun t ht ↦ hψ'y ▸ hψ'_anti hy (hsub (interior_subset ht)) (interior_subset ht).1)
        (left_mem_Icc.mpr hyx) (right_mem_Icc.mpr hyx) hyx).trans_eq hψy
    · have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
      exact (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
        (fun t ht ↦ (hψ' t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hψ' t (hsub (interior_subset ht))).hasDerivWithinAt)
        (fun t ht ↦ hψ'y ▸ hψ'_anti (hsub (interior_subset ht)) hy (interior_subset ht).2)
        (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy).trans_eq hψy
  dsimp only [ψ] at hψx_le; linarith

private lemma hasDerivAt_persp_right_ram {f : ℝ → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hf : DifferentiableAt ℝ f (a / b)) :
    HasDerivAt (fun t : ℝ ↦ t * f (a / t)) (fDivDualTilt f a b) b := by
  have hinv : HasDerivAt (fun t : ℝ ↦ a / t) (-a / b ^ 2) b := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hb).const_mul a
  refine ((hasDerivAt_id b).mul (hf.hasDerivAt.comp b hinv)).congr_deriv ?_
  dsimp only [Function.comp_def, id_eq]; rw [fDivDualTilt_def]; field_simp [hb]; ring

omit [Fintype X] in
private lemma pmf_toReal_le_one (q : PMF X) (y : X) : (q y).toReal ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one y)).trans_eq ENNReal.toReal_one

/-- **Bregman quadratic upper bound** (`C^2` convex generator on compact positive box):
$B_f(q \Vert w; p_X) \le C \sum_{y \in X} (q(y) - w(y))^2$. -/
theorem pmfFDivBregman_le_mul_norm_sq {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) {p_X : PMF X} (hp : ∀ y, p_X y ≠ 0)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_le : c_lo ≤ c_hi) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : PMF X) (w : X → ℝ),
        (∀ y, c_lo ≤ (q y).toReal ∧ (q y).toReal ≤ c_hi) →
        (∀ y, c_lo ≤ w y ∧ w y ≤ c_hi) →
        pmfFDivBregman f p_X q w ≤ C * ∑ y : X, ((q y).toReal - w y) ^ 2 := by
  obtain ⟨x₀, _⟩ := p_X.support_nonempty
  have huniv_ne : (Finset.univ : Finset X).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  let p_min : ℝ := Finset.univ.inf' huniv_ne (fun y ↦ (p_X y).toReal)
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff huniv_ne).mpr fun y _ ↦
    ENNReal.toReal_pos (hp y) (p_X.apply_ne_top y)
  let a_lo : ℝ := p_min / c_hi
  let a_hi : ℝ := 1 / c_lo
  have ha_le : a_lo ≤ a_hi := div_le_div₀ zero_le_one
    ((Finset.inf'_le _ (Finset.mem_univ x₀)).trans (pmf_toReal_le_one p_X x₀)) hc_lo hc_le
  have hf2_cont : ContinuousOn (deriv (deriv f)) (Set.Ioi 0) :=
    ((hf_c2.deriv_of_isOpen (m := (1 : ℕ∞)) isOpen_Ioi (by norm_num)).deriv_of_isOpen
      (m := (0 : ℕ∞)) isOpen_Ioi (by norm_num)).continuousOn
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a_lo, left_mem_Icc.mpr ha_le⟩
    (hf2_cont.mono fun _ ht ↦ (div_pos hp_min_pos (hc_lo.trans_le hc_le)).trans_le ht.1)
  let M : ℝ := (1 / c_lo ^ 3) * max 0 (deriv (deriv f) t₀)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (div_nonneg zero_le_one (pow_nonneg hc_lo.le 3)) (le_max_left 0 _)
  refine ⟨M / 2, div_nonneg hM_nn two_pos.le, fun q w hq hw ↦ ?_⟩
  have hq_ne : ∀ y, q y ≠ 0 := fun y hy0 ↦ by
    have hle := (hq y).1; rw [hy0, ENNReal.toReal_zero] at hle; linarith
  rw [pmfFDivBregman_def, (pmfFDivReal_eq_sum_of_forall_ne_zero hf_cvx hf1 hp hq_ne).2,
    fDivCoordSum_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hp_pos := ENNReal.toReal_pos (hp y) (p_X.apply_ne_top y)
  have hpy_le : (p_X y).toReal ≤ 1 := pmf_toReal_le_one p_X y
  let φ (u : ℝ) : ℝ := u * f ((p_X y).toReal / u)
  let φ' (u : ℝ) : ℝ := fDivDualTilt f (p_X y).toReal u
  let φ'' (u : ℝ) : ℝ := ((p_X y).toReal ^ 2 / u ^ 3) * deriv (deriv f) ((p_X y).toReal / u)
  have hφ (u : ℝ) (hu : u ∈ Set.Icc c_lo c_hi) : HasDerivAt φ (φ' u) u :=
    hasDerivAt_persp_right_ram (hc_lo.trans_le hu.1).ne'
      ((hf_c2.differentiableOn (by norm_num)).differentiableAt
        (Ioi_mem_nhds (div_pos hp_pos (hc_lo.trans_le hu.1))))
  have hφ''_bd (u : ℝ) (hu : u ∈ Set.Icc c_lo c_hi) : φ'' u ≤ M := by
    have hu_pos : 0 < u := hc_lo.trans_le hu.1
    have hd2_le := (isMaxOn_iff.mp ht₀_max _ ⟨div_le_div₀ hp_pos.le
      (Finset.inf'_le _ (Finset.mem_univ y)) hu_pos hu.2,
      div_le_div₀ zero_le_one hpy_le hc_lo hu.1⟩).trans (le_max_right 0 _)
    have hcoeff_le : (p_X y).toReal ^ 2 / u ^ 3 ≤ 1 / c_lo ^ 3 :=
      div_le_div₀ zero_le_one (by nlinarith [hp_pos, hpy_le]) (pow_pos hc_lo 3)
        (pow_le_pow_left₀ hc_lo.le hu.1 3)
    dsimp only [φ'', M]
    rcases le_total (deriv (deriv f) ((p_X y).toReal / u)) 0 with hd2_np | hd2_nn
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd2_np).trans hM_nn
    · exact mul_le_mul hcoeff_le hd2_le hd2_nn (div_nonneg zero_le_one (pow_nonneg hc_lo.le 3))
  have htay := scalar_taylor_upper_of_second_deriv_le hφ
    (fun u hu ↦ deriv_fDivDualTilt_right hf_c2 hp_pos (hc_lo.trans_le hu.1)) hφ''_bd (hq y) (hw y)
  dsimp only [φ, φ'] at htay; linarith

/-- Pi sup-norm variant of `pmfFDivBregman_le_mul_norm_sq`:
$B_f(q \Vert w; p_X) \le C \, \Vert q - w \Vert_\infty^2$. -/
theorem pmfFDivBregman_le_mul_pi_norm_sq {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) {p_X : PMF X} (hp : ∀ y, p_X y ≠ 0)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_le : c_lo ≤ c_hi) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : PMF X) (w : X → ℝ),
        (∀ y, c_lo ≤ (q y).toReal ∧ (q y).toReal ≤ c_hi) →
        (∀ y, c_lo ≤ w y ∧ w y ≤ c_hi) →
        pmfFDivBregman f p_X q w ≤ C * ‖(fun y ↦ (q y).toReal) - w‖ ^ 2 := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := pmfFDivBregman_le_mul_norm_sq hf_cvx hf1 hf_c2 hp hc_lo hc_le
  refine ⟨C₀ * (Fintype.card X : ℝ), mul_nonneg hC₀_nn (Nat.cast_nonneg _), fun q w hq hw ↦ ?_⟩
  have hsum_le : ∑ y : X, ((q y).toReal - w y) ^ 2 ≤
      (Fintype.card X : ℝ) * ‖(fun y ↦ (q y).toReal) - w‖ ^ 2 := by
    have hpt (y : X) : ((q y).toReal - w y) ^ 2 ≤ ‖(fun i ↦ (q i).toReal) - w‖ ^ 2 := by
      rw [← sq_abs ((q y).toReal - w y)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ((fun i ↦ (q i).toReal) - w) y) 2
    exact (Finset.sum_le_sum fun y _ ↦ hpt y).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  exact (hC₀ q w hq hw).trans ((mul_le_mul_of_nonneg_left hsum_le hC₀_nn).trans_eq (by ring))

private lemma ram_bregman_summable_of_linear_error_rate {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) {c_lo M ρ : ℝ} (hc_lo : 0 < c_lo)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hq_lo : ∀ n y, c_lo ≤ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal)
    (hv_lo : ∀ n y, c_lo ≤ v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y)
    (hrate : ∀ n, ‖(fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal) -
      v (ramMarginalSeq d f p_X s_D s_P v h₀ n)‖ ≤ M * ρ ^ n) :
    Summable (fun n ↦ s_P * pmfFDivBregman f p_X
      (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeq d f p_X s_D s_P v h₀ n))) := by
  have hdiff : DifferentiableOn ℝ f (Set.Ioi 0) := hf_c2.differentiableOn (by norm_num)
  have hM_nn : 0 ≤ M := by simpa using (norm_nonneg _).trans (hrate 0)
  obtain ⟨x₀, _⟩ := p_X.support_nonempty
  obtain ⟨C, hC_nn, hC⟩ := pmfFDivBregman_le_mul_pi_norm_sq hf_cvx hf1 hf_c2 hp hc_lo
    (((hq_lo 0 x₀).trans (pmf_toReal_le_one _ x₀)).trans (le_add_of_nonneg_right hM_nn))
  have hq_box (n : ℕ) (y : X) :
      c_lo ≤ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal ∧
        (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal ≤ 1 + M :=
    ⟨hq_lo n y, (pmf_toReal_le_one _ y).trans (le_add_of_nonneg_right hM_nn)⟩
  have hv_box (n : ℕ) (y : X) :
      c_lo ≤ v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y ∧
        v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y ≤ 1 + M := by
    refine ⟨hv_lo n y, ?_⟩
    have hpi : |v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y -
        (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal| ≤
        ‖(fun i ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) i).toReal) -
          v (ramMarginalSeq d f p_X s_D s_P v h₀ n)‖ := by
      rw [abs_sub_comm]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm
        ((fun i ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) i).toReal) -
          v (ramMarginalSeq d f p_X s_D s_P v h₀ n)) y
    have hsub_le := (le_abs_self _).trans (hpi.trans (hrate n))
    have hMρ : M * ρ ^ n ≤ M := mul_le_of_le_one_right hM_nn (pow_le_one₀ hρ0 hρ1.le)
    linarith [pmf_toReal_le_one (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1)) y]
  exact Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg hsP (pmfFDivBregman_nonneg_of_forall_ne_zero hf_cvx hf1 hdiff hp
      (ramMarginalSeq_pos d f p_X s_D s_P v hh₀ (n + 1)) fun y ↦ hc_lo.trans_le (hv_lo n y)))
    (fun n ↦ (mul_le_mul_of_nonneg_left ((hC _ _ (hq_box n) (hv_box n)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hrate n) 2) hC_nn))
      hsP).trans_eq (by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]; ring))
    ((summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)).mul_left (s_P * C * M ^ 2))

/-- **Theorem `\ref{th:RAM}` under linear approximation error rate (`main.tex` line 449, 1118)**:
uniform positivity `c_lo > 0` and $\Vert \tilde{q}_Y^{(n+1)} - v^{(n)} \Vert \le M \rho^n$
($0 \le \rho < 1$) imply summable $\mathcal{O}(\rho^{2n})$ Bregman errors and full convergence. -/
theorem th_RAM_of_linear_error_rate [MeasurableSpace X] [MeasurableSingletonClass X]
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D)
    (hsP : 0 ≤ s_P) (hs_nondeg : 0 < s_P ∨ fRecessionSlope f ≠ ⊤) (v : PMF X → X → ℝ)
    {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) {c_lo M ρ : ℝ}
    (hc_lo : 0 < c_lo) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hq_lo : ∀ n y, c_lo ≤ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal)
    (hv_lo : ∀ n y, c_lo ≤ v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y)
    (hrate : ∀ n, ‖(fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal) -
      v (ramMarginalSeq d f p_X s_D s_P v h₀ n)‖ ≤ M * ρ ^ n) :
    Summable (fun n ↦ s_P * pmfFDivBregman f p_X
      (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeq d f p_X s_D s_P v h₀ n))) ∧
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      let D_s := expectedDistortion p_X Q_inf d; let P_s := pmfFDivReal f p_X h_inf
      pmfFDiv f p_X h_inf ≠ ⊤ ∧
      Q_inf ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D_s P_s ∧
      channelMutualInfoNat p_X Q_inf = rdpfReal p_X d (pmfFDiv f) D_s P_s ∧
      (∀ x y, Tendsto (fun n ↦ (ramChannelSeq d f p_X s_D s_P v h₀ n x y).toReal) atTop
        (𝓝 (Q_inf x y).toReal)) ∧
      (∀ y, Tendsto (fun n ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal) atTop
        (𝓝 (h_inf y).toReal)) ∧
      Tendsto (fun n ↦ expectedDistortion p_X (ramChannelSeq d f p_X s_D s_P v h₀ n) d) atTop
        (𝓝 D_s) ∧
      Tendsto (fun n ↦ pmfFDiv f p_X (channelOutputPMF p_X
          (ramChannelSeq d f p_X s_D s_P v h₀ n))) atTop (𝓝 (pmfFDiv f p_X h_inf)) ∧
      Tendsto (fun n ↦ pmfFDivReal f p_X (channelOutputPMF p_X
          (ramChannelSeq d f p_X s_D s_P v h₀ n))) atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ channelMutualInfoNat p_X (ramChannelSeq d f p_X s_D s_P v h₀ n)) atTop
        (𝓝 (rdpfReal p_X d (pmfFDiv f) D_s P_s)) := by
  have hsum := ram_bregman_summable_of_linear_error_rate hf_cvx hf1 hf_c2 d s_D hsP v hp hh₀
    hc_lo hρ0 hρ1 hq_lo hv_lo hrate
  exact ⟨hsum, th_RAM hf_cvx hf1 (hf_c2.differentiableOn (by norm_num)) d hsD hsP hs_nondeg v
    hp hh₀ (fun n y ↦ hc_lo.trans_le (hv_lo n y)) hsum⟩

/-- Sharp lagged-iterate variant (`v u y = (u y).toReal`) of `th_RAM_of_linear_error_rate`. -/
theorem th_RAM_of_lagged_contraction [MeasurableSpace X] [MeasurableSingletonClass X]
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D)
    (hsP : 0 ≤ s_P) (hs_nondeg : 0 < s_P ∨ fRecessionSlope f ≠ ⊤) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) {c_lo M ρ : ℝ}
    (hc_lo : 0 < c_lo) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hv_lo : ∀ n y, c_lo ≤
      (ramMarginalSeq d f p_X s_D s_P (fun u y ↦ (u y).toReal) h₀ n y).toReal)
    (hrate : ∀ n,
      ‖(fun y ↦ (ramMarginalSeq d f p_X s_D s_P (fun u y ↦ (u y).toReal) h₀ (n + 1) y).toReal) -
        (fun y ↦ (ramMarginalSeq d f p_X s_D s_P (fun u y ↦ (u y).toReal) h₀ n y).toReal)‖ ≤
        M * ρ ^ n) :
    let v : PMF X → X → ℝ := fun u y ↦ (u y).toReal
    Summable (fun n ↦ s_P * pmfFDivBregman f p_X
      (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1)) (v (ramMarginalSeq d f p_X s_D s_P v h₀ n))) ∧
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      let D_s := expectedDistortion p_X Q_inf d
      let P_s := pmfFDivReal f p_X h_inf
      pmfFDiv f p_X h_inf ≠ ⊤ ∧ Q_inf ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D_s P_s ∧
      channelMutualInfoNat p_X Q_inf = rdpfReal p_X d (pmfFDiv f) D_s P_s ∧
      Tendsto (fun n ↦ expectedDistortion p_X (ramChannelSeq d f p_X s_D s_P v h₀ n) d)
        atTop (𝓝 D_s) ∧
      Tendsto (fun n ↦ pmfFDivReal f p_X
          (channelOutputPMF p_X (ramChannelSeq d f p_X s_D s_P v h₀ n))) atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ channelMutualInfoNat p_X (ramChannelSeq d f p_X s_D s_P v h₀ n))
        atTop (𝓝 (rdpfReal p_X d (pmfFDiv f) D_s P_s)) := by
  obtain ⟨hsum, Q_inf, hfin, hfeas, hrdpf, _, _, hD, _, hP, hI⟩ :=
    th_RAM_of_linear_error_rate hf_cvx hf1 hf_c2 d hsD hsP hs_nondeg _ hp hh₀ hc_lo hρ0 hρ1
      (fun n ↦ hv_lo (n + 1)) hv_lo hrate
  exact ⟨hsum, Q_inf, hfin, hfeas, hrdpf, hD, hP, hI⟩

private lemma ram_bregman_summable_of_linear_error_rate_with {f df : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdf : IsConvexSubgradOn f df (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) {c_lo M ρ : ℝ} (hc_lo : 0 < c_lo) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hq_lo : ∀ n y, c_lo ≤ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal)
    (hv_lo : ∀ n y, c_lo ≤ v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y)
    (hrate : ∀ n, ‖(fun y ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal) -
      v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)‖ ≤ M * ρ ^ n) :
    Summable (fun n ↦ s_P * pmfFDivBregmanWith f df p_X
      (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n))) := by
  have hM_nn : 0 ≤ M := by simpa using (norm_nonneg _).trans (hrate 0)
  obtain ⟨x₀, _⟩ := p_X.support_nonempty
  obtain ⟨C, hC_nn, hC⟩ := pmfFDivBregmanWith_le_mul_l1_norm hf_cvx hf1 hdf hp hc_lo
    (((hq_lo 0 x₀).trans (pmf_toReal_le_one _ x₀)).trans (le_add_of_nonneg_right hM_nn))
  have hq_box (n : ℕ) (y : X) :
      c_lo ≤ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal ∧
        (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal ≤ 1 + M :=
    ⟨hq_lo n y, (pmf_toReal_le_one _ y).trans (le_add_of_nonneg_right hM_nn)⟩
  have hv_box (n : ℕ) (y : X) :
      c_lo ≤ v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y ∧
        v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y ≤ 1 + M := by
    refine ⟨hv_lo n y, ?_⟩
    have hpi : |v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y -
        (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal| ≤
        ‖(fun i ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) i).toReal) -
          v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)‖ := by
      rw [abs_sub_comm]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm
        ((fun i ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) i).toReal) -
          v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)) y
    have hsub_le := (le_abs_self _).trans (hpi.trans (hrate n))
    have hMρ : M * ρ ^ n ≤ M := mul_le_of_le_one_right hM_nn (pow_le_one₀ hρ0 hρ1.le)
    linarith [pmf_toReal_le_one (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1)) y]
  have hl1_le (n : ℕ) :
      ∑ y : X, |(ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal -
          v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y| ≤
        (Fintype.card X : ℝ) *
          ‖(fun y ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal) -
            v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)‖ := by
    have hpt (y : X) :
        |(ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal -
            v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y| ≤
          ‖(fun i ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) i).toReal) -
            v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm
        ((fun i ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) i).toReal) -
          v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)) y
    exact (Finset.sum_le_sum fun y _ ↦ hpt y).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  exact Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg hsP (pmfFDivBregmanWith_nonneg_of_forall_ne_zero hf_cvx hf1 hdf hp
      (ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ (n + 1)) fun y ↦ hc_lo.trans_le (hv_lo n y)))
    (fun n ↦ (mul_le_mul_of_nonneg_left ((hC _ _ (hq_box n) (hv_box n)).trans
      (mul_le_mul_of_nonneg_left ((hl1_le n).trans (mul_le_mul_of_nonneg_left (hrate n)
        (Nat.cast_nonneg _))) hC_nn)) hsP).trans_eq (by ring))
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (s_P * C * (Fintype.card X : ℝ) * M))

/-- **Subgradient $\ell_1$ linear-rate RAM convergence** for **arbitrary** (possibly
non-differentiable) convex `f` on `(0, ∞)` with supporting subgradient selection `df`:
uniform positivity `c_lo > 0` and $\Vert \tilde{q}_Y^{(n+1)} - v^{(n)} \Vert \le M \rho^n$
($0 \le \rho < 1$) imply summable $\mathcal{O}(\rho^n)$ Bregman errors and full convergence. -/
theorem th_RAM_of_linear_error_rate_with [MeasurableSpace X] [MeasurableSingletonClass X]
    {f df : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdf : IsConvexSubgradOn f df (Set.Ioi 0)) (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D)
    (hsP : 0 ≤ s_P) (hs_nondeg : 0 < s_P ∨ fRecessionSlope f ≠ ⊤) (v : PMF X → X → ℝ)
    {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) {c_lo M ρ : ℝ}
    (hc_lo : 0 < c_lo) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hq_lo : ∀ n y, c_lo ≤ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal)
    (hv_lo : ∀ n y, c_lo ≤ v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y)
    (hrate : ∀ n, ‖(fun y ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal) -
      v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)‖ ≤ M * ρ ^ n) :
    Summable (fun n ↦ s_P * pmfFDivBregmanWith f df p_X
      (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n))) ∧
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      let D_s := expectedDistortion p_X Q_inf d
      let P_s := pmfFDivReal f p_X h_inf; pmfFDiv f p_X h_inf ≠ ⊤ ∧
      Q_inf ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D_s P_s ∧
      channelMutualInfoNat p_X Q_inf = rdpfReal p_X d (pmfFDiv f) D_s P_s ∧
      (∀ x y, Tendsto (fun n ↦ (ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y).toReal)
        atTop (𝓝 (Q_inf x y).toReal)) ∧
      (∀ y, Tendsto (fun n ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n y).toReal)
        atTop (𝓝 (h_inf y).toReal)) ∧
      Tendsto (fun n ↦ expectedDistortion p_X
        (ramChannelSeqWith d f df p_X s_D s_P v h₀ n) d) atTop (𝓝 D_s) ∧
      Tendsto (fun n ↦ pmfFDiv f p_X
          (channelOutputPMF p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)))
        atTop (𝓝 (pmfFDiv f p_X h_inf)) ∧
      Tendsto (fun n ↦ pmfFDivReal f p_X
          (channelOutputPMF p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)))
        atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ channelMutualInfoNat p_X
          (ramChannelSeqWith d f df p_X s_D s_P v h₀ n))
        atTop (𝓝 (rdpfReal p_X d (pmfFDiv f) D_s P_s)) := by
  have hsum := ram_bregman_summable_of_linear_error_rate_with hf_cvx hf1 hdf d s_D hsP v hp hh₀
    hc_lo hρ0 hρ1 hq_lo hv_lo hrate
  exact ⟨hsum, th_RAMWith hf_cvx hf1 hdf d hsD hsP hs_nondeg v hp hh₀
    (fun n y ↦ hc_lo.trans_le (hv_lo n y)) hsum⟩

/-- Subgradient lagged-iterate variant (`v u y = (u y).toReal`) of
`th_RAM_of_linear_error_rate_with` without differentiability of `f`. -/
theorem th_RAM_of_lagged_contraction_with [MeasurableSpace X] [MeasurableSingletonClass X]
    {f df : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdf : IsConvexSubgradOn f df (Set.Ioi 0)) (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D)
    (hsP : 0 ≤ s_P) (hs_nondeg : 0 < s_P ∨ fRecessionSlope f ≠ ⊤) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) {c_lo M ρ : ℝ}
    (hc_lo : 0 < c_lo) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hv_lo : ∀ n y, c_lo ≤
      (ramMarginalSeqWith d f df p_X s_D s_P (fun u y ↦ (u y).toReal) h₀ n y).toReal)
    (hrate : ∀ n,
      ‖(fun y ↦
          (ramMarginalSeqWith d f df p_X s_D s_P (fun u y ↦ (u y).toReal) h₀ (n + 1) y).toReal) -
        (fun y ↦
          (ramMarginalSeqWith d f df p_X s_D s_P (fun u y ↦ (u y).toReal) h₀ n y).toReal)‖ ≤
        M * ρ ^ n) :
    let v : PMF X → X → ℝ := fun u y ↦ (u y).toReal
    Summable (fun n ↦ s_P * pmfFDivBregmanWith f df p_X
      (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n))) ∧
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      let D_s := expectedDistortion p_X Q_inf d
      let P_s := pmfFDivReal f p_X h_inf
      pmfFDiv f p_X h_inf ≠ ⊤ ∧ Q_inf ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D_s P_s ∧
      channelMutualInfoNat p_X Q_inf = rdpfReal p_X d (pmfFDiv f) D_s P_s ∧
      Tendsto (fun n ↦ expectedDistortion p_X
        (ramChannelSeqWith d f df p_X s_D s_P v h₀ n) d) atTop (𝓝 D_s) ∧
      Tendsto (fun n ↦ pmfFDivReal f p_X
        (channelOutputPMF p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ n))) atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ channelMutualInfoNat p_X
        (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)) atTop
        (𝓝 (rdpfReal p_X d (pmfFDiv f) D_s P_s)) := by
  obtain ⟨hsum, Q_inf, hfin, hfeas, hrdpf, _, _, hD, _, hP, hI⟩ :=
    th_RAM_of_linear_error_rate_with hf_cvx hf1 hdf d hsD hsP hs_nondeg _ hp hh₀ hc_lo hρ0 hρ1
      (fun n ↦ hv_lo (n + 1)) hv_lo hrate
  exact ⟨hsum, Q_inf, hfin, hfeas, hrdpf, hD, hP, hI⟩

/-- **Total-variation (`fTV`) RAM convergence theorem** using the right-derivative subgradient
`fDivRightSlope fTV 0` without any differentiability or nondegeneracy side conditions. -/
theorem th_RAM_fTV [MeasurableSpace X] [MeasurableSingletonClass X] (d : X → X → ℝ)
    {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    (hv : ∀ n y, 0 < v (ramMarginalSeqWith d fTV (fDivRightSlope fTV 0) p_X s_D s_P v h₀ n) y)
    (hsum : Summable (fun n ↦ s_P * pmfFDivBregmanWith fTV (fDivRightSlope fTV 0) p_X
      (ramMarginalSeqWith d fTV (fDivRightSlope fTV 0) p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeqWith d fTV (fDivRightSlope fTV 0) p_X s_D s_P v h₀ n)))) :
    let df := fDivRightSlope fTV 0
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      let D_s := expectedDistortion p_X Q_inf d
      let P_s := pmfFDivReal fTV p_X h_inf
      pmfFDiv fTV p_X h_inf ≠ ⊤ ∧
      Q_inf ∈ rdpfFeasibleSet p_X d (pmfFDiv fTV) D_s P_s ∧
      channelMutualInfoNat p_X Q_inf = rdpfReal p_X d (pmfFDiv fTV) D_s P_s ∧
      (∀ x y, Tendsto (fun n ↦ (ramChannelSeqWith d fTV df p_X s_D s_P v h₀ n x y).toReal) atTop
        (𝓝 (Q_inf x y).toReal)) ∧
      (∀ y, Tendsto (fun n ↦ (ramMarginalSeqWith d fTV df p_X s_D s_P v h₀ n y).toReal) atTop
        (𝓝 (h_inf y).toReal)) ∧
      Tendsto (fun n ↦ expectedDistortion p_X
        (ramChannelSeqWith d fTV df p_X s_D s_P v h₀ n) d) atTop (𝓝 D_s) ∧
      Tendsto (fun n ↦ pmfFDiv fTV p_X (channelOutputPMF p_X
          (ramChannelSeqWith d fTV df p_X s_D s_P v h₀ n))) atTop (𝓝 (pmfFDiv fTV p_X h_inf)) ∧
      Tendsto (fun n ↦ pmfFDivReal fTV p_X (channelOutputPMF p_X
          (ramChannelSeqWith d fTV df p_X s_D s_P v h₀ n))) atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ channelMutualInfoNat p_X
          (ramChannelSeqWith d fTV df p_X s_D s_P v h₀ n)) atTop
        (𝓝 (rdpfReal p_X d (pmfFDiv fTV) D_s P_s)) :=
  th_RAMWith convexOn_fTV fTV_one (isConvexSubgradOn_fDivRightSlope_zero convexOn_fTV) d hsD hsP
    (Or.inr (by rw [fRecessionSlope_fTV]; exact EReal.coe_ne_top _)) v hp hh₀ hv hsum

/-- **Total-variation (`fTV`) RAM convergence under linear approximation error rate**, using
the right-derivative subgradient `fDivRightSlope fTV 0` without smoothness hypotheses. -/
theorem th_RAM_fTV_of_linear_error_rate [MeasurableSpace X] [MeasurableSingletonClass X]
    (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ)
    {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) {c_lo M ρ : ℝ}
    (hc_lo : 0 < c_lo) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hq_lo : ∀ n y, c_lo ≤
      (ramMarginalSeqWith d fTV (fDivRightSlope fTV 0) p_X s_D s_P v h₀ (n + 1) y).toReal)
    (hv_lo : ∀ n y, c_lo ≤
      v (ramMarginalSeqWith d fTV (fDivRightSlope fTV 0) p_X s_D s_P v h₀ n) y)
    (hrate : ∀ n, ‖(fun y ↦
        (ramMarginalSeqWith d fTV (fDivRightSlope fTV 0) p_X s_D s_P v h₀ (n + 1) y).toReal) -
      v (ramMarginalSeqWith d fTV (fDivRightSlope fTV 0) p_X s_D s_P v h₀ n)‖ ≤ M * ρ ^ n) :
    let df := fDivRightSlope fTV 0
    Summable (fun n ↦ s_P * pmfFDivBregmanWith fTV df p_X
      (ramMarginalSeqWith d fTV df p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeqWith d fTV df p_X s_D s_P v h₀ n))) ∧
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      let D_s := expectedDistortion p_X Q_inf d
      let P_s := pmfFDivReal fTV p_X h_inf
      pmfFDiv fTV p_X h_inf ≠ ⊤ ∧
      Q_inf ∈ rdpfFeasibleSet p_X d (pmfFDiv fTV) D_s P_s ∧
      channelMutualInfoNat p_X Q_inf = rdpfReal p_X d (pmfFDiv fTV) D_s P_s ∧
      (∀ x y, Tendsto (fun n ↦ (ramChannelSeqWith d fTV df p_X s_D s_P v h₀ n x y).toReal) atTop
        (𝓝 (Q_inf x y).toReal)) ∧
      (∀ y, Tendsto (fun n ↦ (ramMarginalSeqWith d fTV df p_X s_D s_P v h₀ n y).toReal) atTop
        (𝓝 (h_inf y).toReal)) ∧
      Tendsto (fun n ↦ expectedDistortion p_X
        (ramChannelSeqWith d fTV df p_X s_D s_P v h₀ n) d) atTop (𝓝 D_s) ∧
      Tendsto (fun n ↦ pmfFDiv fTV p_X (channelOutputPMF p_X
          (ramChannelSeqWith d fTV df p_X s_D s_P v h₀ n))) atTop (𝓝 (pmfFDiv fTV p_X h_inf)) ∧
      Tendsto (fun n ↦ pmfFDivReal fTV p_X (channelOutputPMF p_X
          (ramChannelSeqWith d fTV df p_X s_D s_P v h₀ n))) atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ channelMutualInfoNat p_X
          (ramChannelSeqWith d fTV df p_X s_D s_P v h₀ n)) atTop
        (𝓝 (rdpfReal p_X d (pmfFDiv fTV) D_s P_s)) :=
  th_RAM_of_linear_error_rate_with convexOn_fTV fTV_one
    (isConvexSubgradOn_fDivRightSlope_zero convexOn_fTV) d hsD hsP
    (Or.inr (by rw [fRecessionSlope_fTV]; exact EReal.coe_ne_top _)) v hp hh₀ hc_lo hρ0 hρ1
    hq_lo hv_lo hrate

end BregmanQuadraticAndLinearRate

/-! ### 5. Algorithm 2 (`\label{alg: RAM}`, `main.tex` L514–536) Stopping Error & Guarantees -/

section Algorithm2RAM
variable {X : Type*} [Fintype X]

/-- Subgradient-parameterized Algorithm 2 (`\label{alg: RAM}`, line 525) stopping error functional
$\omega_{\partial f}[u, v] = \log c_{\max}[u, v] -
\sum_{y \in X} u(y) c[u, v](y) \log c[u, v](y)$. -/
def ramStoppingErrorWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) : ℝ :=
  Real.log (rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v) -
    ∑ y : X, (u y).toReal * rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y *
      Real.log (rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y)

/-- Definitional unfolding of `ramStoppingErrorWith`. -/
theorem ramStoppingErrorWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) : ramStoppingErrorWith d f df p_X s_D s_P u = fun v ↦
      Real.log (rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v) -
        ∑ y : X, (u y).toReal * rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y *
          Real.log (rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y) := by rfl

/-- Evaluation of `ramStoppingErrorWith` at auxiliary vector `v`. -/
@[simp, grind =] theorem ramStoppingErrorWith_apply (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u : PMF X) (v : X → ℝ) : ramStoppingErrorWith d f df p_X s_D s_P u v =
      Real.log (rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v) -
        ∑ y : X, (u y).toReal * rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y *
          Real.log (rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y) := by rfl

/-- Algorithm 2 (`\label{alg: RAM}`, line 525) stopping error functional
$\omega[u, v] = \log c_{\max}[u, v] - \sum_{y \in X} u(y) c[u, v](y) \log c[u, v](y)$. -/
def ramStoppingError (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) : ℝ :=
  ramStoppingErrorWith d f (deriv f) p_X s_D s_P u v

/-- `ramStoppingErrorWith` with `deriv f` coincides with `ramStoppingError`. -/
@[simp, grind =] theorem ramStoppingErrorWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u : PMF X) :
    ramStoppingErrorWith d f (deriv f) p_X s_D s_P u = ramStoppingError d f p_X s_D s_P u := by
  rfl

/-- Definitional unfolding of `ramStoppingError`. -/
theorem ramStoppingError_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) : ramStoppingError d f p_X s_D s_P u = fun v ↦
      Real.log (rdpfCoeffCMax d f p_X s_D s_P (fun i ↦ (u i).toReal) v) -
        ∑ y : X, (u y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y *
          Real.log (rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y) := by
  funext v
  simp only [ramStoppingError, ramStoppingErrorWith_apply, rdpfCoeffCMaxWith_deriv,
    rdpfCoeffCWith_deriv]

/-- Evaluation of `ramStoppingError` at auxiliary vector `v`. -/
@[simp, grind =] theorem ramStoppingError_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u : PMF X) (v : X → ℝ) : ramStoppingError d f p_X s_D s_P u v =
      Real.log (rdpfCoeffCMax d f p_X s_D s_P (fun i ↦ (u i).toReal) v) -
        ∑ y : X, (u y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y *
          Real.log (rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y) := by
  simp only [ramStoppingError, ramStoppingErrorWith_apply, rdpfCoeffCMaxWith_deriv,
    rdpfCoeffCWith_deriv]

/-- Unconditional nonnegativity of `ramStoppingErrorWith`. -/
theorem ramStoppingErrorWith_nonneg (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) : 0 ≤ ramStoppingErrorWith d f df p_X s_D s_P u v := by
  set c := rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v
  set cmax := rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v
  have hsum_le : ∑ y : X, (u y).toReal * c y * Real.log (c y) ≤
      ∑ y : X, (u y).toReal * c y * Real.log cmax := Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (rdpfCoeffCWith_pos d f df p_X s_D s_P u v y)
        (le_rdpfCoeffCMaxWith d f df p_X s_D s_P _ v y))
      (mul_nonneg ENNReal.toReal_nonneg (rdpfCoeffCWith_pos d f df p_X s_D s_P u v y).le)
  have hsum_eq : ∑ y : X, (u y).toReal * c y * Real.log cmax = Real.log cmax := by
    rw [← Finset.sum_mul, sum_mul_rdpfCoeffCWith_eq_one d f df p_X s_D s_P u v, one_mul]
  rw [ramStoppingErrorWith_apply]; linarith

/-- Unconditional nonnegativity of `ramStoppingError`. -/
theorem ramStoppingError_nonneg (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) : 0 ≤ ramStoppingError d f p_X s_D s_P u v :=
  ramStoppingErrorWith_nonneg d f (deriv f) p_X s_D s_P u v

/-- Exact identity `ramRateUpperBoundWith - ramRateLowerBoundWith = ramStoppingErrorWith`. -/
theorem ramStoppingErrorWith_eq_upper_sub_lower (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P D P : ℝ) (u : PMF X) (v : X → ℝ) :
    ramRateUpperBoundWith d f df p_X s_D s_P D P u v -
        ramRateLowerBoundWith d f df p_X s_D s_P D P u v =
      ramStoppingErrorWith d f df p_X s_D s_P u v := by
  rw [ramRateUpperBoundWith_def, ramRateLowerBoundWith_def, ramStoppingErrorWith_apply]; ring

/-- Exact identity `ramRateUpperBound - ramRateLowerBound = ramStoppingError`. -/
theorem ramStoppingError_eq_upper_sub_lower (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P D P : ℝ) (u : PMF X) (v : X → ℝ) :
    ramRateUpperBound d f p_X s_D s_P D P u v - ramRateLowerBound d f p_X s_D s_P D P u v =
      ramStoppingError d f p_X s_D s_P u v := by
  simpa only [ramRateUpperBoundWith_deriv, ramRateLowerBoundWith_deriv,
    ramStoppingErrorWith_deriv] using
    ramStoppingErrorWith_eq_upper_sub_lower d f (deriv f) p_X s_D s_P D P u v

/-- Stopping tolerance guarantee for `ramRateUpperBoundWith` and `ramRateLowerBoundWith`:
$\omega_{\partial f} < \varepsilon \implies R_U - R_L < \varepsilon$. -/
theorem ramRateUpperBoundWith_sub_ramRateLowerBoundWith_lt {d : X → X → ℝ} {f df : ℝ → ℝ}
    {p_X : PMF X} {s_D s_P D P : ℝ} {u : PMF X} {v : X → ℝ} {ε : ℝ}
    (hω : ramStoppingErrorWith d f df p_X s_D s_P u v < ε) :
    ramRateUpperBoundWith d f df p_X s_D s_P D P u v -
      ramRateLowerBoundWith d f df p_X s_D s_P D P u v < ε := by
  rwa [ramStoppingErrorWith_eq_upper_sub_lower]

/-- Stopping tolerance guarantee: $\omega < \varepsilon \implies R_U - R_L < \varepsilon$. -/
theorem ramRateUpperBound_sub_ramRateLowerBound_lt {d : X → X → ℝ} {f : ℝ → ℝ} {p_X : PMF X}
    {s_D s_P D P : ℝ} {u : PMF X} {v : X → ℝ} {ε : ℝ}
    (hω : ramStoppingError d f p_X s_D s_P u v < ε) :
    ramRateUpperBound d f p_X s_D s_P D P u v -
      ramRateLowerBound d f p_X s_D s_P D P u v < ε := by
  rwa [ramStoppingError_eq_upper_sub_lower]

/-- **Subgradient-generalized Algorithm 2 (`alg: RAM`) Bregman-repaired rate bracket and stopping
gap** (without differentiability of `f`). -/
theorem ram_alg2_rate_bounds_and_gap_with [MeasurableSpace X] [MeasurableSingletonClass X]
    {f df : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdf : IsConvexSubgradOn f df (Set.Ioi 0)) (d : X → X → ℝ) {p_X u : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0) {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P)
    {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let Qhat := rdpfTiltedChannelWith d f df p_X s_D s_P u v
    let qhat := rdpfTiltedMarginalWith d f df p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal f p_X qhat
    ramRateLowerBoundWith d f df p_X s_D s_P D P u v - s_P * pmfFDivBregmanWith f df p_X qhat v ≤
        rdpfReal p_X d (pmfFDiv f) D P ∧
      rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBoundWith d f df p_X s_D s_P D P u v ∧
      ramRateUpperBoundWith d f df p_X s_D s_P D P u v -
          (ramRateLowerBoundWith d f df p_X s_D s_P D P u v -
            s_P * pmfFDivBregmanWith f df p_X qhat v) =
        ramStoppingErrorWith d f df p_X s_D s_P u v +
          s_P * pmfFDivBregmanWith f df p_X qhat v := by
  intro Qhat qhat D P
  refine ⟨ramRateLowerBoundWith_sub_bregman_le_rdpfReal hf hf1 hdf d hp hu hsD hsP hv,
    (rdpfReal_le_ramRateUpperBoundWith df hf hf1 d hp hu s_D s_P hv).2, ?_⟩
  linarith [ramStoppingErrorWith_eq_upper_sub_lower d f df p_X s_D s_P D P u v]

/-- **Algorithm 2 (`alg: RAM`) Bregman-repaired rate bracket and stopping gap**. -/
theorem ram_alg2_rate_bounds_and_gap [MeasurableSpace X] [MeasurableSingletonClass X]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) {p_X u : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0) {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P)
    {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let Qhat := rdpfTiltedChannel d f p_X s_D s_P u v
    let qhat := rdpfTiltedMarginal d f p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal f p_X qhat
    ramRateLowerBound d f p_X s_D s_P D P u v - s_P * pmfFDivBregman f p_X qhat v ≤
        rdpfReal p_X d (pmfFDiv f) D P ∧
      rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBound d f p_X s_D s_P D P u v ∧
      ramRateUpperBound d f p_X s_D s_P D P u v -
          (ramRateLowerBound d f p_X s_D s_P D P u v - s_P * pmfFDivBregman f p_X qhat v) =
        ramStoppingError d f p_X s_D s_P u v + s_P * pmfFDivBregman f p_X qhat v := by
  simpa only [rdpfTiltedChannelWith_deriv, rdpfTiltedMarginalWith_deriv,
    ramRateLowerBoundWith_deriv, pmfFDivBregmanWith_deriv, ramRateUpperBoundWith_deriv,
    ramStoppingErrorWith_deriv] using
    ram_alg2_rate_bounds_and_gap_with hf hf1 (isConvexSubgradOn_deriv hf hdiff) d hp hu hsD hsP hv

/-- **Total-variation (`fTV`) Algorithm 2 (`alg: RAM`) Bregman-repaired rate bracket and stopping
gap**, instantiated at `fDivRightSlope fTV 0` without differentiability hypotheses. -/
theorem ram_alg2_rate_bounds_and_gap_fTV [MeasurableSpace X] [MeasurableSingletonClass X]
    (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let df := fDivRightSlope fTV 0
    let Qhat := rdpfTiltedChannelWith d fTV df p_X s_D s_P u v
    let qhat := rdpfTiltedMarginalWith d fTV df p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal fTV p_X qhat
    ramRateLowerBoundWith d fTV df p_X s_D s_P D P u v -
        s_P * pmfFDivBregmanWith fTV df p_X qhat v ≤
        rdpfReal p_X d (pmfFDiv fTV) D P ∧
      rdpfReal p_X d (pmfFDiv fTV) D P ≤ ramRateUpperBoundWith d fTV df p_X s_D s_P D P u v ∧
      ramRateUpperBoundWith d fTV df p_X s_D s_P D P u v -
          (ramRateLowerBoundWith d fTV df p_X s_D s_P D P u v -
            s_P * pmfFDivBregmanWith fTV df p_X qhat v) =
        ramStoppingErrorWith d fTV df p_X s_D s_P u v +
          s_P * pmfFDivBregmanWith fTV df p_X qhat v :=
  ram_alg2_rate_bounds_and_gap_with convexOn_fTV fTV_one
    (isConvexSubgradOn_fDivRightSlope_zero convexOn_fTV) d hp hu hsD hsP hv

/-- **Subgradient-parameterized Algorithm 2 loop termination (`while ω ≥ ε`)** when
`ramMarginalSeqWith` converges to a full-support limit marginal `h_inf`. -/
theorem tendsto_ramStoppingErrorWith_zero_of_tendsto_pos {d : X → X → ℝ} {f df : ℝ → ℝ}
    {p_X h₀ : PMF X} {s_D s_P : ℝ} {v : PMF X → X → ℝ} (hh₀ : ∀ y, h₀ y ≠ 0) {h_inf : PMF X}
    (hh_inf : ∀ y, h_inf y ≠ 0)
    (htend : ∀ y, Tendsto (fun n ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n y).toReal)
      atTop (𝓝 (h_inf y).toReal)) :
    Tendsto (fun n ↦ ramStoppingErrorWith d f df p_X s_D s_P
        (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)
        (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n))) atTop (𝓝 0) := by
  let hn (n : ℕ) := ramMarginalSeqWith d f df p_X s_D s_P v h₀ n
  let cn (n : ℕ) (y : X) : ℝ :=
    rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (hn n i).toReal) (v (hn n)) y
  have hcn_tend (y : X) : Tendsto (fun n ↦ cn n y) atTop (𝓝 1) := by
    have heq (n : ℕ) : cn n y = (hn (n + 1) y).toReal / (hn n y).toReal := by
      dsimp only [cn, hn]
      rw [← rdpfTiltedMarginalWith_div_eq_rdpfCoeffCWith d f df p_X s_D s_P (v (hn n))
        (ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ n y), ramMarginalSeqWith_succ]
    have hpos := ENNReal.toReal_pos (hh_inf y) (h_inf.apply_ne_top y)
    have hdiv := ((tendsto_add_atTop_iff_nat 1).mpr (htend y)).div (htend y) hpos.ne'
    rw [div_self hpos.ne'] at hdiv; exact hdiv.congr fun n ↦ (heq n).symm
  have hmax_tend : Tendsto (fun n ↦
      rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (hn n i).toReal) (v (hn n)))
      atTop (𝓝 1) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦
        ha.trans_le (one_le_rdpfCoeffCMaxWith d f df p_X s_D s_P (hn n) (v (hn n))),
      fun b hb ↦ ?_⟩
    filter_upwards [eventually_all.mpr fun y ↦ (hcn_tend y).eventually (Iio_mem_nhds hb)]
      with n hlt
    rw [rdpfCoeffCMaxWith_def, Finset.sup'_lt_iff]; exact fun y _ ↦ hlt y
  have hlog_max : Tendsto (fun n ↦ Real.log
      (rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (hn n i).toReal) (v (hn n))))
      atTop (𝓝 0) := by
    have ht := (Real.continuousAt_log one_ne_zero).tendsto.comp hmax_tend
    rwa [Real.log_one] at ht
  have hsum_tend : Tendsto (fun n ↦ ∑ y : X, (hn n y).toReal * cn n y * Real.log (cn n y))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ∑ y : X, (hn n y).toReal * cn n y * Real.log (cn n y))
        atTop (𝓝 (∑ _y : X, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun y _ ↦ by
        have hlogc : Tendsto (fun n ↦ Real.log (cn n y)) atTop (𝓝 0) := by
          have ht := (Real.continuousAt_log one_ne_zero).tendsto.comp (hcn_tend y)
          rwa [Real.log_one] at ht
        have hm := ((htend y).mul (hcn_tend y)).mul hlogc; rwa [mul_zero] at hm
    rwa [Finset.sum_const_zero] at h1
  have hsub := hlog_max.sub hsum_tend; rw [sub_zero] at hsub
  exact hsub.congr fun n ↦ (ramStoppingErrorWith_apply ..).symm

/-- **Algorithm 2 loop termination (`while ω ≥ ε`)** when `ramMarginalSeq` converges to a
full-support limit marginal `h_inf`. -/
theorem tendsto_ramStoppingError_zero_of_tendsto_pos {d : X → X → ℝ} {f : ℝ → ℝ} {p_X h₀ : PMF X}
    {s_D s_P : ℝ} {v : PMF X → X → ℝ} (hh₀ : ∀ y, h₀ y ≠ 0) {h_inf : PMF X}
    (hh_inf : ∀ y, h_inf y ≠ 0)
    (htend : ∀ y, Tendsto (fun n ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal)
      atTop (𝓝 (h_inf y).toReal)) :
    Tendsto (fun n ↦ ramStoppingError d f p_X s_D s_P (ramMarginalSeq d f p_X s_D s_P v h₀ n)
      (v (ramMarginalSeq d f p_X s_D s_P v h₀ n))) atTop (𝓝 0) := by
  simpa only [ramStoppingErrorWith_deriv, ramMarginalSeqWith_deriv] using
    tendsto_ramStoppingErrorWith_zero_of_tendsto_pos (d := d) (f := f) (df := deriv f)
      (p_X := p_X) (h₀ := h₀) (s_D := s_D) (s_P := s_P) (v := v) hh₀ hh_inf
      (by simpa only [ramMarginalSeqWith_deriv] using htend)

end Algorithm2RAM

end Papers.arxiv_2408_15015
end
