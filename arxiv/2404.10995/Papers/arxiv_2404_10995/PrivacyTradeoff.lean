module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v2), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_10995.PrivacyMechanism
public import Papers.arxiv_2404_10995.StronglyConvexPCSGD

import Papers.arxiv_2404_10995.RolloutConstruct

/-!
# Privacy-Utility Trade-Offs and Counterexamples for Strongly Convex PCSGD

Formalizes the Section 3.2 privacy-utility trade-off corollaries and
accompanying sharpness/errata counterexamples of Qiang Li, Michal Yemini, and Hoi-To Wai,
`arXiv:2404.10995v2`:

1. **Unscaled Corollary 1 counterexample (`\label{thm:dp}`, lines 450–455)**:
   `exists_cor_dp_literal_counterexample` shows that at `d = 1`, `m = 1`, `T = 4`, `c = 1`,
   `ε = 4`, `δ = Real.exp (-2) ∈ (0, 1)`, the unscaled formula
   `σ_DP = c * Real.sqrt (T * Real.log (1 / δ)) / (m * ε)` fails `(ε, δ)`-indistinguishability
   even on the final iterate `θ_4`, refuting `(ε, δ)`-DP without a constant multiplier.
2. **Corollary 2 (`\label{cor:finite}`, lines 469–480)**: defines `pcsgdFiniteDelta` and
   `pcsgdFiniteOptStep`, proves that `γ^⋆ < 0` in the small-initialization regime `Δ > 1` both
   universally (`pcsgdFiniteOptStep_neg_of_lt`,
   `exists_cor_finite_negative_stepsize_counterexample`) and on a strongly convex performative
   model (`exists_stronglyConvex_cor_finite_model`), and proves the finite-horizon optimal
   constant-step convergence bounds across `Real.exp (-T) ≤ Δ < 1`
   (`pcsgd_stronglyConvex_finite_horizon_opt_le`, `pcsgd_stronglyConvex_finite_horizon_privacy_le`).
3. **Corollary 3 (`\label{cor:asym}`, lines 486–496)**: defines the optimal asymptotic clipping
   threshold `pcsgdAsymOptClip` (`c^⋆ = 2 * G * m ^ 2 * ε ^ 2 / (d * Real.log (1 / δ) + 2 * m ^ 2 *
   ε ^ 2)`), proves its exact quadratic optimality (`pcsgdAsymOptClip_le_quad`), and derives the
   asymptotic expected squared distance bound `pcsgd_stronglyConvex_asymptotic_privacy_le`.

## Formalization Notes

- **Unscaled noise multiplier in Corollary 1 (`arXiv:2404.10995v2`)**:
  `exists_cor_dp_literal_counterexample` exhibits adjacent 1-element databases satisfying every
  hypothesis of literal Corollary 1 whose 4-step `PCSGD` laws (`N(4, 2)` vs. `N(-4, 2)`) fail
  `(4, Real.exp (-2))`-indistinguishability; see
  `isDifferentiallyPrivate_pcsgdDPTranscriptMechanism` in `PrivacyMechanism` for the repaired bound.
- **Small-initialization sign of `γ^⋆` in Corollary 2**
  **(`arXiv:2404.10995v2`)**:
  when `‖θ_0 - θ_PS‖ ^ 2 < 2 * (2 * (c ^ 2 + G ^ 2) + d * σ_DP ^ 2) / (T * μ_tilde ^ 2)`,
  `Δ(μ_tilde) > 1` and `γ^⋆ = Real.log (Δ(μ_tilde)⁻¹) / (μ_tilde * T) < 0`
  (`exists_cor_finite_negative_stepsize_counterexample`, `exists_stronglyConvex_cor_finite_model`);
  `pcsgd_stronglyConvex_finite_horizon_opt_le` establishes the bound on `Real.exp (-T) ≤ Δ < 1`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10995

open Filter InformationTheory MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Counterexample to literal unscaled Corollary 1 (`thm:dp`, lines 450–455) -/

section CounterexampleCorollary1

private def coordZero1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0

private lemma measurable_coordZero1D : Measurable coordZero1D :=
  (measurable_pi_apply (0 : Fin 1)).comp (WithLp.measurable_ofLp 2 (Fin 1 → ℝ))

private lemma map_coordZero1D_multivariateGaussian_smul_one
    (u : EuclideanSpace ℝ (Fin 1)) (v : ℝ≥0) :
    (multivariateGaussian u ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).map coordZero1D =
      gaussianReal (u 0) v := by
  have heq : coordZero1D = (fun f : Fin 1 → ℝ ↦ f 0) ∘ WithLp.ofLp := rfl
  rw [heq, ← Measure.map_map (measurable_pi_apply 0) (WithLp.measurable_ofLp 2 _),
    multivariateGaussian_smul_one_map_ofLp]
  exact (measurePreserving_eval (fun i : Fin 1 ↦ gaussianReal (u i) v) 0).map_eq

private lemma comp_gaussianReal_add {X : Type*} [MeasurableSpace X] {M : Measure X}
    {f : X → ℝ} (hf : Measurable f) {m₀ a : ℝ} {w v : ℝ≥0}
    (hM : M.map f = gaussianReal m₀ w)
    {κ : Kernel X (EuclideanSpace ℝ (Fin 1))}
    (hκ : ∀ x, (κ x).map coordZero1D = gaussianReal (f x + a) v) :
    (κ ∘ₘ M).map coordZero1D = gaussianReal (m₀ + a) (w + v) := by
  ext E hE
  rw [Measure.map_apply measurable_coordZero1D hE,
    Measure.bind_apply (measurable_coordZero1D hE) (Kernel.measurable κ).aemeasurable]
  have h1 : (fun x : X ↦ κ x (coordZero1D ⁻¹' E)) =
      fun x ↦ gaussianReal (f x + a) v E := by
    ext x
    rw [← Measure.map_apply measurable_coordZero1D hE, hκ x]
  have hmeas_g : Measurable (fun r : ℝ ↦ gaussianReal (r + a) v E) := by
    have hpush : (fun r : ℝ ↦ gaussianReal (r + a) v E) =
        fun r ↦ ((gaussianReal a v).map (fun y ↦ r + y)) E := by
      ext r
      simpa [add_comm] using
        congrArg (fun ν : Measure ℝ ↦ ν E) (gaussianReal_map_add_const (μ := a) (v := v) r).symm
    rw [hpush]
    have hadd : Measurable (Function.uncurry fun r y : ℝ ↦ r + y) :=
      measurable_fst.add measurable_snd
    exact (Measure.measurable_coe hE).comp (measurable_map_pushforward (gaussianReal a v) hadd)
  rw [h1, ← lintegral_map hmeas_g hf, hM]
  have hconv : ((gaussianReal m₀ w) ∗ (gaussianReal a v)) E = gaussianReal (m₀ + a) (w + v) E :=
    congrArg (fun ν : Measure ℝ ↦ ν E) gaussianReal_conv_gaussianReal
  have hadd_p : Measurable (fun x : ℝ × ℝ ↦ x.1 + x.2) := measurable_fst.add measurable_snd
  rw [← hconv, Measure.conv, Measure.map_apply hadd_p hE, Measure.prod_apply (hadd_p hE)]
  refine lintegral_congr fun r ↦ ?_
  have hr : gaussianReal (r + a) v = (gaussianReal a v).map (fun y ↦ r + y) := by
    simpa [add_comm] using (gaussianReal_map_add_const (μ := a) (v := v) r).symm
  rw [hr, Measure.map_apply (measurable_const_add r) hE]
  rfl

private lemma map_coordZero1D_pcsgd1D_iter {a σ_DP : ℝ} (ha : |a| ≤ 1) :
    let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ a)
    let D : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ u₀
    let shift : Fin 1 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ z ↦ -z
    let hshift : ∀ i, Measurable (Function.uncurry (shift i)) := fun _ ↦ measurable_const
    let hg : Measurable (Function.uncurry g) := measurable_snd.neg
    ∀ t : ℕ,
      (pcsgdDPFinalMechanism Set.univ (Measure.dirac 0) (Measure.dirac ()) hshift hg 1 σ_DP
          (fun _ ↦ 1) t D).map coordZero1D =
        gaussianReal ((t : ℝ) * a) (t • ⟨σ_DP ^ 2, sq_nonneg _⟩) := by
  intro u₀ D shift g hshift hg
  set v : ℝ≥0 := ⟨σ_DP ^ 2, sq_nonneg _⟩
  have hnorm_neg : ‖-u₀‖ ≤ 1 := by
    rw [norm_neg, ← Real.sqrt_sq (norm_nonneg u₀), EuclideanSpace.real_norm_sq_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hu₀0 : u₀ 0 = a := rfl
    rw [hu₀0, Real.sqrt_sq_eq_abs]
    exact ha
  have hclip : clipVec 1 (-u₀) = -u₀ := clipVec_eq_self_of_norm_le zero_le_one hnorm_neg
  intro t
  induction t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_nsmul, gaussianReal_zero_var]
    ext B hB
    rw [Measure.map_apply measurable_coordZero1D hB, pcsgdDPFinalMechanism_def,
      pcsgdDPTranscriptMechanism_def,
      Measure.map_apply (measurable_transcriptLastIter 0) (measurable_coordZero1D hB)]
    have h0 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ν (coordZero1D ⁻¹' B))
      (iterTranscriptMeasure_zero (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
        (pcsgdDPTransitionKernel Set.univ (Measure.dirac ()) hshift hg 1 σ_DP (fun _ ↦ 1) D))
    refine h0.trans ?_
    rw [Measure.dirac_apply' _ (measurable_coordZero1D hB), Measure.dirac_apply' _ hB]
    rfl
  | succ t ih =>
    let κ := pcsgdDPTransitionKernel Set.univ (Measure.dirac ()) hshift hg 1 σ_DP (fun _ ↦ 1) D
    let M_t := iterTranscriptMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) κ t
    have _ : ∀ k, IsMarkovKernel (κ k) := fun _ ↦ inferInstance
    have _ : IsProbabilityMeasure M_t := inferInstance
    have hκ_step : ∀ hist, (κ t hist).map coordZero1D =
        gaussianReal ((coordZero1D ∘ transcriptLastIter t) hist + a) v := fun hist ↦ by
      set θ_t := transcriptLastIter t hist
      have hker_eq : κ t hist =
          multivariateGaussian (θ_t + u₀) ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
        have hdir : κ t hist = pcsgdDPShiftFiberLaw Set.univ 1 σ_DP 1 D shift g θ_t () := by
          ext A hA
          rw [pcsgdDPTransitionKernel_apply Set.univ (Measure.dirac ()) hshift hg 1 σ_DP
            (fun _ ↦ 1) D t hist hA, lintegral_dirac]
        rw [hdir, pcsgdDPShiftFiberLaw_def, pcsgdDPNoisyGradLaw_def, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, div_one, ENNReal.ofReal_one,
          one_smul]
        dsimp only [D, shift, g]
        rw [add_zero, hclip]
        have hproj_id : (fun y : EuclideanSpace ℝ (Fin 1) ↦
            Optimization.metricProj Set.univ (θ_t - (1 : ℝ) • y)) = fun y ↦ θ_t - y := by
          ext y
          rw [Optimization.metricProj_eq_self (mem_univ _), one_smul]
        have hv_coe : (v : ℝ) = σ_DP ^ 2 := NNReal.coe_mk _ _
        rw [hproj_id, ← hv_coe,
          multivariateGaussian_smul_one_map_const_sub (-u₀) θ_t v, sub_neg_eq_add]
      rw [hker_eq, map_coordZero1D_multivariateGaussian_smul_one]
      rfl
    have hih_comp : M_t.map (coordZero1D ∘ transcriptLastIter t) =
        gaussianReal ((t : ℝ) * a) (t • v) := by
      rw [← Measure.map_map measurable_coordZero1D (measurable_transcriptLastIter t)]
      exact ih
    have hsucc : pcsgdDPFinalMechanism Set.univ (Measure.dirac 0) (Measure.dirac ()) hshift hg 1
        σ_DP (fun _ ↦ 1) (t + 1) D = κ t ∘ₘ M_t := by
      rw [pcsgdDPFinalMechanism_def, pcsgdDPTranscriptMechanism_def, iterTranscriptMeasure_succ]
      change (M_t ⊗ₘ κ t).snd = κ t ∘ₘ M_t
      exact Measure.snd_compProd M_t (κ t)
    have hm_eq : ((t + 1 : ℕ) : ℝ) * a = (t : ℝ) * a + a := by push_cast; ring
    rw [hsucc, comp_gaussianReal_add (measurable_coordZero1D.comp (measurable_transcriptLastIter t))
      hih_comp hκ_step, hm_eq, succ_nsmul]

/-- **Counterexample to literal unscaled Corollary 1 (`thm:dp`, lines 450–455)**: at `d = 1`,
`m = 1`, `T = 4`, `c = 1`, `ε = 4` (`ε ≤ T / m ^ 2`), `δ = Real.exp (-2) ∈ (0, 1)`, and the
unscaled noise formula `σ_DP = c * Real.sqrt (T * Real.log (1 / δ)) / (m * ε)`, the `PCSGD`
mechanism with greedy deployment on `X = Set.univ`, `θ_0 = 0`, unit step size `γ = 1`, zero shift,
and `g θ z = -z` fails `(ε, δ)`-indistinguishability on adjacent 1-element databases even for the
final iterate `θ_4`, and therefore neither the final-iterate nor the transcript mechanism is
`(ε, δ)`-differentially private. -/
theorem exists_cor_dp_literal_counterexample :
    ∃ (m T : ℕ) (c ε δ σ_DP : ℝ)
      (D₀ D₀' : Fin m → EuclideanSpace ℝ (Fin 1)),
      let shift : Fin m → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
        fun _ _ _ ↦ 0
      let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
        fun _ z ↦ -z
      let hshift : ∀ i, Measurable (Function.uncurry (shift i)) := fun _ ↦ measurable_const
      let hg : Measurable (Function.uncurry g) := measurable_snd.neg
      1 ≤ m ∧ 1 ≤ T ∧ 0 < c ∧ 0 < ε ∧
      ε ≤ min ((T : ℝ) / (m : ℝ) ^ 2) (2 * Real.log (1 / δ)) ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      σ_DP = c * Real.sqrt ((T : ℝ) * Real.log (1 / δ)) / ((m : ℝ) * ε) ∧
      AdjacentDatasets D₀ D₀' ∧
      ¬ IsApproxIndistinguishable ε δ
        (pcsgdDPFinalMechanism Set.univ (Measure.dirac 0) (Measure.dirac ()) hshift hg c σ_DP
          (fun _ ↦ 1) T D₀)
        (pcsgdDPFinalMechanism Set.univ (Measure.dirac 0) (Measure.dirac ()) hshift hg c σ_DP
          (fun _ ↦ 1) T D₀') ∧
      ¬ IsDifferentiallyPrivate
        (pcsgdDPTranscriptMechanism Set.univ (Measure.dirac 0) (Measure.dirac ()) hshift hg c σ_DP
          (fun _ ↦ 1) T) ε δ := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let D₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₁
  let D₀' : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ -e₁
  let δ : ℝ := Real.exp (-2)
  let σ_DP : ℝ := 1 * Real.sqrt ((4 : ℝ) * Real.log (1 / δ)) / ((1 : ℝ) * 4)
  let shift0 : Fin 1 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ ↦ 0
  let g0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ z ↦ -z
  let hshift0 : ∀ i, Measurable (Function.uncurry (shift0 i)) := fun _ ↦ measurable_const
  let hg0 : Measurable (Function.uncurry g0) := measurable_snd.neg
  have hlog_δ : Real.log (1 / δ) = 2 := by
    dsimp only [δ]
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-2), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hσ_sq : (⟨σ_DP ^ 2, sq_nonneg _⟩ : ℝ≥0) = (1 / 2 : ℝ≥0) := by
    ext
    dsimp only [σ_DP]
    rw [hlog_δ, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hAdj : AdjacentDatasets D₀ D₀' :=
    (adjacentDatasets_iff D₀ D₀').mpr ⟨0, fun i hi ↦ absurd (Subsingleton.elim i 0) hi⟩
  have hnot_ind : ¬ IsApproxIndistinguishable 4 δ
      (pcsgdDPFinalMechanism Set.univ (Measure.dirac 0) (Measure.dirac ()) hshift0 hg0 1 σ_DP
        (fun _ ↦ 1) 4 D₀)
      (pcsgdDPFinalMechanism Set.univ (Measure.dirac 0) (Measure.dirac ()) hshift0 hg0 1 σ_DP
        (fun _ ↦ 1) 4 D₀') := by
    intro hInd
    have hmap := hInd.map measurable_coordZero1D
    have hlaw₁ := map_coordZero1D_pcsgd1D_iter (a := 1) (σ_DP := σ_DP) (by norm_num) 4
    have hlaw₂ := map_coordZero1D_pcsgd1D_iter (a := -1) (σ_DP := σ_DP) (by norm_num) 4
    have he₁_neg : WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) = -e₁ := by ext i; rfl
    rw [he₁_neg] at hlaw₂
    dsimp only at hlaw₁ hlaw₂
    rw [hlaw₁, hlaw₂, hσ_sq] at hmap
    simp only [Nat.cast_ofNat, mul_one, mul_neg, show (4 : ℕ) • (1 / 2 : ℝ≥0) = (2 : ℝ≥0) by
      ext; push_cast; norm_num] at hmap
    have hsymm : (gaussianReal 4 2).map (fun x ↦ 8 - x) = gaussianReal 4 2 := by
      simpa [show (8 - 4 : ℝ) = 4 by norm_num] using gaussianReal_map_const_sub (μ := 4) (v := 2) 8
    have hIci_eq : gaussianReal 4 2 (Set.Ici 4) = gaussianReal 4 2 (Set.Iic 4) := by
      conv_lhs => rw [← hsymm, Measure.map_apply (by fun_prop) measurableSet_Ici]
      congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
    have hP_half : (gaussianReal 4 2).real (Set.Ici 4) = 1 / 2 := by
      have hunion : Set.Ici (4 : ℝ) ∪ Set.Iic (4 : ℝ) = Set.univ := by ext x; simp
      have hinter : Set.Ici (4 : ℝ) ∩ Set.Iic (4 : ℝ) = {4} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Set.mem_singleton_iff]
        exact ⟨fun hx ↦ le_antisymm hx.2 hx.1, fun hx ↦ hx ▸ ⟨le_rfl, le_rfl⟩⟩
      have _ := nullSingletonClass_gaussianReal (μ := 4) (by norm_num : (2 : ℝ≥0) ≠ 0)
      have hadd := measure_union_add_inter (μ := gaussianReal 4 2) (Set.Ici 4)
        (measurableSet_Iic (a := (4 : ℝ)))
      rw [hunion, hinter, measure_univ, measure_singleton, add_zero, ← hIci_eq] at hadd
      have hreal := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one,
        ← measureReal_def] at hreal
      linarith
    have hQ_tail : (gaussianReal (-4) 2).real (Set.Ici 4) ≤ Real.exp (-16) := by
      have hint := integrable_exp_mul_gaussianReal (μ := -4) (v := 2) 4
      have hmgf : ∫ x, Real.exp (4 * x) ∂gaussianReal (-4) 2 = 1 := by
        have h0 := congrFun (mgf_id_gaussianReal (μ := -4) (v := 2)) 4
        change ∫ x, Real.exp (4 * x) ∂gaussianReal (-4) 2 = _ at h0
        rw [h0]; norm_num
      have hset : Real.exp 16 * (gaussianReal (-4) 2).real (Set.Ici 4) ≤ 1 := calc
        Real.exp 16 * (gaussianReal (-4) 2).real (Set.Ici 4)
            = ∫ _ in Set.Ici 4, Real.exp 16 ∂gaussianReal (-4) 2 := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Set.Ici 4, Real.exp (4 * x) ∂gaussianReal (-4) 2 :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                hint.integrableOn measurableSet_Ici fun x hx ↦
                  Real.exp_le_exp.mpr (by linarith [Set.mem_Ici.mp hx])
        _ ≤ ∫ x, Real.exp (4 * x) ∂gaussianReal (-4) 2 :=
              setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        _ = 1 := hmgf
      have hmul := mul_le_mul_of_nonneg_left hset (Real.exp_pos (-16)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    have hind_Ici := (hmap.approxIndistinguishableReal (measurableSet_Ici (a := (4 : ℝ)))).1
    rw [hP_half] at hind_Ici
    have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hinv_le : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact (inv_le_inv₀ (Real.exp_pos 1) zero_lt_two).mpr hexp1_ge2
    have hexp12 : Real.exp (-12) ≤ 1 / 4096 := calc
      Real.exp (-12) = Real.exp ((12 : ℕ) * (-1 : ℝ)) := by norm_num
      _ = ((Real.exp 1)⁻¹) ^ 12 := by rw [Real.exp_nat_mul, Real.exp_neg]
      _ ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos 1).le) hinv_le 12
      _ = 1 / 4096 := by norm_num
    have hexp2 : δ ≤ 1 / 4 := calc
      δ = Real.exp ((2 : ℕ) * (-1 : ℝ)) := by dsimp only [δ]; norm_num
      _ = ((Real.exp 1)⁻¹) ^ 2 := by rw [Real.exp_nat_mul, Real.exp_neg]
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos 1).le) hinv_le 2
      _ = 1 / 4 := by norm_num
    have hrhs_lt : Real.exp 4 * (gaussianReal (-4) 2).real (Set.Ici 4) + δ ≤
        1 / 4096 + 1 / 4 := calc
      Real.exp 4 * (gaussianReal (-4) 2).real (Set.Ici 4) + δ
          ≤ Real.exp 4 * Real.exp (-16) + δ := by gcongr
      _ = Real.exp (-12) + δ := by rw [← Real.exp_add]; norm_num
      _ ≤ 1 / 4096 + 1 / 4 := add_le_add hexp12 hexp2
    linarith
  refine ⟨1, 4, 1, 4, δ, σ_DP, D₀, D₀', ?_⟩
  dsimp only
  refine ⟨le_rfl, by omega, zero_lt_one, by norm_num, ?_, hδ_mem, by push_cast; rfl, hAdj,
    hnot_ind, fun hDP ↦ ?_⟩
  · rw [hlog_δ]; norm_num
  · have hDP_final := hDP.map (measurable_transcriptLastIter 4)
    rw [isDifferentiallyPrivate_iff] at hDP_final
    exact hnot_ind (hDP_final D₀ D₀' hAdj)

end CounterexampleCorollary1

/-! ### Corollary 2 (`cor:finite`, lines 469–480): counterexample and finite-horizon bound -/

section Corollary2

/-- Finite-horizon dimensionless variance-to-initialization ratio `Δ(μ_tilde)` in Corollary 2
(`eq:gamma_star`, line 473): `2 * (2 * (c ^ 2 + G ^ 2) + d * σ_DP ^ 2) / (T * μ_tilde ^ 2 * r₀_sq)`.
-/
noncomputable def pcsgdFiniteDelta (d T : ℕ) (μ_tilde c G σ_DP r₀_sq : ℝ) : ℝ :=
  2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / ((T : ℝ) * μ_tilde ^ 2 * r₀_sq)

/-- Definitional unfolding of `pcsgdFiniteDelta`. -/
theorem pcsgdFiniteDelta_def (d T : ℕ) (μ_tilde c G σ_DP r₀_sq : ℝ) :
    pcsgdFiniteDelta d T μ_tilde c G σ_DP r₀_sq =
      2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / ((T : ℝ) * μ_tilde ^ 2 * r₀_sq) :=
  rfl

/-- Finite-horizon constant step size `γ^⋆ = Real.log (Δ⁻¹) / (μ_tilde * T)` in Corollary 2
(`eq:gamma_star`, line 473). -/
noncomputable def pcsgdFiniteOptStep (T : ℕ) (μ_tilde Δ : ℝ) : ℝ :=
  Real.log (Δ⁻¹) / (μ_tilde * (T : ℝ))

/-- Definitional unfolding of `pcsgdFiniteOptStep`. -/
theorem pcsgdFiniteOptStep_def (T : ℕ) (μ_tilde Δ : ℝ) :
    pcsgdFiniteOptStep T μ_tilde Δ = Real.log (Δ⁻¹) / (μ_tilde * (T : ℝ)) :=
  rfl

/-- Whenever `0 < r₀_sq < 2 * (2 * (c ^ 2 + G ^ 2) + d * σ_DP ^ 2) / (T * μ_tilde ^ 2)`
(`0 < μ_tilde`, `1 ≤ T`), `pcsgdFiniteDelta d T μ_tilde c G σ_DP r₀_sq > 1` and
`pcsgdFiniteOptStep` is strictly negative. -/
theorem pcsgdFiniteOptStep_neg_of_lt {d T : ℕ} {μ_tilde c G σ_DP r₀_sq : ℝ}
    (hμ : 0 < μ_tilde) (hT : 1 ≤ T) (hr₀_pos : 0 < r₀_sq)
    (hr₀_lt : r₀_sq < 2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / ((T : ℝ) * μ_tilde ^ 2)) :
    1 < pcsgdFiniteDelta d T μ_tilde c G σ_DP r₀_sq ∧
      pcsgdFiniteOptStep T μ_tilde (pcsgdFiniteDelta d T μ_tilde c G σ_DP r₀_sq) < 0 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hden_pos : 0 < (T : ℝ) * μ_tilde ^ 2 * r₀_sq := by positivity
  have hnum_gt : (T : ℝ) * μ_tilde ^ 2 * r₀_sq <
      2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) := by
    have hmul := (lt_div_iff₀ (mul_pos hT_pos (sq_pos_of_pos hμ))).mp hr₀_lt
    linarith
  have hΔ_gt1 : 1 < pcsgdFiniteDelta d T μ_tilde c G σ_DP r₀_sq := by
    rw [pcsgdFiniteDelta_def, one_lt_div hden_pos]
    exact hnum_gt
  refine ⟨hΔ_gt1, ?_⟩
  rw [pcsgdFiniteOptStep_def]
  exact div_neg_of_neg_of_pos
    (Real.log_neg (inv_pos.mpr (zero_lt_one.trans hΔ_gt1)) (inv_lt_one_of_one_lt₀ hΔ_gt1))
    (mul_pos hμ hT_pos)

/-- **Counterexample to literal Corollary 2 (`cor:finite`, lines 469–474)**: for any parameters
satisfying `0 < μ_tilde`, `1 ≤ T`, `0 < c < G`, and any noise scale `σ_DP`, there exists a
positive initial squared distance `r₀_sq > 0` for which
`Δ = pcsgdFiniteDelta d T μ_tilde c G σ_DP r₀_sq > 1` and `pcsgdFiniteOptStep T μ_tilde Δ < 0`,
violating positive step size. -/
theorem exists_cor_finite_negative_stepsize_counterexample {d T : ℕ} {μ_tilde c G : ℝ}
    (hμ : 0 < μ_tilde) (hT : 1 ≤ T) (hc : 0 < c) (hcG : c < G) (σ_DP : ℝ) :
    ∃ r₀_sq : ℝ, 0 < r₀_sq ∧
      1 < pcsgdFiniteDelta d T μ_tilde c G σ_DP r₀_sq ∧
      pcsgdFiniteOptStep T μ_tilde (pcsgdFiniteDelta d T μ_tilde c G σ_DP r₀_sq) < 0 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hG_pos : 0 < G := hc.trans hcG
  have hub_pos : 0 < 2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / ((T : ℝ) * μ_tilde ^ 2) :=
    div_pos (by positivity) (by positivity)
  refine ⟨(2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / ((T : ℝ) * μ_tilde ^ 2)) / 2,
    half_pos hub_pos, ?_⟩
  exact pcsgdFiniteOptStep_neg_of_lt hμ hT (half_pos hub_pos) (half_lt_self hub_pos)

/-- Concrete strongly convex performative model on `EuclideanSpace ℝ (Fin 1)` satisfying A1, A2,
A3, A5, `L * β < μ`, `IsPerformativeStableOn`, `0 < c < G`, `1 ≤ T`, and `0 < ‖θ_0 - θ_PS‖ ^ 2` for
which Corollary 2's step size `pcsgdFiniteOptStep` is strictly negative. -/
theorem exists_stronglyConvex_cor_finite_model :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1))) (D : EuclideanSpace ℝ (Fin 1) → Measure ℝ)
      (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (θ₀ θ_PS : EuclideanSpace ℝ (Fin 1)) (μ L c G β σ_DP : ℝ) (T : ℕ),
      IsClosed X ∧ IsExpectedStronglyConvex X D ℓ g μ ∧ HasLipschitzLossGrad X ℓ g L 0 ∧
      HasBoundedLossGrad X g G ∧ IsW1SensitiveOn X D β ∧ L * β < μ ∧
      IsPerformativeStableOn X D ℓ θ_PS ∧ θ₀ ∈ X ∧ 0 < c ∧ c < G ∧ 0 ≤ σ_DP ∧ 1 ≤ T ∧
      0 < ‖θ₀ - θ_PS‖ ^ 2 ∧
      pcsgdFiniteOptStep T (μ - L * β)
        (pcsgdFiniteDelta 1 T (μ - L * β) c G σ_DP (‖θ₀ - θ_PS‖ ^ 2)) < 0 := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let D : EuclideanSpace ℝ (Fin 1) → Measure ℝ := fun _ ↦ Measure.dirac 0
  let ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun θ _ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun θ _ ↦ θ
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hfderiv : ∀ θ : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ θ) θ := fun θ ↦ by
    let ev : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hev : ∀ x : EuclideanSpace ℝ (Fin 1), ev x = x 0 := fun x ↦ by
      simp [ev, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    have hsq_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
        fun x ↦ (1 / 2 : ℝ) * (ev x) ^ 2 := by
      ext x
      rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hev]
    rw [hsq_eq]
    refine (((hasDerivAt_pow 2 (ev θ)).comp_hasFDerivAt θ ev.hasFDerivAt).const_mul
      (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hev, innerSL_apply_apply]
    rw [real_inner_eq_re_inner ℝ, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_one, RCLike.re_to_real, star_trivial,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    ring
  have hsc_univ :
      StrongConvexOn X 1 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun θ : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * ‖θ‖ ^ 2 - (1 : ℝ) / 2 * ‖θ‖ ^ 2) = fun _ ↦ (0 : ℝ) := by ext; ring
    rw [hzero]
    exact convexOn_const (0 : ℝ) (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
  have hA1 : IsExpectedStronglyConvex X D ℓ g 1 := by
    refine ⟨zero_lt_one, convex_closedBall 0 1, fun _ _ ↦ ⟨?_, fun θ _ ↦ ?_⟩⟩
    · simpa [expectedLoss_def, ℓ] using hsc_univ
    · simpa [expectedLoss_def, expectedGrad_def, ℓ, g] using hfderiv θ
  have hA2 : HasLipschitzLossGrad X ℓ g 1 0 :=
    ⟨zero_le_one, fun θ _ ↦ hfderiv θ,
      fun θ₁ _ θ₂ _ z₁ z₂ ↦ by
        simp only [g, one_mul]
        exact le_add_of_nonneg_right dist_nonneg,
      fun _ _ _ ↦ by dsimp only [ℓ]; positivity⟩
  have hA3 : HasBoundedLossGrad X g 2 :=
    ⟨by norm_num, fun θ hθ _ ↦ (mem_closedBall_zero_iff.mp hθ).trans (by norm_num)⟩
  have hA5 : IsW1SensitiveOn X D 0 :=
    ⟨le_rfl, fun _ _ _ _ ↦ by simp [D, TauCeti.wassersteinEDist_self]⟩
  have hPS : IsPerformativeStableOn X D ℓ 0 := by
    rw [isPerformativeStable_iff_expectedLoss]
    refine ⟨Metric.mem_closedBall_self zero_le_one, isMinOn_iff.mpr fun θ _ ↦ ?_⟩
    simp only [expectedLoss_apply, D, integral_dirac, ℓ, norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  have hθ₀_sq : ‖θ₀‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    change (1 / 2 : ℝ) ^ 2 = 1 / 4
    norm_num
  have hθ₀_mem : θ₀ ∈ X := by
    rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg θ₀), hθ₀_sq]
    exact Real.sqrt_le_one.mpr (by norm_num)
  refine ⟨X, D, ℓ, g, θ₀, 0, 1, 1, 1, 2, 0, 0, 1, Metric.isClosed_closedBall, hA1, hA2, hA3,
    hA5, by norm_num, hPS, hθ₀_mem, zero_lt_one, by norm_num, le_rfl, le_rfl, ?_, ?_⟩
  · rw [sub_zero, hθ₀_sq]; norm_num
  · rw [sub_zero, hθ₀_sq]
    exact (pcsgdFiniteOptStep_neg_of_lt (by norm_num) le_rfl (by norm_num) (by norm_num)).2

section FiniteHorizonBounds

variable {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Set (EuclideanSpace ℝ (Fin d))} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
  {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {μ L ℓ_star c G β σ_DP : ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {z : ℕ → Ω → Z}
  {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {θ_PS : EuclideanSpace ℝ (Fin d)} {t : ℕ}

/-- **Repaired Corollary 2 (`cor:finite`, lines 469–480)**: for a `PCSGD` rollout with constant
step size `γ = pcsgdFiniteOptStep (t + 1) (μ - L * β) Δ` where
`Δ = pcsgdFiniteDelta d (t + 1) (μ - L * β) c G σ_DP (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P)` satisfies
`Real.exp (-(t + 1 : ℝ)) ≤ Δ < 1` (`0 < ∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P`), the `(t + 1)`-step iterate
satisfies
`∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤ (2 * (2 * (c ^ 2 + G ^ 2) + d * σ_DP ^ 2) /
((t + 1) * (μ - L * β) ^ 2)) * (1 + Real.log (Δ⁻¹)) + 8 * max (G - c) 0 ^ 2 / (μ - L * β) ^ 2`. -/
theorem pcsgd_stronglyConvex_finite_horizon_opt_le
    (hX_closed : IsClosed X) (hμ : IsExpectedStronglyConvex X D ℓ g μ)
    (hLip : HasLipschitzLossGrad X ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn X D β)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (hg_meas : Measurable (Function.uncurry g))
    (hps : IsPerformativeStableOn X D ℓ θ_PS) (hβL : L * β < μ) (hG : HasBoundedLossGrad X g G)
    (hr₀ : 0 < ∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P)
    (hΔ_lo : Real.exp (-((t + 1 : ℕ) : ℝ)) ≤
      pcsgdFiniteDelta d (t + 1) (μ - L * β) c G σ_DP (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P))
    (hΔ_hi : pcsgdFiniteDelta d (t + 1) (μ - L * β) c G σ_DP (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) < 1)
    (hrun : IsPCSGDRun ℱ P X D g c σ_DP
      (fun _ ↦ pcsgdFiniteOptStep (t + 1) (μ - L * β)
        (pcsgdFiniteDelta d (t + 1) (μ - L * β) c G σ_DP (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P))) θ z ζ) :
    let Δ := pcsgdFiniteDelta d (t + 1) (μ - L * β) c G σ_DP (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P)
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) /
          (((t + 1 : ℕ) : ℝ) * (μ - L * β) ^ 2)) * (1 + Real.log (Δ⁻¹)) +
        8 * max (G - c) 0 ^ 2 / (μ - L * β) ^ 2 := by
  intro Δ
  have hμ_tilde : 0 < μ - L * β := sub_pos.mpr hβL
  have hT_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hΔ_pos : 0 < Δ := (Real.exp_pos _).trans_le hΔ_lo
  have hlog_pos : 0 < Real.log (Δ⁻¹) := Real.log_pos ((one_lt_inv₀ hΔ_pos).mpr hΔ_hi)
  have hlog_le_T : Real.log (Δ⁻¹) ≤ ((t + 1 : ℕ) : ℝ) := by
    have hinv_le : Δ⁻¹ ≤ Real.exp ((t + 1 : ℕ) : ℝ) := by
      rw [← inv_inv (Real.exp ((t + 1 : ℕ) : ℝ)), ← Real.exp_neg]
      exact (inv_le_inv₀ hΔ_pos (Real.exp_pos _)).mpr hΔ_lo
    exact (Real.log_le_log (inv_pos.mpr hΔ_pos) hinv_le).trans_eq
      (Real.log_exp ((t + 1 : ℕ) : ℝ))
  let γ_opt : ℝ := pcsgdFiniteOptStep (t + 1) (μ - L * β) Δ
  have hγ_pos : 0 < γ_opt := div_pos hlog_pos (mul_pos hμ_tilde hT_pos)
  have hμγ_le1 : (μ - L * β) * γ_opt ≤ 1 := by
    have heq : (μ - L * β) * γ_opt = Real.log (Δ⁻¹) / ((t + 1 : ℕ) : ℝ) := by
      dsimp only [γ_opt, pcsgdFiniteOptStep]
      field_simp [hμ_tilde.ne', hT_pos.ne']
    rw [heq, div_le_one hT_pos]
    exact hlog_le_T
  have hmain : ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (∏ _i ∈ Finset.Icc 1 (t + 1), (1 - (μ - L * β) * γ_opt)) * (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) +
        (2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ_opt +
        8 * max (G - c) 0 ^ 2 / (μ - L * β) ^ 2 :=
    pcsgd_stronglyConvex_sq_dist_le (t := t) hX_closed hμ hLip hW1 hd hg_meas hps hβL hG hrun
      (fun _ _ ↦ hγ_pos)
      (fun _ _ ↦ (le_div_iff₀' hμ_tilde).mpr (hμγ_le1.trans (by norm_num)))
      (fun _ _ ↦ by rw [div_self hγ_pos.ne']; linarith [mul_pos hμ_tilde hγ_pos])
  have hprod_le : (∏ _i ∈ Finset.Icc 1 (t + 1), (1 - (μ - L * β) * γ_opt)) ≤ Δ := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have h1_le_exp : 1 - (μ - L * β) * γ_opt ≤ Real.exp (-((μ - L * β) * γ_opt)) := by
      linarith [Real.add_one_le_exp (-((μ - L * β) * γ_opt))]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hμγ_le1) h1_le_exp (t + 1)).trans_eq ?_
    rw [← Real.exp_nat_mul]
    have hexp_eq : ((t + 1 : ℕ) : ℝ) * -((μ - L * β) * γ_opt) = Real.log Δ := by
      dsimp only [γ_opt, pcsgdFiniteOptStep]
      rw [Real.log_inv]
      field_simp [hμ_tilde.ne', hT_pos.ne']
    exact (congrArg Real.exp hexp_eq).trans (Real.exp_log hΔ_pos)
  have hcomb : Δ * (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) +
      (2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ_opt =
      (2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) /
          (((t + 1 : ℕ) : ℝ) * (μ - L * β) ^ 2)) * (1 + Real.log (Δ⁻¹)) := by
    have hΔ_eq : Δ * (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) =
        2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) /
          (((t + 1 : ℕ) : ℝ) * (μ - L * β) ^ 2) := by
      dsimp only [Δ, pcsgdFiniteDelta]
      field_simp [hT_pos.ne', hμ_tilde.ne', hr₀.ne']
    rw [hΔ_eq]
    dsimp only [γ_opt, pcsgdFiniteOptStep]
    field_simp [hT_pos.ne', hμ_tilde.ne']
  linarith [mul_le_mul_of_nonneg_right hprod_le hr₀.le]

/-- **Privacy-noise specialization of Corollary 2 (`cor:finite`, lines 475–479)**: substituting
`σ_DP = K * c * Real.sqrt ((t + 1) * Real.log (1 / δ)) / (m * ε)` and
`φ = d * Real.log (1 / δ) / (m ^ 2 * ε ^ 2)` into `pcsgd_stronglyConvex_finite_horizon_opt_le`. -/
theorem pcsgd_stronglyConvex_finite_horizon_privacy_le {m : ℕ} (hm : 1 ≤ m) {K ε δ : ℝ}
    (hX_closed : IsClosed X) (hμ : IsExpectedStronglyConvex X D ℓ g μ)
    (hLip : HasLipschitzLossGrad X ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn X D β)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (hg_meas : Measurable (Function.uncurry g))
    (hps : IsPerformativeStableOn X D ℓ θ_PS) (hβL : L * β < μ) (hG : HasBoundedLossGrad X g G)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hr₀ : 0 < ∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P)
    (hΔ_lo : Real.exp (-((t + 1 : ℕ) : ℝ)) ≤
      pcsgdFiniteDelta d (t + 1) (μ - L * β) c G
        (K * c * Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log (1 / δ)) / ((m : ℝ) * ε))
        (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P))
    (hΔ_hi : pcsgdFiniteDelta d (t + 1) (μ - L * β) c G
      (K * c * Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log (1 / δ)) / ((m : ℝ) * ε))
      (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) < 1)
    (hrun : IsPCSGDRun ℱ P X D g c
      (K * c * Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log (1 / δ)) / ((m : ℝ) * ε))
      (fun _ ↦ pcsgdFiniteOptStep (t + 1) (μ - L * β)
        (pcsgdFiniteDelta d (t + 1) (μ - L * β) c G
          (K * c * Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log (1 / δ)) / ((m : ℝ) * ε))
          (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P))) θ z ζ) :
    let σ_DP_priv := K * c * Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log (1 / δ)) / ((m : ℝ) * ε)
    let φ := (d : ℝ) * Real.log (1 / δ) / ((m : ℝ) ^ 2 * ε ^ 2)
    let Δ := pcsgdFiniteDelta d (t + 1) (μ - L * β) c G σ_DP_priv (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P)
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (4 * (c ^ 2 + G ^ 2) / (((t + 1 : ℕ) : ℝ) * (μ - L * β) ^ 2) +
          2 * K ^ 2 * c ^ 2 * φ / (μ - L * β) ^ 2) * (1 + Real.log (Δ⁻¹)) +
        8 * max (G - c) 0 ^ 2 / (μ - L * β) ^ 2 := by
  intro σ_DP_priv φ Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hT_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hμ_tilde : 0 < μ - L * β := sub_pos.mpr hβL
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
  have hbase : ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP_priv ^ 2) /
          (((t + 1 : ℕ) : ℝ) * (μ - L * β) ^ 2)) * (1 + Real.log (Δ⁻¹)) +
        8 * max (G - c) 0 ^ 2 / (μ - L * β) ^ 2 :=
    pcsgd_stronglyConvex_finite_horizon_opt_le hX_closed hμ hLip hW1 hd hg_meas hps hβL hG hr₀
      hΔ_lo hΔ_hi hrun
  have hd_σ : (d : ℝ) * σ_DP_priv ^ 2 = ((t + 1 : ℕ) : ℝ) * K ^ 2 * c ^ 2 * φ := by
    dsimp only [σ_DP_priv, φ]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hT_pos.le hlog_pos.le)]
    field_simp [hm_pos.ne', hε.ne']
  have hcoeff : 2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP_priv ^ 2) /
      (((t + 1 : ℕ) : ℝ) * (μ - L * β) ^ 2) =
      4 * (c ^ 2 + G ^ 2) / (((t + 1 : ℕ) : ℝ) * (μ - L * β) ^ 2) +
        2 * K ^ 2 * c ^ 2 * φ / (μ - L * β) ^ 2 := by
    rw [hd_σ]
    field_simp [hT_pos.ne', hμ_tilde.ne']
    ring
  rwa [hcoeff] at hbase

end FiniteHorizonBounds

end Corollary2

/-! ### Corollary 3 (`cor:asym`, lines 486–496): asymptotic privacy-utility trade-off -/

section Corollary3

/-- Optimal asymptotic clipping threshold `c^⋆ = 2 * G / (φ + 2)` in Corollary 3 (`eq: 494`). -/
noncomputable def pcsgdAsymOptClip (G φ : ℝ) : ℝ :=
  2 * G / (φ + 2)

/-- Definitional unfolding of `pcsgdAsymOptClip`. -/
theorem pcsgdAsymOptClip_def (G φ : ℝ) :
    pcsgdAsymOptClip G φ = 2 * G / (φ + 2) :=
  rfl

/-- Exact algebraic equivalence between `pcsgdAsymOptClip G (d * log(1/δ) / (m ^ 2 * ε ^ 2))` and
the rational formula `2 * G * m ^ 2 * ε ^ 2 / (d * Real.log (1 / δ) + 2 * m ^ 2 * ε ^ 2)` in
Corollary 3 (`main_arxiv.tex` line 494). -/
theorem pcsgdAsymOptClip_eq_frac {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (d : ℕ) (G δ : ℝ) :
    pcsgdAsymOptClip G ((d : ℝ) * Real.log (1 / δ) / ((m : ℝ) ^ 2 * ε ^ 2)) =
      2 * G * (m : ℝ) ^ 2 * ε ^ 2 /
        ((d : ℝ) * Real.log (1 / δ) + 2 * (m : ℝ) ^ 2 * ε ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [pcsgdAsymOptClip_def]
  field_simp [hm_pos.ne', hε.ne']

/-- Quadratic optimality of `pcsgdAsymOptClip`: for `0 ≤ φ`, `c^⋆ = pcsgdAsymOptClip G φ` uniquely
minimizes the asymptotic noise-plus-bias trade-off `c ^ 2 * φ + 2 * (G - c) ^ 2`. -/
theorem pcsgdAsymOptClip_le_quad {G φ : ℝ} (hφ : 0 ≤ φ) (c : ℝ) :
    pcsgdAsymOptClip G φ ^ 2 * φ + 2 * (G - pcsgdAsymOptClip G φ) ^ 2 ≤
      c ^ 2 * φ + 2 * (G - c) ^ 2 := by
  have hden : 0 < φ + 2 := by linarith
  have hid : (c ^ 2 * φ + 2 * (G - c) ^ 2) -
      (pcsgdAsymOptClip G φ ^ 2 * φ + 2 * (G - pcsgdAsymOptClip G φ) ^ 2) =
      (φ + 2) * (c - pcsgdAsymOptClip G φ) ^ 2 := by
    rw [pcsgdAsymOptClip_def]
    field_simp [hden.ne']
    ring
  linarith [mul_nonneg hden.le (sq_nonneg (c - pcsgdAsymOptClip G φ))]

/-- **Corollary 3 (`cor:asym`, lines 486–496)**: for constant step size
`γ = (1 + c₂) / ((μ - L * β) * (t + 1))` with `0 < c₂`, `1 + c₂ ≤ t + 1`, privacy-noise scale
`σ_DP = K * c * Real.sqrt ((t + 1) * Real.log (1 / δ)) / (m * ε)` (`φ_K = K ^ 2 * d *
Real.log (1 / δ) / (m ^ 2 * ε ^ 2)`), and optimal clipping threshold `c = pcsgdAsymOptClip G φ_K`,
the `(t + 1)`-step iterate satisfies
`∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤ Real.exp (-(1 + c₂)) * (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) +
(8 * (1 + c₂) / (t + 1) + (8 * (1 + c₂) + 8)) * (G ^ 2 / (μ - L * β) ^ 2) * (1 + φ_K)`. -/
theorem pcsgd_stronglyConvex_asymptotic_privacy_le {d m : ℕ} (hm : 1 ≤ m) {Z Ω : Type*}
    [MeasurableSpace Z] [PseudoMetricSpace Z] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {μ L ℓ_star G β K ε δ c₂ : ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {z : ℕ → Ω → Z}
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {θ_PS : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hX_closed : IsClosed X) (hμ : IsExpectedStronglyConvex X D ℓ g μ)
    (hLip : HasLipschitzLossGrad X ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn X D β)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (hg_meas : Measurable (Function.uncurry g))
    (hps : IsPerformativeStableOn X D ℓ θ_PS) (hβL : L * β < μ) (hG : HasBoundedLossGrad X g G)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hc₂ : 0 < c₂)
    (hT : 1 + c₂ ≤ ((t + 1 : ℕ) : ℝ))
    (hrun : IsPCSGDRun ℱ P X D g
      (pcsgdAsymOptClip G (K ^ 2 * (d : ℝ) * Real.log (1 / δ) / ((m : ℝ) ^ 2 * ε ^ 2)))
      (K * pcsgdAsymOptClip G (K ^ 2 * (d : ℝ) * Real.log (1 / δ) / ((m : ℝ) ^ 2 * ε ^ 2)) *
        Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log (1 / δ)) / ((m : ℝ) * ε))
      (fun _ ↦ (1 + c₂) / ((μ - L * β) * ((t + 1 : ℕ) : ℝ))) θ z ζ) :
    let φ_K := K ^ 2 * (d : ℝ) * Real.log (1 / δ) / ((m : ℝ) ^ 2 * ε ^ 2)
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      Real.exp (-(1 + c₂)) * (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) +
        (8 * (1 + c₂) / ((t + 1 : ℕ) : ℝ) + (8 * (1 + c₂) + 8)) *
          (G ^ 2 / (μ - L * β) ^ 2) * (1 + φ_K) := by
  intro φ_K
  let c_opt : ℝ := pcsgdAsymOptClip G φ_K
  let σ_DP : ℝ := K * c_opt * Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log (1 / δ)) / ((m : ℝ) * ε)
  let γ_c : ℝ := (1 + c₂) / ((μ - L * β) * ((t + 1 : ℕ) : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hT_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hμ_tilde : 0 < μ - L * β := sub_pos.mpr hβL
  have hG_nn : 0 ≤ G := (hasBoundedLossGrad_iff.mp hG).1
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
  have hφ_nn : 0 ≤ φ_K := by dsimp only [φ_K]; positivity
  have hc_nn : 0 ≤ c_opt := by dsimp only [c_opt, pcsgdAsymOptClip]; positivity
  have hc_le_G : c_opt ≤ G := by
    rw [show c_opt = 2 * G / (φ_K + 2) from rfl, div_le_iff₀ (by linarith)]
    nlinarith
  have hγ_pos : 0 < γ_c := div_pos (by linarith) (mul_pos hμ_tilde hT_pos)
  have hμγ_le1 : (μ - L * β) * γ_c ≤ 1 := by
    have heq : (μ - L * β) * γ_c = (1 + c₂) / ((t + 1 : ℕ) : ℝ) := by
      dsimp only [γ_c]; field_simp [hμ_tilde.ne', hT_pos.ne']
    rw [heq, div_le_one hT_pos]
    exact hT
  have hmain : ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (∏ _i ∈ Finset.Icc 1 (t + 1), (1 - (μ - L * β) * γ_c)) * (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) +
        (2 * (2 * (c_opt ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ_c +
        8 * max (G - c_opt) 0 ^ 2 / (μ - L * β) ^ 2 :=
    pcsgd_stronglyConvex_sq_dist_le (t := t) hX_closed hμ hLip hW1 hd hg_meas hps hβL hG hrun
      (fun _ _ ↦ hγ_pos)
      (fun _ _ ↦ (le_div_iff₀' hμ_tilde).mpr (hμγ_le1.trans (by norm_num)))
      (fun _ _ ↦ by rw [div_self hγ_pos.ne']; linarith [mul_pos hμ_tilde hγ_pos])
  have hprod_le :
      (∏ _i ∈ Finset.Icc 1 (t + 1), (1 - (μ - L * β) * γ_c)) ≤ Real.exp (-(1 + c₂)) := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have h1_le_exp : 1 - (μ - L * β) * γ_c ≤ Real.exp (-((μ - L * β) * γ_c)) := by
      linarith [Real.add_one_le_exp (-((μ - L * β) * γ_c))]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hμγ_le1) h1_le_exp (t + 1)).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [γ_c]
    field_simp [hμ_tilde.ne', hT_pos.ne']
  have hd_σ : (d : ℝ) * σ_DP ^ 2 = ((t + 1 : ℕ) : ℝ) * c_opt ^ 2 * φ_K := by
    dsimp only [σ_DP, φ_K]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hT_pos.le hlog_pos.le)]
    field_simp [hm_pos.ne', hε.ne']
  have hmax_eq : max (G - c_opt) 0 = G - c_opt := max_eq_left (sub_nonneg.mpr hc_le_G)
  have hmid_eq : (2 * (2 * (c_opt ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ_c =
      (4 * (1 + c₂) * (c_opt ^ 2 + G ^ 2) / ((t + 1 : ℕ) : ℝ) +
        2 * (1 + c₂) * c_opt ^ 2 * φ_K) / (μ - L * β) ^ 2 := by
    rw [hd_σ]
    dsimp only [γ_c]
    field_simp [hμ_tilde.ne', hT_pos.ne']
    ring
  have hc_sq_le : c_opt ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hc_nn hc_le_G 2
  have hdiff_sq_le : (G - c_opt) ^ 2 ≤ G ^ 2 := by nlinarith
  have hterm_T : 4 * (1 + c₂) * (c_opt ^ 2 + G ^ 2) / ((t + 1 : ℕ) : ℝ) ≤
      (8 * (1 + c₂) / ((t + 1 : ℕ) : ℝ)) * G ^ 2 * (1 + φ_K) := by
    have h1 : 4 * (1 + c₂) * (c_opt ^ 2 + G ^ 2) ≤ 4 * (1 + c₂) * (G ^ 2 + G ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hc_sq_le _) (by positivity)
    have h2 : 8 * (1 + c₂) * G ^ 2 ≤ 8 * (1 + c₂) * G ^ 2 * (1 + φ_K) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have h12 : 4 * (1 + c₂) * (c_opt ^ 2 + G ^ 2) ≤ 8 * (1 + c₂) * G ^ 2 * (1 + φ_K) := by
      linarith
    exact (div_le_div_of_nonneg_right h12 hT_pos.le).trans_eq (by ring)
  have hterm_const : 2 * (1 + c₂) * c_opt ^ 2 * φ_K + 8 * (G - c_opt) ^ 2 ≤
      (8 * (1 + c₂) + 8) * G ^ 2 * (1 + φ_K) := by
    have h1 : 2 * (1 + c₂) * (c_opt ^ 2 * φ_K) ≤ 2 * (1 + c₂) * (G ^ 2 * φ_K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_sq_le hφ_nn) (by positivity)
    have h2 : 8 * (G - c_opt) ^ 2 ≤ 8 * G ^ 2 :=
      mul_le_mul_of_nonneg_left hdiff_sq_le (by norm_num)
    have h3 : 0 ≤ (1 + c₂) * G ^ 2 := by positivity
    have h4 : 0 ≤ (1 + c₂) * (G ^ 2 * φ_K) := by positivity
    have h5 : 0 ≤ G ^ 2 * φ_K := by positivity
    linarith [sq_nonneg G]
  have hnum_tot : 4 * (1 + c₂) * (c_opt ^ 2 + G ^ 2) / ((t + 1 : ℕ) : ℝ) +
      2 * (1 + c₂) * c_opt ^ 2 * φ_K + 8 * (G - c_opt) ^ 2 ≤
      (8 * (1 + c₂) / ((t + 1 : ℕ) : ℝ) + (8 * (1 + c₂) + 8)) * G ^ 2 * (1 + φ_K) := by
    linarith
  have htail_le :
      (2 * (2 * (c_opt ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ_c +
        8 * max (G - c_opt) 0 ^ 2 / (μ - L * β) ^ 2 ≤
      (8 * (1 + c₂) / ((t + 1 : ℕ) : ℝ) + (8 * (1 + c₂) + 8)) *
        (G ^ 2 / (μ - L * β) ^ 2) * (1 + φ_K) := by
    rw [hmid_eq, hmax_eq, ← add_div]
    exact (div_le_div_of_nonneg_right hnum_tot (sq_nonneg (μ - L * β))).trans_eq (by ring)
  have hu0_nn : 0 ≤ ∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right hprod_le hu0_nn]

end Corollary3

end Papers.arxiv_2404_10995
