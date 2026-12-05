module

public import Papers.arxiv_2401_10764.DichotomyToStability
public import Papers.arxiv_2401_10764.ExponentialEstimates
public import Papers.arxiv_2401_10764.UnboundedCounterexample
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing, Hyers--Ulam stability and hyperbolicity for nonautonomous linear delay
   differential equations", arXiv:2401.10764, https://arxiv.org/abs/2401.10764, DOI:
   https://doi.org/10.1142/s0219199724500123. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Main Equivalence Theorems and Positive Delay Witness (`arXiv:2401.10764`)

This module combines the forward implication (`DichotomyToStability`) and the converse via
Perron admissibility, Schäffer's lemma, and uniform exponential dichotomy estimates
(`PerronAndSplitting`, `ExponentialEstimates`) to prove Theorems 2 and 3 of Backes, Dragičević,
and Pituk (`arXiv:2401.10764`):

- `isShadowable_implies_hasExponentialDichotomy`: **Theorem 2**: under the
  uniform boundedness condition `\eqref{bc}`, shadowing implies exponential dichotomy.
- `hyersUlamStable_tfae_shadowable_exponentialDichotomy`: **Theorem 3**: under
  `\eqref{bc}`, Hyers–Ulam stability, shadowing, and exponential dichotomy are equivalent.
- `positive_delay_stability_dichotomy_witness`: joint satisfiability witness on $C([-1, 0],
  \mathbb{R})$ showing all assumptions and conclusions of Theorems 1–3 hold simultaneously for a
  genuine positive-delay equation ($r = 1$).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_10764

section MainTheorems

/-- **Theorem 2**: suppose that $\sup_{t \ge 0} \|L(t)\| < \infty$ (`\eqref{bc}`).
If the nonautonomous linear delay differential equation $x'(t) = L(t) x_t$ is shadowable on
$[0, \infty)$, then it admits an exponential dichotomy on $[0, \infty)$. -/
theorem isShadowable_implies_hasExponentialDichotomy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L)
    (hshad : IsShadowable r L) :
    HasExponentialDichotomy r L := by
  obtain ⟨U₀, hU₀_fd, -, hcompl⟩ := exists_unstableSubspace_compl_zero hr hL hshad
  obtain ⟨D, lam, hD, hlam, hfwd, hbwd⟩ :=
    exists_dichotomyProj_exp_estimates hr hL hUb hshad hcompl hU₀_fd
  rw [hasExponentialDichotomy_iff_projections]
  refine ⟨dichotomyProj r L U₀, D, lam, hD, hlam,
    fun t _ ↦ isIdempotentElem_dichotomyProj r L U₀ t,
    fun t ht s hs hst ↦ (dichotomyProj_comp_delayEvolOp hr hL hshad hcompl hU₀_fd hs hst).symm,
    fun t ht s hs hst ↦
      restrictsToKerEquiv_delayEvolOp_dichotomyProj hr hL hshad hcompl hU₀_fd hs hst,
    fun t ht s hs hst ↦ hfwd hs hst,
    fun t ht s hs hts ↦ hbwd ht hts⟩

/-- **Theorem 3**: if $\sup_{t \ge 0} \|L(t)\| < \infty$ (`\eqref{bc}`), then the
following properties are equivalent for $x'(t) = L(t) x_t$ on $[0, \infty)$:
1. Hyers–Ulam stability (`IsHyersUlamStable r L`);
2. Shadowing (`IsShadowable r L`);
3. Exponential dichotomy (`HasExponentialDichotomy r L`). -/
theorem hyersUlamStable_tfae_shadowable_exponentialDichotomy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L) :
    [ IsHyersUlamStable r L,
      IsShadowable r L,
      HasExponentialDichotomy r L ].TFAE := by
  tfae_have 1 → 2 := IsHyersUlamStable.isShadowable
  tfae_have 2 → 3 := isShadowable_implies_hasExponentialDichotomy hr hL hUb
  tfae_have 3 → 1 := hasExponentialDichotomy_implies_hyersUlamStable hr hL
  tfae_finish

/-- Equivalence between Hyers–Ulam stability and exponential dichotomy under `\eqref{bc}`. -/
theorem isHyersUlamStable_iff_hasExponentialDichotomy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L) :
    IsHyersUlamStable r L ↔ HasExponentialDichotomy r L :=
  (hyersUlamStable_tfae_shadowable_exponentialDichotomy hr hL hUb).out 1 3

/-- Equivalence between the shadowing property and exponential dichotomy under `\eqref{bc}`. -/
theorem isShadowable_iff_hasExponentialDichotomy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L) :
    IsShadowable r L ↔ HasExponentialDichotomy r L :=
  (hyersUlamStable_tfae_shadowable_exponentialDichotomy hr hL hUb).out 2 3

/-- Equivalence between Hyers–Ulam stability and the shadowing property under `\eqref{bc}`. -/
theorem isHyersUlamStable_iff_isShadowable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L) :
    IsHyersUlamStable r L ↔ IsShadowable r L :=
  (hyersUlamStable_tfae_shadowable_exponentialDichotomy hr hL hUb).out 1 2

end MainTheorems

section JointWitness

/-- **Positive delay witness**: on $C([-1, 0], \mathbb{R})$, the autonomous equation
$x'(t) = -x(t)$ (`r = 1`) has uniformly bounded continuous coefficient operator, admits an
exponential dichotomy (with $P \equiv \mathrm{Id}$, $D = e$, $\lambda = 1$), and is Hyers–Ulam
stable and shadowable. -/
theorem positive_delay_stability_dichotomy_witness :
    let r : ℝ := 1
    let L : ℝ → C(Set.Icc (-r) (0 : ℝ), ℝ) →L[ℝ] ℝ :=
      fun _ ↦ {
        toFun := fun φ ↦ -φ ⟨0, by norm_num, le_rfl⟩
        map_add' := fun φ ψ ↦ by simp [add_comm]
        map_smul' := fun c φ ↦ by simp
        cont := continuous_neg.comp (continuous_eval_const _) }
    ContinuousOn L (Set.Ici 0) ∧
      IsUniformlyBounded L ∧
      HasExponentialDichotomy r L ∧
      IsHyersUlamStable r L ∧
      IsShadowable r L := by
  intro r L
  have hr : 0 ≤ r := zero_le_one
  have hL_cont : ContinuousOn L (Set.Ici 0) := continuous_const.continuousOn
  have hUb : IsUniformlyBounded L := by
    rw [isUniformlyBounded_iff]
    refine ⟨1, fun _ _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_⟩
    rw [one_mul]
    change |-φ ⟨0, by norm_num, le_rfl⟩| ≤ ‖φ‖
    rw [abs_neg]
    exact ContinuousMap.norm_coe_le_norm φ ⟨0, by norm_num, le_rfl⟩
  have hdecay : ∀ ⦃t s : ℝ⦄, 0 ≤ s → s ≤ t →
      ‖ODE.delayEvolOp r L t s‖ ≤ Real.exp 1 * Real.exp (-1 * (t - s)) := by
    intro t s hs hst
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
    let c₀ : ℝ := φ ⟨0, by norm_num, le_rfl⟩
    let x : ℝ → ℝ := fun τ ↦
      Real.exp (-(max τ s - s)) * φ (Set.projIcc (-r) 0 (by norm_num) (τ - s))
    have hx_cont : Continuous x :=
      ((Real.continuous_exp.comp
        (continuous_id.max continuous_const |>.sub continuous_const).neg).mul
        (φ.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))))
    have hx_hom : ODE.IsHomDelaySolOn r L s x := by
      refine ⟨hx_cont.continuousOn, fun τ hτ ↦ ?_⟩
      have hslice : ODE.historySlice r x τ ⟨0, by norm_num, le_rfl⟩ = x τ := by
        rw [ODE.historySlice_apply hx_cont.continuousOn]; simp
      have hproj : Set.projIcc (-r) 0 (by norm_num) (τ - s) = ⟨0, by norm_num, le_rfl⟩ :=
        Set.projIcc_of_right_le (by norm_num) (sub_nonneg.mpr hτ)
      have hxτ : x τ = Real.exp (-(τ - s)) * c₀ := by
        simp [x, max_eq_left hτ, hproj, c₀]
      have hLτ : L τ (ODE.historySlice r x τ) + (0 : ℝ → ℝ) τ =
          -Real.exp (-(τ - s)) * c₀ := by
        change -ODE.historySlice r x τ ⟨0, by norm_num, le_rfl⟩ + 0 = _
        rw [hslice, add_zero, hxτ]
        ring
      rw [hLτ]
      have hd : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-(u - s)) * c₀)
          (-Real.exp (-(τ - s)) * c₀) (Set.Ici s) τ := by
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u - s)) * c₀)
            (Real.exp (-(τ - s)) * (-1) * c₀) τ := by
          simpa using (((hasDerivAt_id τ).sub_const s).neg.exp).mul_const c₀
        simpa [mul_comm, mul_assoc] using h1.hasDerivWithinAt
      have hev : x =ᶠ[𝓝[Set.Ici s] τ] fun u : ℝ ↦ Real.exp (-(u - s)) * c₀ := by
        refine eventually_nhdsWithin_of_forall fun u hu ↦ ?_
        have hu' : s ≤ u := hu
        have hproju : Set.projIcc (-r) 0 (by norm_num) (u - s) = ⟨0, by norm_num, le_rfl⟩ :=
          Set.projIcc_of_right_le (by norm_num) (sub_nonneg.mpr hu')
        simp [x, max_eq_left hu', hproju, c₀]
      exact hd.congr_of_eventuallyEq hev hxτ
    have hx_init : ODE.historySlice r x s = φ := by
      ext θ
      rw [ODE.historySlice_apply hx_cont.continuousOn]
      have hle : s + θ.1 ≤ s := by linarith [θ.2.2]
      have hproj : Set.projIcc (-r) 0 (by norm_num) (s + θ.1 - s) = θ := by
        rw [add_sub_cancel_left]
        exact Set.projIcc_of_mem (by norm_num) θ.2
      simp only [x, max_eq_right hle, sub_self, neg_zero, Real.exp_zero, one_mul]
      exact congrArg (fun a ↦ φ a) hproj
    conv_lhs => rw [← hx_init]
    rw [ODE.delayEvolOp_apply_of_isHomDelaySolOn hr hst
      (hL_cont.mono (Set.Ici_subset_Ici.mpr hs)) hx_hom]
    refine ODE.norm_historySlice_le (by positivity) hx_cont.continuousOn fun τ hτ ↦ ?_
    have hφ_proj : |φ (Set.projIcc (-r) 0 (by norm_num) (τ - s))| ≤ ‖φ‖ :=
      ContinuousMap.norm_coe_le_norm φ _
    have hexp_le : Real.exp (-(max τ s - s)) ≤ Real.exp 1 * Real.exp (-1 * (t - s)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmax : τ ≤ max τ s := le_max_left _ _
      linarith [hτ.1, hmax]
    calc ‖x τ‖
        = Real.exp (-(max τ s - s)) * |φ (Set.projIcc (-r) 0 (by norm_num) (τ - s))| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ (Real.exp 1 * Real.exp (-1 * (t - s))) * ‖φ‖ :=
          mul_le_mul hexp_le hφ_proj (abs_nonneg _) (by positivity)
  have hdich : HasExponentialDichotomy r L := by
    rw [hasExponentialDichotomy_iff_projections]
    refine ⟨fun _ ↦ ContinuousLinearMap.id ℝ _, Real.exp 1, 1, Real.exp_pos 1, zero_lt_one,
      fun _ _ ↦ ContinuousLinearMap.id_comp _,
      fun _ _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
      fun t _ s _ _ ↦ ⟨ContinuousLinearEquiv.refl ℝ _, fun v ↦ ?_⟩,
      fun t ht s hs hst ↦ ?_,
      fun t ht s hs hts ↦ ?_⟩
    · have hv0 : (v : C(Set.Icc (-r) (0 : ℝ), ℝ)) = 0 := by simpa using v.2
      change (v : C(Set.Icc (-r) (0 : ℝ), ℝ)) = ODE.delayEvolOp r L t s v
      rw [hv0, map_zero]
    · rw [ContinuousLinearMap.comp_id]; exact hdecay hs hst
    · rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]; positivity
  have hhus : IsHyersUlamStable r L :=
    hasExponentialDichotomy_implies_hyersUlamStable hr hL_cont hdich
  exact ⟨hL_cont, hUb, hdich, hhus, hhus.isShadowable⟩

end JointWitness

end Papers.arxiv_2401_10764

end
