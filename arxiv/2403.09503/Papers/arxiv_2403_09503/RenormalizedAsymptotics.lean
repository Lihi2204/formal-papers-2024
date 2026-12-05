module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julyan Arbel, Stéphane Girard, Hadrien
   Lorenzo, "Shrinkage for Extreme Partial Least-Squares", arXiv:2403.09503 (v1),
   https://arxiv.org/abs/2403.09503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Papers.arxiv_2403_09503.Defs
public import TauCeti.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Renormalized Spherical Asymptotics and SEPaLS MAP Consistency

Formalizes Appendix A Lemma 2, Subsection 3.2 Proposition 5, and Subsection 3.3 Proposition 7 from
`arXiv:2403.09503v1`:
1. `hasFDerivAt_norm_of_norm_eq_one`, `hasFDerivAt_norm_inv_of_norm_eq_one`,
   `hasFDerivAt_norm_inv_smul`, `tendstoInMeasure_of_tendstoInDistribution_const`,
   `tendstoInMeasure_smul_sub_of_hasFDerivAt`.
2. `lem_renormalised_sequence_norm_sq_expansion`, `lem_renormalised_sequence_in_prob`,
   `lem_renormalised_sequence_in_dist`, `lem_renormalised_sequence_collinear`,
   `lem_renormalised_sequence_scalar_smul`, `counterexample_lem_renormalised_sequence_in_prob`.
3. `prop_asymp_conj`, `prop_asymp_conj_of_mu_eq_beta`, `prop_asymp_conj_sample`.
4. `prop_asymp_sparse_vec`, `prop_asymp_sparse_of_ne_zero`, `prop_asymp_sparse_of_equal_nonzero`,
   `prop_asymp_sparse_of_eq_zero`, `prop_asymp_sparse_sample`,
   `counterexample_prop_asymp_sparse_zero_lambda`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace Papers.arxiv_2403_09503
/-! ### 1. Fréchet Derivative of Sphere Normalization and `TendstoInMeasure` Calculus -/
section SphereNormalizationFDeriv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- At any unit vector $b \in E$ with $\|b\|_2 = 1$, $x \mapsto \|x\|_2$ has Fréchet derivative
$\langle b, \cdot \rangle$ (`innerSL ℝ b`). -/
theorem hasFDerivAt_norm_of_norm_eq_one {b : E} (hb : ‖b‖ = 1) :
    HasFDerivAt (fun x : E ↦ ‖x‖) (innerSL ℝ b) b := by
  have h1 := ((hasFDerivAt_id b).norm_sq).sqrt (by simp [hb])
  refine (h1.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (Real.sqrt_sq (norm_nonneg x)).symm)).congr_fderiv ?_
  ext x; simp [hb]
/-- At any unit vector $b \in E$ with $\|b\|_2 = 1$, $x \mapsto \|x\|_2^{-1}$ has Fréchet
derivative $-\langle b, \cdot \rangle$ (`-innerSL ℝ b`). -/
theorem hasFDerivAt_norm_inv_of_norm_eq_one {b : E} (hb : ‖b‖ = 1) :
    HasFDerivAt (fun x : E ↦ ‖x‖⁻¹) (-innerSL ℝ b) b := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(‖b‖ ^ 2)⁻¹) ‖b‖ :=
    hasDerivAt_inv (by rw [hb]; exact one_ne_zero)
  refine (h1.comp_hasFDerivAt b (hasFDerivAt_norm_of_norm_eq_one hb)).congr_fderiv ?_
  ext x; simp [hb]
/-- At any unit vector $b \in E$ with $\|b\|_2 = 1$, the sphere normalization map
$x \mapsto \|x\|_2^{-1} x$ has Fréchet derivative $P_b^\perp = I - b \langle b, \cdot \rangle$
(`orthoProjCLM b`). -/
theorem hasFDerivAt_norm_inv_smul {b : E} (hb : ‖b‖ = 1) :
    HasFDerivAt (fun x : E ↦ ‖x‖⁻¹ • x) (orthoProjCLM b) b := by
  refine ((hasFDerivAt_norm_inv_of_norm_eq_one hb).smul (hasFDerivAt_id b)).congr_fderiv ?_
  ext x; simp [orthoProjCLM_apply, orthoProj_def, hb, sub_eq_add_neg]
private lemma norm_inv_smul_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 < c) (v : F) : ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]
private lemma norm_inv_smul_inv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 < c) (v : F) : ‖c⁻¹ • v‖⁻¹ • (c⁻¹ • v) = ‖v‖⁻¹ • v :=
  norm_inv_smul_smul (inv_pos.mpr hc) v
end SphereNormalizationFDeriv
section TendstoInMeasureCalculus
variable {Ω ι E F : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
private lemma tendsto_measure_zero_of_subset_union {s s₁ s₂ : ι → Set Ω}
    (hsub : ∀ i, s i ⊆ s₁ i ∪ s₂ i)
    (h₁ : Tendsto (fun i ↦ P (s₁ i)) l (𝓝 0)) (h₂ : Tendsto (fun i ↦ P (s₂ i)) l (𝓝 0)) :
    Tendsto (fun i ↦ P (s i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h₁.add h₂)
    (fun _ ↦ bot_le) (fun i ↦ (measure_mono (hsub i)).trans (measure_union_le _ _))
private lemma tendstoInMeasure_const [PseudoMetricSpace E] (g : Ω → E) :
    TendstoInMeasure P (fun _ : ι ↦ g) l g := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε; simpa [not_le.mpr hε] using tendsto_const_nhds
private lemma tendstoInMeasure_of_tendsto_const [PseudoMetricSpace E]
    {u : ι → E} {c : E} (hu : Tendsto u l (𝓝 c)) :
    TendstoInMeasure P (fun i _ ↦ u i) l (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  refine tendsto_nhds_of_eventually_eq ((Metric.tendsto_nhds.mp hu ε hε).mono fun i hi ↦ ?_)
  rw [show {x : Ω | ε ≤ dist (u i) c} = ∅ from
    eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hi h, measure_empty]
private lemma tendstoInMeasure_of_eventually_eq_off [PseudoMetricSpace E]
    {f f' : ι → Ω → E} {g : Ω → E} (hf' : TendstoInMeasure P f' l g)
    {bad : ι → Set Ω} (hbad : Tendsto (fun i ↦ P (bad i)) l (𝓝 0))
    (heq : ∀ᶠ i in l, ∀ ω, ω ∉ bad i → f i ω = f' i ω) :
    TendstoInMeasure P f l g := by
  rw [tendstoInMeasure_iff_dist] at hf' ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hf' ε hε).add hbad) (Eventually.of_forall fun _ ↦ bot_le) (heq.mono fun i hi ↦
      (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _))
  by_cases hmem : ω ∈ bad i
  · exact Or.inr hmem
  · exact Or.inl (by simpa [hi ω hmem] using hω)
private lemma tendstoInMeasure_add [SeminormedAddCommGroup E] {f₁ f₂ : ι → Ω → E} {g₁ g₂ : Ω → E}
    (h₁ : TendstoInMeasure P f₁ l g₁) (h₂ : TendstoInMeasure P f₂ l g₂) :
    TendstoInMeasure P (fun i ω ↦ f₁ i ω + f₂ i ω) l (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢; intro ε hε
  refine tendsto_measure_zero_of_subset_union (fun i ω hω ↦ ?_)
    (h₁ (ε / 2) (half_pos hε)) (h₂ (ε / 2) (half_pos hε))
  simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢; by_contra! hlt
  have hnorm : ‖(f₁ i ω + f₂ i ω) - (g₁ ω + g₂ ω)‖ ≤ ‖f₁ i ω - g₁ ω‖ + ‖f₂ i ω - g₂ ω‖ := by
    simpa [add_sub_add_comm] using norm_add_le (f₁ i ω - g₁ ω) (f₂ i ω - g₂ ω)
  linarith
private lemma tendstoInMeasure_clm_comp [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ι → Ω → E} {g : Ω → E}
    (h : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ L (f i ω)) l (fun ω ↦ L (g ω)) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢; intro ε hε; have hden : 0 < ‖L‖ + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ε / (‖L‖ + 1)) (div_pos hε hden)) (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢; rw [div_le_iff₀ hden]
  calc ε ≤ ‖L (f i ω) - L (g ω)‖ := hω
    _ = ‖L (f i ω - g ω)‖ := by rw [← map_sub]
    _ ≤ ‖L‖ * ‖f i ω - g ω‖ := L.le_opNorm _
    _ ≤ ‖f i ω - g ω‖ * (‖L‖ + 1) := by nlinarith [norm_nonneg (f i ω - g ω)]
private lemma tendstoInMeasure_const_smul [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : ι → Ω → E} {g : Ω → E} (h : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ c • f i ω) l (fun ω ↦ c • g ω) :=
  tendstoInMeasure_clm_comp (c • ContinuousLinearMap.id ℝ E) h
private lemma tendstoInMeasure_piLp_apply {p : ℕ} {f : ι → Ω → EuclideanSpace ℝ (Fin p)}
    {g : Ω → EuclideanSpace ℝ (Fin p)} (h : TendstoInMeasure P f l g) (j : Fin p) :
    TendstoInMeasure P (fun i ω ↦ f i ω j) l (fun ω ↦ g ω j) :=
  tendstoInMeasure_clm_comp (EuclideanSpace.proj j) h
private lemma tendstoInMeasure_euclidean_of_forall {p : ℕ} {f : ι → Ω → EuclideanSpace ℝ (Fin p)}
    {g : Ω → EuclideanSpace ℝ (Fin p)}
    (h : ∀ j : Fin p, TendstoInMeasure P (fun i ω ↦ f i ω j) l (fun ω ↦ g ω j)) :
    TendstoInMeasure P f l g := by
  have hsum : ∀ s : Finset (Fin p),
      TendstoInMeasure P (fun i ω ↦ ∑ j ∈ s, f i ω j • EuclideanSpace.single j (1 : ℝ)) l
        (fun ω ↦ ∑ j ∈ s, g ω j • EuclideanSpace.single j (1 : ℝ)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      simpa using
        tendstoInMeasure_const (P := P) (l := l) (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin p)))
    | cons j s hj ih =>
      simp only [Finset.sum_cons]
      exact tendstoInMeasure_add (tendstoInMeasure_clm_comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))) (h j)) ih
  have hbasis (v : EuclideanSpace ℝ (Fin p)) :
      (∑ j : Fin p, v j • EuclideanSpace.single j (1 : ℝ)) = v := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  simpa only [hbasis] using hsum Finset.univ
private lemma tendstoInMeasure_continuousAt_comp_const [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : ι → Ω → E} {c : E} {φ : E → F} (hφ : ContinuousAt φ c)
    (hf : TendstoInMeasure P f l (fun _ ↦ c)) :
    TendstoInMeasure P (fun i ω ↦ φ (f i ω)) l (fun _ ↦ φ c) := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ_pos)
    (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt; exact not_lt_of_ge hω (hδ hlt)
private lemma tendstoInMeasure_mul_zero_right {f₁ f₂ : ι → Ω → ℝ} {c : ℝ}
    (h₁ : TendstoInMeasure P f₁ l (fun _ ↦ c)) (h₂ : TendstoInMeasure P f₂ l (fun _ ↦ 0)) :
    TendstoInMeasure P (fun i ω ↦ f₁ i ω * f₂ i ω) l (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢; intro ε hε; have hden : 0 < |c| + 1 := by positivity
  refine tendsto_measure_zero_of_subset_union (fun i ω hω ↦ ?_)
    (h₁ 1 one_pos) (h₂ (ε / (|c| + 1)) (div_pos hε hden))
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul, mem_union] at hω ⊢
  by_contra! hlt
  have hf1 : |f₁ i ω| < |c| + 1 := by linarith [abs_sub_abs_le_abs_sub (f₁ i ω) c, hlt.1]
  have hmul := mul_lt_mul'' hf1 hlt.2 (abs_nonneg _) (abs_nonneg _)
  rw [mul_div_cancel₀ _ hden.ne'] at hmul; exact not_lt_of_ge hω hmul
private lemma tendstoInMeasure_smul_const [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → Ω → ℝ} {c : ℝ} (hf : TendstoInMeasure P f l (fun _ ↦ c)) (v : E) :
    TendstoInMeasure P (fun i ω ↦ f i ω • v) l (fun _ ↦ c • v) :=
  tendstoInMeasure_clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v) hf
private lemma tendstoInMeasure_inv_const {f : ι → Ω → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : TendstoInMeasure P f l (fun _ ↦ c)) :
    TendstoInMeasure P (fun i ω ↦ (f i ω)⁻¹) l (fun _ ↦ c⁻¹) :=
  tendstoInMeasure_continuousAt_comp_const (continuousAt_inv₀ hc) hf
/-- Convergence in distribution to a deterministic constant implies convergence in probability to
that constant. -/
theorem tendstoInMeasure_of_tendstoInDistribution_const [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] {X : ι → Ω → E} {c : E}
    (hX : TendstoInDistribution X l (fun _ ↦ c) (fun _ ↦ P) P') :
    TendstoInMeasure P X l (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε; let F : Set E := {x : E | ε ≤ dist x c}
  have hF_closed : IsClosed F := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hlim_zero : (P'.map (fun _ : Ω' ↦ c)) F = 0 := by
    rw [Measure.map_apply_of_aemeasurable aemeasurable_const hF_closed.measurableSet]
    simp [F, not_le.mpr hε]
  have hlimsup :
      (l.limsup fun i ↦ ((⟨P.map (X i), inferInstance⟩ : ProbabilityMeasure E) : Measure E) F) ≤
        ((⟨P'.map (fun _ : Ω' ↦ c), inferInstance⟩ : ProbabilityMeasure E) : Measure E) F :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto hF_closed
  simp only [hlim_zero, nonpos_iff_eq_zero] at hlimsup
  rw [ENNReal.tendsto_nhds_zero]; intro η hη
  filter_upwards [eventually_lt_of_limsup_lt (by rwa [hlimsup] : _ < η)] with i hi
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable i) hF_closed.measurableSet] at hi
  exact hi.le
private lemma exists_eventually_measureReal_norm_ge_lt_of_tendstoInMeasure
    [IsFiniteMeasure P] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {W : ι → Ω → E} {A : Ω → E} (hWA : TendstoInMeasure P W l A)
    (hA : AEMeasurable A P) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ i in l, P.real {ω | R ≤ ‖W i ω‖} < η := by
  let C : ℕ → Set Ω := fun M ↦ {ω : Ω | ((M : ℝ) + 1) ≤ ‖A ω‖}
  have hC_meas (M : ℕ) : NullMeasurableSet (C M) P := hA.norm.nullMeasurable measurableSet_Ici
  have hC_anti : Antitone C := fun a b hab ω hω ↦ by
    change ((a : ℝ) + 1) ≤ ‖A ω‖
    linarith [show ((b : ℝ) + 1) ≤ ‖A ω‖ from hω, show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖A ω‖; exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ P (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop hC_meas hC_anti ⟨0, measure_ne_top P _⟩
  have hη2_pos : 0 < η / 2 := half_pos hη
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη2_pos))).exists
  have hM_real : P.real (C M) < η / 2 := ENNReal.toReal_lt_of_lt_ofReal hM
  have hW_ev : ∀ᶠ i in l, P.real {ω | (1 : ℝ) ≤ ‖W i ω - A ω‖} < η / 2 :=
    ((tendstoInMeasure_iff_measureReal_norm.mp hWA) 1 one_pos).eventually
      (Metric.ball_mem_nhds 0 hη2_pos) |>.mono fun i hi ↦ by
        simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hi
  refine ⟨(M : ℝ) + 2, by linarith [Nat.cast_nonneg (α := ℝ) M], hW_ev.mono fun i hi ↦ ?_⟩
  have hsub : {ω : Ω | (M : ℝ) + 2 ≤ ‖W i ω‖} ⊆ {ω | (1 : ℝ) ≤ ‖W i ω - A ω‖} ∪ C M := by
    intro ω hω; simp only [Set.mem_ofPred_eq, mem_union, C] at hω ⊢
    by_contra! hlt; linarith [norm_le_norm_sub_add (W i ω) (A ω)]
  exact (measureReal_mono hsub).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add hi hM_real).trans_eq (add_halves η)))
/-- **In-probability Fréchet delta method**: if $r_i \to +\infty$,
$r_i (Y_i - b) \stackrel{\mathbb{P}}{\longrightarrow} A$, and $g : E \to F$ has Fréchet derivative
$g'$ at $b$, then $r_i (g(Y_i) - g(b)) \stackrel{\mathbb{P}}{\longrightarrow} g'(A)$. -/
theorem tendstoInMeasure_smul_sub_of_hasFDerivAt [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ι → ℝ} {Y : ι → Ω → E} {b : E} {A : Ω → E} {g : E → F} {g' : E →L[ℝ] F}
    (hr : Tendsto r l atTop) (hYA : TendstoInMeasure P (fun i ω ↦ r i • (Y i ω - b)) l A)
    (hg : HasFDerivAt g g' b) (hA : AEMeasurable A P := by fun_prop) :
    TendstoInMeasure P (fun i ω ↦ r i • (g (Y i ω) - g b)) l (fun ω ↦ g' (A ω)) := by
  have hlin : TendstoInMeasure P
      (fun i ω ↦ r i • (g (Y i ω) - g b) - g' (r i • (Y i ω - b))) l (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨R, hR1, hev⟩ := exists_eventually_measureReal_norm_ge_lt_of_tendstoInMeasure hYA hA hη
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1; have hc_pos : 0 < ε / (2 * R) := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.bound hc_pos)
    filter_upwards [hev, hr.eventually (eventually_gt_atTop (R / δ))] with i hi hri
    have hri_pos : 0 < r i := (div_pos hR_pos hδ_pos).trans hri
    have hsub : {ω : Ω | ε ≤ ‖r i • (g (Y i ω) - g b) - g' (r i • (Y i ω - b)) - 0‖} ⊆
        {ω : Ω | R ≤ ‖r i • (Y i ω - b)‖} := fun ω hω ↦ by
      simp only [sub_zero, Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
      have hnorm_Y : ‖Y i ω - b‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg hri_pos.le] at hlt
        exact lt_of_mul_lt_mul_left (hlt.trans ((div_lt_iff₀ hδ_pos).mp hri)) hri_pos.le
      have hfderiv := hδ (by rwa [dist_eq_norm] : dist (Y i ω) b < δ)
      have hmap : r i • (g (Y i ω) - g b) - g' (r i • (Y i ω - b)) =
          r i • (g (Y i ω) - g b - g' (Y i ω - b)) := by rw [map_smul, ← smul_sub]
      have hbound : ‖r i • (g (Y i ω) - g b) - g' (r i • (Y i ω - b))‖ < ε := by
        rw [hmap, norm_smul, Real.norm_of_nonneg hri_pos.le]
        calc r i * ‖g (Y i ω) - g b - g' (Y i ω - b)‖
            ≤ r i * (ε / (2 * R) * ‖Y i ω - b‖) := mul_le_mul_of_nonneg_left hfderiv hri_pos.le
          _ = ε / (2 * R) * ‖r i • (Y i ω - b)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hri_pos.le]; ring
          _ ≤ ε / (2 * R) * R := mul_le_mul_of_nonneg_left hlt.le hc_pos.le
          _ = ε / 2 := by field_simp [hR_pos.ne']
          _ < ε := half_lt_self hε
      exact not_le_of_gt hbound hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono hsub).trans_lt hi
  simpa using tendstoInMeasure_add hlin (tendstoInMeasure_clm_comp g' hYA)
end TendstoInMeasureCalculus
/-! ### 2. Appendix A Lemma 2 -/
section RenormalisedSequence
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
/-- Second-order norm-square expansion from lines 795–797 of the proof of Lemma 2:
for $W_n = \sigma_n^{-1}(c_n^{-1} B_n - b)$ and $\|b\|_2 = 1$,
$\|c_n^{-1} B_n\|_2^2 - (1 + 2\sigma_n \langle b, W_n \rangle) = \sigma_n^2 \|W_n\|_2^2 =
\mathcal{O}_{\mathbb{P}}(\sigma_n^2)$. -/
theorem lem_renormalised_sequence_norm_sq_expansion [IsFiniteMeasure P]
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) {b : EuclideanSpace ℝ (Fin p)} (hb : ‖b‖ = 1)
    {B : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {A : Ω → EuclideanSpace ℝ (Fin p)}
    (hB : TendstoInMeasure P (fun n ω ↦ (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)) atTop A)
    (hA : AEMeasurable A P := by fun_prop) :
    (∀ n ω, ‖(c n)⁻¹ • B n ω‖ ^ 2 - (1 + 2 * σ n * ⟪b, (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)⟫) =
        (σ n) ^ 2 * ‖(σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)‖ ^ 2) ∧
      IsBigOInProb P
        (fun n ω ↦ ‖(c n)⁻¹ • B n ω‖ ^ 2 - (1 + 2 * σ n * ⟪b, (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)⟫))
        (fun n _ ↦ (σ n) ^ 2) := by
  have hid (n : ℕ) (ω : Ω) :
      ‖(c n)⁻¹ • B n ω‖ ^ 2 - (1 + 2 * σ n * ⟪b, (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)⟫) =
        (σ n) ^ 2 * ‖(σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)‖ ^ 2 := by
    set W := (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)
    have hdecomp : (c n)⁻¹ • B n ω = b + σ n • W := by
      simp only [W, smul_smul, mul_inv_cancel₀ (hσ_pos n).ne', one_smul, add_sub_cancel]
    rw [hdecomp, norm_add_sq_real, hb, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (hσ_pos n).le]; ring
  refine ⟨hid, isBigOInProb_iff.mpr fun η hη ↦ ?_⟩
  obtain ⟨R, hR1, hev⟩ := exists_eventually_measureReal_norm_ge_lt_of_tendstoInMeasure hB hA hη
  refine ⟨R ^ 2, sq_pos_of_pos (zero_lt_one.trans_le hR1), hev.mono fun n hn ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hn
  simp only [Set.mem_ofPred_eq, hid n ω] at hω ⊢
  have hσ2_pos : 0 < (σ n) ^ 2 := sq_pos_of_pos (hσ_pos n)
  rw [abs_of_pos hσ2_pos, Real.norm_of_nonneg (by positivity), mul_comm (R ^ 2),
    mul_lt_mul_iff_right₀ hσ2_pos] at hω
  nlinarith [norm_nonneg ((σ n)⁻¹ • ((c n)⁻¹ • B n ω - b))]
/-- **Repaired Appendix A Lemma 2a (in-probability hypothesis,
lines 780–812)**: if $\sigma_n > 0$, $c_n > 0$, $\sigma_n \to 0$, $\|b\|_2 = 1$, and
$\sigma_n^{-1}(c_n^{-1} B_n - b) \stackrel{\mathbb{P}}{\longrightarrow} A$, then
$\sigma_n^{-1}(\|B_n\|_2^{-1} B_n - b) \stackrel{\mathbb{P}}{\longrightarrow} P_b^\perp(A)$. -/
theorem lem_renormalised_sequence_in_prob [IsFiniteMeasure P]
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hc_pos : ∀ n, 0 < c n)
    (hσ_zero : Tendsto σ atTop (𝓝 0)) {b : EuclideanSpace ℝ (Fin p)} (hb : ‖b‖ = 1)
    {B : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {A : Ω → EuclideanSpace ℝ (Fin p)}
    (hB : TendstoInMeasure P (fun n ω ↦ (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)) atTop A)
    (hA : AEMeasurable A P := by fun_prop) :
    TendstoInMeasure P (fun n ω ↦ (σ n)⁻¹ • (‖B n ω‖⁻¹ • B n ω - b)) atTop
      (fun ω ↦ orthoProj b (A ω)) := by
  have hr : Tendsto (fun n ↦ (σ n)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within σ
      hσ_zero (Eventually.of_forall hσ_pos))
  have hdelta := tendstoInMeasure_smul_sub_of_hasFDerivAt (Y := fun n ω ↦ (c n)⁻¹ • B n ω)
    hr hB (hasFDerivAt_norm_inv_smul hb) hA
  have hgb : ‖b‖⁻¹ • b = b := by simp [hb]
  simp only [orthoProjCLM_apply] at hdelta
  convert hdelta using 3 with n ω; rw [norm_inv_smul_inv_smul (hc_pos n), hgb]
/-- **Repaired Appendix A Lemma 2b (in-distribution hypothesis and conclusion)**: if $\sigma_n >
0$, $c_n > 0$, $\sigma_n \to 0$,
$\|b\|_2 = 1$, and $\sigma_n^{-1}(c_n^{-1} B_n - b) \stackrel{d}{\longrightarrow} A$, then
$\sigma_n^{-1}(\|B_n\|_2^{-1} B_n - b) \stackrel{d}{\longrightarrow} P_b^\perp(A)$. -/
theorem lem_renormalised_sequence_in_dist [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hc_pos : ∀ n, 0 < c n)
    (hσ_zero : Tendsto σ atTop (𝓝 0)) {b : EuclideanSpace ℝ (Fin p)} (hb : ‖b‖ = 1)
    {B : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {A : Ω' → EuclideanSpace ℝ (Fin p)}
    (hB : TendstoInDistribution (fun n ω ↦ (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b))
      atTop A (fun _ ↦ P) P') :
    TendstoInDistribution (fun n ω ↦ (σ n)⁻¹ • (‖B n ω‖⁻¹ • B n ω - b))
      atTop (fun ω' ↦ orthoProj b (A ω')) (fun _ ↦ P) P' := by
  have hr : Tendsto (fun n ↦ (σ n)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within σ
      hσ_zero (Eventually.of_forall hσ_pos))
  have hY_meas (n : ℕ) : AEMeasurable (fun ω ↦ (c n)⁻¹ • B n ω) P := by
    have haff : Continuous (fun w : EuclideanSpace ℝ (Fin p) ↦ σ n • w + b) :=
      (continuous_const_smul (σ n)).add continuous_const
    have heq : (fun ω ↦ (c n)⁻¹ • B n ω) =
        fun ω ↦ σ n • ((σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)) + b := by
      ext ω; simp [smul_smul, mul_inv_cancel₀ (hσ_pos n).ne']
    rw [heq]; exact haff.measurable.comp_aemeasurable (hB.forall_aemeasurable n)
  have hg_meas : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖⁻¹ • x) :=
    continuous_norm.measurable.inv.smul measurable_id
  have hdelta := hB.smul_sub_of_measurable_of_hasFDerivAt hr hY_meas hg_meas
    (hasFDerivAt_norm_inv_smul hb)
  have hgb : ‖b‖⁻¹ • b = b := by simp [hb]
  simp only [orthoProjCLM_apply] at hdelta
  convert hdelta using 3 with n ω; rw [norm_inv_smul_inv_smul (hc_pos n), hgb]
/-- **Repaired Appendix A Lemma 2c (collinear limit $P_b^\perp(A) = 0$ a.s.)**: if $\sigma_n >
0$, $c_n > 0$, $\sigma_n \to 0$,
$\|b\|_2 = 1$, $\sigma_n^{-1}(c_n^{-1} B_n - b) \stackrel{d}{\longrightarrow} A$, and
$P_b^\perp(A) = 0$ almost surely, then
$\sigma_n^{-1}(\|B_n\|_2^{-1} B_n - b) \stackrel{\mathbb{P}}{\longrightarrow} 0$. -/
theorem lem_renormalised_sequence_collinear [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hc_pos : ∀ n, 0 < c n)
    (hσ_zero : Tendsto σ atTop (𝓝 0)) {b : EuclideanSpace ℝ (Fin p)} (hb : ‖b‖ = 1)
    {B : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {A : Ω' → EuclideanSpace ℝ (Fin p)}
    (hB : TendstoInDistribution (fun n ω ↦ (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b))
      atTop A (fun _ ↦ P) P')
    (hA : ∀ᵐ ω' ∂P', orthoProj b (A ω') = 0) :
    TendstoInMeasure P (fun n ω ↦ (σ n)⁻¹ • (‖B n ω‖⁻¹ • B n ω - b)) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_of_tendstoInDistribution_const
    ((lem_renormalised_sequence_in_dist hσ_pos hc_pos hσ_zero hb hB).congr
      (fun _ ↦ EventuallyEq.rfl) hA)
/-- Specialization of `lem_renormalised_sequence_collinear` to a scalar-multiple limit
$A(\omega') = \xi(\omega') b$ (the exact case used in the proof of Proposition 2, line 827). -/
theorem lem_renormalised_sequence_scalar_smul [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hc_pos : ∀ n, 0 < c n)
    (hσ_zero : Tendsto σ atTop (𝓝 0)) {b : EuclideanSpace ℝ (Fin p)} (hb : ‖b‖ = 1)
    {B : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {ξ : Ω' → ℝ}
    (hB : TendstoInDistribution (fun n ω ↦ (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b))
      atTop (fun ω' ↦ ξ ω' • b) (fun _ ↦ P) P') :
    TendstoInMeasure P (fun n ω ↦ (σ n)⁻¹ • (‖B n ω‖⁻¹ • B n ω - b)) atTop (fun _ ↦ 0) :=
  lem_renormalised_sequence_collinear hσ_pos hc_pos hσ_zero hb hB
    (Eventually.of_forall fun ω' ↦ orthoProj_smul_self hb (ξ ω'))
/-- **Errata counterexample to the literal in-probability conclusion of Appendix A Lemma 2
under an in-distribution hypothesis**: on the uniform two-point probability space
$(\mathrm{Bool}, P)$ with $p = 2$, $b = (1, 0)^\top$, $c_n = 1$, $\sigma_n = (n + 1)^{-1} \to 0$,
$A(\omega) = (0, \pm 1)^\top$, and $B_n(\omega) = b - \sigma_n A(\omega)$,
$\sigma_n^{-1}(c_n^{-1} B_n - b) = -A$ converges in distribution to $A$, yet
$\sigma_n^{-1}(\|B_n\|_2^{-1} B_n - b)$ does not converge in probability to $P_b^\perp(A) = A$. -/
theorem counterexample_lem_renormalised_sequence_in_prob :
    let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let σ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let c : ℕ → ℝ := fun _ ↦ 1
    let A : Bool → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 ![0, if ω then (1 : ℝ) else -1]
    let B : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun n ω ↦ b - σ n • A ω
    ∃ _ : IsProbabilityMeasure P,
      (∀ n, 0 < σ n) ∧ (∀ n, 0 < c n) ∧ Tendsto σ atTop (𝓝 0) ∧ ‖b‖ = 1 ∧
      TendstoInDistribution (fun n ω ↦ (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)) atTop A (fun _ ↦ P) P ∧
      ¬ TendstoInMeasure P (fun n ω ↦ (σ n)⁻¹ • (‖B n ω‖⁻¹ • B n ω - b))
        atTop (fun ω ↦ orthoProj b (A ω)) := by
  intro P b σ c A B
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [one_add_one_eq_two]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  refine ⟨hP_prob, fun n ↦ by positivity, fun _ ↦ one_pos,
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
    by rw [EuclideanSpace.norm_eq]; simp [b, Fin.sum_univ_two], ?_, ?_⟩
  · have hW_eq (n : ℕ) : (fun ω : Bool ↦ (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)) = fun ω ↦ A (!ω) := by
      ext ω i; have hσ_ne : σ n ≠ 0 := inv_ne_zero (by positivity)
      fin_cases i <;> cases ω <;> simp [B, A, b, c, hσ_ne]
    refine ⟨fun _ ↦ Measurable.aemeasurable (by fun_prop),
      Measurable.aemeasurable (by fun_prop), ?_⟩
    have hmap_eq (n : ℕ) : P.map (fun ω ↦ (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)) = P.map A := by
      rw [hW_eq n]
      have hm1 : Measurable (fun ω : Bool ↦ A (!ω)) := by fun_prop
      have hm2 : Measurable A := by fun_prop
      ext s hs
      have hpre1 : ((fun ω : Bool ↦ A (!ω)) ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) false =
          (A ⁻¹' s).indicator 1 true := rfl
      have hpre2 : ((fun ω : Bool ↦ A (!ω)) ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) true =
          (A ⁻¹' s).indicator 1 false := rfl
      simp only [P, Measure.map_apply hm1 hs, Measure.map_apply hm2 hs, smul_apply,
        FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ (hm1 hs),
        Measure.dirac_apply' _ (hm2 hs), smul_eq_mul, hpre1, hpre2, add_comm]
    have hpm_eq : (fun n ↦ (⟨P.map (fun ω ↦ (σ n)⁻¹ • ((c n)⁻¹ • B n ω - b)), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))) = fun _ ↦ ⟨P.map A, inferInstance⟩ := by
      ext n : 1; exact Subtype.ext (hmap_eq n)
    rw [hpm_eq]; exact tendsto_const_nhds
  · intro hconv; have h1 := (tendstoInMeasure_iff_norm.mp hconv) 1 one_pos
    have h_ortho_true : orthoProj b (A true) = A true := by
      have hinner : ⟪b, A true⟫ = 0 := by simp [b, A, PiLp.inner_apply, Fin.sum_univ_two]
      rw [orthoProj_def, hinner, zero_smul, sub_zero]
    have htrue_mem (n : ℕ) :
        true ∈ {ω : Bool | (1 : ℝ) ≤ ‖(σ n)⁻¹ • (‖B n ω‖⁻¹ • B n ω - b) - orthoProj b (A ω)‖} := by
      simp only [Set.mem_ofPred_eq, h_ortho_true]
      have hcoord : ((σ n)⁻¹ • (‖B n true‖⁻¹ • B n true - b) - A true) 1 = -‖B n true‖⁻¹ - 1 := by
        have hσ_ne : σ n ≠ 0 := inv_ne_zero (by positivity)
        simp only [B, A, b, PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ↓reduceIte, smul_eq_mul, mul_one, zero_sub, mul_neg, sub_zero]
        rw [mul_comm _ (σ n), inv_mul_cancel_left₀ hσ_ne]
      have hneg : -‖B n true‖⁻¹ - 1 < 0 := by linarith [inv_nonneg.mpr (norm_nonneg (B n true))]
      have hle1 : (1 : ℝ) ≤ ‖((σ n)⁻¹ • (‖B n true‖⁻¹ • B n true - b) - A true) 1‖ := by
        rw [hcoord, Real.norm_eq_abs, abs_of_neg hneg]
        linarith [inv_nonneg.mpr (norm_nonneg (B n true))]
      exact hle1.trans (PiLp.norm_apply_le _ 1)
    have hmeas_ge (n : ℕ) : (2⁻¹ : ℝ≥0∞) ≤
        P {ω : Bool | (1 : ℝ) ≤ ‖(σ n)⁻¹ • (‖B n ω‖⁻¹ • B n ω - b) - orthoProj b (A ω)‖} := by
      calc (2⁻¹ : ℝ≥0∞) = P {true} := by simp [P]
        _ ≤ P {ω : Bool | (1 : ℝ) ≤ ‖(σ n)⁻¹ • (‖B n ω‖⁻¹ • B n ω - b) - orthoProj b (A ω)‖} :=
            measure_mono (singleton_subset_iff.mpr (htrue_mem n))
    exact absurd (ge_of_tendsto' h1 hmeas_ge) (by simp)
end RenormalisedSequence
/-! ### 3. Subsection 3.2 Proposition 5 -/
section ConjugateMAPAsymptotics
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
private lemma pos_of_norm_div_sub_one_lt_half {K c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (h : ‖K / (c * s) - 1‖ < (1 : ℝ) / 2) : 0 < K := by
  rw [Real.norm_eq_abs] at h; have hcs : 0 < c * s := mul_pos hc hs
  have h1 : (1 : ℝ) / 2 < K / (c * s) := by linarith [(abs_lt.mp h).1]
  linarith [(lt_div_iff₀ hcs).mp h1]
/-- **Proposition 5 (`\label{prop-asymp-conj}`, lines 305–323 & 848–871)**: asymptotic consistency
of the conjugate-prior SEPaLS MAP estimator $\hat\beta_{\mathrm{map}}^{\mathrm{c}}(y_n)$. -/
theorem prop_asymp_conj {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) (hs_top : Tendsto s atTop atTop)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : ‖β‖ = 1) {c : ℝ} (hc : 0 < c) (κ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin p)) {βml : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {K : ℕ → Ω → ℝ}
    (hβml : TendstoInMeasure P (fun n ω ↦ s n • (βml n ω - β)) atTop (fun _ ↦ 0))
    (hK : TendstoInMeasure P (fun n ω ↦ K n ω / (c * s n)) atTop (fun _ ↦ 1)) :
    TendstoInMeasure P (fun n ω ↦ s n • (conjMapVec (K n ω) (βml n ω) κ₀ μ₀ - β)) atTop
      (fun _ ↦ (κ₀ / c) • orthoProj β μ₀) := by
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦ βml n ω + (κ₀ / K n ω) • μ₀
  have hu_conv : TendstoInMeasure P (fun n ω ↦ s n • (u n ω - β)) atTop
      (fun _ ↦ (κ₀ / c) • μ₀) := by
    have hK_inv := tendstoInMeasure_inv_const one_ne_zero hK
    have hmu := tendstoInMeasure_const_smul (κ₀ / c) (tendstoInMeasure_smul_const hK_inv μ₀)
    convert tendstoInMeasure_add hβml hmu using 2 with n
    · ext ω; have hsc : s n * (κ₀ / K n ω) = (κ₀ / c) * (K n ω / (c * s n))⁻¹ := by
        rcases eq_or_ne (K n ω) 0 with h0 | hne
        · simp [h0]
        · have hc_ne : c ≠ 0 := hc.ne'; have hs_ne : s n ≠ 0 := (hs_pos n).ne'; field_simp
      simp only [u, add_sub_right_comm, smul_add, smul_smul, hsc]
    · simp
  have hlem := lem_renormalised_sequence_in_prob (c := fun _ ↦ 1)
    (fun n ↦ inv_pos.mpr (hs_pos n)) (fun _ ↦ one_pos)
    (tendsto_inv_atTop_zero.comp hs_top) hβ (B := u) (A := fun _ ↦ (κ₀ / c) • μ₀)
    (by simpa using hu_conv)
  simp only [inv_inv, orthoProj_smul] at hlem
  refine tendstoInMeasure_of_eventually_eq_off hlem
    ((tendstoInMeasure_iff_norm.mp hK) (1 / 2) (by positivity))
    (Eventually.of_forall fun n ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_le] at hω
  have hK_pos : 0 < K n ω := pos_of_norm_div_sub_one_lt_half hc (hs_pos n) hω
  have hparam : conjPostParam (K n ω) (βml n ω) κ₀ μ₀ = K n ω • u n ω := by
    simp [conjPostParam_def, u, smul_add, smul_smul, mul_div_cancel₀ _ hK_pos.ne']
  rw [conjMapVec_def, conjPostConc_def, hparam, norm_inv_smul_smul hK_pos]
/-- Corollary of Proposition 5 (lines 322–323): when $\mu_0 = \beta$, $P_\beta^\perp(\beta) = 0$
and $s_n (\hat\beta_{\mathrm{map}}^{\mathrm{c}}(y_n) - \beta) \to_{\mathbb{P}} 0$. -/
theorem prop_asymp_conj_of_mu_eq_beta {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n)
    (hs_top : Tendsto s atTop atTop) {β : EuclideanSpace ℝ (Fin p)} (hβ : ‖β‖ = 1)
    {c : ℝ} (hc : 0 < c) (κ₀ : ℝ) {βml : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {K : ℕ → Ω → ℝ}
    (hβml : TendstoInMeasure P (fun n ω ↦ s n • (βml n ω - β)) atTop (fun _ ↦ 0))
    (hK : TendstoInMeasure P (fun n ω ↦ K n ω / (c * s n)) atTop (fun _ ↦ 1)) :
    TendstoInMeasure P (fun n ω ↦ s n • (conjMapVec (K n ω) (βml n ω) κ₀ β - β)) atTop
      (fun _ ↦ 0) := by
  simpa [orthoProj_self hβ] using prop_asymp_conj hs_pos hs_top hβ hc κ₀ β hβml hK
/-- Sample-estimator formulation of **Proposition 5** in terms of
`conjMapEstimator`, `eplsEstimator`, and `eplsVec`. -/
theorem prop_asymp_conj_sample {k : ℕ → ℕ} {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n)
    (hs_top : Tendsto s atTop atTop) {β : EuclideanSpace ℝ (Fin p)} (hβ : ‖β‖ = 1)
    {c : ℝ} (hc : 0 < c) (κ₀ : ℝ) (μ₀ : EuclideanSpace ℝ (Fin p))
    {X : (n : ℕ) → Ω → Fin (k n) → EuclideanSpace ℝ (Fin p)}
    {Y : (n : ℕ) → Ω → Fin (k n) → ℝ} {y : ℕ → ℝ} {θ : ℕ → Ω → ℝ}
    (hβml : TendstoInMeasure P
      (fun n ω ↦ s n • (eplsEstimator (X n ω) (Y n ω) (y n) - β)) atTop (fun _ ↦ 0))
    (hθ : EquivInProb P θ (fun n ω ↦ c * s n / ‖eplsVec (X n ω) (Y n ω) (y n)‖)) :
    TendstoInMeasure P
      (fun n ω ↦ s n • (conjMapEstimator (θ n ω) (X n ω) (Y n ω) (y n) κ₀ μ₀ - β)) atTop
      (fun _ ↦ (κ₀ / c) • orthoProj β μ₀) := by
  refine prop_asymp_conj hs_pos hs_top hβ hc κ₀ μ₀ hβml ?_
  convert hθ.2 using 3 with n ω; rw [sepalsScale_def, div_div_eq_mul_div]
end ConjugateMAPAsymptotics
/-! ### 4. Subsection 3.3 Proposition 7 -/
section SparseMAPAsymptotics
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
private lemma tendstoInMeasure_sub_of_smul_tendsto_zero
    {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) (hs_top : Tendsto s atTop atTop)
    {β : EuclideanSpace ℝ (Fin p)} {βml : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hβml : TendstoInMeasure P (fun n ω ↦ s n • (βml n ω - β)) atTop (fun _ ↦ 0)) (j : Fin p) :
    TendstoInMeasure P (fun n ω ↦ βml n ω j) atTop (fun _ ↦ β j) := by
  have hsinv : TendstoInMeasure P (fun n (_ : Ω) ↦ (s n)⁻¹) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_const (tendsto_inv_atTop_zero.comp hs_top)
  have hprod := tendstoInMeasure_mul_zero_right hsinv (tendstoInMeasure_piLp_apply hβml j)
  convert tendstoInMeasure_add hprod
    (tendstoInMeasure_const (P := P) (l := atTop) (fun _ ↦ β j)) using 2 with n
  · ext ω; simp [inv_mul_cancel_left₀ (hs_pos n).ne']
  · simp
private lemma tendstoInMeasure_scale_mul_coord_zero
    {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) {c : ℝ} (hc : 0 < c) {βml_j K : ℕ → Ω → ℝ}
    (hβml_j : TendstoInMeasure P (fun n ω ↦ s n * βml_j n ω) atTop (fun _ ↦ 0))
    (hK : TendstoInMeasure P (fun n ω ↦ K n ω / (c * s n)) atTop (fun _ ↦ 1)) :
    TendstoInMeasure P (fun n ω ↦ K n ω * βml_j n ω) atTop (fun _ ↦ 0) := by
  convert tendstoInMeasure_const_smul c (tendstoInMeasure_mul_zero_right hK hβml_j) using 2 with n
  · ext ω; simp only [smul_eq_mul]
    have hc_ne : c ≠ 0 := hc.ne'; have hs_ne : s n ≠ 0 := (hs_pos n).ne'; field_simp
  · simp
private lemma tendstoInMeasure_sparseUnnormVec_coord
    {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) (hs_top : Tendsto s atTop atTop)
    {β : EuclideanSpace ℝ (Fin p)} {c : ℝ} (hc : 0 < c) {lam : ℝ} (hlam : 0 ≤ lam)
    {βml : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {K : ℕ → Ω → ℝ}
    (hβml : TendstoInMeasure P (fun n ω ↦ s n • (βml n ω - β)) atTop (fun _ ↦ 0))
    (hK : TendstoInMeasure P (fun n ω ↦ K n ω / (c * s n)) atTop (fun _ ↦ 1)) (j : Fin p) :
    TendstoInMeasure P
      (fun n ω ↦ s n * ((K n ω)⁻¹ * shrinkageOp lam (K n ω * βml n ω j) - β j)) atTop
      (fun _ ↦ -(lam / c) * realSign (β j)) := by
  have hβml_j : TendstoInMeasure P (fun n ω ↦ s n * (βml n ω j - β j)) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_piLp_apply hβml j
  rcases eq_or_ne (β j) 0 with hj0 | hj_ne
  · simp only [hj0, realSign_zero, mul_zero, sub_zero] at hβml_j ⊢
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · refine tendstoInMeasure_of_eventually_eq_off hβml_j
        ((tendstoInMeasure_iff_norm.mp hK) (1 / 2) (by positivity))
        (Eventually.of_forall fun n ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq, not_le] at hω
      have hK_pos : 0 < K n ω := pos_of_norm_div_sub_one_lt_half hc (hs_pos n) hω
      simp [shrinkageOp_zero_left, inv_mul_cancel_left₀ hK_pos.ne']
    · have hKβ := tendstoInMeasure_scale_mul_coord_zero hs_pos hc hβml_j hK
      refine tendstoInMeasure_of_eventually_eq_off (tendstoInMeasure_const _)
        ((tendstoInMeasure_iff_norm.mp hKβ) lam hlam_pos) (Eventually.of_forall fun n ω hω ↦ ?_)
      simp only [sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq, not_le] at hω
      simp [shrinkageOp_of_abs_le hω.le]
  · let T : ℕ → Ω → ℝ := fun n ω ↦
      s n * (βml n ω j - β j) - (lam / c) * (K n ω / (c * s n))⁻¹ * realSign (β j)
    have hT : TendstoInMeasure P T atTop (fun _ ↦ -(lam / c) * realSign (β j)) := by
      have h2 := tendstoInMeasure_const_smul (-(lam / c) * realSign (β j))
        (tendstoInMeasure_inv_const one_ne_zero hK)
      convert tendstoInMeasure_add hβml_j h2 using 2 with n
      · ext ω; simp [T, sub_eq_add_neg]; ring
      · simp
    have hβml_conv := tendstoInMeasure_sub_of_smul_tendsto_zero hs_pos hs_top hβml j
    let bad₁ : ℕ → Set Ω := fun n ↦ {ω | |β j| / 2 ≤ ‖βml n ω j - β j‖}
    let bad₂ : ℕ → Set Ω := fun n ↦ {ω | (1 : ℝ) / 2 ≤ ‖K n ω / (c * s n) - 1‖}
    have hbad : Tendsto (fun n ↦ P (bad₁ n ∪ bad₂ n)) atTop (𝓝 0) :=
      tendsto_measure_zero_of_subset_union (fun _ ↦ Subset.rfl)
        ((tendstoInMeasure_iff_norm.mp hβml_conv) (|β j| / 2) (half_pos (abs_pos.mpr hj_ne)))
        ((tendstoInMeasure_iff_norm.mp hK) (1 / 2) (by positivity))
    have hcoef_pos : 0 < c * |β j| / 4 := by positivity
    have hev_s : ∀ᶠ n in atTop, lam < c * |β j| / 4 * s n :=
      (Tendsto.const_mul_atTop hcoef_pos hs_top).eventually (eventually_gt_atTop lam)
    refine tendstoInMeasure_of_eventually_eq_off hT hbad (hev_s.mono fun n hn ω hω ↦ ?_)
    simp only [bad₁, bad₂, mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs, not_or, not_le] at hω
    obtain ⟨hω1, hω2⟩ := hω; have hcs_pos : 0 < c * s n := mul_pos hc (hs_pos n)
    have hK_gt : c * s n / 2 < K n ω := by
      have h1 : (1 : ℝ) / 2 < K n ω / (c * s n) := by linarith [(abs_lt.mp hω2).1]
      linarith [(lt_div_iff₀ hcs_pos).mp h1]
    have hK_pos : 0 < K n ω := (half_pos hcs_pos).trans hK_gt
    have habs_gt : |β j| / 2 < |βml n ω j| := by
      have htri := abs_sub_abs_le_abs_sub (β j) (βml n ω j); rw [abs_sub_comm] at htri; linarith
    have hsign_eq : realSign (βml n ω j) = realSign (β j) := by
      rcases lt_or_gt_of_ne hj_ne with hneg | hpos
      · rw [abs_of_neg hneg] at hω1
        rw [realSign_of_neg (by linarith [(abs_lt.mp hω1).2]), realSign_of_neg hneg]
      · rw [abs_of_pos hpos] at hω1
        rw [realSign_of_pos (by linarith [(abs_lt.mp hω1).1]), realSign_of_pos hpos]
    have hprod_gt : lam < |K n ω * βml n ω j| := by
      rw [abs_mul, abs_of_pos hK_pos]
      calc lam < c * |β j| / 4 * s n := hn
        _ = (c * s n / 2) * (|β j| / 2) := by ring
        _ < K n ω * |βml n ω j| :=
          mul_lt_mul'' hK_gt habs_gt (half_pos hcs_pos).le (half_pos (abs_pos.mpr hj_ne)).le
    rw [shrinkageOp_of_lt_abs hprod_gt, realSign_mul_of_pos hK_pos, hsign_eq,
      abs_mul, abs_of_pos hK_pos]
    have hmul : realSign (β j) * (K n ω * |βml n ω j| - lam) =
        K n ω * βml n ω j - lam * realSign (β j) := by
      calc realSign (β j) * (K n ω * |βml n ω j| - lam)
          = K n ω * (realSign (βml n ω j) * |βml n ω j|) - lam * realSign (β j) := by
            rw [hsign_eq]; ring
        _ = K n ω * βml n ω j - lam * realSign (β j) := by rw [realSign_mul_abs]
    rw [hmul]; simp only [T]; have hK_ne : K n ω ≠ 0 := hK_pos.ne'
    have hc_ne : c ≠ 0 := hc.ne'; have hs_ne : s n ≠ 0 := (hs_pos n).ne'; field_simp; ring
/-- Full-vector asymptotic limit of the sparse-prior SEPaLS MAP estimator. -/
theorem prop_asymp_sparse_vec [IsFiniteMeasure P]
    {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) (hs_top : Tendsto s atTop atTop)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : ‖β‖ = 1) {c : ℝ} (hc : 0 < c) {lam : ℝ} (hlam : 0 ≤ lam)
    {βml : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {K : ℕ → Ω → ℝ}
    (hβml : TendstoInMeasure P (fun n ω ↦ s n • (βml n ω - β)) atTop (fun _ ↦ 0))
    (hK : TendstoInMeasure P (fun n ω ↦ K n ω / (c * s n)) atTop (fun _ ↦ 1)) :
    TendstoInMeasure P (fun n ω ↦ s n • (sparseMapVec lam (K n ω) (βml n ω) - β)) atTop
      (fun _ ↦ WithLp.toLp 2 fun j : Fin p ↦ (lam / c) * (l1Norm β * β j - realSign (β j))) := by
  let A : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j : Fin p ↦ -(lam / c) * realSign (β j)
  let B : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ (K n ω)⁻¹ • sparseUnnormVec lam (K n ω) (βml n ω)
  have hB : TendstoInMeasure P (fun n ω ↦ s n • (B n ω - β)) atTop (fun _ ↦ A) :=
    tendstoInMeasure_euclidean_of_forall fun j ↦
      tendstoInMeasure_sparseUnnormVec_coord hs_pos hs_top hc hlam hβml hK j
  have hlem := lem_renormalised_sequence_in_prob (c := fun _ ↦ 1)
    (fun n ↦ inv_pos.mpr (hs_pos n)) (fun _ ↦ one_pos)
    (tendsto_inv_atTop_zero.comp hs_top) hβ (B := B) (A := fun _ ↦ A) (by simpa using hB)
  have hortho : orthoProj β A =
      WithLp.toLp 2 fun j : Fin p ↦ (lam / c) * (l1Norm β * β j - realSign (β j)) := by
    have hinner : ⟪β, A⟫ = -(lam / c) * l1Norm β := by
      simp only [A, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, l1Norm_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← realSign_mul_self (β k)]; ring
    ext j; simp only [orthoProj_def, hinner, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, A]; ring
  simp only [inv_inv, hortho] at hlem
  refine tendstoInMeasure_of_eventually_eq_off hlem
    ((tendstoInMeasure_iff_norm.mp hK) (1 / 2) (by positivity))
    (Eventually.of_forall fun n ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_le] at hω
  have hK_pos : 0 < K n ω := pos_of_norm_div_sub_one_lt_half hc (hs_pos n) hω
  simp only [B, sparseMapVec_def, norm_inv_smul_inv_smul hK_pos]
/-- **Proposition 7, Part 1 (`\label{prop-asymp-sparse}`, lines 393–403 & 942–983)**: for any
$\lambda \ge 0$ and any coordinate $j \in \{1, \dots, p\}$ (in particular when $\beta_j \ne 0$),
$s_n (\hat\beta_{\mathrm{map},j}^{\mathrm{s}}(y_n) - \beta_j) \to_{\mathbb{P}}
(\lambda / c)(\|\beta\|_1 \beta_j - \mathrm{sign}(\beta_j))$. -/
theorem prop_asymp_sparse_of_ne_zero [IsFiniteMeasure P]
    {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) (hs_top : Tendsto s atTop atTop)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : ‖β‖ = 1) {c : ℝ} (hc : 0 < c) {lam : ℝ} (hlam : 0 ≤ lam)
    {βml : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {K : ℕ → Ω → ℝ}
    (hβml : TendstoInMeasure P (fun n ω ↦ s n • (βml n ω - β)) atTop (fun _ ↦ 0))
    (hK : TendstoInMeasure P (fun n ω ↦ K n ω / (c * s n)) atTop (fun _ ↦ 1))
    (j : Fin p) :
    TendstoInMeasure P
      (fun n ω ↦ s n * (sparseMapVec lam (K n ω) (βml n ω) j - β j)) atTop
      (fun _ ↦ (lam / c) * (l1Norm β * β j - realSign (β j))) :=
  tendstoInMeasure_piLp_apply (prop_asymp_sparse_vec hs_pos hs_top hβ hc hlam hβml hK) j
/-- Corollary of Proposition 7 (line 408): if $\beta_j = \mathrm{sign}(\beta_j) / \|\beta\|_1$, the
first-order asymptotic bias vanishes. -/
theorem prop_asymp_sparse_of_equal_nonzero [IsFiniteMeasure P]
    {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) (hs_top : Tendsto s atTop atTop)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : ‖β‖ = 1) {c : ℝ} (hc : 0 < c) {lam : ℝ} (hlam : 0 ≤ lam)
    {βml : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {K : ℕ → Ω → ℝ}
    (hβml : TendstoInMeasure P (fun n ω ↦ s n • (βml n ω - β)) atTop (fun _ ↦ 0))
    (hK : TendstoInMeasure P (fun n ω ↦ K n ω / (c * s n)) atTop (fun _ ↦ 1))
    {j : Fin p} (hj : β j = realSign (β j) / l1Norm β) :
    TendstoInMeasure P
      (fun n ω ↦ s n * (sparseMapVec lam (K n ω) (βml n ω) j - β j)) atTop (fun _ ↦ 0) := by
  have hl1_ne : l1Norm β ≠ 0 := fun h0 ↦ by simp [l1Norm_eq_zero_iff.mp h0] at hβ
  have hprod : l1Norm β * β j = realSign (β j) := by nth_rw 1 [hj]; exact mul_div_cancel₀ _ hl1_ne
  have hbias : (lam / c) * (l1Norm β * β j - realSign (β j)) = 0 := by
    rw [hprod, sub_self, mul_zero]
  simpa [hbias] using
    tendstoInMeasure_piLp_apply (prop_asymp_sparse_vec hs_pos hs_top hβ hc hlam hβml hK) j
/-- **Proposition 7, Part 2 (`\label{prop-asymp-sparse}`, lines 404 & 951)**: for any null
coordinate $\beta_j = 0$ and $\lambda > 0$,
$\lim_{n \to \infty} P(\hat\beta_{\mathrm{map},j}^{\mathrm{s}}(y_n) = 0) = 1$. -/
theorem prop_asymp_sparse_of_eq_zero [IsProbabilityMeasure P]
    {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) {β : EuclideanSpace ℝ (Fin p)} {c : ℝ} (hc : 0 < c)
    {lam : ℝ} (hlam : 0 < lam) {βml : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {K : ℕ → Ω → ℝ}
    (hβml : TendstoInMeasure P (fun n ω ↦ s n • (βml n ω - β)) atTop (fun _ ↦ 0))
    (hK : TendstoInMeasure P (fun n ω ↦ K n ω / (c * s n)) atTop (fun _ ↦ 1))
    {j : Fin p} (hj : β j = 0) :
    Tendsto (fun n ↦ P.real {ω | sparseMapVec lam (K n ω) (βml n ω) j = 0}) atTop (𝓝 1) := by
  have hβml_j : TendstoInMeasure P (fun n ω ↦ s n * βml n ω j) atTop (fun _ ↦ 0) := by
    simpa [hj] using tendstoInMeasure_piLp_apply hβml j
  have hKβ := tendstoInMeasure_scale_mul_coord_zero hs_pos hc hβml_j hK
  have hbad : Tendsto (fun n ↦ P.real {ω | lam ≤ ‖K n ω * βml n ω j - 0‖}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_norm.mp hKβ) lam hlam
  rw [Metric.tendsto_nhds] at hbad ⊢; intro ε hε; filter_upwards [hbad ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
  let S : Set Ω := {ω | sparseMapVec lam (K n ω) (βml n ω) j = 0}
  have hcompl_sub : Sᶜ ⊆ {ω | lam ≤ ‖K n ω * βml n ω j - 0‖} := fun ω hω ↦ by
    simp only [S, mem_compl_iff, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    by_contra! hlt; exact hω (by simp [sparseMapVec_def, shrinkageOp_of_abs_le hlt.le])
  have hle1 : P.real S ≤ 1 := measureReal_le_one
  have hge : 1 - P.real {ω | lam ≤ ‖K n ω * βml n ω j - 0‖} ≤ P.real S := by
    have huniv : (1 : ℝ) = P.real (S ∪ Sᶜ) := by simp
    have hsubadd : P.real (S ∪ Sᶜ) ≤ P.real S + P.real Sᶜ := measureReal_union_le S Sᶜ
    have hmono : P.real Sᶜ ≤ P.real {ω | lam ≤ ‖K n ω * βml n ω j - 0‖} :=
      measureReal_mono hcompl_sub
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
/-- Sample-estimator formulation of **Proposition 7** in terms of
`sparseMapEstimator`, `eplsEstimator`, and `eplsVec`. -/
theorem prop_asymp_sparse_sample [IsProbabilityMeasure P]
    {k : ℕ → ℕ} {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) (hs_top : Tendsto s atTop atTop)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : ‖β‖ = 1) {c : ℝ} (hc : 0 < c) {lam : ℝ} (hlam : 0 < lam)
    {X : (n : ℕ) → Ω → Fin (k n) → EuclideanSpace ℝ (Fin p)}
    {Y : (n : ℕ) → Ω → Fin (k n) → ℝ} {y : ℕ → ℝ} {θ : ℕ → Ω → ℝ}
    (hβml : TendstoInMeasure P
      (fun n ω ↦ s n • (eplsEstimator (X n ω) (Y n ω) (y n) - β)) atTop (fun _ ↦ 0))
    (hθ : EquivInProb P θ (fun n ω ↦ c * s n / ‖eplsVec (X n ω) (Y n ω) (y n)‖)) :
    (∀ j : Fin p, β j ≠ 0 →
      TendstoInMeasure P
        (fun n ω ↦ s n * (sparseMapEstimator (θ n ω) (X n ω) (Y n ω) (y n) lam j - β j)) atTop
        (fun _ ↦ (lam / c) * (l1Norm β * β j - realSign (β j)))) ∧
    (∀ j : Fin p, β j = 0 →
      Tendsto (fun n ↦ P.real {ω | sparseMapEstimator (θ n ω) (X n ω) (Y n ω) (y n) lam j = 0})
        atTop (𝓝 1)) := by
  have hK : TendstoInMeasure P
      (fun n ω ↦ sepalsScale (θ n ω) (X n ω) (Y n ω) (y n) / (c * s n)) atTop (fun _ ↦ 1) := by
    convert hθ.2 using 3 with n ω; rw [sepalsScale_def, div_div_eq_mul_div]
  exact ⟨fun j _ ↦ prop_asymp_sparse_of_ne_zero hs_pos hs_top hβ hc hlam.le hβml hK j,
    fun j hj ↦ prop_asymp_sparse_of_eq_zero hs_pos hc hlam hβml hK hj⟩
/-- **Errata counterexample to the literal $\lambda = 0$ boundary case of Proposition 7**: at
$\lambda = 0$ (allowed by line 357), $S_0(x) = x$, so for $p = 2$, $\beta = (1, 0)^\top$,
$s_n = K_n = n + 1$, and $\hat\beta_{\mathrm{ml}}(y_n) = \|v_n\|_2^{-1} v_n$ with
$v_n = (1, (n + 1)^{-2})^\top$, $P(\hat\beta_{\mathrm{map},1}^{\mathrm{s}}(y_n) = 0) = 0$. -/
theorem counterexample_prop_asymp_sparse_zero_lambda [IsProbabilityMeasure P] :
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let s : ℕ → ℝ := fun n ↦ (n : ℝ) + 1; let K : ℕ → Ω → ℝ := fun n _ ↦ (n : ℝ) + 1
    let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![1, (((n : ℝ) + 1) ^ 2)⁻¹]
    let βml : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n _ ↦ ‖v n‖⁻¹ • v n
    (∀ n, 0 < s n) ∧ Tendsto s atTop atTop ∧ ‖β‖ = 1 ∧ β 1 = 0 ∧ (∀ n ω, ‖βml n ω‖ = 1) ∧
      TendstoInMeasure P (fun n ω ↦ s n • (βml n ω - β)) atTop (fun _ ↦ 0) ∧
      TendstoInMeasure P (fun n ω ↦ K n ω / (1 * s n)) atTop (fun _ ↦ 1) ∧
      (∀ n, P.real {ω | sparseMapVec 0 (K n ω) (βml n ω) 1 = 0} = 0) ∧
      ¬ Tendsto (fun n ↦ P.real {ω | sparseMapVec 0 (K n ω) (βml n ω) 1 = 0}) atTop (𝓝 1) := by
  intro β s K v βml; have hs_pos (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hs_top : Tendsto s atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hβ_norm : ‖β‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [β, Fin.sum_univ_two]
  have hv_norm_ge (n : ℕ) : 1 ≤ ‖v n‖ :=
    (by simp [v] : (1 : ℝ) = ‖v n 0‖).trans_le (PiLp.norm_apply_le (v n) 0)
  have hβml_norm (n : ℕ) (ω : Ω) : ‖βml n ω‖ = 1 := by
    have hv_pos : 0 < ‖v n‖ := zero_lt_one.trans_le (hv_norm_ge n)
    simp [βml, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hβml_conv : TendstoInMeasure P (fun n ω ↦ s n • (βml n ω - β)) atTop (fun _ ↦ 0) := by
    have hv_conv : TendstoInMeasure P (fun n (_ : Ω) ↦ s n • (v n - β)) atTop (fun _ ↦ 0) := by
      refine tendstoInMeasure_of_tendsto_const (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
      have hnorm_eq : (fun n ↦ ‖s n • (v n - β) - 0‖) = fun n ↦ (s n)⁻¹ := by
        ext n; have hs_ne : s n ≠ 0 := (hs_pos n).ne'
        rw [sub_zero, norm_smul, Real.norm_of_nonneg (hs_pos n).le, EuclideanSpace.norm_eq]
        simp only [v, β, s, PiLp.sub_apply, Matrix.cons_val_zero, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, sub_zero, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, zero_add,
          inv_pow]
        rw [Real.sqrt_inv, Real.sqrt_sq (sq_nonneg (s n)), sq, mul_inv_rev,
          mul_inv_cancel_left₀ hs_ne]
      rw [hnorm_eq]; exact tendsto_inv_atTop_zero.comp hs_top
    simpa [βml] using lem_renormalised_sequence_in_prob (c := fun _ ↦ 1)
      (fun n ↦ inv_pos.mpr (hs_pos n)) (fun _ ↦ one_pos)
      (tendsto_inv_atTop_zero.comp hs_top) hβ_norm (B := fun n _ ↦ v n) (A := fun _ ↦ 0)
      (by simpa using hv_conv)
  have hK_conv : TendstoInMeasure P (fun n ω ↦ K n ω / (1 * s n)) atTop (fun _ ↦ 1) := by
    have heq : (fun n (ω : Ω) ↦ K n ω / (1 * s n)) = fun _ _ ↦ (1 : ℝ) := by
      ext n ω; simp [K, s, (hs_pos n).ne']
    rw [heq]; exact tendstoInMeasure_const _
  have hsparse_pos (n : ℕ) (ω : Ω) : 0 < sparseMapVec 0 (K n ω) (βml n ω) 1 := by
    have hv_pos : 0 < ‖v n‖ := zero_lt_one.trans_le (hv_norm_ge n)
    have hunnorm : sparseUnnormVec 0 (K n ω) (βml n ω) = (s n * ‖v n‖⁻¹) • v n := by
      ext i; simp [sparseUnnormVec_def, shrinkageOp_zero_left, K, s, βml, mul_assoc]
    have hc_pos : 0 < s n * ‖v n‖⁻¹ := mul_pos (hs_pos n) (inv_pos.mpr hv_pos)
    rw [sparseMapVec_def, hunnorm, norm_inv_smul_smul hc_pos]
    simp only [PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    positivity
  have hmeas_zero (n : ℕ) : P.real {ω | sparseMapVec 0 (K n ω) (βml n ω) 1 = 0} = 0 := by
    simp [(hsparse_pos n _).ne']
  refine ⟨hs_pos, hs_top, hβ_norm, by simp [β], hβml_norm, hβml_conv, hK_conv, hmeas_zero, ?_⟩
  simp only [hmeas_zero]; exact fun h1 ↦ zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h1)
end SparseMAPAsymptotics
end Papers.arxiv_2403_09503
