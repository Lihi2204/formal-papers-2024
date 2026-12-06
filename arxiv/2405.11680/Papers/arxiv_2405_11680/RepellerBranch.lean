module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2405_11680.LowerBranch

/-!
# Repelling Invariant Graph, Chaotic Saddle, and Collisions (`arXiv:2405.11680v1`)

This module formalizes the repelling invariant graph $r_{\beta,\sigma}$, factor map
$\Psi_{\beta,\sigma}$, ergodic measure $\nu_{\beta,\sigma}$, and chaotic saddle
$\mathcal{C}_{\beta,\sigma}$ on $\mathrm{A}$, with joint, weak, and Hausdorff continuity, vertical
span and unique attainment, positivity of the fiber Lyapunov exponent on
$\mathrm{A} \setminus \{(\pm\beta^*, 0)\}$, and intersections with $\mathcal{A}^\pm_{\beta,\sigma}$
(Sections 3.1–3.3 and Appendices A.10–A.12 of Ashwin, Newman, and Römer, `arXiv:2405.11680v1`).

## Main declarations

* `repellerGraph`, `repellerMap`, `repellerMeasure`, `repellerSet`, `repellerSetCompacts`.
* `tendsto_fiberInvIter_repellerGraph`, `iInter_fiberInvIter_Icc_critPt_eq_singleton`,
  `repellerGraph_neg_beta`, `continuousOn_repellerGraph`, `continuousOn_repellerMeasure`,
  `continuous_repellerSetCompacts`.
* `repellerGraph_triplingMap`, `semiconj_repellerMap`, `ergodic_repellerMeasure`,
  `isInvariantSet_repellerSet`, `support_repellerMeasure_eq_repellerSet`.
* `repellerGraph_mem_Icc`, `repellerGraph_eq_unforcedRepeller_add_iff`,
  `repellerGraph_eq_unforcedRepeller_sub_iff`, `fiberLE_repellerMeasure_pos`,
  `repellerSet_inter_upperAttr_eq_empty`, `repellerSet_inter_upperAttr_eq_singleton_of_segLMinus`,
  `repellerSet_inter_lowerAttr_eq_singleton_of_segLPlus`, `upperMeasure_ne_lowerMeasure_of_regionA`.

## Source correspondence

* Section 3.1 (p. 10), Sections 3.2–3.3.1 (pp. 12–13), and Appendices A.10–A.12 (pp. 21–24).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Section 1: Construction of $r_{\beta,\sigma}$ (`sec:App_rconstr`) -/

private lemma beta_add_sigma_circleCos_mem_Icc {α β σ : ℝ} (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) : β + σ * circleCos θ ∈ Set.Icc (-critParam α) (critParam α) := by
  obtain ⟨hσ, hsub, hadd⟩ := mem_regionA_iff.mp hp
  exact ⟨by nlinarith [circleCos_ge_neg_one θ], by nlinarith [circleCos_le_one θ]⟩

lemma Icc_critPt_subset_fiberMap_rangeIoo {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) : Set.Icc (-critPt α) (critPt α) ⊆
      Set.Ioo (β + σ * circleCos θ - α * (Real.pi / 2))
        (β + σ * circleCos θ + α * (Real.pi / 2)) :=
  Icc_critPt_subset_rangeIoo hα (beta_add_sigma_circleCos_mem_Icc hp θ)

lemma critPt_le_fiberMap_of_regionA {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) : critPt α ≤ fiberMap α β σ θ (critPt α) :=
  critPt_le_fiberMap_of_regionSPlus hα (regionA_def α ▸ hp).1 θ le_rfl

lemma fiberMap_neg_critPt_le_of_regionSMinus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) (θ : Circle2Pi) : fiberMap α β σ θ (-critPt α) ≤ -critPt α := by
  obtain ⟨hσ, hadd⟩ := mem_regionSMinus_iff.mp hp
  exact (fiberMap_le_unforcedMap_add hσ θ _).trans ((monotone_unforcedMap_beta α _ hadd).trans_eq
    (by simpa [unforcedAttrMinus_critParam hα] using unforcedMap_unforcedAttrMinus hα le_rfl))

lemma fiberMap_neg_critPt_le_of_regionA {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) : fiberMap α β σ θ (-critPt α) ≤ -critPt α :=
  fiberMap_neg_critPt_le_of_regionSMinus hα (regionA_def α ▸ hp).2 θ

lemma Icc_critPt_subset_image_fiberMap {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) :
    Set.Icc (-critPt α) (critPt α) ⊆ fiberMap α β σ θ '' Set.Icc (-critPt α) (critPt α) := by
  rw [show fiberMap α β σ θ = unforcedMap α (β + σ * circleCos θ) from
    funext (fiberMap_def _ _ _ _)]
  exact Icc_critPt_subset_image_unforcedMap hα (beta_add_sigma_circleCos_mem_Icc hp θ)

/-- On $\mathrm{A}$, $f_{\beta,\sigma,\theta}^{-1}([-x^*, x^*]) \subseteq [-x^*, x^*]$. -/
lemma fiberInvθ_Icc_critPt_subset {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) :
    fiberInvθ α β σ θ '' Set.Icc (-critPt α) (critPt α) ⊆ Set.Icc (-critPt α) (critPt α) := by
  rw [show fiberInvθ α β σ θ = fiberInv α (β + σ * circleCos θ) from funext (fiberInvθ_def _ _ _ _)]
  exact fiberInv_Icc_critPt_subset hα (beta_add_sigma_circleCos_mem_Icc hp θ)

private lemma fiberInvθ_mem_Icc_critPt {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) {y : ℝ} (hy : y ∈ Set.Icc (-critPt α) (critPt α)) :
    fiberInvθ α β σ θ y ∈ Set.Icc (-critPt α) (critPt α) :=
  fiberInvθ_Icc_critPt_subset hα hp θ ⟨y, hy, rfl⟩
private lemma fiberInvIter_mem_Icc_critPt {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-critPt α) (critPt α)) :
    fiberInvIter α β σ θ n y ∈ Set.Icc (-critPt α) (critPt α) := by
  induction n generalizing θ with
  | zero => simpa using hy
  | succ k ih => rw [fiberInvIter_succ]; exact fiberInvθ_mem_Icc_critPt hα hp θ (ih (triplingMap θ))

lemma fiberIter_fiberInvIter {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) (θ : Circle2Pi)
    (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-critPt α) (critPt α)) :
    fiberIter α β σ θ n (fiberInvIter α β σ θ n y) = y := by
  induction n generalizing θ with
  | zero => simp
  | succ k ih =>
    rw [fiberInvIter_succ, fiberIter_succ', fiberMap_fiberInvθ (by linarith)
      (Icc_critPt_subset_fiberMap_rangeIoo hα hp θ
        (fiberInvIter_mem_Icc_critPt hα hp (triplingMap θ) k hy)), ih (triplingMap θ)]

private lemma strictMonoOn_fiberInvIter_Icc_critPt {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (θ : Circle2Pi) (n : ℕ) :
    StrictMonoOn (fiberInvIter α β σ θ n) (Set.Icc (-critPt α) (critPt α)) := by
  induction n generalizing θ with
  | zero => intro y₁ _ y₂ _ h; simpa [fiberInvIter_zero] using h
  | succ k ih =>
    intro y₁ hy₁ y₂ hy₂ hlt; rw [fiberInvIter_succ, fiberInvIter_succ, fiberInvθ_def, fiberInvθ_def]
    exact strictMonoOn_fiberInv (by linarith) _ (Icc_critPt_subset_fiberMap_rangeIoo hα hp θ
      (fiberInvIter_mem_Icc_critPt hα hp (triplingMap θ) k hy₁))
      (Icc_critPt_subset_fiberMap_rangeIoo hα hp θ
        (fiberInvIter_mem_Icc_critPt hα hp (triplingMap θ) k hy₂)) (ih (triplingMap θ) hy₁ hy₂ hlt)
private lemma monotoneOn_fiberInvIter_Icc_critPt {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (θ : Circle2Pi) (n : ℕ) :
    MonotoneOn (fiberInvIter α β σ θ n) (Set.Icc (-critPt α) (critPt α)) :=
  (strictMonoOn_fiberInvIter_Icc_critPt hα hp θ n).monotoneOn

theorem monotone_fiberInvIter_neg_critPt {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) : Monotone (fun n : ℕ ↦ fiberInvIter α β σ θ n (-critPt α)) := by
  have hc : -critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨le_rfl, by linarith [critPt_pos hα]⟩
  refine monotone_nat_of_le_succ fun n ↦ ?_; rw [fiberInvIter_succ_right]
  have hmem := fiberInvθ_mem_Icc_critPt hα hp (triplingMap^[n] θ) hc
  exact monotoneOn_fiberInvIter_Icc_critPt hα hp θ n hc hmem hmem.1
lemma fiberInvIter_neg_critPt_le_critPt {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) (n : ℕ) : fiberInvIter α β σ θ n (-critPt α) ≤ critPt α :=
  (fiberInvIter_mem_Icc_critPt hα hp θ n ⟨le_rfl, by linarith [critPt_pos hα]⟩).2

theorem antitone_fiberInvIter_critPt {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) : Antitone (fun n : ℕ ↦ fiberInvIter α β σ θ n (critPt α)) := by
  have hc : critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨by linarith [critPt_pos hα], le_rfl⟩
  refine antitone_nat_of_succ_le fun n ↦ ?_; rw [fiberInvIter_succ_right]
  have hmem := fiberInvθ_mem_Icc_critPt hα hp (triplingMap^[n] θ) hc
  exact monotoneOn_fiberInvIter_Icc_critPt hα hp θ n hmem hc hmem.2
lemma neg_critPt_le_fiberInvIter_critPt {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) (n : ℕ) : -critPt α ≤ fiberInvIter α β σ θ n (critPt α) :=
  (fiberInvIter_mem_Icc_critPt hα hp θ n ⟨by linarith [critPt_pos hα], le_rfl⟩).1
private lemma bddBelow_fiberInvIter_critPt {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) : BddBelow (Set.range fun n : ℕ ↦ fiberInvIter α β σ θ n (critPt α)) :=
  ⟨-critPt α, by rintro _ ⟨n, rfl⟩; exact neg_critPt_le_fiberInvIter_critPt hα hp θ n⟩

/-- Backward diameter bound $f_{\beta,\sigma,\theta,n}^{-1}(x^*) -
f_{\beta,\sigma,\theta,n}^{-1}(-x^*) \le \psi^n(2x^*)$ on $\mathrm{A}$ (Appendix A.10). -/
theorem fiberInvIter_critPt_sub_neg_critPt_le {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) (n : ℕ) :
    fiberInvIter α β σ θ n (critPt α) - fiberInvIter α β σ θ n (-critPt α) ≤
      (auxPsi α)^[n] (2 * critPt α) := by
  have hc_pos := critPt_pos hα
  have hc_neg : -critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨le_rfl, by linarith⟩
  have hc_top : critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨by linarith, le_rfl⟩
  have hlt_a := unforcedAttrMinus_lt_neg_critPt (β := -critParam α) hα
    (by linarith [critParam_pos hα])
  have h2c : 2 * critPt α ∈ Set.Icc 0 (critPt α - unforcedAttrMinus α (-critParam α)) :=
    ⟨by linarith, by linarith⟩
  induction n generalizing θ with
  | zero => simp; linarith
  | succ k ih =>
    rw [fiberInvIter_succ, fiberInvIter_succ, fiberInvθ_def, fiberInvθ_def,
      iterate_succ_apply' (f := auxPsi α)]
    have hu := fiberInvIter_mem_Icc_critPt hα hp (triplingMap θ) k hc_neg
    have hv := fiberInvIter_mem_Icc_critPt hα hp (triplingMap θ) k hc_top
    have huv := monotoneOn_fiberInvIter_Icc_critPt hα hp (triplingMap θ) k hc_neg hc_top
      (by linarith)
    have hstep := auxPsi_step_bound hα (β + σ * circleCos θ)
      (by rw [← fiberInvθ_def]; exact fiberInvθ_mem_Icc_critPt hα hp θ hu)
      (by rw [← fiberInvθ_def]; exact fiberInvθ_mem_Icc_critPt hα hp θ hv)
      (Icc_critPt_subset_fiberMap_rangeIoo hα hp θ hu)
      (Icc_critPt_subset_fiberMap_rangeIoo hα hp θ hv) huv
    have hpsi := (mapsTo_auxPsi_Icc hα).iterate k h2c
    exact hstep.trans (monotoneOn_auxPsi hα ⟨sub_nonneg.mpr huv, (ih _).trans hpsi.2⟩ hpsi (ih _))

/-- Repelling invariant graph $r_{\beta,\sigma}(\theta) =
\inf_{n \ge 0} f_{\beta,\sigma,\theta,n}^{-1}(x^*)$ on $\mathrm{A}$ (Appendix A.10). -/
noncomputable def repellerGraph (α β σ : ℝ) (θ : Circle2Pi) : ℝ :=
  ⨅ n : ℕ, fiberInvIter α β σ θ n (critPt α)
lemma repellerGraph_def (α β σ : ℝ) (θ : Circle2Pi) :
    repellerGraph α β σ θ = ⨅ n : ℕ, fiberInvIter α β σ θ n (critPt α) := by rfl
private lemma repellerGraph_le_fiberInvIter_critPt {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (θ : Circle2Pi) (n : ℕ) :
    repellerGraph α β σ θ ≤ fiberInvIter α β σ θ n (critPt α) := by
  rw [repellerGraph_def]; exact ciInf_le (bddBelow_fiberInvIter_critPt hα hp θ) n
private lemma fiberInvIter_neg_critPt_le_repellerGraph {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (θ : Circle2Pi) (n : ℕ) :
    fiberInvIter α β σ θ n (-critPt α) ≤ repellerGraph α β σ θ := by
  have hc_pos := critPt_pos hα; rw [repellerGraph_def]
  refine le_ciInf fun m ↦ (monotone_fiberInvIter_neg_critPt hα hp θ (le_max_left n m)).trans <|
    (monotoneOn_fiberInvIter_Icc_critPt hα hp θ (max n m) ⟨le_rfl, by linarith⟩
      ⟨by linarith, le_rfl⟩ (by linarith)).trans
      (antitone_fiberInvIter_critPt hα hp θ (le_max_right n m))
lemma repellerGraph_mem_Icc_critPt {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) : repellerGraph α β σ θ ∈ Set.Icc (-critPt α) (critPt α) :=
  ⟨by simpa using fiberInvIter_neg_critPt_le_repellerGraph hα hp θ 0,
    by simpa using repellerGraph_le_fiberInvIter_critPt hα hp θ 0⟩

/-- Backward convergence $f_{\beta,\sigma,\theta,n}^{-1}(y) \to r_{\beta,\sigma}(\theta)$ for all
$y \in [-x^*, x^*]$ (including $y = 0$ in Sections 3.2 and 3.3.1) on $\mathrm{A}$. -/
theorem tendsto_fiberInvIter_repellerGraph {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) {y : ℝ} (hy : y ∈ Set.Icc (-critPt α) (critPt α)) :
    Tendsto (fun n : ℕ ↦ fiberInvIter α β σ θ n y) atTop (𝓝 (repellerGraph α β σ θ)) := by
  have hc_pos := critPt_pos hα
  have htop : Tendsto (fun n ↦ fiberInvIter α β σ θ n (critPt α)) atTop
      (𝓝 (repellerGraph α β σ θ)) := by
    rw [repellerGraph_def]; exact tendsto_atTop_ciInf (antitone_fiberInvIter_critPt hα hp θ)
      (bddBelow_fiberInvIter_critPt hα hp θ)
  have hdiff : Tendsto (fun n ↦
      fiberInvIter α β σ θ n (critPt α) - fiberInvIter α β σ θ n (-critPt α)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sub_nonneg.mpr <| monotoneOn_fiberInvIter_Icc_critPt hα hp θ n
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
      (fiberInvIter_critPt_sub_neg_critPt_le hα hp θ) (tendsto_iterate_auxPsi_two_critPt_zero hα)
  have hbot : Tendsto (fun n ↦ fiberInvIter α β σ θ n (-critPt α)) atTop
      (𝓝 (repellerGraph α β σ θ)) := by
    simpa using (htop.sub hdiff).congr fun n ↦ sub_sub_cancel _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hbot htop
    (fun n ↦ monotoneOn_fiberInvIter_Icc_critPt hα hp θ n ⟨le_rfl, by linarith⟩ hy hy.1)
    (fun n ↦ monotoneOn_fiberInvIter_Icc_critPt hα hp θ n hy ⟨by linarith, le_rfl⟩ hy.2)
theorem tendsto_fiberInvIter_zero_repellerGraph {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) :
    Tendsto (fun n : ℕ ↦ fiberInvIter α β σ θ n 0) atTop (𝓝 (repellerGraph α β σ θ)) :=
  tendsto_fiberInvIter_repellerGraph hα hp θ ⟨by linarith [critPt_pos hα], (critPt_pos hα).le⟩

private lemma fiberInvIter_neg_beta_add_circlePi (α β σ : ℝ) (θ : Circle2Pi) (n : ℕ) (y : ℝ) :
    fiberInvIter α (-β) σ (θ + circlePi) n (-y) = -fiberInvIter α β σ θ n y := by
  induction n generalizing θ with
  | zero => simp [fiberInvIter_zero]
  | succ k ih =>
    rw [fiberInvIter_succ, triplingMap_add_circlePi, ih (triplingMap θ), fiberInvθ_def,
      circleCos_add_circlePi, show -β + σ * -circleCos θ = -(β + σ * circleCos θ) by ring,
      fiberInv_neg, neg_neg, ← fiberInvθ_def, ← fiberInvIter_succ]

/-- Odd-reflection symmetry $r_{-\beta,\sigma}(\theta + \pi) = -r_{\beta,\sigma}(\theta)$. -/
theorem repellerGraph_neg_beta {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) : repellerGraph α (-β) σ (θ + circlePi) = -repellerGraph α β σ θ := by
  have hc_pos := critPt_pos hα
  exact tendsto_nhds_unique (tendsto_fiberInvIter_repellerGraph hα
    (paramReflect_mem_regionA_iff.mpr hp) (θ + circlePi) ⟨by linarith, le_rfl⟩)
    (((tendsto_fiberInvIter_repellerGraph hα hp θ ⟨le_rfl, by linarith⟩).neg).congr fun n ↦ by
      simpa using (fiberInvIter_neg_beta_add_circlePi α β σ θ n (-critPt α)).symm)

/-! ### Section 2: Continuity, invariance, ergodicity, span, and LE (`sec:App_prop_r`) -/

private lemma measurable_fiberInvIter (α β σ : ℝ) (n : ℕ) (y : ℝ) :
    Measurable (fun θ : Circle2Pi ↦ fiberInvIter α β σ θ n y) := by
  have htan : Measurable Real.tan := by
    rw [funext Real.tan_eq_sin_div_cos]; exact Real.measurable_sin.div Real.measurable_cos
  induction n with
  | zero => simp [fiberInvIter_zero]
  | succ k ih =>
    simp_rw [fiberInvIter_succ, fiberInvθ_def, fiberInv_def]
    exact htan.comp (((ih.comp measurable_triplingMap).sub
      (measurable_const.add (measurable_const.mul continuous_circleCos.measurable))).div_const α)

@[fun_prop] lemma measurable_repellerGraph (α β σ : ℝ) : Measurable (repellerGraph α β σ) := by
  rw [funext (repellerGraph_def α β σ)]
  exact Measurable.iInf fun n ↦ measurable_fiberInvIter α β σ n (critPt α)

/-- Factor map $\Psi_{\beta,\sigma}(\theta) = (r_{\beta,\sigma}(\theta), \theta)$
(Appendix A.11). -/
noncomputable def repellerMap (α β σ : ℝ) (θ : Circle2Pi) : ℝ × Circle2Pi :=
  (repellerGraph α β σ θ, θ)
lemma repellerMap_def (α β σ : ℝ) (θ : Circle2Pi) :
    repellerMap α β σ θ = (repellerGraph α β σ θ, θ) := by rfl
@[simp, grind =] lemma repellerMap_fst (α β σ : ℝ) (θ : Circle2Pi) :
    (repellerMap α β σ θ).1 = repellerGraph α β σ θ := by rfl
@[simp, grind =] lemma repellerMap_snd (α β σ : ℝ) (θ : Circle2Pi) :
    (repellerMap α β σ θ).2 = θ := by rfl
@[fun_prop] lemma measurable_repellerMap (α β σ : ℝ) : Measurable (repellerMap α β σ) :=
  (measurable_repellerGraph α β σ).prodMk measurable_id

/-- Repeller probability measure $\nu_{\beta,\sigma} = (\Psi_{\beta,\sigma})_* \mathbb{P}$. -/
noncomputable def repellerMeasure (α β σ : ℝ) : ProbabilityMeasure (ℝ × Circle2Pi) :=
  circleProb.map (repellerMap α β σ)
lemma repellerMeasure_def (α β σ : ℝ) :
    repellerMeasure α β σ = circleProb.map (repellerMap α β σ) := by rfl
@[simp, grind =] lemma coe_repellerMeasure (α β σ : ℝ) :
    (repellerMeasure α β σ : Measure (ℝ × Circle2Pi)) =
      circleProbMeasure.map (repellerMap α β σ) := by
  rw [repellerMeasure_def, ProbabilityMeasure.toMeasure_map, coe_circleProb]
theorem repellerMeasure_map_snd (α β σ : ℝ) :
    (repellerMeasure α β σ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure := by
  rw [coe_repellerMeasure, Measure.map_map measurable_snd (measurable_repellerMap α β σ),
    show Prod.snd ∘ repellerMap α β σ = id from funext (repellerMap_snd α β σ), Measure.map_id]

/-- Chaotic saddle $\mathcal{C}_{\beta,\sigma} = \{(r_{\beta,\sigma}(\theta), \theta) :
\theta \in \mathbb{S}^1\}$ (Appendix A.11). -/
noncomputable def repellerSet (α β σ : ℝ) : Set (ℝ × Circle2Pi) := repellerMap α β σ '' Set.univ
lemma repellerSet_def (α β σ : ℝ) : repellerSet α β σ = repellerMap α β σ '' Set.univ := by rfl
@[simp, grind =] lemma mem_repellerSet_iff {α β σ : ℝ} {p : ℝ × Circle2Pi} :
    p ∈ repellerSet α β σ ↔ p.1 = repellerGraph α β σ p.2 := by
  rw [repellerSet_def]
  exact ⟨fun ⟨θ, _, hθ⟩ ↦ by rw [← hθ, repellerMap_fst, repellerMap_snd],
    fun h ↦ ⟨p.2, mem_univ _, by rw [repellerMap_def, ← h]⟩⟩

/-- Joint continuity of $((\beta, \sigma), \theta) \mapsto r_{\beta,\sigma}(\theta)$ on
$\mathrm{A} \times \mathbb{S}^1$ (Appendix A.11). -/
theorem continuousOn_repellerGraph {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : (ℝ × ℝ) × Circle2Pi ↦ repellerGraph α p.1.1 p.1.2 p.2)
      (regionA α ×ˢ Set.univ) := by
  have hc_pos := critPt_pos hα
  intro p₀ hp₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; simp_rw [eventually_nhdsWithin_iff]
  intro ε hε; let r₀ := repellerGraph α p₀.1.1 p₀.1.2 p₀.2
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_fiberInvIter_repellerGraph hα hp₀.1 p₀.2 ⟨le_rfl, by linarith⟩) ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_fiberInvIter_repellerGraph hα hp₀.1 p₀.2 ⟨by linarith, le_rfl⟩) ε hε
  let N := max N₁ N₂
  have hl := hN₁ N (le_max_left N₁ N₂); have hu := hN₂ N (le_max_right N₁ N₂)
  rw [Real.dist_eq, abs_lt] at hl hu
  have hlt_low : fiberIter α p₀.1.1 p₀.1.2 p₀.2 N (r₀ - ε) < -critPt α :=
    (strictMono_fiberIter (by linarith) _ _ _ N (by linarith [hl.1])).trans_eq
      (fiberIter_fiberInvIter hα hp₀.1 p₀.2 N ⟨le_rfl, by linarith⟩)
  have hgt_high : critPt α < fiberIter α p₀.1.1 p₀.1.2 p₀.2 N (r₀ + ε) :=
    (fiberIter_fiberInvIter hα hp₀.1 p₀.2 N ⟨by linarith, le_rfl⟩).symm.trans_lt
      (strictMono_fiberIter (by linarith) _ _ _ N (by linarith [hu.2]))
  have hcont_at (x₀ : ℝ) : Continuous (fun p : (ℝ × ℝ) × Circle2Pi ↦
      fiberIter α p.1.1 p.1.2 p.2 N x₀) := (continuous_fiberIter_joint α N).comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  filter_upwards [(hcont_at (r₀ - ε)).continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt_low),
    (hcont_at (r₀ + ε)).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt_high)] with p hlo hhi hpA
  have hr_ge : -critPt α ≤ fiberIter α p.1.1 p.1.2 p.2 N (repellerGraph α p.1.1 p.1.2 p.2) :=
    (fiberIter_fiberInvIter hα hpA.1 p.2 N ⟨le_rfl, by linarith⟩).symm.trans_le
      (monotone_fiberIter (by linarith) _ _ _ N
        (fiberInvIter_neg_critPt_le_repellerGraph hα hpA.1 p.2 N))
  have hr_le : fiberIter α p.1.1 p.1.2 p.2 N (repellerGraph α p.1.1 p.1.2 p.2) ≤ critPt α :=
    (monotone_fiberIter (by linarith) _ _ _ N
      (repellerGraph_le_fiberInvIter_critPt hα hpA.1 p.2 N)).trans_eq
      (fiberIter_fiberInvIter hα hpA.1 p.2 N ⟨by linarith, le_rfl⟩)
  have hmono := strictMono_fiberIter (by linarith : 0 < α) p.1.1 p.1.2 p.2 N
  have h1 : r₀ - ε < repellerGraph α p.1.1 p.1.2 p.2 := by
    by_contra hle; exact absurd (hmono.monotone (not_lt.mp hle)) (hlo.trans_le hr_ge).not_ge
  have h2 : repellerGraph α p.1.1 p.1.2 p.2 < r₀ + ε := by
    by_contra hge; exact absurd (hmono.monotone (not_lt.mp hge)) (hr_le.trans_lt hhi).not_ge
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

theorem continuousOn_repellerMap {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : (ℝ × ℝ) × Circle2Pi ↦ repellerMap α p.1.1 p.1.2 p.2)
      (regionA α ×ˢ Set.univ) := by
  rw [show (fun p : (ℝ × ℝ) × Circle2Pi ↦ repellerMap α p.1.1 p.1.2 p.2) =
    fun p ↦ (repellerGraph α p.1.1 p.1.2 p.2, p.2) from funext fun _ ↦ repellerMap_def _ _ _ _]
  exact (continuousOn_repellerGraph hα).prodMk continuous_snd.continuousOn
@[fun_prop] theorem continuous_repellerGraph {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    Continuous (repellerGraph α β σ) :=
  (continuousOn_repellerGraph hα).comp_continuous (continuous_const.prodMk continuous_id)
    fun θ ↦ ⟨hp, mem_univ θ⟩
@[fun_prop] theorem continuous_repellerMap {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    Continuous (repellerMap α β σ) :=
  (continuousOn_repellerMap hα).comp_continuous (continuous_const.prodMk continuous_id)
    fun θ ↦ ⟨hp, mem_univ θ⟩

/-- Invariant-graph equation $r_{\beta,\sigma}(g(\theta)) =
f_{\beta,\sigma,\theta}(r_{\beta,\sigma}(\theta))$ on $\mathrm{A}$ (Appendix A.11). -/
theorem repellerGraph_triplingMap {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) :
    repellerGraph α β σ (triplingMap θ) = fiberMap α β σ θ (repellerGraph α β σ θ) := by
  have hc : critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨by linarith [critPt_pos hα], le_rfl⟩
  refine tendsto_nhds_unique (tendsto_fiberInvIter_repellerGraph hα hp (triplingMap θ) hc)
    ((((continuous_fiberMap α β σ).comp
      (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
      ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_fiberInvIter_repellerGraph hα hp θ hc))).congr
      fun n ↦ by
        dsimp only [Function.comp_apply, id_eq]; rw [fiberInvIter_succ]
        exact fiberMap_fiberInvθ (by linarith) (Icc_critPt_subset_fiberMap_rangeIoo hα hp θ
          (fiberInvIter_mem_Icc_critPt hα hp (triplingMap θ) n hc)))
lemma fiberIter_repellerGraph {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) (θ : Circle2Pi)
    (n : ℕ) :
    fiberIter α β σ θ n (repellerGraph α β σ θ) = repellerGraph α β σ (triplingMap^[n] θ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [fiberIter_succ, ih, ← repellerGraph_triplingMap hα hp, iterate_succ_apply']
lemma fiberInvθ_repellerGraph_triplingMap {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) :
    fiberInvθ α β σ θ (repellerGraph α β σ (triplingMap θ)) = repellerGraph α β σ θ := by
  rw [repellerGraph_triplingMap hα hp θ, fiberInvθ_fiberMap (by linarith)]
theorem fiberInvIter_repellerGraph {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) (n : ℕ) :
    fiberInvIter α β σ θ n (repellerGraph α β σ (triplingMap^[n] θ)) = repellerGraph α β σ θ := by
  rw [← fiberIter_repellerGraph hα hp θ n, fiberInvIter_fiberIter (by linarith)]

/-- Singleton intersection $\bigcap_{n \ge 0} f_{\beta,\sigma,\theta,n}^{-1}([-x^*, x^*]) =
\{r_{\beta,\sigma}(\theta)\}$ (Appendix A.10). -/
theorem iInter_fiberInvIter_Icc_critPt_eq_singleton {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (θ : Circle2Pi) :
    (⋂ n : ℕ, fiberInvIter α β σ θ n '' Set.Icc (-critPt α) (critPt α)) =
      {repellerGraph α β σ θ} := by
  have hc_pos := critPt_pos hα; ext z; simp only [mem_iInter, mem_image, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ fun n ↦ ⟨repellerGraph α β σ (triplingMap^[n] θ),
    repellerGraph_mem_Icc_critPt hα hp _, fiberInvIter_repellerGraph hα hp θ n⟩⟩
  have hbd (n : ℕ) : fiberInvIter α β σ θ n (-critPt α) ≤ z ∧
      z ≤ fiberInvIter α β σ θ n (critPt α) := by
    obtain ⟨y, hy, rfl⟩ := hz n
    exact ⟨monotoneOn_fiberInvIter_Icc_critPt hα hp θ n ⟨le_rfl, by linarith⟩ hy hy.1,
      monotoneOn_fiberInvIter_Icc_critPt hα hp θ n hy ⟨by linarith, le_rfl⟩ hy.2⟩
  exact le_antisymm
    (ge_of_tendsto (tendsto_fiberInvIter_repellerGraph hα hp θ ⟨by linarith, le_rfl⟩)
      (Eventually.of_forall fun n ↦ (hbd n).2))
    (le_of_tendsto (tendsto_fiberInvIter_repellerGraph hα hp θ ⟨le_rfl, by linarith⟩)
      (Eventually.of_forall fun n ↦ (hbd n).1))
theorem semiconj_repellerMap {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    Semiconj (repellerMap α β σ) triplingMap (skewMap α β σ) := fun θ ↦ by
  rw [repellerMap_def, repellerMap_def, skewMap_apply, repellerGraph_triplingMap hα hp θ]

/-- Ergodicity of $\nu_{\beta,\sigma}$ under $G_{\beta,\sigma}$ on $\mathrm{A}$ (Appendix A.11). -/
theorem ergodic_repellerMeasure {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    Ergodic (skewMap α β σ) (repellerMeasure α β σ : Measure (ℝ × Circle2Pi)) :=
  (⟨measurable_repellerMap α β σ, (coe_repellerMeasure α β σ).symm⟩ :
      MeasurePreserving (repellerMap α β σ) circleProbMeasure _).ergodic_of_ergodic_semiconj
    ergodic_triplingMap (measurable_skewMap α β σ) (semiconj_repellerMap hα hp)

theorem isInvariantSet_repellerSet {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    IsInvariantSet (skewMap α β σ) (repellerSet α β σ) := by
  refine ⟨by rw [repellerSet_def]; exact ⟨_, 0, mem_univ 0, rfl⟩,
    by rw [repellerSet_def]; exact isCompact_univ.image (continuous_repellerMap hα hp), ?_⟩
  rw [repellerSet_def, ← Set.image_comp, ← (semiconj_repellerMap hα hp).comp_eq,
    Set.image_comp, Set.image_univ, triplingMap_surjective.range_eq]

lemma conjInvolution_image_repellerSet {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    conjInvolution '' repellerSet α (-β) σ = repellerSet α β σ := by
  ext ⟨x, θ⟩
  simp only [mem_image, mem_repellerSet_iff, Prod.exists, conjInvolution_apply, Prod.mk.injEq]
  refine ⟨?_, fun hx ↦ ⟨-x, θ + circlePi, by rw [hx, repellerGraph_neg_beta hα hp θ],
    neg_neg x, by simp [add_assoc]⟩⟩
  rintro ⟨_, φ, rfl, rfl, rfl⟩
  have h := repellerGraph_neg_beta hα hp (φ + circlePi)
  simp only [add_assoc, circlePi_add_circlePi, add_zero] at h; linarith

/-- On $\mathrm{A}$, $\mathrm{supp}(\nu_{\beta,\sigma}) = \mathcal{C}_{\beta,\sigma}$. -/
theorem support_repellerMeasure_eq_repellerSet {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    (repellerMeasure α β σ : Measure (ℝ × Circle2Pi)).support = repellerSet α β σ := by
  have hF := continuous_repellerMap hα hp
  have hcomp : IsCompact (repellerSet α β σ) := (isInvariantSet_repellerSet hα hp).2.1
  rw [coe_repellerMeasure]
  refine Subset.antisymm (Measure.support_subset_of_isClosed hcomp.isClosed ?_) ?_
  · rw [mem_ae_iff, Measure.map_apply hF.measurable hcomp.isClosed.measurableSet.compl,
      repellerSet_def, show repellerMap α β σ ⁻¹' (repellerMap α β σ '' Set.univ)ᶜ = ∅ from
        Set.ext fun _ ↦ by simp, measure_empty]
  · rw [repellerSet_def]; rintro _ ⟨θ₀, _, rfl⟩; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVsub, hVo, hmemV⟩ := _root_.mem_nhds_iff.mp hU
    exact ((Measure.map_apply hF.measurable hVo.measurableSet).symm ▸
      (hVo.preimage hF).measure_pos circleProbMeasure ⟨θ₀, hmemV⟩).trans_le (measure_mono hVsub)

/-- Weak continuity of $(\beta, \sigma) \mapsto \nu_{\beta,\sigma}$ on $\mathrm{A}$. -/
theorem continuousOn_repellerMeasure {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : ℝ × ℝ ↦ repellerMeasure α p.1 p.2) (regionA α) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro pₙ p₀ hlim; rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  change Tendsto (fun n : ℕ ↦ ∫ z, f z ∂(repellerMeasure α (pₙ n).1.1 (pₙ n).1.2 : Measure _))
    atTop (𝓝 (∫ z, f z ∂(repellerMeasure α p₀.1.1 p₀.1.2 : Measure _)))
  simp_rw [coe_repellerMeasure,
    integral_map (measurable_repellerMap _ _ _).aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.comp (continuous_repellerMap hα (pₙ n).2)).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
    (Eventually.of_forall fun θ ↦ f.continuous.continuousAt.tendsto.comp
      (((continuousOn_repellerMap hα).continuousWithinAt ⟨p₀.2, mem_univ θ⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_subtype_val.tendsto p₀).comp hlim).prodMk_nhds tendsto_const_nhds,
            Eventually.of_forall fun n ↦ ⟨(pₙ n).2, mem_univ θ⟩⟩)))

/-- Compact chaotic-saddle family $\mathcal{C}_{\beta,\sigma}$ on $\mathrm{A}$. -/
noncomputable def repellerSetCompacts {α : ℝ} (hα : 1 < α) (p : regionA α) :
    TopologicalSpace.NonemptyCompacts (ℝ × Circle2Pi) :=
  ⟨⟨repellerSet α p.1.1 p.1.2, (isInvariantSet_repellerSet hα p.2).2.1⟩,
    (isInvariantSet_repellerSet hα p.2).1⟩

lemma repellerSetCompacts_def {α : ℝ} (hα : 1 < α) (p : regionA α) :
    repellerSetCompacts hα p = ⟨⟨repellerSet α p.1.1 p.1.2,
      (isInvariantSet_repellerSet hα p.2).2.1⟩, (isInvariantSet_repellerSet hα p.2).1⟩ := by rfl
@[simp, grind =] lemma coe_repellerSetCompacts {α : ℝ} (hα : 1 < α) (p : regionA α) :
    (repellerSetCompacts hα p : Set (ℝ × Circle2Pi)) = repellerSet α p.1.1 p.1.2 := by rfl

/-- Hausdorff continuity of $(\beta, \sigma) \mapsto \mathcal{C}_{\beta,\sigma}$ on $\mathrm{A}$. -/
theorem continuous_repellerSetCompacts {α : ℝ} (hα : 1 < α) :
    Continuous (repellerSetCompacts hα) :=
  continuous_range_nonemptyCompacts_of_compact ((continuousOn_repellerMap hα).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun q ↦ ⟨q.1.2, mem_univ q.2⟩) (repellerSetCompacts hα)
    fun p ↦ by rw [coe_repellerSetCompacts, repellerSet_def, Set.image_univ]

private lemma unforced_fiberInv_iterate_bounds {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-critPt α) (critPt α)) :
    (fiberInv α (β + σ))^[n] y ≤ fiberInvIter α β σ θ n y ∧
      fiberInvIter α β σ θ n y ≤ (fiberInv α (β - σ))^[n] y := by
  obtain ⟨hσ, hsub, hadd⟩ := mem_regionA_iff.mp hp
  have hβ_sub : β - σ ∈ Set.Icc (-critParam α) (critParam α) := ⟨hsub, by linarith⟩
  have hβ_add : β + σ ∈ Set.Icc (-critParam α) (critParam α) := ⟨by linarith, hadd⟩
  have hstay (β₀) (hβ₀ : β₀ ∈ Set.Icc (-critParam α) (critParam α)) (k : ℕ) :
      (fiberInv α β₀)^[k] y ∈ Set.Icc (-critPt α) (critPt α) := by
    induction k with
    | zero => exact hy
    | succ m ih => rw [iterate_succ_apply']; exact fiberInv_Icc_critPt_subset hα hβ₀ ⟨_, ih, rfl⟩
  induction n generalizing θ with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', fiberInvIter_succ, fiberInvθ_def]
    have ih' := ih (triplingMap θ)
    have hmid_icc := fiberInvIter_mem_Icc_critPt hα hp (triplingMap θ) k hy
    have hmid_rng := Icc_critPt_subset_fiberMap_rangeIoo hα hp θ hmid_icc
    exact ⟨((strictMonoOn_fiberInv (by linarith) _).monotoneOn
        (Icc_critPt_subset_rangeIoo hα hβ_add (hstay _ hβ_add k))
        (Icc_critPt_subset_rangeIoo hα hβ_add hmid_icc) ih'.1).trans
        (fiberInv_le_fiberInv_of_beta_le (by linarith) (by nlinarith [circleCos_le_one θ])
          hmid_rng (Icc_critPt_subset_rangeIoo hα hβ_add hmid_icc)),
      (fiberInv_le_fiberInv_of_beta_le (by linarith) (by nlinarith [circleCos_ge_neg_one θ])
        (Icc_critPt_subset_rangeIoo hα hβ_sub hmid_icc) hmid_rng).trans
        ((strictMonoOn_fiberInv (by linarith) _).monotoneOn
          (Icc_critPt_subset_rangeIoo hα hβ_sub hmid_icc)
          (Icc_critPt_subset_rangeIoo hα hβ_sub (hstay _ hβ_sub k)) ih'.2)⟩

/-- Vertical range containment $r_{\beta,\sigma}(\theta) \in [r_{\beta+\sigma}, r_{\beta-\sigma}]$
on $\mathrm{A}$ (Appendix A.11). -/
theorem repellerGraph_mem_Icc {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (θ : Circle2Pi) :
    repellerGraph α β σ θ ∈ Set.Icc (unforcedRepeller α (β + σ)) (unforcedRepeller α (β - σ)) := by
  obtain ⟨hσ, hsub, hadd⟩ := mem_regionA_iff.mp hp
  have hc : critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨by linarith [critPt_pos hα], le_rfl⟩
  exact ⟨le_of_tendsto_of_tendsto (tendsto_iterate_fiberInv_repeller hα ⟨by linarith, hadd⟩ hc)
      (tendsto_fiberInvIter_repellerGraph hα hp θ hc)
      (Eventually.of_forall fun n ↦ (unforced_fiberInv_iterate_bounds hα hp θ n hc).1),
    le_of_tendsto_of_tendsto (tendsto_fiberInvIter_repellerGraph hα hp θ hc)
      (tendsto_iterate_fiberInv_repeller hα ⟨hsub, by linarith⟩ hc)
      (Eventually.of_forall fun n ↦ (unforced_fiberInv_iterate_bounds hα hp θ n hc).2)⟩

theorem repellerSet_subset_Icc_prod_univ {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    repellerSet α β σ ⊆
      Set.Icc (unforcedRepeller α (β + σ)) (unforcedRepeller α (β - σ)) ×ˢ Set.univ := by
  rw [repellerSet_def]; rintro _ ⟨θ, _, rfl⟩
  rw [repellerMap_def]; exact ⟨repellerGraph_mem_Icc hα hp θ, mem_univ _⟩

@[simp] theorem repellerGraph_zero_eq {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    repellerGraph α β σ 0 = unforcedRepeller α (β + σ) := by
  obtain ⟨hσ, hsub, hadd⟩ := mem_regionA_iff.mp hp
  have hc : critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨by linarith [critPt_pos hα], le_rfl⟩
  exact tendsto_nhds_unique ((tendsto_fiberInvIter_repellerGraph hα hp 0 hc).congr
    fun n ↦ fiberInvIter_zero_angle α β σ n (critPt α))
    (tendsto_iterate_fiberInv_repeller hα ⟨by linarith, hadd⟩ hc)

@[simp] theorem repellerGraph_circlePi_eq {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    repellerGraph α β σ circlePi = unforcedRepeller α (β - σ) := by
  obtain ⟨hσ, hsub, hadd⟩ := mem_regionA_iff.mp hp
  have hc : critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨by linarith [critPt_pos hα], le_rfl⟩
  exact tendsto_nhds_unique ((tendsto_fiberInvIter_repellerGraph hα hp circlePi hc).congr
    fun n ↦ fiberInvIter_circlePi_angle α β σ n (critPt α))
    (tendsto_iterate_fiberInv_repeller hα ⟨hsub, by linarith⟩ hc)

theorem repellerGraph_lt_unforcedRepeller_sub_of_ne_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (hσ : 0 < σ) {θ : Circle2Pi} (hθ : θ ≠ circlePi) :
    repellerGraph α β σ θ < unforcedRepeller α (β - σ) := by
  obtain ⟨_, hsub, hadd⟩ := mem_regionA_iff.mp hp
  have hβ_sub : β - σ ∈ Set.Icc (-critParam α) (critParam α) := ⟨hsub, by linarith⟩
  have hr := unforcedRepeller_mem_Icc hα (β - σ)
  rw [← fiberInvθ_repellerGraph_triplingMap hα hp θ, ← fiberInv_unforcedRepeller hα hβ_sub,
    fiberInvθ_def]
  exact ((strictMonoOn_fiberInv (by linarith) _).monotoneOn
    (Icc_critPt_subset_fiberMap_rangeIoo hα hp θ (repellerGraph_mem_Icc_critPt hα hp _))
    (Icc_critPt_subset_fiberMap_rangeIoo hα hp θ hr) (repellerGraph_mem_Icc hα hp _).2).trans_lt
    (fiberInv_lt_fiberInv_of_beta_lt (by linarith)
      (by nlinarith [neg_one_lt_circleCos_of_ne_circlePi hθ])
      (Icc_critPt_subset_rangeIoo hα hβ_sub hr) (Icc_critPt_subset_fiberMap_rangeIoo hα hp θ hr))

theorem unforcedRepeller_add_lt_repellerGraph_of_ne_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (hσ : 0 < σ) {θ : Circle2Pi} (hθ : θ ≠ 0) :
    unforcedRepeller α (β + σ) < repellerGraph α β σ θ := by
  obtain ⟨_, hsub, hadd⟩ := mem_regionA_iff.mp hp
  have hlt := repellerGraph_lt_unforcedRepeller_sub_of_ne_circlePi hα
    (paramReflect_mem_regionA_iff.mpr hp) hσ (θ := θ + circlePi)
    fun h1 ↦ hθ (by simpa [add_assoc] using congrArg (· + circlePi) h1)
  rw [repellerGraph_neg_beta hα hp θ, show -β - σ = -(β + σ) by ring,
    unforcedRepeller_neg hα ⟨by linarith, hadd⟩] at hlt; linarith

/-- For $\sigma > 0$, $r_{\beta,\sigma}(\theta) = r_{\beta+\sigma} \iff \theta = 0$. -/
theorem repellerGraph_eq_unforcedRepeller_add_iff {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (hσ : 0 < σ) {θ : Circle2Pi} :
    repellerGraph α β σ θ = unforcedRepeller α (β + σ) ↔ θ = 0 :=
  ⟨fun heq ↦ by_contra fun hne ↦
    (unforcedRepeller_add_lt_repellerGraph_of_ne_zero hα hp hσ hne).ne' heq,
    fun h ↦ h ▸ repellerGraph_zero_eq hα hp⟩

/-- For $\sigma > 0$, $r_{\beta,\sigma}(\theta) = r_{\beta-\sigma} \iff \theta = \pi$. -/
theorem repellerGraph_eq_unforcedRepeller_sub_iff {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (hσ : 0 < σ) {θ : Circle2Pi} :
    repellerGraph α β σ θ = unforcedRepeller α (β - σ) ↔ θ = circlePi :=
  ⟨fun heq ↦ by_contra fun hne ↦
    (repellerGraph_lt_unforcedRepeller_sub_of_ne_circlePi hα hp hσ hne).ne heq,
    fun h ↦ h ▸ repellerGraph_circlePi_eq hα hp⟩

theorem fiberLE_repellerMeasure_eq (α β σ : ℝ) :
    fiberLE α (repellerMeasure α β σ) =
      ∫ θ : Circle2Pi, Real.log (fiberDeriv α (repellerGraph α β σ θ)) ∂circleProbMeasure := by
  have hm : Measurable (fun p : ℝ × Circle2Pi ↦ Real.log (fiberDeriv α p.1)) :=
    Real.measurable_log.comp ((continuous_fiberDeriv α).comp continuous_fst).measurable
  rw [fiberLE_def, coe_repellerMeasure,
    integral_map (measurable_repellerMap α β σ).aemeasurable hm.aestronglyMeasurable]; congr 1

private lemma circleProbMeasure_singleton_zero (θ₀ : Circle2Pi) :
    circleProbMeasure ({θ₀} : Set Circle2Pi) = 0 := by
  rw [circleProbMeasure_eq_zero_iff_volume, ← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp [Real.two_pi_pos.le]

/-- On $\mathrm{A} \setminus \{(\pm\beta^*, 0)\}$, $\lambda_{\beta,\sigma}(\nu_{\beta,\sigma}) > 0$
(Section 3.1 / Appendix A.11). -/
theorem fiberLE_repellerMeasure_pos {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (hne₁ : (β, σ) ≠ (-critParam α, 0)) (hne₂ : (β, σ) ≠ (critParam α, 0)) :
    0 < fiberLE α (repellerMeasure α β σ) := by
  obtain ⟨hσ0, hsub, hadd⟩ := mem_regionA_iff.mp hp; rw [fiberLE_repellerMeasure_eq]
  let g : Circle2Pi → ℝ := fun θ ↦ Real.log (fiberDeriv α (repellerGraph α β σ θ))
  have hg_cont : Continuous g := ((continuous_fiberDeriv α).comp
    (continuous_repellerGraph hα hp)).log fun _ ↦ (fiberDeriv_pos (by linarith) _).ne'
  have hg_nn : 0 ≤ᵐ[circleProbMeasure] g := Eventually.of_forall fun θ ↦ Real.log_nonneg
    (one_le_fiberDeriv_of_abs_le hα (abs_le.mpr (repellerGraph_mem_Icc_critPt hα hp θ)))
  have hlog_pos {x : ℝ} (hx : x ∈ Set.Ioo (-critPt α) (critPt α)) :
      0 < Real.log (fiberDeriv α x) := Real.log_pos ((one_lt_fiberDeriv_iff hα).mpr (abs_lt.mpr hx))
  have hg_pos_ae : ∀ᵐ θ : Circle2Pi ∂circleProbMeasure, 0 < g θ := by
    rcases eq_or_lt_of_le (show 0 ≤ σ from hσ0) with rfl | hσpos
    · have hβ₁ : -critParam α < β := lt_of_le_of_ne (by linarith) fun h ↦ hne₁ (Prod.ext h.symm rfl)
      have hβ₂ : β < critParam α := lt_of_le_of_ne (by linarith) fun h ↦ hne₂ (Prod.ext h rfl)
      exact Eventually.of_forall fun θ ↦ by
        have hmem := repellerGraph_mem_Icc hα hp θ; rw [add_zero, sub_zero] at hmem
        exact hlog_pos ⟨(neg_critPt_lt_unforcedRepeller hα hβ₁.le hβ₂).trans_le hmem.1,
          hmem.2.trans_lt (unforcedRepeller_lt_critPt hα hβ₁ hβ₂.le)⟩
    · have hne0 : ∀ᵐ θ : Circle2Pi ∂circleProbMeasure, θ ≠ 0 := ae_iff.mpr
        (by rw [show {θ : Circle2Pi | ¬θ ≠ 0} = {0} from by ext; simp]
            exact circleProbMeasure_singleton_zero 0)
      have hneπ : ∀ᵐ θ : Circle2Pi ∂circleProbMeasure, θ ≠ circlePi := ae_iff.mpr
        (by rw [show {θ : Circle2Pi | ¬θ ≠ circlePi} = {circlePi} from by ext; simp]
            exact circleProbMeasure_singleton_zero circlePi)
      filter_upwards [hne0, hneπ] with θ h0 hπ
      exact hlog_pos ⟨(unforcedRepeller_mem_Icc hα (β + σ)).1.trans_lt
          (unforcedRepeller_add_lt_repellerGraph_of_ne_zero hα hp hσpos h0),
        (repellerGraph_lt_unforcedRepeller_sub_of_ne_circlePi hα hp hσpos hπ).trans_le
          (unforcedRepeller_mem_Icc hα (β - σ)).2⟩
  have hsupp : Function.support g =ᵐ[circleProbMeasure] Set.univ := by
    filter_upwards [hg_pos_ae] with θ hθ; simp [Function.mem_support, hθ.ne']
  rw [integral_pos_iff_support_of_nonneg_ae hg_nn
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    measure_congr hsupp, measure_univ]; exact zero_lt_one

theorem fiberLE_repellerMeasure_neg_critParam {α : ℝ} (hα : 1 < α) :
    fiberLE α (repellerMeasure α (-critParam α) 0) = 0 := by
  have hp : (-critParam α, (0 : ℝ)) ∈ regionA α :=
    mem_regionA_iff.mpr ⟨le_rfl, by ring_nf; rfl, by linarith [critParam_pos hα]⟩
  have hconst (θ : Circle2Pi) : repellerGraph α (-critParam α) 0 θ = critPt α := by
    have hm := repellerGraph_mem_Icc hα hp θ
    simp only [add_zero, sub_zero, unforcedRepeller_neg_critParam hα, mem_Icc] at hm
    exact le_antisymm hm.2 hm.1
  rw [fiberLE_repellerMeasure_eq]; simp [hconst, fiberDeriv_critPt hα]

theorem fiberLE_repellerMeasure_critParam {α : ℝ} (hα : 1 < α) :
    fiberLE α (repellerMeasure α (critParam α) 0) = 0 := by
  have hp : (critParam α, (0 : ℝ)) ∈ regionA α :=
    mem_regionA_iff.mpr ⟨le_rfl, by linarith [critParam_pos hα], by ring_nf; rfl⟩
  have hconst (θ : Circle2Pi) : repellerGraph α (critParam α) 0 θ = -critPt α := by
    have hm := repellerGraph_mem_Icc hα hp θ
    simp only [add_zero, sub_zero, unforcedRepeller_critParam hα, mem_Icc] at hm
    exact le_antisymm hm.2 hm.1
  rw [fiberLE_repellerMeasure_eq]; simp [hconst, fiberDeriv_neg_critPt hα]

/-- Continuity of $(\beta, \sigma) \mapsto \lambda_{\beta,\sigma}(\nu_{\beta,\sigma})$ on
$\mathrm{A}$ (Appendix A.11). -/
theorem continuousOn_fiberLE_repellerMeasure {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fiberLE α (repellerMeasure α p.1 p.2)) (regionA α) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro pₙ p₀ hlim; simp_rw [fiberLE_repellerMeasure_eq]
  have hlog_cont : Continuous (fun x : ℝ ↦ Real.log (fiberDeriv α x)) :=
    (continuous_fiberDeriv α).log fun x ↦ (fiberDeriv_pos (by linarith) x).ne'
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.log α)
    (fun n ↦ (hlog_cont.comp (continuous_repellerGraph hα (pₙ n).2)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun θ ↦ ?_)
    (Eventually.of_forall fun θ ↦ hlog_cont.continuousAt.tendsto.comp
      (((continuousOn_repellerGraph hα).continuousWithinAt ⟨p₀.2, mem_univ θ⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_subtype_val.tendsto p₀).comp hlim).prodMk_nhds tendsto_const_nhds,
            Eventually.of_forall fun n ↦ ⟨(pₙ n).2, mem_univ θ⟩⟩)))
  let x := repellerGraph α (pₙ n).1.1 (pₙ n).1.2 θ
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (one_le_fiberDeriv_of_abs_le hα
    (abs_le.mpr (repellerGraph_mem_Icc_critPt hα (pₙ n).2 θ))))]
  exact Real.log_le_log (fiberDeriv_pos (by linarith) x)
    (by rw [fiberDeriv_def]; exact div_le_self (by linarith) (by linarith [sq_nonneg x]))

/-! ### Section 3: Intersections with $\mathcal{A}^\pm_{\beta,\sigma}$ (`sec:App_inters`) -/

private lemma conjInvolution_image_repellerSet_inter {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) : conjInvolution '' (repellerSet α (-β) σ ∩ upperAttr α (-β) σ) =
      repellerSet α β σ ∩ lowerAttr α β σ := by
  rw [Set.image_inter conjInvolution.injective, conjInvolution_image_repellerSet hα hp,
    ← lowerAttr_def]

/-- For $(\beta, \sigma) \in \mathrm{A}$ with $\beta - \sigma > -\beta^*$,
$\mathcal{C}_{\beta,\sigma} \cap \mathcal{A}^+_{\beta,\sigma} = \emptyset$ (Appendix A.12). -/
theorem repellerSet_inter_upperAttr_eq_empty {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (hrel : -critParam α < β - σ) : repellerSet α β σ ∩ upperAttr α β σ = ∅ := by
  obtain ⟨hσ, _, hadd⟩ := mem_regionA_iff.mp hp
  ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]; intro hpC hpU
  linarith [(repellerSet_subset_Icc_prod_univ hα hp hpC).1.2,
    unforcedRepeller_lt_critPt hα hrel (by linarith), (critPt_le_unforcedAttrPlus hα (β - σ)).trans
      (upperAttr_subset_Icc_prod_univ hα (mem_regionSPlus_iff.mpr ⟨hσ, hrel.le⟩) hpU).1.1]

/-- For $(\beta, \sigma) \in \mathrm{A}$ with $\beta + \sigma < \beta^*$,
$\mathcal{C}_{\beta,\sigma} \cap \mathcal{A}^-_{\beta,\sigma} = \emptyset$ (Appendix A.12). -/
theorem repellerSet_inter_lowerAttr_eq_empty {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α)
    (hrel : β + σ < critParam α) : repellerSet α β σ ∩ lowerAttr α β σ = ∅ := by
  rw [← conjInvolution_image_repellerSet_inter hα hp,
    repellerSet_inter_upperAttr_eq_empty hα (paramReflect_mem_regionA_iff.mpr hp) (by linarith),
    Set.image_empty]
theorem repellerSet_inter_upperAttr_and_lowerAttr_eq_empty_of_mem_interior {α : ℝ} (hα : 1 < α)
    {p : paramSpace} (hp : p ∈ interior (Subtype.val ⁻¹' regionA α : Set paramSpace)) :
    repellerSet α p.1.1 p.1.2 ∩ upperAttr α p.1.1 p.1.2 = ∅ ∧
      repellerSet α p.1.1 p.1.2 ∩ lowerAttr α p.1.1 p.1.2 = ∅ := by
  rw [interior_subtype_regionA_eq] at hp
  have hpA : p.1 ∈ regionA α := mem_regionA_iff.mpr ⟨p.2, hp.1.le, hp.2.le⟩
  exact ⟨repellerSet_inter_upperAttr_eq_empty hα hpA hp.1,
    repellerSet_inter_lowerAttr_eq_empty hα hpA hp.2⟩
lemma segLMinus_subset_regionA (α : ℝ) : segLMinus α ⊆ regionA α := fun _ hp ↦ by
  obtain ⟨h0, heq, hle⟩ := mem_segLMinus_iff.mp hp; exact mem_regionA_iff.mpr ⟨h0, heq.symm.le, hle⟩
lemma segLPlus_subset_regionA (α : ℝ) : segLPlus α ⊆ regionA α := fun _ hp ↦ by
  obtain ⟨h0, heq, hge⟩ := mem_segLPlus_iff.mp hp; exact mem_regionA_iff.mpr ⟨h0, hge, heq.le⟩
theorem critPt_circlePi_mem_repellerSet_inter_upperAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ segLMinus α) :
    (critPt α, circlePi) ∈ repellerSet α β σ ∩ upperAttr α β σ := by
  have hpA := segLMinus_subset_regionA α hp; obtain ⟨_, heq, _⟩ := mem_segLMinus_iff.mp hp
  refine ⟨mem_repellerSet_iff.mpr ?_, mem_upperAttr_iff.mpr ⟨constCirclePiTheta, ?_⟩⟩
  · rw [repellerGraph_circlePi_eq hα hpA, heq, unforcedRepeller_neg_critParam hα]
  · rw [upperMap_def, upperGraph_constCirclePiTheta hα (regionA_def α ▸ hpA).1, heq,
      unforcedAttrPlus_neg_critParam hα, constCirclePiTheta_apply]
theorem nonempty_repellerSet_inter_upperAttr_of_segLMinus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ segLMinus α) : (repellerSet α β σ ∩ upperAttr α β σ).Nonempty :=
  ⟨(critPt α, circlePi), critPt_circlePi_mem_repellerSet_inter_upperAttr hα hp⟩

/-- On $L^- \setminus \{(-\beta^*, 0)\}$,
$\mathcal{C}_{\beta,\sigma} \cap \mathcal{A}^+_{\beta,\sigma} = \{(x^*, \pi)\}$ (Appendix A.12). -/
theorem repellerSet_inter_upperAttr_eq_singleton_of_segLMinus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ segLMinus α) (hne : (β, σ) ≠ (-critParam α, 0)) :
    repellerSet α β σ ∩ upperAttr α β σ = {(critPt α, circlePi)} := by
  have hpA := segLMinus_subset_regionA α hp; obtain ⟨hσ0, heq, _⟩ := mem_segLMinus_iff.mp hp
  have hσ : 0 < σ := lt_of_le_of_ne hσ0 fun h0 ↦ hne (Prod.ext (by linarith) h0.symm)
  refine Subset.antisymm (fun ⟨x, θ⟩ ⟨hpC, hpU⟩ ↦ ?_)
    (singleton_subset_iff.mpr (critPt_circlePi_mem_repellerSet_inter_upperAttr hα hp))
  have hx_le : x ≤ critPt α := by
    have h1 := (repellerSet_subset_Icc_prod_univ hα hpA hpC).1.2
    rwa [heq, unforcedRepeller_neg_critParam hα] at h1
  have hx_eq : x = critPt α := le_antisymm hx_le ((critPt_le_unforcedAttrPlus hα _).trans
    (upperAttr_subset_Icc_prod_univ hα (regionA_def α ▸ hpA).1 hpU).1.1)
  exact mem_singleton_iff.mpr (Prod.ext hx_eq ((repellerGraph_eq_unforcedRepeller_sub_iff hα hpA
    hσ).mp (by rw [← mem_repellerSet_iff.mp hpC, hx_eq, heq, unforcedRepeller_neg_critParam hα])))
theorem neg_critPt_zero_mem_repellerSet_inter_lowerAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ segLPlus α) :
    (-critPt α, (0 : Circle2Pi)) ∈ repellerSet α β σ ∩ lowerAttr α β σ := by
  rw [← conjInvolution_image_repellerSet_inter hα (segLPlus_subset_regionA α hp)]
  exact ⟨(critPt α, circlePi), critPt_circlePi_mem_repellerSet_inter_upperAttr hα
    (paramReflect_mem_segLMinus_iff.mpr hp), by simp [conjInvolution_apply]⟩
theorem nonempty_repellerSet_inter_lowerAttr_of_segLPlus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ segLPlus α) : (repellerSet α β σ ∩ lowerAttr α β σ).Nonempty :=
  ⟨(-critPt α, 0), neg_critPt_zero_mem_repellerSet_inter_lowerAttr hα hp⟩

/-- On $L^+ \setminus \{(\beta^*, 0)\}$,
$\mathcal{C}_{\beta,\sigma} \cap \mathcal{A}^-_{\beta,\sigma} = \{(-x^*, 0)\}$ (Appendix A.12). -/
theorem repellerSet_inter_lowerAttr_eq_singleton_of_segLPlus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ segLPlus α) (hne : (β, σ) ≠ (critParam α, 0)) :
    repellerSet α β σ ∩ lowerAttr α β σ = {(-critPt α, 0)} := by
  rw [← conjInvolution_image_repellerSet_inter hα (segLPlus_subset_regionA α hp),
    repellerSet_inter_upperAttr_eq_singleton_of_segLMinus hα (paramReflect_mem_segLMinus_iff.mpr hp)
      fun h ↦ hne (Prod.ext (by linarith [congrArg Prod.fst h]) (congrArg Prod.snd h : σ = 0))]
  simp [conjInvolution_apply]
theorem disjoint_upperAttr_lowerAttr {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    Disjoint (upperAttr α β σ) (lowerAttr α β σ) := by
  rw [regionA_def] at hp; rw [Set.disjoint_left]; intro p hpU hpL
  linarith [(critPt_le_unforcedAttrPlus hα (β - σ)).trans
      (upperAttr_subset_Icc_prod_univ hα hp.1 hpU).1.1,
    (lowerAttr_subset_Icc_prod_univ hα hp.2 hpL).1.2.trans (unforcedAttrMinus_le_neg_critPt hα _),
    critPt_pos hα]

/-- On $\mathrm{A}$, the upper and lower ergodic measures $\mu^\pm_{\beta,\sigma}$ are distinct. -/
theorem upperMeasure_ne_lowerMeasure_of_regionA {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) : upperMeasure α β σ ≠ lowerMeasure α β σ := fun heq ↦ by
  have hp' := regionA_def α ▸ hp; obtain ⟨p, hpU⟩ := (isInvariantSet_upperAttr hα hp'.1).1
  have hsupp : upperAttr α β σ = lowerAttr α β σ := by
    rw [← support_upperMeasure_eq_upperAttr hα hp'.1, ← support_lowerMeasure_eq_lowerAttr hα hp'.2,
      heq]
  exact Set.disjoint_left.mp (disjoint_upperAttr_lowerAttr hα hp) hpU (hsupp ▸ hpU)

end Papers.arxiv_2405_11680
