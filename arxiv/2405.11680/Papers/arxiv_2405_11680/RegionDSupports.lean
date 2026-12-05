module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2405_11680/README.md. -/

public import Papers.arxiv_2405_11680.LowerBranch

/-!
# Absorbing Strip, Endpoint Support Points, and Non-Uniform Width in $\mathrm{D}$
(`arXiv:2405.11680v1`)

This module formalizes the dynamical properties outside $\mathrm{B}^- \cup \mathrm{B}^+$ and inside
the fused-attractor region $\mathrm{D}$ from Section 3.1 (*"Dynamics in and near $\mathrm{D}$"*),
Appendix A.16 (`sec:App_Dinv`), and Appendix A.17 (`sec:App_GC`, Proposition `prop:App_pi/2`) of
Ashwin, Newman, and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `mem_paramSpace_sdiff_regionB_iff`, `regionD_subset_paramSpace_sdiff_regionB`: parameter
  characterization of $(\mathbb{R} \times [0, \infty)) \setminus (\mathrm{B}^- \cup \mathrm{B}^+)$
  and containment $\mathrm{D} \subseteq (\mathbb{R} \times [0, \infty)) \setminus
  (\mathrm{B}^- \cup \mathrm{B}^+)$.
* `isPosInvariantSet_Icc_attrMinus_attrPlus`, `tendsto_infDist_Icc_attrMinus_attrPlus`,
  `isPosInvariantSet_Icc_attrMinus_attrPlus_of_mem_regionD`,
  `tendsto_infDist_Icc_attrMinus_attrPlus_of_mem_regionD`:
  **Proposition A.8 (`prop:App_big_ga`)** on positive invariance and global attraction of
  $[a^-_{\beta-\sigma}, a^+_{\beta+\sigma}] \times \mathbb{S}^1$.
* `support_subset_Icc_attrMinus_attrPlus_of_invariant`,
  `support_subset_Icc_attrMinus_attrPlus_of_invariant_mem_regionD`,
  `exists_ergodic_invariant_of_not_mem_regionB`, `exists_ergodic_invariant_of_mem_regionD`:
  invariant-measure support containment and ergodic invariant measure existence.
* `exists_image_fiber_subset_nhds_attrMinus_circlePi`,
  `exists_image_fiber_subset_nhds_attrPlus_zero`,
  `mem_support_endpoints_of_mem_regionD`:
  **Lemma A.9 (`lemma:App_globcontr`)** and **Proposition A.9 (`prop:App_endpoints`)** showing
  $(a^-_{\beta-\sigma}, \pi), (a^+_{\beta+\sigma}, 0) \in \mathrm{supp}\,\mu$ for every
  $G_{\beta,\sigma}$-invariant measure $\mu$ with $\theta$-marginal $\mathbb{P}$ in $\mathrm{D}$.
* `tendsto_fiberWidth_zero_circlePiHalf`,
  `not_tendstoUniformlyOn_fiberWidth_zero_of_fullMeasure`,
  `exists_regionD_no_ae_deterministic_bound_fiberWidth`,
  `exists_mem_regionD_no_ae_deterministic_bound_fiberWidth`:
  **Proposition A.13 (`prop:App_pi/2`)** refuting full-measure uniform convergence and
  deterministic almost-sure upper bounds for $X_{0,\sigma,n}$ in $\mathrm{D}$.

## Source correspondence

* Section 3.1 (pp. 10–11, *"Dynamics in and near $\mathrm{D}$"*), Appendix A.16 (`sec:App_Dinv`,
  p. 24), and Appendix A.17 (`sec:App_GC`, `prop:App_pi/2`, p. 26).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Section 1: Absorbing strip $[a^-_{\beta-\sigma}, a^+_{\beta+\sigma}] \times \mathbb{S}^1$
(`prop:App_big_ga`) -/

/-- Parameter characterization of
$(\mathbb{R} \times [0, \infty)) \setminus (\mathrm{B}^- \cup \mathrm{B}^+)$. -/
theorem mem_paramSpace_sdiff_regionB_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ paramSpace \ (regionBMinus α ∪ regionBPlus α) ↔
      0 ≤ p.2 ∧ -critParam α ≤ p.1 + p.2 ∧ p.1 - p.2 ≤ critParam α := by
  simp only [Set.mem_sdiff, mem_paramSpace_iff, mem_union, mem_regionBMinus_iff,
    mem_regionBPlus_iff, not_or]
  constructor
  · rintro ⟨hσ, hnBM, hnBP⟩
    exact ⟨hσ, le_of_not_gt fun h ↦ hnBM ⟨hσ, h⟩, le_of_not_gt fun h ↦ hnBP ⟨hσ, h⟩⟩
  · rintro ⟨hσ, hadd, hsub⟩
    exact ⟨hσ, fun h ↦ hadd.not_gt h.2, fun h ↦ hsub.not_gt h.2⟩

/-- Region $\mathrm{D}$ is contained in the complement of $\mathrm{B}^- \cup \mathrm{B}^+$ within
$\mathbb{R} \times [0, \infty)$ (Appendix A.16, line 1045). -/
theorem regionD_subset_paramSpace_sdiff_regionB {α : ℝ} (hα : 1 < α) :
    regionD α ⊆ paramSpace \ (regionBMinus α ∪ regionBPlus α) := by
  intro p hp
  obtain ⟨hσ, hsub, hadd⟩ := mem_regionD_iff.mp hp
  have hc := critParam_pos hα
  exact mem_paramSpace_sdiff_regionB_iff.mpr ⟨hσ, by linarith, by linarith⟩

private lemma unforcedAttrMinus_lt_unforcedAttrPlus_of_any {α : ℝ} (hα : 1 < α) (β₁ β₂ : ℝ) :
    unforcedAttrMinus α β₁ < unforcedAttrPlus α β₂ :=
  (unforcedAttrMinus_le_neg_critPt hα β₁).trans_lt
    ((by linarith [critPt_pos hα] : -critPt α < critPt α).trans_le
      (critPt_le_unforcedAttrPlus hα β₂))

private lemma extFiberIterPos_bot_top_autonomous_bounds {α β σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ)
    (θ : Circle2Pi) (k : ℕ) :
    (unforcedMap α (β - σ))^[k] (extFiberMap α (β - σ) ⊥) ≤ extFiberIterPos α β σ θ k ⊥ ∧
      extFiberIterPos α β σ θ k ⊤ ≤ (unforcedMap α (β + σ))^[k] (extFiberMap α (β + σ) ⊤) := by
  induction k with
  | zero =>
    rw [iterate_zero, iterate_zero, id_eq, id_eq, extFiberIterPos_zero, extFiberIterPos_zero]
    exact ⟨extFiberMap_sub_le_extFiberMapθ hσ θ ⊥, extFiberMapθ_le_extFiberMap_add hσ θ ⊤⟩
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', extFiberIterPos_succ, extFiberIterPos_succ]
    exact ⟨((strictMono_unforcedMap hα _).monotone ih.1).trans (unforcedMap_sub_le_fiberMap hσ _ _),
      (fiberMap_le_unforcedMap_add hσ _ _).trans ((strictMono_unforcedMap hα _).monotone ih.2)⟩

/-- **Proposition A.8 (`prop:App_big_ga`)**, Part 1: for $(\beta, \sigma)$ in
$(\mathbb{R} \times [0, \infty)) \setminus (\mathrm{B}^- \cup \mathrm{B}^+)$, the compact strip
$[a^-_{\beta-\sigma}, a^+_{\beta+\sigma}] \times \mathbb{S}^1$ is positively invariant under
$G_{\beta,\sigma}$. -/
theorem isPosInvariantSet_Icc_attrMinus_attrPlus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ paramSpace \ (regionBMinus α ∪ regionBPlus α)) :
    IsPosInvariantSet (skewMap α β σ)
      (Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ) := by
  obtain ⟨hσ, hadd, hsub⟩ := mem_paramSpace_sdiff_regionB_iff.mp hp
  rw [isPosInvariantSet_iff_mapsTo]
  refine ⟨isCompact_Icc.prod isCompact_univ, ?_⟩
  rintro ⟨x, θ⟩ ⟨⟨hx1, hx2⟩, _⟩
  rw [skewMap_apply]
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩
  · calc unforcedAttrMinus α (β - σ)
        = unforcedMap α (β - σ) (unforcedAttrMinus α (β - σ)) :=
          (unforcedMap_unforcedAttrMinus hα hsub).symm
      _ ≤ unforcedMap α (β - σ) x := (strictMono_unforcedMap (by linarith) _).monotone hx1
      _ ≤ fiberMap α β σ θ x := unforcedMap_sub_le_fiberMap hσ θ x
  · calc fiberMap α β σ θ x
        ≤ unforcedMap α (β + σ) x := fiberMap_le_unforcedMap_add hσ θ x
      _ ≤ unforcedMap α (β + σ) (unforcedAttrPlus α (β + σ)) :=
          (strictMono_unforcedMap (by linarith) _).monotone hx2
      _ = unforcedAttrPlus α (β + σ) := unforcedMap_unforcedAttrPlus hα hadd

/-- Specialization of `isPosInvariantSet_Icc_attrMinus_attrPlus` to $(\beta, \sigma) \in
\mathrm{D}$. -/
theorem isPosInvariantSet_Icc_attrMinus_attrPlus_of_mem_regionD {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionD α) :
    IsPosInvariantSet (skewMap α β σ)
      (Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ) :=
  isPosInvariantSet_Icc_attrMinus_attrPlus hα (regionD_subset_paramSpace_sdiff_regionB hα hp)

/-- **Proposition A.8 (`prop:App_big_ga`)**, Part 2: for $(\beta, \sigma)$ in
$(\mathbb{R} \times [0, \infty)) \setminus (\mathrm{B}^- \cup \mathrm{B}^+)$ and every initial
condition $p \in \mathbb{R} \times \mathbb{S}^1$,
$\mathrm{infDist}(G_{\beta,\sigma}^n(p), [a^-_{\beta-\sigma}, a^+_{\beta+\sigma}] \times
\mathbb{S}^1) \to 0$ as $n \to \infty$. -/
theorem tendsto_infDist_Icc_attrMinus_attrPlus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ paramSpace \ (regionBMinus α ∪ regionBPlus α)) (p : ℝ × Circle2Pi) :
    Tendsto (fun n : ℕ ↦
        Metric.infDist ((skewMap α β σ)^[n] p)
          (Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ))
      atTop (𝓝 0) := by
  rcases p with ⟨x, θ⟩
  obtain ⟨hσ, hadd, hsub⟩ := mem_paramSpace_sdiff_regionB_iff.mp hp
  let a : ℝ := unforcedAttrMinus α (β - σ)
  let b : ℝ := unforcedAttrPlus α (β + σ)
  have hab : a ≤ b := (unforcedAttrMinus_lt_unforcedAttrPlus_of_any hα (β - σ) (β + σ)).le
  let l (k : ℕ) : ℝ := (unforcedMap α (β - σ))^[k] (extFiberMap α (β - σ) ⊥)
  let u (k : ℕ) : ℝ := (unforcedMap α (β + σ))^[k] (extFiberMap α (β + σ) ⊤)
  have hl_lim : Tendsto l atTop (𝓝 a) :=
    tendsto_iterate_unforcedMap_bot_eq_unforcedAttrMinus hα hsub
  have hu_lim : Tendsto u atTop (𝓝 b) :=
    tendsto_iterate_unforcedMap_top_eq_unforcedAttrPlus hα hadd
  have hmax_lim : Tendsto (fun k : ℕ ↦ max 0 (max (a - l k) (u k - b))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ a - l k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := a)).sub hl_lim
    have h2 : Tendsto (fun k : ℕ ↦ u k - b) atTop (𝓝 0) := by
      simpa using hu_lim.sub (tendsto_const_nhds (x := b))
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max (h1.max h2)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) hmax_lim
  rw [Nat.add_comm k 1, Nat.add_comm 1 k, skewMap_iterate,
    infDist_prod_univ (⟨a, le_rfl, hab⟩ : (Set.Icc a b).Nonempty)]
  have hbt := extFiberIterPos_bot_top_autonomous_bounds (β := β) (by linarith : 0 < α) hσ θ k
  set y : ℝ := fiberIter α β σ θ (k + 1) x
  have hy_lo : l k ≤ y :=
    hbt.1.trans (extFiberIterPos_bot_le_fiberIter (by linarith) β σ θ k x)
  have hy_hi : y ≤ u k :=
    (fiberIter_le_extFiberIterPos_top (by linarith) β σ θ k x).trans hbt.2
  let z : ℝ := max a (min y b)
  have hz_mem : z ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  refine (Metric.infDist_le_dist_of_mem hz_mem).trans ?_
  rw [Real.dist_eq]
  rcases lt_or_ge y a with hya | hay
  · have hz_eq : z = a := by
      dsimp only [z]
      rw [min_eq_left (hya.le.trans hab), max_eq_left hya.le]
    rw [hz_eq, abs_of_neg (by linarith), neg_sub]
    exact (by linarith : a - y ≤ a - l k).trans ((le_max_left _ _).trans (le_max_right 0 _))
  · rcases le_or_gt y b with hyb | hby
    · have hz_eq : z = y := by dsimp only [z]; rw [min_eq_left hyb, max_eq_right hay]
      rw [hz_eq, sub_self, abs_zero]
      exact le_max_left 0 _
    · have hz_eq : z = b := by dsimp only [z]; rw [min_eq_right hby.le, max_eq_right hab]
      rw [hz_eq, abs_of_pos (by linarith)]
      exact (by linarith : y - b ≤ u k - b).trans ((le_max_right _ _).trans (le_max_right 0 _))

/-- Specialization of `tendsto_infDist_Icc_attrMinus_attrPlus` to $(\beta, \sigma) \in \mathrm{D}$
(Section 3.1, bullet 1 under *"Dynamics in and near $\mathrm{D}$"*). -/
theorem tendsto_infDist_Icc_attrMinus_attrPlus_of_mem_regionD {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionD α) (p : ℝ × Circle2Pi) :
    Tendsto (fun n : ℕ ↦
        Metric.infDist ((skewMap α β σ)^[n] p)
          (Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ))
      atTop (𝓝 0) :=
  tendsto_infDist_Icc_attrMinus_attrPlus hα (regionD_subset_paramSpace_sdiff_regionB hα hp) p

/-! ### Section 2: Invariant-measure support containment and existence (`sec:App_Dinv`) -/

/-- For $(\beta, \sigma) \in (\mathbb{R} \times [0, \infty)) \setminus
(\mathrm{B}^- \cup \mathrm{B}^+)$, every $G_{\beta,\sigma}$-invariant probability measure $\mu$
(without any assumption on its $\theta$-marginal) has support contained in
$[a^-_{\beta-\sigma}, a^+_{\beta+\sigma}] \times \mathbb{S}^1$ (Appendix A.16, line 1065). -/
theorem support_subset_Icc_attrMinus_attrPlus_of_invariant {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ paramSpace \ (regionBMinus α ∪ regionBPlus α))
    {μ : Measure (ℝ × Circle2Pi)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (skewMap α β σ) μ μ) :
    μ.support ⊆
      Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ := by
  let K : Set (ℝ × Circle2Pi) :=
    Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ
  have hab : unforcedAttrMinus α (β - σ) ≤ unforcedAttrPlus α (β + σ) :=
    (unforcedAttrMinus_lt_unforcedAttrPlus_of_any hα (β - σ) (β + σ)).le
  have hK_cl : IsClosed K := isClosed_Icc.prod isClosed_univ
  have hK_ne : K.Nonempty := ⟨(unforcedAttrMinus α (β - σ), 0), ⟨le_rfl, hab⟩, mem_univ _⟩
  let g : ℝ × Circle2Pi → ℝ := fun p ↦ min 1 (Metric.infDist p K)
  have hg_cont : Continuous g := continuous_const.min (Metric.continuous_infDist_pt K)
  have hg_nn (p : ℝ × Circle2Pi) : 0 ≤ g p := le_min zero_le_one Metric.infDist_nonneg
  have hg_le (p : ℝ × Circle2Pi) : g p ≤ 1 := min_le_left _ _
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn p)]; exact hg_le p)
  have hint_iter (n : ℕ) : ∫ p, g ((skewMap α β σ)^[n] p) ∂μ = ∫ p, g p ∂μ := by
    rw [← integral_map (hmp.iterate n).measurable.aemeasurable hg_cont.aestronglyMeasurable,
      (hmp.iterate n).map_eq]
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ p, g ((skewMap α β σ)^[n] p) ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n p ↦ g ((skewMap α β σ)^[n] p)) (f := fun _ ↦ 0) (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hg_cont.comp ((continuous_skewMap α β σ).iterate n)).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn ((skewMap α β σ)^[n] p))]; exact hg_le _)
      (Eventually.of_forall fun p ↦ by
        have h0 := (tendsto_const_nhds (x := (1 : ℝ))).min
          (tendsto_infDist_Icc_attrMinus_attrPlus hα hp p)
        simpa [g] using h0)
  have hint_zero : ∫ p, g p ∂μ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hint_iter n).symm) htend_int
  have hae_zero : g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mp hint_zero
  have hcompl : μ Kᶜ = 0 :=
    measure_mono_null (fun p hpK ↦
      (lt_min zero_lt_one ((hK_cl.notMem_iff_infDist_pos hK_ne).mp hpK)).ne')
      (ae_iff.mp hae_zero)
  exact Measure.support_subset_of_isClosed hK_cl (ae_iff.mpr hcompl)

/-- Specialization of `support_subset_Icc_attrMinus_attrPlus_of_invariant` to
$(\beta, \sigma) \in \mathrm{D}$ (Section 3.1, bullet 2 under *"Dynamics in and near
$\mathrm{D}$"*). -/
theorem support_subset_Icc_attrMinus_attrPlus_of_invariant_mem_regionD {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionD α) {μ : Measure (ℝ × Circle2Pi)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (skewMap α β σ) μ μ) :
    μ.support ⊆
      Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ :=
  support_subset_Icc_attrMinus_attrPlus_of_invariant hα
    (regionD_subset_paramSpace_sdiff_regionB hα hp) hmp

/-- For $(\beta, \sigma) \in (\mathbb{R} \times [0, \infty)) \setminus
(\mathrm{B}^- \cup \mathrm{B}^+)$, there exists at least one $G_{\beta,\sigma}$-ergodic invariant
probability measure with $\theta$-marginal $\mathbb{P}$, and its support lies in
$[a^-_{\beta-\sigma}, a^+_{\beta+\sigma}] \times \mathbb{S}^1$ (Appendix A.16, line 1065). -/
theorem exists_ergodic_invariant_of_not_mem_regionB {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ paramSpace \ (regionBMinus α ∪ regionBPlus α)) :
    ∃ μ : ProbabilityMeasure (ℝ × Circle2Pi),
      Ergodic (skewMap α β σ) (μ : Measure (ℝ × Circle2Pi)) ∧
        (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure ∧
        (μ : Measure (ℝ × Circle2Pi)).support ⊆
          Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ := by
  have hab : unforcedAttrMinus α (β - σ) ≤ unforcedAttrPlus α (β + σ) :=
    (unforcedAttrMinus_lt_unforcedAttrPlus_of_any hα (β - σ) (β + σ)).le
  obtain ⟨μ, hErg, hmarg, _⟩ := exists_ergodic_invariant_supported_in_box hab
    (isPosInvariantSet_Icc_attrMinus_attrPlus hα hp)
  exact ⟨μ, hErg, hmarg,
    support_subset_Icc_attrMinus_attrPlus_of_invariant hα hp hErg.toMeasurePreserving⟩

/-- Specialization of `exists_ergodic_invariant_of_not_mem_regionB` to $(\beta, \sigma) \in
\mathrm{D}$ (Section 3.1, bullet 4 under *"Dynamics in and near $\mathrm{D}$"*). -/
theorem exists_ergodic_invariant_of_mem_regionD {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionD α) :
    ∃ μ : ProbabilityMeasure (ℝ × Circle2Pi),
      Ergodic (skewMap α β σ) (μ : Measure (ℝ × Circle2Pi)) ∧
        (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure ∧
        (μ : Measure (ℝ × Circle2Pi)).support ⊆
          Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ :=
  exists_ergodic_invariant_of_not_mem_regionB hα (regionD_subset_paramSpace_sdiff_regionB hα hp)

/-! ### Section 3: Endpoint support points in $\mathrm{D}$
(`lemma:App_globcontr` & `prop:App_endpoints`) -/

private lemma exists_image_fiber_subset_nhds_of_fixed {α β σ : ℝ} (hα : 0 < α)
    {φ₀ θ₀ : Circle2Pi} (hfix : triplingMap φ₀ = φ₀) {a : ℝ}
    (hbot : Tendsto (fun m : ℕ ↦ extFiberIterPos α β σ φ₀ m ⊥) atTop (𝓝 a))
    (htop : Tendsto (fun m : ℕ ↦ extFiberIterPos α β σ φ₀ m ⊤) atTop (𝓝 a))
    (hcl : φ₀ ∈ closure (Set.range fun i : ℕ ↦ triplingMap^[i] θ₀))
    {U : Set (ℝ × Circle2Pi)} (hU : U ∈ 𝓝 (a, φ₀)) :
    ∃ n : ℕ, (skewMap α β σ)^[n] '' (Set.univ ×ˢ {θ₀}) ⊆ U := by
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  obtain ⟨V₁, hV₁, V₂, hV₂, hVsub⟩ := hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV₁
  have hIoo : Set.Ioo (a - ε) (a + ε) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨m, hm_bot, hm_top⟩ := ((hbot.eventually hIoo).and (htop.eventually hIoo)).exists
  have hcont_bot : Continuous (fun θ : Circle2Pi ↦ extFiberIterPos α β σ θ m ⊥) :=
    (continuous_extFiberIterPos_joint α m).comp
      ((continuous_const (y := (β, σ))).prodMk
        ((continuous_const (y := (⊥ : EReal))).prodMk continuous_id))
  have hcont_top : Continuous (fun θ : Circle2Pi ↦ extFiberIterPos α β σ θ m ⊤) :=
    (continuous_extFiberIterPos_joint α m).comp
      ((continuous_const (y := (β, σ))).prodMk
        ((continuous_const (y := (⊤ : EReal))).prodMk continuous_id))
  let W₁ : Set Circle2Pi :=
    (fun θ : Circle2Pi ↦ extFiberIterPos α β σ θ m ⊥) ⁻¹' Set.Ioo (a - ε) (a + ε) ∩
      (fun θ : Circle2Pi ↦ extFiberIterPos α β σ θ m ⊤) ⁻¹' Set.Ioo (a - ε) (a + ε)
  have hW₁_nhds : W₁ ∈ 𝓝 φ₀ :=
    Filter.inter_mem
      (hcont_bot.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hm_bot))
      (hcont_top.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hm_top))
  have hW₂_nhds : (triplingMap^[m + 1]) ⁻¹' V₂ ∈ 𝓝 φ₀ := by
    have hfix_m : triplingMap^[m + 1] φ₀ = φ₀ := iterate_fixed hfix (m + 1)
    exact (continuous_triplingMap.iterate (m + 1)).continuousAt.preimage_mem_nhds
      (hfix_m.symm ▸ hV₂)
  obtain ⟨q, hqW, n₀, hq_eq⟩ :=
    (mem_closure_iff_nhds.mp hcl) (W₁ ∩ (triplingMap^[m + 1]) ⁻¹' V₂)
      (Filter.inter_mem hW₁_nhds hW₂_nhds)
  refine ⟨n₀ + (m + 1), ?_⟩
  rintro _ ⟨⟨x, θ⟩, ⟨_, hθ⟩, rfl⟩
  have hθ_eq : θ = θ₀ := hθ
  have hq_eq' : triplingMap^[n₀] θ₀ = q := hq_eq
  rw [hθ_eq, skewMap_iterate, fiberIter_add, show n₀ + (m + 1) = (m + 1) + n₀ by omega,
    Function.iterate_add_apply, hq_eq']
  apply hVsub
  refine ⟨hball ?_, hqW.2⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  have hlo : a - ε < fiberIter α β σ q (m + 1) (fiberIter α β σ θ₀ n₀ x) :=
    hqW.1.1.1.trans_le (extFiberIterPos_bot_le_fiberIter hα β σ q m _)
  have hhi : fiberIter α β σ q (m + 1) (fiberIter α β σ θ₀ n₀ x) < a + ε :=
    (fiberIter_le_extFiberIterPos_top hα β σ q m _).trans_lt hqW.1.2.2
  exact ⟨by linarith, by linarith⟩

/-- **Lemma A.9 (`lemma:App_globcontr`)(I)**: for $(\beta, \sigma) \in \mathbb{R} \times
[0, \infty)$ outside $S^+$, every $\theta_0 \in \mathbb{S}^1$ with
$\pi \in \overline{\{g^i(\theta_0) \mid i \ge 0\}}$, and every neighborhood $U$ of
$(a^-_{\beta-\sigma}, \pi)$, there exists $n \ge 0$ such that
$G_{\beta,\sigma}^n(\mathbb{R} \times \{\theta_0\}) \subseteq U$. -/
theorem exists_image_fiber_subset_nhds_attrMinus_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hσ : 0 ≤ σ) (hnot : (β, σ) ∉ regionSPlus α) {θ₀ : Circle2Pi}
    (hcl : circlePi ∈ closure (Set.range fun i : ℕ ↦ triplingMap^[i] θ₀))
    {U : Set (ℝ × Circle2Pi)} (hU : U ∈ 𝓝 (unforcedAttrMinus α (β - σ), circlePi)) :
    ∃ n : ℕ, (skewMap α β σ)^[n] '' (Set.univ ×ˢ {θ₀}) ⊆ U := by
  have hβ : β - σ < -critParam α := lt_of_not_ge fun hge ↦ hnot (mem_regionSPlus_iff.mpr ⟨hσ, hge⟩)
  have hext (x : EReal) (m : ℕ) :
      extFiberIterPos α β σ circlePi m x =
        (unforcedMap α (β - σ))^[m] (extFiberMap α (β - σ) x) := by
    induction m with
    | zero => rw [extFiberIterPos_zero, extFiberMapθ_circlePi, iterate_zero, id_eq]
    | succ k ih =>
      rw [extFiberIterPos_succ, iterate_fixed triplingMap_circlePi (k + 1), fiberMap_circlePi,
        ih, iterate_succ_apply']
  exact exists_image_fiber_subset_nhds_of_fixed (by linarith) triplingMap_circlePi
    ((tendsto_iterate_unforcedMap_of_lt_neg_critParam hα hβ _).congr fun m ↦ (hext ⊥ m).symm)
    ((tendsto_iterate_unforcedMap_of_lt_neg_critParam hα hβ _).congr fun m ↦ (hext ⊤ m).symm)
    hcl hU

/-- **Lemma A.9 (`lemma:App_globcontr`)(II)**: for $(\beta, \sigma) \in \mathbb{R} \times
[0, \infty)$ outside $S^-$, every $\theta_0 \in \mathbb{S}^1$ with
$0 \in \overline{\{g^i(\theta_0) \mid i \ge 0\}}$, and every neighborhood $U$ of
$(a^+_{\beta+\sigma}, 0)$, there exists $n \ge 0$ such that
$G_{\beta,\sigma}^n(\mathbb{R} \times \{\theta_0\}) \subseteq U$. -/
theorem exists_image_fiber_subset_nhds_attrPlus_zero {α β σ : ℝ} (hα : 1 < α)
    (hσ : 0 ≤ σ) (hnot : (β, σ) ∉ regionSMinus α) {θ₀ : Circle2Pi}
    (hcl : (0 : Circle2Pi) ∈ closure (Set.range fun i : ℕ ↦ triplingMap^[i] θ₀))
    {U : Set (ℝ × Circle2Pi)} (hU : U ∈ 𝓝 (unforcedAttrPlus α (β + σ), (0 : Circle2Pi))) :
    ∃ n : ℕ, (skewMap α β σ)^[n] '' (Set.univ ×ˢ {θ₀}) ⊆ U := by
  have hβ : critParam α < β + σ := lt_of_not_ge fun hle ↦ hnot (mem_regionSMinus_iff.mpr ⟨hσ, hle⟩)
  have hext (x : EReal) (m : ℕ) :
      extFiberIterPos α β σ 0 m x =
        (unforcedMap α (β + σ))^[m] (extFiberMap α (β + σ) x) := by
    induction m with
    | zero => rw [extFiberIterPos_zero, extFiberMapθ_zero, iterate_zero, id_eq]
    | succ k ih =>
      rw [extFiberIterPos_succ, iterate_fixed triplingMap_zero (k + 1), fiberMap_zero,
        ih, iterate_succ_apply']
  exact exists_image_fiber_subset_nhds_of_fixed (by linarith) triplingMap_zero
    ((tendsto_iterate_unforcedMap_of_gt_critParam hα hβ _).congr fun m ↦ (hext ⊥ m).symm)
    ((tendsto_iterate_unforcedMap_of_gt_critParam hα hβ _).congr fun m ↦ (hext ⊤ m).symm)
    hcl hU

private lemma iterate_mem_support_of_measurePreserving {α β σ : ℝ}
    {μ : Measure (ℝ × Circle2Pi)} (hmp : MeasurePreserving (skewMap α β σ) μ μ)
    {p : ℝ × Circle2Pi} (hp : p ∈ μ.support) (n : ℕ) :
    (skewMap α β σ)^[n] p ∈ μ.support := by
  rw [Measure.mem_support_iff_forall] at hp ⊢
  intro V hV
  obtain ⟨W, hWV, hWo, hpW⟩ := _root_.mem_nhds_iff.mp hV
  have hpre_open : IsOpen ((skewMap α β σ)^[n] ⁻¹' W) :=
    hWo.preimage ((continuous_skewMap α β σ).iterate n)
  have hpos : 0 < μ ((skewMap α β σ)^[n] ⁻¹' W) := hp _ (hpre_open.mem_nhds hpW)
  rw [(hmp.iterate n).measure_preimage hWo.measurableSet.nullMeasurableSet] at hpos
  exact hpos.trans_le (measure_mono hWV)

/-- **Proposition A.9 (`prop:App_endpoints`)**: for $(\beta, \sigma) \in \mathrm{D}$ and every
$G_{\beta,\sigma}$-invariant measure $\mu$ whose $\theta$-marginal is $\mathbb{P}$, the support of
$\mu$ contains both $(a^-_{\beta-\sigma}, \pi)$ and $(a^+_{\beta+\sigma}, 0)$ (Section 3.1,
bullet 3 under *"Dynamics in and near $\mathrm{D}$"* & Appendix A.16). -/
theorem mem_support_endpoints_of_mem_regionD {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionD α) {μ : Measure (ℝ × Circle2Pi)}
    (hmp : MeasurePreserving (skewMap α β σ) μ μ)
    (hmarg : μ.map Prod.snd = circleProbMeasure) :
    (unforcedAttrMinus α (β - σ), circlePi) ∈ μ.support ∧
      (unforcedAttrPlus α (β + σ), (0 : Circle2Pi)) ∈ μ.support := by
  have : IsProbabilityMeasure μ := ⟨by
    rw [← preimage_univ (f := (Prod.snd : ℝ × Circle2Pi → Circle2Pi)),
      ← Measure.map_apply measurable_snd MeasurableSet.univ, hmarg, measure_univ]⟩
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp ae_denseRange_triplingMap_iterate)
  have hae_dense : ∀ᵐ p : ℝ × Circle2Pi ∂μ, DenseRange (fun i : ℕ ↦ triplingMap^[i] p.2) := by
    rw [ae_iff]
    refine measure_mono_null (t := Prod.snd ⁻¹' N) (fun p hp_not ↦ hN_sub hp_not) ?_
    rw [← Measure.map_apply measurable_snd hN_meas, hmarg, hN_zero]
  have hae_supp : ∀ᵐ p : ℝ × Circle2Pi ∂μ, p ∈ μ.support :=
    ae_iff.mpr Measure.measure_compl_support
  obtain ⟨⟨x₀, θ₀⟩, hsupp₀, hdense₀⟩ := (hae_supp.and hae_dense).exists
  have hcl_eq : closure (Set.range fun i : ℕ ↦ triplingMap^[i] θ₀) = Set.univ :=
    hdense₀.closure_eq
  have hp_def := (regionD_def α ▸ hp : (β, σ) ∈ paramSpace \ (regionSPlus α ∪ regionSMinus α))
  have hσ : 0 ≤ σ := hp_def.1
  have hnotP : (β, σ) ∉ regionSPlus α := fun h ↦ hp_def.2 (Or.inl h)
  have hnotM : (β, σ) ∉ regionSMinus α := fun h ↦ hp_def.2 (Or.inr h)
  have hmem_of_all_nhds {q : ℝ × Circle2Pi}
      (hall : ∀ U ∈ 𝓝 q, ∃ n : ℕ, (skewMap α β σ)^[n] '' (Set.univ ×ˢ {θ₀}) ⊆ U) :
      q ∈ μ.support := by
    rw [← Measure.isClosed_support.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨n, hn⟩ := hall U hU
    exact ⟨(skewMap α β σ)^[n] (x₀, θ₀), hn ⟨(x₀, θ₀), ⟨mem_univ x₀, rfl⟩, rfl⟩,
      iterate_mem_support_of_measurePreserving hmp hsupp₀ n⟩
  exact ⟨hmem_of_all_nhds fun U hU ↦
      exists_image_fiber_subset_nhds_attrMinus_circlePi hα hσ hnotP (by rw [hcl_eq]; trivial) hU,
    hmem_of_all_nhds fun U hU ↦
      exists_image_fiber_subset_nhds_attrPlus_zero hα hσ hnotM (by rw [hcl_eq]; trivial) hU⟩

/-! ### Section 4: Period-$2$ obstruction at $\theta = \pi/2$ (`prop:App_pi/2`) -/

private lemma extFiberIterPos_zero_circlePiHalf (α σ : ℝ) (n : ℕ) (x : EReal) :
    extFiberIterPos α 0 σ circlePiHalf n x = (unforcedMap α 0)^[n] (extFiberMap α 0 x) := by
  induction n with
  | zero =>
    rw [extFiberIterPos_zero, extFiberMapθ_def, circleCos_circlePiHalf, mul_zero, add_zero,
      iterate_zero, id_eq]
  | succ k ih =>
    rw [extFiberIterPos_succ, fiberMap_def, circleCos_iterate_triplingMap_circlePiHalf (k + 1),
      mul_zero, add_zero, ih, iterate_succ_apply']

/-- At $\beta = 0$ and $\theta = \pi/2$, the fiber width $X_{0,\sigma,n+1}(\pi/2)$ converges to
$2 a_0 > 0$ for every $\sigma \in \mathbb{R}$ (Appendix A.17, proof of `prop:App_pi/2`). -/
theorem tendsto_fiberWidth_zero_circlePiHalf {α : ℝ} (hα : 1 < α) (σ : ℝ) :
    Tendsto (fun n : ℕ ↦ fiberWidth α 0 σ n circlePiHalf) atTop (𝓝 (2 * symAttrPt α)) := by
  have hc0 : -critParam α ≤ 0 := by linarith [critParam_pos hα]
  have hc1 : (0 : ℝ) ≤ critParam α := (critParam_pos hα).le
  have htop := tendsto_iterate_unforcedMap_top_eq_unforcedAttrPlus hα hc0
  have hbot := tendsto_iterate_unforcedMap_bot_eq_unforcedAttrMinus hα hc1
  rw [← symAttrPt_def] at htop
  rw [unforcedAttrMinus_zero] at hbot
  have hlim : Tendsto (fun n : ℕ ↦
      (unforcedMap α 0)^[n] (extFiberMap α 0 ⊤) - (unforcedMap α 0)^[n] (extFiberMap α 0 ⊥))
      atTop (𝓝 (2 * symAttrPt α)) := by
    rw [show 2 * symAttrPt α = symAttrPt α - (-symAttrPt α) by ring]
    exact htop.sub hbot
  refine hlim.congr fun n ↦ ?_
  rw [fiberWidth_def, extFiberIterPos_zero_circlePiHalf, extFiberIterPos_zero_circlePiHalf]

/-- **Proposition A.13 (`prop:App_pi/2`)**: for every $\sigma$ (in particular all $\sigma \ge 0$),
there is no $\mathbb{P}$-full-measure subset $E \subseteq \mathbb{S}^1$ on which $X_{0,\sigma,n}$
converges uniformly to $0$ as $n \to \infty$. -/
theorem not_tendstoUniformlyOn_fiberWidth_zero_of_fullMeasure {α : ℝ} (hα : 1 < α) (σ : ℝ)
    {E : Set Circle2Pi} (hE : circleProbMeasure Eᶜ = 0) :
    ¬ TendstoUniformlyOn (fiberWidth α 0 σ) 0 atTop E := by
  intro hunif
  have hdense : Dense E := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U ⊆ Eᶜ := fun θ hθU hθE ↦ Set.eq_empty_iff_forall_notMem.mp hemp θ ⟨hθU, hθE⟩
    exact absurd (measure_mono_null hsub hE) (hUo.measure_pos circleProbMeasure hUne).ne'
  have hcl : circlePiHalf ∈ closure E := hdense circlePiHalf
  have hev := (Metric.tendstoUniformlyOn_iff.mp hunif) (symAttrPt α) (symAttrPt_pos hα)
  have hle_ev : ∀ᶠ n : ℕ in atTop, fiberWidth α 0 σ n circlePiHalf ≤ symAttrPt α := by
    filter_upwards [hev] with n hn
    have hsub : E ⊆ {θ : Circle2Pi | fiberWidth α 0 σ n θ ≤ symAttrPt α} := by
      intro θ hθE
      have hd := hn θ hθE
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hd
      exact (le_abs_self _).trans hd.le
    exact closure_minimal hsub (isClosed_le (continuous_fiberWidth α 0 σ n) continuous_const) hcl
  have h2le : 2 * symAttrPt α ≤ symAttrPt α :=
    le_of_tendsto (tendsto_fiberWidth_zero_circlePiHalf hα σ) hle_ev
  linarith [symAttrPt_pos hα]

/-- For every $\sigma > \beta^*$, $(0, \sigma) \in \mathrm{D}$ and there is no deterministic
positive sequence $c_n \to 0$ bounding $X_{0,\sigma,n} < c_n$ $\mathbb{P}$-almost surely for all
$n$ (Section 3.1, bullet 3 on line 374). -/
theorem exists_regionD_no_ae_deterministic_bound_fiberWidth {α σ : ℝ} (hα : 1 < α)
    (hσ : critParam α < σ) :
    (0, σ) ∈ regionD α ∧
      ¬ ∃ c : ℕ → ℝ, (∀ n : ℕ, 0 < c n) ∧ Tendsto c atTop (𝓝 0) ∧
        ∀ n : ℕ, ∀ᵐ θ : Circle2Pi ∂circleProbMeasure, fiberWidth α 0 σ n θ < c n := by
  have hc_pos := critParam_pos hα
  refine ⟨mem_regionD_iff.mpr ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  rintro ⟨c, hc_pos_seq, hc_lim, hae⟩
  let E : Set Circle2Pi := ⋂ n : ℕ, {θ : Circle2Pi | fiberWidth α 0 σ n θ < c n}
  have hE_compl : circleProbMeasure Eᶜ = 0 := by
    rw [show Eᶜ = ⋃ n : ℕ, {θ : Circle2Pi | ¬ fiberWidth α 0 σ n θ < c n} from by
      ext θ; simp [E]]
    exact measure_iUnion_null fun n ↦ ae_iff.mp (hae n)
  apply not_tendstoUniformlyOn_fiberWidth_zero_of_fullMeasure hα σ hE_compl
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc_lim ε hε
  filter_upwards [eventually_ge_atTop N] with n hn θ hθE
  have hlt : fiberWidth α 0 σ n θ < c n := (mem_iInter.mp hθE) n
  have hnn : 0 ≤ fiberWidth α 0 σ n θ := fiberWidth_nonneg (by linarith) 0 σ n θ
  have hcn_lt : c n < ε := by
    have hd := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hc_pos_seq n)] at hd
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn]
  exact hlt.trans hcn_lt

/-- Existential formulation of Section 3.1 line 374: there exists $(\beta, \sigma) \in \mathrm{D}$
admitting no deterministic sequence $c_n > 0$ with $c_n \to 0$ and $X_{\beta,\sigma,n} < c_n$
$\mathbb{P}$-almost surely. -/
theorem exists_mem_regionD_no_ae_deterministic_bound_fiberWidth {α : ℝ} (hα : 1 < α) :
    ∃ p ∈ regionD α,
      ¬ ∃ c : ℕ → ℝ, (∀ n : ℕ, 0 < c n) ∧ Tendsto c atTop (𝓝 0) ∧
        ∀ n : ℕ, ∀ᵐ θ : Circle2Pi ∂circleProbMeasure, fiberWidth α p.1 p.2 n θ < c n := by
  obtain ⟨hmem, hno⟩ := exists_regionD_no_ae_deterministic_bound_fiberWidth hα
    (lt_add_of_pos_right (critParam α) zero_lt_one)
  exact ⟨(0, critParam α + 1), hmem, hno⟩

end Papers.arxiv_2405_11680
