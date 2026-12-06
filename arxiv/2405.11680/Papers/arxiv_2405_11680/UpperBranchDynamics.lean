module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2405_11680.UpperBranch

/-!
# Upper-Branch Span, Lyapunov Exponent, and Local Attractivity (`arXiv:2405.11680v1`)

This module formalizes the vertical range bounds, endpoint intersections, positive-invariance and
non-invariance of fixed-angle sections, strict negativity and continuity of the fiber Lyapunov
exponent, uniform attraction on bounded strips, shifted $n \ge 1$ attraction on
$[x^*, \infty) \times \mathbb{S}^1$ (`lemma:App_attr`), the $n = 0$ unboundedness counterexample
for real-valued sequences, and local attractivity on $\mathrm{int}(S^+)$ (`cor:App_localattr`) from
Section 3.1 and Appendices A.6–A.8 of Ashwin, Newman, and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `upperGraph_mem_Icc`, `upperAttr_subset_Icc_prod_univ`, `upperAttr_inter_unforcedAttrPlus_sub`,
  `upperAttr_inter_unforcedAttrPlus_add`: vertical bounds and endpoint intersections.
* `isPosInvariantSet_upperAttr_inter_zero`, `isPosInvariantSet_upperAttr_inter_circlePi`,
  `tendsto_iterate_upperAttr_inter_zero`, `tendsto_iterate_upperAttr_inter_circlePi`,
  `not_isInvariantSet_upperAttr_inter_zero`, `not_isInvariantSet_upperAttr_inter_circlePi`:
  dynamics of the $(\theta = 0)$ and $(\theta = \pi)$ sections (Section 3.1 footnote).
* `fiberLE_upperMeasure_eq`, `fiberLE_upperMeasure_neg`, `fiberLE_upperMeasure_critPt`,
  `continuousOn_fiberLE_upperMeasure`: fiber Lyapunov exponent of $\mu^+_{\beta,\sigma}$.
* `tendsto_dist_upperAttr_of_ge_critPt`, `infDist_iterate_upperAttr_le`,
  `isUniformlyAttracted_Icc_critPt_upperAttr`, `not_isUniformlyAttracted_Ici_critPt_upperAttr`,
  `isLocalAttractor_upperAttr`, `isLocalAttractor_upperAttr_of_mem_interior`: attractivity of
  $\mathcal{A}^+_{\beta,\sigma}$ (`lemma:App_attr`, `cor:App_localattr`).

## Source correspondence

* Section 3.1 (p. 9, including Footnote 2) and Appendices A.6–A.8 (`sec:App_thetaspan`,
  `sec:App_LE`, `sec:App_attrA+`, pp. 20–21).

## Formalization Notes

* Lemma 2 (`rethinkingnoise.tex:797–799`) states that $[x^*, \infty) \times [0, 2\pi)$ is
  uniformly attracted to $\mathcal{A}^+_{\beta,\sigma}$, citing the bound $\varphi^n(\infty)$ for
  $n \ge 0$. Under the real-valued sequence definition of uniform attraction
  (`rethinkingnoise.tex:195`), at $n = 0$ we have $\varphi^0(\infty) = \infty \notin \mathbb{R}$
  and the unbounded half-space $[x^*, \infty) \times \mathbb{S}^1$ admits no finite bound
  $\varphi_0 \in \mathbb{R}$ (`not_isUniformlyAttracted_Ici_critPt_upperAttr`). Uniform attraction
  holds for all $n \ge 1$ (`infDist_iterate_upperAttr_le`) and for all $n \ge 0$ on every bounded
  strip $[x^*, M] \times \mathbb{S}^1$ (`isUniformlyAttracted_Icc_critPt_upperAttr`), which yields
  Corollary 3 (`isLocalAttractor_upperAttr`) unchanged. See `README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Section 4: Bounds and endpoint intersections (`sec:App_thetaspan`) -/

private lemma unforced_iterate_top_bounds {α β σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ)
    (θ₀ : Circle2Pi) (k : ℕ) :
    (unforcedMap α (β - σ))^[k] (extFiberMap α (β - σ) ⊤) ≤ extFiberIterPos α β σ θ₀ k ⊤ ∧
      extFiberIterPos α β σ θ₀ k ⊤ ≤ (unforcedMap α (β + σ))^[k] (extFiberMap α (β + σ) ⊤) := by
  induction k with
  | zero =>
    rw [iterate_zero, iterate_zero, id_eq, id_eq, extFiberIterPos_zero]
    exact ⟨extFiberMap_sub_le_extFiberMapθ hσ θ₀ ⊤, extFiberMapθ_le_extFiberMap_add hσ θ₀ ⊤⟩
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', extFiberIterPos_succ]
    exact ⟨((strictMono_unforcedMap hα _).monotone ih.1).trans (unforcedMap_sub_le_fiberMap hσ _ _),
      (fiberMap_le_unforcedMap_add hσ _ _).trans ((strictMono_unforcedMap hα _).monotone ih.2)⟩

/-- Vertical range containment
$a^+_{\beta,\sigma}(\boldsymbol{\theta}) \in [a^+_{\beta-\sigma}, a^+_{\beta+\sigma}]$ on $S^+$
(Appendix A.6). -/
theorem upperGraph_mem_Icc {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α)
    (θ : Theta) :
    upperGraph α β σ θ ∈ Set.Icc (unforcedAttrPlus α (β - σ)) (unforcedAttrPlus α (β + σ)) := by
  obtain ⟨hσ, hβ⟩ := mem_regionSPlus_iff.mp hp
  exact ⟨le_of_tendsto_of_tendsto (tendsto_iterate_unforcedMap_top_eq_unforcedAttrPlus hα hβ)
      (tendsto_upperSeq_upperGraph (by linarith) β σ θ) (Eventually.of_forall fun k ↦ by
        rw [upperSeq_def]
        exact (unforced_iterate_top_bounds (by linarith) hσ (θ.1 (-((k + 1 : ℕ) : ℤ))) k).1),
    le_of_tendsto_of_tendsto (tendsto_upperSeq_upperGraph (by linarith) β σ θ)
      (tendsto_iterate_unforcedMap_top_eq_unforcedAttrPlus hα (by linarith)) (Eventually.of_forall
        fun k ↦ by
          rw [upperSeq_def]
          exact (unforced_iterate_top_bounds (by linarith) hσ (θ.1 (-((k + 1 : ℕ) : ℤ))) k).2)⟩

/-- For $(\beta, \sigma) \in S^+$, $\mathcal{A}^+_{\beta,\sigma} \subseteq
[a^+_{\beta-\sigma}, a^+_{\beta+\sigma}] \times \mathbb{S}^1$ (Appendix A.6). -/
theorem upperAttr_subset_Icc_prod_univ {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α) :
    upperAttr α β σ ⊆
      Set.Icc (unforcedAttrPlus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ := by
  rintro _ ⟨θ, _, rfl⟩; exact ⟨upperGraph_mem_Icc hα hp θ, mem_univ _⟩

private lemma upperGraph_const_eq {α β σ β₀ : ℝ} (hα : 1 < α) (hβ₀ : -critParam α ≤ β₀)
    {θ : Theta} {θ₀ : Circle2Pi} (hconst : ∀ k : ℤ, θ.1 k = θ₀)
    (hfix : triplingMap θ₀ = θ₀) (hfiber : ∀ x, fiberMap α β σ θ₀ x = unforcedMap α β₀ x)
    (hext : extFiberMapθ α β σ θ₀ ⊤ = extFiberMap α β₀ ⊤) :
    upperGraph α β σ θ = unforcedAttrPlus α β₀ := by
  refine tendsto_nhds_unique ((tendsto_upperSeq_upperGraph (by linarith) β σ θ).congr fun k ↦ ?_)
    (tendsto_iterate_unforcedMap_top_eq_unforcedAttrPlus hα hβ₀)
  rw [upperSeq_def, hconst]; induction k with
  | zero => rw [extFiberIterPos_zero, hext, iterate_zero, id_eq]
  | succ k ih => rw [extFiberIterPos_succ, iterate_fixed hfix _, hfiber, ih, iterate_succ_apply']

/-- Value of $a^+_{\beta,\sigma}$ along the constant orbit $(0)_{k \in \mathbb{Z}}$. -/
@[simp] theorem upperGraph_constZeroTheta {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    upperGraph α β σ constZeroTheta = unforcedAttrPlus α (β + σ) := by
  obtain ⟨hσ, hβ⟩ := mem_regionSPlus_iff.mp hp
  exact upperGraph_const_eq hα (by linarith) constZeroTheta_apply triplingMap_zero
    (fiberMap_zero α β σ) (extFiberMapθ_zero α β σ ⊤)

/-- Value of $a^+_{\beta,\sigma}$ along the constant orbit $(\pi)_{k \in \mathbb{Z}}$. -/
@[simp] theorem upperGraph_constCirclePiTheta {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    upperGraph α β σ constCirclePiTheta = unforcedAttrPlus α (β - σ) :=
  upperGraph_const_eq hα hp.2 constCirclePiTheta_apply triplingMap_circlePi
    (fiberMap_circlePi α β σ) (extFiberMapθ_circlePi α β σ ⊤)

private lemma upperGraph_gt_sub_of_neg_one_ne_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (hσ : 0 < σ) {θ : Theta} (hθ : θ.1 (-1) ≠ circlePi) :
    unforcedAttrPlus α (β - σ) < upperGraph α β σ θ := by
  let ψ : Theta := bilateralShiftInv triplingMap θ
  have hshift : thetaShift ψ = θ := by
    rw [thetaShift_def]; exact bilateralShift_bilateralShiftInv triplingMap θ
  rw [show upperGraph α β σ θ = fiberMap α β σ (θ.1 (-1)) (upperGraph α β σ ψ) from by
    rw [← hshift, upperGraph_thetaShift (by linarith), thetaShift_apply_val]; simp]
  exact (unforcedMap_unforcedAttrPlus hα hp.2).symm.trans_lt <|
    (unforcedMap_sub_lt_fiberMap hσ hθ _).trans_le <|
      (strictMono_fiberMap (by linarith) β σ _).monotone (upperGraph_mem_Icc hα hp ψ).1

private lemma upperGraph_lt_add_of_neg_one_ne_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (hσ : 0 < σ) {θ : Theta} (hθ : θ.1 (-1) ≠ 0) :
    upperGraph α β σ θ < unforcedAttrPlus α (β + σ) := by
  obtain ⟨hσ0, hβ0⟩ := mem_regionSPlus_iff.mp hp
  let ψ : Theta := bilateralShiftInv triplingMap θ
  have hshift : thetaShift ψ = θ := by
    rw [thetaShift_def]; exact bilateralShift_bilateralShiftInv triplingMap θ
  rw [show upperGraph α β σ θ = fiberMap α β σ (θ.1 (-1)) (upperGraph α β σ ψ) from by
    rw [← hshift, upperGraph_thetaShift (by linarith), thetaShift_apply_val]; simp]
  exact ((strictMono_fiberMap (by linarith) β σ _).monotone
    (upperGraph_mem_Icc hα hp ψ).2).trans_lt <|
    (fiberMap_lt_unforcedMap_add hσ hθ _).trans_eq (unforcedMap_unforcedAttrPlus hα (by linarith))

/-- For $\sigma > 0$ and $\theta_0 \neq \pi$,
$a^+_{\beta-\sigma} < a^+_{\beta,\sigma}(\boldsymbol{\theta})$ (Appendix A.6). -/
theorem unforcedAttrPlus_sub_lt_upperGraph_of_ne_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (hσ : 0 < σ) {θ : Theta} (hθ : θ.1 0 ≠ circlePi) :
    unforcedAttrPlus α (β - σ) < upperGraph α β σ θ :=
  upperGraph_gt_sub_of_neg_one_ne_circlePi hα hp hσ fun heq ↦ hθ <| by
    have htri := θ.2 (-1); rw [neg_add_cancel] at htri; rw [← htri, heq, triplingMap_circlePi]

/-- For $\sigma > 0$ and $\theta_0 \neq 0$,
$a^+_{\beta,\sigma}(\boldsymbol{\theta}) < a^+_{\beta+\sigma}$ (Appendix A.6). -/
theorem upperGraph_lt_unforcedAttrPlus_add_of_ne_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (hσ : 0 < σ) {θ : Theta} (hθ : θ.1 0 ≠ 0) :
    upperGraph α β σ θ < unforcedAttrPlus α (β + σ) :=
  upperGraph_lt_add_of_neg_one_ne_zero hα hp hσ fun heq ↦ hθ <| by
    have htri := θ.2 (-1); rw [neg_add_cancel] at htri; rw [← htri, heq, triplingMap_zero]

lemma inter_endpoint_eq_singleton {g : Theta → ℝ} {y : ℝ} {θ₀ : Theta} {φ₀ : Circle2Pi}
    (hval : g θ₀ = y) (hθ₀ : θ₀.1 0 = φ₀) (hne : ∀ θ : Theta, θ.1 0 ≠ φ₀ → g θ ≠ y) :
    ((fun θ ↦ (g θ, θ.1 0)) '' Set.univ) ∩ ({y} ×ˢ Set.univ) = {(y, φ₀)} := by
  ext ⟨x, φ⟩; simp only [mem_inter_iff, mem_image, mem_univ, true_and, mem_prod, mem_singleton_iff,
    and_true, Prod.ext_iff]
  refine ⟨fun ⟨⟨θ, hθ⟩, hx⟩ ↦ ⟨hx, hθ.2 ▸ by_contra fun h ↦ hne θ h (hθ.1.trans hx)⟩,
    fun ⟨hx, hφ⟩ ↦ ⟨⟨θ₀, hval.trans hx.symm, hθ₀.trans hφ.symm⟩, hx⟩⟩

/-- For $(\beta, \sigma) \in S^+$ with $\sigma > 0$, $\mathcal{A}^+_{\beta,\sigma} \cap
\mathcal{A}^+_{\beta-\sigma} = \{(a^+_{\beta-\sigma}, \pi)\}$ (Appendix A.6). -/
theorem upperAttr_inter_unforcedAttrPlus_sub {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (hσ : 0 < σ) :
    upperAttr α β σ ∩ ({unforcedAttrPlus α (β - σ)} ×ˢ Set.univ) =
      {(unforcedAttrPlus α (β - σ), circlePi)} := by
  rw [upperAttr_def]
  exact inter_endpoint_eq_singleton (upperGraph_constCirclePiTheta hα hp)
    (constCirclePiTheta_apply 0) fun _ h ↦
    (unforcedAttrPlus_sub_lt_upperGraph_of_ne_circlePi hα hp hσ h).ne'

/-- For $(\beta, \sigma) \in S^+$ with $\sigma > 0$, $\mathcal{A}^+_{\beta,\sigma} \cap
\mathcal{A}^+_{\beta+\sigma} = \{(a^+_{\beta+\sigma}, 0)\}$ (Appendix A.6). -/
theorem upperAttr_inter_unforcedAttrPlus_add {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (hσ : 0 < σ) :
    upperAttr α β σ ∩ ({unforcedAttrPlus α (β + σ)} ×ˢ Set.univ) =
      {(unforcedAttrPlus α (β + σ), 0)} := by
  rw [upperAttr_def]
  exact inter_endpoint_eq_singleton (upperGraph_constZeroTheta hα hp)
    (constZeroTheta_apply 0) fun _ h ↦
    (upperGraph_lt_unforcedAttrPlus_add_of_ne_zero hα hp hσ h).ne

lemma isPosInvariantSet_attr_inter_fixed_angle {α β σ : ℝ}
    {A : Set (ℝ × Circle2Pi)} (hA : IsInvariantSet (skewMap α β σ) A)
    {θ₀ : Circle2Pi} (hfix : triplingMap θ₀ = θ₀) :
    IsPosInvariantSet (skewMap α β σ) (A ∩ (Set.univ ×ˢ {θ₀})) := by
  refine ⟨hA.2.1.inter_right (isClosed_univ.prod isClosed_singleton), ?_⟩
  rintro _ ⟨p, ⟨hpA, _, rfl⟩, rfl⟩
  exact ⟨by rw [← hA.2.2]; exact ⟨p, hpA, rfl⟩, mem_univ _, by rw [skewMap_apply, hfix]; rfl⟩

/-- The $(\theta = 0)$-section of $\mathcal{A}^+_{\beta,\sigma}$ is compact and positively invariant
under $G_{\beta,\sigma}$ (Section 3.1 footnote). -/
theorem isPosInvariantSet_upperAttr_inter_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    IsPosInvariantSet (skewMap α β σ) (upperAttr α β σ ∩ (Set.univ ×ˢ {(0 : Circle2Pi)})) :=
  isPosInvariantSet_attr_inter_fixed_angle (isInvariantSet_upperAttr hα hp) triplingMap_zero

/-- The $(\theta = \pi)$-section of $\mathcal{A}^+_{\beta,\sigma}$ is compact and positively
invariant under $G_{\beta,\sigma}$ (Section 3.1 footnote). -/
theorem isPosInvariantSet_upperAttr_inter_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    IsPosInvariantSet (skewMap α β σ) (upperAttr α β σ ∩ (Set.univ ×ˢ {circlePi})) :=
  isPosInvariantSet_attr_inter_fixed_angle (isInvariantSet_upperAttr hα hp) triplingMap_circlePi

/-- Forward iterates of every point in the $(\theta = 0)$-section of $\mathcal{A}^+_{\beta,\sigma}$
converge to $(a^+_{\beta+\sigma}, 0)$ (Section 3.1 footnote). -/
theorem tendsto_iterate_upperAttr_inter_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) {p : ℝ × Circle2Pi}
    (hp_mem : p ∈ upperAttr α β σ ∩ (Set.univ ×ˢ {(0 : Circle2Pi)})) :
    Tendsto (fun n : ℕ ↦ (skewMap α β σ)^[n] p) atTop
      (𝓝 (unforcedAttrPlus α (β + σ), (0 : Circle2Pi))) := by
  obtain ⟨hσ0, hβ0⟩ := mem_regionSPlus_iff.mp hp; rcases hp_mem with ⟨⟨θ, _, hθ⟩, _, hp0⟩
  have hx : critPt α ≤ p.1 := hθ ▸ critPt_le_upperGraph hα hp θ
  simp_rw [show ∀ n, (skewMap α β σ)^[n] p = ((unforcedMap α (β + σ))^[n] p.1, (0 : Circle2Pi))
    from fun n ↦ by rw [← Prod.eta p, hp0, skewMap_iterate, fiberIter_zero_angle,
      iterate_fixed triplingMap_zero]]
  refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
  rcases le_or_gt (unforcedAttrPlus α (β + σ)) p.1 with hge | hlt
  · exact tendsto_iterate_unforcedMap_of_ge hα (by linarith) hge
  · have hβ_gt : -critParam α < β + σ := lt_of_le_of_ne (by linarith) fun heq ↦ by
      rw [← heq, unforcedAttrPlus_neg_critParam hα] at hlt; exact absurd hx hlt.not_ge
    rcases le_or_gt (β + σ) (critParam α) with hle | hgt
    · exact tendsto_iterate_unforcedMap_Ioi_repeller hα hβ_gt hle
        ((unforcedRepeller_lt_critPt hα hβ_gt hle).trans_le hx)
    · exact tendsto_iterate_unforcedMap_of_gt_critParam hα hgt p.1

/-- Forward iterates of every point in the $(\theta = \pi)$-section of
$\mathcal{A}^+_{\beta,\sigma}$ converge to $(a^+_{\beta-\sigma}, \pi)$ (Section 3.1 footnote). -/
theorem tendsto_iterate_upperAttr_inter_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) {p : ℝ × Circle2Pi}
    (hp_mem : p ∈ upperAttr α β σ ∩ (Set.univ ×ˢ {circlePi})) :
    Tendsto (fun n : ℕ ↦ (skewMap α β σ)^[n] p) atTop
      (𝓝 (unforcedAttrPlus α (β - σ), circlePi)) := by
  rcases hp_mem with ⟨⟨θ, _, hθ⟩, _, hpπ⟩
  have hx : unforcedAttrPlus α (β - σ) ≤ p.1 := hθ ▸ (upperGraph_mem_Icc hα hp θ).1
  simp_rw [show ∀ n, (skewMap α β σ)^[n] p = ((unforcedMap α (β - σ))^[n] p.1, circlePi)
    from fun n ↦ by rw [← Prod.eta p, hpπ, skewMap_iterate, fiberIter_circlePi_angle,
      iterate_fixed triplingMap_circlePi]]
  exact (tendsto_iterate_unforcedMap_of_ge hα hp.2 hx).prodMk_nhds tendsto_const_nhds

private noncomputable def branchTailTheta (θ₀ : Circle2Pi) (c : ℝ)
    (hstep1 : triplingMap ((c * (3 : ℝ) ^ (-1 : ℤ) : ℝ) : Circle2Pi) = θ₀)
    (hfix : triplingMap θ₀ = θ₀) : Theta :=
  ⟨fun k : ℤ ↦ if 0 ≤ k then θ₀ else ((c * (3 : ℝ) ^ k : ℝ) : Circle2Pi), fun k ↦ by
    by_cases hk : 0 ≤ k
    · simp [hk, show (0 : ℤ) ≤ k + 1 by omega, hfix]
    · rcases eq_or_lt_of_le (show k + 1 ≤ 0 by omega) with h0 | hlt
      · simpa [show k = -1 by omega, show (0 : ℤ) ≤ -1 + 1 by omega] using hstep1
      · simp only [hk, show ¬ (0 ≤ k + 1) by omega, ↓reduceIte, triplingMap_coe]
        congr 1; rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]; ring⟩

private lemma addCircle_signed_two_pi_div_three_ne_zero (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (((s : ℝ) * (2 * Real.pi / 3) : ℝ) : Circle2Pi) ≠ 0 := by
  intro h; rw [AddCircle.coe_eq_zero_iff] at h; obtain ⟨k, hk⟩ := h; rw [zsmul_eq_mul] at hk
  have hpi := Real.pi_pos
  have hk3 : k * 3 = s := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp
    (by linarith : ((k : ℝ) * 3 - s) * (2 * Real.pi / 3) = 0)).resolve_right (by positivity))
  rcases hs with rfl | rfl <;> omega

private noncomputable def branchZeroTheta : Theta :=
  branchTailTheta 0 (2 * Real.pi) (by
    rw [zpow_neg_one, triplingMap_coe, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by rw [zsmul_eq_mul, Int.cast_one]; ring⟩) triplingMap_zero

private noncomputable def branchCirclePiTheta : Theta :=
  branchTailTheta circlePi Real.pi (by
    rw [zpow_neg_one, triplingMap_coe, circlePi_def]; congr 1; ring) triplingMap_circlePi

/-- When $\sigma > 0$, the $(\theta = 0)$-section of $\mathcal{A}^+_{\beta,\sigma}$ strictly
contains $\{(a^+_{\beta+\sigma}, 0)\}$ and is NOT invariant under $G_{\beta,\sigma}$
(Section 3.1 footnote). -/
theorem not_isInvariantSet_upperAttr_inter_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (hσ : 0 < σ) :
    ¬ IsInvariantSet (skewMap α β σ) (upperAttr α β σ ∩ (Set.univ ×ˢ {(0 : Circle2Pi)})) := by
  intro hinv; let S := upperAttr α β σ ∩ (Set.univ ×ˢ {(0 : Circle2Pi)})
  have hne : branchZeroTheta.1 (-1) ≠ (0 : Circle2Pi) := by
    simp only [branchZeroTheta, branchTailTheta, show ¬ ((0 : ℤ) ≤ -1) by omega, ↓reduceIte,
      zpow_neg_one, show (2 * Real.pi * (3 : ℝ)⁻¹ : ℝ) = (1 : ℤ) * (2 * Real.pi / 3) by
        norm_num; ring]
    exact addCircle_signed_two_pi_div_three_ne_zero 1 (Or.inl rfl)
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hinv.2.1.exists_isMinOn hinv.1 continuous_fst.continuousOn
  have hp₀_lt := (hp₀_min ⟨⟨branchZeroTheta, mem_univ _, rfl⟩, mem_univ _,
    by simp [branchZeroTheta, branchTailTheta]⟩).trans_lt
      (upperGraph_lt_add_of_neg_one_ne_zero hα hp hσ hne)
  have hp₀_ge : critPt α ≤ p₀.1 := by
    rcases hp₀ with ⟨⟨θ, _, hθ⟩, _⟩; rw [← hθ]; exact critPt_le_upperGraph hα hp θ
  obtain ⟨q, hqS, hq_eq⟩ : p₀ ∈ skewMap α β σ '' S := by rw [hinv.2.2]; exact hp₀
  linarith [(self_lt_unforcedMap_of_Ico hα hp₀_ge hp₀_lt).1, congrArg Prod.fst hq_eq,
    show (skewMap α β σ q).1 = unforcedMap α (β + σ) q.1 by rw [skewMap_def, hqS.2.2,
      fiberMap_zero],
    (strictMono_unforcedMap (by linarith : 0 < α) (β + σ)).monotone (hp₀_min hqS)]

/-- When $\sigma > 0$, the $(\theta = \pi)$-section of $\mathcal{A}^+_{\beta,\sigma}$ strictly
contains $\{(a^+_{\beta-\sigma}, \pi)\}$ and is NOT invariant under $G_{\beta,\sigma}$
(Section 3.1 footnote). -/
theorem not_isInvariantSet_upperAttr_inter_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (hσ : 0 < σ) :
    ¬ IsInvariantSet (skewMap α β σ) (upperAttr α β σ ∩ (Set.univ ×ˢ {circlePi})) := by
  intro hinv; let S := upperAttr α β σ ∩ (Set.univ ×ˢ {circlePi})
  have hne : branchCirclePiTheta.1 (-1) ≠ circlePi := by
    simp only [branchCirclePiTheta, branchTailTheta, show ¬ ((0 : ℤ) ≤ -1) by omega, ↓reduceIte,
      zpow_neg_one, circlePi_def]
    intro heq; rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, show ((Real.pi * 3⁻¹ - Real.pi : ℝ) :
      Circle2Pi) = (((-1 : ℤ) * (2 * Real.pi / 3) : ℝ) : Circle2Pi) by
        congr 1; norm_num; ring] at heq
    exact addCircle_signed_two_pi_div_three_ne_zero (-1) (Or.inr rfl) heq
  obtain ⟨p₀, hp₀, hp₀_max⟩ := hinv.2.1.exists_isMaxOn hinv.1 continuous_fst.continuousOn
  have hp₀_gt := (upperGraph_gt_sub_of_neg_one_ne_circlePi hα hp hσ hne).trans_le
    (hp₀_max ⟨⟨branchCirclePiTheta, mem_univ _, rfl⟩, mem_univ _,
      by simp [branchCirclePiTheta, branchTailTheta]⟩)
  have hfa : fixedGap α (unforcedAttrPlus α (β - σ)) = β - σ := by
    have hfix := unforcedMap_unforcedAttrPlus hα hp.2
    rw [unforcedMap_def] at hfix; rw [fixedGap_def]; linarith
  have hgap_lt : β - σ < fixedGap α p₀.1 := hfa ▸ strictMonoOn_fixedGap_Ici hα
    (critPt_le_unforcedAttrPlus hα (β - σ))
    ((critPt_le_unforcedAttrPlus hα (β - σ)).trans hp₀_gt.le) hp₀_gt
  obtain ⟨q, hqS, hq_eq⟩ : p₀ ∈ skewMap α β σ '' S := by rw [hinv.2.2]; exact hp₀
  linarith [sub_self_eq_beta_sub_fixedGap α (β - σ) p₀.1, congrArg Prod.fst hq_eq,
    show (skewMap α β σ q).1 = unforcedMap α (β - σ) q.1 by rw [skewMap_def, hqS.2.2,
      fiberMap_circlePi],
    (strictMono_unforcedMap (by linarith : 0 < α) (β - σ)).monotone (hp₀_max hqS)]

/-! ### Section 5: Fiber Lyapunov exponent of $\mu^+_{\beta,\sigma}$ (`sec:App_LE`) -/

/-- Integral formula $\lambda_{\beta,\sigma}(\mu^+_{\beta,\sigma}) = \int_\Theta \ln f'(a^+)\,
d\tilde{\mathbb{P}}$ (Appendix A.7). -/
theorem fiberLE_upperMeasure_eq (α β σ : ℝ) :
    fiberLE α (upperMeasure α β σ) =
      ∫ θ : Theta, Real.log (fiberDeriv α (upperGraph α β σ θ)) ∂thetaProbMeasure := by
  have hm : Measurable (fun p : ℝ × Circle2Pi ↦ Real.log (fiberDeriv α p.1)) :=
    Real.measurable_log.comp ((continuous_fiberDeriv α).comp continuous_fst).measurable
  rw [fiberLE_def, coe_upperMeasure,
    integral_map (measurable_upperMap α β σ).aemeasurable hm.aestronglyMeasurable]
  simp only [upperMap_fst]

lemma thetaProbMeasure_proj_singleton_zero (θ₀ : Circle2Pi) :
    thetaProbMeasure {θ : Theta | θ.1 0 = θ₀} = 0 := by
  rw [show {θ : Theta | θ.1 0 = θ₀} = bilateralProj triplingMap 0 ⁻¹' {θ₀} from rfl,
    (measurePreserving_thetaProj 0).measure_preimage (measurableSet_singleton θ₀).nullMeasurableSet,
    circleProbMeasure_eq_zero_iff_volume, ← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp [Real.two_pi_pos.le]

/-- For $(\beta, \sigma) \in S^+ \setminus \{(-\beta^*, 0)\}$, the fiber Lyapunov exponent
$\lambda_{\beta,\sigma}(\mu^+_{\beta,\sigma})$ is strictly negative (Appendix A.7). -/
theorem fiberLE_upperMeasure_neg {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α)
    (hne : (β, σ) ≠ (-critParam α, 0)) : fiberLE α (upperMeasure α β σ) < 0 := by
  obtain ⟨hσ0, hβ0⟩ := mem_regionSPlus_iff.mp hp; rw [fiberLE_upperMeasure_eq]
  let g : Theta → ℝ := fun θ ↦ -Real.log (fiberDeriv α (upperGraph α β σ θ))
  have hg_cont : Continuous g := (((continuous_fiberDeriv α).comp (continuous_upperGraph hα hp)).log
    fun θ ↦ (fiberDeriv_pos (by linarith) _).ne').neg
  have hg_nn : 0 ≤ᵐ[thetaProbMeasure] g := Eventually.of_forall fun θ ↦ neg_nonneg.mpr <|
    Real.log_nonpos (fiberDeriv_pos (by linarith) _).le <| by
      rcases eq_or_lt_of_le (critPt_le_upperGraph hα hp θ) with heq | hlt
      · rw [← heq, fiberDeriv_critPt hα]
      · exact ((fiberDeriv_lt_one_iff hα).mpr (hlt.trans_le (le_abs_self _))).le
  have hg_pos_ae : ∀ᵐ θ : Theta ∂thetaProbMeasure, 0 < g θ := by
    have hlog_neg {x : ℝ} (hx : critPt α < x) : 0 < -Real.log (fiberDeriv α x) :=
      neg_pos.mpr <| Real.log_neg (fiberDeriv_pos (by linarith) _)
        ((fiberDeriv_lt_one_iff hα).mpr (hx.trans_le (le_abs_self _)))
    rcases eq_or_lt_of_le hσ0 with hσ_eq | hσpos
    · have hβ_gt : -critParam α < β :=
        lt_of_le_of_ne (by linarith) fun heq ↦ hne (Prod.ext heq.symm hσ_eq.symm)
      exact Eventually.of_forall fun θ ↦ hlog_neg
        ((critPt_lt_unforcedAttrPlus hα (by linarith)).trans_le (upperGraph_mem_Icc hα hp θ).1)
    · have hneπ : ∀ᵐ θ : Theta ∂thetaProbMeasure, θ.1 0 ≠ circlePi :=
        ae_iff.mpr (by simpa using thetaProbMeasure_proj_singleton_zero circlePi)
      filter_upwards [hneπ] with θ hθ
      exact hlog_neg ((critPt_le_unforcedAttrPlus hα (β - σ)).trans_lt
        (unforcedAttrPlus_sub_lt_upperGraph_of_ne_circlePi hα hp hσpos hθ))
  have hsupp : Function.support g =ᵐ[thetaProbMeasure] Set.univ := by
    filter_upwards [hg_pos_ae] with θ hθ; simp [Function.mem_support, hθ.ne']
  have hpos_int : 0 < ∫ θ : Theta, g θ ∂thetaProbMeasure := by
    rw [integral_pos_iff_support_of_nonneg_ae hg_nn
      (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      measure_congr hsupp, measure_univ]; exact zero_lt_one
  linarith [show ∫ θ : Theta, Real.log (fiberDeriv α (upperGraph α β σ θ)) ∂thetaProbMeasure =
    -∫ θ : Theta, g θ ∂thetaProbMeasure by simp only [g, integral_neg, neg_neg]]

/-- At the autonomous saddle-node $(-\beta^*, 0)$,
$\lambda_{-\beta^*,0}(\mu^+_{-\beta^*,0}) = 0$. -/
theorem fiberLE_upperMeasure_critPt {α : ℝ} (hα : 1 < α) :
    fiberLE α (upperMeasure α (-critParam α) 0) = 0 := by
  have hp : (-critParam α, (0 : ℝ)) ∈ regionSPlus α :=
    mem_regionSPlus_iff.mpr ⟨le_rfl, by ring_nf; rfl⟩
  have hconst (θ : Theta) : upperGraph α (-critParam α) 0 θ = critPt α := by
    have hmem := upperGraph_mem_Icc hα hp θ
    simp only [sub_zero, add_zero, unforcedAttrPlus_neg_critParam hα, mem_Icc] at hmem
    exact le_antisymm hmem.2 hmem.1
  rw [fiberLE_upperMeasure_eq]; simp [hconst, fiberDeriv_critPt hα]

/-- Continuity of $(\beta, \sigma) \mapsto \lambda_{\beta,\sigma}(\mu^+_{\beta,\sigma})$ on $S^+$
(Appendix A.7). -/
theorem continuousOn_fiberLE_upperMeasure {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fiberLE α (upperMeasure α p.1 p.2)) (regionSPlus α) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro pₙ p₀ hlim; simp_rw [fiberLE_upperMeasure_eq]
  obtain ⟨B, hB⟩ := hlim.cauchySeq.isBounded_range.subset_closedBall p₀
  let R : ℝ := |α| * (Real.pi / 2) + (|p₀.1.1| + B) + (|p₀.1.2| + B)
  have hbound_x (n : ℕ) (θ : Theta) : |upperGraph α (pₙ n).1.1 (pₙ n).1.2 θ| ≤ R := by
    have hdist : dist (pₙ n).1 p₀.1 ≤ B := hB ⟨n, rfl⟩
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hdist
    have hcrit : -R ≤ critPt α := by
      have := critPt_pos hα; have := dist_nonneg.trans (mem_closedBall.mp (hB ⟨0, rfl⟩))
      have : 0 ≤ |α| * (Real.pi / 2) := by positivity
      dsimp [R]; linarith [abs_nonneg p₀.1.1, abs_nonneg p₀.1.2]
    have habs0 := (abs_le.mp (abs_extFiberIterPos_le α (pₙ n).1.1 (pₙ n).1.2 (θ.1 (-1)) 0 ⊤)).2
    have hle0 := upperGraph_le_upperSeq α (pₙ n).1.1 (pₙ n).1.2 θ 0
    rw [upperSeq_def] at hle0
    exact abs_le.mpr ⟨hcrit.trans (critPt_le_upperGraph hα (pₙ n).2 θ),
      hle0.trans (habs0.trans (by
        dsimp [R]; linarith [abs_sub_abs_le_abs_sub (pₙ n).1.1 p₀.1.1,
          abs_sub_abs_le_abs_sub (pₙ n).1.2 p₀.1.2]))⟩
  let C : ℝ := max (|Real.log (α / (1 + R ^ 2))|) (|Real.log α|)
  have hlog_cont : Continuous (fun x : ℝ ↦ Real.log (fiberDeriv α x)) :=
    (continuous_fiberDeriv α).log fun x ↦ (fiberDeriv_pos (by linarith) x).ne'
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (hlog_cont.comp (continuous_upperGraph hα (pₙ n).2)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun θ ↦ ?_)
    (Eventually.of_forall fun θ ↦ hlog_cont.continuousAt.tendsto.comp
      (((continuousOn_upperGraph hα).continuousWithinAt ⟨p₀.2, mem_univ θ⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_subtype_val.tendsto p₀).comp hlim).prodMk_nhds tendsto_const_nhds,
            Eventually.of_forall fun n ↦ ⟨(pₙ n).2, mem_univ θ⟩⟩)))
  let x := upperGraph α (pₙ n).1.1 (pₙ n).1.2 θ
  have hsq : x ^ 2 ≤ R ^ 2 := by have hxR := abs_le.mp (hbound_x n θ); nlinarith [hxR.1, hxR.2]
  have hl1 : Real.log (α / (1 + R ^ 2)) ≤ Real.log (fiberDeriv α x) :=
    Real.log_le_log (div_pos (by linarith) (by positivity)) <| by
      rw [fiberDeriv_def]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have hl2 : Real.log (fiberDeriv α x) ≤ Real.log α :=
    Real.log_le_log (fiberDeriv_pos (α := α) (by linarith) x)
      (by rw [fiberDeriv_def]; exact div_le_self (by linarith) (by linarith [sq_nonneg x]))
  have hC1 := abs_le.mp (le_max_left (|Real.log (α / (1 + R ^ 2))|) (|Real.log α|))
  have hC2 := abs_le.mp (le_max_right (|Real.log (α / (1 + R ^ 2))|) (|Real.log α|))
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩

/-! ### Section 6: Attractivity of $\mathcal{A}^+_{\beta,\sigma}$ (`sec:App_attrA+`) -/

private noncomputable def triplingBackward : ℕ → Circle2Pi → Circle2Pi
  | 0, θ => θ
  | m + 1, θ => Classical.choose (triplingMap_surjective (triplingBackward m θ))

/-- Right-inverse lift of an angle $\theta \in \mathbb{S}^1$ to a bilateral orbit in $\Theta$
whose $0$-coordinate equals $\theta$. -/
noncomputable def orbitLift (θ : Circle2Pi) : Theta :=
  ⟨fun k : ℤ ↦ match k with
      | Int.ofNat n => triplingMap^[n] θ
      | Int.negSucc m => triplingBackward (m + 1) θ,
    fun k ↦ by
      cases k with
      | ofNat n =>
        change triplingMap (triplingMap^[n] θ) = triplingMap^[n + 1] θ
        rw [iterate_succ_apply']
      | negSucc m => cases m with
        | zero => exact Classical.choose_spec (triplingMap_surjective (triplingBackward 0 θ))
        | succ m =>
          rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
          exact Classical.choose_spec (triplingMap_surjective (triplingBackward (m + 1) θ))⟩

@[simp] lemma orbitLift_zero (θ : Circle2Pi) : (orbitLift θ).1 0 = θ := by rfl

lemma iterate_mem_of_isInvariantSet {f : ℝ × Circle2Pi → ℝ × Circle2Pi}
    {A : Set (ℝ × Circle2Pi)} (hA : IsInvariantSet f A) {p : ℝ × Circle2Pi} (hp : p ∈ A)
    (m : ℕ) : f^[m] p ∈ A := by
  induction m with
  | zero => exact hp
  | succ k ih => rw [iterate_succ_apply', ← hA.2.2]; exact ⟨_, ih, rfl⟩

/-- **Lemma 2 (`lemma:App_attr`)**, sharp $n \ge 1$ bound: for every
$(x, \theta) \in [x^*, \infty) \times \mathbb{S}^1$, there exists $\tilde{x}$ with
$(\tilde{x}, \theta) \in \mathcal{A}^+_{\beta,\sigma}$ such that
$\mathrm{dist}(G_{\beta,\sigma}^n(x, \theta), G_{\beta,\sigma}^n(\tilde{x}, \theta)) \le
\varphi^{n-1}(\varphi(\infty))$ for all $n \ge 1$. -/
theorem tendsto_dist_upperAttr_of_ge_critPt {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) {x : ℝ} (hx : critPt α ≤ x) (θ : Circle2Pi) :
    ∃ xTilde : ℝ, (xTilde, θ) ∈ upperAttr α β σ ∧
      ∀ n : ℕ, 1 ≤ n →
        dist ((skewMap α β σ)^[n] (x, θ)) ((skewMap α β σ)^[n] (xTilde, θ)) ≤
          (auxPhi α)^[n - 1] (auxPhiTop α) := by
  let xTilde := upperGraph α β σ (orbitLift θ)
  refine ⟨xTilde, ⟨orbitLift θ, mem_univ _, rfl⟩, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, skewMap_iterate, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  have hbd (y : ℝ) (hy : critPt α ≤ y) :
      extFiberIterPos α β σ θ k (critPt α : EReal) ≤ fiberIter α β σ θ (k + 1) y ∧
        fiberIter α β σ θ (k + 1) y ≤ extFiberIterPos α β σ θ k ⊤ :=
    ⟨(by
        rw [← extFiberIterPos_coe]
        exact extFiberIterPos_monotone (by linarith) β σ θ k (EReal.coe_le_coe_iff.mpr hy)),
      fiberIter_le_extFiberIterPos_top (by linarith) _ _ _ _ _⟩
  have hx' := hbd x hx; have hT' := hbd xTilde (critPt_le_upperGraph hα hp (orbitLift θ))
  have hbound := extFiberIterPos_top_sub_critPt_le hα hp θ k
  rw [Real.dist_eq, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

/-- Uniform distance bound $\mathrm{infDist}(G_{\beta,\sigma}^n(x, \theta),
\mathcal{A}^+_{\beta,\sigma}) \le \varphi^{n-1}(\varphi(\infty))$ for all $n \ge 1$ and
$(x, \theta) \in [x^*, \infty) \times \mathbb{S}^1$ (`lemma:App_attr`). -/
theorem infDist_iterate_upperAttr_le {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) {x : ℝ} (hx : critPt α ≤ x) (θ : Circle2Pi)
    {n : ℕ} (hn : 1 ≤ n) :
    Metric.infDist ((skewMap α β σ)^[n] (x, θ)) (upperAttr α β σ) ≤
      (auxPhi α)^[n - 1] (auxPhiTop α) := by
  obtain ⟨xTilde, hmem, hbound⟩ := tendsto_dist_upperAttr_of_ge_critPt hα hp hx θ
  exact (Metric.infDist_le_dist_of_mem
    (iterate_mem_of_isInvariantSet (isInvariantSet_upperAttr hα hp) hmem n)).trans (hbound n hn)

/-- Every bounded upper strip $[x^*, M] \times \mathbb{S}^1$ is uniformly attracted to
$\mathcal{A}^+_{\beta,\sigma}$ under $G_{\beta,\sigma}$ for $(\beta,\sigma) \in S^+$
(Appendix A.8, `lemma:App_attr`). -/
theorem isUniformlyAttracted_Icc_critPt_upperAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (M : ℝ) :
    IsUniformlyAttracted (skewMap α β σ) (Set.Icc (critPt α) M ×ˢ Set.univ)
      (upperAttr α β σ) := by
  let C : ℝ := max 0 (max (M - critPt α) (unforcedAttrPlus α (β + σ) - critPt α))
  let φ : ℕ → ℝ := fun n ↦ if n = 0 then C else (auxPhi α)^[n - 1] (auxPhiTop α)
  have hiter_nn (k : ℕ) : 0 ≤ (auxPhi α)^[k] (auxPhiTop α) := by
    induction k with
    | zero => exact (auxPhiTop_pos (by linarith)).le
    | succ k ih => rw [iterate_succ_apply']; exact auxPhi_nonneg (by linarith) ih
  refine ⟨isInvariantSet_upperAttr hα hp, φ, ?_, ?_, ?_⟩
  · rintro (_ | k)
    · exact le_max_left _ _
    · simpa [φ] using hiter_nn k
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact (tendsto_iterate_auxPhiTop_zero hα).congr fun n ↦ by simp [φ]
  · rintro ⟨x, θ⟩ ⟨⟨hx1, hx2⟩, _⟩ (_ | k)
    · simp only [φ, ↓reduceIte, iterate_zero, id_eq]
      obtain ⟨xTilde, hmem, _⟩ := tendsto_dist_upperAttr_of_ge_critPt hα hp hx1 θ
      obtain ⟨ψ, hψ_eq⟩ := mem_upperAttr_iff.mp hmem
      have hψ1 : xTilde = upperGraph α β σ ψ := by simpa using congrArg Prod.fst hψ_eq.symm
      have hM : M - critPt α ≤ C := (le_max_left _ _).trans (le_max_right 0 _)
      have hU : unforcedAttrPlus α (β + σ) - critPt α ≤ C :=
        (le_max_right _ _).trans (le_max_right 0 _)
      refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith [critPt_le_upperGraph hα hp ψ],
        by linarith [(upperGraph_mem_Icc hα hp ψ).2]⟩
    · simpa [φ] using infDist_iterate_upperAttr_le hα hp hx1 θ (Nat.le_add_left 1 k)

/-- Counterexample at $n = 0$ for real-valued sequences in Lemma 2 (`lemma:App_attr`):
for every $\alpha > 1$ and $(\beta, \sigma) \in S^+$, the unbounded half-space
$[x^*, \infty) \times \mathbb{S}^1$ is NOT uniformly attracted to the compact set
$\mathcal{A}^+_{\beta,\sigma}$ if $\varphi_0$ is required to be a finite real number. -/
theorem not_isUniformlyAttracted_Ici_critPt_upperAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    ¬ IsUniformlyAttracted (skewMap α β σ) (Set.Ici (critPt α) ×ˢ Set.univ)
      (upperAttr α β σ) := by
  rintro ⟨hinv, φ, _, _, hbound⟩
  let M : ℝ := max (critPt α) (unforcedAttrPlus α (β + σ) + φ 0 + 1)
  have hM_ge : critPt α ≤ M := le_max_left _ _
  have hM_gt : unforcedAttrPlus α (β + σ) + φ 0 + 1 ≤ M := le_max_right _ _
  have h0 := hbound (M, (0 : Circle2Pi)) ⟨hM_ge, mem_univ _⟩ 0
  rw [iterate_zero, id_eq] at h0
  have hlow : φ 0 + 1 ≤ Metric.infDist (M, (0 : Circle2Pi)) (upperAttr α β σ) := by
    refine (Metric.le_infDist hinv.1).mpr fun q hq ↦ ?_
    have hq_le := (upperAttr_subset_Icc_prod_univ hα hp hq).1.2
    have hdiff : φ 0 + 1 ≤ |M - q.1| := (by linarith : φ 0 + 1 ≤ M - q.1).trans (le_abs_self _)
    exact hdiff.trans (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _)
  linarith

/-- For $(\beta, \sigma) \in S^+$, $[x^*, \infty) \times \mathbb{S}^1$ is contained in the basin
of attraction of $\mathcal{A}^+_{\beta,\sigma}$. -/
theorem Ici_critPt_prod_univ_subset_basinOfAttraction_upperAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    Set.Ici (critPt α) ×ˢ Set.univ ⊆ basinOfAttraction (skewMap α β σ) (upperAttr α β σ) := by
  rintro ⟨x, θ⟩ ⟨hx, _⟩; rw [mem_basinOfAttraction_iff]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ infDist_iterate_upperAttr_le hα hp hx θ hn⟩)
    ((tendsto_add_atTop_iff_nat 1).mp <| by simpa using tendsto_iterate_auxPhiTop_zero hα)

/-- **Corollary 3 (`cor:App_localattr`)**: if $(\beta, \sigma)$ lies in the relative interior
of $S^+$ ($\sigma \ge 0$ and $\beta - \sigma > -\beta^*$), then $\mathcal{A}^+_{\beta,\sigma}$ is a
local attractor for $G_{\beta,\sigma}$. -/
theorem isLocalAttractor_upperAttr {α β σ : ℝ} (hα : 1 < α) (hσ : 0 ≤ σ)
    (hrel : -critParam α < β - σ) : IsLocalAttractor (skewMap α β σ) (upperAttr α β σ) := by
  have hp : (β, σ) ∈ regionSPlus α := ⟨hσ, hrel.le⟩
  have hinv := isInvariantSet_upperAttr hα hp
  let b : ℝ := unforcedAttrPlus α (β + σ) + 1
  obtain ⟨_, φ, hφ0, hφ_lim, hbound⟩ := isUniformlyAttracted_Icc_critPt_upperAttr hα hp b
  refine ⟨hinv, Set.Ioo (critPt α) b ×ˢ Set.univ, (isOpen_Ioo.prod isOpen_univ).mem_nhdsSet.mpr
    fun p hpA ↦ ?_, hinv, φ, hφ0, hφ_lim,
    fun p hpU n ↦ hbound p ⟨⟨hpU.1.1.le, hpU.1.2.le⟩, mem_univ _⟩ n⟩
  have hp_icc := upperAttr_subset_Icc_prod_univ hα hp hpA
  exact ⟨⟨(critPt_lt_unforcedAttrPlus hα hrel).trans_le hp_icc.1.1,
    lt_add_of_le_of_pos hp_icc.1.2 zero_lt_one⟩, mem_univ _⟩

/-- Relative-interior formulation of **Corollary 3** on `paramSpace` (Section 3.1, bullet 2). -/
theorem isLocalAttractor_upperAttr_of_mem_interior {α : ℝ} (hα : 1 < α) {p : paramSpace}
    (hp : p ∈ interior (Subtype.val ⁻¹' regionSPlus α : Set paramSpace)) :
    IsLocalAttractor (skewMap α p.1.1 p.1.2) (upperAttr α p.1.1 p.1.2) := by
  rw [interior_subtype_regionSPlus_eq] at hp
  exact isLocalAttractor_upperAttr hα p.2 hp

end Papers.arxiv_2405_11680
