module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v1),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2411_08355.AltMinAcord

/-!
# Graph Dependence of ACORD on Regular and General Graphs

This module formalizes the graph-structure dependence analysis of ACORD, including degree bounds
and disconnectedness witnesses for `D`-regular graphs, the rationalized closed form, homogeneous
two-sided sandwich, and tightness of `acordSigma`, the non-asymptotic and `Θ(D log(N D^2 T^4))`
iteration-complexity bounds for `acordKt` and `acordKtSteps` (with the `1 / ε^2` accuracy variant
and cycle/complete graph witnesses), and general-graph scaling bounds in terms of `G.minDegree`
and `G.signlessLapSpectralRadius`, from Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman,
*Optimal Decentralized Smoothed Online Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* **`D`-regularity and disconnected witness**: `lt_card_of_isRegularOfDegree`,
  `three_le_of_isRegularOfDegree`, and `exists_isRegularOfDegree_not_connected`.
* **Closed-form `acordSigma`, homogeneous sandwich, and tightness**:
  `min_diag_eq_two_mul_add_min_kappa`, `acordSigma_eq_four_mul_div_of_isRegularOfDegree`,
  `acordSigma_homog_le_of_isRegularOfDegree`, `le_acordSigma_homog_of_isRegularOfDegree`,
  `acordSigma_homog_sandwich_of_isRegularOfDegree`, `isDissimilarityMatrix_sqrt_smul_one`, and
  `acordSigma_tight_on_isRegularOfDegree`.
* **Tight `Θ(D log(N D^2 T^4))` and `Θ(D log(N D^2 / ε^2))` iteration scaling**:
  `inv_log_acord_sandwich`, `acordKt_regular_nonasymptotic_sandwich`,
  `acordKt_theta_of_isRegularOfDegree`, `acordKtSteps_theta_of_isRegularOfDegree`, `acordKtEps`,
  `acordKtEps_def`, `acordKtEps_one_div_sq_eq_acordKt`, `acordKtEps_theta_of_isRegularOfDegree`,
  `acordKtSteps_theta_cycleGraph`, and `acordKtSteps_theta_completeGraph`.
* **General-graph scaling bounds**: `acordSigma_eq_div_general` and
  `acordSigma_general_graph_lower_bound`.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):
* Section `\ref{sec: main_results}`, Definition (`main.tex:251-253`):
  `lt_card_of_isRegularOfDegree`, `three_le_of_isRegularOfDegree`,
  `exists_isRegularOfDegree_not_connected`.
* Appendix `\ref{appendix_sec: graph_dependence}` (`\eqref{eqn15}`–`\eqref{eqn32}`,
  `main.tex:1805-1847`): `min_diag_eq_two_mul_add_min_kappa`,
  `acordSigma_eq_four_mul_div_of_isRegularOfDegree`, `acordSigma_homog_le_of_isRegularOfDegree`,
  `le_acordSigma_homog_of_isRegularOfDegree`, `acordSigma_homog_sandwich_of_isRegularOfDegree`,
  `acordSigma_tight_on_isRegularOfDegree`.
* Theorem `\ref{main_thm:graph_dependence}` (`main.tex:255-258`, `1849-1864`):
  `inv_log_acord_sandwich`, `acordKt_regular_nonasymptotic_sandwich`,
  `acordKt_theta_of_isRegularOfDegree`, `acordKtSteps_theta_of_isRegularOfDegree`, `acordKtEps`,
  `acordKtEps_theta_of_isRegularOfDegree`, `acordKtSteps_theta_cycleGraph`,
  `acordKtSteps_theta_completeGraph`.
* Remark (`main.tex:260-266`) and `\eqref{eqn16}` (`main.tex:1809-1811`):
  `acordSigma_eq_div_general`, `acordSigma_general_graph_lower_bound`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set TauCeti Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-! ### 1. Degree Bounds and Disconnectedness Witness for `D`-Regular Graphs -/

section RegularGraphs

/-- On a nonempty finite simple graph `G : SimpleGraph (Fin N)` that is `D`-regular, `D < N`. -/
theorem lt_card_of_isRegularOfDegree {N D : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) : D < N := by
  simpa only [hd (0 : Fin N), Fintype.card_fin] using G.degree_lt_card_verts (0 : Fin N)

/-- Any `D`-regular simple graph on `Fin N` (`[NeZero N]`) with `2 ≤ D` satisfies `3 ≤ N`. -/
theorem three_le_of_isRegularOfDegree {N D : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) (hD : 2 ≤ D) : 3 ≤ N := by
  have hlt := lt_card_of_isRegularOfDegree G hd; omega

private def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.val / 3 = v.val / 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelTwoTrianglesAdj : DecidableRel twoTrianglesGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val / 3 = v.val / 3))

private lemma walk_div_three_eq {u v : Fin 6} (p : twoTrianglesGraph.Walk u v) :
    u.val / 3 = v.val / 3 := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.trans ih

/-- `D`-regularity does not imply connectivity: the disjoint union of two triangles on `Fin 6`
is `2`-regular and disconnected. -/
theorem exists_isRegularOfDegree_not_connected :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 2 ∧ ¬ G.Connected := by
  refine ⟨twoTrianglesGraph, instDecidableRelTwoTrianglesAdj, fun v ↦ ?_, fun hconn ↦ ?_⟩
  · fin_cases v <;> decide
  · obtain ⟨p⟩ := hconn (0 : Fin 6) (3 : Fin 6)
    have hdiv := walk_div_three_eq p; norm_num at hdiv

end RegularGraphs

/-! ### 2. Closed-Form Curvature, Two-Sided Sandwich, and Tightness on `D`-Regular Graphs -/

section RegularSigma

private lemma minRobdLambda_const {N : ℕ} [NeZero N] (μ : ℝ) :
    minRobdLambda (fun _ : Fin N ↦ μ) = robdLambda μ := by
  simp only [minRobdLambda_def, Finset.inf'_const]

private lemma minMuPlusRobdLambda_const {N : ℕ} [NeZero N] (μ : ℝ) :
    minMuPlusRobdLambda (fun _ : Fin N ↦ μ) = μ + robdLambda μ := by
  simp only [minMuPlusRobdLambda_def, Finset.inf'_const]

private lemma maxMuPlusRobdLambda_const {N : ℕ} [NeZero N] (μ : ℝ) :
    maxMuPlusRobdLambda (fun _ : Fin N ↦ μ) = μ + robdLambda μ := by
  simp only [maxMuPlusRobdLambda_def, Finset.sup'_const]

/-- On a `D`-regular graph `G`, the minimum diagonal curvature entry factors as
`2 * β * m * (D + min_i κ_i)` for `0 < β` and `0 < m`. -/
theorem min_diag_eq_two_mul_add_min_kappa {N D : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) (μ : Fin N → ℝ) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ)) =
      2 * β * m *
        ((D : ℝ) + Finset.univ.inf' Finset.univ_nonempty (fun i ↦ acordKappa (μ i) β m)) := by
  have h2βm : 0 < 2 * β * m := by positivity
  have hpt : ∀ i : Fin N, μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ) =
      2 * β * m * ((D : ℝ) + acordKappa (μ i) β m) := fun i ↦ by
    rw [hd.degree_eq i, acordKappa_def]; field_simp [h2βm.ne']; ring
  refine le_antisymm ?_ ((Finset.le_inf'_iff Finset.univ_nonempty _).2 fun i _ ↦ ?_)
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ acordKappa (μ i) β m)
    exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans_eq (by rw [hpt i₀, hi₀])
  · rw [hpt i]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (Finset.inf'_le (fun j ↦ acordKappa (μ j) β m) (Finset.mem_univ i)) _)
      h2βm.le

/-- Exact rationalized closed-form formula for `acordSigma` on any `D`-regular graph when
`∀ i, 0 < μ i`, `0 < β`, and `0 < m`. -/
theorem acordSigma_eq_four_mul_div_of_isRegularOfDegree {N D : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D)
    {μ : Fin N → ℝ} {β m : ℝ} (hμ : ∀ i, 0 < μ i) (hβ : 0 < β) (hm : 0 < m) :
    let κmin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ acordKappa (μ i) β m)
    acordSigma G μ β m =
      4 * β * m *
        (κmin / (1 + ((D : ℝ) + κmin) / 2 +
          Real.sqrt ((1 - ((D : ℝ) + κmin) / 2) ^ 2 + 2 * (D : ℝ)))) := by
  intro κmin
  rw [acordSigma_def, min_diag_eq_two_mul_add_min_kappa G hd μ hβ hm,
    hd.signlessLapSpectralRadius_eq]
  have hκ_pos : 0 < κmin := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦
    acordKappa_pos (hμ i) hβ hm
  set d : ℝ := 4 * β * m
  set u : ℝ := ((D : ℝ) + κmin) / 2
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have ha_eq : 2 * β * m * ((D : ℝ) + κmin) = d * u := by dsimp only [d, u]; ring
  rw [ha_eq, Real.diagQuadMinEig_eq_div (by positivity) (by positivity)]
  have hrad : (d - d * u) ^ 2 + 4 * (-2 * β * m) ^ 2 * (2 * (D : ℝ)) =
      d ^ 2 * ((1 - u) ^ 2 + 2 * (D : ℝ)) := by dsimp only [d]; ring
  have hsqrt : Real.sqrt ((d - d * u) ^ 2 + 4 * (-2 * β * m) ^ 2 * (2 * (D : ℝ))) =
      d * Real.sqrt ((1 - u) ^ 2 + 2 * (D : ℝ)) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd_pos.le]
  have hnum : 2 * (d * u * d - (-2 * β * m) ^ 2 * (2 * (D : ℝ))) = d * (d * κmin) := by
    dsimp only [d, u]; ring
  have hinner_pos : 0 < 1 + u + Real.sqrt ((1 - u) ^ 2 + 2 * (D : ℝ)) := by positivity
  rw [hnum, hsqrt, show d * u + d + d * Real.sqrt ((1 - u) ^ 2 + 2 * (D : ℝ)) =
    d * (1 + u + Real.sqrt ((1 - u) ^ 2 + 2 * (D : ℝ))) by ring]
  dsimp only [d, u]; field_simp [hd_pos.ne', hinner_pos.ne']

/-- Homogeneous upper bound on `acordSigma` for any `D`-regular graph with `1 ≤ D`:
`acordSigma G (fun _ ↦ μ) β m ≤ 2 * (μ + robdLambda μ) / (D + acordKappa μ β m)`. -/
theorem acordSigma_homog_le_of_isRegularOfDegree {N D : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    {μ β m : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) :
    acordSigma G (fun _ ↦ μ) β m ≤
      2 * (μ + robdLambda μ) / ((D : ℝ) + acordKappa μ β m) := by
  rw [acordSigma_eq_of_isRegularOfDegree G hd (fun _ ↦ μ) β m, minMuPlusRobdLambda_const,
    acordKappa_def]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  simpa only [mul_assoc, neg_mul] using Real.diagQuadMinEig_le_two_mul_div (βm := β * m) hD_pos
    (mul_pos hβ hm) (add_pos hμ (robdLambda_pos hμ)).le

/-- Homogeneous lower bound on `acordSigma` for any `D`-regular graph with `2 ≤ D`:
`2 * (μ + robdLambda μ) / (2 * D + acordKappa μ β m) ≤ acordSigma G (fun _ ↦ μ) β m`. -/
theorem le_acordSigma_homog_of_isRegularOfDegree {N D : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) (hD : 2 ≤ D)
    {μ β m : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) :
    2 * (μ + robdLambda μ) / (2 * (D : ℝ) + acordKappa μ β m) ≤
      acordSigma G (fun _ ↦ μ) β m := by
  rw [acordSigma_eq_of_isRegularOfDegree G hd (fun _ ↦ μ) β m, minMuPlusRobdLambda_const,
    acordKappa_def]
  simpa only [mul_assoc, neg_mul] using Real.two_mul_div_le_diagQuadMinEig (βm := β * m)
    (Nat.ofNat_le_cast.2 hD) (mul_pos hβ hm) (add_pos hμ (robdLambda_pos hμ)).le

/-- Combined two-sided homogeneous sandwich for `acordSigma` on `D`-regular graphs (`2 ≤ D`). -/
theorem acordSigma_homog_sandwich_of_isRegularOfDegree {N D : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) (hD : 2 ≤ D)
    {μ β m : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) :
    2 * (μ + robdLambda μ) / (2 * (D : ℝ) + acordKappa μ β m) ≤ acordSigma G (fun _ ↦ μ) β m ∧
      acordSigma G (fun _ ↦ μ) β m ≤ 2 * (μ + robdLambda μ) / ((D : ℝ) + acordKappa μ β m) :=
  ⟨le_acordSigma_homog_of_isRegularOfDegree G hd hD hμ hβ hm,
    acordSigma_homog_le_of_isRegularOfDegree G hd (by omega) hμ hβ hm⟩

/-- Isotropic witness: `√m • 1` satisfies `IsDissimilarityMatrix m m` whenever `0 < m`. -/
theorem isDissimilarityMatrix_sqrt_smul_one (d : ℕ) {m : ℝ} (hm : 0 < m) :
    IsDissimilarityMatrix m m (Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [isDissimilarityMatrix_iff]
  refine ⟨le_rfl, hm, le_rfl, fun i ↦ ?_⟩
  let T := Matrix.toEuclideanLin (Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ))
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hT : T = Real.sqrt m • LinearMap.id := by ext x j; simp [T]
  have hadj : T = LinearMap.adjoint T := (LinearMap.eq_adjoint_iff T T).2 fun x y ↦ by
    simp only [hT, LinearMap.smul_apply, LinearMap.id_coe, id_eq, real_inner_smul_left,
      inner_smul_right]
  have heig : ∀ k : Fin d, (LinearMap.adjoint T ∘ₗ T) (e k) = m • e k := fun k ↦ by
    rw [LinearMap.comp_apply, ← hadj, hT]
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_smul, Real.mul_self_sqrt hm.le]
  have hsq : T.singularValues i ^ 2 = m :=
    T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e (fun _ _ _ ↦ le_rfl) heig i
  have hσ : T.singularValues i = Real.sqrt m := by
    nlinarith [T.singularValues_nonneg i, Real.sq_sqrt hm.le, Real.sqrt_nonneg m]
  rw [show (Matrix.toEuclideanLin (Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ))) = T from rfl,
    hσ]
  exact ⟨le_rfl, le_rfl⟩

private lemma strongConvexOn_half_mul_norm_sq (d : ℕ) (μ : ℝ) :
    StrongConvexOn Set.univ μ (fun y : EuclideanSpace ℝ (Fin d) ↦ (μ / 2) * ‖y‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      inner_smul_right]
    simp only [mul_pow, Real.norm_eq_abs, sq_abs]; obtain rfl := eq_sub_of_add_eq hab; ring
  simp only [smul_eq_mul, hcomb]; linarith

private lemma midpoint_excess_isotropic_quad {N d : ℕ} {E : Type*} [Fintype E]
    {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e) (μ lam β : ℝ) {m : ℝ} (hm : 0 ≤ m)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (AgentSpace N d × EdgeSpace E d)) :
    (1 / 2 : ℝ) * decoupledF (fun _ y ↦ (μ / 2) * ‖y‖ ^ 2) (fun _ ↦ lam) β
        (fun _ ↦ Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ)) src tgt xPrev w +
      (1 / 2 : ℝ) * decoupledF (fun _ y ↦ (μ / 2) * ‖y‖ ^ 2) (fun _ ↦ lam) β
        (fun _ ↦ Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ)) src tgt xPrev 0 -
      decoupledF (fun _ y ↦ (μ / 2) * ‖y‖ ^ 2) (fun _ ↦ lam) β
        (fun _ ↦ Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ)) src tgt xPrev ((1 / 2 : ℝ) • w) =
      (1 / 8 : ℝ) * ((μ + lam) * ∑ i : Fin N, ‖w.fst i‖ ^ 2 +
        2 * β * m * ∑ e : E,
          (‖w.fst (src e) - w.snd e‖ ^ 2 + ‖w.fst (tgt e) - w.snd e‖ ^ 2)) := by
  have hlin : ∀ u : EuclideanSpace ℝ (Fin d),
      (Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u = Real.sqrt m • u :=
    fun u ↦ by ext j; simp
  have hnormA : ∀ u v : EuclideanSpace ℝ (Fin d),
      ‖(Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u -
        (Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v‖ ^ 2 = m * ‖u - v‖ ^ 2 :=
    fun u v ↦ by
      rw [hlin, hlin, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg m),
        mul_pow, Real.sq_sqrt hm]
  simp_rw [decoupledF_eq_sum_edges _ _ _ _ hne xPrev, hnormA]
  have hsw : ∀ i : Fin N, ‖((1 / 2 : ℝ) • w).fst i - xPrev i‖ ^ 2 =
      (1 / 2 : ℝ) * ‖w.fst i - xPrev i‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin d)) - xPrev i‖ ^ 2 -
        (1 / 4 : ℝ) * ‖w.fst i‖ ^ 2 := fun i ↦ by
    have hsplit : ((1 / 2 : ℝ) • w).fst i - xPrev i =
        (1 / 2 : ℝ) • (w.fst i - xPrev i) + (1 / 2 : ℝ) • (0 - xPrev i) := by
      change (1 / 2 : ℝ) • w.fst i - xPrev i = _; module
    rw [hsplit, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right]
    have hsub := norm_sub_sq_real (w.fst i - xPrev i) (0 - xPrev i)
    rw [show (w.fst i - xPrev i) - (0 - xPrev i) = w.fst i by abel] at hsub
    simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]; linarith
  have hfst : ∀ i : Fin N,
      ‖((1 / 2 : ℝ) • w).fst i‖ ^ 2 = (1 / 4 : ℝ) * ‖w.fst i‖ ^ 2 := fun i ↦ by
    change ‖(1 / 2 : ℝ) • w.fst i‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  have hedge : ∀ (ep : E → Fin N) (e : E),
      ‖((1 / 2 : ℝ) • w).fst (ep e) - ((1 / 2 : ℝ) • w).snd e‖ ^ 2 =
        (1 / 4 : ℝ) * ‖w.fst (ep e) - w.snd e‖ ^ 2 := fun ep e ↦ by
    change ‖(1 / 2 : ℝ) • w.fst (ep e) - (1 / 2 : ℝ) • w.snd e‖ ^ 2 = _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  simp only [WithLp.zero_fst, WithLp.zero_snd, PiLp.zero_apply, sub_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    Finset.sum_const_zero, hsw, hfst, hedge src, hedge tgt, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Tightness of `acordSigma` on any `D`-regular graph with `1 ≤ D`: for isotropic quadratic
hitting costs `f_i(y) = (μ / 2) * ‖y‖ ^ 2` and `A_e = √m • 1`, `acordSigma G (fun _ ↦ μ) β m` is
strictly positive, `decoupledF` is `acordSigma G (fun _ ↦ μ) β m`-strongly convex, and no
`σ' > acordSigma G (fun _ ↦ μ) β m` satisfies `StrongConvexOn Set.univ σ' (decoupledF ...)`. -/
theorem acordSigma_tight_on_isRegularOfDegree {N D d : ℕ} [NeZero N] [NeZero d]
    {E : Type*} [Fintype E] {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {src tgt : E → Fin N} (horient : G.IsGraphOrientation src tgt)
    (hd : G.IsRegularOfDegree D) (hD : 1 ≤ D) {μ β m : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 < acordSigma G (fun _ ↦ μ) β m ∧
      StrongConvexOn Set.univ (acordSigma G (fun _ ↦ μ) β m)
        (decoupledF (fun _ y ↦ (μ / 2) * ‖y‖ ^ 2) (fun _ ↦ robdLambda μ) β
          (fun _ ↦ Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ)) src tgt xPrev) ∧
      ∀ ⦃σ' : ℝ⦄, acordSigma G (fun _ ↦ μ) β m < σ' →
        ¬ StrongConvexOn Set.univ σ'
          (decoupledF (fun _ y ↦ (μ / 2) * ‖y‖ ^ 2) (fun _ ↦ robdLambda μ) β
            (fun _ ↦ Real.sqrt m • (1 : Matrix (Fin d) (Fin d) ℝ)) src tgt xPrev) := by
  refine ⟨acordSigma_pos_of_isRegularOfDegree G hd (fun _ ↦ hμ) hβ hm,
    strongConvexOn_decoupledF_acordSigma horient
      (fun _ ↦ strongConvexOn_half_mul_norm_sq d μ) hβ.le
      (fun _ ↦ isDissimilarityMatrix_sqrt_smul_one d hm) xPrev, fun σ' hlt hconv ↦ ?_⟩
  set σ : ℝ := acordSigma G (fun _ ↦ μ) β m
  set lam : ℝ := robdLambda μ
  set a : ℝ := μ + lam + 2 * β * m * (D : ℝ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have hdet : (a - σ) * (4 * β * m - σ) = 8 * β ^ 2 * m ^ 2 * (D : ℝ) := by
    have h := Real.sub_diagQuadMinEig_mul_sub (a := a) (c := -2 * β * m) (d := 4 * β * m)
      (w := 2 * (D : ℝ)) (by positivity)
    have hσ_eq : σ = Real.diagQuadMinEig a (-2 * β * m) (4 * β * m) (2 * (D : ℝ)) := by
      rw [show σ = acordSigma G (fun _ ↦ μ) β m from rfl,
        acordSigma_eq_of_isRegularOfDegree G hd (fun _ ↦ μ) β m, minMuPlusRobdLambda_const]
    rw [← hσ_eq] at h; linear_combination h
  have h2βmD_pos : 0 < 2 * β * m * (D : ℝ) := by positivity
  set γ : ℝ := (a - σ) / (2 * β * m * (D : ℝ))
  let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  let w : WithLp 2 (AgentSpace N d × EdgeSpace E d) :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ v₀), WithLp.toLp 2 (fun _ ↦ γ • v₀))
  have hcardE : 2 * (Fintype.card E : ℝ) = (N : ℝ) * (D : ℝ) := by
    have hend := horient.sum_norm_sq_endpoints_eq_sum_degree_mul (fun _ : Fin N ↦ (1 : ℝ))
    simp only [Real.norm_eq_abs, abs_one, one_pow, mul_one, hd.degree_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hend; linarith
  have hsum_x : ∑ i : Fin N, ‖w.fst i‖ ^ 2 = (N : ℝ) := by simp [w, hv₀]
  have hsum_z : ∑ e : E, ‖w.snd e‖ ^ 2 = (N : ℝ) * ((D : ℝ) / 2) * γ ^ 2 := by
    have hz : ∀ e : E, ‖w.snd e‖ ^ 2 = γ ^ 2 := fun _ ↦ by
      change ‖γ • v₀‖ ^ 2 = γ ^ 2; rw [norm_smul, hv₀, mul_one, Real.norm_eq_abs, sq_abs]
    simp only [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; nlinarith
  have hsum_edge : ∑ e : E, (‖w.fst (src e) - w.snd e‖ ^ 2 + ‖w.fst (tgt e) - w.snd e‖ ^ 2) =
      (N : ℝ) * (D : ℝ) * (1 - γ) ^ 2 := by
    have he : ∀ (ep : E → Fin N) (e : E), ‖w.fst (ep e) - w.snd e‖ ^ 2 = (1 - γ) ^ 2 :=
      fun _ _ ↦ by
        change ‖v₀ - γ • v₀‖ ^ 2 = (1 - γ) ^ 2
        rw [show v₀ - γ • v₀ = (1 - γ) • v₀ by module, norm_smul, hv₀, mul_one,
          Real.norm_eq_abs, sq_abs]
    simp only [he src, he tgt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; nlinarith
  have hnorm_w : ‖w - 0‖ ^ 2 = (N : ℝ) * (1 + ((D : ℝ) / 2) * γ ^ 2) := by
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change (∑ i : Fin N, ‖w.fst i‖ ^ 2) + (∑ e : E, ‖w.snd e‖ ^ 2) = _
    rw [hsum_x, hsum_z]; ring
  have hsc := hconv.2 (mem_univ w) (mem_univ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_zero, add_zero, smul_eq_mul] at hsc
  have hexcess := midpoint_excess_isotropic_quad horient.src_ne_tgt μ lam β hm.le xPrev w
  have hineq : σ' * ((N : ℝ) * (1 + ((D : ℝ) / 2) * γ ^ 2)) ≤
      (N : ℝ) * ((μ + lam) + 2 * β * m * (D : ℝ) * (1 - γ) ^ 2) := by
    rw [hnorm_w] at hsc; rw [hsum_x, hsum_edge] at hexcess; linarith
  have hquad_eq : (μ + lam) + 2 * β * m * (D : ℝ) * (1 - γ) ^ 2 =
      σ * (1 + ((D : ℝ) / 2) * γ ^ 2) := by
    have hγ_mul : 2 * β * m * (D : ℝ) * γ = a - σ := mul_div_cancel₀ _ h2βmD_pos.ne'
    have hγ_sq : (D : ℝ) * (4 * β * m - σ) * γ ^ 2 = 2 * (a - σ) := by
      dsimp only [γ]
      have hsq_ne : (2 * β * m * (D : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 h2βmD_pos.ne'
      calc (D : ℝ) * (4 * β * m - σ) * ((a - σ) / (2 * β * m * (D : ℝ))) ^ 2
          = (D : ℝ) * ((a - σ) * (4 * β * m - σ)) * (a - σ) /
              (2 * β * m * (D : ℝ)) ^ 2 := by ring
        _ = (D : ℝ) * (8 * β ^ 2 * m ^ 2 * (D : ℝ)) * (a - σ) /
              (2 * β * m * (D : ℝ)) ^ 2 := by rw [hdet]
        _ = 2 * (a - σ) := by field_simp [hsq_ne]; ring
    have hexp : (μ + lam) + 2 * β * m * (D : ℝ) * (1 - γ) ^ 2 -
        σ * (1 + ((D : ℝ) / 2) * γ ^ 2) =
        (a - σ) - 2 * (2 * β * m * (D : ℝ) * γ) +
          (1 / 2 : ℝ) * ((D : ℝ) * (4 * β * m - σ) * γ ^ 2) := by dsimp only [a]; ring
    linarith
  rw [hquad_eq, mul_left_comm (N : ℝ) σ] at hineq
  linarith [le_of_mul_le_mul_right hineq
    (by positivity : 0 < (N : ℝ) * (1 + ((D : ℝ) / 2) * γ ^ 2))]

end RegularSigma

/-! ### 3. Tight `Θ(D log(N D^2 T^4))` and `Θ(D log(N D^2 / ε^2))` Scaling of `K_t` -/

section GraphDependenceScaling

/-- Two-sided sandwich for `1 / Real.log (4 * β * l / (4 * β * l - σ))` on any `D`-regular graph
with `2 ≤ D`. -/
theorem inv_log_acord_sandwich {N D : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) (hD : 2 ≤ D)
    {μ β m l : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) :
    let σ := acordSigma G (fun _ ↦ μ) β m
    let κ := acordKappa μ β m
    σ / (4 * β * l) ≤ κ / (2 + κ) ∧
      κ / (2 + κ) < 1 ∧
      (1 / (1 + κ / 2)) * (4 * β * l / σ) ≤
        1 / Real.log (4 * β * l / (4 * β * l - σ)) ∧
      1 / Real.log (4 * β * l / (4 * β * l - σ)) ≤ 4 * β * l / σ := by
  intro σ κ
  have hl : 0 < l := hm.trans_le hml
  have h4βl : 0 < 4 * β * l := by positivity
  have hσ_pos : 0 < σ := acordSigma_pos_of_isRegularOfDegree G hd (fun _ ↦ hμ) hβ hm
  have hκ_pos : 0 < κ := acordKappa_pos hμ hβ hm
  have hσ_le : σ ≤ 2 * (μ + robdLambda μ) / ((D : ℝ) + κ) :=
    acordSigma_homog_le_of_isRegularOfDegree G hd (by omega) hμ hβ hm
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.2 hD
  have h2mu_eq : 2 * (μ + robdLambda μ) = 4 * β * m * κ := by
    dsimp only [κ]; rw [acordKappa_def]
    have h2βm : 2 * β * m ≠ 0 := by positivity
    field_simp [h2βm]; ring
  have hrat_le : σ / (4 * β * l) ≤ κ / (2 + κ) := by
    have hm_le_l : 4 * β * m * κ ≤ 4 * β * l * κ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hml (by positivity)) hκ_pos.le
    have h1 : σ ≤ 4 * β * l * κ / (2 + κ) :=
      (h2mu_eq ▸ hσ_le).trans <| (div_le_div_of_nonneg_right hm_le_l (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    rw [div_le_iff₀ h4βl]
    linarith [show 4 * β * l * κ / (2 + κ) = κ / (2 + κ) * (4 * β * l) by ring]
  have hκ_lt_one : κ / (2 + κ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  set x : ℝ := σ / (4 * β * l)
  have hx_pos : 0 < x := div_pos hσ_pos h4βl
  have h1x_pos : 0 < 1 - x := sub_pos.2 (hrat_le.trans_lt hκ_lt_one)
  have harg_eq : 4 * β * l / (4 * β * l - σ) = 1 / (1 - x) := by
    have hsub : 4 * β * l - σ = 4 * β * l * (1 - x) := by dsimp only [x]; field_simp [h4βl.ne']
    rw [hsub]; field_simp [h4βl.ne', h1x_pos.ne']
  have hlog_ge : x ≤ Real.log (1 / (1 - x)) := by
    have hexp : 1 - x ≤ (-x).exp := by linarith [Real.add_one_le_exp (-x)]
    have hlog := Real.log_le_log h1x_pos hexp
    rw [Real.log_exp] at hlog; rw [one_div, Real.log_inv]; linarith
  have hlog_pos : 0 < Real.log (1 / (1 - x)) := hx_pos.trans_le hlog_ge
  have h2κ : 0 < 2 + κ := by positivity
  have hlog_le : Real.log (1 / (1 - x)) ≤ (1 + κ / 2) * x := by
    have h1x_ge : 2 / (2 + κ) ≤ 1 - x := by
      linarith [show 1 - κ / (2 + κ) = 2 / (2 + κ) by field_simp [h2κ.ne']; ring]
    calc Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos one_pos h1x_pos)
      _ = x / (1 - x) := by field_simp [h1x_pos.ne']; ring
      _ ≤ x / (2 / (2 + κ)) := div_le_div_of_nonneg_left hx_pos.le (by positivity) h1x_ge
      _ = (1 + κ / 2) * x := by field_simp [h2κ.ne']
  have hinv_x : 1 / x = 4 * β * l / σ := by dsimp only [x]; rw [one_div_div]
  refine ⟨hrat_le, hκ_lt_one, ?_, ?_⟩
  · rw [harg_eq]
    have hdiv := one_div_le_one_div_of_le hlog_pos hlog_le
    have hsplit : 1 / ((1 + κ / 2) * x) = (1 / (1 + κ / 2)) * (1 / x) := by
      field_simp [(by positivity : 1 + κ / 2 ≠ 0), hx_pos.ne']
    rwa [hsplit, hinv_x] at hdiv
  · rw [harg_eq, ← hinv_x]; exact one_div_le_one_div_of_le hx_pos hlog_ge

private lemma acordKt_general_weight_nonasymptotic_sandwich {N D : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) (hD : 2 ≤ D)
    {W μ β m l Mf Ms : ℝ} (hW : 0 < W) (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m)
    (hml : m ≤ l) (hB : 0 < Mf + Ms ^ 2 / 2)
    (harg : 1 ≤ W * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) /
      (acordSigma G (fun _ ↦ μ) β m * robdLambda μ) ^ 2) :
    let σ := acordSigma G (fun _ ↦ μ) β m
    let κ := acordKappa μ β m
    let cConst := Real.log (128 * β * l * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) /
      robdLambda μ ^ 2)
    let ktVal := Real.log (W * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) /
        (σ * robdLambda μ) ^ 2) / Real.log (4 * β * l / (4 * β * l - σ))
    ((4 * β * l) / (1 + κ / 2)) * (((D : ℝ) + κ) / (2 * (μ + robdLambda μ))) *
        (Real.log ((N : ℝ) * (((D : ℝ) + κ) / (2 * (μ + robdLambda μ))) ^ 2 * W) + cConst) ≤
      ktVal ∧
    ktVal ≤ (4 * β * l) * ((2 * (D : ℝ) + κ) / (2 * (μ + robdLambda μ))) *
        (Real.log ((N : ℝ) * ((2 * (D : ℝ) + κ) / (2 * (μ + robdLambda μ))) ^ 2 * W) +
          cConst) := by
  intro σ κ cConst ktVal
  have hl : 0 < l := hm.trans_le hml
  have hlam_pos : 0 < robdLambda μ := robdLambda_pos hμ
  have hs_pos : 0 < μ + robdLambda μ := add_pos hμ hlam_pos
  have hκ_pos : 0 < κ := acordKappa_pos hμ hβ hm
  have hσ_pos : 0 < σ := acordSigma_pos_of_isRegularOfDegree G hd (fun _ ↦ hμ) hβ hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨hσ_ge, hσ_le⟩ := acordSigma_homog_sandwich_of_isRegularOfDegree G hd hD hμ hβ hm
  obtain ⟨_, _, hlog_ge, hlog_le⟩ := inv_log_acord_sandwich G hd hD hμ hβ hm hml
  set L_inv : ℝ := ((D : ℝ) + κ) / (2 * (μ + robdLambda μ))
  set U_inv : ℝ := (2 * (D : ℝ) + κ) / (2 * (μ + robdLambda μ))
  set C_num : ℝ := 128 * β * l * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) / robdLambda μ ^ 2
  have hL_pos : 0 < L_inv := by dsimp only [L_inv]; positivity
  have hC_pos : 0 < C_num := by dsimp only [C_num]; positivity
  have hL_le_inv : L_inv ≤ 1 / σ := by
    simpa only [L_inv, one_div_div] using one_div_le_one_div_of_le hσ_pos hσ_le
  have hpos_low : 0 < 2 * (μ + robdLambda μ) / (2 * (D : ℝ) + κ) := by positivity
  have hinv_le_U : 1 / σ ≤ U_inv := by
    simpa only [U_inv, one_div_div] using one_div_le_one_div_of_le hpos_low hσ_ge
  set Arg : ℝ := W * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) /
    (σ * robdLambda μ) ^ 2
  have hArg_eq : Arg = ((N : ℝ) * (1 / σ) ^ 2 * W) * C_num := by
    dsimp only [Arg, C_num]; field_simp [hσ_pos.ne', hlam_pos.ne']
  have hArg_nn : 0 ≤ Real.log Arg := Real.log_nonneg harg
  have hlow_arg_le : ((N : ℝ) * L_inv ^ 2 * W) * C_num ≤ Arg := by
    rw [hArg_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hL_le_inv 2) hN_pos.le)
      hW.le) hC_pos.le
  have hhigh_arg_ge : Arg ≤ ((N : ℝ) * U_inv ^ 2 * W) * C_num := by
    rw [hArg_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_le_U 2) hN_pos.le)
      hW.le) hC_pos.le
  have hA_low_le : Real.log ((N : ℝ) * L_inv ^ 2 * W) + cConst ≤ Real.log Arg := by
    have hp : 0 < (N : ℝ) * L_inv ^ 2 * W := by positivity
    rw [show cConst = Real.log C_num from rfl, ← Real.log_mul hp.ne' hC_pos.ne']
    exact Real.log_le_log (mul_pos hp hC_pos) hlow_arg_le
  have hA_high_ge : Real.log Arg ≤ Real.log ((N : ℝ) * U_inv ^ 2 * W) + cConst := by
    have hU_pos : 0 < U_inv := by dsimp only [U_inv]; positivity
    have hp : 0 < (N : ℝ) * U_inv ^ 2 * W := by positivity
    rw [show cConst = Real.log C_num from rfl, ← Real.log_mul hp.ne' hC_pos.ne']
    exact Real.log_le_log (by linarith) hhigh_arg_ge
  set r_act : ℝ := 1 / Real.log (4 * β * l / (4 * β * l - σ))
  have hr_low : (4 * β * l / (1 + κ / 2)) * L_inv ≤ r_act :=
    (mul_le_mul_of_nonneg_left hL_le_inv (by positivity)).trans
      (by linarith [show (4 * β * l / (1 + κ / 2)) * (1 / σ) =
        (1 / (1 + κ / 2)) * (4 * β * l / σ) by ring])
  have hr_high : r_act ≤ (4 * β * l) * U_inv :=
    hlog_le.trans ((by ring : 4 * β * l / σ = (4 * β * l) * (1 / σ)).trans_le
      (mul_le_mul_of_nonneg_left hinv_le_U (by positivity)))
  have hr_act_nn : 0 ≤ r_act := le_trans (by positivity) hr_low
  rw [show ktVal = r_act * Real.log Arg by dsimp only [ktVal, r_act, Arg]; ring]
  refine ⟨?_, mul_le_mul hr_high hA_high_ge hArg_nn (by positivity)⟩
  by_cases hA_nn : 0 ≤ Real.log ((N : ℝ) * L_inv ^ 2 * W) + cConst
  · exact mul_le_mul hr_low hA_low_le hA_nn hr_act_nn
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hA_nn)).trans
      (mul_nonneg hr_act_nn hArg_nn)

/-- Non-asymptotic two-sided sandwich for `acordKt` on any `D`-regular graph with `2 ≤ D` and
homogeneous strong-convexity parameter `μ`. -/
theorem acordKt_regular_nonasymptotic_sandwich {N D T : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) (hD : 2 ≤ D)
    (hT : 1 ≤ T) {μ β m l Mf Ms : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m)
    (hml : m ≤ l) (hB : 0 < Mf + Ms ^ 2 / 2)
    (harg : 1 ≤ (T : ℝ) ^ 4 * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) /
      (acordSigma G (fun _ ↦ μ) β m * robdLambda μ) ^ 2) :
    let σ := acordSigma G (fun _ ↦ μ) β m
    let κ := acordKappa μ β m
    let cConst := Real.log (128 * β * l * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) /
      robdLambda μ ^ 2)
    ((4 * β * l) / (1 + κ / 2)) * (((D : ℝ) + κ) / (2 * (μ + robdLambda μ))) *
        (Real.log ((N : ℝ) * (((D : ℝ) + κ) / (2 * (μ + robdLambda μ))) ^ 2 * (T : ℝ) ^ 4) +
          cConst) ≤
      acordKt N T (fun _ ↦ μ) β l σ Mf Ms ∧
    acordKt N T (fun _ ↦ μ) β l σ Mf Ms ≤
      (4 * β * l) * ((2 * (D : ℝ) + κ) / (2 * (μ + robdLambda μ))) *
        (Real.log ((N : ℝ) * ((2 * (D : ℝ) + κ) / (2 * (μ + robdLambda μ))) ^ 2 *
          (T : ℝ) ^ 4) + cConst) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) ^ 4 := by
    have : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega)); positivity
  have hkt_eq : acordKt N T (fun _ ↦ μ) β l (acordSigma G (fun _ ↦ μ) β m) Mf Ms =
      Real.log ((T : ℝ) ^ 4 * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) /
          (acordSigma G (fun _ ↦ μ) β m * robdLambda μ) ^ 2) /
        Real.log (4 * β * l / (4 * β * l - acordSigma G (fun _ ↦ μ) β m)) := by
    rw [acordKt_def, maxMuPlusRobdLambda_const, minRobdLambda_const]
  simpa only [← hkt_eq] using
    acordKt_general_weight_nonasymptotic_sandwich G hd hD hT_pos hμ hβ hm hml hB harg

private lemma acordKt_general_weight_theta {μ β m l Mf Ms : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hB : 0 < Mf + Ms ^ 2 / 2) :
    ∃ (c₁ c₂ M₀ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < M₀ ∧
      ∀ (N D : ℕ) [NeZero N] (W : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        G.IsRegularOfDegree D → 2 ≤ D → 0 < W → M₀ ≤ (N : ℝ) * (D : ℝ) ^ 2 * W →
          let σ := acordSigma G (fun _ ↦ μ) β m
          let ktVal := Real.log
              (W * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) /
                (σ * robdLambda μ) ^ 2) /
            Real.log (4 * β * l / (4 * β * l - σ))
          c₁ * ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 * W)) ≤ ktVal ∧
          ktVal ≤ c₂ * ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 * W)) := by
  have hl : 0 < l := hm.trans_le hml
  have hlam_pos : 0 < robdLambda μ := robdLambda_pos hμ
  set s : ℝ := μ + robdLambda μ
  have hs_pos : 0 < s := add_pos hμ hlam_pos
  set κ : ℝ := acordKappa μ β m
  have hκ_pos : 0 < κ := acordKappa_pos hμ hβ hm
  set C_num : ℝ := 128 * β * l * (Mf + Ms ^ 2 / 2) * s / robdLambda μ ^ 2
  have hC_pos : 0 < C_num := by dsimp only [C_num]; positivity
  set a_low : ℝ := Real.log (C_num / (4 * s ^ 2))
  set K_up : ℝ := (2 + κ / 2) / (2 * s)
  have hK_pos : 0 < K_up := by dsimp only [K_up]; positivity
  set a_high : ℝ := |Real.log (K_up ^ 2 * C_num)|
  set c₁ : ℝ := β * l / ((1 + κ / 2) * s)
  set c₂_raw : ℝ := 4 * β * l * K_up * (1 + a_high)
  set M₀ : ℝ := max (Real.exp 1) (Real.exp (-2 * a_low))
  refine ⟨c₁, max c₁ c₂_raw, M₀, by dsimp only [c₁]; positivity, le_max_left _ _,
    lt_max_of_lt_left (Real.exp_pos 1), ?_⟩
  intro N D _ W G _ hd hD hW hM₀ σ ktVal
  set X : ℝ := (N : ℝ) * (D : ℝ) ^ 2 * W
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.2 hD
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  have hlogX_ge_one : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans hM₀)
  have hlogX_low : -2 * a_low ≤ Real.log X := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos (-2 * a_low)) ((le_max_right _ _).trans hM₀)
  have hσ_pos : 0 < σ := acordSigma_pos_of_isRegularOfDegree G hd (fun _ ↦ hμ) hβ hm
  have hσ_le : σ ≤ 2 * s / ((D : ℝ) + κ) :=
    acordSigma_homog_le_of_isRegularOfDegree G hd (by omega) hμ hβ hm
  set L_inv : ℝ := ((D : ℝ) + κ) / (2 * s)
  set U_inv : ℝ := (2 * (D : ℝ) + κ) / (2 * s)
  have hL_ge : (D : ℝ) / (2 * s) ≤ L_inv :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hU_le : U_inv ≤ K_up * (D : ℝ) := by
    dsimp only [U_inv, K_up]
    have hnum : 2 * (D : ℝ) + κ ≤ (2 + κ / 2) * (D : ℝ) := by nlinarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
  have hL_le_inv : L_inv ≤ 1 / σ := by
    simpa only [L_inv, one_div_div] using one_div_le_one_div_of_le hσ_pos hσ_le
  have hlog_low :
      (1 / 2 : ℝ) * Real.log X ≤ Real.log ((N : ℝ) * L_inv ^ 2 * W) + Real.log C_num := by
    have hsq : ((D : ℝ) / (2 * s)) ^ 2 ≤ L_inv ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
    have harg_low : X / (4 * s ^ 2) ≤ (N : ℝ) * L_inv ^ 2 * W :=
      (by dsimp only [X]; field_simp [hs_pos.ne']; ring :
        X / (4 * s ^ 2) = (N : ℝ) * ((D : ℝ) / (2 * s)) ^ 2 * W).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hN_pos.le) hW.le)
    have hlog_le := Real.log_le_log (by positivity) harg_low
    have hsplit : Real.log (X / (4 * s ^ 2)) + Real.log C_num = Real.log X + a_low := by
      dsimp only [a_low]
      rw [← Real.log_mul (by positivity) hC_pos.ne',
        show X / (4 * s ^ 2) * C_num = X * (C_num / (4 * s ^ 2)) by ring,
        Real.log_mul hX_pos.ne' (by positivity)]
    linarith
  have harg : 1 ≤ W * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * s / (σ * robdLambda μ) ^ 2 := by
    have hsq_le : ((D : ℝ) / (2 * s)) ^ 2 ≤ (1 / σ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hL_ge.trans hL_le_inv) 2
    have hrhs : W * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * s / (σ * robdLambda μ) ^ 2 =
        (N : ℝ) * (1 / σ) ^ 2 * W * C_num := by
      dsimp only [C_num]; field_simp [hσ_pos.ne', hlam_pos.ne']
    have hlhs : X * (C_num / (4 * s ^ 2)) = (N : ℝ) * ((D : ℝ) / (2 * s)) ^ 2 * W * C_num := by
      dsimp only [X]; field_simp [hs_pos.ne']; ring
    have hprod_ge : X * (C_num / (4 * s ^ 2)) ≤
        W * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * s / (σ * robdLambda μ) ^ 2 := by
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le hN_pos.le) hW.le) hC_pos.le
    have hlog_nn : 0 ≤ Real.log (X * (C_num / (4 * s ^ 2))) := by
      rw [Real.log_mul hX_pos.ne' (by positivity)]; linarith
    have hexp_le := Real.exp_le_exp.2 hlog_nn
    rw [Real.exp_zero, Real.exp_log (mul_pos hX_pos (by positivity))] at hexp_le
    exact hexp_le.trans hprod_ge
  obtain ⟨hkt_ge, hkt_le⟩ :=
    acordKt_general_weight_nonasymptotic_sandwich G hd hD hW hμ hβ hm hml hB harg
  refine ⟨?_, ?_⟩
  · have hpref_low : 2 * c₁ * (D : ℝ) ≤ ((4 * β * l) / (1 + κ / 2)) * L_inv :=
      (by dsimp only [c₁]; field_simp [hs_pos.ne', (by positivity : 1 + κ / 2 ≠ 0)]; ring :
        2 * c₁ * (D : ℝ) = ((4 * β * l) / (1 + κ / 2)) * ((D : ℝ) / (2 * s))).trans_le
        (mul_le_mul_of_nonneg_left hL_ge (by positivity))
    have hprod := mul_le_mul hpref_low hlog_low (by positivity) (by positivity)
    linarith [show 2 * c₁ * (D : ℝ) * (1 / 2 * Real.log X) = c₁ * ((D : ℝ) * Real.log X) by ring]
  · have hU_pos : 0 < U_inv := by dsimp only [U_inv]; positivity
    have harg_up : (N : ℝ) * U_inv ^ 2 * W ≤ X * K_up ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hU_pos.le hU_le 2) hN_pos.le) hW.le).trans_eq (by dsimp only [X]; ring)
    have hlog_le := Real.log_le_log (by positivity) harg_up
    have hsplit : Real.log (X * K_up ^ 2) + Real.log C_num =
        Real.log X + Real.log (K_up ^ 2 * C_num) := by
      rw [← Real.log_mul (by positivity) hC_pos.ne',
        show X * K_up ^ 2 * C_num = X * (K_up ^ 2 * C_num) by ring,
        Real.log_mul hX_pos.ne' (by positivity)]
    have habs : Real.log (K_up ^ 2 * C_num) ≤ a_high := le_abs_self _
    have ha_nn : 0 ≤ a_high := abs_nonneg _
    have hlog_high : Real.log ((N : ℝ) * U_inv ^ 2 * W) + Real.log C_num ≤
        (1 + a_high) * Real.log X := by nlinarith
    have hpref_up : (4 * β * l) * U_inv ≤ (4 * β * l * K_up) * (D : ℝ) :=
      (mul_le_mul_of_nonneg_left hU_le (by positivity)).trans_eq (by ring)
    have hL_le_U : L_inv ≤ U_inv := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hL_pos : 0 < L_inv := by dsimp only [L_inv]; positivity
    have hle_LU := Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL_pos.le hL_le_U 2) hN_pos.le) hW.le)
    have hprod := mul_le_mul hpref_up hlog_high (by linarith) (by positivity)
    have hraw : ktVal ≤ c₂_raw * ((D : ℝ) * Real.log X) :=
      hkt_le.trans (hprod.trans_eq (by dsimp only [c₂_raw]; ring))
    exact hraw.trans (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂_raw) (by positivity))

/-- Tight `Θ(D log(N D^2 T^4))` scaling of the real-valued inner-iteration budget `acordKt`
across all `D`-regular graphs (`2 ≤ D`, `1 ≤ T`), with constants `c₁, c₂` and threshold `M₀`
independent of `N`, `D`, `T`, and `G`. -/
theorem acordKt_theta_of_isRegularOfDegree {μ β m l Mf Ms : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hB : 0 < Mf + Ms ^ 2 / 2) :
    ∃ (c₁ c₂ : ℝ) (M₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (N D T : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        G.IsRegularOfDegree D → 2 ≤ D → 1 ≤ T → M₀ ≤ N * D ^ 2 * T ^ 4 →
          c₁ * ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 * (T : ℝ) ^ 4)) ≤
            acordKt N T (fun _ ↦ μ) β l (acordSigma G (fun _ ↦ μ) β m) Mf Ms ∧
          acordKt N T (fun _ ↦ μ) β l (acordSigma G (fun _ ↦ μ) β m) Mf Ms ≤
            c₂ * ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 * (T : ℝ) ^ 4)) := by
  obtain ⟨c₁, c₂, M₀_real, hc₁, hc₁₂, _, htheta⟩ :=
    acordKt_general_weight_theta hμ hβ hm hml hB
  refine ⟨c₁, c₂, Nat.ceil M₀_real, hc₁, hc₁₂, fun N D T _ G _ hd hD hT hM₀ ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) ^ 4 := by
    have : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega)); positivity
  have hM₀_le : M₀_real ≤ (N : ℝ) * (D : ℝ) ^ 2 * (T : ℝ) ^ 4 :=
    (Nat.le_ceil M₀_real).trans ((Nat.cast_le.2 hM₀).trans_eq (by push_cast; ring))
  have hkt_eq : acordKt N T (fun _ ↦ μ) β l (acordSigma G (fun _ ↦ μ) β m) Mf Ms =
      Real.log ((T : ℝ) ^ 4 * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) /
          (acordSigma G (fun _ ↦ μ) β m * robdLambda μ) ^ 2) /
        Real.log (4 * β * l / (4 * β * l - acordSigma G (fun _ ↦ μ) β m)) := by
    rw [acordKt_def, maxMuPlusRobdLambda_const, minRobdLambda_const]
  obtain ⟨hl, hu⟩ := htheta N D ((T : ℝ) ^ 4) G hd hD hT_pos hM₀_le
  exact ⟨hkt_eq.symm ▸ hl, hkt_eq.symm ▸ hu⟩

/-- Tight `Θ(D log(N D^2 T^4))` scaling of the integer inner-iteration count `acordKtSteps`
across all `D`-regular graphs (`2 ≤ D`, `1 ≤ T`), with constants `c₁, c₂` and threshold `M₀`
independent of `N`, `D`, `T`, and `G`. -/
theorem acordKtSteps_theta_of_isRegularOfDegree {μ β m l Mf Ms : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hB : 0 < Mf + Ms ^ 2 / 2) :
    ∃ (c₁ c₂ : ℝ) (M₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (N D T : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        G.IsRegularOfDegree D → 2 ≤ D → 1 ≤ T → M₀ ≤ N * D ^ 2 * T ^ 4 →
          c₁ * ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 * (T : ℝ) ^ 4)) ≤
            (acordKtSteps N T (fun _ ↦ μ) β l (acordSigma G (fun _ ↦ μ) β m) Mf Ms : ℝ) ∧
          (acordKtSteps N T (fun _ ↦ μ) β l (acordSigma G (fun _ ↦ μ) β m) Mf Ms : ℝ) ≤
            c₂ * ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 * (T : ℝ) ^ 4)) := by
  obtain ⟨c₁, c₂, M₀, hc₁, hc₁₂, htheta⟩ := acordKt_theta_of_isRegularOfDegree hμ hβ hm hml hB
  refine ⟨c₁, c₂ + 1, max M₀ 3, hc₁, by linarith, fun N D T _ G _ hd hD hT hM₀ ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := htheta N D T G hd hD hT ((le_max_left _ _).trans hM₀)
  set σ : ℝ := acordSigma G (fun _ ↦ μ) β m
  set X : ℝ := (N : ℝ) * (D : ℝ) ^ 2 * (T : ℝ) ^ 4
  have hX_ge : (3 : ℝ) ≤ X :=
    (Nat.cast_le.2 ((le_max_right _ _).trans hM₀)).trans_eq (by dsimp only [X]; push_cast; ring)
  have hlogX_ge_one : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX_ge)
  have hDlog_ge_two : 2 ≤ (D : ℝ) * Real.log X := by
    have hD_ge : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.2 hD; nlinarith
  have hkt_nn : 0 ≤ acordKt N T (fun _ ↦ μ) β l σ Mf Ms := le_trans (by positivity) hlow
  refine ⟨by linarith [one_add_acordKt_le_acordKtSteps N T (fun _ ↦ μ) β l σ Mf Ms], ?_⟩
  rw [acordKtSteps_def, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one hkt_nn]

/-- Real-valued ACORD inner-iteration formula parameterized by target accuracy `ε > 0`
(replacing `(T : ℝ) ^ 4` in `acordKt` by `1 / ε ^ 2`). -/
def acordKtEps (N : ℕ) [NeZero N] (ε : ℝ) (μ : Fin N → ℝ) (β l σ Mf Ms : ℝ) : ℝ :=
  Real.log
      ((1 / ε ^ 2) * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * maxMuPlusRobdLambda μ /
        (σ * minRobdLambda μ) ^ 2) /
    Real.log (4 * β * l / (4 * β * l - σ))

/-- Definitional unfolding of `acordKtEps`. -/
theorem acordKtEps_def (N : ℕ) [NeZero N] (ε : ℝ) (μ : Fin N → ℝ) (β l σ Mf Ms : ℝ) :
    acordKtEps N ε μ β l σ Mf Ms =
      Real.log
          ((1 / ε ^ 2) * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * maxMuPlusRobdLambda μ /
            (σ * minRobdLambda μ) ^ 2) /
        Real.log (4 * β * l / (4 * β * l - σ)) := by rfl

/-- Specializing `acordKtEps` at `ε = 1 / (T : ℝ) ^ 2` recovers `acordKt`. -/
theorem acordKtEps_one_div_sq_eq_acordKt (N T : ℕ) [NeZero N] (μ : Fin N → ℝ)
    (β l σ Mf Ms : ℝ) :
    acordKtEps N (1 / (T : ℝ) ^ 2) μ β l σ Mf Ms = acordKt N T μ β l σ Mf Ms := by
  rw [acordKtEps_def, acordKt_def]
  have hpow : (1 / (1 / (T : ℝ) ^ 2) ^ 2) = (T : ℝ) ^ 4 := by
    simp only [one_div, inv_pow, inv_inv]; ring
  rw [hpow]

/-- Tight `Θ(D log(N D^2 / ε^2))` scaling of `acordKtEps` across all `D`-regular graphs (`2 ≤ D`,
`0 < ε`), extending the `T^4` guarantee to target accuracy `1 / ε^2`. -/
theorem acordKtEps_theta_of_isRegularOfDegree {μ β m l Mf Ms : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hB : 0 < Mf + Ms ^ 2 / 2) :
    ∃ (c₁ c₂ M₀ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < M₀ ∧
      ∀ (N D : ℕ) [NeZero N] (ε : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        G.IsRegularOfDegree D → 2 ≤ D → 0 < ε → M₀ ≤ (N : ℝ) * (D : ℝ) ^ 2 / ε ^ 2 →
          c₁ * ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 / ε ^ 2)) ≤
            acordKtEps N ε (fun _ ↦ μ) β l (acordSigma G (fun _ ↦ μ) β m) Mf Ms ∧
          acordKtEps N ε (fun _ ↦ μ) β l (acordSigma G (fun _ ↦ μ) β m) Mf Ms ≤
            c₂ * ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 / ε ^ 2)) := by
  obtain ⟨c₁, c₂, M₀, hc₁, hc₁₂, hM₀, htheta⟩ := acordKt_general_weight_theta hμ hβ hm hml hB
  refine ⟨c₁, c₂, M₀, hc₁, hc₁₂, hM₀, fun N D _ ε G _ hd hD hε hM₀_le ↦ ?_⟩
  have hdiv_eq : (N : ℝ) * (D : ℝ) ^ 2 * (1 / ε ^ 2) = (N : ℝ) * (D : ℝ) ^ 2 / ε ^ 2 := by ring
  have hkt_eq : acordKtEps N ε (fun _ ↦ μ) β l (acordSigma G (fun _ ↦ μ) β m) Mf Ms =
      Real.log ((1 / ε ^ 2) * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * (μ + robdLambda μ) /
          (acordSigma G (fun _ ↦ μ) β m * robdLambda μ) ^ 2) /
        Real.log (4 * β * l / (4 * β * l - acordSigma G (fun _ ↦ μ) β m)) := by
    rw [acordKtEps_def, maxMuPlusRobdLambda_const, minRobdLambda_const]
  obtain ⟨hl, hu⟩ := htheta N D (1 / ε ^ 2) G hd hD (by positivity) (hdiv_eq.symm ▸ hM₀_le)
  exact ⟨by simpa only [hdiv_eq, ← hkt_eq] using hl, by simpa only [hdiv_eq, ← hkt_eq] using hu⟩

/-- Concrete sparse infinite-family instantiation on `SimpleGraph.cycleGraph N` (`D = 2`,
`3 ≤ N`): `acordKtSteps` scales tightly as `Θ(2 * log(4 N T^4))`. -/
theorem acordKtSteps_theta_cycleGraph {μ β m l Mf Ms : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hB : 0 < Mf + Ms ^ 2 / 2) :
    ∃ (c₁ c₂ : ℝ) (M₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (N T : ℕ) [NeZero N] [DecidableRel (SimpleGraph.cycleGraph N).Adj],
        3 ≤ N → 1 ≤ T → M₀ ≤ 4 * N * T ^ 4 →
          c₁ * (2 * Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4)) ≤
            (acordKtSteps N T (fun _ ↦ μ) β l
              (acordSigma (SimpleGraph.cycleGraph N) (fun _ ↦ μ) β m) Mf Ms : ℝ) ∧
          (acordKtSteps N T (fun _ ↦ μ) β l
            (acordSigma (SimpleGraph.cycleGraph N) (fun _ ↦ μ) β m) Mf Ms : ℝ) ≤
            c₂ * (2 * Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4)) := by
  obtain ⟨c₁, c₂, M₀, hc₁, hc₁₂, htheta⟩ :=
    acordKtSteps_theta_of_isRegularOfDegree hμ hβ hm hml hB
  refine ⟨c₁, c₂, M₀, hc₁, hc₁₂, fun N T _ _ hN hT hM₀ ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hreg : (SimpleGraph.cycleGraph (k + 3)).IsRegularOfDegree 2 := fun v ↦ by
    convert SimpleGraph.cycleGraph_degree_three_le (n := k) (v := v)
  have h := htheta (k + 3) 2 T (SimpleGraph.cycleGraph (k + 3)) hreg le_rfl hT (by linarith)
  have hmul : ((k + 3 : ℕ) : ℝ) * (2 : ℝ) ^ 2 * (T : ℝ) ^ 4 =
      4 * ((k + 3 : ℕ) : ℝ) * (T : ℝ) ^ 4 := by ring
  simpa only [Nat.cast_ofNat, hmul] using h

/-- Concrete dense infinite-family instantiation on `⊤ : SimpleGraph (Fin N)` (`D = N - 1`,
`3 ≤ N`): `acordKtSteps` scales tightly as `Θ((N - 1) log(N (N - 1)^2 T^4))`. -/
theorem acordKtSteps_theta_completeGraph {μ β m l Mf Ms : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hB : 0 < Mf + Ms ^ 2 / 2) :
    ∃ (c₁ c₂ : ℝ) (M₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (N T : ℕ) [NeZero N] [DecidableRel (⊤ : SimpleGraph (Fin N)).Adj],
        3 ≤ N → 1 ≤ T → M₀ ≤ N * (N - 1) ^ 2 * T ^ 4 →
          c₁ * (((N - 1 : ℕ) : ℝ) * Real.log ((N : ℝ) * ((N - 1 : ℕ) : ℝ) ^ 2 * (T : ℝ) ^ 4)) ≤
            (acordKtSteps N T (fun _ ↦ μ) β l
              (acordSigma (⊤ : SimpleGraph (Fin N)) (fun _ ↦ μ) β m) Mf Ms : ℝ) ∧
          (acordKtSteps N T (fun _ ↦ μ) β l
            (acordSigma (⊤ : SimpleGraph (Fin N)) (fun _ ↦ μ) β m) Mf Ms : ℝ) ≤
            c₂ * (((N - 1 : ℕ) : ℝ) *
              Real.log ((N : ℝ) * ((N - 1 : ℕ) : ℝ) ^ 2 * (T : ℝ) ^ 4)) := by
  obtain ⟨c₁, c₂, M₀, hc₁, hc₁₂, htheta⟩ :=
    acordKtSteps_theta_of_isRegularOfDegree hμ hβ hm hml hB
  refine ⟨c₁, c₂, M₀, hc₁, hc₁₂, fun N T _ _ hN hT hM₀ ↦ ?_⟩
  have hreg : (⊤ : SimpleGraph (Fin N)).IsRegularOfDegree (N - 1) := fun v ↦ by
    rw [((⊤ : SimpleGraph (Fin N)).degree_eq_card_sub_one v).2 fun _ h ↦
      (SimpleGraph.top_adj v _).2 h, Fintype.card_fin]
  exact htheta N (N - 1) T (⊤ : SimpleGraph (Fin N)) hreg (by omega) hT hM₀

end GraphDependenceScaling

/-! ### 4. General-Graph Curvature and Reciprocal Scaling Bounds -/

section GeneralGraphScaling

/-- Rationalized general-graph formula for `acordSigma` when `∀ i, 0 < μ i`, `0 < β`, `0 < m`. -/
theorem acordSigma_eq_div_general {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {μ : Fin N → ℝ} {β m : ℝ}
    (hμ : ∀ i, 0 < μ i) (hβ : 0 < β) (hm : 0 < m) :
    let a := Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ))
    let q := G.signlessLapSpectralRadius
    acordSigma G μ β m =
      (1 / 2 : ℝ) *
        ((16 * a * β * m - 16 * (β * m) ^ 2 * q) /
          (a + 4 * β * m + Real.sqrt ((4 * β * m - a) ^ 2 + 16 * β ^ 2 * m ^ 2 * q))) := by
  intro a q
  rw [acordSigma_def]
  have ha_pos : 0 < a := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ by
    have := robdLambda_pos (hμ i)
    have : 0 ≤ 2 * β * m * (G.degree i : ℝ) := by positivity
    linarith [hμ i]
  have hq_nn : 0 ≤ q := G.signlessLapSpectralRadius_nonneg
  rw [Real.diagQuadMinEig_eq_div hq_nn (by positivity),
    show 4 * (-2 * β * m) ^ 2 * q = 16 * β ^ 2 * m ^ 2 * q by ring]
  ring

/-- General-graph rationalized lower bound on `acordSigma` and reciprocal upper bound on
`1 / acordSigma` in terms of `G.minDegree`, `acordKappa μ β m`, and `G.signlessLapSpectralRadius`
whenever `G.signlessLapSpectralRadius / 2 < (G.minDegree : ℝ) + acordKappa μ β m`. -/
theorem acordSigma_general_graph_lower_bound {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {μ β m : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m)
    (hspec : G.signlessLapSpectralRadius / 2 < (G.minDegree : ℝ) + acordKappa μ β m) :
    let Dmin : ℝ := (G.minDegree : ℝ)
    let κ : ℝ := acordKappa μ β m
    let q : ℝ := G.signlessLapSpectralRadius
    let aMin : ℝ := 2 * β * m * (Dmin + κ)
    4 * β * m * ((Dmin + κ - q / 2) / (Dmin + κ + 2)) ≤
        (8 * aMin * β * m - 8 * (β * m) ^ 2 * q) /
          (aMin + 4 * β * m + Real.sqrt ((4 * β * m - aMin) ^ 2 + 16 * β ^ 2 * m ^ 2 * q)) ∧
      (8 * aMin * β * m - 8 * (β * m) ^ 2 * q) /
          (aMin + 4 * β * m + Real.sqrt ((4 * β * m - aMin) ^ 2 + 16 * β ^ 2 * m ^ 2 * q)) ≤
        acordSigma G (fun _ ↦ μ) β m ∧
      1 / acordSigma G (fun _ ↦ μ) β m ≤
        ((Dmin + κ + 2) / 2) / ((μ + robdLambda μ) + β * m * (2 * Dmin - q)) := by
  intro Dmin κ q aMin
  have hκ_pos : 0 < κ := acordKappa_pos hμ hβ hm
  have hq_nn : 0 ≤ q := G.signlessLapSpectralRadius_nonneg
  have hD_nn : 0 ≤ Dmin := Nat.cast_nonneg _
  have haMin_pos : 0 < aMin := by dsimp only [aMin]; positivity
  have h2βm : 2 * β * m ≠ 0 := by positivity
  have haMin_eq : aMin = μ + robdLambda μ + 2 * β * m * Dmin := by
    dsimp only [aMin, κ]; rw [acordKappa_def]; field_simp [h2βm]; ring
  have haMin_le : aMin ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ μ + robdLambda μ + 2 * β * m * (G.degree i : ℝ)) :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).2 fun i _ ↦ by
      rw [haMin_eq]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (G.minDegree_le_degree i)) (by positivity)) _
  have hmono := Real.diagQuadMinEig_mono_left (c := -2 * β * m) (d := 4 * β * m) hq_nn haMin_le
  have hdiv_eq := Real.diagQuadMinEig_eq_div (a := aMin) (c := -2 * β * m) (d := 4 * β * m)
    hq_nn (by positivity)
  rw [show 4 * (-2 * β * m) ^ 2 * q = 16 * β ^ 2 * m ^ 2 * q by ring,
    show 2 * (aMin * (4 * β * m) - (-2 * β * m) ^ 2 * q) =
      8 * aMin * β * m - 8 * (β * m) ^ 2 * q by ring] at hdiv_eq
  have h2 : (8 * aMin * β * m - 8 * (β * m) ^ 2 * q) /
      (aMin + 4 * β * m + Real.sqrt ((4 * β * m - aMin) ^ 2 + 16 * β ^ 2 * m ^ 2 * q)) ≤
      acordSigma G (fun _ ↦ μ) β m := by rw [acordSigma_def]; exact hdiv_eq ▸ hmono
  have hq_lt : 16 * β ^ 2 * m ^ 2 * q ≤ 4 * (4 * β * m) * aMin := by
    dsimp only [aMin]; nlinarith [show 0 < 16 * β ^ 2 * m ^ 2 by positivity]
  have hsqrt_le : Real.sqrt ((4 * β * m - aMin) ^ 2 + 16 * β ^ 2 * m ^ 2 * q) ≤
      aMin + 4 * β * m := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hden_le : aMin + 4 * β * m +
      Real.sqrt ((4 * β * m - aMin) ^ 2 + 16 * β ^ 2 * m ^ 2 * q) ≤
        4 * β * m * (Dmin + κ + 2) := by
    linarith [show 2 * (aMin + 4 * β * m) = 4 * β * m * (Dmin + κ + 2) by dsimp only [aMin]; ring]
  have hnum_simp : 8 * aMin * β * m - 8 * (β * m) ^ 2 * q =
      (4 * β * m) ^ 2 * (Dmin + κ - q / 2) := by dsimp only [aMin]; ring
  have hd2 : Dmin + κ + 2 ≠ 0 := by positivity
  have h1 : 4 * β * m * ((Dmin + κ - q / 2) / (Dmin + κ + 2)) ≤
      (8 * aMin * β * m - 8 * (β * m) ^ 2 * q) /
        (aMin + 4 * β * m + Real.sqrt ((4 * β * m - aMin) ^ 2 + 16 * β ^ 2 * m ^ 2 * q)) := by
    calc 4 * β * m * ((Dmin + κ - q / 2) / (Dmin + κ + 2))
        = (4 * β * m) ^ 2 * (Dmin + κ - q / 2) / (4 * β * m * (Dmin + κ + 2)) := by
            field_simp [(by positivity : 4 * β * m ≠ 0), hd2]
      _ ≤ (4 * β * m) ^ 2 * (Dmin + κ - q / 2) /
            (aMin + 4 * β * m + Real.sqrt ((4 * β * m - aMin) ^ 2 + 16 * β ^ 2 * m ^ 2 * q)) :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (by linarith))
            (by positivity) hden_le
      _ = _ := by rw [← hnum_simp]
  refine ⟨h1, h2, ?_⟩
  have hdiff_pos : 0 < Dmin + κ - q / 2 := by linarith
  have hinv := one_div_le_one_div_of_le
    (by positivity : 0 < 4 * β * m * ((Dmin + κ - q / 2) / (Dmin + κ + 2))) (h1.trans h2)
  refine hinv.trans_eq ?_
  have hden_eq : (μ + robdLambda μ) + β * m * (2 * Dmin - q) =
      2 * β * m * (Dmin + κ - q / 2) := by
    dsimp only [κ]; rw [acordKappa_def]; field_simp [h2βm]; ring
  rw [hden_eq]; field_simp [h2βm, hdiff_pos.ne', hd2]; ring

end GeneralGraphScaling

end Papers.arxiv_2411_08355

end
