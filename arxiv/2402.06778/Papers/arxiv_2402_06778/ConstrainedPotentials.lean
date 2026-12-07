module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06778.ConstrainedEC_DQN

/-!
# Shifted Lagrangian Potential, KKT Uniqueness, and EC-DQN Step-Size Threshold

Establishes the shifted Lagrangian potential `shiftedConstrainedObj` for equality-constrained
distributed optimization, existence and strong-convexity uniqueness of KKT pairs, the constructive
heterogeneous step-size threshold `ecdqnStepBound`, the stacked primal residual `ecdqnPrimalRes`,
and decomposed local KKT step bounds for `arXiv:2402.06778v2` (*Distributed Quasi-Newton Method for
Multi-Agent Optimization*, Ola Shorinwa & Mac Schwager), under standard Lean axioms.

## Main declarations

* **Shifted Lagrangian potential**: `shiftedConstrainedObj`, `shiftedConstrainedObj_def`,
  `shiftedConstrainedObj_eq_of_feasible`, `hasGradientAt_shiftedConstrainedObj`,
  `hasLipschitzGrad_shiftedConstrainedObj`, `convexOn_shiftedConstrainedObj`,
  `strongConvexOn_shiftedConstrainedObj`, `isMinOn_shiftedConstrainedObj_of_kkt`.
* **Step-size threshold & `ℓ₂` coefficients**: `ecdqnCoeffXP`, `ecdqnCoeffVP`,
  `ecdqnStepBound`, `ecdqnStepBound_def`, `ecdqnStepBound_pos`.
* **KKT existence, uniqueness & step decomposition**: `exists_isConstrainedKKT_of_feasible`,
  `existsUnique_constrainedMin_strongConvex`, `kktProjectedInv_starProjection`,
  `norm_agentMeanVec_v_sub_aggAvgGrad_le`, `ecdqnPrimalRes`, `norm_dx_le_decomposed_primalRes`,
  `norm_dx_le_decomposed_of_res`, `norm_dx_le_decomposed`.

## Source correspondence

* `sections/distributed_constrained_optimization.tex` (`arXiv:2402.06778v2`, `L149–154`,
  Theorem 3).

## Formalization notes

See `Papers/arxiv-2402.06778/README.md` (`## Formalization Notes`) for explicit Theorem 3 hypotheses
(full row-rank `A`, uniform `HasSpectralBounds`, and the step-size threshold `ecdqnStepBound`).
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

/-! ### Internal Euclidean & Matrix Helpers -/

section Helpers

private lemma inner_toEuclideanLin_eq' {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (A : Matrix μ κ ℝ) (β : EuclideanSpace ℝ μ)
    (x : EuclideanSpace ℝ κ) : ⟪β, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin β, x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change (A *ᵥ x.ofLp) ⬝ᵥ β.ofLp = x.ofLp ⬝ᵥ (Aᵀ *ᵥ β.ofLp)
  rw [dotProduct_comm _ β.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm]

private lemma toEuclideanLin_mul_apply' {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec _ _ _).symm

private lemma toEuclideanLin_one_apply' {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ).toEuclideanLin x = x :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec _)

private lemma posDef_mul_transpose {κ μ : Type*} [Fintype κ] [Fintype μ]
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) : (A * Aᵀ).PosDef := by
  have hinj : Function.Injective (Matrix.vecMul · A) := by
    simpa only [← Matrix.mulVec_transpose] using hA
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self A hinj

private lemma mul_rightInv_eq_one {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) : A * (Aᵀ * (A * Aᵀ)⁻¹) = 1 := by
  classical
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (A * Aᵀ)
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_mul_transpose hA).isUnit)

private lemma sum_norm_le_sqrt_card_mul_norm {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (u : PiLp 2 fun _ : ι ↦ E) : ∑ i : ι, ‖u i‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖u‖ := by
  have hsq : (∑ i : ι, ‖u i‖) ^ 2 ≤ (Real.sqrt (Fintype.card ι : ℝ) * ‖u‖) ^ 2 := calc
    (∑ i : ι, ‖u i‖) ^ 2 = (∑ _i : ι, (1 : ℝ) * ‖u _i‖) ^ 2 := by simp
    _ ≤ (∑ _i : ι, (1 : ℝ) ^ 2) * (∑ i : ι, ‖u i‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖u i‖)
    _ = (Real.sqrt (Fintype.card ι : ℝ) * ‖u‖) ^ 2 := by
        simp [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma inv_mul_sqrt_eq {x : ℝ} (hx : 0 < x) : x⁻¹ * Real.sqrt x = (Real.sqrt x)⁻¹ := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  field_simp [hx.ne', hsq.ne']; rw [Real.sq_sqrt hx.le]

private lemma norm_toLp_norm_eq {ι E' : Type*} [Fintype ι] [NormedAddCommGroup E']
    (w : PiLp 2 fun _ : ι ↦ E') :
    ‖(WithLp.toLp 2 fun i ↦ ‖w i‖ : PiLp 2 fun _ : ι ↦ ℝ)‖ = ‖w‖ := by
  have h : ‖(WithLp.toLp 2 fun i ↦ ‖w i‖ : PiLp 2 fun _ : ι ↦ ℝ)‖ ^ 2 = ‖w‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2]
  nlinarith only [norm_nonneg (WithLp.toLp 2 fun i ↦ ‖w i‖ : PiLp 2 fun _ : ι ↦ ℝ),
    norm_nonneg w, h]

private lemma norm_piLp_le_of_pointwise_const {ι E₁ E₂ E₃ : Type*} [Fintype ι]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    (z : PiLp 2 fun _ : ι ↦ E₁) (u1 : PiLp 2 fun _ : ι ↦ E₂) (u2 : PiLp 2 fun _ : ι ↦ E₃)
    {c1 c2 c0 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc0 : 0 ≤ c0)
    (hpt : ∀ i, ‖z i‖ ≤ c1 * ‖u1 i‖ + c2 * ‖u2 i‖ + c0) :
    ‖z‖ ≤ c1 * ‖u1‖ + c2 * ‖u2‖ + Real.sqrt (Fintype.card ι : ℝ) * c0 := by
  let n1 : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 fun i ↦ ‖u1 i‖
  let n2 : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 fun i ↦ ‖u2 i‖
  let a0 : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 fun _ ↦ c0
  have hsq : ‖z‖ ^ 2 ≤ ‖c1 • n1 + c2 • n2 + a0‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn : 0 ≤ c1 * ‖u1 i‖ + c2 * ‖u2 i‖ + c0 := by positivity
    rw [show (c1 • n1 + c2 • n2 + a0) i = c1 * ‖u1 i‖ + c2 * ‖u2 i‖ + c0 from rfl]
    simpa only [Real.norm_eq_abs, sq_abs] using
      sq_le_sq' (by linarith only [norm_nonneg (z i), hnn]) (hpt i)
  have ha0 : ‖a0‖ = Real.sqrt (Fintype.card ι : ℝ) * c0 := by
    have h : ‖a0‖ ^ 2 = (Real.sqrt (Fintype.card ι : ℝ) * c0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp [a0, Real.norm_of_nonneg hc0]
    nlinarith only [norm_nonneg a0, mul_nonneg (Real.sqrt_nonneg (Fintype.card ι : ℝ)) hc0, h]
  have hn1 : ‖n1‖ = ‖u1‖ := norm_toLp_norm_eq u1
  have hn2 : ‖n2‖ = ‖u2‖ := norm_toLp_norm_eq u2
  calc ‖z‖ ≤ ‖c1 • n1 + c2 • n2 + a0‖ := le_of_sq_le_sq hsq (norm_nonneg _)
    _ ≤ ‖c1 • n1‖ + ‖c2 • n2‖ + ‖a0‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = c1 * ‖u1‖ + c2 * ‖u2‖ + Real.sqrt (Fintype.card ι : ℝ) * c0 := by
        simp [norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc2, hn1, hn2, ha0]

private lemma continuous_aggSumObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) : Continuous (aggSumObj f) := by
  classical
  have hs : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert j s hj ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert j s, f i x) = f j + fun x ↦ ∑ i ∈ s, f i x := by
        ext x; simp [Finset.sum_insert hj]
      rw [hfun]
      exact (((isSmoothConvexCoercive_iff f g L).mp hf j).2.2.2.continuous).add ih
  have heq : aggSumObj f = fun x ↦ ∑ i ∈ Finset.univ, f i x := by ext x; rw [aggSumObj_def]
  rw [heq]; exact hs Finset.univ

end Helpers

/-! ### 1. Shifted Lagrangian Potential `shiftedConstrainedObj` -/

section ShiftedLagrangian

/-- Shifted Lagrangian potential `Ψ(x) = aggAvgObj f x + |ι|⁻¹ ⟪βStar, A x - b⟫` whose
unconstrained global minimizers coincide with primal-optimal KKT points at multiplier `βStar`. -/
noncomputable def shiftedConstrainedObj {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ)
    (b βStar : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) : ℝ :=
  aggAvgObj f x + (Fintype.card ι : ℝ)⁻¹ * ⟪βStar, A.toEuclideanLin x - b⟫_ℝ

theorem shiftedConstrainedObj_def {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ)
    (b βStar : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) :
    shiftedConstrainedObj f A b βStar x =
      aggAvgObj f x + (Fintype.card ι : ℝ)⁻¹ * ⟪βStar, A.toEuclideanLin x - b⟫_ℝ := (rfl)

theorem shiftedConstrainedObj_eq_of_feasible {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ)
    (b βStar : EuclideanSpace ℝ μ) {x : EuclideanSpace ℝ κ} (hx : A.toEuclideanLin x = b) :
    shiftedConstrainedObj f A b βStar x = aggAvgObj f x := by
  rw [shiftedConstrainedObj_def, hx, sub_self, inner_zero_right, mul_zero, add_zero]

private lemma convexOn_shiftedLinearTerm {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] (A : Matrix μ κ ℝ) (b βStar : EuclideanSpace ℝ μ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ κ ↦
      (Fintype.card ι : ℝ)⁻¹ * ⟪βStar, A.toEuclideanLin x - b⟫_ℝ) := by
  classical
  let ℓ : EuclideanSpace ℝ κ →ₗ[ℝ] ℝ :=
    (Fintype.card ι : ℝ)⁻¹ • (innerSL ℝ (Aᵀ.toEuclideanLin βStar)).toLinearMap
  have heq : (fun x : EuclideanSpace ℝ κ ↦
      (Fintype.card ι : ℝ)⁻¹ * ⟪βStar, A.toEuclideanLin x - b⟫_ℝ) =
      fun x ↦ ℓ x + (-(Fintype.card ι : ℝ)⁻¹ * ⟪βStar, b⟫_ℝ) := by
    ext x; change _ = (Fintype.card ι : ℝ)⁻¹ * ⟪Aᵀ.toEuclideanLin βStar, x⟫_ℝ + _
    rw [inner_sub_right, inner_toEuclideanLin_eq']; ring
  rw [heq]; exact (ℓ.convexOn convex_univ).add (convexOn_const _ convex_univ)

theorem hasGradientAt_shiftedConstrainedObj {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (A : Matrix μ κ ℝ) (b βStar : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) :
    HasGradientAt (shiftedConstrainedObj f A b βStar)
      (aggAvgGrad g x + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar) x := by
  have hlag := hasGradientAt_constrainedLagrangian hf A b βStar x
  rw [hasGradientAt_iff_hasFDerivAt] at hlag ⊢
  have heq : shiftedConstrainedObj f A b βStar =
      (Fintype.card ι : ℝ)⁻¹ • constrainedLagrangian f A b βStar := by
    ext y; rw [shiftedConstrainedObj_def]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [constrainedLagrangian_def, aggAvgObj_def, aggSumObj_def]; ring
  rw [heq]; convert hlag.const_smul (Fintype.card ι : ℝ)⁻¹ using 1; ext v
  change ⟪aggAvgGrad g x + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar, v⟫_ℝ =
    (Fintype.card ι : ℝ)⁻¹ * ⟪(∑ i : ι, g i x) + Aᵀ.toEuclideanLin βStar, v⟫_ℝ
  rw [aggAvgGrad_def, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]; ring

theorem hasLipschitzGrad_shiftedConstrainedObj {ι κ μ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hL : ∀ i, L i ≤ Lmax) (A : Matrix μ κ ℝ) (b βStar : EuclideanSpace ℝ μ) :
    TauCeti.HasLipschitzGrad Lmax (shiftedConstrainedObj f A b βStar)
      (fun x ↦ aggAvgGrad g x + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar) := by
  have hfg := fun i ↦ ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.2
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hLmax, fun x ↦ hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_shiftedConstrainedObj hfg A b βStar x), fun x y ↦ ?_⟩
  simpa only [add_sub_add_right_eq_sub] using
    (hasLipschitzGrad_aggAvgObj hf hLmax hL).lipschitz x y

theorem convexOn_shiftedConstrainedObj {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] {f : ι → EuclideanSpace ℝ κ → ℝ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ι → ℝ}
    (hf : IsSmoothConvexCoercive f g L) (A : Matrix μ κ ℝ) (b βStar : EuclideanSpace ℝ μ) :
    ConvexOn ℝ Set.univ (shiftedConstrainedObj f A b βStar) :=
  (convexOn_aggAvgObj hf).add (convexOn_shiftedLinearTerm A b βStar)

theorem strongConvexOn_shiftedConstrainedObj {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] {f : ι → EuclideanSpace ℝ κ → ℝ} {m : ℝ}
    (hStrong : StrongConvexOn Set.univ m (aggAvgObj f))
    (A : Matrix μ κ ℝ) (b βStar : EuclideanSpace ℝ μ) :
    StrongConvexOn Set.univ m (shiftedConstrainedObj f A b βStar) := by
  rw [strongConvexOn_iff_convex] at hStrong ⊢
  have heq : (fun x : EuclideanSpace ℝ κ ↦
      shiftedConstrainedObj f A b βStar x - m / 2 * ‖x‖ ^ 2) =
      (fun x ↦ aggAvgObj f x - m / 2 * ‖x‖ ^ 2) +
        (fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ⟪βStar, A.toEuclideanLin x - b⟫_ℝ) := by
    ext x; rw [shiftedConstrainedObj_def]; simp only [Pi.add_apply]; ring
  rw [heq]; exact hStrong.add (convexOn_shiftedLinearTerm A b βStar)

theorem isMinOn_shiftedConstrainedObj_of_kkt {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {xStar : EuclideanSpace ℝ κ} {βStar : EuclideanSpace ℝ μ}
    (hkkt : IsConstrainedKKT g A b xStar βStar) :
    IsMinOn (shiftedConstrainedObj f A b βStar) Set.univ xStar := by
  have hfg := fun i ↦ ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.2
  have hgrad0 : aggAvgGrad g xStar + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar = 0 := by
    rw [aggAvgGrad_def, ← smul_add, ((isConstrainedKKT_iff ..).mp hkkt).1, smul_zero]
  intro y _
  have htan := (convexOn_shiftedConstrainedObj hf A b βStar).add_inner_le_of_hasFDerivAt
    (g := fun x ↦ aggAvgGrad g x + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar)
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_shiftedConstrainedObj hfg A b βStar xStar)) y
  rw [hgrad0, inner_zero_left, add_zero] at htan
  exact htan

end ShiftedLagrangian

/-! ### 2. Step-Size Threshold and Decoupled `ℓ₂` Coefficients -/

section StepSizeThresholds

/-- Decoupled `X` coefficient in the cumulative `ℓ₂` EC-DQN disagreement bound under
heterogeneous bounded step-size schedules. -/
noncomputable def ecdqnCoeffXP (lam Lmax μB Cp : ℝ) : ℝ :=
  let bxv := 2 * lam * μB⁻¹ / (1 - lam); let bxp := 2 * lam * Cp / (1 - lam)
  let bvp := 2 * lam * Lmax * Cp / (1 - lam)
  2 * (bxp + bxv * bvp)

theorem ecdqnCoeffXP_def (lam Lmax μB Cp : ℝ) :
    ecdqnCoeffXP lam Lmax μB Cp = 2 * (2 * lam * Cp / (1 - lam) +
      (2 * lam * μB⁻¹ / (1 - lam)) * (2 * lam * Lmax * Cp / (1 - lam))) :=
  (rfl)

/-- Decoupled `V` coefficient in the cumulative `ℓ₂` EC-DQN disagreement bound under
heterogeneous bounded step-size schedules. -/
noncomputable def ecdqnCoeffVP (lam Lmax μB Cp : ℝ) : ℝ :=
  let bvx := 2 * lam * Lmax * (2 + lam) / (1 - lam)
  let bvp := 2 * lam * Lmax * Cp / (1 - lam)
  bvx * ecdqnCoeffXP lam Lmax μB Cp + bvp

theorem ecdqnCoeffVP_def (lam Lmax μB Cp : ℝ) :
    ecdqnCoeffVP lam Lmax μB Cp =
      (2 * lam * Lmax * (2 + lam) / (1 - lam)) * ecdqnCoeffXP lam Lmax μB Cp +
        2 * lam * Lmax * Cp / (1 - lam) := (rfl)

theorem ecdqnCoeffXP_eq_mul_one (lam Lmax μB Cp : ℝ) :
    ecdqnCoeffXP lam Lmax μB Cp = Cp * ecdqnCoeffXP lam Lmax μB 1 := by
  dsimp only [ecdqnCoeffXP]; ring

theorem ecdqnCoeffVP_eq_mul_one (lam Lmax μB Cp : ℝ) :
    ecdqnCoeffVP lam Lmax μB Cp = Cp * ecdqnCoeffVP lam Lmax μB 1 := by
  dsimp only [ecdqnCoeffVP, ecdqnCoeffXP]; ring

theorem ecdqnCoeffXP_nonneg {lam Lmax μB Cp : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hLmax : 0 ≤ Lmax) (hμ : 0 < μB) (hCp : 0 ≤ Cp) :
    0 ≤ ecdqnCoeffXP lam Lmax μB Cp := by
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1; dsimp only [ecdqnCoeffXP]; positivity

theorem ecdqnCoeffVP_nonneg {lam Lmax μB Cp : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hLmax : 0 ≤ Lmax) (hμ : 0 < μB) (hCp : 0 ≤ Cp) :
    0 ≤ ecdqnCoeffVP lam Lmax μB Cp := by
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
  have hxp := ecdqnCoeffXP_nonneg hlam0 hlam1 hLmax hμ hCp
  dsimp only [ecdqnCoeffVP]; positivity

/-- Explicit positive step-size threshold guaranteeing global convergence of EC-DQN from
arbitrary (possibly infeasible) initialization on general smooth convex coercive objectives under
heterogeneous bounded step-size schedules `IsBoundedStepSchedule α αmax rα` (`Theorem 3`). -/
noncomputable def ecdqnStepBound (lam Lmax μB γB rα : ℝ) (N : ℕ) : ℝ :=
  let Cx := μB⁻¹ * Lmax; let Cp := μB⁻¹ * Real.sqrt (N : ℝ)
  let mxp := ecdqnCoeffXP lam Lmax μB Cp; let mvp := ecdqnCoeffVP lam Lmax μB Cp
  let dP := Cp + μB⁻¹ * mvp + Cx * mxp
  let qCoeff := (μB⁻¹ / Real.sqrt (N : ℝ)) * (mvp + Lmax * mxp) +
    (3 * Lmax / (2 * (N : ℝ))) * dP ^ 2
  min 1 (min ((1 - lam) / (2 * (lam * (lam + 2 * rα) + 1)))
    (min ((1 - lam) / (2 * (lam * Lmax * μB⁻¹ + 1)))
      (min (1 / (Cx + 1))
        (min ((1 - lam) ^ 2 / (8 * lam ^ 2 * Lmax * (2 + lam) * μB⁻¹ + 1))
          (γB⁻¹ / (2 * rα * (qCoeff + 1)))))))

theorem ecdqnStepBound_def (lam Lmax μB γB rα : ℝ) (N : ℕ) :
    ecdqnStepBound lam Lmax μB γB rα N =
      let Cx := μB⁻¹ * Lmax; let Cp := μB⁻¹ * Real.sqrt (N : ℝ)
      let mxp := ecdqnCoeffXP lam Lmax μB Cp; let mvp := ecdqnCoeffVP lam Lmax μB Cp
      let dP := Cp + μB⁻¹ * mvp + Cx * mxp
      let qCoeff := (μB⁻¹ / Real.sqrt (N : ℝ)) * (mvp + Lmax * mxp) +
        (3 * Lmax / (2 * (N : ℝ))) * dP ^ 2
      min 1 (min ((1 - lam) / (2 * (lam * (lam + 2 * rα) + 1)))
        (min ((1 - lam) / (2 * (lam * Lmax * μB⁻¹ + 1)))
          (min (1 / (Cx + 1))
            (min ((1 - lam) ^ 2 / (8 * lam ^ 2 * Lmax * (2 + lam) * μB⁻¹ + 1))
              (γB⁻¹ / (2 * rα * (qCoeff + 1))))))) := (rfl)

theorem ecdqnStepBound_pos {lam Lmax μB γB rα : ℝ} {N : ℕ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hLmax : 0 < Lmax) (hμ : 0 < μB) (hγ : 0 < γB)
    (hrα : 0 < rα) (hN : 0 < N) : 0 < ecdqnStepBound lam Lmax μB γB rα N := by
  rw [ecdqnStepBound_def]
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hCp0 : (0 : ℝ) ≤ μB⁻¹ * Real.sqrt N := by positivity
  have hmxp := ecdqnCoeffXP_nonneg hlam0 hlam1 hLmax.le hμ hCp0
  have hmvp := ecdqnCoeffVP_nonneg hlam0 hlam1 hLmax.le hμ hCp0
  refine lt_min zero_lt_one (lt_min (div_pos h1 (by positivity))
    (lt_min (div_pos h1 (by positivity)) (lt_min (div_pos zero_lt_one (by positivity))
      (lt_min (div_pos (sq_pos_of_pos h1) (by positivity))
        (div_pos (inv_pos.mpr hγ) (by positivity))))))

end StepSizeThresholds

/-! ### 3. KKT Existence, Uniqueness, and Step-Direction Decompositions -/

section KKTAndDecomposition

/-- Existence of a constrained KKT pair `(xStar, βStar)` whenever the equality constraint set
`{x | A x = b}` is nonempty and `A` has full row rank. -/
theorem exists_isConstrainedKKT_of_feasible {ι κ μ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) {b : EuclideanSpace ℝ μ}
    (hfeas : ∃ x₀ : EuclideanSpace ℝ κ, A.toEuclideanLin x₀ = b) :
    ∃ xStar : EuclideanSpace ℝ κ, ∃ βStar : EuclideanSpace ℝ μ,
      IsConstrainedKKT g A b xStar βStar := by
  have hS_closed : IsClosed {x : EuclideanSpace ℝ κ | A.toEuclideanLin x = b} :=
    isClosed_eq A.toEuclideanLin.toContinuousLinearMap.continuous continuous_const
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_of_continuous_coercive
    (S := {x : EuclideanSpace ℝ κ | A.toEuclideanLin x = b}) hfeas hS_closed
    (continuous_aggSumObj hf) (tendsto_aggSumObj_cobounded hf)
  obtain ⟨βStar, hkkt, _⟩ := existsUnique_isConstrainedKKT_of_isMinOn
    (fun i ↦ ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.2) hA hxStar hmin
  exact ⟨xStar, βStar, hkkt⟩

/-- Existence and uniqueness of the global constrained KKT pair `(xStar, βStar)` whenever
`aggAvgObj f` is `m`-strongly convex (`0 < m`) and `A` has full row rank. -/
theorem existsUnique_constrainedMin_strongConvex {ι κ μ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {m : ℝ} (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m (aggAvgObj f))
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) (b : EuclideanSpace ℝ μ) :
    ∃ xStar : EuclideanSpace ℝ κ, ∃ βStar : EuclideanSpace ℝ μ,
      IsConstrainedKKT g A b xStar βStar ∧
        ∀ x' : EuclideanSpace ℝ κ, ∀ β' : EuclideanSpace ℝ μ,
          IsConstrainedKKT g A b x' β' → x' = xStar ∧ β' = βStar := by
  have hx₀ : A.toEuclideanLin ((Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin b) = b := by
    rw [← toEuclideanLin_mul_apply', mul_rightInv_eq_one hA, toEuclideanLin_one_apply']
  obtain ⟨xStar, βStar, hkkt⟩ := exists_isConstrainedKKT_of_feasible hf hA ⟨_, hx₀⟩
  refine ⟨xStar, βStar, hkkt, fun x' β' hkkt' ↦ ?_⟩
  have hx1 := ((isConstrainedKKT_iff ..).mp hkkt).2
  have hx2 := ((isConstrainedKKT_iff ..).mp hkkt').2
  have h1 := (strongConvexOn_shiftedConstrainedObj hStrong A b βStar)
    |>.half_mul_norm_sub_sq_le_of_isMin (isMinOn_shiftedConstrainedObj_of_kkt hf hkkt) x'
  have h2 := (strongConvexOn_shiftedConstrainedObj hStrong A b β')
    |>.half_mul_norm_sub_sq_le_of_isMin (isMinOn_shiftedConstrainedObj_of_kkt hf hkkt') xStar
  rw [shiftedConstrainedObj_eq_of_feasible f A b βStar hx2,
    shiftedConstrainedObj_eq_of_feasible f A b βStar hx1] at h1
  rw [shiftedConstrainedObj_eq_of_feasible f A b β' hx1,
    shiftedConstrainedObj_eq_of_feasible f A b β' hx2, norm_sub_rev] at h2
  have hmsq : m * ‖x' - xStar‖ ^ 2 ≤ 0 := by linarith only [h1, h2]
  have hx_eq : x' = xStar := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hmsq hm) (sq_nonneg _))))
  rw [hx_eq] at hkkt'
  have hfg := fun i ↦ ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.2
  have hmin := (isConstrainedKKT_implies_isMinOn
    (fun i ↦ ((isSmoothConvexCoercive_iff f g L).mp hf i).1) hfg hkkt).2
  exact ⟨hx_eq, (existsUnique_isConstrainedKKT_of_isMinOn hfg hA hx1 hmin).unique hkkt' hkkt⟩

theorem norm_agentMeanVec_v_sub_aggAvgGrad_le {ι κ μ : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) (k : ℕ) :
    ‖agentMeanVec (v k) - aggAvgGrad g (agentMeanVec (x k))‖ ≤
      (Lmax / Real.sqrt (Fintype.card ι : ℝ)) * ‖agentDisagreement (x k)‖ := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [ecdqn_agentMeanVec_v_eq hW hseq k, agentMeanVec_def, aggAvgGrad_def, jointGrad_def]
  simp only [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hcard.le)]
  have hsqrt : 0 < Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hcard
  have hpt : ∀ i : ι, ‖g i (x k i) - g i (agentMeanVec (x k))‖ ≤
      Lmax * ‖agentDisagreement (x k) i‖ := fun i ↦ by
    have hli := ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.2.lipschitz
      (x k i) (agentMeanVec (x k))
    rw [← agentDisagreement_apply (x k) i] at hli
    exact hli.trans (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _))
  have hsum_bd : ∑ i : ι, ‖g i (x k i) - g i (agentMeanVec (x k))‖ ≤
      Lmax * Real.sqrt (Fintype.card ι : ℝ) * ‖agentDisagreement (x k)‖ := calc
    _ ≤ ∑ i : ι, Lmax * ‖agentDisagreement (x k) i‖ := Finset.sum_le_sum fun i _ ↦ hpt i
    _ = Lmax * ∑ i : ι, ‖agentDisagreement (x k) i‖ := (Finset.mul_sum ..).symm
    _ ≤ Lmax * (Real.sqrt (Fintype.card ι : ℝ) * ‖agentDisagreement (x k)‖) :=
        mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_card_mul_norm _) hLmax
    _ = Lmax * Real.sqrt (Fintype.card ι : ℝ) * ‖agentDisagreement (x k)‖ := by ring
  have hsum : ‖∑ i : ι, (g i (x k i) - g i (agentMeanVec (x k)))‖ ≤
      Lmax * Real.sqrt (Fintype.card ι : ℝ) * ‖agentDisagreement (x k)‖ :=
    (norm_sum_le _ _).trans hsum_bd
  have hsq : Real.sqrt (Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hcard.le
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)).trans_eq
    (by field_simp [hcard.ne', hsqrt.ne']; rw [hsq, mul_comm Lmax])

theorem kktProjectedInv_starProjection {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {B : Matrix κ κ ℝ} {μB γB : ℝ}
    (hB : HasSpectralBounds B μB γB) {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    (u : EuclideanSpace ℝ κ) :
    (kktProjectedInv B A).toEuclideanLin ((LinearMap.ker A.toEuclideanLin).starProjection u) =
      (kktProjectedInv B A).toEuclideanLin u := by
  let K := LinearMap.ker A.toEuclideanLin
  have hproj0 : K.starProjection (u - K.starProjection u) = 0 := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem u),
      sub_self]
  obtain ⟨β, hβ⟩ := (kerProjector_starProjection_eq_zero_iff A (u - K.starProjection u)).mp hproj0
  have hker := congrArg (kktProjectedInv B A).toEuclideanLin
    (show u - K.starProjection u = Aᵀ.toEuclideanLin (-β) by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left hβ)
  rw [map_sub, toEuclideanLin_kktProjectedInv_transpose hB hA (-β), sub_eq_zero] at hker
  exact hker.symm

private lemma norm_kktProjectedInv_v_le {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {b : EuclideanSpace ℝ μ} {x v dx d : ℕ → AgentState ι κ}
    {β : ℕ → ι → EuclideanSpace ℝ μ} {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) {k : ℕ}
    {μB γB : ℝ} (hB : ∀ i, HasSpectralBounds (B k i) μB γB) (i : ι) :
    ‖(kktProjectedInv (B k i) A).toEuclideanLin (v k i)‖ ≤
      μB⁻¹ * ‖agentDisagreement (v k) i‖ +
        μB⁻¹ * (Lmax / Real.sqrt (Fintype.card ι : ℝ)) * ‖agentDisagreement (x k)‖ +
        μB⁻¹ * ‖(LinearMap.ker A.toEuclideanLin).starProjection
          (aggAvgGrad g (agentMeanVec (x k)))‖ := by
  have hμnn : 0 ≤ μB⁻¹ := inv_nonneg.mpr ((hasSpectralBounds_iff _ _ _).mp (hB i)).2.1.le
  rw [show v k i = agentDisagreement (v k) i +
    (agentMeanVec (v k) - aggAvgGrad g (agentMeanVec (x k))) + aggAvgGrad g (agentMeanVec (x k))
    by rw [agentDisagreement_apply]; abel, map_add, map_add,
    ← kktProjectedInv_starProjection (hB i) hA (aggAvgGrad g (agentMeanVec (x k)))]
  have h1 := norm_kktProjectedInv_le (hB i) hA (agentDisagreement (v k) i)
  have h2 := (norm_kktProjectedInv_le (hB i) hA _).trans
    (mul_le_mul_of_nonneg_left (norm_agentMeanVec_v_sub_aggAvgGrad_le hW hf hLmax hL hseq k) hμnn)
  have h3 := norm_kktProjectedInv_le (hB i) hA
    ((LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g (agentMeanVec (x k))))
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (by linarith only [h1, h2, h3])

theorem norm_dx_le_decomposed_of_res {ι κ μ : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {b : EuclideanSpace ℝ μ} {x v dx d : ℕ → AgentState ι κ}
    {β : ℕ → ι → EuclideanSpace ℝ μ} {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) {k : ℕ}
    {μB γB Cx_res Cr_res : ℝ} (hB : ∀ i, HasSpectralBounds (B k i) μB γB)
    (hCx_res : 0 ≤ Cx_res) (hCr_res : 0 ≤ Cr_res)
    (hres_pt : ∀ i, ‖(kktLiftInv (B k i) A).toEuclideanLin (A.toEuclideanLin (x k i) - b)‖ ≤
      Cx_res * ‖agentDisagreement (x k) i‖ + Cr_res) :
    ‖dx k‖ ≤ μB⁻¹ * ‖agentDisagreement (v k)‖ +
      (μB⁻¹ * Lmax + Cx_res) * ‖agentDisagreement (x k)‖ +
      (μB⁻¹ * Real.sqrt (Fintype.card ι : ℝ)) *
        ‖(LinearMap.ker A.toEuclideanLin).starProjection
          (aggAvgGrad g (agentMeanVec (x k)))‖ +
      Real.sqrt (Fintype.card ι : ℝ) * Cr_res := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμnn : 0 ≤ μB⁻¹ := inv_nonneg.mpr ((hasSpectralBounds_iff _ _ _).mp (hB i₀)).2.1.le
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hpt : ∀ i, ‖dx k i‖ ≤ μB⁻¹ * ‖agentDisagreement (v k) i‖ +
      Cx_res * ‖agentDisagreement (x k) i‖ +
      (μB⁻¹ * (Lmax / Real.sqrt (Fintype.card ι : ℝ)) * ‖agentDisagreement (x k)‖ +
        μB⁻¹ * ‖(LinearMap.ker A.toEuclideanLin).starProjection
          (aggAvgGrad g (agentMeanVec (x k)))‖ + Cr_res) := fun i ↦ by
    rw [ecdqn_dx_eq_sub_kktProjectedInv hseq (hB i) hA, sub_eq_add_neg]
    have h1 := norm_kktProjectedInv_v_le hW hf hLmax hL hA hseq hB i
    have h2 := hres_pt i; rw [← norm_neg] at h1 h2
    exact (norm_add_le _ _).trans (by linarith only [h1, h2])
  exact (norm_piLp_le_of_pointwise_const (dx k) (agentDisagreement (v k))
    (agentDisagreement (x k)) hμnn hCx_res (by positivity) hpt).trans_eq
    (by field_simp [hsqrt_pos.ne']; ring)

theorem norm_dx_le_decomposed {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {b : EuclideanSpace ℝ μ} {x v dx d : ℕ → AgentState ι κ}
    {β : ℕ → ι → EuclideanSpace ℝ μ} {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) {k : ℕ}
    {μB γB : ℝ} (hB : ∀ i, HasSpectralBounds (B k i) μB γB) :
    ‖dx k‖ ≤ μB⁻¹ * ‖agentDisagreement (v k)‖ +
      (μB⁻¹ * Lmax + kktLiftConstant A μB γB * ‖A.toEuclideanLin.toContinuousLinearMap‖) *
        ‖agentDisagreement (x k)‖ +
      (μB⁻¹ * Real.sqrt (Fintype.card ι : ℝ)) *
        ‖(LinearMap.ker A.toEuclideanLin).starProjection
          (aggAvgGrad g (agentMeanVec (x k)))‖ +
      (kktLiftConstant A μB γB * Real.sqrt (Fintype.card ι : ℝ)) *
        ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖ := by
  have hKnn := kktLiftConstant_nonneg A μB γB
  have hpt : ∀ i, ‖(kktLiftInv (B k i) A).toEuclideanLin (A.toEuclideanLin (x k i) - b)‖ ≤
      (kktLiftConstant A μB γB * ‖A.toEuclideanLin.toContinuousLinearMap‖) *
        ‖agentDisagreement (x k) i‖ +
      kktLiftConstant A μB γB * ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖ := fun i ↦ by
    have hres : ‖A.toEuclideanLin (x k i) - b‖ ≤ ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖ +
        ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖agentDisagreement (x k) i‖ := by
      rw [show A.toEuclideanLin (x k i) - b = (A.toEuclideanLin (agentMeanVec (x k)) - b) +
        A.toEuclideanLin (agentDisagreement (x k) i) by
          rw [agentDisagreement_apply, map_sub]; abel]
      exact (norm_add_le _ _).trans
        (add_le_add le_rfl (A.toEuclideanLin.toContinuousLinearMap.le_opNorm _))
    exact (norm_kktLiftInv_le (hB i) hA _).trans
      ((mul_le_mul_of_nonneg_left hres hKnn).trans_eq (by ring))
  simpa only [mul_assoc, mul_left_comm] using
    norm_dx_le_decomposed_of_res hW hf hLmax hL hA hseq hB (by positivity) (by positivity) hpt

/-- Stacked multi-agent primal feasibility residual `(A x_i - b)_{i ∈ ι}` in `AgentState ι μ`. -/
noncomputable def ecdqnPrimalRes {ι κ μ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ) (x : AgentState ι κ) : AgentState ι μ :=
  WithLp.toLp 2 fun i ↦ A.toEuclideanLin (x i) - b

theorem ecdqnPrimalRes_def {ι κ μ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ) (x : AgentState ι κ) :
    ecdqnPrimalRes A b x = WithLp.toLp 2 fun i ↦ A.toEuclideanLin (x i) - b := (rfl)

theorem ecdqnPrimalRes_apply {ι κ μ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ) (x : AgentState ι κ) (i : ι) :
    ecdqnPrimalRes A b x i = A.toEuclideanLin (x i) - b := (rfl)

theorem agentMeanVec_ecdqnPrimalRes {ι κ μ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (x : AgentState ι κ) :
    agentMeanVec (ecdqnPrimalRes A b x) = A.toEuclideanLin (agentMeanVec x) - b := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [agentMeanVec_def, agentMeanVec_def, map_smul, map_sum]
  simp only [ecdqnPrimalRes_apply, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

theorem norm_dx_le_decomposed_primalRes {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {b : EuclideanSpace ℝ μ} {x v dx d : ℕ → AgentState ι κ}
    {β : ℕ → ι → EuclideanSpace ℝ μ} {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) {k : ℕ}
    {μB γB : ℝ} (hB : ∀ i, HasSpectralBounds (B k i) μB γB) :
    ‖dx k‖ ≤ μB⁻¹ * ‖agentDisagreement (v k)‖ +
      (μB⁻¹ * Lmax) * ‖agentDisagreement (x k)‖ +
      (μB⁻¹ * Real.sqrt (Fintype.card ι : ℝ)) *
        ‖(LinearMap.ker A.toEuclideanLin).starProjection
          (aggAvgGrad g (agentMeanVec (x k)))‖ +
      kktLiftConstant A μB γB * ‖ecdqnPrimalRes A b (x k)‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμnn : 0 ≤ μB⁻¹ := inv_nonneg.mpr ((hasSpectralBounds_iff _ _ _).mp (hB i₀)).2.1.le
  have hKnn : 0 ≤ kktLiftConstant A μB γB := kktLiftConstant_nonneg A μB γB
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hpt : ∀ i, ‖dx k i‖ ≤ μB⁻¹ * ‖agentDisagreement (v k) i‖ +
      kktLiftConstant A μB γB * ‖ecdqnPrimalRes A b (x k) i‖ +
      (μB⁻¹ * (Lmax / Real.sqrt (Fintype.card ι : ℝ)) * ‖agentDisagreement (x k)‖ +
        μB⁻¹ * ‖(LinearMap.ker A.toEuclideanLin).starProjection
          (aggAvgGrad g (agentMeanVec (x k)))‖) := fun i ↦ by
    rw [ecdqn_dx_eq_sub_kktProjectedInv hseq (hB i) hA, sub_eq_add_neg]
    have h1 := norm_kktProjectedInv_v_le hW hf hLmax hL hA hseq hB i
    have h2 := norm_kktLiftInv_le (hB i) hA (A.toEuclideanLin (x k i) - b)
    rw [← norm_neg] at h1 h2
    exact (norm_add_le _ _).trans (by rw [ecdqnPrimalRes_apply]; linarith only [h1, h2])
  exact (norm_piLp_le_of_pointwise_const (dx k) (agentDisagreement (v k))
    (ecdqnPrimalRes A b (x k)) hμnn hKnn (by positivity) hpt).trans_eq
    (by field_simp [hsqrt_pos.ne']; ring)

end KKTAndDecomposition

end

end Papers.arxiv_2402_06778
