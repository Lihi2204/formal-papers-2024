module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.SmoothingFamilies
public import Papers.arxiv_2401_17852.PartialClarke

/-!
# Bilevel Value-Function Formulations, Stationarity, and Constraint Qualifications

Product-space carriers (`prodLpSet`, `prodLpFstLift`), uniform smooth approximation predicate
(`IsUniformSmoothApproxOn`), bilevel/value-function reformulations (`BP`, `VFP`, `VFP_ε`), and
`NNAMCQ`/`ENNAMCQ` constraint qualifications (Sections 1, 2.3, and `\label{assume:quadred_4}`).
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

private lemma prodLp_ext {E F : Type*} {p q : WithLp 2 (E × F)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Continuity of the first-coordinate projection `z ↦ z.fst` on `WithLp 2 (E × F)`. -/
@[fun_prop] theorem prodLp_continuous_fst {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun z : WithLp 2 (E × F) ↦ z.fst) :=
  (ContinuousLinearMap.fst ℝ E F).continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous

/-- Continuity of the first-coordinate embedding `x ↦ WithLp.toLp 2 (x, y₀)` into
`WithLp 2 (E × F)`. -/
@[fun_prop] theorem prodLp_continuous_toLp_left {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (y₀ : F) :
    Continuous (fun x : E ↦ WithLp.toLp 2 (x, y₀)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

/-! ### 1. Product-Space Carrier Helpers and Uniform Smooth Approximation -/
section ProductCarriers

/-- Direct $L^2$-product subset `WithLp.toLp 2 '' (X ×ˢ Y)` inside `WithLp 2 (E × F)`. -/
@[expose] def prodLpSet {E F : Type*} (X : Set E) (Y : Set F) : Set (WithLp 2 (E × F)) :=
  WithLp.toLp 2 '' (X ×ˢ Y)

/-- Characterization of `prodLpSet X Y` as the image of `X ×ˢ Y` under `WithLp.toLp 2`. -/
theorem prodLpSet_apply {E F : Type*} (X : Set E) (Y : Set F) :
    prodLpSet X Y = WithLp.toLp 2 '' (X ×ˢ Y) := rfl

/-- Membership characterization for `prodLpSet X Y`. -/
@[simp, grind =] theorem mem_prodLpSet_iff {E F : Type*} {X : Set E} {Y : Set F}
    {z : WithLp 2 (E × F)} : z ∈ prodLpSet X Y ↔ z.fst ∈ X ∧ z.snd ∈ Y :=
  ⟨fun ⟨_, hp, hzp⟩ ↦ hzp ▸ hp, fun hz ↦ ⟨(z.fst, z.snd), hz, toLp_fst_snd z⟩⟩

/-- If `X` and `Y` are closed in real inner product spaces, then `prodLpSet X Y` is closed. -/
theorem isClosed_prodLpSet {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set E} {Y : Set F}
    (hX : IsClosed X) (hY : IsClosed Y) : IsClosed (prodLpSet X Y) := by
  have heq : prodLpSet X Y = (WithLp.prodContinuousLinearEquiv 2 ℝ E F) ⁻¹' (X ×ˢ Y) := by
    ext z; simp [mem_prodLpSet_iff]
  rw [heq]; exact (hX.prod hY).preimage (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous

/-- If `X` and `Y` are convex over `ℝ`, then `prodLpSet X Y` is convex. -/
theorem convex_prodLpSet {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F}
    (hX : Convex ℝ X) (hY : Convex ℝ Y) : Convex ℝ (prodLpSet X Y) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab; rw [mem_prodLpSet_iff] at hz₁ hz₂ ⊢
  exact ⟨hX hz₁.1 hz₂.1 ha hb hab, hY hz₁.2 hz₂.2 ha hb hab⟩

/-- `prodLpSet X Y` is nonempty when both `X` and `Y` are nonempty. -/
theorem nonempty_prodLpSet {E F : Type*} {X : Set E} {Y : Set F}
    (hX : X.Nonempty) (hY : Y.Nonempty) : (prodLpSet X Y).Nonempty := (hX.prod hY).image _

/-- Factorization of `VariationalAnalysis.convexNormalCone` over `prodLpSet X Y`. -/
theorem mem_convexNormalCone_prodLpSet_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set E} {Y : Set F} {p v : WithLp 2 (E × F)} :
    v ∈ VariationalAnalysis.convexNormalCone (prodLpSet X Y) p ↔
      v.fst ∈ VariationalAnalysis.convexNormalCone X p.fst ∧
        v.snd ∈ VariationalAnalysis.convexNormalCone Y p.snd := by
  rw [show prodLpSet X Y = {z : WithLp 2 (E × F) | z.fst ∈ X ∧ z.snd ∈ Y} by
    ext; exact mem_prodLpSet_iff, VariationalAnalysis.convexNormalCone_prodLp]

/-- First-coordinate zero-padded lift `S × {0}` inside `WithLp 2 (E × F)`. -/
@[expose] def prodLpFstLift {E F : Type*} [Zero F] (S : Set E) : Set (WithLp 2 (E × F)) :=
  (fun ξ ↦ WithLp.toLp 2 (ξ, (0 : F))) '' S

/-- Membership characterization for `prodLpFstLift S`. -/
@[simp, grind =] theorem mem_prodLpFstLift_iff {E F : Type*} [Zero F] {S : Set E}
    {w : WithLp 2 (E × F)} : w ∈ prodLpFstLift S ↔ w.fst ∈ S ∧ w.snd = 0 :=
  ⟨fun ⟨_, hξ, hw⟩ ↦ hw ▸ ⟨hξ, rfl⟩, fun ⟨hfst, hsnd⟩ ↦ ⟨w.fst, hfst, prodLp_ext rfl hsnd.symm⟩⟩

end ProductCarriers

section UniformSmoothApprox

/-- Uniform convergence of `gμ μ` to `g` as `μ → 0⁺` on `K ×ˢ Y` for every compact `K ⊆ O_X`. -/
@[expose] def IsUniformSmoothApproxOn {E F : Type*} [TopologicalSpace E] (O_X : Set E) (Y : Set F)
    (g : WithLp 2 (E × F) → ℝ) (gμ : ℝ → WithLp 2 (E × F) → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ O_X → ∀ ε > 0, ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ x ∈ K, ∀ y ∈ Y,
    |gμ μ (WithLp.toLp 2 (x, y)) - g (WithLp.toLp 2 (x, y))| < ε

/-- Logical characterization of `IsUniformSmoothApproxOn`. -/
theorem isUniformSmoothApproxOn_iff {E F : Type*} [TopologicalSpace E]
    {O_X : Set E} {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ} :
    IsUniformSmoothApproxOn O_X Y g gμ ↔ ∀ K : Set E, IsCompact K → K ⊆ O_X →
      ∀ ε > 0, ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ x ∈ K, ∀ y ∈ Y,
        |gμ μ (WithLp.toLp 2 (x, y)) - g (WithLp.toLp 2 (x, y))| < ε := Iff.rfl

/-- Bridge from uniform convergence on `closure Ω × Y` for open `Ω` with `closure Ω ⊆ O_X`. -/
theorem isUniformSmoothApproxOn_of_closure_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O_X : Set E} (hO_X : IsOpen O_X) {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hunif : ∀ Ω : Set E, IsOpen Ω → IsCompact (closure Ω) → closure Ω ⊆ O_X →
      ∀ ε > 0, ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ x ∈ closure Ω, ∀ y ∈ Y,
        |gμ μ (WithLp.toLp 2 (x, y)) - g (WithLp.toLp 2 (x, y))| < ε) :
    IsUniformSmoothApproxOn O_X Y g gμ := by
  intro K hK hKO ε hε
  have hrad : ∀ x ∈ K, ∃ r > 0, closedBall x r ⊆ O_X := fun x hx ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO_X x (hKO hx)
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  classical
  let rad : E → ℝ := fun x ↦ if hx : x ∈ K then (hrad x hx).choose else 1
  have hrad_pos : ∀ x ∈ K, 0 < rad x := fun x hx ↦ by
    simp only [rad, hx, ↓reduceDIte]; exact (hrad x hx).choose_spec.1
  have hrad_sub : ∀ x ∈ K, closedBall x (rad x) ⊆ O_X := fun x hx ↦ by
    simp only [rad, hx, ↓reduceDIte]; exact (hrad x hx).choose_spec.2
  obtain ⟨t, htK, ht_fin, hcov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball (x := x) (ε := rad x))
    fun x hx ↦ mem_biUnion hx (mem_ball_self (hrad_pos x hx))
  set Ω : Set E := ⋃ x ∈ t, ball x (rad x)
  have hcl_sub_cb : closure Ω ⊆ ⋃ x ∈ t, closedBall x (rad x) :=
    closure_minimal (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall)
      (ht_fin.isClosed_biUnion fun _ _ ↦ isClosed_closedBall)
  obtain ⟨δ, hδ, hδ_err⟩ := hunif Ω (isOpen_biUnion fun _ _ ↦ isOpen_ball)
    ((ht_fin.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (rad x)).of_isClosed_subset
      isClosed_closure hcl_sub_cb)
    (hcl_sub_cb.trans (iUnion₂_subset fun x hx ↦ hrad_sub x (htK hx))) ε hε
  exact ⟨δ, hδ, fun μ hμ x hx y hy ↦ hδ_err μ hμ x (subset_closure (hcov hx)) y hy⟩

/-- When `Y` is compact and `Y ⊆ O_Y` with `O_X`, `O_Y` open and `g` continuous on
`prodLpSet O_X O_Y`, `IsSmoothApproxFamilyOn` implies `IsUniformSmoothApproxOn O_X Y g gμ`. -/
theorem isUniformSmoothApproxOn_of_isCompact {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hg_cont : ContinuousOn g (prodLpSet O_X O_Y))
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ) :
    IsUniformSmoothApproxOn O_X Y g gμ := by
  have hO : IsOpen (prodLpSet O_X O_Y) := by
    rw [show prodLpSet O_X O_Y = (WithLp.prodContinuousLinearEquiv 2 ℝ E F) ⁻¹' (O_X ×ˢ O_Y) by
      ext; simp [mem_prodLpSet_iff]]
    exact (hO_X.prod hO_Y).preimage (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous
  intro K hK hKO ε hε
  obtain ⟨δ, hδ, herr⟩ := hsm.tendstoUniformlyOn_of_isCompact hO hg_cont
    (fun _ hz ↦ mem_prodLpSet_iff.2 ⟨hKO (mem_prodLpSet_iff.1 hz).1,
      hYO (mem_prodLpSet_iff.1 hz).2⟩)
    ((hK.prod hY_comp).image (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous) ε hε
  exact ⟨δ, hδ, fun μ hμ x hx y hy ↦ herr μ hμ _ (mem_prodLpSet_iff.2 ⟨hx, hy⟩)⟩

/-- Positive witness for `IsUniformSmoothApproxOn` on nontrivial real inner product spaces. -/
theorem exists_nontrivial_isUniformSmoothApproxOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Nontrivial F] :
    ∃ (O_X : Set E) (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (gμ : ℝ → WithLp 2 (E × F) → ℝ)
      (z₁ z₂ : WithLp 2 (E × F)),
      O_X.Nonempty ∧ Y.Nonempty ∧ z₁ ≠ z₂ ∧ g z₁ ≠ g z₂ ∧
        IsUniformSmoothApproxOn O_X Y g gμ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  let g : WithLp 2 (E × F) → ℝ := fun z ↦ ⟪v₀, z.fst⟫_ℝ + ⟪w₀, z.snd⟫_ℝ
  refine ⟨Set.univ, Set.univ, g, fun μ z ↦ g z + μ, 0, WithLp.toLp 2 (v₀, w₀),
    univ_nonempty, univ_nonempty, fun h ↦ hv₀ (congr_arg WithLp.fst h).symm, ?_,
    fun _ _ _ ε hε ↦ ⟨ε, hε, fun μ hμ _ _ _ _ ↦ by
      rw [add_sub_cancel_left, abs_of_pos hμ.1]; exact hμ.2⟩⟩
  dsimp only [g]
  have h0 : ⟪v₀, (0 : WithLp 2 (E × F)).fst⟫_ℝ + ⟪w₀, (0 : WithLp 2 (E × F)).snd⟫_ℝ = 0 := by simp
  rw [h0]; change (0 : ℝ) ≠ ⟪v₀, v₀⟫_ℝ + ⟪w₀, w₀⟫_ℝ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith [sq_pos_of_pos (norm_pos_iff.2 hv₀), sq_pos_of_pos (norm_pos_iff.2 hw₀)]

/-- Negative witness for `IsUniformSmoothApproxOn` on nontrivial real inner product spaces. -/
theorem exists_nontrivial_not_isUniformSmoothApproxOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Nontrivial F] :
    ∃ (O_X : Set E) (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (gμ : ℝ → WithLp 2 (E × F) → ℝ),
      O_X.Nonempty ∧ Y.Nonempty ∧ ¬ IsUniformSmoothApproxOn O_X Y g gμ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  refine ⟨Set.univ, {w₀}, fun z ↦ ⟪v₀, z.fst⟫_ℝ + ⟪w₀, z.snd⟫_ℝ,
    fun _ z ↦ ⟪v₀, z.fst⟫_ℝ + ⟪w₀, z.snd⟫_ℝ + ‖v₀‖ + ‖w₀‖,
    univ_nonempty, singleton_nonempty w₀, fun hunif ↦ ?_⟩
  have hpos : 0 < ‖v₀‖ + ‖w₀‖ := add_pos (norm_pos_iff.2 hv₀) (norm_pos_iff.2 hw₀)
  obtain ⟨δ, hδ, herr⟩ := hunif {v₀} isCompact_singleton (subset_univ _)
    ((‖v₀‖ + ‖w₀‖) / 2) (half_pos hpos)
  have hlt := herr (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
    v₀ (mem_singleton v₀) w₀ (mem_singleton w₀)
  have hdiff : (⟪v₀, v₀⟫_ℝ + ⟪w₀, w₀⟫_ℝ + ‖v₀‖ + ‖w₀‖) - (⟪v₀, v₀⟫_ℝ + ⟪w₀, w₀⟫_ℝ) =
      ‖v₀‖ + ‖w₀‖ := by ring
  change |(⟪v₀, v₀⟫_ℝ + ⟪w₀, w₀⟫_ℝ + ‖v₀‖ + ‖w₀‖) - (⟪v₀, v₀⟫_ℝ + ⟪w₀, w₀⟫_ℝ)| < _ at hlt
  rw [hdiff, abs_of_pos hpos] at hlt; linarith

end UniformSmoothApprox

/-! ### 2. Bilevel (`BP`), Value-Function (`VFP`), and `ε`-Value-Function (`VFP_ε`) Formulations -/

section Formulations

/-- Feasible set of the optimistic bilevel optimization problem `(BP)`:
`{(x, y) ∈ X × Y | y ∈ argmin_{y' ∈ Y} g(x, y')}`. -/
@[expose] def bilevelFeasibleSet {E F : Type*} (X : Set E) (Y : Set F)
    (g : WithLp 2 (E × F) → ℝ) : Set (WithLp 2 (E × F)) :=
  {z | z.fst ∈ X ∧ z.snd ∈ bilevelArgminSet Y g z.fst}

/-- Membership characterization for `bilevelFeasibleSet X Y g`. -/
@[simp, grind =] theorem mem_bilevelFeasibleSet_iff {E F : Type*} {X : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {z : WithLp 2 (E × F)} :
    z ∈ bilevelFeasibleSet X Y g ↔ z.fst ∈ X ∧ z.snd ∈ bilevelArgminSet Y g z.fst := Iff.rfl

/-- Feasible set of the `ε`-value-function reformulation `(VFP_ε)`:
`{(x, y) ∈ X × Y | g(x, y) - v(x) ≤ ε}`. -/
@[expose] def vfpFeasibleSet {E F : Type*} (X : Set E) (Y : Set F)
    (g : WithLp 2 (E × F) → ℝ) (ε : ℝ) : Set (WithLp 2 (E × F)) :=
  {z | z.fst ∈ X ∧ z.snd ∈ Y ∧ g z - bilevelValueFun Y g z.fst ≤ ε}

/-- Membership characterization for `vfpFeasibleSet X Y g ε`. -/
@[grind =] theorem mem_vfpFeasibleSet_iff {E F : Type*} {X : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {ε : ℝ} {z : WithLp 2 (E × F)} :
    z ∈ vfpFeasibleSet X Y g ε ↔
      z.fst ∈ X ∧ z.snd ∈ Y ∧ g z - bilevelValueFun Y g z.fst ≤ ε := Iff.rfl

/-- Every feasible point of `(VFP_ε)` lies in `prodLpSet X Y`. -/
theorem vfpFeasibleSet_subset_prodLpSet {E F : Type*} (X : Set E) (Y : Set F)
    (g : WithLp 2 (E × F) → ℝ) (ε : ℝ) : vfpFeasibleSet X Y g ε ⊆ prodLpSet X Y :=
  fun _ hz ↦ mem_prodLpSet_iff.2 ⟨hz.1, hz.2.1⟩

/-- Monotonicity of `vfpFeasibleSet X Y g ε` with respect to the relaxation tolerance `ε`. -/
theorem vfpFeasibleSet_mono {E F : Type*} {X : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    vfpFeasibleSet X Y g ε₁ ⊆ vfpFeasibleSet X Y g ε₂ :=
  fun _ ⟨hx, hy, hle⟩ ↦ ⟨hx, hy, hle.trans hε⟩

/-- Exact equivalence of the feasible sets of `(VFP)` (`ε = 0`) and `(BP)` whenever the lower-level
objective `y ↦ g(x, y)` is bounded below on `Y` for every `x ∈ X`. -/
theorem vfpFeasibleSet_zero_eq_bilevelFeasibleSet {E F : Type*} {X : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ}
    (hbdd : ∀ x ∈ X, BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) :
    vfpFeasibleSet X Y g 0 = bilevelFeasibleSet X Y g := by
  ext z; rw [mem_vfpFeasibleSet_iff, mem_bilevelFeasibleSet_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [mem_bilevelArgminSet_iff_eq_bilevelValueFun (hbdd z.fst hx), toLp_fst_snd]
  refine and_congr_right fun hy ↦ ⟨fun hle ↦ le_antisymm (sub_nonpos.1 hle) ?_, fun heq ↦ ?_⟩
  · simpa [toLp_fst_snd] using bilevelValueFun_le_of_mem (hbdd z.fst hx) hy
  · rw [heq, sub_self]

/-- Equivalence of global minimizers of `(VFP)` (`ε = 0`) and `(BP)` when `y ↦ g(x, y)` is bounded
below on `Y` for every `x ∈ X`. -/
theorem isMinOn_vfpFeasibleSet_zero_iff {E F : Type*} {X : Set E} {Y : Set F}
    {f g : WithLp 2 (E × F) → ℝ} {z₀ : WithLp 2 (E × F)}
    (hbdd : ∀ x ∈ X, BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) :
    IsMinOn f (vfpFeasibleSet X Y g 0) z₀ ↔ IsMinOn f (bilevelFeasibleSet X Y g) z₀ := by
  rw [vfpFeasibleSet_zero_eq_bilevelFeasibleSet hbdd]

/-- Equivalence of local minimizers of `(VFP)` (`ε = 0`) and `(BP)` when `y ↦ g(x, y)` is bounded
below on `Y` for every `x ∈ X`. -/
theorem isLocalMinOn_vfpFeasibleSet_zero_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} {f g : WithLp 2 (E × F) → ℝ} {z₀ : WithLp 2 (E × F)}
    (hbdd : ∀ x ∈ X, BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) :
    IsLocalMinOn f (vfpFeasibleSet X Y g 0) z₀ ↔ IsLocalMinOn f (bilevelFeasibleSet X Y g) z₀ := by
  rw [vfpFeasibleSet_zero_eq_bilevelFeasibleSet hbdd]

end Formulations

/-! ### 3. Stationarity, `NNAMCQ`, and `ENNAMCQ` for `(VFP_ε)` -/

section StationarityAndCQ

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Clarke stationarity of `z₀` for the value-function reformulation `(VFP_ε)`. -/
@[expose] def IsVFPStationaryAt (X : Set E) (Y : Set F) (f g : WithLp 2 (E × F) → ℝ)
    (ε : ℝ) (z₀ : WithLp 2 (E × F)) : Prop :=
  z₀ ∈ vfpFeasibleSet X Y g ε ∧
    ∃ lam ≥ (0 : ℝ), lam * (g z₀ - bilevelValueFun Y g z₀.fst - ε) = 0 ∧
      ∃ ζf ∈ VariationalAnalysis.clarkeGradSubdiff f z₀,
      ∃ ζg ∈ VariationalAnalysis.clarkeGradSubdiff g z₀,
      ∃ ξv ∈ VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) z₀.fst,
      ∃ ν ∈ VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀,
        ζf + lam • ζg - lam • WithLp.toLp 2 (ξv, 0) + ν = 0

/-- Logical characterization of `IsVFPStationaryAt`. -/
theorem isVFPStationaryAt_iff {X : Set E} {Y : Set F}
    {f g : WithLp 2 (E × F) → ℝ} {ε : ℝ} {z₀ : WithLp 2 (E × F)} :
    IsVFPStationaryAt X Y f g ε z₀ ↔ z₀ ∈ vfpFeasibleSet X Y g ε ∧
      ∃ lam ≥ (0 : ℝ), lam * (g z₀ - bilevelValueFun Y g z₀.fst - ε) = 0 ∧
        ∃ ζf ∈ VariationalAnalysis.clarkeGradSubdiff f z₀,
        ∃ ζg ∈ VariationalAnalysis.clarkeGradSubdiff g z₀,
        ∃ ξv ∈ VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) z₀.fst,
        ∃ ν ∈ VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀,
          ζf + lam • ζg - lam • WithLp.toLp 2 (ξv, 0) + ν = 0 := Iff.rfl

/-- Equivalence between `IsVFPStationaryAt` and pointwise-set zero membership whenever `∂g(z₀)` and
`∂v(z₀.fst)` are nonempty. -/
theorem isVFPStationaryAt_iff_zero_mem {X : Set E} {Y : Set F}
    {f g : WithLp 2 (E × F) → ℝ} {ε : ℝ} {z₀ : WithLp 2 (E × F)}
    (hg_ne : (VariationalAnalysis.clarkeGradSubdiff g z₀).Nonempty)
    (hv_ne : (VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) z₀.fst).Nonempty) :
    IsVFPStationaryAt X Y f g ε z₀ ↔ z₀ ∈ vfpFeasibleSet X Y g ε ∧
      ∃ lam ≥ (0 : ℝ), lam * (g z₀ - bilevelValueFun Y g z₀.fst - ε) = 0 ∧
        (0 : WithLp 2 (E × F)) ∈ VariationalAnalysis.clarkeGradSubdiff f z₀ +
          lam • VariationalAnalysis.clarkeGradSubdiff g z₀ -
          lam • prodLpFstLift (VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) z₀.fst) +
          VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀ := by
  rw [isVFPStationaryAt_iff]
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ζf, hζf, ζg, hζg, ξv, hξv, ν, hν, hsum⟩
    refine Set.mem_add.2 ⟨ζf + lam • ζg - lam • WithLp.toLp 2 (ξv, 0), ?_, ν, hν, hsum⟩
    refine Set.mem_sub.2 ⟨ζf + lam • ζg, Set.mem_add.2 ⟨ζf, hζf, _, Set.smul_mem_smul_set hζg, rfl⟩,
      lam • WithLp.toLp 2 (ξv, 0),
      Set.smul_mem_smul_set (mem_prodLpFstLift_iff.2 ⟨hξv, rfl⟩), rfl⟩
  · intro h0
    obtain ⟨u, hu, ν, hν, hsum⟩ := Set.mem_add.1 h0
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.1 hu
    obtain ⟨ζf, hζf, bg, hbg, rfl⟩ := Set.mem_add.1 ha
    rcases eq_or_ne lam 0 with rfl | _
    · obtain ⟨ζg₀, hζg₀⟩ := hg_ne; obtain ⟨ξv₀, hξv₀⟩ := hv_ne
      have hbg0 : bg = 0 := by rcases hbg with ⟨_, _, h⟩; simpa using h.symm
      have hb0 : b = 0 := by rcases hb with ⟨_, _, h⟩; simpa using h.symm
      subst hbg0 hb0; exact ⟨ζf, hζf, ζg₀, hζg₀, ξv₀, hξv₀, ν, hν, by simpa using hsum⟩
    · rcases hbg with ⟨ζg, hζg, rfl⟩
      rcases hb with ⟨w, hw, rfl⟩; obtain ⟨ξv, hξv, rfl⟩ := hw
      exact ⟨ζf, hζf, ζg, hζg, ξv, hξv, ν, hν, hsum⟩

/-- Unit-multiplier abnormal representation `0 ∈ ∂g(z₀) - ∂v(z₀.fst) × {0} + N_{X × Y}(z₀)`. -/
@[expose] def IsAbnormalVFPZeroAt (X : Set E) (Y : Set F) (g : WithLp 2 (E × F) → ℝ)
    (z₀ : WithLp 2 (E × F)) : Prop :=
  (0 : WithLp 2 (E × F)) ∈ VariationalAnalysis.clarkeGradSubdiff g z₀ -
    prodLpFstLift (VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) z₀.fst) +
    VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀

/-- Logical characterization of `IsAbnormalVFPZeroAt`. -/
@[grind =] theorem isAbnormalVFPZeroAt_iff {X : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {z₀ : WithLp 2 (E × F)} : IsAbnormalVFPZeroAt X Y g z₀ ↔
      (0 : WithLp 2 (E × F)) ∈ VariationalAnalysis.clarkeGradSubdiff g z₀ -
        prodLpFstLift (VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) z₀.fst) +
        VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀ := Iff.rfl

/-- Elementwise characterization of `IsAbnormalVFPZeroAt`. -/
theorem isAbnormalVFPZeroAt_iff_exists {X : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {z₀ : WithLp 2 (E × F)} :
    IsAbnormalVFPZeroAt X Y g z₀ ↔
      ∃ ζg ∈ VariationalAnalysis.clarkeGradSubdiff g z₀,
      ∃ ξv ∈ VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) z₀.fst,
      ∃ ν ∈ VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀,
        ζg - WithLp.toLp 2 (ξv, 0) + ν = 0 := by
  rw [isAbnormalVFPZeroAt_iff]
  refine ⟨fun h0 ↦ ?_, fun ⟨ζg, hζg, ξv, hξv, ν, hν, hsum⟩ ↦ ?_⟩
  · obtain ⟨u, hu, ν, hν, hsum⟩ := Set.mem_add.1 h0
    obtain ⟨ζg, hζg, w, ⟨ξv, hξv, rfl⟩, rfl⟩ := Set.mem_sub.1 hu
    exact ⟨ζg, hζg, ξv, hξv, ν, hν, hsum⟩
  · exact Set.mem_add.2 ⟨ζg - WithLp.toLp 2 (ξv, 0),
      Set.mem_sub.2 ⟨ζg, hζg, _, ⟨ξv, hξv, rfl⟩, rfl⟩, ν, hν, hsum⟩

/-- No nonzero abnormal multiplier constraint qualification (`NNAMCQ`) for `(VFP_ε)` at `z₀`. -/
@[expose] def SatisfiesVFPsNNAMCQAt (X : Set E) (Y : Set F) (g : WithLp 2 (E × F) → ℝ)
    (ε : ℝ) (z₀ : WithLp 2 (E × F)) : Prop :=
  z₀ ∈ vfpFeasibleSet X Y g ε ∧ (g z₀ - bilevelValueFun Y g z₀.fst - ε < 0 ∨
    (g z₀ - bilevelValueFun Y g z₀.fst - ε = 0 ∧ ¬ IsAbnormalVFPZeroAt X Y g z₀))

/-- Logical characterization of `SatisfiesVFPsNNAMCQAt`. -/
@[grind =] theorem satisfiesVFPsNNAMCQAt_iff {X : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {ε : ℝ} {z₀ : WithLp 2 (E × F)} :
    SatisfiesVFPsNNAMCQAt X Y g ε z₀ ↔ z₀ ∈ vfpFeasibleSet X Y g ε ∧
      (g z₀ - bilevelValueFun Y g z₀.fst - ε < 0 ∨
        (g z₀ - bilevelValueFun Y g z₀.fst - ε = 0 ∧ ¬ IsAbnormalVFPZeroAt X Y g z₀)) := Iff.rfl

/-- Extended no nonzero abnormal multiplier constraint qualification (`ENNAMCQ`) for `(VFP_ε)`. -/
@[expose] def SatisfiesVFPsENNAMCQAt (X : Set E) (Y : Set F) (g : WithLp 2 (E × F) → ℝ)
    (ε : ℝ) (z₀ : WithLp 2 (E × F)) : Prop :=
  z₀ ∈ prodLpSet X Y ∧ (g z₀ - bilevelValueFun Y g z₀.fst - ε < 0 ∨
    (0 ≤ g z₀ - bilevelValueFun Y g z₀.fst - ε ∧ ¬ IsAbnormalVFPZeroAt X Y g z₀))

/-- Logical characterization of `SatisfiesVFPsENNAMCQAt`. -/
@[grind =] theorem satisfiesVFPsENNAMCQAt_iff {X : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {ε : ℝ} {z₀ : WithLp 2 (E × F)} :
    SatisfiesVFPsENNAMCQAt X Y g ε z₀ ↔ z₀ ∈ prodLpSet X Y ∧
      (g z₀ - bilevelValueFun Y g z₀.fst - ε < 0 ∨
        (0 ≤ g z₀ - bilevelValueFun Y g z₀.fst - ε ∧ ¬ IsAbnormalVFPZeroAt X Y g z₀)) := Iff.rfl

/-- At any feasible point `z₀ ∈ vfpFeasibleSet X Y g ε`, `ENNAMCQ` reduces to `NNAMCQ`. -/
theorem satisfiesVFPsENNAMCQAt_iff_satisfiesVFPsNNAMCQAt {X : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {ε : ℝ} {z₀ : WithLp 2 (E × F)}
    (hz₀ : z₀ ∈ vfpFeasibleSet X Y g ε) :
    SatisfiesVFPsENNAMCQAt X Y g ε z₀ ↔ SatisfiesVFPsNNAMCQAt X Y g ε z₀ := by
  rw [satisfiesVFPsENNAMCQAt_iff, satisfiesVFPsNNAMCQAt_iff,
    and_iff_right (vfpFeasibleSet_subset_prodLpSet X Y g ε hz₀), and_iff_right hz₀]
  have hle : g z₀ - bilevelValueFun Y g z₀.fst - ε ≤ 0 := sub_nonpos.2 hz₀.2.2
  exact or_congr_right (and_congr_left fun _ ↦ ⟨fun hge ↦ le_antisymm hle hge, fun heq ↦ heq.ge⟩)

end StationarityAndCQ

end Papers.arxiv_2401_17852
