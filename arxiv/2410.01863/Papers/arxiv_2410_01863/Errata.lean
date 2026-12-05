module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.DistributionConvergence
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Formalization Notes Counterexamples (`cor:3`, `thr:10`, `rem:3`, and §4.2 eq. `(16)`)

Formalizes finite weighted-digraph counterexamples for all four source discrepancies in
`2024-FCT-arxiv.tex` (`arXiv:2410.01863`) under standard Lean
axioms.

## Main declarations

* Erratum 1 (`cor:3`, dimension of generalized eigenspace vs. height `h`):
  `erratumCor3Graph`, `cor3_counterexample`.
* Erratum 2 (`thr:10`, failure of both directions of the unnormalized `β_{x,i}` criterion):
  `erratumThr10FwdGraph`, `thr10_counterexample_strongly_connected`,
  `erratumThr10ConvGraph`, `thr10_counterexample_converse`.
* Erratum 3 (`rem:3`, mismatch between `Θ` and the spanned-umbrella residual matrix `Θ̃`):
  `erratumRem3Graph`, `rem3_counterexample`.
* Erratum 4 (§4.2 eq. `(16)`, height and pole divergence of `T̃` vs. repaired `T*`):
  `erratumEq16Graph`, `eq16_counterexample`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

open WeightedDigraph

/-! ### 1. Private matrix, equivalence, and DAG-with-self-loops helpers -/

section PrivateHelpers

private theorem growthMatrix_eq_of_one_sub_smul_mul {V : Type*} [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {s : ℝ} (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1)
    {M : Matrix V V ℝ} (hM : (1 - s • W.adjMatrix) * M = 1) :
    W.growthMatrix s = M := by
  calc W.growthMatrix s
      = W.growthMatrix s * 1 := (Matrix.mul_one _).symm
    _ = W.growthMatrix s * ((1 - s • W.adjMatrix) * M) := by rw [hM]
    _ = (W.growthMatrix s * (1 - s • W.adjMatrix)) * M := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * M := by rw [W.growthMatrix_mul_one_sub_smul hs0 hs]
    _ = M := Matrix.one_mul M

private theorem eq_of_isResidualTriple' {V : Type*} [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {h : ℕ} {Θ : Matrix V V ℝ}
    (htrip : W.IsResidualTriple W.spectralRadius⁻¹ h Θ) :
    W.residualOrder = h ∧ W.residualMatrix = Θ := by
  obtain ⟨_, _, hpu⟩ := existsUnique_isResidualTriple hρ
  have h12 := (hpu (W.spectralRadius⁻¹, W.residualOrder, W.residualMatrix)
    (isResidualTriple_residualMatrix hρ)).trans (hpu (W.spectralRadius⁻¹, h, Θ) htrip).symm
  exact ⟨congrArg (fun q ↦ q.2.1) h12, congrArg (fun q ↦ q.2.2) h12⟩

private theorem residualMatrix_eq_of_formula {V : Type*} [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ_eq : W.spectralRadius = 1) {h : ℕ} (hh : 0 < h)
    (M : ℝ → Matrix V V ℝ) {Θ : Matrix V V ℝ}
    (hΘ_nn : ∀ x y : V, 0 ≤ Θ x y) (hΘ_ne : Θ ≠ 0)
    (hM_inv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s • W.adjMatrix) * M s = 1)
    (hlim : Tendsto (fun s : ℝ ↦ (1 - s) ^ h • M s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (𝓝 Θ)) :
    W.residualOrder = h ∧ W.residualMatrix = Θ := by
  have hρ : 0 < W.spectralRadius := hρ_eq.symm ▸ one_pos
  refine eq_of_isResidualTriple' hρ
    ((W.isResidualTriple_def _ _ _).mpr ⟨inv_pos.mpr hρ, hh, hΘ_nn, hΘ_ne, ?_⟩)
  rw [hρ_eq, inv_one]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_lt : s * W.spectralRadius < 1 := by rw [hρ_eq, mul_one]; exact hs.2
  rw [inv_one, one_mul, growthMatrix_eq_of_one_sub_smul_mul hs.1.le hs_lt (hM_inv s hs)]

private theorem tendsto_smul_of_continuous {V : Type*}
    (P M : ℝ → Matrix V V ℝ) {h : ℕ} {Θ : Matrix V V ℝ}
    (hP_cont : ∀ i j : V, Continuous fun s : ℝ ↦ P s i j)
    (hP_eq : ∀ i j : V, P 1 i j = Θ i j)
    (hPM : ∀ s : ℝ, 1 - s ≠ 0 → ∀ i j : V, P s i j = (1 - s) ^ h * M s i j) :
    Tendsto (fun s : ℝ ↦ (1 - s) ^ h • M s) (nhdsWithin 1 (Set.Ioo 0 1)) (𝓝 Θ) := by
  have hcont : Continuous P := continuous_pi fun i ↦ continuous_pi fun j ↦ hP_cont i j
  have hP1 : P 1 = Θ := Matrix.ext hP_eq
  have hP_lim : Tendsto P (nhdsWithin 1 (Set.Ioo 0 1)) (𝓝 Θ) := by
    rw [← hP1]
    exact (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hP_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  ext i j
  exact hPM s (sub_ne_zero.mpr hs.2.ne') i j

private theorem residual_eq_of_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {W₁ : WeightedDigraph V₁} {W₂ : WeightedDigraph V₂}
    (e : V₁ ≃ V₂) (he : ∀ x y : V₁, W₁.weight x y = W₂.weight (e x) (e y))
    (hρ₂ : 0 < W₂.spectralRadius) :
    W₁.residualOrder = W₂.residualOrder ∧
      ∀ x y : V₁, W₁.residualMatrix x y = W₂.residualMatrix (e x) (e y) := by
  have hsr : W₁.spectralRadius = W₂.spectralRadius := spectralRadius_eq_of_equiv e he
  have hρ₁ : 0 < W₁.spectralRadius := hsr.symm ▸ hρ₂
  let φ : Matrix V₂ V₂ ℝ ≃ₐ[ℝ] Matrix V₁ V₁ ℝ := Matrix.reindexAlgEquiv ℝ ℝ e.symm
  have hφ_adj : φ W₂.adjMatrix = W₁.adjMatrix := by
    ext x y
    simpa [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply] using (he x y).symm
  have hgrow : ∀ (s : ℝ), 0 ≤ s → s * W₂.spectralRadius < 1 →
      W₁.growthMatrix s = φ (W₂.growthMatrix s) := fun s hs0 hs ↦ by
    refine growthMatrix_eq_of_one_sub_smul_mul hs0 (hsr.symm ▸ hs) ?_
    calc (1 - s • W₁.adjMatrix) * φ (W₂.growthMatrix s)
        = φ (1 - s • W₂.adjMatrix) * φ (W₂.growthMatrix s) := by
            rw [map_sub, map_one, map_smul, hφ_adj]
      _ = φ ((1 - s • W₂.adjMatrix) * W₂.growthMatrix s) := (map_mul φ _ _).symm
      _ = φ 1 := by rw [W₂.one_sub_smul_mul_growthMatrix hs0 hs]
      _ = 1 := map_one φ
  have hφ_cont : Continuous (φ : Matrix V₂ V₂ ℝ → Matrix V₁ V₁ ℝ) :=
    continuous_pi fun x ↦ continuous_pi fun y ↦
      (continuous_id.matrix_elem (e x) (e y)).congr fun A ↦ by
        simp [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  have htrip₂ := (W₂.isResidualTriple_def _ _ _).mp (isResidualTriple_residualMatrix hρ₂)
  have hΘ_ne : φ W₂.residualMatrix ≠ 0 := fun h0 ↦
    W₂.residualMatrix_ne_zero hρ₂ (φ.injective (h0.trans (map_zero φ).symm))
  have hlim₁ : Tendsto (fun s : ℝ ↦ (1 - (W₁.spectralRadius⁻¹)⁻¹ * s) ^ W₂.residualOrder •
      W₁.growthMatrix s) (nhdsWithin W₁.spectralRadius⁻¹ (Set.Ioo 0 W₁.spectralRadius⁻¹))
      (𝓝 (φ W₂.residualMatrix)) := by
    rw [hsr]
    refine (hφ_cont.continuousAt.tendsto.comp htrip₂.2.2.2.2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_lt : s * W₂.spectralRadius < 1 := by
      have h := mul_lt_mul_of_pos_right hs.2 hρ₂
      rwa [inv_mul_cancel₀ hρ₂.ne'] at h
    simp only [Function.comp_def, map_smul, hgrow s hs.1.le hs_lt]
  have htrip₁ : W₁.IsResidualTriple W₁.spectralRadius⁻¹ W₂.residualOrder (φ W₂.residualMatrix) :=
    (W₁.isResidualTriple_def _ _ _).mpr ⟨inv_pos.mpr hρ₁, htrip₂.2.1, fun x y ↦ by
      simpa [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply] using
        htrip₂.2.2.1 (e x) (e y), hΘ_ne, hlim₁⟩
  obtain ⟨hord, hmat⟩ := eq_of_isResidualTriple' hρ₁ htrip₁
  exact ⟨hord, fun x y ↦ by rw [hmat]; simp [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]⟩

private theorem hasAccess_le_of_edge_le {V : Type*} [PartialOrder V] {W : WeightedDigraph V}
    (hle : ∀ x y : V, W.Edge x y → x ≤ y) {x y : V} (h : W.HasAccess x y) : x ≤ y := by
  rw [W.hasAccess_def] at h
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih => exact ih.trans (hle b c hbc)

private theorem accessClass_eq_singleton_of_edge_le {V : Type*} [PartialOrder V]
    {W : WeightedDigraph V} (hle : ∀ x y : V, W.Edge x y → x ≤ y) (x : V) :
    W.accessClass x = {x} := by
  ext y
  rw [W.mem_accessClass_iff, W.communicates_def, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxy, hyx⟩ ↦ le_antisymm (hasAccess_le_of_edge_le hle hyx)
      (hasAccess_le_of_edge_le hle hxy),
    by rintro rfl; exact ⟨W.hasAccess_refl _, W.hasAccess_refl _⟩⟩

private theorem spectralRadius_subdigraph_singleton {V : Type*}
    (W : WeightedDigraph V) (x : V) [Fintype ({x} : Set V)] :
    (W.subdigraph ({x} : Set V)).spectralRadius = W.weight x x := by
  classical
  let S : Set V := {x}
  let x₀ : S := ⟨x, rfl⟩
  have hx₀ : x₀.1 = x := rfl
  have huniq : ∀ y : S, y = x₀ := fun y ↦ Subtype.ext y.2
  by_cases hw0 : W.weight x x = 0
  · have hA0 : (W.subdigraph S).adjMatrix = 0 := by
      ext a b; rw [huniq a, huniq b]; simp [subdigraph_weight, hx₀, hw0]
    have hmap : (W.subdigraph S).adjMatrix.map Complex.ofReal = 0 := by rw [hA0]; ext a b; simp
    rw [spectralRadius_def, Matrix.perronRoot_def, spectralRadius_eq_of_unital, hmap,
      spectrum.zero_eq]
    simp [hw0]
  · have hw_pos : 0 < W.weight x x := lt_of_le_of_ne (W.weight_nonneg x x) (Ne.symm hw0)
    have hirr : (W.subdigraph S).adjMatrix.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_forall_hasAccess (W.subdigraph S).adjMatrix_nonneg]
      intro a b
      refine ⟨1, le_rfl, ?_⟩
      rw [pow_one, huniq a, huniq b]
      simpa [subdigraph_weight, hx₀] using hw_pos
    have hmul : (W.subdigraph S).adjMatrix *ᵥ (fun _ : S ↦ (1 : ℝ)) =
        W.weight x x • (fun _ : S ↦ (1 : ℝ)) := by
      ext a; rw [huniq a]
      simp [Matrix.mulVec, dotProduct, Finset.univ_unique, huniq, subdigraph_weight, hx₀]
    rw [spectralRadius_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (W.weight_nonneg x x)
      (fun _ ↦ one_pos) hmul

private theorem spectralRadius_subdigraph_accessClass_of_edge_le {V : Type*}
    [PartialOrder V] {W : WeightedDigraph V} (hle : ∀ x y : V, W.Edge x y → x ≤ y)
    (x : V) [Fintype (W.accessClass x)] :
    (W.subdigraph (W.accessClass x)).spectralRadius = W.weight x x := by
  classical
  have hacc := accessClass_eq_singleton_of_edge_le hle x
  let _ : Fintype ({x} : Set V) := Fintype.ofFinite _
  let e : W.accessClass x ≃ ({x} : Set V) :=
    ⟨fun y ↦ ⟨y.1, hacc ▸ y.2⟩, fun y ↦ ⟨y.1, hacc.symm ▸ y.2⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  exact (spectralRadius_eq_of_equiv e fun _ _ ↦ by
    simp [e, subdigraph_weight]).trans (spectralRadius_subdigraph_singleton W x)

private theorem spectralRadius_eq_sup_diag_of_edge_le {V : Type*} [Fintype V] [Nonempty V]
    [PartialOrder V] {W : WeightedDigraph V} (hle : ∀ x y : V, W.Edge x y → x ≤ y) :
    W.spectralRadius =
      Finset.univ.sup' Finset.univ_nonempty (fun x : V ↦ W.weight x x) := by
  classical
  rw [W.spectralRadius_eq_sup_accessClass]
  exact congrArg (Finset.univ.sup' Finset.univ_nonempty)
    (funext fun x ↦ spectralRadius_subdigraph_accessClass_of_edge_le hle x)

private theorem isBasicClass_iff_singleton_of_edge_le {V : Type*} [Fintype V] [PartialOrder V]
    {W : WeightedDigraph V} (hle : ∀ x y : V, W.Edge x y → x ≤ y) (D : Set V) :
    W.IsBasicClass D ↔ ∃ x : V, D = {x} ∧ W.weight x x = W.spectralRadius := by
  classical
  constructor
  · intro hD
    obtain ⟨hacc, hsr⟩ := (W.isBasicClass_iff_of_fintype D).mp hD
    obtain ⟨x, rfl⟩ := (W.isAccessClass_def D).mp hacc
    refine ⟨x, accessClass_eq_singleton_of_edge_le hle x, ?_⟩
    rw [← hsr]
    exact (spectralRadius_subdigraph_accessClass_of_edge_le hle x).symm
  · rintro ⟨x, rfl, hwx⟩
    have hacc : W.IsAccessClass ({x} : Set V) :=
      (W.isAccessClass_def _).mpr ⟨x, (accessClass_eq_singleton_of_edge_le hle x).symm⟩
    refine (W.isBasicClass_iff_of_fintype ({x} : Set V)).mpr ⟨hacc, ?_⟩
    rw [spectralRadius_subdigraph_singleton, hwx]

private theorem isAperiodicClass_singleton_of_pos {V : Type*} {W : WeightedDigraph V} {x : V}
    (hacc : W.IsAccessClass ({x} : Set V)) (hw : 0 < W.weight x x) :
    W.IsAperiodicClass ({x} : Set V) := by
  classical
  let _ : Fintype ({x} : Set V) := Fintype.ofFinite _
  refine (W.isAperiodicClass_iff_of_fintype ({x} : Set V)).mpr ⟨hacc, ?_⟩
  refine ⟨(W.subdigraph ({x} : Set V)).adjMatrix_nonneg, 1, Nat.one_pos, fun a b ↦ ?_⟩
  have ha : a = ⟨x, rfl⟩ := Subtype.ext a.2
  have hb : b = ⟨x, rfl⟩ := Subtype.ext b.2
  rw [pow_one, ha, hb]
  simpa [subdigraph_weight] using hw

end PrivateHelpers

/-! ### 2. Erratum 1 (`cor:3`, line 555 & proof line 1079) -/

section ErratumCor3

/-- 2-vertex identity weighted digraph `W` with `F = I₂` (`ρ = 1`, `h = 1`, `dim E_ρ^* = 2`). -/
def erratumCor3Graph : WeightedDigraph (Fin 2) where
  weight i j := if i = j then 1 else 0
  weight_nonneg i j := by split_ifs <;> norm_num

theorem erratumCor3Graph_def :
    erratumCor3Graph =
      ⟨fun i j : Fin 2 ↦ if i = j then 1 else 0, fun i j ↦ by split_ifs <;> norm_num⟩ := by
  rfl

@[simp]
theorem erratumCor3Graph_weight (i j : Fin 2) :
    erratumCor3Graph.weight i j = if i = j then 1 else 0 := by rfl

private theorem erratumCor3Graph_adjMatrix :
    erratumCor3Graph.adjMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp [Matrix.one_apply]

private theorem erratumCor3Graph_edge_le (i j : Fin 2) (h : erratumCor3Graph.Edge i j) :
    i ≤ j := by
  rw [WeightedDigraph.edge_iff, erratumCor3Graph_weight] at h
  split_ifs at h with heq
  · exact heq.le
  · linarith

/-- **Erratum 1 (`cor:3`)**: `erratumCor3Graph` (`F = I₂`) has `ρ(W) = 1 > 0` and `height(W) = 1`,
yet `dim_ℂ W.genEigenspaceRho = 2 ≠ 1 = W.height`, refuting the literal dimension claim in
Corollary 4.5 (`cor:3`), while `(minpoly ℂ W.complexLin).rootMultiplicity ρ = 1 = W.height`. -/
theorem cor3_counterexample :
    0 < erratumCor3Graph.spectralRadius ∧
      erratumCor3Graph.spectralRadius = 1 ∧
      erratumCor3Graph.height = 1 ∧
      Module.finrank ℂ erratumCor3Graph.genEigenspaceRho = 2 ∧
      Module.finrank ℂ erratumCor3Graph.genEigenspaceRho ≠ erratumCor3Graph.height ∧
      (minpoly ℂ erratumCor3Graph.complexLin).rootMultiplicity
        (erratumCor3Graph.spectralRadius : ℂ) = 1 ∧
      (minpoly ℂ erratumCor3Graph.complexLin).rootMultiplicity
        (erratumCor3Graph.spectralRadius : ℂ) = erratumCor3Graph.height := by
  have hsr : erratumCor3Graph.spectralRadius = 1 := by
    rw [spectralRadius_eq_sup_diag_of_edge_le erratumCor3Graph_edge_le]
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ by simp) ?_
    exact le_trans (by simp) (Finset.le_sup' (fun x : Fin 2 ↦ erratumCor3Graph.weight x x)
      (Finset.mem_univ (0 : Fin 2)))
  have hρ : 0 < erratumCor3Graph.spectralRadius := hsr.symm ▸ one_pos
  have h_eq : ∀ {a b : Fin 2}, erratumCor3Graph.HasAccess a b → a = b := by
    intro a b hab
    rw [erratumCor3Graph.hasAccess_def] at hab
    induction hab with
    | refl => rfl
    | @tail u v _ huv ih =>
      rw [erratumCor3Graph.edge_iff, erratumCor3Graph_weight] at huv
      by_cases heq : u = v
      · exact ih.trans heq
      · simp [heq] at huv
  have haug : erratumCor3Graph.IsAugmentedUmbrella := by
    refine (erratumCor3Graph.isAugmentedUmbrella_def).mpr ⟨hρ, fun D₁ D₂ h₁ h₂ hacc ↦ ?_⟩
    obtain ⟨x₁, rfl, _⟩ := (isBasicClass_iff_singleton_of_edge_le erratumCor3Graph_edge_le D₁).mp h₁
    obtain ⟨x₂, rfl, _⟩ := (isBasicClass_iff_singleton_of_edge_le erratumCor3Graph_edge_le D₂).mp h₂
    obtain ⟨a, ha, b, hb, hab⟩ := (erratumCor3Graph.classAccess_def _ _).mp hacc
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    rw [h_eq hab]
  have hh : erratumCor3Graph.height = 1 :=
    (height_eq_one_iff_isAugmentedUmbrella hρ).mpr haug
  have hgen_top : erratumCor3Graph.genEigenspaceRho = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [erratumCor3Graph.genEigenspaceRho_def, Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [pow_one]
    simp [complexLin_apply, erratumCor3Graph_adjMatrix, hsr, Matrix.map_one]
  have hfinrank : Module.finrank ℂ erratumCor3Graph.genEigenspaceRho = 2 := by
    rw [hgen_top, finrank_top, Module.finrank_fin_fun]
  have hmin : (minpoly ℂ erratumCor3Graph.complexLin).rootMultiplicity
      (erratumCor3Graph.spectralRadius : ℂ) = 1 :=
    (minpoly_rootMultiplicity_spectralRadius_eq_height hρ).trans hh
  exact ⟨hρ, hsr, hh, hfinrank, by omega, hmin, hmin.trans hh.symm⟩

end ErratumCor3

/-! ### 3. Erratum 2 (`thr:10`, line 759 — both directions fail) -/

section ErratumThr10

/-- 2-vertex strongly connected period-2 weighted digraph with adjacency matrix `!![0, 2; 1, 0]`. -/
def erratumThr10FwdGraph : WeightedDigraph (Fin 2) where
  weight := ![![0, 2], ![1, 0]]
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

theorem erratumThr10FwdGraph_def :
    erratumThr10FwdGraph =
      ⟨![![0, 2], ![1, 0]], fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩ := by
  rfl

@[simp]
theorem erratumThr10FwdGraph_weight (i j : Fin 2) :
    erratumThr10FwdGraph.weight i j = !![(0 : ℝ), 2; 1, 0] i j := by rfl

theorem erratumThr10FwdGraph_adjMatrix :
    erratumThr10FwdGraph.adjMatrix = !![(0 : ℝ), 2; 1, 0] := by
  ext i j
  rw [adjMatrix_apply]
  rfl

theorem erratumThr10FwdGraph_isStronglyConnected :
    erratumThr10FwdGraph.IsStronglyConnected := by
  have h01 : erratumThr10FwdGraph.HasAccess 0 1 :=
    erratumThr10FwdGraph.hasAccess_of_edge ((erratumThr10FwdGraph.edge_iff 0 1).mpr (by norm_num))
  have h10 : erratumThr10FwdGraph.HasAccess 1 0 :=
    erratumThr10FwdGraph.hasAccess_of_edge ((erratumThr10FwdGraph.edge_iff 1 0).mpr (by norm_num))
  rw [erratumThr10FwdGraph.isStronglyConnected_def]
  intro x y
  fin_cases x <;> fin_cases y
  · exact erratumThr10FwdGraph.hasAccess_refl 0
  · exact h01
  · exact h10
  · exact erratumThr10FwdGraph.hasAccess_refl 1

theorem erratumThr10FwdGraph_spectralRadius :
    erratumThr10FwdGraph.spectralRadius = Real.sqrt 2 := by
  have hirr : erratumThr10FwdGraph.adjMatrix.IsIrreducible := by
    rw [erratumThr10FwdGraph_adjMatrix]
    exact Matrix.isIrreducible_fin_two_cyclic
  let r : Fin 2 → ℝ := ![Real.sqrt 2, 1]
  have hr_pos : ∀ i : Fin 2, 0 < r i := fun i ↦ by fin_cases i <;> simp [r]
  have hmul : erratumThr10FwdGraph.adjMatrix *ᵥ r = Real.sqrt 2 • r := by
    ext i
    fin_cases i <;>
      norm_num [r, erratumThr10FwdGraph_adjMatrix, Matrix.mulVec, dotProduct]
  rw [spectralRadius_def]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (Real.sqrt_nonneg 2) hr_pos hmul

theorem erratumThr10FwdGraph_period_dvd_two :
    ∀ D : Set (Fin 2), erratumThr10FwdGraph.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D],
        (erratumThr10FwdGraph.subdigraph D).adjMatrix.matrixPeriod ∣ 2 := by
  intro D hD _ _
  have hDeq : D = Set.univ :=
    (isBasicClass_iff_eq_univ_of_isStronglyConnected
      erratumThr10FwdGraph_isStronglyConnected D).mp hD
  subst hDeq
  have hρ : 0 < erratumThr10FwdGraph.spectralRadius :=
    erratumThr10FwdGraph_spectralRadius.symm ▸ Real.sqrt_pos.mpr (by norm_num)
  have hirr : (erratumThr10FwdGraph.subdigraph Set.univ).adjMatrix.IsIrreducible :=
    isIrreducible_subdigraph_of_pos_spectralRadius
      ((erratumThr10FwdGraph.isBasicClass_def Set.univ).mp hD).1
      (((erratumThr10FwdGraph.isBasicClass_iff_of_fintype Set.univ).mp hD).2.symm ▸ hρ)
  let x₀ : (Set.univ : Set (Fin 2)) := ⟨0, Set.mem_univ 0⟩
  have hpow2 : 0 < ((erratumThr10FwdGraph.subdigraph Set.univ).adjMatrix ^ 2) x₀ x₀ := by
    rw [pow_two, Matrix.mul_apply]
    refine Finset.sum_pos' (fun z _ ↦ mul_nonneg
        ((erratumThr10FwdGraph.subdigraph Set.univ).adjMatrix_nonneg x₀ z)
        ((erratumThr10FwdGraph.subdigraph Set.univ).adjMatrix_nonneg z x₀))
      ⟨⟨1, Set.mem_univ 1⟩, Finset.mem_univ _, by norm_num [x₀, subdigraph_weight]⟩
  rw [Matrix.matrixPeriod_eq_statePeriod hirr x₀]
  exact Matrix.statePeriod_dvd_of_pow_pos (by omega) hpow2

private theorem erratumThr10FwdGraph_pow2_residual :
    (erratumThr10FwdGraph.powDigraph 2).residualOrder = 1 ∧
      (erratumThr10FwdGraph.powDigraph 2).residualMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsr : (erratumThr10FwdGraph.powDigraph 2).spectralRadius = 2 := by
    rw [powDigraph_spectralRadius _ (by norm_num), erratumThr10FwdGraph_spectralRadius]
    norm_num
  have hρ : 0 < (erratumThr10FwdGraph.powDigraph 2).spectralRadius := hsr.symm ▸ (by norm_num)
  have hadj : (erratumThr10FwdGraph.powDigraph 2).adjMatrix =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [powDigraph_adjMatrix, pow_two, erratumThr10FwdGraph_adjMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply]
  have hM : ∀ s ∈ Set.Ioo (0 : ℝ) (2⁻¹ : ℝ),
      (erratumThr10FwdGraph.powDigraph 2).growthMatrix s =
        (1 - 2 * s)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun s hs ↦ by
    have hs_lt : s * (erratumThr10FwdGraph.powDigraph 2).spectralRadius < 1 := by
      rw [hsr]; linarith [hs.2]
    refine growthMatrix_eq_of_one_sub_smul_mul hs.1.le hs_lt ?_
    have hne : 1 - 2 * s ≠ 0 := by linarith [hs.2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hadj] <;> field_simp [hne]
  have hlim : Tendsto (fun s : ℝ ↦
      (1 - ((erratumThr10FwdGraph.powDigraph 2).spectralRadius⁻¹)⁻¹ * s) ^ 1 •
        (erratumThr10FwdGraph.powDigraph 2).growthMatrix s)
      (nhdsWithin (erratumThr10FwdGraph.powDigraph 2).spectralRadius⁻¹
        (Set.Ioo 0 (erratumThr10FwdGraph.powDigraph 2).spectralRadius⁻¹))
      (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    rw [hsr]
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : 1 - 2 * s ≠ 0 := by linarith [hs.2]
    rw [hM s hs, inv_inv, pow_one, smul_smul, mul_inv_cancel₀ hne, one_smul]
  refine eq_of_isResidualTriple' hρ
    (((erratumThr10FwdGraph.powDigraph 2).isResidualTriple_def _ _ _).mpr
      ⟨inv_pos.mpr hρ, Nat.one_pos, fun i j ↦ by
        by_cases h : i = j <;> simp [Matrix.one_apply, h],
        one_ne_zero, hlim⟩)

/-- **Erratum 2a (`thr:10`, forward & basic-class failure)**: `erratumThr10FwdGraph` is strongly
connected (hence an umbrella digraph where `0` lies in the basic class `Set.univ`) with period `2`
and `uniformProbMeasure 0` converging weakly to a measure on `InfPathFrom`, YET
`umbrellaBeta 2 0 0 = 1 ≠ Real.sqrt 2 = umbrellaBeta 2 0 1`. -/
theorem thr10_counterexample_strongly_connected :
    erratumThr10FwdGraph.IsUmbrella ∧
      erratumThr10FwdGraph.IsStronglyConnected ∧
      erratumThr10FwdGraph.spectralRadius = Real.sqrt 2 ∧
      (∀ D : Set (Fin 2), erratumThr10FwdGraph.IsBasicClass D →
        ∀ [Fintype D] [DecidableEq D],
          (erratumThr10FwdGraph.subdigraph D).adjMatrix.matrixPeriod ∣ 2) ∧
      (∃ B : Set (Fin 2), erratumThr10FwdGraph.IsBasicClass B ∧ (0 : Fin 2) ∈ B) ∧
      (∃ μ : ProbabilityMeasure (InfPathFrom erratumThr10FwdGraph 0),
        Tendsto (erratumThr10FwdGraph.uniformProbMeasure 0) atTop (𝓝 (μ.map ofInfPath))) ∧
      erratumThr10FwdGraph.umbrellaBeta 2 0 0 = 1 ∧
      erratumThr10FwdGraph.umbrellaBeta 2 0 1 = Real.sqrt 2 ∧
      erratumThr10FwdGraph.umbrellaBeta 2 0 0 ≠ erratumThr10FwdGraph.umbrellaBeta 2 0 1 := by
  have hconn := erratumThr10FwdGraph_isStronglyConnected
  have hsr := erratumThr10FwdGraph_spectralRadius
  have hF : erratumThr10FwdGraph.adjMatrix ≠ 0 := by
    intro h0
    have h := congrFun₂ h0 0 1
    norm_num [erratumThr10FwdGraph_adjMatrix] at h
  have hW : erratumThr10FwdGraph.IsUmbrella := IsStronglyConnected.isUmbrella hconn hF
  have hB : erratumThr10FwdGraph.IsBasicClass Set.univ :=
    (isBasicClass_iff_eq_univ_of_isStronglyConnected hconn Set.univ).mpr rfl
  have hconv := (erratumThr10FwdGraph.tendsto_uniformMeasure_of_mem_basicClass hW
    (by norm_num : 0 < 2) erratumThr10FwdGraph_period_dvd_two hB (Set.mem_univ (0 : Fin 2))).1
  have hres := erratumThr10FwdGraph_pow2_residual.2
  have hb0 : erratumThr10FwdGraph.umbrellaBeta 2 0 0 = 1 := by
    rw [umbrellaBeta_apply, hres]
    simp [Matrix.one_mulVec]
  have hb1 : erratumThr10FwdGraph.umbrellaBeta 2 0 1 = Real.sqrt 2 := by
    rw [umbrellaBeta_apply, hres, hsr, pow_one, Matrix.one_mulVec, erratumThr10FwdGraph_adjMatrix]
    have hsum : (!![(0 : ℝ), 2; 1, 0] *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) 0 = 2 := by
      norm_num [Matrix.mulVec, dotProduct]
    rw [hsum, Nat.cast_one, _root_.zpow_neg_one, inv_mul_eq_div,
      div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
    norm_num
  have hne : erratumThr10FwdGraph.umbrellaBeta 2 0 0 ≠ erratumThr10FwdGraph.umbrellaBeta 2 0 1 := by
    rw [hb0, hb1]
    intro heq
    have hsq := congrArg (· ^ 2) heq
    norm_num at hsq
  exact ⟨hW, hconn, hsr, erratumThr10FwdGraph_period_dvd_two, ⟨Set.univ, hB, Set.mem_univ 0⟩,
    hconv, hb0, hb1, hne⟩

/-- 3-vertex period-2 umbrella digraph `!![0, 1, 2; 0, 0, 2; 0, 1/2, 0]` (`β_{0,0} = β_{0,1} = 3`,
yet `μ_{0, k}` fails to converge). -/
noncomputable def erratumThr10ConvGraph : WeightedDigraph (Fin 3) where
  weight := ![![0, 1, 2], ![0, 0, 2], ![0, 1 / 2, 0]]
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

theorem erratumThr10ConvGraph_def :
    erratumThr10ConvGraph =
      ⟨![![0, 1, 2], ![0, 0, 2], ![0, 1 / 2, 0]],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩ := by
  rfl

@[simp]
theorem erratumThr10ConvGraph_weight (i j : Fin 3) :
    erratumThr10ConvGraph.weight i j = !![(0 : ℝ), 1, 2; 0, 0, 2; 0, 1 / 2, 0] i j := by rfl

private theorem erratumThr10ConvGraph_adjMatrix :
    erratumThr10ConvGraph.adjMatrix = !![(0 : ℝ), 1, 2; 0, 0, 2; 0, 1 / 2, 0] := by
  ext i j
  rw [adjMatrix_apply]
  rfl

private theorem erratumThr10ConvGraph_hasAccess_zero {x y : Fin 3}
    (h : erratumThr10ConvGraph.HasAccess x y) (hy : y = 0) : x = 0 := by
  rw [erratumThr10ConvGraph.hasAccess_def] at h
  induction h with
  | refl => exact hy
  | @tail b c _ hbc _ =>
    subst hy
    rw [erratumThr10ConvGraph.edge_iff, erratumThr10ConvGraph_weight] at hbc
    fin_cases b <;> norm_num at hbc

private theorem erratumThr10ConvGraph_accessClass :
    erratumThr10ConvGraph.accessClass 0 = ({0} : Set (Fin 3)) ∧
      erratumThr10ConvGraph.accessClass 1 = ({1, 2} : Set (Fin 3)) ∧
      erratumThr10ConvGraph.accessClass 2 = ({1, 2} : Set (Fin 3)) := by
  have h12 : erratumThr10ConvGraph.HasAccess 1 2 :=
    erratumThr10ConvGraph.hasAccess_of_edge ((erratumThr10ConvGraph.edge_iff 1 2).mpr (by norm_num))
  have h21 : erratumThr10ConvGraph.HasAccess 2 1 :=
    erratumThr10ConvGraph.hasAccess_of_edge ((erratumThr10ConvGraph.edge_iff 2 1).mpr (by norm_num))
  have hacc0 : erratumThr10ConvGraph.accessClass 0 = ({0} : Set (Fin 3)) := by
    ext y
    rw [erratumThr10ConvGraph.mem_accessClass_iff, erratumThr10ConvGraph.communicates_def,
      Set.mem_singleton_iff]
    fin_cases y
    · exact iff_of_true ⟨erratumThr10ConvGraph.hasAccess_refl 0,
        erratumThr10ConvGraph.hasAccess_refl 0⟩ rfl
    · exact iff_of_false (fun h ↦ by
        have := erratumThr10ConvGraph_hasAccess_zero h.2 rfl; simp at this) (by decide)
    · exact iff_of_false (fun h ↦ by
        have := erratumThr10ConvGraph_hasAccess_zero h.2 rfl; simp at this) (by decide)
  have hacc1 : erratumThr10ConvGraph.accessClass 1 = ({1, 2} : Set (Fin 3)) := by
    ext y
    rw [erratumThr10ConvGraph.mem_accessClass_iff, erratumThr10ConvGraph.communicates_def]
    fin_cases y
    · exact iff_of_false (fun h ↦ by
        have := erratumThr10ConvGraph_hasAccess_zero h.1 rfl; simp at this) (by decide)
    · exact iff_of_true ⟨erratumThr10ConvGraph.hasAccess_refl 1,
        erratumThr10ConvGraph.hasAccess_refl 1⟩ (by simp)
    · exact iff_of_true ⟨h12, h21⟩ (by simp)
  have hacc2 : erratumThr10ConvGraph.accessClass 2 = ({1, 2} : Set (Fin 3)) :=
    (erratumThr10ConvGraph.accessClass_eq_of_mem (hacc1 ▸ by simp)).trans hacc1
  exact ⟨hacc0, hacc1, hacc2⟩

private theorem erratumThr10ConvGraph_isFinalSet_tail :
    erratumThr10ConvGraph.IsFinalSet ({1, 2} : Set (Fin 3)) := by
  rw [erratumThr10ConvGraph.isFinalSet_def]
  intro x hx y hxy
  by_contra hy
  have hy0 : y = 0 := by fin_cases y <;> simp_all
  have hx0 := erratumThr10ConvGraph_hasAccess_zero hxy hy0
  subst hx0
  simp at hx

private theorem erratumThr10ConvGraph_spectralRadius :
    erratumThr10ConvGraph.spectralRadius = 1 := by
  classical
  let T : Set (Fin 3) := {1, 2}
  let _ : Fintype T := Fintype.ofFinite _
  let _ : Fintype (Tᶜ : Set (Fin 3)) := Fintype.ofFinite _
  let _ : Nonempty (Tᶜ : Set (Fin 3)) := ⟨⟨0, by simp [T]⟩⟩
  have hfin : erratumThr10ConvGraph.IsFinalSet T := erratumThr10ConvGraph_isFinalSet_tail
  have hTc0 : (erratumThr10ConvGraph.subdigraph (Tᶜ : Set (Fin 3))).adjMatrix = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha0 : a = 0 := by fin_cases a <;> simp_all [T]
    have hb0 : b = 0 := by fin_cases b <;> simp_all [T]
    subst ha0 hb0
    norm_num [subdigraph_weight]
  have hTc_sr : (erratumThr10ConvGraph.subdigraph (Tᶜ : Set (Fin 3))).spectralRadius = 0 := by
    have hmap0 :
        (erratumThr10ConvGraph.subdigraph (Tᶜ : Set (Fin 3))).adjMatrix.map Complex.ofReal = 0 := by
      rw [hTc0]; ext i j; simp
    rw [spectralRadius_def, Matrix.perronRoot_def, spectralRadius_eq_of_unital, hmap0,
      spectrum.zero_eq]
    simp
  have hT_sr : (erratumThr10ConvGraph.subdigraph T).spectralRadius = 1 := by
    let B : Matrix T T ℝ := (erratumThr10ConvGraph.subdigraph T).adjMatrix
    have h1 : (1 : Fin 3) ∈ T := by simp [T]
    have h2 : (2 : Fin 3) ∈ T := by simp [T]
    have huniq : ∀ z : T, z = ⟨1, h1⟩ ∨ z = ⟨2, h2⟩ := fun ⟨z, hz⟩ ↦ by
      fin_cases z <;> simp [T] at hz ⊢
    have hB_irr : B.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_forall_hasAccess
        (erratumThr10ConvGraph.subdigraph T).adjMatrix_nonneg]
      intro a b
      rcases huniq a with rfl | rfl <;> rcases huniq b with rfl | rfl
      · refine ⟨2, by norm_num, ?_⟩
        rw [pow_two, Matrix.mul_apply]
        refine Finset.sum_pos' (fun z _ ↦ mul_nonneg
            ((erratumThr10ConvGraph.subdigraph T).adjMatrix_nonneg _ z)
            ((erratumThr10ConvGraph.subdigraph T).adjMatrix_nonneg z _))
          ⟨⟨2, h2⟩, Finset.mem_univ _, by norm_num [B, subdigraph_weight]⟩
      · exact ⟨1, le_rfl, by norm_num [B, subdigraph_weight]⟩
      · exact ⟨1, le_rfl, by norm_num [B, subdigraph_weight]⟩
      · refine ⟨2, by norm_num, ?_⟩
        rw [pow_two, Matrix.mul_apply]
        refine Finset.sum_pos' (fun z _ ↦ mul_nonneg
            ((erratumThr10ConvGraph.subdigraph T).adjMatrix_nonneg _ z)
            ((erratumThr10ConvGraph.subdigraph T).adjMatrix_nonneg z _))
          ⟨⟨1, h1⟩, Finset.mem_univ _, by norm_num [B, subdigraph_weight]⟩
    let r : T → ℝ := fun z ↦ if z.1 = 1 then 2 else 1
    have hmul : B *ᵥ r = (1 : ℝ) • r := by
      ext z
      have huniv : (Finset.univ : Finset T) = {⟨1, h1⟩, ⟨2, h2⟩} := by
        ext w; simp [huniq w]
      have hne12 : (⟨1, h1⟩ : T) ≠ ⟨2, h2⟩ := fun h ↦ by
        have h' := congrArg Subtype.val h; norm_num at h'
      have hsum : ∑ w : T, B z w * r w =
          B z ⟨1, h1⟩ * r ⟨1, h1⟩ + B z ⟨2, h2⟩ * r ⟨2, h2⟩ := by
        rw [huniv, Finset.sum_pair hne12]
      change ∑ w : T, B z w * r w = (1 : ℝ) * r z
      rw [hsum]
      rcases huniq z with rfl | rfl <;> norm_num [r, B, subdigraph_weight]
    rw [spectralRadius_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hB_irr zero_le_one
      (fun z ↦ by rcases huniq z with rfl | rfl <;> norm_num [r]) hmul
  rw [spectralRadius_eq_max_of_isFinalSet hfin, hTc_sr, hT_sr]
  norm_num

private theorem erratumThr10ConvGraph_isUmbrella : erratumThr10ConvGraph.IsUmbrella := by
  classical
  have hsr := erratumThr10ConvGraph_spectralRadius
  have hρ : 0 < erratumThr10ConvGraph.spectralRadius := hsr.symm ▸ one_pos
  obtain ⟨hacc0, hacc1, hacc2⟩ := erratumThr10ConvGraph_accessClass
  have hnot_basic0 : ¬ erratumThr10ConvGraph.IsBasicClass ({0} : Set (Fin 3)) := by
    intro hb
    let _ : Fintype ({0} : Set (Fin 3)) := Fintype.ofFinite _
    have h0sr : (erratumThr10ConvGraph.subdigraph ({0} : Set (Fin 3))).spectralRadius = 0 := by
      rw [spectralRadius_subdigraph_singleton]; norm_num
    have h0sr' := ((erratumThr10ConvGraph.isBasicClass_iff_of_fintype _).mp hb).2
    linarith
  have hnot_fin0 : ¬ erratumThr10ConvGraph.IsFinalClass ({0} : Set (Fin 3)) := by
    rw [isFinalClass_iff_isFinalSet]
    rintro ⟨_, hfin⟩
    have h01 : erratumThr10ConvGraph.HasAccess 0 1 :=
      erratumThr10ConvGraph.hasAccess_of_edge
        ((erratumThr10ConvGraph.edge_iff 0 1).mpr (by norm_num))
    have h1 := (erratumThr10ConvGraph.isFinalSet_def _).mp hfin 0 rfl 1 h01
    simp at h1
  have hfin12 : erratumThr10ConvGraph.IsFinalClass ({1, 2} : Set (Fin 3)) :=
    isFinalClass_iff_isFinalSet.mpr
      ⟨(erratumThr10ConvGraph.isAccessClass_def _).mpr ⟨1, hacc1.symm⟩,
        erratumThr10ConvGraph_isFinalSet_tail⟩
  have hbasic12 : erratumThr10ConvGraph.IsBasicClass ({1, 2} : Set (Fin 3)) := by
    let _ : Fintype ({1, 2} : Set (Fin 3)) := Fintype.ofFinite _
    obtain ⟨B, hB⟩ := exists_isBasicClass erratumThr10ConvGraph
    obtain ⟨x, hx⟩ := (erratumThr10ConvGraph.isAccessClass_def B).mp
      ((erratumThr10ConvGraph.isBasicClass_def B).mp hB).1
    have hBx : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
    rcases hBx with rfl | rfl | rfl
    · rw [hacc0] at hx; subst hx; exact absurd hB hnot_basic0
    · rw [hacc1] at hx; subst hx; exact hB
    · rw [hacc2] at hx; subst hx; exact hB
  refine (erratumThr10ConvGraph.isUmbrella_def).mpr ⟨hρ, fun D ↦ ?_⟩
  constructor
  · intro hD
    obtain ⟨x, rfl⟩ := (erratumThr10ConvGraph.isAccessClass_def D).mp
      ((erratumThr10ConvGraph.isBasicClass_def D).mp hD).1
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
    rcases hx with rfl | rfl | rfl
    · rw [hacc0] at hD; exact absurd hD hnot_basic0
    · rw [hacc1]; exact hfin12
    · rw [hacc2]; exact hfin12
  · intro hD
    obtain ⟨x, rfl⟩ := (erratumThr10ConvGraph.isAccessClass_def D).mp
      ((erratumThr10ConvGraph.isFinalClass_def D).mp hD).1
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
    rcases hx with rfl | rfl | rfl
    · rw [hacc0] at hD; exact absurd hD hnot_fin0
    · rw [hacc1]; exact hbasic12
    · rw [hacc2]; exact hbasic12

private theorem erratumThr10ConvGraph_period_dvd_two :
    ∀ D : Set (Fin 3), erratumThr10ConvGraph.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D],
        (erratumThr10ConvGraph.subdigraph D).adjMatrix.matrixPeriod ∣ 2 := by
  intro D hD _ _
  obtain ⟨hacc0, _, _⟩ := erratumThr10ConvGraph_accessClass
  have h0notin : (0 : Fin 3) ∉ D := fun h0 ↦ by
    have hD0 : D = ({0} : Set (Fin 3)) :=
      (((erratumThr10ConvGraph.isBasicClass_def D).mp hD).1.eq_accessClass h0).trans hacc0
    have h0sr : (erratumThr10ConvGraph.subdigraph D).spectralRadius = 0 := by
      let e : D ≃ ({0} : Set (Fin 3)) :=
        ⟨fun z ↦ ⟨z.1, hD0 ▸ z.2⟩, fun w ↦ ⟨w.1, hD0.symm ▸ w.2⟩,
         fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
      exact (spectralRadius_eq_of_equiv
        (W₂ := erratumThr10ConvGraph.subdigraph ({0} : Set (Fin 3))) e fun _ _ ↦ by
        simp [e, subdigraph_weight]).trans (by
          rw [spectralRadius_subdigraph_singleton]; norm_num)
    have hsr1 := ((erratumThr10ConvGraph.isBasicClass_iff_of_fintype D).mp hD).2
    linarith [erratumThr10ConvGraph_spectralRadius]
  have h12 : erratumThr10ConvGraph.HasAccess 1 2 :=
    erratumThr10ConvGraph.hasAccess_of_edge ((erratumThr10ConvGraph.edge_iff 1 2).mpr (by norm_num))
  have h21 : erratumThr10ConvGraph.HasAccess 2 1 :=
    erratumThr10ConvGraph.hasAccess_of_edge ((erratumThr10ConvGraph.edge_iff 2 1).mpr (by norm_num))
  have h1D : (1 : Fin 3) ∈ D := by
    obtain ⟨x, hx⟩ := ((erratumThr10ConvGraph.isBasicClass_def D).mp hD).1.nonempty
    fin_cases x
    · exact absurd hx h0notin
    · exact hx
    · rw [((erratumThr10ConvGraph.isBasicClass_def D).mp hD).1.eq_accessClass hx,
        erratumThr10ConvGraph.mem_accessClass_iff, erratumThr10ConvGraph.communicates_def]
      exact ⟨h21, h12⟩
  have h2D : (2 : Fin 3) ∈ D := by
    rw [((erratumThr10ConvGraph.isBasicClass_def D).mp hD).1.eq_accessClass h1D,
      erratumThr10ConvGraph.mem_accessClass_iff, erratumThr10ConvGraph.communicates_def]
    exact ⟨h12, h21⟩
  have hρ : 0 < erratumThr10ConvGraph.spectralRadius :=
    erratumThr10ConvGraph_spectralRadius.symm ▸ one_pos
  have hirr : (erratumThr10ConvGraph.subdigraph D).adjMatrix.IsIrreducible :=
    isIrreducible_subdigraph_of_pos_spectralRadius
      ((erratumThr10ConvGraph.isBasicClass_def D).mp hD).1
      (((erratumThr10ConvGraph.isBasicClass_iff_of_fintype D).mp hD).2.symm ▸ hρ)
  let x₁ : D := ⟨1, h1D⟩
  have hpow2 : 0 < ((erratumThr10ConvGraph.subdigraph D).adjMatrix ^ 2) x₁ x₁ := by
    rw [pow_two, Matrix.mul_apply]
    refine Finset.sum_pos' (fun z _ ↦ mul_nonneg
        ((erratumThr10ConvGraph.subdigraph D).adjMatrix_nonneg x₁ z)
        ((erratumThr10ConvGraph.subdigraph D).adjMatrix_nonneg z x₁))
      ⟨⟨2, h2D⟩, Finset.mem_univ _, by norm_num [x₁, subdigraph_weight]⟩
  rw [Matrix.matrixPeriod_eq_statePeriod hirr x₁]
  exact Matrix.statePeriod_dvd_of_pow_pos (by omega) hpow2

private theorem erratumThr10ConvGraph_pow2_residual :
    (erratumThr10ConvGraph.powDigraph 2).residualOrder = 1 ∧
      (erratumThr10ConvGraph.powDigraph 2).residualMatrix =
        !![(0 : ℝ), 1, 2; 0, 1, 0; 0, 0, 1] := by
  have hsr : (erratumThr10ConvGraph.powDigraph 2).spectralRadius = 1 := by
    rw [powDigraph_spectralRadius _ (by norm_num), erratumThr10ConvGraph_spectralRadius, one_pow]
  have hadj : (erratumThr10ConvGraph.powDigraph 2).adjMatrix =
      !![(0 : ℝ), 1, 2; 0, 1, 0; 0, 0, 1] := by
    rw [powDigraph_adjMatrix, pow_two, erratumThr10ConvGraph_adjMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    !![1, s / (1 - s), 2 * s / (1 - s); 0, (1 - s)⁻¹, 0; 0, 0, (1 - s)⁻¹]
  let Θ : Matrix (Fin 3) (Fin 3) ℝ := !![(0 : ℝ), 1, 2; 0, 1, 0; 0, 0, 1]
  refine residualMatrix_eq_of_formula hsr Nat.one_pos M
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Θ]) ?_ ?_ ?_
  · intro h0
    have h := congrFun₂ h0 1 1
    norm_num [Θ] at h
  · intro s hs
    have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, hadj, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
      norm_num <;> field_simp [hne] <;> ring
  · let P : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
      !![(1 - s : ℝ), s, 2 * s; 0, 1, 0; 0, 0, 1]
    refine tendsto_smul_of_continuous P M (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      dsimp [P] <;> fun_prop) (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P, Θ])
      fun s hne i j ↦ by fin_cases i <;> fin_cases j <;> simp [P, M] <;> field_simp [hne]

/-- **Erratum 2b (`thr:10`, converse failure)**: `erratumThr10ConvGraph` is an umbrella digraph of
spectral radius `1` and basic-class period `2` with `umbrellaBeta 2 0 (i % 2) = 3` constant for
all `i : ℕ`, YET `(uniformProbMeasure 0 k)` fails to converge weakly (its `2 * m` and `2 * m + 1`
subsequences on cylinder `(0, 1)` converge to `2 / 3 ≠ 1 / 3`). -/
theorem thr10_counterexample_converse :
    erratumThr10ConvGraph.IsUmbrella ∧
      erratumThr10ConvGraph.spectralRadius = 1 ∧
      (∀ D : Set (Fin 3), erratumThr10ConvGraph.IsBasicClass D →
        ∀ [Fintype D] [DecidableEq D],
          (erratumThr10ConvGraph.subdigraph D).adjMatrix.matrixPeriod ∣ 2) ∧
      (∀ i : ℕ, erratumThr10ConvGraph.umbrellaBeta 2 0 (i % 2) = 3) ∧
      (∀ i j : ℕ,
        erratumThr10ConvGraph.umbrellaBeta 2 0 (i % 2) =
          erratumThr10ConvGraph.umbrellaBeta 2 0 (j % 2)) ∧
      (∃ u : FinPathFrom erratumThr10ConvGraph 0,
        Tendsto (fun m : ℕ ↦ (erratumThr10ConvGraph.uniformMeasure 0 (2 * m)).real (UpCylinder u))
          atTop (𝓝 (2 / 3)) ∧
        Tendsto (fun m : ℕ ↦
            (erratumThr10ConvGraph.uniformMeasure 0 (2 * m + 1)).real (UpCylinder u))
          atTop (𝓝 (1 / 3))) ∧
      ¬ ∃ ν : ProbabilityMeasure (PathSpace erratumThr10ConvGraph 0),
        Tendsto (erratumThr10ConvGraph.uniformProbMeasure 0) atTop (𝓝 ν) := by
  have hW := erratumThr10ConvGraph_isUmbrella
  have hsr := erratumThr10ConvGraph_spectralRadius
  have hres := erratumThr10ConvGraph_pow2_residual.2
  have hb00 : erratumThr10ConvGraph.umbrellaBeta 2 0 0 = 3 := by
    rw [umbrellaBeta_apply, hres, hsr]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hb01 : erratumThr10ConvGraph.umbrellaBeta 2 0 1 = 3 := by
    rw [umbrellaBeta_apply, hres, hsr]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, erratumThr10ConvGraph_adjMatrix]
  have hb10 : erratumThr10ConvGraph.umbrellaBeta 2 1 0 = 1 := by
    rw [umbrellaBeta_apply, hres, hsr]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hb11 : erratumThr10ConvGraph.umbrellaBeta 2 1 1 = 2 := by
    rw [umbrellaBeta_apply, hres, hsr]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, erratumThr10ConvGraph_adjMatrix]
  have hbeta_const : ∀ i : ℕ, erratumThr10ConvGraph.umbrellaBeta 2 0 (i % 2) = 3 := fun i ↦ by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rw [hi]
    · exact hb00
    · exact hb01
  have h01_edge : erratumThr10ConvGraph.Edge 0 1 :=
    (erratumThr10ConvGraph.edge_iff 0 1).mpr (by norm_num)
  let u : FinPathFrom erratumThr10ConvGraph 0 := ⟨FinPath.ofEdge h01_edge, FinPath.ofEdge_initial _⟩
  have hlen : u.1.length = 1 := FinPath.ofEdge_length h01_edge
  have hfin : u.1.final = 1 := FinPath.ofEdge_final h01_edge
  have hwt : u.1.pathWeight = 1 := by simp [u]
  have hmod0 : Int.natMod ((0 : ℕ) - (1 : ℕ)) (2 : ℕ) = 1 := by decide
  have hmod1 : Int.natMod ((1 : ℕ) - (1 : ℕ)) (2 : ℕ) = 0 := by decide
  have hsub0 :
      Tendsto (fun m : ℕ ↦ (erratumThr10ConvGraph.uniformMeasure 0 (2 * m)).real (UpCylinder u))
        atTop (𝓝 (2 / 3)) := by
    have h := erratumThr10ConvGraph.tendsto_uniformMeasure_subseq hW (by norm_num : 0 < 2)
      erratumThr10ConvGraph_period_dvd_two 0 0 u
    have hlim_eq :
        erratumThr10ConvGraph.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
            (erratumThr10ConvGraph.umbrellaBeta 2 u.1.final
                (Int.natMod (((0 : ℕ) : ℤ) - (u.1.length : ℤ)) (2 : ℕ)) /
              erratumThr10ConvGraph.umbrellaBeta 2 0 (0 % 2)) =
          2 / 3 := by
      rw [hlen, hfin, hwt, hsr, hmod0, Nat.zero_mod, hb11, hb00]
      norm_num
    rw [hlim_eq] at h
    exact h.congr fun m ↦ by simp [mul_comm]
  have hsub1 :
      Tendsto (fun m : ℕ ↦
          (erratumThr10ConvGraph.uniformMeasure 0 (2 * m + 1)).real (UpCylinder u))
        atTop (𝓝 (1 / 3)) := by
    have h := erratumThr10ConvGraph.tendsto_uniformMeasure_subseq hW (by norm_num : 0 < 2)
      erratumThr10ConvGraph_period_dvd_two 0 1 u
    have hlim_eq :
        erratumThr10ConvGraph.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
            (erratumThr10ConvGraph.umbrellaBeta 2 u.1.final
                (Int.natMod (((1 : ℕ) : ℤ) - (u.1.length : ℤ)) (2 : ℕ)) /
              erratumThr10ConvGraph.umbrellaBeta 2 0 (1 % 2)) =
          1 / 3 := by
      rw [hlen, hfin, hwt, hsr, hmod1, Nat.one_mod, hb10, hb01]
      norm_num
    rw [hlim_eq] at h
    exact h.congr fun m ↦ by simp [mul_comm]
  have hnot : ¬ ∃ ν : ProbabilityMeasure (PathSpace erratumThr10ConvGraph 0),
      Tendsto (erratumThr10ConvGraph.uniformProbMeasure 0) atTop (𝓝 ν) := by
    rw [erratumThr10ConvGraph.tendsto_uniformMeasure_iff_of_isUmbrella hW (by norm_num : 0 < 2)
      erratumThr10ConvGraph_period_dvd_two 0]
    intro hall
    have hu := hall u 0 1
    rw [hlen, hfin, hmod0, hmod1, Nat.zero_mod, Nat.one_mod, hb11, hb00, hb10, hb01] at hu
    norm_num at hu
  exact ⟨hW, hsr, erratumThr10ConvGraph_period_dvd_two, hbeta_const,
    fun i j ↦ (hbeta_const i).trans (hbeta_const j).symm, ⟨u, hsub0, hsub1⟩, hnot⟩

end ErratumThr10

/-! ### 4. Erratum 3 (`rem:3`, line 728) -/

section ErratumRem3

/-- 5-vertex height-2 weighted digraph with weights `1` on `(0,1), (0,2), (1,1), (2,2), (3,3),
(4,4), (1,3), (1,4), (2,4)` and `0` elsewhere (`rem:3` counterexample and `nonvacuity` witness). -/
def erratumRem3Graph : WeightedDigraph (Fin 5) where
  weight := ![![0, 1, 1, 0, 0],
              ![0, 1, 0, 1, 1],
              ![0, 0, 1, 0, 1],
              ![0, 0, 0, 1, 0],
              ![0, 0, 0, 0, 1]]
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

theorem erratumRem3Graph_def :
    erratumRem3Graph =
      ⟨![![0, 1, 1, 0, 0],
         ![0, 1, 0, 1, 1],
         ![0, 0, 1, 0, 1],
         ![0, 0, 0, 1, 0],
         ![0, 0, 0, 0, 1]],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩ := by rfl

@[simp]
theorem erratumRem3Graph_weight (i j : Fin 5) :
    erratumRem3Graph.weight i j =
      !![(0 : ℝ), 1, 1, 0, 0;
         0, 1, 0, 1, 1;
         0, 0, 1, 0, 1;
         0, 0, 0, 1, 0;
         0, 0, 0, 0, 1] i j := by rfl

private theorem erratumRem3Graph_adjMatrix :
    erratumRem3Graph.adjMatrix =
      !![(0 : ℝ), 1, 1, 0, 0;
         0, 1, 0, 1, 1;
         0, 0, 1, 0, 1;
         0, 0, 0, 1, 0;
         0, 0, 0, 0, 1] := by
  ext i j
  rw [adjMatrix_apply]
  rfl

private theorem erratumRem3Graph_edge_le (i j : Fin 5) (h : erratumRem3Graph.Edge i j) :
    i ≤ j := by
  rw [erratumRem3Graph.edge_iff, erratumRem3Graph_weight] at h
  fin_cases i <;> fin_cases j <;> norm_num at h <;> decide

theorem erratumRem3Graph_spectralRadius : erratumRem3Graph.spectralRadius = 1 := by
  rw [spectralRadius_eq_sup_diag_of_edge_le erratumRem3Graph_edge_le]
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ by fin_cases x <;> norm_num) ?_
  exact le_trans (by norm_num) (Finset.le_sup' (fun x : Fin 5 ↦ erratumRem3Graph.weight x x)
    (Finset.mem_univ (1 : Fin 5)))

theorem erratumRem3Graph_forall_hasAccess : ∀ y : Fin 5, erratumRem3Graph.HasAccess 0 y := by
  have h01 : erratumRem3Graph.HasAccess 0 1 :=
    erratumRem3Graph.hasAccess_of_edge ((erratumRem3Graph.edge_iff 0 1).mpr (by norm_num))
  have h02 : erratumRem3Graph.HasAccess 0 2 :=
    erratumRem3Graph.hasAccess_of_edge ((erratumRem3Graph.edge_iff 0 2).mpr (by norm_num))
  have h13 : erratumRem3Graph.HasAccess 1 3 :=
    erratumRem3Graph.hasAccess_of_edge ((erratumRem3Graph.edge_iff 1 3).mpr (by norm_num))
  have h14 : erratumRem3Graph.HasAccess 1 4 :=
    erratumRem3Graph.hasAccess_of_edge ((erratumRem3Graph.edge_iff 1 4).mpr (by norm_num))
  intro y
  fin_cases y
  · exact erratumRem3Graph.hasAccess_refl 0
  · exact h01
  · exact h02
  · exact h01.trans h13
  · exact h01.trans h14

theorem erratumRem3Graph_residual :
    erratumRem3Graph.residualOrder = 2 ∧
      erratumRem3Graph.residualMatrix =
        !![(0 : ℝ), 0, 0, 1, 2;
           0, 0, 0, 1, 1;
           0, 0, 0, 0, 1;
           0, 0, 0, 0, 0;
           0, 0, 0, 0, 0] := by
  let M : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun s ↦
    !![1, s / (1 - s), s / (1 - s), s ^ 2 / (1 - s) ^ 2, 2 * s ^ 2 / (1 - s) ^ 2;
       0, (1 - s)⁻¹, 0, s / (1 - s) ^ 2, s / (1 - s) ^ 2;
       0, 0, (1 - s)⁻¹, 0, s / (1 - s) ^ 2;
       0, 0, 0, (1 - s)⁻¹, 0;
       0, 0, 0, 0, (1 - s)⁻¹]
  let Θ : Matrix (Fin 5) (Fin 5) ℝ :=
    !![(0 : ℝ), 0, 0, 1, 2;
       0, 0, 0, 1, 1;
       0, 0, 0, 0, 1;
       0, 0, 0, 0, 0;
       0, 0, 0, 0, 0]
  refine residualMatrix_eq_of_formula erratumRem3Graph_spectralRadius (by norm_num : 0 < 2) M
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Θ]) ?_ ?_ ?_
  · intro h0
    have h := congrFun₂ h0 0 3
    norm_num [Θ] at h
  · intro s hs
    have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, erratumRem3Graph_adjMatrix, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_five, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
      norm_num <;> field_simp [hne] <;> ring
  · let P : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun s ↦
      !![(1 - s) ^ 2, s * (1 - s), s * (1 - s), s ^ 2, 2 * s ^ 2;
         0, 1 - s, 0, s, s;
         0, 0, 1 - s, 0, s;
         0, 0, 0, 1 - s, 0;
         0, 0, 0, 0, 1 - s]
    refine tendsto_smul_of_continuous P M (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      dsimp [P] <;> fun_prop) (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P, Θ])
      fun s hne i j ↦ by fin_cases i <;> fin_cases j <;> simp [P, M] <;> field_simp [hne]

theorem erratumRem3Graph_isAperiodicClass :
    ∀ D : Set (Fin 5), erratumRem3Graph.IsBasicClass D → erratumRem3Graph.IsAperiodicClass D := by
  intro D hD
  obtain ⟨x, rfl, hwx⟩ :=
    (isBasicClass_iff_singleton_of_edge_le erratumRem3Graph_edge_le D).mp hD
  have hw_pos : 0 < erratumRem3Graph.weight x x := by
    rw [hwx, erratumRem3Graph_spectralRadius]; exact one_pos
  exact isAperiodicClass_singleton_of_pos ((erratumRem3Graph.isBasicClass_def _).mp hD).1 hw_pos

theorem erratumRem3Graph_mem_spannedUmbrellaVertices_iff (y : Fin 5) :
    y ∈ erratumRem3Graph.spannedUmbrellaVertices 0 ↔ y = 0 ∨ y = 1 ∨ y = 2 := by
  have hρ : 0 < erratumRem3Graph.spectralRadius := erratumRem3Graph_spectralRadius.symm ▸ one_pos
  rw [← erratumRem3Graph.boltzmannLimitVec_pos_iff hρ erratumRem3Graph_forall_hasAccess y,
    boltzmannLimitVec_apply, erratumRem3Graph_residual.2]
  fin_cases y <;> norm_num [Fin.sum_univ_five]

private def rem3UmbrellaFin3 : WeightedDigraph (Fin 3) where
  weight := ![![0, 1, 1], ![0, 1, 0], ![0, 0, 1]]
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

private theorem rem3UmbrellaFin3_edge_le (i j : Fin 3) (h : rem3UmbrellaFin3.Edge i j) :
    i ≤ j := by
  rw [rem3UmbrellaFin3.edge_iff] at h
  fin_cases i <;> fin_cases j <;> norm_num [rem3UmbrellaFin3] at h <;> decide

private theorem rem3UmbrellaFin3_spectralRadius : rem3UmbrellaFin3.spectralRadius = 1 := by
  rw [spectralRadius_eq_sup_diag_of_edge_le rem3UmbrellaFin3_edge_le]
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ by fin_cases x <;> norm_num [rem3UmbrellaFin3])
    ?_
  exact le_trans (by norm_num [rem3UmbrellaFin3]) (Finset.le_sup'
    (fun x : Fin 3 ↦ rem3UmbrellaFin3.weight x x) (Finset.mem_univ (1 : Fin 3)))

private theorem rem3UmbrellaFin3_residual :
    rem3UmbrellaFin3.residualOrder = 1 ∧
      rem3UmbrellaFin3.residualMatrix = !![(0 : ℝ), 1, 1; 0, 1, 0; 0, 0, 1] := by
  have hadj : rem3UmbrellaFin3.adjMatrix = !![(0 : ℝ), 1, 1; 0, 1, 0; 0, 0, 1] := by
    ext i j; rw [adjMatrix_apply]; rfl
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    !![1, s / (1 - s), s / (1 - s); 0, (1 - s)⁻¹, 0; 0, 0, (1 - s)⁻¹]
  let Θ : Matrix (Fin 3) (Fin 3) ℝ := !![(0 : ℝ), 1, 1; 0, 1, 0; 0, 0, 1]
  refine residualMatrix_eq_of_formula rem3UmbrellaFin3_spectralRadius Nat.one_pos M
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Θ]) ?_ ?_ ?_
  · intro h0
    have h := congrFun₂ h0 1 1
    norm_num [Θ] at h
  · intro s hs
    have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, hadj, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
      norm_num <;> field_simp [hne] <;> ring
  · let P : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ !![(1 - s : ℝ), s, s; 0, 1, 0; 0, 0, 1]
    refine tendsto_smul_of_continuous P M (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      dsimp [P] <;> fun_prop) (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P, Θ])
      fun s hne i j ↦ by fin_cases i <;> fin_cases j <;> simp [P, M] <;> field_simp [hne]

/-- **Erratum 3 (`rem:3`)**: on `erratumRem3Graph`, `U := spannedUmbrella 0` is an umbrella
digraph of spectral radius `1`, yet the kernel from `U.residualMatrix` gives `1 / 2 ≠ 2 / 3`
(and the literal printed ratio in `rem:3` gives `1 ≠ 2 / 3`). -/
theorem rem3_counterexample :
    let _ : Fintype (erratumRem3Graph.spannedUmbrellaVertices 0) := Fintype.ofFinite _
    let _ : DecidableEq (erratumRem3Graph.spannedUmbrellaVertices 0) := Classical.decEq _
    let h0 : (0 : Fin 5) ∈ erratumRem3Graph.spannedUmbrellaVertices 0 :=
      (erratumRem3Graph_mem_spannedUmbrellaVertices_iff 0).mpr (Or.inl rfl)
    let h1 : (1 : Fin 5) ∈ erratumRem3Graph.spannedUmbrellaVertices 0 :=
      (erratumRem3Graph_mem_spannedUmbrellaVertices_iff 1).mpr (Or.inr (Or.inl rfl))
    let U := erratumRem3Graph.spannedUmbrella 0
    erratumRem3Graph.spectralRadius = 1 ∧
      0 < erratumRem3Graph.spectralRadius ∧
      (∀ y : Fin 5, erratumRem3Graph.HasAccess 0 y) ∧
      (0 : Fin 5) ∈ erratumRem3Graph.spannedUmbrellaVertices 0 ∧
      (1 : Fin 5) ∈ erratumRem3Graph.spannedUmbrellaVertices 0 ∧
      U.spectralRadius = 1 ∧
      0 < U.spectralRadius ∧
      U.IsUmbrella ∧
      erratumRem3Graph.cocycleKernel erratumRem3Graph.spectralRadius
        erratumRem3Graph.boltzmannLimitCocycle 0 1 = 2 / 3 ∧
      U.cocycleKernel U.spectralRadius U.boltzmannLimitCocycle ⟨0, h0⟩ ⟨1, h1⟩ = 1 / 2 ∧
      U.cocycleKernel U.spectralRadius U.boltzmannLimitCocycle ⟨0, h0⟩ ⟨1, h1⟩ ≠
        erratumRem3Graph.cocycleKernel erratumRem3Graph.spectralRadius
          erratumRem3Graph.boltzmannLimitCocycle 0 1 ∧
      U.spectralRadius⁻¹ * U.weight ⟨0, h0⟩ ⟨1, h1⟩ *
          (U.boltzmannLimitVec ⟨1, h1⟩ / U.boltzmannLimitVec ⟨1, h1⟩) = 1 ∧
      (1 : ℝ) ≠ 2 / 3 := by
  intro _ _ h0 h1 U
  have hsr := erratumRem3Graph_spectralRadius
  have hρ : 0 < erratumRem3Graph.spectralRadius := hsr.symm ▸ one_pos
  have hacc := erratumRem3Graph_forall_hasAccess
  have hγ : erratumRem3Graph.gamma 0 = 1 :=
    (gamma_eq_spectralRadius_of_forall_hasAccess hacc).trans hsr
  have hγ_pos : 0 < erratumRem3Graph.gamma 0 := hγ.symm ▸ one_pos
  have hU_sr : U.spectralRadius = 1 := (spannedUmbrella_spectralRadius 0 hγ_pos).trans hγ
  have hU_ρ : 0 < U.spectralRadius := hU_sr.symm ▸ one_pos
  have hU_umb : U.IsUmbrella := spannedUmbrella_isUmbrella 0 hγ_pos
  have hq : erratumRem3Graph.cocycleKernel erratumRem3Graph.spectralRadius
      erratumRem3Graph.boltzmannLimitCocycle 0 1 = 2 / 3 := by
    rw [cocycleKernel_def, boltzmannLimitCocycle_apply, boltzmannLimitVec_apply,
      boltzmannLimitVec_apply, erratumRem3Graph_residual.2, hsr]
    norm_num [Fin.sum_univ_five]
  let e : erratumRem3Graph.spannedUmbrellaVertices 0 ≃ Fin 3 :=
    ⟨fun x ↦ ⟨x.1.1, by
        have hx := (erratumRem3Graph_mem_spannedUmbrellaVertices_iff x.1).mp x.2
        rcases hx with h | h | h <;> simp [h]⟩,
     fun i ↦ ⟨⟨i.1, by omega⟩, (erratumRem3Graph_mem_spannedUmbrellaVertices_iff _).mpr <| by
        fin_cases i <;> simp⟩,
     fun ⟨_, _⟩ ↦ Subtype.ext (by ext; rfl),
     fun _ ↦ by ext; rfl⟩
  have he : ∀ a b : erratumRem3Graph.spannedUmbrellaVertices 0,
      U.weight a b = rem3UmbrellaFin3.weight (e a) (e b) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' := (erratumRem3Graph_mem_spannedUmbrellaVertices_iff a).mp ha
    have hb' := (erratumRem3Graph_mem_spannedUmbrellaVertices_iff b).mp hb
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      norm_num [U, spannedUmbrella_def, subdigraph_weight, rem3UmbrellaFin3, e]
  have hU_res := (residual_eq_of_equiv e he
    (rem3UmbrellaFin3_spectralRadius.symm ▸ one_pos)).2
  have hU_vec0 : U.boltzmannLimitVec ⟨0, h0⟩ = 2 := by
    rw [boltzmannLimitVec_apply]
    have hsum := Fintype.sum_equiv e
      (fun y ↦ U.residualMatrix ⟨0, h0⟩ y)
      (fun j ↦ rem3UmbrellaFin3.residualMatrix 0 j)
      fun y ↦ by simpa [e] using hU_res ⟨0, h0⟩ y
    rw [hsum, rem3UmbrellaFin3_residual.2]
    norm_num [Fin.sum_univ_three]
  have hU_vec1 : U.boltzmannLimitVec ⟨1, h1⟩ = 1 := by
    rw [boltzmannLimitVec_apply]
    have hsum := Fintype.sum_equiv e
      (fun y ↦ U.residualMatrix ⟨1, h1⟩ y)
      (fun j ↦ rem3UmbrellaFin3.residualMatrix 1 j)
      fun y ↦ by simpa [e] using hU_res ⟨1, h1⟩ y
    rw [hsum, rem3UmbrellaFin3_residual.2]
    norm_num [Fin.sum_univ_three]
  have hqU : U.cocycleKernel U.spectralRadius U.boltzmannLimitCocycle ⟨0, h0⟩ ⟨1, h1⟩ = 1 / 2 := by
    rw [cocycleKernel_def, boltzmannLimitCocycle_apply, hU_sr, hU_vec0, hU_vec1]
    norm_num [U, spannedUmbrella_def, subdigraph_weight]
  have hlit : U.spectralRadius⁻¹ * U.weight ⟨0, h0⟩ ⟨1, h1⟩ *
      (U.boltzmannLimitVec ⟨1, h1⟩ / U.boltzmannLimitVec ⟨1, h1⟩) = 1 := by
    rw [hU_sr, hU_vec1]
    norm_num [U, spannedUmbrella_def, subdigraph_weight]
  exact ⟨hsr, hρ, hacc, h0, h1, hU_sr, hU_ρ, hU_umb, hq, hqU,
    by rw [hqU, hq]; norm_num, hlit, by norm_num⟩

end ErratumRem3

/-! ### 5. Erratum 4 (§4.2 eq. `(16)`, line 614) -/

section ErratumEq16

/-- 4-vertex weighted digraph with weights `1` on `(0,0), (1,1), (2,2), (3,3), (0,3), (1,3), (2,3)`
and `0` elsewhere (§4.2 eq. `(16)` counterexample). -/
def erratumEq16Graph : WeightedDigraph (Fin 4) where
  weight := ![![1, 0, 0, 1],
              ![0, 1, 0, 1],
              ![0, 0, 1, 1],
              ![0, 0, 0, 1]]
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

theorem erratumEq16Graph_def :
    erratumEq16Graph =
      ⟨![![1, 0, 0, 1],
         ![0, 1, 0, 1],
         ![0, 0, 1, 1],
         ![0, 0, 0, 1]],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩ := by rfl

@[simp]
theorem erratumEq16Graph_weight (i j : Fin 4) :
    erratumEq16Graph.weight i j =
      !![(1 : ℝ), 0, 0, 1;
         0, 1, 0, 1;
         0, 0, 1, 1;
         0, 0, 0, 1] i j := by rfl

private theorem erratumEq16Graph_edge_le (i j : Fin 4) (h : erratumEq16Graph.Edge i j) :
    i ≤ j := by
  rw [erratumEq16Graph.edge_iff, erratumEq16Graph_weight] at h
  fin_cases i <;> fin_cases j <;> norm_num at h <;> decide

private theorem erratumEq16Graph_hasAccess_of_ne {i j : Fin 4}
    (h : erratumEq16Graph.HasAccess i j) (hne : i ≠ j) : j = 3 := by
  rw [erratumEq16Graph.hasAccess_def] at h
  induction h with
  | refl => exact absurd rfl hne
  | @tail b c _ hbc ih =>
    rw [erratumEq16Graph.edge_iff, erratumEq16Graph_weight] at hbc
    fin_cases b <;> fin_cases c <;> norm_num at hbc <;> first | rfl | exact ih hne

private theorem erratumEq16Graph_hasAccess_three {j : Fin 4}
    (h : erratumEq16Graph.HasAccess 3 j) : j = 3 := by
  by_contra hne
  exact hne (erratumEq16Graph_hasAccess_of_ne h (Ne.symm hne))

private theorem erratumEq16Graph_height : erratumEq16Graph.height = 2 := by
  have hsr : erratumEq16Graph.spectralRadius = 1 := by
    rw [spectralRadius_eq_sup_diag_of_edge_le erratumEq16Graph_edge_le]
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ by fin_cases x <;> norm_num) ?_
    exact le_trans (by norm_num) (Finset.le_sup' (fun x : Fin 4 ↦ erratumEq16Graph.weight x x)
      (Finset.mem_univ (0 : Fin 4)))
  have h0_basic : erratumEq16Graph.IsBasicClass ({0} : Set (Fin 4)) :=
    (isBasicClass_iff_singleton_of_edge_le erratumEq16Graph_edge_le {0}).mpr ⟨0, rfl, by simp [hsr]⟩
  have h3_basic : erratumEq16Graph.IsBasicClass ({3} : Set (Fin 4)) :=
    (isBasicClass_iff_singleton_of_edge_le erratumEq16Graph_edge_le {3}).mpr ⟨3, rfl, by simp [hsr]⟩
  have h03 : erratumEq16Graph.ClassAccess ({0} : Set (Fin 4)) {3} :=
    (erratumEq16Graph.classAccess_def _ _).mpr ⟨0, rfl, 3, rfl,
      erratumEq16Graph.hasAccess_of_edge ((erratumEq16Graph.edge_iff 0 3).mpr (by norm_num))⟩
  have hchain : erratumEq16Graph.IsBasicChain [({0} : Set (Fin 4)), {3}] :=
    (erratumEq16Graph.isBasicChain_def _).mpr ⟨by simp, fun B hB ↦ by
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact h0_basic
        · rw [List.mem_singleton.mp hB']; exact h3_basic,
      List.isChain_cons_cons.mpr ⟨⟨by simp [Set.ext_iff], h03⟩, List.isChain_singleton _⟩⟩
  refine le_antisymm ?_ (by simpa using hchain.length_le_height)
  rw [erratumEq16Graph.height_def]
  refine csSup_le' ?_
  rintro n ⟨L, hL, rfl⟩
  rcases L with _ | ⟨B₁, _ | ⟨B₂, _ | ⟨B₃, t''⟩⟩⟩
  · simp
  · simp
  · simp
  · exfalso
    obtain ⟨_, hbasic, hch⟩ := (erratumEq16Graph.isBasicChain_def _).mp hL
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch
    obtain ⟨x₁, rfl, _⟩ := (isBasicClass_iff_singleton_of_edge_le
      erratumEq16Graph_edge_le B₁).mp (hbasic B₁ (by simp))
    obtain ⟨x₂, rfl, _⟩ := (isBasicClass_iff_singleton_of_edge_le
      erratumEq16Graph_edge_le B₂).mp (hbasic B₂ (by simp))
    obtain ⟨x₃, rfl, _⟩ := (isBasicClass_iff_singleton_of_edge_le
      erratumEq16Graph_edge_le B₃).mp (hbasic B₃ (by simp))
    have hne12 : x₁ ≠ x₂ := fun h ↦ hch.1.1 (by rw [h])
    have hne23 : x₂ ≠ x₃ := fun h ↦ hch.2.1.1 (by rw [h])
    obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := (erratumEq16Graph.classAccess_def _ _).mp hch.1.2
    obtain ⟨b₂, hb₂, b₃, hb₃, hb₂₃⟩ := (erratumEq16Graph.classAccess_def _ _).mp hch.2.1.2
    rw [Set.mem_singleton_iff] at ha₁ ha₂ hb₂ hb₃
    rw [ha₁, ha₂] at ha₁₂
    rw [hb₂, hb₃] at hb₂₃
    have hx₂ : x₂ = 3 := erratumEq16Graph_hasAccess_of_ne ha₁₂ hne12
    subst hx₂
    exact hne23 (erratumEq16Graph_hasAccess_three hb₂₃).symm

private def eq16DcFin3 : WeightedDigraph (Fin 3) where
  weight := ![![1, 0, 1], ![0, 1, 1], ![0, 0, 1]]
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

private theorem eq16DcFin3_growthMatrix {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    eq16DcFin3.growthMatrix s =
      !![(1 - s)⁻¹, 0, s / (1 - s) ^ 2;
         0, (1 - s)⁻¹, s / (1 - s) ^ 2;
         0, 0, (1 - s)⁻¹] := by
  have hle : ∀ i j : Fin 3, eq16DcFin3.Edge i j → i ≤ j := fun i j h ↦ by
    rw [eq16DcFin3.edge_iff] at h
    fin_cases i <;> fin_cases j <;> norm_num [eq16DcFin3] at h <;> decide
  have hsr : eq16DcFin3.spectralRadius = 1 := by
    rw [spectralRadius_eq_sup_diag_of_edge_le hle]
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ by fin_cases x <;> norm_num [eq16DcFin3]) ?_
    exact le_trans (by norm_num [eq16DcFin3]) (Finset.le_sup'
      (fun x : Fin 3 ↦ eq16DcFin3.weight x x) (Finset.mem_univ (0 : Fin 3)))
  have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.ne'
  refine growthMatrix_eq_of_one_sub_smul_mul hs0 (hsr.symm ▸ by linarith) ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [eq16DcFin3, adjMatrix_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
    norm_num <;> field_simp [hne] <;> ring

/-- **Erratum 4 (§4.2 eq. `(16)`)**: on `erratumEq16Graph` with `D = {0}`, we are in Case 1b
(`height W = height (W|_{Dᶜ}) = 2`, `ρ(D) = ρ(W) = 1`). Literal eq. `(16)` gives `T̃ = Set.univ`
of height `2` (refuting `height(T̃) ≤ 1`), and `(1 - s) ^ (W.height - 1) * H_{Dᶜ}(s)_{1,3} → +∞`
as `s → 1⁻`, whereas the repaired `T* = reachableFromInCompl D` has height `1 ≤ W.height - 1`. -/
theorem eq16_counterexample :
    let _ : Fintype (erratumEq16Graph.reachableFromInCompl ({0} : Set (Fin 4))) :=
      Fintype.ofFinite _
    let D : Set (Fin 4) := {0}
    let Ttilde : Set (Dᶜ : Set (Fin 4)) :=
      {y | ∃ x : (Dᶜ : Set (Fin 4)),
        (erratumEq16Graph.subdigraph Dᶜ).HasAccess y x ∧ erratumEq16Graph.HasAccess 0 x.1}
    let _ : Fintype Ttilde := Fintype.ofFinite _
    erratumEq16Graph.IsAccessClass D ∧
      erratumEq16Graph.IsFinalSet Dᶜ ∧
      erratumEq16Graph.spectralRadius = 1 ∧
      erratumEq16Graph.height = 2 ∧
      (erratumEq16Graph.subdigraph Dᶜ).height = 2 ∧
      Ttilde = Set.univ ∧
      ((erratumEq16Graph.subdigraph Dᶜ).subdigraph Ttilde).height = 2 ∧
      Tendsto (fun s : ℝ ↦
          (1 - 1⁻¹ * s) ^ (erratumEq16Graph.height - 1) *
            (erratumEq16Graph.subdigraph Dᶜ).growthMatrix s
              ⟨1, by simp [D]⟩ ⟨3, by simp [D]⟩)
        (nhdsWithin 1 (Set.Ioo 0 1)) atTop ∧
      ((erratumEq16Graph.subdigraph Dᶜ).subdigraph
        (erratumEq16Graph.reachableFromInCompl D)).height = 1 ∧
      ((erratumEq16Graph.subdigraph Dᶜ).subdigraph
        (erratumEq16Graph.reachableFromInCompl D)).height ≤ erratumEq16Graph.height - 1 := by
  intro _ D Ttilde _
  have haccD : erratumEq16Graph.IsAccessClass D :=
    (erratumEq16Graph.isAccessClass_def _).mpr
      ⟨0, (accessClass_eq_singleton_of_edge_le erratumEq16Graph_edge_le 0).symm⟩
  have hfinDc : erratumEq16Graph.IsFinalSet Dᶜ := by
    rw [erratumEq16Graph.isFinalSet_def]
    intro x hx y hxy hy0
    have hx0 : x = 0 := by
      rw [Set.mem_singleton_iff] at hy0
      subst hy0
      by_contra hne
      have := erratumEq16Graph_hasAccess_of_ne hxy hne
      simp at this
    exact hx (hx0 ▸ rfl)
  have hsr : erratumEq16Graph.spectralRadius = 1 := by
    rw [spectralRadius_eq_sup_diag_of_edge_le erratumEq16Graph_edge_le]
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ by fin_cases x <;> norm_num) ?_
    exact le_trans (by norm_num) (Finset.le_sup' (fun x : Fin 4 ↦ erratumEq16Graph.weight x x)
      (Finset.mem_univ (0 : Fin 4)))
  have hh := erratumEq16Graph_height
  have hDc_edge_le : ∀ x y : (Dᶜ : Set (Fin 4)),
      (erratumEq16Graph.subdigraph Dᶜ).Edge x y → x ≤ y := fun x y h ↦
    erratumEq16Graph_edge_le x.1 y.1 <| by
      simpa [WeightedDigraph.edge_iff, subdigraph_weight] using h
  have hDc_sr : (erratumEq16Graph.subdigraph Dᶜ).spectralRadius = 1 := by
    rw [spectralRadius_eq_sup_diag_of_edge_le hDc_edge_le]
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ by
        rcases x with ⟨x, hx⟩; fin_cases x <;> simp [D] at hx ⊢) ?_
    exact le_trans (by norm_num [subdigraph_weight]) (Finset.le_sup'
      (fun x : (Dᶜ : Set (Fin 4)) ↦ (erratumEq16Graph.subdigraph Dᶜ).weight x x)
      (Finset.mem_univ ⟨1, by simp [D]⟩))
  have hDc_height : (erratumEq16Graph.subdigraph Dᶜ).height = 2 := by
    have h1_basic : (erratumEq16Graph.subdigraph Dᶜ).IsBasicClass ({⟨1, by simp [D]⟩} :
        Set (Dᶜ : Set (Fin 4))) :=
      (isBasicClass_iff_singleton_of_edge_le hDc_edge_le _).mpr
        ⟨⟨1, by simp [D]⟩, rfl, by norm_num [hDc_sr, subdigraph_weight]⟩
    have h3_basic : (erratumEq16Graph.subdigraph Dᶜ).IsBasicClass ({⟨3, by simp [D]⟩} :
        Set (Dᶜ : Set (Fin 4))) :=
      (isBasicClass_iff_singleton_of_edge_le hDc_edge_le _).mpr
        ⟨⟨3, by simp [D]⟩, rfl, by norm_num [hDc_sr, subdigraph_weight]⟩
    have h13 : (erratumEq16Graph.subdigraph Dᶜ).ClassAccess
        ({⟨1, by simp [D]⟩} : Set (Dᶜ : Set (Fin 4))) {⟨3, by simp [D]⟩} :=
      ((erratumEq16Graph.subdigraph Dᶜ).classAccess_def _ _).mpr
        ⟨⟨1, by simp [D]⟩, rfl, ⟨3, by simp [D]⟩, rfl,
          (erratumEq16Graph.subdigraph Dᶜ).hasAccess_of_edge
            (((erratumEq16Graph.subdigraph Dᶜ).edge_iff _ _).mpr (by norm_num [subdigraph_weight]))⟩
    have hchain : (erratumEq16Graph.subdigraph Dᶜ).IsBasicChain
        [({⟨1, by simp [D]⟩} : Set (Dᶜ : Set (Fin 4))), {⟨3, by simp [D]⟩}] :=
      ((erratumEq16Graph.subdigraph Dᶜ).isBasicChain_def _).mpr ⟨by simp, fun B hB ↦ by
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact h1_basic
          · rw [List.mem_singleton.mp hB']; exact h3_basic,
        List.isChain_cons_cons.mpr ⟨⟨by simp [Set.ext_iff], h13⟩, List.isChain_singleton _⟩⟩
    exact le_antisymm ((height_subdigraph_le_of_isFinalSet hfinDc (hDc_sr.trans hsr.symm)).trans
      hh.le) (by simpa using hchain.length_le_height)
  have hTtilde_univ : Ttilde = Set.univ := by
    ext ⟨y, hy⟩
    simp only [Ttilde, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨⟨3, by simp [D]⟩, ?_,
      erratumEq16Graph.hasAccess_of_edge ((erratumEq16Graph.edge_iff 0 3).mpr (by norm_num))⟩
    fin_cases y
    · exact absurd rfl hy
    · exact (erratumEq16Graph.subdigraph Dᶜ).hasAccess_of_edge
        (((erratumEq16Graph.subdigraph Dᶜ).edge_iff _ _).mpr (by norm_num [subdigraph_weight]))
    · exact (erratumEq16Graph.subdigraph Dᶜ).hasAccess_of_edge
        (((erratumEq16Graph.subdigraph Dᶜ).edge_iff _ _).mpr (by norm_num [subdigraph_weight]))
    · exact (erratumEq16Graph.subdigraph Dᶜ).hasAccess_refl _
  have hTtilde_height : ((erratumEq16Graph.subdigraph Dᶜ).subdigraph Ttilde).height = 2 := by
    let e : Ttilde ≃ (Dᶜ : Set (Fin 4)) :=
      ⟨fun z ↦ z.1, fun w ↦ ⟨w, hTtilde_univ ▸ Set.mem_univ w⟩,
       fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
    exact (height_eq_of_equiv e fun _ _ ↦ by simp [e, subdigraph_weight]).trans hDc_height
  let eDc : (Dᶜ : Set (Fin 4)) ≃ Fin 3 :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x.1 - 1, by
        have hx1 : 1 ≤ x.1 := Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext h)
        omega⟩,
     fun i ↦ ⟨⟨i.1 + 1, by omega⟩, fun h ↦ by
        rw [Set.mem_singleton_iff, Fin.ext_iff] at h
        dsimp at h
        omega⟩,
     fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext (by
        have hx1 : 1 ≤ x.1 := Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext h)
        dsimp; omega)),
     fun i ↦ Fin.ext (Nat.add_sub_cancel i.1 1)⟩
  have heDc : ∀ a b : (Dᶜ : Set (Fin 4)),
      (erratumEq16Graph.subdigraph Dᶜ).weight a b = eq16DcFin3.weight (eDc a) (eDc b) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp_all [D]
    have hb' : b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> simp_all [D]
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      norm_num [subdigraph_weight, eq16DcFin3, eDc]
  have hDc_growth : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (erratumEq16Graph.subdigraph Dᶜ).growthMatrix s ⟨1, by simp [D]⟩ ⟨3, by simp [D]⟩ =
        s / (1 - s) ^ 2 := fun s hs ↦ by
    let φ : Matrix (Fin 3) (Fin 3) ℝ ≃ₐ[ℝ] Matrix (Dᶜ : Set (Fin 4)) (Dᶜ : Set (Fin 4)) ℝ :=
      Matrix.reindexAlgEquiv ℝ ℝ eDc.symm
    have hφ_adj : φ eq16DcFin3.adjMatrix = (erratumEq16Graph.subdigraph Dᶜ).adjMatrix := by
      ext a b
      simpa [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply] using (heDc a b).symm
    have heq_mat : (erratumEq16Graph.subdigraph Dᶜ).growthMatrix s =
        φ (eq16DcFin3.growthMatrix s) := by
      have hsr3 : eq16DcFin3.spectralRadius = 1 :=
        (spectralRadius_eq_of_equiv eDc heDc).symm.trans hDc_sr
      have hs_lt : s * (erratumEq16Graph.subdigraph Dᶜ).spectralRadius < 1 := by
        rw [hDc_sr, mul_one]; exact hs.2
      have hs3_lt : s * eq16DcFin3.spectralRadius < 1 := by rw [hsr3, mul_one]; exact hs.2
      refine growthMatrix_eq_of_one_sub_smul_mul hs.1.le hs_lt ?_
      calc (1 - s • (erratumEq16Graph.subdigraph Dᶜ).adjMatrix) * φ (eq16DcFin3.growthMatrix s)
          = φ (1 - s • eq16DcFin3.adjMatrix) * φ (eq16DcFin3.growthMatrix s) := by
              rw [map_sub, map_one, map_smul, hφ_adj]
        _ = φ ((1 - s • eq16DcFin3.adjMatrix) * eq16DcFin3.growthMatrix s) :=
              (map_mul φ _ _).symm
        _ = φ 1 := by rw [eq16DcFin3.one_sub_smul_mul_growthMatrix hs.1.le hs3_lt]
        _ = 1 := map_one φ
    rw [heq_mat, eq16DcFin3_growthMatrix hs.1.le hs.2]
    norm_num [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, eDc]
  have hdiv : Tendsto (fun s : ℝ ↦
        (1 - 1⁻¹ * s) ^ (erratumEq16Graph.height - 1) *
          (erratumEq16Graph.subdigraph Dᶜ).growthMatrix s ⟨1, by simp [D]⟩ ⟨3, by simp [D]⟩)
      (nhdsWithin 1 (Set.Ioo 0 1)) atTop := by
    have hsub_gt : Tendsto (fun s : ℝ ↦ 1 - s) (nhdsWithin 1 (Set.Ioo 0 1)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have ht : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuousAt_const.sub continuousAt_id).tendsto
        rw [sub_self] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr hs.2
    have hinv_top : Tendsto (fun s : ℝ ↦ (1 - s)⁻¹) (nhdsWithin 1 (Set.Ioo 0 1)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub_gt
    have hid_one : Tendsto (fun s : ℝ ↦ s) (nhdsWithin 1 (Set.Ioo 0 1)) (𝓝 1) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul_top : Tendsto (fun s : ℝ ↦ s * (1 - s)⁻¹) (nhdsWithin 1 (Set.Ioo 0 1)) atTop :=
      hid_one.pos_mul_atTop one_pos hinv_top
    refine hmul_top.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
    rw [hh, show 2 - 1 = 1 by rfl, pow_one, inv_one, one_mul, hDc_growth s hs]
    field_simp [hne]
  have hTstar_height : ((erratumEq16Graph.subdigraph Dᶜ).subdigraph
      (erratumEq16Graph.reachableFromInCompl D)).height = 1 := by
    let Tstar := erratumEq16Graph.reachableFromInCompl D
    let WT := (erratumEq16Graph.subdigraph Dᶜ).subdigraph Tstar
    have hTstar_eq : Tstar = ({⟨3, by simp [D]⟩} : Set (Dᶜ : Set (Fin 4))) := by
      ext ⟨y, hy⟩
      simp only [Tstar, mem_reachableFromInCompl_iff, Set.mem_singleton_iff, Subtype.ext_iff, D]
      constructor
      · rintro ⟨d, hd, hdy⟩
        subst hd
        exact erratumEq16Graph_hasAccess_of_ne hdy (fun h0 ↦ hy (h0.symm ▸ rfl))
      · intro hy3
        rw [hy3]
        exact ⟨0, rfl, erratumEq16Graph.hasAccess_of_edge
          ((erratumEq16Graph.edge_iff 0 3).mpr (by norm_num))⟩
    have hsub_sub : Subsingleton Tstar := ⟨fun a b ↦ by
      have ha : a.1 = ⟨3, by simp [D]⟩ := by simpa [hTstar_eq] using a.2
      have hb : b.1 = ⟨3, by simp [D]⟩ := by simpa [hTstar_eq] using b.2
      exact Subtype.ext (ha.trans hb.symm)⟩
    have hWT_sr : WT.spectralRadius = 1 := by
      let x₃ : Tstar := ⟨⟨3, by simp [D]⟩, by rw [hTstar_eq]; rfl⟩
      let e : Tstar ≃ ({x₃} : Set Tstar) :=
        ⟨fun _ ↦ ⟨x₃, rfl⟩, fun w ↦ w.1, fun _ ↦ Subsingleton.elim _ _, fun _ ↦
          Subtype.ext (Subsingleton.elim _ _)⟩
      let _ : Fintype ({x₃} : Set Tstar) := Fintype.ofFinite _
      exact (spectralRadius_eq_of_equiv (W₂ := WT.subdigraph ({x₃} : Set Tstar)) e fun a b ↦ by
        rw [Subsingleton.elim a x₃, Subsingleton.elim b x₃]
        simp [e, subdigraph_weight]).trans <| by
          rw [spectralRadius_subdigraph_singleton]
          norm_num [WT, subdigraph_weight, x₃]
    have hWT_aug : WT.IsAugmentedUmbrella := by
      refine (WT.isAugmentedUmbrella_def).mpr ⟨hWT_sr.symm ▸ one_pos, fun C₁ C₂ h₁ h₂ _ ↦ ?_⟩
      obtain ⟨a, ha⟩ := ((WT.isBasicClass_def C₁).mp h₁).1.nonempty
      obtain ⟨b, hb⟩ := ((WT.isBasicClass_def C₂).mp h₂).1.nonempty
      rw [Subsingleton.elim a b] at ha
      exact ((WT.isBasicClass_def C₁).mp h₁).1.eq_of_mem_of_mem
        ((WT.isBasicClass_def C₂).mp h₂).1 ha hb
    exact (height_eq_one_iff_isAugmentedUmbrella (hWT_sr.symm ▸ one_pos)).mpr hWT_aug
  exact ⟨haccD, hfinDc, hsr, hh, hDc_height, hTtilde_univ, hTtilde_height, hdiv,
    hTstar_height, by omega⟩

end ErratumEq16

end Papers.arxiv_2410_01863
