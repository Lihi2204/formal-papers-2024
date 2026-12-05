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

public import Papers.arxiv_2410_01863.Errata

/-!
# Joint Non-Vacuity Witnesses

Formalizes joint non-vacuity witnesses showing that genuine, non-trivial finite weighted digraphs
simultaneously inhabit all hypotheses of the main theorems of
`2024-FCT-arxiv.tex` (`thr:1`, `cor:2`, `cor:3`, `exm:1`, `thr:2`,
`thr:3`, `thr:6`, `cor:1`, `thr:7`, `thr:8`, `thr:9`, and repaired `thr:10`) under standard Lean
axioms.

## Main declarations

* Explicit 3-vertex non-strongly-connected umbrella witness:
  `nonvacuityUmbrellaGraph`, `nonvacuityUmbrellaGraph_def`, `nonvacuityUmbrellaGraph_weight`,
  `nonvacuityUmbrellaGraph_forall_hasAccess`, `nonvacuityUmbrellaGraph_isUmbrella`.
* Joint non-vacuity theorems:
  `nonvacuity_heightTwo_aperiodic`, `nonvacuity_umbrella_two_basicClasses`,
  `nonvacuity_strongly_connected_periodic`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

open WeightedDigraph

/-! ### 1. Private DAG-with-self-loops helpers -/

section PrivateHelpers

private theorem nv_hasAccess_le_of_edge_le {V : Type*} [PartialOrder V] {W : WeightedDigraph V}
    (hle : ∀ x y : V, W.Edge x y → x ≤ y) {x y : V} (h : W.HasAccess x y) : x ≤ y := by
  rw [W.hasAccess_def] at h
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih => exact ih.trans (hle b c hbc)

private theorem nv_accessClass_eq_singleton_of_edge_le {V : Type*} [PartialOrder V]
    {W : WeightedDigraph V} (hle : ∀ x y : V, W.Edge x y → x ≤ y) (x : V) :
    W.accessClass x = {x} := by
  ext y
  rw [W.mem_accessClass_iff, W.communicates_def, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxy, hyx⟩ ↦ le_antisymm (nv_hasAccess_le_of_edge_le hle hyx)
      (nv_hasAccess_le_of_edge_le hle hxy),
    by rintro rfl; exact ⟨W.hasAccess_refl _, W.hasAccess_refl _⟩⟩

private theorem nv_spectralRadius_subdigraph_singleton {V : Type*}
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

private theorem nv_spectralRadius_subdigraph_accessClass_of_edge_le {V : Type*}
    [PartialOrder V] {W : WeightedDigraph V} (hle : ∀ x y : V, W.Edge x y → x ≤ y)
    (x : V) [Fintype (W.accessClass x)] :
    (W.subdigraph (W.accessClass x)).spectralRadius = W.weight x x := by
  classical
  have hacc := nv_accessClass_eq_singleton_of_edge_le hle x
  let _ : Fintype ({x} : Set V) := Fintype.ofFinite _
  let e : W.accessClass x ≃ ({x} : Set V) :=
    ⟨fun y ↦ ⟨y.1, hacc ▸ y.2⟩, fun y ↦ ⟨y.1, hacc.symm ▸ y.2⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  exact (spectralRadius_eq_of_equiv e fun _ _ ↦ by
    simp [e, subdigraph_weight]).trans (nv_spectralRadius_subdigraph_singleton W x)

private theorem nv_spectralRadius_eq_sup_diag_of_edge_le {V : Type*} [Fintype V] [Nonempty V]
    [PartialOrder V] {W : WeightedDigraph V} (hle : ∀ x y : V, W.Edge x y → x ≤ y) :
    W.spectralRadius =
      Finset.univ.sup' Finset.univ_nonempty (fun x : V ↦ W.weight x x) := by
  classical
  rw [W.spectralRadius_eq_sup_accessClass]
  exact congrArg (Finset.univ.sup' Finset.univ_nonempty)
    (funext fun x ↦ nv_spectralRadius_subdigraph_accessClass_of_edge_le hle x)

private theorem nv_isBasicClass_iff_singleton_of_edge_le {V : Type*} [Fintype V] [PartialOrder V]
    {W : WeightedDigraph V} (hle : ∀ x y : V, W.Edge x y → x ≤ y) (D : Set V) :
    W.IsBasicClass D ↔ ∃ x : V, D = {x} ∧ W.weight x x = W.spectralRadius := by
  classical
  constructor
  · intro hD
    obtain ⟨hacc, hsr⟩ := (W.isBasicClass_iff_of_fintype D).mp hD
    obtain ⟨x, rfl⟩ := (W.isAccessClass_def D).mp hacc
    refine ⟨x, nv_accessClass_eq_singleton_of_edge_le hle x, ?_⟩
    rw [← hsr]
    exact (nv_spectralRadius_subdigraph_accessClass_of_edge_le hle x).symm
  · rintro ⟨x, rfl, hwx⟩
    have hacc : W.IsAccessClass ({x} : Set V) :=
      (W.isAccessClass_def _).mpr ⟨x, (nv_accessClass_eq_singleton_of_edge_le hle x).symm⟩
    refine (W.isBasicClass_iff_of_fintype ({x} : Set V)).mpr ⟨hacc, ?_⟩
    rw [nv_spectralRadius_subdigraph_singleton, hwx]

private theorem nv_isAperiodicClass_singleton_of_pos {V : Type*} {W : WeightedDigraph V} {x : V}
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

/-! ### 2. Explicit 3-vertex non-strongly-connected umbrella witness -/

section NonVacuityUmbrella

/-- 3-vertex non-strongly-connected aperiodic umbrella digraph (`0 → 1`, `0 → 2`, `1 → 1`,
`2 → 2`, all weight `1`) with two basic classes `{1}` and `{2}`. -/
def nonvacuityUmbrellaGraph : WeightedDigraph (Fin 3) where
  weight := ![![0, 1, 1], ![0, 1, 0], ![0, 0, 1]]
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

theorem nonvacuityUmbrellaGraph_def :
    nonvacuityUmbrellaGraph =
      ⟨![![0, 1, 1], ![0, 1, 0], ![0, 0, 1]],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩ := by rfl

@[simp]
theorem nonvacuityUmbrellaGraph_weight (i j : Fin 3) :
    nonvacuityUmbrellaGraph.weight i j = !![(0 : ℝ), 1, 1; 0, 1, 0; 0, 0, 1] i j := by rfl

private theorem nonvacuityUmbrellaGraph_adjMatrix :
    nonvacuityUmbrellaGraph.adjMatrix = !![(0 : ℝ), 1, 1; 0, 1, 0; 0, 0, 1] := by
  ext i j
  rw [adjMatrix_apply]
  rfl

private theorem nonvacuityUmbrellaGraph_edge_le (i j : Fin 3)
    (h : nonvacuityUmbrellaGraph.Edge i j) : i ≤ j := by
  rw [nonvacuityUmbrellaGraph.edge_iff, nonvacuityUmbrellaGraph_weight] at h
  fin_cases i <;> fin_cases j <;> norm_num at h <;> decide

private theorem nonvacuityUmbrellaGraph_spectralRadius :
    nonvacuityUmbrellaGraph.spectralRadius = 1 := by
  rw [nv_spectralRadius_eq_sup_diag_of_edge_le nonvacuityUmbrellaGraph_edge_le]
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ by fin_cases x <;> norm_num) ?_
  exact le_trans (by norm_num) (Finset.le_sup'
    (fun x : Fin 3 ↦ nonvacuityUmbrellaGraph.weight x x) (Finset.mem_univ (1 : Fin 3)))

theorem nonvacuityUmbrellaGraph_forall_hasAccess :
    ∀ y : Fin 3, nonvacuityUmbrellaGraph.HasAccess 0 y := by
  have h01 : nonvacuityUmbrellaGraph.HasAccess 0 1 :=
    nonvacuityUmbrellaGraph.hasAccess_of_edge
      ((nonvacuityUmbrellaGraph.edge_iff 0 1).mpr (by norm_num))
  have h02 : nonvacuityUmbrellaGraph.HasAccess 0 2 :=
    nonvacuityUmbrellaGraph.hasAccess_of_edge
      ((nonvacuityUmbrellaGraph.edge_iff 0 2).mpr (by norm_num))
  intro y
  fin_cases y
  · exact nonvacuityUmbrellaGraph.hasAccess_refl 0
  · exact h01
  · exact h02

theorem nonvacuityUmbrellaGraph_isUmbrella : nonvacuityUmbrellaGraph.IsUmbrella := by
  have hρ : 0 < nonvacuityUmbrellaGraph.spectralRadius :=
    nonvacuityUmbrellaGraph_spectralRadius.symm ▸ one_pos
  rw [nonvacuityUmbrellaGraph.isUmbrella_iff_exists_pos_eigenvector hρ]
  refine ⟨![2, 1, 1], fun x ↦ by fin_cases x <;> norm_num, ?_⟩
  ext i
  fin_cases i <;>
    norm_num [nonvacuityUmbrellaGraph_adjMatrix, nonvacuityUmbrellaGraph_spectralRadius,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end NonVacuityUmbrella

/-! ### 3. Joint Non-Vacuity Theorems -/

section NonVacuityTheorems

/-- Joint non-vacuity witness for height `h = 2` non-umbrella aperiodic digraphs (`thr:1`, `cor:3`,
`thr:7`, `thr:8`): `erratumRem3Graph` has `ρ = 1 > 0`, `height = 2`, is not an umbrella digraph,
has every vertex accessible from `0`, has all basic classes aperiodic, and simultaneously
satisfies `residualOrder_eq_height`, `residualMatrix_pos_iff_exists_dominantChain`,
`minpoly_rootMultiplicity_spectralRadius_eq_height`, `tendsto_boltzmannMeasure_of_accessible`,
and `tendsto_uniformMeasure_of_aperiodic`. -/
theorem nonvacuity_heightTwo_aperiodic :
    let W := erratumRem3Graph
    let hρ : 0 < W.spectralRadius := erratumRem3Graph_spectralRadius.symm ▸ one_pos
    let hacc : ∀ y : Fin 5, W.HasAccess 0 y := erratumRem3Graph_forall_hasAccess
    let hx₀ : (0 : Fin 5) ∈ W.spannedUmbrellaVertices 0 :=
      (mem_spannedUmbrellaVertices_of_forall_hasAccess hρ hacc 0).2
    0 < W.spectralRadius ∧
      W.spectralRadius = 1 ∧
      W.height = 2 ∧
      ¬ W.IsUmbrella ∧
      (∀ y : Fin 5, W.HasAccess 0 y) ∧
      (∀ D : Set (Fin 5), W.IsBasicClass D → W.IsAperiodicClass D) ∧
      W.residualOrder = W.height ∧
      (minpoly ℂ W.complexLin).rootMultiplicity (W.spectralRadius : ℂ) = W.height ∧
      0 < W.residualMatrix 0 3 ∧
      (∀ x y : Fin 5, 0 < W.residualMatrix x y ↔
        ∃ L : List (Set (Fin 5)), W.IsDominantChain L ∧
          (∃ B₁ ∈ L.head?, ∃ a ∈ B₁, W.HasAccess x a) ∧
          (∃ Bh ∈ L.getLast?, ∃ b ∈ Bh, W.HasAccess b y)) ∧
      Tendsto (W.boltzmannProbMeasure 0)
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
        (𝓝 ((W.boltzmannLimitCocycleMeasure hρ 0 hacc ⟨0, hx₀⟩).map
          (ofInfPath ∘ spannedUmbrellaToInfPath W 0 ⟨0, hx₀⟩))) ∧
      Tendsto (W.uniformProbMeasure 0) atTop
        (𝓝 ((W.boltzmannLimitCocycleMeasure hρ 0 hacc ⟨0, hx₀⟩).map
          (ofInfPath ∘ spannedUmbrellaToInfPath W 0 ⟨0, hx₀⟩))) := by
  intro W hρ hacc hx₀
  have hh : W.height = 2 := (residualOrder_eq_height hρ).symm.trans erratumRem3Graph_residual.1
  have hnot_umb : ¬ W.IsUmbrella := fun hU ↦ by
    have h1 := (height_eq_one_iff_isAugmentedUmbrella hρ).mpr hU.isAugmentedUmbrella
    omega
  have hres03 : 0 < W.residualMatrix 0 3 := by
    rw [erratumRem3Graph_residual.2]
    norm_num
  exact ⟨hρ, erratumRem3Graph_spectralRadius, hh, hnot_umb, hacc,
    erratumRem3Graph_isAperiodicClass, residualOrder_eq_height hρ,
    minpoly_rootMultiplicity_spectralRadius_eq_height hρ, hres03,
    fun x y ↦ residualMatrix_pos_iff_exists_dominantChain hρ x y,
    tendsto_boltzmannMeasure_of_accessible hρ hacc,
    tendsto_uniformMeasure_of_aperiodic hρ hacc erratumRem3Graph_isAperiodicClass⟩

/-- Joint non-vacuity witness for non-strongly-connected aperiodic umbrella digraphs (`thr:2`,
`thr:3`, `thr:6`, `cor:1`, `thr:7`, `thr:8`, `thr:10` repaired): `nonvacuityUmbrellaGraph` has
`ρ = 1 > 0`, `height = 1`, `IsUmbrella`, is not strongly connected, has `2` basic classes `{1}`
and `{2}` (both aperiodic), has all vertices accessible from `0`, has a nontrivial open 1-simplex
parameterization of complete cocycle measures, spectral projector of rank `2`, positive right
eigenvector, and Boltzmann and uniform distributions converging to the same infinite-path limit. -/
theorem nonvacuity_umbrella_two_basicClasses :
    let W := nonvacuityUmbrellaGraph
    let hW : W.IsUmbrella := nonvacuityUmbrellaGraph_isUmbrella
    let hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
    let hacc : ∀ y : Fin 3, W.HasAccess 0 y := nonvacuityUmbrellaGraph_forall_hasAccess
    let hx₀ : (0 : Fin 3) ∈ W.spannedUmbrellaVertices 0 :=
      (mem_spannedUmbrellaVertices_of_forall_hasAccess hρ hacc 0).2
    0 < W.spectralRadius ∧
      W.spectralRadius = 1 ∧
      W.IsUmbrella ∧
      W.IsAugmentedUmbrella ∧
      W.height = 1 ∧
      ¬ W.IsStronglyConnected ∧
      W.basicClassFinset.card = 2 ∧
      (∀ D : Set (Fin 3), W.IsBasicClass D → W.IsAperiodicClass D) ∧
      (∀ D : Set (Fin 3), W.IsBasicClass D →
        ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ 1) ∧
      (∀ y : Fin 3, W.HasAccess 0 y) ∧
      (∃ r : Fin 3 → ℝ, (∀ x, 0 < r x) ∧ W.adjMatrix *ᵥ r = W.spectralRadius • r) ∧
      (Matrix.rank W.residualMatrix = 2 ∧ W.residualMatrix * W.residualMatrix = W.residualMatrix ∧
        W.adjMatrix = W.spectralRadius • (W.residualMatrix +
          (W.spectralRadius⁻¹ • W.adjMatrix - W.residualMatrix)) ∧
        Matrix.perronRoot (W.spectralRadius⁻¹ • W.adjMatrix - W.residualMatrix) < 1) ∧
      (∃ (r ℓ : W.basicClassFinset → Fin 3 → ℝ),
        (∀ D x, 0 ≤ r D x) ∧ (∀ D x, 0 ≤ ℓ D x) ∧
        (∀ D₁ D₂, ℓ D₁ ⬝ᵥ r D₂ = if D₁ = D₂ then 1 else 0) ∧
        LinearIndependent ℝ r ∧ LinearIndependent ℝ ℓ) ∧
      (∃ c₁ c₂ : {c : W.basicClassFinset → ℝ // (∀ D, 0 < c D) ∧ ∑ D, c D = 1},
        c₁ ≠ c₂ ∧ W.completeCocycleSimplexEquiv hW 0 hacc c₁ ≠
          W.completeCocycleSimplexEquiv hW 0 hacc c₂) ∧
      Tendsto (W.boltzmannProbMeasure 0)
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
        (𝓝 ((W.boltzmannLimitCocycleMeasure hρ 0 hacc ⟨0, hx₀⟩).map
          (ofInfPath ∘ spannedUmbrellaToInfPath W 0 ⟨0, hx₀⟩))) ∧
      Tendsto (W.uniformProbMeasure 0) atTop
        (𝓝 ((W.boltzmannLimitCocycleMeasure hρ 0 hacc ⟨0, hx₀⟩).map
          (ofInfPath ∘ spannedUmbrellaToInfPath W 0 ⟨0, hx₀⟩))) ∧
      (∀ (u : FinPathFrom W 0) (i j : ℕ),
        W.umbrellaBeta 1 u.1.final (Int.natMod ((i : ℤ) - (u.1.length : ℤ)) 1) /
            W.umbrellaBeta 1 0 (i % 1) =
          W.umbrellaBeta 1 u.1.final (Int.natMod ((j : ℤ) - (u.1.length : ℤ)) 1) /
            W.umbrellaBeta 1 0 (j % 1)) := by
  intro W hW hρ hacc hx₀
  have hsr : W.spectralRadius = 1 := nonvacuityUmbrellaGraph_spectralRadius
  have haug : W.IsAugmentedUmbrella := hW.isAugmentedUmbrella
  have hh : W.height = 1 := (height_eq_one_iff_isAugmentedUmbrella hρ).mpr haug
  have hnot_conn : ¬ W.IsStronglyConnected := fun hconn ↦ by
    have h10 := (W.isStronglyConnected_def).mp hconn 1 0
    have hle := nv_hasAccess_le_of_edge_le nonvacuityUmbrellaGraph_edge_le h10
    exact absurd hle (by decide)
  have haper : ∀ D : Set (Fin 3), W.IsBasicClass D → W.IsAperiodicClass D := by
    intro D hD
    obtain ⟨x, rfl, hwx⟩ :=
      (nv_isBasicClass_iff_singleton_of_edge_le nonvacuityUmbrellaGraph_edge_le D).mp hD
    have hw_pos : 0 < W.weight x x := by rw [hwx, hsr]; exact one_pos
    exact nv_isAperiodicClass_singleton_of_pos ((W.isBasicClass_def _).mp hD).1 hw_pos
  have hd_dvd : ∀ D : Set (Fin 3), W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ 1 := by
    intro D hD _ _
    have hDacc := ((W.isBasicClass_def D).mp hD).1
    have _ : Nonempty D := hDacc.nonempty.to_subtype
    have hprim := ((W.isAperiodicClass_iff_of_fintype D).mp (haper D hD)).2
    have hper := (isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hprim).2
    rw [hper]
  have hfin_eq : W.basicClassFinset = {({1} : Set (Fin 3)), ({2} : Set (Fin 3))} := by
    ext D
    rw [W.mem_basicClassFinset_iff, Finset.mem_insert, Finset.mem_singleton,
      nv_isBasicClass_iff_singleton_of_edge_le nonvacuityUmbrellaGraph_edge_le]
    constructor
    · rintro ⟨x, rfl, hwx⟩
      fin_cases x
      · norm_num [W, hsr] at hwx
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, rfl, by norm_num [W, hsr]⟩
      · exact ⟨2, rfl, by norm_num [W, hsr]⟩
  have hne12 : ({1} : Set (Fin 3)) ≠ ({2} : Set (Fin 3)) := fun h ↦ by
    have hmem : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ rfl
    simp at hmem
  have hcard : W.basicClassFinset.card = 2 := by
    rw [hfin_eq, Finset.card_pair hne12]
  have hpos_eig : ∃ r : Fin 3 → ℝ, (∀ x, 0 < r x) ∧ W.adjMatrix *ᵥ r = W.spectralRadius • r :=
    (W.isUmbrella_iff_exists_pos_eigenvector hρ).mp hW
  obtain ⟨hPP, hrk, _, hF_eq, _, _, hR_lt, _⟩ :=
    augmentedUmbrella_spectral_decomp_of_aperiodic haug haper
  have hrk2 : Matrix.rank W.residualMatrix = 2 := hrk.trans hcard
  obtain ⟨r, ℓ, hr_nn, hℓ_nn, hbio, _, _, _, hr_lin, _, hℓ_lin, _, _⟩ :=
    augmentedUmbrella_biorthogonal_bases haug
  have h1mem : ({1} : Set (Fin 3)) ∈ W.basicClassFinset := by
    rw [hfin_eq]; exact Finset.mem_insert_self _ _
  have h2mem : ({2} : Set (Fin 3)) ∈ W.basicClassFinset := by
    rw [hfin_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let D₁ : W.basicClassFinset := ⟨{1}, h1mem⟩
  let D₂ : W.basicClassFinset := ⟨{2}, h2mem⟩
  have hD₁₂ : D₁ ≠ D₂ := fun h ↦ hne12 (congrArg Subtype.val h)
  have huniv_fin : (Finset.univ : Finset W.basicClassFinset) = {D₁, D₂} := by
    ext D
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff]
    have hmem : D.1 ∈ ({({1} : Set (Fin 3)), ({2} : Set (Fin 3))} : Finset (Set (Fin 3))) :=
      hfin_eq ▸ D.2
    simpa [D₁, D₂] using hmem
  let c₁ : {c : W.basicClassFinset → ℝ // (∀ D, 0 < c D) ∧ ∑ D, c D = 1} :=
    ⟨fun D ↦ if D.1 = ({1} : Set (Fin 3)) then 1 / 3 else 2 / 3,
      fun D ↦ by dsimp only; split_ifs <;> norm_num, by
        rw [huniv_fin, Finset.sum_pair hD₁₂]
        dsimp only [D₁, D₂]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne12.symm)]
        norm_num⟩
  let c₂ : {c : W.basicClassFinset → ℝ // (∀ D, 0 < c D) ∧ ∑ D, c D = 1} :=
    ⟨fun D ↦ if D.1 = ({1} : Set (Fin 3)) then 2 / 3 else 1 / 3,
      fun D ↦ by dsimp only; split_ifs <;> norm_num, by
        rw [huniv_fin, Finset.sum_pair hD₁₂]
        dsimp only [D₁, D₂]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne12.symm)]
        norm_num⟩
  have hc_ne : c₁ ≠ c₂ := fun h ↦ by
    have hval := congrFun (congrArg Subtype.val h) D₁
    simp [c₁, c₂, D₁] at hval
    norm_num at hval
  have heq_ne : W.completeCocycleSimplexEquiv hW 0 hacc c₁ ≠
      W.completeCocycleSimplexEquiv hW 0 hacc c₂ :=
    fun h ↦ hc_ne ((W.completeCocycleSimplexEquiv hW 0 hacc).injective h)
  have hunif : Tendsto (W.uniformProbMeasure 0) atTop
      (𝓝 ((W.boltzmannLimitCocycleMeasure hρ 0 hacc ⟨0, hx₀⟩).map
        (ofInfPath ∘ spannedUmbrellaToInfPath W 0 ⟨0, hx₀⟩))) :=
    tendsto_uniformMeasure_of_aperiodic hρ hacc haper
  have hbeta : ∀ (u : FinPathFrom W 0) (i j : ℕ),
      W.umbrellaBeta 1 u.1.final (Int.natMod ((i : ℤ) - (u.1.length : ℤ)) 1) /
          W.umbrellaBeta 1 0 (i % 1) =
        W.umbrellaBeta 1 u.1.final (Int.natMod ((j : ℤ) - (u.1.length : ℤ)) 1) /
          W.umbrellaBeta 1 0 (j % 1) :=
    (W.tendsto_uniformMeasure_iff_of_isUmbrella hW Nat.one_pos hd_dvd 0).mp ⟨_, hunif⟩
  exact ⟨hρ, hsr, hW, haug, hh, hnot_conn, hcard, haper, hd_dvd, hacc, hpos_eig,
    ⟨hrk2, hPP, hF_eq, hR_lt⟩, ⟨r, ℓ, hr_nn, hℓ_nn, hbio, hr_lin, hℓ_lin⟩,
    ⟨c₁, c₂, hc_ne, heq_ne⟩, tendsto_boltzmannMeasure_of_accessible hρ hacc, hunif, hbeta⟩

/-- Joint non-vacuity witness for periodic strongly connected digraphs (`exm:1`, `cor:2`, `thr:9`,
`thr:10` repaired): `erratumThr10FwdGraph` is strongly connected with `adjMatrix ≠ 0`,
`ρ = √2 > 0`, and `matrixPeriod = 2 > 1`, simultaneously inhabiting
`powDigraph_period_isUmbrella_and_basicClasses` (`exm:1`), `stronglyConnected_residualMatrix`
(`cor:2`), `tendsto_uniformMeasure_of_isStronglyConnected` and
`tendsto_uniformMeasure_completeCocycle_of_isStronglyConnected` (`thr:9`), and
`tendsto_uniformMeasure_of_mem_basicClass` (`thr:10` repaired). -/
theorem nonvacuity_strongly_connected_periodic :
    let W := erratumThr10FwdGraph
    let hρ : 0 < W.spectralRadius := erratumThr10FwdGraph_spectralRadius.symm ▸
      Real.sqrt_pos.mpr (by norm_num)
    W.IsStronglyConnected ∧
      W.adjMatrix ≠ 0 ∧
      W.spectralRadius = Real.sqrt 2 ∧
      W.adjMatrix.matrixPeriod = 2 ∧
      1 < W.adjMatrix.matrixPeriod ∧
      ((W.powDigraph 2).IsUmbrella ∧
        (W.powDigraph 2).spectralRadius = W.spectralRadius ^ 2 ∧
        Pairwise (fun j₁ j₂ : Fin 2 ↦
          Disjoint (periodicClass W.adjMatrix 0 j₁.val) (periodicClass W.adjMatrix 0 j₂.val)) ∧
        (∀ C : Set (Fin 2), (W.powDigraph 2).IsBasicClass C →
          (W.powDigraph 2).IsAperiodicClass C)) ∧
      (∃ (r ℓ : Fin 2 → ℝ) (hr_pos : ∀ x : Fin 2, 0 < r x)
        (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r),
        (∀ x : Fin 2, 0 < ℓ x) ∧
        ℓ ᵥ* W.adjMatrix = W.spectralRadius • ℓ ∧
        ℓ ⬝ᵥ r = 1 ∧
        W.subexpDegree = 0 ∧ W.residualOrder = 1 ∧
        W.residualMatrix = Matrix.vecMulVec r ℓ ∧
        Matrix.rank W.residualMatrix = 1 ∧
        W.residualMatrix * W.residualMatrix = W.residualMatrix ∧
        (∀ x y : Fin 2, 0 < W.residualMatrix x y) ∧
      Tendsto (W.uniformProbMeasure 0) atTop
        (𝓝 ((W.completeCocycleMeasureOfEigenvector hρ r hr_pos hr_eig 0).map ofInfPath))) ∧
      (∀ μ : (x : Fin 2) → ProbabilityMeasure (InfPathFrom W x),
        W.IsCompleteCocycleMeasure μ →
        Tendsto (W.uniformProbMeasure 0) atTop (𝓝 ((μ 0).map ofInfPath))) ∧
      (∃ μ : ProbabilityMeasure (InfPathFrom W 0),
        Tendsto (W.uniformProbMeasure 0) atTop (𝓝 (μ.map ofInfPath))) ∧
      (∀ (u : FinPathFrom W 0) (i j : ℕ),
        W.umbrellaBeta 2 u.1.final (Int.natMod ((i : ℤ) - (u.1.length : ℤ)) 2) /
            W.umbrellaBeta 2 0 (i % 2) =
          W.umbrellaBeta 2 u.1.final (Int.natMod ((j : ℤ) - (u.1.length : ℤ)) 2) /
            W.umbrellaBeta 2 0 (j % 2)) := by
  intro W hρ
  have hconn := erratumThr10FwdGraph_isStronglyConnected
  have hsr := erratumThr10FwdGraph_spectralRadius
  have hF_ne : W.adjMatrix ≠ 0 := fun h0 ↦ by
    have h := congrFun₂ h0 0 1
    norm_num [W, erratumThr10FwdGraph_adjMatrix] at h
  have hirr : W.adjMatrix.IsIrreducible := by
    rw [show W = erratumThr10FwdGraph from rfl, erratumThr10FwdGraph_adjMatrix]
    exact Matrix.isIrreducible_fin_two_cyclic
  have hd_pos : 0 < W.adjMatrix.matrixPeriod := Matrix.one_le_matrixPeriod_of_isIrreducible hirr
  have hsq : W.adjMatrix ^ 2 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [pow_two, show W = erratumThr10FwdGraph from rfl, erratumThr10FwdGraph_adjMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply]
  have hd_dvd2 : W.adjMatrix.matrixPeriod ∣ 2 := by
    rw [Matrix.matrixPeriod_eq_statePeriod hirr (0 : Fin 2)]
    exact Matrix.statePeriod_dvd_of_pow_pos (by omega) (by rw [hsq]; norm_num [Matrix.one_apply])
  have hpow_even : ∀ m : ℕ,
      W.adjMatrix ^ (2 * m) = ((2 : ℝ) ^ m) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, pow_add, ih, hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          smul_smul, pow_succ]
  have hnot_prim : ¬ W.adjMatrix.IsPrimitive := by
    rintro ⟨_, k, _, hk⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h01 := hk 0 1
      rw [← two_mul, hpow_even] at h01
      simp at h01
    · have h00 := hk 0 0
      rw [pow_add, pow_one, hpow_even, Matrix.smul_mul, Matrix.one_mul] at h00
      have h00' : ((2 : ℝ) ^ m) * W.adjMatrix 0 0 > 0 := h00
      norm_num [W, erratumThr10FwdGraph_adjMatrix] at h00'
  have hper_ne1 : W.adjMatrix.matrixPeriod ≠ 1 := fun h1 ↦
    hnot_prim (isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mpr ⟨hirr, h1⟩)
  have hper2 : W.adjMatrix.matrixPeriod = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd_dvd2 with h1 | h2
    · exact absurd h1 hper_ne1
    · exact h2
  have hexm1 := powDigraph_period_isUmbrella_and_basicClasses hconn hF_ne 0
  have hexm1_2 : (W.powDigraph 2).IsUmbrella ∧
      (W.powDigraph 2).spectralRadius = W.spectralRadius ^ 2 ∧
      Pairwise (fun j₁ j₂ : Fin 2 ↦
        Disjoint (periodicClass W.adjMatrix 0 j₁.val) (periodicClass W.adjMatrix 0 j₂.val)) ∧
      (∀ C : Set (Fin 2), (W.powDigraph 2).IsBasicClass C →
        (W.powDigraph 2).IsAperiodicClass C) := by
    have ⟨_, humb, hpsr, hdisj, _, haper, _⟩ := hexm1
    rw [hper2] at humb hpsr hdisj haper
    exact ⟨humb, hpsr, hdisj, haper⟩
  let r : Fin 2 → ℝ := ![Real.sqrt 2, 1]
  let ℓ : Fin 2 → ℝ := ![1 / (2 * Real.sqrt 2), 1 / 2]
  have hr_pos : ∀ x : Fin 2, 0 < r x := fun x ↦ by fin_cases x <;> simp [r]
  have hℓ_pos : ∀ x : Fin 2, 0 < ℓ x := fun x ↦ by fin_cases x <;> dsimp [ℓ] <;> positivity
  have hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r := by
    ext i
    fin_cases i <;>
      norm_num [W, r, erratumThr10FwdGraph_adjMatrix, hsr, Matrix.mulVec, dotProduct]
  have hℓ_eig : ℓ ᵥ* W.adjMatrix = W.spectralRadius • ℓ := by
    ext j
    fin_cases j
    · norm_num [W, ℓ, erratumThr10FwdGraph_adjMatrix, hsr, Matrix.vecMul, dotProduct]
    · norm_num [W, ℓ, erratumThr10FwdGraph_adjMatrix, hsr, Matrix.vecMul, dotProduct]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hne]
      linarith [hsq2]
  have hℓr : ℓ ⬝ᵥ r = 1 := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    norm_num [r, ℓ, dotProduct]
    field_simp [hne]
    norm_num
  obtain ⟨hdeg, hord, hres, hrank, hidem, hres_pos⟩ :=
    stronglyConnected_residualMatrix hconn hρ hℓ_pos hr_pos hℓ_eig hr_eig hℓr
  have hthr9_eig := tendsto_uniformMeasure_of_isStronglyConnected hconn hρ hr_pos hr_eig 0
  have hthr9_intr : ∀ μ : (x : Fin 2) → ProbabilityMeasure (InfPathFrom W x),
      W.IsCompleteCocycleMeasure μ →
      Tendsto (W.uniformProbMeasure 0) atTop (𝓝 ((μ 0).map ofInfPath)) := fun _ hμ ↦
    tendsto_uniformMeasure_completeCocycle_of_isStronglyConnected hconn hρ hμ 0
  have hW_umb : W.IsUmbrella := IsStronglyConnected.isUmbrella hconn hF_ne
  have hB : W.IsBasicClass Set.univ :=
    (isBasicClass_iff_eq_univ_of_isStronglyConnected hconn Set.univ).mpr rfl
  obtain ⟨hthr10_conv, hthr10_beta⟩ := W.tendsto_uniformMeasure_of_mem_basicClass hW_umb
    (by norm_num : 0 < 2) erratumThr10FwdGraph_period_dvd_two hB (Set.mem_univ (0 : Fin 2))
  exact ⟨hconn, hF_ne, hsr, hper2, by omega, hexm1_2,
    ⟨r, ℓ, hr_pos, hr_eig, hℓ_pos, hℓ_eig, hℓr, hdeg, hord, hres, hrank, hidem, hres_pos,
      hthr9_eig⟩,
    hthr9_intr, hthr10_conv, hthr10_beta⟩

end NonVacuityTheorems

end Papers.arxiv_2410_01863
