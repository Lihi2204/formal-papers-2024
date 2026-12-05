module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.CrossOperator

/-!
# Spatial Point Configurations, Platonic Solids, and Skew-Line Sums

Formalization of Section 5 spatial configurations, Platonic solid examples, the $d = 2$
cross-operator counterexample for $c \notin \mathrm{ch}(X)$, skew-line sums $L_p + L_q$, and
triangular-line sums $T_p + L_q$ from Carles Cardó, *Convex hull lattices point generated*
(`arXiv:2407.17210v1`):

* Explicit $d = 2$ counterexample to cross-operator finiteness when $c \notin \mathrm{ch}(X)$
  (`crossConfig_infinite_counterexample_of_notMem_convexHull`) and embedding of every non-sporadic
  planar configuration with finite convex hull lattice into $L_n * c$
  (`stdDiamond_eq_crossConfig_axis`, `planar_finite_chLattice_subconfig_crossConfig`).
* Platonic solid convex hull lattices: finiteness for the tetrahedron and octahedron
  (`tetrahedron_chLattice_finite`, `octahedron_chLattice_finite`), and infiniteness for the cube,
  dodecahedron, and icosahedron (`cube_chLattice_infinite`, `dodecahedron_chLattice_infinite`,
  `icosahedron_chLattice_infinite`).
* Spatial skew-line sums $L_p + L_q$ (`skewLinesSum_isCompleteConfig`,
  `skewLinesSum_chLattice_orderIso`, `skewLinesSum_chLattice_finite`) and triangular-line sums
  $T_p + L_q$ (`triangularLineSum_contains_skewLinesSum`,
  `coplanar_triangular_linear_infinite_example`).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

/-! ### Explicit $d = 2$ counterexample when $c \notin \mathrm{ch}(X)$ and planar embedding -/

section CounterexampleAndPlanarEmbedding

/-- Canonical isometric affine embedding $\iota(x, y) = (x, y, 0)$ of `EuclideanPlane` into
`EuclideanSpaceDim 3`. -/
noncomputable def embedXY : EuclideanPlane →ᵃ[ℝ] EuclideanSpaceDim 3 :=
  LinearMap.toAffineMap
    { toFun := fun p ↦ !₂[p 0, p 1, 0]
      map_add' := fun p q ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp
      map_smul' := fun r p ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp }

@[simp]
lemma embedXY_apply (p : EuclideanPlane) : embedXY p = !₂[p 0, p 1, 0] := by
  rw [embedXY]; rfl

private lemma infinite_of_chLattice_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S T : Set E} (hST : S ⊆ T) (hinf : Infinite (chLattice S)) :
    Infinite (chLattice T) :=
  @Infinite.of_injective _ _ hinf (Set.inclusion (chLattice_mono hST))
    (Set.inclusion_injective (chLattice_mono hST))

lemma embedXY_injective : Function.Injective embedXY := fun p q h ↦
  PiLp.ext fun k ↦ by
    have hk := congrArg (· ⟨k.1, by omega⟩) h
    fin_cases k <;> simpa [embedXY] using hk

/-- Explicit $d = 2$ counterexample to the cross-operator finiteness biconditional when
$c \notin \mathrm{ch}(X)$: taking $X = \iota(D_{1,1}) \subseteq \{z = 0\}$ and
$c = (2, 1, 0) \notin \mathrm{convexHull}\ \mathbb{R}\ X$, $\mathscr{K}^2(X)$ is finite while
$\mathscr{K}^3(X * c)$ is infinite. -/
theorem crossConfig_infinite_counterexample_of_notMem_convexHull :
    ∃ (π : AffineSubspace ℝ (EuclideanSpaceDim 3))
      (X : Set (EuclideanSpaceDim 3)) (a b c : EuclideanSpaceDim 3),
      IsCrossSetup 2 π X a b c ∧
      c ∉ convexHull ℝ X ∧
      Finite (chLattice X) ∧
      Infinite (chLattice (crossConfig X a b)) := by
  let l2 : EuclideanSpaceDim 3 →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ u 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hl2 (u : EuclideanSpaceDim 3) : l2 u = u 2 := rfl
  let π : AffineSubspace ℝ (EuclideanSpaceDim 3) := (LinearMap.ker l2).toAffineSubspace
  have hπ_mem (u : EuclideanSpaceDim 3) : u ∈ π ↔ u 2 = 0 := Iff.rfl
  have hπ_dir : π.direction = LinearMap.ker l2 :=
    Submodule.toAffineSubspace_direction (LinearMap.ker l2)
  have hπ_rank : Module.finrank ℝ π.direction = 2 := by
    rw [hπ_dir]
    have hrr := LinearMap.finrank_range_add_finrank_ker l2
    have hsurj : Function.Surjective l2 := fun r ↦ ⟨!₂[0, 0, r], by simp [hl2]⟩
    have hrng : LinearMap.range l2 = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrng, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrr
    omega
  let X : Set (EuclideanSpaceDim 3) := embedXY '' stdD11
  let a : EuclideanSpaceDim 3 := !₂[2, 1, 1]
  let b : EuclideanSpaceDim 3 := !₂[2, 1, -1]
  let c : EuclideanSpaceDim 3 := !₂[2, 1, 0]
  have hX_π : X ⊆ (π : Set (EuclideanSpaceDim 3)) := by rintro _ ⟨p, _, rfl⟩; simp [hπ_mem]
  have hsbtw : Sbtw ℝ a c b :=
    ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      PiLp.ext fun k ↦ by fin_cases k <;> simp [a, b, c, AffineMap.lineMap_apply_module] <;>
        norm_num⟩,
     fun h ↦ by have := congrArg (· 2) h; simp [a, c] at this,
     fun h ↦ by have := congrArg (· 2) h; simp [b, c] at this⟩
  have hopp : π.SOppSide a b :=
    hsbtw.sOppSide_of_notMem_of_mem (by simp [hπ_mem, a]) (by simp [hπ_mem, c])
  have hinter : segment ℝ a b ∩ (π : Set (EuclideanSpaceDim 3)) = {c} := by
    obtain ⟨c', hinter', _⟩ := exists_unique_inter_of_sOppSide hopp
    have hc_in : c ∈ segment ℝ a b ∩ (π : Set (EuclideanSpaceDim 3)) :=
      ⟨hsbtw.wbtw.mem_segment, by simp [hπ_mem, c]⟩
    rw [hinter', mem_singleton_iff] at hc_in
    rwa [← hc_in] at hinter'
  have hsetup : IsCrossSetup 2 π X a b c :=
    ⟨⟨0, by simp [hπ_mem]⟩, hπ_rank, hX_π, hopp, hinter⟩
  have hc_not_ch : c ∉ convexHull ℝ X := by
    let l0 : EuclideanSpaceDim 3 →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ u 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hl0 (u : EuclideanSpaceDim 3) : l0 u = u 0 := rfl
    refine notMem_convexHull_of_linear_lt (S := X) l0 (c := 1) ?_ (by simp [hl0, c])
    rintro _ ⟨p, hp, rfl⟩
    rw [stdD11_def] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [hl0]
  have hX_fin : Finite (chLattice X) := by
    have hD11_fin : Finite (chLattice stdD11) :=
      (stdDiamond_one_one_eq_stdD11 ▸
        (isDiamondConfig_stdDiamond (p := 1) (q := 1) (by simp)).finite_chLattice).to_subtype
    exact Finite.of_equiv (chLattice stdD11)
      (chLatticeOrderIsoOfAffineInjective embedXY embedXY_injective stdD11).toEquiv
  -- Show `(1/2, 1/2, 0) ∈ configCompletion (crossConfig X a b)` via diagonal hull intersection
  have hinf : Infinite (chLattice (crossConfig X a b)) := by
    let m : EuclideanSpaceDim 3 := !₂[1 / 2, 1 / 2, 0]
    let pm10 : EuclideanSpaceDim 3 := embedXY (planePt (-1) 0)
    let p10 : EuclideanSpaceDim 3 := embedXY (planePt 1 0)
    let p01 : EuclideanSpaceDim 3 := embedXY (planePt 0 1)
    let S₁ : Finset (EuclideanSpaceDim 3) := {a, b, pm10}
    let S₂ : Finset (EuclideanSpaceDim 3) := {p01, p10}
    have hS₁_sub : (S₁ : Set _) ⊆ crossConfig X a b := by
      rw [crossConfig_def]
      rintro z hz; simp only [S₁, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨planePt (-1) 0, by rw [stdD11_def]; simp, rfl⟩
    have hS₂_sub : (S₂ : Set _) ⊆ crossConfig X a b := by
      rw [crossConfig_def]
      rintro z hz; simp only [S₂, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Or.inl ⟨planePt 0 1, by rw [stdD11_def]; simp, rfl⟩
      · exact Or.inl ⟨planePt 1 0, by rw [stdD11_def]; simp, rfl⟩
    have hinter_m : convexHull ℝ (S₁ : Set (EuclideanSpaceDim 3)) ∩
        convexHull ℝ (S₂ : Set (EuclideanSpaceDim 3)) = {m} := by
      refine Subset.antisymm (fun q ⟨hq₁, hq₂⟩ ↦ ?_) (singleton_subset_iff.mpr ⟨?_, ?_⟩)
      · dsimp only [S₂] at hq₂
        rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hq₂
        obtain ⟨α, γ, _, _, hαγ, hq_seg⟩ := hq₂
        have hq_coords : q 0 = γ ∧ q 1 = 1 - γ ∧ q 2 = 0 := by
          have h0 : α * 0 + γ * 1 = q 0 := by
            simpa [p01, p10, embedXY_apply] using congrArg (· 0) hq_seg
          have h1 : α * 1 + γ * 0 = q 1 := by
            simpa [p01, p10, embedXY_apply] using congrArg (· 1) hq_seg
          have h2 : α * 0 + γ * 0 = q 2 := by
            simpa [p01, p10, embedXY_apply] using congrArg (· 2) hq_seg
          exact ⟨by linarith, by linarith, by linarith⟩
        let pts1 : Fin 3 → EuclideanSpaceDim 3 := ![a, b, pm10]
        obtain ⟨w, _, _, hwsum, hwq⟩ :=
          exists_weights_fin (S := (S₁ : Set (EuclideanSpaceDim 3))) pts1
            (fun z hz ↦ by
              simp only [S₁, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
                mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]) hq₁
        simp only [Fin.sum_univ_three] at hwsum
        have hx' : w 0 * 2 + w 1 * 2 + w 2 * (-1) = q 0 := by
          simpa [Fin.sum_univ_three, pts1, a, b, pm10] using congrArg (· 0) hwq
        have hy' : w 0 * 1 + w 1 * 1 + w 2 * 0 = q 1 := by
          simpa [Fin.sum_univ_three, pts1, a, b, pm10] using congrArg (· 1) hwq
        have hγ_eq : γ = 1 / 2 := by linarith [hq_coords.1, hq_coords.2.1, hx', hy', hwsum]
        rw [mem_singleton_iff]
        exact PiLp.ext fun k ↦ by
          fin_cases k
          · exact hq_coords.1.trans (by simp [m, hγ_eq])
          · exact hq_coords.2.1.trans (by simp [m, hγ_eq]; norm_num)
          · exact hq_coords.2.2.trans (by simp [m])
      · let pts1 : Fin 3 → EuclideanSpaceDim 3 := ![a, b, pm10]
        exact mem_convexHull_of_exists_fintype ![1 / 4, 1 / 4, 1 / 2] pts1
          (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
          (fun i ↦ by fin_cases i <;> simp [pts1, S₁])
          (PiLp.ext fun k ↦ by
            fin_cases k <;> simp [pts1, a, b, pm10, m, Fin.sum_univ_three] <;> norm_num)
      · dsimp only [S₂]
        rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
        exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          PiLp.ext fun k ↦ by fin_cases k <;> simp [p01, p10, m]⟩
    have hm_comp : m ∈ configCompletion (crossConfig X a b) := by
      rw [mem_configCompletion_iff]
      have h1 := mkConvex_convexHull_finset_mem_chLattice hS₁_sub
      have h2 := mkConvex_convexHull_finset_mem_chLattice hS₂_sub
      have hinf_m :
          mkConvex (convexHull ℝ (S₁ : Set _)) (convex_convexHull ℝ _) ⊓
            mkConvex (convexHull ℝ (S₂ : Set _)) (convex_convexHull ℝ _) = singletonConvex m := by
        apply SetLike.coe_injective
        rw [coe_inf_convex, coe_mkConvex, coe_mkConvex, coe_singletonConvex, hinter_m]
      exact hinf_m ▸ inf_mem_chLattice h1 h2
    -- `{planePt 0 1, planePt (1/2) (1/2), planePt 1 0, planePt 0 0, planePt (-1) 0}` is in B pos
    let P₅ : Set EuclideanPlane :=
      {planePt 0 1, planePt (1 / 2) (1 / 2), planePt 1 0, planePt 0 0, planePt (-1) 0}
    have hP₅_B : IsBPosition P₅ := by
      rw [isBPosition_iff_verbatim]
      refine ⟨planePt 0 1, by simp [P₅], planePt (1 / 2) (1 / 2), by simp [P₅],
        planePt 1 0, by simp [P₅], planePt 0 0, by simp [P₅], planePt (-1) 0, by simp [P₅],
        ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          PiLp.ext fun k ↦ by
            fin_cases k <;> simp [AffineMap.lineMap_apply_module]; norm_num⟩,
          by simp [planePt_ext_iff], by simp [planePt_ext_iff]⟩,
        (mem_openHalfPlane_iff_perpLin (by simp [planePt_ext_iff])).mpr
          (by simp [perpLin_apply]),
        not_collinear_of_det_ne_zero (by simp)⟩
    have hP₅_sub : embedXY '' P₅ ⊆ configCompletion (crossConfig X a b) := by
      rintro _ ⟨p, hp, rfl⟩
      simp only [P₅, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact subset_configCompletion _
          (mem_crossConfig_iff.mpr (Or.inl ⟨planePt 0 1, by rw [stdD11_def]; simp, rfl⟩))
      · convert hm_comp using 1
        exact PiLp.ext fun k ↦ by fin_cases k <;> simp [m]
      · exact subset_configCompletion _
          (mem_crossConfig_iff.mpr (Or.inl ⟨planePt 1 0, by rw [stdD11_def]; simp, rfl⟩))
      · exact subset_configCompletion _
          (mem_crossConfig_iff.mpr (Or.inl ⟨planePt 0 0, by rw [stdD11_def]; simp, rfl⟩))
      · exact subset_configCompletion _
          (mem_crossConfig_iff.mpr (Or.inl ⟨planePt (-1) 0, by rw [stdD11_def]; simp, rfl⟩))
    have hinf_P₅ : Infinite (chLattice (embedXY '' P₅)) :=
      @Infinite.of_injective _ _ (infinite_chLattice_of_isBPosition hP₅_B)
        (chLatticeOrderIsoOfAffineInjective embedXY embedXY_injective P₅)
        (chLatticeOrderIsoOfAffineInjective embedXY embedXY_injective P₅).injective
    rw [← chLattice_configCompletion (crossConfig X a b)]
    exact infinite_of_chLattice_subset hP₅_sub hinf_P₅
  exact ⟨π, X, a, b, c, hsetup, hc_not_ch, hX_fin, hinf⟩

/-- Every canonical diamond configuration $D_{p,q}$ in the plane arises from the $d = 1$
cross-operator $L_{p+q+1} * c$ applied to its collinear axis. -/
theorem stdDiamond_eq_crossConfig_axis (p q : ℕ) :
    let axis : Set EuclideanPlane :=
      range fun i : Fin (p + q + 1) ↦ planePt ((i : ℝ) - p) 0
    ∃ π : AffineSubspace ℝ EuclideanPlane,
      IsCrossSetup 1 π axis (planePt 0 1) (planePt 0 (-1)) (planePt 0 0) ∧
      IsLinearConfig (p + q + 1) axis ∧
      stdDiamond p q = crossConfig axis (planePt 0 1) (planePt 0 (-1)) := by
  intro axis
  let l1 : EuclideanPlane →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ u 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hl1 (u : EuclideanPlane) : l1 u = u 1 := rfl
  let π : AffineSubspace ℝ EuclideanPlane := (LinearMap.ker l1).toAffineSubspace
  have hπ_mem (u : EuclideanPlane) : u ∈ π ↔ u 1 = 0 := Iff.rfl
  have hπ_rank : Module.finrank ℝ π.direction = 1 := by
    rw [Submodule.toAffineSubspace_direction]
    have hrr := LinearMap.finrank_range_add_finrank_ker l1
    have hrng : LinearMap.range l1 = ⊤ :=
      LinearMap.range_eq_top.mpr fun r ↦ ⟨planePt 0 r, by simp [hl1]⟩
    rw [hrng, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrr
    omega
  have hsbtw : Sbtw ℝ (planePt 0 1) (planePt 0 0) (planePt 0 (-1)) :=
    ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      PiLp.ext fun k ↦ by fin_cases k <;> simp [AffineMap.lineMap_apply_module]; norm_num⟩,
     by simp [planePt_ext_iff], by simp [planePt_ext_iff]⟩
  have hopp : π.SOppSide (planePt 0 1) (planePt 0 (-1)) :=
    hsbtw.sOppSide_of_notMem_of_mem (by simp [hπ_mem]) (by simp [hπ_mem])
  have hinter :
      segment ℝ (planePt 0 1) (planePt 0 (-1)) ∩ (π : Set EuclideanPlane) = {planePt 0 0} := by
    obtain ⟨c', hinter', _⟩ := exists_unique_inter_of_sOppSide hopp
    have h0_in :
        planePt 0 0 ∈ segment ℝ (planePt 0 1) (planePt 0 (-1)) ∩ (π : Set EuclideanPlane) :=
      ⟨hsbtw.wbtw.mem_segment, by simp [hπ_mem]⟩
    rw [hinter', mem_singleton_iff] at h0_in
    rwa [← h0_in] at hinter'
  have hchain := isStrictCollinearChain_stdAxis (p + q + 1) p
  refine ⟨π, ⟨⟨planePt 0 0, by simp [hπ_mem]⟩, hπ_rank, ?_, hopp, hinter⟩,
    isLinearConfig_iff.mpr ⟨by omega, Set.finite_range _, ?_, hchain.collinear_range⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩; simp [hπ_mem]
  · rw [Set.ncard_range_of_injective hchain.injective, Nat.card_fin]
  · ext z; rw [mem_stdDiamond_iff, mem_crossConfig_iff]
    simp only [axis, mem_range]
    constructor
    · rintro (rfl | rfl | ⟨i, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | rfl | rfl)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

/-- Except for the sporadic configuration $S_6$, every planar configuration with finite convex hull
lattice is a subconfiguration of $L_n * c$ for some collinear configuration $L_n$ and point $c$. -/
theorem planar_finite_chLattice_subconfig_crossConfig {X : Set EuclideanPlane}
    (hfin : (chLattice X : Set (ConvexLattice EuclideanPlane)).Finite)
    (hnot_sp : ¬ IsSporadicConfig X) :
    ∃ (n : ℕ) (π : AffineSubspace ℝ EuclideanPlane)
      (L : Set EuclideanPlane) (a b c : EuclideanPlane),
      IsCrossSetup 1 π L a b c ∧ IsLinearConfig n L ∧ IsSubconfig X (crossConfig L a b) := by
  rcases finite_chLattice_planar_iff.mp hfin with ⟨p, q, _, hsub⟩ | hsp
  · obtain ⟨π, hsetup, hlin, hd_eq⟩ := stdDiamond_eq_crossConfig_axis p q
    exact ⟨p + q + 1, π, _, planePt 0 1, planePt 0 (-1), planePt 0 0, hsetup, hlin,
      hd_eq ▸ hsub⟩
  · exact absurd hsp hnot_sp

end CounterexampleAndPlanarEmbedding

/-! ### Platonic solid configurations in $\mathbb{R}^3$ -/

section PlatonicSolids

/-- Canonical 3D regular octahedron vertices $\{(\pm 1, 0, 0), (0, \pm 1, 0), (0, 0, \pm 1)\}$. -/
def stdOctahedron : Set (EuclideanSpaceDim 3) :=
  {!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0], !₂[0, 0, 1], !₂[0, 0, -1]}

/-- Canonical 3D unit cube vertices $\{0, 1\}^3$. -/
def stdCube : Set (EuclideanSpaceDim 3) :=
  {p | ∀ i : Fin 3, p i = 0 ∨ p i = 1}

/-- Golden ratio $\varphi = (1 + \sqrt{5}) / 2$. -/
noncomputable def goldenPhi : ℝ :=
  (1 + Real.sqrt 5) / 2

private lemma goldenPhi_sq : goldenPhi ^ 2 = goldenPhi + 1 := by
  dsimp [goldenPhi]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma goldenPhi_gt_one : 1 < goldenPhi := by
  dsimp [goldenPhi]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

/-- Standard 20-vertex regular dodecahedron in $\mathbb{R}^3$:
$\{(\pm 1, \pm 1, \pm 1)\} \cup \{(0, \pm \varphi^{-1}, \pm \varphi)\} \cup
\{(\pm \varphi^{-1}, \pm \varphi, 0)\} \cup \{(\pm \varphi, 0, \pm \varphi^{-1})\}$. -/
noncomputable def stdDodecahedron : Set (EuclideanSpaceDim 3) :=
  {p | ∀ i : Fin 3, p i = 1 ∨ p i = -1} ∪
  {p | p 0 = 0 ∧ (p 1 = goldenPhi⁻¹ ∨ p 1 = -goldenPhi⁻¹) ∧
    (p 2 = goldenPhi ∨ p 2 = -goldenPhi)} ∪
  {p | (p 0 = goldenPhi⁻¹ ∨ p 0 = -goldenPhi⁻¹) ∧ (p 1 = goldenPhi ∨ p 1 = -goldenPhi) ∧
    p 2 = 0} ∪
  {p | (p 0 = goldenPhi ∨ p 0 = -goldenPhi) ∧ p 1 = 0 ∧
    (p 2 = goldenPhi⁻¹ ∨ p 2 = -goldenPhi⁻¹)}

/-- Standard 12-vertex regular icosahedron in $\mathbb{R}^3$:
$\{(0, \pm 1, \pm \varphi)\} \cup \{(\pm 1, \pm \varphi, 0)\} \cup \{(\pm \varphi, 0, \pm 1)\}$. -/
noncomputable def stdIcosahedron : Set (EuclideanSpaceDim 3) :=
  {p | p 0 = 0 ∧ (p 1 = 1 ∨ p 1 = -1) ∧ (p 2 = goldenPhi ∨ p 2 = -goldenPhi)} ∪
  {p | (p 0 = 1 ∨ p 0 = -1) ∧ (p 1 = goldenPhi ∨ p 1 = -goldenPhi) ∧ p 2 = 0} ∪
  {p | (p 0 = goldenPhi ∨ p 0 = -goldenPhi) ∧ p 1 = 0 ∧ (p 2 = 1 ∨ p 2 = -1)}

private lemma crossConfig_embedXY_stdD11_finite :
    Finite (chLattice (crossConfig (embedXY '' stdD11) !₂[0, 0, 1] !₂[0, 0, -1])) := by
  let l2 : EuclideanSpaceDim 3 →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ u 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π : AffineSubspace ℝ (EuclideanSpaceDim 3) := (LinearMap.ker l2).toAffineSubspace
  have hπ_mem (u : EuclideanSpaceDim 3) : u ∈ π ↔ u 2 = 0 := Iff.rfl
  have hπ_rank : Module.finrank ℝ π.direction = 2 := by
    rw [Submodule.toAffineSubspace_direction]
    have hrr := LinearMap.finrank_range_add_finrank_ker l2
    have hrng : LinearMap.range l2 = ⊤ :=
      LinearMap.range_eq_top.mpr fun r ↦ ⟨!₂[0, 0, r], rfl⟩
    rw [hrng, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrr
    omega
  have hsbtw : Sbtw ℝ (!₂[0, 0, 1] : EuclideanSpaceDim 3) 0 !₂[0, 0, -1] :=
    ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      PiLp.ext fun k ↦ by fin_cases k <;> simp [AffineMap.lineMap_apply_module]; norm_num⟩,
     fun h ↦ by have := congrArg (· 2) h; simp at this,
     fun h ↦ by have := congrArg (· 2) h; simp at this⟩
  have hopp : π.SOppSide !₂[0, 0, 1] !₂[0, 0, -1] :=
    hsbtw.sOppSide_of_notMem_of_mem (by simp [hπ_mem]) (by simp [hπ_mem])
  have hinter :
      segment ℝ (!₂[0, 0, 1] : EuclideanSpaceDim 3) !₂[0, 0, -1] ∩
        (π : Set (EuclideanSpaceDim 3)) = {0} := by
    obtain ⟨c', hinter', _⟩ := exists_unique_inter_of_sOppSide hopp
    have h0_in :
        (0 : EuclideanSpaceDim 3) ∈
          segment ℝ (!₂[0, 0, 1] : EuclideanSpaceDim 3) !₂[0, 0, -1] ∩
            (π : Set (EuclideanSpaceDim 3)) :=
      ⟨hsbtw.wbtw.mem_segment, by simp [hπ_mem]⟩
    rw [hinter', mem_singleton_iff] at h0_in
    rwa [← h0_in] at hinter'
  have hsetup : IsCrossSetup 2 π (embedXY '' stdD11) !₂[0, 0, 1] !₂[0, 0, -1] 0 :=
    ⟨⟨0, by simp [hπ_mem]⟩, hπ_rank, by rintro _ ⟨p, _, rfl⟩; simp [hπ_mem], hopp, hinter⟩
  have h0_mem : (0 : EuclideanSpaceDim 3) ∈ configCompletion (embedXY '' stdD11) :=
    subset_configCompletion _ ⟨planePt 0 0, by rw [stdD11_def]; simp,
      PiLp.ext fun k ↦ by fin_cases k <;> simp⟩
  have hD11_fin : Finite (chLattice (embedXY '' stdD11)) := by
    have h1 : Finite (chLattice stdD11) :=
      (stdDiamond_one_one_eq_stdD11 ▸
        (isDiamondConfig_stdDiamond (p := 1) (q := 1) (by simp)).finite_chLattice).to_subtype
    exact Finite.of_equiv (chLattice stdD11)
      (chLatticeOrderIsoOfAffineInjective embedXY embedXY_injective stdD11).toEquiv
  exact (chLattice_crossConfig_finite_iff_of_mem_completion hsetup h0_mem).mp hD11_fin

/-- The 3D tetrahedron generates a finite convex hull lattice
$\mathscr{K}^3(\text{tetrahedron})$. -/
theorem tetrahedron_chLattice_finite : Finite (chLattice stdTetrahedron) := by
  have := crossConfig_embedXY_stdD11_finite
  have hfin_set :
      (chLattice (crossConfig (embedXY '' stdD11) !₂[0, 0, 1] !₂[0, 0, -1]) :
        Set (ConvexLattice (EuclideanSpaceDim 3))).Finite :=
    Set.toFinite _
  refine (hfin_set.subset (chLattice_mono ?_)).to_subtype
  rw [stdTetrahedron_def, crossConfig_def]
  rintro _ (rfl | rfl | rfl | rfl)
  · exact Or.inl ⟨planePt 0 0, by rw [stdD11_def]; simp, PiLp.ext fun k ↦ by fin_cases k <;> simp⟩
  · exact Or.inl ⟨planePt 1 0, by rw [stdD11_def]; simp, PiLp.ext fun k ↦ by fin_cases k <;> simp⟩
  · exact Or.inl ⟨planePt 0 1, by rw [stdD11_def]; simp, PiLp.ext fun k ↦ by fin_cases k <;> simp⟩
  · exact Or.inr (Or.inl rfl)

/-- The 3D regular octahedron generates a finite convex hull lattice
$\mathscr{K}^3(\text{octahedron})$. -/
theorem octahedron_chLattice_finite : Finite (chLattice stdOctahedron) := by
  have := crossConfig_embedXY_stdD11_finite
  have hfin_set :
      (chLattice (crossConfig (embedXY '' stdD11) !₂[0, 0, 1] !₂[0, 0, -1]) :
        Set (ConvexLattice (EuclideanSpaceDim 3))).Finite :=
    Set.toFinite _
  refine (hfin_set.subset (chLattice_mono ?_)).to_subtype
  rw [crossConfig_def]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact Or.inl ⟨planePt 1 0, by rw [stdD11_def]; simp, PiLp.ext fun k ↦ by fin_cases k <;> simp⟩
  · exact Or.inl ⟨planePt (-1) 0, by rw [stdD11_def]; simp,
      PiLp.ext fun k ↦ by fin_cases k <;> simp⟩
  · exact Or.inl ⟨planePt 0 1, by rw [stdD11_def]; simp, PiLp.ext fun k ↦ by fin_cases k <;> simp⟩
  · exact Or.inl ⟨planePt 0 (-1), by rw [stdD11_def]; simp,
      PiLp.ext fun k ↦ by fin_cases k <;> simp⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The 3D unit cube generates an infinite convex hull lattice $\mathscr{K}^3(\text{cube})$. -/
theorem cube_chLattice_infinite : Infinite (chLattice stdCube) := by
  -- Diagonal face intersection `(1/2, 1/2, 0)` lies in `configCompletion stdCube`
  let m : EuclideanSpaceDim 3 := !₂[1 / 2, 1 / 2, 0]
  have hm_comp : m ∈ configCompletion stdCube := by
    have hinter :
        segment ℝ (!₂[0, 0, 0] : EuclideanSpaceDim 3) !₂[1, 1, 0] ∩
          segment ℝ !₂[1, 0, 0] !₂[0, 1, 0] = {m} := by
      refine Subset.antisymm (fun q ⟨hq₁, hq₂⟩ ↦ ?_) (singleton_subset_iff.mpr ⟨?_, ?_⟩)
      · obtain ⟨t₁, _, ht₁⟩ := (segment_eq_image ℝ !₂[0, 0, 0] !₂[1, 1, 0]).subset hq₁
        obtain ⟨t₂, _, ht₂⟩ := (segment_eq_image ℝ !₂[1, 0, 0] !₂[0, 1, 0]).subset hq₂
        have hx1 : (1 - t₁) * 0 + t₁ * 1 = q 0 := by simpa using congrArg (· 0) ht₁
        have hy1 : (1 - t₁) * 0 + t₁ * 1 = q 1 := by simpa using congrArg (· 1) ht₁
        have hz1 : (1 - t₁) * 0 + t₁ * 0 = q 2 := by simpa using congrArg (· 2) ht₁
        have hx2 : (1 - t₂) * 1 + t₂ * 0 = q 0 := by simpa using congrArg (· 0) ht₂
        have hy2 : (1 - t₂) * 0 + t₂ * 1 = q 1 := by simpa using congrArg (· 1) ht₂
        rw [mem_singleton_iff]
        exact PiLp.ext fun k ↦ by
          fin_cases k
          · change q 0 = m 0; simp [m]; linarith
          · change q 1 = m 1; simp [m]; linarith
          · change q 2 = m 2; simp [m]; linarith
      · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          PiLp.ext fun k ↦ by fin_cases k <;> simp [m]⟩
      · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          PiLp.ext fun k ↦ by fin_cases k <;> simp [m]⟩
    exact mem_configCompletion_of_segment_inter_eq_singleton
      (subset_configCompletion _ fun i ↦ by fin_cases i <;> simp)
      (subset_configCompletion _ fun i ↦ by fin_cases i <;> simp)
      (subset_configCompletion _ fun i ↦ by fin_cases i <;> simp)
      (subset_configCompletion _ fun i ↦ by fin_cases i <;> simp) hinter
  let embedDiag : EuclideanPlane →ᵃ[ℝ] EuclideanSpaceDim 3 :=
    LinearMap.toAffineMap
      { toFun := fun p ↦ !₂[p 0, p 0, p 1]
        map_add' := fun p q ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp
        map_smul' := fun r p ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp }
  have hdiag_inj : Function.Injective embedDiag := fun p q h ↦
    PiLp.ext fun k ↦ by
      fin_cases k
      · simpa [embedDiag] using congrArg (· 0) h
      · simpa [embedDiag] using congrArg (· 2) h
  let P₅ : Set EuclideanPlane :=
    {planePt 0 0, planePt (1 / 2) 0, planePt 1 0, planePt 0 1, planePt 1 1}
  have hP₅_B : IsBPosition P₅ := by
    rw [isBPosition_iff_verbatim]
    refine ⟨planePt 0 0, by simp [P₅], planePt (1 / 2) 0, by simp [P₅],
      planePt 1 0, by simp [P₅], planePt 0 1, by simp [P₅], planePt 1 1, by simp [P₅],
      ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
        PiLp.ext fun k ↦ by fin_cases k <;> simp [AffineMap.lineMap_apply_module]⟩,
        by simp [planePt_ext_iff], by simp [planePt_ext_iff]⟩,
      (mem_openHalfPlane_iff_perpLin (by simp [planePt_ext_iff])).mpr
        (by simp [perpLin_apply]),
      not_collinear_of_det_ne_zero (by simp)⟩
  have hsub : embedDiag '' P₅ ⊆ configCompletion stdCube := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [P₅, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact subset_configCompletion _ fun i ↦ by fin_cases i <;> simp [embedDiag]
    · convert hm_comp using 1
      exact PiLp.ext fun k ↦ by fin_cases k <;> simp [embedDiag, m]
    · exact subset_configCompletion _ fun i ↦ by fin_cases i <;> simp [embedDiag]
    · exact subset_configCompletion _ fun i ↦ by fin_cases i <;> simp [embedDiag]
    · exact subset_configCompletion _ fun i ↦ by fin_cases i <;> simp [embedDiag]
  have hinf_P₅ : Infinite (chLattice (embedDiag '' P₅)) :=
    @Infinite.of_injective _ _ (infinite_chLattice_of_isBPosition hP₅_B)
      (chLatticeOrderIsoOfAffineInjective embedDiag hdiag_inj P₅)
      (chLatticeOrderIsoOfAffineInjective embedDiag hdiag_inj P₅).injective
  rw [← chLattice_configCompletion stdCube]
  exact infinite_of_chLattice_subset hsub hinf_P₅

/-- The 3D regular dodecahedron generates an infinite convex hull lattice
$\mathscr{K}^3(\text{dodecahedron})$. -/
theorem dodecahedron_chLattice_infinite : Infinite (chLattice stdDodecahedron) := by
  -- `{±1}^3 ⊆ stdDodecahedron` is the image of `stdCube` under `p ↦ 2 • p - (1, 1, 1)`
  let scale : EuclideanSpaceDim 3 →ᵃ[ℝ] EuclideanSpaceDim 3 :=
    { toFun := fun p ↦ (2 : ℝ) • p - !₂[1, 1, 1]
      linear := (2 : ℝ) • LinearMap.id
      map_vadd' := fun p v ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp <;> ring }
  have hscale_inj : Function.Injective scale := fun p q h ↦
    PiLp.ext fun k ↦ by
      fin_cases k
      · simpa [scale] using congrArg (· 0) h
      · simpa [scale] using congrArg (· 1) h
      · simpa [scale] using congrArg (· 2) h
  have hsub : scale '' stdCube ⊆ stdDodecahedron := by
    rintro _ ⟨p, hp, rfl⟩
    refine Or.inl (Or.inl (Or.inl fun i ↦ ?_))
    fin_cases i
    · rcases hp 0 with h0 | h1
      · right; simp [scale, h0]
      · left; simp [scale, h1]; norm_num
    · rcases hp 1 with h0 | h1
      · right; simp [scale, h0]
      · left; simp [scale, h1]; norm_num
    · rcases hp 2 with h0 | h1
      · right; simp [scale, h0]
      · left; simp [scale, h1]; norm_num
  have hinf_cube : Infinite (chLattice (scale '' stdCube)) :=
    @Infinite.of_injective _ _ cube_chLattice_infinite
      (chLatticeOrderIsoOfAffineInjective scale hscale_inj stdCube)
      (chLatticeOrderIsoOfAffineInjective scale hscale_inj stdCube).injective
  exact infinite_of_chLattice_subset hsub hinf_cube

/-- The 3D regular icosahedron generates an infinite convex hull lattice
$\mathscr{K}^3(\text{icosahedron})$. -/
theorem icosahedron_chLattice_infinite : Infinite (chLattice stdIcosahedron) := by
  -- Embed the pentagonal vertex-neighborhood plane `(u, φ - φ v, v)` into `stdIcosahedron`
  let icoPlane : EuclideanPlane →ᵃ[ℝ] EuclideanSpaceDim 3 :=
    { toFun := fun p ↦ !₂[p 0, goldenPhi - goldenPhi * p 1, p 1]
      linear :=
        { toFun := fun p ↦ !₂[p 0, -goldenPhi * p 1, p 1]
          map_add' := fun p q ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp; ring
          map_smul' := fun r p ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp; ring }
      map_vadd' := fun p v ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp; ring }
  have hico_inj : Function.Injective icoPlane := fun p q h ↦
    PiLp.ext fun k ↦ by
      fin_cases k
      · simpa [icoPlane] using congrArg (· 0) h
      · simpa [icoPlane] using congrArg (· 2) h
  let P₅ : Set EuclideanPlane :=
    {planePt (-1) 0, planePt 1 0, planePt (-goldenPhi) 1, planePt goldenPhi 1,
      planePt 0 goldenPhi}
  have hsub : icoPlane '' P₅ ⊆ stdIcosahedron := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [P₅, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inr (by simp [icoPlane]))
    · exact Or.inl (Or.inr (by simp [icoPlane]))
    · exact Or.inr (by simp [icoPlane])
    · exact Or.inr (by simp [icoPlane])
    · refine Or.inl (Or.inl ⟨by simp [icoPlane], Or.inr ?_, Or.inl (by simp [icoPlane])⟩)
      dsimp [icoPlane]
      simp only [planePt_apply_one]
      nlinarith [goldenPhi_sq]
  -- Show `configCompletion P₅` is in B position via the diagonal intersection `(0, 1/(φ + 1))`
  have hφ_gt1 := goldenPhi_gt_one
  have hφ_pos : 0 < goldenPhi := by linarith
  have hφ1_pos : 0 < goldenPhi + 1 := by linarith
  let m : EuclideanPlane := planePt 0 (1 / (goldenPhi + 1))
  have hinter :
      segment ℝ (planePt (-1) 0) (planePt goldenPhi 1) ∩
        segment ℝ (planePt 1 0) (planePt (-goldenPhi) 1) = {m} := by
    refine Subset.antisymm (fun q ⟨hq₁, hq₂⟩ ↦ ?_) (singleton_subset_iff.mpr ⟨?_, ?_⟩)
    · obtain ⟨t₁, _, ht₁⟩ := (segment_eq_image ℝ (planePt (-1) 0) (planePt goldenPhi 1)).subset hq₁
      obtain ⟨t₂, _, ht₂⟩ := (segment_eq_image ℝ (planePt 1 0) (planePt (-goldenPhi) 1)).subset hq₂
      dsimp only at ht₁ ht₂
      have hx1 := congrArg (· 0) ht₁; have hy1 := congrArg (· 1) ht₁
      have hx2 := congrArg (· 0) ht₂; have hy2 := congrArg (· 1) ht₂
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_zero,
        planePt_apply_one] at hx1 hy1 hx2 hy2
      have ht_eq : t₁ = t₂ := by
        have hsum : (goldenPhi + 1) * (t₁ - t₂) = 0 := by nlinarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hφ1_pos.ne')
      have ht1_val : t₁ = 1 / (goldenPhi + 1) := by
        have h1 : (goldenPhi + 1) * t₁ = 1 := by nlinarith
        field_simp [hφ1_pos.ne']; linarith
      rw [mem_singleton_iff]
      exact PiLp.ext fun k ↦ by
        fin_cases k
        · change q 0 = m 0
          rw [← hx1, ht1_val]
          simp only [m, planePt_apply_zero]
          field_simp [hφ1_pos.ne']; ring
        · change q 1 = m 1
          rw [← hy1, ht1_val]
          simp [m]
    · refine ⟨goldenPhi / (goldenPhi + 1), 1 / (goldenPhi + 1), by positivity, by positivity,
        by field_simp [hφ1_pos.ne'], PiLp.ext fun k ↦ ?_⟩
      fin_cases k
      · simp [m]; field_simp [hφ1_pos.ne']; ring
      · simp [m]
    · refine ⟨goldenPhi / (goldenPhi + 1), 1 / (goldenPhi + 1), by positivity, by positivity,
        by field_simp [hφ1_pos.ne'], PiLp.ext fun k ↦ ?_⟩
      fin_cases k
      · simp [m]; field_simp [hφ1_pos.ne']; ring
      · simp [m]
  have hm_comp : m ∈ configCompletion P₅ :=
    mem_configCompletion_of_segment_inter_eq_singleton
      (subset_configCompletion _ (by simp [P₅]))
      (subset_configCompletion _ (by simp [P₅]))
      (subset_configCompletion _ (by simp [P₅]))
      (subset_configCompletion _ (by simp [P₅])) hinter
  have hB_comp : IsBPosition (configCompletion P₅) := by
    rw [isBPosition_iff_verbatim]
    refine ⟨planePt (-1) 0, subset_configCompletion _ (by simp [P₅]), m, hm_comp,
      planePt goldenPhi 1, subset_configCompletion _ (by simp [P₅]),
      planePt (-goldenPhi) 1, subset_configCompletion _ (by simp [P₅]),
      planePt 0 goldenPhi, subset_configCompletion _ (by simp [P₅]), ?_, ?_, ?_⟩
    · refine ⟨⟨1 / (goldenPhi + 1), ⟨by positivity, ?_⟩, PiLp.ext fun k ↦ ?_⟩, ?_, ?_⟩
      · rw [div_le_one hφ1_pos]; linarith
      · fin_cases k
        · simp [m, AffineMap.lineMap_apply_module]; field_simp [hφ1_pos.ne']; ring
        · simp [m, AffineMap.lineMap_apply_module]
      · intro h; have := congrArg (· 0) h; simp [m] at this
      · intro h; have := congrArg (· 0) h; simp [m] at this; linarith
    · refine (mem_openHalfPlane_iff_perpLin
        (fun h ↦ by have := congrArg (· 1) h; simp at this)).mpr ?_
      simp only [perpLin_apply, PiLp.sub_apply, planePt_apply_zero, planePt_apply_one]
      have h1 : (goldenPhi - -1) * (1 - 0) - (1 - 0) * (-goldenPhi - -1) = 2 * goldenPhi := by ring
      have h2 : (goldenPhi - -1) * (goldenPhi - 0) - (1 - 0) * (0 - -1) = 2 * goldenPhi := by
        nlinarith [goldenPhi_sq]
      rw [h1, h2]
      positivity
    · refine not_collinear_of_det_ne_zero ?_
      simp only [m, planePt_apply_zero, planePt_apply_one]
      have hdet :
          (0 - -goldenPhi) * (1 / (goldenPhi + 1) - 1) -
            (goldenPhi - 1) * (0 - -goldenPhi) = -2 := by
        field_simp [hφ1_pos.ne']
        nlinarith [goldenPhi_sq]
      linarith
  have hinf_P₅ : Infinite (chLattice P₅) := by
    rw [← chLattice_configCompletion P₅]
    exact infinite_chLattice_of_isBPosition hB_comp
  have hinf_img : Infinite (chLattice (icoPlane '' P₅)) :=
    @Infinite.of_injective _ _ hinf_P₅
      (chLatticeOrderIsoOfAffineInjective icoPlane hico_inj P₅)
      (chLatticeOrderIsoOfAffineInjective icoPlane hico_inj P₅).injective
  exact infinite_of_chLattice_subset hsub hinf_img

end PlatonicSolids

/-! ### Skew-line sums $L_p + L_q$ and triangular-line sums $T_p + L_q$ -/

section SkewLinesAndTriangularLineSums

private lemma skew_canonical_inter_eq {U₁ U₂ V₁ V₂ : Set (EuclideanSpaceDim 3)}
    (hU₁ : Convex ℝ U₁) (hU₂ : Convex ℝ U₂) (hV₁ : Convex ℝ V₁) (hV₂ : Convex ℝ V₂)
    (hU₁_c : ∀ u ∈ U₁, u 1 = 0 ∧ u 2 = 0) (hU₂_c : ∀ u ∈ U₂, u 1 = 0 ∧ u 2 = 0)
    (hV₁_c : ∀ v ∈ V₁, v 0 = 0 ∧ v 2 = 1) (hV₂_c : ∀ v ∈ V₂, v 0 = 0 ∧ v 2 = 1) :
    convexHull ℝ (U₁ ∪ V₁) ∩ convexHull ℝ (U₂ ∪ V₂) =
      convexHull ℝ ((U₁ ∩ U₂) ∪ (V₁ ∩ V₂)) := by
  refine Subset.antisymm (fun q ⟨hq₁, hq₂⟩ ↦ ?_)
    (subset_inter
      (convexHull_mono (union_subset_union inter_subset_left inter_subset_left))
      (convexHull_mono (union_subset_union inter_subset_right inter_subset_right)))
  rw [mem_convexHull_union_of_convex hU₁ hV₁] at hq₁
  rw [mem_convexHull_union_of_convex hU₂ hV₂] at hq₂
  rw [mem_convexHull_union_of_convex (hU₁.inter hU₂) (hV₁.inter hV₂)]
  have z_mid {u v : EuclideanSpaceDim 3} (s : ℝ)
      (hu : u 1 = 0 ∧ u 2 = 0) (hv : v 0 = 0 ∧ v 2 = 1) :
      ((1 - s) • u + s • v) 2 = s ∧
        ((1 - s) • u + s • v) 0 = (1 - s) * u 0 ∧
        ((1 - s) • u + s • v) 1 = s * v 1 := by
    simp [hu.1, hu.2, hv.1, hv.2]
  rcases hq₁ with hqU₁ | hqV₁ | ⟨u₁, hu₁, v₁, hv₁, s₁, hs₁0, hs₁1, hq_eq₁⟩ <;>
    rcases hq₂ with hqU₂ | hqV₂ | ⟨u₂, hu₂, v₂, hv₂, s₂, hs₂0, hs₂1, hq_eq₂⟩
  · exact Or.inl ⟨hqU₁, hqU₂⟩
  · linarith [(hU₁_c q hqU₁).2, (hV₂_c q hqV₂).2]
  · have hz := (z_mid s₂ (hU₂_c u₂ hu₂) (hV₂_c v₂ hv₂)).1
    rw [← hq_eq₂, (hU₁_c q hqU₁).2] at hz; linarith
  · linarith [(hV₁_c q hqV₁).2, (hU₂_c q hqU₂).2]
  · exact Or.inr (Or.inl ⟨hqV₁, hqV₂⟩)
  · have hz := (z_mid s₂ (hU₂_c u₂ hu₂) (hV₂_c v₂ hv₂)).1
    rw [← hq_eq₂, (hV₁_c q hqV₁).2] at hz; linarith
  · have hz := (z_mid s₁ (hU₁_c u₁ hu₁) (hV₁_c v₁ hv₁)).1
    rw [← hq_eq₁, (hU₂_c q hqU₂).2] at hz; linarith
  · have hz := (z_mid s₁ (hU₁_c u₁ hu₁) (hV₁_c v₁ hv₁)).1
    rw [← hq_eq₁, (hV₂_c q hqV₂).2] at hz; linarith
  · have hm1 := z_mid s₁ (hU₁_c u₁ hu₁) (hV₁_c v₁ hv₁)
    have hm2 := z_mid s₂ (hU₂_c u₂ hu₂) (hV₂_c v₂ hv₂)
    rw [← hq_eq₁] at hm1
    rw [← hq_eq₂] at hm2
    have hs_eq : s₁ = s₂ := hm1.1.symm.trans hm2.1
    subst hs_eq
    have hu_eq : u₁ = u₂ := PiLp.ext fun k ↦ by
      fin_cases k
      · exact mul_left_cancel₀ (sub_pos.mpr hs₁1).ne' (hm1.2.1.symm.trans hm2.2.1)
      · exact (hU₁_c u₁ hu₁).1.trans (hU₂_c u₂ hu₂).1.symm
      · exact (hU₁_c u₁ hu₁).2.trans (hU₂_c u₂ hu₂).2.symm
    have hv_eq : v₁ = v₂ := PiLp.ext fun k ↦ by
      fin_cases k
      · exact (hV₁_c v₁ hv₁).1.trans (hV₂_c v₂ hv₂).1.symm
      · exact mul_left_cancel₀ hs₁0.ne' (hm1.2.2.symm.trans hm2.2.2)
      · exact (hV₁_c v₁ hv₁).2.trans (hV₂_c v₂ hv₂).2.symm
    subst hu_eq hv_eq
    exact Or.inr (Or.inr ⟨u₁, ⟨hu₁, hu₂⟩, v₁, ⟨hv₁, hv₂⟩, s₁, hs₁0, hs₁1, hq_eq₁⟩)

private lemma skew_canonical_basis_equiv {ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpaceDim 3)}
    {p₁ p₂ : EuclideanSpaceDim 3}
    (hr₁ : Module.finrank ℝ ℓ₁.direction = 1) (hr₂ : Module.finrank ℝ ℓ₂.direction = 1)
    (hdisj : ((ℓ₁ : Set (EuclideanSpaceDim 3)) ∩ (ℓ₂ : Set (EuclideanSpaceDim 3))) = ∅)
    (hne_dir : ℓ₁.direction ≠ ℓ₂.direction)
    (hp₁ : p₁ ∈ ℓ₁) (hp₂ : p₂ ∈ ℓ₂) :
    ∃ Φ : EuclideanSpaceDim 3 ≃ᵃ[ℝ] EuclideanSpaceDim 3,
      (∀ z ∈ ℓ₁, (Φ z) 1 = 0 ∧ (Φ z) 2 = 0) ∧
      (∀ z ∈ ℓ₂, (Φ z) 0 = 0 ∧ (Φ z) 2 = 1) := by
  have hnt₁ : Nontrivial ℓ₁.direction :=
    Module.finrank_pos_iff (R := ℝ) |>.mp (by rw [hr₁]; exact zero_lt_one)
  have hnt₂ : Nontrivial ℓ₂.direction :=
    Module.finrank_pos_iff (R := ℝ) |>.mp (by rw [hr₂]; exact zero_lt_one)
  obtain ⟨⟨v₁, hv₁⟩, hv₁_0⟩ := exists_ne (0 : ℓ₁.direction)
  obtain ⟨⟨v₂, hv₂⟩, hv₂_0⟩ := exists_ne (0 : ℓ₂.direction)
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ hv₁_0 (Subtype.ext h)
  have hv₂_ne : v₂ ≠ 0 := fun h ↦ hv₂_0 (Subtype.ext h)
  have hsp₁ : Submodule.span ℝ ({v₁} : Set (EuclideanSpaceDim 3)) = ℓ₁.direction :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hv₁))
      ((finrank_span_singleton hv₁_ne).trans hr₁.symm)
  have hsp₂ : Submodule.span ℝ ({v₂} : Set (EuclideanSpaceDim 3)) = ℓ₂.direction :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hv₂))
      ((finrank_span_singleton hv₂_ne).trans hr₂.symm)
  let vecs : Fin 3 → EuclideanSpaceDim 3 := ![v₁, v₂, p₂ - p₁]
  have hli : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    dsimp [vecs] at hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hmeet : (-c 0 / c 2) • v₁ +ᵥ p₁ = (c 1 / c 2) • v₂ +ᵥ p₂ := by
        simp only [vadd_eq_add]
        have hmul := congrArg ((c 2)⁻¹ • ·) hc
        simp only [smul_add, smul_smul, smul_sub, smul_zero] at hmul
        have h_c2 : (c 2)⁻¹ * c 2 = 1 := inv_mul_cancel₀ h2
        simp only [h_c2, one_smul] at hmul
        have h0' : -c 0 / c 2 = -((c 2)⁻¹ * c 0) := by ring
        have h1' : c 1 / c 2 = (c 2)⁻¹ * c 1 := by ring
        rw [h0', h1', neg_smul]
        apply eq_of_sub_eq_zero
        calc (-(((c 2)⁻¹ * c 0) • v₁) + p₁) - (((c 2)⁻¹ * c 1) • v₂ + p₂)
            = -(((c 2)⁻¹ * c 0) • v₁ + ((c 2)⁻¹ * c 1) • v₂ + (p₂ - p₁)) := by abel
          _ = 0 := by rw [hmul, neg_zero]
      have hm1 : (-c 0 / c 2) • v₁ +ᵥ p₁ ∈ (ℓ₁ : Set (EuclideanSpaceDim 3)) :=
        ℓ₁.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hv₁) hp₁
      have hm2 : (c 1 / c 2) • v₂ +ᵥ p₂ ∈ (ℓ₂ : Set (EuclideanSpaceDim 3)) :=
        ℓ₂.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hv₂) hp₂
      have hboth :
          (-c 0 / c 2) • v₁ +ᵥ p₁ ∈
            (ℓ₁ : Set (EuclideanSpaceDim 3)) ∩ (ℓ₂ : Set (EuclideanSpaceDim 3)) :=
        ⟨hm1, hmeet ▸ hm2⟩
      rw [hdisj] at hboth
      exact notMem_empty _ hboth
    rw [hc2, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have hv₁_in : v₁ ∈ ℓ₂.direction := by
        have hv_eq : v₁ = (-c 1 / c 0) • v₂ := by
          have hmul := congrArg ((c 0)⁻¹ • ·) hc
          simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ h0, one_smul] at hmul
          rw [show -c 1 / c 0 = -((c 0)⁻¹ * c 1) by ring, neg_smul]
          exact eq_neg_of_add_eq_zero_left hmul
        rw [hv_eq]
        exact Submodule.smul_mem _ _ hv₂
      exact hne_dir (hsp₁.symm.trans (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (singleton_subset_iff.mpr hv₁_in))
        ((finrank_span_singleton hv₁_ne).trans hr₂.symm)))
    rw [hc0, zero_smul, zero_add] at hc
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hv₂_ne
    intro i; fin_cases i <;> assumption
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpaceDim 3) :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hB_apply (i : Fin 3) : B i = vecs i := by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  let L : EuclideanSpaceDim 3 ≃ₗ[ℝ] EuclideanSpaceDim 3 :=
    B.equivFun.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv
  have hL_coord (u : EuclideanSpaceDim 3) (k : Fin 3) : L u k = B.repr u k := rfl
  let Φ : EuclideanSpaceDim 3 ≃ᵃ[ℝ] EuclideanSpaceDim 3 :=
    (AffineEquiv.vaddConst ℝ (-p₁)).trans L.toAffineEquiv
  have hΦ_apply (z : EuclideanSpaceDim 3) : Φ z = L (z - p₁) := by
    simp [Φ, vadd_eq_add, sub_eq_add_neg]
  refine ⟨Φ, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hdir : z - p₁ ∈ ℓ₁.direction := by
      rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hz hp₁
    rw [← hsp₁, Submodule.mem_span_singleton] at hdir
    obtain ⟨r, hr⟩ := hdir
    rw [hΦ_apply, ← hr, show v₁ = B 0 from (hB_apply 0).symm, map_smul]
    exact ⟨by simp [hL_coord], by simp [hL_coord]⟩
  · have hdir : z - p₂ ∈ ℓ₂.direction := by
      rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hz hp₂
    rw [← hsp₂, Submodule.mem_span_singleton] at hdir
    obtain ⟨r, hr⟩ := hdir
    have hz_eq : z - p₁ = r • B 1 + B 2 := by
      rw [hB_apply 1, hB_apply 2]; dsimp [vecs]; rw [hr]; abel
    rw [hΦ_apply, hz_eq, map_add, map_smul]
    exact ⟨by simp [hL_coord], by simp [hL_coord]⟩

private noncomputable def skewCanonicalProductOrderIso
    {A' B' : Set (EuclideanSpaceDim 3)}
    (hA' : ∀ u ∈ A', u 1 = 0 ∧ u 2 = 0) (hB' : ∀ v ∈ B', v 0 = 0 ∧ v 2 = 1) :
    chLattice A' × chLattice B' ≃o chLattice (A' ∪ B') := by
  have hZA_c {Z : ConvexLattice (EuclideanSpaceDim 3)} (hZ : Z ∈ chLattice A') :
      ∀ u ∈ (Z : Set (EuclideanSpaceDim 3)), u 1 = 0 ∧ u 2 = 0 := by
    refine chLattice_induction
      (P := fun C ↦ ∀ u ∈ (C : Set (EuclideanSpaceDim 3)), u 1 = 0 ∧ u 2 = 0)
      (by simp) (fun x hx u hu ↦ by rw [coe_singletonConvex] at hu; exact hu ▸ hA' x hx)
      (fun C₁ C₂ _ _ ih₁ ih₂ u hu ↦ ?_)
      (fun C₁ C₂ _ _ ih₁ _ u hu ↦ by rw [coe_inf_convex] at hu; exact ih₁ u hu.1) hZ
    let l12 : EuclideanSpaceDim 3 →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun w ↦ (w 1, w 2)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    have hker :
        (C₁ : Set (EuclideanSpaceDim 3)) ∪ (C₂ : Set (EuclideanSpaceDim 3)) ⊆
          (LinearMap.ker l12 : Set (EuclideanSpaceDim 3)) := by
      rintro w (hw | hw)
      · exact Prod.ext (ih₁ w hw).1 (ih₁ w hw).2
      · exact Prod.ext (ih₂ w hw).1 (ih₂ w hw).2
    have hu_ker : u ∈ (LinearMap.ker l12 : Set (EuclideanSpaceDim 3)) :=
      convexHull_min hker (LinearMap.ker l12).convex hu
    exact Prod.mk.inj hu_ker
  have hZB_c {Z : ConvexLattice (EuclideanSpaceDim 3)} (hZ : Z ∈ chLattice B') :
      ∀ v ∈ (Z : Set (EuclideanSpaceDim 3)), v 0 = 0 ∧ v 2 = 1 := by
    refine chLattice_induction
      (P := fun C ↦ ∀ v ∈ (C : Set (EuclideanSpaceDim 3)), v 0 = 0 ∧ v 2 = 1)
      (by simp) (fun x hx v hv ↦ by rw [coe_singletonConvex] at hv; exact hv ▸ hB' x hx)
      (fun C₁ C₂ _ _ ih₁ ih₂ v hv ↦ ?_)
      (fun C₁ C₂ _ _ ih₁ _ v hv ↦ by rw [coe_inf_convex] at hv; exact ih₁ v hv.1) hZ
    let aff02 : EuclideanSpaceDim 3 →ᵃ[ℝ] ℝ × ℝ :=
      { toFun := fun w ↦ (w 0, w 2)
        linear :=
          { toFun := fun w ↦ (w 0, w 2)
            map_add' := fun _ _ ↦ by ext <;> simp
            map_smul' := fun _ _ ↦ by ext <;> simp }
        map_vadd' := fun _ _ ↦ by ext <;> simp [add_comm] }
    have hsub :
        (C₁ : Set (EuclideanSpaceDim 3)) ∪ (C₂ : Set (EuclideanSpaceDim 3)) ⊆
          aff02 ⁻¹' {(0, 1)} := by
      rintro w (hw | hw)
      · exact mem_singleton_iff.mpr (Prod.ext (ih₁ w hw).1 (ih₁ w hw).2)
      · exact mem_singleton_iff.mpr (Prod.ext (ih₂ w hw).1 (ih₂ w hw).2)
    have hv_pre : v ∈ aff02 ⁻¹' {(0, 1)} :=
      convexHull_min hsub ((convex_singleton (0, 1)).affine_preimage aff02) hv
    exact Prod.mk.inj (mem_singleton_iff.mp hv_pre)
  let joinF (P : chLattice A' × chLattice B') : chLattice (A' ∪ B') :=
    ⟨P.1.1 ⊔ P.2.1, sup_mem_chLattice
      (chLattice_mono subset_union_left P.1.2)
      (chLattice_mono subset_union_right P.2.2)⟩
  -- Recover `P.1` and `P.2` by intersecting with `{z = 0}` and `{z = 1}`
  have slice_z0 (P : chLattice A' × chLattice B') :
      {q ∈ ((joinF P).1 : Set (EuclideanSpaceDim 3)) | q 2 = 0} =
        (P.1.1 : Set (EuclideanSpaceDim 3)) := by
    ext q; simp only [joinF, coe_sup_convex, Set.mem_ofPred_eq]
    rw [mem_convexHull_union_of_convex (convex_coe P.1.1) (convex_coe P.2.1)]
    constructor
    · rintro ⟨hqU | hqV | ⟨u, hu, v, hv, s, hs0, _, hq_eq⟩, hq2⟩
      · exact hqU
      · linarith [(hZB_c P.2.2 q hqV).2]
      · have hz : q 2 = s := by
          rw [hq_eq]; simp [(hZA_c P.1.2 u hu).2, (hZB_c P.2.2 v hv).2]
        linarith
    · intro hqU; exact ⟨Or.inl hqU, (hZA_c P.1.2 q hqU).2⟩
  have slice_z1 (P : chLattice A' × chLattice B') :
      {q ∈ ((joinF P).1 : Set (EuclideanSpaceDim 3)) | q 2 = 1} =
        (P.2.1 : Set (EuclideanSpaceDim 3)) := by
    ext q; simp only [joinF, coe_sup_convex, Set.mem_ofPred_eq]
    rw [mem_convexHull_union_of_convex (convex_coe P.1.1) (convex_coe P.2.1)]
    constructor
    · rintro ⟨hqU | hqV | ⟨u, hu, v, hv, s, _, hs1, hq_eq⟩, hq2⟩
      · linarith [(hZA_c P.1.2 q hqU).2]
      · exact hqV
      · have hz : q 2 = s := by
          rw [hq_eq]; simp [(hZA_c P.1.2 u hu).2, (hZB_c P.2.2 v hv).2]
        linarith
    · intro hqV; exact ⟨Or.inr (Or.inl hqV), (hZB_c P.2.2 q hqV).2⟩
  have hle_iff {P₁ P₂ : chLattice A' × chLattice B'} :
      joinF P₁ ≤ joinF P₂ ↔ P₁ ≤ P₂ := by
    refine ⟨fun hle ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ Subtype.mk_le_mk.mpr (sup_le_sup h1 h2)⟩
    · change P₁.1.1 ≤ P₂.1.1
      rw [← coe_le_coe, ← slice_z0 P₁, ← slice_z0 P₂]
      exact fun q ⟨hq, hq2⟩ ↦ ⟨hle hq, hq2⟩
    · change P₁.2.1 ≤ P₂.2.1
      rw [← coe_le_coe, ← slice_z1 P₁, ← slice_z1 P₂]
      exact fun q ⟨hq, hq2⟩ ↦ ⟨hle hq, hq2⟩
  have hsurj : Function.Surjective joinF := by
    rintro ⟨W, hW⟩
    suffices hex : ∃ P : chLattice A' × chLattice B', W = (joinF P).1 by
      obtain ⟨P, rfl⟩ := hex; exact ⟨P, rfl⟩
    refine chLattice_induction
      (P := fun D ↦ ∃ P : chLattice A' × chLattice B', D = (joinF P).1) ?_ ?_ ?_ ?_ hW
    · exact ⟨(⊥, ⊥), by simp [joinF]⟩
    · rintro x (hxA | hxB)
      · exact ⟨(⟨singletonConvex x, singleton_mem_chLattice hxA⟩, ⊥), by simp [joinF]⟩
      · exact ⟨(⊥, ⟨singletonConvex x, singleton_mem_chLattice hxB⟩), by simp [joinF]⟩
    · rintro D₁ D₂ _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩
      refine ⟨P₁ ⊔ P₂, ?_⟩
      change (P₁.1.1 ⊔ P₁.2.1) ⊔ (P₂.1.1 ⊔ P₂.2.1) = (P₁.1.1 ⊔ P₂.1.1) ⊔ (P₁.2.1 ⊔ P₂.2.1)
      exact sup_sup_sup_comm _ _ _ _
    · rintro D₁ D₂ _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩
      refine ⟨P₁ ⊓ P₂, ?_⟩
      apply SetLike.coe_injective
      simp only [joinF, coe_inf_convex, coe_sup_convex]
      exact skew_canonical_inter_eq
        (convex_coe P₁.1.1) (convex_coe P₂.1.1) (convex_coe P₁.2.1) (convex_coe P₂.2.1)
        (hZA_c P₁.1.2) (hZA_c P₂.1.2) (hZB_c P₁.2.2) (hZB_c P₂.2.2)
  have hinj : Function.Injective joinF := fun P₁ P₂ h ↦
    le_antisymm (hle_iff.mp (le_of_eq h)) (hle_iff.mp (le_of_eq h.symm))
  classical
  exact
    { toFun := joinF
      invFun := fun w ↦ (hsurj w).choose
      left_inv := fun P ↦ hinj (hsurj (joinF P)).choose_spec
      right_inv := fun w ↦ (hsurj w).choose_spec
      map_rel_iff' := hle_iff }

private lemma skewCanonicalProductOrderIso_apply_val
    {A' B' : Set (EuclideanSpaceDim 3)}
    (hA' : ∀ u ∈ A', u 1 = 0 ∧ u 2 = 0) (hB' : ∀ v ∈ B', v 0 = 0 ∧ v 2 = 1)
    (P : chLattice A' × chLattice B') :
    (skewCanonicalProductOrderIso hA' hB' P).1 = P.1.1 ⊔ P.2.1 :=
  rfl

private lemma line3D_complete_and_factorWord {k : ℕ} (hk : 0 < k)
    {S : Set (EuclideanSpaceDim 3)} {ℓ : AffineSubspace ℝ (EuclideanSpaceDim 3)}
    (hr : Module.finrank ℝ ℓ.direction = 1) (hS_ℓ : S ⊆ (ℓ : Set (EuclideanSpaceDim 3)))
    (hfin : S.Finite) (hcard : S.ncard = k) :
    IsCompleteConfig S ∧ Nonempty (chLattice S ≃o FactorWord k) := by
  have hcol : Collinear ℝ S := by
    have hle : vectorSpan ℝ S ≤ ℓ.direction := by
      rw [vectorSpan_def]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      exact AffineSubspace.vsub_mem_direction (hS_ℓ hp₁) (hS_ℓ hp₂)
    exact collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hle).trans hr.le)
  have hne : S.Nonempty := (Set.ncard_pos hfin).mp (hcard ▸ hk)
  obtain ⟨p₀, hp₀⟩ := hne
  have hnt : Nontrivial ℓ.direction :=
    Module.finrank_pos_iff (R := ℝ) |>.mp (by rw [hr]; exact zero_lt_one)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : ℓ.direction)
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hsp : Submodule.span ℝ ({v} : Set (EuclideanSpaceDim 3)) = ℓ.direction :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hv))
      ((finrank_span_singleton hv_ne).trans hr.symm)
  -- Embed `ℝ²` into `ℝ³` via `(x, y) ↦ p₀ + x • v + y • w` for a vector `w` independent of `v`
  have hex_w : ∃ w : EuclideanSpaceDim 3, LinearIndependent ℝ ![v, w] := by
    have hdim_orth :
        Module.finrank ℝ (Submodule.span ℝ ({v} : Set (EuclideanSpaceDim 3)))ᗮ = 2 := by
      have h := (Submodule.span ℝ ({v} : Set (EuclideanSpaceDim 3))).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at h
      omega
    have hnt_w : Nontrivial (Submodule.span ℝ ({v} : Set (EuclideanSpaceDim 3)))ᗮ :=
      Module.finrank_pos_iff (R := ℝ) |>.mp (by rw [hdim_orth]; exact zero_lt_two)
    obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : (Submodule.span ℝ ({v} : Set (EuclideanSpaceDim 3)))ᗮ)
    have hw_ne : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    have hvw0 : inner ℝ v w = 0 :=
      (Submodule.mem_orthogonal _ w).mp hw v (Submodule.mem_span_singleton_self v)
    refine ⟨w, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
    rw [Fin.sum_univ_two] at hc
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have h0 : c 0 = 0 := by
      have hi := congrArg (inner ℝ v) hc
      simp only [inner_add_right, inner_smul_right, inner_zero_right, hvw0, mul_zero, add_zero,
        real_inner_self_eq_norm_sq] at hi
      exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne))
    rw [h0, zero_smul, zero_add] at hc
    have h1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hw_ne
    intro i; fin_cases i <;> assumption
  obtain ⟨w, hli_vw⟩ := hex_w
  let emb : EuclideanPlane →ᵃ[ℝ] EuclideanSpaceDim 3 :=
    { toFun := fun u ↦ p₀ + u 0 • v + u 1 • w
      linear :=
        { toFun := fun u ↦ u 0 • v + u 1 • w
          map_add' := fun u₁ u₂ ↦ by simp [add_smul]; abel
          map_smul' := fun r u ↦ by simp [smul_add, mul_smul] }
      map_vadd' := fun u₁ u₂ ↦ by simp [vadd_eq_add, add_smul]; abel }
  have hemb_inj : Function.Injective emb := fun u₁ u₂ h ↦ by
    have hsub : (u₁ 0 - u₂ 0) • v + (u₁ 1 - u₂ 1) • w = 0 := by
      dsimp [emb] at h
      calc (u₁ 0 - u₂ 0) • v + (u₁ 1 - u₂ 1) • w
          = (p₀ + u₁ 0 • v + u₁ 1 • w) - (p₀ + u₂ 0 • v + u₂ 1 • w) := by module
        _ = 0 := sub_eq_zero.mpr h
    have hc := Fintype.linearIndependent_iff.mp hli_vw ![u₁ 0 - u₂ 0, u₁ 1 - u₂ 1]
      (by simpa [Fin.sum_univ_two] using hsub)
    exact PiLp.ext fun i ↦ by
      fin_cases i
      · exact sub_eq_zero.mp (hc 0)
      · exact sub_eq_zero.mp (hc 1)
  let S₂ : Set EuclideanPlane := emb ⁻¹' S
  have himg_S₂ : emb '' S₂ = S := Subset.antisymm (image_preimage_subset emb S) fun z hz ↦ by
    have hdir : z - p₀ ∈ ℓ.direction := by
      rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction (hS_ℓ hz) (hS_ℓ hp₀)
    rw [← hsp, Submodule.mem_span_singleton] at hdir
    obtain ⟨r, hr⟩ := hdir
    have hemb_r : emb (planePt r 0) = z := by
      dsimp [emb]; simp [hr]
    exact ⟨planePt r 0, by change emb (planePt r 0) ∈ S; rw [hemb_r]; exact hz, hemb_r⟩
  have hS₂_fin : S₂.Finite := hfin.preimage hemb_inj.injOn
  have hS₂_card : S₂.ncard = k := by
    rw [← Set.ncard_image_of_injective S₂ hemb_inj, himg_S₂, hcard]
  have hS₂_col : Collinear ℝ S₂ := by
    refine (collinear_affineSpan_pair (planePt 0 0) (planePt 1 0)).subset fun u hu ↦ ?_
    have hz : emb u ∈ S := hu
    have hdir : emb u - p₀ ∈ ℓ.direction := by
      rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction (hS_ℓ hz) (hS_ℓ hp₀)
    rw [← hsp, Submodule.mem_span_singleton] at hdir
    obtain ⟨r, hr⟩ := hdir
    have hemb_r : emb (planePt r 0) = emb u := by
      change p₀ + (planePt r 0) 0 • v + (planePt r 0) 1 • w = emb u
      simp [hr]
    have hu_eq : u = planePt r 0 := hemb_inj hemb_r.symm
    rw [hu_eq]
    have hline : planePt r 0 = r • (planePt 1 0 -ᵥ planePt 0 0) +ᵥ planePt 0 0 :=
      PiLp.ext fun i ↦ by fin_cases i <;> simp
    rw [hline]
    exact (affineSpan ℝ _).vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))))
      (subset_affineSpan ℝ _ (by simp))
  have hlin₂ : IsLinearConfig k S₂ := isLinearConfig_iff.mpr ⟨hk, hS₂_fin, hS₂_card, hS₂_col⟩
  rw [← himg_S₂]
  refine ⟨?_, ?_⟩
  · rw [isCompleteConfig_iff, ← image_configCompletion_of_affine_injective emb hemb_inj S₂,
      isCompleteConfig_iff.mp hlin₂.isCompleteConfig]
  · obtain ⟨e⟩ := linearConfig_chLattice_orderIso hlin₂
    exact ⟨(chLatticeOrderIsoOfAffineInjective emb hemb_inj S₂).symm.trans e⟩

/-- Every spatial skew-line sum $L_p + L_q$ is a complete point configuration. -/
theorem skewLinesSum_isCompleteConfig {p q : ℕ} {X : Set (EuclideanSpaceDim 3)}
    (hX : IsSkewLinesSum p q X) : IsCompleteConfig X := by
  rw [isSkewLinesSum_iff] at hX
  rcases hX with ⟨hp, hq, ℓ₁, ℓ₂, A, B, hr₁, hr₂, hdisj, hne_dir, hA_ℓ, hA_fin, hA_card,
    hB_ℓ, hB_fin, hB_card, rfl⟩
  obtain ⟨p₁, hp₁A⟩ := (Set.ncard_pos hA_fin).mp (hA_card ▸ hp)
  obtain ⟨p₂, hp₂B⟩ := (Set.ncard_pos hB_fin).mp (hB_card ▸ hq)
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ :=
    skew_canonical_basis_equiv hr₁ hr₂ hdisj hne_dir (hA_ℓ hp₁A) (hB_ℓ hp₂B)
  let A' := Φ.toAffineMap '' A
  let B' := Φ.toAffineMap '' B
  have hA'_c : ∀ u ∈ A', u 1 = 0 ∧ u 2 = 0 := by
    rintro _ ⟨a, ha, rfl⟩; exact hΦ₁ a (hA_ℓ ha)
  have hB'_c : ∀ v ∈ B', v 0 = 0 ∧ v 2 = 1 := by
    rintro _ ⟨b, hb, rfl⟩; exact hΦ₂ b (hB_ℓ hb)
  have hA_comp : IsCompleteConfig A :=
    (line3D_complete_and_factorWord hp hr₁ hA_ℓ hA_fin hA_card).1
  have hB_comp : IsCompleteConfig B :=
    (line3D_complete_and_factorWord hq hr₂ hB_ℓ hB_fin hB_card).1
  have hA'_comp : IsCompleteConfig A' := by
    rw [isCompleteConfig_iff,
      ← image_configCompletion_of_affine_injective Φ.toAffineMap Φ.injective,
      isCompleteConfig_iff.mp hA_comp]
  have hB'_comp : IsCompleteConfig B' := by
    rw [isCompleteConfig_iff,
      ← image_configCompletion_of_affine_injective Φ.toAffineMap Φ.injective,
      isCompleteConfig_iff.mp hB_comp]
  -- Show `A' ∪ B'` is complete via `skewCanonicalProductOrderIso`
  have hAB'_comp : IsCompleteConfig (A' ∪ B') := by
    rw [isCompleteConfig_iff]
    refine Subset.antisymm (fun x hx ↦ ?_) (subset_configCompletion _)
    rw [mem_configCompletion_iff] at hx
    let iso := skewCanonicalProductOrderIso hA'_c hB'_c
    obtain ⟨⟨ZA, ZB⟩, hpair⟩ := iso.surjective ⟨singletonConvex x, hx⟩
    have hsup_eq :
        ((ZA.1 ⊔ ZB.1 : ConvexLattice (EuclideanSpaceDim 3)) :
          Set (EuclideanSpaceDim 3)) = {x} := by
      have hval := congrArg (fun C : chLattice (A' ∪ B') ↦ (C.1 : Set (EuclideanSpaceDim 3))) hpair
      dsimp only [iso] at hval
      rw [skewCanonicalProductOrderIso_apply_val, coe_singletonConvex] at hval
      exact hval
    have hZA_sub : (ZA.1 : Set (EuclideanSpaceDim 3)) ⊆ {x} := by
      rw [← hsup_eq, coe_sup_convex]; exact subset_union_left.trans (subset_convexHull ℝ _)
    have hZB_sub : (ZB.1 : Set (EuclideanSpaceDim 3)) ⊆ {x} := by
      rw [← hsup_eq, coe_sup_convex]; exact subset_union_right.trans (subset_convexHull ℝ _)
    by_cases hZA_ne : (ZA.1 : Set (EuclideanSpaceDim 3)).Nonempty
    · obtain ⟨u, hu⟩ := hZA_ne
      have hux : u = x := mem_singleton_iff.mp (hZA_sub hu)
      subst hux
      have hZA_eq : ZA.1 = singletonConvex u :=
        SetLike.coe_injective (by
          rw [coe_singletonConvex]
          exact Subset.antisymm hZA_sub (singleton_subset_iff.mpr hu))
      have hu_comp : u ∈ configCompletion A' := mem_configCompletion_iff.mpr (hZA_eq ▸ ZA.2)
      rw [isCompleteConfig_iff.mp hA'_comp] at hu_comp
      exact Or.inl hu_comp
    · rw [Set.not_nonempty_iff_eq_empty] at hZA_ne
      have hZB_eq_x : (ZB.1 : Set (EuclideanSpaceDim 3)) = {x} := by
        rw [← hsup_eq, coe_sup_convex, hZA_ne, empty_union, (convex_coe ZB.1).convexHull_eq]
      have hZB_eq : ZB.1 = singletonConvex x :=
        SetLike.coe_injective (by rw [coe_singletonConvex]; exact hZB_eq_x)
      have hx_comp : x ∈ configCompletion B' := mem_configCompletion_iff.mpr (hZB_eq ▸ ZB.2)
      rw [isCompleteConfig_iff.mp hB'_comp] at hx_comp
      exact Or.inr hx_comp
  have himg_union : Φ.toAffineMap '' (A ∪ B) = A' ∪ B' := image_union _ A B
  rw [isCompleteConfig_iff]
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_configCompletion _)
  have hfx : Φ.toAffineMap x ∈ configCompletion (A' ∪ B') := by
    rw [← himg_union, ← image_configCompletion_of_affine_injective Φ.toAffineMap Φ.injective]
    exact ⟨x, hx, rfl⟩
  rw [isCompleteConfig_iff.mp hAB'_comp, ← himg_union] at hfx
  obtain ⟨y, hy, hyx⟩ := hfx
  exact Φ.injective hyx ▸ hy

/-- For every spatial skew-line sum $L_p + L_q$, its convex hull lattice $\mathscr{K}^3(X)$ is
isomorphic to the product $\mathcal{W}_p \times \mathcal{W}_q$ (`FactorWord p × FactorWord q`). -/
theorem skewLinesSum_chLattice_orderIso {p q : ℕ} {X : Set (EuclideanSpaceDim 3)}
    (hX : IsSkewLinesSum p q X) :
    Nonempty (chLattice X ≃o FactorWord p × FactorWord q) := by
  rw [isSkewLinesSum_iff] at hX
  rcases hX with ⟨hp, hq, ℓ₁, ℓ₂, A, B, hr₁, hr₂, hdisj, hne_dir, hA_ℓ, hA_fin, hA_card,
    hB_ℓ, hB_fin, hB_card, rfl⟩
  obtain ⟨p₁, hp₁A⟩ := (Set.ncard_pos hA_fin).mp (hA_card ▸ hp)
  obtain ⟨p₂, hp₂B⟩ := (Set.ncard_pos hB_fin).mp (hB_card ▸ hq)
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ :=
    skew_canonical_basis_equiv hr₁ hr₂ hdisj hne_dir (hA_ℓ hp₁A) (hB_ℓ hp₂B)
  let A' := Φ.toAffineMap '' A
  let B' := Φ.toAffineMap '' B
  have hA'_c : ∀ u ∈ A', u 1 = 0 ∧ u 2 = 0 := by
    rintro _ ⟨a, ha, rfl⟩; exact hΦ₁ a (hA_ℓ ha)
  have hB'_c : ∀ v ∈ B', v 0 = 0 ∧ v 2 = 1 := by
    rintro _ ⟨b, hb, rfl⟩; exact hΦ₂ b (hB_ℓ hb)
  obtain ⟨eA⟩ := (line3D_complete_and_factorWord hp hr₁ hA_ℓ hA_fin hA_card).2
  obtain ⟨eB⟩ := (line3D_complete_and_factorWord hq hr₂ hB_ℓ hB_fin hB_card).2
  let isoA' : chLattice A' ≃o FactorWord p :=
    (chLatticeOrderIsoOfAffineInjective Φ.toAffineMap Φ.injective A).symm.trans eA
  let isoB' : chLattice B' ≃o FactorWord q :=
    (chLatticeOrderIsoOfAffineInjective Φ.toAffineMap Φ.injective B).symm.trans eB
  let prodWords : chLattice A' × chLattice B' ≃o FactorWord p × FactorWord q :=
    { toEquiv := Equiv.prodCongr isoA'.toEquiv isoB'.toEquiv
      map_rel_iff' := by simp [Prod.le_def] }
  let isoUnion : chLattice (A ∪ B) ≃o chLattice (A' ∪ B') := by
    have heq : Φ.toAffineMap '' (A ∪ B) = A' ∪ B' := image_union _ A B
    exact heq ▸ chLatticeOrderIsoOfAffineInjective Φ.toAffineMap Φ.injective (A ∪ B)
  exact ⟨isoUnion.trans ((skewCanonicalProductOrderIso hA'_c hB'_c).symm.trans prodWords)⟩

/-- Every spatial skew-line sum $L_p + L_q$ generates a finite convex hull lattice. -/
theorem skewLinesSum_chLattice_finite {p q : ℕ} {X : Set (EuclideanSpaceDim 3)}
    (hX : IsSkewLinesSum p q X) : Finite (chLattice X) := by
  obtain ⟨hp, hq, _⟩ := isSkewLinesSum_iff.mp hX
  obtain ⟨iso⟩ := skewLinesSum_chLattice_orderIso hX
  have : Finite (chLattice (stdLinear p)) :=
    (isLinearConfig_stdLinear hp).finite_chLattice.to_subtype
  have : Finite (chLattice (stdLinear q)) :=
    (isLinearConfig_stdLinear hq).finite_chLattice.to_subtype
  have : Finite (FactorWord p) :=
    Finite.of_equiv _ (stdLinear_chLattice_orderIso p).toEquiv
  have : Finite (FactorWord q) :=
    Finite.of_equiv _ (stdLinear_chLattice_orderIso q).toEquiv
  exact Finite.of_equiv _ iso.symm.toEquiv

/-- Removing the star point of the triangular component of $T_p + L_q$ yields a subconfiguration
belonging to $L_p + L_q$. -/
theorem triangularLineSum_contains_skewLinesSum {p q : ℕ} {X : Set (EuclideanSpaceDim 3)}
    (hX : IsTriangularLineSum p q X) :
    ∃ Y ⊆ X, IsSkewLinesSum p q Y ∧ IsSubconfig Y X := by
  rw [isTriangularLineSum_iff] at hX
  rcases hX with ⟨hp, hq, π, ℓ, a, s, r₀, B, _, hr_ℓ, ha, hnc, hsub_π, hside, hne_dir,
    hB_ℓ, hB_fin, hB_card, rfl⟩
  let A := range a
  let ℓ₁ := affineSpan ℝ A
  have ha01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have hne01 : a ⟨0, by omega⟩ ≠ a ⟨1, by omega⟩ := fun h ↦ ha01 (ha.injective h)
  have hr_ℓ₁ : Module.finrank ℝ ℓ₁.direction = 1 := by
    rw [direction_affineSpan]
    have hle : Module.finrank ℝ (vectorSpan ℝ A) ≤ 1 :=
      collinear_iff_finrank_le_one.mp ha.collinear_range
    have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ A) := by
      rw [Module.finrank_pos_iff, nontrivial_iff]
      refine ⟨0, ⟨a ⟨1, by omega⟩ -ᵥ a ⟨0, by omega⟩,
        vsub_mem_vectorSpan ℝ (mem_range_self _) (mem_range_self _)⟩, fun h ↦ ?_⟩
      exact hne01 (eq_of_vsub_eq_zero (Subtype.ext_iff.mp h.symm)).symm
    omega
  have hℓ₁_le_π : ℓ₁ ≤ π :=
    affineSpan_le.mpr ((subset_insert s A).trans hsub_π)
  have hdisj :
      ((ℓ₁ : Set (EuclideanSpaceDim 3)) ∩ (ℓ : Set (EuclideanSpaceDim 3))) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun z ⟨hz₁, hz₂⟩ ↦
      (hside z hz₂).2.2 (hℓ₁_le_π hz₁)
  have hdir_ne : ℓ₁.direction ≠ ℓ.direction := by
    rw [direction_affineSpan]; exact hne_dir.symm
  have hA_card : A.ncard = p := by
    rw [Set.ncard_range_of_injective ha.injective, Nat.card_fin]
  refine ⟨A ∪ B, union_subset_union_left B (subset_insert s A),
    isSkewLinesSum_iff.mpr ⟨by omega, hq, ℓ₁, ℓ, A, B, hr_ℓ₁, hr_ℓ, hdisj, hdir_ne,
      subset_affineSpan ℝ A, Set.finite_range a, hA_card, hB_ℓ, hB_fin, hB_card, rfl⟩,
    isSubconfig_iff.mpr ⟨A ∪ B, union_subset_union_left B (subset_insert s A),
      ConfigEquiv.refl _⟩⟩

/-- Coplanar degeneracies of $T_5 + L_3$ fail finiteness: if $T_5$ and $L_3$ lie in the same plane
in $\mathbb{R}^3$ (even on disjoint non-parallel lines), their union can generate an infinite
convex hull lattice. -/
theorem coplanar_triangular_linear_infinite_example :
    ∃ (T L : Set (EuclideanSpaceDim 3)),
      ConfigEquiv T (stdTriangular 5) ∧
      ConfigEquiv L (stdLinear 3) ∧
      ¬ Disjoint (affineSpan ℝ T : Set (EuclideanSpaceDim 3))
        (affineSpan ℝ L : Set (EuclideanSpaceDim 3)) ∧
      Disjoint T L ∧
      Infinite (chLattice (T ∪ L)) := by
  let T₂ : Set EuclideanPlane := stdTriangular 5
  let L₂ : Set EuclideanPlane := {planePt 0 2, planePt 1 3, planePt 2 4}
  let T : Set (EuclideanSpaceDim 3) := embedXY '' T₂
  let L : Set (EuclideanSpaceDim 3) := embedXY '' L₂
  have hT_eqv : ConfigEquiv T (stdTriangular 5) :=
    (configEquiv_image_of_affine_injective embedXY embedXY_injective T₂).symm
  have hL₂_chain : IsStrictCollinearChain ![planePt 0 2, planePt 1 3, planePt 2 4] :=
    (isStrictCollinearChain_iff _).mpr ⟨planePt 0 2, planePt 1 1, fun i : Fin 3 ↦ (i : ℝ),
      fun h ↦ by have := congrArg (· 0) h; simp at this,
      fun i j hij ↦ Nat.cast_lt.mpr hij,
      fun i ↦ PiLp.ext fun k ↦ by fin_cases i <;> fin_cases k <;> simp <;> norm_num⟩
  have hL₂_rg : range ![planePt 0 2, planePt 1 3, planePt 2 4] = L₂ := by
    ext z; simp only [L₂, mem_range, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp at hi <;> simp [hi],
      by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  have hstd3_rg : range (fun i : Fin 3 ↦ planePt (i : ℝ) 0) = stdLinear 3 := by
    ext z; rw [mem_stdLinear_iff]; simp [eq_comm]
  have hL_eqv : ConfigEquiv L (stdLinear 3) :=
    (configEquiv_image_of_affine_injective embedXY embedXY_injective L₂).symm.trans
      (hL₂_rg ▸ hstd3_rg ▸ configEquiv_of_strictCollinearChain hL₂_chain
        (by simpa using isStrictCollinearChain_stdAxis 3 0))
  have hnot_disj_span :
      ¬ Disjoint (affineSpan ℝ T : Set (EuclideanSpaceDim 3))
        (affineSpan ℝ L : Set (EuclideanSpaceDim 3)) := by
    rw [not_disjoint_iff]
    -- The plane `affineSpan ℝ T` is all of `{z = 0}`, which contains `L`
    have h020_T : embedXY (planePt 0 2) ∈ affineSpan ℝ T := by
      have hp00 : embedXY (planePt 0 0) ∈ affineSpan ℝ T :=
        subset_affineSpan ℝ _ ⟨planePt 0 0,
          mem_stdTriangular_iff.mpr (Or.inr ⟨0, by simp⟩), rfl⟩
      have hp01 : embedXY (planePt 0 1) ∈ affineSpan ℝ T :=
        subset_affineSpan ℝ _ ⟨planePt 0 1, mem_stdTriangular_iff.mpr (Or.inl rfl), rfl⟩
      have heq :
          embedXY (planePt 0 2) =
            (2 : ℝ) • (embedXY (planePt 0 1) -ᵥ embedXY (planePt 0 0)) +ᵥ
              embedXY (planePt 0 0) :=
        PiLp.ext fun k ↦ by fin_cases k <;> simp
      rw [heq]
      exact (affineSpan ℝ T).vadd_mem_of_mem_direction
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hp01 hp00)) hp00
    exact ⟨embedXY (planePt 0 2), h020_T,
      subset_affineSpan ℝ _ ⟨planePt 0 2, by simp [L₂], rfl⟩⟩
  have hdisj_TL : Disjoint T L := by
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨p, hpT, rfl⟩, ⟨q, hqL, hqp⟩⟩
    have hpq : p = q := embedXY_injective hqp.symm
    subst hpq
    have hy_ge2 : 2 ≤ p 1 := by
      rcases hqL with rfl | rfl | rfl
      · simp
      · simp; norm_num
      · simp; norm_num
    rcases mem_stdTriangular_iff.mp hpT with rfl | ⟨i, rfl⟩ <;>
      (simp only [planePt_apply_one] at hy_ge2; linarith)
  -- `{planePt 0 0, planePt 1 0, planePt 2 0, planePt 0 1, planePt 1 3} ⊆ T₂ ∪ L₂` is in B position
  let P₅ : Set EuclideanPlane :=
    {planePt 0 0, planePt 1 0, planePt 2 0, planePt 0 1, planePt 1 3}
  have hP₅_B : IsBPosition P₅ := by
    rw [isBPosition_iff_verbatim]
    refine ⟨planePt 0 0, by simp [P₅], planePt 1 0, by simp [P₅],
      planePt 2 0, by simp [P₅], planePt 0 1, by simp [P₅], planePt 1 3, by simp [P₅],
      ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
        PiLp.ext fun k ↦ by fin_cases k <;> simp [AffineMap.lineMap_apply_module]⟩,
        by simp [planePt_ext_iff], by simp [planePt_ext_iff]⟩,
      (mem_openHalfPlane_iff_perpLin (by simp [planePt_ext_iff])).mpr
        (by simp [perpLin_apply]),
      not_collinear_of_det_ne_zero (by simp; norm_num)⟩
  have hP₅_sub : embedXY '' P₅ ⊆ T ∪ L := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [P₅, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨planePt 0 0, mem_stdTriangular_iff.mpr (Or.inr ⟨0, by simp⟩), rfl⟩
    · exact Or.inl ⟨planePt 1 0, mem_stdTriangular_iff.mpr (Or.inr ⟨1, by simp⟩), rfl⟩
    · exact Or.inl ⟨planePt 2 0, mem_stdTriangular_iff.mpr (Or.inr ⟨2, by simp⟩), rfl⟩
    · exact Or.inl ⟨planePt 0 1, mem_stdTriangular_iff.mpr (Or.inl rfl), rfl⟩
    · exact Or.inr ⟨planePt 1 3, by simp [L₂], rfl⟩
  have hinf : Infinite (chLattice (T ∪ L)) :=
    infinite_of_chLattice_subset hP₅_sub
      (@Infinite.of_injective _ _ (infinite_chLattice_of_isBPosition hP₅_B)
        (chLatticeOrderIsoOfAffineInjective embedXY embedXY_injective P₅)
        (chLatticeOrderIsoOfAffineInjective embedXY embedXY_injective P₅).injective)
  exact ⟨T, L, hT_eqv, hL_eqv, hnot_disj_span, hdisj_TL, hinf⟩

end SkewLinesAndTriangularLineSums

end Papers.arxiv_2407_17210
