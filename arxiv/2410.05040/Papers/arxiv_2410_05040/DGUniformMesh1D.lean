module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05040.DGMesh

/-!
# Concrete 1D Uniform Polyhedral Mesh on `(0, 1)`

Realizes `HybridHighOrder.uniformIntervalMesh` as a full `PolyhedralMesh` instance on
`Ω = (0, 1) ⊂ ℝ¹`, providing explicit cell domains, facet sets, normal orientations, and
domain-coverage proofs used for witness instantiations and source-clarification counterexamples.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

section Uniform1DMesh

private noncomputable def uniformCellNormal (N : ℕ) (hN : 0 < N) (i : Fin N)
    (f : ↥((HybridHighOrder.uniformIntervalMesh N hN).cellFaces i)) :
    EuclideanSpace ℝ (Fin 1) :=
  if f.1 = i.castSucc then -EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 0 (1 : ℝ)

private def uniformCellThreshold (N : ℕ) (hN : 0 < N) (i : Fin N)
    (f : ↥((HybridHighOrder.uniformIntervalMesh N hN).cellFaces i)) : ℝ :=
  if f.1 = i.castSucc then -((i : ℝ) / N) else ((i : ℝ) + 1) / N

private lemma uniformIntervalCellDomain_eq_intervalDomain (N : ℕ) (i : Fin N) :
    HybridHighOrder.uniformIntervalCellDomain N i =
      TauCeti.PDE.intervalDomain ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
  (HybridHighOrder.uniformIntervalCellDomain_eq_openPolyhedronOpens N i).trans
    (HybridHighOrder.intervalDomain_eq_openPolyhedronOpens ((i : ℝ) / N) (((i : ℝ) + 1) / N)).symm

private lemma openPolyhedron_uniformCell_eq (N : ℕ) (hN : 0 < N) (i : Fin N) :
    TauCeti.openPolyhedronOpens (uniformCellNormal N hN i) (uniformCellThreshold N hN i) =
      HybridHighOrder.uniformIntervalCellDomain N i := by
  ext x
  rw [SetLike.mem_coe, TauCeti.mem_openPolyhedronOpens_iff,
    uniformIntervalCellDomain_eq_intervalDomain, SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain,
    Set.mem_Ioo]
  refine ⟨fun h ↦ ?_, fun hx f ↦ ?_⟩
  · have hL := h ⟨i.castSucc, by simp⟩
    have hR := h ⟨i.succ, by simp⟩
    simp only [uniformCellNormal, uniformCellThreshold, ↓reduceIte, inner_neg_right,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at hL
    have hne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
    simp only [uniformCellNormal, uniformCellThreshold, hne, ↓reduceIte,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at hR
    exact ⟨by linarith, hR⟩
  · have hf : f.1 = i.castSucc ∨ f.1 = i.succ := by
      simpa [HybridHighOrder.cellFaces_uniformIntervalMesh] using f.2
    rcases hf with h1 | h2
    · simp only [uniformCellNormal, uniformCellThreshold, h1, ↓reduceIte, inner_neg_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      linarith [hx.1]
    · have hne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
      simp only [uniformCellNormal, uniformCellThreshold, h2, hne, ↓reduceIte,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      exact hx.2

private lemma polyhedronFacet_uniformCell_eq (N : ℕ) (hN : 0 < N) (i : Fin N)
    (f : ↥((HybridHighOrder.uniformIntervalMesh N hN).cellFaces i)) :
    TauCeti.polyhedronFacet (uniformCellNormal N hN i) (uniformCellThreshold N hN i) f =
      if f.1 = i.castSucc then {EuclideanSpace.single 0 ((i : ℝ) / N)}
      else {EuclideanSpace.single 0 (((i : ℝ) + 1) / N)} := by
  have heq_set : TauCeti.openPolyhedron (uniformCellNormal N hN i) (uniformCellThreshold N hN i) =
      (HybridHighOrder.uniformIntervalCellDomain N i : Set (EuclideanSpace ℝ (Fin 1))) :=
    congrArg SetLike.coe (openPolyhedron_uniformCell_eq N hN i)
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
  have hpre : (HybridHighOrder.uniformIntervalCellDomain N i : Set (EuclideanSpace ℝ (Fin 1))) =
      e1 ⁻¹' Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N) := by
    ext x
    simp [uniformIntervalCellDomain_eq_intervalDomain, TauCeti.PDE.mem_intervalDomain, e1]
  have hlt : ((i : ℝ) / N) < ((i : ℝ) + 1) / N := by
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact div_lt_div_of_pos_right (by linarith) hNp
  have hfront : frontier (TauCeti.openPolyhedron (uniformCellNormal N hN i)
      (uniformCellThreshold N hN i)) =
      {EuclideanSpace.single 0 ((i : ℝ) / N), EuclideanSpace.single 0 (((i : ℝ) + 1) / N)} := by
    rw [heq_set, hpre, ← e1.preimage_frontier, frontier_Ioo hlt]
    ext x
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, e1]
    constructor
    · rintro (hx | hx)
      · left; ext j; fin_cases j; exact hx
      · right; ext j; fin_cases j; exact hx
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
  ext x
  rw [TauCeti.mem_polyhedronFacet_iff, hfront]
  have hf : f.1 = i.castSucc ∨ f.1 = i.succ := by
    simpa [HybridHighOrder.cellFaces_uniformIntervalMesh] using f.2
  rcases hf with h1 | h2
  · simp only [uniformCellNormal, uniformCellThreshold, h1, ↓reduceIte, inner_neg_right,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, hxv⟩
      have hx0 : x 0 = (i : ℝ) / N := by linarith
      ext j; fin_cases j; exact hx0
    · rintro rfl
      exact ⟨Or.inl rfl, by simp⟩
  · have hne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
    simp only [uniformCellNormal, uniformCellThreshold, h2, hne, ↓reduceIte,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, hxv⟩
      ext j; fin_cases j; exact hxv
    · rintro rfl
      exact ⟨Or.inr rfl, by simp⟩

/-- Concrete `PolyhedralMesh` realization of `HybridHighOrder.uniformIntervalMesh N hN` on the
open unit interval `Ω = (0, 1) ⊂ ℝ¹`. -/
noncomputable def uniformIntervalPolyhedralMesh (N : ℕ) (hN : 0 < N) :
    PolyhedralMesh (TauCeti.PDE.intervalDomain (0 : ℝ) 1) (Fin N) (Fin (N + 1)) where
  mesh := HybridHighOrder.uniformIntervalMesh N hN
  hd := le_rfl
  conforming := HybridHighOrder.isConformingPartition_uniformIntervalMesh N hN
  cellNormal := uniformCellNormal N hN
  cellThreshold := uniformCellThreshold N hN
  cellNormal_norm := fun i f ↦ by
    dsimp only [uniformCellNormal]
    split_ifs <;> simp
  cellNormal_pairwise := fun i f g hfg ↦ by
    have hf : f.1 = i.castSucc ∨ f.1 = i.succ := by
      simpa [HybridHighOrder.cellFaces_uniformIntervalMesh] using f.2
    have hg : g.1 = i.castSucc ∨ g.1 = i.succ := by
      simpa [HybridHighOrder.cellFaces_uniformIntervalMesh] using g.2
    have hne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
    rcases hf with h1 | h1 <;> rcases hg with h2 | h2
    · exact absurd (Subtype.ext (h1.trans h2.symm)) hfg
    · simp only [uniformCellNormal, h1, h2, hne, ↓reduceIte]
      intro heq
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      norm_num at this
    · simp only [uniformCellNormal, h1, h2, hne, ↓reduceIte]
      intro heq
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      norm_num at this
    · exact absurd (Subtype.ext (h1.trans h2.symm)) hfg
  cellDomain_subset := fun i x hx ↦ by
    have hx' : x ∈ HybridHighOrder.uniformIntervalCellDomain N i := by
      rwa [← openPolyhedron_uniformCell_eq N hN i]
    simp only [uniformIntervalCellDomain_eq_intervalDomain, TauCeti.PDE.mem_intervalDomain,
      Set.mem_Ioo] at hx' ⊢
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h0i : (0 : ℝ) ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg i) hNp.le
    have hiN : ((i : ℝ) + 1) / N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast i.isLt)
    exact ⟨h0i.trans_lt hx'.1, hx'.2.trans_le hiN⟩
  cellDomain_bdd := fun i ↦ by
    have heq : TauCeti.openPolyhedron (uniformCellNormal N hN i) (uniformCellThreshold N hN i) =
        (HybridHighOrder.uniformIntervalCellDomain N i : Set (EuclideanSpace ℝ (Fin 1))) :=
      congrArg SetLike.coe (openPolyhedron_uniformCell_eq N hN i)
    rw [heq]
    let e1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    have himg : (HybridHighOrder.uniformIntervalCellDomain N i : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        e1.symm '' Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) := fun x hx ↦ by
      simp only [uniformIntervalCellDomain_eq_intervalDomain, SetLike.mem_coe,
        TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo] at hx
      refine ⟨x 0, ⟨hx.1.le, hx.2.le⟩, ?_⟩
      ext j; fin_cases j; simp [e1]
    exact ((isCompact_Icc.image e1.symm.continuous).isBounded).subset himg
  cellDomain_nonempty := fun i ↦ by
    refine ⟨EuclideanSpace.single 0 (((i : ℝ) + 1 / 2) / N), ?_⟩
    change EuclideanSpace.single 0 (((i : ℝ) + 1 / 2) / N) ∈
      (TauCeti.openPolyhedronOpens (uniformCellNormal N hN i) (uniformCellThreshold N hN i) :
        Set (EuclideanSpace ℝ (Fin 1)))
    rw [openPolyhedron_uniformCell_eq N hN i]
    rw [uniformIntervalCellDomain_eq_intervalDomain, SetLike.mem_coe,
      TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo]
    have h0 : (EuclideanSpace.single 0 (((i : ℝ) + 1 / 2) / N) : EuclideanSpace ℝ (Fin 1)) 0 =
        ((i : ℝ) + 1 / 2) / N := by simp
    rw [h0]
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    constructor <;> exact div_lt_div_of_pos_right (by linarith) hNp
  cellDomain_disjoint := fun i j hij ↦ by
    dsimp only
    rw [disjoint_left]
    intro x hxi hxj
    have hxi' : x ∈ HybridHighOrder.uniformIntervalCellDomain N i := by
      change x ∈ (TauCeti.openPolyhedronOpens (uniformCellNormal N hN i)
        (uniformCellThreshold N hN i) : Set (EuclideanSpace ℝ (Fin 1))) at hxi
      rwa [← openPolyhedron_uniformCell_eq N hN i]
    have hxj' : x ∈ HybridHighOrder.uniformIntervalCellDomain N j := by
      change x ∈ (TauCeti.openPolyhedronOpens (uniformCellNormal N hN j)
        (uniformCellThreshold N hN j) : Set (EuclideanSpace ℝ (Fin 1))) at hxj
      rwa [← openPolyhedron_uniformCell_eq N hN j]
    simp only [uniformIntervalCellDomain_eq_intervalDomain, TauCeti.PDE.mem_intervalDomain,
      Set.mem_Ioo] at hxi' hxj'
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : ((i : ℝ) + 1) / N ≤ (j : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hNp.le
      linarith [hxi'.2, hxj'.1]
    · have hle : ((j : ℝ) + 1) / N ≤ (i : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hNp.le
      linarith [hxj'.2, hxi'.1]
  volume_sdiff_cells_eq_zero := by
    let S : Set (EuclideanSpace ℝ (Fin 1)) :=
      ⋃ j : Fin (N + 1), {EuclideanSpace.single 0 ((j : ℝ) / N)}
    have hS_null : volume S = 0 := (Set.toFinite S).measure_zero volume
    refine measure_mono_null (fun x ⟨hxΩ, hxU⟩ ↦ ?_) hS_null
    simp only [SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo] at hxΩ
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let m : ℕ := Nat.floor (N * x 0)
    have hm_nn : 0 ≤ N * x 0 := mul_nonneg hNp.le hxΩ.1.le
    have hm_lt : m < N := by
      by_contra hge
      push Not at hge
      have h1 : (N : ℝ) ≤ N * x 0 :=
        (Nat.cast_le.mpr hge).trans (Nat.floor_le hm_nn)
      linarith [mul_lt_mul_of_pos_left hxΩ.2 hNp]
    let i : Fin N := ⟨m, hm_lt⟩
    have hi_le : (i : ℝ) / N ≤ x 0 := by
      exact (div_le_iff₀ hNp).mpr ((Nat.floor_le hm_nn).trans_eq (mul_comm _ _))
    have hlt_i : x 0 < ((i : ℝ) + 1) / N := by
      refine (lt_div_iff₀ hNp).mpr ?_
      rw [mul_comm]
      exact Nat.lt_floor_add_one (N * x 0)
    have hx_eq : x 0 = (i : ℝ) / N := by
      by_contra hne
      have hx_in : x ∈ TauCeti.openPolyhedron (uniformCellNormal N hN i)
          (uniformCellThreshold N hN i) := by
        change x ∈ (TauCeti.openPolyhedronOpens (uniformCellNormal N hN i)
          (uniformCellThreshold N hN i) : Set (EuclideanSpace ℝ (Fin 1)))
        rw [openPolyhedron_uniformCell_eq N hN i]
        change x ∈ (HybridHighOrder.uniformIntervalCellDomain N i : Set _)
        rw [uniformIntervalCellDomain_eq_intervalDomain, SetLike.mem_coe,
          TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo]
        exact ⟨lt_of_le_of_ne hi_le (Ne.symm hne), hlt_i⟩
      exact hxU (mem_iUnion.mpr ⟨i, hx_in⟩)
    refine mem_iUnion.mpr ⟨i.castSucc, mem_singleton_iff.mpr ?_⟩
    ext k; fin_cases k; simp [hx_eq]
  faceLeft := fun e ↦
    ⟨e.1.1 - 1, by
      have he := (HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff N hN e.1).mp e.2
      omega⟩
  faceRight := fun e ↦
    ⟨e.1.1, ((HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff N hN e.1).mp e.2).2⟩
  faceLeft_ne_faceRight := fun e heq ↦ by
    have he := (HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff N hN e.1).mp e.2
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  faceLeft_mem_cellFaces := fun e ↦ by
    have he := (HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff N hN e.1).mp e.2
    rw [HybridHighOrder.cellFaces_uniformIntervalMesh, Finset.mem_insert, Finset.mem_singleton]
    right; ext; dsimp only [Fin.val_succ]; omega
  faceRight_mem_cellFaces := fun e ↦ by
    have he := (HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff N hN e.1).mp e.2
    rw [HybridHighOrder.cellFaces_uniformIntervalMesh, Finset.mem_insert, Finset.mem_singleton]
    left; ext; rfl
  cellNormal_right_eq_neg_left := fun e ↦ by
    have he := (HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff N hN e.1).mp e.2
    have hR : e.1 = (⟨e.1.1, he.2⟩ : Fin N).castSucc := by ext; rfl
    have hL : e.1 ≠ (⟨e.1.1 - 1, by omega⟩ : Fin N).castSucc := by
      intro h; have := congrArg Fin.val h; dsimp only [Fin.val_castSucc] at this; omega
    dsimp only [uniformCellNormal]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hR), ite_eq_right_of_eq_false _ _ (eq_false hL)]
  polyhedronFacet_right_eq_left := fun e ↦ by
    have he := (HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff N hN e.1).mp e.2
    have hR : e.1 = (⟨e.1.1, he.2⟩ : Fin N).castSucc := by ext; rfl
    have hL : e.1 ≠ (⟨e.1.1 - 1, by omega⟩ : Fin N).castSucc := by
      intro h; have := congrArg Fin.val h; dsimp only [Fin.val_castSucc] at this; omega
    rw [polyhedronFacet_uniformCell_eq, polyhedronFacet_uniformCell_eq,
      ite_eq_left_of_eq_true _ _ (eq_true hR), ite_eq_right_of_eq_false _ _ (eq_false hL)]
    have hcast : (((⟨e.1.1 - 1, by omega⟩ : Fin N) : ℕ) : ℝ) + 1 = (e.1.1 : ℝ) := by
      have : (e.1.1 - 1 : ℕ) + 1 = e.1.1 := Nat.sub_add_cancel he.1
      exact_mod_cast this
    dsimp only
    rw [hcast]
  interiorFacet_sdiff_domain_null := fun e ↦ by
    have he := (HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff N hN e.1).mp e.2
    have hL : e.1 ≠ (⟨e.1.1 - 1, by omega⟩ : Fin N).castSucc := by
      intro h; have := congrArg Fin.val h; dsimp only [Fin.val_castSucc] at this; omega
    rw [polyhedronFacet_uniformCell_eq, ite_eq_right_of_eq_false _ _ (eq_false hL)]
    let x0 : ℝ := (((⟨e.1.1 - 1, by omega⟩ : Fin N) : ℕ) : ℝ) + 1
    let p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (x0 / N)
    have hsub : ({p} : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        (TauCeti.PDE.intervalDomain (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
      intro x hx
      rw [mem_singleton_iff.mp hx]
      rw [SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo]
      have h0 : p 0 = x0 / N := by simp [p]
      rw [h0]
      have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hnum : (0 : ℝ) < x0 := by positivity
      have hltN : x0 < N := by
        dsimp only [x0]
        have : (e.1.1 - 1 : ℕ) + 1 < N := by omega
        exact_mod_cast this
      exact ⟨div_pos hnum hNp, (div_lt_one hNp).mpr hltN⟩
    have hempty : ({p} \ (TauCeti.PDE.intervalDomain (0 : ℝ) 1 :
        Set (EuclideanSpace ℝ (Fin 1)))) = ∅ :=
      Set.sdiff_eq_empty.mpr hsub
    change (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1].restrict {p})
        (TauCeti.PDE.intervalDomain (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 1)))ᶜ = 0
    rw [Measure.restrict_apply' (MeasurableSet.singleton p), inter_comm, ← Set.sdiff_eq, hempty,
      measure_empty]
  boundaryFacet_disjoint_domain := fun i e he hbd ↦ by
    have hbd' : e.1 = 0 ∨ e.1 = N :=
      (HybridHighOrder.mem_boundaryFaces_uniformIntervalMesh_iff N hN e).mp hbd
    rw [polyhedronFacet_uniformCell_eq]
    rw [disjoint_left]
    intro x hxf hxΩ
    simp only [SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo] at hxΩ
    have hf : e = i.castSucc ∨ e = i.succ := by
      rwa [HybridHighOrder.cellFaces_uniformIntervalMesh, Finset.mem_insert,
        Finset.mem_singleton] at he
    split_ifs at hxf with hcast
    · rw [mem_singleton_iff] at hxf
      have he0 : e = i.castSucc := hcast
      rcases hbd' with hz | hN_eq
      · have hx0 : x 0 = 0 := by
          have : i.1 = 0 := by simpa [he0] using hz
          simp [hxf, this]
        linarith [hxΩ.1]
      · have hlt : e.1 < N := by rw [he0]; exact i.isLt
        omega
    · rw [mem_singleton_iff] at hxf
      have hsucc : e = i.succ := hf.resolve_left hcast
      rcases hbd' with hz | hN_eq
      · have hpos : 0 < e.1 := by rw [hsucc]; exact Nat.succ_pos i.1
        omega
      · have hNp : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
        have hiN : ((i : ℝ) + 1) / N = 1 := by
          have h1 : i.1 + 1 = N := by simpa [hsucc] using hN_eq
          have h2 : (i : ℝ) + 1 = N := by exact_mod_cast h1
          rw [h2, div_self hNp]
        have hx1 : x 0 = 1 := by simp [hxf, hiN]
        linarith [hxΩ.2]

theorem uniformIntervalPolyhedralMesh_mesh (N : ℕ) (hN : 0 < N) :
    (uniformIntervalPolyhedralMesh N hN).mesh = HybridHighOrder.uniformIntervalMesh N hN := by
  rfl

theorem uniformIntervalPolyhedralMesh_cellDomain (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (uniformIntervalPolyhedralMesh N hN).cellDomain i =
      HybridHighOrder.uniformIntervalCellDomain N i :=
  openPolyhedron_uniformCell_eq N hN i

theorem uniformIntervalPolyhedralMesh_cellDomain_eq_intervalDomain (N : ℕ) (hN : 0 < N)
    (i : Fin N) :
    (uniformIntervalPolyhedralMesh N hN).cellDomain i =
      TauCeti.PDE.intervalDomain ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
  (uniformIntervalPolyhedralMesh_cellDomain N hN i).trans
    (uniformIntervalCellDomain_eq_intervalDomain N i)

theorem uniformIntervalPolyhedralMesh_cellFacetSet (N : ℕ) (hN : 0 < N) (i : Fin N)
    (f : ↥((uniformIntervalPolyhedralMesh N hN).mesh.cellFaces i)) :
    (uniformIntervalPolyhedralMesh N hN).cellFacetSet i f =
      if f.1 = i.castSucc then {EuclideanSpace.single 0 ((i : ℝ) / N)}
      else {EuclideanSpace.single 0 (((i : ℝ) + 1) / N)} :=
  polyhedronFacet_uniformCell_eq N hN i f

theorem uniformIntervalPolyhedralMesh_faceLeft (N : ℕ) (hN : 0 < N)
    (e : ↥((uniformIntervalPolyhedralMesh N hN).mesh.interiorFaces)) :
    ((uniformIntervalPolyhedralMesh N hN).faceLeft e).1 = e.1.1 - 1 := by rfl

theorem uniformIntervalPolyhedralMesh_faceRight (N : ℕ) (hN : 0 < N)
    (e : ↥((uniformIntervalPolyhedralMesh N hN).mesh.interiorFaces)) :
    ((uniformIntervalPolyhedralMesh N hN).faceRight e).1 = e.1.1 := by rfl

theorem uniformIntervalPolyhedralMesh_interiorFacetSet (N : ℕ) (hN : 0 < N)
    (e : ↥((uniformIntervalPolyhedralMesh N hN).mesh.interiorFaces)) :
    (uniformIntervalPolyhedralMesh N hN).interiorFacetSet e =
      {EuclideanSpace.single 0 ((e.1.1 : ℝ) / N)} := by
  have he := (HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff N hN e.1).mp e.2
  change (uniformIntervalPolyhedralMesh N hN).cellFacetSet
      ((uniformIntervalPolyhedralMesh N hN).faceLeft e)
      ((uniformIntervalPolyhedralMesh N hN).leftIdx e) =
    {EuclideanSpace.single 0 ((e.1.1 : ℝ) / N)}
  rw [uniformIntervalPolyhedralMesh_cellFacetSet]
  have hne : ((uniformIntervalPolyhedralMesh N hN).leftIdx e).1 ≠
      ((uniformIntervalPolyhedralMesh N hN).faceLeft e).castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [uniformIntervalPolyhedralMesh_faceLeft, Fin.val_castSucc] at hv
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  have hcast : (((uniformIntervalPolyhedralMesh N hN).faceLeft e : ℕ) : ℝ) + 1 = (e.1.1 : ℝ) := by
    have h1 : (e.1.1 - 1 : ℕ) + 1 = e.1.1 := Nat.sub_add_cancel he.1
    exact_mod_cast h1
  rw [hcast]

theorem uniformIntervalPolyhedralMesh_faceUnitNormal (N : ℕ) (hN : 0 < N)
    (e : ↥((uniformIntervalPolyhedralMesh N hN).mesh.interiorFaces)) :
    (uniformIntervalPolyhedralMesh N hN).faceUnitNormal e = EuclideanSpace.single 0 (1 : ℝ) := by
  rw [PolyhedralMesh.faceUnitNormal_def]
  change uniformCellNormal N hN _ _ = _
  dsimp only [uniformCellNormal]
  have he := (HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff N hN e.1).mp e.2
  have hne : e.1 ≠ ((uniformIntervalPolyhedralMesh N hN).faceLeft e).castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [uniformIntervalPolyhedralMesh_faceLeft, Fin.val_castSucc] at hv
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

theorem uniformIntervalPolyhedralMesh_facetMeshSize (N : ℕ) (hN : 0 < N)
    (e : ↥((uniformIntervalPolyhedralMesh N hN).mesh.interiorFaces)) :
    (uniformIntervalPolyhedralMesh N hN).facetMeshSize e = 1 / (N : ℝ) := by
  rw [PolyhedralMesh.facetMeshSize_def, uniformIntervalPolyhedralMesh_mesh,
    HybridHighOrder.cellDiam_uniformIntervalMesh, HybridHighOrder.cellDiam_uniformIntervalMesh,
    min_self]

end Uniform1DMesh

end Papers.arxiv_2410_05040

end
