module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2407_17210.CompleteConfigs

/-!
# Atomisticity, Faces, Infinite Counterexamples, and Lattice Equivalence

Formalization of the second half of Section 3 of Carles Cardó, *Convex hull lattices point
generated* (`arXiv:2407.17210v1`): the infinite complete counterexample for
`\label{PropositionIso}`, atomisticity, face closure, the square face-lattice counterexample, and
finiteness characterization, together with uniqueness of lattice
extensions and the categorical equivalence between complete configurations and their convex hull
lattices.

## Main declarations

* `infinite_complete_not_orderIso_rchLattice`: infinite complete configuration in `ℝ²` whose
  `chLattice` is not order-isomorphic to `RchLattice`.
* `isAtom_chLattice_iff`, `configCompletion_eq_sUnion_atoms`, `chLattice_isAtomistic`,
  `face_mem_chLattice_of_mem`, `face_inter_isFace_of_mem`,
  `face_lattice_not_sublattice_counterexample`, `chLattice_finite_iff_isFinitelyCompletable`:
  atomisticity, atom union, face structure and square counterexample, and finiteness
  characterization.
* `latticeExtension_unique_of_map_bot`, `latticeExtension_unique`,
  `latticeExtension_not_unique_of_subsingleton`, `configEquiv_iff_chLattice_orderIso`:
  uniqueness of lattice extensions and equivalence of complete configurations with their convex
  hull lattices.
-/

public section

namespace Papers.arxiv_2407_17210

open Set

/-! ### Infinite complete counterexample for Proposition 3.5 -/

section InfiniteCounterexample

private lemma infLine_pair_subspace {u₁ u₂ : EuclideanPlane}
    (hu₁ : u₁ ∈ insert (planePt 0 1) infLinearConfig)
    (hu₂ : u₂ ∈ insert (planePt 0 1) infLinearConfig) (hne : u₁ ≠ u₂) :
    (affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane) = lineSubspace 0 1 0) ∨
      ∃ n : ℕ, affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane) = lineSubspace 1 n n := by
  have hnot_y0 : planePt 0 1 ∉ lineSubspace 0 1 0 := by
    rw [mem_lineSubspace_iff, planePt_apply_zero, planePt_apply_one]; norm_num
  have hnot_n : ∀ n : ℕ, planePt ((n : ℝ) + 1) 0 ∉ lineSubspace 1 n n := fun n ↦ by
    rw [mem_lineSubspace_iff, planePt_apply_zero, planePt_apply_one]; linarith
  rcases hu₁ with rfl | hu₁ <;> rcases hu₂ with rfl | hu₂
  · exact absurd rfl hne
  · obtain ⟨n, rfl⟩ := mem_infLinearConfig_iff.mp hu₂
    refine Or.inr ⟨n, affineSpan_pair_eq_lineSubspace (hnot_n n) ?_ ?_ hne⟩ <;>
      · rw [mem_lineSubspace_iff, planePt_apply_zero, planePt_apply_one]; ring
  · obtain ⟨n, rfl⟩ := mem_infLinearConfig_iff.mp hu₁
    refine Or.inr ⟨n, affineSpan_pair_eq_lineSubspace (hnot_n n) ?_ ?_ hne⟩ <;>
      · rw [mem_lineSubspace_iff, planePt_apply_zero, planePt_apply_one]; ring
  · obtain ⟨m, rfl⟩ := mem_infLinearConfig_iff.mp hu₁
    obtain ⟨n, rfl⟩ := mem_infLinearConfig_iff.mp hu₂
    refine Or.inl (affineSpan_pair_eq_lineSubspace hnot_y0 ?_ ?_ hne) <;>
      · rw [mem_lineSubspace_iff, planePt_apply_zero, planePt_apply_one]; ring

/-- Counterexample showing `chLattice X ≃o RchLattice X` fails for infinite complete
configurations: `X = insert (planePt 0 1) infLinearConfig` is a complete two-dimensional
configuration, `RchLattice X` has top element `⊤`, yet every element of `chLattice X` is
bounded, so no order isomorphism `chLattice X ≃o RchLattice X` exists. -/
theorem infinite_complete_not_orderIso_rchLattice :
    let X : Set EuclideanPlane := insert (planePt 0 1) infLinearConfig
    IsCompleteConfig X ∧ IsConfigOfDim 2 X ∧
      (∀ A : chLattice X,
        Bornology.IsBounded ((A : ConvexLattice EuclideanPlane) : Set EuclideanPlane)) ∧
      IsEmpty (chLattice X ≃o RchLattice X) := by
  intro X
  have hcomp : IsCompleteConfig X := by
    apply isCompleteConfig_of_line_inter_subset
    intro u₁ u₂ v₁ v₂ x hu₁ hu₂ hv₁ hv₂ hu₁₂ hv₁₂ hne_span hx1 hx2
    have haxis : ∀ {k : ℕ}, x ∈ lineSubspace 0 1 0 → x ∈ lineSubspace 1 k k → x ∈ X := by
      intro k hx0 hxk
      rw [mem_lineSubspace_iff] at hx0 hxk
      have h1 : x 1 = 0 := by linarith
      rw [h1, mul_zero, add_zero, one_mul] at hxk
      have hx_eq : x = planePt (k : ℝ) 0 := by ext i; fin_cases i <;> simp [hxk, h1]
      exact hx_eq ▸ mem_insert_of_mem _ (mem_infLinearConfig_iff.mpr ⟨k, rfl⟩)
    rcases infLine_pair_subspace hu₁ hu₂ hu₁₂ with hL1 | ⟨m, hL1⟩ <;>
      rcases infLine_pair_subspace hv₁ hv₂ hv₁₂ with hL2 | ⟨n, hL2⟩
    · exact absurd (hL1.trans hL2.symm) hne_span
    · exact haxis (hL1 ▸ hx1) (hL2 ▸ hx2)
    · exact haxis (hL2 ▸ hx2) (hL1 ▸ hx1)
    · have hmn : m ≠ n := by rintro rfl; exact hne_span (hL1.trans hL2.symm)
      rw [hL1, mem_lineSubspace_iff] at hx1
      rw [hL2, mem_lineSubspace_iff] at hx2
      have hm_n_ne : (m : ℝ) - (n : ℝ) ≠ 0 :=
        fun hsub ↦ hmn (Nat.cast_injective (sub_eq_zero.mp hsub))
      have h1 : x 1 = 1 := by
        have hmul : ((m : ℝ) - (n : ℝ)) * (x 1 - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h hm_n_ne
        · linarith
      have h0 : x 0 = 0 := by nlinarith
      have hx_eq : x = planePt 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hx_eq]; exact mem_insert _ _
  have hdim : IsConfigOfDim 2 X := by
    rw [isConfigOfDim_iff, eq_top_iff]
    intro p _
    have hp00 : planePt 0 0 ∈ X :=
      mem_insert_of_mem _ (mem_infLinearConfig_iff.mpr ⟨0, by norm_num⟩)
    have hp10 : planePt 1 0 ∈ X :=
      mem_insert_of_mem _ (mem_infLinearConfig_iff.mpr ⟨1, by norm_num⟩)
    have hp01 : planePt 0 1 ∈ X := mem_insert _ _
    have hp_eq : p = ((p 0) • (planePt 1 0 -ᵥ planePt 0 0) +
        (p 1) • (planePt 0 1 -ᵥ planePt 0 0)) +ᵥ planePt 0 0 := by
      ext i; fin_cases i <;> simp [vadd_eq_add, vsub_eq_sub]
    rw [hp_eq]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ X hp00)
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hp10 hp00
    · rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hp01 hp00
  have hbdd : ∀ A : chLattice X,
      Bornology.IsBounded ((A : ConvexLattice EuclideanPlane) : Set EuclideanPlane) :=
    fun A ↦ (mem_chLattice_isPolytope A.2).isCompact.isBounded
  refine ⟨hcomp, hdim, hbdd, ⟨fun e ↦ ?_⟩⟩
  let T : chLattice X := e.symm ⊤
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanPlane)).mp (hbdd T)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hnX : planePt (n : ℝ) 0 ∈ X := mem_insert_of_mem _ (mem_infLinearConfig_iff.mpr ⟨n, rfl⟩)
  have hle_T : ⟨singletonConvex (planePt (n : ℝ) 0), singleton_mem_chLattice hnX⟩ ≤ T :=
    e.le_symm_apply.mpr le_top
  have hmem_T : planePt (n : ℝ) 0 ∈ ((T : ConvexLattice EuclideanPlane) : Set EuclideanPlane) :=
    singletonConvex_le_iff.mp hle_T
  have hdist : ‖planePt (n : ℝ) 0‖ ≤ R := by simpa [dist_zero_right] using hR hmem_T
  have hle_norm : (n : ℝ) ≤ ‖planePt (n : ℝ) 0‖ := by
    have h0 := PiLp.norm_apply_le (planePt (n : ℝ) 0) 0
    simpa [planePt_apply_zero, Real.norm_of_nonneg (Nat.cast_nonneg n)] using h0
  linarith

end InfiniteCounterexample

/-! ### Atomisticity, faces, and finiteness characterization -/

section AtomisticAndFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An element of `chLattice X` is an atom if and only if it is `{x}` for some
`x ∈ configCompletion X`. -/
theorem isAtom_chLattice_iff {X : Set E} {A : chLattice X} :
    IsAtom A ↔ ∃ x ∈ configCompletion X, (A : ConvexLattice E) = singletonConvex x := by
  constructor
  · intro hA
    have hAne : ((A : ConvexLattice E) : Set E).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      exact hA.ne_bot (Subtype.ext (SetLike.coe_injective
        (by rw [coe_bot_chLattice, coe_bot_convex]; exact hemp)))
    have hAmem : (A : ConvexLattice E) ∈ chLattice (configCompletion X) := by
      rw [chLattice_configCompletion]; exact A.2
    have hPoly : Convex.IsPolytope ((A : ConvexLattice E) : Set E) :=
      mem_chLattice_isPolytope hAmem
    have hext_ne : (((A : ConvexLattice E) : Set E).extremePoints ℝ).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      have hconv := hPoly.convexHull_extremePoints
      rw [hemp, convexHull_empty] at hconv
      exact hAne.ne_empty hconv
    obtain ⟨x, hx⟩ := hext_ne
    have hx_comp : x ∈ configCompletion X :=
      extremePoints_subset_of_mem_chLattice (isCompleteConfig_configCompletion X) hAmem hx
    let sx : chLattice X := ⟨singletonConvex x, mem_configCompletion_iff.mp hx_comp⟩
    have hsx_ne : sx ≠ ⊥ := fun hbot ↦
      singletonConvex_ne_bot x ((congr_arg Subtype.val hbot).trans (coe_bot_chLattice X))
    refine ⟨x, hx_comp, congr_arg Subtype.val ((hA.le_iff_eq hsx_ne).mp
      (singletonConvex_le_iff.mpr hx.1)).symm⟩
  · rintro ⟨x, _, hAeq⟩
    refine ⟨fun hbot ↦ singletonConvex_ne_bot x ?_, fun B hBA ↦ ?_⟩
    · rw [← hAeq, hbot, coe_bot_chLattice]
    · have hss : ((B : ConvexLattice E) : Set E) ⊂ {x} := by
        rw [← coe_singletonConvex x, ← hAeq]
        exact ssubset_iff_subset_ne.mpr ⟨hBA.le, fun hcoe ↦
          hBA.ne (Subtype.ext (SetLike.coe_injective hcoe))⟩
      rw [ssubset_singleton_iff] at hss
      exact Subtype.ext (SetLike.coe_injective
        (by rw [coe_bot_chLattice, coe_bot_convex]; exact hss))

/-- The completion `configCompletion X` equals the union of all atoms of `chLattice X`. -/
theorem configCompletion_eq_sUnion_atoms (X : Set E) :
    configCompletion X =
      ⋃ A ∈ {A : chLattice X | IsAtom A}, ((A : ConvexLattice E) : Set E) := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · intro hx
    refine ⟨⟨singletonConvex x, mem_configCompletion_iff.mp hx⟩,
      isAtom_chLattice_iff.mpr ⟨x, hx, rfl⟩, ?_⟩
    simp
  · rintro ⟨A, hA, hxA⟩
    obtain ⟨y, hy_comp, hAeq⟩ := isAtom_chLattice_iff.mp hA
    rw [hAeq, coe_singletonConvex, mem_singleton_iff] at hxA
    rwa [hxA]

/-- `chLattice X` is atomistic for every subset `X`. -/
theorem chLattice_isAtomistic (X : Set E) : IsAtomistic (chLattice X) := by
  refine ⟨fun B ↦ ⟨{a : chLattice X | IsAtom a ∧ a ≤ B}, ⟨fun _ ha ↦ ha.2, fun C hC ↦ ?_⟩,
    fun _ ha ↦ ha.1⟩⟩
  change ((B : ConvexLattice E) : Set E) ⊆ ((C : ConvexLattice E) : Set E)
  have hBmem : (B : ConvexLattice E) ∈ chLattice (configCompletion X) := by
    rw [chLattice_configCompletion]; exact B.2
  rw [(mem_chLattice_isPolytope hBmem).convexHull_extremePoints]
  refine convexHull_min (fun x hx ↦ ?_) (convex_coe C.1)
  have hx_comp : x ∈ configCompletion X :=
    extremePoints_subset_of_mem_chLattice (isCompleteConfig_configCompletion X) hBmem hx
  let a : chLattice X := ⟨singletonConvex x, mem_configCompletion_iff.mp hx_comp⟩
  have ha_C : a ≤ C := hC ⟨isAtom_chLattice_iff.mpr ⟨x, hx_comp, rfl⟩,
    singletonConvex_le_iff.mpr hx.1⟩
  exact singletonConvex_le_iff.mp ha_C

/-- Every face of an element `A ∈ chLattice X` itself belongs to `chLattice X`. -/
theorem face_mem_chLattice_of_mem {X : Set E} {A : ConvexLattice E} {F : Set E}
    (hA : A ∈ chLattice X) (hF : Convex.IsFace (A : Set E) F) :
    mkConvex F (hF.convex (convex_coe A)) ∈ chLattice X := by
  have hAmem : A ∈ chLattice (configCompletion X) := by rwa [chLattice_configCompletion]
  have hPoly : Convex.IsPolytope (A : Set E) := mem_chLattice_isPolytope hAmem
  have hFeq : F = convexHull ℝ ((A : Set E).extremePoints ℝ ∩ F) :=
    Convex.IsFace.eq_convexHull_extremePoints hPoly hF
  have hSFfin : ((A : Set E).extremePoints ℝ ∩ F).Finite :=
    hPoly.extremePoints_finite.subset inter_subset_left
  have heq : mkConvex F (hF.convex (convex_coe A)) =
      mkConvex (convexHull ℝ (hSFfin.toFinset : Set E)) (convex_convexHull ℝ _) :=
    SetLike.coe_injective (by rw [coe_mkConvex, coe_mkConvex, hSFfin.coe_toFinset, ← hFeq])
  rw [heq, ← chLattice_configCompletion X]
  refine mkConvex_convexHull_finset_mem_chLattice fun x hx ↦ ?_
  exact extremePoints_subset_of_mem_chLattice (isCompleteConfig_configCompletion X) hAmem
    (hSFfin.mem_toFinset.mp hx).1

/-- Faces of an element `A ∈ chLattice X` are closed under lattice meet (`⊓`) and remain in
`chLattice X`. -/
theorem face_inter_isFace_of_mem {X : Set E} {A : ConvexLattice E} {F₁ F₂ : Set E}
    (hA : A ∈ chLattice X) (hF₁ : Convex.IsFace (A : Set E) F₁)
    (hF₂ : Convex.IsFace (A : Set E) F₂) :
    Convex.IsFace (A : Set E)
      ((mkConvex F₁ (hF₁.convex (convex_coe A)) ⊓
        mkConvex F₂ (hF₂.convex (convex_coe A)) : ConvexLattice E) : Set E) ∧
      mkConvex F₁ (hF₁.convex (convex_coe A)) ⊓
        mkConvex F₂ (hF₂.convex (convex_coe A)) ∈ chLattice X := by
  refine ⟨?_, inf_mem_chLattice (face_mem_chLattice_of_mem hA hF₁)
    (face_mem_chLattice_of_mem hA hF₂)⟩
  rw [coe_inf_convex, coe_mkConvex, coe_mkConvex]
  exact hF₁.inter hF₂

/-- Counterexample showing that faces of a polytope in `chLattice X` do not generally form a
sublattice of `chLattice X`: for the unit square `Q`, the opposite vertices `{(0, 0)}` and
`{(1, 1)}` are faces of `Q`, yet their lattice join is the diagonal segment, which is not a
face of `Q`. -/
theorem face_lattice_not_sublattice_counterexample :
    let V : Set EuclideanPlane := {planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1}
    let Q : ConvexLattice EuclideanPlane := mkConvex (convexHull ℝ V) (convex_convexHull ℝ V)
    Q ∈ chLattice V ∧
      Convex.IsFace (Q : Set EuclideanPlane) {planePt 0 0} ∧
      Convex.IsFace (Q : Set EuclideanPlane) {planePt 1 1} ∧
      (singletonConvex (planePt 0 0) ⊔ singletonConvex (planePt 1 1) :
        ConvexLattice EuclideanPlane) =
        mkConvex (segment ℝ (planePt 0 0) (planePt 1 1)) (convex_segment _ _) ∧
      ¬ Convex.IsFace (Q : Set EuclideanPlane) (segment ℝ (planePt 0 0) (planePt 1 1)) := by
  intro V Q
  have hQmem : Q ∈ chLattice V := by
    let S : Finset EuclideanPlane := {planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1}
    have hSV : (S : Set EuclideanPlane) = V := by ext p; simp [S, V]
    exact (SetLike.coe_injective (by simp [Q, hSV]) :
      mkConvex (convexHull ℝ (S : Set EuclideanPlane)) (convex_convexHull ℝ _) = Q) ▸
      mkConvex_convexHull_finset_mem_chLattice (hSV ▸ Subset.rfl)
  let sumDual : StrongDual ℝ EuclideanPlane :=
    (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ EuclideanPlane) +
      (EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ EuclideanPlane)
  have hsum_apply (p : EuclideanPlane) : sumDual p = p 0 + p 1 := rfl
  have hQ_nonneg : ∀ y ∈ (Q : Set EuclideanPlane), 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 := by
    intro y hy
    rw [coe_mkConvex] at hy
    have hsub : V ⊆ {p : EuclideanPlane | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by
      rintro p (rfl | rfl | rfl | rfl) <;> simp
    have hconv : Convex ℝ {p : EuclideanPlane | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    exact convexHull_min hsub hconv hy
  have hQcoe : (Q : Set EuclideanPlane) = convexHull ℝ V := coe_mkConvex _ _
  have hpQ : ∀ p ∈ V, p ∈ (Q : Set EuclideanPlane) := fun p hp ↦
    hQcoe ▸ subset_convexHull ℝ V hp
  have hp00Q : planePt 0 0 ∈ (Q : Set EuclideanPlane) := hpQ _ (by simp [V])
  have hp10Q : planePt 1 0 ∈ (Q : Set EuclideanPlane) := hpQ _ (by simp [V])
  have hp01Q : planePt 0 1 ∈ (Q : Set EuclideanPlane) := hpQ _ (by simp [V])
  have hp11Q : planePt 1 1 ∈ (Q : Set EuclideanPlane) := hpQ _ (by simp [V])
  have hface00 : Convex.IsFace (Q : Set EuclideanPlane) {planePt 0 0} := by
    rw [Convex.isFace_iff]; intro _
    refine ⟨-sumDual, ?_⟩
    ext p
    simp only [mem_singleton_iff, mem_ofPred_eq, neg_apply, hsum_apply]
    refine ⟨fun h ↦ h ▸ ⟨hp00Q, fun y hy ↦ by have := hQ_nonneg y hy; simp; linarith⟩,
      fun ⟨hpQ', hmax⟩ ↦ ?_⟩
    have h0 := hmax (planePt 0 0) hp00Q
    simp only [planePt_apply_zero, planePt_apply_one, add_zero, neg_zero] at h0
    have hp := hQ_nonneg p hpQ'
    ext i; fin_cases i <;> simp <;> linarith
  have hface11 : Convex.IsFace (Q : Set EuclideanPlane) {planePt 1 1} := by
    rw [Convex.isFace_iff]; intro _
    refine ⟨sumDual, ?_⟩
    ext p
    simp only [mem_singleton_iff, mem_ofPred_eq, hsum_apply]
    refine ⟨fun h ↦ h ▸ ⟨hp11Q, fun y hy ↦ by have := hQ_nonneg y hy; simp; linarith⟩,
      fun ⟨hpQ', hmax⟩ ↦ ?_⟩
    have h1 := hmax (planePt 1 1) hp11Q
    simp only [planePt_apply_zero, planePt_apply_one] at h1
    have hp := hQ_nonneg p hpQ'
    ext i; fin_cases i <;> simp <;> linarith
  have hsup_eq : (singletonConvex (planePt 0 0) ⊔ singletonConvex (planePt 1 1) :
      ConvexLattice EuclideanPlane) =
      mkConvex (segment ℝ (planePt 0 0) (planePt 1 1)) (convex_segment _ _) := by
    apply SetLike.coe_injective
    rw [coe_sup_convex, coe_singletonConvex, coe_singletonConvex, coe_mkConvex,
      Set.singleton_union, convexHull_pair]
  have hnot_face :
      ¬ Convex.IsFace (Q : Set EuclideanPlane) (segment ℝ (planePt 0 0) (planePt 1 1)) := by
    intro hface
    have hmid_seg : planePt (1 / 2) (1 / 2) ∈ segment ℝ (planePt 0 0) (planePt 1 1) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp
    have hmid_open : planePt (1 / 2) (1 / 2) ∈ openSegment ℝ (planePt 1 0) (planePt 0 1) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp
    obtain ⟨a, b, _, _, _, hp10_eq⟩ :=
      hface.isExtreme.left_mem_of_mem_openSegment hp10Q hp01Q hmid_seg hmid_open
    have h0 := congr_arg (fun u : EuclideanPlane ↦ u 0) hp10_eq
    have h1 := congr_arg (fun u : EuclideanPlane ↦ u 1) hp10_eq
    simp at h0 h1
    linarith
  exact ⟨hQmem, hface00, hface11, hsup_eq, hnot_face⟩

/-- `chLattice X` is finite if and only if `X` is finitely completable. -/
theorem chLattice_finite_iff_isFinitelyCompletable (X : Set E) :
    (chLattice X : Set (ConvexLattice E)).Finite ↔ IsFinitelyCompletable X := by
  rw [isFinitelyCompletable_iff]
  constructor
  · intro hfin
    have himg : singletonConvex '' configCompletion X ⊆ (chLattice X : Set (ConvexLattice E)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_configCompletion_iff.mp hx
    exact (hfin.subset himg).of_finite_image singletonConvex_injective.injOn
  · intro hfin
    have hpre : (SetLike.coe ⁻¹' (convexHull ℝ '' 𝒫 (configCompletion X)) :
        Set (ConvexLattice E)).Finite :=
      (hfin.powerset.image (convexHull ℝ)).preimage SetLike.coe_injective.injOn
    refine hpre.subset fun A hA ↦ ?_
    have hAcomp : A ∈ chLattice (configCompletion X) := by rwa [chLattice_configCompletion]
    exact ⟨(A : Set E).extremePoints ℝ,
      extremePoints_subset_of_mem_chLattice (isCompleteConfig_configCompletion X) hAcomp,
      (mem_chLattice_isPolytope hAcomp).convexHull_extremePoints.symm⟩

end AtomisticAndFaces

/-! ### Lattice extensions and categorical equivalence (Theorem 3.8) -/

section LatticeEquivalence

/-- For arbitrary configurations `X` (including empty and singleton configurations), any two
lattice extensions of `f` that agree at `⊥` are equal. -/
theorem latticeExtension_unique_of_map_bot {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} (f : ConfigHom X Y)
    {F₁ F₂ : LatticeHom (chLattice X) (chLattice Y)} (hbot : F₁ ⊥ = F₂ ⊥)
    (h₁ : IsLatticeExtension f F₁) (h₂ : IsLatticeExtension f F₂) : F₁ = F₂ := by
  rw [isLatticeExtension_iff] at h₁ h₂
  ext1 A
  refine chLattice_induction (P := fun B ↦ ∀ hB : B ∈ chLattice X,
    F₁ ⟨B, hB⟩ = F₂ ⟨B, hB⟩) ?_ ?_ ?_ ?_ A.2 A.2
  · intro hBbot
    have heq : (⟨⊥, hBbot⟩ : chLattice X) = ⊥ := rfl
    rwa [heq]
  · intro x hx _
    exact Subtype.ext ((h₁ ⟨x, hx⟩).trans (h₂ ⟨x, hx⟩).symm)
  · intro B₁ B₂ hB₁ hB₂ ih₁ ih₂ hsup
    have heq : (⟨B₁ ⊔ B₂, hsup⟩ : chLattice X) = ⟨B₁, hB₁⟩ ⊔ ⟨B₂, hB₂⟩ := rfl
    rw [heq, SupHomClass.map_sup, SupHomClass.map_sup, ih₁ hB₁, ih₂ hB₂]
  · intro B₁ B₂ hB₁ hB₂ ih₁ ih₂ hinf
    have heq : (⟨B₁ ⊓ B₂, hinf⟩ : chLattice X) = ⟨B₁, hB₁⟩ ⊓ ⟨B₂, hB₂⟩ := rfl
    rw [heq, InfHomClass.map_inf, InfHomClass.map_inf, ih₁ hB₁, ih₂ hB₂]

/-- Given a configuration morphism `f : ConfigHom X Y`, any two lattice homomorphisms
`chLattice X → chLattice Y` extending `f` coincide whenever `X` has at least two distinct
points (so `⊥ = {x} ⊓ {y}` is generated by singletons). -/
theorem latticeExtension_unique {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F}
    (hX : X.Nontrivial) (f : ConfigHom X Y)
    {F₁ F₂ : LatticeHom (chLattice X) (chLattice Y)}
    (h₁ : IsLatticeExtension f F₁) (h₂ : IsLatticeExtension f F₂) : F₁ = F₂ := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hX
  have hbot_eq : (⊥ : chLattice X) =
      ⟨singletonConvex x₀, singleton_mem_chLattice hx₀⟩ ⊓
      ⟨singletonConvex y₀, singleton_mem_chLattice hy₀⟩ := by
    apply Subtype.ext
    change ((⊥ : chLattice X) : ConvexLattice E) = singletonConvex x₀ ⊓ singletonConvex y₀
    rw [coe_bot_chLattice, singletonConvex_inf_eq_bot hxy₀]
  have hbot : F₁ ⊥ = F₂ ⊥ := by
    rw [hbot_eq, InfHomClass.map_inf, InfHomClass.map_inf]
    congr 1
    · exact Subtype.ext ((isLatticeExtension_iff f F₁).mp h₁ ⟨x₀, hx₀⟩ |>.trans
        ((isLatticeExtension_iff f F₂).mp h₂ ⟨x₀, hx₀⟩).symm)
    · exact Subtype.ext ((isLatticeExtension_iff f F₁).mp h₁ ⟨y₀, hy₀⟩ |>.trans
        ((isLatticeExtension_iff f F₂).mp h₂ ⟨y₀, hy₀⟩).symm)
  exact latticeExtension_unique_of_map_bot f hbot h₁ h₂

/-- On a singleton configuration, `LatticeHom` without `⊥`-preservation admits two distinct
lattice extensions of the identity morphism. -/
theorem latticeExtension_not_unique_of_subsingleton :
    ∃ (X : Set ℝ) (f : ConfigHom X X) (F₁ F₂ : LatticeHom (chLattice X) (chLattice X)),
      IsLatticeExtension f F₁ ∧ IsLatticeExtension f F₂ ∧ F₁ ≠ F₂ := by
  let X : Set ℝ := {0}
  let f : ConfigHom X X := ⟨id, fun _ ↦ by simp⟩
  let p0 : chLattice X := ⟨singletonConvex 0, singleton_mem_chLattice (mem_singleton 0)⟩
  let F₁ : LatticeHom (chLattice X) (chLattice X) := LatticeHom.id (chLattice X)
  let F₂ : LatticeHom (chLattice X) (chLattice X) :=
    { toFun := fun _ ↦ p0
      map_sup' := fun _ _ ↦ (sup_idem p0).symm
      map_inf' := fun _ _ ↦ (inf_idem p0).symm }
  refine ⟨X, f, F₁, F₂, ?_, ?_, ?_⟩
  · rw [isLatticeExtension_iff]; intro x; rfl
  · rw [isLatticeExtension_iff]; intro x
    have hx0 : x.1 = 0 := mem_singleton_iff.mp x.2
    change singletonConvex (0 : ℝ) = singletonConvex x.1
    rw [hx0]
  · intro h
    have hbot := DFunLike.congr_fun h ⊥
    exact singletonConvex_ne_bot (0 : ℝ)
      ((congr_arg Subtype.val hbot.symm).trans (coe_bot_chLattice X))

private lemma inv_image_rchOperator {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} (f : ConfigIso X Y) (B : Set Y)
    (hcl : rchOperator Y B = B) :
    rchOperator X (f.toEquiv.symm '' B) = f.toEquiv.symm '' B := by
  have h := f.map_rchOperator (f.toEquiv.symm '' B)
  have himg : (f : X → Y) '' (f.toEquiv.symm '' B) = B := f.toEquiv.image_symm_image B
  rw [himg, hcl] at h
  have h' := congr_arg (f.toEquiv.symm '' ·) h
  have hsymm : f.toEquiv.symm '' ((f : X → Y) '' rchOperator X (f.toEquiv.symm '' B)) =
      rchOperator X (f.toEquiv.symm '' B) := f.toEquiv.symm_image_image _
  rw [← hsymm, h']

private def rchOrderIsoOfConfigIso {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} (f : ConfigIso X Y) :
    RchLattice X ≃o RchLattice Y where
  toFun A := ⟨f '' (A : Set X), (rchOperator Y).isClosed_iff.mpr <| by
    have hcl : rchOperator X (A : Set X) = (A : Set X) := A.isClosed'.closure_eq
    change rchOperator Y (f '' (A : Set X)) = f '' (A : Set X)
    rw [← f.map_rchOperator, hcl]⟩
  invFun B := ⟨f.toEquiv.symm '' (B : Set Y), (rchOperator X).isClosed_iff.mpr
    (inv_image_rchOperator f (B : Set Y) B.isClosed'.closure_eq)⟩
  left_inv A := SetLike.coe_injective (f.toEquiv.symm_image_image (A : Set X))
  right_inv B := SetLike.coe_injective (f.toEquiv.image_symm_image (B : Set Y))
  map_rel_iff' {A₁ A₂} := by
    change f '' (A₁ : Set X) ⊆ f '' (A₂ : Set X) ↔ (A₁ : Set X) ⊆ (A₂ : Set X)
    exact image_subset_image_iff f.toEquiv.injective

private lemma orderIso_mem_rchFin {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F}
    (e : RchLattice X ≃o RchLattice Y) (g : X → Y)
    (hg : ∀ x, e (singletonRch x) = singletonRch (g x))
    {A : RchLattice X} (hA : A ∈ rchFinSublattice X) : e A ∈ rchFinSublattice Y := by
  refine rchFinSublattice_induction (P := fun C ↦ e C ∈ rchFinSublattice Y) ?_ ?_ ?_ ?_ hA
  · rw [OrderIso.map_bot]; exact bot_mem_rchFinSublattice Y
  · intro x; rw [hg x]; exact singletonRch_mem_rchFinSublattice (g x)
  · intro _ _ _ _ ih₁ ih₂; rw [OrderIso.map_sup]; exact (rchFinSublattice Y).sup_mem ih₁ ih₂
  · intro _ _ _ _ ih₁ ih₂; rw [OrderIso.map_inf]; exact (rchFinSublattice Y).inf_mem ih₁ ih₂

private def rchFinOrderIsoOfConfigIso {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} (f : ConfigIso X Y) :
    rchFinSublattice X ≃o rchFinSublattice Y where
  toFun A := ⟨rchOrderIsoOfConfigIso f A.1, orderIso_mem_rchFin (rchOrderIsoOfConfigIso f) f
    (fun x ↦ SetLike.coe_injective (by
      change f '' ((singletonRch x : RchLattice X) : Set X) =
        ((singletonRch (f x) : RchLattice Y) : Set Y)
      simp [coe_singletonRch])) A.2⟩
  invFun B := ⟨(rchOrderIsoOfConfigIso f).symm B.1,
    orderIso_mem_rchFin (rchOrderIsoOfConfigIso f).symm f.toEquiv.symm (fun y ↦
      SetLike.coe_injective (by
        change f.toEquiv.symm '' ((singletonRch y : RchLattice Y) : Set Y) =
          ((singletonRch (f.toEquiv.symm y) : RchLattice X) : Set X)
        simp [coe_singletonRch])) B.2⟩
  left_inv A := Subtype.ext ((rchOrderIsoOfConfigIso f).left_inv A.1)
  right_inv B := Subtype.ext ((rchOrderIsoOfConfigIso f).right_inv B.1)
  map_rel_iff' {A₁ A₂} := (rchOrderIsoOfConfigIso f).map_rel_iff

private lemma orderIso_isAtom_iff {α β : Type*} [PartialOrder α] [PartialOrder β]
    [OrderBot α] [OrderBot β] (e : α ≃o β) {a : α} : IsAtom (e a) ↔ IsAtom a := by
  constructor
  · intro ha
    refine ⟨fun hbot ↦ ha.ne_bot (by rw [hbot, e.map_bot]), fun b hb ↦ ?_⟩
    exact e.injective ((ha.2 (e b) (e.lt_iff_lt.mpr hb)).trans e.map_bot.symm)
  · intro ha
    refine ⟨fun hbot ↦ ha.ne_bot (e.injective (hbot.trans e.map_bot.symm)), fun b hb ↦ ?_⟩
    have hlt : e.symm b < a := by simpa using e.symm.lt_iff_lt.mpr hb
    simpa [e.apply_symm_apply, e.symm.map_bot] using congr_arg e (ha.2 (e.symm b) hlt)

private lemma mem_convexHull_image_iff_le_finset_sup {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {ι : Type*} (S : Finset ι) (g : ι → X) (z : X) :
    (z : E) ∈ convexHull ℝ ((fun i ↦ (g i : E)) '' (S : Set ι)) ↔
      (⟨singletonConvex z.1, singleton_mem_chLattice z.2⟩ : chLattice X) ≤
        S.sup (fun i ↦ ⟨singletonConvex (g i).1, singleton_mem_chLattice (g i).2⟩) := by
  classical
  have hcoe :
      ((S.sup (fun i ↦ (⟨singletonConvex (g i).1, singleton_mem_chLattice (g i).2⟩ :
        chLattice X)) : chLattice X) : ConvexLattice E) =
        S.sup (fun i ↦ singletonConvex (g i).1) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s _ ih => rw [Finset.sup_insert, Finset.sup_insert, Sublattice.coe_sup, ih]
  have hset : (⋃ i ∈ S, (singletonConvex (g i).1 : Set E)) =
      (fun i ↦ (g i : E)) '' (S : Set ι) := by
    ext p; simp [coe_singletonConvex, eq_comm]
  change (z : E) ∈ convexHull ℝ ((fun i ↦ (g i : E)) '' (S : Set ι)) ↔
    singletonConvex z.1 ≤
      ((S.sup (fun i ↦ (⟨singletonConvex (g i).1, singleton_mem_chLattice (g i).2⟩ :
        chLattice X)) : chLattice X) : ConvexLattice E)
  rw [hcoe, singletonConvex_le_iff, coe_finset_sup, hset]

private lemma exists_finset_image_eq_of_subset {α β : Type*}
    {A : Set α} {T : Finset β} {φ : α → β} (hT : (T : Set β) ⊆ φ '' A) :
    ∃ S : Finset α, (S : Set α) ⊆ A ∧ φ '' (S : Set α) = (T : Set β) := by
  classical
  have hmem : ∀ t ∈ T, ∃ a ∈ A, φ a = t := fun t ht ↦ hT ht
  choose g hgA hgeq using hmem
  refine ⟨T.attach.image (fun t ↦ g t.1 t.2), ?_, ?_⟩
  · rintro a ha
    rw [Finset.mem_coe, Finset.mem_image] at ha
    obtain ⟨t, _, rfl⟩ := ha
    exact hgA t.1 t.2
  · ext t
    simp only [mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rwa [hgeq b hb]
    · intro ht
      exact ⟨g t ht, ⟨t, ht, rfl⟩, hgeq t ht⟩

private lemma orderIso_map_singleton_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Set E} {Y : Set F} (hY : IsCompleteConfig Y) (e : chLattice X ≃o chLattice Y)
    (x : X) : ∃ y : Y,
    ((e ⟨singletonConvex x.1, singleton_mem_chLattice x.2⟩ : chLattice Y) : ConvexLattice F) =
      singletonConvex y.1 := by
  have haX : IsAtom (⟨singletonConvex x.1, singleton_mem_chLattice x.2⟩ : chLattice X) :=
    isAtom_chLattice_iff.mpr ⟨x.1, subset_configCompletion X x.2, rfl⟩
  obtain ⟨y, hy_comp, hy_eq⟩ := isAtom_chLattice_iff.mp ((orderIso_isAtom_iff e).mpr haX)
  rw [isCompleteConfig_iff.mp hY] at hy_comp
  exact ⟨⟨y, hy_comp⟩, hy_eq⟩

/-- Two complete configurations `X` and `Y` are equivalent as configurations if and only if
their point-generated convex hull lattices `chLattice X` and `chLattice Y` are isomorphic. -/
theorem configEquiv_iff_chLattice_orderIso {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Set E} {Y : Set F}
    (hX : IsCompleteConfig X) (hY : IsCompleteConfig Y) :
    ConfigEquiv X Y ↔ Nonempty (chLattice X ≃o chLattice Y) := by
  classical
  constructor
  · intro hXY
    rw [configEquiv_def] at hXY
    obtain ⟨f⟩ := hXY
    exact ⟨(chLatticeOrderIsoRchFin hX).trans
      ((rchFinOrderIsoOfConfigIso f).trans (chLatticeOrderIsoRchFin hY).symm)⟩
  · rintro ⟨e⟩
    rw [configEquiv_def]
    have hex_y := orderIso_map_singleton_mem hY e
    have hex_x := orderIso_map_singleton_mem hX e.symm
    let fFun : X → Y := fun x ↦ (hex_y x).choose
    let gFun : Y → X := fun y ↦ (hex_x y).choose
    have hfFun : ∀ x : X,
        e ⟨singletonConvex x.1, singleton_mem_chLattice x.2⟩ =
          ⟨singletonConvex (fFun x).1, singleton_mem_chLattice (fFun x).2⟩ :=
      fun x ↦ Subtype.ext (hex_y x).choose_spec
    have hgFun : ∀ y : Y,
        e.symm ⟨singletonConvex y.1, singleton_mem_chLattice y.2⟩ =
          ⟨singletonConvex (gFun y).1, singleton_mem_chLattice (gFun y).2⟩ :=
      fun y ↦ Subtype.ext (hex_x y).choose_spec
    let fEquiv : X ≃ Y :=
      { toFun := fFun
        invFun := gFun
        left_inv := fun x ↦ by
          have he := congr_arg e.symm (hfFun x)
          rw [e.symm_apply_apply, hgFun (fFun x)] at he
          exact Subtype.ext (singletonConvex_injective (congr_arg Subtype.val he)).symm
        right_inv := fun y ↦ by
          have he := congr_arg e (hgFun y)
          rw [e.apply_symm_apply, hfFun (gFun y)] at he
          exact Subtype.ext (singletonConvex_injective (congr_arg Subtype.val he)).symm }
    refine ⟨{ toEquiv := fEquiv, map_rchOperator' := fun A ↦ ?_ }⟩
    have hfinset_iff : ∀ (S : Finset X) (z : X),
        (z : E) ∈ convexHull ℝ ((fun x : X ↦ (x : E)) '' (S : Set X)) ↔
          (fEquiv z : F) ∈ convexHull ℝ ((fun x : X ↦ (fEquiv x : F)) '' (S : Set X)) := by
      intro S z
      rw [mem_convexHull_image_iff_le_finset_sup S (fun x : X ↦ x) z,
        mem_convexHull_image_iff_le_finset_sup S fEquiv (fEquiv z), ← e.le_iff_le, hfFun z]
      have hfsup : e (S.sup (fun x ↦ ⟨singletonConvex x.1, singleton_mem_chLattice x.2⟩)) =
          S.sup (fun x ↦ ⟨singletonConvex (fEquiv x).1,
            singleton_mem_chLattice (fEquiv x).2⟩) := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s _ ih =>
          rw [Finset.sup_insert, Finset.sup_insert, e.map_sup, ih, hfFun a]; rfl
      rw [hfsup]; rfl
    ext y
    obtain ⟨z, rfl⟩ := fEquiv.surjective y
    simp only [mem_image, fEquiv.injective.eq_iff, exists_eq_right, mem_rchOperator_iff]
    rw [convexHull_eq_union_convexHull_finite_subsets,
      convexHull_eq_union_convexHull_finite_subsets]
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨T, hTsub, hzT⟩
      obtain ⟨S, hSA, hST⟩ := exists_finset_image_eq_of_subset (φ := (Subtype.val : X → E)) hTsub
      rw [← hST] at hzT
      refine ⟨S.image (fun x ↦ (fEquiv x : F)), ?_, ?_⟩
      · rw [Finset.coe_image, image_subset_iff]
        exact fun x hxS ↦ ⟨fEquiv x, ⟨x, hSA hxS, rfl⟩, rfl⟩
      · rw [Finset.coe_image]
        exact (hfinset_iff S z).mp hzT
    · rintro ⟨T, hTsub, hfT⟩
      have hTsub' : (T : Set F) ⊆ (fun x : X ↦ (fEquiv x : F)) '' A := by
        intro t ht
        obtain ⟨_, ⟨x, hxA, rfl⟩, rfl⟩ := hTsub ht
        exact ⟨x, hxA, rfl⟩
      obtain ⟨S, hSA, hST⟩ := exists_finset_image_eq_of_subset hTsub'
      rw [← hST] at hfT
      refine ⟨S.image Subtype.val, ?_, ?_⟩
      · rw [Finset.coe_image, image_subset_iff]
        exact fun x hxS ↦ ⟨x, hSA hxS, rfl⟩
      · rw [Finset.coe_image]
        exact (hfinset_iff S z).mpr hfT

end LatticeEquivalence

end Papers.arxiv_2407_17210
