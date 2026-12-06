module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.HyperspaceRelations
public import PaperLib.Topology.Connected.ArcCharacterization

/-!
# Irreducible Continua, Arc Characterizations, and Local Connectivity

Formalizes the irreducible-continuum results of Section 5 (`main.tex` L979–1072)
of `arXiv:2403.15595v1` under standard Lean axioms:

- **Arc characterizations**: `caracterizacionarco`,
  `respuestaparcial1`.
- **Coincidence of `NWC_1(X)` and `CC_1(X)` on irreducible continua**:
  `nwccc_claim1`, `nwccc_claim2`, `nwccc_claim3`, `nwccc_claim4`, and `nwccc`.
- **Decomposable irreducible continua & local connectivity**: `ultimoteorema`,
  `cc_one_of_nb_one_of_union_subcontinua` (Corollary 5.23, `main.tex` L1045–1050),
  `nbcc`,
  `isLocallyConnectedAt_of_singleton_mem_ccHyperspace_one_of_isIrreducibleBetween`
  (Bobok–Pyrih–Vejnar Lemma 3.10), and
  `isLocallyConnectedAt_of_nb_one_of_isDecomposableSpace_of_isIrreducibleBetween`
  (Corollary 5.26, `main.tex` L1069–1071).

## Source correspondence & errata

- `arXiv:2403.15595v1`: Theorem 5.17, Corollary 5.18, Theorem 5.20 (Claims 1–4),
  Theorem 5.22, Corollary 5.23 (`main.tex` L1045–1050), Corollary 5.24, and Corollary 5.26
  (`main.tex` L1069–1071).
- Source discrepancies: In the proof of Theorem 5.20 Claim 3, the text writes `$B = X$` for
  `$A = X$`, and leaves `$K - A \neq \emptyset$` (and `$K_E - A \neq \emptyset$`,
  `$K_F - A \neq \emptyset$` in Claim 4) implicit; both are justified rigorously here via boundary
  bumping on `$X - V$`.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace

section ArcCharacterizations

variable {X : Type*} [TopologicalSpace X]

private lemma isContinuum_union_ic {K L : Set X} (hK : IsContinuum K) (hL : IsContinuum L)
    (hKL : (K ∩ L).Nonempty) : IsContinuum (K ∪ L) :=
  isContinuum_iff.mpr
    ⟨hK.nonempty.mono subset_union_left, hK.isCompact.union hL.isCompact,
      hK.nonempty.mono subset_union_left, hK.isPreconnected.union' hKL hL.isPreconnected⟩

private lemma isContinuum_connectedComponentIn_of_isCompact_ic {D : Set X} (hD : IsCompact D)
    {x : X} (hx : x ∈ D) : IsContinuum (connectedComponentIn D x) := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  exact isContinuum_iff.mpr
    ⟨⟨x, mem_connectedComponentIn hx⟩,
      (connectedComponentIn_eq_image hx) ▸
        isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponentIn_iff.mpr hx⟩

omit [TopologicalSpace X] in
private lemma singleton_ne_univ_of_nontrivial_ic [Nontrivial X] (p : X) :
    ({p} : Set X) ≠ univ := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab ((mem_singleton_iff.mp (h ▸ mem_univ a)).trans
    (mem_singleton_iff.mp (h ▸ mem_univ b)).symm)

private lemma exists_isContinuum_subset_of_nwc {A : NonemptyCompacts X}
    (hA : A ∈ nwcHyperspace X 1) (hAu : (A : Set X) ≠ univ) {x y : X}
    (hx : x ∈ (A : Set X)ᶜ) (hy : y ∈ (A : Set X)ᶜ) :
    ∃ D : Set X, IsContinuum D ∧ D ⊆ (A : Set X)ᶜ ∧ x ∈ D ∧ y ∈ D := by
  have hQ2 : IsDegQ2 ↥(A : Set X)ᶜ 1 := (mem_nwcHyperspace_iff.mp hA).resolve_left hAu
  have hcw : IsContinuumwiseConnected ↥(A : Set X)ᶜ :=
    (isDegQ2_one_iff_isContinuumwiseConnected.mp hQ2).2
  obtain ⟨D', hD', hxD', hyD'⟩ := isContinuumwiseConnected_iff.mp hcw ⟨x, hx⟩ ⟨y, hy⟩
  exact ⟨Subtype.val '' D', isContinuum_image_val_iff.mpr hD',
    Subtype.coe_image_subset _ D', ⟨⟨x, hx⟩, hxD', rfl⟩, ⟨⟨y, hy⟩, hyD', rfl⟩⟩

private lemma eq_or_eq_of_singleton_mem_nwc_of_isIrreducibleBetween [Nontrivial X]
    {a b z : X} (hirr : IsIrreducibleBetween X a b)
    (hz : ({z} : NonemptyCompacts X) ∈ nwcHyperspace X 1) : z = a ∨ z = b := by
  by_contra! hne
  have hzu : (({z} : NonemptyCompacts X) : Set X) ≠ univ := singleton_ne_univ_of_nontrivial_ic z
  obtain ⟨D, hDc, hDz, haD, hbD⟩ :=
    exists_isContinuum_subset_of_nwc hz hzu (Ne.symm hne.1) (Ne.symm hne.2)
  have hDu : D = univ := isIrreducibleBetween_iff.mp hirr D hDc haD hbD
  exact hDz (hDu.symm ▸ mem_univ z) rfl

private lemma singleton_mem_nc_of_isConnected_compl (p : X)
    (hp : IsConnected ({p}ᶜ : Set X)) :
    ({p} : NonemptyCompacts X) ∈ ncHyperspace X 1 := by
  have hcoe : (({p} : NonemptyCompacts X) : Set X) = {p} := rfl
  rw [mem_ncHyperspace_iff, hcoe, Nat.cast_one,
    enatCard_connectedComponents_le_one_iff_isPreconnected]
  exact hp.isPreconnected

private lemma isIrreducibleBetween_of_two_mem {a b p q : X}
    (hirr : IsIrreducibleBetween X a b) (hpq : p ≠ q)
    (hp : p = a ∨ p = b) (hq : q = a ∨ q = b) : IsIrreducibleBetween X p q := by
  refine isIrreducibleBetween_iff.mpr fun K hK hpK hqK ↦ ?_
  have hab : a ∈ K ∧ b ∈ K := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hpq rfl).elim
    · exact ⟨hpK, hqK⟩
    · exact ⟨hqK, hpK⟩
    · exact (hpq rfl).elim
  exact isIrreducibleBetween_iff.mp hirr K hK hab.1 hab.2

private lemma locallyConnectedSpace_unitInterval : LocallyConnectedSpace unitInterval := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
  obtain ⟨O, hOo, hOW⟩ := isOpen_induced_iff.mp hWo
  have hxO : (x : ℝ) ∈ O := (Set.ext_iff.mp hOW x).mpr hxW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOo (x : ℝ) hxO
  refine ⟨Subtype.val ⁻¹' Metric.ball (x : ℝ) ε, ?_,
    Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hε,
    ⟨x, Metric.mem_ball_self hε⟩,
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  · intro y hy
    exact hWU ((Set.ext_iff.mp hOW y).mp (hball hy))
  · rw [Subtype.image_preimage_coe, Real.ball_eq_Ioo]
    exact (ordConnected_Icc.inter ordConnected_Ioo).isPreconnected

/-- In a nontrivial second-countable irreducible Hausdorff continuum `X`, if
`ncHyperspace X 1 ∩ singletonsHyperspace X = nwcHyperspace X 1 ∩ singletonsHyperspace X`,
then `X` is a topological arc. -/
theorem caracterizacionarco [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [SecondCountableTopology X] [Nontrivial X] (hirr : IsIrreducibleContinuum X)
    (hEq : ncHyperspace X 1 ∩ singletonsHyperspace X =
      nwcHyperspace X 1 ∩ singletonsHyperspace X) : IsTopologicalArc X := by
  obtain ⟨a, b, hirr_ab⟩ := isIrreducibleContinuum_iff.mp hirr
  obtain ⟨p, q, hpq, hp_conn, hq_conn⟩ := exists_two_isConnected_compl (X := X)
  have hmem_nwc : ∀ x : X, IsConnected ({x}ᶜ : Set X) →
      ({x} : NonemptyCompacts X) ∈ nwcHyperspace X 1 := fun x hx_conn ↦ by
    have hmem : ({x} : NonemptyCompacts X) ∈ ncHyperspace X 1 ∩ singletonsHyperspace X :=
      ⟨singleton_mem_nc_of_isConnected_compl x hx_conn, mem_singletonsHyperspace_iff.mpr ⟨x, rfl⟩⟩
    exact (hEq ▸ hmem).1
  have hp_ab := eq_or_eq_of_singleton_mem_nwc_of_isIrreducibleBetween hirr_ab (hmem_nwc p hp_conn)
  have hq_ab := eq_or_eq_of_singleton_mem_nwc_of_isIrreducibleBetween hirr_ab (hmem_nwc q hq_conn)
  have hirr_pq : IsIrreducibleBetween X p q :=
    isIrreducibleBetween_of_two_mem hirr_ab hpq hp_ab hq_ab
  refine isTopologicalArc_of_forall_ne_not_isConnected_compl p q fun z hzp hzq hz_conn ↦ ?_
  rcases eq_or_eq_of_singleton_mem_nwc_of_isIrreducibleBetween hirr_pq (hmem_nwc z hz_conn) with
    rfl | rfl
  · exact hzp rfl
  · exact hzq rfl

/-- A nontrivial second-countable irreducible Hausdorff continuum `X` satisfies
`ncHyperspace X 1 = nwcHyperspace X 1` if and only if `X` is a topological arc. -/
theorem respuestaparcial1 [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [SecondCountableTopology X] [Nontrivial X] (hirr : IsIrreducibleContinuum X) :
    ncHyperspace X 1 = nwcHyperspace X 1 ↔ IsTopologicalArc X := by
  refine ⟨fun hEq ↦ caracterizacionarco hirr (by rw [hEq]), fun hArc ↦ ?_⟩
  obtain ⟨e⟩ := isTopologicalArc_iff.mp hArc
  have : LocallyConnectedSpace unitInterval := locallyConnectedSpace_unitInterval
  have : LocallyConnectedSpace X := e.isOpenEmbedding.locallyConnectedSpace
  refine Subset.antisymm ?_ ?_
  · rw [localyconnect (X := X)]
    exact ccHyperspace_subset_nwcHyperspace
  · rw [← nonCutHyperspace_nwc (X := X)]
    exact nonCutHyperspace_subset_ncHyperspace .nwc 1

end ArcCharacterizations

section CoincidenceOfNWCAndCC

variable {X : Type*} [TopologicalSpace X]

private lemma exists_open_closure_subset_compl [CompactSpace X] [T2Space X]
    {A : NonemptyCompacts X} {x : X} (hx : x ∈ (A : Set X)ᶜ) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ (A : Set X)ᶜ := by
  obtain ⟨V, U, hVo, hUo, hxV, hAU, hVU⟩ :=
    normal_separation isClosed_singleton A.isCompact.isClosed (disjoint_singleton_left.mpr hx)
  exact ⟨V, hVo, hxV rfl,
    (closure_minimal hVU.subset_compl_right hUo.isClosed_compl).trans
      (compl_subset_compl.mpr hAU)⟩

/-- Claim 1 for irreducible continua: if `X` is irreducible between `a` and `b` and
`A ∈ nwcHyperspace X 1`, then every connected component of `A` contains `a` or `b`. -/
theorem nwccc_claim1 [CompactSpace X] [ConnectedSpace X] [T2Space X] {a b : X}
    (hirr : IsIrreducibleBetween X a b) {A : NonemptyCompacts X} (hA : A ∈ nwcHyperspace X 1)
    {x : X} (hx : x ∈ (A : Set X)) :
    a ∈ connectedComponentIn (A : Set X) x ∨ b ∈ connectedComponentIn (A : Set X) x := by
  let B : NonemptyCompacts X :=
    ⟨⟨connectedComponentIn (A : Set X) x,
        (isContinuum_connectedComponentIn_of_isCompact_ic A.isCompact hx).isCompact⟩,
      ⟨x, mem_connectedComponentIn hx⟩⟩
  have hBA : (B : Set X) ⊆ (A : Set X) := connectedComponentIn_subset _ x
  have hsat : ∀ y ∈ (B : Set X), connectedComponentIn (A : Set X) y ⊆ (B : Set X) :=
    fun _ hy ↦ (connectedComponentIn_eq hy).symm.subset
  have hB_nwc : B ∈ nwcHyperspace X 1 := component_nwc hBA hsat hA
  by_contra! hnot
  have hBu : (B : Set X) ≠ univ := fun h ↦
    hnot.1 (show a ∈ (B : Set X) from h.symm ▸ mem_univ a)
  obtain ⟨D, hDc, hDB, haD, hbD⟩ :=
    exists_isContinuum_subset_of_nwc hB_nwc hBu hnot.1 hnot.2
  have hDu : D = univ := isIrreducibleBetween_iff.mp hirr D hDc haD hbD
  exact hDB (hDu.symm ▸ mem_univ x) (mem_connectedComponentIn hx)

/-- Claim 2 for irreducible continua: if `X` is an irreducible continuum and
`A ∈ nwcHyperspace X 1`, then `A` has at most two connected components. -/
theorem nwccc_claim2 [CompactSpace X] [ConnectedSpace X] [T2Space X] {a b : X}
    (hirr : IsIrreducibleBetween X a b) {A : NonemptyCompacts X} (hA : A ∈ nwcHyperspace X 1) :
    ENat.card (ConnectedComponents ↥(A : Set X)) ≤ 2 := by
  let ℱ : Set (Set X) := (fun x ↦ connectedComponentIn (A : Set X) x) '' (A : Set X)
  have hsUnion : ⋃₀ ℱ = (A : Set X) := Subset.antisymm
    (sUnion_subset <| by rintro _ ⟨x, -, rfl⟩; exact connectedComponentIn_subset _ x)
    fun x hx ↦ mem_sUnion.mpr ⟨_, mem_image_of_mem _ hx, mem_connectedComponentIn hx⟩
  rw [← hsUnion]
  refine enatCard_connectedComponents_sUnion_le (B := {a, b}) (finite_singleton b |>.insert a)
    ((ncard_insert_le a {b}).trans (by rw [ncard_singleton])) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨isConnected_connectedComponentIn_iff.mpr hx, ?_⟩
  rcases nwccc_claim1 hirr hA hx with ha | hb
  · exact ⟨a, ha, Or.inl rfl⟩
  · exact ⟨b, hb, Or.inr rfl⟩

private lemma cc_one_of_mem_of_isConnected_of_nwc [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {a b : X} (hirr : IsIrreducibleBetween X a b) {A : NonemptyCompacts X}
    (hA : A ∈ nwcHyperspace X 1) (hconn : IsConnected (A : Set X)) (haA : a ∈ (A : Set X)) :
    A ∈ ccHyperspace X 1 := by
  by_cases hbA : b ∈ (A : Set X)
  · have hAu : (A : Set X) = univ := isIrreducibleBetween_iff.mp hirr (A : Set X)
      ⟨A.nonempty, A.isCompact, hconn⟩ haA hbA
    exact mem_ccHyperspace_iff.mpr (Or.inl hAu)
  · have hAu : (A : Set X) ≠ univ := fun h ↦ hbA (h.symm ▸ mem_univ b)
    refine mem_ccHyperspace_iff.mpr (Or.inr
      ((isDegQ1_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mpr
        ⟨{b}, singleton_nonempty b, finite_singleton b, singleton_subset_iff.mpr hbA,
          (ncard_singleton b).le, fun x hx ↦ ?_⟩))
    obtain ⟨V, hVo, hxV, hVcl⟩ := exists_open_closure_subset_compl hx
    have hVc_ne : Vᶜ ≠ univ := fun h ↦ (h ▸ mem_univ x) hxV
    have hAVc : (A : Set X) ⊆ Vᶜ := fun z hzA hzV ↦ hVcl (subset_closure hzV) hzA
    let K : Set X := connectedComponentIn Vᶜ a
    have hKc : IsContinuum K :=
      isContinuum_connectedComponentIn_of_isCompact_ic hVo.isClosed_compl.isCompact (hAVc haA)
    obtain ⟨k, hkK, hkfr⟩ :=
      exists_mem_connectedComponentIn_inter_frontier hVo.isClosed_compl hVc_ne (hAVc haA)
    rw [frontier_compl] at hkfr
    have hkAc : k ∈ (A : Set X)ᶜ := hVcl (frontier_subset_closure hkfr)
    obtain ⟨D, hDc, hDA, hbD, hkD⟩ := exists_isContinuum_subset_of_nwc hA hAu hbA hkAc
    have hDu : K ∪ D = univ := isIrreducibleBetween_iff.mp hirr (K ∪ D)
      (isContinuum_union_ic hKc hDc ⟨k, hkK, hkD⟩)
      (Or.inl (mem_connectedComponentIn (hAVc haA))) (Or.inr hbD)
    have hVD : V ⊆ D := fun z hzV ↦
      (hDu.symm ▸ mem_univ z).resolve_left fun hzK ↦ (connectedComponentIn_subset Vᶜ a hzK) hzV
    exact ⟨D, hDc, hDA, interior_maximal hVD hVo hxV, ⟨b, rfl, hbD⟩⟩

/-- Claim 3 for irreducible continua: if `X` is irreducible between `a` and `b`,
`A ∈ nwcHyperspace X 1`, and `A` is connected, then `A ∈ ccHyperspace X 1`. -/
theorem nwccc_claim3 [CompactSpace X] [ConnectedSpace X] [T2Space X] {a b : X}
    (hirr : IsIrreducibleBetween X a b) {A : NonemptyCompacts X} (hA : A ∈ nwcHyperspace X 1)
    (hconn : IsConnected (A : Set X)) : A ∈ ccHyperspace X 1 := by
  obtain ⟨x₀, hx₀⟩ := A.nonempty
  rcases nwccc_claim1 hirr hA hx₀ with ha | hb
  · exact cc_one_of_mem_of_isConnected_of_nwc hirr hA hconn
      (connectedComponentIn_subset _ x₀ ha)
  · exact cc_one_of_mem_of_isConnected_of_nwc hirr.symm hA hconn
      (connectedComponentIn_subset _ x₀ hb)

private lemma endpoints_mem_of_not_isConnected_of_nwc [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {a b : X} (hirr : IsIrreducibleBetween X a b) {A : NonemptyCompacts X}
    (hA : A ∈ nwcHyperspace X 1) (hnc : ¬ IsConnected (A : Set X)) :
    a ∈ (A : Set X) ∧ b ∈ (A : Set X) := by
  have hmem : ∀ u v : X, IsIrreducibleBetween X u v → u ∈ (A : Set X) := by
    intro u v huv
    by_contra huA
    obtain ⟨y₀, hy₀⟩ := A.nonempty
    have hvA : v ∈ (A : Set X) := by
      rcases nwccc_claim1 huv hA hy₀ with hu | hv
      · exact (huA (connectedComponentIn_subset _ y₀ hu)).elim
      · exact connectedComponentIn_subset _ y₀ hv
    have hsub : (A : Set X) ⊆ connectedComponentIn (A : Set X) v := fun y hy ↦ by
      rcases nwccc_claim1 huv hA hy with hu | hv
      · exact (huA (connectedComponentIn_subset _ y hu)).elim
      · exact (connectedComponentIn_eq hv).symm ▸ mem_connectedComponentIn hy
    have hEq : (A : Set X) = connectedComponentIn (A : Set X) v :=
      Subset.antisymm hsub (connectedComponentIn_subset _ v)
    exact hnc (hEq ▸ isConnected_connectedComponentIn_iff.mpr hvA)
  exact ⟨hmem a b hirr, hmem b a hirr.symm⟩

/-- Claim 4 for irreducible continua: if `X` is irreducible between `a` and `b`,
`A ∈ nwcHyperspace X 1`, and `A` is not connected, then `A ∈ ccHyperspace X 1`. -/
theorem nwccc_claim4 [CompactSpace X] [ConnectedSpace X] [T2Space X] {a b : X}
    (hirr : IsIrreducibleBetween X a b) {A : NonemptyCompacts X} (hA : A ∈ nwcHyperspace X 1)
    (hnc : ¬ IsConnected (A : Set X)) : A ∈ ccHyperspace X 1 := by
  obtain ⟨haA, hbA⟩ := endpoints_mem_of_not_isConnected_of_nwc hirr hA hnc
  have hAu : (A : Set X) ≠ univ := fun h ↦ hnc (h.symm ▸ isConnected_univ)
  obtain ⟨p, hp⟩ := nonempty_compl.mpr hAu
  refine mem_ccHyperspace_iff.mpr (Or.inr
    ((isDegQ1_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mpr
      ⟨{p}, singleton_nonempty p, finite_singleton p, singleton_subset_iff.mpr hp,
        (ncard_singleton p).le, fun x hx ↦ ?_⟩))
  obtain ⟨V, hVo, hxV, hVcl⟩ := exists_open_closure_subset_compl hx
  have hVc_ne : Vᶜ ≠ univ := fun h ↦ (h ▸ mem_univ x) hxV
  have hAVc : (A : Set X) ⊆ Vᶜ := fun z hzA hzV ↦ hVcl (subset_closure hzV) hzA
  let KE : Set X := connectedComponentIn Vᶜ a
  let KF : Set X := connectedComponentIn Vᶜ b
  have hKEc : IsContinuum KE :=
    isContinuum_connectedComponentIn_of_isCompact_ic hVo.isClosed_compl.isCompact (hAVc haA)
  have hKFc : IsContinuum KF :=
    isContinuum_connectedComponentIn_of_isCompact_ic hVo.isClosed_compl.isCompact (hAVc hbA)
  obtain ⟨e, heK, hefr⟩ :=
    exists_mem_connectedComponentIn_inter_frontier hVo.isClosed_compl hVc_ne (hAVc haA)
  obtain ⟨f, hfK, hffr⟩ :=
    exists_mem_connectedComponentIn_inter_frontier hVo.isClosed_compl hVc_ne (hAVc hbA)
  rw [frontier_compl] at hefr hffr
  have heAc : e ∈ (A : Set X)ᶜ := hVcl (frontier_subset_closure hefr)
  have hfAc : f ∈ (A : Set X)ᶜ := hVcl (frontier_subset_closure hffr)
  obtain ⟨D, hDc, hDA, heD, hfD⟩ := exists_isContinuum_subset_of_nwc hA hAu heAc hfAc
  obtain ⟨Cpx, hCpxc, hCpxA, hpCpx, hxCpx⟩ := exists_isContinuum_subset_of_nwc hA hAu hp hx
  have hDKE : IsContinuum (D ∪ KE) := isContinuum_union_ic hDc hKEc ⟨e, heD, heK⟩
  have hDKEF : IsContinuum ((D ∪ KE) ∪ KF) := isContinuum_union_ic hDKE hKFc ⟨f, Or.inl hfD, hfK⟩
  have hcov : (D ∪ KE) ∪ KF = univ := isIrreducibleBetween_iff.mp hirr _ hDKEF
    (Or.inl (Or.inr (mem_connectedComponentIn (hAVc haA))))
    (Or.inr (mem_connectedComponentIn (hAVc hbA)))
  have hVD : V ⊆ D := fun z hzV ↦ by
    rcases (hcov.symm ▸ mem_univ z) with (hzD | hzKE) | hzKF
    · exact hzD
    · exact ((connectedComponentIn_subset Vᶜ a hzKE) hzV).elim
    · exact ((connectedComponentIn_subset Vᶜ b hzKF) hzV).elim
  exact ⟨Cpx ∪ D, isContinuum_union_ic hCpxc hDc ⟨x, hxCpx, hVD hxV⟩,
    union_subset hCpxA hDA, interior_mono subset_union_right (interior_maximal hVD hVo hxV),
    ⟨p, rfl, Or.inl hpCpx⟩⟩

/-- In any compact connected Hausdorff irreducible continuum `X`,
`nwcHyperspace X 1 = ccHyperspace X 1`. -/
theorem nwccc [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (hirr : IsIrreducibleContinuum X) : nwcHyperspace X 1 = ccHyperspace X 1 := by
  obtain ⟨a, b, hirr_ab⟩ := isIrreducibleContinuum_iff.mp hirr
  refine Subset.antisymm (fun A hA ↦ ?_) ccHyperspace_subset_nwcHyperspace
  by_cases hconn : IsConnected (A : Set X)
  · exact nwccc_claim3 hirr_ab hA hconn
  · exact nwccc_claim4 hirr_ab hA hconn

end CoincidenceOfNWCAndCC

section DecomposableIrreducibleAndLocalConnectivity

variable {X : Type*} [TopologicalSpace X]

/-- If `A` and `B` cover a compact nonempty Hausdorff space `X` with `A ≠ ⊤`, `B` a
subcontinuum, `C ∈ nbHyperspace X 1`, and `C` disjoint from `B`, then `C ∈ nwcHyperspace X 1`. -/
theorem ultimoteorema [CompactSpace X] [T2Space X] [Nonempty X] {C A B : NonemptyCompacts X}
    (hC : C ∈ nbHyperspace X 1) (hA_ne : A ≠ ⊤) (hB : B ∈ subcontinuaHyperspace X)
    (hAB : (A : Set X) ∪ (B : Set X) = univ) (hCB : Disjoint (C : Set X) (B : Set X)) :
    C ∈ nwcHyperspace X 1 := by
  have hAu : (A : Set X) ≠ univ := fun h ↦
    hA_ne (SetLike.coe_injective (h.trans NonemptyCompacts.coe_top.symm))
  have hAc_sub_B : (A : Set X)ᶜ ⊆ (B : Set X) := fun x hx ↦
    (hAB.symm ▸ mem_univ x).resolve_left hx
  have hBc_sub_Cc : (B : Set X) ⊆ (C : Set X)ᶜ := hCB.subset_compl_left
  obtain ⟨b₀, hb₀B⟩ := B.nonempty
  have hCu : (C : Set X) ≠ univ := fun h ↦ hBc_sub_Cc hb₀B (h.symm ▸ mem_univ b₀)
  have hCo : IsOpen (C : Set X)ᶜ := C.isCompact.isClosed.isOpen_compl
  obtain ⟨-, hQ3⟩ :=
    (isDegQ3_subtype_iff_of_isOpen hCo).mp ((mem_nbHyperspace_iff.mp hC).resolve_left hCu)
  refine mem_nwcHyperspace_iff.mpr (Or.inr (isDegQ2_subtype_iff.mpr
    ⟨{b₀}, singleton_nonempty b₀, finite_singleton b₀, singleton_subset_iff.mpr (hBc_sub_Cc hb₀B),
      (ncard_singleton b₀).le, fun p hp ↦ ?_⟩))
  obtain ⟨F, hFne, hFfin, -, hFcard, hpF, hF⟩ := hQ3 p hp
  obtain ⟨K, hKc, hKC, ⟨f, hfF, hfK⟩, ⟨k, hkK, hkAc⟩⟩ := hF (A : Set X)ᶜ
    A.isCompact.isClosed.isOpen_compl (nonempty_compl.mpr hAu) (hAc_sub_B.trans hBc_sub_Cc)
  obtain ⟨xF, hxF⟩ := Set.ncard_eq_one.mp (le_antisymm hFcard ((Set.ncard_pos hFfin).mpr hFne))
  have hp_eq_f : p = f := by
    have h1 : p = xF := mem_singleton_iff.mp (hxF ▸ hpF)
    have h2 : f = xF := mem_singleton_iff.mp (hxF ▸ hfF)
    exact h1.trans h2.symm
  exact ⟨K ∪ (B : Set X),
    isContinuum_union_ic hKc (mem_subcontinuaHyperspace_iff_isContinuum.mp hB)
      ⟨k, hkK, hAc_sub_B hkAc⟩,
    union_subset hKC hBc_sub_Cc, Or.inl (hp_eq_f ▸ hfK), ⟨b₀, rfl, Or.inr hb₀B⟩⟩

/-- If `C ∈ nbHyperspace X 1` is disjoint from `B` in a cover `A ∪ B = univ` with `A ≠ ⊤` and
`B ∈ subcontinuaHyperspace X` on an irreducible compact connected Hausdorff space `X`, then
`C ∈ ccHyperspace X 1`. -/
theorem cc_one_of_nb_one_of_union_subcontinua [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (hirr : IsIrreducibleContinuum X) {C A B : NonemptyCompacts X}
    (hC : C ∈ nbHyperspace X 1) (hA_ne : A ≠ ⊤) (hB : B ∈ subcontinuaHyperspace X)
    (hAB : (A : Set X) ∪ (B : Set X) = univ) (hCB : Disjoint (C : Set X) (B : Set X)) :
    C ∈ ccHyperspace X 1 :=
  nwccc hirr ▸ ultimoteorema hC hA_ne hB hAB hCB

/-- In a decomposable continuum `X` irreducible between `p` and `q`, if `{p} ∈ nbHyperspace X 1`,
then `{p} ∈ ccHyperspace X 1`. -/
theorem nbcc [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (hdec : IsDecomposableSpace X) {p q : X} (hirr : IsIrreducibleBetween X p q)
    (hp : ({p} : NonemptyCompacts X) ∈ nbHyperspace X 1) :
    ({p} : NonemptyCompacts X) ∈ ccHyperspace X 1 := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hA₀_ne, hB₀_ne, hA₀B₀⟩ := isDecomposableSpace_iff.mp hdec
  let A : NonemptyCompacts X := ⟨⟨A₀, hA₀.isCompact⟩, hA₀.nonempty⟩
  let B : NonemptyCompacts X := ⟨⟨B₀, hB₀.isCompact⟩, hB₀.nonempty⟩
  have hA_sub : A ∈ subcontinuaHyperspace X := mem_subcontinuaHyperspace_iff.mpr hA₀.isConnected
  have hB_sub : B ∈ subcontinuaHyperspace X := mem_subcontinuaHyperspace_iff.mpr hB₀.isConnected
  have hA_ne : A ≠ ⊤ := fun h ↦
    hA₀_ne ((congrArg SetLike.coe h).trans NonemptyCompacts.coe_top)
  have hB_ne : B ≠ ⊤ := fun h ↦
    hB₀_ne ((congrArg SetLike.coe h).trans NonemptyCompacts.coe_top)
  have hirrX : IsIrreducibleContinuum X := isIrreducibleContinuum_iff.mpr ⟨p, q, hirr⟩
  by_cases hpB : p ∈ B₀
  · have hpA : p ∉ A₀ := fun hpA ↦ by
      rcases (hA₀B₀.symm ▸ mem_univ q) with hqA | hqB
      · exact hA₀_ne (isIrreducibleBetween_iff.mp hirr A₀ hA₀ hpA hqA)
      · exact hB₀_ne (isIrreducibleBetween_iff.mp hirr B₀ hB₀ hpB hqB)
    exact cc_one_of_nb_one_of_union_subcontinua hirrX hp hB_ne hA_sub
      (union_comm B₀ A₀ ▸ hA₀B₀) (disjoint_singleton_left.mpr hpA)
  · exact cc_one_of_nb_one_of_union_subcontinua hirrX hp hA_ne hB_sub
      hA₀B₀ (disjoint_singleton_left.mpr hpB)

/-- Bobok–Pyrih–Vejnar characterization of local connectivity at an endpoint of irreducibility:
if `X` is irreducible between `p` and `q` and `{p} ∈ ccHyperspace X 1`, then `X` is locally
connected at `p`. -/
theorem isLocallyConnectedAt_of_singleton_mem_ccHyperspace_one_of_isIrreducibleBetween
    [CompactSpace X] [ConnectedSpace X] [T2Space X] {p q : X}
    (hirr : IsIrreducibleBetween X p q)
    (hp : ({p} : NonemptyCompacts X) ∈ ccHyperspace X 1) : IsLocallyConnectedAt X p := by
  by_cases hnt : Nontrivial X
  · have hpq : p ≠ q := hirr.ne
    have hpu : (({p} : NonemptyCompacts X) : Set X) ≠ univ := singleton_ne_univ_of_nontrivial_ic p
    rw [isLocallyConnectedAt_iff_open]
    intro U hUo hpU
    let U' : Set X := U \ {q}
    have hU'o : IsOpen U' := hUo.inter isClosed_singleton.isOpen_compl
    have hpU' : (({p} : NonemptyCompacts X) : Set X) ⊆ U' :=
      singleton_subset_iff.mpr ⟨hpU, hpq⟩
    obtain ⟨V, hVo, hpV, hVU', -, hVcard⟩ := lemacc.mp ⟨hp, hpu⟩ U' hU'o hpU'
    have hp_mem_V : p ∈ V := hpV rfl
    refine ⟨V, hVU'.trans sdiff_subset, hVo, hp_mem_V, ⟨p, hp_mem_V⟩, ?_⟩
    by_contra hnot_pre
    rw [isPreconnected_iff_subset_of_disjoint] at hnot_pre
    push Not at hnot_pre
    obtain ⟨u, v, huo, hvo, hVuv, hdisj_eq, hnot_u, hnot_v⟩ := hnot_pre
    let V₁ : Set X := V ∩ u
    let V₂ : Set X := V ∩ v
    have hV₁o : IsOpen V₁ := hVo.inter huo
    have hV₂o : IsOpen V₂ := hVo.inter hvo
    have hV₁ne : V₁.Nonempty := by
      obtain ⟨z, hzV, hzv⟩ := not_subset.mp hnot_v
      exact ⟨z, hzV, (hVuv hzV).resolve_right hzv⟩
    have hV₂ne : V₂.Nonempty := by
      obtain ⟨z, hzV, hzu⟩ := not_subset.mp hnot_u
      exact ⟨z, hzV, (hVuv hzV).resolve_left hzu⟩
    have hV₁₂_disj : Disjoint V₁ V₂ := disjoint_iff_inter_eq_empty.mpr <| by
      ext z
      simp only [V₁, V₂, mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hzV, hzu⟩, -, hzv⟩
      have hmem : z ∈ V ∩ (u ∩ v) := ⟨hzV, hzu, hzv⟩
      rw [hdisj_eq] at hmem
      exact hmem
    have hV₁₂_eq : V₁ ∪ V₂ = V :=
      Subset.antisymm (union_subset inter_subset_left inter_subset_left)
        fun z hzV ↦ (hVuv hzV).elim (fun hzu ↦ Or.inl ⟨hzV, hzu⟩) (fun hzv ↦ Or.inr ⟨hzV, hzv⟩)
    have hcontra : ∀ A B : Set X, IsOpen A → IsOpen B → Disjoint A B → B.Nonempty →
        A ∪ B = V → p ∈ A → False := by
      intro A B hAo hBo hAB hBne hABV hpA
      have hcard : ENat.card (ConnectedComponents ↥(Bᶜ : Set X)) ≤ 1 := by
        calc ENat.card (ConnectedComponents ↥(Bᶜ : Set X))
            ≤ ENat.card (ConnectedComponents ↥((B ∪ A)ᶜ : Set X)) :=
              enatCard_connectedComponents_compl_le_of_disjoint_isOpen hBo hAo hAB.symm hBne
          _ = ENat.card (ConnectedComponents ↥(Vᶜ : Set X)) := by rw [union_comm B A, hABV]
          _ ≤ 1 := by simpa only [Nat.cast_one] using hVcard
      have hBc_pre : IsPreconnected (Bᶜ : Set X) :=
        enatCard_connectedComponents_le_one_iff_isPreconnected.mp hcard
      have hpBc : p ∈ Bᶜ := fun hpB ↦ disjoint_left.mp hAB hpA hpB
      have hqBc : q ∈ Bᶜ := fun hqB ↦ (hVU' (hABV ▸ Or.inr hqB)).2 rfl
      have hBc_cont : IsContinuum (Bᶜ : Set X) :=
        ⟨⟨p, hpBc⟩, hBo.isClosed_compl.isCompact, ⟨p, hpBc⟩, hBc_pre⟩
      have hBc_univ : (Bᶜ : Set X) = univ :=
        isIrreducibleBetween_iff.mp hirr (Bᶜ) hBc_cont hpBc hqBc
      obtain ⟨b, hbB⟩ := hBne
      exact (hBc_univ.symm ▸ mem_univ b) hbB
    rcases hVuv hp_mem_V with hpu | hpv
    · exact hcontra V₁ V₂ hV₁o hV₂o hV₁₂_disj hV₂ne hV₁₂_eq ⟨hp_mem_V, hpu⟩
    · exact hcontra V₂ V₁ hV₂o hV₁o hV₁₂_disj.symm hV₁ne (union_comm V₂ V₁ ▸ hV₁₂_eq)
        ⟨hp_mem_V, hpv⟩
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    rw [isLocallyConnectedAt_iff]
    intro U hUn
    exact ⟨univ, fun x _ ↦ Subsingleton.elim x p ▸ mem_of_mem_nhds hUn,
      isOpen_univ, mem_univ p, isConnected_univ⟩

/-- In a decomposable continuum `X` irreducible between `p` and `q`, if `{p} ∈ nbHyperspace X 1`,
then `X` is locally connected at `p`. -/
theorem isLocallyConnectedAt_of_nb_one_of_isDecomposableSpace_of_isIrreducibleBetween
    [CompactSpace X] [ConnectedSpace X] [T2Space X] (hdec : IsDecomposableSpace X)
    {p q : X} (hirr : IsIrreducibleBetween X p q)
    (hp : ({p} : NonemptyCompacts X) ∈ nbHyperspace X 1) : IsLocallyConnectedAt X p :=
  isLocallyConnectedAt_of_singleton_mem_ccHyperspace_one_of_isIrreducibleBetween hirr
    (nbcc hdec hirr hp)

end DecomposableIrreducibleAndLocalConnectivity

end Papers.arxiv_2403_15595
