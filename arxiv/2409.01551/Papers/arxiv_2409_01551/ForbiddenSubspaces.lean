module

public import Papers.arxiv_2409_01551.Defs

/-!
# Forbidden Subspaces for $\omega$-Well-Filtered Spaces and Refined Completion Descriptions

This module formalizes Section 3 of Hualin Miao, Xiaodong Jia, Ao Shen, and Qingguo Li,
*$\omega$-well-filtered spaces, revisited* (`arXiv:2409.01551`), characterizing
$\omega$-well-filtered spaces via forbidden Skula-closed copies of $S_D$ and $S_1$, establishing
the $\boldsymbol{\Pi}^0_2$-subspace refinement for first-countable $T_0$ spaces, deriving the
resulting descriptions of $X^{\omega-w}$ and $X^s$, and analyzing the $D$-completion claim of
Corollary 3.7 (including a second-countable $T_0$ counterexample and its sharp inductive
characterization).

## Main declarations

- `Papers.arxiv_2409_01551.exists_isSkulaClosed_homeomorph_sD_or_sOne_of_isKFOmegaSet`: every
  non-principal closed $\mathrm{KF}_\omega$-subset of a $T_0$ space is the closure of a
  Skula-closed subspace homeomorphic to $S_D$ or $S_1$ (Lemma 3.2).
- `Papers.arxiv_2409_01551.IsOmegaWellFilteredSpace.of_isSkulaClosed`,
  `Papers.arxiv_2409_01551.IsOmegaWellFilteredSpace.of_homeomorph`,
  `Papers.arxiv_2409_01551.isOmegaWellFilteredSpace_iff_not_exists_isSkulaClosed_sD_or_sOne`:
  Skula-closed heredity and the forbidden-subspace characterization of $\omega$-well-filtered $T_0$
  spaces (Theorem 3.3).
- `Papers.arxiv_2409_01551.exists_isPi0Two_homeomorph_sD_or_sOne_of_isHDetermined_kfOmega`,
  `Papers.arxiv_2409_01551.isOmegaWellFilteredSpace_iff_not_exists_isPi0Two_sD_or_sOne`: the
  $\boldsymbol{\Pi}^0_2$-subspace refinement for non-principal closed $\mathrm{WD}_\omega$-subsets
  and the resulting forbidden $\boldsymbol{\Pi}^0_2$-subspace criterion in first-countable $T_0$
  spaces (Theorem 3.4).
- `Papers.arxiv_2409_01551.closed_isHDetermined_kfOmega_eq_union_of_firstCountable`,
  `Papers.arxiv_2409_01551.range_carrier_omegaWellFilterification_eq_union_of_firstCountable`:
  description of $X^{\omega-w}$ for first-countable $T_0$ spaces (Corollary 3.5).
- `Papers.arxiv_2409_01551.
    closed_isIrreducible_eq_closed_isHDetermined_kfOmega_of_secondCountable`,
  `Papers.arxiv_2409_01551.closed_isIrreducible_eq_union_of_secondCountable`,
  `Papers.arxiv_2409_01551.sobrificationHomeomorphOmegaWellFilterification`,
  `Papers.arxiv_2409_01551.wellFilterificationHomeomorphOmegaWellFilterification`: coincidence and
  description of $X^s$, $X^w$, and $X^{\omega-w}$ for second-countable $T_0$ spaces (Corollary 3.6).
- `Papers.arxiv_2409_01551.closed_tapered_superset`,
  `Papers.arxiv_2409_01551.DoubleColumnSpace`,
  `Papers.arxiv_2409_01551.corollary_3_7_counterexample`,
  `Papers.arxiv_2409_01551.closed_tapered_eq_sInter_natChain_closed`: the unconditional inclusion
  for $X^d$, the second-countable $T_0$ counterexample `DoubleColumnSpace` to the reverse inclusion
  of Corollary 3.7, and the sharp iterated countable-chain closure characterization of $X^d$.

## Source correspondence

- Lemma 3.2 (, `w-well-filtered-spaces,_revisited.tex`, lines 264–283):
  `exists_isSkulaClosed_homeomorph_sD_or_sOne_of_isKFOmegaSet`.
- Theorem 3.3 (`w-well-filtered-spaces,_revisited.tex`, lines 286–293):
  `IsOmegaWellFilteredSpace.of_isSkulaClosed`,
  `isOmegaWellFilteredSpace_iff_not_exists_isSkulaClosed_sD_or_sOne`.
- Theorem 3.4 (`w-well-filtered-spaces,_revisited.tex`, lines 297–317) and Introduction (line 104):
  `exists_isPi0Two_homeomorph_sD_or_sOne_of_isHDetermined_kfOmega`,
  `isOmegaWellFilteredSpace_iff_not_exists_isPi0Two_sD_or_sOne`.
- Corollary 3.5 (, `w-well-filtered-spaces,_revisited.tex`, lines 322–324):
  `closed_isHDetermined_kfOmega_eq_union_of_firstCountable`,
  `range_carrier_omegaWellFilterification_eq_union_of_firstCountable`.
- Corollary 3.6 (`w-well-filtered-spaces,_revisited.tex`, lines 327–329):
  `closed_isIrreducible_eq_closed_isHDetermined_kfOmega_of_secondCountable`,
  `closed_isIrreducible_eq_union_of_secondCountable`,
  `sobrificationHomeomorphOmegaWellFilterification`,
  `wellFilterificationHomeomorphOmegaWellFilterification`.
- Corollary 3.7 (`w-well-filtered-spaces,_revisited.tex`, lines 331–334):
  `closed_tapered_superset` (valid inclusion),
  `DoubleColumnSpace` and `corollary_3_7_counterexample`
  (counterexample to the reverse inclusion),
  `closed_tapered_eq_sInter_natChain_closed` (sharp repaired characterization).

## Formalization Notes

- Corollary 3.7 (`w-well-filtered-spaces,_revisited.tex`, lines 331–334, `arXiv:2409.01551`):
  The stated equality
  $X^d = \{\downarrow_X x \mid x \in X\} \cup \{A \in \Gamma(X) \mid A = \cl_X(B), B \cong S_D\}$
  for second-countable $T_0$ spaces holds in the inclusion `⊇` (`closed_tapered_superset`), but
  the reverse inclusion `⊆` fails in general. In the countable second-countable $T_0$ space
  `DoubleColumnSpace` (columns $\{k\} \times \mathbb{N}$ of copies of $S_D$ with
  $\overline{\{k\} \times \mathbb{N}} = \{0, \dots, k\} \times \mathbb{N}$ and no cross-column
  specialization relations), `Set.univ` is closed and tapered (being the directed supremum in
  $X^d$ of the ascending chain of closures $\overline{\{k\} \times \mathbb{N}}$), yet is neither
  a point closure nor the closure of any subspace homeomorphic to $S_D$
  (`corollary_3_7_counterexample`). The sharp description is that the closed tapered subsets of a
  second-countable $T_0$ space form the smallest collection of closed subsets containing all point
  closures and closed under closures of unions of ascending $\mathbb{N}$-chains
  (`closed_tapered_eq_sInter_natChain_closed`).
-/

@[expose] public section

open Filter Function Order Set Topology TopologicalSpace
open scoped Papers.arxiv_2409_01551

universe u

namespace Papers.arxiv_2409_01551

/-! ### 1. Shared Helper Lemmas -/

section Helpers

private lemma isLocallyClosed_singleton_of_finite_closure_sdiff {Y : Type*} [TopologicalSpace Y]
    [T0Space Y] {y : Y} (hfin : (closure ({y} : Set Y) \ {y}).Finite) :
    IsLocallyClosed ({y} : Set Y) := by
  rw [isLocallyClosed_iff_isOpen_coborder, coborder, isOpen_compl_iff]
  let S : Set Y := closure ({y} : Set Y) \ {y}
  have hSeq : S = ⋃ z ∈ S, closure ({z} : Set Y) := by
    refine Subset.antisymm (fun z hz ↦ mem_biUnion hz (subset_closure (mem_singleton z))) ?_
    refine iUnion₂_subset fun z hz w hw ↦ ⟨?_, ?_⟩
    · exact closure_minimal (singleton_subset_iff.mpr hz.1) isClosed_closure hw
    · intro hwy
      rw [hwy] at hw
      have hsp1 : y ⤳ z := specializes_iff_mem_closure.mpr hz.1
      have hsp2 : z ⤳ y := specializes_iff_mem_closure.mpr hw
      exact hz.2 (hsp2.antisymm hsp1).eq
  rw [show closure ({y} : Set Y) \ {y} = S from rfl, hSeq]
  exact hfin.isClosed_biUnion fun _ _ ↦ isClosed_closure

private lemma exists_subset_of_isIrreducible_subset_finset_biUnion_isClosed {X ι : Type*}
    [TopologicalSpace X] {A : Set X} (hA : IsIrreducible A) {s : Finset ι} {F : ι → Set X}
    (hF : ∀ i ∈ s, IsClosed (F i)) (hsub : A ⊆ ⋃ i ∈ s, F i) :
    ∃ i ∈ s, A ⊆ F i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, haA⟩ := hA.nonempty
    have ha : a ∈ (∅ : Set X) := by simpa using hsub haA
    exact False.elim ha
  | insert a s has ih =>
    have hFa : IsClosed (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : IsClosed (⋃ i ∈ s, F i) :=
      s.finite_toSet.isClosed_biUnion fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hsub' : A ⊆ F a ∪ ⋃ i ∈ s, F i := by
      simpa [Finset.set_biUnion_insert] using hsub
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hA.isPreirreducible
      (F a) (⋃ i ∈ s, F i) hFa hFs hsub' with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, his, hiA⟩ := ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) h2
      exact ⟨i, Finset.mem_insert_of_mem his, hiA⟩

private lemma infinite_of_closure_eq_nonprincipal {X : Type*} [TopologicalSpace X]
    {A H : Set X} (hAcl : IsClosed A) (hAirr : IsIrreducible A) (hHA : H ⊆ A)
    (hHcl : closure H = A) (hAnot : ∀ x : X, A ≠ closure ({x} : Set X)) :
    H.Infinite := by
  intro hHfin
  have hsub : A ⊆ ⋃ y ∈ hHfin.toFinset, closure ({y} : Set X) := by
    rw [← hHcl]
    exact closure_minimal
      (fun z hzH ↦ mem_biUnion (hHfin.mem_toFinset.mpr hzH) (subset_closure (mem_singleton z)))
      (hHfin.toFinset.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)
  obtain ⟨y, hyfin, hyA⟩ := exists_subset_of_isIrreducible_subset_finset_biUnion_isClosed
    hAirr (fun _ _ ↦ isClosed_closure) hsub
  have hyH : y ∈ H := hHfin.mem_toFinset.mp hyfin
  have hcl_sub : closure ({y} : Set X) ⊆ A :=
    closure_minimal (singleton_subset_iff.mpr (hHA hyH)) hAcl
  exact hAnot y (Subset.antisymm hyA hcl_sub)

private def homeomorphSubtypeImageVal {X : Type*} [TopologicalSpace X] {H : Set X}
    (B₀ : Set H) : B₀ ≃ₜ ((Subtype.val : H → X) '' B₀) where
  toFun z := ⟨z.1.1, z.1, z.2, rfl⟩
  invFun w := ⟨⟨w.1, by obtain ⟨y, _, hyw⟩ := w.2; exact hyw ▸ y.2⟩, by
    obtain ⟨y, hyB, hyw⟩ := w.2
    have hEq : y = ⟨w.1, by obtain ⟨y', _, hyw'⟩ := w.2; exact hyw' ▸ y'.2⟩ :=
      Subtype.ext hyw
    exact hEq ▸ hyB⟩
  left_inv z := by ext; rfl
  right_inv w := by ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma isSkulaClosed_of_finite {X : Type*} [TopologicalSpace X] [T0Space X]
    {F : Set X} (hF : F.Finite) : IsSkulaClosed F := by
  have hsing : ∀ y ∈ F, @IsClosed X (skulaTopology X) ({y} : Set X) :=
    fun y _ ↦ isSkulaClosed_singleton y
  have hF_eq : F = ⋃ y ∈ F, ({y} : Set X) := (biUnion_of_singleton F).symm
  rw [hF_eq, isSkulaClosed_iff]
  let _ : TopologicalSpace X := skulaTopology X
  exact hF.isClosed_biUnion hsing

private lemma isKFOmegaSet_of_homeomorph_sD {X : Type*} [TopologicalSpace X] {B : Set X}
    (e : B ≃ₜ SD) : IsKFOmegaSet B := by
  have himg : (Subtype.val ∘ e.symm) '' (Set.univ : Set SD) = B := by
    rw [image_comp, image_univ, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  rw [← himg]
  exact isKFOmegaSet_univ_sD.image (continuous_subtype_val.comp e.symm.continuous)

private lemma isKFOmegaSet_of_homeomorph_sOne {X : Type*} [TopologicalSpace X] {B : Set X}
    (e : B ≃ₜ SOne) : IsKFOmegaSet B := by
  have himg : (Subtype.val ∘ e.symm) '' (Set.univ : Set SOne) = B := by
    rw [image_comp, image_univ, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  rw [← himg]
  exact isKFOmegaSet_univ_sOne.image (continuous_subtype_val.comp e.symm.continuous)

private lemma isDirectedSet_univ_sD : IsDirectedSet (Set.univ : Set SD) := by
  refine ⟨⟨Topology.WithScott.toScott 0, mem_univ _⟩, fun x _ y _ ↦ ?_⟩
  let nx : ℕ := Topology.WithScott.ofScott x
  let ny : ℕ := Topology.WithScott.ofScott y
  let z : SD := Topology.WithScott.toScott (max nx ny)
  have hzx : z ⤳ x := by
    rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
    exact le_max_left nx ny
  have hzy : z ⤳ y := by
    rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
    exact le_max_right nx ny
  exact ⟨z, mem_univ _, hzx, hzy⟩

private lemma isDirectedSet_of_homeomorph_sD {X : Type*} [TopologicalSpace X] {B : Set X}
    (e : B ≃ₜ SD) : IsDirectedSet B := by
  have himg : (Subtype.val ∘ e.symm) '' (Set.univ : Set SD) = B := by
    rw [image_comp, image_univ, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  rw [← himg]
  exact isDirectedSet_univ_sD.image (continuous_subtype_val.comp e.symm.continuous)

private lemma isPreirreducible_inter_biInter_open_nonempty {X ι : Type*} [TopologicalSpace X]
    {H U : Set X} (hH : IsIrreducible H) (hU : IsOpen U) (hUH : (U ∩ H).Nonempty)
    {s : Finset ι} {W : ι → Set X} (hWopen : ∀ i ∈ s, IsOpen (W i))
    (hWH : ∀ i ∈ s, (W i ∩ H).Nonempty) :
    ((U ∩ ⋂ i ∈ s, W i) ∩ H).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hUH
  | insert a s has ih =>
    have hprev_open : IsOpen (U ∩ ⋂ i ∈ s, W i) :=
      hU.inter (isOpen_biInter_finset fun i hi ↦ hWopen i (Finset.mem_insert_of_mem hi))
    have hprev_ne : (H ∩ (U ∩ ⋂ i ∈ s, W i)).Nonempty := by
      rw [Set.inter_comm]
      exact ih (fun i hi ↦ hWopen i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hWH i (Finset.mem_insert_of_mem hi))
    have ha_ne : (H ∩ W a).Nonempty := by
      rw [Set.inter_comm]
      exact hWH a (Finset.mem_insert_self a s)
    obtain ⟨z, hzH, hzprev, hza⟩ := hH.isPreirreducible _ _ hprev_open
      (hWopen a (Finset.mem_insert_self a s)) hprev_ne ha_ne
    refine ⟨z, ⟨hzprev.1, mem_iInter₂.mpr fun i hi ↦ ?_⟩, hzH⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hza
    · exact mem_iInter₂.mp hzprev.2 i his

private lemma td_of_inf_closure_eq_nonprincipal {X : Type*} [TopologicalSpace X] [T0Space X]
    {A H S : Set X} (hAcl : IsClosed A) (hHA : H ⊆ A) (hSH : S ⊆ H)
    (hAnot : ∀ x : X, A ≠ closure ({x} : Set X))
    (hcl_of_inf : ∀ {E : Set X}, E ⊆ H → E.Infinite → closure E = A) :
    ∀ y : S, IsLocallyClosed ({y} : Set S) := fun y ↦ by
  refine isLocallyClosed_singleton_of_finite_closure_sdiff ?_
  by_contra hinf
  have hinf' : (closure ({y} : Set S) \ {y}).Infinite := hinf
  let E : Set X := Subtype.val '' (closure ({y} : Set S) \ {y})
  have hEsub : E ⊆ closure ({y.1} : Set X) := by
    rintro _ ⟨z, hz, rfl⟩
    have himg : Subtype.val '' closure ({y} : Set S) ⊆ closure ({y.1} : Set X) := by
      simpa using image_closure_subset_closure_image
        (f := (Subtype.val : S → X)) continuous_subtype_val (s := ({y} : Set S))
    exact himg ⟨z, hz.1, rfl⟩
  exact hAnot y.1 (Subset.antisymm
    (hcl_of_inf ((Subtype.coe_image_subset S _).trans hSH)
      (hinf'.image Subtype.val_injective.injOn) ▸ closure_minimal hEsub isClosed_closure)
    (closure_minimal (singleton_subset_iff.mpr (hHA (hSH y.2))) hAcl))

end Helpers

/-! ### 2. Forbidden Skula-Closed Subspaces (Lemma 3.2 and Theorem 3.3) -/

section ForbiddenSkulaClosed

/-- In a $T_0$ space $X$, every closed $\mathrm{KF}_\omega$-subset $A$ that is not the closure of
a singleton is the closure of a Skula-closed subspace $B \subseteq X$ homeomorphic to `SD` or
`SOne`. -/
theorem exists_isSkulaClosed_homeomorph_sD_or_sOne_of_isKFOmegaSet {X : Type*} [TopologicalSpace X]
    [T0Space X] {A : Set X} (hAcl : IsClosed A) (hAKF : IsKFOmegaSet A)
    (hAnot : ∀ x : X, A ≠ closure ({x} : Set X)) :
    ∃ B : Set X, IsSkulaClosed B ∧
      (Nonempty (B ≃ₜ SD) ∨ Nonempty (B ≃ₜ SOne)) ∧ closure B = A := by
  obtain ⟨_, K, hKant, hKsat, hAmin⟩ := isKFOmegaSet_iff_exists_antitone.mp hAKF
  rw [hAcl.closure_eq] at hAmin
  choose x hxA hxK using fun n : ℕ ↦ hAmin.prop.2 (K n) (mem_range_self n)
  let H : Set X := Set.range x
  have hHA : H ⊆ A := by rintro _ ⟨n, rfl⟩; exact hxA n
  have hHhit : closure H ∈ hitCloseds (Set.range K) := by
    refine ⟨isClosed_closure, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨x n, subset_closure ⟨n, rfl⟩, hxK n⟩
  have hHcl : closure H = A := hAmin.eq_of_subset hHhit (closure_minimal hHA hAcl)
  have hHinf : H.Infinite :=
    infinite_of_closure_eq_nonprincipal hAcl hAKF.isIrreducible hHA hHcl hAnot
  have hcl_of_inf : ∀ {E : Set X}, E ⊆ H → E.Infinite → closure E = A := fun {E} hEH hEinf ↦ by
    have hEhit : closure E ∈ hitCloseds (Set.range K) := by
      refine ⟨isClosed_closure, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hFfin : (x '' Set.Iio n).Finite := (finite_lt_nat n).image x
      obtain ⟨y, hyE, hyNot⟩ := (hEinf.sdiff hFfin).nonempty
      obtain ⟨m, rfl⟩ := hEH hyE
      have hnm : n ≤ m := Nat.le_of_not_lt fun hlt ↦ hyNot ⟨m, hlt, rfl⟩
      exact ⟨x m, subset_closure hyE, hKant hnm (hxK m)⟩
    exact hAmin.eq_of_subset hEhit (closure_minimal (hEH.trans hHA) hAcl)
  have hcof : ∀ U : Set X, IsOpen U → (U ∩ H).Nonempty → (H \ U).Finite := by
    intro U hU ⟨z, hzU, hzH⟩
    by_contra hinf
    have hcl_diff : closure (H \ U) = A := hcl_of_inf sdiff_subset hinf
    have hsub : closure (H \ U) ⊆ A ∩ Uᶜ :=
      closure_minimal (fun w hw ↦ ⟨hHA hw.1, hw.2⟩) (hAcl.inter hU.isClosed_compl)
    rw [hcl_diff] at hsub
    exact (hsub (hHA hzH)).2 hzU
  have hcof_sub : ∀ V : Set H, IsOpen V → V.Nonempty → Vᶜ.Finite := by
    intro V hV ⟨y, hyV⟩
    rw [isOpen_induced_iff] at hV
    obtain ⟨U, hU, rfl⟩ := hV
    have hUfin : (H \ U).Finite := hcof U hU ⟨y.1, hyV, y.2⟩
    refine (hUfin.preimage Subtype.val_injective.injOn).subset fun z hz ↦ ⟨z.2, hz⟩
  have hTD : ∀ y : H, IsLocallyClosed ({y} : Set H) :=
    td_of_inf_closure_eq_nonprincipal hAcl hHA Subset.rfl hAnot hcl_of_inf
  have hcnt : Countable H := (countable_range x).to_subtype
  have hinfH : Infinite H := Set.infinite_coe_iff.mpr hHinf
  obtain ⟨B₀, hB₀pi, hB₀hom⟩ := exists_pi0Two_homeomorph_cofinite_or_withScott hTD hcof_sub
  let B : Set X := Subtype.val '' B₀
  have hBhom : Nonempty (B ≃ₜ SD) ∨ Nonempty (B ≃ₜ SOne) := by
    rcases hB₀hom with h | h
    · obtain ⟨e⟩ := h
      exact Or.inr ⟨(homeomorphSubtypeImageVal B₀).symm.trans e⟩
    · obtain ⟨e⟩ := h
      exact Or.inl ⟨(homeomorphSubtypeImageVal B₀).symm.trans e⟩
  have hBinf : B.Infinite := by
    rcases hBhom with h | h
    · obtain ⟨e⟩ := h
      exact Set.infinite_coe_iff.mp ((Equiv.infinite_iff e.toEquiv).mpr infinite_withScott_nat)
    · obtain ⟨e⟩ := h
      exact Set.infinite_coe_iff.mp ((Equiv.infinite_iff e.toEquiv).mpr infinite_cofinite_nat)
  have hBcl : closure B = A := hcl_of_inf (Subtype.coe_image_subset H B₀) hBinf
  have hH_skula : IsSkulaClosed H := by
    let Hn : ℕ → Set X := fun n ↦ (x '' {i : ℕ | i ≤ n}) ∪ (⋂ i ≤ n, K i)
    have hHn_skula : ∀ n : ℕ, IsSkulaClosed (Hn n) := fun n ↦
      (isSkulaClosed_of_finite ((finite_le_nat n).image x)).union
        (isSkulaClosed_iInter fun i ↦ isSkulaClosed_iInter fun _ ↦
          isSkulaClosed_of_stableUnderGeneralization (hKsat i).stableUnderGeneralization)
    have hHeq : H = (⋂ n : ℕ, Hn n) ∩ A := by
      refine Subset.antisymm
        (fun y hyH ↦ ⟨mem_iInter.mpr fun n ↦ ?_, hHA hyH⟩) fun y ⟨hyI, hyA⟩ ↦ ?_
      · obtain ⟨m, rfl⟩ := hyH
        by_cases hmn : m ≤ n
        · exact Or.inl ⟨m, hmn, rfl⟩
        · exact Or.inr (mem_iInter₂.mpr fun i hi ↦ hKant (hi.trans (Nat.le_of_not_ge hmn)) (hxK m))
      · by_contra hyNot
        have hyK : ∀ n : ℕ, y ∈ K n := fun n ↦ by
          rcases mem_iInter.mp hyI n with ⟨i, _, rfl⟩ | hyKn
          · exact False.elim (hyNot ⟨i, rfl⟩)
          · exact mem_iInter₂.mp hyKn n le_rfl
        have hyhit : closure ({y} : Set X) ∈ hitCloseds (Set.range K) := by
          refine ⟨isClosed_closure, ?_⟩
          rintro _ ⟨n, rfl⟩
          exact ⟨y, subset_closure (mem_singleton y), hyK n⟩
        have hyeq : closure ({y} : Set X) = A :=
          hAmin.eq_of_subset hyhit (closure_minimal (singleton_subset_iff.mpr hyA) hAcl)
        exact hAnot y hyeq.symm
    rw [hHeq]
    exact (isSkulaClosed_iInter hHn_skula).inter (isSkulaClosed_of_isClosed hAcl)
  exact ⟨B, hH_skula.image_val hB₀pi.isSkulaClosed, hBhom, hBcl⟩

/-- Every Skula-closed subspace of an $\omega$-well-filtered space is $\omega$-well-filtered. -/
theorem IsOmegaWellFilteredSpace.of_isSkulaClosed {X : Type*} [TopologicalSpace X]
    [IsOmegaWellFilteredSpace X] {Y : Set X} (hY : IsSkulaClosed Y) :
    IsOmegaWellFilteredSpace Y := by
  rw [isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet]
  intro A hA
  obtain ⟨a, ha⟩ := (isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet.mp ‹_›)
    (hA.image continuous_subtype_val)
  have haY : a ∈ Y := by
    rw [← skulaClosure_eq_self_iff.mpr hY, mem_skulaClosure_iff]
    intro U hU haU
    have ha_cl : a ∈ closure (Subtype.val '' A) := ha.def ▸ subset_closure (mem_singleton a)
    obtain ⟨z, hzU, hzA⟩ := mem_closure_iff.mp ha_cl U hU haU
    have hz_cl : z ∈ closure ({a} : Set X) := ha.def ▸ subset_closure hzA
    exact ⟨z, ⟨hzU, hz_cl⟩, Subtype.coe_image_subset Y A hzA⟩
  refine ⟨⟨a, haY⟩, ?_⟩
  rw [isGenericPoint_def, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton, ha.def]

/-- Homeomorphisms preserve $\omega$-well-filteredness. -/
theorem IsOmegaWellFilteredSpace.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IsOmegaWellFilteredSpace X] (e : X ≃ₜ Y) :
    IsOmegaWellFilteredSpace Y := by
  rw [isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet]
  intro A hA
  obtain ⟨x, hx⟩ := (isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet.mp ‹_›)
    (hA.image e.symm.continuous)
  refine ⟨e x, ?_⟩
  have himg := hx.image e.continuous
  rw [closure_image_closure e.continuous, ← image_comp] at himg
  have hcomp : (e ∘ e.symm) '' A = A := by ext y; simp
  simpa [hcomp] using himg

/-- **Forbidden-subspace characterization of $\omega$-well-filtered spaces**: a $T_0$ space $X$ is
$\omega$-well-filtered if and only if it contains no Skula-closed subspace homeomorphic to `SD`
or `SOne`. -/
theorem isOmegaWellFilteredSpace_iff_not_exists_isSkulaClosed_sD_or_sOne {X : Type*}
    [TopologicalSpace X] [T0Space X] :
    IsOmegaWellFilteredSpace X ↔
      ¬ ∃ B : Set X, IsSkulaClosed B ∧ (Nonempty (B ≃ₜ SD) ∨ Nonempty (B ≃ₜ SOne)) := by
  constructor
  · intro hOWF ⟨B, hBsk, hBhom⟩
    have hBOWF : IsOmegaWellFilteredSpace B := IsOmegaWellFilteredSpace.of_isSkulaClosed hBsk
    rcases hBhom with h | h
    · obtain ⟨e⟩ := h
      exact not_isOmegaWellFilteredSpace_sD (IsOmegaWellFilteredSpace.of_homeomorph e)
    · obtain ⟨e⟩ := h
      exact not_isOmegaWellFilteredSpace_sOne (IsOmegaWellFilteredSpace.of_homeomorph e)
  · intro hno
    rw [isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet]
    intro A hA
    by_contra hnot
    push Not at hnot
    have hAnot : ∀ x : X, closure A ≠ closure ({x} : Set X) := fun x heq ↦
      hnot x (isGenericPoint_def.mpr heq.symm)
    obtain ⟨B, hBsk, hBhom, _⟩ :=
      exists_isSkulaClosed_homeomorph_sD_or_sOne_of_isKFOmegaSet isClosed_closure hA.closure hAnot
    exact hno ⟨B, hBsk, hBhom⟩

end ForbiddenSkulaClosed

/-! ### 3. First-Countable $\boldsymbol{\Pi}^0_2$-Refinement and Completion Descriptions -/

section FirstCountableRefinement

private lemma exists_dense_seq_of_isHDetermined_kfOmega {X : Type u} [TopologicalSpace X]
    [T0Space X] [FirstCountableTopology X] {A : Set X} (hAcl : IsClosed A)
    (hAdet : SubsetSelection.kfOmega.IsHDetermined A) :
    ∃ a : ℕ → X, (∀ n, a n ∈ A) ∧ closure (Set.range a) = A ∧
      ∀ {E : Set X}, E ⊆ Set.range a → E.Infinite → closure E = A := by
  let Aobj : omegaWellFilterification X := ⟨A, hAcl, hAdet⟩
  have hfirst : FirstCountableTopology (omegaWellFilterification X) :=
    SubsetSelection.Completion.firstCountableTopology_kfOmega
  obtain ⟨𝒰, h𝒰prop, h𝒰bas⟩ := (nhds_basis_opens Aobj).exists_antitone_subbasis
  have h𝒰hit : ∀ n : ℕ, ∃ a ∈ A, omegaWellFilterificationUnit a ∈ 𝒰 n := fun n ↦ by
    have hA_mem : Aobj ∈ closure (omegaWellFilterificationUnit '' A) := by
      rw [SubsetSelection.Completion.closure_image_unit_carrier
        SubsetSelection.isIrreducible_kfOmega Aobj]
      exact subset_closure (mem_singleton Aobj)
    obtain ⟨_, hUmem, a, haA, rfl⟩ :=
      mem_closure_iff.mp hA_mem (𝒰 n) (h𝒰prop n).2 (h𝒰prop n).1
    exact ⟨a, haA, hUmem⟩
  choose a haA ha𝒰 using h𝒰hit
  have hHA : Set.range a ⊆ A := by rintro _ ⟨n, rfl⟩; exact haA n
  refine ⟨a, haA, ?_, fun {E} hEH hEinf ↦ ?_⟩
  · refine Subset.antisymm (closure_minimal hHA hAcl) fun z hzA ↦ mem_closure_iff.mpr ?_
    intro U hU hzU
    obtain ⟨N, -, hNU⟩ := h𝒰bas.toHasBasis.mem_iff.mp
      ((SubsetSelection.Completion.isOpen_diamond hU).mem_nhds
        (⟨z, hzA, hzU⟩ : Aobj ∈ SubsetSelection.Completion.diamond SubsetSelection.kfOmega U))
    have haN_U : a N ∈ U := by
      rw [← SubsetSelection.Completion.preimage_unit_diamond (H := SubsetSelection.kfOmega) hU]
      exact hNU (ha𝒰 N)
    exact ⟨a N, haN_U, N, rfl⟩
  · refine Subset.antisymm (closure_minimal (hEH.trans hHA) hAcl) fun z hzA ↦
      mem_closure_iff.mpr ?_
    intro U hU hzU
    obtain ⟨N, -, hNU⟩ := h𝒰bas.toHasBasis.mem_iff.mp
      ((SubsetSelection.Completion.isOpen_diamond hU).mem_nhds
        (⟨z, hzA, hzU⟩ : Aobj ∈ SubsetSelection.Completion.diamond SubsetSelection.kfOmega U))
    obtain ⟨y, hyE, hyNot⟩ := (hEinf.sdiff ((finite_lt_nat N).image a)).nonempty
    obtain ⟨m, rfl⟩ := hEH hyE
    have hNm : N ≤ m := Nat.le_of_not_lt fun hlt ↦ hyNot ⟨m, hlt, rfl⟩
    have ham_U : a m ∈ U := by
      rw [← SubsetSelection.Completion.preimage_unit_diamond (H := SubsetSelection.kfOmega) hU]
      exact hNU (h𝒰bas.antitone hNm (ha𝒰 m))
    exact ⟨a m, ham_U, hyE⟩

private lemma exists_pi0Two_cofinite_seq_of_dense_irreducible {X : Type*} [TopologicalSpace X]
    [T0Space X] [FirstCountableTopology X] {A H : Set X} (hAcl : IsClosed A)
    (hAirr : IsIrreducible A) (hHA : H ⊆ A) (hHcl : closure H = A)
    (hAnot : ∀ x : X, A ≠ closure ({x} : Set X))
    (hcl_of_inf : ∀ {E : Set X}, E ⊆ H → E.Infinite → closure E = A) :
    ∃ x : ℕ → X, Function.Injective x ∧ Set.range x ⊆ H ∧ IsPi0Two (Set.range x) ∧
      ∀ O : Set X, IsOpen O → (O ∩ Set.range x).Nonempty → (Set.range x \ O).Finite := by
  classical
  have hHirr : IsIrreducible H := isIrreducible_iff_closure.mp (hHcl ▸ hAirr)
  obtain ⟨a₀, ha₀H⟩ := hHirr.nonempty
  choose W hWprop hWbas using fun y : X ↦ (nhds_basis_opens y).exists_antitone_subbasis
  let State (n : ℕ) :=
    {p : (Fin (n + 1) → X) × Set X //
      (∀ i, p.1 i ∈ H) ∧ IsOpen p.2 ∧ (p.2 ∩ H).Nonempty ∧ p.1 (Fin.last n) ∈ p.2}
  have hstep : ∀ (n : ℕ) (st : State n),
      {st' : State (n + 1) //
        (∀ i : Fin (n + 1), st'.1.1 i.castSucc = st.1.1 i) ∧
        st'.1.2 ⊆ st.1.2 ∧
        (∀ i : Fin (n + 1), st'.1.1 (Fin.last (n + 1)) ∉ closure ({st.1.1 i} : Set X)) ∧
        (∀ i : Fin (n + 1), st'.1.2 ⊆ W (st.1.1 i) (n + 1))} := fun n st ↦ by
    let pts := st.1.1
    let Vn := st.1.2
    let hptsH := st.2.1
    let hVnOpen := st.2.2.1
    let hVnH := st.2.2.2.1
    let Un1 : Set X := Vn \ ⋃ i : Fin (n + 1), closure ({pts i} : Set X)
    have hUn1_open : IsOpen Un1 :=
      hVnOpen.sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    have hUn1_ne : (Un1 ∩ H).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hVnH_sub : Vn ∩ H ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))),
          closure ({pts i} : Set X) := by
        intro z ⟨hzV, hzH⟩
        by_contra hnot
        have hnot' : z ∉ ⋃ i : Fin (n + 1), closure ({pts i} : Set X) := by simpa using hnot
        exact Set.notMem_empty z (hempty ▸ ⟨⟨hzV, hnot'⟩, hzH⟩)
      have hcl_VnH : A ⊆ closure (Vn ∩ H) := by
        rw [← hHcl]
        refine closure_minimal (fun z hzH ↦ mem_closure_iff.mpr fun O hO hzO ↦ ?_) isClosed_closure
        have hVnH' : (H ∩ Vn).Nonempty := by rwa [Set.inter_comm]
        obtain ⟨w, hwH, hwV, hwO⟩ :=
          hHirr.isPreirreducible Vn O hVnOpen hO hVnH' ⟨z, hzH, hzO⟩
        exact ⟨w, hwO, hwV, hwH⟩
      obtain ⟨i, -, hiA⟩ := exists_subset_of_isIrreducible_subset_finset_biUnion_isClosed hAirr
        (fun _ _ ↦ isClosed_closure) (hcl_VnH.trans (closure_minimal hVnH_sub
          (Finset.univ.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)))
      exact hAnot (pts i) (Subset.antisymm hiA
        (closure_minimal (singleton_subset_iff.mpr (hHA (hptsH i))) hAcl))
    let Vn1 : Set X := Un1 ∩ ⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))), W (pts i) (n + 1)
    have hVn1_open : IsOpen Vn1 :=
      hUn1_open.inter (isOpen_biInter_finset fun i _ ↦ (hWprop (pts i) (n + 1)).2)
    have hVn1_ne : (Vn1 ∩ H).Nonempty :=
      isPreirreducible_inter_biInter_open_nonempty hHirr hUn1_open hUn1_ne
        (fun i _ ↦ (hWprop (pts i) (n + 1)).2)
        (fun i _ ↦ ⟨pts i, (hWprop (pts i) (n + 1)).1, hptsH i⟩)
    let xnext : X := hVn1_ne.choose
    let pts' : Fin (n + 2) → X := Fin.snoc pts xnext
    refine ⟨⟨(pts', Vn1),
      fun i ↦ Fin.lastCases (by simpa [pts'] using hVn1_ne.choose_spec.2)
        (fun j ↦ by simpa [pts'] using hptsH j) i,
      hVn1_open, hVn1_ne, by simpa [pts'] using hVn1_ne.choose_spec.1⟩,
      fun i ↦ by simp [pts', pts], fun z hz ↦ hz.1.1, fun i hcl ↦ ?_,
      fun i z hz ↦ mem_iInter₂.mp hz.2 i (Finset.mem_univ i)⟩
    exact hVn1_ne.choose_spec.1.1.2 (mem_iUnion.mpr ⟨i, by simpa [pts'] using hcl⟩)
  let st0 : State 0 :=
    ⟨(fun _ ↦ a₀, W a₀ 0), fun _ ↦ ha₀H, (hWprop a₀ 0).2,
      ⟨a₀, (hWprop a₀ 0).1, ha₀H⟩, (hWprop a₀ 0).1⟩
  let seq : ∀ n : ℕ, State n := Nat.rec st0 fun n prev ↦ (hstep n prev).1
  let x : ℕ → X := fun n ↦ (seq n).1.1 (Fin.last n)
  let V : ℕ → Set X := fun n ↦ (seq n).1.2
  have hseq_agree : ∀ (n : ℕ) (i : Fin (n + 1)), (seq n).1.1 i = x i.1 := by
    intro n
    induction n with
    | zero =>
      intro i
      have hi : i = Fin.last 0 := by ext; omega
      subst hi; rfl
    | succ n ih =>
      intro i
      exact Fin.lastCases rfl (fun j ↦ ((hstep n (seq n)).2.1 j).trans (ih j)) i
  have hVanti : Antitone V := antitone_nat_of_succ_le fun n ↦ (hstep n (seq n)).2.2.1
  have hx_not_cl : ∀ {i n : ℕ}, i ≤ n → x (n + 1) ∉ closure ({x i} : Set X) := fun {i n} hin ↦ by
    simpa [x, hseq_agree n ⟨i, Nat.lt_succ_of_le hin⟩] using
      (hstep n (seq n)).2.2.2.1 ⟨i, Nat.lt_succ_of_le hin⟩
  have hV_sub_W : ∀ {i n : ℕ}, i ≤ n → V (n + 1) ⊆ W (x i) (n + 1) := fun {i n} hin ↦ by
    simpa [V, hseq_agree n ⟨i, Nat.lt_succ_of_le hin⟩] using
      (hstep n (seq n)).2.2.2.2 ⟨i, Nat.lt_succ_of_le hin⟩
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hlt
      exact False.elim (hx_not_cl (Nat.le_of_lt_succ hlt) (hij ▸ subset_closure (mem_singleton _)))
    · rfl
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hgt
      exact False.elim (hx_not_cl (Nat.le_of_lt_succ hgt)
        (hij.symm ▸ subset_closure (mem_singleton _)))
  have hSH : Set.range x ⊆ H := by rintro _ ⟨n, rfl⟩; exact (seq n).2.1 (Fin.last n)
  have hScl : closure (Set.range x) = A := hcl_of_inf hSH (Set.infinite_range_of_injective hx_inj)
  refine ⟨x, hx_inj, hSH, ?_, ?_⟩
  · let Sn : ℕ → Set X := fun n ↦ (x '' {i : ℕ | i ≤ n}) ∪ V n
    have hSeq : Set.range x = (⋂ n : ℕ, Sn n) ∩ A := by
      refine Subset.antisymm (fun z hzS ↦ ⟨mem_iInter.mpr fun n ↦ ?_, hHA (hSH hzS)⟩)
        fun z ⟨hzI, hzA⟩ ↦ ?_
      · obtain ⟨m, rfl⟩ := hzS
        by_cases hmn : m ≤ n
        · exact Or.inl ⟨m, hmn, rfl⟩
        · exact Or.inr (hVanti (Nat.le_of_not_ge hmn) (seq m).2.2.2.2)
      · by_contra hzNot
        have hzV : ∀ n : ℕ, z ∈ V n := fun n ↦
          (mem_iInter.mp hzI n).elim (fun ⟨i, _, hi⟩ ↦ False.elim (hzNot ⟨i, hi⟩)) id
        have hS_sub : Set.range x ⊆ closure ({z} : Set X) := by
          rintro _ ⟨i, rfl⟩
          rw [← specializes_iff_mem_closure, specializes_iff_forall_open]
          intro O hO hxiO
          obtain ⟨m, -, hmO⟩ := (hWbas (x i)).toHasBasis.mem_iff.mp (hO.mem_nhds hxiO)
          exact hmO ((hWbas (x i)).antitone ((le_max_right i m).trans (Nat.le_succ (max i m)))
            (hV_sub_W (le_max_left i m) (hzV (max i m + 1))))
        exact hAnot z (Subset.antisymm (hScl ▸ closure_minimal hS_sub isClosed_closure)
          (closure_minimal (singleton_subset_iff.mpr hzA) hAcl))
    rw [hSeq]
    exact (IsPi0Two.iInter_nat fun n ↦
      (isPi0Two_of_finite ((finite_le_nat n).image x)).union (seq n).2.2.1.isPi0Two).inter
      hAcl.isPi0Two
  · rintro O hO ⟨_, hOmem, k, rfl⟩
    obtain ⟨m₀, -, hm₀O⟩ := (hWbas (x k)).toHasBasis.mem_iff.mp (hO.mem_nhds hOmem)
    refine ((finite_lt_nat (max k m₀ + 1)).image x).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hnO⟩
    refine ⟨n, ?_, rfl⟩
    by_contra hge
    have hMn : max k m₀ + 1 ≤ n := Nat.le_of_not_lt hge
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hMn)
    exact hnO (hm₀O ((hWbas (x k)).antitone
      ((le_max_right k m₀).trans (Nat.le_succ_of_le (Nat.le_of_succ_le_succ hMn)))
      (hV_sub_W ((le_max_left k m₀).trans (Nat.le_of_succ_le_succ hMn)) (seq (r + 1)).2.2.2.2)))

/-- In a first-countable $T_0$ space $X$, every closed $\mathrm{WD}_\omega$-subset $A$ that is not
the closure of a singleton contains a $\boldsymbol{\Pi}^0_2$-subset $B \subseteq A$ homeomorphic
to `SD` or `SOne` with $\overline{B} = A$. -/
theorem exists_isPi0Two_homeomorph_sD_or_sOne_of_isHDetermined_kfOmega {X : Type u}
    [TopologicalSpace X] [T0Space X] [FirstCountableTopology X] {A : Set X} (hAcl : IsClosed A)
    (hAdet : SubsetSelection.kfOmega.IsHDetermined A)
    (hAnot : ∀ x : X, A ≠ closure ({x} : Set X)) :
    ∃ B : Set X, B ⊆ A ∧ IsPi0Two B ∧
      (Nonempty (B ≃ₜ SD) ∨ Nonempty (B ≃ₜ SOne)) ∧ closure B = A := by
  obtain ⟨a, haA, hHcl, hcl_of_inf⟩ := exists_dense_seq_of_isHDetermined_kfOmega hAcl hAdet
  have hHA : Set.range a ⊆ A := by rintro _ ⟨n, rfl⟩; exact haA n
  obtain ⟨x, hx_inj, hSH, hSpi, hcof_S⟩ := exists_pi0Two_cofinite_seq_of_dense_irreducible hAcl
    (hAdet.isIrreducible SubsetSelection.isIrreducible_kfOmega) hHA hHcl hAnot hcl_of_inf
  have hTD_S : ∀ y : Set.range x, IsLocallyClosed ({y} : Set (Set.range x)) :=
    td_of_inf_closure_eq_nonprincipal hAcl hHA hSH hAnot hcl_of_inf
  obtain ⟨k, hk, hBpi, hBhom⟩ :=
    exists_strictMono_subseq_isPi0Two_homeomorph_cofinite_or_withScott hx_inj hSpi hTD_S hcof_S
  have hBS : Set.range (x ∘ k) ⊆ Set.range x := range_comp_subset_range k x
  exact ⟨Set.range (x ∘ k), hBS.trans (hSH.trans hHA), hBpi, hBhom.symm,
    hcl_of_inf (hBS.trans hSH) (Set.infinite_range_of_injective (hx_inj.comp hk.injective))⟩

/-- In a first-countable $T_0$ space $X$, $X$ is $\omega$-well-filtered if and only if $X$ contains
no $\boldsymbol{\Pi}^0_2$-subspace homeomorphic to `SD` or `SOne`. -/
theorem isOmegaWellFilteredSpace_iff_not_exists_isPi0Two_sD_or_sOne {X : Type u}
    [TopologicalSpace X] [T0Space X] [FirstCountableTopology X] :
    IsOmegaWellFilteredSpace X ↔
      ¬ ∃ B : Set X, IsPi0Two B ∧ (Nonempty (B ≃ₜ SD) ∨ Nonempty (B ≃ₜ SOne)) := by
  constructor
  · intro hOWF ⟨B, hBpi, hBhom⟩
    exact (isOmegaWellFilteredSpace_iff_not_exists_isSkulaClosed_sD_or_sOne.mp hOWF)
      ⟨B, hBpi.isSkulaClosed, hBhom⟩
  · intro hno
    rw [isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet]
    intro A hA
    by_contra hnot
    push Not at hnot
    have hAnot : ∀ x : X, closure A ≠ closure ({x} : Set X) := fun x heq ↦
      hnot x (isGenericPoint_def.mpr heq.symm)
    have hAdet : SubsetSelection.kfOmega.IsHDetermined (closure A) :=
      SubsetSelection.IsHDetermined.of_mem_sets hA.closure
    obtain ⟨B, -, hBpi, hBhom, -⟩ :=
      exists_isPi0Two_homeomorph_sD_or_sOne_of_isHDetermined_kfOmega isClosed_closure hAdet hAnot
    exact hno ⟨B, hBpi, hBhom⟩

/-- **Refined description of $\mathbf{WD}_\omega(X)$ for first-countable $T_0$ spaces**: the closed
$\mathrm{WD}_\omega$-subsets of a first-countable $T_0$ space $X$ are precisely the singleton
closures together with the closures of subspaces homeomorphic to `SD` or `SOne`. -/
theorem closed_isHDetermined_kfOmega_eq_union_of_firstCountable {X : Type u} [TopologicalSpace X]
    [T0Space X] [FirstCountableTopology X] :
    {A : Set X | IsClosed A ∧ SubsetSelection.kfOmega.IsHDetermined A} =
      {A : Set X | ∃ x : X, A = closure ({x} : Set X)} ∪
        {A : Set X | IsClosed A ∧ ∃ B : Set X, A = closure B ∧ Nonempty (B ≃ₜ SD)} ∪
        {A : Set X | IsClosed A ∧ ∃ B : Set X, A = closure B ∧ Nonempty (B ≃ₜ SOne)} := by
  ext A
  simp only [mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hAcl, hAdet⟩
    by_cases hprin : ∃ x : X, A = closure ({x} : Set X)
    · exact Or.inl (Or.inl hprin)
    · push Not at hprin
      obtain ⟨B, -, -, hBhom, hBcl⟩ :=
        exists_isPi0Two_homeomorph_sD_or_sOne_of_isHDetermined_kfOmega hAcl hAdet hprin
      rcases hBhom with hSD | hS1
      · exact Or.inl (Or.inr ⟨hAcl, B, hBcl.symm, hSD⟩)
      · exact Or.inr ⟨hAcl, B, hBcl.symm, hS1⟩
  · rintro ((⟨x, rfl⟩ | ⟨hAcl, B, rfl, ⟨e⟩⟩) | ⟨hAcl, B, rfl, ⟨e⟩⟩)
    · exact ⟨isClosed_closure, SubsetSelection.isHDetermined_closure_singleton _ x⟩
    · exact ⟨hAcl, (SubsetSelection.isHDetermined_closure_iff _ B).mpr
        (SubsetSelection.IsHDetermined.of_mem_sets (isKFOmegaSet_of_homeomorph_sD e))⟩
    · exact ⟨hAcl, (SubsetSelection.isHDetermined_closure_iff _ B).mpr
        (SubsetSelection.IsHDetermined.of_mem_sets (isKFOmegaSet_of_homeomorph_sOne e))⟩

/-- Equivalent formulation of `closed_isHDetermined_kfOmega_eq_union_of_firstCountable` in terms of
the carrier sets of `omegaWellFilterification X`. -/
theorem range_carrier_omegaWellFilterification_eq_union_of_firstCountable {X : Type u}
    [TopologicalSpace X] [T0Space X] [FirstCountableTopology X] :
    Set.range (SubsetSelection.Completion.carrier (H := SubsetSelection.kfOmega) (X := X)) =
      {A : Set X | ∃ x : X, A = closure ({x} : Set X)} ∪
        {A : Set X | IsClosed A ∧ ∃ B : Set X, A = closure B ∧ Nonempty (B ≃ₜ SD)} ∪
        {A : Set X | IsClosed A ∧ ∃ B : Set X, A = closure B ∧ Nonempty (B ≃ₜ SOne)} := by
  rw [← closed_isHDetermined_kfOmega_eq_union_of_firstCountable]
  ext A
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ ⟨a.isClosed, a.isHDetermined⟩,
    fun ⟨hAcl, hAdet⟩ ↦ ⟨⟨A, hAcl, hAdet⟩, rfl⟩⟩

/-- In a second-countable $T_0$ space $X$, closed irreducible subsets coincide with closed
$\mathrm{WD}_\omega$-subsets. -/
theorem closed_isIrreducible_eq_closed_isHDetermined_kfOmega_of_secondCountable {X : Type u}
    [TopologicalSpace X] [T0Space X] [SecondCountableTopology X] :
    {A : Set X | IsClosed A ∧ IsIrreducible A} =
      {A : Set X | IsClosed A ∧ SubsetSelection.kfOmega.IsHDetermined A} := by
  ext A
  simp only [mem_ofPred_eq, isHDetermined_kfOmega_iff_isIrreducible]

/-- **Refined description of $\mathbf{IRR}(X)$ and $\mathbf{WD}_\omega(X)$ for second-countable
$T_0$ spaces**: the closed irreducible subsets of a second-countable $T_0$ space $X$ are precisely
the singleton closures together with the closures of subspaces homeomorphic to `SD` or `SOne`. -/
theorem closed_isIrreducible_eq_union_of_secondCountable {X : Type u} [TopologicalSpace X]
    [T0Space X] [SecondCountableTopology X] :
    {A : Set X | IsClosed A ∧ IsIrreducible A} =
      {A : Set X | ∃ x : X, A = closure ({x} : Set X)} ∪
        {A : Set X | IsClosed A ∧ ∃ B : Set X, A = closure B ∧ Nonempty (B ≃ₜ SD)} ∪
        {A : Set X | IsClosed A ∧ ∃ B : Set X, A = closure B ∧ Nonempty (B ≃ₜ SOne)} := by
  rw [closed_isIrreducible_eq_closed_isHDetermined_kfOmega_of_secondCountable]
  exact closed_isHDetermined_kfOmega_eq_union_of_firstCountable

/-- For a second-countable $T_0$ space $X$, the standard sobrification $X^s$ and the standard
$\omega$-well-filterification $X^{\omega-w}$ are canonically homeomorphic via the identity on
underlying closed subsets. -/
def sobrificationHomeomorphOmegaWellFilterification (X : Type u) [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] : sobrification X ≃ₜ omegaWellFilterification X where
  toFun A := ⟨A.carrier, A.isClosed,
    isHDetermined_kfOmega_iff_isIrreducible.mpr
      (A.isHDetermined.isIrreducible SubsetSelection.isIrreducible_irreducible)⟩
  invFun A := ⟨A.carrier, A.isClosed,
    SubsetSelection.IsHDetermined.of_mem_sets
      (A.isHDetermined.isIrreducible SubsetSelection.isIrreducible_kfOmega)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_def]
    intro S hS
    obtain ⟨U, hU, rfl⟩ := (SubsetSelection.Completion.isOpen_iff_exists_isOpen
      SubsetSelection.isIrreducible_kfOmega).mp hS
    exact SubsetSelection.Completion.isOpen_diamond hU
  continuous_invFun := by
    rw [continuous_def]
    intro S hS
    obtain ⟨U, hU, rfl⟩ := (SubsetSelection.Completion.isOpen_iff_exists_isOpen
      SubsetSelection.isIrreducible_irreducible).mp hS
    exact SubsetSelection.Completion.isOpen_diamond hU

/-- For a second-countable $T_0$ space $X$, the standard well-filterification $X^w$ and the
standard $\omega$-well-filterification $X^{\omega-w}$ are canonically homeomorphic via the identity
on underlying closed subsets. -/
def wellFilterificationHomeomorphOmegaWellFilterification (X : Type u) [TopologicalSpace X]
    [T0Space X] [SecondCountableTopology X] :
    wellFilterification X ≃ₜ omegaWellFilterification X where
  toFun A := ⟨A.carrier, A.isClosed,
    isHDetermined_kfOmega_iff_isHDetermined_kf_of_secondCountable.mpr A.isHDetermined⟩
  invFun A := ⟨A.carrier, A.isClosed,
    isHDetermined_kfOmega_implies_isHDetermined_kf A.isHDetermined⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_def]
    intro S hS
    obtain ⟨U, hU, rfl⟩ := (SubsetSelection.Completion.isOpen_iff_exists_isOpen
      SubsetSelection.isIrreducible_kfOmega).mp hS
    exact SubsetSelection.Completion.isOpen_diamond hU
  continuous_invFun := by
    rw [continuous_def]
    intro S hS
    obtain ⟨U, hU, rfl⟩ := (SubsetSelection.Completion.isOpen_iff_exists_isOpen
      SubsetSelection.isIrreducible_kf).mp hS
    exact SubsetSelection.Completion.isOpen_diamond hU

end FirstCountableRefinement

/-! ### 4. $D$-Completion Analysis, Counterexample, and Sharp Characterization -/

section DCompletionAnalysis

/-- In any $T_0$ space $X$, every singleton closure and every closure of a subspace homeomorphic
to `SD` is closed and tapered. -/
theorem closed_tapered_superset {X : Type u} [TopologicalSpace X] [T0Space X] :
    {A : Set X | ∃ x : X, A = closure ({x} : Set X)} ∪
      {A : Set X | IsClosed A ∧ ∃ B : Set X, A = closure B ∧ Nonempty (B ≃ₜ SD)} ⊆
      {A : Set X | IsClosed A ∧ IsTapered A} := by
  rintro A (⟨x, rfl⟩ | ⟨hAcl, B, rfl, ⟨e⟩⟩)
  · exact ⟨isClosed_closure,
      isTapered_iff_isHDetermined_directed.mpr
        (SubsetSelection.isHDetermined_closure_singleton _ x)⟩
  · exact ⟨hAcl, isTapered_iff_isHDetermined_directed.mpr
      ((SubsetSelection.isHDetermined_closure_iff _ B).mpr
        (SubsetSelection.IsHDetermined.of_mem_sets (isDirectedSet_of_homeomorph_sD e)))⟩

/-- A countable second-countable $T_0$ space with underlying set $\mathbb{N} \times \mathbb{N}$:
each column $\{k\} \times \mathbb{N}$ carries an ascending $\omega$-chain specialization order,
distinct columns are specialization-incomparable, and every open neighborhood of $(k, n)$ contains
a tail of column $k + 1$. Consequently `Set.univ` is closed and tapered (as the $D$-completion
supremum of the column closures), yet is neither a singleton closure nor the closure of any
subspace homeomorphic to `SD`. -/
@[ext]
structure DoubleColumnSpace where
  /-- Column index $k \in \mathbb{N}$. -/
  col : ℕ
  /-- Row index $n \in \mathbb{N}$ within column `col`. -/
  row : ℕ

/-- Subbasic open sets of `DoubleColumnSpace`: upward tails from `(k₀, m₀)` in column `k₀`
together with uniform tails `{p | r ≤ p.row}` in all strictly later columns `k₀ < p.col`. -/
def doubleColumnSubbasic (k₀ m₀ r : ℕ) : Set DoubleColumnSpace :=
  {p : DoubleColumnSpace | (p.col = k₀ ∧ m₀ ≤ p.row) ∨ (k₀ < p.col ∧ r ≤ p.row)}

/-- Explicit formula for `TopologicalSpace.doubleColumnSubbasic`. -/
theorem doubleColumnSubbasic_def (k₀ m₀ r : ℕ) :
    doubleColumnSubbasic k₀ m₀ r =
      {p : DoubleColumnSpace | (p.col = k₀ ∧ m₀ ≤ p.row) ∨ (k₀ < p.col ∧ r ≤ p.row)} :=
  rfl

@[simp, grind =]
theorem mem_doubleColumnSubbasic_iff {k₀ m₀ r : ℕ} {p : DoubleColumnSpace} :
    p ∈ doubleColumnSubbasic k₀ m₀ r ↔
      (p.col = k₀ ∧ m₀ ≤ p.row) ∨ (k₀ < p.col ∧ r ≤ p.row) :=
  Iff.rfl

/-- The topology on `DoubleColumnSpace` generated by the countable family
`doubleColumnSubbasic k₀ m₀ r`. -/
instance instTopologicalSpaceDoubleColumnSpace : TopologicalSpace DoubleColumnSpace :=
  generateFrom (Set.range fun t : ℕ × ℕ × ℕ ↦ doubleColumnSubbasic t.1 t.2.1 t.2.2)

/-- Every `doubleColumnSubbasic k₀ m₀ r` is open in `DoubleColumnSpace`. -/
theorem isOpen_doubleColumnSubbasic (k₀ m₀ r : ℕ) :
    IsOpen (doubleColumnSubbasic k₀ m₀ r) :=
  isOpen_generateFrom_of_mem ⟨(k₀, m₀, r), rfl⟩

/-- `DoubleColumnSpace` is second-countable. -/
instance secondCountableTopology_doubleColumnSpace :
    SecondCountableTopology DoubleColumnSpace :=
  ⟨⟨Set.range fun t : ℕ × ℕ × ℕ ↦ doubleColumnSubbasic t.1 t.2.1 t.2.2, countable_range _, rfl⟩⟩

private lemma exists_next_col_tail_of_isOpen_doubleColumnSpace {U : Set DoubleColumnSpace}
    (hU : IsOpen U) :
    ∀ p ∈ U, ∃ R : ℕ, ∀ n ≥ R, DoubleColumnSpace.mk (p.col + 1) n ∈ U := by
  induction hU with
  | basic S hS =>
    rintro p hp
    obtain ⟨⟨k₀, m₀, r⟩, rfl⟩ := hS
    refine ⟨r, fun n hn ↦ Or.inr ⟨?_, hn⟩⟩
    rcases hp with ⟨rfl, _⟩ | ⟨hkl, _⟩
    · exact Nat.lt_succ_self _
    · exact hkl.trans (Nat.lt_succ_self _)
  | univ =>
    intro p _
    exact ⟨0, fun _ _ ↦ trivial⟩
  | inter U₁ U₂ _ _ ih₁ ih₂ =>
    intro p ⟨hp₁, hp₂⟩
    obtain ⟨R₁, hR₁⟩ := ih₁ p hp₁
    obtain ⟨R₂, hR₂⟩ := ih₂ p hp₂
    exact ⟨max R₁ R₂, fun n hn ↦ ⟨hR₁ n ((le_max_left _ _).trans hn),
      hR₂ n ((le_max_right _ _).trans hn)⟩⟩
  | sUnion 𝔖 _ ih =>
    intro p ⟨S, hS, hpS⟩
    obtain ⟨R, hR⟩ := ih S hS p hpS
    exact ⟨R, fun n hn ↦ ⟨S, hS, hR n hn⟩⟩

/-- Exact characterization of the specialization order on `DoubleColumnSpace`: `p₂ ⤳ p₁` if and
only if `p₁` and `p₂` lie in the same column and `p₁.row ≤ p₂.row`. -/
theorem specializes_doubleColumnSpace_iff {p₁ p₂ : DoubleColumnSpace} :
    p₂ ⤳ p₁ ↔ p₁.col = p₂.col ∧ p₁.row ≤ p₂.row := by
  constructor
  · intro hsp
    have hcol_le : p₁.col ≤ p₂.col := by
      have hp₂ := hsp.mem_open (isOpen_doubleColumnSubbasic p₁.col p₁.row 0)
        (Or.inl ⟨rfl, le_rfl⟩)
      rcases hp₂ with ⟨hcol, _⟩ | ⟨hlt, _⟩
      · exact hcol.symm.le
      · exact hlt.le
    have hcol_eq : p₁.col = p₂.col := by
      rcases eq_or_lt_of_le hcol_le with h | hlt
      · exact h
      · have hp₂ := hsp.mem_open (isOpen_doubleColumnSubbasic p₁.col p₁.row (p₂.row + 1))
          (Or.inl ⟨rfl, le_rfl⟩)
        rcases hp₂ with ⟨hcol, _⟩ | ⟨_, hrow⟩
        · exact False.elim (hlt.ne hcol.symm)
        · exact False.elim (Nat.not_succ_le_self p₂.row hrow)
    have hrow_le : p₁.row ≤ p₂.row := by
      have hp₂ := hsp.mem_open (isOpen_doubleColumnSubbasic p₁.col p₁.row 0)
        (Or.inl ⟨rfl, le_rfl⟩)
      rcases hp₂ with ⟨_, hrow⟩ | ⟨hlt, _⟩
      · exact hrow
      · exact False.elim (hlt.ne hcol_eq)
    exact ⟨hcol_eq, hrow_le⟩
  · rintro ⟨hcol, hrow⟩
    rw [specializes_iff_forall_open]
    intro U hU hp₁
    induction hU with
    | basic S hS =>
      obtain ⟨⟨k₀, m₀, r⟩, rfl⟩ := hS
      rcases hp₁ with ⟨hc, hr⟩ | ⟨hc, hr⟩
      · exact Or.inl ⟨hcol.symm.trans hc, hr.trans hrow⟩
      · exact Or.inr ⟨hcol ▸ hc, hr.trans hrow⟩
    | univ => trivial
    | inter _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ hp₁.1, ih₂ hp₁.2⟩
    | sUnion _ _ ih =>
      obtain ⟨S, hS, hpS⟩ := hp₁
      exact ⟨S, hS, ih S hS hpS⟩

/-- `DoubleColumnSpace` is a $T_0$ space. -/
instance t0Space_doubleColumnSpace : T0Space DoubleColumnSpace := by
  refine (t0Space_iff_inseparable DoubleColumnSpace).mpr fun p₁ p₂ h ↦ ?_
  have h12 := specializes_doubleColumnSpace_iff.mp h.specializes
  have h21 := specializes_doubleColumnSpace_iff.mp h.symm.specializes
  exact DoubleColumnSpace.ext h21.1 (le_antisymm h21.2 h12.2)

/-- `Set.univ` is tapered in `DoubleColumnSpace` (as the directed supremum of the column closures
in any $T_0$ $d$-space). -/
theorem isTapered_univ_doubleColumnSpace :
    IsTapered (Set.univ : Set DoubleColumnSpace) := by
  rw [isTapered_iff_isHDetermined_directed]
  intro Y _ _ hY f hf
  have hcol_dir : ∀ k : ℕ, IsDirectedSet (f '' {p : DoubleColumnSpace | p.col = k}) := fun k ↦ by
    refine ⟨⟨f ⟨k, 0⟩, ⟨k, 0⟩, rfl, rfl⟩, ?_⟩
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    refine ⟨f ⟨k, max p₁.row p₂.row⟩, ⟨⟨k, max p₁.row p₂.row⟩, rfl, rfl⟩, ?_, ?_⟩
    · exact (specializes_doubleColumnSpace_iff.mpr ⟨hp₁, le_max_left _ _⟩).map hf
    · exact (specializes_doubleColumnSpace_iff.mpr ⟨hp₂, le_max_right _ _⟩).map hf
  choose y hy using fun k : ℕ ↦ hY (hcol_dir k)
  have hy_step : ∀ k : ℕ, y (k + 1) ⤳ y k := fun k ↦ by
    rw [specializes_iff_forall_open]
    intro V hV hykV
    obtain ⟨_, ⟨p, hpcol, rfl⟩, hfpV⟩ := (closure_inter_open_nonempty_iff hV).mp
      (((hy k).mem_open_set_iff hV).mp hykV)
    obtain ⟨R, hR⟩ := exists_next_col_tail_of_isOpen_doubleColumnSpace (hV.preimage hf) p hfpV
    have hmem : f ⟨k + 1, R⟩ ∈ V := by
      have hp' : DoubleColumnSpace.mk (p.col + 1) R ∈ f ⁻¹' V := hR R le_rfl
      have hpcol' : p.col = k := hpcol
      simpa [hpcol'] using hp'
    have hsp : y (k + 1) ⤳ f ⟨k + 1, R⟩ :=
      (hy (k + 1)).specializes (subset_closure ⟨⟨k + 1, R⟩, rfl, rfl⟩)
    exact hsp.mem_open hV hmem
  have hy_mono : ∀ {i j : ℕ}, i ≤ j → y j ⤳ y i := fun {i j} hij ↦ by
    induction hij with
    | refl => exact specializes_rfl
    | @step m _ ih => exact (hy_step m).trans ih
  have hy_dir : IsDirectedSet (Set.range y) := by
    refine ⟨⟨y 0, 0, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨y (max i j), ⟨max i j, rfl⟩, hy_mono (le_max_left i j), hy_mono (le_max_right i j)⟩
  obtain ⟨z, hz⟩ := hY hy_dir
  refine ⟨z, Subset.antisymm ?_ ?_⟩
  · have hrange_sub : Set.range y ⊆ closure (f '' Set.univ) := by
      rintro _ ⟨k, rfl⟩
      have hyk_cl : y k ∈ closure (f '' {p : DoubleColumnSpace | p.col = k}) :=
        (hy k).def ▸ subset_closure (mem_singleton (y k))
      exact closure_mono (image_mono (subset_univ _)) hyk_cl
    rw [hz.def]
    exact closure_minimal hrange_sub isClosed_closure
  · refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨p, -, rfl⟩
    have hfp_cl : f p ∈ closure ({y p.col} : Set Y) :=
      (hy p.col).def ▸ subset_closure ⟨p, rfl, rfl⟩
    have hsub : closure ({y p.col} : Set Y) ⊆ closure ({z} : Set Y) := by
      rw [hz.def]
      exact closure_mono (singleton_subset_iff.mpr ⟨p.col, rfl⟩)
    exact hsub hfp_cl

/-- In `DoubleColumnSpace`, `Set.univ` is not the closure of any singleton. -/
theorem univ_ne_closure_singleton_doubleColumnSpace (p : DoubleColumnSpace) :
    (Set.univ : Set DoubleColumnSpace) ≠ closure ({p} : Set DoubleColumnSpace) := by
  intro heq
  have hmem : DoubleColumnSpace.mk (p.col + 1) 0 ∈ closure ({p} : Set DoubleColumnSpace) :=
    heq ▸ mem_univ _
  have hcol := (specializes_doubleColumnSpace_iff.mp (specializes_iff_mem_closure.mpr hmem)).1
  exact Nat.succ_ne_self p.col hcol

/-- In `DoubleColumnSpace`, `Set.univ` is not the closure of any subspace homeomorphic to `SD`,
because every continuous image of `SD` lies inside a single column. -/
theorem not_exists_homeomorph_sD_closure_eq_univ_doubleColumnSpace :
    ¬ ∃ B : Set DoubleColumnSpace,
      (Set.univ : Set DoubleColumnSpace) = closure B ∧ Nonempty (B ≃ₜ SD) := by
  rintro ⟨B, hcl, ⟨e⟩⟩
  let g : SD → DoubleColumnSpace := Subtype.val ∘ e.symm
  have hg : Continuous g := continuous_subtype_val.comp e.symm.continuous
  let k₀ : ℕ := (g (Topology.WithScott.toScott 0)).col
  have hB_col : ∀ p ∈ B, p.col = k₀ := fun p hpB ↦ by
    have hsp_sD : e ⟨p, hpB⟩ ⤳ Topology.WithScott.toScott 0 := by
      rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
      exact Nat.zero_le _
    have hsp_X : p ⤳ g (Topology.WithScott.toScott 0) := by
      have := hsp_sD.map hg
      simpa [g] using this
    exact (specializes_doubleColumnSpace_iff.mp hsp_X).1.symm
  let O : Set DoubleColumnSpace := doubleColumnSubbasic (k₀ + 1) 0 0
  have hO_open : IsOpen O := isOpen_doubleColumnSubbasic (k₀ + 1) 0 0
  have hO_mem : DoubleColumnSpace.mk (k₀ + 1) 0 ∈ O := Or.inl ⟨rfl, le_rfl⟩
  have hmem_cl : DoubleColumnSpace.mk (k₀ + 1) 0 ∈ closure B := hcl ▸ mem_univ _
  obtain ⟨p, hpO, hpB⟩ := mem_closure_iff.mp hmem_cl O hO_open hO_mem
  have hpcol : p.col = k₀ := hB_col p hpB
  rcases hpO with ⟨hc, _⟩ | ⟨hlt, _⟩
  · omega
  · omega

/-- Counterexample showing that a second-countable $T_0$ space can have a closed tapered subset
that is neither a singleton closure nor the closure of any subspace homeomorphic to `SD`. -/
theorem corollary_3_7_counterexample :
    ∃ (X : Type) (tX : TopologicalSpace X) (_ : @T0Space X tX)
      (_ : @SecondCountableTopology X tX) (A : Set X),
      @IsClosed X tX A ∧ @IsTapered X tX A ∧
        (∀ x : X, A ≠ @closure X tX {x}) ∧
        ¬ ∃ B : Set X, A = @closure X tX B ∧
          Nonempty (@Homeomorph B SD (tX.induced Subtype.val) _) :=
  ⟨DoubleColumnSpace, instTopologicalSpaceDoubleColumnSpace, t0Space_doubleColumnSpace,
    secondCountableTopology_doubleColumnSpace, Set.univ, isClosed_univ,
    isTapered_univ_doubleColumnSpace, univ_ne_closure_singleton_doubleColumnSpace,
    not_exists_homeomorph_sD_closure_eq_univ_doubleColumnSpace⟩

/-- **Sharp characterization of the standard $D$-completion of a second-countable $T_0$ space**:
the closed tapered subsets of a second-countable $T_0$ space $X$ form the smallest family of
subsets of $X$ containing all singleton closures $\overline{\{x\}}$ and closed under taking
$\overline{\bigcup_{n \in \mathbb{N}} F_n}$ for every monotone sequence $(F_n)_{n \in \mathbb{N}}$
in the family. -/
theorem closed_tapered_eq_sInter_natChain_closed {X : Type u} [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] :
    {A : Set X | IsClosed A ∧ IsTapered A} =
      ⋂₀ {𝒞 : Set (Set X) |
        (∀ x : X, closure ({x} : Set X) ∈ 𝒞) ∧
        (∀ F : ℕ → Set X, Monotone F → (∀ n, F n ∈ 𝒞) → closure (⋃ n, F n) ∈ 𝒞)} := by
  classical
  refine Subset.antisymm ?_ ?_
  · intro A ⟨hAcl, hAtap⟩
    refine mem_sInter.mpr fun 𝒞 ⟨h𝒞sing, h𝒞chain⟩ ↦ ?_
    let C : Set (dCompletion X) := {E : dCompletion X | E.carrier ∈ 𝒞}
    have hC_univ : C = Set.univ := by
      refine dCompletion_dDense (fun _ ⟨x, hx⟩ ↦ hx ▸ h𝒞sing x) fun D hDC hD B hB ↦ ?_
      have hsec_d : SecondCountableTopology (dCompletion X) :=
        SubsetSelection.Completion.secondCountableTopology SubsetSelection.isIrreducible_directed
      obtain ⟨S₀, hS₀cnt, hS₀dense⟩ := TopologicalSpace.exists_countable_dense D
      have hDne : Nonempty D := hD.nonempty.to_subtype
      have hS₀ne : S₀.Nonempty := hS₀dense.nonempty
      obtain ⟨e, he⟩ := hS₀cnt.exists_eq_range hS₀ne
      have hstep : ∀ (n : ℕ) (d : {z : dCompletion X // z ∈ D}),
          {d' : {z : dCompletion X // z ∈ D} // d'.1 ⤳ d.1 ∧ d'.1 ⤳ (e (n + 1)).1} := fun n d ↦ by
        have hex := hD.directedOn d.1 d.2 (e (n + 1)).1 (e (n + 1)).2
        exact ⟨⟨hex.choose, hex.choose_spec.1⟩, hex.choose_spec.2⟩
      let G : ℕ → {z : dCompletion X // z ∈ D} :=
        Nat.rec ⟨(e 0).1, (e 0).2⟩ fun n prev ↦ (hstep n prev).1
      have hG_sp : ∀ n : ℕ, (G (n + 1)).1 ⤳ (G n).1 := fun n ↦ (hstep n (G n)).2.1
      have hG_e : ∀ n : ℕ, (G n).1 ⤳ (e n).1 := fun n ↦ by
        cases n with
        | zero => exact specializes_rfl
        | succ m => exact (hstep m (G m)).2.2
      have hG_mono : Monotone fun n : ℕ ↦ (G n).1.carrier :=
        monotone_nat_of_le_succ fun n ↦ by
          have hmem : (G n).1 ∈ closure ({(G (n + 1)).1} : Set (dCompletion X)) :=
            specializes_iff_mem_closure.mp (hG_sp n)
          rw [SubsetSelection.Completion.closure_singleton_eq_subset] at hmem
          exact hmem
      have hG_mem : ∀ n : ℕ, (G n).1.carrier ∈ 𝒞 := fun n ↦ hDC (G n).2
      have hU_mem : closure (⋃ n : ℕ, (G n).1.carrier) ∈ 𝒞 := h𝒞chain _ hG_mono hG_mem
      have hB_eq : B.carrier = closure (⋃ n : ℕ, (G n).1.carrier) := by
        refine Subset.antisymm ?_ ?_
        · let Fset : Set (dCompletion X) :=
            {E : dCompletion X | E.carrier ⊆ closure (⋃ n : ℕ, (G n).1.carrier)}
          have hFclosed : IsClosed Fset :=
            SubsetSelection.Completion.isClosed_subset_of_isClosed isClosed_closure
          have hS₀_sub : Subtype.val '' S₀ ⊆ Fset := by
            rintro _ ⟨d, hdS₀, rfl⟩
            obtain ⟨n, hn⟩ : d ∈ Set.range e := he ▸ hdS₀
            subst hn
            have hmem : (e n).1 ∈ closure ({(G n).1} : Set (dCompletion X)) :=
              specializes_iff_mem_closure.mp (hG_e n)
            rw [SubsetSelection.Completion.closure_singleton_eq_subset] at hmem
            exact hmem.trans ((subset_iUnion (fun m : ℕ ↦ (G m).1.carrier) n).trans subset_closure)
          have hD_sub : D ⊆ Fset := by
            intro d hdD
            have hd_cl : (⟨d, hdD⟩ : D) ∈ closure S₀ := hS₀dense ⟨d, hdD⟩
            have himg : Subtype.val '' closure S₀ ⊆ closure (Subtype.val '' S₀) :=
              image_closure_subset_closure_image continuous_subtype_val
            exact closure_minimal hS₀_sub hFclosed (himg ⟨⟨d, hdD⟩, hd_cl, rfl⟩)
          have hB_cl : B ∈ closure D := hB.def ▸ subset_closure (mem_singleton B)
          exact closure_minimal hD_sub hFclosed hB_cl
        · refine closure_minimal (iUnion_subset fun n ↦ ?_) B.isClosed
          have hG_cl : (G n).1 ∈ closure ({B} : Set (dCompletion X)) :=
            hB.def ▸ subset_closure (G n).2
          rw [SubsetSelection.Completion.closure_singleton_eq_subset] at hG_cl
          exact hG_cl
      change B.carrier ∈ 𝒞
      exact hB_eq ▸ hU_mem
    have hA_obj : (⟨A, hAcl, isTapered_iff_isHDetermined_directed.mp hAtap⟩ : dCompletion X) ∈ C :=
      hC_univ.symm ▸ mem_univ _
    exact hA_obj
  · refine sInter_subset_of_mem ⟨fun x ↦ ⟨isClosed_closure,
      isTapered_iff_isHDetermined_directed.mpr
        (SubsetSelection.isHDetermined_closure_singleton _ x)⟩, fun F hFmono hFmem ↦ ?_⟩
    let Aseq : ℕ → dCompletion X := fun n ↦
      ⟨F n, (hFmem n).1, isTapered_iff_isHDetermined_directed.mp (hFmem n).2⟩
    have hAseq_sp : ∀ {i j : ℕ}, i ≤ j → Aseq j ⤳ Aseq i := fun {i j} hij ↦ by
      rw [specializes_iff_mem_closure, SubsetSelection.Completion.closure_singleton_eq_subset]
      exact hFmono hij
    have hdir : IsDirectedSet (Set.range Aseq) := by
      refine ⟨⟨Aseq 0, 0, rfl⟩, ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨Aseq (max i j), ⟨max i j, rfl⟩, hAseq_sp (le_max_left i j),
        hAseq_sp (le_max_right i j)⟩
    obtain ⟨L, hL⟩ := hdir.exists_isGenericPoint_closure
    have hL_eq : L.carrier = closure (⋃ n : ℕ, F n) := by
      refine Subset.antisymm ?_ ?_
      · let Fset : Set (dCompletion X) :=
          {E : dCompletion X | E.carrier ⊆ closure (⋃ n : ℕ, F n)}
        have hFclosed : IsClosed Fset :=
          SubsetSelection.Completion.isClosed_subset_of_isClosed isClosed_closure
        have hsub : Set.range Aseq ⊆ Fset := by
          rintro _ ⟨n, rfl⟩
          exact (subset_iUnion F n).trans subset_closure
        exact closure_minimal hsub hFclosed (hL.def ▸ subset_closure (mem_singleton L))
      · refine closure_minimal (iUnion_subset fun n ↦ ?_) L.isClosed
        have hmem : Aseq n ∈ closure ({L} : Set (dCompletion X)) :=
          hL.def ▸ subset_closure ⟨n, rfl⟩
        rw [SubsetSelection.Completion.closure_singleton_eq_subset] at hmem
        exact hmem
    exact ⟨isClosed_closure, hL_eq ▸ isTapered_iff_isHDetermined_directed.mpr L.isHDetermined⟩

end DCompletionAnalysis

end Papers.arxiv_2409_01551
