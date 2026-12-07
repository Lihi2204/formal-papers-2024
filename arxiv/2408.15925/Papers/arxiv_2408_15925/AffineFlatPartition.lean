module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeyuan Chen, Zihan Zhang, "Explicit Folded
   Reed-Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds",
   arXiv:2408.15925 (v3), https://arxiv.org/abs/2408.15925v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15925.AffineHypergraph
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Affine Flats and the Transversal Partition Lemma

This module formalizes affine flats of finite sets of vectors and the discrete-geometric
transversal partition lemma (`lem:dg` and sub-transversal dimension bound) used to bound the
hyperedge loss in Chen and Zhang (`arXiv:2408.15925v3`).
-/

namespace Papers.arxiv_2408_15925

public section

/-- Strict monotonicity of `Module.finrank` for submodules when the larger submodule is finite. -/
private theorem finrank_lt_of_lt_of_finite {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V]
    {p q : Submodule F V} [Module.Finite F q] (hpq : p < q) :
    Module.finrank F p < Module.finrank F q := by
  let p' : Submodule F q := p.comap q.subtype
  have e : p' ≃ₗ[F] p :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hpq.le x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.finrank_eq]
  have hne : p' ≠ ⊤ := by
    intro htop
    rcases IsConcreteLE.exists_of_lt hpq with ⟨x, hxq, hxp⟩
    have hxtop : (⟨x, hxq⟩ : q) ∈ (⊤ : Submodule F q) := trivial
    rw [← htop] at hxtop
    exact hxp hxtop
  exact Submodule.finrank_lt hne

/-- Equality of submodules from inclusion and equal `finrank` when the larger is finite. -/
private theorem eq_of_le_of_finrank_eq_of_finite {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V]
    {p q : Submodule F V} [Module.Finite F q]
    (hpq : p ≤ q) (hdim : Module.finrank F p = Module.finrank F q) :
    p = q := by
  by_contra hne
  exact (finrank_lt_of_lt_of_finite (lt_of_le_of_ne hpq hne)).ne hdim

/-! ### Affine flats and transversal partition lemma -/

/-- A proper subset `H` of `S` is an affine flat of `S` if inserting any outside element of `S`
strictly increases its affine dimension. -/
def IsAffineFlat (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V] (S H : Finset V) : Prop :=
  H ⊂ S ∧ ∀ x ∈ S, x ∉ H → affineDim F H < affineDim F (insert x H)

theorem isAffineFlat_def (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V] (S H : Finset V) :
    IsAffineFlat F S H =
      (H ⊂ S ∧ ∀ x ∈ S, x ∉ H → affineDim F H < affineDim F (insert x H)) := by
  rw [IsAffineFlat]

@[simp, grind =]
theorem isAffineFlat_iff (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V] (S H : Finset V) :
    IsAffineFlat F S H ↔
      H ⊂ S ∧ ∀ x ∈ S, x ∉ H → affineDim F H < affineDim F (insert x H) := by
  rw [isAffineFlat_def]

/-- Filtering a zero-containing set `S` by a finite-dimensional submodule `U` spanned by `S ∩ U`
and missing at least one point of `S` yields an affine flat of `S`. -/
theorem isAffineFlat_filter_mem_submodule (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    {S : Finset V} (h0 : (0 : V) ∈ S) (U : Submodule F V) [Module.Finite F U]
    [DecidablePred (· ∈ U)]
    (hU : ∃ x ∈ S, x ∉ U)
    (hspan : Module.finrank F (Submodule.span F ((S.filter (· ∈ U) : Finset V) : Set V)) =
      Module.finrank F U) :
    IsAffineFlat F S (S.filter (· ∈ U)) := by
  set H : Finset V := S.filter (· ∈ U)
  have h0H : (0 : V) ∈ H := Finset.mem_filter.mpr ⟨h0, U.zero_mem⟩
  have hHle : Submodule.span F (H : Set V) ≤ U := by
    rw [Submodule.span_le]
    intro v hv
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
  have hHeq : Submodule.span F (H : Set V) = U :=
    eq_of_le_of_finrank_eq_of_finite hHle hspan
  refine ⟨?_, ?_⟩
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ S, ?_⟩
    intro hHS
    rcases hU with ⟨x, hxS, hxU⟩
    rw [← hHS] at hxS
    exact hxU (Finset.mem_filter.mp hxS).2
  · intro x hxS hxH
    have hxU : x ∉ U := fun hxU ↦ hxH (Finset.mem_filter.mpr ⟨hxS, hxU⟩)
    rw [affineDim_eq_finrank_span_of_zero_mem F h0H,
      affineDim_eq_finrank_span_of_zero_mem F (Finset.mem_insert_of_mem h0H), hHeq]
    have : Module.Finite F (Submodule.span F ((insert x H : Finset V) : Set V)) :=
      Module.Finite.span_of_finite F (insert x H).finite_toSet
    have hlt : U < Submodule.span F ((insert x H : Finset V) : Set V) := by
      refine lt_of_le_of_ne ?_ ?_
      · rw [← hHeq]
        exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert x H))
      · intro heq
        have hxmem : x ∈ Submodule.span F ((insert x H : Finset V) : Set V) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self x H))
        exact hxU (heq ▸ hxmem)
    exact finrank_lt_of_lt_of_finite hlt

private theorem affineDim_insert_eq_succ_of_isAffineFlat (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    {S H T : Finset V} (hflat : IsAffineFlat F S H) (hTH : T ⊆ H) (hTne : T.Nonempty)
    (hdim : affineDim F T = affineDim F H) {x : V} (hxS : x ∈ S) (hxH : x ∉ H) :
    affineDim F (insert x T) = affineDim F T + 1 := by
  have hle : vectorSpan F (T : Set V) ≤ vectorSpan F (H : Set V) :=
    vectorSpan_mono F (Finset.coe_subset.mpr hTH)
  have : Module.Finite F (vectorSpan F (H : Set V)) := finite_vectorSpan_finset F H
  have hvecEq : vectorSpan F (T : Set V) = vectorSpan F (H : Set V) :=
    eq_of_le_of_finrank_eq_of_finite hle (by simpa only [affineDim_def] using hdim)
  rcases hTne with ⟨y, hyT⟩
  have hyH : y ∈ H := hTH hyT
  have hInsVec : vectorSpan F ((insert x T : Finset V) : Set V) =
      vectorSpan F ((insert x H : Finset V) : Set V) := by
    have hT1 : vectorSpan F ((insert x T : Finset V) : Set V) =
        Submodule.span F ((fun z ↦ z - y) '' ((insert x T : Finset V) : Set V)) := by
      simpa [vsub_eq_sub] using vectorSpan_eq_span_vsub_set_right F (p := y)
        (s := ((insert x T : Finset V) : Set V)) (Finset.mem_insert_of_mem hyT)
    have hH1 : vectorSpan F ((insert x H : Finset V) : Set V) =
        Submodule.span F ((fun z ↦ z - y) '' ((insert x H : Finset V) : Set V)) := by
      simpa [vsub_eq_sub] using vectorSpan_eq_span_vsub_set_right F (p := y)
        (s := ((insert x H : Finset V) : Set V)) (Finset.mem_insert_of_mem hyH)
    have hT0 : vectorSpan F (T : Set V) =
        Submodule.span F ((fun z ↦ z - y) '' (T : Set V)) := by
      simpa [vsub_eq_sub] using vectorSpan_eq_span_vsub_set_right F (p := y)
        (s := (T : Set V)) hyT
    have hH0 : vectorSpan F (H : Set V) =
        Submodule.span F ((fun z ↦ z - y) '' (H : Set V)) := by
      simpa [vsub_eq_sub] using vectorSpan_eq_span_vsub_set_right F (p := y)
        (s := (H : Set V)) hyH
    rw [hT1, hH1, Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq,
      Submodule.span_insert, Submodule.span_insert, ← hT0, ← hH0, hvecEq]
  have hlt : affineDim F T < affineDim F (insert x T) := by
    rw [affineDim_def F (insert x T), hInsVec, ← affineDim_def F (insert x H), hdim]
    exact hflat.2 x hxS hxH
  have hup : affineDim F (insert x T) ≤ affineDim F T + 1 := affineDim_insert_le F x T
  omega

/-- Every finite set of nonzero vectors spanning an `ℓ`-dimensional space (`ℓ ≥ 1`), together
with `0`, admits a partition into `ℓ + 1` nonempty parts such that every transversal has affine
dimension `ℓ`. -/
theorem exists_partition_affineDim_eq (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (F_set : Finset V) (h0 : ∀ v ∈ F_set, v ≠ 0) {ℓ : ℕ}
    (hdim : Module.finrank F (Submodule.span F (F_set : Set V)) = ℓ) (hℓ : 1 ≤ ℓ) :
    ∃ H : Fin (ℓ + 1) → Finset V,
      (∀ i, (H i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧
      Finset.univ.biUnion H = insert (0 : V) F_set ∧
      ∀ h : Fin (ℓ + 1) → V, (∀ i, h i ∈ H i) → affineDim F (Finset.univ.image h) = ℓ := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  clear hℓ
  induction m generalizing F_set with
  | zero =>
    have hFne : F_set.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      rw [Finset.coe_empty, Submodule.span_empty, finrank_bot] at hdim
      exact one_ne_zero hdim.symm
    let H : Fin 2 → Finset V := Fin.cases {0} (fun _ ↦ F_set)
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun _ ↦ hFne) i
      exact Finset.singleton_nonempty 0
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact Finset.disjoint_singleton_left.mpr fun hmem ↦ h0 0 hmem rfl
      · exact Finset.disjoint_singleton_right.mpr fun hmem ↦ h0 0 hmem rfl
      · exact (hij rfl).elim
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl (Finset.mem_singleton.mp hi)
        · exact Or.inr hi
      · rintro (rfl | hv)
        · exact ⟨0, Finset.mem_singleton_self 0⟩
        · exact ⟨1, hv⟩
    · intro h hh
      have hh0 : h 0 = 0 := Finset.mem_singleton.mp (hh 0)
      have hh1 : h 1 ∈ F_set := hh 1
      have hh1ne : h 1 ≠ 0 := h0 (h 1) hh1
      have himg : Finset.univ.image h = {0, h 1} := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact Or.inl hh0
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨0, hh0⟩
          · exact ⟨1, rfl⟩
      rw [himg, affineDim_eq_finrank_span_of_zero_mem F (Finset.mem_insert_self 0 _)]
      have hspan : Submodule.span F (({0, h 1} : Finset V) : Set V) = F ∙ h 1 := by
        simp [Submodule.span_insert]
      rw [hspan, finrank_span_singleton hh1ne]
  | succ m ih =>
    rcases exists_finset_linearIndependent_span F F_set with ⟨B, hBF, hliB, _, hcardB⟩
    have hBcard : B.card = m + 2 := hcardB.trans hdim
    let e : Fin (m + 2) ≃ B :=
      (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hBcard)).symm
    let b : Fin (m + 2) → V := fun i ↦ (e i : V)
    have hlib : LinearIndependent F b := hliB.comp e e.injective
    have hbF : ∀ i, b i ∈ F_set := fun i ↦ hBF (e i).2
    let b' : Fin (m + 1) → V := fun j ↦ b j.castSucc
    have hlib' : LinearIndependent F b' := hlib.comp Fin.castSucc (Fin.castSucc_injective _)
    let U : Submodule F V := Submodule.span F (Set.range b')
    have : Module.Finite F U := Module.Finite.span_of_finite F (Set.finite_range b')
    have hdimU : Module.finrank F U = m + 1 := by
      simpa [U] using finrank_span_eq_card hlib'
    let F_sub : Finset V := F_set.filter (· ∈ U)
    have h0sub : ∀ v ∈ F_sub, v ≠ 0 := fun v hv ↦ h0 v (Finset.mem_filter.mp hv).1
    have hspan_sub : Submodule.span F (F_sub : Set V) = U := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro v hv
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨hbF j.castSucc, Submodule.subset_span ⟨j, rfl⟩⟩))
    have hdim_sub : Module.finrank F (Submodule.span F (F_sub : Set V)) = m + 1 := by
      rw [hspan_sub, hdimU]
    let S : Finset V := insert (0 : V) F_set
    let 𝓕 : Finset V := insert (0 : V) F_sub
    have h𝓕eq : 𝓕 = S.filter (· ∈ U) := by
      ext v
      simp only [𝓕, S, F_sub, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hvF, hvU⟩)
        · exact ⟨Or.inl rfl, U.zero_mem⟩
        · exact ⟨Or.inr hvF, hvU⟩
      · rintro ⟨rfl | hvF, hvU⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hvF, hvU⟩
    have hblast_notU : b (Fin.last (m + 1)) ∉ U := by
      have hnotmem : Fin.last (m + 1) ∉ Set.range (Fin.castSucc : Fin (m + 1) → Fin (m + 2)) := by
        rintro ⟨j, hj⟩
        exact (Fin.castSucc_lt_last j).ne hj
      have h := hlib.notMem_span_image hnotmem
      change b (Fin.last (m + 1)) ∉ Submodule.span F (b '' Set.range Fin.castSucc) at h
      rw [← Set.range_comp] at h
      exact h
    have hspan_𝓕 : Submodule.span F (𝓕 : Set V) = U := by
      rw [Finset.coe_insert, Submodule.span_insert_zero, hspan_sub]
    have hflat : IsAffineFlat F S 𝓕 := by
      rw [h𝓕eq]
      exact isAffineFlat_filter_mem_submodule F (Finset.mem_insert_self 0 F_set) U
        ⟨b (Fin.last (m + 1)), Finset.mem_insert_of_mem (hbF _), hblast_notU⟩
        (by rw [← h𝓕eq, hspan_𝓕])
    rcases ih F_sub h0sub hdim_sub with ⟨H', hH'ne, hH'disj, hH'union, hH'dim⟩
    let H : Fin (m + 3) → Finset V := Fin.snoc H' (S \ 𝓕)
    have hH'sub : ∀ i : Fin (m + 2), H' i ⊆ 𝓕 := by
      intro i v hv
      change v ∈ insert (0 : V) F_sub
      rw [← hH'union]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · dsimp only [H]
        rw [Fin.snoc_last]
        refine ⟨b (Fin.last (m + 1)), Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (hbF _), ?_⟩⟩
        rw [h𝓕eq]
        intro hm
        exact hblast_notU (Finset.mem_filter.mp hm).2
      · simpa [H] using hH'ne j
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
        simp only [H, Fin.snoc_last, Fin.snoc_castSucc]
        exact disjoint_sdiff_self_left.mono_right (hH'sub j')
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
        · simp only [H, Fin.snoc_last, Fin.snoc_castSucc]
          exact disjoint_sdiff_self_right.mono_left (hH'sub i')
        · simp only [H, Fin.snoc_castSucc]
          exact hH'disj (fun heq ↦ hij' (congrArg Fin.castSucc heq))
    · have h𝓕sub : 𝓕 ⊆ S := by
        rw [h𝓕eq]
        exact Finset.filter_subset _ S
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i hi
        · simp only [H, Fin.snoc_last, Finset.mem_sdiff]
          exact And.left
        · simp only [H, Fin.snoc_castSucc]
          intro hv
          exact h𝓕sub (hH'sub j hv)
      · intro hvS
        by_cases hv𝓕 : v ∈ 𝓕
        · change v ∈ insert (0 : V) F_sub at hv𝓕
          rw [← hH'union] at hv𝓕
          rcases Finset.mem_biUnion.mp hv𝓕 with ⟨j, _, hvj⟩
          exact ⟨j.castSucc, by simpa [H] using hvj⟩
        · exact ⟨Fin.last (m + 2), by simp [H, S, hvS, hv𝓕]⟩
    · intro h hh
      let h' : Fin (m + 2) → V := fun j ↦ h j.castSucc
      have hh' : ∀ j, h' j ∈ H' j := fun j ↦ by simpa [H, h'] using hh j.castSucc
      let T : Finset V := Finset.univ.image h'
      have hTdim : affineDim F T = m + 1 := hH'dim h' hh'
      have hTH : T ⊆ 𝓕 := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        exact hH'sub j (hh' j)
      have hTne : T.Nonempty := ⟨h' 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      have h𝓕dim : affineDim F 𝓕 = m + 1 := by
        rw [affineDim_eq_finrank_span_of_zero_mem F (Finset.mem_insert_self 0 F_sub),
          hspan_𝓕, hdimU]
      have hlast : h (Fin.last (m + 2)) ∈ S \ 𝓕 := by
        simpa [H] using hh (Fin.last (m + 2))
      have himg : Finset.univ.image h = insert (h (Fin.last (m + 2))) T := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, T, h']
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨Fin.last (m + 2), rfl⟩
          · exact ⟨j.castSucc, rfl⟩
      rw [himg, affineDim_insert_eq_succ_of_isAffineFlat F hflat hTH hTne (hTdim.trans h𝓕dim.symm)
        (Finset.mem_sdiff.mp hlast).1 (Finset.mem_sdiff.mp hlast).2, hTdim]

/-- Any nonempty sub-transversal of an affinely independent `(ℓ + 1)`-tuple has full affine
dimension `|I| - 1`. -/
theorem affineDim_sub_transversal (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]
    {ℓ : ℕ} {h : Fin (ℓ + 1) → V}
    (hh : affineDim F (Finset.univ.image h) = ℓ)
    {I : Finset (Fin (ℓ + 1))} (hI : I.Nonempty) :
    affineDim F (I.image h) = I.card - 1 := by
  have hup : affineDim F (I.image h) ≤ I.card - 1 :=
    (affineDim_le_card_sub_one F (I.image h)).trans (Nat.sub_le_sub_right Finset.card_image_le 1)
  have hunion : Finset.univ.image h = I.image h ∪ (Finset.univ \ I).image h := by
    rw [← Finset.image_union, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
  have hlow : ℓ ≤ affineDim F (I.image h) + (Finset.univ \ I).card := by
    calc
      ℓ = affineDim F (Finset.univ.image h) := hh.symm
      _ = affineDim F (I.image h ∪ (Finset.univ \ I).image h) := by rw [hunion]
      _ ≤ affineDim F (I.image h) + ((Finset.univ \ I).image h).card :=
          affineDim_union_le F _ _
      _ ≤ affineDim F (I.image h) + (Finset.univ \ I).card :=
          Nat.add_le_add_left Finset.card_image_le _
  have hsdiff : (Finset.univ \ I).card = ℓ + 1 - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
  have hIpos : 1 ≤ I.card := Finset.card_pos.mpr hI
  have hIle : I.card ≤ ℓ + 1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  omega

end

end Papers.arxiv_2408_15925
