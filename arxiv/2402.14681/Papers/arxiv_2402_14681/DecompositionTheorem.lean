module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystyna Mruczek-Nasieniewska, Mateusz
   Klonowski, "Decomposition of P{\l}onka sums into direct systems", arXiv:2402.14681,
   https://arxiv.org/abs/2402.14681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14681.PlonkaHomomorphism

import Mathlib.Data.Finset.Card

/-!
# Systems of Isolated Algebras and the Decomposition Theorems

This module formalizes Section 4 of Mruczek-Nasieniewska and Klonowski, *Decomposition of Płonka
sums into direct systems* (`arXiv:2402.14681`).

## Main declarations

- `IsolatedSystem`, `IsolatedSystem.IsNontrivial`: systems of algebras isolated with respect to `M`.
- `IsolatedSystem.directedSystem`, `IsolatedSystem.isInternalPlonkaSum`,
  `IsolatedSystem.plonkaSumEquiv`: canonical direct-system and internal Płonka sum structures of
  an `IsolatedSystem`.
- `decomposition_thm`: every system of isolated algebras induces a direct system whose Płonka sum
  is canonically isomorphic to `M`, so `M` is a non-trivial Płonka sum.
- `first_decomposition_thm_repaired`: every non-trivial Płonka sum with finitely many isolated
  subalgebras admits a system of isolated algebras.
- `isNontrivialPlonkaSum_iff_nonempty_isolatedSystem`,
  `nonempty_isolatedSystem_iff_nontrivial_partitionFunction`: characterization of non-trivial Płonka
  sums and non-trivial partition functions via systems of isolated algebras.

## Source correspondence

- Definition 24 (`def:kanoniczny.system.prosty`): `IsolatedSystem`, `IsolatedSystem.IsNontrivial`,
  `IsolatedSystem.isNontrivial`.
- Theorem 25 (`pierwsze twierdzenie o dekompozycji`): `first_decomposition_thm_repaired`.
- Theorem 26 (`Twierdzenie o dekompozycji`): `IsolatedSystem.directedSystem`,
  `IsolatedSystem.isInternalPlonkaSum`, `IsolatedSystem.plonkaSumEquiv`, `decomposition_thm`.
- Corollary 27 (`wn:decomposition`, first part):
  `isNontrivialPlonkaSum_iff_nonempty_isolatedSystem`.
- Corollary 28 (`wn:decomposition`, second part):
  `nonempty_isolatedSystem_iff_nontrivial_partitionFunction`.

## Formalization notes

Theorem 25 (`pierwsze twierdzenie o dekompozycji`, `main.tex:736`) and Corollaries 27–28
(`wn:decomposition`, `main.tex:787–793`) omit the non-triviality hypothesis on the Płonka sum /
partition function; the repaired statements require `IsNontrivialPlonkaSum` /
`IsNontrivialPartitionFunction`, and `ErrataCounterexamples.lean` refutes the unrepaired statements
on `(ZMod 2, +)`. See `README.md#formalization-notes`.
-/

public section

universe u v u₁ w w'

namespace Papers.arxiv_2402_14681

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section IsolatedSystemDef

/-- A system of algebras isolated with respect to `M` consists of a frame
`frame : IsolatedFrame L M` together with a sound set of P-homomorphisms between its complement
algebras. -/
structure IsolatedSystem {L : Language.{u, v}} [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    (M : Type w) [L.Structure M] [Nonempty M] [Finite (IsoSub L M)] where
  /-- Underlying frame of isolated subalgebras. -/
  frame : IsolatedFrame L M
  /-- Transition homomorphisms between complement algebras `Aᵢ⁻ → Aⱼ⁻` (`i ≤ j`). -/
  hom : ∀ ⦃i j : frame.Elem⦄, i ≤ j → frame.compSub hAr i →[L] frame.compSub hAr j
  /-- Proof that `hom` forms a sound set of P-homomorphisms. -/
  sound : IsSoundPHomSet hAr frame hom

/-- A system of isolated algebras is non-trivial iff its index set has two distinct elements. -/
@[expose] def IsolatedSystem.IsNontrivial {L : Language.{u, v}} [IsEmpty L.Constants]
    {hAr : HasArityGE2 L} {M : Type w} [L.Structure M] [Nonempty M] [Finite (IsoSub L M)]
    (S : IsolatedSystem hAr M) : Prop :=
  ∃ i j : S.frame.Elem, i ≠ j

/-- Every `IsolatedSystem` is automatically non-trivial by frame condition F1. -/
theorem IsolatedSystem.isNontrivial {L : Language.{u, v}} [IsEmpty L.Constants]
    {hAr : HasArityGE2 L} {M : Type w} [L.Structure M] [Nonempty M] [Finite (IsoSub L M)]
    (S : IsolatedSystem hAr M) : S.IsNontrivial :=
  exists_pair_ne S.frame.Elem

theorem IsolatedSystem.directedSystem {L : Language.{u, v}} [IsEmpty L.Constants]
    {hAr : HasArityGE2 L} {M : Type w} [L.Structure M] [Nonempty M] [Finite (IsoSub L M)]
    (S : IsolatedSystem hAr M) :
    DirectedSystem (fun i ↦ S.frame.compSub hAr i) (fun _ _ h ↦ S.hom h) :=
  S.sound.directedSystem

theorem IsolatedSystem.isPHom {L : Language.{u, v}} [IsEmpty L.Constants]
    {hAr : HasArityGE2 L} {M : Type w} [L.Structure M] [Nonempty M] [Finite (IsoSub L M)]
    (S : IsolatedSystem hAr M) {i j : S.frame.Elem} (hij : i ≤ j) :
    IsPHom (S.frame.compSub hAr) (S.hom hij) :=
  IsSoundPHomSet.isPHom hAr S.sound hij

end IsolatedSystemDef

section Decomposition

/-- Tuple obtained by applying `S.hom` only on coordinates whose least index lies in `T`. -/
private noncomputable def tupleOn {L : Language.{u, v}} [IsEmpty L.Constants]
    {hAr : HasArityGE2 L} {M : Type w} [L.Structure M] [Nonempty M] [Finite (IsoSub L M)]
    (S : IsolatedSystem hAr M) [DecidableEq S.frame.Elem] {k : ℕ} (a : Fin (k + 1) → M)
    (idx : Fin (k + 1) → S.frame.Elem) (ha : ∀ r, a r ∈ S.frame.compSub hAr (idx r))
    (T : Finset S.frame.Elem) : Fin (k + 1) → M :=
  fun r ↦ if idx r ∈ T then (S.hom (Finset.le_sup' idx (Finset.mem_univ r)) ⟨a r, ha r⟩ : M)
    else a r

private lemma tupleOn_funMap_mem {L : Language.{u, v}} [IsEmpty L.Constants]
    {hAr : HasArityGE2 L} {M : Type w} [L.Structure M] [Nonempty M] [Finite (IsoSub L M)]
    (S : IsolatedSystem hAr M) [DecidableEq S.frame.Elem] {k : ℕ} (fn : L.Functions (k + 1))
    (a : Fin (k + 1) → M) (idx : Fin (k + 1) → S.frame.Elem)
    (ha : ∀ r, a r ∈ S.frame.compSub hAr (idx r))
    (T : Finset S.frame.Elem) (hT : T ⊆ Finset.univ.image idx) :
    ∃ p : S.frame.Elem, Finset.sup' Finset.univ Finset.univ_nonempty idx ≤ p ∧
      funMap fn (tupleOn S a idx ha T) ∈ S.frame.compSub hAr p := by
  let j := Finset.sup' Finset.univ Finset.univ_nonempty idx
  by_cases hTne : T.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hTne
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp (hT hi₀)
    refine compSub_iUnion_funMap_mem hAr S.frame j fn (tupleOn S a idx ha T) ⟨r₀, j, le_rfl, ?_⟩
    have hmem : idx r₀ ∈ T := hr₀ ▸ hi₀
    simp only [tupleOn, hmem, ↓reduceIte]
    exact (S.hom (Finset.le_sup' idx (Finset.mem_univ r₀)) ⟨a r₀, ha r₀⟩).2
  · rw [Finset.not_nonempty_iff_eq_empty] at hTne
    subst hTne
    have h0 : tupleOn S a idx ha ∅ = a := funext fun r ↦ by
      simp only [tupleOn, Finset.notMem_empty, ↓reduceIte]
    rw [h0]
    refine ⟨j, le_rfl, ?_⟩
    rw [S.frame.mem_compSub_iff]
    refine ⟨?_, fun m hmj hmem ↦ ?_⟩
    · refine j.1.toSubstructure.fun_mem fn a fun r ↦ ?_
      exact (Finset.le_sup' idx (Finset.mem_univ r)) (S.frame.compSub_le hAr (idx r) (ha r))
    · have hle : j ≤ m := Finset.sup'_le _ _ fun r _ ↦ by
        rw [← (S.frame.mem_compSub_iff_leastIdx hAr (idx r) (a r)).mp (ha r)]
        exact S.frame.leastIdx_le_of_mem (m.1.isIsolated.mem_of_funMap_mem fn a hmem r)
      exact absurd hle (not_le_of_gt hmj)

private lemma tupleOn_step {L : Language.{u, v}} [IsEmpty L.Constants]
    {hAr : HasArityGE2 L} {M : Type w} [L.Structure M] [Nonempty M] [Finite (IsoSub L M)]
    (S : IsolatedSystem hAr M) [DecidableEq S.frame.Elem] {k : ℕ} (fn : L.Functions (k + 1))
    (a : Fin (k + 1) → M) (idx : Fin (k + 1) → S.frame.Elem)
    (ha : ∀ r, a r ∈ S.frame.compSub hAr (idx r))
    {T : Finset S.frame.Elem} (hT : T ⊆ Finset.univ.image idx)
    {i : S.frame.Elem} (hi : i ∈ Finset.univ.image idx) (hiT : i ∉ T) :
    funMap fn (tupleOn S a idx ha (insert i T)) = funMap fn (tupleOn S a idx ha T) := by
  let j := Finset.sup' Finset.univ Finset.univ_nonempty idx
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hi
  have hij : i ≤ j := hr₀ ▸ Finset.le_sup' idx (Finset.mem_univ r₀)
  rcases eq_or_lt_of_le hij with hij_eq | hij_lt
  · congr 1
    funext r
    by_cases hr : idx r = i
    · have hid : (S.hom (Finset.le_sup' idx (Finset.mem_univ r)) ⟨a r, ha r⟩ : M) = a r :=
        (S.isPHom _).2.1 (hr.trans hij_eq) ⟨a r, ha r⟩
      have hmem : idx r ∈ insert i T := Finset.mem_insert.mpr (Or.inl hr)
      have hnmem : idx r ∉ T := fun h ↦ hiT (hr ▸ h)
      simp only [tupleOn, hmem, hnmem, ↓reduceIte, hid]
    · simp only [tupleOn, Finset.mem_insert, hr, false_or]
  · have hstep : ∀ r : Fin (k + 1),
        piecewiseFun (S.hom hij) (tupleOn S a idx ha T r) =
          tupleOn S a idx ha (insert i T) r := fun r ↦ by
      by_cases hr : idx r = i
      · have har : tupleOn S a idx ha T r = a r := by
          simp only [tupleOn, hr, hiT, ↓reduceIte]
        rw [har, piecewiseFun_of_mem _ (hr ▸ ha r)]
        simp only [tupleOn, Finset.mem_insert, hr, true_or, ↓reduceIte]
        subst hr
        rfl
      · have hnot : tupleOn S a idx ha T r ∉ S.frame.compSub hAr i := by
          by_cases hmem : idx r ∈ T
          · have hval : tupleOn S a idx ha T r =
                (S.hom (Finset.le_sup' idx (Finset.mem_univ r)) ⟨a r, ha r⟩ : M) := by
              simp only [tupleOn, hmem, ↓reduceIte]
            rw [hval]
            exact Set.disjoint_right.mp (S.frame.compSub_pairwise_disjoint hAr (ne_of_lt hij_lt))
              (S.hom (Finset.le_sup' idx (Finset.mem_univ r)) ⟨a r, ha r⟩).2
          · have hval : tupleOn S a idx ha T r = a r := by
              simp only [tupleOn, hmem, ↓reduceIte]
            rw [hval]
            exact Set.disjoint_right.mp (S.frame.compSub_pairwise_disjoint hAr (Ne.symm hr)) (ha r)
        rw [piecewiseFun_of_not_mem _ hnot]
        simp only [tupleOn, Finset.mem_insert, hr, false_or]
    have hph := (S.isPHom hij).2.2 hij_lt fn (tupleOn S a idx ha T)
      (tupleOn_funMap_mem S fn a idx ha T hT)
    have hfun : (fun r ↦ piecewiseFun (S.hom hij) (tupleOn S a idx ha T r)) =
        tupleOn S a idx ha (insert i T) := funext hstep
    exact (hph.trans (congrArg (funMap fn) hfun)).symm

/-- Every `IsolatedSystem` induces an `IsInternalPlonkaSum` decomposition of `M`. -/
theorem IsolatedSystem.isInternalPlonkaSum {L : Language.{u, v}}
    [IsEmpty L.Constants] {hAr : HasArityGE2 L} {M : Type w} [L.Structure M] [Nonempty M]
    [Finite (IsoSub L M)] (S : IsolatedSystem hAr M) :
    IsInternalPlonkaSum (fun i ↦ S.frame.compSub hAr i) (fun _ _ hij ↦ S.hom hij) where
  nonempty_idx := ⟨⊤⟩
  nonempty_comp i :=
    let ⟨x, hx⟩ := S.frame.compSub_nonempty hAr i
    ⟨⟨x, hx⟩⟩
  pairwise_disjoint := S.frame.compSub_pairwise_disjoint hAr
  iUnion_eq_univ := S.frame.iUnion_compSub_eq_univ hAr
  directed := S.directedSystem
  funMap_eq {k} fn a idx ha := by
    classical
    let img : Finset S.frame.Elem := Finset.univ.image idx
    suffices h : ∀ T : Finset S.frame.Elem, T ⊆ img →
        funMap fn (tupleOn S a idx ha T) = funMap fn a by
      have hfull := h img Finset.Subset.rfl
      have himg : tupleOn S a idx ha img = fun r ↦
          (S.hom (Finset.le_sup' idx (Finset.mem_univ r)) ⟨a r, ha r⟩ : M) := funext fun r ↦ by
        have hmem : idx r ∈ img := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
        simp only [tupleOn, hmem, ↓reduceIte]
      rw [himg] at hfull
      exact hfull.symm
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      have h0 : tupleOn S a idx ha ∅ = a := funext fun r ↦ by
        simp only [tupleOn, Finset.notMem_empty, ↓reduceIte]
      rw [h0]
    | @insert i T hiT ih =>
      intro hsub
      have hi : i ∈ img := hsub (Finset.mem_insert_self i T)
      have hT : T ⊆ img := Finset.Subset.trans (Finset.subset_insert i T) hsub
      exact (tupleOn_step S fn a idx ha hT hi hiT).trans (ih hT)

/-- Canonical `L`-isomorphism from `PlonkaSum` over `S`'s complement algebras to `M`. -/
@[expose] noncomputable def IsolatedSystem.plonkaSumEquiv {L : Language.{u, v}} [L.IsAlgebraic]
    [IsEmpty L.Constants] {hAr : HasArityGE2 L} {M : Type w} [L.Structure M] [Nonempty M]
    [Finite (IsoSub L M)] (S : IsolatedSystem hAr M) :
    let _ := S.directedSystem
    PlonkaSum (fun i : S.frame.Elem ↦ S.frame.compSub hAr i) (fun _ _ hij ↦ S.hom hij) ≃[L] M :=
  let _ := S.isInternalPlonkaSum.nonempty_comp
  S.isInternalPlonkaSum.plonkaSumEquiv

/-- Any system of algebras isolated with respect to `M` yields an internal Płonka sum
decomposition on its complement algebras, a canonical `L`-isomorphism from the induced Płonka sum
to `M`, and witnesses that `M` is a non-trivial Płonka sum. -/
theorem decomposition_thm {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty L.Constants]
    {hAr : HasArityGE2 L} {M : Type w} [L.Structure M] [Nonempty M] [Finite (IsoSub L M)]
    (S : IsolatedSystem hAr M) :
    IsInternalPlonkaSum (fun i ↦ S.frame.compSub hAr i) (fun _ _ hij ↦ S.hom hij) ∧
      Nonempty (let _ := S.directedSystem
        PlonkaSum (fun i : S.frame.Elem ↦ S.frame.compSub hAr i)
          (fun _ _ hij ↦ S.hom hij) ≃[L] M) ∧
      IsNontrivialPlonkaSum L M := by
  let _ := S.directedSystem
  let _ := S.isInternalPlonkaSum.nonempty_comp
  exact ⟨S.isInternalPlonkaSum, ⟨S.plonkaSumEquiv⟩,
    isNontrivialPlonkaSum_of_equiv_plonkaSum S.plonkaSumEquiv⟩

end Decomposition

section Transport

variable {L : Language.{u, v}}

private def isoSubEquivOfEquiv {N : Type w'} {M : Type w} [L.Structure N] [L.Structure M]
    (e : N ≃[L] M) : IsoSub L N ≃o IsoSub L M where
  toFun B :=
    { toSubstructure := B.toSubstructure.map e.toHom
      isIsolated := isIsolated_of_mem_of_funMap_mem
        (by
          obtain ⟨b, hb⟩ := B.isIsolated.nonempty
          exact ⟨e b, b, hb, rfl⟩)
        (fun {n} fn a hfa i ↦ by
          obtain ⟨x, hxB, hx_eq⟩ := (Substructure.mem_map).mp hfa
          have hfx : funMap fn (fun r ↦ e.symm (a r)) = x := by
            calc funMap fn (fun r ↦ e.symm (a r))
                = e.symm (funMap fn a) := (e.symm.toHom.map_fun fn a).symm
              _ = e.symm (e x) := congrArg e.symm hx_eq.symm
              _ = x := e.symm_apply_apply x
          have har : e.symm (a i) ∈ B.toSubstructure :=
            B.isIsolated.mem_of_funMap_mem fn (fun r ↦ e.symm (a r)) (hfx ▸ hxB) i
          exact (Substructure.mem_map).mpr ⟨e.symm (a i), har, e.apply_symm_apply (a i)⟩) }
  invFun C :=
    { toSubstructure := C.toSubstructure.map e.symm.toHom
      isIsolated := isIsolated_of_mem_of_funMap_mem
        (by
          obtain ⟨c, hc⟩ := C.isIsolated.nonempty
          exact ⟨e.symm c, c, hc, rfl⟩)
        (fun {n} fn a hfa i ↦ by
          obtain ⟨y, hyC, hy_eq⟩ := (Substructure.mem_map).mp hfa
          have hfy : funMap fn (fun r ↦ e (a r)) = y := by
            calc funMap fn (fun r ↦ e (a r))
                = e (funMap fn a) := (e.toHom.map_fun fn a).symm
              _ = e (e.symm y) := congrArg e hy_eq.symm
              _ = y := e.apply_symm_apply y
          have har : e (a i) ∈ C.toSubstructure :=
            C.isIsolated.mem_of_funMap_mem fn (fun r ↦ e (a r)) (hfy ▸ hyC) i
          exact (Substructure.mem_map).mpr ⟨e (a i), har, e.symm_apply_apply (a i)⟩) }
  left_inv B := IsoSub.ext (by
    ext x
    simp only [Substructure.mem_map, Equiv.coe_toHom]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
      rw [← hzx, e.symm_apply_apply]
      exact hz
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩)
  right_inv C := IsoSub.ext (by
    ext y
    simp only [Substructure.mem_map, Equiv.coe_toHom]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzy⟩
      rw [← hzy, e.apply_symm_apply]
      exact hz
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩)
  map_rel_iff' {B₁ B₂} := by
    constructor
    · intro h x hx
      have hx' : e x ∈ B₂.toSubstructure.map e.toHom := h ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := (Substructure.mem_map).mp hx'
      exact (e.injective hzx) ▸ hz
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := (Substructure.mem_map).mp hy
      exact ⟨x, h hx, rfl⟩

private def frameMapEquiv {N : Type w'} {M : Type w} [L.Structure N] [L.Structure M]
    [Nonempty N] [Nonempty M] (e : N ≃[L] M) (F : IsolatedFrame L N) :
    IsolatedFrame L M where
  carrier := (isoSubEquivOfEquiv e) '' F.carrier
  nontrivial := by
    obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := F.nontrivial
    exact ⟨isoSubEquivOfEquiv e B₁, ⟨B₁, hB₁, rfl⟩, isoSubEquivOfEquiv e B₂, ⟨B₂, hB₂, rfl⟩,
      fun h ↦ hne ((isoSubEquivOfEquiv e).injective h)⟩
  exists_sup := by
    rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩
    obtain ⟨B₃, hB₃, h13, h23, hmin⟩ := F.exists_sup B₁ hB₁ B₂ hB₂
    refine ⟨isoSubEquivOfEquiv e B₃, ⟨B₃, hB₃, rfl⟩,
      (isoSubEquivOfEquiv e).map_rel_iff.mpr h13,
      (isoSubEquivOfEquiv e).map_rel_iff.mpr h23, ?_⟩
    rintro _ ⟨D, hD, rfl⟩ h1D h2D
    exact (isoSubEquivOfEquiv e).map_rel_iff.mpr
      (hmin D hD ((isoSubEquivOfEquiv e).map_rel_iff.mp h1D)
        ((isoSubEquivOfEquiv e).map_rel_iff.mp h2D))
  top_mem := by
    refine ⟨⊤, F.top_mem, IsoSub.ext ?_⟩
    ext y
    change y ∈ (⊤ : L.Substructure N).map e.toHom ↔ y ∈ (⊤ : L.Substructure M)
    rw [Substructure.mem_map]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm y, trivial, e.apply_symm_apply y⟩⟩
  iInf_mem {m} g C hC := by
    let φ := isoSubEquivOfEquiv e
    let fN : Fin (m + 1) → F.carrier := fun r ↦ ⟨(g r).2.choose, (g r).2.choose_spec.1⟩
    have hfN : ∀ r, φ (fN r).1 = (g r).1 := fun r ↦ (g r).2.choose_spec.2
    let C' := φ.symm C
    have hC' : (C' : Set N) = ⋂ r : Fin (m + 1), ((fN r).1 : Set N) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_iInter]
      have hxC : x ∈ C' ↔ e x ∈ (C : Set M) := by
        change x ∈ C.toSubstructure.map e.symm.toHom ↔ e x ∈ (C : Set M)
        rw [Substructure.mem_map]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hy_eq : e x = y := by
            calc e x = e (e.symm y) := congrArg e hyx.symm
              _ = y := e.apply_symm_apply y
          rwa [hy_eq]
        · intro hx
          exact ⟨e x, hx, e.symm_apply_apply x⟩
      rw [hxC, hC, Set.mem_iInter]
      constructor
      · intro hx r
        have hxr := hx r
        rw [← hfN r] at hxr
        obtain ⟨z, hz, hzx⟩ := hxr
        exact (e.injective hzx) ▸ hz
      · intro hx r
        rw [← hfN r]
        exact ⟨x, hx r, rfl⟩
    refine ⟨C', F.iInf_mem fN C' hC', ?_⟩
    exact φ.apply_symm_apply C

private lemma mem_compSub_frameMapEquiv [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    {N : Type w'} {M : Type w} [L.Structure N] [L.Structure M] [Nonempty N] [Nonempty M]
    [Finite (IsoSub L N)] [Finite (IsoSub L M)]
    (e : N ≃[L] M) (F : IsolatedFrame L N) (i : F.Elem)
    (hi : isoSubEquivOfEquiv e i.1 ∈ (frameMapEquiv e F).carrier := ⟨i.1, i.2, rfl⟩)
    (y : M) :
    y ∈ (frameMapEquiv e F).compSub hAr ⟨isoSubEquivOfEquiv e i.1, hi⟩ ↔
      y ∈ (F.compSub hAr i).map e.toHom := by
  rw [IsolatedFrame.mem_compSub_iff, Substructure.mem_map]
  constructor
  · rintro ⟨hyi, hmin⟩
    obtain ⟨x, hx, rfl⟩ := hyi
    refine ⟨x, (F.mem_compSub_iff hAr i x).mpr ⟨hx, fun j hji hxj ↦ ?_⟩, rfl⟩
    let jM : (frameMapEquiv e F).Elem := ⟨isoSubEquivOfEquiv e j.1, j.1, j.2, rfl⟩
    have hjM_lt : jM < ⟨isoSubEquivOfEquiv e i.1, hi⟩ :=
      (isoSubEquivOfEquiv e).lt_iff_lt.mpr hji
    exact hmin jM hjM_lt ⟨x, hxj, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [F.mem_compSub_iff] at hx
    refine ⟨⟨x, hx.1, rfl⟩, fun jM hjM hxM ↦ ?_⟩
    obtain ⟨B, hBF, hBeq⟩ := jM.2
    let j : F.Elem := ⟨B, hBF⟩
    have hj_lt : j < i := by
      have hlt' : isoSubEquivOfEquiv e B < isoSubEquivOfEquiv e i.1 := by
        change (⟨isoSubEquivOfEquiv e B, ⟨B, hBF, rfl⟩⟩ : (frameMapEquiv e F).Elem) <
          ⟨isoSubEquivOfEquiv e i.1, hi⟩
        simpa [hBeq] using hjM
      exact (isoSubEquivOfEquiv e).lt_iff_lt.mp hlt'
    have hxj : e x ∈ (isoSubEquivOfEquiv e B : IsoSub L M) := by
      have hxM' : e x ∈ (jM.1 : IsoSub L M) := hxM
      rwa [← hBeq] at hxM'
    obtain ⟨z, hz, hzx⟩ := hxj
    exact hx.2 j hj_lt ((e.injective hzx) ▸ hz)

private lemma compSub_frameMapEquiv [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    {N : Type w'} {M : Type w} [L.Structure N] [L.Structure M] [Nonempty N] [Nonempty M]
    [Finite (IsoSub L N)] [Finite (IsoSub L M)]
    (e : N ≃[L] M) (F : IsolatedFrame L N) (i : F.Elem)
    (hi : isoSubEquivOfEquiv e i.1 ∈ (frameMapEquiv e F).carrier := ⟨i.1, i.2, rfl⟩) :
    (frameMapEquiv e F).compSub hAr ⟨isoSubEquivOfEquiv e i.1, hi⟩ =
      (F.compSub hAr i).map e.toHom :=
  Substructure.ext (mem_compSub_frameMapEquiv hAr e F i hi)

private def subHomOfEq {M : Type w} [L.Structure M] {A B : L.Substructure M} (h : A = B) :
    A →[L] B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  map_fun' _ _ := rfl
  map_rel' _ _ hrel := hrel

private noncomputable def mapSubHom {N : Type w'} {M : Type w} [L.Structure N] [L.Structure M]
    (e : N ≃[L] M) (A : L.Substructure N) : A ≃[L] A.map e.toHom :=
  e.toEmbedding.substructureEquivMap A

private lemma isPHom_conj [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    {N : Type w'} {M : Type w} [L.Structure N] [L.Structure M] [Nonempty N] [Nonempty M]
    [Finite (IsoSub L N)] [Finite (IsoSub L M)]
    (e : N ≃[L] M) {F : IsolatedFrame L N} {FM : IsolatedFrame L M}
    (eF : F.Elem ≃o FM.Elem)
    (hcomp : ∀ iM : FM.Elem, FM.compSub hAr iM = (F.compSub hAr (eF.symm iM)).map e.toHom)
    {ψ : ∀ ⦃i j : F.Elem⦄, i ≤ j → F.compSub hAr i →[L] F.compSub hAr j}
    (hψ : ∀ {i j : F.Elem} (hij : i ≤ j), IsPHom (F.compSub hAr) (ψ hij))
    {iM jM : FM.Elem} (hijM : iM ≤ jM) :
    let φM : FM.compSub hAr iM →[L] FM.compSub hAr jM :=
      (subHomOfEq (hcomp jM).symm).comp
        (((mapSubHom e (F.compSub hAr (eF.symm jM))).toHom.comp (ψ (eF.symm.monotone hijM))).comp
          ((mapSubHom e (F.compSub hAr (eF.symm iM))).symm.toHom.comp
            (subHomOfEq (hcomp iM))))
    IsPHom (FM.compSub hAr) φM := by
  intro φM
  have mem_iff : ∀ (kM : FM.Elem) (y : M),
      y ∈ FM.compSub hAr kM ↔ y ∈ (F.compSub hAr (eF.symm kM)).map e.toHom := fun kM y ↦
    SetLike.ext_iff.mp (hcomp kM) y
  refine ⟨hijM, ?_, ?_⟩
  · intro hEqM xM
    have hEqN : eF.symm iM = eF.symm jM := congrArg eF.symm hEqM
    have hx' : xM.1 ∈ (F.compSub hAr (eF.symm iM)).map e.toHom :=
      (mem_iff iM xM.1).mp xM.2
    have hxN : e.symm xM.1 ∈ F.compSub hAr (eF.symm iM) := by
      obtain ⟨y, hy, hyx⟩ := (Substructure.mem_map).mp hx'
      have hy_eq : e.symm xM.1 = y := by
        calc e.symm xM.1 = e.symm (e y) := congrArg e.symm hyx.symm
          _ = y := e.symm_apply_apply y
      rwa [hy_eq]
    have h1 := (hψ (eF.symm.monotone hijM)).2.1 hEqN ⟨e.symm xM.1, hxN⟩
    have hsymm_eq : (mapSubHom e (F.compSub hAr (eF.symm iM))).symm
        (subHomOfEq (hcomp iM) xM) = ⟨e.symm xM.1, hxN⟩ := by
      apply (mapSubHom e (F.compSub hAr (eF.symm iM))).injective
      apply Subtype.ext
      rw [(mapSubHom e (F.compSub hAr (eF.symm iM))).apply_symm_apply]
      change xM.1 = e (e.symm xM.1)
      exact (e.apply_symm_apply xM.1).symm
    have hφval : (φM xM : M) = e (ψ (eF.symm.monotone hijM) ⟨e.symm xM.1, hxN⟩) := by
      change e (ψ (eF.symm.monotone hijM) ((mapSubHom e (F.compSub hAr (eF.symm iM))).symm
        (subHomOfEq (hcomp iM) xM))) = _
      rw [hsymm_eq]
    rw [hφval, h1, e.apply_symm_apply]
  · intro hltM n fn a ⟨kM, hjkM, hmemM⟩
    have hltN : eF.symm iM < eF.symm jM := eF.symm.lt_iff_lt.mpr hltM
    have hjkN : eF.symm jM ≤ eF.symm kM := eF.symm.monotone hjkM
    let aN : Fin n → N := fun r ↦ e.symm (a r)
    have hmemN : funMap fn aN ∈ F.compSub hAr (eF.symm kM) := by
      have hm'' := (mem_iff kM (funMap fn a)).mp hmemM
      obtain ⟨y, hy, hyx⟩ := (Substructure.mem_map).mp hm''
      have hfa : funMap fn aN = y := by
        calc funMap fn aN = e.symm (funMap fn a) := (e.symm.map_fun fn a).symm
          _ = e.symm (e y) := congrArg e.symm hyx.symm
          _ = y := e.symm_apply_apply y
      rwa [hfa]
    have hpiece : ∀ r : Fin n,
        piecewiseFun φM (a r) = e (piecewiseFun (ψ (eF.symm.monotone hijM)) (aN r)) :=
      fun r ↦ by
        by_cases har : a r ∈ FM.compSub hAr iM
        · have harN : aN r ∈ F.compSub hAr (eF.symm iM) := by
            have h' := (mem_iff iM (a r)).mp har
            obtain ⟨y, hy, hyx⟩ := (Substructure.mem_map).mp h'
            have : aN r = y := by
              calc aN r = e.symm (a r) := rfl
                _ = e.symm (e y) := congrArg e.symm hyx.symm
                _ = y := e.symm_apply_apply y
            rwa [this]
          rw [piecewiseFun_of_mem _ har, piecewiseFun_of_mem _ harN]
          have hsymm_eq : (mapSubHom e (F.compSub hAr (eF.symm iM))).symm
              (subHomOfEq (hcomp iM) ⟨a r, har⟩) = ⟨aN r, harN⟩ := by
            apply (mapSubHom e (F.compSub hAr (eF.symm iM))).injective
            apply Subtype.ext
            rw [(mapSubHom e (F.compSub hAr (eF.symm iM))).apply_symm_apply]
            change a r = e (e.symm (a r))
            exact (e.apply_symm_apply (a r)).symm
          change e (ψ (eF.symm.monotone hijM) ((mapSubHom e (F.compSub hAr (eF.symm iM))).symm
            (subHomOfEq (hcomp iM) ⟨a r, har⟩))) = e (ψ (eF.symm.monotone hijM) ⟨aN r, harN⟩)
          rw [hsymm_eq]
        · have harN : aN r ∉ F.compSub hAr (eF.symm iM) := fun h ↦ by
            apply har
            refine (mem_iff iM (a r)).mpr ?_
            exact (Substructure.mem_map).mpr ⟨aN r, h, e.apply_symm_apply (a r)⟩
          rw [piecewiseFun_of_not_mem _ har, piecewiseFun_of_not_mem _ harN, e.apply_symm_apply]
    have hN := (hψ (eF.symm.monotone hijM)).2.2 hltN fn aN ⟨eF.symm kM, hjkN, hmemN⟩
    have hlhs : funMap fn a = e (funMap fn aN) := by
      rw [e.map_fun]
      congr 1
      funext r
      exact (e.apply_symm_apply (a r)).symm
    rw [hlhs, hN, e.map_fun]
    congr 1
    funext r
    exact (hpiece r).symm

/-- Every non-trivial Płonka sum with finitely many isolated subalgebras admits a system of
isolated algebras (repaired statement requiring `IsNontrivialPlonkaSum`; see
`README.md#formalization-notes`). -/
theorem first_decomposition_thm_repaired {L : Language.{u, v}} [L.IsAlgebraic]
    [IsEmpty L.Constants] {M : Type w} [L.Structure M] [Nonempty M]
    (hAr : HasArityGE2 L) [Finite (IsoSub L M)]
    (hnt : IsNontrivialPlonkaSum L M) :
    Nonempty (IsolatedSystem hAr M) := by
  classical
  rcases hnt with ⟨ι, hsem, hnt_ι, C, f, hdec⟩
  let _ := hdec.nonempty_comp
  let _ := hdec.directed
  let PS := PlonkaSum (fun i ↦ C i) (fun _ _ hij ↦ f hij)
  let e : PS ≃[L] M := hdec.plonkaSumEquiv
  have hfinPS : Finite (IsoSub L PS) := Finite.of_equiv (IsoSub L M) (isoSubEquivOfEquiv e).symm
  let _ : Finite (IsoSub L PS) := hfinPS
  let FPS : IsolatedFrame L PS := ds_to_saf_3_repaired (L := L) (G := fun i ↦ C i)
    (f := fun _ _ hij ↦ f hij) hfinPS
  let eι : ι ≃o FPS.Elem := ds_to_saf_3_repaired_orderIso (L := L) (G := fun i ↦ C i)
    (f := fun _ _ hij ↦ f hij) hfinPS
  have hcomp_eq : ∀ k : FPS.Elem,
      FPS.compSub hAr k = PlonkaSum.component (fun i ↦ C i) (fun _ _ hij ↦ f hij) (eι.symm k) :=
    fun k ↦ by
      ext x
      rw [FPS.mem_compSub_iff, PlonkaSum.mem_component_iff]
      have hk : k.1 = coneIsoSub (eι.symm k) := by
        have h1 : (eι (eι.symm k)).1 = coneIsoSub (eι.symm k) :=
          ds_to_saf_3_repaired_orderIso_apply (L := L) (G := fun i ↦ C i)
            (f := fun _ _ hij ↦ f hij) hfinPS (eι.symm k)
        rwa [eι.apply_symm_apply k] at h1
      have hxk : x ∈ k.1 ↔ x.fst ≤ eι.symm k := by
        rw [hk]
        exact Iff.rfl
      rw [hxk]
      constructor
      · rintro ⟨hxle, hmin⟩
        by_contra hne
        have hlt : x.fst < eι.symm k := lt_of_le_of_ne hxle hne
        have hk' : eι x.fst < k := by
          have : eι x.fst < eι (eι.symm k) := eι.strictMono hlt
          simpa only [OrderIso.apply_symm_apply] using this
        have hx_in : x ∈ (eι x.fst).1 := by
          change x ∈ (eι x.fst).1.toSubstructure
          rw [show (eι x.fst).1 = coneIsoSub x.fst from
            ds_to_saf_3_repaired_orderIso_apply (L := L) (G := fun i ↦ C i)
              (f := fun _ _ hij ↦ f hij) hfinPS x.fst]
          exact le_rfl
        exact hmin (eι x.fst) hk' hx_in
      · intro hxfst
        have hk_eq : k = eι x.fst := by
          rw [hxfst, eι.apply_symm_apply]
        rw [hxfst]
        refine ⟨le_rfl, fun j hjk hxj ↦ ?_⟩
        have hjeq : j.1 = coneIsoSub (eι.symm j) := by
          have h1 : (eι (eι.symm j)).1 = coneIsoSub (eι.symm j) :=
            ds_to_saf_3_repaired_orderIso_apply (L := L) (G := fun i ↦ C i)
              (f := fun _ _ hij ↦ f hij) hfinPS (eι.symm j)
          rwa [eι.apply_symm_apply j] at h1
        have hle : x.fst ≤ eι.symm j := by
          change x ∈ j.1.toSubstructure at hxj
          rw [hjeq] at hxj
          exact hxj
        have hjlt : eι.symm j < x.fst := by
          have hjk' : j < eι x.fst := hk_eq ▸ hjk
          have : eι.symm j < eι.symm (eι x.fst) := eι.symm.strictMono hjk'
          simpa only [OrderIso.symm_apply_apply] using this
        exact absurd hle (not_le_of_gt hjlt)
  let ψPS : ∀ ⦃i j : FPS.Elem⦄, i ≤ j → FPS.compSub hAr i →[L] FPS.compSub hAr j :=
    fun i j hij ↦
      (subHomOfEq (hcomp_eq j).symm).comp
        ((PlonkaSum.componentMap (eι.symm.monotone hij)).comp (subHomOfEq (hcomp_eq i)))
  have hdsPS : DirectedSystem (fun i ↦ FPS.compSub hAr i) (fun _ _ h ↦ ψPS h) :=
    { map_self := fun i x ↦ by
        apply Subtype.ext
        change ((PlonkaSum.componentMap (eι.symm.monotone (le_refl i))
          ⟨x.1, (hcomp_eq i) ▸ x.2⟩ : PlonkaSum.component _ _ (eι.symm i)) : PS) = x.1
        exact congrArg Subtype.val (PlonkaSum.componentMap_directedSystem.map_self
          (⟨x.1, (hcomp_eq i) ▸ x.2⟩ : PlonkaSum.component _ _ (eι.symm i)))
      map_map := fun k j i hij hjk x ↦ by
        apply Subtype.ext
        change ((PlonkaSum.componentMap (eι.symm.monotone hjk)
          (PlonkaSum.componentMap (eι.symm.monotone hij) ⟨x.1, (hcomp_eq i) ▸ x.2⟩) :
            PlonkaSum.component _ _ (eι.symm k)) : PS) =
          (PlonkaSum.componentMap (eι.symm.monotone (hij.trans hjk))
            ⟨x.1, (hcomp_eq i) ▸ x.2⟩ : PlonkaSum.component _ _ (eι.symm k))
        exact congrArg Subtype.val
          (PlonkaSum.componentMap_directedSystem.map_map
            (eι.symm.monotone hij) (eι.symm.monotone hjk)
            (⟨x.1, (hcomp_eq i) ▸ x.2⟩ : PlonkaSum.component _ _ (eι.symm i))) }
  have hphPS : ∀ {i j : FPS.Elem} (hij : i ≤ j), IsPHom (FPS.compSub hAr) (ψPS hij) :=
    fun {i j} hij ↦ by
      have hdir := directSystem_hom_isPHom (G := fun i ↦ C i) (f := fun _ _ h ↦ f h)
        (eι.symm.monotone hij)
      refine ⟨hij, ?_, ?_⟩
      · rintro rfl x
        exact hdir.2.1 rfl ⟨x.1, (hcomp_eq i) ▸ x.2⟩
      · intro hlt n fn a ⟨k, hjk, hak⟩
        have hpiece : ∀ r : Fin n, piecewiseFun (ψPS hij) (a r) =
            piecewiseFun (PlonkaSum.componentMap (eι.symm.monotone hij)) (a r) := fun r ↦ by
          by_cases hr : a r ∈ FPS.compSub hAr i
          · have hr' : a r ∈ PlonkaSum.component (fun i ↦ C i) (fun _ _ h ↦ f h) (eι.symm i) :=
              (hcomp_eq i) ▸ hr
            rw [piecewiseFun_of_mem _ hr, piecewiseFun_of_mem _ hr']
            rfl
          · have hr' : a r ∉ PlonkaSum.component (fun i ↦ C i) (fun _ _ h ↦ f h) (eι.symm i) :=
              (hcomp_eq i) ▸ hr
            rw [piecewiseFun_of_not_mem _ hr, piecewiseFun_of_not_mem _ hr']
        simp only [hpiece]
        exact hdir.2.2 (eι.symm.lt_iff_lt.mpr hlt) fn a
          ⟨eι.symm k, eι.symm.monotone hjk, (hcomp_eq k) ▸ hak⟩
  let FM := frameMapEquiv e FPS
  let eF : FPS.Elem ≃o FM.Elem :=
    { toFun := fun i ↦ ⟨isoSubEquivOfEquiv e i.1, i.1, i.2, rfl⟩
      invFun := fun iM ↦ ⟨iM.2.choose, iM.2.choose_spec.1⟩
      left_inv := fun i ↦ Subtype.ext ((isoSubEquivOfEquiv e).injective
        (⟨i.1, i.2, rfl⟩ : isoSubEquivOfEquiv e i.1 ∈ FM.carrier).choose_spec.2)
      right_inv := fun iM ↦ Subtype.ext iM.2.choose_spec.2
      map_rel_iff' := fun {a b} ↦ (isoSubEquivOfEquiv e).map_rel_iff }
  have heF_eq : ∀ iM : FM.Elem, isoSubEquivOfEquiv e (eF.symm iM).1 = iM.1 :=
    fun iM ↦ iM.2.choose_spec.2
  have hcomp_M : ∀ iM : FM.Elem,
      FM.compSub hAr iM = (FPS.compSub hAr (eF.symm iM)).map e.toHom := fun iM ↦ by
    have h1 := compSub_frameMapEquiv hAr e FPS (eF.symm iM)
    have h2 : (⟨isoSubEquivOfEquiv e (eF.symm iM).1, ⟨(eF.symm iM).1, (eF.symm iM).2, rfl⟩⟩ :
        FM.Elem) = iM := Subtype.ext (heF_eq iM)
    rwa [h2] at h1
  let ψM : ∀ ⦃iM jM : FM.Elem⦄, iM ≤ jM → FM.compSub hAr iM →[L] FM.compSub hAr jM :=
    fun iM jM hijM ↦
      (subHomOfEq (hcomp_M jM).symm).comp
        (((mapSubHom e (FPS.compSub hAr (eF.symm jM))).toHom.comp
          (ψPS (eF.symm.monotone hijM))).comp
          ((mapSubHom e (FPS.compSub hAr (eF.symm iM))).symm.toHom.comp
            (subHomOfEq (hcomp_M iM))))
  have hdsM : DirectedSystem (fun iM ↦ FM.compSub hAr iM) (fun _ _ h ↦ ψM h) :=
    { map_self := fun iM x ↦ by
        apply Subtype.ext
        have hval : (ψM (le_refl iM) x : M) =
            e (ψPS (eF.symm.monotone (le_refl iM))
              ((mapSubHom e (FPS.compSub hAr (eF.symm iM))).symm
                (subHomOfEq (hcomp_M iM) x))) := rfl
        rw [hval, hdsPS.map_self]
        have hinv := (mapSubHom e (FPS.compSub hAr (eF.symm iM))).apply_symm_apply
          (subHomOfEq (hcomp_M iM) x)
        exact congrArg Subtype.val hinv
      map_map := fun kM jM iM hij hjk x ↦ by
        apply Subtype.ext
        have hstep : ((mapSubHom e (FPS.compSub hAr (eF.symm jM))).symm
            (subHomOfEq (hcomp_M jM) (ψM hij x))) =
            ψPS (eF.symm.monotone hij)
              ((mapSubHom e (FPS.compSub hAr (eF.symm iM))).symm
                (subHomOfEq (hcomp_M iM) x)) := by
          apply (mapSubHom e (FPS.compSub hAr (eF.symm jM))).injective
          rw [(mapSubHom e (FPS.compSub hAr (eF.symm jM))).apply_symm_apply]
          rfl
        have hval : (ψM hjk (ψM hij x) : M) =
            e (ψPS (eF.symm.monotone hjk) (ψPS (eF.symm.monotone hij)
              ((mapSubHom e (FPS.compSub hAr (eF.symm iM))).symm
                (subHomOfEq (hcomp_M iM) x)))) := by
          change e (ψPS (eF.symm.monotone hjk)
            ((mapSubHom e (FPS.compSub hAr (eF.symm jM))).symm
              (subHomOfEq (hcomp_M jM) (ψM hij x)))) = _
          rw [hstep]
        rw [hval, hdsPS.map_map (eF.symm.monotone hij) (eF.symm.monotone hjk)]
        rfl }
  have hphM : ∀ {iM jM : FM.Elem} (hijM : iM ≤ jM), IsPHom (FM.compSub hAr) (ψM hijM) :=
    fun hijM ↦ isPHom_conj hAr e eF hcomp_M hphPS hijM
  exact ⟨{ frame := FM
           hom := ψM
           sound := isSoundPHomSet_of_directedSystem_isPHom hAr FM ψM hdsM hphM }⟩

end Transport

section Corollaries

/-- An algebra with finitely many isolated subalgebras is a non-trivial Płonka sum if and only if
it admits a system of isolated algebras (repaired statement requiring `IsNontrivialPlonkaSum`;
see `README.md#formalization-notes`). -/
theorem isNontrivialPlonkaSum_iff_nonempty_isolatedSystem {L : Language.{u, v}} [L.IsAlgebraic]
    [IsEmpty L.Constants] {M : Type w} [L.Structure M] [Nonempty M]
    (hAr : HasArityGE2 L) [Finite (IsoSub L M)] :
    IsNontrivialPlonkaSum L M ↔ Nonempty (IsolatedSystem hAr M) :=
  ⟨fun h ↦ first_decomposition_thm_repaired hAr h, fun ⟨S⟩ ↦ (decomposition_thm S).2.2⟩

/-- An algebra with finitely many isolated subalgebras admits a system of isolated algebras if and
only if it admits a non-trivial partition function (repaired statement requiring
`IsNontrivialPartitionFunction`; see `README.md#formalization-notes`). -/
theorem nonempty_isolatedSystem_iff_nontrivial_partitionFunction {L : Language.{u, v}}
    [L.IsAlgebraic] [IsEmpty L.Constants] {M : Type w} [L.Structure M] [Nonempty M]
    (hAr : HasArityGE2 L) [Finite (IsoSub L M)] :
    Nonempty (IsolatedSystem hAr M) ↔
      ∃ f : M → M → M, IsPartitionFunction L M f ∧ IsNontrivialPartitionFunction f :=
  (isNontrivialPlonkaSum_iff_nonempty_isolatedSystem hAr).symm.trans
    isNontrivialPlonkaSum_iff_exists_nontrivial_isPartitionFunction

end Corollaries

end Papers.arxiv_2402_14681
