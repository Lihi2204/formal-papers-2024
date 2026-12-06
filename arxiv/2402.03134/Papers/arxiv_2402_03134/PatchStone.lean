module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, Martín Hötzel Escardó,
   Ayberk Tosun, "The Patch Topology in Univalent Foundations", arXiv:2402.03134,
   https://arxiv.org/abs/2402.03134, DOI: https://doi.org/10.1017/S0960129525000088. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03134.ScottNuclei

import Mathlib.Topology.Sets.Opens
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Closed and Open Nuclei and the Stone Property of the Patch Locale

Formalization of the Section 8 preamble and Section 8.1 of Igor Arrieta, Martín Hötzel Escardó,
and Ayberk Tosun, *The Patch Topology in Univalent Foundations*
(`patch-locale-full.tex`, `arXiv:2402.03134`).

We define closed nuclei (`closedNucleus`), the closed-nucleus frame homomorphism
(`closedNucleusHom`), and open nuclei (`openNucleus`, `spectralOpenNucleus`, `openScottNucleus`).
We prove the compact-factoring criterion for Scott continuity, establish Scott continuity of
closed nuclei and of open nuclei indexed by compact opens of a spectral frame (together with a
counterexample showing that the spectrality hypothesis cannot be dropped in favor of a mere small
basis), identify the right adjoint of `closedNucleusHom` as evaluation at `⊥`, prove that
`closedNucleusHom` is perfect and spectral, deduce compactness of `PatchFrame L`, establish
Boolean complementation between closed and open nuclei, prove Johnstone's representation of
perfect nuclei as joins of clopen meets, and conclude that `PatchFrame L` is a Stone frame.

## Main declarations

* `Papers.arxiv_2402_03134.closedNucleus`, `Papers.arxiv_2402_03134.closedNucleusHom`:
  closed Scott-continuous nuclei and the frame homomorphism `L → PatchFrame L`.
* `Papers.arxiv_2402_03134.openNucleus`, `Papers.arxiv_2402_03134.spectralOpenNucleus`,
  `Papers.arxiv_2402_03134.openScottNucleus`: open nuclei and Scott-continuous open nuclei
  indexed by compact opens.
* `Papers.arxiv_2402_03134.isSmallScottContinuous_of_compact_factor`,
  `Papers.arxiv_2402_03134.closedNucleus_isSmallScottContinuous`,
  `Papers.arxiv_2402_03134.openNucleus_isSmallScottContinuous`: Scott continuity criteria and
  applications.
* `Papers.arxiv_2402_03134.not_openNucleus_isSmallScottContinuous_of_smallBasis`: counterexample
  on `ULift.{1} (TopologicalSpace.Opens (ℕ ⊕ Bool))` showing that an open nucleus induced by a
  compact open need not be Scott continuous without coherence/spectrality.
* `Papers.arxiv_2402_03134.closedNucleusHom_gc`,
  `Papers.arxiv_2402_03134.closedNucleusHom_rightAdjoint_eq_apply_bot`,
  `Papers.arxiv_2402_03134.closedNucleusHom_isPerfect`,
  `Papers.arxiv_2402_03134.closedNucleusHom_isSpectralMap`: right adjoint, perfectness, and
  spectrality of the counit map `closedNucleusHom`.
* `Papers.arxiv_2402_03134.isSmallCompactFrame_patchFrame`,
  `Papers.arxiv_2402_03134.closedNucleus_isCompl_openScottNucleus`,
  `Papers.arxiv_2402_03134.patchFrame_eq_famSup_compact`,
  `Papers.arxiv_2402_03134.patchFrame_eq_famSup_pairs`,
  `Papers.arxiv_2402_03134.isSmallStone_patchFrame`,
  `Papers.arxiv_2402_03134.instIsSmallStonePatchFrame`: compactness, complementation,
  Johnstone's decomposition, and Stone property of the patch frame.

## Source correspondence

* `patch-locale-full.tex`:
  * Section 8 preamble: `closedNucleus`, `closedNucleusHom`, `openNucleus`,
    `spectralOpenNucleus`, `openScottNucleus`.
  * `lem:characterisation`: `isSmallScottContinuous_of_compact_factor`.
  * Unlabeled Scott-continuity lemma (Section 8 preamble): `closedNucleus_isSmallScottContinuous`,
    `openNucleus_isSmallScottContinuous` (repaired with `IsSmallSpectral`; counterexample in
    `not_openNucleus_isSmallScottContinuous_of_smallBasis`).
  * `lem:eps-ra-bot`: `closedNucleusHom_gc`, `closedNucleusHom_rightAdjoint_eq_apply_bot`.
  * `lem:eps-perfect`: `closedNucleusHom_isPerfect`, `closedNucleusHom_isPerfect_of_spectral`,
    `closedNucleusHom_isSpectralMap`.
  * `prop:patch-is-compact`: `isSmallCompactFrame_patchFrame`.
  * `prop:complementation`: `closedNucleus_inf_openScottNucleus`,
    `closedNucleus_sup_openScottNucleus`, `closedNucleus_isCompl_openScottNucleus`,
    `isSmallClopen_closedNucleus`, `isSmallClopen_openScottNucleus`,
    `closedNucleus_isCompl_openNucleus`.
  * `lem:johnstones-lemma` / `lem:last-step`: `closedNucleus_inf_openScottNucleus_le`,
    `patchFrame_eq_famSup_compact`, `patchFrame_eq_famSup_pairs_apply`,
    `patchFrame_eq_famSup_pairs`.
  * `thm:patch-is-stone`: `isSmallStone_patchFrame`, `instIsSmallStonePatchFrame`.

## Formalization Notes

* The unlabeled lemma in the Section 8 preamble of
  `patch-locale-full.tex` (`arXiv:2402.03134`) states that the
  open nucleus `V ↦ U ⇒ V` is Scott continuous for any compact open `U` of an arbitrary locale,
  whereas its proof invokes `lem:characterisation` and coherence (`item:sl-coherent`). We state
  `openNucleus_isSmallScottContinuous` for spectral frames (`IsSmallSpectral`) and provide the
  counterexample `not_openNucleus_isSmallScottContinuous_of_smallBasis` on
  `ULift.{1} (TopologicalSpace.Opens (ℕ ⊕ Bool))`.
-/

public section

universe u v w

namespace Papers.arxiv_2402_03134

open PaperLib.Idiom
open PaperLib.Order
open scoped PaperLib

section ClosedAndOpenNuclei

variable {L : Type v} [SmallJoinFrame.{v, w} L]

/-- For any open `u : L`, the closed-nucleus map `v ↦ u ⊔ v` is small Scott continuous. -/
theorem closedNucleus_isSmallScottContinuous (u : L) :
    IsSmallScottContinuous.{v, v, w} (fun v ↦ u ⊔ v) := by
  rw [isSmallScottContinuous_iff]
  intro I d hd
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀⟩ := hd.1
    refine sup_le (le_sup_left.trans (SmallJoinFrame.le_famSup (fun i ↦ u ⊔ d i) i₀)) ?_
    exact SmallJoinFrame.famSup_mono fun _ ↦ le_sup_right
  · exact SmallJoinFrame.famSup_le _ fun i ↦
      sup_le le_sup_left ((SmallJoinFrame.le_famSup d i).trans le_sup_right)

/-- The closed Scott-continuous nucleus `v ↦ u ⊔ v` induced by an open `u : L`. -/
@[nolint defsWithUnderscore]
def closedNucleus (u : L) : PatchFrame.{v, w} L where
  toFun v := u ⊔ v
  map_inf' v₁ v₂ := SmallJoinFrame.sup_inf_left u v₁ v₂
  le_apply' _ := le_sup_right
  idempotent' _ := sup_le le_sup_left le_rfl
  scottContinuous' := closedNucleus_isSmallScottContinuous u

@[simp]
lemma closedNucleus_apply (u v : L) : closedNucleus u v = u ⊔ v := by
  rw [closedNucleus]
  rfl

private lemma compList_closedNucleus {I : Type w} (f : I → L) (s : List I) (x : L) :
    ScottNucleus.compList (fun i ↦ closedNucleus (f i)) s x = listSup f s ⊔ x := by
  induction s generalizing x with
  | nil => simp
  | cons i s ih =>
    rw [ScottNucleus.compList_cons, Prenucleus.comp_apply, ScottNucleus.toPrenucleus_apply,
      closedNucleus_apply, ih, listSup_cons, sup_left_comm, ← sup_assoc]

/-- The closed-nucleus frame homomorphism `u ↦ closedNucleus u` from `L` into `PatchFrame L`. -/
@[nolint defsWithUnderscore]
def closedNucleusHom : SmallFrameHom.{v, v, w} L (PatchFrame.{v, w} L) where
  toFun := closedNucleus
  map_top' := by
    ext x
    simp
  map_inf' a b := by
    ext x
    simp only [closedNucleus_apply, ScottNucleus.inf_apply]
    rw [sup_comm (a ⊓ b) x, SmallJoinFrame.sup_inf_left, sup_comm x a, sup_comm x b]
  map_famSup' {I} f := by
    ext x
    rw [closedNucleus_apply, ScottNucleus.famSup_apply]
    simp_rw [compList_closedNucleus]
    rw [← famSup_listSup_eq f, sup_comm,
      (isSmallScottContinuous_iff.mp (closedNucleus_isSmallScottContinuous x))
        (listSup f) (isSmallDirected_listSup f)]
    simp_rw [sup_comm x]

@[simp]
lemma closedNucleusHom_apply (u : L) : closedNucleusHom u = closedNucleus u := by
  rw [closedNucleusHom]
  rfl

/-- The open nucleus `v ↦ SmallJoinFrame.himp B u v` induced by an open `u : L` using a small
intensional basis `B`. -/
@[nolint defsWithUnderscore]
noncomputable def openNucleus (B : SmallIntensionalBasis.{v, w} L) (u : L) : Nucleus L where
  toFun v := SmallJoinFrame.himp B u v
  map_inf' v₁ v₂ := by
    refine le_antisymm ?_ ?_
    · refine le_inf ?_ ?_
      · exact (SmallJoinFrame.le_himp_iff B).mpr
          (((SmallJoinFrame.le_himp_iff B).mp le_rfl).trans inf_le_left)
      · exact (SmallJoinFrame.le_himp_iff B).mpr
          (((SmallJoinFrame.le_himp_iff B).mp le_rfl).trans inf_le_right)
    · refine (SmallJoinFrame.le_himp_iff B).mpr (le_inf ?_ ?_)
      · exact (inf_le_inf_right u inf_le_left).trans
          ((SmallJoinFrame.le_himp_iff B).mp le_rfl)
      · exact (inf_le_inf_right u inf_le_right).trans
          ((SmallJoinFrame.le_himp_iff B).mp le_rfl)
  le_apply' _ := (SmallJoinFrame.le_himp_iff B).mpr inf_le_left
  idempotent' v := by
    refine (SmallJoinFrame.le_himp_iff B).mpr ?_
    calc SmallJoinFrame.himp B u (SmallJoinFrame.himp B u v) ⊓ u
        = (SmallJoinFrame.himp B u (SmallJoinFrame.himp B u v) ⊓ u) ⊓ u := by
          rw [inf_assoc, inf_idem]
      _ ≤ v := (SmallJoinFrame.le_himp_iff B).mp ((SmallJoinFrame.le_himp_iff B).mp le_rfl)

@[simp]
lemma openNucleus_apply (B : SmallIntensionalBasis.{v, w} L) (u v : L) :
    openNucleus B u v = SmallJoinFrame.himp B u v := by
  rw [openNucleus]
  rfl

/-- The canonical open nucleus `v ↦ spectralHimp u v` on a spectral `SmallJoinFrame`. -/
@[nolint defsWithUnderscore]
noncomputable def spectralOpenNucleus [IsSmallSpectral.{v, w} L] (u : L) : Nucleus L :=
  openNucleus (IsSmallSpectral.toSmallBasis (L := L)).toSmallIntensionalBasis u

@[simp]
lemma spectralOpenNucleus_apply [IsSmallSpectral.{v, w} L] (u v : L) :
    spectralOpenNucleus u v = spectralHimp u v := by
  rw [spectralOpenNucleus, openNucleus_apply, spectralHimp_def]

/-- Compact-factoring criterion for small Scott continuity on a spectral `SmallJoinFrame`. -/
theorem isSmallScottContinuous_of_compact_factor [IsSmallSpectral.{v, w} L]
    {h : L → L} (hmono : Monotone h)
    (hfac : ∀ u k : L, IsSmallCompact.{v, w} k → k ≤ h u →
      ∃ k' : L, IsSmallCompact.{v, w} k' ∧ k' ≤ u ∧ k ≤ h k') :
    IsSmallScottContinuous.{v, v, w} h := by
  rw [isSmallScottContinuous_iff]
  intro I d hd
  refine le_antisymm ?_ (SmallJoinFrame.famSup_le _ fun i ↦ hmono (SmallJoinFrame.le_famSup d i))
  rw [IsSmallSpectral.le_iff_forall_compact]
  intro k hk hkle
  obtain ⟨k', hk', hk'le, hkh⟩ := hfac (famSup d) k hk hkle
  obtain ⟨i, hi⟩ := hk' d hd hk'le
  exact hkh.trans ((hmono hi).trans (SmallJoinFrame.le_famSup (fun j ↦ h (d j)) i))

/-- On a spectral `SmallJoinFrame`, the open nucleus `v ↦ spectralHimp u v` induced by a small
compact open `u` is small Scott continuous. -/
theorem openNucleus_isSmallScottContinuous [IsSmallSpectral.{v, w} L]
    {u : L} (hu : IsSmallCompact.{v, w} u) :
    IsSmallScottContinuous.{v, v, w} (spectralHimp u) := by
  have hmono : Monotone (spectralHimp u) := fun v₁ v₂ hv ↦
    le_spectralHimp_iff.mpr ((le_spectralHimp_iff.mp le_rfl).trans hv)
  refine isSmallScottContinuous_of_compact_factor hmono fun v k hk hkle ↦ ?_
  refine ⟨k ⊓ u, IsSmallSpectral.compact_inf hk hu, le_spectralHimp_iff.mp hkle, ?_⟩
  exact le_spectralHimp_iff.mpr le_rfl

/-- The open Scott-continuous nucleus `v ↦ spectralHimp u v` on a spectral `SmallJoinFrame`,
indexed by a compact open `u`. -/
@[nolint defsWithUnderscore]
noncomputable def openScottNucleus [IsSmallSpectral.{v, w} L]
    (u : L) (hu : IsSmallCompact.{v, w} u) : PatchFrame.{v, w} L where
  toNucleus := spectralOpenNucleus u
  scottContinuous' := by
    have heq : (spectralOpenNucleus u).toFun = spectralHimp u := by
      funext v
      exact spectralOpenNucleus_apply u v
    rw [heq]
    exact openNucleus_isSmallScottContinuous hu

@[simp]
lemma openScottNucleus_apply [IsSmallSpectral.{v, w} L]
    (u : L) (hu : IsSmallCompact.{v, w} u) (v : L) :
    openScottNucleus u hu v = spectralHimp u v := by
  rw [openScottNucleus]
  exact spectralOpenNucleus_apply u v

end ClosedAndOpenNuclei

section OpenNucleusCounterexample

@[instance_reducible]
private def doubleInfTop : TopologicalSpace (ℕ ⊕ Bool) where
  IsOpen s :=
    (Sum.inr false ∈ s → {n : ℕ | Sum.inl n ∉ s}.Finite) ∧
      (Sum.inr true ∈ s → {n : ℕ | Sum.inl n ∉ s}.Finite)
  isOpen_univ := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  isOpen_inter s t hs ht := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsub : {n : ℕ | Sum.inl n ∉ s ∩ t} ⊆
          {n : ℕ | Sum.inl n ∉ s} ∪ {n : ℕ | Sum.inl n ∉ t} := by
        intro n hn
        by_cases hns : Sum.inl n ∈ s
        · exact Or.inr fun hnt ↦ hn ⟨hns, hnt⟩
        · exact Or.inl hns
      exact ((hs.1 h.1).union (ht.1 h.2)).subset hsub
    · have hsub : {n : ℕ | Sum.inl n ∉ s ∩ t} ⊆
          {n : ℕ | Sum.inl n ∉ s} ∪ {n : ℕ | Sum.inl n ∉ t} := by
        intro n hn
        by_cases hns : Sum.inl n ∈ s
        · exact Or.inr fun hnt ↦ hn ⟨hns, hnt⟩
        · exact Or.inl hns
      exact ((hs.2 h.1).union (ht.2 h.2)).subset hsub
  isOpen_sUnion S hS := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨t, htS, hft⟩ := Set.mem_sUnion.mp h
      exact ((hS t htS).1 hft).subset fun n hn hnt ↦ hn (Set.mem_sUnion.mpr ⟨t, htS, hnt⟩)
    · obtain ⟨t, htS, htt⟩ := Set.mem_sUnion.mp h
      exact ((hS t htS).2 htt).subset fun n hn hnt ↦ hn (Set.mem_sUnion.mpr ⟨t, htS, hnt⟩)

private lemma exists_upper_bound_finset {I : Type 0} {α : Type 1} [Preorder α]
    {d : I → α} (hd : Directed (· ≤ ·) d) (i₀ : I) (s : Finset ℕ)
    (P : ℕ → α → Prop) (hPmono : ∀ n a b, a ≤ b → P n a → P n b)
    (hP : ∀ n ∈ s, ∃ i : I, P n (d i)) :
    ∃ i : I, d i₀ ≤ d i ∧ ∀ n ∈ s, P n (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i₀, le_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨i₁, hi₀₁, hs₁⟩ := ih (fun n hn ↦ hP n (Finset.mem_insert_of_mem hn))
    obtain ⟨i₂, hi₂⟩ := hP a (Finset.mem_insert_self a s)
    obtain ⟨i, h₁i, h₂i⟩ := hd i₁ i₂
    refine ⟨i, hi₀₁.trans h₁i, fun n hn ↦ ?_⟩
    rcases Finset.mem_insert.mp hn with rfl | hns
    · exact hPmono n (d i₂) (d i) h₂i hi₂
    · exact hPmono n (d i₁) (d i) h₁i (hs₁ n hns)

/-- Counterexample showing that for a compact open `u` of a large, locally small `SmallJoinFrame`
admitting a `SmallBasis`, the open nucleus `SmallJoinFrame.himp B u` need not be small Scott
continuous without coherence/spectrality. -/
theorem not_openNucleus_isSmallScottContinuous_of_smallBasis :
    ∃ (L : Type 1) (inst : SmallJoinFrame.{1, 0} L) (B : @SmallBasis.{1, 0} L inst),
      (∀ x y : L, Small.{0} (PLift (@LE.le L inst.toLattice.toLE x y))) ∧
      ∃ u : L, @IsSmallCompact.{1, 0} L inst u ∧
        ¬ @IsSmallScottContinuous.{1, 1, 0} L L inst inst
          (@SmallJoinFrame.himp.{1, 0} L inst B.toSmallIntensionalBasis u) := by
  let _ : TopologicalSpace (ℕ ⊕ Bool) := doubleInfTop
  let inst0 : SmallJoinFrame.{0, 0} (TopologicalSpace.Opens (ℕ ⊕ Bool)) :=
    SmallJoinFrame.ofFrame.{0, 0} (TopologicalSpace.Opens (ℕ ⊕ Bool))
  let inst1 : SmallJoinFrame.{1, 0} (ULift.{1, 0} (TopologicalSpace.Opens (ℕ ⊕ Bool))) :=
    @SmallJoinFrame.instULift (TopologicalSpace.Opens (ℕ ⊕ Bool)) inst0
  let B : @SmallBasis.{1, 0} (ULift.{1, 0} (TopologicalSpace.Opens (ℕ ⊕ Bool))) inst1 :=
    { index := TopologicalSpace.Opens (ℕ ⊕ Bool)
      elem := ULift.up
      coverIndex := fun _ ↦ PUnit
      coverMap := fun a _ ↦ a.down
      cover_directed := fun a ↦ @isSmallDirected_punit.{1, 0} _ inst1.toLattice.toPreorder a
      cover_eq := fun a ↦ by
        symm
        exact @SmallJoinFrame.famSup_unique _ inst1 PUnit _ (fun _ ↦ ⟨a.down⟩)
      embedding := isEmbedding_iff_injective.mpr fun _ _ h ↦ congrArg ULift.down h }
  let uOpen : TopologicalSpace.Opens (ℕ ⊕ Bool) :=
    ⟨{x | x ≠ Sum.inr true}, ⟨fun _ ↦ by simp, fun h ↦ absurd rfl h⟩⟩
  let u : ULift.{1, 0} (TopologicalSpace.Opens (ℕ ⊕ Bool)) := ⟨uOpen⟩
  have huCompact : @IsSmallCompact.{1, 0} _ inst1 u := by
    intro I d hd hle
    have hfalse : Sum.inr false ∈ (u.down : Set (ℕ ⊕ Bool)) := by
      change Sum.inr false ≠ Sum.inr true
      simp
    have hfalseSup : Sum.inr false ∈ ((@famSup _ inst1.toFamSup I d).down : Set (ℕ ⊕ Bool)) :=
      hle hfalse
    have hfalseUnion : Sum.inr false ∈ ⋃ i : I, ((d i).down : Set (ℕ ⊕ Bool)) := by
      rw [@SmallJoinFrame.ulift_famSup _ inst0] at hfalseSup
      dsimp only at hfalseSup
      rw [SmallJoinFrame.famSup_of_frame, TopologicalSpace.Opens.coe_iSup] at hfalseSup
      exact hfalseSup
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hfalseUnion
    have hfin : {n : ℕ | Sum.inl n ∉ (d i₀).down}.Finite := (d i₀).down.isOpen.1 hi₀
    have hcov : ∀ n ∈ hfin.toFinset, ∃ i : I, Sum.inl n ∈ (d i).down := by
      intro n _
      have hn : Sum.inl n ∈ (u.down : Set (ℕ ⊕ Bool)) := by
        change Sum.inl n ≠ Sum.inr true
        simp
      have hnSup : Sum.inl n ∈ ((@famSup _ inst1.toFamSup I d).down : Set (ℕ ⊕ Bool)) := hle hn
      have hnUnion : Sum.inl n ∈ ⋃ i : I, ((d i).down : Set (ℕ ⊕ Bool)) := by
        rw [@SmallJoinFrame.ulift_famSup _ inst0] at hnSup
        dsimp only at hnSup
        rw [SmallJoinFrame.famSup_of_frame, TopologicalSpace.Opens.coe_iSup] at hnSup
        exact hnSup
      exact Set.mem_iUnion.mp hnUnion
    obtain ⟨i, hi₀i, hfi⟩ := exists_upper_bound_finset hd.2 i₀ hfin.toFinset
      (fun n (x : ULift.{1, 0} (TopologicalSpace.Opens (ℕ ⊕ Bool))) ↦ Sum.inl n ∈ x.down)
      (fun _ _ _ hab h ↦ (@SmallJoinFrame.ulift_down_le_iff _ inst0 _ _).mp hab h) hcov
    refine ⟨i, fun x hx ↦ ?_⟩
    cases x with
    | inl n =>
      by_cases hnin : Sum.inl n ∈ (d i₀).down
      · exact (@SmallJoinFrame.ulift_down_le_iff _ inst0 _ _).mp hi₀i hnin
      · exact hfi n (hfin.mem_toFinset.mpr hnin)
    | inr b =>
      cases b with
      | false => exact (@SmallJoinFrame.ulift_down_le_iff _ inst0 _ _).mp hi₀i hi₀
      | true => exact absurd rfl hx
  refine ⟨ULift.{1, 0} (TopologicalSpace.Opens (ℕ ⊕ Bool)), inst1, B,
    fun _ _ ↦ inferInstance, u, huCompact, fun hsc ↦ ?_⟩
  let V : ℕ → ULift.{1, 0} (TopologicalSpace.Opens (ℕ ⊕ Bool)) := fun n ↦
    ⟨⟨{x | ∃ m < n, x = Sum.inl m},
      ⟨fun h ↦ (by rcases h with ⟨_, _, h⟩; cases h),
       fun h ↦ (by rcases h with ⟨_, _, h⟩; cases h)⟩⟩⟩
  have hVdir : @IsSmallDirected _ inst1.toLattice.toPreorder ℕ V :=
    ⟨⟨0⟩, fun a b ↦ ⟨max a b,
      fun _ ⟨m, hm, hx⟩ ↦ ⟨m, hm.trans_le (le_max_left a b), hx⟩,
      fun _ ⟨m, hm, hx⟩ ↦ ⟨m, hm.trans_le (le_max_right a b), hx⟩⟩⟩
  let WOpen : TopologicalSpace.Opens (ℕ ⊕ Bool) :=
    ⟨{x | x ≠ Sum.inr false}, ⟨fun h ↦ absurd rfl h, fun _ ↦ by simp⟩⟩
  let W : ULift.{1, 0} (TopologicalSpace.Opens (ℕ ⊕ Bool)) := ⟨WOpen⟩
  have hWu : W ⊓ u ≤ @famSup _ inst1.toFamSup ℕ V := by
    intro x ⟨hxW, hxu⟩
    have hxU : x ∈ ⋃ n : ℕ, ((V n).down : Set (ℕ ⊕ Bool)) := by
      cases x with
      | inl m =>
        exact Set.mem_iUnion.mpr ⟨m + 1, ⟨m, Nat.lt_succ_self m, rfl⟩⟩
      | inr b =>
        cases b with
        | false => exact absurd rfl hxW
        | true => exact absurd rfl hxu
    change x ∈ ((@famSup _ inst1.toFamSup ℕ V).down : Set (ℕ ⊕ Bool))
    rw [@SmallJoinFrame.ulift_famSup _ inst0]
    dsimp only
    rw [SmallJoinFrame.famSup_of_frame, TopologicalSpace.Opens.coe_iSup]
    exact hxU
  have hWle : W ≤ @SmallJoinFrame.himp.{1, 0} _ inst1 B.toSmallIntensionalBasis u
      (@famSup _ inst1.toFamSup ℕ V) :=
    (@SmallJoinFrame.le_himp_iff.{1, 0} _ inst1 B.toSmallIntensionalBasis _ _ _).mpr hWu
  have htrueMem : Sum.inr true ∈
      ((@SmallJoinFrame.himp.{1, 0} _ inst1 B.toSmallIntensionalBasis u
        (@famSup _ inst1.toFamSup ℕ V)).down : Set (ℕ ⊕ Bool)) := by
    refine hWle ?_
    change Sum.inr true ≠ Sum.inr false
    simp
  have hEq := (@isSmallScottContinuous_iff _ _ inst1 inst1 _).mp hsc V hVdir
  rw [hEq] at htrueMem
  have htrueUnion : Sum.inr true ∈ ⋃ n : ℕ,
      ((@SmallJoinFrame.himp.{1, 0} _ inst1 B.toSmallIntensionalBasis u (V n)).down :
        Set (ℕ ⊕ Bool)) := by
    rw [@SmallJoinFrame.ulift_famSup _ inst0] at htrueMem
    dsimp only at htrueMem
    rw [SmallJoinFrame.famSup_of_frame, TopologicalSpace.Opens.coe_iSup] at htrueMem
    exact htrueMem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp htrueUnion
  let Hn := @SmallJoinFrame.himp.{1, 0} _ inst1 B.toSmallIntensionalBasis u (V n)
  have hfinG : {m : ℕ | Sum.inl m ∉ Hn.down}.Finite := Hn.down.isOpen.2 hn
  let m : ℕ := max n (hfinG.toFinset.sup id + 1)
  have hmNotG : m ∉ hfinG.toFinset := by
    intro hmem
    have hleSup : m ≤ hfinG.toFinset.sup id := Finset.le_sup (f := id) hmem
    have hlt : hfinG.toFinset.sup id < m :=
      (Nat.lt_succ_self _).trans_le (le_max_right n _)
    exact not_le_of_gt hlt hleSup
  have hmMemH : Sum.inl m ∈ Hn.down := by
    by_contra hnot
    exact hmNotG (hfinG.mem_toFinset.mpr hnot)
  have hmMemU : Sum.inl m ∈ u.down := by
    change Sum.inl m ≠ Sum.inr true
    simp
  have hHnu : Hn ⊓ u ≤ V n :=
    (@SmallJoinFrame.le_himp_iff.{1, 0} _ inst1 B.toSmallIntensionalBasis _ _ _).mp le_rfl
  obtain ⟨k, hkn, hmk⟩ := hHnu ⟨hmMemH, hmMemU⟩
  have hmeqk : m = k := Sum.inl.inj hmk
  have hlt : m < n := hmeqk ▸ hkn
  exact not_le_of_gt hlt (le_max_left n _)

end OpenNucleusCounterexample

section PatchStoneSection

variable {L : Type v} [SmallJoinFrame.{v, w} L]

/-- Adjunction `(closedNucleusHom, fun j ↦ j ⊥)` between `L` and `PatchFrame L`. -/
theorem closedNucleusHom_gc :
    GaloisConnection (closedNucleusHom (L := L)) (fun j : PatchFrame.{v, w} L ↦ j ⊥) := by
  intro u j
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have hbot := h ⊥
    simpa [closedNucleusHom_apply, closedNucleus_apply] using hbot
  · rw [closedNucleusHom_apply, closedNucleus_apply]
    exact sup_le (h.trans (j.monotone bot_le)) (j.le_apply x)

/-- The right adjoint of `closedNucleusHom` evaluates a Scott-continuous nucleus at `⊥`. -/
theorem closedNucleusHom_rightAdjoint_eq_apply_bot
    (B : SmallIntensionalBasis.{v, w} L) (j : PatchFrame.{v, w} L) :
    (closedNucleusHom (L := L)).rightAdjoint B j = j ⊥ :=
  (closedNucleusHom.gc B).u_unique closedNucleusHom_gc (fun _ ↦ rfl)

/-- The closed-nucleus frame homomorphism `closedNucleusHom` is perfect whenever `L` has an
unspecified small intensional basis. -/
theorem closedNucleusHom_isPerfect (hB : Nonempty (SmallIntensionalBasis.{v, w} L)) :
    (closedNucleusHom (L := L)).IsPerfect := by
  obtain ⟨B⟩ := hB
  rw [SmallFrameHom.isPerfect_iff_of_basis B]
  intro I d hd
  simp_rw [closedNucleusHom_rightAdjoint_eq_apply_bot B]
  exact ScottNucleus.directed_famSup_apply d hd ⊥

/-- The closed-nucleus frame homomorphism `closedNucleusHom` is perfect on any spectral
`SmallJoinFrame`. -/
theorem closedNucleusHom_isPerfect_of_spectral [IsSmallSpectral.{v, w} L] :
    (closedNucleusHom (L := L)).IsPerfect :=
  closedNucleusHom_isPerfect ⟨(IsSmallSpectral.toSmallBasis (L := L)).toSmallIntensionalBasis⟩

/-- The closed-nucleus frame homomorphism `closedNucleusHom` is spectral on any spectral
`SmallJoinFrame`. -/
theorem closedNucleusHom_isSpectralMap [IsSmallSpectral.{v, w} L] :
    IsSpectralMap.{v, v, w} (closedNucleusHom (L := L)) :=
  isSpectralMap_of_isPerfect closedNucleusHom_isPerfect_of_spectral

/-- The patch frame `PatchFrame L` of any spectral `SmallJoinFrame` is compact. -/
theorem isSmallCompactFrame_patchFrame [IsSmallSpectral.{v, w} L] :
    IsSmallCompactFrame.{v, w} (PatchFrame.{v, w} L) := by
  rw [isSmallCompactFrame_iff, ← (closedNucleusHom (L := L)).map_top]
  exact isSpectralMap_iff.mp closedNucleusHom_isSpectralMap IsSmallSpectral.compact_top

/-- In `PatchFrame L`, the meet of `closedNucleus u` and `openScottNucleus u hu` is `⊥`. -/
theorem closedNucleus_inf_openScottNucleus [IsSmallSpectral.{v, w} L]
    (u : L) (hu : IsSmallCompact.{v, w} u) :
    closedNucleus u ⊓ openScottNucleus u hu = ⊥ := by
  ext v
  simp only [ScottNucleus.inf_apply, closedNucleus_apply, openScottNucleus_apply,
    ScottNucleus.bot_apply]
  refine le_antisymm ?_ (le_inf le_sup_right (le_spectralHimp_iff.mpr inf_le_left))
  rw [SmallJoinFrame.inf_sup_right]
  refine sup_le ?_ inf_le_left
  rw [inf_comm]
  exact le_spectralHimp_iff.mp le_rfl

/-- In `PatchFrame L`, the join of `closedNucleus u` and `openScottNucleus u hu` is `⊤`. -/
theorem closedNucleus_sup_openScottNucleus [IsSmallSpectral.{v, w} L]
    (u : L) (hu : IsSmallCompact.{v, w} u) :
    closedNucleus u ⊔ openScottNucleus u hu = ⊤ := by
  ext v
  simp only [ScottNucleus.top_apply]
  refine le_antisymm le_top ?_
  set j : PatchFrame.{v, w} L := closedNucleus u ⊔ openScottNucleus u hu
  have hu_le : u ≤ j v := le_sup_left.trans ((le_sup_left : closedNucleus u ≤ j) v)
  have htop_le : ⊤ ≤ openScottNucleus u hu (j v) := by
    rw [openScottNucleus_apply, le_spectralHimp_iff]
    exact inf_le_right.trans hu_le
  exact htop_le.trans (((le_sup_right : openScottNucleus u hu ≤ j) (j v)).trans (j.idempotent v).le)

/-- `closedNucleus u` and `openScottNucleus u hu` are Boolean complements in `PatchFrame L`. -/
theorem closedNucleus_isCompl_openScottNucleus [IsSmallSpectral.{v, w} L]
    (u : L) (hu : IsSmallCompact.{v, w} u) :
    IsCompl (closedNucleus u) (openScottNucleus u hu) :=
  ⟨disjoint_iff.mpr (closedNucleus_inf_openScottNucleus u hu),
   codisjoint_iff.mpr (closedNucleus_sup_openScottNucleus u hu)⟩

/-- Every closed nucleus indexed by a compact open is clopen in `PatchFrame L`. -/
theorem isSmallClopen_closedNucleus [IsSmallSpectral.{v, w} L]
    (u : L) (hu : IsSmallCompact.{v, w} u) :
    IsSmallClopen (closedNucleus u) :=
  isSmallClopen_iff_exists_isCompl.mpr
    ⟨openScottNucleus u hu, closedNucleus_isCompl_openScottNucleus u hu⟩

/-- Every open Scott-continuous nucleus indexed by a compact open is clopen in `PatchFrame L`. -/
theorem isSmallClopen_openScottNucleus [IsSmallSpectral.{v, w} L]
    (u : L) (hu : IsSmallCompact.{v, w} u) :
    IsSmallClopen (openScottNucleus u hu) :=
  isSmallClopen_iff_exists_isCompl.mpr
    ⟨closedNucleus u, (closedNucleus_isCompl_openScottNucleus u hu).symm⟩

/-- In the poset `Nucleus L` (for any open `u : L` and small basis `B`), `(closedNucleus u)` and
`openNucleus B u` are Boolean complements. -/
theorem closedNucleus_isCompl_openNucleus (B : SmallIntensionalBasis.{v, w} L) (u : L) :
    IsCompl (closedNucleus u).toNucleus (openNucleus B u) := by
  refine ⟨fun c hc₁ hc₂ x ↦ ?_, fun c hc₁ hc₂ x ↦ ?_⟩
  · have h1 : c x ≤ u ⊔ x := hc₁ x
    have h2 : c x ≤ SmallJoinFrame.himp B u x := hc₂ x
    have hle : c x ≤ (u ⊔ x) ⊓ SmallJoinFrame.himp B u x := le_inf h1 h2
    refine hle.trans ?_
    rw [SmallJoinFrame.inf_sup_right]
    refine sup_le ?_ inf_le_left
    rw [inf_comm]
    exact (SmallJoinFrame.le_himp_iff B).mp le_rfl
  · have hu_le : u ≤ c x := le_sup_left.trans (hc₁ x)
    have htop_le : ⊤ ≤ openNucleus B u (c x) := by
      rw [openNucleus_apply, SmallJoinFrame.le_himp_iff]
      exact inf_le_right.trans hu_le
    exact htop_le.trans ((hc₂ (c x)).trans (c.idempotent x).le)

/-- Every meet `closedNucleus (j k) ⊓ openScottNucleus k hk` lies below `j` in `PatchFrame L`. -/
theorem closedNucleus_inf_openScottNucleus_le [IsSmallSpectral.{v, w} L]
    (j : PatchFrame.{v, w} L) (k : L) (hk : IsSmallCompact.{v, w} k) :
    closedNucleus (j k) ⊓ openScottNucleus k hk ≤ j := by
  intro x
  simp only [ScottNucleus.inf_apply, closedNucleus_apply, openScottNucleus_apply]
  rw [SmallJoinFrame.inf_sup_right]
  refine sup_le ?_ (inf_le_left.trans (j.le_apply x))
  calc j k ⊓ spectralHimp k x
      ≤ j k ⊓ j (spectralHimp k x) := inf_le_inf_left (j k) (j.le_apply _)
    _ = j (k ⊓ spectralHimp k x) := (j.map_inf _ _).symm
    _ ≤ j x := j.monotone (by rw [inf_comm]; exact le_spectralHimp_iff.mp le_rfl)

/-- Johnstone's representation of a Scott-continuous nucleus as the join of
`closedNucleus (j K) ⊓ openScottNucleus K` over compact opens `K`. -/
theorem patchFrame_eq_famSup_compact [IsSmallSpectral.{v, w} L] (j : PatchFrame.{v, w} L) :
    let e := @equivShrink.{w} (SmallCompactOpens.{v, w} L) IsSmallSpectral.small_compactOpens
    j = famSup (fun c : @Shrink.{w} (SmallCompactOpens.{v, w} L)
        IsSmallSpectral.small_compactOpens ↦
      closedNucleus (j (e.symm c).1) ⊓ openScottNucleus (e.symm c).1 (e.symm c).2) := by
  intro e
  refine le_antisymm ?_ (SmallJoinFrame.famSup_le _ fun c ↦
    closedNucleus_inf_openScottNucleus_le j (e.symm c).1 (e.symm c).2)
  rw [ScottNucleus.le_iff_forall_compact]
  intro k
  have hterm :
      (closedNucleus (j (e.symm (e k)).1) ⊓
        openScottNucleus (e.symm (e k)).1 (e.symm (e k)).2) k.1 = j k.1 := by
    simp only [Equiv.symm_apply_apply, ScottNucleus.inf_apply, closedNucleus_apply,
      openScottNucleus_apply]
    have hsup : j k.1 ⊔ k.1 = j k.1 := sup_eq_left.mpr (j.le_apply k.1)
    have hhimp : spectralHimp k.1 k.1 = ⊤ :=
      le_antisymm le_top (le_spectralHimp_iff.mpr inf_le_right)
    rw [hsup, hhimp, inf_top_eq]
  rw [← hterm]
  exact SmallJoinFrame.le_famSup
    (fun c ↦ closedNucleus (j (e.symm c).1) ⊓ openScottNucleus (e.symm c).1 (e.symm c).2)
    (e k) k.1

/-- Representation of `j : PatchFrame L` as the join of `closedNucleus (j K₁) ⊓ openScottNucleus K₂`
over compact pairs `(K₁, K₂)` with `K₁ ≤ j K₂`. -/
theorem patchFrame_eq_famSup_pairs_apply [IsSmallSpectral.{v, w} L] (j : PatchFrame.{v, w} L) :
    let hsm : Small.{w} {p : SmallCompactOpens.{v, w} L × SmallCompactOpens.{v, w} L //
        p.1.1 ≤ j p.2.1} :=
      @small_subtype _ (@small_prod _ _ IsSmallSpectral.small_compactOpens
        IsSmallSpectral.small_compactOpens) _
    let e := @equivShrink.{w} _ hsm
    j = famSup (fun c : @Shrink.{w} _ hsm ↦
      closedNucleus (j (e.symm c).1.1.1) ⊓
        openScottNucleus (e.symm c).1.2.1 (e.symm c).1.2.2) := by
  intro hsm e
  refine le_antisymm ?_ ?_
  · let eC := @equivShrink.{w} (SmallCompactOpens.{v, w} L) IsSmallSpectral.small_compactOpens
    calc j
        = famSup (fun c : @Shrink.{w} (SmallCompactOpens.{v, w} L)
            IsSmallSpectral.small_compactOpens ↦
          closedNucleus (j (eC.symm c).1) ⊓ openScottNucleus (eC.symm c).1 (eC.symm c).2) :=
            patchFrame_eq_famSup_compact j
      _ ≤ famSup (fun c : @Shrink.{w} _ hsm ↦
          closedNucleus (j (e.symm c).1.1.1) ⊓
            openScottNucleus (e.symm c).1.2.1 (e.symm c).1.2.2) := by
          refine SmallJoinFrame.famSup_le _ fun c ↦ ?_
          let k := eC.symm c
          have hk : k.1 ≤ j k.1 := j.le_apply k.1
          refine SmallJoinFrame.le_famSup_of_le _ (e ⟨(k, k), hk⟩) ?_
          simp [e, k]
  · refine SmallJoinFrame.famSup_le _ fun c ↦ ?_
    let p := (e.symm c).1
    have hp : p.1.1 ≤ j p.2.1 := (e.symm c).2
    have hjp : j p.1.1 ≤ j p.2.1 := (j.monotone hp).trans (j.idempotent p.2.1).le
    have hmono : closedNucleus (j p.1.1) ≤ closedNucleus (j p.2.1) :=
      fun x ↦ sup_le_sup_right hjp x
    exact (inf_le_inf_right _ hmono).trans
      (closedNucleus_inf_openScottNucleus_le j p.2.1 p.2.2)

/-- Representation of `j : PatchFrame L` as the join of clopen meets
`closedNucleus K₁ ⊓ openScottNucleus K₂` over compact pairs `(K₁, K₂)` with `K₁ ≤ j K₂`. -/
theorem patchFrame_eq_famSup_pairs [IsSmallSpectral.{v, w} L] (j : PatchFrame.{v, w} L) :
    let hsm : Small.{w} {p : SmallCompactOpens.{v, w} L × SmallCompactOpens.{v, w} L //
        p.1.1 ≤ j p.2.1} :=
      @small_subtype _ (@small_prod _ _ IsSmallSpectral.small_compactOpens
        IsSmallSpectral.small_compactOpens) _
    let e := @equivShrink.{w} _ hsm
    j = famSup (fun c : @Shrink.{w} _ hsm ↦
      closedNucleus (e.symm c).1.1.1 ⊓
        openScottNucleus (e.symm c).1.2.1 (e.symm c).1.2.2) := by
  intro hsm e
  refine le_antisymm ?_ ?_
  · rw [ScottNucleus.le_iff_forall_compact]
    intro k₂
    obtain ⟨I, f, hcmp, _, heq⟩ := IsSmallSpectral.eq_famSup_compact (j k₂.1)
    rw [heq]
    refine SmallJoinFrame.famSup_le _ fun i ↦ ?_
    have hle : f i ≤ j k₂.1 := by
      rw [heq]
      exact SmallJoinFrame.le_famSup f i
    let p : {p : SmallCompactOpens.{v, w} L × SmallCompactOpens.{v, w} L // p.1.1 ≤ j p.2.1} :=
      ⟨(⟨f i, hcmp i⟩, k₂), hle⟩
    have hterm : f i ≤
        (closedNucleus (e.symm (e p)).1.1.1 ⊓
          openScottNucleus (e.symm (e p)).1.2.1 (e.symm (e p)).1.2.2) k₂.1 := by
      simp only [Equiv.symm_apply_apply, p, ScottNucleus.inf_apply, closedNucleus_apply,
        openScottNucleus_apply]
      have hhimp : spectralHimp k₂.1 k₂.1 = ⊤ :=
        le_antisymm le_top (le_spectralHimp_iff.mpr inf_le_right)
      rw [hhimp, inf_top_eq]
      exact le_sup_left
    exact hterm.trans (SmallJoinFrame.le_famSup
      (fun c ↦ closedNucleus (e.symm c).1.1.1 ⊓
        openScottNucleus (e.symm c).1.2.1 (e.symm c).1.2.2)
      (e p) k₂.1)
  · refine SmallJoinFrame.famSup_le _ fun c ↦ ?_
    let p := (e.symm c).1
    have hp : p.1.1 ≤ j p.2.1 := (e.symm c).2
    have hmono : closedNucleus p.1.1 ≤ closedNucleus (j p.2.1) :=
      fun x ↦ sup_le_sup_right hp x
    exact (inf_le_inf_right _ hmono).trans
      (closedNucleus_inf_openScottNucleus_le j p.2.1 p.2.2)

/-- The patch frame `PatchFrame L` of any spectral `SmallJoinFrame` is a Stone frame. -/
theorem isSmallStone_patchFrame [IsSmallSpectral.{v, w} L] :
    IsSmallStone.{v, w} (PatchFrame.{v, w} L) := by
  have hsmProd : Small.{w} (SmallCompactOpens.{v, w} L × SmallCompactOpens.{v, w} L) :=
    @small_prod _ _ IsSmallSpectral.small_compactOpens IsSmallSpectral.small_compactOpens
  let eProd := @equivShrink.{w} _ hsmProd
  let elem0 : @Shrink.{w} _ hsmProd → PatchFrame.{v, w} L := fun idx ↦
    closedNucleus (eProd.symm idx).1.1 ⊓
      openScottNucleus (eProd.symm idx).2.1 (eProd.symm idx).2.2
  have hcl0 : ∀ idx, IsSmallClopen (elem0 idx) := fun idx ↦
    (isSmallClopen_closedNucleus (eProd.symm idx).1.1 (eProd.symm idx).1.2).inf
      (isSmallClopen_openScottNucleus (eProd.symm idx).2.1 (eProd.symm idx).2.2)
  have hsmSub : ∀ j : PatchFrame.{v, w} L,
      Small.{w} {p : SmallCompactOpens.{v, w} L × SmallCompactOpens.{v, w} L //
        p.1.1 ≤ j p.2.1} :=
    fun _ ↦ @small_subtype _ hsmProd _
  let B0 : SmallIntensionalBasis.{v, w} (PatchFrame.{v, w} L) :=
    SmallIntensionalBasis.ofUndirected
      (@Shrink.{w} _ hsmProd)
      elem0
      (fun j ↦ @Shrink.{w} _ (hsmSub j))
      (fun j idx ↦ eProd ((@equivShrink.{w} _ (hsmSub j)).symm idx).1)
      (fun j ↦ by
        have heq : (fun idx : @Shrink.{w} _ (hsmSub j) ↦
              elem0 (eProd ((@equivShrink.{w} _ (hsmSub j)).symm idx).1)) =
            (fun idx : @Shrink.{w} _ (hsmSub j) ↦
              closedNucleus ((@equivShrink.{w} _ (hsmSub j)).symm idx).1.1.1 ⊓
                openScottNucleus ((@equivShrink.{w} _ (hsmSub j)).symm idx).1.2.1
                  ((@equivShrink.{w} _ (hsmSub j)).symm idx).1.2.2) := by
          ext idx x
          simp [elem0, eProd]
        rw [heq]
        exact patchFrame_eq_famSup_pairs j)
  let B : IntensionalClopenBasis.{v, w} (PatchFrame.{v, w} L) :=
    { __ := B0
      clopen_elem := fun s ↦ isSmallClopen_listSup hcl0 s }
  exact isSmallStone_of_intensional isSmallCompactFrame_patchFrame ⟨B⟩

/-- `IsSmallStone` instance on `PatchFrame L` whenever `L` is spectral. -/
instance instIsSmallStonePatchFrame [IsSmallSpectral.{v, w} L] :
    IsSmallStone.{v, w} (PatchFrame.{v, w} L) :=
  isSmallStone_patchFrame

end PatchStoneSection

end Papers.arxiv_2402_03134
