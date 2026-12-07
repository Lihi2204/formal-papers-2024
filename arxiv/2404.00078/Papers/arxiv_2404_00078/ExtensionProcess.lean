module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.Defs
public import Papers.arxiv_2404_00078.KakutaniKac
public import Papers.arxiv_2404_00078.OrigamiErgodicity
public import Papers.arxiv_2404_00078.OrigamiEquidistribution

import TauCeti.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Iterative Extension Process and Slope-Polygon Decomposition

This module formalizes Section 5 (`Theorem 4` and modified L-surface termination) of
`arXiv:2404.00078` (*Irreversible and dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang):

- **Kakutani–Kac return setup on left edges** (`edgeSetA`, `edgeSetB`, `edgeSetAB`, `inducedAB`,
  `firstReturnStrip`): bounded return threshold `N₀`, bijectivity and measure preservation of the
  induced map `T* = T|_{A ∪ B}`, and Kac skyscraper decomposition `F(A) ∪ F(B) =ᵐ univ` with
  `phaseMeasure (F(A ∪ B)) = |Sq|` and `1 ≤ phaseMeasure (F(B))`.
- **Iterative extension process** (`extStepSet`, `extInfSet`): decreasing finite-interval-union
  sequence `A = A₀ ⊇ A₁ ⊇ A₂ ⊇ ⋯`, Case 1/Case 2 perfect-balance characterization (eqs. (5.12),
  (5.13), (5.15)), exact surjectivity and `1`-to-`1` dissipative jump invariance on `A_∞`.
- **Lebesgue density and Poincaré recurrence criterion**
  (`ae_mem_recurrentSet_of_flow_invariant_measurePreserving`): any measurable region on which the
  unit-horizontal-step dissipative map is measure-preserving consists a.e. of non-wandering points
  (`recurrentSet`).
- **Theorem 4 (`thm4`, eqs. (5.14), (5.16)) and L-surface termination
  (`lSurface_extension_finite`)**: measure-theoretic identification of `recurrentSet` and
  `transientSet` via `extInfSet` and `extStepSet`, polygonality under finite termination, and
  unconditional polygonality on the `3`-square L-surface `Dynamics.lShapeRegion`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section IntervalAndPolygonAlgebra

private lemma ordConnected_compl_eq_union {I : Set ℝ} (hI : I.OrdConnected) :
    ∃ L U : Set ℝ, L.OrdConnected ∧ U.OrdConnected ∧ Iᶜ = L ∪ U := by
  refine ⟨{ x | ∀ y ∈ I, x < y }, { x | ∀ y ∈ I, y < x },
    ⟨fun _ _ _ hx₂ _ hx y hy ↦ lt_of_le_of_lt hx.2 (hx₂ y hy)⟩,
    ⟨fun _ hx₁ _ _ _ hx y hy ↦ lt_of_lt_of_le (hx₁ y hy) hx.1⟩, ?_⟩
  ext x; simp only [mem_compl_iff, mem_union, mem_ofPred_eq]
  refine ⟨fun hx ↦ by_contra fun hnot ↦ ?_,
    fun h hxI ↦ h.elim (· x hxI |>.false) (· x hxI |>.false)⟩
  push Not at hnot; obtain ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩ := hnot
  exact hx (hI.out hy₁ hy₂ ⟨h₁, h₂⟩)

lemma IsFiniteIntervalUnion.empty : IsFiniteIntervalUnion ∅ :=
  (isFiniteIntervalUnion_def ∅).mpr ⟨0, Fin.elim0, fun k ↦ k.elim0, by simp⟩

lemma IsFiniteIntervalUnion.single {I : Set ℝ} (hI : I.OrdConnected) (hsub : I ⊆ Ico 0 1) :
    IsFiniteIntervalUnion I :=
  (isFiniteIntervalUnion_def I).mpr ⟨1, fun _ ↦ I, fun _ ↦ ⟨hI, hsub⟩, (iUnion_const I).symm⟩

lemma IsFiniteIntervalUnion.union {A B : Set ℝ}
    (hA : IsFiniteIntervalUnion A) (hB : IsFiniteIntervalUnion B) :
    IsFiniteIntervalUnion (A ∪ B) := by
  rcases (isFiniteIntervalUnion_def A).mp hA with ⟨m, IA, hIA, rfl⟩
  rcases (isFiniteIntervalUnion_def B).mp hB with ⟨n, IB, hIB, rfl⟩
  refine (isFiniteIntervalUnion_def _).mpr ⟨m + n, Fin.append IA IB,
    fun k ↦ Fin.addCases (fun i ↦ by simpa using hIA i) (fun j ↦ by simpa using hIB j) k, ?_⟩
  ext x; simp only [mem_union, mem_iUnion]
  exact ⟨by rintro (⟨i, hi⟩ | ⟨j, hj⟩)
            exacts [⟨Fin.castAdd n i, by simpa using hi⟩, ⟨Fin.natAdd m j, by simpa using hj⟩],
    fun ⟨k, hk⟩ ↦ Fin.addCases (fun i hi ↦ Or.inl ⟨i, by simpa using hi⟩)
      (fun j hj ↦ Or.inr ⟨j, by simpa using hj⟩) k hk⟩

lemma IsFiniteIntervalUnion.biUnion_finset {ι : Type*} (s : Finset ι) {f : ι → Set ℝ}
    (hf : ∀ i ∈ s, IsFiniteIntervalUnion (f i)) : IsFiniteIntervalUnion (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsFiniteIntervalUnion.empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma IsFiniteIntervalUnion.inter {A B : Set ℝ}
    (hA : IsFiniteIntervalUnion A) (hB : IsFiniteIntervalUnion B) :
    IsFiniteIntervalUnion (A ∩ B) := by
  rcases (isFiniteIntervalUnion_def A).mp hA with ⟨m, IA, hIA, rfl⟩
  rcases (isFiniteIntervalUnion_def B).mp hB with ⟨n, IB, hIB, rfl⟩
  let e := (finProdFinEquiv (m := m) (n := n)).symm
  refine (isFiniteIntervalUnion_def _).mpr ⟨m * n, fun k ↦ IA (e k).1 ∩ IB (e k).2,
    fun _ ↦ ⟨(hIA _).1.inter (hIB _).1, inter_subset_left.trans (hIA _).2⟩, ?_⟩
  ext x; simp only [mem_inter_iff, mem_iUnion]
  exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨e.symm (i, j), by rw [Equiv.apply_symm_apply]; exact ⟨hi, hj⟩⟩,
    fun ⟨k, h1, h2⟩ ↦ ⟨⟨(e k).1, h1⟩, ⟨(e k).2, h2⟩⟩⟩

lemma IsFiniteIntervalUnion.sdiff {A B : Set ℝ}
    (hA : IsFiniteIntervalUnion A) (hB : IsFiniteIntervalUnion B) :
    IsFiniteIntervalUnion (A \ B) := by
  rcases (isFiniteIntervalUnion_def B).mp hB with ⟨n, IB, hIB, hBeq⟩; rw [hBeq]; clear hB hBeq
  induction n with
  | zero => simpa [show (⋃ k : Fin 0, IB k) = ∅ from by simp] using hA
  | succ n ih =>
    have hsplit : A \ (⋃ k : Fin (n + 1), IB k) =
        (A \ ⋃ k : Fin n, IB k.castSucc) ∩ (Ico 0 1 ∩ (IB (Fin.last n))ᶜ) := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
      refine ⟨fun ⟨hxA, hn⟩ ↦ ⟨⟨hxA, fun h ↦ hn <| let ⟨k, hk⟩ := mem_iUnion.mp h
          mem_iUnion.mpr ⟨k.castSucc, hk⟩⟩, hA.subset_Ico hxA,
          fun h ↦ hn (mem_iUnion.mpr ⟨Fin.last n, h⟩)⟩, fun ⟨⟨hxA, h1⟩, _, h2⟩ ↦ ⟨hxA, fun h ↦ ?_⟩⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp h; rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      exacts [h1 (mem_iUnion.mpr ⟨j, hk⟩), h2 hk]
    obtain ⟨L, U, hL, hU, hcompl⟩ := ordConnected_compl_eq_union (hIB (Fin.last n)).1
    rw [hsplit, hcompl, inter_union_distrib_left]
    exact (ih (fun k ↦ IB k.castSucc) (fun k ↦ hIB k.castSucc)).inter
      ((IsFiniteIntervalUnion.single (ordConnected_Ico.inter hL) inter_subset_left).union
        (IsFiniteIntervalUnion.single (ordConnected_Ico.inter hU) inter_subset_left))

lemma IsFiniteIntervalUnion.volume_pos_iff_interior_nonempty {B : Set ℝ}
    (hB : IsFiniteIntervalUnion B) : 0 < volume B ↔ (interior B).Nonempty := by
  refine ⟨fun hpos ↦ by_contra fun hemp ↦ ?_, fun ⟨y, hy⟩ ↦
    (isOpen_interior.measure_pos volume ⟨y, hy⟩).trans_le (measure_mono interior_subset)⟩
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rcases (isFiniteIntervalUnion_def B).mp hB with ⟨n, I, hI, rfl⟩
  refine hpos.ne' (measure_iUnion_null fun k ↦ Set.Subsingleton.measure_zero (fun x hx y hy ↦ ?_) _)
  by_contra hne
  have hint_k : interior (I k) = ∅ := eq_empty_of_subset (interior_mono (subset_iUnion I k)) hemp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (mem_interior.mpr ⟨Ioo x y, fun z hz ↦ (hI k).1.out hx hy ⟨hz.1.le, hz.2.le⟩,
      isOpen_Ioo, by linarith, by linarith⟩ : (x + y) / 2 ∈ interior (I k)) (by simp [hint_k])
  · exact absurd (mem_interior.mpr ⟨Ioo y x, fun z hz ↦ (hI k).1.out hy hx ⟨hz.1.le, hz.2.le⟩,
      isOpen_Ioo, by linarith, by linarith⟩ : (y + x) / 2 ∈ interior (I k)) (by simp [hint_k])

namespace DissipativeSystem

variable {Sq : Type*}

lemma isExactSlopePolygonUnion_empty (P : DissipativeSystem Sq) (α : ℝ) :
    P.IsExactSlopePolygonUnion α ∅ :=
  (P.isExactSlopePolygonUnion_def α ∅).mpr ⟨0, Fin.elim0, Fin.elim0, Fin.elim0,
    fun k ↦ k.elim0, by simp⟩

lemma isExactSlopePolygonUnion_single (P : DissipativeSystem Sq) (α : ℝ)
    (c : Sq) {Ix Iy : Set ℝ} (hIx : Ix.OrdConnected) (hIy : Iy.OrdConnected) :
    P.IsExactSlopePolygonUnion α (P.slopeStrip α c Ix Iy) :=
  (P.isExactSlopePolygonUnion_def α _).mpr ⟨1, fun _ ↦ c, fun _ ↦ Ix, fun _ ↦ Iy,
    fun _ ↦ ⟨hIx, hIy⟩, (iUnion_const _).symm⟩

lemma isExactSlopePolygonUnion_univ [Finite Sq] (P : DissipativeSystem Sq) (α : ℝ) :
    P.IsExactSlopePolygonUnion α Set.univ := by
  let _ : Fintype Sq := Fintype.ofFinite Sq
  let e : Fin (Fintype.card Sq) ≃ Sq := (Fintype.equivFin _).symm
  refine (P.isExactSlopePolygonUnion_def α Set.univ).mpr ⟨Fintype.card Sq, e,
    fun _ ↦ Set.univ, fun _ ↦ Set.univ, fun _ ↦ ⟨ordConnected_univ, ordConnected_univ⟩, ?_⟩
  ext p; simp only [mem_univ, mem_iUnion, mem_slopeStrip_iff, true_and, and_true, true_iff]
  exact ⟨e.symm (origamiBackwardStep P.origami α p.1).1, (e.apply_symm_apply _).symm⟩

lemma IsExactSlopePolygonUnion.union {P : DissipativeSystem Sq} {α : ℝ}
    {S₁ S₂ : Set P.SystemDomain}
    (h₁ : P.IsExactSlopePolygonUnion α S₁) (h₂ : P.IsExactSlopePolygonUnion α S₂) :
    P.IsExactSlopePolygonUnion α (S₁ ∪ S₂) := by
  rcases (P.isExactSlopePolygonUnion_def α S₁).mp h₁ with ⟨m, c₁, Ix₁, Iy₁, hord₁, rfl⟩
  rcases (P.isExactSlopePolygonUnion_def α S₂).mp h₂ with ⟨n, c₂, Ix₂, Iy₂, hord₂, rfl⟩
  refine (P.isExactSlopePolygonUnion_def α _).mpr ⟨m + n, Fin.append c₁ c₂, Fin.append Ix₁ Ix₂,
    Fin.append Iy₁ Iy₂, fun k ↦ Fin.addCases (fun i ↦ by simpa using hord₁ i)
      (fun j ↦ by simpa using hord₂ j) k, ?_⟩
  ext p; simp only [mem_union, mem_iUnion]
  exact ⟨by rintro (⟨i, hi⟩ | ⟨j, hj⟩)
            exacts [⟨Fin.castAdd n i, by simpa using hi⟩, ⟨Fin.natAdd m j, by simpa using hj⟩],
    fun ⟨k, hk⟩ ↦ Fin.addCases (fun i hi ↦ Or.inl ⟨i, by simpa using hi⟩)
      (fun j hj ↦ Or.inr ⟨j, by simpa using hj⟩) k hk⟩

lemma IsExactSlopePolygonUnion.biUnion_finset {P : DissipativeSystem Sq} {α : ℝ} {ι : Type*}
    (s : Finset ι) {f : ι → Set P.SystemDomain}
    (hf : ∀ i ∈ s, P.IsExactSlopePolygonUnion α (f i)) :
    P.IsExactSlopePolygonUnion α (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using P.isExactSlopePolygonUnion_empty α
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma IsExactSlopePolygonUnion.inter {P : DissipativeSystem Sq} {α : ℝ}
    {S₁ S₂ : Set P.SystemDomain}
    (h₁ : P.IsExactSlopePolygonUnion α S₁) (h₂ : P.IsExactSlopePolygonUnion α S₂) :
    P.IsExactSlopePolygonUnion α (S₁ ∩ S₂) := by
  classical
  rcases (P.isExactSlopePolygonUnion_def α S₁).mp h₁ with ⟨m, c₁, Ix₁, Iy₁, hord₁, rfl⟩
  rcases (P.isExactSlopePolygonUnion_def α S₂).mp h₂ with ⟨n, c₂, Ix₂, Iy₂, hord₂, rfl⟩
  let e := (finProdFinEquiv (m := m) (n := n)).symm
  let Ix (k : Fin (m * n)) := if c₁ (e k).1 = c₂ (e k).2 then Ix₁ (e k).1 ∩ Ix₂ (e k).2 else ∅
  let Iy (k : Fin (m * n)) := if c₁ (e k).1 = c₂ (e k).2 then Iy₁ (e k).1 ∩ Iy₂ (e k).2 else ∅
  refine (P.isExactSlopePolygonUnion_def α _).mpr
    ⟨m * n, fun k ↦ c₁ (e k).1, Ix, Iy, fun k ↦ ?_, ?_⟩
  · dsimp only [Ix, Iy]; split_ifs
    exacts [⟨(hord₁ _).1.inter (hord₂ _).1, (hord₁ _).2.inter (hord₂ _).2⟩,
      ⟨ordConnected_empty, ordConnected_empty⟩]
  · ext p; simp only [mem_inter_iff, mem_iUnion, mem_slopeStrip_iff]
    refine ⟨fun ⟨⟨i, hxi, hci, hyi⟩, ⟨j, hxj, hcj, hyj⟩⟩ ↦ ⟨e.symm (i, j), ?_⟩,
      fun ⟨k, hxk, hck, hyk⟩ ↦ ?_⟩
    · dsimp only [Ix, Iy]; rw [Equiv.apply_symm_apply]
      simp [hci, hci.symm.trans hcj, hxi, hxj, hyi, hyj]
    · dsimp only [Ix, Iy] at hxk hyk; by_cases hceq : c₁ (e k).1 = c₂ (e k).2
      · simp only [hceq, ↓reduceIte, mem_inter_iff] at hxk hyk
        exact ⟨⟨(e k).1, hxk.1, hck, hyk.1⟩, ⟨(e k).2, hxk.2, hck.trans hceq, hyk.2⟩⟩
      · simp [hceq] at hxk

private lemma isExactSlopePolygonUnion_compl_slopeStrip [Finite Sq]
    (P : DissipativeSystem Sq) (α : ℝ) (c : Sq) {Ix Iy : Set ℝ}
    (hIx : Ix.OrdConnected) (hIy : Iy.OrdConnected) :
    P.IsExactSlopePolygonUnion α (P.slopeStrip α c Ix Iy)ᶜ := by
  classical
  let _ : Fintype Sq := Fintype.ofFinite Sq
  obtain ⟨Lx, Ux, hLx, hUx, hIxc⟩ := ordConnected_compl_eq_union hIx
  obtain ⟨Ly, Uy, hLy, hUy, hIyc⟩ := ordConnected_compl_eq_union hIy
  have heq : (P.slopeStrip α c Ix Iy)ᶜ =
      (⋃ c' ∈ Finset.univ.erase c, P.slopeStrip α c' Set.univ Set.univ) ∪
      ((P.slopeStrip α c Lx Set.univ ∪ P.slopeStrip α c Ux Set.univ) ∪
       (P.slopeStrip α c Set.univ Ly ∪ P.slopeStrip α c Set.univ Uy)) := by
    ext p; simp only [mem_compl_iff, mem_slopeStrip_iff, mem_union, mem_iUnion,
      Finset.mem_erase, Finset.mem_univ, and_true, mem_univ, true_and]
    by_cases hpc : (origamiBackwardStep P.origami α p.1).1 = c
    · refine ⟨fun hnot ↦ Or.inr ?_, ?_⟩
      · by_cases hx : p.1.2.1 ∈ Ix
        · rcases (hIyc ▸ (fun hyI ↦ hnot ⟨hx, hpc, hyI⟩) :
              (origamiBackwardStep P.origami α p.1).2 ∈ Ly ∪ Uy) with hy | hy
          exacts [Or.inr (Or.inl ⟨hpc, hy⟩), Or.inr (Or.inr ⟨hpc, hy⟩)]
        · rcases (hIxc ▸ hx : p.1.2.1 ∈ Lx ∪ Ux) with hx' | hx'
          exacts [Or.inl (Or.inl ⟨hx', hpc⟩), Or.inl (Or.inr ⟨hx', hpc⟩)]
      · rintro (⟨c', hc', hc'eq⟩ | (((⟨hx, _⟩ | ⟨hx, _⟩)) | (⟨_, hy⟩ | ⟨_, hy⟩))) ⟨hxI, _, hyI⟩
        exacts [hc' (hc'eq.symm.trans hpc), (hIxc ▸ Or.inl hx : p.1.2.1 ∈ Ixᶜ) hxI,
          (hIxc ▸ Or.inr hx : p.1.2.1 ∈ Ixᶜ) hxI,
          (hIyc ▸ Or.inl hy : (origamiBackwardStep P.origami α p.1).2 ∈ Iyᶜ) hyI,
          (hIyc ▸ Or.inr hy : (origamiBackwardStep P.origami α p.1).2 ∈ Iyᶜ) hyI]
    · simp [hpc]
  rw [heq]
  exact (IsExactSlopePolygonUnion.biUnion_finset _ fun c' _ ↦
      P.isExactSlopePolygonUnion_single α c' ordConnected_univ ordConnected_univ).union
    (((P.isExactSlopePolygonUnion_single α c hLx ordConnected_univ).union
      (P.isExactSlopePolygonUnion_single α c hUx ordConnected_univ)).union
      ((P.isExactSlopePolygonUnion_single α c ordConnected_univ hLy).union
        (P.isExactSlopePolygonUnion_single α c ordConnected_univ hUy)))

lemma IsExactSlopePolygonUnion.compl [Finite Sq] {P : DissipativeSystem Sq} {α : ℝ}
    {S : Set P.SystemDomain}
    (h : P.IsExactSlopePolygonUnion α S) : P.IsExactSlopePolygonUnion α Sᶜ := by
  rcases (P.isExactSlopePolygonUnion_def α S).mp h with ⟨m, c, Ix, Iy, hord, hSeq⟩
  rw [hSeq]; clear h hSeq
  induction m with
  | zero =>
    simpa [show (⋃ k : Fin 0, P.slopeStrip α (c k) (Ix k) (Iy k))ᶜ = Set.univ from by simp] using
      P.isExactSlopePolygonUnion_univ α
  | succ m ih =>
    have hsplit : (⋃ k : Fin (m + 1), P.slopeStrip α (c k) (Ix k) (Iy k))ᶜ =
        (⋃ k : Fin m, P.slopeStrip α (c k.castSucc) (Ix k.castSucc) (Iy k.castSucc))ᶜ ∩
        (P.slopeStrip α (c (Fin.last m)) (Ix (Fin.last m)) (Iy (Fin.last m)))ᶜ := by
      ext p; simp only [mem_compl_iff, mem_inter_iff]
      refine ⟨fun hn ↦ ⟨fun h ↦ hn <| let ⟨k, hk⟩ := mem_iUnion.mp h
            mem_iUnion.mpr ⟨k.castSucc, hk⟩,
          fun h ↦ hn (mem_iUnion.mpr ⟨Fin.last m, h⟩)⟩, fun ⟨h1, h2⟩ h ↦ ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp h; rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      exacts [h1 (mem_iUnion.mpr ⟨j, hk⟩), h2 hk]
    rw [hsplit]
    exact (ih (fun k ↦ c k.castSucc) (fun k ↦ Ix k.castSucc) (fun k ↦ Iy k.castSucc)
      (fun k ↦ hord k.castSucc)).inter
      (isExactSlopePolygonUnion_compl_slopeStrip P α _ (hord (Fin.last m)).1 (hord (Fin.last m)).2)

lemma IsSlopePolygonUnion.congr_ae [MeasurableSpace Sq] {P : DissipativeSystem Sq} {α : ℝ}
    {S₁ S₂ : Set P.SystemDomain}
    (h : P.IsSlopePolygonUnion α S₁) (hae : S₁ =ᵐ[P.phaseMeasure] S₂) :
    P.IsSlopePolygonUnion α S₂ := by
  rcases (P.isSlopePolygonUnion_def α S₁).mp h with ⟨m, c, Ix, Iy, hord, hS₁⟩
  exact (P.isSlopePolygonUnion_def α S₂).mpr ⟨m, c, Ix, Iy, hord, hae.symm.trans hS₁⟩

lemma IsSlopePolygonUnion.compl [Finite Sq] [MeasurableSpace Sq] {P : DissipativeSystem Sq}
    {α : ℝ} {S : Set P.SystemDomain}
    (h : P.IsSlopePolygonUnion α S) : P.IsSlopePolygonUnion α Sᶜ := by
  rcases (P.isSlopePolygonUnion_def α S).mp h with ⟨m, c, Ix, Iy, hord, hS⟩
  exact IsSlopePolygonUnion.congr_ae
    (IsExactSlopePolygonUnion.compl
      ((P.isExactSlopePolygonUnion_def α _).mpr ⟨m, c, Ix, Iy, hord, rfl⟩)).isSlopePolygonUnion
    hS.symm.compl

end DissipativeSystem

end IntervalAndPolygonAlgebra

section BarrierReturnSetup

private lemma equiv_symm_iterate_apply {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) :
    ∀ k : ℕ, ∀ x : X, (e.symm)^[k] (e^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.symm_apply_apply]
    exact equiv_symm_iterate_apply e k x

private lemma equiv_iterate_symm_apply {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) :
    ∀ k : ℕ, ∀ x : X, e^[k] ((e.symm)^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.apply_symm_apply]
    exact equiv_iterate_symm_apply e k x

private lemma count_prod_eq_restrict_Ico {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {T : Set (Sq × ℝ)} (hTm : MeasurableSet T)
    (hT : T ⊆ univ ×ˢ Ico 0 1) :
    (Measure.count.prod volume) T =
      (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))) T := by
  rw [Measure.prod_apply hTm, Measure.prod_apply hTm, lintegral_count, lintegral_count]
  refine tsum_congr fun c ↦ ?_
  have hsub_c : Prod.mk c ⁻¹' T ⊆ Ico 0 1 := fun _ hy ↦ (hT hy).2
  rw [Measure.restrict_apply (measurable_prodMk_left hTm), inter_eq_left.mpr hsub_c]

private lemma measurable_firstReturnTime {X : Type*} [MeasurableSpace X] {T : X → X}
    (hTm : Measurable T) {S : Set X} (hSm : MeasurableSet S) :
    Measurable (firstReturnTime T S) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have heq : firstReturnTime T S ⁻¹' {0} = (⋃ m : ℕ, T^[m + 1] ⁻¹' S)ᶜ := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun h0 m hm ↦ ?_, fun hno ↦ ?_⟩
      · have hpos := (Nat.sInf_mem (⟨m + 1, Nat.succ_pos m, hm⟩ :
          ({ n : ℕ | 1 ≤ n ∧ T^[n] p ∈ S }).Nonempty)).1
        rw [← firstReturnTime_def, h0] at hpos; omega
      · have hemp : { n : ℕ | 1 ≤ n ∧ T^[n] p ∈ S } = ∅ := by
          ext n; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro hn1
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn1)
          exact hno m
        rw [firstReturnTime_def, hemp, Nat.sInf_empty]
    rw [heq]; exact (MeasurableSet.iUnion fun m ↦ hSm.preimage (hTm.iterate (m + 1))).compl
  · have heq : firstReturnTime T S ⁻¹' {k} = (T^[k] ⁻¹' S) \ ⋃ m ∈ Ico 1 k, T^[m] ⁻¹' S := by
      ext p; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_iUnion, mem_Ico,
        not_exists]
      refine ⟨fun hfk ↦ ?_, fun ⟨hkp, hno⟩ ↦ le_antisymm (Nat.sInf_le ⟨hk, hkp⟩) ?_⟩
      · have hne : ({ n : ℕ | 1 ≤ n ∧ T^[n] p ∈ S }).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [firstReturnTime_def, hemp, Nat.sInf_empty] at hfk; omega
        have hmem := Nat.sInf_mem hne; rw [← firstReturnTime_def, hfk] at hmem
        refine ⟨hmem.2, fun m ⟨hm1, hmk⟩ hmp ↦ ?_⟩
        have hle := Nat.sInf_le (s := { n : ℕ | 1 ≤ n ∧ T^[n] p ∈ S }) ⟨hm1, hmp⟩
        rw [← firstReturnTime_def, hfk] at hle; omega
      · by_contra! hlt
        have hmem := Nat.sInf_mem (⟨k, hk, hkp⟩ : ({ n : ℕ | 1 ≤ n ∧ T^[n] p ∈ S }).Nonempty)
        exact hno _ ⟨hmem.1, hlt⟩ hmem.2
    rw [heq]; exact (hSm.preimage (hTm.iterate k)).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hSm.preimage (hTm.iterate m))

lemma measurable_origamiBackwardStep {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ) :
    Measurable (origamiBackwardStep O α) := by
  have hz : Measurable fun p : Sq × ℝ × ℝ ↦ p.2.2 - α * p.2.1 :=
    (measurable_snd.comp measurable_snd).sub ((measurable_fst.comp measurable_snd).const_mul α)
  have hfst : Measurable fun p : Sq × ℝ × ℝ ↦
      (O.σb ^ (-⌊p.2.2 - α * p.2.1⌋).toNat)⁻¹ p.1 := fun U hU ↦ by
    rw [show (fun p : Sq × ℝ × ℝ ↦ (O.σb ^ (-⌊p.2.2 - α * p.2.1⌋).toNat)⁻¹ p.1) ⁻¹' U =
        ⋃ k : ℕ, (fun p : Sq × ℝ × ℝ ↦ (-⌊p.2.2 - α * p.2.1⌋).toNat) ⁻¹' {k} ∩
          (fun p : Sq × ℝ × ℝ ↦ (O.σb ^ k)⁻¹ p.1) ⁻¹' U from by ext p; simp [eq_comm]]
    exact MeasurableSet.iUnion fun k ↦
      (((measurable_of_countable fun z : ℤ ↦ (-z).toNat).comp
        (Int.measurable_floor.comp hz)) (measurableSet_singleton k)).inter
        (((measurable_of_countable fun c : Sq ↦ (O.σb ^ k)⁻¹ c).comp measurable_fst) hU)
  rw [funext (origamiBackwardStep_def O α)]; exact hfst.prodMk (measurable_fract.comp hz)

/-- Target vertical interval `A = {jumpTargetSquare} × B` on the left vertical edges. -/
def edgeSetA {Sq : Type*} (P : DissipativeSystem Sq) : Set (Sq × ℝ) :=
  {P.jumpTargetSquare} ×ˢ P.barrierSet

lemma edgeSetA_def {Sq : Type*} (P : DissipativeSystem Sq) :
    edgeSetA P = {P.jumpTargetSquare} ×ˢ P.barrierSet := by rfl

@[simp]
lemma mem_edgeSetA_iff {Sq : Type*} {P : DissipativeSystem Sq} {p : Sq × ℝ} :
    p ∈ edgeSetA P ↔ p.1 = P.jumpTargetSquare ∧ p.2 ∈ P.barrierSet := by simp [edgeSetA]

/-- Barrier vertical interval `B = {σa barrierSquare} × B` viewed on the left edge of the square
immediately to the right of `barrierSquare`. -/
def edgeSetB {Sq : Type*} (P : DissipativeSystem Sq) : Set (Sq × ℝ) :=
  {P.origami.σa P.barrierSquare} ×ˢ P.barrierSet

lemma edgeSetB_def {Sq : Type*} (P : DissipativeSystem Sq) :
    edgeSetB P = {P.origami.σa P.barrierSquare} ×ˢ P.barrierSet := by rfl

@[simp]
lemma mem_edgeSetB_iff {Sq : Type*} {P : DissipativeSystem Sq} {p : Sq × ℝ} :
    p ∈ edgeSetB P ↔ p.1 = P.origami.σa P.barrierSquare ∧ p.2 ∈ P.barrierSet := by simp [edgeSetB]

/-- Combined return target `A ∪ B` on the left vertical edges. -/
def edgeSetAB {Sq : Type*} (P : DissipativeSystem Sq) : Set (Sq × ℝ) := edgeSetA P ∪ edgeSetB P

lemma edgeSetAB_def {Sq : Type*} (P : DissipativeSystem Sq) :
    edgeSetAB P = edgeSetA P ∪ edgeSetB P := by rfl

@[simp]
lemma mem_edgeSetAB_iff {Sq : Type*} {P : DissipativeSystem Sq} {p : Sq × ℝ} :
    p ∈ edgeSetAB P ↔
      (p.1 = P.jumpTargetSquare ∨ p.1 = P.origami.σa P.barrierSquare) ∧ p.2 ∈ P.barrierSet := by
  simp [edgeSetAB, or_and_right]

lemma disjoint_edgeSetA_edgeSetB {Sq : Type*} (P : DissipativeSystem Sq) :
    Disjoint (edgeSetA P) (edgeSetB P) :=
  disjoint_left.mpr fun _ hA hB ↦ P.distinctVertEdge
    ((mem_edgeSetA_iff.mp hA).1.symm.trans (mem_edgeSetB_iff.mp hB).1)

lemma edgeSetA_subset_edgeSetAB {Sq : Type*} (P : DissipativeSystem Sq) :
    edgeSetA P ⊆ edgeSetAB P := subset_union_left (s := edgeSetA P)

lemma edgeSetB_subset_edgeSetAB {Sq : Type*} (P : DissipativeSystem Sq) :
    edgeSetB P ⊆ edgeSetAB P := subset_union_right (t := edgeSetB P)

lemma edgeSetA_subset_Ico {Sq : Type*} (P : DissipativeSystem Sq) :
    edgeSetA P ⊆ univ ×ˢ Ico 0 1 :=
  fun _ hp ↦ ⟨trivial, P.barrierFiniteUnion.subset_Ico (mem_edgeSetA_iff.mp hp).2⟩

lemma edgeSetB_subset_Ico {Sq : Type*} (P : DissipativeSystem Sq) :
    edgeSetB P ⊆ univ ×ˢ Ico 0 1 :=
  fun _ hp ↦ ⟨trivial, P.barrierFiniteUnion.subset_Ico (mem_edgeSetB_iff.mp hp).2⟩

lemma edgeSetAB_subset_Ico {Sq : Type*} (P : DissipativeSystem Sq) :
    edgeSetAB P ⊆ univ ×ˢ Ico 0 1 :=
  union_subset (edgeSetA_subset_Ico P) (edgeSetB_subset_Ico P)

lemma measurableSet_edgeSetA {Sq : Type*} [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) : MeasurableSet (edgeSetA P) :=
  (measurableSet_singleton _).prod P.barrierFiniteUnion.measurableSet

lemma measurableSet_edgeSetB {Sq : Type*} [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) : MeasurableSet (edgeSetB P) :=
  (measurableSet_singleton _).prod P.barrierFiniteUnion.measurableSet

lemma measurableSet_edgeSetAB {Sq : Type*} [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) : MeasurableSet (edgeSetAB P) :=
  (measurableSet_edgeSetA P).union (measurableSet_edgeSetB P)

lemma openBarrierSet_nonempty_iff_volume_pos {Sq : Type*} (P : DissipativeSystem Sq) :
    P.openBarrierSet.Nonempty ↔ 0 < volume P.barrierSet := by
  rw [P.openBarrierSet_def, P.barrierFiniteUnion.volume_pos_iff_interior_nonempty]

/-- Kakutani induced map `T* = T|_{A ∪ B}` of ordinary slope-`α` edge flow on `edgeSetAB P`. -/
noncomputable def inducedAB {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    Sq × ℝ → Sq × ℝ :=
  inducedMap (origamiEdgeMap P.origami α) (edgeSetAB P)

lemma inducedAB_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (p : Sq × ℝ) :
    inducedAB P α p =
      (origamiEdgeMap P.origami α)^[firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) p]
        p := by rfl

private noncomputable def origamiEdgeEquiv {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ) :
    (Sq × ℝ) ≃ᵐ (Sq × ℝ) where
  toFun p := by classical exact if p.2 ∈ Ico 0 1 then origamiEdgeMap O α p else p
  invFun p := by classical exact if p.2 ∈ Ico 0 1 then origamiEdgeInv O α p else p
  left_inv p := by
    classical
    by_cases hp : p.2 ∈ Ico 0 1 <;>
      simp [hp, origamiEdgeMap_snd_mem_Ico O α p, origamiEdgeInv_origamiEdgeMap]
  right_inv p := by
    classical
    by_cases hp : p.2 ∈ Ico 0 1 <;>
      simp [hp, origamiEdgeInv_snd_mem_Ico O α p, origamiEdgeMap_origamiEdgeInv]
  measurable_toFun := by
    classical
    exact Measurable.ite (measurableSet_Ico.preimage measurable_snd)
      (measurable_origamiEdgeMap O α) measurable_id
  measurable_invFun := by
    classical
    have hg : Measurable fun p : Sq × ℝ ↦ (O.σa⁻¹ p.1, (1 : ℝ), p.2) :=
      ((measurable_of_countable ⇑O.σa⁻¹).comp measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd)
    have hfn : origamiEdgeInv O α =
        origamiBackwardStep ⟨1, O.σb⟩ α ∘ fun p : Sq × ℝ ↦ (O.σa⁻¹ p.1, (1 : ℝ), p.2) := by
      ext p <;> rw [Function.comp_apply, origamiBackwardStep_def, origamiEdgeInv_def] <;> simp
    exact Measurable.ite (measurableSet_Ico.preimage measurable_snd)
      (hfn ▸ (measurable_origamiBackwardStep ⟨1, O.σb⟩ α).comp hg) measurable_id

private lemma origamiEdgeEquiv_apply_of_mem {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ)
    {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) : origamiEdgeEquiv O α p = origamiEdgeMap O α p :=
  ite_eq_left_iff.mpr fun hn ↦ (hn hp).elim

private lemma origamiEdgeEquiv_symm_apply_of_mem {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ)
    {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) : (origamiEdgeEquiv O α).symm p = origamiEdgeInv O α p :=
  ite_eq_left_iff.mpr fun hn ↦ (hn hp).elim

private lemma origamiEdgeEquiv_iterate_of_mem_Ico {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ)
    {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) :
    ∀ n : ℕ, (origamiEdgeEquiv O α)^[n] p = (origamiEdgeMap O α)^[n] p
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      origamiEdgeEquiv_iterate_of_mem_Ico O α hp n]
    exact origamiEdgeEquiv_apply_of_mem O α (Nat.casesOn n hp fun k ↦ by
      rw [Function.iterate_succ_apply']; exact origamiEdgeMap_snd_mem_Ico O α _)

private lemma origamiEdgeEquiv_symm_iterate_of_mem_Ico {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ)
    {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) :
    ∀ n : ℕ, ((origamiEdgeEquiv O α).symm)^[n] p = (origamiEdgeInv O α)^[n] p
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      origamiEdgeEquiv_symm_iterate_of_mem_Ico O α hp n]
    exact origamiEdgeEquiv_symm_apply_of_mem O α (Nat.casesOn n hp fun k ↦ by
      rw [Function.iterate_succ_apply']; exact origamiEdgeInv_snd_mem_Ico O α _)

private lemma firstReturnTime_origamiEdgeEquiv_eq {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ)
    (S : Set (Sq × ℝ)) {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) :
    firstReturnTime (origamiEdgeEquiv O α) S p = firstReturnTime (origamiEdgeMap O α) S p := by
  rw [firstReturnTime_def, firstReturnTime_def]; congr 1; ext n
  simp only [mem_ofPred_eq, origamiEdgeEquiv_iterate_of_mem_Ico O α hp n]

private lemma returnLevelSet_origamiEdgeEquiv_eq {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ)
    {S : Set (Sq × ℝ)} (hS : S ⊆ univ ×ˢ Ico 0 1) (n : ℕ) :
    returnLevelSet (origamiEdgeEquiv O α) S n = returnLevelSet (origamiEdgeMap O α) S n := by
  ext p; rw [mem_returnLevelSet_iff, mem_returnLevelSet_iff]
  by_cases hpS : p ∈ S
  · simp_rw [origamiEdgeEquiv_iterate_of_mem_Ico O α (hS hpS).2]
  · simp [hpS]

private lemma origamiEdgeMeasure_supp_compl {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq] :
    origamiEdgeMeasure Sq (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = 0 := by
  rw [show (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = univ ×ˢ (Ico (0 : ℝ) 1)ᶜ from by
      ext ⟨_, _⟩; simp,
    origamiEdgeMeasure_def, smul_apply, smul_eq_mul, Measure.prod_prod,
    Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty, mul_zero,
    mul_zero]

private lemma measurePreserving_origamiEdgeEquiv {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (O : Dynamics.Origami Sq) {α : ℝ} (hα : 0 ≤ α) :
    MeasurePreserving (origamiEdgeEquiv O α) (origamiEdgeMeasure Sq) (origamiEdgeMeasure Sq) := by
  have hae : (origamiEdgeEquiv O α : Sq × ℝ → Sq × ℝ) =ᵐ[origamiEdgeMeasure Sq]
      origamiEdgeMap O α := by
    refine ae_iff.mpr (measure_mono_null ?_ origamiEdgeMeasure_supp_compl)
    intro p hp hpI; exact hp (origamiEdgeEquiv_apply_of_mem O α hpI.2)
  exact ⟨(origamiEdgeEquiv O α).measurable,
    (Measure.map_congr hae).trans (measurePreserving_origamiEdgeMap O hα).map_eq⟩

private lemma measurePreserving_origamiEdgeEquiv_count_prod {Sq : Type*} [Finite Sq]
    [Nonempty Sq] [MeasurableSpace Sq] [MeasurableSingletonClass Sq] (O : Dynamics.Origami Sq)
    {α : ℝ} (hα : 0 ≤ α) :
    MeasurePreserving (origamiEdgeEquiv O α)
      (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1)))
      (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))) := by
  let _ : Fintype Sq := Fintype.ofFinite Sq
  have hsmul : (Fintype.card Sq : ℝ≥0∞) • origamiEdgeMeasure Sq =
      Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1)) := by
    rw [origamiEdgeMeasure_def, smul_smul, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_smul]
  exact hsmul ▸ (measurePreserving_origamiEdgeEquiv O hα).smul_measure _

private lemma exists_Ioo_subset_openBarrierSet {Sq : Type*} {P : DissipativeSystem Sq}
    (hne : P.openBarrierSet.Nonempty) :
    ∃ u v : ℝ, u < v ∧ Ioo u v ⊆ Ioo 0 1 ∧ Ioo u v ⊆ P.openBarrierSet := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (P.openBarrierSet_def ▸ isOpen_interior) y₀ hy₀
  have hsub : Ioo (y₀ - ε / 2) (y₀ + ε / 2) ⊆ P.openBarrierSet := fun y hy ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hy.1, hy.2, hε], by linarith [hy.1, hy.2, hε]⟩
  exact ⟨y₀ - ε / 2, y₀ + ε / 2, by linarith, hsub.trans P.openBarrierSet_subset_Ioo, hsub⟩

/-- Uniform Gutkin–Veech hitting-time bound `N₀` for both forward and inverse ordinary edge maps to
`edgeSetAB P` when `0 < α` is irrational and `P.openBarrierSet` is nonempty. -/
theorem exists_uniform_return_bound_edgeSetAB {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      (∀ p : Sq × ℝ, p.2 ∈ Ico 0 1 →
        1 ≤ firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) p ∧
        firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) p ≤ N₀ ∧
        (origamiEdgeMap P.origami α)^[
          firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) p] p ∈ edgeSetAB P) ∧
      (∀ p : Sq × ℝ, p.2 ∈ Ico 0 1 →
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ N₀ ∧ (origamiEdgeInv P.origami α)^[m] p ∈ edgeSetAB P) := by
  obtain ⟨u, v, huv, hIoo01, hIoob⟩ := exists_Ioo_subset_openBarrierSet hne
  have hsubA : ({P.jumpTargetSquare} : Set Sq) ×ˢ Ioo u v ⊆ edgeSetAB P :=
    fun ⟨_, _⟩ ⟨hc, hy⟩ ↦ edgeSetA_subset_edgeSetAB P
      (mem_edgeSetA_iff.mpr ⟨hc, (P.openBarrierSet_def ▸ interior_subset) (hIoob hy)⟩)
  obtain ⟨N₁, hN₁⟩ := origamiEdgeMap_uniform_hitting_time P.origami P.isConnected_origami hα0 hα
    P.jumpTargetSquare huv hIoo01
  obtain ⟨N₂, hN₂⟩ := origamiEdgeInv_uniform_hitting_time P.origami P.isConnected_origami hα0 hα
    P.jumpTargetSquare huv hIoo01
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun ⟨c, y⟩ hy ↦ ?_, fun ⟨c, y⟩ hy ↦ ?_⟩
  · obtain ⟨n, hn1, hnN₁, hhit⟩ := hN₁ c y hy
    let S_ret := { k : ℕ | 1 ≤ k ∧ (origamiEdgeMap P.origami α)^[k] (c, y) ∈ edgeSetAB P }
    have hn_mem : n ∈ S_ret := ⟨hn1, hsubA hhit⟩
    have hsInf : sInf S_ret ∈ S_ret := Nat.sInf_mem ⟨n, hn_mem⟩
    exact ⟨hsInf.1, (Nat.sInf_le hn_mem).trans
      (hnN₁.trans ((le_max_left _ _).trans (le_max_right _ _))), hsInf.2⟩
  · obtain ⟨m, hm1, hmN₂, hhit⟩ := hN₂ c y hy
    exact ⟨m, hm1, hmN₂.trans ((le_max_right _ _).trans (le_max_right _ _)), hsubA hhit⟩

/-- Bijectivity of the Kakutani induced map `inducedAB P α` on `edgeSetAB P`. -/
theorem bijOn_inducedAB {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    BijOn (inducedAB P α) (edgeSetAB P) (edgeSetAB P) := by
  let _ : MeasurableSpace Sq := ⊤
  have : DiscreteMeasurableSpace Sq := ⟨fun _ ↦ trivial⟩
  obtain ⟨_, _, hfwd, hinv⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  let e := origamiEdgeEquiv P.origami α
  refine ⟨fun p hp ↦ inducedAB_def P α p ▸ (hfwd p (edgeSetAB_subset_Ico P hp).2).2.2,
    fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun q hq ↦ ?_⟩
  · have hp₁I := (edgeSetAB_subset_Ico P hp₁).2; have hp₂I := (edgeSetAB_subset_Ico P hp₂).2
    let n₁ := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) p₁
    let n₂ := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) p₂
    have hmem₁ : p₁ ∈ returnLevelSet e (edgeSetAB P) n₁ :=
      returnLevelSet_origamiEdgeEquiv_eq P.origami α (edgeSetAB_subset_Ico P) n₁ ▸
        mem_returnLevelSet_firstReturnTime hp₁ ⟨n₁, (hfwd p₁ hp₁I).1, (hfwd p₁ hp₁I).2.2⟩
    have hmem₂ : p₂ ∈ returnLevelSet e (edgeSetAB P) n₂ :=
      returnLevelSet_origamiEdgeEquiv_eq P.origami α (edgeSetAB_subset_Ico P) n₂ ▸
        mem_returnLevelSet_firstReturnTime hp₂ ⟨n₂, (hfwd p₂ hp₂I).1, (hfwd p₂ hp₂I).2.2⟩
    have heq_e : e^[n₁] p₁ = e^[n₂] p₂ := by
      rw [origamiEdgeEquiv_iterate_of_mem_Ico P.origami α hp₁I,
        origamiEdgeEquiv_iterate_of_mem_Ico P.origami α hp₂I]
      simpa only [inducedAB_def, n₁, n₂] using heq
    have hsym₁ : n₁ = firstReturnTime (⇑e.symm) (edgeSetAB P) (e^[n₁] p₁) :=
      (firstReturnTime_eq_of_mem_returnLevelSet
        ((returnLevelSet_symm_eq_image e (edgeSetAB P) n₁).symm ▸ ⟨p₁, hmem₁, rfl⟩)).symm
    have hsym₂ : n₂ = firstReturnTime (⇑e.symm) (edgeSetAB P) (e^[n₂] p₂) :=
      (firstReturnTime_eq_of_mem_returnLevelSet
        ((returnLevelSet_symm_eq_image e (edgeSetAB P) n₂).symm ▸ ⟨p₂, hmem₂, rfl⟩)).symm
    exact (e.injective.iterate n₂) ((hsym₁.trans (heq_e ▸ hsym₂.symm)) ▸ heq_e)
  · have hqI := (edgeSetAB_subset_Ico P hq).2; obtain ⟨m, hm1, _, hhit⟩ := hinv q hqI
    let k := firstReturnTime (⇑e.symm) (edgeSetAB P) q
    obtain ⟨p, hp_ret, hpq⟩ : q ∈ e^[k] '' returnLevelSet e (edgeSetAB P) k :=
      returnLevelSet_symm_eq_image e (edgeSetAB P) k ▸ mem_returnLevelSet_firstReturnTime hq
        ⟨m, hm1, (origamiEdgeEquiv_symm_iterate_of_mem_Ico P.origami α hqI m).symm ▸ hhit⟩
    rw [returnLevelSet_origamiEdgeEquiv_eq P.origami α (edgeSetAB_subset_Ico P)] at hp_ret
    have hpAB := returnLevelSet_subset k hp_ret
    refine ⟨p, hpAB, ?_⟩
    rw [inducedAB_def, firstReturnTime_eq_of_mem_returnLevelSet hp_ret,
      ← origamiEdgeEquiv_iterate_of_mem_Ico P.origami α (edgeSetAB_subset_Ico P hpAB).2 k, hpq]

lemma measurable_inducedAB {Sq : Type*} [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    [Countable Sq] (P : DissipativeSystem Sq) (α : ℝ) : Measurable (inducedAB P α) := by
  intro U hU
  rw [show (inducedAB P α) ⁻¹' U = ⋃ k : ℕ, firstReturnTime (origamiEdgeMap P.origami α)
      (edgeSetAB P) ⁻¹' {k} ∩ (origamiEdgeMap P.origami α)^[k] ⁻¹' U from by
    ext p; simp [inducedAB_def]]
  exact MeasurableSet.iUnion fun k ↦
    ((measurable_firstReturnTime (measurable_origamiEdgeMap P.origami α)
      (measurableSet_edgeSetAB P)) (measurableSet_singleton k)).inter
      (hU.preimage ((measurable_origamiEdgeMap P.origami α).iterate k))

/-- Measure preservation of `inducedAB P α` on `(Measure.count.prod volume).restrict (edgeSetAB P)`
(Kakutani's Lemma 5.1 specialized to `edgeSetAB P`). -/
theorem measurePreserving_inducedAB_restrict {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α) :
    MeasurePreserving (inducedAB P α)
      ((Measure.count.prod volume).restrict (edgeSetAB P))
      ((Measure.count.prod volume).restrict (edgeSetAB P)) := by
  have : Nonempty Sq := P.isConnected_origami.nonempty
  let μI : Measure (Sq × ℝ) := Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))
  have : IsFiniteMeasure μI := by dsimp only [μI]; infer_instance
  have hres_eq : (Measure.count.prod volume).restrict (edgeSetAB P) = μI.restrict (edgeSetAB P) :=
    Measure.ext fun E hEm ↦ by
      rw [Measure.restrict_apply hEm, Measure.restrict_apply hEm]
      exact count_prod_eq_restrict_Ico (hEm.inter (measurableSet_edgeSetAB P))
        (inter_subset_right.trans (edgeSetAB_subset_Ico P))
  rw [hres_eq]; let e := origamiEdgeEquiv P.origami α
  have hmp_sub := lem51_comap e (measurePreserving_origamiEdgeEquiv_count_prod P.origami hα)
    (measurableSet_edgeSetAB P)
  have hm_emb := MeasurableEmbedding.subtype_coe (measurableSet_edgeSetAB P)
  have hval_mp : MeasurePreserving (Subtype.val : edgeSetAB P → Sq × ℝ)
      (μI.comap Subtype.val) (μI.restrict (edgeSetAB P)) :=
    ⟨measurable_subtype_coe, Measure.ext fun E hEm ↦ by
      rw [Measure.map_apply measurable_subtype_coe hEm, hm_emb.comap_apply,
        Measure.restrict_apply hEm]; congr 1; ext; simp [and_comm]⟩
  have hfun : (inducedAB P α ∘ (Subtype.val : edgeSetAB P → Sq × ℝ)) =
      (Subtype.val ∘ inducedMapSubtype e (edgeSetAB P)) := by
    classical
    ext1 ⟨p, hpAB⟩; have hpI := (edgeSetAB_subset_Ico P hpAB).2
    change inducedAB P α p = (if h : ∃ n : ℕ, 1 ≤ n ∧ e^[n] p ∈ edgeSetAB P then
      (⟨e^[firstReturnTime (⇑e) (edgeSetAB P) p] p,
        (Nat.sInf_mem (show ({n | _}).Nonempty from h)).2⟩ : edgeSetAB P) else ⟨p, hpAB⟩).1
    split_ifs with hret
    · dsimp only; rw [inducedAB_def, firstReturnTime_origamiEdgeEquiv_eq P.origami α _ hpI,
        origamiEdgeEquiv_iterate_of_mem_Ico P.origami α hpI]
    · have hemp : { n : ℕ | 1 ≤ n ∧ (origamiEdgeMap P.origami α)^[n] p ∈ edgeSetAB P } = ∅ :=
        eq_empty_of_forall_notMem fun n ⟨hn1, hnp⟩ ↦
          hret ⟨n, hn1, by rwa [origamiEdgeEquiv_iterate_of_mem_Ico P.origami α hpI n]⟩
      rw [inducedAB_def, firstReturnTime_def, hemp, Nat.sInf_empty]; rfl
  refine ⟨measurable_inducedAB P α, ?_⟩
  rw [← hval_mp.map_eq, Measure.map_map (measurable_inducedAB P α) measurable_subtype_coe, hfun,
    ← Measure.map_map measurable_subtype_coe
      (measurable_inducedMapSubtype e.measurable (measurableSet_edgeSetAB P)),
    hmp_sub.map_eq, hval_mp.map_eq]

/-- Measure-preserving image identity for `inducedAB P α` on measurable subsets `E ⊆ edgeSetAB P`.
-/
theorem measure_image_inducedAB {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty)
    {E : Set (Sq × ℝ)} (hEm : MeasurableSet E) (hE : E ⊆ edgeSetAB P) :
    (Measure.count.prod volume) ((inducedAB P α) '' E) = (Measure.count.prod volume) E := by
  have hbij := bijOn_inducedAB P hα0 hα hne
  obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  let e := origamiEdgeEquiv P.origami α
  have him_m : MeasurableSet ((inducedAB P α) '' E) := by
    have heq : (inducedAB P α) '' E = ⋃ n : ℕ, (e.symm)^[n + 1] ⁻¹'
        (E ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n + 1)) := by
      ext q; simp only [mem_image, mem_iUnion, mem_preimage, mem_inter_iff]
      refine ⟨fun ⟨p, hpE, hpq⟩ ↦ ?_, fun ⟨k, hpE, hp_ret⟩ ↦ ?_⟩
      · have hpAB := hE hpE; have hpI := (edgeSetAB_subset_Ico P hpAB).2; have hret := hfwd p hpI
        have hm := mem_returnLevelSet_firstReturnTime hpAB ⟨_, hret.1, hret.2.2⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
          firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) p ≠ 0)
        rw [Nat.succ_eq_add_one] at hk
        have hq_eq : q = e^[k + 1] p := hpq.symm.trans <| by
          rw [inducedAB_def, hk, origamiEdgeEquiv_iterate_of_mem_Ico P.origami α hpI]
        exact ⟨k, by rw [hq_eq, equiv_symm_iterate_apply]; exact ⟨hpE, hk ▸ hm⟩⟩
      · refine ⟨(e.symm)^[k + 1] q, hpE, ?_⟩
        rw [inducedAB_def, firstReturnTime_eq_of_mem_returnLevelSet hp_ret,
          ← origamiEdgeEquiv_iterate_of_mem_Ico P.origami α (edgeSetAB_subset_Ico P (hE hpE)).2,
          equiv_iterate_symm_apply]
    rw [heq]; exact MeasurableSet.iUnion fun n ↦
      (hEm.inter (measurableSet_returnLevelSet (measurable_origamiEdgeMap P.origami α)
        (measurableSet_edgeSetAB P) (n + 1))).preimage (e.symm.measurable.iterate (n + 1))
  have h1 :=
    (measurePreserving_inducedAB_restrict P hα0.le).measure_preimage him_m.nullMeasurableSet
  have hpre : (inducedAB P α) ⁻¹' ((inducedAB P α) '' E) ∩ edgeSetAB P = E := by
    ext p; simp only [mem_inter_iff, mem_preimage, mem_image]
    exact ⟨fun ⟨⟨q, hqE, hqp⟩, hpAB⟩ ↦ hbij.injOn (hE hqE) hpAB hqp ▸ hqE,
      fun hpE ↦ ⟨⟨p, hpE, rfl⟩, hE hpE⟩⟩
  rw [Measure.restrict_apply ((measurable_inducedAB P α) him_m), hpre,
    Measure.restrict_apply him_m,
    inter_eq_left.mpr ((image_mono hE).trans hbij.mapsTo.image_subset)] at h1
  exact h1.symm

/-- First-return strip `\mathcal{F}(E)` swept from `E ∩ edgeSetAB P` along ordinary slope-`α`
geodesic flow up to its first return time to `edgeSetAB P`. -/
def firstReturnStrip {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (E : Set (Sq × ℝ)) : Set P.SystemDomain :=
  { p | ∃ q ∈ E ∩ edgeSetAB P, ∃ h : ℝ,
    0 ≤ h ∧ h < (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ) ∧
    p.1 = flowWithHoriz P.origami (fun c _ ↦ P.origami.σa c) α h (q.1, 0, q.2) }

lemma firstReturnStrip_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (E : Set (Sq × ℝ)) :
    firstReturnStrip P α E =
      { p | ∃ q ∈ E ∩ edgeSetAB P, ∃ h : ℝ,
        0 ≤ h ∧ h < (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ) ∧
        p.1 = flowWithHoriz P.origami (fun c _ ↦ P.origami.σa c) α h (q.1, 0, q.2) } := by rfl

@[simp]
lemma mem_firstReturnStrip_iff {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {E : Set (Sq × ℝ)} {p : P.SystemDomain} :
    p ∈ firstReturnStrip P α E ↔
      ∃ q ∈ E ∩ edgeSetAB P, ∃ h : ℝ,
        0 ≤ h ∧ h < (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ) ∧
        p.1 = flowWithHoriz P.origami (fun c _ ↦ P.origami.σa c) α h (q.1, 0, q.2) := by rfl

lemma flowWithHoriz_natCast_origami {Sq : Type*} (O : Dynamics.Origami Sq)
    {α : ℝ} (hα : 0 ≤ α) {c : Sq} {y : ℝ} (hy : y ∈ Ico 0 1) : ∀ k : ℕ,
    flowWithHoriz O (fun c _ ↦ O.σa c) α (k : ℝ) (c, 0, y) =
      (((origamiEdgeMap O α)^[k] (c, y)).1, 0, ((origamiEdgeMap O α)^[k] (c, y)).2)
  | 0 => by rw [Nat.cast_zero, flowWithHoriz_zero _ _ _ ⟨le_rfl, one_pos⟩ hy]; rfl
  | k + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← flowWithHoriz_add O _ hα (Nat.cast_nonneg k) zero_le_one
      ⟨le_rfl, one_pos⟩ hy, flowWithHoriz_natCast_origami O hα hy k, flowWithHoriz_def,
      ite_eq_right_iff.mpr (by norm_num)]
    simp [origamiEdgeMap_def, Function.iterate_succ_apply']

lemma origamiBackwardStep_eq_edgeInv {Sq : Type*} (O : Dynamics.Origami Sq) (α : ℝ)
    (c : Sq) (x y : ℝ) :
    origamiBackwardStep O α (c, x, y) = origamiEdgeInv ⟨1, O.σb⟩ (α * x) (c, y) := by
  rw [origamiBackwardStep_def, origamiEdgeInv_def]; rfl

/-- Straightened flow-coordinate chart mapping `p ∈ P.SystemDomain` to its backward vertical-edge
hit `(origamiBackwardStep P.origami α p.1, p.1.2.1)`. -/
noncomputable def flowCoord {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (p : P.SystemDomain) :
    (Sq × ℝ) × ℝ :=
  (origamiBackwardStep P.origami α p.1, p.1.2.1)

lemma flowCoord_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (p : P.SystemDomain) :
    flowCoord P α p = (origamiBackwardStep P.origami α p.1, p.1.2.1) := by rfl

/-- Inverse flow-coordinate map sending `((c, y), x)` back to the corresponding point in
`P.PhaseSpace` along slope `α`. -/
noncomputable def flowUnstraighten {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (q : (Sq × ℝ) × ℝ) : P.PhaseSpace :=
  ((P.origami.σb ^ ⌊q.1.2 + α * q.2⌋.toNat) q.1.1, q.2, Int.fract (q.1.2 + α * q.2))

lemma flowUnstraighten_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (q : (Sq × ℝ) × ℝ) :
    flowUnstraighten P α q =
      ((P.origami.σb ^ ⌊q.1.2 + α * q.2⌋.toNat) q.1.1, q.2, Int.fract (q.1.2 + α * q.2)) := by rfl

lemma measurable_flowUnstraighten {Sq : Type*} [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    [Countable Sq] (P : DissipativeSystem Sq) (α : ℝ) : Measurable (flowUnstraighten P α) := by
  have hz : Measurable fun q : (Sq × ℝ) × ℝ ↦ q.1.2 + α * q.2 :=
    (measurable_snd.comp measurable_fst).add (measurable_const.mul measurable_snd)
  have hfst : Measurable fun q : (Sq × ℝ) × ℝ ↦
      (P.origami.σb ^ ⌊q.1.2 + α * q.2⌋.toNat) q.1.1 := fun U hU ↦ by
    rw [show (fun q : (Sq × ℝ) × ℝ ↦
          (P.origami.σb ^ ⌊q.1.2 + α * q.2⌋.toNat) q.1.1) ⁻¹' U =
        ⋃ k : ℕ, (fun q : (Sq × ℝ) × ℝ ↦ ⌊q.1.2 + α * q.2⌋.toNat) ⁻¹' {k} ∩
          (fun q : (Sq × ℝ) × ℝ ↦ (P.origami.σb ^ k) q.1.1) ⁻¹' U from by
      ext q; simp [eq_comm]]
    exact MeasurableSet.iUnion fun k ↦
      (((measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp hz))
        (measurableSet_singleton k)).inter
        (((measurable_of_countable fun c : Sq ↦ (P.origami.σb ^ k) c).comp
          (measurable_fst.comp measurable_fst)) hU)
  rw [funext (flowUnstraighten_def P α)]
  exact hfst.prodMk (measurable_snd.prodMk (measurable_fract.comp hz))

lemma flowUnstraighten_eq_flowWithHoriz {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (edgeTarget : Sq → ℝ → Sq) {q : (Sq × ℝ) × ℝ} (hx : q.2 ∈ Ico 0 1) :
    flowUnstraighten P α q = flowWithHoriz P.origami edgeTarget α q.2 (q.1.1, 0, q.1.2) := by
  rw [flowWithHoriz_def P.origami, ite_eq_left_iff.mpr (fun hn ↦ (hn (by linarith [hx.2])).elim)]
  simp [flowUnstraighten]

lemma flowUnstraighten_flowCoord {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (p : P.SystemDomain) : flowUnstraighten P α (flowCoord P α p) = p.1 := by
  rcases p with ⟨⟨c, x, y⟩, hp⟩
  obtain ⟨_, _, hy0, hy1⟩ := DissipativeSystem.mem_systemDomain_iff.mp hp
  have hmap : origamiEdgeMap ⟨1, P.origami.σb⟩ (α * x) (origamiBackwardStep P.origami α (c, x, y)) =
      (c, y) := by
    rw [origamiBackwardStep_eq_edgeInv,
      origamiEdgeMap_origamiEdgeInv _ _ (p := (c, y)) ⟨hy0, hy1⟩]
  simp only [origamiEdgeMap_def, Equiv.Perm.one_apply] at hmap
  dsimp only [flowUnstraighten, flowCoord]
  exact Prod.ext (congrArg (Prod.fst : Sq × ℝ → _) hmap)
    (Prod.ext rfl (congrArg (Prod.snd : Sq × ℝ → _) hmap))

lemma measurable_flowCoord {Sq : Type*} [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    [Countable Sq] (P : DissipativeSystem Sq) (α : ℝ) : Measurable (flowCoord P α) :=
  ((measurable_origamiBackwardStep P.origami α).comp measurable_subtype_coe).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))

lemma measurePreserving_flowCoord {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α) :
    MeasurePreserving (flowCoord P α) P.phaseMeasure
      ((Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))).prod
        (volume.restrict (Ico (0 : ℝ) 1))) := by
  let _ : Fintype Sq := Fintype.ofFinite Sq
  have : Nonempty Sq := P.isConnected_origami.nonempty
  have hc0 : (Fintype.card Sq : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let μI := volume.restrict (Ico (0 : ℝ) 1)
  refine ⟨measurable_flowCoord P α, Measure.ext fun U hUm ↦ ?_⟩
  rw [Measure.map_apply (measurable_flowCoord P α) hUm, P.phaseMeasure_apply]
  let W : Set P.PhaseSpace := P.systemDomain ∩
    (fun p : P.PhaseSpace ↦ (origamiBackwardStep P.origami α p, p.2.1)) ⁻¹' U
  have hWm : MeasurableSet W :=
    (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico)).inter
      (hUm.preimage ((measurable_origamiBackwardStep P.origami α).prodMk
        (measurable_fst.comp measurable_snd)))
  rw [show Subtype.val '' (flowCoord P α ⁻¹' U) = W from by ext; simp [W, flowCoord, and_comm]]
  have hprod_eq : (Measure.count.prod volume) W =
      (Fintype.card Sq : ℝ≥0∞) * origamiFlowMeasure Sq W := by
    rw [origamiFlowMeasure_def, smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _), one_mul,
      Measure.prod_apply hWm, Measure.prod_apply hWm, lintegral_count, lintegral_count]
    refine tsum_congr fun c ↦ ?_
    have hsub_c : Prod.mk c ⁻¹' W ⊆ Ico 0 1 ×ˢ Ico 0 1 := fun _ hxy ↦ hxy.1.2
    rw [Measure.volume_eq_prod, Measure.prod_restrict,
      Measure.restrict_apply (measurable_prodMk_left hWm), inter_eq_left.mpr hsub_c]
  let φ : (Sq × ℝ) × ℝ ≃ᵐ P.PhaseSpace :=
    (MeasurableEquiv.prodAssoc : (Sq × ℝ) × ℝ ≃ᵐ Sq × ℝ × ℝ).trans
      ((MeasurableEquiv.refl Sq).prodCongr MeasurableEquiv.prodComm)
  have hswap : MeasurePreserving φ ((origamiEdgeMeasure Sq).prod μI) (origamiFlowMeasure Sq) :=
    ⟨φ.measurable, by
      rw [origamiEdgeMeasure_def, Measure.prod_smul_left]
      exact (((MeasurePreserving.id Measure.count).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc Measure.count μI μI)).smul_measure _ |>.map_eq⟩
  have hflow_W : origamiFlowMeasure Sq W = ((origamiEdgeMeasure Sq).prod μI) U := by
    conv_lhs =>
      rw [← hswap.measure_preimage hWm.nullMeasurableSet,
        ← Measure.prod_swap (μ := μI) (ν := origamiEdgeMeasure Sq),
        Measure.map_apply measurable_swap (φ.measurable hWm),
        Measure.prod_apply ((φ.measurable hWm).preimage measurable_swap)]
    conv_rhs =>
      rw [← Measure.prod_swap (μ := μI) (ν := origamiEdgeMeasure Sq),
        Measure.map_apply measurable_swap hUm,
        Measure.prod_apply (hUm.preimage measurable_swap)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    let S_x : Set (Sq × ℝ) := Prod.mk x ⁻¹' (Prod.swap ⁻¹' U)
    have hS_xm : MeasurableSet S_x := measurable_prodMk_left (hUm.preimage measurable_swap)
    let e_x := origamiEdgeEquiv ⟨1, P.origami.σb⟩ (α * x)
    rw [← ((measurePreserving_origamiEdgeEquiv (Sq := Sq)
      ⟨1, P.origami.σb⟩ (mul_nonneg hα hx.1)).symm e_x).measure_preimage hS_xm.nullMeasurableSet]
    have heq_Ico : Prod.mk x ⁻¹' (Prod.swap ⁻¹' (φ ⁻¹' W)) =
        (univ ×ˢ Ico 0 1) ∩ (⇑e_x.symm) ⁻¹' S_x := by
      ext ⟨c, y⟩
      simp only [mem_preimage, Prod.swap_prod_mk, mem_inter_iff, mem_prod, mem_univ, true_and]
      change (c, x, y) ∈ W ↔ y ∈ Ico 0 1 ∧ (c, y) ∈ (⇑e_x.symm) ⁻¹' S_x
      simp only [W, mem_inter_iff, DissipativeSystem.mem_systemDomain_iff, hx.1, hx.2, true_and,
        mem_preimage, origamiBackwardStep_eq_edgeInv, S_x, Prod.swap_prod_mk]
      exact ⟨fun ⟨hy, hinv⟩ ↦ ⟨hy,
          by rwa [origamiEdgeEquiv_symm_apply_of_mem (p := (c, y)) _ _ hy]⟩,
        fun ⟨hy, hinv⟩ ↦ ⟨hy,
          by rwa [← origamiEdgeEquiv_symm_apply_of_mem (p := (c, y)) _ _ hy]⟩⟩
    rw [heq_Ico]
    have hdiff : origamiEdgeMeasure Sq
        (symmDiff ((univ ×ˢ Ico 0 1) ∩ (⇑e_x.symm) ⁻¹' S_x) ((⇑e_x.symm) ⁻¹' S_x)) = 0 := by
      refine measure_mono_null ?_ (origamiEdgeMeasure_supp_compl (Sq := Sq))
      intro p hp hpI; rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [h2 h1.2, h2 ⟨hpI, h1⟩]
    exact measure_congr (measure_symmDiff_eq_zero_iff.mp hdiff)
  rw [hprod_eq, hflow_W, origamiEdgeMeasure_def, Measure.prod_smul_left, smul_apply, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _), one_mul]

lemma phaseMeasure_backwardStep_preimage {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α)
    {S : Set (Sq × ℝ)} (hSm : MeasurableSet S) (hS : S ⊆ univ ×ˢ Ico 0 1) :
    P.phaseMeasure { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S } =
      (Measure.count.prod volume) S := by
  have hpre : { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S } =
      flowCoord P α ⁻¹' (S ×ˢ univ) := by ext p; simp [flowCoord]
  rw [hpre, (measurePreserving_flowCoord P hα).measure_preimage
    (hSm.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod,
    Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one,
    ← count_prod_eq_restrict_Ico hSm hS]

lemma mem_firstReturnStrip_iff_backward {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    (hα : 0 ≤ α) {E : Set (Sq × ℝ)} {p : P.SystemDomain} :
    p ∈ firstReturnStrip P α E ↔
      ∃ q ∈ E ∩ edgeSetAB P,
        ∃ k < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q,
          origamiBackwardStep P.origami α p.1 = (origamiEdgeMap P.origami α)^[k] q := by
  rcases p with ⟨⟨c_p, x_p, y_p⟩, hp_dom⟩
  obtain ⟨hx0, hx1, hy0, hy1⟩ := DissipativeSystem.mem_systemDomain_iff.mp hp_dom
  rw [mem_firstReturnStrip_iff]; constructor
  · rintro ⟨q, hq, h, hh0, hlt, heq⟩
    have hqI := (edgeSetAB_subset_Ico P hq.2).2
    let k := ⌊h⌋.toNat; let x := Int.fract h
    have hx : x ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hh_eq : h = (k : ℝ) + x := by
      dsimp only [k, x]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hh0), Int.fract]; ring
    have hk_lt : k < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q := by
      exact_mod_cast (by linarith [hx.1] : (k : ℝ) ≤ h).trans_lt hlt
    rw [hh_eq, ← flowWithHoriz_add P.origami _ hα (Nat.cast_nonneg k) hx.1 ⟨le_rfl, one_pos⟩ hqI,
      flowWithHoriz_natCast_origami P.origami hα hqI k, flowWithHoriz_def,
      ite_eq_left_iff.mpr (fun hn ↦ (hn (by linarith [hx.2])).elim)] at heq
    set r := (origamiEdgeMap P.origami α)^[k] q
    have hrI : r.2 ∈ Ico 0 1 := by
      dsimp only [r]; cases k with
      | zero => exact hqI
      | succ m => rw [Function.iterate_succ_apply']; exact origamiEdgeMap_snd_mem_Ico _ _ _
    dsimp only at heq
    have hx_eq : x_p = x := by simpa using congrArg (fun z : P.PhaseSpace ↦ z.2.1) heq
    have hstep : (c_p, y_p) = origamiEdgeMap ⟨1, P.origami.σb⟩ (α * x) r := by
      simp only [origamiEdgeMap_def, Equiv.Perm.one_apply]
      exact Prod.ext (congrArg (Prod.fst : P.PhaseSpace → _) heq)
        (congrArg (fun z : P.PhaseSpace ↦ z.2.2) heq)
    exact ⟨q, hq, k, hk_lt, by rw [origamiBackwardStep_eq_edgeInv, hx_eq, hstep,
      origamiEdgeInv_origamiEdgeMap ⟨1, P.origami.σb⟩ (α * x) hrI]⟩
  · rintro ⟨q, hq, k, hk_lt, hback⟩
    have hqI := (edgeSetAB_subset_Ico P hq.2).2; set r := (origamiEdgeMap P.origami α)^[k] q
    refine ⟨q, hq, (k : ℝ) + x_p, add_nonneg (Nat.cast_nonneg k) hx0, ?_, ?_⟩
    · have hk1 : (k : ℝ) + 1 ≤ (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ) :=
        by exact_mod_cast Nat.succ_le_of_lt hk_lt
      linarith
    · rw [← flowWithHoriz_add P.origami _ hα (Nat.cast_nonneg k) hx0 ⟨le_rfl, one_pos⟩ hqI,
        flowWithHoriz_natCast_origami P.origami hα hqI k,
        ← flowUnstraighten_eq_flowWithHoriz P α _ (q := (r, x_p)) ⟨hx0, hx1⟩, ← hback]
      exact (flowUnstraighten_flowCoord P α ⟨(c_p, x_p, y_p), hp_dom⟩).symm

lemma firstReturnStrip_union {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (E₁ E₂ : Set (Sq × ℝ)) :
    firstReturnStrip P α (E₁ ∪ E₂) = firstReturnStrip P α E₁ ∪ firstReturnStrip P α E₂ := by
  ext p; simp only [mem_firstReturnStrip_iff, union_inter_distrib_right, mem_union]
  exact ⟨by rintro ⟨q, hq | hq, hh⟩; exacts [Or.inl ⟨q, hq, hh⟩, Or.inr ⟨q, hq, hh⟩],
    by rintro (⟨q, hq, hh⟩ | ⟨q, hq, hh⟩); exacts [⟨q, Or.inl hq, hh⟩, ⟨q, Or.inr hq, hh⟩]⟩

lemma firstReturnStrip_iUnion {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) {ι : Type*}
    (E : ι → Set (Sq × ℝ)) :
    firstReturnStrip P α (⋃ i, E i) = ⋃ i, firstReturnStrip P α (E i) := by
  ext p; simp only [mem_firstReturnStrip_iff, iUnion_inter, mem_iUnion]
  exact ⟨fun ⟨q, ⟨i, hqi⟩, hh⟩ ↦ ⟨i, q, hqi, hh⟩, fun ⟨i, q, hqi, hh⟩ ↦ ⟨q, ⟨i, hqi⟩, hh⟩⟩

lemma disjoint_firstReturnStrip {Sq : Type*} (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α)
    {E₁ E₂ : Set (Sq × ℝ)} (hdisj : Disjoint E₁ E₂) :
    Disjoint (firstReturnStrip P α E₁) (firstReturnStrip P α E₂) := by
  let T := origamiEdgeMap P.origami α
  have hmemI : ∀ (k : ℕ) {q : Sq × ℝ}, q.2 ∈ Ico 0 1 → (T^[k] q).2 ∈ Ico 0 1 := by
    intro k; cases k with
    | zero => exact fun h ↦ h
    | succ m => intro q _; rw [Function.iterate_succ_apply']; exact origamiEdgeMap_snd_mem_Ico _ _ _
  have hinj : ∀ (k : ℕ) {a b : Sq × ℝ}, a.2 ∈ Ico 0 1 → b.2 ∈ Ico 0 1 → T^[k] a = T^[k] b →
      a = b := by
    intro k; induction k with
    | zero => exact fun _ _ h ↦ h
    | succ k ih =>
      intro a b ha hb h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have h' := congrArg (origamiEdgeInv P.origami α) h
      rw [origamiEdgeInv_origamiEdgeMap _ _ (hmemI k ha),
        origamiEdgeInv_origamiEdgeMap _ _ (hmemI k hb)] at h'
      exact ih ha hb h'
  have hcontra : ∀ {q₁ q₂ : Sq × ℝ} {k₁ k₂ : ℕ}, q₁ ∈ edgeSetAB P → q₂ ∈ edgeSetAB P →
      k₁ < k₂ → k₂ < firstReturnTime T (edgeSetAB P) q₂ → T^[k₁] q₁ = T^[k₂] q₂ → False := by
    intro q₁ q₂ k₁ k₂ hq₁AB hq₂AB hlt hk₂ heq
    have hstep : T^[k₂ - k₁] q₂ = q₁ := by
      refine hinj k₁ (hmemI (k₂ - k₁) (edgeSetAB_subset_Ico P hq₂AB).2)
        (edgeSetAB_subset_Ico P hq₁AB).2 ?_
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, heq]
    have hle : firstReturnTime T (edgeSetAB P) q₂ ≤ k₂ - k₁ :=
      Nat.sInf_le ⟨by omega, hstep.symm ▸ hq₁AB⟩
    omega
  rw [disjoint_left]; intro p hp₁ hp₂
  rw [mem_firstReturnStrip_iff_backward hα] at hp₁ hp₂
  obtain ⟨q₁, ⟨hq₁E, hq₁AB⟩, k₁, hk₁, hb₁⟩ := hp₁
  obtain ⟨q₂, ⟨hq₂E, hq₂AB⟩, k₂, hk₂, hb₂⟩ := hp₂
  have heq : T^[k₁] q₁ = T^[k₂] q₂ := hb₁.symm.trans hb₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hcontra hq₁AB hq₂AB hlt hk₂ heq
  · exact disjoint_left.mp hdisj hq₁E
      (hinj k₁ (edgeSetAB_subset_Ico P hq₁AB).2 (edgeSetAB_subset_Ico P hq₂AB).2 heq ▸ hq₂E)
  · exact hcontra hq₂AB hq₁AB hgt hk₁ heq.symm

private lemma firstReturnStrip_eq_backward_iUnion {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (E : Set (Sq × ℝ)) :
    firstReturnStrip P α E =
      { r : P.SystemDomain | origamiBackwardStep P.origami α r.1 ∈
        ⋃ p : Σ n : ℕ, Fin (n + 1),
          ((origamiEdgeEquiv P.origami α).symm)^[p.2.1] ⁻¹'
            ((E ∩ edgeSetAB P) ∩
              returnLevelSet (origamiEdgeEquiv P.origami α) (edgeSetAB P) (p.1 + 1)) } := by
  obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  let e := origamiEdgeEquiv P.origami α
  ext r; rw [mem_firstReturnStrip_iff_backward hα0.le]
  simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_inter_iff]; constructor
  · rintro ⟨q, ⟨hqE, hqAB⟩, k, hk_lt, hback⟩
    have hqI := (edgeSetAB_subset_Ico P hqAB).2; have hret := hfwd q hqI
    have hm := mem_returnLevelSet_firstReturnTime hqAB ⟨_, hret.1, hret.2.2⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
      firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q ≠ 0)
    rw [Nat.succ_eq_add_one] at hn; refine ⟨⟨n, ⟨k, hn ▸ hk_lt⟩⟩, ?_⟩
    rw [hback, ← origamiEdgeEquiv_iterate_of_mem_Ico P.origami α hqI k, equiv_symm_iterate_apply,
      returnLevelSet_origamiEdgeEquiv_eq P.origami α (edgeSetAB_subset_Ico P)]
    exact ⟨⟨hqE, hqAB⟩, hn ▸ hm⟩
  · rintro ⟨⟨n, ⟨k, hk_lt⟩⟩, ⟨hqE, hqAB⟩, hq_ret⟩
    set q := (e.symm)^[k] (origamiBackwardStep P.origami α r.1)
    rw [returnLevelSet_origamiEdgeEquiv_eq P.origami α (edgeSetAB_subset_Ico P)] at hq_ret
    refine ⟨q, ⟨hqE, hqAB⟩, k, (firstReturnTime_eq_of_mem_returnLevelSet hq_ret).symm ▸ hk_lt, ?_⟩
    rw [← origamiEdgeEquiv_iterate_of_mem_Ico P.origami α (edgeSetAB_subset_Ico P hqAB).2 k,
      equiv_iterate_symm_apply]

lemma measurableSet_firstReturnStrip {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty)
    {E : Set (Sq × ℝ)} (hEm : MeasurableSet E) :
    MeasurableSet (firstReturnStrip P α E) := by
  let e := origamiEdgeEquiv P.origami α
  let S : Set (Sq × ℝ) := ⋃ p : Σ n : ℕ, Fin (n + 1),
    (e.symm)^[p.2.1] ⁻¹' ((E ∩ edgeSetAB P) ∩ returnLevelSet e (edgeSetAB P) (p.1 + 1))
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun p ↦
    ((hEm.inter (measurableSet_edgeSetAB P)).inter
      (measurableSet_returnLevelSet e.measurable (measurableSet_edgeSetAB P) (p.1 + 1))).preimage
        (e.symm.measurable.iterate p.2.1)
  have heq : firstReturnStrip P α E = (origamiBackwardStep P.origami α ∘ Subtype.val) ⁻¹' S :=
    firstReturnStrip_eq_backward_iUnion P hα0 hα hne E
  rw [heq]; exact hSm.preimage ((measurable_origamiBackwardStep P.origami α).comp
    measurable_subtype_coe)

/-- Exact skyscraper integral formula for `phaseMeasure (firstReturnStrip P α E)` on measurable
`E ⊆ edgeSetAB P`. -/
theorem phaseMeasure_firstReturnStrip_eq_lintegral {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty)
    {E : Set (Sq × ℝ)} (hEm : MeasurableSet E) (hE : E ⊆ edgeSetAB P) :
    P.phaseMeasure (firstReturnStrip P α E) =
      ∫⁻ q in E, (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞)
        ∂(Measure.count.prod volume) := by
  have : Nonempty Sq := P.isConnected_origami.nonempty
  obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  let e := origamiEdgeEquiv P.origami α
  let piece (p : Σ n : ℕ, Fin (n + 1)) : Set (Sq × ℝ) :=
    (e.symm)^[p.2.1] ⁻¹' ((E ∩ edgeSetAB P) ∩ returnLevelSet e (edgeSetAB P) (p.1 + 1))
  have hpiece_eq_im (p : Σ n : ℕ, Fin (n + 1)) :
      piece p = e^[p.2.1] '' (E ∩ returnLevelSet e (edgeSetAB P) (p.1 + 1)) := by
    ext r; simp only [piece, inter_eq_left.mpr hE, mem_preimage, mem_image]
    exact ⟨fun hr ↦ ⟨_, hr, equiv_iterate_symm_apply e p.2.1 r⟩,
      fun ⟨q, hq, hqr⟩ ↦ hqr ▸ (equiv_symm_iterate_apply e p.2.1 q).symm ▸ hq⟩
  have hpiece_sub (p : Σ n : ℕ, Fin (n + 1)) :
      piece p ⊆ skyscraperPiece e (edgeSetAB P) (p.1 + 1) p.2 :=
    hpiece_eq_im p ▸ image_mono inter_subset_right
  have hpiece_Ico (p : Σ n : ℕ, Fin (n + 1)) : piece p ⊆ univ ×ˢ Ico 0 1 := by
    rw [hpiece_eq_im]; rintro _ ⟨q, ⟨hqE, _⟩, rfl⟩
    rw [origamiEdgeEquiv_iterate_of_mem_Ico P.origami α (edgeSetAB_subset_Ico P (hE hqE)).2 p.2.1]
    exact ⟨trivial, Nat.casesOn p.2.1 (edgeSetAB_subset_Ico P (hE hqE)).2 fun m ↦ by
      rw [Function.iterate_succ_apply']; exact origamiEdgeMap_snd_mem_Ico _ _ _⟩
  have hpiece_m (p : Σ n : ℕ, Fin (n + 1)) : MeasurableSet (piece p) :=
    ((hEm.inter (measurableSet_edgeSetAB P)).inter
      (measurableSet_returnLevelSet e.measurable (measurableSet_edgeSetAB P) (p.1 + 1))).preimage
        (e.symm.measurable.iterate p.2.1)
  rw [firstReturnStrip_eq_backward_iUnion P hα0 hα hne E,
    phaseMeasure_backwardStep_preimage P hα0.le (MeasurableSet.iUnion hpiece_m)
      (iUnion_subset hpiece_Ico),
    measure_iUnion (fun i j hij ↦ Disjoint.mono (hpiece_sub i) (hpiece_sub j)
      (pairwise_disjoint_skyscraperPiece e (edgeSetAB P) hij)) hpiece_m, tsum_sigma']
  have hmp_cnt := measurePreserving_origamiEdgeEquiv_count_prod P.origami hα0.le
  have hpiece_meas (n : ℕ) (k : Fin (n + 1)) :
      (Measure.count.prod volume) (piece ⟨n, k⟩) = (Measure.count.prod volume)
        (E ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n + 1)) := by
    have hbase_m : MeasurableSet (E ∩ returnLevelSet e (edgeSetAB P) (n + 1)) :=
      hEm.inter (measurableSet_returnLevelSet e.measurable (measurableSet_edgeSetAB P) (n + 1))
    rw [count_prod_eq_restrict_Ico (hpiece_m ⟨n, k⟩) (hpiece_Ico ⟨n, k⟩)]
    dsimp only [piece]; rw [inter_eq_left.mpr hE,
      ((hmp_cnt.symm e).iterate k.1).measure_preimage hbase_m.nullMeasurableSet,
      ← count_prod_eq_restrict_Ico hbase_m
        (inter_subset_left.trans (hE.trans (edgeSetAB_subset_Ico P))),
      returnLevelSet_origamiEdgeEquiv_eq P.origami α (edgeSetAB_subset_Ico P)]
  have hE_union : E = ⋃ n : ℕ,
      (E ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n + 1)) := by
    ext q; simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun hqE ↦ ?_, fun ⟨_, hqE, _⟩ ↦ hqE⟩
    have hqAB := hE hqE; have hret := hfwd q (edgeSetAB_subset_Ico P hqAB).2
    have hm := mem_returnLevelSet_firstReturnTime hqAB ⟨_, hret.1, hret.2.2⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
      firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q ≠ 0)
    exact ⟨n, hqE, (Nat.succ_eq_add_one n ▸ hn) ▸ hm⟩
  have hrhs : ∫⁻ q in E,
        (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞)
          ∂(Measure.count.prod volume) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * (Measure.count.prod volume)
        (E ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n + 1)) := by
    conv_lhs => rw [hE_union]
    rw [lintegral_iUnion
      (fun n ↦ hEm.inter (measurableSet_returnLevelSet (measurable_origamiEdgeMap P.origami α)
        (measurableSet_edgeSetAB P) (n + 1)))
      (fun i j hij ↦ Disjoint.mono inter_subset_right inter_subset_right
        (pairwise_disjoint_returnLevelSet _ _ (by omega)))]
    refine tsum_congr fun n ↦ ?_
    rw [setLIntegral_congr_fun
      (hEm.inter (measurableSet_returnLevelSet (measurable_origamiEdgeMap P.origami α)
        (measurableSet_edgeSetAB P) (n + 1)))
      (fun q hq ↦ congrArg Nat.cast (firstReturnTime_eq_of_mem_returnLevelSet hq.2)),
      setLIntegral_const]
  rw [hrhs]; refine tsum_congr fun n ↦ ?_
  simp_rw [hpiece_meas n, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Kac's formula on `edgeSetAB P`: `P.phaseMeasure (firstReturnStrip P α (edgeSetAB P)) = |Sq|`. -/
theorem phaseMeasure_firstReturnStrip_edgeSetAB {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    P.phaseMeasure (firstReturnStrip P α (edgeSetAB P)) = Fintype.card Sq := by
  have : Nonempty Sq := P.isConnected_origami.nonempty
  have hc0 : (Fintype.card Sq : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [phaseMeasure_firstReturnStrip_eq_lintegral P hα0 hα hne (measurableSet_edgeSetAB P)
    Subset.rfl]
  have hres_eq : (Measure.count.prod volume).restrict (edgeSetAB P) =
      (Fintype.card Sq : ℝ≥0∞) • (origamiEdgeMeasure Sq).restrict (edgeSetAB P) := by
    rw [origamiEdgeMeasure_def, Measure.restrict_smul, smul_smul,
      ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _), one_smul]
    exact Measure.ext fun E hEm ↦ by
      rw [Measure.restrict_apply hEm, Measure.restrict_apply hEm]
      exact count_prod_eq_restrict_Ico (hEm.inter (measurableSet_edgeSetAB P))
        (inter_subset_right.trans (edgeSetAB_subset_Ico P))
  have hpos : 0 < origamiEdgeMeasure Sq (edgeSetAB P) :=
    lt_of_lt_of_le (by
      rw [origamiEdgeMeasure_def, smul_apply, smul_eq_mul, edgeSetA_def, Measure.prod_prod,
        Measure.count_singleton, one_mul, Measure.restrict_apply P.barrierFiniteUnion.measurableSet,
        inter_eq_left.mpr P.barrierFiniteUnion.subset_Ico]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
        ((openBarrierSet_nonempty_iff_volume_pos P).mp hne).ne')
      (measure_mono (edgeSetA_subset_edgeSetAB P))
  rw [hres_eq, lintegral_smul_measure, smul_eq_mul,
    lem52 (measurePreserving_origamiEdgeMap P.origami hα0.le)
      (ergodic_origamiEdgeMap P.origami P.isConnected_origami hα0 hα)
      (measurableSet_edgeSetAB P) hpos, mul_one]

/-- Almost-everywhere partition `F(A) ∪ F(B) =ᵐ univ` of `P.SystemDomain`. -/
theorem firstReturnStrip_edgeSetA_union_edgeSetB_ae_eq_univ {Sq : Type*} [Finite Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    firstReturnStrip P α (edgeSetA P) ∪ firstReturnStrip P α (edgeSetB P) =ᵐ[P.phaseMeasure]
      univ := by
  let _ : Fintype Sq := Fintype.ofFinite Sq
  rw [← firstReturnStrip_union, ← edgeSetAB_def, ae_eq_univ]
  have hm := measurableSet_firstReturnStrip P hα0 hα hne (measurableSet_edgeSetAB P)
  have htot : P.phaseMeasure univ = Fintype.card Sq := by
    rw [P.phaseMeasure_apply, Subtype.coe_image_univ, P.systemDomain_def, Measure.prod_prod,
      Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      mul_one, mul_one]
  have hfin : P.phaseMeasure (firstReturnStrip P α (edgeSetAB P)) ≠ ⊤ := by
    rw [phaseMeasure_firstReturnStrip_edgeSetAB P hα0 hα hne]; exact ENNReal.natCast_ne_top _
  rw [show (firstReturnStrip P α (edgeSetAB P))ᶜ = univ \ firstReturnStrip P α (edgeSetAB P)
      from by ext; simp,
    measure_sdiff (subset_univ _) hm.nullMeasurableSet hfin,
    htot, phaseMeasure_firstReturnStrip_edgeSetAB P hα0 hα hne, tsub_self]

private lemma origamiEdgeMap_snd_eq_trivial {Sq : Type*} (O : Dynamics.Origami Sq) (α : ℝ)
    (c : Sq) (y : ℝ) : ∀ m : ℕ,
    ((origamiEdgeMap O α)^[m] (c, y)).2 =
      ((origamiEdgeMap Dynamics.Origami.trivial α)^[m] ((), y)).2
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', origamiEdgeMap_def,
      origamiEdgeMap_def, origamiEdgeMap_snd_eq_trivial O α c y m]

private lemma setLIntegral_singleton_prod {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (c₀ : Sq) {B : Set ℝ} (hBm : MeasurableSet B)
    {f : Sq × ℝ → ℝ≥0∞} (hfm : Measurable f) :
    ∫⁻ q in ({c₀} ×ˢ B), f q ∂(Measure.count.prod volume) = ∫⁻ y in B, f (c₀, y) ∂volume := by
  have hm_mk : Measurable fun y : ℝ ↦ (c₀, y) := measurable_const.prodMk measurable_id
  have hmp : MeasurePreserving (fun y : ℝ ↦ (c₀, y)) (volume.restrict B)
      ((Measure.count.prod volume).restrict ({c₀} ×ˢ B)) :=
    ⟨hm_mk, Measure.ext fun E hEm ↦ by
      rw [Measure.map_apply hm_mk hEm, Measure.restrict_apply (hm_mk hEm),
        Measure.restrict_apply hEm,
        Measure.prod_apply (hEm.inter ((measurableSet_singleton c₀).prod hBm)),
        lintegral_count, tsum_eq_single c₀ (fun c' hc' ↦ by
          have hemp : Prod.mk c' ⁻¹' (E ∩ ({c₀} ×ˢ B)) = ∅ :=
            eq_empty_of_forall_notMem fun _ h ↦ hc' h.2.1
          simp [hemp])]
      congr 1; ext y; simp⟩
  exact (hmp.lintegral_comp hfm).symm

/-- Lower area bound `1 ≤ phaseMeasure (firstReturnStrip P α (edgeSetB P))` via Kac's formula on the
unit torus projection (`Dynamics.Origami.trivial`). -/
theorem one_le_phaseMeasure_firstReturnStrip_edgeSetB {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    1 ≤ P.phaseMeasure (firstReturnStrip P α (edgeSetB P)) := by
  obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  rw [phaseMeasure_firstReturnStrip_eq_lintegral P hα0 hα hne (measurableSet_edgeSetB P)
    (edgeSetB_subset_edgeSetAB P)]
  let S₁ : Set (Unit × ℝ) := univ ×ˢ P.barrierSet
  have hS₁m : MeasurableSet S₁ := MeasurableSet.univ.prod P.barrierFiniteUnion.measurableSet
  have hS₁_pos : 0 < origamiEdgeMeasure Unit S₁ := by
    rw [origamiEdgeMeasure_def, Fintype.card_unit, Nat.cast_one, inv_one, one_smul,
      Measure.prod_prod, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_unit,
      Measure.restrict_apply P.barrierFiniteUnion.measurableSet,
      inter_eq_left.mpr P.barrierFiniteUnion.subset_Ico]
    simpa using (openBarrierSet_nonempty_iff_volume_pos P).mp hne
  have hkac := lem52 (measurePreserving_origamiEdgeMap Dynamics.Origami.trivial hα0.le)
    (ergodic_origamiEdgeMap Dynamics.Origami.trivial Dynamics.Origami.isConnected_trivial hα0 hα)
    hS₁m hS₁_pos
  have hres_unit : (origamiEdgeMeasure Unit).restrict S₁ =
      (Measure.count.prod volume).restrict ({()} ×ˢ P.barrierSet) := by
    rw [origamiEdgeMeasure_def, Fintype.card_unit, Nat.cast_one, inv_one, one_smul]
    refine Measure.ext fun E hEm ↦ ?_
    rw [Measure.restrict_apply hEm, Measure.restrict_apply hEm,
      show ({()} : Set Unit) = univ from by ext ⟨⟩; simp]
    exact (count_prod_eq_restrict_Ico (hEm.inter hS₁m)
      (inter_subset_right.trans (prod_mono Subset.rfl P.barrierFiniteUnion.subset_Ico))).symm
  have hm₁ : Measurable fun x : Unit × ℝ ↦
      (firstReturnTime (origamiEdgeMap Dynamics.Origami.trivial α) S₁ x : ℝ≥0∞) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      (measurable_firstReturnTime (measurable_origamiEdgeMap _ α) hS₁m)
  have hm₂ : Measurable fun q : Sq × ℝ ↦
      (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      (measurable_firstReturnTime (measurable_origamiEdgeMap _ α) (measurableSet_edgeSetAB P))
  have h1 : (1 : ℝ≥0∞) = ∫⁻ y in P.barrierSet,
      (firstReturnTime (origamiEdgeMap Dynamics.Origami.trivial α) S₁ ((), y) : ℝ≥0∞) ∂volume := by
    rw [← hkac, hres_unit, setLIntegral_singleton_prod () P.barrierFiniteUnion.measurableSet hm₁]
  rw [h1, edgeSetB_def,
    setLIntegral_singleton_prod (P.origami.σa P.barrierSquare) P.barrierFiniteUnion.measurableSet
      hm₂]
  refine setLIntegral_mono (hm₂.comp (measurable_const.prodMk measurable_id)) fun y hy ↦ ?_
  have hret := hfwd (P.origami.σa P.barrierSquare, y) (P.barrierFiniteUnion.subset_Ico hy)
  let T_set := { n : ℕ | 1 ≤ n ∧ (origamiEdgeMap Dynamics.Origami.trivial α)^[n] ((), y) ∈ S₁ }
  have hmem : firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P)
      (P.origami.σa P.barrierSquare, y) ∈ T_set := by
    refine ⟨hret.1, trivial, ?_⟩
    rw [← origamiEdgeMap_snd_eq_trivial P.origami α (P.origami.σa P.barrierSquare) y _]
    exact (mem_edgeSetAB_iff.mp hret.2.2).2
  exact Nat.cast_le.mpr (Nat.sInf_le hmem)

end BarrierReturnSetup

section ExtensionProcessDef

/-- Iterative extension sequence `A_0 ⊇ A_1 ⊇ A_2 ⊇ ⋯` (`extStepSet P α i ⊆ P.barrierSet`) of
surviving `y`-coordinates on `A`: `y ∈ A_{i+1}` iff `y ∈ A_i` and `(jumpTargetSquare, y)` or
`(σa barrierSquare, y)` lies in `inducedAB P α '' ({jumpTargetSquare} × A_i)`. -/
def extStepSet {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) : ℕ → Set ℝ
  | 0 => P.barrierSet
  | i + 1 => { y ∈ extStepSet P α i |
      (P.jumpTargetSquare, y) ∈ (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i) ∨
      (P.origami.σa P.barrierSquare, y) ∈
        (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i) }

lemma extStepSet_zero {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    extStepSet P α 0 = P.barrierSet := by rfl

lemma extStepSet_succ {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (i : ℕ) :
    extStepSet P α (i + 1) = { y ∈ extStepSet P α i |
      (P.jumpTargetSquare, y) ∈ (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i) ∨
      (P.origami.σa P.barrierSquare, y) ∈
        (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i) } := by rfl

@[simp]
lemma mem_extStepSet_succ_iff {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {i : ℕ} {y : ℝ} :
    y ∈ extStepSet P α (i + 1) ↔
      y ∈ extStepSet P α i ∧
      ((P.jumpTargetSquare, y) ∈ (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i) ∨
       (P.origami.σa P.barrierSquare, y) ∈
         (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i)) := by
  rw [extStepSet_succ]; rfl

/-- Limit surviving set `A_∞ = ⋂ i, A_i` of the iterative extension process. -/
def extInfSet {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) : Set ℝ := ⋂ i : ℕ, extStepSet P α i

lemma extInfSet_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    extInfSet P α = ⋂ i : ℕ, extStepSet P α i := by rfl

@[simp]
lemma mem_extInfSet_iff {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {y : ℝ} :
    y ∈ extInfSet P α ↔ ∀ i : ℕ, y ∈ extStepSet P α i := by
  rw [extInfSet_def, mem_iInter]

lemma extStepSet_succ_subset {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (i : ℕ) :
    extStepSet P α (i + 1) ⊆ extStepSet P α i :=
  fun _ h ↦ (mem_extStepSet_succ_iff (P := P).mp h).1

lemma extStepSet_antitone {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    Antitone (extStepSet P α) :=
  antitone_nat_of_succ_le (extStepSet_succ_subset P α)

lemma extStepSet_subset_barrierSet {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (i : ℕ) :
    extStepSet P α i ⊆ P.barrierSet :=
  (extStepSet_antitone P α (Nat.zero_le i)).trans_eq (extStepSet_zero P α)

lemma extInfSet_subset_extStepSet {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (i : ℕ) :
    extInfSet P α ⊆ extStepSet P α i :=
  extInfSet_def P α ▸ iInter_subset (extStepSet P α) i

lemma extInfSet_subset_barrierSet {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    extInfSet P α ⊆ P.barrierSet :=
  (extInfSet_subset_extStepSet P α 0).trans_eq (extStepSet_zero P α)

lemma ordConnected_preimage_add_const {S : Set ℝ} (hS : S.OrdConnected) (c : ℝ) :
    ((· + c) ⁻¹' S).OrdConnected :=
  ⟨fun _ hx _ hy _ hz ↦ hS.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩

lemma ordConnected_preimage_sub_const {S : Set ℝ} (hS : S.OrdConnected) (c : ℝ) :
    ((· - c) ⁻¹' S).OrdConnected :=
  ⟨fun _ hx _ hy _ hz ↦ hS.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩

lemma preimage_fract_add_ordConnected {t : ℝ} {J : Set ℝ} (hJ : J.OrdConnected) :
    IsFiniteIntervalUnion ((fun y : ℝ ↦ Int.fract (y + t)) ⁻¹' J ∩ Ico 0 1) := by
  classical
  have hsub : ((fun y : ℝ ↦ Int.fract (y + t)) ⁻¹' J) ∩ Ico 0 1 =
      ⋃ k ∈ Finset.Icc ⌊t⌋ ⌈t + 1⌉,
        ((fun y : ℝ ↦ y + (t - (k : ℝ))) ⁻¹' J) ∩
          (Ico ((k : ℝ) - t) ((k : ℝ) + 1 - t) ∩ Ico 0 1) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hyJ, hy0, hy1⟩
      have hfl_ge : ⌊t⌋ ≤ ⌊y + t⌋ := Int.floor_mono (by linarith)
      have hfl_le : ⌊y + t⌋ ≤ ⌈t + 1⌉ :=
        Int.le_ceil_iff.mpr (by linarith [Int.floor_le (y + t)])
      have hfr : y + (t - (⌊y + t⌋ : ℝ)) = Int.fract (y + t) := by rw [Int.fract]; ring
      refine ⟨⌊y + t⌋, ⟨hfl_ge, hfl_le⟩, ?_,
        ⟨⟨by linarith [Int.floor_le (y + t)], by linarith [Int.lt_floor_add_one (y + t)]⟩,
          hy0, hy1⟩⟩
      rwa [hfr]
    · rintro ⟨k, _, hyJ, ⟨hk0, hk1⟩, hy0, hy1⟩
      have hfl : ⌊y + t⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      have hfr : Int.fract (y + t) = y + (t - (k : ℝ)) := by rw [Int.fract, hfl]; ring
      exact ⟨by rwa [hfr], hy0, hy1⟩
  rw [hsub]
  refine IsFiniteIntervalUnion.biUnion_finset _ fun k _ ↦ IsFiniteIntervalUnion.single ?_
    (inter_subset_right.trans inter_subset_right)
  exact (ordConnected_preimage_add_const hJ (t - (k : ℝ))).inter
    (ordConnected_Ico.inter ordConnected_Ico)

lemma preimage_fract_add_isFiniteIntervalUnion {t : ℝ} {S : Set ℝ}
    (hS : IsFiniteIntervalUnion S) :
    IsFiniteIntervalUnion ((fun y : ℝ ↦ Int.fract (y + t)) ⁻¹' S ∩ Ico 0 1) := by
  classical
  rcases (isFiniteIntervalUnion_def S).mp hS with ⟨n, I, hI, rfl⟩
  rw [preimage_iUnion, iUnion_inter,
    show (⋃ i : Fin n, (fun y : ℝ ↦ Int.fract (y + t)) ⁻¹' I i ∩ Ico 0 1) =
        ⋃ i ∈ (Finset.univ : Finset (Fin n)),
          (fun y : ℝ ↦ Int.fract (y + t)) ⁻¹' I i ∩ Ico 0 1 from by simp]
  exact IsFiniteIntervalUnion.biUnion_finset _ fun i _ ↦ preimage_fract_add_ordConnected (hI i).1

lemma origamiEdgeMap_iterate_piece_ordConnected {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (m : ℕ) (c₀ c₁ : Sq) {J : Set ℝ} (hJ : J.OrdConnected) (hJI : J ⊆ Ico 0 1) :
    IsFiniteIntervalUnion
      ({ y ∈ Ico (0 : ℝ) 1 | (origamiEdgeMap P.origami α)^[m] (c₀, y) ∈ ({c₁} : Set _) ×ˢ J }) := by
  classical
  induction m generalizing c₀ with
  | zero =>
    by_cases hcc : c₀ = c₁
    · have heq : { y ∈ Ico (0 : ℝ) 1 |
          (origamiEdgeMap P.origami α)^[0] (c₀, y) ∈ ({c₁} : Set _) ×ˢ J } = J := by
        ext y; simp only [Function.iterate_zero_apply, mem_ofPred_eq, mem_prod, mem_singleton_iff,
          hcc, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hJI h, h⟩⟩
      rw [heq]; exact IsFiniteIntervalUnion.single hJ hJI
    · have hemp : { y ∈ Ico (0 : ℝ) 1 |
          (origamiEdgeMap P.origami α)^[0] (c₀, y) ∈ ({c₁} : Set _) ×ˢ J } = ∅ := by
        ext y; simp [hcc]
      rw [hemp]; exact IsFiniteIntervalUnion.empty
  | succ m ih =>
    let β := Int.fract α
    have hβ0 : 0 ≤ β := Int.fract_nonneg α
    have hβ1 : β < 1 := Int.fract_lt_one α
    let c_lo := P.origami.σa ((P.origami.σb ^ ⌊α⌋.toNat) c₀)
    let c_hi := P.origami.σa ((P.origami.σb ^ (⌊α⌋ + 1).toNat) c₀)
    let S_lo := { z ∈ Ico (0 : ℝ) 1 |
      (origamiEdgeMap P.origami α)^[m] (c_lo, z) ∈ ({c₁} : Set _) ×ˢ J }
    let S_hi := { z ∈ Ico (0 : ℝ) 1 |
      (origamiEdgeMap P.origami α)^[m] (c_hi, z) ∈ ({c₁} : Set _) ×ˢ J }
    have hsplit : { y ∈ Ico (0 : ℝ) 1 |
          (origamiEdgeMap P.origami α)^[m + 1] (c₀, y) ∈ ({c₁} : Set _) ×ˢ J } =
        ((fun y ↦ Int.fract (y + α)) ⁻¹' S_lo ∩ Ico 0 1 ∩ Ico 0 (1 - β)) ∪
        ((fun y ↦ Int.fract (y + α)) ⁻¹' S_hi ∩ Ico 0 1 ∩ Ico (1 - β) 1) := by
      have hα_eq : (⌊α⌋ : ℝ) + β = α := Int.floor_add_fract α
      ext y; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_Ico,
        Function.iterate_succ_apply]
      constructor
      · rintro ⟨⟨hy0, hy1⟩, hmem⟩
        have hfrI : Int.fract (y + α) ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        by_cases hyb : y < 1 - β
        · have hfl : ⌊y + α⌋ = ⌊α⌋ :=
            Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le α], by linarith⟩
          refine Or.inl ⟨⟨⟨hfrI, ?_⟩, hy0, hy1⟩, hy0, hyb⟩
          rw [origamiEdgeMap_def] at hmem; dsimp only at hmem; rw [hfl] at hmem; exact hmem
        · push Not at hyb
          have hfl : ⌊y + α⌋ = ⌊α⌋ + 1 :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          refine Or.inr ⟨⟨⟨hfrI, ?_⟩, hy0, hy1⟩, hyb, hy1⟩
          rw [origamiEdgeMap_def] at hmem; dsimp only at hmem; rw [hfl] at hmem; exact hmem
      · rintro (⟨⟨⟨_, hmem⟩, hy0, hy1⟩, _, hyb⟩ | ⟨⟨⟨_, hmem⟩, hy0, hy1⟩, hyb, _⟩)
        · have hfl : ⌊y + α⌋ = ⌊α⌋ :=
            Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le α], by linarith⟩
          refine ⟨⟨hy0, hy1⟩, ?_⟩
          rw [origamiEdgeMap_def]; dsimp only; rw [hfl]; exact hmem
        · have hfl : ⌊y + α⌋ = ⌊α⌋ + 1 :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          refine ⟨⟨hy0, hy1⟩, ?_⟩
          rw [origamiEdgeMap_def]; dsimp only; rw [hfl]; exact hmem
    rw [hsplit]
    exact ((preimage_fract_add_isFiniteIntervalUnion (ih c_lo)).inter
      (IsFiniteIntervalUnion.single ordConnected_Ico
        fun _ h ↦ ⟨h.1, by linarith [h.2, hβ0]⟩)).union
      ((preimage_fract_add_isFiniteIntervalUnion (ih c_hi)).inter
      (IsFiniteIntervalUnion.single ordConnected_Ico
        fun _ h ↦ ⟨by linarith [h.1, hβ1], h.2⟩))

lemma origamiEdgeMap_iterate_piece {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (m : ℕ)
    (c₀ c₁ : Sq) {S : Set ℝ} (hS : IsFiniteIntervalUnion S) :
    IsFiniteIntervalUnion
      ({ y ∈ Ico (0 : ℝ) 1 |
        (origamiEdgeMap P.origami α)^[m] (c₀, y) ∈ ({c₁} : Set _) ×ˢ S }) := by
  classical
  rcases (isFiniteIntervalUnion_def S).mp hS with ⟨n, I, hI, rfl⟩
  have heq : { y ∈ Ico (0 : ℝ) 1 |
        (origamiEdgeMap P.origami α)^[m] (c₀, y) ∈ ({c₁} : Set _) ×ˢ ⋃ k : Fin n, I k } =
      ⋃ k ∈ (Finset.univ : Finset (Fin n)),
        { y ∈ Ico (0 : ℝ) 1 |
          (origamiEdgeMap P.origami α)^[m] (c₀, y) ∈ ({c₁} : Set _) ×ˢ I k } := by
    ext y; simp [mem_iUnion]
  rw [heq]
  exact IsFiniteIntervalUnion.biUnion_finset _ fun k _ ↦
    origamiEdgeMap_iterate_piece_ordConnected P α m c₀ c₁ (hI k).1 (hI k).2

end ExtensionProcessDef

end Papers.arxiv_2404_00078
