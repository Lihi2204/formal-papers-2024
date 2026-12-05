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

public import Papers.arxiv_2404_00078.ExtensionTheorem4
public import Papers.arxiv_2404_00078.SheetIETErgodicity
public import PaperLib.Dynamics.Circle.ConvergentError

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continued-Fraction Gap Bound and 4-Color Conservation (Lemmas 6.1–6.2)

This module formalizes Lemmas 6.1 and 6.2 of Section 6 of `arXiv:2404.00078` (*Irreversible and
dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang):

- **Lemma 6.2 (`lem62`)**: continued-fraction convergent nearest-integer lower bound
  `1 / (2 * q_k) < Real.distInt (n * α)` for `1 ≤ n < q_k`.
- **Lemma 6.1 (`lem61`, `exists_eventually_splittingFreeImages`, `lem61_bound`)**: 4-color
  partition (`ww`, `wg`, `gw`, `gg`) on `extStepSet P α s` via `whiteSideA`/`whiteSideB`,
  `essentialInterior`, and `essCompCount`, singularity elimination yielding eventual
  `SplittingFreeImages P α s`, non-increase of `specialSumS P α s` under splitting-free images,
  and the resulting unconditional uniform bound `specialSumS P α s ≤ c₁`.

Theorem 5 (`thm5`) and its minimality/equidistribution corollaries are formalized in
`Papers.arxiv_2404_00078.RationalTerminationThm5`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter PaperLib
open scoped ENNReal Topology BoundedContinuousFunction

section Lemma62

/-- **Lemma 6.2 (`paper-ids-bcy.tex:2971–2986`)**: for irrational `α : ℝ` and any `k, n : ℕ` with
`1 ≤ n < q_k(α)`, one has `1 / (2 * q_k(α)) < Real.distInt (n * α)`. -/
theorem lem62 {α : ℝ} (hα : Irrational α) (k n : ℕ) (hn1 : 1 ≤ n)
    (hnq : n < Dynamics.convDen α k) :
    1 / (2 * (Dynamics.convDen α k : ℝ)) < Real.distInt ((n : ℝ) * α) := by
  cases k with
  | zero =>
    rw [Dynamics.convDen_zero] at hnq
    omega
  | succ m =>
    have hm1 : (0 : ℝ) < Dynamics.convDen α (m + 1) := by
      exact_mod_cast Dynamics.one_le_convDen hα (m + 1)
    have hm : (0 : ℝ) < Dynamics.convDen α m := by
      exact_mod_cast Dynamics.one_le_convDen hα m
    have hle : (Dynamics.convDen α (m + 1) : ℝ) + Dynamics.convDen α m ≤
        2 * (Dynamics.convDen α (m + 1) : ℝ) := by
      have hsucc : (Dynamics.convDen α m : ℝ) ≤ Dynamics.convDen α (m + 1) := by
        exact_mod_cast Dynamics.convDen_le_succ hα m
      linarith
    have hdiv : 1 / (2 * (Dynamics.convDen α (m + 1) : ℝ)) ≤
        1 / ((Dynamics.convDen α (m + 1) : ℝ) + Dynamics.convDen α m) :=
      one_div_le_one_div_of_le (by positivity) hle
    exact hdiv.trans_lt ((Dynamics.one_div_convDen_add_lt_cfApproxDist hα m).trans_le
      (Dynamics.cfApproxDist_le_distInt_of_lt hα m hn1 hnq))

end Lemma62

section Lemma61

/-- Left-side white subset on edge `A`: points `(jumpTargetSquare, y)` in the `inducedAB` image of
`{jumpTargetSquare} × extStepSet P α s`. -/
noncomputable def whiteSideA {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (s : ℕ) : Set ℝ :=
  Prod.mk P.jumpTargetSquare ⁻¹' ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s))

lemma whiteSideA_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (s : ℕ) :
    whiteSideA P α s =
      Prod.mk P.jumpTargetSquare ⁻¹'
        ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s)) := by rfl

@[simp]
lemma mem_whiteSideA_iff {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {s : ℕ} {y : ℝ} :
    y ∈ whiteSideA P α s ↔
      (P.jumpTargetSquare, y) ∈
        (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s) := by rfl

/-- Left-side white subset on edge `B`: points `(σa barrierSquare, y)` in the `inducedAB` image of
`{jumpTargetSquare} × extStepSet P α s`. -/
noncomputable def whiteSideB {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (s : ℕ) : Set ℝ :=
  Prod.mk (P.origami.σa P.barrierSquare) ⁻¹'
    ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s))

lemma whiteSideB_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (s : ℕ) :
    whiteSideB P α s =
      Prod.mk (P.origami.σa P.barrierSquare) ⁻¹'
        ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s)) := by rfl

@[simp]
lemma mem_whiteSideB_iff {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {s : ℕ} {y : ℝ} :
    y ∈ whiteSideB P α s ↔
      (P.origami.σa P.barrierSquare, y) ∈
        (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s) := by rfl

/-- Regular open core `interior (closure (interior E))`, ignoring isolated points and punctures
between touching intervals. -/
def essentialInterior (E : Set ℝ) : Set ℝ := interior (closure (interior E))

lemma essentialInterior_def (E : Set ℝ) :
    essentialInterior E = interior (closure (interior E)) := by rfl

/-- Set of connected open-interval components of `essentialInterior E`. -/
noncomputable def essComponents (E : Set ℝ) : Set (Set ℝ) :=
  (fun x ↦ connectedComponentIn (essentialInterior E) x) '' essentialInterior E

lemma essComponents_def (E : Set ℝ) :
    essComponents E =
      (fun x ↦ connectedComponentIn (essentialInterior E) x) '' essentialInterior E := by rfl

/-- Number of essential connected open-interval components of `E`. -/
noncomputable def essCompCount (E : Set ℝ) : ℕ := (essComponents E).ncard

lemma essCompCount_def (E : Set ℝ) : essCompCount E = (essComponents E).ncard := by rfl

/-- Special sum `S(s + 1) = #{ww-intervals of A_s} + #{gg-intervals of A_s}` in Lemma 6.1. -/
noncomputable def specialSumS {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (s : ℕ) : ℕ :=
  essCompCount (whiteSideA P α s ∩ whiteSideB P α s) +
    essCompCount (extStepSet P α s \ (whiteSideA P α s ∪ whiteSideB P α s))

lemma specialSumS_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (s : ℕ) :
    specialSumS P α s =
      essCompCount (whiteSideA P α s ∩ whiteSideB P α s) +
        essCompCount (extStepSet P α s \ (whiteSideA P α s ∪ whiteSideB P α s)) := by rfl

/-- Step `s` is splitting-free when each essential `gg`-component of `A_s \ A_{s+1}` maps via
`inducedAB` onto a single essential open interval on edge `A` or edge `B` (never split across
edges or singularities). -/
def SplittingFreeImages {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (s : ℕ) : Prop :=
  let G := extStepSet P α s \ extStepSet P α (s + 1)
  ∀ C ∈ essComponents G,
    let ImC := (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ (C ∩ G))
    (∃ u v : ℝ, u < v ∧
      essentialInterior (Prod.mk P.jumpTargetSquare ⁻¹' ImC) = Ioo u v ∧
      essentialInterior (Prod.mk (P.origami.σa P.barrierSquare) ⁻¹' ImC) = ∅) ∨
    (∃ u v : ℝ, u < v ∧
      essentialInterior (Prod.mk (P.origami.σa P.barrierSquare) ⁻¹' ImC) = Ioo u v ∧
      essentialInterior (Prod.mk P.jumpTargetSquare ⁻¹' ImC) = ∅)

lemma splittingFreeImages_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (s : ℕ) :
    SplittingFreeImages P α s ↔
      let G := extStepSet P α s \ extStepSet P α (s + 1)
      ∀ C ∈ essComponents G,
        let ImC := (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ (C ∩ G))
        (∃ u v : ℝ, u < v ∧
          essentialInterior (Prod.mk P.jumpTargetSquare ⁻¹' ImC) = Ioo u v ∧
          essentialInterior (Prod.mk (P.origami.σa P.barrierSquare) ⁻¹' ImC) = ∅) ∨
        (∃ u v : ℝ, u < v ∧
          essentialInterior (Prod.mk (P.origami.σa P.barrierSquare) ⁻¹' ImC) = Ioo u v ∧
          essentialInterior (Prod.mk P.jumpTargetSquare ⁻¹' ImC) = ∅) := by rfl

private lemma whiteSide_subset_extStepSet {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (s : ℕ) :
    whiteSideA P α s ⊆ extStepSet P α s ∧ whiteSideB P α s ⊆ extStepSet P α s := by
  induction s with
  | zero =>
    have h0 (cS : Sq) :
        Prod.mk cS ⁻¹' ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α 0)) ⊆
          extStepSet P α 0 := by
      rintro y ⟨_, ⟨hc, hq0⟩, hq_eq⟩
      have hAB := hq_eq ▸ (bijOn_inducedAB P hα0 hα hne).mapsTo (edgeSetA_subset_edgeSetAB P
        (mem_edgeSetA_iff.mpr ⟨hc, extStepSet_zero P α ▸ hq0⟩))
      exact extStepSet_zero P α ▸ (mem_edgeSetAB_iff.mp hAB).2
    exact ⟨h0 _, h0 _⟩
  | succ s ih =>
    have hm (cS : Sq) :
        Prod.mk cS ⁻¹' ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α (s + 1))) ⊆
          Prod.mk cS ⁻¹' ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s)) :=
      fun _ ⟨q, ⟨hc, hq⟩, hqr⟩ ↦ ⟨q, ⟨hc, extStepSet_succ_subset P α s hq⟩, hqr⟩
    exact ⟨fun _ hy ↦ mem_extStepSet_succ_iff.mpr ⟨ih.1 (hm _ hy), Or.inl (hm _ hy)⟩,
      fun _ hy ↦ mem_extStepSet_succ_iff.mpr ⟨ih.2 (hm _ hy), Or.inr (hm _ hy)⟩⟩

private lemma extStepSet_succ_eq_whiteSide_union {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) (s : ℕ) :
    extStepSet P α (s + 1) = whiteSideA P α s ∪ whiteSideB P α s := by
  ext y; rw [mem_extStepSet_succ_iff, mem_union, mem_whiteSideA_iff, mem_whiteSideB_iff]
  have hsub := whiteSide_subset_extStepSet P hα0 hα hne s
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun hA ↦ hsub.1 hA) (fun hB ↦ hsub.2 hB), h⟩⟩

private lemma extStepSet_sdiff_succ_eq {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (s : ℕ) :
    extStepSet P α s \ extStepSet P α (s + 1) =
      extStepSet P α s \ (whiteSideA P α s ∪ whiteSideB P α s) := by
  rw [extStepSet_succ_eq_whiteSide_union P hα0 hα hne s]

private lemma whiteSide_isFiniteIntervalUnion {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (s : ℕ)
    (cS : Sq) :
    IsFiniteIntervalUnion
      (Prod.mk cS ⁻¹' ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s))) :=
  (hasFiniteIntervalUnionFibers_def _ _).mp
    ((HasFiniteIntervalUnionFibers.singleton_prod P.jumpTargetSquare
      (extStepSet_isFiniteIntervalUnion P hα0 hα hne s)).image_inducedAB hα0 hα hne
        (fun ⟨_, _⟩ ⟨hc, hy⟩ ↦ edgeSetA_subset_edgeSetAB P
          (mem_edgeSetA_iff.mpr ⟨hc, extStepSet_subset_barrierSet P α s hy⟩))) cS

private lemma isOpen_essentialInterior (E : Set ℝ) : IsOpen (essentialInterior E) :=
  essentialInterior_def E ▸ isOpen_interior

private lemma interior_subset_essentialInterior (E : Set ℝ) : interior E ⊆ essentialInterior E :=
  essentialInterior_def E ▸ interior_maximal subset_closure isOpen_interior

private lemma essentialInterior_subset_closure (E : Set ℝ) : essentialInterior E ⊆ closure E :=
  essentialInterior_def E ▸ interior_subset.trans (closure_mono interior_subset)

private lemma essentialInterior_mono {A B : Set ℝ} (h : A ⊆ B) :
    essentialInterior A ⊆ essentialInterior B := by
  rw [essentialInterior_def, essentialInterior_def]
  exact interior_mono (closure_mono (interior_mono h))

private lemma essentialInterior_idem (E : Set ℝ) :
    essentialInterior (essentialInterior E) = essentialInterior E := by
  refine Subset.antisymm ?_ ?_
  · rw [essentialInterior_def, essentialInterior_def, interior_interior]
    exact interior_mono ((closure_mono interior_subset).trans_eq closure_closure)
  · have h := interior_subset_essentialInterior (essentialInterior E)
    rwa [(isOpen_essentialInterior E).interior_eq] at h

private lemma essentialInterior_inter (A B : Set ℝ) :
    essentialInterior (A ∩ B) = essentialInterior A ∩ essentialInterior B := by
  refine Subset.antisymm
    (subset_inter (essentialInterior_mono inter_subset_left)
      (essentialInterior_mono inter_subset_right))
    (interior_maximal ?_ ((isOpen_essentialInterior A).inter (isOpen_essentialInterior B)))
  intro x ⟨hxA, hxB⟩
  rw [essentialInterior_def] at hxA hxB; rw [mem_closure_iff]; intro V hVo hxV
  obtain ⟨y, hy1, hyA⟩ := (mem_closure_iff.mp (interior_subset hxA))
    (V ∩ interior (closure (interior B))) (hVo.inter isOpen_interior) ⟨hxV, hxB⟩
  obtain ⟨z, hz1, hzB⟩ := (mem_closure_iff.mp (interior_subset hy1.2))
    (V ∩ interior A) (hVo.inter isOpen_interior) ⟨hy1.1, hyA⟩
  exact ⟨z, hz1.1, by rw [interior_inter]; exact ⟨hz1.2, hzB⟩⟩

private lemma symmDiff_essentialInterior_subset_frontier (E : Set ℝ) :
    symmDiff E (essentialInterior E) ⊆ frontier E := by
  rintro x (⟨hxE, hnot⟩ | ⟨hxU, hnot⟩)
  · exact ⟨subset_closure hxE, fun hxi ↦ hnot (interior_subset_essentialInterior E hxi)⟩
  · exact ⟨essentialInterior_subset_closure E hxU, fun hxi ↦ hnot (interior_subset hxi)⟩

private lemma frontier_essentialInterior_subset (E : Set ℝ) :
    frontier (essentialInterior E) ⊆ frontier E := by
  rintro x ⟨hxcl, hnot⟩
  exact ⟨closure_minimal (essentialInterior_subset_closure E) isClosed_closure hxcl, fun hxi ↦
    hnot (interior_maximal (interior_subset_essentialInterior E) isOpen_interior hxi)⟩

private lemma ball_sdiff_finite_nonempty {y r : ℝ} (hr : 0 < r) {N : Set ℝ} (hN : N.Finite) :
    (Metric.ball y r \ N).Nonempty :=
  (((Ioo_infinite (by linarith : y - r / 2 < y + r / 2)).mono fun z hz ↦
    Metric.mem_ball.mpr (abs_sub_lt_iff.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩)).sdiff
    hN).nonempty

private lemma essentialInterior_eq_of_symmDiff_finite {A B : Set ℝ}
    (hF : (symmDiff A B).Finite) : essentialInterior A = essentialInterior B := by
  have hsub {X Y : Set ℝ} (hXY : (symmDiff X Y).Finite) :
      essentialInterior X ⊆ essentialInterior Y := by
    rw [essentialInterior_def, essentialInterior_def]
    refine interior_mono (closure_minimal (fun x hx ↦ mem_closure_iff.mpr fun V hVo hxV ↦ ?_)
      isClosed_closure)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp (hVo.inter isOpen_interior) x ⟨hxV, hx⟩
    obtain ⟨z, hz_ball, hz_not⟩ := ball_sdiff_finite_nonempty hδ0 hXY
    exact ⟨z, (hδ hz_ball).1, interior_maximal
      (fun (w : ℝ) (hw : w ∈ Metric.ball x δ \ symmDiff X Y) ↦
        show w ∈ Y from by_contra fun hwY ↦ hw.2 (Or.inl ⟨interior_subset (hδ hw.1).2, hwY⟩))
      (Metric.isOpen_ball.sdiff hXY.isClosed) ⟨hz_ball, hz_not⟩⟩
  exact Subset.antisymm (hsub hF) (hsub (hF.subset fun _ h ↦ h.symm))

private lemma essentialInterior_subset_Ioo_of_subset_Ico {E : Set ℝ} (hE : E ⊆ Ico 0 1) :
    essentialInterior E ⊆ Ioo 0 1 :=
  essentialInterior_def E ▸ (interior_mono (closure_minimal
    (interior_subset.trans (hE.trans Ico_subset_Icc_self)) isClosed_Icc)).trans_eq interior_Icc

private lemma essentialInterior_sdiff_Icc_regular {U : Set ℝ} (hU : essentialInterior U = U)
    {u v : ℝ} (huv : u < v) : essentialInterior (U \ Icc u v) = U \ Icc u v := by
  rw [sdiff_eq, essentialInterior_inter, hU]
  have hcompl : essentialInterior (Icc u v)ᶜ = (Icc u v)ᶜ := by
    refine Subset.antisymm (fun x hx ↦ ?_) (by
      simpa only [isClosed_Icc.isOpen_compl.interior_eq] using
        interior_subset_essentialInterior (Icc u v)ᶜ)
    rw [essentialInterior_def, isClosed_Icc.isOpen_compl.interior_eq, closure_compl,
      interior_Icc] at hx
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    intro ⟨_, _⟩; let ε := min (δ / 2) ((v - u) / 4)
    have hε : 0 < ε := lt_min (half_pos hδ0) (by linarith)
    let w := if x ≤ (u + v) / 2 then x + ε else x - ε
    have hwI : w ∈ Ioo u v := by
      dsimp [w]; split_ifs <;> constructor <;> linarith [min_le_right (δ / 2) ((v - u) / 4)]
    exact (interior_subset (hδ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_sub_lt_iff]; dsimp [w]; split_ifs <;> constructor <;>
        linarith [min_le_left (δ / 2) ((v - u) / 4)])))) hwI
  rw [hcompl]

private lemma essentialInterior_compl_closure_regular {B : Set ℝ} (hB : IsOpen B) :
    essentialInterior (closure B)ᶜ = (closure B)ᶜ := by
  refine Subset.antisymm (fun x hx ↦ ?_) (by
    simpa only [isClosed_closure.isOpen_compl.interior_eq] using
      interior_subset_essentialInterior (closure B)ᶜ)
  rw [essentialInterior_def, isClosed_closure.isOpen_compl.interior_eq] at hx
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hxint : x ∈ interior Bᶜ := interior_maximal
    (show Metric.ball x r ⊆ Bᶜ from fun z hz hzB ↦
      let ⟨w, hwB, hw⟩ := (mem_closure_iff.mp (interior_subset (hr hz))) B hB hzB
      hw (subset_closure hwB))
    Metric.isOpen_ball (Metric.mem_ball_self hr0)
  rwa [interior_compl] at hxint

private lemma essentialInterior_Ioo {u v : ℝ} : essentialInterior (Ioo u v) = Ioo u v := by
  rcases lt_or_ge u v with huv | hvu
  · rw [essentialInterior_def, isOpen_Ioo.interior_eq, closure_Ioo huv.ne, interior_Icc]
  · rw [Ioo_eq_empty_of_le hvu, essentialInterior_def, interior_empty, closure_empty,
      interior_empty]

private lemma essComponents_eq_of_regular {U : Set ℝ} (hU : essentialInterior U = U) :
    essComponents U = (fun x ↦ connectedComponentIn U x) '' U := by
  rw [essComponents_def, hU]

private structure EssComp (U C : Set ℝ) : Prop where
  ne : C.Nonempty
  isOpen : IsOpen C
  ord : C.OrdConnected
  sub : C ⊆ U
  sub01 : C ⊆ Ioo 0 1
  lt : sInf C < sSup C
  eq_Ioo : C = Ioo (sInf C) (sSup C)
  fr_inf : sInf C ∈ frontier U
  fr_sup : sSup C ∈ frontier U

private lemma essComponent_props {U : Set ℝ} (hUo : IsOpen U) (hU_sub : U ⊆ Ioo 0 1)
    {C : Set ℝ} (hC : C ∈ (fun x ↦ connectedComponentIn U x) '' U) : EssComp U C := by
  obtain ⟨x₀, hx₀U, rfl⟩ := hC; let C₀ := connectedComponentIn U x₀
  have hne : C₀.Nonempty := ⟨x₀, mem_connectedComponentIn hx₀U⟩
  have hopen : IsOpen C₀ := hUo.connectedComponentIn
  have hord : C₀.OrdConnected :=
    isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
  have hsubU : C₀ ⊆ U := connectedComponentIn_subset U x₀
  have hsub01 : C₀ ⊆ Ioo 0 1 := hsubU.trans hU_sub
  have hbddB : BddBelow C₀ := ⟨0, fun _ hy ↦ (hsub01 hy).1.le⟩
  have hbddA : BddAbove C₀ := ⟨1, fun _ hy ↦ (hsub01 hy).2.le⟩
  let a := sInf C₀; let b := sSup C₀
  have hIoo_sub : Ioo a b ⊆ C₀ := fun _ ⟨hy1, hy2⟩ ↦
    let ⟨_, hz₁, hzy⟩ := exists_lt_of_csInf_lt hne hy1
    let ⟨_, hz₂, hyz⟩ := exists_lt_of_lt_csSup hne hy2
    hord.out hz₁ hz₂ ⟨hzy.le, hyz.le⟩
  have hsub_Ioo : C₀ ⊆ Ioo a b := fun y hy ↦ by
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hopen y hy
    have hb (t : ℝ) (ht : |t| < δ) : y + t ∈ C₀ :=
      hδ (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using ht))
    exact ⟨(csInf_le hbddB (hb (-(δ / 2)) (by
        rw [abs_neg, abs_of_pos (half_pos hδ0)]; linarith))).trans_lt (by linarith),
      (by linarith : y < y + δ / 2).trans_le (le_csSup hbddA (hb (δ / 2) (by
        rw [abs_of_pos (half_pos hδ0)]; linarith)))⟩
  have hC_eq : C₀ = Ioo a b := Subset.antisymm hsub_Ioo hIoo_sub
  have hlt : a < b := let ⟨h1, h2⟩ := hsub_Ioo (mem_connectedComponentIn hx₀U); h1.trans h2
  have hend_fr (p : ℝ) (hp_cl : p ∈ Icc a b)
      (hp_not : ∀ δ > 0, Metric.ball p δ ⊆ C₀ → False) : p ∈ frontier U := by
    refine ⟨closure_mono hsubU (by rw [hC_eq, closure_Ioo hlt.ne]; exact hp_cl), fun hUmem ↦ ?_⟩
    rw [hUo.interior_eq] at hUmem; obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hUo p hUmem
    let ε := min (δ / 2) ((b - a) / 4); have hε : 0 < ε := lt_min (half_pos hδ0) (by linarith)
    let z := if p ≤ (a + b) / 2 then p + ε else p - ε
    have hz_ball : z ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      dsimp [z]; split_ifs <;> constructor <;> linarith [min_le_left (δ / 2) ((b - a) / 4)]
    have hz_C : z ∈ C₀ := by
      rw [hC_eq]; dsimp [z]; split_ifs <;> constructor <;>
        linarith [hp_cl.1, hp_cl.2, min_le_right (δ / 2) ((b - a) / 4)]
    refine hp_not δ hδ0 ?_; change Metric.ball p δ ⊆ connectedComponentIn U x₀
    rw [connectedComponentIn_eq (show z ∈ connectedComponentIn U x₀ from hz_C)]
    exact (convex_ball p δ).isPreconnected.subset_connectedComponentIn hz_ball hδ
  refine ⟨hne, hopen, hord, hsubU, hsub01, hlt, hC_eq,
    hend_fr a ⟨le_rfl, hlt.le⟩ (fun δ hδ0 hsb ↦ by
      linarith [csInf_le hbddB (hsb (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, show a - δ / 2 - a = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ0)]; linarith)))]),
    hend_fr b ⟨hlt.le, le_rfl⟩ (fun δ hδ0 hsb ↦ by
      linarith [le_csSup hbddA (hsb (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, show b + δ / 2 - b = δ / 2 by ring,
          abs_of_pos (half_pos hδ0)]; linarith)))])⟩

private lemma essComponent_reg_props {U : Set ℝ} (hU_reg : essentialInterior U = U)
    (hU_sub : U ⊆ Ioo 0 1) {C : Set ℝ} (hC : C ∈ essComponents U) : EssComp U C :=
  essComponent_props (hU_reg ▸ isOpen_essentialInterior U) hU_sub
    (essComponents_eq_of_regular hU_reg ▸ hC)

private lemma essComponents_disjoint_of_ne {U : Set ℝ} {C₁ C₂ : Set ℝ}
    (h1 : C₁ ∈ (fun x ↦ connectedComponentIn U x) '' U)
    (h2 : C₂ ∈ (fun x ↦ connectedComponentIn U x) '' U) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [disjoint_left]; intro z hz1 hz2; obtain ⟨x₁, _, rfl⟩ := h1; obtain ⟨x₂, _, rfl⟩ := h2
  exact hne ((connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm)

private lemma essComponents_strict_gap {U : Set ℝ} (hU_reg : essentialInterior U = U)
    (hU_sub : U ⊆ Ioo 0 1) {C₁ C₂ : Set ℝ}
    (h1 : C₁ ∈ essComponents U) (h2 : C₂ ∈ essComponents U) (hne : C₁ ≠ C₂) :
    sSup C₁ < sInf C₂ ∨ sSup C₂ < sInf C₁ := by
  rw [essComponents_eq_of_regular hU_reg] at h1 h2
  have hUo : IsOpen U := hU_reg ▸ isOpen_essentialInterior U
  have p1 := essComponent_props hUo hU_sub h1; have p2 := essComponent_props hUo hU_sub h2
  have hgap : sSup C₁ ≤ sInf C₂ ∨ sSup C₂ ≤ sInf C₁ := by
    by_contra! hnot
    let lo := max (sInf C₁) (sInf C₂); let hi := min (sSup C₁) (sSup C₂); let m := (lo + hi) / 2
    have hlt_m : lo < hi := max_lt (lt_min p1.lt hnot.2) (lt_min hnot.1 p2.lt)
    have hmm : lo < m ∧ m < hi := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    exact disjoint_left.mp (essComponents_disjoint_of_ne h1 h2 hne)
      (show m ∈ C₁ by rw [p1.eq_Ioo]; exact ⟨(le_max_left _ _).trans_lt hmm.1,
        hmm.2.trans_le (min_le_left _ _)⟩)
      (show m ∈ C₂ by rw [p2.eq_Ioo]; exact ⟨(le_max_right _ _).trans_lt hmm.1,
        hmm.2.trans_le (min_le_right _ _)⟩)
  have hnot_eq (A B : Set ℝ) (hA : A ∈ (fun x ↦ connectedComponentIn U x) '' U)
      (hB : B ∈ (fun x ↦ connectedComponentIn U x) '' U) (heq : sSup A = sInf B) (hAB : A ≠ B) :
      False := by
    have pA := essComponent_props hUo hU_sub hA; have pB := essComponent_props hUo hU_sub hB
    have hsub_cl : Ioo (sInf A) (sSup B) ⊆ closure U := fun x ⟨hx1, hx2⟩ ↦
      (le_or_gt x (sSup A)).elim
        (fun hx ↦ closure_mono pA.sub (pA.eq_Ioo ▸ closure_Ioo pA.lt.ne ▸ ⟨hx1.le, hx⟩))
        (fun hx ↦ closure_mono pB.sub (pB.eq_Ioo ▸ closure_Ioo pB.lt.ne ▸ ⟨(heq ▸ hx).le, hx2.le⟩))
    have hsub_U : Ioo (sInf A) (sSup B) ⊆ U := by
      rw [← hU_reg, essentialInterior_def, hUo.interior_eq]
      exact interior_maximal hsub_cl isOpen_Ioo
    have hdisjAB := essComponents_disjoint_of_ne hA hB hAB
    obtain ⟨xA, hxA, rfl⟩ := hA; obtain ⟨xB, hxB, rfl⟩ := hB
    have hxA' : xA ∈ Ioo (sInf (connectedComponentIn U xA)) (sSup (connectedComponentIn U xA)) :=
      pA.eq_Ioo ▸ mem_connectedComponentIn hxA
    have hxB' : xB ∈ Ioo (sInf (connectedComponentIn U xB)) (sSup (connectedComponentIn U xB)) :=
      pB.eq_Ioo ▸ mem_connectedComponentIn hxB
    have hsub_conn : Ioo (sInf (connectedComponentIn U xA)) (sSup (connectedComponentIn U xB)) ⊆
        connectedComponentIn U xA :=
      (isPreconnected_iff_ordConnected.mpr ordConnected_Ioo).subset_connectedComponentIn
        ⟨hxA'.1, by linarith [hxA'.2, heq, pB.lt]⟩ hsub_U
    exact disjoint_left.mp hdisjAB
      (hsub_conn ⟨by linarith [pA.lt, heq, hxB'.1], hxB'.2⟩) (mem_connectedComponentIn hxB)
  rcases hgap with hle | hle
  · exact hle.lt_or_eq.elim Or.inl fun heq ↦ False.elim (hnot_eq C₁ C₂ h1 h2 heq hne)
  · exact hle.lt_or_eq.elim Or.inr fun heq ↦ False.elim (hnot_eq C₂ C₁ h2 h1 heq hne.symm)

private lemma essComponents_finite {E : Set ℝ} (hE_sub : E ⊆ Ico 0 1)
    (hE_fr : (frontier E).Finite) : (essComponents E).Finite := by
  let U := essentialInterior E; have hUo : IsOpen U := isOpen_essentialInterior E
  have hU_sub : U ⊆ Ioo 0 1 := essentialInterior_subset_Ioo_of_subset_Ico hE_sub
  rw [essComponents_def]
  have h_img : (sInf '' ((fun x ↦ connectedComponentIn U x) '' U)).Finite :=
    (hE_fr.subset (frontier_essentialInterior_subset E)).subset
      (by rintro _ ⟨C, hC, rfl⟩; exact (essComponent_props hUo hU_sub hC).fr_inf)
  refine h_img.of_finite_image fun C₁ h1 C₂ h2 heq ↦ by_contra fun hne ↦ ?_
  have p1 := essComponent_props hUo hU_sub h1; have p2 := essComponent_props hUo hU_sub h2
  let m := (sInf C₁ + min (sSup C₁) (sSup C₂)) / 2
  have hlt_min : sInf C₁ < min (sSup C₁) (sSup C₂) := lt_min p1.lt (heq ▸ p2.lt)
  have hmm : sInf C₁ < m ∧ m < min (sSup C₁) (sSup C₂) :=
    ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  exact disjoint_left.mp (essComponents_disjoint_of_ne h1 h2 hne)
    (show m ∈ C₁ by rw [p1.eq_Ioo]; exact ⟨hmm.1, hmm.2.trans_le (min_le_left _ _)⟩)
    (show m ∈ C₂ by rw [p2.eq_Ioo, ← heq]; exact ⟨hmm.1, hmm.2.trans_le (min_le_right _ _)⟩)

private lemma frontier_sdiff_subset {A B : Set ℝ} : frontier (A \ B) ⊆ frontier A ∪ frontier B :=
  fun _ hx ↦ (frontier_inter_subset A Bᶜ hx).elim (Or.inl ·.1) fun ⟨_, h⟩ ↦
    Or.inr (frontier_compl B ▸ h)

private lemma frontier_union_subset' {A B : Set ℝ} :
    frontier (A ∪ B) ⊆ frontier A ∪ frontier B :=
  fun _ hx ↦ (frontier_union_subset A B hx).elim (Or.inl ·.1) (Or.inr ·.2)

private lemma frontier_inter_subset' {A B : Set ℝ} :
    frontier (A ∩ B) ⊆ frontier A ∪ frontier B :=
  fun _ hx ↦ (frontier_inter_subset A B hx).elim (Or.inl ·.1) (Or.inr ·.2)

private lemma symmDiff_sdiff_subset {A₁ A₂ B₁ B₂ : Set ℝ} :
    symmDiff (A₁ \ B₁) (A₂ \ B₂) ⊆ symmDiff A₁ A₂ ∪ symmDiff B₁ B₂ := by
  rintro x (⟨⟨h1, hn1⟩, hnot⟩ | ⟨⟨h2, hn2⟩, hnot⟩) <;> by_cases hA : x ∈ A₂ <;>
    by_cases hA' : x ∈ A₁ <;> simp_all [mem_symmDiff]

private lemma symmDiff_union_subset {A₁ A₂ B₁ B₂ : Set ℝ} :
    symmDiff (A₁ ∪ B₁) (A₂ ∪ B₂) ⊆ symmDiff A₁ A₂ ∪ symmDiff B₁ B₂ := by
  rintro x (⟨h1 | h1, hnot⟩ | ⟨h2 | h2, hnot⟩)
  · exact Or.inl (Or.inl ⟨h1, fun h ↦ hnot (Or.inl h)⟩)
  · exact Or.inr (Or.inl ⟨h1, fun h ↦ hnot (Or.inr h)⟩)
  · exact Or.inl (Or.inr ⟨h2, fun h ↦ hnot (Or.inl h)⟩)
  · exact Or.inr (Or.inr ⟨h2, fun h ↦ hnot (Or.inr h)⟩)

private lemma symmDiff_trans_subset {α : Type*} {A B C : Set α} :
    symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
  rintro x (⟨hA, hC⟩ | ⟨hC, hA⟩) <;> by_cases hB : x ∈ B <;> simp_all [mem_symmDiff]

private lemma essCompCount_eq_of_symmDiff_finite {A B : Set ℝ}
    (hF : (symmDiff A B).Finite) : essCompCount A = essCompCount B := by
  simp only [essCompCount_def, essComponents_def, essentialInterior_eq_of_symmDiff_finite hF]

private lemma essCompCount_regular (E : Set ℝ) :
    essCompCount (essentialInterior E) = essCompCount E := by
  simp only [essCompCount_def, essComponents_def, essentialInterior_idem]

private lemma essComponents_finite_reg {X : Set ℝ} (hX_sub : X ⊆ Ioo 0 1)
    (hX_fr : (frontier X).Finite) : (essComponents X).Finite :=
  essComponents_finite (hX_sub.trans Ioo_subset_Ico_self) hX_fr

private lemma essCompCount_add_le_of_remove_Ioo {U₀ A B : Set ℝ} {u v : ℝ}
    (hU₀_sub : U₀ ⊆ Ioo 0 1) (hU₀_fr : (frontier U₀).Finite)
    (hA_reg : essentialInterior A = A) (hA_sub : A ⊆ U₀) (hA_fr : (frontier A).Finite)
    (hB_reg : essentialInterior B = B) (hB_fr : (frontier B).Finite)
    (huv : u < v) (hI : Ioo u v ⊆ A) :
    let A' := A \ Icc u v
    let G := essentialInterior (U₀ \ (A ∪ B))
    let G' := essentialInterior (U₀ \ (A' ∪ B))
    essCompCount (A' ∩ B) + essCompCount G' ≤ essCompCount (A ∩ B) + essCompCount G + 1 := by
  classical
  intro A' G G'
  have hBo : IsOpen B := hB_reg ▸ isOpen_essentialInterior B
  have hA'_reg : essentialInterior A' = A' := essentialInterior_sdiff_Icc_regular hA_reg huv
  have hA'_sub : A' ⊆ U₀ := sdiff_subset.trans hA_sub
  have hA'_fr : (frontier A').Finite :=
    (hA_fr.union (by rw [frontier_Icc huv.le]; exact Set.toFinite _)).subset frontier_sdiff_subset
  let H : Set ℝ := Ioo u v \ closure B
  have hHo : IsOpen H := isOpen_Ioo.sdiff isClosed_closure
  have hH_reg : essentialInterior H = H := by
    dsimp only [H]; rw [sdiff_eq, essentialInterior_inter, essentialInterior_Ioo,
      essentialInterior_compl_closure_regular hBo]
  have hH_sub : H ⊆ Ioo 0 1 := sdiff_subset.trans (hI.trans (hA_sub.trans hU₀_sub))
  have hH_fr : (frontier H).Finite :=
    ((by rw [frontier_Ioo huv]; exact Set.toFinite _ : (frontier (Ioo u v)).Finite).union
      (hB_fr.subset frontier_closure_subset)).subset frontier_sdiff_subset
  have hG_reg : essentialInterior G = G := essentialInterior_idem _
  have hG_sub : G ⊆ Ioo 0 1 := essentialInterior_subset_Ioo_of_subset_Ico
    (sdiff_subset.trans (hU₀_sub.trans Ioo_subset_Ico_self))
  have hG_fr : (frontier G).Finite := ((hU₀_fr.union (hA_fr.union hB_fr)).subset
    (frontier_sdiff_subset.trans (union_subset_union_right _ frontier_union_subset'))).subset
    (frontier_essentialInterior_subset _)
  have hG'_reg : essentialInterior G' = G' := essentialInterior_idem _
  have hG'_sub : G' ⊆ Ioo 0 1 := essentialInterior_subset_Ioo_of_subset_Ico
    (sdiff_subset.trans (hU₀_sub.trans Ioo_subset_Ico_self))
  have hG'_eq : G' = essentialInterior (G ∪ H) := by
    have h1 : (symmDiff (U₀ \ (A' ∪ B)) ((U₀ \ (A ∪ B)) ∪ (Ioo u v \ B))).Finite := by
      refine (Set.toFinite ({u, v} : Set ℝ)).subset fun x hx ↦ by_contra fun hnot ↦ ?_
      have heq : x ∈ U₀ \ (A' ∪ B) ↔ x ∈ (U₀ \ (A ∪ B)) ∪ (Ioo u v \ B) := by
        by_cases hxI : x ∈ Ioo u v
        · have hxA := hI hxI
          simp [A', hxA, show x ∉ A' from fun h ↦ h.2 ⟨hxI.1.le, hxI.2.le⟩, hxI, hA_sub hxA]
        · have hxIcc : x ∉ Icc u v := fun ⟨h1, h2⟩ ↦ hxI ⟨lt_of_le_of_ne h1 fun h ↦
            hnot (Or.inl h.symm), lt_of_le_of_ne h2 fun h ↦ hnot (Or.inr h)⟩
          simp [hxI, show x ∈ A' ↔ x ∈ A from ⟨(·.1), (⟨·, hxIcc⟩)⟩]
      exact hx.elim (fun h ↦ h.2 (heq.mp h.1)) fun h ↦ h.2 (heq.mpr h.1)
    have h2 : (symmDiff (U₀ \ (A ∪ B)) G).Finite := ((hU₀_fr.union (hA_fr.union hB_fr)).subset
      (frontier_sdiff_subset.trans (union_subset_union_right _ frontier_union_subset'))).subset
      (symmDiff_essentialInterior_subset_frontier _)
    have h3 : (symmDiff (Ioo u v \ B) H).Finite := hB_fr.subset fun x hx ↦ by
      change x ∈ closure B \ interior B; rw [hBo.interior_eq]
      exact hx.elim (fun h ↦ ⟨by_contra fun hcl ↦ h.2 ⟨h.1.1, hcl⟩, h.1.2⟩)
        fun h ↦ False.elim (h.1.2 (subset_closure (by_contra fun hB' ↦ h.2 ⟨h.1.1, hB'⟩)))
    exact essentialInterior_eq_of_symmDiff_finite ((h1.union (h2.union h3)).subset fun _ hx ↦
      (symmDiff_trans_subset hx).elim Or.inl fun h ↦ Or.inr (symmDiff_union_subset h))
  let W := A ∩ B; let W' := A' ∩ B
  have hW_reg : essentialInterior W = W := by rw [essentialInterior_inter, hA_reg, hB_reg]
  have hW_sub : W ⊆ Ioo 0 1 := inter_subset_left.trans (hA_sub.trans hU₀_sub)
  have hW'_reg : essentialInterior W' = W' := by rw [essentialInterior_inter, hA'_reg, hB_reg]
  have hW'_sub : W' ⊆ Ioo 0 1 := inter_subset_left.trans (hA'_sub.trans hU₀_sub)
  have hF_G_fin := essComponents_finite_reg hG_sub hG_fr
  have hF_H_fin := essComponents_finite_reg hH_sub hH_fr
  have hF_G'_fin := essComponents_finite_reg hG'_sub
    (((hU₀_fr.union (hA'_fr.union hB_fr)).subset (frontier_sdiff_subset.trans
      (union_subset_union_right _ frontier_union_subset'))).subset
      (frontier_essentialInterior_subset _))
  have hF_W_fin := essComponents_finite_reg hW_sub
    ((hA_fr.union hB_fr).subset frontier_inter_subset')
  have hF_W'_fin := essComponents_finite_reg hW'_sub
    ((hA'_fr.union hB_fr).subset frontier_inter_subset')
  let F_G := hF_G_fin.toFinset; let F_H := hF_H_fin.toFinset; let F_G' := hF_G'_fin.toFinset
  let F_W := hF_W_fin.toFinset; let F_W' := hF_W'_fin.toFinset
  have hG_le : F_G'.card ≤ F_G.card + F_H.card := by
    let φ : Set ℝ → Set ℝ := fun C ↦ if h : C.Nonempty then connectedComponentIn G' h.choose else ∅
    have hGH_o : IsOpen (G ∪ H) := (hG_reg ▸ isOpen_essentialInterior G).union hHo
    have hGH_sub : G ∪ H ⊆ G' :=
      (hGH_o.interior_eq ▸ interior_subset_essentialInterior (G ∪ H)).trans_eq hG'_eq.symm
    have hcov : F_G' ⊆ F_G.image φ ∪ F_H.image φ := fun K' hK' ↦ by
      have pK' := essComponent_reg_props hG'_reg hG'_sub (hF_G'_fin.mem_toFinset.mp hK')
      obtain ⟨x₀, hx₀⟩ := pK'.ne
      have hx₀_cl : x₀ ∈ closure (G ∪ H) := interior_subset
        (by simpa [hG'_eq, essentialInterior_def, hGH_o.interior_eq] using pK'.sub hx₀)
      obtain ⟨y, hyK', hyGH⟩ := (mem_closure_iff.mp hx₀_cl) K' pK'.isOpen hx₀
      obtain ⟨_, _, hK'_eq⟩ := essComponents_eq_of_regular hG'_reg ▸ hF_G'_fin.mem_toFinset.mp hK'
      have hK'_y : K' = connectedComponentIn G' y := hK'_eq.symm.trans
        (connectedComponentIn_eq (by dsimp only at hK'_eq; rw [hK'_eq]; exact hyK'))
      have hstep {X : Set ℝ} (hX_reg : essentialInterior X = X) (hX_sub : X ⊆ G')
          (FX : Finset (Set ℝ)) (hFX : ∀ C, C ∈ FX ↔ C ∈ essComponents X) (hyX : y ∈ X) :
          K' ∈ FX.image φ := by
        refine Finset.mem_image.mpr ⟨connectedComponentIn X y,
          (hFX _).mpr (essComponents_eq_of_regular hX_reg ▸ ⟨y, hyX, rfl⟩), ?_⟩
        have hne : (connectedComponentIn X y).Nonempty := ⟨y, mem_connectedComponentIn hyX⟩
        simp only [φ, hne, ↓reduceDIte]
        exact (hK'_y.trans (connectedComponentIn_eq (IsPreconnected.subset_connectedComponentIn
          isPreconnected_connectedComponentIn (mem_connectedComponentIn hyX)
          ((connectedComponentIn_subset X y).trans hX_sub) hne.choose_spec))).symm
      exact hyGH.elim
        (fun hyG ↦ Finset.mem_union_left _
          (hstep hG_reg (subset_union_left.trans hGH_sub) F_G (fun _ ↦ hF_G_fin.mem_toFinset) hyG))
        (fun hyH ↦ Finset.mem_union_right _
          (hstep hH_reg (subset_union_right.trans hGH_sub) F_H (fun _ ↦ hF_H_fin.mem_toFinset) hyH))
    exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  let compW : Set ℝ → Set ℝ := fun C' ↦
    if h : C'.Nonempty then connectedComponentIn W h.choose else ∅
  let F_L := F_W'.filter fun C' ↦ ∃ x ∈ C', x < u
  let F_R := F_W'.filter fun C' ↦ ∃ x ∈ C', v < x
  have hW'_sub_W : W' ⊆ W := inter_subset_inter_left B sdiff_subset
  have hW'_cov : F_W' = F_L ∪ F_R := by
    ext C'; simp only [Finset.mem_union, F_L, F_R, Finset.mem_filter]
    refine ⟨fun hC' ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have pC' := essComponent_reg_props hW'_reg hW'_sub (hF_W'_fin.mem_toFinset.mp hC')
    obtain ⟨x, hx⟩ := pC'.ne; have hnot : x ∉ Icc u v := (pC'.sub hx).1.2
    exact (lt_or_ge x u).elim (fun hxu ↦ Or.inl ⟨hC', x, hx, hxu⟩)
      fun hux ↦ Or.inr ⟨hC', x, hx, lt_of_not_ge fun hxv ↦ hnot ⟨hux, hxv⟩⟩
  have hcomp_maps {C' : Set ℝ} (hC' : C' ∈ F_W') : compW C' ∈ F_W := by
    have pC' := essComponent_reg_props hW'_reg hW'_sub (hF_W'_fin.mem_toFinset.mp hC')
    simp only [compW, pC'.ne, ↓reduceDIte]; dsimp only [F_W]
    rw [hF_W_fin.mem_toFinset, essComponents_eq_of_regular hW_reg]
    exact ⟨pC'.ne.choose, hW'_sub_W (pC'.sub pC'.ne.choose_spec), rfl⟩
  have hsub_comp {C' : Set ℝ} (hC' : C' ∈ F_W') : C' ⊆ compW C' := by
    have pC' := essComponent_reg_props hW'_reg hW'_sub (hF_W'_fin.mem_toFinset.mp hC')
    simp only [compW, pC'.ne, ↓reduceDIte]
    exact IsPreconnected.subset_connectedComponentIn (isPreconnected_iff_ordConnected.mpr pC'.ord)
      pC'.ne.choose_spec (pC'.sub.trans hW'_sub_W)
  have hinj_side (F_S : Finset (Set ℝ)) (Q : Set ℝ) (hQ_ord : Q.OrdConnected)
      (hQ_disj : Disjoint Q (Icc u v)) (hF_S_sub : F_S ⊆ F_W')
      (hF_S_mem : ∀ C' ∈ F_S, ∃ x ∈ C', x ∈ Q) : Set.InjOn compW F_S := fun C₁ h1 C₂ h2 heq ↦ by
    have h1F := hF_S_sub (Finset.mem_coe.mp h1); have h2F := hF_S_sub (Finset.mem_coe.mp h2)
    obtain ⟨x₁, hx₁, hx₁Q⟩ := hF_S_mem C₁ (Finset.mem_coe.mp h1)
    obtain ⟨x₂, hx₂, hx₂Q⟩ := hF_S_mem C₂ (Finset.mem_coe.mp h2)
    have hx₁W := hsub_comp h1F hx₁; have hx₂W := heq ▸ hsub_comp h2F hx₂
    have pC := essComponent_reg_props hW_reg hW_sub (hF_W_fin.mem_toFinset.mp (hcomp_maps h1F))
    have hS_sub : compW C₁ ∩ Q ⊆ W' := fun _ ⟨hzC, hzQ⟩ ↦
      ⟨⟨(pC.sub hzC).1, disjoint_left.mp hQ_disj hzQ⟩, (pC.sub hzC).2⟩
    obtain ⟨_, _, rfl⟩ := essComponents_eq_of_regular hW'_reg ▸ hF_W'_fin.mem_toFinset.mp h1F
    obtain ⟨_, _, rfl⟩ := essComponents_eq_of_regular hW'_reg ▸ hF_W'_fin.mem_toFinset.mp h2F
    have hS_conn := isPreconnected_iff_ordConnected.mpr (pC.ord.inter hQ_ord)
    exact (connectedComponentIn_eq ((connectedComponentIn_eq hx₁ ▸
      hS_conn.subset_connectedComponentIn ⟨hx₁W, hx₁Q⟩ hS_sub) ⟨hx₁W, hx₁Q⟩)).trans
      (connectedComponentIn_eq ((connectedComponentIn_eq hx₂ ▸
        hS_conn.subset_connectedComponentIn ⟨hx₂W, hx₂Q⟩ hS_sub) ⟨hx₁W, hx₁Q⟩)).symm
  have hIoo_of_inter {C : Set ℝ} (hC : C ∈ F_L.image compW ∩ F_R.image compW) : Ioo u v ⊆ C := by
    obtain ⟨⟨C₁, hC₁, rfl⟩, ⟨C₂, hC₂, heq⟩⟩ := by simpa only [Finset.mem_inter, Finset.mem_image]
      using hC
    have pC := essComponent_reg_props hW_reg hW_sub
      (hF_W_fin.mem_toFinset.mp (hcomp_maps (Finset.mem_filter.mp hC₁).1))
    obtain ⟨x₁, hx₁, hx₁u⟩ := (Finset.mem_filter.mp hC₁).2
    obtain ⟨x₂, hx₂, hx₂v⟩ := (Finset.mem_filter.mp hC₂).2
    exact fun _ hz ↦ pC.ord.out (hsub_comp (Finset.mem_filter.mp hC₁).1 hx₁)
      (heq ▸ hsub_comp (Finset.mem_filter.mp hC₂).1 hx₂)
      ⟨(hx₁u.trans hz.1).le, (hz.2.trans hx₂v).le⟩
  have hU_sub_W : F_L.image compW ∪ F_R.image compW ⊆ F_W := Finset.union_subset
    (Finset.image_subset_iff.mpr fun _ hC' ↦ hcomp_maps (Finset.mem_filter.mp hC').1)
    (Finset.image_subset_iff.mpr fun _ hC' ↦ hcomp_maps (Finset.mem_filter.mp hC').1)
  have hL_inj : Set.InjOn compW F_L := hinj_side F_L (Iio u) ordConnected_Iio
    (disjoint_left.mpr fun _ h1 h2 ↦ h1.not_ge h2.1) (Finset.filter_subset _ _)
    fun _ h ↦ (Finset.mem_filter.mp h).2
  have hR_inj : Set.InjOn compW F_R := hinj_side F_R (Ioi v) ordConnected_Ioi
    (disjoint_left.mpr fun _ h1 h2 ↦ h1.not_ge h2.2) (Finset.filter_subset _ _)
    fun _ h ↦ (Finset.mem_filter.mp h).2
  have hW'_le_sum : F_W'.card ≤ (F_L.image compW).card + (F_R.image compW).card :=
    (by rw [hW'_cov]; exact Finset.card_union_le _ _ : F_W'.card ≤ F_L.card + F_R.card).trans_eq
      (by rw [Finset.card_image_of_injOn hL_inj, Finset.card_image_of_injOn hR_inj])
  rw [essCompCount_def, essCompCount_def, essCompCount_def, essCompCount_def,
    Set.ncard_eq_toFinset_card _ hF_W'_fin, Set.ncard_eq_toFinset_card _ hF_G'_fin,
    Set.ncard_eq_toFinset_card _ hF_W_fin, Set.ncard_eq_toFinset_card _ hF_G_fin]
  change F_W'.card + F_G'.card ≤ F_W.card + F_G.card + 1
  rcases Nat.eq_zero_or_pos F_H.card with hm0 | hm_pos
  · have hH_empty : H = ∅ := eq_empty_of_forall_notMem fun x hxH ↦ by
      have hm : connectedComponentIn H x ∈ F_H :=
        hF_H_fin.mem_toFinset.mpr (essComponents_eq_of_regular hH_reg ▸ ⟨x, hxH, rfl⟩)
      rw [Finset.card_eq_zero.mp hm0] at hm; exact Finset.notMem_empty _ hm
    have hG'_card : F_G'.card = F_G.card := by
      simp only [F_G', F_G, hG'_eq, hH_empty, union_empty, hG_reg]
    have hI_le1 : (F_L.image compW ∩ F_R.image compW).card ≤ 1 := by
      refine (Finset.card_le_card (t := {connectedComponentIn W ((u + v) / 2)}) fun C hC ↦
        Finset.mem_singleton.mpr ?_).trans_eq (Finset.card_singleton _)
      obtain ⟨_, _, rfl⟩ := essComponents_eq_of_regular hW_reg ▸ hF_W_fin.mem_toFinset.mp
        (hU_sub_W (Finset.mem_union_left _ (Finset.mem_inter.mp hC).1))
      exact connectedComponentIn_eq (hIoo_of_inter hC ⟨by linarith, by linarith⟩)
    have hsum := Finset.card_union_add_card_inter (F_L.image compW) (F_R.image compW)
    have hU_le := Finset.card_le_card hU_sub_W; omega
  · have hH_ne : H.Nonempty := by
      obtain ⟨C, hC⟩ := Finset.card_pos.mp hm_pos
      have pCm := essComponent_reg_props hH_reg hH_sub (hF_H_fin.mem_toFinset.mp hC)
      exact ⟨pCm.ne.choose, pCm.sub pCm.ne.choose_spec⟩
    have hLR_disj : Disjoint (F_L.image compW) (F_R.image compW) := by
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
      obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have pC := essComponent_reg_props hW_reg hW_sub
        (hF_W_fin.mem_toFinset.mp (hU_sub_W (Finset.mem_union_left _ (Finset.mem_inter.mp hC).1)))
      obtain ⟨z₀, hz₀⟩ := hH_ne
      exact hz₀.2 (subset_closure (pC.sub (hIoo_of_inter hC hz₀.1)).2)
    have hW'_le_U : F_W'.card ≤ (F_L.image compW ∪ F_R.image compW).card := by
      rw [Finset.card_union_of_disjoint hLR_disj]; exact hW'_le_sum
    let S_inf := F_H.image sInf
    have hsInf_inj : Set.InjOn sInf (F_H : Set (Set ℝ)) := fun C₁ h1 C₂ h2 heq ↦
      by_contra fun hne ↦ by
        have h1m := hF_H_fin.mem_toFinset.mp (Finset.mem_coe.mp h1)
        have h2m := hF_H_fin.mem_toFinset.mp (Finset.mem_coe.mp h2)
        rcases essComponents_strict_gap hH_reg hH_sub h1m h2m hne with h | h
        · linarith [(essComponent_reg_props hH_reg hH_sub h1m).lt, heq]
        · linarith [(essComponent_reg_props hH_reg hH_sub h2m).lt, heq]
    have hS_card : S_inf.card = F_H.card := Finset.card_image_of_injOn hsInf_inj
    let eH := S_inf.orderEmbOfFin hS_card
    have hH_of_idx (i : Fin F_H.card) : ∃ C ∈ F_H, sInf C = eH i :=
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem S_inf hS_card i)
    let idxH (i : Fin F_H.card) : Set ℝ := (hH_of_idx i).choose
    let K (j : Fin (F_H.card - 1)) : Set ℝ :=
      Ioo (sSup (idxH ⟨j.1, Nat.lt_of_lt_pred j.2⟩))
        (sInf (idxH ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))
    have hK_mem (j : Fin (F_H.card - 1)) : K j ∈ F_W ∧ K j ⊆ Ioo u v ∧
        sSup (K j) = eH ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
      let j₀ : Fin F_H.card := ⟨j.1, Nat.lt_of_lt_pred j.2⟩
      let j₁ : Fin F_H.card := ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
      let H₁ := idxH j₀; let H₂ := idxH j₁
      have hH₁_eq := (hH_of_idx j₀).choose_spec.2; have hH₂_eq := (hH_of_idx j₁).choose_spec.2
      have hH₁_mem := (hH_of_idx j₀).choose_spec.1; have hH₂_mem := (hH_of_idx j₁).choose_spec.1
      have hH₁' := hF_H_fin.mem_toFinset.mp hH₁_mem; have hH₂' := hF_H_fin.mem_toFinset.mp hH₂_mem
      have pH₁ := essComponent_reg_props hH_reg hH_sub hH₁'
      have pH₂ := essComponent_reg_props hH_reg hH_sub hH₂'
      have hinf_lt : sInf H₁ < sInf H₂ :=
        hH₁_eq ▸ hH₂_eq ▸ eH.strictMono (by exact_mod_cast Nat.lt_succ_self j.1)
      have hgap : sSup H₁ < sInf H₂ := (essComponents_strict_gap hH_reg hH_sub hH₁' hH₂'
        (fun h ↦ hinf_lt.ne (congrArg sInf h))).resolve_right fun h ↦ by linarith [pH₁.lt, pH₂.lt]
      have hK_Ioo : K j ⊆ Ioo u v := fun z ⟨hz1, hz2⟩ ↦
        ⟨(le_csInf pH₁.ne fun _ hw ↦ (pH₁.sub hw).1.1.le).trans_lt (pH₁.lt.trans hz1),
          hz2.trans_le (pH₂.lt.le.trans (csSup_le pH₂.ne fun _ hw ↦ (pH₂.sub hw).1.2.le))⟩
      have hK_disj_H : Disjoint (K j) H := by
        rw [disjoint_left]; intro z hzK hzH
        let C_z := connectedComponentIn H z
        have hCz_mem : C_z ∈ F_H :=
          hF_H_fin.mem_toFinset.mpr (essComponents_eq_of_regular hH_reg ▸ ⟨z, hzH, rfl⟩)
        have pCz := essComponent_reg_props hH_reg hH_sub (hF_H_fin.mem_toFinset.mp hCz_mem)
        have hzCz : z ∈ Ioo (sInf C_z) (sSup C_z) := by
          rw [← pCz.eq_Ioo]; exact mem_connectedComponentIn hzH
        obtain ⟨k, hk⟩ := (Finset.range_orderEmbOfFin S_inf hS_card).symm ▸ Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨C_z, hCz_mem, rfl⟩)
        have hk1 : eH k < eH j₁ := by
          change eH k = sInf C_z at hk; rw [hk, ← hH₂_eq]; exact hzCz.1.trans hzK.2
        have hidx := Nat.lt_succ_iff.mp (eH.strictMono.lt_iff_lt.mp hk1)
        rcases Nat.lt_or_eq_of_le hidx with hkj | hkj
        · have hlt_inf : sInf C_z < sInf H₁ := by
            change eH k = sInf C_z at hk; change sInf H₁ = eH j₀ at hH₁_eq
            rw [← hk, hH₁_eq]; exact eH.strictMono (show k < j₀ from hkj)
          exact pH₁.fr_inf.2 (hHo.interior_eq.symm ▸ pCz.sub (pCz.eq_Ioo ▸
            ⟨hlt_inf, pH₁.lt.trans (hzK.1.trans hzCz.2)⟩))
        · have hCz_eq : C_z = H₁ := hsInf_inj (Finset.mem_coe.mpr hCz_mem)
            (Finset.mem_coe.mpr hH₁_mem) (by
              change eH k = sInf C_z at hk; change sInf H₁ = eH j₀ at hH₁_eq
              rw [← hk, hH₁_eq, congrArg eH (Fin.ext hkj : k = j₀)])
          exact hzK.1.not_gt (by rw [hCz_eq] at hzCz; exact hzCz.2)
      have hK_sub_B : K j ⊆ B := by
        rw [← hB_reg, essentialInterior_def, hBo.interior_eq]
        exact interior_maximal (fun z hzK ↦ by_contra fun hnot ↦
          disjoint_left.mp hK_disj_H hzK ⟨hK_Ioo hzK, hnot⟩) isOpen_Ioo
      have hK_sub_W : K j ⊆ W := fun z hz ↦ ⟨hI (hK_Ioo hz), hK_sub_B hz⟩
      let y_j := (sSup H₁ + sInf H₂) / 2
      have hy_K : y_j ∈ K j := ⟨by dsimp [y_j]; linarith, by dsimp [y_j]; linarith⟩
      have hfr_notW {p : ℝ} (hp : p ∈ frontier H) : p ∉ W := fun hW ↦ by
        obtain ⟨z, hzB, hzH⟩ := (mem_closure_iff.mp hp.1) B hBo hW.2
        exact hzH.2 (subset_closure hzB)
      have hK_eq_comp : K j = connectedComponentIn W y_j := by
        refine Subset.antisymm (IsPreconnected.subset_connectedComponentIn
          (isPreconnected_iff_ordConnected.mpr ordConnected_Ioo) hy_K hK_sub_W) fun z hz ↦ ?_
        have hord := isPreconnected_iff_ordConnected.mp
          (isPreconnected_connectedComponentIn (F := W) (x := y_j))
        exact ⟨lt_of_not_ge fun hle ↦ hfr_notW pH₁.fr_sup (connectedComponentIn_subset W y_j
            (hord.out hz (mem_connectedComponentIn (hK_sub_W hy_K)) ⟨hle, hy_K.1.le⟩)),
          lt_of_not_ge fun hle ↦ hfr_notW pH₂.fr_inf (connectedComponentIn_subset W y_j
            (hord.out (mem_connectedComponentIn (hK_sub_W hy_K)) hz ⟨hy_K.2.le, hle⟩))⟩
      refine ⟨hF_W_fin.mem_toFinset.mpr
        (essComponents_eq_of_regular hW_reg ▸ hK_eq_comp ▸ ⟨y_j, hK_sub_W hy_K, rfl⟩), hK_Ioo, ?_⟩
      change sSup (Ioo (sSup H₁) (sInf H₂)) = eH j₁; rw [csSup_Ioo hgap, hH₂_eq]
    have hK_inj : Function.Injective K := fun j₁ j₂ heq ↦ Fin.ext <| by
      have hinj := eH.injective ((congrArg sSup heq ▸ (hK_mem j₁).2.2).symm.trans (hK_mem j₂).2.2)
      have := congrArg Fin.val hinj; dsimp at this; omega
    have hK_disj_U : Disjoint (Finset.univ.image K) (F_L.image compW ∪ F_R.image compW) := by
      rw [Finset.disjoint_left]; intro C hCK hCU
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hCK
      rcases Finset.mem_union.mp hCU with h | h <;>
        obtain ⟨C', hC', hC'_eq⟩ := Finset.mem_image.mp h <;>
        obtain ⟨x, hx, hxb⟩ := (Finset.mem_filter.mp hC').2
      · exact hxb.not_ge ((hK_mem j).2.1 (hC'_eq ▸ hsub_comp (Finset.mem_filter.mp hC').1 hx)).1.le
      · exact hxb.not_ge ((hK_mem j).2.1 (hC'_eq ▸ hsub_comp (Finset.mem_filter.mp hC').1 hx)).2.le
    have hU_card := Finset.card_le_card (Finset.union_subset
      (Finset.image_subset_iff (s := Finset.univ).mpr fun j _ ↦ (hK_mem j).1) hU_sub_W)
    rw [Finset.card_union_of_disjoint hK_disj_U, Finset.card_image_of_injective _ hK_inj,
      Finset.card_fin] at hU_card
    omega

private lemma essCompCount_remove_list {U₀ A B : Set ℝ}
    (hU₀_sub : U₀ ⊆ Ioo 0 1) (hU₀_fr : (frontier U₀).Finite)
    (hA_reg : essentialInterior A = A) (hA_sub : A ⊆ U₀) (hA_fr : (frontier A).Finite)
    (hB_reg : essentialInterior B = B) (hB_fr : (frontier B).Finite)
    (l : List (ℝ × ℝ)) (hl_lt : ∀ p ∈ l, p.1 < p.2) (hl_sub : ∀ p ∈ l, Ioo p.1 p.2 ⊆ A)
    (hl_disj : l.Pairwise fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) :
    let A' := essentialInterior (A \ ⋃ p ∈ l, Ioo p.1 p.2)
    let G := essentialInterior (U₀ \ (A ∪ B))
    let G' := essentialInterior (U₀ \ (A' ∪ B))
    essCompCount (A' ∩ B) + essCompCount G' ≤ essCompCount (A ∩ B) + essCompCount G + l.length := by
  induction l generalizing A with
  | nil =>
    intro A' G G'
    have hA'_eq : A' = A := by dsimp [A']; simp [hA_reg]
    have hG'_eq : G' = G := by dsimp [G', G]; rw [hA'_eq]
    rw [hA'_eq, hG'_eq, List.length_nil, add_zero]
  | cons p l ih =>
    intro A' G G'; have hp_lt := hl_lt p List.mem_cons_self
    have hl_lt' : ∀ q ∈ l, q.1 < q.2 := fun q hq ↦ hl_lt q (List.mem_cons_of_mem p hq)
    have hdisj_Icc : ∀ q ∈ l, Disjoint (Icc p.1 p.2) (Ioo q.1 q.2) := fun q hq ↦ by
      rw [disjoint_left]; intro z hz1 hz2
      rcases le_or_gt p.2 q.1 with h | h; · linarith [hz1.2, hz2.1]
      rcases le_or_gt q.2 p.1 with h' | h'; · linarith [hz1.1, hz2.2]
      let w := (max p.1 q.1 + min p.2 q.2) / 2
      have hlt_w : max p.1 q.1 < min p.2 q.2 := max_lt (lt_min hp_lt h') (lt_min h (hl_lt' q hq))
      have hmw : max p.1 q.1 < w ∧ w < min p.2 q.2 :=
        ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
      exact disjoint_left.mp ((List.pairwise_cons.mp hl_disj).1 q hq)
        ⟨(le_max_left _ _).trans_lt hmw.1, hmw.2.trans_le (min_le_left _ _)⟩
        ⟨(le_max_right _ _).trans_lt hmw.1, hmw.2.trans_le (min_le_right _ _)⟩
    let A₁ := A \ Icc p.1 p.2
    have hstep := essCompCount_add_le_of_remove_Ioo hU₀_sub hU₀_fr hA_reg hA_sub hA_fr hB_reg
      hB_fr hp_lt (hl_sub p List.mem_cons_self)
    have hih := ih (essentialInterior_sdiff_Icc_regular hA_reg hp_lt) (sdiff_subset.trans hA_sub)
      ((hA_fr.union (by rw [frontier_Icc hp_lt.le]; exact Set.toFinite _)).subset
        frontier_sdiff_subset) hl_lt'
      (fun q hq z hz ↦ ⟨hl_sub q (List.mem_cons_of_mem p hq) hz,
        disjoint_right.mp (hdisj_Icc q hq) hz⟩) (List.pairwise_cons.mp hl_disj).2
    have hA'_eq : A' = essentialInterior (A₁ \ ⋃ q ∈ l, Ioo q.1 q.2) := by
      refine essentialInterior_eq_of_symmDiff_finite
        ((Set.toFinite ({p.1, p.2} : Set ℝ)).subset fun x hx ↦ by_contra fun hnot ↦ ?_)
      have heq : x ∈ A \ ⋃ q ∈ p :: l, Ioo q.1 q.2 ↔ x ∈ A₁ \ ⋃ q ∈ l, Ioo q.1 q.2 := by
        simp only [Set.mem_sdiff, mem_iUnion, exists_prop, List.mem_cons, A₁]
        exact ⟨fun ⟨hxA, hno⟩ ↦ ⟨⟨hxA, fun ⟨h1, h2⟩ ↦ hno ⟨p, Or.inl rfl,
            lt_of_le_of_ne h1 fun h ↦ hnot (Or.inl h.symm),
            lt_of_le_of_ne h2 fun h ↦ hnot (Or.inr h)⟩⟩,
            fun ⟨q, hq, hxq⟩ ↦ hno ⟨q, Or.inr hq, hxq⟩⟩,
          fun ⟨⟨hxA, hno1⟩, hno2⟩ ↦ ⟨hxA, fun ⟨q, hq, hxq⟩ ↦
            hq.elim (fun h ↦ hno1 ⟨(h ▸ hxq).1.le, (h ▸ hxq).2.le⟩) fun hq' ↦ hno2 ⟨q, hq', hxq⟩⟩⟩
      exact hx.elim (fun h ↦ h.2 (heq.mp h.1)) fun h ↦ h.2 (heq.mpr h.1)
    dsimp only [A', G, G', A₁] at hstep hih hA'_eq ⊢; rw [hA'_eq, List.length_cons]; omega

/-- **Lemma 6.1 (`paper-ids-bcy.tex:2765–2934`)**: if step `s` is splitting-free, then
`specialSumS P α (s + 1) ≤ specialSumS P α s`. -/
theorem lem61 {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (s : ℕ)
    (hsf : SplittingFreeImages P α s) :
    specialSumS P α (s + 1) ≤ specialSumS P α s := by
  classical
  let cA := P.jumpTargetSquare; let cB := P.origami.σa P.barrierSquare
  let G := extStepSet P α s \ extStepSet P α (s + 1)
  have hG_fu := (extStepSet_isFiniteIntervalUnion P hα0 hα hne s).sdiff
    (extStepSet_isFiniteIntervalUnion P hα0 hα hne (s + 1))
  have hWA_fu := whiteSide_isFiniteIntervalUnion P hα0 hα hne s cA
  have hWB_fu := whiteSide_isFiniteIntervalUnion P hα0 hα hne s cB
  have hWA'_fu := whiteSide_isFiniteIntervalUnion P hα0 hα hne (s + 1) cA
  have hWB'_fu := whiteSide_isFiniteIntervalUnion P hα0 hα hne (s + 1) cB
  let W_A := essentialInterior (whiteSideA P α s); let W_B := essentialInterior (whiteSideB P α s)
  let W_A' := essentialInterior (whiteSideA P α (s + 1))
  let W_B' := essentialInterior (whiteSideB P α (s + 1))
  let U₀ := essentialInterior (extStepSet P α (s + 1))
  have hU₀_sub : U₀ ⊆ Ioo 0 1 := essentialInterior_subset_Ioo_of_subset_Ico
    (extStepSet_isFiniteIntervalUnion P hα0 hα hne (s + 1)).subset_Ico
  have hU₀_fr : (frontier U₀).Finite :=
    (extStepSet_isFiniteIntervalUnion P hα0 hα hne (s + 1)).finite_frontier.subset
      (frontier_essentialInterior_subset _)
  have hWA_sub : W_A ⊆ U₀ := essentialInterior_mono
    (extStepSet_succ_eq_whiteSide_union P hα0 hα hne s ▸ subset_union_left)
  have hWB_sub : W_B ⊆ U₀ := essentialInterior_mono
    (extStepSet_succ_eq_whiteSide_union P hα0 hα hne s ▸ subset_union_right)
  have hG_comp_fin := essComponents_finite hG_fu.subset_Ico hG_fu.finite_frontier
  let F_C := hG_comp_fin.toFinset
  let ImC (C : Set ℝ) := (inducedAB P α) '' ({cA} ×ˢ (C ∩ G))
  have hImC_fu (C : Set ℝ) (hC : C ∈ essComponents G) :
      IsFiniteIntervalUnion (Prod.mk cA ⁻¹' ImC C) ∧
      IsFiniteIntervalUnion (Prod.mk cB ⁻¹' ImC C) := by
    have pC := essComponent_props (isOpen_essentialInterior G)
      (essentialInterior_subset_Ioo_of_subset_Ico hG_fu.subset_Ico) (essComponents_def G ▸ hC)
    have hCG_fu := (IsFiniteIntervalUnion.single pC.ord
      (pC.sub01.trans Ioo_subset_Ico_self)).inter hG_fu
    have him := (hasFiniteIntervalUnionFibers_def _ _).mp
      ((HasFiniteIntervalUnionFibers.singleton_prod cA hCG_fu).image_inducedAB hα0 hα hne
        fun ⟨_, _⟩ ⟨hc, hy⟩ ↦ edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr
          ⟨hc, extStepSet_subset_barrierSet P α s hy.2.1⟩))
    exact ⟨him cA, him cB⟩
  let isSide (cS cO : Sq) (C : Set ℝ) : Prop := ∃ u v : ℝ, u < v ∧
    essentialInterior (Prod.mk cS ⁻¹' ImC C) = Ioo u v ∧
    essentialInterior (Prod.mk cO ⁻¹' ImC C) = ∅
  let F_A := F_C.filter (isSide cA cB); let F_B := F_C \ F_A
  have hF_B_spec : ∀ C ∈ F_B, isSide cB cA C := fun C hC ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter] at hC
    exact (hsf C (hG_comp_fin.mem_toFinset.mp hC.1)).resolve_left fun h ↦ hC.2 ⟨hC.1, h⟩
  let ivOf (cS cO : Sq) (C : Set ℝ) : ℝ × ℝ :=
    if h : isSide cS cO C then (h.choose, h.choose_spec.choose) else (0, 0)
  have hiv_spec {cS cO : Sq} {C : Set ℝ} (h : isSide cS cO C) :
      (ivOf cS cO C).1 < (ivOf cS cO C).2 ∧
      essentialInterior (Prod.mk cS ⁻¹' ImC C) = Ioo (ivOf cS cO C).1 (ivOf cS cO C).2 ∧
      essentialInterior (Prod.mk cO ⁻¹' ImC C) = ∅ ∧
      Ioo (ivOf cS cO C).1 (ivOf cS cO C).2 ⊆
        essentialInterior (Prod.mk cS ⁻¹' ((inducedAB P α) '' ({cA} ×ˢ extStepSet P α s))) := by
    simp only [ivOf, h, ↓reduceDIte]; have hsp := h.choose_spec.choose_spec
    exact ⟨hsp.1, hsp.2.1, hsp.2.2, hsp.2.1 ▸ essentialInterior_mono fun _ ⟨q, ⟨hc, hCG⟩, hzq⟩ ↦
      ⟨q, ⟨hc, hCG.2.1⟩, hzq⟩⟩
  have hbij := bijOn_inducedAB P hα0 hα hne
  have him_disj {C₁ C₂ : Set ℝ} (h1 : C₁ ∈ F_C) (h2 : C₂ ∈ F_C) (hne : C₁ ≠ C₂) :
      Disjoint (ImC C₁) (ImC C₂) := by
    rw [disjoint_left]; rintro r ⟨q₁, ⟨hc₁, hq₁C, hq₁G⟩, hqr₁⟩ ⟨q₂, ⟨hc₂, hq₂C, hq₂G⟩, hqr₂⟩
    have hqq := hbij.injOn
      (edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr
        ⟨hc₁, extStepSet_subset_barrierSet P α s hq₁G.1⟩))
      (edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr
        ⟨hc₂, extStepSet_subset_barrierSet P α s hq₂G.1⟩)) (hqr₁.trans hqr₂.symm)
    exact disjoint_left.mp (essComponents_disjoint_of_ne
      (essComponents_def G ▸ hG_comp_fin.mem_toFinset.mp h1)
      (essComponents_def G ▸ hG_comp_fin.mem_toFinset.mp h2) hne) hq₁C (hqq ▸ hq₂C)
  have hIm_G_sd : (symmDiff ((inducedAB P α) '' ({cA} ×ˢ G)) (⋃ C ∈ F_C, ImC C)).Finite := by
    have hG_sd : (symmDiff G (⋃ C ∈ F_C, (C ∩ G))).Finite := by
      refine hG_fu.finite_frontier.subset fun y hy ↦ ?_
      have heq : ⋃ C ∈ F_C, (C ∩ G) = essentialInterior G ∩ G := by
        ext z; simp only [mem_iUnion, exists_prop, mem_inter_iff]
        exact ⟨fun ⟨C, hC, hzC, hzG⟩ ↦ let ⟨_, _, hCe⟩ := essComponents_def G ▸
            hG_comp_fin.mem_toFinset.mp hC
            ⟨connectedComponentIn_subset _ _ (hCe ▸ hzC), hzG⟩,
          fun ⟨hzU, hzG⟩ ↦ ⟨connectedComponentIn (essentialInterior G) z,
            hG_comp_fin.mem_toFinset.mpr (essComponents_def G ▸ ⟨z, hzU, rfl⟩),
            mem_connectedComponentIn hzU, hzG⟩⟩
      rw [heq] at hy
      exact hy.elim (fun ⟨h1, h2⟩ ↦ symmDiff_essentialInterior_subset_frontier G
        (Or.inl ⟨h1, fun h ↦ h2 ⟨h, h1⟩⟩)) fun ⟨h1, h2⟩ ↦ False.elim (h2 h1.2)
    have him_sd : symmDiff ((inducedAB P α) '' ({cA} ×ˢ G)) (⋃ C ∈ F_C, ImC C) ⊆
        (inducedAB P α) '' ({cA} ×ˢ symmDiff G (⋃ C ∈ F_C, (C ∩ G))) := by
      rw [show (⋃ C ∈ F_C, ImC C) = (inducedAB P α) '' ({cA} ×ˢ ⋃ C ∈ F_C, (C ∩ G)) from by
        ext r; simp only [ImC, mem_iUnion, mem_image, mem_prod, mem_singleton_iff, exists_prop]
        tauto]
      rintro r (⟨⟨q, ⟨hc, hqG⟩, rfl⟩, hnot⟩ | ⟨⟨q, ⟨hc, hqU⟩, rfl⟩, hnot⟩)
      · exact ⟨q, ⟨hc, Or.inl ⟨hqG, fun h ↦ hnot ⟨q, ⟨hc, h⟩, rfl⟩⟩⟩, rfl⟩
      · exact ⟨q, ⟨hc, Or.inr ⟨hqU, fun h ↦ hnot ⟨q, ⟨hc, h⟩, rfl⟩⟩⟩, rfl⟩
    exact (((Set.finite_singleton cA).prod hG_sd).image (inducedAB P α)).subset him_sd
  have hside_prep (cS : Sq)
      (hIm_fu : ∀ C ∈ essComponents G, IsFiniteIntervalUnion (Prod.mk cS ⁻¹' ImC C))
      (F_S : Finset (Set ℝ)) (hFS_sub : F_S ⊆ F_C) (iv : Set ℝ → ℝ × ℝ)
      (hiv_s : ∀ C ∈ F_S, (iv C).1 < (iv C).2 ∧
        essentialInterior (Prod.mk cS ⁻¹' ImC C) = Ioo (iv C).1 (iv C).2 ∧
        Ioo (iv C).1 (iv C).2 ⊆
          essentialInterior (Prod.mk cS ⁻¹' ((inducedAB P α) '' ({cA} ×ˢ extStepSet P α s))))
      (hnot_empty : ∀ C ∈ F_C, C ∉ F_S → essentialInterior (Prod.mk cS ⁻¹' ImC C) = ∅)
      (hWS_fu : IsFiniteIntervalUnion
        (Prod.mk cS ⁻¹' ((inducedAB P α) '' ({cA} ×ˢ extStepSet P α s)))) :
      let W₀ := essentialInterior (Prod.mk cS ⁻¹'
        ((inducedAB P α) '' ({cA} ×ˢ extStepSet P α s)))
      let W₁ := essentialInterior (Prod.mk cS ⁻¹'
        ((inducedAB P α) '' ({cA} ×ˢ extStepSet P α (s + 1))))
      let lp := F_S.toList.map iv
      lp.length = F_S.card ∧ (∀ p ∈ lp, p.1 < p.2) ∧ (∀ p ∈ lp, Ioo p.1 p.2 ⊆ W₀) ∧
        (lp.Pairwise fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) ∧
        W₁ = essentialInterior (W₀ \ ⋃ p ∈ lp, Ioo p.1 p.2) := by
    intro W₀ W₁ lp
    have hsplit : Prod.mk cS ⁻¹' ((inducedAB P α) '' ({cA} ×ˢ extStepSet P α (s + 1))) =
        (Prod.mk cS ⁻¹' ((inducedAB P α) '' ({cA} ×ˢ extStepSet P α s))) \
          (Prod.mk cS ⁻¹' ((inducedAB P α) '' ({cA} ×ˢ G))) := by
      ext y; simp only [mem_preimage, mem_image, Set.mem_sdiff, mem_prod, mem_singleton_iff]
      refine ⟨fun ⟨q, ⟨hc, hqs1⟩, hqy⟩ ↦ ⟨⟨q, ⟨hc, extStepSet_succ_subset P α s hqs1⟩, hqy⟩,
        fun ⟨q', ⟨hc', hq'G⟩, hq'y⟩ ↦ hq'G.2 ((hbij.injOn
          (edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr
            ⟨hc, extStepSet_subset_barrierSet P α (s + 1) hqs1⟩))
          (edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr
            ⟨hc', extStepSet_subset_barrierSet P α s hq'G.1⟩)) (hqy.trans hq'y.symm)) ▸ hqs1)⟩,
        fun ⟨⟨q, ⟨hc, hqs⟩, hqy⟩, hnot⟩ ↦ by_cases (fun hqs1 ↦ ⟨q, ⟨hc, hqs1⟩, hqy⟩)
          fun hno ↦ False.elim (hnot ⟨q, ⟨hc, hqs, hno⟩, hqy⟩)⟩
    have hpre_sd : (symmDiff (Prod.mk cS ⁻¹' ((inducedAB P α) '' ({cA} ×ˢ G)))
        (⋃ C ∈ F_S, Ioo (iv C).1 (iv C).2)).Finite := by
      have h1 : (symmDiff (Prod.mk cS ⁻¹' ((inducedAB P α) '' ({cA} ×ˢ G)))
          (⋃ C ∈ F_C, Prod.mk cS ⁻¹' ImC C)).Finite :=
        (hIm_G_sd.preimage (fun a _ b _ h ↦ (Prod.ext_iff.mp h).2)).subset fun y hy ↦ by
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, fun h ↦ h2 (by simpa using h)⟩
          · exact Or.inr ⟨by simpa using h1, h2⟩
      have hC_sd (C : Set ℝ) (hC : C ∈ F_C) :
          (symmDiff (Prod.mk cS ⁻¹' ImC C)
            (if C ∈ F_S then Ioo (iv C).1 (iv C).2 else ∅)).Finite := by
        have hCm := hG_comp_fin.mem_toFinset.mp hC
        by_cases hCS : C ∈ F_S
        · simpa [hCS] using (hIm_fu C hCm).finite_frontier.subset fun y hy ↦
            ((hiv_s C hCS).2.1 ▸ symmDiff_essentialInterior_subset_frontier _) hy
        · have hsub_empty : symmDiff (Prod.mk cS ⁻¹' ImC C) ∅ ⊆ Prod.mk cS ⁻¹' ImC C :=
            fun _ hy ↦ hy.elim And.left fun h ↦ h.1.elim
          simpa [hCS] using ((hIm_fu C hCm).finite_frontier.subset fun x hx ↦
            symmDiff_essentialInterior_subset_frontier _
              (Or.inl ⟨hx, by rw [hnot_empty C hC hCS]; exact notMem_empty _⟩)).subset
            hsub_empty
      have hU_eq : (⋃ C ∈ F_S, Ioo (iv C).1 (iv C).2) =
          ⋃ C ∈ F_C, (if C ∈ F_S then Ioo (iv C).1 (iv C).2 else ∅) := by
        ext y; simp only [mem_iUnion, exists_prop]
        refine ⟨fun ⟨C, hC, hy⟩ ↦ ⟨C, hFS_sub hC, by simp [hC, hy]⟩, fun ⟨C, _, hy⟩ ↦ ?_⟩
        by_cases hCS : C ∈ F_S
        · exact ⟨C, hCS, by simpa [hCS] using hy⟩
        · simp [hCS] at hy
      have h2 : (symmDiff (⋃ C ∈ F_C, Prod.mk cS ⁻¹' ImC C)
          (⋃ C ∈ F_S, Ioo (iv C).1 (iv C).2)).Finite := by
        rw [hU_eq]; refine (F_C.finite_toSet.biUnion hC_sd).subset fun y hy ↦ ?_
        rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp hy1
        · exact mem_iUnion₂.mpr ⟨C, hC, Or.inl ⟨hyC, fun h ↦ hy2 (mem_iUnion₂.mpr ⟨C, hC, h⟩)⟩⟩
        · exact mem_iUnion₂.mpr ⟨C, hC, Or.inr ⟨hyC, fun h ↦ hy2 (mem_iUnion₂.mpr ⟨C, hC, h⟩)⟩⟩
      exact (h1.union h2).subset symmDiff_trans_subset
    have hdisj_iv {C₁ C₂ : Set ℝ} (h1 : C₁ ∈ F_S) (h2 : C₂ ∈ F_S) (hne : C₁ ≠ C₂) :
        Disjoint (Ioo (iv C₁).1 (iv C₁).2) (Ioo (iv C₂).1 (iv C₂).2) := by
      rw [disjoint_left]; intro y hy1 hy2
      have h1F := hFS_sub h1; have h2F := hFS_sub h2
      have hsd1 := (hIm_fu C₁ (hG_comp_fin.mem_toFinset.mp h1F)).finite_frontier.subset
        ((hiv_s C₁ h1).2.1 ▸ symmDiff_essentialInterior_subset_frontier _)
      have hsd2 := (hIm_fu C₂ (hG_comp_fin.mem_toFinset.mp h2F)).finite_frontier.subset
        ((hiv_s C₂ h2).2.1 ▸ symmDiff_essentialInterior_subset_frontier _)
      obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.inter isOpen_Ioo) y ⟨hy1, hy2⟩
      obtain ⟨z, hz_ball, hz_not⟩ := ball_sdiff_finite_nonempty hr0 (hsd1.union hsd2)
      have hzI := hr hz_ball
      exact disjoint_left.mp (him_disj h1F h2F hne)
        (by_contra fun hzS₁ ↦ hz_not (Or.inl (Or.inr ⟨hzI.1, hzS₁⟩)))
        (by_contra fun hzS₂ ↦ hz_not (Or.inr (Or.inr ⟨hzI.2, hzS₂⟩)))
    have hW₁_eq : W₁ = essentialInterior (W₀ \ ⋃ p ∈ lp, Ioo p.1 p.2) := by
      have hU_lp : (⋃ C ∈ F_S, Ioo (iv C).1 (iv C).2) = ⋃ p ∈ lp, Ioo p.1 p.2 := by
        ext y; simp only [mem_iUnion, exists_prop, lp, List.mem_map, Finset.mem_toList]
        exact ⟨fun ⟨C, hC, hy⟩ ↦ ⟨iv C, ⟨C, hC, rfl⟩, hy⟩,
          fun ⟨_, ⟨C, hC, rfl⟩, hy⟩ ↦ ⟨C, hC, hy⟩⟩
      rw [← hU_lp]; exact essentialInterior_eq_of_symmDiff_finite (hsplit ▸
        ((hWS_fu.finite_frontier.subset (symmDiff_essentialInterior_subset_frontier _)).union
          hpre_sd).subset symmDiff_sdiff_subset)
    refine ⟨by rw [List.length_map, F_S.length_toList],
      fun _ hp ↦ let ⟨_, hC, he⟩ := List.mem_map.mp hp; he ▸ (hiv_s _ (Finset.mem_toList.mp hC)).1,
      fun _ hp ↦
        let ⟨_, hC, he⟩ := List.mem_map.mp hp; he ▸ (hiv_s _ (Finset.mem_toList.mp hC)).2.2,
      ?_, hW₁_eq⟩
    rw [List.pairwise_map]
    exact F_S.nodup_toList.imp_of_mem fun {C₁ C₂} h₁ h₂ hne ↦
      hdisj_iv (Finset.mem_toList.mp h₁) (Finset.mem_toList.mp h₂) hne
  have hsideA := hside_prep cA (fun C hC ↦ (hImC_fu C hC).1) F_A (Finset.filter_subset _ _)
    (ivOf cA cB) (fun _ hC ↦ let h := hiv_spec (Finset.mem_filter.mp hC).2; ⟨h.1, h.2.1, h.2.2.2⟩)
    (fun C hC hnot ↦ (hiv_spec (hF_B_spec C (Finset.mem_sdiff.mpr ⟨hC, hnot⟩))).2.2.1) hWA_fu
  have hsideB := hside_prep cB (fun C hC ↦ (hImC_fu C hC).2) F_B Finset.sdiff_subset
    (ivOf cB cA) (fun C hC ↦ let h := hiv_spec (hF_B_spec C hC); ⟨h.1, h.2.1, h.2.2.2⟩)
    (fun C hC hnot ↦ (hiv_spec (Finset.mem_filter.mp
      (by_contra fun hA ↦ hnot (Finset.mem_sdiff.mpr ⟨hC, hA⟩))).2).2.2.1) hWB_fu
  have hsideA' :
      W_A' = essentialInterior (W_A \ ⋃ p ∈ F_A.toList.map (ivOf cA cB), Ioo p.1 p.2) :=
    by simpa only [W_A, W_A', whiteSideA_def, cA] using hsideA.2.2.2.2
  have hsideB' :
      W_B' = essentialInterior (W_B \ ⋃ p ∈ F_B.toList.map (ivOf cB cA), Ioo p.1 p.2) :=
    by simpa only [W_B, W_B', whiteSideB_def, cA, cB] using hsideB.2.2.2.2
  have hstepA := essCompCount_remove_list (B := W_B) hU₀_sub hU₀_fr (essentialInterior_idem _)
    hWA_sub (hWA_fu.finite_frontier.subset (frontier_essentialInterior_subset _))
    (essentialInterior_idem _) (hWB_fu.finite_frontier.subset (frontier_essentialInterior_subset _))
    (F_A.toList.map (ivOf cA cB)) hsideA.2.1 hsideA.2.2.1 hsideA.2.2.2.1
  dsimp only at hstepA; rw [← hsideA'] at hstepA
  have hstepB := essCompCount_remove_list (B := W_A') hU₀_sub hU₀_fr (essentialInterior_idem _)
    hWB_sub (hWB_fu.finite_frontier.subset (frontier_essentialInterior_subset _))
    (essentialInterior_idem _)
    (hWA'_fu.finite_frontier.subset (frontier_essentialInterior_subset _))
    (F_B.toList.map (ivOf cB cA)) hsideB.2.1 hsideB.2.2.1 hsideB.2.2.2.1
  dsimp only at hstepB
  rw [← hsideB', inter_comm W_B' W_A', inter_comm W_B W_A', union_comm W_B W_A',
    union_comm W_B' W_A'] at hstepB
  dsimp only [W_A, W_B, W_A', W_B'] at hstepA hstepB
  have hsd_ess {X : Set ℝ} (hX : IsFiniteIntervalUnion X) :
      (symmDiff (essentialInterior X) X).Finite :=
    hX.finite_frontier.subset fun _ hx ↦ symmDiff_essentialInterior_subset_frontier _ hx.symm
  have hG_init_count : essCompCount (essentialInterior (U₀ \ (W_A ∪ W_B))) = 0 := by
    have heq_empty : extStepSet P α (s + 1) \ (whiteSideA P α s ∪ whiteSideB P α s) = ∅ := by
      rw [extStepSet_succ_eq_whiteSide_union P hα0 hα hne s, Set.sdiff_self]
    have hsd : (symmDiff (U₀ \ (W_A ∪ W_B)) ∅).Finite := heq_empty ▸
      ((hsd_ess (extStepSet_isFiniteIntervalUnion P hα0 hα hne (s + 1))).union
        ((hsd_ess hWA_fu).union (hsd_ess hWB_fu))).subset
        (symmDiff_sdiff_subset.trans (union_subset_union_right _ symmDiff_union_subset))
    simp only [essentialInterior_eq_of_symmDiff_finite hsd, essCompCount_def, essComponents_def,
      essentialInterior_def, interior_empty, closure_empty, image_empty, Set.ncard_empty]
  have hLHS_eq : specialSumS P α (s + 1) = essCompCount (W_A' ∩ W_B') +
      essCompCount (essentialInterior (U₀ \ (W_A' ∪ W_B'))) := by
    rw [specialSumS_def]
    have h1 : essCompCount (whiteSideA P α (s + 1) ∩ whiteSideB P α (s + 1)) =
        essCompCount (W_A' ∩ W_B') := by
      dsimp only [W_A', W_B']; simp only [essCompCount_def, essComponents_def,
        essentialInterior_inter, essentialInterior_idem]
    have h2 : essCompCount (extStepSet P α (s + 1) \
        (whiteSideA P α (s + 1) ∪ whiteSideB P α (s + 1))) =
        essCompCount (essentialInterior (U₀ \ (W_A' ∪ W_B'))) := by
      rw [essCompCount_regular]
      exact essCompCount_eq_of_symmDiff_finite ((((extStepSet_isFiniteIntervalUnion P hα0 hα hne
        (s + 1)).finite_frontier.subset (symmDiff_essentialInterior_subset_frontier _)).union
        ((hWA'_fu.finite_frontier.subset (symmDiff_essentialInterior_subset_frontier _)).union
          (hWB'_fu.finite_frontier.subset (symmDiff_essentialInterior_subset_frontier _)))).subset
        (symmDiff_sdiff_subset.trans (union_subset_union_right _ symmDiff_union_subset)))
    rw [h1, h2]
  have hRHS_eq : specialSumS P α s = essCompCount (W_A ∩ W_B) + (F_A.card + F_B.card) := by
    rw [specialSumS_def]
    have h1 : essCompCount (whiteSideA P α s ∩ whiteSideB P α s) = essCompCount (W_A ∩ W_B) := by
      dsimp only [W_A, W_B]; simp only [essCompCount_def, essComponents_def,
        essentialInterior_inter, essentialInterior_idem]
    have h2 : essCompCount (extStepSet P α s \ (whiteSideA P α s ∪ whiteSideB P α s)) =
        F_A.card + F_B.card := by
      rw [← extStepSet_sdiff_succ_eq P hα0 hα hne s, essCompCount_def,
        Set.ncard_eq_toFinset_card _ hG_comp_fin]
      change F_C.card = F_A.card + F_B.card
      rw [show F_C = F_A ∪ F_B from by
        ext C; simp only [F_A, F_B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]; tauto,
        Finset.card_union_of_disjoint disjoint_sdiff_self_right]
    rw [h1, h2]
  dsimp only [W_A, W_B, W_A', W_B'] at hG_init_count hLHS_eq hRHS_eq
  rw [hG_init_count, add_zero, hsideA.1] at hstepA; rw [hsideB.1] at hstepB; omega

private lemma subset_or_disjoint_of_disjoint_frontier {I E : Set ℝ}
    (hI : IsPreconnected I) (hdisj : Disjoint I (frontier E)) :
    I ⊆ E ∨ Disjoint I E := by
  have hcov : I ⊆ interior E ∪ (closure E)ᶜ := fun x hx ↦ by
    by_cases hcl : x ∈ closure E
    · exact Or.inl (by_contra fun hint ↦ disjoint_left.mp hdisj hx ⟨hcl, hint⟩)
    · exact Or.inr hcl
  by_cases h1 : (I ∩ interior E).Nonempty
  · left
    intro x hx
    rcases hcov hx with hxi | hxc
    · exact interior_subset hxi
    · obtain ⟨z, _, hzi, hzc⟩ := hI (interior E) (closure E)ᶜ isOpen_interior
        isClosed_closure.isOpen_compl hcov h1 ⟨x, hx, hxc⟩
      exact (hzc (subset_closure (interior_subset hzi))).elim
  · right
    rw [disjoint_left]
    intro x hx hxE
    rcases hcov hx with hxi | hxc
    · exact h1 ⟨x, hx, hxi⟩
    · exact hxc (subset_closure hxE)

/-- Singularity elimination in Lemma 6.1: after finitely many steps `s₀`, no singularity or
splitting point lies in the essential interior of `A_s \ A_{s+1}`, so every step `s ≥ s₀` has
splitting-free images under `inducedAB`. -/
theorem exists_eventually_splittingFreeImages {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, SplittingFreeImages P α s := by
  classical
  obtain ⟨N₀, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  let B_fr : Set ℝ := frontier P.barrierSet
  let S_bad : Set ℝ :=
    B_fr ∪ ⋃ n ∈ Finset.Icc 1 N₀, (fun z : ℝ ↦ Int.fract (z - (n : ℝ) * α)) '' insert 0 B_fr
  have hB_fr_fin : B_fr.Finite := P.barrierFiniteUnion.finite_frontier
  have hS_bad_fin : S_bad.Finite :=
    hB_fr_fin.union ((Finset.Icc 1 N₀).finite_toSet.biUnion fun _ _ ↦ (hB_fr_fin.insert 0).image _)
  let G : ℕ → Set ℝ := fun s ↦ extStepSet P α s \ extStepSet P α (s + 1)
  have hG_disj : Pairwise fun s₁ s₂ ↦ Disjoint (essentialInterior (G s₁))
      (essentialInterior (G s₂)) := by
    intro s₁ s₂ hne_s
    have hdisj_G : G s₁ ∩ G s₂ = ∅ := eq_empty_of_forall_notMem fun x ⟨h1, h2⟩ ↦ by
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · exact h1.2 (extStepSet_antitone P α (Nat.succ_le_of_lt hlt) h2.1)
      · exact h2.2 (extStepSet_antitone P α (Nat.succ_le_of_lt hgt) h1.1)
    rw [Set.disjoint_iff_inter_eq_empty, ← essentialInterior_inter, hdisj_G,
      essentialInterior_def, interior_empty, closure_empty, interior_empty]
  let hitIdx (x : ℝ) : ℕ := if h : ∃ s : ℕ, x ∈ essentialInterior (G s) then h.choose else 0
  let s₀ : ℕ := hS_bad_fin.toFinset.sup hitIdx + 1
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hdisj_bad : Disjoint (essentialInterior (G s)) S_bad := by
    rw [disjoint_left]
    intro x hxGs hxbad
    have hex : ∃ t : ℕ, x ∈ essentialInterior (G t) := ⟨s, hxGs⟩
    have hx_hit : x ∈ essentialInterior (G (hitIdx x)) := by
      simp only [hitIdx, hex, ↓reduceDIte]; exact hex.choose_spec
    have hlt_s : hitIdx x < s :=
      Nat.lt_of_le_of_lt (Finset.le_sup (hS_bad_fin.mem_toFinset.mpr hxbad)) hs
    exact disjoint_left.mp (hG_disj hlt_s.ne) hx_hit hxGs
  rw [splittingFreeImages_def]
  dsimp only
  intro C hC
  have hG_fu := (extStepSet_isFiniteIntervalUnion P hα0 hα hne s).sdiff
    (extStepSet_isFiniteIntervalUnion P hα0 hα hne (s + 1))
  have pC := essComponent_props (isOpen_essentialInterior (G s))
    (essentialInterior_subset_Ioo_of_subset_Ico hG_fu.subset_Ico) (essComponents_def (G s) ▸ hC)
  let a := sInf C; let b := sSup C
  have hab : a < b := pC.lt
  have hC_eq : C = Ioo a b := pC.eq_Ioo
  have hIoo_sub01 : Ioo a b ⊆ Ioo 0 1 := hC_eq ▸ pC.sub01
  have hIoo_disj_bad : Disjoint (Ioo a b) S_bad := hdisj_bad.mono_left (hC_eq ▸ pC.sub)
  have hnot_bad : ∀ n ∈ Finset.Icc 1 N₀, ∀ y ∈ Ioo a b,
      Int.fract (y + (n : ℝ) * α) ∉ insert 0 B_fr := fun n hn y hy hmem ↦ by
    have hy01 : y ∈ Ico 0 1 := Ioo_subset_Ico_self (hIoo_sub01 hy)
    have hrec : Int.fract (Int.fract (y + (n : ℝ) * α) - (n : ℝ) * α) = y := by
      rw [show Int.fract (y + (n : ℝ) * α) - (n : ℝ) * α =
          y + ((-⌊y + (n : ℝ) * α⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr hy01]
    exact disjoint_left.mp hIoo_disj_bad hy
      (Or.inr (mem_iUnion₂.mpr ⟨n, hn, _, hmem, hrec⟩))
  let y_mid : ℝ := (a + b) / 2
  have hym : y_mid ∈ Ioo a b := ⟨by dsimp [y_mid]; linarith, by dsimp [y_mid]; linarith⟩
  have hrigid : ∀ n : ℕ, n ≤ N₀ → ∃ (c_n : Sq) (m_n : ℤ), ∀ y ∈ Ioo a b,
      (origamiEdgeMap P.origami α)^[n] (P.jumpTargetSquare, y) =
        (c_n, y + (n : ℝ) * α - (m_n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨P.jumpTargetSquare, 0, fun y _ ↦ ?_⟩
      simp
    | succ n ih =>
      intro hn1
      obtain ⟨c_n, m_n, h_n⟩ := ih (Nat.le_of_succ_le hn1)
      let t : ℝ := ((n + 1 : ℕ) : ℝ) * α - (m_n : ℝ)
      let k : ℤ := ⌊y_mid + t⌋
      have hfl_const : ∀ y ∈ Ioo a b, ⌊y + t⌋ = k := fun y hy ↦ by
        by_contra hne_fl
        rcases lt_or_gt_of_ne hne_fl with hlt | hgt
        · let y₀ : ℝ := (k : ℝ) - t
          have hle1 : (⌊y + t⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          have hy₀_mem : y₀ ∈ Ioo a b :=
            ⟨lt_trans hy.1 (by dsimp [y₀]; linarith [Int.lt_floor_add_one (y + t)]),
              lt_of_le_of_lt (by dsimp [y₀]; linarith [Int.floor_le (y_mid + t)]) hym.2⟩
          have hfr0 : Int.fract (y₀ + ((n + 1 : ℕ) : ℝ) * α) = 0 := by
            rw [show y₀ + ((n + 1 : ℕ) : ℝ) * α = ((k + m_n : ℤ) : ℝ) by
              dsimp [y₀, t]; push_cast; ring, Int.fract_intCast]
          exact hnot_bad (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, hn1⟩) y₀ hy₀_mem
            (hfr0 ▸ mem_insert 0 B_fr)
        · let y₀ : ℝ := ((k + 1 : ℤ) : ℝ) - t
          have hle1 : ((k + 1 : ℤ) : ℝ) ≤ (⌊y + t⌋ : ℝ) := by
            exact_mod_cast Int.add_one_le_iff.mpr hgt
          have hy₀_mem : y₀ ∈ Ioo a b :=
            ⟨lt_trans hym.1 (by dsimp [y₀]; push_cast; linarith [Int.lt_floor_add_one (y_mid + t)]),
              lt_of_le_of_lt (by dsimp [y₀]; linarith [Int.floor_le (y + t)]) hy.2⟩
          have hfr0 : Int.fract (y₀ + ((n + 1 : ℕ) : ℝ) * α) = 0 := by
            rw [show y₀ + ((n + 1 : ℕ) : ℝ) * α = ((k + 1 + m_n : ℤ) : ℝ) by
              dsimp [y₀, t]; push_cast; ring, Int.fract_intCast]
          exact hnot_bad (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, hn1⟩) y₀ hy₀_mem
            (hfr0 ▸ mem_insert 0 B_fr)
      refine ⟨P.origami.σa ((P.origami.σb ^ k.toNat) c_n), m_n + k, fun y hy ↦ ?_⟩
      rw [Function.iterate_succ_apply', h_n y hy, origamiEdgeMap_def]
      have harg : y + (n : ℝ) * α - (m_n : ℝ) + α = y + t := by dsimp [t]; push_cast; ring
      rw [harg, hfl_const y hy]
      refine Prod.ext rfl ?_
      rw [Int.fract, hfl_const y hy]
      dsimp [t]; push_cast; ring
  have hmem_const : ∀ n ∈ Finset.Icc 1 N₀, ∀ y ∈ Ioo a b,
      ((origamiEdgeMap P.origami α)^[n] (P.jumpTargetSquare, y) ∈ edgeSetAB P ↔
       (origamiEdgeMap P.origami α)^[n] (P.jumpTargetSquare, y_mid) ∈ edgeSetAB P) := by
    intro n hn y hy
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    obtain ⟨c_n, m_n, h_n⟩ := hrigid n (Finset.mem_Icc.mp hn).2
    let δ : ℝ := (n : ℝ) * α - (m_n : ℝ)
    have hdisj_fr : Disjoint (Ioo (a + δ) (b + δ)) B_fr := by
      rw [disjoint_left]
      intro z hz hzfr
      have hyz : z - δ ∈ Ioo a b := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn1)
      have hzI : z ∈ Ico 0 1 := by
        have hstep := origamiEdgeMap_snd_mem_Ico P.origami α
          ((origamiEdgeMap P.origami α)^[j] (P.jumpTargetSquare, z - δ))
        rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) j,
          h_n (z - δ) hyz] at hstep
        dsimp only [δ] at hstep
        exact ⟨by linarith [hstep.1], by linarith [hstep.2]⟩
      have hz_eq : Int.fract ((z - δ) + ((j + 1 : ℕ) : ℝ) * α) = z := by
        rw [show (z - δ) + ((j + 1 : ℕ) : ℝ) * α = z + (m_n : ℝ) by dsimp [δ]; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr hzI]
      exact hnot_bad (j + 1) hn (z - δ) hyz (by rw [hz_eq]; exact mem_insert_of_mem 0 hzfr)
    have hy_in : y + δ ∈ Ioo (a + δ) (b + δ) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hym_in : y_mid + δ ∈ Ioo (a + δ) (b + δ) := ⟨by linarith [hym.1], by linarith [hym.2]⟩
    have hB_iff : y + δ ∈ P.barrierSet ↔ y_mid + δ ∈ P.barrierSet := by
      rcases subset_or_disjoint_of_disjoint_frontier
          (isPreconnected_iff_ordConnected.mpr ordConnected_Ioo) hdisj_fr with hsub | hdisj
      · exact ⟨fun _ ↦ hsub hym_in, fun _ ↦ hsub hy_in⟩
      · exact ⟨fun h ↦ (disjoint_left.mp hdisj hy_in h).elim,
          fun h ↦ (disjoint_left.mp hdisj hym_in h).elim⟩
    rw [h_n y hy, h_n y_mid hym, mem_edgeSetAB_iff, mem_edgeSetAB_iff]
    exact and_congr_right fun _ ↦ by simpa [δ, add_sub_assoc] using hB_iff
  let n_star : ℕ :=
    firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) (P.jumpTargetSquare, y_mid)
  have hmid_ret := hfwd (P.jumpTargetSquare, y_mid) (Ioo_subset_Ico_self (hIoo_sub01 hym))
  have hn_star_mem : n_star ∈ Finset.Icc 1 N₀ := Finset.mem_Icc.mpr ⟨hmid_ret.1, hmid_ret.2.1⟩
  have hfr_const : ∀ y ∈ Ioo a b,
      firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) (P.jumpTargetSquare, y) =
        n_star := fun y hy ↦ by
    have hy_ret := hfwd (P.jumpTargetSquare, y) (Ioo_subset_Ico_self (hIoo_sub01 hy))
    let n_y := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) (P.jumpTargetSquare, y)
    have hle1 : n_y ≤ n_star := Nat.sInf_le
      (s := { k : ℕ | 1 ≤ k ∧ (origamiEdgeMap P.origami α)^[k] (P.jumpTargetSquare, y) ∈
        edgeSetAB P })
      ⟨hmid_ret.1, (hmem_const n_star hn_star_mem y hy).mpr hmid_ret.2.2⟩
    have hle2 : n_star ≤ n_y := Nat.sInf_le
      (s := { k : ℕ | 1 ≤ k ∧ (origamiEdgeMap P.origami α)^[k] (P.jumpTargetSquare, y_mid) ∈
        edgeSetAB P })
      ⟨hy_ret.1, (hmem_const n_y (Finset.mem_Icc.mpr ⟨hy_ret.1, hy_ret.2.1⟩) y hy).mp hy_ret.2.2⟩
    exact le_antisymm hle1 hle2
  obtain ⟨c_out, m_out, h_out⟩ := hrigid n_star hmid_ret.2.1
  let δ_out : ℝ := (n_star : ℝ) * α - (m_out : ℝ)
  have hind_eq : ∀ y ∈ Ioo a b,
      inducedAB P α (P.jumpTargetSquare, y) = (c_out, y + δ_out) := fun y hy ↦ by
    rw [inducedAB_def, hfr_const y hy, h_out y hy]
    exact Prod.ext rfl (by dsimp [δ_out]; ring)
  have hc_out_cases : c_out = P.jumpTargetSquare ∨ c_out = P.origami.σa P.barrierSquare := by
    have hAB := hmid_ret.2.2
    rw [show firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P)
        (P.jumpTargetSquare, y_mid) = n_star from rfl, h_out y_mid hym] at hAB
    exact (mem_edgeSetAB_iff.mp hAB).1
  let ImC := (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ (C ∩ G s))
  have hpre_out : essentialInterior (Prod.mk c_out ⁻¹' ImC) = Ioo (a + δ_out) (b + δ_out) := by
    have hC_sdiff_fin : (C \ G s).Finite := hG_fu.finite_frontier.subset fun y ⟨hyC, hyG⟩ ↦
      symmDiff_essentialInterior_subset_frontier (G s) (Or.inr ⟨pC.sub hyC, hyG⟩)
    have hsd_fin : (symmDiff (Prod.mk c_out ⁻¹' ImC) (Ioo (a + δ_out) (b + δ_out))).Finite := by
      refine (hC_sdiff_fin.image (· + δ_out)).subset fun z hz ↦ ?_
      rcases hz with ⟨⟨⟨c, y⟩, ⟨hc, hyC, hyG⟩, hqz⟩, hnot⟩ | ⟨hzI, hnot⟩
      · have hc' : c = P.jumpTargetSquare := mem_singleton_iff.mp hc
        have hyeq : inducedAB P α (c, y) = (c_out, y + δ_out) := by
          rw [hc']; exact hind_eq y (hC_eq ▸ hyC)
        have hzy : z = y + δ_out := (Prod.ext_iff.mp (hyeq.symm.trans hqz)).2.symm
        have hyI : y ∈ Ioo a b := hC_eq ▸ hyC
        exact (hnot ⟨by linarith [hyI.1], by linarith [hyI.2]⟩).elim
      · refine ⟨z - δ_out, ⟨hC_eq ▸ ⟨by linarith [hzI.1], by linarith [hzI.2]⟩, fun hyG ↦ hnot ?_⟩,
          sub_add_cancel z δ_out⟩
        refine ⟨(P.jumpTargetSquare, z - δ_out),
          ⟨rfl, hC_eq ▸ ⟨by linarith [hzI.1], by linarith [hzI.2]⟩, hyG⟩, ?_⟩
        rw [hind_eq (z - δ_out) ⟨by linarith [hzI.1], by linarith [hzI.2]⟩, sub_add_cancel]
    rw [essentialInterior_eq_of_symmDiff_finite hsd_fin, essentialInterior_Ioo]
  have hpre_other (c_other : Sq) (hne_c : c_other ≠ c_out) :
      essentialInterior (Prod.mk c_other ⁻¹' ImC) = ∅ := by
    have hemp : Prod.mk c_other ⁻¹' ImC = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨⟨c, y⟩, ⟨hc, hyC, _⟩, hqz⟩ ↦ by
      have hc' : c = P.jumpTargetSquare := mem_singleton_iff.mp hc
      rw [hc', hind_eq y (hC_eq ▸ hyC)] at hqz
      exact hne_c (Prod.ext_iff.mp hqz).1.symm
    rw [hemp, essentialInterior_def, interior_empty, closure_empty, interior_empty]
  rcases hc_out_cases with rfl | rfl
  · exact Or.inl ⟨a + δ_out, b + δ_out, by linarith, hpre_out,
      hpre_other _ P.distinctVertEdge.symm⟩
  · exact Or.inr ⟨a + δ_out, b + δ_out, by linarith, hpre_out,
      hpre_other _ P.distinctVertEdge⟩

/-- Uniform bound in Lemma 6.1: there exists `c₁ ≥ 1` such that `specialSumS P α s ≤ c₁` for every
`s : ℕ`. -/
theorem lem61_bound {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    ∃ c₁ : ℕ, 1 ≤ c₁ ∧ ∀ s : ℕ, specialSumS P α s ≤ c₁ := by
  obtain ⟨s₀, hsf⟩ := exists_eventually_splittingFreeImages P hα0 hα hne
  have hge (k : ℕ) : specialSumS P α (s₀ + k) ≤ specialSumS P α s₀ := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (lem61 P hα0 hα hne (s₀ + k) (hsf (s₀ + k) (Nat.le_add_right s₀ k))).trans ih
  let c₁ := max 1 ((Finset.range (s₀ + 1)).sup (specialSumS P α))
  refine ⟨c₁, le_max_left _ _, fun s ↦ ?_⟩
  rcases le_or_gt s s₀ with hle | hgt
  · exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans (le_max_right _ _)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hgt.le
    rw [hk]
    exact (hge k).trans ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self s₀))).trans
      (le_max_right _ _))

end Lemma61

end Papers.arxiv_2404_00078
