module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2406_09886.ArcsineLaw
public import Papers.arxiv_2406_09886.LevyOccupation
public import Papers.arxiv_2406_09886.Sampling

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Poisson Sampling Laplace Formula (`eqn:F`)

This module formalizes the Poisson sampling Laplace identity (`eqn:F`) from Section 2.2.1
(lines 732–765) of Aurzada–Döring–Pitters (`arXiv:2406.09886`), under standard Lean axioms:

- `Papers.«arxiv-2406.09886».poisson_sampling_laplace_eq`: expresses the Laplace transform
  `∫_0^∞ e^{-qt} 𝔼[A_t^m] dt` of the `m`-th moment of the occupation time `A_t = ∫_0^t 1_S(X_s) ds`
  of any jointly measurable real-valued stochastic process `X` as
  `(m! / q^{m+1}) ℙ(X_{T_1} ∈ S, …, X_{T_m} ∈ S)` where `T_k = ∑_{i ≤ k} e_i` are partial sums
  of i.i.d. `Exp(q)` inter-arrival times.

## Source correspondence

- `occupation_time.tex`: Section 2.2.1 (`eqn:F`, lines 732–765).

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_09886

section PoissonSampling

private def partialSums (m : ℕ) (e : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ k), e i

private def partialDiffs (m : ℕ) (s : Fin m → ℝ) (k : Fin m) : ℝ :=
  if hk : k.val = 0 then s k else s k - s ⟨k.val - 1, by omega⟩

private lemma partialDiffs_partialSums (m : ℕ) (e : Fin m → ℝ) :
    partialDiffs m (partialSums m e) = e := by
  ext k
  dsimp only [partialDiffs, partialSums]
  split_ifs with hk
  · have hfilt : Finset.univ.filter (· ≤ k) = {k} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]; omega
    simp [hfilt]
  · let p : Fin m := ⟨k.val - 1, by omega⟩
    have hfilt : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· ≤ p)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def, p]; omega
    have hnot : k ∉ Finset.univ.filter (· ≤ p) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, p]; omega
    rw [hfilt, Finset.sum_insert hnot, add_sub_cancel_right]

private lemma partialSums_partialDiffs (m : ℕ) (s : Fin m → ℝ) :
    partialSums m (partialDiffs m s) = s := by
  cases m with
  | zero => ext k; exact k.elim0
  | succ m =>
    ext k
    induction k using Fin.induction with
    | zero =>
      have hfilt : Finset.univ.filter (· ≤ (0 : Fin (m + 1))) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.le_def, Fin.val_zero]; omega
      simp only [partialSums, hfilt, Finset.sum_singleton, partialDiffs, Fin.val_zero]
      exact dite_eq_left rfl
    | succ i ih =>
      have hfilt : Finset.univ.filter (· ≤ i.succ) =
          insert i.succ (Finset.univ.filter (· ≤ i.castSucc)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
      have hnot : i.succ ∉ Finset.univ.filter (· ≤ i.castSucc) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
          Fin.val_succ, Fin.val_castSucc]; omega
      change ∑ j ∈ Finset.univ.filter (· ≤ i.succ), partialDiffs (m + 1) s j = s i.succ
      rw [hfilt, Finset.sum_insert hnot]
      change partialDiffs (m + 1) s i.succ +
          partialSums (m + 1) (partialDiffs (m + 1) s) i.castSucc = s i.succ
      rw [ih]; dsimp only [partialDiffs, Fin.val_succ]
      rw [dite_eq_right (Nat.succ_ne_zero _),
        show (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = i.castSucc by
          ext; simp [Fin.castSucc]]
      ring

private def partialSumsEquiv (m : ℕ) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) where
  toFun := partialSums m
  invFun := partialDiffs m
  left_inv := partialDiffs_partialSums m
  right_inv := partialSums_partialDiffs m
  measurable_toFun := Measurable.of_eval (f := partialSums m) fun k ↦
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  measurable_invFun := Measurable.of_eval (f := partialDiffs m) fun k ↦ by
    dsimp only [partialDiffs]; split_ifs
    · exact measurable_pi_apply k
    · exact (measurable_pi_apply k).sub (measurable_pi_apply _)

private lemma measurePreserving_add_snd {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [SigmaFinite ν] {c : β → ℝ} (hc : Measurable c) :
    MeasurePreserving (fun p : ℝ × β ↦ (p.1 + c p.2, p.2)) (volume.prod ν) (volume.prod ν) := by
  have hm : Measurable (fun p : ℝ × β ↦ (p.1 + c p.2, p.2)) :=
    (measurable_fst.add (hc.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hs.preimage hm),
    ← lintegral_indicator_one hs,
    lintegral_prod_symm (fun p : ℝ × β ↦ ((fun q : ℝ × β ↦ (q.1 + c q.2, q.2)) ⁻¹' s).indicator 1 p)
      (measurable_const.indicator (hs.preimage hm)).aemeasurable,
    lintegral_prod_symm (fun p : ℝ × β ↦ s.indicator 1 p)
      (measurable_const.indicator hs).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (c y)
  have hcomp := hmp.lintegral_comp_emb
    (Homeomorph.addRight (c y)).isClosedEmbedding.measurableEmbedding
    (fun u ↦ s.indicator 1 (u, y))
  refine Eq.trans ?_ hcomp
  refine lintegral_congr fun u ↦ ?_
  by_cases hmem : (u + c y, y) ∈ s
  · have hmem' : (u, y) ∈ (fun q : ℝ × β ↦ (q.1 + c q.2, q.2)) ⁻¹' s := hmem
    simp [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
  · have hmem' : (u, y) ∉ (fun q : ℝ × β ↦ (q.1 + c q.2, q.2)) ⁻¹' s := hmem
    simp [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]

private lemma measurePreserving_partialSumsEquiv (m : ℕ) :
    MeasurePreserving (partialSumsEquiv m)
      (Measure.pi fun _ : Fin m ↦ volume) (Measure.pi fun _ : Fin m ↦ volume) := by
  induction m with
  | zero =>
    have hEq : (partialSumsEquiv 0 : (Fin 0 → ℝ) → (Fin 0 → ℝ)) = id :=
      funext fun _ ↦ funext fun k ↦ k.elim0
    rw [hEq]; exact MeasurePreserving.id _
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ))
      (Fin.last m)
    let c : (Fin m → ℝ) → ℝ := fun y ↦ ∑ j : Fin m, y j
    have hc : Measurable c := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    let S : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ) := fun p ↦ (p.1 + c p.2, p.2)
    have hS := measurePreserving_add_snd (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) hc
    have hprod := (MeasurePreserving.id (volume : Measure ℝ)).prod ih
    have hcomp : (partialSumsEquiv (m + 1) : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) =
        e.symm ∘ (Prod.map id (partialSumsEquiv m)) ∘ S ∘ e := by
      ext y k
      change partialSums (m + 1) y k =
        (Fin.last m).insertNth (α := fun _ ↦ ℝ)
          (y (Fin.last m) + c ((Fin.last m).removeNth y))
          (partialSums m ((Fin.last m).removeNth y)) k
      refine k.lastCases ?_ fun i ↦ ?_
      · rw [Fin.insertNth_apply_same]
        change (∑ j ∈ Finset.univ.filter (· ≤ Fin.last m), y j) =
          y (Fin.last m) + ∑ j : Fin m, y ((Fin.last m).succAbove j)
        rw [show Finset.univ.filter (· ≤ Fin.last m) = Finset.univ from
            Finset.filter_true_of_mem fun _ _ ↦ Fin.le_last _,
          Fin.sum_univ_castSucc]
        simp [Fin.succAbove_last, add_comm]
      · rw [show i.castSucc = (Fin.last m).succAbove i by simp [Fin.succAbove_last],
          Fin.insertNth_apply_succAbove]
        change (∑ j ∈ Finset.univ.filter (· ≤ (Fin.last m).succAbove i), y j) =
          ∑ j ∈ Finset.univ.filter (· ≤ i), y ((Fin.last m).succAbove j)
        refine (Finset.sum_bij (fun (j : Fin m) _ ↦ (Fin.last m).succAbove j)
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAbove_last] at hj ⊢
            exact Fin.castSucc_le_castSucc_iff.mpr hj)
          (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
          (fun a ha ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAbove_last] at ha
            have hlt : a < Fin.last m := ha.trans_lt (Fin.castSucc_lt_last i)
            refine ⟨⟨a.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simpa [Fin.le_def] using ha
            · ext; simp [Fin.succAbove_last])
          (fun _ _ ↦ rfl)).symm
    rw [hcomp]; exact he.symm.comp (hprod.comp (hS.comp he))

private lemma lintegral_pi_Ioi_eq_indicator {m : ℕ} (F : (Fin m → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ s, F s ∂(Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Ioi (0 : ℝ))) =
      ∫⁻ s, (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)).indicator F s
        ∂(Measure.pi fun _ : Fin m ↦ volume) := by
  induction m with
  | zero =>
    have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ : Fin 0 ↦ Set.Ioi (0 : ℝ) := by
      ext x; simp
    rw [lintegral_unique, lintegral_unique, ← hu, Set.indicator_univ]; simp
  | succ m ih =>
    let μIoi := volume.restrict (Set.Ioi (0 : ℝ))
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have he₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μIoi) 0).symm
    have he₂ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0).symm
    rw [← he₁.lintegral_comp_emb e.measurableEmbedding,
      ← he₂.lintegral_comp_emb e.measurableEmbedding,
      lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦ F (e p)) (hF.comp e.measurable).aemeasurable,
      lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦
          (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Ioi (0 : ℝ)).indicator F (e p))
        (((hF.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)).comp
          e.measurable).aemeasurable)]
    have hsplit (a : ℝ) (y : Fin m → ℝ) :
        (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Ioi (0 : ℝ)).indicator F (e (a, y)) =
          (Set.Ioi (0 : ℝ)).indicator
            (fun r ↦ (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)).indicator
              (fun z ↦ F (e (r, z))) y) a := by
      have hmem : e (a, y) ∈ Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioi (0 : ℝ)) ↔
          a ∈ Set.Ioi (0 : ℝ) ∧ y ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) := by
        simp only [Set.mem_univ_pi, Fin.forall_fin_succ]
        refine ⟨fun ⟨ha, hy⟩ ↦ ⟨by simpa [e] using ha, fun j ↦ by simpa [e] using hy j⟩,
          fun ⟨ha, hy⟩ ↦ ⟨by simpa [e] using ha, fun j ↦ by simpa [e] using hy j⟩⟩
      by_cases ha : a ∈ Set.Ioi (0 : ℝ) <;>
        by_cases hy : y ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ))
      · simp [Set.indicator_of_mem (hmem.mpr ⟨ha, hy⟩), Set.indicator_of_mem ha,
          Set.indicator_of_mem hy]
      · have hn : e (a, y) ∉ Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioi (0 : ℝ)) := by
          rw [hmem]; exact fun h ↦ hy h.2
        simp [Set.indicator_of_notMem hn, Set.indicator_of_mem ha, Set.indicator_of_notMem hy]
      · have hn : e (a, y) ∉ Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioi (0 : ℝ)) := by
          rw [hmem]; exact fun h ↦ ha h.1
        simp [Set.indicator_of_notMem hn, Set.indicator_of_notMem ha]
      · have hn : e (a, y) ∉ Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioi (0 : ℝ)) := by
          rw [hmem]; exact fun h ↦ ha h.1
        simp [Set.indicator_of_notMem hn, Set.indicator_of_notMem ha]
    simp_rw [hsplit]
    rw [setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦
      ih (fun z ↦ F (e (a, z)))
        (hF.comp (e.measurable.comp (measurable_const.prodMk measurable_id)))]
    rw [← lintegral_indicator measurableSet_Ioi
      (fun a ↦ ∫⁻ y, (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)).indicator
        (fun z ↦ F (e (a, z))) y ∂(Measure.pi fun _ : Fin m ↦ volume))]
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : a ∈ Set.Ioi (0 : ℝ)
    · simp [Set.indicator_of_mem ha]
    · simp [Set.indicator_of_notMem ha]

private lemma ae_pairwise_ne_pi_Ioi (m : ℕ) :
    ∀ᵐ s ∂(Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Ioi (0 : ℝ))),
      Pairwise fun i j : Fin m ↦ s i ≠ s j := by
  let μIoi := volume.restrict (Set.Ioi (0 : ℝ))
  have hpair (i j : Fin m) (hij : i ≠ j) : ∀ᵐ s ∂(Measure.pi fun _ : Fin m ↦ μIoi), s i ≠ s j := by
    cases m with
    | zero => exact i.elim0
    | succ m =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μIoi) i
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
      rw [ae_iff]
      have hset : {s : Fin (m + 1) → ℝ | ¬ s i ≠ s (i.succAbove k)} =
          e ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = p.2 k} := by
        ext s; simp only [ne_eq, not_not, Set.mem_ofPred_eq, Set.mem_preimage]; rfl
      have hmeas_eq : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 k} :=
        measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
      rw [hset, he.measure_preimage hmeas_eq.nullMeasurableSet, Measure.prod_apply_symm hmeas_eq]
      have hnull (y : Fin m → ℝ) : μIoi ((Prod.mk · y) ⁻¹' {p | p.1 = p.2 k}) = 0 := by
        have hsub : (Prod.mk · y) ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = p.2 k} = {y k} := by
          ext r; simp
        rw [hsub]; refine le_antisymm ?_ zero_le
        calc μIoi {y k} ≤ volume {y k} := Measure.restrict_le_self _
          _ = 0 := Real.volume_singleton
      simp only [hnull, lintegral_zero]
  filter_upwards [ae_all_iff.mpr fun p : {p : Fin m × Fin m // p.1 ≠ p.2} ↦
    hpair p.1.1 p.1.2 p.2] with s hs
  intro i j hij; exact hs ⟨(i, j), hij⟩

private lemma strictMono_comp_perm_disjoint {m : ℕ} {σ τ : Equiv.Perm (Fin m)} (hst : σ ≠ τ)
    {s : Fin m → ℝ} (hσ : StrictMono (s ∘ σ)) (hτ : StrictMono (s ∘ τ)) : False := by
  have hstep : ∀ k : ℕ, ∀ hk : k < m, σ ⟨k, hk⟩ = τ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk; by_contra hne
      let i : Fin m := ⟨k, hk⟩
      obtain ⟨j₁, hj₁⟩ := τ.surjective (σ i)
      obtain ⟨j₂, hj₂⟩ := σ.surjective (τ i)
      have hj₁_gt : i < j₁ := by
        rcases lt_trichotomy i j₁ with h | rfl | h
        · exact h
        · exact absurd hj₁ (Ne.symm hne)
        · exact absurd hj₁ (by
            have hprev := ih j₁.val h j₁.isLt
            rw [← hprev]; exact σ.injective.ne (Fin.ne_of_gt h).symm)
      have hj₂_gt : i < j₂ := by
        rcases lt_trichotomy i j₂ with h | rfl | h
        · exact h
        · exact absurd hj₂.symm (Ne.symm hne)
        · exact absurd hj₂ (by
            have hprev := ih j₂.val h j₂.isLt
            rw [hprev]; exact τ.injective.ne (Fin.ne_of_gt h).symm)
      have hlt₁ : s (τ i) < s (σ i) := by rw [← hj₁]; exact hτ hj₁_gt
      have hlt₂ : s (σ i) < s (τ i) := by rw [← hj₂]; exact hσ hj₂_gt
      linarith
  exact hst (Equiv.ext fun i ↦ hstep i.val i.isLt)

private lemma lintegral_pi_expMeasure {m : ℕ} {q : ℝ} (hq : 0 < q)
    (F : (Fin m → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ e, F e ∂(Measure.pi fun _ : Fin m ↦ expMeasure q) =
      ENNReal.ofReal (q ^ m) *
        ∫⁻ e, ENNReal.ofReal (Real.exp (-(q * ∑ i : Fin m, e i))) * F e
          ∂(Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Ioi (0 : ℝ))) := by
  have : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  induction m with
  | zero => rw [lintegral_unique, lintegral_unique]; simp
  | succ m ih =>
    let μIoi := volume.restrict (Set.Ioi (0 : ℝ))
    have hq_nn : (0 : ℝ) ≤ q := hq.le
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have he₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ expMeasure q) 0).symm
    have he₂ := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μIoi) 0).symm
    rw [← he₁.lintegral_comp_emb e.measurableEmbedding,
      ← he₂.lintegral_comp_emb e.measurableEmbedding,
      lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦ F (e p)) (hF.comp e.measurable).aemeasurable]
    have hprod_sum (a : ℝ) (y : Fin m → ℝ) :
        ∑ i : Fin (m + 1), e (a, y) i = a + ∑ j : Fin m, y j := by
      rw [Fin.sum_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hexp (a : ℝ) (y : Fin m → ℝ) :
        ENNReal.ofReal (Real.exp (-(q * ∑ i : Fin (m + 1), e (a, y) i))) =
          ENNReal.ofReal (Real.exp (-(q * a))) *
            ENNReal.ofReal (Real.exp (-(q * ∑ j : Fin m, y j))) := by
      rw [hprod_sum, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    let ν := Measure.pi fun _ : Fin m ↦ expMeasure q
    have hLHS : (∫⁻ a, ∫⁻ y, F (e (a, y)) ∂ν ∂expMeasure q) =
        ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-(q * a))) *
          ∫⁻ y, F (e (a, y)) ∂ν := by
      rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi q]
      change ∫⁻ a, ∫⁻ y, F (e (a, y)) ∂ν
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun x ↦ ENNReal.ofReal (exponentialPDFReal q x))) = _
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (g := fun a ↦ ∫⁻ y, F (e (a, y)) ∂ν)
          (measurable_exponentialPDFReal q).ennreal_ofReal.aemeasurable
          (Measurable.lintegral_prod_right' (hF.comp e.measurable)).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
      dsimp only [Pi.mul_apply]
      change exponentialPDF q a * _ = _
      rw [exponentialPDF_of_nonneg ha.le]
    change ∫⁻ a, ∫⁻ y, F (e (a, y)) ∂ν ∂expMeasure q = _
    rw [hLHS]
    have hih : ∀ a : ℝ, ∫⁻ y, F (e (a, y)) ∂ν =
        ENNReal.ofReal (q ^ m) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(q * ∑ j : Fin m, y j))) * F (e (a, y))
            ∂(Measure.pi fun _ : Fin m ↦ μIoi) := fun a ↦
      ih (fun y ↦ F (e (a, y)))
        (hF.comp (e.measurable.comp (measurable_const.prodMk measurable_id)))
    simp_rw [hih]
    have hsum_m : Measurable (fun y : Fin m → ℝ ↦ ∑ j : Fin m, y j) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    have hexp_m : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
        ENNReal.ofReal (Real.exp (-(q * ∑ j : Fin m, p.2 j)))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (hsum_m.comp measurable_snd)).neg))
    have hpull : (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-(q * a))) *
          (ENNReal.ofReal (q ^ m) *
            ∫⁻ y, ENNReal.ofReal (Real.exp (-(q * ∑ j : Fin m, y j))) * F (e (a, y))
              ∂(Measure.pi fun _ : Fin m ↦ μIoi))) =
        ENNReal.ofReal (q ^ (m + 1)) *
          ∫⁻ a in Set.Ioi (0 : ℝ),
            ∫⁻ y, (ENNReal.ofReal (Real.exp (-(q * a))) *
              ENNReal.ofReal (Real.exp (-(q * ∑ j : Fin m, y j)))) * F (e (a, y))
              ∂(Measure.pi fun _ : Fin m ↦ μIoi) := by
      have hm_outer : Measurable (fun a : ℝ ↦ ENNReal.ofReal (Real.exp (-(q * a))) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(q * ∑ j : Fin m, y j))) * F (e (a, y))
            ∂(Measure.pi fun _ : Fin m ↦ μIoi)) :=
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg)).mul
          (Measurable.lintegral_prod_right' (hexp_m.mul (hF.comp e.measurable)))
      have hrew : (fun a : ℝ ↦ ENNReal.ofReal (q * Real.exp (-(q * a))) *
            (ENNReal.ofReal (q ^ m) *
              ∫⁻ y, ENNReal.ofReal (Real.exp (-(q * ∑ j : Fin m, y j))) * F (e (a, y))
                ∂(Measure.pi fun _ : Fin m ↦ μIoi))) =
          fun a : ℝ ↦ ENNReal.ofReal (q ^ (m + 1)) *
            (ENNReal.ofReal (Real.exp (-(q * a))) *
              ∫⁻ y, ENNReal.ofReal (Real.exp (-(q * ∑ j : Fin m, y j))) * F (e (a, y))
                ∂(Measure.pi fun _ : Fin m ↦ μIoi)) := by
        ext a
        rw [pow_succ', ENNReal.ofReal_mul (p := q) (q := q ^ m) hq_nn,
          ENNReal.ofReal_mul (p := q) (q := Real.exp (-(q * a))) hq_nn,
          mul_assoc, mul_left_comm (ENNReal.ofReal (Real.exp (-(q * a)))), mul_assoc]
      rw [hrew, lintegral_const_mul _ hm_outer]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
      have hmul_a := lintegral_const_mul (ENNReal.ofReal (Real.exp (-(q * a))))
        ((hexp_m.mul (hF.comp e.measurable)).comp
          ((measurable_const (a := a)).prodMk measurable_id))
        (μ := Measure.pi fun _ : Fin m ↦ μIoi)
      dsimp only [Function.comp_def, Pi.mul_apply, id_eq] at hmul_a
      rw [← hmul_a]
      refine lintegral_congr fun y ↦ ?_; ring
    have hRHS_prod : (∫⁻ p : ℝ × (Fin m → ℝ),
          ENNReal.ofReal (Real.exp (-(q * ∑ i : Fin (m + 1), e p i))) * F (e p)
          ∂(μIoi.prod (Measure.pi fun _ : Fin m ↦ μIoi))) =
        ∫⁻ a in Set.Ioi (0 : ℝ),
          ∫⁻ y, (ENNReal.ofReal (Real.exp (-(q * a))) *
            ENNReal.ofReal (Real.exp (-(q * ∑ j : Fin m, y j)))) * F (e (a, y))
            ∂(Measure.pi fun _ : Fin m ↦ μIoi) := by
      rw [lintegral_prod
        (fun p : ℝ × (Fin m → ℝ) ↦
          ENNReal.ofReal (Real.exp (-(q * ∑ i : Fin (m + 1), e p i))) * F (e p))
        ((ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            ((measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
              measurable_pi_apply i).comp e.measurable)).neg))).mul
          (hF.comp e.measurable)).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
      refine lintegral_congr fun y ↦ ?_
      rw [hexp]
    rw [hpull, hRHS_prod]

private lemma fold_max_zero_le_iff {m : ℕ} (s : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Finset.univ.fold max (0 : ℝ) s ≤ t ↔ ∀ i : Fin m, s i ≤ t := by
  have hgen : ∀ (S : Finset (Fin m)),
      S.fold max (0 : ℝ) s ≤ t ↔ 0 ≤ t ∧ ∀ i ∈ S, s i ≤ t := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.fold_insert ha, max_le_iff, ih]
      exact ⟨fun ⟨ha', ht', hS⟩ ↦ ⟨ht', fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact ha'
        · exact hS i hi'⟩,
        fun ⟨ht', h⟩ ↦ ⟨h a (Finset.mem_insert_self a S), ht',
          fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩⟩
  simpa [ht] using hgen Finset.univ

private lemma fold_max_zero_partialSums {m : ℕ} {e : Fin m → ℝ} (he : ∀ i, 0 < e i) :
    Finset.univ.fold max (0 : ℝ) (partialSums m e) = ∑ i : Fin m, e i := by
  have hnn : 0 ≤ ∑ i : Fin m, e i := Finset.sum_nonneg fun i _ ↦ (he i).le
  refine le_antisymm ?_ ?_
  · rw [fold_max_zero_le_iff _ hnn]; intro k
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ ↦ (he i).le
  · cases m with
    | zero => simp
    | succ m =>
      have hle : partialSums (m + 1) e (Fin.last m) ≤
          Finset.univ.fold max (0 : ℝ) (partialSums (m + 1) e) := by
        have hpos : ∀ S : Finset (Fin (m + 1)),
            (0 : ℝ) ≤ S.fold max (0 : ℝ) (partialSums (m + 1) e) := fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
        exact (fold_max_zero_le_iff (partialSums (m + 1) e) (hpos Finset.univ)).mp le_rfl
          (Fin.last m)
      simpa [partialSums, Finset.filter_true_of_mem fun _ _ ↦ Fin.le_last _] using hle

private lemma lintegral_fin_pi_prod {m : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s : Fin m → ℝ, ∏ i : Fin m, f (s i) ∂(Measure.pi fun _ : Fin m ↦ μ) =
      (∫⁻ r : ℝ, f r ∂μ) ^ m := by
  induction m with
  | zero => rw [lintegral_unique]; simp
  | succ m ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
    rw [← he.lintegral_comp_emb e.measurableEmbedding,
      lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦ ∏ i : Fin (m + 1), f (e p i))
        ((Finset.measurable_prod Finset.univ fun i _ ↦
          hf.comp ((measurable_pi_apply i).comp e.measurable))).aemeasurable]
    have hsplit (a : ℝ) (y : Fin m → ℝ) :
        (∏ i : Fin (m + 1), f (e (a, y) i)) = f a * ∏ j : Fin m, f (y j) := by
      rw [Fin.prod_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hsplit]
    have hinner (a : ℝ) : (∫⁻ y, f a * ∏ j : Fin m, f (y j) ∂(Measure.pi fun _ : Fin m ↦ μ)) =
        f a * (∫⁻ r, f r ∂μ) ^ m := by
      have hmul_fa := lintegral_const_mul (f a)
        (Finset.measurable_prod Finset.univ fun j _ ↦ hf.comp (measurable_pi_apply j))
        (μ := Measure.pi fun _ : Fin m ↦ μ)
      dsimp only [Function.comp_def] at hmul_fa
      rw [hmul_fa, ih]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hf, pow_succ']

/-- **Poisson sampling Laplace formula (`eqn:F`)**: for any jointly measurable real-valued process
`X : ℝ≥0 → Ω → ℝ`, measurable target set `S : Set ℝ`, `m : ℕ`, and `q > 0`, letting
`A_t = occupationTime (volume.restrict (Set.Icc 0 t)) (fun r ω ↦ X r.toNNReal ω) S`, the Laplace
transform `∫ t in Ioi 0, exp (-q t) * 𝔼[A_t^m]` equals
`(m! / q^(m + 1)) * (P.prod μExp).real {p | ∀ k : Fin m, X (∑_{i ≤ k} p.2 i).toNNReal p.1 ∈ S}`
where `μExp = Measure.pi (fun _ : Fin m ↦ expMeasure q)`. -/
theorem poisson_sampling_laplace_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : Measurable (fun p : Ω × ℝ≥0 ↦ X p.2 p.1))
    {S : Set ℝ} (hS : MeasurableSet S) (m : ℕ) {q : ℝ} (hq : 0 < q) :
    let Xr : ℝ → Ω → ℝ := fun r ω ↦ X r.toNNReal ω
    let A : ℝ → Ω → ℝ := fun t ↦ occupationTime (volume.restrict (Set.Icc 0 t)) Xr S
    let μExp : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ expMeasure q
    IntegrableOn (fun t ↦ Real.exp (-(q * t)) * ∫ ω, (A t ω) ^ m ∂P) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q * t)) * ∫ ω, (A t ω) ^ m ∂P =
        ((m.factorial : ℝ) / q ^ (m + 1)) *
          (P.prod μExp).real
            {p : Ω × (Fin m → ℝ) |
              ∀ k : Fin m, Xr (∑ i ∈ Finset.univ.filter (· ≤ k), p.2 i) p.1 ∈ S} := by
  intro Xr A μExp
  have : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  have : IsProbabilityMeasure μExp := Measure.pi.instIsProbabilityMeasure _
  have hXr : Measurable (fun p : Ω × ℝ ↦ Xr p.2 p.1) :=
    hX.comp (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  let μIoi : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let μPi : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μIoi
  let g : Ω × (Fin m → ℝ) → ℝ≥0∞ := fun p ↦
    ∏ i : Fin m, Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (Xr (p.2 i) p.1)
  have hg_meas : Measurable g :=
    Finset.measurable_prod _ fun i _ ↦
      (measurable_const.indicator hS).comp
        (hXr.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hAt_eq (t : ℝ) (ht : 0 ≤ t) (ω : Ω) :
      ENNReal.ofReal ((A t ω) ^ m) =
        ∫⁻ s : Fin m → ℝ,
          (if ∀ i : Fin m, s i ≤ t then g (ω, s) else 0) ∂μPi := by
    have hA_nn : 0 ≤ A t ω := occupationTime_nonneg _ _ _ _
    have h1 : ENNReal.ofReal (A t ω) =
        ∫⁻ r : ℝ, (if r ≤ t then Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (Xr r ω) else 0) ∂μIoi := by
      have hint : Integrable (fun r ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) (Xr r ω))
          (volume.restrict (Set.Icc 0 t)) :=
        integrable_indicator_occupationTime hXr hS ω
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 t)]
          fun r ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) (Xr r ω) :=
        Filter.Eventually.of_forall fun r ↦ by by_cases h : Xr r ω ∈ S <;> simp [h]
      change ENNReal.ofReal (occupationTime (volume.restrict (Set.Icc 0 t)) Xr S ω) = _
      rw [occupationTime_def, ofReal_integral_eq_lintegral_ofReal hint hnn]
      have hIcc : volume.restrict (Set.Icc (0 : ℝ) t) = volume.restrict (Set.Ioc 0 t) :=
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
      rw [hIcc]
      have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
      rw [show (∫⁻ r in Set.Ioc 0 t, ENNReal.ofReal (S.indicator (fun _ ↦ (1 : ℝ)) (Xr r ω))) =
          ∫⁻ r in Set.Ioi 0, (Set.Ioc 0 t).indicator
            (fun r ↦ ENNReal.ofReal (S.indicator (fun _ ↦ (1 : ℝ)) (Xr r ω))) r by
        rw [setLIntegral_indicator measurableSet_Ioc, Set.inter_eq_left.mpr hsub]]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      by_cases hrt : r ≤ t
      · have hmem_ioc : r ∈ Set.Ioc 0 t := ⟨hr, hrt⟩
        rw [Set.indicator_of_mem hmem_ioc, ite_eq_left hrt]
        by_cases hmem : Xr r ω ∈ S <;> simp [hmem]
      · have hnmem_ioc : r ∉ Set.Ioc 0 t := fun h ↦ hrt h.2
        rw [Set.indicator_of_notMem hnmem_ioc, ite_eq_right hrt]
    rw [ENNReal.ofReal_pow hA_nn, h1]
    have hprod_eq : (∫⁻ r : ℝ,
          (if r ≤ t then Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (Xr r ω) else 0) ∂μIoi) ^ m =
        ∫⁻ s : Fin m → ℝ, ∏ i : Fin m,
          (if s i ≤ t then Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (Xr (s i) ω) else 0) ∂μPi :=
      (lintegral_fin_pi_prod
        (fun r ↦ if r ≤ t then Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (Xr r ω) else 0)
        (Measurable.ite (measurableSet_le measurable_id measurable_const)
          ((measurable_const.indicator hS).comp
            (hXr.comp (measurable_const.prodMk measurable_id)))
          measurable_const)).symm
    rw [hprod_eq]
    refine lintegral_congr fun s ↦ ?_
    by_cases hle : ∀ i : Fin m, s i ≤ t
    · rw [ite_eq_left hle]
      exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hle i)
    · rw [ite_eq_right hle]; push Not at hle; obtain ⟨i, hi⟩ := hle
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi.not_ge)
  have hAm_meas (t : ℝ) : Measurable (fun ω ↦ (A t ω) ^ m) :=
    (measurable_occupationTime hXr hS).pow_const m
  have hEA_meas : Measurable (fun t : ℝ ↦ ∫ ω, (A t ω) ^ m ∂P) := by
    have hA_joint : Measurable (fun p : Ω × ℝ ↦ A p.2 p.1) := by
      let h : Ω × ℝ → ℝ → ℝ := fun p r ↦
        if 0 ≤ r ∧ r ≤ p.2 then Set.indicator S (fun _ ↦ (1 : ℝ)) (Xr r p.1) else 0
      have hh_m : StronglyMeasurable (Function.uncurry h) :=
        Measurable.stronglyMeasurable <|
          Measurable.ite
            ((measurableSet_le measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)))
            ((measurable_const.indicator hS).comp
              (hXr.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
            measurable_const
      have hA_eq : (fun p : Ω × ℝ ↦ A p.2 p.1) = fun p ↦ ∫ r, h p r := by
        ext ⟨ω, t⟩
        change occupationTime (volume.restrict (Set.Icc 0 t)) Xr S ω = _
        rw [occupationTime_def, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        by_cases hr : r ∈ Set.Icc 0 t
        · rw [Set.indicator_of_mem hr]; dsimp only [h]; rw [ite_eq_left (Set.mem_Icc.mp hr)]
        · rw [Set.indicator_of_notMem hr]; dsimp only [h]; rw [ite_eq_right (Set.mem_Icc.not.mp hr)]
      rw [hA_eq]; exact hh_m.integral_prod_right'.measurable
    exact (hA_joint.pow_const m).stronglyMeasurable.integral_prod_left'.measurable
  have hEA_nn (t : ℝ) : 0 ≤ ∫ ω, (A t ω) ^ m ∂P :=
    integral_nonneg fun ω ↦ pow_nonneg (occupationTime_nonneg _ _ _ _) m
  have hEA_int (t : ℝ) : Integrable (fun ω ↦ (A t ω) ^ m) P := by
    refine Integrable.of_bound (hAm_meas t).aestronglyMeasurable
      ((volume.restrict (Set.Icc (0 : ℝ) t)).real Set.univ ^ m)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (occupationTime_nonneg _ _ _ _) m)]
    exact pow_le_pow_left₀ (occupationTime_nonneg _ _ _ _)
      (occupationTime_le_measureReal_univ Xr ω) m
  have hI_enn :
      (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(q * t)) * ∫ ω, (A t ω) ^ m ∂P)) =
        ENNReal.ofReal ((m.factorial : ℝ) / q ^ (m + 1)) *
          (P.prod μExp)
            {p : Ω × (Fin m → ℝ) |
              ∀ k : Fin m, Xr (∑ i ∈ Finset.univ.filter (· ≤ k), p.2 i) p.1 ∈ S} := by
    let Φ : ℝ × (Ω × (Fin m → ℝ)) → ℝ≥0∞ := fun z ↦
      if ∀ i : Fin m, z.2.2 i ≤ z.1 then ENNReal.ofReal (Real.exp (-(q * z.1))) * g z.2 else 0
    have hΦ_meas : Measurable Φ := by
      have hset : MeasurableSet {z : ℝ × (Ω × (Fin m → ℝ)) | ∀ i : Fin m, z.2.2 i ≤ z.1} := by
        rw [show {z : ℝ × (Ω × (Fin m → ℝ)) | ∀ i : Fin m, z.2.2 i ≤ z.1} =
            ⋂ i : Fin m, {z | z.2.2 i ≤ z.1} by ext z; simp]
        exact MeasurableSet.iInter fun i ↦
          measurableSet_le ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
            measurable_fst
      exact Measurable.ite hset
        ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hg_meas.comp measurable_snd))
        measurable_const
    have hstep1 :
        (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-(q * t)) * ∫ ω, (A t ω) ^ m ∂P)) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ p, Φ (t, p) ∂(P.prod μPi) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hmul_ω := lintegral_const_mul (ENNReal.ofReal (Real.exp (-(q * t))))
        (ENNReal.measurable_ofReal.comp (hAm_meas t)) (μ := P)
      dsimp only [Function.comp_def] at hmul_ω
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
        ofReal_integral_eq_lintegral_ofReal (hEA_int t)
          (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (occupationTime_nonneg _ _ _ _) m),
        ← hmul_ω,
        lintegral_prod (fun p ↦ Φ (t, p))
          (hΦ_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      refine lintegral_congr fun ω ↦ ?_
      have hset_s : MeasurableSet {s : Fin m → ℝ | ∀ i : Fin m, s i ≤ t} := by
        rw [show {s : Fin m → ℝ | ∀ i : Fin m, s i ≤ t} = ⋂ i : Fin m, {s | s i ≤ t} by
          ext s; simp]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
      have hmul_s := lintegral_const_mul (ENNReal.ofReal (Real.exp (-(q * t))))
        (f := fun s : Fin m → ℝ ↦ if ∀ i : Fin m, s i ≤ t then g (ω, s) else 0)
        (Measurable.ite hset_s (hg_meas.comp (measurable_const.prodMk measurable_id))
          measurable_const) (μ := μPi)
      rw [hAt_eq t ht.le ω, ← hmul_s]
      refine lintegral_congr fun s ↦ ?_
      dsimp only [Φ]; split_ifs <;> simp
    rw [hstep1, ← lintegral_prod Φ hΦ_meas.aemeasurable, lintegral_prod_symm Φ hΦ_meas.aemeasurable]
    have hinner_t (p : Ω × (Fin m → ℝ)) (hp : ∀ i : Fin m, 0 < p.2 i) :
        (∫⁻ t in Set.Ioi (0 : ℝ), Φ (t, p)) =
          ENNReal.ofReal (q⁻¹ * Real.exp (-(q * Finset.univ.fold max (0 : ℝ) p.2))) * g p := by
      set M : ℝ := Finset.univ.fold max (0 : ℝ) p.2
      have hM_nn : 0 ≤ M := by
        have hgen : ∀ S : Finset (Fin m), (0 : ℝ) ≤ S.fold max (0 : ℝ) p.2 := fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
        exact hgen Finset.univ
      have hset_eq : (∫⁻ t in Set.Ioi (0 : ℝ), Φ (t, p)) =
          (∫⁻ t in Set.Ici M, ENNReal.ofReal (Real.exp (-(q * t)))) * g p := by
        have hmul_g := lintegral_mul_const (g p)
          (f := fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(q * t))))
          (ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg))
          (μ := volume.restrict (Set.Ici M))
        rw [← hmul_g,
          ← lintegral_indicator measurableSet_Ioi _, ← lintegral_indicator measurableSet_Ici _]
        refine lintegral_congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ 0 ∧ t ≠ M := by
          rw [ae_iff]
          have hsub : {t : ℝ | ¬ (t ≠ 0 ∧ t ≠ M)} ⊆ ({0, M} : Set ℝ) := by
            intro t ht; simp only [Set.mem_ofPred_eq, not_and_or, not_not] at ht
            rcases ht with rfl | rfl <;> simp
          exact measure_mono_null hsub ((Set.finite_singleton M).insert 0 |>.measure_zero volume)
        filter_upwards [hne] with t ⟨ht0, htM⟩
        by_cases hMt : M ≤ t
        · have ht_pos : 0 < t := lt_of_le_of_ne (hM_nn.trans hMt) (Ne.symm ht0)
          have hle : ∀ i : Fin m, p.2 i ≤ t := (fold_max_zero_le_iff p.2 ht_pos.le).mp hMt
          simp [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht_pos),
            Set.indicator_of_mem (show t ∈ Set.Ici M from hMt), Φ, hle]
        · rw [Set.indicator_of_notMem (show t ∉ Set.Ici M from hMt)]
          by_cases ht_pos : 0 < t
          · have hnot : ¬ ∀ i : Fin m, p.2 i ≤ t := by
              rw [← fold_max_zero_le_iff p.2 ht_pos.le]; exact hMt
            simp [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht_pos), Φ, hnot]
          · simp [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht_pos)]
      rw [hset_eq]; congr 1
      have hIci : volume.restrict (Set.Ici M) = volume.restrict (Set.Ioi M) :=
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
      rw [hIci]
      have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(q * t))) (Set.Ioi M) := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hq) M
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      congr 1
      have hval := integral_exp_mul_Ioi (neg_neg_iff_pos.mpr hq) M
      have heq_f : (fun t : ℝ ↦ Real.exp (-(q * t))) = fun t ↦ Real.exp (-q * t) := by
        ext t; rw [neg_mul]
      rw [heq_f, hval]; field_simp [hq.ne']
    have hfold_m : Measurable (fun s : Fin m → ℝ ↦ Finset.univ.fold max (0 : ℝ) s) := by
      have hgen : ∀ S : Finset (Fin m), Measurable (fun s : Fin m → ℝ ↦ S.fold max (0 : ℝ) s) :=
        fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            simp_rw [Finset.fold_insert ha]; exact (measurable_pi_apply a).max ih
      exact hgen Finset.univ
    have hstep2 :
        (∫⁻ p, (∫⁻ t in Set.Ioi (0 : ℝ), Φ (t, p)) ∂(P.prod μPi)) =
          ENNReal.ofReal q⁻¹ *
            ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (Real.exp (-(q * Finset.univ.fold max (0 : ℝ) s))) *
              g (ω, s) ∂μPi ∂P := by
      have hae_pos : ∀ᵐ p ∂(P.prod μPi), ∀ i : Fin m, 0 < p.2 i := by
        let posSet : Set (Fin m → ℝ) := {s | ∀ i : Fin m, 0 < s i}
        have hpos_set : MeasurableSet posSet := by
          rw [show posSet = ⋂ i : Fin m, {s : Fin m → ℝ | 0 < s i} by ext s; simp [posSet]]
          exact MeasurableSet.iInter fun i ↦
            measurableSet_lt measurable_const (measurable_pi_apply i)
        have hpi : ∀ᵐ s ∂μPi, ∀ i : Fin m, 0 < s i := by
          rw [ae_iff, show {a : Fin m → ℝ | ¬∀ i : Fin m, 0 < a i} = posSetᶜ by
              ext s; simp [posSet],
            ← lintegral_indicator_one hpos_set.compl]
          dsimp only [μPi, μIoi]
          rw [show (1 : (Fin m → ℝ) → ℝ≥0∞) = fun _ ↦ (1 : ℝ≥0∞) from rfl,
            lintegral_pi_Ioi_eq_indicator (posSetᶜ.indicator fun _ ↦ (1 : ℝ≥0∞))
              (measurable_const.indicator hpos_set.compl)]
          convert lintegral_zero with s
          by_cases hs : s ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ))
          · have hall : ∀ i : Fin m, 0 < s i := fun i ↦ hs i trivial
            simp [posSet, hall]
          · simp [Set.indicator_of_notMem hs]
        exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hpi
      have hcongr : (fun p ↦ ∫⁻ t in Set.Ioi (0 : ℝ), Φ (t, p)) =ᵐ[P.prod μPi]
          fun p ↦ ENNReal.ofReal q⁻¹ *
            (ENNReal.ofReal (Real.exp (-(q * Finset.univ.fold max (0 : ℝ) p.2))) * g p) := by
        filter_upwards [hae_pos] with p hp
        rw [hinner_t p hp, ENNReal.ofReal_mul (inv_nonneg.mpr hq.le), mul_assoc]
      have hintegrand_m : Measurable (fun p : Ω × (Fin m → ℝ) ↦
          ENNReal.ofReal (Real.exp (-(q * Finset.univ.fold max (0 : ℝ) p.2))) * g p) :=
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            ((measurable_const.mul (hfold_m.comp measurable_snd)).neg))).mul hg_meas
      rw [lintegral_congr_ae hcongr, lintegral_const_mul _ hintegrand_m,
        lintegral_prod _ hintegrand_m.aemeasurable]
    rw [hstep2]
    have hstep3 (ω : Ω) :
        (∫⁻ s, ENNReal.ofReal (Real.exp (-(q * Finset.univ.fold max (0 : ℝ) s))) * g (ω, s) ∂μPi) =
          (m.factorial : ℝ≥0∞) *
            ∫⁻ e, ENNReal.ofReal (Real.exp (-(q * ∑ i : Fin m, e i))) *
              g (ω, partialSums m e) ∂μPi := by
      let W : (Fin m → ℝ) → ℝ≥0∞ := fun s ↦
        ENNReal.ofReal (Real.exp (-(q * Finset.univ.fold max (0 : ℝ) s))) * g (ω, s)
      have hW_meas : Measurable W :=
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((measurable_const.mul hfold_m).neg))).mul
          (hg_meas.comp (measurable_const.prodMk measurable_id))
      let D : Equiv.Perm (Fin m) → Set (Fin m → ℝ) := fun σ ↦ {s | StrictMono (s ∘ σ)}
      have hD_meas (σ : Equiv.Perm (Fin m)) : MeasurableSet (D σ) := by
        rw [show D σ = ⋂ p : {p : Fin m × Fin m // p.1 < p.2},
            {s : Fin m → ℝ | s (σ p.1.1) < s (σ p.1.2)} by
          ext s; simp [D, StrictMono]]
        exact MeasurableSet.iInter fun p ↦
          measurableSet_lt (measurable_pi_apply (σ p.1.1)) (measurable_pi_apply (σ p.1.2))
      have hW_ae : W =ᵐ[μPi] fun s ↦ ∑ σ : Equiv.Perm (Fin m), (D σ).indicator W s := by
        filter_upwards [ae_pairwise_ne_pi_Ioi m] with s hs
        let σ : Equiv.Perm (Fin m) := Tuple.sort s
        have hσ : StrictMono (s ∘ σ) := (Tuple.monotone_sort s).strictMono_of_injective
          (fun a b hab ↦ σ.injective (by by_contra hne; exact hs hne hab))
        rw [Finset.sum_eq_single σ]
        · exact (Set.indicator_of_mem hσ W).symm
        · intro τ _ hτσ
          exact Set.indicator_of_notMem (fun hτ ↦ strictMono_comp_perm_disjoint hτσ hτ hσ) W
        · intro h; exact absurd (Finset.mem_univ σ) h
      have hW_perm (σ : Equiv.Perm (Fin m)) :
          (∫⁻ s, (D σ).indicator W s ∂μPi) = ∫⁻ s, (D 1).indicator W s ∂μPi := by
        have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m ↦ μIoi) σ
        have hcomp := hmp.lintegral_comp_emb
          (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ).measurableEmbedding
          ((D σ).indicator W)
        rw [← hcomp]
        refine lintegral_congr fun s ↦ ?_
        have hcoe : (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ s) = s ∘ σ.symm := by
          ext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [hcoe]
        have hmem : (s ∘ σ.symm) ∈ D σ ↔ s ∈ D 1 := by
          simp [D, Function.comp_assoc]
        have hW_inv : W (s ∘ σ.symm) = W s := by
          have hfold_eq : Finset.univ.fold max (0 : ℝ) (s ∘ σ.symm) =
              Finset.univ.fold max (0 : ℝ) s := by
            have hgen : ∀ x : ℝ, (0 ≤ x) →
                (Finset.univ.fold max (0 : ℝ) (s ∘ σ.symm) ≤ x ↔
                  Finset.univ.fold max (0 : ℝ) s ≤ x) := fun x hx ↦ by
              rw [fold_max_zero_le_iff _ hx, fold_max_zero_le_iff _ hx]
              exact ⟨fun h i ↦ by simpa using h (σ i), fun h i ↦ h (σ.symm i)⟩
            have hnn1 : 0 ≤ Finset.univ.fold max (0 : ℝ) s := by
              have hg : ∀ S : Finset (Fin m), (0 : ℝ) ≤ S.fold max (0 : ℝ) s := fun S ↦ by
                induction S using Finset.induction_on with
                | empty => simp
                | @insert a S ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
              exact hg Finset.univ
            have hnn2 : 0 ≤ Finset.univ.fold max (0 : ℝ) (s ∘ σ.symm) := by
              have hg : ∀ S : Finset (Fin m), (0 : ℝ) ≤ S.fold max (0 : ℝ) (s ∘ σ.symm) :=
                fun S ↦ by
                  induction S using Finset.induction_on with
                  | empty => simp
                  | @insert a S ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
              exact hg Finset.univ
            exact le_antisymm ((hgen _ hnn1).mpr le_rfl) ((hgen _ hnn2).mp le_rfl)
          have hg_eq : g (ω, s ∘ σ.symm) = g (ω, s) := by
            dsimp only [g]; exact Fintype.prod_equiv σ.symm _ _ fun _ ↦ rfl
          simp only [W, hg_eq]; rw [hfold_eq]
        by_cases hs1 : s ∈ D 1
        · rw [Set.indicator_of_mem (hmem.mpr hs1), Set.indicator_of_mem hs1, hW_inv]
        · rw [Set.indicator_of_notMem (mt hmem.mp hs1), Set.indicator_of_notMem hs1]
      have hD1 : (∫⁻ s, (D 1).indicator W s ∂μPi) =
          ∫⁻ e, ENNReal.ofReal (Real.exp (-(q * ∑ i : Fin m, e i))) *
            g (ω, partialSums m e) ∂μPi := by
        rw [lintegral_pi_Ioi_eq_indicator ((D 1).indicator W) (hW_meas.indicator (hD_meas 1)),
          lintegral_pi_Ioi_eq_indicator
            (fun e ↦ ENNReal.ofReal (Real.exp (-(q * ∑ i : Fin m, e i))) * g (ω, partialSums m e))
            ((ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp ((measurable_const.mul
                (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)).neg))).mul
              (hg_meas.comp (measurable_const.prodMk (partialSumsEquiv m).measurable))),
          ← (measurePreserving_partialSumsEquiv m).lintegral_comp_emb
            (partialSumsEquiv m).measurableEmbedding]
        refine lintegral_congr fun e ↦ ?_
        change (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)).indicator ((D 1).indicator W)
            (partialSums m e) =
          (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)).indicator
            (fun e ↦ ENNReal.ofReal (Real.exp (-(q * ∑ i : Fin m, e i))) *
              g (ω, partialSums m e)) e
        have hiff : (partialSums m e ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) ∧
              partialSums m e ∈ D 1) ↔
            e ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) := by
          simp only [Set.mem_univ_pi, Set.mem_Ioi, D, Equiv.Perm.coe_one, Function.comp_id,
            Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hpos, hsm⟩ k
            by_cases hk : k.val = 0
            · have hk0 : Finset.univ.filter (· ≤ k) = {k} := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; omega
              simpa [partialSums, hk0] using hpos k
            · let p : Fin m := ⟨k.val - 1, by omega⟩
              have hlt : p < k := by simp [Fin.lt_def, p]; omega
              have hdiff := sub_pos.mpr (hsm hlt)
              have hsub_eq : partialSums m e k - partialSums m e p = e k := by
                have := congrFun (partialDiffs_partialSums m e) k
                simpa [partialDiffs, hk, p] using this
              rwa [hsub_eq] at hdiff
          · intro he
            refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_⟩
            · exact Finset.sum_pos (fun i _ ↦ he i)
                ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
            · have hsub : Finset.univ.filter (· ≤ a) ⊆ Finset.univ.filter (· ≤ b) :=
                fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hi).2.trans hab.le⟩
              have hb_mem : b ∈ Finset.univ.filter (· ≤ b) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
              have hb_not : b ∉ Finset.univ.filter (· ≤ a) := fun h ↦
                hab.not_ge (Finset.mem_filter.mp h).2
              exact Finset.sum_lt_sum_of_subset hsub hb_mem hb_not (he b)
                (fun i _ _ ↦ (he i).le)
        by_cases he : e ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ))
        · have h12 := hiff.mpr he
          rw [Set.indicator_of_mem h12.1, Set.indicator_of_mem h12.2, Set.indicator_of_mem he]
          dsimp only [W]; rw [fold_max_zero_partialSums (fun i ↦ he i trivial)]
        · rw [Set.indicator_of_notMem he]
          by_cases h1 : partialSums m e ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ))
          · have h2 : partialSums m e ∉ D 1 := fun h2 ↦ he (hiff.mp ⟨h1, h2⟩)
            rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
          · rw [Set.indicator_of_notMem h1]
      rw [lintegral_congr_ae hW_ae, lintegral_finsetSum _ fun σ _ ↦ hW_meas.indicator (hD_meas σ)]
      simp_rw [hW_perm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, hD1]
    simp_rw [hstep3]
    rw [lintegral_const_mul _ (by
      exact (Measurable.lintegral_prod_right'
        (((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
            (measurable_pi_apply i).comp measurable_snd)).neg))).mul
          (hg_meas.comp (measurable_fst.prodMk
            ((partialSumsEquiv m).measurable.comp measurable_snd)))))).comp measurable_id)]
    have hstep4 (ω : Ω) :
        (∫⁻ e, ENNReal.ofReal (Real.exp (-(q * ∑ i : Fin m, e i))) *
            g (ω, partialSums m e) ∂μPi) =
          ENNReal.ofReal ((q ^ m)⁻¹) * ∫⁻ e, g (ω, partialSums m e) ∂μExp := by
      have hpi := lintegral_pi_expMeasure hq (fun e ↦ g (ω, partialSums m e))
        (hg_meas.comp (measurable_const.prodMk (partialSumsEquiv m).measurable))
      rw [hpi, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hq.le m)),
        inv_mul_cancel₀ (pow_ne_zero m hq.ne'), ENNReal.ofReal_one, one_mul]
    simp_rw [hstep4]
    have hmul_P := lintegral_const_mul (ENNReal.ofReal ((q ^ m)⁻¹))
      (Measurable.lintegral_prod_right' (ν := μExp)
        (hg_meas.comp (measurable_fst.prodMk
          ((partialSumsEquiv m).measurable.comp measurable_snd)))) (μ := P)
    dsimp only [Function.comp_def] at hmul_P
    change ENNReal.ofReal q⁻¹ * (↑m.factorial *
      ∫⁻ a : Ω, ENNReal.ofReal (q ^ m)⁻¹ *
        ∫⁻ y : Fin m → ℝ, g (a, partialSumsEquiv m y) ∂μExp ∂P) = _
    rw [hmul_P]
    have hcoeff : ENNReal.ofReal q⁻¹ * ((m.factorial : ℝ≥0∞) * ENNReal.ofReal ((q ^ m)⁻¹)) =
        ENNReal.ofReal ((m.factorial : ℝ) / q ^ (m + 1)) := by
      rw [show (m.factorial : ℝ≥0∞) = ENNReal.ofReal (m.factorial : ℝ) by simp,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.mpr hq.le)]
      congr 1; rw [pow_succ', div_eq_mul_inv, mul_inv]; ring
    have hpull_coeff : ENNReal.ofReal q⁻¹ * (↑m.factorial * (ENNReal.ofReal (q ^ m)⁻¹ *
          ∫⁻ a : Ω, ∫⁻ y : Fin m → ℝ, g (a, partialSumsEquiv m y) ∂μExp ∂P)) =
        ENNReal.ofReal ((m.factorial : ℝ) / q ^ (m + 1)) *
          ∫⁻ a : Ω, ∫⁻ y : Fin m → ℝ, g (a, partialSumsEquiv m y) ∂μExp ∂P := by
      calc ENNReal.ofReal q⁻¹ * (↑m.factorial * (ENNReal.ofReal (q ^ m)⁻¹ *
            ∫⁻ a : Ω, ∫⁻ y : Fin m → ℝ, g (a, partialSumsEquiv m y) ∂μExp ∂P))
          = (ENNReal.ofReal q⁻¹ * (↑m.factorial * ENNReal.ofReal (q ^ m)⁻¹)) *
              ∫⁻ a : Ω, ∫⁻ y : Fin m → ℝ, g (a, partialSumsEquiv m y) ∂μExp ∂P := by ring
        _ = ENNReal.ofReal ((m.factorial : ℝ) / q ^ (m + 1)) *
              ∫⁻ a : Ω, ∫⁻ y : Fin m → ℝ, g (a, partialSumsEquiv m y) ∂μExp ∂P := by rw [hcoeff]
    rw [hpull_coeff]
    congr 1
    change ∫⁻ a : Ω, ∫⁻ y : Fin m → ℝ, g (a, partialSums m y) ∂μExp ∂P = _
    rw [← lintegral_prod (fun p : Ω × (Fin m → ℝ) ↦ g (p.1, partialSums m p.2))
      (hg_meas.comp (measurable_fst.prodMk
        ((partialSumsEquiv m).measurable.comp measurable_snd))).aemeasurable]
    have hind : (fun p : Ω × (Fin m → ℝ) ↦ g (p.1, partialSums m p.2)) =
        {p : Ω × (Fin m → ℝ) |
          ∀ k : Fin m, Xr (∑ i ∈ Finset.univ.filter (· ≤ k), p.2 i) p.1 ∈ S}.indicator 1 := by
      ext ⟨ω, e⟩
      by_cases h : ∀ k : Fin m, Xr (∑ i ∈ Finset.univ.filter (· ≤ k), e i) ω ∈ S
      · rw [Set.indicator_of_mem h, Pi.one_apply]
        exact Finset.prod_eq_one fun k _ ↦ by
          simpa [partialSums] using Set.indicator_of_mem (h k) (fun _ ↦ (1 : ℝ≥0∞))
      · rw [Set.indicator_of_notMem h]; push Not at h; obtain ⟨k, hk⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by
          simpa [partialSums] using Set.indicator_of_notMem hk (fun _ ↦ (1 : ℝ≥0∞)))
    have hset_m : MeasurableSet
        {p : Ω × (Fin m → ℝ) |
          ∀ k : Fin m, Xr (∑ i ∈ Finset.univ.filter (· ≤ k), p.2 i) p.1 ∈ S} := by
      rw [show {p : Ω × (Fin m → ℝ) |
            ∀ k : Fin m, Xr (∑ i ∈ Finset.univ.filter (· ≤ k), p.2 i) p.1 ∈ S} =
          ⋂ k : Fin m,
            (fun p : Ω × (Fin m → ℝ) ↦ Xr (partialSums m p.2 k) p.1) ⁻¹' S by
        ext p; simp [partialSums]]
      exact MeasurableSet.iInter fun k ↦
        (hXr.comp (measurable_fst.prodMk
          (((measurable_pi_apply k).comp (partialSumsEquiv m).measurable).comp
            measurable_snd))) hS
    rw [hind, lintegral_indicator_one hset_m]
  have hnn_int : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t ↦ Real.exp (-(q * t)) * ∫ ω, (A t ω) ^ m ∂P :=
    Filter.Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le (hEA_nn t)
  have hint : IntegrableOn (fun t ↦ Real.exp (-(q * t)) * ∫ ω, (A t ω) ^ m ∂P) (Set.Ioi 0) := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).mul
        hEA_meas).aestronglyMeasurable hnn_int).mp ?_
    change (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t)) * ∫ ω, (A t ω) ^ m ∂P)) ≠ ∞
    rw [hI_enn]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine ⟨hint, ?_⟩
  have hreal := congrArg ENNReal.toReal hI_enn
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn_int,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
      mul_nonneg (Real.exp_pos _).le (hEA_nn t)),
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le _))] at hreal
  exact hreal

end PoissonSampling

end Papers.arxiv_2406_09886
