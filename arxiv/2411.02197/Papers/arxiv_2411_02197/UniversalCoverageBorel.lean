module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02197.UniversalBorelSteps

import all Papers.arxiv_2411_02197.Defs
import all Papers.arxiv_2411_02197.UniversalBorelSteps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Universal Coverage Function on the Borel Sigma-Algebra of $\mathbb{R}$

This module completes Section 4.4 (`\label{sec:infalt}`) of Kristóf Bérczi, Boglárka Gehér,
András Imolay, László Lovász, Balázs Maga, and Tamás Schwarcz, *Matroid Products via Submodular
Coupling* (`arXiv:2411.02197v3`), proving Claims 4.9--4.10 (`\label{cl:4}`, `\label{cl:3}`) and
Theorem 4.6 (`\label{thm:construction}`) under standard Lean axioms.

## Main declarations

* `exists_vennAtom_piece`: Intermediate Value Theorem existence of Borel pieces $B_t^I$ inside
  $\mathrm{fr}^{-1}(\mathrm{vennAtom}\ Q\ t\ I) \cap J_{\min I}^t$ (`\label{cl:4}`).
* `phiStep_sdiff_eq`: quotient identity $\phi_t([t] \setminus I) = \psi([t] \setminus I)$ after
  inductive step $t$ (`\label{cl:3}`).
* `exists_measurablePartition_fractCoverage`, `isUniversalFor_fractCoverage`: `fractCoverage` is
  universal for normalized coverage functions on the Borel $\sigma$-algebra of $\mathbb{R}$
  (`\label{thm:construction}`).

## Source correspondence

In `coupling_aic.tex` (`arXiv:2411.02197v3`):
* Section 4.4 (`\label{sec:infalt}`): Claim 4.9 (`\label{cl:4}`, `exists_vennAtom_piece`),
  Claim 4.10 (`\label{cl:3}`, `phiStep_sdiff_eq`), and Theorem 4.6 (`\label{thm:construction}`,
  `exists_measurablePartition_fractCoverage`, `isUniversalFor_fractCoverage`); companion
  definitions and Claims 4.7--4.8 (`\label{cl:1}`, `\label{cl:2}`) are re-exported from
  `Papers.«arxiv-2411.02197».UniversalBorelSteps`.
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function MeasureTheory

section UniversalConstruction

private lemma exists_subset_fractImage_eq {V : Set ℝ} (hVm : MeasurableSet V)
    (hV : V ⊆ Ico (0 : ℝ) 1) (m : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hbV : b ≤ volume.real V) :
    ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Ico (m : ℝ) ((m : ℝ) + 1) ∧
      fractImage B ⊆ V ∧ fractCoverage B = b := by
  let g : ℝ → ℝ := fun x ↦ volume.real (V ∩ Iio x)
  have hg0 : g 0 = 0 := by
    have : V ∩ Iio (0 : ℝ) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_empty_iff_false, iff_false]
      exact fun ⟨hxV, hx0⟩ ↦ not_lt.mpr (hV hxV).1 hx0
    simp [g, this]
  have hg1 : g 1 = volume.real V := by
    have : V ∩ Iio (1 : ℝ) = V := inter_eq_left.mpr (hV.trans Ico_subset_Iio_self)
    simp [g, this]
  have hlip : ∀ x y : ℝ, x ≤ y → 0 ≤ g y - g x ∧ g y - g x ≤ y - x := fun x y hxy ↦ by
    have hsub : V ∩ Iio x ⊆ V ∩ Iio y := inter_subset_inter_right V (Iio_subset_Iio hxy)
    have hsd : (V ∩ Iio y) \ (V ∩ Iio x) ⊆ Ico x y := fun _ ⟨⟨_, hzy⟩, hzx⟩ ↦
      ⟨not_lt.mp fun h ↦ hzx ⟨‹_›, h⟩, hzy⟩
    have hle : volume.real (V ∩ Iio x) ≤ volume.real (V ∩ Iio y) :=
      measureReal_mono hsub (volume_ne_top_of_subset_Ico (inter_subset_left.trans hV))
    have hdiff : volume.real (V ∩ Iio y) - volume.real (V ∩ Iio x) =
        volume.real ((V ∩ Iio y) \ (V ∩ Iio x)) :=
      (measureReal_sdiff hsub (hVm.inter measurableSet_Iio)
        (volume_ne_top_of_subset_Ico (inter_subset_left.trans hV))).symm
    have hbound : volume.real ((V ∩ Iio y) \ (V ∩ Iio x)) ≤ y - x :=
      (measureReal_mono hsd (by simp [Real.volume_Ico])).trans_eq (Real.volume_real_Ico_of_le hxy)
    exact ⟨sub_nonneg.mpr hle, hdiff ▸ hbound⟩
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]; intro x ε hε; refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢; rcases le_total x y with hxy | hyx
    · rcases hlip x y hxy with ⟨h0, h1⟩
      rw [abs_of_nonneg h0]; exact h1.trans_lt (lt_of_le_of_lt (le_abs_self _) hy)
    · rcases hlip y x hyx with ⟨h0, h1⟩
      rw [abs_sub_comm, abs_of_nonneg h0]
      exact h1.trans_lt (lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) hy)
  obtain ⟨x₀, _, hgx₀⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hg_cont.continuousOn ⟨hg0 ▸ hb0, hg1 ▸ hbV⟩
  let A : Set ℝ := V ∩ Iio x₀
  let B : Set ℝ := (fun a : ℝ ↦ a + (m : ℝ)) '' A
  have hfr : fractImage B = A := by
    ext y; refine ⟨?_, fun hy ↦ ⟨y + (m : ℝ), ⟨y, hy, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rwa [Int.fract_add_natCast, Int.fract_eq_self.mpr (hV ha.1)]
    · rw [Int.fract_add_natCast, Int.fract_eq_self.mpr (hV hy.1)]
  refine ⟨B, ?_, ?_, hfr ▸ inter_subset_left, ?_⟩
  · have hpre : B = (fun z : ℝ ↦ z - (m : ℝ)) ⁻¹' A := by
      ext z; simp only [B, mem_image, mem_preimage]
      exact ⟨fun ⟨a, ha, haz⟩ ↦ haz ▸ by simpa using ha, fun hz ↦ ⟨z - m, hz, sub_add_cancel z _⟩⟩
    rw [hpre]; exact (hVm.inter measurableSet_Iio).preimage (measurable_id.sub_const _)
  · rintro _ ⟨a, ha, rfl⟩; have ha01 := hV ha.1
    exact ⟨by linarith [ha01.1], by linarith [ha01.2]⟩
  · rw [fractCoverage_def, hfr]; exact hgx₀

/-- Existence of a Borel piece $B_t^I \subseteq \mathrm{fr}^{-1}(\mathrm{vennAtom}\ Q\ t\ I) \cap
J_{\min I}^t$ with $\Phi(B_t^I) = b_t^I$. -/
theorem exists_vennAtom_piece {q : ℕ} {ψ : Set (Fin q) → ℝ} (hcov : IsCoverageFn ψ)
    (hnorm : IsNormalized ψ) {t : Fin q} (Q : Fin q → Set ℝ)
    (hQm : ∀ i, MeasurableSet (Q i)) (hQL : ∀ i, coverageInterval ψ i ⊆ Q i)
    (hQsupp : ∀ i : Fin q, i < t → fractImage (Q i) ⊆ ⋃ j ≤ i, coverageInterval ψ j)
    {I : Finset (Fin q)} (hI_sub : I ⊆ Finset.Iio t) (hI_ne : I.Nonempty)
    (hvol : volume.real (vennAtom Q t.1 I) =
      bStep ψ (I.max' hI_ne) (I.erase (I.max' hI_ne)) -
        ∑ j ∈ Finset.Ioo (I.max' hI_ne) t, bStep ψ j I) :
    ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Ico (t.1 : ℝ) ((t.1 : ℝ) + 1) ∧
      B ⊆ Int.fract ⁻¹' vennAtom Q t.1 I ∩ shiftedInterval ψ t.1 (I.min' hI_ne) ∧
      fractCoverage B = bStep ψ t I := by
  obtain ⟨hmono, h0, h1, -, -⟩ := coverageInterval_props hcov hnorm
  have hb0 : 0 ≤ bStep ψ t I := bStep_nonneg hcov t I
  have hbV : bStep ψ t I ≤ volume.real (vennAtom Q t.1 I) :=
    hvol ▸ bStep_le_parent_sub_sum hcov hI_sub hI_ne
  obtain ⟨B, hBm, hBIco, hBatom, hBcov⟩ := exists_subset_fractImage_eq
    (measurableSet_vennAtom Q hQm t.1 I) (vennAtom_subset_Ico Q t.1 hI_ne) t.1 hb0 hbV
  have hI_pref : I ⊆ prefixFinset q t.1 := by rwa [prefixFinset_val]
  have hmin : vennAtom Q t.1 I ⊆ coverageInterval ψ (I.min' hI_ne) :=
    vennAtom_subset_coverageInterval_min' hmono h0 h1 Q t.1 hQL (fun i hi ↦ hQsupp i hi) hI_pref
      hI_ne
  refine ⟨B, hBm, hBIco, fun x hxB ↦ ⟨hBatom ⟨x, hxB, rfl⟩, ?_⟩, hBcov⟩
  have hfl : (⌊x⌋ : ℝ) = (t.1 : ℕ) := Int.floor_eq_on_Ico' (t.1 : ℤ) x (by simpa using hBIco hxB)
  have hfr : Int.fract x = x - (t.1 : ℝ) := by rw [Int.fract, hfl]
  exact ⟨x - (t.1 : ℝ), hmin (hBatom ⟨x, hxB, hfr⟩), by ring⟩

/-- Quotient identity $\phi_t([t] \setminus I) = \psi([t] \setminus I)$ after step $t$. -/
theorem phiStep_sdiff_eq {q : ℕ} {ψ : Set (Fin q) → ℝ} (hcov : IsCoverageFn ψ)
    (hnorm : IsNormalized ψ) {t : Fin q} (Q : Fin q → Set ℝ)
    (hQm : ∀ i, MeasurableSet (Q i)) (hQt : Q t = coverageInterval ψ t)
    (hQsupp : ∀ i : Fin q, i < t → fractImage (Q i) ⊆ ⋃ j ≤ i, coverageInterval ψ j)
    (B : Finset (Fin q) → Set ℝ)
    (hBm : ∀ J ⊆ Finset.Iio t, J.Nonempty → MeasurableSet (B J))
    (hBsub : ∀ J ⊆ Finset.Iio t, J.Nonempty → fractImage (B J) ⊆ vennAtom Q t.1 J)
    (hBvol : ∀ J ⊆ Finset.Iio t, J.Nonempty → fractCoverage (B J) = bStep ψ t J)
    {I : Finset (Fin q)} (hI : I ⊆ Finset.Iio t)
    (hprev : fractCoverage (⋃ i ∈ (Finset.Iio t \ I : Finset (Fin q)), Q i) =
      ψ ((Finset.Iio t \ I : Finset (Fin q)) : Set (Fin q))) :
    let ℐ := (Finset.Iio t).powerset.filter Finset.Nonempty
    let Q' := Function.update Q t (Q t ∪ ⋃ J ∈ ℐ, B J)
    fractCoverage (⋃ i ∈ (Finset.Iic t \ I : Finset (Fin q)), Q' i) =
      ψ ((Finset.Iic t \ I : Finset (Fin q)) : Set (Fin q)) := by
  intro ℐ Q'; classical
  obtain ⟨hmono, h0, h1, hL_Ico, hL_disj⟩ := coverageInterval_props hcov hnorm
  have htI : t ∉ I := fun h ↦ (Finset.mem_Iio.mp (hI h)).ne rfl
  have hsdiff_eq : Finset.Iic t \ I = insert t (Finset.Iio t \ I) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
    refine ⟨fun ⟨hit, hiI⟩ ↦ (eq_or_lt_of_le hit).elim Or.inl fun h ↦ Or.inr ⟨h, hiI⟩, ?_⟩
    rintro (rfl | ⟨hit, hiI⟩)
    exacts [⟨le_rfl, htI⟩, ⟨hit.le, hiI⟩]
  let P₀ : Set ℝ := fractImage (⋃ i ∈ (Finset.Iio t \ I : Finset (Fin q)), Q i)
  let L_t : Set ℝ := coverageInterval ψ t
  let 𝒥 : Finset (Finset (Fin q)) := I.powerset.filter Finset.Nonempty
  let B_img : Set ℝ := ⋃ J ∈ 𝒥, fractImage (B J)
  have hP₀_eq : fractImage (⋃ i ∈ (Finset.Iio t \ I : Finset (Fin q)), Q' i) = P₀ := by
    refine congrArg fractImage (iUnion₂_congr fun i hi ↦ ?_)
    simp [Q', (Finset.mem_Iio.mp (Finset.mem_sdiff.mp hi).1).ne]
  have hQt'_img : fractImage (Q' t) = L_t ∪ ⋃ J ∈ ℐ, fractImage (B J) := by
    rw [show Q' t = coverageInterval ψ t ∪ ⋃ J ∈ ℐ, B J by simp [Q', hQt], fractImage_union,
      fractImage_biUnion, fractImage_eq_self_of_subset_Ico (hL_Ico t)]
  have hdecomp : fractImage (⋃ i ∈ (Finset.Iic t \ I : Finset (Fin q)), Q' i) =
      P₀ ∪ L_t ∪ B_img := by
    rw [hsdiff_eq, Finset.set_biUnion_insert, fractImage_union, hP₀_eq, hQt'_img]
    refine Subset.antisymm ?_ ?_
    · refine union_subset (union_subset (fun _ hx ↦ Or.inl (Or.inr hx)) ?_)
        fun _ hx ↦ Or.inl (Or.inl hx)
      refine iUnion₂_subset fun J hJ ↦ ?_
      have hJ_sub : J ⊆ Finset.Iio t := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
      have hJ_ne : J.Nonempty := (Finset.mem_filter.mp hJ).2
      by_cases hJI : J ⊆ I
      · exact fun _ hx ↦ Or.inr
          (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJI, hJ_ne⟩) hx)
      · obtain ⟨i₀, hi₀J, hi₀I⟩ := Finset.not_subset.mp hJI
        have hi₀_mem : i₀ ∈ Finset.Iio t \ I := Finset.mem_sdiff.mpr ⟨hJ_sub hi₀J, hi₀I⟩
        intro x hx
        have hxq := mem_iInter₂.mp (hBsub J hJ_sub hJ_ne hx).1 i₀ hi₀J
        refine Or.inl (Or.inl ?_)
        rw [show P₀ = ⋃ i ∈ Finset.Iio t \ I, fractImage (Q i) from fractImage_biUnion _ _]
        exact mem_biUnion hi₀_mem hxq
    · refine union_subset (union_subset (fun _ hx ↦ Or.inr hx)
        (fun _ hx ↦ Or.inl (Or.inl hx))) (iUnion₂_subset fun J hJ _ hx ↦ Or.inl (Or.inr ?_))
      have hJ_sub : J ⊆ Finset.Iio t :=
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1).trans hI
      exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ_sub,
        (Finset.mem_filter.mp hJ).2⟩) hx
  have hP₀_meas : MeasurableSet P₀ := by
    rw [show P₀ = ⋃ i ∈ Finset.Iio t \ I, fractImage (Q i) from fractImage_biUnion _ _]
    exact MeasurableSet.biUnion (Finset.Iio t \ I).countable_toSet
      fun i _ ↦ measurableSet_fractImage (hQm i)
  have hLt_meas : MeasurableSet L_t := measurableSet_coverageInterval ψ t
  have h𝒥_meas : ∀ J ∈ 𝒥, MeasurableSet (fractImage (B J)) := fun J hJ ↦
    measurableSet_fractImage (hBm J
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1).trans hI)
      (Finset.mem_filter.mp hJ).2)
  have hB_meas : MeasurableSet B_img := MeasurableSet.biUnion 𝒥.countable_toSet h𝒥_meas
  have hP₀_Ico : P₀ ⊆ Ico (0 : ℝ) 1 := fractImage_subset_Ico _
  have hB_Ico : B_img ⊆ Ico (0 : ℝ) 1 := iUnion₂_subset fun J _ ↦ fractImage_subset_Ico (B J)
  have hdisj_P₀_Lt : Disjoint P₀ L_t := by
    rw [disjoint_left]; intro x hxP hxL
    rw [show P₀ = ⋃ i ∈ Finset.Iio t \ I, fractImage (Q i) from fractImage_biUnion _ _] at hxP
    rcases mem_iUnion₂.mp hxP with ⟨i, hi, hxi⟩
    have hit : i < t := Finset.mem_Iio.mp (Finset.mem_sdiff.mp hi).1
    rcases mem_iUnion₂.mp (hQsupp i hit hxi) with ⟨j, hjle, hxj⟩
    exact (hL_disj (hjle.trans_lt hit).ne).le_bot ⟨hxj, hxL⟩
  have hdisj_PL_B : Disjoint (P₀ ∪ L_t) B_img := by
    rw [disjoint_left]; intro x hxPL hxB
    rcases mem_iUnion₂.mp hxB with ⟨J, hJ, hxJ⟩
    have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
    have hJ_sub : J ⊆ Finset.Iio t := hJI.trans hI
    have hJ_ne : J.Nonempty := (Finset.mem_filter.mp hJ).2
    have hxv := hBsub J hJ_sub hJ_ne hxJ
    rcases hxPL with hxP | hxL
    · rw [show P₀ = ⋃ i ∈ Finset.Iio t \ I, fractImage (Q i) from fractImage_biUnion _ _] at hxP
      rcases mem_iUnion₂.mp hxP with ⟨i, hi, hxi⟩
      have hi_mem : i ∈ prefixFinset q t.1 \ J := by
        rw [Finset.mem_sdiff, prefixFinset_val]
        exact ⟨(Finset.mem_sdiff.mp hi).1, fun hiJ ↦ (Finset.mem_sdiff.mp hi).2 (hJI hiJ)⟩
      exact (mem_iInter₂.mp hxv.2 i hi_mem).2 hxi
    · rcases hJ_ne with ⟨j₀, hj₀⟩
      have hj₀t : j₀ < t := Finset.mem_Iio.mp (hJ_sub hj₀)
      rcases mem_iUnion₂.mp (hQsupp j₀ hj₀t (mem_iInter₂.mp hxv.1 j₀ hj₀)) with ⟨k, hkj, hxk⟩
      exact (hL_disj (hkj.trans_lt hj₀t).ne).le_bot ⟨hxk, hxL⟩
  have hpair_B : Set.PairwiseDisjoint (↑𝒥 : Set (Finset (Fin q))) (fun J ↦ fractImage (B J)) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    have h1 : J₁ ⊆ prefixFinset q t.1 := by
      rw [prefixFinset_val]; exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₁).1).trans hI
    have h2 : J₂ ⊆ prefixFinset q t.1 := by
      rw [prefixFinset_val]; exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₂).1).trans hI
    have h1' : J₁ ⊆ Finset.Iio t := by rwa [← prefixFinset_val]
    have h2' : J₂ ⊆ Finset.Iio t := by rwa [← prefixFinset_val]
    exact (disjoint_vennAtom Q t.1 h1 h2 hne).mono
      (hBsub J₁ h1' (Finset.mem_filter.mp hJ₁).2)
      (hBsub J₂ h2' (Finset.mem_filter.mp hJ₂).2)
  have hvol_total : fractCoverage (⋃ i ∈ (Finset.Iic t \ I : Finset (Fin q)), Q' i) =
      volume.real P₀ + volume.real L_t + ∑ J ∈ 𝒥, volume.real (fractImage (B J)) := by
    rw [fractCoverage_def, hdecomp,
      measureReal_union hdisj_PL_B hB_meas
        (volume_ne_top_of_subset_Ico (union_subset hP₀_Ico (hL_Ico t)))
        (volume_ne_top_of_subset_Ico hB_Ico),
      measureReal_union hdisj_P₀_Lt hLt_meas
        (volume_ne_top_of_subset_Ico hP₀_Ico) (volume_ne_top_of_subset_Ico (hL_Ico t)),
      measureReal_biUnion_finset hpair_B h𝒥_meas
        (fun J _ ↦ volume_ne_top_of_subset_Ico (fractImage_subset_Ico (B J)))]
  have hsum_b : bStep ψ t ∅ + ∑ J ∈ 𝒥, bStep ψ t J = ∑ J ∈ I.powerset, bStep ψ t J := by
    have h𝒥_eq : 𝒥 = I.powerset.erase ∅ := by
      ext J; simp [𝒥, Finset.nonempty_iff_ne_empty, and_comm]
    rw [h𝒥_eq, Finset.add_sum_erase I.powerset (bStep ψ t) (Finset.empty_mem_powerset I)]
  have hB_sum : ∑ J ∈ 𝒥, volume.real (fractImage (B J)) = ∑ J ∈ 𝒥, bStep ψ t J :=
    Finset.sum_congr rfl fun J hJ ↦ hBvol J
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1).trans hI)
      (Finset.mem_filter.mp hJ).2
  have hLt_vol : volume.real L_t = bStep ψ t ∅ := by
    rw [volume_real_coverageInterval hmono t, bStep_empty]
  have hP₀_vol : volume.real P₀ = ψ ((Finset.Iio t \ I : Finset (Fin q)) : Set (Fin q)) := by
    rw [← fractCoverage_def, hprev]
  rw [hvol_total, hP₀_vol, hLt_vol, hB_sum, add_assoc, hsum_b, bStep_sum_powerset ψ t hI]
  ring

private lemma vennAtom_step_eq {q : ℕ} {ψ : Set (Fin q) → ℝ} (hcov : IsCoverageFn ψ)
    (hnorm : IsNormalized ψ) {s : ℕ} (hs_lt : s < q) (Q : Fin q → Set ℝ)
    (hQsupp : ∀ i : Fin q, i.1 < s → fractImage (Q i) ⊆ ⋃ j ≤ i, coverageInterval ψ j)
    (hQvol : ∀ (I : Finset (Fin q)) (hI : I.Nonempty), (∀ i ∈ I, i.1 < s) →
      volume.real (vennAtom Q s I) =
        bStep ψ (I.max' hI) (I.erase (I.max' hI)) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ I.max' hI < j ∧ j.1 < s),
            bStep ψ j I)
    (B : Finset (Fin q) → Set ℝ)
    (hBm : ∀ J ⊆ Finset.Iio ⟨s, hs_lt⟩, J.Nonempty → MeasurableSet (B J))
    (hBsub : ∀ J ⊆ Finset.Iio ⟨s, hs_lt⟩, J.Nonempty → fractImage (B J) ⊆ vennAtom Q s J)
    (hBvol : ∀ J ⊆ Finset.Iio ⟨s, hs_lt⟩, J.Nonempty →
      fractCoverage (B J) = bStep ψ ⟨s, hs_lt⟩ J) :
    let t : Fin q := ⟨s, hs_lt⟩
    let ℐ := (Finset.Iio t).powerset.filter Finset.Nonempty
    let Q' := Function.update Q t (coverageInterval ψ t ∪ ⋃ J ∈ ℐ, B J)
    ∀ (K : Finset (Fin q)) (hK : K.Nonempty), (∀ i ∈ K, i.1 < s + 1) →
      volume.real (vennAtom Q' (s + 1) K) =
        bStep ψ (K.max' hK) (K.erase (K.max' hK)) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ K.max' hK < j ∧ j.1 < s + 1),
            bStep ψ j K := by
  intro t ℐ Q' K hK_ne hK_lt; classical
  obtain ⟨hmono, h0, h1, hL_Ico, hL_disj⟩ := coverageInterval_props hcov hnorm
  have hQ'_lt : ∀ i : Fin q, i.1 < s → Q' i = Q i := fun i hi ↦ by
    have hne : i ≠ t := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
    simp [Q', hne]
  have hQt'_img : fractImage (Q' t) = coverageInterval ψ t ∪ ⋃ J ∈ ℐ, fractImage (B J) := by
    rw [show Q' t = coverageInterval ψ t ∪ ⋃ J ∈ ℐ, B J by simp [Q'], fractImage_union,
      fractImage_biUnion, fractImage_eq_self_of_subset_Ico (hL_Ico t)]
  have hLt_avoid : ∀ i ∈ Finset.Iio t, Disjoint (coverageInterval ψ t) (fractImage (Q i)) := by
    intro i hi; rw [disjoint_left]; intro x hxL hxq
    rcases mem_iUnion₂.mp (hQsupp i (Fin.lt_def.mp (Finset.mem_Iio.mp hi)) hxq) with
      ⟨j, hjle, hxj⟩
    exact (hL_disj (hjle.trans_lt (Finset.mem_Iio.mp hi)).ne).le_bot ⟨hxj, hxL⟩
  have hK_Iic : K ⊆ Finset.Iic t := fun i hi ↦ Finset.mem_Iic.mpr
    (Nat.lt_succ_iff.mp (hK_lt i hi))
  have hpref_s : prefixFinset q s = Finset.Iio t := prefixFinset_val t
  have hpref_s1 : prefixFinset q (s + 1) = Finset.Iic t := prefixFinset_val_succ t
  have hfilter_empty : ∀ m : Fin q, t ≤ m →
      Finset.univ.filter (fun j : Fin q ↦ m < j ∧ j.1 < s + 1) = ∅ := fun m hm ↦ by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hmj, hj⟩; have : t < j := hm.trans_lt hmj; change s < j.1 at this; omega
  by_cases htK : t ∈ K
  · have hmax_t : K.max' hK_ne = t :=
      le_antisymm (Finset.max'_le K hK_ne t fun i hi ↦ Finset.mem_Iic.mp (hK_Iic hi))
        (Finset.le_max' K t htK)
    rw [hmax_t, hfilter_empty t le_rfl, Finset.sum_empty, sub_zero]
    let I := K.erase t
    have hI_sub : I ⊆ Finset.Iio t := fun i hi ↦ by
      rcases Finset.mem_erase.mp hi with ⟨hit, hiK⟩
      exact Finset.mem_Iio.mpr (lt_of_le_of_ne (Finset.mem_Iic.mp (hK_Iic hiK)) hit)
    by_cases hI_ne : I.Nonempty
    · have hI_mem : I ∈ ℐ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI_sub, hI_ne⟩
      have hatom_eq : vennAtom Q' (s + 1) K = fractImage (B I) := by
        have hsdiff : prefixFinset q (s + 1) \ K = prefixFinset q s \ I := by
          rw [hpref_s, hpref_s1]; ext i
          simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Iio, I, Finset.mem_erase]
          exact ⟨fun ⟨hit, hiK⟩ ↦ ⟨lt_of_le_of_ne hit fun h ↦ hiK (h ▸ htK), fun h ↦ hiK h.2⟩,
            fun ⟨hit, hi⟩ ↦ ⟨hit.le, fun hiK ↦ hi ⟨hit.ne, hiK⟩⟩⟩
        have hinter_eq : vennAtom Q' (s + 1) K = fractImage (Q' t) ∩ vennAtom Q s I := by
          rw [vennAtom_def, vennAtom_def, hsdiff]
          have h1' : (⋂ i ∈ K, fractImage (Q' i)) =
              fractImage (Q' t) ∩ ⋂ i ∈ I, fractImage (Q i) := by
            ext x; simp only [mem_inter_iff, mem_iInter]
            refine ⟨fun hx ↦ ⟨hx t htK, fun i hi ↦ ?_⟩, fun ⟨hxt, hxi⟩ i hi ↦ ?_⟩
            · rw [← hQ'_lt i (Fin.lt_def.mp (Finset.mem_Iio.mp (hI_sub hi)))]
              exact hx i (Finset.mem_of_mem_erase hi)
            · rcases eq_or_ne i t with rfl | hit
              · exact hxt
              · rw [hQ'_lt i (Fin.lt_def.mp
                  (Finset.mem_Iio.mp (hI_sub (Finset.mem_erase.mpr ⟨hit, hi⟩))))]
                exact hxi i (Finset.mem_erase.mpr ⟨hit, hi⟩)
          have h2' : (⋂ i ∈ prefixFinset q s \ I, Ico (0 : ℝ) 1 \ fractImage (Q' i)) =
              ⋂ i ∈ prefixFinset q s \ I, Ico (0 : ℝ) 1 \ fractImage (Q i) :=
            iInter₂_congr fun i hi ↦ by
              rw [hQ'_lt i (mem_prefixFinset_iff.mp (Finset.mem_sdiff.mp hi).1)]
          rw [h1', h2', inter_assoc]
        rw [hinter_eq, hQt'_img]
        refine Subset.antisymm ?_ (subset_inter (subset_union_of_subset_right
          (subset_biUnion_of_mem (u := fun J ↦ fractImage (B J)) hI_mem) _)
          (hBsub I hI_sub hI_ne))
        rintro x ⟨(hxL | hxB), hxV⟩
        · rcases hI_ne with ⟨i₀, hi₀⟩
          exact absurd (mem_iInter₂.mp hxV.1 i₀ hi₀)
            ((disjoint_left.mp (hLt_avoid i₀ (hI_sub hi₀))) hxL)
        · rcases mem_iUnion₂.mp hxB with ⟨J, hJ, hxJ⟩
          have hJ_sub : J ⊆ Finset.Iio t := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
          have hJ_ne : J.Nonempty := (Finset.mem_filter.mp hJ).2
          by_cases hJI : J = I
          · rwa [← hJI]
          · have hdisj :=
              disjoint_vennAtom Q s (hpref_s.symm ▸ hJ_sub) (hpref_s.symm ▸ hI_sub) hJI
            exact absurd hxV (disjoint_left.mp hdisj (hBsub J hJ_sub hJ_ne hxJ))
      rw [hatom_eq, ← fractCoverage_def, hBvol I hI_sub hI_ne]
    · rw [Finset.not_nonempty_iff_eq_empty] at hI_ne
      have hK_eq : K = {t} := by
        rw [← Finset.insert_erase htK]; change insert t I = {t}; rw [hI_ne]; rfl
      have hatom_eq : vennAtom Q' (s + 1) K = coverageInterval ψ t := by
        have hsdiff : prefixFinset q (s + 1) \ K = Finset.Iio t := by
          rw [hpref_s1, hK_eq]
          ext i; simp [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Iio, lt_iff_le_and_ne]
        rw [vennAtom_def, hsdiff, hK_eq, Finset.set_biInter_singleton, hQt'_img]
        have h2' : (⋂ i ∈ Finset.Iio t, Ico (0 : ℝ) 1 \ fractImage (Q' i)) =
            ⋂ i ∈ Finset.Iio t, Ico (0 : ℝ) 1 \ fractImage (Q i) :=
          iInter₂_congr fun i hi ↦ by rw [hQ'_lt i (Fin.lt_def.mp (Finset.mem_Iio.mp hi))]
        rw [h2']
        refine Subset.antisymm ?_ (subset_inter subset_union_left fun x hx ↦
          mem_iInter₂.mpr fun i hi ↦
            ⟨hL_Ico t hx, fun hxq ↦ (disjoint_left.mp (hLt_avoid i hi)) hx hxq⟩)
        rintro x ⟨hxL | hxB, hxrest⟩
        · exact hxL
        · rcases mem_iUnion₂.mp hxB with ⟨J, hJ, hxJ⟩
          have hJ_sub : J ⊆ Finset.Iio t := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
          have hJ_ne : J.Nonempty := (Finset.mem_filter.mp hJ).2
          rcases (Finset.mem_filter.mp hJ).2 with ⟨j₀, hj₀⟩
          have hxj₀ := mem_iInter₂.mp (hBsub J hJ_sub hJ_ne hxJ).1 j₀ hj₀
          exact absurd hxj₀ (mem_iInter₂.mp hxrest j₀ (hJ_sub hj₀)).2
      rw [hatom_eq, volume_real_coverageInterval hmono t, show K.erase t = ∅ from hI_ne,
        bStep_empty]
  · have hK_sub : K ⊆ Finset.Iio t := fun i hi ↦
      Finset.mem_Iio.mpr (lt_of_le_of_ne (Finset.mem_Iic.mp (hK_Iic hi)) fun h ↦ htK (h ▸ hi))
    have hK_mem : K ∈ ℐ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK_sub, hK_ne⟩
    have hm_lt : K.max' hK_ne < t := Finset.mem_Iio.mp (hK_sub (Finset.max'_mem K hK_ne))
    have hsdiff : prefixFinset q (s + 1) \ K = insert t (prefixFinset q s \ K) := by
      rw [hpref_s, hpref_s1]; ext i
      simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
      refine ⟨fun ⟨hit, hiK⟩ ↦ (eq_or_lt_of_le hit).elim Or.inl fun h ↦ Or.inr ⟨h, hiK⟩, ?_⟩
      rintro (rfl | ⟨hit, hiK⟩)
      exacts [⟨le_rfl, htK⟩, ⟨hit.le, hiK⟩]
    have hatom_eq : vennAtom Q' (s + 1) K = vennAtom Q s K \ fractImage (B K) := by
      have h1' : (⋂ i ∈ K, fractImage (Q' i)) = ⋂ i ∈ K, fractImage (Q i) :=
        iInter₂_congr fun i hi ↦ by rw [hQ'_lt i (Fin.lt_def.mp (Finset.mem_Iio.mp (hK_sub hi)))]
      have h2' : (⋂ i ∈ prefixFinset q s \ K, Ico (0 : ℝ) 1 \ fractImage (Q' i)) =
          ⋂ i ∈ prefixFinset q s \ K, Ico (0 : ℝ) 1 \ fractImage (Q i) :=
        iInter₂_congr fun i hi ↦ by
          rw [hQ'_lt i (mem_prefixFinset_iff.mp (Finset.mem_sdiff.mp hi).1)]
      have hv_split : vennAtom Q' (s + 1) K = vennAtom Q s K \ fractImage (Q' t) := by
        rw [vennAtom_def, hsdiff, Finset.set_biInter_insert, h1', h2']
        ext x; simp only [vennAtom_def, mem_inter_iff, mem_sdiff]
        exact ⟨fun ⟨hx1, ⟨_, hxnt⟩, hx2⟩ ↦ ⟨⟨hx1, hx2⟩, hxnt⟩,
          fun ⟨⟨hx1, hx2⟩, hxnt⟩ ↦ ⟨hx1, ⟨vennAtom_subset_Ico Q s hK_ne ⟨hx1, hx2⟩, hxnt⟩, hx2⟩⟩
      rw [hv_split, hQt'_img]; refine Subset.antisymm ?_ ?_
      · rintro x ⟨hxV, hxnot⟩
        exact ⟨hxV, fun hxB ↦ hxnot (Or.inr (mem_biUnion hK_mem hxB))⟩
      · rintro x ⟨hxV, hxnot⟩; refine ⟨hxV, ?_⟩; rintro (hxL | hxB)
        · rcases hK_ne with ⟨i₀, hi₀⟩
          exact (disjoint_left.mp (hLt_avoid i₀ (hK_sub hi₀))) hxL (mem_iInter₂.mp hxV.1 i₀ hi₀)
        · rcases mem_iUnion₂.mp hxB with ⟨J, hJ, hxJ⟩
          have hJ_sub : J ⊆ Finset.Iio t := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
          have hJ_ne : J.Nonempty := (Finset.mem_filter.mp hJ).2
          by_cases hJK : J = K
          · exact hxnot (hJK ▸ hxJ)
          · exact disjoint_left.mp (disjoint_vennAtom Q s (hpref_s.symm ▸ hJ_sub)
              (hpref_s.symm ▸ hK_sub) hJK) (hBsub J hJ_sub hJ_ne hxJ) hxV
    have hvol_diff : volume.real (vennAtom Q' (s + 1) K) =
        volume.real (vennAtom Q s K) - volume.real (fractImage (B K)) := by
      rw [hatom_eq]
      exact measureReal_sdiff (hBsub K hK_sub hK_ne)
        (measurableSet_fractImage (hBm K hK_sub hK_ne))
        (volume_ne_top_of_subset_Ico (vennAtom_subset_Ico Q s hK_ne))
    have hfilt_split : Finset.univ.filter (fun j : Fin q ↦ K.max' hK_ne < j ∧ j.1 < s + 1) =
        insert t (Finset.univ.filter (fun j : Fin q ↦ K.max' hK_ne < j ∧ j.1 < s)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun ⟨hmj, hj⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hj_eq | hj_lt
        exacts [Or.inl (Fin.ext hj_eq), Or.inr ⟨hmj, hj_lt⟩]
      · rintro (rfl | ⟨hmj, hj_lt⟩)
        exacts [⟨hm_lt, Nat.lt_succ_self s⟩, ⟨hmj, Nat.lt_succ_of_lt hj_lt⟩]
    have ht_not_filt : t ∉ Finset.univ.filter (fun j : Fin q ↦ K.max' hK_ne < j ∧ j.1 < s) := by
      simp [t]
    rw [hvol_diff, ← fractCoverage_def, hBvol K hK_sub hK_ne,
      hQvol K hK_ne (fun i hi ↦ Fin.lt_def.mp (Finset.mem_Iio.mp (hK_sub hi))),
      hfilt_split, Finset.sum_insert ht_not_filt]
    ring

private lemma exists_subpartition_prefix {q : ℕ} (hq : 0 < q) {ψ : Set (Fin q) → ℝ}
    (hcov : IsCoverageFn ψ) (hnorm : IsNormalized ψ) :
    ∀ (s : ℕ), 1 ≤ s → s ≤ q →
      ∃ Q : Fin q → Set ℝ,
        (∀ i, MeasurableSet (Q i)) ∧
        (∀ i, coverageInterval ψ i ⊆ Q i) ∧
        (∀ i, Q i ⊆ coverageInterval ψ i ∪
          if 0 < i.1 ∧ i.1 < s then Ico (i.1 : ℝ) ((i.1 : ℝ) + 1) else ∅) ∧
        (∀ i : Fin q, i.1 < s → fractImage (Q i) ⊆ ⋃ j ≤ i, coverageInterval ψ j) ∧
        (∀ (I : Finset (Fin q)) (hI : I.Nonempty), (∀ i ∈ I, i.1 < s) →
          volume.real (vennAtom Q s I) =
            bStep ψ (I.max' hI) (I.erase (I.max' hI)) -
              ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ I.max' hI < j ∧ j.1 < s),
                bStep ψ j I) ∧
        (∀ (t : Fin q), t.1 < s → ∀ I ⊆ Finset.Iio t,
          fractCoverage (⋃ i ∈ (Finset.Iic t \ I : Finset (Fin q)), Q i) =
            ψ ((Finset.Iic t \ I : Finset (Fin q)) : Set (Fin q))) := by
  obtain ⟨hmono, h0, h1, hL_Ico, -⟩ := coverageInterval_props hcov hnorm
  intro s hs1 hsq; induction s, hs1 using Nat.le_induction with
  | base =>
    refine ⟨coverageInterval ψ, fun i ↦ measurableSet_coverageInterval ψ i, fun _ ↦ Subset.rfl,
      fun _ ↦ subset_union_left, fun i _ ↦ ?_, fun I hI_ne hI_lt ↦ ?_, fun t ht I hI ↦ ?_⟩
    · rw [fractImage_eq_self_of_subset_Ico (hL_Ico i)]
      exact fun _ hx ↦ mem_iUnion₂.mpr ⟨i, le_rfl, hx⟩
    · have hI0 : I = {⟨0, hq⟩} := by
        ext i; simp only [Finset.mem_singleton]
        refine ⟨fun hi ↦ Fin.ext (Nat.lt_one_iff.mp (hI_lt i hi)), fun h ↦ ?_⟩
        rcases hI_ne with ⟨j, hj⟩
        exact h ▸ (Fin.ext (Nat.lt_one_iff.mp (hI_lt j hj)) : j = ⟨0, hq⟩) ▸ hj
      have hmax0 : I.max' hI_ne = ⟨0, hq⟩ := by subst hI0; simp
      have herase0 : I.erase (I.max' hI_ne) = ∅ := by rw [hmax0, hI0]; simp
      have hsdiff0 : prefixFinset q 1 \ I = ∅ := by
        ext i; simp only [Finset.mem_sdiff, mem_prefixFinset_iff, Finset.notMem_empty, iff_false]
        exact fun ⟨hi1, hiI⟩ ↦
          hiI (hI0 ▸ Finset.mem_singleton.mpr (Fin.ext (Nat.lt_one_iff.mp hi1)))
      have hfilt0 : Finset.univ.filter (fun j : Fin q ↦ I.max' hI_ne < j ∧ j.1 < 1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hmj hj1
        have hj0 : j = ⟨0, hq⟩ := Fin.ext (Nat.lt_one_iff.mp hj1)
        rw [hmax0, hj0] at hmj; exact Nat.lt_irrefl 0 hmj
      rw [hfilt0, Finset.sum_empty, sub_zero, herase0, hmax0, bStep_empty, vennAtom_def, hsdiff0,
        hI0, Finset.set_biInter_singleton, ← Finset.set_biInter_coe, Finset.coe_empty,
        biInter_empty, inter_univ, fractImage_eq_self_of_subset_Ico (hL_Ico ⟨0, hq⟩),
        volume_real_coverageInterval hmono]
    · have ht0 : t = ⟨0, hq⟩ := Fin.ext (Nat.lt_one_iff.mp ht); subst ht0
      have hI0 : I = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦
        Nat.not_lt_zero i.1 (Fin.lt_def.mp (Finset.mem_Iio.mp (hI hi)))
      have hiic0 : Finset.Iic (⟨0, hq⟩ : Fin q) = {⟨0, hq⟩} := by
        ext i; simp [Fin.ext_iff, Fin.le_def]
      have hiio0 : (Finset.Iio (⟨0, hq⟩ : Fin q) : Set (Fin q)) = ∅ := by
        ext i; simp [Fin.lt_def]
      rw [hI0, Finset.sdiff_empty, hiic0, Finset.set_biUnion_singleton, fractCoverage_def,
        fractImage_eq_self_of_subset_Ico (hL_Ico ⟨0, hq⟩), volume_real_coverageInterval hmono,
        hiio0, h0, sub_zero]
      congr 1; ext i; simp [Fin.ext_iff, Fin.le_def]
  | succ s hs1 ih =>
    obtain ⟨Q, hQm, hQL, hQ_supp_box, hQsupp, hQvol, hQphi⟩ := ih (Nat.le_of_succ_le hsq)
    let t : Fin q := ⟨s, hsq⟩
    let ℐ : Finset (Finset (Fin q)) := (Finset.Iio t).powerset.filter Finset.Nonempty
    have hQt_eq : Q t = coverageInterval ψ t := by
      refine Subset.antisymm ?_ (hQL t)
      have hbox := hQ_supp_box t; split_ifs at hbox with hc
      · exact absurd hc.2 (Nat.lt_irrefl s)
      · exact hbox.trans (by rw [union_empty])
    have hpiece : ∀ J : Finset (Fin q), ∃ B : Set ℝ,
        (J ∈ ℐ → MeasurableSet B ∧ B ⊆ Ico (t.1 : ℝ) ((t.1 : ℝ) + 1) ∧
          fractImage B ⊆ vennAtom Q s J ∧ fractCoverage B = bStep ψ t J) := fun J ↦ by
      by_cases hJ : J ∈ ℐ
      · have hJ_sub : J ⊆ Finset.Iio t := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
        have hJ_ne : J.Nonempty := (Finset.mem_filter.mp hJ).2
        obtain ⟨B, hBm, hBIco, hBsub, hBcov⟩ :=
          exists_vennAtom_piece hcov hnorm Q hQm hQL (fun i hi ↦ hQsupp i hi) hJ_sub hJ_ne (by
            have hfilt : Finset.univ.filter (fun j : Fin q ↦ J.max' hJ_ne < j ∧ j.1 < s) =
                Finset.Ioo (J.max' hJ_ne) t := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]; rfl
            rw [← hfilt]
            exact hQvol J hJ_ne fun i hi ↦ Fin.lt_def.mp (Finset.mem_Iio.mp (hJ_sub hi)))
        exact ⟨B, fun _ ↦ ⟨hBm, hBIco, fun _ ⟨x, hx, heq⟩ ↦ heq ▸ (hBsub hx).1, hBcov⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hJ⟩
    choose B hB using hpiece
    let Q' : Fin q → Set ℝ := Function.update Q t (Q t ∪ ⋃ J ∈ ℐ, B J)
    have hQ'_eq : Q' = Function.update Q t (coverageInterval ψ t ∪ ⋃ J ∈ ℐ, B J) := by
      simp [Q', hQt_eq]
    have hBm : ∀ J ⊆ Finset.Iio t, J.Nonempty → MeasurableSet (B J) := fun J hJ1 hJ2 ↦
      (hB J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ1, hJ2⟩)).1
    have hBsub : ∀ J ⊆ Finset.Iio t, J.Nonempty → fractImage (B J) ⊆ vennAtom Q t.1 J :=
      fun J hJ1 hJ2 ↦ (hB J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ1, hJ2⟩)).2.2.1
    have hBvol : ∀ J ⊆ Finset.Iio t, J.Nonempty → fractCoverage (B J) = bStep ψ t J :=
      fun J hJ1 hJ2 ↦ (hB J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ1, hJ2⟩)).2.2.2
    refine ⟨Q', fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, ?_, fun t' ht' I hI ↦ ?_⟩
    · rcases eq_or_ne i t with rfl | hit
      · rw [hQ'_eq, Function.update_self]
        exact (measurableSet_coverageInterval ψ t).union
          (MeasurableSet.biUnion ℐ.countable_toSet fun J hJ ↦ (hB J hJ).1)
      · simp [Q', hit, hQm i]
    · rcases eq_or_ne i t with rfl | hit
      · rw [hQ'_eq, Function.update_self]; exact subset_union_left
      · simp [Q', hit, hQL i]
    · rcases eq_or_ne i t with rfl | hit
      · rw [hQ'_eq, Function.update_self]; split_ifs with hc
        · exact union_subset_union_right _ (iUnion₂_subset fun J hJ ↦ (hB J hJ).2.1)
        · exact absurd ⟨hs1, Nat.lt_succ_self s⟩ hc
      · simp only [Q', Function.update_of_ne hit]
        refine (hQ_supp_box i).trans (union_subset_union_right _ ?_)
        split_ifs with hcond1 hcond2 hcond2
        exacts [Subset.rfl, absurd ⟨hcond1.1, Nat.lt_succ_of_lt hcond1.2⟩ hcond2, empty_subset _,
          Subset.rfl]
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with his | his
      · have hit : i = t := Fin.ext his; subst hit
        rw [hQ'_eq, Function.update_self, fractImage_union, fractImage_biUnion,
          fractImage_eq_self_of_subset_Ico (hL_Ico t)]
        refine union_subset (fun _ hx ↦ mem_iUnion₂.mpr ⟨t, le_rfl, hx⟩)
          (iUnion₂_subset fun J hJ ↦ ?_)
        have hJ_sub : J ⊆ Finset.Iio t := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
        have hJ_ne : J.Nonempty := (Finset.mem_filter.mp hJ).2
        have hJ_pref : J ⊆ prefixFinset q s := by rwa [prefixFinset_val t]
        exact ((hB J hJ).2.2.1.trans
          (vennAtom_subset_coverageInterval_min' hmono h0 h1 Q s hQL hQsupp hJ_pref hJ_ne)).trans
          fun _ hx ↦ mem_iUnion₂.mpr
            ⟨J.min' hJ_ne, (Finset.mem_Iio.mp (hJ_sub (Finset.min'_mem J hJ_ne))).le, hx⟩
      · have hit : i ≠ t := fun h ↦ by subst h; exact Nat.lt_irrefl _ his
        simp only [Q', Function.update_of_ne hit]; exact hQsupp i his
    · rw [hQ'_eq]
      exact vennAtom_step_eq hcov hnorm hsq Q hQsupp hQvol B hBm hBsub hBvol
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht') with hts | hts
      · have htt : t' = t := Fin.ext hts; subst htt
        have hprev : fractCoverage (⋃ i ∈ (Finset.Iio t \ I : Finset (Fin q)), Q i) =
            ψ ((Finset.Iio t \ I : Finset (Fin q)) : Set (Fin q)) := by
          by_cases hne : (Finset.Iio t \ I).Nonempty
          · let K := Finset.Iio t \ I
            let t₁ := K.max' hne
            have ht₁_lt : t₁ < t := Finset.mem_Iio.mp (Finset.mem_sdiff.mp (K.max'_mem hne)).1
            let I₁ := Finset.Iic t₁ \ K
            have hI₁ : I₁ ⊆ Finset.Iio t₁ := fun i hi ↦ by
              rcases Finset.mem_sdiff.mp hi with ⟨hi1, hiK⟩
              exact Finset.mem_Iio.mpr
                (lt_of_le_of_ne (Finset.mem_Iic.mp hi1) fun h ↦ hiK (h ▸ K.max'_mem hne))
            have hK_eq : Finset.Iic t₁ \ I₁ = K := by
              ext i; simp only [I₁, Finset.mem_sdiff, Finset.mem_Iic]
              exact ⟨fun ⟨hi1, hi⟩ ↦ by by_contra h; exact hi ⟨hi1, h⟩,
                fun hiK ↦ ⟨K.le_max' i hiK, fun h ↦ h.2 hiK⟩⟩
            have hq_prev := hQphi t₁ ht₁_lt I₁ hI₁
            rwa [hK_eq] at hq_prev
          · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne, h0]
        exact phiStep_sdiff_eq hcov hnorm Q hQm hQt_eq (fun i hi ↦ hQsupp i hi) B hBm hBsub hBvol
          hI hprev
      · have hu_eq : (⋃ i ∈ (Finset.Iic t' \ I : Finset (Fin q)), Q' i) =
            ⋃ i ∈ (Finset.Iic t' \ I : Finset (Fin q)), Q i :=
          iUnion₂_congr fun i hi ↦ by
            have hit : i ≠ t :=
              (lt_of_le_of_lt (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hi).1)
                (Fin.lt_def.mpr hts)).ne
            simp [Q', hit]
        rw [hu_eq]; exact hQphi t' hts I hI

private lemma isUniversalFor_iff {P : SetFnProperty.{0}} {J : Type} {ℬ : Set (Set J)}
    {hℬ : IsSetAlgebra ℬ} {F : Set J → ℝ} :
    IsUniversalFor P ℬ hℬ F ↔
      IsNormalized F ∧ P ℬ hℬ F ∧
        ∀ (n : ℕ), 0 < n → ∀ ψ : Set (Fin n) → ℝ,
          P univ isSetAlgebra_univ ψ → IsNormalized ψ →
          ∃ Q : MeasurablePartition ℬ n, quotientSetFn F Q = ψ := by rfl

/-- Every normalized finite coverage function on `Fin q` ($q > 0$) is a Borel measurable partition
quotient of `fractCoverage`. -/
theorem exists_measurablePartition_fractCoverage (q : ℕ) (hq : 0 < q) (ψ : Set (Fin q) → ℝ)
    (hcov : IsCoverageFn ψ) (hnorm : IsNormalized ψ) :
    ∃ Q : MeasurablePartition borelSetAlgebra q, quotientSetFn fractCoverage Q = ψ := by
  obtain ⟨hmono, h0, h1, hL_Ico, hL_disj⟩ := coverageInterval_props hcov hnorm
  obtain ⟨Q₀, hQm, hQL, hQ_box, _, _, hQphi⟩ :=
    exists_subpartition_prefix hq hcov hnorm q hq le_rfl
  have hQ₀_disj : Pairwise (Disjoint on Q₀) := by
    intro i j hij; change Disjoint (Q₀ i) (Q₀ j); rw [disjoint_left]; intro x hxi hxj
    have hbi := hQ_box i hxi
    have hbj := hQ_box j hxj
    have hIco_disj : ∀ (a b : ℕ), a ≠ b → Disjoint (Ico (a : ℝ) ((a : ℝ) + 1))
        (Ico (b : ℝ) ((b : ℝ) + 1)) := fun a b hab ↦ by
      wlog hlt : a < b generalizing a b
      · exact (this b a hab.symm ((le_of_not_gt hlt).lt_of_ne hab.symm)).symm
      exact disjoint_left.mpr fun z hza hzb ↦ not_lt.mpr (by
        have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
        exact hle.trans hzb.1) hza.2
    rcases hbi with hiL | hiB
    · rcases hbj with hjL | hjB
      · exact (hL_disj hij).le_bot ⟨hiL, hjL⟩
      · split_ifs at hjB with hpos
        · exact (hIco_disj 0 j.1 hpos.1.ne).le_bot ⟨by simpa using hL_Ico i hiL, hjB⟩
        · exact hjB
    · split_ifs at hiB with hposi
      · rcases hbj with hjL | hjB
        · exact (hIco_disj i.1 0 hposi.1.ne').le_bot ⟨hiB, by simpa using hL_Ico j hjL⟩
        · split_ifs at hjB with hposj
          · exact (hIco_disj i.1 j.1 (Fin.val_ne_of_ne hij)).le_bot ⟨hiB, hjB⟩
          · exact hjB
      · exact hiB
  let U : Set ℝ := ⋃ j : Fin q, Q₀ j
  have hUm : MeasurableSet U := MeasurableSet.iUnion hQm
  let Q : Fin q → Set ℝ := fun i ↦ Q₀ i ∪ ((Int.fract ⁻¹' coverageInterval ψ i) \ U)
  have hQ_mem : ∀ i, Q i ∈ borelSetAlgebra := fun i ↦ by
    rw [mem_borelSetAlgebra_iff]
    exact (hQm i).union
      (((measurableSet_coverageInterval ψ i).preimage measurable_fract).diff hUm)
  have hQ_disj : Pairwise (Disjoint on Q) := by
    intro i j hij; change Disjoint (Q i) (Q j); rw [disjoint_left]; intro x hxi hxj
    rcases hxi with hxi0 | ⟨hxiL, hxiU⟩
    · rcases hxj with hxj0 | ⟨hxjL, hxjU⟩
      · exact (hQ₀_disj hij).le_bot ⟨hxi0, hxj0⟩
      · exact hxjU (mem_iUnion.mpr ⟨i, hxi0⟩)
    · rcases hxj with hxj0 | ⟨hxjL, hxjU⟩
      · exact hxiU (mem_iUnion.mpr ⟨j, hxj0⟩)
      · exact (hL_disj hij).le_bot ⟨hxiL, hxjL⟩
  have hQ_univ : (⋃ i, Q i) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hxU : x ∈ U
    · rcases mem_iUnion.mp hxU with ⟨i, hi⟩; exact ⟨i, Or.inl hi⟩
    · have hfx : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      rw [← iUnion_coverageInterval hq hmono h0 h1] at hfx
      rcases mem_iUnion.mp hfx with ⟨i, hi⟩; exact ⟨i, Or.inr ⟨hi, hxU⟩⟩
  have hQ_fr : ∀ i, fractImage (Q i) = fractImage (Q₀ i) := fun i ↦ by
    rw [show Q i = Q₀ i ∪ ((Int.fract ⁻¹' coverageInterval ψ i) \ U) from rfl, fractImage_union]
    refine Subset.antisymm (union_subset Subset.rfl ?_) subset_union_left
    rintro y ⟨x, ⟨hxL, _⟩, rfl⟩
    rw [← fractImage_eq_self_of_subset_Ico (hL_Ico i)] at hxL
    exact fractImage_mono (hQL i) hxL
  let part : MeasurablePartition borelSetAlgebra q := ⟨Q, hQ_mem, hQ_disj, hQ_univ⟩
  refine ⟨part, ?_⟩; ext X; rw [quotientSetFn_apply]
  change fractCoverage (⋃ i ∈ X, Q i) = ψ X
  rw [fractCoverage_def, fractImage_biUnion]
  have hfr_eq : (⋃ i ∈ X, fractImage (Q i)) = ⋃ i ∈ X, fractImage (Q₀ i) :=
    iUnion₂_congr fun i _ ↦ hQ_fr i
  rw [hfr_eq, ← fractImage_biUnion, ← fractCoverage_def]
  classical
  by_cases hX : X.toFinset.Nonempty
  · let K := X.toFinset
    let t := K.max' hX
    let I := Finset.Iic t \ K
    have hI : I ⊆ Finset.Iio t := fun i hi ↦ by
      rcases Finset.mem_sdiff.mp hi with ⟨hi1, hiK⟩
      exact Finset.mem_Iio.mpr
        (lt_of_le_of_ne (Finset.mem_Iic.mp hi1) fun h ↦ hiK (h ▸ K.max'_mem hX))
    have hK_eq : Finset.Iic t \ I = K := by
      ext i; simp only [I, Finset.mem_sdiff, Finset.mem_Iic]
      exact ⟨fun ⟨hi1, hi⟩ ↦ by by_contra h; exact hi ⟨hi1, h⟩,
        fun hiK ↦ ⟨K.le_max' i hiK, fun h ↦ h.2 hiK⟩⟩
    have hU_eq : (⋃ i ∈ X, Q₀ i) = ⋃ i ∈ (Finset.Iic t \ I : Finset (Fin q)), Q₀ i := by
      rw [hK_eq]; ext z; simp [K]
    have hX_eq : ((Finset.Iic t \ I : Finset (Fin q)) : Set (Fin q)) = X := by
      rw [hK_eq]; ext z; simp [K]
    rw [hU_eq, ← hX_eq]
    exact hQphi t t.isLt I hI
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    have hXe : X = ∅ := Set.toFinset_eq_empty.mp hX; rw [hXe]; simp [h0]

/-- The explicit fractional-part set function $\Phi(A) = \lambda(\{\mathrm{fr}(a) \mid a \in A\})$
is universal for normalized coverage functions on the Borel $\sigma$-algebra of $\mathbb{R}$. -/
theorem isUniversalFor_fractCoverage :
    IsUniversalFor (fun ℬ _ φ ↦ IsNormalized φ ∧ IsSetAlgCoverage ℬ φ)
      borelSetAlgebra isSetAlgebra_borel fractCoverage := by
  rw [isUniversalFor_iff]
  refine ⟨isNormalized_fractCoverage,
    ⟨isNormalized_fractCoverage, isSetAlgCoverage_fractCoverage⟩,
    fun q hq ψ ⟨_, hcov⟩ hnorm ↦ ?_⟩
  exact exists_measurablePartition_fractCoverage q hq ψ (isSetAlgCoverage_univ_iff.mp hcov) hnorm

end UniversalConstruction

end Papers.arxiv_2411_02197
