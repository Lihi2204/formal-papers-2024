module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, "Remarks on some Limit
   Geometric Properties related to an Idempotent and Non-Associative Algebraic Structure",
   arXiv:2401.07317, https://arxiv.org/abs/2401.07317v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07317.LimitOps
public import Papers.arxiv_2401_07317.FormsAndDeterminants
public import Papers.arxiv_2401_07317.LimitLines
public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Parallel Limit Lines, Hyperplane Limits, and Planar Characterization

Formalizes Section 4.3 (`\subsection{Parallel Lines}`, lines 2449–2723) of Walter Briec's paper
*Remarks on some Limit Geometric Properties related to an Idempotent and Non-Associative Algebraic
Structure* (`arXiv:2401.07317v2`) strictly inside `namespace Papers.arxiv_2401_07317` under
standard Lean axioms.

## Main declarations

* `AreFParallel`, `halfLine_inclusion_of_areFParallel`,
  `halfLine_inclusion_of_areFParallel_of_agreeSupport_empty`: `ϝ`-parallelism and half-line
  inclusion properties under matching agreement-support offsets.
* `phiHyperplane`, `limitHyperplane`, `phiHyperplane_eq_preimage_affineSpan`,
  `seqSetLiminf_phiHyperplane_eq`, `seqSetLimsup_phiHyperplane_eq`: `φ_p`-hyperplanes as
  `φ_p`-preimages of affine spans and Kuratowski–Painlevé limit convergence
  `Lim_{p → ∞} H_p(V) = {x | ⟨a, x⟩_∞^- ≤ |V|_∞ ≤ ⟨a, x⟩_∞^+}` when `|V|_∞ ≠ 0`
  (Proposition `Hyperplane`, proved under standard Lean axioms).
* `boxLine2D`, `limitLine_eq_boxLine2D`, `exists_normal_eq_of_areFParallel_fin2`,
  `expl_parallel_2d`: universal 2D algebraic characterization of `𝒟^∞(x, y)` for all `x ≠ y`,
  parallel normal-form reduction, and the 2D parallel example.
* `exists_parallel_distinct_infinite_inter`, `exists_infinite_limitLines_through_two_points`,
  `exists_nonparallel_infinite_inter`, `exists_two_points_not_spanning_limitLine`:
  non-Euclidean planar incidence theorems `(i)–(iv)` from Figures 12–13.

## Source correspondence

Section 4.3 (`lines 2449–2723`) of `main.tex`:
- `lines 2452–2455`: `AreFParallel`, `halfLine_inclusion_of_areFParallel`.
- `lines 2628–2636` (Figures 12–13): `exists_parallel_distinct_infinite_inter`,
  `exists_infinite_limitLines_through_two_points`, `exists_nonparallel_infinite_inter`,
  `exists_two_points_not_spanning_limitLine`.
- `lines 2642–2644` (`prop:Hyperplane`): `phiHyperplane`, `limitHyperplane`,
  `phiHyperplane_eq_preimage_affineSpan`, `seqSetLiminf_phiHyperplane_eq`,
  `seqSetLimsup_phiHyperplane_eq`.
- `lines 2655–2722`: `boxLine2D`, `limitLine_eq_boxLine2D`,
  `exists_normal_eq_of_areFParallel_fin2`, `expl_parallel_2d`.

## Formalization Notes

- In Eq. (lines 2657 and 2705–2708), the source writes `(x₂ ⊟ y₂) z₁` and `(y₁ ⊟ x₁) z₂` with
  signs inverted relative to `|x, y|_∞ = x₁ y₂ ⊟ x₂ y₁`; Proposition `Hyperplane` gives
  `boxminus (y 1) (x 1)` and `boxminus (x 0) (y 0)`, formalized in `boxLine2D` and
  `expl_parallel_2d` (with consistent normal `![2, -3]` and constants `6` and `-12`).
- In Lemma (lines 2662–2665), the source appends an extraneous trailing `≤ c` on `⟨a, z⟩_∞^+` in
  both set displays; `exists_normal_eq_of_areFParallel_fin2` formalizes the corrected form
  `⟨a, z⟩_∞^- ≤ c ≤ ⟨a, z⟩_∞^+` and `⟨a, z⟩_∞^- ≤ d ≤ ⟨a, z⟩_∞^+`.
- In line 2454, half-line inclusion requires matching offsets on `agreeSupport`
  (`projCoords (agreeSupport x y) x = projCoords (agreeSupport u v) u`), made explicit in
  `halfLine_inclusion_of_areFParallel`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix

namespace Papers.arxiv_2401_07317

/-! ### Private algebraic, smile, and asymptotic helpers -/

section Helpers

private lemma boxminus_swap (x y : ℝ) : boxminus x y = -boxminus y x := by
  rw [boxminus_def, boxminus_def, neg_boxplus, neg_neg, boxplus_comm]

private lemma vecBoxminus_swap {n : ℕ} (x y : Fin n → ℝ) :
    vecBoxminus x y = -vecBoxminus y x := by
  ext i; simp only [Pi.neg_apply, vecBoxminus_apply]; exact boxminus_swap (x i) (y i)

private lemma smileMinus_mul_nonneg {α : ℝ} (hα : 0 ≤ α) (u v : ℝ) :
    α * smileMinus u v = smileMinus (α * u) (α * v) := by
  rcases hα.eq_or_lt with rfl | hpos
  · simp [smileMinus_def]
  · rcases lt_trichotomy |u| |v| with hlt | heq | hgt
    · rw [smileMinus_of_abs_lt hlt, smileMinus_of_abs_lt
        (by simpa [abs_mul, abs_of_pos hpos] using mul_lt_mul_of_pos_left hlt hpos)]
    · rw [smileMinus_of_abs_eq heq, smileMinus_of_abs_eq (by simp [abs_mul, heq]),
        mul_min_of_nonneg _ _ hpos.le]
    · rw [smileMinus_of_abs_gt hgt, smileMinus_of_abs_gt
        (by simpa [abs_mul, abs_of_pos hpos] using mul_lt_mul_of_pos_left hgt hpos)]

private lemma smileMinusFinset_mul_nonneg {ι : Type*} (I : Finset ι) {α : ℝ} (hα : 0 ≤ α)
    (u : ι → ℝ) : α * smileMinusFinset I u = smileMinusFinset I (fun i ↦ α * u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [smileMinusFinset_insert ha, smileMinusFinset_insert ha, smileMinus_mul_nonneg hα, ih]

private lemma smileMinusForm_smul_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (a x : Fin n → ℝ) :
    smileMinusForm (α • a) x = α * smileMinusForm a x := by
  rw [smileMinusForm_def, smileMinusForm_def, smileMinusFinset_mul_nonneg _ hα]
  exact smileMinusFinset_congr fun i _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma smilePlusForm_smul_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (a x : Fin n → ℝ) :
    smilePlusForm (α • a) x = α * smilePlusForm a x := by
  rw [smilePlusForm_eq_neg_smileMinusForm, smilePlusForm_eq_neg_smileMinusForm,
    smileMinusForm_smul_nonneg hα]; ring

private lemma smileMinusForm_neg_left {n : ℕ} (a x : Fin n → ℝ) :
    smileMinusForm (-a) x = -smilePlusForm a x := by
  rw [smilePlusForm_eq_neg_smileMinusForm, neg_neg, smileMinusForm_def, smileMinusForm_def]
  exact smileMinusFinset_congr fun i _ ↦ by simp

private lemma smilePlusForm_neg_left {n : ℕ} (a x : Fin n → ℝ) :
    smilePlusForm (-a) x = -smileMinusForm a x := by
  rw [smilePlusForm_eq_neg_smileMinusForm, smileMinusForm_neg_left,
    smilePlusForm_eq_neg_smileMinusForm, neg_neg, neg_neg]

private lemma smile_ineq_smul_iff {n : ℕ} {α : ℝ} (hα : α ≠ 0) (a z : Fin n → ℝ) (c : ℝ) :
    (smileMinusForm (α • a) z ≤ c ∧ c ≤ smilePlusForm (α • a) z) ↔
      (smileMinusForm a z ≤ α⁻¹ * c ∧ α⁻¹ * c ≤ smilePlusForm a z) := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hnpos : 0 ≤ -α := neg_nonneg.mpr hneg.le
    have hsm : α • a = -((-α) • a) := by ext i; simp
    rw [hsm, smileMinusForm_neg_left, smilePlusForm_neg_left, smilePlusForm_smul_nonneg hnpos,
      smileMinusForm_smul_nonneg hnpos]
    have hmul_rev (u : ℝ) : α * u ≤ c ↔ α⁻¹ * c ≤ u :=
      ⟨fun hle ↦ by
        have := mul_le_mul_of_nonpos_left hle (inv_nonpos.mpr hneg.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hα, one_mul] at this,
      fun hle ↦ by
        have := mul_le_mul_of_nonpos_left hle hneg.le
        rwa [← mul_assoc, mul_inv_cancel₀ hα, one_mul] at this⟩
    have hmul_rev' (u : ℝ) : c ≤ α * u ↔ u ≤ α⁻¹ * c :=
      ⟨fun hle ↦ by
        have := mul_le_mul_of_nonpos_left hle (inv_nonpos.mpr hneg.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hα, one_mul] at this,
      fun hle ↦ by
        have := mul_le_mul_of_nonpos_left hle hneg.le
        rwa [← mul_assoc, mul_inv_cancel₀ hα, one_mul] at this⟩
    rw [show -((-α) * smilePlusForm a z) = α * smilePlusForm a z by ring,
      show -((-α) * smileMinusForm a z) = α * smileMinusForm a z by ring,
      hmul_rev, hmul_rev', and_comm]
  · rw [smileMinusForm_smul_nonneg hpos.le, smilePlusForm_smul_nonneg hpos.le]
    exact and_congr
      ⟨fun h ↦ (le_inv_mul_iff₀ hpos).mpr (by simpa [mul_comm] using h),
        fun h ↦ by simpa [mul_comm] using (le_inv_mul_iff₀ hpos).mp h⟩
      ⟨fun h ↦ (inv_mul_le_iff₀ hpos).mpr (by simpa [mul_comm] using h),
        fun h ↦ by simpa [mul_comm] using (inv_mul_le_iff₀ hpos).mp h⟩

private lemma smileMinus_le_zero_and_zero_le_smilePlus_iff (u v : ℝ) :
    (smileMinus u v ≤ 0 ∧ 0 ≤ smilePlus u v) ↔ u = -v := by
  refine ⟨fun ⟨hm, hp⟩ ↦ ?_, fun huv ↦ ?_⟩
  · rw [smilePlus_def, neg_nonneg] at hp
    rcases lt_trichotomy |u| |v| with hlt | heq | hgt
    · rw [smileMinus_of_abs_lt hlt] at hm
      rw [smileMinus_of_abs_lt (by simpa [abs_neg] using hlt)] at hp
      have hv0 : v = 0 := le_antisymm hm (by linarith)
      rw [hv0, abs_zero] at hlt; exact absurd hlt (abs_nonneg u).not_gt
    · rcases abs_eq_abs.mp heq with rfl | huv
      · rw [smileMinus_self] at hm; rw [← neg_neg u, neg_neg, smileMinus_self] at hp
        have hu0 : u = 0 := le_antisymm hm (by linarith)
        simp [hu0]
      · exact huv
    · rw [smileMinus_of_abs_gt hgt] at hm
      rw [smileMinus_of_abs_gt (by simpa [abs_neg] using hgt)] at hp
      have hu0 : u = 0 := le_antisymm hm (by linarith)
      rw [hu0, abs_zero] at hgt; exact absurd hgt (abs_nonneg v).not_gt
  · rw [huv, smileMinus_def, smilePlus_def, smileMinus_def]
    simp only [abs_neg, lt_self_iff_false, ↓reduceIte, neg_neg, min_le_iff, neg_nonneg]
    rcases le_total 0 v with hv | hv
    · exact ⟨Or.inl (neg_nonpos.mpr hv), Or.inr (neg_nonpos.mpr hv)⟩
    · exact ⟨Or.inr hv, Or.inl hv⟩

private lemma smileMinusForm_fin2 (a z : Fin 2 → ℝ) :
    smileMinusForm a z = smileMinus (a 0 * z 0) (a 1 * z 1) := by
  rw [smileMinusForm_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    smileMinusFinset_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma smilePlusForm_fin2 (a z : Fin 2 → ℝ) :
    smilePlusForm a z = smilePlus (a 0 * z 0) (a 1 * z 1) := by
  rw [smilePlusForm_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    smilePlusFinset_def, smileMinusFinset_pair (by decide : (0 : Fin 2) ≠ 1), smilePlus_def]

private lemma abs_smileMinusFinset_le_sup' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    (u : ι → ℝ) : |smileMinusFinset I u| ≤ I.sup' hI (fun i ↦ |u i|) := by
  classical
  let Ip := I.filter fun i ↦ 0 < u i
  let Im := I.filter fun i ↦ u i < 0
  have hman := smileMinusFinset_eq_manysmiles (I := I) (u := u)
  by_cases hpos : Ip.Nonempty
  · by_cases hcond : Im = ∅ ∨ ∃ hneg : Im.Nonempty, Im.sup' hneg (fun i ↦ |u i|) < Ip.sup' hpos u
    · rw [hman.1 hpos hcond]
      obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hpos u
      rw [hi₀_eq]
      exact Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_filter.mp hi₀).1
    · have hne_im : Im.Nonempty := by
        by_contra hemp; exact hcond (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hemp))
      have hle : Ip.sup' hpos u ≤ Im.sup' hne_im (fun i ↦ |u i|) := by
        by_contra hlt; push Not at hlt; exact hcond (Or.inr ⟨hne_im, hlt⟩)
      rw [hman.2 hne_im (Or.inr ⟨hpos, hle⟩)]
      obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne_im u
      rw [hi₀_eq]
      exact Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_filter.mp hi₀).1
  · by_cases hneg : Im.Nonempty
    · rw [hman.2 hneg (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hpos))]
      obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hneg u
      rw [hi₀_eq]
      exact Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_filter.mp hi₀).1
    · have hall0 : ∀ i ∈ I, u i = 0 := fun i hi ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hneg ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
        · exact hpos ⟨i, Finset.mem_filter.mpr ⟨hi, hgt⟩⟩
      rw [smileMinusFinset_eq_zero_of_all_zero hall0, abs_zero]
      obtain ⟨i₀, hi₀⟩ := hI
      exact (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |u i|) hi₀)

private lemma abs_smilePlusFinset_le_sup' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    (u : ι → ℝ) : |smilePlusFinset I u| ≤ I.sup' hI (fun i ↦ |u i|) := by
  rw [smilePlusFinset_def, abs_neg]
  simpa only [abs_neg] using abs_smileMinusFinset_le_sup' hI (fun i ↦ -u i)

private lemma abs_le_neg_smileMinusFinset_of_nonpos {ι : Type*} {I : Finset ι} {u : ι → ℝ}
    (hm : smileMinusFinset I u ≤ 0) {i : ι} (hi : i ∈ I) : |u i| ≤ -smileMinusFinset I u := by
  classical
  let Ip := I.filter fun j ↦ 0 < u j
  let Im := I.filter fun j ↦ u j < 0
  have hman := smileMinusFinset_eq_manysmiles (I := I) (u := u)
  by_cases hneg : Im.Nonempty
  · by_cases hcond : Ip = ∅ ∨ ∃ hpos : Ip.Nonempty, Ip.sup' hpos u ≤ Im.sup' hneg (fun j ↦ |u j|)
    · have hm_eq : smileMinusFinset I u = Im.inf' hneg u := hman.2 hneg hcond
      have hsup_eq : Im.sup' hneg (fun j ↦ |u j|) = -smileMinusFinset I u := by
        rw [hm_eq]
        refine le_antisymm (Finset.sup'_le hneg _ fun j hj ↦ ?_) ?_
        · rw [abs_of_neg (Finset.mem_filter.mp hj).2]; exact neg_le_neg (Finset.inf'_le u hj)
        · obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hneg u
          rw [hj₀_eq, ← abs_of_neg (Finset.mem_filter.mp hj₀).2]
          exact Finset.le_sup' (fun j ↦ |u j|) hj₀
      rw [← hsup_eq]
      rcases lt_trichotomy (u i) 0 with hlt | heq | hgt
      · exact Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      · rw [heq, abs_zero]
        obtain ⟨j₀, hj₀⟩ := hneg
        exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |u j|) hj₀)
      · rcases hcond with hemp | ⟨_, hle⟩
        · exact absurd (hemp ▸ Finset.mem_filter.mpr ⟨hi, hgt⟩) (Finset.notMem_empty i)
        · rw [abs_of_pos hgt]
          exact (Finset.le_sup' u (Finset.mem_filter.mpr ⟨hi, hgt⟩)).trans hle
    · have hpos : Ip.Nonempty := by
        by_contra hemp; exact hcond (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hemp))
      have hlt : Im.sup' hneg (fun j ↦ |u j|) < Ip.sup' hpos u := by
        by_contra hle; push Not at hle; exact hcond (Or.inr ⟨hpos, hle⟩)
      rw [hman.1 hpos (Or.inr ⟨hneg, hlt⟩)] at hm
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hpos u
      rw [hj₀_eq] at hm
      exact False.elim (hm.not_gt (Finset.mem_filter.mp hj₀).2)
  · by_cases hpos : Ip.Nonempty
    · rw [hman.1 hpos (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hneg))] at hm
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hpos u
      rw [hj₀_eq] at hm
      exact False.elim (hm.not_gt (Finset.mem_filter.mp hj₀).2)
    · have hui : u i = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hneg ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
        · exact hpos ⟨i, Finset.mem_filter.mpr ⟨hi, hgt⟩⟩
      rw [hui, abs_zero]; linarith

private lemma exists_witness_and_lt_of_pos_smileMinusFinset {ι : Type*} {I : Finset ι} {u : ι → ℝ}
    (hm : 0 < smileMinusFinset I u) :
    ∃ i₀ ∈ I, u i₀ = smileMinusFinset I u ∧ ∀ j ∈ I, u j ≤ 0 → |u j| < smileMinusFinset I u := by
  classical
  let Ip := I.filter fun i ↦ 0 < u i
  let Im := I.filter fun i ↦ u i < 0
  have hman := smileMinusFinset_eq_manysmiles (I := I) (u := u)
  have hpos : Ip.Nonempty := by
    by_contra hp_empty
    have hp_e : Ip = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp_empty
    by_cases hn_ne : Im.Nonempty
    · rw [hman.2 hn_ne (Or.inl hp_e)] at hm
      obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_inf' hn_ne u
      rw [hj_eq] at hm; exact lt_asymm hm (Finset.mem_filter.mp hj).2
    · have hall0 : ∀ i ∈ I, u i = 0 := fun i hi ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hn_ne ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
        · exact hp_empty ⟨i, Finset.mem_filter.mpr ⟨hi, hgt⟩⟩
      rw [smileMinusFinset_eq_zero_of_all_zero hall0] at hm; exact lt_irrefl 0 hm
  have hcond : Im = ∅ ∨ ∃ hneg : Im.Nonempty, Im.sup' hneg (fun i ↦ |u i|) < Ip.sup' hpos u := by
    by_cases hneg : Im.Nonempty
    · refine Or.inr ⟨hneg, ?_⟩
      by_contra hle; push Not at hle
      rw [hman.2 hneg (Or.inr ⟨hpos, hle⟩)] at hm
      obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_inf' hneg u
      rw [hj_eq] at hm; exact lt_asymm hm (Finset.mem_filter.mp hj).2
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hneg)
  have hm_eq : smileMinusFinset I u = Ip.sup' hpos u := hman.1 hpos hcond
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hpos u
  refine ⟨i₀, (Finset.mem_filter.mp hi₀).1, hi₀_eq.symm.trans hm_eq.symm, fun j hj hj_le ↦ ?_⟩
  rcases hj_le.eq_or_lt with hj0 | hj_lt
  · simpa [hj0] using hm
  · rcases hcond with hemp | ⟨hneg, hlt⟩
    · exact absurd (hemp ▸ Finset.mem_filter.mpr ⟨hj, hj_lt⟩) (Finset.notMem_empty j)
    · rw [hm_eq]
      exact (Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_filter.mpr ⟨hj, hj_lt⟩)).trans_lt hlt

private lemma eventually_forall_mem {ι : Type*} (I : Finset ι) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ I, ∀ᶠ k in atTop, P i k) : ∀ᶠ k in atTop, ∀ i ∈ I, P i k := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' : ∀ᶠ k in atTop, P a k := h a (Finset.mem_insert_self a s)
    have hs' : ∀ᶠ k in atTop, ∀ i ∈ s, P i k := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact (ha'.and hs').mono fun k ⟨hka, hks⟩ i hi ↦
      (Finset.mem_insert.mp hi).elim (fun eq ↦ eq ▸ hka) (hks i)

private lemma tendsto_realOddRoot_one_of_tendsto_pos {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : Tendsto u atTop (𝓝 c)) : Tendsto (fun p ↦ realOddRoot p (u p)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (2 * (p : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have hrpow := hu.rpow hexp (Or.inl hc.ne'); rw [Real.rpow_zero] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds hc)] with p hp
  exact (realOddRoot_of_nonneg hp.le).symm

private lemma tendsto_odd_pow_zero_of_eventually_le {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {w : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hw : ∀ᶠ k in atTop, |w k| ≤ r) :
    Tendsto (fun k ↦ w k ^ (2 * φ k + 1)) atTop (𝓝 0) := by
  have h2φ : Tendsto (fun k ↦ 2 * φ k + 1) atTop atTop := tendsto_atTop_atTop.mpr fun m ↦
    (tendsto_atTop_atTop.mp hφ m).imp fun N hN k hk ↦ by have := hN k hk; omega
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := r) (by rwa [abs_of_nonneg hr0])).comp h2φ)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hw.mono fun k hk ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hk _)

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simpa only [Finset.sum_insert hx] using
      (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_phiFinsetSum_div_fsum_pow {ι : Type*} (I : Finset ι) (u : ι → ℝ)
    (hu : fsum I u ≠ 0) :
    Tendsto (fun p ↦ (phiFinsetSum p I u / fsum I u) ^ (2 * p + 1)) atTop
      (𝓝 (symmCount I u (fsum I u) : ℝ)) := by
  classical
  set z := fsum I u
  have hJ : (residualIndices I u).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fsum_eq_zero_iff_residualIndices_eq_empty.not.mp hu)
  set J := residualIndices I u
  set M := J.sup' hJ fun i ↦ |u i|
  have hcz_pos : 0 < symmCount I u z := symmCount_fsum_pos hJ
  have hM_eq : |z| = M := abs_fsum_eq_sup' hJ
  have hM_pos : 0 < M := hM_eq ▸ abs_pos.mpr hu
  let Jtop := J.filter fun j ↦ |u j| = M
  let Jrem := J.filter fun j ↦ |u j| < M
  have hpart : J = Jtop ∪ Jrem := by
    ext j; simp only [Jtop, Jrem, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hj ↦ (Finset.le_sup' (fun i ↦ |u i|) hj).eq_or_lt.elim
      (fun h ↦ Or.inl ⟨hj, h⟩) (fun h ↦ Or.inr ⟨hj, h⟩), fun h ↦ h.elim (·.1) (·.1)⟩
  have htop_sum (p : ℕ) :
      ∑ j ∈ Jtop, realOddPow p (u j) = realOddPow p z * (symmCount I u z : ℝ) := by
    rw [show Jtop = I.filter (fun j ↦ u j = z ∨ u j = -z) by
        ext j; simp only [Jtop, Finset.mem_filter, J, mem_residualIndices]
        exact ⟨fun ⟨⟨hjI, _⟩, hj_abs⟩ ↦ ⟨hjI, abs_eq_abs.mp (hj_abs.trans hM_eq.symm)⟩,
          fun ⟨hjI, hj_eq⟩ ↦ hj_eq.elim
            (fun h ↦ ⟨⟨hjI, by simp [h, hcz_pos.ne']⟩, by simp [h, hM_eq]⟩)
            (fun h ↦ ⟨⟨hjI, by rw [h, symmCount_neg]; omega⟩, by rw [h, abs_neg, hM_eq]⟩)⟩,
      sum_filter_realOddPow_pair p I u hu]
  have hrem_sum (p : ℕ) : ∑ j ∈ Jrem, realOddPow p (u j) =
      realOddPow p z * ∑ j ∈ Jrem, (u j / z) ^ (2 * p + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← realOddPow_def, ← realOddPow_mul, mul_div_cancel₀ _ hu]
  have hlim : Tendsto (fun p : ℕ ↦ (symmCount I u z : ℝ) +
      ∑ j ∈ Jrem, (u j / z) ^ (2 * p + 1)) atTop (𝓝 (symmCount I u z : ℝ)) := by
    have hsum_zero : Tendsto (fun p : ℕ ↦ ∑ j ∈ Jrem, (u j / z) ^ (2 * p + 1)) atTop (𝓝 0) := by
      have h0 := tendsto_finset_sum_nhds Jrem fun j hj ↦ by
        have hj_lt : |u j| < M := (Finset.mem_filter.mp hj).2
        have hr : |u j / z| < 1 := by rw [abs_div, hM_eq]; exact (div_lt_one hM_pos).mpr hj_lt
        exact tendsto_odd_pow_zero_of_eventually_le (φ := fun p ↦ p) tendsto_id
          (abs_nonneg _) hr (Eventually.of_forall fun _ ↦ le_rfl)
      rwa [Finset.sum_const_zero] at h0
    simpa only [add_zero] using (tendsto_const_nhds (x := (symmCount I u z : ℝ))).add hsum_zero
  refine hlim.congr fun p ↦ ?_
  have hpow_z : realOddPow p z ≠ 0 := (realOddPow_eq_zero_iff p).not.mpr hu
  rw [← realOddPow_def, realOddPow_div, realOddPow_phiFinsetSum,
    sum_realOddPow_eq_sum_residualIndices, show residualIndices I u = J from rfl, hpart,
    Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by linarith),
    htop_sum p, hrem_sum p, ← mul_add, mul_div_cancel_left₀ _ hpow_z]

private lemma smileMinusFinset_le_of_tendsto_sum_realOddPow {ι : Type*} {I : Finset ι}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {w : ℕ → ι → ℝ} {w₀ : ι → ℝ}
    {r : ℕ → ℝ} {r₀ : ℝ} (hw : ∀ i ∈ I, Tendsto (fun k ↦ w k i) atTop (𝓝 (w₀ i)))
    (hr : Tendsto r atTop (𝓝 r₀))
    (heq : ∀ k, ∑ i ∈ I, realOddPow (φ k) (w k i) = realOddPow (φ k) (r k)) :
    smileMinusFinset I w₀ ≤ r₀ := by
  classical
  by_contra hlt; push Not at hlt
  set m := smileMinusFinset I w₀
  rcases le_or_gt m 0 with hm_le | hm_pos
  · have hr_neg : r₀ < 0 := hlt.trans_le hm_le
    have hrm : -m < |r₀| := by rw [abs_of_neg hr_neg]; linarith
    let θ := (-m + |r₀|) / 2
    let θ' := (θ + |r₀|) / 2
    have hm0 : 0 ≤ -m := neg_nonneg.mpr hm_le
    have hθ_pos : 0 < θ := by dsimp [θ]; linarith
    have hθ_lt : θ < θ' := by dsimp [θ, θ']; linarith
    have hθ'_lt : θ' < |r₀| := by dsimp [θ, θ']; linarith
    have hw_ev : ∀ᶠ k in atTop, ∀ i ∈ I, |w k i| ≤ θ :=
      eventually_forall_mem I fun i hi ↦ (hw i hi).abs.eventually
        (Iic_mem_nhds ((abs_le_neg_smileMinusFinset_of_nonpos hm_le hi).trans_lt
          (by dsimp only [θ, m]; linarith)))
    have hr_ev : ∀ᶠ k in atTop, θ' ≤ |r k| := hr.abs.eventually (le_mem_nhds hθ'_lt)
    have hpow_zero : Tendsto (fun k ↦ (I.card : ℝ) * (θ / θ') ^ (2 * φ k + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_odd_pow_zero_of_eventually_le hφ
        (div_nonneg hθ_pos.le (hθ_pos.trans hθ_lt).le) ((div_lt_one (hθ_pos.trans hθ_lt)).mpr hθ_lt)
        (Eventually.of_forall fun _ ↦ le_of_eq (abs_of_nonneg (div_nonneg hθ_pos.le
          (hθ_pos.trans hθ_lt).le))))
    have hev_contr : ∀ᶠ k in atTop, 1 ≤ (I.card : ℝ) * (θ / θ') ^ (2 * φ k + 1) := by
      refine (hw_ev.and hr_ev).mono fun k ⟨hwk, hrk⟩ ↦ ?_
      have hLHS : |∑ i ∈ I, realOddPow (φ k) (w k i)| ≤ (I.card : ℝ) * θ ^ (2 * φ k + 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ I, |realOddPow (φ k) (w k i)|
            = ∑ i ∈ I, |w k i| ^ (2 * φ k + 1) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [abs_realOddPow, realOddPow_def]
          _ ≤ ∑ _i ∈ I, θ ^ (2 * φ k + 1) := Finset.sum_le_sum fun i hi ↦
                pow_le_pow_left₀ (abs_nonneg _) (hwk i hi) _
          _ = (I.card : ℝ) * θ ^ (2 * φ k + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hineq : θ' ^ (2 * φ k + 1) ≤ (I.card : ℝ) * θ ^ (2 * φ k + 1) := by
        calc θ' ^ (2 * φ k + 1) ≤ |realOddPow (φ k) (r k)| := by
              rw [abs_realOddPow, realOddPow_def]; exact pow_le_pow_left₀ (by positivity) hrk _
          _ = |∑ i ∈ I, realOddPow (φ k) (w k i)| := by rw [heq k]
          _ ≤ (I.card : ℝ) * θ ^ (2 * φ k + 1) := hLHS
      have hpos_den : 0 < θ' ^ (2 * φ k + 1) := pow_pos (hθ_pos.trans hθ_lt) _
      calc 1 = θ' ^ (2 * φ k + 1) / θ' ^ (2 * φ k + 1) := (div_self hpos_den.ne').symm
        _ ≤ ((I.card : ℝ) * θ ^ (2 * φ k + 1)) / θ' ^ (2 * φ k + 1) :=
            div_le_div_of_nonneg_right hineq hpos_den.le
        _ = (I.card : ℝ) * (θ / θ') ^ (2 * φ k + 1) := by
            rw [mul_div_assoc]; congr 1; exact (div_pow θ θ' _).symm
    exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds hpow_zero hev_contr) (by norm_num)
  · obtain ⟨i₀, hi₀I, hi₀_eq, hlt_neg⟩ := exists_witness_and_lt_of_pos_smileMinusFinset hm_pos
    let Ip := I.filter fun i ↦ 0 < w₀ i
    let I₀ := I.filter fun i ↦ w₀ i ≤ 0
    have hi₀Ip : i₀ ∈ Ip := Finset.mem_filter.mpr ⟨hi₀I, hi₀_eq.symm ▸ hm_pos⟩
    let M₀ : ℝ := if h : I₀.Nonempty then I₀.sup' h (fun i ↦ |w₀ i|) else 0
    have hM₀_nonneg : 0 ≤ M₀ := by
      dsimp only [M₀]; split_ifs with h
      · obtain ⟨j, hj⟩ := h; exact (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |w₀ i|) hj)
      · exact le_rfl
    have hM₀_lt : M₀ < m := by
      dsimp only [M₀]; split_ifs with h
      · obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' h (fun i ↦ |w₀ i|)
        obtain ⟨hjI, hj_le⟩ := Finset.mem_filter.mp hj
        exact hj_eq.symm ▸ hlt_neg j hjI hj_le
      · exact hm_pos
    let M_bad := max r₀ M₀
    have hM_bad_nonneg : 0 ≤ M_bad := le_max_of_le_right hM₀_nonneg
    have hM_bad_lt : M_bad < m := max_lt hlt hM₀_lt
    let θ := (2 * M_bad + m) / 3
    let m' := (M_bad + 2 * m) / 3
    have hθ_gt : M_bad < θ := by dsimp [θ]; linarith
    have hθ_pos : 0 ≤ θ := hM_bad_nonneg.trans hθ_gt.le
    have hθ_lt : θ < m' := by dsimp [θ, m']; linarith
    have hm'_lt : m' < m := by dsimp [m']; linarith
    have hm'_pos : 0 < m' := hθ_pos.trans_lt hθ_lt
    have hr_ev : ∀ᶠ k in atTop, r k < θ :=
      hr.eventually (gt_mem_nhds (by linarith [le_max_left r₀ M₀]))
    have hi₀_ev : ∀ᶠ k in atTop, m' < w k i₀ :=
      (hw i₀ hi₀I).eventually (lt_mem_nhds (hi₀_eq.symm ▸ hm'_lt))
    have hIp_ev : ∀ᶠ k in atTop, ∀ i ∈ Ip, 0 < w k i := eventually_forall_mem Ip fun i hi ↦
      (hw i (Finset.mem_filter.mp hi).1).eventually (lt_mem_nhds (Finset.mem_filter.mp hi).2)
    have hI₀_ev : ∀ᶠ k in atTop, ∀ j ∈ I₀, |w k j| < θ := eventually_forall_mem I₀ fun j hj ↦
      (hw j (Finset.mem_filter.mp hj).1).abs.eventually
        (gt_mem_nhds ((Finset.le_sup' (fun i ↦ |w₀ i|) hj).trans_lt (by
          have h1 : I₀.sup' ⟨j, hj⟩ (fun i ↦ |w₀ i|) ≤ M_bad :=
            (dite_eq_left ⟨j, hj⟩ : M₀ = _).symm ▸ le_max_right r₀ M₀
          linarith)))
    have hpow_zero : Tendsto (fun k ↦ ((I₀.card : ℝ) + 1) * (θ / m') ^ (2 * φ k + 1)) atTop
        (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_odd_pow_zero_of_eventually_le hφ
        (div_nonneg hθ_pos hm'_pos.le) ((div_lt_one hm'_pos).mpr hθ_lt)
        (Eventually.of_forall fun _ ↦ le_of_eq (abs_of_nonneg (div_nonneg hθ_pos hm'_pos.le))))
    have hev_contr : ∀ᶠ k in atTop, 1 ≤ ((I₀.card : ℝ) + 1) * (θ / m') ^ (2 * φ k + 1) := by
      refine (hr_ev.and (hi₀_ev.and (hIp_ev.and hI₀_ev))).mono fun k ⟨hrk, hi₀k, hIpk, hI₀k⟩ ↦ ?_
      have hpart : I = Ip ∪ I₀ := by
        ext i; simp only [Ip, I₀, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hi ↦ (lt_or_ge 0 (w₀ i)).elim (fun h ↦ Or.inl ⟨hi, h⟩)
          (fun h ↦ Or.inr ⟨hi, h⟩), fun h ↦ h.elim (·.1) (·.1)⟩
      have hdisj : Disjoint Ip I₀ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_ge h2
      have hIp_lb : m' ^ (2 * φ k + 1) ≤ ∑ i ∈ Ip, realOddPow (φ k) (w k i) := by
        calc m' ^ (2 * φ k + 1) = realOddPow (φ k) m' := (realOddPow_def _ _).symm
          _ ≤ realOddPow (φ k) (w k i₀) := (realOddPow_le_realOddPow_iff (φ k)).mpr hi₀k.le
          _ ≤ ∑ i ∈ Ip, realOddPow (φ k) (w k i) := Finset.single_le_sum
                (fun i hi ↦ (realOddPow_nonneg_iff (φ k)).mpr (hIpk i hi).le) hi₀Ip
      have hI₀_lb : -((I₀.card : ℝ) * θ ^ (2 * φ k + 1)) ≤ ∑ j ∈ I₀, realOddPow (φ k) (w k j) := by
        calc -((I₀.card : ℝ) * θ ^ (2 * φ k + 1))
            = ∑ _j ∈ I₀, -(θ ^ (2 * φ k + 1)) := by
                rw [Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = ∑ _j ∈ I₀, realOddPow (φ k) (-θ) := by
                refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [realOddPow_neg, realOddPow_def]
          _ ≤ ∑ j ∈ I₀, realOddPow (φ k) (w k j) := Finset.sum_le_sum fun j hj ↦
                (realOddPow_le_realOddPow_iff (φ k)).mpr (abs_lt.mp (hI₀k j hj)).1.le
      have hr_ub : realOddPow (φ k) (r k) ≤ θ ^ (2 * φ k + 1) := by
        rw [← realOddPow_def]; exact (realOddPow_le_realOddPow_iff (φ k)).mpr hrk.le
      have hineq : m' ^ (2 * φ k + 1) ≤ ((I₀.card : ℝ) + 1) * θ ^ (2 * φ k + 1) := by
        have hsum := heq k; rw [hpart, Finset.sum_union hdisj] at hsum; linarith
      have hpos_den : 0 < m' ^ (2 * φ k + 1) := pow_pos hm'_pos _
      calc 1 = m' ^ (2 * φ k + 1) / m' ^ (2 * φ k + 1) := (div_self hpos_den.ne').symm
        _ ≤ (((I₀.card : ℝ) + 1) * θ ^ (2 * φ k + 1)) / m' ^ (2 * φ k + 1) :=
            div_le_div_of_nonneg_right hineq hpos_den.le
        _ = ((I₀.card : ℝ) + 1) * (θ / m') ^ (2 * φ k + 1) := by
            rw [mul_div_assoc]; congr 1; exact (div_pow θ m' _).symm
    exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds hpow_zero hev_contr) (by norm_num)

end Helpers

/-! ### Parallel `ϝ`-lines and half-line inclusions (lines 2452–2455) -/

section ParallelLines

/-- Two `ϝ`-lines `limitLine x y` and `limitLine u v` are `ϝ`-parallel if `x ⊟ y` and `u ⊟ v`
are collinear: `∃ α ≠ 0, vecBoxminus x y = α • vecBoxminus u v`. -/
def AreFParallel {n : ℕ} (x y u v : Fin n → ℝ) : Prop :=
  ∃ α : ℝ, α ≠ 0 ∧ vecBoxminus x y = α • vecBoxminus u v

theorem AreFParallel_def {n : ℕ} (x y u v : Fin n → ℝ) :
    AreFParallel x y u v ↔ ∃ α : ℝ, α ≠ 0 ∧ vecBoxminus x y = α • vecBoxminus u v := Iff.rfl

theorem areFParallel_refl {n : ℕ} (x y : Fin n → ℝ) : AreFParallel x y x y :=
  ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩

theorem areFParallel_symm {n : ℕ} {x y u v : Fin n → ℝ} (h : AreFParallel x y u v) :
    AreFParallel u v x y :=
  let ⟨α, hα, hvec⟩ := h
  ⟨α⁻¹, inv_ne_zero hα, by rw [hvec, smul_smul, inv_mul_cancel₀ hα, one_smul]⟩

theorem areFParallel_trans {n : ℕ} {x y u v p q : Fin n → ℝ} (h1 : AreFParallel x y u v)
    (h2 : AreFParallel u v p q) : AreFParallel x y p q :=
  let ⟨α, hα, h1'⟩ := h1
  let ⟨β, hβ, h2'⟩ := h2
  ⟨α * β, mul_ne_zero hα hβ, by rw [h1', h2', mul_smul]⟩

theorem areFParallel_swap_left {n : ℕ} {x y u v : Fin n → ℝ} (h : AreFParallel x y u v) :
    AreFParallel y x u v :=
  let ⟨α, hα, hvec⟩ := h
  ⟨-α, neg_ne_zero.mpr hα, by rw [vecBoxminus_swap y x, hvec, neg_smul]⟩

theorem areFParallel_swap_right {n : ℕ} {x y u v : Fin n → ℝ} (h : AreFParallel x y u v) :
    AreFParallel x y v u :=
  areFParallel_symm (areFParallel_swap_left (areFParallel_symm h))

/-- Half-line inclusion lemma (line 2454): if `limitLine x y` and `limitLine u v` are `ϝ`-parallel
with matching `agreeSupport` offsets, then after normalizing the orientation `(u, v)` (swapping
to `(v, u)` when `α < 0`), the corresponding half-lines satisfy mutual inclusion. -/
theorem halfLine_inclusion_of_areFParallel {n : ℕ} {x y u v : Fin n → ℝ}
    (hpar : AreFParallel x y u v)
    (hoff : projCoords (agreeSupport x y) x = projCoords (agreeSupport u v) u) :
    ∃ u' v' : Fin n → ℝ, ((u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) ∧
      ((upperHalfLine x y ⊆ upperHalfLine u' v' ∧ lowerHalfLine x y ⊆ lowerHalfLine u' v') ∨
        (upperHalfLine u' v' ⊆ upperHalfLine x y ∧ lowerHalfLine u' v' ⊆ lowerHalfLine x y)) := by
  obtain ⟨α, hα_ne, hvec⟩ := hpar
  by_cases hpos : 0 < α
  · have hvec_abs : vecBoxminus x y = |α| • vecBoxminus u v := by rwa [abs_of_pos hpos]
    have hvec_abs_rev : vecBoxminus y x = |α| • vecBoxminus v u := by
      rw [vecBoxminus_swap y x, vecBoxminus_swap v u, hvec_abs, smul_neg]
    refine ⟨u, v, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rcases le_total 1 |α| with hge | hle
    · exact Or.inl ⟨fun z ⟨t, ht, hz⟩ ↦ ⟨t * |α|, by nlinarith,
          by rw [hz, hoff, mul_smul, ← hvec_abs]⟩,
        fun z ⟨t, ht, hz⟩ ↦ ⟨t * |α|, by nlinarith,
          by rw [hz, hoff, mul_smul, ← hvec_abs_rev]⟩⟩
    · have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
      have hinv_ge : 1 ≤ |α|⁻¹ := (one_le_inv₀ hα_pos).mpr hle
      have hvec_inv : vecBoxminus u v = |α|⁻¹ • vecBoxminus x y := by
        rw [hvec_abs, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
      have hvec_inv_rev : vecBoxminus v u = |α|⁻¹ • vecBoxminus y x := by
        rw [hvec_abs_rev, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
      exact Or.inr ⟨fun z ⟨t, ht, hz⟩ ↦ ⟨t * |α|⁻¹, by nlinarith,
          by rw [hz, hoff, mul_smul, ← hvec_inv]⟩,
        fun z ⟨t, ht, hz⟩ ↦ ⟨t * |α|⁻¹, by nlinarith,
          by rw [hz, hoff, mul_smul, ← hvec_inv_rev]⟩⟩
  · have hneg : α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα_ne
    have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
    have hoff' : projCoords (agreeSupport x y) x = projCoords (agreeSupport v u) v := by
      rw [hoff, projCoords_agreeSupport_comm u v, agreeSupport_comm u v]
    have hvec_abs : vecBoxminus x y = |α| • vecBoxminus v u := by
      rw [abs_of_neg hneg, hvec, vecBoxminus_swap v u, smul_neg, neg_smul, neg_neg]
    have hvec_abs_rev : vecBoxminus y x = |α| • vecBoxminus u v := by
      rw [vecBoxminus_swap y x, vecBoxminus_swap u v, hvec_abs, smul_neg]
    refine ⟨v, u, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rcases le_total 1 |α| with hge | hle
    · exact Or.inl ⟨fun z ⟨t, ht, hz⟩ ↦ ⟨t * |α|, by nlinarith,
          by rw [hz, hoff', mul_smul, ← hvec_abs]⟩,
        fun z ⟨t, ht, hz⟩ ↦ ⟨t * |α|, by nlinarith,
          by rw [hz, hoff', mul_smul, ← hvec_abs_rev]⟩⟩
    · have hinv_ge : 1 ≤ |α|⁻¹ := (one_le_inv₀ hα_pos).mpr hle
      have hvec_inv : vecBoxminus v u = |α|⁻¹ • vecBoxminus x y := by
        rw [hvec_abs, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
      have hvec_inv_rev : vecBoxminus u v = |α|⁻¹ • vecBoxminus y x := by
        rw [hvec_abs_rev, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
      exact Or.inr ⟨fun z ⟨t, ht, hz⟩ ↦ ⟨t * |α|⁻¹, by nlinarith,
          by rw [hz, hoff', mul_smul, ← hvec_inv]⟩,
        fun z ⟨t, ht, hz⟩ ↦ ⟨t * |α|⁻¹, by nlinarith,
          by rw [hz, hoff', mul_smul, ← hvec_inv_rev]⟩⟩

/-- Specialization of `halfLine_inclusion_of_areFParallel` when `agreeSupport x y = ∅` and
`agreeSupport u v = ∅`. -/
theorem halfLine_inclusion_of_areFParallel_of_agreeSupport_empty {n : ℕ} {x y u v : Fin n → ℝ}
    (hpar : AreFParallel x y u v) (hJ1 : agreeSupport x y = ∅) (hJ2 : agreeSupport u v = ∅) :
    ∃ u' v' : Fin n → ℝ, ((u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) ∧
      ((upperHalfLine x y ⊆ upperHalfLine u' v' ∧ lowerHalfLine x y ⊆ lowerHalfLine u' v') ∨
        (upperHalfLine u' v' ⊆ upperHalfLine x y ∧ lowerHalfLine u' v' ⊆ lowerHalfLine x y)) :=
  halfLine_inclusion_of_areFParallel hpar (by simp [hJ1, hJ2])

end ParallelLines

/-! ### Proposition `Hyperplane` (lines 2642–2644) -/

section Hyperplanes

/-- The `φ_p`-hyperplane `H_p(V) = {x | ⟨a^(p), x⟩_p = |V|_p}` where
`a^(p)_i = |V_{(i)}|_p` is the `φ_p`-determinant of `V` with row `i` replaced by `1`. -/
noncomputable def phiHyperplane (p : ℕ) {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | phiInner p (fun i ↦ phiDet p (V.updateRow i 1)) x = phiDet p V}

theorem phiHyperplane_def (p : ℕ) {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    phiHyperplane p V = {x | phiInner p (fun i ↦ phiDet p (V.updateRow i 1)) x = phiDet p V} := rfl

@[simp, grind =] theorem mem_phiHyperplane_iff (p : ℕ) {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} :
    x ∈ phiHyperplane p V ↔
      phiInner p (fun i ↦ phiDet p (V.updateRow i 1)) x = phiDet p V := Iff.rfl

/-- The algebraic limit hyperplane
`H_∞(V) = {x | ⟨a, x⟩_∞^- ≤ |V|_∞ ≤ ⟨a, x⟩_∞^+}` with `a_i = |V_{(i)}|_∞`. -/
noncomputable def limitHyperplane {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | smileMinusForm (fun i ↦ boxDet (V.updateRow i 1)) x ≤ boxDet V ∧
    boxDet V ≤ smilePlusForm (fun i ↦ boxDet (V.updateRow i 1)) x}

theorem limitHyperplane_def {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    limitHyperplane V = {x | smileMinusForm (fun i ↦ boxDet (V.updateRow i 1)) x ≤ boxDet V ∧
      boxDet V ≤ smilePlusForm (fun i ↦ boxDet (V.updateRow i 1)) x} := rfl

@[simp, grind =] theorem mem_limitHyperplane_iff {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} :
    x ∈ limitHyperplane V ↔ smileMinusForm (fun i ↦ boxDet (V.updateRow i 1)) x ≤ boxDet V ∧
      boxDet V ≤ smilePlusForm (fun i ↦ boxDet (V.updateRow i 1)) x := Iff.rfl

/-- Whenever `|V|_p ≠ 0`, `H_p(V)` coincides with the `φ_p`-preimage of the affine span of the
`φ_p`-images of the columns `Vᵀ j` of `V`. -/
theorem phiHyperplane_eq_preimage_affineSpan {p n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hdet : phiDet p V ≠ 0) :
    phiHyperplane p V =
      (vecPhi p n) ⁻¹' (affineSpan ℝ (Set.range fun j ↦ vecPhi p n (Vᵀ j)) : Set (Fin n → ℝ)) := by
  let M : Matrix (Fin n) (Fin n) ℝ := matPhi p V
  have hMdet : M.det ≠ 0 := fun h0 ↦ hdet (by rw [phiDet_def, h0, realOddRoot_zero])
  have hmat_row (i : Fin n) : matPhi p (V.updateRow i 1) = M.updateRow i 1 := by
    ext k j; by_cases hk : k = i <;> simp [M, matPhi_apply, Matrix.updateRow_apply, hk]
  have hdet_row (i : Fin n) : (M.updateRow i 1).det = ∑ j : Fin n, M.adjugate j i := by
    rw [← Matrix.cramer_transpose_apply M 1 i, Matrix.cramer_eq_adjugate_mulVec Mᵀ 1,
      ← Matrix.adjugate_transpose M]
    simp [Matrix.mulVec, dotProduct]
  have hcol (j i : Fin n) : vecPhi p n (Vᵀ j) i = M i j := by simp [M, matPhi_apply, vecPhi_apply]
  have hcomb (w : Fin n → ℝ) (hw : ∑ j : Fin n, w j = 1) :
      Finset.univ.affineCombination ℝ (fun j ↦ vecPhi p n (Vᵀ j)) w = M *ᵥ w := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ _ w hw]
    ext i; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol, Matrix.mulVec, dotProduct,
      mul_comm]
  ext x; rw [Set.mem_preimage, SetLike.mem_coe, mem_phiHyperplane_iff]
  have hmem_iff : phiInner p (fun i ↦ phiDet p (V.updateRow i 1)) x = phiDet p V ↔
      ∑ j : Fin n, (M.adjugate *ᵥ vecPhi p n x) j = M.det := by
    rw [← realOddPow_eq_iff p, phiInner_eq_phiFinsetSum, realOddPow_phiFinsetSum, phiDet_def,
      realOddPow_realOddRoot]
    have hlhs : ∑ i : Fin n, realOddPow p (phiDet p (V.updateRow i 1) * x i) =
        ∑ j : Fin n, (M.adjugate *ᵥ vecPhi p n x) j := by
      calc ∑ i : Fin n, realOddPow p (phiDet p (V.updateRow i 1) * x i)
          = ∑ i : Fin n, (M.updateRow i 1).det * vecPhi p n x i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [realOddPow_mul, phiDet_def, hmat_row i, realOddPow_realOddRoot, vecPhi_apply]
        _ = ∑ i : Fin n, (∑ j : Fin n, M.adjugate j i) * vecPhi p n x i := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [hdet_row i]
        _ = ∑ i : Fin n, ∑ j : Fin n, M.adjugate j i * vecPhi p n x i := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
        _ = ∑ j : Fin n, ∑ i : Fin n, M.adjugate j i * vecPhi p n x i := Finset.sum_comm
        _ = ∑ j : Fin n, (M.adjugate *ᵥ vecPhi p n x) j := rfl
    rw [hlhs]
  rw [hmem_iff]
  refine ⟨fun hsum ↦ ?_, fun hspan ↦ ?_⟩
  · let w : Fin n → ℝ := M.det⁻¹ • (M.adjugate *ᵥ vecPhi p n x)
    have hw_sum : ∑ j : Fin n, w j = 1 := by
      dsimp only [w]
      simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, inv_mul_cancel₀ hMdet]
    have hMw : M *ᵥ w = vecPhi p n x := by
      dsimp only [w]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, inv_smul_smul₀ hMdet]
    have hy : vecPhi p n x = Finset.univ.affineCombination ℝ (fun j ↦ vecPhi p n (Vᵀ j)) w := by
      rw [hcomb w hw_sum, hMw]
    rw [hy]; exact affineCombination_mem_affineSpan hw_sum _
  · obtain ⟨w, hw_sum, hw_eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hspan
    rw [hcomb w hw_sum] at hw_eq
    have hadj : M.adjugate *ᵥ vecPhi p n x = M.det • w := by
      rw [hw_eq, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hadj]; simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw_sum, mul_one]

/-- First inclusion of Proposition `Hyperplane`:
`Ls_{p → ∞} H_p(V) ⊆ H_∞(V)` for every `V : Matrix (Fin n) (Fin n) ℝ`. -/
theorem seqSetLimsup_phiHyperplane_subset {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    TopologicalSpace.seqSetLimsup (fun p ↦ phiHyperplane p V) ⊆ limitHyperplane V := by
  intro x hx
  obtain ⟨φ, u, hφ, hu_lim, hu_mem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
  let a : Fin n → ℝ := fun i ↦ boxDet (V.updateRow i 1)
  let a_p : ℕ → Fin n → ℝ := fun p i ↦ phiDet p (V.updateRow i 1)
  let w : ℕ → Fin n → ℝ := fun k i ↦ a_p (φ k) i * u k i
  let w₀ : Fin n → ℝ := fun i ↦ a i * x i
  have hw : ∀ i ∈ Finset.univ, Tendsto (fun k ↦ w k i) atTop (𝓝 (w₀ i)) := fun i _ ↦
    ((tendsto_phiDet_boxDet (V.updateRow i 1)).comp hφ.tendsto_atTop).mul
      ((continuous_apply i).continuousAt.tendsto.comp hu_lim)
  have hr : Tendsto (fun k ↦ phiDet (φ k) V) atTop (𝓝 (boxDet V)) :=
    (tendsto_phiDet_boxDet V).comp hφ.tendsto_atTop
  have heq (k : ℕ) :
      ∑ i : Fin n, realOddPow (φ k) (w k i) = realOddPow (φ k) (phiDet (φ k) V) := by
    have hmem := hu_mem k
    rw [mem_phiHyperplane_iff, phiInner_eq_phiFinsetSum] at hmem
    have hpow := congrArg (realOddPow (φ k)) hmem; rwa [realOddPow_phiFinsetSum] at hpow
  refine ⟨smileMinusFinset_le_of_tendsto_sum_realOddPow hφ.tendsto_atTop hw hr heq, ?_⟩
  have hw_neg : ∀ i ∈ Finset.univ, Tendsto (fun k ↦ -w k i) atTop (𝓝 (-w₀ i)) :=
    fun i hi ↦ (hw i hi).neg
  have heq_neg (k : ℕ) :
      ∑ i : Fin n, realOddPow (φ k) (-w k i) = realOddPow (φ k) (-phiDet (φ k) V) := by
    simp only [realOddPow_neg, Finset.sum_neg_distrib, heq k]
  have hneg := smileMinusFinset_le_of_tendsto_sum_realOddPow hφ.tendsto_atTop hw_neg hr.neg heq_neg
  rw [smilePlusForm_def, smilePlusFinset_def]; linarith

private lemma exists_tendsto_phiInner_pos {n : ℕ} {a : Fin n → ℝ} {a_p : ℕ → Fin n → ℝ}
    {c : ℝ} {c_p : ℕ → ℝ} {x : Fin n → ℝ} (hc_pos : 0 < c)
    (hc_lim : Tendsto c_p atTop (𝓝 c))
    (hc_pow : ∃ m_c : ℝ, 0 < m_c ∧ Tendsto (fun p ↦ (c_p p / c) ^ (2 * p + 1)) atTop (𝓝 m_c))
    (ha_lim : ∀ i : Fin n, Tendsto (fun p ↦ a_p p i) atTop (𝓝 (a i)))
    (ha_pow : ∀ i : Fin n, a i ≠ 0 →
      ∃ m_i : ℝ, 0 < m_i ∧ Tendsto (fun p ↦ (a_p p i / a i) ^ (2 * p + 1)) atTop (𝓝 m_i))
    (hx : smileMinusForm a x ≤ c ∧ c ≤ smilePlusForm a x) :
    ∃ u : ℕ → Fin n → ℝ,
      Tendsto u atTop (𝓝 x) ∧ ∀ᶠ p in atTop, phiInner p (a_p p) (u p) = c_p p := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    have h0 : Finset.univ = (∅ : Finset (Fin n)) := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hsp : smilePlusForm a x = 0 := by rw [smilePlusForm_def, h0, smilePlusFinset_empty]
    linarith [hx.2]
  let M : ℝ := Finset.univ.sup' hne (fun i ↦ |a i * x i|)
  have hM_ge_c : c ≤ M :=
    hx.2.trans (smilePlusForm_def a x ▸ (le_abs_self _).trans (abs_smilePlusFinset_le_sup' hne _))
  have hM_pos : 0 < M := hc_pos.trans_le hM_ge_c
  let Ip := Finset.univ.filter fun i : Fin n ↦ a i * x i = M
  let Im := Finset.univ.filter fun i : Fin n ↦ a i * x i = -M
  let Ilt := Finset.univ.filter fun i : Fin n ↦ |a i * x i| < M
  have hIp_ne : Ip.Nonempty := by
    by_contra hIp_emp
    have hno_pos : ∀ i : Fin n, a i * x i < M := fun i ↦
      (le_trans (le_abs_self _) (Finset.le_sup' (fun j ↦ |a j * x j|)
        (Finset.mem_univ i))).lt_of_ne fun heq ↦ hIp_emp ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, heq⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ |a i * x i|)
    have hi₀_neg : a i₀ * x i₀ = -M :=
      ((abs_eq hM_pos.le).mp hi₀.symm).resolve_left (hno_pos i₀).ne
    let u : Fin n → ℝ := fun i ↦ -(a i * x i)
    let Ip_u := Finset.univ.filter fun i ↦ 0 < u i
    let Im_u := Finset.univ.filter fun i ↦ u i < 0
    have hIp_u_ne : Ip_u.Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by dsimp [u]; linarith⟩⟩
    have hIp_u_sup : Ip_u.sup' hIp_u_ne u = M := le_antisymm
      (Finset.sup'_le hIp_u_ne u fun i _ ↦ (le_abs_self _).trans
        (by simp only [u, abs_neg]; exact Finset.le_sup' (fun j ↦ |a j * x j|) (Finset.mem_univ i)))
      (by
        have hmem : i₀ ∈ Ip_u := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by dsimp [u]; linarith⟩
        have hle := Finset.le_sup' u hmem
        have hu0 : u i₀ = M := by dsimp [u]; linarith
        rwa [hu0] at hle)
    have hcond : Im_u = ∅ ∨
        ∃ hneg : Im_u.Nonempty, Im_u.sup' hneg (fun i ↦ |u i|) < Ip_u.sup' hIp_u_ne u := by
      by_cases hneg : Im_u.Nonempty
      · refine Or.inr ⟨hneg, ?_⟩
        obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' hneg (fun i ↦ |u i|)
        have hj_neg : u j < 0 := (Finset.mem_filter.mp hj).2
        rw [hIp_u_sup, hj_eq]; dsimp only [u] at hj_neg ⊢
        rw [abs_neg, abs_of_pos (by linarith)]; exact hno_pos j
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hneg)
    have hsm : smileMinusForm a (-x) = M := by
      rw [smileMinusForm_def]
      calc smileMinusFinset Finset.univ (fun i ↦ a i * (-x i))
          = smileMinusFinset Finset.univ u := smileMinusFinset_congr fun i _ ↦ by dsimp [u]; ring
        _ = Ip_u.sup' hIp_u_ne u := smileMinusFinset_eq_manysmiles.1 hIp_u_ne hcond
        _ = M := hIp_u_sup
    rw [smilePlusForm_eq_neg_smileMinusForm, hsm] at hx
    linarith
  have hc_or_Im : c = M ∨ Im.Nonempty := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨hc_ne, hIm_emp⟩
    have hc_lt : c < M := lt_of_le_of_ne hM_ge_c hc_ne
    let Ip_a := Finset.univ.filter fun i : Fin n ↦ 0 < a i * x i
    let Im_a := Finset.univ.filter fun i : Fin n ↦ a i * x i < 0
    obtain ⟨i₀, hi₀Ip⟩ := hIp_ne
    have hi₀_eq := (Finset.mem_filter.mp hi₀Ip).2
    have hIp_a_ne : Ip_a.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by linarith⟩⟩
    have hIp_a_sup : Ip_a.sup' hIp_a_ne (fun i ↦ a i * x i) = M := le_antisymm
      (Finset.sup'_le hIp_a_ne _ fun i _ ↦ (le_abs_self _).trans
        (Finset.le_sup' (fun j ↦ |a j * x j|) (Finset.mem_univ i)))
      (hi₀_eq ▸ Finset.le_sup' (fun i ↦ a i * x i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by linarith⟩))
    have hcond : Im_a = ∅ ∨ ∃ hneg : Im_a.Nonempty,
        Im_a.sup' hneg (fun i ↦ |a i * x i|) < Ip_a.sup' hIp_a_ne (fun i ↦ a i * x i) := by
      by_cases hneg : Im_a.Nonempty
      · refine Or.inr ⟨hneg, ?_⟩
        obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' hneg (fun i ↦ |a i * x i|)
        have hj_neg : a j * x j < 0 := (Finset.mem_filter.mp hj).2
        have hj_le : |a j * x j| ≤ M := Finset.le_sup' (fun i ↦ |a i * x i|) (Finset.mem_univ j)
        have hj_ne : a j * x j ≠ -M := fun heq ↦
          Finset.notMem_empty j (hIm_emp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        rw [hIp_a_sup, hj_eq]
        exact hj_le.lt_of_ne fun heq ↦ hj_ne (by rw [← heq, abs_of_neg hj_neg, neg_neg])
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hneg)
    have hsm : smileMinusForm a x = M :=
      (smileMinusFinset_eq_manysmiles.1 hIp_a_ne hcond).trans hIp_a_sup
    linarith [hx.1]
  have ha_ne_of_abs {i : Fin n} (hi : |a i * x i| = M) : a i ≠ 0 := fun h0 ↦ by
    simp [h0] at hi; exact hM_pos.ne' hi.symm
  choose m_i hm_i_pos hm_i_lim using fun i (hi : a i ≠ 0) ↦ ha_pow i hi
  obtain ⟨m_c, hm_c_pos, hm_c_lim⟩ := hc_pow
  let mIp (i : Fin n) : ℝ := if hi : a i ≠ 0 then m_i i hi else 0
  have hterm_Ip {i : Fin n} (hi : i ∈ Ip) :
      Tendsto (fun p ↦ (a_p p i * x i / M) ^ (2 * p + 1)) atTop (𝓝 (mIp i)) := by
    have heqM := (Finset.mem_filter.mp hi).2
    have hai : a i ≠ 0 := ha_ne_of_abs (by rw [heqM, abs_of_pos hM_pos])
    have hmul : ∀ p, a_p p i * x i / M = a_p p i / a i := fun p ↦ by
      calc a_p p i * x i / M = (a_p p i / a i) * (a i * x i / M) := by field_simp [hai]
        _ = a_p p i / a i := by rw [heqM, div_self hM_pos.ne', mul_one]
    rw [show mIp i = m_i i hai from dite_eq_left hai]
    exact (hm_i_lim i hai).congr fun p ↦ by rw [hmul p]
  have hterm_Im {i : Fin n} (hi : i ∈ Im) :
      Tendsto (fun p ↦ (a_p p i * x i / M) ^ (2 * p + 1)) atTop (𝓝 (-mIp i)) := by
    have heqM := (Finset.mem_filter.mp hi).2
    have hai : a i ≠ 0 := ha_ne_of_abs (by rw [heqM, abs_neg, abs_of_pos hM_pos])
    have hmul : ∀ p, a_p p i * x i / M = -(a_p p i / a i) := fun p ↦ by
      calc a_p p i * x i / M = (a_p p i / a i) * (a i * x i / M) := by field_simp [hai]
        _ = -(a_p p i / a i) := by rw [heqM, neg_div, div_self hM_pos.ne', mul_neg_one]
    rw [show mIp i = m_i i hai from dite_eq_left hai]
    exact (hm_i_lim i hai).neg.congr fun p ↦ by rw [hmul p, Odd.neg_pow ⟨p, rfl⟩]
  have hterm_Ilt {i : Fin n} (hi : i ∈ Ilt) :
      Tendsto (fun p ↦ (a_p p i * x i / M) ^ (2 * p + 1)) atTop (𝓝 0) := by
    have hltM : |a i * x i| < M := (Finset.mem_filter.mp hi).2
    let r := (|a i * x i| / M + 1) / 2
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r < 1 := by dsimp [r]; linarith [(div_lt_one hM_pos).mpr hltM]
    have hlim : Tendsto (fun p ↦ a_p p i * x i / M) atTop (𝓝 (a i * x i / M)) :=
      ((ha_lim i).mul_const (x i)).div_const M
    have hev : ∀ᶠ p in atTop, |a_p p i * x i / M| ≤ r :=
      hlim.abs.eventually (Iic_mem_nhds (by
        dsimp only [r]; rw [abs_div, abs_of_pos hM_pos]; linarith [(div_lt_one hM_pos).mpr hltM]))
    exact tendsto_odd_pow_zero_of_eventually_le tendsto_id hr0 hr1 hev
  have hc_term : ∃ L_c : ℝ, 0 ≤ L_c ∧ (c = M → 0 < L_c) ∧
      Tendsto (fun p ↦ (c_p p / M) ^ (2 * p + 1)) atTop (𝓝 L_c) := by
    rcases (lt_or_eq_of_le hM_ge_c) with hc_lt | hc_eq
    · refine ⟨0, le_rfl, fun h ↦ absurd h hc_lt.ne, ?_⟩
      let r := (c / M + 1) / 2
      have hr0 : 0 ≤ r := by dsimp [r]; positivity
      have hr1 : r < 1 := by dsimp [r]; linarith [(div_lt_one hM_pos).mpr hc_lt]
      have hlim : Tendsto (fun p ↦ c_p p / M) atTop (𝓝 (c / M)) := hc_lim.div_const M
      have hev : ∀ᶠ p in atTop, |c_p p / M| ≤ r :=
        hlim.abs.eventually (Iic_mem_nhds (by
          dsimp only [r]; rw [abs_div, abs_of_pos hc_pos, abs_of_pos hM_pos]
          linarith [(div_lt_one hM_pos).mpr hc_lt]))
      exact tendsto_odd_pow_zero_of_eventually_le tendsto_id hr0 hr1 hev
    · exact ⟨m_c, hm_c_pos.le, fun _ ↦ hm_c_pos, by simpa [hc_eq] using hm_c_lim⟩
  obtain ⟨L_c, _, hLc_pos, hLc_lim⟩ := hc_term
  let D : ℕ → ℝ := fun p ↦ ∑ i ∈ Ip, (a_p p i * x i / M) ^ (2 * p + 1)
  let N : ℕ → ℝ := fun p ↦ (c_p p / M) ^ (2 * p + 1) -
    ∑ j ∈ Finset.univ \ Ip, (a_p p j * x j / M) ^ (2 * p + 1)
  let L_D : ℝ := ∑ i ∈ Ip, mIp i
  have hLD_pos : 0 < L_D := Finset.sum_pos (fun i hi ↦ by
    have hai : a i ≠ 0 := ha_ne_of_abs (by rw [(Finset.mem_filter.mp hi).2, abs_of_pos hM_pos])
    rw [show mIp i = m_i i hai from dite_eq_left hai]; exact hm_i_pos i hai) hIp_ne
  have hD_lim : Tendsto D atTop (𝓝 L_D) := tendsto_finset_sum_nhds Ip fun i hi ↦ hterm_Ip hi
  have hcomp_part : Finset.univ \ Ip = Im ∪ Ilt := by
    ext j; simp only [Ip, Im, Ilt, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
      Finset.mem_union]
    have hle : |a j * x j| ≤ M := Finset.le_sup' (fun i ↦ |a i * x i|) (Finset.mem_univ j)
    refine ⟨fun hne ↦ hle.lt_or_eq.elim Or.inr fun heq ↦
      Or.inl (((abs_eq hM_pos.le).mp heq).resolve_left hne),
      fun h heq ↦ h.elim (fun hm ↦ by linarith) fun hlt ↦ by
        rw [heq, abs_of_pos hM_pos] at hlt; exact lt_irrefl M hlt⟩
  have hcomp_disj : Disjoint Im Ilt := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by
    rw [h1, abs_neg, abs_of_pos hM_pos] at h2; exact lt_irrefl M h2
  let L_Im : ℝ := ∑ j ∈ Im, mIp j
  have hN_lim : Tendsto N atTop (𝓝 (L_c + L_Im)) := by
    have hIm_lim : Tendsto (fun p ↦ ∑ j ∈ Im, (a_p p j * x j / M) ^ (2 * p + 1)) atTop
        (𝓝 (-L_Im)) := by
      rw [show -L_Im = ∑ j ∈ Im, -mIp j by rw [Finset.sum_neg_distrib]]
      exact tendsto_finset_sum_nhds Im fun j hj ↦ hterm_Im hj
    have hIlt_lim : Tendsto (fun p ↦ ∑ j ∈ Ilt, (a_p p j * x j / M) ^ (2 * p + 1)) atTop
        (𝓝 0) := by
      simpa using tendsto_finset_sum_nhds Ilt fun j hj ↦ hterm_Ilt hj
    have hsub : Tendsto (fun p ↦ (c_p p / M) ^ (2 * p + 1) -
        (∑ j ∈ Im, (a_p p j * x j / M) ^ (2 * p + 1) +
          ∑ j ∈ Ilt, (a_p p j * x j / M) ^ (2 * p + 1))) atTop (𝓝 (L_c + L_Im)) := by
      simpa only [add_zero, sub_neg_eq_add] using hLc_lim.sub (hIm_lim.add hIlt_lim)
    exact hsub.congr fun p ↦ by
      dsimp only [N]; rw [hcomp_part, Finset.sum_union hcomp_disj]
  have hLN_pos : 0 < L_c + L_Im := by
    have hLIm_nonneg : 0 ≤ L_Im := Finset.sum_nonneg fun j _ ↦ by
      dsimp only [mIp]; split_ifs with h
      · exact (hm_i_pos j h).le
      · exact le_rfl
    rcases hc_or_Im with rfl | hIm_ne
    · have := hLc_pos rfl; linarith
    · have hIm_pos : 0 < L_Im := Finset.sum_pos (fun j hj ↦ by
        have haj : a j ≠ 0 := ha_ne_of_abs (by
          rw [(Finset.mem_filter.mp hj).2, abs_neg, abs_of_pos hM_pos])
        rw [show mIp j = m_i j haj from dite_eq_left haj]; exact hm_i_pos j haj) hIm_ne
      linarith
  let α : ℕ → ℝ := fun p ↦ realOddRoot p (N p / D p)
  have hα_lim : Tendsto α atTop (𝓝 1) :=
    tendsto_realOddRoot_one_of_tendsto_pos (div_pos hLN_pos hLD_pos) (hN_lim.div hD_lim hLD_pos.ne')
  let u : ℕ → Fin n → ℝ := fun p i ↦ if i ∈ Ip then α p * x i else x i
  refine ⟨u, tendsto_pi_nhds.mpr fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ Ip
    · simpa [u, hi] using hα_lim.mul_const (x i)
    · exact tendsto_const_nhds.congr fun p ↦ by simp [u, hi]
  · filter_upwards [hD_lim.eventually (lt_mem_nhds hLD_pos)] with p hDp
    have hDp_ne : D p ≠ 0 := hDp.ne'
    have hMpow_ne : M ^ (2 * p + 1) ≠ 0 := (pow_pos hM_pos _).ne'
    apply realOddPow_injective p
    rw [phiInner_eq_phiFinsetSum, realOddPow_phiFinsetSum]
    have hsplit := Finset.sum_sdiff (Finset.subset_univ Ip)
      (f := fun i ↦ realOddPow p (a_p p i * u p i))
    have hIp_sum : ∑ i ∈ Ip, realOddPow p (a_p p i * u p i) =
        realOddPow p (α p) * (D p * M ^ (2 * p + 1)) := by
      calc ∑ i ∈ Ip, realOddPow p (a_p p i * u p i)
          = ∑ i ∈ Ip, realOddPow p (α p) * realOddPow p (a_p p i * x i) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hu : u p i = α p * x i := ite_eq_left hi
              rw [hu, mul_left_comm (a_p p i) (α p) (x i), realOddPow_mul]
        _ = realOddPow p (α p) * ∑ i ∈ Ip, realOddPow p (a_p p i * x i) :=
              (Finset.mul_sum _ _ _).symm
        _ = realOddPow p (α p) * (D p * M ^ (2 * p + 1)) := by
              congr 1; dsimp only [D]; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [div_pow, div_mul_cancel₀ _ hMpow_ne, realOddPow_def]
    have hcomp_sum : ∑ j ∈ Finset.univ \ Ip, realOddPow p (a_p p j * u p j) =
        (∑ j ∈ Finset.univ \ Ip, (a_p p j * x j / M) ^ (2 * p + 1)) * M ^ (2 * p + 1) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ∉ Ip := (Finset.mem_sdiff.mp hj).2
      have hu : u p j = x j := ite_eq_right hj'
      rw [hu, div_pow, div_mul_cancel₀ _ hMpow_ne, realOddPow_def]
    rw [← hsplit, add_comm, hIp_sum, hcomp_sum]
    dsimp only [α]
    rw [realOddPow_realOddRoot, ← mul_assoc, div_mul_cancel₀ _ hDp_ne]
    dsimp only [N]
    rw [sub_mul, div_pow, div_mul_cancel₀ _ hMpow_ne, realOddPow_def, sub_add_cancel]

/-- Second inclusion of Proposition `Hyperplane`:
`H_∞(V) ⊆ Li_{p → ∞} H_p(V)` whenever `|V|_∞ ≠ 0`. -/
theorem limitHyperplane_subset_seqSetLiminf {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hc : boxDet V ≠ 0) :
    limitHyperplane V ⊆ TopologicalSpace.seqSetLiminf (fun p ↦ phiHyperplane p V) := by
  let a : Fin n → ℝ := fun i ↦ boxDet (V.updateRow i 1)
  let a_p : ℕ → Fin n → ℝ := fun p i ↦ phiDet p (V.updateRow i 1)
  let c : ℝ := boxDet V
  let c_p : ℕ → ℝ := fun p ↦ phiDet p V
  have hc_lim : Tendsto c_p atTop (𝓝 c) := tendsto_phiDet_boxDet V
  have hc_pow : ∃ m_c : ℝ, 0 < m_c ∧ Tendsto (fun p ↦ (c_p p / c) ^ (2 * p + 1)) atTop (𝓝 m_c) := by
    let u : Equiv.Perm (Fin n) → ℝ := fun σ ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, V i (σ i)
    have huc : fsum Finset.univ u = c := (boxDet_def V).symm
    have hpos : 0 < symmCount Finset.univ u c := by
      rw [← huc]; exact symmCount_fsum_pos_of_ne_zero (huc ▸ hc)
    refine ⟨(symmCount Finset.univ u c : ℝ), by exact_mod_cast hpos, ?_⟩
    exact (tendsto_phiFinsetSum_div_fsum_pow Finset.univ u (huc ▸ hc)).congr fun p ↦ by
      rw [huc, show c_p p = phiFinsetSum p Finset.univ u from phiDet_eq_phiFinsetSum p V]
  have ha_lim : ∀ i : Fin n, Tendsto (fun p ↦ a_p p i) atTop (𝓝 (a i)) :=
    fun i ↦ tendsto_phiDet_boxDet (V.updateRow i 1)
  have ha_pow : ∀ i : Fin n, a i ≠ 0 →
      ∃ m_i : ℝ, 0 < m_i ∧ Tendsto (fun p ↦ (a_p p i / a i) ^ (2 * p + 1)) atTop (𝓝 m_i) := by
    intro i hai
    let ui : Equiv.Perm (Fin n) → ℝ :=
      fun σ ↦ (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n, (V.updateRow i 1) k (σ k)
    have hui : fsum Finset.univ ui = a i := (boxDet_def (V.updateRow i 1)).symm
    have hpos : 0 < symmCount Finset.univ ui (a i) := by
      rw [← hui]; exact symmCount_fsum_pos_of_ne_zero (hui ▸ hai)
    refine ⟨(symmCount Finset.univ ui (a i) : ℝ), by exact_mod_cast hpos, ?_⟩
    exact (tendsto_phiFinsetSum_div_fsum_pow Finset.univ ui (hui ▸ hai)).congr fun p ↦ by
      rw [hui, show a_p p i = phiFinsetSum p Finset.univ ui from
        phiDet_eq_phiFinsetSum p (V.updateRow i 1)]
  intro x hx
  rw [mem_limitHyperplane_iff] at hx
  rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hneg_pow : ∃ m_c : ℝ, 0 < m_c ∧
        Tendsto (fun p ↦ (-c_p p / -c) ^ (2 * p + 1)) atTop (𝓝 m_c) := by
      obtain ⟨m_c, hm_pos, hm_lim⟩ := hc_pow
      exact ⟨m_c, hm_pos, hm_lim.congr fun p ↦ by rw [neg_div_neg_eq]⟩
    have hx_neg : smileMinusForm a (-x) ≤ -c ∧ -c ≤ smilePlusForm a (-x) := by
      dsimp only [a, c] at hx ⊢
      rw [smilePlusForm_eq_neg_smileMinusForm, smileMinusForm_eq_neg_smilePlusForm, neg_neg]
      exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    obtain ⟨v, hv_lim, hv_ev⟩ := exists_tendsto_phiInner_pos (neg_pos.mpr hc_neg) hc_lim.neg
      hneg_pow ha_lim ha_pow hx_neg
    refine ⟨fun p ↦ -v p, by simpa using hv_lim.neg, hv_ev.mono fun p hp ↦ ?_⟩
    dsimp only
    rw [mem_phiHyperplane_iff, show -v p = (-1 : ℝ) • v p by simp, phiInner_smul_right, hp]
    ring
  · exact exists_tendsto_phiInner_pos hc_pos hc_lim hc_pow ha_lim ha_pow hx

/-- Proposition `Hyperplane` (line 2642, lower limit): if `|V|_∞ ≠ 0`, then
`Li_{p → ∞} H_p(V) = H_∞(V)`. -/
theorem seqSetLiminf_phiHyperplane_eq {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hc : boxDet V ≠ 0) :
    TopologicalSpace.seqSetLiminf (fun p ↦ phiHyperplane p V) = limitHyperplane V :=
  subset_antisymm
    ((TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _).trans
      (seqSetLimsup_phiHyperplane_subset V))
    (limitHyperplane_subset_seqSetLiminf hc)

/-- Proposition `Hyperplane` (line 2642, upper limit): if `|V|_∞ ≠ 0`, then
`Ls_{p → ∞} H_p(V) = H_∞(V)`. -/
theorem seqSetLimsup_phiHyperplane_eq {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hc : boxDet V ≠ 0) :
    TopologicalSpace.seqSetLimsup (fun p ↦ phiHyperplane p V) = limitHyperplane V :=
  subset_antisymm (seqSetLimsup_phiHyperplane_subset V)
    ((limitHyperplane_subset_seqSetLiminf hc).trans
      (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _))

end Hyperplanes

/-! ### 2D algebraic characterization, parallel normal form, and example (lines 2646–2722) -/

section PlanarCharacterization

/-- Repaired 2D algebraic characterization (Eq. at line 2657):
`{z ∈ ℝ² | ⟨![y₁ ⊟ x₁, x₀ ⊟ y₀], z⟩_∞^- ≤ |x, y|_∞ ≤ ⟨![y₁ ⊟ x₁, x₀ ⊟ y₀], z⟩_∞^+}`. -/
noncomputable def boxLine2D (x y : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {z | smileMinusForm ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] z ≤
      boxDet (Matrix.of ![x, y]) ∧
    boxDet (Matrix.of ![x, y]) ≤
      smilePlusForm ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] z}

theorem boxLine2D_def (x y : Fin 2 → ℝ) : boxLine2D x y =
    {z | smileMinusForm ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] z ≤
        boxDet (Matrix.of ![x, y]) ∧
      boxDet (Matrix.of ![x, y]) ≤
        smilePlusForm ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] z} := rfl

@[simp, grind =] theorem mem_boxLine2D_iff {x y z : Fin 2 → ℝ} :
    z ∈ boxLine2D x y ↔
      smileMinusForm ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] z ≤
        boxDet (Matrix.of ![x, y]) ∧
      boxDet (Matrix.of ![x, y]) ≤
        smilePlusForm ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] z := Iff.rfl

theorem boxLine2D_comm (x y : Fin 2 → ℝ) : boxLine2D x y = boxLine2D y x := by
  ext z; simp only [mem_boxLine2D_iff]
  have ha : ![boxminus (x 1) (y 1), boxminus (y 0) (x 0)] =
      (-1 : ℝ) • ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] := by
    ext i; fin_cases i
    · exact (boxminus_swap (x 1) (y 1)).trans (neg_one_mul _).symm
    · exact (boxminus_swap (y 0) (x 0)).trans (neg_one_mul _).symm
  have hdet : boxDet (Matrix.of ![y, x]) = (-1 : ℝ)⁻¹ * boxDet (Matrix.of ![x, y]) := by
    rw [boxDet_fin_two, boxDet_fin_two]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, inv_neg, inv_one,
      neg_mul, one_mul]
    rw [boxminus_swap, mul_comm (y 0) (x 1), mul_comm (y 1) (x 0)]
  rw [ha, hdet, smile_ineq_smul_iff (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num

private lemma exists_smul_of_cross_eq {x z : Fin 2 → ℝ} (hx : x ≠ 0)
    (h : x 1 * z 0 = x 0 * z 1) : ∃ μ : ℝ, z = μ • x := by
  rcases Function.ne_iff.mp hx with ⟨i₀, hi₀⟩
  fin_cases i₀ <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one] at hi₀
  · refine ⟨z 0 / x 0, funext fun i ↦ ?_⟩
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul]; exact (div_mul_cancel₀ (z 0) hi₀).symm
    · change z 1 = z 0 / x 0 * x 1
      rw [div_mul_eq_mul_div, mul_comm (z 0), h, mul_div_cancel_left₀ _ hi₀]
  · refine ⟨z 1 / x 1, funext fun i ↦ ?_⟩
    fin_cases i
    · change z 0 = z 1 / x 1 * x 0
      rw [div_mul_eq_mul_div, mul_comm (z 1), ← h, mul_div_cancel_left₀ _ hi₀]
    · simp only [Pi.smul_apply, smul_eq_mul]; exact (div_mul_cancel₀ (z 1) hi₀).symm

private lemma phiLine_eq_collinear_fin2 {p : ℕ} {x : Fin 2 → ℝ} {l : ℝ}
    (hx : x ≠ 0) (hl : l ≠ 1) :
    phiLine p x (l • x) = {z : Fin 2 → ℝ | x 1 * z 0 = x 0 * z 1} := by
  ext z; rw [mem_phiLine_iff, mem_ofPred_eq]
  refine ⟨fun ⟨t, s, _, hz⟩ ↦ ?_, fun hlin ↦ ?_⟩
  · have hcoord : z = phiAdd p t (s * l) • x := by
      ext i; rw [hz, vecPhiAdd_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, mul_comm t (x i), show s * (l * x i) = x i * (s * l) by ring,
        ← mul_phiAdd, mul_comm (x i)]; rfl
    rw [hcoord]; simp [Pi.smul_apply, smul_eq_mul]; ring
  · obtain ⟨μ, rfl⟩ := exists_smul_of_cross_eq hx hlin
    have hl_ne : realOddPow p l - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
      hl (realOddPow_injective p (h.trans (realOddPow_one p).symm))
    let S := (realOddPow p μ - 1) / (realOddPow p l - 1)
    let T := 1 - S
    refine ⟨realOddRoot p T, realOddRoot p S, ?_, funext fun i ↦ ?_⟩
    · rw [phiAdd_def, realOddPow_realOddRoot, realOddPow_realOddRoot]
      dsimp only [T]; rw [sub_add_cancel, realOddRoot_one]
    · rw [vecPhiAdd_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, mul_comm (realOddRoot p T) (x i),
        show realOddRoot p S * (l • x) i = x i * (realOddRoot p S * l) by
          rw [Pi.smul_apply, smul_eq_mul]; ring,
        ← mul_phiAdd, mul_comm (x i)]
      congr 1; apply realOddPow_injective p
      rw [realOddPow_phiAdd, realOddPow_mul, realOddPow_realOddRoot, realOddPow_realOddRoot]
      dsimp only [T, S]; field_simp [hl_ne]; ring

private lemma limitLine_eq_boxLine2D_of_boxDet_eq_zero {x y : Fin 2 → ℝ} (hxy : x ≠ y)
    (hx0 : x ≠ 0) (hdet : boxDet (Matrix.of ![x, y]) = 0) :
    limitLine x y = boxLine2D x y := by
  have hcol : x 0 * y 1 = x 1 * y 0 := by
    rw [boxDet_fin_two, boxminus_eq_zero_iff] at hdet; simpa using hdet
  obtain ⟨l, rfl⟩ := exists_smul_of_cross_eq hx0 hcol.symm
  have hl : l ≠ 1 := fun h1 ↦ hxy (by simp [h1])
  have hset : limitLine x (l • x) = {z : Fin 2 → ℝ | x 1 * z 0 = x 0 * z 1} := by
    have hclosed : IsClosed {z : Fin 2 → ℝ | x 1 * z 0 = x 0 * z 1} :=
      isClosed_eq (continuous_const.mul (continuous_apply 0))
        (continuous_const.mul (continuous_apply 1))
    rw [← seqSetLimsup_phiLine_eq_limitLine hxy]
    calc TopologicalSpace.seqSetLimsup (fun p ↦ phiLine p x (l • x))
        = TopologicalSpace.seqSetLimsup (fun _ ↦ {z : Fin 2 → ℝ | x 1 * z 0 = x 0 * z 1}) := by
            congr 1; ext p z; rw [phiLine_eq_collinear_fin2 hx0 hl]
      _ = closure {z : Fin 2 → ℝ | x 1 * z 0 = x 0 * z 1} := TopologicalSpace.seqSetLimsup_const _
      _ = {z : Fin 2 → ℝ | x 1 * z 0 = x 0 * z 1} := hclosed.closure_eq
  rw [hset]; ext z
  rw [mem_boxLine2D_iff, mem_ofPred_eq, hdet, smileMinusForm_fin2, smilePlusForm_fin2]
  have hscale (u : ℝ) : boxminus (l * u) u = boxminus l 1 * u := by
    calc boxminus (l * u) u = boxplus (u * l) (u * (-1)) := by rw [boxminus_def]; ring_nf
      _ = u * boxplus l (-1) := (mul_boxplus u l (-1)).symm
      _ = boxminus l 1 * u := by rw [boxminus_def, mul_comm]
  have ha0 : boxminus (l * x 1) (x 1) = boxminus l 1 * x 1 := hscale (x 1)
  have ha1 : boxminus (x 0) (l * x 0) = -(boxminus l 1 * x 0) := by
    rw [boxminus_swap (x 0) (l * x 0), hscale (x 0)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, ha0, ha1]
  rw [smileMinus_le_zero_and_zero_le_smilePlus_iff]
  have hk : boxminus l 1 ≠ 0 := boxminus_eq_zero_iff.not.mpr hl
  have mp (h : boxminus l 1 * x 1 * z 0 = -(-(boxminus l 1 * x 0) * z 1)) :
      x 1 * z 0 = x 0 * z 1 :=
    mul_left_cancel₀ hk (by linear_combination h)
  have mpr (h : x 1 * z 0 = x 0 * z 1) :
      boxminus l 1 * x 1 * z 0 = -(-(boxminus l 1 * x 0) * z 1) := by
    calc boxminus l 1 * x 1 * z 0 = boxminus l 1 * (x 0 * z 1) := by rw [mul_assoc, h]
      _ = -(-(boxminus l 1 * x 0) * z 1) := by ring
  exact ⟨mpr, mp⟩

/-- Universal 2D algebraic characterization (repaired Eq. 2657): for all distinct
`x ≠ y : Fin 2 → ℝ` (both `|x, y|_∞ ≠ 0` and `|x, y|_∞ = 0`), `limitLine x y = boxLine2D x y`. -/
theorem limitLine_eq_boxLine2D {x y : Fin 2 → ℝ} (hxy : x ≠ y) :
    limitLine x y = boxLine2D x y := by
  by_cases hdet : boxDet (Matrix.of ![x, y]) = 0
  · by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun h ↦ hxy (hx0.trans h.symm)
      rw [limitLine_comm, boxLine2D_comm]
      exact limitLine_eq_boxLine2D_of_boxDet_eq_zero hxy.symm hy0
        (by rw [boxDet_fin_two, boxminus_eq_zero_iff]; rw [boxDet_fin_two,
          boxminus_eq_zero_iff] at hdet; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hdet ⊢; linarith)
    · exact limitLine_eq_boxLine2D_of_boxDet_eq_zero hxy hx0 hdet
  · let V : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.of ![x, y])ᵀ
    have hV_det_eq : boxDet V = boxDet (Matrix.of ![x, y]) := boxDet_transpose _
    have hV_det : boxDet V ≠ 0 := hV_det_eq ▸ hdet
    have hV_row0 : boxDet (V.updateRow 0 1) = boxminus (y 1) (x 1) := by
      rw [boxDet_fin_two]; simp [V, Matrix.updateRow_apply]
    have hV_row1 : boxDet (V.updateRow 1 1) = boxminus (x 0) (y 0) := by
      rw [boxDet_fin_two]; simp [V, Matrix.updateRow_apply]
    have hlim_eq : limitHyperplane V = boxLine2D x y := by
      ext z; simp only [mem_limitHyperplane_iff, mem_boxLine2D_iff]
      have hvec : (fun i ↦ boxDet (V.updateRow i 1)) =
          ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] := by
        ext i; fin_cases i <;> [exact hV_row0; exact hV_row1]
      rw [hvec, hV_det_eq]
    have hev : ∀ᶠ p in atTop, phiLine p x y = phiHyperplane p V := by
      filter_upwards [(tendsto_phiDet_boxDet V).eventually_ne hV_det] with p hp
      rw [phiHyperplane_eq_preimage_affineSpan hp]
      have hrange : Set.range (fun j : Fin 2 ↦ vecPhi p 2 (Vᵀ j)) =
          {vecPhi p 2 x, vecPhi p 2 y} := by
        ext w; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨j, hj⟩ ↦ ?_,
          fun h ↦ h.elim (fun h1 ↦ ⟨0, h1.symm⟩) (fun h2 ↦ ⟨1, h2.symm⟩)⟩
        fin_cases j
        · exact Or.inl hj.symm
        · exact Or.inr hj.symm
      ext z
      rw [mem_phiLine_iff_vecPhi, euclidLine_eq_affineSpan_pair, Set.mem_preimage, SetLike.mem_coe,
        hrange, SetLike.mem_coe]
    rw [← seqSetLimsup_phiLine_eq_limitLine hxy, ← hlim_eq, ← seqSetLimsup_phiHyperplane_eq hV_det]
    exact subset_antisymm
      (TopologicalSpace.seqSetLimsup_mono (hev.mono fun _ h ↦ h.subset))
      (TopologicalSpace.seqSetLimsup_mono (hev.mono fun _ h ↦ h.symm.subset))

/-- Repaired Lemma (lines 2662–2665): any two `ϝ`-parallel limit lines `limitLine x y` and
`limitLine u v` in `ℝ²` share a common normal vector `a : Fin 2 → ℝ` with different right-hand
side constants `c, d : ℝ` (removing the extraneous trailing `≤ c` from the source text). -/
theorem exists_normal_eq_of_areFParallel_fin2 {x y u v : Fin 2 → ℝ} (hxy : x ≠ y) (huv : u ≠ v)
    (hpar : AreFParallel x y u v) :
    ∃ (a : Fin 2 → ℝ) (c d : ℝ),
      limitLine x y = {z | smileMinusForm a z ≤ c ∧ c ≤ smilePlusForm a z} ∧
      limitLine u v = {z | smileMinusForm a z ≤ d ∧ d ≤ smilePlusForm a z} := by
  obtain ⟨α, hα, hvec⟩ := hpar
  let a : Fin 2 → ℝ := ![boxminus (v 1) (u 1), boxminus (u 0) (v 0)]
  have hnorm : ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] = α • a := by
    have h0 := congrFun hvec 0; have h1 := congrFun hvec 1
    simp only [vecBoxminus_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    ext i; fin_cases i
    · dsimp [a]; rw [boxminus_swap (y 1) (x 1), h1, boxminus_swap (v 1) (u 1)]; ring
    · dsimp [a]; exact h0
  refine ⟨a, α⁻¹ * boxDet (Matrix.of ![x, y]), boxDet (Matrix.of ![u, v]), ?_, ?_⟩
  · rw [limitLine_eq_boxLine2D hxy]; ext z
    rw [mem_boxLine2D_iff, hnorm, smile_ineq_smul_iff hα]; rfl
  · rw [limitLine_eq_boxLine2D huv]; rfl

/-- Repaired 2D parallel example (lines 2690–2722): for `x = (3, 1)`, `y = (1, -2)`,
`u = (-2, 4)`, `v = (-6, 1)`, we have `u ⊟ v = 2 (x ⊟ y)`, `|x, y|_∞ = -6`, `|u, v|_∞ = 24`,
and both lines share the normal `a = (2, -3)` with constants `6` and `-12`. -/
theorem expl_parallel_2d :
    let x : Fin 2 → ℝ := ![3, 1]; let y : Fin 2 → ℝ := ![1, -2]
    let u : Fin 2 → ℝ := ![-2, 4]; let v : Fin 2 → ℝ := ![-6, 1]
    vecBoxminus x y = ![3, 2] ∧ vecBoxminus u v = ![6, 4] ∧
    vecBoxminus u v = (2 : ℝ) • vecBoxminus x y ∧ AreFParallel x y u v ∧
    boxDet (Matrix.of ![x, y]) = -6 ∧ boxDet (Matrix.of ![u, v]) = 24 ∧
    limitLine x y = {z | smileMinusForm ![2, -3] z ≤ 6 ∧ 6 ≤ smilePlusForm ![2, -3] z} ∧
    limitLine u v = {z | smileMinusForm ![2, -3] z ≤ -12 ∧ -12 ≤ smilePlusForm ![2, -3] z} := by
  intro x y u v
  have hxmy : vecBoxminus x y = ![3, 2] := by
    ext i; fin_cases i <;> simp [x, y, vecBoxminus_apply, boxminus_def, boxplus_def]
  have humv : vecBoxminus u v = ![6, 4] := by
    ext i; fin_cases i <;> simp [u, v, vecBoxminus_apply, boxminus_def, boxplus_def]; norm_num
  have hmul : vecBoxminus u v = (2 : ℝ) • vecBoxminus x y := by
    rw [hxmy, humv]; ext i; fin_cases i <;> norm_num
  have hpar : AreFParallel x y u v :=
    ⟨(1 / 2 : ℝ), by norm_num, by rw [hmul, smul_smul]; norm_num⟩
  have hdet1 : boxDet (Matrix.of ![x, y]) = -6 := by
    rw [boxDet_fin_two]; simp [x, y, boxminus_def, boxplus_def]; norm_num
  have hdet2 : boxDet (Matrix.of ![u, v]) = 24 := by
    rw [boxDet_fin_two]; simp [u, v, boxminus_def, boxplus_def]; norm_num
  have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; norm_num [x, y] at this
  have huv : u ≠ v := fun h ↦ by have := congrFun h 0; norm_num [u, v] at this
  have hL1 : limitLine x y =
      {z | smileMinusForm ![2, -3] z ≤ 6 ∧ 6 ≤ smilePlusForm ![2, -3] z} := by
    rw [limitLine_eq_boxLine2D hxy]
    have hn : ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] = (-1 : ℝ) • ![2, -3] := by
      ext i; fin_cases i <;> simp [x, y, boxminus_def, boxplus_def]
    ext z; rw [mem_boxLine2D_iff, hn, hdet1, smile_ineq_smul_iff (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num
  have hL2 : limitLine u v =
      {z | smileMinusForm ![2, -3] z ≤ -12 ∧ -12 ≤ smilePlusForm ![2, -3] z} := by
    rw [limitLine_eq_boxLine2D huv]
    have hn : ![boxminus (v 1) (u 1), boxminus (u 0) (v 0)] = (-2 : ℝ) • ![2, -3] := by
      ext i; fin_cases i <;> simp [u, v, boxminus_def, boxplus_def] <;> norm_num
    ext z; rw [mem_boxLine2D_iff, hn, hdet2, smile_ineq_smul_iff (by norm_num : (-2 : ℝ) ≠ 0)]
    norm_num
  exact ⟨hxmy, humv, hmul, hpar, hdet1, hdet2, hL1, hL2⟩

end PlanarCharacterization

/-! ### Non-Euclidean incidence theorems `(i)–(iv)` (Figures 12–13, lines 2628–2636) -/

section NonEuclideanIncidence

/-- Property `(i)` (Figure 12, line 2628): two distinct `ϝ`-parallel lines in `ℝ²` can have
infinitely many common points. -/
theorem exists_parallel_distinct_infinite_inter :
    ∃ x y u v : Fin 2 → ℝ, x ≠ y ∧ u ≠ v ∧ AreFParallel x y u v ∧
      limitLine x y ≠ limitLine u v ∧ (limitLine x y ∩ limitLine u v).Infinite := by
  let x : Fin 2 → ℝ := ![3, 2]; let y : Fin 2 → ℝ := ![-2, 1]
  let u : Fin 2 → ℝ := ![6, 4]; let v : Fin 2 → ℝ := ![-4, 2]
  have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; norm_num [x, y] at this
  have huv : u ≠ v := fun h ↦ by have := congrFun h 0; norm_num [u, v] at this
  have hpar : AreFParallel x y u v := ⟨(1 / 2 : ℝ), by norm_num, by
    ext i; fin_cases i <;> simp [x, y, u, v, vecBoxminus_apply, boxminus_def, boxplus_def] <;>
      norm_num⟩
  have hL1 : limitLine x y =
      {z | smileMinusForm ![-2, 3] z ≤ 4 ∧ 4 ≤ smilePlusForm ![-2, 3] z} := by
    rw [limitLine_eq_boxLine2D hxy]
    have hn : ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] = ![-2, 3] := by
      ext i; fin_cases i <;> simp [x, y, boxminus_def, boxplus_def]; norm_num
    have hd : boxDet (Matrix.of ![x, y]) = 4 := by
      rw [boxDet_fin_two]; simp [x, y, boxminus_def, boxplus_def]; norm_num
    ext z; rw [mem_boxLine2D_iff, hn, hd]; rfl
  have hL2 : limitLine u v =
      {z | smileMinusForm ![-2, 3] z ≤ 8 ∧ 8 ≤ smilePlusForm ![-2, 3] z} := by
    rw [limitLine_eq_boxLine2D huv]
    have hn : ![boxminus (v 1) (u 1), boxminus (u 0) (v 0)] = (2 : ℝ) • ![-2, 3] := by
      ext i; fin_cases i <;> simp [u, v, boxminus_def, boxplus_def] <;> norm_num
    have hd : boxDet (Matrix.of ![u, v]) = 16 := by
      rw [boxDet_fin_two]; simp [u, v, boxminus_def, boxplus_def]; norm_num
    ext z; rw [mem_boxLine2D_iff, hn, hd, smile_ineq_smul_iff (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hne : limitLine x y ≠ limitLine u v := fun h ↦ by
    have hx_in : x ∈ limitLine x y := left_mem_limitLine x y
    rw [h, hL2] at hx_in
    have hsp : smilePlusForm ![-2, 3] x ≤ 6 := by
      rw [smilePlusForm_fin2, smilePlus_def]; simp [x, smileMinus_def]; norm_num
    linarith [hx_in.2]
  let f : ℝ → Fin 2 → ℝ := fun t ↦ ![3 * t, 2 * t]
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have := congrFun h 0; dsimp [f] at this; linarith
  have hsub : f '' Set.Ioi 2 ⊆ limitLine x y ∩ limitLine u v := by
    rintro z ⟨t, ht2, rfl⟩
    have ht2' : 2 < t := ht2
    have hsm : smileMinusForm ![-2, 3] (f t) = -6 * t := by
      rw [smileMinusForm_fin2]; simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (-2 : ℝ) * (3 * t) = -(6 * t) by ring, show (3 : ℝ) * (2 * t) = 6 * t by ring,
        smileMinus_of_abs_eq (abs_neg _), min_eq_left (by linarith)]; ring
    have hsp : smilePlusForm ![-2, 3] (f t) = 6 * t := by
      rw [smilePlusForm_fin2]; simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [smilePlus_def, show -((-2 : ℝ) * (3 * t)) = 6 * t by ring,
        show -((3 : ℝ) * (2 * t)) = -(6 * t) by ring,
        smileMinus_of_abs_eq (abs_neg _).symm, min_eq_right (by linarith)]; ring
    rw [Set.mem_inter_iff, hL1, hL2]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ⟨x, y, u, v, hxy, huv, hpar, hne, ((Set.Ioi_infinite (2 : ℝ)).image hf_inj.injOn).mono hsub⟩

/-- Property `(ii)` (Figure 12, line 2630): there exist two distinct points `a ≠ b` in `ℝ²`
contained in infinitely many distinct `ϝ`-lines. -/
theorem exists_infinite_limitLines_through_two_points :
    ∃ a b : Fin 2 → ℝ, a ≠ b ∧ ∃ L : ℝ → Set (Fin 2 → ℝ),
      InjOn L (Set.Ioo 3 4) ∧ (Set.Ioo (3 : ℝ) 4).Infinite ∧
      ∀ c ∈ Set.Ioo (3 : ℝ) 4, ∃ u v : Fin 2 → ℝ, u ≠ v ∧ L c = limitLine u v ∧
        a ∈ L c ∧ b ∈ L c := by
  let a : Fin 2 → ℝ := ![5, 4]; let b : Fin 2 → ℝ := ![10, 8]
  let v : ℝ → Fin 2 → ℝ := fun c ↦ ![-c, 2]
  let L : ℝ → Set (Fin 2 → ℝ) := fun c ↦ limitLine a (v c)
  have hab : a ≠ b := fun h ↦ by have := congrFun h 0; norm_num [a, b] at this
  have hnorm (c : ℝ) (hc : c ∈ Set.Ioo (3 : ℝ) 4) :
      ![boxminus (v c 1) (a 1), boxminus (a 0) (v c 0)] = ![-4, 5] := by
    ext i; fin_cases i
    · simp [a, v, boxminus_def, boxplus_def]; norm_num
    · simp only [a, v, Matrix.cons_val_zero, Matrix.cons_val_one, boxminus_def, neg_neg]
      exact boxplus_of_abs_gt (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (by linarith [hc.1])]; linarith [hc.2])
  have hdet (c : ℝ) (hc : c ∈ Set.Ioo (3 : ℝ) 4) : boxDet (Matrix.of ![a, v c]) = 4 * c := by
    rw [boxDet_fin_two]
    simp only [a, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      boxminus_def, mul_neg, neg_neg]
    exact boxplus_of_abs_lt (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 * 2),
      abs_of_pos (by linarith [hc.1])]; linarith [hc.1])
  have huv (c : ℝ) (hc : c ∈ Set.Ioo (3 : ℝ) 4) : a ≠ v c := fun h ↦ by
    have := congrFun h 0; simp only [a, v, Matrix.cons_val_zero] at this; linarith [hc.1]
  have hinj : InjOn L (Set.Ioo (3 : ℝ) 4) := fun c₁ hc₁ c₂ hc₂ hEq ↦ by
    have hmem : v c₁ ∈ L c₂ := by rw [← hEq]; exact right_mem_limitLine a (v c₁)
    rw [show L c₂ = limitLine a (v c₂) from rfl, limitLine_eq_boxLine2D (huv c₂ hc₂),
      mem_boxLine2D_iff, hnorm c₂ hc₂, hdet c₂ hc₂, smileMinusForm_fin2, smilePlusForm_fin2] at hmem
    have hsm : smileMinus (![-4, 5] 0 * v c₁ 0) (![-4, 5] 1 * v c₁ 1) = 4 * c₁ := by
      change smileMinus (-4 * -c₁) (5 * 2) = 4 * c₁
      rw [show (-4 : ℝ) * -c₁ = 4 * c₁ by ring, show (5 : ℝ) * 2 = 10 by ring]
      exact smileMinus_of_abs_gt (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 10),
        abs_of_pos (by linarith [hc₁.1])]; linarith [hc₁.1])
    have hsp : smilePlus (![-4, 5] 0 * v c₁ 0) (![-4, 5] 1 * v c₁ 1) = 4 * c₁ := by
      change smilePlus (-4 * -c₁) (5 * 2) = 4 * c₁
      rw [smilePlus_def, show -((-4 : ℝ) * -c₁) = -(4 * c₁) by ring,
        show -((5 : ℝ) * 2) = -10 by ring]
      rw [smileMinus_of_abs_gt (by rw [abs_neg, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10),
        abs_of_pos (by linarith [hc₁.1])]; linarith [hc₁.1]), neg_neg]
    rw [hsm, hsp] at hmem; linarith
  refine ⟨a, b, hab, L, hinj, Set.Ioo_infinite (by norm_num), fun c hc ↦ ⟨a, v c, huv c hc, rfl,
    left_mem_limitLine a (v c), ?_⟩⟩
  rw [show L c = limitLine a (v c) from rfl, limitLine_eq_boxLine2D (huv c hc),
    mem_boxLine2D_iff, hnorm c hc, hdet c hc, smileMinusForm_fin2, smilePlusForm_fin2]
  have hsm : smileMinus (![-4, 5] 0 * b 0) (![-4, 5] 1 * b 1) = -40 := by
    simp [b, smileMinus_def]; norm_num
  have hsp : smilePlus (![-4, 5] 0 * b 0) (![-4, 5] 1 * b 1) = 40 := by
    rw [smilePlus_def]; simp [b, smileMinus_def]; norm_num
  rw [hsm, hsp]; constructor <;> linarith [hc.1, hc.2]

/-- Property `(iii)` (Figure 13, line 2633): two non-parallel (secant) `ϝ`-lines in `ℝ²` can
have infinitely many common points. -/
theorem exists_nonparallel_infinite_inter :
    ∃ x y u v : Fin 2 → ℝ, x ≠ y ∧ u ≠ v ∧ ¬ AreFParallel x y u v ∧
      limitLine x y ≠ limitLine u v ∧ (limitLine x y ∩ limitLine u v).Infinite := by
  let x : Fin 2 → ℝ := ![6, 4]; let y : Fin 2 → ℝ := ![-3, 2]
  let u : Fin 2 → ℝ := ![-1, 2]; let v : Fin 2 → ℝ := ![1, 2]
  have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; norm_num [x, y] at this
  have huv : u ≠ v := fun h ↦ by have := congrFun h 0; norm_num [u, v] at this
  have hnpar : ¬ AreFParallel x y u v := fun ⟨α, _, hvec⟩ ↦ by
    have h1 := congrFun hvec 1
    simp [x, y, u, v, vecBoxminus_apply, boxminus_def, boxplus_def] at h1; norm_num at h1
  have hL1 : limitLine x y =
      {z | smileMinusForm ![-4, 6] z ≤ 12 ∧ 12 ≤ smilePlusForm ![-4, 6] z} := by
    rw [limitLine_eq_boxLine2D hxy]
    have hn : ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] = ![-4, 6] := by
      ext i; fin_cases i <;> simp [x, y, boxminus_def, boxplus_def] <;> norm_num
    have hd : boxDet (Matrix.of ![x, y]) = 12 := by
      rw [boxDet_fin_two]; simp [x, y, boxminus_def, boxplus_def]; norm_num
    ext z; rw [mem_boxLine2D_iff, hn, hd]; rfl
  have hL2 : limitLine u v = {z : Fin 2 → ℝ | z 1 = 2} := by
    rw [limitLine_eq_boxLine2D huv]
    have hn : ![boxminus (v 1) (u 1), boxminus (u 0) (v 0)] = ![0, -1] := by
      ext i; fin_cases i <;> simp [u, v, boxminus_def]
    have hd : boxDet (Matrix.of ![u, v]) = -2 := by
      rw [boxDet_fin_two]; simp [u, v, boxminus_def]
    ext z; rw [mem_boxLine2D_iff, hn, hd, mem_ofPred_eq, smileMinusForm_fin2, smilePlusForm_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, neg_one_mul,
      zero_smileMinus, smilePlus_def, neg_zero, neg_neg]
    exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
  have hne : limitLine x y ≠ limitLine u v := fun h ↦ by
    have hx_in : x ∈ limitLine x y := left_mem_limitLine x y
    rw [h, hL2] at hx_in; norm_num [x] at hx_in
  let f : ℝ → Fin 2 → ℝ := fun t ↦ ![t, 2]
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have := congrFun h 0; simpa [f] using this
  have hsub : f '' Set.Ioo 1 3 ⊆ limitLine x y ∩ limitLine u v := by
    rintro z ⟨t, ⟨ht1, ht3⟩, rfl⟩
    have hlt : |-4 * t| < |12| := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by linarith)]; linarith
    have hsm : smileMinusForm ![-4, 6] (f t) = 12 := by
      rw [smileMinusForm_fin2]; simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (6 : ℝ) * 2 = 12 by ring]; exact smileMinus_of_abs_lt hlt
    have hsp : smilePlusForm ![-4, 6] (f t) = 12 := by
      rw [smilePlusForm_fin2, smilePlus_def]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show -((6 : ℝ) * 2) = -12 by ring,
        smileMinus_of_abs_lt (by simpa [abs_neg] using hlt), neg_neg]
    rw [Set.mem_inter_iff, hL1, hL2]; exact ⟨⟨by linarith, by linarith⟩, by simp [f]⟩
  exact ⟨x, y, u, v, hxy, huv, hnpar, hne,
    ((Set.Ioo_infinite (by norm_num : (1 : ℝ) < 3)).image hf_inj.injOn).mono hsub⟩

/-- Property `(iv)` (Figure 13, line 2636): a `ϝ`-line in `ℝ²` need not be spanned by two
distinct points it contains. -/
theorem exists_two_points_not_spanning_limitLine :
    ∃ x y a b : Fin 2 → ℝ, x ≠ y ∧ a ≠ b ∧ a ∈ limitLine x y ∧ b ∈ limitLine x y ∧
      limitLine a b ≠ limitLine x y := by
  let x : Fin 2 → ℝ := ![6, 4]; let y : Fin 2 → ℝ := ![-3, 2]
  let a : Fin 2 → ℝ := ![-1, 2]; let b : Fin 2 → ℝ := ![1, 2]
  have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; norm_num [x, y] at this
  have hab : a ≠ b := fun h ↦ by have := congrFun h 0; norm_num [a, b] at this
  have hn1 : ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] = ![-4, 6] := by
    ext i; fin_cases i <;> simp [x, y, boxminus_def, boxplus_def] <;> norm_num
  have hd1 : boxDet (Matrix.of ![x, y]) = 12 := by
    rw [boxDet_fin_two]; simp [x, y, boxminus_def, boxplus_def]; norm_num
  have ha_in : a ∈ limitLine x y := by
    rw [limitLine_eq_boxLine2D hxy, mem_boxLine2D_iff, hn1, hd1,
      smileMinusForm_fin2, smilePlusForm_fin2]
    exact ⟨by simp [a, smileMinus_def]; norm_num,
      by rw [smilePlus_def]; simp [a, smileMinus_def]; norm_num⟩
  have hb_in : b ∈ limitLine x y := by
    rw [limitLine_eq_boxLine2D hxy, mem_boxLine2D_iff, hn1, hd1,
      smileMinusForm_fin2, smilePlusForm_fin2]
    exact ⟨by simp [b, smileMinus_def]; norm_num,
      by rw [smilePlus_def]; simp [b, smileMinus_def]; norm_num⟩
  have hne : limitLine a b ≠ limitLine x y := fun h ↦ by
    have hx_in : x ∈ limitLine a b := h ▸ left_mem_limitLine x y
    rw [limitLine_eq_boxLine2D hab, mem_boxLine2D_iff] at hx_in
    have hn2 : ![boxminus (b 1) (a 1), boxminus (a 0) (b 0)] = ![0, -1] := by
      ext i; fin_cases i <;> simp [a, b, boxminus_def]
    have hd2 : boxDet (Matrix.of ![a, b]) = -2 := by
      rw [boxDet_fin_two]; simp [a, b, boxminus_def]
    rw [hn2, hd2, smilePlusForm_fin2] at hx_in
    have hsp : smilePlus (![0, -1] 0 * x 0) (![0, -1] 1 * x 1) = -4 := by
      rw [smilePlus_def]; simp [x]
    linarith [hx_in.2]
  exact ⟨x, y, a, b, hxy, hab, ha_in, hb_in, hne⟩

end NonEuclideanIncidence

end Papers.arxiv_2401_07317
