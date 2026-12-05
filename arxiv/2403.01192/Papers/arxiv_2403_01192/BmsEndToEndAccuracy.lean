module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v1), https://arxiv.org/abs/2403.01192v1. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.BmsQ0RotRastCalibration
public import Papers.arxiv_2403_01192.BmsQuarterCalibration

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End 16-D BMS `csgRun` Recovery (`arXiv:2403.01192v1`, Section IV)

End-to-end execution theorems proving that the full Composite Separability Grouping pipeline
`csgRun` directly evaluates the objective to recover the exact ground-truth separable sets
`bmsS1Star = {1, 6, 7, 12}`, `bmsS2Star = {0, 5, 10, 11}`, `bmsS3Star = {4, 9, 14, 15}`, and
non-separable blocks `[{3, 8}, {2, 13}]` (`bmsGroupStar`) on the four 16-dimensional
multi-group partially separable BMS benchmarks `bmsF12`, `bmsF13`, `bmsF14`, and
`bmsF15Shifted` over `bmsBox = [1, 39/32]¹⁶` with `m = 2`, `P = bmsPerm`, `R = bmsRot`,
`o = bmsShift`, and `(ε₁ = ε₂ = ε = 1/10000, δ = 1/500)`, achieving `saMetric = 1`,
`naMatchedMetric = 1`, and `naGreedyMetric = 1`.

## Main declarations

- `Papers.arxiv_2403_01192.csgRun_bmsF12_accuracy`
- `Papers.arxiv_2403_01192.csgRun_bmsF13_accuracy`
- `Papers.arxiv_2403_01192.csgRun_bmsF14_accuracy`
- `Papers.arxiv_2403_01192.csgRun_bmsF15Shifted_accuracy`

## Source correspondence

Anchored to `TAI_template.tex` (`arXiv:2403.01192v1`):
- Algorithms 1–5 (`\label{algorithm_CSG}`, lines 502–781).
- BMS Table II `f₁₂`–`f₁₅` (`\label{tab BMS}`, lines 909–912) and accuracy metrics `SA`, `NA`
  (`\label{equ SA}`, lines 975–994).

## Formalization Notes

Uses regularized `bmsF15Shifted` (`log (1 + ∑ ...)`) instead of unbounded `bmsF15` (see
`BenchmarkSuite.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Shared Quarter-Decomposed 16-D `csgRun` Recovery Driver -/

section BmsEndToEndDriver

private lemma dependsOnlyOn_compl_singleton_of_disjoint {A B : Finset (Fin 16)}
    (hAB : Disjoint A B) {i : Fin 16} (hi : i ∈ A) {g : (Fin 16 → ℝ) → ℝ}
    (hg : DependsOnlyOn (B : Set (Fin 16)) g) :
    DependsOnlyOn ({i}ᶜ : Set (Fin 16)) g :=
  hg.mono fun _ hj hji ↦ Finset.disjoint_left.mp hAB hi (Set.mem_singleton_iff.mp hji ▸ hj)

private lemma disjoint_s1_s2 : Disjoint bmsS1Star bmsS2Star := by
  rw [bmsS1Star_def, bmsS2Star_def]; decide

private lemma disjoint_s1_s3 : Disjoint bmsS1Star bmsS3Star := by
  rw [bmsS1Star_def, bmsS3Star_def]; decide

private lemma disjoint_s1_q0 : Disjoint bmsS1Star ({2, 3, 8, 13} : Finset (Fin 16)) := by
  rw [bmsS1Star_def]; decide

private lemma disjoint_s2_s3 : Disjoint bmsS2Star bmsS3Star := by
  rw [bmsS2Star_def, bmsS3Star_def]; decide

private lemma disjoint_s2_q0 : Disjoint bmsS2Star ({2, 3, 8, 13} : Finset (Fin 16)) := by
  rw [bmsS2Star_def]; decide

private lemma disjoint_s3_q0 : Disjoint bmsS3Star ({2, 3, 8, 13} : Finset (Fin 16)) := by
  rw [bmsS3Star_def]; decide

private lemma mem_q0_cases {i : Fin 16} (hi : i ∈ ({2, 3, 8, 13} : Finset (Fin 16))) :
    i = 3 ∨ i = 8 ∨ i = 13 ∨ i = 2 := by
  revert hi; fin_cases i <;> decide

private lemma bms_quarter_cases (i : Fin 16) :
    i ∈ bmsS1Star ∨ i ∈ bmsS2Star ∨ i ∈ bmsS3Star ∨ i ∈ ({2, 3, 8, 13} : Finset (Fin 16)) := by
  rw [bmsS1Star_def, bmsS2Star_def, bmsS3Star_def]
  fin_cases i <;> decide

private lemma notMem_s1_s2_of_mem_q0 {k : Fin 16}
    (hk : k ∈ ({2, 3, 8, 13} : Finset (Fin 16))) : k ∉ bmsS1Star ∪ bmsS2Star := by
  rw [bmsS1Star_def, bmsS2Star_def]; revert hk; fin_cases k <;> decide

private lemma notMem_s1_s2_of_mem_s3 {k : Fin 16} (hk : k ∈ bmsS3Star) :
    k ∉ bmsS1Star ∪ bmsS2Star := by
  rw [bmsS3Star_def] at hk
  rw [bmsS1Star_def, bmsS2Star_def]; revert hk; fin_cases k <;> decide

private lemma univ_sdiff_s1_s2_eq :
    (Finset.univ : Finset (Fin 16)) \ (bmsS1Star ∪ bmsS2Star) =
      bmsS3Star ∪ ({2, 3, 8, 13} : Finset (Fin 16)) := by
  rw [bmsS1Star_def, bmsS2Star_def, bmsS3Star_def]; decide

private lemma csgRun_bms_quarter_accuracy
    {f q1 q2 q3 q0 : (Fin 16 → ℝ) → ℝ}
    (hf : ∀ x, f x = q1 x + q2 x + q3 x + q0 x)
    (hq1Dep : DependsOnlyOn (bmsS1Star : Set (Fin 16)) q1)
    (hq2Dep : DependsOnlyOn (bmsS2Star : Set (Fin 16)) q2)
    (hq3Dep : DependsOnlyOn (bmsS3Star : Set (Fin 16)) q3)
    (hq0Dep : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16)) q0)
    (hq1_s1 : ∀ i ∈ bmsS1Star, csgBeta1 q1 bmsLb bmsUb i = 0)
    (hq2_s2 : ∀ i ∈ bmsS2Star,
      (1 / 10000 : ℝ) < csgBeta1 q2 bmsLb bmsUb i ∧ msvdBeta2 q2 bmsLb bmsUb i = 0)
    (hq3_s3 : ∀ i ∈ bmsS3Star,
      (1 / 10000 : ℝ) < csgBeta1 q3 bmsLb bmsUb i ∧
      (1 / 10000 : ℝ) < msvdBeta2 q3 bmsLb bmsUb i ∧
      (∀ cv, GoldenSection.IsStrictlyUnimodalOn
        (-fun t ↦ q3 (coordReplace cv i t)) (bmsLb i) (bmsUb i) (bmsShift i)) ∧
      (∀ (cArc : Fin 16 → Fin 16 → ℝ), |cArc i i - bmsShift i| ≤ 1 / 20000 →
        ∀ S : Finset (Fin 16),
          let base := coordSplice ((S.erase i : Finset (Fin 16)) : Set (Fin 16)) (cArc i) bmsUb
          bmsLb i ≤ cArc i i - 1 / 500 ∧ cArc i i + 1 / 500 ≤ bmsUb i ∧
          0 < q3 (coordReplace base i (base i - 1 / 500)) - q3 base ∧
          0 < q3 (coordReplace base i (base i + 1 / 500)) - q3 base ∧
          gsvdPred q3 bmsLb bmsUb cArc (1 / 500) S i = true))
    (hq0_s12 : ∀ i : Fin 16, i = 3 ∨ i = 8 ∨ i = 13 ∨ i = 2 →
      (1 / 10000 : ℝ) < csgBeta1 q0 bmsLb bmsUb i ∧
        (1 / 10000 : ℝ) < msvdBeta2 q0 bmsLb bmsUb i)
    (hq0_s34 :
      (∀ k ∈ ({2, 3, 8, 13} : Finset (Fin 16)),
        let st := csgBuildArchive f bmsLb bmsUb (1 / 10000) (1 / 10000)
          (csgGssMin f bmsLb bmsUb (1 / 10000))
        k ∉ st.s1 ∪ st.s2) →
      let st := csgBuildArchive f bmsLb bmsUb (1 / 10000) (1 / 10000)
        (csgGssMin f bmsLb bmsUb (1 / 10000))
      (∀ S : Finset (Fin 16), ({2, 3, 8, 13} : Finset (Fin 16)) ⊆ S →
        ∀ i ∈ ({2, 3, 8, 13} : Finset (Fin 16)),
          gsvdPred f bmsLb bmsUb st.cArc (1 / 500) S i = false) ∧
      (∀ x ∈ ({2, 3, 8, 13} : Finset (Fin 16)),
        ∀ U ⊆ ({2, 3, 8, 13} : Finset (Fin 16)) \ {x},
          rgdInteractsOn f bmsLb bmsUb st.cArc (1 / 500) x U = nvgSetInteracts bmsAdj x U)) :
    let out : CsgOutput 16 :=
      csgRun f bmsLb bmsUb (1 / 10000) (1 / 10000) (1 / 10000) (1 / 500)
    let gFormed : Fin out.groups.length → Finset (Fin 16) := fun idx ↦ out.groups[idx]
    out.s1 = bmsS1Star ∧ out.s2 = bmsS2Star ∧ out.s3 = bmsS3Star ∧
      out.groups = [({3, 8} : Finset (Fin 16)), {2, 13}] ∧
      saMetric bmsSepStar (out.s1 ∪ out.s2 ∪ out.s3) = 1 ∧
      naMatchedMetric bmsGroupStar gFormed = 1 ∧
      naGreedyMetric bmsGroupStar gFormed = 1 := by
  intro out gFormed
  let Q0 : Finset (Fin 16) := {2, 3, 8, 13}
  have hd12 : Disjoint bmsS1Star bmsS2Star := disjoint_s1_s2
  have hd13 : Disjoint bmsS1Star bmsS3Star := disjoint_s1_s3
  have hd10 : Disjoint bmsS1Star Q0 := disjoint_s1_q0
  have hd23 : Disjoint bmsS2Star bmsS3Star := disjoint_s2_s3
  have hd20 : Disjoint bmsS2Star Q0 := disjoint_s2_q0
  have hd30 : Disjoint bmsS3Star Q0 := disjoint_s3_q0
  have hBeta_s1 : ∀ i ∈ bmsS1Star, csgBeta1 f bmsLb bmsUb i = 0 := fun i hi ↦ by
    let R₁ : (Fin 16 → ℝ) → ℝ := fun x ↦ q2 x + q3 x + q0 x
    have hR₁ : DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R₁ :=
      ((dependsOnlyOn_compl_singleton_of_disjoint hd12 hi hq2Dep).add
        (dependsOnlyOn_compl_singleton_of_disjoint hd13 hi hq3Dep)).add
        (dependsOnlyOn_compl_singleton_of_disjoint hd10 hi hq0Dep)
    rw [additive_summand_csgBeta1_eq (f := f) (g := q1) (R := R₁)
      (fun x ↦ by dsimp [R₁]; rw [hf x]; ring) hR₁]
    exact hq1_s1 i hi
  have hBeta_s2 : ∀ i ∈ bmsS2Star,
      (1 / 10000 : ℝ) < csgBeta1 f bmsLb bmsUb i ∧ msvdBeta2 f bmsLb bmsUb i = 0 := fun i hi ↦ by
    let R₂ : (Fin 16 → ℝ) → ℝ := fun x ↦ q1 x + q3 x + q0 x
    have hR₂ : DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R₂ :=
      ((dependsOnlyOn_compl_singleton_of_disjoint hd12.symm hi hq1Dep).add
        (dependsOnlyOn_compl_singleton_of_disjoint hd23 hi hq3Dep)).add
        (dependsOnlyOn_compl_singleton_of_disjoint hd20 hi hq0Dep)
    rw [additive_summand_csgBeta1_eq (f := f) (g := q2) (R := R₂)
        (fun x ↦ by dsimp [R₂]; rw [hf x]; ring) hR₂,
      additive_summand_msvdBeta2_eq (f := f) (g := q2) (R := R₂)
        (fun x ↦ by dsimp [R₂]; rw [hf x]; ring) hR₂]
    exact hq2_s2 i hi
  have hBeta_s3 : ∀ i ∈ bmsS3Star,
      (1 / 10000 : ℝ) < csgBeta1 f bmsLb bmsUb i ∧
        (1 / 10000 : ℝ) < msvdBeta2 f bmsLb bmsUb i := fun i hi ↦ by
    let R₃ : (Fin 16 → ℝ) → ℝ := fun x ↦ q1 x + q2 x + q0 x
    have hR₃ : DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R₃ :=
      ((dependsOnlyOn_compl_singleton_of_disjoint hd13.symm hi hq1Dep).add
        (dependsOnlyOn_compl_singleton_of_disjoint hd23.symm hi hq2Dep)).add
        (dependsOnlyOn_compl_singleton_of_disjoint hd30 hi hq0Dep)
    rw [additive_summand_csgBeta1_eq (f := f) (g := q3) (R := R₃)
        (fun x ↦ by dsimp [R₃]; rw [hf x]; ring) hR₃,
      additive_summand_msvdBeta2_eq (f := f) (g := q3) (R := R₃)
        (fun x ↦ by dsimp [R₃]; rw [hf x]; ring) hR₃]
    exact ⟨(hq3_s3 i hi).1, (hq3_s3 i hi).2.1⟩
  have hBeta_q0 : ∀ i ∈ Q0,
      (1 / 10000 : ℝ) < csgBeta1 f bmsLb bmsUb i ∧
        (1 / 10000 : ℝ) < msvdBeta2 f bmsLb bmsUb i := fun i hi ↦ by
    let R₀ : (Fin 16 → ℝ) → ℝ := fun x ↦ q1 x + q2 x + q3 x
    have hR₀ : DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R₀ :=
      ((dependsOnlyOn_compl_singleton_of_disjoint hd10.symm hi hq1Dep).add
        (dependsOnlyOn_compl_singleton_of_disjoint hd20.symm hi hq2Dep)).add
        (dependsOnlyOn_compl_singleton_of_disjoint hd30.symm hi hq3Dep)
    rw [additive_summand_csgBeta1_eq (f := f) (g := q0) (R := R₀)
        (fun x ↦ by dsimp [R₀]; rw [hf x]; ring) hR₀,
      additive_summand_msvdBeta2_eq (f := f) (g := q0) (R := R₀)
        (fun x ↦ by dsimp [R₀]; rw [hf x]; ring) hR₀]
    exact hq0_s12 i (mem_q0_cases hi)
  let gss := csgGssMin f bmsLb bmsUb (1 / 10000)
  let st := csgBuildArchive f bmsLb bmsUb (1 / 10000) (1 / 10000) gss
  have hs1 : st.s1 = bmsS1Star := by
    ext i; simp only [st, mem_s1_csgBuildArchive_iff]; constructor
    · intro hi; by_contra hi1
      have hgt : (1 / 10000 : ℝ) < csgBeta1 f bmsLb bmsUb i := by
        rcases bms_quarter_cases i with h1 | h2 | h3 | h0
        · exact absurd h1 hi1
        · exact (hBeta_s2 i h2).1
        · exact (hBeta_s3 i h3).1
        · exact (hBeta_q0 i h0).1
      linarith
    · intro hi; rw [hBeta_s1 i hi]; norm_num
  have hs2 : st.s2 = bmsS2Star := by
    ext i; simp only [st, mem_s2_csgBuildArchive_iff]; constructor
    · rintro ⟨hn1, h2⟩; by_contra hi2
      rcases bms_quarter_cases i with h1 | h2' | h3 | h0
      · exact hn1 (by rw [hBeta_s1 i h1]; norm_num)
      · exact absurd h2' hi2
      · linarith [(hBeta_s3 i h3).2]
      · linarith [(hBeta_q0 i h0).2]
    · intro hi; refine ⟨?_, ?_⟩
      · linarith [(hBeta_s2 i hi).1]
      · rw [(hBeta_s2 i hi).2]; norm_num
  have hNotSep : ∀ k ∈ Q0, k ∉ st.s1 ∪ st.s2 := fun k hk ↦ by
    rw [hs1, hs2]; exact notMem_s1_s2_of_mem_q0 hk
  have hNotSepS3 : ∀ k ∈ bmsS3Star, k ∉ st.s1 ∪ st.s2 := fun k hk ↦ by
    rw [hs1, hs2]; exact notMem_s1_s2_of_mem_s3 hk
  let rem12 : Finset (Fin 16) := Finset.univ \ (st.s1 ∪ st.s2)
  have hrem12 : rem12 = bmsS3Star ∪ Q0 := by
    dsimp only [rem12]; rw [hs1, hs2]; exact univ_sdiff_s1_s2_eq
  have hQ0_sub : Q0 ⊆ rem12 := by rw [hrem12]; exact Finset.subset_union_right
  have hSpec := csgBuildArchive_cArc_spec f bmsLb bmsUb (1 / 10000) (1 / 10000) gss
    (fun _ ↦ by rw [bmsLb_apply, bmsUb_apply]; norm_num)
    fun i cv _ ↦ csgGssMin_mem_Icc f (by rw [bmsLb_apply, bmsUb_apply]; norm_num) _ cv
  have hgsvd_s3 : ∀ i ∈ bmsS3Star,
      gsvdPred f bmsLb bmsUb st.cArc (1 / 500) rem12 i = true := by
    intro i hi
    let R₃ : (Fin 16 → ℝ) → ℝ := fun x ↦ q1 x + q2 x + q0 x
    have hR₃ : DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R₃ :=
      ((dependsOnlyOn_compl_singleton_of_disjoint hd13.symm hi hq1Dep).add
        (dependsOnlyOn_compl_singleton_of_disjoint hd23.symm hi hq2Dep)).add
        (dependsOnlyOn_compl_singleton_of_disjoint hd30 hi hq0Dep)
    obtain ⟨cv_i, _, hcEq, _, _⟩ := hSpec.2.2.2 i (hNotSepS3 i hi)
    have hUniQ := (hq3_s3 i hi).2.2.1 cv_i
    have hUniF : GoldenSection.IsStrictlyUnimodalOn
        (-fun t ↦ f (coordReplace cv_i i t)) (bmsLb i) (bmsUb i) (bmsShift i) := by
      have hEq : (-fun t ↦ f (coordReplace cv_i i t)) =
          fun t ↦ (-fun t' ↦ q3 (coordReplace cv_i i t')) t - R₃ cv_i := by
        ext t; simp only [Pi.neg_apply, hf (coordReplace cv_i i t)]
        have hRc : R₃ (coordReplace cv_i i t) = R₃ cv_i :=
          dependsOnlyOn_iff.mp hR₃ fun j hj ↦ coordReplace_ne cv_i _ hj
        dsimp only [R₃] at hRc ⊢; linarith
      rw [hEq]
      refine ⟨hUniQ.1, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · have h := hUniQ.2.1 hx hy hxy; dsimp only at h ⊢; linarith
      · have h := hUniQ.2.2 hx hy hxy; dsimp only at h ⊢; linarith
    have hArc : |st.cArc i i - bmsShift i| ≤ 1 / 20000 := by
      have hB := abs_csgGssMin_sub_le_half (ε := 1 / 10000) (i := i)
        (by rw [bmsLb_apply, bmsUb_apply]; norm_num) (by norm_num) hUniF
      rw [show st.cArc i i = gss i cv_i by rw [hcEq, coordReplace_same]]
      linarith
    obtain ⟨hL, hR, hdl, hdr, _⟩ := (hq3_s3 i hi).2.2.2 st.cArc hArc rem12
    rw [gsvdPred_add_indep_eq_of_inBounds (f := f) (g := q3) (R := R₃)
      (fun x ↦ by dsimp [R₃]; rw [hf x]; ring) hR₃ hL hR hdl.ne' hdr.ne']
    exact decide_eq_true ⟨hdl, hdr⟩
  obtain ⟨hgsvd_q0, hRgd_agree⟩ := hq0_s34 hNotSep
  have hout1 : out.s1 = bmsS1Star := by dsimp only [out]; rw [csgRun_def]; exact hs1
  have hout2 : out.s2 = bmsS2Star := by dsimp only [out]; rw [csgRun_def]; exact hs2
  have hout3 : out.s3 = bmsS3Star := by
    dsimp only [out]; rw [csgRun_def]
    change rem12.filter (fun i ↦ gsvdPred f bmsLb bmsUb st.cArc (1 / 500) rem12 i) = bmsS3Star
    ext i; rw [Finset.mem_filter]; constructor
    · rintro ⟨hiRem, hTrue⟩
      rw [hrem12, Finset.mem_union] at hiRem
      rcases hiRem with hi3 | hi0
      · exact hi3
      · exfalso; rw [hgsvd_q0 rem12 hQ0_sub i hi0] at hTrue; contradiction
    · intro hi3
      exact ⟨hrem12 ▸ Finset.mem_union_left Q0 hi3, hgsvd_s3 i hi3⟩
  have houtG : out.groups = [({3, 8} : Finset (Fin 16)), {2, 13}] := by
    dsimp only [out]; rw [csgRun_def]
    have hV : rem12.filter (fun i ↦ !gsvdPred f bmsLb bmsUb st.cArc (1 / 500) rem12 i) = Q0 := by
      ext i; rw [Finset.mem_filter]; constructor
      · rintro ⟨hiRem, hNot⟩
        rw [hrem12, Finset.mem_union] at hiRem
        rcases hiRem with hi3 | hi0
        · exfalso; rw [hgsvd_s3 i hi3] at hNot; contradiction
        · exact hi0
      · intro hi0
        refine ⟨hQ0_sub hi0, ?_⟩
        rw [hgsvd_q0 rem12 hQ0_sub i hi0]; rfl
    have hSort : Q0.sort (· ≤ ·) = [2, 3, 8, 13] := by
      apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h1 h2)
        (Finset.pairwise_sort _ _) (by decide)
      exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).mpr
        fun x ↦ by simp [Q0]
    have hRgd_list : ∀ x ∈ ([2, 3, 8, 13] : List (Fin 16)).toFinset,
        ∀ U ⊆ ([2, 3, 8, 13] : List (Fin 16)).toFinset \ {x},
          rgdInteractsOn f bmsLb bmsUb st.cArc (1 / 500) x U = nvgSetInteracts bmsAdj x U :=
      fun x hx U hU ↦ hRgd_agree x (by simpa [Q0] using hx) U (by simpa [Q0] using hU)
    change nvgRunOnF f bmsLb bmsUb st.cArc (1 / 500)
      ((rem12.filter (fun i ↦ !gsvdPred f bmsLb bmsUb st.cArc (1 / 500) rem12 i)).sort
        (· ≤ ·)) = [({3, 8} : Finset (Fin 16)), {2, 13}]
    rw [hV, hSort, nvgRunOnF_eq_nvgRun_of_agree (vs := [2, 3, 8, 13]) (adj := bmsAdj)
      (by decide) hRgd_list, nvgRun_bmsAdj_exact]
  have hSep : out.s1 ∪ out.s2 ∪ out.s3 = bmsSepStar := by
    rw [hout1, hout2, hout3, bmsSepStar_def]
  have hsa : saMetric bmsSepStar (out.s1 ∪ out.s2 ∪ out.s3) = 1 := by
    rw [hSep]; exact saMetric_self bmsSepStar_nonempty
  have hlen : out.groups.length = 2 := by simp [houtG]
  let σ : Fin 2 ≃ Fin out.groups.length :=
    { toFun := fun i ↦ ⟨i.1, hlen.symm ▸ i.isLt⟩
      invFun := fun j ↦ ⟨j.1, hlen ▸ j.isLt⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun j ↦ Fin.ext rfl }
  have hna := naGreedyMetric_exact_recovery_equiv bmsGroupStar gFormed σ (by decide)
    bmsGroupStar_nonempty bmsGroupStar_pairwise_disjoint fun i ↦ by
      fin_cases i <;> simp [gFormed, bmsGroupStar_def, σ, houtG]
  exact ⟨hout1, hout2, hout3, houtG, hsa, hna.1, hna.2.2⟩

end BmsEndToEndDriver

/-! ### 2. End-to-End Accuracy Theorems for `bmsF12`, `bmsF13`, `bmsF14`, `bmsF15Shifted` -/

section BmsExactRecovery

private lemma q0RotSum_dependsOnlyOn :
    DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16)) q0RotSum :=
  dependsOnlyOn_iff.mpr fun x y hxy ↦ by
    simp only [q0RotSum_def]
    rw [hxy 3 (by decide), hxy 8 (by decide), hxy 13 (by decide), hxy 2 (by decide)]

private lemma q0SchwSum_dependsOnlyOn :
    DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16)) q0SchwSum :=
  dependsOnlyOn_iff.mpr fun x y hxy ↦ by
    simp only [q0SchwSum_def]
    rw [hxy 3 (by decide), hxy 8 (by decide), hxy 13 (by decide), hxy 2 (by decide)]

private lemma bmsSliceSet_q1_sub :
    bmsSliceSet bmsPerm 4 4 (by decide) ⊆ (bmsS1Star : Set (Fin 16)) :=
  fun i hi ↦ (mem_bmsSliceSet_quarter_iff i).1.mp hi

private lemma bmsSliceSet_q2_sub :
    bmsSliceSet bmsPerm 8 4 (by decide) ⊆ (bmsS2Star : Set (Fin 16)) :=
  fun i hi ↦ (mem_bmsSliceSet_quarter_iff i).2.1.mp hi

private lemma bmsSliceSet_q3_sub :
    bmsSliceSet bmsPerm 12 4 (by decide) ⊆ (bmsS3Star : Set (Fin 16)) :=
  fun i hi ↦ (mem_bmsSliceSet_quarter_iff i).2.2.1.mp hi

private lemma dependsOnlyOn_q123_compl_q0 {q1 q2 q3 : (Fin 16 → ℝ) → ℝ}
    (hq1 : DependsOnlyOn (bmsS1Star : Set (Fin 16)) q1)
    (hq2 : DependsOnlyOn (bmsS2Star : Set (Fin 16)) q2)
    (hq3 : DependsOnlyOn (bmsS3Star : Set (Fin 16)) q3) :
    DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16))ᶜ
      (fun x ↦ q1 x + q2 x + q3 x) := by
  have h1 : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16))ᶜ q1 :=
    hq1.mono fun _ hj h ↦ Finset.disjoint_left.mp disjoint_s1_q0 hj h
  have h2 : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16))ᶜ q2 :=
    hq2.mono fun _ hj h ↦ Finset.disjoint_left.mp disjoint_s2_q0 hj h
  have h3 : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16))ᶜ q3 :=
    hq3.mono fun _ hj h ↦ Finset.disjoint_left.mp disjoint_s3_q0 hj h
  exact (h1.add h2).add h3

private lemma csgRun_bms_quarter_of_slices
    {f q0 : (Fin 16 → ℝ) → ℝ} (F1 F2 F3 : (Fin 4 → ℝ) → ℝ)
    (hf : ∀ x, f x =
      F1 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 4 4 (by decide)) +
      F2 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 8 4 (by decide)) +
      F3 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 12 4 (by decide)) + q0 x)
    (hq0Dep : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16)) q0)
    (hq1_s1 : ∀ i ∈ bmsS1Star,
      csgBeta1 (fun x ↦ F1 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 4 4 (by decide)))
        bmsLb bmsUb i = 0)
    (hq2_s2 : ∀ i ∈ bmsS2Star,
      (1 / 10000 : ℝ) <
        csgBeta1 (fun x ↦ F2 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 8 4 (by decide)))
          bmsLb bmsUb i ∧
      msvdBeta2 (fun x ↦ F2 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 8 4 (by decide)))
        bmsLb bmsUb i = 0)
    (hq3_s3 : ∀ i ∈ bmsS3Star,
      let q3 := fun x ↦ F3 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 12 4 (by decide))
      (1 / 10000 : ℝ) < csgBeta1 q3 bmsLb bmsUb i ∧
      (1 / 10000 : ℝ) < msvdBeta2 q3 bmsLb bmsUb i ∧
      (∀ cv, GoldenSection.IsStrictlyUnimodalOn
        (-fun t ↦ q3 (coordReplace cv i t)) (bmsLb i) (bmsUb i) (bmsShift i)) ∧
      (∀ (cArc : Fin 16 → Fin 16 → ℝ), |cArc i i - bmsShift i| ≤ 1 / 20000 →
        ∀ S : Finset (Fin 16),
          let base := coordSplice ((S.erase i : Finset (Fin 16)) : Set (Fin 16)) (cArc i) bmsUb
          bmsLb i ≤ cArc i i - 1 / 500 ∧ cArc i i + 1 / 500 ≤ bmsUb i ∧
          0 < q3 (coordReplace base i (base i - 1 / 500)) - q3 base ∧
          0 < q3 (coordReplace base i (base i + 1 / 500)) - q3 base ∧
          gsvdPred q3 bmsLb bmsUb cArc (1 / 500) S i = true))
    (hq0_s12 : ∀ i : Fin 16, i = 3 ∨ i = 8 ∨ i = 13 ∨ i = 2 →
      (1 / 10000 : ℝ) < csgBeta1 q0 bmsLb bmsUb i ∧
        (1 / 10000 : ℝ) < msvdBeta2 q0 bmsLb bmsUb i)
    (hq0_s34 :
      (∀ x, f x =
        (F1 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 4 4 (by decide)) +
          F2 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 8 4 (by decide)) +
          F3 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 12 4 (by decide))) + q0 x) →
      DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16))ᶜ
        (fun x ↦ F1 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 4 4 (by decide)) +
          F2 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 8 4 (by decide)) +
          F3 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 12 4 (by decide))) →
      (∀ k ∈ ({2, 3, 8, 13} : Finset (Fin 16)),
        let st := csgBuildArchive f bmsLb bmsUb (1 / 10000) (1 / 10000)
          (csgGssMin f bmsLb bmsUb (1 / 10000))
        k ∉ st.s1 ∪ st.s2) →
      let st := csgBuildArchive f bmsLb bmsUb (1 / 10000) (1 / 10000)
        (csgGssMin f bmsLb bmsUb (1 / 10000))
      (∀ S : Finset (Fin 16), ({2, 3, 8, 13} : Finset (Fin 16)) ⊆ S →
        ∀ i ∈ ({2, 3, 8, 13} : Finset (Fin 16)),
          gsvdPred f bmsLb bmsUb st.cArc (1 / 500) S i = false) ∧
      (∀ x ∈ ({2, 3, 8, 13} : Finset (Fin 16)),
        ∀ U ⊆ ({2, 3, 8, 13} : Finset (Fin 16)) \ {x},
          rgdInteractsOn f bmsLb bmsUb st.cArc (1 / 500) x U = nvgSetInteracts bmsAdj x U)) :
    let out : CsgOutput 16 :=
      csgRun f bmsLb bmsUb (1 / 10000) (1 / 10000) (1 / 10000) (1 / 500)
    let gFormed : Fin out.groups.length → Finset (Fin 16) := fun idx ↦ out.groups[idx]
    out.s1 = bmsS1Star ∧ out.s2 = bmsS2Star ∧ out.s3 = bmsS3Star ∧
      out.groups = [({3, 8} : Finset (Fin 16)), {2, 13}] ∧
      saMetric bmsSepStar (out.s1 ∪ out.s2 ∪ out.s3) = 1 ∧
      naMatchedMetric bmsGroupStar gFormed = 1 ∧
      naGreedyMetric bmsGroupStar gFormed = 1 := by
  let q1 : (Fin 16 → ℝ) → ℝ :=
    fun x ↦ F1 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 4 4 (by decide))
  let q2 : (Fin 16 → ℝ) → ℝ :=
    fun x ↦ F2 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 8 4 (by decide))
  let q3 : (Fin 16 → ℝ) → ℝ :=
    fun x ↦ F3 (vecSlice (shiftedPermVec bmsPerm bmsShift x) 12 4 (by decide))
  have hq1Dep : DependsOnlyOn (bmsS1Star : Set (Fin 16)) q1 :=
    ((dependsOnlyOn_vecSlice_shiftedPerm bmsPerm bmsShift 4 4 (by decide)).comp F1).mono
      bmsSliceSet_q1_sub
  have hq2Dep : DependsOnlyOn (bmsS2Star : Set (Fin 16)) q2 :=
    ((dependsOnlyOn_vecSlice_shiftedPerm bmsPerm bmsShift 8 4 (by decide)).comp F2).mono
      bmsSliceSet_q2_sub
  have hq3Dep : DependsOnlyOn (bmsS3Star : Set (Fin 16)) q3 :=
    ((dependsOnlyOn_vecSlice_shiftedPerm bmsPerm bmsShift 12 4 (by decide)).comp F3).mono
      bmsSliceSet_q3_sub
  have hR_q0 := dependsOnlyOn_q123_compl_q0 hq1Dep hq2Dep hq3Dep
  exact csgRun_bms_quarter_accuracy hf hq1Dep hq2Dep hq3Dep hq0Dep
    hq1_s1 hq2_s2 hq3_s3 hq0_s12 (hq0_s34 hf hR_q0)

/-- End-to-end Stage 1–4 `csgRun` exact recovery on 16-D `bmsF12 2 bmsPerm bmsRot bmsShift` over
`bmsBox = [1, 39/32]¹⁶`: recovers `s1 = bmsS1Star`, `s2 = bmsS2Star`, `s3 = bmsS3Star`, and
`groups = [{3, 8}, {2, 13}]` (`saMetric = 1`, `naMatchedMetric = 1`, `naGreedyMetric = 1`). -/
theorem csgRun_bmsF12_accuracy :
    ∀ out : CsgOutput 16,
      out = csgRun (bmsF12 2 bmsPerm bmsRot bmsShift) bmsLb bmsUb
        (1 / 10000) (1 / 10000) (1 / 10000) (1 / 500) →
      out.s1 = bmsS1Star ∧ out.s2 = bmsS2Star ∧ out.s3 = bmsS3Star ∧
        out.groups = [({3, 8} : Finset (Fin 16)), {2, 13}] ∧
        saMetric bmsSepStar (out.s1 ∪ out.s2 ∪ out.s3) = 1 ∧
        naMatchedMetric bmsGroupStar (fun idx : Fin out.groups.length ↦ out.groups[idx]) = 1 ∧
        naGreedyMetric bmsGroupStar (fun idx : Fin out.groups.length ↦ out.groups[idx]) = 1 := by
  rintro out rfl
  exact csgRun_bms_quarter_of_slices basisRastrigin basisProdSq basisLogAbs
    (fun x ↦ by rw [bmsF12_apply, q0RotSum_eq_sum x]) q0RotSum_dependsOnlyOn
    (fun i hi ↦ by
      simpa only [basisRastrigin_def] using bmsQ1_stage1_zero (term := rastriginTerm) hi)
    bmsQ2_prodSq_stage12 bmsQ3_logAbs_stage123 (fun i hi ↦ (bmsQ0_rotRast_stage12 i hi).1)
    fun hf hR hNotSep ↦ bmsQ0_rotRast_stage34 hf hR (fun _ _ _ _ h ↦ h) hNotSep

/-- End-to-end Stage 1–4 `csgRun` exact recovery on 16-D `bmsF13 2 bmsPerm bmsShift` over
`bmsBox = [1, 39/32]¹⁶`: recovers `s1 = bmsS1Star`, `s2 = bmsS2Star`, `s3 = bmsS3Star`, and
`groups = [{3, 8}, {2, 13}]` (`saMetric = 1`, `naMatchedMetric = 1`, `naGreedyMetric = 1`). -/
theorem csgRun_bmsF13_accuracy :
    ∀ out : CsgOutput 16,
      out = csgRun (bmsF13 2 bmsPerm bmsShift) bmsLb bmsUb
        (1 / 10000) (1 / 10000) (1 / 10000) (1 / 500) →
      out.s1 = bmsS1Star ∧ out.s2 = bmsS2Star ∧ out.s3 = bmsS3Star ∧
        out.groups = [({3, 8} : Finset (Fin 16)), {2, 13}] ∧
        saMetric bmsSepStar (out.s1 ∪ out.s2 ∪ out.s3) = 1 ∧
        naMatchedMetric bmsGroupStar (fun idx : Fin out.groups.length ↦ out.groups[idx]) = 1 ∧
        naGreedyMetric bmsGroupStar (fun idx : Fin out.groups.length ↦ out.groups[idx]) = 1 := by
  rintro out rfl
  exact csgRun_bms_quarter_of_slices basisRastrigin basisProdSq basisLogAbs
    (fun x ↦ by rw [bmsF13_apply, q0SchwSum_eq_sum x]) q0SchwSum_dependsOnlyOn
    (fun i hi ↦ by
      simpa only [basisRastrigin_def] using bmsQ1_stage1_zero (term := rastriginTerm) hi)
    bmsQ2_prodSq_stage12 bmsQ3_logAbs_stage123 (fun i hi ↦ (bmsQ0_schw_stage12 i hi).1)
    fun hf hR hNotSep ↦ bmsQ0_schw_stage34 hf hR (fun _ _ _ _ h ↦ h) hNotSep

/-- End-to-end Stage 1–4 `csgRun` exact recovery on 16-D `bmsF14 2 bmsPerm bmsRot bmsShift` over
`bmsBox = [1, 39/32]¹⁶`: recovers `s1 = bmsS1Star`, `s2 = bmsS2Star`, `s3 = bmsS3Star`, and
`groups = [{3, 8}, {2, 13}]` (`saMetric = 1`, `naMatchedMetric = 1`, `naGreedyMetric = 1`). -/
theorem csgRun_bmsF14_accuracy :
    ∀ out : CsgOutput 16,
      out = csgRun (bmsF14 2 bmsPerm bmsRot bmsShift) bmsLb bmsUb
        (1 / 10000) (1 / 10000) (1 / 10000) (1 / 500) →
      out.s1 = bmsS1Star ∧ out.s2 = bmsS2Star ∧ out.s3 = bmsS3Star ∧
        out.groups = [({3, 8} : Finset (Fin 16)), {2, 13}] ∧
        saMetric bmsSepStar (out.s1 ∪ out.s2 ∪ out.s3) = 1 ∧
        naMatchedMetric bmsGroupStar (fun idx : Fin out.groups.length ↦ out.groups[idx]) = 1 ∧
        naGreedyMetric bmsGroupStar (fun idx : Fin out.groups.length ↦ out.groups[idx]) = 1 := by
  rintro out rfl
  have hq0Dep : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16)) q0RotSqrt := by
    rw [show q0RotSqrt = Real.sqrt ∘ q0RotSum from funext q0RotSqrt_def]
    exact q0RotSum_dependsOnlyOn.comp Real.sqrt
  exact csgRun_bms_quarter_of_slices basisSphere basisProdRastrigin basisCone
    (fun x ↦ by rw [bmsF14_apply, q0RotSum_eq_sum x, q0RotSqrt_def]) hq0Dep
    (fun i hi ↦ by
      simpa only [basisSphere_def] using bmsQ1_stage1_zero (term := fun t ↦ t ^ 2) hi)
    bmsQ2_prodRast_stage12 bmsQ3_cone_stage123 (fun i hi ↦ (bmsQ0_rotRast_stage12 i hi).2)
    fun hf hR hNotSep ↦ bmsQ0_rotRast_stage34 (fun x ↦ by rw [hf x, q0RotSqrt_def])
      hR Real.strictMonoOn_sqrt hNotSep

/-- End-to-end Stage 1–4 `csgRun` exact recovery on 16-D `bmsF15Shifted 2 bmsPerm bmsShift` over
`bmsBox = [1, 39/32]¹⁶`: recovers `s1 = bmsS1Star`, `s2 = bmsS2Star`, `s3 = bmsS3Star`, and
`groups = [{3, 8}, {2, 13}]` (`saMetric = 1`, `naMatchedMetric = 1`, `naGreedyMetric = 1`). -/
theorem csgRun_bmsF15Shifted_accuracy :
    ∀ out : CsgOutput 16,
      out = csgRun (bmsF15Shifted 2 bmsPerm bmsShift) bmsLb bmsUb
        (1 / 10000) (1 / 10000) (1 / 10000) (1 / 500) →
      out.s1 = bmsS1Star ∧ out.s2 = bmsS2Star ∧ out.s3 = bmsS3Star ∧
        out.groups = [({3, 8} : Finset (Fin 16)), {2, 13}] ∧
        saMetric bmsSepStar (out.s1 ∪ out.s2 ∪ out.s3) = 1 ∧
        naMatchedMetric bmsGroupStar (fun idx : Fin out.groups.length ↦ out.groups[idx]) = 1 ∧
        naGreedyMetric bmsGroupStar (fun idx : Fin out.groups.length ↦ out.groups[idx]) = 1 := by
  rintro out rfl
  have hq0Dep : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16)) q0SchwLog := by
    rw [show q0SchwLog = (fun t ↦ Real.log (1 + t)) ∘ q0SchwSum from funext q0SchwLog_def]
    exact q0SchwSum_dependsOnlyOn.comp (fun t ↦ Real.log (1 + t))
  exact csgRun_bms_quarter_of_slices basisRastrigin basisProdSq basisLogAbs
    (fun x ↦ by rw [bmsF15Shifted_apply, q0SchwSum_eq_sum x, q0SchwLog_def]) hq0Dep
    (fun i hi ↦ by
      simpa only [basisRastrigin_def] using bmsQ1_stage1_zero (term := rastriginTerm) hi)
    bmsQ2_prodSq_stage12 bmsQ3_logAbs_stage123 (fun i hi ↦ (bmsQ0_schw_stage12 i hi).2)
    fun hf hR hNotSep ↦ bmsQ0_schw_stage34 (fun x ↦ by rw [hf x, q0SchwLog_def])
      hR strictMonoOn_log_one_add hNotSep

end BmsExactRecovery

end Papers.arxiv_2403_01192
