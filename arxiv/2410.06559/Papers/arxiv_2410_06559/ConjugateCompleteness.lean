module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, "The pseudometric
   topology induced by upper asymptotic density", arXiv:2410.06559 (v1),
   https://arxiv.org/abs/2410.06559v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06559.SetFunctions

import PaperLib.Order.BooleanAlgebra.Quotient
import PaperLib.Order.BooleanAlgebra.StoneDuality
import Mathlib.MeasureTheory.OuterMeasure.OfFunction

/-!
# Completeness Characterization for Conjugate Set-Function Subspaces

Formalization of the directed finite-union and finite-intersection net characterizations of metric
completeness for subspaces of a symmetric-difference pseudometric space `SymmDiffSpace ℱ μUpper` on
which a conjugate set-function pair `(μUpper, μLower)` agrees, from Section 3 of Jonathan M. Keith,
*The pseudometric topology induced by upper asymptotic density* (`arXiv:2410.06559`):

1. **Stone outer-measure extension and isometric embedding**:
   Given a subadditive `[0, 1]`-valued set function `μUpper` on a field
   `ℱ : BooleanSubalgebra (Set X)`, we extend `μUpper` along Stone's clopen representation
   `StoneSpectrum.basicSet` to a countably subadditive set function on
   `⊤ : BooleanSubalgebra (Set (StoneSpectrum ℱ))` via
   `OuterMeasure.ofFunction` and compact basic-set finite subcovers, obtaining an isometric
   join-preserving embedding of `SymmDiffSpace ℱ μUpper` into the complete power-set
   symmetric-difference space on `StoneSpectrum ℱ`.
2. **Finite-join net characterization of completeness**:
   `MeasureTheory.SymmDiffSpace.completeSpace_iff_tendsto_finsetSup_Icc` (and its field-subset
   companion `MeasureTheory.SymmDiffSpace.completeSpace_image_ofField_iff_tendsto_finsetSup_Icc`)
   proves that for a conjugate pair `(μUpper, μLower)` agreeing on `ℰ`, `CompleteSpace ℰ` holds if
   and only if every sequence `(A_i)` in `ℰ` whose finite-join nets `μUpper(⋁_{k=i}^j A_k)` and
   `μLower(⋁_{k=i}^j A_k)` converge to a common limit `L` has `(⋁_{k=i}^j A_k)` converging to some
   `A ∈ ℰ` with `μUpper A = L`.
3. **Finite-meet dual characterization**:
   `MeasureTheory.SymmDiffSpace.completeSpace_iff_tendsto_finsetInf_Icc` (and
   `MeasureTheory.SymmDiffSpace.completeSpace_image_ofField_iff_tendsto_finsetInf_Icc`) establishes
   the dual characterization in terms of bounded intersections `⋀_{k=i}^j A_k` via complementation
   duality `SymmDiffSpace.complIsometryEquiv`.

## Main declarations

- `MeasureTheory.SymmDiffSpace.completeSpace_iff_tendsto_finsetSup_Icc`
- `MeasureTheory.SymmDiffSpace.completeSpace_image_ofField_iff_tendsto_finsetSup_Icc`
- `MeasureTheory.SymmDiffSpace.completeSpace_iff_tendsto_finsetInf_Icc`
- `MeasureTheory.SymmDiffSpace.completeSpace_image_ofField_iff_tendsto_finsetInf_Icc`

## Source correspondence

`Keith_2024.tex`:
- `\label{complete_limsup_liminf}` (lines 292–303 and proof lines 349–413):
  `MeasureTheory.SymmDiffSpace.completeSpace_iff_tendsto_finsetSup_Icc`,
  `MeasureTheory.SymmDiffSpace.completeSpace_image_ofField_iff_tendsto_finsetSup_Icc`.
- Intersection dual of `\label{complete_limsup_liminf}` (line 416):
  `MeasureTheory.SymmDiffSpace.completeSpace_iff_tendsto_finsetInf_Icc`,
  `MeasureTheory.SymmDiffSpace.completeSpace_image_ofField_iff_tendsto_finsetInf_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ENNReal symmDiff Topology

namespace MeasureTheory

namespace SymmDiffSpace

/-! ### Private lattice, geometric-sum, and Stone outer-measure helpers -/

section Helpers

private lemma finsetSup_symmDiff_le {ι B : Type*} [BooleanAlgebra B] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → B) (b : B) :
    (s.sup f) ∆ b ≤ s.sup (fun k ↦ f k ∆ b) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat _ ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact (BooleanAlgebra.sup_symmDiff_le_symmDiff_sup_symmDiff (f a) (t.sup f) b).trans
      (sup_le_sup_left ih _)

private lemma dist_finsetSup_Icc_le_sum {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    {μ : ℱ → ℝ} [IsSubadditiveSetFun ℱ μ]
    (g : ℕ → SymmDiffSpace ℱ μ) (B : SymmDiffSpace ℱ μ) {i j : ℕ} (hij : i ≤ j) :
    dist ((Finset.Icc i j).sup g) B ≤ ∑ k ∈ Finset.Icc i j, dist (g k) B := by
  rw [dist_eq, toField_finsetSup]
  have hle : ((Finset.Icc i j).sup (fun k ↦ (g k).toField)) ∆ B.toField ≤
      (Finset.Icc i j).sup (fun k ↦ (g k).toField ∆ B.toField) :=
    finsetSup_symmDiff_le (Finset.nonempty_Icc.mpr hij) (fun k ↦ (g k).toField) B.toField
  exact (IsSubadditiveSetFun.mono hle).trans
    (IsSubadditiveSetFun.map_finsetSup_le (Finset.Icc i j) (fun k ↦ (g k).toField ∆ B.toField))

private lemma sum_Icc_half_pow_eq {i j : ℕ} (hij : i ≤ j) :
    (∑ k ∈ Finset.Icc i j, (1 / 2 : ℝ) ^ k) = 2 * (1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ j := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    ring
  | succ m him ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le him), ih, pow_succ]
    ring

private lemma sum_Icc_half_pow_le {i j : ℕ} (hij : i ≤ j) :
    (∑ k ∈ Finset.Icc i j, (1 / 2 : ℝ) ^ k) ≤ 2 * (1 / 2 : ℝ) ^ i := by
  rw [sum_Icc_half_pow_eq hij]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
  linarith

private lemma tendsto_fst_orderedNatPair_atTop :
    Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦ p.1.1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨⟨(N, N), le_rfl⟩, fun _ hp ↦ hp.1⟩

private lemma basicSet_symmDiff {B : Type*} [BooleanAlgebra B] (a b : B) :
    StoneSpectrum.basicSet (a ∆ b) = StoneSpectrum.basicSet a ∆ StoneSpectrum.basicSet b := by
  rw [symmDiff_def, symmDiff_def, StoneSpectrum.basicSet_sup, StoneSpectrum.basicSet_sdiff,
    StoneSpectrum.basicSet_sdiff]

private noncomputable def stonePreMeasure {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) (U : Set (StoneSpectrum ℱ)) : ℝ≥0∞ := by
  classical
  exact if h : ∃ a : ℱ, U = StoneSpectrum.basicSet a then ENNReal.ofReal (μUpper h.choose) else ⊤

private lemma stonePreMeasure_basicSet {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) (a : ℱ) :
    stonePreMeasure μUpper (StoneSpectrum.basicSet a) = ENNReal.ofReal (μUpper a) := by
  classical
  have hex : ∃ b : ℱ, StoneSpectrum.basicSet a = StoneSpectrum.basicSet b := ⟨a, rfl⟩
  simp only [stonePreMeasure, hex, ↓reduceDIte]
  have hchoose : hex.choose = a := StoneSpectrum.basicSet_injective hex.choose_spec.symm
  rw [hchoose]

private lemma stonePreMeasure_of_not_exists {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) {U : Set (StoneSpectrum ℱ)} (h : ¬ ∃ a : ℱ, U = StoneSpectrum.basicSet a) :
    stonePreMeasure μUpper U = ⊤ := by
  classical
  simp only [stonePreMeasure, h, ↓reduceDIte]

private lemma stonePreMeasure_empty {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper] :
    stonePreMeasure μUpper (∅ : Set (StoneSpectrum ℱ)) = 0 := by
  rw [← StoneSpectrum.basicSet_bot, stonePreMeasure_basicSet,
    IsSubadditiveSetFun.map_bot_eq μUpper, ENNReal.ofReal_zero]

private noncomputable def stoneOuterMeasure {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper] : OuterMeasure (StoneSpectrum ℱ) :=
  OuterMeasure.ofFunction (stonePreMeasure μUpper) (stonePreMeasure_empty μUpper)

private lemma stoneOuterMeasure_basicSet {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper] (a : ℱ) :
    stoneOuterMeasure μUpper (StoneSpectrum.basicSet a) = ENNReal.ofReal (μUpper a) := by
  refine le_antisymm ?_ ?_
  · exact (OuterMeasure.ofFunction_le (StoneSpectrum.basicSet a)).trans_eq
      (stonePreMeasure_basicSet μUpper a)
  · rw [stoneOuterMeasure, OuterMeasure.ofFunction_apply]
    refine le_iInf fun t ↦ le_iInf fun hcov ↦ ?_
    classical
    by_cases hall : ∀ i, ∃ b : ℱ, t i = StoneSpectrum.basicSet b
    · choose b hb using hall
      have hcov' : StoneSpectrum.basicSet a ⊆ ⋃ i, StoneSpectrum.basicSet (b i) := by
        simpa [← hb] using hcov
      obtain ⟨F, hF⟩ := (StoneSpectrum.isClosed_basicSet a).isCompact.elim_finite_subcover
        (fun i ↦ StoneSpectrum.basicSet (b i)) (fun i ↦ StoneSpectrum.isOpen_basicSet (b i)) hcov'
      rw [← StoneSpectrum.basicSet_finsetSup F b, StoneSpectrum.basicSet_subset_iff] at hF
      have hle_real : μUpper a ≤ ∑ i ∈ F, μUpper (b i) :=
        (IsSubadditiveSetFun.mono hF).trans (IsSubadditiveSetFun.map_finsetSup_le F b)
      calc
        ENNReal.ofReal (μUpper a) ≤ ENNReal.ofReal (∑ i ∈ F, μUpper (b i)) :=
          ENNReal.ofReal_le_ofReal hle_real
        _ = ∑ i ∈ F, ENNReal.ofReal (μUpper (b i)) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ IsSubadditiveSetFun.nonneg (b i)
        _ = ∑ i ∈ F, stonePreMeasure μUpper (t i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hb i, stonePreMeasure_basicSet]
        _ ≤ ∑' i, stonePreMeasure μUpper (t i) := sum_le_tsum F
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      have htop : stonePreMeasure μUpper (t i) = ⊤ := stonePreMeasure_of_not_exists μUpper hi
      exact le_top.trans (htop ▸ le_tsum (fun n ↦ stonePreMeasure μUpper (t n)) i)

private lemma stoneOuterMeasure_le_one {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper] (U : Set (StoneSpectrum ℱ)) :
    stoneOuterMeasure μUpper U ≤ 1 := by
  calc
    stoneOuterMeasure μUpper U ≤ stoneOuterMeasure μUpper Set.univ :=
      (stoneOuterMeasure μUpper).mono (Set.subset_univ U)
    _ = ENNReal.ofReal (μUpper ⊤) := by
      rw [← StoneSpectrum.basicSet_top, stoneOuterMeasure_basicSet]
    _ ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal (IsSubadditiveSetFun.le_one (⊤ : ℱ))

private lemma stoneOuterMeasure_ne_top {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper] (U : Set (StoneSpectrum ℱ)) :
    stoneOuterMeasure μUpper U ≠ ⊤ :=
  ne_of_lt ((stoneOuterMeasure_le_one μUpper U).trans_lt ENNReal.one_lt_top)

private noncomputable def stoneUpperSetFun {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper]
    (U : (⊤ : BooleanSubalgebra (Set (StoneSpectrum ℱ)))) : ℝ :=
  (stoneOuterMeasure μUpper (U : Set (StoneSpectrum ℱ))).toReal

private lemma ofReal_stoneUpperSetFun {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper]
    (U : (⊤ : BooleanSubalgebra (Set (StoneSpectrum ℱ)))) :
    ENNReal.ofReal (stoneUpperSetFun μUpper U) =
      stoneOuterMeasure μUpper (U : Set (StoneSpectrum ℱ)) :=
  ENNReal.ofReal_toReal (stoneOuterMeasure_ne_top μUpper U.1)

private lemma stoneUpperSetFun_basicSet {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper] (a : ℱ) :
    stoneUpperSetFun μUpper ⟨StoneSpectrum.basicSet a, trivial⟩ = μUpper a := by
  change (stoneOuterMeasure μUpper (StoneSpectrum.basicSet a)).toReal = μUpper a
  rw [stoneOuterMeasure_basicSet, ENNReal.toReal_ofReal (IsSubadditiveSetFun.nonneg a)]

private instance instIsCountablySubadditiveStoneUpperSetFun
    {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper] :
    IsCountablySubadditiveSetFun (⊤ : BooleanSubalgebra (Set (StoneSpectrum ℱ)))
      (stoneUpperSetFun μUpper) where
  map_bot := by
    change (stoneOuterMeasure μUpper ∅).toReal = 0
    simp
  mem_Icc U := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using stoneOuterMeasure_le_one μUpper U.1)
  le_tsum_of_indicator_le U seq hind := by
    have hsub : (U : Set (StoneSpectrum ℱ)) ⊆ ⋃ k, (seq k : Set (StoneSpectrum ℱ)) :=
      indicator_one_le_tsum_iff.mp hind
    rw [ofReal_stoneUpperSetFun]
    simp_rw [ofReal_stoneUpperSetFun]
    exact (measure_mono hsub).trans (measure_iUnion_le _)

private noncomputable def stoneEmbed {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper] (A : SymmDiffSpace ℱ μUpper) :
    SymmDiffSpace (⊤ : BooleanSubalgebra (Set (StoneSpectrum ℱ))) (stoneUpperSetFun μUpper) :=
  ofField ⟨StoneSpectrum.basicSet A.toField, trivial⟩

private lemma stoneEmbed_dist {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    {μUpper : ℱ → ℝ} [IsSubadditiveSetFun ℱ μUpper]
    (A B : SymmDiffSpace ℱ μUpper) :
    dist (stoneEmbed μUpper A) (stoneEmbed μUpper B) = dist A B := by
  rw [stoneEmbed, stoneEmbed, dist_ofField, dist_eq]
  have hsd : (⟨StoneSpectrum.basicSet A.toField, trivial⟩ :
      (⊤ : BooleanSubalgebra (Set (StoneSpectrum ℱ)))) ∆
      ⟨StoneSpectrum.basicSet B.toField, trivial⟩ =
      ⟨StoneSpectrum.basicSet (A.toField ∆ B.toField), trivial⟩ :=
    Subtype.ext (basicSet_symmDiff A.toField B.toField).symm
  rw [hsd, stoneUpperSetFun_basicSet]

private lemma stoneEmbed_finsetSup {ι X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (μUpper : ℱ → ℝ) [IsSubadditiveSetFun ℱ μUpper]
    (s : Finset ι) (f : ι → SymmDiffSpace ℱ μUpper) :
    stoneEmbed μUpper (s.sup f) = s.sup (fun k ↦ stoneEmbed μUpper (f k)) := by
  apply SymmDiffSpace.ext
  apply Subtype.ext
  change StoneSpectrum.basicSet ((s.sup f).toField) =
    (((s.sup (fun k ↦ stoneEmbed μUpper (f k))).toField :
      (⊤ : BooleanSubalgebra (Set (StoneSpectrum ℱ)))) : Set (StoneSpectrum ℱ))
  rw [toField_finsetSup, StoneSpectrum.basicSet_finsetSup, toField_finsetSup,
    val_finsetSup_booleanSubalgebra, Finset.sup_set_eq_biUnion]
  rfl

private lemma completeSpace_imp_tendsto_finsetSup_Icc
    {X : Type*} {ℱ : BooleanSubalgebra (Set X)} {μUpper μLower : ℱ → ℝ}
    [IsConjugateSetFunPair ℱ μUpper μLower]
    {ℰ : Set (SymmDiffSpace ℱ μUpper)}
    (hcomp : CompleteSpace ℰ)
    (seq : ℕ → SymmDiffSpace ℱ μUpper) (hseq : ∀ i, seq i ∈ ℰ) (L : ℝ)
    (hU : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
      μUpper (((Finset.Icc p.1.1 p.1.2).sup seq).toField)) atTop (𝓝 L))
    (hL : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
      μLower (((Finset.Icc p.1.1 p.1.2).sup seq).toField)) atTop (𝓝 L)) :
    ∃ A ∈ ℰ,
      Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        (Finset.Icc p.1.1 p.1.2).sup seq) atTop (𝓝 A) ∧
      μUpper A.toField = L := by
  let B : {p : ℕ × ℕ // p.1 ≤ p.2} → SymmDiffSpace ℱ μUpper :=
    fun p ↦ (Finset.Icc p.1.1 p.1.2).sup seq
  have hCauchyB : CauchySeq B := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨p₁, hp₁⟩ := Metric.tendsto_atTop.mp hU (ε / 4) hε4
    obtain ⟨p₂, hp₂⟩ := Metric.tendsto_atTop.mp hL (ε / 4) hε4
    let p₀ := p₁ ⊔ p₂
    let N := p₀.1.2
    let pN : {p : ℕ × ℕ // p.1 ≤ p.2} := ⟨(N, N), le_rfl⟩
    have hp₀N : p₀ ≤ pN := ⟨p₀.2, le_rfl⟩
    refine ⟨pN, fun p hp q hq ↦ ?_⟩
    rcases p with ⟨⟨i, j⟩, hij⟩
    rcases q with ⟨⟨k, l⟩, hkl⟩
    let r : {p : ℕ × ℕ // p.1 ≤ p.2} :=
      ⟨(min i k, max j l), (min_le_left i k).trans (hij.trans (le_max_left j l))⟩
    have hpNr : pN ≤ r := ⟨le_min hp.1 hq.1, hp.2.trans (le_max_left j l)⟩
    have hUr : |μUpper (B r).toField - L| < ε / 4 := by
      simpa only [Real.dist_eq] using hp₁ r ((le_sup_left.trans hp₀N).trans hpNr)
    have hLp : |μLower (B ⟨(i, j), hij⟩).toField - L| < ε / 4 := by
      simpa only [Real.dist_eq] using hp₂ ⟨(i, j), hij⟩ ((le_sup_right.trans hp₀N).trans hp)
    have hLq : |μLower (B ⟨(k, l), hkl⟩).toField - L| < ε / 4 := by
      simpa only [Real.dist_eq] using hp₂ ⟨(k, l), hkl⟩ ((le_sup_right.trans hp₀N).trans hq)
    have hBpr : (B ⟨(i, j), hij⟩).toField ≤ (B r).toField :=
      toField_le_toField.mpr (Finset.sup_mono (Finset.Icc_subset_Icc (min_le_left i k)
        (le_max_left j l)))
    have hBqr : (B ⟨(k, l), hkl⟩).toField ≤ (B r).toField :=
      toField_le_toField.mpr (Finset.sup_mono (Finset.Icc_subset_Icc (min_le_right i k)
        (le_max_right j l)))
    have hdpr : dist (B ⟨(i, j), hij⟩) (B r) ≤
        μUpper (B r).toField - μLower (B ⟨(i, j), hij⟩).toField := by
      rw [dist_eq, symmDiff_of_le hBpr]
      exact IsCoSuperadditiveSetFun.map_sdiff_le hBpr
    have hdrq : dist (B r) (B ⟨(k, l), hkl⟩) ≤
        μUpper (B r).toField - μLower (B ⟨(k, l), hkl⟩).toField := by
      rw [dist_comm, dist_eq, symmDiff_of_le hBqr]
      exact IsCoSuperadditiveSetFun.map_sdiff_le hBqr
    have htri := dist_triangle (B ⟨(i, j), hij⟩) (B r) (B ⟨(k, l), hkl⟩)
    linarith [abs_lt.mp hUr, abs_lt.mp hLp, abs_lt.mp hLq]
  have hdiag_eq : B ∘ (fun i : ℕ ↦ (⟨(i, i), le_rfl⟩ : {p : ℕ × ℕ // p.1 ≤ p.2})) = seq := by
    ext i
    simp [B]
  have hCauchySeq : CauchySeq seq := by
    rw [← hdiag_eq]
    exact hCauchyB.comp_tendsto tendsto_diag_orderedNatPair_atTop
  obtain ⟨A, hAℰ, hTendstoSeq⟩ :=
    cauchySeq_tendsto_of_isComplete (completeSpace_coe_iff_isComplete.mp hcomp) hseq hCauchySeq
  have hTendstoB : Tendsto B atTop (𝓝 A) :=
    tendsto_nhds_of_cauchySeq_of_subseq hCauchyB tendsto_diag_orderedNatPair_atTop
      (hdiag_eq.symm ▸ hTendstoSeq)
  have hA_lim : μUpper A.toField = L :=
    tendsto_nhds_unique (continuous_upper.continuousAt.tendsto.comp hTendstoB) hU
  exact ⟨A, hAℰ, hTendstoB, hA_lim⟩

private lemma completeSpace_of_tendsto_finsetSup_Icc
    {X : Type*} {ℱ : BooleanSubalgebra (Set X)} {μUpper μLower : ℱ → ℝ}
    [IsConjugateSetFunPair ℱ μUpper μLower]
    {ℰ : Set (SymmDiffSpace ℱ μUpper)}
    (hagree : ∀ A ∈ ℰ, μUpper A.toField = μLower A.toField)
    (hcond : ∀ (seq : ℕ → SymmDiffSpace ℱ μUpper), (∀ i, seq i ∈ ℰ) → ∀ L : ℝ,
      Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        μUpper (((Finset.Icc p.1.1 p.1.2).sup seq).toField)) atTop (𝓝 L) →
      Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        μLower (((Finset.Icc p.1.1 p.1.2).sup seq).toField)) atTop (𝓝 L) →
      ∃ A ∈ ℰ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          (Finset.Icc p.1.1 p.1.2).sup seq) atTop (𝓝 A) ∧
        μUpper A.toField = L) :
    CompleteSpace ℰ := by
  let μHatUpper := stoneUpperSetFun μUpper
  let Y := SymmDiffSpace (⊤ : BooleanSubalgebra (Set (StoneSpectrum ℱ))) μHatUpper
  let φ : SymmDiffSpace ℱ μUpper → Y := stoneEmbed μUpper
  let Cbar : Set Y := closure (Set.range φ)
  have hCbar_complete : CompleteSpace Cbar := isClosed_closure.isComplete.completeSpace_coe
  let e : SymmDiffSpace ℱ μUpper → Cbar := fun A ↦ ⟨φ A, subset_closure ⟨A, rfl⟩⟩
  have he_isom : Isometry e :=
    Isometry.of_dist_eq fun A B ↦ stoneEmbed_dist A B
  have he_uind : IsUniformInducing e := he_isom.isUniformInducing
  have he_dense : DenseRange e := by
    intro y
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨A, hA⟩ := Metric.mem_closure_range_iff.mp y.2 ε hε
    exact ⟨A, hA⟩
  have hf_unif : UniformContinuous (fun A : SymmDiffSpace ℱ μUpper ↦ μLower A.toField) :=
    uniformContinuous_coSubadditive
  let μHatLower : Cbar → ℝ :=
    (he_uind.isDenseInducing he_dense).extend (fun A ↦ μLower A.toField)
  have hcont_lower : Continuous μHatLower :=
    (uniformContinuous_uniformly_extend he_uind he_dense hf_unif).continuous
  have hcont_upper : Continuous (fun x : Cbar ↦ μHatUpper x.1.toField) :=
    continuous_upper.comp continuous_subtype_val
  have hext_lower : ∀ A : SymmDiffSpace ℱ μUpper, μHatLower (e A) = μLower A.toField :=
    uniformly_extend_of_ind he_uind he_dense hf_unif
  have hext_upper : ∀ A : SymmDiffSpace ℱ μUpper, μHatUpper (e A).1.toField = μUpper A.toField :=
    fun A ↦ stoneUpperSetFun_basicSet μUpper A.toField
  let SeqSet : Set Cbar := {x : Cbar | μHatUpper x.1.toField = μHatLower x}
  have hSeqSet_closed : IsClosed SeqSet := isClosed_eq hcont_upper hcont_lower
  have he_mem_SeqSet : ∀ {A : SymmDiffSpace ℱ μUpper}, A ∈ ℰ → e A ∈ SeqSet := by
    intro A hA
    change μHatUpper (e A).1.toField = μHatLower (e A)
    rw [hext_upper, hext_lower, hagree A hA]
  refine Metric.complete_of_cauchySeq_tendsto fun uℰ huℰ ↦ ?_
  let u : ℕ → SymmDiffSpace ℱ μUpper := fun m ↦ (uℰ m).1
  have hu_mem : ∀ m, u m ∈ ℰ := fun m ↦ (uℰ m).2
  have hu_cauchy : CauchySeq u := uniformContinuous_subtype_val.comp_cauchySeq huℰ
  have heu_cauchy : CauchySeq (fun m ↦ e (u m)) :=
    he_isom.uniformContinuous.comp_cauchySeq hu_cauchy
  obtain ⟨bbar, hbbar_tendsto⟩ := cauchySeq_tendsto_of_complete heu_cauchy
  have hbbar_eq : μHatUpper bbar.1.toField = μHatLower bbar :=
    hSeqSet_closed.mem_of_tendsto hbbar_tendsto
      (Eventually.of_forall fun m ↦ he_mem_SeqSet (hu_mem m))
  have hφu_tendsto : Tendsto (fun m ↦ φ (u m)) atTop (𝓝 bbar.1) :=
    continuous_subtype_val.tendsto bbar |>.comp hbbar_tendsto
  have hev : ∀ k : ℕ, ∀ᶠ m in atTop, dist (φ (u m)) bbar.1 < (1 / 2 : ℝ) ^ k := fun k ↦
    (tendsto_iff_dist_tendsto_zero.mp hφu_tendsto).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k))
  obtain ⟨n, hn_mono, hn_dist⟩ := Filter.extraction_forall_of_eventually hev
  let netX : {p : ℕ × ℕ // p.1 ≤ p.2} → SymmDiffSpace ℱ μUpper :=
    fun p ↦ (Finset.Icc p.1.1 p.1.2).sup (fun k ↦ u (n k))
  have hnet_tendsto_bbar : Tendsto (fun p ↦ e (netX p)) atTop (𝓝 bbar) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have hbound : ∀ p : {p : ℕ × ℕ // p.1 ≤ p.2},
        dist (e (netX p)) bbar ≤ 2 * (1 / 2 : ℝ) ^ p.1.1 := by
      intro p
      change dist (stoneEmbed μUpper ((Finset.Icc p.1.1 p.1.2).sup (fun k ↦ u (n k)))) bbar.1 ≤
        2 * (1 / 2 : ℝ) ^ p.1.1
      rw [stoneEmbed_finsetSup μUpper (Finset.Icc p.1.1 p.1.2) (fun k ↦ u (n k))]
      calc
        dist ((Finset.Icc p.1.1 p.1.2).sup (fun k ↦ φ (u (n k)))) bbar.1 ≤
            ∑ k ∈ Finset.Icc p.1.1 p.1.2, dist (φ (u (n k))) bbar.1 :=
          dist_finsetSup_Icc_le_sum (fun k ↦ φ (u (n k))) bbar.1 p.2
        _ ≤ ∑ k ∈ Finset.Icc p.1.1 p.1.2, (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ ↦ (hn_dist k).le
        _ ≤ 2 * (1 / 2 : ℝ) ^ p.1.1 := sum_Icc_half_pow_le p.2
    have hzero : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦ 2 * (1 / 2 : ℝ) ^ p.1.1)
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).const_mul (2 : ℝ)
      exact hpow.comp tendsto_fst_orderedNatPair_atTop
    exact squeeze_zero (fun _ ↦ dist_nonneg) hbound hzero
  let L : ℝ := μHatUpper bbar.1.toField
  have hU_net : Tendsto (fun p ↦ μUpper (netX p).toField) atTop (𝓝 L) := by
    have h := (hcont_upper.tendsto bbar).comp hnet_tendsto_bbar
    simpa only [Function.comp_def, hext_upper] using h
  have hL_net : Tendsto (fun p ↦ μLower (netX p).toField) atTop (𝓝 L) := by
    have h := (hcont_lower.tendsto bbar).comp hnet_tendsto_bbar
    rw [← hbbar_eq] at h
    simpa only [Function.comp_def, hext_lower] using h
  obtain ⟨A, hAℰ, hTendstoNet, -⟩ :=
    hcond (fun k ↦ u (n k)) (fun k ↦ hu_mem (n k)) L hU_net hL_net
  have hSubseq : Tendsto (u ∘ n) atTop (𝓝 A) := by
    have h := hTendstoNet.comp tendsto_diag_orderedNatPair_atTop
    have heq : netX ∘ (fun k : ℕ ↦ (⟨(k, k), le_rfl⟩ : {p : ℕ × ℕ // p.1 ≤ p.2})) = u ∘ n := by
      ext k
      simp [netX]
    rwa [heq] at h
  have hu_tendsto : Tendsto u atTop (𝓝 A) :=
    tendsto_nhds_of_cauchySeq_of_subseq hu_cauchy hn_mono.tendsto_atTop hSubseq
  exact ⟨⟨A, hAℰ⟩, tendsto_subtype_rng.mpr hu_tendsto⟩

end Helpers

/-! ### Finite-join completeness characterizations -/

/-- For a conjugate set-function pair `(μUpper, μLower)` on `ℱ : BooleanSubalgebra (Set X)`
agreeing on `ℰ : Set (SymmDiffSpace ℱ μUpper)`, the subspace `ℰ` is complete under the
symmetric-difference pseudometric if and only if for every sequence `(seq i)` in `ℰ` whose
directed finite-join nets `μUpper(⋁_{k=i}^j seq k)` and `μLower(⋁_{k=i}^j seq k)` converge to a
common limit `L`, the net `⋁_{k=i}^j seq k` converges to some `A ∈ ℰ` with `μUpper A = L`. -/
theorem completeSpace_iff_tendsto_finsetSup_Icc
    {X : Type*} {ℱ : BooleanSubalgebra (Set X)} {μUpper μLower : ℱ → ℝ}
    [IsConjugateSetFunPair ℱ μUpper μLower]
    {ℰ : Set (SymmDiffSpace ℱ μUpper)}
    (hagree : ∀ A ∈ ℰ, μUpper A.toField = μLower A.toField) :
    CompleteSpace ℰ ↔
      ∀ (seq : ℕ → SymmDiffSpace ℱ μUpper), (∀ i, seq i ∈ ℰ) → ∀ L : ℝ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          μUpper (((Finset.Icc p.1.1 p.1.2).sup seq).toField)) atTop (𝓝 L) →
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          μLower (((Finset.Icc p.1.1 p.1.2).sup seq).toField)) atTop (𝓝 L) →
        ∃ A ∈ ℰ,
          Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
            (Finset.Icc p.1.1 p.1.2).sup seq) atTop (𝓝 A) ∧
          μUpper A.toField = L :=
  ⟨completeSpace_imp_tendsto_finsetSup_Icc, completeSpace_of_tendsto_finsetSup_Icc hagree⟩

/-- Field-subset companion to `SymmDiffSpace.completeSpace_iff_tendsto_finsetSup_Icc`: for a subset
`ℰ₀ : Set ℱ` on which a conjugate pair `(μUpper, μLower)` agrees, its image in
`SymmDiffSpace ℱ μUpper` is complete if and only if every sequence `(seq i)` in `ℰ₀` whose
finite-union nets `(Finset.Icc i j).sup seq` (representing `⋃ k ∈ Finset.Icc i j, (seq k : Set X)`
by `MeasureTheory.coe_finsetSup_Icc`) converge under `μUpper` and `μLower` to a common limit `L`
converges in `SymmDiffSpace ℱ μUpper` to `ofField A` for some `A ∈ ℰ₀` with `μUpper A = L`. -/
theorem completeSpace_image_ofField_iff_tendsto_finsetSup_Icc
    {X : Type*} {ℱ : BooleanSubalgebra (Set X)} {μUpper μLower : ℱ → ℝ}
    [IsConjugateSetFunPair ℱ μUpper μLower]
    {ℰ₀ : Set ℱ}
    (hagree : ∀ A ∈ ℰ₀, μUpper A = μLower A) :
    CompleteSpace (ofField (μ := μUpper) '' ℰ₀) ↔
      ∀ (seq : ℕ → ℱ), (∀ i, seq i ∈ ℰ₀) → ∀ L : ℝ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          μUpper ((Finset.Icc p.1.1 p.1.2).sup seq)) atTop (𝓝 L) →
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          μLower ((Finset.Icc p.1.1 p.1.2).sup seq)) atTop (𝓝 L) →
        ∃ A ∈ ℰ₀,
          Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
            ofField (μ := μUpper) ((Finset.Icc p.1.1 p.1.2).sup seq)) atTop
              (𝓝 (ofField (μ := μUpper) A)) ∧
          μUpper A = L := by
  have hagree' : ∀ B ∈ ofField (μ := μUpper) '' ℰ₀, μUpper B.toField = μLower B.toField := by
    rintro _ ⟨A, hA, rfl⟩
    exact hagree A hA
  rw [completeSpace_iff_tendsto_finsetSup_Icc hagree']
  refine ⟨fun h seq hseq L hU hL ↦ ?_, fun h seq hseq L hU hL ↦ ?_⟩
  · obtain ⟨B, ⟨A, hA, rfl⟩, hTendsto, hlim⟩ := h (fun i ↦ ofField (seq i))
      (fun i ↦ ⟨seq i, hseq i, rfl⟩) L (by simpa using hU) (by simpa using hL)
    refine ⟨A, hA, ?_, hlim⟩
    simpa [ofField_finsetSup] using hTendsto
  · have hmem : ∀ i, (seq i).toField ∈ ℰ₀ := by
      intro i
      obtain ⟨A, hA, hAi⟩ := hseq i
      simpa [← hAi] using hA
    obtain ⟨A, hA, hTendsto, hlim⟩ := h (fun i ↦ (seq i).toField) hmem L
      (by simpa [toField_finsetSup] using hU) (by simpa [toField_finsetSup] using hL)
    refine ⟨ofField A, ⟨A, hA, rfl⟩, ?_, hlim⟩
    simpa [ofField_finsetSup] using hTendsto

/-! ### Finite-meet dual completeness characterizations -/

/-- Intersection dual of `SymmDiffSpace.completeSpace_iff_tendsto_finsetSup_Icc`: for a conjugate
set-function pair `(μUpper, μLower)` on `ℱ : BooleanSubalgebra (Set X)` agreeing on
`ℰ : Set (SymmDiffSpace ℱ μUpper)`, the subspace `ℰ` is complete if and only if for every sequence
`(seq i)` in `ℰ` whose directed finite-meet nets `μUpper(⋀_{k=i}^j seq k)` and
`μLower(⋀_{k=i}^j seq k)` converge to a common limit `L`, the net `⋀_{k=i}^j seq k` converges to
some `A ∈ ℰ` with `μUpper A = L`. -/
theorem completeSpace_iff_tendsto_finsetInf_Icc
    {X : Type*} {ℱ : BooleanSubalgebra (Set X)} {μUpper μLower : ℱ → ℝ}
    [IsConjugateSetFunPair ℱ μUpper μLower]
    {ℰ : Set (SymmDiffSpace ℱ μUpper)}
    (hagree : ∀ A ∈ ℰ, μUpper A.toField = μLower A.toField) :
    CompleteSpace ℰ ↔
      ∀ (seq : ℕ → SymmDiffSpace ℱ μUpper), (∀ i, seq i ∈ ℰ) → ∀ L : ℝ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          μUpper (((Finset.Icc p.1.1 p.1.2).inf seq).toField)) atTop (𝓝 L) →
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          μLower (((Finset.Icc p.1.1 p.1.2).inf seq).toField)) atTop (𝓝 L) →
        ∃ A ∈ ℰ,
          Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
            (Finset.Icc p.1.1 p.1.2).inf seq) atTop (𝓝 A) ∧
          μUpper A.toField = L := by
  let ℰc : Set (SymmDiffSpace ℱ μUpper) := Compl.compl '' ℰ
  have hcomp_iff : CompleteSpace ℰ ↔ CompleteSpace ℰc := by
    rw [completeSpace_coe_iff_isComplete, completeSpace_coe_iff_isComplete]
    exact (isComplete_image_iff
      (complIsometryEquiv (ℱ := ℱ) (μ := μUpper)).isometry.isUniformInducing).symm
  have hagreec : ∀ B ∈ ℰc, μUpper B.toField = μLower B.toField := by
    rintro _ ⟨A, hA, rfl⟩
    rw [toField_compl, IsConjugateSetFunPair.map_compl_upper (μUpper := μUpper) (μLower := μLower),
      IsConjugateSetFunPair.map_compl_lower (μUpper := μUpper) (μLower := μLower), hagree A hA]
  rw [hcomp_iff, completeSpace_iff_tendsto_finsetSup_Icc hagreec]
  refine ⟨fun h seq hseq L hU hL ↦ ?_, fun h seqc hseqc L hU hL ↦ ?_⟩
  · let seqc : ℕ → SymmDiffSpace ℱ μUpper := fun k ↦ (seq k)ᶜ
    have hseqc : ∀ i, seqc i ∈ ℰc := fun i ↦ ⟨seq i, hseq i, rfl⟩
    have hUc : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        μUpper (((Finset.Icc p.1.1 p.1.2).sup seqc).toField)) atTop (𝓝 (1 - L)) := by
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hL
      refine hsub.congr fun p ↦ ?_
      rw [← compl_finsetInf_Icc seq p.1.1 p.1.2, toField_compl,
        IsConjugateSetFunPair.map_compl_upper (μUpper := μUpper) (μLower := μLower)]
    have hLc : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        μLower (((Finset.Icc p.1.1 p.1.2).sup seqc).toField)) atTop (𝓝 (1 - L)) := by
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hU
      refine hsub.congr fun p ↦ ?_
      rw [← compl_finsetInf_Icc seq p.1.1 p.1.2, toField_compl,
        IsConjugateSetFunPair.map_compl_lower (μUpper := μUpper) (μLower := μLower)]
    obtain ⟨Ac, ⟨A, hA, rfl⟩, hTendsto, hlim⟩ := h seqc hseqc (1 - L) hUc hLc
    refine ⟨A, hA, ?_, ?_⟩
    · have hc :=
        ((complIsometryEquiv (ℱ := ℱ) (μ := μUpper)).continuous.tendsto Aᶜ).comp hTendsto
      rw [complIsometryEquiv_apply, compl_compl] at hc
      refine hc.congr fun p ↦ ?_
      change ((Finset.Icc p.1.1 p.1.2).sup seqc)ᶜ = (Finset.Icc p.1.1 p.1.2).inf seq
      rw [← compl_finsetInf_Icc seq p.1.1 p.1.2, compl_compl]
    · rw [toField_compl, IsConjugateSetFunPair.map_compl_upper
        (μUpper := μUpper) (μLower := μLower), ← hagree A hA] at hlim
      linarith
  · let seq : ℕ → SymmDiffSpace ℱ μUpper := fun k ↦ (seqc k)ᶜ
    have hseq : ∀ i, seq i ∈ ℰ := by
      intro i
      obtain ⟨A, hA, hAi⟩ := hseqc i
      simpa [seq, ← hAi] using hA
    have hU' : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        μUpper (((Finset.Icc p.1.1 p.1.2).inf seq).toField)) atTop (𝓝 (1 - L)) := by
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hL
      refine hsub.congr fun p ↦ ?_
      rw [← compl_finsetSup_Icc seqc p.1.1 p.1.2, toField_compl,
        IsConjugateSetFunPair.map_compl_upper (μUpper := μUpper) (μLower := μLower)]
    have hL' : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        μLower (((Finset.Icc p.1.1 p.1.2).inf seq).toField)) atTop (𝓝 (1 - L)) := by
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hU
      refine hsub.congr fun p ↦ ?_
      rw [← compl_finsetSup_Icc seqc p.1.1 p.1.2, toField_compl,
        IsConjugateSetFunPair.map_compl_lower (μUpper := μUpper) (μLower := μLower)]
    obtain ⟨A, hA, hTendsto, hlim⟩ := h seq hseq (1 - L) hU' hL'
    refine ⟨Aᶜ, ⟨A, hA, rfl⟩, ?_, ?_⟩
    · have hc :=
        ((complIsometryEquiv (ℱ := ℱ) (μ := μUpper)).continuous.tendsto A).comp hTendsto
      rw [complIsometryEquiv_apply] at hc
      refine hc.congr fun p ↦ ?_
      change ((Finset.Icc p.1.1 p.1.2).inf seq)ᶜ = (Finset.Icc p.1.1 p.1.2).sup seqc
      rw [← compl_finsetSup_Icc seqc p.1.1 p.1.2, compl_compl]
    · rw [toField_compl, IsConjugateSetFunPair.map_compl_upper
        (μUpper := μUpper) (μLower := μLower), ← hagree A hA, hlim]
      ring

/-- Field-subset companion to `SymmDiffSpace.completeSpace_iff_tendsto_finsetInf_Icc`: for a subset
`ℰ₀ : Set ℱ` on which a conjugate pair `(μUpper, μLower)` agrees, its image in
`SymmDiffSpace ℱ μUpper` is complete if and only if every sequence `(seq i)` in `ℰ₀` whose
finite-intersection nets `(Finset.Icc i j).inf seq` (representing
`⋂ k ∈ Finset.Icc i j, (seq k : Set X)` by `MeasureTheory.coe_finsetInf_Icc`) converge under
`μUpper` and `μLower` to a common limit `L` converges in `SymmDiffSpace ℱ μUpper` to `ofField A`
for some `A ∈ ℰ₀` with `μUpper A = L`. -/
theorem completeSpace_image_ofField_iff_tendsto_finsetInf_Icc
    {X : Type*} {ℱ : BooleanSubalgebra (Set X)} {μUpper μLower : ℱ → ℝ}
    [IsConjugateSetFunPair ℱ μUpper μLower]
    {ℰ₀ : Set ℱ}
    (hagree : ∀ A ∈ ℰ₀, μUpper A = μLower A) :
    CompleteSpace (ofField (μ := μUpper) '' ℰ₀) ↔
      ∀ (seq : ℕ → ℱ), (∀ i, seq i ∈ ℰ₀) → ∀ L : ℝ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          μUpper ((Finset.Icc p.1.1 p.1.2).inf seq)) atTop (𝓝 L) →
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          μLower ((Finset.Icc p.1.1 p.1.2).inf seq)) atTop (𝓝 L) →
        ∃ A ∈ ℰ₀,
          Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
            ofField (μ := μUpper) ((Finset.Icc p.1.1 p.1.2).inf seq)) atTop
              (𝓝 (ofField (μ := μUpper) A)) ∧
          μUpper A = L := by
  have hagree' : ∀ B ∈ ofField (μ := μUpper) '' ℰ₀, μUpper B.toField = μLower B.toField := by
    rintro _ ⟨A, hA, rfl⟩
    exact hagree A hA
  rw [completeSpace_iff_tendsto_finsetInf_Icc hagree']
  refine ⟨fun h seq hseq L hU hL ↦ ?_, fun h seq hseq L hU hL ↦ ?_⟩
  · obtain ⟨B, ⟨A, hA, rfl⟩, hTendsto, hlim⟩ := h (fun i ↦ ofField (seq i))
      (fun i ↦ ⟨seq i, hseq i, rfl⟩) L (by simpa using hU) (by simpa using hL)
    refine ⟨A, hA, ?_, hlim⟩
    simpa [ofField_finsetInf] using hTendsto
  · have hmem : ∀ i, (seq i).toField ∈ ℰ₀ := by
      intro i
      obtain ⟨A, hA, hAi⟩ := hseq i
      simpa [← hAi] using hA
    obtain ⟨A, hA, hTendsto, hlim⟩ := h (fun i ↦ (seq i).toField) hmem L
      (by simpa [toField_finsetInf] using hU) (by simpa [toField_finsetInf] using hL)
    refine ⟨ofField A, ⟨A, hA, rfl⟩, ?_, hlim⟩
    simpa [ofField_finsetInf] using hTendsto

end SymmDiffSpace

end MeasureTheory
