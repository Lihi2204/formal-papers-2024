module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ang Li, "Introenumerability,
   Autoreducibility, and Randomness", arXiv:2402.08247 (v1), https://arxiv.org/abs/2402.08247v1,
   DOI: https://doi.org/10.1017/jsl.2023.95. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2402_08247.Defs
public import TauCeti.MeasureTheory.MeasurableSpace.Analytic

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2402_08247.DegreeRelations

/-!
# Measure of Classes with Autoreduction

Formalization of Section 2 of Ang Li, *Introenumerability, Autoreducibility, and Randomness*
(`arXiv:2402.08247v1`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2402_08247.measurePreserving_flipAt`,
  `Papers.arxiv_2402_08247.flipFinset`,
  `Papers.arxiv_2402_08247.measurePreserving_flipFinset`: measure-preservation of single-bit
  and finite-set coordinate flips on Cantor space `ℕ → Bool` under `Computability.fairCoinMeasure`.
- `Papers.arxiv_2402_08247.exists_wordCylinder_measure_ge_of_pos`: Cantor-space Lebesgue density
  lemma via outer regularity and disjoint maximal prefix-cylinder decompositions of open sets.
- `Papers.arxiv_2402_08247.fairCoinMeasure_eq_zero_of_isPsiAutoreducible`,
  `Papers.arxiv_2402_08247.fairCoinMeasure_eq_zero_of_measurableSet_isPsiAutoreducible`:
  Theorem 2.2, showing every null-measurable (in particular, Borel-measurable)
  class of $\Psi$-autoreducible sets has fair-coin measure `0`.
- `Papers.arxiv_2402_08247.exists_not_nullMeasurableSet_and_forall_isPsiAutoreducible`:
  Remark 2.3, constructing via a Vitali-type selector on finite-difference equivalence classes a
  non-null-measurable class `S₀` whose members are all $\Psi_0$-autoreducible.
- `Papers.arxiv_2402_08247.exists_isPsiAutoreducible_of_isHyperCototal`:
  Lemma 2.4, showing every hyper-cototal set is $\Psi$-autoreducible.
- `Papers.arxiv_2402_08247.nullMeasurableSet_setOf_seqToSet_eq_ceHyperEnumOp_compl`,
  `Papers.arxiv_2402_08247.fairCoinMeasure_hyperCototal_eq_zero`,
  `Papers.arxiv_2402_08247.setMeasure_hyperCototal_eq_zero`,
  `Papers.arxiv_2402_08247.fairCoinMeasure_hyperCototalEDegree_eq_zero`,
  `Papers.arxiv_2402_08247.fairCoinMeasure_cototalEDegree_eq_zero`:
  coanalytic ($\Pi^1_1$) universal measurability of hyper-cototality witnesses and the
  Section 2 clauses of Lemma 2.6, showing unconditionally under standard Lean
  axioms that hyper-cototal sets, hyper-cototal enumeration degrees, and cototal enumeration
  degrees have fair-coin measure `0`. (The remaining two clauses of Lemma 2.6, for
  uniformly introenumerable and introenumerable enumeration degrees, are proved unconditionally
  in `Papers.arxiv_2402_08247.IntroenumerableRandomness` without
  `IntroenumerableToHyperCototalHypothesis`.)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08247v1`), Section 2
(lines 166–216):
- Theorem 2.2 (`\label{Thm_auto}`, lines 175–181)
- Remark 2.3 (lines 183–185)
- Lemma 2.4 (`\label{Lem_hypauto}`, lines 189–195)
- Lemma 2.5 & coanalytic measurability argument (lines 197–207)
- Lemma 2.6 (`\label{Cor_mea}`, lines 209–216): hyper-cototal sets, hyper-cototal e-degrees,
  and cototal e-degrees proved here unconditionally; uniformly introenumerable and introenumerable
  e-degrees proved unconditionally in `IntroenumerableRandomness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_08247

open Computability Encodable Denumerable Function TauCeti.Enumeration
open PaperLib PaperLib.Computability PaperLib.Enumeration
open scoped ENNReal symmDiff

/-! ### Measure-preserving coordinate flips in Cantor space -/

private lemma fairCoinBitMeasure_map_not :
    fairCoinBitMeasure.map not = fairCoinBitMeasure := by
  classical
  refine MeasureTheory.Measure.ext fun s _ ↦ ?_
  have hs : s = ⋃ b ∈ s.toFinset, ({b} : Set Bool) := by ext b; simp
  have hdisj : (s.toFinset : Set Bool).PairwiseDisjoint (fun b : Bool ↦ ({b} : Set Bool)) := by
    intro a _ b _ hab
    exact Set.disjoint_singleton.mpr hab
  rw [hs, MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
    MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hmeas_not : Measurable not := (continuous_of_discreteTopology : Continuous not).measurable
  rw [MeasureTheory.Measure.map_apply hmeas_not MeasurableSet.of_discrete]
  have hpre : not ⁻¹' ({b} : Set Bool) = {!b} := by
    ext x; cases x <;> cases b <;> simp
  rw [hpre, fairCoinBitMeasure_singleton, fairCoinBitMeasure_singleton]

/-- Flipping coordinates in a finite set `F : Finset ℕ` of a binary sequence `X : ℕ → Bool`. -/
def flipFinset (F : Finset ℕ) (X : ℕ → Bool) : ℕ → Bool :=
  fun i ↦ if i ∈ F then !X i else X i

/-- Definitional unfolding of `flipFinset`. -/
theorem flipFinset_def (F : Finset ℕ) (X : ℕ → Bool) :
    flipFinset F X = fun i ↦ if i ∈ F then !X i else X i := rfl

/-- Evaluation of `flipFinset F X` at `i : ℕ`. -/
@[simp, grind =]
theorem flipFinset_apply (F : Finset ℕ) (X : ℕ → Bool) (i : ℕ) :
    flipFinset F X i = if i ∈ F then !X i else X i := rfl

/-- `flipFinset F` is an involution on `ℕ → Bool`. -/
@[simp, grind =]
theorem flipFinset_flipFinset (F : Finset ℕ) (X : ℕ → Bool) :
    flipFinset F (flipFinset F X) = X := by
  ext i; by_cases hi : i ∈ F <;> simp [hi]

/-- `flipFinset F` is involutive. -/
theorem flipFinset_involutive (F : Finset ℕ) : Function.Involutive (flipFinset F) :=
  flipFinset_flipFinset F

/-- `flipFinset F` is continuous on Cantor space `ℕ → Bool`. -/
theorem continuous_flipFinset (F : Finset ℕ) : Continuous (flipFinset F) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ F
  · have hcomp : (fun X : ℕ → Bool ↦ flipFinset F X i) = not ∘ fun X ↦ X i := by
      ext X; simp [hi]
    rw [hcomp]
    exact continuous_of_discreteTopology.comp (continuous_apply i)
  · simpa only [flipFinset_apply, hi, ↓reduceIte] using continuous_apply i

/-- `flipFinset F` is measurable on Cantor space `ℕ → Bool`. -/
theorem measurable_flipFinset (F : Finset ℕ) : Measurable (flipFinset F) :=
  (continuous_flipFinset F).measurable

/-- `flipFinset F` preserves `Computability.fairCoinMeasure`. -/
theorem measurePreserving_flipFinset (F : Finset ℕ) :
    MeasureTheory.MeasurePreserving (flipFinset F) fairCoinMeasure fairCoinMeasure where
  measurable := measurable_flipFinset F
  map_eq := by
    let f : ℕ → Bool → Bool := fun i ↦ if i ∈ F then not else id
    have hfn : flipFinset F = fun X i ↦ f i (X i) := by
      ext X i; by_cases hi : i ∈ F <;> simp [f, hi]
    rw [hfn, fairCoinMeasure_def, MeasureTheory.Measure.infinitePi_map_pi]
    · congr with i
      by_cases hi : i ∈ F
      · simp [f, hi, fairCoinBitMeasure_map_not]
      · simp [f, hi]
    · intro i
      exact (continuous_of_discreteTopology : Continuous (f i)).measurable

/-- `flipFinset F '' S` has the same `fairCoinMeasure` as `S` for any `S : Set (ℕ → Bool)`. -/
theorem fairCoinMeasure_image_flipFinset (F : Finset ℕ) (S : Set (ℕ → Bool)) :
    fairCoinMeasure (flipFinset F '' S) = fairCoinMeasure S := by
  have himg : flipFinset F '' S = flipFinset F ⁻¹' S :=
    congr_fun
      (Set.image_eq_preimage_of_inverse (flipFinset_flipFinset F) (flipFinset_flipFinset F)) S
  let e : (ℕ → Bool) ≃ᵐ (ℕ → Bool) :=
    { toFun := flipFinset F
      invFun := flipFinset F
      left_inv := flipFinset_flipFinset F
      right_inv := flipFinset_flipFinset F
      measurable_toFun := measurable_flipFinset F
      measurable_invFun := measurable_flipFinset F }
  rw [himg]
  exact (measurePreserving_flipFinset F).measure_preimage_emb e.measurableEmbedding S

/-- Single-bit coordinate flip `PiNat.flipAt n` preserves `Computability.fairCoinMeasure`. -/
theorem measurePreserving_flipAt (n : ℕ) :
    MeasureTheory.MeasurePreserving (PiNat.flipAt n) fairCoinMeasure fairCoinMeasure := by
  have heq : (PiNat.flipAt n : (ℕ → Bool) → (ℕ → Bool)) = flipFinset {n} := by
    ext X i
    by_cases hi : i = n <;> simp [hi]
  rw [heq]
  exact measurePreserving_flipFinset {n}

/-- `PiNat.flipAt n '' S` has the same `fairCoinMeasure` as `S` for any `S : Set (ℕ → Bool)`. -/
theorem fairCoinMeasure_image_flipAt (n : ℕ) (S : Set (ℕ → Bool)) :
    fairCoinMeasure (PiNat.flipAt n '' S) = fairCoinMeasure S := by
  have heq : (PiNat.flipAt n : (ℕ → Bool) → (ℕ → Bool)) = flipFinset {n} := by
    ext X i
    by_cases hi : i = n <;> simp [hi]
  rw [heq]
  exact fairCoinMeasure_image_flipFinset {n} S

/-! ### Lebesgue density on Cantor space -/

/-- Cantor-space Lebesgue density lemma: every set `S` of positive fair-coin measure achieves
relative density at least `1 - ε` inside some prefix cylinder `PiNat.wordCylinder σ`. -/
theorem exists_wordCylinder_measure_ge_of_pos {S : Set (ℕ → Bool)}
    (hS0 : fairCoinMeasure S ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : List Bool,
      (1 - ε) * fairCoinMeasure.real (PiNat.wordCylinder σ) ≤
        fairCoinMeasure.real (S ∩ PiNat.wordCylinder σ) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨[], ?_⟩
    have hnonpos : (1 - ε) * fairCoinMeasure.real (PiNat.wordCylinder ([] : List Bool)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε1) MeasureTheory.measureReal_nonneg
    exact hnonpos.trans MeasureTheory.measureReal_nonneg
  push Not at hε1
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have hStop : fairCoinMeasure S ≠ ⊤ := MeasureTheory.measure_ne_top fairCoinMeasure S
  have hSreal_pos : 0 < fairCoinMeasure.real S :=
    ENNReal.toReal_pos hS0 hStop
  let δ : ℝ := (ε / (1 - ε)) * fairCoinMeasure.real S
  have hδ : 0 < δ := mul_pos (div_pos hε h1mε) hSreal_pos
  have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨U, hSU, hUopen, hUlt⟩ := Set.exists_isOpen_lt_add S hStop hδ0
  let C : Set (List Bool) := {σ : List Bool | PiNat.wordCylinder σ ⊆ U}
  let M : Set (List Bool) := minimalPrefixes C
  have hMU : (⋃ σ ∈ M, PiNat.wordCylinder σ) = U := by
    rw [biUnion_minimalPrefixes_wordCylinder C]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ hσ ↦ hσ) fun X hX ↦ ?_
    obtain ⟨n, hn⟩ := exists_prefixWord_wordCylinder_subset hUopen hX
    exact Set.mem_iUnion₂.mpr ⟨prefixWord X n, hn, prefixWord_self_mem_wordCylinder X n⟩
  have hMpf : InformationTheory.IsPrefixFree M := isPrefixFree_minimalPrefixes C
  have hMcount : Countable M := M.to_countable
  have hMdisj : Pairwise (Disjoint on fun σ : M ↦ PiNat.wordCylinder σ.1) := by
    intro σ τ hne
    exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
      h.elim (fun h1 ↦ hne (Subtype.ext (hMpf σ.1 σ.2 τ.1 τ.2 h1)))
        (fun h2 ↦ hne (Subtype.ext (hMpf τ.1 τ.2 σ.1 σ.2 h2)).symm)
  have hUeq : U = ⋃ σ : M, PiNat.wordCylinder σ.1 := by
    rw [← hMU, Set.biUnion_eq_iUnion]
  have hμU : fairCoinMeasure U = ∑' σ : M, fairCoinMeasure (PiNat.wordCylinder σ.1) := by
    rw [hUeq, MeasureTheory.measure_iUnion hMdisj (fun σ ↦ PiNat.measurableSet_wordCylinder σ.1)]
  have hμS : fairCoinMeasure S = ∑' σ : M, fairCoinMeasure (S ∩ PiNat.wordCylinder σ.1) := by
    have hSUeq : U ∩ S = S := Set.inter_eq_right.mpr hSU
    calc fairCoinMeasure S
        = (fairCoinMeasure.restrict S) U := by
          rw [MeasureTheory.Measure.restrict_apply hUopen.measurableSet, hSUeq]
      _ = ∑' σ : M, (fairCoinMeasure.restrict S) (PiNat.wordCylinder σ.1) := by
          rw [hUeq, MeasureTheory.measure_iUnion hMdisj
            (fun σ ↦ PiNat.measurableSet_wordCylinder σ.1)]
      _ = ∑' σ : M, fairCoinMeasure (S ∩ PiNat.wordCylinder σ.1) := by
          refine tsum_congr fun σ ↦ ?_
          rw [MeasureTheory.Measure.restrict_apply (PiNat.measurableSet_wordCylinder σ.1),
            Set.inter_comm]
  by_contra! hcontra
  have hsumU : Summable (fun σ : M ↦ fairCoinMeasure.real (PiNat.wordCylinder σ.1)) :=
    ENNReal.summable_toReal (hμU ▸ MeasureTheory.measure_ne_top fairCoinMeasure U)
  have hsumS : Summable (fun σ : M ↦ fairCoinMeasure.real (S ∩ PiNat.wordCylinder σ.1)) :=
    ENNReal.summable_toReal (hμS ▸ hStop)
  have hUreal : fairCoinMeasure.real U =
      ∑' σ : M, fairCoinMeasure.real (PiNat.wordCylinder σ.1) := by
    rw [MeasureTheory.measureReal_def, hμU,
      ENNReal.tsum_toReal_eq (fun σ ↦ MeasureTheory.measure_ne_top fairCoinMeasure _)]
    rfl
  have hSreal : fairCoinMeasure.real S =
      ∑' σ : M, fairCoinMeasure.real (S ∩ PiNat.wordCylinder σ.1) := by
    rw [MeasureTheory.measureReal_def, hμS,
      ENNReal.tsum_toReal_eq (fun σ ↦ MeasureTheory.measure_ne_top fairCoinMeasure _)]
    rfl
  have hle_sum : fairCoinMeasure.real S ≤ (1 - ε) * fairCoinMeasure.real U := by
    rw [hSreal, hUreal, ← tsum_mul_left]
    exact hsumS.tsum_le_tsum (fun σ ↦ (hcontra σ.1).le) (hsumU.mul_left (1 - ε))
  have hUtop : fairCoinMeasure U ≠ ⊤ := MeasureTheory.measure_ne_top fairCoinMeasure U
  have hSaddtop : fairCoinMeasure S + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hStop, ENNReal.ofReal_ne_top⟩
  have hUreal_lt : fairCoinMeasure.real U < fairCoinMeasure.real S + δ := by
    have hlt := (ENNReal.toReal_lt_toReal hUtop hSaddtop).mpr hUlt
    rw [ENNReal.toReal_add hStop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at hlt
    exact hlt
  have hlt2 : (1 - ε) * fairCoinMeasure.real U < fairCoinMeasure.real S := by
    have hmul := mul_lt_mul_of_pos_left hUreal_lt h1mε
    have hid : (1 - ε) * (fairCoinMeasure.real S + δ) = fairCoinMeasure.real S := by
      dsimp [δ]
      field_simp [ne_of_gt h1mε]
      ring
    linarith
  linarith

/-! ### Theorem 2.2: Null-measurable classes of $\Psi$-autoreducible sets have measure zero -/

/-- **Theorem 2.2**: For any autoreduction procedure
`Ψ : ℕ → (ℕ → Bool) → Bool`, every null-measurable class `S` of `Ψ`-autoreducible sequences in
Cantor space has `fairCoinMeasure S = 0`. -/
theorem fairCoinMeasure_eq_zero_of_isPsiAutoreducible
    (Ψ : ℕ → (ℕ → Bool) → Bool) {S : Set (ℕ → Bool)}
    (hS : MeasureTheory.NullMeasurableSet S fairCoinMeasure)
    (hauto : ∀ X ∈ S, IsPsiAutoreducible Ψ X) :
    fairCoinMeasure S = 0 := by
  by_contra hS0
  obtain ⟨σ, hdens⟩ :=
    exists_wordCylinder_measure_ge_of_pos hS0 (by norm_num : (0 : ℝ) < 1 / 4)
  let n : ℕ := σ.length
  let C : Set (ℕ → Bool) := PiNat.wordCylinder σ
  let P₀ : Set (ℕ → Bool) := {X ∈ S ∩ C | Ψ n (clearBit X n) = false}
  let P₁ : Set (ℕ → Bool) := {X ∈ S ∩ C | Ψ n (clearBit X n) = true}
  have hunion : S ∩ C = P₀ ∪ P₁ := by
    ext X
    simp only [P₀, P₁, Set.mem_union, Set.mem_ofPred_eq]
    cases Ψ n (clearBit X n) <;> simp
  have hle_union : fairCoinMeasure.real (S ∩ C) ≤
      fairCoinMeasure.real P₀ + fairCoinMeasure.real P₁ := by
    rw [hunion]
    exact MeasureTheory.measureReal_union_le P₀ P₁
  have hex_b : ∃ b : Bool,
      (3 / 8 : ℝ) * fairCoinMeasure.real C ≤
        fairCoinMeasure.real {X ∈ S ∩ C | Ψ n (clearBit X n) = b} := by
    by_cases h0 : (3 / 8 : ℝ) * fairCoinMeasure.real C ≤ fairCoinMeasure.real P₀
    · exact ⟨false, h0⟩
    · refine ⟨true, ?_⟩
      change (3 / 8 : ℝ) * fairCoinMeasure.real C ≤ fairCoinMeasure.real P₁
      linarith
  obtain ⟨b, hb⟩ := hex_b
  let P : Set (ℕ → Bool) := {X ∈ S ∩ C | Ψ n (clearBit X n) = b}
  let Q : Set (ℕ → Bool) := PiNat.flipAt n '' P
  have hQ_sub_C : Q ⊆ C := by
    rintro _ ⟨X, ⟨⟨_, hXC⟩, _⟩, rfl⟩
    rw [PiNat.mem_wordCylinder_iff] at hXC ⊢
    intro i hi
    have hne : i ≠ n := Nat.ne_of_lt hi
    rw [PiNat.flipAt_apply_of_ne hne]
    exact hXC i hi
  have hQ_disj_S : Disjoint Q S := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨X, ⟨⟨hXS, _⟩, hΨX⟩, rfl⟩ hYS
    have hXn : X n = b := (hauto X hXS n).trans hΨX
    have hYn : PiNat.flipAt n X n = b := by
      have h1 := hauto (PiNat.flipAt n X) hYS n
      rw [clearBit_flipAt] at h1
      exact h1.trans hΨX
    rw [PiNat.flipAt_apply_self, hXn] at hYn
    cases b <;> simp at hYn
  have hQ_sub_diff : Q ⊆ C \ (S ∩ C) := by
    intro Y hY
    exact ⟨hQ_sub_C hY, fun hYSC ↦ Set.disjoint_left.mp hQ_disj_S hY hYSC.1⟩
  have hSC_null : MeasureTheory.NullMeasurableSet (S ∩ C) fairCoinMeasure :=
    hS.inter (PiNat.measurableSet_wordCylinder σ).nullMeasurableSet
  have hsplit : fairCoinMeasure (S ∩ C) + fairCoinMeasure Q ≤ fairCoinMeasure C := by
    calc fairCoinMeasure (S ∩ C) + fairCoinMeasure Q
        ≤ fairCoinMeasure (S ∩ C) + fairCoinMeasure (C \ (S ∩ C)) :=
          add_le_add_right (MeasureTheory.measure_mono hQ_sub_diff) _
      _ = fairCoinMeasure (C ∩ (S ∩ C)) + fairCoinMeasure (C \ (S ∩ C)) := by
          rw [Set.inter_eq_right.mpr Set.inter_subset_right]
      _ = fairCoinMeasure C :=
          MeasureTheory.measure_inter_add_sdiff₀ C hSC_null
  have hsplit_real : fairCoinMeasure.real (S ∩ C) + fairCoinMeasure.real Q ≤
      fairCoinMeasure.real C := by
    have h1 := ENNReal.toReal_mono (MeasureTheory.measure_ne_top fairCoinMeasure C) hsplit
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top fairCoinMeasure _)
      (MeasureTheory.measure_ne_top fairCoinMeasure _)] at h1
    exact h1
  have hQ_real : fairCoinMeasure.real Q = fairCoinMeasure.real P := by
    simp only [Q, MeasureTheory.measureReal_def, fairCoinMeasure_image_flipAt]
  have hC_pos : 0 < fairCoinMeasure.real C := by
    dsimp [C]
    rw [fairCoinMeasure_real_wordCylinder]
    positivity
  linarith

/-- Specialization of Theorem 2.2 to Borel-measurable classes `S`. -/
theorem fairCoinMeasure_eq_zero_of_measurableSet_isPsiAutoreducible
    (Ψ : ℕ → (ℕ → Bool) → Bool) {S : Set (ℕ → Bool)}
    (hS : MeasurableSet S)
    (hauto : ∀ X ∈ S, IsPsiAutoreducible Ψ X) :
    fairCoinMeasure S = 0 :=
  fairCoinMeasure_eq_zero_of_isPsiAutoreducible Ψ hS.nullMeasurableSet hauto

/-! ### Remark 2.3: Necessity of measurability in Theorem 2.2 -/

/-- The finite-difference equivalence relation on `ℕ → Bool`: `X ≈ Y` iff `{i | X i ≠ Y i}` is
finite (equivalently `(seqToSet X ∆ seqToSet Y).Finite`). -/
def finiteDiffSetoid : Setoid (ℕ → Bool) where
  r X Y := {i : ℕ | X i ≠ Y i}.Finite
  iseqv :=
    { refl := fun X ↦ by simp
      symm := fun {X Y} hXY ↦ by
        have heq : {i : ℕ | Y i ≠ X i} = {i : ℕ | X i ≠ Y i} := by
          ext i; simp [ne_comm]
        rwa [heq]
      trans := fun {X Y Z} hXY hYZ ↦ by
        refine (hXY.union hYZ).subset fun i hi ↦ ?_
        by_cases h : X i = Y i
        · exact Or.inr (fun hYZi ↦ hi (h.trans hYZi))
        · exact Or.inl h }

/-- Equivalence between `finiteDiffSetoid` and finiteness of symmetric difference on `Set ℕ`. -/
theorem finiteDiffSetoid_iff_symmDiff_finite (X Y : ℕ → Bool) :
    finiteDiffSetoid.r X Y ↔ (seqToSet X ∆ seqToSet Y).Finite := by
  have heq : {i : ℕ | X i ≠ Y i} = seqToSet X ∆ seqToSet Y := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_symmDiff, mem_seqToSet]
    cases X i <;> cases Y i <;> simp
  rw [← heq]
  rfl

/-- **Remark 2.3**: The measurability assumption in Theorem 2.2 is necessary. Choosing one
representative per finite-difference equivalence class yields a non-null-measurable set `S₀` and an
autoreduction procedure `Ψ₀` such that every `X ∈ S₀` is `Ψ₀`-autoreducible. -/
theorem exists_not_nullMeasurableSet_and_forall_isPsiAutoreducible :
    ∃ (Ψ : ℕ → (ℕ → Bool) → Bool) (S : Set (ℕ → Bool)),
      (¬ MeasureTheory.NullMeasurableSet S fairCoinMeasure) ∧
      (∀ X ∈ S, IsPsiAutoreducible Ψ X) := by
  let S₀ : Set (ℕ → Bool) := Set.range (Quotient.out : Quotient finiteDiffSetoid → (ℕ → Bool))
  let Ψ₀ : ℕ → (ℕ → Bool) → Bool := fun n Z ↦ (Quotient.out (Quotient.mk finiteDiffSetoid Z)) n
  have hauto : ∀ X ∈ S₀, IsPsiAutoreducible Ψ₀ X := by
    rintro _ ⟨q, rfl⟩ n
    have hrel : finiteDiffSetoid.r (clearBit (Quotient.out q) n) (Quotient.out q) := by
      refine (Set.finite_singleton n).subset fun i hi ↦ ?_
      by_contra hne
      have hin : i ≠ n := by simpa using hne
      simp [clearBit_apply, hin] at hi
    have hmk : Quotient.mk finiteDiffSetoid (clearBit (Quotient.out q) n) = q :=
      (Quotient.sound hrel).trans (Quotient.out_eq q)
    simp [Ψ₀, hmk]
  refine ⟨Ψ₀, S₀, fun hS₀ ↦ ?_, hauto⟩
  have hS₀_zero : fairCoinMeasure S₀ = 0 :=
    fairCoinMeasure_eq_zero_of_isPsiAutoreducible Ψ₀ hS₀ hauto
  have huniv : (Set.univ : Set (ℕ → Bool)) = ⋃ F : Finset ℕ, flipFinset F '' S₀ := by
    ext X
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_iff]
    let q : Quotient finiteDiffSetoid := Quotient.mk finiteDiffSetoid X
    have hrel : {i : ℕ | (Quotient.out q) i ≠ X i}.Finite :=
      Quotient.exact (Quotient.out_eq q)
    refine ⟨hrel.toFinset, Quotient.out q, ⟨q, rfl⟩, ?_⟩
    ext i
    simp only [flipFinset_apply]
    by_cases hi : (Quotient.out q) i = X i
    · have hnotmem : i ∉ hrel.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact not_not.mpr hi
      simp [hnotmem, hi]
    · have hmem : i ∈ hrel.toFinset := hrel.mem_toFinset.mpr hi
      cases h1 : (Quotient.out q) i <;> cases h2 : X i <;> simp_all
  have huniv_zero : fairCoinMeasure (Set.univ : Set (ℕ → Bool)) = 0 := by
    rw [huniv, MeasureTheory.measure_iUnion_null_iff]
    intro F
    rw [fairCoinMeasure_image_flipFinset, hS₀_zero]
  rw [fairCoinMeasure_univ] at huniv_zero
  exact one_ne_zero huniv_zero

/-! ### Lemma 2.4: Hyper-cototal sets are $\Psi$-autoreducible -/

/-- **Lemma 2.4**: For every hyper-cototal set `A : Set ℕ`, there exists an
autoreduction procedure `Ψ : ℕ → (ℕ → Bool) → Bool` such that `setToSeq A` is `Ψ`-autoreducible. -/
theorem exists_isPsiAutoreducible_of_isHyperCototal {A : Set ℕ} (hA : IsHyperCototal A) :
    ∃ Ψ : ℕ → (ℕ → Bool) → Bool, IsPsiAutoreducible Ψ (setToSeq A) := by
  classical
  rw [isHyperCototal_iff, hyperEnumerationReducible_def] at hA
  obtain ⟨W, _, hWA⟩ := hA
  refine ⟨fun n Z ↦ decide (n ∈ hyperEnumOp W (seqToSet Z)ᶜ), fun n ↦ ?_⟩
  dsimp only
  rw [seqToSet_clearBit, seqToSet_setToSeq]
  by_cases hn : n ∈ A
  · have hlt : setToSeq A n = true := (setToSeq_apply A n).mpr hn
    have hsub : Aᶜ ⊆ (A \ {n})ᶜ := Set.compl_subset_compl.mpr Set.sdiff_subset
    have hnW : n ∈ hyperEnumOp W (A \ {n})ᶜ := hyperEnumOp_mono_right W hsub (hWA.symm ▸ hn)
    simp [hlt, hnW]
  · have hlf : setToSeq A n = false := (setToSeq_apply_eq_false A n).mpr hn
    have hdiff : A \ {n} = A := Set.sdiff_singleton_eq_self hn
    have hnW : n ∉ hyperEnumOp W (A \ {n})ᶜ := by
      rw [hdiff, hWA]; exact hn
    rw [hlf, eq_comm, decide_eq_false_iff_not]
    exact hnW

/-- Set-theoretic form of Lemma 2.4. -/
theorem exists_isPsiAutoreducibleSet_of_isHyperCototal {A : Set ℕ} (hA : IsHyperCototal A) :
    ∃ Ψ : ℕ → Set ℕ → Bool, IsPsiAutoreducibleSet Ψ A := by
  classical
  rw [isHyperCototal_iff, hyperEnumerationReducible_def] at hA
  obtain ⟨W, _, hWA⟩ := hA
  refine ⟨fun n B ↦ decide (n ∈ hyperEnumOp W Bᶜ), fun n ↦ ?_⟩
  by_cases hn : n ∈ A
  · have hsub : Aᶜ ⊆ (A \ {n})ᶜ := Set.compl_subset_compl.mpr Set.sdiff_subset
    have hnW : n ∈ hyperEnumOp W (A \ {n})ᶜ := hyperEnumOp_mono_right W hsub (hWA.symm ▸ hn)
    simp [hn, hnW]
  · have hdiff : A \ {n} = A := Set.sdiff_singleton_eq_self hn
    have hnW : n ∉ hyperEnumOp W (A \ {n})ᶜ := by
      rw [hdiff, hWA]; exact hn
    rw [decide_eq_false_iff_not.mpr hn, eq_comm, decide_eq_false_iff_not]
    exact hnW

/-! ### Coanalytic ($\Pi^1_1$) measurability and Lemma 2.6 -/

private lemma isClosed_ceHyperEnumOp_witness (e x n u : ℕ) :
    IsClosed {p : (ℕ → Bool) × (ℕ → ℕ) |
      Nat.pair (encode (prefixWord p.2 n)) (Nat.pair x u) ∈ ceSet e →
        ¬ ((Finset.equivBitIndices u : Set ℕ) ⊆ (seqToSet p.1)ᶜ)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨X, f⟩ hp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Classical.not_imp, not_not] at hp
  let U₁ : Set (ℕ → Bool) :=
    ⋂ k ∈ Finset.equivBitIndices u, (fun Y : ℕ → Bool ↦ Y k) ⁻¹' ({false} : Set Bool)
  let U₂ : Set (ℕ → ℕ) := PiNat.wordCylinder (prefixWord f n)
  have hU₁open : IsOpen U₁ :=
    Finset.finite_toSet _ |>.isOpen_biInter fun k _ ↦
      (isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply k)
  have hU₂open : IsOpen U₂ := PiNat.isOpen_wordCylinder (prefixWord f n)
  have hXU₁ : X ∈ U₁ := by
    simp only [U₁, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    intro k hk
    have hkX : k ∈ (seqToSet X)ᶜ := hp.2 hk
    exact notMem_seqToSet.mp hkX
  have hfU₂ : f ∈ U₂ := prefixWord_self_mem_wordCylinder f n
  refine Filter.mem_of_superset ((hU₁open.prod hU₂open).mem_nhds ⟨hXU₁, hfU₂⟩) ?_
  rintro ⟨Y, g⟩ ⟨hYU₁, hgU₂⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Classical.not_imp, not_not]
  have hpref : prefixWord g n = prefixWord f n := by
    have hmem := mem_wordCylinder_iff_prefixWord.mp hgU₂
    rwa [length_prefixWord] at hmem
  refine ⟨hpref ▸ hp.1, fun k hk ↦ ?_⟩
  simp only [U₁, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hYU₁
  exact notMem_seqToSet.mpr (hYU₁ k hk)

/-- For every `e, x : ℕ`, the set `{X : ℕ → Bool | x ∈ ceHyperEnumOp e (seqToSet X)ᶜ}` is
coanalytic ($\Pi^1_1$) in Cantor space, so its complement is analytic (`MeasureTheory.AnalyticSet`).
-/
theorem analyticSet_compl_setOf_mem_ceHyperEnumOp_compl (e x : ℕ) :
    MeasureTheory.AnalyticSet {X : ℕ → Bool | x ∈ ceHyperEnumOp e (seqToSet X)ᶜ}ᶜ := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let _ : MetricSpace (ℕ → ℕ) := PiNat.metricSpaceNatNat
  let F : Set ((ℕ → Bool) × (ℕ → ℕ)) :=
    ⋂ (n : ℕ) (u : ℕ), {p : (ℕ → Bool) × (ℕ → ℕ) |
      Nat.pair (encode (prefixWord p.2 n)) (Nat.pair x u) ∈ ceSet e →
        ¬ ((Finset.equivBitIndices u : Set ℕ) ⊆ (seqToSet p.1)ᶜ)}
  have hFclosed : IsClosed F :=
    isClosed_iInter fun n ↦ isClosed_iInter fun u ↦ isClosed_ceHyperEnumOp_witness e x n u
  have hproj : Prod.fst '' F = {X : ℕ → Bool | x ∈ ceHyperEnumOp e (seqToSet X)ᶜ}ᶜ := by
    ext X
    simp only [Set.mem_image, F, Set.mem_iInter, Set.mem_ofPred_eq, Prod.exists, exists_and_right,
      exists_eq_right, Set.mem_compl_iff, mem_ceHyperEnumOp]
    push Not
    rfl
  rw [← hproj]
  exact hFclosed.analyticSet.image_of_continuous continuous_fst

/-- For every `e : ℕ`, the set `{X : ℕ → Bool | seqToSet X = ceHyperEnumOp e (seqToSet X)ᶜ}` is a
difference of $\Pi^1_1$ sets and hence `NullMeasurableSet` with respect to `fairCoinMeasure`. -/
theorem nullMeasurableSet_setOf_seqToSet_eq_ceHyperEnumOp_compl (e : ℕ) :
    MeasureTheory.NullMeasurableSet
      {X : ℕ → Bool | seqToSet X = ceHyperEnumOp e (seqToSet X)ᶜ} fairCoinMeasure := by
  have heq : {X : ℕ → Bool | seqToSet X = ceHyperEnumOp e (seqToSet X)ᶜ} =
      ⋂ x : ℕ,
        (({X : ℕ → Bool | X x = true} ∩ {X : ℕ → Bool | x ∈ ceHyperEnumOp e (seqToSet X)ᶜ}) ∪
          ({X : ℕ → Bool | X x = false} ∩
            {X : ℕ → Bool | x ∈ ceHyperEnumOp e (seqToSet X)ᶜ}ᶜ)) := by
    ext X
    simp only [Set.ext_iff, mem_seqToSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union,
      Set.mem_inter_iff, Set.mem_compl_iff]
    refine forall_congr' fun x ↦ ?_
    cases hX : X x <;> simp
  rw [heq]
  refine MeasureTheory.NullMeasurableSet.iInter fun x ↦ ?_
  have htrue : MeasureTheory.NullMeasurableSet {X : ℕ → Bool | X x = true} fairCoinMeasure :=
    (isClosed_singleton.preimage (continuous_apply x)).nullMeasurableSet
  have hfalse : MeasureTheory.NullMeasurableSet {X : ℕ → Bool | X x = false} fairCoinMeasure :=
    (isClosed_singleton.preimage (continuous_apply x)).nullMeasurableSet
  have hcompl : MeasureTheory.NullMeasurableSet
      {X : ℕ → Bool | x ∈ ceHyperEnumOp e (seqToSet X)ᶜ}ᶜ fairCoinMeasure :=
    (analyticSet_compl_setOf_mem_ceHyperEnumOp_compl e x).nullMeasurableSet fairCoinMeasure
  have hmem : MeasureTheory.NullMeasurableSet
      {X : ℕ → Bool | x ∈ ceHyperEnumOp e (seqToSet X)ᶜ} fairCoinMeasure := by
    simpa using hcompl.compl
  exact (htrue.inter hmem).union (hfalse.inter hcompl)

/-- **Lemma 2.6 (`\label{Cor_mea}`, hyper-cototal sets)**: The class of hyper-cototal sets in
Cantor space has fair-coin measure `0`. -/
theorem fairCoinMeasure_hyperCototal_eq_zero :
    fairCoinMeasure {X : ℕ → Bool | IsHyperCototal (seqToSet X)} = 0 := by
  have hunion : {X : ℕ → Bool | IsHyperCototal (seqToSet X)} =
      ⋃ e : ℕ, {X : ℕ → Bool | seqToSet X = ceHyperEnumOp e (seqToSet X)ᶜ} := by
    ext X
    simp only [Set.mem_ofPred_eq, isHyperCototal_iff,
      hyperEnumerationReducible_iff_exists_ceHyperEnumOp, Set.mem_iUnion, eq_comm]
  rw [hunion, MeasureTheory.measure_iUnion_null_iff]
  intro e
  classical
  refine fairCoinMeasure_eq_zero_of_isPsiAutoreducible
    (fun n Z ↦ decide (n ∈ ceHyperEnumOp e (seqToSet Z)ᶜ))
    (nullMeasurableSet_setOf_seqToSet_eq_ceHyperEnumOp_compl e) ?_
  intro X hX n
  have hX' : seqToSet X = ceHyperEnumOp e (seqToSet X)ᶜ := hX
  dsimp only
  rw [seqToSet_clearBit]
  by_cases hn : n ∈ seqToSet X
  · have hxt : X n = true := hn
    have hsub : (seqToSet X)ᶜ ⊆ (seqToSet X \ {n})ᶜ :=
      Set.compl_subset_compl.mpr Set.sdiff_subset
    rw [hX'] at hn
    have hnW : n ∈ ceHyperEnumOp e (seqToSet X \ {n})ᶜ := by
      rw [ceHyperEnumOp_apply] at hn ⊢
      exact hyperEnumOp_mono_right (ceSet e) hsub hn
    simp [hxt, hnW]
  · have hxf : X n = false := notMem_seqToSet.mp hn
    have hdiff : seqToSet X \ {n} = seqToSet X := Set.sdiff_singleton_eq_self hn
    have hnW : n ∉ ceHyperEnumOp e (seqToSet X \ {n})ᶜ := by
      rw [hdiff, ← hX']; exact hn
    rw [hxf, eq_comm, decide_eq_false_iff_not]
    exact hnW

/-- Set-theoretic form of Lemma 2.6:
`setMeasure {A : Set ℕ | IsHyperCototal A} = 0`. -/
theorem setMeasure_hyperCototal_eq_zero :
    setMeasure {A : Set ℕ | IsHyperCototal A} = 0 := by
  rw [setMeasure_def, image_setToSeq_eq_preimage_seqToSet]
  exact fairCoinMeasure_hyperCototal_eq_zero

/-- **Lemma 2.6 (`\label{Cor_mea}`, hyper-cototal e-degrees)**: The class of sets of hyper-cototal
enumeration degree has fair-coin measure `0`. -/
theorem fairCoinMeasure_hyperCototalEDegree_eq_zero :
    fairCoinMeasure {X : ℕ → Bool | HasHyperCototalEDegree (seqToSet X)} = 0 :=
  MeasureTheory.measure_mono_null
    (fun _ hX ↦ isHyperCototal_of_hasHyperCototalEDegree hX)
    fairCoinMeasure_hyperCototal_eq_zero

/-- **Lemma 2.6 (`\label{Cor_mea}`, cototal e-degrees)**: Unconditionally under standard Lean
axioms, the class of sets of cototal enumeration degree has fair-coin measure `0`. -/
theorem fairCoinMeasure_cototalEDegree_eq_zero :
    fairCoinMeasure {X : ℕ → Bool | HasCototalEDegree (seqToSet X)} = 0 :=
  MeasureTheory.measure_mono_null
    (fun _ hX ↦ hasHyperCototalEDegree_of_hasCototalEDegree hX)
    fairCoinMeasure_hyperCototalEDegree_eq_zero

end Papers.arxiv_2402_08247
