module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, Oleg Verbitsky, Maksim
   Zhukovskii, "New Bounds for the Optimal Density of Covering Single-Insertion Codes via the
   Turán Density", arXiv:2409.06425 (v3), https://arxiv.org/abs/2409.06425, DOI:
   https://doi.org/10.1109/tit.2025.3557393. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Covering Insertion Codes: Core Definitions, Analytic Framework, and Discrete Bounds

This module establishes the foundational definitions, symmetry and deletion-lift API, pullback
lemmas, discrete optimal code size $S(n, k, r)$, asymptotic density $s(k, r)$, analytic
probability-space densities $s(X, k, r)$ and $s^\star(X, k, r)$, single-insertion ball size,
volume and packing lower bounds, the exact $r = 1$ case, and Grozea's optimal example
$S(3, 4, 3) = 12$ (including uniqueness up to alphabet permutation) from Oleg Pikhurko,
Oleg Verbitsky, and Maksim Zhukovskii, *New bounds for the optimal density of covering
single-insertion codes via the Turán density*
(`arXiv:2409.06425v3`, `cover-arxiv-3.tex`).

## Main declarations

- **Subsequence covering, symmetry, and deletion lifts**:
  - `Papers.arxiv_2409_06425.Covers`, `Papers.arxiv_2409_06425.SetCovers`,
    `Papers.arxiv_2409_06425.IsCoveringCode`
  - `Papers.arxiv_2409_06425.covers_iff_sublist_ofFn`,
    `Papers.arxiv_2409_06425.covers_succ_iff`
  - `Papers.arxiv_2409_06425.IsSymmetric`, `Papers.arxiv_2409_06425.symmClosure`,
    `Papers.arxiv_2409_06425.measure_symmClosure_le`,
    `Papers.arxiv_2409_06425.measureReal_symmClosure_le`
  - `Papers.arxiv_2409_06425.delLift`,
    `Papers.arxiv_2409_06425.isCoveringCode_succ_iff_iUnion_delLift`,
    `Papers.arxiv_2409_06425.measure_delLift`,
    `Papers.arxiv_2409_06425.measureReal_delLift`
- **Pullback lemmas**:
  - `Papers.arxiv_2409_06425.isCoveringCode_preimage_comp`
  - `Papers.arxiv_2409_06425.isSymmetric_preimage_comp`
- **Discrete optimal code size and limit density**:
  - `Papers.arxiv_2409_06425.minCoveringCard`,
    `Papers.arxiv_2409_06425.coveringDensity`,
    `Papers.arxiv_2409_06425.tendsto_minCoveringCard_div_pow`
- **Analytic probability-space code densities**:
  - `Papers.arxiv_2409_06425.unitIntervalMeasure`,
    `Papers.arxiv_2409_06425.analyticCoveringDensity`,
    `Papers.arxiv_2409_06425.symmAnalyticCoveringDensity`
  - `Papers.arxiv_2409_06425.analyticCoveringDensity_eq_sInf_measurableSet`,
    `Papers.arxiv_2409_06425.symmAnalyticCoveringDensity_eq_sInf_measurableSet`
- **Single-insertion ball size, volume/packing bounds, $r = 1$, and Grozea's example**:
  - `Papers.arxiv_2409_06425.card_covered_succ_eq`,
    `Papers.arxiv_2409_06425.volume_lower_bound_minCoveringCard`,
    `Papers.arxiv_2409_06425.inv_add_one_le_coveringDensity`
  - `Papers.arxiv_2409_06425.IsOnePacking`,
    `Papers.arxiv_2409_06425.maxPackingCard`,
    `Papers.arxiv_2409_06425.maxPackingCard_le_minCoveringCard`
  - `Papers.arxiv_2409_06425.minCoveringCard_one`,
    `Papers.arxiv_2409_06425.coveringDensity_one`
  - `Papers.arxiv_2409_06425.grozeaCode`,
    `Papers.arxiv_2409_06425.minCoveringCard_three_four_three`,
    `Papers.arxiv_2409_06425.grozeaCode_unique_of_card_eq_twelve`

## Source correspondence

- `\label{def:}` (Section 1, lines 118–130): `Covers`, `SetCovers`, `IsCoveringCode`,
  `minCoveringCard`.
- Grozea's Example (Section 1, lines 132–136): `grozeaCode`, `grozeaCode_card`,
  `isCoveringCode_grozeaCode`, `minCoveringCard_three_four_three`,
  `grozeaCode_unique_of_card_eq_twelve`.
- `\label{eq:S-s}` & `\label{lem:s}` (Section 1, lines 138–145; Section 2, lines 254–272):
  `coveringDensity`, `coveringDensity_le_div_pow`, `tendsto_minCoveringCard_div_pow`.
- Single-insertion ball size and volume lower bound (Section 1, lines 150–165):
  `card_covered_succ_eq`, `volume_lower_bound_minCoveringCard`, `inv_add_one_le_coveringDensity`.
- `\label{lem:f}` (Section 2, lines 242–252): `isCoveringCode_preimage_comp`.
- `\label{eq:s}` (Section 3, lines 277–293): `unitIntervalMeasure`, `analyticCoveringDensity`.
- Deletion lifts $C_i$ (Section 4, lines 399–406): `delLift`,
  `isCoveringCode_succ_iff_iUnion_delLift`, `measure_delLift`.
- `\label{eq:PS}` (Section 4, lines 469–477): `IsOnePacking`, `maxPackingCard`,
  `maxPackingCard_le_minCoveringCard`.
- `\label{lem:f-sym}` & symmetric analytic density $s^\star$ (Section 5, lines 499–510):
  `IsSymmetric`, `isSymmetric_preimage_comp`, `symmAnalyticCoveringDensity`.
- Symmetric closure $\overline{M}$ (Section 6, lines 728–733): `symmClosure`,
  `measure_symmClosure_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_06425

/-! ### 1. Subsequence covering, symmetry, and deletion lifts -/

/-- A sequence `x : Fin r → X` *covers* a sequence `a : Fin k → X` if `x` is a subsequence of `a`,
i.e., there exists a strictly increasing map `ι : Fin r ↪o Fin k` with `a ∘ ι = x`. -/
def Covers {X : Type*} {r k : ℕ} (x : Fin r → X) (a : Fin k → X) : Prop :=
  ∃ ι : Fin r ↪o Fin k, a ∘ ι = x

theorem covers_def {X : Type*} {r k : ℕ} (x : Fin r → X) (a : Fin k → X) :
    Covers x a ↔ ∃ ι : Fin r ↪o Fin k, a ∘ ι = x := Iff.rfl

/-- `x : Fin r → X` covers `a : Fin k → X` if and only if `List.ofFn x` is a sublist of
`List.ofFn a`. -/
theorem covers_iff_sublist_ofFn {X : Type*} {r k : ℕ} (x : Fin r → X) (a : Fin k → X) :
    Covers x a ↔ List.Sublist (List.ofFn x) (List.ofFn a) := by
  rw [covers_def, List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨ι, hι⟩
    refine ⟨(Fin.castOrderIso (List.length_ofFn (f := x))).toOrderEmbedding.trans
      (ι.trans (Fin.castOrderIso (List.length_ofFn (f := a)).symm).toOrderEmbedding), fun i ↦ ?_⟩
    have hi := congr_fun hι (Fin.cast (List.length_ofFn (f := x)) i)
    simpa [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply, Fin.cast] using hi.symm
  · rintro ⟨f, hf⟩
    refine ⟨(Fin.castOrderIso (List.length_ofFn (f := x)).symm).toOrderEmbedding.trans
      (f.trans (Fin.castOrderIso (List.length_ofFn (f := a))).toOrderEmbedding), funext fun i ↦ ?_⟩
    have hi := hf (Fin.cast (List.length_ofFn (f := x)).symm i)
    simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast] at hi
    simpa [Function.comp_apply, Fin.cast] using hi.symm

private lemma orderEmbedding_fin_succ_eq_succAbove {r : ℕ} (ι : Fin r ↪o Fin (r + 1)) :
    ∃ i : Fin (r + 1), ⇑ι = i.succAbove := by
  have hcard : (Finset.univ.image (fun j : Fin r ↦ ι j)).card = r := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
  have hlt : (Finset.univ.image (fun j : Fin r ↦ ι j)).card <
      (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [hcard, Finset.card_univ, Fintype.card_fin]; exact Nat.lt_succ_self r
  have hss : Finset.univ.image (fun j : Fin r ↦ ι j) ⊂ (Finset.univ : Finset (Fin (r + 1))) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset hss
  have hrange : Set.range (fun j : Fin r ↦ ι j) = Set.range i.succAbove := by
    have hsub : Finset.univ.image (fun j : Fin r ↦ ι j) ⊆ Finset.univ.erase i := fun y hy ↦
      Finset.mem_erase.mpr ⟨by rintro rfl; exact hi hy, Finset.mem_univ _⟩
    have heq : Finset.univ.image (fun j : Fin r ↦ ι j) = Finset.univ.erase i :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          hcard]; simp)
    rw [Fin.range_succAbove]
    ext y
    have hy : y ∈ Finset.univ.erase i ↔ ¬ y = i := by simp
    rw [Set.mem_compl_iff, Set.mem_singleton_iff, ← hy, ← heq, Set.mem_range, Finset.mem_image]
    simp
  refine ⟨i, funext fun j ↦ ?_⟩
  have hmono1 : StrictMono ι := ι.strictMono
  have hmono2 : StrictMono i.succAbove := i.strictMono_succAbove
  suffices h : ∀ (n : ℕ) (hn : n < r), ι ⟨n, hn⟩ = i.succAbove ⟨n, hn⟩ from h j.val j.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let j : Fin r := ⟨n, hn⟩
    have hb_mem : ι j ∈ Set.range i.succAbove := hrange ▸ Set.mem_range_self j
    obtain ⟨b, hb⟩ := hb_mem
    rcases lt_trichotomy b j with hlt' | rfl | hgt'
    · exact absurd (hmono1.injective (hb.symm.trans (ih b.val hlt' b.isLt).symm)) hlt'.ne'
    · exact hb.symm
    · have ha_mem : i.succAbove j ∈ Set.range (fun k : Fin r ↦ ι k) :=
        hrange.symm ▸ Set.mem_range_self j
      obtain ⟨a, ha⟩ := ha_mem
      have ha' : ι a = i.succAbove j := ha
      have haj : a < j := hmono1.lt_iff_lt.mp (by rw [ha', ← hb]; exact hmono2 hgt')
      exact absurd (hmono2.injective ((ih a.val haj a.isLt).symm.trans ha')) haj.ne

/-- For single-insertion (`k = r + 1`), `x` covers `a` if and only if deleting some coordinate `i`
from `a` yields `x`. -/
theorem covers_succ_iff {X : Type*} {r : ℕ} (x : Fin r → X) (a : Fin (r + 1) → X) :
    Covers x a ↔ ∃ i : Fin (r + 1), a ∘ i.succAbove = x := by
  rw [covers_def]
  exact ⟨fun ⟨ι, hι⟩ ↦ let ⟨i, hi⟩ := orderEmbedding_fin_succ_eq_succAbove ι; ⟨i, hi ▸ hι⟩,
    fun ⟨i, hi⟩ ↦ ⟨Fin.succAboveOrderEmb i, hi⟩⟩

/-- Covering is preserved by post-composition with any function `f : X → Y`. -/
theorem Covers.comp {X Y : Type*} {r k : ℕ} {x : Fin r → X} {a : Fin k → X}
    (f : X → Y) (h : Covers x a) : Covers (f ∘ x) (f ∘ a) :=
  let ⟨ι, hι⟩ := h; ⟨ι, by rw [Function.comp_assoc, hι]⟩

/-- A set `C ⊆ X^r` *covers* a set `A ⊆ X^k` if every sequence in `A` is covered by at least one
sequence in `C`. -/
def SetCovers {X : Type*} {r k : ℕ} (C : Set (Fin r → X)) (A : Set (Fin k → X)) : Prop :=
  ∀ a ∈ A, ∃ x ∈ C, Covers x a

theorem setCovers_def {X : Type*} {r k : ℕ} (C : Set (Fin r → X)) (A : Set (Fin k → X)) :
    SetCovers C A ↔ ∀ a ∈ A, ∃ x ∈ C, Covers x a := Iff.rfl

/-- A set `C ⊆ X^r` is a covering `(k - r)`-insertion code over `X` if `C` covers `X^k`. -/
def IsCoveringCode {X : Type*} (k r : ℕ) (C : Set (Fin r → X)) : Prop :=
  SetCovers C (Set.univ : Set (Fin k → X))

theorem isCoveringCode_def {X : Type*} (k r : ℕ) (C : Set (Fin r → X)) :
    IsCoveringCode k r C ↔ SetCovers C (Set.univ : Set (Fin k → X)) := Iff.rfl

@[simp, grind =]
theorem isCoveringCode_iff {X : Type*} (k r : ℕ) (C : Set (Fin r → X)) :
    IsCoveringCode k r C ↔ ∀ a : Fin k → X, ∃ x ∈ C, Covers x a := by
  simp [IsCoveringCode, SetCovers]

theorem IsCoveringCode.mono {X : Type*} {k r : ℕ} {C D : Set (Fin r → X)}
    (hC : IsCoveringCode k r C) (hCD : C ⊆ D) : IsCoveringCode k r D :=
  (isCoveringCode_iff k r D).mpr fun a ↦
    let ⟨x, hxC, hxa⟩ := (isCoveringCode_iff k r C).mp hC a; ⟨x, hCD hxC, hxa⟩

/-- The full space `Set.univ : Set (Fin r → X)` is a covering code whenever `r ≤ k`. -/
theorem isCoveringCode_univ {X : Type*} {k r : ℕ} (hrk : r ≤ k) :
    IsCoveringCode k r (Set.univ : Set (Fin r → X)) :=
  (isCoveringCode_iff k r _).mpr fun a ↦
    ⟨a ∘ Fin.castLEOrderEmb hrk, Set.mem_univ _, Fin.castLEOrderEmb hrk, rfl⟩

/-- A set `C ⊆ X^r` is *symmetric* if it is closed under all coordinate permutations
`σ : Equiv.Perm (Fin r)`. -/
def IsSymmetric {X : Type*} {r : ℕ} (C : Set (Fin r → X)) : Prop :=
  ∀ σ : Equiv.Perm (Fin r), ∀ x ∈ C, x ∘ σ ∈ C

theorem isSymmetric_def {X : Type*} {r : ℕ} (C : Set (Fin r → X)) :
    IsSymmetric C ↔ ∀ σ : Equiv.Perm (Fin r), ∀ x ∈ C, x ∘ σ ∈ C := Iff.rfl

theorem isSymmetric_iff {X : Type*} {r : ℕ} (C : Set (Fin r → X)) :
    IsSymmetric C ↔ ∀ σ : Equiv.Perm (Fin r), ∀ x ∈ C, x ∘ σ ∈ C := Iff.rfl

@[simp]
theorem isSymmetric_univ {X : Type*} {r : ℕ} :
    IsSymmetric (Set.univ : Set (Fin r → X)) :=
  fun _ _ _ ↦ Set.mem_univ _

/-- The symmetric closure of `M ⊆ X^r`: the inclusion-minimal symmetric superset of `M`,
consisting of all coordinate permutations of elements of `M`. -/
def symmClosure {X : Type*} {r : ℕ} (M : Set (Fin r → X)) : Set (Fin r → X) :=
  {x | ∃ σ : Equiv.Perm (Fin r), x ∘ σ ∈ M}

theorem symmClosure_def {X : Type*} {r : ℕ} (M : Set (Fin r → X)) :
    symmClosure M = {x | ∃ σ : Equiv.Perm (Fin r), x ∘ σ ∈ M} := rfl

@[simp, grind =]
theorem mem_symmClosure_iff {X : Type*} {r : ℕ} {M : Set (Fin r → X)} {x : Fin r → X} :
    x ∈ symmClosure M ↔ ∃ σ : Equiv.Perm (Fin r), x ∘ σ ∈ M := Iff.rfl

theorem subset_symmClosure {X : Type*} {r : ℕ} (M : Set (Fin r → X)) : M ⊆ symmClosure M :=
  fun _ hx ↦ ⟨1, by simpa using hx⟩

theorem isSymmetric_symmClosure {X : Type*} {r : ℕ} (M : Set (Fin r → X)) :
    IsSymmetric (symmClosure M) := fun σ _ ⟨τ, hτ⟩ ↦
  ⟨σ⁻¹ * τ, by simpa [Function.comp_def] using hτ⟩

theorem symmClosure_subset_iff {X : Type*} {r : ℕ} {M S : Set (Fin r → X)}
    (hS : IsSymmetric S) : symmClosure M ⊆ S ↔ M ⊆ S :=
  ⟨(subset_symmClosure M).trans, fun hMS _ ⟨σ, hσ⟩ ↦ by
    simpa [Function.comp_def] using hS σ⁻¹ _ (hMS hσ)⟩

theorem symmClosure_eq_iUnion {X : Type*} {r : ℕ} (M : Set (Fin r → X)) :
    symmClosure M = ⋃ σ : Equiv.Perm (Fin r), (fun x : Fin r → X ↦ x ∘ σ) ⁻¹' M := by
  ext x; simp [mem_symmClosure_iff]

theorem symmClosure_mono {X : Type*} {r : ℕ} {M N : Set (Fin r → X)} (h : M ⊆ N) :
    symmClosure M ⊆ symmClosure N := fun _ ⟨σ, hσ⟩ ↦ ⟨σ, h hσ⟩

theorem isCoveringCode_symmClosure {X : Type*} {k r : ℕ} {M : Set (Fin r → X)}
    (hM : IsCoveringCode k r M) : IsCoveringCode k r (symmClosure M) :=
  hM.mono (subset_symmClosure M)

private lemma measurable_comp_perm {X : Type*} [MeasurableSpace X] {r : ℕ}
    (σ : Equiv.Perm (Fin r)) : Measurable (fun x : Fin r → X ↦ x ∘ σ) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)

private lemma coe_piCongrLeft_symm_eq {X : Type*} [MeasurableSpace X] {r : ℕ}
    (σ : Equiv.Perm (Fin r)) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ X) σ.symm : (Fin r → X) → (Fin r → X)) =
      fun x ↦ x ∘ σ := funext fun _ ↦ funext fun _ ↦ by
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

private lemma measurePreserving_comp_perm {X : Type*} [MeasurableSpace X] {r : ℕ}
    (μ : Measure X) [SigmaFinite μ] (σ : Equiv.Perm (Fin r)) :
    MeasurePreserving (fun x : Fin r → X ↦ x ∘ σ)
      (Measure.pi fun _ : Fin r ↦ μ) (Measure.pi fun _ : Fin r ↦ μ) := by
  simpa only [coe_piCongrLeft_symm_eq σ] using
    measurePreserving_piCongrLeft (α := fun _ : Fin r ↦ X) (fun _ : Fin r ↦ μ) σ.symm

theorem measurableSet_symmClosure {X : Type*} [MeasurableSpace X] {r : ℕ}
    {M : Set (Fin r → X)} (hM : MeasurableSet M) : MeasurableSet (symmClosure M) := by
  rw [symmClosure_eq_iUnion]
  exact MeasurableSet.iUnion fun σ ↦ hM.preimage (measurable_comp_perm σ)

theorem nullMeasurableSet_symmClosure {X : Type*} [MeasurableSpace X] {r : ℕ}
    {μ : Measure X} [SigmaFinite μ] {M : Set (Fin r → X)}
    (hM : NullMeasurableSet M (Measure.pi fun _ : Fin r ↦ μ)) :
    NullMeasurableSet (symmClosure M) (Measure.pi fun _ : Fin r ↦ μ) := by
  rw [symmClosure_eq_iUnion]
  exact NullMeasurableSet.iUnion fun σ ↦
    hM.preimage (measurePreserving_comp_perm μ σ).quasiMeasurePreserving

/-- The product measure of the symmetric closure of `M` is at most `r! * μ^r(M)`. -/
theorem measure_symmClosure_le {X : Type*} [MeasurableSpace X] {r : ℕ}
    (μ : Measure X) [SigmaFinite μ] (M : Set (Fin r → X)) :
    (Measure.pi fun _ : Fin r ↦ μ) (symmClosure M) ≤
      (r.factorial : ENNReal) * (Measure.pi fun _ : Fin r ↦ μ) M := by
  rw [symmClosure_eq_iUnion]
  calc
    (Measure.pi fun _ : Fin r ↦ μ) (⋃ σ : Equiv.Perm (Fin r), (fun x ↦ x ∘ σ) ⁻¹' M)
        ≤ ∑' σ : Equiv.Perm (Fin r), (Measure.pi fun _ : Fin r ↦ μ) ((fun x ↦ x ∘ σ) ⁻¹' M) :=
          measure_iUnion_le _
    _ = ∑ σ : Equiv.Perm (Fin r), (Measure.pi fun _ : Fin r ↦ μ) ((fun x ↦ x ∘ σ) ⁻¹' M) :=
          tsum_fintype _
    _ = ∑ _σ : Equiv.Perm (Fin r), (Measure.pi fun _ : Fin r ↦ μ) M := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have hemb := (MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ X) σ.symm).measurableEmbedding
          rw [coe_piCongrLeft_symm_eq σ] at hemb
          exact (measurePreserving_comp_perm μ σ).measure_preimage_emb hemb M
    _ = (r.factorial : ENNReal) * (Measure.pi fun _ : Fin r ↦ μ) M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Real-valued version of `measure_symmClosure_le` for finite measures. -/
theorem measureReal_symmClosure_le {X : Type*} [MeasurableSpace X] {r : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] (M : Set (Fin r → X)) :
    (Measure.pi fun _ : Fin r ↦ μ).real (symmClosure M) ≤
      (r.factorial : ℝ) * (Measure.pi fun _ : Fin r ↦ μ).real M := by
  have hfin : ((r.factorial : ENNReal) * (Measure.pi fun _ : Fin r ↦ μ) M) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  have htoReal := ENNReal.toReal_mono hfin (measure_symmClosure_le μ M)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
  simpa only [measureReal_def] using htoReal

/-- The `i`-th deletion lift `C_i ⊆ X^{r+1}` of `C ⊆ X^r`: all `(r + 1)`-tuples whose
subsequence obtained by deleting coordinate `i` lies in `C`. -/
def delLift {X : Type*} {r : ℕ} (i : Fin (r + 1)) (C : Set (Fin r → X)) :
    Set (Fin (r + 1) → X) :=
  {x | x ∘ i.succAbove ∈ C}

theorem delLift_def {X : Type*} {r : ℕ} (i : Fin (r + 1)) (C : Set (Fin r → X)) :
    delLift i C = {x | x ∘ i.succAbove ∈ C} := rfl

@[simp, grind =]
theorem mem_delLift_iff {X : Type*} {r : ℕ} {i : Fin (r + 1)} {C : Set (Fin r → X)}
    {x : Fin (r + 1) → X} :
    x ∈ delLift i C ↔ x ∘ i.succAbove ∈ C := Iff.rfl

/-- `C ⊆ X^r` is a single-insertion covering code if and only if the union of its `r + 1` deletion
lifts covers `X^{r+1}`. -/
theorem isCoveringCode_succ_iff_iUnion_delLift {X : Type*} {r : ℕ} (C : Set (Fin r → X)) :
    IsCoveringCode (r + 1) r C ↔ ⋃ i : Fin (r + 1), delLift i C = Set.univ := by
  rw [isCoveringCode_iff, Set.eq_univ_iff_forall]
  constructor
  · intro h a
    obtain ⟨x, hxC, hxa⟩ := h a
    obtain ⟨i, rfl⟩ := (covers_succ_iff x a).mp hxa
    exact Set.mem_iUnion.mpr ⟨i, hxC⟩
  · intro h a
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h a)
    exact ⟨a ∘ i.succAbove, hi, (covers_succ_iff _ _).mpr ⟨i, rfl⟩⟩

private lemma measurable_comp_succAbove {X : Type*} [MeasurableSpace X] {r : ℕ}
    (i : Fin (r + 1)) : Measurable (fun x : Fin (r + 1) → X ↦ x ∘ i.succAbove) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)

private lemma measurePreserving_comp_succAbove {X : Type*} [MeasurableSpace X] {r : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin (r + 1)) :
    MeasurePreserving (fun x : Fin (r + 1) → X ↦ x ∘ i.succAbove)
      (Measure.pi fun _ : Fin (r + 1) ↦ μ) (Measure.pi fun _ : Fin r ↦ μ) := by
  have hcomp := (MeasureTheory.measurePreserving_snd (μ := μ)
    (ν := Measure.pi fun _ : Fin r ↦ μ)).comp
      (measurePreserving_piFinSuccAbove (α := fun _ : Fin (r + 1) ↦ X) (fun _ : Fin (r + 1) ↦ μ) i)
  have hfun : (Prod.snd ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ X) i)) =
      (fun x : Fin (r + 1) → X ↦ x ∘ i.succAbove) := funext fun _ ↦ funext fun _ ↦ rfl
  simpa only [hfun] using hcomp

theorem measurableSet_delLift {X : Type*} [MeasurableSpace X] {r : ℕ}
    (i : Fin (r + 1)) {C : Set (Fin r → X)} (hC : MeasurableSet C) :
    MeasurableSet (delLift i C) :=
  hC.preimage (measurable_comp_succAbove i)

theorem nullMeasurableSet_delLift {X : Type*} [MeasurableSpace X] {r : ℕ}
    {μ : Measure X} [IsProbabilityMeasure μ] (i : Fin (r + 1)) {C : Set (Fin r → X)}
    (hC : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ)) :
    NullMeasurableSet (delLift i C) (Measure.pi fun _ : Fin (r + 1) ↦ μ) :=
  hC.preimage (measurePreserving_comp_succAbove μ i).quasiMeasurePreserving

/-- Each deletion lift `delLift i C` has the same product probability measure as `C`. -/
theorem measure_delLift {X : Type*} [MeasurableSpace X] {r : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin (r + 1)) {C : Set (Fin r → X)}
    (hC : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ)) :
    (Measure.pi fun _ : Fin (r + 1) ↦ μ) (delLift i C) =
      (Measure.pi fun _ : Fin r ↦ μ) C :=
  (measurePreserving_comp_succAbove μ i).measure_preimage hC

/-- Real-valued version of `measure_delLift`. -/
theorem measureReal_delLift {X : Type*} [MeasurableSpace X] {r : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin (r + 1)) {C : Set (Fin r → X)}
    (hC : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ)) :
    (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (delLift i C) =
      (Measure.pi fun _ : Fin r ↦ μ).real C := by
  simp only [measureReal_def, measure_delLift μ i hC]

/-! ### 2. Pullback lemmas -/

/-- Pullback of a covering `(k - r)`-insertion code under any map `f : Y → X` is a covering
`(k - r)`-insertion code over `Y`. -/
theorem isCoveringCode_preimage_comp {X Y : Type*} {k r : ℕ} {C : Set (Fin r → X)}
    (hC : IsCoveringCode k r C) (f : Y → X) :
    IsCoveringCode k r ((fun y : Fin r → Y ↦ f ∘ y) ⁻¹' C) := by
  rw [isCoveringCode_iff] at hC ⊢
  intro a
  obtain ⟨x, hxC, ι, hι⟩ := hC (f ∘ a)
  exact ⟨a ∘ ι, by change f ∘ (a ∘ ι) ∈ C; rw [← Function.comp_assoc, hι]; exact hxC, ι, rfl⟩

/-- Pullback of a symmetric set `C ⊆ X^r` under any map `f : Y → X` is symmetric. -/
theorem isSymmetric_preimage_comp {X Y : Type*} {r : ℕ} {C : Set (Fin r → X)}
    (hC : IsSymmetric C) (f : Y → X) :
    IsSymmetric ((fun y : Fin r → Y ↦ f ∘ y) ⁻¹' C) := fun σ y hy ↦ by
  change f ∘ (y ∘ σ) ∈ C; rw [← Function.comp_assoc]; exact hC σ (f ∘ y) hy

/-! ### 3. Discrete optimal code size `S(n, k, r)` and limit density `s(k, r)` -/

/-- The minimum cardinality `S(n, k, r)` of a covering `(k - r)`-insertion code over the
`n`-symbol alphabet `Fin n`. -/
noncomputable def minCoveringCard (n k r : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ C : Finset (Fin r → Fin n),
    IsCoveringCode k r (C : Set (Fin r → Fin n)) ∧ C.card = m}

theorem minCoveringCard_def (n k r : ℕ) :
    minCoveringCard n k r =
      sInf {m : ℕ | ∃ C : Finset (Fin r → Fin n),
        IsCoveringCode k r (C : Set (Fin r → Fin n)) ∧ C.card = m} := rfl

theorem minCoveringCard_le_card {n k r : ℕ} {C : Finset (Fin r → Fin n)}
    (hC : IsCoveringCode k r (C : Set (Fin r → Fin n))) :
    minCoveringCard n k r ≤ C.card := Nat.sInf_le ⟨C, hC, rfl⟩

/-- When `r ≤ k`, the minimum covering code cardinality `minCoveringCard n k r` is attained by
some covering code `C : Finset (Fin r → Fin n)`. -/
theorem exists_isCoveringCode_card_eq_minCoveringCard {n k r : ℕ} (hrk : r ≤ k) :
    ∃ C : Finset (Fin r → Fin n),
      IsCoveringCode k r (C : Set (Fin r → Fin n)) ∧ C.card = minCoveringCard n k r :=
  Nat.sInf_mem (s := {m : ℕ | ∃ C : Finset (Fin r → Fin n),
      IsCoveringCode k r (C : Set (Fin r → Fin n)) ∧ C.card = m})
    ⟨(Finset.univ : Finset (Fin r → Fin n)).card, Finset.univ, by
      simpa using isCoveringCode_univ (X := Fin n) hrk, rfl⟩

theorem minCoveringCard_le_pow {n k r : ℕ} (hrk : r ≤ k) :
    minCoveringCard n k r ≤ n ^ r := by
  simpa [Fintype.card_pi, Fintype.card_fin] using
    minCoveringCard_le_card (C := (Finset.univ : Finset (Fin r → Fin n)))
      (by simpa using isCoveringCode_univ (X := Fin n) hrk)

theorem minCoveringCard_pos {n k r : ℕ} (hn : 1 ≤ n) (hrk : r ≤ k) :
    0 < minCoveringCard n k r := by
  obtain ⟨C, hC, hcard⟩ := exists_isCoveringCode_card_eq_minCoveringCard (n := n) hrk
  rw [← hcard, Finset.card_pos]
  obtain ⟨x, hxC, _⟩ := (isCoveringCode_iff k r _).mp hC (fun _ ↦ ⟨0, hn⟩)
  exact ⟨x, hxC⟩

/-- The asymptotic optimal covering density `s(k, r) = inf_{n ≥ 1} S(n, k, r) / n^r`. -/
noncomputable def coveringDensity (k r : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ n : ℕ, 1 ≤ n ∧ d = (minCoveringCard n k r : ℝ) / (n : ℝ) ^ r}

theorem coveringDensity_def (k r : ℕ) :
    coveringDensity k r =
      sInf {d : ℝ | ∃ n : ℕ, 1 ≤ n ∧ d = (minCoveringCard n k r : ℝ) / (n : ℝ) ^ r} := rfl

private lemma coveringDensity_bddBelow (k r : ℕ) :
    BddBelow {d : ℝ | ∃ n : ℕ, 1 ≤ n ∧ d = (minCoveringCard n k r : ℝ) / (n : ℝ) ^ r} :=
  ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ by positivity⟩

private lemma coveringDensity_nonempty (k r : ℕ) :
    {d : ℝ | ∃ n : ℕ, 1 ≤ n ∧ d = (minCoveringCard n k r : ℝ) / (n : ℝ) ^ r}.Nonempty :=
  ⟨(minCoveringCard 1 k r : ℝ) / ((1 : ℕ) : ℝ) ^ r, 1, le_rfl, rfl⟩

theorem coveringDensity_nonneg (k r : ℕ) : 0 ≤ coveringDensity k r :=
  le_csInf (coveringDensity_nonempty k r) fun _ ⟨_, _, h⟩ ↦ h ▸ by positivity

theorem coveringDensity_le_div_pow {k r n : ℕ} (hn : 1 ≤ n) :
    coveringDensity k r ≤ (minCoveringCard n k r : ℝ) / (n : ℝ) ^ r :=
  csInf_le (coveringDensity_bddBelow k r) ⟨n, hn, rfl⟩

theorem coveringDensity_le_one {k r : ℕ} (hrk : r ≤ k) : coveringDensity k r ≤ 1 := by
  have h1 := coveringDensity_le_div_pow (k := k) (r := r) (n := 1) le_rfl
  have hle : (minCoveringCard 1 k r : ℝ) ≤ 1 := by
    exact_mod_cast (by simpa using minCoveringCard_le_pow (n := 1) hrk : minCoveringCard 1 k r ≤ 1)
  simpa using h1.trans (by simpa using hle)

private lemma card_fiber_mod_le {m n : ℕ} (hn : 0 < n) (a : Fin n) :
    (Finset.univ.filter (fun y : Fin m ↦ (⟨y.val % n, Nat.mod_lt _ hn⟩ : Fin n) = a)).card ≤
      m / n + 1 := by
  let g : Fin m → Fin (m / n + 1) := fun y ↦
    ⟨y.val / n, Nat.lt_succ_of_le (Nat.div_le_div_right y.isLt.le)⟩
  have hinj : Set.InjOn g
      ↑(Finset.univ.filter (fun y : Fin m ↦ (⟨y.val % n, Nat.mod_lt _ hn⟩ : Fin n) = a)) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, g] at hy₁ hy₂ hEq
    apply Fin.ext
    have h1 := Nat.div_add_mod y₁.val n
    have h2 := Nat.div_add_mod y₂.val n
    rw [hEq, hy₁, ← hy₂] at h1
    omega
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hinj

private lemma minCoveringCard_le_div_add_one_pow_mul {m n k r : ℕ} (hn : 1 ≤ n) (hrk : r ≤ k) :
    minCoveringCard m k r ≤ (m / n + 1) ^ r * minCoveringCard n k r := by
  classical
  have hn0 : 0 < n := hn
  obtain ⟨C, hC, hCcard⟩ := exists_isCoveringCode_card_eq_minCoveringCard (n := n) hrk
  let f : Fin m → Fin n := fun y ↦ ⟨y.val % n, Nat.mod_lt _ hn0⟩
  let D : Finset (Fin r → Fin m) := Finset.univ.filter (fun y ↦ f ∘ y ∈ C)
  have hDcov : IsCoveringCode k r (D : Set (Fin r → Fin m)) := by
    have hDeq : (D : Set (Fin r → Fin m)) = (fun y : Fin r → Fin m ↦ f ∘ y) ⁻¹' (C : Set _) := by
      ext y; simp [D]
    rw [hDeq]; exact isCoveringCode_preimage_comp hC f
  have hDcard : D.card ≤ (m / n + 1) ^ r * C.card := by
    have hDeq : D = C.biUnion
        (fun x ↦ Finset.univ.filter (fun y : Fin r → Fin m ↦ f ∘ y = x)) := by
      ext y; simp [D]
    rw [hDeq]
    calc
      (C.biUnion fun x ↦ Finset.univ.filter (fun y : Fin r → Fin m ↦ f ∘ y = x)).card
          ≤ ∑ x ∈ C, (Finset.univ.filter (fun y : Fin r → Fin m ↦ f ∘ y = x)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ C, (m / n + 1) ^ r := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hfib : Finset.univ.filter (fun y : Fin r → Fin m ↦ f ∘ y = x) =
                Fintype.piFinset
                  (fun i : Fin r ↦ Finset.univ.filter (fun y : Fin m ↦ f y = x i)) := by
              ext y; simp [Fintype.mem_piFinset, funext_iff]
            rw [hfib, Fintype.card_piFinset]
            calc
              ∏ i : Fin r, (Finset.univ.filter (fun y : Fin m ↦ f y = x i)).card
                  ≤ ∏ _i : Fin r, (m / n + 1) :=
                    Finset.prod_le_prod fun i _ ↦ card_fiber_mod_le hn0 (x i)
              _ = (m / n + 1) ^ r := by simp
      _ = (m / n + 1) ^ r * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact (minCoveringCard_le_card hDcov).trans (hCcard ▸ hDcard)

/-- For all integers `0 < r < k`, the optimal covering code density `S(n, k, r) / n^r`
converges to `s(k, r)` as `n → ∞`. -/
theorem tendsto_minCoveringCard_div_pow {k r : ℕ} (hr : 0 < r) (hrk : r < k) :
    Tendsto (fun n : ℕ ↦ (minCoveringCard n k r : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 (coveringDensity k r)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let u : ℕ → ℝ := fun n ↦ (minCoveringCard n k (r + 1) : ℝ) / (n : ℝ) ^ (r + 1)
  have hrk_le : r + 1 ≤ k := hrk.le
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, Filter.eventually_map.mpr <| Filter.Eventually.of_forall fun _ ↦
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) (r + 1))⟩
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (r + 1) := pow_pos hn_pos (r + 1)
    change (minCoveringCard n k (r + 1) : ℝ) / (n : ℝ) ^ (r + 1) ≤ 1
    rw [div_le_one hpow_pos]
    exact_mod_cast minCoveringCard_le_pow (n := n) hrk_le
  have hliminf : coveringDensity k (r + 1) ≤ liminf u atTop :=
    le_liminf_of_le hbdd_above.isCoboundedUnder_ge <|
      (Filter.eventually_ge_atTop 1).mono fun _ hn ↦ coveringDensity_le_div_pow hn
  have hlimsup : limsup u atTop ≤ coveringDensity k (r + 1) := by
    refine le_csInf (coveringDensity_nonempty k (r + 1)) ?_
    rintro d ⟨n, hn, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hbound : ∀ᶠ m : ℕ in atTop,
        u m ≤ (((m : ℝ) / (n : ℝ) + 1) / (m : ℝ)) ^ (r + 1) *
          (minCoveringCard n k (r + 1) : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ (r + 1) := pow_pos hm_pos (r + 1)
      have hcard : (minCoveringCard m k (r + 1) : ℝ) ≤
          ((m / n + 1 : ℕ) : ℝ) ^ (r + 1) * (minCoveringCard n k (r + 1) : ℝ) := by
        exact_mod_cast minCoveringCard_le_div_add_one_pow_mul (m := m) hn hrk_le
      have hdiv1 : ((m / n + 1 : ℕ) : ℝ) ≤ (m : ℝ) / (n : ℝ) + 1 := by
        have hdiv : ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / (n : ℝ) := Nat.cast_div_le (m := m) (n := n)
        push_cast; linarith
      calc
        u m = (minCoveringCard m k (r + 1) : ℝ) / (m : ℝ) ^ (r + 1) := rfl
        _ ≤ (((m / n + 1 : ℕ) : ℝ) ^ (r + 1) * (minCoveringCard n k (r + 1) : ℝ)) /
              (m : ℝ) ^ (r + 1) :=
            div_le_div_of_nonneg_right hcard hm_pow_pos.le
        _ ≤ (((m : ℝ) / (n : ℝ) + 1) ^ (r + 1) * (minCoveringCard n k (r + 1) : ℝ)) /
              (m : ℝ) ^ (r + 1) := by
            gcongr
        _ = (((m : ℝ) / (n : ℝ) + 1) / (m : ℝ)) ^ (r + 1) *
              (minCoveringCard n k (r + 1) : ℝ) := by
            rw [div_pow, mul_div_right_comm]
    have htend : Tendsto
        (fun m : ℕ ↦ (((m : ℝ) / (n : ℝ) + 1) / (m : ℝ)) ^ (r + 1) *
          (minCoveringCard n k (r + 1) : ℝ))
        atTop (𝓝 ((minCoveringCard n k (r + 1) : ℝ) / (n : ℝ) ^ (r + 1))) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (n : ℝ) + 1 / (m : ℝ)) atTop
          (𝓝 ((1 : ℝ) / (n : ℝ) + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      have h2 := (h1.pow (r + 1)).mul
        (tendsto_const_nhds (x := (minCoveringCard n k (r + 1) : ℝ)))
      have hlim_eq : ((1 : ℝ) / (n : ℝ) + 0) ^ (r + 1) * (minCoveringCard n k (r + 1) : ℝ) =
          (minCoveringCard n k (r + 1) : ℝ) / (n : ℝ) ^ (r + 1) := by
        rw [add_zero, one_div, inv_pow, div_eq_mul_inv, mul_comm]
      rw [hlim_eq] at h2
      refine h2.congr' <| (Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hpow_eq : ((1 : ℝ) / (n : ℝ) + 1 / (m : ℝ)) ^ (r + 1) =
          (((m : ℝ) / (n : ℝ) + 1) / (m : ℝ)) ^ (r + 1) := by
        congr 1; field_simp [hm_ne, hn_pos.ne']
      rw [hpow_eq]
    exact (limsup_le_limsup hbound hbdd_below.isCoboundedUnder_le
      htend.isBoundedUnder_le).trans_eq htend.limsup_eq
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup hbdd_above hbdd_below

/-! ### 4. Canonical analytic probability-space code densities -/

/-- The Lebesgue probability measure on `[0, 1] = Set.Icc (0 : ℝ) 1`, defined as the comap of
ambient Lebesgue measure under `Subtype.val`. -/
noncomputable def unitIntervalMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val volume

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = Measure.comap Subtype.val volume := rfl

@[simp, grind =]
theorem unitIntervalMeasure_apply (s : Set (Set.Icc (0 : ℝ) 1)) :
    unitIntervalMeasure s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume s

instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure_apply, Subtype.coe_image_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]

/-- The analytic optimal density `s(X, k, r)` over a measure space `(X, μ)`: the infimum of
`μ^r(C)` over all `μ^r`-null-measurable covering `(k - r)`-insertion codes `C ⊆ X^r`. -/
noncomputable def analyticCoveringDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k r : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ C : Set (Fin r → X),
    NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ) ∧
      IsCoveringCode k r C ∧ m = (Measure.pi fun _ : Fin r ↦ μ).real C}

theorem analyticCoveringDensity_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k r : ℕ) :
    analyticCoveringDensity μ k r =
      sInf {m : ℝ | ∃ C : Set (Fin r → X),
        NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ) ∧
          IsCoveringCode k r C ∧ m = (Measure.pi fun _ : Fin r ↦ μ).real C} := rfl

/-- The symmetric analytic optimal density `s^\star(X, k, r)` over `(X, μ)`: the infimum of
`μ^r(C)` over all `μ^r`-null-measurable symmetric covering `(k - r)`-insertion codes `C ⊆ X^r`. -/
noncomputable def symmAnalyticCoveringDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k r : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ C : Set (Fin r → X),
    NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ) ∧
      IsSymmetric C ∧ IsCoveringCode k r C ∧ m = (Measure.pi fun _ : Fin r ↦ μ).real C}

theorem symmAnalyticCoveringDensity_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k r : ℕ) :
    symmAnalyticCoveringDensity μ k r =
      sInf {m : ℝ | ∃ C : Set (Fin r → X),
        NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ) ∧
          IsSymmetric C ∧ IsCoveringCode k r C ∧ m = (Measure.pi fun _ : Fin r ↦ μ).real C} := rfl

private lemma analyticCoveringDensity_bddBelow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k r : ℕ) :
    BddBelow {m : ℝ | ∃ C : Set (Fin r → X),
      NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ) ∧
        IsCoveringCode k r C ∧ m = (Measure.pi fun _ : Fin r ↦ μ).real C} :=
  ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h ▸ measureReal_nonneg⟩

private lemma symmAnalyticCoveringDensity_bddBelow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k r : ℕ) :
    BddBelow {m : ℝ | ∃ C : Set (Fin r → X),
      NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ) ∧
        IsSymmetric C ∧ IsCoveringCode k r C ∧ m = (Measure.pi fun _ : Fin r ↦ μ).real C} :=
  ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ measureReal_nonneg⟩

theorem analyticCoveringDensity_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k r : ℕ) : 0 ≤ analyticCoveringDensity μ k r :=
  Real.sInf_nonneg fun _ ⟨_, _, _, h⟩ ↦ h ▸ measureReal_nonneg

theorem symmAnalyticCoveringDensity_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k r : ℕ) : 0 ≤ symmAnalyticCoveringDensity μ k r :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ measureReal_nonneg

theorem analyticCoveringDensity_le_measureReal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {k r : ℕ} {C : Set (Fin r → X)}
    (hmeas : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ))
    (hC : IsCoveringCode k r C) :
    analyticCoveringDensity μ k r ≤ (Measure.pi fun _ : Fin r ↦ μ).real C :=
  csInf_le (analyticCoveringDensity_bddBelow μ k r) ⟨C, hmeas, hC, rfl⟩

theorem symmAnalyticCoveringDensity_le_measureReal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {k r : ℕ} {C : Set (Fin r → X)}
    (hmeas : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ))
    (hsym : IsSymmetric C) (hC : IsCoveringCode k r C) :
    symmAnalyticCoveringDensity μ k r ≤ (Measure.pi fun _ : Fin r ↦ μ).real C :=
  csInf_le (symmAnalyticCoveringDensity_bddBelow μ k r) ⟨C, hmeas, hsym, hC, rfl⟩

theorem analyticCoveringDensity_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k r : ℕ} (hrk : r ≤ k) :
    analyticCoveringDensity μ k r ≤ 1 := by
  simpa [measureReal_def] using analyticCoveringDensity_le_measureReal μ (C := Set.univ)
    nullMeasurableSet_univ (isCoveringCode_univ hrk)

theorem symmAnalyticCoveringDensity_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k r : ℕ} (hrk : r ≤ k) :
    symmAnalyticCoveringDensity μ k r ≤ 1 := by
  simpa [measureReal_def] using symmAnalyticCoveringDensity_le_measureReal μ (C := Set.univ)
    nullMeasurableSet_univ isSymmetric_univ (isCoveringCode_univ hrk)

theorem analyticCoveringDensity_le_symmAnalyticCoveringDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {k r : ℕ} (hrk : r ≤ k) :
    analyticCoveringDensity μ k r ≤ symmAnalyticCoveringDensity μ k r :=
  csInf_le_csInf (analyticCoveringDensity_bddBelow μ k r)
    ⟨(Measure.pi fun _ : Fin r ↦ μ).real Set.univ, Set.univ, nullMeasurableSet_univ,
      isSymmetric_univ, isCoveringCode_univ hrk, rfl⟩
    fun _ ⟨C, hmeas, _, hC, h⟩ ↦ ⟨C, hmeas, hC, h⟩

/-- The infimum over `NullMeasurableSet` covering codes coincides with the infimum over
Borel `MeasurableSet` covering codes (via `toMeasurable`). -/
theorem analyticCoveringDensity_eq_sInf_measurableSet {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k r : ℕ) :
    analyticCoveringDensity μ k r =
      sInf {m : ℝ | ∃ C : Set (Fin r → X),
        MeasurableSet C ∧ IsCoveringCode k r C ∧
          m = (Measure.pi fun _ : Fin r ↦ μ).real C} := by
  rw [analyticCoveringDensity_def]
  congr 1; ext m
  refine ⟨?_, fun ⟨C, hmeas, hC, h⟩ ↦ ⟨C, hmeas.nullMeasurableSet, hC, h⟩⟩
  rintro ⟨C, _, hC, rfl⟩
  let μp : Measure (Fin r → X) := Measure.pi fun _ : Fin r ↦ μ
  exact ⟨toMeasurable μp C, measurableSet_toMeasurable μp C, hC.mono (subset_toMeasurable μp C),
    by rw [measureReal_def, measureReal_def, measure_toMeasurable]⟩

/-- The infimum over `NullMeasurableSet` symmetric covering codes coincides with the infimum over
Borel `MeasurableSet` symmetric covering codes (via `⋂ σ, (· ∘ σ)⁻¹'(toMeasurable μp C)`). -/
theorem symmAnalyticCoveringDensity_eq_sInf_measurableSet {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k r : ℕ) :
    symmAnalyticCoveringDensity μ k r =
      sInf {m : ℝ | ∃ C : Set (Fin r → X),
        MeasurableSet C ∧ IsSymmetric C ∧ IsCoveringCode k r C ∧
          m = (Measure.pi fun _ : Fin r ↦ μ).real C} := by
  rw [symmAnalyticCoveringDensity_def]
  congr 1; ext m
  refine ⟨?_, fun ⟨C, hmeas, hsym, hC, h⟩ ↦ ⟨C, hmeas.nullMeasurableSet, hsym, hC, h⟩⟩
  rintro ⟨C, _, hsym, hC, rfl⟩
  let μp : Measure (Fin r → X) := Measure.pi fun _ : Fin r ↦ μ
  let D : Set (Fin r → X) := ⋂ σ : Equiv.Perm (Fin r), (fun x ↦ x ∘ σ) ⁻¹' toMeasurable μp C
  have hDmeas : MeasurableSet D := MeasurableSet.iInter fun σ ↦
    (measurableSet_toMeasurable μp C).preimage (measurable_comp_perm σ)
  have hCD : C ⊆ D := fun x hx ↦
    Set.mem_iInter.mpr fun σ ↦ subset_toMeasurable μp C (hsym σ x hx)
  have hDsub : D ⊆ toMeasurable μp C := fun _ hx ↦ by simpa using Set.mem_iInter.mp hx 1
  have hDsym : IsSymmetric D := fun σ x hx ↦
    Set.mem_iInter.mpr fun τ ↦ by simpa [Function.comp_def] using Set.mem_iInter.mp hx (σ * τ)
  have hDμ : μp D = μp C :=
    le_antisymm ((measure_mono hDsub).trans_eq (measure_toMeasurable C)) (measure_mono hCD)
  exact ⟨D, hDmeas, hDsym, hC.mono hCD, by rw [measureReal_def, measureReal_def, hDμ]⟩

/-! ### 5. Single-insertion ball size, volume/packing bounds, `r = 1`, and Grozea's Example -/

private def insertAt {X : Type*} {r : ℕ} (x : Fin r → X) (i : Fin (r + 1)) (v : X) :
    Fin (r + 1) → X := Fin.insertNth (α := fun _ ↦ X) i v x

private lemma insertAt_comp_succAbove {X : Type*} {r : ℕ} (x : Fin r → X) (i : Fin (r + 1))
    (v : X) : insertAt x i v ∘ i.succAbove = x :=
  funext fun j ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ X) i v x j

private lemma insertAt_apply_self {X : Type*} {r : ℕ} (x : Fin r → X) (i : Fin (r + 1)) (v : X) :
    insertAt x i v i = v := Fin.insertNth_apply_same (α := fun _ ↦ X) i v x

private lemma comp_succAbove_eq_iff_eq_insertAt {X : Type*} {r : ℕ} {x : Fin r → X}
    {a : Fin (r + 1) → X} {i : Fin (r + 1)} :
    a ∘ i.succAbove = x ↔ a = insertAt x i (a i) :=
  ⟨fun h ↦ funext fun j ↦ Fin.succAboveCases i (by simp [insertAt_apply_self])
      (fun k ↦ by
        rw [insertAt, Fin.insertNth_apply_succAbove (α := fun _ ↦ X)]
        exact congr_fun h k) j,
    fun h ↦ h ▸ insertAt_comp_succAbove x i (a i)⟩

private lemma insertAt_succ_comp_castSucc_eq {X : Type*} {r : ℕ} (x : Fin r → X)
    (j : Fin r) (v : X) :
    insertAt x j.succ v ∘ j.castSucc.succAbove = x ↔ v = x j := by
  constructor
  · intro h
    have hj := congr_fun h j
    simp only [Function.comp_apply, Fin.succAbove_castSucc_self] at hj
    rwa [insertAt_apply_self] at hj
  · rintro rfl
    funext k
    simp only [Function.comp_apply]
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · rw [Fin.succAbove_of_castSucc_lt _ _
          (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc]; exact hlt),
        ← Fin.succAbove_of_castSucc_lt j.succ k
          (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; exact Nat.lt_succ_of_lt hlt)]
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ X) j.succ (x j) x k
    · rw [Fin.succAbove_castSucc_self, insertAt_apply_self]
    · rw [Fin.succAbove_of_le_castSucc _ _
          (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc]; exact hgt.le),
        ← Fin.succAbove_of_le_castSucc j.succ k
          (by rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hgt)]
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ X) j.succ (x j) x k

private lemma exists_prev_del_of_lt {X : Type*} {r : ℕ} {x : Fin r → X} {a : Fin (r + 1) → X}
    {i j : Fin (r + 1)} (hij : i < j) (hi : a ∘ i.succAbove = x) :
    ∃ k : Fin r, k.succ = j ∧ a j = x k := by
  have hjpos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
  let k : Fin r := ⟨j.val - 1, by omega⟩
  have hk_succ : k.succ = j := Fin.ext (by simp [k]; omega)
  have hik : i ≤ k.castSucc := by
    rw [Fin.le_def, Fin.val_castSucc]; simp only [k]; exact Nat.le_sub_one_of_lt hij
  refine ⟨k, hk_succ, ?_⟩
  have h2 := congr_fun hi k
  simpa only [Function.comp_apply, Fin.succAbove_of_le_castSucc i k hik, hk_succ] using h2

/-- Every sequence `x : Fin r → Fin n` (`1 ≤ n`) covers exactly `(r + 1) * (n - 1) + 1` sequences
in `Fin (r + 1) → Fin n`. -/
theorem card_covered_succ_eq {n r : ℕ} (hn : 1 ≤ n) (x : Fin r → Fin n)
    [DecidablePred fun a : Fin (r + 1) → Fin n ↦ Covers x a] :
    (Finset.univ.filter (fun a : Fin (r + 1) → Fin n ↦ Covers x a)).card =
      (r + 1) * (n - 1) + 1 := by
  classical
  let S0 : Finset (Fin (r + 1) → Fin n) := Finset.univ.image (fun v : Fin n ↦ insertAt x 0 v)
  let S : Fin r → Finset (Fin (r + 1) → Fin n) := fun j ↦
    (Finset.univ.erase (x j)).image (fun v : Fin n ↦ insertAt x j.succ v)
  have hS0_card : S0.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simpa [insertAt_apply_self] using congr_fun h 0), Finset.card_univ, Fintype.card_fin]
  have hS_card : ∀ j : Fin r, (S j).card = n - 1 := fun j ↦ by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simpa [insertAt_apply_self] using congr_fun h j.succ),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hmin_of_S : ∀ j : Fin r, ∀ a ∈ S j, ∀ i : Fin (r + 1), a ∘ i.succAbove = x → j.succ ≤ i := by
    intro j a ha i hi
    rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
    by_contra hlt; push Not at hlt
    obtain ⟨k, hk, hEq⟩ := exists_prev_del_of_lt hlt hi
    obtain rfl : k = j := Fin.succ_injective _ hk
    rw [insertAt_apply_self] at hEq
    exact (Finset.mem_erase.mp hv).1 hEq
  have hdisj0 : Disjoint S0 (Finset.univ.biUnion S) :=
    Finset.disjoint_left.mpr fun a ha0 haU ↦ by
      rcases Finset.mem_image.mp ha0 with ⟨v, _, rfl⟩
      rcases Finset.mem_biUnion.mp haU with ⟨j, -, haj⟩
      exact (Fin.succ_pos j).not_ge (hmin_of_S j _ haj 0 (insertAt_comp_succAbove x 0 v))
  have hdisjS : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r))) S := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
      have h1 : a ∘ j₁.succ.succAbove = x := by
        rcases Finset.mem_image.mp ha1 with ⟨v, _, rfl⟩; exact insertAt_comp_succAbove x j₁.succ v
      have h2 : a ∘ j₂.succ.succAbove = x := by
        rcases Finset.mem_image.mp ha2 with ⟨v, _, rfl⟩; exact insertAt_comp_succAbove x j₂.succ v
      exact hne (Fin.succ_injective _ (le_antisymm (hmin_of_S j₁ a ha1 j₂.succ h2)
        (hmin_of_S j₂ a ha2 j₁.succ h1)))
  have hunion : Finset.univ.filter (fun a : Fin (r + 1) → Fin n ↦ Covers x a) =
      S0 ∪ Finset.univ.biUnion S := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hcov
      let I : Finset (Fin (r + 1)) := Finset.univ.filter (fun i ↦ a ∘ i.succAbove = x)
      have hIne : I.Nonempty :=
        let ⟨i, hi⟩ := (covers_succ_iff x a).mp hcov
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hi0 : a ∘ (I.min' hIne).succAbove = x := (Finset.mem_filter.mp (I.min'_mem hIne)).2
      have hmin_le : ∀ i ∈ I, I.min' hIne ≤ i := fun i hi ↦ I.min'_le i hi
      generalize I.min' hIne = i0 at hi0 hmin_le
      cases i0 using Fin.cases with
      | zero =>
        exact Or.inl <| Finset.mem_image.mpr ⟨a 0, Finset.mem_univ _,
          (comp_succAbove_eq_iff_eq_insertAt.mp hi0).symm⟩
      | succ j =>
        refine Or.inr ⟨j, Finset.mem_image.mpr
          ⟨a j.succ, Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩,
            (comp_succAbove_eq_iff_eq_insertAt.mp hi0).symm⟩⟩
        have hprev : a ∘ j.castSucc.succAbove = x := by
          rw [comp_succAbove_eq_iff_eq_insertAt.mp hi0]
          exact (insertAt_succ_comp_castSucc_eq x j (a j.succ)).mpr hEq
        exact (Fin.castSucc_lt_succ (i := j)).not_ge
          (hmin_le j.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩))
    · rintro (ha0 | ⟨j, haj⟩)
      · rcases Finset.mem_image.mp ha0 with ⟨v, _, rfl⟩
        exact (covers_succ_iff _ _).mpr ⟨0, insertAt_comp_succAbove x 0 v⟩
      · rcases Finset.mem_image.mp haj with ⟨v, _, rfl⟩
        exact (covers_succ_iff _ _).mpr ⟨j.succ, insertAt_comp_succAbove x j.succ v⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hdisjS, hS0_card]
  simp only [hS_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Nat.add_one_mul]; omega

/-- The volume lower bound `S(n, r + 1, r) ≥ n^{r+1} / ((r + 1)(n - 1) + 1)` for `1 ≤ n`. -/
theorem volume_lower_bound_minCoveringCard {n r : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ (r + 1)) / (((r : ℝ) + 1) * ((n : ℝ) - 1) + 1) ≤
      (minCoveringCard n (r + 1) r : ℝ) := by
  classical
  obtain ⟨C, hC, hCcard⟩ := exists_isCoveringCode_card_eq_minCoveringCard (n := n)
    (k := r + 1) (r := r) (Nat.le_succ r)
  have hcover : (Finset.univ : Finset (Fin (r + 1) → Fin n)) ⊆
      C.biUnion (fun x ↦ Finset.univ.filter (fun a : Fin (r + 1) → Fin n ↦ Covers x a)) :=
    fun a _ ↦ let ⟨x, hxC, hxa⟩ := (isCoveringCode_iff (r + 1) r _).mp hC a
      Finset.mem_biUnion.mpr ⟨x, hxC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩⟩
  have hnat : n ^ (r + 1) ≤ C.card * ((r + 1) * (n - 1) + 1) := by
    calc
      n ^ (r + 1) = (Finset.univ : Finset (Fin (r + 1) → Fin n)).card := by
        simp [Fintype.card_pi, Fintype.card_fin]
      _ ≤ (C.biUnion
            (fun x ↦ Finset.univ.filter (fun a : Fin (r + 1) → Fin n ↦ Covers x a))).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ x ∈ C, (Finset.univ.filter (fun a : Fin (r + 1) → Fin n ↦ Covers x a)).card :=
        Finset.card_biUnion_le
      _ = ∑ _x ∈ C, ((r + 1) * (n - 1) + 1) :=
        Finset.sum_congr rfl fun x _ ↦ card_covered_succ_eq hn x
      _ = C.card * ((r + 1) * (n - 1) + 1) := by rw [Finset.sum_const, smul_eq_mul]
  rw [hCcard] at hnat
  have hden_pos : (0 : ℝ) < ((r : ℝ) + 1) * ((n : ℝ) - 1) + 1 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [div_le_iff₀ hden_pos]
  have hcast : ((n ^ (r + 1) : ℕ) : ℝ) ≤
      ((minCoveringCard n (r + 1) r * ((r + 1) * (n - 1) + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn
  push_cast at hcast; rwa [hsub] at hcast

/-- The volume lower bound implies `1 / (r + 1) ≤ s(r + 1, r)` for all `1 ≤ r`. -/
theorem inv_add_one_le_coveringDensity {r : ℕ} (hr : 1 ≤ r) :
    1 / ((r : ℝ) + 1) ≤ coveringDensity (r + 1) r := by
  have htend_cov := tendsto_minCoveringCard_div_pow (k := r + 1) (r := r) hr (Nat.lt_succ_self r)
  have htend_lb : Tendsto
      (fun n : ℕ ↦ (n : ℝ) / (((r : ℝ) + 1) * ((n : ℝ) - 1) + 1))
      atTop (𝓝 (1 / ((r : ℝ) + 1))) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((r : ℝ) + 1) * (1 - 1 / (n : ℝ)) + 1 / (n : ℝ))
        atTop (𝓝 (((r : ℝ) + 1) * (1 - 0) + 0)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat)).add
        tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((r : ℝ) + 1) * (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)))
        atTop (𝓝 (1 / (((r : ℝ) + 1) * (1 - 0) + 0))) := tendsto_const_nhds.div h1 (by positivity)
    rw [show 1 / (((r : ℝ) + 1) * (1 - 0) + 0) = 1 / ((r : ℝ) + 1) by ring] at h2
    refine h2.congr' <| (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn_ne]
  refine le_of_tendsto_of_tendsto htend_lb htend_cov <|
    (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hn_pos r
  have hdiv := div_le_div_of_nonneg_right
    (volume_lower_bound_minCoveringCard (n := n) (r := r) hn) hn_pow_pos.le
  refine le_trans ?_ hdiv
  have hden_ne : ((r : ℝ) + 1) * ((n : ℝ) - 1) + 1 ≠ 0 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [pow_succ]; field_simp [hden_ne, hn_pow_pos.ne']; exact le_rfl

/-- A set `A ⊆ X^{r+1}` is a *1-packing* if no two distinct sequences in `A` share a common
subsequence of length `r`. -/
def IsOnePacking {X : Type*} {r : ℕ} (A : Set (Fin (r + 1) → X)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, (∃ x : Fin r → X, Covers x a ∧ Covers x b) → a = b

theorem isOnePacking_def {X : Type*} {r : ℕ} (A : Set (Fin (r + 1) → X)) :
    IsOnePacking A ↔ ∀ a ∈ A, ∀ b ∈ A, (∃ x : Fin r → X, Covers x a ∧ Covers x b) → a = b :=
  Iff.rfl

/-- The maximum cardinality `P(n, r + 1, r)` of a 1-packing in `(Fin n)^{r+1}`. -/
noncomputable def maxPackingCard (n r : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset (Fin (r + 1) → Fin n),
    IsOnePacking (A : Set (Fin (r + 1) → Fin n)) ∧ A.card = m}

theorem maxPackingCard_def (n r : ℕ) :
    maxPackingCard n r =
      sSup {m : ℕ | ∃ A : Finset (Fin (r + 1) → Fin n),
        IsOnePacking (A : Set (Fin (r + 1) → Fin n)) ∧ A.card = m} := rfl

/-- The packing-covering inequality `P(n, r + 1, r) ≤ S(n, r + 1, r)`. -/
theorem maxPackingCard_le_minCoveringCard (n r : ℕ) :
    maxPackingCard n r ≤ minCoveringCard n (r + 1) r := by
  classical
  obtain ⟨C, hC, hCcard⟩ := exists_isCoveringCode_card_eq_minCoveringCard (n := n)
    (k := r + 1) (r := r) (Nat.le_succ r)
  rw [← hCcard, maxPackingCard_def]
  refine csSup_le ⟨0, ∅, by simp [IsOnePacking], rfl⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  choose f hfC hfcov using (isCoveringCode_iff (r + 1) r _).mp hC
  exact Finset.card_le_card_of_injOn f (fun a _ ↦ hfC a)
    fun a ha b hb hEq ↦ hA a ha b hb ⟨f a, hfcov a, hEq ▸ hfcov b⟩

/-- Exact value for `r = 1`: `S(n, k, 1) = n` for every `k > 1`. -/
theorem minCoveringCard_one {n k : ℕ} (hk : 1 < k) : minCoveringCard n k 1 = n := by
  classical
  refine le_antisymm (by simpa using minCoveringCard_le_pow (n := n) (k := k) (r := 1) hk.le) ?_
  obtain ⟨C, hC, hCcard⟩ := exists_isCoveringCode_card_eq_minCoveringCard (n := n)
    (k := k) (r := 1) hk.le
  rw [← hCcard]
  have huniv : Finset.univ ⊆ C := fun x _ ↦ by
    obtain ⟨y, hyC, ι, hι⟩ := (isCoveringCode_iff k 1 _).mp hC (fun _ ↦ x 0)
    have hyx : y = x := funext fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0; exact (congr_fun hι 0).symm
    rwa [hyx] at hyC
  calc
    n = (Finset.univ : Finset (Fin 1 → Fin n)).card := by simp [Fintype.card_pi, Fintype.card_fin]
    _ ≤ C.card := Finset.card_le_card huniv

/-- Exact asymptotic density for `r = 1`: `s(k, 1) = 1` for every `k > 1`. -/
theorem coveringDensity_one {k : ℕ} (hk : 1 < k) : coveringDensity k 1 = 1 := by
  rw [coveringDensity_def]
  have hset : {d : ℝ | ∃ n : ℕ, 1 ≤ n ∧ d = (minCoveringCard n k 1 : ℝ) / (n : ℝ) ^ 1} = {1} := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn, h⟩ ↦ h ▸ by
        rw [minCoveringCard_one hk, pow_one, div_self (by exact_mod_cast (show n ≠ 0 by omega))],
      fun h ↦ h ▸ ⟨1, le_rfl, by rw [minCoveringCard_one hk, pow_one, Nat.cast_one, div_one]⟩⟩
  rw [hset, csInf_singleton]

/-! ### Grozea's Example: `S(3, 4, 3) = 12` and uniqueness up to symbol permutation -/

/-- Grozea's optimal single-insertion covering code of cardinality 12 in `(Fin 3)^3`. -/
def grozeaCode : Finset (Fin 3 → Fin 3) :=
  { ![0, 0, 0], ![1, 1, 1], ![2, 2, 2],
    ![0, 0, 1], ![0, 1, 0], ![1, 0, 0],
    ![1, 1, 2], ![1, 2, 1], ![2, 1, 1],
    ![2, 2, 0], ![2, 0, 2], ![0, 2, 2] }

theorem grozeaCode_card : grozeaCode.card = 12 := by decide

/-- Grozea's code is a covering single-insertion code for `(Fin 3)^4`. -/
theorem isCoveringCode_grozeaCode :
    IsCoveringCode 4 3 (grozeaCode : Set (Fin 3 → Fin 3)) := by
  rw [isCoveringCode_iff]
  have hdec : ∀ a : Fin 4 → Fin 3, ∃ i : Fin 4, a ∘ i.succAbove ∈ grozeaCode := by decide
  intro a
  obtain ⟨i, hi⟩ := hdec a
  exact ⟨a ∘ i.succAbove, hi, (covers_succ_iff _ _).mpr ⟨i, rfl⟩⟩

private abbrev tripleConst (x : Fin 3 → Fin 3) : Prop := x 0 = x 1 ∧ x 1 = x 2
private abbrev tripleEnd (x : Fin 3 → Fin 3) : Prop :=
  (x 0 = x 1 ∧ x 1 ≠ x 2) ∨ (x 0 ≠ x 1 ∧ x 1 = x 2)
private abbrev tripleMidOrRain (x : Fin 3 → Fin 3) : Prop :=
  (x 0 = x 2 ∧ x 0 ≠ x 1) ∨ (x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 0 ≠ x 2)

private lemma exists_del_in_of_isCoveringCode {C : Finset (Fin 3 → Fin 3)}
    (hC : IsCoveringCode 4 3 (C : Set (Fin 3 → Fin 3))) (a : Fin 4 → Fin 3) :
    ∃ i : Fin 4, a ∘ i.succAbove ∈ C :=
  let ⟨x, hxC, hxa⟩ := (isCoveringCode_iff 4 3 _).mp hC a
  let ⟨i, hi⟩ := (covers_succ_iff x a).mp hxa
  ⟨i, hi ▸ hxC⟩

private lemma const_mem_of_isCoveringCode {C : Finset (Fin 3 → Fin 3)}
    (hC : IsCoveringCode 4 3 (C : Set (Fin 3 → Fin 3))) (u : Fin 3) : ![u, u, u] ∈ C := by
  obtain ⟨i, hi⟩ := exists_del_in_of_isCoveringCode hC ![u, u, u, u]
  have h : ∀ u : Fin 3, ∀ i : Fin 4,
      (![u, u, u, u] : Fin 4 → Fin 3) ∘ i.succAbove = ![u, u, u] := by decide
  rwa [h u i] at hi

private lemma end_pair_mem_of_isCoveringCode {C : Finset (Fin 3 → Fin 3)}
    (hC : IsCoveringCode 4 3 (C : Set (Fin 3 → Fin 3))) {u v : Fin 3} :
    ![u, v, v] ∈ C ∨ ![u, u, v] ∈ C := by
  obtain ⟨i, hi⟩ := exists_del_in_of_isCoveringCode hC ![u, u, v, v]
  have h : ∀ u v : Fin 3, ∀ i : Fin 4,
      (![u, u, v, v] : Fin 4 → Fin 3) ∘ i.succAbove = ![u, v, v] ∨
        (![u, u, v, v] : Fin 4 → Fin 3) ∘ i.succAbove = ![u, u, v] := by decide
  rcases h u v i with h | h <;> rw [h] at hi <;> [exact Or.inl hi; exact Or.inr hi]

private def qAbca : Finset (Fin 4 → Fin 3) :=
  { ![0, 1, 2, 0], ![0, 2, 1, 0], ![1, 0, 2, 1],
    ![1, 2, 0, 1], ![2, 0, 1, 2], ![2, 1, 0, 2] }

private lemma qAbca_props :
    qAbca.card = 6 ∧
    (∀ x : Fin 3 → Fin 3, (qAbca.filter (fun a ↦ ∃ i : Fin 4, a ∘ i.succAbove = x)).card ≤ 2) ∧
    (∀ x : Fin 3 → Fin 3, ¬ tripleMidOrRain x →
      qAbca.filter (fun a ↦ ∃ i : Fin 4, a ∘ i.succAbove = x) = ∅) := by decide

private lemma mem_midOrRain_of_covers_qAbca {C : Finset (Fin 3 → Fin 3)}
    (hC : IsCoveringCode 4 3 (C : Set (Fin 3 → Fin 3))) {a : Fin 4 → Fin 3} (ha : a ∈ qAbca) :
    ∃ x ∈ C.filter tripleMidOrRain, ∃ i : Fin 4, a ∘ i.succAbove = x := by
  obtain ⟨i, hi⟩ := exists_del_in_of_isCoveringCode hC a
  refine ⟨a ∘ i.succAbove, Finset.mem_filter.mpr ⟨hi, ?_⟩, i, rfl⟩
  by_contra hnot
  have hmem : a ∈ qAbca.filter (fun b ↦ ∃ j : Fin 4, b ∘ j.succAbove = a ∘ i.succAbove) :=
    Finset.mem_filter.mpr ⟨ha, i, rfl⟩
  rw [qAbca_props.2.2 _ hnot] at hmem
  exact Finset.notMem_empty _ hmem

private noncomputable def pickEnd (C : Finset (Fin 3 → Fin 3)) (p : Fin 3 × Fin 3) :
    Fin 3 → Fin 3 := by
  classical
  exact if ![p.1, p.1, p.2] ∈ C then ![p.1, p.1, p.2] else ![p.1, p.2, p.2]

private lemma pickEnd_injOn (C : Finset (Fin 3 → Fin 3)) :
    Set.InjOn (pickEnd C) Set.univ := fun p _ q _ hEq ↦ by
  classical
  have h0 : ∀ r : Fin 3 × Fin 3, pickEnd C r 0 = r.1 := fun r ↦ by
    simp only [pickEnd]; split_ifs <;> rfl
  have h2 : ∀ r : Fin 3 × Fin 3, pickEnd C r 2 = r.2 := fun r ↦ by
    simp only [pickEnd]; split_ifs <;> rfl
  exact Prod.ext ((h0 p).symm.trans ((congr_fun hEq 0).trans (h0 q)))
    ((h2 p).symm.trans ((congr_fun hEq 2).trans (h2 q)))

private lemma pickEnd_mem_filter {C : Finset (Fin 3 → Fin 3)}
    (hC : IsCoveringCode 4 3 (C : Set (Fin 3 → Fin 3))) {p : Fin 3 × Fin 3} (hp : p.1 ≠ p.2) :
    pickEnd C p ∈ C.filter tripleEnd := by
  classical
  simp only [Finset.mem_filter, pickEnd]
  split_ifs with h
  · exact ⟨h, Or.inl ⟨rfl, hp⟩⟩
  · rcases end_pair_mem_of_isCoveringCode hC (u := p.1) (v := p.2) with h1 | h2
    · exact ⟨h1, Or.inr ⟨hp, rfl⟩⟩
    · exact absurd h2 h

private lemma card_partition_and_bounds {C : Finset (Fin 3 → Fin 3)}
    (hC : IsCoveringCode 4 3 (C : Set (Fin 3 → Fin 3))) :
    C.card = (C.filter tripleConst).card + (C.filter tripleEnd).card +
      (C.filter tripleMidOrRain).card ∧
    (C.filter tripleConst).card = 3 ∧
    6 ≤ (C.filter tripleEnd).card ∧
    3 ≤ (C.filter tripleMidOrRain).card := by
  have hpart : C.card = (C.filter tripleConst).card + (C.filter tripleEnd).card +
      (C.filter tripleMidOrRain).card := by
    have hdisj : ∀ x : Fin 3 → Fin 3,
        (tripleConst x → ¬ tripleEnd x) ∧
        ((tripleConst x ∨ tripleEnd x) → ¬ tripleMidOrRain x) ∧
        (tripleConst x ∨ tripleEnd x ∨ tripleMidOrRain x) := by decide
    have h1 : Disjoint (C.filter tripleConst) (C.filter tripleEnd) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (hdisj x).1 (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have h2 : Disjoint (C.filter tripleConst ∪ C.filter tripleEnd) (C.filter tripleMidOrRain) :=
      Finset.disjoint_left.mpr fun x hx12 hx3 ↦ by
        simp only [Finset.mem_union, Finset.mem_filter] at hx12 hx3
        exact (hdisj x).2.1 (hx12.imp And.right And.right) hx3.2
    have hunion : C = (C.filter tripleConst ∪ C.filter tripleEnd) ∪ C.filter tripleMidOrRain := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx⟩
      rcases (hdisj x).2.2 with h | h | h <;>
        [exact Or.inl (Or.inl ⟨hx, h⟩); exact Or.inl (Or.inr ⟨hx, h⟩); exact Or.inr ⟨hx, h⟩]
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]
  have hconst : (C.filter tripleConst).card = 3 := by
    have heq : C.filter tripleConst = {![0, 0, 0], ![1, 1, 1], ![2, 2, 2]} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h01, h12⟩
        have hx : x = ![x 0, x 0, x 0] := funext fun i ↦ by
          fin_cases i
          · rfl
          · exact h01.symm
          · exact (h01.trans h12).symm
        rw [hx]; generalize x 0 = c; fin_cases c <;> simp
      · rintro (rfl | rfl | rfl) <;> exact ⟨const_mem_of_isCoveringCode hC _, rfl, rfl⟩
    rw [heq]; decide
  have hend : 6 ≤ (C.filter tripleEnd).card := by
    have hpairs : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2).card = 6 := by decide
    rw [← hpairs]
    exact Finset.card_le_card_of_injOn (pickEnd C)
      (fun p hp ↦ pickEnd_mem_filter hC (Finset.mem_filter.mp hp).2)
      ((pickEnd_injOn C).mono (Set.subset_univ _))
  have hmr : 3 ≤ (C.filter tripleMidOrRain).card := by
    have hcov : qAbca ⊆ (C.filter tripleMidOrRain).biUnion
        (fun x ↦ qAbca.filter (fun a ↦ ∃ i : Fin 4, a ∘ i.succAbove = x)) := fun a ha ↦
      let ⟨x, hx, hax⟩ := mem_midOrRain_of_covers_qAbca hC ha
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨ha, hax⟩⟩
    have h6 : 6 ≤ 2 * (C.filter tripleMidOrRain).card := by
      calc
        6 = qAbca.card := qAbca_props.1.symm
        _ ≤ ((C.filter tripleMidOrRain).biUnion
              (fun x ↦ qAbca.filter (fun a ↦ ∃ i : Fin 4, a ∘ i.succAbove = x))).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ x ∈ C.filter tripleMidOrRain,
              (qAbca.filter (fun a ↦ ∃ i : Fin 4, a ∘ i.succAbove = x)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ C.filter tripleMidOrRain, 2 := Finset.sum_le_sum fun x _ ↦ qAbca_props.2.1 x
        _ = 2 * (C.filter tripleMidOrRain).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  exact ⟨hpart, hconst, hend, hmr⟩

/-- Grozea's Example: `S(3, 4, 3) = 12`. -/
theorem minCoveringCard_three_four_three : minCoveringCard 3 4 3 = 12 := by
  refine le_antisymm
    ((minCoveringCard_le_card isCoveringCode_grozeaCode).trans_eq grozeaCode_card) ?_
  obtain ⟨C, hC, _⟩ := exists_isCoveringCode_card_eq_minCoveringCard (n := 3)
    (k := 4) (r := 3) (by decide)
  obtain ⟨hpart, h1, h2, h3⟩ := card_partition_and_bounds hC
  omega

private lemma not_both_end_of_card_twelve {C : Finset (Fin 3 → Fin 3)}
    (hC : IsCoveringCode 4 3 (C : Set (Fin 3 → Fin 3))) (hcard : C.card = 12)
    {u v : Fin 3} (huv : u ≠ v) : ¬ (![u, u, v] ∈ C ∧ ![u, v, v] ∈ C) := by
  classical
  obtain ⟨hpart, h1, h2, h3⟩ := card_partition_and_bounds hC
  have hend : (C.filter tripleEnd).card = 6 := by omega
  rintro ⟨h1mem, h2mem⟩
  let pairs : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have hpairs : pairs.card = 6 := by decide
  have hsub : pairs.image (pickEnd C) ⊆ (C.filter tripleEnd).erase ![u, v, v] := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, pickEnd_mem_filter hC hne⟩
    have h0 : pickEnd C p 0 = p.1 := by simp only [pickEnd]; split_ifs <;> rfl
    have h2' : pickEnd C p 2 = p.2 := by simp only [pickEnd]; split_ifs <;> rfl
    have hpick : pickEnd C p = ![u, u, v] := by
      simp [pickEnd, h0.symm.trans (congr_fun hEq 0), h2'.symm.trans (congr_fun hEq 2), h1mem]
    exact huv (congr_fun (hpick.symm.trans hEq) 1)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn ((pickEnd_injOn C).mono (Set.subset_univ _)), hpairs,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨h2mem, Or.inr ⟨huv, rfl⟩⟩), hend] at hle
  omega

private lemma eq_of_mem_card_three {α : Type*} {S : Finset α}
    (hS : S.card = 3) {x y z1 z2 : α} (hx : x ∈ S) (hy : y ∈ S) (hz1 : z1 ∈ S) (hz2 : z2 ∈ S)
    (hxy : x ≠ y) (hz1x : z1 ≠ x) (hz1y : z1 ≠ y) (hz2x : z2 ≠ x) (hz2y : z2 ≠ y) : z1 = z2 := by
  classical
  have hsub : ({x, y, z1} : Finset α) ⊆ S := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hcard3 : ({x, y, z1} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hz1y.symm]
    · simp [hxy, hz1x.symm]
  have hz2' : z2 ∈ ({x, y, z1} : Finset α) :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm ▸ hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz2'
  rcases hz2' with rfl | rfl | rfl
  · exact absurd rfl hz2x
  · exact absurd rfl hz2y
  · rfl

private lemma rainbow_conflict_dec :
    ∀ u v w : Fin 3, u ≠ v → v ≠ w → u ≠ w →
      ![v, w, u, v] ∈ qAbca ∧ ![w, v, u, w] ∈ qAbca ∧
      ![v, u, w, v] ∈ qAbca ∧ ![w, u, v, w] ∈ qAbca ∧
      (∀ i j : Fin 4, (![v, w, u, v] : Fin 4 → Fin 3) ∘ i.succAbove ≠
          (![w, v, u, w] : Fin 4 → Fin 3) ∘ j.succAbove) ∧
      (∀ i j : Fin 4, (![v, u, w, v] : Fin 4 → Fin 3) ∘ i.succAbove ≠
          (![w, u, v, w] : Fin 4 → Fin 3) ∘ j.succAbove) ∧
      (¬ ∃ i : Fin 4, (![v, w, u, v] : Fin 4 → Fin 3) ∘ i.succAbove = ![u, v, w]) ∧
      (¬ ∃ i : Fin 4, (![v, w, u, v] : Fin 4 → Fin 3) ∘ i.succAbove = ![u, w, v]) ∧
      (¬ ∃ i : Fin 4, (![w, v, u, w] : Fin 4 → Fin 3) ∘ i.succAbove = ![u, v, w]) ∧
      (¬ ∃ i : Fin 4, (![w, v, u, w] : Fin 4 → Fin 3) ∘ i.succAbove = ![u, w, v]) ∧
      (¬ ∃ i : Fin 4, (![v, u, w, v] : Fin 4 → Fin 3) ∘ i.succAbove = ![v, w, u]) ∧
      (¬ ∃ i : Fin 4, (![v, u, w, v] : Fin 4 → Fin 3) ∘ i.succAbove = ![w, v, u]) ∧
      (¬ ∃ i : Fin 4, (![w, u, v, w] : Fin 4 → Fin 3) ∘ i.succAbove = ![v, w, u]) ∧
      (¬ ∃ i : Fin 4, (![w, u, v, w] : Fin 4 → Fin 3) ∘ i.succAbove = ![w, v, u]) := by decide

private lemma out_and_in_end_of_card_twelve {C : Finset (Fin 3 → Fin 3)}
    (hC : IsCoveringCode 4 3 (C : Set (Fin 3 → Fin 3))) (hcard : C.card = 12)
    {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (![a, a, b] ∈ C ∨ ![a, a, c] ∈ C) ∧ (![b, a, a] ∈ C ∨ ![c, a, a] ∈ C) := by
  obtain ⟨hpart, h1, h2, h3'⟩ := card_partition_and_bounds hC
  have h3 : (C.filter tripleMidOrRain).card = 3 := by omega
  have hrc := rainbow_conflict_dec a b c hab hbc hac
  have hdel : (∀ u v w : Fin 3, ∀ i : Fin 4,
      (![u, u, v, w] : Fin 4 → Fin 3) ∘ i.succAbove = ![u, v, w] ∨
      (![u, u, v, w] : Fin 4 → Fin 3) ∘ i.succAbove = ![u, u, w] ∨
      (![u, u, v, w] : Fin 4 → Fin 3) ∘ i.succAbove = ![u, u, v]) ∧
    (∀ u v w : Fin 3, ∀ i : Fin 4,
      (![v, w, u, u] : Fin 4 → Fin 3) ∘ i.succAbove = ![w, u, u] ∨
      (![v, w, u, u] : Fin 4 → Fin 3) ∘ i.succAbove = ![v, u, u] ∨
      (![v, w, u, u] : Fin 4 → Fin 3) ∘ i.succAbove = ![v, w, u]) := by decide
  constructor
  · have hnr : ¬ (![a, b, c] ∈ C ∧ ![a, c, b] ∈ C) := by
      rintro ⟨h1C, h2C⟩
      obtain ⟨z1, hz1S, i, hi⟩ := mem_midOrRain_of_covers_qAbca hC hrc.1
      obtain ⟨z2, hz2S, j, hj⟩ := mem_midOrRain_of_covers_qAbca hC hrc.2.1
      obtain rfl : z1 = z2 := eq_of_mem_card_three h3
        (Finset.mem_filter.mpr ⟨h1C, Or.inr ⟨hab, hbc, hac⟩⟩)
        (Finset.mem_filter.mpr ⟨h2C, Or.inr ⟨hac, hbc.symm, hab⟩⟩) hz1S hz2S
        (fun h ↦ hbc (congr_fun h 1))
        (fun h ↦ hrc.2.2.2.2.2.2.1 ⟨i, hi.trans h⟩) (fun h ↦ hrc.2.2.2.2.2.2.2.1 ⟨i, hi.trans h⟩)
        (fun h ↦ hrc.2.2.2.2.2.2.2.2.1 ⟨j, hj.trans h⟩)
        (fun h ↦ hrc.2.2.2.2.2.2.2.2.2.1 ⟨j, hj.trans h⟩)
      exact hrc.2.2.2.2.1 i j (hi.trans hj.symm)
    by_cases h1r : ![a, b, c] ∈ C
    · obtain ⟨i, hi⟩ := exists_del_in_of_isCoveringCode hC ![a, a, c, b]
      rcases hdel.1 a c b i with h | h | h <;> rw [h] at hi <;>
        [exact absurd ⟨h1r, hi⟩ hnr; exact Or.inl hi; exact Or.inr hi]
    · obtain ⟨i, hi⟩ := exists_del_in_of_isCoveringCode hC ![a, a, b, c]
      rcases hdel.1 a b c i with h | h | h <;> rw [h] at hi <;>
        [exact absurd hi h1r; exact Or.inr hi; exact Or.inl hi]
  · have hnr : ¬ (![b, c, a] ∈ C ∧ ![c, b, a] ∈ C) := by
      rintro ⟨h1C, h2C⟩
      obtain ⟨z1, hz1S, i, hi⟩ := mem_midOrRain_of_covers_qAbca hC hrc.2.2.1
      obtain ⟨z2, hz2S, j, hj⟩ := mem_midOrRain_of_covers_qAbca hC hrc.2.2.2.1
      obtain rfl : z1 = z2 := eq_of_mem_card_three h3
        (Finset.mem_filter.mpr ⟨h1C, Or.inr ⟨hbc, hac.symm, hab.symm⟩⟩)
        (Finset.mem_filter.mpr ⟨h2C, Or.inr ⟨hbc.symm, hab.symm, hac.symm⟩⟩) hz1S hz2S
        (fun h ↦ hbc (congr_fun h 0))
        (fun h ↦ hrc.2.2.2.2.2.2.2.2.2.2.1 ⟨i, hi.trans h⟩)
        (fun h ↦ hrc.2.2.2.2.2.2.2.2.2.2.2.1 ⟨i, hi.trans h⟩)
        (fun h ↦ hrc.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj.trans h⟩)
        (fun h ↦ hrc.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨j, hj.trans h⟩)
      exact hrc.2.2.2.2.2.1 i j (hi.trans hj.symm)
    by_cases h1r : ![b, c, a] ∈ C
    · obtain ⟨i, hi⟩ := exists_del_in_of_isCoveringCode hC ![c, b, a, a]
      rcases hdel.2 a c b i with h | h | h <;> rw [h] at hi <;>
        [exact Or.inl hi; exact Or.inr hi; exact absurd ⟨h1r, hi⟩ hnr]
    · obtain ⟨i, hi⟩ := exists_del_in_of_isCoveringCode hC ![b, c, a, a]
      rcases hdel.2 a b c i with h | h | h <;> rw [h] at hi <;>
        [exact Or.inr hi; exact Or.inl hi; exact absurd hi h1r]

private lemma grozeaCode_of_cycle {C : Finset (Fin 3 → Fin 3)}
    (hC : IsCoveringCode 4 3 (C : Set (Fin 3 → Fin 3))) (hcard : C.card = 12)
    (u v w : Fin 3) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (h1 : ![u, u, v] ∈ C) (h2 : ![v, v, w] ∈ C) (h3 : ![w, w, u] ∈ C) :
    ∃ π : Equiv.Perm (Fin 3), C = grozeaCode.image (fun x ↦ π ∘ x) := by
  have hne1 : ![u, v, v] ∉ C := fun h ↦ not_both_end_of_card_twelve hC hcard huv ⟨h1, h⟩
  have hne2 : ![v, w, w] ∉ C := fun h ↦ not_both_end_of_card_twelve hC hcard hvw ⟨h2, h⟩
  have hne3 : ![w, u, u] ∉ C := fun h ↦ not_both_end_of_card_twelve hC hcard huw.symm ⟨h3, h⟩
  have h4 := ((out_and_in_end_of_card_twelve hC hcard huv hvw huw).2).resolve_right hne3
  have h5 := ((out_and_in_end_of_card_twelve hC hcard hvw huw.symm huv.symm).2).resolve_right hne1
  have h6 := ((out_and_in_end_of_card_twelve hC hcard huw.symm huv hvw.symm).2).resolve_right hne2
  have hmid : ∀ a b : Fin 3, a ≠ b → ![b, a, a] ∈ C → ![a, b, b] ∉ C → ![a, b, a] ∈ C := by
    intro a b hab hbaa habb
    have hbba : ![b, b, a] ∉ C := fun h ↦ not_both_end_of_card_twelve hC hcard hab.symm ⟨h, hbaa⟩
    obtain ⟨i, hi⟩ := exists_del_in_of_isCoveringCode hC ![a, b, b, a]
    have hdel : ∀ a b : Fin 3, ∀ i : Fin 4,
        (![a, b, b, a] : Fin 4 → Fin 3) ∘ i.succAbove = ![b, b, a] ∨
        (![a, b, b, a] : Fin 4 → Fin 3) ∘ i.succAbove = ![a, b, a] ∨
        (![a, b, b, a] : Fin 4 → Fin 3) ∘ i.succAbove = ![a, b, b] := by decide
    rcases hdel a b i with h | h | h <;> rw [h] at hi <;>
      [exact absurd hi hbba; exact hi; exact absurd hi habb]
  have hm1 := hmid u v huv h4 hne1
  have hm2 := hmid v w hvw h5 hne2
  have hm3 := hmid w u huw.symm h6 hne3
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective ![u, v, w] (by
    have hinj : Function.Injective (![u, v, w] : Fin 3 → Fin 3) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
  refine ⟨π, ?_⟩
  have hmem : ∀ x ∈ grozeaCode, π ∘ x ∈ C := fun x hx ↦ by
    have hp : ∀ a b c : Fin 3, π ∘ ![a, b, c] = ![π a, π b, π c] := fun a b c ↦ funext fun i ↦ by
      fin_cases i <;> rfl
    simp only [grozeaCode, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hp]
    · exact const_mem_of_isCoveringCode hC u
    · exact const_mem_of_isCoveringCode hC v
    · exact const_mem_of_isCoveringCode hC w
    · exact h1
    · exact hm1
    · exact h4
    · exact h2
    · exact hm2
    · exact h5
    · exact h3
    · exact hm3
    · exact h6
  have hsub : grozeaCode.image (fun x ↦ π ∘ x) ⊆ C := fun y hy ↦
    let ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy; hxy ▸ hmem x hx
  have hinj : Function.Injective (fun x : Fin 3 → Fin 3 ↦ π ∘ x) :=
    fun _ _ h ↦ funext fun i ↦ π.injective (congr_fun h i)
  have hcard_img : (grozeaCode.image (fun x ↦ π ∘ x)).card = 12 := by
    rw [Finset.card_image_of_injective _ hinj, grozeaCode_card]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Uniqueness of Grozea's code: any covering single-insertion code `C ⊆ (Fin 3)^3` of size `12`
equals `grozeaCode` up to permuting the 3 alphabet symbols. -/
theorem grozeaCode_unique_of_card_eq_twelve {C : Finset (Fin 3 → Fin 3)}
    (hC : IsCoveringCode 4 3 (C : Set (Fin 3 → Fin 3))) (hcard : C.card = 12) :
    ∃ π : Equiv.Perm (Fin 3), C = grozeaCode.image (fun x ↦ π ∘ x) := by
  have h_not_in2 : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      ¬ (![b, b, a] ∈ C ∧ ![c, c, a] ∈ C) := fun a b c hab hbc hac ⟨hb, hc⟩ ↦ by
    rcases (out_and_in_end_of_card_twelve hC hcard hab hbc hac).2 with hba | hca <;>
      [exact not_both_end_of_card_twelve hC hcard hab.symm ⟨hb, hba⟩;
       exact not_both_end_of_card_twelve hC hcard hac.symm ⟨hc, hca⟩]
  have h0 : ![0, 0, 1] ∈ C ∨ ![0, 0, 2] ∈ C :=
    (out_and_in_end_of_card_twelve hC hcard (by decide) (by decide) (by decide)).1
  have h1 : ![1, 1, 0] ∈ C ∨ ![1, 1, 2] ∈ C :=
    (out_and_in_end_of_card_twelve hC hcard (by decide) (by decide) (by decide)).1
  have h2 : ![2, 2, 0] ∈ C ∨ ![2, 2, 1] ∈ C :=
    (out_and_in_end_of_card_twelve hC hcard (by decide) (by decide) (by decide)).1
  rcases h0 with h01 | h02
  · have h20 := h2.resolve_right
      fun h ↦ h_not_in2 1 0 2 (by decide) (by decide) (by decide) ⟨h01, h⟩
    have h12 := h1.resolve_left
      fun h ↦ h_not_in2 0 1 2 (by decide) (by decide) (by decide) ⟨h, h20⟩
    exact grozeaCode_of_cycle hC hcard 0 1 2 (by decide) (by decide) (by decide) h01 h12 h20
  · have h10 := h1.resolve_right
      fun h ↦ h_not_in2 2 0 1 (by decide) (by decide) (by decide) ⟨h02, h⟩
    have h21 := h2.resolve_left
      fun h ↦ h_not_in2 0 1 2 (by decide) (by decide) (by decide) ⟨h10, h⟩
    exact grozeaCode_of_cycle hC hcard 0 2 1 (by decide) (by decide) (by decide) h02 h21 h10

end Papers.arxiv_2409_06425
