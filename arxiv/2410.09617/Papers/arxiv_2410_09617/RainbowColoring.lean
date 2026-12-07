module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Minimum Color-Class Size, Extremal Multipartite Graphs, and Rainbow Turán Lemmas

This module formalizes the combinatorial graph constructions, rainbow copy framework, and key
rainbow embedding lemmas from Gerbner, Hama Karim, and Kucheriya (*On Turán-type problems and
the abstract chromatic number*, `arXiv:2410.09617`):

1. **Minimum color-class size $\sigma(F)$**: `minColorClassCard`, optimal coloring attainment,
   positivity, isomorphism invariance, product upper bound, and exact values on complete and
   complete equipartite graphs.
2. **Auxiliary extremal graphs**: unbalanced multipartite graphs $K_{t, n, \dots, n}$
   (`unbalancedMultipartiteGraph`), apex Turán graphs $T(n, r, t)$ (`apexTuranGraph` and
   `IsApexMultipartiteWithParts`), and augmented Turán graphs $T^+(n, r)$ (`turanGraphPlus`)
   with part-size bounds and isomorphism invariance under adding an edge inside any smallest part
   of `turanGraph n r`.
3. **Rainbow copies and rainbow-free proper edge-colorings**: `IsRainbowCopy`,
   `HasRainbowCopy`, and `AdmitsRainbowFreeProperEdgeColoring`, including palette reduction to `ℕ`,
   subgraph monotonicity, isomorphism invariance, and existence for `F`-free finite graphs.
4. **Rainbow embedding lemmas and witnesses**: greedy vertex-by-vertex rainbow embedding into
   $K_{t, n, \dots, n}$ and into $T^+(n, k - 1)$ for edge-critical $k$-chromatic graphs, with
   concrete witnesses on `K_3` and `C_4`.

## Main declarations

- **Minimum color-class size**: `Papers.«arxiv-2410.09617».minColorClassCard`,
  `minColorClassCard_def`, `minColorClassCard_of_isEmpty`,
  `exists_coloring_card_eq_minColorClassCard`, `one_le_minColorClassCard`,
  `minColorClassCard_congr`, `minColorClassCard_mul_chromaticNumber_le`,
  `minColorClassCard_top_fin`, `minColorClassCard_completeEquipartiteGraph`.
- **Auxiliary extremal graphs**: `unbalancedMultipartiteGraph`,
  `chromaticNumber_unbalancedMultipartiteGraph`, `minColorClassCard_unbalancedMultipartiteGraph`,
  `isContained_unbalancedMultipartiteGraph`, `apexTuranGraph`, `apexTuranGraph_zero`,
  `IsApexMultipartiteWithParts`, `IsApexMultipartiteWithParts.congr`,
  `isApexMultipartiteWithParts_apexTuranGraph`, `turanGraphPlus`, `turanGraph_le_turanGraphPlus`,
  `card_edgeFinset_turanGraphPlus`, `card_turanGraph_part_eq`, `card_turanGraph_part_ge`,
  `card_turanGraph_part_pred_eq`, `turanGraphPlus_vertices_mem_smallest_part`,
  `nonempty_iso_turanGraphPlus_of_mem_smallest_part`.
- **Rainbow copies**: `IsRainbowCopy`, `HasRainbowCopy`,
  `AdmitsRainbowFreeProperEdgeColoring`, `admitsRainbowFreeProperEdgeColoring_iff_nat`,
  `AdmitsRainbowFreeProperEdgeColoring.of_isContained`, `admitsRainbowFreeProperEdgeColoring_congr`,
  `admitsRainbowFreeProperEdgeColoring_of_free`.
- **Rainbow embedding theorems and witnesses**:
  `eventually_hasRainbowCopy_unbalancedMultipartiteGraph`,
  `eventually_hasRainbowCopy_turanGraphPlus_of_isEdgeCritical`,
  `eventually_hasRainbowCopy_unbalancedMultipartiteGraph_top_fin_three`,
  `eventually_hasRainbowCopy_turanGraphPlus_top_fin_three`,
  `admitsRainbowFreeProperEdgeColoring_top_fin_three_turanGraph`,
  `admitsRainbowFreeProperEdgeColoring_cycleGraph_four`,
  `isApexMultipartiteWithParts_apexTuranGraph_five_two_one`,
  `card_edgeFinset_turanGraphPlus_six_two`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Line 179 ($\sigma(F)$): `minColorClassCard`.
- Line 181 ($T(n, r, t)$): `apexTuranGraph`, `IsApexMultipartiteWithParts`.
- Lines 285–287 (rainbow Turán problem): `IsRainbowCopy`, `HasRainbowCopy`,
  `AdmitsRainbowFreeProperEdgeColoring`.
- Lines 289–295 (Lemma 3.1, $K_{t, n, \dots, n}$): `unbalancedMultipartiteGraph`,
  `eventually_hasRainbowCopy_unbalancedMultipartiteGraph`.
- Line 313 ($T^+(n, r)$): `turanGraphPlus`,
  `nonempty_iso_turanGraphPlus_of_mem_smallest_part`.
- Lines 366–377 (Proposition 4.5, color-critical $T^+(n, k - 1)$):
  `eventually_hasRainbowCopy_turanGraphPlus_of_isEdgeCritical`.
-/

public section

namespace Papers.arxiv_2410_09617

open Finset SimpleGraph

/-! ### 1. Minimum Color-Class Size -/

section MinColorClassCard

/-- For a finite graph `F`, `minColorClassCard F` (`σ(F)`) is the smallest cardinality of a color
class among all proper colorings of `F` with `F.chromaticNumber.toNat` colors (and `0` when `W` is
empty). -/
@[expose]
noncomputable def minColorClassCard {W : Type*} [Fintype W] (F : SimpleGraph W) : ℕ :=
  sInf {m : ℕ | ∃ (C : F.Coloring (Fin F.chromaticNumber.toNat))
    (i : Fin F.chromaticNumber.toNat), m = (Finset.univ.filter (fun v ↦ C v = i)).card}

lemma minColorClassCard_def {W : Type*} [Fintype W] (F : SimpleGraph W) :
    minColorClassCard F =
      sInf {m : ℕ | ∃ (C : F.Coloring (Fin F.chromaticNumber.toNat))
        (i : Fin F.chromaticNumber.toNat), m = (Finset.univ.filter (fun v ↦ C v = i)).card} :=
  rfl

/-- On an empty vertex type, `minColorClassCard F = 0`. -/
@[simp]
theorem minColorClassCard_of_isEmpty {W : Type*} [Fintype W] [IsEmpty W] (F : SimpleGraph W) :
    minColorClassCard F = 0 := by
  have h0 : F.chromaticNumber.toNat = 0 := by simp
  rw [minColorClassCard_def, h0]
  have hempty : {m : ℕ | ∃ (C : F.Coloring (Fin 0)) (i : Fin 0),
      m = (Finset.univ.filter (fun v ↦ C v = i)).card} = ∅ := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    exact fun _ i ↦ i.elim0
  rw [hempty, Nat.sInf_empty]

private lemma chromaticNumber_toNat_pos {W : Type*} [Finite W] [Nonempty W]
    (F : SimpleGraph W) : 0 < F.chromaticNumber.toNat := by
  have := Fintype.ofFinite W
  have hcol := F.colorable_of_fintype
  have hpos := hcol.chromaticNumber_pos
  have hne : F.chromaticNumber ≠ ⊤ := (hcol.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne
  cases h : F.chromaticNumber with
  | top => exact False.elim (hne h)
  | coe k => rw [h] at hpos; simpa using hpos

private lemma minColorClassCard_set_nonempty {W : Type*} [Fintype W] [Nonempty W]
    (F : SimpleGraph W) :
    {m : ℕ | ∃ (C : F.Coloring (Fin F.chromaticNumber.toNat))
      (i : Fin F.chromaticNumber.toNat),
      m = (Finset.univ.filter (fun v ↦ C v = i)).card}.Nonempty := by
  obtain ⟨C⟩ := F.colorable_chromaticNumber_of_fintype
  exact ⟨_, C, ⟨0, chromaticNumber_toNat_pos F⟩, rfl⟩

/-- Any finite nonempty graph `F` with chromatic number `k` admits a proper `k`-coloring whose
color class `0` has cardinality `minColorClassCard F`. -/
theorem exists_coloring_card_eq_minColorClassCard {W : Type*} [Fintype W] [Nonempty W]
    {F : SimpleGraph W} {k : ℕ} (hχ : F.chromaticNumber = (k : ℕ∞)) :
    ∃ (C : F.Coloring (Fin k)) (hk : 0 < k),
      (Finset.univ.filter (fun v ↦ C v = ⟨0, hk⟩)).card = minColorClassCard F := by
  have hk_eq : F.chromaticNumber.toNat = k := by simp [hχ]
  have hk : 0 < k := hk_eq ▸ chromaticNumber_toNat_pos F
  obtain ⟨C₁, i₁, hmem⟩ := Nat.sInf_mem (minColorClassCard_set_nonempty F)
  let σ := (finCongr hk_eq).trans (Equiv.swap (finCongr hk_eq i₁) ⟨0, hk⟩)
  let C : F.Coloring (Fin k) := F.recolorOfEquiv σ C₁
  have hpt : ∀ v, C v = ⟨0, hk⟩ ↔ C₁ v = i₁ := fun v ↦ by
    change σ (C₁ v) = ⟨0, hk⟩ ↔ C₁ v = i₁; rw [← σ.eq_symm_apply]; simp [σ]
  refine ⟨C, hk, ?_⟩
  have hfilt : Finset.univ.filter (fun v ↦ C v = ⟨0, hk⟩) =
      Finset.univ.filter (fun v ↦ C₁ v = i₁) := by ext v; simp [hpt v]
  rw [hfilt, ← hmem, minColorClassCard_def]

/-- For every finite nonempty graph `F`, `1 ≤ minColorClassCard F`. -/
theorem one_le_minColorClassCard {W : Type*} [Fintype W] [Nonempty W] (F : SimpleGraph W) :
    1 ≤ minColorClassCard F := by
  rw [minColorClassCard_def]
  refine le_csInf (minColorClassCard_set_nonempty F) ?_
  rintro m ⟨C, i, rfl⟩
  have hne : F.chromaticNumber ≠ ⊤ :=
    (F.colorable_of_fintype.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨v, hv⟩ := (F.chromaticNumber_eq_iff_forall_surjective
    F.colorable_chromaticNumber_of_fintype).mp (ENat.natCast_toNat hne).symm C i
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

private lemma minColorClassCard_le_of_iso {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty B] {GA : SimpleGraph A} {GB : SimpleGraph B} (e : GA ≃g GB) :
    minColorClassCard GA ≤ minColorClassCard GB := by
  have hk : GB.chromaticNumber.toNat = GA.chromaticNumber.toNat :=
    congrArg ENat.toNat (chromaticNumber_congr e.symm)
  rw [minColorClassCard_def, minColorClassCard_def]
  refine le_csInf (minColorClassCard_set_nonempty GB) ?_
  rintro m ⟨C, i, rfl⟩
  let C' := GA.recolorOfEquiv (finCongr hk) (C.comap e.toHom)
  refine le_trans (Nat.sInf_le ⟨C', finCongr hk i, rfl⟩) (le_of_eq ?_)
  have hpt : ∀ v, C' v = finCongr hk i ↔ C (e v) = i := fun v ↦
    (finCongr hk).injective.eq_iff
  exact Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact (hpt v).mp hv)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun v' hv' ↦ ⟨e.symm v', by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
      exact (hpt (e.symm v')).mpr (by simpa using hv'), e.apply_symm_apply v'⟩)

/-- Isomorphic finite graphs have the same minimum color-class size. -/
theorem minColorClassCard_congr {W W' : Type*} [Fintype W] [Fintype W']
    {F : SimpleGraph W} {F' : SimpleGraph W'} (e : F ≃g F') :
    minColorClassCard F = minColorClassCard F' := by
  by_cases hW : IsEmpty W
  · have : IsEmpty W' := Function.isEmpty e.symm; simp
  · have : Nonempty W := not_isEmpty_iff.mp hW
    have : Nonempty W' := ⟨e (Classical.arbitrary W)⟩
    exact le_antisymm (minColorClassCard_le_of_iso e) (minColorClassCard_le_of_iso e.symm)

/-- Upper bound: `minColorClassCard F * F.chromaticNumber.toNat ≤ Fintype.card W`. -/
theorem minColorClassCard_mul_chromaticNumber_le {W : Type*} [Fintype W] (F : SimpleGraph W) :
    minColorClassCard F * F.chromaticNumber.toNat ≤ Fintype.card W := by
  by_cases hW : IsEmpty W
  · simp
  · have : Nonempty W := not_isEmpty_iff.mp hW
    obtain ⟨C⟩ := F.colorable_chromaticNumber_of_fintype
    have hsum : Fintype.card W = ∑ i : Fin F.chromaticNumber.toNat,
        (Finset.univ.filter (fun v ↦ C v = i)).card := by
      rw [← Finset.card_univ (α := W), Finset.card_eq_sum_card_fiberwise (f := C)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    rw [hsum]
    calc minColorClassCard F * F.chromaticNumber.toNat
        = ∑ _i : Fin F.chromaticNumber.toNat, minColorClassCard F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin F.chromaticNumber.toNat, (Finset.univ.filter (fun v ↦ C v = i)).card :=
          Finset.sum_le_sum fun i _ ↦ Nat.sInf_le ⟨C, i, rfl⟩

/-- The complete graph on `k ≥ 1` vertices has `minColorClassCard = 1`. -/
theorem minColorClassCard_top_fin {k : ℕ} (hk : 1 ≤ k) :
    minColorClassCard (⊤ : SimpleGraph (Fin k)) = 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h2 := minColorClassCard_mul_chromaticNumber_le (⊤ : SimpleGraph (Fin k))
  simp only [chromaticNumber_top, Fintype.card_fin, ENat.toNat_natCast] at h2
  exact le_antisymm (Nat.le_of_mul_le_mul_right (by simpa using h2) hk)
    (one_le_minColorClassCard _)

private def sigmaFiberEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ι → Type*)
    [∀ i, Fintype (V i)] (i : ι) :
    {v : Σ j, V j // v ∈ Finset.univ.filter (fun v : Σ j, V j ↦ v.1 = i)} ≃ V i where
  toFun v := (Finset.mem_filter.mp v.2).2 ▸ v.1.2
  invFun x := ⟨⟨i, x⟩, by simp⟩
  left_inv := fun ⟨⟨j, x⟩, hj⟩ ↦ by
    have hji : j = i := (Finset.mem_filter.mp hj).2; subst hji; rfl
  right_inv _ := rfl

private lemma completeMultipartiteGraph_colorClass_card_mem {k : ℕ}
    {V : Fin k → Type*} [∀ i, Fintype (V i)] (hV : ∀ i, Nonempty (V i))
    (C : (completeMultipartiteGraph V).Coloring (Fin k)) (c : Fin k) :
    ∃ i : Fin k,
      (Finset.univ.filter (fun v : Σ j, V j ↦ C v = c)).card = Fintype.card (V i) := by
  let rep : Fin k → Σ j, V j := fun j ↦ ⟨j, Classical.arbitrary (V j)⟩
  have hrep_inj : Function.Injective (fun j ↦ C (rep j)) := fun j₁ j₂ heq ↦ by
    by_contra hne
    exact C.valid (show (completeMultipartiteGraph V).Adj (rep j₁) (rep j₂) by simpa [rep]) heq
  have hrep_bij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hrep_inj, rfl⟩
  obtain ⟨i, hi⟩ := hrep_bij.surjective c
  refine ⟨i, ?_⟩
  have hmem_iff : ∀ v : Σ j, V j, C v = c ↔ v.1 = i := fun v ↦ ⟨fun hCv ↦ by
      by_contra hne
      exact C.valid (show (completeMultipartiteGraph V).Adj v (rep i) by simpa [rep])
        (hCv.trans hi.symm),
    by rintro rfl; obtain ⟨j, hj⟩ := hrep_bij.surjective (C v)
       by_cases hji : j = v.1
       · rw [← hj, hji, hi]
       · exact False.elim (C.valid
           (show (completeMultipartiteGraph V).Adj v (rep j) by simpa [rep] using Ne.symm hji)
           hj.symm)⟩
  have hfilt : Finset.univ.filter (fun v : Σ j, V j ↦ C v = c) =
      Finset.univ.filter (fun v : Σ j, V j ↦ v.1 = i) := by ext v; simp [hmem_iff v]
  rw [hfilt, ← Fintype.card_coe]; exact Fintype.card_congr (sigmaFiberEquiv V i)

private lemma minColorClassCard_completeMultipartiteGraph_eq {k t : ℕ} (hk : 1 ≤ k)
    {V : Fin k → Type*} [∀ i, Fintype (V i)] (hV : ∀ i, Nonempty (V i))
    (hle : ∀ i, t ≤ Fintype.card (V i)) (i₀ : Fin k) (hi₀ : Fintype.card (V i₀) = t) :
    minColorClassCard (completeMultipartiteGraph V) = t := by
  have hχ : (completeMultipartiteGraph V).chromaticNumber = k := by
    simpa [Fintype.card_fin] using
      completeMultipartiteGraph.chromaticNumber V (fun i ↦ Classical.arbitrary (V i))
  have htoNat : (completeMultipartiteGraph V).chromaticNumber.toNat = k := by simp [hχ]
  have hne : Nonempty (Σ i, V i) := ⟨⟨⟨0, hk⟩, Classical.arbitrary _⟩⟩
  apply le_antisymm
  · rw [minColorClassCard_def]
    let C₀ := (completeMultipartiteGraph V).recolorOfEquiv (finCongr htoNat.symm)
      (completeMultipartiteGraph.coloring V)
    refine Nat.sInf_le ⟨C₀, (finCongr htoNat.symm) i₀, ?_⟩
    have hfilt : Finset.univ.filter (fun v : Σ i, V i ↦ C₀ v = (finCongr htoNat.symm) i₀) =
        Finset.univ.filter (fun v : Σ i, V i ↦ v.1 = i₀) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (finCongr htoNat.symm).injective.eq_iff
    rw [hfilt, ← Fintype.card_coe, ← hi₀]
    exact Fintype.card_congr (sigmaFiberEquiv V i₀).symm
  · rw [minColorClassCard_def]
    refine le_csInf (minColorClassCard_set_nonempty _) ?_
    rintro m ⟨C, i, rfl⟩
    let C' := (completeMultipartiteGraph V).recolorOfEquiv (finCongr htoNat) C
    obtain ⟨j, hj⟩ := completeMultipartiteGraph_colorClass_card_mem hV C' (finCongr htoNat i)
    have hfilt : Finset.univ.filter (fun v ↦ C v = i) =
        Finset.univ.filter (fun v ↦ C' v = finCongr htoNat i) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (finCongr htoNat).injective.eq_iff.symm
    rw [hfilt, hj]; exact hle j

/-- Every complete equipartite graph `completeEquipartiteGraph k t` (`1 ≤ k`, `1 ≤ t`) has
`minColorClassCard = t`. -/
theorem minColorClassCard_completeEquipartiteGraph {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    minColorClassCard (completeEquipartiteGraph k t) = t := by
  let e : completeEquipartiteGraph k t ≃g completeMultipartiteGraph (fun _ : Fin k ↦ Fin t) :=
    { toEquiv := (Equiv.sigmaEquivProd (Fin k) (Fin t)).symm, map_rel_iff' := by simp }
  rw [minColorClassCard_congr e]
  exact minColorClassCard_completeMultipartiteGraph_eq hk (fun _ ↦ ⟨⟨0, ht⟩⟩)
    (fun _ ↦ by simp) ⟨0, hk⟩ (by simp)

end MinColorClassCard

/-! ### 2. Auxiliary Extremal Graphs -/

section AuxiliaryGraphs

/-- The unbalanced complete `k`-partite graph `K_{t, n, ..., n}` with part `0` of size `t` and
parts `1, ..., k - 1` of size `n`. -/
@[expose]
def unbalancedMultipartiteGraph (k t n : ℕ) :
    SimpleGraph (Σ i : Fin k, Fin (if i.1 = 0 then t else n)) :=
  completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.1 = 0 then t else n))

lemma unbalancedMultipartiteGraph_def (k t n : ℕ) :
    unbalancedMultipartiteGraph k t n =
      completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.1 = 0 then t else n)) :=
  rfl

@[simp, grind =]
theorem unbalancedMultipartiteGraph_adj {k t n : ℕ}
    {u v : Σ i : Fin k, Fin (if i.1 = 0 then t else n)} :
    (unbalancedMultipartiteGraph k t n).Adj u v ↔ u.1 ≠ v.1 :=
  Iff.rfl

instance (k t n : ℕ) : DecidableRel (unbalancedMultipartiteGraph k t n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

/-- The chromatic number of `unbalancedMultipartiteGraph k t n` equals `k` whenever `1 ≤ t` and
either `k ≤ 1` or `1 ≤ n`. -/
theorem chromaticNumber_unbalancedMultipartiteGraph {k t n : ℕ}
    (ht : 1 ≤ t) (hkn : k ≤ 1 ∨ 1 ≤ n) :
    (unbalancedMultipartiteGraph k t n).chromaticNumber = k := by
  by_cases hk0 : k = 0
  · subst hk0
    have : IsEmpty (Σ i : Fin 0, Fin (if i.1 = 0 then t else n)) := ⟨fun v ↦ v.1.elim0⟩
    simp
  · have hpos : ∀ i : Fin k, 0 < if i.1 = 0 then t else n := fun i ↦ by
      split_ifs with h0
      · exact ht
      · exact hkn.elim (fun hk1 ↦ by omega) id
    rw [unbalancedMultipartiteGraph_def]
    simpa [Fintype.card_fin] using completeMultipartiteGraph.chromaticNumber
      (fun i : Fin k ↦ Fin (if i.1 = 0 then t else n)) (fun i ↦ ⟨0, hpos i⟩)

/-- For `1 ≤ k` and `1 ≤ t ≤ n`, `minColorClassCard (unbalancedMultipartiteGraph k t n) = t`. -/
theorem minColorClassCard_unbalancedMultipartiteGraph {k t n : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (htn : t ≤ n) :
    minColorClassCard (unbalancedMultipartiteGraph k t n) = t := by
  rw [unbalancedMultipartiteGraph_def]
  exact minColorClassCard_completeMultipartiteGraph_eq hk
    (fun i ↦ ⟨⟨0, by split_ifs <;> omega⟩⟩)
    (fun i ↦ by simp only [Fintype.card_fin]; split_ifs <;> [exact le_rfl; exact htn])
    ⟨0, hk⟩ (by simp)

/-- Every finite `k`-chromatic graph `F` with `minColorClassCard F ≤ t` and `|W| ≤ n` is
contained in `unbalancedMultipartiteGraph k t n`. -/
theorem isContained_unbalancedMultipartiteGraph {W : Type*} [Fintype W] {F : SimpleGraph W}
    {k t n : ℕ} (hχ : F.chromaticNumber = (k : ℕ∞)) (ht : minColorClassCard F ≤ t)
    (hn : Fintype.card W ≤ n) : F ⊑ unbalancedMultipartiteGraph k t n := by
  by_cases hW : IsEmpty W
  · exact .of_isEmpty
  · have : Nonempty W := not_isEmpty_iff.mp hW
    obtain ⟨C, hk, hC⟩ := exists_coloring_card_eq_minColorClassCard hχ
    let S (i : Fin k) : Finset W := Finset.univ.filter (fun w ↦ C w = i)
    have hEmb (i : Fin k) : Nonempty (S i ↪ Fin (if i.1 = 0 then t else n)) := by
      rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_coe]
      split_ifs with h0
      · exact (show i = ⟨0, hk⟩ from Fin.ext h0) ▸ hC.le.trans ht
      · exact (Finset.card_filter_le _ _).trans ((Finset.card_univ (α := W)).symm ▸ hn)
    let φ (i : Fin k) : S i ↪ Fin (if i.1 = 0 then t else n) := Classical.arbitrary _
    let f : W → Σ i : Fin k, Fin (if i.1 = 0 then t else n) :=
      fun w ↦ ⟨C w, φ (C w) ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩⟩
    refine ⟨⟨⟨f, fun {u v} huv ↦ C.valid huv⟩, fun u v heq ↦ ?_⟩⟩
    have hsub : ∀ {i₁ i₂ : Fin k} (_ : i₁ = i₂) (x₁ : S i₁) (x₂ : S i₂),
        HEq (φ i₁ x₁) (φ i₂ x₂) → (x₁ : W) = (x₂ : W) := by
      rintro i₁ i₂ rfl x₁ x₂ hx; exact congrArg Subtype.val ((φ i₁).injective (eq_of_heq hx))
    exact hsub (congrArg Sigma.fst heq) _ _ (Sigma.ext_iff.mp heq).2

/-- The apex Turán graph `T(n, r, t)`, obtained from `turanGraph (n - t) r` by adding `t`
universal vertices (`0, ..., t - 1` when `t ≤ n`). -/
@[expose]
def apexTuranGraph (n r t : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.1 < t ∨ v.1 < t ∨ (u.1 - t) % r ≠ (v.1 - t) % r)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma apexTuranGraph_def (n r t : ℕ) :
    apexTuranGraph n r t =
      { Adj := fun u v ↦ u ≠ v ∧ (u.1 < t ∨ v.1 < t ∨ (u.1 - t) % r ≠ (v.1 - t) % r)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

@[simp, grind =]
theorem apexTuranGraph_adj {n r t : ℕ} {u v : Fin n} :
    (apexTuranGraph n r t).Adj u v ↔
      u ≠ v ∧ (u.1 < t ∨ v.1 < t ∨ (u.1 - t) % r ≠ (v.1 - t) % r) :=
  Iff.rfl

instance (n r t : ℕ) : DecidableRel (apexTuranGraph n r t).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u.1 < t ∨ v.1 < t ∨ (u.1 - t) % r ≠ (v.1 - t) % r)))

/-- With `t = 0` apex vertices, `apexTuranGraph n r 0` reduces to `turanGraph n r`. -/
@[simp]
theorem apexTuranGraph_zero (n r : ℕ) : apexTuranGraph n r 0 = turanGraph n r := by
  ext u v
  simp only [apexTuranGraph_adj, turanGraph_adj, Nat.not_lt_zero, false_or, tsub_zero,
    and_iff_right_iff_imp]
  intro h heq; subst heq; exact h rfl

/-- A graph `G` satisfies `IsApexMultipartiteWithParts r t G` if there is a `t`-element
set `S` of universal vertices whose complement induces a complete `r`-partite graph. -/
@[expose]
def IsApexMultipartiteWithParts (r t : ℕ) {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ S : Finset W, S.card = t ∧ (∀ u ∈ S, ∀ v : W, v ≠ u → G.Adj u v) ∧
    ∃ (V : Fin r → Type) (_ : ∀ i, Fintype (V i)),
      Nonempty (G.induce (Sᶜ : Set W) ≃g completeMultipartiteGraph V)

lemma isApexMultipartiteWithParts_def (r t : ℕ) {W : Type*} (G : SimpleGraph W) :
    IsApexMultipartiteWithParts r t G =
      (∃ S : Finset W, S.card = t ∧ (∀ u ∈ S, ∀ v : W, v ≠ u → G.Adj u v) ∧
        ∃ (V : Fin r → Type) (_ : ∀ i, Fintype (V i)),
          Nonempty (G.induce (Sᶜ : Set W) ≃g completeMultipartiteGraph V)) :=
  rfl

@[simp, grind =]
theorem isApexMultipartiteWithParts_iff (r t : ℕ) {W : Type*} (G : SimpleGraph W) :
    IsApexMultipartiteWithParts r t G ↔
      ∃ S : Finset W, S.card = t ∧ (∀ u ∈ S, ∀ v : W, v ≠ u → G.Adj u v) ∧
        ∃ (V : Fin r → Type) (_ : ∀ i, Fintype (V i)),
          Nonempty (G.induce (Sᶜ : Set W) ≃g completeMultipartiteGraph V) :=
  Iff.rfl

private lemma isApexMultipartiteWithParts_of_iso {r t : ℕ} {A B : Type*}
    {GA : SimpleGraph A} {GB : SimpleGraph B} (f : GA ≃g GB)
    (h : IsApexMultipartiteWithParts r t GA) : IsApexMultipartiteWithParts r t GB := by
  classical
  obtain ⟨S, hScard, hSuniv, V, hV, ⟨iso⟩⟩ := h
  refine ⟨S.image f, by rw [Finset.card_image_of_injective _ f.injective, hScard], ?_, V, hV, ⟨?_⟩⟩
  · intro u hu v hne
    rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
    have hne₀ : f.symm v ≠ u₀ := fun h ↦ hne (by simpa [h] using (f.apply_symm_apply v).symm)
    simpa using f.map_rel_iff.mpr (hSuniv u₀ hu₀ (f.symm v) hne₀)
  · refine Iso.comp iso ⟨⟨fun v ↦ ⟨f.symm v.1, ?_⟩, fun v ↦ ⟨f v.1, ?_⟩,
      fun v ↦ Subtype.ext (f.apply_symm_apply v.1),
      fun v ↦ Subtype.ext (f.symm_apply_apply v.1)⟩, by intro a b; simp [f.symm.map_rel_iff]⟩
    · have hv := v.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image] at hv ⊢
      exact fun h ↦ hv ⟨f.symm v.1, h, f.apply_symm_apply v.1⟩
    · have hv := v.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image] at hv ⊢
      rintro ⟨a, ha, haeq⟩; exact hv ((f.injective haeq) ▸ ha)

/-- `IsApexMultipartiteWithParts r t` is invariant under graph isomorphism. -/
theorem IsApexMultipartiteWithParts.congr {r t : ℕ} {W W' : Type*}
    {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G') :
    IsApexMultipartiteWithParts r t G ↔ IsApexMultipartiteWithParts r t G' :=
  ⟨isApexMultipartiteWithParts_of_iso e, isApexMultipartiteWithParts_of_iso e.symm⟩

/-- For `t ≤ n` and either `1 ≤ r` or `n = t`, `apexTuranGraph n r t` satisfies
`IsApexMultipartiteWithParts r t`. -/
theorem isApexMultipartiteWithParts_apexTuranGraph {n r t : ℕ}
    (ht : t ≤ n) (hr : 1 ≤ r ∨ n = t) :
    IsApexMultipartiteWithParts r t (apexTuranGraph n r t) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun u ↦ u.1 < t)
  have hScard : S.card = t := by
    rw [← Fintype.card_fin t, ← Finset.card_univ]
    refine Finset.card_bij (fun u hu ↦ ⟨u.1, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin t → ℕ) h))
      (fun i _ ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
        rfl⟩)
  refine ⟨S, hScard, fun u hu _ hne ↦ ⟨hne.symm, Or.inl (Finset.mem_filter.mp hu).2⟩, ?_⟩
  rcases eq_or_ne n t with rfl | hne
  · refine ⟨fun _ ↦ Fin 0, fun _ ↦ inferInstance, ⟨?_⟩⟩
    have hE₁ : IsEmpty (Sᶜ : Set (Fin n)) := ⟨fun v ↦ by
      have hv := v.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv
      exact hv v.1.2⟩
    have hE₂ : IsEmpty (Σ _ : Fin r, Fin 0) := ⟨fun v ↦ v.2.elim0⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, fun {a} ↦ isEmptyElim a⟩
  · have hr1 : 1 ≤ r := hr.resolve_right hne
    let V : Fin r → Type := fun i ↦ {x : Fin (n - t) // x.1 % r = i.1}
    refine ⟨V, fun _ ↦ inferInstance, ⟨?_⟩⟩
    have mem_compl_iff : ∀ u : Fin n, u ∈ (Sᶜ : Set (Fin n)) ↔ t ≤ u.1 := fun u ↦ by simp [S]
    refine ⟨⟨fun v ↦ ⟨⟨(v.1.1 - t) % r, Nat.mod_lt _ hr1⟩,
        ⟨⟨v.1.1 - t, by have := (mem_compl_iff v.1).mp v.2; omega⟩, rfl⟩⟩,
      fun ⟨_, x⟩ ↦ ⟨⟨x.1.1 + t, by have := x.1.2; omega⟩, (mem_compl_iff _).mpr (by dsimp; omega)⟩,
      fun v ↦ Subtype.ext (Fin.ext (by have := (mem_compl_iff v.1).mp v.2; dsimp; omega)),
      fun ⟨i, x⟩ ↦ ?_⟩, fun {u v} ↦ ?_⟩
    · have hival : (x.1.1 + t - t) % r = i.1 := by simpa [Nat.add_sub_cancel] using x.2
      refine Sigma.ext (Fin.ext hival) ?_
      rw [Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hival])]
      simp
    · have hu : t ≤ u.1.1 := (mem_compl_iff u.1).mp u.2
      have hv : t ≤ v.1.1 := (mem_compl_iff v.1).mp v.2
      change (⟨(u.1.1 - t) % r, Nat.mod_lt _ hr1⟩ : Fin r) ≠
          ⟨(v.1.1 - t) % r, Nat.mod_lt _ hr1⟩ ↔ (apexTuranGraph n r t).Adj u.1 v.1
      rw [apexTuranGraph_adj]; simp only [ne_eq, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨fun heq ↦ h (by rw [heq]), Or.inr (Or.inr h)⟩,
        fun ⟨_, h⟩ ↦ by rcases h with h | h | h <;> [omega; omega; exact h]⟩

/-- The augmented Turán graph `T^+(n, r)` obtained from `turanGraph n r` by adding one edge
inside the smallest part `r - 1` when `1 ≤ r` and `2 * r ≤ n` (and equal to `turanGraph n r`
otherwise). -/
@[expose]
def turanGraphPlus (n r : ℕ) : SimpleGraph (Fin n) :=
  if h : 1 ≤ r ∧ 2 * r ≤ n then
    turanGraph n r ⊔ SimpleGraph.edge ⟨r - 1, by omega⟩ ⟨2 * r - 1, by omega⟩
  else
    turanGraph n r

lemma turanGraphPlus_def (n r : ℕ) :
    turanGraphPlus n r =
      if h : 1 ≤ r ∧ 2 * r ≤ n then
        turanGraph n r ⊔ SimpleGraph.edge ⟨r - 1, by omega⟩ ⟨2 * r - 1, by omega⟩
      else
        turanGraph n r :=
  rfl

/-- Unfolding of `turanGraphPlus n r` under `1 ≤ r` and `2 * r ≤ n`. -/
theorem turanGraphPlus_of_le {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    turanGraphPlus n r =
      turanGraph n r ⊔ SimpleGraph.edge ⟨r - 1, by omega⟩ ⟨2 * r - 1, by omega⟩ := by
  simp [turanGraphPlus_def, hr, hn]

@[simp, grind =]
theorem turanGraphPlus_adj {n r : ℕ} {u v : Fin n} :
    (turanGraphPlus n r).Adj u v ↔
      (turanGraph n r).Adj u v ∨
        (1 ≤ r ∧ 2 * r ≤ n ∧
          ((u.1 = r - 1 ∧ v.1 = 2 * r - 1) ∨ (u.1 = 2 * r - 1 ∧ v.1 = r - 1))) := by
  rw [turanGraphPlus_def]
  split_ifs with h
  · simp only [sup_adj, edge_adj, Fin.ext_iff, ne_eq]
    constructor
    · rintro (hadj | ⟨huv, _⟩) <;> [exact Or.inl hadj; exact Or.inr ⟨h.1, h.2, huv⟩]
    · rintro (hadj | ⟨_, _, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩)
      · exact Or.inl hadj
      · exact Or.inr ⟨Or.inl ⟨hu, hv⟩, by omega⟩
      · exact Or.inr ⟨Or.inr ⟨hu, hv⟩, by omega⟩
  · exact ⟨Or.inl, fun hadj ↦ hadj.elim id fun ⟨h1, h2, _⟩ ↦ False.elim (h ⟨h1, h2⟩)⟩

instance (n r : ℕ) : DecidableRel (turanGraphPlus n r).Adj :=
  fun _ _ ↦ decidable_of_iff' _ turanGraphPlus_adj

/-- `turanGraph n r` is a spanning subgraph of `turanGraphPlus n r`. -/
theorem turanGraph_le_turanGraphPlus (n r : ℕ) : turanGraph n r ≤ turanGraphPlus n r :=
  fun _ _ huv ↦ turanGraphPlus_adj.mpr (Or.inl huv)

/-- For `1 ≤ r` and `2 * r ≤ n`, `turanGraphPlus n r` has `turanNumber n r + 1` edges. -/
theorem card_edgeFinset_turanGraphPlus {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    #(turanGraphPlus n r).edgeFinset = turanNumber n r + 1 := by
  have hne : (⟨r - 1, by omega⟩ : Fin n) ≠ ⟨2 * r - 1, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  have hnadj : ¬ (turanGraph n r).Adj ⟨r - 1, by omega⟩ ⟨2 * r - 1, by omega⟩ := by
    rw [turanGraph_adj, not_not]
    have h1 : (r - 1) % r = r - 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (2 * r - 1) % r = r - 1 := by
      rw [show 2 * r - 1 = (r - 1) + 1 * r by omega, Nat.add_mul_mod_self_right, h1]
    exact h1.trans h2.symm
  have hed : (turanGraphPlus n r).edgeFinset =
      (turanGraph n r ⊔ SimpleGraph.edge ⟨r - 1, by omega⟩ ⟨2 * r - 1, by omega⟩).edgeFinset := by
    ext e; simp [turanGraphPlus_of_le hr hn]
  rw [hed]
  exact (turanGraph n r).card_edgeFinset_sup_edge hnadj hne

/-- Exact cardinality of part `i < r` in `turanGraph n r`. -/
theorem card_turanGraph_part_eq {n r i : ℕ} (hr : 1 ≤ r) (hi : i < r) :
    #(Finset.univ.filter (fun v : Fin n ↦ v.1 % r = i)) =
      if i < n % r then n / r + 1 else n / r := by
  have hdiv := Nat.div_add_mod n r
  let m : ℕ := if i < n % r then n / r + 1 else n / r
  change #(Finset.univ.filter (fun v : Fin n ↦ v.1 % r = i)) = m
  rw [← Fintype.card_fin m, ← Finset.card_univ]
  refine Finset.card_bij (fun v hv ↦ ⟨v.1 / r, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · have hvmod : v.1 % r = i := (Finset.mem_filter.mp hv).2
    have hvr := Nat.div_add_mod v.1 r
    have hlt := v.2; have hrem : n % r < r := Nat.mod_lt n hr
    dsimp only [m]
    split_ifs with hlt_rem
    · by_contra hge
      have h1 := Nat.mul_le_mul_left r (Nat.le_of_not_lt hge); rw [Nat.mul_add_one] at h1; omega
    · by_contra hge
      have h1 := Nat.mul_le_mul_left r (Nat.le_of_not_lt hge); omega
  · intro v₁ hv₁ v₂ hv₂ heq
    have hd : v₁.1 / r = v₂.1 / r := congrArg Fin.val heq
    exact Fin.ext (calc v₁.1 = r * (v₁.1 / r) + v₁.1 % r := (Nat.div_add_mod _ _).symm
      _ = r * (v₂.1 / r) + v₂.1 % r := by
          rw [hd, (Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2]
      _ = v₂.1 := Nat.div_add_mod _ _)
  · intro q _
    have hq_lt : q.1 * r + i < n := by
      have hq2 := q.2; dsimp only [m] at hq2
      split_ifs at hq2 with hlt_rem
      · have h1 := Nat.mul_le_mul_right r (Nat.lt_succ_iff.mp hq2)
        have h2 : (n / r) * r = r * (n / r) := Nat.mul_comm _ _; omega
      · have h1 := Nat.mul_le_mul_right r hq2
        have h2 : (n / r) * r = r * (n / r) := Nat.mul_comm _ _
        rw [Nat.add_one_mul] at h1; omega
    refine ⟨⟨q.1 * r + i, hq_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
    · dsimp; rw [mul_comm q.1 r, Nat.mul_add_div hr, Nat.div_eq_of_lt hi, add_zero]

/-- Every part `i < r` of `turanGraph n r` has size at least `n / r`. -/
theorem card_turanGraph_part_ge {n r i : ℕ} (hr : 1 ≤ r) (hi : i < r) :
    n / r ≤ #(Finset.univ.filter (fun v : Fin n ↦ v.1 % r = i)) := by
  rw [card_turanGraph_part_eq hr hi]; split_ifs <;> omega

/-- Part `r - 1` of `turanGraph n r` has size `n / r`, attaining the minimum part size. -/
theorem card_turanGraph_part_pred_eq {n r : ℕ} (hr : 1 ≤ r) :
    #(Finset.univ.filter (fun v : Fin n ↦ v.1 % r = r - 1)) = n / r := by
  rw [card_turanGraph_part_eq hr (by omega)]
  have hmod : n % r < r := Nat.mod_lt n hr
  simp [show ¬ r - 1 < n % r by omega]

/-- The two endpoints of the extra edge in `turanGraphPlus n r` are distinct vertices lying in
part `r - 1`. -/
theorem turanGraphPlus_vertices_mem_smallest_part {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    (⟨r - 1, by omega⟩ : Fin n) ≠ ⟨2 * r - 1, by omega⟩ ∧
      (⟨r - 1, by omega⟩ : Fin n).1 % r = r - 1 ∧
      (⟨2 * r - 1, by omega⟩ : Fin n).1 % r = r - 1 := by
  refine ⟨by simp only [ne_eq, Fin.ext_iff]; omega, ?_, ?_⟩
  · dsimp; exact Nat.mod_eq_of_lt (by omega)
  · dsimp; rw [show 2 * r - 1 = (r - 1) + 1 * r by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- Adding an edge between any two distinct vertices in any minimum-cardinality part
`{v : Fin n | v.1 % r = i}` (`#(part i) = n / r`, `i < r`) of `turanGraph n r` yields a graph
isomorphic to `turanGraphPlus n r`. -/
theorem nonempty_iso_turanGraphPlus_of_mem_smallest_part {n r i : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n)
    (hi : i < r) (hmin : #(Finset.univ.filter (fun v : Fin n ↦ v.1 % r = i)) = n / r)
    {u v : Fin n} (huv : u ≠ v) (hu : u.1 % r = i) (hv : v.1 % r = i) :
    Nonempty ((turanGraph n r ⊔ SimpleGraph.edge u v) ≃g turanGraphPlus n r) := by
  classical
  let u₀ : Fin n := ⟨r - 1, by omega⟩; let v₀ : Fin n := ⟨2 * r - 1, by omega⟩
  obtain ⟨huv₀, hu₀, hv₀⟩ := turanGraphPlus_vertices_mem_smallest_part hr hn
  let P (j : Fin r) : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ x.1 % r = j.1)
  let jᵢ : Fin r := ⟨i, hi⟩; let j₀ : Fin r := ⟨r - 1, by omega⟩
  have hu_mem : u ∈ P jᵢ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hv_mem : v ∈ P jᵢ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hu₀_mem : u₀ ∈ P j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩
  have hv₀_mem : v₀ ∈ P j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩
  have hPi_card : Fintype.card (P jᵢ) = Fintype.card (P j₀) := by
    rw [Fintype.card_coe, Fintype.card_coe, show (P jᵢ).card = n / r from hmin,
      show (P j₀).card = n / r from card_turanGraph_part_pred_eq hr]
  let φ₀ : P jᵢ ≃ P j₀ := Fintype.equivOfCardEq hPi_card
  let φ₁ : P jᵢ ≃ P j₀ := φ₀.trans (Equiv.swap (φ₀ ⟨u, hu_mem⟩) ⟨u₀, hu₀_mem⟩)
  have hφ₁_u : φ₁ ⟨u, hu_mem⟩ = ⟨u₀, hu₀_mem⟩ := Equiv.swap_apply_left _ _
  have hφ₁_ne : φ₁ ⟨v, hv_mem⟩ ≠ ⟨u₀, hu₀_mem⟩ := fun h ↦
    huv (Subtype.ext_iff.mp (φ₁.injective (h.trans hφ₁_u.symm))).symm
  have huv₀_sub : (⟨u₀, hu₀_mem⟩ : P j₀) ≠ ⟨v₀, hv₀_mem⟩ := fun h ↦ huv₀ (congrArg Subtype.val h)
  let φ : P jᵢ ≃ P j₀ := φ₁.trans (Equiv.swap (φ₁ ⟨v, hv_mem⟩) ⟨v₀, hv₀_mem⟩)
  have hφ_u : (φ ⟨u, hu_mem⟩).1 = u₀ := by
    change (Equiv.swap (φ₁ ⟨v, hv_mem⟩) ⟨v₀, hv₀_mem⟩ (φ₁ ⟨u, hu_mem⟩)).1 = u₀
    rw [hφ₁_u, Equiv.swap_apply_of_ne_of_ne hφ₁_ne.symm huv₀_sub]
  have hφ_v : (φ ⟨v, hv_mem⟩).1 = v₀ := by
    change (Equiv.swap (φ₁ ⟨v, hv_mem⟩) ⟨v₀, hv₀_mem⟩ (φ₁ ⟨v, hv_mem⟩)).1 = v₀
    rw [Equiv.swap_apply_left]
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ if hx1 : x ∈ P jᵢ then (φ ⟨x, hx1⟩).1
        else if hx2 : x ∈ P j₀ then (φ.symm ⟨x, hx2⟩).1 else x
      invFun := fun y ↦ if hy1 : y ∈ P j₀ then (φ.symm ⟨y, hy1⟩).1
        else if hy2 : y ∈ P jᵢ then (φ ⟨y, hy2⟩).1 else y
      left_inv := fun x ↦ by
        dsimp; by_cases hx1 : x ∈ P jᵢ
        · simp [hx1, (φ ⟨x, hx1⟩).2]
        · by_cases hx2 : x ∈ P j₀
          · have hm := (φ.symm ⟨x, hx2⟩).2
            have h0 : (φ.symm ⟨x, hx2⟩).1 ∉ P j₀ := fun h0 ↦ hx1 <|
              (Fin.ext ((Finset.mem_filter.mp hm).2.symm.trans (Finset.mem_filter.mp h0).2)) ▸ hx2
            simp [hx1, hx2, h0, hm]
          · simp [hx1, hx2]
      right_inv := fun y ↦ by
        dsimp; by_cases hy1 : y ∈ P j₀
        · simp [hy1, (φ.symm ⟨y, hy1⟩).2]
        · by_cases hy2 : y ∈ P jᵢ
          · have hm := (φ ⟨y, hy2⟩).2
            have hi_mem : (φ ⟨y, hy2⟩).1 ∉ P jᵢ := fun hi' ↦ hy1 <|
              (Fin.ext ((Finset.mem_filter.mp hi').2.symm.trans (Finset.mem_filter.mp hm).2)) ▸ hy2
            simp [hy1, hy2, hi_mem, hm]
          · simp [hy1, hy2] }
  let π : Equiv.Perm (Fin r) := Equiv.swap jᵢ j₀
  have hmod_σ : ∀ x : Fin n, (σ x).1 % r = (π ⟨x.1 % r, Nat.mod_lt x.1 hr⟩).1 := fun x ↦ by
    dsimp [σ]; split_ifs with hx1 hx2
    · have hxj : (⟨x.1 % r, Nat.mod_lt x.1 hr⟩ : Fin r) = jᵢ :=
        Fin.ext (Finset.mem_filter.mp hx1).2
      rw [(Finset.mem_filter.mp (φ ⟨x, hx1⟩).2).2, hxj, Equiv.swap_apply_left]
    · have hxj : (⟨x.1 % r, Nat.mod_lt x.1 hr⟩ : Fin r) = j₀ :=
        Fin.ext (Finset.mem_filter.mp hx2).2
      rw [(Finset.mem_filter.mp (φ.symm ⟨x, hx2⟩).2).2, hxj, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, congrArg Fin.val h⟩))
        (fun h ↦ hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, congrArg Fin.val h⟩))]
  have hσ_u : σ u = u₀ := by dsimp [σ]; simp [hu_mem, hφ_u]
  have hσ_v : σ v = v₀ := by dsimp [σ]; simp [hv_mem, hφ_v]
  refine ⟨⟨σ, fun {a b} ↦ ?_⟩⟩
  rw [turanGraphPlus_of_le hr hn]; simp only [sup_adj, turanGraph_adj, edge_adj]
  have hturan : (σ a).1 % r ≠ (σ b).1 % r ↔ a.1 % r ≠ b.1 % r := by
    rw [hmod_σ a, hmod_σ b]
    exact Fin.val_injective.ne_iff.trans (π.injective.ne_iff.trans (by simp [Fin.ext_iff]))
  have hedge : s(σ a, σ b) = s(u₀, v₀) ∧ σ a ≠ σ b ↔ s(a, b) = s(u, v) ∧ a ≠ b := by
    rw [← hσ_u, ← hσ_v, show s(σ a, σ b) = Sym2.map σ s(a, b) from rfl,
      show s(σ u, σ v) = Sym2.map σ s(u, v) from rfl,
      (Sym2.map.injective σ.injective).eq_iff, σ.injective.ne_iff]
  have hedge_iff :
      ((σ a = u₀ ∧ σ b = v₀ ∨ σ a = v₀ ∧ σ b = u₀) ∧ σ a ≠ σ b) ↔
        ((a = u ∧ b = v ∨ a = v ∧ b = u) ∧ a ≠ b) := by
    simpa only [Sym2.eq_iff] using hedge
  rw [hturan, hedge_iff]

end AuxiliaryGraphs

/-! ### 3. Rainbow Copies and Rainbow-Free Proper Edge-Colorings -/

section RainbowCopies

private def copyEdgeMap {W V : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy F G) : F.edgeSet ↪ G.edgeSet :=
  f.mapEdgeSet

private lemma copyEdgeMap_apply {W V : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy F G) (e : F.edgeSet) :
    (copyEdgeMap f e : Sym2 V) = Sym2.map f (e : Sym2 W) :=
  rfl

private lemma copyEdgeMap_comp {W V X : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    {H : SimpleGraph X} (g : Copy G H) (f : Copy F G) (e : F.edgeSet) :
    copyEdgeMap (g.comp f) e = copyEdgeMap g (copyEdgeMap f e) := by
  apply Subtype.ext
  change Sym2.map (g ∘ f) (e : Sym2 W) = Sym2.map g (Sym2.map f (e : Sym2 W))
  rw [Sym2.map_map]

/-- A copy `f : Copy F G` is a *rainbow copy* under `c : G.EdgeLabeling α` if distinct edges
of `F` map to edges of `G` with distinct colors. -/
@[expose]
def IsRainbowCopy {W V α : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (c : G.EdgeLabeling α) (f : Copy F G) : Prop :=
  Function.Injective (fun e : F.edgeSet ↦ c (f.mapEdgeSet e))

lemma isRainbowCopy_def {W V α : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (c : G.EdgeLabeling α) (f : Copy F G) :
    IsRainbowCopy c f = Function.Injective (fun e : F.edgeSet ↦ c (f.mapEdgeSet e)) :=
  rfl

@[simp, grind =]
theorem isRainbowCopy_iff {W V α : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {f : Copy F G} :
    IsRainbowCopy c f ↔ Function.Injective (fun e : F.edgeSet ↦ c (f.mapEdgeSet e)) :=
  Iff.rfl

/-- Endpoint characterization of `IsRainbowCopy`. -/
theorem isRainbowCopy_iff_forall_adj {W V α : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {f : Copy F G} :
    IsRainbowCopy c f ↔
      ∀ {u₁ v₁ u₂ v₂ : W} (h₁ : F.Adj u₁ v₁) (h₂ : F.Adj u₂ v₂),
        c.get (f u₁) (f v₁) (f.toHom.map_adj h₁) =
          c.get (f u₂) (f v₂) (f.toHom.map_adj h₂) → s(u₁, v₁) = s(u₂, v₂) := by
  rw [isRainbowCopy_iff]
  constructor
  · intro hinj u₁ v₁ u₂ v₂ h₁ h₂ hcol
    exact congrArg Subtype.val (@hinj ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ hcol)
  · intro h ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ hcol
    induction s₁ using Sym2.ind with | _ u₁ v₁ =>
    induction s₂ using Sym2.ind with | _ u₂ v₂ =>
    exact Subtype.ext (h h₁ h₂ hcol)

/-- Pullback transport of `IsRainbowCopy` along a copy `g : Copy G H`. -/
theorem isRainbowCopy_pullback_iff {W V X α : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    {H : SimpleGraph X} {c : H.EdgeLabeling α} {g : Copy G H} {f : Copy F G} :
    IsRainbowCopy (c.pullback g.toHom) f ↔ IsRainbowCopy c (g.comp f) := by
  simp only [isRainbowCopy_iff, EdgeLabeling.pullback_apply]
  change Function.Injective (fun e ↦ c (copyEdgeMap g (copyEdgeMap f e))) ↔
    Function.Injective (fun e ↦ c (copyEdgeMap (g.comp f) e))
  simp_rw [copyEdgeMap_comp]

/-- Precomposing a copy `f : Copy F G` with a graph isomorphism `e : F' ≃g F` preserves
`IsRainbowCopy`. -/
theorem isRainbowCopy_comp_iso_iff {W W' V α : Type*} {F : SimpleGraph W}
    {F' : SimpleGraph W'} {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (e : F' ≃g F) (f : Copy F G) :
    IsRainbowCopy c (f.comp e.toCopy) ↔ IsRainbowCopy c f := by
  simp only [isRainbowCopy_iff]
  change Function.Injective (fun x ↦ c (copyEdgeMap (f.comp e.toCopy) x)) ↔
    Function.Injective (fun x ↦ c (copyEdgeMap f x))
  simp_rw [copyEdgeMap_comp]
  have hid : ∀ x : F.edgeSet, copyEdgeMap e.toCopy (copyEdgeMap e.symm.toCopy x) = x := fun x ↦ by
    apply Subtype.ext
    change Sym2.map e (Sym2.map e.symm (x : Sym2 W)) = (x : Sym2 W); rw [Sym2.map_map]; simp
  constructor
  · intro hinj x₁ x₂ heq
    exact (copyEdgeMap e.symm.toCopy).injective
      (@hinj (copyEdgeMap e.symm.toCopy x₁) (copyEdgeMap e.symm.toCopy x₂)
        (by simpa [hid] using heq))
  · intro hinj x₁ x₂ heq; exact (copyEdgeMap e.toCopy).injective (hinj heq)

/-- Postcomposing an edge labeling with an injective color map preserves `IsRainbowCopy`. -/
theorem IsRainbowCopy.compRight_of_injective {W V α β : Type*} {F : SimpleGraph W}
    {G : SimpleGraph V} {c : G.EdgeLabeling α} {f : Copy F G}
    (hc : IsRainbowCopy c f) {φ : α → β} (hφ : Function.Injective φ) :
    IsRainbowCopy (c.compRight φ) f :=
  fun _ _ h ↦ hc (hφ h)

/-- An edge labeling `c : G.EdgeLabeling α` *contains a rainbow copy* of `F` (`HasRainbowCopy F c`)
if there exists a rainbow copy `f : Copy F G` under `c`. -/
@[expose]
def HasRainbowCopy {W V α : Type*} (F : SimpleGraph W) {G : SimpleGraph V}
    (c : G.EdgeLabeling α) : Prop :=
  ∃ f : Copy F G, IsRainbowCopy c f

lemma hasRainbowCopy_def {W V α : Type*} (F : SimpleGraph W) {G : SimpleGraph V}
    (c : G.EdgeLabeling α) :
    HasRainbowCopy F c = (∃ f : Copy F G, IsRainbowCopy c f) :=
  rfl

@[simp, grind =]
theorem hasRainbowCopy_iff {W V α : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} :
    HasRainbowCopy F c ↔ ∃ f : Copy F G, IsRainbowCopy c f :=
  Iff.rfl

/-- Pulling back a rainbow copy of `F` along `g : Copy G H` yields a rainbow copy in `H`. -/
theorem HasRainbowCopy.of_pullback {W V X α : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    {H : SimpleGraph X} {c : H.EdgeLabeling α} {g : Copy G H}
    (h : HasRainbowCopy F (c.pullback g.toHom)) : HasRainbowCopy F c := by
  obtain ⟨f, hf⟩ := h; exact ⟨g.comp f, isRainbowCopy_pullback_iff.mp hf⟩

/-- `HasRainbowCopy` is invariant under isomorphism of the pattern graph `F`. -/
theorem hasRainbowCopy_congr_left {W W' V α : Type*} {F : SimpleGraph W}
    {F' : SimpleGraph W'} {G : SimpleGraph V} {c : G.EdgeLabeling α} (e : F ≃g F') :
    HasRainbowCopy F c ↔ HasRainbowCopy F' c :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f.comp e.symm.toCopy, (isRainbowCopy_comp_iso_iff e.symm f).mpr hf⟩,
   fun ⟨f, hf⟩ ↦ ⟨f.comp e.toCopy, (isRainbowCopy_comp_iso_iff e f).mpr hf⟩⟩

/-- `HasRainbowCopy` is invariant under pulling back along a host graph isomorphism. -/
theorem hasRainbowCopy_pullback_iso_iff {W V V' α : Type*} {F : SimpleGraph W}
    {G : SimpleGraph V} {G' : SimpleGraph V'} {c : G.EdgeLabeling α} (e : G' ≃g G) :
    HasRainbowCopy F (c.pullback e.toHom) ↔ HasRainbowCopy F c := by
  constructor
  · exact HasRainbowCopy.of_pullback (g := e.toCopy)
  · rintro ⟨f, hf⟩
    refine ⟨e.symm.toCopy.comp f, fun e₁ e₂ heq ↦ hf ?_⟩
    simp only [EdgeLabeling.pullback_apply] at heq
    change c (e.toHom.mapEdgeSet (copyEdgeMap (e.symm.toCopy.comp f) e₁)) =
      c (e.toHom.mapEdgeSet (copyEdgeMap (e.symm.toCopy.comp f) e₂)) at heq
    rw [copyEdgeMap_comp, copyEdgeMap_comp] at heq
    have hid : ∀ x : G.edgeSet, e.toHom.mapEdgeSet (copyEdgeMap e.symm.toCopy x) = x := fun x ↦ by
      apply Subtype.ext
      change Sym2.map e (Sym2.map e.symm (x : Sym2 V)) = (x : Sym2 V); rw [Sym2.map_map]; simp
    simp only [hid] at heq
    exact heq

/-- Any graph admitting a rainbow copy of `F` contains `F`. -/
theorem HasRainbowCopy.isContained {W V α : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (h : HasRainbowCopy F c) : F ⊑ G :=
  ⟨h.choose⟩

/-- An `F`-free graph admits no rainbow copy of `F` under any edge labeling. -/
theorem not_hasRainbowCopy_of_free {W V α : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (hfree : F.Free G) (c : G.EdgeLabeling α) : ¬ HasRainbowCopy F c :=
  fun h ↦ hfree h.isContained

/-- A graph `G` admits a rainbow-`F`-free proper edge-coloring if there exists a proper
edge-coloring `c : G.EdgeLabeling α` (`α : Type`) containing no rainbow copy of `F`. -/
@[expose]
def AdmitsRainbowFreeProperEdgeColoring {W V : Type*} (F : SimpleGraph W)
    (G : SimpleGraph V) : Prop :=
  ∃ (α : Type) (c : G.EdgeLabeling α), G.IsProperEdgeColoring c ∧ ¬ HasRainbowCopy F c

lemma admitsRainbowFreeProperEdgeColoring_def {W V : Type*} (F : SimpleGraph W)
    (G : SimpleGraph V) :
    AdmitsRainbowFreeProperEdgeColoring F G =
      (∃ (α : Type) (c : G.EdgeLabeling α), G.IsProperEdgeColoring c ∧ ¬ HasRainbowCopy F c) :=
  rfl

@[simp, grind =]
theorem admitsRainbowFreeProperEdgeColoring_iff {W V : Type*} {F : SimpleGraph W}
    {G : SimpleGraph V} :
    AdmitsRainbowFreeProperEdgeColoring F G ↔
      ∃ (α : Type) (c : G.EdgeLabeling α), G.IsProperEdgeColoring c ∧ ¬ HasRainbowCopy F c :=
  Iff.rfl

/-- On a finite host graph, admitting a rainbow-`F`-free proper edge-coloring is equivalent to
admitting one with palette `ℕ`. -/
theorem admitsRainbowFreeProperEdgeColoring_iff_nat {W V : Type*} [Finite V]
    {F : SimpleGraph W} {G : SimpleGraph V} :
    AdmitsRainbowFreeProperEdgeColoring F G ↔
      ∃ c : G.EdgeLabeling ℕ, G.IsProperEdgeColoring c ∧ ¬ HasRainbowCopy F c := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨α, c, hc_prop, hc_nr⟩
    let S : Finset α := Finset.univ.image c
    let eS : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
    let φ : α → ℕ := fun a ↦ if ha : a ∈ S then (eS ⟨a, ha⟩).1 else 0
    have hφ_inj : ∀ e₁ e₂ : G.edgeSet, φ (c e₁) = φ (c e₂) → c e₁ = c e₂ := fun e₁ e₂ heq ↦ by
      have h1 := Finset.mem_image_of_mem c (Finset.mem_univ e₁)
      have h2 := Finset.mem_image_of_mem c (Finset.mem_univ e₂)
      dsimp only [φ] at heq
      split_ifs at heq <;>
        first | contradiction | exact congrArg Subtype.val (eS.injective (Fin.ext heq))
    refine ⟨c.compRight φ, fun e₁ e₂ hadj hcol ↦ hc_prop hadj (hφ_inj e₁ e₂ hcol), ?_⟩
    rintro ⟨f, hf⟩; exact hc_nr ⟨f, fun e₁ e₂ heq ↦ hf (by simp [heq])⟩
  · rintro ⟨c, hc_prop, hc_nr⟩; exact ⟨ℕ, c, hc_prop, hc_nr⟩

/-- Downward closure: if `H ⊑ G` and `G` admits a rainbow-`F`-free proper edge-coloring, then so
does `H`. -/
theorem AdmitsRainbowFreeProperEdgeColoring.of_isContained {W V U : Type*}
    {F : SimpleGraph W} {H : SimpleGraph U} {G : SimpleGraph V}
    (hHG : H ⊑ G) (hG : AdmitsRainbowFreeProperEdgeColoring F G) :
    AdmitsRainbowFreeProperEdgeColoring F H := by
  obtain ⟨g⟩ := hHG; obtain ⟨α, c, hc_prop, hc_nr⟩ := hG
  exact ⟨α, c.pullback g.toHom, hc_prop.pullback_of_injective g.toHom g.injective,
    fun h ↦ hc_nr h.of_pullback⟩

private lemma admitsRainbowFreeProperEdgeColoring_of_iso {A B C D : Type*}
    {FA : SimpleGraph A} {FB : SimpleGraph B} {GC : SimpleGraph C} {GD : SimpleGraph D}
    (f : FA ≃g FB) (g : GC ≃g GD) (h : AdmitsRainbowFreeProperEdgeColoring FA GC) :
    AdmitsRainbowFreeProperEdgeColoring FB GD := by
  obtain ⟨α, c, hc_prop, hc_nr⟩ := h
  refine ⟨α, c.pullback g.symm.toHom,
    hc_prop.pullback_of_injective g.symm.toHom g.symm.injective, fun hrc ↦ hc_nr ?_⟩
  exact (hasRainbowCopy_congr_left f).mpr ((hasRainbowCopy_pullback_iso_iff g.symm).mp hrc)

/-- `AdmitsRainbowFreeProperEdgeColoring` is invariant under isomorphism in both arguments. -/
theorem admitsRainbowFreeProperEdgeColoring_congr {W W' V V' : Type*}
    {F : SimpleGraph W} {F' : SimpleGraph W'} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (eF : F ≃g F') (eG : G ≃g G') :
    AdmitsRainbowFreeProperEdgeColoring F G ↔ AdmitsRainbowFreeProperEdgeColoring F' G' :=
  ⟨admitsRainbowFreeProperEdgeColoring_of_iso eF eG,
   admitsRainbowFreeProperEdgeColoring_of_iso eF.symm eG.symm⟩

/-- Every finite `F`-free graph admits a rainbow-`F`-free proper edge-coloring (by assigning a
distinct color to every edge). -/
theorem admitsRainbowFreeProperEdgeColoring_of_free {W V : Type*} [Finite V]
    {F : SimpleGraph W} {G : SimpleGraph V} (hfree : F.Free G) :
    AdmitsRainbowFreeProperEdgeColoring F G := by
  classical
  have := Fintype.ofFinite V
  let e : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) := Fintype.equivFin G.edgeSet
  let c : G.EdgeLabeling ℕ := fun edge ↦ (e edge).1
  refine ⟨ℕ, c, fun e₁ e₂ hadj hcol ↦ ?_, not_hasRainbowCopy_of_free hfree c⟩
  exact G.lineGraph.ne_of_adj hadj (e.injective (Fin.ext hcol))

end RainbowCopies

/-! ### 4. Rainbow Embedding Lemmas and Concrete Witnesses -/

section RainbowEmbeddings

private def IsPartialRainbow {W V α : Type*} (F : SimpleGraph W) (G : SimpleGraph V)
    (c : G.EdgeLabeling α) {m : ℕ} (e : Fin m ≃ W) (s : ℕ) (φ : Fin m → V) : Prop :=
  (∀ {a b : Fin m}, a.1 < s → b.1 < s → φ a = φ b → a = b) ∧
  (∀ {a b : Fin m}, a.1 < s → b.1 < s → F.Adj (e a) (e b) → G.Adj (φ a) (φ b)) ∧
  (∀ {a₁ b₁ a₂ b₂ : Fin m}, a₁.1 < s → b₁.1 < s → a₂.1 < s → b₂.1 < s →
    ∀ (_ : F.Adj (e a₁) (e b₁)) (_ : F.Adj (e a₂) (e b₂))
      (hg₁ : G.Adj (φ a₁) (φ b₁)) (hg₂ : G.Adj (φ a₂) (φ b₂)),
    c.get (φ a₁) (φ b₁) hg₁ = c.get (φ a₂) (φ b₂) hg₂ → s(a₁, b₁) = s(a₂, b₂))

private lemma hasRainbowCopy_of_isPartialRainbow {W V α : Type*}
    {F : SimpleGraph W} {G : SimpleGraph V} {c : G.EdgeLabeling α}
    {m : ℕ} {e : Fin m ≃ W} {φ : Fin m → V} (h : IsPartialRainbow F G c e m φ) :
    HasRainbowCopy F c := by
  let f : Copy F G :=
    ⟨⟨fun w ↦ φ (e.symm w), fun {w₁ w₂} hw ↦
        h.2.1 (e.symm w₁).2 (e.symm w₂).2 (by simpa using hw)⟩,
      fun w₁ w₂ heq ↦ e.symm.injective (h.1 (e.symm w₁).2 (e.symm w₂).2 heq)⟩
  refine ⟨f, (isRainbowCopy_iff_forall_adj).mpr fun {u₁ v₁ u₂ v₂} h₁ h₂ hcol ↦ ?_⟩
  have hsym := h.2.2 (e.symm u₁).2 (e.symm v₁).2 (e.symm u₂).2 (e.symm v₂).2
    (by simpa using h₁) (by simpa using h₂) (f.toHom.map_adj h₁) (f.toHom.map_adj h₂) hcol
  simpa [Sym2.map_mk] using congrArg (Sym2.map e) hsym

private lemma partialRainbow_step {W V α : Type*}
    {F : SimpleGraph W} {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) {m : ℕ} (e : Fin m ≃ W)
    {s : ℕ} (hs : s < m) {φ : Fin m → V} (hφ : IsPartialRainbow F G c e s φ)
    (pool : Finset V) (hpool_card : m + m * m ^ 2 ≤ pool.card)
    (hpool_adj : ∀ v ∈ pool, ∀ a : Fin m, a.1 < s →
      F.Adj (e ⟨s, hs⟩) (e a) → G.Adj v (φ a)) :
    ∃ v ∈ pool, IsPartialRainbow F G c e (s + 1) (Function.update φ ⟨s, hs⟩ v) := by
  classical
  let idx : Fin m := ⟨s, hs⟩
  let prevVerts : Finset (Fin m) := Finset.univ.filter (fun a : Fin m ↦ a.1 < s)
  have hprev_lt : prevVerts.card < m := by
    have hss : prevVerts ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦ by
      have : idx ∈ prevVerts := h.symm ▸ Finset.mem_univ idx; simp [prevVerts, idx] at this
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
  let usedVerts := prevVerts.image φ
  have husedVerts_card : usedVerts.card ≤ m - 1 := by
    have hle : usedVerts.card ≤ prevVerts.card := Finset.card_image_le; omega
  let prevPairs := (Finset.univ : Finset (Fin m × Fin m)).filter
    fun p ↦ p.1.1 < s ∧ p.2.1 < s ∧ F.Adj (e p.1) (e p.2)
  let usedColors : Finset α := prevPairs.biUnion fun p ↦
    if h : G.Adj (φ p.1) (φ p.2) then {c.get (φ p.1) (φ p.2) h} else ∅
  have husedColors_card : usedColors.card ≤ m ^ 2 := by
    calc usedColors.card ≤ ∑ p ∈ prevPairs, (if h : G.Adj (φ p.1) (φ p.2) then
            ({c.get (φ p.1) (φ p.2) h} : Finset α) else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ prevPairs, 1 := Finset.sum_le_sum fun p _ ↦ by split_ifs <;> simp
      _ = prevPairs.card := by simp
      _ ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_filter_le _ _
      _ = m ^ 2 := by simp [sq]
  let badFor (a : Fin m) (γ : α) : Finset V :=
    pool.filter fun v ↦ ∃ h : G.Adj v (φ a), c.get v (φ a) h = γ
  have hbadFor_card (a : Fin m) (γ : α) : (badFor a γ).card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁
      v₂ hv₂ ↦ by
    obtain ⟨h₁, hc₁⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨h₂, hc₂⟩ := (Finset.mem_filter.mp hv₂).2
    refine (isProperEdgeColoring_iff_forall_adj).mp hc (φ a) v₁ v₂ h₁.symm h₂.symm ?_
    simpa [EdgeLabeling.get_eq, Sym2.eq_swap] using hc₁.trans hc₂.symm
  let badEdges := (prevVerts ×ˢ usedColors).biUnion fun p ↦ badFor p.1 p.2
  have hbadEdges_card : badEdges.card ≤ m * m ^ 2 := by
    calc badEdges.card
        ≤ ∑ p ∈ prevVerts ×ˢ usedColors, (badFor p.1 p.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ prevVerts ×ˢ usedColors, 1 := Finset.sum_le_sum fun p _ ↦ hbadFor_card p.1 p.2
      _ = prevVerts.card * usedColors.card := by simp [Finset.card_product]
      _ ≤ m * m ^ 2 := Nat.mul_le_mul hprev_lt.le husedColors_card
  have hforbid_lt : (pool ∩ (usedVerts ∪ badEdges)).card < pool.card := by
    have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := pool)
      (s₂ := usedVerts ∪ badEdges))
    have h2 := Finset.card_union_le usedVerts badEdges
    have hm_pos : 1 ≤ m := by omega
    omega
  obtain ⟨v, hv_pool, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforbid_lt
  have hv_nv : v ∉ usedVerts :=
    fun h ↦ hv_not (Finset.mem_inter.mpr ⟨hv_pool, Finset.mem_union_left _ h⟩)
  have hv_ne : v ∉ badEdges :=
    fun h ↦ hv_not (Finset.mem_inter.mpr ⟨hv_pool, Finset.mem_union_right _ h⟩)
  let φ' : Fin m → V := Function.update φ idx v
  have hφ'_lt : ∀ {a : Fin m}, a.1 < s → φ' a = φ a := fun {a} ha ↦
    Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp [idx] at this; omega) v φ
  have hφ'_idx : φ' idx = v := Function.update_self idx v φ
  have hsc : ∀ {a : Fin m}, a.1 < s + 1 → a.1 < s ∨ a = idx := fun {a} ha ↦
    (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha)).imp_right Fin.ext
  have hinj : ∀ {a b : Fin m}, a.1 < s + 1 → b.1 < s + 1 → φ' a = φ' b → a = b := by
    intro a b ha hb heq
    rcases hsc ha with ha' | rfl <;> rcases hsc hb with hb' | rfl
    · exact hφ.1 ha' hb' (by simpa [hφ'_lt ha', hφ'_lt hb'] using heq)
    · exact False.elim (hv_nv (Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha'⟩,
          by simpa [hφ'_lt ha', hφ'_idx] using heq⟩))
    · exact False.elim (hv_nv (Finset.mem_image.mpr
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb'⟩,
          by simpa [hφ'_lt hb', hφ'_idx] using heq.symm⟩))
    · rfl
  have hhom : ∀ {a b : Fin m}, a.1 < s + 1 → b.1 < s + 1 → F.Adj (e a) (e b) →
      G.Adj (φ' a) (φ' b) := by
    intro a b ha hb hf
    rcases hsc ha with ha' | rfl <;> rcases hsc hb with hb' | rfl
    · rw [hφ'_lt ha', hφ'_lt hb']; exact hφ.2.1 ha' hb' hf
    · rw [hφ'_lt ha', hφ'_idx]; exact (hpool_adj v hv_pool a ha' hf.symm).symm
    · rw [hφ'_idx, hφ'_lt hb']; exact hpool_adj v hv_pool b hb' hf
    · exact False.elim (F.loopless.irrefl _ hf)
  have hget_lt : ∀ {a b : Fin m} (ha : a.1 < s) (hb : b.1 < s) (hg' : G.Adj (φ' a) (φ' b))
      (hg : G.Adj (φ a) (φ b)), c.get (φ' a) (φ' b) hg' = c.get (φ a) (φ b) hg := fun ha hb _ _ ↦ by
    simp [EdgeLabeling.get_eq, hφ'_lt ha, hφ'_lt hb]
  have h_ep : ∀ {a b : Fin m}, a.1 < s + 1 → b.1 < s + 1 → F.Adj (e a) (e b) →
      (a = idx ∨ b = idx) → ∃ x : Fin m, x.1 < s ∧ s(a, b) = s(idx, x) ∧ F.Adj (e idx) (e x) ∧
        ∀ (hg' : G.Adj (φ' a) (φ' b)) (hx : G.Adj v (φ x)),
          c.get (φ' a) (φ' b) hg' = c.get v (φ x) hx := by
    intro a b ha hb hf hab; rcases hab with rfl | rfl
    · have hb' := (hsc hb).resolve_right (fun h ↦ F.loopless.irrefl _ (h ▸ hf))
      exact ⟨b, hb', rfl, hf, fun _ _ ↦ by simp [EdgeLabeling.get_eq, hφ'_idx, hφ'_lt hb']⟩
    · have ha' := (hsc ha).resolve_right (fun h ↦ F.loopless.irrefl _ (h ▸ hf))
      exact ⟨a, ha', Sym2.eq_swap, hf.symm, fun _ _ ↦ by
        simp [EdgeLabeling.get_eq, hφ'_idx, hφ'_lt ha', Sym2.eq_swap]⟩
  have h_diff : ∀ {a₁ b₁ a₂ b₂ : Fin m}, a₁.1 < s + 1 → b₁.1 < s + 1 → (a₁ = idx ∨ b₁ = idx) →
      a₂.1 < s → b₂.1 < s → ∀ (hf₁ : F.Adj (e a₁) (e b₁)) (hf₂ : F.Adj (e a₂) (e b₂))
        (hg₁ : G.Adj (φ' a₁) (φ' b₁)) (hg₂ : G.Adj (φ' a₂) (φ' b₂)),
      c.get (φ' a₁) (φ' b₁) hg₁ = c.get (φ' a₂) (φ' b₂) hg₂ → False := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ hidx ha₂ hb₂ hf₁ hf₂ hg₁ hg₂ hcol
    obtain ⟨x, hx, _, hf_x, hc_x⟩ := h_ep ha₁ hb₁ hf₁ hidx
    have hadj1 := hpool_adj v hv_pool x hx hf_x; have hadj2 := hφ.2.1 ha₂ hb₂ hf₂
    have hcol_mem : c.get (φ a₂) (φ b₂) hadj2 ∈ usedColors := Finset.mem_biUnion.mpr
      ⟨(a₂, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₂, hb₂, hf₂⟩, by simp [hadj2]⟩
    have hbad : v ∈ badFor x (c.get (φ a₂) (φ b₂) hadj2) := Finset.mem_filter.mpr
      ⟨hv_pool, hadj1, (hc_x hg₁ hadj1).symm.trans (hcol.trans (hget_lt ha₂ hb₂ hg₂ hadj2))⟩
    exact hv_ne (Finset.mem_biUnion.mpr ⟨(x, c.get (φ a₂) (φ b₂) hadj2),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hcol_mem⟩, hbad⟩)
  refine ⟨v, hv_pool, hinj, hhom, fun {a₁ b₁ a₂ b₂} ha₁ hb₁ ha₂ hb₂ hf₁ hf₂ hg₁ hg₂ hcol ↦ ?_⟩
  by_cases h1 : a₁ = idx ∨ b₁ = idx <;> by_cases h2 : a₂ = idx ∨ b₂ = idx
  · obtain ⟨x₁, hx₁, hs₁, hf₁', hc₁⟩ := h_ep ha₁ hb₁ hf₁ h1
    obtain ⟨x₂, hx₂, hs₂, hf₂', hc₂⟩ := h_ep ha₂ hb₂ hf₂ h2
    have hax₁ := hpool_adj v hv_pool x₁ hx₁ hf₁'; have hax₂ := hpool_adj v hv_pool x₂ hx₂ hf₂'
    have hφeq := (isProperEdgeColoring_iff_forall_adj).mp hc v (φ x₁) (φ x₂) hax₁ hax₂
      ((hc₁ hg₁ hax₁).symm.trans (hcol.trans (hc₂ hg₂ hax₂)))
    rw [hs₁, hs₂, hφ.1 hx₁ hx₂ hφeq]
  · obtain ⟨ha₂', hb₂'⟩ := not_or.mp h2
    exact False.elim (h_diff ha₁ hb₁ h1 ((hsc ha₂).resolve_right ha₂')
      ((hsc hb₂).resolve_right hb₂') hf₁ hf₂ hg₁ hg₂ hcol)
  · obtain ⟨ha₁', hb₁'⟩ := not_or.mp h1
    exact False.elim (h_diff ha₂ hb₂ h2 ((hsc ha₁).resolve_right ha₁')
      ((hsc hb₁).resolve_right hb₁') hf₂ hf₁ hg₂ hg₁ hcol.symm)
  · obtain ⟨ha₁', hb₁'⟩ := not_or.mp h1; obtain ⟨ha₂', hb₂'⟩ := not_or.mp h2
    have ha₁s := (hsc ha₁).resolve_right ha₁'; have hb₁s := (hsc hb₁).resolve_right hb₁'
    have ha₂s := (hsc ha₂).resolve_right ha₂'; have hb₂s := (hsc hb₂).resolve_right hb₂'
    have h1g := hφ.2.1 ha₁s hb₁s hf₁; have h2g := hφ.2.1 ha₂s hb₂s hf₂
    exact hφ.2.2 ha₁s hb₁s ha₂s hb₂s hf₁ hf₂ h1g h2g
      ((hget_lt ha₁s hb₁s hg₁ h1g).symm.trans (hcol.trans (hget_lt ha₂s hb₂s hg₂ h2g)))

private lemma partialRainbow_run {W V α : Type*}
    {F : SimpleGraph W} {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) {m : ℕ} (e : Fin m ≃ W)
    (P : Fin m → V → Prop) (pool : Fin m → Finset V)
    (hpool_mem : ∀ (idx : Fin m) (v : V), v ∈ pool idx → P idx v)
    {s₀ : ℕ} (hpool_card : ∀ idx : Fin m, s₀ ≤ idx.1 → m + m * m ^ 2 ≤ (pool idx).card)
    (hpool_adj : ∀ (idx a : Fin m) (v u : V),
      s₀ ≤ idx.1 → a.1 < idx.1 → v ∈ pool idx → P a u → F.Adj (e idx) (e a) → G.Adj v u)
    (φ₀ : Fin m → V) (hφ₀ : IsPartialRainbow F G c e s₀ φ₀)
    (hP₀ : ∀ a : Fin m, a.1 < s₀ → P a (φ₀ a)) :
    ∀ d : ℕ, s₀ + d ≤ m →
      ∃ φ : Fin m → V, IsPartialRainbow F G c e (s₀ + d) φ ∧
        ∀ a : Fin m, a.1 < s₀ + d → P a (φ a) := by
  intro d hd
  induction d with
  | zero => exact ⟨φ₀, hφ₀, hP₀⟩
  | succ d ih =>
    obtain ⟨φ, hφ, hP⟩ := ih (by omega)
    let idx : Fin m := ⟨s₀ + d, by omega⟩
    have hidx : s₀ ≤ idx.1 := Nat.le_add_right s₀ d
    obtain ⟨v, hv_pool, hφ'⟩ := partialRainbow_step hc e (by omega : s₀ + d < m) hφ
      (pool idx) (hpool_card idx hidx)
      (fun v hv a ha hf ↦ hpool_adj idx a v (φ a) hidx ha hv (hP a ha) hf)
    refine ⟨Function.update φ idx v, hφ', fun a ha ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with hlt | heq
    · have hne : a ≠ idx := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
      rw [Function.update_of_ne hne]; exact hP a hlt
    · have haeq : a = idx := Fin.ext heq
      subst haeq; rw [Function.update_self]; exact hpool_mem idx v hv_pool

/-- For any finite nonempty graph `F` with `F.chromaticNumber = k` and `minColorClassCard F = t`,
every sufficiently large `unbalancedMultipartiteGraph k t n` (`K_{t, n, ..., n}`) contains a
rainbow copy of `F` under every proper edge-coloring. -/
theorem eventually_hasRainbowCopy_unbalancedMultipartiteGraph {W : Type*} [Fintype W] [Nonempty W]
    (F : SimpleGraph W) {k t : ℕ} (hχ : F.chromaticNumber = (k : ℕ∞))
    (ht : minColorClassCard F = t) :
    ∀ᶠ n in Filter.atTop, ∀ {α : Type*}
      (c : (unbalancedMultipartiteGraph k t n).EdgeLabeling α),
      (unbalancedMultipartiteGraph k t n).IsProperEdgeColoring c → HasRainbowCopy F c := by
  classical
  let m : ℕ := Fintype.card W
  refine Filter.eventually_atTop.mpr ⟨max 1 (m + m * m ^ 2), fun n hn {α} c hc ↦ ?_⟩
  have hnm : m + m * m ^ 2 ≤ n := (le_max_right 1 _).trans hn
  obtain ⟨C, hk, hC⟩ := exists_coloring_card_eq_minColorClassCard hχ
  have ht_pos : 0 < t := ht ▸ one_le_minColorClassCard F
  let Y₀ : Finset W := Finset.univ.filter (fun w ↦ C w = ⟨0, hk⟩)
  have hY₀_card : Y₀.card = t := hC.trans ht
  have ht_le_m : t ≤ m := hY₀_card ▸ (Finset.card_le_univ Y₀)
  let Yrest : Finset W := Finset.univ \ Y₀
  have hYrest_card : Yrest.card = m - t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y₀), Finset.card_univ, hY₀_card]
  let e₁ : Fin t ≃ Y₀ := (Fintype.equivFinOfCardEq (by simpa using hY₀_card)).symm
  let e₂ : Fin (m - t) ≃ Yrest := (Fintype.equivFinOfCardEq (by simpa using hYrest_card)).symm
  let eSum : Fin t ⊕ Fin (m - t) ≃ W :=
    { toFun := Sum.elim (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)
      invFun := fun w ↦ if hw : w ∈ Y₀ then Sum.inl (e₁.symm ⟨w, hw⟩)
        else Sum.inr (e₂.symm ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩)
      left_inv := fun s ↦ by rcases s with i | j <;> [simp; simp [(Finset.mem_sdiff.mp (e₂ j).2).2]]
      right_inv := fun w ↦ by by_cases hw : w ∈ Y₀ <;> simp [hw] }
  let e : Fin m ≃ W :=
    (finCongr (Nat.add_sub_of_le ht_le_m).symm).trans (finSumFinEquiv.symm.trans eSum)
  have he_lt : ∀ a : Fin m, a.1 < t ↔ e a ∈ Y₀ := fun a ↦ by
    have he_eq : e a =
        eSum (finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le ht_le_m).symm a)) := rfl
    by_cases ha : a.1 < t
    · have hsum : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le ht_le_m).symm a) =
          Sum.inl ⟨a.1, ha⟩ := finSumFinEquiv.injective (by simp [Fin.ext_iff])
      rw [he_eq, hsum]; simp [eSum, ha]
    · have hsum : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le ht_le_m).symm a) =
          Sum.inr ⟨a.1 - t, by omega⟩ :=
        finSumFinEquiv.injective (Fin.ext (by simp; omega))
      rw [he_eq, hsum]; simp [eSum, ha, (Finset.mem_sdiff.mp (e₂ _).2).2]
  let G := unbalancedMultipartiteGraph k t n
  let V := Σ i : Fin k, Fin (if i.1 = 0 then t else n)
  let φ₀ : Fin m → V := fun a ↦
    if ha : a.1 < t then ⟨⟨0, hk⟩, ⟨a.1, by simp [ha]⟩⟩ else ⟨⟨0, hk⟩, ⟨0, by simp [ht_pos]⟩⟩
  let P (a : Fin m) (u : V) : Prop := u.1 = C (e a)
  let pool (idx : Fin m) : Finset V :=
    if h0 : (C (e idx)).1 = 0 then ∅
    else Finset.univ.map ⟨fun x : Fin n ↦ ⟨C (e idx), Fin.cast (by simp [h0]) x⟩,
      fun x₁ x₂ h ↦ Fin.cast_injective _ (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩
  have hpool_mem : ∀ idx v, v ∈ pool idx → P idx v := fun idx v hv ↦ by
    dsimp only [pool] at hv; split_ifs at hv with h0
    · simp at hv
    · rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; rfl
  have hpool_card : ∀ idx : Fin m, t ≤ idx.1 → m + m * m ^ 2 ≤ (pool idx).card :=
    fun idx hidx ↦ by
    have hnot : e idx ∉ Y₀ := fun h ↦ absurd ((he_lt idx).mpr h) (not_lt.mpr hidx)
    have h0 : (C (e idx)).1 ≠ 0 := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h⟩)
    simp only [pool, h0, ↓reduceDIte, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact hnm
  have hφ₀ : IsPartialRainbow F G c e t φ₀ := by
    refine ⟨fun {a b} ha hb heq ↦ ?_, fun {a b} ha hb hf ↦ ?_,
      fun {a₁ b₁} _ _ ha₁ hb₁ _ _ hf₁ _ _ _ ↦ ?_⟩
    · simp only [φ₀, ha, hb, ↓reduceDIte] at heq
      have hval : (⟨a.1, by simp [ha]⟩ : Fin (if (0 : ℕ) = 0 then t else n)) =
          ⟨b.1, by simp [hb]⟩ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      exact Fin.ext (congrArg (Fin.val : Fin (if (0 : ℕ) = 0 then t else n) → ℕ) hval)
    · exact False.elim (C.valid hf ((Finset.mem_filter.mp ((he_lt a).mp ha)).2.trans
        (Finset.mem_filter.mp ((he_lt b).mp hb)).2.symm))
    · exact False.elim (C.valid hf₁ ((Finset.mem_filter.mp ((he_lt a₁).mp ha₁)).2.trans
        (Finset.mem_filter.mp ((he_lt b₁).mp hb₁)).2.symm))
  have hP₀ : ∀ a : Fin m, a.1 < t → P a (φ₀ a) := fun a ha ↦ by
    simp [P, φ₀, ha, (Finset.mem_filter.mp ((he_lt a).mp ha)).2]
  obtain ⟨φ, hφ, _⟩ := partialRainbow_run hc e P pool hpool_mem hpool_card
    (fun idx a v u _ _ hv hPu hf ↦ by
      rw [unbalancedMultipartiteGraph_adj, hpool_mem idx v hv, hPu]; exact C.valid hf)
    φ₀ hφ₀ hP₀ (m - t) (Nat.add_sub_of_le ht_le_m).le
  rw [Nat.add_sub_of_le ht_le_m] at hφ
  exact hasRainbowCopy_of_isPartialRainbow hφ

/-- For any finite edge-critical graph `F` with `F.chromaticNumber = k`, every sufficiently large
augmented Turán graph `turanGraphPlus n (k - 1)` (`T^+(n, k - 1)`) contains a rainbow copy of `F`
under every proper edge-coloring. -/
theorem eventually_hasRainbowCopy_turanGraphPlus_of_isEdgeCritical {W : Type*} [Finite W]
    (F : SimpleGraph W) {k : ℕ} (hχ : F.chromaticNumber = (k : ℕ∞)) (hcrit : F.IsEdgeCritical) :
    ∀ᶠ n in Filter.atTop, ∀ {α : Type*} (c : (turanGraphPlus n (k - 1)).EdgeLabeling α),
      (turanGraphPlus n (k - 1)).IsProperEdgeColoring c → HasRainbowCopy F c := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨u', v', huv'⟩ := hcrit.exists_adj
  have hk2 : 2 ≤ k := by
    have h2 : (2 : ℕ∞) ≤ F.chromaticNumber := two_le_chromaticNumber_of_adj huv'
    rw [hχ] at h2; exact_mod_cast h2
  let ℓ : ℕ := k - 1; have hℓ : 1 ≤ ℓ := by omega
  have hχℓ : F.chromaticNumber = ((ℓ + 1 : ℕ) : ℕ∞) := by
    have hkeq : ℓ + 1 = k := by omega
    rw [hkeq]; exact hχ
  obtain ⟨u₀, v₀, huv₀, ⟨C₀⟩⟩ := (isEdgeCritical_iff_exists_adj_colorable hχℓ).mp hcrit
  let i_last : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hC₀_eq : C₀ u₀ = C₀ v₀ := by
    by_contra hne
    have hcolF : F.Colorable ℓ := ⟨Coloring.mk C₀ fun {a b} hab ↦ by
      by_cases hpair : s(a, b) = s(u₀, v₀)
      · rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact Ne.symm hne]
      · exact C₀.valid (deleteEdges_adj.mpr ⟨hab, hpair⟩)⟩
    exact (chromaticNumber_eq_iff_colorable_not_colorable.mp hχℓ).2 hcolF
  let C : (F.deleteEdges {s(u₀, v₀)}).Coloring (Fin ℓ) :=
    (F.deleteEdges {s(u₀, v₀)}).recolorOfEquiv (Equiv.swap (C₀ u₀) i_last) C₀
  have hCu₀ : C u₀ = i_last := by simp [C]
  have hCv₀ : C v₀ = i_last := by simp [C, ← hC₀_eq]
  let m : ℕ := Fintype.card W
  have h2m : 2 ≤ m := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, huv₀.ne⟩
  let e₀ : Fin m ≃ W := (Fintype.equivFin W).symm
  let e₁ : Fin m ≃ W := (Equiv.swap ⟨0, by omega⟩ (e₀.symm u₀)).trans e₀
  have he₁_0 : e₁ ⟨0, by omega⟩ = u₀ := by simp [e₁]
  have he₁_ne : e₁.symm v₀ ≠ ⟨0, by omega⟩ := fun h ↦ by
    have := congrArg e₁ h; simp [he₁_0, huv₀.ne.symm] at this
  let e : Fin m ≃ W := (Equiv.swap ⟨1, by omega⟩ (e₁.symm v₀)).trans e₁
  have he0 : e ⟨0, by omega⟩ = u₀ := by
    dsimp [e]; rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) he₁_ne.symm, he₁_0]
  have he1 : e ⟨1, by omega⟩ = v₀ := by simp [e]
  refine Filter.eventually_atTop.mpr ⟨max (2 * ℓ) (ℓ * (m + m * m ^ 2)), fun n hn {α} c hc ↦ ?_⟩
  have hn2ℓ : 2 * ℓ ≤ n := (le_max_left _ _).trans hn
  have hnm : m + m * m ^ 2 ≤ n / ℓ :=
    (Nat.le_div_iff_mul_le hℓ).mpr (by rw [mul_comm]; exact (le_max_right _ _).trans hn)
  let G := turanGraphPlus n ℓ
  let x₀ : Fin n := ⟨ℓ - 1, by omega⟩; let y₀ : Fin n := ⟨2 * ℓ - 1, by omega⟩
  obtain ⟨hxy₀_ne, hx₀_mod, hy₀_mod⟩ := turanGraphPlus_vertices_mem_smallest_part hℓ hn2ℓ
  have hxy₀_adj : G.Adj x₀ y₀ := turanGraphPlus_adj.mpr (Or.inr ⟨hℓ, hn2ℓ, Or.inl ⟨rfl, rfl⟩⟩)
  let φ₀ : Fin m → Fin n := fun a ↦
    if a.1 = 0 then x₀ else if a.1 = 1 then y₀ else ⟨0, by omega⟩
  let P (a : Fin m) (u : Fin n) : Prop := u.1 % ℓ = (C (e a)).1
  let pool (idx : Fin m) : Finset (Fin n) :=
    Finset.univ.filter (fun v : Fin n ↦ v.1 % ℓ = (C (e idx)).1)
  have hpool_card : ∀ idx : Fin m, 2 ≤ idx.1 → m + m * m ^ 2 ≤ (pool idx).card :=
    fun idx _ ↦ hnm.trans (card_turanGraph_part_ge hℓ (C (e idx)).2)
  have hpool_adj : ∀ (idx a : Fin m) (v u : Fin n),
      2 ≤ idx.1 → a.1 < idx.1 → v ∈ pool idx → P a u → F.Adj (e idx) (e a) → G.Adj v u := by
    intro idx a v u hidx _ hv hPu hf
    have hne0 : idx ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : idx ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hpair : s(e idx, e a) ≠ s(u₀, v₀) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;>
        [exact hne0 (e.injective (h1.trans he0.symm)); exact hne1 (e.injective (h1.trans he1.symm))]
    have hCne : (C (e idx)).1 ≠ (C (e a)).1 :=
      Fin.val_injective.ne (C.valid (deleteEdges_adj.mpr ⟨hf, hpair⟩))
    refine turanGraph_le_turanGraphPlus n ℓ ?_
    rw [turanGraph_adj, (Finset.mem_filter.mp hv).2, hPu]; exact hCne
  have hφ₀ : IsPartialRainbow F G c e 2 φ₀ := by
    refine ⟨fun {a b} ha hb heq ↦ ?_, fun {a b} ha hb hf ↦ ?_,
      fun {a₁ b₁ a₂ b₂} ha₁ hb₁ ha₂ hb₂ _ _ _ _ _ ↦ ?_⟩
    · rcases (by omega : a.1 = 0 ∨ a.1 = 1) with ha0 | ha1 <;>
        rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb0 | hb1
      · exact Fin.ext (ha0.trans hb0.symm)
      · simp only [φ₀, ha0, hb1, ↓reduceIte, one_ne_zero] at heq; exact False.elim (hxy₀_ne heq)
      · simp only [φ₀, ha1, hb0, ↓reduceIte, one_ne_zero] at heq
        exact False.elim (hxy₀_ne.symm heq)
      · exact Fin.ext (ha1.trans hb1.symm)
    · rcases (by omega : a.1 = 0 ∨ a.1 = 1) with ha0 | ha1 <;>
        rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb0 | hb1
      · exact False.elim (F.loopless.irrefl _
          (by rw [show a = b from Fin.ext (ha0.trans hb0.symm)] at hf; exact hf))
      · simpa [φ₀, ha0, hb1] using hxy₀_adj
      · simpa [φ₀, ha1, hb0] using hxy₀_adj.symm
      · exact False.elim (F.loopless.irrefl _
          (by rw [show a = b from Fin.ext (ha1.trans hb1.symm)] at hf; exact hf))
    · have hne1 : a₁ ≠ b₁ := fun h ↦ F.loopless.irrefl _ (h ▸ ‹F.Adj (e a₁) (e b₁)›)
      have hne2 : a₂ ≠ b₂ := fun h ↦ F.loopless.irrefl _ (h ▸ ‹F.Adj (e a₂) (e b₂)›)
      have hp1 : a₁.1 = 0 ∧ b₁.1 = 1 ∨ a₁.1 = 1 ∧ b₁.1 = 0 := by omega
      have hp2 : a₂.1 = 0 ∧ b₂.1 = 1 ∨ a₂.1 = 1 ∧ b₂.1 = 0 := by omega
      rcases hp1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hp2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · simp [Fin.ext_iff, h1a, h1b, h2a, h2b]
      · rw [Sym2.eq_swap]; simp [Fin.ext_iff, h1a, h1b, h2a, h2b]
      · rw [Sym2.eq_swap]; simp [Fin.ext_iff, h1a, h1b, h2a, h2b]
      · simp [Fin.ext_iff, h1a, h1b, h2a, h2b]
  have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_two h2m
  have hm1 : 1 < m := h2m
  have hP₀ : ∀ a : Fin m, a.1 < 2 → P a (φ₀ a) := fun a ha ↦ by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with ha0 | ha1
    · rw [show a = ⟨0, hm0⟩ from Fin.ext (Nat.lt_one_iff.mp ha0)]
      simp only [P, φ₀, ↓reduceIte, he0, hCu₀, i_last]; exact hx₀_mod
    · rw [show a = ⟨1, hm1⟩ from Fin.ext ha1]
      simp only [P, φ₀, one_ne_zero, ↓reduceIte, he1, hCv₀, i_last]; exact hy₀_mod
  obtain ⟨φ, hφ, _⟩ := partialRainbow_run hc e P pool
    (fun _ _ hv ↦ (Finset.mem_filter.mp hv).2) hpool_card hpool_adj φ₀ hφ₀ hP₀
    (m - 2) (Nat.add_sub_of_le h2m).le
  rw [Nat.add_sub_of_le h2m] at hφ
  exact hasRainbowCopy_of_isPartialRainbow hφ

end RainbowEmbeddings

/-! ### 5. Concrete `[Nontrivial]` Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness of Lemma 3.1 on `K_3` (`⊤ : SimpleGraph (Fin 3)`), where `χ(K_3) = 3` and
`σ(K_3) = 1`. -/
theorem eventually_hasRainbowCopy_unbalancedMultipartiteGraph_top_fin_three :
    ∀ᶠ n in Filter.atTop, ∀ {α : Type*}
      (c : (unbalancedMultipartiteGraph 3 1 n).EdgeLabeling α),
      (unbalancedMultipartiteGraph 3 1 n).IsProperEdgeColoring c →
      HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) c :=
  eventually_hasRainbowCopy_unbalancedMultipartiteGraph (⊤ : SimpleGraph (Fin 3))
    (k := 3) (by simp) (minColorClassCard_top_fin (by omega))

/-- Concrete witness of the color-critical `T^+(n, k - 1)` rainbow embedding theorem on `K_3`,
where `χ(K_3) = 3` and `K_3` is edge-critical. -/
theorem eventually_hasRainbowCopy_turanGraphPlus_top_fin_three :
    ∀ᶠ n in Filter.atTop, ∀ {α : Type*} (c : (turanGraphPlus n 2).EdgeLabeling α),
      (turanGraphPlus n 2).IsProperEdgeColoring c →
      HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) c :=
  eventually_hasRainbowCopy_turanGraphPlus_of_isEdgeCritical (⊤ : SimpleGraph (Fin 3))
    (k := 3) (by simp) isEdgeCritical_top_fin_three

/-- Negative / separation witness: every bipartite Turán graph `turanGraph n 2` admits a
proper edge-coloring without a rainbow copy of `K_3`. -/
theorem admitsRainbowFreeProperEdgeColoring_top_fin_three_turanGraph (n : ℕ) :
    AdmitsRainbowFreeProperEdgeColoring (⊤ : SimpleGraph (Fin 3)) (turanGraph n 2) :=
  admitsRainbowFreeProperEdgeColoring_of_free
    (free_turanGraph_of_chromaticNumber_eq (by omega) (by simp) n)

/-- An explicit proper `2`-edge-coloring of the `4`-cycle `cycleGraph 4` giving opposite edges
the same color. -/
@[expose]
def cycleGraphFourProperEdgeColoring : (cycleGraph 4).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk
    (fun i j _ ↦ if (i.1 + j.1 = 1 ∨ i.1 + j.1 = 5) then 0 else 1)
    (fun i j _ ↦ by rw [add_comm i.1 j.1])

/-- `cycleGraphFourProperEdgeColoring` is a proper `2`-edge-coloring of `cycleGraph 4`. -/
theorem isProperEdgeColoring_cycleGraphFourProperEdgeColoring :
    (cycleGraph 4).IsProperEdgeColoring cycleGraphFourProperEdgeColoring := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  simp only [cycleGraphFourProperEdgeColoring, EdgeLabeling.mk] at hcol
  fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> revert h₁ h₂ hcol <;> decide

/-- Separation witness showing that `AdmitsRainbowFreeProperEdgeColoring F G` does not imply
`F.Free G`: `cycleGraph 4` contains itself, yet admits a proper `2`-edge-coloring with no
rainbow copy of `cycleGraph 4`. -/
theorem admitsRainbowFreeProperEdgeColoring_cycleGraph_four :
    (cycleGraph 4 ⊑ cycleGraph 4) ∧
      AdmitsRainbowFreeProperEdgeColoring (cycleGraph 4) (cycleGraph 4) := by
  refine ⟨.rfl, Fin 2, cycleGraphFourProperEdgeColoring,
    isProperEdgeColoring_cycleGraphFourProperEdgeColoring, ?_⟩
  rintro ⟨f, hf⟩
  let edges : Fin 3 → (cycleGraph 4).edgeSet
    | 0 => ⟨s(0, 1), by decide⟩
    | 1 => ⟨s(1, 2), by decide⟩
    | 2 => ⟨s(2, 3), by decide⟩
  have hinj : Function.Injective
      fun i : Fin 3 ↦ cycleGraphFourProperEdgeColoring (f.mapEdgeSet (edges i)) :=
    fun i₁ i₂ h ↦ by
      have he := hf h
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [edges]
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard

/-- Concrete apex Turán witness: `apexTuranGraph 5 2 1` (`T(5, 2, 1)`) satisfies
`IsApexMultipartiteWithParts 2 1`. -/
theorem isApexMultipartiteWithParts_apexTuranGraph_five_two_one :
    IsApexMultipartiteWithParts 2 1 (apexTuranGraph 5 2 1) :=
  isApexMultipartiteWithParts_apexTuranGraph (by omega) (Or.inl (by omega))

/-- Concrete `turanGraphPlus` edge-count witness: `#(turanGraphPlus 6 2).edgeFinset = 10`. -/
theorem card_edgeFinset_turanGraphPlus_six_two :
    #(turanGraphPlus 6 2).edgeFinset = 10 := by
  rw [card_edgeFinset_turanGraphPlus (by omega) (by omega), turanNumber_two]
  norm_num

end Witnesses

end Papers.arxiv_2410_09617
