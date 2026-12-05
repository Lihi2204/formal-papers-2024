module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Tamás Schwarcz, "Monotonic Decompositions of Submodular Set
   Functions", arXiv:2406.04728, https://arxiv.org/abs/2406.04728, DOI:
   https://doi.org/10.1137/24m1675357. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.SetAlgebra.Charges
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preliminaries: Concave Functions of Lebesgue Measure and Discontinuous Endpoint Behaviour

This module formalizes the analytic example in Section 2 (`\label{sec:prelim}`, line 250) of
*Monotonic Decompositions of Submodular Set Functions* (`arXiv:2406.04728`) inside
`namespace Papers.«arxiv-2406.04728»`:

1. **Denneberg's characterization**: for `h : ℝ → ℝ` with `h 0 = 0` and `0 ≤ h` on `[0, 1]`, the
   set function `X ↦ h (λ X)` on Borel subsets `borelIcc01` of `[0, 1]` is submodular if and only
   if `h` is concave on `[0, 1]` (`isSubmodularOn_comp_lebesgueIcc01_iff_concaveOn`).
2. **Unconditional `1`-bounded monotonic sum-decomposition**: for every nonnegative concave
   function `h : [0, 1] → ℝ` with `h 0 = 0` (even when `h` fails to attain its supremum due to an
   endpoint discontinuity), `X ↦ h (λ X)` admits a `1`-bounded monotonic sum-decomposition on
   `borelIcc01` (`exists_one_bounded_sumDecomp_concave_lebesgue`).
3. **Attainment witness (`discontConcaveH`)**: `discontConcaveH x = if x < 1 then max x 0 else 0`
   satisfies `h 0 = 0`, `0 ≤ h`, and `ConcaveOn ℝ (Set.Icc 0 1) h`, is neither monotone nor
   antitone on `[0, 1]`, and attains no maximum on `[0, 1]` (`discontConcaveH_no_maxOn`), so the
   `x₀ = argmax(h)` formula requires extension/endpoint handling while the `1`-bounded
   sum-decomposition claim still holds (`discontConcaveH_has_one_bounded_sumDecomp`).

## Main declarations

- `Papers.«arxiv-2406.04728».borelIcc01`,
  `Papers.«arxiv-2406.04728».isSetAlgebra_borelIcc01`,
  `Papers.«arxiv-2406.04728».lebesgueIcc01`,
  `Papers.«arxiv-2406.04728».isNonnegChargeOn_lebesgueIcc01`,
  `Papers.«arxiv-2406.04728».isSubmodularOn_comp_lebesgueIcc01_iff_concaveOn`,
  `Papers.«arxiv-2406.04728».exists_one_bounded_sumDecomp_concave_lebesgue`,
  `Papers.«arxiv-2406.04728».discontConcaveH`,
  `Papers.«arxiv-2406.04728».concaveOn_discontConcaveH`,
  `Papers.«arxiv-2406.04728».discontConcaveH_no_maxOn`,
  `Papers.«arxiv-2406.04728».discontConcaveH_has_one_bounded_sumDecomp`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:prelim}`, line 250) of
`decomposition.tex` (`arXiv:2406.04728`).

## Formalization notes

In Section 2 (line 250 of `decomposition.tex`), the proof step setting `x₀ = argmax(h)` when `h`
is neither increasing nor decreasing fails for concave functions discontinuous at an endpoint such
as `discontConcaveH` (`discontConcaveH_no_maxOn`), whereas the claim itself (`φ` admits a
`1`-bounded monotonic sum-decomposition) remains unconditionally true
(`exists_one_bounded_sumDecomp_concave_lebesgue`).
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset

/-! ### 4. Concave Lebesgue Example on Borel Subsets of `[0, 1]` and Discontinuity Counterexample -/

section ConcaveLebesgue

/-- The Borel set algebra on the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
def borelIcc01 : Set (Set (Set.Icc (0 : ℝ) 1)) :=
  {X | MeasurableSet X}

/-- Definitional unfolding of `borelIcc01`. -/
theorem borelIcc01_def : borelIcc01 = {X : Set (Set.Icc (0 : ℝ) 1) | MeasurableSet X} := by rfl

@[simp, grind =]
theorem mem_borelIcc01_iff {X : Set (Set.Icc (0 : ℝ) 1)} :
    X ∈ borelIcc01 ↔ MeasurableSet X := by rfl

/-- `borelIcc01` is a set algebra on `Set.Icc (0 : ℝ) 1`. -/
theorem isSetAlgebra_borelIcc01 : IsSetAlgebra borelIcc01 where
  empty_mem := mem_borelIcc01_iff.mpr MeasurableSet.empty
  compl_mem _ hX := mem_borelIcc01_iff.mpr (mem_borelIcc01_iff.mp hX).compl
  union_mem _ _ hX hY :=
    mem_borelIcc01_iff.mpr ((mem_borelIcc01_iff.mp hX).union (mem_borelIcc01_iff.mp hY))

/-- Real-valued Lebesgue measure on subsets of `Set.Icc (0 : ℝ) 1`. -/
noncomputable def lebesgueIcc01 (X : Set (Set.Icc (0 : ℝ) 1)) : ℝ :=
  MeasureTheory.volume.real (Subtype.val '' X)

/-- Definitional unfolding of `lebesgueIcc01`. -/
theorem lebesgueIcc01_def :
    lebesgueIcc01 = fun X : Set (Set.Icc (0 : ℝ) 1) ↦
      MeasureTheory.volume.real (Subtype.val '' X) := by rfl

theorem lebesgueIcc01_apply (X : Set (Set.Icc (0 : ℝ) 1)) :
    lebesgueIcc01 X = MeasureTheory.volume.real (Subtype.val '' X) := by rfl

@[simp, grind =]
theorem lebesgueIcc01_empty : lebesgueIcc01 ∅ = 0 := by
  simp [lebesgueIcc01_apply]

@[simp, grind =]
theorem lebesgueIcc01_univ : lebesgueIcc01 Set.univ = 1 := by
  rw [lebesgueIcc01_apply, Subtype.coe_image_univ, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private lemma volume_image_ne_top (X : Set (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.volume (Subtype.val '' X) ≠ ⊤ := by
  have hsub : (Subtype.val '' X) ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (MeasureTheory.measure_mono hsub)

private lemma measurableSet_val_image {X : Set (Set.Icc (0 : ℝ) 1)} (hX : MeasurableSet X) :
    MeasurableSet (Subtype.val '' X) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc |>.measurableSet_image.mpr hX

/-- `lebesgueIcc01 X` lies in `Set.Icc 0 1` for every `X : Set (Set.Icc (0 : ℝ) 1)`. -/
theorem lebesgueIcc01_mem_Icc (X : Set (Set.Icc (0 : ℝ) 1)) :
    lebesgueIcc01 X ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨MeasureTheory.measureReal_nonneg, ?_⟩
  have hsub : (Subtype.val '' X) ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hle := MeasureTheory.measureReal_mono hsub
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rwa [Real.volume_real_Icc_of_le (by norm_num), sub_zero] at hle

/-- `lebesgueIcc01` is monotone on all subsets of `Set.Icc (0 : ℝ) 1`. -/
theorem lebesgueIcc01_mono {X Y : Set (Set.Icc (0 : ℝ) 1)} (hXY : X ⊆ Y) :
    lebesgueIcc01 X ≤ lebesgueIcc01 Y :=
  MeasureTheory.measureReal_mono (Set.image_mono hXY) (volume_image_ne_top Y)

/-- Modularity of `lebesgueIcc01` on `borelIcc01`:
`λ(X ∪ Y) + λ(X ∩ Y) = λ(X) + λ(Y)`. -/
theorem lebesgueIcc01_union_add_inter {X Y : Set (Set.Icc (0 : ℝ) 1)}
    (_hX : X ∈ borelIcc01) (hY : Y ∈ borelIcc01) :
    lebesgueIcc01 (X ∪ Y) + lebesgueIcc01 (X ∩ Y) = lebesgueIcc01 X + lebesgueIcc01 Y := by
  rw [lebesgueIcc01_apply, lebesgueIcc01_apply, lebesgueIcc01_apply, lebesgueIcc01_apply,
    Set.image_union, Set.image_inter Subtype.val_injective]
  exact MeasureTheory.measureReal_union_add_inter
    (measurableSet_val_image (mem_borelIcc01_iff.mp hY))
    (volume_image_ne_top X) (volume_image_ne_top Y)

/-- `lebesgueIcc01` is a nonnegative charge on `borelIcc01`. -/
theorem isNonnegChargeOn_lebesgueIcc01 : IsNonnegChargeOn borelIcc01 lebesgueIcc01 := by
  refine ⟨⟨lebesgueIcc01_empty, fun A hA B hB hdj ↦ ?_⟩,
    fun X _ ↦ (lebesgueIcc01_mem_Icc X).1⟩
  have hm := lebesgueIcc01_union_add_inter hA hB
  rw [hdj.inter_eq, lebesgueIcc01_empty, add_zero] at hm
  exact hm

/-- Helper subinterval `Subtype.val ⁻¹' Set.Icc a b` in `Set.Icc (0 : ℝ) 1`. -/
private def subIcc (a b : ℝ) : Set (Set.Icc (0 : ℝ) 1) :=
  Subtype.val ⁻¹' Set.Icc a b

private lemma subIcc_mem_borel (a b : ℝ) : subIcc a b ∈ borelIcc01 :=
  mem_borelIcc01_iff.mpr (measurableSet_Icc.preimage continuous_subtype_val.measurable)

private lemma lebesgueIcc01_subIcc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    lebesgueIcc01 (subIcc a b) = b - a := by
  have himg : Subtype.val '' subIcc a b = Set.Icc a b := by
    ext x
    simp only [subIcc, Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_Icc]
    exact ⟨fun ⟨_, _, hx, h⟩ ↦ h ▸ hx,
      fun ⟨hax, hxb⟩ ↦ ⟨x, ⟨ha.trans hax, hxb.trans hb⟩, ⟨hax, hxb⟩, rfl⟩⟩
  rw [lebesgueIcc01_apply, himg, Real.volume_real_Icc_of_le hab]

/-- Helper half-open subinterval `Subtype.val ⁻¹' Set.Ioc a b` in `Set.Icc (0 : ℝ) 1`. -/
private def subIoc (a b : ℝ) : Set (Set.Icc (0 : ℝ) 1) :=
  Subtype.val ⁻¹' Set.Ioc a b

private lemma subIoc_mem_borel (a b : ℝ) : subIoc a b ∈ borelIcc01 :=
  mem_borelIcc01_iff.mpr (measurableSet_Ioc.preimage continuous_subtype_val.measurable)

private lemma lebesgueIcc01_subIoc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    lebesgueIcc01 (subIoc a b) = b - a := by
  have himg : Subtype.val '' subIoc a b = Set.Ioc a b := by
    ext x
    simp only [subIoc, Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_Ioc, Set.mem_Icc]
    exact ⟨fun ⟨_, _, hx, h⟩ ↦ h ▸ hx,
      fun ⟨hax, hxb⟩ ↦ ⟨x, ⟨ha.trans hax.le, hxb.trans hb⟩, ⟨hax, hxb⟩, rfl⟩⟩
  rw [lebesgueIcc01_apply, himg, Real.volume_real_Ioc_of_le hab]

/-- Intermediate-value splitting for Lebesgue measure on Borel subsets of `[0, 1]`: for any
`X ∈ borelIcc01` and `r ∈ [0, λ(X)]`, there exists a Borel subset `Y ⊆ X` with `λ(Y) = r`. -/
theorem exists_subset_lebesgueIcc01_eq {X : Set (Set.Icc (0 : ℝ) 1)} (hX : X ∈ borelIcc01)
    {r : ℝ} (hr0 : 0 ≤ r) (hrX : r ≤ lebesgueIcc01 X) :
    ∃ Y ∈ borelIcc01, Y ⊆ X ∧ lebesgueIcc01 Y = r := by
  let g : ℝ → ℝ := fun t ↦ lebesgueIcc01 (X ∩ subIcc 0 t)
  have hg_lip : ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      |g t - g s| ≤ |t - s| := by
    intro s t hs ht
    have hdiff : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ g v - g u ∧ g v - g u ≤ v - u := by
      intro u v hu huv hv
      have hsub : X ∩ subIcc 0 u ⊆ X ∩ subIcc 0 v :=
        Set.inter_subset_inter_right X fun x hx ↦ ⟨hx.1, hx.2.trans huv⟩
      have hle : g u ≤ g v := lebesgueIcc01_mono hsub
      have hsd : (X ∩ subIcc 0 v) \ (X ∩ subIcc 0 u) ⊆ subIoc u v := by
        rintro x ⟨⟨hxX, hx0, hxv⟩, hnot⟩
        refine ⟨lt_of_not_ge fun hxu ↦ hnot ⟨hxX, hx0, hxu⟩, hxv⟩
      have hmeas : (X ∩ subIcc 0 u) ∈ borelIcc01 :=
        isSetAlgebra_borelIcc01.inter_mem hX (subIcc_mem_borel 0 u)
      have hmeas_v : (X ∩ subIcc 0 v) ∈ borelIcc01 :=
        isSetAlgebra_borelIcc01.inter_mem hX (subIcc_mem_borel 0 v)
      have hchg := isNonnegChargeOn_lebesgueIcc01.isChargeOn.sdiff
        isSetAlgebra_borelIcc01 hmeas hmeas_v hsub
      have hbound : lebesgueIcc01 ((X ∩ subIcc 0 v) \ (X ∩ subIcc 0 u)) ≤ v - u := by
        calc lebesgueIcc01 ((X ∩ subIcc 0 v) \ (X ∩ subIcc 0 u))
            ≤ lebesgueIcc01 (subIoc u v) := lebesgueIcc01_mono hsd
          _ = v - u := lebesgueIcc01_subIoc hu huv hv
      exact ⟨by linarith, by dsimp only [g]; linarith⟩
    rcases le_total s t with hst | hts
    · obtain ⟨h1, h2⟩ := hdiff hs.1 hst ht.2
      rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact h2
    · obtain ⟨h1, h2⟩ := hdiff ht.1 hts hs.2
      rw [abs_sub_comm (g t), abs_sub_comm t, abs_of_nonneg h1,
        abs_of_nonneg (sub_nonneg.mpr hts)]
      exact h2
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε, hε, fun t ht hst ↦ ?_⟩
    rw [Real.dist_eq] at hst ⊢
    exact (hg_lip s t hs ht).trans_lt hst
  have hg0 : g 0 = 0 := by
    have hsub : X ∩ subIcc 0 0 ⊆ subIcc 0 0 := Set.inter_subset_right
    have hle := lebesgueIcc01_mono hsub
    rw [lebesgueIcc01_subIcc le_rfl le_rfl (by norm_num), sub_self] at hle
    exact le_antisymm hle (lebesgueIcc01_mem_Icc _).1
  have hg1 : g 1 = lebesgueIcc01 X := by
    have heq : X ∩ subIcc 0 1 = X := by
      ext x
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, x.2⟩⟩
    dsimp only [g]; rw [heq]
  have hr_mem : r ∈ Set.Icc (g 0) (g 1) := by rw [hg0, hg1]; exact ⟨hr0, hrX⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont hr_mem
  exact ⟨X ∩ subIcc 0 t, isSetAlgebra_borelIcc01.inter_mem hX (subIcc_mem_borel 0 t),
    Set.inter_subset_left, ht⟩

/-- From submodularity of `X ↦ h (λ X)` on `borelIcc01`, derive the symmetric-step concavity
inequality `h b + h c ≥ h a + h d` for `0 ≤ a ≤ b ≤ c ≤ d ≤ 1` with `b - a = d - c`. -/
private lemma submod_to_step_concave {h : ℝ → ℝ}
    (hsub : IsSubmodularOn borelIcc01 (fun X ↦ h (lebesgueIcc01 X)))
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (heq : b - a = d - c) :
    h b + h c ≥ h a + h d := by
  let A : Set (Set.Icc (0 : ℝ) 1) := subIcc 0 b
  let B : Set (Set.Icc (0 : ℝ) 1) := subIcc 0 a ∪ subIoc b d
  have hA : A ∈ borelIcc01 := subIcc_mem_borel 0 b
  have hB : B ∈ borelIcc01 :=
    isSetAlgebra_borelIcc01.union_mem (subIcc_mem_borel 0 a) (subIoc_mem_borel b d)
  have hI : A ∩ B = subIcc 0 a := by
    ext x
    simp only [A, B, subIcc, subIoc, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage,
      Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hxb⟩, ⟨hx0', hxa⟩ | ⟨hbx, _⟩⟩
      · exact ⟨hx0', hxa⟩
      · linarith
    · rintro ⟨hx0, hxa⟩
      exact ⟨⟨hx0, hxa.trans hab⟩, Or.inl ⟨hx0, hxa⟩⟩
  have hU : A ∪ B = subIcc 0 d := by
    ext x
    simp only [A, B, subIcc, subIoc, Set.mem_union, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro (⟨hx0, hxb⟩ | ⟨hx0, hxa⟩ | ⟨hbx, hxd⟩)
      · exact ⟨hx0, hxb.trans (hbc.trans hcd)⟩
      · exact ⟨hx0, hxa.trans (hab.trans (hbc.trans hcd))⟩
      · exact ⟨x.2.1, hxd⟩
    · rintro ⟨hx0, hxd⟩
      by_cases hxb : x.1 ≤ b
      · exact Or.inl ⟨hx0, hxb⟩
      · exact Or.inr (Or.inr ⟨lt_of_not_ge hxb, hxd⟩)
  have hdj : Disjoint (subIcc 0 a) (subIoc b d) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [subIcc, subIoc, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioc] at h1 h2
    linarith
  have hmeasA : lebesgueIcc01 A = b := by
    simpa [sub_zero] using lebesgueIcc01_subIcc le_rfl (ha.trans hab) (hbc.trans (hcd.trans hd))
  have hmeasB : lebesgueIcc01 B = c := by
    have hadd := isNonnegChargeOn_lebesgueIcc01.isChargeOn.disjoint_union
      (subIcc_mem_borel 0 a) (subIoc_mem_borel b d) hdj
    rw [lebesgueIcc01_subIcc le_rfl ha (hab.trans (hbc.trans (hcd.trans hd))),
      lebesgueIcc01_subIoc (ha.trans hab) (hbc.trans hcd) hd] at hadd
    dsimp only [B]
    linarith
  have hmeasI : lebesgueIcc01 (A ∩ B) = a := by
    rw [hI]
    simpa [sub_zero] using lebesgueIcc01_subIcc le_rfl ha (hab.trans (hbc.trans (hcd.trans hd)))
  have hmeasU : lebesgueIcc01 (A ∪ B) = d := by
    rw [hU]
    simpa [sub_zero] using lebesgueIcc01_subIcc le_rfl (ha.trans (hab.trans (hbc.trans hcd))) hd
  have hs := hsub hA hB
  dsimp only at hs
  rw [hmeasA, hmeasB, hmeasI, hmeasU] at hs
  linarith

/-- Midpoint concavity on `[0, 1]` from submodularity on `borelIcc01`. -/
private lemma midpoint_concave_of_submod {h : ℝ → ℝ}
    (hsub : IsSubmodularOn borelIcc01 (fun X ↦ h (lebesgueIcc01 X)))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (h x + h y) / 2 ≤ h ((x + y) / 2) := by
  rcases le_total x y with hxy | hyx
  · have hm := submod_to_step_concave hsub hx.1 (by linarith : x ≤ (x + y) / 2) le_rfl
      (by linarith : (x + y) / 2 ≤ y) hy.2 (by ring)
    linarith
  · have hm := submod_to_step_concave hsub hy.1 (by linarith : y ≤ (y + x) / 2) le_rfl
      (by linarith : (y + x) / 2 ≤ x) hx.2 (by ring)
    rw [add_comm y x] at hm
    linarith

/-- Iterated midpoint concavity gives concavity at all dyadic rationals `k / 2^n ∈ [0, 1]`. -/
private lemma dyadic_concave_of_midpoint {h : ℝ → ℝ}
    (hmid : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (h x + h y) / 2 ≤ h ((x + y) / 2)) :
    ∀ (n k : ℕ), k ≤ 2 ^ n → ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      let t : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      (1 - t) * h x + t * h y ≤ h ((1 - t) * x + t * y) := by
  intro n
  induction n with
  | zero =>
    intro k hk x y _ _
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp
  | succ m ih =>
    intro k hk x y hx hy
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
    have hmid_mem : (x + y) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hy.1],
      by linarith [hx.2, hy.2]⟩
    have hmid_xy := hmid x hx y hy
    by_cases hle : k ≤ 2 ^ m
    · have hih := ih k hle hx hmid_mem
      dsimp only at hih ⊢
      have harg : (1 - (k : ℝ) / 2 ^ (m + 1)) * x + (k : ℝ) / 2 ^ (m + 1) * y =
          (1 - (k : ℝ) / 2 ^ m) * x + (k : ℝ) / 2 ^ m * ((x + y) / 2) := by
        rw [pow_succ]; ring
      rw [harg]
      have hcoeff : 0 ≤ (k : ℝ) / 2 ^ m := div_nonneg (Nat.cast_nonneg k) hpow_pos.le
      have hlin : (1 - (k : ℝ) / 2 ^ (m + 1)) * h x + (k : ℝ) / 2 ^ (m + 1) * h y =
          (1 - (k : ℝ) / 2 ^ m) * h x + (k : ℝ) / 2 ^ m * ((h x + h y) / 2) := by
        rw [pow_succ]; ring
      rw [hlin]
      have hstep := mul_le_mul_of_nonneg_left hmid_xy hcoeff
      linarith
    · let k' : ℕ := k - 2 ^ m
      have hk' : k' ≤ 2 ^ m := by omega
      have hih := ih k' hk' hmid_mem hy
      dsimp only at hih ⊢
      have hk_cast : (k' : ℝ) = (k : ℝ) - (2 : ℝ) ^ m := by
        have hlt : 2 ^ m ≤ k := by omega
        simp [k', Nat.cast_sub hlt]
      have harg : (1 - (k : ℝ) / 2 ^ (m + 1)) * x + (k : ℝ) / 2 ^ (m + 1) * y =
          (1 - (k' : ℝ) / 2 ^ m) * ((x + y) / 2) + (k' : ℝ) / 2 ^ m * y := by
        rw [hk_cast, pow_succ]
        field_simp [hpow_pos.ne']
        ring
      rw [harg]
      have hcoeff : 0 ≤ 1 - (k' : ℝ) / 2 ^ m := by
        have h1 : (k' : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk'
        rw [sub_nonneg, div_le_one hpow_pos]
        exact h1
      have hlin : (1 - (k : ℝ) / 2 ^ (m + 1)) * h x + (k : ℝ) / 2 ^ (m + 1) * h y =
          (1 - (k' : ℝ) / 2 ^ m) * ((h x + h y) / 2) + (k' : ℝ) / 2 ^ m * h y := by
        rw [hk_cast, pow_succ]
        field_simp [hpow_pos.ne']
        ring
      rw [hlin]
      have hstep := mul_le_mul_of_nonneg_left hmid_xy hcoeff
      linarith

/-- On `(0, 1)`, a nonnegative midpoint-concave function on `[0, 1]` is continuous. -/
private lemma continuousOn_Ioo_of_midpoint_nonneg {h : ℝ → ℝ}
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hmid : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (h x + h y) / 2 ≤ h ((x + y) / 2)) :
    ContinuousOn h (Set.Ioo (0 : ℝ) 1) := by
  have hdyad := dyadic_concave_of_midpoint hmid
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hd_pos : 0 < min x (1 - x) := lt_min hx.1 (sub_pos.mpr hx.2)
  have hxh : 0 ≤ h x := hnn x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 ≤ m ∧ (h x + 1) / ((2 : ℝ) ^ m - 1) < ε := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((h x + 1) / ε + 1)
    have hpow : (m : ℝ) < (2 : ℝ) ^ m := by
      exact_mod_cast Nat.lt_two_pow_self (n := m)
    refine ⟨max m 1, le_max_right m 1, ?_⟩
    have hm1 : (1 : ℕ) ≤ max m 1 := le_max_right m 1
    have h2m : (2 : ℝ) ^ (max m 1) ≥ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (le_max_left m 1)
    have hdenom : 0 < (2 : ℝ) ^ (max m 1) - 1 := by
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (max m 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm1
      linarith
    rw [div_lt_iff₀ hdenom]
    have h1 : (h x + 1) / ε < (2 : ℝ) ^ (max m 1) - 1 := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  let δ : ℝ := min x (1 - x) / (2 : ℝ) ^ m
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  have hδ_pos : 0 < δ := div_pos hd_pos hpow_pos
  refine ⟨δ, hδ_pos, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  have hbd : |y - x| * (2 : ℝ) ^ m ≤ min x (1 - x) := by
    have hlt := (lt_div_iff₀ hpow_pos).mp hxy
    exact hlt.le
  have hz1_mem : x + (2 : ℝ) ^ m * (y - x) ∈ Set.Icc (0 : ℝ) 1 := by
    have habs : |(2 : ℝ) ^ m * (y - x)| ≤ min x (1 - x) := by
      rw [abs_mul, abs_of_pos hpow_pos, mul_comm]; exact hbd
    have hle := abs_le.mp habs
    exact ⟨by linarith [min_le_left x (1 - x)], by linarith [min_le_right x (1 - x)]⟩
  have hz2_mem : y + (2 : ℝ) ^ m * (x - y) ∈ Set.Icc (0 : ℝ) 1 := by
    have heq : y + (2 : ℝ) ^ m * (x - y) = x - ((2 : ℝ) ^ m - 1) * (y - x) := by ring
    rw [heq]
    have h2m1 : 0 ≤ (2 : ℝ) ^ m - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
    have habs : |((2 : ℝ) ^ m - 1) * (y - x)| ≤ min x (1 - x) := by
      rw [abs_mul, abs_of_nonneg h2m1]
      calc ((2 : ℝ) ^ m - 1) * |y - x| ≤ (2 : ℝ) ^ m * |y - x| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ min x (1 - x) := by rw [mul_comm]; exact hbd
    have hle := abs_le.mp habs
    exact ⟨by linarith [min_le_left x (1 - x)], by linarith [min_le_right x (1 - x)]⟩
  have h1_le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlow := hdyad m 1 h1_le ⟨hx.1.le, hx.2.le⟩ hz1_mem
  simp only [Nat.cast_one] at hlow
  have harg1 : (1 - (1 : ℝ) / 2 ^ m) * x + (1 : ℝ) / 2 ^ m * (x + 2 ^ m * (y - x)) = y := by
    field_simp [hpow_pos.ne']; ring
  rw [harg1] at hlow
  have hlow' : (1 - (1 : ℝ) / 2 ^ m) * h x ≤ h y := by
    have hz1nn : 0 ≤ (1 : ℝ) / 2 ^ m * h (x + 2 ^ m * (y - x)) :=
      mul_nonneg (div_nonneg zero_le_one hpow_pos.le) (hnn _ hz1_mem)
    linarith
  have hupp := hdyad m 1 h1_le ⟨hy.1.le, hy.2.le⟩ hz2_mem
  simp only [Nat.cast_one] at hupp
  have harg2 : (1 - (1 : ℝ) / 2 ^ m) * y + (1 : ℝ) / 2 ^ m * (y + 2 ^ m * (x - y)) = x := by
    field_simp [hpow_pos.ne']; ring
  rw [harg2] at hupp
  have hupp' : (1 - (1 : ℝ) / 2 ^ m) * h y ≤ h x := by
    have hz2nn : 0 ≤ (1 : ℝ) / 2 ^ m * h (y + 2 ^ m * (x - y)) :=
      mul_nonneg (div_nonneg zero_le_one hpow_pos.le) (hnn _ hz2_mem)
    linarith
  have h2m_gt1 : (1 : ℝ) < (2 : ℝ) ^ m := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm.1
    linarith
  have hdenom_pos : 0 < (2 : ℝ) ^ m - 1 := by linarith
  have hhy_sub_lt : h y - h x < ε := by
    have hmul : ((2 : ℝ) ^ m - 1) * (h y - h x) ≤ h x := by
      have h1 := mul_le_mul_of_nonneg_left hupp' hpow_pos.le
      have hlhs : (2 : ℝ) ^ m * ((1 - (1 : ℝ) / 2 ^ m) * h y) = ((2 : ℝ) ^ m - 1) * h y := by
        field_simp [hpow_pos.ne']
      rw [hlhs] at h1
      linarith
    have hdiv : h y - h x ≤ h x / ((2 : ℝ) ^ m - 1) := (le_div_iff₀' hdenom_pos).mpr hmul
    have hlt : h x / ((2 : ℝ) ^ m - 1) < (h x + 1) / ((2 : ℝ) ^ m - 1) :=
      div_lt_div_of_pos_right (by linarith) hdenom_pos
    linarith [hm.2]
  have hhx_sub_lt : h x - h y < ε := by
    have h1 : h x - h y ≤ h x / (2 : ℝ) ^ m := by
      have hmul : (1 - (1 : ℝ) / 2 ^ m) * h x = h x - h x / 2 ^ m := by ring
      linarith
    have h2 : h x / (2 : ℝ) ^ m ≤ h x / ((2 : ℝ) ^ m - 1) :=
      div_le_div_of_nonneg_left hxh hdenom_pos (by linarith)
    have h3 : h x / ((2 : ℝ) ^ m - 1) < (h x + 1) / ((2 : ℝ) ^ m - 1) :=
      div_lt_div_of_pos_right (by linarith) hdenom_pos
    linarith [hm.2]
  exact abs_lt.mpr ⟨by linarith, hhy_sub_lt⟩

/-- Concavity on `[0, 1]` from midpoint concavity and nonnegativity on `[0, 1]`. -/
private lemma concaveOn_Icc01_of_midpoint_nonneg {h : ℝ → ℝ}
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hmid : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (h x + h y) / 2 ≤ h ((x + y) / 2)) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h := by
  have hcont := continuousOn_Ioo_of_midpoint_nonneg hnn hmid
  have hdyad := dyadic_concave_of_midpoint hmid
  refine LinearOrder.concaveOn_of_lt (convex_Icc (0 : ℝ) 1) ?_
  intro x hx y hy hxy a b ha hb hab
  have hz_mem : a * x + b * y ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · nlinarith [hx.1, hy.1]
    · nlinarith [hx.2, hy.2]
  let t : ℕ → ℝ := fun n ↦ ((⌊(2 : ℝ) ^ n * b⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n
  have ht_le : ∀ n : ℕ, ⌊(2 : ℝ) ^ n * b⌋₊ ≤ 2 ^ n := fun n ↦ by
    have hprod : (2 : ℝ) ^ n * b ≤ (2 : ℝ) ^ n := by
      have hb1 : b ≤ 1 := by linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    have hnat : ((⌊(2 : ℝ) ^ n * b⌋₊ : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      calc ((⌊(2 : ℝ) ^ n * b⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * b :=
            Nat.floor_le (mul_nonneg (pow_nonneg (by norm_num) n) hb.le)
        _ ≤ (2 : ℝ) ^ n := hprod
        _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hnat
  have ht_bounds : ∀ n : ℕ, b - 1 / (2 : ℝ) ^ n < t n ∧ t n ≤ b := fun n ↦ by
    have hp : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hfl1 : ((⌊(2 : ℝ) ^ n * b⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * b :=
      Nat.floor_le (mul_nonneg hp.le hb.le)
    have hfl2 : (2 : ℝ) ^ n * b < ((⌊(2 : ℝ) ^ n * b⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    refine ⟨?_, ?_⟩
    · dsimp only [t]
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp]
      linarith
    · dsimp only [t]
      rw [div_le_iff₀ hp]
      linarith
  have ht_tend : Filter.Tendsto t Filter.atTop (nhds b) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ b - 1 / (2 : ℝ) ^ n) (h := fun _ ↦ b) ?_ tendsto_const_nhds
      (fun n ↦ (ht_bounds n).1.le) (fun n ↦ (ht_bounds n).2)
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa only [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have harg_tend : Filter.Tendsto (fun n ↦ (1 - t n) * x + t n * y) Filter.atTop
      (nhds (a * x + b * y)) := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    exact ((tendsto_const_nhds.sub ht_tend).mul_const x).add (ht_tend.mul_const y)
  have hval_tend : Filter.Tendsto (fun n ↦ h ((1 - t n) * x + t n * y)) Filter.atTop
      (nhds (h (a * x + b * y))) := by
    have hcont_at : ContinuousAt h (a * x + b * y) :=
      hcont.continuousAt (isOpen_Ioo.mem_nhds hz_mem)
    exact hcont_at.tendsto.comp harg_tend
  have hlhs_tend : Filter.Tendsto (fun n ↦ (1 - t n) * h x + t n * h y) Filter.atTop
      (nhds (a * h x + b * h y)) := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    exact ((tendsto_const_nhds.sub ht_tend).mul_const (h x)).add (ht_tend.mul_const (h y))
  have hle_n : ∀ n : ℕ, (1 - t n) * h x + t n * h y ≤ h ((1 - t n) * x + t n * y) := fun n ↦
    hdyad n ⌊(2 : ℝ) ^ n * b⌋₊ (ht_le n) hx hy
  simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto hlhs_tend hval_tend
    (Filter.Eventually.of_forall hle_n)

/-- Any concave function `h` on `[0, 1]` induces a submodular set function `X ↦ h (λ X)` on
`borelIcc01`. -/
private lemma isSubmodularOn_comp_lebesgueIcc01_of_concaveOn {h : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h) :
    IsSubmodularOn borelIcc01 (fun X ↦ h (lebesgueIcc01 X)) := by
  rw [isSubmodularOn_iff]
  intro A hA B hB
  set x := lebesgueIcc01 (A ∩ B)
  set y := lebesgueIcc01 A
  set z := lebesgueIcc01 B
  set w := lebesgueIcc01 (A ∪ B)
  have hmod : w + x = y + z := lebesgueIcc01_union_add_inter hA hB
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := lebesgueIcc01_mem_Icc _
  have hw_mem : w ∈ Set.Icc (0 : ℝ) 1 := lebesgueIcc01_mem_Icc _
  have hxy : x ≤ y := lebesgueIcc01_mono Set.inter_subset_left
  have hxz : x ≤ z := lebesgueIcc01_mono Set.inter_subset_right
  have hyw : y ≤ w := lebesgueIcc01_mono Set.subset_union_left
  have hzw : z ≤ w := lebesgueIcc01_mono Set.subset_union_right
  rcases eq_or_lt_of_le (hxy.trans hyw) with hxw | hxw
  · have h1 : y = x := le_antisymm (hyw.trans hxw.symm.le) hxy
    have h2 : z = x := le_antisymm (hzw.trans hxw.symm.le) hxz
    rw [← hxw, h1, h2]
  · have hdiff_pos : 0 < w - x := sub_pos.mpr hxw
    let t : ℝ := (y - x) / (w - x)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) hdiff_pos.le
    have ht1 : t ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have h1_sum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hy_eq : (1 - t) • x + t • w = y := by
      simp only [smul_eq_mul, t]; field_simp [hdiff_pos.ne']; ring
    have hz_eq : t • x + (1 - t) • w = z := by
      have hz_sub : z - x = w - y := by linarith
      simp only [smul_eq_mul, t]; field_simp [hdiff_pos.ne']; nlinarith
    have hc1 := hconc.2 hx_mem hw_mem h1t0 ht0 h1_sum
    have hc2 := hconc.2 hx_mem hw_mem ht0 h1t0 (by linarith)
    rw [hy_eq] at hc1
    rw [hz_eq] at hc2
    simp only [smul_eq_mul] at hc1 hc2
    linarith

/-- **Denneberg's characterization** (Section 2, line 250): for `h : ℝ → ℝ` with `h 0 = 0` and
`∀ x ∈ Set.Icc 0 1, 0 ≤ h x`, the composition `X ↦ h (lebesgueIcc01 X)` is submodular on
`borelIcc01` if and only if `h` is concave on `Set.Icc 0 1`. -/
theorem isSubmodularOn_comp_lebesgueIcc01_iff_concaveOn {h : ℝ → ℝ}
    (_h0 : h 0 = 0) (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) :
    IsSubmodularOn borelIcc01 (fun X ↦ h (lebesgueIcc01 X)) ↔ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h :=
  ⟨fun hsub ↦ concaveOn_Icc01_of_midpoint_nonneg hnn
      fun _ hx _ hy ↦ midpoint_concave_of_submod hsub hx hy,
   isSubmodularOn_comp_lebesgueIcc01_of_concaveOn⟩

/-- `1`-bounded monotonic sum-decomposition when `h` attains its maximum on `[0, 1]` at `x₀`. -/
private lemma exists_one_bounded_sumDecomp_concave_lebesgue_of_isMaxOn {h : ℝ → ℝ}
    (h0 : h 0 = 0) (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hmax : IsMaxOn h (Set.Icc (0 : ℝ) 1) x₀) :
    ∃ φ₁ φ₂ : Set (Set.Icc (0 : ℝ) 1) → ℝ,
      IsCBoundedSumDecompOn borelIcc01 1 (fun X ↦ h (lebesgueIcc01 X)) φ₁ φ₂ := by
  let h₁ : ℝ → ℝ := fun x ↦ if x ≤ x₀ then h x else h x₀
  let h₂ : ℝ → ℝ := fun x ↦ if x ≤ x₀ then 0 else h x - h x₀
  have hh₁_mono : MonotoneOn h₁ (Set.Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    dsimp only [h₁]
    by_cases ha0 : a ≤ x₀ <;> by_cases hb0 : b ≤ x₀
    · simp only [ha0, hb0, ↓reduceIte]
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · exact le_rfl
      · rcases eq_or_lt_of_le hb0 with rfl | hbx₀
        · exact hmax ha
        · have hslope := hconc.slope_anti_adjacent ha hx₀ hab_lt hbx₀
          have hnonpos : (h x₀ - h b) / (x₀ - b) ≥ 0 :=
            div_nonneg (sub_nonneg.mpr (hmax hb)) (sub_pos.mpr hbx₀).le
          have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
          have h1 : 0 ≤ (h b - h a) / (b - a) := hnonpos.trans hslope
          have h2 := (div_nonneg_iff.mp h1).resolve_right (fun hc ↦ by linarith)
          linarith
    · simp only [ha0, hb0, ↓reduceIte]
      exact hmax ha
    · exfalso; exact ha0 (hab.trans hb0)
    · simp only [ha0, hb0, ↓reduceIte]; exact le_rfl
  have hh₂_anti : AntitoneOn h₂ (Set.Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    dsimp only [h₂]
    by_cases ha0 : a ≤ x₀ <;> by_cases hb0 : b ≤ x₀
    · simp only [ha0, hb0, ↓reduceIte]; exact le_rfl
    · simp only [ha0, hb0, ↓reduceIte]; linarith [isMaxOn_iff.mp hmax b hb]
    · exfalso; exact ha0 (hab.trans hb0)
    · simp only [ha0, hb0, ↓reduceIte]
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · exact le_rfl
      · have hx₀a : x₀ < a := lt_of_not_ge ha0
        have hslope := hconc.slope_anti_adjacent hx₀ hb hx₀a hab_lt
        have hnonpos : (h a - h x₀) / (a - x₀) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax ha)) (sub_pos.mpr hx₀a).le
        have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
        have h1 : (h b - h a) / (b - a) ≤ 0 := hslope.trans hnonpos
        have h2 := (div_nonpos_iff.mp h1).resolve_left (fun hc ↦ by linarith)
        linarith
  have hh₁_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h₁ := by
    refine concaveOn_of_slope_anti_adjacent (convex_Icc (0 : ℝ) 1) ?_
    intro x y z hx hz hxy hyz
    have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
    dsimp only [h₁]
    by_cases hz0 : z ≤ x₀
    · have hy0 : y ≤ x₀ := hyz.le.trans hz0
      have hx0 : x ≤ x₀ := hxy.le.trans hy0
      simp only [hx0, hy0, hz0, ↓reduceIte]
      exact hconc.slope_anti_adjacent hx hz hxy hyz
    · by_cases hy0 : y ≤ x₀
      · have hx0 : x ≤ x₀ := hxy.le.trans hy0
        simp only [hx0, hy0, hz0, ↓reduceIte]
        rcases eq_or_lt_of_le hy0 with rfl | hyx₀
        · simp only [sub_self, zero_div]
          have hmxy : h x ≤ h y := by
            have := hh₁_mono hx hy hxy.le
            simpa [h₁, hx0, hy0] using this
          exact div_nonneg (sub_nonneg.mpr hmxy) (sub_pos.mpr hxy).le
        · have hle_left : (h x₀ - h y) / (z - y) ≤ (h x₀ - h y) / (x₀ - y) :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr (hmax hy)) (sub_pos.mpr hyx₀) (by linarith)
          exact hle_left.trans (hconc.slope_anti_adjacent hx hx₀ hxy hyx₀)
      · simp only [hy0, hz0, ↓reduceIte, sub_self, zero_div]
        have hmono_xy := hh₁_mono hx hy hxy.le
        dsimp only [h₁] at hmono_xy
        simp only [hy0, ↓reduceIte] at hmono_xy
        exact div_nonneg (sub_nonneg.mpr hmono_xy) (sub_pos.mpr hxy).le
  have hh₂_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h₂ := by
    refine concaveOn_of_slope_anti_adjacent (convex_Icc (0 : ℝ) 1) ?_
    intro x y z hx hz hxy hyz
    have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
    dsimp only [h₂]
    by_cases hx0 : x ≤ x₀
    · by_cases hy0 : y ≤ x₀
      · simp only [hx0, hy0, ↓reduceIte, sub_self, zero_div]
        have hanti_yz := hh₂_anti hy hz hyz.le
        dsimp only [h₂] at hanti_yz
        simp only [hy0, ↓reduceIte] at hanti_yz
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hyz).le
      · have hz0 : ¬ z ≤ x₀ := fun h ↦ hy0 (hyz.le.trans h)
        simp only [hx0, hy0, hz0, ↓reduceIte, sub_zero, sub_sub_sub_cancel_right]
        have hx₀y : x₀ < y := lt_of_not_ge hy0
        have hslope := hconc.slope_anti_adjacent hx₀ hz hx₀y hyz
        have hcmp : (h y - h x₀) / (y - x₀) ≤ (h y - h x₀) / (y - x) := by
          have hnum : h y - h x₀ ≤ 0 := sub_nonpos.mpr (hmax hy)
          have hd1 : 0 < y - x₀ := sub_pos.mpr hx₀y
          have hd2 : y - x₀ ≤ y - x := by linarith
          rw [div_le_div_iff₀ hd1 (hd1.trans_le hd2)]
          nlinarith
        exact hslope.trans hcmp
    · have hy0 : ¬ y ≤ x₀ := fun h ↦ hx0 (hxy.le.trans h)
      have hz0 : ¬ z ≤ x₀ := fun h ↦ hy0 (hyz.le.trans h)
      simp only [hx0, hy0, hz0, ↓reduceIte, sub_sub_sub_cancel_right]
      exact hconc.slope_anti_adjacent hx hz hxy hyz
  let φ : Set (Set.Icc (0 : ℝ) 1) → ℝ := fun X ↦ h (lebesgueIcc01 X)
  let φ₁ : Set (Set.Icc (0 : ℝ) 1) → ℝ := fun X ↦ h₁ (lebesgueIcc01 X)
  let φ₂ : Set (Set.Icc (0 : ℝ) 1) → ℝ := fun X ↦ h₂ (lebesgueIcc01 X)
  have hsub1 : IsSubmodularOn borelIcc01 φ₁ :=
    isSubmodularOn_comp_lebesgueIcc01_of_concaveOn hh₁_conc
  have hsub2 : IsSubmodularOn borelIcc01 φ₂ :=
    isSubmodularOn_comp_lebesgueIcc01_of_concaveOn hh₂_conc
  have hmono1 : MonotoneOn φ₁ borelIcc01 := fun A _ B _ hAB ↦
    hh₁_mono (lebesgueIcc01_mem_Icc A) (lebesgueIcc01_mem_Icc B) (lebesgueIcc01_mono hAB)
  have hanti2 : AntitoneOn φ₂ borelIcc01 := fun A _ B _ hAB ↦
    hh₂_anti (lebesgueIcc01_mem_Icc A) (lebesgueIcc01_mem_Icc B) (lebesgueIcc01_mono hAB)
  have h1_empty : φ₁ ∅ = 0 := by simp [φ₁, h₁, hx₀.1, h0]
  have h2_empty : φ₂ ∅ = 0 := by simp [φ₂, h₂, hx₀.1]
  have hsum : ∀ X ∈ borelIcc01, φ X = φ₁ X + φ₂ X := fun X _ ↦ by
    dsimp only [φ, φ₁, φ₂, h₁, h₂]; split_ifs <;> ring
  have hM : 0 ≤ h x₀ := hnn x₀ hx₀
  have hbdd_φ : IsBoundedOn borelIcc01 φ := ⟨h x₀, fun X _ ↦ by
    have hX := lebesgueIcc01_mem_Icc X
    rw [abs_of_nonneg (hnn _ hX)]
    exact hmax hX⟩
  have hbdd_1 : IsBoundedOn borelIcc01 φ₁ := ⟨h x₀, fun X _ ↦ by
    have hX := lebesgueIcc01_mem_Icc X
    dsimp only [φ₁, h₁]
    split_ifs
    · rw [abs_of_nonneg (hnn _ hX)]; exact hmax hX
    · rw [abs_of_nonneg hM]⟩
  have hbdd_2 : IsBoundedOn borelIcc01 φ₂ := ⟨h x₀, fun X _ ↦ by
    have hX := lebesgueIcc01_mem_Icc X
    dsimp only [φ₂, h₂]
    split_ifs
    · simpa using hM
    · rw [abs_of_nonpos (sub_nonpos.mpr (hmax hX))]
      linarith [hnn _ hX]⟩
  have hnorm_ge : h x₀ ≤ supNormOn borelIcc01 φ := by
    have hsubX := subIcc_mem_borel 0 x₀
    have hle := abs_le_supNormOn hbdd_φ hsubX
    have hmeasX0 := lebesgueIcc01_subIcc le_rfl hx₀.1 hx₀.2
    simp only [sub_zero] at hmeasX0
    dsimp only [φ] at hle
    rw [hmeasX0, abs_of_nonneg hM] at hle
    exact hle
  have hnorm1 : supNormOn borelIcc01 φ₁ ≤ 1 * supNormOn borelIcc01 φ := by
    rw [one_mul]
    refine (supNormOn_le_of_nonneg hM fun X _ ↦ ?_).trans hnorm_ge
    have hX' := lebesgueIcc01_mem_Icc X
    dsimp only [φ₁, h₁]
    split_ifs
    · rw [abs_of_nonneg (hnn _ hX')]; exact hmax hX'
    · rw [abs_of_nonneg hM]
  have hnorm2 : supNormOn borelIcc01 φ₂ ≤ 1 * supNormOn borelIcc01 φ := by
    rw [one_mul]
    refine (supNormOn_le_of_nonneg hM fun X _ ↦ ?_).trans hnorm_ge
    have hX' := lebesgueIcc01_mem_Icc X
    dsimp only [φ₂, h₂]
    split_ifs
    · simpa using hM
    · rw [abs_of_nonpos (sub_nonpos.mpr (hmax hX'))]; linarith [hnn _ hX']
  exact ⟨φ₁, φ₂, ⟨hsub1, hsub2, hmono1, hanti2, h1_empty, h2_empty, hsum⟩,
    hbdd_1, hbdd_2, hnorm1, hnorm2⟩

/-- Helper: every concave nonnegative function `h` on `[0, 1]` is bounded above by `2 * h (1 / 2)`.
-/
private lemma bddAbove_of_concave_nonneg {h : ℝ → ℝ}
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h) :
    BddAbove (h '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨2 * h (1 / 2), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hc := hconc.2 ht h1t (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have harg : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (1 - t) = 1 / 2 := by
    simp only [smul_eq_mul]; ring
  rw [harg, smul_eq_mul, smul_eq_mul] at hc
  linarith [hnn (1 - t) h1t]

/-- Helper: if `h` is concave on `[0, 1]` and `p ≤ y ≤ q` in `[0, 1]`, then
`min (h p) (h q) ≤ h y`. -/
private lemma min_le_of_concave {h : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h)
    {p y q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hpy : p ≤ y) (hyq : y ≤ q) :
    min (h p) (h q) ≤ h y := by
  rcases eq_or_lt_of_le hpy with rfl | hpy_lt
  · exact min_le_left _ _
  rcases eq_or_lt_of_le hyq with rfl | hyq_lt
  · exact min_le_right _ _
  have hqp : 0 < q - p := sub_pos.mpr (hpy_lt.trans hyq_lt)
  let t : ℝ := (y - p) / (q - p)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hpy) hqp.le
  have ht1 : t ≤ 1 := (div_le_one hqp).mpr (by linarith)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
  have harg : (1 - t) • p + t • q = y := by
    simp only [smul_eq_mul, t]; field_simp [hqp.ne']; ring
  have hc := hconc.2 hp hq h1t ht0 hsum
  rw [harg, smul_eq_mul, smul_eq_mul] at hc
  have hmin1 : min (h p) (h q) ≤ h p := min_le_left _ _
  have hmin2 : min (h p) (h q) ≤ h q := min_le_right _ _
  nlinarith

/-- Helper: strict intermediate concavity on `[0, 1]`: for `p < y < q` in `[0, 1]`, if `h y < h p`
and `h y ≤ h q`, contradiction; likewise if `h y ≤ h p` and `h y < h q`. -/
private lemma concave_strict_middle {h : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h)
    {p y q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hpy : p < y) (hyq : y < q) :
    ¬ (h y ≤ h p ∧ h y < h q) ∧ ¬ (h y < h p ∧ h y ≤ h q) := by
  have hqp : 0 < q - p := sub_pos.mpr (hpy.trans hyq)
  let t : ℝ := (y - p) / (q - p)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hpy) hqp
  have h1t : 0 < 1 - t := by
    have : t < 1 := (div_lt_one hqp).mpr (by linarith)
    linarith
  have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
  have harg : (1 - t) • p + t • q = y := by
    simp only [smul_eq_mul, t]; field_simp [hqp.ne']; ring
  have hc := hconc.2 hp hq h1t.le ht0.le hsum
  rw [harg, smul_eq_mul, smul_eq_mul] at hc
  constructor
  · rintro ⟨h1, h2⟩
    nlinarith
  · rintro ⟨h1, h2⟩
    nlinarith

/-- Helper: package `1`-boundedness from piecewise `[0, 1]` bounds `0 ≤ h₁ ≤ M` and
`-M ≤ h₂ ≤ 0` with `M ≤ supNormOn borelIcc01 φ`. -/
private lemma isCBoundedSumDecompOn_of_piecewise_lebesgue {h h₁ h₂ : ℝ → ℝ} {M : ℝ}
    (hM_nn : 0 ≤ M)
    (h0_1 : h₁ 0 = 0) (h0_2 : h₂ 0 = 0)
    (hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1, h x = h₁ x + h₂ x)
    (hmono1 : MonotoneOn h₁ (Set.Icc (0 : ℝ) 1))
    (hanti2 : AntitoneOn h₂ (Set.Icc (0 : ℝ) 1))
    (hconc1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h₁)
    (hconc2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h₂)
    (hb1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h₁ x ∧ h₁ x ≤ M)
    (hb2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, -M ≤ h₂ x ∧ h₂ x ≤ 0)
    (hM_le : M ≤ supNormOn borelIcc01 (fun X ↦ h (lebesgueIcc01 X))) :
    ∃ φ₁ φ₂ : Set (Set.Icc (0 : ℝ) 1) → ℝ,
      IsCBoundedSumDecompOn borelIcc01 1 (fun X ↦ h (lebesgueIcc01 X)) φ₁ φ₂ := by
  let φ : Set (Set.Icc (0 : ℝ) 1) → ℝ := fun X ↦ h (lebesgueIcc01 X)
  let φ₁ : Set (Set.Icc (0 : ℝ) 1) → ℝ := fun X ↦ h₁ (lebesgueIcc01 X)
  let φ₂ : Set (Set.Icc (0 : ℝ) 1) → ℝ := fun X ↦ h₂ (lebesgueIcc01 X)
  have hsub1 : IsSubmodularOn borelIcc01 φ₁ :=
    isSubmodularOn_comp_lebesgueIcc01_of_concaveOn hconc1
  have hsub2 : IsSubmodularOn borelIcc01 φ₂ :=
    isSubmodularOn_comp_lebesgueIcc01_of_concaveOn hconc2
  have hm1 : MonotoneOn φ₁ borelIcc01 := fun A _ B _ hAB ↦
    hmono1 (lebesgueIcc01_mem_Icc A) (lebesgueIcc01_mem_Icc B) (lebesgueIcc01_mono hAB)
  have ha2 : AntitoneOn φ₂ borelIcc01 := fun A _ B _ hAB ↦
    hanti2 (lebesgueIcc01_mem_Icc A) (lebesgueIcc01_mem_Icc B) (lebesgueIcc01_mono hAB)
  have he1 : φ₁ ∅ = 0 := by simp [φ₁, h0_1]
  have he2 : φ₂ ∅ = 0 := by simp [φ₂, h0_2]
  have hsum' : ∀ X ∈ borelIcc01, φ X = φ₁ X + φ₂ X :=
    fun X _ ↦ hsum (lebesgueIcc01 X) (lebesgueIcc01_mem_Icc X)
  have hbdd1 : IsBoundedOn borelIcc01 φ₁ := ⟨M, fun X _ ↦ by
    obtain ⟨hl, hu⟩ := hb1 _ (lebesgueIcc01_mem_Icc X)
    rwa [abs_of_nonneg hl]⟩
  have hbdd2 : IsBoundedOn borelIcc01 φ₂ := ⟨M, fun X _ ↦ by
    obtain ⟨hl, hu⟩ := hb2 _ (lebesgueIcc01_mem_Icc X)
    rw [abs_of_nonpos hu]; linarith⟩
  have hn1 : supNormOn borelIcc01 φ₁ ≤ 1 * supNormOn borelIcc01 φ := by
    rw [one_mul]
    exact (supNormOn_le_of_nonneg hM_nn fun X _ ↦ by
      obtain ⟨hl, hu⟩ := hb1 _ (lebesgueIcc01_mem_Icc X)
      rwa [abs_of_nonneg hl]).trans hM_le
  have hn2 : supNormOn borelIcc01 φ₂ ≤ 1 * supNormOn borelIcc01 φ := by
    rw [one_mul]
    exact (supNormOn_le_of_nonneg hM_nn fun X _ ↦ by
      obtain ⟨hl, hu⟩ := hb2 _ (lebesgueIcc01_mem_Icc X)
      rw [abs_of_nonpos hu]; linarith).trans hM_le
  exact ⟨φ₁, φ₂, ⟨hsub1, hsub2, hm1, ha2, he1, he2, hsum'⟩, hbdd1, hbdd2, hn1, hn2⟩

/-- **Unconditional `1`-bounded monotonic sum-decomposition** (Section 2, line 250): for every
real-valued concave function `h` on `[0, 1]` satisfying `h 0 = 0` and `0 ≤ h` on `[0, 1]`, the
set function `X ↦ h (lebesgueIcc01 X)` admits a `1`-bounded monotonic sum-decomposition on
`borelIcc01` (with no continuity assumption on `h`). -/
theorem exists_one_bounded_sumDecomp_concave_lebesgue {h : ℝ → ℝ}
    (h0 : h 0 = 0) (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h) :
    ∃ φ₁ φ₂ : Set (Set.Icc (0 : ℝ) 1) → ℝ,
      IsCBoundedSumDecompOn borelIcc01 1 (fun X ↦ h (lebesgueIcc01 X)) φ₁ φ₂ := by
  have hmid : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (h x + h y) / 2 ≤ h ((x + y) / 2) := fun x hx y hy ↦ by
    have hc := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have harg : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (x + y) / 2 := by
      simp only [smul_eq_mul]; ring
    rw [harg, smul_eq_mul, smul_eq_mul] at hc
    linarith
  have hcont_Ioo : ContinuousOn h (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_Ioo_of_midpoint_nonneg hnn hmid
  have hbdd_Icc : BddAbove (h '' Set.Icc (0 : ℝ) 1) := bddAbove_of_concave_nonneg hnn hconc
  have hbdd_Ioo : BddAbove (h '' Set.Ioo (0 : ℝ) 1) :=
    hbdd_Icc.mono (Set.image_mono Set.Ioo_subset_Icc_self)
  have hne_Ioo : (h '' Set.Ioo (0 : ℝ) 1).Nonempty :=
    ⟨h (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  let M : ℝ := sSup (h '' Set.Ioo (0 : ℝ) 1)
  have hM_nn : 0 ≤ M :=
    (hnn (1 / 2) ⟨by norm_num, by norm_num⟩).trans
      (le_csSup hbdd_Ioo ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
  let φ : Set (Set.Icc (0 : ℝ) 1) → ℝ := fun X ↦ h (lebesgueIcc01 X)
  have hbdd_φ : IsBoundedOn borelIcc01 φ := by
    obtain ⟨B, hB⟩ := hbdd_Icc
    refine ⟨max B 0, fun X _ ↦ ?_⟩
    have hX := lebesgueIcc01_mem_Icc X
    rw [abs_of_nonneg (hnn _ hX)]
    exact (hB ⟨lebesgueIcc01 X, hX, rfl⟩).trans (le_max_left B 0)
  have hM_le : M ≤ supNormOn borelIcc01 φ := by
    refine csSup_le hne_Ioo ?_
    rintro _ ⟨t, ht, rfl⟩
    have hsubX := subIcc_mem_borel 0 t
    have hle := abs_le_supNormOn hbdd_φ hsubX
    have hmt := lebesgueIcc01_subIcc le_rfl ht.1.le ht.2.le
    simp only [sub_zero] at hmt
    dsimp only [φ] at hle
    rw [hmt, abs_of_nonneg (hnn t ⟨ht.1.le, ht.2.le⟩)] at hle
    exact hle
  by_cases hmono_Ioo : MonotoneOn h (Set.Ioo (0 : ℝ) 1)
  · by_cases hM1 : M ≤ h 1
    · refine exists_one_bounded_sumDecomp_concave_lebesgue_of_isMaxOn h0 hnn hconc
        ⟨by norm_num, le_rfl⟩ fun z hz ↦ ?_
      change h z ≤ h 1
      rcases eq_or_lt_of_le hz.1 with rfl | hz0
      · rw [h0]; exact hnn 1 ⟨by norm_num, le_rfl⟩
      · rcases eq_or_lt_of_le hz.2 with rfl | hz1
        · exact le_rfl
        · exact (le_csSup hbdd_Ioo ⟨z, ⟨hz0, hz1⟩, rfl⟩).trans hM1
    · have h1_lt : h 1 < M := lt_of_not_ge hM1
      let h₁ : ℝ → ℝ := fun x ↦ if x < 1 then h x else M
      let h₂ : ℝ → ℝ := fun x ↦ if x < 1 then 0 else h 1 - M
      have hmono_01 : MonotoneOn h₁ (Set.Icc (0 : ℝ) 1) := by
        intro a ha b hb hab
        dsimp only [h₁]
        by_cases ha1 : a < 1 <;> by_cases hb1 : b < 1
        · simp only [ha1, hb1, ↓reduceIte]
          rcases eq_or_lt_of_le ha.1 with rfl | ha0
          · rw [h0]; exact hnn b hb
          · exact hmono_Ioo ⟨ha0, ha1⟩ ⟨ha0.trans_le hab, hb1⟩ hab
        · simp only [ha1, hb1, ↓reduceIte]
          rcases eq_or_lt_of_le ha.1 with rfl | ha0
          · rw [h0]; exact hM_nn
          · exact le_csSup hbdd_Ioo ⟨a, ⟨ha0, ha1⟩, rfl⟩
        · exfalso; exact ha1 (hab.trans_lt hb1)
        · simp only [ha1, hb1, ↓reduceIte]; exact le_rfl
      have hanti_01 : AntitoneOn h₂ (Set.Icc (0 : ℝ) 1) := by
        intro a ha b hb hab
        dsimp only [h₂]
        by_cases ha1 : a < 1 <;> by_cases hb1 : b < 1
        · simp only [ha1, hb1, ↓reduceIte]; exact le_rfl
        · simp only [ha1, hb1, ↓reduceIte]; linarith
        · exfalso; exact ha1 (hab.trans_lt hb1)
        · simp only [ha1, hb1, ↓reduceIte]; exact le_rfl
      have hconc1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h₁ := by
        have haux : ∀ {x a b : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → x < 1 →
            0 < a → 0 < b → a + b = 1 → a * h x + b * M ≤ h (a * x + b) := by
          intro x a b hx hx1 ha hb hab
          set z : ℝ := a * x + b
          have hz_pos : 0 < z := by nlinarith [hx.1]
          have hz_lt1 : z < 1 := by nlinarith
          have hM_bd : M ≤ (h z - a * h x) / b := by
            refine csSup_le hne_Ioo ?_
            rintro _ ⟨t, ht, rfl⟩
            have hu_pos : 0 < a * x + b * t := by nlinarith [hx.1, ht.1]
            have hu_ltz : a * x + b * t < z := by nlinarith [ht.2]
            have hu_lt1 : a * x + b * t < 1 := hu_ltz.trans hz_lt1
            have hle_z : h (a * x + b * t) ≤ h z :=
              hmono_Ioo ⟨hu_pos, hu_lt1⟩ ⟨hz_pos, hz_lt1⟩ hu_ltz.le
            have hc := hconc.2 hx ⟨ht.1.le, ht.2.le⟩ ha.le hb.le hab
            simp only [smul_eq_mul] at hc
            rw [le_div_iff₀ hb]
            linarith
          have hmul := (le_div_iff₀ hb).mp hM_bd
          linarith
        refine ⟨convex_Icc (0 : ℝ) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        by_cases hx1 : x < 1 <;> by_cases hy1 : y < 1
        · have hz1 : a * x + b * y < 1 := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              subst hb1; simpa using hy1
            · rcases eq_or_lt_of_le hb with rfl | hb_pos
              · have ha1 : a = 1 := by linarith
                subst ha1; simpa using hx1
              · nlinarith
          dsimp only [h₁]
          simp only [hx1, hy1, hz1, ↓reduceIte]
          simpa only [smul_eq_mul] using hconc.2 hx hy ha hb hab
        · have hy_eq : y = 1 := le_antisymm hy.2 (le_of_not_gt hy1)
          subst hy_eq
          dsimp only [h₁]
          simp only [hx1, lt_irrefl, ↓reduceIte, mul_one]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; simp
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have ha1 : a = 1 := by linarith
              subst ha1; simp [hx1]
            · have hz1 : a * x + b < 1 := by nlinarith
              simp only [hz1, ↓reduceIte]
              exact haux hx hx1 ha_pos hb_pos hab
        · have hx_eq : x = 1 := le_antisymm hx.2 (le_of_not_gt hx1)
          subst hx_eq
          dsimp only [h₁]
          simp only [hy1, lt_irrefl, ↓reduceIte, mul_one]
          rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1; simp
          · rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              subst hb1; simp [hy1]
            · have hz1 : a + b * y < 1 := by nlinarith
              simp only [hz1, ↓reduceIte]
              simpa [add_comm] using haux hy hy1 hb_pos ha_pos (by linarith)
        · have hx_eq : x = 1 := le_antisymm hx.2 (le_of_not_gt hx1)
          have hy_eq : y = 1 := le_antisymm hy.2 (le_of_not_gt hy1)
          subst hx_eq; subst hy_eq
          dsimp only [h₁]; simp only [lt_irrefl, ↓reduceIte, mul_one, hab]
          nlinarith
      have hconc2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h₂ := by
        refine ⟨convex_Icc (0 : ℝ) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul, h₂]
        by_cases hlt : a * x + b * y < 1
        · simp only [hlt, ↓reduceIte]
          have h1x : (if x < 1 then (0 : ℝ) else h 1 - M) ≤ 0 := by
            split_ifs <;> linarith
          have h1y : (if y < 1 then (0 : ℝ) else h 1 - M) ≤ 0 := by
            split_ifs <;> linarith
          nlinarith
        · have heq1 : a * x + b * y = 1 := le_antisymm (by nlinarith [hx.2, hy.2])
            (le_of_not_gt hlt)
          simp only [hlt, ↓reduceIte]
          have ha0_or_x1 : a = 0 ∨ x = 1 := by
            by_contra hcon; push Not at hcon
            have : 0 < a := lt_of_le_of_ne ha (Ne.symm hcon.1)
            have : x < 1 := lt_of_le_of_ne hx.2 hcon.2
            nlinarith [hy.2]
          have hb0_or_y1 : b = 0 ∨ y = 1 := by
            by_contra hcon; push Not at hcon
            have : 0 < b := lt_of_le_of_ne hb (Ne.symm hcon.1)
            have : y < 1 := lt_of_le_of_ne hy.2 hcon.2
            nlinarith [hx.2]
          have hta : a * (if x < 1 then (0 : ℝ) else h 1 - M) = a * (h 1 - M) := by
            rcases ha0_or_x1 with rfl | rfl <;> simp
          have htb : b * (if y < 1 then (0 : ℝ) else h 1 - M) = b * (h 1 - M) := by
            rcases hb0_or_y1 with rfl | rfl <;> simp
          rw [hta, htb, ← add_mul, hab, one_mul]
      refine isCBoundedSumDecompOn_of_piecewise_lebesgue hM_nn ?_ ?_ ?_ hmono_01 hanti_01
        hconc1 hconc2 ?_ ?_ hM_le
      · simp [h₁, h0]
      · simp [h₂]
      · intro x hx
        dsimp only [h₁, h₂]
        by_cases hx1 : x < 1
        · simp [hx1]
        · have hx_eq : x = 1 := le_antisymm hx.2 (le_of_not_gt hx1)
          subst hx_eq; simp
      · intro x hx
        dsimp only [h₁]
        split_ifs with hx1
        · refine ⟨hnn x hx, ?_⟩
          rcases eq_or_lt_of_le hx.1 with rfl | hx0
          · rw [h0]; exact hM_nn
          · exact le_csSup hbdd_Ioo ⟨x, ⟨hx0, hx1⟩, rfl⟩
        · exact ⟨hM_nn, le_rfl⟩
      · intro x hx
        dsimp only [h₂]
        split_ifs
        · exact ⟨by linarith, le_rfl⟩
        · exact ⟨by linarith [hnn 1 ⟨by norm_num, le_rfl⟩], by linarith⟩
  · by_cases hanti_Ioo : AntitoneOn h (Set.Ioo (0 : ℝ) 1)
    · have h1_le_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 1, h 1 ≤ h y := by
        intro y hy
        by_contra hlt
        push Not at hlt
        let w : ℝ := (y + 1) / 2
        have hw_mem : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [w]; linarith [hy.1],
          by dsimp [w]; linarith [hy.2]⟩
        have hwa : h w ≤ h y := hanti_Ioo hy hw_mem (by dsimp [w]; linarith [hy.2])
        have hc := hconc.2 ⟨hy.1.le, hy.2.le⟩ ⟨by norm_num, le_rfl⟩
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have harg : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • 1 = w := by simp [w, smul_eq_mul]; ring
        rw [harg, smul_eq_mul, smul_eq_mul] at hc
        linarith
      have hanti_Ioc : AntitoneOn h (Set.Ioc (0 : ℝ) 1) := by
        intro a ha b hb hab
        rcases eq_or_lt_of_le hb.2 with rfl | hb1
        · rcases eq_or_lt_of_le ha.2 with rfl | ha1
          · exact le_rfl
          · exact h1_le_Ioo a ⟨ha.1, ha1⟩
        · exact hanti_Ioo ⟨ha.1, hab.trans_lt hb1⟩ ⟨hb.1, hb1⟩ hab
      have hle_M_Ioc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, h x ≤ M := fun x hx ↦ by
        rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · exact (h1_le_Ioo (1 / 2) ⟨by norm_num, by norm_num⟩).trans
            (le_csSup hbdd_Ioo ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
        · exact le_csSup hbdd_Ioo ⟨x, ⟨hx.1, hx1⟩, rfl⟩
      let h₁ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else M
      let h₂ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else h x - M
      have hmono_01 : MonotoneOn h₁ (Set.Icc (0 : ℝ) 1) := by
        intro a ha b hb hab
        dsimp only [h₁]
        by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
        · simp [ha0, hb0]
        · simp [ha0, hb0, hM_nn]
        · exfalso; exact ha0 (le_antisymm (hb0 ▸ hab) ha.1)
        · simp [ha0, hb0]
      have hanti_01 : AntitoneOn h₂ (Set.Icc (0 : ℝ) 1) := by
        intro a ha b hb hab
        dsimp only [h₂]
        by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
        · simp [ha0, hb0]
        · simp only [ha0, hb0, ↓reduceIte]
          have hbpos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
          linarith [hle_M_Ioc b ⟨hbpos, hb.2⟩]
        · exfalso; exact ha0 (le_antisymm (hb0 ▸ hab) ha.1)
        · simp only [ha0, hb0, ↓reduceIte]
          have hapos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
          have hbpos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
          linarith [hanti_Ioc ⟨hapos, ha.2⟩ ⟨hbpos, hb.2⟩ hab]
      have hconc1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h₁ := by
        refine ⟨convex_Icc (0 : ℝ) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul, h₁]
        by_cases hz0 : a * x + b * y = 0
        · simp only [hz0, ↓reduceIte]
          have ha0_or_x0 : a = 0 ∨ x = 0 := by
            by_contra hcon; push Not at hcon
            have : 0 < a := lt_of_le_of_ne ha (Ne.symm hcon.1)
            have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hcon.2)
            nlinarith [hb, hy.1]
          have hb0_or_y0 : b = 0 ∨ y = 0 := by
            by_contra hcon; push Not at hcon
            have : 0 < b := lt_of_le_of_ne hb (Ne.symm hcon.1)
            have : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hcon.2)
            nlinarith [ha, hx.1]
          have hta : a * (if x = 0 then (0 : ℝ) else M) = 0 := by
            rcases ha0_or_x0 with rfl | rfl <;> simp
          have htb : b * (if y = 0 then (0 : ℝ) else M) = 0 := by
            rcases hb0_or_y0 with rfl | rfl <;> simp
          linarith
        · simp only [hz0, ↓reduceIte]
          have h1x : (if x = 0 then (0 : ℝ) else M) ≤ M := by
            split_ifs <;> linarith
          have h1y : (if y = 0 then (0 : ℝ) else M) ≤ M := by
            split_ifs <;> linarith
          nlinarith
      have hconc2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h₂ := by
        have haux : ∀ {y a b : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 → 0 < y →
            0 < a → 0 < b → a + b = 1 → a * M + b * h y ≤ h (b * y) := by
          intro y a b hy hy0 ha hb hab
          let S_by : Set ℝ := h '' Set.Ioo (0 : ℝ) (b * y)
          have hby_pos : 0 < b * y := mul_pos hb hy0
          have hby_le1 : b * y ≤ 1 := by nlinarith [hy.2]
          have hne_by : S_by.Nonempty :=
            ⟨h (b * y / 2), b * y / 2, ⟨by linarith, by linarith⟩, rfl⟩
          have hM_le_by : M ≤ sSup S_by := by
            refine csSup_le hne_Ioo ?_
            rintro _ ⟨t, ht, rfl⟩
            have hs_mem : min t (b * y / 2) ∈ Set.Ioo (0 : ℝ) (b * y) :=
              ⟨lt_min ht.1 (by linarith), min_lt_iff.mpr (Or.inr (by linarith))⟩
            have hs_Ioo : min t (b * y / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨hs_mem.1, hs_mem.2.trans_le hby_le1⟩
            have hanti_t := hanti_Ioo hs_Ioo ht (min_le_left _ _)
            have hb_S : BddAbove S_by :=
              hbdd_Ioo.mono (Set.image_mono (Set.Ioo_subset_Ioo_right hby_le1))
            exact hanti_t.trans (le_csSup hb_S ⟨min t (b * y / 2), hs_mem, rfl⟩)
          have hS_bd : sSup S_by ≤ (h (b * y) - b * h y) / a := by
            refine csSup_le hne_by ?_
            rintro _ ⟨s, hs, rfl⟩
            have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans hby_le1⟩
            have hu_pos : 0 < a * s + b * y := by nlinarith [hs.1]
            have hu_le1 : a * s + b * y ≤ 1 := by nlinarith [hs_mem.2, hy.2]
            have hu_ge : b * y ≤ a * s + b * y := by nlinarith [hs.1]
            have hanti_u := hanti_Ioc ⟨hby_pos, hby_le1⟩ ⟨hu_pos, hu_le1⟩ hu_ge
            have hc := hconc.2 hs_mem hy ha.le hb.le hab
            simp only [smul_eq_mul] at hc
            rw [le_div_iff₀ ha]
            linarith
          have hM_bd := (le_div_iff₀ ha).mp (hM_le_by.trans hS_bd)
          linarith
        refine ⟨convex_Icc (0 : ℝ) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
        · subst hx0; subst hy0; simp [h₂]
        · subst hx0
          have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
          dsimp only [h₂]
          simp only [↓reduceIte, hy0, mul_zero, zero_add]
          rcases eq_or_lt_of_le hb with rfl | hb_pos
          · simp
          · have hby_ne : b * y ≠ 0 := (mul_pos hb_pos hy_pos).ne'
            simp only [hby_ne, ↓reduceIte]
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              subst hb1; simp
            · have hax := haux hy hy_pos ha_pos hb_pos hab
              calc b * (h y - M) = (a * M + b * h y) - (a + b) * M := by ring
                _ ≤ h (b * y) - 1 * M := by rw [hab]; linarith
                _ = h (b * y) - M := by ring
        · subst hy0
          have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          dsimp only [h₂]
          simp only [hx0, ↓reduceIte, mul_zero, add_zero]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp
          · have hax_ne : a * x ≠ 0 := (mul_pos ha_pos hx_pos).ne'
            simp only [hax_ne, ↓reduceIte]
            rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have ha1 : a = 1 := by linarith
              subst ha1; simp
            · have hax := haux hx hx_pos hb_pos ha_pos (by linarith)
              calc a * (h x - M) = (b * M + a * h x) - (a + b) * M := by ring
                _ ≤ h (a * x) - 1 * M := by rw [hab]; linarith
                _ = h (a * x) - M := by ring
        · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
          have hz_ne : a * x + b * y ≠ 0 := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              subst hb1; simpa using hy0
            · exact (by nlinarith : 0 < a * x + b * y).ne'
          dsimp only [h₂]
          simp only [hx0, hy0, hz_ne, ↓reduceIte]
          have hc := hconc.2 hx hy ha hb hab
          simp only [smul_eq_mul] at hc
          calc a * (h x - M) + b * (h y - M)
              = (a * h x + b * h y) - (a + b) * M := by ring
            _ ≤ h (a * x + b * y) - 1 * M := by rw [hab]; linarith
            _ = h (a * x + b * y) - M := by ring
      refine isCBoundedSumDecompOn_of_piecewise_lebesgue hM_nn ?_ ?_ ?_ hmono_01 hanti_01
        hconc1 hconc2 ?_ ?_ hM_le
      · simp [h₁]
      · simp [h₂]
      · intro x _
        dsimp only [h₁, h₂]
        split_ifs with hx0
        · subst hx0; simp [h0]
        · ring
      · intro x _
        dsimp only [h₁]
        split_ifs
        · exact ⟨le_rfl, hM_nn⟩
        · exact ⟨hM_nn, le_rfl⟩
      · intro x hx
        dsimp only [h₂]
        split_ifs with hx0
        · exact ⟨by linarith, le_rfl⟩
        · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          exact ⟨by linarith [hnn x hx], sub_nonpos.mpr (hle_M_Ioc x ⟨hxp, hx.2⟩)⟩
    · rw [MonotoneOn] at hmono_Ioo
      rw [AntitoneOn] at hanti_Ioo
      push Not at hmono_Ioo hanti_Ioo
      obtain ⟨a, ha, b, hb, hab, hba⟩ := hmono_Ioo
      obtain ⟨c, hc, d, hd, hcd, hdc⟩ := hanti_Ioo
      let p : ℝ := min a c
      let q : ℝ := max b d
      have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min ha.1 hc.1, min_lt_iff.mpr (Or.inl ha.2)⟩
      have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_max_iff.mpr (Or.inl hb.1), max_lt hb.2 hd.2⟩
      have hpq : p ≤ q := (min_le_left a c).trans (hab.trans (le_max_left b d))
      have hpq_sub : Set.Icc p q ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz ↦
        ⟨hp_mem.1.trans_le hz.1, hz.2.trans_lt hq_mem.2⟩
      obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr hpq) (hcont_Ioo.mono hpq_sub)
      have hp_mem_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_mem.1.le, hp_mem.2.le⟩
      have hq_mem_Icc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq_mem.1.le, hq_mem.2.le⟩
      have hne_p : x₀ ≠ p := by
        intro hxp
        subst hxp
        have hd_in : d ∈ Set.Icc p q := ⟨(min_le_right a c).trans hcd, le_max_right b d⟩
        have hpd : h d ≤ h p := hx₀_max hd_in
        rcases eq_or_lt_of_le (min_le_right a c) with heq | hpc_lt
        · have heq' : p = c := heq
          rw [heq'] at hpd; linarith
        · have hmin := min_le_of_concave hconc hp_mem_Icc ⟨hd.1.le, hd.2.le⟩ hpc_lt.le hcd
          have hmlt : h c < min (h p) (h d) := lt_min (hdc.trans_le hpd) hdc
          linarith
      have hne_q : x₀ ≠ q := by
        intro hxq
        subst hxq
        have ha_in : a ∈ Set.Icc p q := ⟨min_le_left a c, hab.trans (le_max_left b d)⟩
        have hqa : h a ≤ h q := hx₀_max ha_in
        rcases eq_or_lt_of_le (le_max_left b d) with heq | hbq_lt
        · have heq' : b = q := heq
          rw [← heq'] at hqa; linarith
        · have hmin := min_le_of_concave hconc ⟨ha.1.le, ha.2.le⟩ hq_mem_Icc hab hbq_lt.le
          have hmlt : h b < min (h a) (h q) := lt_min hba (hba.trans_le hqa)
          linarith
      have hpx₀ : p < x₀ := lt_of_le_of_ne hx₀_mem.1 (Ne.symm hne_p)
      have hx₀q : x₀ < q := lt_of_le_of_ne hx₀_mem.2 hne_q
      have hx₀_Icc : x₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hp_mem.1.le.trans hx₀_mem.1, hx₀_mem.2.trans hq_mem.2.le⟩
      have hx₀_global : IsMaxOn h (Set.Icc (0 : ℝ) 1) x₀ := by
        intro z hz
        by_cases hz_pq : z ∈ Set.Icc p q
        · exact hx₀_max hz_pq
        · by_cases hzp : z < p
          · by_contra hgt
            have hgt' : h x₀ < h z := lt_of_not_ge hgt
            have hp_in : p ∈ Set.Icc p q := ⟨le_rfl, hpq⟩
            have hp_le : h p ≤ h x₀ := hx₀_max hp_in
            exact (concave_strict_middle hconc hz hx₀_Icc hzp hpx₀).2
              ⟨hp_le.trans_lt hgt', hp_le⟩
          · have hqz : q < z := lt_of_not_ge fun hzq ↦ hz_pq ⟨le_of_not_gt hzp, hzq⟩
            by_contra hgt
            have hgt' : h x₀ < h z := lt_of_not_ge hgt
            have hq_in : q ∈ Set.Icc p q := ⟨hpq, le_rfl⟩
            have hq_le : h q ≤ h x₀ := hx₀_max hq_in
            exact (concave_strict_middle hconc hx₀_Icc hz hx₀q hqz).1
              ⟨hq_le, hq_le.trans_lt hgt'⟩
      exact exists_one_bounded_sumDecomp_concave_lebesgue_of_isMaxOn h0 hnn hconc hx₀_Icc
        hx₀_global

/-- Discontinuous nonnegative concave function on `[0, 1]` vanishing at `0` and `1`:
`discontConcaveH x = if x < 1 then max x 0 else 0`. -/
noncomputable def discontConcaveH (x : ℝ) : ℝ :=
  if x < 1 then max x 0 else 0

/-- Definitional unfolding of `discontConcaveH`. -/
theorem discontConcaveH_def :
    discontConcaveH = fun x : ℝ ↦ if x < 1 then max x 0 else 0 := by rfl

@[simp, grind =]
theorem discontConcaveH_apply (x : ℝ) :
    discontConcaveH x = if x < 1 then max x 0 else 0 := by rfl

/-- `discontConcaveH 0 = 0`. -/
@[grind =]
theorem discontConcaveH_zero : discontConcaveH 0 = 0 := by
  simp [discontConcaveH_apply]

/-- `discontConcaveH 1 = 0`. -/
@[grind =]
theorem discontConcaveH_one : discontConcaveH 1 = 0 := by
  simp [discontConcaveH_apply]

theorem discontConcaveH_nonneg (x : ℝ) : 0 ≤ discontConcaveH x := by
  dsimp only [discontConcaveH]
  split_ifs
  · exact le_max_right x 0
  · exact le_rfl

/-- `discontConcaveH` is concave on `Set.Icc (0 : ℝ) 1`. -/
theorem concaveOn_discontConcaveH : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) discontConcaveH := by
  refine ⟨convex_Icc (0 : ℝ) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, discontConcaveH_apply]
  have hxy_nn : 0 ≤ a * x + b * y := by nlinarith [hx.1, hy.1]
  by_cases hlt : a * x + b * y < 1
  · simp only [hlt, ↓reduceIte, max_eq_left hxy_nn]
    have hx_le : (if x < 1 then max x 0 else 0) ≤ x := by
      split_ifs
      · rw [max_eq_left hx.1]
      · exact hx.1
    have hy_le : (if y < 1 then max y 0 else 0) ≤ y := by
      split_ifs
      · rw [max_eq_left hy.1]
      · exact hy.1
    nlinarith
  · have heq1 : a * x + b * y = 1 := le_antisymm (by nlinarith [hx.2, hy.2]) (le_of_not_gt hlt)
    simp only [hlt, ↓reduceIte]
    have ha0_or_x1 : a = 0 ∨ x = 1 := by
      by_contra h
      push Not at h
      have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm h.1)
      have hx_lt : x < 1 := lt_of_le_of_ne hx.2 h.2
      nlinarith [hy.2]
    have hb0_or_y1 : b = 0 ∨ y = 1 := by
      by_contra h
      push Not at h
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm h.1)
      have hy_lt : y < 1 := lt_of_le_of_ne hy.2 h.2
      nlinarith [hx.2]
    have hta : a * (if x < 1 then max x 0 else 0) = 0 := by
      rcases ha0_or_x1 with rfl | rfl <;> simp
    have htb : b * (if y < 1 then max y 0 else 0) = 0 := by
      rcases hb0_or_y1 with rfl | rfl <;> simp
    linarith

/-- Witness showing that the prose proof step `x₀ = argmax(h)` at line 250 fails when `h` has an
endpoint discontinuity: `discontConcaveH` is concave, nonnegative on `[0, 1]`, vanishes at `0`,
is neither monotone nor antitone on `[0, 1]`, yet attains no maximum on `[0, 1]`. -/
theorem discontConcaveH_no_maxOn :
    discontConcaveH 0 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ discontConcaveH x) ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) discontConcaveH ∧
      ¬ MonotoneOn discontConcaveH (Set.Icc (0 : ℝ) 1) ∧
      ¬ AntitoneOn discontConcaveH (Set.Icc (0 : ℝ) 1) ∧
      ¬ ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMaxOn discontConcaveH (Set.Icc (0 : ℝ) 1) x₀ := by
  refine ⟨discontConcaveH_zero, fun x _ ↦ discontConcaveH_nonneg x, concaveOn_discontConcaveH,
    ?_, ?_, ?_⟩
  · intro hm
    have h := hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 / 2 : ℝ) ≤ 1)
    simp [discontConcaveH_apply] at h
    norm_num at h
  · intro ha
    have h := ha ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simp [discontConcaveH_apply] at h
    norm_num at h
  · rintro ⟨x₀, hx₀, hmax⟩
    by_cases hx1 : x₀ < 1
    · have hy : (x₀ + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx₀.1], by linarith⟩
      have hle : discontConcaveH ((x₀ + 1) / 2) ≤ discontConcaveH x₀ := hmax hy
      have hylt : (x₀ + 1) / 2 < 1 := by linarith
      simp only [discontConcaveH_apply, hx1, hylt, ↓reduceIte, max_eq_left hx₀.1,
        max_eq_left hy.1] at hle
      linarith
    · have hx_eq : x₀ = 1 := le_antisymm hx₀.2 (le_of_not_gt hx1)
      subst hx_eq
      have hle : discontConcaveH (1 / 2) ≤ discontConcaveH 1 :=
        hmax ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2), (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
      simp [discontConcaveH_apply] at hle
      norm_num at hle

/-- Explicit `1`-bounded monotonic sum-decomposition for `X ↦ discontConcaveH (lebesgueIcc01 X)`
on `borelIcc01` (matching `exists_one_bounded_sumDecomp_concave_lebesgue`). -/
theorem discontConcaveH_has_one_bounded_sumDecomp :
    ∃ φ₁ φ₂ : Set (Set.Icc (0 : ℝ) 1) → ℝ,
      IsCBoundedSumDecompOn borelIcc01 1 (fun X ↦ discontConcaveH (lebesgueIcc01 X)) φ₁ φ₂ :=
  exists_one_bounded_sumDecomp_concave_lebesgue discontConcaveH_zero
    (fun x _ ↦ discontConcaveH_nonneg x) concaveOn_discontConcaveH

end ConcaveLebesgue

end Papers.arxiv_2406_04728
