module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "Characterization of weakly
   porous sets via dyadic coverings", arXiv:2407.03675v2, https://arxiv.org/abs/2407.03675.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03675.DyadicCube
public import Papers.arxiv_2407_03675.SummationAndEntropy
public import Papers.arxiv_2407_03675.WeakPorosity
public import Papers.arxiv_2407_03675.WeakPorosityBLO
public import Papers.arxiv_2407_03675.MainTheorems
public import PaperLib.Topology.MetricSpace.UniformPorosity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dyadic Characterizations of Porous Sets and Carleson Embedding Corollaries

This module formalizes Vasin's dyadic characterizations of uniformly porous sets in
`EuclideanSpace ℝ (Fin d)` ($d \ge 1$) and the resulting dyadic Carleson embedding inequalities
(`main.tex`, `arXiv:2407.03675v2`, Sections 1.5 and 2.5–2.6:
Theorem 7 / `cor3` and Corollary 8 / `cor4`), proved under standard Lean axioms, together with
joint intended-domain non-vacuity witnesses on singletons in every positive dimension and an
infinite coordinate line in $\mathbb{R}^2$.

## Main declarations

- `PorousCondI`, `PorousCondII`, `PorousCondIII`: Dyn'kin's inequality, the Borichev–Nicolau–Thomas
  Carleson measure property, and the $L^p$ dyadic Carleson embedding inequality (Theorem 7).
- `porousCondI_iff_II`, `porousCondII_iff_porousCondIII`: exact and $p$-dependent equivalences among
  the three conditions.
- `isUniformlyPorous_iff_porousCondI`, `isUniformlyPorous_iff_porousCondII`,
  `isUniformlyPorous_iff_porousCondIII_of_le`, `isUniformlyPorous_iff_porousCondIII`,
  `isUniformlyPorous_dyadic_equiv`: **Theorem 7** (`cor3`).
- `dyadicSeqNorm`, `carleson_mixedNorm_top`, `carleson_mixedNorm_lt_top`,
  `carleson_mixedNorm`: **Corollary 8** (`cor4`).
- `singleton_zero_witness`, `xAxis_plane_witness`: non-vacuity verification of Theorem 6,
  Theorem 7, and Corollary 8 on $\{0\} \subset \mathbb{R}^d$ and $\mathbb{R} \cdot e_0 \subset
  \mathbb{R}^2$.

## Source correspondence

- `main.tex` (`arXiv:2407.03675v2`, Sections 1.5 and 2.5–2.6:
  Theorem 7 / `\label{cor3}`, Corollary 8 / `\label{cor4}`).

## Formalization notes

See `README.md#formalization-notes`: `PorousCondI` restricts to cubes meeting $E$ and carries
$|\overline{E}| = 0$, while `PorousCondII` and `PorousCondIII` require genuine summability (which
implies $|\overline{E}| = 0$).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2407_03675

section Helpers

private lemma summable_iff_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Summable f ↔ ∑' x, ENNReal.ofReal (f x) ≠ ⊤ := by
  rw [show (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ (Real.toNNReal (f x) : ℝ≥0∞) from rfl,
    ENNReal.tsum_coe_ne_top_iff_summable]
  exact ⟨fun h ↦ h.toNNReal,
    fun h ↦ (NNReal.summable_coe.mpr h).congr fun x ↦ Real.coe_toNNReal (f x) (hf x)⟩

private lemma tsum_le_tsum_of_inj_ennreal {ι κ : Type*} (f : ι → ℝ≥0∞) (g : κ → ℝ≥0∞)
    (φ : ι → κ) (hφ : Function.Injective φ) (hle : ∀ i, f i ≤ g (φ i)) :
    ∑' i, f i ≤ ∑' j, g j := by
  classical
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, g (φ i) := Finset.sum_le_sum fun i _ ↦ hle i
    _ = ∑ j ∈ s.image φ, g j := (Finset.sum_image fun a _ b _ h ↦ hφ h).symm
    _ ≤ ⨆ t : Finset κ, ∑ j ∈ t, g j := le_iSup (fun t : Finset κ ↦ ∑ j ∈ t, g j) (s.image φ)

private lemma tsum_subtype_filter_eq {α : Type*} {A : Set α} (P : α → Prop)
    [DecidablePred P] (f : α → ℝ≥0∞) :
    (∑' x : A, if P x.1 then f x.1 else 0) = ∑' x : {x ∈ A | P x}, f x.1 := by
  classical
  let e : {x : A | P x.1} ≃ {x ∈ A | P x} :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [tsum_congr fun x ↦ show (if P x.1 then f x.1 else 0) =
      ({x : A | P x.1} : Set A).indicator (fun x : A ↦ f x.1) x by by_cases h : P x.1 <;> simp [h],
    ← tsum_subtype {x : A | P x.1} (fun x : A ↦ f x.1)]
  exact e.tsum_eq (fun x : {x ∈ A | P x} ↦ f x.1)

private lemma tsum_le_tsum_of_cover {β : Type*} (Tt Mt : Set β)
    (sub : β → β → Prop) (hcov : ∀ q ∈ Tt, ∃ m ∈ Mt, sub q m) (p : β → ℝ≥0∞) :
    ∑' q : Tt, p q.1 ≤ ∑' m : Mt, ∑' q : {q ∈ Tt | sub q m.1}, p q.1 := by
  classical
  calc ∑' q : Tt, p q.1
      ≤ ∑' q : Tt, ∑' m : Mt, if sub q.1 m.1 then p q.1 else 0 :=
        tsum_le_tsum fun q ↦ by
          obtain ⟨m, hm, hsub⟩ := hcov q.1 q.2
          exact (by simp [hsub] : p q.1 = if sub q.1 m then p q.1 else 0).trans_le
            (le_tsum (fun m' : Mt ↦ if sub q.1 m'.1 then p q.1 else 0) ⟨m, hm⟩)
    _ = ∑' m : Mt, ∑' q : Tt, if sub q.1 m.1 then p q.1 else 0 := tsum_comm
    _ = ∑' m : Mt, ∑' q : {q ∈ Tt | sub q m.1}, p q.1 :=
        tsum_congr fun m ↦ tsum_subtype_filter_eq (fun q ↦ sub q m.1) p

end Helpers

/-! ### Theorem 7 (`cor3`): Dyadic Characterizations of Porous Sets -/

section DyadicPorosityEquiv

variable {d : ℕ} [NeZero d]

/-- Dyn'kin dyadic entropy condition for uniform porosity: $E$ is nonempty with
$|\overline{E}| = 0$, and for every cube $R$ meeting $E$,
$\sum_{Q' \in \mathcal{F}(R, E)} |Q'| \log_2(1/\ell(Q')) \le |R| (\log_2(1/\ell(R)) + C)$. -/
def PorousCondI (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  E.Nonempty ∧ volume (closure E) = 0 ∧
    ∀ R : Cube d, ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty →
      Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ∧
      (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤
        (Real.logb 2 (1 / R.side) + C) * R.vol

/-- Borichev–Nicolau–Thomas Carleson measure property: $E$ is nonempty, and for every cube $R$,
$\sum_{Q \in \mathcal{D}(R, E)} |Q| \le C |R|$. -/
def PorousCondII (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  E.Nonempty ∧ ∀ R : Cube d,
    Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) ∧
    (∑' Q : R.dyadicHit E, Q.1.vol) ≤ C * R.vol

/-- Dyadic $L^p$ Carleson embedding inequality: $E$ is nonempty, $1 \le p$, and for every cube $R$
and nonnegative sequence $a : \mathrm{Cube}\, d \to [0, \infty]$,
$\|(\sum_{Q \in \mathcal{D}(R, E)} a_Q^p \chi_Q)^{1/p}\|_p \le
C \|\sup_{Q \in \mathcal{D}(R, E)} a_Q \chi_Q\|_p$. -/
def PorousCondIII (E : Set (EuclideanSpace ℝ (Fin d))) (p C : ℝ) : Prop :=
  E.Nonempty ∧ 1 ≤ p ∧
    ∀ (R : Cube d) (a : Cube d → ℝ≥0∞),
      eLpNorm
          (fun x ↦ (∑' Q : R.dyadicHit E,
            Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1 ^ p) x) ^
              (1 / p))
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C *
          eLpNorm
            (fun x ↦ ⨆ Q : R.dyadicHit E,
              Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x)
            (ENNReal.ofReal p) volume

lemma porousCondI_def (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    PorousCondI E C =
      (E.Nonempty ∧ volume (closure E) = 0 ∧
        ∀ R : Cube d, ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty →
          Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ∧
          (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤
            (Real.logb 2 (1 / R.side) + C) * R.vol) :=
  rfl

@[simp, grind =]
lemma porousCondI_iff {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ} :
    PorousCondI E C ↔
      E.Nonempty ∧ volume (closure E) = 0 ∧
        ∀ R : Cube d, ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty →
          Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ∧
          (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤
            (Real.logb 2 (1 / R.side) + C) * R.vol :=
  Iff.rfl

lemma porousCondII_def (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    PorousCondII E C =
      (E.Nonempty ∧ ∀ R : Cube d,
        Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) ∧
        (∑' Q : R.dyadicHit E, Q.1.vol) ≤ C * R.vol) :=
  rfl

@[simp, grind =]
lemma porousCondII_iff {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ} :
    PorousCondII E C ↔
      E.Nonempty ∧ ∀ R : Cube d,
        Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) ∧
        (∑' Q : R.dyadicHit E, Q.1.vol) ≤ C * R.vol :=
  Iff.rfl

lemma porousCondIII_def (E : Set (EuclideanSpace ℝ (Fin d))) (p C : ℝ) :
    PorousCondIII E p C =
      (E.Nonempty ∧ 1 ≤ p ∧
        ∀ (R : Cube d) (a : Cube d → ℝ≥0∞),
          eLpNorm
              (fun x ↦ (∑' Q : R.dyadicHit E,
                Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1 ^ p) x) ^
                  (1 / p))
              (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C *
              eLpNorm
                (fun x ↦ ⨆ Q : R.dyadicHit E,
                  Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x)
                (ENNReal.ofReal p) volume) :=
  rfl

@[simp, grind =]
lemma porousCondIII_iff {E : Set (EuclideanSpace ℝ (Fin d))} {p C : ℝ} :
    PorousCondIII E p C ↔
      E.Nonempty ∧ 1 ≤ p ∧
        ∀ (R : Cube d) (a : Cube d → ℝ≥0∞),
          eLpNorm
              (fun x ↦ (∑' Q : R.dyadicHit E,
                Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1 ^ p) x) ^
                  (1 / p))
              (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C *
              eLpNorm
                (fun x ↦ ⨆ Q : R.dyadicHit E,
                  Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x)
                (ENNReal.ofReal p) volume :=
  Iff.rfl

private lemma porousCondI_pos_const {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hI : PorousCondI E C) : 0 < C := by
  obtain ⟨⟨e, he⟩, hE_vol, h⟩ := hI
  let R : Cube d := { origin := fun i ↦ e i, side := 1, side_pos := zero_lt_one }
  have hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty :=
    ⟨e, fun _ ↦ ⟨le_rfl, by linarith⟩, he⟩
  obtain ⟨hsum, hle⟩ := h R hRE
  have hsum' : Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side)) :=
    hsum
  have hdy : Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) :=
    (summable_dyadicHit_vol_iff R hE_vol).mpr hsum'
  have hid := summation_identity_real R hE_vol hdy
  have hpos : 0 < ∑' Q : R.dyadicHit E, Q.1.vol :=
    lt_of_lt_of_le R.vol_pos
      (hdy.le_tsum ⟨R, R.self_mem_dyadicDecomp, hRE⟩ fun Q _ ↦ Q.1.vol_pos.le)
  have hside1 : R.side = 1 := rfl
  simp only [hside1, div_one, Real.logb_one, zero_add] at hle hid
  rw [hid] at hpos
  exact (mul_pos_iff_of_pos_right R.vol_pos).mp (hpos.trans_le hle)

private lemma porousCondII_one_le_const {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hII : PorousCondII E C) : 1 ≤ C := by
  obtain ⟨⟨e, he⟩, h⟩ := hII
  let R : Cube d := { origin := fun i ↦ e i, side := 1, side_pos := zero_lt_one }
  have hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty :=
    ⟨e, fun _ ↦ ⟨le_rfl, by linarith⟩, he⟩
  obtain ⟨hsum, hle⟩ := h R
  have hR_le : R.vol ≤ ∑' Q : R.dyadicHit E, Q.1.vol :=
    hsum.le_tsum ⟨R, R.self_mem_dyadicDecomp, hRE⟩ fun Q _ ↦ Q.1.vol_pos.le
  have h1 : 1 * R.vol ≤ C * R.vol := (one_mul R.vol).symm ▸ hR_le.trans hle
  exact le_of_mul_le_mul_right h1 R.vol_pos

/-- Equivalence between `PorousCondI` and `PorousCondII` with the exact same constant $C$. -/
theorem porousCondI_iff_II (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    PorousCondI E C ↔ PorousCondII E C := by
  constructor
  · intro hI
    have hC_pos : 0 < C := porousCondI_pos_const hI
    obtain ⟨hE_ne, hE_vol, h⟩ := hI
    refine ⟨hE_ne, fun R ↦ ?_⟩
    by_cases hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty
    · obtain ⟨hsum, hle⟩ := h R hRE
      have hvol_sum : Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol) := by
        rw [summable_iff_tsum_ofReal_ne_top fun Q' ↦ Q'.1.vol_pos.le]
        simp_rw [← Cube.volume_eq]
        rw [R.tsum_volume_maximalFree hRE hE_vol]
        exact R.volume_ne_top
      have htsum_vol : ∑' Q' : R.maximalFree E, Q'.1.vol = R.vol := by
        have h1 := R.tsum_volume_maximalFree hRE hE_vol
        simp_rw [Cube.volume_eq] at h1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun Q' ↦ Q'.1.vol_pos.le) hvol_sum] at h1
        exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun Q' ↦ Q'.1.vol_pos.le)
          R.vol_pos.le).mp h1
      have hsplit : (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side)) =
          fun Q' ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side) + Q'.1.vol * Real.logb 2 R.side := by
        ext Q'
        rw [Real.logb_div R.side_pos.ne' Q'.1.side_pos.ne',
          Real.logb_div one_ne_zero Q'.1.side_pos.ne', Real.logb_one]; ring
      have hsum' : Summable
          (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side)) :=
        hsplit ▸ hsum.add (hvol_sum.mul_right _)
      have hdy : Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) :=
        (summable_dyadicHit_vol_iff R hE_vol).mpr hsum'
      have hid := summation_identity_real R hE_vol hdy
      rw [hsplit, hsum.tsum_add (hvol_sum.mul_right _), tsum_mul_right, htsum_vol] at hid
      have hlog : Real.logb 2 (1 / R.side) = -Real.logb 2 R.side := by
        rw [one_div, Real.logb_inv]
      refine ⟨hdy, ?_⟩
      rw [hlog] at hle
      rw [hid]
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hRE
      have _ : IsEmpty (R.dyadicHit E) := ⟨fun Q ↦ by
        obtain ⟨x, hxQ, hxE⟩ := Q.2.2
        have hxR := Cube.subset_of_mem_dyadicDecomp Q.2.1 hxQ
        have hmem : x ∈ (R : Set (EuclideanSpace ℝ (Fin d))) ∩ E := ⟨hxR, hxE⟩
        rw [hRE] at hmem; exact hmem⟩
      refine ⟨summable_empty, ?_⟩
      rw [tsum_empty]
      exact mul_nonneg hC_pos.le R.vol_pos.le
  · intro hII
    have hE_vol : volume (closure E) = 0 :=
      volume_closure_eq_zero_of_forall_summable_dyadicHit fun R ↦ (hII.2 R).1
    refine ⟨hII.1, hE_vol, fun R hRE ↦ ?_⟩
    obtain ⟨hdy, hle⟩ := hII.2 R
    have hvol_sum : Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol) := by
      rw [summable_iff_tsum_ofReal_ne_top fun Q' ↦ Q'.1.vol_pos.le]
      simp_rw [← Cube.volume_eq]
      rw [R.tsum_volume_maximalFree hRE hE_vol]
      exact R.volume_ne_top
    have htsum_vol : ∑' Q' : R.maximalFree E, Q'.1.vol = R.vol := by
      have h1 := R.tsum_volume_maximalFree hRE hE_vol
      simp_rw [Cube.volume_eq] at h1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun Q' ↦ Q'.1.vol_pos.le) hvol_sum] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun Q' ↦ Q'.1.vol_pos.le)
        R.vol_pos.le).mp h1
    have hsum' := (summable_dyadicHit_vol_iff R hE_vol).mp hdy
    have hsplit : (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) =
        fun Q' ↦ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side) - Q'.1.vol * Real.logb 2 R.side := by
      ext Q'
      rw [Real.logb_div R.side_pos.ne' Q'.1.side_pos.ne',
        Real.logb_div one_ne_zero Q'.1.side_pos.ne', Real.logb_one]; ring
    have hsum : Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) :=
      hsplit ▸ hsum'.sub (hvol_sum.mul_right _)
    have hid := summation_identity_real R hE_vol hdy
    refine ⟨hsum, ?_⟩
    rw [hsplit, hsum'.tsum_sub (hvol_sum.mul_right _), tsum_mul_right, htsum_vol, ← hid]
    have hlog : Real.logb 2 (1 / R.side) = -Real.logb 2 R.side := by
      rw [one_div, Real.logb_inv]
    rw [hlog]
    linarith

/-- Characterization of uniform porosity via `PorousCondII` (Borichev–Nicolau–Thomas). -/
theorem isUniformlyPorous_iff_porousCondII {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) :
    Metric.IsUniformlyPorous E ↔ ∃ C : ℝ, PorousCondII E C := by
  constructor
  · intro hpor
    have hwp : IsWeaklyPorous E := isWeaklyPorous_of_isUniformlyPorous hE hpor
    obtain ⟨C₁, hII_wp⟩ := isWeaklyPorous_iff_condII.mp hwp
    obtain ⟨C₂, _, hpor_bound⟩ := exists_largestFreeCube_vol_le_of_isUniformlyPorous hpor
    have hC₂_ge1 : 1 ≤ C₂ := by
      obtain ⟨M, hM, hvol⟩ := hpor_bound (Cube.unit d)
      have hM_le : M.vol ≤ (Cube.unit d).vol := by
        rw [Cube.vol_def, Cube.vol_def]
        exact pow_le_pow_left₀ M.side_pos.le (side_le_of_mem_dyadicDecomp hM.1) d
      rw [Cube.unit_vol] at hvol hM_le
      nlinarith [M.vol_pos]
    let C : ℝ := Real.logb 2 C₂ + C₁
    refine ⟨C, hE, fun R ↦ ?_⟩
    obtain ⟨M₁, hM₁, hsum, hle⟩ := hII_wp.2 R
    obtain ⟨M₂, hM₂, hvol_le⟩ := hpor_bound R
    rw [Cube.vol_def, Cube.vol_def, ← Cube.side_eq_of_isLargestFreeCube hM₁ hM₂] at hvol_le
    have hlog_le : Real.logb 2 (R.side / M₁.side) ≤ Real.logb 2 C₂ := by
      have hpow_le : (R.side / M₁.side) ^ d ≤ C₂ := by
        rw [div_pow, div_le_iff₀ (show (0 : ℝ) < M₁.side ^ d from M₁.vol_pos)]
        exact hvol_le
      have hratio_le : R.side / M₁.side ≤ C₂ := by
        have h1 : 1 ≤ R.side / M₁.side :=
          (one_le_div M₁.side_pos).mpr (side_le_of_mem_dyadicDecomp hM₁.1)
        exact (le_self_pow₀ h1 (NeZero.ne d)).trans hpow_le
      exact Real.logb_le_logb_of_le one_lt_two (div_pos R.side_pos M₁.side_pos) hratio_le
    refine ⟨hsum, hle.trans (mul_le_mul_of_nonneg_right (by linarith) R.vol_pos.le)⟩
  · rintro ⟨C, _, hII⟩
    have hC_ge1 : 1 ≤ C := porousCondII_one_le_const ⟨hE, hII⟩
    have hE_vol : volume (closure E) = 0 :=
      volume_closure_eq_zero_of_forall_summable_dyadicHit fun R ↦ (hII R).1
    refine isUniformlyPorous_iff_largestFreeCube_bound.mpr ⟨((2 : ℝ) ^ C) ^ d, fun R ↦ ?_⟩
    obtain ⟨M, hM⟩ := R.isLargestFreeCube_of_volume_closure_eq_zero hE_vol
    obtain ⟨hsum, hle⟩ := hII R
    have hsp := summable_dyadicHit_iff_dyadicHitZero R hM
    have heq := hsp.2 hsum
    have h0_nn : 0 ≤ ∑' Q : R.dyadicHitZero E M, Q.1.vol := tsum_nonneg fun Q ↦ Q.1.vol_pos.le
    have hlog_le : Real.logb 2 (R.side / M.side) ≤ C := by
      have h1 : Real.logb 2 (R.side / M.side) * R.vol ≤ C * R.vol := by linarith
      exact le_of_mul_le_mul_right h1 R.vol_pos
    have hratio_le : R.side / M.side ≤ (2 : ℝ) ^ C := by
      have hpow := (Real.rpow_le_rpow_left_iff one_lt_two).mpr hlog_le
      rwa [Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos R.side_pos M.side_pos)] at hpow
    have hvol_le : R.vol ≤ ((2 : ℝ) ^ C) ^ d * M.vol := by
      have hside : R.side ≤ (2 : ℝ) ^ C * M.side := (div_le_iff₀ M.side_pos).mp hratio_le
      calc R.vol = R.side ^ d := rfl
        _ ≤ ((2 : ℝ) ^ C * M.side) ^ d := pow_le_pow_left₀ R.side_pos.le hside d
        _ = ((2 : ℝ) ^ C) ^ d * M.vol := by rw [mul_pow]; rfl
    exact ⟨M, hM, hvol_le⟩

/-- Characterization of uniform porosity via Dyn'kin's inequality (`PorousCondI`). -/
theorem isUniformlyPorous_iff_porousCondI {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) :
    Metric.IsUniformlyPorous E ↔ ∃ C : ℝ, PorousCondI E C :=
  (isUniformlyPorous_iff_porousCondII hE).trans
    ⟨fun ⟨C, h⟩ ↦ ⟨C, (porousCondI_iff_II E C).mpr h⟩,
     fun ⟨C, h⟩ ↦ ⟨C, (porousCondI_iff_II E C).mp h⟩⟩

private lemma carleson_ennreal_of_porousCondII {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hII : PorousCondII E C) (R : Cube d) (b : Cube d → ℝ≥0∞) :
    ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        (∑' Q : R.dyadicHit E,
          Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ b Q.1) x) ∂volume ≤
      ENNReal.ofReal C *
        ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
          (⨆ Q : R.dyadicHit E,
            Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ b Q.1) x) ∂volume := by
  classical
  have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  let S : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ b Q.1) x
  have hSm : Measurable S :=
    Measurable.iSup fun Q ↦ Measurable.indicator measurable_const Q.1.measurableSet
  have hlhs_eq :
      ∫⁻ x in cs R, (∑' Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ b Q.1) x) ∂volume =
        ∑' Q : R.dyadicHit E, b Q.1 * volume (cs Q.1) := by
    rw [lintegral_tsum fun Q ↦
      (Measurable.indicator measurable_const Q.1.measurableSet).aemeasurable]
    exact tsum_congr fun Q ↦ by
      rw [setLIntegral_indicator Q.1.measurableSet, lintegral_const,
        Measure.restrict_apply_univ, inter_eq_left.mpr (Cube.subset_of_mem_dyadicDecomp Q.2.1)]
  have hrhs_eq : ∫⁻ x in cs R, S x ∂volume = ∫⁻ x, S x ∂volume := by
    rw [← lintegral_indicator R.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxR : x ∈ cs R
    · rw [Set.indicator_of_mem hxR]
    · rw [Set.indicator_of_notMem hxR, show S x = 0 from le_antisymm (iSup_le fun Q ↦ by
        simp [show x ∉ cs Q.1 from fun h ↦ hxR (Cube.subset_of_mem_dyadicDecomp Q.2.1 h)]) bot_le]
  rw [show (R : Set _) = cs R from rfl, hlhs_eq, hrhs_eq]
  have hpt : ∀ c : ℝ≥0∞, c = ∫⁻ t in Ioi (0 : ℝ),
      {t : ℝ | ENNReal.ofReal t < c}.indicator (fun _ ↦ 1) t ∂volume := fun c ↦ by
    rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.restrict_apply' measurableSet_Ioi]
    by_cases hc : c = ⊤
    · subst hc
      rw [show {t : ℝ | ENNReal.ofReal t < ⊤} ∩ Ioi (0 : ℝ) = Ioi 0 from
        Set.ext fun _ ↦ by simp [ENNReal.ofReal_lt_top], Real.volume_Ioi]
    · rw [show {t : ℝ | ENNReal.ofReal t < c} ∩ Ioi (0 : ℝ) = Ioo 0 c.toReal from Set.ext fun t ↦ by
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le hc).mp h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le hc).mpr h2, h1⟩⟩,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hc]
  have hF_meas : Measurable (Function.uncurry fun x t ↦
      {t : ℝ | ENNReal.ofReal t < S x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) := by
    have heq : (Function.uncurry fun x t ↦
        {t : ℝ | ENNReal.ofReal t < S x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) =
        {p : EuclideanSpace ℝ (Fin d) × ℝ | ENNReal.ofReal p.2 < S p.1}.indicator (fun _ ↦ 1) := by
      ext ⟨x, t⟩
      by_cases ht : ENNReal.ofReal t < S x <;> simp [ht]
    rw [heq]
    exact Measurable.indicator measurable_const
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hSm.comp measurable_fst))
  have hlayer_rhs : ∫⁻ x, S x ∂volume =
      ∫⁻ t in Ioi (0 : ℝ), volume {x | ENNReal.ofReal t < S x} ∂volume := by
    calc ∫⁻ x, S x ∂volume
      _ = ∫⁻ x, ∫⁻ t in Ioi (0 : ℝ),
            {t : ℝ | ENNReal.ofReal t < S x}.indicator (fun _ ↦ 1) t ∂volume ∂volume :=
          lintegral_congr fun x ↦ hpt (S x)
      _ = ∫⁻ t in Ioi (0 : ℝ),
            ∫⁻ x, {t : ℝ | ENNReal.ofReal t < S x}.indicator (fun _ ↦ 1) t ∂volume ∂volume :=
          lintegral_lintegral_swap hF_meas.aemeasurable
      _ = ∫⁻ t in Ioi (0 : ℝ), volume {x | ENNReal.ofReal t < S x} ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [show (fun x ↦ {t : ℝ | ENNReal.ofReal t < S x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) =
              {x | ENNReal.ofReal t < S x}.indicator (fun _ ↦ 1) from by
            ext x; by_cases ht : ENNReal.ofReal t < S x <;> simp [ht],
            lintegral_indicator (measurableSet_lt measurable_const hSm), lintegral_one,
            Measure.restrict_apply_univ]
  have hlayer_lhs : ∑' Q : R.dyadicHit E, b Q.1 * volume (cs Q.1) =
      ∫⁻ t in Ioi (0 : ℝ),
        ∑' Q : {Q ∈ R.dyadicHit E | ENNReal.ofReal t < b Q}, volume (cs Q.1) ∂volume := by
    have hid_Q : ∀ Q : R.dyadicHit E, b Q.1 * volume (cs Q.1) =
        ∫⁻ t in Ioi (0 : ℝ),
          {t : ℝ | ENNReal.ofReal t < b Q.1}.indicator (fun _ ↦ volume (cs Q.1)) t ∂volume :=
      fun Q ↦ by
        conv_lhs => rw [hpt (b Q.1)]
        rw [← lintegral_mul_const _ (Measurable.indicator measurable_const
          (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
        exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          by_cases ht : ENNReal.ofReal t < b Q.1 <;> simp [ht]
    simp_rw [hid_Q]
    rw [← lintegral_tsum fun Q ↦ (Measurable.indicator measurable_const
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [tsum_congr fun Q : R.dyadicHit E ↦
      show {t : ℝ | ENNReal.ofReal t < b Q.1}.indicator (fun _ ↦ volume (cs Q.1)) t =
        if ENNReal.ofReal t < b Q.1 then volume (cs Q.1) else 0 from by
          by_cases ht : ENNReal.ofReal t < b Q.1 <;> simp [ht]]
    exact tsum_subtype_filter_eq (fun Q ↦ ENNReal.ofReal t < b Q) (fun Q ↦ volume (cs Q))
  rw [hlayer_lhs, hlayer_rhs, ← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t ↦ ?_
  let Tt : Set (Cube d) := {Q ∈ R.dyadicHit E | ENNReal.ofReal t < b Q}
  let Mt : Set (Cube d) := {Q ∈ Tt | ∀ P ∈ Tt, cs Q ⊆ cs P → P = Q}
  have hMt_cov : ∀ Q ∈ Tt, ∃ Q₀ ∈ Mt, cs Q ⊆ cs Q₀ := fun Q hQ ↦ by
    let J := {j : ℕ | ∃ P ∈ Tt, R.dyadicLevelOf P = j ∧ cs Q ⊆ cs P}
    have hJ : J.Nonempty := ⟨R.dyadicLevelOf Q, Q, hQ, rfl, subset_rfl⟩
    obtain ⟨Q₀, hQ₀T, hQ₀j, hQQ₀⟩ := Nat.find_spec hJ
    refine ⟨Q₀, ⟨hQ₀T, fun P hPT hQ₀P ↦ ?_⟩, hQQ₀⟩
    by_contra hne
    have hlt := Cube.dyadicLevelOf_lt_of_ssubset hQ₀T.1.1 hPT.1.1
      (lt_of_le_of_ne hQ₀P fun h ↦ hne (SetLike.coe_injective h).symm)
    rw [hQ₀j] at hlt
    exact absurd (Nat.find_min' hJ ⟨P, hPT, rfl, hQQ₀.trans hQ₀P⟩) hlt.not_ge
  have hMt_disj : Mt.PairwiseDisjoint cs := fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ by
    rcases Cube.subset_or_disjoint_of_mem_dyadicDecomp hQ₁.1.1.1 hQ₂.1.1.1 with h | h | h
    · exact absurd (hQ₁.2 Q₂ hQ₂.1 h).symm hne
    · exact absurd (hQ₂.2 Q₁ hQ₁.1 h) hne
    · exact h
  have hMt_sub : (⋃ Q₀ : Mt, cs Q₀.1) ⊆ {x | ENNReal.ofReal t < S x} :=
    iUnion_subset fun Q₀ x hxQ₀ ↦ Q₀.2.1.2.trans_le
      ((Set.indicator_of_mem hxQ₀ (fun _ ↦ b Q₀.1)).symm.trans_le
        (le_iSup (fun Q : R.dyadicHit E ↦ Set.indicator (cs Q.1) (fun _ ↦ b Q.1) x)
          ⟨Q₀.1, Q₀.2.1.1⟩))
  have _ : Countable Tt := ((R.countable_dyadicHit E).mono (s₁ := Tt) fun _ h ↦ h.1).to_subtype
  have _ : Countable Mt := ((R.countable_dyadicHit E).mono (s₁ := Mt) fun _ h ↦ h.1.1).to_subtype
  calc ∑' Q : Tt, volume (cs Q.1)
    _ ≤ ∑' Q₀ : Mt, ∑' Q : {Q ∈ Tt | cs Q ⊆ cs Q₀.1}, volume (cs Q.1) :=
        tsum_le_tsum_of_cover Tt Mt (fun Q Q₀ ↦ cs Q ⊆ cs Q₀) hMt_cov (fun Q ↦ volume (cs Q))
    _ ≤ ∑' Q₀ : Mt, ∑' Q : Q₀.1.dyadicHit E, volume (cs Q.1) := tsum_le_tsum fun Q₀ ↦
        tsum_le_tsum_of_inj_ennreal _ _ (fun Q ↦ ⟨Q.1, mem_dyadicDecomp_of_subset
          Q₀.2.1.1.1 Q.2.1.1.1 Q.2.2, Q.2.1.1.2⟩) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun _ ↦ le_rfl)
    _ ≤ ∑' Q₀ : Mt, ENNReal.ofReal C * volume (cs Q₀.1) := tsum_le_tsum fun Q₀ ↦ by
        obtain ⟨hsumQ₀, hleQ₀⟩ := hII.2 Q₀.1
        dsimp only [cs]
        simp_rw [Cube.volume_eq]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun Q ↦ Q.1.vol_pos.le) hsumQ₀,
          ← ENNReal.ofReal_mul (zero_le_one.trans (porousCondII_one_le_const hII))]
        exact ENNReal.ofReal_le_ofReal hleQ₀
    _ = ENNReal.ofReal C * volume (⋃ Q₀ : Mt, cs Q₀.1) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion (fun (Q₁ Q₂ : Mt) hne ↦
          hMt_disj Q₁.2 Q₂.2 (fun h ↦ hne (Subtype.ext h))) fun Q₀ ↦ Q₀.1.measurableSet]
    _ ≤ ENNReal.ofReal C * volume {x | ENNReal.ofReal t < S x} :=
        mul_le_mul_right (measure_mono hMt_sub) _

/-- Forward implication from `PorousCondII E C` to `PorousCondIII E p (C ^ (1 / p))` in $L^p$
($1 \le p < \infty$), with explicit constant $C^{1/p}$. -/
theorem carleson_lp_of_porousCondII {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hII : PorousCondII E C) {p : ℝ} (hp : 1 ≤ p) :
    PorousCondIII E p (C ^ (1 / p)) := by
  have hC1 : 1 ≤ C := porousCondII_one_le_const hII
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨hII.1, hp, fun R a ↦ ?_⟩
  classical
  have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  let L : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    (∑' Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1 ^ p) x) ^ (1 / p)
  let S : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    ⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x
  have hLm : Measurable L :=
    (Measurable.tsum fun Q ↦
      Measurable.indicator measurable_const Q.1.measurableSet).pow_const _
  have hSm : Measurable S :=
    Measurable.iSup fun Q ↦ Measurable.indicator measurable_const Q.1.measurableSet
  have hL_pow : ∀ x, L x ^ p =
      ∑' Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1 ^ p) x := fun x ↦ by
    dsimp [L]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hS_pow : ∀ x,
      (⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1 ^ p) x) ≤ S x ^ p := fun x ↦
    iSup_le fun Q ↦ by
      by_cases hx : x ∈ cs Q.1
      · rw [Set.indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow ((Set.indicator_of_mem hx (fun _ ↦ a Q.1)).symm.trans_le
          (le_iSup (fun Q' : R.dyadicHit E ↦ Set.indicator (cs Q'.1) (fun _ ↦ a Q'.1) x) Q))
          hp0.le
      · simp [hx]
  have hL_supp : ∀ x ∉ cs R, L x = 0 := fun x hxR ↦ by
    have h0 : (∑' Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1 ^ p) x) = 0 :=
      (tsum_congr fun Q ↦ Set.indicator_of_notMem
        (fun hxQ ↦ hxR (Cube.subset_of_mem_dyadicDecomp Q.2.1 hxQ)) _).trans tsum_zero
    dsimp [L]
    rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]
  have hint_le : ∫⁻ x, L x ^ p ∂volume ≤ ENNReal.ofReal C * ∫⁻ x, S x ^ p ∂volume := by
    have hlhs : ∫⁻ x, L x ^ p ∂volume =
        ∫⁻ x in cs R, (∑' Q : R.dyadicHit E,
          Set.indicator (cs Q.1) (fun _ ↦ a Q.1 ^ p) x) ∂volume := by
      calc ∫⁻ x, L x ^ p ∂volume
        _ = ∫⁻ x, Set.indicator (cs R) (fun x ↦ L x ^ p) x ∂volume :=
            lintegral_congr fun x ↦ by
              by_cases hxR : x ∈ cs R
              · rw [Set.indicator_of_mem hxR]
              · rw [Set.indicator_of_notMem hxR, hL_supp x hxR, ENNReal.zero_rpow_of_pos hp0]
        _ = ∫⁻ x in cs R, L x ^ p ∂volume := by
            dsimp only [cs]; exact lintegral_indicator R.measurableSet (fun x ↦ L x ^ p)
        _ = _ := setLIntegral_congr_fun R.measurableSet fun x _ ↦ hL_pow x
    have hrhs : ∫⁻ x in cs R,
          (⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1 ^ p) x) ∂volume ≤
        ∫⁻ x, S x ^ p ∂volume := by
      calc ∫⁻ x in cs R,
            (⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1 ^ p) x) ∂volume
        _ ≤ ∫⁻ x in cs R, S x ^ p ∂volume := setLIntegral_mono_ae' R.measurableSet
            (.of_forall fun x _ ↦ hS_pow x)
        _ ≤ ∫⁻ x, S x ^ p ∂volume := setLIntegral_le_lintegral _ _
    exact hlhs.trans_le ((carleson_ennreal_of_porousCondII hII R (fun Q ↦ a Q ^ p)).trans
      (mul_le_mul_right hrhs _))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 hp_top hLm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 hp_top hSm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  simp_rw [eNorm_eq_self]
  calc (∫⁻ x, L x ^ p ∂volume) ^ (1 / p)
    _ ≤ (ENNReal.ofReal C * ∫⁻ x, S x ^ p ∂volume) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint_le (one_div_nonneg.mpr hp0.le)
    _ = ENNReal.ofReal C ^ (1 / p) * (∫⁻ x, S x ^ p ∂volume) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)
    _ = ENNReal.ofReal (C ^ (1 / p)) * (∫⁻ x, S x ^ p ∂volume) ^ (1 / p) := by
        rw [ENNReal.ofReal_rpow_of_pos hC0]

private lemma eLpNorm_iSup_indicator_one_le (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d)))
    {p : ℝ} (hp0 : 0 < p) :
    eLpNorm (fun x ↦ ⨆ Q : R.dyadicHit E,
        Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ (1 : ℝ≥0∞)) x)
        (ENNReal.ofReal p) volume ≤
      (volume (R : Set (EuclideanSpace ℝ (Fin d)))) ^ (1 / p) := by
  classical
  have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⨆ Q : R.dyadicHit E,
      Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞)) x) :=
    Measurable.iSup fun Q ↦ Measurable.indicator measurable_const Q.1.measurableSet
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  simp_rw [eNorm_eq_self]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp0.le)
  calc ∫⁻ x, (⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞)) x) ^ p ∂volume
    _ ≤ ∫⁻ x, Set.indicator (cs R) (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume :=
        lintegral_mono fun x ↦ by
          by_cases hxR : x ∈ cs R
          · rw [Set.indicator_of_mem hxR]
            have hsup : (⨆ Q : R.dyadicHit E,
                Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞)) x) ≤ 1 :=
              iSup_le fun Q ↦ Set.indicator_le_self _ _ _
            exact (ENNReal.rpow_le_rpow hsup hp0.le).trans_eq (ENNReal.one_rpow p)
          · have hsup : (⨆ Q : R.dyadicHit E,
                Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞)) x) = 0 :=
              le_antisymm (iSup_le fun Q ↦ by
                simp [show x ∉ cs Q.1 from fun hq ↦ hxR (Cube.subset_of_mem_dyadicDecomp Q.2.1 hq)])
                bot_le
            rw [Set.indicator_of_notMem hxR, hsup, ENNReal.zero_rpow_of_pos hp0]
    _ = volume (cs R) := by
        rw [lintegral_indicator R.measurableSet, lintegral_one, Measure.restrict_apply_univ]

/-- Converse implication from `PorousCondIII E p C` to `PorousCondII E (C ^ p)` at any fixed
exponent $p \in [1, \infty)$. -/
theorem porousCondII_of_porousCondIII {E : Set (EuclideanSpace ℝ (Fin d))} {p C : ℝ}
    (hIII : PorousCondIII E p C) : PorousCondII E (C ^ p) := by
  obtain ⟨⟨e, he⟩, hp, h⟩ := hIII
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC1 : 1 ≤ C := by
    let R₀ : Cube d := { origin := fun i ↦ e i, side := 1, side_pos := zero_lt_one }
    let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
    have heR₀ : e ∈ cs R₀ := fun _ ↦ ⟨le_rfl, by linarith⟩
    have hR₀_hit : R₀ ∈ R₀.dyadicHit E := ⟨R₀.self_mem_dyadicDecomp, e, heR₀, he⟩
    have hbound := h R₀ (fun _ ↦ 1)
    classical
    have _ : Countable (R₀.dyadicHit E) := (R₀.countable_dyadicHit E).to_subtype
    have hL_ge : (volume (cs R₀)) ^ (1 / p) ≤
        eLpNorm (fun x ↦ (∑' Q : R₀.dyadicHit E,
          Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞) ^ p) x) ^ (1 / p))
          (ENNReal.ofReal p) volume := by
      have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (∑' Q : R₀.dyadicHit E,
          Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞) ^ p) x) ^ (1 / p)) :=
        (Measurable.tsum fun Q ↦
          Measurable.indicator measurable_const Q.1.measurableSet).pow_const _
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 hp_top hm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      simp_rw [eNorm_eq_self]
      refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp0.le)
      calc volume (cs R₀)
        _ = ∫⁻ _ in cs R₀, (1 : ℝ≥0∞) ∂volume := by rw [setLIntegral_const, one_mul]
        _ ≤ ∫⁻ x in cs R₀, ((∑' Q : R₀.dyadicHit E,
              Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞) ^ p) x) ^ (1 / p)) ^ p ∂volume :=
            setLIntegral_mono_ae' R₀.measurableSet (.of_forall fun x hxR ↦ by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
                ENNReal.one_rpow]
              exact (Set.indicator_of_mem hxR (fun _ ↦ (1 : ℝ≥0∞))).symm.trans_le
                (le_tsum (fun Q : R₀.dyadicHit E ↦
                  Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞)) x) ⟨R₀, hR₀_hit⟩))
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hS_le := eLpNorm_iSup_indicator_one_le R₀ E hp0
    have hvol1 : volume (cs R₀) = 1 := by
      dsimp only [cs]; rw [Cube.volume_eq]; change ENNReal.ofReal ((1 : ℝ) ^ d) = 1; simp
    have hfin : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      have h1 := hL_ge.trans (hbound.trans (mul_le_mul_right hS_le _))
      rwa [hvol1, ENNReal.one_rpow, mul_one] at h1
    exact ENNReal.one_le_ofReal.mp hfin
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨⟨e, he⟩, fun R ↦ ?_⟩
  classical
  have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  have hbound := h R (fun _ ↦ 1)
  have hL_eq : eLpNorm (fun x ↦ (∑' Q : R.dyadicHit E,
      Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞) ^ p) x) ^ (1 / p))
      (ENNReal.ofReal p) volume =
      (∑' Q : R.dyadicHit E, ENNReal.ofReal Q.1.vol) ^ (1 / p) := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (∑' Q : R.dyadicHit E,
        Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞) ^ p) x) ^ (1 / p)) :=
      (Measurable.tsum fun Q ↦
        Measurable.indicator measurable_const Q.1.measurableSet).pow_const _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 hp_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    simp_rw [eNorm_eq_self]
    congr 1
    have hpow : ∀ x, ((∑' Q : R.dyadicHit E,
        Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞) ^ p) x) ^ (1 / p)) ^ p =
        ∑' Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.one_rpow]
    simp_rw [hpow]
    rw [lintegral_tsum fun Q ↦
      (Measurable.indicator measurable_const Q.1.measurableSet).aemeasurable]
    exact tsum_congr fun Q ↦ by
      dsimp only [cs]
      rw [lintegral_indicator Q.1.measurableSet, lintegral_one, Measure.restrict_apply_univ,
        Cube.volume_eq]
  have hS_le : eLpNorm (fun x ↦ ⨆ Q : R.dyadicHit E,
        Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞)) x) (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal R.vol) ^ (1 / p) := by
    simpa only [Cube.volume_eq] using eLpNorm_iSup_indicator_one_le R E hp0
  have htsum_enn : ∑' Q : R.dyadicHit E, ENNReal.ofReal Q.1.vol ≤
      ENNReal.ofReal (C ^ p * R.vol) := by
    have hpow := ENNReal.rpow_le_rpow
      (hL_eq.symm.trans_le (hbound.trans (mul_le_mul_right hS_le _))) hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos hC0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hC0.le p)] at hpow
    exact hpow
  have hsum_real : Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) :=
    (summable_iff_tsum_ofReal_ne_top fun Q ↦ Q.1.vol_pos.le).mpr
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_enn)
  refine ⟨hsum_real, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun Q ↦ Q.1.vol_pos.le) hsum_real] at htsum_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hC0.le p)
    R.vol_pos.le)).mp htsum_enn

/-- Equivalence between `PorousCondII` and `PorousCondIII` at any fixed exponent $p \ge 1$. -/
theorem porousCondII_iff_porousCondIII {E : Set (EuclideanSpace ℝ (Fin d))} {p : ℝ}
    (hp : 1 ≤ p) :
    (∃ C : ℝ, PorousCondII E C) ↔ (∃ C : ℝ, PorousCondIII E p C) :=
  ⟨fun ⟨C, hII⟩ ↦ ⟨C ^ (1 / p), carleson_lp_of_porousCondII hII hp⟩,
   fun ⟨C, hIII⟩ ↦ ⟨C ^ p, porousCondII_of_porousCondIII hIII⟩⟩

/-- Characterization of uniform porosity via `PorousCondIII` at any fixed exponent $p \ge 1$. -/
theorem isUniformlyPorous_iff_porousCondIII_of_le {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) {p : ℝ} (hp : 1 ≤ p) :
    Metric.IsUniformlyPorous E ↔ ∃ C : ℝ, PorousCondIII E p C :=
  (isUniformlyPorous_iff_porousCondII hE).trans (porousCondII_iff_porousCondIII hp)

/-- Characterization of uniform porosity via `PorousCondIII` across all $1 \le p < \infty$. -/
theorem isUniformlyPorous_iff_porousCondIII {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) :
    Metric.IsUniformlyPorous E ↔ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, PorousCondIII E p C :=
  ⟨fun hpor _ hp ↦ (isUniformlyPorous_iff_porousCondIII_of_le hE hp).mp hpor,
   fun h ↦ (isUniformlyPorous_iff_porousCondIII_of_le hE le_rfl).mpr (h 1 le_rfl)⟩

/-- Combined equivalence of uniform porosity on a nonempty set $E \subset \mathbb{R}^d$ with
Dyn'kin's inequality (`PorousCondI`), the Borichev–Nicolau–Thomas Carleson measure property
(`PorousCondII`), and the $L^p$ Carleson embedding inequality (`PorousCondIII`). -/
theorem isUniformlyPorous_dyadic_equiv {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E.Nonempty) :
    (Metric.IsUniformlyPorous E ↔ ∃ C : ℝ, PorousCondI E C) ∧
    (Metric.IsUniformlyPorous E ↔ ∃ C : ℝ, PorousCondII E C) ∧
    (Metric.IsUniformlyPorous E ↔ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, PorousCondIII E p C) :=
  ⟨isUniformlyPorous_iff_porousCondI hE,
   isUniformlyPorous_iff_porousCondII hE,
   isUniformlyPorous_iff_porousCondIII hE⟩

end DyadicPorosityEquiv

/-! ### Corollary 8 (`cor4`): Mixed-Norm Dyadic Carleson Embedding -/

section MixedNormCarleson

variable {d : ℕ} [NeZero d]

/-- The mixed sequence norm $(\sum_{Q \in \mathcal{D}(R, E)} a_Q^q \chi_Q)^{1/q}$ for
$1 \le q < \infty$, and $\sup_{Q \in \mathcal{D}(R, E)} a_Q \chi_Q$ for $q = \infty$. -/
noncomputable def dyadicSeqNorm (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : Cube d → ℝ≥0∞) (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  if q = ⊤ then
    ⨆ Q : R.dyadicHit E, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x
  else
    (∑' Q : R.dyadicHit E,
      Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1 ^ q.toReal) x) ^
        (1 / q.toReal)

lemma dyadicSeqNorm_def (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : Cube d → ℝ≥0∞) (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicSeqNorm R E a q x =
      if q = ⊤ then
        ⨆ Q : R.dyadicHit E, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x
      else
        (∑' Q : R.dyadicHit E,
          Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1 ^ q.toReal) x) ^
            (1 / q.toReal) :=
  rfl

@[simp]
lemma dyadicSeqNorm_top (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : Cube d → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicSeqNorm R E a ⊤ x =
      ⨆ Q : R.dyadicHit E,
        Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x := by
  simp [dyadicSeqNorm]

lemma dyadicSeqNorm_of_ne_top (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : Cube d → ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ ⊤) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicSeqNorm R E a q x =
      (∑' Q : R.dyadicHit E,
        Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1 ^ q.toReal) x) ^
          (1 / q.toReal) := by
  simp [dyadicSeqNorm, hq]

private lemma ball_covering_volume_eq (Q : Cube d) :
    volume (Metric.ball Q.center (√(d : ℝ) * Q.side)) =
      (ENNReal.ofReal (√(d : ℝ) ^ d) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        volume (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hr_pos : 0 < √(d : ℝ) * Q.side := mul_pos hd_pos Q.side_pos
  rw [Measure.addHaar_ball_of_pos volume Q.center hr_pos, finrank_euclideanSpace_fin, mul_pow,
    ENNReal.ofReal_mul (pow_nonneg hd_pos.le d), Cube.volume_eq]
  change (ENNReal.ofReal (√(d : ℝ) ^ d) * ENNReal.ofReal Q.vol) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = _
  ring

private lemma setLAverage_cube_le_maximal (ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (Q : Cube d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Q : Set (EuclideanSpace ℝ (Fin d)))) :
    ⨍⁻ z in (Q : Set (EuclideanSpace ℝ (Fin d))), ψ z ∂volume ≤
      (ENNReal.ofReal (√(d : ℝ) ^ d) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (2 : ℝ≥0∞) ^ d) *
        TauCeti.maximalFunction volume ψ x := by
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hr_pos : 0 < √(d : ℝ) * Q.side := mul_pos hd_pos Q.side_pos
  have hQ_sub : (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.ball Q.center (√(d : ℝ) * Q.side) := fun z hz ↦
    Metric.mem_ball.mpr (Q.dist_lt_of_mem hz Q.center_mem)
  have hx_ball : x ∈ Metric.ball Q.center (√(d : ℝ) * Q.side) := hQ_sub hx
  have hQ_pos : volume (Q : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    rw [Q.volume_eq]; exact (ENNReal.ofReal_pos.mpr Q.vol_pos).ne'
  let C_ball : ℝ≥0∞ :=
    ENNReal.ofReal (√(d : ℝ) ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have havg_ball : ⨍⁻ z in (Q : Set (EuclideanSpace ℝ (Fin d))), ψ z ∂volume ≤
      C_ball * TauCeti.uncenteredMaximalFunction volume ψ x := by
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl hQ_pos) (.inl Q.volume_ne_top)]
    calc ∫⁻ z in (Q : Set (EuclideanSpace ℝ (Fin d))), ψ z ∂volume
      _ ≤ ∫⁻ z in Metric.ball Q.center (√(d : ℝ) * Q.side), ψ z ∂volume :=
          lintegral_mono_set hQ_sub
      _ = (⨍⁻ z in Metric.ball Q.center (√(d : ℝ) * Q.side), ‖ψ z‖ₑ ∂volume) *
            volume (Metric.ball Q.center (√(d : ℝ) * Q.side)) := by
          simp_rw [eNorm_eq_self, setLAverage_eq]
          exact (ENNReal.div_mul_cancel
            (Metric.measure_ball_pos volume Q.center hr_pos).ne'
            measure_ball_lt_top.ne).symm
      _ ≤ TauCeti.uncenteredMaximalFunction volume ψ x *
            (C_ball * volume (Q : Set (EuclideanSpace ℝ (Fin d)))) := by
          rw [ball_covering_volume_eq]
          exact mul_le_mul_left
            (TauCeti.setLAverage_le_uncenteredMaximalFunction volume ψ hx_ball) _
      _ = C_ball * TauCeti.uncenteredMaximalFunction volume ψ x *
            volume (Q : Set (EuclideanSpace ℝ (Fin d))) := by ring
  have hunc := TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction volume ψ x
  rw [finrank_euclideanSpace_fin] at hunc
  calc ⨍⁻ z in (Q : Set (EuclideanSpace ℝ (Fin d))), ψ z ∂volume
    _ ≤ C_ball * TauCeti.uncenteredMaximalFunction volume ψ x := havg_ball
    _ ≤ C_ball * ((2 : ℝ≥0∞) ^ d * TauCeti.maximalFunction volume ψ x) :=
        mul_le_mul_right hunc _
    _ = (C_ball * (2 : ℝ≥0∞) ^ d) * TauCeti.maximalFunction volume ψ x := by ring

private lemma carleson_mixedNorm_top_finite {E : Set (EuclideanSpace ℝ (Fin d))} {C_II : ℝ}
    (hII : PorousCondII E C_II) {p : ℝ} (hp : 1 < p) (R : Cube d) (a : Cube d → ℝ≥0∞)
    (s : Finset (R.dyadicHit E)) :
    let p' := p.conjExponent
    let K₁ : ℝ≥0∞ :=
      ENNReal.ofReal (√(d : ℝ) ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (2 : ℝ≥0∞) ^ d
    let K₂ : ℝ≥0∞ := max 1 (TauCeti.maximalFunctionConst d p')
    eLpNorm (fun x ↦ ∑ Q ∈ s,
        Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x)
        (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal C_II * K₁ * K₂ ^ (1 / p')) *
        eLpNorm (dyadicSeqNorm R E a ⊤) (ENNReal.ofReal p) volume := by
  classical
  intro p' K₁ K₂
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_conj : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp
  have hp' : 1 < p' := hp_conj.symm.lt
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'
  have hC1 : 1 ≤ C_II := porousCondII_one_le_const hII
  have hC0 : 0 < C_II := zero_lt_one.trans_le hC1
  have hK₁_pos : 0 < K₁ := by
    dsimp [K₁]
    have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos
    exact ENNReal.mul_pos
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos (Real.sqrt_pos.mpr
        (Nat.cast_pos.mpr (NeZero.pos d))) d)).ne' hball_pos.ne').ne'
      (ENNReal.pow_pos (by norm_num) d).ne'
  have hK₂_pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK₂_ne_top : K₂ ≠ ⊤ :=
    max_ne_top ENNReal.one_ne_top (by apply TauCeti.maximalFunctionConst_ne_top)
  have hC_pos : 0 < ENNReal.ofReal C_II * K₁ * K₂ ^ (1 / p') :=
    ENNReal.mul_pos
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC0).ne' hK₁_pos.ne').ne'
      (ENNReal.rpow_pos hK₂_pos hK₂_ne_top).ne'
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  let F_s : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ∑ Q ∈ s, Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x
  let S : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := dyadicSeqNorm R E a ⊤
  have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
  have hFm : Measurable F_s :=
    Finset.measurable_sum s fun Q _ ↦ Measurable.indicator measurable_const Q.1.measurableSet
  have hSm : Measurable S := by
    dsimp [S]
    rw [show dyadicSeqNorm R E a ⊤ = fun x ↦ ⨆ Q : R.dyadicHit E,
        Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x from
      funext fun x ↦ dyadicSeqNorm_top R E a x]
    exact Measurable.iSup fun Q ↦ Measurable.indicator measurable_const Q.1.measurableSet
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 hp_top hFm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 hp_top hSm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  simp_rw [eNorm_eq_self]
  set A : ℝ≥0∞ := ∫⁻ x, F_s x ^ p ∂volume
  by_cases hA0 : A = 0
  · rw [hA0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]
    exact bot_le
  by_cases hA_top : A = ⊤
  · have hex_top : ∃ Q₀ ∈ s, a Q₀.1 = ⊤ := by
      by_contra hnot
      push Not at hnot
      let M : ℝ≥0∞ := ∑ Q ∈ s, a Q.1
      have hM_top : M ≠ ⊤ := ENNReal.sum_ne_top.mpr fun Q hQ ↦ hnot Q hQ
      have hA_le : A ≤ M ^ p * volume (cs R) := by
        calc A = ∫⁻ x in cs R, F_s x ^ p ∂volume := by
                rw [← lintegral_indicator R.measurableSet]
                refine lintegral_congr fun x ↦ ?_
                by_cases hxR : x ∈ cs R
                · rw [Set.indicator_of_mem hxR]
                · have hF0 : F_s x = 0 := Finset.sum_eq_zero fun Q _ ↦ Set.indicator_of_notMem
                    (fun hq ↦ hxR (Cube.subset_of_mem_dyadicDecomp Q.2.1 hq)) _
                  rw [Set.indicator_of_notMem hxR, hF0, ENNReal.zero_rpow_of_pos hp0]
          _ ≤ ∫⁻ _ in cs R, M ^ p ∂volume := setLIntegral_mono_ae' R.measurableSet
              (.of_forall fun x _ ↦ ENNReal.rpow_le_rpow
                (Finset.sum_le_sum fun Q _ ↦ Set.indicator_le_self _ _ _) hp0.le)
          _ = M ^ p * volume (cs R) := by rw [setLIntegral_const]
      exact absurd hA_top (lt_of_le_of_lt hA_le (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp0.le hM_top) R.volume_ne_top.lt_top)).ne
    obtain ⟨Q₀, hQ₀s, hQ₀_top⟩ := hex_top
    have hB_top : ∫⁻ x, S x ^ p ∂volume = ⊤ := by
      rw [← top_le_iff]
      calc (⊤ : ℝ≥0∞) = ∫⁻ _ in cs Q₀.1, (⊤ : ℝ≥0∞) ∂volume := by
            rw [setLIntegral_const, ENNReal.top_mul (by
              rw [Q₀.1.volume_eq]; exact (ENNReal.ofReal_pos.mpr Q₀.1.vol_pos).ne')]
        _ ≤ ∫⁻ x in cs Q₀.1, S x ^ p ∂volume := setLIntegral_mono_ae' Q₀.1.measurableSet
            (.of_forall fun x hxQ₀ ↦ by
              have hS_top : S x = ⊤ := top_le_iff.mp (by
                dsimp [S]; rw [dyadicSeqNorm_top]
                calc (⊤ : ℝ≥0∞) = Set.indicator (cs Q₀.1) (fun _ ↦ a Q₀.1) x := by
                      rw [Set.indicator_of_mem hxQ₀, hQ₀_top]
                  _ ≤ _ := le_iSup (fun Q : R.dyadicHit E ↦
                      Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x) Q₀)
              rw [hS_top, ENNReal.top_rpow_of_pos hp0])
        _ ≤ ∫⁻ x, S x ^ p ∂volume := setLIntegral_le_lintegral _ _
    rw [hB_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0), ENNReal.mul_top hC_pos.ne']
    exact le_top
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ F_s x ^ (p - 1)
  have hψm : Measurable ψ := hFm.pow_const _
  have hFp_eq : ∀ x, F_s x ^ p = F_s x * ψ x := fun x ↦ by
    dsimp [ψ]
    conv_rhs => lhs; rw [← ENNReal.rpow_one (F_s x)]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hp.le),
      add_sub_cancel]
  let b : Cube d → ℝ≥0∞ := fun Q ↦ a Q * ⨍⁻ z in (Q : Set (EuclideanSpace ℝ (Fin d))), ψ z ∂volume
  have hA_le_carleson : A ≤ ∑' Q : R.dyadicHit E,
      (b Q.1) * volume (cs Q.1) := by
    calc A = ∫⁻ x, (∑ Q ∈ s, Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x) * ψ x ∂volume :=
          lintegral_congr hFp_eq
      _ = ∑ Q ∈ s, ∫⁻ x, Set.indicator (cs Q.1) (fun y ↦ a Q.1 * ψ y) x ∂volume := by
          have h_ind : ∀ x, (∑ Q ∈ s, Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x) * ψ x =
              ∑ Q ∈ s, Set.indicator (cs Q.1) (fun y ↦ a Q.1 * ψ y) x := fun x ↦ by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun Q _ ↦ ?_
            by_cases hx : x ∈ cs Q.1 <;> simp [hx]
          simp_rw [h_ind]
          exact lintegral_finsetSum s fun Q _ ↦
            Measurable.indicator (measurable_const.mul hψm) Q.1.measurableSet
      _ = ∑ Q ∈ s, b Q.1 * volume (cs Q.1) := Finset.sum_congr rfl fun Q _ ↦ by
          dsimp only [cs, b]
          rw [lintegral_indicator Q.1.measurableSet, lintegral_const_mul _ hψm,
            setLAverage_eq, mul_assoc, ENNReal.div_mul_cancel (by
              rw [Q.1.volume_eq]; exact (ENNReal.ofReal_pos.mpr Q.1.vol_pos).ne')
              Q.1.volume_ne_top]
      _ ≤ ∑' Q : R.dyadicHit E, b Q.1 * volume (cs Q.1) := sum_le_tsum s
  have hcarleson := carleson_ennreal_of_porousCondII hII R b
  have hlhs_c : ∫⁻ x in cs R,
      (∑' Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ b Q.1) x) ∂volume =
      ∑' Q : R.dyadicHit E, b Q.1 * volume (cs Q.1) := by
    rw [lintegral_tsum fun Q ↦
      (Measurable.indicator measurable_const Q.1.measurableSet).aemeasurable]
    exact tsum_congr fun Q ↦ by
      rw [setLIntegral_indicator Q.1.measurableSet, lintegral_const,
        Measure.restrict_apply_univ, inter_eq_left.mpr (Cube.subset_of_mem_dyadicDecomp Q.2.1)]
  rw [hlhs_c] at hcarleson
  have hsup_le : ∀ x, (⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ b Q.1) x) ≤
      K₁ * (S x * TauCeti.maximalFunction volume ψ x) := fun x ↦
    iSup_le fun Q ↦ by
      by_cases hx : x ∈ cs Q.1
      · rw [Set.indicator_of_mem hx]
        have ha_le : a Q.1 ≤ S x := by
          dsimp [S]; rw [dyadicSeqNorm_top]
          exact (Set.indicator_of_mem hx (fun _ ↦ a Q.1)).symm.trans_le
            (le_iSup (fun Q' : R.dyadicHit E ↦ Set.indicator (cs Q'.1) (fun _ ↦ a Q'.1) x) Q)
        have havg_le : ⨍⁻ z in cs Q.1, ψ z ∂volume ≤
            K₁ * TauCeti.maximalFunction volume ψ x :=
          setLAverage_cube_le_maximal ψ Q.1 hx
        calc a Q.1 * ⨍⁻ z in cs Q.1, ψ z ∂volume
          _ ≤ S x * (K₁ * TauCeti.maximalFunction volume ψ x) := mul_le_mul' ha_le havg_le
          _ = K₁ * (S x * TauCeti.maximalFunction volume ψ x) := by ring
      · simp [hx]
  have hmax_meas : Measurable (TauCeti.maximalFunction volume ψ) :=
    TauCeti.measurable_maximalFunction volume ψ
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp_conj hSm.aemeasurable
    hmax_meas.aemeasurable
  have hmax_lp : ∫⁻ x, TauCeti.maximalFunction volume ψ x ^ p' ∂volume ≤ K₂ * A := by
    have hτ := TauCeti.lintegral_rpow_maximalFunction_le volume (f := ψ)
      (by simpa [eNorm_eq_self] using hψm.aemeasurable) hp'
    rw [finrank_euclideanSpace_fin] at hτ
    simp_rw [eNorm_eq_self] at hτ
    refine hτ.trans ?_
    refine mul_le_mul' (le_max_right _ _) (le_of_eq ?_)
    dsimp [A]
    refine lintegral_congr fun x ↦ ?_
    dsimp [ψ]
    rw [← ENNReal.rpow_mul, show (p - 1) * p' = p by
      have hinv := hp_conj.symm.inv_add_inv_eq_one
      field_simp [hp0.ne', hp'_pos.ne'] at hinv ⊢
      linarith]
  have hmax_rpow : (∫⁻ x, TauCeti.maximalFunction volume ψ x ^ p' ∂volume) ^ (1 / p') ≤
      K₂ ^ (1 / p') * A ^ (1 / p') := by
    calc (∫⁻ x, TauCeti.maximalFunction volume ψ x ^ p' ∂volume) ^ (1 / p')
      _ ≤ (K₂ * A) ^ (1 / p') := ENNReal.rpow_le_rpow hmax_lp (one_div_nonneg.mpr hp'_pos.le)
      _ = K₂ ^ (1 / p') * A ^ (1 / p') :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp'_pos.le)
  have hcomb : A ^ (1 / p) * A ^ (1 / p') ≤
      ((ENNReal.ofReal C_II * K₁ * K₂ ^ (1 / p')) * (∫⁻ x, S x ^ p ∂volume) ^ (1 / p)) *
        A ^ (1 / p') := by
    calc A ^ (1 / p) * A ^ (1 / p')
      _ = A ^ (1 / p + 1 / p') :=
          (ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)
            (one_div_nonneg.mpr hp'_pos.le)).symm
      _ = A := by rw [one_div, one_div, hp_conj.inv_add_inv_eq_one, ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal C_II * ∫⁻ x in cs R,
            (⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ b Q.1) x) ∂volume :=
          hA_le_carleson.trans hcarleson
      _ ≤ ENNReal.ofReal C_II *
            ∫⁻ x, K₁ * (S x * TauCeti.maximalFunction volume ψ x) ∂volume :=
          mul_le_mul_right ((setLIntegral_mono_ae' R.measurableSet (.of_forall fun x _ ↦
            hsup_le x)).trans (setLIntegral_le_lintegral _ _)) _
      _ = ENNReal.ofReal C_II * K₁ *
            ∫⁻ x, S x * TauCeti.maximalFunction volume ψ x ∂volume := by
          rw [show ∫⁻ x, K₁ * (S x * TauCeti.maximalFunction volume ψ x) ∂volume =
              K₁ * ∫⁻ x, S x * TauCeti.maximalFunction volume ψ x ∂volume from
            lintegral_const_mul K₁ (hSm.mul hmax_meas)]
          dsimp [K₁]; ring
      _ ≤ ENNReal.ofReal C_II * K₁ *
            ((∫⁻ x, S x ^ p ∂volume) ^ (1 / p) *
              (∫⁻ x, TauCeti.maximalFunction volume ψ x ^ p' ∂volume) ^ (1 / p')) :=
          mul_le_mul_right hholder _
      _ ≤ ENNReal.ofReal C_II * K₁ *
            ((∫⁻ x, S x ^ p ∂volume) ^ (1 / p) * (K₂ ^ (1 / p') * A ^ (1 / p'))) :=
          mul_le_mul_right (mul_le_mul_right hmax_rpow _) _
      _ = ((ENNReal.ofReal C_II * K₁ * K₂ ^ (1 / p')) * (∫⁻ x, S x ^ p ∂volume) ^ (1 / p)) *
            A ^ (1 / p') := by ring
  have hAp_ne0 : A ^ (1 / p') ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hA_top).ne'
  have hAp_top : A ^ (1 / p') ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp'_pos.le)
    hA_top).ne
  exact (ENNReal.mul_le_mul_iff_left hAp_ne0 hAp_top).mp hcomb

/-- Mixed-norm dyadic Carleson embedding in the $q = \infty$ case: for a nonempty uniformly porous
set $E \subset \mathbb{R}^d$ and $1 \le p < \infty$, there exists $C > 0$ depending only on $d$,
$p$, and $E$ such that $\|\sum_{Q \in \mathcal{D}(R, E)} a_Q \chi_Q\|_p \le
C \|\sup_{Q \in \mathcal{D}(R, E)} a_Q \chi_Q\|_p$ for every cube $R$ and every sequence
$a : \mathrm{Cube}\, d \to [0, \infty]$. -/
theorem carleson_mixedNorm_top {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) (hpor : Metric.IsUniformlyPorous E) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : Cube d) (a : Cube d → ℝ≥0∞),
      eLpNorm
          (fun x ↦ ∑' Q : R.dyadicHit E,
            Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (dyadicSeqNorm R E a ⊤) (ENNReal.ofReal p) volume := by
  obtain ⟨C_II, hII⟩ := (isUniformlyPorous_iff_porousCondII hE).mp hpor
  have hC1 : 1 ≤ C_II := porousCondII_one_le_const hII
  have hC0 : 0 < C_II := zero_lt_one.trans_le hC1
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · refine ⟨C_II, hC0, fun R a ↦ ?_⟩
    classical
    have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
    let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
    let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x ↦ ∑' Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x
    let S : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x ↦ ⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x
    have hFm : Measurable F :=
      Measurable.tsum fun Q ↦ Measurable.indicator measurable_const Q.1.measurableSet
    have hSm : Measurable S :=
      Measurable.iSup fun Q ↦ Measurable.indicator measurable_const Q.1.measurableSet
    rw [show dyadicSeqNorm R E a ⊤ = S from funext fun x ↦ dyadicSeqNorm_top R E a x]
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hFm.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hSm.aestronglyMeasurable]
    simp_rw [eNorm_eq_self]
    have hlhs : ∫⁻ x, F x ∂volume = ∫⁻ x in cs R, F x ∂volume := by
      rw [← lintegral_indicator R.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxR : x ∈ cs R
      · rw [Set.indicator_of_mem hxR]
      · have h0 : F x = 0 := (tsum_congr fun Q ↦ Set.indicator_of_notMem
          (fun hxQ ↦ hxR (Cube.subset_of_mem_dyadicDecomp Q.2.1 hxQ)) _).trans tsum_zero
        rw [Set.indicator_of_notMem hxR, h0]
    have hrhs : ∫⁻ x in cs R, S x ∂volume ≤ ∫⁻ x, S x ∂volume := setLIntegral_le_lintegral _ _
    have hcar := carleson_ennreal_of_porousCondII hII R a
    exact hlhs.trans_le (hcar.trans (mul_le_mul_right hrhs _))
  · let p' := p.conjExponent
    let K₁ : ℝ≥0∞ :=
      ENNReal.ofReal (√(d : ℝ) ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (2 : ℝ≥0∞) ^ d
    let K₂ : ℝ≥0∞ := max 1 (TauCeti.maximalFunctionConst d p')
    let C_enn : ℝ≥0∞ := ENNReal.ofReal C_II * K₁ * K₂ ^ (1 / p')
    have hp_conj : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp_gt
    have hp' : 1 < p' := hp_conj.symm.lt
    have hp'_pos : 0 < p' := zero_lt_one.trans hp'
    have hK₁_ne_top : K₁ ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
      (ENNReal.pow_ne_top (by norm_num))
    have hK₂_ne_top : K₂ ≠ ⊤ :=
      max_ne_top ENNReal.one_ne_top (by apply TauCeti.maximalFunctionConst_ne_top)
    have hC_ne_top : C_enn ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₁_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp'_pos.le) hK₂_ne_top)
    have hK₁_pos : 0 < K₁ := ENNReal.mul_pos
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos (Real.sqrt_pos.mpr
        (Nat.cast_pos.mpr (NeZero.pos d))) d)).ne'
        (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne').ne'
      (ENNReal.pow_pos (by norm_num) d).ne'
    have hK₂_pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hC_pos : 0 < C_enn := ENNReal.mul_pos
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC0).ne' hK₁_pos.ne').ne'
      (ENNReal.rpow_pos hK₂_pos hK₂_ne_top).ne'
    refine ⟨C_enn.toReal, ENNReal.toReal_pos hC_pos.ne' hC_ne_top, fun R a ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hC_ne_top]
    classical
    have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
    have _ : Encodable (R.dyadicHit E) := Encodable.ofCountable (R.dyadicHit E)
    let sSeq (n : ℕ) : Finset (R.dyadicHit E) :=
      (Finset.range n).biUnion fun k ↦ (Encodable.decode (α := R.dyadicHit E) k).toFinset
    have hs_mono : Monotone sSeq := fun m n hmn ↦
      Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hmn)
    let fSeq (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
      ∑ Q ∈ sSeq n, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x
    have hf_meas : ∀ n, AEMeasurable (fSeq n) volume := fun n ↦
      (Finset.measurable_sum (sSeq n) fun Q _ ↦
        Measurable.indicator measurable_const Q.1.measurableSet).aemeasurable
    have hf_mono : ∀ᵐ x ∂volume, Monotone fun n ↦ fSeq n x :=
      .of_forall fun x m n hmn ↦ Finset.sum_le_sum_of_subset (hs_mono hmn)
    have hf_sup : (fun x ↦ ⨆ n, fSeq n x) = fun x ↦ ∑' Q : R.dyadicHit E,
        Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x := by
      ext x
      refine le_antisymm (iSup_le fun n ↦ sum_le_tsum (sSeq n)) ?_
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun u ↦ ?_
      let N : ℕ := u.sup (fun Q ↦ Encodable.encode Q + 1)
      have hu_sub : u ⊆ sSeq N := fun Q hQ ↦ Finset.mem_biUnion.mpr
        ⟨Encodable.encode Q, Finset.mem_range.mpr (Nat.lt_of_succ_le
          (Finset.le_sup (f := fun Q ↦ Encodable.encode Q + 1) hQ)), by simp⟩
      exact (Finset.sum_le_sum_of_subset hu_sub).trans
        (le_iSup (fun n ↦ fSeq n x) N)
    rw [← hf_sup, MeasureTheory.eLpNorm_iSup_eq_iSup_eLpNorm hf_meas hf_mono]
    exact iSup_le fun n ↦ carleson_mixedNorm_top_finite hII hp_gt R a (sSeq n)

/-- Unified mixed-norm dyadic Carleson embedding ($1 \le q \le \infty$): for a nonempty uniformly
porous set $E \subset \mathbb{R}^d$ and $1 \le p < \infty$, there exists $C > 0$ depending only
on $d$, $p$, and $E$ (independent of $q \in [1, \infty]$, $R$, and $a$) such that
$\|\sum_{Q \in \mathcal{D}(R, E)} a_Q \chi_Q\|_p \le
C \|(\sum_{Q \in \mathcal{D}(R, E)} a_Q^q \chi_Q)^{1/q}\|_p$. -/
theorem carleson_mixedNorm {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) (hpor : Metric.IsUniformlyPorous E) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (R : Cube d) (a : Cube d → ℝ≥0∞),
      eLpNorm
          (fun x ↦ ∑' Q : R.dyadicHit E,
            Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (dyadicSeqNorm R E a q) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC_pos, htop⟩ := carleson_mixedNorm_top hE hpor hp
  refine ⟨C, hC_pos, fun q hq1 R a ↦ ?_⟩
  by_cases hq_top : q = ⊤
  · subst hq_top; exact htop R a
  · have hq_real : 1 ≤ q.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq_top).mpr hq1
    have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq_real
    have hpt : ∀ x, dyadicSeqNorm R E a ⊤ x ≤ dyadicSeqNorm R E a q x := fun x ↦ by
      rw [dyadicSeqNorm_top, dyadicSeqNorm_of_ne_top R E a hq_top]
      refine iSup_le fun Q ↦ ?_
      by_cases hx : x ∈ (Q.1 : Set (EuclideanSpace ℝ (Fin d)))
      · rw [Set.indicator_of_mem hx]
        calc a Q.1 = (a Q.1 ^ q.toReal) ^ (1 / q.toReal) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
          _ ≤ _ := ENNReal.rpow_le_rpow
              ((Set.indicator_of_mem hx (fun _ ↦ a Q.1 ^ q.toReal)).symm.trans_le
                (le_tsum (fun Q' : R.dyadicHit E ↦
                  Set.indicator (Q'.1 : Set _) (fun _ ↦ a Q'.1 ^ q.toReal) x) Q))
              (one_div_nonneg.mpr hq_pos.le)
      · simp [hx]
    have hSm : Measurable (dyadicSeqNorm R E a ⊤) := by
      rw [show dyadicSeqNorm R E a ⊤ = fun x ↦ ⨆ Q : R.dyadicHit E,
          Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x from
        funext fun x ↦ dyadicSeqNorm_top R E a x]
      classical
      have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
      exact Measurable.iSup fun Q ↦ Measurable.indicator measurable_const Q.1.measurableSet
    have hmono : eLpNorm (dyadicSeqNorm R E a ⊤) (ENNReal.ofReal p) volume ≤
        eLpNorm (dyadicSeqNorm R E a q) (ENNReal.ofReal p) volume :=
      eLpNorm_mono_eNorm hSm.aestronglyMeasurable fun x ↦ by simp_rw [eNorm_eq_self]; exact hpt x
    exact (htop R a).trans (mul_le_mul_right hmono _)

/-- Mixed-norm dyadic Carleson embedding for finite $1 \le q < \infty$, inheriting the constant $C$
from `carleson_mixedNorm_top`. -/
theorem carleson_mixedNorm_lt_top {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) (hpor : Metric.IsUniformlyPorous E) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ≥0∞), 1 ≤ q → q ≠ ⊤ → ∀ (R : Cube d) (a : Cube d → ℝ≥0∞),
      eLpNorm
          (fun x ↦ ∑' Q : R.dyadicHit E,
            Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (dyadicSeqNorm R E a q) (ENNReal.ofReal p) volume :=
  let ⟨C, hC_pos, h⟩ := carleson_mixedNorm hE hpor hp
  ⟨C, hC_pos, fun q hq1 _ R a ↦ h q hq1 R a⟩

end MixedNormCarleson

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

variable (d : ℕ) [NeZero d]

/-- Concrete intended-domain non-vacuity check in every positive dimension $d \ge 1$: the singleton
$\{0\} \subset \mathbb{R}^d$ simultaneously satisfies `IsWeaklyPorous`, `MemBLOLogInvDist`,
`WeakPorosityCondI`–`WeakPorosityCondIII`, `Metric.IsUniformlyPorous`,
`PorousCondI`–`PorousCondIII`, and the mixed-norm dyadic Carleson embedding conclusion. -/
theorem singleton_zero_witness :
    let E : Set (EuclideanSpace ℝ (Fin d)) := {0}
    IsWeaklyPorous E ∧
    MemBLOLogInvDist E ∧
    (∃ C : ℝ, WeakPorosityCondI E C ∧ WeakPorosityCondII E C ∧ WeakPorosityCondIII E C) ∧
    Metric.IsUniformlyPorous E ∧
    (∃ C : ℝ, PorousCondI E C ∧ PorousCondII E C ∧ PorousCondIII E 2 (C ^ (1 / 2 : ℝ))) ∧
    (∃ C > 0, ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (R : Cube d) (a : Cube d → ℝ≥0∞),
      eLpNorm
          (fun x ↦ ∑' Q : R.dyadicHit E,
            Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x)
          (ENNReal.ofReal 2) volume ≤
        ENNReal.ofReal C * eLpNorm (dyadicSeqNorm R E a q) (ENNReal.ofReal 2) volume) := by
  let E : Set (EuclideanSpace ℝ (Fin d)) := {0}
  have hE : E.Nonempty := ⟨0, rfl⟩
  have hpor : Metric.IsUniformlyPorous E := Metric.isUniformlyPorous_singleton 0
  have hwp : IsWeaklyPorous E := isWeaklyPorous_singleton 0
  have hblo : MemBLOLogInvDist E := hwp.memBLOLogInvDist
  obtain ⟨Cw, hCw⟩ := isWeaklyPorous_iff_condI.mp hwp
  obtain ⟨Cp, hCp⟩ := (isUniformlyPorous_iff_porousCondII hE).mp hpor
  obtain ⟨Cc, hCc_pos, hCc⟩ := carleson_mixedNorm hE hpor (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨hwp, hblo,
    ⟨Cw, hCw, (weakPorosityCondI_iff_II E Cw).mp hCw, (weakPorosityCondI_iff_III E Cw).mp hCw⟩,
    hpor,
    ⟨Cp, (porousCondI_iff_II E Cp).mpr hCp, hCp,
      carleson_lp_of_porousCondII hCp (by norm_num)⟩,
    ⟨Cc, hCc_pos, hCc⟩⟩

/-- Uncountable non-singleton intended-domain non-vacuity check in dimension $d = 2$: the
1-dimensional coordinate line $\mathbb{R} \cdot e_0 \subset \mathbb{R}^2$ is infinite and
simultaneously satisfies `IsWeaklyPorous`, `MemBLOLogInvDist`,
`WeakPorosityCondI`–`WeakPorosityCondIII`, `Metric.IsUniformlyPorous`,
`PorousCondI`–`PorousCondIII`, and the mixed-norm dyadic Carleson embedding conclusion. -/
theorem xAxis_plane_witness :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ EuclideanSpace.single 0 (1 : ℝ)
    let E : Set (EuclideanSpace ℝ (Fin 2)) := (V : Set (EuclideanSpace ℝ (Fin 2)))
    E.Infinite ∧
    IsWeaklyPorous E ∧
    MemBLOLogInvDist E ∧
    (∃ C : ℝ, WeakPorosityCondI E C ∧ WeakPorosityCondII E C ∧ WeakPorosityCondIII E C) ∧
    Metric.IsUniformlyPorous E ∧
    (∃ C : ℝ, PorousCondI E C ∧ PorousCondII E C ∧ PorousCondIII E 2 (C ^ (1 / 2 : ℝ))) ∧
    (∃ C > 0, ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (R : Cube 2) (a : Cube 2 → ℝ≥0∞),
      eLpNorm
          (fun x ↦ ∑' Q : R.dyadicHit E,
            Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ a Q.1) x)
          (ENNReal.ofReal 2) volume ≤
        ENNReal.ofReal C * eLpNorm (dyadicSeqNorm R E a q) (ENNReal.ofReal 2) volume) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  let E : Set (EuclideanSpace ℝ (Fin 2)) := (V : Set (EuclideanSpace ℝ (Fin 2)))
  have hE : E.Nonempty := ⟨0, V.zero_mem⟩
  have hE_inf : E.Infinite := by
    refine (Set.infinite_range_of_injective (f := fun t : ℝ ↦ t • e₀) fun a b hab ↦ ?_).mono ?_
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hab
      simpa [e₀] using h0
    · rintro _ ⟨t, rfl⟩
      exact Submodule.smul_mem V t (Submodule.mem_span_singleton_self e₀)
  have hV_lt : V < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have he₁ : e₁ ∈ V := htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he₁
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
    simp [e₀, e₁] at h1
  have hpor : Metric.IsUniformlyPorous E := (Submodule.isUniformlyPorous_iff V).mpr hV_lt
  have hwp : IsWeaklyPorous E := isWeaklyPorous_of_isUniformlyPorous hE hpor
  have hblo : MemBLOLogInvDist E := hwp.memBLOLogInvDist
  obtain ⟨Cw, hCw⟩ := isWeaklyPorous_iff_condI.mp hwp
  obtain ⟨Cp, hCp⟩ := (isUniformlyPorous_iff_porousCondII hE).mp hpor
  obtain ⟨Cc, hCc_pos, hCc⟩ := carleson_mixedNorm hE hpor (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨hE_inf, hwp, hblo,
    ⟨Cw, hCw, (weakPorosityCondI_iff_II E Cw).mp hCw, (weakPorosityCondI_iff_III E Cw).mp hCw⟩,
    hpor,
    ⟨Cp, (porousCondI_iff_II E Cp).mpr hCp, hCp,
      carleson_lp_of_porousCondII hCp (by norm_num)⟩,
    ⟨Cc, hCc_pos, hCc⟩⟩

end NonVacuity

end Papers.arxiv_2407_03675
