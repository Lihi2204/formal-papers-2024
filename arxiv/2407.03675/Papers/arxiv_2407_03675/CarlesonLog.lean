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
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Meyer–Coifman Carleson Lemma and Logarithmic Carleson Inequality

Formalizes the Meyer–Coifman dyadic Carleson lemma for `TauCeti.dyadicCube` and Vasin's
logarithmic Carleson inequality with sharpness over $\mathcal{D}(R, E)$ under standard Lean
axioms (`main.tex`, `arXiv:2407.03675v2`, Sections 1.2 and 2.3:
Lemma 3 / `MC`, Proposition 4 / `p_carl`).

## Main declarations

- `meyer_coifman_carleson`: dyadic Carleson embedding for `TauCeti.dyadicCube` in `Fin d → ℝ`
- `carlesonLogConst`, `carleson_log_ineq_const`, `carleson_log_ineq`, `carleson_log_ineq_real`:
  logarithmic Carleson inequality over $\mathcal{D}(R, E)$ in `ℝ≥0∞` and `ℝ`
- `carleson_log_sharpness`, `carleson_log_sharpness_real`: sharpness at $a_Q = 1$ in `ℝ≥0∞` and
  `ℝ`

## Source correspondence

- `main.tex` (`arXiv:2407.03675v2`, Sections 1.2 and 2.3:
  Lemma 3 / `e_cm`, Proposition 4 / `p_carl`).

-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2407_03675

section Helpers

variable {d : ℕ}

private lemma side_le_of_mem_dyadicDecomp {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp) :
    Q.side ≤ R.side :=
  (Cube.side_eq_of_mem_dyadicDecomp hQ).symm ▸ div_le_self R.side_pos.le (one_le_pow₀ one_le_two)

private lemma mem_dyadicDecomp_of_subset [NeZero d] {R P Q : Cube d}
    (hP : P ∈ R.dyadicDecomp) (hQ : Q ∈ R.dyadicDecomp)
    (hQP : (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ P) : Q ∈ P.dyadicDecomp := by
  obtain ⟨k₀, hk₀⟩ := Cube.mem_dyadicLevel_dyadicLevelOf hP
  obtain ⟨k₁, hk₁⟩ := Cube.mem_dyadicLevel_dyadicLevelOf hQ
  let j₀ := R.dyadicLevelOf P; let j₁ := R.dyadicLevelOf Q; let m := j₁ - j₀
  have hj₁ : j₀ + m = j₁ := Nat.add_sub_of_le (Cube.dyadicLevelOf_le_of_subset hQ hP hQP)
  have hs₁ : 0 < R.side / 2 ^ j₁ := div_pos R.side_pos (pow_pos zero_lt_two j₁)
  have hs_rel : R.side / 2 ^ j₀ = (2 : ℝ) ^ m * (R.side / 2 ^ j₁) := by
    rw [show (2 : ℝ) ^ j₁ = (2 : ℝ) ^ j₀ * (2 : ℝ) ^ m by rw [← pow_add, hj₁]]; field_simp
  have hb : ∀ i : Fin d,
      (k₀ i : ℕ) * 2 ^ m ≤ (k₁ i : ℕ) ∧ (k₁ i : ℕ) < ((k₀ i : ℕ) + 1) * 2 ^ m := fun i ↦ by
    have hci := Cube.mem_coe_iff.mp (hQP Q.center_mem) i; rw [← hk₀, ← hk₁] at hci
    simp only [Cube.center_apply, Cube.subcube_origin, Cube.subcube_side] at hci
    have hlo : (k₀ i : ℝ) * (2 : ℝ) ^ m ≤ (k₁ i : ℝ) + 1 / 2 :=
      le_of_mul_le_mul_right (by rw [mul_assoc, ← hs_rel]; linarith [hci.1]) hs₁
    have hhi : (k₁ i : ℝ) + 1 / 2 < ((k₀ i : ℝ) + 1) * (2 : ℝ) ^ m :=
      lt_of_mul_lt_mul_right (by rw [mul_assoc, ← hs_rel]; linarith [hci.2]) hs₁.le
    constructor <;> by_contra hbad <;> push Not at hbad
    · have : ((k₁ i : ℕ) : ℝ) + 1 ≤ ((k₀ i : ℕ) : ℝ) * (2 : ℝ) ^ m := by exact_mod_cast hbad
      linarith
    · have : (((k₀ i : ℕ) : ℝ) + 1) * (2 : ℝ) ^ m ≤ ((k₁ i : ℕ) : ℝ) := by exact_mod_cast hbad
      linarith
  let k' : Fin d → Fin (2 ^ m) := fun i ↦ ⟨(k₁ i : ℕ) - (k₀ i : ℕ) * 2 ^ m,
    Nat.sub_lt_left_of_lt_add (hb i).1 (by linarith [(hb i).2])⟩
  refine Cube.mem_dyadicDecomp_iff.mpr ⟨m, k', ?_⟩; rw [← hk₀, ← hk₁]; ext i
  · simp only [Cube.subcube_origin, Cube.subcube_side]
    have hcast : ((k' i : ℕ) : ℝ) = (k₁ i : ℝ) - (k₀ i : ℝ) * (2 : ℝ) ^ m := by
      change (((k₁ i : ℕ) - (k₀ i : ℕ) * 2 ^ m : ℕ) : ℝ) = _
      rw [Nat.cast_sub (hb i).1, Nat.cast_mul, Nat.cast_pow]; simp
    rw [show (R.side / 2 ^ j₀) / 2 ^ m = R.side / 2 ^ j₁ by rw [div_div, ← pow_add, hj₁],
      hcast, sub_mul, mul_assoc, hs_rel]; ring
  · simp only [Cube.subcube_side, div_div, ← pow_add]
    change R.side / 2 ^ (j₀ + m) = R.side / 2 ^ j₁; rw [hj₁]

private lemma measurable_logb_div_infDist (c : ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (c / Metric.infDist x s) :=
  (Real.measurable_log.comp (measurable_const.div
    (Metric.continuous_infDist_pt s).measurable)).div_const (Real.log 2)

private lemma maximalFree_disjoint [NeZero d] {R Q' : Cube d} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hQ' : Q' ∈ R.maximalFree E) : Disjoint (Q' : Set (EuclideanSpace ℝ (Fin d))) E := hQ'.2.2.1

private lemma ae_infDist_pos [NeZero d] (R : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : volume (closure E) = 0) (hE_ne : E.Nonempty) :
    ∀ᵐ x ∂(volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))), 0 < Metric.infDist x E :=
  (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE)).mono fun _ hxcl ↦ by
    simpa [Metric.infDist_closure] using
      (isClosed_closure.notMem_iff_infDist_pos hE_ne.closure).mp hxcl

private lemma two_sqrt_pos [NeZero d] : 0 < 2 * √(d : ℝ) :=
  mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))

private lemma logb_div_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.logb 2 (a / b) = Real.logb 2 a + Real.logb 2 (1 / b) := by
  rw [Real.logb_div ha hb, Real.logb_div one_ne_zero hb, Real.logb_one]; ring

private lemma maximalFree_scaled_split [NeZero d] (R : Cube d)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side)) =
      fun Q' ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side) + Q'.1.vol * Real.logb 2 R.side := by
  ext Q'; rw [logb_div_eq R.side_pos.ne' Q'.1.side_pos.ne']; ring

private lemma lintegral_eq_lintegral_meas_lt_ennreal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (g w : α → ℝ≥0∞) (hg : Measurable g) (hw : Measurable w) :
    ∫⁻ x, g x * w x ∂μ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in {x | ENNReal.ofReal t < g x}, w x ∂μ := by
  have hpt : ∀ c : ℝ≥0∞, c = ∫⁻ t in Ioi (0 : ℝ),
      {t : ℝ | ENNReal.ofReal t < c}.indicator (fun _ ↦ 1) t ∂volume := fun c ↦ by
    rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.restrict_apply' measurableSet_Ioi]
    by_cases hc : c = ⊤
    · subst hc; rw [show {t : ℝ | ENNReal.ofReal t < ⊤} ∩ Ioi (0 : ℝ) = Ioi 0 from
        Set.ext fun _ ↦ by simp [ENNReal.ofReal_lt_top], Real.volume_Ioi]
    · rw [show {t : ℝ | ENNReal.ofReal t < c} ∩ Ioi (0 : ℝ) = Ioo 0 c.toReal from Set.ext fun t ↦ by
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le hc).mp h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le hc).mpr h2, h1⟩⟩,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hc]
  let F : α → ℝ → ℝ≥0∞ := fun x t ↦ {t : ℝ | ENNReal.ofReal t < g x}.indicator (fun _ ↦ w x) t
  have h1 : ∀ x, g x * w x = ∫⁻ t in Ioi (0 : ℝ), F x t ∂volume := fun x ↦ by
    conv_lhs => rw [hpt (g x)]
    rw [← lintegral_mul_const _ (Measurable.indicator measurable_const
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
    congr 1; ext t; by_cases ht : ENNReal.ofReal t < g x <;> simp [F, ht]
  have hm : Measurable (Function.uncurry F) := (show Function.uncurry F =
      {p : α × ℝ | ENNReal.ofReal p.2 < g p.1}.indicator (fun p ↦ w p.1) from by
        ext ⟨x, t⟩; by_cases ht : ENNReal.ofReal t < g x <;> simp [F, ht]) ▸
    Measurable.indicator (hw.comp measurable_fst)
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst))
  rw [lintegral_congr h1, lintegral_lintegral_swap hm.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [show (fun x ↦ F x t) = {x | ENNReal.ofReal t < g x}.indicator w from rfl,
      lintegral_indicator (measurableSet_lt measurable_const hg) w]

private lemma tsum_le_tsum_of_inj_ennreal {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (ι : α → β) (hinj : Function.Injective ι) (hle : ∀ a, f a ≤ g (ι a)) :
    ∑' a, f a ≤ ∑' b, g b := by
  classical
  calc ∑' a, f a ≤ ∑' a, g (ι a) := tsum_le_tsum hle
    _ = ∑' b : Set.range ι, g b.1 :=
        (Equiv.ofInjective ι hinj).tsum_eq (fun b : Set.range ι ↦ g b.1)
    _ = ∑' b, (Set.range ι).indicator g b := tsum_subtype (Set.range ι) g
    _ ≤ ∑' b, g b := tsum_le_tsum fun _ ↦ Set.indicator_le_self _ _ _

private lemma tsum_subtype_filter_eq {α : Type*} {A : Set α} (P : α → Prop) [DecidablePred P]
    (f : α → ℝ≥0∞) : (∑' x : A, if P x.1 then f x.1 else 0) = ∑' x : {x ∈ A | P x}, f x.1 := by
  classical
  let e : {x : A | P x.1} ≃ {x ∈ A | P x} :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [tsum_congr fun x ↦ show (if P x.1 then f x.1 else 0) =
      ({x : A | P x.1} : Set A).indicator (fun x : A ↦ f x.1) x by by_cases h : P x.1 <;> simp [h],
    ← tsum_subtype {x : A | P x.1} (fun x : A ↦ f x.1)]
  exact e.tsum_eq (fun x : {x ∈ A | P x} ↦ f x.1)

end Helpers

/-! ### Meyer–Coifman Dyadic Carleson Embedding -/

section MeyerCoifman

private lemma tsum_le_tsum_of_cover {β : Type*} (Tt Mt : Set β)
    (sub : β → β → Prop) (hcov : ∀ q ∈ Tt, ∃ m ∈ Mt, sub q m) (p : β → ℝ≥0∞) :
    ∑' q : Tt, p q.1 ≤ ∑' m : Mt, ∑' q : {q ∈ Tt | sub q m.1}, p q.1 := by
  classical
  calc ∑' q : Tt, p q.1 ≤ ∑' q : Tt, ∑' m : Mt, if sub q.1 m.1 then p q.1 else 0 :=
        tsum_le_tsum fun q ↦ by
          obtain ⟨m, hm, hsub⟩ := hcov q.1 q.2
          exact (by simp [hsub] : p q.1 = if sub q.1 m then p q.1 else 0).trans_le
            (le_tsum (fun m' : Mt ↦ if sub q.1 m'.1 then p q.1 else 0) ⟨m, hm⟩)
    _ = ∑' m : Mt, ∑' q : Tt, if sub q.1 m.1 then p q.1 else 0 := tsum_comm
    _ = ∑' m : Mt, ∑' q : {q ∈ Tt | sub q m.1}, p q.1 :=
        tsum_congr fun m ↦ tsum_subtype_filter_eq (fun q ↦ sub q m.1) p

private lemma layerCake_carleson {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (A : Set β) [Countable A]
    (U : β → Set α) (hUm : ∀ q ∈ A, MeasurableSet (U q))
    (a p : β → ℝ≥0∞) (w : α → ℝ≥0∞) (hw : Measurable w)
    (hslice : ∀ t ∈ Ioi (0 : ℝ), (∑' q : {q ∈ A | ENNReal.ofReal t < a q}, p q.1) ≤
      ∫⁻ x in {x : α | ENNReal.ofReal t <
        ⨆ q : A, Set.indicator (U q.1) (fun _ ↦ a q.1) x}, w x ∂μ) :
    ∑' q : A, a q.1 * p q.1 ≤
      ∫⁻ x : α, (⨆ q : A, Set.indicator (U q.1) (fun _ ↦ a q.1) x) * w x ∂μ := by
  classical
  have hS : Measurable fun x ↦ ⨆ q : A, Set.indicator (U q.1) (fun _ ↦ a q.1) x :=
    Measurable.iSup fun q ↦ Measurable.indicator measurable_const (hUm q.1 q.2)
  rw [show ∑' q : A, a q.1 * p q.1 = ∫⁻ t in Ioi (0 : ℝ),
      ∑' q : A, {t : ℝ | ENNReal.ofReal t < a q.1}.indicator (fun _ ↦ p q.1) t ∂volume from by
    simp_rw [fun q : A ↦ show a q.1 * p q.1 = ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < a q.1}.indicator (fun _ ↦ p q.1) t ∂volume from by
      have h := lintegral_eq_lintegral_meas_lt_ennreal (Measure.dirac ())
        (fun _ ↦ a q.1) (fun _ ↦ p q.1) measurable_const measurable_const; rw [lintegral_dirac] at h
      exact h.trans (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        by_cases ht : ENNReal.ofReal t < a q.1 <;> simp [ht, Set.indicator_of_mem,
          Set.indicator_of_notMem])]
    exact (lintegral_tsum fun q ↦ (Measurable.indicator measurable_const
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)).aemeasurable).symm,
    lintegral_eq_lintegral_meas_lt_ennreal μ _ w hS hw]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  rw [show (fun q : A ↦ {t : ℝ | ENNReal.ofReal t < a q.1}.indicator (fun _ ↦ p q.1) t) =
      fun q : A ↦ if ENNReal.ofReal t < a q.1 then p q.1 else 0 from funext fun q ↦ by
        by_cases h : ENNReal.ofReal t < a q.1 <;> simp [h],
    tsum_subtype_filter_eq (fun q ↦ ENNReal.ofReal t < a q) p]; exact hslice t ht

/-- Meyer–Coifman dyadic Carleson embedding for `TauCeti.dyadicCube` in `Fin d → ℝ`. -/
theorem meyer_coifman_carleson {d : ℕ} (D' : Set (ℤ × (Fin d → ℤ)))
    (p a : (ℤ × (Fin d → ℤ)) → ℝ≥0∞) (C : ℝ≥0∞)
    (hC : ∀ (k : ℤ) (m : Fin d → ℤ),
      ∑' Q : {Q ∈ D' | TauCeti.dyadicCube Q.1 Q.2 ⊆ TauCeti.dyadicCube k m}, p Q.1 ≤
        C * volume (TauCeti.dyadicCube k m)) :
    ∑' Q : D', a Q.1 * p Q.1 ≤
      C * ∫⁻ x : Fin d → ℝ,
        (⨆ Q : D', Set.indicator (TauCeti.dyadicCube Q.1.1 Q.1.2) (fun _ ↦ a Q.1) x) ∂volume := by
  let dc (Q : ℤ × (Fin d → ℤ)) := TauCeti.dyadicCube Q.1 Q.2
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let S := ⨆ Q : D', Set.indicator (dc Q.1) (fun _ ↦ a Q.1) 0
    have hcu : ∀ Q : ℤ × (Fin 0 → ℤ), dc Q = Set.univ := fun Q ↦ by
      ext x; simp only [dc, TauCeti.mem_dyadicCube, mem_univ, iff_true]; ext i; exact i.elim0
    have hvu : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      have hv := TauCeti.volume_dyadicCube (0 : ℤ) (fun _ : Fin 0 ↦ (0 : ℤ))
      change volume (dc (0, fun _ ↦ 0)) = _ at hv; rwa [hcu _, Fintype.card_fin, pow_zero,
        ENNReal.ofReal_one] at hv
    have hp : ∑' Q : D', p Q.1 ≤ C := by
      have hC0 := hC 0 (fun _ ↦ 0); rw [show TauCeti.dyadicCube 0 (fun _ ↦ 0) = Set.univ from
        hcu (0, fun _ ↦ 0), hvu, mul_one] at hC0
      rwa [← (Equiv.subtypeEquivRight (by simp [hcu]) : D' ≃ {Q ∈ D' | dc Q ⊆ Set.univ}).tsum_eq
        (fun Q ↦ p Q.1)] at hC0
    rw [show (∫⁻ x : Fin 0 → ℝ, (⨆ Q : D', Set.indicator (dc Q.1) (fun _ ↦ a Q.1) x) ∂volume) =
        S from by rw [show (fun x : Fin 0 → ℝ ↦ ⨆ Q : D', Set.indicator (dc Q.1) (fun _ ↦ a Q.1) x)
          = fun _ ↦ S from funext fun x ↦ by rw [Subsingleton.elim x 0], lintegral_const, hvu,
          mul_one]]
    calc ∑' Q : D', a Q.1 * p Q.1 ≤ ∑' Q : D', S * p Q.1 := tsum_le_tsum fun Q ↦ by
          gcongr; rw [← Set.indicator_of_mem (show (0 : Fin 0 → ℝ) ∈ dc Q.1 by rw [hcu]; trivial)
            (fun _ ↦ a Q.1)]
          exact le_iSup (fun Q : D' ↦ Set.indicator (dc Q.1) (fun _ ↦ a Q.1) 0) Q
      _ = S * ∑' Q : D', p Q.1 := ENNReal.tsum_mul_left
      _ ≤ C * S := mul_comm S C ▸ mul_le_mul_right hp S
  · have _ : NeZero d := ⟨hd.ne'⟩; have _ : Countable D' := Subtype.countable
    let F : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ ⨆ Q : D', Set.indicator (dc Q.1) (fun _ ↦ a Q.1) x
    by_cases hC0 : C = 0
    · subst hC0; simp [fun Q : D' ↦ by
        have hC_Q := hC Q.1.1 Q.1.2; rw [zero_mul, nonpos_iff_eq_zero] at hC_Q
        exact le_antisymm ((le_tsum (fun Q' : {Q' ∈ D' | dc Q' ⊆ dc Q.1} ↦ p Q'.1)
          ⟨Q.1, Q.2, subset_rfl⟩).trans hC_Q.le) bot_le]
    · by_cases hI : ∫⁻ x : Fin d → ℝ, F x ∂volume = ⊤
      · rw [show (∫⁻ x : Fin d → ℝ, F x ∂volume) = ⊤ from hI, ENNReal.mul_top hC0]; exact le_top
      · have hFm : Measurable F := Measurable.iSup fun Q : D' ↦
          Measurable.indicator measurable_const (TauCeti.measurableSet_dyadicCube Q.1.1 Q.1.2)
        refine (layerCake_carleson volume D' dc (fun Q _ ↦ TauCeti.measurableSet_dyadicCube _ _)
          a p (fun _ ↦ C) measurable_const fun t ht ↦ ?_).trans_eq
          (by rw [lintegral_mul_const _ hFm, mul_comm])
        classical
        let Tt := {Q ∈ D' | ENNReal.ofReal t < a Q}; let Ωt := {x | ENNReal.ofReal t < F x}
        have hsub_Ω : ∀ Q ∈ Tt, dc Q ⊆ Ωt := fun Q hQ x hx ↦ hQ.2.trans_le
          ((Set.indicator_of_mem hx (fun _ ↦ a Q)).symm ▸ le_iSup (fun Q' : D' ↦
            Set.indicator (dc Q'.1) (fun _ ↦ a Q'.1) x) ⟨Q, hQ.1⟩)
        have hmarkov : ENNReal.ofReal t * volume Ωt ≤ ∫⁻ x : Fin d → ℝ, F x ∂volume :=
          (by rw [setLIntegral_const, mul_comm] : ENNReal.ofReal t * volume Ωt =
            ∫⁻ _ in Ωt, ENNReal.ofReal t ∂volume).trans_le ((setLIntegral_mono' (measurableSet_lt
              measurable_const hFm) fun _ hx ↦ hx.le).trans (setLIntegral_le_lintegral _ _))
        obtain ⟨N, hN⟩ := TauCeti.exists_forall_lt_of_mul_volume_dyadicCube_lt (ι := Fin d)
          (ENNReal.ofReal_pos.mpr ht).ne' (ENNReal.add_ne_top.mpr ⟨hI, ENNReal.one_ne_top⟩)
        obtain ⟨T', hT'sub, hT'disj, hT'cov⟩ :=
          TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset (T := Tt) fun Q hQ ↦
            (hN Q.1 Q.2 <| ((mul_le_mul_right (hsub_Ω Q hQ |> measure_mono) _).trans
              hmarkov).trans_lt (ENNReal.lt_add_right hI one_ne_zero)).le
        have _ : Countable Tt := Subtype.countable; have _ : Countable T' := Subtype.countable
        rw [setLIntegral_const]
        calc ∑' Q : Tt, p Q.1
          _ ≤ ∑' Q' : T', ∑' Q : {Q ∈ Tt | dc Q ⊆ dc Q'.1}, p Q.1 :=
              tsum_le_tsum_of_cover Tt T' (fun Q Q' ↦ dc Q ⊆ dc Q') hT'cov p
          _ ≤ ∑' Q' : T', ∑' Q : {Q ∈ D' | dc Q ⊆ dc Q'.1}, p Q.1 := tsum_le_tsum fun Q' ↦
              tsum_le_tsum_of_inj_ennreal _ _ (fun Q ↦ ⟨Q.1, Q.2.1.1, Q.2.2⟩)
                (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) (fun _ ↦ le_rfl)
          _ ≤ ∑' Q' : T', C * volume (dc Q'.1) := tsum_le_tsum fun Q' ↦ hC Q'.1.1 Q'.1.2
          _ = C * volume (⋃ Q' : T', dc Q'.1) := by rw [ENNReal.tsum_mul_left,
              measure_iUnion (fun (Q₁ Q₂ : T') hne ↦ hT'disj Q₁.2 Q₂.2
                (fun h ↦ hne (Subtype.ext h))) fun Q' ↦ TauCeti.measurableSet_dyadicCube _ _]
          _ ≤ C * volume Ωt := mul_le_mul_right (measure_mono (iUnion_subset
              fun Q' : T' ↦ hsub_Ω Q'.1 (hT'sub Q'.2))) C

end MeyerCoifman

/-! ### Logarithmic Carleson Inequality and Sharpness -/

section LogarithmicCarleson

variable {d : ℕ}

/-- Real dimension constant $\log_2(2\sqrt{d})$ in the logarithmic Carleson inequality. -/
noncomputable def carlesonLogConst (d : ℕ) : ℝ := Real.logb 2 (2 * √(d : ℝ))

lemma carlesonLogConst_def (d : ℕ) :
    carlesonLogConst d = Real.logb 2 (2 * √(d : ℝ)) := rfl

lemma carlesonLogConst_pos [NeZero d] : 0 < carlesonLogConst d := by
  have hd1 : (1 : ℝ) ≤ √(d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
    simpa using Real.sqrt_le_sqrt this
  exact Real.logb_pos one_lt_two (by linarith)

private lemma setLIntegral_tsum_hit_indicator [NeZero d] (R : Cube d)
    (E : Set (EuclideanSpace ℝ (Fin d))) (a : Cube d → ℝ≥0∞) :
    ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))), (∑' Q : R.dyadicHit E,
        Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x) ∂volume =
      ∑' Q : R.dyadicHit E, a Q.1 * volume (Q.1 : Set (EuclideanSpace ℝ (Fin d))) := by
  have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
  rw [lintegral_tsum fun Q ↦ (Measurable.indicator measurable_const Q.1.measurableSet).aemeasurable]
  exact tsum_congr fun Q ↦ by rw [setLIntegral_indicator Q.1.measurableSet, lintegral_const,
    Measure.restrict_apply_univ, inter_eq_left.mpr (Cube.subset_of_mem_dyadicDecomp Q.2.1)]

/-- Logarithmic Carleson inequality over $\mathcal{D}(R, E)$ in `ℝ≥0∞` with explicit real
dimension constant `carlesonLogConst d` inside `ENNReal.ofReal` (avoiding negative-part
truncation when $\ell(R) < \mathrm{dist}(x, E) < 2\sqrt{d}\,\ell(R)$). -/
theorem carleson_log_ineq_const [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0) (a : Cube d → ℝ≥0∞) :
    ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        (∑' Q : R.dyadicHit E, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d)))
          (fun _ ↦ a Q.1) x) ∂volume ≤
      ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        (⨆ Q : R.dyadicHit E, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d)))
          (fun _ ↦ a Q.1) x) *
          ENNReal.ofReal (Real.logb 2 (R.side / Metric.infDist x E) +
            carlesonLogConst d) ∂volume := by
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  by_cases hRE : (cs R ∩ E).Nonempty
  · classical
    have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
    let S := fun x ↦ ⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x
    let w := fun x ↦ ENNReal.ofReal (Real.logb 2 (R.side / Metric.infDist x E) + carlesonLogConst d)
    have heq : ∫⁻ x in cs R, S x * w x ∂volume = ∫⁻ x, S x * w x ∂volume := by
      rw [← lintegral_indicator R.measurableSet]; refine lintegral_congr fun x ↦ ?_
      by_cases hxR : x ∈ cs R
      · rw [Set.indicator_of_mem hxR]
      · rw [Set.indicator_of_notMem hxR, show S x = 0 from le_antisymm (iSup_le fun Q ↦ by
          simp [show x ∉ cs Q.1 from fun h ↦ hxR (Cube.subset_of_mem_dyadicDecomp Q.2.1 h)])
          bot_le, zero_mul]
    rw [show (R : Set _) = cs R from rfl, setLIntegral_tsum_hit_indicator R E a, heq]
    refine layerCake_carleson volume (R.dyadicHit E) cs (fun Q _ ↦ Q.measurableSet) a
      (fun Q ↦ volume (cs Q)) w (ENNReal.measurable_ofReal.comp
        ((measurable_logb_div_infDist R.side E).add measurable_const)) fun t _ ↦ ?_
    let Tt : Set (Cube d) := {Q ∈ R.dyadicHit E | ENNReal.ofReal t < a Q}
    let Mt : Set (Cube d) := {Q ∈ Tt | ∀ P ∈ Tt, cs Q ⊆ cs P → P = Q}
    have hMt_cov : ∀ Q ∈ Tt, ∃ Q₀ ∈ Mt, cs Q ⊆ cs Q₀ := fun Q hQ ↦ by
      let J := {j : ℕ | ∃ P ∈ Tt, R.dyadicLevelOf P = j ∧ cs Q ⊆ cs P}
      let hJ : J.Nonempty := ⟨R.dyadicLevelOf Q, Q, hQ, rfl, subset_rfl⟩
      obtain ⟨Q₀, hQ₀T, _, hQQ₀⟩ := Nat.find_spec hJ
      refine ⟨Q₀, ⟨hQ₀T, fun P hPT hQ₀P ↦ ?_⟩, hQQ₀⟩; by_contra hne
      have hlt := Cube.dyadicLevelOf_lt_of_ssubset hQ₀T.1.1 hPT.1.1
        (lt_of_le_of_ne hQ₀P fun h ↦ hne (SetLike.coe_injective h).symm)
      have := Nat.find_min' hJ ⟨P, hPT, rfl, hQQ₀.trans hQ₀P⟩; omega
    have hMt_disj : Mt.PairwiseDisjoint cs := fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ by
      rcases Cube.subset_or_disjoint_of_mem_dyadicDecomp hQ₁.1.1.1 hQ₂.1.1.1 with h | h | h
      · exact absurd (hQ₁.2 Q₂ hQ₂.1 h).symm hne
      · exact absurd (hQ₂.2 Q₁ hQ₁.1 h) hne
      · exact h
    have hMt_union : (⋃ Q₀ : Mt, cs Q₀.1) = {x | ENNReal.ofReal t < S x} := by
      ext x; simp only [mem_iUnion, mem_ofPred_eq]; constructor
      · rintro ⟨Q₀, hxQ₀⟩; exact Q₀.2.1.2.trans_le ((Set.indicator_of_mem hxQ₀
          (fun _ ↦ a Q₀.1)).symm ▸ le_iSup (fun Q : R.dyadicHit E ↦
            Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x) ⟨Q₀.1, Q₀.2.1.1⟩)
      · intro hx; obtain ⟨Q, hQ⟩ := lt_iSup_iff.mp hx
        have hxQ : x ∈ cs Q.1 := by
          by_contra hnot; rw [Set.indicator_of_notMem hnot] at hQ; exact not_lt_zero hQ
        obtain ⟨Q₀, hQ₀M, hQQ₀⟩ := hMt_cov Q.1
          ⟨Q.2, (Set.indicator_of_mem hxQ (fun _ ↦ a Q.1)).symm ▸ hQ⟩
        exact ⟨⟨Q₀, hQ₀M⟩, hQQ₀ hxQ⟩
    have _ : Countable Tt := ((R.countable_dyadicHit E).mono (s₁ := Tt) fun _ h ↦ h.1).to_subtype
    have _ : Countable Mt := ((R.countable_dyadicHit E).mono (s₁ := Mt) fun _ h ↦ h.1.1).to_subtype
    calc ∑' Q : Tt, volume (cs Q.1)
      _ ≤ ∑' Q₀ : Mt, ∑' Q : {Q ∈ Tt | cs Q ⊆ cs Q₀.1}, volume (cs Q.1) :=
          tsum_le_tsum_of_cover Tt Mt (fun Q Q₀ ↦ cs Q ⊆ cs Q₀) hMt_cov (fun Q ↦ volume (cs Q))
      _ ≤ ∑' Q₀ : Mt, ∑' Q : Q₀.1.dyadicHit E, volume (cs Q.1) := tsum_le_tsum fun Q₀ ↦
          tsum_le_tsum_of_inj_ennreal _ _ (fun Q ↦ ⟨Q.1, mem_dyadicDecomp_of_subset
            Q₀.2.1.1.1 Q.2.1.1.1 Q.2.2, Q.2.1.1.2⟩) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun _ ↦ le_rfl)
      _ ≤ ∑' Q₀ : Mt, ∫⁻ x in cs Q₀.1, w x ∂volume := tsum_le_tsum fun Q₀ ↦ by
          rw [summation_identity_ennreal Q₀.1 hE]
          refine (entropy_sum_dist_ennreal_le Q₀.1 hE Q₀.2.1.1.2).trans (lintegral_mono_ae ?_)
          filter_upwards [ae_infDist_pos Q₀.1 hE ⟨hRE.choose, hRE.choose_spec.2⟩] with x hpos
          exact ENNReal.ofReal_le_ofReal ((Real.logb_le_logb_of_le one_lt_two (div_pos
            (mul_pos two_sqrt_pos Q₀.1.side_pos) hpos) (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (side_le_of_mem_dyadicDecomp Q₀.2.1.1.1)
                two_sqrt_pos.le) hpos.le)).trans_eq (by
                  rw [carlesonLogConst_def,
                    logb_div_eq (mul_pos two_sqrt_pos R.side_pos).ne' hpos.ne',
                    Real.logb_mul two_sqrt_pos.ne' R.side_pos.ne',
                    logb_div_eq R.side_pos.ne' hpos.ne']; ring))
      _ = ∫⁻ x in {x | ENNReal.ofReal t < S x}, w x ∂volume := by
          rw [← hMt_union, lintegral_iUnion (fun Q₀ ↦ Q₀.1.measurableSet)
            (fun (Q₁ Q₂ : Mt) hne ↦ hMt_disj Q₁.2 Q₂.2 (fun h ↦ hne (Subtype.ext h)))]
  · have _ : IsEmpty (R.dyadicHit E) := ⟨fun Q ↦ hRE (by
      obtain ⟨e, heQ, heE⟩ := Q.2.2; exact ⟨e, Cube.subset_of_mem_dyadicDecomp Q.2.1 heQ, heE⟩)⟩
    simp [tsum_empty]

/-- Logarithmic Carleson inequality over $\mathcal{D}(R, E)$ in `ℝ≥0∞` with a real dimension
constant $C > 0$. -/
theorem carleson_log_ineq (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))}, volume (closure E) = 0 →
        ∀ (a : Cube d → ℝ≥0∞),
          ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
              (∑' Q : R.dyadicHit E, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d)))
                (fun _ ↦ a Q.1) x) ∂volume ≤
            ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
              (⨆ Q : R.dyadicHit E, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d)))
                (fun _ ↦ a Q.1) x) *
                ENNReal.ofReal (Real.logb 2 (R.side / Metric.infDist x E) + C) ∂volume :=
  ⟨carlesonLogConst d, carlesonLogConst_pos, fun R _ hE a ↦ carleson_log_ineq_const R hE a⟩

/-- Real Bochner-integral logarithmic Carleson inequality over $\mathcal{D}(R, E)$ for bounded
nonnegative scalar sequences $a : \mathrm{Cube}\, d \to \mathbb{R}$ when $E$ has finite entropy over
$R$. -/
theorem carleson_log_ineq_real [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (a : Cube d → ℝ) (ha : ∀ Q ∈ R.dyadicHit E, 0 ≤ a Q) (hbdd : BddAbove (a '' R.dyadicHit E))
    (hint : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E))
      (R : Set (EuclideanSpace ℝ (Fin d))) volume) :
    ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        (∑' Q : R.dyadicHit E,
          Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x) ≤
      ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        (⨆ Q : R.dyadicHit E,
          Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ a Q.1) x) *
          (Real.logb 2 (R.side / Metric.infDist x E) + carlesonLogConst d) := by
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  by_cases hRE : (cs R ∩ E).Nonempty
  · classical
    have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
    have _ : Nonempty (R.dyadicHit E) := ⟨⟨R, R.self_mem_dyadicDecomp, hRE⟩⟩
    obtain ⟨B, hB⟩ := hbdd
    let M : ℝ := max B 0
    have hM_nn : 0 ≤ M := le_max_right B 0
    have ha_le_M : ∀ Q : R.dyadicHit E, a Q.1 ≤ M := fun Q ↦
      (hB ⟨Q.1, Q.2, rfl⟩).trans (le_max_left B 0)
    let S : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ Real.logb 2 (R.side / Metric.infDist x E) + carlesonLogConst d
    have h_ind_bdd : ∀ x, BddAbove (Set.range fun Q : R.dyadicHit E ↦
        Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x) := fun x ↦ ⟨M, by
      rintro _ ⟨Q, rfl⟩
      by_cases hx : x ∈ cs Q.1 <;> [simpa [hx] using ha_le_M Q; simp [hx, hM_nn]]⟩
    have hS_nn : ∀ x, 0 ≤ S x := fun x ↦ le_trans (by
        by_cases hx : x ∈ cs R
        · simpa [hx] using ha R ⟨R.self_mem_dyadicDecomp, hRE⟩
        · simp [hx])
      (le_ciSup (h_ind_bdd x) ⟨R, R.self_mem_dyadicDecomp, hRE⟩)
    have hS_le_M : ∀ x, S x ≤ M := fun x ↦ ciSup_le fun Q ↦ by
      by_cases hx : x ∈ cs Q.1 <;> [simpa [hx] using ha_le_M Q; simp [hx, hM_nn]]
    have hSm : Measurable S := Measurable.iSup fun Q ↦
      Measurable.indicator measurable_const Q.1.measurableSet
    have hg_ae_eq : g =ᵐ[volume.restrict (cs R)]
        fun x ↦ Real.logb 2 (1 / Metric.infDist x E) + (Real.logb 2 R.side + carlesonLogConst d) :=
      (ae_infDist_pos R hE ⟨hRE.choose, hRE.choose_spec.2⟩).mono fun x hpos ↦ by
        dsimp [g]; rw [logb_div_eq R.side_pos.ne' hpos.ne']; ring
    have hg_nn : 0 ≤ᵐ[volume.restrict (cs R)] g :=
      (ae_infDist_pos R hE ⟨hRE.choose, hRE.choose_spec.2⟩).mp
        ((ae_restrict_mem R.measurableSet).mono fun x hxR hpos ↦ by
          obtain ⟨e, heR, heE⟩ := hRE
          have hd_lt : Metric.infDist x E < 2 * √(d : ℝ) * R.side :=
            (Metric.infDist_le_dist_of_mem heE).trans_lt
              ((R.dist_lt_of_mem hxR heR).trans (by
                have : (0 : ℝ) < √(d : ℝ) * R.side := mul_pos
                  (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))) R.side_pos
                linarith))
          have hlog : 0 ≤ Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E) :=
            Real.logb_nonneg one_lt_two ((one_le_div hpos).mpr hd_lt.le)
          exact hlog.trans_eq (by
            dsimp [g, carlesonLogConst]
            rw [logb_div_eq (mul_pos two_sqrt_pos R.side_pos).ne' hpos.ne',
              Real.logb_mul two_sqrt_pos.ne' R.side_pos.ne',
              logb_div_eq R.side_pos.ne' hpos.ne']; ring))
    have hg_int : IntegrableOn g (cs R) volume :=
      (hint.add (integrableOn_const R.volume_ne_top)).congr_fun_ae hg_ae_eq.symm
    have hSg_int : IntegrableOn (fun x ↦ S x * g x) (cs R) volume := by
      refine (hg_int.const_mul M).mono'
        (hSm.aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
      filter_upwards [hg_nn] with x hxg
      rw [Real.norm_of_nonneg (mul_nonneg (hS_nn x) hxg)]
      exact mul_le_mul_of_nonneg_right (hS_le_M x) hxg
    have hSg_nn : 0 ≤ᵐ[volume.restrict (cs R)] fun x ↦ S x * g x :=
      hg_nn.mono fun x hxg ↦ mul_nonneg (hS_nn x) hxg
    have hofReal_S : ∀ x, ENNReal.ofReal (S x) =
        ⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ ENNReal.ofReal (a Q.1)) x := fun x ↦ by
      have hne_top : (⨆ Q : R.dyadicHit E,
          Set.indicator (cs Q.1) (fun _ ↦ ENNReal.ofReal (a Q.1)) x) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun Q ↦ by
          by_cases hx : x ∈ cs Q.1
          · simpa [hx] using ENNReal.ofReal_le_ofReal (ha_le_M Q)
          · simp [hx])
      refine le_antisymm ?_ (iSup_le fun Q ↦ ?_)
      · rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
        refine ciSup_le fun Q ↦ (ENNReal.ofReal_le_iff_le_toReal hne_top).mp ?_
        refine le_trans ?_ (le_iSup (fun Q' : R.dyadicHit E ↦
          Set.indicator (cs Q'.1) (fun _ ↦ ENNReal.ofReal (a Q'.1)) x) Q)
        by_cases hx : x ∈ cs Q.1 <;> simp [hx]
      · by_cases hx : x ∈ cs Q.1
        · rw [Set.indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal
            ((Set.indicator_of_mem hx (fun _ ↦ a Q.1)).symm.trans_le (le_ciSup (h_ind_bdd x) Q))
        · simp [hx]
    have hcarl := carleson_log_ineq_const R hE (fun Q ↦ ENNReal.ofReal (a Q))
    have hrhs_enn : ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        (⨆ Q : R.dyadicHit E,
          Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d)))
            (fun _ ↦ ENNReal.ofReal (a Q.1)) x) *
          ENNReal.ofReal (Real.logb 2 (R.side / Metric.infDist x E) + carlesonLogConst d) ∂volume =
        ENNReal.ofReal (∫ x in cs R, S x * g x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hSg_int hSg_nn]
      exact lintegral_congr_ae (hg_nn.mono fun x _ ↦ by
        dsimp only
        rw [ENNReal.ofReal_mul (hS_nn x), hofReal_S x])
    rw [setLIntegral_tsum_hit_indicator R E (fun Q ↦ ENNReal.ofReal (a Q)), hrhs_enn] at hcarl
    have hsum_aQ : Summable (fun Q : R.dyadicHit E ↦ a Q.1 * Q.1.vol) := by
      have h1 : ∑' Q : R.dyadicHit E, ENNReal.ofReal (a Q.1 * Q.1.vol) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) hcarl)
        exact tsum_congr fun Q ↦ by
          rw [ENNReal.ofReal_mul (ha Q.1 Q.2), Cube.volume_eq]
      rw [show (fun Q : R.dyadicHit E ↦ ENNReal.ofReal (a Q.1 * Q.1.vol)) =
          fun Q ↦ (Real.toNNReal (a Q.1 * Q.1.vol) : ℝ≥0∞) from rfl,
        ENNReal.tsum_coe_ne_top_iff_summable] at h1
      exact (NNReal.summable_coe.mpr h1).congr fun Q ↦
        Real.coe_toNNReal _ (mul_nonneg (ha Q.1 Q.2) Q.1.vol_pos.le)
    have hlhs_int : ∫ x in cs R,
        (∑' Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x) =
        ∑' Q : R.dyadicHit E, a Q.1 * Q.1.vol := by
      rw [integral_tsum (fun Q ↦ (stronglyMeasurable_const.indicator
          Q.1.measurableSet).aestronglyMeasurable) (by
        rw [show (∑' Q : R.dyadicHit E, ∫⁻ x in cs R,
            ‖Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x‖ₑ ∂volume) =
            ∑' Q : R.dyadicHit E, ENNReal.ofReal (a Q.1 * Q.1.vol) from tsum_congr fun Q ↦ by
          rw [show (fun x ↦ ‖Set.indicator (cs Q.1) (fun _ ↦ a Q.1) x‖ₑ) =
                Set.indicator (cs Q.1) (fun _ ↦ ENNReal.ofReal (a Q.1)) from funext fun x ↦ by
              by_cases hx : x ∈ cs Q.1
              · simp [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (ha Q.1 Q.2)]
              · simp [hx],
            setLIntegral_indicator Q.1.measurableSet, lintegral_const,
            Measure.restrict_apply_univ, inter_eq_left.mpr (Cube.subset_of_mem_dyadicDecomp Q.2.1),
            Cube.volume_eq, ENNReal.ofReal_mul (ha Q.1 Q.2)]]
        exact hsum_aQ.tsum_ofReal_ne_top)]
      exact tsum_congr fun Q ↦ by
        rw [setIntegral_indicator Q.1.measurableSet, setIntegral_const, Measure.real_def,
          inter_eq_right.mpr (Cube.subset_of_mem_dyadicDecomp Q.2.1), Q.1.toReal_volume_eq,
          smul_eq_mul, mul_comm]
    rw [show (R : Set _) = cs R from rfl, hlhs_int]
    have hlhs_enn : (∑' Q : R.dyadicHit E,
          ENNReal.ofReal (a Q.1) * volume (Q.1 : Set (EuclideanSpace ℝ (Fin d)))) =
        ENNReal.ofReal (∑' Q : R.dyadicHit E, a Q.1 * Q.1.vol) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun Q : R.dyadicHit E ↦ mul_nonneg (ha Q.1 Q.2) Q.1.vol_pos.le) hsum_aQ]
      exact tsum_congr fun Q ↦ by rw [Cube.volume_eq, ENNReal.ofReal_mul (ha Q.1 Q.2)]
    rw [hlhs_enn] at hcarl
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hSg_nn)).mp hcarl
  · have _ : IsEmpty (R.dyadicHit E) := ⟨fun Q ↦ hRE (by
      obtain ⟨e, heQ, heE⟩ := Q.2.2; exact ⟨e, Cube.subset_of_mem_dyadicDecomp Q.2.1 heQ, heE⟩)⟩
    simp [tsum_empty]

/-- Sharpness of the logarithmic Carleson inequality tested at $a_Q = 1$ in `ℝ≥0∞`. -/
theorem carleson_log_sharpness [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0) :
    ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        (⨆ Q : R.dyadicHit E, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d)))
          (fun _ ↦ (1 : ℝ≥0∞)) x) *
          ENNReal.ofReal (Real.logb 2 (R.side / Metric.infDist x E)) ∂volume ≤
      (∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
          (∑' Q : R.dyadicHit E, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d)))
            (fun _ ↦ (1 : ℝ≥0∞)) x) ∂volume) +
        ENNReal.ofReal (boundaryLogConst d) * volume (R : Set (EuclideanSpace ℝ (Fin d))) := by
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  by_cases hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty
  · have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
    have _ : Countable (R.maximalFree E) := (R.countable_maximalFree E).to_subtype
    rw [setLIntegral_congr_fun R.measurableSet (fun x hxR ↦ by
        rw [le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
          ((Set.indicator_of_mem hxR (fun _ ↦ (1 : ℝ≥0∞))).symm.trans_le (le_iSup
            (fun Q : R.dyadicHit E ↦ Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ≥0∞)) x)
            ⟨R, R.self_mem_dyadicDecomp, hRE⟩)), one_mul]),
      setLIntegral_tsum_hit_indicator R E (fun _ ↦ 1),
      show (∑' Q : R.dyadicHit E, (1 : ℝ≥0∞) * volume (cs Q.1)) = ∑' Q : R.dyadicHit E,
        volume (cs Q.1) from by simp, summation_identity_ennreal R hE,
      setLIntegral_congr (maximalFree_ae_eq_cube R hE hRE),
      lintegral_iUnion (fun Q' ↦ Q'.1.measurableSet) (fun (Q₁ Q₂ : R.maximalFree E) hne ↦
        R.pairwiseDisjoint_maximalFree E Q₁.2 Q₂.2 (fun h ↦ hne (Subtype.ext h)))]
    calc ∑' Q' : R.maximalFree E,
            ∫⁻ x in cs Q'.1, ENNReal.ofReal (Real.logb 2 (R.side / Metric.infDist x E)) ∂volume
      _ ≤ ∑' Q' : R.maximalFree E, (volume (cs Q'.1) * ENNReal.ofReal (Real.logb 2
            (R.side / Q'.1.side)) + ENNReal.ofReal (boundaryLogConst d) * volume (cs Q'.1)) :=
          tsum_le_tsum fun Q' ↦ lintegral_logb_div_infDist_cube_le ⟨hRE.choose, hRE.choose_spec.2⟩
            (maximalFree_disjoint Q'.2) R.side_pos fun x hxQ' ↦
              (infDist_frontier_cube_le_side hxQ').trans (side_le_of_mem_dyadicDecomp Q'.2.1)
      _ = (∑' Q' : R.maximalFree E, volume (cs Q'.1) * ENNReal.ofReal (Real.logb 2 (R.side /
            Q'.1.side))) + ENNReal.ofReal (boundaryLogConst d) * volume (cs R) := by
          rw [tsum_add, ENNReal.tsum_mul_left, R.tsum_volume_maximalFree hRE hE]
  · have _ : IsEmpty (R.dyadicHit E) := ⟨fun Q ↦ hRE (by
      obtain ⟨e, heQ, heE⟩ := Q.2.2; exact ⟨e, Cube.subset_of_mem_dyadicDecomp Q.2.1 heQ, heE⟩)⟩
    simp [tsum_empty]

/-- Real-valued sharpness of the logarithmic Carleson inequality tested at $a_Q = 1$. -/
theorem carleson_log_sharpness_real [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hint : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E))
      (R : Set (EuclideanSpace ℝ (Fin d))) volume) :
    ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        (⨆ Q : R.dyadicHit E, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d)))
          (fun _ ↦ (1 : ℝ)) x) *
          (Real.logb 2 (R.side / Metric.infDist x E) - boundaryLogConst d) ≤
      ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        ∑' Q : R.dyadicHit E, Set.indicator (Q.1 : Set (EuclideanSpace ℝ (Fin d)))
          (fun _ ↦ (1 : ℝ)) x := by
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  by_cases hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty
  · have _ : Countable (R.dyadicHit E) := (R.countable_dyadicHit E).to_subtype
    have _ : Nonempty (R.dyadicHit E) := ⟨⟨R, R.self_mem_dyadicDecomp, hRE⟩⟩
    have hsum_F := (summable_maximalFree_entropy_iff_integrableOn R hE hRE).mpr hint
    have hsum_D : Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) :=
      (summable_dyadicHit_vol_iff R hE).mpr (maximalFree_scaled_split R E ▸
        hsum_F.add ((summable_vol_maximalFree R hE hRE).mul_right _))
    have hLHS : (fun x ↦ (⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ)) x) *
        (Real.logb 2 (R.side / Metric.infDist x E) - boundaryLogConst d)) =ᵐ[volume.restrict (cs R)]
        fun x ↦ Real.logb 2 (1 / Metric.infDist x E) + (Real.logb 2 R.side - boundaryLogConst d) :=
      (ae_infDist_pos R hE ⟨hRE.choose, hRE.choose_spec.2⟩).mp
        ((ae_restrict_mem R.measurableSet).mono fun x hxR hpos ↦ by
          have hsup : (⨆ Q : R.dyadicHit E, Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ)) x) = 1 :=
            le_antisymm (ciSup_le fun Q ↦ by by_cases hx : x ∈ cs Q.1 <;> simp [hx])
              ((Set.indicator_of_mem hxR _).symm.trans_le (le_ciSup (f := fun Q : R.dyadicHit E ↦
                Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ)) x) ⟨1, by
                  rintro _ ⟨Q, rfl⟩; by_cases hx : (x ∈ cs Q.1) <;> simp [hx]⟩
                ⟨R, R.self_mem_dyadicDecomp, hRE⟩))
          dsimp only; rw [hsup, one_mul, logb_div_eq R.side_pos.ne' hpos.ne']; ring)
    rw [integral_tsum (fun Q ↦ (stronglyMeasurable_const.indicator
          Q.1.measurableSet).aestronglyMeasurable) (by
        rw [show (∑' Q : R.dyadicHit E, ∫⁻ x in cs R,
            ‖Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ)) x‖ₑ ∂volume) =
            ∑' Q : R.dyadicHit E, ENNReal.ofReal Q.1.vol from tsum_congr fun Q ↦ by
          rw [show (fun x ↦ ‖Set.indicator (cs Q.1) (fun _ ↦ (1 : ℝ)) x‖ₑ) = Set.indicator (cs Q.1)
                (fun _ ↦ (1 : ℝ≥0∞)) from funext fun x ↦ by by_cases hx : x ∈ cs Q.1 <;> simp [hx],
            setLIntegral_indicator Q.1.measurableSet, lintegral_const, one_mul,
            Measure.restrict_apply_univ, inter_eq_left.mpr (Cube.subset_of_mem_dyadicDecomp Q.2.1),
            Cube.volume_eq]]; exact hsum_D.tsum_ofReal_ne_top),
      tsum_congr fun Q ↦ by rw [setIntegral_indicator Q.1.measurableSet, setIntegral_const,
        Measure.real_def, inter_eq_right.mpr (Cube.subset_of_mem_dyadicDecomp Q.2.1),
        Q.1.toReal_volume_eq, smul_eq_mul, mul_one],
      integral_congr_ae hLHS, integral_add hint (integrableOn_const R.volume_ne_top),
      setIntegral_const, Measure.real_def, R.toReal_volume_eq, smul_eq_mul,
      summation_identity_real R hE hsum_D, maximalFree_scaled_split R E,
      hsum_F.tsum_add ((summable_vol_maximalFree R hE hRE).mul_right _), tsum_mul_right,
      tsum_vol_maximalFree R hE hRE]
    have := (entropy_sum_dist_two_sided R hE hRE hint).2
    rw [mul_sub, mul_comm (boundaryLogConst d) R.vol] at *; linarith
  · have _ : IsEmpty (R.dyadicHit E) := ⟨fun Q ↦ hRE (by
      obtain ⟨e, heQ, heE⟩ := Q.2.2; exact ⟨e, Cube.subset_of_mem_dyadicDecomp Q.2.1 heQ, heE⟩)⟩
    simp [tsum_empty]

end LogarithmicCarleson

end Papers.arxiv_2407_03675
