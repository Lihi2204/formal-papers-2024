module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Krattenthaler
public import PaperLib.Combinatorics.Enumerative.Narayana
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Papers.arxiv_2405_08133.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.Finset.Prod
import Papers.arxiv_2405_08133.CatalanGF
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Combinatorics.NoncrossingPartition.Catalan
import TauCeti.Combinatorics.NoncrossingPartition.Narayana

/-!
# Narayana Combinatorics, Generating Function, and Critical-Point Geometry

Combinatorial and analytic foundation for Example `eg:Narayana` (`arXiv:2405.08133`), proved under
standard Lean axioms.

## Main declarations
- Combinatorics: `dyckPeakCount`, `card_peakFinset_{zero,add,nest}`,
  `dyckPeakCount_eq_narayanaNumber`, `narayanaNumber_fig_witness`.
- Generating function & series: `narayanaRadicand`, `narayanaGF`, `narayanaPrimitiveGF`,
  `narayanaCrit{P,Q}`, `narayanaGF_{zero,eq_sub_sqrt_div,quadratic,ne_zero}`,
  `narayanaGF_eq_one_div_one_sub_primitive`, `hasSum_narayanaGF`, `narayanaGF_crit`,
  `analyticOnNhd_narayanaGF`, `bivarCoeff_narayanaGF`.
- Geometry & slit: `narayanaRadicand_mem_slitPlane`, `narayanaGF_{denom_ne_zero,mem_slitPlane}`,
  `partial{X,Y,XX,XY,YY}_narayanaRadicand`, `chi1/chi2/saddleM_narayanaRadicand`,
  `narayanaRadicand_{no_nonsmooth,unique_crit,pos_on_unitSquare,strictly_minimal}`,
  `smoothMinimalCritical_narayanaRadicand`.

## Source correspondence
- Example `eg:Narayana` (`FPSAC-Logarithmic-arXiv.tex`, L198–218) and `fig:NarayanaNumberRing`
  (`Narayana-and-NumberRings.pdf`).

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2405_08133

open Complex DyckStep Finset Metric PaperLib Polynomial Topology
open scoped Nat

/-! ### 1. Dyck-Word Peak Counting and Narayana Numbers -/

/-- Number of Dyck words of semilength `n` having exactly `s` peaks. -/
def dyckPeakCount (n s : ℕ) : ℕ :=
  #{d : {d : DyckWord // d.semilength = n} | d.1.peakFinset.card = s}
theorem dyckPeakCount_def : dyckPeakCount = fun n s ↦
    #{d : {d : DyckWord // d.semilength = n} | d.1.peakFinset.card = s} := by rfl
@[simp] theorem dyckPeakCount_apply (n s : ℕ) : dyckPeakCount n s =
    #{d : {d : DyckWord // d.semilength = n} | d.1.peakFinset.card = s} := by rfl
/-- The empty Dyck word has zero peaks. -/
theorem card_peakFinset_zero : (0 : DyckWord).peakFinset.card = 0 :=
  card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
    rw [DyckWord.mem_peakFinset, DyckWord.isPeak_def] at hk
    exact absurd hk.1 (by change ([] : List DyckStep)[k]? ≠ some U; simp)
private lemma toList_getElem?_last {p : DyckWord} (hp : p.toList ≠ []) :
    p.toList[p.toList.length - 1]? = some D := by
  rw [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_iff.mpr hp) Nat.zero_lt_one)]
  simpa [List.getLast_eq_getElem] using congrArg some (DyckWord.getLast_eq_D p hp)
/-- Peak counts are additive under concatenation of Dyck words. -/
theorem card_peakFinset_add (p q : DyckWord) :
    (p + q).peakFinset.card = p.peakFinset.card + q.peakFinset.card := by
  have hisPeak : ∀ k, (p + q).IsPeak k ↔
      p.IsPeak k ∨ (p.toList.length ≤ k ∧ q.IsPeak (k - p.toList.length)) := fun k ↦ by
    simp only [DyckWord.isPeak_def]
    change (p.toList ++ q.toList)[k]? = some U ∧ (p.toList ++ q.toList)[k + 1]? = some D ↔ _
    rcases lt_or_ge k p.toList.length with hk | hk
    · rcases eq_or_lt_of_le (show k + 1 ≤ p.toList.length from hk) with _ | hlt
      · rw [List.getElem?_append_left hk, show k = p.toList.length - 1 by omega,
          toList_getElem?_last fun h ↦ by simp [h] at hk]
        simp [show ¬ p.toList.length ≤ p.toList.length - 1 by omega]
      · rw [List.getElem?_append_left hk, List.getElem?_append_left hlt]
        simp [show ¬ p.toList.length ≤ k by omega]
    · rw [List.getElem?_append_right hk, List.getElem?_append_right (by omega)]
      simp [hk, show k + 1 - p.toList.length = k - p.toList.length + 1 by omega]
  let sh : ℕ ↪ ℕ := ⟨(· + p.toList.length), fun _ _ h ↦ Nat.add_right_cancel h⟩
  have hsh (a) : sh a = a + p.toList.length := rfl
  rw [show (p + q).peakFinset = p.peakFinset ∪ q.peakFinset.map sh by
    ext k; simp only [DyckWord.mem_peakFinset, mem_union, mem_map, hisPeak, hsh]
    exact ⟨fun h ↦ h.imp id fun ⟨hk, hq⟩ ↦ ⟨k - p.toList.length, hq, Nat.sub_add_cancel hk⟩,
      fun h ↦ h.imp id fun ⟨_, hj, hjk⟩ ↦ hjk ▸ ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩⟩,
    card_union_of_disjoint (disjoint_left.mpr fun k hkp hkq ↦ by
      rw [DyckWord.mem_peakFinset] at hkp; obtain ⟨_, _, rfl⟩ := mem_map.mp hkq
      have := hkp.add_one_lt_length; rw [hsh] at this; omega), card_map]
/-- Nesting a Dyck word creates `1` peak when empty and preserves the peak count otherwise. -/
theorem card_peakFinset_nest (p : DyckWord) :
    p.nest.peakFinset.card = if p = 0 then 1 else p.peakFinset.card := by
  by_cases hp : p = 0
  · subst hp; rw [show (0 : DyckWord).nest.peakFinset = {0} by
      ext k; rw [DyckWord.mem_peakFinset, DyckWord.isPeak_def, mem_singleton]
      change ([U, D] : List DyckStep)[k]? = some U ∧ ([U, D] : List DyckStep)[k + 1]? = some D ↔
        k = 0; cases k with | zero => simp | succ m => cases m <;> simp]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    have hp_ne := DyckWord.toList_ne_nil.mpr hp; have hlen := List.length_pos_iff.mpr hp_ne
    let sh : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h ↦ Nat.add_right_cancel h⟩
    have hsh (a) : sh a = a + 1 := rfl
    rw [show p.nest.peakFinset = p.peakFinset.map sh by
      ext k; simp only [DyckWord.mem_peakFinset, mem_map, DyckWord.isPeak_def, hsh]
      change (U :: (p.toList ++ [D]))[k]? = some U ∧ (U :: (p.toList ++ [D]))[k + 1]? = some D ↔
        ∃ a, (p.toList[a]? = some U ∧ p.toList[a + 1]? = some D) ∧ a + 1 = k
      cases k with
      | zero => rw [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_append_left
          hlen, List.getElem?_eq_getElem hlen, ← List.head_eq_getElem_zero hp_ne,
          DyckWord.head_eq_U p hp_ne]; simp
      | succ m =>
        simp only [List.getElem?_cons_succ, Nat.add_right_cancel_iff, exists_eq_right]
        rcases lt_or_ge m p.toList.length with hm | hm
        · rcases eq_or_lt_of_le (show m + 1 ≤ p.toList.length from hm) with _ | hlt
          · rw [List.getElem?_append_left hm, show m = p.toList.length - 1 by omega,
              toList_getElem?_last hp_ne]; simp
          · rw [List.getElem?_append_left hm, List.getElem?_append_left hlt]
        · rw [List.getElem?_append_right hm, List.getElem?_eq_none hm]
          rcases eq_or_lt_of_le hm with rfl | hgt; · simp
          · simp [List.getElem?_eq_none (show ([D] : List DyckStep).length ≤ m - p.toList.length by
              simp; omega)], card_map]
private noncomputable def dyckPeakPoly (n : ℕ) : Polynomial ℕ :=
  ∑ d : {d : DyckWord // d.semilength = n}, X ^ d.1.peakFinset.card
private lemma sum_semilength_zero {M : Type*} [AddCommMonoid M]
    (f : {d : DyckWord // d.semilength = 0} → M) : ∑ d, f d = f ⟨0, DyckWord.semilength_zero⟩ := by
  let _ : Unique {d : DyckWord // d.semilength = 0} := ⟨⟨⟨0, DyckWord.semilength_zero⟩⟩,
    fun ⟨d, hd⟩ ↦ Subtype.ext <| DyckWord.toList_eq_nil.mp <| List.eq_nil_of_length_eq_zero <| by
      rw [← d.two_mul_semilength_eq_length, hd]⟩
  exact Fintype.sum_unique f
private lemma dyckPeakPoly_succ (n : ℕ) : dyckPeakPoly (n + 1) = ∑ i ∈ range (n + 1),
    (if i = 0 then X else dyckPeakPoly i) * dyckPeakPoly (n - i) := by
  have hne0 (d : {d : DyckWord // d.semilength = n + 1}) : d.1 ≠ 0 := fun h0 ↦ by
    have := d.2; rw [h0, DyckWord.semilength_zero] at this; omega
  let e : {d : DyckWord // d.semilength = n + 1} ≃ Σ i : Fin (n + 1),
      {a : DyckWord // a.semilength = i.1} × {b : DyckWord // b.semilength = n - i.1} :=
    { toFun := fun d ↦
        have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one (hne0 d)
        ⟨⟨d.1.insidePart.semilength, by have := d.2; omega⟩,
          ⟨d.1.insidePart, rfl⟩, ⟨d.1.outsidePart, by have := d.2; dsimp; omega⟩⟩
      invFun := fun ⟨_, a, b⟩ ↦ ⟨a.1.nest + b.1, by
        rw [DyckWord.semilength_add, DyckWord.semilength_nest, a.2, b.2]; omega⟩
      left_inv := fun d ↦ Subtype.ext <| DyckWord.nest_insidePart_add_outsidePart (hne0 d)
      right_inv := fun ⟨⟨_, _⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        dsimp only at ha hb ⊢; subst ha
        have hin : (a.nest + b).insidePart = a :=
          (DyckWord.insidePart_add DyckWord.nest_ne_zero (p := a.nest) (q := b)).trans
            DyckWord.insidePart_nest
        have hout : (a.nest + b).outsidePart = b := by
          rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]
        refine Sigma.ext (by ext; simp [hin]) ?_; generalize_proofs h1 h2 h3; revert h1 h2 h3
        generalize (a.nest + b).insidePart = a' at hin ⊢
        generalize (a.nest + b).outsidePart = b' at hout ⊢; subst hin; subst hout; intros; rfl }
  rw [dyckPeakPoly, Fintype.sum_equiv e _ (fun x ↦ X ^ (x.2.1.1.nest + x.2.2.1).peakFinset.card)
    (fun d ↦ by simp [e, DyckWord.nest_insidePart_add_outsidePart (hne0 d)]), Fintype.sum_sigma,
    Fin.sum_univ_eq_sum_range fun k ↦ ∑ y : {a : DyckWord // a.semilength = k} ×
      {b : DyckWord // b.semilength = n - k}, X ^ (y.1.1.nest + y.2.1).peakFinset.card]
  refine sum_congr rfl fun i _ ↦ ?_; rw [Fintype.sum_prod_type]
  simp_rw [card_peakFinset_add, pow_add, ← mul_sum, ← sum_mul]; congr 1
  by_cases hi0 : i = 0
  · subst hi0; simp [sum_semilength_zero, card_peakFinset_nest]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0, dyckPeakPoly]
    exact sum_congr rfl fun a _ ↦ by rw [card_peakFinset_nest, ite_eq_right_iff.mpr fun h0 ↦
      absurd (by rw [← a.2, h0, DyckWord.semilength_zero]) hi0]
private noncomputable def ncPeakPoly {α : Type*} [LinearOrder α] (s : Finset α) : Polynomial ℕ :=
  ∑ P : TauCeti.NoncrossingPartition s, X ^ P.1.parts.card
private lemma ncPeakPoly_fin_succ (n : ℕ) :
    ncPeakPoly (univ : Finset (Fin (n + 1))) = ∑ i ∈ range (n + 1),
      (if i = 0 then X else ncPeakPoly (univ : Finset (Fin i))) *
        ncPeakPoly (univ : Finset (Fin (n - i))) := by
  let s : Finset (Fin (n + 1)) := univ; have hs : s.Nonempty := ⟨0, mem_univ _⟩
  have hcard (u : Finset (Fin (n + 1))) : ncPeakPoly u = ncPeakPoly (univ : Finset (Fin u.card)) :=
    TauCeti.NoncrossingPartition.sum_comp_card_parts_eq_of_card_eq (by simp) _
  have haux (t : Finset (Fin (n + 1))) (m : Fin (n + 1)) (hm : t.Nonempty → m ∈ t) :
      ∑ P : TauCeti.NoncrossingPartition t, X * ∏ B ∈ P.1.parts with m ∉ B, X =
        if t.card = 0 then X else ncPeakPoly t := by
    by_cases ht : t.card = 0
    · obtain rfl := card_eq_zero.mp ht; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, ncPeakPoly]
      exact sum_congr rfl fun P _ ↦ by
        have hp := P.1.prod_parts_eq_mul_prod_filter_notMem
          (hm (card_pos.mp (Nat.pos_of_ne_zero ht))) fun _ ↦ (X : Polynomial ℕ)
        rw [prod_const] at hp; exact hp.symm
  have hrec := TauCeti.NoncrossingPartition.sum_mul_prod_eq_sum_mul_sum
    (M := Polynomial ℕ) hs (fun _ ↦ X) (fun _ ↦ X)
  rw [haux s (s.min' hs) fun _ ↦ s.min'_mem hs,
    ite_eq_right_iff.mpr fun h ↦ absurd h hs.card_pos.ne'] at hrec
  have hfilt : ∀ x ∈ s, (∑ L : TauCeti.NoncrossingPartition {y ∈ s | y < x},
        X * ∏ B ∈ L.1.parts with s.min' hs ∉ B, X) *
      (∑ R : TauCeti.NoncrossingPartition {y ∈ s | x < y}, ∏ B ∈ R.1.parts, X) =
      (if #{y ∈ s | y < x} = 0 then X else ncPeakPoly (univ : Finset (Fin #{y ∈ s | y < x}))) *
        ncPeakPoly (univ : Finset (Fin #{y ∈ s | x < y})) := fun x _ ↦
    congrArg₂ (· * ·) (by
      rw [haux _ _ fun ⟨y, hy⟩ ↦ mem_filter.mpr ⟨s.min'_mem hs,
        (s.min'_le y (mem_filter.mp hy).1).trans_lt (mem_filter.mp hy).2⟩]
      split_ifs; · rfl
      exact hcard _)
      (by rw [show (∑ R : TauCeti.NoncrossingPartition {y ∈ s | x < y}, ∏ B ∈ R.1.parts, X) =
            ncPeakPoly {y ∈ s | x < y} by simp [ncPeakPoly]]; exact hcard _)
  have hsum := sum_card_filter_lt_card_filter_gt s fun i j ↦
    (if i = 0 then X else ncPeakPoly (univ : Finset (Fin i))) * ncPeakPoly (univ : Finset (Fin j))
  rw [show #s = n + 1 by simp [s], Nat.add_sub_cancel] at hsum
  rw [hrec, sum_congr rfl hfilt, hsum]
private lemma dyckPeakPoly_eq_ncPeakPoly (n : ℕ) :
    dyckPeakPoly n = ncPeakPoly (univ : Finset (Fin n)) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
    cases n with
    | zero => rw [dyckPeakPoly, sum_semilength_zero, card_peakFinset_zero, pow_zero, ncPeakPoly,
        Fintype.sum_unique, Finpartition.parts_eq_empty_iff.mpr
          (rfl : (univ : Finset (Fin 0)) = ∅)]; simp
    | succ m =>
      rw [dyckPeakPoly_succ, ncPeakPoly_fin_succ]
      refine sum_congr rfl fun i hi ↦ congrArg₂ (· * ·) ?_
        (ih (m - i) (by have := mem_range.mp hi; omega))
      by_cases hi0 : i = 0; · simp [hi0]
      · simp only [hi0, ↓reduceIte]; exact ih i (mem_range.mp hi)
/-- The number of Dyck words of semilength `n` with `s` peaks equals `Nat.narayanaNumber n s`. -/
theorem dyckPeakCount_eq_narayanaNumber (n s : ℕ) : dyckPeakCount n s = Nat.narayanaNumber n s := by
  have hcoeff : ∀ {α : Type} [Fintype α] (f : α → ℕ),
      (∑ a : α, (X : Polynomial ℕ) ^ f a).coeff s = #{a : α | f a = s} := fun f ↦ by
    rw [finsetSum_coeff, card_filter]; exact sum_congr rfl fun a _ ↦ by
      rw [coeff_X_pow]; by_cases h : f a = s <;> [simp [h]; simp [h, Ne.symm h]]
  have h := congrArg (fun P : Polynomial ℕ ↦ P.coeff s) (dyckPeakPoly_eq_ncPeakPoly n)
  rw [dyckPeakPoly, ncPeakPoly, hcoeff, hcoeff, ← dyckPeakCount_apply] at h
  simpa using h.trans
    (Nat.narayanaNumber_eq_card_noncrossingPartition (univ : Finset (Fin n)) s).symm
/-- Concrete witness for `fig:NarayanaNumberRing` (`n = 7, s = 4`): `N(7, 4) = 175`. -/
theorem narayanaNumber_fig_witness :
    Nat.narayanaNumber 7 4 = 175 ∧ ∃ d : DyckWord, d.semilength = 7 ∧ d.peakFinset.card = 4 := by
  let u : DyckWord := (0 : DyckWord).nest
  refine ⟨by norm_num [Nat.narayanaNumber_def, Nat.choose], (u + u.nest + u.nest).nest + u,
    by simp [u, DyckWord.semilength_add, DyckWord.semilength_nest, DyckWord.semilength_zero],
    by simp [u, card_peakFinset_add, card_peakFinset_nest, DyckWord.nest_ne_zero,
      show u + u.nest + u.nest ≠ 0 from fun h ↦ by
        have := congrArg DyckWord.semilength h; simp [u, DyckWord.semilength_add,
          DyckWord.semilength_nest, DyckWord.semilength_zero] at this]⟩

/-! ### 2. Narayana Radicand, Analytic Generating Function, and Functional Equations -/

/-- Quadratic radicand `H(z, t) = (1 + z - t z)^2 - 4 z` of Example `eg:Narayana`. -/
def narayanaRadicand (z t : ℂ) : ℂ := (1 + z - t * z) ^ 2 - 4 * z
theorem narayanaRadicand_def : narayanaRadicand = fun z t ↦ (1 + z - t * z) ^ 2 - 4 * z := by rfl
@[simp] theorem narayanaRadicand_apply (z t : ℂ) :
    narayanaRadicand z t = (1 + z - t * z) ^ 2 - 4 * z := by rfl
/-- Analytic bivariate Narayana generating function `N(z, t) = 2 / (1 + z - t z + √H(z, t))`. -/
noncomputable def narayanaGF (z t : ℂ) : ℂ :=
  2 / (1 + z - t * z + (narayanaRadicand z t) ^ (1 / 2 : ℂ))
theorem narayanaGF_def : narayanaGF = fun z t ↦
    2 / (1 + z - t * z + (narayanaRadicand z t) ^ (1 / 2 : ℂ)) := by rfl
@[simp] theorem narayanaGF_apply (z t : ℂ) :
    narayanaGF z t = 2 / (1 + z - t * z + (narayanaRadicand z t) ^ (1 / 2 : ℂ)) := by rfl
/-- Generating function `P(z, t) = t z + z (N(z, t) - 1)` of primitive Dyck paths. -/
noncomputable def narayanaPrimitiveGF (z t : ℂ) : ℂ := t * z + z * (narayanaGF z t - 1)
theorem narayanaPrimitiveGF_def :
    narayanaPrimitiveGF = fun z t ↦ t * z + z * (narayanaGF z t - 1) := by rfl
@[simp] theorem narayanaPrimitiveGF_apply (z t : ℂ) :
    narayanaPrimitiveGF z t = t * z + z * (narayanaGF z t - 1) := by rfl
/-- Critical `z`-coordinate `p(ℓ) = (1 - 1 / ℓ)^2` for direction `(ℓ, 1)` (`1 < ℓ`). -/
noncomputable def narayanaCritP (ell : ℝ) : ℝ := (1 - 1 / ell) ^ 2
theorem narayanaCritP_def : narayanaCritP = fun ell ↦ (1 - 1 / ell) ^ 2 := by rfl
@[simp] theorem narayanaCritP_apply (ell : ℝ) : narayanaCritP ell = (1 - 1 / ell) ^ 2 := by rfl
/-- Critical `t`-coordinate `q(ℓ) = 1 / (ℓ - 1)^2` for direction `(ℓ, 1)` (`1 < ℓ`). -/
noncomputable def narayanaCritQ (ell : ℝ) : ℝ := 1 / (ell - 1) ^ 2
theorem narayanaCritQ_def : narayanaCritQ = fun ell ↦ 1 / (ell - 1) ^ 2 := by rfl
@[simp] theorem narayanaCritQ_apply (ell : ℝ) : narayanaCritQ ell = 1 / (ell - 1) ^ 2 := by rfl
private lemma sqrt_narayanaRadicand_sq (z t : ℂ) :
    ((narayanaRadicand z t) ^ (1 / 2 : ℂ)) ^ 2 = (1 + z - t * z) ^ 2 - 4 * z := by
  rw [one_div, Complex.cpow_ofNat_inv_pow, narayanaRadicand_apply]
/-- At `z = 0`, `narayanaGF 0 t = 1` for every `t : ℂ`. -/
theorem narayanaGF_zero (t : ℂ) : narayanaGF 0 t = 1 := by simp; norm_num
/-- Rationalized form `N(z, t) = (1 + z - t z - √H(z, t)) / (2 z)` for `z ≠ 0`. -/
theorem narayanaGF_eq_sub_sqrt_div {z t : ℂ} (hz : z ≠ 0)
    (hd : 1 + z - t * z + (narayanaRadicand z t) ^ (1 / 2 : ℂ) ≠ 0) :
    narayanaGF z t = (1 + z - t * z - (narayanaRadicand z t) ^ (1 / 2 : ℂ)) / (2 * z) := by
  rw [narayanaGF_apply, div_eq_div_iff hd (mul_ne_zero two_ne_zero hz)]
  linear_combination sqrt_narayanaRadicand_sq z t
/-- Quadratic functional equation `z N(z, t)^2 - (1 + z - t z) N(z, t) + 1 = 0`. -/
theorem narayanaGF_quadratic {z t : ℂ}
    (hd : 1 + z - t * z + (narayanaRadicand z t) ^ (1 / 2 : ℂ) ≠ 0) :
    z * (narayanaGF z t) ^ 2 - (1 + z - t * z) * narayanaGF z t + 1 = 0 := by
  rw [narayanaGF_apply]
  set d := 1 + z - t * z + (narayanaRadicand z t) ^ (1 / 2 : ℂ)
  field_simp [hd]; dsimp [d]; linear_combination sqrt_narayanaRadicand_sq z t
/-- `narayanaGF z t ≠ 0` whenever its denominator is nonzero. -/
theorem narayanaGF_ne_zero {z t : ℂ}
    (hd : 1 + z - t * z + (narayanaRadicand z t) ^ (1 / 2 : ℂ) ≠ 0) :
    narayanaGF z t ≠ 0 := narayanaGF_apply z t ▸ div_ne_zero two_ne_zero hd
/-- Symbolic-method relation `N(z, t) = 1 / (1 - P(z, t))` from Example `eg:Narayana`. -/
theorem narayanaGF_eq_one_div_one_sub_primitive {z t : ℂ}
    (hd : 1 + z - t * z + (narayanaRadicand z t) ^ (1 / 2 : ℂ) ≠ 0) :
    narayanaGF z t = 1 / (1 - narayanaPrimitiveGF z t) := by
  have hm : narayanaGF z t * (1 - narayanaPrimitiveGF z t) = 1 := by
    rw [narayanaPrimitiveGF_apply]; linear_combination -narayanaGF_quadratic hd
  exact (eq_div_iff fun h0 ↦ zero_ne_one (by rw [h0, mul_zero] at hm; exact hm)).mpr hm

/-! ### 3. Row Polynomials, Global Series Convergence, and Slit-Plane Containment -/

private lemma ell_ne0 {ell : ℝ} (h : 1 < ell) : (ell : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
private lemma ell1_ne0 {ell : ℝ} (h : 1 < ell) : (ell : ℂ) - 1 ≠ 0 := by
  exact_mod_cast (show ell - 1 ≠ 0 by linarith)
private def narayanaRowC (n : ℕ) (t : ℂ) : ℂ :=
  ∑ s ∈ range (n + 1), (Nat.narayanaNumber n s : ℂ) * t ^ s
private def narayanaRowR (n : ℕ) (y : ℝ) : ℝ :=
  ∑ s ∈ range (n + 1), (Nat.narayanaNumber n s : ℝ) * y ^ s
private lemma narayanaRowC_ofReal (n : ℕ) (y : ℝ) :
    narayanaRowC n (y : ℂ) = (narayanaRowR n y : ℂ) := by simp [narayanaRowC, narayanaRowR]
private lemma narayanaCritP_pos {ell : ℝ} (h : 1 < ell) : 0 < narayanaCritP ell :=
  narayanaCritP_apply ell ▸ sq_pos_of_pos (sub_pos.mpr <| (div_lt_one (by linarith)).mpr h)
private lemma narayanaCritQ_pos {ell : ℝ} (h : 1 < ell) : 0 < narayanaCritQ ell :=
  narayanaCritQ_apply ell ▸ div_pos one_pos (sq_pos_of_pos (by linarith))
private lemma narayanaRowC_eq_eval (n : ℕ) (t : ℂ) :
    narayanaRowC n t = (dyckPeakPoly n).eval₂ (Nat.castRingHom ℂ) t := by
  rw [dyckPeakPoly_eq_ncPeakPoly, ncPeakPoly]; change _ = (eval₂RingHom (Nat.castRingHom ℂ) t) _
  rw [map_sum]; simp_rw [map_pow, coe_eval₂RingHom, eval₂_X]
  rw [TauCeti.NoncrossingPartition.sum_comp_card_parts_eq_sum_range, card_univ, Fintype.card_fin,
    narayanaRowC]
  exact sum_congr rfl fun s _ ↦ by
    have hc := Nat.narayanaNumber_eq_card_noncrossingPartition (univ : Finset (Fin n)) s
    simp only [card_univ, Fintype.card_fin] at hc; rw [← hc, nsmul_eq_mul]
private lemma narayanaRowC_succ (n : ℕ) (t : ℂ) :
    narayanaRowC (n + 1) t = (t - 1) * narayanaRowC n t +
      ∑ i ∈ range (n + 1), narayanaRowC i t * narayanaRowC (n - i) t := by
  rw [narayanaRowC_eq_eval, dyckPeakPoly_succ]; change (eval₂RingHom (Nat.castRingHom ℂ) t) _ = _
  rw [map_sum]; simp_rw [map_mul]; rw [sum_range_succ', sum_range_succ']
  simp only [↓reduceIte, Nat.sub_zero, coe_eval₂RingHom, eval₂_X, ← narayanaRowC_eq_eval,
    show narayanaRowC 0 t = 1 by simp [narayanaRowC, Nat.narayanaNumber_zero_zero], one_mul,
    Nat.succ_ne_zero]; ring
private lemma norm_narayanaTerm_le {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell) (n : ℕ) :
    ‖narayanaRowC n t * z ^ n‖ ≤ narayanaRowR n (narayanaCritQ ell) * (narayanaCritP ell) ^ n := by
  have hq := (narayanaCritQ_pos hell).le; rw [norm_mul, norm_pow]
  exact mul_le_mul ((norm_sum_le _ _).trans <| sum_le_sum fun s _ ↦ by
    rw [norm_mul, Complex.norm_natCast, norm_pow]; gcongr)
    (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity) (sum_nonneg fun _ _ ↦ by positivity)
private lemma eq_ofReal_of_norm_le_of_re_eq {w : ℂ} {r : ℝ} (hn : ‖w‖ ≤ r) (hr : w.re = r) :
    w = (r : ℂ) := Complex.ext hr <| by
  have h1 := pow_le_pow_left₀ (norm_nonneg w) hn 2
  rw [Complex.sq_norm, Complex.normSq_apply, hr] at h1; simp; nlinarith [sq_nonneg w.im]
private lemma summable_narayanaRowR_crit {ell : ℝ} (hell : 1 < ell) :
    Summable (fun n : ℕ ↦ narayanaRowR n (narayanaCritQ ell) * (narayanaCritP ell) ^ n) := by
  set p := narayanaCritP ell; set q := narayanaCritQ ell; set L := ell / (ell - 1)
  have hp0 := narayanaCritP_pos hell; have hq0 := narayanaCritQ_pos hell
  let u : ℕ → ℝ := fun n ↦ narayanaRowR n q * p ^ n
  have hu0 : ∀ n, 0 ≤ u n := fun n ↦ mul_nonneg (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hu0' : u 0 = 1 := by simp [u, narayanaRowR, Nat.narayanaNumber_zero_zero]
  have hu_succ : ∀ n, u (n + 1) =
      p * q * u n + p * ∑ i ∈ range n, u (i + 1) * u (n - (i + 1)) := fun n ↦ by
    have hc := narayanaRowC_succ n (q : ℂ); simp_rw [narayanaRowC_ofReal] at hc
    rw [sum_range_succ', show narayanaRowR 0 q = 1 by
      simp [narayanaRowR, Nat.narayanaNumber_zero_zero], Nat.sub_zero, ofReal_one, one_mul] at hc
    have hre := congrArg Complex.re hc; simp only [ofReal_re, add_re, mul_re, sub_re, one_re,
      ofReal_im, sub_zero, mul_zero, re_sum] at hre
    simp only [u]
    rw [show narayanaRowR (n + 1) q = q * narayanaRowR n q +
      ∑ x ∈ range n, narayanaRowR (x + 1) q * narayanaRowR (n - (x + 1)) q by linarith,
      add_mul, pow_succ]
    congr 1; · ring
    rw [sum_mul, mul_sum]; exact sum_congr rfl fun i hi ↦ by
      rw [← show p ^ (i + 1) * p ^ (n - (i + 1)) = p ^ n by
        rw [← pow_add]; congr 1; have := mem_range.mp hi; omega]; ring
  have hL_eq : 1 + p * q * L + p * (L - 1) * L = L := by
    simp only [p, q, L, narayanaCritP_apply, narayanaCritQ_apply]
    field_simp [show ell ≠ 0 by linarith, show ell - 1 ≠ 0 by linarith]; ring
  have hbound : ∀ M : ℕ, ∑ n ∈ range (M + 1), u n ≤ L := fun M ↦ by
    induction M with
    | zero => simpa [hu0'] using (one_le_div (show 0 < ell - 1 by linarith)).mpr (by linarith)
    | succ M ih =>
      set S := ∑ n ∈ range (M + 1), u n
      have hS_ge : 1 ≤ S := hu0' ▸ single_le_sum (fun n _ ↦ hu0 n) (mem_range.mpr (by omega))
      have hsplit : ∑ n ∈ range (M + 2), u n = 1 + p * q * S +
          p * ∑ n ∈ range (M + 1), ∑ i ∈ range n, u (i + 1) * u (n - (i + 1)) := by
        rw [sum_range_succ', hu0', add_comm, sum_congr rfl fun n _ ↦ hu_succ n,
          sum_add_distrib, ← mul_sum, ← mul_sum]; ring
      have hdouble : ∑ n ∈ range (M + 1), ∑ i ∈ range n, u (i + 1) * u (n - (i + 1)) ≤
          (S - 1) * S := by
        rw [show S - 1 = ∑ a ∈ range M, u (a + 1) by linarith [sum_range_succ' u M, hu0'],
          sum_mul_sum, ← sum_product',
          ← sum_sigma (range (M + 1)) range (fun x ↦ u (x.2 + 1) * u (x.1 - (x.2 + 1))),
          ← sum_image (f := fun ab : ℕ × ℕ ↦ u (ab.1 + 1) * u ab.2)
            (g := fun x : Σ _ : ℕ, ℕ ↦ (x.2, x.1 - (x.2 + 1))) fun x hx y hy hxy ↦ by
            simp only [mem_coe, mem_sigma, mem_range] at hx hy; simp only [Prod.mk.injEq] at hxy
            exact Sigma.ext (by omega) (heq_of_eq hxy.1)]
        exact sum_le_sum_of_subset_of_nonneg (fun _ hab ↦ by
          obtain ⟨_, hx, rfl⟩ := mem_image.mp hab; simp only [mem_sigma, mem_range] at hx
          simp only [mem_product, mem_range]; omega) fun _ _ _ ↦ mul_nonneg (hu0 _) (hu0 _)
      have : (S - 1) * S ≤ (L - 1) * L := by nlinarith
      rw [hsplit]; nlinarith [hL_eq, mul_le_mul_of_nonneg_left ih (mul_nonneg hp0.le hq0.le)]
  exact summable_of_sum_range_le (c := L) hu0 fun
    | 0 => by simpa using div_nonneg (show (0 : ℝ) ≤ ell by linarith) (by linarith)
    | m + 1 => hbound m
private noncomputable def narayanaSeriesVal (z t : ℂ) : ℂ := ∑' n : ℕ, narayanaRowC n t * z ^ n
private lemma narayanaSeries_quad_of_summable {z t : ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖narayanaRowC n t * z ^ n‖)) :
    z * (narayanaSeriesVal z t) ^ 2 - (1 + z - t * z) * narayanaSeriesVal z t + 1 = 0 := by
  have hsh : HasSum (fun n ↦ narayanaRowC (n + 1) t * z ^ (n + 1)) (narayanaSeriesVal z t - 1) := by
    simpa [narayanaSeriesVal, sum_range_one, narayanaRowC, Nat.narayanaNumber_zero_zero]
      using (hasSum_nat_add_iff' 1).mpr ha.of_norm.hasSum
  have hr := (ha.of_norm.hasSum.mul_left (z * (t - 1))).add
    ((hasSum_sum_range_mul_of_summable_norm ha ha).mul_left z)
  have hu := hsh.unique (hr.congr_fun fun n ↦ by
    rw [narayanaRowC_succ, show ∑ i ∈ range (n + 1),
        (narayanaRowC i t * z ^ i) * (narayanaRowC (n - i) t * z ^ (n - i)) =
        (∑ i ∈ range (n + 1), narayanaRowC i t * narayanaRowC (n - i) t) * z ^ n by
      rw [sum_mul]; exact sum_congr rfl fun i hi ↦ by
        rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))],
      pow_succ]; ring)
  rw [narayanaSeriesVal] at hu ⊢; linear_combination -hu
private lemma summable_norm_narayanaRowC {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell) :
    Summable (fun n : ℕ ↦ ‖narayanaRowC n t * z ^ n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_narayanaTerm_le hell hz ht)
    (summable_narayanaRowR_crit hell)
private lemma tsum_narayanaRowR_crit {ell : ℝ} (hell : 1 < ell) :
    ∑' n : ℕ, narayanaRowR n (narayanaCritQ ell) * (narayanaCritP ell) ^ n = ell / (ell - 1) := by
  set p := narayanaCritP ell; set q := narayanaCritQ ell; set S := ∑' n, narayanaRowR n q * p ^ n
  have hqC := narayanaSeries_quad_of_summable (summable_norm_narayanaRowC hell
    (by rw [norm_real, Real.norm_of_nonneg (narayanaCritP_pos hell).le])
    (by rw [norm_real, Real.norm_of_nonneg (narayanaCritQ_pos hell).le]))
  rw [show narayanaSeriesVal (p : ℂ) (q : ℂ) = (S : ℂ) by
    rw [narayanaSeriesVal, ofReal_tsum]; exact tsum_congr fun n ↦ by
      rw [narayanaRowC_ofReal]; push_cast; rfl] at hqC
  have hqR : p * S ^ 2 - (1 + p - q * p) * S + 1 = 0 := by norm_cast at hqC
  have hmul : (ell - 1) / ell * S = 1 := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [show ((ell - 1) / ell * S - 1) ^ 2 = p * S ^ 2 - (1 + p - q * p) * S + 1 by
      simp only [p, q, narayanaCritP_apply, narayanaCritQ_apply]
      field_simp [show ell ≠ 0 by linarith, show ell - 1 ≠ 0 by linarith]; ring, hqR]
  exact (eq_div_iff (show ell - 1 ≠ 0 by linarith)).mpr <| by
    field_simp [show ell ≠ 0 by linarith] at hmul; linarith
private lemma re_narayanaSqrtCandidate_pos {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell)
    (hne : (z, t) ≠ ((narayanaCritP ell : ℂ), (narayanaCritQ ell : ℂ))) :
    0 < (1 + z - t * z - 2 * z * narayanaSeriesVal z t).re := by
  set p := narayanaCritP ell; set q := narayanaCritQ ell
  have hp0 := narayanaCritP_pos hell; have ha := summable_norm_narayanaRowC hell hz ht
  set S' := ∑' n : ℕ, narayanaRowC (n + 1) t * z ^ (n + 1)
  have hW : 1 + z - t * z - 2 * z * narayanaSeriesVal z t = 1 - z - t * z - 2 * (z * S') := by
    rw [narayanaSeriesVal, ha.of_norm.tsum_eq_zero_add, show narayanaRowC 0 t = 1 by
      simp [narayanaRowC, Nat.narayanaNumber_zero_zero], pow_zero, mul_one]; ring
  have hS' : ‖S'‖ ≤ ell / (ell - 1) - 1 := by
    have htot := tsum_narayanaRowR_crit hell
    rw [(summable_narayanaRowR_crit hell).tsum_eq_zero_add, show narayanaRowR 0 q * p ^ 0 = 1 by
      simp [narayanaRowR, Nat.narayanaNumber_zero_zero]] at htot
    have ha1 : Summable fun n : ℕ ↦ ‖narayanaRowC (n + 1) t * z ^ (n + 1)‖ :=
      (summable_nat_add_iff 1).mpr ha
    exact (norm_tsum_le_tsum_norm ha1).trans <| (ha1.tsum_le_tsum
      (fun n ↦ norm_narayanaTerm_le hell hz ht (n + 1))
      ((summable_nat_add_iff 1).mpr (summable_narayanaRowR_crit hell))).trans_eq (by linarith)
  have hsum1 : p + p * q + 2 * (p * (ell / (ell - 1) - 1)) = 1 := by
    simp only [p, q, narayanaCritP_apply, narayanaCritQ_apply]
    field_simp [show ell ≠ 0 by linarith, show ell - 1 ≠ 0 by linarith]; ring
  have hz_re : z.re ≤ p := (re_le_norm z).trans hz
  have htz_re : (t * z).re ≤ p * q := (re_le_norm _).trans <| by
    rw [norm_mul]; exact (mul_le_mul ht hz (norm_nonneg _) (narayanaCritQ_pos hell).le).trans_eq
      (mul_comm q p)
  have hT_re : (z * S').re ≤ p * (ell / (ell - 1) - 1) :=
    (re_le_norm _).trans <| (norm_mul z S').le.trans (mul_le_mul hz hS' (norm_nonneg _) hp0.le)
  rw [hW, sub_re, sub_re, sub_re, one_re, show (2 * (z * S')).re = 2 * (z * S').re by simp]
  by_contra hle; push Not at hle
  have hz_val := eq_ofReal_of_norm_le_of_re_eq hz (by linarith)
  have htz_eq : (t * z).re = p * q := by linarith
  rw [hz_val, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at htz_eq
  exact hne (Prod.ext hz_val (eq_ofReal_of_norm_le_of_re_eq ht (by nlinarith)))
/-- `narayanaRadicand` vanishes at `(p(ℓ), q(ℓ))`. -/
theorem narayanaRadicand_crit_zero {ell : ℝ} (hell : 1 < ell) :
    narayanaRadicand (narayanaCritP ell : ℂ) (narayanaCritQ ell : ℂ) = 0 := by
  rw [narayanaRadicand_apply, narayanaCritP_apply, narayanaCritQ_apply]
  push_cast; field_simp [ell_ne0 hell, ell1_ne0 hell]; ring
private lemma sqrt_narayanaRadicand_eq {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell) :
    (narayanaRadicand z t) ^ (1 / 2 : ℂ) = 1 + z - t * z - 2 * z * narayanaSeriesVal z t := by
  by_cases hne : (z, t) = ((narayanaCritP ell : ℂ), (narayanaCritQ ell : ℂ))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    have hval : narayanaSeriesVal (narayanaCritP ell : ℂ) (narayanaCritQ ell : ℂ) =
        ((ell / (ell - 1) : ℝ) : ℂ) := by
      rw [narayanaSeriesVal, ← tsum_narayanaRowR_crit hell, ofReal_tsum]
      exact tsum_congr fun n ↦ by rw [narayanaRowC_ofReal]; push_cast; rfl
    rw [narayanaRadicand_crit_zero hell, zero_cpow (by norm_num), hval,
      narayanaCritP_apply, narayanaCritQ_apply]; push_cast
    field_simp [ell_ne0 hell, ell1_ne0 hell]; ring
  · set w := 1 + z - t * z - 2 * z * narayanaSeriesVal z t
    have hsq : narayanaRadicand z t = w ^ 2 := by
      rw [narayanaRadicand_apply]; linear_combination
        -4 * z * narayanaSeries_quad_of_summable (summable_norm_narayanaRowC hell hz ht)
    have hw : 0 < w.re := re_narayanaSqrtCandidate_pos hell hz ht hne
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hw; exact hw.false
    have harg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
    have hlog : Complex.log (w ^ 2) = 2 * Complex.log w := by
      rw [← show Complex.exp (2 * Complex.log w) = w ^ 2 by
        rw [two_mul, Complex.exp_add, Complex.exp_log hw0, sq], Complex.log_exp] <;>
        simp only [show (2 * Complex.log w).im = 2 * (Complex.log w).im by simp, log_im] <;>
        linarith [harg.1, harg.2]
    rw [hsq, cpow_def_of_ne_zero (pow_ne_zero 2 hw0), hlog,
      show 2 * Complex.log w * (1 / 2 : ℂ) = Complex.log w by ring, Complex.exp_log hw0]
/-- Away from `(p(ℓ), q(ℓ))`, `narayanaRadicand z t ∈ Complex.slitPlane` on the closed polydisc. -/
theorem narayanaRadicand_mem_slitPlane {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell)
    (hne : (z, t) ≠ ((narayanaCritP ell : ℂ), (narayanaCritQ ell : ℂ))) :
    narayanaRadicand z t ∈ Complex.slitPlane := by
  rw [narayanaRadicand_apply, ← sqrt_narayanaRadicand_sq z t, sqrt_narayanaRadicand_eq hell hz ht,
    mem_slitPlane_iff]
  set w := 1 + z - t * z - 2 * z * narayanaSeriesVal z t
  have hw := re_narayanaSqrtCandidate_pos hell hz ht hne
  by_cases him : w.im = 0
  · exact Or.inl (by rw [sq, mul_re, him, mul_zero, sub_zero]; exact mul_pos hw hw)
  · exact Or.inr (by rw [sq, mul_im, mul_comm w.im w.re, ← two_mul, ← mul_assoc]
                     exact mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') him)
/-- The denominator of `narayanaGF` is nonvanishing on `closedBall 0 p(ℓ) ×ˢ closedBall 0 q(ℓ)`. -/
theorem narayanaGF_denom_ne_zero {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell) :
    1 + z - t * z + (narayanaRadicand z t) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
  rw [sqrt_narayanaRadicand_eq hell hz ht] at h0
  have hq := narayanaSeries_quad_of_summable (summable_norm_narayanaRowC hell hz ht)
  exact one_ne_zero (by linear_combination hq + (narayanaSeriesVal z t / 2) * h0)
private lemma narayanaGF_eq_narayanaSeriesVal {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell) :
    narayanaGF z t = narayanaSeriesVal z t := by
  rw [narayanaGF_apply, div_eq_iff (narayanaGF_denom_ne_zero hell hz ht),
    sqrt_narayanaRadicand_eq hell hz ht]
  linear_combination 2 * narayanaSeries_quad_of_summable (summable_norm_narayanaRowC hell hz ht)
/-- Bivariate power-series expansion of `narayanaGF` on `closedBall 0 p(ℓ) ×ˢ closedBall 0 q(ℓ)`. -/
theorem hasSum_narayanaGF {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell) :
    HasSum (fun m : ℕ × ℕ ↦ (Nat.narayanaNumber m.1 m.2 : ℂ) * z ^ m.1 * t ^ m.2)
      (narayanaGF z t) := by
  have h0 : ∀ n s, s ∉ range (n + 1) → Nat.narayanaNumber n s = 0 := fun _ _ hs ↦
    Nat.narayanaNumber_eq_zero_of_lt (not_lt.mp (mem_range.not.mp hs))
  have hinner (n : ℕ) : HasSum (fun s : ℕ ↦ (Nat.narayanaNumber n s : ℂ) * z ^ n * t ^ s)
      (narayanaRowC n t * z ^ n) := by
    rw [show narayanaRowC n t * z ^ n = ∑ s ∈ range (n + 1),
      (Nat.narayanaNumber n s : ℂ) * z ^ n * t ^ s by
        rw [narayanaRowC, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring]
    exact hasSum_sum_of_ne_finset_zero fun s hs ↦ by simp [h0 n s hs]
  have hsn : Summable (fun m : ℕ × ℕ ↦ ‖(Nat.narayanaNumber m.1 m.2 : ℂ) * z ^ m.1 * t ^ m.2‖) :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun n ↦
      summable_of_ne_finset_zero (s := range (n + 1)) fun s hs ↦ by simp [h0 n s hs],
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [tsum_eq_sum (s := range (n + 1)) fun s hs ↦ by simp [h0 n s hs], narayanaRowR, sum_mul]
        exact sum_le_sum fun s _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, mul_right_comm]
          have := (narayanaCritQ_pos hell).le; gcongr) (summable_narayanaRowR_crit hell)⟩
  convert hsn.of_norm.hasSum
  rw [hsn.of_norm.tsum_prod' (fun n ↦ (hinner n).summable),
    narayanaGF_eq_narayanaSeriesVal hell hz ht, narayanaSeriesVal]
  exact (tsum_congr fun n ↦ (hinner n).tsum_eq).symm
/-- Value of `narayanaGF` at `(p(ℓ), q(ℓ))` equals `ℓ / (ℓ - 1)`. -/
theorem narayanaGF_crit {ell : ℝ} (hell : 1 < ell) :
    narayanaGF (narayanaCritP ell : ℂ) (narayanaCritQ ell : ℂ) = ((ell / (ell - 1) : ℝ) : ℂ) := by
  have hden : 1 + (narayanaCritP ell : ℂ) - (narayanaCritQ ell : ℂ) * (narayanaCritP ell : ℂ) =
      2 * ((ell : ℂ) - 1) / (ell : ℂ) := by
    rw [narayanaCritP_apply, narayanaCritQ_apply]; push_cast
    field_simp [ell_ne0 hell, ell1_ne0 hell]; ring
  rw [narayanaGF_apply, narayanaRadicand_crit_zero hell, zero_cpow (by norm_num), add_zero, hden]
  push_cast; field_simp [ell_ne0 hell, ell1_ne0 hell]
/-- On `closedBall 0 p(ℓ) ×ˢ closedBall 0 q(ℓ)`, `narayanaGF z t` lies in `Complex.slitPlane`. -/
theorem narayanaGF_mem_slitPlane {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell) :
    narayanaGF z t ∈ Complex.slitPlane := by
  set p := narayanaCritP ell; set q := narayanaCritQ ell; set L := ell / (ell - 1)
  have hp0 := narayanaCritP_pos hell
  have hnorm_le : ‖narayanaGF z t‖ ≤ L := by
    rw [narayanaGF_eq_narayanaSeriesVal hell hz ht, narayanaSeriesVal]
    exact (norm_tsum_le_tsum_norm (summable_norm_narayanaRowC hell hz ht)).trans <|
      ((summable_norm_narayanaRowC hell hz ht).tsum_le_tsum (norm_narayanaTerm_le hell hz ht)
        (summable_narayanaRowR_crit hell)).trans_eq (tsum_narayanaRowR_crit hell)
  by_contra hnot; rw [mem_slitPlane_iff] at hnot; push Not at hnot; set r := -(narayanaGF z t).re
  have hr_pos : 0 < r := neg_pos.mpr <| lt_of_le_of_ne hnot.1 fun h0 ↦
    narayanaGF_ne_zero (narayanaGF_denom_ne_zero hell hz ht) (Complex.ext h0 hnot.2)
  have hgf_eq : narayanaGF z t = ((-r : ℝ) : ℂ) := Complex.ext (by simp [r]) hnot.2
  have hr_le : r ≤ L := by
    rwa [hgf_eq, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos] at hnorm_le
  have hquad := narayanaGF_quadratic (narayanaGF_denom_ne_zero hell hz ht); rw [hgf_eq] at hquad
  have hnorm_bal : r + 1 ≤ p * (r ^ 2 + (1 + q) * r) := by
    rw [← show ‖((r + 1 : ℝ) : ℂ)‖ = r + 1 by rw [norm_real, Real.norm_of_nonneg (by linarith)],
      show ((r + 1 : ℝ) : ℂ) = -(z * (((r ^ 2 + r : ℝ) : ℂ) - t * (r : ℂ))) by
        push_cast at hquad ⊢; linear_combination hquad, norm_neg, norm_mul]
    refine mul_le_mul hz ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hp0.le
    rw [norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_real,
      Real.norm_of_nonneg hr_pos.le]; nlinarith
  have hpoly : p * L ^ 2 = 1 ∧ p * (1 + q) - 1 = -2 * (ell - 1) / ell ^ 2 := by
    simp only [p, q, L, narayanaCritP_apply, narayanaCritQ_apply]
    constructor
    · field_simp [show ell ≠ 0 by linarith, show ell - 1 ≠ 0 by linarith]
    · field_simp [show ell ≠ 0 by linarith, show ell - 1 ≠ 0 by linarith]; ring
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_le 2) hp0.le,
    mul_neg_of_neg_of_pos (hpoly.2.symm ▸ div_neg_of_neg_of_pos (by linarith) (by positivity))
      hr_pos]
/-- `narayanaGF` is jointly complex-analytic on `ball 0 p(ℓ) ×ˢ ball 0 q(ℓ)` for `1 < ell`. -/
theorem analyticOnNhd_narayanaGF {ell : ℝ} (hell : 1 < ell) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ narayanaGF p.1 p.2)
      (ball 0 (narayanaCritP ell) ×ˢ ball 0 (narayanaCritQ ell)) := fun x hx ↦ by
  have hx1 : ‖x.1‖ < narayanaCritP ell := by simpa [mem_ball, dist_zero_right] using hx.1
  have hx2 : ‖x.2‖ < narayanaCritQ ell := by simpa [mem_ball, dist_zero_right] using hx.2
  have hlin : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ 1 + p.1 - p.2 * p.1) x :=
    (analyticAt_const.add analyticAt_fst).sub (analyticAt_snd.mul analyticAt_fst)
  exact analyticAt_const.div (hlin.add (((hlin.pow 2).sub
    (analyticAt_const.mul analyticAt_fst)).cpow analyticAt_const
      (narayanaRadicand_mem_slitPlane hell hx1.le hx2.le fun heq ↦ by
        rw [congrArg Prod.fst heq, norm_real, Real.norm_of_nonneg (narayanaCritP_pos hell).le]
          at hx1; exact hx1.false))) (narayanaGF_denom_ne_zero hell hx1.le hx2.le)
private lemma coeff_eq_of_hasSum_ball {f : ℂ → ℂ} {c d : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun k ↦ c k * z ^ k) (f z))
    (hd : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun k ↦ d k * z ^ k) (f z)) (k : ℕ) : c k = d k := by
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using congrArg
    (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p k fun _ ↦ 1)
    ((hasFPowerSeriesOnBall_of_hasSum_ball hR hc).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hasFPowerSeriesOnBall_of_hasSum_ball hR hd).hasFPowerSeriesAt)
/-- Exact bivariate Taylor coefficients `[z^n t^s] N(z, t) = Nat.narayanaNumber n s`. -/
theorem bivarCoeff_narayanaGF (n s : ℕ) :
    bivarCoeff narayanaGF n s = (Nat.narayanaNumber n s : ℂ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hp2 : narayanaCritP 2 = 1 / 4 := by rw [narayanaCritP_apply]; norm_num
  have hq2 : narayanaCritQ 2 = 1 := by rw [narayanaCritQ_apply]; norm_num
  have hana := analyticOnNhd_narayanaGF h2; rw [hp2, hq2] at hana
  have hrowB {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (m : ℕ) :
      Summable (fun j : ℕ ↦ bivarCoeff narayanaGF m j * t ^ j) := by
    have hs := (hasSum_bivarCoeff hana (show (1 / 8 : ℂ) ∈ ball 0 (1 / 4) by
      rw [mem_ball, dist_zero_right]; norm_num) ht).summable.prod_factor m
    simpa [mul_assoc, mul_left_comm, mul_comm, inv_mul_cancel_left₀
      (pow_ne_zero m (by norm_num : (1 / 8 : ℂ) ≠ 0))] using hs.mul_left (((1 / 8 : ℂ) ^ m)⁻¹)
  have hrow_eq {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) :
      ∑' j : ℕ, bivarCoeff narayanaGF n j * t ^ j = narayanaRowC n t :=
    coeff_eq_of_hasSum_ball (f := fun z ↦ narayanaGF z t)
      (c := fun m ↦ ∑' j : ℕ, bivarCoeff narayanaGF m j * t ^ j)
      (d := fun m ↦ narayanaRowC m t) (R := 1 / 4) (by norm_num) (fun z hz ↦ by
        have hB := hasSum_bivarCoeff hana hz ht
        have hrow (m) : HasSum (fun j ↦ bivarCoeff narayanaGF m j * z ^ m * t ^ j)
            ((∑' j, bivarCoeff narayanaGF m j * t ^ j) * z ^ m) :=
          ((hrowB ht m).hasSum.mul_right (z ^ m)).congr_fun fun j ↦ by ring
        convert (hB.summable.prod.congr fun m ↦ (hrow m).tsum_eq).hasSum
        rw [tsum_congr fun m ↦ (hrow m).tsum_eq.symm,
          ← hB.summable.tsum_prod' fun m ↦ (hrow m).summable, hB.tsum_eq])
      (fun z hz ↦ by
        rw [mem_ball, dist_zero_right] at hz ht
        rw [narayanaGF_eq_narayanaSeriesVal h2 (hp2 ▸ hz.le) (hq2 ▸ ht.le), narayanaSeriesVal]
        exact (summable_norm_narayanaRowC h2 (hp2 ▸ hz.le) (hq2 ▸ ht.le)).of_norm.hasSum) n
  exact coeff_eq_of_hasSum_ball (f := fun t ↦ narayanaRowC n t)
    (c := fun j ↦ bivarCoeff narayanaGF n j) (d := fun j ↦ (Nat.narayanaNumber n j : ℂ))
    (R := 1) zero_lt_one (fun t ht ↦ hrow_eq ht ▸ (hrowB ht n).hasSum)
    (fun t _ ↦ hasSum_sum_of_ne_finset_zero (s := range (n + 1)) fun j hj ↦ by
      simp [Nat.narayanaNumber_eq_zero_of_lt (not_lt.mp (mem_range.not.mp hj))]) s

/-! ### 4. Critical-Point Geometry, Minimality, and `SmoothMinimalCritical` -/

private lemma narayanaRadicand_ofReal_im (x y : ℝ) : (narayanaRadicand (x : ℂ) (y : ℂ)).im = 0 := by
  rw [narayanaRadicand_apply, show (1 + (x : ℂ) - (y : ℂ) * (x : ℂ)) ^ 2 - 4 * (x : ℂ) =
    (((1 + x - y * x) ^ 2 - 4 * x : ℝ) : ℂ) by push_cast; ring, ofReal_im]
private lemma hdX (z t : ℂ) : HasDerivAt (fun w : ℂ ↦ 1 + w - t * w) (1 - t) z := by
  convert ((hasDerivAt_const z 1).fun_add (hasDerivAt_id' z)).fun_sub
    ((hasDerivAt_const z t).fun_mul (hasDerivAt_id' z)) using 1; ring
private lemma hdY (z t : ℂ) : HasDerivAt (fun w : ℂ ↦ 1 + z - w * z) (-z) t := by
  convert (hasDerivAt_const t (1 + z)).fun_sub
    ((hasDerivAt_id' t).fun_mul (hasDerivAt_const t z)) using 1; ring
/-- Exact first partial derivative `∂_z H(z, t) = 2 (1 + z - t z) (1 - t) - 4`. -/
theorem partialX_narayanaRadicand (z t : ℂ) :
    partialX narayanaRadicand z t = 2 * (1 + z - t * z) * (1 - t) - 4 := by
  simp only [partialX_apply, narayanaRadicand_apply]
  convert (((hdX z t).fun_pow 2).fun_sub ((hasDerivAt_const z 4).fun_mul
    (hasDerivAt_id' z))).deriv using 1; ring
/-- Exact second partial derivative `∂_t H(z, t) = -2 z (1 + z - t z)`. -/
theorem partialY_narayanaRadicand (z t : ℂ) :
    partialY narayanaRadicand z t = -2 * z * (1 + z - t * z) := by
  simp only [partialY_apply, narayanaRadicand_apply]
  convert (((hdY z t).fun_pow 2).fun_sub (hasDerivAt_const t (4 * z))).deriv using 1; ring
/-- Exact second partial `∂_{zz} H(z, t) = 2 (1 - t)^2`. -/
theorem partialXX_narayanaRadicand (z t : ℂ) :
    partialXX narayanaRadicand z t = 2 * (1 - t) ^ 2 := by
  simp only [partialXX_apply, partialX_narayanaRadicand]
  convert ((((hasDerivAt_const z 2).fun_mul (hdX z t)).fun_mul
    (hasDerivAt_const z (1 - t))).fun_sub (hasDerivAt_const z 4)).deriv using 1; ring
/-- Exact mixed partial `∂_t ∂_z H(z, t) = -2 (1 + 2 z - 2 t z)`. -/
theorem partialXY_narayanaRadicand (z t : ℂ) :
    partialXY narayanaRadicand z t = -2 * (1 + 2 * z - 2 * t * z) := by
  simp only [partialXY_apply, partialX_narayanaRadicand]
  convert ((((hasDerivAt_const t 2).fun_mul (hdY z t)).fun_mul ((hasDerivAt_const t 1).fun_sub
    (hasDerivAt_id' t))).fun_sub (hasDerivAt_const t 4)).deriv using 1; ring
/-- Exact second partial `∂_{tt} H(z, t) = 2 z^2`. -/
theorem partialYY_narayanaRadicand (z t : ℂ) : partialYY narayanaRadicand z t = 2 * z ^ 2 := by
  simp only [partialYY_apply, partialY_narayanaRadicand]
  convert ((hasDerivAt_const t (-2 * z)).fun_mul (hdY z t)).deriv using 1; ring
/-- Value `H_z(p(ℓ), q(ℓ)) = -4 / (ℓ - 1)`. -/
theorem partialX_narayanaRadicand_crit {ell : ℝ} (hell : 1 < ell) :
    partialX narayanaRadicand (narayanaCritP ell : ℂ) (narayanaCritQ ell : ℂ) =
      -4 / ((ell : ℂ) - 1) := by
  rw [partialX_narayanaRadicand, narayanaCritP_apply, narayanaCritQ_apply]
  push_cast; field_simp [ell_ne0 hell, ell1_ne0 hell]; ring
/-- Value `H_t(p(ℓ), q(ℓ)) = -4 (ℓ - 1)^3 / ℓ^3`. -/
theorem partialY_narayanaRadicand_crit {ell : ℝ} (hell : 1 < ell) :
    partialY narayanaRadicand (narayanaCritP ell : ℂ) (narayanaCritQ ell : ℂ) =
      -4 * ((ell : ℂ) - 1) ^ 3 / (ell : ℂ) ^ 3 := by
  rw [partialY_narayanaRadicand, narayanaCritP_apply, narayanaCritQ_apply]
  push_cast; field_simp [ell_ne0 hell, ell1_ne0 hell]; ring
/-- Exact critical slope `χ₁ = (ℓ - 1)^4 / ℓ^3`. -/
theorem chi1_narayanaRadicand {ell : ℝ} (hell : 1 < ell) :
    chi1 narayanaRadicand (narayanaCritP ell : ℂ) (narayanaCritQ ell : ℂ) =
      ((ell : ℂ) - 1) ^ 4 / (ell : ℂ) ^ 3 := by
  rw [chi1_apply, partialX_narayanaRadicand_crit hell, partialY_narayanaRadicand_crit hell]
  field_simp [ell_ne0 hell, ell1_ne0 hell]
/-- Exact critical curvature `χ₂ = -((ℓ - 1)^6 (ℓ + 3)) / (4 ℓ^4)`. -/
theorem chi2_narayanaRadicand {ell : ℝ} (hell : 1 < ell) :
    chi2 narayanaRadicand (narayanaCritP ell : ℂ) (narayanaCritQ ell : ℂ) =
      -(((ell : ℂ) - 1) ^ 6 * ((ell : ℂ) + 3)) / (4 * (ell : ℂ) ^ 4) := by
  rw [chi2_apply, chi1_narayanaRadicand hell, partialX_narayanaRadicand_crit hell,
    partialXX_narayanaRadicand, partialXY_narayanaRadicand, partialYY_narayanaRadicand,
    narayanaCritP_apply, narayanaCritQ_apply]
  push_cast; field_simp [ell_ne0 hell, ell1_ne0 hell]; ring
/-- Exact saddle phase constant `M = -(ℓ - 1)^5 / (2 ℓ^2)`. -/
theorem saddleM_narayanaRadicand {ell : ℝ} (hell : 1 < ell) :
    saddleM narayanaRadicand (narayanaCritP ell : ℂ) (narayanaCritQ ell : ℂ) (ell : ℂ) =
      -((ell : ℂ) - 1) ^ 5 / (2 * (ell : ℂ) ^ 2) := by
  rw [saddleM_apply, chi1_narayanaRadicand hell, chi2_narayanaRadicand hell,
    narayanaCritP_apply, narayanaCritQ_apply]
  push_cast; field_simp [ell_ne0 hell, ell1_ne0 hell]; ring
/-- `narayanaRadicand` has no nonsmooth points anywhere on `ℂ × ℂ`. -/
theorem narayanaRadicand_no_nonsmooth (z t : ℂ) :
    ¬ (narayanaRadicand z t = 0 ∧ partialX narayanaRadicand z t = 0 ∧
        partialY narayanaRadicand z t = 0) := by
  rintro ⟨hH, hHx, hHy⟩; rw [partialY_narayanaRadicand] at hHy
  rcases mul_eq_zero.mp hHy with h2z | hw
  · rcases mul_eq_zero.mp h2z with h2 | rfl; · norm_num at h2
    simp [narayanaRadicand_apply] at hH
  · rw [partialX_narayanaRadicand, hw] at hHx; norm_num at hHx
/-- Uniqueness of `(p(ℓ), q(ℓ))` in `(ℂ \ {0}) × (ℂ \ {0})` for direction `(ℓ, 1)` (`1 < ℓ`). -/
theorem narayanaRadicand_unique_crit {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : z ≠ 0) (ht : t ≠ 0) (hH : narayanaRadicand z t = 0)
    (hcrit : z * partialX narayanaRadicand z t = (ell : ℂ) * t * partialY narayanaRadicand z t) :
    z = (narayanaCritP ell : ℂ) ∧ t = (narayanaCritQ ell : ℂ) := by
  set w := 1 + z - t * z
  have hw_sq : w ^ 2 = 4 * z := by rw [narayanaRadicand_apply] at hH; linear_combination hH
  have hw_ne : w ≠ 0 := fun h0 ↦
    mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hz (by rw [← hw_sq, h0]; ring)
  have htz : t * z = (1 - w / 2) ^ 2 := by dsimp [w]; linear_combination -hw_sq / 4
  have h1w_ne : 1 - w / 2 ≠ 0 := fun h0 ↦ mul_ne_zero ht hz (by rw [htz, h0]; ring)
  have hsub : z - t * z = w - 1 := by dsimp [w]; ring
  rw [partialX_narayanaRadicand, partialY_narayanaRadicand] at hcrit
  have h1w : 1 - w / 2 = 1 / (ell : ℂ) := (eq_div_iff (ell_ne0 hell)).mpr <| by
    have hlin := (mul_eq_zero.mp (show (-2 * w * (1 - w / 2)) * (1 - (ell : ℂ) * (1 - w / 2)) = 0
      by linear_combination hcrit - 2 * w * hsub - hw_sq - 2 * (ell : ℂ) * w * htz)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hw_ne) h1w_ne)
    linear_combination -hlin
  have hz_eq : z = (narayanaCritP ell : ℂ) := by
    rw [narayanaCritP_apply]; push_cast
    linear_combination -hw_sq / 4 + (w / 2 + 1 - 1 / (ell : ℂ)) * (-h1w)
  refine ⟨hz_eq, ?_⟩
  rw [hz_eq, h1w, narayanaCritP_apply] at htz; rw [narayanaCritQ_apply]; push_cast at htz ⊢
  apply mul_right_cancel₀ (pow_ne_zero 2 (show (1 : ℂ) - 1 / ell ≠ 0 by
    rw [show (1 : ℂ) - 1 / ell = ((ell : ℂ) - 1) / ell by field_simp [ell_ne0 hell]]
    exact div_ne_zero (ell1_ne0 hell) (ell_ne0 hell)))
  rw [htz]; field_simp [ell_ne0 hell, ell1_ne0 hell]
/-- Real strict positivity on `[0, 1]^2 \ {(1, 1)}` (`H(v p, w q) > 0`). -/
theorem narayanaRadicand_pos_on_unitSquare {ell v w : ℝ} (hell : 1 < ell)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hne : (v, w) ≠ (1, 1)) :
    0 < (narayanaRadicand ((v * narayanaCritP ell : ℝ) : ℂ)
      ((w * narayanaCritQ ell : ℝ) : ℂ)).re := by
  have hp0 := narayanaCritP_pos hell; have hq0 := narayanaCritQ_pos hell
  have hle {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 < b) : ‖((a * b : ℝ) : ℂ)‖ ≤ b := by
    rw [norm_real, Real.norm_of_nonneg (mul_nonneg ha0 hb.le)]; nlinarith
  exact (mem_slitPlane_iff.mp (narayanaRadicand_mem_slitPlane hell (hle hv0 hv1 hp0)
    (hle hw0 hw1 hq0) (fun h ↦ hne <| Prod.ext
      (mul_right_cancel₀ hp0.ne' (by linarith [ofReal_injective (congrArg Prod.fst h)]))
      (mul_right_cancel₀ hq0.ne' (by linarith [ofReal_injective (congrArg Prod.snd h)]))))
    ).resolve_right (not_not.mpr (narayanaRadicand_ofReal_im _ _))
/-- Complex strict minimality of `(p(ℓ), q(ℓ))` on `closedBall 0 p(ℓ) ×ˢ closedBall 0 q(ℓ)`. -/
theorem narayanaRadicand_strictly_minimal {ell : ℝ} (hell : 1 < ell) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell) (hH : narayanaRadicand z t = 0) :
    z = (narayanaCritP ell : ℂ) ∧ t = (narayanaCritQ ell : ℂ) := by
  by_contra hne
  exact slitPlane_ne_zero (narayanaRadicand_mem_slitPlane hell hz ht fun h ↦ hne (Prod.mk.inj h)) hH
/-- Bundled `SmoothMinimalCritical` instance for `narayanaRadicand` at `(p(ℓ), q(ℓ))`. -/
theorem smoothMinimalCritical_narayanaRadicand {ell R₁ R₂ : ℝ} (hell : 1 < ell)
    (hR₁ : narayanaCritP ell < R₁) (hR₂ : narayanaCritQ ell < R₂) :
    SmoothMinimalCritical narayanaRadicand (narayanaCritP ell) (narayanaCritQ ell) ell R₁ R₂ where
  p_pos := narayanaCritP_pos hell; p_lt := hR₁; q_pos := narayanaCritQ_pos hell; q_lt := hR₂
  lam_pos := by linarith
  analyticOn := fun _ _ ↦ (((analyticAt_const.add analyticAt_fst).sub
    (analyticAt_snd.mul analyticAt_fst)).pow 2).sub (analyticAt_const.mul analyticAt_fst)
  realOn := fun x y _ _ ↦ narayanaRadicand_ofReal_im x y
  H_zero_zero_pos := by rw [narayanaRadicand_apply]; norm_num
  H_crit_zero := narayanaRadicand_crit_zero hell
  strictly_minimal := fun _ _ hx hy hH ↦ narayanaRadicand_strictly_minimal hell hx hy hH
  partialX_ne_zero := by
    rw [partialX_narayanaRadicand_crit hell]; exact div_ne_zero (by norm_num) (ell1_ne0 hell)
  crit_eq := by
    rw [partialX_narayanaRadicand_crit hell, partialY_narayanaRadicand_crit hell,
      narayanaCritP_apply, narayanaCritQ_apply]; push_cast; field_simp [ell_ne0 hell, ell1_ne0 hell]
  saddleM_ne_zero := by
    rw [saddleM_narayanaRadicand hell]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 5
      (ell1_ne0 hell))) (mul_ne_zero two_ne_zero (pow_ne_zero 2 (ell_ne0 hell)))

end Papers.arxiv_2405_08133
