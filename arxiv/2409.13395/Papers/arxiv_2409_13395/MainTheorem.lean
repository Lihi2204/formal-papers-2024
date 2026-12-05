module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Bodart, "A virtually nilpotent
   group whose Green series is not D-finite", arXiv:2409.13395,
   https://arxiv.org/abs/2409.13395v1, DOI: https://doi.org/10.1142/S0218196726500074. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Growth.Exponential
public import Papers.arxiv_2409_13395.SixTPathBijection

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Main Theorems: Non-D-Finiteness of Green Series for `H_3(ℤ) ⋊ C_2` and `SL_3(ℤ)`

This module completes the formalization of Corentin Bodart, *A virtually nilpotent group whose
Green series is not D-finite* (`arXiv:2409.13395`), proving all three headline results from
Sections 0 and 3.5:

1. **Main Theorem (`thm:main`)**: for the virtually `2`-step nilpotent group
   `VirtHeisenberg = H_3(ℤ) ⋊ C_2` and the `10`-element generating multiset
   `bodartMultiset = {genX, genX⁻¹} + 8 • {genT}`, the Green series
   `Group.multisetGreenSeries bodartMultiset` is neither integer D-finite nor D-finite over `ℚ`
   (`not_isIntDFinite_greenSeries_virtHeisenberg`, `not_isDFinite_greenSeries_virtHeisenberg`).
2. **Promotion to a generating set (`sec0_intro.tex`, Remark)**: in the virtually nilpotent
   direct product `VirtHeisenberg × DihedralGroup 4`, the `10`-element duplicate-free generating
   **set** `bodartGeneratingSet` satisfies
   `Group.multisetGreenSeries bodartMultiset =`
   `(8 : ℤ) • Group.multisetGreenSeries bodartGeneratingSet -`
   `(7 : ℤ) • Group.multisetGreenSeries bodartSubMultiset`,
   and its Green series is not D-finite (`not_isIntDFinite_greenSeries_bodartGeneratingSet`,
   `not_isDFinite_greenSeries_bodartGeneratingSet`).
3. **`SL_3(ℤ)` Corollary (`sec0_intro.tex`, Corollary)**: via the faithful embedding
   `virtHeisenbergToSL3 : VirtHeisenberg ↪ SL_3(ℤ)` and `2^{23}`-congruence overgroup lifting,
   `Matrix.SpecialLinearGroup (Fin 3) ℤ` admits a finite generating multiset whose Green series
   is not D-finite (`exists_generatingMultiset_sl3_not_isDFinite`).

## Main declarations

* `Papers.arxiv_2409_13395.not_isIntDFinite_greenSeries_virtHeisenberg`,
  `Papers.arxiv_2409_13395.not_isDFinite_greenSeries_virtHeisenberg`.
* `Papers.arxiv_2409_13395.bodartGeneratingSet`,
  `Papers.arxiv_2409_13395.nodup_bodartGeneratingSet`,
  `Papers.arxiv_2409_13395.bodartGeneratingSet_card`,
  `Papers.arxiv_2409_13395.isGeneratingMultiset_bodartGeneratingSet`,
  `Papers.arxiv_2409_13395.greenSeries_bodartMultiset_eq_prod_lift`,
  `Papers.arxiv_2409_13395.not_isIntDFinite_greenSeries_bodartGeneratingSet`,
  `Papers.arxiv_2409_13395.not_isDFinite_greenSeries_bodartGeneratingSet`.
* `Papers.arxiv_2409_13395.exists_generatingMultiset_sl3_not_isDFinite`.

## Source correspondence

* `Source_files/sec0_intro.tex`:
  * Lines 42–44 (`\label{thm:main}`): `not_isIntDFinite_greenSeries_virtHeisenberg`,
    `not_isDFinite_greenSeries_virtHeisenberg`.
  * Lines 46–50 (Remark promoting generating multisets to generating sets via `vH × D_8`):
    `bodartGeneratingSet`, `nodup_bodartGeneratingSet`,
    `isGeneratingMultiset_bodartGeneratingSet`, `greenSeries_bodartMultiset_eq_prod_lift`,
    `not_isDFinite_greenSeries_bodartGeneratingSet`.
  * Lines 57–59 (Corollary on `SL_3(ℤ)`): `exists_generatingMultiset_sl3_not_isDFinite`.
* `Source_files/sec3_proof.tex` (`\label{sec:main_proof}`):
  * Section 3.5, lines 180–197 (extraction along `N = 8j + 10`, `2^{22}` division, and
    Garrabrant–Pak mod-`2` complexity contradiction).

## Formalization notes

* Following `Diophantine.lean` (Section 3.5 discrepancy at odd `ℓ = 2j + 1`), extraction is
  performed along `N = 8j + 10 = 2(4j + 2) + 6` (`ℓ = 4j + 2`), isolating
  `2^{21} j + 2^{22} ((m(2j + 1) - 1) / 2) (mod 2^{23})`, subtracting the rational series
  `2^{21} ∑ j X^j`, and dividing by `2^{22}` to recover `(m(2j + 1) - 1) / 2 (mod 2)`.
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2409_13395

/-! ### 1. Congruence Lifting Along `Γ ↦ (1 - X²)⁷ (Γ(subX) * invOneAddXSq)` -/

section MainProof

private noncomputable def goodCleanedSeries : ℤ⟦X⟧ :=
  (1 - PowerSeries.X ^ 2) ^ 6 * reducedWalkSeries genX genT 8 0 +
    (1 - PowerSeries.X ^ 2) ^ 4 * reducedWalkSeries genX genT 8 2 +
    (1 - PowerSeries.X ^ 2) ^ 2 * reducedWalkSeries genX genT 8 4 +
    consecSixWalkSeries

private lemma isIntDFinite_goodCleanedSeries :
    PowerSeries.IsIntDFinite goodCleanedSeries := by
  unfold goodCleanedSeries
  have hp6 : PowerSeries.IsIntDFinite ((1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) ^ 6) := by
    have h := PowerSeries.IsIntDFinite.polynomial ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 6)
    simpa only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
      using h
  have hp4 : PowerSeries.IsIntDFinite ((1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) ^ 4) := by
    have h := PowerSeries.IsIntDFinite.polynomial ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 4)
    simpa only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
      using h
  have hp2 : PowerSeries.IsIntDFinite ((1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) ^ 2) := by
    have h := PowerSeries.IsIntDFinite.polynomial ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 2)
    simpa only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
      using h
  exact (((hp6.mul isIntDFinite_reducedWalkSeries_zero).add
      (hp4.mul isIntDFinite_reducedWalkSeries_two)).add
    (hp2.mul isIntDFinite_reducedWalkSeries_four)).add
    isIntDFinite_consecSixWalkSeries

private noncomputable def linearSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun j ↦ (j : ℤ)

@[simp]
private lemma coeff_linearSeries (j : ℕ) :
    PowerSeries.coeff j linearSeries = (j : ℤ) :=
  PowerSeries.coeff_mk j _

private lemma isIntDFinite_linearSeries :
    PowerSeries.IsIntDFinite linearSeries := by
  refine PowerSeries.IsIntDFinite.of_isAlgebraic
    (isAlgebraic_of_poly_mul_eq (p := (1 - Polynomial.X) ^ 2) (q := Polynomial.X) ?_ ?_)
  · intro h0
    have h := congrArg (fun r : ℤ[X] ↦ r.coeff 0) h0
    simp [sq, Polynomial.coeff_mul] at h
  · have hp : (((1 - Polynomial.X) ^ 2 : ℤ[X]) : ℤ⟦X⟧) = (1 - PowerSeries.X) ^ 2 := by simp
    rw [hp, Polynomial.coe_X]
    have hexp : (1 - PowerSeries.X : ℤ⟦X⟧) ^ 2 * linearSeries =
        linearSeries - PowerSeries.C (2 : ℤ) * (PowerSeries.X ^ 1 * linearSeries) +
          PowerSeries.X ^ 2 * linearSeries := by
      simp only [map_ofNat, pow_one]; ring
    rw [hexp]
    ext n
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [↓reduceIte, Nat.add_sub_cancel_right,
        show 2 ≤ n + 1 + 1 by omega, show n + 1 + 1 - 2 = n by omega, coeff_linearSeries]
      push_cast
      ring

private lemma coeff_bodart_cleaned_eq (j : ℕ) :
    PowerSeries.coeff (8 * j + 10)
        ((1 - PowerSeries.X ^ 2) ^ 7 *
          ((Group.multisetGreenSeries bodartMultiset).subst subX * invOneAddXSq) -
          goodCleanedSeries) =
      (8 ^ 6 * sec35Weight (4 * j + 2) : ℤ) +
        ∑ m ∈ Finset.Icc 8 (8 * j + 10),
          PowerSeries.coeff (8 * j + 10)
            (reducedWalkSeries genX genT 8 m * invOneSubXSq ^ (m - 6)) := by
  rw [map_sub, bodartMultiset_def,
    coeff_one_sub_X_sq_pow_seven_mul_F genX genT 8 (8 * j + 10)
      (fun _ hm ↦ reducedWalkSeries_bodart_odd_eq_zero 8 hm)]
  unfold goodCleanedSeries
  rw [reducedWalkSeries_bodart_six_eq_add]
  have h10 : 8 * j + 10 = 2 * (4 * j + 2) + 6 := by ring
  rw [h10]
  simp only [map_add, coeff_nonConsecSixWalkSeries_two_mul_add_six]
  ring

private lemma dvd_coeff_sub_of_intDFinite_const_mul {M : ℤ} (hM : M ≠ 0) {Q : ℤ⟦X⟧}
    (hQ : PowerSeries.IsIntDFinite (PowerSeries.C M * Q)) :
    PowerSeries.IsIntDFinite Q := by
  obtain ⟨k, p, hp0, hrec⟩ := hQ
  refine ⟨k, p, hp0, fun n hn ↦ ?_⟩
  have h := hrec n hn
  simp only [PowerSeries.coeff_C_mul] at h
  have hmul :
      M * ∑ i : Fin (k + 1), (p i).eval (n : ℤ) * PowerSeries.coeff (n - (i : ℕ)) Q = 0 := by
    calc M * ∑ i : Fin (k + 1), (p i).eval (n : ℤ) * PowerSeries.coeff (n - (i : ℕ)) Q
        = ∑ i : Fin (k + 1), (p i).eval (n : ℤ) * (M * PowerSeries.coeff (n - (i : ℕ)) Q) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := h
  exact (mul_eq_zero.mp hmul).resolve_left hM

/-- **Congruence-stability theorem for non-D-finiteness**: any integer formal power series
`H : ℤ⟦X⟧` whose coefficients agree with `Group.multisetGreenSeries bodartMultiset` modulo
`2 ^ 23` fails to be integer D-finite. -/
theorem not_isIntDFinite_of_modEq_two_pow_twentyThree (H : ℤ⟦X⟧)
    (hmod : ∀ n : ℕ,
      PowerSeries.coeff n H ≡ PowerSeries.coeff n (Group.multisetGreenSeries bodartMultiset)
        [ZMOD 2 ^ 23]) :
    ¬ PowerSeries.IsIntDFinite H := by
  intro hH
  set Γ := Group.multisetGreenSeries bodartMultiset
  set Qdiff : ℤ⟦X⟧ :=
    PowerSeries.mk fun n ↦ (PowerSeries.coeff n H - PowerSeries.coeff n Γ) / 2 ^ 23
  have hdiff_eq : H = Γ + PowerSeries.C (2 ^ 23 : ℤ) * Qdiff := by
    ext n
    have hdvd : (2 : ℤ) ^ 23 ∣ PowerSeries.coeff n H - PowerSeries.coeff n Γ :=
      Int.ModEq.dvd (hmod n).symm
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Int.mul_ediv_cancel' hdvd,
      add_sub_cancel]
  have hsubst_diff :
      (1 - PowerSeries.X ^ 2) ^ 7 * (H.subst subX * invOneAddXSq) -
        (1 - PowerSeries.X ^ 2) ^ 7 * (Γ.subst subX * invOneAddXSq) =
      PowerSeries.C (2 ^ 23 : ℤ) *
        ((1 - PowerSeries.X ^ 2) ^ 7 * (Qdiff.subst subX * invOneAddXSq)) := by
    have hsubst_add :
        H.subst subX = Γ.subst subX + PowerSeries.C (2 ^ 23 : ℤ) * Qdiff.subst subX := by
      rw [hdiff_eq, PowerSeries.subst_add hasSubst_subX, PowerSeries.subst_mul hasSubst_subX,
        PowerSeries.subst_C (2 ^ 23 : ℤ)]
      rfl
    rw [hsubst_add]
    ring
  set cleanedH : ℤ⟦X⟧ :=
    (1 - PowerSeries.X ^ 2) ^ 7 * (H.subst subX * invOneAddXSq) - goodCleanedSeries
  set extractedCandidate : ℤ⟦X⟧ :=
    PowerSeries.arithExtract (2 ^ 3) 10 cleanedH - PowerSeries.C (2 ^ 21 : ℤ) * linearSeries
  have hextr_dfin : PowerSeries.IsIntDFinite extractedCandidate := by
    have h1 : PowerSeries.IsIntDFinite (H.subst subX) :=
      hH.subst_of_isAlgebraic isAlgebraic_subX constantCoeff_subX
    have h2 : PowerSeries.IsIntDFinite cleanedH := by
      have hp7 : PowerSeries.IsIntDFinite ((1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) ^ 7) := by
        have h := PowerSeries.IsIntDFinite.polynomial ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 7)
        simpa only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
          using h
      exact (hp7.mul (h1.mul isIntDFinite_invOneAddXSq)).sub isIntDFinite_goodCleanedSeries
    have h3 : PowerSeries.IsIntDFinite (PowerSeries.arithExtract (2 ^ 3) 10 cleanedH) :=
      h2.extract_two_pow_mul_add 3 10
    have h4 : PowerSeries.IsIntDFinite (PowerSeries.C (2 ^ 21 : ℤ) * linearSeries) := by
      have hsmul_eq :
          PowerSeries.C (2 ^ 21 : ℤ) * linearSeries = (2 ^ 21 : ℤ) • linearSeries := by
        ext n; simp
      rw [hsmul_eq]
      exact PowerSeries.IsIntDFinite.smul (2 ^ 21 : ℤ) isIntDFinite_linearSeries
    exact h3.sub h4
  have hcoeff_mod : ∀ j : ℕ,
      PowerSeries.coeff j extractedCandidate ≡
        2 ^ 22 * (((Nat.maxSquareDivisorRoot (2 * j + 1) - 1) / 2 : ℕ) : ℤ) [ZMOD 2 ^ 23] := by
    intro j
    rw [show extractedCandidate =
      PowerSeries.arithExtract (2 ^ 3) 10 cleanedH - PowerSeries.C (2 ^ 21 : ℤ) * linearSeries
      from rfl]
    rw [map_sub, PowerSeries.coeff_arithExtract, PowerSeries.coeff_C_mul, coeff_linearSeries]
    have hH_Γ : PowerSeries.coeff (2 ^ 3 * j + 10) cleanedH =
      PowerSeries.coeff (8 * j + 10)
        ((1 - PowerSeries.X ^ 2) ^ 7 * (Γ.subst subX * invOneAddXSq) - goodCleanedSeries) +
      2 ^ 23 * PowerSeries.coeff (8 * j + 10)
        ((1 - PowerSeries.X ^ 2) ^ 7 * (Qdiff.subst subX * invOneAddXSq)) := by
      have hc := congrArg (PowerSeries.coeff (8 * j + 10)) hsubst_diff
      rw [map_sub, PowerSeries.coeff_C_mul] at hc
      have h8 : 2 ^ 3 * j + 10 = 8 * j + 10 := by ring
      rw [h8, show cleanedH =
        (1 - PowerSeries.X ^ 2) ^ 7 * (H.subst subX * invOneAddXSq) - goodCleanedSeries from rfl]
      simp only [map_sub]
      linarith
    rw [hH_Γ, coeff_bodart_cleaned_eq j]
    obtain ⟨t_tail, ht_tail⟩ := two_pow_twentyFour_dvd_tail_sum genX genT (8 * j + 10)
    have hsec35 :
        ((8 ^ 6 * sec35Weight (4 * j + 2) : ℕ) : ℤ) ≡
          2 ^ 21 * (j : ℤ) + 2 ^ 22 * (((Nat.maxSquareDivisorRoot (2 * j + 1) - 1) / 2 : ℕ) : ℤ)
          [ZMOD 2 ^ 23] := by
      exact_mod_cast eight_pow_six_mul_sec35Weight_four_mul_add_two_modEq j
    obtain ⟨q_sec, hq_sec⟩ := hsec35.symm.dvd
    refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨q_sec + 2 * (t_tail : ℤ) +
      PowerSeries.coeff (8 * j + 10)
        ((1 - PowerSeries.X ^ 2) ^ 7 * (Qdiff.subst subX * invOneAddXSq)), ?_⟩)
    rw [ht_tail]
    push_cast at hq_sec ⊢
    linear_combination hq_sec
  set finalDividedSeries : ℤ⟦X⟧ :=
    PowerSeries.mk fun j ↦ PowerSeries.coeff j extractedCandidate / (2 ^ 22 : ℤ)
  have hmul22 : PowerSeries.C (2 ^ 22 : ℤ) * finalDividedSeries = extractedCandidate := by
    ext j
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    have hdvd : (2 : ℤ) ^ 22 ∣ PowerSeries.coeff j extractedCandidate := by
      obtain ⟨q, hq⟩ := (hcoeff_mod j).symm.dvd
      refine ⟨2 * q + (((Nat.maxSquareDivisorRoot (2 * j + 1) - 1) / 2 : ℕ) : ℤ), ?_⟩
      have h23 : (2 : ℤ) ^ 23 = 2 ^ 22 * 2 := by norm_num
      rw [h23] at hq
      linarith
    exact Int.mul_ediv_cancel' hdvd
  have hfinal_dfin : PowerSeries.IsIntDFinite finalDividedSeries :=
    dvd_coeff_sub_of_intDFinite_const_mul (by norm_num) (hmul22 ▸ hextr_dfin)
  have hmod2_seq :
      (fun j : ℕ ↦ ((PowerSeries.coeff j finalDividedSeries : ℤ) : ZMod 2)) =
      (fun j : ℕ ↦ (((Nat.maxSquareDivisorRoot (2 * j + 1) - 1) / 2 : ℕ) : ZMod 2)) := by
    funext j
    obtain ⟨q, hq⟩ := (hcoeff_mod j).symm.dvd
    have hq' : PowerSeries.coeff j extractedCandidate =
        2 ^ 22 * PowerSeries.coeff j finalDividedSeries := by
      have hc := congrArg (PowerSeries.coeff j) hmul22
      rw [PowerSeries.coeff_C_mul] at hc
      exact hc.symm
    have heq2 : PowerSeries.coeff j finalDividedSeries =
        (((Nat.maxSquareDivisorRoot (2 * j + 1) - 1) / 2 : ℕ) : ℤ) + 2 * q := by
      have h22 : (2 : ℤ) ^ 22 ≠ 0 := by norm_num
      have h23 : (2 : ℤ) ^ 23 = 2 ^ 22 * 2 := by norm_num
      linarith
    have hcast : ((PowerSeries.coeff j finalDividedSeries : ℤ) : ZMod 2) =
        ((((Nat.maxSquareDivisorRoot (2 * j + 1) - 1) / 2 : ℕ) : ℤ) + 2 * q : ZMod 2) := by
      rw [heq2]; push_cast; rfl
    rw [hcast, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero, Int.cast_natCast]
  refine PowerSeries.not_isIntDFinite_of_oneSidedComplexity_modTwo_eq_two_pow
    (f := finalDividedSeries) (fun n ↦ ?_) hfinal_dfin
  rw [hmod2_seq]
  exact InfiniteWord.oneSidedComplexity_odd_maxSquareDivisorRoot_modTwo n

/-- **Main Theorem (`thm:main`, `arXiv:2409.13395`)**: the Green series of the virtually
`2`-step nilpotent group `VirtHeisenberg = H_3(ℤ) ⋊ C_2` with respect to the generating
multiset `bodartMultiset = {x, x⁻¹} + 8 • {t}` is not integer D-finite. -/
theorem not_isIntDFinite_greenSeries_virtHeisenberg :
    ¬ PowerSeries.IsIntDFinite (Group.multisetGreenSeries bodartMultiset) :=
  not_isIntDFinite_of_modEq_two_pow_twentyThree _ fun _ ↦ Int.ModEq.rfl

/-- **Main Theorem over `ℚ` (`thm:main`, `arXiv:2409.13395`)**: the rational Green series of
`VirtHeisenberg = H_3(ℤ) ⋊ C_2` with respect to `bodartMultiset = {x, x⁻¹} + 8 • {t}` is not
D-finite over `ℚ`. -/
theorem not_isDFinite_greenSeries_virtHeisenberg :
    ¬ PowerSeries.IsDFinite ℚ
      ((Group.multisetGreenSeries bodartMultiset).map (Int.castRingHom ℚ)) := by
  rw [← PowerSeries.isIntDFinite_iff_isDFinite_rat]
  exact not_isIntDFinite_greenSeries_virtHeisenberg

end MainProof

/-! ### 2. Generating-Set Remark (`vH × D_8`) and `SL_3(ℤ)` Corollary -/

section RemarkAndSL3

/-- The `10`-element duplicate-free generating **set**
`T = {(x, 1), (x⁻¹, 1)} ∪ {(t, g) | g ∈ D_8}` in the virtually nilpotent direct product
`VirtHeisenberg × DihedralGroup 4`. -/
def bodartGeneratingSet : Multiset (VirtHeisenberg × DihedralGroup 4) :=
  bodartSubMultiset.map (·, (1 : DihedralGroup 4)) +
    ({genT} : Multiset VirtHeisenberg).bind fun b ↦ Finset.univ.val.map (b, ·)

/-- `bodartGeneratingSet` has no duplicate elements (`Nodup`), i.e., it is a genuine generating
set rather than a proper multiset. -/
theorem nodup_bodartGeneratingSet : bodartGeneratingSet.Nodup :=
  Group.nodup_prod_lift nodup_bodartSubMultiset (Multiset.nodup_singleton genT)
    disjoint_bodartSubMultiset_genT

/-- `bodartGeneratingSet` has cardinality `10`. -/
@[simp]
theorem bodartGeneratingSet_card : bodartGeneratingSet.card = 10 := by
  simp [bodartGeneratingSet, DihedralGroup.card]

/-- `bodartGeneratingSet` generates `VirtHeisenberg × DihedralGroup 4`. -/
theorem isGeneratingMultiset_bodartGeneratingSet :
    Group.IsGeneratingMultiset bodartGeneratingSet :=
  Group.isGeneratingMultiset_prod_lift isGeneratingMultiset_bodartSubMultiset_add_genT
    (Multiset.singleton_ne_zero genT)

/-- Exact Green series identity (`sec0_intro.tex`, Remark):
`Γ_{(vH, S)}(z) = 8 · Γ_{(vH × D_8, T)}(z) - 7 · Γ_{(⟨x⟩, {x^±})}(z)`. -/
theorem greenSeries_bodartMultiset_eq_prod_lift :
    Group.multisetGreenSeries bodartMultiset =
      (8 : ℤ) • Group.multisetGreenSeries bodartGeneratingSet -
        (7 : ℤ) • Group.multisetGreenSeries bodartSubMultiset := by
  have hcard : Fintype.card (DihedralGroup 4) = 8 := by simp [DihedralGroup.card]
  have h := Group.multisetGreenSeries_prod_lift (K := DihedralGroup 4)
    bodartSubMultiset ({genT} : Multiset VirtHeisenberg)
  rw [hcard] at h
  simpa [bodartMultiset_eq_add_nsmul, bodartGeneratingSet] using h

/-- **Remark (`sec0_intro.tex`, lines 46–50)**: the Green series of the virtually nilpotent
group `VirtHeisenberg × DihedralGroup 4` with respect to the genuine generating **set**
`bodartGeneratingSet` is not integer D-finite. -/
theorem not_isIntDFinite_greenSeries_bodartGeneratingSet :
    ¬ PowerSeries.IsIntDFinite (Group.multisetGreenSeries bodartGeneratingSet) := by
  intro hT
  have hsub_dfin : PowerSeries.IsIntDFinite (Group.multisetGreenSeries bodartSubMultiset) := by
    rw [PowerSeries.isIntDFinite_iff_isDFinite_rat]
    exact isDFinite_multisetGreenSeries_bodartSubMultiset
  have hS : PowerSeries.IsIntDFinite (Group.multisetGreenSeries bodartMultiset) := by
    rw [greenSeries_bodartMultiset_eq_prod_lift]
    exact (hT.smul 8).sub (hsub_dfin.smul 7)
  exact not_isIntDFinite_greenSeries_virtHeisenberg hS

/-- **Remark over `ℚ` (`sec0_intro.tex`, lines 46–50)**: the rational Green series of
`VirtHeisenberg × DihedralGroup 4` with respect to `bodartGeneratingSet` is not D-finite. -/
theorem not_isDFinite_greenSeries_bodartGeneratingSet :
    ¬ PowerSeries.IsDFinite ℚ
      ((Group.multisetGreenSeries bodartGeneratingSet).map (Int.castRingHom ℚ)) := by
  rw [← PowerSeries.isIntDFinite_iff_isDFinite_rat]
  exact not_isIntDFinite_greenSeries_bodartGeneratingSet

/-- **Corollary (`sec0_intro.tex`, lines 57–59)**: `SL_3(ℤ)` admits a finite generating multiset
whose Green series is neither integer D-finite nor D-finite over `ℚ`. -/
theorem exists_generatingMultiset_sl3_not_isDFinite :
    ∃ S : Multiset (Matrix.SpecialLinearGroup (Fin 3) ℤ),
      Group.IsGeneratingMultiset S ∧
        ¬ PowerSeries.IsIntDFinite (Group.multisetGreenSeries S) ∧
        ¬ PowerSeries.IsDFinite ℚ
          ((Group.multisetGreenSeries S).map (Int.castRingHom ℚ)) := by
  have hfg : Group.FG (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
    Group.instFGSpecialLinearGroupInt 3
  obtain ⟨Ufin, hUfin⟩ := hfg.out
  let U : Multiset (Matrix.SpecialLinearGroup (Fin 3) ℤ) := Ufin.val
  have hU_gen : Group.IsGeneratingMultiset U := by
    have hle : Subsemigroup.closure (Ufin : Set (Matrix.SpecialLinearGroup (Fin 3) ℤ)) ≤
        (Subgroup.closure {g | g ∈ U}).toSubsemigroup :=
      Subsemigroup.closure_le.mpr fun x hx ↦ Subgroup.subset_closure hx
    rw [hUfin] at hle
    exact Group.isGeneratingMultiset_iff.mpr (eq_top_iff.mpr fun x _ ↦ hle trivial)
  let S : Multiset (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
    bodartMultiset.map virtHeisenbergToSL3 + (2 ^ 23) • U
  refine ⟨S, Group.isGeneratingMultiset_add_nsmul_of_right hU_gen (by positivity) _, ?_, ?_⟩
  · refine not_isIntDFinite_of_modEq_two_pow_twentyThree _ fun n ↦ ?_
    have hdvd := Group.dvd_coeff_multisetGreenSeries_add_nsmul_sub
      virtHeisenbergToSL3_injective bodartMultiset U (2 ^ 23) n
    push_cast at hdvd
    exact (Int.modEq_iff_dvd.mpr hdvd).symm
  · rw [← PowerSeries.isIntDFinite_iff_isDFinite_rat]
    refine not_isIntDFinite_of_modEq_two_pow_twentyThree _ fun n ↦ ?_
    have hdvd := Group.dvd_coeff_multisetGreenSeries_add_nsmul_sub
      virtHeisenbergToSL3_injective bodartMultiset U (2 ^ 23) n
    push_cast at hdvd
    exact (Int.modEq_iff_dvd.mpr hdvd).symm

end RemarkAndSL3

end Papers.arxiv_2409_13395
