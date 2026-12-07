module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v2,
   https://arxiv.org/abs/2412.11283v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.GaleBoundary
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Signed-Volume Stabilizer `volStab` and Repaired `prop:eq rel on pwl`

Formalization of the stabilizer `volStab d n` of `sigPolyHom d n (signedVolWord d)` inside
`Equiv.Perm (Fin n)` and the Zariski-open volume equivalence characterization
(`prop:eq rel on pwl`, L463–494) of Felix Lotter and Rosa Preiß,
*Cyclic polytopes through the lens of iterated integrals*
(`arXiv:2412.11283v2`, Le Matematiche 80(1), 2025, 365–385).

## Main declarations

- `volStab`, `mem_volStab_iff_permPolyEquiv`, `mem_volStab_iff_plSig`, `posMatStab_le_volStab`:
  stabilizer subgroup of `sigPolyHom d n (signedVolWord d)` and inclusion `C^d_n ≤ volStab d n`.
- `volStab_zero_eq_top`, `posMatStab_zero_eq_top`, `plSig_signedVolWord_one`,
  `mem_volStab_one_iff`, `volStab_one_two`, `volStab_one_three`: `d = 0` and `d = 1`
  classifications.
- `volStab_le_cyclicPolytopeAut`, `plSig_signedVolWord_permPts_revPerm`,
  `plSig_signedVolWord_permPts_swap_zero_last_of_odd`, `volStab_even_eq_posMatStab`,
  `volStab_odd_simplex_eq_posMatStab`, `volStab_odd_succ_eq_posMatStab`,
  `volStab_odd_ge_even_eq_posMatStab`, `volStab_odd_ge_odd_eq`, `volStab_eq_posMatStab`:
  complete classification of `volStab d n` across all `(d, n)` pairs.
- `prop_eq_rel_on_pwl`: repaired Zariski-open volume equivalence under the sharp criterion
  `volStab d n = posMatStab d n`.

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 463–494
(`prop:eq rel on pwl`).

## Formalization Notes

The unguarded claim in `prop:eq rel on pwl` fails for `d = 1, n ≥ 4` and odd `d ≥ 3` with
`Odd ((d + 1) / 2)`, `n ≥ d + 3`, and the triangulation inequality step at L484 is not strict in
general; see `README.md#formalization-notes` §§3–5 and `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2412_11283

open Finset
open scoped BigOperators

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. `volStab`, boundary cases `d = 0` and `d = 1` -/

section VolStabDefs

/-- Subgroup of `Equiv.Perm (Fin n)` fixing `sigPolyHom d n (signedVolWord d)`. -/
noncomputable def volStab (d n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier :=
    {σ | permPolyEquiv d n σ (sigPolyHom d n (signedVolWord d)) = sigPolyHom d n (signedVolWord d)}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [permPolyEquiv_mul, hb, ha]
  one_mem' := by simp [permPolyEquiv_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    calc permPolyEquiv d n a⁻¹ (sigPolyHom d n (signedVolWord d))
        = permPolyEquiv d n a⁻¹ (permPolyEquiv d n a (sigPolyHom d n (signedVolWord d))) := by
            rw [ha]
      _ = sigPolyHom d n (signedVolWord d) := permPolyEquiv_inv_apply d n a _

/-- Membership in `volStab d n` via polynomial invariance under `permPolyEquiv d n`. -/
theorem mem_volStab_iff_permPolyEquiv {d n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ volStab d n ↔
      permPolyEquiv d n σ (sigPolyHom d n (signedVolWord d)) = sigPolyHom d n (signedVolWord d) :=
  Iff.rfl

/-- Membership in `volStab d n` via polygonal signed-volume invariance (`1 ≤ n`). -/
theorem mem_volStab_iff_plSig {d n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} :
    σ ∈ volStab d n ↔ ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      plSig hn (permPts σ x) (signedVolWord d).ofShuffle =
        plSig hn x (signedVolWord d).ofShuffle := by
  rw [mem_volStab_iff_permPolyEquiv]
  constructor
  · intro hσ x
    have ha := congrArg (MvPolynomial.aeval fun p : Fin n × Fin d ↦ permPts σ x p.1 p.2) hσ
    rw [aeval_permPolyEquiv_permPts, aeval_sigPolyHom hn x, aeval_sigPolyHom hn (permPts σ x)]
      at ha
    exact ha.symm
  · intro h
    refine MvPolynomial.funext fun z ↦ ?_
    let x : Fin n → Pt d := fun i ↦ WithLp.toLp 2 fun j ↦ z (i, j)
    have hz : (fun p : Fin n × Fin d ↦ x p.1 p.2) = z := funext fun _ ↦ rfl
    simp only [← MvPolynomial.aeval_eq_eval]
    have hσ := (h (permPts σ⁻¹ x)).symm
    rw [permPts_permPts_inv] at hσ
    rw [← hz, aeval_permPolyEquiv, aeval_sigPolyHom hn, aeval_sigPolyHom hn]
    exact hσ

/-- Every positive-matrix stabilizer permutation preserves signed volume: `C^d_n ≤ volStab d n`. -/
theorem posMatStab_le_volStab {d n : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n) :
    posMatStab d n ≤ volStab d n := fun σ hσ ↦ by
  rw [mem_volStab_iff_plSig (by omega : 1 ≤ n)]
  exact fun x ↦ (mem_invWords_iff (by omega : 1 ≤ n) (posMatStab d n) (signedVolWord d)).mp
    (signedVolWord_mem_posMatStab hd hdn) σ hσ x

/-- In dimension `d = 0`, `volStab 0 n = ⊤`. -/
theorem volStab_zero_eq_top (n : ℕ) : volStab 0 n = ⊤ := by
  rw [eq_top_iff]; intro σ _
  rw [mem_volStab_iff_permPolyEquiv]
  have hv : signedVolWord 0 = 1 := by
    rw [signedVolWord_def, Fintype.sum_eq_single (1 : Equiv.Perm (Fin 0))
      (fun τ hne ↦ absurd (Equiv.Perm.ext fun i ↦ i.elim0) hne)]
    simp only [Equiv.Perm.sign_one, one_smul]
    apply TauCeti.ShuffleTensorWords.ext
    rw [ofShuffle_shuffleWord, tensorWord_def, TauCeti.ShuffleTensorWords.ofShuffle_one,
      TauCeti.TensorWords.one_eq_of_zero]
    exact TauCeti.TensorWords.of_tprod_congr ℝ _ fun i ↦ i.elim0
  rw [hv, map_one, map_one]

/-- In dimension `d = 0`, `posMatStab 0 n = ⊤`. -/
theorem posMatStab_zero_eq_top (n : ℕ) : posMatStab 0 n = ⊤ := by
  rw [eq_top_iff]; intro σ _; rw [mem_posMatStab_iff]
  intro x _; refine isPositiveMatrix_iff.mpr fun f ↦ ?_
  rw [Matrix.det_fin_one, Affine.Simplex.borderedVertexMatrix_zero_apply]; norm_num

private lemma galeBoundaryFacets_one_iff {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin n)) :
    GaleEvenness 1 n I ↔ I = {⟨0, by omega⟩} ∨ I = {⟨n - 1, by omega⟩} := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  constructor
  · intro hG
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (galeEvenness_iff.mp hG).1
    subst hk
    by_cases h0 : k = z0
    · exact Or.inl (by rw [h0])
    · by_cases hn' : k = zn
      · exact Or.inr (by rw [hn'])
      · exfalso
        have hz0 : z0 ∉ ({k} : Finset (Fin n)) := Finset.notMem_singleton.mpr (Ne.symm h0)
        have hzn : zn ∉ ({k} : Finset (Fin n)) := Finset.notMem_singleton.mpr (Ne.symm hn')
        have hpar := (galeEvenness_iff.mp hG).2 z0 hz0 zn hzn
        have h1 : (({k} : Finset (Fin n)).filter (z0 < ·)).card = 1 := by
          rw [Finset.filter_singleton, ite_eq_left (Fin.lt_def.mpr (Nat.pos_of_ne_zero
            (Fin.val_ne_of_ne h0))), Finset.card_singleton]
        have h2 : (({k} : Finset (Fin n)).filter (zn < ·)).card = 0 := by
          rw [Finset.filter_singleton, ite_eq_right (not_lt.mpr (Fin.le_def.mpr
            (Nat.le_pred_of_lt k.isLt))), Finset.card_empty]
        rw [h1, h2] at hpar
        exact absurd (hpar.mpr Even.zero) (by decide)
  · rintro (rfl | rfl)
    · refine galeEvenness_iff.mpr ⟨Finset.card_singleton _, fun j₁ _ j₂ _ ↦ ?_⟩
      have h0 (j : Fin n) : (({z0} : Finset (Fin n)).filter (j < ·)).card = 0 := by
        rw [Finset.filter_singleton, ite_eq_right (Fin.lt_def.not.mpr (Nat.not_lt_zero _)),
          Finset.card_empty]
      change Even (({z0} : Finset (Fin n)).filter (j₁ < ·)).card ↔
        Even (({z0} : Finset (Fin n)).filter (j₂ < ·)).card
      rw [h0 j₁, h0 j₂]
    · refine galeEvenness_iff.mpr ⟨Finset.card_singleton _, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
      have h1 (j : Fin n) (hj : j ∉ ({zn} : Finset (Fin n))) :
          (({zn} : Finset (Fin n)).filter (j < ·)).card = 1 := by
        have hne : j ≠ zn := Finset.notMem_singleton.mp hj
        have hlt : j < zn := Fin.lt_def.mpr (by
          have := j.isLt; have := Fin.val_ne_of_ne hne; dsimp [zn] at *; omega)
        rw [Finset.filter_singleton, ite_eq_left hlt, Finset.card_singleton]
      change Even (({zn} : Finset (Fin n)).filter (j₁ < ·)).card ↔
        Even (({zn} : Finset (Fin n)).filter (j₂ < ·)).card
      rw [h1 j₁ hj₁, h1 j₂ hj₂]

/-- In dimension `1`, `plSig hn x vol₁ = x_{n-1} - x_0` for `2 ≤ n`. -/
theorem plSig_signedVolWord_one {n : ℕ} (hn : 2 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin 1)) :
    plSig (by omega : 1 ≤ n) x (signedVolWord 1).ofShuffle =
      x ⟨n - 1, by omega⟩ 0 - x ⟨0, by omega⟩ 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  have hzn0_ne : zn ≠ z0 := Fin.ne_of_val_ne (by dsimp [z0, zn]; omega)
  have hne : ({z0} : Finset (Fin n)) ≠ {zn} := fun h ↦
    hzn0_ne.symm (Finset.singleton_injective h)
  rw [plSig_signedVolWord_eq_sum_galeEvenness (by omega : 1 + 1 ≤ n) x]
  have hI0 : ({z0} : Finset (Fin n)) ∈ galeBoundaryFacets 1 n :=
    mem_galeBoundaryFacets_iff.mpr ((galeBoundaryFacets_one_iff hn _).mpr (Or.inl rfl))
  have hIn : ({zn} : Finset (Fin n)) ∈ galeBoundaryFacets 1 n :=
    mem_galeBoundaryFacets_iff.mpr ((galeBoundaryFacets_one_iff hn _).mpr (Or.inr rfl))
  let J0 : galeBoundaryFacets 1 n := ⟨{z0}, hI0⟩
  let Jn : galeBoundaryFacets 1 n := ⟨{zn}, hIn⟩
  have hJn0 : Jn ≠ J0 := fun h ↦ hne (congrArg Subtype.val h).symm
  have hsum : ∑ I : galeBoundaryFacets 1 n, (-1 : ℝ) ^ (1 + galeParity n I.1) *
        (Matrix.of fun i j : Fin 1 ↦
          x (I.1.orderEmbOfFin (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp I.2)).1 j)
            i).det =
      ((-1 : ℝ) ^ (1 + galeParity n J0.1) *
        (Matrix.of fun i j : Fin 1 ↦
          x (J0.1.orderEmbOfFin (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp J0.2)).1 j)
            i).det) +
      ((-1 : ℝ) ^ (1 + galeParity n Jn.1) *
        (Matrix.of fun i j : Fin 1 ↦
          x (Jn.1.orderEmbOfFin (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp Jn.2)).1 j)
            i).det) := by
    rw [Fintype.sum_eq_add J0 Jn hJn0.symm]
    rintro I ⟨hIJ0, hIJn⟩
    exfalso
    rcases (galeBoundaryFacets_one_iff hn I.1).mp (mem_galeBoundaryFacets_iff.mp I.2) with h | h
    · exact hIJ0 (Subtype.ext h)
    · exact hIJn (Subtype.ext h)
  have hdet0 :
      (Matrix.of fun i j : Fin 1 ↦
        x (J0.1.orderEmbOfFin (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp J0.2)).1 j)
          i).det = x z0 0 := by
    rw [Matrix.det_fin_one]
    have hm := J0.1.orderEmbOfFin_mem
      (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp J0.2)).1 0
    simp only [J0, Finset.mem_singleton] at hm
    exact congrArg (fun k ↦ (x k 0 : ℝ)) hm
  have hdetn :
      (Matrix.of fun i j : Fin 1 ↦
        x (Jn.1.orderEmbOfFin (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp Jn.2)).1 j)
          i).det = x zn 0 := by
    rw [Matrix.det_fin_one]
    have hm := Jn.1.orderEmbOfFin_mem
      (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp Jn.2)).1 0
    simp only [Jn, Finset.mem_singleton] at hm
    exact congrArg (fun k ↦ (x k 0 : ℝ)) hm
  have hp0 : Even (galeParity n J0.1) := by
    have hzn : zn ∉ J0.1 := Finset.notMem_singleton.mpr hzn0_ne
    rw [even_galeParity_iff (mem_galeBoundaryFacets_iff.mp J0.2) hzn]
    rw [Finset.filter_singleton, ite_eq_right (Fin.lt_def.not.mpr (Nat.not_lt_zero _)),
      Finset.card_empty]
    exact Even.zero
  have hpn : Odd (galeParity n Jn.1) := by
    have hz0 : z0 ∉ Jn.1 := Finset.notMem_singleton.mpr hzn0_ne.symm
    rw [← Nat.not_even_iff_odd, even_galeParity_iff (mem_galeBoundaryFacets_iff.mp Jn.2) hz0]
    have hlt : z0 < zn := Fin.lt_def.mpr (by dsimp [z0, zn]; omega)
    rw [Finset.filter_singleton, ite_eq_left hlt, Finset.card_singleton]
    exact by decide
  have hs0 : (-1 : ℝ) ^ (1 + galeParity n J0.1) = -1 :=
    (Odd.add_even odd_one hp0).neg_one_pow
  have hsn : (-1 : ℝ) ^ (1 + galeParity n Jn.1) = 1 :=
    (Odd.add_odd odd_one hpn).neg_one_pow
  rw [hsum, hdet0, hdetn, hs0, hsn]; ring

/-- In dimension `1` (`2 ≤ n`), `σ ∈ volStab 1 n` iff `σ` fixes the endpoints `0` and `n - 1`. -/
theorem mem_volStab_one_iff {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)} :
    σ ∈ volStab 1 n ↔ σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  have hzn0 : z0 ≠ zn := Fin.ne_of_val_ne (by dsimp [z0, zn]; omega)
  let e1 : Pt 1 := WithLp.toLp 2 fun _ ↦ 1
  have he1 : e1 0 = 1 := rfl
  rw [mem_volStab_iff_plSig (by omega : 1 ≤ n)]
  constructor
  · intro h
    have hx (k : Fin n) := h (fun i ↦ if i = k then e1 else 0)
    simp_rw [plSig_signedVolWord_one hn, permPts_apply] at hx
    have hval (i k : Fin n) : (if i = k then e1 else (0 : Pt 1)) 0 = if i = k then 1 else 0 := by
      split_ifs <;> simp [he1]
    simp_rw [hval] at hx
    have hx' (k : Fin n) :
        (if σ⁻¹ zn = k then (1 : ℝ) else 0) - (if σ⁻¹ z0 = k then 1 else 0) =
          (if zn = k then 1 else 0) - (if z0 = k then 1 else 0) := hx k
    have hz0_eq : σ⁻¹ z0 = z0 := by
      by_contra hne
      have h0 := hx' (σ⁻¹ z0)
      have hne_zn : zn ≠ σ⁻¹ z0 := fun heq ↦ by
        have h1 := hx' zn
        have h1' : σ⁻¹ zn ≠ zn := fun hz ↦ hzn0.symm ((σ⁻¹).injective (hz.trans heq))
        have h2' : σ⁻¹ z0 = zn := heq.symm
        rw [ite_eq_right h1', ite_eq_left h2', ite_eq_left rfl, ite_eq_right hzn0] at h1
        norm_num at h1
      have h1' : σ⁻¹ zn ≠ σ⁻¹ z0 := fun h ↦ hzn0.symm ((σ⁻¹).injective h)
      rw [ite_eq_right h1', ite_eq_left rfl, ite_eq_right hne_zn, ite_eq_right (Ne.symm hne)] at h0
      norm_num at h0
    have hzn_eq : σ⁻¹ zn = zn := by
      by_contra hne
      have h1 := hx' (σ⁻¹ zn)
      have hne_z0 : z0 ≠ σ⁻¹ zn := fun heq ↦ hzn0 ((σ⁻¹).injective (hz0_eq.trans heq))
      have h0' : σ⁻¹ z0 ≠ σ⁻¹ zn := fun h ↦ hzn0 ((σ⁻¹).injective h)
      rw [ite_eq_left rfl, ite_eq_right h0', ite_eq_right (Ne.symm hne), ite_eq_right hne_z0] at h1
      norm_num at h1
    exact ⟨σ.eq_symm_apply.mp hz0_eq.symm, σ.eq_symm_apply.mp hzn_eq.symm⟩
  · rintro ⟨h0, hn'⟩ x
    have hi0 : σ⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ := (σ.symm_apply_eq).mpr h0.symm
    have hin : σ⁻¹ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := (σ.symm_apply_eq).mpr hn'.symm
    rw [plSig_signedVolWord_one hn, plSig_signedVolWord_one hn, permPts_apply, permPts_apply,
      hi0, hin]

/-- For `d = 1, n = 2`, `volStab 1 2 = ⊥`. -/
theorem volStab_one_two : volStab 1 2 = ⊥ := by
  rw [eq_bot_iff]; intro σ hσ; rw [Subgroup.mem_bot]
  have h := (mem_volStab_one_iff (n := 2) (by decide)).mp hσ
  ext i; fin_cases i
  · exact congrArg Fin.val h.1
  · exact congrArg Fin.val h.2

/-- For `d = 1, n = 3`, `volStab 1 3 = ⊥`. -/
theorem volStab_one_three : volStab 1 3 = ⊥ := by
  rw [eq_bot_iff]; intro σ hσ; rw [Subgroup.mem_bot]
  have h := (mem_volStab_one_iff (n := 3) (by decide)).mp hσ
  ext i; fin_cases i
  · exact congrArg Fin.val h.1
  · by_contra hne
    have hv1 : (σ 1).1 ≠ 1 := fun h1 ↦ hne (by simpa using h1)
    have hlt := (σ 1).isLt
    have hs1 : σ 1 = 0 ∨ σ 1 = 2 := by
      rcases (by omega : (σ 1).1 = 0 ∨ (σ 1).1 = 2) with h' | h'
      · exact Or.inl (Fin.ext h')
      · exact Or.inr (Fin.ext h')
    rcases hs1 with he | he
    · exact absurd (σ.injective (he.trans h.1.symm)) (by decide)
    · exact absurd (σ.injective (he.trans h.2.symm)) (by decide)
  · exact congrArg Fin.val h.2

end VolStabDefs

/-! ### 2. Standard-basis probe and `volStab ≤ cyclicPolytopeAut` -/

section StandardBasisProbe

private noncomputable def basisProbe {d n : ℕ} (I : Finset (Fin n)) (hI : I.card = d) :
    Fin n → Pt d :=
  fun k ↦ ∑ r : Fin d, if I.orderEmbOfFin hI r = k then EuclideanSpace.single r 1 else 0

private lemma basisProbe_orderEmb {d n : ℕ} (I : Finset (Fin n)) (hI : I.card = d) (j : Fin d) :
    basisProbe I hI (I.orderEmbOfFin hI j) = EuclideanSpace.single j (1 : ℝ) := by
  dsimp only [basisProbe]
  rw [Finset.sum_eq_single j (fun r _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
    absurd ((I.orderEmbOfFin hI).injective heq) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
  exact ite_eq_left rfl

private lemma basisProbe_notMem {d n : ℕ} (I : Finset (Fin n)) (hI : I.card = d) {k : Fin n}
    (hk : k ∉ I) : basisProbe I hI k = 0 := by
  dsimp only [basisProbe]
  exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun heq ↦
    False.elim (hk (heq ▸ I.orderEmbOfFin_mem hI r))

private lemma plSig_signedVolWord_basisProbe {d n : ℕ} (hdn : d + 1 ≤ n)
    (I : Finset (Fin n)) (hI : I.card = d) (hG : GaleEvenness d n I) :
    plSig (by omega : 1 ≤ n) (basisProbe I hI) (signedVolWord d).ofShuffle =
      (-1 : ℝ) ^ (d + galeParity n I) := by
  rw [plSig_signedVolWord_eq_sum_galeEvenness hdn]
  have hmem : I ∈ galeBoundaryFacets d n := mem_galeBoundaryFacets_iff.mpr hG
  rw [Fintype.sum_eq_single ⟨I, hmem⟩]
  · have hmat :
        (Matrix.of fun i j : Fin d ↦
          basisProbe I hI
            (I.orderEmbOfFin (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp hmem)).1 j)
            i) = 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.one_apply]
      change (basisProbe I hI (I.orderEmbOfFin hI j)) i = if i = j then 1 else 0
      rw [basisProbe_orderEmb, PiLp.ofLp_single, Pi.single_apply]
    rw [hmat, Matrix.det_one, mul_one]
  · intro K hne
    have hKne : K.1 ≠ I := fun h ↦ hne (Subtype.ext h)
    have hKcard := (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp K.2)).1
    have hnot : ∃ j₀ : Fin d, K.1.orderEmbOfFin hKcard j₀ ∉ I := by
      by_contra hall; push Not at hall
      have hsub : K.1 ⊆ I := fun y hy ↦ by
        have hy' : y ∈ Set.range (K.1.orderEmbOfFin hKcard) := by
          rw [K.1.range_orderEmbOfFin hKcard]; exact hy
        obtain ⟨j, hj⟩ := hy'; exact hj ▸ hall j
      exact hKne (Finset.eq_of_subset_of_card_le hsub (by rw [hI, hKcard]))
    obtain ⟨j₀, hj₀⟩ := hnot
    have hcol : ∀ i : Fin d,
        basisProbe I hI (K.1.orderEmbOfFin hKcard j₀) i = 0 := fun i ↦ by
      rw [basisProbe_notMem I hI hj₀]; rfl
    rw [Matrix.det_eq_zero_of_column_eq_zero j₀ hcol, mul_zero]

/-- Every volume-preserving permutation preserves Gale evenness:
`volStab d n ≤ cyclicPolytopeAut d n`. -/
theorem volStab_le_cyclicPolytopeAut {d n : ℕ} (hdn : d + 1 ≤ n) :
    volStab d n ≤ cyclicPolytopeAut d n := by
  intro σ hσ; rw [mem_cyclicPolytopeAut_iff]; intro I hI
  have hIcard : I.card = d := (galeEvenness_iff.mp hI).1
  let y : Fin n → Pt d := permPts σ (basisProbe I hIcard)
  have hy_eq : plSig (by omega : 1 ≤ n) y (signedVolWord d).ofShuffle =
      (-1 : ℝ) ^ (d + galeParity n I) := by
    have h := (mem_volStab_iff_plSig (by omega : 1 ≤ n)).mp hσ (basisProbe I hIcard)
    rwa [plSig_signedVolWord_basisProbe hdn I hIcard hI] at h
  have hne : plSig (by omega : 1 ≤ n) y (signedVolWord d).ofShuffle ≠ 0 := by
    rw [hy_eq]; exact pow_ne_zero _ (by norm_num)
  rw [plSig_signedVolWord_eq_sum_galeEvenness hdn y] at hne
  obtain ⟨K, -, hKterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hKcard := (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp K.2)).1
  have hsub : K.1.image (σ⁻¹ : Equiv.Perm (Fin n)) ⊆ I := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hw' : w ∈ Set.range (K.1.orderEmbOfFin hKcard) := by
      rw [K.1.range_orderEmbOfFin hKcard]; exact hw
    obtain ⟨j₀, hj₀⟩ := hw'
    by_contra hnot
    have hyj : y (K.1.orderEmbOfFin hKcard j₀) = 0 := by
      dsimp only [y]; rw [permPts_apply, hj₀]
      exact basisProbe_notMem I hIcard hnot
    have hdz : (Matrix.of fun i j : Fin d ↦
        y (K.1.orderEmbOfFin hKcard j) i).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ by rw [Matrix.of_apply, hyj]; rfl
    exact hKterm (by rw [hdz, mul_zero])
  have hKeq : K.1.image (σ⁻¹ : Equiv.Perm (Fin n)) = I :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ (σ⁻¹).injective, hKcard, hIcard])
  have hIeq : I.image σ = K.1 := by
    rw [← hKeq, Finset.image_image]
    ext a
    simp only [Finset.mem_image]
    exact ⟨fun ⟨b, hb, hba⟩ ↦ by simpa [← hba] using hb,
      fun ha ↦ ⟨a, ha, by simp⟩⟩
  rw [hIeq]
  exact mem_galeBoundaryFacets_iff.mp K.2

end StandardBasisProbe

/-! ### 3. Coordinate reflection, positive volume positivity, and exact classification -/

section StabilizerClassification

private def reflectZero {d n : ℕ} (x : Fin n → Pt d) : Fin n → Pt d :=
  fun c ↦ WithLp.toLp 2 fun i ↦ if i.1 = 0 then -(x c i) else x c i

private lemma reflectZero_bvm_det {d : ℕ} (hd : 1 ≤ d) (y : Fin (d + 1) → Pt d) :
    (Affine.Simplex.borderedVertexMatrix (reflectZero y)).det =
      -(Affine.Simplex.borderedVertexMatrix y).det := by
  let i0 : Fin (d + 1) := (⟨0, hd⟩ : Fin d).succ
  have hrow : Affine.Simplex.borderedVertexMatrix (reflectZero y) =
      (Affine.Simplex.borderedVertexMatrix y).updateRow i0
        ((-1 : ℝ) • Affine.Simplex.borderedVertexMatrix y i0) := by
    ext r c; rcases eq_or_ne r i0 with rfl | hne
    · rw [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul,
        Affine.Simplex.borderedVertexMatrix_succ_apply,
        Affine.Simplex.borderedVertexMatrix_succ_apply, neg_one_mul]
      simp [reflectZero]
    · rw [Matrix.updateRow_ne hne]; cases r using Fin.cases with
      | zero => simp [Affine.Simplex.borderedVertexMatrix_zero_apply]
      | succ i =>
        have hi : i.1 ≠ 0 := fun h ↦ hne (Fin.ext (by simp [i0, h]))
        simp [Affine.Simplex.borderedVertexMatrix_succ_apply, reflectZero, hi]
  rw [hrow, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]

private lemma plSig_signedVolWord_reflectZero {d n : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    (x : Fin n → Pt d) :
    plSig (by omega : 1 ≤ n) (reflectZero x) (signedVolWord d).ofShuffle =
      -plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle := by
  rw [plSig_signedVolWord_eq_sum_galeEvenness hdn, plSig_signedVolWord_eq_sum_galeEvenness hdn,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hIcard := (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp I.2)).1
  let A := Matrix.of fun i j : Fin d ↦ x (I.1.orderEmbOfFin hIcard j) i
  have hrow : (Matrix.of fun i j : Fin d ↦
      reflectZero x (I.1.orderEmbOfFin hIcard j) i) =
      A.updateRow ⟨0, hd⟩ ((-1 : ℝ) • A ⟨0, hd⟩) := by
    ext i j; rcases eq_or_ne i ⟨0, hd⟩ with rfl | hne
    · simp [A, reflectZero]
    · rw [Matrix.updateRow_ne hne]
      have hi : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [A, reflectZero, hi]
  rw [hrow, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]; ring

private lemma pos_plSig_signedVolWord_of_isPositive {d n : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    {x : Fin n → Pt d} (hx : IsPositiveMatrix x) :
    0 < plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle := by
  have hx' := isPositiveMatrix_iff.mp hx
  rw [plSig_signedVolWord_eq_volume_of_isPositive hd hdn hx']
  let f0 : Fin (d + 1) ↪o Fin n := Fin.castLEOrderEmb hdn
  let s : Affine.Simplex ℝ (Pt d) d :=
    ⟨x ∘ f0, (Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff _).mp (hx' f0).ne'⟩
  have hvol_pos : 0 < MeasureTheory.volume.real s.closedSimplex := by
    rw [Affine.Simplex.volume_real_closedSimplex_eq_volume,
      Affine.Simplex.volume_eq_factorial_inv_abs_det_bordered, abs_of_pos (hx' f0)]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos d))) (hx' f0)
  have hsub : s.closedSimplex ⊆ convexHull ℝ (Set.range x) := by
    rw [s.closedSimplex_def]; exact convexHull_mono (Set.range_comp_subset_range f0 x)
  have hfin : MeasureTheory.volume (convexHull ℝ (Set.range x)) ≠ ⊤ :=
    ((Set.finite_range x).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  have hle : MeasureTheory.volume.real s.closedSimplex ≤
      MeasureTheory.volume.real (convexHull ℝ (Set.range x)) :=
    MeasureTheory.measureReal_mono hsub hfin
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) (lt_of_lt_of_le hvol_pos hle)

private lemma not_mem_volStab_of_flips_pos {d n : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    {σ : Equiv.Perm (Fin n)} {x : Fin n → Pt d} (hx : IsPositiveMatrix x)
    (hflip : ∀ f : Fin (d + 1) ↪o Fin n,
      (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det < 0) :
    σ ∉ volStab d n := by
  intro hmem
  have hy_pos : IsPositiveMatrix (reflectZero (permPts σ x)) :=
    isPositiveMatrix_iff.mpr fun f ↦ by
      rw [show reflectZero (permPts σ x) ∘ f = reflectZero (permPts σ x ∘ f) from rfl,
        reflectZero_bvm_det hd]
      exact neg_pos.mpr (hflip f)
  have hpy := pos_plSig_signedVolWord_of_isPositive hd hdn hy_pos
  rw [plSig_signedVolWord_reflectZero hd hdn] at hpy
  have hpx := pos_plSig_signedVolWord_of_isPositive hd hdn hx
  have heq := (mem_volStab_iff_plSig (by omega : 1 ≤ n)).mp hmem x
  linarith

/-- Reversing control-point order scales `plSig` of `signedVolWord d` by `(-1) ^ (d*(d+1)/2)`. -/
theorem plSig_signedVolWord_permPts_revPerm {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    plSig hn (permPts Fin.revPerm x) (signedVolWord d).ofShuffle =
      (-1 : ℝ) ^ (d * (d + 1) / 2) * plSig hn x (signedVolWord d).ofShuffle := by
  have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
    inv_eq_of_mul_eq_one_left (Equiv.Perm.ext Fin.rev_rev)
  have hrev_eq : permPts (Fin.revPerm : Equiv.Perm (Fin n)) x = x ∘ Fin.rev :=
    funext fun i ↦ by rw [permPts_apply, hinv]; rfl
  have hrev_sig := PathSignature.polygonalSignature_reverse
    (fun r : Fin (n - 1 + 1) ↦ x (r.cast (Nat.sub_add_cancel hn))) (signedVolWord d).ofShuffle
  nth_rw 1 [plSig_def]
  rw [hrev_eq,
    show (fun j : Fin (n - 1 + 1) ↦ (x ∘ Fin.rev) (j.cast (Nat.sub_add_cancel hn))) =
      fun j ↦ (fun r ↦ x (r.cast (Nat.sub_add_cancel hn))) j.rev from
      funext fun j ↦ congrArg x (Fin.ext (by simp [Fin.val_rev]; omega)),
    hrev_sig, ← TauCeti.ShuffleTensorWords.ofShuffle_antipode, ← plSig_def,
    ← aeval_sigPolyHom hn, sigPolyHom_signedVolWord_antipode, map_smul, map_smul, smul_eq_mul,
    aeval_sigPolyHom hn]; exact hn

private lemma odd_galeEven_contains_endpoint {d n : ℕ} (hd : Odd d) (hdn : d + 1 ≤ n)
    {I : Finset (Fin n)} (hG : GaleEvenness d n I) :
    (⟨0, by omega⟩ : Fin n) ∈ I ∨ (⟨n - 1, by omega⟩ : Fin n) ∈ I := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  by_contra hnot; push Not at hnot
  have h1 : (I.filter (z0 < ·)).card = d := by
    rw [Finset.filter_true_of_mem fun y hy ↦ Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hz ↦
      hnot.1 ((Fin.ext hz : y = ⟨0, by omega⟩) ▸ hy)), (galeEvenness_iff.mp hG).1]
  have h2 : (I.filter (zn < ·)).card = 0 := by
    rw [Finset.filter_eq_empty_iff.mpr fun y _ hlt ↦ not_le_of_gt (Fin.lt_def.mp hlt)
      (Nat.le_pred_of_lt y.isLt), Finset.card_empty]
  have heq := (galeEvenness_iff.mp hG).2 z0 hnot.1 zn hnot.2
  rw [h1, h2] at heq
  exact Nat.not_even_iff_odd.mpr hd (heq.mpr Even.zero)

/-- For odd `d ≥ 2`, swapping endpoints `0` and `n - 1` negates `plSig` of `signedVolWord d`. -/
theorem plSig_signedVolWord_permPts_swap_zero_last_of_odd {d n : ℕ} (hd2 : 2 ≤ d) (hd : Odd d)
    (hdn : d + 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let sw : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩
    plSig (by omega : 1 ≤ n) (permPts sw x) (signedVolWord d).ofShuffle =
      -plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle := by
  classical
  intro sw
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  have hz_lt : z0 < zn := Fin.lt_def.mpr (by dsimp [z0, zn]; omega)
  have hsw_aut : sw ∈ cyclicPolytopeAut d n := swap_zero_last_mem_cyclicPolytopeAut hd (by omega)
  have hsw_inv : sw⁻¹ = sw := Equiv.swap_inv z0 zn
  rw [plSig_signedVolWord_eq_sum_galeEvenness hdn, plSig_signedVolWord_eq_sum_galeEvenness hdn,
    ← Finset.sum_neg_distrib]
  let φ : galeBoundaryFacets d n ≃ galeBoundaryFacets d n :=
    { toFun := fun I ↦ ⟨I.1.image sw,
        mem_galeBoundaryFacets_iff.mpr
          (mem_cyclicPolytopeAut_iff.mp hsw_aut I.1 (mem_galeBoundaryFacets_iff.mp I.2))⟩
      invFun := fun I ↦ ⟨I.1.image sw,
        mem_galeBoundaryFacets_iff.mpr
          (mem_cyclicPolytopeAut_iff.mp hsw_aut I.1 (mem_galeBoundaryFacets_iff.mp I.2))⟩
      left_inv := fun I ↦ Subtype.ext (by ext a; simp [sw])
      right_inv := fun I ↦ Subtype.ext (by ext a; simp [sw]) }
  rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hI_g : GaleEvenness d n I.1 := mem_galeBoundaryFacets_iff.mp I.2
  have hI'_g : GaleEvenness d n (φ I).1 := mem_galeBoundaryFacets_iff.mp (φ I).2
  have hIc : I.1.card = d := (galeEvenness_iff.mp hI_g).1
  have hI'c : (φ I).1.card = d := (galeEvenness_iff.mp hI'_g).1
  let e := I.1.orderEmbOfFin hIc
  let e' := (φ I).1.orderEmbOfFin hI'c
  have hrange : Set.range e = (I.1 : Set (Fin n)) := I.1.range_orderEmbOfFin hIc
  have hrange' : Set.range e' = ((φ I).1 : Set (Fin n)) := (φ I).1.range_orderEmbOfFin hI'c
  have hmat_lhs : (Matrix.of fun i j : Fin d ↦ permPts sw x (e' j) i) =
      Matrix.of fun i j : Fin d ↦ x (sw (e' j)) i := by
    ext i j; rw [Matrix.of_apply, Matrix.of_apply, permPts_apply, hsw_inv]
  rw [hmat_lhs]
  change (-1 : ℝ) ^ (d + galeParity n (φ I).1) *
      (Matrix.of fun i j : Fin d ↦ x (sw (e' j)) i).det =
    -((-1 : ℝ) ^ (d + galeParity n I.1) *
      (Matrix.of fun i j : Fin d ↦ x (e j) i).det)
  by_cases hz0 : z0 ∈ I.1
  · by_cases hzn' : zn ∈ I.1
    · have hIeq : (φ I).1 = I.1 := by
        ext a
        change a ∈ I.1.image sw ↔ a ∈ I.1
        rw [Finset.mem_image]
        constructor
        · rintro ⟨b, hb, rfl⟩
          rcases eq_or_ne b z0 with rfl | hb0
          · rw [show sw z0 = zn from Equiv.swap_apply_left z0 zn]; exact hzn'
          rcases eq_or_ne b zn with rfl | hbn
          · rw [show sw zn = z0 from Equiv.swap_apply_right z0 zn]; exact hz0
          · rwa [Equiv.swap_apply_of_ne_of_ne hb0 hbn]
        · intro ha
          rcases eq_or_ne a z0 with rfl | ha0
          · exact ⟨zn, hzn', Equiv.swap_apply_right z0 zn⟩
          rcases eq_or_ne a zn with rfl | han
          · exact ⟨z0, hz0, Equiv.swap_apply_left z0 zn⟩
          · exact ⟨a, ha, Equiv.swap_apply_of_ne_of_ne ha0 han⟩
      have hpar : galeParity n (φ I).1 = galeParity n I.1 := congrArg (galeParity n) hIeq
      have he0 : e ⟨0, by omega⟩ = z0 := by
        obtain ⟨j, hj⟩ := (hrange.symm.subset hz0 : z0 ∈ Set.range e)
        exact le_antisymm (hj ▸ e.monotone (Fin.le_def.mpr (Nat.zero_le j.1)))
          (Fin.le_def.mpr (Nat.zero_le _))
      have he_last : e ⟨d - 1, by omega⟩ = zn := by
        obtain ⟨j, hj⟩ := (hrange.symm.subset hzn' : zn ∈ Set.range e)
        exact le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt (e ⟨d - 1, by omega⟩).isLt))
          (hj ▸ e.monotone (Fin.le_def.mpr (Nat.le_pred_of_lt j.isLt)))
      have he'eq (j : Fin d) : e' j = e j := by
        have hsub : (φ I).1 = I.1 := hIeq
        exact (congrFun (Finset.orderEmbOfFin_unique hI'c
          (fun k ↦ hsub ▸ I.1.orderEmbOfFin_mem hIc k) e.strictMono) j).symm
      have hcol : ∀ j : Fin d,
          sw (e' j) = e (Equiv.swap ⟨0, by omega⟩ ⟨d - 1, by omega⟩ j) := by
        intro j; rw [he'eq j]
        rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj0
        · rw [Equiv.swap_apply_left, he0, he_last]; exact Equiv.swap_apply_left z0 zn
        rcases eq_or_ne j ⟨d - 1, by omega⟩ with rfl | hjn
        · rw [Equiv.swap_apply_right, he_last, he0]; exact Equiv.swap_apply_right z0 zn
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hjn]
          have hej0 : e j ≠ z0 := fun h ↦ hj0 (e.injective (h.trans he0.symm))
          have hejn : e j ≠ zn := fun h ↦ hjn (e.injective (h.trans he_last.symm))
          exact Equiv.swap_apply_of_ne_of_ne hej0 hejn
      have hmat : (Matrix.of fun i j : Fin d ↦ x (sw (e' j)) i) =
          (Matrix.of fun i j : Fin d ↦ x (e j) i).submatrix id
            ⇑(Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨d - 1, by omega⟩) := by
        ext i j; simp [hcol j]
      rw [hpar, hmat, Matrix.det_permute', Equiv.Perm.sign_swap
        (Fin.ne_of_val_ne (by dsimp; omega))]
      norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hz0' : z0 ∉ (φ I).1 := fun hm ↦ hzn' <| by
        change z0 ∈ I.1.image sw at hm
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hm
        have hbz : b = zn := sw.injective (hbe.trans (Equiv.swap_apply_right z0 zn).symm)
        exact hbz ▸ hb
      have hzn_in : zn ∈ (φ I).1 := by
        change zn ∈ I.1.image sw
        exact Finset.mem_image.mpr ⟨z0, hz0, Equiv.swap_apply_left z0 zn⟩
      have he'eq (j : Fin (m + 1)) : sw (e' j) = e (finRotate (m + 1) j) := by
        have hlast_zn : e' (Fin.last m) = zn := by
          obtain ⟨j, hj⟩ := (hrange'.symm.subset hzn_in : zn ∈ Set.range e')
          exact le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt (e' (Fin.last m)).isLt))
            (hj ▸ e'.monotone (Fin.le_last j))
        have hrot_sm : StrictMono (fun j : Fin (m + 1) ↦ sw (e' ((finRotate (m + 1))⁻¹ j))) := by
          intro a b hab
          dsimp only
          have haz : e' ((finRotate (m + 1))⁻¹ a) ≠ z0 := fun h ↦
            hz0' (h ▸ (φ I).1.orderEmbOfFin_mem hI'c _)
          have hbz : e' ((finRotate (m + 1))⁻¹ b) ≠ z0 := fun h ↦
            hz0' (h ▸ (φ I).1.orderEmbOfFin_mem hI'c _)
          have hinv0 : (finRotate (m + 1))⁻¹ 0 = Fin.last m :=
            (finRotate (m + 1)).symm_apply_eq.mpr (by simp)
          have hinv_succ (k : Fin m) : (finRotate (m + 1))⁻¹ k.succ = k.castSucc :=
            (finRotate (m + 1)).symm_apply_eq.mpr (by simp)
          induction a using Fin.cases with
          | zero =>
            rw [hinv0, hlast_zn, Equiv.swap_apply_right]
            have hbz0 : sw (e' ((finRotate (m + 1))⁻¹ b)) ≠ z0 := fun h ↦ by
              have hb1 : e' ((finRotate (m + 1))⁻¹ b) = zn := sw.injective
                (h.trans (Equiv.swap_apply_right z0 zn).symm)
              have hb2 : (finRotate (m + 1))⁻¹ b = Fin.last m :=
                e'.injective (hb1.trans hlast_zn.symm)
              have hb0 : b = 0 := by
                have hb3 := (finRotate (m + 1)).symm_apply_eq.mp (hb2.trans hinv0.symm)
                rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hb3
              exact hab.ne' hb0
            exact Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hbz0))
          | succ k₁ =>
            obtain ⟨k₂, rfl⟩ := Fin.exists_succ_eq.mpr hab.ne_zero
            rw [hinv_succ k₁, hinv_succ k₂]
            have hlt_k : k₁.castSucc < k₂.castSucc :=
              Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp hab)
            have hlt_e' : e' k₁.castSucc < e' k₂.castSucc := e'.lt_iff_lt.mpr hlt_k
            have hlt_e'_last : e' k₂.castSucc < zn :=
              (e'.lt_iff_lt.mpr (Fin.castSucc_lt_last k₂)).trans_eq hlast_zn
            rw [Equiv.swap_apply_of_ne_of_ne (by rwa [hinv_succ] at haz)
                (hlt_e'.trans hlt_e'_last).ne,
              Equiv.swap_apply_of_ne_of_ne (by rwa [hinv_succ] at hbz) hlt_e'_last.ne]
            exact hlt_e'
        have hmem_I : ∀ j : Fin (m + 1), sw (e' ((finRotate (m + 1))⁻¹ j)) ∈ I.1 := fun j ↦ by
          have hm := (φ I).1.orderEmbOfFin_mem hI'c ((finRotate (m + 1))⁻¹ j)
          change _ ∈ I.1.image sw at hm
          obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
          have hss : sw (sw a) = a := by
            have := sw.symm_apply_apply a
            rwa [← Equiv.Perm.inv_def, hsw_inv] at this
          rwa [← hae, hss]
        have heq_f : (fun j : Fin (m + 1) ↦ sw (e' ((finRotate (m + 1))⁻¹ j))) = e :=
          Finset.orderEmbOfFin_unique hIc hmem_I hrot_sm
        have h1 := congrFun heq_f (finRotate (m + 1) j)
        change sw (e' ((finRotate (m + 1))⁻¹ (finRotate (m + 1) j))) = e (finRotate (m + 1) j)
          at h1
        rwa [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
      have hmat : (Matrix.of fun i j : Fin (m + 1) ↦ x (sw (e' j)) i) =
          (Matrix.of fun i j : Fin (m + 1) ↦ x (e j) i).submatrix id ⇑(finRotate (m + 1)) := by
        ext i j; simp [he'eq j]
      have hpI : Even (galeParity n I.1) := by
        rw [even_galeParity_iff hI_g hzn']
        rw [Finset.filter_eq_empty_iff.mpr fun y _ hlt ↦ not_le_of_gt (Fin.lt_def.mp hlt)
          (Nat.le_pred_of_lt y.isLt), Finset.card_empty]
        exact Even.zero
      have hpI' : Odd (galeParity n (φ I).1) := by
        rw [← Nat.not_even_iff_odd, even_galeParity_iff hI'_g hz0']
        rw [Finset.filter_true_of_mem fun y hy ↦ Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hz ↦
          hz0' ((Fin.ext (by simpa [z0] using hz) : y = z0) ▸ hy)), hI'c]
        exact Nat.not_even_iff_odd.mpr hd
      have hs_rot : (Equiv.Perm.sign (finRotate (m + 1)) : ℝ) = 1 := by
        rw [sign_finRotate]
        have hm_ev : Even (m + 1 - 1) := by obtain ⟨k, hk⟩ := hd; exact ⟨k, by omega⟩
        rw [hm_ev.neg_one_pow]; norm_num
      rw [hmat, Matrix.det_permute', hs_rot, one_mul]
      rw [(Odd.add_even hd hpI).neg_one_pow, (Odd.add_odd hd hpI').neg_one_pow]; ring
  · have hzn : zn ∈ I.1 := (odd_galeEven_contains_endpoint hd hdn hI_g).resolve_left hz0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hz0' : z0 ∈ (φ I).1 := by
      change z0 ∈ I.1.image sw
      exact Finset.mem_image.mpr ⟨zn, hzn, Equiv.swap_apply_right z0 zn⟩
    have hzn' : zn ∉ (φ I).1 := fun hm ↦ hz0 <| by
      change zn ∈ I.1.image sw at hm
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hm
      have hbz : b = z0 := sw.injective (hbe.trans (Equiv.swap_apply_left z0 zn).symm)
      exact hbz ▸ hb
    have hpI : Odd (galeParity n I.1) := by
      rw [← Nat.not_even_iff_odd, even_galeParity_iff hI_g hz0]
      rw [Finset.filter_true_of_mem fun y hy ↦ Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hz ↦
        hz0 ((Fin.ext (by simpa [z0] using hz) : y = z0) ▸ hy)), hIc]
      exact Nat.not_even_iff_odd.mpr hd
    have hpI' : Even (galeParity n (φ I).1) := by
      rw [even_galeParity_iff hI'_g hzn']
      rw [Finset.filter_eq_empty_iff.mpr fun y _ hlt ↦ not_le_of_gt (Fin.lt_def.mp hlt)
        (Nat.le_pred_of_lt y.isLt), Finset.card_empty]
      exact Even.zero
    have he'eq (j : Fin (m + 1)) : e j = sw (e' (finRotate (m + 1) j)) := by
      have hlast_zn : e (Fin.last m) = zn := by
        obtain ⟨j, hj⟩ := (hrange.symm.subset hzn : zn ∈ Set.range e)
        exact le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt (e (Fin.last m)).isLt))
          (hj ▸ e.monotone (Fin.le_last j))
      have hrot_sm : StrictMono (fun j : Fin (m + 1) ↦ sw (e ((finRotate (m + 1))⁻¹ j))) := by
        intro a b hab
        dsimp only
        have haz : e ((finRotate (m + 1))⁻¹ a) ≠ z0 := fun h ↦ hz0 (h ▸ I.1.orderEmbOfFin_mem hIc _)
        have hbz : e ((finRotate (m + 1))⁻¹ b) ≠ z0 := fun h ↦ hz0 (h ▸ I.1.orderEmbOfFin_mem hIc _)
        have hinv0 : (finRotate (m + 1))⁻¹ 0 = Fin.last m :=
          (finRotate (m + 1)).symm_apply_eq.mpr (by simp)
        have hinv_succ (k : Fin m) : (finRotate (m + 1))⁻¹ k.succ = k.castSucc :=
          (finRotate (m + 1)).symm_apply_eq.mpr (by simp)
        induction a using Fin.cases with
        | zero =>
          rw [hinv0, hlast_zn, Equiv.swap_apply_right]
          have hbz0 : sw (e ((finRotate (m + 1))⁻¹ b)) ≠ z0 := fun h ↦ by
            have hb1 : e ((finRotate (m + 1))⁻¹ b) = zn := sw.injective
              (h.trans (Equiv.swap_apply_right z0 zn).symm)
            have hb2 : (finRotate (m + 1))⁻¹ b = Fin.last m := e.injective (hb1.trans hlast_zn.symm)
            have hb0 : b = 0 := by
              have hb3 := (finRotate (m + 1)).symm_apply_eq.mp (hb2.trans hinv0.symm)
              rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hb3
            exact hab.ne' hb0
          exact Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hbz0))
        | succ k₁ =>
          obtain ⟨k₂, rfl⟩ := Fin.exists_succ_eq.mpr hab.ne_zero
          rw [hinv_succ k₁, hinv_succ k₂]
          have hlt_k : k₁.castSucc < k₂.castSucc :=
            Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp hab)
          have hlt_e : e k₁.castSucc < e k₂.castSucc := e.lt_iff_lt.mpr hlt_k
          have hlt_e_last : e k₂.castSucc < zn :=
            (e.lt_iff_lt.mpr (Fin.castSucc_lt_last k₂)).trans_eq hlast_zn
          rw [Equiv.swap_apply_of_ne_of_ne (by rwa [hinv_succ] at haz) (hlt_e.trans hlt_e_last).ne,
            Equiv.swap_apply_of_ne_of_ne (by rwa [hinv_succ] at hbz) hlt_e_last.ne]
          exact hlt_e
      have hmem_I' : ∀ j : Fin (m + 1), sw (e ((finRotate (m + 1))⁻¹ j)) ∈ (φ I).1 := fun j ↦ by
        change _ ∈ I.1.image sw
        exact Finset.mem_image.mpr ⟨e ((finRotate (m + 1))⁻¹ j), I.1.orderEmbOfFin_mem hIc _, rfl⟩
      have heq_f : (fun j : Fin (m + 1) ↦ sw (e ((finRotate (m + 1))⁻¹ j))) = e' :=
        Finset.orderEmbOfFin_unique hI'c hmem_I' hrot_sm
      have h1 := congrArg sw (congrFun heq_f (finRotate (m + 1) j))
      change sw (sw (e ((finRotate (m + 1))⁻¹ (finRotate (m + 1) j)))) =
        sw (e' (finRotate (m + 1) j)) at h1
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
      have hss : sw (sw (e j)) = e j := by
        have := sw.symm_apply_apply (e j)
        rwa [← Equiv.Perm.inv_def, hsw_inv] at this
      exact hss.symm.trans h1
    have hmat : (Matrix.of fun i j : Fin (m + 1) ↦ x (e j) i) =
        (Matrix.of fun i j : Fin (m + 1) ↦ x (sw (e' j)) i).submatrix id ⇑(finRotate (m + 1)) := by
      ext i j; simp [he'eq j]
    have hs_rot : (Equiv.Perm.sign (finRotate (m + 1)) : ℝ) = 1 := by
      rw [sign_finRotate]
      have hm_ev : Even (m + 1 - 1) := by obtain ⟨k, hk⟩ := hd; exact ⟨k, by omega⟩
      rw [hm_ev.neg_one_pow]; norm_num
    rw [hmat, Matrix.det_permute', hs_rot, one_mul]
    rw [(Odd.add_odd hd hpI).neg_one_pow, (Odd.add_even hd hpI').neg_one_pow]; ring

private lemma revPerm_mul_finRotate_eq {n : ℕ} (hn : 1 ≤ n) :
    (Fin.revPerm : Equiv.Perm (Fin n)) * finRotate n * Fin.revPerm = (finRotate n)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Equiv.Perm.ext fun i ↦ ?_)
  rcases n with _ | m; · omega
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Fin.revPerm_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [finRotate_last, Fin.rev_zero, finRotate_last, Fin.rev_zero]
  · have hsucc : finRotate (m + 1) j.castSucc = j.succ := by simp
    rw [hsucc]
    let k : Fin m := ⟨m - (j.1 + 1), by omega⟩
    have hk : j.succ.rev = k.castSucc := Fin.ext (by simp [k, Fin.val_rev])
    rw [hk, show finRotate (m + 1) k.castSucc = k.succ by simp]
    exact Fin.ext (by simp [k, Fin.val_rev]; omega)

private lemma mem_closure_revPerm_finRotate_split {n : ℕ} (hn : 1 ≤ n)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Subgroup.closure ({Fin.revPerm, finRotate n} : Set (Equiv.Perm (Fin n)))) :
    σ ∈ Subgroup.zpowers (finRotate n) ∨
      (Fin.revPerm : Equiv.Perm (Fin n)) * σ ∈ Subgroup.zpowers (finRotate n) := by
  let H := Subgroup.zpowers (finRotate n)
  have hrev2 : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 :=
    Equiv.Perm.ext Fin.rev_rev
  have hconj (g : Equiv.Perm (Fin n)) (hg : g ∈ H) :
      Fin.revPerm * g * Fin.revPerm ∈ H := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hinv_rev : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
      inv_eq_of_mul_eq_one_left hrev2
    have hc : Fin.revPerm * (finRotate n ^ k) * Fin.revPerm =
        (Fin.revPerm * finRotate n * Fin.revPerm) ^ k := by
      have hmap := map_zpow (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin n))) (finRotate n) k
      simpa only [MulAut.conj_apply, hinv_rev] using hmap
    rw [hc, revPerm_mul_finRotate_eq hn]
    exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) k
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · right; rw [hrev2]; exact H.one_mem
    · left; exact Subgroup.mem_zpowers _
  | one => left; exact H.one_mem
  | mul x y _ _ ihx ihy =>
    rcases ihx with hx | hx <;> rcases ihy with hy | hy
    · left; exact H.mul_mem hx hy
    · right
      have h1 : (Fin.revPerm : Equiv.Perm (Fin n)) * (x * y) =
          (Fin.revPerm * x * Fin.revPerm) * (Fin.revPerm * y) := by
        calc (Fin.revPerm : Equiv.Perm (Fin n)) * (x * y)
            = Fin.revPerm * x * 1 * y := by rw [mul_one, mul_assoc]
          _ = Fin.revPerm * x * (Fin.revPerm * Fin.revPerm) * y := by rw [hrev2]
          _ = (Fin.revPerm * x * Fin.revPerm) * (Fin.revPerm * y) := by
              simp only [mul_assoc]
      rw [h1]; exact H.mul_mem (hconj x hx) hy
    · right; rw [← mul_assoc]; exact H.mul_mem hx hy
    · left
      have h1 : x * y = (Fin.revPerm * (Fin.revPerm * x) * Fin.revPerm) *
          (Fin.revPerm * y) := by
        have hx' : Fin.revPerm * (Fin.revPerm * x) = x := by
          rw [← mul_assoc, hrev2, one_mul]
        have hy' : Fin.revPerm * (Fin.revPerm * y) = y := by
          rw [← mul_assoc, hrev2, one_mul]
        calc x * y
            = (Fin.revPerm * (Fin.revPerm * x)) * (Fin.revPerm * (Fin.revPerm * y)) := by
              rw [hx', hy']
          _ = (Fin.revPerm * (Fin.revPerm * x) * Fin.revPerm) * (Fin.revPerm * y) := by
              simp only [mul_assoc]
      rw [h1]; exact H.mul_mem (hconj _ hx) hy
  | inv x _ ihx =>
    rcases ihx with hx | hx
    · left; exact H.inv_mem hx
    · right
      have h1 : (Fin.revPerm : Equiv.Perm (Fin n)) * x⁻¹ =
          Fin.revPerm * (Fin.revPerm * x)⁻¹ * Fin.revPerm := by
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [h1]; exact hconj _ (H.inv_mem hx)

/-- For even `d` and `d + 1 ≤ n`, `volStab d n = posMatStab d n`. -/
theorem volStab_even_eq_posMatStab {d n : ℕ} (hd : Even d) (hdn : d + 1 ≤ n) :
    volStab d n = posMatStab d n := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · rw [volStab_zero_eq_top, posMatStab_zero_eq_top]
  have hd2 : 2 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  refine le_antisymm ?_ (posMatStab_le_volStab hdpos hdn)
  intro σ hσ
  have haut := volStab_le_cyclicPolytopeAut hdn hσ
  rcases lt_trichotomy n (d + 2) with hlt | heq | hgt
  · obtain rfl : n = d + 1 := by omega
    rw [posMatStab_simplex_eq_alternating, Equiv.Perm.mem_alternatingGroup]
    by_contra hne
    have hsign : (Equiv.Perm.sign σ : ℝ) = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · exact absurd h1 hne
      · simp [h1]
    obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d (d + 1)
    rw [mem_positiveMatrices_iff] at hx₀
    have hflip : ∀ f : Fin (d + 1) ↪o Fin (d + 1),
        (Affine.Simplex.borderedVertexMatrix (permPts σ x₀ ∘ f)).det < 0 := fun f ↦ by
      let idEmb : Fin (d + 1) ↪o Fin (d + 1) := OrderEmbedding.ofStrictMono id fun _ _ h ↦ h
      have hf : f = idEmb := RelEmbedding.ext fun r ↦ congrArg
        (fun g : Fin (d + 1) ↪o Fin (d + 1) ↦ g r)
        ((Finset.orderEmbOfFin_unique' (f := f) (by simp) fun _ ↦ Finset.mem_univ _).trans
          (Finset.orderEmbOfFin_unique' (f := idEmb) (by simp) fun _ ↦ Finset.mem_univ _).symm)
      subst hf
      have hcomp : Affine.Simplex.borderedVertexMatrix (permPts σ x₀ ∘ idEmb) =
          (Affine.Simplex.borderedVertexMatrix (x₀ ∘ idEmb)).submatrix id ⇑σ⁻¹ := by
        have hid (k : Fin (d + 1)) : idEmb k = k := rfl
        ext r c; refine Fin.cases (by simp) (fun _ ↦ ?_) r
        simp [Affine.Simplex.borderedVertexMatrix_succ_apply, permPts_apply, hid]
      rw [hcomp, Matrix.det_permute', Equiv.Perm.sign_inv, hsign, neg_one_mul]
      exact neg_lt_zero.mpr (isPositiveMatrix_iff.mp hx₀ idEmb)
    exact not_mem_volStab_of_flips_pos hdpos hdn hx₀ hflip hσ
  · subst heq
    let τ : cyclicPolytopeAut d (d + 2) := ⟨σ, haut⟩
    let w := cyclicPolytopeAutEvenSuccEquiv hd τ
    let s : ℤˣ := if Even (d / 2) then evenWreathBaseSignHom ((d + 2) / 2) w
      else evenWreathSignHom ((d + 2) / 2) w
    rcases Int.units_eq_one_or s with hs1 | hs1
    · rw [mem_posMatStab_iff]; intro x hx; refine isPositiveMatrix_iff.mpr fun f ↦ ?_
      have hm := (even_succ_wreath_minor_sign hd τ (hasConstMinorSign_iff.mpr (Or.inl hx)) f).1
        (isPositiveMatrix_iff.mp hx f)
      have hsR : (s : ℝ) = 1 := by rw [hs1]; norm_num
      change 0 < (s : ℝ) * (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det at hm
      rwa [hsR, one_mul] at hm
    · exfalso
      obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d (d + 2)
      rw [mem_positiveMatrices_iff] at hx₀
      have hflip : ∀ f : Fin (d + 1) ↪o Fin (d + 2),
          (Affine.Simplex.borderedVertexMatrix (permPts σ x₀ ∘ f)).det < 0 := fun f ↦ by
        have hm := (even_succ_wreath_minor_sign hd τ
          (hasConstMinorSign_iff.mpr (Or.inl hx₀)) f).1 (isPositiveMatrix_iff.mp hx₀ f)
        have hsR : (s : ℝ) = -1 := by rw [hs1]; norm_num
        change 0 < (s : ℝ) * (Affine.Simplex.borderedVertexMatrix (permPts σ x₀ ∘ f)).det at hm
        rw [hsR, neg_one_mul] at hm; linarith
      exact not_mem_volStab_of_flips_pos hdpos hdn hx₀ hflip hσ
  · by_cases hdiv : Even (d / 2)
    · rwa [posMatStab_even_ge_even hd2 hd hgt hdiv]
    · have hodd : Odd (d / 2) := Nat.not_even_iff_odd.mp hdiv
      have hc := cyclicPolytopeAut_even_ge_le_closure hd2 hd hgt haut
      rcases mem_closure_revPerm_finRotate_split (by omega) hc with hmem | hmem
      · rw [posMatStab_even_ge_odd hd2 hd hgt hodd]; exact hmem
      · exfalso
        have hrot : finRotate n ∈ posMatStab d n := by
          rw [posMatStab_even_ge_odd hd2 hd hgt hodd]; exact Subgroup.mem_zpowers _
        have hrev_in : (Fin.revPerm : Equiv.Perm (Fin n)) ∈ volStab d n := by
          have hmem' : (Fin.revPerm * σ) ∈ posMatStab d n := by
            rw [posMatStab_even_ge_odd hd2 hd hgt hodd]; exact hmem
          have hrev_eq : (Fin.revPerm : Equiv.Perm (Fin n)) = (Fin.revPerm * σ) * σ⁻¹ := by
            simp [mul_assoc]
          rw [hrev_eq]
          exact (volStab d n).mul_mem (posMatStab_le_volStab hdpos hdn hmem')
            ((volStab d n).inv_mem hσ)
        obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d n
        rw [mem_positiveMatrices_iff] at hx₀
        have hflip : ∀ f : Fin (d + 1) ↪o Fin n,
            (Affine.Simplex.borderedVertexMatrix (permPts Fin.revPerm x₀ ∘ f)).det < 0 :=
          fun f ↦ by
            obtain ⟨g, hg⟩ := borderedVertexMatrix_permPts_revPerm x₀ f
            rw [hg, neg_one_pow_succ_choose_two_even hd, ite_eq_right hdiv, neg_one_mul]
            exact neg_lt_zero.mpr (isPositiveMatrix_iff.mp hx₀ g)
        exact not_mem_volStab_of_flips_pos hdpos hdn hx₀ hflip hrev_in

/-- For odd `d` and `n = d + 1`, `volStab d (d + 1) = posMatStab d (d + 1)`. -/
theorem volStab_odd_simplex_eq_posMatStab {d : ℕ} (hd : Odd d) :
    volStab d (d + 1) = posMatStab d (d + 1) := by
  have hdpos : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  refine le_antisymm ?_ (posMatStab_le_volStab hdpos le_rfl)
  intro σ hσ
  rw [posMatStab_simplex_eq_alternating, Equiv.Perm.mem_alternatingGroup]
  by_contra hne
  have hsign : (Equiv.Perm.sign σ : ℝ) = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · exact absurd h1 hne
    · simp [h1]
  obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d (d + 1)
  rw [mem_positiveMatrices_iff] at hx₀
  have hflip : ∀ f : Fin (d + 1) ↪o Fin (d + 1),
      (Affine.Simplex.borderedVertexMatrix (permPts σ x₀ ∘ f)).det < 0 := fun f ↦ by
    let idEmb : Fin (d + 1) ↪o Fin (d + 1) := OrderEmbedding.ofStrictMono id fun _ _ h ↦ h
    have hf : f = idEmb := RelEmbedding.ext fun r ↦ congrArg
      (fun g : Fin (d + 1) ↪o Fin (d + 1) ↦ g r)
      ((Finset.orderEmbOfFin_unique' (f := f) (by simp) fun _ ↦ Finset.mem_univ _).trans
        (Finset.orderEmbOfFin_unique' (f := idEmb) (by simp) fun _ ↦ Finset.mem_univ _).symm)
    subst hf
    have hcomp : Affine.Simplex.borderedVertexMatrix (permPts σ x₀ ∘ idEmb) =
        (Affine.Simplex.borderedVertexMatrix (x₀ ∘ idEmb)).submatrix id ⇑σ⁻¹ := by
      have hid (k : Fin (d + 1)) : idEmb k = k := rfl
      ext r c; refine Fin.cases (by simp) (fun _ ↦ ?_) r
      simp [Affine.Simplex.borderedVertexMatrix_succ_apply, permPts_apply, hid]
    rw [hcomp, Matrix.det_permute', Equiv.Perm.sign_inv, hsign, neg_one_mul]
    exact neg_lt_zero.mpr (isPositiveMatrix_iff.mp hx₀ idEmb)
  exact not_mem_volStab_of_flips_pos hdpos le_rfl hx₀ hflip hσ

/-- For odd `d` and `n = d + 2`, `volStab d (d + 2) = posMatStab d (d + 2)`. -/
theorem volStab_odd_succ_eq_posMatStab {d : ℕ} (hd : Odd d) :
    volStab d (d + 2) = posMatStab d (d + 2) := by
  have hdpos : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  refine le_antisymm ?_ (posMatStab_le_volStab hdpos (by omega))
  intro σ hσ
  have haut := volStab_le_cyclicPolytopeAut (by omega) hσ
  rw [posMatStab_odd_succ_eq hd, Subgroup.mem_inf, Equiv.Perm.mem_alternatingGroup]
  refine ⟨?_, haut⟩
  by_contra hne
  have hsign : (Equiv.Perm.sign σ : ℝ) = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · exact absurd h1 hne
    · simp [h1]
  have hpar := (mem_cyclicPolytopeAut_odd_succ_iff hd).mp haut
  obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d (d + 2)
  rw [mem_positiveMatrices_iff] at hx₀
  have hflip : ∀ f : Fin (d + 1) ↪o Fin (d + 2),
      (Affine.Simplex.borderedVertexMatrix (permPts σ x₀ ∘ f)).det < 0 := fun f ↦
    (minor_sign_of_parity_pres hpar x₀ (hasConstMinorSign_iff.mpr (Or.inl hx₀)) f).2.1 hsign
      (isPositiveMatrix_iff.mp hx₀ f)
  exact not_mem_volStab_of_flips_pos hdpos (by omega) hx₀ hflip hσ

private lemma neg_one_pow_tri_odd {d : ℕ} (hd : Odd d) :
    (-1 : ℝ) ^ (d * (d + 1) / 2) = if Even ((d + 1) / 2) then 1 else -1 := by
  obtain ⟨k, rfl⟩ := hd
  have hch : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show (2 * k + 1) * (2 * (k + 1)) = 2 * ((2 * k + 1) * (k + 1)) by ring,
      Nat.mul_div_right _ two_pos]
  rw [hch, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  by_cases hk : Even (k + 1)
  · simp only [hk, ↓reduceIte]; exact (hk.mul_left (2 * k + 1)).neg_one_pow
  · simp only [hk, ↓reduceIte]
    exact (Odd.mul ⟨k, rfl⟩ (Nat.not_even_iff_odd.mp hk)).neg_one_pow

/-- For odd `d`, `d + 3 ≤ n`, and even `(d + 1) / 2`, `volStab d n = posMatStab d n`. -/
theorem volStab_odd_ge_even_eq_posMatStab {d n : ℕ} (hd : Odd d) (hdn : d + 3 ≤ n)
    (hdiv : Even ((d + 1) / 2)) : volStab d n = posMatStab d n := by
  have hd2 : 2 ≤ d := by
    by_contra hlt; have : d = 1 := by obtain ⟨k, rfl⟩ := hd; omega
    subst this; exact Nat.not_even_iff_odd.mpr (by decide) hdiv
  refine le_antisymm ?_ (posMatStab_le_volStab (by omega) (by omega))
  intro σ hσ
  have haut := volStab_le_cyclicPolytopeAut (by omega) hσ
  have hc := (mem_cyclicPolytopeAut_odd_ge_iff hd2 hd hdn σ).mp haut
  have hrev_in : (Fin.revPerm : Equiv.Perm (Fin n)) ∈ posMatStab d n := by
    rw [posMatStab_odd_ge_even hd hdn hdiv]; exact Subgroup.mem_zpowers _
  let sw : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  have hsw_not : sw ∉ volStab d n := fun hsw ↦ by
    obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d n
    rw [mem_positiveMatrices_iff] at hx₀
    have hpx := pos_plSig_signedVolWord_of_isPositive (by omega) (by omega) hx₀
    have heq := (mem_volStab_iff_plSig (by omega : 1 ≤ n)).mp hsw x₀
    rw [plSig_signedVolWord_permPts_swap_zero_last_of_odd hd2 hd (by omega)] at heq
    linarith
  rcases hc with rfl | rfl | rfl | rfl
  · exact (posMatStab d n).one_mem
  · exact absurd hσ hsw_not
  · exact hrev_in
  · exfalso
    have hmul : sw ∈ volStab d n := by
      have h1 := (volStab d n).mul_mem hσ (posMatStab_le_volStab (by omega) (by omega) hrev_in)
      rw [mul_assoc, show (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 from
        Equiv.Perm.ext Fin.rev_rev, mul_one] at h1
      exact h1
    exact hsw_not hmul

/-- For odd `d ≥ 2`, `d + 3 ≤ n`, and odd `(d + 1) / 2`,
`volStab d n = Subgroup.zpowers (Equiv.swap 0 (n - 1) * Fin.revPerm)`. -/
theorem volStab_odd_ge_odd_eq {d n : ℕ} (hd2 : 2 ≤ d) (hd : Odd d) (hdn : d + 3 ≤ n)
    (hdiv : Odd ((d + 1) / 2)) :
    volStab d n = Subgroup.zpowers (Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ * Fin.revPerm) := by
  let sw : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  have hnot : ¬ Even ((d + 1) / 2) := Nat.not_even_iff_odd.mpr hdiv
  have hrev_val : ∀ x : Fin n → Pt d,
      plSig (by omega : 1 ≤ n) (permPts Fin.revPerm x) (signedVolWord d).ofShuffle =
        -plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle := fun x ↦ by
    rw [plSig_signedVolWord_permPts_revPerm (by omega), neg_one_pow_tri_odd hd,
      ite_eq_right hnot, neg_one_mul]
  have hsr_in : sw * Fin.revPerm ∈ volStab d n := by
    rw [mem_volStab_iff_plSig (by omega : 1 ≤ n)]
    intro x
    rw [permPts_mul, plSig_signedVolWord_permPts_swap_zero_last_of_odd hd2 hd (by omega),
      hrev_val, neg_neg]
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hsr_in)
  intro σ hσ
  have haut := volStab_le_cyclicPolytopeAut (by omega) hσ
  have hc := (mem_cyclicPolytopeAut_odd_ge_iff hd2 hd hdn σ).mp haut
  obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d n
  rw [mem_positiveMatrices_iff] at hx₀
  have hpx := pos_plSig_signedVolWord_of_isPositive (by omega) (by omega) hx₀
  rcases hc with rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exfalso
    have heq := (mem_volStab_iff_plSig (by omega : 1 ≤ n)).mp hσ x₀
    rw [plSig_signedVolWord_permPts_swap_zero_last_of_odd hd2 hd (by omega)] at heq
    linarith
  · exfalso
    have heq := (mem_volStab_iff_plSig (by omega : 1 ≤ n)).mp hσ x₀
    rw [hrev_val] at heq
    linarith
  · exact Subgroup.mem_zpowers _

/-- Sharp characterization of when `volStab d n = posMatStab d n`. -/
theorem volStab_eq_posMatStab {d n : ℕ} (hdn : d + 1 ≤ n)
    (hcond : d = 0 ∨ (d = 1 ∧ n ≤ 3) ∨
      (2 ≤ d ∧ (Even d ∨ Even ((d + 1) / 2) ∨ n ≤ d + 2))) :
    volStab d n = posMatStab d n := by
  rcases hcond with rfl | ⟨rfl, hn3⟩ | ⟨hd2, hev | hev_div | hle⟩
  · rw [volStab_zero_eq_top, posMatStab_zero_eq_top]
  · interval_cases n
    · rw [volStab_one_two, posMatStab_one_eq_bot 2]
    · rw [volStab_one_three, posMatStab_one_eq_bot 3]
  · exact volStab_even_eq_posMatStab hev hdn
  · rcases Nat.even_or_odd d with hd_ev | hd_od
    · exact volStab_even_eq_posMatStab hd_ev hdn
    · rcases le_or_gt (d + 3) n with hge | hlt
      · exact volStab_odd_ge_even_eq_posMatStab hd_od hge hev_div
      · have hle' : n = d + 1 ∨ n = d + 2 := by omega
        rcases hle' with rfl | rfl
        · exact volStab_odd_simplex_eq_posMatStab hd_od
        · exact volStab_odd_succ_eq_posMatStab hd_od
  · rcases Nat.even_or_odd d with hd_ev | hd_od
    · exact volStab_even_eq_posMatStab hd_ev hdn
    · have hle' : n = d + 1 ∨ n = d + 2 := by omega
      rcases hle' with rfl | rfl
      · exact volStab_odd_simplex_eq_posMatStab hd_od
      · exact volStab_odd_succ_eq_posMatStab hd_od

end StabilizerClassification

/-! ### 4. Repaired `prop:eq rel on pwl` (`L463–494`) -/

section PropEqRelOnPwl

/-- **Repaired `prop:eq rel on pwl` (L463–494)**: whenever `volStab d n = posMatStab d n`
(i.e. `d = 0`, `d = 1 ∧ n ≤ 3`, or `2 ≤ d` with `Even d ∨ Even ((d + 1) / 2) ∨ n ≤ d + 2`),
there exists a nonempty affine-Zariski open subset `O ⊆ (ℝ^d)^n` (also intersecting
`positiveMatrixCoords d n` nonemptily) on which `plSig (permPts σ x) vol_d = plSig x vol_d`
if and only if `σ ∈ posMatStab d n`. -/
theorem prop_eq_rel_on_pwl {d n : ℕ} (hdn : d + 1 ≤ n)
    (hcond : d = 0 ∨ (d = 1 ∧ n ≤ 3) ∨
      (2 ≤ d ∧ (Even d ∨ Even ((d + 1) / 2) ∨ n ≤ d + 2))) :
    ∃ O : Set (Fin n × Fin d → ℝ),
      @IsOpen (Fin n × Fin d → ℝ) (AlgebraicGeometry.affineZariskiTopology ℝ (Fin n × Fin d)) O ∧
      O.Nonempty ∧
      (O ∩ positiveMatrixCoords d n).Nonempty ∧
      (∀ z ∈ O,
        let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun j ↦ z (i, j)
        ∀ σ : Equiv.Perm (Fin n),
          plSig (by omega : 1 ≤ n) (permPts σ x) (signedVolWord d).ofShuffle =
            plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle ↔ σ ∈ posMatStab d n) := by
  classical
  have hstab := volStab_eq_posMatStab hdn hcond
  let B : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ ↦ σ ∉ posMatStab d n
  let diff : Equiv.Perm (Fin n) → MvPolynomial (Fin n × Fin d) ℝ := fun σ ↦
    permPolyEquiv d n σ⁻¹ (sigPolyHom d n (signedVolWord d)) - sigPolyHom d n (signedVolWord d)
  let P : MvPolynomial (Fin n × Fin d) ℝ := ∏ σ ∈ B, diff σ
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ hσ ↦ by
    have hnot : σ ∉ posMatStab d n := (Finset.mem_filter.mp hσ).2
    have hinv : σ⁻¹ ∉ volStab d n := fun hm ↦ hnot (hstab ▸ by simpa using (volStab d n).inv_mem hm)
    exact sub_ne_zero.mpr hinv
  let O : Set (Fin n × Fin d → ℝ) :=
    (MvPolynomial.zeroLocus ℝ (Ideal.span {P} : Ideal (MvPolynomial (Fin n × Fin d) ℝ)))ᶜ
  have hO_open : @IsOpen (Fin n × Fin d → ℝ)
      (AlgebraicGeometry.affineZariskiTopology ℝ (Fin n × Fin d)) O :=
    @IsClosed.isOpen_compl _ (AlgebraicGeometry.affineZariskiTopology ℝ (Fin n × Fin d)) _
      (AlgebraicGeometry.isClosed_affineZariski_zeroLocus _)
  have hO_ne : O.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have hP0 : P ∈ MvPolynomial.vanishingIdeal ℝ (Set.univ : Set (Fin n × Fin d → ℝ)) := by
      intro z hz
      have hzp : z ∈ MvPolynomial.zeroLocus ℝ
          (Ideal.span {P} : Ideal (MvPolynomial (Fin n × Fin d) ℝ)) := hemp ▸ hz
      exact hzp P (Ideal.subset_span (Set.mem_singleton P))
    rw [MvPolynomial.vanishingIdeal_univ] at hP0
    exact hPne (Ideal.mem_bot.mp hP0)
  have hO_inter : (O ∩ positiveMatrixCoords d n).Nonempty :=
    @Dense.inter_open_nonempty (Fin n × Fin d → ℝ)
      (AlgebraicGeometry.affineZariskiTopology ℝ (Fin n × Fin d))
      (positiveMatrixCoords d n) (dense_affineZariski_positiveMatrixCoords d n) O hO_open hO_ne
  refine ⟨O, hO_open, hO_ne, hO_inter, fun z hz ↦ ?_⟩
  intro x σ
  refine ⟨fun hpl ↦ by_contra fun hnot ↦ ?_, fun hmem ↦
    (mem_volStab_iff_plSig (by omega : 1 ≤ n)).mp (hstab ▸ hmem) x⟩
  have hσB : σ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
  have heval_diff : MvPolynomial.aeval z (diff σ) = 0 := by
    have hx_eq : (fun p : Fin n × Fin d ↦ x p.1 p.2) = z := funext fun _ ↦ rfl
    dsimp only [diff]
    rw [map_sub, ← hx_eq, aeval_permPolyEquiv, inv_inv,
      aeval_sigPolyHom (by omega : 1 ≤ n), aeval_sigPolyHom (by omega : 1 ≤ n),
      hpl, sub_self]
  have heval_P : MvPolynomial.aeval z P = 0 := by
    dsimp only [P]
    rw [map_prod, Finset.prod_eq_zero hσB heval_diff]
  apply hz
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
  rw [map_mul, heval_P, zero_mul]

end PropEqRelOnPwl

end Papers.arxiv_2412_11283

