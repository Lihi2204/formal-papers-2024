module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10334.EdgeColoring
public import Papers.arxiv_2410_10334.PermutationPoissonLimit

import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Magical-Square Cycle Index Series and Exact Joint Component Moments

Formalizes the algebraic and enumerative results of Section 2 (`\label{cycindexm}`,
`\label{cycleindexm3}` formal) of
Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*
(`arXiv:2410.10334v1`). All results are proved under standard Lean axioms.

## Main declarations

* `\label{cycindexm}`: `MagicSquare.magicSquareCountWithSpectrum`,
  `MagicSquare.magicSquareCountWithSpectrum_def`,
  `MagicSquare.magicSquareCountWithSpectrum_eq_zero_of_sum_ne`,
  `MagicSquare.magicSquareCountWithSpectrum_mul_eq`,
  `MagicSquare.magicSquareCountWithSpectrum_cast_eq`.
* `\label{cycleindexm}`, `\label{cycleindexm3}` (formal):
  `MagicSquare.magicSquareCycleIndexSeries`, `MagicSquare.coeff_magicSquareCycleIndexSeries`,
  `MagicSquare.magicSquareCycleIndexSeries_eq_sum_counts`,
  `MagicSquare.magicSquareCycleIndexSeries_eq_exp_subst`,
  `MagicSquare.magicSquareCycleIndexSeries_const_one`,
  `MagicSquare.magicSquareCycleIndexSeries_two_eq`.
* `\label{frac}` & exact finite-`n` joint PMF:
  `MagicSquare.integral_prod_descPochhammer_componentCount`,
  `MagicSquare.uniformMagicSquare_real_forall_componentCount_eq`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 2):

* `\label{cycindexm}`: `magicSquareCountWithSpectrum_mul_eq`,
  `magicSquareCountWithSpectrum_cast_eq`.
* `\label{cycleindexm}`: `magicSquareCycleIndexSeries_eq_exp_subst`,
  `magicSquareCycleIndexSeries_eq_sum_counts`.
* `\label{cycleindexm2}`: `magicSquareCycleIndexSeries_const_one`.
* `\label{cycleindexm3}` (formal): `magicSquareCycleIndexSeries_two_eq`.
* `\label{frac}`: `integral_prod_descPochhammer_componentCount`.

## Formalization Notes

None in this module (the free-`r` typo in the Section 2 Proposition is recorded in
`Papers.arxiv_2410_10334.MagicSquarePoissonized`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset Graph Matrix NNReal Nat PowerSeries Topology

namespace Papers.arxiv_2410_10334.MagicSquare

/-! ### 1. Component-Spectrum Enumeration -/

section SpectrumCount

/-- Number $h_r^{(n)}(a_1, \ldots, a_n)$ of magical squares $A \in \mathcal{M}(n, r)$ having
$\chi_i(A) = a_i$ for all $1 \le i \le n$. -/
noncomputable def magicSquareCountWithSpectrum (n r : ℕ) (a : ℕ → ℕ) : ℕ := by
  classical
  exact #{A : MagicSquare n r | ∀ i ∈ Finset.Icc 1 n, componentCount A i = a i}

/-- Definitional unfolding of `magicSquareCountWithSpectrum`. -/
theorem magicSquareCountWithSpectrum_def (n r : ℕ) (a : ℕ → ℕ) :
    magicSquareCountWithSpectrum n r a = by
      classical
      exact #{A : MagicSquare n r | ∀ i ∈ Finset.Icc 1 n, componentCount A i = a i} :=
  rfl

/-- `magicSquareCountWithSpectrum n r a` equals `Nat.card` of the spectrum-filtered subtype. -/
theorem magicSquareCountWithSpectrum_eq_natCard (n r : ℕ) (a : ℕ → ℕ) :
    magicSquareCountWithSpectrum n r a =
      Nat.card { A : MagicSquare n r // ∀ i ∈ Finset.Icc 1 n, componentCount A i = a i } := by
  classical
  rw [magicSquareCountWithSpectrum_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext A; simp

/-- For `1 ≤ r`, if $\sum_{i=1}^n i\,a_i \ne n$, then `magicSquareCountWithSpectrum n r a = 0`. -/
theorem magicSquareCountWithSpectrum_eq_zero_of_sum_ne {n r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℕ}
    (ha : ∑ i ∈ Finset.Icc 1 n, i * a i ≠ n) : magicSquareCountWithSpectrum n r a = 0 := by
  rw [magicSquareCountWithSpectrum_eq_natCard, Nat.card_eq_zero]; left
  refine ⟨fun ⟨A, hA⟩ ↦ ha ?_⟩
  exact (Finset.sum_congr rfl fun i hi ↦ by rw [hA i hi]).trans (sum_mul_componentCount_eq hr A)

private def orderEmb {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) : Fin k ↪ Fin n :=
  ⟨fun x ↦ (S.orderIsoOfFin hS x).1, fun _ _ h ↦ (S.orderIsoOfFin hS).injective (Subtype.ext h)⟩

private def preimageFinset {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    {U : Finset (Fin n)} (hUS : U ⊆ S) : Finset (Fin k) :=
  let emb : { u : Fin n // u ∈ U } ↪ Fin k :=
    ⟨fun u ↦ (S.orderIsoOfFin hS).toEquiv.symm ⟨u.1, hUS u.2⟩,
      fun _ _ h ↦ Subtype.ext
        (congrArg (Subtype.val : ↥S → Fin n) ((S.orderIsoOfFin hS).toEquiv.symm.injective h))⟩
  U.attach.map emb

private lemma map_preimageFinset {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    {U : Finset (Fin n)} (hUS : U ⊆ S) :
    (preimageFinset hS hUS).map (orderEmb S hS) = U := by
  ext u; simp only [preimageFinset, orderEmb, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨w, hw⟩, _, rfl⟩, h⟩
    have h1 : ((S.orderIsoOfFin hS) ((S.orderIsoOfFin hS).toEquiv.symm ⟨w, hUS hw⟩)).1 = w :=
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨w, hUS hw⟩)
    exact (h1.symm.trans h) ▸ hw
  · intro hu; exact ⟨(S.orderIsoOfFin hS).toEquiv.symm ⟨u, hUS hu⟩,
      ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩,
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨u, hUS hu⟩)⟩

private def equivMap {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) (U : Finset (Fin k)) :
    U ≃ U.map (orderEmb S hS) where
  toFun x := ⟨orderEmb S hS x.1, Finset.mem_map_of_mem _ x.2⟩
  invFun u := ⟨(S.orderIsoOfFin hS).toEquiv.symm ⟨u.1, by
      obtain ⟨x, _, hx'⟩ := Finset.mem_map.mp u.2
      exact hx' ▸ (S.orderIsoOfFin hS x).2⟩, by
    obtain ⟨x, hx, hx'⟩ := Finset.mem_map.mp u.2
    have hsub : (⟨u.1, hx' ▸ (S.orderIsoOfFin hS x).2⟩ : S) = S.orderIsoOfFin hS x :=
      Subtype.ext hx'.symm
    simpa [hsub] using hx⟩
  left_inv x := Subtype.ext ((S.orderIsoOfFin hS).symm_apply_apply x.1)
  right_inv u :=
    Subtype.ext (congrArg (Subtype.val : ↥S → Fin n) ((S.orderIsoOfFin hS).apply_symm_apply _))

private def subblock {n r i : ℕ} (A : MagicSquare n r)
    {S T : Finset (Fin n)} (hcomp : IsComponent A S T) (hi : S.card = i) : MagicSquare i r :=
  ⟨A.1.submatrix (orderEmb S hi) (orderEmb T (hcomp.2.1.symm.trans hi)),
    hcomp.2.2.reindex (S.orderIsoOfFin hi).toEquiv
      (T.orderIsoOfFin (hcomp.2.1.symm.trans hi)).toEquiv⟩

private lemma isIrreducible_subblock {n r i : ℕ} {A : MagicSquare n r}
    {S T : Finset (Fin n)} (hirred : IsIrreducibleComponent A S T) (hi : S.card = i) :
    IsIrreducible (subblock A hirred.1 hi) := by
  have hi_pos : 0 < i := hi ▸ hirred.1.1.card_pos
  have hT := hirred.1.2.1.symm.trans hi
  refine ⟨hi_pos, isComponent_univ hi_pos _, fun S' T' hcomp' _ _ ↦ ?_⟩
  let fS := (equivMap S hi S').symm; let fT := (equivMap T hT T').symm
  have hsub : A.1.submatrix (Subtype.val : S'.map (orderEmb S hi) → Fin n)
        (Subtype.val : T'.map (orderEmb T hT) → Fin n) =
      ((subblock A hirred.1 hi).1.submatrix (Subtype.val : S' → Fin i)
        (Subtype.val : T' → Fin i)).submatrix fS fT := by
    ext u v
    have hu : ((S.orderIsoOfFin hi) ((S.orderIsoOfFin hi).toEquiv.symm ⟨u.1, by
        obtain ⟨x, _, hx'⟩ := Finset.mem_map.mp u.2
        exact hx' ▸ (S.orderIsoOfFin hi x).2⟩)).1 = u.1 :=
      congrArg Subtype.val ((S.orderIsoOfFin hi).apply_symm_apply _)
    have hv : ((T.orderIsoOfFin hT) ((T.orderIsoOfFin hT).toEquiv.symm ⟨v.1, by
        obtain ⟨y, _, hy'⟩ := Finset.mem_map.mp v.2
        exact hy' ▸ (T.orderIsoOfFin hT y).2⟩)).1 = v.1 :=
      congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
    exact (congr (congrArg A.1 hu) hv).symm
  have hSsub : S'.map (orderEmb S hi) ⊆ S := fun _ hu ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu; exact (S.orderIsoOfFin hi x).2
  have hTsub : T'.map (orderEmb T hT) ⊆ T := fun _ hv ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hv; exact (T.orderIsoOfFin hT y).2
  obtain ⟨hSeq, hTeq⟩ := hirred.2 _ _
    ⟨hcomp'.1.map, by simp [hcomp'.2.1], hsub ▸ hcomp'.2.2.reindex fS fT⟩ hSsub hTsub
  have hcS : S'.card = i := by rw [← Finset.card_map (orderEmb S hi), hSeq, hi]
  have hcT : T'.card = i := by rw [← Finset.card_map (orderEmb T hT), hTeq, hT]
  exact ⟨Finset.eq_univ_of_card S' (by simpa using hcS),
    Finset.eq_univ_of_card T' (by simpa using hcT)⟩

private noncomputable def glueTwo {n r k : ℕ}
    (S T : Finset (Fin n)) (hS : S.card = k) (hT : T.card = k)
    (B : MagicSquare k r) (C : MagicSquare (n - k) r) : MagicSquare n r := by
  have hSc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hTc : Tᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hT]
  let eS := (S.orderIsoOfFin hS).toEquiv; let eT := (T.orderIsoOfFin hT).toEquiv
  let eSc := (Sᶜ.orderIsoOfFin hSc).toEquiv; let eTc := (Tᶜ.orderIsoOfFin hTc).toEquiv
  refine ⟨Matrix.of fun u v ↦
    if hu : u ∈ S then if hv : v ∈ T then B.1 (eS.symm ⟨u, hu⟩) (eT.symm ⟨v, hv⟩) else 0
    else if hv : v ∈ T then 0 else
      C.1 (eSc.symm ⟨u, Finset.mem_compl.mpr hu⟩) (eTc.symm ⟨v, Finset.mem_compl.mpr hv⟩),
    ⟨fun u ↦ ?_, fun v ↦ ?_⟩⟩
  · by_cases hu : u ∈ S
    · simp only [Matrix.of_apply, dite_eq_left hu]
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun _ _ hv ↦ dite_eq_right hv),
        ← Finset.sum_coe_sort T, ← Equiv.sum_comp eT]
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans (B.2.rowSum (eS.symm ⟨u, hu⟩))
      rw [dite_eq_left (eT y).2]
      exact congrArg (B.1 _) (eT.symm_apply_apply y)
    · simp only [Matrix.of_apply, dite_eq_right hu]
      rw [← Finset.sum_subset (Finset.subset_univ Tᶜ)
          (fun _ _ hv ↦ dite_eq_left (Finset.notMem_compl.mp hv)),
        ← Finset.sum_coe_sort Tᶜ, ← Equiv.sum_comp eTc]
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans
        (C.2.rowSum (eSc.symm ⟨u, Finset.mem_compl.mpr hu⟩))
      rw [dite_eq_right (Finset.mem_compl.mp (eTc y).2)]
      exact congrArg (C.1 _) (eTc.symm_apply_apply y)
  · by_cases hv : v ∈ T
    · simp only [Matrix.of_apply]
      have hterm : ∀ u : Fin n,
          (if hu : u ∈ S then if hv' : v ∈ T then B.1 (eS.symm ⟨u, hu⟩) (eT.symm ⟨v, hv'⟩) else 0
           else if hv' : v ∈ T then 0 else
             C.1 (eSc.symm ⟨u, Finset.mem_compl.mpr hu⟩) (eTc.symm ⟨v, Finset.mem_compl.mpr hv'⟩)) =
          if hu : u ∈ S then B.1 (eS.symm ⟨u, hu⟩) (eT.symm ⟨v, hv⟩) else 0 := by
        intro u; by_cases hu : u ∈ S <;> simp [hu, hv]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun _ _ hu ↦ dite_eq_right hu),
        ← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (B.2.colSum (eT.symm ⟨v, hv⟩))
      rw [dite_eq_left (eS x).2]
      exact congrFun (congrArg B.1 (eS.symm_apply_apply x)) _
    · simp only [Matrix.of_apply]
      have hterm : ∀ u : Fin n,
          (if hu : u ∈ S then if hv' : v ∈ T then B.1 (eS.symm ⟨u, hu⟩) (eT.symm ⟨v, hv'⟩) else 0
           else if hv' : v ∈ T then 0 else
             C.1 (eSc.symm ⟨u, Finset.mem_compl.mpr hu⟩) (eTc.symm ⟨v, Finset.mem_compl.mpr hv'⟩)) =
          if hu : u ∈ S then 0 else
            C.1 (eSc.symm ⟨u, Finset.mem_compl.mpr hu⟩)
              (eTc.symm ⟨v, Finset.mem_compl.mpr hv⟩) := by
        intro u; by_cases hu : u ∈ S <;> simp [hu, hv]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ Sᶜ)
          (fun _ _ hu ↦ dite_eq_left (Finset.notMem_compl.mp hu)),
        ← Finset.sum_coe_sort Sᶜ, ← Equiv.sum_comp eSc]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
        (C.2.colSum (eTc.symm ⟨v, Finset.mem_compl.mpr hv⟩))
      rw [dite_eq_right (Finset.mem_compl.mp (eSc x).2)]
      exact congrFun (congrArg C.1 (eSc.symm_apply_apply x)) _

private lemma mainSubblock_glueTwo {n r k : ℕ} (S T : Finset (Fin n)) (hS : S.card = k)
    (hT : T.card = k) (B : MagicSquare k r) (C : MagicSquare (n - k) r) :
    (glueTwo S T hS hT B C).1.submatrix (orderEmb S hS) (orderEmb T hT) = B.1 := by
  ext x y
  change (if hu : (S.orderIsoOfFin hS x).1 ∈ S then
      if hv : (T.orderIsoOfFin hT y).1 ∈ T then
        B.1 ((S.orderIsoOfFin hS).toEquiv.symm ⟨(S.orderIsoOfFin hS x).1, hu⟩)
            ((T.orderIsoOfFin hT).toEquiv.symm ⟨(T.orderIsoOfFin hT y).1, hv⟩)
      else 0 else _) = B.1 x y
  rw [dite_eq_left (S.orderIsoOfFin hS x).2, dite_eq_left (T.orderIsoOfFin hT y).2]
  exact congr (congrArg B.1 ((S.orderIsoOfFin hS).symm_apply_apply x))
    ((T.orderIsoOfFin hT).symm_apply_apply y)

private lemma complSubblock_glueTwo {n r k : ℕ} (S T : Finset (Fin n)) (hS : S.card = k)
    (hT : T.card = k) (B : MagicSquare k r) (C : MagicSquare (n - k) r) :
    let hSc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
    let hTc : Tᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hT]
    (glueTwo S T hS hT B C).1.submatrix (orderEmb Sᶜ hSc) (orderEmb Tᶜ hTc) = C.1 := by
  intro hSc hTc; ext x y
  have hx : (Sᶜ.orderIsoOfFin hSc x).1 ∉ S := Finset.mem_compl.mp (Sᶜ.orderIsoOfFin hSc x).2
  have hy : (Tᶜ.orderIsoOfFin hTc y).1 ∉ T := Finset.mem_compl.mp (Tᶜ.orderIsoOfFin hTc y).2
  change (if hu : (Sᶜ.orderIsoOfFin hSc x).1 ∈ S then _
    else if hv : (Tᶜ.orderIsoOfFin hTc y).1 ∈ T then 0 else
      C.1
        ((Sᶜ.orderIsoOfFin hSc).toEquiv.symm ⟨(Sᶜ.orderIsoOfFin hSc x).1, Finset.mem_compl.mpr hu⟩)
        ((Tᶜ.orderIsoOfFin hTc).toEquiv.symm ⟨(Tᶜ.orderIsoOfFin hTc y).1, Finset.mem_compl.mpr hv⟩))
      = C.1 x y
  rw [dite_eq_right hx, dite_eq_right hy]
  exact congr (congrArg C.1 ((Sᶜ.orderIsoOfFin hSc).symm_apply_apply x))
    ((Tᶜ.orderIsoOfFin hTc).symm_apply_apply y)

private lemma isComponent_glueTwo_block_iff {n r m : ℕ} {A : MagicSquare n r}
    {S T : Finset (Fin n)} (hS : S.card = m) (hT : T.card = m) {D : MagicSquare m r}
    (hsub : A.1.submatrix (orderEmb S hS) (orderEmb T hT) = D.1) (U V : Finset (Fin m)) :
    IsComponent D U V ↔ IsComponent A (U.map (orderEmb S hS)) (V.map (orderEmb T hT)) := by
  let fU := equivMap S hS U; let fV := equivMap T hT V
  have hmat : D.1.submatrix (Subtype.val : U → Fin m) (Subtype.val : V → Fin m) =
      (A.1.submatrix (Subtype.val : U.map (orderEmb S hS) → Fin n)
        (Subtype.val : V.map (orderEmb T hT) → Fin n)).submatrix fU fV := by
    ext x y; simpa [Matrix.submatrix_apply, fU, fV, equivMap] using
      (congrFun (congrFun hsub x.1) y.1).symm
  constructor
  · rintro ⟨hne, hc, hm⟩; refine ⟨hne.map, by simp [hc], ?_⟩
    have hm' := hm.reindex fU.symm fV.symm; rw [hmat] at hm'
    convert hm' using 1; ext u v; simp [Matrix.submatrix_apply]
  · rintro ⟨hne, hc, hm⟩
    exact ⟨Finset.map_nonempty.mp hne, by simpa using hc, hmat ▸ hm.reindex fU fV⟩

private lemma isIrreducibleComponent_glueTwo_of_block {n r m : ℕ} {A : MagicSquare n r}
    {S T : Finset (Fin n)} (hS : S.card = m) (hT : T.card = m) {D : MagicSquare m r}
    (hsub : A.1.submatrix (orderEmb S hS) (orderEmb T hT) = D.1) {U V : Finset (Fin m)}
    (hUV : IsIrreducibleComponent D U V) :
    IsIrreducibleComponent A (U.map (orderEmb S hS)) (V.map (orderEmb T hT)) := by
  refine ⟨(isComponent_glueTwo_block_iff hS hT hsub U V).mp hUV.1, fun S' T' hc' hS' hT' ↦ ?_⟩
  have hSsub : S' ⊆ S := hS'.trans fun _ hu ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu; exact (S.orderIsoOfFin hS x).2
  have hTsub : T' ⊆ T := hT'.trans fun _ hv ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hv; exact (T.orderIsoOfFin hT y).2
  let U' := preimageFinset hS hSsub; let V' := preimageFinset hT hTsub
  have hU'm := map_preimageFinset hS hSsub; have hV'm := map_preimageFinset hT hTsub
  have hcD := (isComponent_glueTwo_block_iff hS hT hsub U' V').mpr (hU'm.symm ▸ hV'm.symm ▸ hc')
  obtain ⟨hUe, hVe⟩ := hUV.2 U' V' hcD
    (fun x hx ↦ (Finset.mem_map' (orderEmb S hS)).mp (hS' (hU'm ▸ Finset.mem_map_of_mem _ hx)))
    (fun y hy ↦ (Finset.mem_map' (orderEmb T hT)).mp (hT' (hV'm ▸ Finset.mem_map_of_mem _ hy)))
  exact ⟨hUe ▸ hU'm.symm, hVe ▸ hV'm.symm⟩

private lemma isIrreducibleComponent_glue_main {n r k : ℕ}
    (S T : Finset (Fin n)) (hS : S.card = k) (hT : T.card = k)
    {B : MagicSquare k r} (hB : IsIrreducible B) (C : MagicSquare (n - k) r) :
    IsIrreducibleComponent (glueTwo S T hS hT B C) S T := by
  have h1 := isIrreducibleComponent_glueTwo_of_block hS hT (mainSubblock_glueTwo S T hS hT B C) hB.2
  have hSu : Finset.univ.map (orderEmb S hS) = S := Finset.eq_of_subset_of_card_le
    (fun _ hu ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu; exact (S.orderIsoOfFin hS x).2)
    (by simp [hS])
  have hTu : Finset.univ.map (orderEmb T hT) = T := Finset.eq_of_subset_of_card_le
    (fun _ hv ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hv; exact (T.orderIsoOfFin hT y).2)
    (by simp [hT])
  rwa [hSu, hTu] at h1

private lemma componentCount_glueTwo {n r k : ℕ} (hr : 1 ≤ r)
    (S T : Finset (Fin n)) (hS : S.card = k) (hT : T.card = k)
    {B : MagicSquare k r} (hB : IsIrreducible B) (C : MagicSquare (n - k) r) (i : ℕ) :
    componentCount (glueTwo S T hS hT B C) i = componentCount C i + if i = k then 1 else 0 := by
  have hSc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hTc : Tᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hT]
  let embSc := orderEmb Sᶜ hSc; let embTc := orderEmb Tᶜ hTc
  let embPair : Finset (Fin (n - k)) × Finset (Fin (n - k)) ↪ Finset (Fin n) × Finset (Fin n) :=
    ⟨fun p ↦ (p.1.map embSc, p.2.map embTc), fun _ _ h ↦ Prod.ext
      (Finset.map_injective embSc (Prod.ext_iff.mp h).1)
      (Finset.map_injective embTc (Prod.ext_iff.mp h).2)⟩
  let A := glueTwo S T hS hT B C
  have hmain := isIrreducibleComponent_glue_main S T hS hT hB C
  have hmap_ir : ∀ p ∈ irreducibleComponentFinset C,
      IsIrreducibleComponent A (p.1.map embSc) (p.2.map embTc) := fun p hp ↦
    isIrreducibleComponent_glueTwo_of_block hSc hTc (complSubblock_glueTwo S T hS hT B C)
      ((mem_irreducibleComponentFinset_iff C p).mp hp)
  have hfinset : irreducibleComponentFinset A =
      insert (S, T) ((irreducibleComponentFinset C).map embPair) := by
    ext q; simp only [mem_irreducibleComponentFinset_iff, Finset.mem_insert, Finset.mem_map]
    constructor
    · intro hq; obtain ⟨u, huq⟩ := hq.1.1
      by_cases huS : u ∈ S
      · obtain ⟨h1, h2⟩ := eq_of_not_disjoint_left hr hq hmain
          (Finset.not_disjoint_iff.mpr ⟨u, huq, huS⟩)
        exact Or.inl (Prod.ext h1 h2)
      · have huSc : u ∈ Sᶜ := Finset.mem_compl.mpr huS
        let x := (Sᶜ.orderIsoOfFin hSc).toEquiv.symm ⟨u, huSc⟩
        obtain ⟨U, V, hUV, hxU⟩ := exists_isIrreducibleComponent_mem_left hr C x
        have hu_map : u ∈ U.map embSc := Finset.mem_map.mpr
          ⟨x, hxU, congrArg Subtype.val ((Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨u, huSc⟩)⟩
        obtain ⟨h1, h2⟩ := eq_of_not_disjoint_left hr hq
          (hmap_ir (U, V) ((mem_irreducibleComponentFinset_iff C _).mpr hUV))
          (Finset.not_disjoint_iff.mpr ⟨u, huq, hu_map⟩)
        exact Or.inr ⟨(U, V), hUV, Prod.ext h1.symm h2.symm⟩
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · exact hmain
      · exact hmap_ir p ((mem_irreducibleComponentFinset_iff C p).mpr hp)
  have hnot : (S, T) ∉ (irreducibleComponentFinset C).map embPair := by
    intro hm; obtain ⟨p, hp, heq⟩ := Finset.mem_map.mp hm
    obtain ⟨x, hx⟩ := ((mem_irreducibleComponentFinset_iff C p).mp hp).1.1
    have h1 : p.1.map embSc = S := (Prod.ext_iff.mp heq).1
    have hmS : embSc x ∈ S := h1 ▸ Finset.mem_map_of_mem embSc hx
    exact (Finset.mem_compl.mp (Sᶜ.orderIsoOfFin hSc x).2) hmS
  rw [componentCount_def, componentCount_def, hfinset, Finset.filter_insert]
  have hf : (((irreducibleComponentFinset C).map embPair).filter fun q ↦ q.1.card = i).card =
      ((irreducibleComponentFinset C).filter fun p ↦ p.1.card = i).card := by
    rw [Finset.filter_map, Finset.card_map]; congr 1; ext p
    have hcard : (embPair p).1.card = p.1.card := Finset.card_map embSc
    simp [hcard]
  by_cases hik : i = k
  · subst hik; rw [ite_eq_left hS, ite_eq_left rfl,
      Finset.card_insert_of_notMem (fun hm ↦ hnot (Finset.mem_of_mem_filter _ hm)), hf]
  · rw [ite_eq_right (fun h ↦ hik (h.symm.trans hS)), ite_eq_right hik, hf, add_zero]

private noncomputable def extractCompl {n r k : ℕ} (A : MagicSquare n r)
    {S T : Finset (Fin n)} (hcomp : IsComponent A S T) (hS : S.card = k) :
    MagicSquare (n - k) r :=
  have hSc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hTc : Tᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, ← hcomp.2.1, hS]
  ⟨A.1.submatrix (orderEmb Sᶜ hSc) (orderEmb Tᶜ hTc),
    hcomp.submatrix_compl.reindex (Sᶜ.orderIsoOfFin hSc).toEquiv (Tᶜ.orderIsoOfFin hTc).toEquiv⟩

private lemma glueTwo_extract {n r k : ℕ} (A : MagicSquare n r)
    {S T : Finset (Fin n)} (hcomp : IsComponent A S T) (hS : S.card = k) :
    glueTwo S T hS (hcomp.2.1.symm.trans hS)
      (subblock A hcomp hS) (extractCompl A hcomp hS) = A := by
  ext u v; dsimp only [glueTwo, subblock, extractCompl, orderEmb, Matrix.of_apply,
    Matrix.submatrix_apply, Function.Embedding.coeFn_mk]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ T
  · rw [dite_eq_left hu, dite_eq_left hv]
    have h1 : (S.orderIsoOfFin hS ((S.orderIsoOfFin hS).toEquiv.symm ⟨u, hu⟩)).1 = u :=
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨u, hu⟩)
    have h2 : (T.orderIsoOfFin (hcomp.2.1.symm.trans hS)
        ((T.orderIsoOfFin (hcomp.2.1.symm.trans hS)).toEquiv.symm ⟨v, hv⟩)).1 = v :=
      congrArg Subtype.val ((T.orderIsoOfFin _).apply_symm_apply ⟨v, hv⟩)
    exact congr (congrArg A.1 h1) h2
  · rw [dite_eq_left hu, dite_eq_right hv]; exact (hcomp.eq_zero_of_mem_of_notMem hu hv).symm
  · rw [dite_eq_right hu, dite_eq_left hv]; exact (hcomp.eq_zero_of_notMem_of_mem hu hv).symm
  · rw [dite_eq_right hu, dite_eq_right hv]
    have hSc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
    have hTc : Tᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, ← hcomp.2.1, hS]
    have h1 : (Sᶜ.orderIsoOfFin hSc
        ((Sᶜ.orderIsoOfFin hSc).toEquiv.symm ⟨u, Finset.mem_compl.mpr hu⟩)).1 = u :=
      congrArg Subtype.val ((Sᶜ.orderIsoOfFin hSc).apply_symm_apply _)
    have h2 : (Tᶜ.orderIsoOfFin hTc
        ((Tᶜ.orderIsoOfFin hTc).toEquiv.symm ⟨v, Finset.mem_compl.mpr hv⟩)).1 = v :=
      congrArg Subtype.val ((Tᶜ.orderIsoOfFin hTc).apply_symm_apply _)
    exact congr (congrArg A.1 h1) h2

private noncomputable def markedEquiv (n r k : ℕ) :
    (Σ A : MagicSquare n r,
      { p : Finset (Fin n) × Finset (Fin n) //
        p ∈ (irreducibleComponentFinset A).filter fun q ↦ q.1.card = k }) ≃
    ({ S : Finset (Fin n) // S.card = k } × { T : Finset (Fin n) // T.card = k } ×
      { B : MagicSquare k r // IsIrreducible B } × MagicSquare (n - k) r) where
  toFun x :=
    have hf := Finset.mem_filter.mp x.2.2
    have hir := (mem_irreducibleComponentFinset_iff x.1 x.2.1).mp hf.1
    ⟨⟨x.2.1.1, hf.2⟩, ⟨x.2.1.2, hir.1.2.1.symm.trans hf.2⟩,
      ⟨subblock x.1 hir.1 hf.2, isIrreducible_subblock hir hf.2⟩, extractCompl x.1 hir.1 hf.2⟩
  invFun y :=
    ⟨glueTwo y.1.1 y.2.1.1 y.1.2 y.2.1.2 y.2.2.1.1 y.2.2.2,
      ⟨(y.1.1, y.2.1.1), Finset.mem_filter.mpr
        ⟨(mem_irreducibleComponentFinset_iff _ _).mpr
          (isIrreducibleComponent_glue_main _ _ _ _ y.2.2.1.2 _), y.1.2⟩⟩⟩
  left_inv := fun ⟨A, ⟨⟨S, T⟩, hp⟩⟩ ↦ by
    have h1 := glueTwo_extract A
      ((mem_irreducibleComponentFinset_iff A (S, T)).mp (Finset.mem_filter.mp hp).1).1
      (Finset.mem_filter.mp hp).2
    let P (A : MagicSquare n r) :=
      { p : Finset (Fin n) × Finset (Fin n) //
        p ∈ (irreducibleComponentFinset A).filter fun q ↦ q.1.card = k }
    have heq : ∀ {A₁ A₂ : MagicSquare n r} (p₁ : P A₁) (p₂ : P A₂),
        A₁ = A₂ → p₁.1 = p₂.1 → (⟨A₁, p₁⟩ : Σ A, P A) = ⟨A₂, p₂⟩ := by
      rintro A₁ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ rfl h; dsimp only at h; subst h; rfl
    exact heq _ _ h1 rfl
  right_inv := fun ⟨⟨S, hS⟩, ⟨T, hT⟩, ⟨B, _⟩, C⟩ ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext
    (Subtype.ext (ext (mainSubblock_glueTwo S T hS hT B C)))
    (ext (complSubblock_glueTwo S T hS hT B C))))

private lemma card_finset_card_eq (n k : ℕ) :
    Fintype.card { S : Finset (Fin n) // S.card = k } = n.choose k := by
  rw [Fintype.card_subtype,
    show (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k by ext S; simp [Finset.mem_powersetCard],
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_marked_eq {M : Type*} [AddCommMonoid M] {n r k : ℕ}
    (g : MagicSquare n r → M) (h : MagicSquare (n - k) r → M)
    (hgh : ∀ (S T : Finset (Fin n)) (hS : S.card = k) (hT : T.card = k)
      (B : MagicSquare k r), IsIrreducible B → ∀ C : MagicSquare (n - k) r,
      g (glueTwo S T hS hT B C) = h C) :
    ∑ A : MagicSquare n r, componentCount A k • g A =
      (n.choose k * n.choose k * irreducibleCount k r) • ∑ C : MagicSquare (n - k) r, h C := by
  have h1 : ∑ A : MagicSquare n r, componentCount A k • g A =
      ∑ x : (Σ A : MagicSquare n r,
        { p : Finset (Fin n) × Finset (Fin n) //
          p ∈ (irreducibleComponentFinset A).filter fun q ↦ q.1.card = k }), g x.1 := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    change componentCount A k • g A = ∑ _ : { p : Finset (Fin n) × Finset (Fin n) //
      p ∈ (irreducibleComponentFinset A).filter fun q ↦ q.1.card = k }, g A
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, ← componentCount_def]
  rw [h1, ← Equiv.sum_comp (markedEquiv n r k).symm]
  have h2 : ∀ y : { S : Finset (Fin n) // S.card = k } × { T : Finset (Fin n) // T.card = k } ×
        { B : MagicSquare k r // IsIrreducible B } × MagicSquare (n - k) r,
      g ((markedEquiv n r k).symm y).1 = h y.2.2.2 := fun ⟨⟨S, hS⟩, ⟨T, hT⟩, ⟨B, hB⟩, C⟩ ↦
    hgh S T hS hT B hB C
  simp_rw [h2, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, card_finset_card_eq,
    ← irreducibleCount_def, smul_smul]; ring_nf

private lemma peel_component_step {n r k : ℕ} (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {a : ℕ → ℕ} (ha : ∑ i ∈ Finset.Icc 1 n, i * a i = n) (hak : 0 < a k) :
    let dec : ℕ → ℕ := fun i ↦ if i = k then a k - 1 else a i
    a k * magicSquareCountWithSpectrum n r a =
      n.choose k * n.choose k * irreducibleCount k r *
        magicSquareCountWithSpectrum (n - k) r dec := by
  classical
  intro dec
  have htail : ∀ i ∈ Finset.Icc 1 n, n - k < i → dec i = 0 := by
    intro i hi hgt
    by_cases hik : i = k
    · subst hik
      have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans ha.le
      have h2i : n < i + i := by omega
      have hai1 : a i = 1 := by nlinarith
      simp [dec, hai1]
    · dsimp only [dec]; rw [ite_eq_right hik]; by_contra hnz
      have hsub : ({k, i} : Finset ℕ) ⊆ Finset.Icc 1 n := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_Icc.mpr ⟨hk1, hkn⟩
        · exact Finset.mem_singleton.mp hx ▸ hi
      have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _).trans ha.le
      rw [Finset.sum_pair (Ne.symm hik)] at h2
      have hka := Nat.le_mul_of_pos_right k hak
      have hia := Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero hnz); omega
  let indA (A : MagicSquare n r) : ℕ :=
    if ∀ i ∈ Finset.Icc 1 n, componentCount A i = a i then 1 else 0
  let indC (C : MagicSquare (n - k) r) : ℕ :=
    if ∀ i ∈ Finset.Icc 1 (n - k), componentCount C i = dec i then 1 else 0
  have hstep := sum_marked_eq indA indC fun S T hS hT B hB C ↦ by
    dsimp only [indA, indC]; congr 1; apply propext
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have hc := componentCount_glueTwo hr S T hS hT hB C i
      rw [h i (Finset.Icc_subset_Icc_right (Nat.sub_le n k) hi)] at hc
      dsimp only [dec]; split_ifs at hc ⊢ with hik <;> [subst hik; skip] <;> omega
    · rw [componentCount_glueTwo hr S T hS hT hB C i]
      by_cases hle : i ≤ n - k
      · rw [h i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hle⟩)]
        dsimp only [dec]; split_ifs with hik <;> [subst hik; skip] <;> omega
      · rw [componentCount_eq_zero_of_gt C (not_le.mp hle), zero_add]
        have hd := htail i hi (not_le.mp hle); dsimp only [dec] at hd
        split_ifs at hd ⊢ with hik <;> [subst hik; skip] <;> omega
  have hl : ∑ A : MagicSquare n r, componentCount A k • indA A =
      a k * magicSquareCountWithSpectrum n r a := by
    rw [magicSquareCountWithSpectrum_def, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    dsimp only [indA]; split_ifs with h
    · rw [smul_eq_mul, mul_one, mul_one, h k (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)]
    · simp
  have hrhs : ∑ C : MagicSquare (n - k) r, indC C = magicSquareCountWithSpectrum (n - k) r dec := by
    rw [magicSquareCountWithSpectrum_def, Finset.card_filter]
  rw [hl, hrhs, smul_eq_mul] at hstep; exact hstep

/-- **Equation `\label{cycindexm}` (multiplicative form)**: for `1 ≤ r` and
$\sum_{i=1}^n i\,a_i = n$,
$h_r^{(n)}(a) \prod_{i=1}^n (i!)^{2a_i} a_i! = (n!)^2 \prod_{i=1}^n f(i, r)^{a_i}$. -/
theorem magicSquareCountWithSpectrum_mul_eq {n r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℕ}
    (ha : ∑ i ∈ Finset.Icc 1 n, i * a i = n) :
    magicSquareCountWithSpectrum n r a * ∏ i ∈ Finset.Icc 1 n, ((i !) ^ (2 * a i) * (a i)!) =
      (n !) ^ 2 * ∏ i ∈ Finset.Icc 1 n, (irreducibleCount i r) ^ (a i) := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, mul_one,
        Nat.factorial_zero, one_pow]
      rw [magicSquareCountWithSpectrum_eq_natCard, Nat.card_eq_fintype_card,
        Fintype.card_eq_one_iff]
      exact ⟨⟨scalarOne 0 r, fun _ hi ↦ by simp at hi⟩,
        fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; exact Fin.elim0 i)⟩
    · obtain ⟨k, hk, hak⟩ : ∃ k ∈ Finset.Icc 1 n, 0 < a k := by
        by_contra h; push Not at h
        have hz : ∑ i ∈ Finset.Icc 1 n, i * a i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [Nat.eq_zero_of_le_zero (h i hi), mul_zero]
        omega
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      let dec : ℕ → ℕ := fun i ↦ if i = k then a k - 1 else a i
      have hpeel := peel_component_step hr hk1 hkn ha hak
      have hsum_all : ∑ i ∈ Finset.Icc 1 n, i * dec i = n - k := by
        have h1 := (Finset.add_sum_erase (Finset.Icc 1 n) (fun i ↦ i * dec i) hk).symm
        have h2 := (Finset.add_sum_erase (Finset.Icc 1 n) (fun i ↦ i * a i) hk).symm
        have he : ∑ j ∈ (Finset.Icc 1 n).erase k, j * dec j =
            ∑ j ∈ (Finset.Icc 1 n).erase k, j * a j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [dec, (Finset.mem_erase.mp hj).1]
        have hdk : k * dec k + k = k * a k := by
          simp only [dec, ↓reduceIte]
          calc k * (a k - 1) + k = k * (a k - 1 + 1) := by ring
            _ = k * a k := by rw [Nat.sub_add_cancel hak]
        omega
      have hsupp : ∀ i ∈ Finset.Icc 1 n, i ∉ Finset.Icc 1 (n - k) → dec i = 0 := by
        intro i hi hnot
        have hgt : n - k < i := by
          have := (Finset.mem_Icc.mp hi).1
          simp only [Finset.mem_Icc, not_and_or, not_le] at hnot; omega
        have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans hsum_all.le
        by_contra hnz; have := Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero hnz); omega
      have ha_dec : ∑ i ∈ Finset.Icc 1 (n - k), i * dec i = n - k :=
        (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n k))
          fun i hi hnot ↦ by rw [hsupp i hi hnot, mul_zero]).trans hsum_all
      have hih := ih (n - k) (by omega) ha_dec
      rw [Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n k))
          (fun i hi hnot ↦ by rw [hsupp i hi hnot]; simp),
        Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n k))
          (fun i hi hnot ↦ by rw [hsupp i hi hnot, pow_zero])] at hih
      let D : ℕ := ∏ i ∈ Finset.Icc 1 n, ((i !) ^ (2 * dec i) * (dec i)!)
      have hDa : ∏ i ∈ Finset.Icc 1 n, ((i !) ^ (2 * a i) * (a i)!) = (k !) ^ 2 * a k * D := by
        dsimp only [D]
        have herase : ∏ i ∈ (Finset.Icc 1 n).erase k, ((i !) ^ (2 * dec i) * (dec i)!) =
            ∏ i ∈ (Finset.Icc 1 n).erase k, ((i !) ^ (2 * a i) * (a i)!) :=
          Finset.prod_congr rfl fun i hi ↦ by
            dsimp only [dec]; rw [ite_eq_right (Finset.mem_erase.mp hi).1]
        rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk, herase,
          show dec k = a k - 1 by simp [dec],
          show (k !) ^ (2 * a k) = (k !) ^ 2 * (k !) ^ (2 * (a k - 1)) by
            rw [← pow_add, show 2 + 2 * (a k - 1) = 2 * a k by omega],
          ← Nat.mul_factorial_pred hak.ne']; ring
      have hRa : ∏ i ∈ Finset.Icc 1 n, (irreducibleCount i r) ^ (a i) =
          irreducibleCount k r * ∏ i ∈ Finset.Icc 1 n, (irreducibleCount i r) ^ (dec i) := by
        have herase : ∏ i ∈ (Finset.Icc 1 n).erase k, (irreducibleCount i r) ^ (dec i) =
            ∏ i ∈ (Finset.Icc 1 n).erase k, (irreducibleCount i r) ^ (a i) :=
          Finset.prod_congr rfl fun i hi ↦ by
            dsimp only [dec]; rw [ite_eq_right (Finset.mem_erase.mp hi).1]
        rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk, herase,
          show dec k = a k - 1 by simp [dec], ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hak]
      have hch : n.choose k * n.choose k * ((k !) ^ 2 * ((n - k)!) ^ 2) = (n !) ^ 2 := by
        calc n.choose k * n.choose k * ((k !) ^ 2 * ((n - k)!) ^ 2)
          _ = (n.choose k * k ! * (n - k)!) ^ 2 := by ring
          _ = (n !) ^ 2 := by rw [Nat.choose_mul_factorial_mul_factorial hkn]
      refine Nat.eq_of_mul_eq_mul_left hak ?_
      calc a k * (magicSquareCountWithSpectrum n r a *
            ∏ i ∈ Finset.Icc 1 n, ((i !) ^ (2 * a i) * (a i)!))
        _ = (a k * magicSquareCountWithSpectrum n r a) * ((k !) ^ 2 * a k * D) := by rw [hDa]; ring
        _ = a k * (n.choose k * n.choose k * (k !) ^ 2 * irreducibleCount k r *
              (magicSquareCountWithSpectrum (n - k) r dec * D)) := by rw [hpeel]; ring
        _ = a k * ((n.choose k * n.choose k * ((k !) ^ 2 * ((n - k)!) ^ 2)) *
              (irreducibleCount k r *
                ∏ i ∈ Finset.Icc 1 n, (irreducibleCount i r) ^ (dec i))) := by
            dsimp only [D]; rw [hih]; ring
        _ = a k * ((n !) ^ 2 * ∏ i ∈ Finset.Icc 1 n, (irreducibleCount i r) ^ (a i)) := by
            rw [hch, ← hRa]

/-- **Equation `\label{cycindexm}` (real division form)**: for `1 ≤ r` and
$\sum_{i=1}^n i\,a_i = n$,
$h_r^{(n)}(a) = \frac{(n!)^2}{\prod_{i=1}^n (i!)^{2a_i} a_i!} \prod_{i=1}^n f(i, r)^{a_i}$. -/
theorem magicSquareCountWithSpectrum_cast_eq {n r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℕ}
    (ha : ∑ i ∈ Finset.Icc 1 n, i * a i = n) :
    (magicSquareCountWithSpectrum n r a : ℝ) =
      ((n ! : ℝ) ^ 2 / ∏ i ∈ Finset.Icc 1 n, ((i ! : ℝ) ^ (2 * a i) * ((a i)! : ℝ))) *
        ∏ i ∈ Finset.Icc 1 n, (irreducibleCount i r : ℝ) ^ (a i) := by
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (magicSquareCountWithSpectrum_mul_eq hr ha)
  push_cast at hnat
  have hden : (∏ i ∈ Finset.Icc 1 n, ((i ! : ℝ) ^ (2 * a i) * ((a i)! : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a i)))
  rw [div_mul_eq_mul_div, eq_div_iff hden]; exact hnat

end SpectrumCount

/-! ### 2. Formal Power Series Cycle Index (`\label{cycleindexm}`–`\label{cycleindexm3}`) -/

section CycleIndex

private lemma prod_fin_eq_Icc {M : Type*} [CommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∏ j : Fin k, f (j.1 + 1) = ∏ i ∈ Finset.Icc 1 k, f i :=
  Finset.prod_bij (fun (j : Fin k) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _,
      by have := Finset.mem_Icc.mp hi; dsimp; omega⟩) (fun _ _ ↦ rfl)

/-- Formal cycle index power series
$\sum_{n \ge 0} \sum_{A \in \mathcal{M}(n, r)} \prod_{i=1}^n t_i^{\chi_i(A)} \frac{x^n}{(n!)^2}$
over any commutative $\mathbb{Q}$-algebra `R`. -/
noncomputable def magicSquareCycleIndexSeries (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ)
    (t : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / ((n ! : ℚ) ^ 2)) *
      ∑ A : MagicSquare n r, ∏ i ∈ Finset.Icc 1 n, t i ^ componentCount A i

/-- Coefficient of `x^n` in `magicSquareCycleIndexSeries R r t`. -/
@[simp]
theorem coeff_magicSquareCycleIndexSeries (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ)
    (t : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (magicSquareCycleIndexSeries R r t) =
      algebraMap ℚ R (1 / ((n ! : ℚ) ^ 2)) *
        ∑ A : MagicSquare n r, ∏ i ∈ Finset.Icc 1 n, t i ^ componentCount A i :=
  PowerSeries.coeff_mk _ _

private lemma sum_magicSquare_eq_sum_counts (R : Type*) [CommRing R] {n r : ℕ} (hr : 1 ≤ r)
    (t : ℕ → R) :
    (∑ A : MagicSquare n r, ∏ i ∈ Finset.Icc 1 n, t i ^ componentCount A i) =
      ∑ a : Fin n → Fin (n + 1), (magicSquareCountWithSpectrum n r (extendCycleVec n a) : R) *
        ∏ j : Fin n, t (j.1 + 1) ^ (a j : ℕ) := by
  classical
  let enc (A : MagicSquare n r) : Fin n → Fin (n + 1) := fun j ↦
    ⟨componentCount A (j.1 + 1), by
      have hj := j.2
      have hle : (j.1 + 1) * componentCount A (j.1 + 1) ≤ n :=
        (Finset.single_le_sum (f := fun i ↦ i * componentCount A i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans
          (sum_mul_componentCount_eq hr A).le
      nlinarith⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := enc)
    (t := (Finset.univ : Finset (Fin n → Fin (n + 1)))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfilt : Finset.univ.filter (fun A : MagicSquare n r ↦ enc A = a) =
      Finset.univ.filter (fun A : MagicSquare n r ↦
        ∀ i ∈ Finset.Icc 1 n, componentCount A i = extendCycleVec n a i) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.ext_iff, enc]
    refine ⟨fun h i hi ↦ ?_, fun h j ↦ ?_⟩
    · obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
      rw [extendCycleVec_def, dite_eq_left ⟨hi1, hin⟩]
      simpa [Nat.sub_add_cancel hi1] using h ⟨i - 1, by omega⟩
    · have hj2 := j.2; have hj := h (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [extendCycleVec_def, dite_eq_left ⟨by omega, by omega⟩] at hj; simpa using hj
  have hconst : ∀ A ∈ Finset.univ.filter (fun A : MagicSquare n r ↦ enc A = a),
      (∏ i ∈ Finset.Icc 1 n, t i ^ componentCount A i) = ∏ j : Fin n, t (j.1 + 1) ^ (a j : ℕ) := by
    intro A hA; rw [← prod_fin_eq_Icc]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have := congrArg Fin.val (congrFun (Finset.mem_filter.mp hA).2 j)
    dsimp only [enc] at this; rw [this]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfilt,
    magicSquareCountWithSpectrum_def]

/-- **Equation `\label{cycleindexm}` (spectrum-sum expansion)**: for `1 ≤ r`, the coefficients of
`magicSquareCycleIndexSeries R r t` expand over spectrum vectors `(a_1, ..., a_n)`. -/
theorem magicSquareCycleIndexSeries_eq_sum_counts (R : Type*) [CommRing R] [Algebra ℚ R]
    {r : ℕ} (hr : 1 ≤ r) (t : ℕ → R) :
    magicSquareCycleIndexSeries R r t =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / ((n ! : ℚ) ^ 2)) *
        ∑ a : Fin n → Fin (n + 1),
          (magicSquareCountWithSpectrum n r (extendCycleVec n a) : R) *
            ∏ j : Fin n, t (j.1 + 1) ^ (a j : ℕ) := by
  ext n; rw [coeff_magicSquareCycleIndexSeries, PowerSeries.coeff_mk,
    sum_magicSquare_eq_sum_counts R hr t]

private lemma magicSquare_recurrence_nat (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (n : ℕ) (t : ℕ → R) :
    ((n + 1 : ℕ) : R) *
        (∑ A : MagicSquare (n + 1) r, ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ componentCount A i) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (((k * (n + 1).choose k * (n + 1).choose k * irreducibleCount k r : ℕ) : R) * t k) *
        ∑ C : MagicSquare (n + 1 - k) r,
          ∏ i ∈ Finset.Icc 1 (n + 1 - k), t i ^ componentCount C i := by
  have hlhs : ((n + 1 : ℕ) : R) *
        (∑ A : MagicSquare (n + 1) r, ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ componentCount A i) =
      ∑ k ∈ Finset.Icc 1 (n + 1), (k : R) * ∑ A : MagicSquare (n + 1) r,
        componentCount A k • ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ componentCount A i := by
    rw [Finset.mul_sum]
    calc ∑ A : MagicSquare (n + 1) r,
          ((n + 1 : ℕ) : R) * ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ componentCount A i
      _ = ∑ A : MagicSquare (n + 1) r, ∑ k ∈ Finset.Icc 1 (n + 1),
            (k : R) * (componentCount A k • ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ componentCount A i) :=
          Finset.sum_congr rfl fun A _ ↦ by
            simp_rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← Finset.sum_mul,
              ← Nat.cast_sum, sum_mul_componentCount_eq hr A]
      _ = ∑ k ∈ Finset.Icc 1 (n + 1), (k : R) * ∑ A : MagicSquare (n + 1) r,
            componentCount A k • ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ componentCount A i := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hlhs]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hstep := sum_marked_eq (n := n + 1) (k := k)
    (fun A ↦ ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ componentCount A i)
    (fun C ↦ t k * ∏ i ∈ Finset.Icc 1 (n + 1 - k), t i ^ componentCount C i)
    (fun S T hS hT _ hB C ↦ by
      have hsub : ∏ i ∈ Finset.Icc 1 (n + 1 - k), t i ^ componentCount C i =
          ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ componentCount C i :=
        Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.sub_le _ _)) fun i hi hnot ↦ by
          have hgt : n + 1 - k < i := by
            have := (Finset.mem_Icc.mp hi).1
            simp only [Finset.mem_Icc, not_and_or, not_le] at hnot; omega
          rw [componentCount_eq_zero_of_gt C hgt, pow_zero]
      have hprod_k : ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ (if i = k then 1 else 0) = t k := by
        rw [Finset.prod_eq_single k (fun i _ hik ↦ by simp [hik]) (fun h ↦ absurd hk h)]
        simp
      rw [hsub, Finset.prod_congr rfl fun i _ ↦ by
          rw [componentCount_glueTwo hr S T hS hT hB C i, pow_add],
        Finset.prod_mul_distrib, hprod_k, mul_comm])
  rw [hstep, nsmul_eq_mul, ← Finset.mul_sum]; push_cast; ring

private lemma eq_exp_subst_of_deriv {R : Type*} [CommRing R] [Algebra ℚ R] {f g : PowerSeries R}
    (hd : d⁄dX f = f * d⁄dX g) (hf0 : PowerSeries.constantCoeff f = 1)
    (hg0 : PowerSeries.constantCoeff g = 0) : f = (PowerSeries.exp R).subst g := by
  have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  have hg_neg : PowerSeries.constantCoeff (-g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, neg_zero]
  have hsng := PowerSeries.HasSubst.of_constantCoeff_zero' hg_neg
  have hc0 : PowerSeries.constantCoeff ((PowerSeries.exp R).subst (-g)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsng]
    have ht (d : ℕ) : PowerSeries.coeff d (PowerSeries.exp R) • PowerSeries.coeff 0 ((-g) ^ d) =
        if d = 0 then 1 else 0 := by
      cases d with
      | zero => simp
      | succ m =>
        rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg_neg]
    rw [finsum_congr ht, finsum_eq_single _ 0 (fun d hd ↦ ite_eq_right hd), ite_eq_left rfl]
  have hprod : f * (PowerSeries.exp R).subst (-g) = 1 := by
    refine PowerSeries.derivative.ext ?_ (by rw [map_mul, hf0, hc0, mul_one, map_one])
    rw [Derivation.leibniz, PowerSeries.derivative_subst hsng, PowerSeries.derivative_exp,
      hd, Derivation.map_neg, Derivation.map_one_eq_zero]
    simp only [smul_eq_mul]; ring
  have hinv : (PowerSeries.exp R).subst (-g) * (PowerSeries.exp R).subst g = 1 := by
    rw [← exp_subst_add_zero hg_neg hg0, neg_add_cancel,
      PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one]
    exact map_one _
  calc f = f * ((PowerSeries.exp R).subst (-g) * (PowerSeries.exp R).subst g) := by
        rw [hinv, mul_one]
    _ = (f * (PowerSeries.exp R).subst (-g)) * (PowerSeries.exp R).subst g := by ring
    _ = (PowerSeries.exp R).subst g := by rw [hprod, one_mul]

/-- **Equation `\label{cycleindexm}`**: for `1 ≤ r` and any commutative $\mathbb{Q}$-algebra `R`,
$\sum_{n \ge 0} \sum_{A \in \mathcal{M}(n, r)} \prod_{i=1}^n t_i^{\chi_i(A)} \frac{x^n}{(n!)^2}
= \exp\left(\sum_{n \ge 1} \frac{f(n, r)\,t_n x^n}{(n!)^2}\right)$. -/
theorem magicSquareCycleIndexSeries_eq_exp_subst (R : Type*) [CommRing R] [Algebra ℚ R]
    {r : ℕ} (hr : 1 ≤ r) (t : ℕ → R) :
    magicSquareCycleIndexSeries R r t =
      (PowerSeries.exp R).subst (PowerSeries.mk fun n ↦
        if 1 ≤ n then
          algebraMap ℚ R ((irreducibleCount n r : ℚ) / ((n ! : ℚ) ^ 2)) * t n
        else 0) := by
  let g : PowerSeries R := PowerSeries.mk fun n ↦
    if 1 ≤ n then algebraMap ℚ R ((irreducibleCount n r : ℚ) / ((n ! : ℚ) ^ 2)) * t n else 0
  refine eq_exp_subst_of_deriv ?_ ?_ ?_
  · ext n
    rw [PowerSeries.coeff_derivative, coeff_magicSquareCycleIndexSeries, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (magicSquareCycleIndexSeries R r t) *
          PowerSeries.coeff j (d⁄dX g))]
    have hlhs : algebraMap ℚ R (1 / (((n + 1)! : ℚ) ^ 2)) *
          (∑ A : MagicSquare (n + 1) r, ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ componentCount A i) *
          ((n : R) + 1) =
        algebraMap ℚ R (1 / (((n + 1)! : ℚ) ^ 2)) *
          (((n + 1 : ℕ) : R) * ∑ A : MagicSquare (n + 1) r,
            ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ componentCount A i) := by push_cast; ring
    rw [hlhs, magicSquare_recurrence_nat R hr n t, Finset.mul_sum]
    have hbij : ∑ m ∈ Finset.range (n + 1),
          PowerSeries.coeff m (magicSquareCycleIndexSeries R r t) *
            PowerSeries.coeff (n - m) (d⁄dX g) =
        ∑ k ∈ Finset.Icc 1 (n + 1),
          PowerSeries.coeff (n + 1 - k) (magicSquareCycleIndexSeries R r t) *
            PowerSeries.coeff (k - 1) (d⁄dX g) :=
      Finset.sum_bij (fun m _ ↦ n + 1 - m)
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega, by omega⟩)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by
          have := Finset.mem_range.mp hm₁; have := Finset.mem_range.mp hm₂; omega)
        (fun k hk ↦ ⟨n + 1 - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun m hm ↦ by
          have := Finset.mem_range.mp hm
          rw [show n - m = n + 1 - m - 1 by omega, show n + 1 - (n + 1 - m) = m by omega])
    rw [hbij]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [coeff_magicSquareCycleIndexSeries, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      show k - 1 + 1 = k by omega, ite_eq_left hk1,
      show ((k - 1 : ℕ) : R) + 1 = (k : R) by
        rw [← Nat.cast_one (R := R), ← Nat.cast_add, Nat.sub_add_cancel hk1]]
    have hrat : algebraMap ℚ R (1 / (((n + 1)! : ℚ) ^ 2)) *
          ((k * (n + 1).choose k * (n + 1).choose k * irreducibleCount k r : ℕ) : R) =
        algebraMap ℚ R (1 / (((n + 1 - k)! : ℚ) ^ 2)) *
          algebraMap ℚ R ((irreducibleCount k r : ℚ) / ((k ! : ℚ) ^ 2)) * (k : R) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R) k,
        ← map_mul, ← map_mul, ← map_mul]; congr 1
      have hch : (((n + 1).choose k : ℚ) * (k ! : ℚ) * ((n + 1 - k)! : ℚ)) = ((n + 1)! : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hk0 : (k ! : ℚ) ≠ 0 := by positivity
      have hnk0 : ((n + 1 - k)! : ℚ) ≠ 0 := by positivity
      have hn1 : ((n + 1)! : ℚ) ≠ 0 := by positivity
      push_cast; field_simp [hk0, hnk0, hn1]; rw [← hch]; ring
    calc algebraMap ℚ R (1 / (((n + 1)! : ℚ) ^ 2)) *
          ((((k * (n + 1).choose k * (n + 1).choose k * irreducibleCount k r : ℕ) : R) * t k) *
            ∑ C : MagicSquare (n + 1 - k) r,
              ∏ i ∈ Finset.Icc 1 (n + 1 - k), t i ^ componentCount C i)
      _ = (algebraMap ℚ R (1 / (((n + 1)! : ℚ) ^ 2)) *
            ((k * (n + 1).choose k * (n + 1).choose k * irreducibleCount k r : ℕ) : R)) *
          t k * ∑ C : MagicSquare (n + 1 - k) r,
            ∏ i ∈ Finset.Icc 1 (n + 1 - k), t i ^ componentCount C i := by ring
      _ = _ := by rw [hrat]; ring
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_magicSquareCycleIndexSeries]
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, Finset.sum_const,
      Finset.card_univ, ← magicSquareCount_def, magicSquareCount_zero_dim, Nat.factorial_zero]
    simp
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp

/-- **Equation `\label{cycleindexm2}`**: setting $t_i \equiv 1$ in `magicSquareCycleIndexSeries`
gives $\sum_{n \ge 0} H(n, r) \frac{x^n}{(n!)^2} =
\exp\left(\sum_{n \ge 1} \frac{f(n, r) x^n}{(n!)^2}\right)$. -/
theorem magicSquareCycleIndexSeries_const_one (R : Type*) [CommRing R] [Algebra ℚ R]
    {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R ((magicSquareCount n r : ℚ) / ((n ! : ℚ) ^ 2))) =
      (PowerSeries.exp R).subst (PowerSeries.mk fun n ↦
        if 1 ≤ n then algebraMap ℚ R ((irreducibleCount n r : ℚ) / ((n ! : ℚ) ^ 2)) else 0) := by
  have h1 : magicSquareCycleIndexSeries R r (fun _ ↦ 1) =
      PowerSeries.mk (fun n ↦ algebraMap ℚ R ((magicSquareCount n r : ℚ) / ((n ! : ℚ) ^ 2))) := by
    ext n; rw [coeff_magicSquareCycleIndexSeries, PowerSeries.coeff_mk]
    simp only [one_pow, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
      ← magicSquareCount_def, nsmul_eq_mul, mul_one, ← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_eq_div]
  simpa only [h1, mul_one] using magicSquareCycleIndexSeries_eq_exp_subst R hr (fun _ ↦ 1)

/-- **Equation `\label{cycleindexm3}` (formal)**: for $r = 2$,
$f(1, 2) = 1$ and $f(n, 2) = \frac{1}{2} n!(n-1)!$ ($n \ge 2$) simplify the cycle index to
$\exp\left(t_1 x + \frac{1}{2} \sum_{n \ge 2} \frac{t_n x^n}{n}\right)$. -/
theorem magicSquareCycleIndexSeries_two_eq (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ → R) :
    magicSquareCycleIndexSeries R 2 t =
      (PowerSeries.exp R).subst (PowerSeries.C (t 1) * PowerSeries.X +
        PowerSeries.C (algebraMap ℚ R (1 / 2)) *
          PowerSeries.mk fun n ↦ if 2 ≤ n then algebraMap ℚ R (1 / (n : ℚ)) * t n else 0) := by
  rw [magicSquareCycleIndexSeries_eq_exp_subst R (by decide : 1 ≤ 2) t]
  congr 1; ext n
  rw [PowerSeries.coeff_mk, map_add, ← pow_one PowerSeries.X, PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rcases n with _ | _ | m
  · simp
  · simp
  · have h2 : 2 ≤ m + 2 := by omega
    have h1 : 1 ≤ m + 2 := by omega
    rw [ite_eq_left h1, ite_eq_right (by omega : m + 2 ≠ 1), zero_add, ite_eq_left h2,
      ← mul_assoc, ← map_mul]
    congr 2
    have htwo : (2 : ℚ) * (irreducibleCount (m + 2) 2 : ℚ) =
        ((m + 2)! : ℚ) * ((m + 1)! : ℚ) := by
      exact_mod_cast two_mul_irreducibleCount_two h2
    have hfac : ((m + 2)! : ℚ) = ((m + 2 : ℕ) : ℚ) * ((m + 1)! : ℚ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    have hne1 : ((m + 1)! : ℚ) ≠ 0 := by positivity
    have hne2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hfac] at htwo ⊢; field_simp [hne1, hne2]; linarith

end CycleIndex

/-! ### 3. Exact Joint Falling-Factorial Moments and Finite-`n` Joint PMF -/

section JointMoments

private lemma sum_descFactorial_step {r k : ℕ} (hr : 1 ≤ r) (n : ℕ) (m : ℕ → ℕ)
    (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    let m' : ℕ → ℕ := fun i ↦ if i = j then m j + 1 else m i
    (∑ A : MagicSquare n r, ∏ i ∈ Finset.Icc 1 k, (componentCount A i).descFactorial (m' i)) =
      if j ≤ n then
        n.choose j * n.choose j * irreducibleCount j r *
          ∑ C : MagicSquare (n - j) r,
            ∏ i ∈ Finset.Icc 1 k, (componentCount C i).descFactorial (m i)
      else 0 := by
  intro m'
  split_ifs with hjn
  · have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
    have hsplit (A : MagicSquare n r) :
        ∏ i ∈ Finset.Icc 1 k, (componentCount A i).descFactorial (m' i) =
          componentCount A j • ((componentCount A j - 1).descFactorial (m j) *
            ∏ i ∈ (Finset.Icc 1 k).erase j, (componentCount A i).descFactorial (m i)) := by
      have herase :
          ∏ i ∈ (Finset.Icc 1 k).erase j, (componentCount A i).descFactorial (m' i) =
          ∏ i ∈ (Finset.Icc 1 k).erase j, (componentCount A i).descFactorial (m i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          dsimp only [m']; rw [ite_eq_right (Finset.mem_erase.mp hi).1]
      rw [← Finset.mul_prod_erase _ _ hj_mem, herase, show m' j = m j + 1 by simp [m'],
        smul_eq_mul, ← mul_assoc]
      cases hc : componentCount A j with
      | zero => simp
      | succ d => rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
    have hstep := sum_marked_eq (n := n) (k := j)
      (fun A ↦ (componentCount A j - 1).descFactorial (m j) *
        ∏ i ∈ (Finset.Icc 1 k).erase j, (componentCount A i).descFactorial (m i))
      (fun C ↦ ∏ i ∈ Finset.Icc 1 k, (componentCount C i).descFactorial (m i))
      (fun S T hS hT _ hB C ↦ by
        rw [componentCount_glueTwo hr S T hS hT hB C j, ite_eq_left rfl, Nat.add_sub_cancel,
          ← Finset.mul_prod_erase _ _ hj_mem]
        congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
          rw [componentCount_glueTwo hr S T hS hT hB C i,
            ite_eq_right (Finset.mem_erase.mp hi).1, add_zero])
    rw [Finset.sum_congr rfl fun A _ ↦ hsplit A, hstep, smul_eq_mul]
  · refine Finset.sum_eq_zero fun A _ ↦ Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hj1, hjk⟩) ?_
    rw [componentCount_eq_zero_of_gt A (not_le.mp hjn), show m' j = m j + 1 by simp [m'],
      Nat.zero_descFactorial_succ]

private lemma sum_prod_descFactorial_eq {r k : ℕ} (hr : 1 ≤ r) (n : ℕ) (m : ℕ → ℕ) :
    ((∑ A : MagicSquare n r,
        ∏ i ∈ Finset.Icc 1 k, (componentCount A i).descFactorial (m i) : ℕ) : ℝ) =
      if ∑ i ∈ Finset.Icc 1 k, i * m i ≤ n then
        (∏ i ∈ Finset.Icc 1 k, ((irreducibleCount i r : ℝ) / ((i ! : ℝ) ^ 2)) ^ m i) *
          ((n ! : ℝ) ^ 2) *
          ((magicSquareCount (n - ∑ i ∈ Finset.Icc 1 k, i * m i) r : ℝ) /
            (((n - ∑ i ∈ Finset.Icc 1 k, i * m i)! : ℝ) ^ 2))
      else 0 := by
  generalize hM : ∑ i ∈ Finset.Icc 1 k, m i = tot
  induction tot generalizing n m with
  | zero =>
    have hm0 : ∀ i ∈ Finset.Icc 1 k, m i = 0 := Finset.sum_eq_zero_iff.mp hM
    have hsum0 : ∑ i ∈ Finset.Icc 1 k, i * m i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hm0 i hi, mul_zero]
    rw [hsum0, ite_eq_left (Nat.zero_le n), Nat.sub_zero,
      Finset.prod_eq_one (fun i hi ↦ by rw [hm0 i hi, pow_zero]), one_mul,
      Finset.sum_congr rfl fun A _ ↦ Finset.prod_eq_one fun i hi ↦ by rw [hm0 i hi]; rfl,
      Finset.sum_const, Finset.card_univ, ← magicSquareCount_def, smul_eq_mul, mul_one]
    have hn0 : ((n ! : ℝ) ^ 2) ≠ 0 := by positivity
    field_simp [hn0]
  | succ tot ih =>
    obtain ⟨j, hj, hmj⟩ : ∃ j ∈ Finset.Icc 1 k, 0 < m j := by
      by_contra h; push Not at h
      have hz : ∑ i ∈ Finset.Icc 1 k, m i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (h i hi)
      omega
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    let m₀ : ℕ → ℕ := fun i ↦ if i = j then m j - 1 else m i
    have hm_at (i : ℕ) : (if i = j then m₀ j + 1 else m₀ i) = m i := by
      by_cases hij : i = j
      · subst hij; simp [m₀, Nat.sub_add_cancel hmj]
      · simp [m₀, hij]
    have htot₀ : ∑ i ∈ Finset.Icc 1 k, m₀ i = tot := by
      have h1 := (Finset.add_sum_erase (Finset.Icc 1 k) m₀ hj).symm
      have h2 := (Finset.add_sum_erase (Finset.Icc 1 k) m hj).symm
      have he : ∑ i ∈ (Finset.Icc 1 k).erase j, m₀ i = ∑ i ∈ (Finset.Icc 1 k).erase j, m i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [m₀, (Finset.mem_erase.mp hi).1]
      have h0 : m₀ j = m j - 1 := by simp [m₀]
      omega
    have hsum_rel : ∑ i ∈ Finset.Icc 1 k, i * m i = j + ∑ i ∈ Finset.Icc 1 k, i * m₀ i := by
      have h1 := (Finset.add_sum_erase (Finset.Icc 1 k) (fun i ↦ i * m₀ i) hj).symm
      have h2 := (Finset.add_sum_erase (Finset.Icc 1 k) (fun i ↦ i * m i) hj).symm
      have he : ∑ i ∈ (Finset.Icc 1 k).erase j, i * m₀ i =
          ∑ i ∈ (Finset.Icc 1 k).erase j, i * m i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [m₀, (Finset.mem_erase.mp hi).1]
      have h0 : j * m₀ j + j = j * m j := by
        simp only [m₀, ↓reduceIte]
        calc j * (m j - 1) + j = j * (m j - 1 + 1) := by ring
          _ = j * m j := by rw [Nat.sub_add_cancel hmj]
      omega
    have hstep := sum_descFactorial_step hr n m₀ j hj1 hjk
    dsimp only at hstep
    have hstep' : (∑ A : MagicSquare n r,
        ∏ i ∈ Finset.Icc 1 k, (componentCount A i).descFactorial (m i)) =
      if j ≤ n then
        n.choose j * n.choose j * irreducibleCount j r *
          ∑ C : MagicSquare (n - j) r,
            ∏ i ∈ Finset.Icc 1 k, (componentCount C i).descFactorial (m₀ i)
      else 0 := by
      refine (Finset.sum_congr rfl fun A _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_).trans hstep
      rw [hm_at i]
    by_cases hjn : j ≤ n
    · rw [ite_eq_left hjn] at hstep'
      rw [hstep', Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ih (n - j) m₀ htot₀]
      have hle_iff : ∑ i ∈ Finset.Icc 1 k, i * m₀ i ≤ n - j ↔
          ∑ i ∈ Finset.Icc 1 k, i * m i ≤ n := by omega
      by_cases hle : ∑ i ∈ Finset.Icc 1 k, i * m i ≤ n
      · rw [ite_eq_left (hle_iff.mpr hle), ite_eq_left hle,
          show n - j - ∑ i ∈ Finset.Icc 1 k, i * m₀ i = n - ∑ i ∈ Finset.Icc 1 k, i * m i by omega]
        have hprod_rel :
            (∏ i ∈ Finset.Icc 1 k, ((irreducibleCount i r : ℝ) / ((i ! : ℝ) ^ 2)) ^ m i) =
              ((irreducibleCount j r : ℝ) / ((j ! : ℝ) ^ 2)) *
                ∏ i ∈ Finset.Icc 1 k, ((irreducibleCount i r : ℝ) / ((i ! : ℝ) ^ 2)) ^ m₀ i := by
          have herase :
              ∏ i ∈ (Finset.Icc 1 k).erase j,
                ((irreducibleCount i r : ℝ) / ((i ! : ℝ) ^ 2)) ^ m₀ i =
              ∏ i ∈ (Finset.Icc 1 k).erase j,
                ((irreducibleCount i r : ℝ) / ((i ! : ℝ) ^ 2)) ^ m i :=
            Finset.prod_congr rfl fun i hi ↦ by
              dsimp only [m₀]; rw [ite_eq_right (Finset.mem_erase.mp hi).1]
          rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj, herase,
            show m₀ j = m j - 1 by simp [m₀], ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hmj]
        rw [hprod_rel]
        have hch : (n.choose j : ℝ) * (j ! : ℝ) * ((n - j)! : ℝ) = (n ! : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
        have hj0 : (j ! : ℝ) ≠ 0 := by positivity
        have hnj0 : ((n - j)! : ℝ) ≠ 0 := by positivity
        field_simp [hj0, hnj0]; rw [← hch]; ring
      · rw [ite_eq_right (mt hle_iff.mp hle), ite_eq_right hle, mul_zero]
    · rw [ite_eq_right hjn] at hstep'
      have hnot : ¬ ∑ i ∈ Finset.Icc 1 k, i * m i ≤ n := by omega
      rw [hstep', Nat.cast_zero, ite_eq_right hnot]

/-- **Equation `\label{frac}`**: exact joint falling-factorial moments of
$(\chi_1(\mathcal{A}_n), \ldots, \chi_k(\mathcal{A}_n))$ under `uniformMagicSquare n r`
(`1 ≤ r`). -/
theorem integral_prod_descPochhammer_componentCount {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) (m : ℕ → ℕ) :
    ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval (componentCount A i : ℝ))
        ∂uniformMagicSquare n r =
      if ∑ i ∈ Finset.Icc 1 k, i * m i ≤ n then
        (∏ i ∈ Finset.Icc 1 k, ((irreducibleCount i r : ℝ) / ((i ! : ℝ) ^ 2)) ^ m i) *
          (((n ! : ℝ) ^ 2) / (magicSquareCount n r : ℝ)) *
          ((magicSquareCount (n - ∑ i ∈ Finset.Icc 1 k, i * m i) r : ℝ) /
            (((n - ∑ i ∈ Finset.Icc 1 k, i * m i)! : ℝ) ^ 2))
      else 0 := by
  rw [uniformMagicSquare_def, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_eq_nat_card,
    Nat.card_eq_fintype_card, ← magicSquareCount_def, smul_eq_mul]
  have hconv : (∑ A : MagicSquare n r,
        ∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval (componentCount A i : ℝ)) =
      ((∑ A : MagicSquare n r,
        ∏ i ∈ Finset.Icc 1 k, (componentCount A i).descFactorial (m i) : ℕ) : ℝ) := by
    push_cast; refine Finset.sum_congr rfl fun A _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [descPochhammer_eval_eq_descFactorial]
  rw [hconv, sum_prod_descFactorial_eq hr n m]
  split_ifs with hle <;> [ring; rw [mul_zero]]

private lemma card_prefix_eq_step {r k : ℕ} (hr : 1 ≤ r) (n : ℕ) (q : Fin k → ℕ)
    (j : Fin k) (hqj : 0 < q j) :
    let q₀ : Fin k → ℕ := fun u ↦ if u = j then q j - 1 else q u
    q j * #(Finset.univ.filter fun A : MagicSquare n r ↦
        ∀ u : Fin k, componentCount A (u.1 + 1) = q u) =
      if j.1 + 1 ≤ n then
        n.choose (j.1 + 1) * n.choose (j.1 + 1) * irreducibleCount (j.1 + 1) r *
          #(Finset.univ.filter fun C : MagicSquare (n - (j.1 + 1)) r ↦
            ∀ u : Fin k, componentCount C (u.1 + 1) = q₀ u)
      else 0 := by
  classical
  intro q₀
  split_ifs with hjn
  · let indA (A : MagicSquare n r) : ℕ :=
      if ∀ u : Fin k, componentCount A (u.1 + 1) = q u then 1 else 0
    let indC (C : MagicSquare (n - (j.1 + 1)) r) : ℕ :=
      if ∀ u : Fin k, componentCount C (u.1 + 1) = q₀ u then 1 else 0
    have hstep := sum_marked_eq (n := n) (k := j.1 + 1) indA indC fun S T hS hT _ hB C ↦ by
      dsimp only [indA, indC]; congr 1; apply propext
      refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
      · have hc := componentCount_glueTwo hr S T hS hT hB C (u.1 + 1)
        rw [h u] at hc; dsimp only [q₀]
        by_cases huj : u = j
        · subst huj; rw [ite_eq_left rfl] at hc ⊢; omega
        · have hne : u.1 + 1 ≠ j.1 + 1 := fun h1 ↦ huj (Fin.ext (by omega))
          rw [ite_eq_right hne, add_zero] at hc; rw [ite_eq_right huj]; exact hc.symm
      · rw [componentCount_glueTwo hr S T hS hT hB C (u.1 + 1), h u]; dsimp only [q₀]
        by_cases huj : u = j
        · subst huj; rw [ite_eq_left rfl, ite_eq_left rfl]; omega
        · have hne : u.1 + 1 ≠ j.1 + 1 := fun h1 ↦ huj (Fin.ext (by omega))
          rw [ite_eq_right huj, ite_eq_right hne, add_zero]
    have hl : ∑ A : MagicSquare n r, componentCount A (j.1 + 1) • indA A =
        q j * #(Finset.univ.filter fun A : MagicSquare n r ↦
          ∀ u : Fin k, componentCount A (u.1 + 1) = q u) := by
      rw [Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      dsimp only [indA]; split_ifs with h
      · rw [smul_eq_mul, mul_one, mul_one, h j]
      · simp
    have hrhs : ∑ C : MagicSquare (n - (j.1 + 1)) r, indC C =
        #(Finset.univ.filter fun C : MagicSquare (n - (j.1 + 1)) r ↦
          ∀ u : Fin k, componentCount C (u.1 + 1) = q₀ u) := by
      rw [Finset.card_filter]
    rw [hl, hrhs, smul_eq_mul] at hstep; exact hstep
  · have hempty : (Finset.univ.filter fun A : MagicSquare n r ↦
        ∀ u : Fin k, componentCount A (u.1 + 1) = q u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro A _ hA
      have h0 := componentCount_eq_zero_of_gt A (not_le.mp hjn)
      have hj := hA j; omega
    rw [hempty, Finset.card_empty, mul_zero]

private lemma card_prefix_eq_real {r k : ℕ} (hr : 1 ≤ r) (n : ℕ) (q : Fin k → ℕ) :
    (#(Finset.univ.filter fun A : MagicSquare n r ↦
        ∀ j : Fin k, componentCount A (j.1 + 1) = q j) : ℝ) =
      if ∑ j : Fin k, (j.1 + 1) * q j ≤ n then
        ((n ! : ℝ) ^ 2) *
          Rat.cast (PowerSeries.coeff (n - ∑ j : Fin k, (j.1 + 1) * q j)
            (magicSquareCycleIndexSeries ℚ r (fun i ↦ if i ≤ k then 0 else 1))) *
          ∏ j : Fin k, ((irreducibleCount (j.1 + 1) r : ℝ) / (((j.1 + 1)! : ℝ) ^ 2)) ^ q j /
            ((q j)! : ℝ)
      else 0 := by
  classical
  generalize htot : ∑ j : Fin k, q j = tot
  induction tot generalizing n q with
  | zero =>
    have hq0 : ∀ j : Fin k, q j = 0 := fun j ↦
      Finset.sum_eq_zero_iff.mp htot j (Finset.mem_univ j)
    have hM0 : ∑ j : Fin k, (j.1 + 1) * q j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hq0 j, mul_zero]
    rw [hM0, ite_eq_left (Nat.zero_le n), Nat.sub_zero,
      Finset.prod_eq_one (fun j _ ↦ by
        rw [hq0 j, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]),
      mul_one, coeff_magicSquareCycleIndexSeries, Algebra.algebraMap_self, RingHom.id_apply]
    push_cast
    have hn0 : ((n ! : ℝ) ^ 2) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hn0, one_mul, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : ∀ j : Fin k, componentCount A (j.1 + 1) = q j
    · rw [ite_eq_left hA, Nat.cast_one]
      refine (Finset.prod_eq_one fun i hi ↦ ?_).symm
      by_cases hik : i ≤ k
      · have hi1 := (Finset.mem_Icc.mp hi).1
        have h0 := hA ⟨i - 1, by omega⟩
        rw [hq0, show (⟨i - 1, by omega⟩ : Fin k).1 + 1 = i by dsimp; omega] at h0
        rw [h0, pow_zero]
      · rw [ite_eq_right hik, Rat.cast_one, one_pow]
    · rw [ite_eq_right hA, Nat.cast_zero]
      push Not at hA; obtain ⟨j, hj⟩ := hA; rw [hq0 j] at hj
      have hjn : j.1 + 1 ≤ n := by
        by_contra hgt; exact hj (componentCount_eq_zero_of_gt A (not_le.mp hgt))
      exact (Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, hjn⟩)
        (by rw [ite_eq_left (by have := j.2; omega), Rat.cast_zero, zero_pow hj])).symm
  | succ tot ih =>
    obtain ⟨j, hqj⟩ : ∃ j : Fin k, 0 < q j := by
      by_contra h; push Not at h
      have hz : ∑ u : Fin k, q u = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Nat.eq_zero_of_le_zero (h u)
      omega
    let q₀ : Fin k → ℕ := fun u ↦ if u = j then q j - 1 else q u
    have htot₀ : ∑ u : Fin k, q₀ u = tot := by
      have h1 := (Finset.add_sum_erase Finset.univ q₀ (Finset.mem_univ j)).symm
      have h2 := (Finset.add_sum_erase Finset.univ q (Finset.mem_univ j)).symm
      have he : ∑ u ∈ Finset.univ.erase j, q₀ u = ∑ u ∈ Finset.univ.erase j, q u :=
        Finset.sum_congr rfl fun u hu ↦ by simp [q₀, (Finset.mem_erase.mp hu).1]
      have h0 : q₀ j = q j - 1 := by simp [q₀]
      omega
    have hsum_rel : ∑ u : Fin k, (u.1 + 1) * q u = (j.1 + 1) + ∑ u : Fin k, (u.1 + 1) * q₀ u := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun u : Fin k ↦ (u.1 + 1) * q₀ u)
        (Finset.mem_univ j)).symm
      have h2 := (Finset.add_sum_erase Finset.univ (fun u : Fin k ↦ (u.1 + 1) * q u)
        (Finset.mem_univ j)).symm
      have he : ∑ u ∈ Finset.univ.erase j, (u.1 + 1) * q₀ u =
          ∑ u ∈ Finset.univ.erase j, (u.1 + 1) * q u :=
        Finset.sum_congr rfl fun u hu ↦ by simp [q₀, (Finset.mem_erase.mp hu).1]
      have h0 : (j.1 + 1) * q₀ j + (j.1 + 1) = (j.1 + 1) * q j := by
        simp only [q₀, ↓reduceIte]
        calc (j.1 + 1) * (q j - 1) + (j.1 + 1) = (j.1 + 1) * (q j - 1 + 1) := by ring
          _ = (j.1 + 1) * q j := by rw [Nat.sub_add_cancel hqj]
      omega
    have hstep := congrArg (Nat.cast : ℕ → ℝ) (card_prefix_eq_step hr n q j hqj)
    have hqj_ne : (q j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqj.ne'
    by_cases hjn : j.1 + 1 ≤ n
    · rw [ite_eq_left hjn] at hstep; push_cast at hstep
      rw [ih (n - (j.1 + 1)) q₀ htot₀] at hstep
      have hle_iff : ∑ u : Fin k, (u.1 + 1) * q₀ u ≤ n - (j.1 + 1) ↔
          ∑ u : Fin k, (u.1 + 1) * q u ≤ n := by omega
      by_cases hle : ∑ u : Fin k, (u.1 + 1) * q u ≤ n
      · rw [ite_eq_left (hle_iff.mpr hle)] at hstep; rw [ite_eq_left hle]
        rw [show n - (j.1 + 1) - ∑ u : Fin k, (u.1 + 1) * q₀ u =
          n - ∑ u : Fin k, (u.1 + 1) * q u by omega] at hstep
        have hprod_rel :
            (∏ u : Fin k, ((irreducibleCount (u.1 + 1) r : ℝ) / (((u.1 + 1)! : ℝ) ^ 2)) ^ q u /
              ((q u)! : ℝ)) =
            (((irreducibleCount (j.1 + 1) r : ℝ) / (((j.1 + 1)! : ℝ) ^ 2)) / (q j : ℝ)) *
              ∏ u : Fin k, ((irreducibleCount (u.1 + 1) r : ℝ) / (((u.1 + 1)! : ℝ) ^ 2)) ^ q₀ u /
                ((q₀ u)! : ℝ) := by
          have herase :
              ∏ u ∈ Finset.univ.erase j,
                ((irreducibleCount (u.1 + 1) r : ℝ) / (((u.1 + 1)! : ℝ) ^ 2)) ^ q₀ u /
                  ((q₀ u)! : ℝ) =
              ∏ u ∈ Finset.univ.erase j,
                ((irreducibleCount (u.1 + 1) r : ℝ) / (((u.1 + 1)! : ℝ) ^ 2)) ^ q u /
                  ((q u)! : ℝ) :=
            Finset.prod_congr rfl fun u hu ↦ by
              dsimp only [q₀]; rw [ite_eq_right (Finset.mem_erase.mp hu).1]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), herase,
            show q₀ j = q j - 1 by simp [q₀], ← mul_assoc]
          congr 1
          have hfac : ((q j)! : ℝ) = (q j : ℝ) * (((q j - 1)! : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_factorial_pred hqj.ne').symm
          have hpow : ((irreducibleCount (j.1 + 1) r : ℝ) / (((j.1 + 1)! : ℝ) ^ 2)) ^ q j =
              ((irreducibleCount (j.1 + 1) r : ℝ) / (((j.1 + 1)! : ℝ) ^ 2)) *
                ((irreducibleCount (j.1 + 1) r : ℝ) / (((j.1 + 1)! : ℝ) ^ 2)) ^ (q j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hqj]
          rw [hfac, hpow]; ring
        have hch : (n.choose (j.1 + 1) : ℝ) * ((j.1 + 1)! : ℝ) * ((n - (j.1 + 1))! : ℝ) =
            (n ! : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
        have hj0 : ((j.1 + 1)! : ℝ) ≠ 0 := by positivity
        refine mul_left_cancel₀ hqj_ne ?_
        rw [hstep, hprod_rel]; field_simp [hqj_ne, hj0]; rw [← hch]; ring
      · rw [ite_eq_right (mt hle_iff.mp hle), mul_zero] at hstep
        rw [ite_eq_right hle]
        exact (mul_eq_zero.mp hstep).resolve_left hqj_ne
    · rw [ite_eq_right hjn, Nat.cast_zero] at hstep
      have hnot : ¬ ∑ u : Fin k, (u.1 + 1) * q u ≤ n := by omega
      rw [ite_eq_right hnot]; push_cast at hstep
      exact (mul_eq_zero.mp hstep).resolve_left hqj_ne

/-- Exact finite-`n` joint PMF of $(\chi_1(\mathcal{A}_n), \ldots, \chi_k(\mathcal{A}_n))$ under
`uniformMagicSquare n r` (`1 ≤ r`), expressed via the zero-prefix cycle index series. -/
theorem uniformMagicSquare_real_forall_componentCount_eq {r : ℕ} (hr : 1 ≤ r) (n k : ℕ)
    (q : Fin k → ℕ) :
    (uniformMagicSquare n r).real {A | ∀ j : Fin k, componentCount A (j.1 + 1) = q j} =
      if ∑ j : Fin k, (j.1 + 1) * q j ≤ n then
        ((n ! : ℝ) ^ 2 / (magicSquareCount n r : ℝ)) *
          Rat.cast (PowerSeries.coeff (n - ∑ j : Fin k, (j.1 + 1) * q j)
            (magicSquareCycleIndexSeries ℚ r (fun i ↦ if i ≤ k then 0 else 1))) *
          ∏ j : Fin k, ((irreducibleCount (j.1 + 1) r : ℝ) / (((j.1 + 1)! : ℝ) ^ 2)) ^ q j /
            ((q j)! : ℝ)
      else 0 := by
  classical
  have hprob : (uniformMagicSquare n r).real {A | ∀ j : Fin k, componentCount A (j.1 + 1) = q j} =
      (#(Finset.univ.filter fun A : MagicSquare n r ↦
          ∀ j : Fin k, componentCount A (j.1 + 1) = q j) : ℝ) / (magicSquareCount n r : ℝ) := by
    rw [uniformMagicSquare_real_apply, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    refine congrArg (fun s : Finset (MagicSquare n r) ↦ (s.card : ℝ) / _) ?_
    ext A; simp
  rw [hprob, card_prefix_eq_real hr n q]
  split_ifs <;> [ring; rw [zero_div]]

end JointMoments

end Papers.arxiv_2410_10334.MagicSquare
