module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Zhibin Du, "Note on the
   Spectra of Steiner Distance Hypermatrices", arXiv:2403.02287,
   https://arxiv.org/abs/2403.02287, DOI: https://doi.org/10.37236/12850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SteinerHypermatrixTree
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Shared Definitions and Bridge Results for `arXiv:2403.02287`

Provides the shared paper-specific constructions and bridges for Cooper and Du's paper
*Note on the Spectra of Steiner Distance Hypermatrices* (`arXiv:2403.02287`):

1. **Qi's binary Sylvester hyperdeterminant formula (`qiBinarySylvester`,
   `hyperdet_eq_det_qiBinarySylvester`)**: formalizes Proposition 2.1 in Section 2
   (`main.tex:51-68`) expressing `Hypermatrix.hyperdet A` of a dimension-`2` order-`k` symmetric
   hypermatrix with entries `a_t` at `t` ones as the determinant of the `2(k - 1) × 2(k - 1)`
   Sylvester matrix.
2. **Star trees (`starFin`, `isTree_starFin`, `starFin_edgeFinset`, `starFin_edgeSide_leaf`,
   `starFin_edgeSide_center`)**: the `(m + 1)`-vertex star tree `K_{1,m}` on `Fin (m + 1)` with
   center `0`, together with its edge enumeration and bridge edge-side characterizations used in
   the counterexample to Theorem 1.1 on `K_{1,350}`.
3. **Section 3 conjectures and open-question equivalence (`paperConjectureOne`,
   `paperConjectureTwo`, `SteinerSpectralRadiusPathMaxAllGraphsConjecture`,
   `steinerSpectralRadiusPathMaxAllGraphsConjecture_iff_connected`)**: faithfully links the paper's
   two conjectures and the all-graphs vs. connected-graphs formulations of Question 2 (`P_n`
   path maximization of the Steiner spectral radius).

## Main declarations

* `Papers.arxiv_2403_02287.qiBinarySylvester`,
  `Papers.arxiv_2403_02287.hyperdet_eq_det_qiBinarySylvester`.
* `Papers.arxiv_2403_02287.starFin`, `Papers.arxiv_2403_02287.isTree_starFin`,
  `Papers.arxiv_2403_02287.starFin_edgeFinset`,
  `Papers.arxiv_2403_02287.starFin_edgeSide_leaf`,
  `Papers.arxiv_2403_02287.starFin_edgeSide_center`.
* `Papers.arxiv_2403_02287.paperConjectureOne`,
  `Papers.arxiv_2403_02287.paperConjectureTwo`,
  `Papers.arxiv_2403_02287.SteinerSpectralRadiusPathMaxAllGraphsConjecture`,
  `Papers.arxiv_2403_02287.steinerSpectralRadiusPathMaxAllGraphsConjecture_iff_connected`.

## Source correspondence

* Proposition 2.1 (`main.tex:51-68`): `qiBinarySylvester`, `hyperdet_eq_det_qiBinarySylvester`.
* Conjecture 1 (`main.tex:206-208`): `paperConjectureOne`, `paperConjectureOne_iff_exists_fn`.
* Conjecture 2 (`main.tex:212-214`): `paperConjectureTwo`.
* Question 2 (`main.tex:224-226`): `SteinerSpectralRadiusPathMaxAllGraphsConjecture`,
  `steinerSpectralRadiusPathMaxAllGraphsConjecture_iff_connected`.
-/

public section

namespace Papers.arxiv_2403_02287

/-! ### Section 1: Qi's Binary Sylvester Formula (`main.tex:51-68`) -/

section QiBinarySylvester

/-- Qi's `2(k - 1) × 2(k - 1)` Sylvester matrix for an order-`k`, dimension-`2` symmetric
hypermatrix whose entry at multi-indices with `t` ones equals `a t`. -/
def qiBinarySylvester (k : ℕ) {R : Type*} [CommSemiring R] (a : ℕ → R) :
    Matrix (Fin ((k - 1) + (k - 1))) (Fin ((k - 1) + (k - 1))) R :=
  Matrix.of fun i j ↦
    i.addCases
      (fun i₁ ↦
        if (j : ℕ) ∈ Set.Icc (i₁ : ℕ) ((i₁ : ℕ) + (k - 1)) then
          (Nat.choose (k - 1) ((j : ℕ) - (i₁ : ℕ)) : R) * a ((j : ℕ) - (i₁ : ℕ))
        else 0)
      (fun i₁ ↦
        if (j : ℕ) ∈ Set.Icc (i₁ : ℕ) ((i₁ : ℕ) + (k - 1)) then
          (Nat.choose (k - 1) ((j : ℕ) - (i₁ : ℕ)) : R) * a ((j : ℕ) - (i₁ : ℕ) + 1)
        else 0)

/-- Definitional unfolding of `qiBinarySylvester`. -/
theorem qiBinarySylvester_def (k : ℕ) {R : Type*} [CommSemiring R] (a : ℕ → R) :
    qiBinarySylvester k a =
      Matrix.of fun i j ↦
        i.addCases
          (fun i₁ ↦
            if (j : ℕ) ∈ Set.Icc (i₁ : ℕ) ((i₁ : ℕ) + (k - 1)) then
              (Nat.choose (k - 1) ((j : ℕ) - (i₁ : ℕ)) : R) * a ((j : ℕ) - (i₁ : ℕ))
            else 0)
          (fun i₁ ↦
            if (j : ℕ) ∈ Set.Icc (i₁ : ℕ) ((i₁ : ℕ) + (k - 1)) then
              (Nat.choose (k - 1) ((j : ℕ) - (i₁ : ℕ)) : R) * a ((j : ℕ) - (i₁ : ℕ) + 1)
            else 0) := by
  rfl

/-- Top-half row evaluation of `qiBinarySylvester`. -/
@[simp]
theorem qiBinarySylvester_apply_castAdd (k : ℕ) {R : Type*} [CommSemiring R] (a : ℕ → R)
    (i₁ : Fin (k - 1)) (j : Fin ((k - 1) + (k - 1))) :
    qiBinarySylvester k a (Fin.castAdd (k - 1) i₁) j =
      if (j : ℕ) ∈ Set.Icc (i₁ : ℕ) ((i₁ : ℕ) + (k - 1)) then
        (Nat.choose (k - 1) ((j : ℕ) - (i₁ : ℕ)) : R) * a ((j : ℕ) - (i₁ : ℕ))
      else 0 := by
  rw [qiBinarySylvester_def, Matrix.of_apply, Fin.addCases_left]

/-- Bottom-half row evaluation of `qiBinarySylvester` (`Fin.natAdd` form). -/
theorem qiBinarySylvester_apply_natAdd (k : ℕ) {R : Type*} [CommSemiring R] (a : ℕ → R)
    (i₁ : Fin (k - 1)) (j : Fin ((k - 1) + (k - 1))) :
    qiBinarySylvester k a (Fin.natAdd (k - 1) i₁) j =
      if (j : ℕ) ∈ Set.Icc (i₁ : ℕ) ((i₁ : ℕ) + (k - 1)) then
        (Nat.choose (k - 1) ((j : ℕ) - (i₁ : ℕ)) : R) * a ((j : ℕ) - (i₁ : ℕ) + 1)
      else 0 := by
  rw [qiBinarySylvester_def, Matrix.of_apply, Fin.addCases_right]

/-- Bottom-half row evaluation of `qiBinarySylvester` in `simp`-normal `Fin.addNat` form. -/
@[simp]
theorem qiBinarySylvester_apply_addNat (k : ℕ) {R : Type*} [CommSemiring R] (a : ℕ → R)
    (i₁ : Fin (k - 1)) (j : Fin ((k - 1) + (k - 1))) :
    qiBinarySylvester k a (i₁.addNat (k - 1)) j =
      if (j : ℕ) ∈ Set.Icc (i₁ : ℕ) ((i₁ : ℕ) + (k - 1)) then
        (Nat.choose (k - 1) ((j : ℕ) - (i₁ : ℕ)) : R) * a ((j : ℕ) - (i₁ : ℕ) + 1)
      else 0 := by
  rw [← Fin.natAdd_eq_addNat, qiBinarySylvester_apply_natAdd]

private lemma card_filter_count_one_eq_choose (r s : ℕ) :
    (Finset.univ.filter fun m : Fin r → Fin 2 ↦
        (Finset.univ.filter fun j : Fin r ↦ m j = 1).card = s).card =
      Nat.choose r s := by
  let φ : (Fin r → Fin 2) → Finset (Fin r) := fun m ↦ Finset.univ.filter fun j ↦ m j = 1
  have hbij :
      (Finset.univ.filter fun m : Fin r → Fin 2 ↦ (φ m).card = s).card =
        ((Finset.univ : Finset (Fin r)).powersetCard s).card := by
    refine Finset.card_bij (fun m _ ↦ φ m) ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hm).2⟩
    · intro m₁ _ m₂ _ heq
      funext j
      have hiff : m₁ j = 1 ↔ m₂ j = 1 := by
        have h1 : j ∈ φ m₁ ↔ j ∈ φ m₂ := by rw [heq]
        simpa [φ] using h1
      by_cases hj1 : m₁ j = 1
      · rw [hj1, (hiff.mp hj1).symm]
      · have hj1_0 : m₁ j = 0 :=
          Fin.ext (by have := (m₁ j).isLt; have := Fin.val_ne_of_ne hj1; omega)
        have hj2 : m₂ j ≠ 1 := fun h ↦ hj1 (hiff.mpr h)
        have hj2_0 : m₂ j = 0 :=
          Fin.ext (by have := (m₂ j).isLt; have := Fin.val_ne_of_ne hj2; omega)
        rw [hj1_0, hj2_0]
    · intro S hS
      have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      let m : Fin r → Fin 2 := fun j ↦ if j ∈ S then 1 else 0
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hφ : φ m = S := by
          ext j
          simp [φ, m]
        rw [hφ, hScard]
      · ext j
        simp [φ, m]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma dehom_contractionPoly_of_count_one {k : ℕ} (hk : 2 ≤ k) {R : Type*} [CommRing R]
    (a : ℕ → R) (A : Hypermatrix k (Fin 2) R)
    (ha : ∀ m : Fin k → Fin 2, A m = a (Finset.univ.filter fun j ↦ m j = 1).card)
    (i : Fin 2) :
    MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then (1 : Polynomial R)
        else Polynomial.X) (A.contractionPoly i) =
      ∑ s ∈ Finset.range k,
        Polynomial.C ((Nat.choose (k - 1) s : R) * a (s + (i : ℕ))) * Polynomial.X ^ s := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let g : Fin 2 → Polynomial R := fun j ↦ if j = 0 then 1 else Polynomial.X
  let cnt : (Fin (r + 1) → Fin 2) → ℕ := fun m ↦ (Finset.univ.filter fun j ↦ m j = 1).card
  change MvPolynomial.eval₂ Polynomial.C g (A.contractionPoly i) =
    ∑ s ∈ Finset.range (r + 1 + 1),
      Polynomial.C ((Nat.choose (r + 1) s : R) * a (s + (i : ℕ))) * Polynomial.X ^ s
  rw [Hypermatrix.contractionPoly_apply_succ, MvPolynomial.eval₂_sum]
  have hterm (m : Fin (r + 1) → Fin 2) :
      MvPolynomial.eval₂ Polynomial.C g
          (MvPolynomial.C (A (Hypermatrix.consIdx i m)) * ∏ j : Fin (r + 1), MvPolynomial.X (m j)) =
        Polynomial.C (a (cnt m + (i : ℕ))) * Polynomial.X ^ cnt m := by
    have hcons :
        (Finset.univ.filter fun j : Fin (r + 1 + 1) ↦ Hypermatrix.consIdx i m j = 1).card =
          cnt m + (i : ℕ) := by
      rw [Finset.card_filter, Fin.sum_univ_succ]
      have h0 : (if Hypermatrix.consIdx i m 0 = 1 then 1 else 0) = if i = 1 then 1 else 0 := by
        rw [Hypermatrix.consIdx_zero]
      have htail :
          (∑ j : Fin (r + 1), if Hypermatrix.consIdx i m j.succ = 1 then 1 else 0) = cnt m := by
        dsimp only [cnt]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Hypermatrix.consIdx_succ]
      rw [h0, htail]
      by_cases hi : i = 0
      · subst hi; simp
      · have hi1 : i = 1 := Fin.ext (by have := i.isLt; have := Fin.val_ne_of_ne hi; omega)
        subst hi1; simp [Nat.add_comm]
    have hprod : (∏ j : Fin (r + 1), g (m j)) = Polynomial.X ^ cnt m := by
      have hpt : ∀ j : Fin (r + 1), g (m j) = if m j = 1 then Polynomial.X else 1 := fun j ↦ by
        by_cases hj : m j = 0
        · simp [g, hj]
        · have hj1 : m j = 1 :=
            Fin.ext (by have := (m j).isLt; have := Fin.val_ne_of_ne hj; omega)
          simp [g, hj1]
      simp_rw [hpt, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, cnt]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod,
      MvPolynomial.eval₂_X, hprod, ha (Hypermatrix.consIdx i m), hcons]
  simp_rw [hterm]
  have hmaps : ∀ m ∈ (Finset.univ : Finset (Fin (r + 1) → Fin 2)),
      cnt m ∈ Finset.range (r + 1 + 1) := fun m _ ↦ by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hc :
      (∑ m ∈ Finset.univ.filter (fun m ↦ cnt m = s),
          Polynomial.C (a (cnt m + (i : ℕ))) * Polynomial.X ^ cnt m) =
        ∑ _m ∈ Finset.univ.filter (fun m ↦ cnt m = s),
          Polynomial.C (a (s + (i : ℕ))) * Polynomial.X ^ s :=
    Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
  rw [hc, Finset.sum_const, card_filter_count_one_eq_choose (r + 1) s, nsmul_eq_mul,
    map_mul, Polynomial.C_eq_natCast]
  ring

/-- **Qi's binary Sylvester formula** (`main.tex:51-68`): for an order-`k` (`k ≥ 2`),
dimension-`2` symmetric hypermatrix `A` whose entry at multi-indices with `t` coordinates equal
to `1` is `a t`, `A.hyperdet` equals `(qiBinarySylvester k a).det`. -/
theorem hyperdet_eq_det_qiBinarySylvester {k : ℕ} (hk : 2 ≤ k) {R : Type*} [CommRing R]
    (a : ℕ → R) (A : Hypermatrix k (Fin 2) R)
    (ha : ∀ m : Fin k → Fin 2, A m = a (Finset.univ.filter fun j ↦ m j = 1).card) :
    A.hyperdet = (qiBinarySylvester k a).det := by
  let P₀ : Polynomial R :=
    ∑ s ∈ Finset.range k, Polynomial.C ((Nat.choose (k - 1) s : R) * a s) * Polynomial.X ^ s
  let P₁ : Polynomial R :=
    ∑ s ∈ Finset.range k, Polynomial.C ((Nat.choose (k - 1) s : R) * a (s + 1)) * Polynomial.X ^ s
  have hP₀ :
      MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then (1 : Polynomial R)
          else Polynomial.X) (A.contractionPoly 0) = P₀ := by
    simpa [P₀] using dehom_contractionPoly_of_count_one hk a A ha 0
  have hP₁ :
      MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then (1 : Polynomial R)
          else Polynomial.X) (A.contractionPoly 1) = P₁ := by
    simpa [P₁] using dehom_contractionPoly_of_count_one hk a A ha 1
  rw [Hypermatrix.hyperdet_fin_two hk A, hP₀, hP₁, Polynomial.resultant,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Polynomial.sylvester, Matrix.of_apply]
  have hcoeff₀ (d : ℕ) (hd : d ≤ k - 1) :
      P₀.coeff d = (Nat.choose (k - 1) d : R) * a d := by
    change (Polynomial.lcoeff R d) P₀ = _
    dsimp only [P₀]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [show d < k by omega]
  have hcoeff₁ (d : ℕ) (hd : d ≤ k - 1) :
      P₁.coeff d = (Nat.choose (k - 1) d : R) * a (d + 1) := by
    change (Polynomial.lcoeff R d) P₁ = _
    dsimp only [P₁]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [show d < k by omega]
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₁ ↦ ?_) i
  · simp only [Fin.addCases_left, qiBinarySylvester_apply_castAdd]
    split_ifs with hj
    · rw [hcoeff₀ _ (by rcases hj with ⟨h1, h2⟩; omega)]
    · rfl
  · simp only [Fin.addCases_right, qiBinarySylvester_apply_natAdd]
    split_ifs with hj
    · rw [hcoeff₁ _ (by rcases hj with ⟨h1, h2⟩; omega)]
    · rfl

end QiBinarySylvester

/-! ### Section 2: Star Trees `starFin m` -/

section StarTree

/-- The `(m + 1)`-vertex star graph `K_{1,m}` on `Fin (m + 1)` with center `0` and leaves
`1, …, m`. -/
def starFin (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Definitional unfolding of `(starFin m).Adj`. -/
@[simp, grind =]
theorem starFin_adj (m : ℕ) (u v : Fin (m + 1)) :
    (starFin m).Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by
  rfl

instance instDecidableRelStarFinAdj (m : ℕ) : DecidableRel (starFin m).Adj :=
  fun u v ↦ decidable_of_iff' _ (starFin_adj m u v)

/-- The star graph `starFin m` is a tree for every `m : ℕ`. -/
theorem isTree_starFin (m : ℕ) : (starFin m).IsTree where
  connected := ⟨fun u v ↦ by
    have h0 : ∀ w : Fin (m + 1), (starFin m).Reachable 0 w := fun w ↦ by
      by_cases hw : w = 0
      · subst hw; exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable ((starFin_adj m 0 w).mpr (Or.inl ⟨rfl, hw⟩))
    exact (h0 u).symm.trans (h0 v)⟩
  isAcyclic := by
    intro v c hc
    have hlen := hc.three_le_length
    have hnd := hc.support_nodup
    cases c with
    | nil => exact absurd SimpleGraph.Walk.Nil.nil hc.not_nil
    | @cons _ w _ hw c₁ =>
      cases c₁ with
      | nil => exact hw.ne rfl
      | @cons _ u _ hu c₂ =>
        rw [starFin_adj] at hw hu
        by_cases hv : v = 0
        · subst hv
          have hw0 : w ≠ 0 := by
            rcases hw with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd rfl h
          have hu0 : u = 0 := by
            rcases hu with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hw0 h).elim
            · exact h
          subst hu0
          cases c₂ with
          | nil =>
            simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
            omega
          | @cons _ _ _ _ c₃ =>
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 c₃.end_mem_support
        · have hw0 : w = 0 := by
            rcases hw with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hv h).elim
            · exact h
          subst hw0
          have hu0 : u ≠ 0 := by
            rcases hu with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd rfl h
          cases c₂ with
          | nil =>
            simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
            omega
          | @cons _ t _ ht c₃ =>
            rw [starFin_adj] at ht
            have ht0 : t = 0 := by
              rcases ht with ⟨h, _⟩ | ⟨h, _⟩
              · exact (hu0 h).elim
              · exact h
            subst ht0
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
            exact (List.nodup_cons.mp hnd).1 (by simp)

/-- Exact edge finset of `starFin m`: the image of `v : Fin m ↦ s(0, v.succ)`. -/
theorem starFin_edgeFinset (m : ℕ) :
    (starFin m).edgeFinset =
      Finset.image (fun v : Fin m ↦ s((0 : Fin (m + 1)), v.succ)) Finset.univ := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hab
    rw [SimpleGraph.mem_edgeSet, starFin_adj] at hab
    rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · obtain ⟨v, hv⟩ := Fin.exists_succ_eq.mpr hb
      exact ⟨v, by rw [hv]⟩
    · obtain ⟨v, hv⟩ := Fin.exists_succ_eq.mpr ha
      exact ⟨v, by rw [hv, Sym2.eq_swap]⟩
  · rintro ⟨v, he⟩
    rw [SimpleGraph.mem_edgeSet, starFin_adj]
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, Fin.succ_ne_zero v⟩
    · exact Or.inr ⟨rfl, Fin.succ_ne_zero v⟩

/-- In `starFin m`, the `v.succ`-side of the leaf edge `s(v.succ, 0)` is the singleton
`{v.succ}`. -/
theorem starFin_edgeSide_leaf (m : ℕ) (v : Fin m) :
    (starFin m).edgeSide v.succ 0 = {v.succ} :=
  SimpleGraph.edgeSide_eq_singleton fun y hy ↦ by
    rw [starFin_adj] at hy
    rcases hy with ⟨h0, _⟩ | ⟨hy0, _⟩
    · exact absurd h0 (Fin.succ_ne_zero v)
    · exact hy0

/-- In `starFin m`, the `0`-side of the leaf edge `s(0, v.succ)` is `({v.succ})ᶜ`. -/
theorem starFin_edgeSide_center (m : ℕ) (v : Fin m) :
    (starFin m).edgeSide 0 v.succ = ({v.succ} : Finset (Fin (m + 1)))ᶜ := by
  have hT := isTree_starFin m
  have hadj : (starFin m).Adj 0 v.succ :=
    (starFin_adj m 0 v.succ).mpr (Or.inl ⟨rfl, v.succ_ne_zero⟩)
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj.symm
  rw [← hbr.compl_edgeSide hT.connected.preconnected, starFin_edgeSide_leaf]

end StarTree

/-! ### Section 3: Conjectures and Question 2 Equivalence (`main.tex:206-226`) -/

section Conjectures

/-- Conjecture 1 (`main.tex:206-208`): `det(D_k(T))` depends only on `|V(T)|` and `k` for
finite trees `T`. Canonical alias of `SimpleGraph.SteinerHyperdetTreeInvariantConjecture`. -/
abbrev paperConjectureOne.{u} : Prop :=
  SimpleGraph.SteinerHyperdetTreeInvariantConjecture.{u}

/-- Equivalence between `paperConjectureOne` and existence of a function `f(n, k)` computing
`T.steinerHyperdet k` for every `n`-vertex tree `T` and `k ≥ 2`. -/
theorem paperConjectureOne_iff_exists_fn.{u} :
    paperConjectureOne.{u} ↔
      ∃ f : ℕ → ℕ → ℝ,
        ∀ (V : Type u) [Fintype V] (T : SimpleGraph V), T.IsTree → ∀ k : ℕ, 2 ≤ k →
          T.steinerHyperdet k = f (Fintype.card V) k := by
  classical
  rw [paperConjectureOne, SimpleGraph.steinerHyperdetTreeInvariantConjecture_iff]
  constructor
  · intro h
    refine ⟨fun n k ↦
      if hne : ∃ (V : Type u) (_ : Fintype V) (T : SimpleGraph V),
          T.IsTree ∧ Fintype.card V = n then
        @SimpleGraph.steinerHyperdet hne.choose hne.choose_spec.choose
          hne.choose_spec.choose_spec.choose k
      else 0, ?_⟩
    intro V instV T hT k hk
    dsimp only
    split_ifs with hne
    · obtain ⟨hT', hcard⟩ := hne.choose_spec.choose_spec.choose_spec
      let _ : Fintype hne.choose := hne.choose_spec.choose
      exact h V hne.choose T hne.choose_spec.choose_spec.choose hT hT' hcard.symm k hk
    · exact absurd ⟨V, instV, T, hT, rfl⟩ hne
  · rintro ⟨f, hf⟩ V W _ _ T₁ T₂ hT₁ hT₂ hcard k hk
    rw [hf V T₁ hT₁ k hk, hf W T₂ hT₂ k hk, hcard]

/-- Conjecture 2 (`main.tex:212-214`): whenever `det(D_k(T)) ≠ 0` for a finite tree `T`, its sign
is `(-1) ^ (|V(T)| - 1)`. Canonical alias of `SimpleGraph.SteinerHypermatrixSignConjecture`. -/
abbrev paperConjectureTwo.{u} : Prop :=
  SimpleGraph.SteinerHypermatrixSignConjecture.{u}

/-- Question 2 (`main.tex:224-226`) stated over all finite simple graphs (not only connected
ones): for all finite `V`, `G : SimpleGraph V`, and `k ≥ 2`, `ρ(D_k(G)) ≤ ρ(D_k(P_{|V|}))`. -/
def SteinerSpectralRadiusPathMaxAllGraphsConjecture.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
    (G.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius ≤
      ((SimpleGraph.pathGraph (Fintype.card V)).steinerHypermatrix k :
        Hypermatrix k (Fin (Fintype.card V)) ℝ).spectralRadius

@[simp]
theorem steinerSpectralRadiusPathMaxAllGraphsConjecture_iff.{u} :
    SteinerSpectralRadiusPathMaxAllGraphsConjecture.{u} ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
        (G.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius ≤
          ((SimpleGraph.pathGraph (Fintype.card V)).steinerHypermatrix k :
            Hypermatrix k (Fin (Fintype.card V)) ℝ).spectralRadius := by
  rfl

private lemma spectralRadius_of_isEmpty {r : ℕ} {V : Type*} [Fintype V] [IsEmpty V]
    (A : Hypermatrix r V ℝ) : A.spectralRadius = 0 := by
  rw [Hypermatrix.spectralRadius_def]
  have hemp : { t : ℝ | ∃ μ : ℂ, Hypermatrix.IsEigenvalue (R := ℂ)
      (Hypermatrix.toComplex A) μ ∧ t = ‖μ‖ } = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro μ ⟨z, hz, _⟩ _
    exact hz (funext isEmptyElim)
  rw [hemp, Real.sSup_empty]

private lemma steinerSpectralRadius_le_connected_supergraph {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    ∃ G' : SimpleGraph V, G'.Connected ∧
      (G.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius ≤
        (G'.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius := by
  classical
  let v₀ : V := Classical.arbitrary V
  let c₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  let rep : G.ConnectedComponent → V := fun c ↦ if c = c₀ then v₀ else c.out
  have hrep_mem : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c := fun c ↦ by
    dsimp only [rep]
    split_ifs with hc
    · rw [hc]
    · exact c.out_eq
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦
        G.Adj u v ∨
          (u = v₀ ∧ G.connectedComponentMk v ≠ c₀ ∧ v = rep (G.connectedComponentMk v)) ∨
          (v = v₀ ∧ G.connectedComponentMk u ≠ c₀ ∧ u = rep (G.connectedComponentMk u))
      symm := ⟨fun u v h ↦ by
        rcases h with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩
      loopless := ⟨fun u h ↦ by
        rcases h with h | ⟨rfl, hc, _⟩ | ⟨rfl, hc, _⟩
        · exact G.loopless.irrefl u h
        · exact hc rfl
        · exact hc rfl⟩ }
  have hG_le : G ≤ G' := fun _ _ h ↦ Or.inl h
  have hreach_G_G' : ∀ {a b : V}, G.Reachable a b → G'.Reachable a b := fun h ↦ h.mono hG_le
  have hG'_conn : G'.Connected := ⟨fun u v ↦ by
    have h0 : ∀ w : V, G'.Reachable v₀ w := fun w ↦ by
      let c := G.connectedComponentMk w
      have hcw : G.Reachable (rep c) w :=
        SimpleGraph.ConnectedComponent.exact ((hrep_mem c).trans rfl)
      by_cases hc : c = c₀
      · have hv0 : rep c = v₀ := ite_eq_left_iff.mpr fun hne ↦ (hne hc).elim
        rw [hv0] at hcw
        exact hreach_G_G' hcw
      · have hadj : G'.Adj v₀ (rep c) := by
          refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
          · rw [hrep_mem c]; exact hc
          · rw [hrep_mem c]
        exact hadj.reachable.trans (hreach_G_G' hcw)
    exact (h0 u).symm.trans (h0 v)⟩
  refine ⟨G', hG'_conn, ?_⟩
  refine Hypermatrix.spectralRadius_mono hk
    (SimpleGraph.isSymmetric_steinerHypermatrix G k)
    (SimpleGraph.isNonneg_steinerHypermatrix G k)
    (SimpleGraph.isSymmetric_steinerHypermatrix G' k) fun m ↦ ?_
  simp only [SimpleGraph.steinerHypermatrix_apply, Nat.cast_le]
  let S : Set V := Set.range m
  by_cases hsame : ∃ c : G.ConnectedComponent, ∀ x ∈ S, G.connectedComponentMk x = c
  · obtain ⟨c, hc⟩ := hsame
    have hk_pos : 0 < k := by omega
    have hS_ne : S.Nonempty := ⟨m ⟨0, hk_pos⟩, ⟨⟨0, hk_pos⟩, rfl⟩⟩
    obtain ⟨H', hH'_conn, _, hSH', hcard⟩ :=
      PaperLib.SimpleGraph.Connected.exists_subgraph_steinerDist hG'_conn (Set.toFinite S)
    rw [← hcard]
    have hedge_cross : ∀ {c₁ : G.ConnectedComponent}, c₁ ≠ c₀ → ∀ {a b : V},
        G'.Adj a b → (a ∈ c₁.supp ↔ b ∉ c₁.supp) → s(a, b) = s(v₀, rep c₁) := by
      intro c₁ hc₁ a b hadj hdiff
      have hne_comp : G.connectedComponentMk a ≠ G.connectedComponentMk b := by
        intro heq
        have ha_iff : a ∈ c₁.supp ↔ b ∈ c₁.supp := by
          simp [SimpleGraph.ConnectedComponent.mem_supp_iff, heq]
        by_cases ha : a ∈ c₁.supp
        · have hb := (ha_iff.mp ha)
          exact ((hdiff.mp ha) hb).elim
        · have hb : b ∉ c₁.supp := fun hb ↦ ha (ha_iff.mpr hb)
          exact ha (hdiff.mpr hb)
      rcases hadj with hG | ⟨rfl, _, hb⟩ | ⟨rfl, _, ha⟩
      · exact False.elim (hne_comp (SimpleGraph.ConnectedComponent.sound hG.reachable))
      · have hnot : v₀ ∉ c₁.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          exact hc₁.symm
        have hb_mem : b ∈ c₁.supp := by by_contra hbn; exact hnot (hdiff.mpr hbn)
        have hcomp_b : G.connectedComponentMk b = c₁ :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ b).mp hb_mem
        rw [hb, hcomp_b]
      · have hnot : v₀ ∉ c₁.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          exact hc₁.symm
        have ha_mem : a ∈ c₁.supp := hdiff.mpr hnot
        have hcomp_a : G.connectedComponentMk a = c₁ :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ a).mp ha_mem
        rw [ha, hcomp_a, Sym2.eq_swap]
    have hwalk_cross : ∀ {c₁ : G.ConnectedComponent}, c₁ ≠ c₀ → ∀ {a b : V} (q : G'.Walk a b),
        (a ∈ c₁.supp ↔ b ∉ c₁.supp) → s(v₀, rep c₁) ∈ q.edges := by
      intro c₁ hc₁ a b q
      induction q with
      | nil =>
        intro hdiff
        exact False.elim (by tauto)
      | @cons u w z huw q ih =>
        intro hdiff
        by_cases hsame_uw : u ∈ c₁.supp ↔ w ∈ c₁.supp
        · exact List.mem_cons_of_mem _ (ih (hsame_uw.symm.trans hdiff))
        · have hcross : u ∈ c₁.supp ↔ w ∉ c₁.supp := by tauto
          simp [hedge_cross hc₁ huw hcross]
    have hG_of_mem_c : ∀ {u v : V}, u ∈ c.supp → v ∈ c.supp → G'.Adj u v → G.Adj u v := by
      intro u v hu hv hadj
      rcases hadj with h | ⟨rfl, hne, _⟩ | ⟨rfl, hne, _⟩
      · exact h
      · have huc : G.connectedComponentMk v₀ = c :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff c v₀).mp hu
        have hvc : G.connectedComponentMk v = c :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mp hv
        exact False.elim (hne (hvc.trans huc.symm))
      · have hvc : G.connectedComponentMk v₀ = c :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff c v₀).mp hv
        have huc : G.connectedComponentMk u = c :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff c u).mp hu
        exact False.elim (hne (huc.trans hvc.symm))
    let H : G.Subgraph :=
      { verts := H'.verts ∩ c.supp
        Adj := fun u v ↦ u ∈ c.supp ∧ v ∈ c.supp ∧ H'.Adj u v
        adj_sub := fun h ↦ hG_of_mem_c h.1 h.2.1 (H'.adj_sub h.2.2)
        edge_vert := fun {u v} h ↦ ⟨H'.edge_vert h.2.2, h.1⟩
        symm := ⟨fun {u v} h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ }
    have hSH : S ⊆ H.verts := fun v hv ↦ ⟨hSH' hv,
      (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr (hc v hv)⟩
    have hH_conn : H.Connected :=
      { coe :=
          { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
              obtain ⟨w⟩ := hH'_conn.coe.preconnected ⟨x, hx.1⟩ ⟨y, hy.1⟩
              let p : H'.coe.Walk ⟨x, hx.1⟩ ⟨y, hy.1⟩ := w.toPath
              have hp : p.IsPath := w.toPath.isPath
              have hsupp : ∀ z ∈ p.support, z.1 ∈ c.supp := by
                intro z hz
                by_contra hz_not
                obtain ⟨p₁, p₂, _, _, happ⟩ := hp.mem_support_iff_exists_append.mp hz
                have hmap_nodup : (p.map H'.hom).edges.Nodup := by
                  rw [SimpleGraph.Walk.edges_map]
                  exact hp.edges_nodup.map (Sym2.map.injective H'.hom_injective)
                have happ_edges : (p.map H'.hom).edges =
                    (p₁.map H'.hom).edges ++ (p₂.map H'.hom).edges := by
                  have hmap := congrArg (fun q ↦ (q.map H'.hom).edges) happ
                  rwa [SimpleGraph.Walk.map_append, SimpleGraph.Walk.edges_append] at hmap
                have hpair_mem : ∃ c₁ ≠ c₀,
                    s(v₀, rep c₁) ∈ (p₁.map H'.hom).edges ∧
                    s(v₀, rep c₁) ∈ (p₂.map H'.hom).edges := by
                  by_cases hc_eq : c = c₀
                  · have hcne : G.connectedComponentMk z.1 ≠ c₀ := by
                      intro hbad
                      apply hz_not
                      rw [hc_eq, SimpleGraph.ConnectedComponent.mem_supp_iff]
                      exact hbad
                    refine ⟨G.connectedComponentMk z.1, hcne,
                      hwalk_cross hcne (p₁.map H'.hom) ?_, hwalk_cross hcne (p₂.map H'.hom) ?_⟩
                    · have hx_not : x ∉ (G.connectedComponentMk z.1).supp := by
                        intro hxz
                        apply hz_not
                        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hxz ⊢
                        exact ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx.2) ▸
                          hxz.symm
                      have hz_in : z.1 ∈ (G.connectedComponentMk z.1).supp := rfl
                      change x ∈ (G.connectedComponentMk z.1).supp ↔
                        z.1 ∉ (G.connectedComponentMk z.1).supp
                      exact ⟨fun h ↦ absurd h hx_not, fun h ↦ absurd hz_in h⟩
                    · have hy_not : y ∉ (G.connectedComponentMk z.1).supp := by
                        intro hyz
                        apply hz_not
                        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hyz ⊢
                        exact ((SimpleGraph.ConnectedComponent.mem_supp_iff c y).mp hy.2) ▸
                          hyz.symm
                      have hz_in : z.1 ∈ (G.connectedComponentMk z.1).supp := rfl
                      change z.1 ∈ (G.connectedComponentMk z.1).supp ↔
                        y ∉ (G.connectedComponentMk z.1).supp
                      exact ⟨fun _ ↦ hy_not, fun _ ↦ hz_in⟩
                  · refine ⟨c, hc_eq, hwalk_cross hc_eq (p₁.map H'.hom) ?_,
                      hwalk_cross hc_eq (p₂.map H'.hom) ?_⟩
                    · change x ∈ c.supp ↔ z.1 ∉ c.supp
                      exact ⟨fun _ ↦ hz_not, fun _ ↦ hx.2⟩
                    · change z.1 ∈ c.supp ↔ y ∉ c.supp
                      exact ⟨fun h ↦ absurd h hz_not, fun h ↦ absurd hy.2 h⟩
                obtain ⟨c₁, _, hmem1, hmem2⟩ := hpair_mem
                rw [happ_edges, List.nodup_append] at hmap_nodup
                exact hmap_nodup.2.2 _ hmem1 _ hmem2 rfl
              have hwH : ∀ {a b : H'.verts} (q : H'.coe.Walk a b),
                  (∀ z ∈ q.support, z.1 ∈ c.supp) →
                  ∃ ha : a.1 ∈ H.verts, ∃ hb : b.1 ∈ H.verts,
                    H.coe.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
                intro a b q
                induction q with
                | nil =>
                  intro hq
                  refine ⟨⟨?_, hq _ (by simp)⟩, ⟨?_, hq _ (by simp)⟩,
                    SimpleGraph.Reachable.refl _⟩
                  all_goals exact Subtype.prop _
                | @cons u w z huw q ih =>
                  intro hq
                  have hu_c : u.1 ∈ c.supp :=
                    hq u (SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons huw q))
                  have hw_c : w.1 ∈ c.supp := hq w (by simp)
                  obtain ⟨hwH, hzH, hqr⟩ := ih fun t ht ↦ hq t (by simp [ht])
                  have huH : u.1 ∈ H.verts := ⟨u.2, hu_c⟩
                  have hadj : H.coe.Adj ⟨u.1, huH⟩ ⟨w.1, hwH⟩ := ⟨hu_c, hw_c, huw⟩
                  exact ⟨huH, hzH, hadj.reachable.trans hqr⟩
              obtain ⟨hx', hy', hreach⟩ := hwH p hsupp
              exact hreach
            nonempty := ⟨⟨m ⟨0, hk_pos⟩, hSH ⟨⟨0, hk_pos⟩, rfl⟩⟩⟩ } }
    have hsub_edge : H.edgeSet ⊆ H'.edgeSet := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      exact (H.mem_edgeSet.mp he).2.2
    exact (PaperLib.SimpleGraph.steinerDist_le_ncard_edgeSet hH_conn (Set.toFinite _) hSH).trans
      (Set.ncard_le_ncard hsub_edge (Set.toFinite _))
  · push Not at hsame
    have hzero : PaperLib.SimpleGraph.steinerDist G S = 0 := by
      rw [PaperLib.SimpleGraph.steinerDist_def]
      have hemp : {n : ℕ | ∃ H : G.Subgraph, H.Connected ∧ H.verts.Finite ∧ S ⊆ H.verts ∧
          H.edgeSet.ncard = n} = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro H hH _ hSH _
        have hk_pos : 0 < k := by omega
        let x₀ := m ⟨0, hk_pos⟩
        have hx₀ : x₀ ∈ S := ⟨⟨0, hk_pos⟩, rfl⟩
        obtain ⟨y, hyS, hyne⟩ := hsame (G.connectedComponentMk x₀)
        have hr := (hH.coe.preconnected ⟨x₀, hSH hx₀⟩ ⟨y, hSH hyS⟩).map H.hom
        exact hyne (SimpleGraph.ConnectedComponent.sound hr).symm
      rw [hemp, Nat.sInf_empty]
    rw [hzero]
    exact Nat.zero_le _

/-- Question 2 (`main.tex:224-226`) for arbitrary finite graphs is logically equivalent to the
connected-graph version `SimpleGraph.SteinerSpectralRadiusPathMaxConjecture`. -/
theorem steinerSpectralRadiusPathMaxAllGraphsConjecture_iff_connected.{u} :
    SteinerSpectralRadiusPathMaxAllGraphsConjecture.{u} ↔
      SimpleGraph.SteinerSpectralRadiusPathMaxConjecture.{u} := by
  rw [steinerSpectralRadiusPathMaxAllGraphsConjecture_iff,
    SimpleGraph.steinerSpectralRadiusPathMaxConjecture_iff]
  constructor
  · intro h V _ G _ k hk
    exact h V G k hk
  · intro h V _ G k hk
    rcases isEmpty_or_nonempty V with hV | hV
    · have hF : IsEmpty (Fin (Fintype.card V)) := by
        rw [Fintype.card_eq_zero]
        infer_instance
      rw [spectralRadius_of_isEmpty, spectralRadius_of_isEmpty]
    · obtain ⟨G', hG'_conn, hle⟩ := steinerSpectralRadius_le_connected_supergraph G hk
      exact hle.trans (h V G' hG'_conn k hk)

end Conjectures

end Papers.arxiv_2403_02287
