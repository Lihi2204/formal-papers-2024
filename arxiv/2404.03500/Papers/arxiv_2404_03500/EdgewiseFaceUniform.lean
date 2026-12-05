module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v1),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03500.EdgewiseMatrixTP
public import Papers.arxiv_2404_03500.Subdivisions
public import Papers.arxiv_2404_03500.TotalPositivity

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph

/-!
# Total Positivity of Edgewise Subdivision and Geometric Face-Uniform Realization

Formalization under standard Lean axioms of Theorem 2.5 (`\label{thm:edge}`, Mao–Wang `[MW22]`,
and the `TP_2` case of Diaconis–Fulman `[DF09]`, `main.tex` lines 365–376) together with the
genuine geometric `FaceUniformTriangulation` realization of the `r`-th edgewise subdivision
(`1 ≤ r`) from Lili Mu and Volkmar Welker, *Total positivity and two inequalities by Athanasiadis
and Tzanaki* (`arXiv:2404.03500v1`):

1. **Total nonnegativity (`TP` and `TP_2`) of `edgewiseHMatrix`** (`\label{thm:edge}`):
   applying `exists_isTotallyNonnegRect_of_strictMono_subset` to the coarse knot grid `r ℤ` inside
   the fine knot grid `ℤ` and evaluating both sides on discrete truncated binomial splines yields
   `edgewiseHMatrix ℝ r d = Matrix.diagonal (fun _ ↦ (r : ℝ) ^ d) * C.submatrix rowEmb colEmb *
   Matrix.diagonal (fun _ ↦ 1)` for `1 ≤ r`, `1 ≤ d`, proving `(edgewiseHMatrix ℝ r d)` is
   `IsTotallyNonnegRect`, `IsTotallyNonneg`, and `IsTotallyNonnegOfOrder 2` for all `r, d : ℕ`.
2. **Geometric face-uniformity of the `r`-th edgewise subdivision (`1 ≤ r`)**:
   via `TauCeti`'s `AbstractSimplicialComplex.edgewiseSubdivisionRealizationHomeomorph` and
   `faceUniformTriangulationOfBijectivePlacement`, we construct `edgewiseFaceUniformTriangulation`,
   prove `isFaceUniformSubdivisionOf_edgewiseSubdivision` on every finite ordered simplicial
   complex of dimension `< d`, identify `hMatrix (edgewiseFaceUniformTriangulation r d hr) =
   edgewiseHMatrix ℝ r d`, and deduce total positivity (`TP` and `TP_2`) of `H_F`.

## Main declarations

* `Papers.«arxiv-2404.03500».exists_isTotallyNonnegRect_of_strictMono_subset`
* `Papers.«arxiv-2404.03500».edgewiseHMatrix_isTotallyNonnegRect`,
  `Papers.«arxiv-2404.03500».edgewiseHMatrix_isTotallyNonneg`,
  `Papers.«arxiv-2404.03500».edgewiseHMatrix_isTotallyNonnegOfOrder_two`
* `Papers.«arxiv-2404.03500».edgewiseFaceCount`,
  `Papers.«arxiv-2404.03500».edgewiseFaceUniformTriangulation`,
  `Papers.«arxiv-2404.03500».isFaceUniformSubdivisionOf_edgewiseSubdivision`
* `Papers.«arxiv-2404.03500».hMatrix_edgewiseFaceUniformTriangulation`,
  `Papers.«arxiv-2404.03500».isTotallyNonnegRect_hMatrix_edgewiseFaceUniformTriangulation`,
  `Papers.«arxiv-2404.03500».isTotallyNonneg_hMatrix_edgewiseFaceUniformTriangulation`,
  `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_hMatrix_edgewiseFaceUniformTriangulation`

## Source correspondence

* `main.tex` (`arXiv:2404.03500v1`), lines 365–376, Theorem 2.5
  (`\label{thm:edge}`, Mao–Wang `[MW22]` and Diaconis–Fulman `[DF09]`).

-/

public section

open scoped Matrix BigOperators Polynomial

universe u

namespace Papers.arxiv_2404_03500

/-! ### 1. Total nonnegativity of `edgewiseHMatrix` via discrete truncated binomial splines -/

section EdgewiseTotalPositivity

private lemma eq_of_strictMono_image_eq {n : ℕ} {u v : Fin (n + 1) → ℝ} (hu : StrictMono u)
    (hv : StrictMono v) (him : Finset.univ.image u = Finset.univ.image v) : u = v := by
  have hlt_ind : ∀ (k : ℕ) (hk : k < n + 1), u ⟨k, hk⟩ = v ⟨k, hk⟩ := fun k ↦
    Nat.strong_induction_on k fun k ih hk ↦ by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
        (him ▸ Finset.mem_image_of_mem u (Finset.mem_univ (⟨k, hk⟩ : Fin (n + 1))))
      obtain ⟨l, -, hl⟩ := Finset.mem_image.mp
        (him.symm ▸ Finset.mem_image_of_mem v (Finset.mem_univ (⟨k, hk⟩ : Fin (n + 1))))
      have hkj : k ≤ j.val := by
        by_contra hlt
        exact absurd (hj.symm.trans (ih j.val (not_le.mp hlt) j.isLt).symm)
          (hu (Fin.mk_lt_mk.mpr (not_le.mp hlt))).ne.symm
      have hkl : k ≤ l.val := by
        by_contra hlt
        exact absurd (hl.symm.trans (ih l.val (not_le.mp hlt) l.isLt))
          (hv (Fin.mk_lt_mk.mpr (not_le.mp hlt))).ne.symm
      exact le_antisymm (hl ▸ hu.monotone (Fin.mk_le_mk.mpr hkl))
        (hj ▸ hv.monotone (Fin.mk_le_mk.mpr hkj))
  exact funext fun i ↦ hlt_ind i.val i.isLt

/-- Multi-step Boehm knot-insertion transition theorem: whenever `u : Fin (m + 1) → ℝ` and
`v : Fin (n + 1) → ℝ` are strictly increasing with `Set.range u ⊆ Set.range v` and `d ≤ m`,
`d ≤ n`, there exists a rectangularly totally nonnegative transition matrix `C` expressing every
`(d + 1)`-point consecutive divided difference of `u` as a `C`-linear combination of those on
`v`. -/
theorem exists_isTotallyNonnegRect_of_strictMono_subset {m n d : ℕ} (hdm : d ≤ m) (hdn : d ≤ n)
    {u : Fin (m + 1) → ℝ} {v : Fin (n + 1) → ℝ}
    (hu : StrictMono u) (hv : StrictMono v) (hsub : Set.range u ⊆ Set.range v) :
    ∃ C : Matrix (Fin (m - d + 1)) (Fin (n - d + 1)) ℝ,
      C.IsTotallyNonnegRect ∧
      ∀ (f : ℝ → ℝ) (i : Fin (m - d + 1)),
        divDiffList (List.ofFn fun a : Fin (d + 1) ↦ u ⟨i.val + a.val, by omega⟩) f =
          ∑ j : Fin (n - d + 1), C i j *
            divDiffList (List.ofFn fun a : Fin (d + 1) ↦ v ⟨j.val + a.val, by omega⟩) f := by
  classical
  have hle_n : ∀ {k : ℕ} {w : Fin (k + 1) → ℝ}, StrictMono w → Set.range w ⊆ Set.range v →
      k ≤ n := fun {k w} hw hsw ↦ by
    have hsub_im : Finset.univ.image w ⊆ Finset.univ.image v := fun x hx ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb⟩ := hsw ⟨a, rfl⟩; exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩
    have hc := Finset.card_le_card hsub_im
    rw [Finset.card_image_of_injective _ hw.injective,
      Finset.card_image_of_injective _ hv.injective, Finset.card_fin, Finset.card_fin] at hc
    omega
  have hind : ∀ (r m : ℕ) (hdm' : d ≤ m) (hmn' : m ≤ n) (u : Fin (m + 1) → ℝ),
      StrictMono u → Set.range u ⊆ Set.range v →
      (Finset.univ.image v \ Finset.univ.image u).card = r →
      ∃ C : Matrix (Fin (m - d + 1)) (Fin (n - d + 1)) ℝ,
        C.IsTotallyNonnegRect ∧
        ∀ (f : ℝ → ℝ) (i : Fin (m - d + 1)),
          divDiffList (List.ofFn fun a : Fin (d + 1) ↦ u ⟨i.val + a.val, by omega⟩) f =
            ∑ j : Fin (n - d + 1), C i j *
              divDiffList (List.ofFn fun a : Fin (d + 1) ↦ v ⟨j.val + a.val, by omega⟩) f := by
    intro r; induction r with
    | zero =>
      intro m hdm' hmn' u hu' hsub' hcard
      have him_eq : Finset.univ.image u = Finset.univ.image v :=
        Finset.Subset.antisymm (fun x hx ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb⟩ := hsub' ⟨a, rfl⟩; exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
      have hmn_eq : m + 1 = n + 1 := by
        simpa [Finset.card_image_of_injective _ hu'.injective,
          Finset.card_image_of_injective _ hv.injective] using congrArg Finset.card him_eq
      obtain rfl : m = n := Nat.succ.inj hmn_eq
      have huv : u = v := eq_of_strictMono_image_eq hu' hv him_eq; subst huv
      let C : Matrix (Fin (m - d + 1)) (Fin (m - d + 1)) ℝ :=
        Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
      refine ⟨C, isTotallyNonnegRect_of_upperTwoBanded C (fun i j ↦ by
        dsimp [C]; split_ifs <;> norm_num) (fun i j h ↦ by
        dsimp [C] at h; by_cases hij : i.val = j.val
        · exact Or.inl hij.symm
        · rw [ite_eq_right hij] at h; exact absurd rfl h), fun f i ↦ ?_⟩
      rw [Finset.sum_eq_single i]
      · simp [C]
      · intro j _ hj; simp [C, Fin.val_ne_of_ne hj.symm]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    | succ r ih =>
      intro m hdm' hmn' u hu' hsub' hcard
      obtain ⟨t, ht⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.image v \ Finset.univ.image u).card)
      obtain ⟨b, _, htb⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp ht).1
      have htu : t ∉ Set.range u := fun ⟨a, ha⟩ ↦
        (Finset.mem_sdiff.mp ht).2 (ha ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
      obtain ⟨u', C₁, hu'', hu'_range, hC₁, hstep⟩ :=
        exists_step_upperTwoBanded_of_insert hdm' hu' htu
      have hu'_sub : Set.range u' ⊆ Set.range v := by
        rw [hu'_range]; exact Set.insert_subset ⟨b, htb⟩ hsub'
      have him_u' : Finset.univ.image u' = insert t (Finset.univ.image u) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        simpa [Set.mem_range, Set.mem_insert_iff] using Set.ext_iff.mp hu'_range x
      obtain ⟨C₂, hC₂, ih_eq⟩ := ih (m + 1) (by omega) (hle_n hu'' hu'_sub) u' hu'' hu'_sub
        (by rw [him_u', Finset.sdiff_insert, Finset.card_erase_of_mem ht]; omega)
      refine ⟨C₁ * C₂, hC₁.mul hC₂, fun f i ↦ ?_⟩
      rw [hstep f i]; simp_rw [ih_eq f, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp_rw [← mul_assoc]; rw [← Finset.sum_mul, Matrix.mul_apply]
  exact hind (Finset.univ.image v \ Finset.univ.image u).card m hdm (hle_n hu hsub) u hu hsub rfl

private lemma sum_alternating_choose_succ {R : Type*} [CommRing R] (n : ℕ) (φ : ℕ → R) :
    ∑ k ∈ Finset.range (n + 2), (-1 : R) ^ (n + 1 - k) * ((n + 1).choose k : R) * φ k =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * φ (k + 1) -
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * φ k := by
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.succ_sub_succ]
  have hsplit : ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - k) * ((n + 1).choose (k + 1) : R) * φ (k + 1) =
      (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * φ (k + 1)) +
        ∑ k ∈ Finset.range n, (-1 : R) ^ (n - k) * (n.choose (k + 1) : R) * φ (k + 1) := by
    simp_rw [Nat.choose_succ_succ n, Nat.cast_add, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ _ n, Nat.choose_succ_self n, Nat.cast_zero, mul_zero, zero_mul,
      add_zero]
  have hsecond : ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * φ k =
      (∑ k ∈ Finset.range n,
        (-1 : R) ^ (n - (k + 1)) * (n.choose (k + 1) : R) * φ (k + 1)) +
        (-1 : R) ^ n * φ 0 := by
    rw [Finset.sum_range_succ' _ n]
    simp [Nat.choose_zero_right]
  have hneg : ∑ k ∈ Finset.range n, (-1 : R) ^ (n - k) * (n.choose (k + 1) : R) * φ (k + 1) =
      - ∑ k ∈ Finset.range n,
          (-1 : R) ^ (n - (k + 1)) * (n.choose (k + 1) : R) * φ (k + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]
    ring
  rw [hsplit, hsecond, hneg, pow_succ]
  ring

private lemma divDiffList_arithProg (n : ℕ) {h : ℝ} (hh : h ≠ 0) (x₀ : ℝ) (f : ℝ → ℝ) :
    divDiffList (List.ofFn fun a : Fin (n + 1) ↦ x₀ + (a.val : ℝ) * h) f =
      (1 / ((n.factorial : ℝ) * h ^ n)) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * f (x₀ + (k : ℝ) * h) := by
  induction n generalizing x₀ with
  | zero =>
    have hfn : (List.ofFn fun a : Fin 1 ↦ x₀ + (a.val : ℝ) * h) = [x₀] := by
      simp [List.ofFn_succ]
    rw [hfn, divDiffList_singleton]
    simp
  | succ n ih =>
    let z : Fin (n + 2) → ℝ := fun a ↦ x₀ + (a.val : ℝ) * h
    let z₀ : Fin (n + 1) → ℝ := fun a ↦ x₀ + (a.val : ℝ) * h
    let z₁ : Fin (n + 1) → ℝ := fun a ↦ (x₀ + h) + (a.val : ℝ) * h
    let ys : List ℝ := List.ofFn fun a : Fin n ↦ x₀ + ((a.val + 1 : ℕ) : ℝ) * h
    let yLast : ℝ := x₀ + ((n + 1 : ℕ) : ℝ) * h
    have hz_inj : Function.Injective z := fun a b hab ↦ Fin.ext <| Nat.cast_injective (R := ℝ) <|
      mul_right_cancel₀ hh (add_left_cancel hab)
    have hz_nd : (List.ofFn z).Nodup := List.nodup_ofFn.mpr hz_inj
    have hz₀ : List.ofFn z₀ = x₀ :: ys := by
      rw [List.ofFn_succ]
      exact congrArg₂ List.cons (by simp [z₀])
        (List.ofFn_inj.mpr (funext fun a ↦ by simp [z₀]))
    have hz₁ : List.ofFn z₁ = ys ++ [yLast] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      exact congrArg₂ (· ++ [·])
        (List.ofFn_inj.mpr (funext fun a ↦ by dsimp [z₁]; push_cast; ring))
        (by dsimp [z₁, yLast]; push_cast; ring)
    have hz : List.ofFn z = x₀ :: (ys ++ [yLast]) := by
      rw [List.ofFn_succ, ← hz₁]
      exact congrArg₂ List.cons (by simp [z])
        (List.ofFn_inj.mpr (funext fun a ↦ by dsimp [z, z₁]; push_cast; ring))
    have hpz : (List.ofFn z).Perm (x₀ :: yLast :: ys) :=
      hz ▸ List.Perm.cons x₀ (List.perm_append_singleton yLast ys)
    have hp₁ : (yLast :: ys).Perm (List.ofFn z₁) :=
      hz₁ ▸ (List.perm_append_singleton yLast ys).symm
    have hnd₁ : (yLast :: ys).Nodup := (List.nodup_cons.mp (hpz.nodup_iff.mp hz_nd)).2
    change divDiffList (List.ofFn z) f = _
    rw [divDiffList_perm hz_nd hpz f, divDiffList_cons_cons,
      divDiffList_perm hnd₁ hp₁ f, ← hz₀, ih (x₀ + h), ih x₀]
    have hshift : ∀ k : ℕ, (x₀ + h) + (k : ℝ) * h = x₀ + ((k + 1 : ℕ) : ℝ) * h := fun k ↦ by
      push_cast; ring
    simp_rw [hshift]
    rw [← mul_sub, ← sum_alternating_choose_succ n (fun k ↦ f (x₀ + (k : ℝ) * h))]
    generalize ∑ k ∈ Finset.range (n + 2),
      (-1 : ℝ) ^ (n + 1 - k) * ((n + 1).choose k : ℝ) * f (x₀ + (k : ℝ) * h) = S
    have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hhpow : h ^ n ≠ 0 := pow_ne_zero n hh
    have hdiff_y : yLast - x₀ = ((n + 1 : ℕ) : ℝ) * h := by dsimp [yLast]; ring
    rw [hdiff_y, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp

private def discBinom (s : ℤ) (n : ℕ) (m : ℤ) : ℤ :=
  if s ≤ m then ((m - s).toNat.choose n : ℤ) else 0

private lemma discBinom_sub_succ (s : ℤ) (n : ℕ) (m : ℤ) :
    discBinom s (n + 1) (m + 1) - discBinom s (n + 1) m = discBinom s n m := by
  dsimp only [discBinom]
  by_cases hsm : s ≤ m
  · rw [ite_eq_left (by omega : s ≤ m + 1), ite_eq_left hsm, ite_eq_left hsm,
      show (m + 1 - s).toNat = (m - s).toNat + 1 by omega,
      Nat.choose_succ_succ, Nat.cast_add]
    ring
  · rw [ite_eq_right hsm, ite_eq_right hsm, sub_zero]
    by_cases hsm1 : s ≤ m + 1
    · rw [ite_eq_left hsm1, show (m + 1 - s).toNat = 0 by omega, Nat.choose_zero_succ,
        Nat.cast_zero]
    · rw [ite_eq_right hsm1]

private lemma discBinom_zero_sub (s m : ℤ) :
    discBinom s 0 (m + 1) - discBinom s 0 m = if m = s - 1 then 1 else 0 := by
  dsimp only [discBinom]
  by_cases hsm : s ≤ m
  · rw [ite_eq_left (by omega : s ≤ m + 1), ite_eq_left hsm, ite_eq_right (by omega : m ≠ s - 1)]
    simp
  · rw [ite_eq_right hsm, sub_zero]
    by_cases heq : m = s - 1
    · rw [ite_eq_left (by omega : s ≤ m + 1), ite_eq_left heq]; simp
    · rw [ite_eq_right (by omega : ¬ s ≤ m + 1), ite_eq_right heq]

private lemma altSum_int_step (n : ℕ) (g : ℤ → ℤ) (m : ℤ) :
    ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ (n + 1 - k) * ((n + 1).choose k : ℤ) * g (m + k) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (g (m + k + 1) - g (m + k)) := by
  rw [sum_alternating_choose_succ n (fun k ↦ g (m + k)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, mul_sub]

private lemma altSum_discBinom : ∀ (p : ℕ) (s m : ℤ),
    ∑ k ∈ Finset.range (p + 2),
        (-1 : ℤ) ^ (p + 1 - k) * ((p + 1).choose k : ℤ) * discBinom s p (m + k) =
      if m = s - 1 then 1 else 0
  | 0, s, m => by
    rw [altSum_int_step 0 (discBinom s 0) m, Finset.range_one, Finset.sum_singleton]
    simpa using discBinom_zero_sub s m
  | p + 1, s, m => by
    rw [altSum_int_step (p + 1) (discBinom s (p + 1)) m]
    simp_rw [discBinom_sub_succ s p]
    exact altSum_discBinom p s m

private lemma one_sub_X_mul_geomSum : ∀ n : ℕ,
    (1 - (Polynomial.X : Polynomial ℤ)) *
        (∑ t ∈ Finset.range n, (Polynomial.X : Polynomial ℤ) ^ t) =
      1 - (Polynomial.X : Polynomial ℤ) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_X_mul_geomSum n, pow_succ]
    ring

private lemma one_sub_X_pow_pow (t d : ℕ) :
    (1 - (Polynomial.X : Polynomial ℤ) ^ t) ^ d =
      ∑ q ∈ Finset.range (d + 1),
        Polynomial.C ((-1 : ℤ) ^ q * (d.choose q : ℤ)) *
          (Polynomial.X : Polynomial ℤ) ^ (t * q) := by
  rw [show (1 - (Polynomial.X : Polynomial ℤ) ^ t) = -(Polynomial.X ^ t) + 1 by ring,
    (Commute.all (-(Polynomial.X : Polynomial ℤ) ^ t) 1).add_pow d]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [one_pow, mul_one, show -((Polynomial.X : Polynomial ℤ) ^ t) = (-1) * Polynomial.X ^ t by ring,
    mul_pow, ← pow_mul, map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast]
  ring

private lemma coeff_one_sub_X_pow_pow_mul (P : Polynomial ℤ) (t d M : ℕ) :
    ((1 - (Polynomial.X : Polynomial ℤ) ^ t) ^ d * P).coeff M =
      ∑ q ∈ Finset.range (d + 1),
        if t * q ≤ M then (-1 : ℤ) ^ q * (d.choose q : ℤ) * P.coeff (M - t * q) else 0 := by
  rw [one_sub_X_pow_pow, Finset.sum_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ (t * q)) P,
    Polynomial.coeff_mul_X_pow', mul_ite, mul_zero]

private lemma coeff_geomSum_int_pow {N d u : ℕ} (hd : 1 ≤ d) (hu : u < N) :
    ((∑ k ∈ Finset.range N, (Polynomial.X : Polynomial ℤ) ^ k) ^ d).coeff u =
      ((u + d - 1).choose (d - 1) : ℤ) := by
  have hmap : Polynomial.map (Nat.castRingHom ℤ)
      ((∑ k ∈ Finset.range N, (Polynomial.X : Polynomial ℕ) ^ k) ^ d) =
      (∑ k ∈ Finset.range N, (Polynomial.X : Polynomial ℤ) ^ k) ^ d := by
    simp [Polynomial.map_pow, Polynomial.map_sum]
  rw [← hmap, Polynomial.coeff_map, coeff_sum_range_X_pow_pow hd hu]
  rfl

private lemma sum_signed_choose_eq_coeff_geomSum_pow {r d M : ℕ} (hd : 1 ≤ d) :
    ∑ q ∈ Finset.range (d + 1),
        (if r * q ≤ M then
          (-1 : ℤ) ^ q * (d.choose q : ℤ) * ((M - r * q + (d - 1)).choose (d - 1) : ℤ)
        else 0) =
      (((∑ a ∈ Finset.range r, (Polynomial.X : Polynomial ℕ) ^ a) ^ d).coeff M : ℤ) := by
  let A : Polynomial ℤ := ∑ a ∈ Finset.range r, (Polynomial.X : Polynomial ℤ) ^ a
  let B : Polynomial ℤ := ∑ u ∈ Finset.range (M + 1), (Polynomial.X : Polynomial ℤ) ^ u
  have hpoly : (1 - (Polynomial.X : Polynomial ℤ) ^ r) ^ d * B ^ d =
      (1 - (Polynomial.X : Polynomial ℤ) ^ (M + 1)) ^ d * A ^ d := by
    rw [← one_sub_X_mul_geomSum r, ← one_sub_X_mul_geomSum (M + 1), mul_pow, mul_pow]
    ring
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff M) hpoly
  rw [coeff_one_sub_X_pow_pow_mul (B ^ d) r d M,
    coeff_one_sub_X_pow_pow_mul (A ^ d) (M + 1) d M] at hcoeff
  have hrhs : (∑ q ∈ Finset.range (d + 1),
        if (M + 1) * q ≤ M then
          (-1 : ℤ) ^ q * (d.choose q : ℤ) * (A ^ d).coeff (M - (M + 1) * q)
        else 0) =
      (((∑ a ∈ Finset.range r, (Polynomial.X : Polynomial ℕ) ^ a) ^ d).coeff M : ℤ) := by
    rw [Finset.sum_eq_single 0
      (fun q _ hq0 ↦ ite_eq_right (by
        have hpos : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have := Nat.mul_le_mul_left (M + 1) hpos; omega))
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h)]
    simp only [mul_zero, Nat.zero_le, ↓reduceIte, pow_zero, Nat.choose_zero_right, Nat.cast_one,
      one_mul, Nat.sub_zero]
    have hmap : Polynomial.map (Nat.castRingHom ℤ)
        ((∑ a ∈ Finset.range r, (Polynomial.X : Polynomial ℕ) ^ a) ^ d) = A ^ d := by
      simp [A, Polynomial.map_pow, Polynomial.map_sum]
    rw [← hmap, Polynomial.coeff_map]; rfl
  rw [hrhs] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hrq : r * q ≤ M
  · rw [ite_eq_left hrq, ite_eq_left hrq, coeff_geomSum_int_pow hd (by omega : M - r * q < M + 1),
      show M - r * q + (d - 1) = M - r * q + d - 1 by omega]
  · rw [ite_eq_right hrq, ite_eq_right hrq]

private lemma discBinom_coarse_grid_eq {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (i j : Fin (d + 1)) {q : ℕ} (hq : q ≤ d) :
    discBinom (((r - 1) * d + j.val : ℕ) + 1) (d - 1) ((r * (i.val + (d - q)) : ℕ) : ℤ) =
      if j.val + r * q ≤ r * i.val then
        ((r * i.val - j.val - r * q + (d - 1)).choose (d - 1) : ℤ)
      else 0 := by
  dsimp only [discBinom]
  let s : ℤ := (((r - 1) * d + j.val : ℕ) + 1 : ℤ)
  let m : ℤ := ((r * (i.val + (d - q)) : ℕ) : ℤ)
  have hdiff : m - s = (r : ℤ) * i.val - j.val - (r : ℤ) * q + ((d - 1 : ℕ) : ℤ) := by
    dsimp only [s, m]
    push_cast [Nat.cast_sub hr, Nat.cast_sub hq, Nat.cast_sub hd]
    ring
  by_cases hle : j.val + r * q ≤ r * i.val
  · have hms_nat : m - s = ((r * i.val - j.val - r * q + (d - 1) : ℕ) : ℤ) := by
      rw [hdiff]; omega
    rw [ite_eq_left (by omega : s ≤ m), ite_eq_left hle, hms_nat, Int.toNat_natCast]
  · rw [ite_eq_right hle]
    by_cases hsm : s ≤ m
    · rw [ite_eq_left hsm, Nat.choose_eq_zero_of_lt (by omega : (m - s).toNat < d - 1),
        Nat.cast_zero]
    · rw [ite_eq_right hsm]

private lemma coarse_altSum_eq_edgewiseHMatrix {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (i j : Fin (d + 1)) :
    ∑ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) *
          discBinom (((r - 1) * d + j.val : ℕ) + 1) (d - 1) ((r * (i.val + k) : ℕ) : ℤ) =
      edgewiseHMatrix ℤ r d i j := by
  rw [← Finset.sum_range_reflect (fun k ↦ (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) *
    discBinom (((r - 1) * d + j.val : ℕ) + 1) (d - 1) ((r * (i.val + k) : ℕ) : ℤ)) (d + 1)]
  have hterm : ∀ q ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ (d - (d + 1 - 1 - q)) * (d.choose (d + 1 - 1 - q) : ℤ) *
        discBinom (((r - 1) * d + j.val : ℕ) + 1) (d - 1)
          ((r * (i.val + (d + 1 - 1 - q)) : ℕ) : ℤ) =
      if j.val + r * q ≤ r * i.val then
        (-1 : ℤ) ^ q * (d.choose q : ℤ) *
          ((r * i.val - j.val - r * q + (d - 1)).choose (d - 1) : ℤ)
      else 0 := fun q hq ↦ by
    have hqd : q ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [Nat.add_sub_cancel, show d - (d - q) = q by omega, Nat.choose_symm hqd,
      discBinom_coarse_grid_eq hr hd i j hqd, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl hterm, edgewiseHMatrix_apply]
  by_cases hij : j.val ≤ r * i.val
  · rw [ite_eq_left hij,
      ← sum_signed_choose_eq_coeff_geomSum_pow (r := r) (M := r * i.val - j.val) hd]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hiff : j.val + r * q ≤ r * i.val ↔ r * q ≤ r * i.val - j.val := by omega
    by_cases hrq : r * q ≤ r * i.val - j.val
    · rw [ite_eq_left (hiff.mpr hrq), ite_eq_left hrq]
    · rw [ite_eq_right (fun h ↦ hrq (hiff.mp h)), ite_eq_right hrq]
  · rw [ite_eq_right hij]
    exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right (by omega)

/-- Rectangular total nonnegativity of the `(d + 1) × (d + 1)` edgewise `h`-vector transformation
matrix `edgewiseHMatrix ℝ r d` for all `r, d : ℕ`. -/
theorem edgewiseHMatrix_isTotallyNonnegRect (r d : ℕ) :
    (edgewiseHMatrix ℝ r d).IsTotallyNonnegRect := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [edgewiseHMatrix_zero_dim]
    exact isTotallyNonnegRect_of_upperTwoBanded 1
      (fun i j ↦ by fin_cases i; fin_cases j; norm_num)
      (fun i j _ ↦ by fin_cases i; fin_cases j; exact Or.inl rfl)
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hzero : edgewiseHMatrix ℝ 0 d = 0 := by
        ext i j; simp [edgewiseHMatrix_apply, zero_pow (Nat.ne_of_gt hd)]
      rw [hzero]
      exact isTotallyNonnegRect_of_upperTwoBanded 0 (fun _ _ ↦ le_rfl)
        (fun _ _ h ↦ False.elim (h rfl))
    · let u : Fin (2 * d + 1) → ℝ := fun a ↦ (r : ℝ) * (a.val : ℝ)
      let v : Fin (2 * r * d + 1) → ℝ := fun b ↦ (b.val : ℝ)
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have hu : StrictMono u := fun a b hab ↦
        mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) hr_pos
      have hv : StrictMono v := fun a b hab ↦ Nat.cast_lt.mpr hab
      have hsub : Set.range u ⊆ Set.range v := by
        rintro _ ⟨a, rfl⟩
        exact ⟨⟨r * a.val, by nlinarith [a.isLt]⟩, by simp [u, v]⟩
      have hdn : d ≤ 2 * r * d := by nlinarith
      obtain ⟨C, hC, htrans⟩ := exists_isTotallyNonnegRect_of_strictMono_subset
        (by omega : d ≤ 2 * d) hdn hu hv hsub
      let rowEmb : Fin (d + 1) → Fin (2 * d - d + 1) := fun i ↦ ⟨i.val, by omega⟩
      let colEmb : Fin (d + 1) → Fin (2 * r * d - d + 1) :=
        fun j ↦ ⟨(r - 1) * d + j.val, by
          have hj := j.isLt
          have h1 : (r - 1) * d + d = r * d := by
            obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
            simp [Nat.add_one_mul]
          have h2 : 2 * r * d = r * d + r * d := by rw [Nat.mul_assoc, Nat.two_mul]
          have h3 : d ≤ r * d := Nat.le_mul_of_pos_left d hr
          omega⟩
      have hrowEmb : StrictMono rowEmb := fun i₁ i₂ h ↦ h
      have hcolEmb : StrictMono colEmb := fun j₁ j₂ h ↦ by
        change (r - 1) * d + j₁.val < (r - 1) * d + j₂.val
        exact Nat.add_lt_add_left h _
      have hentry : ∀ i j : Fin (d + 1),
          edgewiseHMatrix ℝ r d i j = (r : ℝ) ^ d * C (rowEmb i) (colEmb j) := fun i j ↦ by
        let s : ℤ := (((r - 1) * d + j.val : ℕ) + 1 : ℤ)
        let fj : ℝ → ℝ := fun x ↦ (discBinom s (d - 1) ⌊x⌋ : ℝ)
        have heq := htrans fj (rowEmb i)
        have hu_list : (List.ofFn fun a : Fin (d + 1) ↦ u ⟨(rowEmb i).val + a.val, by omega⟩) =
            List.ofFn fun a : Fin (d + 1) ↦ ((r * i.val : ℕ) : ℝ) + (a.val : ℝ) * (r : ℝ) :=
          List.ofFn_inj.mpr (funext fun a ↦ by dsimp [u, rowEmb]; push_cast; ring)
        have hv_list : ∀ l : Fin (2 * r * d - d + 1),
            (List.ofFn fun a : Fin (d + 1) ↦ v ⟨l.val + a.val, by
              have hl := l.isLt; have ha := a.isLt; omega⟩) =
              List.ofFn fun a : Fin (d + 1) ↦ (l.val : ℝ) + (a.val : ℝ) * 1 := fun l ↦
          List.ofFn_inj.mpr (funext fun a ↦ by dsimp [v]; push_cast; ring)
        rw [hu_list, divDiffList_arithProg d hr_pos.ne' ((r * i.val : ℕ) : ℝ) fj] at heq
        have hfine_term : ∀ l : Fin (2 * r * d - d + 1),
            divDiffList (List.ofFn fun a : Fin (d + 1) ↦ v ⟨l.val + a.val, by
              have hl := l.isLt; have ha := a.isLt; omega⟩) fj =
              if l = colEmb j then 1 / (d.factorial : ℝ) else 0 := fun l ↦ by
          rw [hv_list l, divDiffList_arithProg d one_ne_zero (l.val : ℝ) fj, one_pow, mul_one]
          have harg : ∀ k : ℕ, fj ((l.val : ℝ) + (k : ℝ) * 1) =
              (discBinom s (d - 1) ((l.val : ℤ) + k) : ℝ) := fun k ↦ by
            dsimp only [fj]
            rw [show (l.val : ℝ) + (k : ℝ) * 1 = (((l.val : ℤ) + k : ℤ) : ℝ) by push_cast; ring,
              Int.floor_intCast]
          simp_rw [harg]
          obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
          have halt := congrArg (Int.cast : ℤ → ℝ) (altSum_discBinom d' s (l.val : ℤ))
          simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
            Int.cast_one, Int.cast_natCast] at halt
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
          rw [halt]
          have hl_iff : (l.val : ℤ) = s - 1 ↔ l = colEmb j := by
            rw [Fin.ext_iff]
            dsimp only [s, colEmb]
            omega
          by_cases hlc : l = colEmb j
          · rw [ite_eq_left (hl_iff.mpr hlc), ite_eq_left hlc, Int.cast_one, mul_one]
          · rw [ite_eq_right (fun h ↦ hlc (hl_iff.mp h)), ite_eq_right hlc, Int.cast_zero,
              mul_zero]
        have hrhs_sum : (∑ l : Fin (2 * r * d - d + 1), C (rowEmb i) l *
            divDiffList (List.ofFn fun a : Fin (d + 1) ↦ v ⟨l.val + a.val, by
              have hl := l.isLt; have ha := a.isLt; omega⟩) fj) =
            C (rowEmb i) (colEmb j) * (1 / (d.factorial : ℝ)) := by
          rw [Finset.sum_congr rfl fun l _ ↦ by rw [hfine_term l],
            Finset.sum_eq_single (colEmb j)
              (fun l _ hl ↦ by rw [ite_eq_right hl, mul_zero])
              (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
        rw [hrhs_sum] at heq
        have hcoarse_sum : ∑ k ∈ Finset.range (d + 1),
              (-1 : ℝ) ^ (d - k) * (d.choose k : ℝ) *
                fj (((r * i.val : ℕ) : ℝ) + (k : ℝ) * (r : ℝ)) =
            edgewiseHMatrix ℝ r d i j := by
          have harg : ∀ k : ℕ, fj (((r * i.val : ℕ) : ℝ) + (k : ℝ) * (r : ℝ)) =
              (discBinom s (d - 1) ((r * (i.val + k) : ℕ) : ℤ) : ℝ) := fun k ↦ by
            dsimp only [fj]
            rw [show ((r * i.val : ℕ) : ℝ) + (k : ℝ) * (r : ℝ) =
                (((r * (i.val + k) : ℕ) : ℤ) : ℝ) by push_cast; ring,
              Int.floor_intCast]
          simp_rw [harg]
          have hc := congrArg (Int.cast : ℤ → ℝ) (coarse_altSum_eq_edgewiseHMatrix hr hd i j)
          simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            Int.cast_natCast] at hc
          refine hc.trans ?_
          rw [← edgewiseHMatrix_natCast_eq ℤ, ← edgewiseHMatrix_natCast_eq ℝ, Int.cast_natCast]
        rw [hcoarse_sum] at heq
        have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        have hrpow0 : (r : ℝ) ^ d ≠ 0 := pow_ne_zero d hr_pos.ne'
        have hlin : ((d.factorial : ℝ) * (r : ℝ) ^ d) *
            ((1 / ((d.factorial : ℝ) * (r : ℝ) ^ d)) * edgewiseHMatrix ℝ r d i j) =
            ((d.factorial : ℝ) * (r : ℝ) ^ d) *
              (C (rowEmb i) (colEmb j) * (1 / (d.factorial : ℝ))) :=
          congrArg (((d.factorial : ℝ) * (r : ℝ) ^ d) * ·) heq
        rw [← mul_assoc, mul_one_div_cancel (mul_ne_zero hfac0 hrpow0), one_mul] at hlin
        rw [hlin]
        field_simp
      have hmat : edgewiseHMatrix ℝ r d =
          Matrix.diagonal (fun _ : Fin (d + 1) ↦ (r : ℝ) ^ d) *
            C.submatrix rowEmb colEmb *
            Matrix.diagonal (fun _ : Fin (d + 1) ↦ (1 : ℝ)) := by
        ext i j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, mul_one, hentry]
      rw [hmat, Matrix.isTotallyNonnegRect_diagonal_mul_mul_diagonal_iff _
        (fun _ ↦ pow_pos hr_pos d) (fun _ ↦ zero_lt_one)]
      exact hC.submatrix hrowEmb hcolEmb

/-- Square total nonnegativity (`TP`) of the `(d + 1) × (d + 1)` edgewise `h`-vector
transformation matrix `edgewiseHMatrix ℝ r d` for all `r, d : ℕ`. -/
theorem edgewiseHMatrix_isTotallyNonneg (r d : ℕ) :
    (edgewiseHMatrix ℝ r d).IsTotallyNonneg :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mp (edgewiseHMatrix_isTotallyNonnegRect r d)

/-- Order-`2` total nonnegativity (`TP_2`) of `edgewiseHMatrix ℝ r d` for all `r, d : ℕ`. -/
theorem edgewiseHMatrix_isTotallyNonnegOfOrder_two (r d : ℕ) :
    (edgewiseHMatrix ℝ r d).IsTotallyNonnegOfOrder 2 :=
  (edgewiseHMatrix_isTotallyNonnegRect r d).ofOrder 2

end EdgewiseTotalPositivity

/-! ### 2. Geometric face-uniform realization of the `r`-th edgewise subdivision -/

section EdgewiseFaceUniform

/-- Closed `i`-dimensional face count of the `r`-th edgewise subdivision of a `j`-simplex
(`j + 1` ordered vertices). -/
noncomputable def edgewiseFaceCount (r i j : ℕ) : ℕ :=
  (((⊤ : AbstractSimplicialComplex (Fin (j + 1))).edgewiseSubdivision
      r).toPreAbstractSimplicialComplex).faceCount i

/-- Definitional expansion of `edgewiseFaceCount`. -/
theorem edgewiseFaceCount_def (r i j : ℕ) :
    edgewiseFaceCount r i j =
      (((⊤ : AbstractSimplicialComplex (Fin (j + 1))).edgewiseSubdivision
          r).toPreAbstractSimplicialComplex).faceCount i := by rfl

private lemma ncard_edgewiseSubdivision_support_subset {ι : Type u} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {r : ℕ} (hr : 1 ≤ r)
    {σ : Finset ι} (hσ : σ ∈ K) (i : ℕ) :
    Set.ncard {ρ : Finset (K.EdgewiseVertex r) |
        ρ ∈ K.edgewiseSubdivision r ∧
          (∀ w ∈ ρ, (TauCeti.edgewisePoint w.1).support ⊆ σ) ∧
          ρ.card = i + 1} =
      edgewiseFaceCount r i (σ.card - 1) := by
  classical
  have hσ_ne : σ.Nonempty := K.isRelLowerSet_faces.prop_of_mem hσ
  have hσ_pos : 1 ≤ σ.card := Finset.card_pos.mpr hσ_ne
  let j := σ.card - 1
  have hj_card : σ.card = j + 1 := by omega
  let e : Fin (j + 1) ≃o ↥σ := σ.orderIsoOfFin hj_card
  let T : PreAbstractSimplicialComplex (Fin (j + 1)) :=
    (⊤ : AbstractSimplicialComplex (Fin (j + 1))).toPreAbstractSimplicialComplex
  let φ : T.EdgewiseVertex r → K.EdgewiseVertex r := fun u₀ ↦
    ⟨fun l ↦ (e (u₀.1 l)).1, fun _ _ hl ↦ e.monotone (u₀.2.1 hl), by
      have himg_sub : Finset.univ.image (fun l : Fin r ↦ (e (u₀.1 l)).1) ⊆ σ :=
        Finset.image_subset_iff.mpr fun l _ ↦ (e (u₀.1 l)).2
      have himg_ne : (Finset.univ.image (fun l : Fin r ↦ (e (u₀.1 l)).1)).Nonempty :=
        ⟨(e (u₀.1 ⟨0, hr⟩)).1, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hr⟩ : Fin r))⟩
      exact (K.isRelLowerSet_faces hσ).2 himg_sub himg_ne⟩
  have hφ_inj : Function.Injective φ := fun u₀ w₀ h ↦ Subtype.ext <| funext fun l ↦
    e.injective <| Subtype.ext <| congrFun (congrArg Subtype.val h) l
  have hφ_le : ∀ u₀ w₀ : T.EdgewiseVertex r, φ u₀ ≤ φ w₀ ↔ u₀ ≤ w₀ := fun u₀ w₀ ↦
    ⟨fun h l ↦ e.le_iff_le.mp (h l), fun h l ↦ e.le_iff_le.mpr (h l)⟩
  let ψ (w : K.EdgewiseVertex r) (hw : ∀ l, w.1 l ∈ σ) : T.EdgewiseVertex r :=
    ⟨fun l ↦ e.symm ⟨w.1 l, hw l⟩, fun _ _ hl ↦ e.symm.monotone (w.2.1 hl),
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr
        (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
          ⟨e.symm ⟨w.1 ⟨0, hr⟩, hw ⟨0, hr⟩⟩,
            Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hr⟩ : Fin r))⟩)⟩
  have hφψ : ∀ (w : K.EdgewiseVertex r) (hw : ∀ l, w.1 l ∈ σ), φ (ψ w hw) = w :=
    fun w hw ↦ Subtype.ext <| funext fun l ↦ congrArg Subtype.val (e.apply_symm_apply ⟨w.1 l, hw l⟩)
  have hset : {ρ : Finset (K.EdgewiseVertex r) |
        ρ ∈ K.edgewiseSubdivision r ∧
          (∀ w ∈ ρ, (TauCeti.edgewisePoint w.1).support ⊆ σ) ∧
          ρ.card = i + 1} =
      (fun ρ₀ : Finset (T.EdgewiseVertex r) ↦ ρ₀.image φ) ''
        {ρ₀ : Finset (T.EdgewiseVertex r) |
          ρ₀ ∈ T.edgewiseSubdivision r ∧ ρ₀.card = i + 1} := by
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨hρ, hsupp, hcard⟩ ↦ ?_, fun ⟨ρ₀, ⟨hρ₀, hcard₀⟩, hρ_eq⟩ ↦ ?_⟩
    · have hwσ : ∀ w ∈ ρ, ∀ l : Fin r, w.1 l ∈ σ := fun w hw l ↦ by
        have hs := hsupp w hw
        rw [TauCeti.support_edgewisePoint] at hs
        exact hs (Finset.mem_image_of_mem _ (Finset.mem_univ l))
      let ρ₀ : Finset (T.EdgewiseVertex r) := ρ.attach.image fun w ↦ ψ w.1 (hwσ w.1 w.2)
      have himg : ρ₀.image φ = ρ := by
        dsimp only [ρ₀]
        rw [Finset.image_image]
        conv_rhs => rw [← Finset.attach_image_val (s := ρ)]
        exact Finset.image_congr fun w _ ↦ hφψ w.1 (hwσ w.1 w.2)
      have hc₀ : ρ₀.card = i + 1 := by
        rwa [← Finset.card_image_of_injective ρ₀ hφ_inj, himg]
      obtain ⟨_, _, hch, hint⟩ := PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mp hρ
      have hne₀ : ρ₀.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨ρ₀, ⟨PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mpr ⟨hne₀, ?_, ?_, ?_⟩,
        hc₀⟩, himg⟩
      · obtain ⟨u₀, hu₀⟩ := hne₀
        exact AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr
          (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr ⟨u₀.1 ⟨0, hr⟩,
            Finset.mem_biUnion.mpr ⟨u₀, hu₀,
              Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hr⟩ : Fin r))⟩⟩)
      · intro u₀ hu₀ w₀ hw₀ hne
        have hu_mem : φ u₀ ∈ ρ := himg ▸ Finset.mem_image_of_mem φ hu₀
        have hw_mem : φ w₀ ∈ ρ := himg ▸ Finset.mem_image_of_mem φ hw₀
        exact (hch hu_mem hw_mem (hφ_inj.ne hne)).imp (hφ_le u₀ w₀).mp (hφ_le w₀ u₀).mp
      · intro u₀ hu₀ w₀ hw₀ l₁ l₂ hl
        have hu_mem : φ u₀ ∈ ρ := himg ▸ Finset.mem_image_of_mem φ hu₀
        have hw_mem : φ w₀ ∈ ρ := himg ▸ Finset.mem_image_of_mem φ hw₀
        exact e.le_iff_le.mp (hint (φ u₀) hu_mem (φ w₀) hw_mem l₁ l₂ hl)
    · subst hρ_eq
      obtain ⟨hne₀, _, hch₀, hint₀⟩ :=
        PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mp hρ₀
      refine ⟨PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mpr ⟨hne₀.image φ, ?_, ?_,
        ?_⟩, fun w hw ↦ ?_, by rw [Finset.card_image_of_injective _ hφ_inj, hcard₀]⟩
      · obtain ⟨u₀, hu₀⟩ := hne₀
        have hbi_sub : (ρ₀.image φ).biUnion (fun w ↦ Finset.univ.image w.1) ⊆ σ := by
          refine Finset.biUnion_subset.mpr fun w hw ↦ ?_
          obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.image_subset_iff.mpr fun l _ ↦ (e (v₀.1 l)).2
        have hbi_ne : ((ρ₀.image φ).biUnion (fun w ↦ Finset.univ.image w.1)).Nonempty :=
          ⟨(φ u₀).1 ⟨0, hr⟩, Finset.mem_biUnion.mpr ⟨φ u₀, Finset.mem_image_of_mem φ hu₀,
            Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hr⟩ : Fin r))⟩⟩
        exact (K.isRelLowerSet_faces hσ).2 hbi_sub hbi_ne
      · intro w₁ hw₁ w₂ hw₂ hne
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw₁
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hw₂
        exact (hch₀ hu₁ hu₂ (fun h ↦ hne (congrArg φ h))).imp
          (hφ_le u₁ u₂).mpr (hφ_le u₂ u₁).mpr
      · intro w₁ hw₁ w₂ hw₂ l₁ l₂ hl
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw₁
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hw₂
        exact e.le_iff_le.mpr (hint₀ u₁ hu₁ u₂ hu₂ l₁ l₂ hl)
      · obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hw
        rw [TauCeti.support_edgewisePoint]
        exact Finset.image_subset_iff.mpr fun l _ ↦ (e (u₀.1 l)).2
  rw [hset, Set.ncard_image_of_injective _ (Finset.image_injective hφ_inj), edgewiseFaceCount_def,
    PreAbstractSimplicialComplex.faceCount_def]
  rfl

private lemma edgewisePlacement_bijective {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {r : ℕ} (hr : 1 ≤ r) :
    (∀ (w : K.EdgewiseVertex r) (c : ι), 0 ≤ TauCeti.edgewisePoint w.1 c) ∧
      Function.Injective
        (fun x : AbstractSimplicialComplex.Realization (K.edgewiseSubdivision r) ↦
          Finsupp.linearCombination ℝ (fun w : K.EdgewiseVertex r ↦ TauCeti.edgewisePoint w.1)
            x.1) ∧
      Set.range
          (fun x : AbstractSimplicialComplex.Realization (K.edgewiseSubdivision r) ↦
            Finsupp.linearCombination ℝ (fun w : K.EdgewiseVertex r ↦ TauCeti.edgewisePoint w.1)
              x.1) =
        (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space := by
  classical
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  let homeo := AbstractSimplicialComplex.edgewiseSubdivisionRealizationHomeomorph K hr0
  have hval : ∀ x : AbstractSimplicialComplex.Realization (K.edgewiseSubdivision r),
      Finsupp.linearCombination ℝ (fun w : K.EdgewiseVertex r ↦ TauCeti.edgewisePoint w.1) x.1 =
        (homeo x : ι →₀ ℝ) := fun x ↦ by
    simp [homeo]
  refine ⟨fun w c ↦ by rw [TauCeti.edgewisePoint_apply]; positivity,
    fun x₁ x₂ h ↦ homeo.injective (Subtype.ext (by rwa [← hval, ← hval])), ?_⟩
  ext y
  simp only [Set.mem_range, hval]
  constructor
  · rintro ⟨x, rfl⟩
    exact TauCeti.mem_standardGeometricComplex_space_iff.mp (homeo x).2 |>
      Geometry.SimplicialComplex.mem_space_onFinsupp_iff.mpr
  · intro hy
    have hy' : y ∈ (AbstractSimplicialComplex.standardGeometricComplex K).space :=
      TauCeti.mem_standardGeometricComplex_space_iff.mpr
        (Geometry.SimplicialComplex.mem_space_onFinsupp_iff.mp hy)
    obtain ⟨x, hx⟩ := homeo.surjective ⟨y, hy'⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- Genuine geometric `FaceUniformTriangulation` in dimension `d - 1` induced by the `r`-th
edgewise subdivision (`1 ≤ r`). -/
noncomputable def edgewiseFaceUniformTriangulation (r d : ℕ) (hr : 1 ≤ r) :
    FaceUniformTriangulation d :=
  let K₀ := (⊤ : AbstractSimplicialComplex (Fin d))
  have hpl := edgewisePlacement_bijective K₀ hr
  faceUniformTriangulationOfBijectivePlacement d (edgewiseFaceCount r)
    (K₀.edgewiseSubdivision r) (fun w ↦ TauCeti.edgewisePoint w.1)
    (edgewiseSubdivision_faces_finite (Set.toFinite _) r)
    hpl.1 hpl.2.1
    (hpl.2.2.trans (by
      ext y
      simp only [Geometry.SimplicialComplex.mem_space_onFinsupp_iff,
        PreAbstractSimplicialComplex.mem_simplex, Finset.subset_univ, and_true, K₀,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_top_iff]))
    (fun s hs i ↦ ncard_edgewiseSubdivision_support_subset hr
      (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr
        (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hs)) i)

/-- The closed face-count array of `edgewiseFaceUniformTriangulation r d hr` is
`edgewiseFaceCount r`. -/
@[simp, grind =]
theorem f_edgewiseFaceUniformTriangulation (r d : ℕ) (hr : 1 ≤ r) :
    (edgewiseFaceUniformTriangulation r d hr).f = edgewiseFaceCount r := by
  rw [edgewiseFaceUniformTriangulation, f_faceUniformTriangulationOfBijectivePlacement]

/-- For every finite abstract simplicial complex `K` on a linearly ordered vertex type with faces
of cardinality at most `d` and `1 ≤ r`, `K.edgewiseSubdivision r` is a genuine geometric
face-uniform subdivision of `K` governed by `edgewiseFaceUniformTriangulation r d hr`. -/
theorem isFaceUniformSubdivisionOf_edgewiseSubdivision {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {r d : ℕ} (hr : 1 ≤ r)
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    IsFaceUniformSubdivisionOf (edgewiseFaceUniformTriangulation r d hr)
      K.toPreAbstractSimplicialComplex
      (K.edgewiseSubdivision r).toPreAbstractSimplicialComplex := by
  classical
  obtain ⟨hp_nn, hinj, hrange⟩ := edgewisePlacement_bijective K hr
  refine isFaceUniformSubdivisionOf_of_bijectivePlacement
    (edgewiseFaceUniformTriangulation r d hr) K.toPreAbstractSimplicialComplex
    (K.edgewiseSubdivision r) (fun w ↦ TauCeti.edgewisePoint w.1)
    hK (edgewiseSubdivision_faces_finite hK r) hd hp_nn hinj hrange fun σ hσ i ↦ ?_
  rw [f_edgewiseFaceUniformTriangulation]
  exact ncard_edgewiseSubdivision_support_subset hr hσ i

private lemma hPolynomial_top_fin {k d : ℕ} (hk : k ≤ d) :
    ((⊤ : AbstractSimplicialComplex (Fin k)).toPreAbstractSimplicialComplex).hPolynomial d =
      (1 - Polynomial.X) ^ (d - k) := by
  classical
  let K := (⊤ : AbstractSimplicialComplex (Fin k)).toPreAbstractSimplicialComplex
  have hA : ∀ ω : Finset (Fin k), ω ∈ (Finset.univ : Finset (Fin k)).powerset ↔
      ω = ∅ ∨ ω ∈ K := fun ω ↦ by
    simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, K]
    exact Finset.eq_empty_or_nonempty ω
  have hbound : ∀ σ ∈ K, σ.card ≤ d := fun σ _ ↦ (Finset.card_le_univ σ).trans (by simp [hk])
  rw [PreAbstractSimplicialComplex.hPolynomial_eq_sum_augFaces hA hbound,
    Finset.sum_powerset_apply_card (fun a ↦ Polynomial.X ^ a * (1 - Polynomial.X) ^ (d - a)),
    Finset.card_univ, Fintype.card_fin]
  have hterm : ∀ a ∈ Finset.range (k + 1),
      k.choose a • ((Polynomial.X : Polynomial ℤ) ^ a * (1 - Polynomial.X) ^ (d - a)) =
        (Polynomial.X ^ a * (1 - Polynomial.X) ^ (k - a) * (k.choose a : Polynomial ℤ)) *
          (1 - Polynomial.X) ^ (d - k) := fun a ha ↦ by
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [nsmul_eq_mul, show d - a = (k - a) + (d - k) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    ← (Commute.all (Polynomial.X : Polynomial ℤ) (1 - Polynomial.X)).add_pow k]
  simp

private lemma hVec_top_fin_apply {m d : ℕ} (hm : m ≤ d) (j : Fin (d + 1)) :
    hVec ((⊤ : AbstractSimplicialComplex (Fin (d - m))).toPreAbstractSimplicialComplex) d j =
      if j.val ≤ m then (-1 : ℝ) ^ j.val * (m.choose j.val : ℝ) else 0 := by
  rw [hVec_apply, PreAbstractSimplicialComplex.hNumber_def, hPolynomial_top_fin (Nat.sub_le d m),
    show d - (d - m) = m by omega]
  have hpow : (1 - (Polynomial.X : Polynomial ℤ)) ^ m =
      (1 - (Polynomial.X : Polynomial ℤ) ^ 1) ^ m := by rw [pow_one]
  rw [hpow, one_sub_X_pow_pow 1 m, Polynomial.finsetSum_coeff]
  simp_rw [one_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hjm : j.val ≤ m
  · rw [ite_eq_left hjm, Finset.sum_eq_single j.val
      (fun q _ hqj ↦ ite_eq_right (Ne.symm hqj))
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)) h),
      ite_eq_left rfl]
    push_cast; rfl
  · rw [ite_eq_right hjm, Finset.sum_eq_zero fun q hq ↦
      ite_eq_right (by have := Finset.mem_range.mp hq; omega), Int.cast_zero]

/-- The `h`-vector transformation matrix `hMatrix (edgewiseFaceUniformTriangulation r d hr)`
associated to the `r`-th edgewise subdivision (`1 ≤ r`) coincides with `edgewiseHMatrix ℝ r d`. -/
theorem hMatrix_edgewiseFaceUniformTriangulation {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    hMatrix (edgewiseFaceUniformTriangulation r d hr) = edgewiseHMatrix ℝ r d := by
  let D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    hMatrix (edgewiseFaceUniformTriangulation r d hr) - edgewiseHMatrix ℝ r d
  have hvanish_sum : ∀ (m : ℕ) (hm : m ≤ d) (i : Fin (d + 1)),
      ∑ j : Fin (d + 1),
        D i j * (if j.val ≤ m then (-1 : ℝ) ^ j.val * (m.choose j.val : ℝ) else 0) = 0 := by
    intro m hm i
    let K := (⊤ : AbstractSimplicialComplex (Fin (d - m)))
    have hK_fin : K.faces.Finite := Set.toFinite _
    have hK_dim : ∀ σ ∈ K, σ.card ≤ d := fun σ _ ↦ (Finset.card_le_univ σ).trans (by simp)
    have hsub := isFaceUniformSubdivisionOf_edgewiseSubdivision hr hK_fin hK_dim
    have h1 := congrFun (hVec_eq_hMatrix_mulVec (edgewiseFaceUniformTriangulation r d hr) hsub) i
    have h2 := congrFun (edgewiseSubdivision_hVector_eq_mulVec_real hr hK_fin hK_dim) i
    simp only [hVec_apply] at h1
    rw [← hVec_def] at h2
    have heq : (hMatrix (edgewiseFaceUniformTriangulation r d hr) *ᵥ
          hVec K.toPreAbstractSimplicialComplex d) i =
        (edgewiseHMatrix ℝ r d *ᵥ hVec K.toPreAbstractSimplicialComplex d) i :=
      h1.symm.trans h2
    simp only [Matrix.mulVec, dotProduct, D, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
      ← hVec_top_fin_apply hm] at heq ⊢
    exact sub_eq_zero.mpr heq
  have hD0 : ∀ (m : ℕ) (hm : m ≤ d) (i : Fin (d + 1)), D i ⟨m, Nat.lt_succ_of_le hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm i
      have hsum := hvanish_sum m hm i
      let mIdx : Fin (d + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      rw [Finset.sum_eq_single mIdx
        (fun j _ hjm ↦ by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjm) with hlt | hgt
          · have hj0 := ih j.val hlt (lt_of_lt_of_le hlt hm).le i
            rw [show (⟨j.val, _⟩ : Fin (d + 1)) = j from Fin.ext rfl] at hj0
            rw [hj0, zero_mul]
          · rw [ite_eq_right (not_le_of_gt hgt), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ mIdx) h)] at hsum
      simp only [mIdx, le_rfl, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (pow_ne_zero m (by norm_num))
  ext i j
  exact sub_eq_zero.mp (hD0 j.val (Nat.lt_succ_iff.mp j.isLt) i)

/-- Rectangular total nonnegativity of `hMatrix (edgewiseFaceUniformTriangulation r d hr)`. -/
theorem isTotallyNonnegRect_hMatrix_edgewiseFaceUniformTriangulation {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    (hMatrix (edgewiseFaceUniformTriangulation r d hr)).IsTotallyNonnegRect := by
  rw [hMatrix_edgewiseFaceUniformTriangulation hr d]
  exact edgewiseHMatrix_isTotallyNonnegRect r d

/-- Square total nonnegativity (`TP`) of `hMatrix (edgewiseFaceUniformTriangulation r d hr)` for
all `1 ≤ r` and `d : ℕ`. -/
theorem isTotallyNonneg_hMatrix_edgewiseFaceUniformTriangulation {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    (hMatrix (edgewiseFaceUniformTriangulation r d hr)).IsTotallyNonneg := by
  rw [hMatrix_edgewiseFaceUniformTriangulation hr d]
  exact edgewiseHMatrix_isTotallyNonneg r d

/-- Order-`2` total nonnegativity (`TP_2`) of `hMatrix (edgewiseFaceUniformTriangulation r d hr)`
for all `1 ≤ r` and `d : ℕ`. -/
theorem isTotallyNonnegOfOrder_two_hMatrix_edgewiseFaceUniformTriangulation {r : ℕ} (hr : 1 ≤ r)
    (d : ℕ) : (hMatrix (edgewiseFaceUniformTriangulation r d hr)).IsTotallyNonnegOfOrder 2 := by
  rw [hMatrix_edgewiseFaceUniformTriangulation hr d]
  exact edgewiseHMatrix_isTotallyNonnegOfOrder_two r d

end EdgewiseFaceUniform

end Papers.arxiv_2404_03500
