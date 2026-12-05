module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.KannanHKZEnum
public import CslibFrontier.Algorithms.Recursion.StackScheme
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kannan's Recursive HKZ Basis Reduction (`StackRecursion` Implementation)

This module formalizes Kannan's (1987) recursive Hermite–Korkine–Zolotarev (HKZ) basis reduction
algorithm as an explicit `Cslib.Algorithms.StackRecursion.Scheme` (`hkzScheme`), together with its
clocked entrypoint `hkzReduce` and complete correctness, tree-size, recursion-depth, and
depth-independent entry-norm invariants.

## Main definitions

* `Papers.arxiv_2409_03681.swapRows`: exchanges rows `i` and `j` of an integer matrix list.
* `Papers.arxiv_2409_03681.sphereEnumInsertReduce`: combined leaf step performing mixed-radix
  shortest-vector enumeration, unimodular primitive insertion at row `start`, Babai size-reduction
  of row `start` against rows `< start`, and suffix LLL reduction on `start + 1 .. n - 1`.
* `Papers.arxiv_2409_03681.HKZNode`, `Papers.arxiv_2409_03681.HKZAcc`,
  `Papers.arxiv_2409_03681.hkzScheme`: explicit stack-recursion scheme for Kannan's HKZ basis
  reduction.
* `Papers.arxiv_2409_03681.hkzFuel`, `Papers.arxiv_2409_03681.hkzRoot`,
  `Papers.arxiv_2409_03681.hkzReduce`: clocked HKZ basis reduction entrypoint.
* `Papers.arxiv_2409_03681.hkzInvariant`: depth-independent `StackRecursion.Invariant` tracking
  lattice span, linear independence, Gram–Schmidt bounds, row-norm bounds, and leaf HKZ exit
  conditions.

## Main results

* `Papers.arxiv_2409_03681.sphereEnumInsertReduce_spec`: full correctness and depth-independent
  norm bounds for the combined enumeration-insertion-reduction leaf.
* `Papers.arxiv_2409_03681.hkzScheme_eval`: complete `StackRecursion.Scheme.Eval` derivation with
  `IsHKZFrom`, lattice-span preservation, node count `N ≤ 3 * (n - start + 1)!`, and stack depth
  `H ≤ n - start`.
* `Papers.arxiv_2409_03681.hkzReduce_spec`: `hkzReduce n m B` returns an HKZ-reduced basis of
  the same integer lattice with uniform depth-independent row-norm bounds.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix Cslib.Algorithms.LatticeReduction Cslib.Algorithms.StackRecursion
  InnerProductSpace

section AuxiliaryLatticeHelpers

/-- Swap rows `i` and `j` of a list-encoded matrix. -/
@[expose] def swapRows (B : List (List ℤ)) (i j : ℕ) : List (List ℤ) :=
  let ri := B.getD i []
  let rj := B.getD j []
  (B.set i rj).set j ri

/-- Membership in `l.set k v` implies membership in `l` or equality with `v`. -/
private theorem mem_of_mem_list_set {α : Type*} {l : List α} {k : ℕ} {v x : α}
    (hx : x ∈ l.set k v) : x ∈ l ∨ x = v := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  by_cases htk : t = k
  · right; subst htk; exact List.getElem_set_self _
  · left; rw [List.getElem_set_ne (Ne.symm htk)]; exact List.getElem_mem _

/-- Prefix `take start` preserves Gram–Schmidt vectors at all indices `j < start`. -/
private theorem gramSchmidt_take_eq {n m start : ℕ} (hstart : start ≤ n) (B : List (List ℤ))
    (j : Fin start) :
    gramSchmidt ℝ (realRowsOfList start m (B.take start)) j =
      gramSchmidt ℝ (realRowsOfList n m B) ⟨j.val, by omega⟩ := by
  have hrow : ∀ r : Fin start,
      realRowsOfList start m (B.take start) r = realRowsOfList n m B ⟨r.val, by omega⟩ := by
    intro r
    rw [realRowsOfList_apply, realRowsOfList_apply]
    congr 1; ext k; rw [intRowsOfList_apply, intRowsOfList_apply]
    by_cases hlen : r.val < B.length
    · have h1 : r.val < (B.take start).length := by simp [hlen, r.isLt]
      rw [List.getD_eq_getElem (B.take start) [] h1, List.getElem_take,
        List.getD_eq_getElem B [] hlen]
    · have h1 : (B.take start).length ≤ r.val := by simp; omega
      rw [List.getD_eq_default (B.take start) [] h1,
        List.getD_eq_default B [] (Nat.le_of_not_lt hlen)]
  suffices ∀ t : ℕ, ∀ ht : t < start,
      gramSchmidt ℝ (realRowsOfList start m (B.take start)) ⟨t, ht⟩ =
        gramSchmidt ℝ (realRowsOfList n m B) ⟨t, by omega⟩ from this j.val j.isLt
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    rw [gramSchmidt_def, gramSchmidt_def, hrow ⟨t, ht⟩]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ ⟨r.val, by omega⟩)
      (fun r hr ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr (by
        have := Fin.lt_def.mp (Finset.mem_Iio.mp hr); dsimp only at *; omega)))
      (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
      (fun r hr ↦ ⟨⟨r.val, by
        have := Fin.lt_def.mp (Finset.mem_Iio.mp hr); dsimp only at *; omega⟩,
        Finset.mem_Iio.mpr (Fin.lt_def.mpr (by
          have := Fin.lt_def.mp (Finset.mem_Iio.mp hr); dsimp only at *; omega)),
        by ext; rfl⟩)
      fun r hr ↦ ?_
    have hrt : r.val < t := Fin.lt_def.mp (Finset.mem_Iio.mp hr)
    have hgs := ih r.val hrt (by omega)
    rw [hgs]

/-- Replacing row `j` of a basis by a vector equal to `b_j` plus a linear combination of earlier
rows `0 .. j - 1` leaves `gramSchmidt` unchanged on `0 .. j`. -/
private theorem gramSchmidt_eq_of_prefix_and_shift {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b b' : Fin n → E} {j : Fin n}
    (hpref : ∀ r : Fin n, r < j → b' r = b r)
    (hshift : ∃ c : Fin n → ℝ, b' j = b j - ∑ r ∈ Finset.Iio j, c r • b r) :
    gramSchmidt ℝ b' j = gramSchmidt ℝ b j := by
  have hgs_lt : ∀ r : Fin n, r < j → gramSchmidt ℝ b' r = gramSchmidt ℝ b r := fun r hr ↦
    gramSchmidt_eq_of_prefix_eq (start := j.val)
      (fun s hs ↦ hpref s (Fin.lt_def.mpr hs)) r (Fin.lt_def.mp hr)
  -- Express `b' j - b j` in `span ℝ {gramSchmidt ℝ b r | r < j}`.
  obtain ⟨c, hc⟩ := hshift
  have hdiff_mem : b' j - b j ∈ Submodule.span ℝ (gramSchmidt ℝ b '' Set.Iio j) := by
    have hsub : b' j - b j = - ∑ r ∈ Finset.Iio j, c r • b r := by rw [hc]; abel
    rw [hsub]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_)
    have hmem_b : b r ∈ Submodule.span ℝ (b '' Set.Iio j) :=
      Submodule.subset_span ⟨r, Finset.mem_Iio.mp hr, rfl⟩
    rwa [← span_gramSchmidt_Iio] at hmem_b
  -- Orthogonal projection of `b' j` onto `span(gramSchmidt ℝ b '' Iio j)ᗮ` equals that of `b j`.
  have horth_b : ∀ r ∈ Finset.Iio j, inner ℝ (gramSchmidt ℝ b r) (gramSchmidt ℝ b j) = 0 :=
    fun r hr ↦ gramSchmidt_orthogonal ℝ b (ne_of_lt (Finset.mem_Iio.mp hr))
  have horth_b' : ∀ r ∈ Finset.Iio j, inner ℝ (gramSchmidt ℝ b r) (gramSchmidt ℝ b' j) = 0 :=
    fun r hr ↦ by
      rw [← hgs_lt r (Finset.mem_Iio.mp hr)]
      exact gramSchmidt_orthogonal ℝ b' (ne_of_lt (Finset.mem_Iio.mp hr))
  have hsub_in_span : gramSchmidt ℝ b' j - gramSchmidt ℝ b j ∈
      Submodule.span ℝ (gramSchmidt ℝ b '' Set.Iio j) := by
    have h1 : gramSchmidt ℝ b' j - b' j ∈ Submodule.span ℝ (gramSchmidt ℝ b '' Set.Iio j) := by
      have h1eq : gramSchmidt ℝ b' j - b' j =
          - ∑ r ∈ Finset.Iio j, gramSchmidtCoeff ℝ b' j r • gramSchmidt ℝ b' r := by
        have hadd := gramSchmidt_add_sum_coeff (𝕜 := ℝ) b' j
        rw [hadd]; abel
      rw [h1eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_)
      rw [hgs_lt r (Finset.mem_Iio.mp hr)]
      exact Submodule.subset_span ⟨r, Finset.mem_Iio.mp hr, rfl⟩
    have h2 : gramSchmidt ℝ b j - b j ∈ Submodule.span ℝ (gramSchmidt ℝ b '' Set.Iio j) := by
      have h2eq : gramSchmidt ℝ b j - b j =
          - ∑ r ∈ Finset.Iio j, gramSchmidtCoeff ℝ b j r • gramSchmidt ℝ b r := by
        have hadd := gramSchmidt_add_sum_coeff (𝕜 := ℝ) b j
        rw [hadd]; abel
      rw [h2eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨r, Finset.mem_Iio.mp hr, rfl⟩
    have hid : gramSchmidt ℝ b' j - gramSchmidt ℝ b j =
        (gramSchmidt ℝ b' j - b' j) + (b' j - b j) - (gramSchmidt ℝ b j - b j) := by abel
    rw [hid]
    exact Submodule.sub_mem _ (Submodule.add_mem _ h1 hdiff_mem) h2
  have hsub_orth : gramSchmidt ℝ b' j - gramSchmidt ℝ b j ∈
      (Submodule.span ℝ (gramSchmidt ℝ b '' Set.Iio j))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p :=
      fun x _ ↦ inner ℝ x (gramSchmidt ℝ b' j - gramSchmidt ℝ b j) = 0)
      (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rcases hx with ⟨r, hr, rfl⟩
    rw [inner_sub_right, horth_b' r (Finset.mem_Iio.mpr hr), horth_b r (Finset.mem_Iio.mpr hr),
      sub_self]
  have hzero : gramSchmidt ℝ b' j - gramSchmidt ℝ b j = 0 := by
    have hself := (Submodule.mem_orthogonal _ _).mp hsub_orth _ hsub_in_span
    exact inner_self_eq_zero.mp hself
  exact sub_eq_zero.mp hzero

/-- Transfer of projected norm squared across two linearly independent integer bases with the
same `ℤ`-span and identical prefix rows `< start`. -/
private theorem exists_projNormSq_eq_of_span_eq {n m start : ℕ}
    {b b' : Fin n → Fin m → ℤ}
    (hli : LinearIndependent ℝ (fun i ↦ intToEuclidean (b i)))
    (hli' : LinearIndependent ℝ (fun i ↦ intToEuclidean (b' i)))
    (hpref : ∀ j : Fin n, j.val < start → b' j = b j)
    (hspan : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b))
    (z : Fin n → ℤ) (hz : ∃ s : Fin n, start ≤ s.val ∧ z s ≠ 0) :
    ∃ z' : Fin n → ℤ, (∃ s : Fin n, start ≤ s.val ∧ z' s ≠ 0) ∧
      projNormSq (fun i ↦ intToEuclidean (b' i)) start z' =
        projNormSq (fun i ↦ intToEuclidean (b i)) start z := by
  have hmem : (∑ s : Fin n, z s • b s) ∈ Submodule.span ℤ (Set.range b') := by
    rw [hspan]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ (z s) (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨z', hz'eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  have hvecR : ∑ s : Fin n, (z' s : ℝ) • intToEuclidean (b' s) =
      ∑ s : Fin n, (z s : ℝ) • intToEuclidean (b s) := by
    have h := congrArg (intToEuclidean (m := m)) hz'eq
    simpa only [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] using h
  have hproj_eq : projNormSq (fun i ↦ intToEuclidean (b' i)) start z' =
      projNormSq (fun i ↦ intToEuclidean (b i)) start z := by
    rw [projNormSq_eq_projNormSqR, projNormSq_eq_projNormSqR,
      projNormSqR_eq_orthTailNormSq hli', projNormSqR_eq_orthTailNormSq hli, hvecR]
    exact orthTailNormSq_eq_of_prefix_eq (fun j hj ↦ congrArg intToEuclidean (hpref j hj)) _
  have hz'_nz : ∃ s : Fin n, start ≤ s.val ∧ z' s ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : projNormSq (fun i ↦ intToEuclidean (b' i)) start z' = 0 := by
      rw [projNormSq_eq_projNormSqR, projNormSqR_eq_sum]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrg : start ≤ r.val := (Finset.mem_filter.mp hr).2
      rw [projCoordR_eq_add_sum]
      have h1 : z' r = 0 := hall r hrg
      have h2 : ∑ s ∈ Finset.Ioi r,
          gramSchmidtCoeff ℝ (fun i ↦ intToEuclidean (b' i)) s r * (z' s : ℝ) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [hall s (le_trans hrg (le_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hs))))]; simp
      rw [h1, h2]; simp
    obtain ⟨r, _, hr_le⟩ := norm_sq_gramSchmidt_le_projNormSq (fun i ↦ intToEuclidean (b i))
      start z hz
    have hpos : 0 < ‖gramSchmidt ℝ (fun i ↦ intToEuclidean (b i)) r‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero r hli))
    linarith
  exact ⟨z', hz'_nz, hproj_eq⟩

/-- Size-reduced row norm bound: if `|μ_{i, j}| ≤ 1 / 2` for all `j < i` and `‖b*_r‖² ≤ C` for
all `r ≤ i`, then `‖b_i‖² ≤ (n + 1) * C`. -/
private theorem norm_sq_le_of_sizeReduced_and_gs_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} {C : ℝ} (hC : 0 ≤ C) (i : Fin n)
    (hsize : ∀ j : Fin n, j < i → |gramSchmidtCoeff ℝ b i j| ≤ 1 / 2)
    (hgs : ∀ r : Fin n, r ≤ i → ‖gramSchmidt ℝ b r‖ ^ 2 ≤ C) :
    ‖b i‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * C := by
  rw [norm_sq_eq_sum_gramSchmidtCoeff]
  have hsum : ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 ≤
      ∑ _j ∈ Finset.Iio i, C := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjlt : j < i := Finset.mem_Iio.mp hj
    have hμ : gramSchmidtCoeff ℝ b i j ^ 2 ≤ 1 := by
      have := abs_le.mp (hsize j hjlt)
      nlinarith
    have hgj := hgs j (le_of_lt hjlt)
    nlinarith [sq_nonneg ‖gramSchmidt ℝ b j‖]
  have hcard : (Finset.Iio i).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hconst : ∑ _j ∈ Finset.Iio i, C ≤ (n : ℝ) * C := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC
  have hgi := hgs i le_rfl
  push_cast; linarith

/-- Adjacent row swap in `swapRows` corresponds to precomposition with `Equiv.swap`. -/
private theorem swapRows_spec {n m i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    {B : List (List ℤ)} (hlen : B.length = n) (hrlen : ∀ r ∈ B, r.length = m) :
    (swapRows B i j).length = n ∧
    (∀ r ∈ swapRows B i j, r.length = m) ∧
    intRowsOfList n m (swapRows B i j) =
      intRowsOfList n m B ∘ Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩ ∧
    realRowsOfList n m (swapRows B i j) =
      realRowsOfList n m B ∘ Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hsw_len : (swapRows B i j).length = n := by
    unfold swapRows; simp [hlen]
  have hri_len : (B.getD i []).length = m := by
    rw [List.getD_eq_getElem B [] (by omega)]
    exact hrlen _ (List.getElem_mem _)
  have hrj_len : (B.getD j []).length = m := by
    rw [List.getD_eq_getElem B [] (by omega)]
    exact hrlen _ (List.getElem_mem _)
  have hsw_rlen : ∀ r ∈ swapRows B i j, r.length = m := by
    intro r hr
    unfold swapRows at hr
    rcases mem_of_mem_list_set hr with hmem | rfl
    · rcases mem_of_mem_list_set hmem with hmem' | rfl
      · exact hrlen r hmem'
      · exact hrj_len
    · exact hri_len
  have hint_eq : intRowsOfList n m (swapRows B i j) =
      intRowsOfList n m B ∘ Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩ := by
    funext r k
    rw [Function.comp_apply, intRowsOfList_apply, intRowsOfList_apply]
    unfold swapRows
    by_cases hrj : r = ⟨j, hj⟩
    · subst hrj
      rw [Equiv.swap_apply_right,
        List.getD_eq_getElem ((B.set i (B.getD j [])).set j (B.getD i [])) []
          (by rw [List.length_set, List.length_set, hlen]; exact hj),
        List.getElem_set_self]
    · by_cases hri : r = ⟨i, hi⟩
      · subst hri
        rw [Equiv.swap_apply_left,
          List.getD_eq_getElem ((B.set i (B.getD j [])).set j (B.getD i [])) []
            (by rw [List.length_set, List.length_set, hlen]; exact hi),
          List.getElem_set_ne (by intro h; exact hij h.symm), List.getElem_set_self]
      · have hne_j : j ≠ r.val := fun h ↦ hrj (Fin.ext h.symm)
        have hne_i : i ≠ r.val := fun h ↦ hri (Fin.ext h.symm)
        rw [Equiv.swap_apply_of_ne_of_ne hri hrj,
          List.getD_eq_getElem ((B.set i (B.getD j [])).set j (B.getD i [])) []
            (by rw [List.length_set, List.length_set, hlen]; exact r.isLt),
          List.getElem_set_ne hne_j, List.getElem_set_ne hne_i,
          ← List.getD_eq_getElem B [] (by omega)]
  have hreal_eq : realRowsOfList n m (swapRows B i j) =
      realRowsOfList n m B ∘ Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩ := by
    funext r; rw [Function.comp_apply, realRowsOfList_apply, realRowsOfList_apply, hint_eq]
    rfl
  exact ⟨hsw_len, hsw_rlen, hint_eq, hreal_eq⟩

/-- Squared Gram–Schmidt norm at index `i` after swapping adjacent rows `i` and `j = i + 1`. -/
private theorem norm_sq_gramSchmidt_swap_adj {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} {i j : Fin n} (hij : j.val = i.val + 1) :
    ‖gramSchmidt ℝ (b ∘ Equiv.swap i j) i‖ ^ 2 =
      ‖gramSchmidt ℝ b j‖ ^ 2 +
        gramSchmidtCoeff ℝ b j i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  rw [gramSchmidt_swap_self b hij, norm_add_sq_real]
  have horth : inner ℝ (gramSchmidt ℝ b j) (gramSchmidt ℝ b i) = 0 :=
    gramSchmidt_orthogonal ℝ b (by intro h; have := congrArg Fin.val h; omega)
  rw [inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- Expanded Lovász condition for adjacent indices `j = i + 1`. -/
private theorem exchangeCondAt_expanded {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} {i j : Fin n} (hij : j.val = i.val + 1)
    (hex : ExchangeCondAt (3 / 4) b i j) :
    (3 / 4 : ℝ) * ‖gramSchmidt ℝ b i‖ ^ 2 ≤
      ‖gramSchmidt ℝ b j‖ ^ 2 + gramSchmidtCoeff ℝ b j i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  have hnorm := norm_sq_gramSchmidt_swap_adj (b := b) hij
  rw [gramSchmidt_swap_self b hij] at hnorm
  unfold ExchangeCondAt at hex
  linarith

/-- `projNormSq` of `Pi.single (start + 1) 1` equals the adjacent-swap squared norm. -/
private theorem projNormSq_single_succ {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) {start : ℕ} (h1 : start + 1 < n) :
    projNormSq b start (Pi.single (⟨start + 1, h1⟩ : Fin n) (1 : ℤ)) =
      ‖gramSchmidt ℝ b ⟨start + 1, h1⟩‖ ^ 2 +
        gramSchmidtCoeff ℝ b ⟨start + 1, h1⟩ ⟨start, by omega⟩ ^ 2 *
          ‖gramSchmidt ℝ b ⟨start, by omega⟩‖ ^ 2 := by
  set i0 : Fin n := ⟨start, by omega⟩
  set i1 : Fin n := ⟨start + 1, h1⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  have hlt : i0 < i1 := Fin.lt_def.mpr (by dsimp only [i0, i1]; omega)
  rw [projNormSq_eq_projNormSqR, projNormSqR_eq_sum]
  have hcoord : ∀ r : Fin n,
      projCoordR b (fun s ↦ (((Pi.single i1 (1 : ℤ) : Fin n → ℤ) s : ℤ) : ℝ)) r =
        if r = i1 then 1 else if r < i1 then gramSchmidtCoeff ℝ b i1 r else 0 := by
    intro r
    rw [projCoordR_eq_add_sum]
    have hsum : ∑ s ∈ Finset.Ioi r,
        gramSchmidtCoeff ℝ b s r * (((Pi.single i1 (1 : ℤ) : Fin n → ℤ) s : ℤ) : ℝ) =
        if r < i1 then gramSchmidtCoeff ℝ b i1 r else 0 := by
      by_cases hr : r < i1
      · simp only [hr, ↓reduceIte]
        rw [Finset.sum_eq_single i1]
        · simp
        · intro s _ hs; simp [Pi.single_eq_of_ne hs]
        · intro hi1; exact absurd (Finset.mem_Ioi.mpr hr) hi1
      · simp only [hr, ↓reduceIte]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hne_s : s ≠ i1 := fun h ↦ hr (h ▸ Finset.mem_Ioi.mp hs)
        simp [Pi.single_eq_of_ne hne_s]
    rw [hsum]
    by_cases hr1 : r = i1
    · subst hr1; simp
    · simp [hr1]
  have hterm0 : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ start ≤ r.val),
      r ≠ i0 → r ≠ i1 →
      projCoordR b (fun s ↦ (((Pi.single i1 (1 : ℤ) : Fin n → ℤ) s : ℤ) : ℝ)) r ^ 2 *
        ‖gramSchmidt ℝ b r‖ ^ 2 = 0 := by
    intro r hr hr0 hr1
    have hrg : start ≤ r.val := (Finset.mem_filter.mp hr).2
    have hnotlt : ¬ r < i1 := by
      intro hlt'
      have hv : r.val < start + 1 := Fin.lt_def.mp hlt'
      exact hr0 (Fin.ext (by dsimp only [i0]; omega))
    rw [hcoord r]; simp [hr1, hnotlt]
  have hpair : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ start ≤ r.val),
      projCoordR b (fun s ↦ (((Pi.single i1 (1 : ℤ) : Fin n → ℤ) s : ℤ) : ℝ)) r ^ 2 *
        ‖gramSchmidt ℝ b r‖ ^ 2 =
      ∑ r ∈ ({i0, i1} : Finset (Fin n)),
        projCoordR b (fun s ↦ (((Pi.single i1 (1 : ℤ) : Fin n → ℤ) s : ℤ) : ℝ)) r ^ 2 *
          ‖gramSchmidt ℝ b r‖ ^ 2 := by
    refine (Finset.sum_subset ?_ fun r hr hnot ↦ ?_).symm
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i0]; omega⟩
      · rw [Finset.mem_singleton.mp hr']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i1]; omega⟩
    · refine hterm0 r hr (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))
  rw [hpair, Finset.sum_pair hne, hcoord i0, hcoord i1]
  simp only [hne, ↓reduceIte, hlt, one_pow, one_mul, add_comm]

end AuxiliaryLatticeHelpers

section LeafEnumInsertReduce

/-- Combined leaf operation of Kannan's `SelectBasis`:
1. Enumerate a shortest nonzero projected vector in `π_start(L)` and unimodularly insert its
   primitive generator at row `start` (`sphereEnumInsert`).
2. Size-reduce row `start` against the prefix rows `0 .. start - 1` (`babaiResidualList`).
3. LLL-reduce the trailing suffix `start + 1 .. n - 1` (`lllListFrom`) so every row and
   Gram–Schmidt vector satisfies uniform depth-independent bounds. -/
@[expose] def sphereEnumInsertReduce (n m start : ℕ) (B : List (List ℤ)) : List (List ℤ) :=
  let B1 := sphereEnumInsert n m start B
  let r0 := babaiResidualList start m (B1.take start) (B1.getD start [])
  let B2 := B1.set start r0
  lllListFrom n m B2 (start + 1)

/-- Complete specification of `sphereEnumInsertReduce`: preserves prefix `< start`, lattice
`span_ℤ`, linear independence, achieves shortest projected norm and full size-reduction at row
`start`, and enforces depth-independent Gram–Schmidt and row-norm bounds on all rows. -/
theorem sphereEnumInsertReduce_spec {n m start : ℕ} (hstart : start < n) (B : List (List ℤ))
    (hli : LinearIndependent ℝ (realRowsOfList n m B))
    {D Bcap : ℝ} (hD_eq : gramPrefixDet (realRowsOfList n m B) n = D)
    (hBcap : ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n * n) * D) ≤ Bcap)
    (hpref_gs : ∀ r : Fin n, r.val < start →
      ‖gramSchmidt ℝ (realRowsOfList n m B) r‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * D)
    (hstart_gs : ‖gramSchmidt ℝ (realRowsOfList n m B) ⟨start, hstart⟩‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * D)
    (hpref_norm : ∀ r : Fin n, r.val < start → ‖realRowsOfList n m B r‖ ^ 2 ≤ Bcap) :
    let B' := sphereEnumInsertReduce n m start B
    B'.length = n ∧ (∀ r ∈ B', r.length = m) ∧
    (∀ j : Fin n, j.val < start → intRowsOfList n m B' j = intRowsOfList n m B j) ∧
    (∀ j : Fin n, j.val < start → realRowsOfList n m B' j = realRowsOfList n m B j) ∧
    Submodule.span ℤ (Set.range (intRowsOfList n m B')) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B)) ∧
    LinearIndependent ℝ (realRowsOfList n m B') ∧
    (∀ j : Fin n, j < ⟨start, hstart⟩ →
      |gramSchmidtCoeff ℝ (realRowsOfList n m B') ⟨start, hstart⟩ j| ≤ 1 / 2) ∧
    (∀ z : Fin n → ℤ, (∃ s : Fin n, start ≤ s.val ∧ z s ≠ 0) →
      ‖gramSchmidt ℝ (realRowsOfList n m B') ⟨start, hstart⟩‖ ^ 2 ≤
        projNormSq (realRowsOfList n m B') start z) ∧
    (∀ r : Fin n, ‖gramSchmidt ℝ (realRowsOfList n m B') r‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * D) ∧
    (∀ r : Fin n, ‖realRowsOfList n m B' r‖ ^ 2 ≤ Bcap) := by
  dsimp only
  unfold sphereEnumInsertReduce
  set B1 := sphereEnumInsert n m start B
  set r0 := babaiResidualList start m (B1.take start) (B1.getD start [])
  set B2 := B1.set start r0
  set B' := lllListFrom n m B2 (start + 1)
  obtain ⟨h1len, h1rlen, h1pref, h1prefR, h1span, h1li, h1short⟩ :=
    sphereEnumInsert_spec hstart B hli
  -- Linear independence of `B1.take start`.
  have htake_eq : ∀ j : Fin start,
      realRowsOfList start m (B1.take start) j = realRowsOfList n m B1 ⟨j.val, by omega⟩ := by
    intro j; rw [realRowsOfList_apply, realRowsOfList_apply]
    congr 1; ext k; rw [intRowsOfList_apply, intRowsOfList_apply]
    rw [List.getD_eq_getElem (B1.take start) [] (by rw [List.length_take, h1len]; omega),
      List.getElem_take, List.getD_eq_getElem B1 [] (by rw [h1len]; omega)]
  have htake_int : ∀ j : Fin start,
      intRowsOfList start m (B1.take start) j = intRowsOfList n m B1 ⟨j.val, by omega⟩ := by
    intro j; ext k; rw [intRowsOfList_apply, intRowsOfList_apply]
    rw [List.getD_eq_getElem (B1.take start) [] (by rw [List.length_take, h1len]; omega),
      List.getElem_take, List.getD_eq_getElem B1 [] (by rw [h1len]; omega)]
  have htake_li : LinearIndependent ℝ (realRowsOfList start m (B1.take start)) := by
    have hcomp : realRowsOfList start m (B1.take start) =
        realRowsOfList n m B1 ∘ fun j : Fin start ↦ ⟨j.val, by omega⟩ := funext htake_eq
    rw [hcomp]
    exact h1li.comp _ (fun a b h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
  -- Babai specification on row `start`.
  have hbab := babaiResidualList_spec (n := start) (m := m) (B1.take start) (B1.getD start [])
    htake_li
  change r0.length = m ∧
    (∃ e : Fin start → ℤ,
      (fun k : Fin m ↦ (B1.getD start []).getD k.val 0 - r0.getD k.val 0) =
        ∑ i : Fin start, e i • intRowsOfList start m (B1.take start) i) ∧
    IsNearestPlane (realRowsOfList start m (B1.take start))
      (intToEuclidean fun k : Fin m ↦ (B1.getD start []).getD k.val 0)
      (intToEuclidean fun k : Fin m ↦ (B1.getD start []).getD k.val 0 - r0.getD k.val 0) at hbab
  obtain ⟨hr0len, ⟨e, he_eq⟩, hnear⟩ := hbab
  -- Basic properties of `B2 = B1.set start r0`.
  have h2len : B2.length = n := by dsimp only [B2]; rw [List.length_set, h1len]
  have h2rlen : ∀ r ∈ B2, r.length = m := by
    intro r hr
    rcases mem_of_mem_list_set hr with hmem | rfl
    · exact h1rlen r hmem
    · exact hr0len
  have h2ne : ∀ j : Fin n, j.val ≠ start → intRowsOfList n m B2 j = intRowsOfList n m B1 j := by
    intro j hj; ext k; rw [intRowsOfList_apply, intRowsOfList_apply]
    rw [List.getD_eq_getElem B2 [] (by omega), List.getElem_set_ne (Ne.symm hj),
      ← List.getD_eq_getElem B1 [] (by rw [h1len]; exact j.isLt)]
  have h2start : intRowsOfList n m B2 ⟨start, hstart⟩ = fun k : Fin m ↦ r0.getD k.val 0 := by
    ext k; rw [intRowsOfList_apply]
    rw [List.getD_eq_getElem B2 [] (by omega), List.getElem_set_self]
  have h2start_shift : intRowsOfList n m B2 ⟨start, hstart⟩ =
      intRowsOfList n m B1 ⟨start, hstart⟩ -
        ∑ i : Fin start, e i • intRowsOfList n m B1 ⟨i.val, by omega⟩ := by
    ext k
    have hk := congrFun he_eq k
    rw [h2start]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    have hsum_eq : ∑ i : Fin start, e i * intRowsOfList start m (B1.take start) i k =
        ∑ i : Fin start, e i * intRowsOfList n m B1 ⟨i.val, by omega⟩ k :=
      Finset.sum_congr rfl fun i _ ↦ by rw [htake_int i]
    rw [hsum_eq] at hk
    change r0.getD k.val 0 = (B1.getD start []).getD k.val 0 - _
    linarith
  have h2span : Submodule.span ℤ (Set.range (intRowsOfList n m B2)) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B1)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.val = start
      · have hjeq : j = ⟨start, hstart⟩ := Fin.ext hj
        rw [hjeq, h2start_shift]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨start, hstart⟩, rfl⟩)
          (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩))
      · rw [h2ne j hj]; exact Submodule.subset_span ⟨j, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.val = start
      · have hjeq : j = ⟨start, hstart⟩ := Fin.ext hj
        have hrec : intRowsOfList n m B1 ⟨start, hstart⟩ =
            intRowsOfList n m B2 ⟨start, hstart⟩ +
              ∑ i : Fin start, e i • intRowsOfList n m B2 ⟨i.val, by omega⟩ := by
          rw [h2start_shift]
          have hsum_eq : ∑ i : Fin start, e i • intRowsOfList n m B2 ⟨i.val, by omega⟩ =
              ∑ i : Fin start, e i • intRowsOfList n m B1 ⟨i.val, by omega⟩ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [h2ne ⟨i.val, by omega⟩ (by dsimp only; omega)]
          rw [hsum_eq, sub_add_cancel]
        rw [hjeq, hrec]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨start, hstart⟩, rfl⟩)
          (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩))
      · rw [← h2ne j hj]; exact Submodule.subset_span ⟨j, rfl⟩
  -- Linear independence of `B2` via elementary row operation on `B1`.
  have h2li : LinearIndependent ℝ (realRowsOfList n m B2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let g' : Fin n → ℝ := fun j ↦
      if hj : j.val < start then g j - g ⟨start, hstart⟩ * (e ⟨j.val, hj⟩ : ℝ) else g j
    have hg_sum : ∑ j : Fin n, g' j • realRowsOfList n m B1 j = 0 := by
      have hsub_sum : ∑ j : Fin n, g j • realRowsOfList n m B2 j =
          ∑ j : Fin n, g' j • realRowsOfList n m B1 j := by
        have hsplit : ∑ j : Fin n, g j • realRowsOfList n m B2 j =
            g ⟨start, hstart⟩ • realRowsOfList n m B2 ⟨start, hstart⟩ +
              ∑ j ∈ Finset.univ.erase ⟨start, hstart⟩, g j • realRowsOfList n m B1 j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨start, hstart⟩)]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j.val ≠ start := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
          simp only [realRowsOfList_apply, h2ne j hne]
        have hstartR : realRowsOfList n m B2 ⟨start, hstart⟩ =
            realRowsOfList n m B1 ⟨start, hstart⟩ -
              ∑ i : Fin start, (e i : ℝ) • realRowsOfList n m B1 ⟨i.val, by omega⟩ := by
          simp only [realRowsOfList_apply, h2start_shift, map_sub, map_sum,
            map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
        rw [hsplit, hstartR, smul_sub, Finset.smul_sum]
        have hsum_emb : ∑ i : Fin start, g ⟨start, hstart⟩ •
              ((e i : ℝ) • realRowsOfList n m B1 ⟨i.val, by omega⟩) =
            ∑ j : Fin n, (if hj : j.val < start then
                (g ⟨start, hstart⟩ * (e ⟨j.val, hj⟩ : ℝ)) • realRowsOfList n m B1 j
              else 0) := by
          have hrhs_filt : ∑ j : Fin n, (if hj : j.val < start then
                (g ⟨start, hstart⟩ * (e ⟨j.val, hj⟩ : ℝ)) • realRowsOfList n m B1 j
              else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < start),
                (if hj : j.val < start then
                  (g ⟨start, hstart⟩ * (e ⟨j.val, hj⟩ : ℝ)) • realRowsOfList n m B1 j
                else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j.val < start <;> simp [hj]
          rw [hrhs_filt]
          refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩)
            (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
            (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
            (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
            fun i _ ↦ by simp [i.isLt, smul_smul]
        rw [hsum_emb, sub_add_eq_add_sub,
          Finset.add_sum_erase _ (fun j ↦ g j • realRowsOfList n m B1 j)
            (Finset.mem_univ ⟨start, hstart⟩), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val < start
        · simp only [g', hj, ↓reduceDIte, sub_smul]
        · simp only [g', hj, ↓reduceDIte, sub_zero]
      rwa [← hsub_sum]
    have hg'_zero := Fintype.linearIndependent_iff.mp h1li g' hg_sum
    intro j
    have hg_start : g ⟨start, hstart⟩ = 0 := by
      have := hg'_zero ⟨start, hstart⟩
      simpa [g'] using this
    by_cases hj : j.val < start
    · have := hg'_zero j
      simp only [g', hj, ↓reduceDIte, hg_start, zero_mul, sub_zero] at this
      exact this
    · have := hg'_zero j
      simpa [g', hj] using this
  -- Gram–Schmidt vector at `start` is preserved from `B1` to `B2`, and row `start` of `B2` is
  -- size-reduced against all `j < start`.
  have h2gs_start : gramSchmidt ℝ (realRowsOfList n m B2) ⟨start, hstart⟩ =
      gramSchmidt ℝ (realRowsOfList n m B1) ⟨start, hstart⟩ := by
    refine gramSchmidt_eq_of_prefix_and_shift (fun r hr ↦ ?_) ?_
    · rw [realRowsOfList_apply, realRowsOfList_apply, h2ne r (ne_of_lt (Fin.lt_def.mp hr))]
    · refine ⟨fun r ↦ if hr : r.val < start then (e ⟨r.val, hr⟩ : ℝ) else 0, ?_⟩
      simp only [realRowsOfList_apply, h2start_shift, map_sub, map_sum,
        map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩)
        (fun i _ ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr i.isLt))
        (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
        (fun r hr ↦ ⟨⟨r.val, Fin.lt_def.mp (Finset.mem_Iio.mp hr)⟩, Finset.mem_univ _, by ext; rfl⟩)
        fun i _ ↦ by simp [i.isLt]
  have h2sred_start : ∀ j : Fin n, j < ⟨start, hstart⟩ →
      |gramSchmidtCoeff ℝ (realRowsOfList n m B2) ⟨start, hstart⟩ j| ≤ 1 / 2 := by
    intro j hj
    have hjlt : j.val < start := Fin.lt_def.mp hj
    have hnear_j := hnear.2 ⟨j.val, hjlt⟩
    have hdiff_eq : intToEuclidean (fun k : Fin m ↦ (B1.getD start []).getD k.val 0) -
        intToEuclidean (fun k : Fin m ↦ (B1.getD start []).getD k.val 0 - r0.getD k.val 0) =
        realRowsOfList n m B2 ⟨start, hstart⟩ := by
      rw [← map_sub, realRowsOfList_apply, h2start]
      congr 1; funext k; simp only [Pi.sub_apply]; ring
    have hgs_j : gramSchmidt ℝ (realRowsOfList start m (B1.take start)) ⟨j.val, hjlt⟩ =
        gramSchmidt ℝ (realRowsOfList n m B2) j := by
      rw [gramSchmidt_take_eq (le_of_lt hstart) B1 ⟨j.val, hjlt⟩]
      exact (gramSchmidt_eq_of_prefix_eq (start := start)
        (fun r hr ↦ by simp only [realRowsOfList_apply, h2ne r (ne_of_lt hr)])
        j hjlt).symm
    rw [hdiff_eq, hgs_j] at hnear_j
    unfold gramSchmidtCoeff
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hpos : 0 < ‖gramSchmidt ℝ (realRowsOfList n m B2) j‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero j h2li))
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    linarith
  -- Apply `lllListFrom_spec` to `B' = lllListFrom n m B2 (start + 1)`.
  have hlll := lllListFrom_spec (n := n) (m := m) B2 (start + 1) h2li
  change B'.length = n ∧ (∀ r ∈ B', r.length = m) ∧
    LinearIndependent ℝ (realRowsOfList n m B') ∧
    Submodule.span ℤ (Set.range (intRowsOfList n m B')) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B2)) ∧
    (∀ i : Fin n, i.val < start + 1 → intRowsOfList n m B' i = intRowsOfList n m B2 i) ∧
    (∀ i j : Fin n, start + 1 ≤ i.val → j < i →
      |gramSchmidtCoeff ℝ (realRowsOfList n m B') i j| ≤ 1 / 2) ∧
    (∀ i j : Fin n, start + 1 ≤ i.val → j.val = i.val + 1 →
      ExchangeCondAt (3 / 4) (realRowsOfList n m B') i j) at hlll
  obtain ⟨h'len, h'rlen, h'li, h'span, h'pref, h'sred, h'ex⟩ := hlll
  have h'spanB : Submodule.span ℤ (Set.range (intRowsOfList n m B')) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B)) := by
    rw [h'span, h2span, h1span]
  have h'prefB : ∀ j : Fin n, j.val < start → intRowsOfList n m B' j = intRowsOfList n m B j := by
    intro j hj
    rw [h'pref j (by omega), h2ne j (by omega), h1pref j hj]
  have h'prefBR : ∀ j : Fin n, j.val < start →
    realRowsOfList n m B' j = realRowsOfList n m B j := by
    intro j hj; simp only [realRowsOfList_apply, h'prefB j hj]
  have h'pref2R : ∀ j : Fin n, j.val < start + 1 →
      realRowsOfList n m B' j = realRowsOfList n m B2 j := by
    intro j hj; simp only [realRowsOfList_apply, h'pref j hj]
  have h'gs_le_start : ∀ r : Fin n, r.val < start + 1 →
      gramSchmidt ℝ (realRowsOfList n m B') r = gramSchmidt ℝ (realRowsOfList n m B2) r :=
    fun r hr ↦ gramSchmidt_eq_of_prefix_eq h'pref2R r hr
  have h'sred_start : ∀ j : Fin n, j < ⟨start, hstart⟩ →
      |gramSchmidtCoeff ℝ (realRowsOfList n m B') ⟨start, hstart⟩ j| ≤ 1 / 2 := by
    intro j hj
    have hjlt : j.val < start := Fin.lt_def.mp hj
    have hcoeff_eq : gramSchmidtCoeff ℝ (realRowsOfList n m B') ⟨start, hstart⟩ j =
        gramSchmidtCoeff ℝ (realRowsOfList n m B2) ⟨start, hstart⟩ j := by
      unfold gramSchmidtCoeff
      rw [h'pref2R ⟨start, hstart⟩ (by dsimp only; omega), h'gs_le_start j (by omega)]
    rw [hcoeff_eq]
    exact h2sred_start j hj
  have h'gs_start_eq : gramSchmidt ℝ (realRowsOfList n m B') ⟨start, hstart⟩ =
      gramSchmidt ℝ (realRowsOfList n m B1) ⟨start, hstart⟩ := by
    rw [h'gs_le_start ⟨start, hstart⟩ (by dsimp only; omega), h2gs_start]
  have h'short : ∀ z : Fin n → ℤ, (∃ s : Fin n, start ≤ s.val ∧ z s ≠ 0) →
      ‖gramSchmidt ℝ (realRowsOfList n m B') ⟨start, hstart⟩‖ ^ 2 ≤
        projNormSq (realRowsOfList n m B') start z := by
    have hiff := projected_shortest_iff_of_span_eq (b := intRowsOfList n m B1)
      (b' := intRowsOfList n m B') hstart h1li h'li
      (fun j hj ↦ by rw [h'pref j (by omega), h2ne j (by omega)]) (by rw [h'span, h2span])
    exact hiff.mpr fun z hz ↦ by
      change ‖gramSchmidt ℝ (realRowsOfList n m B') ⟨start, hstart⟩‖ ^ 2 ≤
        projNormSq (realRowsOfList n m B1) start z
      rw [h'gs_start_eq]; exact h1short z hz
  -- Uniform depth-independent Gram–Schmidt norm bound for all `r : Fin n`.
  have hD_B' : gramPrefixDet (realRowsOfList n m B') n = D := by
    rw [← hD_eq]
    exact gramPrefixDet_eq_of_span_eq h'li h'spanB
  have h'gs_bd : ∀ r : Fin n,
      ‖gramSchmidt ℝ (realRowsOfList n m B') r‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * D := by
    intro r
    by_cases hrlt : r.val < start
    · rw [gramSchmidt_eq_of_prefix_eq h'prefBR r hrlt]
      exact hpref_gs r hrlt
    · by_cases hreq : r.val = start
      · have hrfin : r = ⟨start, hstart⟩ := Fin.ext hreq
        subst hrfin
        -- `‖B'*_start‖² ≤ projNormSq B' start (single start 1)` transferred from `B`:
        have hle_B : ‖gramSchmidt ℝ (realRowsOfList n m B') ⟨start, hstart⟩‖ ^ 2 ≤
            ‖gramSchmidt ℝ (realRowsOfList n m B) ⟨start, hstart⟩‖ ^ 2 := by
          have hiff := projected_shortest_iff_of_span_eq (b := intRowsOfList n m B)
            (b' := intRowsOfList n m B') hstart hli h'li h'prefB h'spanB
          have h1 := hiff.mp h'short (Pi.single ⟨start, hstart⟩ 1)
            ⟨⟨start, hstart⟩, le_rfl, by simp⟩
          change ‖gramSchmidt ℝ (realRowsOfList n m B') ⟨start, hstart⟩‖ ^ 2 ≤
            projNormSq (realRowsOfList n m B) (⟨start, hstart⟩ : Fin n).val
              (Pi.single ⟨start, hstart⟩ 1) at h1
          rwa [projNormSq_single] at h1
        exact hle_B.trans hstart_gs
      · have hrge : start + 1 ≤ r.val := by omega
        have hbd := lll_suffix_gs_norm_sq_le_det_sq (start := start + 1) h'li
          (hasIntegralGram_realRowsOfList n m B') h'sred
          (fun i hi hige ↦ exchangeCondAt_expanded rfl (h'ex i ⟨i.val + 1, hi⟩ hige rfl))
          r hrge
        rwa [hD_B'] at hbd
  -- Uniform depth-independent row-norm bound for all `r : Fin n`.
  have hD_nn : 0 ≤ (2 : ℝ) ^ (n * n) * D := by
    have h1 : (1 : ℝ) ≤ gramPrefixDet (realRowsOfList n m B) n :=
      one_le_gramPrefixDet hli (hasIntegralGram_realRowsOfList n m B) le_rfl
    rw [hD_eq] at h1; positivity
  have h'row_bd : ∀ r : Fin n, ‖realRowsOfList n m B' r‖ ^ 2 ≤ Bcap := by
    intro r
    by_cases hrlt : r.val < start
    · rw [h'prefBR r hrlt]; exact hpref_norm r hrlt
    · have hsize_r : ∀ j : Fin n, j < r →
          |gramSchmidtCoeff ℝ (realRowsOfList n m B') r j| ≤ 1 / 2 := by
        intro j hj
        by_cases hreq : r.val = start
        · have : r = ⟨start, hstart⟩ := Fin.ext hreq
          subst this; exact h'sred_start j hj
        · exact h'sred r j (by omega) hj
      exact (norm_sq_le_of_sizeReduced_and_gs_le hD_nn r hsize_r
        (fun s _ ↦ h'gs_bd s)).trans hBcap
  exact ⟨h'len, h'rlen, h'prefB, h'prefBR, h'spanB, h'li, h'sred_start, h'short, h'gs_bd,
    h'row_bd⟩

end LeafEnumInsertReduce

section HKZStackScheme

/-- Node of Kannan's recursive HKZ basis reduction tree. -/
@[ext] structure HKZNode where
  /-- `true` for a shortest-vector enumeration leaf, `false` for a recursive HKZ call. -/
  isEnumLeaf : Bool
  /-- Number of lattice basis rows `n`. -/
  numRows : ℕ
  /-- Ambient Euclidean dimension `m`. -/
  numCols : ℕ
  /-- Current `n × m` integer basis matrix. -/
  basis : List (List ℤ)
  /-- Starting suffix index `start ≤ n`. -/
  start : ℕ

/-- Accumulator of an open recursive call in Kannan's HKZ reduction. -/
@[ext] structure HKZAcc where
  /-- Call phase: `0` = swap loop, `1` = enumeration leaf, `2` = final recursion, `3` = done. -/
  phase : ℕ
  /-- Number of adjacent swaps performed in phase `0`. -/
  iter : ℕ
  /-- Current working `n × m` integer basis matrix. -/
  curBasis : List (List ℤ)

/-- Explicit `StackRecursion.Scheme` implementing Kannan's (1987) recursive HKZ basis reduction. -/
@[expose] def hkzScheme : Scheme HKZNode HKZAcc (List (List ℤ)) where
  isLeaf x := x.isEnumLeaf || decide (x.numRows ≤ x.start)
  leaf x :=
    if x.isEnumLeaf then sphereEnumInsertReduce x.numRows x.numCols x.start x.basis
    else normIntMat x.numRows x.numCols x.basis
  start x :=
    { phase := 0
      iter := 0
      curBasis := lllListFrom x.numRows x.numCols x.basis x.start }
  next x a :=
    if decide (a.phase = 0) then
      some { isEnumLeaf := false, numRows := x.numRows, numCols := x.numCols,
             basis := a.curBasis, start := x.start + 1 }
    else if decide (a.phase = 1) then
      some { isEnumLeaf := true, numRows := x.numRows, numCols := x.numCols,
             basis := a.curBasis, start := x.start }
    else if decide (a.phase = 2) then
      some { isEnumLeaf := false, numRows := x.numRows, numCols := x.numCols,
             basis := a.curBasis, start := x.start + 1 }
    else none
  absorb x a y :=
    if decide (a.phase = 0) then
      let lamSq := gsNormSqList x.numRows x.numCols (gsList x.numRows x.numCols y)
      if decide (x.start + 1 < x.numRows) && decide (a.iter + 1 < x.numRows - x.start) &&
          decide (4 * lamSq.getD (x.start + 1) 0 < lamSq.getD x.start 0) then
        { phase := 0, iter := a.iter + 1, curBasis := swapRows y x.start (x.start + 1) }
      else
        { phase := 1, iter := a.iter, curBasis := y }
    else if decide (a.phase = 1) then
      { phase := 2, iter := a.iter, curBasis := y }
    else
      { phase := 3, iter := a.iter, curBasis := y }
  finish _ a := a.curBasis

/-- Fuel bound `6 * (n + 1)! + 1` for clocked evaluation of `hkzScheme`. -/
@[expose] def hkzFuel (n : ℕ) : ℕ :=
  6 * Nat.factorial (n + 1) + 1

/-- Closed-form formula for `hkzFuel`. -/
theorem hkzFuel_eq (n : ℕ) : hkzFuel n = 6 * Nat.factorial (n + 1) + 1 := rfl

/-- Root node for HKZ reduction of `(n, m, B)`. -/
@[expose] def hkzRoot (p : ℕ × ℕ × List (List ℤ)) : HKZNode :=
  { isEnumLeaf := false
    numRows := p.1
    numCols := p.2.1
    basis := normIntMat p.1 p.2.1 p.2.2
    start := 0 }

/-- Constructor characterization of `hkzRoot`. -/
theorem hkzRoot_eq (p : ℕ × ℕ × List (List ℤ)) :
    hkzRoot p =
      { isEnumLeaf := false, numRows := p.1, numCols := p.2.1,
        basis := normIntMat p.1 p.2.1 p.2.2, start := 0 } := rfl

/-- Clocked HKZ basis reduction returning an HKZ-reduced basis of `span_ℤ(B)`. -/
@[expose] def hkzReduce (n m : ℕ) (B : List (List ℤ)) : List (List ℤ) :=
  (hkzScheme.run (fun p : ℕ × ℕ × List (List ℤ) ↦ hkzFuel p.1) hkzRoot (n, m, B)).getD
    (normIntMat n m B)

/-- Depth-independent `StackRecursion.Invariant` for `hkzScheme` anchored at root basis `B_root`
with uniform row-norm-squared bound `Bcap`. -/
@[expose] def hkzInvariant (n m : ℕ) (B_root : List (List ℤ)) (Bcap : ℝ) :
    Invariant HKZNode HKZAcc (List (List ℤ)) where
  node x :=
    x.numRows = n ∧ x.numCols = m ∧ x.start ≤ n ∧
    x.basis.length = n ∧ (∀ r ∈ x.basis, r.length = m) ∧
    LinearIndependent ℝ (realRowsOfList n m x.basis) ∧
    Submodule.span ℤ (Set.range (intRowsOfList n m x.basis)) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B_root)) ∧
    (∀ r : Fin n, r.val < x.start →
      ‖gramSchmidt ℝ (realRowsOfList n m x.basis) r‖ ^ 2 ≤
        (2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B_root) n) ∧
    (∀ r : Fin n, ‖realRowsOfList n m x.basis r‖ ^ 2 ≤ Bcap) ∧
    (x.isEnumLeaf = true → ∃ hstart : x.start < n,
      IsHKZFrom (realRowsOfList n m x.basis) (x.start + 1) ∧
      ‖gramSchmidt ℝ (realRowsOfList n m x.basis) ⟨x.start, hstart⟩‖ ^ 2 ≤
        (2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B_root) n ∧
      (∀ h1 : x.start + 1 < n,
        ‖gramSchmidt ℝ (realRowsOfList n m x.basis) ⟨x.start, hstart⟩‖ ^ 2 ≤
          4 * ‖gramSchmidt ℝ (realRowsOfList n m x.basis) ⟨x.start + 1, h1⟩‖ ^ 2))
  frame x a :=
    x.numRows = n ∧ x.numCols = m ∧ x.start ≤ n ∧
    x.basis.length = n ∧ (∀ r ∈ x.basis, r.length = m) ∧
    (∀ r : Fin n, ‖realRowsOfList n m x.basis r‖ ^ 2 ≤ Bcap) ∧
    a.phase ≤ 3 ∧ a.iter ≤ n ∧
    a.curBasis.length = n ∧ (∀ r ∈ a.curBasis, r.length = m) ∧
    (∀ r : Fin n, ‖realRowsOfList n m a.curBasis r‖ ^ 2 ≤ Bcap)
  value y :=
    y.length = n ∧ (∀ r ∈ y, r.length = m) ∧
    (∀ r : Fin n, ‖realRowsOfList n m y r‖ ^ 2 ≤ Bcap)

/-- **Recursive evaluation theorem for `hkzScheme`**: for any valid non-leaf call node `x` with
suffix length `k = n - x.start`, `hkzScheme` evaluates `x` to an HKZ-reduced basis from `x.start`
preserving prefix `< x.start` and `span_ℤ`, with node count `N ≤ 3 * (k + 1)! - 2`, stack depth
`H ≤ k`, and all nodes, frames, and values inside `hkzInvariant`. -/
theorem hkzScheme_eval {n m : ℕ} {B_root : List (List ℤ)} {Bcap : ℝ}
    (hBcap : ((n + 1 : ℕ) : ℝ) *
      ((2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B_root) n) ≤ Bcap) :
    ∀ k : ℕ, ∀ x : HKZNode,
      x.isEnumLeaf = false → x.numRows = n → x.numCols = m → n - x.start = k →
      (hkzInvariant n m B_root Bcap).node x →
      ∃ y : List (List ℤ), ∃ N H : ℕ,
        hkzScheme.Eval (hkzInvariant n m B_root Bcap) x y N H ∧
        N ≤ 3 * Nat.factorial (k + 1) - 2 ∧ H ≤ k ∧
        y.length = n ∧ (∀ r ∈ y, r.length = m) ∧
        (∀ j : Fin n, j.val < x.start → intRowsOfList n m y j = intRowsOfList n m x.basis j) ∧
        Submodule.span ℤ (Set.range (intRowsOfList n m y)) =
          Submodule.span ℤ (Set.range (intRowsOfList n m B_root)) ∧
        IsHKZFrom (realRowsOfList n m y) x.start ∧
        (∀ r : Fin n, ‖gramSchmidt ℝ (realRowsOfList n m y) r‖ ^ 2 ≤
          (2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B_root) n) ∧
        (∀ r : Fin n, ‖realRowsOfList n m y r‖ ^ 2 ≤ Bcap) := by
  set D := gramPrefixDet (realRowsOfList n m B_root) n
  set Inv := hkzInvariant n m B_root Bcap
  intro k
  induction k with
  | zero =>
    intro x hnotleaf hnr hnc hk hnode
    have ⟨_, _, hst_le, hlen, hrlen, hli, hspan, hpref_gs, hrow_bd, _⟩ := hnode
    have hst_eq : x.start = n := by omega
    have hisleaf : hkzScheme.isLeaf x = true := by
      unfold hkzScheme; dsimp only; rw [hnotleaf, hnr, hst_eq]; simp
    have hleaf_eq : hkzScheme.leaf x = normIntMat n m x.basis := by
      unfold hkzScheme; dsimp only; rw [hnotleaf, hnr, hnc]; simp
    have hval_eq : normIntMat n m x.basis = x.basis := by
      obtain ⟨hnd, hnr_l⟩ := normIntMat_dims n m x.basis
      refine List.ext_getElem (by omega) fun i h1 h2 ↦ ?_
      have hri_len : x.basis[i].length = m := hrlen _ (List.getElem_mem _)
      refine List.ext_getElem (by rw [hnr_l _ (List.getElem_mem h1), hri_len]) fun c hc1 hc2 ↦ ?_
      have hget := normIntMat_getD n m x.basis (i := i) (k := c) (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hc1,
        List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ hc2] at hget
      exact hget
    have hval : Inv.value (hkzScheme.leaf x) := by
      rw [hleaf_eq, hval_eq]; exact ⟨hlen, hrlen, hrow_bd⟩
    refine ⟨hkzScheme.leaf x, 1, 0, Scheme.Eval.leaf hnode hisleaf hval, by decide, le_rfl, ?_⟩
    rw [hleaf_eq, hval_eq]
    refine ⟨hlen, hrlen, fun _ _ ↦ rfl, hspan,
      ⟨hli, fun i _ hi _ ↦ by omega, fun i hi _ _ ↦ by omega⟩,
      fun r ↦ hpref_gs r (by omega), hrow_bd⟩
  | succ k ih =>
    intro x hnotleaf hnr hnc hk hnode
    have ⟨_, _, hst_le, hlen, hrlen, hli, hspan, hpref_gs, hrow_bd, _⟩ := hnode
    have hstart : x.start < n := by omega
    have hD_nn : 0 ≤ (2 : ℝ) ^ (n * n) * D := by
      have h1 : (1 : ℝ) ≤ gramPrefixDet (realRowsOfList n m x.basis) n :=
        one_le_gramPrefixDet hli (hasIntegralGram_realRowsOfList n m x.basis) le_rfl
      have h2 : gramPrefixDet (realRowsOfList n m x.basis) n = D :=
        gramPrefixDet_eq_of_span_eq hli hspan
      rw [h2] at h1; positivity
    have hnot_isLeaf : hkzScheme.isLeaf x = false := by
      unfold hkzScheme; dsimp only; rw [hnotleaf, hnr]
      have hnotle : ¬ n ≤ x.start := by omega
      simp [hnotle]
    -- Helper: construct the loop from `phase = 1` (leaf + final recursive call + done).
    have htail_loop : ∀ (B1 : List (List ℤ)) (it : ℕ),
        it ≤ n →
        B1.length = n → (∀ r ∈ B1, r.length = m) →
        LinearIndependent ℝ (realRowsOfList n m B1) →
        Submodule.span ℤ (Set.range (intRowsOfList n m B1)) =
          Submodule.span ℤ (Set.range (intRowsOfList n m B_root)) →
        (∀ j : Fin n, j.val < x.start → intRowsOfList n m B1 j = intRowsOfList n m x.basis j) →
        IsHKZFrom (realRowsOfList n m B1) (x.start + 1) →
        (∀ r : Fin n, ‖gramSchmidt ℝ (realRowsOfList n m B1) r‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * D) →
        (∀ r : Fin n, ‖realRowsOfList n m B1 r‖ ^ 2 ≤ Bcap) →
        (∀ h1 : x.start + 1 < n,
          ‖gramSchmidt ℝ (realRowsOfList n m B1) ⟨x.start, hstart⟩‖ ^ 2 ≤
            4 * ‖gramSchmidt ℝ (realRowsOfList n m B1) ⟨x.start + 1, h1⟩‖ ^ 2) →
        ∃ y : List (List ℤ), ∃ nT hT : ℕ,
          hkzScheme.Loop Inv x { phase := 1, iter := it, curBasis := B1 }
            { phase := 3, iter := it, curBasis := y } nT hT ∧
          nT ≤ 1 + (3 * Nat.factorial (k + 1) - 2) ∧ hT ≤ k ∧
          y.length = n ∧ (∀ r ∈ y, r.length = m) ∧
          (∀ j : Fin n, j.val < x.start → intRowsOfList n m y j = intRowsOfList n m x.basis j) ∧
          Submodule.span ℤ (Set.range (intRowsOfList n m y)) =
            Submodule.span ℤ (Set.range (intRowsOfList n m B_root)) ∧
          IsHKZFrom (realRowsOfList n m y) x.start ∧
          (∀ r : Fin n, ‖gramSchmidt ℝ (realRowsOfList n m y) r‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * D) ∧
          (∀ r : Fin n, ‖realRowsOfList n m y r‖ ^ 2 ≤ Bcap) := by
      intro B1 it hit h1len h1rlen h1li h1span h1pref h1hkz h1gs h1row h1cond
      let a1 : HKZAcc := { phase := 1, iter := it, curBasis := B1 }
      let cLeaf : HKZNode :=
        { isEnumLeaf := true, numRows := n, numCols := m, basis := B1, start := x.start }
      have hframe1 : Inv.frame x a1 :=
        ⟨hnr, hnc, hst_le, hlen, hrlen, hrow_bd, by dsimp only [a1]; omega, hit, h1len, h1rlen,
          h1row⟩
      have hnext1 : hkzScheme.next x a1 = some cLeaf := by
        unfold hkzScheme; dsimp only [a1, cLeaf]; rw [hnr, hnc]; rfl
      have hcLeaf_node : Inv.node cLeaf :=
        ⟨rfl, rfl, hst_le, h1len, h1rlen, h1li, h1span, fun r _ ↦ h1gs r, h1row,
          fun _ ↦ ⟨hstart, h1hkz, h1gs ⟨x.start, hstart⟩, h1cond⟩⟩
      have hcLeaf_is : hkzScheme.isLeaf cLeaf = true := rfl
      set B2 := sphereEnumInsertReduce n m x.start B1
      have hleaf_eq : hkzScheme.leaf cLeaf = B2 := rfl
      have hD_B1 : gramPrefixDet (realRowsOfList n m B1) n = D :=
        gramPrefixDet_eq_of_span_eq h1li h1span
      obtain ⟨h2len, h2rlen, h2pref1, _, h2span1, h2li, h2sred_st, h2short_st, h2gs, h2row⟩ :=
        sphereEnumInsertReduce_spec hstart B1 h1li hD_B1 hBcap
          (fun r _ ↦ h1gs r) (h1gs ⟨x.start, hstart⟩) (fun r _ ↦ h1row r)
      have h2span : Submodule.span ℤ (Set.range (intRowsOfList n m B2)) =
          Submodule.span ℤ (Set.range (intRowsOfList n m B_root)) := h2span1.trans h1span
      have h2pref : ∀ j : Fin n, j.val < x.start →
          intRowsOfList n m B2 j = intRowsOfList n m x.basis j :=
        fun j hj ↦ (h2pref1 j hj).trans (h1pref j hj)
      have hval2 : Inv.value B2 := ⟨h2len, h2rlen, h2row⟩
      have habs1 : hkzScheme.absorb x a1 B2 = { phase := 2, iter := it, curBasis := B2 } := rfl
      -- Phase 2: final recursive call at `x.start + 1`.
      let a2 : HKZAcc := { phase := 2, iter := it, curBasis := B2 }
      let cRec : HKZNode :=
        { isEnumLeaf := false, numRows := n, numCols := m, basis := B2, start := x.start + 1 }
      have hframe2 : Inv.frame x a2 :=
        ⟨hnr, hnc, hst_le, hlen, hrlen, hrow_bd, by dsimp only [a2]; omega, hit, h2len, h2rlen,
          h2row⟩
      have hnext2 : hkzScheme.next x a2 = some cRec := by
        unfold hkzScheme; dsimp only [a2, cRec]; rw [hnr, hnc]; rfl
      have hcRec_node : Inv.node cRec :=
        ⟨rfl, rfl, by dsimp only [cRec]; omega, h2len, h2rlen, h2li, h2span, fun r _ ↦ h2gs r,
          h2row, fun h ↦ by cases h⟩
      obtain ⟨y, nR, hR, hevalR, hnR_le, hhR_le, hylen, hyrlen, hypref2, hyspan, hyhkz, hygs,
          hyrow⟩ :=
        ih cRec rfl rfl rfl (by dsimp only [cRec]; omega) hcRec_node
      have habs2 : hkzScheme.absorb x a2 y = { phase := 3, iter := it, curBasis := y } := rfl
      have hnext3 : hkzScheme.next x { phase := 3, iter := it, curBasis := y } = none := rfl
      have hloop2 : hkzScheme.Loop Inv x a2 { phase := 3, iter := it, curBasis := y } (nR + 0)
          (max hR 0) :=
        Scheme.Loop.child hframe2 hnext2 hevalR (by rw [habs2]; exact Scheme.Loop.done hnext3)
      have hloop1 : hkzScheme.Loop Inv x a1 { phase := 3, iter := it, curBasis := y }
          (1 + (nR + 0)) (max 0 (max hR 0)) :=
        Scheme.Loop.child hframe1 hnext1
          (Scheme.Eval.leaf hcLeaf_node hcLeaf_is (by rwa [hleaf_eq]))
          (by rw [hleaf_eq, habs1]; exact hloop2)
      -- Combine row `x.start` (from `B2`) with suffix `x.start + 1` (from `y`).
      have hypref : ∀ j : Fin n, j.val < x.start →
          intRowsOfList n m y j = intRowsOfList n m x.basis j :=
        fun j hj ↦ (hypref2 j (by dsimp only [cRec]; omega)).trans (h2pref j hj)
      have hy_pref2R : ∀ j : Fin n, j.val < x.start + 1 →
          realRowsOfList n m y j = realRowsOfList n m B2 j := fun j hj ↦ by
        simp only [realRowsOfList_apply, hypref2 j (by dsimp only [cRec]; omega)]; rfl
      have hy_gs_st : gramSchmidt ℝ (realRowsOfList n m y) ⟨x.start, hstart⟩ =
          gramSchmidt ℝ (realRowsOfList n m B2) ⟨x.start, hstart⟩ :=
        gramSchmidt_eq_of_prefix_eq hy_pref2R ⟨x.start, hstart⟩ (by dsimp only; omega)
      have hy_hkz_start : IsHKZFrom (realRowsOfList n m y) x.start := by
        refine ⟨hyhkz.1, fun i j hi hji ↦ ?_, fun i hi z hz ↦ ?_⟩
        · by_cases hige : x.start + 1 ≤ i.val
          · exact hyhkz.2.1 i j hige hji
          · have hieq : i = ⟨x.start, hstart⟩ := Fin.ext (by dsimp only; omega)
            subst hieq
            have hcoeff : gramSchmidtCoeff ℝ (realRowsOfList n m y) ⟨x.start, hstart⟩ j =
                gramSchmidtCoeff ℝ (realRowsOfList n m B2) ⟨x.start, hstart⟩ j := by
              unfold gramSchmidtCoeff
              have hjlt : j.val < x.start := Fin.lt_def.mp hji
              rw [hy_pref2R ⟨x.start, hstart⟩ (by dsimp only; omega),
                gramSchmidt_eq_of_prefix_eq hy_pref2R j (by omega)]
            rw [hcoeff]; exact h2sred_st j hji
        · by_cases hige : x.start + 1 ≤ i.val
          · exact hyhkz.2.2 i hige z hz
          · have hieq : i = ⟨x.start, hstart⟩ := Fin.ext (by dsimp only; omega)
            subst hieq
            have hiff := projected_shortest_iff_of_span_eq (b := intRowsOfList n m B2)
              (b' := intRowsOfList n m y) hstart h2li hyhkz.1
              (fun j hj ↦ hypref2 j (by dsimp only [cRec]; omega)) (by rw [hyspan, h2span])
            have hz' : ∃ s : Fin n, x.start ≤ s.val ∧ z s ≠ 0 := by
              obtain ⟨s, hs1, hs2⟩ := hz; exact ⟨s, Fin.le_def.mp hs1, hs2⟩
            exact (hiff.mpr fun w hw ↦ by
              change ‖gramSchmidt ℝ (realRowsOfList n m y) ⟨x.start, hstart⟩‖ ^ 2 ≤
                projNormSq (realRowsOfList n m B2) x.start w
              rw [hy_gs_st]; exact h2short_st w hw) z hz'
      refine ⟨y, 1 + (nR + 0), max 0 (max hR 0), hloop1, by omega, by omega,
        hylen, hyrlen, hypref, hyspan, hy_hkz_start, hygs, hyrow⟩
    -- Phase 0 swap loop by downward induction on `rem = (k + 1) - it` (`it ≤ k`).
    have hphase0 : ∀ rem : ℕ, ∀ it : ℕ, ∀ Bcur : List (List ℤ),
        it + rem = k + 1 → 1 ≤ rem →
        Bcur.length = n → (∀ r ∈ Bcur, r.length = m) →
        LinearIndependent ℝ (realRowsOfList n m Bcur) →
        Submodule.span ℤ (Set.range (intRowsOfList n m Bcur)) =
          Submodule.span ℤ (Set.range (intRowsOfList n m B_root)) →
        (∀ j : Fin n, j.val < x.start → intRowsOfList n m Bcur j = intRowsOfList n m x.basis j) →
        (∀ r : Fin n, r.val ≤ x.start →
          ‖gramSchmidt ℝ (realRowsOfList n m Bcur) r‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * D) →
        (∀ r : Fin n, ‖realRowsOfList n m Bcur r‖ ^ 2 ≤ Bcap) →
        (∀ z : Fin n → ℤ, (∃ s : Fin n, x.start ≤ s.val ∧ z s ≠ 0) →
          ‖gramSchmidt ℝ (realRowsOfList n m Bcur) ⟨x.start, hstart⟩‖ ^ 2 ≤
            (1 / 2 : ℝ) ^ it * (2 : ℝ) ^ k * projNormSq (realRowsOfList n m x.basis) x.start z) →
        ∃ y : List (List ℤ), ∃ itF : ℕ, ∃ nL hL : ℕ,
          hkzScheme.Loop Inv x { phase := 0, iter := it, curBasis := Bcur }
            { phase := 3, iter := itF, curBasis := y } nL hL ∧
          nL ≤ (rem + 1) * (3 * Nat.factorial (k + 1) - 2) + 1 ∧ hL ≤ k ∧
          y.length = n ∧ (∀ r ∈ y, r.length = m) ∧
          (∀ j : Fin n, j.val < x.start → intRowsOfList n m y j = intRowsOfList n m x.basis j) ∧
          Submodule.span ℤ (Set.range (intRowsOfList n m y)) =
            Submodule.span ℤ (Set.range (intRowsOfList n m B_root)) ∧
          IsHKZFrom (realRowsOfList n m y) x.start ∧
          (∀ r : Fin n, ‖gramSchmidt ℝ (realRowsOfList n m y) r‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * D) ∧
          (∀ r : Fin n, ‖realRowsOfList n m y r‖ ^ 2 ≤ Bcap) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ h1; omega
      | succ rem' ih_rem =>
        intro it Bcur hitrem _ hclen hcrlen hcli hcspan hcpref hcgs hcrow hcpot
        let a0 : HKZAcc := { phase := 0, iter := it, curBasis := Bcur }
        let cRec : HKZNode :=
          { isEnumLeaf := false, numRows := n, numCols := m, basis := Bcur, start := x.start + 1 }
        have hframe0 : Inv.frame x a0 :=
          ⟨hnr, hnc, hst_le, hlen, hrlen, hrow_bd, by dsimp only [a0]; omega,
            by dsimp only [a0]; omega, hclen, hcrlen, hcrow⟩
        have hnext0 : hkzScheme.next x a0 = some cRec := by
          unfold hkzScheme; dsimp only [a0, cRec]; rw [hnr, hnc]; rfl
        have hcRec_node : Inv.node cRec :=
          ⟨rfl, rfl, by dsimp only [cRec]; omega, hclen, hcrlen, hcli, hcspan,
            fun r hr ↦ hcgs r (by dsimp only [cRec] at hr; omega), hcrow, fun h ↦ by cases h⟩
        obtain ⟨Brec, nR, hR, hevalR, hnR_le, hhR_le, hblen, hbrlen, hbprefC, hbspan, hbhkz,
            hbgs, hbrow⟩ :=
          ih cRec rfl rfl rfl (by dsimp only [cRec]; omega) hcRec_node
        have hbpref : ∀ j : Fin n, j.val < x.start →
            intRowsOfList n m Brec j = intRowsOfList n m x.basis j :=
          fun j hj ↦ (hbprefC j (by dsimp only [cRec]; omega)).trans (hcpref j hj)
        have hb_gs_start : gramSchmidt ℝ (realRowsOfList n m Brec) ⟨x.start, hstart⟩ =
            gramSchmidt ℝ (realRowsOfList n m Bcur) ⟨x.start, hstart⟩ :=
          gramSchmidt_eq_of_prefix_eq (start := x.start + 1)
            (fun j hj ↦ by
              simp only [realRowsOfList_apply, hbprefC j (by dsimp only [cRec]; omega)]; rfl)
            ⟨x.start, hstart⟩ (by dsimp only; omega)
        set lamSq := gsNormSqList n m (gsList n m Brec)
        have hlam_spec : ∀ r : Fin n, ((lamSq.getD r.val 0 : ℚ) : ℝ) =
            ‖gramSchmidt ℝ (realRowsOfList n m Brec) r‖ ^ 2 := gsNormSqList_spec hbhkz.1
        by_cases hcond_sw : x.start + 1 < n ∧ it + 1 < n - x.start ∧
            4 * lamSq.getD (x.start + 1) 0 < lamSq.getD x.start 0
        · obtain ⟨h1, hit1, hltQ⟩ := hcond_sw
          have hrem'_pos : 1 ≤ rem' := by omega
          have habs0 : hkzScheme.absorb x a0 Brec =
              { phase := 0, iter := it + 1, curBasis := swapRows Brec x.start (x.start + 1) } := by
            unfold hkzScheme; dsimp only [a0]
            rw [hnr, hnc]
            have h1' : decide (x.start + 1 < n) = true := decide_eq_true h1
            have h2' : decide (it + 1 < n - x.start) = true := decide_eq_true hit1
            have h3' : decide (4 * lamSq.getD (x.start + 1) 0 < lamSq.getD x.start 0) = true :=
              decide_eq_true hltQ
            change (if decide (0 = 0) = true then
                if (decide (x.start + 1 < n) && decide (it + 1 < n - x.start) &&
                    decide (4 * lamSq.getD (x.start + 1) 0 < lamSq.getD x.start 0)) = true then
                  (HKZAcc.mk 0 (it + 1) (swapRows Brec x.start (x.start + 1)))
                else (HKZAcc.mk 1 it Brec)
              else _) = _
            simp only [decide_true, h1', h2', h3', Bool.and_true, ↓reduceIte]
          set Bsw := swapRows Brec x.start (x.start + 1)
          obtain ⟨hswlen, hswrlen, hswint, hswreal⟩ :=
            swapRows_spec hstart h1 (by omega) hblen hbrlen
          have hswli : LinearIndependent ℝ (realRowsOfList n m Bsw) := by
            rw [hswreal]
            exact hbhkz.1.comp _ (Equiv.injective _)
          have hswspan : Submodule.span ℤ (Set.range (intRowsOfList n m Bsw)) =
              Submodule.span ℤ (Set.range (intRowsOfList n m B_root)) := by
            rw [hswint, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hbspan]
          have hswpref : ∀ j : Fin n, j.val < x.start →
              intRowsOfList n m Bsw j = intRowsOfList n m x.basis j := by
            intro j hj
            rw [hswint, Function.comp_apply,
              Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
                (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)]
            exact hbpref j hj
          have hltR : 4 * ‖gramSchmidt ℝ (realRowsOfList n m Brec) ⟨x.start + 1, h1⟩‖ ^ 2 <
              ‖gramSchmidt ℝ (realRowsOfList n m Brec) ⟨x.start, hstart⟩‖ ^ 2 := by
            have h1' : (4 : ℝ) * ((lamSq.getD (x.start + 1) 0 : ℚ) : ℝ) <
                ((lamSq.getD x.start 0 : ℚ) : ℝ) := by exact_mod_cast hltQ
            rwa [hlam_spec ⟨x.start + 1, h1⟩, hlam_spec ⟨x.start, hstart⟩] at h1'
          have hμ_le : |gramSchmidtCoeff ℝ (realRowsOfList n m Brec)
              ⟨x.start + 1, h1⟩ ⟨x.start, hstart⟩| ≤ 1 / 2 :=
            hbhkz.2.1 ⟨x.start + 1, h1⟩ ⟨x.start, hstart⟩ le_rfl
              (Fin.lt_def.mpr (by dsimp only; omega))
          have hμ_sq : gramSchmidtCoeff ℝ (realRowsOfList n m Brec)
              ⟨x.start + 1, h1⟩ ⟨x.start, hstart⟩ ^ 2 ≤ 1 / 4 := by
            have := abs_le.mp hμ_le; nlinarith
          have hsw_half : ‖gramSchmidt ℝ (realRowsOfList n m Bsw) ⟨x.start, hstart⟩‖ ^ 2 <
              (1 / 2 : ℝ) * ‖gramSchmidt ℝ (realRowsOfList n m Brec) ⟨x.start, hstart⟩‖ ^ 2 := by
            rw [hswreal, norm_sq_gramSchmidt_swap_adj (i := ⟨x.start, hstart⟩)
              (j := ⟨x.start + 1, h1⟩) rfl]
            nlinarith [sq_nonneg ‖gramSchmidt ℝ (realRowsOfList n m Brec) ⟨x.start, hstart⟩‖]
          have hswgs : ∀ r : Fin n, r.val ≤ x.start →
              ‖gramSchmidt ℝ (realRowsOfList n m Bsw) r‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * D := by
            intro r hr
            by_cases hrlt : r.val < x.start
            · rw [hswreal, gramSchmidt_swap_of_lt (i := ⟨x.start, hstart⟩) (j := ⟨x.start + 1, h1⟩)
                rfl (Fin.lt_def.mpr hrlt)]
              exact hbgs r
            · have hreq : r = ⟨x.start, hstart⟩ := Fin.ext (by dsimp only; omega)
              subst hreq
              have hle := hbgs ⟨x.start, hstart⟩
              have hnn : 0 ≤ ‖gramSchmidt ℝ (realRowsOfList n m Brec) ⟨x.start, hstart⟩‖ ^ 2 :=
                sq_nonneg _
              linarith
          have hswrow : ∀ r : Fin n, ‖realRowsOfList n m Bsw r‖ ^ 2 ≤ Bcap := by
            intro r; rw [hswreal, Function.comp_apply]; exact hbrow _
          have hswpot : ∀ z : Fin n → ℤ, (∃ s : Fin n, x.start ≤ s.val ∧ z s ≠ 0) →
              ‖gramSchmidt ℝ (realRowsOfList n m Bsw) ⟨x.start, hstart⟩‖ ^ 2 ≤
                (1 / 2 : ℝ) ^ (it + 1) * (2 : ℝ) ^ k *
                  projNormSq (realRowsOfList n m x.basis) x.start z := by
            intro z hz
            have h1' := hcpot z hz
            rw [← hb_gs_start] at h1'
            have hpow : (1 / 2 : ℝ) ^ (it + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ it := by
              rw [pow_succ']
            rw [hpow]; nlinarith
          obtain ⟨y, itF, nRest, hRest, hloopRest, hnRest_le, hhRest_le, hylen, hyrlen, hypref,
              hyspan, hyhkz, hygs, hyrow⟩ :=
            ih_rem (it + 1) Bsw (by omega) hrem'_pos hswlen hswrlen hswli hswspan hswpref
              hswgs hswrow hswpot
          have hloopFull : hkzScheme.Loop Inv x a0 { phase := 3, iter := itF, curBasis := y }
              (nR + nRest) (max hR hRest) :=
            Scheme.Loop.child hframe0 hnext0 hevalR (by rw [habs0]; exact hloopRest)
          have hcnt_le : nR + nRest ≤ (rem' + 1 + 1) * (3 * Nat.factorial (k + 1) - 2) + 1 := by
            have hmul : (rem' + 1 + 1) * (3 * Nat.factorial (k + 1) - 2) =
                (3 * Nat.factorial (k + 1) - 2) + (rem' + 1) * (3 * Nat.factorial (k + 1) - 2) := by
              ring
            omega
          exact ⟨y, itF, nR + nRest, max hR hRest, hloopFull, hcnt_le, max_le hhR_le hhRest_le,
            hylen, hyrlen, hypref, hyspan, hyhkz, hygs, hyrow⟩
        · -- Exit phase 0 to phase 1!
          have habs0 : hkzScheme.absorb x a0 Brec =
              { phase := 1, iter := it, curBasis := Brec } := by
            unfold hkzScheme; dsimp only [a0]
            rw [hnr, hnc]
            have hfalse : (decide (x.start + 1 < n) && decide (it + 1 < n - x.start) &&
                decide (4 * lamSq.getD (x.start + 1) 0 < lamSq.getD x.start 0)) = false := by
              rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]
              by_cases h1 : x.start + 1 < n
              · by_cases h2 : it + 1 < n - x.start
                · right; exact decide_eq_false fun h3 ↦ hcond_sw ⟨h1, h2, h3⟩
                · left; right; exact decide_eq_false h2
              · left; left; exact decide_eq_false h1
            change (if decide (0 = 0) = true then
                if (decide (x.start + 1 < n) && decide (it + 1 < n - x.start) &&
                    decide (4 * lamSq.getD (x.start + 1) 0 < lamSq.getD x.start 0)) = true then
                  (HKZAcc.mk 0 (it + 1) (swapRows Brec x.start (x.start + 1)))
                else (HKZAcc.mk 1 it Brec)
              else _) = _
            simp only [decide_true, hfalse, Bool.false_eq_true, ↓reduceIte]
          -- Prove Kannan's exit inequality `‖Brec*_start‖² ≤ 4 ‖Brec*_{start+1}‖²` unconditionally!
          have hcond_exit : ∀ h1 : x.start + 1 < n,
              ‖gramSchmidt ℝ (realRowsOfList n m Brec) ⟨x.start, hstart⟩‖ ^ 2 ≤
                4 * ‖gramSchmidt ℝ (realRowsOfList n m Brec) ⟨x.start + 1, h1⟩‖ ^ 2 := by
            intro h1
            by_cases hit1 : it + 1 < n - x.start
            · have hnotlt : ¬ 4 * lamSq.getD (x.start + 1) 0 < lamSq.getD x.start 0 :=
                fun h3 ↦ hcond_sw ⟨h1, hit1, h3⟩
              have hleQ : lamSq.getD x.start 0 ≤ 4 * lamSq.getD (x.start + 1) 0 := not_lt.mp hnotlt
              have hleR : ((lamSq.getD x.start 0 : ℚ) : ℝ) ≤
                  (4 : ℝ) * ((lamSq.getD (x.start + 1) 0 : ℚ) : ℝ) := by exact_mod_cast hleQ
              rwa [hlam_spec ⟨x.start, hstart⟩, hlam_spec ⟨x.start + 1, h1⟩] at hleR
            · -- At `it = k`, `(1/2)^k * 2^k = 1`, so `‖Brec*_start‖² ≤ λ₁²`, making
              -- `4 * ‖Brec*_{start+1}‖² < ‖Brec*_start‖²` impossible!
              have hit_eq : it = k := by omega
              by_contra hgt
              push Not at hgt
              have hμ_le : |gramSchmidtCoeff ℝ (realRowsOfList n m Brec)
                  ⟨x.start + 1, h1⟩ ⟨x.start, hstart⟩| ≤ 1 / 2 :=
                hbhkz.2.1 ⟨x.start + 1, h1⟩ ⟨x.start, hstart⟩ le_rfl
                  (Fin.lt_def.mpr (by dsimp only; omega))
              have hμ_sq : gramSchmidtCoeff ℝ (realRowsOfList n m Brec)
                  ⟨x.start + 1, h1⟩ ⟨x.start, hstart⟩ ^ 2 ≤ 1 / 4 := by
                have := abs_le.mp hμ_le; nlinarith
              obtain ⟨zX, hzX_nz, hzX_eq⟩ := exists_projNormSq_eq_of_span_eq
                (b := intRowsOfList n m Brec) (b' := intRowsOfList n m x.basis)
                hbhkz.1 hli (fun j hj ↦ (hbpref j hj).symm) (by rw [hspan, hbspan])
                (Pi.single ⟨x.start + 1, h1⟩ 1) ⟨⟨x.start + 1, h1⟩, by dsimp only; omega, by simp⟩
              have hpot := hcpot zX hzX_nz
              have hzX_eq' : projNormSq (realRowsOfList n m x.basis) x.start zX =
                  projNormSq (realRowsOfList n m Brec) x.start
                    (Pi.single ⟨x.start + 1, h1⟩ 1) := hzX_eq
              rw [← hb_gs_start, hit_eq, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow,
                one_mul, hzX_eq', projNormSq_single_succ (realRowsOfList n m Brec) h1] at hpot
              have hpos : 0 < ‖gramSchmidt ℝ (realRowsOfList n m Brec) ⟨x.start, hstart⟩‖ ^ 2 :=
                sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero ⟨x.start, hstart⟩ hbhkz.1))
              nlinarith
          obtain ⟨y, nT, hT, hloopT, hnT_le, hhT_le, hylen, hyrlen, hypref, hyspan, hyhkz,
              hygs, hyrow⟩ :=
            htail_loop Brec it (by omega) hblen hbrlen hbhkz.1 hbspan hbpref hbhkz hbgs hbrow
              hcond_exit
          have hloopFull : hkzScheme.Loop Inv x a0 { phase := 3, iter := it, curBasis := y }
              (nR + nT) (max hR hT) :=
            Scheme.Loop.child hframe0 hnext0 hevalR (by rw [habs0]; exact hloopT)
          have hcnt_le : nR + nT ≤ (rem' + 1 + 1) * (3 * Nat.factorial (k + 1) - 2) + 1 := by
            have h2le : 2 ≤ rem' + 1 + 1 := by omega
            have hmul := Nat.mul_le_mul_right (3 * Nat.factorial (k + 1) - 2) h2le
            omega
          exact ⟨y, it, nR + nT, max hR hT, hloopFull, hcnt_le, max_le hhR_le hhT_le,
            hylen, hyrlen, hypref, hyspan, hyhkz, hygs, hyrow⟩
    -- Initialize `B0 = lllListFrom n m x.basis x.start` and invoke `hphase0 (k + 1) 0 B0`.
    set B0 := lllListFrom n m x.basis x.start
    have hlll0 := lllListFrom_spec (n := n) (m := m) x.basis x.start hli
    change B0.length = n ∧ (∀ r ∈ B0, r.length = m) ∧
      LinearIndependent ℝ (realRowsOfList n m B0) ∧
      Submodule.span ℤ (Set.range (intRowsOfList n m B0)) =
        Submodule.span ℤ (Set.range (intRowsOfList n m x.basis)) ∧
      (∀ i : Fin n, i.val < x.start → intRowsOfList n m B0 i = intRowsOfList n m x.basis i) ∧
      (∀ i j : Fin n, x.start ≤ i.val → j < i →
        |gramSchmidtCoeff ℝ (realRowsOfList n m B0) i j| ≤ 1 / 2) ∧
      (∀ i j : Fin n, x.start ≤ i.val → j.val = i.val + 1 →
        ExchangeCondAt (3 / 4) (realRowsOfList n m B0) i j) at hlll0
    obtain ⟨h0len, h0rlen, h0li, h0spanX, h0pref, h0sred, h0ex⟩ := hlll0
    have h0span : Submodule.span ℤ (Set.range (intRowsOfList n m B0)) =
        Submodule.span ℤ (Set.range (intRowsOfList n m B_root)) := h0spanX.trans hspan
    have hD_B0 : gramPrefixDet (realRowsOfList n m B0) n = D :=
      gramPrefixDet_eq_of_span_eq h0li h0span
    have h0prefR : ∀ i : Fin n, i.val < x.start →
        realRowsOfList n m B0 i = realRowsOfList n m x.basis i :=
      fun i hi ↦ by simp only [realRowsOfList_apply, h0pref i hi]
    have h0gs : ∀ r : Fin n,
        ‖gramSchmidt ℝ (realRowsOfList n m B0) r‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * D := by
      intro r
      by_cases hrlt : r.val < x.start
      · rw [gramSchmidt_eq_of_prefix_eq h0prefR r hrlt]; exact hpref_gs r hrlt
      · have hbd := lll_suffix_gs_norm_sq_le_det_sq (start := x.start) h0li
          (hasIntegralGram_realRowsOfList n m B0) h0sred
          (fun i hi hige ↦ exchangeCondAt_expanded rfl (h0ex i ⟨i.val + 1, hi⟩ hige rfl))
          r (by omega)
        rwa [hD_B0] at hbd
    have h0row : ∀ r : Fin n, ‖realRowsOfList n m B0 r‖ ^ 2 ≤ Bcap := by
      intro r
      by_cases hrlt : r.val < x.start
      · rw [h0prefR r hrlt]; exact hrow_bd r
      · exact (norm_sq_le_of_sizeReduced_and_gs_le hD_nn r
          (fun j hj ↦ h0sred r j (by omega) hj) (fun s _ ↦ h0gs s)).trans hBcap
    have h0pot : ∀ z : Fin n → ℤ, (∃ s : Fin n, x.start ≤ s.val ∧ z s ≠ 0) →
        ‖gramSchmidt ℝ (realRowsOfList n m B0) ⟨x.start, hstart⟩‖ ^ 2 ≤
          (1 / 2 : ℝ) ^ 0 * (2 : ℝ) ^ k * projNormSq (realRowsOfList n m x.basis) x.start z := by
      intro z hz
      obtain ⟨z0, hz0_nz, hz0_eq⟩ := exists_projNormSq_eq_of_span_eq
        (b := intRowsOfList n m x.basis) (b' := intRowsOfList n m B0)
        hli h0li h0pref h0spanX z hz
      have h1 := lll_first_norm_sq_le_two_pow_mul_projNormSq hstart h0sred
        (fun i hi hige ↦ exchangeCondAt_expanded rfl (h0ex i ⟨i.val + 1, hi⟩ hige rfl))
        z0 hz0_nz
      have hk_eq : n - 1 - x.start = k := by omega
      change projNormSq (realRowsOfList n m B0) x.start z0 =
        projNormSq (realRowsOfList n m x.basis) x.start z at hz0_eq
      rw [hk_eq, hz0_eq] at h1
      simpa using h1
    obtain ⟨y, itF, nL, hL, hloop, hnL_le, hhL_le, hylen, hyrlen, hypref, hyspan, hyhkz,
        hygs, hyrow⟩ :=
      hphase0 (k + 1) 0 B0 (by omega) (by omega) h0len h0rlen h0li h0span h0pref
        (fun r _ ↦ h0gs r) h0row h0pot
    have hstart_eq : hkzScheme.start x = { phase := 0, iter := 0, curBasis := B0 } := by
      unfold hkzScheme; dsimp only [B0]; rw [hnr, hnc]
    have hvalY : Inv.value (hkzScheme.finish x { phase := 3, iter := itF, curBasis := y }) :=
      ⟨hylen, hyrlen, hyrow⟩
    have heval : hkzScheme.Eval Inv x y (nL + 1) (hL + 1) :=
      Scheme.Eval.call hnode hnot_isLeaf (by rw [hstart_eq]; exact hloop) hvalY
    have hfact_step : (k + 1 + 1) * (3 * Nat.factorial (k + 1) - 2) + 2 ≤
        3 * Nat.factorial (k + 1 + 1) - 2 := by
      have hfac_pos : 1 ≤ Nat.factorial (k + 1) := Nat.factorial_pos (k + 1)
      have hfac_succ : Nat.factorial (k + 1 + 1) = (k + 2) * Nat.factorial (k + 1) :=
        Nat.factorial_succ (k + 1)
      zify [show 2 ≤ 3 * Nat.factorial (k + 1) by omega,
            show 2 ≤ 3 * Nat.factorial (k + 1 + 1) by
              rw [hfac_succ]; nlinarith]
      rw [hfac_succ]; push_cast; nlinarith
    exact ⟨y, nL + 1, hL + 1, heval, by omega, by omega,
      hylen, hyrlen, hypref, hyspan, hyhkz, hygs, hyrow⟩

/-- **Complete correctness of `hkzReduce`**: for any linearly independent `n × m` integer basis
`B`, `hkzReduce n m B` returns an HKZ-reduced basis of `span_ℤ(B)` with uniform depth-independent
Gram–Schmidt and row-norm bounds. -/
theorem hkzReduce_spec {n m : ℕ} (B : List (List ℤ))
    (hli : LinearIndependent ℝ (realRowsOfList n m B)) :
    let B' := hkzReduce n m B
    B'.length = n ∧ (∀ r ∈ B', r.length = m) ∧
    Submodule.span ℤ (Set.range (intRowsOfList n m B')) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B)) ∧
    IsHKZ (realRowsOfList n m B') ∧
    (∀ r : Fin n, ‖gramSchmidt ℝ (realRowsOfList n m B') r‖ ^ 2 ≤
      (2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B) n) ∧
    (∀ r : Fin n, ‖realRowsOfList n m B' r‖ ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B) n) +
        ∑ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2) := by
  dsimp only
  set Bcap : ℝ :=
    ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B) n) +
      ∑ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2
  have hBcap : ((n + 1 : ℕ) : ℝ) *
      ((2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B) n) ≤ Bcap := by
    dsimp only [Bcap]
    have : 0 ≤ ∑ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hroot_node : (hkzInvariant n m B Bcap).node (hkzRoot (n, m, B)) := by
    obtain ⟨hnd1, hnd2⟩ := normIntMat_dims n m B
    refine ⟨rfl, rfl, Nat.zero_le n, hnd1, hnd2, ?_, ?_,
      fun r hr ↦ by dsimp only [hkzRoot] at hr; omega, fun r ↦ ?_, fun h ↦ by cases h⟩
    · simpa [hkzRoot, realRowsOfList_normIntMat] using hli
    · simp [hkzRoot, intRowsOfList_normIntMat]
    · simp only [hkzRoot, realRowsOfList_normIntMat]
      have h1 : ‖realRowsOfList n m B r‖ ^ 2 ≤ ∑ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2 :=
        Finset.single_le_sum (f := fun s : Fin n ↦ ‖realRowsOfList n m B s‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
      have h2 : (1 : ℝ) ≤ gramPrefixDet (realRowsOfList n m B) n :=
        one_le_gramPrefixDet hli (hasIntegralGram_realRowsOfList n m B) le_rfl
      have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B) n) := by positivity
      dsimp only [Bcap]; linarith
  obtain ⟨y, N, H, heval, hN_le, _, hylen, hyrlen, _, hyspan, hyhkz, hygs, hyrow⟩ :=
    hkzScheme_eval hBcap n (hkzRoot (n, m, B)) rfl rfl rfl (by simp [hkzRoot]) hroot_node
  have hfuel : 2 * N - 1 ≤ hkzFuel n := by unfold hkzFuel; omega
  have hrun : hkzScheme.run (fun p : ℕ × ℕ × List (List ℤ) ↦ hkzFuel p.1) hkzRoot (n, m, B) =
      some y :=
    Scheme.run_eq_some heval hfuel
  have hred_eq : hkzReduce n m B = y := by unfold hkzReduce; rw [hrun]; rfl
  rw [hred_eq]
  exact ⟨hylen, hyrlen, hyspan, hyhkz, hygs, hyrow⟩

end HKZStackScheme

end Papers.arxiv_2409_03681
