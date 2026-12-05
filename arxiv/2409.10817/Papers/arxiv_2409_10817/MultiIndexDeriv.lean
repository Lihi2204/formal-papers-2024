module

public import PaperLib.Data.Finset.MultiIndex
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Multi-Index Partial Derivatives and Leibniz Rule

This module provides multi-index differential operators on `TauCeti.CoordinateSpace d` for the
formalization of Masato Hoshino's *"A note on the Taylor estimates of iterated paraproducts"*
(`arXiv:2409.10817v1`):

* `multiIndexToWord`: canonical coordinate word of length `|k|` representing `k : MultiIndex d`.
* `partialDeriv`: iterated coordinate partial derivative $\partial^k f$ indexed by `MultiIndex d`.
* `partialDeriv_add_right`: commutativity and composition $\partial^{k_1 + k_2} f =
  \partial^{k_1} (\partial^{k_2} f)$ for $C^{|k_1| + |k_2|}$ functions.
* `partialDeriv_mul`: multi-index Leibniz rule for products in a normed commutative algebra.
-/

@[expose] public section

noncomputable section

open Finset TauCeti
open scoped ContDiff

namespace Papers.arxiv_2409_10817

section MultiIndexWord

variable {d : ℕ}

private theorem sum_map_finRange {n : ℕ} (g : Fin n → ℕ) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (g 0 + ·) (ih fun i ↦ g i.succ)

/-- Canonical coordinate word of length `|k|` representing `k : MultiIndex d`. -/
def multiIndexToWord (k : MultiIndex d) : List (Fin d) :=
  (List.finRange d).flatMap fun i ↦ List.replicate (k i) i

/-- Number of occurrences of coordinate `i` in `multiIndexToWord k` is `k i`. -/
@[simp]
theorem count_multiIndexToWord (k : MultiIndex d) (i : Fin d) :
    (multiIndexToWord k).count i = k i := by
  rw [multiIndexToWord, List.count_flatMap]
  have h1 : ∀ a : Fin d, (List.replicate (k a) a).count i = if a = i then k i else 0 := by
    intro a
    rw [List.count_replicate]
    by_cases ha : a = i
    · subst ha; simp
    · simp [ha]
  simp only [Function.comp_def, h1]
  rw [sum_map_finRange (fun a ↦ if a = i then k i else 0)]
  simp

/-- Length of `multiIndexToWord k` equals `k.degree`. -/
@[simp]
theorem length_multiIndexToWord (k : MultiIndex d) :
    (multiIndexToWord k).length = k.degree := by
  rw [multiIndexToWord, List.length_flatMap]
  have hlen :
      (List.finRange d).map (fun x : Fin d ↦ (List.replicate (k x) x).length) =
        (List.finRange d).map (fun x : Fin d ↦ k x) :=
    List.map_congr_left fun x _ ↦ List.length_replicate
  rw [hlen, sum_map_finRange, MultiIndex.degree_def]

/-- `multiIndexToWord (k₁ + k₂)` is a permutation of `multiIndexToWord k₁ ++ multiIndexToWord k₂`.
-/
theorem perm_multiIndexToWord_add (k₁ k₂ : MultiIndex d) :
    (multiIndexToWord (k₁ + k₂)).Perm (multiIndexToWord k₁ ++ multiIndexToWord k₂) := by
  rw [List.perm_iff_count]
  intro i
  simp [List.count_append, Pi.add_apply]

/-- `multiIndexToWord (Pi.single i 1)` equals the singleton word `[i]`. -/
@[simp]
theorem multiIndexToWord_single_one (i : Fin d) :
    multiIndexToWord (Pi.single i 1 : MultiIndex d) = [i] := by
  have hperm : (multiIndexToWord (Pi.single i 1 : MultiIndex d)).Perm [i] := by
    rw [List.perm_iff_count]
    intro j
    rw [count_multiIndexToWord, List.count_cons, List.count_nil]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  exact List.perm_singleton.1 hperm

end MultiIndexWord

section PartialDeriv

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multi-index partial derivative $\partial^k f$ along `multiIndexToWord k`. -/
def partialDeriv (k : MultiIndex d) (f : CoordinateSpace d → F) : CoordinateSpace d → F :=
  TauCeti.coordinateDeriv (multiIndexToWord k) f

/-- Definition unfolding for `partialDeriv`. -/
theorem partialDeriv_def (k : MultiIndex d) (f : CoordinateSpace d → F) :
    partialDeriv k f = TauCeti.coordinateDeriv (multiIndexToWord k) f :=
  rfl

/-- Zeroth partial derivative $\partial^0 f = f$. -/
@[simp]
theorem partialDeriv_zero (f : CoordinateSpace d → F) :
    partialDeriv (0 : MultiIndex d) f = f := by
  have h : multiIndexToWord (0 : MultiIndex d) = [] := by
    rw [← List.length_eq_zero_iff, length_multiIndexToWord, MultiIndex.degree_zero]
  rw [partialDeriv, h, TauCeti.coordinateDeriv_nil]

/-- First-order coordinate partial derivative $\partial^{e_i} f = \partial_i f$. -/
theorem partialDeriv_single (i : Fin d) (f : CoordinateSpace d → F) :
    partialDeriv (Pi.single i 1) f = TauCeti.coordinateDeriv [i] f := by
  rw [partialDeriv, multiIndexToWord_single_one]

private theorem coordinateDeriv_eq_iteratedFDeriv_cast (L : List (Fin d)) {m : ℕ}
    (hm : L.length = m) {f : CoordinateSpace d → F} (hf : ContDiff ℝ m f)
    (x : CoordinateSpace d) :
    TauCeti.coordinateDeriv L f x =
      iteratedFDeriv ℝ m f x fun i ↦ EuclideanSpace.single (L.get (Fin.cast hm.symm i)) 1 := by
  subst hm
  simpa using TauCeti.coordinateDeriv_eq_iteratedFDeriv L hf x

/-- `partialDeriv k f` equals `iteratedFDeriv` evaluated along `multiIndexToWord k`. -/
theorem partialDeriv_eq_iteratedFDeriv (k : MultiIndex d) {f : CoordinateSpace d → F}
    (hf : ContDiff ℝ k.degree f) (x : CoordinateSpace d) :
    partialDeriv k f x =
      iteratedFDeriv ℝ k.degree f x
        fun i ↦
          EuclideanSpace.single ((multiIndexToWord k).get (Fin.cast (by simp) i)) 1 :=
  coordinateDeriv_eq_iteratedFDeriv_cast (multiIndexToWord k) (length_multiIndexToWord k) hf x

/-- Smoothness of `partialDeriv k f` when `f` is `C^{m + |k|}`. -/
theorem contDiff_partialDeriv_of_le {N m : WithTop ℕ∞} {f : CoordinateSpace d → F}
    (hf : ContDiff ℝ N f) (k : MultiIndex d) (hm : m + k.degree ≤ N) :
    ContDiff ℝ m (partialDeriv k f) :=
  hf.coordinateDeriv_of_le (multiIndexToWord k) (by simpa using hm)

/-- Smoothness of `partialDeriv k f` for `C^∞` functions. -/
theorem contDiff_partialDeriv {f : CoordinateSpace d → F} (hf : ContDiff ℝ ∞ f)
    (k : MultiIndex d) : ContDiff ℝ ∞ (partialDeriv k f) :=
  hf.coordinateDeriv (multiIndexToWord k)

/-- Composition law $\partial^{k_1 + k_2} f = \partial^{k_1} (\partial^{k_2} f)$ for
$C^{|k_1| + |k_2|}$ functions. -/
theorem partialDeriv_add_right {k₁ k₂ : MultiIndex d} {f : CoordinateSpace d → F}
    (hf : ContDiff ℝ (k₁.degree + k₂.degree) f) :
    partialDeriv (k₁ + k₂) f = partialDeriv k₁ (partialDeriv k₂ f) := by
  rw [partialDeriv, partialDeriv, partialDeriv, ← TauCeti.coordinateDeriv_append]
  funext x
  rw [TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
    TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  exact congrFun (((perm_multiIndexToWord_add k₁ k₂).map _).iteratedFDerivAlong_eq
    (by simpa using hf) (by simp)) x

/-- `partialDeriv k` of a sum of `C^{|k|}` functions equals the sum of `partialDeriv k`. -/
theorem partialDeriv_add {f g : CoordinateSpace d → F} (k : MultiIndex d)
    (hf : ContDiff ℝ k.degree f) (hg : ContDiff ℝ k.degree g) :
    partialDeriv k (f + g) = partialDeriv k f + partialDeriv k g :=
  TauCeti.coordinateDeriv_add (multiIndexToWord k) (by simpa using hf) (by simpa using hg)

/-- `partialDeriv k` of a difference of `C^{|k|}` functions. -/
theorem partialDeriv_sub {f g : CoordinateSpace d → F} (k : MultiIndex d)
    (hf : ContDiff ℝ k.degree f) (hg : ContDiff ℝ k.degree g) :
    partialDeriv k (f - g) = partialDeriv k f - partialDeriv k g := by
  have hfg : (fun x ↦ f x - g x) + g = f := funext fun x ↦ sub_add_cancel (f x) (g x)
  have h2 := partialDeriv_add k (hf.sub hg) hg
  rw [hfg] at h2
  funext x
  have hx := congrFun h2 x
  simp only [Pi.add_apply] at hx
  exact eq_sub_of_add_eq hx.symm

/-- Scalar homogeneity of `partialDeriv k`. -/
@[simp]
theorem partialDeriv_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (k : MultiIndex d) (f : CoordinateSpace d → F) (c : 𝕜) :
    partialDeriv k (c • f) = c • partialDeriv k f :=
  TauCeti.coordinateDeriv_const_smul (multiIndexToWord k) f c

/-- Negation equivariance of `partialDeriv k`. -/
@[simp]
theorem partialDeriv_neg (k : MultiIndex d) (f : CoordinateSpace d → F) :
    partialDeriv k (-f) = -partialDeriv k f :=
  TauCeti.coordinateDeriv_neg (multiIndexToWord k) f

/-- Zero equivariance of `partialDeriv k`. -/
@[simp]
theorem partialDeriv_zero_fun (k : MultiIndex d) :
    partialDeriv k (0 : CoordinateSpace d → F) = 0 :=
  TauCeti.coordinateDeriv_zero (multiIndexToWord k)

/-- `partialDeriv k` of a finite sum of `C^{|k|}` functions. -/
theorem partialDeriv_sum {ι : Type*} (s : Finset ι) (k : MultiIndex d)
    {f : ι → CoordinateSpace d → F} (hf : ∀ i ∈ s, ContDiff ℝ k.degree (f i)) :
    partialDeriv k (∑ i ∈ s, f i) = ∑ i ∈ s, partialDeriv k (f i) :=
  TauCeti.coordinateDeriv_sum (multiIndexToWord k) (by simpa using hf)

/-- `partialDeriv k` of a constant vanishes when `k ≠ 0`. -/
theorem partialDeriv_const (c : F) {k : MultiIndex d} (hk : k ≠ 0) :
    partialDeriv k (fun _ : CoordinateSpace d ↦ c) = 0 := by
  refine TauCeti.coordinateDeriv_const c ?_
  intro hnil
  have hlen := length_multiIndexToWord k
  rw [hnil, List.length_nil] at hlen
  exact hk (MultiIndex.degree_eq_zero_iff.1 hlen.symm)

/-- Pointwise bound on `partialDeriv k f` by `iteratedFDeriv`. -/
theorem norm_partialDeriv_le (k : MultiIndex d) {f : CoordinateSpace d → F}
    (hf : ContDiff ℝ k.degree f) (x : CoordinateSpace d) :
    ‖partialDeriv k f x‖ ≤ ‖iteratedFDeriv ℝ k.degree f x‖ := by
  rw [partialDeriv, ← length_multiIndexToWord k]
  exact TauCeti.norm_coordinateDeriv_le _ (by simpa using hf) x

/-- Pointwise bound on `iteratedFDeriv ℝ m f` by the sum of `‖partialDeriv k f‖` with `|k| = m`.
-/
theorem norm_iteratedFDeriv_le_sum_partialDeriv {m : ℕ} {f : CoordinateSpace d → F}
    (hf : ContDiff ℝ m f) (x : CoordinateSpace d) :
    ‖iteratedFDeriv ℝ m f x‖ ≤
      ∑ r : Fin m → Fin d,
        ‖partialDeriv (fun i ↦ (List.ofFn r).count i) f x‖ := by
  refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hf x).trans_eq ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hperm : (List.ofFn r).Perm
      (multiIndexToWord (fun i ↦ (List.ofFn r).count i)) := by
    rw [List.perm_iff_count]
    intro i
    simp
  rw [partialDeriv, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
    TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  exact congrArg (‖·‖) <| congrFun
    ((hperm.map _).iteratedFDerivAlong_eq (by simpa using hf) (by simp)) x

end PartialDeriv

section MultiIndexLeibniz

variable {d : ℕ}

private theorem multiIndex_choose_single_add (i : Fin d) (k' r : MultiIndex d)
    (hr : r ≤ Pi.single i 1 + k') :
    MultiIndex.choose (Pi.single i 1 + k') r =
      (if r ≤ k' then MultiIndex.choose k' r else 0) +
        (if Pi.single i 1 ≤ r then MultiIndex.choose k' (r - Pi.single i 1) else 0) := by
  have hr_eq : ∀ j ≠ i, r j ≤ k' j := fun j hj ↦ by
    have h := hr j
    simpa [Pi.add_apply, hj] using h
  have hprod :
      ∏ j ∈ Finset.univ.erase i, ((Pi.single i (1 : ℕ) + k' : MultiIndex d) j).choose (r j) =
        ∏ j ∈ Finset.univ.erase i, (k' j).choose (r j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    rw [Pi.add_apply, Pi.single_eq_of_ne hji, zero_add]
  have hprod_sub :
      ∏ j ∈ Finset.univ.erase i, (k' j).choose ((r - Pi.single i (1 : ℕ) : MultiIndex d) j) =
        ∏ j ∈ Finset.univ.erase i, (k' j).choose (r j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    rw [Pi.sub_apply, Pi.single_eq_of_ne hji, Nat.sub_zero]
  rw [MultiIndex.choose_eq_mul_prod_erase _ _ i, hprod]
  have hi_le : r i ≤ k' i + 1 := by
    have h := hr i
    simpa [Pi.add_apply, Pi.single_eq_same, add_comm] using h
  rcases Nat.eq_zero_or_pos (r i) with h0 | hpos
  · have hle : r ≤ k' := fun j ↦
      if hj : j = i then (by rw [hj, h0]; exact Nat.zero_le _) else hr_eq j hj
    have hn1 : ¬ (Pi.single i 1 ≤ r) := fun h ↦ by
      have hi0 := h i
      rw [Pi.single_eq_same, h0] at hi0
      exact Nat.not_succ_le_zero 0 hi0
    simp only [hle, hn1, ↓reduceIte, add_zero, MultiIndex.choose_eq_mul_prod_erase k' r i,
      Pi.add_apply, Pi.single_eq_same, h0, Nat.choose_zero_right, one_mul]
  · rcases eq_or_lt_of_le hi_le with htop | hmid
    · have hnot : ¬ r ≤ k' := fun h ↦ by
        have := h i
        rw [htop] at this
        exact Nat.not_succ_le_self _ this
      have h1 : Pi.single i 1 ≤ r := fun j ↦ by
        by_cases hj : j = i
        · rw [hj, Pi.single_eq_same]; exact Nat.succ_le_of_lt hpos
        · rw [Pi.single_eq_of_ne hj]; exact Nat.zero_le _
      simp only [hnot, h1, ↓reduceIte, zero_add]
      rw [MultiIndex.choose_eq_mul_prod_erase k' (r - Pi.single i 1) i, hprod_sub,
        Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, htop, Nat.add_sub_cancel,
        add_comm 1 (k' i), Nat.choose_self, Nat.choose_self, one_mul]
    · have hle : r ≤ k' := fun j ↦ by
        by_cases hj : j = i
        · rw [hj]; exact Nat.lt_succ_iff.1 hmid
        · exact hr_eq j hj
      have h1 : Pi.single i 1 ≤ r := fun j ↦ by
        by_cases hj : j = i
        · rw [hj, Pi.single_eq_same]; exact Nat.succ_le_of_lt hpos
        · rw [Pi.single_eq_of_ne hj]; exact Nat.zero_le _
      simp only [hle, h1, ↓reduceIte]
      rw [MultiIndex.choose_eq_mul_prod_erase k' r i,
        MultiIndex.choose_eq_mul_prod_erase k' (r - Pi.single i 1) i, hprod_sub]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, hm, Nat.succ_sub_one, add_comm 1 (k' i),
        Nat.choose_succ_succ (k' i) m]
      ring

private theorem sum_iicFinset_single_add {M : Type*} [AddCommMonoid M] (i : Fin d)
    (k' : MultiIndex d) (F : MultiIndex d → M) :
    ∑ r ∈ MultiIndex.iicFinset (Pi.single i 1 + k'),
      (if r ≤ k' then F r else 0) =
      ∑ r ∈ MultiIndex.iicFinset k', F r := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun r _ ↦ rfl
  ext r
  simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans le_add_self, h⟩⟩

private theorem sum_iicFinset_single_add_shift {M : Type*} [AddCommMonoid M] (i : Fin d)
    (k' : MultiIndex d) (F : MultiIndex d → M) :
    ∑ r ∈ MultiIndex.iicFinset (Pi.single i 1 + k'),
      (if Pi.single i 1 ≤ r then F (r - Pi.single i 1) else 0) =
      ∑ r ∈ MultiIndex.iicFinset k', F r := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ ↦ r - Pi.single i 1)
    (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hr ⊢
    intro j
    have h1 := hr.1 j
    by_cases hij : j = i
    · rw [hij] at h1 ⊢
      rw [Pi.sub_apply, Pi.single_eq_same]
      rw [Pi.add_apply, Pi.single_eq_same] at h1
      exact Nat.sub_le_of_le_add (by simpa [add_comm] using h1)
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hij, Nat.sub_zero]
      rw [Pi.add_apply, Pi.single_eq_of_ne hij, zero_add] at h1
      exact h1
  · simp only [Finset.mem_filter] at hr₁ hr₂
    rw [← MultiIndex.sub_add_cancel hr₁.2, ← MultiIndex.sub_add_cancel hr₂.2, h]
  · refine ⟨s + Pi.single i 1, ?_, ?_⟩
    · simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hs ⊢
      refine ⟨fun j ↦ ?_, le_add_self⟩
      by_cases hij : j = i
      · rw [hij, Pi.add_apply, Pi.add_apply, Pi.single_eq_same]
        exact Nat.add_le_add_right (hs i) 1 |>.trans_eq (add_comm _ 1)
      · rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, zero_add]
        exact hs j
    · ext j
      by_cases hij : j = i
      · simp only [hij, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Nat.add_sub_cancel]
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, Nat.sub_zero]

/-- Multi-index Leibniz rule for `partialDeriv k (fun y ↦ f y * g y)`. -/
theorem partialDeriv_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (k : MultiIndex d) {f g : CoordinateSpace d → A}
    (hf : ContDiff ℝ k.degree f) (hg : ContDiff ℝ k.degree g) (x : CoordinateSpace d) :
    partialDeriv k (fun y ↦ f y * g y) x =
      ∑ k₁ ∈ MultiIndex.iicFinset k,
        (MultiIndex.choose k k₁ : ℝ) • (partialDeriv k₁ f x * partialDeriv (k - k₁) g x) := by
  suffices h : ∀ (m : ℕ) (k : MultiIndex d), k.degree = m →
      ∀ {f g : CoordinateSpace d → A}, ContDiff ℝ m f → ContDiff ℝ m g → ∀ x,
      partialDeriv k (fun y ↦ f y * g y) x =
        ∑ k₁ ∈ MultiIndex.iicFinset k,
          (MultiIndex.choose k k₁ : ℝ) • (partialDeriv k₁ f x * partialDeriv (k - k₁) g x) from
    h k.degree k rfl hf hg x
  intro m
  induction m with
  | zero =>
    intro k hk f g _ _ x
    obtain rfl : k = 0 := MultiIndex.degree_eq_zero_iff.1 hk
    rw [partialDeriv_zero, MultiIndex.iicFinset_zero, Finset.sum_singleton,
      show (0 - 0 : MultiIndex d) = 0 from rfl, partialDeriv_zero, MultiIndex.choose_self]
    simp
  | succ m ih =>
    intro k hk f g hf hg x
    have hkne : k ≠ 0 := fun h ↦ by simp [h] at hk
    obtain ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by
      by_contra! hall
      exact hkne (funext hall)
    let k' : MultiIndex d := k - Pi.single i 1
    have hsingle : Pi.single i 1 ≤ k := fun j ↦ by
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]; exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hj ▸ hi))
      · rw [Pi.single_eq_of_ne hj]; exact Nat.zero_le _
    have hk_eq : k = Pi.single i 1 + k' := by
      rw [add_comm]
      exact (MultiIndex.sub_add_cancel hsingle).symm
    have hk'_deg : k'.degree = m := by
      have hd := congrArg MultiIndex.degree hk_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single] at hd
      omega
    have hk_comm : k = k' + Pi.single i 1 := by rw [hk_eq, add_comm]
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hprod1 : partialDeriv (Pi.single i 1) (fun y ↦ f y * g y) =
        (fun y ↦ partialDeriv (Pi.single i 1) f y * g y) +
          (fun y ↦ f y * partialDeriv (Pi.single i 1) g y) := by
      funext y
      have hfd := (hf1.differentiable one_ne_zero y).hasFDerivAt.mul
        (hg1.differentiable one_ne_zero y).hasFDerivAt
      rw [partialDeriv_single, partialDeriv_single, partialDeriv_single,
        Pi.add_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
        TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
        TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
        show (fun z ↦ f z * g z) = f * g from rfl, hfd.fderiv]
      simp [mul_comm, add_comm]
    have hf_cd1 : ContDiff ℝ m (partialDeriv (Pi.single i 1) f) :=
      contDiff_partialDeriv_of_le hf (Pi.single i 1) (by simp)
    have hg_cd1 : ContDiff ℝ m (partialDeriv (Pi.single i 1) g) :=
      contDiff_partialDeriv_of_le hg (Pi.single i 1) (by simp)
    have hf_cdm : ContDiff ℝ m f := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have hg_cdm : ContDiff ℝ m g := hg.of_le (by exact_mod_cast Nat.le_succ m)
    have hstep1 : partialDeriv k (fun y ↦ f y * g y) x =
        partialDeriv k' (fun y ↦ partialDeriv (Pi.single i 1) f y * g y) x +
          partialDeriv k' (fun y ↦ f y * partialDeriv (Pi.single i 1) g y) x := by
      rw [hk_comm, partialDeriv_add_right
        (by rw [hk'_deg, MultiIndex.degree_single]; exact_mod_cast hf.mul hg),
        hprod1, partialDeriv_add k' (by rw [hk'_deg]; exact hf_cd1.mul hg_cdm)
        (by rw [hk'_deg]; exact hf_cdm.mul hg_cd1), Pi.add_apply]
    have ih1 := ih k' hk'_deg hf_cd1 hg_cdm x
    have ih2 := ih k' hk'_deg hf_cdm hg_cd1 x
    rw [hstep1, ih1, ih2]
    have hsplit : ∑ r ∈ MultiIndex.iicFinset k,
        (MultiIndex.choose k r : ℝ) • (partialDeriv r f x * partialDeriv (k - r) g x) =
        ∑ r ∈ MultiIndex.iicFinset (Pi.single i 1 + k'),
          (if r ≤ k' then (MultiIndex.choose k' r : ℝ) •
            (partialDeriv r f x * partialDeriv (k - r) g x) else 0) +
        ∑ r ∈ MultiIndex.iicFinset (Pi.single i 1 + k'),
          (if Pi.single i 1 ≤ r then (MultiIndex.choose k' (r - Pi.single i 1) : ℝ) •
            (partialDeriv r f x * partialDeriv (k - r) g x) else 0) := by
      rw [← Finset.sum_add_distrib]
      nth_rw 1 [hk_eq]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ Pi.single i 1 + k' := MultiIndex.mem_iicFinset_iff.1 hr
      have hch : MultiIndex.choose k r =
          (if r ≤ k' then MultiIndex.choose k' r else 0) +
            (if Pi.single i 1 ≤ r then MultiIndex.choose k' (r - Pi.single i 1) else 0) := by
        rw [hk_eq]
        exact multiIndex_choose_single_add i k' r hrle
      rw [hch]
      split_ifs <;> simp [Nat.cast_add, add_smul]
    let Fshift : MultiIndex d → A := fun s ↦
      (MultiIndex.choose k' s : ℝ) •
        (partialDeriv (s + Pi.single i 1) f x * partialDeriv (k - (s + Pi.single i 1)) g x)
    have hshift :
        ∑ r ∈ MultiIndex.iicFinset (Pi.single i 1 + k'),
          (if Pi.single i 1 ≤ r then (MultiIndex.choose k' (r - Pi.single i 1) : ℝ) •
            (partialDeriv r f x * partialDeriv (k - r) g x) else 0) =
        ∑ r ∈ MultiIndex.iicFinset k', Fshift r := by
      have hrewrite :
          ∑ r ∈ MultiIndex.iicFinset (Pi.single i 1 + k'),
            (if Pi.single i 1 ≤ r then (MultiIndex.choose k' (r - Pi.single i 1) : ℝ) •
              (partialDeriv r f x * partialDeriv (k - r) g x) else 0) =
          ∑ r ∈ MultiIndex.iicFinset (Pi.single i 1 + k'),
            (if Pi.single i 1 ≤ r then Fshift (r - Pi.single i 1) else 0) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with hle
        · dsimp only [Fshift]
          rw [MultiIndex.sub_add_cancel hle]
        · rfl
      exact hrewrite.trans (sum_iicFinset_single_add_shift i k' Fshift)
    have hsum1 :
        ∑ k₁ ∈ MultiIndex.iicFinset k',
          (MultiIndex.choose k' k₁ : ℝ) •
            (partialDeriv k₁ f x * partialDeriv (k' - k₁) (partialDeriv (Pi.single i 1) g) x) =
        ∑ r ∈ MultiIndex.iicFinset k',
          (MultiIndex.choose k' r : ℝ) • (partialDeriv r f x * partialDeriv (k - r) g x) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ k' := MultiIndex.mem_iicFinset_iff.1 hr
      have hsub : k - r = Pi.single i 1 + (k' - r) := by
        ext j
        have h1 : r j ≤ k' j := hrle j
        have h2 : (Pi.single i (1 : ℕ) : MultiIndex d) j ≤ k j := hsingle j
        simp only [k', Pi.sub_apply, Pi.add_apply] at *
        omega
      have hgdeg : (k' - r).degree + MultiIndex.degree (Pi.single i 1) ≤ m + 1 := by
        rw [MultiIndex.degree_single, MultiIndex.degree_sub hrle, hk'_deg]
        omega
      have hg_add : partialDeriv (k - r) g x =
          partialDeriv (k' - r) (partialDeriv (Pi.single i 1) g) x := by
        rw [hsub, add_comm (Pi.single i 1),
          partialDeriv_add_right (hg.of_le (by exact_mod_cast hgdeg))]
      rw [hg_add]
    have hsum2 :
        ∑ k₁ ∈ MultiIndex.iicFinset k',
          (MultiIndex.choose k' k₁ : ℝ) •
            (partialDeriv k₁ (partialDeriv (Pi.single i 1) f) x * partialDeriv (k' - k₁) g x) =
        ∑ r ∈ MultiIndex.iicFinset k', Fshift r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ k' := MultiIndex.mem_iicFinset_iff.1 hr
      have hfdeg : r.degree + MultiIndex.degree (Pi.single i 1) ≤ m + 1 := by
        rw [MultiIndex.degree_single]
        have hdeg : r.degree ≤ k'.degree := by
          have := congrArg MultiIndex.degree (MultiIndex.sub_add_cancel hrle)
          rw [MultiIndex.degree_add] at this
          omega
        omega
      have hf_add : partialDeriv (r + Pi.single i 1) f x =
          partialDeriv r (partialDeriv (Pi.single i 1) f) x := by
        rw [partialDeriv_add_right (hf.of_le (by exact_mod_cast hfdeg))]
      have hsub : k - (r + Pi.single i 1) = k' - r := by
        ext j
        simp only [k', Pi.sub_apply, Pi.add_apply]
        omega
      dsimp only [Fshift]
      rw [hf_add, hsub]
    rw [hsplit, sum_iicFinset_single_add i k'
        (fun r ↦ (MultiIndex.choose k' r : ℝ) • (partialDeriv r f x * partialDeriv (k - r) g x)),
      hshift, hsum1, hsum2, add_comm]

end MultiIndexLeibniz

end Papers.arxiv_2409_10817
