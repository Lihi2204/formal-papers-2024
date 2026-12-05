module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilei Fan, Mamateli Kadir, Peishan Li,
   "The structure of tiles in $\mathbb{Z}_{p^n}\times \mathbb{Z}_q$ and $\mathbb{Z}_{p^n}\times
   \mathbb{Z}_p$", arXiv:2411.02696, https://arxiv.org/abs/2411.02696v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02696.PHomogeneous
public import Papers.arxiv_2411_02696.Preliminaries

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# $p$-Homogeneous Sets and Characterization of Tiles in $\mathbb{Z}/p^n\mathbb{Z}$

This module completes the formalization of Section 2.4 of Fan–Kadir–Li (2024),
`arXiv:2411.02696v1`, covering:
* Translation and plane-slice invariance of `IsPHomogeneousWith`
  (`IsPHomogeneousWith.vadd`, `IsPHomogeneousWith.inter_plane`) and the Fourier zero-set
  characterization `IsPHomogeneousWith.mem_zmodZeroSet_of_mem`.
* The explicit example `{0, 4, 8, 9, 13, 17, 18, 22, 26}` in $\mathbb{Z}/27\mathbb{Z}$
  (`example_27_isPHomogeneousWith`, `example_27_isPHomogeneous`).
* The multiset and finset $p$-homogeneity criteria
  (`multiset_isPHomogeneousWith_of_sum_exp_eq_zero`, and
  `isPHomogeneousWith_of_branchSet_card_eq`).
* The explicit dual digit tile `dualDigitTile` and the characterization of tiles in
  $\mathbb{Z}/p^n\mathbb{Z}$ (`IsPHomogeneousWith.isTilingPair_dualDigitTile`,
  `exists_isTilingPair_iff_isPHomogeneous`).
-/

public section

namespace Papers.arxiv_2411_02696

open Polynomial
open scoped BigOperators Pointwise

section TreeInvariance

private lemma natCast_val_natCast_zmod_pow {p γ k m : ℕ} (hp : 0 < p) (hγk : γ ≤ k)
    (v : ZMod (p ^ m)) :
    ((v.val : ZMod (p ^ k)).val : ZMod (p ^ γ)) = (v.val : ZMod (p ^ γ)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne'⟩
  have : NeZero (p ^ γ) := ⟨pow_ne_zero γ hp.ne'⟩
  rw [ZMod.val_natCast, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd v.val (pow_dvd_pow p hγk),
    ZMod.natCast_mod]

private lemma mem_plane_iff_val_cast {p n γ : ℕ} [NeZero (p ^ n)] (hp : 0 < p) (hγ : γ ≤ n)
    {x a : ZMod (p ^ n)} :
    a ∈ ZMod.plane p γ x ↔ (a.val : ZMod (p ^ γ)) = (x.val : ZMod (p ^ γ)) := by
  have hdiv : p ^ γ ∣ p ^ n := pow_dvd_pow p hγ
  have : NeZero (p ^ γ) := ⟨pow_ne_zero γ hp.ne'⟩
  rw [ZMod.plane_def, ZMod.mem_grid_iff_mod_eq hdiv, ← Nat.ModEq, ZMod.natCast_eq_natCast_iff]

/-- Translating a subset `C ⊆ ZMod (p ^ n)` by `t` translates `levelModSet p n C γ` by
`(t.val : ZMod (p ^ γ))` for every `γ ≤ n` when `0 < p`. -/
theorem levelModSet_vadd {p n γ : ℕ} (hp : 0 < p) (hγ : γ ≤ n)
    (C : Finset (ZMod (p ^ n))) (t : ZMod (p ^ n)) :
    levelModSet p n (t +ᵥ C) γ = (t.val : ZMod (p ^ γ)) +ᵥ levelModSet p n C γ := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne'⟩
  have : NeZero (p ^ γ) := ⟨pow_ne_zero γ hp.ne'⟩
  have hdiv : p ^ γ ∣ p ^ n := pow_dvd_pow p hγ
  ext u; simp only [mem_levelModSet_iff, Finset.mem_vadd_finset, vadd_eq_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, ⟨c₀, hc₀, rfl⟩, rfl⟩
    refine ⟨(c₀.val : ZMod (p ^ γ)), ⟨c₀, hc₀, rfl⟩, ?_⟩
    rw [ZMod.natCast_val_eq_castHom hdiv, ZMod.natCast_val_eq_castHom hdiv,
      ZMod.natCast_val_eq_castHom hdiv, map_add]
  · rintro ⟨u₀, ⟨c₀, hc₀, rfl⟩, rfl⟩
    refine ⟨t + c₀, ⟨c₀, hc₀, rfl⟩, ?_⟩
    rw [ZMod.natCast_val_eq_castHom hdiv, ZMod.natCast_val_eq_castHom hdiv,
      ZMod.natCast_val_eq_castHom hdiv, map_add]

/-- Translating a subset `C ⊆ ZMod (p ^ n)` by `t` preserves descendant counts along the
translated level-`i` vertex `(t.val : ZMod (p ^ i)) + u`. -/
theorem descendantCount_vadd {p n i : ℕ} (hp : 0 < p) (hi : i < n)
    (C : Finset (ZMod (p ^ n))) (t : ZMod (p ^ n)) (u : ZMod (p ^ i)) :
    descendantCount p n i (t +ᵥ C) ((t.val : ZMod (p ^ i)) + u) =
      descendantCount p n i C u := by
  have : NeZero (p ^ (i + 1)) := ⟨pow_ne_zero (i + 1) hp.ne'⟩
  have : NeZero (p ^ i) := ⟨pow_ne_zero i hp.ne'⟩
  have hdiv : p ^ i ∣ p ^ (i + 1) := pow_dvd_pow p (Nat.le_succ i)
  rw [descendantCount_def, descendantCount_def, levelModSet_vadd hp hi C t]
  let t' : ZMod (p ^ (i + 1)) := (t.val : ZMod (p ^ (i + 1)))
  refine (Finset.card_bij (fun v _ ↦ t' + v) ?_ ?_ ?_).symm
  · intro v hv; rcases Finset.mem_filter.mp hv with ⟨hv_mem, hv_eq⟩
    refine Finset.mem_filter.mpr ⟨Finset.vadd_mem_vadd_finset hv_mem, ?_⟩
    rw [ZMod.natCast_val_eq_castHom hdiv, map_add, map_natCast,
      ← ZMod.natCast_val_eq_castHom hdiv, hv_eq]
  · exact fun _ _ _ _ h ↦ add_left_cancel h
  · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hw_mem, hw_eq⟩
    rcases Finset.mem_vadd_finset.mp hw_mem with ⟨v, hv_mem, rfl⟩
    refine ⟨v, Finset.mem_filter.mpr ⟨hv_mem, ?_⟩, rfl⟩
    rw [vadd_eq_add, ZMod.natCast_val_eq_castHom hdiv, map_add, map_natCast,
      ← ZMod.natCast_val_eq_castHom hdiv] at hw_eq
    exact add_left_cancel hw_eq

/-- Translation invariance of `IsPHomogeneousWith` for `0 < p`. -/
theorem IsPHomogeneousWith.vadd {p n : ℕ} (hp : 0 < p) {C : Finset (ZMod (p ^ n))}
    {I : Finset ℕ} (hC : IsPHomogeneousWith p n C I) (t : ZMod (p ^ n)) :
    IsPHomogeneousWith p n (t +ᵥ C) I := by
  rcases isPHomogeneousWith_iff.mp hC with ⟨hCne, hI_sub, hdesc⟩
  rw [isPHomogeneousWith_iff]
  refine ⟨hCne.vadd_finset, hI_sub, fun i hi u hu ↦ ?_⟩
  have hi_lt : i < n := Finset.mem_range.mp hi
  rw [levelModSet_vadd hp hi_lt.le C t, Finset.mem_vadd_finset] at hu
  rcases hu with ⟨u₀, hu₀, rfl⟩
  rw [vadd_eq_add, descendantCount_vadd hp hi_lt C t u₀]
  exact hdesc i hi u₀ hu₀

/-- Translation invariance of `IsPHomogeneous` for `0 < p`. -/
theorem IsPHomogeneous.vadd {p n : ℕ} (hp : 0 < p) {C : Finset (ZMod (p ^ n))}
    (hC : IsPHomogeneous p n C) (t : ZMod (p ^ n)) :
    IsPHomogeneous p n (t +ᵥ C) := by
  rcases isPHomogeneous_iff.mp hC with ⟨I, hI⟩
  exact isPHomogeneous_iff.mpr ⟨I, hI.vadd hp t⟩

/-- Intersecting a `p`-homogeneous set `C` with a nonempty level-`β` plane yields a
`p`-homogeneous set with branched level set `I.filter (β ≤ ·)`. -/
theorem IsPHomogeneousWith.inter_plane {p n β : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    {C : Finset (ZMod (p ^ n))} {I : Finset ℕ} (hC : IsPHomogeneousWith p n C I)
    (hβ : β ≤ n) {x : ZMod (p ^ n)} (hx : (x.val : ZMod (p ^ β)) ∈ levelModSet p n C β) :
    IsPHomogeneousWith p n (C ∩ ZMod.plane p β x) (I.filter (β ≤ ·)) := by
  rcases isPHomogeneousWith_iff.mp hC with ⟨_, hI_sub, hdesc⟩
  rcases mem_levelModSet_iff.mp hx with ⟨c₀, hc₀, hcx₀⟩
  let C' := C ∩ ZMod.plane p β x
  have hc₀_mem : c₀ ∈ C' := Finset.mem_inter.mpr ⟨hc₀, (mem_plane_iff_val_cast hp.pos hβ).mpr hcx₀⟩
  have hlev_le : ∀ {k : ℕ}, k ≤ β → ∀ v : ZMod (p ^ k),
      v ∈ levelModSet p n C' k ↔ v = (x.val : ZMod (p ^ k)) := fun {k} hk v ↦ by
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rcases mem_levelModSet_iff.mp hv with ⟨c, hc, rfl⟩
      rw [← natCast_val_natCast_zmod_pow hp.pos hk c,
        (mem_plane_iff_val_cast hp.pos hβ).mp (Finset.mem_inter.mp hc).2,
        natCast_val_natCast_zmod_pow hp.pos hk x]
    · subst hv; refine mem_levelModSet_iff.mpr ⟨c₀, hc₀_mem, ?_⟩
      rw [← natCast_val_natCast_zmod_pow hp.pos hk c₀, hcx₀,
        natCast_val_natCast_zmod_pow hp.pos hk x]
  have hlev_ge : ∀ {k : ℕ}, β ≤ k → k ≤ n →
      levelModSet p n C' k = (levelModSet p n C k).filter
        fun v : ZMod (p ^ k) ↦ (v.val : ZMod (p ^ β)) = (x.val : ZMod (p ^ β)) := fun {k} hβk _ ↦ by
    ext v; simp only [Finset.mem_filter, mem_levelModSet_iff]
    refine ⟨fun ⟨c, hc, hcv⟩ ↦ ?_, fun ⟨⟨c, hc, hcv⟩, hvx⟩ ↦ ?_⟩
    · rcases Finset.mem_inter.mp hc with ⟨hcC, hcp⟩
      refine ⟨⟨c, hcC, hcv⟩, ?_⟩
      rw [← hcv, natCast_val_natCast_zmod_pow hp.pos hβk c]
      exact (mem_plane_iff_val_cast hp.pos hβ).mp hcp
    · refine ⟨c, Finset.mem_inter.mpr ⟨hc, (mem_plane_iff_val_cast hp.pos hβ).mpr ?_⟩, hcv⟩
      rw [← natCast_val_natCast_zmod_pow hp.pos hβk c, hcv, hvx]
  rw [isPHomogeneousWith_iff]
  refine ⟨⟨c₀, hc₀_mem⟩, (Finset.filter_subset _ I).trans hI_sub, fun i hi u hu ↦ ?_⟩
  have hi_lt : i < n := Finset.mem_range.mp hi
  by_cases hβi : β ≤ i
  · have hu_filt := hu
    rw [hlev_ge hβi hi_lt.le, Finset.mem_filter] at hu_filt
    rcases hu_filt with ⟨huC, hux⟩
    have hfilt_eq :
        (levelModSet p n C' (i + 1)).filter (fun v ↦ (v.val : ZMod (p ^ i)) = u) =
          (levelModSet p n C (i + 1)).filter fun v ↦ (v.val : ZMod (p ^ i)) = u := by
      rw [hlev_ge (hβi.trans (Nat.le_succ i)) hi_lt]
      ext v; simp only [Finset.mem_filter]
      refine ⟨fun ⟨⟨hvC, _⟩, hvu⟩ ↦ ⟨hvC, hvu⟩, fun ⟨hvC, hvu⟩ ↦ ⟨⟨hvC, ?_⟩, hvu⟩⟩
      rw [← natCast_val_natCast_zmod_pow hp.pos hβi v, hvu, hux]
    rw [descendantCount_def, hfilt_eq, ← descendantCount_def, hdesc i hi u huC]
    simp [Finset.mem_filter, hβi]
  · have hnot_mem : i ∉ I.filter (β ≤ ·) := by simp [Finset.mem_filter, hβi]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_mem]
    have hlev1 : levelModSet p n C' (i + 1) = {(x.val : ZMod (p ^ (i + 1)))} := by
      ext v; rw [hlev_le (by omega) v, Finset.mem_singleton]
    have hu_eq : u = (x.val : ZMod (p ^ i)) := (hlev_le (by omega) u).mp hu
    have hcast : ((x.val : ZMod (p ^ (i + 1))).val : ZMod (p ^ i)) = u := by
      rw [hu_eq, natCast_val_natCast_zmod_pow hp.pos (Nat.le_succ i) x]
    rw [descendantCount_def, hlev1, Finset.filter_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd hcast h, Finset.card_singleton]

end TreeInvariance

section FourierCriterion

private lemma cexp_mul_nat_eq_primRootExp_pow (m k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) = primRootExp m ^ k := by
  rw [primRootExp_def, ← Complex.exp_nat_mul]; congr 1; ring

private lemma zmodAddEquiv_natCast_apply {M : ℕ} [NeZero M] (a : ℕ) (c : ZMod M) :
    AddChar.zmodAddEquiv (a : ZMod M) c =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (c.val : ℂ) / (M : ℂ))) := by
  have hc_cast : ((c.val : ℤ) : ZMod M) = c := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hz : AddChar.zmod M ((a : ℤ) : ZMod M) ((c.val : ℤ) : ZMod M) =
      Circle.exp (2 * Real.pi * (((a : ℤ) : ℝ) * ((c.val : ℤ) : ℝ) / (M : ℝ))) :=
    AddChar.zmod_intCast M a c.val
  have hcoe : (AddChar.zmodAddEquiv (a : ZMod M)) c =
      (AddChar.zmod M ((a : ℤ) : ZMod M) ((c.val : ℤ) : ZMod M) : ℂ) := by
    rw [AddChar.zmodAddEquiv_apply, Int.cast_natCast, hc_cast]; rfl
  rw [hcoe, hz, Circle.coe_exp]; congr 1; push_cast; ring

private lemma sum_multiset_map_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α]
    (C : Multiset α) (f : α → ℂ) :
    (C.map f).sum = ∑ x : α, (C.count x : ℂ) * f x := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have hcnt : ∀ x : α, (Multiset.count x (a ::ₘ s) : ℂ) =
        (if x = a then (1 : ℂ) else 0) + (s.count x : ℂ) := fun x ↦ by
      rw [Multiset.count_cons]; split_ifs with hx <;> simp [hx, add_comm]
    simp [hcnt, add_mul, Finset.sum_add_distrib]

private lemma sum_count_eq_card {α : Type*} [Fintype α] [DecidableEq α] (C : Multiset α) :
    ∑ x : α, (C.count x : ℤ) = (C.card : ℤ) := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, ← ih]
    have hcnt : ∀ x : α, (Multiset.count x (a ::ₘ s) : ℤ) =
        (if x = a then (1 : ℤ) else 0) + (s.count x : ℤ) := fun x ↦ by
      rw [Multiset.count_cons]; split_ifs with hx <;> simp [hx, add_comm]
    simp [hcnt, Finset.sum_add_distrib, add_comm]

private lemma aeval_maskPoly_primRootExp {M : ℕ} [NeZero M] (w : ZMod M → ℤ) (d : ℕ) :
    Polynomial.aeval (primRootExp d) (ZMod.maskPoly w) =
      ∑ x : ZMod M, (w x : ℂ) * primRootExp d ^ x.val := by
  rw [ZMod.maskPoly_def, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [Polynomial.aeval_monomial]

/-- Cyclotomic divisibility bridge for `zmodZeroSet`: for `p` prime and `i < n`,
`((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet A ↔ Φ_{p^(n-i)} ∣ ZMod.setMaskPoly A`. -/
theorem mem_zmodZeroSet_pow_iff_cyclotomic_dvd {p n i : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    (hi : i < n) (A : Finset (ZMod (p ^ n))) :
    ((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet A ↔
      Polynomial.cyclotomic (p ^ (n - i)) ℤ ∣ ZMod.setMaskPoly A := by
  have hζ : IsPrimitiveRoot (primRootExp (p ^ n)) (p ^ n) := by
    rw [primRootExp_def]; exact Complex.isPrimitiveRoot_exp (p ^ n) (pow_ne_zero n hp.ne_zero)
  have hζ' : IsPrimitiveRoot (primRootExp (p ^ n) ^ (p ^ i)) (p ^ (n - i)) :=
    hζ.pow (pow_pos hp.pos n) (by rw [← pow_add, Nat.add_sub_cancel' hi.le])
  have hsum : indicatorFourier A (AddChar.zmodAddEquiv ((p ^ i : ℕ) : ZMod (p ^ n))) =
      Polynomial.aeval (primRootExp (p ^ n) ^ (p ^ i)) (ZMod.setMaskPoly A) := by
    rw [indicatorFourier_def, ZMod.setMaskPoly_def, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [zmodAddEquiv_natCast_apply, map_pow, Polynomial.aeval_X,
      primRootExp_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; ring
  rw [mem_zmodZeroSet_iff, hsum]
  exact hζ'.aeval_eq_zero_iff_cyclotomic_int_dvd (pow_ne_zero (n - i) hp.ne_zero)
    (ZMod.setMaskPoly A)

/-- For a `p`-homogeneous set `C` with branched level set `I` and `i < n`,
`((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet C ↔ (n - 1 - i) ∈ I`. -/
theorem IsPHomogeneousWith.mem_zmodZeroSet_of_mem {p n : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    {C : Finset (ZMod (p ^ n))} {I : Finset ℕ} (hC : IsPHomogeneousWith p n C I)
    {i : ℕ} (hi : i < n) :
    ((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet C ↔ n - 1 - i ∈ I := by
  rw [mem_zmodZeroSet_pow_iff_cyclotomic_dvd hp hi C, show n - i = (n - 1 - i) + 1 by omega]
  exact hC.cyclotomic_dvd_iff hp (by omega)

private lemma plane_self {p n : ℕ} [NeZero (p ^ n)] (x : ZMod (p ^ n)) :
    ZMod.plane p n x = {x} := by
  ext z; simp only [ZMod.mem_plane_iff, Finset.mem_singleton]
  exact ⟨fun ⟨y, hy⟩ ↦ by simpa [ZMod.natCast_self] using hy, fun hz ↦ ⟨0, by simp [hz]⟩⟩

private lemma plane_mono {p n γ : ℕ} [NeZero (p ^ n)] (x : ZMod (p ^ n)) :
    ZMod.plane p (γ + 1) x ⊆ ZMod.plane p γ x := fun _ ha ↦ by
  rcases ZMod.mem_plane_iff.mp ha with ⟨y, rfl⟩
  exact ZMod.mem_plane_iff.mpr ⟨(p : ZMod (p ^ n)) * y, by push_cast [pow_succ']; ring⟩

private lemma filter_lt_insert_succ {J : Finset ℕ} {γ : ℕ} (hmem : γ + 1 ∈ J) :
    J.filter (γ < ·) = insert (γ + 1) (J.filter (γ + 1 < ·)) := by
  ext α; simp only [Finset.mem_filter, Finset.mem_insert]
  refine ⟨fun ⟨hα, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hgt
    · exact Or.inl rfl
    · exact Or.inr ⟨hα, hgt⟩
  · rcases h with rfl | ⟨hα, hgt⟩
    · exact ⟨hmem, Nat.lt_succ_self γ⟩
    · exact ⟨hα, by omega⟩

private lemma filter_lt_eq_of_not_mem {J : Finset ℕ} {γ : ℕ} (hmem : γ + 1 ∉ J) :
    J.filter (γ < ·) = J.filter (γ + 1 < ·) := by
  ext α; simp only [Finset.mem_filter]
  refine ⟨fun ⟨hα, hlt⟩ ↦ ⟨hα, ?_⟩, fun ⟨hα, hgt⟩ ↦ ⟨hα, by omega⟩⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hgt
  · exact absurd hα hmem
  · exact hgt

/-- Multiset $p$-homogeneity criterion (`\label{thm5.4}`, Fan–Fan–Shi Theorem 2.9): if a nonempty
multiset `C` in `ZMod (p ^ n)` satisfies `C.card ≤ p ^ k` and its `p^j`-th exponential sums
vanish for `k` levels `j ∈ J ⊆ {1, ..., n}`, then `C.card = p ^ k`, `C.Nodup`, and `C.toFinset`
is `p`-homogeneous with branched level set `J.image (· - 1)`. -/
theorem multiset_isPHomogeneousWith_of_sum_exp_eq_zero {p n : ℕ} (hp : p.Prime)
    (C : Multiset (ZMod (p ^ n))) (hCne : C ≠ 0)
    {k : ℕ} (hcard : C.card ≤ p ^ k)
    {J : Finset ℕ} (hJsub : J ⊆ Finset.Icc 1 n) (hJcard : J.card = k)
    (hvan : ∀ j ∈ J,
      (C.map fun c ↦
        Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ j : ℕ))).sum = 0) :
    C.card = p ^ k ∧ C.Nodup ∧ IsPHomogeneousWith p n C.toFinset (J.image (· - 1)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let w : ZMod (p ^ n) → ℤ := fun x ↦ (C.count x : ℤ)
  have hw_nonneg : ∀ x : ZMod (p ^ n), 0 ≤ w x := fun x ↦ Int.natCast_nonneg _
  have hdvd : ∀ j ∈ J, Polynomial.cyclotomic (p ^ j) ℤ ∣ ZMod.maskPoly w := fun j hj ↦ by
    have hj_pos : p ^ j ≠ 0 := pow_ne_zero j hp.ne_zero
    have hζ : IsPrimitiveRoot (primRootExp (p ^ j)) (p ^ j) := by
      rw [primRootExp_def]; exact Complex.isPrimitiveRoot_exp (p ^ j) hj_pos
    rw [← hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hj_pos, aeval_maskPoly_primRootExp]
    have hvanj := hvan j hj
    simp_rw [cexp_mul_nat_eq_primRootExp_pow] at hvanj
    dsimp only [w]; simp_rw [Int.cast_natCast]
    rwa [← sum_multiset_map_eq_sum_count]
  have hsum_w : ∑ a : ZMod (p ^ n), w a = (C.card : ℤ) := sum_count_eq_card C
  have hpk_dvd : p ^ k ∣ C.card := by
    have hdvdZ := pow_card_dvd_sum_of_cyclotomic_dvd hp w hJsub hdvd
    rw [hJcard, hsum_w, ← Int.natCast_pow] at hdvdZ
    exact Int.natCast_dvd_natCast.mp hdvdZ
  have hC_card : C.card = p ^ k :=
    le_antisymm hcard (Nat.le_of_dvd (Multiset.card_pos.mpr hCne) hpk_dvd)
  have hJ_pos : J.filter (0 < ·) = J := by
    ext α; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hα ↦ (Finset.mem_Icc.mp (hJsub hα)).1
  have hupper_w : ∀ γ ≤ n, ∀ x : ZMod (p ^ n),
      ∑ a ∈ ZMod.plane p γ x, w a ≤ (p : ℤ) ^ (J.filter (γ < ·)).card := by
    intro γ; induction γ with
    | zero =>
      intro _ x; rw [ZMod.plane_zero, hsum_w, hC_card, hJ_pos, hJcard, Int.natCast_pow]
    | succ γ ih =>
      intro hγ1 x
      have hγ_le : γ ≤ n := Nat.le_of_succ_le hγ1
      by_cases hmem : γ + 1 ∈ J
      · have hcyc := (ZMod.cyclotomic_prime_pow_dvd_maskPoly_iff (α := γ + 1) hp (by omega)
          (pow_dvd_pow p hγ1) w).mp (hdvd (γ + 1) hmem) x
        rw [Nat.add_sub_cancel] at hcyc
        have hle := ih hγ_le x
        rw [filter_lt_insert_succ hmem, Finset.card_insert_of_notMem (by simp), pow_succ',
          ← hcyc] at hle
        exact le_of_mul_le_mul_left hle (Int.natCast_pos.mpr hp.pos)
      · rw [← filter_lt_eq_of_not_mem hmem]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (plane_mono x) fun a _ _ ↦
          hw_nonneg a).trans (ih hγ_le x)
  have hNodup : C.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    have hn_emp : J.filter (n < ·) = ∅ := by
      ext α; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro hmem; have := (Finset.mem_Icc.mp (hJsub hmem.1)).2; omega
    have hxn := hupper_w n le_rfl x
    rw [plane_self, Finset.sum_singleton, hn_emp, Finset.card_empty, pow_zero] at hxn
    dsimp only [w] at hxn
    exact_mod_cast hxn
  let S : Finset (ZMod (p ^ n)) := C.toFinset
  have hS_card : S.card = C.card := Multiset.toFinset_card_of_nodup hNodup
  have hw_set : w = ZMod.setWeight S := by
    ext x; rw [ZMod.setWeight_apply]
    change (C.count x : ℤ) = if x ∈ S then 1 else 0
    by_cases hx : x ∈ C
    · simp [S, hx, Multiset.count_eq_one_of_mem hNodup hx]
    · simp [S, hx]
  have hplane_exact : ∀ γ ≤ n, ∀ x : ZMod (p ^ n), (S ∩ ZMod.plane p γ x).Nonempty →
      (S ∩ ZMod.plane p γ x).card = p ^ (J.filter (γ < ·)).card := fun γ hγ x hne ↦ by
    have hsum_eq : ∑ a ∈ ZMod.plane p γ x, w a = ((S ∩ ZMod.plane p γ x).card : ℤ) := by
      simp_rw [hw_set, ZMod.setWeight_apply, Finset.sum_ite_mem, Finset.inter_comm,
        Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have hpos : 0 < ∑ a ∈ ZMod.plane p γ x, w a := by
      rw [hsum_eq]; exact Int.natCast_pos.mpr hne.card_pos
    have hdvd_pl := pow_card_filter_dvd_sum_plane hp w hJsub hdvd γ hγ x
    have hle := hupper_w γ hγ x
    have hge : (p : ℤ) ^ (J.filter (γ < ·)).card ≤ ∑ a ∈ ZMod.plane p γ x, w a :=
      Int.le_of_dvd hpos hdvd_pl
    have heqZ : ((S ∩ ZMod.plane p γ x).card : ℤ) = (p : ℤ) ^ (J.filter (γ < ·)).card :=
      le_antisymm (hsum_eq ▸ hle) (hsum_eq ▸ hge)
    exact_mod_cast heqZ
  refine ⟨hC_card, hNodup, isPHomogeneousWith_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · exact Finset.card_pos.mp (by rw [hS_card, hC_card]; exact pow_pos hp.pos k)
  · intro i hi; rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hj_icc := Finset.mem_Icc.mp (hJsub hj); exact Finset.mem_range.mpr (by omega)
  · intro i hi u hu
    have hi_lt : i < n := Finset.mem_range.mp hi
    rcases mem_levelModSet_iff.mp hu with ⟨c, hcS, rfl⟩
    let F : Finset (ZMod (p ^ (i + 1))) :=
      (levelModSet p n S (i + 1)).filter fun v ↦ (v.val : ZMod (p ^ i)) = (c.val : ZMod (p ^ i))
    let B : ZMod (p ^ (i + 1)) → Finset (ZMod (p ^ n)) := fun v ↦
      S.filter fun a ↦ (a.val : ZMod (p ^ (i + 1))) = v
    have hpart : S ∩ ZMod.plane p i c = F.biUnion B := by
      ext a; simp only [Finset.mem_inter, mem_plane_iff_val_cast hp.pos hi_lt.le,
        Finset.mem_biUnion, Finset.mem_filter, F, B]
      refine ⟨fun ⟨haS, ha_eq⟩ ↦ ?_, fun ⟨v, ⟨_, hvu⟩, haS, hav⟩ ↦ ⟨haS, ?_⟩⟩
      · refine ⟨(a.val : ZMod (p ^ (i + 1))), ⟨mem_levelModSet_iff.mpr ⟨a, haS, rfl⟩, ?_⟩,
          haS, rfl⟩
        rwa [natCast_val_natCast_zmod_pow hp.pos (Nat.le_succ i) a]
      · rw [← natCast_val_natCast_zmod_pow hp.pos (Nat.le_succ i) a, hav, hvu]
    have hdisj : Set.PairwiseDisjoint (F : Set (ZMod (p ^ (i + 1)))) B :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ ha₁ ha₂ ↦
        hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
    have hB_card : ∀ v ∈ F, (B v).card = p ^ (J.filter (i + 1 < ·)).card := fun v hv ↦ by
      rcases mem_levelModSet_iff.mp (Finset.mem_filter.mp hv).1 with ⟨a₀, ha₀S, rfl⟩
      have hBv : B (a₀.val : ZMod (p ^ (i + 1))) = S ∩ ZMod.plane p (i + 1) a₀ := by
        ext a
        simp only [B, Finset.mem_filter, Finset.mem_inter, mem_plane_iff_val_cast hp.pos hi_lt]
      rw [hBv]
      exact hplane_exact (i + 1) hi_lt a₀ ⟨a₀, Finset.mem_inter.mpr ⟨ha₀S, ZMod.self_mem_grid _ _⟩⟩
    have hleft_card : (S ∩ ZMod.plane p i c).card = p ^ (J.filter (i < ·)).card :=
      hplane_exact i hi_lt.le c ⟨c, Finset.mem_inter.mpr ⟨hcS, ZMod.self_mem_grid _ _⟩⟩
    have hsum_B : (S ∩ ZMod.plane p i c).card =
        descendantCount p n i S (c.val : ZMod (p ^ i)) * p ^ (J.filter (i + 1 < ·)).card := by
      rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hB_card, Finset.sum_const,
        smul_eq_mul, descendantCount_def]
    have hpow_branch : p ^ (J.filter (i < ·)).card =
        (if i ∈ J.image (· - 1) then p else 1) * p ^ (J.filter (i + 1 < ·)).card := by
      have himg_iff : i ∈ J.image (· - 1) ↔ i + 1 ∈ J := by
        rw [Finset.mem_image]
        refine ⟨fun ⟨j, hj, hjeq⟩ ↦ ?_, fun hmem ↦ ⟨i + 1, hmem, Nat.add_sub_cancel i 1⟩⟩
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (hJsub hj)).1
        have : j = i + 1 := by omega
        rwa [← this]
      by_cases hiJ : i + 1 ∈ J
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (himg_iff.mpr hiJ) h,
          filter_lt_insert_succ hiJ, Finset.card_insert_of_notMem (by simp), pow_succ']
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (himg_iff.mp h) hiJ,
          filter_lt_eq_of_not_mem hiJ, one_mul]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _)
      (hsum_B.symm.trans (hleft_card.trans hpow_branch))

/-- Finset-frequency specialization of `multiset_isPHomogeneousWith_of_sum_exp_eq_zero`:
if `A ⊆ ZMod (p ^ n)` is nonempty with `A.card ≤ p ^ k` and `((p ^ i : ℕ) : ZMod (p ^ n)) ∈
zmodZeroSet A` for `k` levels `i ∈ I ⊆ Finset.range n`, then `A.card = p ^ k` and
`IsPHomogeneousWith p n A (I.image fun i ↦ n - 1 - i)`. -/
theorem isPHomogeneousWith_of_branchSet_card_eq {p n : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    {A : Finset (ZMod (p ^ n))} (hAne : A.Nonempty)
    {k : ℕ} (hcard : A.card ≤ p ^ k)
    {I : Finset ℕ} (hIsub : I ⊆ Finset.range n) (hIcard : I.card = k)
    (hzero : ∀ i ∈ I, ((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet A) :
    A.card = p ^ k ∧ IsPHomogeneousWith p n A (I.image fun i ↦ n - 1 - i) := by
  let J : Finset ℕ := I.image fun i ↦ n - i
  have hCne : A.val ≠ 0 := Multiset.card_pos.mp (by simpa using hAne.card_pos)
  have hJsub : J ⊆ Finset.Icc 1 n := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi_lt : i < n := Finset.mem_range.mp (hIsub hi)
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n i⟩
  have hJcard : J.card = k := by
    rw [Finset.card_image_of_injOn, hIcard]
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ < n := Finset.mem_range.mp (hIsub hi₁)
    have h2 : i₂ < n := Finset.mem_range.mp (hIsub hi₂)
    dsimp only at heq; omega
  have hvan : ∀ j ∈ J,
      (A.val.map fun c ↦
        Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ j : ℕ))).sum = 0 := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi_lt : i < n := Finset.mem_range.mp (hIsub hi)
    have hz := mem_zmodZeroSet_iff.mp (hzero i hi)
    rw [indicatorFourier_def] at hz
    change ∑ c ∈ A, Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ (n - i) : ℕ)) = 0
    rw [← hz]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [zmodAddEquiv_natCast_apply]; congr 1
    have hpn : ((p ^ n : ℕ) : ℂ) = ((p ^ i : ℕ) : ℂ) * ((p ^ (n - i) : ℕ) : ℂ) := by
      exact_mod_cast (by rw [← pow_add, Nat.add_sub_cancel' hi_lt.le] : p ^ n = p ^ i * p ^ (n - i))
    have hpi_ne : ((p ^ i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero i hp.ne_zero)
    rw [hpn]; field_simp [hpi_ne]
  obtain ⟨hcard_eq, _, hhom⟩ := multiset_isPHomogeneousWith_of_sum_exp_eq_zero hp A.val hCne
    (by simpa using hcard) hJsub hJcard hvan
  have himg_eq : J.image (· - 1) = I.image fun i ↦ n - 1 - i := by
    ext x; simp only [J, Finset.mem_image]; constructor
    · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, (Nat.sub_right_comm n i 1).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨n - i, ⟨i, hi, rfl⟩, Nat.sub_right_comm n i 1⟩
  rw [A.val_toFinset, himg_eq] at hhom
  exact ⟨by simpa using hcard_eq, hhom⟩

end FourierCriterion

section Example27

/-- The 9-element subset `{0, 4, 8, 9, 13, 17, 18, 22, 26}` of `ZMod 27`. -/
def example_27_set : Finset (ZMod 27) :=
  {0, 4, 8, 9, 13, 17, 18, 22, 26}

theorem example_27_set_def :
    example_27_set = {0, 4, 8, 9, 13, 17, 18, 22, 26} := by
  rfl

/-- `{0, 4, 8, 9, 13, 17, 18, 22, 26} ⊆ ZMod 27` is `3`-homogeneous with branched level set
`{0, 2}`. -/
theorem example_27_isPHomogeneousWith :
    IsPHomogeneousWith 3 3 example_27_set {0, 2} := by
  rw [isPHomogeneousWith_iff, example_27_set_def]
  refine ⟨by decide, by decide, fun i hi u hu ↦ ?_⟩
  have hi_lt : i < 3 := Finset.mem_range.mp hi
  rcases mem_levelModSet_iff.mp hu with ⟨c, hc, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rw [descendantCount_def, levelModSet_def]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simp only [Nat.reducePow]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [Nat.reducePow]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [Nat.reducePow]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `{0, 4, 8, 9, 13, 17, 18, 22, 26} ⊆ ZMod 27` is `3`-homogeneous. -/
theorem example_27_isPHomogeneous :
    IsPHomogeneous 3 3 example_27_set :=
  isPHomogeneous_iff.mpr ⟨{0, 2}, example_27_isPHomogeneousWith⟩

end Example27

section DualTileCharacterization

/-- Explicit dual digit tile `{t ∈ ZMod (p ^ n) : ∀ i ∈ I, (t.val / p ^ i) % p = 0}`. -/
def dualDigitTile (p n : ℕ) (I : Finset ℕ) : Finset (ZMod (p ^ n)) :=
  ((Finset.range (p ^ n)).filter fun m ↦ ∀ i ∈ I, (m / p ^ i) % p = 0).image Nat.cast

theorem dualDigitTile_def (p n : ℕ) (I : Finset ℕ) :
    dualDigitTile p n I =
      ((Finset.range (p ^ n)).filter fun m ↦ ∀ i ∈ I, (m / p ^ i) % p = 0).image Nat.cast := by
  rfl

@[simp]
theorem mem_dualDigitTile_iff {p n : ℕ} [NeZero (p ^ n)] {I : Finset ℕ} {t : ZMod (p ^ n)} :
    t ∈ dualDigitTile p n I ↔ ∀ i ∈ I, (t.val / p ^ i) % p = 0 := by
  rw [dualDigitTile_def, Finset.mem_image]
  refine ⟨fun ⟨m, hm, hmt⟩ ↦ ?_, fun ht ↦ ?_⟩
  · rcases Finset.mem_filter.mp hm with ⟨hm_lt, hm_dig⟩
    rw [← hmt, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm_lt)]; exact hm_dig
  · exact ⟨t.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt t), ht⟩,
      ZMod.natCast_zmod_val t⟩

private lemma dualDigitTile_eq_image_piFinset {p n : ℕ} (hp : 0 < p) (I : Finset ℕ) :
    let _ : NeZero p := ⟨hp.ne'⟩
    dualDigitTile p n I = (Fintype.piFinset fun i : Fin n ↦
      if (i : ℕ) ∈ I then ({0} : Finset (Fin p)) else Finset.univ).image (ofDigitSeq p n) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne'⟩
  ext t
  simp only [mem_dualDigitTile_iff, Finset.mem_image, Fintype.mem_piFinset]
  refine ⟨fun ht ↦ ⟨toDigitSeq p n t, fun i ↦ ?_, ofDigitSeq_toDigitSeq t⟩, ?_⟩
  · split_ifs with hi
    · simp [Fin.ext_iff, toDigitSeq_apply, ht i hi]
    · exact Finset.mem_univ _
  · rintro ⟨d, hd, rfl⟩ i hi
    by_cases hin : i < n
    · have hdi := hd ⟨i, hin⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.mem_singleton] at hdi
      rw [← toDigitSeq_apply _ ⟨i, hin⟩, toDigitSeq_ofDigitSeq, hdi]; rfl
    · have hpow_le : p ^ n ≤ p ^ i := Nat.pow_le_pow_right hp (by omega)
      rw [Nat.div_eq_of_lt ((ZMod.val_lt _).trans_le hpow_le), Nat.zero_mod]

/-- Cardinality of `dualDigitTile p n I` equals `p ^ (n - I.card)` when `p` is prime and
`I ⊆ Finset.range n`. -/
theorem card_dualDigitTile {p n : ℕ} (hp : p.Prime) {I : Finset ℕ} (hI : I ⊆ Finset.range n) :
    (dualDigitTile p n I).card = p ^ (n - I.card) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hinj : Function.Injective (ofDigitSeq p n) := (digitSeqEquiv p n).symm.injective
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∈ I).card = I.card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun i hi ↦
        ⟨⟨i, Finset.mem_range.mp (hI hi)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hcompl : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∉ I).card = n - I.card := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∈ I)
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∉ I) :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
    have hunion : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∈ I) ∪
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∉ I) = Finset.univ := by
      ext i; simp [em]
    have hsum := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hfilt, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [dualDigitTile_eq_image_piFinset hp.pos I, Finset.card_image_of_injective _ hinj,
    Fintype.card_piFinset]
  calc ∏ i : Fin n, (if (i : ℕ) ∈ I then ({0} : Finset (Fin p)) else Finset.univ).card
      = ∏ i : Fin n, (if (i : ℕ) ∈ I then 1 else p) :=
        Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) ∉ I), p := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    _ = p ^ (n - I.card) := by rw [Finset.prod_const, hcompl]

/-- Complementary frequencies of `dualDigitTile p n I` vanish: for `j ∈ Finset.range n \ I`,
`((p ^ (n - 1 - j) : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet (dualDigitTile p n I)`. -/
theorem mem_zmodZeroSet_dualDigitTile {p n : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    (I : Finset ℕ) {j : ℕ} (hj : j ∈ Finset.range n \ I) :
    ((p ^ (n - 1 - j) : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet (dualDigitTile p n I) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
  have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
  let χ := AddChar.zmodAddEquiv ((p ^ (n - 1 - j) : ℕ) : ZMod (p ^ n))
  have hχ_sum : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod (p ^ n)),
      χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, χ.map_add_eq_mul, ih]
  have hof : ∀ d : Fin n → Fin p,
      χ (ofDigitSeq p n d) = ∏ i : Fin n, χ (((d i : ℕ) * p ^ (i : ℕ) : ℕ) : ZMod (p ^ n)) := by
    intro d
    rw [ofDigitSeq_apply, Nat.cast_sum, hχ_sum]
  have hinj : Function.Injective (ofDigitSeq p n) := (digitSeqEquiv p n).symm.injective
  rw [mem_zmodZeroSet_iff, indicatorFourier_def]
  change ∑ x ∈ dualDigitTile p n I, χ x = 0
  rw [dualDigitTile_eq_image_piFinset hp.pos I, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  simp_rw [hof]
  rw [← Finset.prod_univ_sum (f := fun (i : Fin n) (y : Fin p) ↦
    χ (((y : ℕ) * p ^ (i : ℕ) : ℕ) : ZMod (p ^ n)))]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj_lt⟩ : Fin n)) ?_
  have hSj : (if (⟨j, hj_lt⟩ : Fin n).val ∈ I then ({0} : Finset (Fin p)) else Finset.univ) =
      Finset.univ := ite_eq_right_iff.mpr fun h ↦ absurd h hjI
  rw [hSj]
  have hterm : ∀ x : Fin p,
      χ (((x : ℕ) * p ^ j : ℕ) : ZMod (p ^ n)) = primRootExp p ^ (x : ℕ) := fun x ↦ by
    simp only [χ, zmodAddEquiv_natCast_apply, ← Nat.cast_mul, ZMod.val_natCast]
    have hx_lt : (x : ℕ) * p ^ j < p ^ n := by
      calc (x : ℕ) * p ^ j < p * p ^ j := Nat.mul_lt_mul_of_pos_right x.isLt (pow_pos hp.pos j)
        _ = p ^ (j + 1) := (pow_succ' p j).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hj_lt
    rw [Nat.mod_eq_of_lt hx_lt, ← cexp_mul_nat_eq_primRootExp_pow]
    congr 1
    have hpn : ((p ^ n : ℕ) : ℂ) = ((p ^ (n - 1 - j) : ℕ) : ℂ) * ((p ^ j : ℕ) : ℂ) * (p : ℂ) := by
      exact_mod_cast (by
        calc p ^ n = p ^ (n - 1 - j + j + 1) := by congr 1; omega
          _ = p ^ (n - 1 - j) * p ^ j * p := by rw [pow_add, pow_add, pow_one])
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp1_ne : ((p ^ (n - 1 - j) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hpj_ne : ((p ^ j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero j hp.ne_zero)
    rw [hpn]; push_cast; field_simp [hp_ne, hp1_ne, hpj_ne]
  have hζp : IsPrimitiveRoot (primRootExp p) p := by
    rw [primRootExp_def]; exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range, hζp.geom_sum_eq_zero hp.one_lt]

private lemma val_mod_pow_succ_eq {p m a : ℕ} (hp : 0 < p) :
    a % p ^ (m + 1) = a % p ^ m + ((a / p ^ m) % p) * p ^ m := by
  have hpm : 0 < p ^ m := pow_pos hp m
  have hlt : a % p ^ m + ((a / p ^ m) % p) * p ^ m < p ^ (m + 1) := by
    calc a % p ^ m + ((a / p ^ m) % p) * p ^ m
        < p ^ m + ((a / p ^ m) % p) * p ^ m := Nat.add_lt_add_right (Nat.mod_lt _ hpm) _
      _ = (((a / p ^ m) % p) + 1) * p ^ m := by ring
      _ ≤ p * p ^ m := Nat.mul_le_mul_right _ (Nat.mod_lt _ hp)
      _ = p ^ (m + 1) := (pow_succ' p m).symm
  have hdiv : a = ((a / p ^ m) / p) * p ^ (m + 1) +
      (a % p ^ m + ((a / p ^ m) % p) * p ^ m) := by
    calc a = p ^ m * (a / p ^ m) + a % p ^ m := (Nat.div_add_mod a (p ^ m)).symm
      _ = p ^ m * (p * ((a / p ^ m) / p) + (a / p ^ m) % p) + a % p ^ m := by
          rw [Nat.div_add_mod (a / p ^ m) p]
      _ = ((a / p ^ m) / p) * p ^ (m + 1) + (a % p ^ m + ((a / p ^ m) % p) * p ^ m) := by
          rw [pow_succ']; ring
  conv_lhs => rw [hdiv, mul_comm _ (p ^ (m + 1)), Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hlt

/-- If `C ⊆ ZMod (p ^ n)` is `p`-homogeneous with branched level set `I`, then `(C, dualDigitTile
p n I)` is a tiling pair of `ZMod (p ^ n)`. -/
theorem IsPHomogeneousWith.isTilingPair_dualDigitTile {p n : ℕ} (hp : p.Prime)
    {C : Finset (ZMod (p ^ n))} {I : Finset ℕ} (hC : IsPHomogeneousWith p n C I) :
    IsTilingPair C (dualDigitTile p n I) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let T := dualDigitTile p n I
  rcases isPHomogeneousWith_iff.mp hC with ⟨⟨c₀, hc₀⟩, hI_sub, hdesc⟩
  have h0T : (0 : ZMod (p ^ n)) ∈ T := mem_dualDigitTile_iff.mpr fun _ _ ↦ by simp
  have hcard : C.card * T.card = Fintype.card (ZMod (p ^ n)) := by
    rw [hC.card hp, card_dualDigitTile hp hI_sub, ← pow_add,
      Nat.add_sub_cancel' ((Finset.card_le_card hI_sub).trans_eq (Finset.card_range n)),
      ZMod.card]
  refine isTilingPair_iff_card_and_sub_inter.mpr ⟨hcard, ?_⟩
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_sub.mpr ⟨c₀, hc₀, c₀, hc₀, sub_self c₀⟩,
      Finset.mem_sub.mpr ⟨0, h0T, 0, h0T, sub_self 0⟩⟩
  · intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzC, hzT⟩
    rcases Finset.mem_sub.mp hzC with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    rcases Finset.mem_sub.mp hzT with ⟨t₁, ht₁, t₂, ht₂, hsub⟩
    have hstep : ∀ m ≤ n,
        (c₁.val : ZMod (p ^ m)) = (c₂.val : ZMod (p ^ m)) ∧
          (t₁.val : ZMod (p ^ m)) = (t₂.val : ZMod (p ^ m)) := by
      intro m; induction m with
      | zero =>
        intro _
        exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simp [Nat.ModEq, pow_zero, Nat.mod_one]),
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simp [Nat.ModEq, pow_zero, Nat.mod_one])⟩
      | succ m ih =>
        intro hm1
        have hm_lt : m < n := by omega
        obtain ⟨hc_m, ht_m⟩ := ih hm_lt.le
        have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
        have hdiv : p ^ (m + 1) ∣ p ^ n := pow_dvd_pow p hm1
        have hsub_cast : (c₁.val : ZMod (p ^ (m + 1))) - (c₂.val : ZMod (p ^ (m + 1))) =
            (t₁.val : ZMod (p ^ (m + 1))) - (t₂.val : ZMod (p ^ (m + 1))) := by
          have hc := congrArg (ZMod.castHom hdiv (ZMod (p ^ (m + 1)))) hsub.symm
          rw [map_sub, map_sub, ← ZMod.natCast_val_eq_castHom hdiv,
            ← ZMod.natCast_val_eq_castHom hdiv, ← ZMod.natCast_val_eq_castHom hdiv,
            ← ZMod.natCast_val_eq_castHom hdiv] at hc
          exact hc
        by_cases hmI : m ∈ I
        · have ht1_d : (t₁.val / p ^ m) % p = 0 := mem_dualDigitTile_iff.mp ht₁ m hmI
          have ht2_d : (t₂.val / p ^ m) % p = 0 := mem_dualDigitTile_iff.mp ht₂ m hmI
          have ht_mod_m : t₁.val % p ^ m = t₂.val % p ^ m :=
            (ZMod.natCast_eq_natCast_iff t₁.val t₂.val (p ^ m)).mp ht_m
          have ht_mod_m1 : t₁.val % p ^ (m + 1) = t₂.val % p ^ (m + 1) := by
            rw [val_mod_pow_succ_eq hp.pos, val_mod_pow_succ_eq hp.pos, ht1_d, ht2_d, ht_mod_m]
          have ht_eq : (t₁.val : ZMod (p ^ (m + 1))) = (t₂.val : ZMod (p ^ (m + 1))) :=
            (ZMod.natCast_eq_natCast_iff t₁.val t₂.val (p ^ (m + 1))).mpr ht_mod_m1
          rw [ht_eq, sub_self, sub_eq_zero] at hsub_cast
          exact ⟨hsub_cast, ht_eq⟩
        · have hdesc_u := hdesc m (Finset.mem_range.mpr hm_lt) (c₁.val : ZMod (p ^ m))
            (mem_levelModSet_iff.mpr ⟨c₁, hc₁, rfl⟩)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmI, descendantCount_def,
            Finset.card_eq_one] at hdesc_u
          rcases hdesc_u with ⟨v₀, hv₀⟩
          have hv1_mem : (c₁.val : ZMod (p ^ (m + 1))) ∈
              (levelModSet p n C (m + 1)).filter
                fun v ↦ (v.val : ZMod (p ^ m)) = (c₁.val : ZMod (p ^ m)) :=
            Finset.mem_filter.mpr ⟨mem_levelModSet_iff.mpr ⟨c₁, hc₁, rfl⟩,
              natCast_val_natCast_zmod_pow hp.pos (Nat.le_succ m) c₁⟩
          have hv2_mem : (c₂.val : ZMod (p ^ (m + 1))) ∈
              (levelModSet p n C (m + 1)).filter
                fun v ↦ (v.val : ZMod (p ^ m)) = (c₁.val : ZMod (p ^ m)) :=
            Finset.mem_filter.mpr ⟨mem_levelModSet_iff.mpr ⟨c₂, hc₂, rfl⟩,
              by rw [natCast_val_natCast_zmod_pow hp.pos (Nat.le_succ m) c₂, hc_m]⟩
          rw [hv₀, Finset.mem_singleton] at hv1_mem hv2_mem
          have hc_eq : (c₁.val : ZMod (p ^ (m + 1))) = (c₂.val : ZMod (p ^ (m + 1))) :=
            hv1_mem.trans hv2_mem.symm
          rw [hc_eq, sub_self, eq_comm, sub_eq_zero] at hsub_cast
          exact ⟨hc_eq, hsub_cast⟩
    have hc_n := (hstep n le_rfl).1
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc_n
    rw [hc_n, sub_self]

/-- Characterization of cyclic tiles in `ZMod (p ^ n)` (`\label{homogeneous}`, Fan–Fan–Shi
Theorem 4.2): for prime `p`, a subset `C ⊆ ZMod (p ^ n)` tiles `ZMod (p ^ n)` if and only if
`C` is `p`-homogeneous. -/
theorem exists_isTilingPair_iff_isPHomogeneous {p n : ℕ} (hp : p.Prime)
    (C : Finset (ZMod (p ^ n))) :
    (∃ T : Finset (ZMod (p ^ n)), IsTilingPair C T) ↔ IsPHomogeneous p n C := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  constructor
  · rintro ⟨T, hCT⟩
    have hmul : C.card * T.card = p ^ n := by
      have hc := hCT.card_mul_card; rwa [ZMod.card] at hc
    obtain ⟨k, hkn, hC_card⟩ := (Nat.dvd_prime_pow hp).mp ⟨T.card, hmul.symm⟩
    have hT_card : T.card = p ^ (n - k) := by
      rw [hC_card] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k)
        (by rw [hmul, ← pow_add, Nat.add_sub_cancel' hkn])
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [pow_zero] at hC_card
      exact isPHomogeneous_iff.mpr ⟨∅, isPHomogeneousWith_of_card_eq_one hC_card⟩
    · let IC : Finset ℕ :=
        (Finset.range n).filter fun i ↦ ((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet C
      let IT : Finset ℕ :=
        (Finset.range n).filter fun i ↦ ((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet T
      have hcover : Finset.range n ⊆ IC ∪ IT := by
        intro i hi; have hi_lt : i < n := Finset.mem_range.mp hi
        have hpi_ne : ((p ^ i : ℕ) : ZMod (p ^ n)) ≠ 0 := fun h0 ↦ by
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right hp.one_lt hi_lt), ZMod.val_zero] at hv
          exact pow_ne_zero i hp.ne_zero hv
        rcases hCT.mem_zmodZeroSet_or_mem_zmodZeroSet hpi_ne with hC | hT
        · exact Finset.mem_union_left IT (Finset.mem_filter.mpr ⟨hi, hC⟩)
        · exact Finset.mem_union_right IC (Finset.mem_filter.mpr ⟨hi, hT⟩)
      have hbranch_le : ∀ (A : Finset (ZMod (p ^ n))) (m : ℕ), A.card = p ^ m →
          ((Finset.range n).filter
            fun i ↦ ((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet A).card ≤ m := by
        intro A m hAm
        let IA := (Finset.range n).filter
          fun i ↦ ((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet A
        let JA := IA.image fun i ↦ n - i
        have hJA_sub : JA ⊆ Finset.Icc 1 n := by
          intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
          have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n i⟩
        have hJA_card : JA.card = IA.card := by
          rw [Finset.card_image_of_injOn]
          intro i₁ hi₁ i₂ hi₂ heq
          have h1 : i₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
          have h2 : i₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
          dsimp only at heq; omega
        have hdvdA : ∀ j ∈ JA,
            Polynomial.cyclotomic (p ^ j) ℤ ∣ ZMod.maskPoly (ZMod.setWeight A) := by
          intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
          have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          rw [← ZMod.setMaskPoly_eq_maskPoly]
          exact (mem_zmodZeroSet_pow_iff_cyclotomic_dvd hp hi_lt A).mp (Finset.mem_filter.mp hi).2
        have hdvd_sum := pow_card_dvd_sum_of_cyclotomic_dvd hp (ZMod.setWeight A) hJA_sub hdvdA
        have hsum_A : ∑ a : ZMod (p ^ n), ZMod.setWeight A a = (A.card : ℤ) := by
          simp_rw [ZMod.setWeight_apply, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        rw [hJA_card, hsum_A, hAm, ← Int.natCast_pow, Int.natCast_dvd_natCast] at hdvd_sum
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (pow_pos hp.pos m) hdvd_sum)
      have hIC_le : IC.card ≤ k := hbranch_le C k hC_card
      have hIT_le : IT.card ≤ n - k := hbranch_le T (n - k) hT_card
      have hn_le : n ≤ IC.card + IT.card :=
        (Finset.card_range n).symm.trans_le
          ((Finset.card_le_card hcover).trans (Finset.card_union_le IC IT))
      have hIC_eq : IC.card = k := by omega
      have hhom := (isPHomogeneousWith_of_branchSet_card_eq hp hCT.nonempty_left
        hC_card.le (Finset.filter_subset _ _) hIC_eq
        fun i hi ↦ (Finset.mem_filter.mp hi).2).2
      exact isPHomogeneous_iff.mpr ⟨_, hhom⟩
  · rw [isPHomogeneous_iff]; rintro ⟨I, hI⟩
    exact ⟨dualDigitTile p n I, hI.isTilingPair_dualDigitTile hp⟩

end DualTileCharacterization

end Papers.arxiv_2411_02696
