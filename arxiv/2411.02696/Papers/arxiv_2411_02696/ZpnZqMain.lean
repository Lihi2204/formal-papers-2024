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

public import Papers.arxiv_2411_02696.Defs
public import Papers.arxiv_2411_02696.PHomogeneous
public import Papers.arxiv_2411_02696.PHomogeneousTiles
public import Papers.arxiv_2411_02696.Preliminaries
public import Papers.arxiv_2411_02696.ZpnZqCM

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Structure of Tiles in $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/q\mathbb{Z}$

This module formalizes `\label{main1}` of Fan–Kadir–Li (2024), `arXiv:2411.02696v1`, under
standard Lean axioms only:
* `eq_biUnion_prodSlice` and `image_fst_eq_biUnion_prodSlice`: decomposition of a subset
  $\Omega \subseteq \mathbb{Z}/M_1\mathbb{Z} \times \mathbb{Z}/M_2\mathbb{Z}$ and its first
  projection $\pi_1(\Omega)$ into horizontal slices $\Omega_j$.
* `zpnZq_tiling_card_and_branchSet`: cardinality and branch-level partition for any tiling pair
  in $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/q\mathbb{Z}$.
* `main1_part1_with_branchSet` and `main1_part1`: case $|\Omega| = p^m$ of `\label{main1}` (1),
  proving pairwise disjointness of slices $\Omega_j$ and $p$-homogeneity of
  $\bigsqcup_{j} \Omega_j$.
* `main1_part2_with_branchSet` and `main1_part2`: case $|\Omega| = p^m q$ of `\label{main1}` (2),
  proving every slice $\Omega_i$ has cardinality $p^m$ and all $\Omega_i$ are $p$-homogeneous with
  the common branched level set $(n - 1 - \mathcal{I}_\Omega)$.
* `main1`: combined structural characterization theorem `\label{main1}`.
-/

public section

namespace Papers.arxiv_2411_02696

open Polynomial
open scoped BigOperators Pointwise

section SliceDecomposition

/-- Decomposition of `Ω ⊆ ZMod M₁ × ZMod M₂` into horizontal slices `(prodSlice Ω j) × {j}`. -/
theorem eq_biUnion_prodSlice {M₁ M₂ : ℕ} [NeZero M₂] (Ω : Finset (ZMod M₁ × ZMod M₂)) :
    Ω = Finset.univ.biUnion fun j : ZMod M₂ ↦ (prodSlice Ω j).image fun x ↦ (x, j) := by
  ext ⟨x, j⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    mem_prodSlice_iff, Prod.mk.injEq]
  exact ⟨fun hx ↦ ⟨j, x, hx, rfl, rfl⟩,
    fun ⟨j', x', hx', hx_eq, hj_eq⟩ ↦ by subst hx_eq hj_eq; exact hx'⟩

/-- The first projection `Ω.image Prod.fst` equals the union of horizontal slices
`prodSlice Ω j`. -/
theorem image_fst_eq_biUnion_prodSlice {M₁ M₂ : ℕ} [NeZero M₂]
    (Ω : Finset (ZMod M₁ × ZMod M₂)) :
    Ω.image Prod.fst = Finset.univ.biUnion fun j : ZMod M₂ ↦ prodSlice Ω j := by
  ext x
  simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_prodSlice_iff, Prod.exists]
  exact ⟨fun ⟨a, b, hab, h⟩ ↦ ⟨b, h ▸ hab⟩, fun ⟨b, hxb⟩ ↦ ⟨x, b, hxb, rfl⟩⟩

end SliceDecomposition

section ProductBranchStructure

/-- Cardinality and branch-level partition for any tiling pair `(Ω, T)` in
`ZMod (p ^ n) × ZMod q` with distinct primes `p, q`: `|Ω| = p ^ t` or `p ^ t * q` for some
`t ≤ n`, `|prodBranchSet p n q Ω| = t`, `prodBranchSet p n q Ω` and `prodBranchSet p n q T`
are disjoint, and their union equals `Finset.range n`. -/
theorem zpnZq_tiling_card_and_branchSet {p n q : ℕ} [NeZero (p ^ n)] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {Ω T : Finset (ZMod (p ^ n) × ZMod q)} (hTil : IsTilingPair Ω T) :
    ∃ t ≤ n, (Ω.card = p ^ t ∨ Ω.card = p ^ t * q) ∧
      (prodBranchSet p n q Ω).card = t ∧
      Disjoint (prodBranchSet p n q Ω) (prodBranchSet p n q T) ∧
      prodBranchSet p n q Ω ∪ prodBranchSet p n q T = Finset.range n := by
  have : NeZero (p ^ n * q) := ⟨mul_ne_zero (pow_ne_zero n hp.ne_zero) hq.ne_zero⟩
  let e := crtEquiv p n q hp hq hpq
  let Ω' : Finset (ZMod (p ^ n * q)) := Ω.map e.symm.toEquiv.toEmbedding
  let T' : Finset (ZMod (p ^ n * q)) := T.map e.symm.toEquiv.toEmbedding
  have hΩ_eq : Ω'.map e.toEquiv.toEmbedding = Ω := by
    ext x
    simp [Ω']
  have hT_eq : T'.map e.toEquiv.toEmbedding = T := by
    ext x
    simp [T']
  have hTil' : IsTilingPair Ω' T' :=
    (isTilingPair_map_crtEquiv_iff hp hq hpq Ω' T').mp (by rwa [hΩ_eq, hT_eq])
  obtain ⟨t, ht_le, hcard', hbr_card', hdisj', hunion'⟩ :=
    zmod_primePowMulPrime_tiling_card_and_branchSet hp hq hpq hTil'
  have hΩ_card : Ω'.card = Ω.card := Finset.card_map _
  have hbr_Ω : prodBranchSet p n q Ω = cyclicBranchSet p n q Ω' := by
    have h := prodBranchSet_map_crtEquiv hp hq hpq Ω'
    rwa [show Ω'.map (crtEquiv p n q hp hq hpq).toEquiv.toEmbedding = Ω from hΩ_eq] at h
  have hbr_T : prodBranchSet p n q T = cyclicBranchSet p n q T' := by
    have h := prodBranchSet_map_crtEquiv hp hq hpq T'
    rwa [show T'.map (crtEquiv p n q hp hq hpq).toEquiv.toEmbedding = T from hT_eq] at h
  rw [hΩ_card] at hcard'
  rw [← hbr_Ω] at hbr_card' hdisj' hunion'
  rw [← hbr_T] at hdisj' hunion'
  exact ⟨t, ht_le, hcard', hbr_card', hdisj', hunion'⟩

end ProductBranchStructure

section Main1Part1

private lemma prime_pow_ne_mul_prime {p q m t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : p ^ m ≠ p ^ t * q := by
  intro h
  have hqdvd : q ∣ p ^ m := ⟨p ^ t, by rw [h, mul_comm]⟩
  exact hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqdvd))

private lemma zmodAddEquiv_pow_apply {p n a : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    (ha : a < n) (c : ZMod (p ^ n)) :
    AddChar.zmodAddEquiv ((p ^ a : ℕ) : ZMod (p ^ n)) c =
      Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ (n - a) : ℕ)) := by
  have hc_cast : ((c.val : ℤ) : ZMod (p ^ n)) = c := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hz : AddChar.zmod (p ^ n) (((p ^ a : ℕ) : ℤ) : ZMod (p ^ n))
        ((c.val : ℤ) : ZMod (p ^ n)) =
      Circle.exp (2 * Real.pi *
        ((((p ^ a : ℕ) : ℤ) : ℝ) * ((c.val : ℤ) : ℝ) / ((p ^ n : ℕ) : ℝ))) :=
    AddChar.zmod_intCast (p ^ n) (p ^ a : ℕ) c.val
  have hcoe : AddChar.zmodAddEquiv ((p ^ a : ℕ) : ZMod (p ^ n)) c =
      (AddChar.zmod (p ^ n) (((p ^ a : ℕ) : ℤ) : ZMod (p ^ n))
        ((c.val : ℤ) : ZMod (p ^ n)) : ℂ) := by
    rw [AddChar.zmodAddEquiv_apply, Int.cast_natCast, hc_cast]
    rfl
  rw [hcoe, hz, Circle.coe_exp]
  congr 1
  push_cast
  have hpn : (p : ℂ) ^ n = (p : ℂ) ^ a * (p : ℂ) ^ (n - a) := by
    rw [← pow_add, Nat.add_sub_cancel' ha.le]
  have hpa_ne : (p : ℂ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [hpn]
  field_simp [hpa_ne]

/-- First case (`|Ω| = p ^ m`) of `\label{main1}` (1) with explicit branched level set
`(prodBranchSet p n q Ω).image fun a ↦ n - 1 - a`. -/
theorem main1_part1_with_branchSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (n m : ℕ) [NeZero (p ^ n)] [NeZero q] {Ω : Finset (ZMod (p ^ n) × ZMod q)}
    (hTil : ∃ T : Finset (ZMod (p ^ n) × ZMod q), IsTilingPair Ω T) (hcard : Ω.card = p ^ m) :
    Pairwise (fun j₁ j₂ : ZMod q ↦ Disjoint (prodSlice Ω j₁) (prodSlice Ω j₂)) ∧
      IsPHomogeneousWith p n (Finset.univ.biUnion fun j : ZMod q ↦ prodSlice Ω j)
        ((prodBranchSet p n q Ω).image fun a ↦ n - 1 - a) := by
  obtain ⟨T, hΩT⟩ := hTil
  obtain ⟨t, _, ht_card, hbr_card, _, _⟩ := zpnZq_tiling_card_and_branchSet hp hq hpq hΩT
  have htm : t = m := by
    rcases ht_card with ht_eq | ht_eq
    · exact (Nat.pow_right_injective hp.one_lt (hcard.symm.trans ht_eq)).symm
    · exact absurd (hcard.symm.trans ht_eq) (prime_pow_ne_mul_prime hp hq hpq)
  rw [htm] at ht_card hbr_card
  rcases Nat.eq_zero_or_pos m with rfl | _
  · rw [pow_zero] at hcard
    obtain ⟨⟨x₀, j₀⟩, hΩ_eq⟩ := Finset.card_eq_one.mp hcard
    have hbr_emp : prodBranchSet p n q Ω = ∅ := Finset.card_eq_zero.mp hbr_card
    have hdisj : Pairwise (fun j₁ j₂ : ZMod q ↦ Disjoint (prodSlice Ω j₁) (prodSlice Ω j₂)) := by
      intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [mem_prodSlice_iff, hΩ_eq, Finset.mem_singleton] at hx₁ hx₂
      exact hne ((Prod.ext_iff.mp hx₁).2.trans (Prod.ext_iff.mp hx₂).2.symm)
    have hbiU : (Finset.univ.biUnion fun j : ZMod q ↦ prodSlice Ω j) = {x₀} := by
      rw [← image_fst_eq_biUnion_prodSlice, hΩ_eq, Finset.image_singleton]
    rw [hbiU, hbr_emp, Finset.image_empty]
    exact ⟨hdisj, isPHomogeneousWith_singleton x₀⟩
  · let C : Multiset (ZMod (p ^ n)) := Ω.val.map Prod.fst
    have hCne : C ≠ 0 := Multiset.card_pos.mp (by simpa [C, hcard] using pow_pos hp.pos m)
    have hC_le : C.card ≤ p ^ m := by simp [C, hcard]
    let I := prodBranchSet p n q Ω
    let J := I.image fun a ↦ n - a
    have hJsub : J ⊆ Finset.Icc 1 n := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
      have ha_lt := (mem_prodBranchSet_iff.mp ha).1
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n a⟩
    have hJcard : J.card = m := by
      rw [Finset.card_image_of_injOn, hbr_card]
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (mem_prodBranchSet_iff.mp ha₁).1
      have h2 := (mem_prodBranchSet_iff.mp ha₂).1
      dsimp only at heq
      omega
    have hvan : ∀ j ∈ J,
        (C.map fun c ↦
          Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ j : ℕ))).sum = 0 := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
      rcases mem_prodBranchSet_iff.mp ha with ⟨ha_lt, ha_zero⟩
      rw [mem_prodZeroSet_iff, indicatorFourier_def] at ha_zero
      have hsum_eq :
          (C.map fun c ↦
            Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ (n - a) : ℕ))).sum =
          ∑ z ∈ Ω, prodChar (p ^ n) q (((p ^ a : ℕ) : ZMod (p ^ n)), (0 : ZMod q)) z := by
        dsimp only [C]
        rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [Function.comp_apply, prodChar_apply, map_zero, AddChar.zero_apply, mul_one]
        exact (zmodAddEquiv_pow_apply hp ha_lt z.1).symm
      exact hsum_eq.trans ha_zero
    obtain ⟨_, hNodup, hhom⟩ :=
      multiset_isPHomogeneousWith_of_sum_exp_eq_zero hp C hCne hC_le hJsub hJcard hvan
    have hdisj : Pairwise (fun j₁ j₂ : ZMod q ↦ Disjoint (prodSlice Ω j₁) (prodSlice Ω j₂)) := by
      intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [mem_prodSlice_iff] at hx₁ hx₂
      let s := Ω.erase (x, j₁)
      have hΩ_ins : insert (x, j₁) s = Ω := Finset.insert_erase hx₁
      have hnot_s : (x, j₁) ∉ s := Finset.notMem_erase (x, j₁) Ω
      have hval : Ω.val = (x, j₁) ::ₘ s.val := by
        rw [← hΩ_ins, Finset.insert_val_of_notMem hnot_s]
      have hnod : x ::ₘ s.val.map Prod.fst = C := by
        dsimp [C]
        rw [hval, Multiset.map_cons]
      rw [← hnod, Multiset.nodup_cons] at hNodup
      have hx₂_s : (x, j₂) ∈ s :=
        Finset.mem_erase.mpr ⟨fun h ↦ hne (Prod.ext_iff.mp h).2.symm, hx₂⟩
      exact hNodup.1 (Multiset.mem_map.mpr ⟨(x, j₂), hx₂_s, rfl⟩)
    have hC_toFinset : C.toFinset = Finset.univ.biUnion fun j : ZMod q ↦ prodSlice Ω j := by
      rw [← image_fst_eq_biUnion_prodSlice]
      ext x
      simp [C]
    have hI_eq : J.image (· - 1) = (prodBranchSet p n q Ω).image fun a ↦ n - 1 - a := by
      ext k
      simp only [J, I, Finset.mem_image]
      constructor
      · rintro ⟨j, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, (Nat.sub_right_comm n a 1).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨n - a, ⟨a, ha, rfl⟩, Nat.sub_right_comm n a 1⟩
    rw [hC_toFinset, hI_eq] at hhom
    exact ⟨hdisj, hhom⟩

/-- First case (`|Ω| = p ^ m`) of `\label{main1}` (1): the horizontal slices `prodSlice Ω j`
are pairwise disjoint and their union is `p`-homogeneous in `ZMod (p ^ n)`. -/
theorem main1_part1 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (n m : ℕ) [NeZero q] {Ω : Finset (ZMod (p ^ n) × ZMod q)}
    (hTil : ∃ T : Finset (ZMod (p ^ n) × ZMod q), IsTilingPair Ω T) (hcard : Ω.card = p ^ m) :
    Pairwise (fun j₁ j₂ : ZMod q ↦ Disjoint (prodSlice Ω j₁) (prodSlice Ω j₂)) ∧
      IsPHomogeneous p n (Finset.univ.biUnion fun j : ZMod q ↦ prodSlice Ω j) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have h := main1_part1_with_branchSet hp hq hpq n m hTil hcard
  exact ⟨h.1, isPHomogeneous_iff.mpr ⟨_, h.2⟩⟩

end Main1Part1

section Main1Part2

private lemma prime_pow_mul_prime_inj {p q m t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ^ m * q = p ^ t * q) : m = t :=
  Nat.pow_right_injective hp.one_lt (mul_right_cancel₀ hq.ne_zero h)

private lemma exists_int_coprime_crt {p n q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (u : (ZMod (p ^ n))ˣ) (v : (ZMod q)ˣ) :
    ∃ r : ℤ, IsCoprime r ((p ^ n : ℕ) : ℤ) ∧ IsCoprime r (q : ℤ) ∧
      (r : ZMod (p ^ n)) = (u : ZMod (p ^ n)) ∧ (r : ZMod q) = (v : ZMod q) := by
  let e := crtEquiv p n q hp hq hpq
  let x : ZMod (p ^ n * q) := e.symm ((u : ZMod (p ^ n)), (v : ZMod q))
  have hx : ((x.val : ZMod (p ^ n)), (x.val : ZMod q)) =
      ((u : ZMod (p ^ n)), (v : ZMod q)) := by
    rw [← crtEquiv_apply_val p n q hp hq hpq x]
    exact e.apply_symm_apply _
  have hu_eq : (x.val : ZMod (p ^ n)) = (u : ZMod (p ^ n)) := (Prod.ext_iff.mp hx).1
  have hv_eq : (x.val : ZMod q) = (v : ZMod q) := (Prod.ext_iff.mp hx).2
  have hcop_pn : x.val.Coprime (p ^ n) :=
    (ZMod.isUnit_iff_coprime x.val (p ^ n)).mp (hu_eq ▸ u.isUnit)
  have hcop_q : x.val.Coprime q :=
    (ZMod.isUnit_iff_coprime x.val q).mp (hv_eq ▸ v.isUnit)
  exact ⟨(x.val : ℤ), Int.isCoprime_iff_nat_coprime.mpr hcop_pn,
    Int.isCoprime_iff_nat_coprime.mpr hcop_q, by simpa using hu_eq, by simpa using hv_eq⟩

private lemma mem_prodZeroSet_image_zero_iff {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (T₀ : Finset (ZMod M₁)) (g : ZMod M₁ × ZMod M₂) :
    g ∈ prodZeroSet (T₀.image fun x ↦ (x, (0 : ZMod M₂))) ↔ g.1 ∈ zmodZeroSet T₀ := by
  rw [mem_prodZeroSet_iff, mem_zmodZeroSet_iff, indicatorFourier_def, indicatorFourier_def]
  have hinj : Function.Injective (fun x : ZMod M₁ ↦ (x, (0 : ZMod M₂))) :=
    fun x₁ x₂ h ↦ (Prod.ext_iff.mp h).1
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Eq.congr ?_ rfl
  exact Finset.sum_congr rfl fun t _ ↦ by simp [prodChar_apply]

private lemma isTilingPair_prodSlice_of_isTilingPair_image_zero {M₁ M₂ : ℕ}
    {Ω : Finset (ZMod M₁ × ZMod M₂)} {T₀ : Finset (ZMod M₁)}
    (hTil : IsTilingPair Ω (T₀.image fun x ↦ (x, (0 : ZMod M₂)))) (i : ZMod M₂) :
    IsTilingPair (prodSlice Ω i) T₀ := by
  rw [isTilingPair_iff_existsUnique] at hTil ⊢
  intro x
  obtain ⟨⟨ω, τ⟩, ⟨hωτ, hsum⟩, huniq⟩ := hTil (x, i)
  rcases Finset.mem_product.mp hωτ with ⟨hω, hτ⟩
  rcases Finset.mem_image.mp hτ with ⟨t₀, ht₀, rfl⟩
  have hω2 : ω.2 = i := by simpa using (Prod.ext_iff.mp hsum).2
  have hω1 : ω.1 + t₀ = x := (Prod.ext_iff.mp hsum).1
  have hω_slice : ω.1 ∈ prodSlice Ω i := mem_prodSlice_iff.mpr (by rwa [← hω2])
  refine ⟨(ω.1, t₀), ⟨Finset.mem_product.mpr ⟨hω_slice, ht₀⟩, hω1⟩, ?_⟩
  rintro ⟨a, t⟩ ⟨hat, hat_sum⟩
  rcases Finset.mem_product.mp hat with ⟨ha, ht⟩
  have hmem : ((a, i), (t, (0 : ZMod M₂))) ∈ Ω ×ˢ (T₀.image fun x ↦ (x, (0 : ZMod M₂))) :=
    Finset.mem_product.mpr ⟨mem_prodSlice_iff.mp ha, Finset.mem_image_of_mem _ ht⟩
  have heq := huniq ((a, i), (t, (0 : ZMod M₂))) ⟨hmem, Prod.ext hat_sum (add_zero i)⟩
  exact Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp heq).1).1
    (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1

/-- Second case (`|Ω| = p ^ m * q`) of `\label{main1}` (2) with explicit common branched level
set `(prodBranchSet p n q Ω).image fun a ↦ n - 1 - a`. -/
theorem main1_part2_with_branchSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (n m : ℕ) [NeZero (p ^ n)] [NeZero q] {Ω : Finset (ZMod (p ^ n) × ZMod q)}
    (hTil : ∃ T : Finset (ZMod (p ^ n) × ZMod q), IsTilingPair Ω T) (hcard : Ω.card = p ^ m * q) :
    ∀ i : ZMod q, (prodSlice Ω i).card = p ^ m ∧
      IsPHomogeneousWith p n (prodSlice Ω i) ((prodBranchSet p n q Ω).image fun a ↦ n - 1 - a) := by
  have : NeZero (p ^ n * q) := ⟨mul_ne_zero (pow_ne_zero n hp.ne_zero) hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨T, hΩT⟩ := hTil
  obtain ⟨t, ht_le, ht_card, hbr_card, _, _⟩ := zpnZq_tiling_card_and_branchSet hp hq hpq hΩT
  have htm : t = m := by
    rcases ht_card with ht_eq | ht_eq
    · exact absurd (hcard.symm.trans ht_eq).symm (prime_pow_ne_mul_prime hp hq hpq)
    · exact (prime_pow_mul_prime_inj hp hq (hcard.symm.trans ht_eq)).symm
  rw [htm] at ht_le ht_card hbr_card
  have hm_le : m ≤ n := ht_le
  let e := crtEquiv p n q hp hq hpq
  let Ω' : Finset (ZMod (p ^ n * q)) := Ω.map e.symm.toEquiv.toEmbedding
  let T' : Finset (ZMod (p ^ n * q)) := T.map e.symm.toEquiv.toEmbedding
  have hΩ_eq : Ω'.map e.toEquiv.toEmbedding = Ω := by
    ext x
    simp [Ω']
  have hT_eq : T'.map e.toEquiv.toEmbedding = T := by
    ext x
    simp [T']
  have hTil' : IsTilingPair Ω' T' :=
    (isTilingPair_map_crtEquiv_iff hp hq hpq Ω' T').mp (by rwa [hΩ_eq, hT_eq])
  have hT'_card : T'.card = p ^ (n - m) := by
    have hmul := hTil'.card_mul_card
    rw [ZMod.card, Finset.card_map, hcard] at hmul
    have hsplit : p ^ n * q = (p ^ m * q) * p ^ (n - m) := by
      calc p ^ n * q = (p ^ m * p ^ (n - m)) * q := by
            rw [← pow_add, Nat.add_sub_cancel' hm_le]
        _ = (p ^ m * q) * p ^ (n - m) := by ring
    have hmul' : (p ^ m * q) * T'.card = (p ^ m * q) * p ^ (n - m) := hmul.trans hsplit
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero m hp.ne_zero) hq.ne_zero) hmul'
  have hp_n_lt : p ^ n < p ^ n * q := lt_mul_of_one_lt_right (pow_pos hp.pos n) hq.one_lt
  have hpn_ne : ((p ^ n : ℕ) : ZMod (p ^ n * q)) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hp_n_lt, ZMod.val_zero] at hv
    exact pow_ne_zero n hp.ne_zero hv
  have hfac_q : (p ^ n * q).factorization q = 1 := by
    rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
      hp.factorization_pow, Finsupp.single_eq_of_ne hpq.symm, hq.factorization,
      Finsupp.single_eq_same, zero_add]
  have hndvd_q : ¬ q ∣ T'.card := by
    rw [hT'_card]
    intro hdvd
    exact hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hdvd))
  have hnot_T' : ((p ^ n : ℕ) : ZMod (p ^ n * q)) ∉ zmodZeroSet T' := by
    intro hmem
    rw [← aeval_primRoot_setMaskPoly_eq_zero_iff_mem_zmodZeroSet,
      ZMod.val_natCast_of_lt hp_n_lt] at hmem
    have hdiv_q : (p ^ n * q) / q ^ 1 = p ^ n := by rw [pow_one, Nat.mul_div_cancel _ hq.pos]
    have hdvd_card := pow_card_dvd_card_of_prime_pow_zero hq T'
    have h1_mem : 1 ∈ (Finset.Icc 1 ((p ^ n * q).factorization q)).filter fun d ↦
        Polynomial.aeval (primRootExp (p ^ n * q) ^ ((p ^ n * q) / q ^ d))
          (ZMod.setMaskPoly T') = 0 := by
      rw [Finset.mem_filter, Finset.mem_Icc, hfac_q]
      refine ⟨⟨le_rfl, le_rfl⟩, ?_⟩
      rwa [hdiv_q]
    have hpos_card : 1 ≤ ((Finset.Icc 1 ((p ^ n * q).factorization q)).filter fun d ↦
        Polynomial.aeval (primRootExp (p ^ n * q) ^ ((p ^ n * q) / q ^ d))
          (ZMod.setMaskPoly T') = 0).card := Finset.card_pos.mpr ⟨1, h1_mem⟩
    exact hndvd_q (dvd_trans (by simpa using pow_dvd_pow q hpos_card) hdvd_card)
  have hpn_zero_Ω' : ((p ^ n : ℕ) : ZMod (p ^ n * q)) ∈ zmodZeroSet Ω' :=
    (hTil'.mem_zmodZeroSet_or_mem_zmodZeroSet hpn_ne).resolve_right hnot_T'
  have hcyc_q : Polynomial.cyclotomic q ℤ ∣ ZMod.setMaskPoly Ω' := by
    have hdiv : (p ^ n * q) / p ^ n = q := Nat.mul_div_cancel_left q (pow_pos hp.pos n)
    have hmem :
        Polynomial.aeval (primRootExp (p ^ n * q) ^ p ^ n) (ZMod.setMaskPoly Ω') = 0 := by
      have hval : ((p ^ n : ℕ) : ZMod (p ^ n * q)).val = p ^ n :=
        ZMod.val_natCast_of_lt hp_n_lt
      have h0 := (aeval_primRoot_setMaskPoly_eq_zero_iff_mem_zmodZeroSet Ω' _).mpr hpn_zero_Ω'
      rwa [hval] at h0
    have hc := (aeval_primRoot_pow_setMaskPoly_iff_cyclotomic_dvd ⟨q, rfl⟩ Ω').mp hmem
    rwa [hdiv] at hc
  have hq_mem : q ∈ ZMod.primePowCyclotomicDivisors Ω' :=
    ZMod.mem_primePowCyclotomicDivisors_iff.mpr
      ⟨⟨p ^ n, (mul_comm q (p ^ n)).symm⟩, hq.isPrimePow, hcyc_q⟩
  have hT2 : ZMod.SatisfiesT2 Ω' :=
    (isTilingPair_zmod_primePowMulPrime_satisfiesT1_satisfiesT2 hp hq hpq hTil').2
  have hpa_zero_Ω' : ∀ a ∈ cyclicBranchSet p n q Ω',
      ((p ^ a : ℕ) : ZMod (p ^ n * q)) ∈ zmodZeroSet Ω' := by
    intro a ha
    rcases mem_cyclicBranchSet_iff.mp ha with ⟨ha_lt, ha_mem⟩
    have hpaq_lt : p ^ a * q < p ^ n * q :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt ha_lt) hq.pos
    have hpaq_dvd : p ^ a * q ∣ p ^ n * q := mul_dvd_mul_right (pow_dvd_pow p ha_lt.le) q
    have hdiv_paq : (p ^ n * q) / (p ^ a * q) = p ^ (n - a) := by
      have hmul : p ^ n * q = (p ^ a * q) * p ^ (n - a) := by
        calc p ^ n * q = (p ^ a * p ^ (n - a)) * q := by
              rw [← pow_add, Nat.add_sub_cancel' ha_lt.le]
          _ = (p ^ a * q) * p ^ (n - a) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (mul_pos (pow_pos hp.pos a) hq.pos)]
    have hcyc_pna : Polynomial.cyclotomic (p ^ (n - a)) ℤ ∣ ZMod.setMaskPoly Ω' := by
      have hc := (aeval_primRoot_pow_setMaskPoly_iff_cyclotomic_dvd hpaq_dvd Ω').mp (by
        have hval : ((p ^ a * q : ℕ) : ZMod (p ^ n * q)).val = p ^ a * q :=
          ZMod.val_natCast_of_lt hpaq_lt
        rw [← hval, aeval_primRoot_setMaskPoly_eq_zero_iff_mem_zmodZeroSet]
        exact ha_mem)
      rwa [hdiv_paq] at hc
    have hpna_mem : p ^ (n - a) ∈ ZMod.primePowCyclotomicDivisors Ω' :=
      ZMod.mem_primePowCyclotomicDivisors_iff.mpr
        ⟨(pow_dvd_pow p (Nat.sub_le n a)).trans ⟨q, rfl⟩, hp.isPrimePow.pow (by omega), hcyc_pna⟩
    have hcop : Nat.Coprime (p ^ (n - a)) q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left (n - a)
    have hne : p ^ (n - a) ≠ q := by
      intro heq
      have hpdvd : p ∣ q := heq ▸ dvd_pow_self p (by omega)
      exact hpq ((hq.dvd_iff_eq hp.ne_one).mp hpdvd).symm
    have hS_sub : ({p ^ (n - a), q} : Finset ℕ) ⊆ ZMod.primePowCyclotomicDivisors Ω' := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hpna_mem
      · rw [Finset.mem_singleton.mp hs']; exact hq_mem
    have hS_pair : (({p ^ (n - a), q} : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
      intro x hx y hy hne'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hne'
      · exact hcop
      · exact hcop.symm
      · exact absurd rfl hne'
    have hcyc_prod :=
      ZMod.satisfiesT2_iff.mp hT2 {p ^ (n - a), q} hS_sub hS_pair (Finset.insert_nonempty _ _)
    rw [Finset.prod_pair hne] at hcyc_prod
    have hpa_lt : p ^ a < p ^ n * q :=
      (Nat.pow_lt_pow_right hp.one_lt ha_lt).trans hp_n_lt
    have hpa_dvd : p ^ a ∣ p ^ n * q := (pow_dvd_pow p ha_lt.le).trans ⟨q, rfl⟩
    have hdiv_pa : (p ^ n * q) / p ^ a = p ^ (n - a) * q := by
      have hmul : p ^ n * q = p ^ a * (p ^ (n - a) * q) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ha_lt.le]
      rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
    rw [← hdiv_pa] at hcyc_prod
    have haeval := (aeval_primRoot_pow_setMaskPoly_iff_cyclotomic_dvd hpa_dvd Ω').mpr hcyc_prod
    rw [← ZMod.val_natCast_of_lt hpa_lt] at haeval
    exact (aeval_primRoot_setMaskPoly_eq_zero_iff_mem_zmodZeroSet Ω' _).mp haeval
  have hzero_left : ∀ j : ZMod q, j ≠ 0 → ((0 : ZMod (p ^ n)), j) ∈ prodZeroSet Ω := by
    intro j hj
    have h0q : ((0 : ZMod (p ^ n)), ((p ^ n : ℕ) : ZMod q)) ∈ prodZeroSet Ω := by
      have heq : e ((p ^ n : ℕ) : ZMod (p ^ n * q)) =
          ((0 : ZMod (p ^ n)), ((p ^ n : ℕ) : ZMod q)) := by
        rw [crtEquiv_natCast]
        ext <;> simp
      rw [← heq, ← hΩ_eq]
      exact (crtEquiv_mem_prodZeroSet_map_crtEquiv_iff hp hq hpq Ω' _).mpr hpn_zero_Ω'
    have hpn_q_ne : ((p ^ n : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h0))
    let c : ZMod q := j * ((p ^ n : ℕ) : ZMod q)⁻¹
    have hc_ne : c ≠ 0 := mul_ne_zero hj (inv_ne_zero hpn_q_ne)
    obtain ⟨r, hr1, hr2, _, hr_q⟩ := exists_int_coprime_crt hp hq hpq 1 (Ne.isUnit hc_ne).unit
    have hscaled := prodZeroSet_zsmul hr1 hr2 h0q
    have hpair : ((r : ZMod (p ^ n)) * 0, (r : ZMod q) * ((p ^ n : ℕ) : ZMod q)) = (0, j) := by
      ext
      · simp
      · dsimp only
        rw [hr_q, IsUnit.unit_spec]
        dsimp only [c]
        rw [mul_assoc, inv_mul_cancel₀ hpn_q_ne, mul_one]
    rwa [hpair] at hscaled
  have hbranch_zero : ∀ a ∈ prodBranchSet p n q Ω, ∀ j : ZMod q,
      (((p ^ a : ℕ) : ZMod (p ^ n)), j) ∈ prodZeroSet Ω := by
    intro a ha j
    by_cases hj : j = 0
    · subst hj
      exact (mem_prodBranchSet_iff.mp ha).2
    · have ha' : a ∈ cyclicBranchSet p n q Ω' := by
        rwa [← prodBranchSet_map_crtEquiv hp hq hpq Ω', hΩ_eq]
      have hpa_q : (((p ^ a : ℕ) : ZMod (p ^ n)), ((p ^ a : ℕ) : ZMod q)) ∈ prodZeroSet Ω := by
        rw [← crtEquiv_natCast p n q hp hq hpq (p ^ a), ← hΩ_eq]
        exact (crtEquiv_mem_prodZeroSet_map_crtEquiv_iff hp hq hpq Ω' _).mpr (hpa_zero_Ω' a ha')
      have hpa_q_ne : ((p ^ a : ℕ) : ZMod q) ≠ 0 := by
        intro h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        exact hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h0))
      let c : ZMod q := j * ((p ^ a : ℕ) : ZMod q)⁻¹
      have hc_ne : c ≠ 0 := mul_ne_zero hj (inv_ne_zero hpa_q_ne)
      obtain ⟨r, hr1, hr2, hr_pn, hr_q⟩ :=
        exists_int_coprime_crt hp hq hpq 1 (Ne.isUnit hc_ne).unit
      have hscaled := prodZeroSet_zsmul hr1 hr2 hpa_q
      have hpair : ((r : ZMod (p ^ n)) * ((p ^ a : ℕ) : ZMod (p ^ n)),
          (r : ZMod q) * ((p ^ a : ℕ) : ZMod q)) = (((p ^ a : ℕ) : ZMod (p ^ n)), j) := by
        ext
        · dsimp only
          rw [hr_pn, Units.val_one, one_mul]
        · dsimp only
          rw [hr_q, IsUnit.unit_spec]
          dsimp only [c]
          rw [mul_assoc, inv_mul_cancel₀ hpa_q_ne, mul_one]
      rwa [hpair] at hscaled
  let I : Finset ℕ := (prodBranchSet p n q Ω).image fun a ↦ n - 1 - a
  have hI_sub : I ⊆ Finset.range n := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
    have ha_lt := (mem_prodBranchSet_iff.mp ha).1
    exact Finset.mem_range.mpr (by omega)
  have hI_card : I.card = m := by
    rw [Finset.card_image_of_injOn, hbr_card]
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 := (mem_prodBranchSet_iff.mp ha₁).1
    have h2 := (mem_prodBranchSet_iff.mp ha₂).1
    dsimp only at heq
    omega
  let T₀ : Finset (ZMod (p ^ n)) := dualDigitTile p n I
  let Tprod : Finset (ZMod (p ^ n) × ZMod q) := T₀.image fun x ↦ (x, (0 : ZMod q))
  have hT₀_card : T₀.card = p ^ (n - m) := by
    rw [card_dualDigitTile hp hI_sub, hI_card]
  have hTprod_card : Tprod.card = p ^ (n - m) := by
    have hinj : Function.Injective (fun x : ZMod (p ^ n) ↦ (x, (0 : ZMod q))) :=
      fun x₁ x₂ h ↦ (Prod.ext_iff.mp h).1
    rw [Finset.card_image_of_injective _ hinj, hT₀_card]
  have hTil_Tprod : IsTilingPair Ω Tprod := by
    rw [isTilingPair_iff_card_and_prodZeroSet_union]
    refine ⟨?_, ?_⟩
    · rw [hcard, hTprod_card]
      calc (p ^ m * q) * p ^ (n - m) = (p ^ m * p ^ (n - m)) * q := by ring
        _ = p ^ n * q := by rw [← pow_add, Nat.add_sub_cancel' hm_le]
    · ext g
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
      · intro h0
        subst h0
        rcases hg with hgΩ | hgT
        · rw [mem_prodZeroSet_iff, indicatorFourier_def] at hgΩ
          simp only [prodChar_zero, one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
            Nat.cast_eq_zero, hcard] at hgΩ
          exact mul_ne_zero (pow_ne_zero m hp.ne_zero) hq.ne_zero hgΩ
        · rw [mem_prodZeroSet_iff, indicatorFourier_def] at hgT
          simp only [prodChar_zero, one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
            Nat.cast_eq_zero, hTprod_card] at hgT
          exact pow_ne_zero (n - m) hp.ne_zero hgT
      · by_cases hg1 : g.1 = 0
        · have hg2 : g.2 ≠ 0 := fun h2 ↦ hg (Prod.ext hg1 h2)
          exact Or.inl (by simpa [hg1] using hzero_left g.2 hg2)
        · have hg1_pos : 0 < g.1.val := Nat.pos_of_ne_zero fun h0 ↦
            hg1 (by rw [← ZMod.natCast_zmod_val g.1, h0, Nat.cast_zero])
          let a := g.1.val.factorization p
          have ha_lt : a < n := by
            by_contra hge
            have hdvd : p ^ n ∣ g.1.val :=
              (pow_dvd_pow p (not_lt.mp hge)).trans (Nat.ordProj_dvd g.1.val p)
            exact absurd (Nat.le_of_dvd hg1_pos hdvd) (ZMod.val_lt g.1).not_ge
          let u₀ := g.1.val / p ^ a
          have hg1_decomp : p ^ a * u₀ = g.1.val := Nat.ordProj_mul_ordCompl_eq_self g.1.val p
          have hnot_dvd_u₀ : ¬ p ∣ u₀ := by
            intro hdvd
            rcases hdvd with ⟨k, hk⟩
            have hpa1 : p ^ (a + 1) ∣ g.1.val :=
              ⟨k, by rw [← hg1_decomp, hk, pow_succ']; ring⟩
            have hle := (hp.pow_dvd_iff_le_factorization hg1_pos.ne').mp hpa1
            omega
          have hu₀_cop : u₀.Coprime (p ^ n) :=
            (hp.coprime_iff_not_dvd.mpr hnot_dvd_u₀).symm.pow_right n
          by_cases ha_mem : a ∈ prodBranchSet p n q Ω
          · obtain ⟨r, hr1, hr2, hr_pn, hr_q⟩ :=
              exists_int_coprime_crt hp hq hpq (ZMod.unitOfCoprime u₀ hu₀_cop) 1
            have hscaled := prodZeroSet_zsmul hr1 hr2 (hbranch_zero a ha_mem g.2)
            have hpair : ((r : ZMod (p ^ n)) * ((p ^ a : ℕ) : ZMod (p ^ n)),
                (r : ZMod q) * g.2) = g := by
              ext
              · dsimp only
                rw [hr_pn, ZMod.coe_unitOfCoprime, ← Nat.cast_mul, mul_comm u₀, hg1_decomp,
                  ZMod.natCast_zmod_val]
              · dsimp only
                rw [hr_q, Units.val_one, one_mul]
            exact Or.inl (hpair ▸ hscaled)
          · let j := n - 1 - a
            have hj_mem : j ∈ Finset.range n \ I := by
              rw [Finset.mem_sdiff, Finset.mem_range]
              refine ⟨by omega, ?_⟩
              intro hjI
              rcases Finset.mem_image.mp hjI with ⟨a', ha', ha'_eq⟩
              have ha'_lt := (mem_prodBranchSet_iff.mp ha').1
              have heq : a' = a := by dsimp only [j] at ha'_eq; omega
              exact ha_mem (heq ▸ ha')
            have hpa_T₀ : ((p ^ a : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet T₀ := by
              have h := mem_zmodZeroSet_dualDigitTile hp I hj_mem
              rwa [show n - 1 - j = a by dsimp only [j]; omega] at h
            have hg1_T₀ : g.1 ∈ zmodZeroSet T₀ := by
              have hr : IsCoprime (u₀ : ℤ) ((p ^ n : ℕ) : ℤ) :=
                Int.isCoprime_iff_nat_coprime.mpr hu₀_cop
              have hs := zmodZeroSet_zsmul hr hpa_T₀
              have heq : ((u₀ : ℤ) : ZMod (p ^ n)) * ((p ^ a : ℕ) : ZMod (p ^ n)) = g.1 := by
                rw [Int.cast_natCast, ← Nat.cast_mul, mul_comm u₀, hg1_decomp,
                  ZMod.natCast_zmod_val]
              rwa [heq] at hs
            exact Or.inr ((mem_prodZeroSet_image_zero_iff T₀ g).mpr hg1_T₀)
  intro i
  have hTil_i : IsTilingPair (prodSlice Ω i) T₀ :=
    isTilingPair_prodSlice_of_isTilingPair_image_zero hTil_Tprod i
  have hcard_i : (prodSlice Ω i).card = p ^ m := by
    have hmul := hTil_i.card_mul_card
    rw [ZMod.card, hT₀_card] at hmul
    have hpow : p ^ n = p ^ m * p ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hm_le]
    have hmul' : (prodSlice Ω i).card * p ^ (n - m) = p ^ m * p ^ (n - m) := hmul.trans hpow
    exact mul_right_cancel₀ (pow_ne_zero (n - m) hp.ne_zero) hmul'
  refine ⟨hcard_i, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | _
  · have hbr_emp : prodBranchSet p n q Ω = ∅ := Finset.card_eq_zero.mp hbr_card
    rw [pow_zero] at hcard_i
    rw [hbr_emp, Finset.image_empty]
    exact isPHomogeneousWith_of_card_eq_one hcard_i
  · have hne_i : (prodSlice Ω i).Nonempty :=
      Finset.card_pos.mp (by rw [hcard_i]; exact pow_pos hp.pos m)
    have hsub_i : prodBranchSet p n q Ω ⊆ Finset.range n :=
      fun a ha ↦ Finset.mem_range.mpr (mem_prodBranchSet_iff.mp ha).1
    have hzero_i : ∀ a ∈ prodBranchSet p n q Ω,
        ((p ^ a : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet (prodSlice Ω i) := fun a ha ↦
      zmodZeroSet_prodSlice_of_forall (hbranch_zero a ha) i
    exact (isPHomogeneousWith_of_branchSet_card_eq hp hne_i hcard_i.le hsub_i hbr_card hzero_i).2

/-- Second case (`|Ω| = p ^ m * q`) of `\label{main1}` (2): every horizontal slice `prodSlice Ω i`
has cardinality `p ^ m`, and all slices `prodSlice Ω i` are `p`-homogeneous with a common
branched level set `I`. -/
theorem main1_part2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (n m : ℕ) {Ω : Finset (ZMod (p ^ n) × ZMod q)}
    (hTil : ∃ T : Finset (ZMod (p ^ n) × ZMod q), IsTilingPair Ω T) (hcard : Ω.card = p ^ m * q) :
    (∀ i : ZMod q, (prodSlice Ω i).card = p ^ m) ∧
      ∃ I : Finset ℕ, ∀ i : ZMod q, IsPHomogeneousWith p n (prodSlice Ω i) I := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have h := main1_part2_with_branchSet hp hq hpq n m hTil hcard
  exact ⟨fun i ↦ (h i).1, (prodBranchSet p n q Ω).image fun a ↦ n - 1 - a, fun i ↦ (h i).2⟩

end Main1Part2

section Main1Combined

/-- Structural characterization of tiles in `ZMod (p ^ n) × ZMod q`:
for distinct primes `p, q` and any tile `Ω ⊆ ZMod (p ^ n) × ZMod q`, there exists `m ≤ n`
such that either `|Ω| = p ^ m`, the slices `prodSlice Ω j` are pairwise disjoint, and their
union is `p`-homogeneous, or `|Ω| = p ^ m * q`, every slice `prodSlice Ω i` has size `p ^ m`,
and all slices `prodSlice Ω i` are `p`-homogeneous with a common branched level set. -/
theorem main1 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (n : ℕ) [NeZero q] {Ω : Finset (ZMod (p ^ n) × ZMod q)}
    (hTil : ∃ T : Finset (ZMod (p ^ n) × ZMod q), IsTilingPair Ω T) :
    ∃ m ≤ n,
      (Ω.card = p ^ m ∧
        Pairwise (fun j₁ j₂ : ZMod q ↦ Disjoint (prodSlice Ω j₁) (prodSlice Ω j₂)) ∧
        IsPHomogeneous p n (Finset.univ.biUnion fun j : ZMod q ↦ prodSlice Ω j)) ∨
      (Ω.card = p ^ m * q ∧
        (∀ i : ZMod q, (prodSlice Ω i).card = p ^ m) ∧
        ∃ I : Finset ℕ, ∀ i : ZMod q, IsPHomogeneousWith p n (prodSlice Ω i) I) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  obtain ⟨T, hΩT⟩ := hTil
  obtain ⟨m, hm_le, hm_card, _, _, _⟩ := zpnZq_tiling_card_and_branchSet hp hq hpq hΩT
  refine ⟨m, hm_le, ?_⟩
  rcases hm_card with h1 | h2
  · obtain ⟨hdisj, hhom⟩ := main1_part1 hp hq hpq n m ⟨T, hΩT⟩ h1
    exact Or.inl ⟨h1, hdisj, hhom⟩
  · obtain ⟨hcards, I, hhom⟩ := main1_part2 hp hq hpq n m ⟨T, hΩT⟩ h2
    exact Or.inr ⟨h2, hcards, I, hhom⟩

end Main1Combined

end Papers.arxiv_2411_02696
