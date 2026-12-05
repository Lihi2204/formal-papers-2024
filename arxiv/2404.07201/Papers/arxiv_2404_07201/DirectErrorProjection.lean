module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Gretchen L. Matthews,
   Welington Santos, "Fractional decoding of algebraic geometry codes over extension fields",
   arXiv:2404.07201 (v1), https://arxiv.org/abs/2404.07201. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07201.InterleavedProbabilistic

import Mathlib.FieldTheory.Finiteness

/-!
# Symbol-Level Virtual-Projection Error Map and Fiber Uniformity

This module defines the `B`-linear symbol error projection `directErrorProjection : F →ₗ[B] B^m`
induced by the direct virtual-projection download formula (`\label{E:dit}`), proves surjectivity
and uniform fiber cardinality `q^(l - m)` whenever `m < l` and at most one annihilator `p_t`
vanishes at each evaluation point, and computes the exact preimage count and failure-probability
bound for `badBMSErrors` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For complete `F`-error counting and probability bounds including vectors whose projection
vanishes at one or more error coordinates, see
`Papers/arxiv-2404.07201/InterleavedErrorProjection.lean` and
`Papers/arxiv-2404.07201/InterleavedGlobalRecovery.lean`.

## Main declarations

- `Papers.«arxiv-2404.07201».directErrorProjection`,
  `Papers.«arxiv-2404.07201».directErrorProjection_surjective`,
  `Papers.«arxiv-2404.07201».natCard_fiber_directErrorProjection`,
  `Papers.«arxiv-2404.07201».card_fiber_directErrorProjection`,
  `Papers.«arxiv-2404.07201».card_fiber_directErrorProjection_nonzero`: symbol-level `F → B^m`
  projection map and uniform fiber size `q^(l - m)`.
- `Papers.«arxiv-2404.07201».directErrorArray`,
  `Papers.«arxiv-2404.07201».card_fiber_directErrorArray`,
  `Papers.«arxiv-2404.07201».card_preimage_nonzeroErrorArray`: column-wise projection on
  support `E` and preimage cardinality `S.card * q^((l - m) * |E|)`.
- `Papers.«arxiv-2404.07201».card_preimage_badBMSErrors_eq`,
  `Papers.«arxiv-2404.07201».prob_preimage_badBMSErrors_le_threshold`: exact preimage count and
  threshold bound on preimages of `badBMSErrors`.

## Source correspondence

- `FDONTC.tex` (`arXiv:2404.07201v1`), Section 3.1
  (`\label{E:dit}`, lines 382–408) and Section 3.3 (`\label{P:interleaved}`, lines 600–606).
-/

public section

namespace Papers.arxiv_2404_07201

open TauCeti TauCeti.AlgebraicGeometry

section DirectErrorProjection

/-- `B`-linear map sending a symbol error `e_j : F` to its `m` downloaded virtual-projection
error entries `(directDownloadEntry hm ζ pCol e_j t)_{t : Fin m}`. -/
noncomputable def directErrorProjection {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pCol : Fin m → B) :
    F →ₗ[B] (Fin m → B) where
  toFun e := fun t ↦ directDownloadEntry hm ζ pCol e t
  map_add' x y := funext fun t ↦ directDownloadEntry_add hm ζ pCol x y t
  map_smul' a x := funext fun t ↦ directDownloadEntry_smul hm ζ pCol a x t

theorem directErrorProjection_def {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pCol : Fin m → B) (e : F) :
    directErrorProjection hm ζ pCol e = fun t ↦ directDownloadEntry hm ζ pCol e t := by rfl

@[simp, grind =]
theorem directErrorProjection_apply {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pCol : Fin m → B) (e : F) (t : Fin m) :
    directErrorProjection hm ζ pCol e t = directDownloadEntry hm ζ pCol e t := by rfl

private theorem trace_mul_sum_dual {B F κ : Type*} [Field B] [Field F] [Algebra B F]
    {l : ℕ} {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (u : Finset κ) (a : κ → B) (idx : κ → Fin l) (s : Fin l) :
    Algebra.trace B F (ζ s * ∑ k ∈ u, a k • ν (idx k)) =
      ∑ k ∈ u, if s = idx k then a k else 0 := by
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, hDual.trace_mul_eq]
  split_ifs <;> simp

/-- Surjectivity of `directErrorProjection`: whenever `m < l`, `(ζ, ν)` is a trace-dual pair,
and at most one `t : Fin m` satisfies `pCol t = 0`, `directErrorProjection` is surjective onto
`Fin m → B`. -/
theorem directErrorProjection_surjective {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m < l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (pCol : Fin m → B) (hp0 : ∀ t₁ t₂ : Fin m, pCol t₁ = 0 → pCol t₂ = 0 → t₁ = t₂) :
    Function.Surjective (directErrorProjection hm.le ζ pCol) := by
  classical
  intro u
  by_cases hex : ∃ t0 : Fin m, pCol t0 = 0
  · obtain ⟨t0, ht0⟩ := hex
    let s0 : Fin l := ⟨0, by omega⟩
    let c : Fin m → B := fun t ↦ if t = t0 then 0 else (u t - u t0) * (pCol t ^ (l - m))⁻¹
    let e : F := u t0 • ν s0 + ∑ t : Fin m, c t • ν ⟨l - m + t.1, by omega⟩
    refine ⟨e, funext fun t ↦ ?_⟩
    rw [directErrorProjection_apply, directDownloadEntry_def]
    have htr_top : Algebra.trace B F (ζ ⟨l - m + t.1, by omega⟩ * e) = c t := by
      dsimp only [e]
      rw [mul_add, map_add, Algebra.mul_smul_comm, map_smul, smul_eq_mul, hDual.trace_mul_eq,
        trace_mul_sum_dual hDual]
      have hne0 : (⟨l - m + t.1, by omega⟩ : Fin l) ≠ s0 := by
        intro h; have := congrArg Fin.val h; dsimp [s0] at this; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), mul_zero, zero_add,
        Finset.sum_eq_single t]
      · simp
      · intro t' _ ht't
        refine ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext ?_) ht't
        have := congrArg Fin.val h; dsimp at this; omega
      · intro h; exact absurd (Finset.mem_univ t) h
    have htr_low : ∀ s : Fin (l - m),
        Algebra.trace B F (ζ ⟨s.1, by omega⟩ * e) = if s.1 = 0 then u t0 else 0 := by
      intro s; dsimp only [e]
      rw [mul_add, map_add, Algebra.mul_smul_comm, map_smul, smul_eq_mul, hDual.trace_mul_eq,
        trace_mul_sum_dual hDual]
      have hsum0 : (∑ t' : Fin m,
          if (⟨s.1, by omega⟩ : Fin l) = ⟨l - m + t'.1, by omega⟩ then c t' else 0) = 0 :=
        Finset.sum_eq_zero fun t' _ ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
      rw [hsum0, add_zero]
      by_cases hs0 : s.1 = 0 <;> simp [s0, Fin.ext_iff, hs0]
    have hsum_low : (∑ s : Fin (l - m),
        Algebra.trace B F (ζ ⟨s.1, by omega⟩ * e) * pCol t ^ s.1) = u t0 := by
      let z0 : Fin (l - m) := ⟨0, by omega⟩
      rw [Finset.sum_eq_single z0]
      · rw [htr_low z0]; simp [z0]
      · intro s _ hsz
        rw [htr_low s, ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hsz), zero_mul]
      · intro h; exact absurd (Finset.mem_univ z0) h
    rw [htr_top, hsum_low]
    by_cases htt0 : t = t0
    · simp [c, htt0]
    · simp only [c]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htt0), mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero (l - m) fun h ↦ htt0 (hp0 t t0 h ht0)), mul_one]
      ring
  · push Not at hex
    let c : Fin m → B := fun t ↦ u t * (pCol t ^ (l - m))⁻¹
    let e : F := ∑ t : Fin m, c t • ν ⟨l - m + t.1, by omega⟩
    refine ⟨e, funext fun t ↦ ?_⟩
    rw [directErrorProjection_apply, directDownloadEntry_def]
    have htr_top : Algebra.trace B F (ζ ⟨l - m + t.1, by omega⟩ * e) = c t := by
      dsimp only [e]; rw [trace_mul_sum_dual hDual, Finset.sum_eq_single t]
      · simp
      · intro t' _ ht't
        refine ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext ?_) ht't
        have := congrArg Fin.val h; dsimp at this; omega
      · intro h; exact absurd (Finset.mem_univ t) h
    have hsum_low : (∑ s : Fin (l - m),
        Algebra.trace B F (ζ ⟨s.1, by omega⟩ * e) * pCol t ^ s.1) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have htr0 : Algebra.trace B F (ζ ⟨s.1, by omega⟩ * e) = 0 := by
        dsimp only [e]; rw [trace_mul_sum_dual hDual]
        exact Finset.sum_eq_zero fun t' _ ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
      rw [htr0, zero_mul]
    rw [htr_top, hsum_low, add_zero]
    simp only [c, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hex t)), mul_one]

/-- Every fiber `{e : F | directErrorProjection hm.le ζ pCol e = y}` has exact `Nat.card`
equal to `(Fintype.card B) ^ (l - m)`. -/
theorem natCard_fiber_directErrorProjection {B F : Type*} [Field B] [Field F] [Algebra B F]
    [Fintype B] {l m : ℕ} (hm : m < l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (pCol : Fin m → B) (hp0 : ∀ t₁ t₂ : Fin m, pCol t₁ = 0 → pCol t₂ = 0 → t₁ = t₂)
    (y : Fin m → B) :
    Nat.card {e : F // directErrorProjection hm.le ζ pCol e = y} =
      Fintype.card B ^ (l - m) := by
  let φ := directErrorProjection hm.le ζ pCol
  have hsurj : Function.Surjective φ := directErrorProjection_surjective hm hDual pCol hp0
  obtain ⟨e0, he0⟩ := hsurj y
  have heqv : {e : F // φ e = y} ≃ LinearMap.ker φ :=
    { toFun := fun e ↦ ⟨e.1 - e0, by rw [LinearMap.mem_ker, map_sub, e.2, he0, sub_self]⟩
      invFun := fun k ↦ ⟨e0 + k.1, by
        rw [map_add, he0, LinearMap.mem_ker.mp k.2, add_zero]⟩
      left_inv := fun e ↦ Subtype.ext (by ring)
      right_inv := fun k ↦ Subtype.ext (by ring) }
  have _ : FiniteDimensional B F := Module.Finite.of_basis hDual.basisLeft
  have hrank : Module.finrank B (LinearMap.ker φ) = l - m := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hDual.finrank_eq,
      Module.finrank_fin_fun] at hrk; omega
  rw [Nat.card_congr heqv, Module.natCard_eq_pow_finrank (K := B) (V := LinearMap.ker φ),
    Nat.card_eq_fintype_card, hrank]

/-- Over finite fields `B` and `F`, every fiber of `directErrorProjection` has exact `Finset`
cardinality `(Fintype.card B) ^ (l - m)`. -/
theorem card_fiber_directErrorProjection {B F : Type*} [Field B] [Field F] [Algebra B F]
    [Fintype B] [Fintype F] [DecidableEq B]
    {l m : ℕ} (hm : m < l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (pCol : Fin m → B) (hp0 : ∀ t₁ t₂ : Fin m, pCol t₁ = 0 → pCol t₂ = 0 → t₁ = t₂)
    (y : Fin m → B) :
    (Finset.univ.filter fun e : F ↦ directErrorProjection hm.le ζ pCol e = y).card =
      Fintype.card B ^ (l - m) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact natCard_fiber_directErrorProjection hm hDual pCol hp0 y

/-- Nonzero fiber cardinality: for `v ≠ 0`, every preimage `e : F` of `v` under
`directErrorProjection` is automatically nonzero, so the fiber inside `{x : F // x ≠ 0}` has
exact cardinality `(Fintype.card B) ^ (l - m)`. -/
theorem card_fiber_directErrorProjection_nonzero {B F : Type*} [Field B] [Field F] [Algebra B F]
    [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F]
    {l m : ℕ} (hm : m < l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (pCol : Fin m → B) (hp0 : ∀ t₁ t₂ : Fin m, pCol t₁ = 0 → pCol t₂ = 0 → t₁ = t₂)
    {v : Fin m → B} (hv : v ≠ 0) :
    (Finset.univ.filter fun e : {x : F // x ≠ 0} ↦
      directErrorProjection hm.le ζ pCol e.1 = v).card = Fintype.card B ^ (l - m) := by
  refine (Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_).trans
    (card_fiber_directErrorProjection hm hDual pCol hp0 v)
  have he0 : e ≠ 0 := fun h0 ↦
    hv ((Finset.mem_filter.mp he).2.symm.trans (by rw [h0, map_zero]))
  exact ⟨⟨e, he0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩

/-- Column-wise `F`-to-`B^m` error projection map supported on `E : Finset ι`. -/
noncomputable def directErrorArray {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (E : Finset ι) :
    (↥E → F) →ₗ[B] (↥E → Fin m → B) where
  toFun e j := directErrorProjection hm ζ (fun t ↦ pVal t j.1) (e j)
  map_add' x y := funext fun j ↦ (directErrorProjection hm ζ _).map_add (x j) (y j)
  map_smul' a x := funext fun j ↦ (directErrorProjection hm ζ _).map_smul a (x j)

theorem directErrorArray_def {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (E : Finset ι)
    (e : ↥E → F) (j : ↥E) :
    directErrorArray hm ζ pVal E e j =
      directErrorProjection hm ζ (fun t ↦ pVal t j.1) (e j) := by rfl

/-- Exact uniform fiber size `q ^ ((l - m) * E.card)` for `directErrorArray` over `E → F`. -/
theorem card_fiber_directErrorArray {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq ι]
    {l m : ℕ} (hm : m < l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (pVal : Fin m → ι → B) (E : Finset ι)
    (hp0 : ∀ j ∈ E, ∀ t₁ t₂ : Fin m, pVal t₁ j = 0 → pVal t₂ j = 0 → t₁ = t₂)
    (y : ↥E → Fin m → B) :
    (Finset.univ.filter fun e : ↥E → F ↦ directErrorArray hm.le ζ pVal E e = y).card =
      Fintype.card B ^ ((l - m) * E.card) := by
  have heq : (Finset.univ.filter fun e : ↥E → F ↦ directErrorArray hm.le ζ pVal E e = y) =
      Fintype.piFinset fun j : ↥E ↦ Finset.univ.filter fun x : F ↦
        directErrorProjection hm.le ζ (fun t ↦ pVal t j.1) x = y j := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      funext_iff]; rfl
  rw [heq, Fintype.card_piFinset]
  have hfac : ∀ j : ↥E, (Finset.univ.filter fun x : F ↦
      directErrorProjection hm.le ζ (fun t ↦ pVal t j.1) x = y j).card =
      Fintype.card B ^ (l - m) :=
    fun j ↦ card_fiber_directErrorProjection hm hDual (fun t ↦ pVal t j.1) (hp0 j.1 j.2) (y j)
  simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]

/-- Preimage of a set of nonzero `B^m`-error arrays `S ⊆ (E → {v : Fin m → B // v ≠ 0})` inside
`(E → {x : F // x ≠ 0})` has exact cardinality `S.card * q ^ ((l - m) * E.card)`. -/
theorem card_preimage_nonzeroErrorArray {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F] [DecidableEq ι]
    {l m : ℕ} (hm : m < l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (pVal : Fin m → ι → B) (E : Finset ι)
    (hp0 : ∀ j ∈ E, ∀ t₁ t₂ : Fin m, pVal t₁ j = 0 → pVal t₂ j = 0 → t₁ = t₂)
    (S : Finset (↥E → {v : Fin m → B // v ≠ 0})) :
    (Finset.univ.filter fun e : ↥E → {x : F // x ≠ 0} ↦
        ∃ y ∈ S, ∀ j : ↥E, directErrorProjection hm.le ζ (fun t ↦ pVal t j.1) (e j).1 =
          (y j).1).card =
      S.card * Fintype.card B ^ ((l - m) * E.card) := by
  let P : (↥E → {v : Fin m → B // v ≠ 0}) → Finset (↥E → {x : F // x ≠ 0}) := fun y ↦
    Finset.univ.filter fun e : ↥E → {x : F // x ≠ 0} ↦
      ∀ j : ↥E, directErrorProjection hm.le ζ (fun t ↦ pVal t j.1) (e j).1 = (y j).1
  have hset : (Finset.univ.filter fun e : ↥E → {x : F // x ≠ 0} ↦
      ∃ y ∈ S, ∀ j : ↥E, directErrorProjection hm.le ζ (fun t ↦ pVal t j.1) (e j).1 =
        (y j).1) = S.biUnion P := by ext e; simp [P]
  have hdisj : Set.PairwiseDisjoint (S : Set (↥E → {v : Fin m → B // v ≠ 0})) P := by
    intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne (funext fun j ↦ Subtype.ext ?_)
    exact ((Finset.mem_filter.mp he₁).2 j).symm.trans ((Finset.mem_filter.mp he₂).2 j)
  have hPcard : ∀ y : ↥E → {v : Fin m → B // v ≠ 0},
      (P y).card = Fintype.card B ^ ((l - m) * E.card) := fun y ↦ by
    have hpi : P y = Fintype.piFinset fun j : ↥E ↦ Finset.univ.filter fun x : {x : F // x ≠ 0} ↦
        directErrorProjection hm.le ζ (fun t ↦ pVal t j.1) x.1 = (y j).1 := by
      ext e; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    have hfac : ∀ j : ↥E, (Finset.univ.filter fun x : {x : F // x ≠ 0} ↦
        directErrorProjection hm.le ζ (fun t ↦ pVal t j.1) x.1 = (y j).1).card =
        Fintype.card B ^ (l - m) := fun j ↦
      card_fiber_directErrorProjection_nonzero hm hDual (fun t ↦ pVal t j.1) (hp0 j.1 j.2)
        (y j).2
    simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
  rw [hset, Finset.card_biUnion hdisj]
  simp only [hPcard, Finset.sum_const, smul_eq_mul]

/-- Exact preimage count in `(E → {x : F // x ≠ 0})` of `badBMSErrors`. -/
theorem card_preimage_badBMSErrors_eq {B K F K_l ι : Type*} [Field B] [Field K] [Field F]
    [Field K_l] [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
    [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
    [Algebra.IsIntegral K K_l]
    [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]
    [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F] [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α : ℕ} (hm0 : m < l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (E : Finset ι) (hEcard : E.card = e)
    (hp0 : ∀ j ∈ E, ∀ t₁ t₂ : Fin m,
      (P j).evalAtRational (hP j) ⟨p t₁, hpP t₁ j⟩ = 0 →
      (P j).evalAtRational (hP j) ⟨p t₂, hpP t₂ j⟩ = 0 → t₁ = t₂)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf))) :
    (Finset.univ.filter fun err : ↥E → {x : F // x ≠ 0} ↦
        ∃ y ∈ badBMSErrors hexK hcc hK hP hPne hm0.le ζ p hpP f e α E,
          ∀ j : ↥E, directErrorProjection hm0.le ζ
            (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) (err j).1 =
            (y j).1).card =
      (badBMSErrors hexK hcc hK hP hPne hm0.le ζ p hpP f e α E).card *
        Fintype.card B ^ ((l - m) * e) := by
  rw [card_preimage_nonzeroErrorArray hm0 hDual
    (fun t j ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) E hp0
    (badBMSErrors hexK hcc hK hP hPne hm0.le ζ p hpP f e α E), hEcard]

/-- Induced failure probability over preimages of `badBMSErrors` inside
`(E → {x : F // x ≠ 0})`: at most `q / (q^c * (q - 1))`. -/
theorem prob_preimage_badBMSErrors_le_threshold {B K F K_l ι : Type*} [Field B] [Field K]
    [Field F] [Field K_l] [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l]
    [Algebra K K_l] [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
    [Algebra.IsIntegral K K_l]
    [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]
    [Fintype B] [Fintype F] [Fintype ι] [DecidableEq B] [DecidableEq F] [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α : ℕ} (hm0 : 0 < m) (hml : m < l)
    {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (E : Finset ι) (hEcard : E.card = e)
    (hp0 : ∀ j ∈ E, ∀ t₁ t₂ : Fin m,
      (P j).evalAtRational (hP j) ⟨p t₁, hpP t₁ j⟩ = 0 →
      (P j).evalAtRational (hP j) ⟨p t₂, hpP t₂ j⟩ = 0 → t₁ = t₂)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hml.le ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (hdeg : (genus B K + e + α : ℤ) < Fintype.card ι) (c : ℝ)
    (hc : (e : ℝ) ≤
      ((Fintype.card ι : ℤ) - genus B K - α - 1 : ℤ) * vpBmsSlope (Fintype.card B) m -
        (c - 1) / ((m : ℝ) + vpBmsRatioLog (Fintype.card B) m)) :
    ((Finset.univ.filter fun err : ↥E → {x : F // x ≠ 0} ↦
        ∃ y ∈ badBMSErrors hexK hcc hK hP hPne hml.le ζ p hpP f e α E,
          ∀ j : ↥E, directErrorProjection hml.le ζ
            (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) (err j).1 =
            (y j).1).card : ℝ) /
        ((Fintype.card B : ℝ) ^ l - 1) ^ e ≤
      (Fintype.card B : ℝ) / ((Fintype.card B : ℝ) ^ c * ((Fintype.card B : ℝ) - 1)) := by
  let q := Fintype.card B
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqm_gt1 : (1 : ℝ) < (q : ℝ) ^ m :=
    one_lt_pow₀ (by exact_mod_cast (by omega : 1 < q)) (by omega)
  have hql_gt1 : (1 : ℝ) < (q : ℝ) ^ l :=
    one_lt_pow₀ (by exact_mod_cast (by omega : 1 < q)) (by omega)
  have hqmm1_pos : (0 : ℝ) < (q : ℝ) ^ m - 1 := by linarith
  have hqlm1_pos : (0 : ℝ) < (q : ℝ) ^ l - 1 := by linarith
  rw [card_preimage_badBMSErrors_eq hexK hcc hK hP hPne hml hDual p hpP E hEcard hp0 f]
  have hpow_le : (q : ℝ) ^ (l - m) * ((q : ℝ) ^ m - 1) ≤ (q : ℝ) ^ l - 1 := by
    have hmul : (q : ℝ) ^ (l - m) * (q : ℝ) ^ m = (q : ℝ) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hml.le]
    have hge1 : (1 : ℝ) ≤ (q : ℝ) ^ (l - m) := one_le_pow₀ hq_ge1
    nlinarith
  have hpow_e_le : ((q : ℝ) ^ (l - m) * ((q : ℝ) ^ m - 1)) ^ e ≤ ((q : ℝ) ^ l - 1) ^ e :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq_pos.le _) hqmm1_pos.le) hpow_le e
  have hstep1 : (((badBMSErrors hexK hcc hK hP hPne hml.le ζ p hpP f e α E).card *
        q ^ ((l - m) * e) : ℕ) : ℝ) / ((q : ℝ) ^ l - 1) ^ e ≤
      ((badBMSErrors hexK hcc hK hP hPne hml.le ζ p hpP f e α E).card : ℝ) /
        ((q : ℝ) ^ m - 1) ^ e := by
    push_cast; rw [pow_mul, div_le_div_iff₀ (pow_pos hqlm1_pos e) (pow_pos hqmm1_pos e)]
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left hpow_e_le (Nat.cast_nonneg _)
  exact hstep1.trans (prob_badBMSErrors_le_threshold hexK hcc hK hPinf hPinj hP hPne hm0 hml.le
    ζ p hpP f hTt hdeg E hEcard c hc)

end DirectErrorProjection

end Papers.arxiv_2404_07201
