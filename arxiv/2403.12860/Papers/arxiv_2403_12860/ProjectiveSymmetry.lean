module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_12860.ProjectivePhi

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Orbit-Symmetry Reductions and Finite-Field Card Transfer for Projective Power Maps

Finite-field cardinality transfer (`exists_finset_isMutuallyOrthogoval_pg_of_card_eq`) and
congruence, inversion, Frobenius, and cross-ratio involution (`u ↦ u⁻¹`, `u ↦ -1 - u`,
`u ↦ u ^ p`) symmetry lemmas for `phiPerm` and Moore triples `(1, u ^ i, (u + 1) ^ i)` for Mark
Saaltink, *Mutually orthogoval projective and affine spaces* (`arXiv:2403.12860v1`), formalized
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».exists_finset_isMutuallyOrthogoval_pg_of_card_eq`,
  `Papers.«arxiv-2403.12860».exists_finset_isMutuallyOrthogoval_pg_on_of_card_eq`
- `Papers.«arxiv-2403.12860».phiPerm_eq_of_dvd`,
  `Papers.«arxiv-2403.12860».isOrthomorphism_phiPerm_of_congr`,
  `Papers.«arxiv-2403.12860».phiPerm_eq_inv_of_dvd`,
  `Papers.«arxiv-2403.12860».isOrthomorphism_phiPerm_of_inv`
- `Papers.«arxiv-2403.12860».pow_char_mem_range_algebraMap_iff`,
  `Papers.«arxiv-2403.12860».linearIndependent_pow_char_iff`,
  `Papers.«arxiv-2403.12860».linearIndependent_one_pair_pow_char_iff`,
  `Papers.«arxiv-2403.12860».isOrthomorphism_phiPerm_mul_char_iff`,
  `Papers.«arxiv-2403.12860».isOrthomorphism_phiPerm_mul_char`
- `Papers.«arxiv-2403.12860».inv_mem_range_algebraMap_iff`,
  `Papers.«arxiv-2403.12860».neg_one_sub_mem_range_algebraMap_iff`,
  `Papers.«arxiv-2403.12860».linearIndependent_one_pair_inv_iff`,
  `Papers.«arxiv-2403.12860».linearIndependent_one_pair_neg_one_sub_iff`

## Source correspondence

- `higher-dimensions.tex`, Section 3 (`\label{thm:big-sets-pg}`,
  lines 365–395).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_12860

open scoped LinearAlgebra.Projectivization

/-- Transfers a `Finset` of `n` mutually orthogoval `ProjectiveSpaceOn K₀ d` structures on
`ℙ K₀ (Fin (d + 1) → K₀)` to any finite field `K` of equal cardinality
`Nat.card K₀ = Nat.card K`. -/
theorem exists_finset_isMutuallyOrthogoval_pg_of_card_eq
    {K₀ K : Type*} [Field K₀] [Finite K₀] [Field K] [Finite K] {d n : ℕ}
    (hcard : Nat.card K₀ = Nat.card K)
    (h : ∃ calS : Finset (ProjectiveSpaceOn K₀ d (ℙ K₀ (Fin (d + 1) → K₀))),
      calS.card = n ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn K₀ d (ℙ K₀ (Fin (d + 1) → K₀))))) :
    ∃ calS : Finset (ProjectiveSpaceOn K d (ℙ K (Fin (d + 1) → K))),
      calS.card = n ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn K d (ℙ K (Fin (d + 1) → K)))) := by
  classical
  obtain ⟨calS, hcalS, hmut⟩ := h
  let σ : K₀ ≃+* K := ringEquivOfFiniteFieldCardEq hcard
  let _ : Fintype (ℙ K₀ (Fin (d + 1) → K₀)) := Fintype.ofFinite _
  let _ : Fintype (ℙ K (Fin (d + 1) → K)) := Fintype.ofFinite _
  have hPcard :
      Fintype.card (ℙ K₀ (Fin (d + 1) → K₀)) = Fintype.card (ℙ K (Fin (d + 1) → K)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank K₀ (Fin (d + 1) → K₀) (Module.finrank_fin_fun K₀),
      Projectivization.card_of_finrank K (Fin (d + 1) → K) (Module.finrank_fin_fun K), hcard]
  let eP : ℙ K₀ (Fin (d + 1) → K₀) ≃ ℙ K (Fin (d + 1) → K) := Fintype.equivOfCardEq hPcard
  let calS₁ : Finset (ProjectiveSpaceOn K d (ℙ K₀ (Fin (d + 1) → K₀))) :=
    calS.map ⟨ProjectiveSpaceOn.equivRingEquiv σ, (ProjectiveSpaceOn.equivRingEquiv σ).injective⟩
  have hcard₁ : calS₁.card = n := by simp [calS₁, hcalS]
  have hmut₁ : ProjectiveSpaceOn.IsMutuallyOrthogoval
      (calS₁ : Set (ProjectiveSpaceOn K d (ℙ K₀ (Fin (d + 1) → K₀)))) := by
    rw [ProjectiveSpaceOn.isMutuallyOrthogoval_iff]
    rintro _ h₁ _ h₂ hne
    simp only [calS₁, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at h₁ h₂
    obtain ⟨S₁, hS₁, rfl⟩ := h₁; obtain ⟨S₂, hS₂, rfl⟩ := h₂
    rw [ProjectiveSpaceOn.isOrthogoval_equivRingEquiv_iff]
    exact hmut hS₁ hS₂ fun heq ↦ hne (congrArg (ProjectiveSpaceOn.equivRingEquiv σ) heq)
  exact ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv eP hcard₁ hmut₁

/-- Point-set transport form of `exists_finset_isMutuallyOrthogoval_pg_of_card_eq`. -/
theorem exists_finset_isMutuallyOrthogoval_pg_on_of_card_eq
    {K₀ K X : Type*} [Field K₀] [Finite K₀] [Field K] [Finite K] {d n : ℕ}
    (hcard : Nat.card K₀ = Nat.card K) (eX : ℙ K (Fin (d + 1) → K) ≃ X)
    (h : ∃ calS : Finset (ProjectiveSpaceOn K₀ d (ℙ K₀ (Fin (d + 1) → K₀))),
      calS.card = n ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn K₀ d (ℙ K₀ (Fin (d + 1) → K₀))))) :
    ∃ calS : Finset (ProjectiveSpaceOn K d X), calS.card = n ∧
      ProjectiveSpaceOn.IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X)) := by
  obtain ⟨calS₀, hcard₀, hmut₀⟩ := exists_finset_isMutuallyOrthogoval_pg_of_card_eq hcard h
  exact ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv eX hcard₀ hmut₀

private lemma zpow_card_sub_one_eq_one_sym {L : Type*} [Field L] [Finite L] {v : L}
    (hv : v ≠ 0) : v ^ (Nat.card L - 1 : ℤ) = 1 := by
  let _ : Fintype L := Fintype.ofFinite L
  rw [← Int.ofNat_one, ← Int.ofNat_sub Finite.card_pos, zpow_natCast, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one v hv

/-- Congruence modulo `Nat.card L - 1` makes `phiPerm` equal. -/
theorem phiPerm_eq_of_dvd {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    {i j : ℤ} (hi : IsCoprime i (Nat.card L - 1 : ℤ))
    (hj : IsCoprime j (Nat.card L - 1 : ℤ))
    (hdvd : (Nat.card L - 1 : ℤ) ∣ i - j) :
    phiPerm (K := K) i hi = phiPerm (K := K) j hj := by
  ext p
  induction p using Projectivization.ind with | h v hv =>
  obtain ⟨b, hb⟩ := hdvd
  have hij : i = j + (Nat.card L - 1 : ℤ) * b := by linarith
  have hpow : v ^ i = v ^ j := by
    rw [hij, zpow_add₀ hv, zpow_mul, zpow_card_sub_one_eq_one_sym hv, one_zpow, mul_one]
  simp [phiPerm_mk, hpow]

/-- Orthomorphism invariance under congruences modulo `Nat.card L - 1`. -/
theorem isOrthomorphism_phiPerm_of_congr {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    {d : ℕ} {S : ProjectiveSpaceOn K d (ℙ K L)} {i j : ℤ}
    (hi : IsCoprime i (Nat.card L - 1 : ℤ)) (hj : IsCoprime j (Nat.card L - 1 : ℤ))
    (hdvd : (Nat.card L - 1 : ℤ) ∣ i - j) (h : S.IsOrthomorphism (phiPerm i hi)) :
    S.IsOrthomorphism (phiPerm j hj) := by
  rwa [← phiPerm_eq_of_dvd hi hj hdvd]

/-- If `i * j ≡ 1 mod (Nat.card L - 1)`, then `phiPerm j hj = (phiPerm i hi)⁻¹`. -/
theorem phiPerm_eq_inv_of_dvd {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    {i j : ℤ} (hi : IsCoprime i (Nat.card L - 1 : ℤ))
    (hj : IsCoprime j (Nat.card L - 1 : ℤ))
    (hdvd : (Nat.card L - 1 : ℤ) ∣ i * j - 1) :
    phiPerm (K := K) j hj = (phiPerm (K := K) i hi)⁻¹ := by
  have hmul : phiPerm (K := K) i hi * phiPerm (K := K) j hj = 1 := by
    rw [← phiPerm_mul i j hi hj, ← phiPerm_one (K := K) (L := L)]
    exact phiPerm_eq_of_dvd (hi.mul_left hj) isCoprime_one_left hdvd
  exact eq_inv_of_mul_eq_one_right hmul

/-- Reduction along modular inversion `i ↦ i⁻¹ mod (q^r - 1)` for `IsOrthomorphism (phiPerm i)`. -/
theorem isOrthomorphism_phiPerm_of_inv {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    {d : ℕ} {S : ProjectiveSpaceOn K d (ℙ K L)} {i j : ℤ}
    (hi : IsCoprime i (Nat.card L - 1 : ℤ)) (hj : IsCoprime j (Nat.card L - 1 : ℤ))
    (hdvd : (Nat.card L - 1 : ℤ) ∣ i * j - 1) (h : S.IsOrthomorphism (phiPerm i hi)) :
    S.IsOrthomorphism (phiPerm j hj) := by
  rw [phiPerm_eq_inv_of_dvd hi hj hdvd, ProjectiveSpaceOn.isOrthomorphism_inv_iff]; exact h

private lemma charP_sub_of_algebra {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ)
    [CharP L p] : CharP K p :=
  (Algebra.charP_iff K L p).mpr inferInstance

private lemma frobenius_bijective {K : Type*} [Field K] [Finite K] (p : ℕ) [Fact p.Prime]
    [CharP K p] : Function.Bijective (fun x : K ↦ x ^ p) :=
  Finite.injective_iff_bijective.mp (frobenius K p).injective

/-- The Frobenius map `u ↦ u ^ p` preserves membership in `Set.range (algebraMap K L)`. -/
theorem pow_char_mem_range_algebraMap_iff {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP L p] (u : L) :
    u ^ p ∈ Set.range (algebraMap K L) ↔ u ∈ Set.range (algebraMap K L) := by
  have _ : CharP K p := charP_sub_of_algebra (K := K) (L := L) p
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, hd⟩ := (frobenius_bijective (K := K) p).2 c
    refine ⟨d, ((frobenius L p).injective ?_).symm⟩
    simp only [frobenius_def]
    dsimp only at hd
    rw [← map_pow, hd, hc]
  · rintro ⟨c, rfl⟩; exact ⟨c ^ p, by rw [map_pow]⟩

/-- Frobenius `x ↦ x ^ p` preserves `K`-linear independence of any indexed family in `L`. -/
theorem linearIndependent_pow_char_iff {K L ι : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP L p] (v : ι → L) :
    LinearIndependent K (fun k ↦ v k ^ p) ↔ LinearIndependent K v := by
  have _ : CharP K p := charP_sub_of_algebra (K := K) (L := L) p
  have hp_pos : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let fK : K ≃ K := Equiv.ofBijective (fun x : K ↦ x ^ p) (frobenius_bijective (K := K) p)
  have hfK (c : K) : fK c = c ^ p := rfl
  simp only [linearIndependent_iff']
  constructor
  · intro h s g hsum i hi
    have hsum' : ∑ k ∈ s, fK (g k) • (v k ^ p) = 0 := by
      have hterm : ∀ k ∈ s, fK (g k) • (v k ^ p) = (g k • v k) ^ p := fun k _ ↦ by
        rw [hfK, Algebra.smul_def, Algebra.smul_def, map_pow, mul_pow]
      rw [Finset.sum_congr rfl hterm, ← sum_pow_char (R := L), hsum, zero_pow hp_pos]
    have hgi : fK (g i) = 0 := h s (fun k ↦ fK (g k)) hsum' i hi
    rw [hfK] at hgi; exact eq_zero_of_pow_eq_zero hgi
  · intro h s g hsum i hi
    let g' : ι → K := fun k ↦ fK.symm (g k)
    have hsum_p : (∑ k ∈ s, g' k • v k) ^ p = 0 := by
      rw [sum_pow_char (R := L)]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hsum
      rw [Algebra.smul_def, mul_pow, ← map_pow, ← hfK, fK.apply_symm_apply, Algebra.smul_def]
    have hg'i := h s g' (eq_zero_of_pow_eq_zero hsum_p) i hi
    have hinv : g i = fK (g' i) := (fK.apply_symm_apply (g i)).symm
    rw [hinv, hg'i, hfK, zero_pow hp_pos]

/-- Orbit symmetry under `u ↦ u ^ p` for `LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i]`. -/
theorem linearIndependent_one_pair_pow_char_iff {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP L p] (i : ℤ) (u : L) :
    LinearIndependent K ![(1 : L), (u ^ p) ^ i, (u ^ p + 1) ^ i] ↔
      LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i] := by
  have _ : CharP K p := charP_sub_of_algebra (K := K) (L := L) p
  have hvec : ![(1 : L), (u ^ p) ^ i, (u ^ p + 1) ^ i] =
      (fun k ↦ (![(1 : L), u ^ i, (u + 1) ^ i] k) ^ p) := by
    ext k; fin_cases k
    · simp
    · change (u ^ p) ^ i = (u ^ i) ^ p
      rw [← zpow_natCast u p, ← zpow_natCast (u ^ i) p, ← zpow_mul, ← zpow_mul, mul_comm]
    · change (u ^ p + 1) ^ i = ((u + 1) ^ i) ^ p
      have hadd : u ^ p + 1 = (u + 1) ^ p := by rw [add_pow_char (R := L), one_pow]
      rw [hadd, ← zpow_natCast (u + 1) p, ← zpow_natCast ((u + 1) ^ i) p, ← zpow_mul,
        ← zpow_mul, mul_comm]
  rw [hvec]; exact linearIndependent_pow_char_iff p _

/-- Reduction along characteristic multiplication `i ↦ p * i` for `IsOrthomorphism (phiPerm i)`. -/
theorem isOrthomorphism_phiPerm_mul_char_iff {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP L p] {d : ℕ}
    (eV : (Fin (d + 1) → K) ≃ₗ[K] L) {i : ℤ}
    (hi : IsCoprime i (Nat.card L - 1 : ℤ))
    (hpi : IsCoprime ((p : ℤ) * i) (Nat.card L - 1 : ℤ)) :
    (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism
        (phiPerm ((p : ℤ) * i) hpi) ↔
      (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism
        (phiPerm i hi) := by
  rw [isOrthomorphism_phiPerm_iff, isOrthomorphism_phiPerm_iff]
  refine forall₂_congr fun u _ ↦ ?_
  have hvec : ![(1 : L), u ^ ((p : ℤ) * i), (u + 1) ^ ((p : ℤ) * i)] =
      (fun k ↦ (![(1 : L), u ^ i, (u + 1) ^ i] k) ^ p) := by
    ext k; fin_cases k
    · simp
    · simp [zpow_mul, ← zpow_natCast, mul_comm]
    · simp [zpow_mul, ← zpow_natCast, mul_comm]
  rw [hvec]; exact linearIndependent_pow_char_iff p _

/-- Backward reduction along `i ↦ p * i`: if `phiPerm i` is an orthomorphism, so is
`phiPerm (p * i)`. -/
theorem isOrthomorphism_phiPerm_mul_char {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP L p] {d : ℕ}
    (eV : (Fin (d + 1) → K) ≃ₗ[K] L) {i : ℤ}
    (hi : IsCoprime i (Nat.card L - 1 : ℤ))
    (hpi : IsCoprime ((p : ℤ) * i) (Nat.card L - 1 : ℤ)) :
    (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism
        (phiPerm i hi) →
      (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism
        (phiPerm ((p : ℤ) * i) hpi) :=
  (isOrthomorphism_phiPerm_mul_char_iff p eV hi hpi).mpr

/-- Inversion `u ↦ u⁻¹` preserves membership in `Set.range (algebraMap K L)` for `u ≠ 0`. -/
theorem inv_mem_range_algebraMap_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {u : L} (hu : u ≠ 0) :
    u⁻¹ ∈ Set.range (algebraMap K L) ↔ u ∈ Set.range (algebraMap K L) := by
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hc; exact inv_ne_zero hu hc.symm
    exact ⟨c⁻¹, by rw [map_inv₀, hc, inv_inv]⟩
  · rintro ⟨c, rfl⟩; exact ⟨c⁻¹, by rw [map_inv₀]⟩

/-- The involution `u ↦ -1 - u` preserves membership in `Set.range (algebraMap K L)`. -/
theorem neg_one_sub_mem_range_algebraMap_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (u : L) :
    -1 - u ∈ Set.range (algebraMap K L) ↔ u ∈ Set.range (algebraMap K L) := by
  constructor
  · rintro ⟨c, hc⟩; refine ⟨-1 - c, ?_⟩
    rw [map_sub, map_neg, map_one, hc]; ring
  · rintro ⟨c, rfl⟩; exact ⟨-1 - c, by rw [map_sub, map_neg, map_one]⟩

/-- Orbit symmetry under `u ↦ u⁻¹` for `LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i]`. -/
theorem linearIndependent_one_pair_inv_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (i : ℤ) {u : L} (hu : u ≠ 0) :
    LinearIndependent K ![(1 : L), (u⁻¹) ^ i, (u⁻¹ + 1) ^ i] ↔
      LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i] := by
  have hui : u ^ i ≠ 0 := zpow_ne_zero i hu
  have huinv_i : (u⁻¹) ^ i ≠ 0 := zpow_ne_zero i (inv_ne_zero hu)
  let f : L →ₗ[K] L := LinearMap.mulLeft K (u ^ i)
  let g : L →ₗ[K] L := LinearMap.mulLeft K ((u⁻¹) ^ i)
  have hker_f : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hui)
  have hker_g : LinearMap.ker g = ⊥ := LinearMap.ker_eq_bot.mpr (mul_right_injective₀ huinv_i)
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  have hvec_f : f ∘ ![(1 : L), (u⁻¹) ^ i, (u⁻¹ + 1) ^ i] =
      ![(1 : L), u ^ i, (u + 1) ^ i] ∘ e := by
    ext ⟨k, hk⟩
    match k with
    | 0 => change u ^ i * 1 = u ^ i; rw [mul_one]
    | 1 => change u ^ i * (u⁻¹) ^ i = 1; rw [← mul_zpow, mul_inv_cancel₀ hu, one_zpow]
    | 2 =>
      change u ^ i * (u⁻¹ + 1) ^ i = (u + 1) ^ i
      rw [← mul_zpow, mul_add, mul_inv_cancel₀ hu, mul_one, add_comm]
  have hvec_g : g ∘ ![(1 : L), u ^ i, (u + 1) ^ i] =
      ![(1 : L), (u⁻¹) ^ i, (u⁻¹ + 1) ^ i] ∘ e := by
    ext ⟨k, hk⟩
    match k with
    | 0 => change (u⁻¹) ^ i * 1 = (u⁻¹) ^ i; rw [mul_one]
    | 1 => change (u⁻¹) ^ i * u ^ i = 1; rw [← mul_zpow, inv_mul_cancel₀ hu, one_zpow]
    | 2 =>
      change (u⁻¹) ^ i * (u + 1) ^ i = (u⁻¹ + 1) ^ i
      rw [← mul_zpow, mul_add, inv_mul_cancel₀ hu, mul_one, add_comm]
  constructor
  · intro h
    have h1 := h.map' f hker_f
    rw [hvec_f] at h1
    exact (linearIndependent_equiv e).mp h1
  · intro h
    have h1 := h.map' g hker_g
    rw [hvec_g] at h1
    exact (linearIndependent_equiv e).mp h1

/-- Orbit symmetry under `u ↦ -1 - u` for `LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i]`. -/
theorem linearIndependent_one_pair_neg_one_sub_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (i : ℤ) (u : L) :
    LinearIndependent K ![(1 : L), (-1 - u) ^ i, (-1 - u + 1) ^ i] ↔
      LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i] := by
  let s : Kˣ := Units.mk0 ((-1 : K) ^ i) (zpow_ne_zero i (neg_ne_zero.mpr one_ne_zero))
  let sc : Fin 3 → Kˣ := ![1, s, s]
  have hs_map : algebraMap K L (s : K) = (-1 : L) ^ i := by simp [s]
  let v := ![(1 : L), u ^ i, (u + 1) ^ i] ∘ Equiv.swap (1 : Fin 3) 2
  have hvec : ![(1 : L), (-1 - u) ^ i, (-1 - u + 1) ^ i] = sc • v := by
    ext k; fin_cases k
    · change (1 : L) = (1 : Kˣ) • (1 : L); simp
    · change (-1 - u) ^ i = s • ((u + 1) ^ i)
      rw [Units.smul_def, Algebra.smul_def, hs_map, ← mul_zpow]; congr 1; ring
    · change (-1 - u + 1) ^ i = s • (u ^ i)
      rw [Units.smul_def, Algebra.smul_def, hs_map, ← mul_zpow]; congr 1; ring
  have hswap : LinearIndependent K v ↔ LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i] :=
    linearIndependent_equiv _
  rw [hvec, ← hswap]
  refine ⟨fun h ↦ ?_, fun h ↦ h.units_smul sc⟩
  have hinv := h.units_smul sc⁻¹
  simpa [smul_smul] using hinv

end Papers.arxiv_2403_12860

end
