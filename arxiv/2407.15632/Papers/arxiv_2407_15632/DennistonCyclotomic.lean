module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjun Bao, Qing Xiang, Meng Zhao,
   "Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups",
   arXiv:2407.15632, https://arxiv.org/abs/2407.15632. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15632.GroupRingPDS
public import Papers.arxiv_2407_15632.ProjectiveTwoWeight
public import Papers.arxiv_2407_15632.EllipticQuadric
public import Papers.arxiv_2407_15632.CyclotomicQuadric
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Partial Difference Sets with Denniston Parameters from Quadratic Forms and Cyclotomy

Formalization of Section 3 (`arXiv:2407.15632v1`, lines 277–510) of Jingjun Bao, Qing Xiang, and
Meng Zhao, *Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups*,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Subspace cyclotomic index set (`orderOf_omega`, `subspaceCyclotomicIndexSet`,
  `mem_subspace_and_ne_zero_iff_exists_pow`, `card_subspaceCyclotomicIndexSet`, `\label{dimv}`).
- Hyperplane intersection with shifted elliptic quadric (`\label{QF2}` / Lemma 3.1,
  `card_inter_subspaceShift_ellipticCyclotomicUnion`,
  `card_image_subspaceShift_inter_ellipticCyclotomicUnion`).
- Cyclotomic Denniston set $\mathcal{D}$ (`dennistonCyclotomicSet`,
  `dennistonCyclotomicSet_eq_smul_subfield`, `card_dennistonCyclotomicSet`,
  `zero_notMem_dennistonCyclotomicSet`, `isNegClosed_dennistonCyclotomicSet`), Main Theorem 3.2
  (`\label{MT}`), subfield invariance, Corollary 3.3 (`\label{srgexistence}`), and
  `dennistonCyclotomic_nonvacuous_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2407_15632

open Finset

/-! ### 1. Primitive Element `ω = α ^ (q^m + 1)` and Subspace Index Set `T` (`\label{dimv}`) -/

section SubspaceIndexSet

private theorem natCast_natMod_dc (i N : ℕ) : (i : ℤ).natMod N = i % N := by
  rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast]

private theorem natCast_natMod_int (z : ℤ) {N : ℕ} (hN : 0 < N) : (z.natMod N : ℤ) = z % (N : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_ne_zero.mpr hN.ne'))

private theorem group_zpow_natMod_eq {G : Type*} [Group G] {g : G} {N : ℕ} (hN : 0 < N)
    (hpow : g ^ N = 1) (z : ℤ) : g ^ (z.natMod N : ℤ) = g ^ z := by
  rw [show g ^ z = g ^ ((z.natMod N : ℤ) + (N : ℤ) * (z / (N : ℤ))) by
    congr 1; rw [natCast_natMod_int z hN]; linarith [Int.emod_add_mul_ediv z (N : ℤ)],
    zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hpow, one_zpow, mul_one]

private theorem group_zpow_eq_of_modEq {G : Type*} [Group G] {g : G} {N : ℕ} (hN : 0 < N)
    (hpow : g ^ N = 1) {a b : ℤ} (hmod : a % (N : ℤ) = b % (N : ℤ)) : g ^ a = g ^ b := by
  rw [← group_zpow_natMod_eq hN hpow a, ← group_zpow_natMod_eq hN hpow b]; congr 2
  dsimp [Int.natMod]; rw [hmod]

private theorem cyclotomicClass_eq_of_emod_eq {G : Type*} [Field G] [Fintype G] [DecidableEq G]
    (g : Gˣ) {N : ℕ} {a b : ℤ} (hmod : a % (N : ℤ) = b % (N : ℤ)) :
    cyclotomicClass g N a = cyclotomicClass g N b := by
  rw [← cyclotomicClass_natMod g N a, ← cyclotomicClass_natMod g N b]; congr 2
  dsimp [Int.natMod]; rw [hmod]

private theorem natMod_add_self_left (s j : ℤ) (N : ℕ) (hN : 0 < N) :
    (s + (j.natMod N : ℤ)).natMod N = (j + s).natMod N := by
  have hj := natCast_natMod_int j hN; dsimp [Int.natMod] at hj ⊢; congr 1
  rw [hj, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_comm s j]

private theorem int_add_emod_eq_iff {N : ℕ} (s : ℤ) {i₁ i₂ : ℕ} (hi₁ : i₁ < N) (hi₂ : i₂ < N) :
    (s + (i₁ : ℤ)) % (N : ℤ) = (s + (i₂ : ℤ)) % (N : ℤ) ↔ i₁ = i₂ := by
  refine ⟨fun hmod ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hd := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
  rw [show (s + (i₁ : ℤ)) - (s + (i₂ : ℤ)) = (i₁ : ℤ) - (i₂ : ℤ) by ring] at hd
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hd
  rcases lt_trichotomy c 0 with hc_lt | rfl | hc_gt
  · nlinarith
  · simp at hc; omega
  · nlinarith

private theorem sum_range_natMod_shift {α : Type*} [AddCommMonoid α] {N : ℕ} (hN : 0 < N)
    (s : ℤ) (g : ℕ → α) : (∑ i ∈ range N, g (((i : ℤ) + s).natMod N)) = ∑ j ∈ range N, g j := by
  refine sum_bij (fun i _ ↦ ((i : ℤ) + s).natMod N) (fun _ _ ↦ mem_range.mpr (Int.natMod_lt hN.ne'))
    (fun _ hi₁ _ hi₂ heq ↦ (int_add_emod_eq_iff s (mem_range.mp hi₁) (mem_range.mp hi₂)).mp (by
      rw [← natCast_natMod_int _ hN, ← natCast_natMod_int _ hN, add_comm s, add_comm s, heq]))
    (fun j hj ↦ ⟨((j : ℤ) - s).natMod N, mem_range.mpr (Int.natMod_lt hN.ne'), by
      rw [mem_range] at hj; have hj' := natCast_natMod_int ((j : ℤ) - s) hN
      dsimp [Int.natMod] at hj' ⊢; rw [Int.add_emod, hj', Int.emod_emod, ← Int.add_emod,
        sub_add_cancel, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj), Int.toNat_natCast]⟩)
    (fun _ _ ↦ rfl)

private theorem pow_inj_of_lt_orderOf {G : Type*} [Group G] {g : G} {M : ℕ} (hg : orderOf g = M)
    {a b : ℕ} (ha : a < M) (hb : b < M) (heq : g ^ a = g ^ b) : a = b := by
  by_contra hne; wlog hle : a ≤ b generalizing a b
  · exact this hb ha heq.symm (Ne.symm hne) (Nat.le_of_not_le hle)
  have hsub : g ^ (b - a) = 1 := by rw [pow_sub g hle, heq, mul_inv_cancel]
  rw [← orderOf_dvd_iff_pow_eq_one, hg] at hsub
  exact absurd (Nat.eq_zero_of_dvd_of_lt hsub (by omega)) (by omega)

/-- If `α : Eˣ` is primitive in a quadratic extension `E / F`, then `ω : Fˣ` satisfying
`algebraMap F E ω = α ^ (|F| + 1)` is primitive in `Fˣ` (`orderOf ω = |F| - 1`). -/
theorem orderOf_omega {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) :
    orderOf ω = Fintype.card F - 1 := by
  have hE_card : Fintype.card E = Fintype.card F ^ 2 := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hEF]
  have hF_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hE_sub : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card E - 1 := by
    rw [hE_card]
    zify [show 1 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
  refine Nat.dvd_antisymm ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one]; apply Units.ext; apply (algebraMap F E).injective
    rw [Units.val_pow_eq_pow_val, Units.val_one, map_one, map_pow, hω, ← pow_mul, hE_sub,
      ← hα, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  · have hpow1 : α ^ ((Fintype.card F + 1) * orderOf ω) = 1 := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, pow_mul, ← hω, ← map_pow,
        ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    rw [← orderOf_dvd_iff_pow_eq_one, hα, ← hE_sub] at hpow1
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < Fintype.card F + 1) hpow1

private theorem exists_omega_pow_lt {F : Type*} [Field F] [Fintype F] {ω : Fˣ}
    (hω : orderOf ω = Fintype.card F - 1) {x : F} (hx0 : x ≠ 0) :
    ∃ k < Fintype.card F - 1, x = (ω : F) ^ k := by
  classical
  set M := Fintype.card F - 1
  have htop : Subgroup.zpowers ω = ⊤ := Subgroup.eq_top_of_card_eq _
    (by rw [Nat.card_zpowers, hω, Nat.card_eq_fintype_card, Fintype.card_units])
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (x := Units.mk0 x hx0))
  have hpos : 0 < M := hω ▸ orderOf_pos ω
  have hpow : ω ^ (z.natMod M) = Units.mk0 x hx0 := by
    rw [← zpow_natCast, group_zpow_natMod_eq hpos (by rw [← hω, pow_orderOf_eq_one]) z, hz]
  exact ⟨z.natMod M, Int.natMod_lt hpos.ne', by rw [← Units.val_pow_eq_pow_val, hpow]; rfl⟩

variable (K F : Type*) [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]

private theorem subfield_period_props :
    let q := Fintype.card K; let m := Module.finrank K F
    let N := (Fintype.card F - 1) / (Fintype.card K - 1)
    1 < q ∧ 0 < q - 1 ∧ Fintype.card F = q ^ m ∧ q - 1 ∣ Fintype.card F - 1 ∧
    N * (q - 1) = Fintype.card F - 1 ∧ 0 < N ∧ N ∣ Fintype.card F - 1 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hF_card : Fintype.card F = Fintype.card K ^ Module.finrank K F := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := F)]
  have hq_dvd : Fintype.card K - 1 ∣ Fintype.card F - 1 := by
    rw [hF_card]; simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Fintype.card K) 1 _
  have hN_mul := Nat.div_mul_cancel hq_dvd
  have hF_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))
  exact ⟨hq, Nat.sub_pos_of_lt hq, hF_card, hq_dvd, hN_mul,
    Nat.div_pos (Nat.le_of_dvd hF_pos hq_dvd) (Nat.sub_pos_of_lt hq), ⟨_, hN_mul.symm⟩⟩

private theorem omega_pow_period_mem_subfield {ω : Fˣ} (hω : orderOf ω = Fintype.card F - 1) :
    ∃ c : Kˣ, algebraMap K F (c : K) = (ω : F) ^ ((Fintype.card F - 1) / (Fintype.card K - 1)) := by
  obtain ⟨_, _, _, _, hN_mul, _, _⟩ := subfield_period_props K F
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  have hωN_pow : ((ω : F) ^ N) ^ (Fintype.card K - 1) = 1 := by
    rw [← pow_mul, hN_mul, ← hω, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hmem : (ω : F) ^ N ∈ IntermediateField.frobeniusPow K F 1 := by
    rw [IntermediateField.mem_frobeniusPow, pow_one, Nat.card_eq_fintype_card,
      show Fintype.card K = (Fintype.card K - 1) + 1 by
        have := Fintype.one_lt_card (α := K); omega, pow_succ, hωN_pow, one_mul]
  rw [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hmem
  obtain ⟨c₀, hc₀⟩ := hmem
  exact ⟨Units.mk0 c₀ (by rintro rfl; rw [map_zero] at hc₀; exact pow_ne_zero _ ω.ne_zero hc₀.symm),
    hc₀⟩

/-- Equation (`\label{dimv}`): projective exponents
`T = {0 ≤ t < (|F| - 1) / (|K| - 1) | ω ^ t ∈ R}`. -/
noncomputable def subspaceCyclotomicIndexSet (ω : Fˣ) (R : Submodule K F) : Finset ℕ := by
  let _ : DecidablePred (· ∈ R) := Classical.decPred _
  exact (range ((Fintype.card F - 1) / (Fintype.card K - 1))).filter fun t ↦ (ω : F) ^ t ∈ R

/-- Definitional unfolding of `subspaceCyclotomicIndexSet`. -/
theorem subspaceCyclotomicIndexSet_def (ω : Fˣ) (R : Submodule K F) :
    subspaceCyclotomicIndexSet K F ω R = let _ : DecidablePred (· ∈ R) := Classical.decPred _
      (range ((Fintype.card F - 1) / (Fintype.card K - 1))).filter fun t ↦ (ω : F) ^ t ∈ R := rfl

/-- Membership characterization of `subspaceCyclotomicIndexSet`. -/
@[simp, grind =]
theorem mem_subspaceCyclotomicIndexSet {ω : Fˣ} {R : Submodule K F} {t : ℕ} :
    t ∈ subspaceCyclotomicIndexSet K F ω R ↔
      t < (Fintype.card F - 1) / (Fintype.card K - 1) ∧ (ω : F) ^ t ∈ R := by
  simp [subspaceCyclotomicIndexSet]

/-- Projective ray decomposition of `R \ {0}` into `(t, l)` with `t ∈ T` and `0 ≤ l < q - 1`. -/
theorem mem_subspace_and_ne_zero_iff_exists_pow {ω : Fˣ} (hω : orderOf ω = Fintype.card F - 1)
    (R : Submodule K F) (x : F) :
    (x ∈ R ∧ x ≠ 0) ↔ ∃ t ∈ subspaceCyclotomicIndexSet K F ω R, ∃ l < Fintype.card K - 1,
      x = (ω : F) ^ (t + l * ((Fintype.card F - 1) / (Fintype.card K - 1))) := by
  obtain ⟨_, _, _, _, hN_mul, hN_pos, _⟩ := subfield_period_props K F
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  obtain ⟨c, hc⟩ := omega_pow_period_mem_subfield K F hω; constructor
  · rintro ⟨hxR, hx0⟩; obtain ⟨k, hk_lt, rfl⟩ := exists_omega_pow_lt hω hx0
    have hpow_eq : (ω : F) ^ k = ((c : K) ^ (k / N)) • ((ω : F) ^ (k % N)) := by
      conv_lhs => rw [← Nat.mod_add_div k N]
      rw [pow_add, pow_mul, ← hc, ← map_pow, Algebra.smul_def, mul_comm]
    refine ⟨k % N, (mem_subspaceCyclotomicIndexSet K F).mpr ⟨Nat.mod_lt k hN_pos, ?_⟩,
      k / N, Nat.div_lt_of_lt_mul (by dsimp only [N]; linarith [hN_mul, hk_lt]),
      by rw [Nat.mul_comm, Nat.mod_add_div]⟩; rw [hpow_eq] at hxR
    simpa only [inv_smul_smul₀ (pow_ne_zero _ c.ne_zero)] using R.smul_mem ((c : K) ^ (k / N))⁻¹ hxR
  · rintro ⟨t, ht, l, _, rfl⟩; refine ⟨?_, pow_ne_zero _ ω.ne_zero⟩
    rw [pow_add, Nat.mul_comm l N, pow_mul, ← hc, ← map_pow, mul_comm, ← Algebra.smul_def]
    exact R.smul_mem _ ((mem_subspaceCyclotomicIndexSet K F).mp ht).2

/-- Cardinality formula (`\label{dimv}`): `|T| = (|K| ^ dim_K R - 1) / (|K| - 1)`. -/
theorem card_subspaceCyclotomicIndexSet {ω : Fˣ} (hω : orderOf ω = Fintype.card F - 1)
    (R : Submodule K F) :
    (subspaceCyclotomicIndexSet K F ω R).card =
      (Fintype.card K ^ Module.finrank K R - 1) / (Fintype.card K - 1) := by
  classical
  obtain ⟨_, hq_pos, _, _, hN_mul, hN_pos, _⟩ := subfield_period_props K F
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  let S : Finset F := univ.filter fun x : F ↦ x ∈ R ∧ x ≠ 0
  have hS_card : S.card = Fintype.card K ^ Module.finrank K R - 1 := by
    have hbij : S.card = ((univ : Finset R).erase 0).card :=
      card_bij (fun x hx ↦ ⟨x, (mem_filter.mp hx).2.1⟩) (fun _ hx ↦ mem_erase.mpr
          ⟨fun h0 ↦ (mem_filter.mp hx).2.2 (congrArg Subtype.val h0), mem_univ _⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ⟨y.1, mem_filter.mpr
          ⟨mem_univ _, y.2, fun h0 ↦ (mem_erase.mp hy).1 (Subtype.ext h0)⟩, rfl⟩)
    rw [hbij, card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := K) (V := R), Nat.card_eq_fintype_card]
  have hprod_card : ((subspaceCyclotomicIndexSet K F ω R) ×ˢ range (Fintype.card K - 1)).card =
      S.card := by
    refine card_bij (fun p _ ↦ (ω : F) ^ (p.1 + p.2 * N)) (fun ⟨t, l⟩ hp ↦ by
        rw [mem_product, mem_range] at hp; exact mem_filter.mpr ⟨mem_univ _,
          (mem_subspace_and_ne_zero_iff_exists_pow K F hω R _).mpr ⟨t, hp.1, l, hp.2, rfl⟩⟩)
      (fun ⟨t₁, l₁⟩ hp₁ ⟨t₂, l₂⟩ hp₂ heq ↦ by
        simp only [mem_product, mem_range] at hp₁ hp₂
        have ht₁ := ((mem_subspaceCyclotomicIndexSet K F).mp hp₁.1).1
        have ht₂ := ((mem_subspaceCyclotomicIndexSet K F).mp hp₂.1).1
        have hbnd : ∀ t l, t < N → l < Fintype.card K - 1 → t + l * N < Fintype.card F - 1 :=
          fun t l ht hl ↦ lt_of_lt_of_le (by linarith)
            ((Nat.mul_le_mul_right N hl).trans (by rw [Nat.mul_comm]; exact hN_mul.le))
        have heq_exp := pow_inj_of_lt_orderOf hω
          (hbnd t₁ l₁ ht₁ hp₁.2) (hbnd t₂ l₂ ht₂ hp₂.2) (Units.ext heq)
        have hmod := congrArg (· % N) heq_exp
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hmod
        exact Prod.ext hmod
          (Nat.eq_of_mul_eq_mul_right hN_pos (Nat.add_left_cancel (hmod ▸ heq_exp))))
      (fun x hx ↦ by
        obtain ⟨t, ht, l, hl, rfl⟩ :=
          (mem_subspace_and_ne_zero_iff_exists_pow K F hω R x).mp (mem_filter.mp hx).2
        exact ⟨(t, l), mem_product.mpr ⟨ht, mem_range.mpr hl⟩, rfl⟩)
  rw [card_product, card_range] at hprod_card
  rw [← hS_card, ← hprod_card, Nat.mul_div_cancel _ hq_pos]

end SubspaceIndexSet

/-! ### 2. Lemma 3.1 (`\label{QF2}`): Subspace Intersection with Shifted Elliptic Quadric -/

section LemmaQF2

private theorem cyclotomic_period_props (K F E : Type*) [Field K] [Fintype K] [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra K F] [Algebra F E] (hEF : Module.finrank F E = 2) :
    let q := Fintype.card K; let m := Module.finrank K F
    let N := (Fintype.card F - 1) / (Fintype.card K - 1)
    1 < q ∧ 1 < Fintype.card F ∧ Fintype.card F = q ^ m ∧ Fintype.card E = Fintype.card F ^ 2 ∧
    N * (q - 1) = Fintype.card F - 1 ∧ 0 < N ∧ N ∣ Fintype.card F - 1 ∧
    N ∣ Fintype.card E - 1 ∧ (Fintype.card E - 1) / N = (q ^ m + 1) * (q - 1) := by
  obtain ⟨hq, _, hF_card, _, hN_mul, hN_pos, hN_dvd_F⟩ := subfield_period_props K F
  set N := (Fintype.card F - 1) / (Fintype.card K - 1)
  have hE_card : Fintype.card E = Fintype.card F ^ 2 := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hEF]
  have hF_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hfacE : Fintype.card E - 1 = N *
      ((Fintype.card K ^ Module.finrank K F + 1) * (Fintype.card K - 1)) := by
    have hsq : Fintype.card E - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
      rw [hE_card]
      zify [show 1 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
    rw [hsq, ← hN_mul, hF_card]; ring
  exact ⟨hq, hF_gt, hF_card, hE_card, hN_mul, hN_pos, hN_dvd_F, ⟨_, hfacE⟩,
    by rw [hfacE, Nat.mul_div_cancel_left _ hN_pos]⟩

private theorem algebraMap_norm_eq_mul_pow_dc {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.norm F x) = x * x ^ Fintype.card F := by
  let _ := Fintype.ofFinite E
  rw [FiniteField.algebraMap_norm_eq_prod_pow F E x, hEF, prod_range_succ, prod_range_succ,
    prod_range_zero, Nat.card_eq_fintype_card, pow_zero, pow_one, pow_one, one_mul]

private theorem norm_alpha_zpow_eq_omega_zpow {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2) {α : Eˣ} {ω : Fˣ}
    (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) (k : ℤ) :
    Algebra.norm F ((α : E) ^ k) = (ω : F) ^ k := by
  apply (algebraMap F E).injective
  rw [map_zpow₀ (algebraMap F E), algebraMap_norm_eq_mul_pow_dc hEF, hω, ← zpow_natCast,
    ← zpow_mul, ← zpow_add₀ α.ne_zero, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring

variable (K F E : Type*) [Field K] [Fintype K] [DecidableEq K] [Field F] [Fintype F]
  [Field E] [Fintype E] [DecidableEq E] [Algebra K F] [Algebra F E] [Algebra K E]
  [IsScalarTower K F E]

private theorem zpow_alpha_mem_ellipticCyclotomicUnion_iff (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) (k : ℤ) :
    (α : E) ^ k ∈ ellipticCyclotomicUnion K F E α ω ↔ Algebra.trace K F ((ω : F) ^ k) = 0 := by
  rw [← zeros_ellipticTraceNormForm_eq_ellipticCyclotomicUnion K F E hEF hα hω, mem_filter]
  simp only [mem_univ, true_and, zpow_ne_zero _ α.ne_zero, ne_eq, not_false_eq_true,
    ellipticTraceNormForm_def, norm_alpha_zpow_eq_omega_zpow hEF hω]

/-- **Lemma 3.1 (`\label{QF2}`)**: `#{t ∈ T | α ^ (t + u) ∈ ellipticCyclotomicUnion K F E α ω}`
equals `(q ^ dim_K R - 1) / (q - 1)` or `(q ^ (dim_K R - 1) - 1) / (q - 1)`. -/
theorem card_inter_subspaceShift_ellipticCyclotomicUnion (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (u : ℤ) :
    ((subspaceCyclotomicIndexSet K F ω R).filter fun t : ℕ ↦
        (α : E) ^ ((t : ℤ) + u) ∈ ellipticCyclotomicUnion K F E α ω).card =
      (Fintype.card K ^ Module.finrank K R - 1) / (Fintype.card K - 1) ∨
    ((subspaceCyclotomicIndexSet K F ω R).filter fun t : ℕ ↦
        (α : E) ^ ((t : ℤ) + u) ∈ ellipticCyclotomicUnion K F E α ω).card =
      (Fintype.card K ^ (Module.finrank K R - 1) - 1) / (Fintype.card K - 1) := by
  have hω_ord := orderOf_omega hEF hα hω; have hF_gt : 1 < Fintype.card F := Fintype.one_lt_card
  set M := Fintype.card F - 1; have hpow_M : ω ^ (Fintype.card F - 1) = 1 := by
    change ω ^ M = 1; rw [← hω_ord, pow_orderOf_eq_one]
  let v : ℕ := u.natMod M; have hω_u : (ω : F) ^ u = (ω : F) ^ v := by
    have h1 := congrArg Units.val (group_zpow_natMod_eq (Nat.sub_pos_of_lt hF_gt) hpow_M u)
    simpa [v] using h1.symm
  let f : F →ₗ[K] K := Algebra.trace K F ∘ₗ LinearMap.mulLeft K ((ω : F) ^ v)
  let Hv : Submodule K F := LinearMap.ker f
  have hflt : (subspaceCyclotomicIndexSet K F ω R).filter (fun t : ℕ ↦
      (α : E) ^ ((t : ℤ) + u) ∈ ellipticCyclotomicUnion K F E α ω) =
      subspaceCyclotomicIndexSet K F ω (R ⊓ Hv) := by
    ext t; simp only [mem_filter, zpow_alpha_mem_ellipticCyclotomicUnion_iff K F E hEF hα hω]
    rw [zpow_add₀ ω.ne_zero, zpow_natCast, hω_u, mul_comm ((ω : F) ^ t)]
    simp only [mem_subspaceCyclotomicIndexSet, Submodule.mem_inf, Hv, LinearMap.mem_ker, f,
      LinearMap.comp_apply, LinearMap.mulLeft_apply]; tauto
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ := FiniteField.trace_surjective (K := K) (L := F) y
    exact ⟨((ω : F) ^ v)⁻¹ * x, by simp [f, hx]⟩
  have hm_pos : 1 ≤ Module.finrank K F := Module.finrank_pos
  have hker_dim : Module.finrank K ↥Hv = Module.finrank K F - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Module.finrank_self] at hrk
    dsimp only [Hv]; omega
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq R Hv
  have hsup_le := Submodule.finrank_le (R := K) (R ⊔ Hv)
  have hinf_le := Submodule.finrank_mono (R := K) (inf_le_left : R ⊓ Hv ≤ R)
  rw [hflt, card_subspaceCyclotomicIndexSet K F hω_ord (R ⊓ Hv)]
  rcases (by omega : Module.finrank K ↥(R ⊓ Hv) = Module.finrank K R ∨
      Module.finrank K ↥(R ⊓ Hv) = Module.finrank K R - 1) with h | h <;> simp [h]

/-- Natural-exponent specialization of **Lemma 3.1 (`\label{QF2}`)** for `0 ≤ u < q^{2m} - 1`. -/
theorem card_image_subspaceShift_inter_ellipticCyclotomicUnion (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) {u : ℕ} (_hu : u < Fintype.card E - 1) :
    (((subspaceCyclotomicIndexSet K F ω R).image fun t ↦ (α : E) ^ (t + u)) ∩
        ellipticCyclotomicUnion K F E α ω).card =
      (Fintype.card K ^ Module.finrank K R - 1) / (Fintype.card K - 1) ∨
    (((subspaceCyclotomicIndexSet K F ω R).image fun t ↦ (α : E) ^ (t + u)) ∩
        ellipticCyclotomicUnion K F E α ω).card =
      (Fintype.card K ^ (Module.finrank K R - 1) - 1) / (Fintype.card K - 1) := by
  obtain ⟨_, hF_gt, _, hE_card, _, _, _, _, _⟩ := cyclotomic_period_props K F E hEF
  have hinj : Set.InjOn (fun t : ℕ ↦ (α : E) ^ (t + u)) (subspaceCyclotomicIndexSet K F ω R) := by
    intro t₁ ht₁ t₂ ht₂ heq; dsimp only at heq
    rw [mem_coe, mem_subspaceCyclotomicIndexSet] at ht₁ ht₂
    have hN_le := Nat.div_le_self (Fintype.card F - 1) (Fintype.card K - 1)
    have hFE_le : Fintype.card F ≤ Fintype.card E := by rw [hE_card]; nlinarith
    have heq' : α ^ t₁ * α ^ u = α ^ t₂ * α ^ u := Units.ext (by simpa [pow_add] using heq)
    exact pow_inj_of_lt_orderOf hα (by omega) (by omega) (mul_right_cancel heq')
  have himg_eq : ((subspaceCyclotomicIndexSet K F ω R).image fun t ↦ (α : E) ^ (t + u)) ∩
        ellipticCyclotomicUnion K F E α ω =
      ((subspaceCyclotomicIndexSet K F ω R).filter fun t : ℕ ↦
        (α : E) ^ ((t : ℤ) + (u : ℤ)) ∈ ellipticCyclotomicUnion K F E α ω).image
        fun t ↦ (α : E) ^ (t + u) := by
    ext y; simp only [mem_inter, mem_image, mem_filter, ← Nat.cast_add, zpow_natCast]
    exact ⟨fun ⟨⟨t, ht, h⟩, hy⟩ ↦ ⟨t, ⟨ht, h ▸ hy⟩, h⟩, fun ⟨t, ⟨ht, hy⟩, h⟩ ↦ ⟨⟨t, ht, h⟩, h ▸ hy⟩⟩
  rw [himg_eq, card_image_of_injOn (hinj.mono (filter_subset _ _))]
  exact card_inter_subspaceShift_ellipticCyclotomicUnion K F E hEF hα hω R (u : ℤ)

end LemmaQF2

/-! ### 3. Cyclotomic Denniston Set `𝓓 ⊆ F × E` -/

section DennistonSet

variable (K F E : Type*) [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  [Field E] [Fintype E] [DecidableEq E] [Algebra K F]

/-- The cyclotomic Denniston subset
`𝓓 = ⋃_{0 ≤ i < N} (C_i^{(N, |F|)} ×ˢ ⋃_{t ∈ T} C_{i + t}^{(N, |E|)}) ∪ ((F \ {0}) ×ˢ {0})`
inside `F × E`, where `N = (|F| - 1) / (|K| - 1)`. -/
noncomputable def dennistonCyclotomicSet (α : Eˣ) (ω : Fˣ) (R : Submodule K F) :
    Finset (F × E) :=
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  ((range N).biUnion fun i ↦ cyclotomicClass ω N i ×ˢ
    (subspaceCyclotomicIndexSet K F ω R).biUnion fun t ↦ cyclotomicClass α N (i + t)) ∪
    ((univ.erase (0 : F)) ×ˢ {(0 : E)})

/-- Definitional unfolding of `dennistonCyclotomicSet`. -/
theorem dennistonCyclotomicSet_def (α : Eˣ) (ω : Fˣ) (R : Submodule K F) :
    dennistonCyclotomicSet K F E α ω R = let N := (Fintype.card F - 1) / (Fintype.card K - 1)
      ((range N).biUnion fun i ↦ cyclotomicClass ω N i ×ˢ
        (subspaceCyclotomicIndexSet K F ω R).biUnion fun t ↦ cyclotomicClass α N (i + t)) ∪
        ((univ.erase (0 : F)) ×ˢ {(0 : E)}) := rfl

private theorem cyclotomicClass_omega_eq_image_subfield [DecidableEq K] {ω : Fˣ}
    (hω : orderOf ω = Fintype.card F - 1) (i : ℤ) :
    cyclotomicClass ω ((Fintype.card F - 1) / (Fintype.card K - 1)) i =
      (univ.erase (0 : K)).image fun c : K ↦ (ω : F) ^ i * algebraMap K F c := by
  obtain ⟨_, _, _, _, hN_mul, hN_pos, _⟩ := subfield_period_props K F
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  obtain ⟨c₀, hc₀⟩ := omega_pow_period_mem_subfield K F hω
  have hc₀_ord : orderOf c₀ = Fintype.card K - 1 := by
    have h1 : orderOf ((ω : F) ^ N) = Fintype.card K - 1 := by
      rw [← Units.val_pow_eq_pow_val ω N, orderOf_units, orderOf_pow, hω,
        Nat.gcd_eq_right ⟨Fintype.card K - 1, hN_mul.symm⟩]
      exact Nat.div_eq_of_eq_mul_left hN_pos (hN_mul.symm.trans (Nat.mul_comm _ _))
    have h2 : orderOf ((algebraMap K F).toMonoidHom c₀) = orderOf ((ω : F) ^ N) := by
      simpa [orderOf_units] using congrArg orderOf hc₀
    rw [orderOf_injective (algebraMap K F).toMonoidHom (algebraMap K F).injective c₀] at h2
    simpa [orderOf_units] using h2.trans h1
  let q₀ : ℤ := i / (N : ℤ)
  have hc₀' : (ω : F) ^ N = algebraMap K F c₀ := hc₀.symm
  have hi_decomp : (ω : F) ^ i = (ω : F) ^ (i.natMod N : ℤ) * algebraMap K F ((c₀ : K) ^ q₀) := by
    have hmod_i : (i.natMod N : ℤ) + (N : ℤ) * q₀ = i := by
      have h1 := natCast_natMod_int i hN_pos
      dsimp only [N, q₀] at h1 ⊢; linarith [Int.emod_add_mul_ediv i (N : ℤ)]
    conv_lhs => rw [← hmod_i]
    rw [zpow_add₀ ω.ne_zero, zpow_mul, zpow_natCast (ω : F) N, hc₀', map_zpow₀]
  have hpow_rw : ∀ j : ℕ, (ω : F) ^ (i.natMod N + N * j) =
      (ω : F) ^ i * algebraMap K F ((c₀ : K) ^ (-q₀) * (c₀ : K) ^ j) := fun j ↦ by
    rw [map_mul, ← mul_assoc, hi_decomp, mul_assoc ((ω : F) ^ (i.natMod N : ℤ)), ← map_mul,
      ← zpow_add₀ c₀.ne_zero, add_neg_cancel, zpow_zero, map_one, mul_one, map_pow, hc₀,
      ← pow_mul, zpow_natCast, ← pow_add]
  ext x; simp only [mem_cyclotomicClass, mem_image, mem_erase, mem_univ, and_true]
  refine ⟨fun ⟨j, _, hx⟩ ↦ ⟨(c₀ : K) ^ (-q₀) * (c₀ : K) ^ j,
      mul_ne_zero (zpow_ne_zero _ c₀.ne_zero) (pow_ne_zero j c₀.ne_zero),
      (hpow_rw j).symm.trans hx.symm⟩, fun ⟨c, hc0, hx⟩ ↦ ?_⟩
  obtain ⟨j, hj, hj_eq⟩ :=
    exists_omega_pow_lt hc₀_ord (mul_ne_zero (zpow_ne_zero q₀ c₀.ne_zero) hc0)
  refine ⟨j, by rwa [Nat.div_eq_of_eq_mul_right hN_pos hN_mul.symm], ?_⟩
  rw [← hx, hpow_rw j, ← hj_eq, ← mul_assoc, ← zpow_add₀ c₀.ne_zero, neg_add_cancel, zpow_zero,
    one_mul]

/-- Subfield-coset characterization of `dennistonCyclotomicSet` (line 370 of `main.tex`). -/
theorem dennistonCyclotomicSet_eq_smul_subfield [DecidableEq K] [Algebra F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) (R : Submodule K F) :
    dennistonCyclotomicSet K F E α ω R = let N := (Fintype.card F - 1) / (Fintype.card K - 1)
      ((range N).biUnion fun i ↦
        ((univ.erase (0 : K)).image fun c : K ↦ (ω : F) ^ i * algebraMap K F c) ×ˢ
          (subspaceCyclotomicIndexSet K F ω R).biUnion fun t ↦ cyclotomicClass α N (i + t)) ∪
        ((univ.erase (0 : F)) ×ˢ {(0 : E)}) := by
  dsimp only [dennistonCyclotomicSet]; congr 1; refine biUnion_congr rfl fun i _ ↦ ?_
  simp [cyclotomicClass_omega_eq_image_subfield K F (orderOf_omega hEF hα hω)]

private theorem disjoint_denniston_left_right (α : Eˣ) (ω : Fˣ) (R : Submodule K F) :
    let N := (Fintype.card F - 1) / (Fintype.card K - 1)
    Disjoint ((range N).biUnion fun i ↦ cyclotomicClass ω N i ×ˢ
        (subspaceCyclotomicIndexSet K F ω R).biUnion fun t ↦ cyclotomicClass α N (i + t))
      ((univ.erase (0 : F)) ×ˢ {(0 : E)}) := by
  rw [disjoint_left]; intro p hp1 hp2
  simp only [mem_biUnion, mem_product, mem_singleton] at hp1 hp2
  obtain ⟨_, _, _, _, _, hy⟩ := hp1; rw [hp2.2] at hy; exact zero_notMem_cyclotomicClass α _ _ hy

private theorem pairwiseDisjoint_denniston_outer [Algebra F E] (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) (R : Submodule K F) :
    let N := (Fintype.card F - 1) / (Fintype.card K - 1)
    Set.PairwiseDisjoint (↑(range N) : Set ℕ) fun i : ℕ ↦ cyclotomicClass ω N i ×ˢ
      (subspaceCyclotomicIndexSet K F ω R).biUnion fun t ↦ cyclotomicClass α N (i + t) := by
  obtain ⟨_, _, _, _, _, hN_pos, hN_dvd_F, _, _⟩ := cyclotomic_period_props K F E hEF
  dsimp only; intro i₁ hi₁ i₂ hi₂ hne; rw [mem_coe, mem_range] at hi₁ hi₂
  have hdisj := disjoint_cyclotomicClass (α := ω) (orderOf_omega hEF hα hω) hN_pos hN_dvd_F
    (i₁ := i₁) (i₂ := i₂) (by
      rw [natCast_natMod_dc, natCast_natMod_dc, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂]
      exact hne)
  exact disjoint_left.mpr fun p hp₁ hp₂ ↦
    disjoint_left.mp hdisj (mem_product.mp hp₁).1 (mem_product.mp hp₂).1

omit [DecidableEq F] in
private theorem pairwiseDisjoint_denniston_inner [Algebra F E] (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1) (ω : Fˣ) (R : Submodule K F) (i : ℤ) :
    let N := (Fintype.card F - 1) / (Fintype.card K - 1)
    Set.PairwiseDisjoint (↑(subspaceCyclotomicIndexSet K F ω R) : Set ℕ) fun t : ℕ ↦
      cyclotomicClass α N (i + t) := by
  obtain ⟨_, _, _, _, _, hN_pos, _, hN_dvd_E, _⟩ := cyclotomic_period_props K F E hEF
  dsimp only; intro t₁ ht₁ t₂ ht₂ hne; rw [mem_coe, mem_subspaceCyclotomicIndexSet] at ht₁ ht₂
  refine disjoint_cyclotomicClass hα hN_pos hN_dvd_E fun heq ↦
    hne ((int_add_emod_eq_iff i ht₁.1 ht₂.1).mp ?_)
  rw [← natCast_natMod_int _ hN_pos, ← natCast_natMod_int _ hN_pos, heq]

/-- Cardinality of `dennistonCyclotomicSet K F E α ω R` (line 379 of `main.tex`):
`|𝓓| = (q ^ (m + r) - q ^ m + q ^ r) * (q ^ m - 1)`. -/
theorem card_dennistonCyclotomicSet [Algebra F E] (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) (R : Submodule K F) :
    let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
    (dennistonCyclotomicSet K F E α ω R).card = (q ^ (m + r) - q ^ m + q ^ r) * (q ^ m - 1) := by
  have hω_ord := orderOf_omega hEF hα hω
  obtain ⟨hq, _, hF_card, _, hN_mul, hN_pos, hN_dvd_F, hN_dvd_E, hdiv_E⟩ :=
    cyclotomic_period_props K F E hEF
  dsimp only; let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  have hdiv_F : (Fintype.card F - 1) / N = q - 1 := by
    rw [← hN_mul, Nat.mul_div_cancel_left _ hN_pos]
  have hT_mul : (subspaceCyclotomicIndexSet K F ω R).card * (q - 1) = q ^ r - 1 := by
    rw [card_subspaceCyclotomicIndexSet K F hω_ord R,
      Nat.div_mul_cancel (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 r)]
  rw [dennistonCyclotomicSet, card_union_of_disjoint (disjoint_denniston_left_right K F E α ω R),
    card_biUnion (pairwiseDisjoint_denniston_outer K F E hEF hα hω R), sum_congr rfl fun i _ ↦ by
      rw [card_product, card_cyclotomicClass hω_ord hN_pos hN_dvd_F, hdiv_F,
        card_biUnion (pairwiseDisjoint_denniston_inner K F E hEF hα ω R i),
        sum_congr rfl fun t _ ↦ by rw [card_cyclotomicClass hα hN_pos hN_dvd_E, hdiv_E],
        Finset.sum_const, smul_eq_mul, mul_left_comm _ (q ^ m + 1), hT_mul],
    Finset.sum_const, card_range, smul_eq_mul, card_product, card_singleton, mul_one,
    card_erase_of_mem (mem_univ _), card_univ, ← mul_assoc, hN_mul, hF_card]
  have hqm1 := Nat.one_le_pow m q (by omega); have hqr1 := Nat.one_le_pow r q (by omega)
  have hqmr : q ^ m ≤ q ^ (m + r) := by rw [pow_add]; exact Nat.le_mul_of_pos_right _ hqr1
  dsimp only [q, m, r] at hqm1 hqr1 hqmr ⊢; zify [hqm1, hqr1, hqmr]; rw [pow_add]; ring

/-- Zero does not belong to `dennistonCyclotomicSet K F E α ω R`. -/
theorem zero_notMem_dennistonCyclotomicSet (α : Eˣ) (ω : Fˣ) (R : Submodule K F) :
    (0 : F × E) ∉ dennistonCyclotomicSet K F E α ω R := by
  simp only [dennistonCyclotomicSet, mem_union, mem_biUnion, mem_product, mem_erase,
    mem_singleton, not_or]
  exact ⟨fun ⟨i, _, h0, _⟩ ↦ zero_notMem_cyclotomicClass ω _ i h0, fun h ↦ h.1.1 rfl⟩

private theorem mem_cyclotomicClass_mul_pow_period {G : Type*} [Field G] [Fintype G] [DecidableEq G]
    {g : Gˣ} (hg : orderOf g = Fintype.card G - 1) {N : ℕ} (hN_pos : 0 < N)
    (hNdvd : N ∣ Fintype.card G - 1) (idx : ℤ) (s : ℕ) {x : G} (hx : x ∈ cyclotomicClass g N idx) :
    (g : G) ^ (N * s) * x ∈ cyclotomicClass g N idx := by
  obtain ⟨j, _, rfl⟩ := mem_cyclotomicClass.mp hx; rw [mem_cyclotomicClass]
  set M := (Fintype.card G - 1) / N with hM_def
  have hM_pos : 0 < M :=
    Nat.div_pos (Nat.le_of_dvd (by have := Fintype.one_lt_card (α := G); omega) hNdvd) hN_pos
  have hpow_NM : g ^ (N * M) = 1 := by
    rw [hM_def, Nat.mul_div_cancel' hNdvd, ← hg, pow_orderOf_eq_one]
  refine ⟨(j + s) % M, Nat.mod_lt _ hM_pos, ?_⟩
  have hcong : (g : G) ^ (N * ((j + s) % M)) = (g : G) ^ (N * (j + s)) := by
    have hmod : ((N : ℤ) * (((j + s) % M : ℕ) : ℤ)) % ((N * M : ℕ) : ℤ) =
        ((N : ℤ) * ((j + s : ℕ) : ℤ)) % ((N * M : ℕ) : ℤ) := by
      push_cast; simp only [Int.mul_emod_mul_of_pos _ _ (Nat.cast_pos.mpr hN_pos)]
      congr 1; exact_mod_cast Nat.mod_mod (j + s) M
    exact_mod_cast congrArg Units.val
      (group_zpow_eq_of_modEq (by positivity : 0 < N * M) hpow_NM hmod)
  rw [← pow_add, show N * s + (idx.natMod N + N * j) = idx.natMod N + N * (j + s) by ring,
    pow_add, pow_add, hcong]

private theorem smul_mem_dennistonCyclotomicSet_of_omega_pow [Algebra F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) (R : Submodule K F)
    (l₀ : ℕ) {p : F × E} (hp : p ∈ dennistonCyclotomicSet K F E α ω R) :
    let N := (Fintype.card F - 1) / (Fintype.card K - 1)
    ((ω : F) ^ (N * l₀) * p.1, (α : E) ^ (N * ((Fintype.card F + 1) * l₀)) * p.2) ∈
      dennistonCyclotomicSet K F E α ω R := by
  obtain ⟨_, _, _, _, _, hN_pos, hN_dvd_F, hN_dvd_E, _⟩ := cyclotomic_period_props K F E hEF
  simp only [dennistonCyclotomicSet, mem_union, mem_biUnion, mem_product, mem_erase,
    mem_singleton] at hp ⊢
  rcases hp with ⟨i, hiN, hx, t, ht, hy⟩ | ⟨hx0, hy0⟩
  · exact Or.inl ⟨i, hiN, mem_cyclotomicClass_mul_pow_period (orderOf_omega hEF hα hω) hN_pos
      hN_dvd_F i l₀ hx, t, ht, mem_cyclotomicClass_mul_pow_period hα hN_pos hN_dvd_E
        ((i : ℤ) + (t : ℤ)) ((Fintype.card F + 1) * l₀) hy⟩
  · exact Or.inr ⟨⟨mul_ne_zero (pow_ne_zero _ ω.ne_zero) hx0.1, mem_univ _⟩, by simp [hy0]⟩

/-- `dennistonCyclotomicSet K F E α ω R` is closed under negation (`-𝓓 = 𝓓`). -/
theorem isNegClosed_dennistonCyclotomicSet [Algebra F E] (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) (R : Submodule K F) :
    (dennistonCyclotomicSet K F E α ω R).IsNegClosed := by
  classical
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  have hneg1_mem : (-1 : F) ∈ cyclotomicClass ω N 0 := by
    rw [cyclotomicClass_omega_eq_image_subfield K F (orderOf_omega hEF hα hω)]
    exact mem_image.mpr ⟨(-1 : K), mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_univ _⟩, by simp⟩
  obtain ⟨l₀, _, hl₀_eq⟩ := mem_cyclotomicClass.mp hneg1_mem
  have hl₀_eq0 : (-1 : F) = (ω : F) ^ (N * l₀) := by simpa [Int.natMod] using hl₀_eq
  have hneg1_E : (-1 : E) = (α : E) ^ (N * ((Fintype.card F + 1) * l₀)) := by
    rw [show (-1 : E) = algebraMap F E (-1 : F) by simp, hl₀_eq0, map_pow, hω, ← pow_mul]
    congr 1; ring
  intro p hp
  rw [show (-p : F × E) = (-1 * p.1, -1 * p.2) by ext <;> simp, hl₀_eq0, hneg1_E]
  exact smul_mem_dennistonCyclotomicSet_of_omega_pow K F E hEF hα hω R l₀ hp

end DennistonSet

/-! ### 4. Additive Character Sums and Main Theorem 3.2 (`\label{MT}`) -/

section CharacterSumsAndTheorem32

/-- Product additive character `ψ_a × φ_b : (x, y) ↦ mulAddChar F a x * mulAddChar E b y` on
`F × E`. -/
noncomputable def prodMulAddChar (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    (a : F) (b : E) : AddChar (F × E) ℂ where
  toFun p := mulAddChar F a p.1 * mulAddChar E b p.2; map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]; ring

/-- Evaluation of `prodMulAddChar F E a b` at `(x, y)`. -/
@[simp, grind =]
theorem prodMulAddChar_apply (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    (a : F) (b : E) (p : F × E) :
    prodMulAddChar F E a b p = mulAddChar F a p.1 * mulAddChar E b p.2 := rfl

/-- `prodMulAddChar F E a b` is principal if and only if `a = 0` and `b = 0`. -/
@[simp]
theorem prodMulAddChar_eq_one_iff (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    (a : F) (b : E) : prodMulAddChar F E a b = 1 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨(mulAddChar_eq_one_iff F a).mp (DFunLike.ext _ _ fun x ↦ ?_),
      (mulAddChar_eq_one_iff E b).mp (DFunLike.ext _ _ fun y ↦ ?_)⟩,
    by rintro ⟨rfl, rfl⟩; ext p; simp⟩
  · simpa using DFunLike.congr_fun h (x, 0)
  · simpa using DFunLike.congr_fun h (0, y)

/-- Every complex additive character on `F × E` decomposes as `prodMulAddChar F E a b`. -/
theorem exists_prodMulAddChar_eq (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    (ψ : AddChar (F × E) ℂ) : ∃ (a : F) (b : E), prodMulAddChar F E a b = ψ := by
  obtain ⟨a, ha⟩ := exists_mulAddChar_eq F
    { toFun := fun x ↦ ψ (x, 0), map_zero_eq_one' := ψ.map_zero_eq_one
      map_add_eq_mul' := fun _ _ ↦ by rw [← ψ.map_add_eq_mul]; congr 1; ext <;> simp }
  obtain ⟨b, hb⟩ := exists_mulAddChar_eq E
    { toFun := fun y ↦ ψ (0, y), map_zero_eq_one' := ψ.map_zero_eq_one
      map_add_eq_mul' := fun _ _ ↦ by rw [← ψ.map_add_eq_mul]; congr 1; ext <;> simp }
  refine ⟨a, b, ?_⟩; ext ⟨x, y⟩
  rw [prodMulAddChar_apply, DFunLike.congr_fun ha x, DFunLike.congr_fun hb y,
    show (x, y) = (x, (0 : E)) + ((0 : F), y) by ext <;> simp, ψ.map_add_eq_mul]; rfl

private theorem evalAddFinset_prodMulAddChar_product {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] (a : F) (b : E) (S : Finset F) (U : Finset E) :
    evalAddFinset (prodMulAddChar F E a b) (S ×ˢ U) =
      evalAddFinset (mulAddChar F a) S * evalAddFinset (mulAddChar E b) U := by
  simp only [evalAddFinset_def, sum_product, prodMulAddChar_apply, ← mul_sum, ← sum_mul]

private theorem sum_mulAddChar_erase_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : F) : evalAddFinset (mulAddChar F a) (univ.erase (0 : F)) =
      if a = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  rw [evalAddFinset_def]; split_ifs with ha0
  · subst ha0; simp [card_erase_of_mem (mem_univ (0 : F)),
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)]
  · have htot := AddChar.sum_eq_zero_of_ne_one (AddChar.FiniteField.isPrimitive_stdAddChar F ha0)
    rw [← add_sum_erase _ _ (mem_univ (0 : F))] at htot; simp only [AddChar.map_zero_eq_one] at htot
    change 1 + ∑ x ∈ univ.erase 0, mulAddChar F a x = 0 at htot; linear_combination htot

private theorem sum_range_evalAddFinset_cyclotomicClass {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] {α : Eˣ} (hα : orderOf α = Fintype.card E - 1) {N : ℕ} (hN0 : 0 < N)
    (hNdvd : N ∣ Fintype.card E - 1) (b : E) (s : ℤ) :
    (∑ i ∈ range N, evalAddFinset (mulAddChar E b) (cyclotomicClass α N ((i : ℤ) + s))) =
      evalAddFinset (mulAddChar E b) (univ.erase (0 : E)) := by
  have hshift' : (∑ i ∈ range N,
      evalAddFinset (mulAddChar E b) (cyclotomicClass α N ((i : ℤ) + s))) =
      ∑ j ∈ range N, evalAddFinset (mulAddChar E b) (cyclotomicClass α N j) := by
    convert sum_range_natMod_shift hN0 s
      (fun j ↦ evalAddFinset (mulAddChar E b) (cyclotomicClass α N j)) using 3 with i
    exact (cyclotomicClass_natMod α N ((i : ℤ) + s)).symm
  rw [hshift', evalAddFinset_def (mulAddChar E b) (univ.erase 0),
    ← biUnion_cyclotomicClass hα hN0 hNdvd, sum_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦ by
      rw [mem_coe, mem_range] at hj₁ hj₂; exact disjoint_cyclotomicClass hα hN0 hNdvd
        (by simp [natCast_natMod_dc, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂, hne])]; rfl

variable (K F E : Type*) [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  [Field E] [Fintype E] [DecidableEq E] [Algebra K F] [Algebra F E]

/-- Master decomposition of `(ψ_a × φ_b)(𝓓)` for `dennistonCyclotomicSet K F E α ω R`. -/
theorem evalAddFinset_prodMulAddChar_dennistonCyclotomicSet
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (a : F) (b : E) :
    let N := (Fintype.card F - 1) / (Fintype.card K - 1)
    evalAddFinset (prodMulAddChar F E a b) (dennistonCyclotomicSet K F E α ω R) =
      (∑ i ∈ range N, evalAddFinset (mulAddChar F a) (cyclotomicClass ω N i) *
        ∑ t ∈ subspaceCyclotomicIndexSet K F ω R,
          evalAddFinset (mulAddChar E b) (cyclotomicClass α N (i + t))) +
      evalAddFinset (mulAddChar F a) (univ.erase (0 : F)) := by
  dsimp only; rw [dennistonCyclotomicSet, evalAddFinset_def,
    sum_union (disjoint_denniston_left_right K F E α ω R),
    sum_biUnion (pairwiseDisjoint_denniston_outer K F E hEF hα hω R)]; congr 1
  · refine sum_congr rfl fun i _ ↦ ?_; change evalAddFinset (prodMulAddChar F E a b) _ = _
    rw [evalAddFinset_prodMulAddChar_product, evalAddFinset_def (mulAddChar E b),
      sum_biUnion (pairwiseDisjoint_denniston_inner K F E hEF hα ω R i)]; rfl
  · change evalAddFinset (prodMulAddChar F E a b) _ = _
    rw [evalAddFinset_prodMulAddChar_product]; simp [evalAddFinset_def]

/-- **Theorem 3.2, Case (i)** (`a = 0, b ≠ 0`): `(ψ_0 × φ_b)(𝓓) = q ^ m - q ^ r`. -/
theorem evalAddFinset_prodMulAddChar_dennistonCyclotomicSet_zero_left
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) {b : E} (hb : b ≠ 0) :
    let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
    evalAddFinset (prodMulAddChar F E 0 b) (dennistonCyclotomicSet K F E α ω R) =
      (((q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ) := by
  have hω_ord := orderOf_omega hEF hα hω
  obtain ⟨hq, _, hF_card, _, hN_mul, hN_pos, hN_dvd_F, hN_dvd_E, _⟩ :=
    cyclotomic_period_props K F E hEF
  dsimp only; let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
  have hdiv_F : (Fintype.card F - 1) / N = q - 1 := by
    rw [← hN_mul, Nat.mul_div_cancel_left _ hN_pos]
  rw [evalAddFinset_prodMulAddChar_dennistonCyclotomicSet K F E hEF hα hω R 0 b,
    sum_congr rfl fun i _ ↦ by
      simp only [evalAddFinset_def, mulAddChar_zero, one_apply, sum_const, nsmul_eq_mul, mul_one]
      rw [card_cyclotomicClass hω_ord hN_pos hN_dvd_F, hdiv_F],
    ← mul_sum, sum_comm, sum_mulAddChar_erase_zero (0 : F), sum_congr rfl fun t _ ↦ by
      have hsum := sum_range_evalAddFinset_cyclotomicClass hα hN_pos hN_dvd_E b t
      have herase := sum_mulAddChar_erase_zero b; simp only [evalAddFinset_def] at hsum herase
      rw [hsum, herase, ite_eq_right_iff.mpr fun h ↦ absurd h hb],
    Finset.sum_const, card_subspaceCyclotomicIndexSet K F hω_ord R, nsmul_eq_mul]
  simp only [↓reduceIte, hF_card]
  have hT_cast : (((q ^ r - 1) / (q - 1) : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ) =
      (((q ^ r - 1 : ℕ) : ℤ) : ℂ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel
      (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 r), Int.cast_natCast]
  have hqr_le : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega); have hq_le : 1 ≤ q := by omega
  dsimp only [q, m, r] at *
  push_cast [Nat.one_le_pow (Module.finrank K F) (Fintype.card K) (by omega), hqr_le, hq_le]
    at hT_cast ⊢
  linear_combination -hT_cast

/-- **Theorem 3.2, Case (ii)** (`a ≠ 0, b = 0`): `(ψ_a × φ_0)(𝓓) = -q ^ (m + r) + q ^ m - q ^ r`. -/
theorem evalAddFinset_prodMulAddChar_dennistonCyclotomicSet_zero_right
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) {a : F} (ha : a ≠ 0) :
    let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
    evalAddFinset (prodMulAddChar F E a 0) (dennistonCyclotomicSet K F E α ω R) =
      ((-(q : ℤ) ^ (m + r) + (q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ) := by
  have hω_ord := orderOf_omega hEF hα hω
  obtain ⟨hq, _, _, _, _, hN_pos, hN_dvd_F, hN_dvd_E, hdiv_E⟩ := cyclotomic_period_props K F E hEF
  dsimp only; let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
  have hinner_val : (((subspaceCyclotomicIndexSet K F ω R).card * ((q ^ m + 1) * (q - 1)) : ℕ) :
      ℂ) = (((q ^ r - 1) * (q ^ m + 1) : ℕ) : ℂ) := by
    congr 1; rw [card_subspaceCyclotomicIndexSet K F hω_ord R, mul_comm (q ^ m + 1), ← mul_assoc,
      Nat.div_mul_cancel (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 r)]
  rw [evalAddFinset_prodMulAddChar_dennistonCyclotomicSet K F E hEF hα hω R a 0,
    sum_mulAddChar_erase_zero a, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
    sum_congr rfl fun i _ ↦ by
      rw [sum_congr rfl fun t _ ↦ by
          simp only [evalAddFinset_def, mulAddChar_zero, one_apply, sum_const, nsmul_eq_mul,
            mul_one]
          rw [card_cyclotomicClass hα hN_pos hN_dvd_E, hdiv_E],
        Finset.sum_const, nsmul_eq_mul, ← Nat.cast_mul, hinner_val], ← sum_mul]
  have houter := sum_range_evalAddFinset_cyclotomicClass hω_ord hN_pos hN_dvd_F a 0
  simp only [add_zero] at houter
  rw [houter, sum_mulAddChar_erase_zero a, ite_eq_right_iff.mpr fun h ↦ absurd h ha]
  have hqr : 1 ≤ Fintype.card K ^ Module.finrank K R := Nat.one_le_pow _ _ (by omega)
  dsimp only [q, m, r]; push_cast [hqr]; rw [pow_add]; ring

private theorem evalAddFinset_mulAddChar_cyclotomicClass_omega [DecidableEq K] {ω : Fˣ}
    (hω : orderOf ω = Fintype.card F - 1) (a : F) (i : ℕ) :
    evalAddFinset (mulAddChar F a)
      (cyclotomicClass ω ((Fintype.card F - 1) / (Fintype.card K - 1)) i) =
    if Algebra.trace K F (a * (ω : F) ^ i) = 0 then (Fintype.card K : ℂ) - 1 else -1 := by
  rw [cyclotomicClass_omega_eq_image_subfield K F hω, evalAddFinset_def, sum_image]
  · simp_rw [show ∀ c : K, mulAddChar F a ((ω : F) ^ (i : ℤ) * algebraMap K F c) =
        mulAddChar K (Algebra.trace K F (a * (ω : F) ^ i)) c from fun c ↦ by
      rw [mulAddChar_apply, mulAddChar_apply, canonicalAddChar_def,
        stdAddChar_eq_stdAddChar_trace (K := K), ← canonicalAddChar_def]; congr 1
      rw [zpow_natCast, ← mul_assoc, mul_comm _ (algebraMap K F c), ← Algebra.smul_def,
        LinearMap.map_smul, smul_eq_mul, mul_comm]]
    exact sum_mulAddChar_erase_zero (Algebra.trace K F (a * (ω : F) ^ i))
  · exact fun _ _ _ _ h ↦ (algebraMap K F).injective (mul_left_cancel₀ (zpow_ne_zero _ ω.ne_zero) h)

private theorem mul_zpow_mem_cyclotomicClass_iff {G : Type*} [Field G] [Fintype G] [DecidableEq G]
    {α : Gˣ} (hα : orderOf α = Fintype.card G - 1) {N : ℕ} (hN0 : 0 < N)
    (hNdvd : N ∣ Fintype.card G - 1) (j s : ℤ) (y : G) :
    (α : G) ^ s * y ∈ cyclotomicClass α N (j + s) ↔ y ∈ cyclotomicClass α N j := by
  set M := (Fintype.card G - 1) / N with hM_def
  have hM_pos : 0 < M :=
    Nat.div_pos (Nat.le_of_dvd (by have := Fintype.one_lt_card (α := G); omega) hNdvd) hN0
  have hpow_NM : α ^ (N * M) = 1 := by
    rw [hM_def, Nat.mul_div_cancel' hNdvd, ← hα, pow_orderOf_eq_one]
  have hrev : ∀ (j' s' : ℤ) (y' : G),
      y' ∈ cyclotomicClass α N j' → (α : G) ^ s' * y' ∈ cyclotomicClass α N (j' + s') := by
    intro j' s' y' hy'; obtain ⟨k', _, rfl⟩ := mem_cyclotomicClass.mp hy'
    let q₁ : ℤ := (s' + (j'.natMod N : ℤ)) / (N : ℤ)
    have hdecomp : s' + (j'.natMod N : ℤ) = ((j' + s').natMod N : ℤ) + (N : ℤ) * q₁ := by
      have h2 := natCast_natMod_int (s' + (j'.natMod N : ℤ)) hN0
      rw [natMod_add_self_left s' j' N hN0] at h2; dsimp [q₁]
      linarith [Int.emod_add_mul_ediv (s' + (j'.natMod N : ℤ)) (N : ℤ)]
    refine mem_cyclotomicClass.mpr ⟨((k' : ℤ) + q₁).natMod M, Int.natMod_lt hM_pos.ne', ?_⟩
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ α.ne_zero, ← Units.val_zpow_eq_zpow_val,
      ← Units.val_zpow_eq_zpow_val]; congr 1
    apply group_zpow_eq_of_modEq (by positivity : 0 < N * M) hpow_NM
    have hmul_mod := congrArg ((N : ℤ) * ·) (natCast_natMod_int ((k' : ℤ) + q₁) hM_pos)
    simp only [← Int.mul_emod_mul_of_pos _ _ (Nat.cast_pos.mpr hN0)] at hmul_mod; push_cast
    rw [← add_assoc, hdecomp, show ((j' + s').natMod N : ℤ) + (N : ℤ) * q₁ + (N : ℤ) * (k' : ℤ) =
        ((j' + s').natMod N : ℤ) + (N : ℤ) * ((k' : ℤ) + q₁) by ring]
    conv_rhs =>
      rw [Int.add_emod ((j' + s').natMod N : ℤ), hmul_mod]; simp [Int.emod_emod, ← Int.add_emod]
  refine ⟨fun h ↦ ?_, hrev j s y⟩; have h' := hrev (j + s) (-s) ((α : G) ^ s * y) h
  rwa [add_neg_cancel_right, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero s α.ne_zero)] at h'

omit [DecidableEq F] in
private theorem evalAddFinset_mulAddChar_cyclotomicClass_shift (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1) (b : E) (j : ℕ) (s : ℤ) :
    let N := (Fintype.card F - 1) / (Fintype.card K - 1)
    evalAddFinset (mulAddChar E b) (cyclotomicClass α N ((j : ℤ) + s)) =
      evalAddFinset (mulAddChar E (b * (α : E) ^ s)) (cyclotomicClass α N j) := by
  obtain ⟨_, _, _, _, _, hN_pos, _, hN_dvd_E, _⟩ := cyclotomic_period_props K F E hEF
  dsimp only; let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  have hbij : cyclotomicClass α N ((j : ℤ) + s) =
      (cyclotomicClass α N j).image fun z : E ↦ (α : E) ^ s * z := by
    ext y; rw [Finset.mem_image]; exact ⟨fun hy ↦ ⟨((α : E) ^ s)⁻¹ * y,
        (mul_zpow_mem_cyclotomicClass_iff hα hN_pos hN_dvd_E j s _).mp
          (by rwa [mul_inv_cancel_left₀ (zpow_ne_zero s α.ne_zero)]),
        mul_inv_cancel_left₀ (zpow_ne_zero s α.ne_zero) y⟩,
      fun ⟨z, hz, h⟩ ↦ h ▸ (mul_zpow_mem_cyclotomicClass_iff hα hN_pos hN_dvd_E j s z).mpr hz⟩
  rw [hbij, evalAddFinset_def, Finset.sum_image (fun _ _ _ _ h ↦
    mul_left_cancel₀ (zpow_ne_zero s α.ne_zero) h), evalAddFinset_def]
  exact Finset.sum_congr rfl fun z _ ↦ by simp only [mulAddChar_apply, mul_assoc]

private theorem card_div_sub_one_cast_C {n q r : ℕ} (hq : 1 < q)
    (hn : n = (q ^ r - 1) / (q - 1)) : (n : ℂ) * ((q : ℂ) - 1) = (q : ℂ) ^ r - 1 := by
  have h1 : (((n * (q - 1) : ℕ) : ℤ) : ℂ) = (((q ^ r - 1 : ℕ) : ℤ) : ℂ) := by exact_mod_cast
    (hn ▸ Nat.div_mul_cancel (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 r))
  push_cast [Nat.one_le_pow r q (by omega), (by omega : 1 ≤ q)] at h1; exact h1

omit [DecidableEq F] in
private theorem mem_ellipticZeroIndexSet_dc [DecidableEq K] (ω : Fˣ) (i : ℕ) :
    i ∈ ellipticZeroIndexSet K F ω ↔
      i < (Fintype.card F - 1) / (Fintype.card K - 1) ∧ Algebra.trace K F ((ω : F) ^ i) = 0 :=
  Finset.mem_filter.trans (and_congr_left' Finset.mem_range)

omit [DecidableEq F] [Algebra F E] in
private theorem ellipticCyclotomicUnion_eq_biUnion_dc [DecidableEq K] (α : Eˣ) (ω : Fˣ) :
    ellipticCyclotomicUnion K F E α ω = (ellipticZeroIndexSet K F ω).biUnion fun i ↦
      cyclotomicClass α ((Fintype.card F - 1) / (Fintype.card K - 1)) i := rfl

/-- **Theorem 3.2, Case (iii)** (`a ≠ 0, b ≠ 0`): for `1 ≤ dim_K R`,
`(ψ_a × φ_b)(𝓓)` equals either `-q ^ (m + r) + q ^ m - q ^ r` or `q ^ m - q ^ r`. -/
theorem evalAddFinset_prodMulAddChar_dennistonCyclotomicSet_ne_zero [Algebra K E]
    [IsScalarTower K F E] (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (hr1 : 1 ≤ Module.finrank K R) {a : F} (ha : a ≠ 0) {b : E} (hb : b ≠ 0) :
    let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
    evalAddFinset (prodMulAddChar F E a b) (dennistonCyclotomicSet K F E α ω R) =
      ((-(q : ℤ) ^ (m + r) + (q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ) ∨
    evalAddFinset (prodMulAddChar F E a b) (dennistonCyclotomicSet K F E α ω R) =
      (((q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ) := by
  classical
  have hω_ord := orderOf_omega hEF hα hω
  obtain ⟨hq, _, _, _, _, hN_pos, _, hN_dvd_E, _⟩ := cyclotomic_period_props K F E hEF
  dsimp only; let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  obtain ⟨c, _, rfl⟩ := exists_omega_pow_lt hω_ord ha
  obtain ⟨u₀, _, rfl⟩ := exists_omega_pow_lt hα hb
  obtain ⟨c₀, hc₀⟩ := omega_pow_period_mem_subfield K F hω_ord
  let f : ℕ → ℂ := fun i ↦ ∑ t ∈ subspaceCyclotomicIndexSet K F ω R,
    evalAddFinset (mulAddChar E ((α : E) ^ u₀)) (cyclotomicClass α N ((i : ℤ) + t))
  have hf_sum : (∑ i ∈ range N, f i) = -(((subspaceCyclotomicIndexSet K F ω R).card : ℕ) : ℂ) := by
    dsimp [f]; rw [sum_comm, sum_congr rfl fun t _ ↦ by
      rw [sum_range_evalAddFinset_cyclotomicClass hα hN_pos hN_dvd_E _ t, sum_mulAddChar_erase_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (pow_ne_zero u₀ α.ne_zero))],
      sum_const, nsmul_eq_mul, mul_neg_one]
  have htr_iff : ∀ i : ℕ, Algebra.trace K F ((ω : F) ^ c * (ω : F) ^ i) = 0 ↔
      (c + i) % N ∈ ellipticZeroIndexSet K F ω := fun i ↦ by
    conv_lhs => rw [← pow_add, ← Nat.mod_add_div (c + i) N]
    rw [pow_add, pow_mul, ← hc₀, ← map_pow, mul_comm ((ω : F) ^ ((c + i) % N)),
      ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_eq_zero,
      or_iff_right (pow_ne_zero _ c₀.ne_zero), mem_ellipticZeroIndexSet_dc]
    exact ⟨fun h ↦ ⟨Nat.mod_lt _ hN_pos, h⟩, fun h ↦ h.2⟩
  have houter : (∑ i ∈ range N,
      evalAddFinset (mulAddChar F ((ω : F) ^ c)) (cyclotomicClass ω N i) * f i) =
      (q : ℂ) * (∑ j ∈ ellipticZeroIndexSet K F ω, f (((j : ℤ) - (c : ℤ)).natMod N)) -
        (∑ i ∈ range N, f i) := by
    have hterm : ∀ i ∈ range N,
        evalAddFinset (mulAddChar F ((ω : F) ^ c)) (cyclotomicClass ω N i) * f i =
          (if ((i : ℤ) + (c : ℤ)).natMod N ∈ ellipticZeroIndexSet K F ω then
            (q : ℂ) * f ((((((i : ℤ) + (c : ℤ)).natMod N : ℕ) : ℤ) - (c : ℤ)).natMod N)
          else 0) - f i := fun i hi ↦ by
      have hi_lt := mem_range.mp hi
      have hmod_ic : ((i : ℤ) + (c : ℤ)).natMod N = (c + i) % N := by
        rw [show (i : ℤ) + (c : ℤ) = ((c + i : ℕ) : ℤ) by push_cast; ring, natCast_natMod_dc]
      have hback : (((((i : ℤ) + (c : ℤ)).natMod N : ℕ) : ℤ) - (c : ℤ)).natMod N = i := by
        rw [hmod_ic, Int.natCast_emod]; dsimp [Int.natMod]
        rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
          show ((c : ℤ) + (i : ℤ)) - (c : ℤ) = (i : ℤ) by ring,
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi_lt), Int.toNat_natCast]
      rw [evalAddFinset_mulAddChar_cyclotomicClass_omega K F hω_ord _ i, htr_iff i, ← hmod_ic,
        hback]; split_ifs <;> ring
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_range_natMod_shift hN_pos (c : ℤ)
        (fun j ↦ if j ∈ ellipticZeroIndexSet K F ω then
          (q : ℂ) * f (((j : ℤ) - (c : ℤ)).natMod N) else 0), ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr fun j hj ↦ mem_range.mpr ((mem_ellipticZeroIndexSet_dc K F ω j).mp hj).1,
      ← mul_sum]
  have hshift_f : ∀ j ∈ ellipticZeroIndexSet K F ω,
      f (((j : ℤ) - (c : ℤ)).natMod N) = ∑ t ∈ subspaceCyclotomicIndexSet K F ω R,
        evalAddFinset (mulAddChar E ((α : E) ^ ((t : ℤ) + ((u₀ : ℤ) - (c : ℤ)))))
          (cyclotomicClass α N j) := fun j _ ↦ by
    dsimp [f]; refine sum_congr rfl fun t _ ↦ ?_
    rw [cyclotomicClass_eq_of_emod_eq α (b := (j : ℤ) + ((t : ℤ) - (c : ℤ))) (by
        rw [Int.add_emod, natCast_natMod_int ((j : ℤ) - (c : ℤ)) hN_pos, Int.emod_emod,
          ← Int.add_emod]; congr 1; ring),
      evalAddFinset_mulAddChar_cyclotomicClass_shift K F E hEF hα, ← zpow_natCast,
      ← zpow_add₀ α.ne_zero]; congr 1; congr 1; congr 1; ring
  have hdisj_I : Set.PairwiseDisjoint (↑(ellipticZeroIndexSet K F ω) : Set ℕ)
      (fun j : ℕ ↦ cyclotomicClass α N j) := fun j₁ hj₁ j₂ hj₂ hne ↦ by
    rw [mem_coe, mem_ellipticZeroIndexSet_dc] at hj₁ hj₂
    exact disjoint_cyclotomicClass hα hN_pos hN_dvd_E (by
      rw [natCast_natMod_dc, natCast_natMod_dc, Nat.mod_eq_of_lt hj₁.1, Nat.mod_eq_of_lt hj₂.1]
      exact hne)
  have hswap_ell : (∑ j ∈ ellipticZeroIndexSet K F ω, f (((j : ℤ) - (c : ℤ)).natMod N)) =
      ∑ t ∈ subspaceCyclotomicIndexSet K F ω R,
        evalAddFinset (mulAddChar E ((α : E) ^ ((t : ℤ) + ((u₀ : ℤ) - (c : ℤ)))))
          (ellipticCyclotomicUnion K F E α ω) := by
    rw [sum_congr rfl hshift_f, sum_comm]; exact sum_congr rfl fun t _ ↦ by
      rw [ellipticCyclotomicUnion_eq_biUnion_dc, evalAddFinset_def, sum_biUnion hdisj_I]; rfl
  let T := subspaceCyclotomicIndexSet K F ω R; let u : ℤ := (u₀ : ℤ) - (c : ℤ)
  let Thit := T.filter fun t : ℕ ↦ (α : E) ^ ((t : ℤ) + u) ∈ ellipticCyclotomicUnion K F E α ω
  let Tmiss := T.filter fun t : ℕ ↦ (α : E) ^ ((t : ℤ) + u) ∉ ellipticCyclotomicUnion K F E α ω
  have hT_split : (∑ t ∈ T, evalAddFinset (mulAddChar E ((α : E) ^ ((t : ℤ) + u)))
        (ellipticCyclotomicUnion K F E α ω)) =
      (Thit.card : ℂ) * (((q : ℤ) ^ (m - 1) - 1 - (q : ℤ) ^ m : ℤ) : ℂ) +
        (Tmiss.card : ℂ) * (((q : ℤ) ^ (m - 1) - 1 : ℤ) : ℂ) := by
    simp_rw [evalAddFinset_def, sum_mulAddChar_ellipticCyclotomicUnion K F E hEF hα hω
      (zpow_ne_zero _ α.ne_zero), sum_ite, Finset.sum_const, nsmul_eq_mul]; rfl
  have hT_card_sum : (Thit.card : ℂ) + (Tmiss.card : ℂ) = (T.card : ℂ) := by
    exact_mod_cast card_filter_add_card_filter_not _
  have hq1 : (q : ℂ) - 1 ≠ 0 := fun h0 ↦ by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hqm_rel : (q : ℂ) * (q : ℂ) ^ (m - 1) = (q : ℂ) ^ m := by
    dsimp only [m]; rw [← pow_succ', Nat.sub_add_cancel Module.finrank_pos]
  have hqr_rel : (q : ℂ) * (q : ℂ) ^ (r - 1) = (q : ℂ) ^ r := by
    dsimp only [r]; rw [← pow_succ', Nat.sub_add_cancel hr1]
  have hT_mul_C := card_div_sub_one_cast_C hq (card_subspaceCyclotomicIndexSet K F hω_ord R)
  rw [evalAddFinset_prodMulAddChar_dennistonCyclotomicSet K F E hEF hα hω R,
    houter, hswap_ell, hT_split, hf_sum, sum_mulAddChar_erase_zero,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (pow_ne_zero c ω.ne_zero))]
  rcases card_inter_subspaceShift_ellipticCyclotomicUnion K F E hEF hα hω R u with hhit1 | hhit2
  · left; have hThit_C := card_div_sub_one_cast_C hq hhit1
    have hTmiss0 : (Tmiss.card : ℂ) = 0 := mul_right_cancel₀ hq1
      (by linear_combination ((q : ℂ) - 1) * hT_card_sum - hThit_C + hT_mul_C)
    have hTh_eq : (Thit.card : ℂ) = (T.card : ℂ) := by linear_combination hT_card_sum - hTmiss0
    rw [hTh_eq, hTmiss0]; apply mul_right_cancel₀ hq1; push_cast; rw [pow_add]
    linear_combination ((q : ℂ) * ((q : ℂ) ^ (m - 1) - 1 - (q : ℂ) ^ m) + 1) * hT_mul_C +
      ((q : ℂ) ^ r - 1) * hqm_rel
  · right; have hThit_C := card_div_sub_one_cast_C hq hhit2
    have hTmiss_C : (Tmiss.card : ℂ) * ((q : ℂ) - 1) = (q : ℂ) ^ r - (q : ℂ) ^ (r - 1) := by
      linear_combination ((q : ℂ) - 1) * hT_card_sum + hT_mul_C - hThit_C
    apply mul_right_cancel₀ hq1; push_cast
    linear_combination (q : ℂ) * ((q : ℂ) ^ (m - 1) - 1 - (q : ℂ) ^ m) * hThit_C +
      (q : ℂ) * ((q : ℂ) ^ (m - 1) - 1) * hTmiss_C +
      hT_mul_C + ((q : ℂ) ^ r - 1) * hqm_rel - (q : ℂ) ^ m * hqr_rel

/-- Combined nonprincipal character evaluation on `dennistonCyclotomicSet K F E α ω R`. -/
theorem evalAddFinset_nonprincipal_dennistonCyclotomicSet [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (hr1 : 1 ≤ Module.finrank K R) {ψ : AddChar (F × E) ℂ} (hψ : ψ ≠ 1) :
    let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
    evalAddFinset ψ (dennistonCyclotomicSet K F E α ω R) = (((q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ) ∨
    evalAddFinset ψ (dennistonCyclotomicSet K F E α ω R) =
      ((-(q : ℤ) ^ (m + r) + (q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ) := by
  classical
  obtain ⟨a, b, rfl⟩ := exists_prodMulAddChar_eq F E ψ
  have hab : ¬ (a = 0 ∧ b = 0) := by rwa [← prodMulAddChar_eq_one_iff]
  by_cases ha : a = 0
  · subst ha; exact Or.inl (evalAddFinset_prodMulAddChar_dennistonCyclotomicSet_zero_left
      K F E hEF hα hω R fun hb0 ↦ hab ⟨rfl, hb0⟩)
  · by_cases hb : b = 0
    · subst hb; exact Or.inr
        (evalAddFinset_prodMulAddChar_dennistonCyclotomicSet_zero_right K F E hEF hα hω R ha)
    · exact (evalAddFinset_prodMulAddChar_dennistonCyclotomicSet_ne_zero
        K F E hEF hα hω R hr1 ha hb).symm

private theorem denniston_param_z_rels {q m r : ℕ} (hq : 2 ≤ q) (hr1 : 1 ≤ r) (hrm : r < m) :
    ((q ^ m - q ^ r + (q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 2) : ℕ) : ℤ) -
      ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1) : ℕ) =
      ((q : ℤ) ^ m - (q : ℤ) ^ r) + (-(q : ℤ) ^ (m + r) + (q : ℤ) ^ m - (q : ℤ) ^ r) ∧
    ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ m - 1) : ℕ) -
      ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1) : ℕ) =
      -(((q : ℤ) ^ m - (q : ℤ) ^ r) * (-(q : ℤ) ^ (m + r) + (q : ℤ) ^ m - (q : ℤ) ^ r)) ∧
    (((q ^ m - q ^ r + (q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 2) : ℕ) : ℤ) -
        ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1) : ℕ)) ^ 2 +
      4 * (((q ^ (m + r) - q ^ m + q ^ r) * (q ^ m - 1) : ℕ) -
        ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1) : ℕ)) = ((q : ℤ) ^ (m + r)) ^ 2 := by
  have hqm := Nat.one_le_pow m q (by omega)
  have hqr : 2 ≤ q ^ r := (pow_one q).symm ▸ Nat.pow_le_pow_right (by omega) hr1 |>.trans' hq
  have hqr1 : 1 ≤ q ^ r := by omega
  have hqmr : q ^ m ≤ q ^ (m + r) := by rw [pow_add]; exact Nat.le_mul_of_pos_right _ hqr1
  have hqr_le_qm : q ^ r ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> (zify [hqm, hqr1, hqr, hqmr, hqr_le_qm]; rw [pow_add]; ring)

/-- **Main Theorem 3.2 (`\label{MT}`, PDS property)**: for `m = [F : K] ≥ 2` and `1 ≤ r < m`,
`dennistonCyclotomicSet K F E α ω R` is a partial difference set with Denniston parameters in
`(F × E, +)`. -/
theorem isPartialDifferenceSet_dennistonCyclotomicSet [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (_hm : 2 ≤ Module.finrank K F)
    (hr1 : 1 ≤ Module.finrank K R) (hrm : Module.finrank K R < Module.finrank K F) :
    let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
    (dennistonCyclotomicSet K F E α ω R).IsPartialDifferenceSet
      (q ^ (3 * m)) ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ m - 1))
      (q ^ m - q ^ r + (q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 2))
      ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1)) := by
  classical
  let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
  have hv : Fintype.card (F × E) = q ^ (3 * m) := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := E),
      Module.natCard_eq_pow_finrank (K := F) (V := E), hEF, ← Nat.card_eq_fintype_card (α := F),
      Module.natCard_eq_pow_finrank (K := K) (V := F), Nat.card_eq_fintype_card (α := K),
      ← pow_mul, ← pow_add]; congr 1; ring
  obtain ⟨hc1, hc2, _⟩ := denniston_param_z_rels (Fintype.one_lt_card (α := K)) hr1 hrm
  refine isPartialDifferenceSet_of_nonprincipal_addChar_quad hv
    (card_dennistonCyclotomicSet K F E hEF hα hω R)
    (zero_notMem_dennistonCyclotomicSet K F E α ω R)
    (isNegClosed_dennistonCyclotomicSet K F E hEF hα hω R) fun ψ hψ ↦ ?_
  rw [show (((q ^ m - q ^ r + (q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 2) : ℕ) : ℂ) -
        ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1) : ℕ)) =
      (((q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ) +
        ((-(q : ℤ) ^ (m + r) + (q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ) by exact_mod_cast hc1,
    show (((q ^ (m + r) - q ^ m + q ^ r) * (q ^ m - 1) : ℕ) : ℂ) -
        ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1) : ℕ) =
      -((((q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ) *
        ((-(q : ℤ) ^ (m + r) + (q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ)) by exact_mod_cast hc2]
  rcases evalAddFinset_nonprincipal_dennistonCyclotomicSet K F E hEF hα hω R hr1 hψ with h1 | h2
  · linear_combination (evalAddFinset ψ (dennistonCyclotomicSet K F E α ω R) -
      ((-(q : ℤ) ^ (m + r) + (q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ)) * h1
  · linear_combination (evalAddFinset ψ (dennistonCyclotomicSet K F E α ω R) -
      (((q : ℤ) ^ m - (q : ℤ) ^ r : ℤ) : ℂ)) * h2

/-- **Main Theorem 3.2 (`\label{MT}`, regularity)**: `dennistonCyclotomicSet K F E α ω R` is a
regular partial difference set with Denniston parameters in `(F × E, +)`. -/
theorem isRegularPDS_dennistonCyclotomicSet [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (hm : 2 ≤ Module.finrank K F)
    (hr1 : 1 ≤ Module.finrank K R) (hrm : Module.finrank K R < Module.finrank K F) :
    let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
    (dennistonCyclotomicSet K F E α ω R).IsRegularPDS
      (q ^ (3 * m)) ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ m - 1))
      (q ^ m - q ^ r + (q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 2))
      ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1)) :=
  ⟨isPartialDifferenceSet_dennistonCyclotomicSet K F E hEF hα hω R hm hr1 hrm,
    zero_notMem_dennistonCyclotomicSet K F E α ω R,
    isNegClosed_dennistonCyclotomicSet K F E hEF hα hω R⟩

/-- **Main Theorem 3.2 (`\label{MT}`, Type II discriminant)**: `dennistonCyclotomicSet K F E α ω R`
is a Type II partial difference set (discriminant `q^{2(m+r)}`) in `(F × E, +)`. -/
theorem isTypeIIPDS_dennistonCyclotomicSet [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (hm : 2 ≤ Module.finrank K F)
    (hr1 : 1 ≤ Module.finrank K R) (hrm : Module.finrank K R < Module.finrank K F) :
    let q := Fintype.card K; let m := Module.finrank K F; let r := Module.finrank K R
    (dennistonCyclotomicSet K F E α ω R).IsTypeIIPDS
      (q ^ (3 * m)) ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ m - 1))
      (q ^ m - q ^ r + (q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 2))
      ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1)) :=
  ⟨isRegularPDS_dennistonCyclotomicSet K F E hEF hα hω R hm hr1 hrm,
    ⟨_, (sq ((Fintype.card K : ℤ) ^ (Module.finrank K F + Module.finrank K R))).symm ▸
      (denniston_param_z_rels (Fintype.one_lt_card (α := K)) hr1 hrm).2.2⟩⟩

end CharacterSumsAndTheorem32

/-! ### 5. Remark After Theorem 3.2: Subfield Invariance and Non-Conicality -/

section RemarkSubfieldInvariance

variable (K F E : Type*) [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  [Field E] [Fintype E] [DecidableEq E] [Algebra K F] [Algebra F E]

/-- **Remark after Theorem 3.2 (`Kˣ`-invariance)**: `dennistonCyclotomicSet K F E α ω R` is
invariant under scalar multiplication by `Kˣ` (`(c, c) • 𝓓 = 𝓓`). -/
theorem smul_dennistonCyclotomicSet_of_mem_subfield [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (c : Kˣ) :
    (dennistonCyclotomicSet K F E α ω R).image (fun p : F × E ↦ ((c : K) • p.1, (c : K) • p.2)) =
      dennistonCyclotomicSet K F E α ω R := by
  classical
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  have hc_mem : algebraMap K F (c : K) ∈ cyclotomicClass ω N 0 := by
    rw [cyclotomicClass_omega_eq_image_subfield K F (orderOf_omega hEF hα hω)]
    exact mem_image.mpr ⟨(c : K), mem_erase.mpr ⟨c.ne_zero, mem_univ _⟩, by simp⟩
  obtain ⟨l₀, _, hl₀_eq⟩ := mem_cyclotomicClass.mp hc_mem
  have hl₀_eq0 : algebraMap K F (c : K) = (ω : F) ^ (N * l₀) := by simpa [Int.natMod] using hl₀_eq
  have hc_E : algebraMap F E (algebraMap K F (c : K)) =
      (α : E) ^ (N * ((Fintype.card F + 1) * l₀)) := by
    rw [hl₀_eq0, map_pow, hω, ← pow_mul]; congr 1; ring
  apply eq_of_subset_of_card_le
  · intro q hq; rcases mem_image.mp hq with ⟨p, hp, rfl⟩
    dsimp only [N] at hl₀_eq0 hc_E
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply K F E, hc_E, hl₀_eq0]
    exact smul_mem_dennistonCyclotomicSet_of_omega_pow K F E hEF hα hω R l₀ hp
  · rw [card_image_of_injective]; intro p₁ p₂ heq; injection heq with h1 h2
    exact Prod.ext (smul_right_injective F c.ne_zero h1) (smul_right_injective E c.ne_zero h2)

private theorem image_omega_pow_dennistonCyclotomicSet (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (k : ℕ) :
    let N := (Fintype.card F - 1) / (Fintype.card K - 1)
    (dennistonCyclotomicSet K F E α ω R).image
        (fun p : F × E ↦ ((ω : F) ^ k * p.1, algebraMap F E ((ω : F) ^ k) * p.2)) =
      ((range N).biUnion fun i ↦ cyclotomicClass ω N i ×ˢ
        (subspaceCyclotomicIndexSet K F ω R).biUnion fun t ↦
          cyclotomicClass α N ((i : ℤ) + (t : ℤ) + (k : ℤ))) ∪
        ((univ.erase (0 : F)) ×ˢ {(0 : E)}) := by
  classical
  have hω_ord := orderOf_omega hEF hα hω
  obtain ⟨_, _, _, _, hN_mul, hN_pos, hN_dvd_F, hN_dvd_E, _⟩ := cyclotomic_period_props K F E hEF
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  have hmul_F : ∀ (i : ℤ) (x : F),
      (ω : F) ^ k * x ∈ cyclotomicClass ω N (i + k) ↔ x ∈ cyclotomicClass ω N i := fun i x ↦ by
    simpa [zpow_natCast] using mul_zpow_mem_cyclotomicClass_iff hω_ord hN_pos hN_dvd_F i k x
  have hmul_E : ∀ (s : ℤ) (y : E),
      algebraMap F E ((ω : F) ^ k) * y ∈ cyclotomicClass α N (s + 2 * (k : ℤ)) ↔
        y ∈ cyclotomicClass α N s := fun s y ↦ by
    have h1 : ((Fintype.card F + 1 : ℕ) : ℤ) = ((2 + N * (Fintype.card K - 1) : ℕ) : ℤ) := by
      dsimp only [N]; exact_mod_cast (by omega : Fintype.card F + 1 =
        2 + ((Fintype.card F - 1) / (Fintype.card K - 1)) * (Fintype.card K - 1))
    push_cast [(by omega : 1 ≤ Fintype.card K)] at h1
    have hωk_E : algebraMap F E ((ω : F) ^ k) =
        (α : E) ^ ((2 : ℤ) * (k : ℤ) + (N : ℤ) * ((Fintype.card K - 1) * (k : ℤ))) := by
      rw [map_pow, hω, ← pow_mul, ← zpow_natCast]; congr 1; push_cast; rw [h1]; ring
    rw [cyclotomicClass_eq_of_emod_eq α
        (b := s + ((2 : ℤ) * (k : ℤ) + (N : ℤ) * ((Fintype.card K - 1) * (k : ℤ))))
        (by rw [show s + ((2 : ℤ) * (k : ℤ) + (N : ℤ) * ((Fintype.card K - 1) * (k : ℤ))) =
              (s + 2 * (k : ℤ)) + (N : ℤ) * ((Fintype.card K - 1) * (k : ℤ)) by ring,
            Int.add_mul_emod_self_left]), hωk_E]
    exact mul_zpow_mem_cyclotomicClass_iff hα hN_pos hN_dvd_E s _ y
  have hωk_E0 : algebraMap F E ((ω : F) ^ k) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F E).injective).mpr (pow_ne_zero k ω.ne_zero)
  ext ⟨x, y⟩; simp only [mem_image, dennistonCyclotomicSet, mem_union, mem_biUnion, mem_product,
    mem_range, mem_erase, mem_singleton]; constructor
  · rintro ⟨⟨x₀, y₀⟩, (⟨i, _, hx₀, t, ht, hy₀⟩ | ⟨hx₀, rfl⟩), heq⟩
    · injection heq with hx hy; left; refine ⟨(i + k) % N, Nat.mod_lt _ hN_pos, ?_, t, ht, ?_⟩
      · rw [cyclotomicClass_eq_of_emod_eq ω (b := (i : ℤ) + (k : ℤ)) (by
          rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl), ← hx]; exact (hmul_F i x₀).mpr hx₀
      · rw [cyclotomicClass_eq_of_emod_eq α (b := (i : ℤ) + (t : ℤ) + 2 * (k : ℤ)) (by
          rw [Int.add_emod _ (k : ℤ), Int.add_emod _ (t : ℤ), Int.natCast_emod, Int.emod_emod,
            ← Int.add_emod _ (t : ℤ), ← Int.add_emod _ (k : ℤ)]; push_cast; congr 1; ring),
          ← hy]; exact (hmul_E ((i : ℤ) + (t : ℤ)) y₀).mpr hy₀
    · injection heq with hx hy; right
      exact ⟨⟨hx ▸ mul_ne_zero (pow_ne_zero k ω.ne_zero) hx₀.1, mem_univ _⟩, by simp [← hy]⟩
  · rintro (⟨i', hi'N, hx, t, ht, hy⟩ | ⟨hx0, rfl⟩)
    · let i : ℕ := ((i' : ℤ) - (k : ℤ)).natMod N
      have hmod_i : ((i : ℤ) + (k : ℤ)) % (N : ℤ) = (i' : ℤ) := by
        rw [Int.add_emod, natCast_natMod_int ((i' : ℤ) - (k : ℤ)) hN_pos, Int.emod_emod,
          ← Int.add_emod, sub_add_cancel, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi'N)]
      refine ⟨(((ω : F) ^ k)⁻¹ * x, (algebraMap F E ((ω : F) ^ k))⁻¹ * y),
        Or.inl ⟨i, Int.natMod_lt hN_pos.ne', (hmul_F i _).mp (by
          rw [mul_inv_cancel_left₀ (pow_ne_zero k ω.ne_zero), cyclotomicClass_eq_of_emod_eq ω
            (hmod_i.trans (Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi'N)).symm)]; exact hx),
          t, ht, (hmul_E ((i : ℤ) + (t : ℤ)) _).mp (by
            rw [mul_inv_cancel_left₀ hωk_E0, cyclotomicClass_eq_of_emod_eq α
              (b := (i' : ℤ) + (t : ℤ) + (k : ℤ)) (by
                rw [show (i : ℤ) + (t : ℤ) + 2 * (k : ℤ) = ((i : ℤ) + (k : ℤ)) + ((t : ℤ) + (k : ℤ))
                  by ring, Int.add_emod _ ((t : ℤ) + (k : ℤ)), hmod_i, Int.add_emod (i' : ℤ),
                  Int.emod_emod, ← Int.add_emod, add_assoc])]; exact hy)⟩,
        Prod.ext (mul_inv_cancel_left₀ (pow_ne_zero k ω.ne_zero) x)
          (mul_inv_cancel_left₀ hωk_E0 y)⟩
    · exact ⟨(((ω : F) ^ k)⁻¹ * x, 0),
        Or.inr ⟨⟨mul_ne_zero (inv_ne_zero (pow_ne_zero k ω.ne_zero)) hx0.1, mem_univ _⟩, rfl⟩,
        Prod.ext (mul_inv_cancel_left₀ (pow_ne_zero k ω.ne_zero) x) (mul_zero _)⟩

/-- Exact criterion for `ω ^ k • 𝓓 = 𝓓` (lines 490–499 of `main.tex`): multiplication by
`ω ^ k` preserves `dennistonCyclotomicSet K F E α ω R` if and only if `ω ^ k` stabilizes `R`. -/
theorem omega_pow_smul_dennistonCyclotomicSet_eq_iff (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (k : ℕ) :
    (dennistonCyclotomicSet K F E α ω R).image
        (fun p : F × E ↦ ((ω : F) ^ k * p.1, algebraMap F E ((ω : F) ^ k) * p.2)) =
      dennistonCyclotomicSet K F E α ω R ↔ ∀ x ∈ R, (ω : F) ^ k * x ∈ R := by
  classical
  have hω_ord := orderOf_omega hEF hα hω
  obtain ⟨_, _, _, _, hN_mul, hN_pos, hN_dvd_F, hN_dvd_E, hdiv_E⟩ :=
    cyclotomic_period_props K F E hEF; let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  have hdiv_F : (Fintype.card F - 1) / N = Fintype.card K - 1 := by
    rw [← hN_mul, Nat.mul_div_cancel_left _ hN_pos]
  obtain ⟨c₀, hc₀⟩ := omega_pow_period_mem_subfield K F hω_ord
  have hstab_iff : (∀ x ∈ R, (ω : F) ^ k * x ∈ R) ↔ ∀ t ∈ subspaceCyclotomicIndexSet K F ω R,
        (t + k) % N ∈ subspaceCyclotomicIndexSet K F ω R := by
    refine ⟨fun hstab t ht ↦ (mem_subspaceCyclotomicIndexSet K F).mpr ⟨Nat.mod_lt _ hN_pos, ?_⟩,
      fun hT_stab x hx ↦ ?_⟩
    · have hmulR := hstab _ ((mem_subspaceCyclotomicIndexSet K F).mp ht).2
      rw [← pow_add, add_comm k t, ← Nat.mod_add_div (t + k) N, pow_add, pow_mul, ← hc₀,
        ← map_pow, mul_comm, ← Algebra.smul_def] at hmulR
      simpa only [inv_smul_smul₀ (pow_ne_zero _ c₀.ne_zero)] using
        R.smul_mem ((c₀ : K) ^ ((t + k) / N))⁻¹ hmulR
    · by_cases hx0 : x = 0; · subst hx0; simp
      · obtain ⟨t, ht, l, _, rfl⟩ :=
          (mem_subspace_and_ne_zero_iff_exists_pow K F hω_ord R x).mp ⟨hx, hx0⟩
        have hexp : k + (t + l * N) = (t + k) % N + N * ((t + k) / N + l) := by
          linarith [(Nat.mod_add_div (t + k) N).symm, Nat.mul_add N ((t + k) / N) l,
            Nat.mul_comm l N]
        rw [← pow_add, hexp, pow_add, pow_mul, ← hc₀, ← map_pow, mul_comm, ← Algebra.smul_def]
        exact R.smul_mem _ ((mem_subspaceCyclotomicIndexSet K F).mp (hT_stab t ht)).2
  rw [image_omega_pow_dennistonCyclotomicSet K F E hEF hα hω R k, hstab_iff]; constructor
  · intro heq t ht
    have h1_mem : (1 : F) ∈ cyclotomicClass ω N 0 :=
      mem_cyclotomicClass.mpr ⟨0, by rw [hdiv_F]; omega, by simp [Int.natMod]⟩
    have h1E_mem : (1 : E) ∈ cyclotomicClass α N 0 := mem_cyclotomicClass.mpr ⟨0, by
      rw [hdiv_E]; exact Nat.mul_pos (Nat.succ_pos _)
        (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K))), by simp [Int.natMod]⟩
    have hp_lhs : ((1 : F), (α : E) ^ ((t : ℤ) + (k : ℤ))) ∈
        ((range N).biUnion fun i ↦ cyclotomicClass ω N i ×ˢ
          (subspaceCyclotomicIndexSet K F ω R).biUnion fun s ↦
            cyclotomicClass α N ((i : ℤ) + (s : ℤ) + (k : ℤ))) ∪
          ((univ.erase (0 : F)) ×ˢ {(0 : E)}) :=
      mem_union_left _ (mem_biUnion.mpr ⟨0, mem_range.mpr hN_pos, mem_product.mpr ⟨h1_mem,
        mem_biUnion.mpr ⟨t, ht, by simpa [add_assoc] using (mul_zpow_mem_cyclotomicClass_iff
          hα hN_pos hN_dvd_E 0 ((t : ℤ) + (k : ℤ)) 1).mpr h1E_mem⟩⟩⟩)
    rw [heq] at hp_lhs; simp only [dennistonCyclotomicSet, mem_union, mem_biUnion, mem_product,
      mem_range, mem_singleton] at hp_lhs
    rcases hp_lhs with ⟨i, hiN, h1_ci, t', ht', hy_ct'⟩ | ⟨_, hy0⟩
    · have hi0 : i = 0 := by
        by_contra hne; refine disjoint_left.mp (disjoint_cyclotomicClass hω_ord hN_pos hN_dvd_F
          (i₁ := i) (i₂ := 0) ?_) h1_ci h1_mem
        rw [natCast_natMod_dc, Nat.mod_eq_of_lt hiN]; dsimp [Int.natMod]; exact_mod_cast hne
      subst hi0; simp only [Nat.cast_zero, zero_add] at hy_ct'
      obtain ⟨j, _, hj_eq⟩ := mem_cyclotomicClass.mp
        ((mul_zpow_mem_cyclotomicClass_iff hα hN_pos hN_dvd_E
          ((t' : ℤ) - ((t : ℤ) + (k : ℤ))) ((t : ℤ) + (k : ℤ)) 1).mp
            (by simpa [sub_add_cancel] using hy_ct'))
      have hdvdE0 : Fintype.card E - 1 ∣ ((t' : ℤ) - ((t : ℤ) + (k : ℤ))).natMod N + N * j :=
        hα ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa [N] using hj_eq.symm))
      have hdvdN : (N : ℤ) ∣ (((t' : ℤ) - ((t : ℤ) + (k : ℤ))).natMod N : ℤ) := by
        have h1 := dvd_trans (Int.ofNat_dvd.mpr hN_dvd_E) (Int.ofNat_dvd.mpr hdvdE0)
        rwa [Nat.cast_add, Nat.cast_mul, dvd_add_left (dvd_mul_right _ _)] at h1
      have hmod0 : ((t' : ℤ) - ((t : ℤ) + (k : ℤ))) % (N : ℤ) = 0 := by
        rw [← natCast_natMod_int _ hN_pos, ← Int.emod_eq_of_lt (Nat.cast_nonneg _)
          (Int.ofNat_lt.mpr (Int.natMod_lt hN_pos.ne'))]; exact Int.emod_eq_zero_of_dvd hdvdN
      have h2 : (t + k) % N = t' % N :=
        by exact_mod_cast (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod0).symm
      have ht'N := ((mem_subspaceCyclotomicIndexSet K F).mp ht').1
      rw [mem_subspaceCyclotomicIndexSet, h2, Nat.mod_eq_of_lt ht'N]
      exact ⟨ht'N, ((mem_subspaceCyclotomicIndexSet K F).mp ht').2⟩
    · exact absurd hy0 (zpow_ne_zero _ α.ne_zero)
  · intro hT_stab; dsimp only [dennistonCyclotomicSet]; congr 1
    refine biUnion_congr rfl fun i _ ↦ ?_; congr 1; ext y; simp only [mem_biUnion]
    refine ⟨fun ⟨t, ht, hy⟩ ↦ ⟨(t + k) % N, hT_stab t ht, ?_⟩, fun ⟨t', ht', hy⟩ ↦ ?_⟩
    · rwa [cyclotomicClass_eq_of_emod_eq α (b := (i : ℤ) + (t : ℤ) + (k : ℤ)) (by
        rw [Int.add_emod (i : ℤ), Int.natCast_emod, Int.emod_emod, ← Int.add_emod]
        push_cast; congr 1; ring)]
    · have heq_img : (subspaceCyclotomicIndexSet K F ω R).image (fun s : ℕ ↦ (s + k) % N) =
          subspaceCyclotomicIndexSet K F ω R := eq_of_subset_of_card_le
        (fun x hx ↦ by rcases mem_image.mp hx with ⟨s, hs, rfl⟩; exact hT_stab s hs)
        (card_image_of_injOn fun s₁ hs₁ s₂ hs₂ heq ↦
          (int_add_emod_eq_iff (k : ℤ) ((mem_subspaceCyclotomicIndexSet K F).mp hs₁).1
            ((mem_subspaceCyclotomicIndexSet K F).mp hs₂).1).mp (by
            exact_mod_cast (by simpa only [Nat.add_comm] using congrArg Nat.cast heq :
              (((k + s₁) % N : ℕ) : ℤ) = (((k + s₂) % N : ℕ) : ℤ)))).ge
      rw [← heq_img, mem_image] at ht'; rcases ht' with ⟨t, ht, htk⟩; refine ⟨t, ht, ?_⟩
      rw [← htk, Int.natCast_emod, Nat.cast_add] at hy
      rwa [cyclotomicClass_eq_of_emod_eq α (b := (i : ℤ) + (t : ℤ) + (k : ℤ)) (by
        rw [Int.add_emod (i : ℤ), Int.emod_emod, ← Int.add_emod, add_assoc])] at hy

/-- **Sharpness clarification for the Remark after Theorem 3.2**: whenever
`N = (q^m - 1) / (q - 1) ∣ k`, `ω ^ k ∈ Kˣ` stabilizes `R` and therefore `ω ^ k • 𝓓 = 𝓓`. -/
theorem omega_pow_smul_dennistonCyclotomicSet_eq_of_dvd (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) {k : ℕ} (hk : (Fintype.card F - 1) / (Fintype.card K - 1) ∣ k) :
    (dennistonCyclotomicSet K F E α ω R).image
        (fun p : F × E ↦ ((ω : F) ^ k * p.1, algebraMap F E ((ω : F) ^ k) * p.2)) =
      dennistonCyclotomicSet K F E α ω R := by
  rw [omega_pow_smul_dennistonCyclotomicSet_eq_iff K F E hEF hα hω R k]
  obtain ⟨c₀, hc₀⟩ := omega_pow_period_mem_subfield K F (orderOf_omega hEF hα hω)
  rcases hk with ⟨m₀, rfl⟩; intro x hx
  rw [pow_mul, ← hc₀, ← map_pow, ← Algebra.smul_def]; exact R.smul_mem _ hx

/-- **Remark after Theorem 3.2 (non-`Fˣ`-invariance and non-conicality)**: for `m ≥ 2` and
`1 ≤ r < m`, `(ω, ω) • 𝓓 ≠ 𝓓`, so `𝓓` is not `Fˣ`-invariant and never a projective cone. -/
theorem not_subfield_invariant_dennistonCyclotomicSet (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    (R : Submodule K F) (_hm : 2 ≤ Module.finrank K F)
    (hr1 : 1 ≤ Module.finrank K R) (hrm : Module.finrank K R < Module.finrank K F) :
    (dennistonCyclotomicSet K F E α ω R).image
        (fun p : F × E ↦ ((ω : F) ^ 1 * p.1, algebraMap F E ((ω : F) ^ 1) * p.2)) ≠
      dennistonCyclotomicSet K F E α ω R ∧ (¬ ∀ c : Fˣ, (dennistonCyclotomicSet K F E α ω R).image
        (fun p : F × E ↦ ((c : F) * p.1, algebraMap F E (c : F) * p.2)) =
      dennistonCyclotomicSet K F E α ω R) ∧ ∀ O : Set (Projectivization F (F × E)),
      dennistonCyclotomicSet K F E α ω R ≠ projectiveCone F (F × E) O := by
  let _ : Finite (F × E) := Finite.of_fintype (F × E); have hω_ord := orderOf_omega hEF hα hω
  have hnot1 : (dennistonCyclotomicSet K F E α ω R).image
      (fun p : F × E ↦ ((ω : F) ^ 1 * p.1, algebraMap F E ((ω : F) ^ 1) * p.2)) ≠
    dennistonCyclotomicSet K F E α ω R := by
    rw [ne_eq, omega_pow_smul_dennistonCyclotomicSet_eq_iff K F E hEF hα hω R 1]; intro hstab
    obtain ⟨x₀, hx₀R, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hbot : R = ⊥ ↦ by rw [hbot, finrank_bot] at hr1; omega)
    have hpow_mem : ∀ k : ℕ, (ω : F) ^ k * x₀ ∈ R := fun k ↦ Nat.recOn k (by simpa using hx₀R)
      (fun k ih ↦ by simpa [pow_succ', mul_assoc] using hstab _ ih)
    let m := Module.finrank K F; let b : Fin m → F := fun i ↦ (ω : F) ^ i.1 * x₀
    have hli : LinearIndependent K b := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hpoly : ∑ i : Fin m, c i • (ω : F) ^ i.1 = 0 := (mul_eq_zero.mp (by
        rw [Finset.sum_mul]; convert hc using 1
        exact Finset.sum_congr rfl fun i _ ↦ smul_mul_assoc _ _ _)).resolve_right hx₀_ne
      let P : Polynomial K := ∑ i : Fin m, Polynomial.monomial i.1 (c i)
      have hadj : IntermediateField.adjoin K ({(ω : F)} : Set F) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
        by_cases hy0 : y = 0; · exact hy0 ▸ zero_mem _
        · obtain ⟨k, _, rfl⟩ := exists_omega_pow_lt hω_ord hy0
          exact pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton _)) k
      have hdeg_min : (minpoly K (ω : F)).natDegree = m := by
        have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) (ω : F))
        rw [hadj, IntermediateField.finrank_top'] at h1; exact h1.symm
      have hP0 : P = 0 := by
        by_contra hPne; have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd K (ω : F)
          (by simpa [P, Polynomial.aeval_monomial, Algebra.smul_def] using hpoly)) hPne
        have hlt : P.natDegree < m := lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
          ((Finset.sup_lt_iff (Module.finrank_pos (R := K) (M := F))).mpr fun i _ ↦
            lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) i.2); omega
      intro i; have hcoeff : (Polynomial.lcoeff K i.1) P = 0 := by rw [hP0, map_zero]
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
        Finsupp.single_apply] at hcoeff
      rwa [sum_eq_single i (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hji)
        (fun hi ↦ absurd (mem_univ i) hi), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hcoeff
    have hdim_le := Submodule.finrank_mono (R := K) (Submodule.span_le.mpr
      (by rintro x hx; rcases Set.mem_range.mp hx with ⟨i : Fin m, rfl⟩; exact hpow_mem i.1))
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hdim_le; omega
  refine ⟨hnot1, fun hall ↦ hnot1 (by simpa [pow_one] using hall ω), fun O hcone ↦ hnot1 ?_⟩
  have hsmul := smul_projectiveCone (K := F) (V := F × E) O ω
  simp_rw [show ∀ p : F × E, (ω • p : F × E) =
      ((ω : F) ^ 1 * p.1, algebraMap F E ((ω : F) ^ 1) * p.2) from fun p ↦ by
    ext <;> simp [Prod.smul_def, Units.smul_def, Algebra.smul_def, pow_one]] at hsmul
  rwa [← hcone] at hsmul

end RemarkSubfieldInvariance

/-! ### 6. Corollary 3.3 (`\label{srgexistence}`) and Concrete Non-Vacuity Witness -/

section CorollarySRGAndWitness

private noncomputable def frobeniusSubfieldEquiv {p d : ℕ} [Fact p.Prime] (F L : Type) [Field F]
    [Fintype F] [Field L] [Fintype L] [Algebra (ZMod p) F] [Algebra (ZMod p) L]
    (hF_fr : Module.finrank (ZMod p) F = d) (hdvd : d ∣ Module.finrank (ZMod p) L) :
    F ≃ₐ[ZMod p] IntermediateField.frobeniusPow (ZMod p) L d :=
  (GaloisField.algEquivGaloisField (p := p) d (by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod, hF_fr])).trans
    (GaloisField.algEquivGaloisField (p := p) d (by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
        IntermediateField.finrank_frobeniusPow_of_dvd hdvd])).symm

private theorem zmod_fintype_card_of_finrank {p : ℕ} [Fact p.Prime] (V : Type) [AddCommGroup V]
    [Fintype V] [Module (ZMod p) V] {d : ℕ} (hd : Module.finrank (ZMod p) V = d) :
    Fintype.card V = p ^ d := by
  simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := V),
    Nat.card_zmod, hd]

private theorem exists_galoisField_quad_extension {p d : ℕ} [Fact p.Prime] (hd : 0 < d)
    (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra (ZMod p) F]
    [Algebra (ZMod p) E] (hF_fr : Module.finrank (ZMod p) F = d)
    (hE_fr : Module.finrank (ZMod p) E = 2 * d) :
    ∃ (instFE : Algebra F E) (_ : @IsScalarTower (ZMod p) F E _ instFE.toSMul _),
      @Module.finrank F E _ _ instFE.toModule = 2 ∧ ∃ (α : Eˣ) (ω : Fˣ),
      orderOf α = Fintype.card E - 1 ∧
      @algebraMap F E _ _ instFE (ω : F) = (α : E) ^ (Fintype.card F + 1) := by
  classical
  let F₀ := IntermediateField.frobeniusPow (ZMod p) E d
  let eFE := frobeniusSubfieldEquiv (p := p) F E hF_fr ⟨2, by rw [hE_fr]; ring⟩
  let instFE : Algebra F E := RingHom.toAlgebra ((algebraMap F₀ E).comp eFE.toRingHom)
  let _ : Algebra F E := instFE
  have htower0 : IsScalarTower (ZMod p) F E := IsScalarTower.of_algebraMap_eq' (by
    ext x; change algebraMap (ZMod p) E x = algebraMap F₀ E (eFE (algebraMap (ZMod p) F x))
    rw [eFE.commutes]; rfl)
  have hEF : Module.finrank F E = 2 := Nat.eq_of_mul_eq_mul_left hd (by
    have hmul := Module.finrank_mul_finrank (ZMod p) F E; rwa [hF_fr, hE_fr, mul_comm 2 d] at hmul)
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hα : orderOf α = Fintype.card E - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, Nat.card_eq_fintype_card, Fintype.card_units]
  have hE_card : Fintype.card E = Fintype.card F ^ 2 := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hEF]
  have hF_card := zmod_fintype_card_of_finrank (p := p) F hF_fr
  have hF1 : 1 ≤ Fintype.card F := Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hE_sub : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card E - 1 := by
    rw [hE_card]; zify [hF1, show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
  have hω_in_F₀ : (α : E) ^ (Fintype.card F + 1) ∈ F₀ := by
    rw [IntermediateField.mem_iff_pow_natCard_pow_finrank, Nat.card_zmod,
      IntermediateField.finrank_frobeniusPow_of_dvd ⟨2, by rw [hE_fr]; ring⟩, ← hF_card, ← pow_mul,
      show (Fintype.card F + 1) * Fintype.card F = (Fintype.card E - 1) + (Fintype.card F + 1) by
        rw [← hE_sub]; zify [hF1]; ring,
      pow_add, ← hα, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, one_mul]
  let ω₀ : F := eFE.symm ⟨(α : E) ^ (Fintype.card F + 1), hω_in_F₀⟩
  let ω : Fˣ := Units.mk0 ω₀ (fun h0 ↦ by
    have h1 := congrArg eFE h0; rw [map_zero, eFE.apply_symm_apply] at h1
    exact pow_ne_zero _ α.ne_zero (congrArg Subtype.val h1))
  exact ⟨instFE, htower0, hEF, α, ω, hα, by
    change algebraMap F₀ E (eFE ω₀) = _; dsimp [ω₀]; rw [eFE.apply_symm_apply]⟩

private theorem exists_galoisField_denniston_tower {p n m r : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hrm : r < m) (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hK_fr : Module.finrank (ZMod p) K = n) :
    let F := GaloisField p (n * m); let E := GaloisField p (n * (2 * m))
    let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite E
    ∃ (instKF : Algebra K F) (instFE : Algebra F E) (instKE : Algebra K E)
      (_ : @IsScalarTower K F E instKF.toSMul instFE.toSMul instKE.toSMul)
      (_ : @IsScalarTower (ZMod p) F E _ instFE.toSMul _)
      (α : Eˣ) (ω : Fˣ) (R : @Submodule K F _ _ instKF.toModule),
      Fintype.card K = p ^ n ∧ @Module.finrank K F _ _ instKF.toModule = m ∧
      @Module.finrank F E _ _ instFE.toModule = 2 ∧
      @Module.finrank K R _ _ (@Submodule.module K F _ _ instKF.toModule R) = r ∧
      orderOf α = Fintype.card E - 1 ∧
      @algebraMap F E _ _ instFE (ω : F) = (α : E) ^ (Fintype.card F + 1) := by
  classical
  let F := GaloisField p (n * m); let E := GaloisField p (n * (2 * m))
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite E; have hm_pos : 0 < m := by omega
  have hF_fr : Module.finrank (ZMod p) F = n * m := GaloisField.finrank p (by positivity)
  have hE_fr : Module.finrank (ZMod p) E = 2 * (n * m) := by
    rw [GaloisField.finrank p (by positivity)]; ring
  obtain ⟨instFE, htower0, hEF, α, ω, hα, hω⟩ :=
    exists_galoisField_quad_extension (by positivity) F E hF_fr hE_fr
  let _ : Algebra F E := instFE; let K₀ := IntermediateField.frobeniusPow (ZMod p) F n
  let eKF := frobeniusSubfieldEquiv (p := p) K F hK_fr ⟨m, by rw [hF_fr]⟩
  let instKF : Algebra K F := RingHom.toAlgebra ((algebraMap K₀ F).comp eKF.toRingHom)
  let instKE : Algebra K E := RingHom.toAlgebra ((algebraMap F E).comp (algebraMap K F))
  let _ : Algebra K F := instKF; let _ : Algebra K E := instKE
  have hKF : Module.finrank K F = m := Nat.eq_of_mul_eq_mul_left hn (by
    have hmul := Module.finrank_mul_finrank (ZMod p) K F; rwa [hK_fr, hF_fr] at hmul)
  let b := Module.finBasisOfFinrankEq K F hKF
  exact ⟨instKF, instFE, instKE, IsScalarTower.of_algebraMap_eq' (by ext x; rfl), htower0, α, ω,
    Submodule.span K (Set.range fun i : Fin r ↦ b ⟨i.1, Nat.lt_trans i.2 hrm⟩),
    zmod_fintype_card_of_finrank (p := p) K hK_fr, hKF, hEF,
    (finrank_span_eq_card (b.linearIndependent.comp _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h))).trans
      (Fintype.card_fin r), hα, hω⟩

/-- **Corollary 3.3 (`\label{srgexistence}`)**: for any prime power `q`, `m ≥ 2`, and `1 ≤ r < m`,
there exist a finite elementary abelian additive group `G` of order `q ^ (3 * m)` and a regular PDS
`D : Finset G` whose Cayley graph is strongly regular with Denniston parameters. -/
theorem exists_isSRGWith_dennistonParams {q m r : ℕ} (hq : IsPrimePow q)
    (hm : 2 ≤ m) (hr1 : 1 ≤ r) (hrm : r < m) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (D : Finset G),
      Fintype.card G = q ^ (3 * m) ∧ (∀ x : G, q.minFac • x = 0) ∧
      D.IsRegularPDS (q ^ (3 * m)) ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ m - 1))
        (q ^ m - q ^ r + (q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 2))
        ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1)) ∧
      (SimpleGraph.addCayley (D : Set G)).IsSRGWith (q ^ (3 * m))
        ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ m - 1))
        (q ^ m - q ^ r + (q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 2))
        ((q ^ (m + r) - q ^ m + q ^ r) * (q ^ r - 1)) := by
  classical
  rcases hq with ⟨p, n, hp, hn, rfl⟩
  have hp_nat : p.Prime := hp.nat_prime; have _ : Fact p.Prime := ⟨hp_nat⟩
  let K := GaloisField p n; let F := GaloisField p (n * m); let E := GaloisField p (n * (2 * m))
  let _ := Fintype.ofFinite K; let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite E
  obtain ⟨instKF, instFE, instKE, htower, _, α, ω, R, hK_card, hKF, hEF, hR_dim, hα, hω⟩ :=
    exists_galoisField_denniston_tower (p := p) hn hrm K (GaloisField.finrank p hn.ne')
  let _ : Algebra K F := instKF; let _ : Algebra F E := instFE; let _ : Algebra K E := instKE
  let _ : IsScalarTower K F E := htower
  have hreg := isRegularPDS_dennistonCyclotomicSet K F E hEF hα hω R
    (by rw [hKF]; exact hm) (by rw [hR_dim]; exact hr1) (by rw [hR_dim, hKF]; exact hrm)
  rw [hK_card, hKF, hR_dim] at hreg; have hsrg := (isRegularPDS_iff_isSRGWith_addCayley
    (zero_notMem_dennistonCyclotomicSet K F E α ω R)
    (isNegClosed_dennistonCyclotomicSet K F E hEF hα hω R)).mp hreg
  have hmf_p := Nat.minFac_prime (Nat.one_lt_pow hn.ne' hp_nat.one_lt).ne'
  have hmf : (p ^ n).minFac = p := (hp_nat.eq_one_or_self_of_dvd _
    (hmf_p.dvd_of_dvd_pow (Nat.minFac_dvd _))).resolve_left hmf_p.ne_one
  refine ⟨F × E, inferInstance, inferInstance, inferInstance,
    dennistonCyclotomicSet K F E α ω R, hreg.1.1, fun x ↦ ?_, hreg, hsrg⟩
  rw [hmf]
  have _ : CharP E p := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) E) p hp_nat.ne_zero
  have _ : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) F) p hp_nat.ne_zero
  ext <;> simp [nsmul_eq_mul, CharP.cast_eq_zero]

/-- **Concrete intended-domain non-vacuity witness**: instantiates Theorem 3.2 and Corollary 3.3
on `K = ZMod 3`, `F = GaloisField 3 3`, `E = GaloisField 3 6` (`q = 3, m = 3, r = 2`). -/
theorem dennistonCyclotomic_nonvacuous_witness :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ := Fintype.ofFinite (GaloisField 3 3); let _ := Fintype.ofFinite (GaloisField 3 6)
    let _ := Classical.decEq (GaloisField 3 3); let _ := Classical.decEq (GaloisField 3 6)
    ∃ (instFE : Algebra (GaloisField 3 3) (GaloisField 3 6))
      (_ : @IsScalarTower (ZMod 3) (GaloisField 3 3) (GaloisField 3 6) _ instFE.toSMul _)
      (α : (GaloisField 3 6)ˣ) (ω : (GaloisField 3 3)ˣ) (R : Submodule (ZMod 3) (GaloisField 3 3)),
      Module.finrank (ZMod 3) R = 2 ∧
      let D := dennistonCyclotomicSet (ZMod 3) (GaloisField 3 3) (GaloisField 3 6) α ω R
      D.IsRegularPDS 19683 5850 1593 1800 ∧ D.IsTypeIIPDS 19683 5850 1593 1800 ∧
      (SimpleGraph.addCayley (D : Set (GaloisField 3 3 × GaloisField 3 6))).IsSRGWith
        19683 5850 1593 1800 := by
  let K := ZMod 3; let F := GaloisField 3 3; let E := GaloisField 3 6
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite E
  let _ := Classical.decEq F; let _ := Classical.decEq E
  obtain ⟨instKF, instFE, instKE, _, htower0, α, ω, R, hK_card, hKF, hEF, hR_dim, hα, hω⟩ :=
    exists_galoisField_denniston_tower (p := 3) (n := 1) (m := 3) (r := 2)
      (by decide) (by decide) K (Module.finrank_self K)
  have hinstKF : instKF = instAlgebraZModGaloisField 3 (1 * 3) := Subsingleton.elim _ _
  have hinstKE : instKE = instAlgebraZModGaloisField 3 (1 * (2 * 3)) := Subsingleton.elim _ _
  cases hinstKF; cases hinstKE
  let _ : Algebra F E := instFE; have : IsScalarTower (ZMod 3) F E := htower0
  have htype2 := isTypeIIPDS_dennistonCyclotomicSet K F E hEF hα hω R
    (by rw [hKF]; decide) (by rw [hR_dim]; decide) (by rw [hR_dim, hKF]; decide)
  dsimp only at htype2; rw [hK_card, hKF, hR_dim] at htype2; norm_num only at htype2
  exact ⟨instFE, htower0, α, ω, R, hR_dim, htype2.1, htype2, (isRegularPDS_iff_isSRGWith_addCayley
    (zero_notMem_dennistonCyclotomicSet K F E α ω R)
    (isNegClosed_dennistonCyclotomicSet K F E hEF hα hω R)).mp htype2.1⟩

end CorollarySRGAndWitness

end Papers.arxiv_2407_15632
