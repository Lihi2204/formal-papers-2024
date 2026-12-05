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

public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2403_12860.FieldEquiv

import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Projective Power Maps $\Phi_i$ and Higher-Dimensional Orthogoval Projective Spaces

Section 3 (Part A) constructions of orthomorphisms and mutually orthogoval projective spaces via
field-extension power maps $\Phi_i$ for Mark Saaltink, *Mutually orthogoval projective and affine
spaces* (`arXiv:2403.12860v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».galoisFieldEmbedding`,
  `Papers.«arxiv-2403.12860».finrank_galoisField_of_embedding`,
  `Papers.«arxiv-2403.12860».exists_finite_field_extension`.
- `Papers.«arxiv-2403.12860».phiInvPerm`, `Papers.«arxiv-2403.12860».phiPerm`,
  `Papers.«arxiv-2403.12860».phiPerm_one`, `Papers.«arxiv-2403.12860».phiPerm_mul`,
  `Papers.«arxiv-2403.12860».phiPerm_pow`, `Papers.«arxiv-2403.12860».phiPerm_neg_one_sq`,
  `Papers.«arxiv-2403.12860».zPowerLinearEquiv`, `Papers.«arxiv-2403.12860».zPowerBasisEquiv`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.ofLinearEquiv_eq_ofLinearEquiv`.
- `Papers.«arxiv-2403.12860».isOrthomorphism_phiPerm_iff`,
  `Papers.«arxiv-2403.12860».linearIndependent_one_pair_iff_pow_card`,
  `Papers.«arxiv-2403.12860».isOrthomorphism_phiPerm_iff_pow_card`.
- `Papers.«arxiv-2403.12860».exists_pair_isOrthogoval_pg_even`,
  `Papers.«arxiv-2403.12860».isOrthomorphism_phiPerm_of_coprime_factorial`,
  `Papers.«arxiv-2403.12860».exists_isMutuallyOrthogoval_pg_arbitrarily_large`.

## Source correspondence

- `higher-dimensions.tex`, Section 3:
  - `\label{def:Phi}`: `phiInvPerm`, `phiPerm`, `zPowerLinearEquiv`, `zPowerBasisEquiv`,
    `isOrthomorphism_phiPerm_iff`, `linearIndependent_one_pair_iff_pow_card`.
  - `\label{thm:lo-pg2k-fq}`: `isOrthomorphism_phiInvPerm_even`,
    `exists_pair_isOrthogoval_pg_even`, `exists_pair_isOrthogoval_pg_even_on`,
    `exists_pair_isOrthogoval_pg_even_galoisField`.
  - `\label{thm:more-orthomorphisms}`: `isOrthomorphism_phiPerm_of_coprime_factorial`.
  - `\label{th:arb-large-pg}`: `exists_isMutuallyOrthogoval_pg_arbitrarily_large`,
    `exists_isMutuallyOrthogoval_pg_arbitrarily_large_on`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_12860

open scoped Affine LinearAlgebra.Projectivization Polynomial

/-! ### 1. Finite-Field Extension Helpers -/

/-- Embedding of `GaloisField p e` into `GaloisField p (e * m)` over `ZMod p` (`1 ≤ e`, `1 ≤ m`). -/
noncomputable def galoisFieldEmbedding (p : ℕ) [Fact p.Prime] {e m : ℕ} (he : 1 ≤ e) (hm : 1 ≤ m) :
    GaloisField p e →ₐ[ZMod p] GaloisField p (e * m) :=
  Classical.choice <| FiniteField.nonempty_algHom_of_finrank_dvd <| by
    rw [GaloisField.finrank p (by omega), GaloisField.finrank p (by positivity)]
    exact dvd_mul_right e m

/-- Under `galoisFieldEmbedding p he hm`, `GaloisField p (e * m)` has degree `m` over
`GaloisField p e`. -/
theorem finrank_galoisField_of_embedding (p : ℕ) [Fact p.Prime] {e m : ℕ} (he : 1 ≤ e)
    (hm : 1 ≤ m) :
    let _ : Algebra (GaloisField p e) (GaloisField p (e * m)) :=
      (galoisFieldEmbedding p he hm).toRingHom.toAlgebra
    Module.finrank (GaloisField p e) (GaloisField p (e * m)) = m := by
  let φ := galoisFieldEmbedding p he hm
  let _ : Algebra (GaloisField p e) (GaloisField p (e * m)) := φ.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) (GaloisField p e) (GaloisField p (e * m)) :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have hmul := Module.finrank_mul_finrank (ZMod p) (GaloisField p e) (GaloisField p (e * m))
  rw [GaloisField.finrank p (by omega), GaloisField.finrank p (by positivity)] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- Every finite field `F` admits a finite field extension `L` of any prescribed degree `1 ≤ m`
(constructed from `GaloisField p (e * m)` where `Nat.card F = p ^ e`). -/
theorem exists_finite_field_extension (F : Type*) [Field F] [Finite F] {m : ℕ} (hm : 1 ≤ m) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L),
      Module.finrank F L = m ∧ Nat.card L = Nat.card F ^ m := by
  let p := ringChar F
  have _ : CharP F p := ringChar.charP F
  have _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  set e := Module.finrank (ZMod p) F
  have he : 1 ≤ e := Module.finrank_pos
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) (GaloisField p (e * m)) := by
    rw [GaloisField.finrank p (by positivity)]; exact dvd_mul_right e m
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let instAlg : Algebra F (GaloisField p (e * m)) := φ.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) F (GaloisField p (e * m)) :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have hmul := Module.finrank_mul_finrank (ZMod p) F (GaloisField p (e * m))
  rw [GaloisField.finrank p (by positivity)] at hmul
  have hfin : Module.finrank F (GaloisField p (e * m)) = m :=
    Nat.eq_of_mul_eq_mul_left (by omega) hmul
  exact ⟨GaloisField p (e * m), inferInstance, inferInstance, instAlg, hfin,
    by rw [Module.natCard_eq_pow_finrank (K := F) (V := GaloisField p (e * m)), hfin]⟩

/-! ### 2. Power Maps $\Phi_i$ on `ℙ K L` and $z$-Power Coordinate Basis (`\label{def:Phi}`) -/

private def phiFun {K L : Type*} [Field K] [Field L] [Algebra K L] (i : ℤ) : ℙ K L → ℙ K L :=
  Projectivization.lift
    (fun v : { x : L // x ≠ 0 } ↦ Projectivization.mk K (v.1 ^ i) (zpow_ne_zero i v.2))
    (fun a b t h ↦ (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      ⟨t ^ i, by rw [h, Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀]⟩)

@[simp]
private lemma phiFun_mk {K L : Type*} [Field K] [Field L] [Algebra K L] (i : ℤ) (v : L)
    (hv : v ≠ 0) :
    phiFun (K := K) i (Projectivization.mk K v hv) =
      Projectivization.mk K (v ^ i) (zpow_ne_zero i hv) := rfl

private lemma phiFun_one {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℙ K L) :
    phiFun (K := K) 1 p = p := by
  induction p using Projectivization.ind with | h v hv => simp

private lemma phiFun_mul {K L : Type*} [Field K] [Field L] [Algebra K L] (i j : ℤ) (p : ℙ K L) :
    phiFun (K := K) (i * j) p = phiFun i (phiFun j p) := by
  induction p using Projectivization.ind with | h v hv =>
    simp only [phiFun_mk]; congr 1; rw [mul_comm, zpow_mul]

private lemma zpow_card_sub_one_eq_one {L : Type*} [Field L] [Finite L] {v : L} (hv : v ≠ 0) :
    v ^ (Nat.card L - 1 : ℤ) = 1 := by
  let _ : Fintype L := Fintype.ofFinite L
  rw [← Int.ofNat_one, ← Int.ofNat_sub Finite.card_pos, zpow_natCast, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one v hv

/-- The projective inversion $\Phi_{-1} : [v] \mapsto [v^{-1}]$ on `ℙ K L` over arbitrary fields. -/
def phiInvPerm {K L : Type*} [Field K] [Field L] [Algebra K L] : Equiv.Perm (ℙ K L) where
  toFun := phiFun (-1)
  invFun := phiFun (-1)
  left_inv p := by rw [← phiFun_mul]; simpa using phiFun_one p
  right_inv p := by rw [← phiFun_mul]; simpa using phiFun_one p

@[simp, grind =] theorem phiInvPerm_mk {K L : Type*} [Field K] [Field L] [Algebra K L] (v : L)
    (hv : v ≠ 0) :
    phiInvPerm (Projectivization.mk K v hv) = Projectivization.mk K v⁻¹ (inv_ne_zero hv) := by
  simp [phiInvPerm]

@[simp] theorem phiInvPerm_symm {K L : Type*} [Field K] [Field L] [Algebra K L] :
    (phiInvPerm (K := K) (L := L)).symm = phiInvPerm := by rfl

@[simp] theorem phiInvPerm_inv {K L : Type*} [Field K] [Field L] [Algebra K L] :
    (phiInvPerm (K := K) (L := L))⁻¹ = phiInvPerm := by rfl

@[simp] theorem phiInvPerm_mul_self {K L : Type*} [Field K] [Field L] [Algebra K L] :
    (phiInvPerm (K := K) (L := L)) * phiInvPerm = 1 := by ext p; exact phiInvPerm.left_inv p

private lemma phiFun_mul_eq_self {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    {x b : ℤ} (hx : x + b * (Nat.card L - 1 : ℤ) = 1) (p : ℙ K L) :
    phiFun (K := K) x p = p := by
  induction p using Projectivization.ind with | h v hv =>
  have hpow : v ^ x = v := by
    rw [eq_sub_of_add_eq hx, zpow_sub₀ hv, zpow_one, mul_comm b, zpow_mul,
      zpow_card_sub_one_eq_one hv, one_zpow, div_one]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simp [hpow]⟩

/-- The projective power permutation $\Phi_i : [v] \mapsto [v^i]$ on `ℙ K L` for a finite field
`L` and integer `i` coprime to `Nat.card L - 1`. -/
noncomputable def phiPerm {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (i : ℤ) (hi : IsCoprime i (Nat.card L - 1 : ℤ)) : Equiv.Perm (ℙ K L) where
  toFun := phiFun i
  invFun := phiFun (Classical.choose hi)
  left_inv p := by
    rw [← phiFun_mul]; exact phiFun_mul_eq_self (Classical.choose_spec hi).choose_spec p
  right_inv p := by
    have hab := (Classical.choose_spec hi).choose_spec
    rw [← phiFun_mul]; exact phiFun_mul_eq_self (by linarith) p

@[simp, grind =] theorem phiPerm_mk {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (i : ℤ) (hi : IsCoprime i (Nat.card L - 1 : ℤ)) (v : L) (hv : v ≠ 0) :
    phiPerm i hi (Projectivization.mk K v hv) =
      Projectivization.mk K (v ^ i) (zpow_ne_zero i hv) := by rfl

theorem phiPerm_congr {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L] {i j : ℤ}
    (hij : i = j) (hi : IsCoprime i (Nat.card L - 1 : ℤ))
    (hj : IsCoprime j (Nat.card L - 1 : ℤ)) :
    phiPerm (K := K) i hi = phiPerm (K := K) j hj := by subst hij; rfl

@[simp] theorem phiPerm_one {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (h1 : IsCoprime (1 : ℤ) (Nat.card L - 1 : ℤ) := isCoprime_one_left) :
    phiPerm (K := K) (L := L) 1 h1 = 1 := by ext p; exact phiFun_one p

theorem phiPerm_mul {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L] (i j : ℤ)
    (hi : IsCoprime i (Nat.card L - 1 : ℤ)) (hj : IsCoprime j (Nat.card L - 1 : ℤ))
    (hij : IsCoprime (i * j) (Nat.card L - 1 : ℤ) := hi.mul_left hj) :
    phiPerm (K := K) (i * j) hij = phiPerm i hi * phiPerm j hj := by ext p; exact phiFun_mul i j p

theorem phiPerm_pow {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (w : ℤ) (hw : IsCoprime w (Nat.card L - 1 : ℤ)) (n : ℕ)
    (hwn : IsCoprime (w ^ n) (Nat.card L - 1 : ℤ) := hw.pow_left) :
    (phiPerm (K := K) w hw) ^ n = phiPerm (w ^ n) hwn := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih hw.pow_left, ← phiPerm_mul (w ^ n) w hw.pow_left hw]
    exact phiPerm_congr (pow_succ w n).symm _ _

theorem phiPerm_neg_one_eq_phiInvPerm {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (h : IsCoprime (-1 : ℤ) (Nat.card L - 1 : ℤ) := isCoprime_one_left.neg_left) :
    phiPerm (K := K) (L := L) (-1) h = phiInvPerm := by ext p; rfl

@[simp] theorem phiPerm_neg_one_sq {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (h : IsCoprime (-1 : ℤ) (Nat.card L - 1 : ℤ) := isCoprime_one_left.neg_left) :
    phiPerm (K := K) (L := L) (-1) h * phiPerm (-1) h = 1 := by
  rw [phiPerm_neg_one_eq_phiInvPerm h, phiInvPerm_mul_self]

/-- For a multiplicative generator `z : Lˣ` of `Lˣ`, the positive powers `(z, z^2, ..., z^r)` form
a `K`-linearly independent family in `L` where `r = finrank K L`. -/
theorem linearIndependent_zPowers_of_generator {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {r : ℕ} (hr : Module.finrank K L = r) {z : Lˣ}
    (hz : ∀ y : Lˣ, y ∈ Subgroup.zpowers z) :
    LinearIndependent K (fun j : Fin r ↦ (z : L) ^ ((j : ℕ) + 1)) := by
  have hadj : IntermediateField.adjoin K {(z : L)} = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · exact zero_mem _
    · obtain ⟨k, hk⟩ := hz (Units.mk0 x hx)
      exact (show (z : L) ^ k = x by simpa using congrArg Units.val hk) ▸
        zpow_mem (IntermediateField.mem_adjoin_simple_self K (z : L)) k
  have hz_int : IsIntegral K (z : L) := Algebra.IsIntegral.isIntegral (z : L)
  have hdeg : (minpoly K (z : L)).natDegree = r := by
    rw [← IntermediateField.adjoin.finrank hz_int, hadj, IntermediateField.finrank_top', hr]
  let pb := IntermediateField.adjoin.powerBasis hz_int
  have hli₀ : LinearIndependent K
      (fun j : Fin (minpoly K (z : L)).natDegree ↦ (z : L) ^ (j : ℕ)) := by
    have hmap := pb.basis.linearIndependent.map'
      (IntermediateField.adjoin K {(z : L)}).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (IntermediateField.adjoin K {(z : L)}).val.toLinearMap ∘ pb.basis =
        (fun j : Fin (minpoly K (z : L)).natDegree ↦ (z : L) ^ (j : ℕ)) := by ext j; simp [pb]
    rwa [heq] at hmap
  have hli₁ : LinearIndependent K (fun j : Fin r ↦ (z : L) ^ (j : ℕ)) :=
    hli₀.comp (finCongr hdeg.symm) (finCongr hdeg.symm).injective
  have hmap₂ := hli₁.map' (LinearMap.mulLeft K (z : L))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ z.ne_zero))
  have heq₂ : LinearMap.mulLeft K (z : L) ∘ (fun j : Fin r ↦ (z : L) ^ (j : ℕ)) =
      (fun j : Fin r ↦ (z : L) ^ ((j : ℕ) + 1)) := by ext j; simp [pow_succ']
  rwa [heq₂] at hmap₂

/-- Over a finite field extension `L / K` of degree `r`, there exists a primitive element `z : Lˣ`
whose positive powers `z^1, ..., z^r` are `K`-linearly independent. -/
theorem exists_primitive_zPowers_basis {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    {r : ℕ} (hr : Module.finrank K L = r) :
    ∃ z : Lˣ, (∀ y : Lˣ, y ∈ Subgroup.zpowers z) ∧
      LinearIndependent K (fun j : Fin r ↦ (z : L) ^ ((j : ℕ) + 1)) :=
  let ⟨z, hz⟩ := IsCyclic.exists_generator (α := Lˣ)
  ⟨z, hz, linearIndependent_zPowers_of_generator hr hz⟩

/-- The $z$-power coordinate isomorphism `(Fin r → K) ≃ₗ[K] L` sending
`(x_1, ..., x_r) ↦ ∑_{j=0}^{r-1} x_j z^{j+1}`. -/
noncomputable def zPowerLinearEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {r : ℕ} {z : L}
    (hz : LinearIndependent K (fun j : Fin r ↦ z ^ ((j : ℕ) + 1))) (hr : Module.finrank K L = r) :
    (Fin r → K) ≃ₗ[K] L :=
  LinearEquiv.ofBijective (Fintype.linearCombination K (fun j : Fin r ↦ z ^ ((j : ℕ) + 1)))
    ⟨linearIndependent_iff_injective_fintypeLinearCombination.mp hz, by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
      exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hz, Fintype.card_fin, hr])⟩

@[simp, grind =]
theorem zPowerLinearEquiv_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {r : ℕ} {z : L}
    (hz : LinearIndependent K (fun j : Fin r ↦ z ^ ((j : ℕ) + 1)))
    (hr : Module.finrank K L = r) (x : Fin r → K) :
    zPowerLinearEquiv hz hr x = ∑ j : Fin r, x j • z ^ ((j : ℕ) + 1) :=
  Fintype.linearCombination_apply K _ x

/-- The projective coordinate equivalence `ℙ K (Fin r → K) ≃ ℙ K L` induced by the $z$-power
basis `(x_1 : ... : x_r) ↦ [∑ x_j z^{j+1}]`. -/
noncomputable def zPowerBasisEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {r : ℕ} {z : L}
    (hz : LinearIndependent K (fun j : Fin r ↦ z ^ ((j : ℕ) + 1))) (hr : Module.finrank K L = r) :
    ℙ K (Fin r → K) ≃ ℙ K L :=
  Projectivization.mapEquiv (zPowerLinearEquiv hz hr)

theorem zPowerBasisEquiv_def {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {r : ℕ} {z : L}
    (hz : LinearIndependent K (fun j : Fin r ↦ z ^ ((j : ℕ) + 1))) (hr : Module.finrank K L = r) :
    zPowerBasisEquiv hz hr = Projectivization.mapEquiv (zPowerLinearEquiv hz hr) := by rfl

@[simp, grind =]
theorem zPowerBasisEquiv_mk {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {r : ℕ} {z : L}
    (hz : LinearIndependent K (fun j : Fin r ↦ z ^ ((j : ℕ) + 1)))
    (hr : Module.finrank K L = r) (x : Fin r → K) (hx : x ≠ 0) :
    zPowerBasisEquiv hz hr (Projectivization.mk K x hx) =
      Projectivization.mk K (zPowerLinearEquiv hz hr x)
        ((zPowerLinearEquiv hz hr).map_ne_zero_iff.mpr hx) :=
  Projectivization.mapEquiv_mk (zPowerLinearEquiv hz hr) x hx

/-- Independence of the linear chart `eV`: any two `K`-linear equivalences
`eV₁, eV₂ : (Fin (d + 1) → K) ≃ₗ[K] V` define the exact same `ProjectiveSpaceOn K d X` structure. -/
theorem ProjectiveSpaceOn.ofLinearEquiv_eq_ofLinearEquiv
    {K V X : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {d : ℕ}
    (eV₁ eV₂ : (Fin (d + 1) → K) ≃ₗ[K] V) (eX : ℙ K V ≃ X) :
    ProjectiveSpaceOn.ofLinearEquiv eV₁ eX = ProjectiveSpaceOn.ofLinearEquiv eV₂ eX := by
  apply ProjectiveSpaceOn.ext_flatsOfRank; intro rk; ext U
  simp only [ProjectiveSpaceOn.mem_flatsOfRank_ofLinearEquiv_iff]

/-- Conjugating `f : Equiv.Perm (ℙ K V)` along `Projectivization.mapEquiv eV` preserves
`IsOrthomorphism` between `ProjectiveSpaceOn.std K d` and `ofLinearEquiv eV (Equiv.refl _)`. -/
theorem ProjectiveSpaceOn.isOrthomorphism_conj_std_iff
    {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {d : ℕ}
    (eV : (Fin (d + 1) → K) ≃ₗ[K] V) (f : Equiv.Perm (ℙ K V)) :
    (ProjectiveSpaceOn.std K d).IsOrthomorphism
        ((Projectivization.mapEquiv eV).trans (f.trans (Projectivization.mapEquiv eV).symm)) ↔
      (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K V))).IsOrthomorphism f := by
  set φ := Projectivization.mapEquiv eV
  rw [ProjectiveSpaceOn.isOrthomorphism_iff_smul_isOrthogoval,
    ProjectiveSpaceOn.isOrthomorphism_iff_smul_isOrthogoval,
    ← ProjectiveSpaceOn.isOrthogoval_map_iff φ]
  have hS : (ProjectiveSpaceOn.std K d).map φ =
      ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K V)) := by
    rw [ProjectiveSpaceOn.std_def, ProjectiveSpaceOn.map_ofEquiv, Equiv.refl_trans,
      ProjectiveSpaceOn.ofLinearEquiv_def, Equiv.trans_refl]
  have hsmul : ((φ.trans (f.trans φ.symm)) • ProjectiveSpaceOn.std K d).map φ =
      f • ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K V)) := by
    rw [ProjectiveSpaceOn.smul_std, ProjectiveSpaceOn.map_ofEquiv,
      ProjectiveSpaceOn.ofLinearEquiv_def, ProjectiveSpaceOn.smul_ofEquiv, Equiv.trans_refl]
    congr 1; ext p; exact φ.apply_symm_apply _
  rw [hsmul, hS]

/-! ### 3. Collinearity and Frobenius Criteria (`isOrthomorphism_phiPerm_iff`) -/

private lemma exists_eq_add_smul_of_not_linearIndependent
    {K L : Type*} [Field K] [Field L] [Algebra K L] {y z : L}
    (hy : y ∉ Set.range (algebraMap K L)) (hdep : ¬ LinearIndependent K ![(1 : L), y, z]) :
    ∃ a b : K, z = a • (1 : L) + b • y := by
  obtain ⟨g, hsum, idx, hg_idx⟩ := Fintype.not_linearIndependent_iff.mp hdep
  rw [Fin.sum_univ_three] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
  have hg2 : g 2 ≠ 0 := fun h2 ↦ by
    rw [h2, zero_smul, add_zero] at hsum
    by_cases h1 : g 1 = 0
    · have h0 : g 0 = 0 := by
        rw [h1, zero_smul, add_zero, smul_eq_zero] at hsum; exact hsum.resolve_right one_ne_zero
      fin_cases idx <;> simp_all
    · refine hy ⟨-g 0 / g 1, mul_left_cancel₀ ((_root_.map_ne_zero (algebraMap K L)).mpr h1) ?_⟩
      rw [← map_mul, mul_div_cancel₀ _ h1, map_neg, ← Algebra.smul_def]
      simpa [Algebra.smul_def] using (eq_neg_of_add_eq_zero_right hsum).symm
  refine ⟨-g 0 / g 2, -g 1 / g 2, smul_right_injective L hg2 ?_⟩
  dsimp only
  rw [eq_neg_of_add_eq_zero_right hsum, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hg2,
    mul_div_cancel₀ _ hg2, neg_smul, neg_smul, neg_add]

private lemma isOrthomorphism_zpow_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d : ℕ} (eV : (Fin (d + 1) → K) ≃ₗ[K] L) (i : ℤ) (f : Equiv.Perm (ℙ K L))
    (hf : ∀ (v : L) (hv : v ≠ 0),
      f (Projectivization.mk K v hv) = Projectivization.mk K (v ^ i) (zpow_ne_zero i hv)) :
    (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism f ↔
      ∀ u : L, u ∉ Set.range (algebraMap K L) →
        LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i] := by
  have : FiniteDimensional K L := Module.Finite.equiv eV
  set S := ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))
  have hlines (l : Set (ℙ K L)) : l ∈ S.lines ↔ ∃ W : Projectivization.Subspace K L,
      Module.finrank K W.submodule = 2 ∧ (W : Set (ℙ K L)) = l := by
    rw [ProjectiveSpaceOn.lines_eq_flatsOfRank_two,
      ProjectiveSpaceOn.mem_flatsOfRank_ofLinearEquiv_iff]; simp
  constructor
  · intro horth u hu
    have hu0 : u ≠ 0 := fun h ↦ hu ⟨0, by simp [h]⟩
    have hu1 : u + 1 ≠ 0 := fun h ↦ hu ⟨-1, by
      rw [map_neg, map_one]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
    let p₀ := Projectivization.mk K (1 : L) one_ne_zero; let p₁ := Projectivization.mk K u hu0
    let p₂ := Projectivization.mk K (u + 1) hu1
    have hp₀₁ : p₀ ≠ p₁ := fun h ↦ hu <| by
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K u 1 hu0 one_ne_zero).mp h.symm
      exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
    have hp₀₂ : p₀ ≠ p₂ := fun h ↦ hu <| by
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K (u + 1) 1 hu1 one_ne_zero).mp h.symm
      exact ⟨a - 1, by rw [Algebra.smul_def, mul_one] at ha; simp [ha]⟩
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ hu <| by
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K u (u + 1) hu0 hu1).mp h
      rw [Algebra.smul_def] at ha
      have h1a : 1 - a ≠ 0 := fun h0 ↦ by simp [(sub_eq_zero.mp h0).symm] at ha
      refine ⟨a / (1 - a), ?_⟩
      rw [map_div₀, div_eq_iff ((_root_.map_ne_zero _).mpr h1a), map_sub, map_one]
      linear_combination ha
    let W₁ := Projectivization.joinLine p₀ p₁
    have hl₁ : (W₁ : Set (ℙ K L)) ∈ S.lines := (hlines _).mpr
      ⟨W₁, Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hp₀₁, rfl⟩
    by_contra hdep
    have hf₀_eq : f p₀ = Projectivization.mk K 1 one_ne_zero := by
      rw [hf 1 one_ne_zero]; congr 1; exact one_zpow i
    have hui_notMem : u ^ i ∉ Set.range (algebraMap K L) := fun ⟨c, hc⟩ ↦
      f.injective.ne hp₀₁ <| hf₀_eq.trans <| (hf u hu0).symm ▸
        ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
          ⟨c, by rw [Algebra.smul_def, mul_one, hc]⟩).symm
    obtain ⟨a, b, hab⟩ := exists_eq_add_smul_of_not_linearIndependent hui_notMem hdep
    let W₂ := Projectivization.joinLine (f p₀) (f p₁)
    have hl₂ : (W₂ : Set (ℙ K L)) ∈ S.lines := (hlines _).mpr
      ⟨W₂, Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (f.injective.ne hp₀₁), rfl⟩
    have h1W₂ : (1 : L) ∈ W₂.submodule := (W₂.mem_submodule_iff one_ne_zero).mpr
      (hf₀_eq ▸ Projectivization.mem_joinLine_left (f p₀) (f p₁))
    have huiW₂ : u ^ i ∈ W₂.submodule := (W₂.mem_submodule_iff (zpow_ne_zero i hu0)).mpr
      (hf u hu0 ▸ Projectivization.mem_joinLine_right (f p₀) (f p₁))
    have hf₂W₂ : f p₂ ∈ W₂ := (hf (u + 1) hu1).symm ▸
      (W₂.mem_submodule_iff (zpow_ne_zero i hu1)).mp
        (hab ▸ add_mem (W₂.submodule.smul_mem a h1W₂) (W₂.submodule.smul_mem b huiW₂))
    exact (ProjectiveSpaceOn.isCap_iff_forall_three_not_collinear.mp (horth _ hl₁))
      ⟨f p₀, f p₁, f p₂, ⟨p₀, Projectivization.mem_joinLine_left p₀ p₁, rfl⟩,
        ⟨p₁, Projectivization.mem_joinLine_right p₀ p₁, rfl⟩,
        ⟨p₂, W₁.mem_add u 1 hu0 one_ne_zero hu1 (Projectivization.mem_joinLine_right p₀ p₁)
          (Projectivization.mem_joinLine_left p₀ p₁), rfl⟩,
        f.injective.ne hp₀₁, f.injective.ne hp₀₂, f.injective.ne hp₁₂, (W₂ : Set (ℙ K L)), hl₂,
        Projectivization.mem_joinLine_left _ _, Projectivization.mem_joinLine_right _ _, hf₂W₂⟩
  · intro hli l₁ hl₁
    rw [ProjectiveSpaceOn.isCap_iff_forall_three_not_collinear]
    rintro ⟨_, _, _, ⟨q₀, hq₀, rfl⟩, ⟨q₁, hq₁, rfl⟩, ⟨q₂, hq₂, rfl⟩,
      hxy, hxz, hyz, l₂, hl₂, hx₂, hy₂, hz₂⟩
    obtain ⟨W₁, hW₁dim, rfl⟩ := (hlines l₁).mp hl₁; obtain ⟨W₂, hW₂dim, rfl⟩ := (hlines l₂).mp hl₂
    have hq₀₁ : q₀ ≠ q₁ := fun h ↦ hxy (congrArg f h)
    have hq₀₂ : q₀ ≠ q₂ := fun h ↦ hxz (congrArg f h)
    have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hyz (congrArg f h)
    induction q₀ using Projectivization.ind with | h n hn =>
    induction q₁ using Projectivization.ind with | h m hm =>
    induction q₂ using Projectivization.ind with | h l hl =>
    have hnm_li : LinearIndependent K ![n, m] := by
      rwa [← Projectivization.independent_mk_iff_LinearIndependent,
        Projectivization.independent_pair_iff_ne]
    have hlW₁ : l ∈ Submodule.span K {n, m} := by
      rw [← Projectivization.line_unique' hn hm hnm_li W₁.submodule hW₁dim
        ((Submodule.mk_mem_projectivization_iff _ _).mpr ((W₁.mem_submodule_iff hn).mpr hq₀))
        ((Submodule.mk_mem_projectivization_iff _ _).mpr ((W₁.mem_submodule_iff hm).mpr hq₁))]
      exact (W₁.mem_submodule_iff hl).mpr hq₂
    obtain ⟨c, b, hcb⟩ := Submodule.mem_span_pair.mp hlW₁
    have hb0 : b ≠ 0 := fun hb ↦ hq₀₂
      (((Projectivization.mk_eq_mk_iff' K l n hl hn).mpr ⟨c, by simpa [hb] using hcb⟩).symm)
    have hc0 : c ≠ 0 := fun hc ↦ hq₁₂
      (((Projectivization.mk_eq_mk_iff' K l m hl hm).mpr ⟨b, by simpa [hc] using hcb⟩).symm)
    set n' : L := c • n; set m' : L := b • m
    have hn' : n' ≠ 0 := smul_ne_zero hc0 hn; have hm' : m' ≠ 0 := smul_ne_zero hb0 hm
    have hmn' : m' + n' = l := (add_comm m' n').trans hcb
    have hq₀' := (Projectivization.mk_eq_mk_iff' K n' n hn' hn).mpr ⟨c, rfl⟩
    have hq₁' := (Projectivization.mk_eq_mk_iff' K m' m hm' hm).mpr ⟨b, rfl⟩
    have hq₂' : Projectivization.mk K (m' + n') (hmn'.symm ▸ hl) = Projectivization.mk K l hl := by
      congr 1
    set u : L := m' / n'
    have hu : u ∉ Set.range (algebraMap K L) := fun ⟨a, ha⟩ ↦ hq₀₁ <| hq₀' ▸ hq₁' ▸
      ((Projectivization.mk_eq_mk_iff' K m' n' hm' hn').mpr
        ⟨a, by rw [Algebra.smul_def, ha, div_mul_cancel₀ m' hn']⟩).symm
    have hn'i : n' ^ i ≠ 0 := zpow_ne_zero i hn'
    let vec : Fin 3 → L := ![n' ^ i * 1, n' ^ i * u ^ i, n' ^ i * (u + 1) ^ i]
    have hli' : LinearIndependent K vec := by
      convert (hli u hu).map' (LinearMap.mulLeft K (n' ^ i))
        (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hn'i)) using 1
      ext k; fin_cases k <;> rfl
    have hspan_le : Submodule.span K (Set.range vec) ≤ W₂.submodule := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
      · simpa [vec] using (W₂.mem_submodule_iff hn'i).mpr (hf n' hn' ▸ hq₀'.symm ▸ hx₂)
      · have hsub := (W₂.mem_submodule_iff (zpow_ne_zero i hm')).mpr (hf m' hm' ▸ hq₁'.symm ▸ hy₂)
        rwa [← mul_div_cancel₀ m' hn', mul_zpow] at hsub
      · have hsub := (W₂.mem_submodule_iff (zpow_ne_zero i (hmn'.symm ▸ hl))).mpr
          (hf (m' + n') (hmn'.symm ▸ hl) ▸ hq₂'.symm ▸ hz₂)
        have hmn'_eq : n' * (u + 1) = m' + n' := by rw [mul_add, mul_one, mul_div_cancel₀ m' hn']
        rwa [← hmn'_eq, mul_zpow] at hsub
    have hle2 := Submodule.finrank_mono hspan_le
    rw [show Module.finrank K (Submodule.span K (Set.range vec)) = 3 by
      simpa using finrank_span_eq_card hli', hW₂dim] at hle2; omega

/-- Collinearity criterion for $\Phi_{-1}$ over arbitrary fields `K` and `L`. -/
theorem isOrthomorphism_phiInvPerm_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d : ℕ} (eV : (Fin (d + 1) → K) ≃ₗ[K] L) :
    (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism phiInvPerm ↔
      ∀ u : L, u ∉ Set.range (algebraMap K L) →
        LinearIndependent K ![(1 : L), u⁻¹, (u + 1)⁻¹] := by
  simpa [zpow_neg_one] using isOrthomorphism_zpow_iff eV (-1) phiInvPerm (fun v hv ↦ by simp)

/-- Collinearity criterion for $\Phi_i$: `phiPerm i hi` is an orthomorphism of `ℙ K L` iff
`1, u ^ i, (u + 1) ^ i` are `K`-linearly independent for all `u ∉ Set.range (algebraMap K L)`. -/
theorem isOrthomorphism_phiPerm_iff {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    {d : ℕ} (eV : (Fin (d + 1) → K) ≃ₗ[K] L) (i : ℤ) (hi : IsCoprime i (Nat.card L - 1 : ℤ)) :
    (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism (phiPerm i hi) ↔
      ∀ u : L, u ∉ Set.range (algebraMap K L) →
        LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i] :=
  isOrthomorphism_zpow_iff eV i (phiPerm i hi) (phiPerm_mk i hi)

/-- Frobenius / Moore-determinant criterion: over a finite field `K` (`q = Nat.card K`), for any
`y ∈ L \ K` and `z : L`, the triple `(1, y, z)` is `K`-linearly independent iff
`(z ^ q - z) ^ q * (y ^ q - y) ≠ (y ^ q - y) ^ q * (z ^ q - z)`. -/
theorem linearIndependent_one_pair_iff_pow_card
    {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    {y z : L} (hy : y ∉ Set.range (algebraMap K L)) :
    LinearIndependent K ![(1 : L), y, z] ↔
      (z ^ Nat.card K - z) ^ Nat.card K * (y ^ Nat.card K - y) ≠
        (y ^ Nat.card K - y) ^ Nat.card K * (z ^ Nat.card K - z) := by
  let _ : Fintype K := Fintype.ofFinite K
  set q := Nat.card K
  let φ := FiniteField.frobeniusAlgHom K L
  have hφ (x : L) : x ^ q = φ x := by
    rw [show q = Fintype.card K from Nat.card_eq_fintype_card]; rfl
  have hyq_ne : y ^ q - y ≠ 0 := sub_ne_zero.mpr (TauCeti.FiniteField.pow_natCard_ne hy)
  constructor
  · intro hli heq
    set β : L := (z ^ q - z) / (y ^ q - y)
    have hβq : β ^ q = β := by
      rw [div_pow, div_eq_div_iff (pow_ne_zero q hyq_ne) hyq_ne]; exact heq.trans (mul_comm _ _)
    obtain ⟨b, hb⟩ :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap β).mp hβq
    have hzq : z ^ q - z = b • (y ^ q - y) := by
      rw [Algebra.smul_def, hb, div_mul_cancel₀ _ hyq_ne]
    have hzy : (z - b • y) ^ q = z - b • y := by
      rw [hφ, map_sub, map_smul, ← hφ, ← hφ, sub_eq_iff_eq_add]
      have h1 : z ^ q = z + (b • y ^ q - b • y) := by rw [← smul_sub, ← hzq, add_sub_cancel]
      rw [h1]; ring
    obtain ⟨a, ha⟩ :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (z - b • y)).mp hzy
    apply Fintype.not_linearIndependent_iff.mpr ⟨![-a, -b, 1], ?_, ⟨2, one_ne_zero⟩⟩ hli
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_smul, one_smul]
    have ha' : a • (1 : L) = z - b • y := by rwa [Algebra.smul_def, mul_one]
    rw [ha']; abel
  · intro hne
    by_contra hdep
    obtain ⟨a, b, rfl⟩ := exists_eq_add_smul_of_not_linearIndependent hy hdep
    have hzq : (a • (1 : L) + b • y) ^ q - (a • (1 : L) + b • y) = b • (y ^ q - y) := by
      rw [hφ, map_add, map_smul, map_one, map_smul, ← hφ, smul_sub]; abel
    exact hne (by rw [hzq, hφ, map_smul, ← hφ, Algebra.smul_def, Algebra.smul_def]; ring)

private lemma zpow_notMem_range_algebraMap_of_isCoprime
    {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    {i : ℤ} (hi : IsCoprime i (Nat.card L - 1 : ℤ)) {u : L} (hu : u ∉ Set.range (algebraMap K L)) :
    u ^ i ∉ Set.range (algebraMap K L) := fun ⟨c, hc⟩ ↦ by
  have hu0 : u ≠ 0 := fun h ↦ hu ⟨0, by simp [h]⟩
  obtain ⟨a, b, hab⟩ := hi
  have hpow : u ^ (a * i) = u := by
    rw [eq_sub_of_add_eq hab, zpow_sub₀ hu0, zpow_one, mul_comm b, zpow_mul,
      zpow_card_sub_one_eq_one hu0, one_zpow, div_one]
  exact hu ⟨c ^ a, by rw [map_zpow₀, hc, ← zpow_mul, mul_comm i a, hpow]⟩

/-- Direct Frobenius characterization of `IsOrthomorphism (phiPerm i hi)` over finite fields. -/
theorem isOrthomorphism_phiPerm_iff_pow_card
    {K L : Type*} [Field K] [Finite K] [Field L] [Finite L] [Algebra K L]
    {d : ℕ} (eV : (Fin (d + 1) → K) ≃ₗ[K] L) (i : ℤ) (hi : IsCoprime i (Nat.card L - 1 : ℤ)) :
    (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism (phiPerm i hi) ↔
      ∀ u : L, u ∉ Set.range (algebraMap K L) →
        (((u + 1) ^ i) ^ Nat.card K - (u + 1) ^ i) ^ Nat.card K *
            ((u ^ i) ^ Nat.card K - u ^ i) ≠
          ((u ^ i) ^ Nat.card K - u ^ i) ^ Nat.card K *
            (((u + 1) ^ i) ^ Nat.card K - (u + 1) ^ i) := by
  rw [isOrthomorphism_phiPerm_iff]
  exact forall₂_congr fun _ hu ↦
    linearIndependent_one_pair_iff_pow_card (zpow_notMem_range_algebraMap_of_isCoprime hi hu)

/-! ### 4. Orthogoval Pairs of Even-Dimensional Projective Spaces (`\label{thm:lo-pg2k-fq}`) -/

private lemma two_le_natDegree_minpoly_of_notMem_range
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {u : L} (hu : u ∉ Set.range (algebraMap K L)) : 2 ≤ (minpoly K u).natDegree := by
  have hu_int : IsIntegral K u := Algebra.IsIntegral.isIntegral u
  have hpos : 0 < (minpoly K u).natDegree := minpoly.natDegree_pos hu_int
  have hne1 : (minpoly K u).natDegree ≠ 1 := by
    rw [← IntermediateField.adjoin.finrank hu_int, ne_eq,
      IntermediateField.finrank_adjoin_simple_eq_one_iff, IntermediateField.mem_bot]
    exact hu
  omega

/-- Over any field extension `L / K` of odd finite degree `2 * r + 1`, projective inversion
$\Phi_{-1}$ is an orthomorphism of $\mathrm{PG}(2r, K)$. -/
theorem isOrthomorphism_phiInvPerm_even {K L : Type*} [Field K] [Field L] [Algebra K L]
    {r : ℕ} (eV : (Fin (2 * r + 1) → K) ≃ₗ[K] L) :
    (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism phiInvPerm := by
  have : FiniteDimensional K L := Module.Finite.equiv eV
  rw [isOrthomorphism_phiInvPerm_iff]
  intro u hu; by_contra hdep
  have hu0 : u ≠ 0 := fun h ↦ hu ⟨0, by simp [h]⟩
  have hu1 : u + 1 ≠ 0 := fun h ↦ hu ⟨-1, by
    rw [map_neg, map_one]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  have hu_inv : u⁻¹ ∉ Set.range (algebraMap K L) := fun ⟨c, hc⟩ ↦
    hu ⟨c⁻¹, by rw [map_inv₀, hc, inv_inv]⟩
  obtain ⟨a, b, hinv⟩ := exists_eq_add_smul_of_not_linearIndependent hu_inv hdep
  set P : K[X] := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (a + b - 1) * Polynomial.X +
    Polynomial.C b
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have hc (k : ℕ) := congrArg (fun Q : K[X] ↦ Q.coeff k) h0
    have ha0 : a = 0 := by simpa [P, Polynomial.coeff_X, -map_sub, -map_add] using hc 2
    have hb0 : b = 0 := by simpa [P, Polynomial.coeff_X, -map_sub, -map_add] using hc 0
    have hc1 : a + b - 1 = 0 := by simpa [P, Polynomial.coeff_X, -map_sub, -map_add] using hc 1
    simp [ha0, hb0] at hc1
  have haeval : Polynomial.aeval u P = 0 := by
    have hmul : (a • (1 : L) + b • u⁻¹) * (u + 1) * u = u := by
      rw [← hinv, inv_mul_cancel₀ hu1, one_mul]
    rw [Algebra.smul_def, Algebra.smul_def] at hmul
    have hmul' : algebraMap K L a * (u ^ 2 + u) + algebraMap K L b * (u + 1) = u :=
      calc algebraMap K L a * (u ^ 2 + u) + algebraMap K L b * (u + 1)
        _ = algebraMap K L a * (u ^ 2 + u) + algebraMap K L b * (u + 1) * (u⁻¹ * u) := by
          rw [inv_mul_cancel₀ hu0, mul_one]
        _ = (algebraMap K L a * 1 + algebraMap K L b * u⁻¹) * (u + 1) * u := by ring
        _ = u := hmul
    simp only [P, map_add, map_sub, map_one, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    linear_combination hmul'
  have hPdeg : P.natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans <| max_le
      ((Polynomial.natDegree_add_le _ _).trans <| max_le (Polynomial.natDegree_C_mul_X_pow_le a 2)
        ((Polynomial.natDegree_C_mul_le (a + b - 1) Polynomial.X).trans (by simp))) (by simp)
  have hle2 := (Polynomial.natDegree_le_of_dvd (minpoly.dvd K u haeval) hP0).trans hPdeg
  have hge2 := two_le_natDegree_minpoly_of_notMem_range hu
  have heq2 : (minpoly K u).natDegree = 2 := by omega
  have hdvd_dim := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := K) u)
  have hfinL : Module.finrank K L = 2 * r + 1 := by
    simpa [Module.finrank_fin_fun] using eV.finrank_eq.symm
  rw [heq2, hfinL] at hdvd_dim; omega

/-- Finite-field specialization of `isOrthomorphism_phiInvPerm_even` for `phiPerm (-1) _`. -/
theorem isOrthomorphism_phiPerm_neg_one_even
    {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    {r : ℕ} (eV : (Fin (2 * r + 1) → K) ≃ₗ[K] L)
    (h : IsCoprime (-1 : ℤ) (Nat.card L - 1 : ℤ) := isCoprime_one_left.neg_left) :
    (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism (phiPerm (-1) h) := by
  rw [phiPerm_neg_one_eq_phiInvPerm h]; exact isOrthomorphism_phiInvPerm_even eV

/-- Pushforward of a `Finset` of mutually orthogoval projective spaces along `f : X ≃ Y`. -/
theorem ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv
    {K X Y : Type*} [DivisionRing K] {d n : ℕ} (f : X ≃ Y)
    {calS : Finset (ProjectiveSpaceOn K d X)} (hcard : calS.card = n)
    (hmut : ProjectiveSpaceOn.IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X))) :
    ∃ calT : Finset (ProjectiveSpaceOn K d Y), calT.card = n ∧
      ProjectiveSpaceOn.IsMutuallyOrthogoval (calT : Set (ProjectiveSpaceOn K d Y)) := by
  refine ⟨calS.map ⟨ProjectiveSpaceOn.map f, ProjectiveSpaceOn.map_injective f⟩,
    by simp [hcard], ?_⟩
  rw [ProjectiveSpaceOn.isMutuallyOrthogoval_iff]
  rintro _ h₁ _ h₂ hne
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at h₁ h₂
  obtain ⟨S₁, hS₁, rfl⟩ := h₁; obtain ⟨S₂, hS₂, rfl⟩ := h₂
  exact (ProjectiveSpaceOn.isOrthogoval_map_iff f).mpr
    (hmut hS₁ hS₂ fun h ↦ hne (congrArg (ProjectiveSpaceOn.map f) h))

/-- For every `1 ≤ r` and finite field `F`, there exists a `Finset` of `2` mutually orthogoval
even-dimensional projective spaces $\mathrm{PG}(2r, F)$ on `ℙ F (Fin (2 * r + 1) → F)`. -/
theorem exists_pair_isOrthogoval_pg_even {F : Type*} [Field F] [Finite F] {r : ℕ} (hr : 1 ≤ r) :
    ∃ calS : Finset (ProjectiveSpaceOn F (2 * r) (ℙ F (Fin (2 * r + 1) → F))),
      calS.card = 2 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F (2 * r) (ℙ F (Fin (2 * r + 1) → F)))) := by
  obtain ⟨L, _, _, _, hfin, _⟩ := exists_finite_field_extension F (m := 2 * r + 1) (by omega)
  let eV : (Fin (2 * r + 1) → F) ≃ₗ[F] L :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hfin])
  let S₀ := ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F L))
  obtain ⟨calS₀, hcard₀, -, hmut₀⟩ := S₀.exists_finset_isMutuallyOrthogoval_pow_smul_of_one_le
    (f := phiInvPerm) (n := 1) (by omega) fun i hi1 hi ↦ by
      obtain rfl : i = 1 := by omega
      rw [pow_one]; exact isOrthomorphism_phiInvPerm_even eV
  exact ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv
    (Projectivization.mapEquiv eV).symm hcard₀ hmut₀

/-- Point-set transport form of `exists_pair_isOrthogoval_pg_even` on any `X` equipped with
`eX : ℙ F (Fin (2 * r + 1) → F) ≃ X`. -/
theorem exists_pair_isOrthogoval_pg_even_on {F X : Type*} [Field F] [Finite F] {r : ℕ}
    (hr : 1 ≤ r) (eX : ℙ F (Fin (2 * r + 1) → F) ≃ X) :
    ∃ calS : Finset (ProjectiveSpaceOn F (2 * r) X), calS.card = 2 ∧
      ProjectiveSpaceOn.IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn F (2 * r) X)) := by
  obtain ⟨calS₀, hcard₀, hmut₀⟩ := exists_pair_isOrthogoval_pg_even (F := F) hr
  exact ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv eX hcard₀ hmut₀

/-- Specialization of `exists_pair_isOrthogoval_pg_even` to `GaloisField p e`. -/
theorem exists_pair_isOrthogoval_pg_even_galoisField (p : ℕ) [Fact p.Prime] (e : ℕ) {r : ℕ}
    (hr : 1 ≤ r) :
    ∃ calS : Finset (ProjectiveSpaceOn (GaloisField p e) (2 * r)
        (ℙ (GaloisField p e) (Fin (2 * r + 1) → GaloisField p e))),
      calS.card = 2 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn (GaloisField p e) (2 * r)
          (ℙ (GaloisField p e) (Fin (2 * r + 1) → GaloisField p e)))) :=
  exists_pair_isOrthogoval_pg_even (F := GaloisField p e) hr

/-! ### 5. Power-Map Orthomorphisms $\Phi_w$ (`\label{thm:more-orthomorphisms}`) -/

private lemma exists_eq_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ {w : ℕ}, 1 ≤ w → ∃ t m : ℕ, w = p ^ t * m ∧ ¬ p ∣ m := by
  intro w; induction w using Nat.strongRecOn with | ind w ih =>
  intro hw
  by_cases hdvd : p ∣ w
  · obtain ⟨w', rfl⟩ := hdvd
    have hw'1 : 1 ≤ w' := by rcases eq_or_ne w' 0 with rfl | _ <;> [simp at hw; omega]
    obtain ⟨t, m, rfl, hm⟩ := ih w' (lt_mul_of_one_lt_left (by omega) hp.one_lt) hw'1
    exact ⟨t + 1, m, by rw [pow_succ', mul_assoc], hm⟩
  · exact ⟨0, w, by simp, hdvd⟩

private lemma poly_add_one_pow_sub_ne_zero {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {w : ℕ} (hw2 : 2 ≤ w) (hw_npow : ∀ k : ℕ, w ≠ p ^ k) (e₀ f₀ : F) :
    ((Polynomial.X + 1 : F[X]) ^ w - Polynomial.C e₀ * Polynomial.X ^ w - Polynomial.C f₀) ≠ 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, m, rfl, hm⟩ := exists_eq_pow_mul_not_dvd hp (by omega : 1 ≤ w)
  have hm2 : 2 ≤ m := by
    have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hw2
    have hm1 : m ≠ 1 := fun h ↦ hw_npow t (by simp [h])
    omega
  have hpt_pos : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
  have hpt_lt : p ^ t < p ^ t * m := lt_mul_of_one_lt_right (by omega) (by omega)
  have hexpand : ((Polynomial.X + 1 : F[X]) ^ (p ^ t * m)).coeff (p ^ t) = (m : F) := by
    rw [pow_mul, add_pow_char_pow, one_pow,
      Commute.add_pow (Commute.one_right (Polynomial.X ^ p ^ t : F[X])) m]
    change Polynomial.lcoeff F (p ^ t) _ = _
    rw [map_sum]; simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (((Polynomial.X ^ p ^ t : F[X]) ^ k * 1 ^ (m - k) * (m.choose k : F[X])).coeff (p ^ t)) =
          if k = 1 then (m : F) else 0 := fun k _ ↦ by
      rw [one_pow, mul_one, ← pow_mul, ← Polynomial.C_eq_natCast, mul_comm,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rcases eq_or_ne k 1 with rfl | hk
      · simp
      · have hne : p ^ t ≠ p ^ t * k := fun h ↦
          hk (Nat.eq_of_mul_eq_mul_left (by omega : 0 < p ^ t) (by simpa using h)).symm
        simp [hk, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
  intro hzero
  have hc := congrArg (fun Q : F[X] ↦ Q.coeff (p ^ t)) hzero
  simp only [Polynomial.coeff_sub, hexpand, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h hpt_lt.ne, mul_zero, sub_zero, Polynomial.coeff_C,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : p ^ t ≠ 0), Polynomial.coeff_zero] at hc
  exact hm ((CharP.cast_eq_zero_iff F p m).mp hc)

private lemma finrank_eq_of_coprime_factorial {F L : Type*} [Field F] [Field L] [Algebra F L]
    {r w : ℕ} (eV : (Fin ((r - 1) + 1) → F) ≃ₗ[F] L) (hw2 : 2 ≤ w)
    (hr_cop : r.Coprime w.factorial) : Module.finrank F L = r := by
  have hr1 : 1 ≤ r := by
    rcases eq_or_ne r 0 with rfl | _
    · have hwfac : 2 ≤ w.factorial := (Nat.factorial_le hw2).trans' (by decide)
      have h1 : w.factorial = 1 := by simpa using hr_cop
      omega
    · omega
  have h := eV.finrank_eq.symm; rwa [Module.finrank_fin_fun, Nat.sub_add_cancel hr1] at h

/-- Converts `w.Coprime (Nat.card F ^ r - 1)` into `IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)`
when `eV : (Fin ((r - 1) + 1) → F) ≃ₗ[F] L` and `r.Coprime w.factorial` (`2 ≤ w`). -/
theorem isCoprime_phiPerm_of_coprime_factorial
    {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]
    {r w : ℕ} (eV : (Fin ((r - 1) + 1) → F) ≃ₗ[F] L)
    (hw2 : 2 ≤ w) (hw_cop : w.Coprime (Nat.card F ^ r - 1)) (hr_cop : r.Coprime w.factorial) :
    IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ) := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := L),
    finrank_eq_of_coprime_factorial eV hw2 hr_cop, ← Int.ofNat_one,
    ← Int.ofNat_sub (Nat.one_le_pow r _ Finite.card_pos)]
  exact Nat.isCoprime_iff_coprime.mpr hw_cop

/-- Over a finite field `F` of characteristic `p`, if `2 ≤ w`, `w` is coprime to
`Nat.card F ^ r - 1`, `r` is coprime to `w!`, and `w` is not a power of `p`, then $\Phi_w$
(`phiPerm (w : ℤ) hw`) is an orthomorphism on $\mathrm{PG}(r - 1, F)$. -/
theorem isOrthomorphism_phiPerm_of_coprime_factorial
    {F L : Type*} [Field F] [Finite F] {p : ℕ} [CharP F p] [Fact p.Prime]
    [Field L] [Finite L] [Algebra F L] {r w : ℕ} (eV : (Fin ((r - 1) + 1) → F) ≃ₗ[F] L)
    (hw2 : 2 ≤ w) (hw_cop : w.Coprime (Nat.card F ^ r - 1))
    (hr_cop : r.Coprime w.factorial) (hw_npow : ∀ k : ℕ, w ≠ p ^ k)
    (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ) :=
      isCoprime_phiPerm_of_coprime_factorial eV hw2 hw_cop hr_cop) :
    (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F L))).IsOrthomorphism
      (phiPerm (w : ℤ) hw) := by
  have hfinL := finrank_eq_of_coprime_factorial eV hw2 hr_cop
  rw [isOrthomorphism_phiPerm_iff]
  intro u hu; by_contra hdep
  obtain ⟨f₀, e₀, hu1⟩ := exists_eq_add_smul_of_not_linearIndependent
    (zpow_notMem_range_algebraMap_of_isCoprime hw hu) hdep
  simp only [zpow_natCast] at hu1
  set P : F[X] := (Polynomial.X + 1) ^ w - Polynomial.C e₀ * Polynomial.X ^ w - Polynomial.C f₀
  have hP0 : P ≠ 0 := poly_add_one_pow_sub_ne_zero hw2 hw_npow e₀ f₀
  have haeval : Polynomial.aeval u P = 0 := by
    simp only [P, map_sub, map_pow, map_add, map_one, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C]
    rw [Algebra.smul_def, mul_one, Algebra.smul_def] at hu1; rw [hu1]; ring
  have hPdeg : P.natDegree ≤ w := by
    have hX1 : (Polynomial.X + 1 : F[X]).natDegree ≤ 1 := by compute_degree!
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_sub_le _ _).trans <| max_le
      (Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left w hX1).trans_eq (mul_one w)))
      (Polynomial.natDegree_C_mul_X_pow_le e₀ w)
  have hu_int : IsIntegral F u := Algebra.IsIntegral.isIntegral u
  have hdu_le := (Polynomial.natDegree_le_of_dvd (minpoly.dvd F u haeval) hP0).trans hPdeg
  have hdu_ge := two_le_natDegree_minpoly_of_notMem_range hu
  have hdvd_one : (minpoly F u).natDegree ∣ 1 :=
    hr_cop.gcd_eq_one ▸ Nat.dvd_gcd (hfinL ▸ minpoly.degree_dvd hu_int)
      (Nat.dvd_factorial (by omega) hdu_le)
  have hle1 := Nat.le_of_dvd one_pos hdvd_one
  omega

/-! ### 6. Arbitrarily Large Sets of Mutually Orthogoval $\mathrm{PG}(r - 1, F)$
(`\label{th:arb-large-pg}`) -/

private lemma exists_odd_prime_dvd_succ_of_not_pow_two {q : ℕ} (hq : ∀ k : ℕ, q + 1 ≠ 2 ^ k) :
    ∃ s : ℕ, s.Prime ∧ 3 ≤ s ∧ s ∣ q + 1 := by
  obtain ⟨t, m, hm_eq, hm_odd⟩ := exists_eq_pow_mul_not_dvd Nat.prime_two (by omega : 1 ≤ q + 1)
  have hm_ne1 : m ≠ 1 := fun h1 ↦ hq t (by simpa [h1] using hm_eq)
  have hs_prime : m.minFac.Prime := Nat.minFac_prime hm_ne1
  have hs_dvd_m : m.minFac ∣ m := Nat.minFac_dvd m
  have hs_ne2 : m.minFac ≠ 2 := fun h2 ↦ hm_odd (h2 ▸ hs_dvd_m)
  have hs_ge2 := hs_prime.two_le
  exact ⟨m.minFac, hs_prime, by omega, hm_eq ▸ dvd_mul_of_dvd_right hs_dvd_m (2 ^ t)⟩

private lemma coprime_pow_sub_one_of_odd_prime_dvd_succ {q s r : ℕ} (hq1 : 1 ≤ q)
    (hs_prime : s.Prime) (hs3 : 3 ≤ s) (hs_dvd : s ∣ q + 1) (hr_odd : Odd r) :
    s.Coprime (q ^ r - 1) := by
  rw [hs_prime.coprime_iff_not_dvd]; intro hdvd
  have hq_zmod : (q : ZMod s) = -1 := by
    have h0 : ((q + 1 : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff (q + 1) s).mpr hs_dvd
    rw [Nat.cast_add, Nat.cast_one] at h0; exact eq_neg_of_add_eq_zero_left h0
  have hsub_zmod : ((q ^ r - 1 : ℕ) : ZMod s) = 0 :=
    (ZMod.natCast_eq_zero_iff (q ^ r - 1) s).mpr hdvd
  rw [Nat.cast_sub (Nat.one_le_pow r q hq1), Nat.cast_pow, hq_zmod, hr_odd.neg_one_pow,
    Nat.cast_one] at hsub_zmod
  have h2_zmod : ((2 : ℕ) : ZMod s) = 0 := by
    simpa using neg_eq_zero.mp (show -(2 : ZMod s) = 0 by linear_combination hsub_zmod)
  have hs_le2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 s).mp h2_zmod)
  omega

/-- Over any finite field `F` for which `Nat.card F + 1` is not a power of `2`, and for every
`1 ≤ n`, there exists `r ≥ 2` and a `Finset` of `n` mutually orthogoval projective spaces
$\mathrm{PG}(r - 1, F)$ on `ℙ F (Fin r → F)`. -/
theorem exists_isMutuallyOrthogoval_pg_arbitrarily_large {F : Type*} [Field F] [Finite F]
    (hq : ∀ k : ℕ, Nat.card F + 1 ≠ 2 ^ k) {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : ℕ, 2 ≤ r ∧ ∃ calS : Finset (ProjectiveSpaceOn F (r - 1) (ℙ F (Fin r → F))),
      calS.card = n ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F (r - 1) (ℙ F (Fin r → F)))) := by
  let p := ringChar F; have _ : CharP F p := ringChar.charP F
  have hp : p.Prime := CharP.char_is_prime F p; have _ : Fact p.Prime := ⟨hp⟩
  set q := Nat.card F
  obtain ⟨s, hs_prime, hs3, hs_dvd⟩ := exists_odd_prime_dvd_succ_of_not_pow_two hq
  have hsp : s ≠ p := fun h_eq ↦ by
    let _ : Fintype F := Fintype.ofFinite F
    obtain ⟨e, -, hcardF⟩ := FiniteField.card F p
    have hp_dvd_q : p ∣ q := by
      rw [show q = Fintype.card F from Nat.card_eq_fintype_card, hcardF]
      exact dvd_pow_self p e.ne_zero
    have hsub1 : p ∣ (q + 1) - q := Nat.dvd_sub (h_eq ▸ hs_dvd) hp_dvd_q
    rw [Nat.add_sub_cancel_left] at hsub1; exact hp.not_dvd_one hsub1
  obtain ⟨r, hr_gt, hr_prime⟩ := Nat.exists_infinite_primes (s ^ n + 1)
  have hsn_ge3 : 3 ≤ s ^ n :=
    (show 3 ≤ s ^ 1 by rw [pow_one]; exact hs3).trans (Nat.pow_le_pow_right (by omega) hn)
  have hr2 : 2 ≤ r := by omega
  have hs_cop := coprime_pow_sub_one_of_odd_prime_dvd_succ Finite.card_pos hs_prime hs3 hs_dvd
    (hr_prime.odd_of_ne_two (by omega))
  obtain ⟨L, _, _, _, hfinL, hcardL⟩ := exists_finite_field_extension F (m := r) (by omega)
  let eV : (Fin ((r - 1) + 1) → F) ≃ₗ[F] L :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, Nat.sub_add_cancel (by omega),
      hfinL])
  let eVr : (Fin r → F) ≃ₗ[F] L := LinearEquiv.ofFinrankEq _ _ (by simp [hfinL])
  have hs_icop : IsCoprime (s : ℤ) (Nat.card L - 1 : ℤ) := by
    rw [hcardL, ← Int.ofNat_one, ← Int.ofNat_sub (Nat.one_le_pow r q Finite.card_pos)]
    exact Nat.isCoprime_iff_coprime.mpr hs_cop
  let S₀ := ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F L))
  obtain ⟨calS₀, hcard₀, -, hmut₀⟩ := S₀.exists_finset_isMutuallyOrthogoval_pow_smul_of_one_le
    (f := phiPerm (s : ℤ) hs_icop) (n := n - 1) (by omega) fun i hi1 hi ↦ by
      have hsi_cop : IsCoprime ((s ^ i : ℕ) : ℤ) (Nat.card L - 1 : ℤ) := by
        simpa using hs_icop.pow_left (m := i)
      rw [(phiPerm_pow (s : ℤ) hs_icop i).trans (phiPerm_congr (by push_cast; rfl) _ hsi_cop)]
      have hsi2 : 2 ≤ s ^ i :=
        (show 2 ≤ s ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right (by omega) hi1)
      have hsi_lt_r : s ^ i < r :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (hi.trans (Nat.sub_le n 1)))
          (lt_of_lt_of_le (Nat.lt_succ_self (s ^ n)) hr_gt)
      have hr_cop_fac : r.Coprime (s ^ i).factorial := by
        rw [hr_prime.coprime_iff_not_dvd, hr_prime.dvd_factorial]; omega
      have hsi_npow : ∀ k : ℕ, s ^ i ≠ p ^ k := fun k h_eq ↦ by
        rcases (Nat.dvd_prime hp).mp
            (hs_prime.dvd_of_dvd_pow (h_eq ▸ dvd_pow_self s (by omega))) with hs1 | hseq
        · exact hs_prime.ne_one hs1
        · exact hsp hseq
      exact isOrthomorphism_phiPerm_of_coprime_factorial eV hsi2 (hs_cop.pow_left i)
        hr_cop_fac hsi_npow hsi_cop
  obtain ⟨calS, hcardS, hmutS⟩ := ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv
    (Projectivization.mapEquiv eVr).symm (by omega : calS₀.card = n) hmut₀
  exact ⟨r, hr2, calS, hcardS, hmutS⟩

/-- Point-set transport form of `exists_isMutuallyOrthogoval_pg_arbitrarily_large`: there exists
`r ≥ 2` such that on every point set `X` equipped with `ℙ F (Fin r → F) ≃ X`, there is a
`Finset` of `n` mutually orthogoval `ProjectiveSpaceOn F (r - 1) X` structures. -/
theorem exists_isMutuallyOrthogoval_pg_arbitrarily_large_on {F : Type*} [Field F] [Finite F]
    (hq : ∀ k : ℕ, Nat.card F + 1 ≠ 2 ^ k) {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ {X : Type*}, (ℙ F (Fin r → F) ≃ X) →
      ∃ calS : Finset (ProjectiveSpaceOn F (r - 1) X),
        calS.card = n ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F (r - 1) X)) := by
  obtain ⟨r, hr2, calS₀, hcard₀, hmut₀⟩ := exists_isMutuallyOrthogoval_pg_arbitrarily_large hq hn
  exact ⟨r, hr2, fun eX ↦
    ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv eX hcard₀ hmut₀⟩

end Papers.arxiv_2403_12860

end
