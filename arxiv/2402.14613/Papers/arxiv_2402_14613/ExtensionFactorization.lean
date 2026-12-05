module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Kölsch, Lucas Krompholz, Gohar M.
   Kyureghyan, "Factorization and irreducibility of composed products", arXiv:2402.14613 (v1),
   https://arxiv.org/abs/2402.14613v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14613.Factorization

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.MinpolyOrbit
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Intermediate-Field Frobenius Factorization of Composed Products

This module formalizes Subsections 2.1–2.2 (lines 324–388) of Kölsch, Krompholz, and Kyureghyan
(*Factorization and irreducibility of composed products*, `arXiv:2402.14613v1`): Lemma 2.8,
Theorem 2.9, and Corollary 2.10.

## Main declarations

- `Papers.arxiv_2402_14613.frobCoeffMap`, `minpoly_frobeniusPow_factorization`,
  `irreducible_iff_exists_frobenius_factorization`: Lemma 2.8.
- `Papers.arxiv_2402_14613.frobInclusionHom`,
  `composedProduct_map_frobeniusPow_mul_eq_prod`,
  `satisfiesConjugateCancellation_roots_iff_frobeniusPow_mul_irreducible`,
  `cor210_frobeniusPow_factorization`: Theorem 2.9 and
  Corollary 2.10.

## Formalization Notes

None in this module.
-/

public section

open scoped IntermediateField Polynomial
open Polynomial

namespace Papers.arxiv_2402_14613

/-! ### 1. Intermediate-Field Frobenius Factorization (Lemma 2.8) -/

section FrobeniusSubfieldFactorization

private lemma exists_root_of_deg_pos {F K : Type*} [Field F] [Field K] [Algebra F K]
    [IsAlgClosed K] {f : F[X]} (hf0 : f ≠ 0) (hfdeg : 0 < f.natDegree) :
    ∃ α : K, α ∈ (f.map (algebraMap F K)).roots := by
  have hdeg : (f.map (algebraMap F K)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hf0), Polynomial.natDegree_map]
    exact_mod_cast hfdeg.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map (algebraMap F K)) hdeg
  exact ⟨α, (Polynomial.mem_roots (Polynomial.map_ne_zero hf0)).mpr hα⟩

private lemma pairwise_isCoprime_X_sub_C_of_injOn {K ι : Type*} [Field K]
    {s : Set ι} {f : ι → K} (hinj : Set.InjOn f s) :
    s.Pairwise (fun i j ↦ IsCoprime (Polynomial.X - Polynomial.C (f i))
      (Polynomial.X - Polynomial.C (f j))) := fun i hi j hj hne ↦
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hdvd ↦ hne (hinj hi hj (by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hdvd; exact hdvd))

private lemma pairwise_isCoprime_monic_irreducible_of_injOn {R ι : Type*} [Field R]
    {s : Set ι} {f : ι → R[X]} (hinj : Set.InjOn f s)
    (hmon : ∀ i ∈ s, (f i).Monic) (hirr : ∀ i ∈ s, Irreducible (f i)) :
    s.Pairwise (fun i j ↦ IsCoprime (f i) (f j)) := fun i hi j hj hne ↦
  (hirr i hi).coprime_iff_not_dvd.mpr fun hdvd ↦ hne (hinj hi hj
    (Polynomial.eq_of_monic_of_associated (hmon i hi) (hmon j hj)
      ((hirr i hi).associated_of_dvd (hirr j hj) hdvd)))

private lemma natDegree_prod_X_sub_C {K : Type*} [Field K] (d : ℕ) (f : ℕ → K) :
    (∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (f j))).natDegree = d := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]; simp

private noncomputable def frobIntermediateEnd
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] (k : ℕ) :
    ↥(IntermediateField.frobeniusPow F K k) →+* ↥(IntermediateField.frobeniusPow F K k) where
  toFun x := ⟨(x : K) ^ Nat.card F, pow_mem x.2 (Nat.card F)⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := Subtype.ext (mul_pow _ _ _)
  map_zero' := Subtype.ext (zero_pow Finite.card_pos.ne')
  map_add' x y := Subtype.ext (by
    let _ : Fintype F := Fintype.ofFinite F
    simpa [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
      (FiniteField.frobeniusAlgHom F K).map_add (x : K) (y : K))

/-- The `μ`-th `|F|`-power Frobenius coefficient endomorphism on polynomials over
`IntermediateField.frobeniusPow F K k`. -/
noncomputable def frobCoeffMap
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] (k μ : ℕ) :
    (↥(IntermediateField.frobeniusPow F K k))[X] →+*
      (↥(IntermediateField.frobeniusPow F K k))[X] :=
  Polynomial.mapRingHom (frobIntermediateEnd F K k ^ μ)

@[simp]
theorem frobCoeffMap_coeff
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] (k μ j : ℕ)
    (p : (↥(IntermediateField.frobeniusPow F K k))[X]) :
    ((frobCoeffMap F K k μ p).coeff j : K) = (p.coeff j : K) ^ Nat.card F ^ μ := by
  rw [frobCoeffMap, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  induction μ with
  | zero => simp
  | succ μ ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, pow_succ, pow_mul]
    exact congrArg (· ^ Nat.card F) ih

@[simp]
theorem frobCoeffMap_natDegree
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] (k μ : ℕ)
    (p : (↥(IntermediateField.frobeniusPow F K k))[X]) :
    (frobCoeffMap F K k μ p).natDegree = p.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (frobIntermediateEnd F K k ^ μ).injective p

theorem frobCoeffMap_monic
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] (k μ : ℕ)
    {p : (↥(IntermediateField.frobeniusPow F K k))[X]} (hp : p.Monic) :
    (frobCoeffMap F K k μ p).Monic :=
  hp.map _

@[simp]
theorem frobCoeffMap_zero_exp
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] (k : ℕ)
    (p : (↥(IntermediateField.frobeniusPow F K k))[X]) :
    frobCoeffMap F K k 0 p = p := by
  ext j; simp [frobCoeffMap_coeff]

@[simp]
theorem frobCoeffMap_add_exp
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] (k μ₁ μ₂ : ℕ)
    (p : (↥(IntermediateField.frobeniusPow F K k))[X]) :
    frobCoeffMap F K k (μ₁ + μ₂) p =
      frobCoeffMap F K k μ₁ (frobCoeffMap F K k μ₂ p) := by
  ext j
  simp only [frobCoeffMap_coeff, pow_add, pow_mul]; rw [← pow_mul, ← pow_mul, mul_comm]

theorem frobCoeffMap_eq_of_modEq
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] (k : ℕ) {μ₁ μ₂ : ℕ}
    (hmod : μ₁ ≡ μ₂ [MOD k]) (p : (↥(IntermediateField.frobeniusPow F K k))[X]) :
    frobCoeffMap F K k μ₁ p = frobCoeffMap F K k μ₂ p := by
  ext j
  have hfix := IntermediateField.mem_frobeniusPow.mp (p.coeff j).2
  have hpow : ∀ s : ℕ, (p.coeff j : K) ^ Nat.card F ^ (k * s) = (p.coeff j : K) := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hfix]
  wlog hle : μ₁ ≤ μ₂ generalizing μ₁ μ₂
  · exact (this hmod.symm (Nat.le_of_not_le hle)).symm
  obtain ⟨s, _⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
  rw [frobCoeffMap_coeff, frobCoeffMap_coeff, show μ₂ = k * s + μ₁ by omega, pow_add, pow_mul,
    hpow s]

theorem frobCoeffMap_irreducible_iff
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] {k : ℕ} (hk : 0 < k) (μ : ℕ)
    (p : (↥(IntermediateField.frobeniusPow F K k))[X]) :
    Irreducible (frobCoeffMap F K k μ p) ↔ Irreducible p := by
  have hinv : ∀ ν q, frobCoeffMap F K k (k - ν % k) (frobCoeffMap F K k ν q) = q := fun ν q ↦ by
    rw [← frobCoeffMap_add_exp, frobCoeffMap_eq_of_modEq F K k (μ₂ := 0), frobCoeffMap_zero_exp]
    rw [Nat.ModEq, Nat.zero_mod, ← Nat.add_mod_mod, Nat.sub_add_cancel (Nat.mod_lt ν hk).le,
      Nat.mod_self]
  have hinv' : ∀ q, frobCoeffMap F K k μ (frobCoeffMap F K k (k - μ % k) q) = q := fun q ↦ by
    rw [← frobCoeffMap_add_exp, add_comm, frobCoeffMap_add_exp, hinv]
  refine ⟨fun hirr ↦ ⟨fun hu ↦ hirr.not_isUnit (hu.map _), fun a b hab ↦ ?_⟩,
    fun hirr ↦ ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩⟩
  · have hmap : frobCoeffMap F K k μ p = frobCoeffMap F K k μ a * frobCoeffMap F K k μ b := by
      rw [← map_mul]; exact congrArg (frobCoeffMap F K k μ) hab
    rcases hirr.isUnit_or_isUnit hmap with ha | hb
    · left; have h := ha.map (frobCoeffMap F K k (k - μ % k)); rwa [hinv] at h
    · right; have h := hb.map (frobCoeffMap F K k (k - μ % k)); rwa [hinv] at h
  · have h := hu.map (frobCoeffMap F K k (k - μ % k)); rw [hinv] at h; exact hirr.not_isUnit h
  · have hmap : p = frobCoeffMap F K k (k - μ % k) a * frobCoeffMap F K k (k - μ % k) b := by
      rw [← map_mul, ← hab, hinv]
    rcases hirr.isUnit_or_isUnit hmap with ha | hb
    · left; have h := ha.map (frobCoeffMap F K k μ); rwa [hinv'] at h
    · right; have h := hb.map (frobCoeffMap F K k μ); rwa [hinv'] at h

private lemma map_frobCoeffMap_val
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (k μ : ℕ)
    (p : (↥(IntermediateField.frobeniusPow F K k))[X]) :
    (frobCoeffMap F K k μ p).map (IntermediateField.frobeniusPow F K k).val.toRingHom =
      (p.map (IntermediateField.frobeniusPow F K k).val.toRingHom).map
        (frobZPow F K (μ : ℤ)).toRingHom := by
  ext j; simp [frobCoeffMap_coeff, frobZPow_natCast]

private lemma frobCoeffMap_map_algebraMap
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] (k μ : ℕ) (f : F[X]) :
    frobCoeffMap F K k μ (f.map (algebraMap F ↥(IntermediateField.frobeniusPow F K k))) =
      f.map (algebraMap F ↥(IntermediateField.frobeniusPow F K k)) := by
  let _ : Fintype F := Fintype.ofFinite F
  ext j
  simp only [frobCoeffMap_coeff, Polynomial.coeff_map]
  have h1 :
      ((algebraMap F ↥(IntermediateField.frobeniusPow F K k) (f.coeff j) : K)) ^ Nat.card F =
        (algebraMap F ↥(IntermediateField.frobeniusPow F K k) (f.coeff j) : K) := by
    change (algebraMap F K (f.coeff j)) ^ Nat.card F = algebraMap F K (f.coeff j)
    rw [Nat.card_eq_fintype_card, ← map_pow, FiniteField.pow_card]
  induction μ with
  | zero => simp
  | succ μ ih => rw [pow_succ, pow_mul, ih, h1]

private lemma injOn_frob_step_mod_dk
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {α : K} (hα : α ∈ primitiveElements F K (d * k)) (μ : ℕ) :
    Set.InjOn (fun j : ℕ ↦ α ^ Nat.card F ^ (k * j + μ)) (Finset.range d : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ hij
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only at hij
  rw [← frobZPow_natCast, ← frobZPow_natCast, frobZPow_eq_iff_modEq (Nat.mul_pos hd hk) hα] at hij
  have hdvd : ((d * k : ℕ) : ℤ) ∣ ((k * j₁ + μ : ℕ) : ℤ) - ((k * j₂ + μ : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mp hij.symm
  push_cast at hdvd
  have hd_dvd := (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hk.ne')).mp
    (by convert hdvd using 1 <;> ring : (k : ℤ) * (d : ℤ) ∣ (k : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ)))
  exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd_dvd).symm).eq_of_lt_of_lt hj₁ hj₂

private lemma injOn_frobCoeffMap_of_adjoin_eq
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {d k : ℕ} (hk : 0 < k)
    {f₀ : (↥(IntermediateField.frobeniusPow F K k))[X]}
    (hgen : IntermediateField.adjoin F {x : K | ∃ j < d, x = (f₀.coeff j : K)} =
      IntermediateField.frobeniusPow F K k) :
    Set.InjOn (fun μ : ℕ ↦ frobCoeffMap F K k μ f₀) (Finset.range k : Set ℕ) := by
  intro μ₁ hμ₁ μ₂ hμ₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hμ₁ hμ₂; dsimp only at heq
  wlog hle : μ₁ ≤ μ₂ generalizing μ₁ μ₂
  · exact (this hμ₂ hμ₁ heq.symm (Nat.le_of_not_le hle)).symm
  by_contra hne
  have hs_pos : 0 < μ₂ - μ₁ := by omega
  have hfix : frobCoeffMap F K k (μ₂ - μ₁) f₀ = f₀ := by
    have h1 := congrArg (frobCoeffMap F K k (k - μ₁)) heq
    rw [← frobCoeffMap_add_exp, ← frobCoeffMap_add_exp,
      frobCoeffMap_eq_of_modEq F K k (μ₂ := 0)
        (by rw [Nat.sub_add_cancel hμ₁.le]; exact Nat.mod_self k),
      frobCoeffMap_zero_exp,
      frobCoeffMap_eq_of_modEq F K k (μ₂ := μ₂ - μ₁)
        (by rw [Nat.ModEq, show k - μ₁ + μ₂ = k + (μ₂ - μ₁) by omega, Nat.add_mod_left])] at h1
    exact h1.symm
  have hE_le : IntermediateField.frobeniusPow F K k ≤
      IntermediateField.frobeniusPow F K (μ₂ - μ₁) := by
    rw [← hgen]; refine IntermediateField.adjoin_le_iff.mpr fun x ⟨j, _, hx⟩ ↦ ?_
    rw [hx, SetLike.mem_coe, IntermediateField.mem_frobeniusPow, ← frobCoeffMap_coeff, hfix]
  have hfd_s := finiteDimensional_frobeniusPow_of_pos F K hs_pos
  have hfin := finrank_le_of_intermediateField_le hE_le
  rw [finrank_frobeniusPow_eq hk, finrank_frobeniusPow_eq hs_pos] at hfin; omega

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

/-- **Lemma 2.8 (, explicit root form)**: for
`α ∈ primitiveElements F K (d * k)` (`0 < d`, `0 < k`), `E := IntermediateField.frobeniusPow F K k`,
and `f₀ := minpoly E α`, `f₀` splits as `∏ j < d, (X - C (α^{q^{kj}}))`,
`(minpoly F α).map (algebraMap F E) = ∏ μ < k, frobCoeffMap F K k μ f₀`, and every irreducible
divisor in `E[X]` has degree `d` and is associated to a unique `frobCoeffMap F K k μ f₀`. -/
theorem minpoly_frobeniusPow_factorization
    {d k : ℕ} (hd : 0 < d) (hk : 0 < k) {α : K} (hα : α ∈ primitiveElements F K (d * k)) :
    let E := IntermediateField.frobeniusPow F K k
    let f₀ := minpoly E α
    f₀.map E.val.toRingHom =
        ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (α ^ Nat.card F ^ (k * j))) ∧
      (minpoly F α).map (algebraMap F E) =
        ∏ μ ∈ Finset.range k, frobCoeffMap F K k μ f₀ ∧
      (∀ p : E[X], Irreducible p → p ∣ (minpoly F α).map (algebraMap F E) →
        p.natDegree = d ∧
          ∃! μ : ℕ, μ < k ∧ Associated p (frobCoeffMap F K k μ f₀)) ∧
      (∀ g : E[X], g.Monic → g.natDegree = d →
        g ∣ (minpoly F α).map (algebraMap F E) → Irreducible g) := by
  dsimp only; set E := IntermediateField.frobeniusPow F K k; set f₀ := minpoly E α
  have hdk : 0 < d * k := Nat.mul_pos hd hk
  have hintF := (Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral
  have hintE : IsIntegral E α := hintF.tower_top
  have hEα_eq : (IntermediateField.adjoin E ({α} : Set K)).restrictScalars F =
      IntermediateField.frobeniusPow F K (d * k) := by
    let M : IntermediateField E K :=
      { (IntermediateField.frobeniusPow F K (d * k)).toSubfield with
        algebraMap_mem' := fun c ↦
          IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_left k d) c.2 }
    have hle1 : IntermediateField.adjoin E ({α} : Set K) ≤ M :=
      IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (mem_primitiveElements.mp hα).1)
    refine le_antisymm hle1 ?_
    rw [← (mem_primitiveElements.mp hα).2]
    exact IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self E α))
  have hfdE := finiteDimensional_frobeniusPow_of_pos F K hk
  have hfdEα := IntermediateField.adjoin.finiteDimensional hintE
  have hdeg_f₀ : f₀.natDegree = d := by
    have _ : IsScalarTower F ↥E ↥(IntermediateField.adjoin E ({α} : Set K)) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have htower := Module.finrank_mul_finrank F ↥E ↥(IntermediateField.adjoin E ({α} : Set K))
    have hfin_tot : Module.finrank F ↥(IntermediateField.adjoin E ({α} : Set K)) = d * k := by
      have heq := congrArg (fun M : IntermediateField F K ↦ Module.finrank F ↥M) hEα_eq
      rwa [finrank_frobeniusPow_eq hdk] at heq
    rw [finrank_frobeniusPow_eq hk, IntermediateField.adjoin.finrank hintE, hfin_tot,
      mul_comm d k] at htower
    exact Nat.eq_of_mul_eq_mul_left hk htower
  have hf₀_map : f₀.map E.val.toRingHom =
      ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (α ^ Nat.card F ^ (k * j))) := by
    set R := ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (α ^ Nat.card F ^ (k * j)))
    have hR_dvd : R ∣ f₀.map E.val.toRingHom := by
      refine Finset.prod_dvd_of_coprime
        (pairwise_isCoprime_X_sub_C_of_injOn (by simpa using injOn_frob_step_mod_dk hd hk hα 0))
        fun j _ ↦ ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map]
      change Polynomial.aeval (α ^ Nat.card F ^ (k * j)) f₀ = 0
      let σ : K ≃ₐ[E] K :=
        { toRingEquiv := (frobZPow F K ((k * j : ℕ) : ℤ)).toRingEquiv
          commutes' := fun c ↦ by
            change frobZPow F K ((k * j : ℕ) : ℤ) (c : K) = (c : K); rw [frobZPow_natCast]
            have hck := IntermediateField.mem_frobeniusPow.mp c.2
            have hpow : ∀ m : ℕ, (c : K) ^ Nat.card F ^ (k * m) = (c : K) := fun m ↦ by
              induction m with
              | zero => simp
              | succ m ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hck]
            exact hpow j }
      have hσα : σ α = α ^ Nat.card F ^ (k * j) := by
        change frobZPow F K ((k * j : ℕ) : ℤ) α = _; rw [frobZPow_natCast]
      rw [← hσα, Polynomial.aeval_algEquiv]
      change σ (Polynomial.aeval α f₀) = 0; rw [minpoly.aeval, map_zero]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _)
      ((minpoly.monic hintE).map _) hR_dvd
      (by rw [Polynomial.natDegree_map, hdeg_f₀, natDegree_prod_X_sub_C])
  have hμ_map_val : ∀ μ : ℕ, (frobCoeffMap F K k μ f₀).map E.val.toRingHom =
      ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (α ^ Nat.card F ^ (k * j + μ))) := by
    intro μ; rw [map_frobCoeffMap_val, hf₀_map, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [frobZPow_natCast, pow_add, pow_mul, add_comm]
  have hμ_inj : Set.InjOn (fun μ : ℕ ↦ frobCoeffMap F K k μ f₀) (Finset.range k : Set ℕ) := by
    intro μ₁ hμ₁ μ₂ hμ₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hμ₁ hμ₂; dsimp only at heq
    have hroots : ((frobCoeffMap F K k μ₁ f₀).map E.val.toRingHom).roots =
        ((frobCoeffMap F K k μ₂ f₀).map E.val.toRingHom).roots := by rw [heq]
    rw [hμ_map_val μ₁, hμ_map_val μ₂,
      Polynomial.roots_prod_X_sub_C_map, Polynomial.roots_prod_X_sub_C_map] at hroots
    have hmem : α ^ Nat.card F ^ (k * 0 + μ₁) ∈
        (Finset.range d).val.map (fun j ↦ α ^ Nat.card F ^ (k * j + μ₂)) := by
      rw [← hroots]
      exact Multiset.mem_map.mpr ⟨0, Finset.mem_val.mpr (Finset.mem_range.mpr hd), rfl⟩
    rw [Multiset.mem_map] at hmem; obtain ⟨j, _, hj_eq⟩ := hmem
    rw [← frobZPow_natCast, ← frobZPow_natCast, frobZPow_eq_iff_modEq hdk hα] at hj_eq
    have hdvd_dk : ((d * k : ℕ) : ℤ) ∣ ((k * j + μ₂ : ℕ) : ℤ) - (μ₁ : ℤ) := by
      simpa using Int.modEq_iff_dvd.mp hj_eq.symm
    have h1 := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left k d)) hdvd_dk
    have h2 : ((k * j + μ₂ : ℕ) : ℤ) - (μ₁ : ℤ) =
        (k : ℤ) * (j : ℤ) + ((μ₂ : ℤ) - (μ₁ : ℤ)) := by push_cast; ring
    rw [h2] at h1
    have hk_dvd := (dvd_add_right (dvd_mul_right (k : ℤ) (j : ℤ))).mp h1
    exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hk_dvd)).eq_of_lt_of_lt hμ₁ hμ₂
  have hf_fact : (minpoly F α).map (algebraMap F E) =
      ∏ μ ∈ Finset.range k, frobCoeffMap F K k μ f₀ := by
    have hP_deg : (∏ μ ∈ Finset.range k, frobCoeffMap F K k μ f₀).natDegree = d * k := by
      rw [Polynomial.natDegree_prod_of_monic _ _
        fun μ _ ↦ frobCoeffMap_monic F K k μ (minpoly.monic hintE)]
      have hdeg_min : (minpoly ↥(IntermediateField.frobeniusPow F K k) α).natDegree = d := hdeg_f₀
      simp [frobCoeffMap_natDegree, hdeg_min, mul_comm]
    have hcop := pairwise_isCoprime_monic_irreducible_of_injOn hμ_inj
      (fun μ _ ↦ frobCoeffMap_monic F K k μ (minpoly.monic hintE))
      (fun μ _ ↦ (frobCoeffMap_irreducible_iff F K hk μ f₀).mpr (minpoly.irreducible hintE))
    have hP_dvd : (∏ μ ∈ Finset.range k, frobCoeffMap F K k μ f₀) ∣
        (minpoly F α).map (algebraMap F E) := by
      refine Finset.prod_dvd_of_coprime hcop fun μ _ ↦ ?_
      rw [← Polynomial.map_dvd_map' E.val.toRingHom, hμ_map_val μ, Polynomial.map_map]
      have hcomp : E.val.toRingHom.comp (algebraMap F E) = algebraMap F K :=
        RingHom.ext fun _ ↦ rfl
      rw [hcomp]
      refine Finset.prod_dvd_of_coprime
        (pairwise_isCoprime_X_sub_C_of_injOn (injOn_frob_step_mod_dk hd hk hα μ)) fun j _ ↦ ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def, ← frobZPow_natCast, Polynomial.aeval_algEquiv]
      change (frobZPow F K ((k * j + μ : ℕ) : ℤ)) (Polynomial.aeval α (minpoly F α)) = 0
      rw [minpoly.aeval, map_zero]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic _ _
        fun μ _ ↦ frobCoeffMap_monic F K k μ (minpoly.monic hintE))
      ((minpoly.monic hintF).map _) hP_dvd (by rw [Polynomial.natDegree_map,
        (mem_primitiveElements_iff_natDegree_minpoly (d * k) α).mp hα, hP_deg])
  have hirr_fac : ∀ p : E[X], Irreducible p → p ∣ (minpoly F α).map (algebraMap F E) →
      p.natDegree = d ∧ ∃! μ : ℕ, μ < k ∧ Associated p (frobCoeffMap F K k μ f₀) := by
    intro p hpirr hpdvd; rw [hf_fact] at hpdvd
    obtain ⟨μ, hμ_mem, hq_dvd⟩ :=
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr).exists_mem_finset_dvd hpdvd
    have hμ_lt := Finset.mem_range.mp hμ_mem
    have hassoc := hpirr.associated_of_dvd
      ((frobCoeffMap_irreducible_iff F K hk μ f₀).mpr (minpoly.irreducible hintE)) hq_dvd
    have hdeg_p : p.natDegree = (frobCoeffMap F K k μ f₀).natDegree := le_antisymm
      (Polynomial.natDegree_le_of_dvd hassoc.dvd
        (frobCoeffMap_monic F K k μ (minpoly.monic hintE)).ne_zero)
      (Polynomial.natDegree_le_of_dvd hassoc.symm.dvd hpirr.ne_zero)
    refine ⟨by rw [hdeg_p, frobCoeffMap_natDegree, hdeg_f₀],
      ⟨μ, ⟨hμ_lt, hassoc⟩, fun ν ⟨hν_lt, hassoc'⟩ ↦ ?_⟩⟩
    exact hμ_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr hν_lt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hμ_lt))
      (Polynomial.eq_of_monic_of_associated (frobCoeffMap_monic F K k ν (minpoly.monic hintE))
        (frobCoeffMap_monic F K k μ (minpoly.monic hintE)) (hassoc'.symm.trans hassoc))
  refine ⟨hf₀_map, hf_fact, hirr_fac, fun g hgmon hgdeg hgdvd ↦ ?_⟩
  obtain ⟨p, hpirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu ↦ by have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega) hgmon.ne_zero
  obtain ⟨q, hq⟩ := hpdvd
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hgmon.ne_zero hq
  have hqdeg : q.natDegree = 0 := by
    have hsum := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hpirr.ne_zero hq0,
      (hirr_fac p hpirr (dvd_trans ⟨q, hq⟩ hgdvd)).1, hgdeg] at hsum; omega
  have hqc := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  have hqu := Polynomial.isUnit_C.mpr
    (Ne.isUnit (show q.coeff 0 ≠ 0 from fun h0 ↦ hq0 (by rw [hqc, h0, map_zero])))
  rw [hq, hqc]; exact (Associated.irreducible_iff ⟨hqu.unit, by simp⟩).mp hpirr

private lemma adjoin_coeff_minpoly_frobeniusPow_eq
    {d k : ℕ} (hd : 0 < d) (hk : 0 < k) {α : K} (hα : α ∈ primitiveElements F K (d * k)) :
    let E := IntermediateField.frobeniusPow F K k
    let f₀ := minpoly E α
    IntermediateField.adjoin F {x : K | ∃ j < d, x = (f₀.coeff j : K)} = E := by
  dsimp only; set E := IntermediateField.frobeniusPow F K k; set f₀ := minpoly E α
  have hintE : IsIntegral E α := ((Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral).tower_top
  obtain ⟨hf₀_map, hf_fact, hirr_fac, _⟩ := minpoly_frobeniusPow_factorization hd hk hα
  have hdeg_f₀ : f₀.natDegree = d := by
    have h1 := congrArg Polynomial.natDegree hf₀_map
    rwa [Polynomial.natDegree_map, natDegree_prod_X_sub_C] at h1
  set M := IntermediateField.adjoin F {x : K | ∃ j < d, x = (f₀.coeff j : K)}
  have hM_le : M ≤ E := IntermediateField.adjoin_le_iff.mpr fun x ⟨j, _, hx⟩ ↦ hx ▸ (f₀.coeff j).2
  have _ : Finite E := finite_frobeniusPow_of_pos F K hk
  have _ : Finite M := Finite.of_injective (IntermediateField.inclusion hM_le)
    (IntermediateField.inclusion hM_le).injective
  have hfdE : FiniteDimensional F E := Module.Finite.of_finite
  have hfdM : FiniteDimensional F M := Module.Finite.of_finite
  set r := Module.finrank F M; have hr_pos : 0 < r := Module.finrank_pos
  have hr_le : r ≤ k := by
    have h := finrank_le_of_intermediateField_le hM_le; rwa [finrank_frobeniusPow_eq hk] at h
  have hM_fro := eq_frobeniusPow_finrank_of_finiteDimensional M
  have hf₀_fix : frobCoeffMap F K k r f₀ = f₀ := by
    ext j; rw [frobCoeffMap_coeff]
    rcases lt_trichotomy j d with hlt | rfl | hgt
    · exact IntermediateField.mem_frobeniusPow.mp
        (hM_fro ▸ IntermediateField.subset_adjoin F _ ⟨j, hlt, rfl⟩)
    · rw [← hdeg_f₀, Polynomial.coeff_natDegree, (minpoly.monic hintE).leadingCoeff]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_f₀ ▸ hgt)]
      simp [zero_pow (pow_ne_zero r Finite.card_pos.ne')]
  have hr_eq_k : r = k := by
    by_contra hne
    have hdvd0 : f₀ ∣ (minpoly F α).map (algebraMap F E) := by
      rw [hf_fact]; conv_lhs => rw [← frobCoeffMap_zero_exp F K k f₀]
      exact Finset.dvd_prod_of_mem (fun μ ↦ frobCoeffMap F K k μ f₀) (Finset.mem_range.mpr hk)
    obtain ⟨_, _, _, huniq⟩ := hirr_fac f₀ (minpoly.irreducible hintE) hdvd0
    have h0 := huniq 0 ⟨hk, by rw [frobCoeffMap_zero_exp]⟩
    have hr0 := huniq r ⟨lt_of_le_of_ne hr_le hne, by rw [hf₀_fix]⟩
    omega
  rw [hM_fro, show Module.finrank F ↥M = r from rfl, hr_eq_k]

/-- **Lemma 2.8**: a monic polynomial `f : F[X]` of
degree `d * k` (`0 < d`, `0 < k`) is irreducible over `F` iff there exists a monic irreducible
`f₀` of degree `d` over `E := IntermediateField.frobeniusPow F K k` whose coefficients generate
`E` over `F` and such that `f` factors over `E` as
`∏ μ ∈ Finset.range k, frobCoeffMap F K k μ f₀`. -/
theorem irreducible_iff_exists_frobenius_factorization
    {d k : ℕ} (hd : 0 < d) (hk : 0 < k) {f : F[X]} (hfmon : f.Monic) (hfdeg : f.natDegree = d * k) :
    let E := IntermediateField.frobeniusPow F K k
    Irreducible f ↔
      ∃ f₀ : E[X], f₀.Monic ∧ Irreducible f₀ ∧ f₀.natDegree = d ∧
        IntermediateField.adjoin F {x : K | ∃ j < d, x = (f₀.coeff j : K)} = E ∧
        f.map (algebraMap F E) = ∏ μ ∈ Finset.range k, frobCoeffMap F K k μ f₀ := by
  dsimp only; set E := IntermediateField.frobeniusPow F K k
  constructor
  · intro hfirr
    obtain ⟨α, hα_mem⟩ := exists_root_of_deg_pos (K := K) hfmon.ne_zero hfirr.natDegree_pos
    have hfeq := (eq_C_mul_minpoly_of_irreducible_of_mem_roots hfirr hα_mem).1
    rw [hfmon.leadingCoeff, map_one, one_mul] at hfeq
    have hα : α ∈ primitiveElements F K (d * k) :=
      (mem_primitiveElements_iff_natDegree_minpoly (d * k) α).mpr (by rw [← hfeq, hfdeg])
    have hintE : IsIntegral E α :=
      ((Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral).tower_top
    obtain ⟨hf₀_map, hf_fact, _, _⟩ := minpoly_frobeniusPow_factorization hd hk hα
    have hdeg_f₀ : (minpoly E α).natDegree = d := by
      have h1 := congrArg Polynomial.natDegree hf₀_map
      rwa [Polynomial.natDegree_map, natDegree_prod_X_sub_C] at h1
    refine ⟨minpoly E α, minpoly.monic hintE, minpoly.irreducible hintE, hdeg_f₀,
      adjoin_coeff_minpoly_frobeniusPow_eq hd hk hα, ?_⟩
    rw [hfeq]; exact hf_fact
  · rintro ⟨f₀, hf₀mon, hf₀irr, hf₀deg, hgen, hf_fact⟩
    have hdegK : (f₀.map E.val.toRingHom).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hf₀mon.ne_zero),
        Polynomial.natDegree_map, hf₀deg]; exact_mod_cast hd.ne'
    obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (f₀.map E.val.toRingHom) hdegK
    have hf₀_eq : f₀ = minpoly E α := minpoly.eq_of_irreducible_of_monic hf₀irr
      (by rwa [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.IsRoot.def]) hf₀mon
    have hintF := (Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral
    have hf₀_dvd : f₀ ∣ (minpoly F α).map (algebraMap F E) := by
      rw [hf₀_eq]; exact minpoly.dvd E α (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq F E K,
          ← Polynomial.aeval_def, minpoly.aeval])
    have hcop := pairwise_isCoprime_monic_irreducible_of_injOn
      (injOn_frobCoeffMap_of_adjoin_eq hk hgen)
      (fun μ _ ↦ frobCoeffMap_monic F K k μ hf₀mon)
      (fun μ _ ↦ (frobCoeffMap_irreducible_iff F K hk μ f₀).mpr hf₀irr)
    have hf_dvd_min : f.map (algebraMap F E) ∣ (minpoly F α).map (algebraMap F E) := by
      rw [hf_fact]; refine Finset.prod_dvd_of_coprime (by simpa using hcop) fun μ _ ↦ ?_
      have hmap := map_dvd (frobCoeffMap F K k μ) hf₀_dvd
      rwa [frobCoeffMap_map_algebraMap] at hmap
    have hfdvd : f ∣ minpoly F α := (Polynomial.map_dvd_map' (algebraMap F E)).mp hf_dvd_min
    have hfdE := finiteDimensional_frobeniusPow_of_pos F K hk
    have hintE : IsIntegral E α := hintF.tower_top
    have hfdEα := IntermediateField.adjoin.finiteDimensional hintE
    have hdeg_le : (minpoly F α).natDegree ≤ f.natDegree := by
      have _ : IsScalarTower F ↥E ↥(IntermediateField.adjoin E ({α} : Set K)) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : Finite ↥E := finite_frobeniusPow_of_pos F K hk
      have hfin_Eα : Finite ↥(IntermediateField.adjoin E ({α} : Set K)) :=
        Module.finite_of_finite ↥E
      have _ : Finite ↥((IntermediateField.adjoin E ({α} : Set K)).restrictScalars F) := hfin_Eα
      have hfd_tot : FiniteDimensional F
          ↥((IntermediateField.adjoin E ({α} : Set K)).restrictScalars F) :=
        Module.Finite.of_finite
      have hle_field : IntermediateField.adjoin F ({α} : Set K) ≤
          (IntermediateField.adjoin E ({α} : Set K)).restrictScalars F :=
        IntermediateField.adjoin_le_iff.mpr
          (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self E α))
      have hfin_le := finrank_le_of_intermediateField_le hle_field
      have htower := Module.finrank_mul_finrank F ↥E ↥(IntermediateField.adjoin E ({α} : Set K))
      rw [IntermediateField.adjoin.finrank hintF] at hfin_le
      rw [finrank_frobeniusPow_eq hk, IntermediateField.adjoin.finrank hintE, ← hf₀_eq,
        hf₀deg] at htower
      have htot : Module.finrank F ↥(IntermediateField.adjoin E ({α} : Set K)) = d * k := by
        linarith
      exact hfin_le.trans (by
        change Module.finrank F ↥(IntermediateField.adjoin E ({α} : Set K)) ≤ _
        rw [htot, hfdeg])
    have hfeq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hfmon (minpoly.monic hintF)
      hfdvd hdeg_le
    rw [← hfeq]; exact minpoly.irreducible hintF

end FrobeniusSubfieldFactorization

/-! ### 2. Factorization Over Subfields in Coprime Degrees (Theorem 2.9 & Corollary 2.10) -/

section IntermediateFieldProductFactorization

/-- Canonical ring inclusion from `frobeniusPow F K k` to `frobeniusPow F K m` when `k ∣ m`. -/
noncomputable def frobInclusionHom
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] {k m : ℕ} (h : k ∣ m) :
    ↥(IntermediateField.frobeniusPow F K k) →+* ↥(IntermediateField.frobeniusPow F K m) :=
  (IntermediateField.inclusion (IntermediateField.frobeniusPow_le_of_dvd h)).toRingHom

private lemma isDiamondProduct_subfield
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    (M : IntermediateField F K) [FiniteDimensional F M] :
    IsDiamondProduct M K A B op := by
  have _ : Finite M := Module.finite_of_finite F
  rw [isDiamondProduct_def]; intro α hα β hβ
  have hcard : Nat.card M = Nat.card F ^ Module.finrank F M :=
    Module.natCard_eq_pow_finrank (K := F) (V := M)
  simp only [hcard]; exact hop.pow_natCard_pow hA hB hα hβ (Module.finrank F M)

private lemma composedProduct_map_subfield
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    (M : IntermediateField F K) [FiniteDimensional F M] {f g : F[X]}
    (hf : (f.map (algebraMap F K)).Splits) (hg : (g.map (algebraMap F K)).Splits)
    (hfA : ∀ α ∈ (f.map (algebraMap F K)).roots, α ∈ A)
    (hgB : ∀ β ∈ (g.map (algebraMap F K)).roots, β ∈ B) :
    (composedProduct F K op f g).map (algebraMap F M) =
      composedProduct M K op (f.map (algebraMap F M)) (g.map (algebraMap F M)) := by
  have _ : Finite M := Module.finite_of_finite F
  apply Polynomial.map_injective (algebraMap M K) (algebraMap M K).injective
  have hcomp : (algebraMap M K).comp (algebraMap F M) = algebraMap F K := RingHom.ext fun _ ↦ rfl
  have hfM : ((f.map (algebraMap F M)).map (algebraMap M K)).Splits := by
    rw [Polynomial.map_map, hcomp]; exact hf
  have hgM : ((g.map (algebraMap F M)).map (algebraMap M K)).Splits := by
    rw [Polynomial.map_map, hcomp]; exact hg
  have hfMA : ∀ α ∈ ((f.map (algebraMap F M)).map (algebraMap M K)).roots, α ∈ A := by
    rw [Polynomial.map_map, hcomp]; exact hfA
  have hgMB : ∀ β ∈ ((g.map (algebraMap F M)).map (algebraMap M K)).roots, β ∈ B := by
    rw [Polynomial.map_map, hcomp]; exact hgB
  rw [Polynomial.map_map, hcomp, map_composedProduct hop hf hg hfA hgB,
    map_composedProduct (isDiamondProduct_subfield hA hB hop M) hfM hgM hfMA hgMB]
  simp only [composedProductOver_def, Polynomial.map_map, hcomp]

private lemma composedProduct_one_left {M K : Type*} [Field M] [Field K] [Algebra M K]
    (op : K → K → K) (g : M[X]) : composedProduct M K op 1 g = 1 := by
  have hmem : composedProductOver M K op 1 g ∈ Set.range (Polynomial.map (algebraMap M K)) :=
    ⟨1, by simp [composedProductOver_def]⟩
  rw [composedProduct_def, dite_eq_left_of_eq_true (eq_true hmem)]
  apply Polynomial.map_injective (algebraMap M K) (algebraMap M K).injective
  rw [Classical.choose_spec hmem]; simp [composedProductOver_def]

private lemma composedProduct_one_right {M K : Type*} [Field M] [Field K] [Algebra M K]
    (op : K → K → K) (f : M[X]) : composedProduct M K op f 1 = 1 := by
  have hmem : composedProductOver M K op f 1 ∈ Set.range (Polynomial.map (algebraMap M K)) :=
    ⟨1, by simp [composedProductOver_def]⟩
  rw [composedProduct_def, dite_eq_left_of_eq_true (eq_true hmem)]
  apply Polynomial.map_injective (algebraMap M K) (algebraMap M K).injective
  rw [Classical.choose_spec hmem]; simp [composedProductOver_def]

private lemma composedProduct_finset_prod_left {M K ι : Type*} [Field M] [Finite M] [Field K]
    [Algebra M K] [IsAlgClosed K] {A B : Set K} {op : K → K → K}
    (hop : IsDiamondProduct M K A B op) (s : Finset ι) (Fᵢ : ι → M[X]) (g : M[X])
    (hF0 : ∀ i ∈ s, Fᵢ i ≠ 0)
    (hFA : ∀ i ∈ s, ∀ α ∈ ((Fᵢ i).map (algebraMap M K)).roots, α ∈ A)
    (hgB : ∀ β ∈ (g.map (algebraMap M K)).roots, β ∈ B) :
    composedProduct M K op (∏ i ∈ s, Fᵢ i) g = ∏ i ∈ s, composedProduct M K op (Fᵢ i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [composedProduct_one_left]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hprod0 : (∏ i ∈ s, Fᵢ i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hF0 i (Finset.mem_insert_of_mem hi)
    have hprodA : ∀ α ∈ ((∏ i ∈ s, Fᵢ i).map (algebraMap M K)).roots, α ∈ A := by
      intro α hα; rw [Polynomial.map_prod, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦
          Polynomial.map_ne_zero (hF0 i (Finset.mem_insert_of_mem hi))),
        Multiset.mem_bind] at hα
      rcases hα with ⟨i, hi, hαi⟩; exact hFA i (Finset.mem_insert_of_mem hi) α hαi
    rw [composedProduct_mul_left hop (hF0 a (Finset.mem_insert_self a s)) hprod0
      (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _)
      (hFA a (Finset.mem_insert_self a s)) hprodA hgB,
      ih (fun i hi ↦ hF0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hFA i (Finset.mem_insert_of_mem hi))]

private lemma composedProduct_finset_prod_right {M K ι : Type*} [Field M] [Finite M] [Field K]
    [Algebra M K] [IsAlgClosed K] {A B : Set K} {op : K → K → K}
    (hop : IsDiamondProduct M K A B op) (f : M[X]) (s : Finset ι) (Gᵢ : ι → M[X])
    (hG0 : ∀ j ∈ s, Gᵢ j ≠ 0)
    (hfA : ∀ α ∈ (f.map (algebraMap M K)).roots, α ∈ A)
    (hGB : ∀ j ∈ s, ∀ β ∈ ((Gᵢ j).map (algebraMap M K)).roots, β ∈ B) :
    composedProduct M K op f (∏ j ∈ s, Gᵢ j) = ∏ j ∈ s, composedProduct M K op f (Gᵢ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [composedProduct_one_right]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hprod0 : (∏ j ∈ s, Gᵢ j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hG0 j (Finset.mem_insert_of_mem hj)
    have hprodB : ∀ β ∈ ((∏ j ∈ s, Gᵢ j).map (algebraMap M K)).roots, β ∈ B := by
      intro β hβ; rw [Polynomial.map_prod, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun j hj ↦
          Polynomial.map_ne_zero (hG0 j (Finset.mem_insert_of_mem hj))),
        Multiset.mem_bind] at hβ
      rcases hβ with ⟨j, hj, hβj⟩; exact hGB j (Finset.mem_insert_of_mem hj) β hβj
    rw [composedProduct_mul_right hop (hG0 a (Finset.mem_insert_self a s)) hprod0
      (IsAlgClosed.splits _) (IsAlgClosed.splits _)
      (IsAlgClosed.splits ((∏ j ∈ s, Gᵢ j).map (algebraMap M K)))
      hfA (hGB a (Finset.mem_insert_self a s)) hprodB,
      ih (fun j hj ↦ hG0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hGB j (Finset.mem_insert_of_mem hj))]

private lemma frobCoeffMap_inclusion_roots_subset
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {k m : ℕ} (hk_dvd : k ∣ m) {f : F[X]} (hf0 : f ≠ 0)
    {f₀ : (↥(IntermediateField.frobeniusPow F K k))[X]}
    (hf₀_fact : f.map (algebraMap F ↥(IntermediateField.frobeniusPow F K k)) =
      ∏ μ ∈ Finset.range k, frobCoeffMap F K k μ f₀)
    {μ : ℕ} (hμ : μ < k) :
    let Em := IntermediateField.frobeniusPow F K m
    ∀ α ∈ (((frobCoeffMap F K k μ f₀).map (frobInclusionHom hk_dvd)).map (algebraMap Em K)).roots,
      α ∈ (f.map (algebraMap F K)).roots := by
  intro Em α hα
  have hdvd : ((frobCoeffMap F K k μ f₀).map (frobInclusionHom hk_dvd)).map Em.val.toRingHom ∣
      f.map (algebraMap F K) := by
    have hc : Em.val.toRingHom.comp
        ((frobInclusionHom hk_dvd).comp (algebraMap F ↥(IntermediateField.frobeniusPow F K k))) =
        algebraMap F K := RingHom.ext fun _ ↦ rfl
    rw [← hc, ← Polynomial.map_map, ← Polynomial.map_map]
    exact Polynomial.map_dvd _
      (Polynomial.map_dvd _ (hf₀_fact ▸ Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hμ)))
  exact Multiset.mem_of_le (Polynomial.roots.le_of_dvd (Polynomial.map_ne_zero hf0) hdvd) hα

private lemma exists_descended_of_frobCoeffMap_fix
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (d : ℕ) (Q : (↥(IntermediateField.frobeniusPow F K d))[X])
    (hQ : frobCoeffMap F K d 1 Q = Q) :
    ∃ H : F[X], H.map (algebraMap F ↥(IntermediateField.frobeniusPow F K d)) = Q := by
  let E := IntermediateField.frobeniusPow F K d
  have hcoeff : ∀ j : ℕ, (Q.map E.val.toRingHom).coeff j ∈ Set.range (algebraMap F K) := by
    intro j
    rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap, Polynomial.coeff_map]
    have h1 := congrArg (fun p : (↥(IntermediateField.frobeniusPow F K d))[X] ↦ (p.coeff j : K)) hQ
    rw [frobCoeffMap_coeff, pow_one] at h1
    exact h1
  obtain ⟨H, hH_map⟩ := (Polynomial.mem_lifts (Q.map E.val.toRingHom)).mp
    ((Polynomial.lifts_iff_coeff_lifts (Q.map E.val.toRingHom)).mpr hcoeff)
  refine ⟨H, Polynomial.map_injective E.val.toRingHom E.val.injective ?_⟩
  have hc : E.val.toRingHom.comp (algebraMap F E) = algebraMap F K := RingHom.ext fun _ ↦ rfl
  rw [Polynomial.map_map, hc]; exact hH_map

private lemma exists_descended_prod_frobCoeffMap
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {d : ℕ} (hd : 0 < d) {h₀ : (↥(IntermediateField.frobeniusPow F K d))[X]} (hh₀ : h₀.Monic) :
    ∃ H : F[X], H.Monic ∧
      H.map (algebraMap F ↥(IntermediateField.frobeniusPow F K d)) =
        ∏ δ ∈ Finset.range d, frobCoeffMap F K d δ h₀ := by
  let P := ∏ δ ∈ Finset.range d, frobCoeffMap F K d δ h₀
  have hP_shift : frobCoeffMap F K d 1 P = P := by
    dsimp only [P]
    rw [map_prod]
    simp_rw [← frobCoeffMap_add_exp]
    refine Finset.prod_bij (fun δ _ ↦ (1 + δ) % d)
      (fun δ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hd))
      (fun δ₁ hδ₁ δ₂ hδ₂ heq ↦ ?_) (fun b hb ↦ ?_) (fun δ _ ↦ ?_)
    · rw [Finset.mem_range] at hδ₁ hδ₂
      have h1 : (1 : ℤ) + (δ₁ : ℤ) ≡ (1 : ℤ) + (δ₂ : ℤ) [ZMOD d] := by
        simpa [Nat.cast_add] using Int.natCast_modEq_iff.mpr heq
      have h2 := h1.add_left (-1)
      simp only [neg_add_cancel_left] at h2
      exact (Int.natCast_modEq_iff.mp h2).eq_of_lt_of_lt hδ₁ hδ₂
    · rw [Finset.mem_range] at hb
      refine ⟨(b + (d - 1 % d)) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
      have hlt := (Nat.mod_lt 1 hd).le
      have hdiv : 1 = d * (1 / d) + 1 % d := (Nat.div_add_mod 1 d).symm
      rw [Nat.add_mod_mod, show 1 + (b + (d - 1 % d)) = b + d * (1 + 1 / d) by
          rw [Nat.mul_add, Nat.mul_one]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    · exact frobCoeffMap_eq_of_modEq F K d (Nat.mod_modEq (1 + δ) d).symm h₀
  obtain ⟨H, hH_mapE⟩ := exists_descended_of_frobCoeffMap_fix d P hP_shift
  have hP_mon : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun δ _ ↦ frobCoeffMap_monic F K d δ hh₀
  exact ⟨H, Polynomial.monic_map_iff.mp (hH_mapE ▸ hP_mon), hH_mapE⟩

private lemma satisfiesConjugateCancellationFor_of_minpoly_roots
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K]
    {op : K → K → K} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {f g : F[X]} (hfmon : f.Monic) (hgmon : g.Monic)
    (hfirr : Irreducible f) (hgirr : Irreducible g)
    (hfdeg : f.natDegree = m) (hgdeg : g.natDegree = n)
    {α' β' : K} (hα' : α' ∈ (f.map (algebraMap F K)).roots)
    (hβ' : β' ∈ (g.map (algebraMap F K)).roots)
    (hcc' : SatisfiesConjugateCancellationFor F K op m n α' β') :
    ∀ α ∈ (f.map (algebraMap F K)).roots, ∀ β ∈ (g.map (algebraMap F K)).roots,
      SatisfiesConjugateCancellationFor F K op m n α β := by
  have hfe' := (eq_C_mul_minpoly_of_irreducible_of_mem_roots hfirr hα').1
  have hge' := (eq_C_mul_minpoly_of_irreducible_of_mem_roots hgirr hβ').1
  rw [hfmon.leadingCoeff, map_one, one_mul] at hfe'
  rw [hgmon.leadingCoeff, map_one, one_mul] at hge'
  have hα'_prim : α' ∈ primitiveElements F K m :=
    (mem_primitiveElements_iff_natDegree_minpoly m _).mpr (by rw [← hfe', hfdeg])
  have hβ'_prim : β' ∈ primitiveElements F K n :=
    (mem_primitiveElements_iff_natDegree_minpoly n _).mpr (by rw [← hge', hgdeg])
  intro α hα β hβ
  have hfe := (eq_C_mul_minpoly_of_irreducible_of_mem_roots hfirr hα).1
  have hge := (eq_C_mul_minpoly_of_irreducible_of_mem_roots hgirr hβ).1
  rw [hfmon.leadingCoeff, map_one, one_mul] at hfe
  rw [hgmon.leadingCoeff, map_one, one_mul] at hge
  have hα_orb : ∃ i : ℕ, α' ^ Nat.card F ^ i = α := by
    have h1 : α ∈ ((minpoly F α').map (algebraMap F K)).roots := by rw [← hfe']; exact hα
    rw [roots_minpoly_of_mem_primitiveElements hm hα'_prim, Multiset.mem_map] at h1
    rcases h1 with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  have hβ_orb : ∃ j : ℕ, β' ^ Nat.card F ^ j = β := by
    have h1 : β ∈ ((minpoly F β').map (algebraMap F K)).roots := by rw [← hge']; exact hβ
    rw [roots_minpoly_of_mem_primitiveElements hn hβ'_prim, Multiset.mem_map] at h1
    rcases h1 with ⟨j, _, hj⟩; exact ⟨j, hj⟩
  rw [satisfiesConjugateCancellationFor_def, satisfiesConjugateCancellation_def] at hcc' ⊢
  intro z hz x hx y hy
  rcases (mem_primitiveSlice.mp hx).1 with ⟨u, hu_eq⟩
  rcases (mem_primitiveSlice.mp hy).1 with ⟨v, hv_eq⟩
  rcases hα_orb with ⟨i, rfl⟩; rcases hβ_orb with ⟨j, rfl⟩
  dsimp only at hu_eq hv_eq
  exact hcc' z hz
    (mem_primitiveSlice.mpr ⟨⟨i + u, by dsimp only; rw [pow_add, pow_mul, hu_eq]⟩,
      (mem_primitiveSlice.mp hx).2⟩)
    (mem_primitiveSlice.mpr ⟨⟨j + v, by dsimp only; rw [pow_add, pow_mul, hv_eq]⟩,
      (mem_primitiveSlice.mp hy).2⟩)

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

/-- **Theorem 2.9, factorization identity**: when `f, g : F[X]`
factor over `frobeniusPow F K k` and `frobeniusPow F K ℓ` as Frobenius conjugate products of `f₀`
and `g₀`, `(composedProduct F K op f g).map (algebraMap F (frobeniusPow F K (k * ℓ)))` splits as
the double product `∏ μ < k, ∏ ν < ℓ, composedProduct _ K op f₀^{(μ)} g₀^{(ν)}`. -/
theorem composedProduct_map_frobeniusPow_mul_eq_prod
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {f g : F[X]} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hfA : ∀ α ∈ (f.map (algebraMap F K)).roots, α ∈ A)
    (hgB : ∀ β ∈ (g.map (algebraMap F K)).roots, β ∈ B)
    {f₀ : (↥(IntermediateField.frobeniusPow F K k))[X]}
    {g₀ : (↥(IntermediateField.frobeniusPow F K ℓ))[X]}
    (hf₀_fact : f.map (algebraMap F ↥(IntermediateField.frobeniusPow F K k)) =
      ∏ μ ∈ Finset.range k, frobCoeffMap F K k μ f₀)
    (hg₀_fact : g.map (algebraMap F ↥(IntermediateField.frobeniusPow F K ℓ)) =
      ∏ ν ∈ Finset.range ℓ, frobCoeffMap F K ℓ ν g₀) :
    let Ekℓ := IntermediateField.frobeniusPow F K (k * ℓ)
    (composedProduct F K op f g).map (algebraMap F Ekℓ) =
      ∏ μ ∈ Finset.range k, ∏ ν ∈ Finset.range ℓ,
        composedProduct Ekℓ K op
          ((frobCoeffMap F K k μ f₀).map (frobInclusionHom (dvd_mul_right k ℓ)))
          ((frobCoeffMap F K ℓ ν g₀).map (frobInclusionHom (dvd_mul_left ℓ k))) := by
  dsimp only; set Ekℓ := IntermediateField.frobeniusPow F K (k * ℓ)
  let ιk := frobInclusionHom (F := F) (K := K) (dvd_mul_right k ℓ)
  let ιℓ := frobInclusionHom (F := F) (K := K) (dvd_mul_left ℓ k)
  have hfd := finiteDimensional_frobeniusPow_of_pos F K (Nat.mul_pos hk hℓ)
  have _ : Finite Ekℓ := finite_frobeniusPow_of_pos F K (Nat.mul_pos hk hℓ)
  have hopM := isDiamondProduct_subfield hA hB hop Ekℓ
  have hf_map : f.map (algebraMap F Ekℓ) =
      ∏ μ ∈ Finset.range k, (frobCoeffMap F K k μ f₀).map ιk := by
    have hc : ιk.comp (algebraMap F ↥(IntermediateField.frobeniusPow F K k)) = algebraMap F Ekℓ :=
      RingHom.ext fun _ ↦ rfl
    rw [← hc, ← Polynomial.map_map, hf₀_fact, Polynomial.map_prod]
  have hg_map : g.map (algebraMap F Ekℓ) =
      ∏ ν ∈ Finset.range ℓ, (frobCoeffMap F K ℓ ν g₀).map ιℓ := by
    have hc : ιℓ.comp (algebraMap F ↥(IntermediateField.frobeniusPow F K ℓ)) = algebraMap F Ekℓ :=
      RingHom.ext fun _ ↦ rfl
    rw [← hc, ← Polynomial.map_map, hg₀_fact, Polynomial.map_prod]
  have hfμ0 : ∀ μ ∈ Finset.range k, (frobCoeffMap F K k μ f₀).map ιk ≠ 0 := fun μ hμ h0 ↦
    (Polynomial.map_ne_zero hf0) (by rw [hf_map]; exact Finset.prod_eq_zero hμ h0)
  have hgν0 : ∀ ν ∈ Finset.range ℓ, (frobCoeffMap F K ℓ ν g₀).map ιℓ ≠ 0 := fun ν hν h0 ↦
    (Polynomial.map_ne_zero hg0) (by rw [hg_map]; exact Finset.prod_eq_zero hν h0)
  have hfμA : ∀ μ ∈ Finset.range k,
      ∀ α ∈ (((frobCoeffMap F K k μ f₀).map ιk).map (algebraMap Ekℓ K)).roots, α ∈ A :=
    fun μ hμ α hα ↦ hfA α (frobCoeffMap_inclusion_roots_subset (dvd_mul_right k ℓ) hf0 hf₀_fact
      (Finset.mem_range.mp hμ) α hα)
  have hgνB : ∀ ν ∈ Finset.range ℓ,
      ∀ β ∈ (((frobCoeffMap F K ℓ ν g₀).map ιℓ).map (algebraMap Ekℓ K)).roots, β ∈ B :=
    fun ν hν β hβ ↦ hgB β (frobCoeffMap_inclusion_roots_subset (dvd_mul_left ℓ k) hg0 hg₀_fact
      (Finset.mem_range.mp hν) β hβ)
  have hgB' : ∀ β ∈ ((g.map (algebraMap F Ekℓ)).map (algebraMap Ekℓ K)).roots, β ∈ B := by
    have hc : (algebraMap Ekℓ K).comp (algebraMap F Ekℓ) = algebraMap F K :=
      RingHom.ext fun _ ↦ rfl
    intro β hβ; rw [Polynomial.map_map, hc] at hβ; exact hgB β hβ
  rw [composedProduct_map_subfield hA hB hop Ekℓ (IsAlgClosed.splits (f.map (algebraMap F K)))
    (IsAlgClosed.splits (g.map (algebraMap F K))) hfA hgB, hf_map,
    composedProduct_finset_prod_left hopM (Finset.range k) _ _ hfμ0 hfμA hgB', hg_map]
  exact Finset.prod_congr rfl fun μ hμ ↦
    composedProduct_finset_prod_right hopM _ (Finset.range ℓ) _ hgν0 (hfμA μ hμ) hgνB

/-- **Theorem 2.9, irreducibility and coefficient-generation
equivalence**: under `Nat.Coprime m n`, `k ∣ m`, `ℓ ∣ n`, conjugate cancellation holds on the
roots of `f, g` iff every factor `f₀^{(μ)} ⋄ g₀^{(ν)}` is irreducible over
`frobeniusPow F K (k * ℓ)` and its coefficients generate `frobeniusPow F K (k * ℓ)` over `F`. -/
theorem satisfiesConjugateCancellation_roots_iff_frobeniusPow_mul_irreducible
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n k ℓ : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hk : 0 < k) (hk_dvd : k ∣ m) (hℓ : 0 < ℓ) (hℓ_dvd : ℓ ∣ n)
    {f g : F[X]} (hfmon : f.Monic) (hgmon : g.Monic)
    (hfirr : Irreducible f) (hgirr : Irreducible g)
    (hfdeg : f.natDegree = m) (hgdeg : g.natDegree = n)
    (hfA : ∀ α ∈ (f.map (algebraMap F K)).roots, α ∈ A)
    (hgB : ∀ β ∈ (g.map (algebraMap F K)).roots, β ∈ B)
    {f₀ : (↥(IntermediateField.frobeniusPow F K k))[X]}
    {g₀ : (↥(IntermediateField.frobeniusPow F K ℓ))[X]}
    (hf₀_mon : f₀.Monic) (hg₀_mon : g₀.Monic)
    (hf₀_deg : f₀.natDegree = m / k) (hg₀_deg : g₀.natDegree = n / ℓ)
    (hf₀_fact : f.map (algebraMap F ↥(IntermediateField.frobeniusPow F K k)) =
      ∏ μ ∈ Finset.range k, frobCoeffMap F K k μ f₀)
    (hg₀_fact : g.map (algebraMap F ↥(IntermediateField.frobeniusPow F K ℓ)) =
      ∏ ν ∈ Finset.range ℓ, frobCoeffMap F K ℓ ν g₀) :
    let Ekℓ := IntermediateField.frobeniusPow F K (k * ℓ)
    (∀ α ∈ (f.map (algebraMap F K)).roots, ∀ β ∈ (g.map (algebraMap F K)).roots,
      SatisfiesConjugateCancellationFor F K op m n α β) ↔
      ∀ μ < k, ∀ ν < ℓ,
        let hμν := composedProduct Ekℓ K op
          ((frobCoeffMap F K k μ f₀).map (frobInclusionHom (dvd_mul_right k ℓ)))
          ((frobCoeffMap F K ℓ ν g₀).map (frobInclusionHom (dvd_mul_left ℓ k)))
        Irreducible hμν ∧
          IntermediateField.adjoin F
            {x : K | ∃ j < (m / k) * (n / ℓ), x = (hμν.coeff j : K)} = Ekℓ := by
  dsimp only; set Ekℓ := IntermediateField.frobeniusPow F K (k * ℓ)
  let ιk := frobInclusionHom (F := F) (K := K) (dvd_mul_right k ℓ)
  let ιℓ := frobInclusionHom (F := F) (K := K) (dvd_mul_left ℓ k)
  have hkℓ : 0 < k * ℓ := Nat.mul_pos hk hℓ
  have hfd := finiteDimensional_frobeniusPow_of_pos F K hkℓ
  have _ : Finite Ekℓ := finite_frobeniusPow_of_pos F K hkℓ
  have hopM := isDiamondProduct_subfield hA hB hop Ekℓ
  have hmk_pos : 0 < m / k := Nat.div_pos (Nat.le_of_dvd hm hk_dvd) hk
  have hnℓ_pos : 0 < n / ℓ := Nat.div_pos (Nat.le_of_dvd hn hℓ_dvd) hℓ
  have hd_pos : 0 < (m / k) * (n / ℓ) := Nat.mul_pos hmk_pos hnℓ_pos
  have hmn_eq : (m / k) * (n / ℓ) * (k * ℓ) = m * n := by
    calc (m / k) * (n / ℓ) * (k * ℓ) = ((m / k) * k) * ((n / ℓ) * ℓ) := by ring
      _ = m * n := by rw [Nat.div_mul_cancel hk_dvd, Nat.div_mul_cancel hℓ_dvd]
  have hcompK : Ekℓ.val.toRingHom.comp (algebraMap F Ekℓ) = algebraMap F K :=
    RingHom.ext fun _ ↦ rfl
  have hroot_slice : ∀ {α β : K}, α ∈ (f.map (algebraMap F K)).roots →
      β ∈ (g.map (algebraMap F K)).roots →
      α ∈ primitiveSlice F K A m ∧ β ∈ primitiveSlice F K B n := fun hα hβ ↦ by
    have hfe := (eq_C_mul_minpoly_of_irreducible_of_mem_roots hfirr hα).1
    have hge := (eq_C_mul_minpoly_of_irreducible_of_mem_roots hgirr hβ).1
    rw [hfmon.leadingCoeff, map_one, one_mul] at hfe
    rw [hgmon.leadingCoeff, map_one, one_mul] at hge
    exact ⟨mem_primitiveSlice.mpr ⟨hfA _ hα,
        (mem_primitiveElements_iff_natDegree_minpoly m _).mpr (by rw [← hfe, hfdeg])⟩,
      mem_primitiveSlice.mpr ⟨hgB _ hβ,
        (mem_primitiveElements_iff_natDegree_minpoly n _).mpr (by rw [← hge, hgdeg])⟩⟩
  constructor
  · intro hcc μ hμ ν hν
    let fμ := (frobCoeffMap F K k μ f₀).map ιk; let gν := (frobCoeffMap F K ℓ ν g₀).map ιℓ
    let hμν := composedProduct Ekℓ K op fμ gν
    have hfμ_roots :=
      frobCoeffMap_inclusion_roots_subset (dvd_mul_right k ℓ) hfirr.ne_zero hf₀_fact hμ
    have hgν_roots :=
      frobCoeffMap_inclusion_roots_subset (dvd_mul_left ℓ k) hgirr.ne_zero hg₀_fact hν
    obtain ⟨α, hα_mem⟩ := exists_root_of_deg_pos (K := K)
      ((frobCoeffMap_monic F K k μ hf₀_mon).map ιk).ne_zero (by simp [hf₀_deg, hmk_pos])
    obtain ⟨β, hβ_mem⟩ := exists_root_of_deg_pos (K := K)
      ((frobCoeffMap_monic F K ℓ ν hg₀_mon).map ιℓ).ne_zero (by simp [hg₀_deg, hnℓ_pos])
    obtain ⟨hα_sl, hβ_sl⟩ := hroot_slice (hfμ_roots α hα_mem) (hgν_roots β hβ_mem)
    have hγ_prim : op α β ∈ primitiveElements F K ((m / k) * (n / ℓ) * (k * ℓ)) := by
      rw [hmn_eq]; exact (satisfiesConjugateCancellationFor_iff_mem_primitiveElements_mul
        hA hB hop hm hn hcop hα_sl hβ_sl).mp (hcc α (hfμ_roots α hα_mem) β (hgν_roots β hβ_mem))
    have hintγ := (Algebra.IsAlgebraic.isAlgebraic (R := Ekℓ) (op α β)).isIntegral
    have hmin_dvd : minpoly Ekℓ (op α β) ∣ hμν := by
      refine minpoly.dvd Ekℓ (op α β) ?_
      rw [Polynomial.aeval_def, ← Polynomial.eval_map,
        map_composedProduct hopM (IsAlgClosed.splits _) (IsAlgClosed.splits _)
          (fun x hx ↦ hfA x (hfμ_roots x hx)) (fun y hy ↦ hgB y (hgν_roots y hy)),
        composedProductOver_def, Polynomial.eval_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
        ⟨(α, β), Multiset.mem_product.mpr ⟨hα_mem, hβ_mem⟩, by simp⟩)
    have hmin_deg : (minpoly Ekℓ (op α β)).natDegree = (m / k) * (n / ℓ) := by
      have h1 := congrArg Polynomial.natDegree
        (minpoly_frobeniusPow_factorization hd_pos hkℓ hγ_prim).1
      rwa [Polynomial.natDegree_map, natDegree_prod_X_sub_C] at h1
    have hμν_deg : hμν.natDegree = (m / k) * (n / ℓ) := by
      rw [natDegree_composedProduct hopM (IsAlgClosed.splits _) (IsAlgClosed.splits _)
        (fun x hx ↦ hfA x (hfμ_roots x hx)) (fun y hy ↦ hgB y (hgν_roots y hy))]
      simp [hf₀_deg, hg₀_deg]
    have hμν_eq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintγ)
      (monic_composedProduct Ekℓ K op _ _) hmin_dvd (by rw [hμν_deg, hmin_deg])
    refine ⟨by rw [hμν_eq]; exact minpoly.irreducible hintγ, ?_⟩
    rw [hμν_eq]; exact adjoin_coeff_minpoly_frobeniusPow_eq hd_pos hkℓ hγ_prim
  · intro hh
    obtain ⟨hirr0, hgen0⟩ := hh 0 hk 0 hℓ
    let f₀' := (frobCoeffMap F K k 0 f₀).map ιk; let g₀' := (frobCoeffMap F K ℓ 0 g₀).map ιℓ
    let h₀₀ := composedProduct Ekℓ K op f₀' g₀'
    have hf₀'_roots :=
      frobCoeffMap_inclusion_roots_subset (dvd_mul_right k ℓ) hfirr.ne_zero hf₀_fact hk
    have hg₀'_roots :=
      frobCoeffMap_inclusion_roots_subset (dvd_mul_left ℓ k) hgirr.ne_zero hg₀_fact hℓ
    have hh₀₀_deg : h₀₀.natDegree = (m / k) * (n / ℓ) := by
      rw [natDegree_composedProduct hopM (IsAlgClosed.splits _) (IsAlgClosed.splits _)
        (fun x hx ↦ hfA x (hf₀'_roots x hx)) (fun y hy ↦ hgB y (hg₀'_roots y hy))]
      simp [hf₀_deg, hg₀_deg]
    obtain ⟨H₀, hH₀_mon, hH₀_mapE⟩ :=
      exists_descended_prod_frobCoeffMap hkℓ (monic_composedProduct Ekℓ K op f₀' g₀')
    have hH₀_deg' : H₀.natDegree = (m / k) * (n / ℓ) * (k * ℓ) := by
      have h1 := congrArg Polynomial.natDegree hH₀_mapE
      rw [Polynomial.natDegree_map, Polynomial.natDegree_prod_of_monic _ _
        fun δ _ ↦ frobCoeffMap_monic F K (k * ℓ) δ (monic_composedProduct Ekℓ K op f₀' g₀')] at h1
      simp only [frobCoeffMap_natDegree, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
      rw [h1, hh₀₀_deg, mul_comm]
    have hH₀_irr := (irreducible_iff_exists_frobenius_factorization hd_pos hkℓ hH₀_mon hH₀_deg').mpr
      ⟨h₀₀, monic_composedProduct Ekℓ K op f₀' g₀', hirr0, hh₀₀_deg, hgen0, hH₀_mapE⟩
    obtain ⟨γ, hγ_r⟩ := exists_root_of_deg_pos (K := K)
      (monic_composedProduct Ekℓ K op f₀' g₀').ne_zero (hh₀₀_deg ▸ hd_pos)
    have hmap_h₀₀ := map_composedProduct hopM
      (IsAlgClosed.splits (f₀'.map (algebraMap Ekℓ K)))
      (IsAlgClosed.splits (g₀'.map (algebraMap Ekℓ K)))
      (fun x hx ↦ hfA x (hf₀'_roots x hx)) (fun y hy ↦ hgB y (hg₀'_roots y hy))
    have hγ_mem_over : γ ∈ (composedProductOver Ekℓ K op f₀' g₀').roots := by
      rw [← hmap_h₀₀]; exact hγ_r
    have hrew_over : composedProductOver Ekℓ K op f₀' g₀' =
        (Multiset.map (fun a : K ↦ Polynomial.X - Polynomial.C a)
          (Multiset.map (fun p : K × K ↦ op p.1 p.2)
            ((f₀'.map (algebraMap Ekℓ K)).roots ×ˢ (g₀'.map (algebraMap Ekℓ K)).roots))).prod := by
      rw [composedProductOver_def, Multiset.map_map]; rfl
    rw [hrew_over, Polynomial.roots_multiset_prod_X_sub_C, Multiset.mem_map] at hγ_mem_over
    obtain ⟨⟨α', β'⟩, hpair_mem, hγ_eq⟩ := hγ_mem_over
    rw [Multiset.mem_product] at hpair_mem
    have hα'_mem := hf₀'_roots α' hpair_mem.1; have hβ'_mem := hg₀'_roots β' hpair_mem.2
    have hγ_root_H₀ : γ ∈ (H₀.map (algebraMap F K)).roots := by
      have hdvd : h₀₀.map Ekℓ.val.toRingHom ∣ H₀.map (algebraMap F K) := by
        rw [← hcompK, ← Polynomial.map_map, hH₀_mapE]
        conv_lhs => rw [← frobCoeffMap_zero_exp F K (k * ℓ) h₀₀]
        exact Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hkℓ))
      exact Multiset.mem_of_le
        (Polynomial.roots.le_of_dvd (Polynomial.map_ne_zero hH₀_mon.ne_zero) hdvd) hγ_r
    have hH₀_eq := (eq_C_mul_minpoly_of_irreducible_of_mem_roots hH₀_irr hγ_root_H₀).1
    rw [hH₀_mon.leadingCoeff, map_one, one_mul] at hH₀_eq
    have hγ_prim : op α' β' ∈ primitiveElements F K (m * n) := by
      rw [hγ_eq]; exact (mem_primitiveElements_iff_natDegree_minpoly (m * n) γ).mpr
        (by rw [← hH₀_eq, hH₀_deg', hmn_eq])
    obtain ⟨hα'_sl, hβ'_sl⟩ := hroot_slice hα'_mem hβ'_mem
    exact satisfiesConjugateCancellationFor_of_minpoly_roots hm hn hfmon hgmon hfirr hgirr
      hfdeg hgdeg hα'_mem hβ'_mem
      ((satisfiesConjugateCancellationFor_iff_mem_primitiveElements_mul
        hA hB hop hm hn hcop hα'_sl hβ'_sl).mpr hγ_prim)

/-- **Corollary 2.10**: specialization of Theorem 2.9 to `(k, ℓ) = (m, 1)`. For `α` a root of
`f` (degree `m`) and `β` a root of `g` (degree `n`) with `Nat.Coprime m n`, the polynomial
`h = ∏ j < n, (X - C (op α (β ^ Nat.card F ^ j)))` descends to `hE : (frobeniusPow F K m)[X]`,
`(composedProduct F K op f g).map (algebraMap F _) = ∏ μ < m, frobCoeffMap F K m μ hE`, and
conjugate cancellation holds for `(α, β)` iff `hE` is irreducible and its coefficients generate
`frobeniusPow F K m` over `F`. -/
theorem cor210_frobeniusPow_factorization
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    {f g : F[X]} (hfmon : f.Monic) (hgmon : g.Monic)
    (hfirr : Irreducible f) (hgirr : Irreducible g)
    (hfdeg : f.natDegree = m) (hgdeg : g.natDegree = n)
    (hfA : ∀ α ∈ (f.map (algebraMap F K)).roots, α ∈ A)
    (hgB : ∀ β ∈ (g.map (algebraMap F K)).roots, β ∈ B)
    {α β : K} (hα : α ∈ (f.map (algebraMap F K)).roots)
    (hβ : β ∈ (g.map (algebraMap F K)).roots) :
    let Em := IntermediateField.frobeniusPow F K m
    ∃ hE : Em[X],
      hE.map Em.val.toRingHom =
        ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (op α (β ^ Nat.card F ^ j))) ∧
      (composedProduct F K op f g).map (algebraMap F Em) =
        ∏ μ ∈ Finset.range m, frobCoeffMap F K m μ hE ∧
      (SatisfiesConjugateCancellationFor F K op m n α β ↔
        Irreducible hE ∧
          IntermediateField.adjoin F {x : K | ∃ j < n, x = (hE.coeff j : K)} = Em) := by
  dsimp only; set Em := IntermediateField.frobeniusPow F K m
  have hfe := (eq_C_mul_minpoly_of_irreducible_of_mem_roots hfirr hα).1
  have hge := (eq_C_mul_minpoly_of_irreducible_of_mem_roots hgirr hβ).1
  rw [hfmon.leadingCoeff, map_one, one_mul] at hfe
  rw [hgmon.leadingCoeff, map_one, one_mul] at hge
  have hα_prim : α ∈ primitiveElements F K (1 * m) := by
    rw [one_mul]; exact (mem_primitiveElements_iff_natDegree_minpoly m α).mpr (by rw [← hfe, hfdeg])
  have hβ_prim : β ∈ primitiveElements F K n :=
    (mem_primitiveElements_iff_natDegree_minpoly n β).mpr (by rw [← hge, hgdeg])
  obtain ⟨hf₀_map, hf₀_fact, _, _⟩ := minpoly_frobeniusPow_factorization Nat.one_pos hm hα_prim
  set f₀ : Em[X] := minpoly Em α
  have hf₀_mon : f₀.Monic :=
    minpoly.monic ((Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral.tower_top)
  have hf₀_deg : f₀.natDegree = m / m := by
    rw [Nat.div_self hm]; have h1 := congrArg Polynomial.natDegree hf₀_map
    rw [Polynomial.natDegree_map] at h1; simpa using h1
  set E1 := IntermediateField.frobeniusPow F K 1; let g₀ : E1[X] := g.map (algebraMap F E1)
  have hg₀_fact : g.map (algebraMap F E1) = ∏ ν ∈ Finset.range 1, frobCoeffMap F K 1 ν g₀ := by
    simp [g₀]
  set Em1 := IntermediateField.frobeniusPow F K (m * 1)
  let ιm := frobInclusionHom (F := F) (K := K) (dvd_mul_right m 1)
  let ι1 := frobInclusionHom (F := F) (K := K) (dvd_mul_left 1 m)
  let hEm1 : Em1[X] := composedProduct Em1 K op ((frobCoeffMap F K m 0 f₀).map ιm)
    ((frobCoeffMap F K 1 0 g₀).map ι1)
  let e : Em1 ≃+* Em := (IntermediateField.equivOfEq (by simp [Em1, Em])).toRingEquiv
  let hE : Em[X] := hEm1.map e.toRingHom
  have hfd_m1 := finiteDimensional_frobeniusPow_of_pos F K (Nat.mul_pos hm Nat.one_pos)
  have _ : Finite Em1 := finite_frobeniusPow_of_pos F K (Nat.mul_pos hm Nat.one_pos)
  have hcomp_μ : ∀ μ : ℕ, ((composedProduct Em1 K op ((frobCoeffMap F K m μ f₀).map ιm)
      ((frobCoeffMap F K 1 0 g₀).map ι1)).map Em1.val.toRingHom) =
      ∏ j ∈ Finset.range n,
        (Polynomial.X - Polynomial.C (op (α ^ Nat.card F ^ μ) (β ^ Nat.card F ^ j))) := by
    intro μ
    have hfμ_m : ((frobCoeffMap F K m μ f₀).map ιm).map Em1.val.toRingHom =
        Polynomial.X - Polynomial.C (α ^ Nat.card F ^ μ) := by
      rw [Polynomial.map_map]
      have hc' : Em1.val.toRingHom.comp ιm = Em.val.toRingHom := RingHom.ext fun _ ↦ rfl
      rw [hc', map_frobCoeffMap_val, hf₀_map]; simp [frobZPow_natCast]
    have hg₀_m : ((frobCoeffMap F K 1 0 g₀).map ι1).map Em1.val.toRingHom =
        g.map (algebraMap F K) := by
      rw [frobCoeffMap_zero_exp, Polynomial.map_map]
      have hc' : Em1.val.toRingHom.comp ι1 = E1.val.toRingHom := RingHom.ext fun _ ↦ rfl
      rw [hc']; dsimp [g₀]; rw [Polynomial.map_map]; congr 1
    change (composedProduct Em1 K op ((frobCoeffMap F K m μ f₀).map ιm)
      ((frobCoeffMap F K 1 0 g₀).map ι1)).map (algebraMap Em1 K) = _
    rw [map_composedProduct (isDiamondProduct_subfield hA hB hop Em1)
      (IsAlgClosed.splits (((frobCoeffMap F K m μ f₀).map ιm).map (algebraMap Em1 K)))
      (IsAlgClosed.splits (((frobCoeffMap F K 1 0 g₀).map ι1).map (algebraMap Em1 K)))
      (by change ∀ x ∈ (((frobCoeffMap F K m μ f₀).map ιm).map Em1.val.toRingHom).roots, x ∈ A
          rw [hfμ_m, Polynomial.roots_X_sub_C]; simp [hA.pow_natCard_pow (hfA α hα) μ])
      (by change ∀ y ∈ (((frobCoeffMap F K 1 0 g₀).map ι1).map Em1.val.toRingHom).roots, y ∈ B
          rw [hg₀_m]; exact hgB),
      composedProductOver_def]
    change Multiset.prod (Multiset.map (fun p : K × K ↦ Polynomial.X - Polynomial.C (op p.1 p.2))
      ((((frobCoeffMap F K m μ f₀).map ιm).map Em1.val.toRingHom).roots ×ˢ
        (((frobCoeffMap F K 1 0 g₀).map ι1).map Em1.val.toRingHom).roots)) = _
    rw [hfμ_m, hg₀_m, Polynomial.roots_X_sub_C, hge,
      roots_minpoly_of_mem_primitiveElements hn hβ_prim]
    change Multiset.prod (Multiset.map (fun p : K × K ↦ Polynomial.X - Polynomial.C (op p.1 p.2))
      ((α ^ Nat.card F ^ μ ::ₘ 0) ×ˢ
        (Finset.range n).val.map (fun j ↦ β ^ Nat.card F ^ j))) = _
    rw [Multiset.cons_product, Multiset.zero_product, add_zero, Multiset.map_map,
      Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    rfl
  have hEm1_val : hEm1.map Em1.val.toRingHom =
      ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (op α (β ^ Nat.card F ^ j))) := by
    convert hcomp_μ 0 using 3; simp
  have hE_val : hE.map Em.val.toRingHom =
      ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (op α (β ^ Nat.card F ^ j))) := by
    dsimp [hE]; rw [Polynomial.map_map, ← hEm1_val]
    exact congrArg (Polynomial.map · hEm1) (RingHom.ext fun _ ↦ rfl)
  have hβ_mod : ∀ k : ℕ, β ^ Nat.card F ^ k = β ^ Nat.card F ^ (k % n) := fun k ↦ by
    have hmod : (k : ℤ) ≡ ((k % n : ℕ) : ℤ) [ZMOD n] := (Int.mod_modEq (k : ℤ) n).symm
    rw [← frobZPow_natCast, ← frobZPow_natCast]
    exact frobZPow_eq_of_modEq (mem_primitiveElements.mp hβ_prim).1 hmod
  have hμ_eq : ∀ μ : ℕ, composedProduct Em1 K op ((frobCoeffMap F K m μ f₀).map ιm)
      ((frobCoeffMap F K 1 0 g₀).map ι1) = frobCoeffMap F K (m * 1) μ hEm1 := by
    intro μ; apply Polynomial.map_injective Em1.val.toRingHom Em1.val.injective
    rw [hcomp_μ μ, map_frobCoeffMap_val, hEm1_val, Polynomial.map_prod]
    refine Finset.prod_bij (fun j _ ↦ (j + (n - μ % n)) % n)
      (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hn))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun b hb ↦ ?_) (fun j _ ↦ ?_)
    · rw [Finset.mem_range] at hj₁ hj₂
      have h1 : (j₁ : ℤ) + ((n - μ % n : ℕ) : ℤ) ≡ (j₂ : ℤ) + ((n - μ % n : ℕ) : ℤ) [ZMOD n] := by
        simpa [Nat.cast_add] using Int.natCast_modEq_iff.mpr heq
      have h2 := h1.add_right (-((n - μ % n : ℕ) : ℤ))
      simp only [add_neg_cancel_right] at h2
      exact (Int.natCast_modEq_iff.mp h2).eq_of_lt_of_lt hj₁ hj₂
    · rw [Finset.mem_range] at hb
      refine ⟨(b + μ) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
      have hdiv : μ = n * (μ / n) + μ % n := (Nat.div_add_mod μ n).symm
      have hlt := Nat.mod_lt μ hn
      rw [Nat.mod_add_mod, show b + μ + (n - μ % n) = b + n * (1 + μ / n) by
          rw [Nat.mul_add, Nat.mul_one]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      change op (α ^ Nat.card F ^ μ) (β ^ Nat.card F ^ j) =
        frobZPow F K (μ : ℤ) (op α (β ^ Nat.card F ^ ((j + (n - μ % n)) % n)))
      rw [frobZPow_natCast,
        hop.pow_natCard_pow hA hB (hfA α hα) (hB.pow_natCard_pow (hgB β hβ) _) μ,
        ← pow_mul, ← pow_add]
      congr 1; rw [hβ_mod j, hβ_mod ((j + (n - μ % n)) % n + μ)]
      have hdiv : μ = n * (μ / n) + μ % n := (Nat.div_add_mod μ n).symm
      have hlt := Nat.mod_lt μ hn
      rw [Nat.mod_add_mod, show j + (n - μ % n) + μ = j + n * (1 + μ / n) by
          rw [Nat.mul_add, Nat.mul_one]; omega,
        Nat.add_mul_mod_self_left]
  have hfact_E : (composedProduct F K op f g).map (algebraMap F Em) =
      ∏ μ ∈ Finset.range m, frobCoeffMap F K m μ hE := by
    have hfact_m1 := composedProduct_map_frobeniusPow_mul_eq_prod hA hB hop hm Nat.one_pos
      hfirr.ne_zero hgirr.ne_zero hfA hgB (hfe ▸ hf₀_fact) hg₀_fact
    apply Polynomial.map_injective Em.val.toRingHom Em.val.injective
    have hc : Em.val.toRingHom.comp (algebraMap F Em) =
        Em1.val.toRingHom.comp (algebraMap F Em1) := RingHom.ext fun _ ↦ rfl
    rw [Polynomial.map_map, hc, ← Polynomial.map_map, hfact_m1]
    simp only [Finset.range_one, Finset.prod_singleton, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    have hfd_m := finiteDimensional_frobeniusPow_of_pos F K hm
    rw [map_frobCoeffMap_val, hE_val, hμ_eq μ, map_frobCoeffMap_val, hEm1_val]
  have hiff := satisfiesConjugateCancellation_roots_iff_frobeniusPow_mul_irreducible
    hA hB hop hm hn hcop hm dvd_rfl Nat.one_pos (one_dvd n)
    hfmon hgmon hfirr hgirr hfdeg hgdeg hfA hgB hf₀_mon (hgmon.map _) hf₀_deg
    (by simp [hgdeg]) (hfe ▸ hf₀_fact) hg₀_fact
  dsimp only at hiff
  refine ⟨hE, hE_val, hfact_E, ?_⟩
  have hroot_all :
      (∀ α' ∈ (f.map (algebraMap F K)).roots, ∀ β' ∈ (g.map (algebraMap F K)).roots,
        SatisfiesConjugateCancellationFor F K op m n α' β') ↔
      SatisfiesConjugateCancellationFor F K op m n α β :=
    ⟨fun hall ↦ hall α hα β hβ, fun hcc ↦
      satisfiesConjugateCancellationFor_of_minpoly_roots hm hn hfmon hgmon hfirr hgirr
        hfdeg hgdeg hα hβ hcc⟩
  rw [← hroot_all, hiff]
  have hdeg_simp : (m / m) * (n / 1) = n := by rw [Nat.div_self hm, Nat.div_one, one_mul]
  simp only [Nat.lt_one_iff, forall_eq, hdeg_simp]
  have hμ_all : (∀ μ < m,
      let hμν := composedProduct Em1 K op ((frobCoeffMap F K m μ f₀).map ιm)
        ((frobCoeffMap F K 1 0 g₀).map ι1)
      Irreducible hμν ∧
        IntermediateField.adjoin F {x : K | ∃ j < n, x = (hμν.coeff j : K)} = Em1) ↔
      (Irreducible hEm1 ∧
        IntermediateField.adjoin F {x : K | ∃ j < n, x = (hEm1.coeff j : K)} = Em1) := by
    refine ⟨fun h ↦ h 0 hm, fun h0 μ _ ↦ ?_⟩
    dsimp only; rw [hμ_eq μ]
    refine ⟨(frobCoeffMap_irreducible_iff F K (Nat.mul_pos hm Nat.one_pos) μ hEm1).mpr h0.1, ?_⟩
    have hset : {x : K | ∃ j < n, x = ((frobCoeffMap F K (m * 1) μ hEm1).coeff j : K)} =
        ((frobZPow F K (μ : ℤ) : K →ₐ[F] K)) ''
          {x : K | ∃ j < n, x = (hEm1.coeff j : K)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, frobCoeffMap_coeff]
      refine ⟨fun ⟨j, hj, hx⟩ ↦ ⟨_, ⟨j, hj, rfl⟩, ?_⟩, fun ⟨_, ⟨j, hj, rfl⟩, hx⟩ ↦ ⟨j, hj, ?_⟩⟩
      · change frobZPow F K (μ : ℤ) (hEm1.coeff j : K) = x
        simpa [frobZPow_natCast] using hx.symm
      · change x = (hEm1.coeff j : K) ^ Nat.card F ^ μ
        simpa [frobZPow_natCast] using hx.symm
    rw [hset, ← IntermediateField.adjoin_map, h0.2]
    ext x; rw [IntermediateField.mem_map]
    refine ⟨?_, fun hx ↦ ⟨frobZPow F K (-(μ : ℤ)) x,
      (isFrobeniusInvariant_frobeniusPow F K (m * 1)).frobZPow_mem hx _, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (isFrobeniusInvariant_frobeniusPow F K (m * 1)).frobZPow_mem hy _
    · change frobZPow F K (μ : ℤ) (frobZPow F K (-(μ : ℤ)) x) = x
      rw [← frobZPow_add, add_neg_cancel, frobZPow_zero]
  rw [hμ_all]
  have hirr_e : Irreducible hE ↔ Irreducible hEm1 :=
    MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv
  have hcoeff_e : ∀ j : ℕ, (hE.coeff j : K) = (hEm1.coeff j : K) := fun j ↦ by
    simp [hE, Polynomial.coeff_map, e]
  have hset_eq : {x : K | ∃ j < n, x = (hE.coeff j : K)} =
      {x : K | ∃ j < n, x = (hEm1.coeff j : K)} := by
    ext x; simp [hcoeff_e]
  have hgen_e : IntermediateField.adjoin F {x : K | ∃ j < n, x = (hE.coeff j : K)} = Em ↔
      IntermediateField.adjoin F {x : K | ∃ j < n, x = (hEm1.coeff j : K)} = Em1 := by
    have hem : Em1 = Em := by simp [Em1, Em]
    rw [hset_eq]
    exact ⟨fun h ↦ h.trans hem.symm, fun h ↦ h.trans hem⟩
  rw [hirr_e, hgen_e]

end IntermediateFieldProductFactorization

end Papers.arxiv_2402_14613
