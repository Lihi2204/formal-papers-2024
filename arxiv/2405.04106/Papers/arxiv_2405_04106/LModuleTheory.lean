module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04106.Defs
public import Papers.arxiv_2405_04106.Similarity
public import Papers.arxiv_2405_04106.SingleClass
public import Papers.arxiv_2405_04106.LModules
public import Mathlib.Data.Set.Card

/-!
# Null-ideal decomposition, `L`-module divisibility, and two-SQD core sets

This module formalizes the `L`-module divisibility and null-ideal decomposition results from
`section-examples.tex` of Rissner and Werner, "Counting core sets in matrix rings over finite
fields" (`arXiv:2405.04106`), together with the cited results `[Werner 2022, Lemma 6.3(3),
Proposition 6.4(2), Theorem 6.6]`, working under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.phiPoly_eq_of_subset_minpolyClass`,
  `Papers.arxiv_2405_04106.scalarPoly_mul_dvd_of_isCoprime`,
  `Papers.arxiv_2405_04106.scalarPoly_phiPoly_dvd_of_subset_of_isCore`,
  `Papers.arxiv_2405_04106.C_mul_scalarPoly_mem_nullIdeal_of_lModule`, and
  `Papers.arxiv_2405_04106.natDegree_C_mul_scalarPoly`: divisibility and null-ideal criteria
  for scalar polynomials.
* `Papers.arxiv_2405_04106.lModule_ne_bot_of_ncard_eq_one`: `Lemma \ref{L-module lem 3}` part (1)
  (`[Werner 2022, Lemma 6.3(3)]`).
* `Papers.arxiv_2405_04106.isAtom_lModule_of_ne_bot`: nonzero `L`-modules of nonempty subsets
  of an SQD class are minimal left ideals.
* `Papers.arxiv_2405_04106.nullIdeal_sqd_decomp`: `[Werner 2022, Proposition 6.4(2)]`
  decomposition of polynomials in the null ideal of a subset of an SQD class.
* `Papers.arxiv_2405_04106.scalarPoly_X_sub_snd_dvd_of_lModule_eq_bot` and
  `Papers.arxiv_2405_04106.scalarPoly_X_sub_fst_dvd_of_lModule_eq_bot`:
  `Lemma \ref{L-module lem 3}` part (3).
* `Papers.arxiv_2405_04106.phiPoly_union_two_sqd`,
  `Papers.arxiv_2405_04106.isCore_union_two_sqd_iff`, and
  `Papers.arxiv_2405_04106.isCore_union_two_sqd_iff_lModule_ne`: `[Werner 2022, Theorem 6.6]`
  core criterion for the union of two adjacent SQD subsets.

## Source correspondence

* `section-examples.tex:19-25`: `lModule_ne_bot_of_ncard_eq_one` (`Lemma \ref{L-module lem 3}`
  part 1, `[Werner 2022, Lemma 6.3(3)]`).
* `section-examples.tex:27-29, 37-46`: `nullIdeal_sqd_decomp`
  (`[Werner 2022, Proposition 6.4(2)]`), `scalarPoly_X_sub_snd_dvd_of_lModule_eq_bot`, and
  `scalarPoly_X_sub_fst_dvd_of_lModule_eq_bot` (`Lemma \ref{L-module lem 3}` part 3).
* `section-examples.tex:331-333, 475-477`: `isCore_union_two_sqd_iff` and
  `isCore_union_two_sqd_iff_lModule_ne` (`[Werner 2022, Theorem 6.6]`).
* `section-examples.tex:63-74, 373-375`: `scalarPoly_phiPoly_dvd_of_subset_of_isCore`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section NullIdealDivisibility

variable {F : Type*} [Field F]

private lemma isCoprime_X_sub_C_of_ne {a b : F} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b) =
        C (b - a)⁻¹ * C (b - a) := by rw [C_sub]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hba, C_1]

private lemma eval_C_mul_scalarPoly {n : Type*} [Fintype n] [DecidableEq n]
    (α : Matrix n n F) (p : F[X]) (A : Matrix n n F) :
    (C α * scalarPoly n p).eval A = α * aeval A p := by
  rw [eval_C_mul, eval_scalarPoly]

/-- If `S` is a nonempty subset of `C(m)` for a monic polynomial `m`, then `φ_S = m`. -/
theorem phiPoly_eq_of_subset_minpolyClass [Finite F] {m : F[X]} (hm : m.Monic)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F m) (hne : S.Nonempty) :
    phiPoly F S = m := by
  apply Polynomial.eq_of_monic_of_associated (phiPoly_monic S) hm
  rw [← dvd_dvd_iff_associated]
  refine ⟨phiPoly_dvd_iff.mpr fun A hA => by rw [mem_minpolyClass_iff.mp (hS hA)], ?_⟩
  obtain ⟨A, hA⟩ := hne
  have h1 := minpoly_dvd_phiPoly hA
  rwa [mem_minpolyClass_iff.mp (hS hA)] at h1

/-- If `p` and `q` are coprime polynomials in `F[X]`, then `scalarPoly n (p * q)` divides any
matrix polynomial in `(Matrix n n F)[X]` divisible by both `scalarPoly n p` and
`scalarPoly n q`. -/
theorem scalarPoly_mul_dvd_of_isCoprime {n : Type*} [Fintype n] [DecidableEq n]
    {p q : F[X]} (hcop : IsCoprime p q) {f : (Matrix n n F)[X]}
    (hp : scalarPoly n p ∣ f) (hq : scalarPoly n q ∣ f) :
    scalarPoly n (p * q) ∣ f := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨g₁, rfl⟩ := hp
  obtain ⟨g₂, hg₂⟩ := hq
  refine ⟨scalarPoly n u * g₂ + scalarPoly n v * g₁, ?_⟩
  have h1 : scalarPoly n u * scalarPoly n p + scalarPoly n v * scalarPoly n q = 1 := by
    rw [← scalarPoly_mul, ← scalarPoly_mul, ← scalarPoly_add, huv, scalarPoly_one]
  calc
    scalarPoly n p * g₁ = 1 * (scalarPoly n p * g₁) := (one_mul _).symm
    _ = scalarPoly n u * scalarPoly n p * (scalarPoly n q * g₂) +
          scalarPoly n v * scalarPoly n q * (scalarPoly n p * g₁) := by
            rw [← h1, add_mul]
            congr 1
            rw [hg₂]
    _ = scalarPoly n (p * q) * (scalarPoly n u * g₂) +
          scalarPoly n (p * q) * (scalarPoly n v * g₁) := by
            congr 1
            · rw [← mul_assoc (scalarPoly n u * scalarPoly n p), ← scalarPoly_mul,
                ← scalarPoly_mul, show u * p * q = p * q * u by ring, scalarPoly_mul, mul_assoc]
            · rw [← mul_assoc (scalarPoly n v * scalarPoly n q), ← scalarPoly_mul,
                ← scalarPoly_mul, show v * q * p = p * q * v by ring, scalarPoly_mul, mul_assoc]
    _ = scalarPoly n (p * q) * (scalarPoly n u * g₂ + scalarPoly n v * g₁) :=
          (mul_add _ _ _).symm

/-- If `S₀ ⊆ S` and `S₀` is core, then `scalarPoly n (phiPoly F S₀)` divides every polynomial in
`nullIdeal S`. -/
theorem scalarPoly_phiPoly_dvd_of_subset_of_isCore [Finite F]
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {S₀ S : Set (Matrix n n F)} (hsub : S₀ ⊆ S) (hcore : IsCore S₀)
    {f : (Matrix n n F)[X]} (hf : f ∈ nullIdeal S) :
    scalarPoly n (phiPoly F S₀) ∣ f := by
  have hf₀ : f ∈ nullIdeal S₀ := nullIdeal_antitone hsub hf
  let p := scalarPoly n (phiPoly F S₀)
  have hp : p.Monic := scalarPoly_monic n (phiPoly_monic S₀)
  have hdiv := Polynomial.modByMonic_add_div f p
  have hcomm : p * (f /ₘ p) = (f /ₘ p) * p :=
    (commute_scalarPoly n (phiPoly F S₀) (f /ₘ p)).eq
  have hr : f %ₘ p ∈ nullIdeal S₀ := by
    have hqp : p * (f /ₘ p) ∈ nullIdeal S₀ := by
      rw [hcomm]
      exact Ideal.mul_mem_left (nullIdeal S₀) _ (scalarPoly_phiPoly_mem_nullIdeal S₀)
    have hsub_eq : f %ₘ p = f - p * (f /ₘ p) := eq_sub_of_add_eq hdiv
    rw [hsub_eq]
    exact Ideal.sub_mem (nullIdeal S₀) hf₀ hqp
  have hr0 : f %ₘ p = 0 := by
    by_contra hne
    have hlt := Polynomial.degree_modByMonic_lt f hp
    have hnat : (f %ₘ p).natDegree < p.natDegree := by
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hp.ne_zero] at hlt
      exact Nat.cast_lt.mp hlt
    rw [scalarPoly_natDegree] at hnat
    exact absurd ((isCore_iff_forall_natDegree_ge S₀).mp hcore (f %ₘ p) hr hne)
      (not_le_of_gt hnat)
  rw [hr0, zero_add] at hdiv
  exact ⟨f /ₘ p, hdiv.symm⟩

/-- If `α ∈ lModule T r` and `X - C r ∣ p`, then `C α * scalarPoly (Fin 2) p ∈ nullIdeal T`. -/
theorem C_mul_scalarPoly_mem_nullIdeal_of_lModule {T : Set (Matrix (Fin 2) (Fin 2) F)}
    {r : F} {α : Matrix (Fin 2) (Fin 2) F} (hα : α ∈ lModule T r)
    {p : F[X]} (hdvd : X - C r ∣ p) :
    C α * scalarPoly (Fin 2) p ∈ nullIdeal T := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [mem_nullIdeal_iff]
  intro B hB
  rw [eval_C_mul_scalarPoly, map_mul, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, ← mul_assoc, mem_lModule_iff.mp hα B hB, zero_mul]

/-- For a nonzero matrix `α` and a monic polynomial `p`, `C α * scalarPoly n p` is nonzero and has
`natDegree` equal to `p.natDegree`. -/
theorem natDegree_C_mul_scalarPoly {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {α : Matrix n n F} (hα : α ≠ 0) {p : F[X]} (hp : p.Monic) :
    C α * scalarPoly n p ≠ 0 ∧ (C α * scalarPoly n p).natDegree = p.natDegree := by
  have hm : (scalarPoly n p).Monic := scalarPoly_monic n hp
  have hcomm : C α * scalarPoly n p = scalarPoly n p * C α :=
    (commute_scalarPoly n p (C α)).eq.symm
  rw [hcomm]
  refine ⟨?_, ?_⟩
  · intro h0
    have h0' : scalarPoly n p * C α = scalarPoly n p * 0 := by rw [h0, mul_zero]
    exact hα (C_eq_zero.mp (hm.isRegular.left h0'))
  · rw [hm.natDegree_mul' (C_ne_zero.mpr hα), scalarPoly_natDegree, natDegree_C, add_zero]

end NullIdealDivisibility

section SQDLModules

variable {F : Type*} [Field F]

/-- For any singleton subset `S` of `minpolyClass F m` where `m = (X - C a) * (X - C b)`, both
`L`-modules `lModule S a` and `lModule S b` are nonzero. -/
theorem lModule_ne_bot_of_ncard_eq_one {m : F[X]} {a b : F}
    (hm : m = (X - C a) * (X - C b)) {S : Set (Matrix (Fin 2) (Fin 2) F)}
    (hS : S ⊆ minpolyClass F m) (h1 : S.ncard = 1) :
    lModule S a ≠ ⊥ ∧ lModule S b ≠ ⊥ := by
  obtain ⟨A, rfl⟩ := Set.ncard_eq_one.mp h1
  have hA : A ∈ minpolyClass F m := hS (Set.mem_singleton A)
  exact ⟨(isAtom_lModule_singleton hm (.inl rfl) hA).1,
    (isAtom_lModule_singleton hm (.inr rfl) hA).1⟩

/-- Any nonzero `L`-module `lModule S r` of a nonempty subset `S ⊆ minpolyClass F ((X - C a) *
(X - C b))` at a root `r = a ∨ r = b` is a minimal left ideal of `M_2(F)`. -/
theorem isAtom_lModule_of_ne_bot {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F m)
    (hne : S.Nonempty) (hL : lModule S r ≠ ⊥) :
    IsAtom (lModule S r) := by
  obtain ⟨A, hAS⟩ := hne
  have hAt : IsAtom (lModule {A} r) := isAtom_lModule_singleton hm hr (hS hAS)
  have hle : lModule S r ≤ lModule {A} r := fun α hα =>
    mem_lModule_iff.mpr fun B hB => by
      rw [Set.mem_singleton_iff.mp hB]
      exact mem_lModule_iff.mp hα A hAS
  rw [(hAt.le_iff.mp hle).resolve_left hL]
  exact hAt

private lemma sqd_minpoly_annihilates {m : F[X]} {a b : F}
    (hm : m = (X - C a) * (X - C b)) {B : Matrix (Fin 2) (Fin 2) F}
    (hB : B ∈ minpolyClass F m) :
    (B - a • 1) * (B - b • 1) = 0 ∧ (B - b • 1) * (B - a • 1) = 0 := by
  have hev := minpoly.aeval F B
  rw [mem_minpolyClass_iff.mp hB, hm] at hev
  simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hev
  have hcomm : (B - b • 1) * (B - a • 1) = (B - a • 1) * (B - b • 1) := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_smul, mul_comm b a]
    abel
  exact ⟨hev, hcomm.trans hev⟩

private lemma lin_rem_mul_sub_eq_zero {α β B : Matrix (Fin 2) (Fin 2) F} {r s : F}
    (hlin : α * B + β = 0) (hquad : (B - s • 1) * (B - r • 1) = 0) :
    (s • α + β) * (B - r • 1) = 0 := by
  have hB : B * (B - r • 1) = s • (B - r • 1) := by
    have h0 : B * (B - r • 1) - (s • (1 : Matrix (Fin 2) (Fin 2) F)) * (B - r • 1) = 0 := by
      rwa [← sub_mul]
    rw [Matrix.smul_mul, one_mul] at h0
    exact sub_eq_zero.mp h0
  calc
    (s • α + β) * (B - r • 1) =
        α * (s • (B - r • 1)) + β * (B - r • 1) := by
          rw [add_mul, Matrix.smul_mul, Matrix.mul_smul]
    _ = α * (B * (B - r • 1)) + β * (B - r • 1) := by rw [hB]
    _ = (α * B + β) * (B - r • 1) := by rw [← mul_assoc, ← add_mul]
    _ = 0 := by rw [hlin, zero_mul]

private lemma sqd_decomp_lin_identity {a b : F} (hab : a ≠ b)
    (α β : Matrix (Fin 2) (Fin 2) F) :
    C ((b - a)⁻¹ • (b • α + β)) * (X - C (Matrix.scalar (Fin 2) a)) +
        C ((a - b)⁻¹ • (a • α + β)) * (X - C (Matrix.scalar (Fin 2) b)) =
      C α * X + C β := by
  let α₁ : Matrix (Fin 2) (Fin 2) F := (b - a)⁻¹ • (b • α + β)
  let α₂ : Matrix (Fin 2) (Fin 2) F := (a - b)⁻¹ • (a • α + β)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hinv : (a - b)⁻¹ = -(b - a)⁻¹ := by
    rw [show a - b = -(b - a) by ring, inv_neg]
  have hsum : α₁ + α₂ = α := by
    calc
      α₁ + α₂ = (b - a)⁻¹ • (b • α + β) - (b - a)⁻¹ • (a • α + β) := by
            dsimp only [α₁, α₂]
            rw [hinv, neg_smul, ← sub_eq_add_neg]
      _ = (b - a)⁻¹ • ((b • α + β) - (a • α + β)) := (smul_sub _ _ _).symm
      _ = (b - a)⁻¹ • ((b - a) • α) := by
            congr 1; rw [sub_smul]; abel
      _ = α := by rw [smul_smul, inv_mul_cancel₀ hba, one_smul]
  have hconst : a • α₁ + b • α₂ = -β := by
    calc
      a • α₁ + b • α₂ =
          (b - a)⁻¹ • (a • (b • α + β)) - (b - a)⁻¹ • (b • (a • α + β)) := by
            dsimp only [α₁, α₂]
            rw [hinv, neg_smul, smul_neg, ← sub_eq_add_neg,
              smul_comm a (b - a)⁻¹, smul_comm b (b - a)⁻¹]
      _ = (b - a)⁻¹ • (a • (b • α + β) - b • (a • α + β)) := (smul_sub _ _ _).symm
      _ = (b - a)⁻¹ • (-(b - a) • β) := by
            congr 1
            rw [smul_add, smul_add, smul_smul, smul_smul, mul_comm a b, neg_smul, sub_smul]
            abel
      _ = -β := by
            rw [neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hba, one_smul]
  have hsc : ∀ (M : Matrix (Fin 2) (Fin 2) F) (r : F),
      C M * (X - C (Matrix.scalar (Fin 2) r)) = C M * X - C (r • M) := fun M r => by
    rw [mul_sub, ← C_mul, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      mul_one]
  rw [hsc α₁ a, hsc α₂ b]
  calc
    (C α₁ * X - C (a • α₁)) + (C α₂ * X - C (b • α₂)) =
        (C α₁ + C α₂) * X - (C (a • α₁) + C (b • α₂)) := by rw [add_mul]; abel
    _ = C (α₁ + α₂) * X - C (a • α₁ + b • α₂) := by rw [← C_add, ← C_add]
    _ = C α * X + C β := by rw [hsum, hconst, C_neg, sub_neg_eq_add]

/-- Every polynomial `f ∈ nullIdeal S` for `S ⊆ minpolyClass F m` with
`m = (X - C a) * (X - C b)` (`a ≠ b`) decomposes as
`g * scalarPoly (Fin 2) m + C α₁ * (X - C (Matrix.scalar (Fin 2) a)) +`
`C α₂ * (X - C (Matrix.scalar (Fin 2) b))` for `α₁ ∈ lModule S a` and `α₂ ∈ lModule S b`. -/
theorem nullIdeal_sqd_decomp {m : F[X]} {a b : F}
    (hm : m = (X - C a) * (X - C b)) (hab : a ≠ b)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F m)
    {f : (Matrix (Fin 2) (Fin 2) F)[X]} (hf : f ∈ nullIdeal S) :
    ∃ g : (Matrix (Fin 2) (Fin 2) F)[X], ∃ α₁ ∈ lModule S a, ∃ α₂ ∈ lModule S b,
      f = g * scalarPoly (Fin 2) m +
        C α₁ * (X - C (Matrix.scalar (Fin 2) a)) +
        C α₂ * (X - C (Matrix.scalar (Fin 2) b)) := by
  let p := scalarPoly (Fin 2) m
  have hm_mon : m.Monic := hm ▸ (monic_X_sub_C a).mul (monic_X_sub_C b)
  have hm_deg : m.natDegree = 2 := by
    rw [hm, natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hp_mon : p.Monic := scalarPoly_monic (Fin 2) hm_mon
  have hp_deg : p.natDegree = 2 := by rw [scalarPoly_natDegree, hm_deg]
  have hp_null : p ∈ nullIdeal S := mem_nullIdeal_iff.mpr fun B hB => by
    rw [eval_scalarPoly, ← mem_minpolyClass_iff.mp (hS hB), minpoly.aeval]
  have hdiv := Polynomial.modByMonic_add_div f p
  have hcomm : p * (f /ₘ p) = (f /ₘ p) * p :=
    (commute_scalarPoly (Fin 2) m (f /ₘ p)).eq
  let r := f %ₘ p
  have hr_null : r ∈ nullIdeal S := by
    have hqp : p * (f /ₘ p) ∈ nullIdeal S := by
      rw [hcomm]
      exact Ideal.mul_mem_left (nullIdeal S) _ hp_null
    have hsub : r = f - p * (f /ₘ p) := eq_sub_of_add_eq hdiv
    rw [hsub]
    exact Ideal.sub_mem (nullIdeal S) hf hqp
  have hr_deg : r.natDegree ≤ 1 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hlt := Polynomial.degree_modByMonic_lt f hp_mon
      have hnat : r.natDegree < p.natDegree := by
        rw [Polynomial.degree_eq_natDegree hr0,
          Polynomial.degree_eq_natDegree hp_mon.ne_zero] at hlt
        exact Nat.cast_lt.mp hlt
      omega
  have hr_eq : r = C (r.coeff 1) * X + C (r.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hr_deg
  let α := r.coeff 1
  let β := r.coeff 0
  have hlin : ∀ B ∈ S, α * B + β = 0 := fun B hB => by
    have hev := mem_nullIdeal_iff.mp hr_null B hB
    rwa [hr_eq, eval_add, eval_mul_X, eval_C, eval_C] at hev
  let α₁ : Matrix (Fin 2) (Fin 2) F := (b - a)⁻¹ • (b • α + β)
  let α₂ : Matrix (Fin 2) (Fin 2) F := (a - b)⁻¹ • (a • α + β)
  have hα₁ : α₁ ∈ lModule S a := mem_lModule_iff.mpr fun B hB => by
    have hmul := lin_rem_mul_sub_eq_zero (hlin B hB) (sqd_minpoly_annihilates hm (hS hB)).2
    dsimp only [α₁]
    rw [Matrix.smul_mul, hmul, smul_zero]
  have hα₂ : α₂ ∈ lModule S b := mem_lModule_iff.mpr fun B hB => by
    have hmul := lin_rem_mul_sub_eq_zero (hlin B hB) (sqd_minpoly_annihilates hm (hS hB)).1
    dsimp only [α₂]
    rw [Matrix.smul_mul, hmul, smul_zero]
  refine ⟨f /ₘ p, α₁, hα₁, α₂, hα₂, ?_⟩
  rw [add_assoc, sqd_decomp_lin_identity hab α β, ← hr_eq, ← hcomm, add_comm, hdiv]

/-- If `S ⊆ minpolyClass F ((X - C a) * (X - C b))` (`a ≠ b`) satisfies `lModule S a = ⊥`, then
`scalarPoly (Fin 2) (X - C b)` divides every polynomial in `nullIdeal S`. -/
theorem scalarPoly_X_sub_snd_dvd_of_lModule_eq_bot {a b : F} (hab : a ≠ b)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F ((X - C a) * (X - C b)))
    (hLa : lModule S a = ⊥) {f : (Matrix (Fin 2) (Fin 2) F)[X]} (hf : f ∈ nullIdeal S) :
    scalarPoly (Fin 2) (X - C b) ∣ f := by
  obtain ⟨g, α₁, hα₁, α₂, _, rfl⟩ := nullIdeal_sqd_decomp rfl hab hS hf
  have h1 : α₁ = 0 := by rwa [hLa, Ideal.mem_bot] at hα₁
  rw [h1, C_0, zero_mul, add_zero]
  have hXb : X - C (Matrix.scalar (Fin 2) b) = scalarPoly (Fin 2) (X - C b) := by
    rw [scalarPoly_sub, scalarPoly_X, scalarPoly_C]
  rw [scalarPoly_mul, hXb]
  refine ⟨g * scalarPoly (Fin 2) (X - C a) + C α₂, ?_⟩
  rw [mul_add]
  congr 1
  · calc
      g * (scalarPoly (Fin 2) (X - C a) * scalarPoly (Fin 2) (X - C b)) =
          g * (scalarPoly (Fin 2) (X - C b) * scalarPoly (Fin 2) (X - C a)) := by
            rw [← scalarPoly_mul, mul_comm (X - C a) (X - C b), scalarPoly_mul]
      _ = (g * scalarPoly (Fin 2) (X - C b)) * scalarPoly (Fin 2) (X - C a) :=
            (mul_assoc _ _ _).symm
      _ = (scalarPoly (Fin 2) (X - C b) * g) * scalarPoly (Fin 2) (X - C a) := by
            rw [(commute_scalarPoly (Fin 2) (X - C b) g).eq]
      _ = scalarPoly (Fin 2) (X - C b) * (g * scalarPoly (Fin 2) (X - C a)) :=
            mul_assoc _ _ _
  · exact (commute_scalarPoly (Fin 2) (X - C b) (C α₂)).eq.symm

/-- If `S ⊆ minpolyClass F ((X - C a) * (X - C b))` (`a ≠ b`) satisfies `lModule S b = ⊥`, then
`scalarPoly (Fin 2) (X - C a)` divides every polynomial in `nullIdeal S`. -/
theorem scalarPoly_X_sub_fst_dvd_of_lModule_eq_bot {a b : F} (hab : a ≠ b)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F ((X - C a) * (X - C b)))
    (hLb : lModule S b = ⊥) {f : (Matrix (Fin 2) (Fin 2) F)[X]} (hf : f ∈ nullIdeal S) :
    scalarPoly (Fin 2) (X - C a) ∣ f := by
  have hS' : S ⊆ minpolyClass F ((X - C b) * (X - C a)) := by rwa [mul_comm]
  exact scalarPoly_X_sub_snd_dvd_of_lModule_eq_bot hab.symm hS' hLb hf

end SQDLModules

section TwoSQDCore

variable {F : Type*} [Field F]

/-- For nonempty subsets `T₁ ⊆ minpolyClass F ((X - C a) * (X - C b))` and
`T₂ ⊆ minpolyClass F ((X - C b) * (X - C c))` with `b ≠ c` and `a ≠ c`,
`phiPoly F (T₁ ∪ T₂) = (X - C a) * (X - C b) * (X - C c)`. -/
theorem phiPoly_union_two_sqd [Finite F] {a b c : F} (hbc : b ≠ c) (hac : a ≠ c)
    {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) F)}
    (hT₁ : T₁ ⊆ minpolyClass F ((X - C a) * (X - C b))) (hT₁ne : T₁.Nonempty)
    (hT₂ : T₂ ⊆ minpolyClass F ((X - C b) * (X - C c))) (hT₂ne : T₂.Nonempty) :
    phiPoly F (T₁ ∪ T₂) = (X - C a) * (X - C b) * (X - C c) := by
  have hm₃ : ((X - C a) * (X - C b) * (X - C c)).Monic :=
    ((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c)
  apply Polynomial.eq_of_monic_of_associated (phiPoly_monic (T₁ ∪ T₂)) hm₃
  rw [← dvd_dvd_iff_associated]
  refine ⟨phiPoly_dvd_iff.mpr fun A hA => ?_, ?_⟩
  · rcases hA with hA | hA
    · rw [mem_minpolyClass_iff.mp (hT₁ hA)]
      exact dvd_mul_right _ _
    · rw [mem_minpolyClass_iff.mp (hT₂ hA), mul_assoc]
      exact dvd_mul_left _ _
  · obtain ⟨A₁, hA₁⟩ := hT₁ne
    obtain ⟨A₂, hA₂⟩ := hT₂ne
    have hd₁ : (X - C a) * (X - C b) ∣ phiPoly F (T₁ ∪ T₂) := by
      have hm := minpoly_dvd_phiPoly (S := T₁ ∪ T₂) (Set.mem_union_left T₂ hA₁)
      rwa [mem_minpolyClass_iff.mp (hT₁ hA₁)] at hm
    have hd₂ : (X - C b) * (X - C c) ∣ phiPoly F (T₁ ∪ T₂) := by
      have hm := minpoly_dvd_phiPoly (S := T₁ ∪ T₂) (Set.mem_union_right T₁ hA₂)
      rwa [mem_minpolyClass_iff.mp (hT₂ hA₂)] at hm
    have hdc : X - C c ∣ phiPoly F (T₁ ∪ T₂) := (dvd_mul_left _ _).trans hd₂
    have hcop : IsCoprime ((X - C a) * (X - C b)) (X - C c) :=
      (isCoprime_X_sub_C_of_ne hac).mul_left (isCoprime_X_sub_C_of_ne hbc)
    exact hcop.mul_dvd hd₁ hdc

private lemma union_two_sqd_deg3 {a b c : F} :
    ((X - C a) * (X - C b) * (X - C c)).natDegree = 3 := by
  have hab0 : (X - C a) * (X - C b) ≠ 0 :=
    ((monic_X_sub_C a).mul (monic_X_sub_C b)).ne_zero
  rw [natDegree_mul hab0 (monic_X_sub_C c).ne_zero,
    natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero,
    natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]

private lemma union_two_sqd_deg2 (a c : F) :
    ((X - C a) * (X - C c)).natDegree = 2 := by
  rw [natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C c).ne_zero,
    natDegree_X_sub_C, natDegree_X_sub_C]

/-- For distinct `a, b, c : F` and nonempty subsets `T₁ ⊆ minpolyClass F ((X - C a) * (X - C b))`
and `T₂ ⊆ minpolyClass F ((X - C b) * (X - C c))` satisfying `lModule T₁ b = ⊥` and
`lModule T₂ b = ⊥`, `T₁ ∪ T₂` is core iff `lModule T₁ a ⊓ lModule T₂ c = ⊥`. -/
theorem isCore_union_two_sqd_iff [Finite F] {a b c : F}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) F)}
    (hT₁ : T₁ ⊆ minpolyClass F ((X - C a) * (X - C b))) (hT₁ne : T₁.Nonempty)
    (hT₁b : lModule T₁ b = ⊥)
    (hT₂ : T₂ ⊆ minpolyClass F ((X - C b) * (X - C c))) (hT₂ne : T₂.Nonempty)
    (hT₂b : lModule T₂ b = ⊥) :
    IsCore (T₁ ∪ T₂) ↔ lModule T₁ a ⊓ lModule T₂ c = ⊥ := by
  have hphi := phiPoly_union_two_sqd hbc hac hT₁ hT₁ne hT₂ hT₂ne
  have hmon_ac : ((X - C a) * (X - C c)).Monic := (monic_X_sub_C a).mul (monic_X_sub_C c)
  constructor
  · intro hcore
    by_contra hne_bot
    obtain ⟨α, hα, hα0⟩ := (Submodule.ne_bot_iff _).mp hne_bot
    rw [Ideal.mem_inf] at hα
    let f := C α * scalarPoly (Fin 2) ((X - C a) * (X - C c))
    have hf1 : f ∈ nullIdeal T₁ :=
      C_mul_scalarPoly_mem_nullIdeal_of_lModule hα.1 (dvd_mul_right _ _)
    have hf2 : f ∈ nullIdeal T₂ :=
      C_mul_scalarPoly_mem_nullIdeal_of_lModule hα.2 (dvd_mul_left _ _)
    have hf_mem : f ∈ nullIdeal (T₁ ∪ T₂) := by
      rw [nullIdeal_union, Ideal.mem_inf]
      exact ⟨hf1, hf2⟩
    obtain ⟨hf0, hfdeg⟩ := natDegree_C_mul_scalarPoly (n := Fin 2) hα0 hmon_ac
    have hge := (isCore_iff_forall_natDegree_ge (T₁ ∪ T₂)).mp hcore f hf_mem hf0
    rw [hphi, union_two_sqd_deg3, hfdeg, union_two_sqd_deg2] at hge
    omega
  · intro hinf
    by_contra hnc
    rw [isCore_iff_forall_natDegree_ge, hphi, union_two_sqd_deg3] at hnc
    push Not at hnc
    obtain ⟨f, hf, hf0, hflt⟩ := hnc
    rw [nullIdeal_union, Ideal.mem_inf] at hf
    have hd1 : scalarPoly (Fin 2) (X - C a) ∣ f :=
      scalarPoly_X_sub_fst_dvd_of_lModule_eq_bot hab hT₁ hT₁b hf.1
    have hd2 : scalarPoly (Fin 2) (X - C c) ∣ f :=
      scalarPoly_X_sub_snd_dvd_of_lModule_eq_bot hbc hT₂ hT₂b hf.2
    obtain ⟨q, hq⟩ := scalarPoly_mul_dvd_of_isCoprime (isCoprime_X_sub_C_of_ne hac) hd1 hd2
    have hq0 : q ≠ 0 := fun h => hf0 (by rw [hq, h, mul_zero])
    have hdeg_eq : f.natDegree = 2 + q.natDegree := by
      rw [hq, (scalarPoly_monic (Fin 2) hmon_ac).natDegree_mul' hq0, scalarPoly_natDegree,
        union_two_sqd_deg2]
    have hq_deg0 : q.natDegree = 0 := by omega
    let α : Matrix (Fin 2) (Fin 2) F := q.coeff 0
    have hq_eq : q = C α := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
    have hα0 : α ≠ 0 := fun h => hq0 (by rw [hq_eq, h, C_0])
    have hf_eq : f = C α * scalarPoly (Fin 2) ((X - C a) * (X - C c)) := by
      rw [hq, hq_eq]
      exact (commute_scalarPoly (Fin 2) ((X - C a) * (X - C c)) (C α)).eq
    have hα1 : α ∈ lModule T₁ a := mem_lModule_iff.mpr fun A hA => by
      have hev := mem_nullIdeal_iff.mp hf.1 A hA
      rw [hf_eq, eval_C_mul_scalarPoly] at hev
      simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hev
      have hAc : A - c • (1 : Matrix (Fin 2) (Fin 2) F) = (A - b • 1) + (b - c) • 1 := by
        rw [sub_smul]; abel
      have hAmin := (sqd_minpoly_annihilates rfl (hT₁ hA)).1
      have hprod : (A - a • (1 : Matrix (Fin 2) (Fin 2) F)) * (A - c • 1) =
          (b - c) • (A - a • 1) := by
        rw [hAc, mul_add, hAmin, zero_add, Matrix.mul_smul, mul_one]
      rw [hprod, Matrix.mul_smul] at hev
      exact (smul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hbc)
    have hα2 : α ∈ lModule T₂ c := mem_lModule_iff.mpr fun B hB => by
      have hev := mem_nullIdeal_iff.mp hf.2 B hB
      rw [hf_eq, eval_C_mul_scalarPoly] at hev
      simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hev
      have hBa : B - a • (1 : Matrix (Fin 2) (Fin 2) F) = (B - b • 1) + (b - a) • 1 := by
        rw [sub_smul]; abel
      have hBmin := (sqd_minpoly_annihilates rfl (hT₂ hB)).1
      have hprod : (B - a • (1 : Matrix (Fin 2) (Fin 2) F)) * (B - c • 1) =
          (b - a) • (B - c • 1) := by
        rw [hBa, add_mul, hBmin, zero_add, Matrix.smul_mul, one_mul]
      rw [hprod, Matrix.mul_smul] at hev
      exact (smul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hab.symm)
    have hbot : α ∈ (⊥ : Ideal (Matrix (Fin 2) (Fin 2) F)) := by
      rw [← hinf, Ideal.mem_inf]
      exact ⟨hα1, hα2⟩
    exact hα0 (Ideal.mem_bot.mp hbot)

/-- Under the hypotheses of `isCore_union_two_sqd_iff`, if `lModule T₁ a` and `lModule T₂ c`
are minimal left ideals of `M_2(F)`, then `T₁ ∪ T₂` is core iff
`lModule T₁ a ≠ lModule T₂ c`. -/
theorem isCore_union_two_sqd_iff_lModule_ne [Finite F] {a b c : F}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) F)}
    (hT₁ : T₁ ⊆ minpolyClass F ((X - C a) * (X - C b))) (hT₁ne : T₁.Nonempty)
    (hT₁b : lModule T₁ b = ⊥) (hT₁a : IsAtom (lModule T₁ a))
    (hT₂ : T₂ ⊆ minpolyClass F ((X - C b) * (X - C c))) (hT₂ne : T₂.Nonempty)
    (hT₂b : lModule T₂ b = ⊥) (hT₂c : IsAtom (lModule T₂ c)) :
    IsCore (T₁ ∪ T₂) ↔ lModule T₁ a ≠ lModule T₂ c := by
  rw [isCore_union_two_sqd_iff hab hbc hac hT₁ hT₁ne hT₁b hT₂ hT₂ne hT₂b]
  constructor
  · intro hinf heq
    rw [heq, inf_idem] at hinf
    exact hT₂c.1 hinf
  · intro hne
    rcases hT₁a.le_iff.mp (inf_le_left : lModule T₁ a ⊓ lModule T₂ c ≤ lModule T₁ a) with h | h
    · exact h
    · exfalso
      have hle : lModule T₁ a ≤ lModule T₂ c := h ▸ inf_le_right
      exact hne ((hT₂c.le_iff.mp hle).resolve_left hT₁a.1)

end TwoSQDCore

end Papers.arxiv_2405_04106
