module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.Defs

/-!
# Long-Range Bilinear Spinless Fermion Model (`Model_1`)

This module defines the Jordan–Wigner spinless fermionic annihilation and creation operators
on finite site-occupation configurations `Λ → Fin 2`, verifies the canonical anticommutation
relations (`{c_i, c_j} = 0` and `{c_i, c_j†} = δ_{i,j} 1`), defines the long-range bilinear
hopping Hamiltonian (Eq. `Model_1` of `Thermal_area_main.tex`), and proves Hermiticity, using
only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.04172».fermionAnnihilate`, `fermionCreate`: Jordan–Wigner fermionic
  annihilation and creation matrices `c_i` and `c_i†` on `Λ → Fin 2`.
- `Papers.«arxiv-2404.04172».fermionAnnihilate_anticomm`,
  `fermionAnnihilate_create_anticomm`: canonical fermionic anticommutation relations.
- `Papers.«arxiv-2404.04172».model1Hamiltonian`, `isHermitian_model1Hamiltonian`: bilinear
  long-range fermion hopping Hamiltonian and its Hermiticity for real hopping amplitudes.

## Source correspondence

`Thermal_area_main.tex` (`v3`):
- Long-range bilinear fermion system (`Model_1`): `fermionAnnihilate`, `fermionCreate`,
  `model1Hamiltonian`, `isHermitian_model1Hamiltonian`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix

/-- Jordan–Wigner sign factor `(-1)^{∑_{k < i} σ_k}` along the site enumeration `e`. -/
def jwSign {Λ : Type*} [Fintype Λ] {n : ℕ} (e : Λ ≃ Fin n) (i : Λ)
    (σ : Λ → Fin 2) : ℂ :=
  ∏ k : Λ, if e k < e i then (-1 : ℂ) ^ (σ k : ℕ) else 1

private lemma jwSign_mul_self {Λ : Type*} [Fintype Λ] {n : ℕ} (e : Λ ≃ Fin n) (i : Λ)
    (σ : Λ → Fin 2) : jwSign e i σ * jwSign e i σ = 1 := by
  rw [jwSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  split_ifs
  · have h2 : (σ k : ℕ) = 0 ∨ (σ k : ℕ) = 1 := by have := (σ k).isLt; omega
    rcases h2 with h0 | h0 <;> simp [h0]
  · simp

private lemma star_jwSign {Λ : Type*} [Fintype Λ] {n : ℕ} (e : Λ ≃ Fin n) (i : Λ)
    (σ : Λ → Fin 2) : star (jwSign e i σ) = jwSign e i σ := by
  simp only [jwSign, star_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

private lemma jwSign_update_self {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (e : Λ ≃ Fin n) (i : Λ) (σ : Λ → Fin 2) (x : Fin 2) :
    jwSign e i (Function.update σ i x) = jwSign e i σ := by
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs with hlt
  · have hki : k ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hlt
    rw [Function.update_of_ne hki]
  · rfl

private lemma jwSign_update_gt {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    {e : Λ ≃ Fin n} {i j : Λ} (hij : e i < e j) (σ : Λ → Fin 2) (x : Fin 2) :
    jwSign e i (Function.update σ j x) = jwSign e i σ := by
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs with hlt
  · have hkj : k ≠ j := fun h ↦ by subst h; exact lt_asymm hij hlt
    rw [Function.update_of_ne hkj]
  · rfl

private lemma jwSign_update_lt_flip {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    {e : Λ ≃ Fin n} {i j : Λ} (hji : e j < e i) {σ : Λ → Fin 2} {x : Fin 2}
    (hx : x ≠ σ j) :
    jwSign e i (Function.update σ j x) = -jwSign e i σ := by
  rw [jwSign, jwSign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [hji, ↓reduceIte, Function.update_self]
  have hrest :
      (∏ k ∈ Finset.univ.erase j,
        if e k < e i then (-1 : ℂ) ^ (Function.update σ j x k : ℕ) else 1) =
        ∏ k ∈ Finset.univ.erase j, if e k < e i then (-1 : ℂ) ^ (σ k : ℕ) else 1 := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hrest]
  have hopp : (-1 : ℂ) ^ (x : ℕ) = -((-1 : ℂ) ^ (σ j : ℕ)) := by
    have hne : (x : ℕ) ≠ (σ j : ℕ) := fun h ↦ hx (Fin.ext h)
    have h1 : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by have := x.isLt; omega
    have h2 : (σ j : ℕ) = 0 ∨ (σ j : ℕ) = 1 := by have := (σ j).isLt; omega
    rcases h1 with hx0 | hx0 <;> rcases h2 with hs0 | hs0 <;> simp [hx0, hs0] at hne ⊢
  rw [hopp, neg_mul]

/-- Jordan–Wigner spinless fermionic annihilation operator `c_i` on `Λ → Fin 2` with respect
to a site enumeration `e : Λ ≃ Fin n`. -/
def fermionAnnihilate {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (e : Λ ≃ Fin n) (i : Λ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦
    if σ i = 0 ∧ τ = Function.update σ i 1 then jwSign e i σ else 0

theorem fermionAnnihilate_def {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (e : Λ ≃ Fin n) (i : Λ) :
    fermionAnnihilate e i = Matrix.of fun σ τ ↦
      if σ i = 0 ∧ τ = Function.update σ i 1 then jwSign e i σ else 0 := by rfl

@[simp, grind =]
theorem fermionAnnihilate_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (e : Λ ≃ Fin n) (i : Λ) (σ τ : Λ → Fin 2) :
    fermionAnnihilate e i σ τ =
      if σ i = 0 ∧ τ = Function.update σ i 1 then jwSign e i σ else 0 := by rfl

/-- Jordan–Wigner spinless fermionic creation operator `c_i† = (c_i)ᴴ` on `Λ → Fin 2`. -/
def fermionCreate {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (e : Λ ≃ Fin n) (i : Λ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  (fermionAnnihilate e i)ᴴ

theorem fermionCreate_def {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (e : Λ ≃ Fin n) (i : Λ) :
    fermionCreate e i = (fermionAnnihilate e i)ᴴ := by rfl

@[simp, grind =]
theorem fermionCreate_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (e : Λ ≃ Fin n) (i : Λ) (σ τ : Λ → Fin 2) :
    fermionCreate e i σ τ =
      if σ i = 1 ∧ τ = Function.update σ i 0 then jwSign e i σ else 0 := by
  rw [fermionCreate_def, conjTranspose_apply, fermionAnnihilate_apply]
  have heq : (τ i = 0 ∧ σ = Function.update τ i 1) ↔
      (σ i = 1 ∧ τ = Function.update σ i 0) := by
    constructor
    · rintro ⟨hτ0, rfl⟩
      refine ⟨by simp, ?_⟩
      ext k; by_cases hk : k = i <;> simp [hk, hτ0]
    · rintro ⟨hσ1, rfl⟩
      refine ⟨by simp, ?_⟩
      ext k; by_cases hk : k = i <;> simp [hk, hσ1]
  by_cases h : τ i = 0 ∧ σ = Function.update τ i 1
  · have h' := heq.mp h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), star_jwSign, h'.2, jwSign_update_self]
  · have h' : ¬(σ i = 1 ∧ τ = Function.update σ i 0) := fun x ↦ h (heq.mpr x)
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'), star_zero]

private lemma fermionAnnihilate_mul_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (e : Λ ≃ Fin n) (i j : Λ) (σ τ : Λ → Fin 2) :
    (fermionAnnihilate e i * fermionAnnihilate e j) σ τ =
      if σ i = 0 ∧ Function.update σ i 1 j = 0 ∧
          τ = Function.update (Function.update σ i 1) j 1 then
        jwSign e i σ * jwSign e j (Function.update σ i 1)
      else 0 := by
  rw [Matrix.mul_apply]
  let μ₀ := Function.update σ i 1
  rw [Finset.sum_eq_single μ₀]
  · simp only [fermionAnnihilate_apply, μ₀]
    split_ifs <;> simp_all
  · intro μ _ hμ
    rw [fermionAnnihilate_apply, ite_eq_right_iff.mpr (fun h1 ↦ absurd h1.2 hμ), zero_mul]
  · intro h; exact absurd (Finset.mem_univ μ₀) h

/-- Canonical fermionic anticommutation relation `{c_i, c_j} = 0`. -/
theorem fermionAnnihilate_anticomm {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (e : Λ ≃ Fin n) (i j : Λ) :
    fermionAnnihilate e i * fermionAnnihilate e j +
      fermionAnnihilate e j * fermionAnnihilate e i = 0 := by
  ext σ τ
  simp only [Matrix.add_apply, Matrix.zero_apply, fermionAnnihilate_mul_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hcond :
        (σ i = 0 ∧ Function.update σ i 1 j = 0 ∧
            τ = Function.update (Function.update σ i 1) j 1) ↔
          (σ j = 0 ∧ Function.update σ j 1 i = 0 ∧
            τ = Function.update (Function.update σ j 1) i 1) := by
      simp only [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij),
        Function.update_comm hij]
      tauto
    by_cases h : σ i = 0 ∧ Function.update σ i 1 j = 0 ∧
        τ = Function.update (Function.update σ i 1) j 1
    · have h' := hcond.mp h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn)]
      have hσj0 : σ j = 0 := h'.1
      rcases lt_trichotomy (e i) (e j) with hlt | heq | hgt
      · have hs1 : jwSign e j (Function.update σ i 1) = -jwSign e j σ :=
          jwSign_update_lt_flip hlt (by simp [h.1])
        have hs2 : jwSign e i (Function.update σ j 1) = jwSign e i σ :=
          jwSign_update_gt hlt σ 1
        rw [hs1, hs2]; ring
      · exact absurd (e.injective heq) hij
      · have hs1 : jwSign e j (Function.update σ i 1) = jwSign e j σ :=
          jwSign_update_gt hgt σ 1
        have hs2 : jwSign e i (Function.update σ j 1) = -jwSign e i σ :=
          jwSign_update_lt_flip hgt (by simp [hσj0])
        rw [hs1, hs2]; ring
    · have hn' : ¬(σ j = 0 ∧ Function.update σ j 1 i = 0 ∧
          τ = Function.update (Function.update σ j 1) i 1) := mt hcond.mpr h
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hn'), add_zero]

private lemma fermionAnnihilate_mul_create_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {n : ℕ} (e : Λ ≃ Fin n) (i j : Λ) (σ τ : Λ → Fin 2) :
    (fermionAnnihilate e i * fermionCreate e j) σ τ =
      if σ i = 0 ∧ Function.update σ i 1 j = 1 ∧
          τ = Function.update (Function.update σ i 1) j 0 then
        jwSign e i σ * jwSign e j (Function.update σ i 1)
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update σ i 1)]
  · simp only [fermionAnnihilate_apply, fermionCreate_apply]
    split_ifs <;> simp_all
  · intro μ _ hμ
    rw [fermionAnnihilate_apply, ite_eq_right_iff.mpr (fun h1 ↦ absurd h1.2 hμ), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma fermionCreate_mul_annihilate_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {n : ℕ} (e : Λ ≃ Fin n) (i j : Λ) (σ τ : Λ → Fin 2) :
    (fermionCreate e j * fermionAnnihilate e i) σ τ =
      if σ j = 1 ∧ Function.update σ j 0 i = 0 ∧
          τ = Function.update (Function.update σ j 0) i 1 then
        jwSign e j σ * jwSign e i (Function.update σ j 0)
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update σ j 0)]
  · simp only [fermionCreate_apply, fermionAnnihilate_apply]
    split_ifs <;> simp_all
  · intro μ _ hμ
    rw [fermionCreate_apply, ite_eq_right_iff.mpr (fun h1 ↦ absurd h1.2 hμ), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Canonical fermionic anticommutation relation `{c_i, c_j†} = δ_{i,j} 1`. -/
theorem fermionAnnihilate_create_anticomm {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (e : Λ ≃ Fin n) (i j : Λ) :
    fermionAnnihilate e i * fermionCreate e j + fermionCreate e j * fermionAnnihilate e i =
      if i = j then 1 else 0 := by
  ext σ τ
  simp only [Matrix.add_apply, fermionAnnihilate_mul_create_apply,
    fermionCreate_mul_annihilate_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply]
    have heq1 : (σ i = 0 ∧ Function.update σ i 1 i = 1 ∧
        τ = Function.update (Function.update σ i 1) i 0) ↔ (σ i = 0 ∧ σ = τ) := by
      constructor
      · rintro ⟨hσ0, _, rfl⟩
        refine ⟨hσ0, ?_⟩
        ext k; by_cases hk : k = i <;> simp [hk, hσ0]
      · rintro ⟨hσ0, rfl⟩
        refine ⟨hσ0, by simp, ?_⟩
        ext k; by_cases hk : k = i <;> simp [hk, hσ0]
    have heq2 : (σ i = 1 ∧ Function.update σ i 0 i = 0 ∧
        τ = Function.update (Function.update σ i 0) i 1) ↔ (σ i = 1 ∧ σ = τ) := by
      constructor
      · rintro ⟨hσ1, _, rfl⟩
        refine ⟨hσ1, ?_⟩
        ext k; by_cases hk : k = i <;> simp [hk, hσ1]
      · rintro ⟨hσ1, rfl⟩
        refine ⟨hσ1, by simp, ?_⟩
        ext k; by_cases hk : k = i <;> simp [hk, hσ1]
    have hσi_cases : σ i = 0 ∨ σ i = 1 := by
      have hlt := (σ i).isLt
      by_cases h0 : σ i = 0
      · exact Or.inl h0
      · have hval : (σ i : ℕ) ≠ 0 := fun h ↦ h0 (Fin.ext h)
        exact Or.inr (Fin.ext (by omega))
    rcases hσi_cases with hσ0 | hσ1 <;> by_cases hστ : σ = τ
    · have h1 : σ i = 0 ∧ Function.update σ i 1 i = 1 ∧
          τ = Function.update (Function.update σ i 1) i 0 := heq1.mpr ⟨hσ0, hστ⟩
      have h2 : ¬(σ i = 1 ∧ Function.update σ i 0 i = 0 ∧
          τ = Function.update (Function.update σ i 0) i 1) := by
        rw [heq2]; simp [hσ0]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hστ hn), add_zero,
        jwSign_update_self, jwSign_mul_self]
    · have h1 : ¬(σ i = 0 ∧ Function.update σ i 1 i = 1 ∧
          τ = Function.update (Function.update σ i 1) i 0) := by
        rw [heq1]; simp [hστ]
      have h2 : ¬(σ i = 1 ∧ Function.update σ i 0 i = 0 ∧
          τ = Function.update (Function.update σ i 0) i 1) := by
        rw [heq2]; simp [hστ]
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hστ), add_zero]
    · have h1 : ¬(σ i = 0 ∧ Function.update σ i 1 i = 1 ∧
          τ = Function.update (Function.update σ i 1) i 0) := by
        rw [heq1]; simp [hσ1]
      have h2 : σ i = 1 ∧ Function.update σ i 0 i = 0 ∧
          τ = Function.update (Function.update σ i 0) i 1 := heq2.mpr ⟨hσ1, hστ⟩
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hστ hn), zero_add,
        jwSign_update_self, jwSign_mul_self]
    · have h1 : ¬(σ i = 0 ∧ Function.update σ i 1 i = 1 ∧
          τ = Function.update (Function.update σ i 1) i 0) := by
        rw [heq1]; simp [hστ]
      have h2 : ¬(σ i = 1 ∧ Function.update σ i 0 i = 0 ∧
          τ = Function.update (Function.update σ i 0) i 1) := by
        rw [heq2]; simp [hστ]
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hστ), add_zero]
  · simp only [hij, ↓reduceIte, Matrix.zero_apply]
    have hcond :
        (σ i = 0 ∧ Function.update σ i 1 j = 1 ∧
            τ = Function.update (Function.update σ i 1) j 0) ↔
          (σ j = 1 ∧ Function.update σ j 0 i = 0 ∧
            τ = Function.update (Function.update σ j 0) i 1) := by
      simp only [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij),
        Function.update_comm hij]
      tauto
    by_cases h : σ i = 0 ∧ Function.update σ i 1 j = 1 ∧
        τ = Function.update (Function.update σ i 1) j 0
    · have h' := hcond.mp h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn)]
      have hσj1 : σ j = 1 := h'.1
      rcases lt_trichotomy (e i) (e j) with hlt | heq | hgt
      · have hs1 : jwSign e j (Function.update σ i 1) = -jwSign e j σ :=
          jwSign_update_lt_flip hlt (by simp [h.1])
        have hs2 : jwSign e i (Function.update σ j 0) = jwSign e i σ :=
          jwSign_update_gt hlt σ 0
        rw [hs1, hs2]; ring
      · exact absurd (e.injective heq) hij
      · have hs1 : jwSign e j (Function.update σ i 1) = jwSign e j σ :=
          jwSign_update_gt hgt σ 1
        have hs2 : jwSign e i (Function.update σ j 0) = -jwSign e i σ :=
          jwSign_update_lt_flip hgt (by simp [hσj1])
        rw [hs1, hs2]; ring
    · have hn' : ¬(σ j = 1 ∧ Function.update σ j 0 i = 0 ∧
          τ = Function.update (Function.update σ j 0) i 1) := mt hcond.mpr h
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hn'), add_zero]

/-- Long-range bilinear fermion hopping Hamiltonian (Eq. `Model_1` of `Thermal_area_main.tex`):
$H = -\sum_{i \neq j \in \Lambda} (t_{i,j} / d_{i,j}^\alpha) (c_i^\dagger c_j + c_j^\dagger c_i)$.
-/
def model1Hamiltonian {D : ℕ} (Λ : Finset (Site D)) {n : ℕ} (e : Λ ≃ Fin n)
    (t : Site D → Site D → ℝ) (α : ℝ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  -∑ i ∈ Λ.attach, ∑ j ∈ Λ.attach,
    if i.1 = j.1 then 0 else
      ((t i.1 j.1 / (manhattanDist i.1 j.1 : ℝ) ^ α : ℝ) : ℂ) •
        (fermionCreate e i * fermionAnnihilate e j +
          fermionCreate e j * fermionAnnihilate e i)

theorem model1Hamiltonian_def {D : ℕ} (Λ : Finset (Site D)) {n : ℕ} (e : Λ ≃ Fin n)
    (t : Site D → Site D → ℝ) (α : ℝ) :
    model1Hamiltonian Λ e t α = -∑ i ∈ Λ.attach, ∑ j ∈ Λ.attach,
      if i.1 = j.1 then 0 else
        ((t i.1 j.1 / (manhattanDist i.1 j.1 : ℝ) ^ α : ℝ) : ℂ) •
          (fermionCreate e i * fermionAnnihilate e j +
            fermionCreate e j * fermionAnnihilate e i) := by rfl

/-- The bilinear fermion hopping Hamiltonian `model1Hamiltonian Λ e t α` is Hermitian for any
real hopping amplitudes `t`. -/
theorem isHermitian_model1Hamiltonian {D : ℕ} (Λ : Finset (Site D)) {n : ℕ} (e : Λ ≃ Fin n)
    (t : Site D → Site D → ℝ) (α : ℝ) :
    (model1Hamiltonian Λ e t α).IsHermitian := by
  rw [model1Hamiltonian_def, Matrix.IsHermitian, conjTranspose_neg]
  congr 1
  simp only [conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · exact conjTranspose_zero
  · simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_add,
      conjTranspose_mul, fermionCreate_def, conjTranspose_conjTranspose, add_comm]

end Papers.arxiv_2404_04172
