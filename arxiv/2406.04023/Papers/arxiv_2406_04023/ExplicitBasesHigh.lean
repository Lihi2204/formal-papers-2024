module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04023.Defs
public import Papers.arxiv_2406_04023.ExplicitBasesLow

/-!
# Explicit Bases for $\mathrm{FEvenHarm}_6(\mathbb{R}^n)$ and $\mathrm{FEvenHarm}_8(\mathbb{R}^n)$

Formalizes the explicit bases $F_6$ and $F_8$ of $\mathrm{FEvenHarm}_6(\mathbb{R}^n)$ and
$\mathrm{FEvenHarm}_8(\mathbb{R}^n)$ (`basisFEvenHarm6`, `basisFEvenHarm8`) and their coordinate
evaluation lemmas from Section 2 (`main.tex` lines 576–594) of Béla Bajnok, *Orbits of the
hyperoctahedral group as Euclidean designs* (`arXiv:2406.04023v1`).

## Main declarations

* `Papers.«arxiv-2406.04023».basisFEvenHarm6`,
  `Papers.«arxiv-2406.04023».coe_basisFEvenHarm6_inl_apply`,
  `Papers.«arxiv-2406.04023».coe_basisFEvenHarm6_inr_apply`
* `Papers.«arxiv-2406.04023».basisFEvenHarm8`,
  `Papers.«arxiv-2406.04023».coe_basisFEvenHarm8_inl_inl_apply`,
  `Papers.«arxiv-2406.04023».coe_basisFEvenHarm8_inl_inr_apply`,
  `Papers.«arxiv-2406.04023».coe_basisFEvenHarm8_inr_inl_apply`,
  `Papers.«arxiv-2406.04023».coe_basisFEvenHarm8_inr_inr_apply`

## Source correspondence

* `main.tex`:
  * Section 2 (lines 576–594): `basisFEvenHarm6`, `basisFEvenHarm8`.

## Formalization notes

None.
-/


@[expose] public section

namespace Papers.arxiv_2406_04023

open MvPolynomial Finset
open scoped BigOperators

private lemma ofNat_mul_assoc {σ : Type*} (d : ℕ) [d.AtLeastTwo]
    (p q : MvPolynomial σ ℝ) :
    (no_index (OfNat.ofNat d) * p) * q = OfNat.ofNat d * (p * q) :=
  mul_assoc _ p q

private lemma coeff_ofNat_mul {σ : Type*} (d : ℕ) [d.AtLeastTwo]
    (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    (no_index (OfNat.ofNat d) * p).coeff m = OfNat.ofNat d * p.coeff m := by
  change (C (OfNat.ofNat d : ℝ) * p).coeff m = OfNat.ofNat d * p.coeff m
  exact coeff_C_mul m (OfNat.ofNat d : ℝ) p

private lemma coeff_zero_eq {σ : Type*} (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ ℝ).coeff m = 0 := rfl

private lemma coeff_add_eq {σ : Type*} (p q : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m

private lemma coeff_sub_eq {σ : Type*} (p q : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_sub p q) m

private lemma coeff_X_pow_mul_X_pow {σ : Type*} [DecidableEq σ] (a b : σ) (da db : ℕ)
    (m : σ →₀ ℕ) :
    ((X a : MvPolynomial σ ℝ) ^ da * (X b : MvPolynomial σ ℝ) ^ db).coeff m =
      if m = Finsupp.single a da + Finsupp.single b db then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
  simp [eq_comm]

private lemma coeff_X_pow_mul3 {σ : Type*} [DecidableEq σ] (a b c : σ) (da db dc : ℕ)
    (m : σ →₀ ℕ) :
    ((X a : MvPolynomial σ ℝ) ^ da * (X b : MvPolynomial σ ℝ) ^ db *
      (X c : MvPolynomial σ ℝ) ^ dc).coeff m =
      if m = Finsupp.single a da + Finsupp.single b db + Finsupp.single c dc then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
    monomial_mul_monomial, one_mul, one_mul, coeff_monomial]
  simp [eq_comm]

private lemma coeff_X_pow_mul4 {σ : Type*} [DecidableEq σ] (a b c d : σ) (da db dc dd : ℕ)
    (m : σ →₀ ℕ) :
    ((X a : MvPolynomial σ ℝ) ^ da * (X b : MvPolynomial σ ℝ) ^ db *
      (X c : MvPolynomial σ ℝ) ^ dc * (X d : MvPolynomial σ ℝ) ^ dd).coeff m =
      if m = Finsupp.single a da + Finsupp.single b db + Finsupp.single c dc +
        Finsupp.single d dd then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
    one_mul, coeff_monomial]
  simp [eq_comm]

private lemma single_add_single_eq_iff {n : ℕ} {da db : ℕ} (hda : 0 < da) (hdb : 0 < db)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    (Finsupp.single a da + Finsupp.single b db = Finsupp.single c da + Finsupp.single d db) ↔
      (da = db ∧ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) ∨ (da ≠ db ∧ a = c ∧ b = d) := by
  constructor
  · intro h
    have ha := DFunLike.congr_fun h a
    have hb := DFunLike.congr_fun h b
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hab, hab.symm,
      add_zero, zero_add] at ha hb
    by_cases hca : c = a <;> by_cases hda' : d = a <;>
      by_cases hcb : c = b <;> by_cases hdb' : d = b <;>
      simp only [hca, hda', hcb, hdb', hab, hab.symm, ↓reduceIte] at ha hb
    · exact absurd (hca.trans hda'.symm) hcd
    · exact absurd (hca.trans hda'.symm) hcd
    · exact absurd (hca.trans hda'.symm) hcd
    · exact absurd (hca.trans hda'.symm) hcd
    · exact absurd (hca.symm.trans hcb) hab
    · exact absurd (hca.symm.trans hcb) hab
    · subst hca hdb'
      by_cases hd : da = db
      · exact Or.inl ⟨hd, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hd, rfl, rfl⟩
    · omega
    · exact absurd (hcb.trans hdb'.symm) hcd
    · subst hda' hcb
      exact Or.inl ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd (hda'.symm.trans hdb') hab
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, rfl, rfl⟩)
    · rfl
    · exact add_comm _ _
    · rfl

private lemma four_two_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    (Finsupp.single a 4 + Finsupp.single b 2 = Finsupp.single c 4 + Finsupp.single d 2) ↔
      a = c ∧ b = d := by
  rw [single_add_single_eq_iff (by decide) (by decide) hab hcd]
  simp

private lemma four_four_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    (Finsupp.single a 4 + Finsupp.single b 4 = Finsupp.single c 4 + Finsupp.single d 4) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [single_add_single_eq_iff (by decide) (by decide) hab hcd]
  simp

private lemma two_pair_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    (Finsupp.single a 2 + Finsupp.single b 2 = Finsupp.single c 2 + Finsupp.single d 2) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [single_add_single_eq_iff (by decide) (by decide) hab hcd]
  simp

private lemma single4_single2_single2_eq_iff {n : ℕ} {a₁ a₂ a₃ b₁ b₂ b₃ : Fin n}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃) :
    (Finsupp.single a₁ 4 + Finsupp.single a₂ 2 + Finsupp.single a₃ 2 =
      Finsupp.single b₁ 4 + Finsupp.single b₂ 2 + Finsupp.single b₃ 2) ↔
      a₁ = b₁ ∧ ((a₂ = b₂ ∧ a₃ = b₃) ∨ (a₂ = b₃ ∧ a₃ = b₂)) := by
  constructor
  · intro h
    have ha1 := DFunLike.congr_fun h a₁
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, ha12.symm, ha13.symm,
      add_zero] at ha1
    have h1 : a₁ = b₁ := by
      by_cases k1 : b₁ = a₁
      · exact k1.symm
      · by_cases k2 : b₂ = a₁ <;> by_cases k3 : b₃ = a₁ <;>
          simp only [k1, k2, k3, ↓reduceIte] at ha1 <;> omega
    subst h1
    rw [add_assoc, add_assoc] at h
    exact ⟨rfl, (two_pair_eq_iff ha23 hb23).mp (add_left_cancel h)⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · rw [add_assoc, add_assoc, add_comm (Finsupp.single a₂ 2)]

private lemma triple_two_eq_iff {n : ℕ} {a₁ a₂ a₃ b₁ b₂ b₃ : Fin n}
    (ha : StrictMono ![a₁, a₂, a₃]) (hb : StrictMono ![b₁, b₂, b₃]) :
    (Finsupp.single a₁ 2 + Finsupp.single a₂ 2 + Finsupp.single a₃ 2 =
      Finsupp.single b₁ 2 + Finsupp.single b₂ 2 + Finsupp.single b₃ 2) ↔
      a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  constructor
  · intro h
    have hset : ({a₁, a₂, a₃} : Finset (Fin n)) = {b₁, b₂, b₃} := by
      ext x
      have hx := DFunLike.congr_fun h x
      simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      have hlhs : 0 < (if a₁ = x then 2 else 0) + (if a₂ = x then 2 else 0) +
          (if a₃ = x then 2 else 0) ↔ x = a₁ ∨ x = a₂ ∨ x = a₃ := by
        split_ifs <;>
          simp only [Nat.lt_irrefl, Nat.zero_lt_succ, true_iff, false_iff, not_or] <;>
          tauto
      have hrhs : 0 < (if b₁ = x then 2 else 0) + (if b₂ = x then 2 else 0) +
          (if b₃ = x then 2 else 0) ↔ x = b₁ ∨ x = b₂ ∨ x = b₃ := by
        split_ifs <;>
          simp only [Nat.lt_irrefl, Nat.zero_lt_succ, true_iff, false_iff, not_or] <;>
          tauto
      rw [← hlhs, ← hrhs, hx]
    have h12 : a₁ < a₂ := ha (by decide : (0 : Fin 3) < 1)
    have h23 : a₂ < a₃ := ha (by decide : (1 : Fin 3) < 2)
    have k12 : b₁ < b₂ := hb (by decide : (0 : Fin 3) < 1)
    have k23 : b₂ < b₃ := hb (by decide : (1 : Fin 3) < 2)
    have ha1_mem : a₁ ∈ ({b₁, b₂, b₃} : Finset (Fin n)) := hset ▸ by simp
    have hb1_mem : b₁ ∈ ({a₁, a₂, a₃} : Finset (Fin n)) := hset.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_mem hb1_mem
    have h1 : a₁ = b₁ := by
      rcases ha1_mem with h | h | h <;> rcases hb1_mem with k | k | k <;> omega
    have ha3_mem : a₃ ∈ ({b₁, b₂, b₃} : Finset (Fin n)) := hset ▸ by simp
    have hb3_mem : b₃ ∈ ({a₁, a₂, a₃} : Finset (Fin n)) := hset.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha3_mem hb3_mem
    have h3 : a₃ = b₃ := by
      rcases ha3_mem with h | h | h <;> rcases hb3_mem with k | k | k <;> omega
    have ha2_mem : a₂ ∈ ({b₁, b₂, b₃} : Finset (Fin n)) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha2_mem
    have h2 : a₂ = b₂ := by
      rcases ha2_mem with h | h | h <;> omega
    exact ⟨h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma quad_two_eq_iff {n : ℕ} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin n}
    (ha : StrictMono ![a₁, a₂, a₃, a₄]) (hb : StrictMono ![b₁, b₂, b₃, b₄]) :
    (Finsupp.single a₁ 2 + Finsupp.single a₂ 2 + Finsupp.single a₃ 2 + Finsupp.single a₄ 2 =
      Finsupp.single b₁ 2 + Finsupp.single b₂ 2 + Finsupp.single b₃ 2 + Finsupp.single b₄ 2) ↔
      a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  constructor
  · intro h
    have hset : ({a₁, a₂, a₃, a₄} : Finset (Fin n)) = {b₁, b₂, b₃, b₄} := by
      ext x
      have hx := DFunLike.congr_fun h x
      simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      have hlhs : 0 < (if a₁ = x then 2 else 0) + (if a₂ = x then 2 else 0) +
          (if a₃ = x then 2 else 0) + (if a₄ = x then 2 else 0) ↔
          x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ := by
        split_ifs <;>
          simp only [Nat.lt_irrefl, Nat.zero_lt_succ, true_iff, false_iff, not_or] <;>
          tauto
      have hrhs : 0 < (if b₁ = x then 2 else 0) + (if b₂ = x then 2 else 0) +
          (if b₃ = x then 2 else 0) + (if b₄ = x then 2 else 0) ↔
          x = b₁ ∨ x = b₂ ∨ x = b₃ ∨ x = b₄ := by
        split_ifs <;>
          simp only [Nat.lt_irrefl, Nat.zero_lt_succ, true_iff, false_iff, not_or] <;>
          tauto
      rw [← hlhs, ← hrhs, hx]
    have h12 : a₁ < a₂ := ha (by decide : (0 : Fin 4) < 1)
    have h23 : a₂ < a₃ := ha (by decide : (1 : Fin 4) < 2)
    have h34 : a₃ < a₄ := ha (by decide : (2 : Fin 4) < 3)
    have k12 : b₁ < b₂ := hb (by decide : (0 : Fin 4) < 1)
    have k23 : b₂ < b₃ := hb (by decide : (1 : Fin 4) < 2)
    have k34 : b₃ < b₄ := hb (by decide : (2 : Fin 4) < 3)
    have ha1_mem : a₁ ∈ ({b₁, b₂, b₃, b₄} : Finset (Fin n)) := hset ▸ by simp
    have hb1_mem : b₁ ∈ ({a₁, a₂, a₃, a₄} : Finset (Fin n)) := hset.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_mem hb1_mem
    have h1 : a₁ = b₁ := by
      rcases ha1_mem with h | h | h | h <;> rcases hb1_mem with k | k | k | k <;> omega
    have ha4_mem : a₄ ∈ ({b₁, b₂, b₃, b₄} : Finset (Fin n)) := hset ▸ by simp
    have hb4_mem : b₄ ∈ ({a₁, a₂, a₃, a₄} : Finset (Fin n)) := hset.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha4_mem hb4_mem
    have h4 : a₄ = b₄ := by
      rcases ha4_mem with h | h | h | h <;> rcases hb4_mem with k | k | k | k <;> omega
    have ha2_mem : a₂ ∈ ({b₁, b₂, b₃, b₄} : Finset (Fin n)) := hset ▸ by simp
    have hb2_mem : b₂ ∈ ({a₁, a₂, a₃, a₄} : Finset (Fin n)) := hset.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha2_mem hb2_mem
    have h2 : a₂ = b₂ := by
      rcases ha2_mem with h | h | h | h <;> rcases hb2_mem with k | k | k | k <;> omega
    have ha3_mem : a₃ ∈ ({b₁, b₂, b₃, b₄} : Finset (Fin n)) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha3_mem
    have h3 : a₃ = b₃ := by
      rcases ha3_mem with h | h | h | h <;> omega
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma strictMono_vec3 {n : ℕ} (h : StrictMonoEmb n 3) :
    StrictMono ![h.1 0, h.1 1, h.1 2] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h.2 (by decide)

private lemma strictMono_vec4 {n : ℕ} (q : StrictMonoEmb n 4) :
    StrictMono ![q.1 0, q.1 1, q.1 2, q.1 3] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact q.2 (by decide)

private lemma support_coeff_embedMonotone_subset {n j : ℕ} (f : MvPolynomial (Fin j) ℝ)
    (g : StrictMonoEmb n j) {m : Fin n →₀ ℕ} (hm : (embedMonotone f g).coeff m ≠ 0) :
    m.support ⊆ Finset.univ.image g.1 := by
  intro x hx
  have hxm := Finsupp.mem_support_iff.mp hx
  by_contra hnot
  have hnot_r : x ∉ Set.range g.1 := by simpa using hnot
  have h0 : pderiv x (embedMonotone f g) = 0 :=
    pderiv_embedMonotone_of_not_mem_range f g hnot_r
  have hc0 := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff (m - Finsupp.single x 1)) h0
  rw [coeff_zero_eq, coeff_pderiv] at hc0
  have hsub_add : m - Finsupp.single x 1 + Finsupp.single x 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hxm))
  rw [hsub_add, mul_eq_zero] at hc0
  rcases hc0 with hcm | hcast
  · exact hm hcm
  · exact Nat.cast_add_one_ne_zero _ hcast

private lemma embedMonotone_eq_rename {n j : ℕ} (f : MvPolynomial (Fin j) ℝ)
    (g : StrictMonoEmb n j) :
    embedMonotone f g = MvPolynomial.rename g.1 f := rfl

private lemma polyF62_eq :
    polyF62 = X 0 ^ 6 - 15 * X 0 ^ 4 * X 1 ^ 2 + 15 * X 0 ^ 2 * X 1 ^ 4 - X 1 ^ 6 := rfl

private lemma polyF63_eq :
    polyF63 =
      2 * (X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6) -
        15 * (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 2 ^ 2 +
              X 0 ^ 2 * X 2 ^ 4 + X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4) +
        180 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := rfl

private lemma polyF82_eq :
    polyF82 =
      X 0 ^ 8 - 28 * X 0 ^ 6 * X 1 ^ 2 + 70 * X 0 ^ 4 * X 1 ^ 4 -
        28 * X 0 ^ 2 * X 1 ^ 6 + X 1 ^ 8 := rfl

private lemma polyF831_eq :
    polyF831 =
      X 0 ^ 8 - X 1 ^ 8 +
        14 * (X 0 ^ 2 * X 1 ^ 6 + X 1 ^ 6 * X 2 ^ 2) -
        14 * (X 0 ^ 6 * X 1 ^ 2 + X 0 ^ 6 * X 2 ^ 2) +
        210 * X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 -
        210 * X 0 ^ 2 * X 1 ^ 4 * X 2 ^ 2 := rfl

private lemma polyF832_eq :
    polyF832 =
      X 0 ^ 8 - X 2 ^ 8 +
        14 * (X 0 ^ 2 * X 2 ^ 6 + X 1 ^ 2 * X 2 ^ 6) -
        14 * (X 0 ^ 6 * X 2 ^ 2 + X 0 ^ 6 * X 1 ^ 2) +
        210 * X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 -
        210 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 4 := rfl

private lemma polyF84_eq :
    polyF84 =
      3 * (X 0 ^ 8 + X 1 ^ 8 + X 2 ^ 8 + X 3 ^ 8) -
        28 * (X 0 ^ 6 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 6 + X 0 ^ 6 * X 2 ^ 2 + X 0 ^ 2 * X 2 ^ 6 +
              X 0 ^ 6 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 6 + X 1 ^ 6 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 6 +
              X 1 ^ 6 * X 3 ^ 2 + X 1 ^ 2 * X 3 ^ 6 + X 2 ^ 6 * X 3 ^ 2 + X 2 ^ 2 * X 3 ^ 6) +
        210 * (X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 + X 0 ^ 2 * X 1 ^ 4 * X 2 ^ 2 +
               X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 4 + X 0 ^ 4 * X 1 ^ 2 * X 3 ^ 2 +
               X 0 ^ 2 * X 1 ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 1 ^ 2 * X 3 ^ 4 +
               X 0 ^ 4 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^ 2 * X 2 ^ 4 * X 3 ^ 2 +
               X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 4 + X 1 ^ 4 * X 2 ^ 2 * X 3 ^ 2 +
               X 1 ^ 2 * X 2 ^ 4 * X 3 ^ 2 + X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 4) -
        3780 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 := rfl

/-- Explicit basis $F_6 = f_{6,2}^{S_{k+2, 2}} \cup f_{6,3}^{S_{k+2, 3}}$ of
$\mathrm{FEvenHarm}_6(\mathbb{R}^{k + 2})$. -/
noncomputable def basisFEvenHarm6 (k : ℕ) :
    Module.Basis (StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3) ℝ (FEvenHarm (k + 2) 6) :=
  let v : StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3 → FEvenHarm (k + 2) 6
    | .inl g =>
      ⟨⟨embedMonotone polyF62 g,
          embedMonotone_mem_harmonicSubmodule polyF62_mem_harmonicSubmodule g⟩,
        embedMonotone_isFullyEvenPoly polyF62_isFullyEvenPoly g⟩
    | .inr h =>
      ⟨⟨embedMonotone polyF63 h,
          embedMonotone_mem_harmonicSubmodule polyF63_mem_harmonicSubmodule h⟩,
        embedMonotone_isFullyEvenPoly polyF63_isFullyEvenPoly h⟩
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpoly :
        (∑ g : StrictMonoEmb (k + 2) 2, c (.inl g) • embedMonotone polyF62 g) +
        (∑ h : StrictMonoEmb (k + 2) 3, c (.inr h) • embedMonotone polyF63 h) = 0 := by
      have h := congrArg (fun f : FEvenHarm (k + 2) 6 ↦ (f.1 : MvPolynomial (Fin (k + 2)) ℝ)) hc
      simpa [v, Fintype.sum_sum_type] using h
    have hc_inr : ∀ h : StrictMonoEmb (k + 2) 3, c (.inr h) = 0 := by
      intro h
      let m := Finsupp.single (h.1 0) 2 + Finsupp.single (h.1 1) 2 + Finsupp.single (h.1 2) 2
      have hsupp_card : m.support.card = 3 := by
        have h01 : h.1 0 ≠ h.1 1 := (h.2 (by decide : (0 : Fin 3) < 1)).ne
        have h02 : h.1 0 ≠ h.1 2 := (h.2 (by decide : (0 : Fin 3) < 2)).ne
        have h12 : h.1 1 ≠ h.1 2 := (h.2 (by decide : (1 : Fin 3) < 2)).ne
        have hsupp : m.support = {h.1 0, h.1 1, h.1 2} := by
          ext x
          simp only [m, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases k0 : h.1 0 = x <;> by_cases k1 : h.1 1 = x <;> by_cases k2 : h.1 2 = x <;>
            simp_all [eq_comm]
        rw [hsupp, Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      have h1_zero : (∑ g : StrictMonoEmb (k + 2) 2,
          c (.inl g) • embedMonotone polyF62 g).coeff m = 0 := by
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        rw [coeff_smul, smul_eq_mul]
        have h0 : (embedMonotone polyF62 g).coeff m = 0 := by
          by_contra hne
          have hsub : m.support ⊆ Finset.univ.image g.1 :=
            support_coeff_embedMonotone_subset polyF62 g hne
          have hle := Finset.card_le_card hsub
          have himg_le : (Finset.univ.image g.1).card ≤ 2 :=
            Finset.card_image_le.trans (by simp)
          omega
        rw [h0, mul_zero]
      have hcoeff := congrArg (fun p : MvPolynomial (Fin (k + 2)) ℝ ↦ p.coeff m) hpoly
      rw [coeff_zero_eq, coeff_add_eq, h1_zero, zero_add, coeff_sum,
        Finset.sum_eq_single h] at hcoeff
      · simp only [embedMonotone_eq_rename,
          polyF63_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
          rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq, coeff_add_eq, mul_add, ofNat_mul_assoc,
          coeff_ofNat_mul, coeff_X_pow_mul_X_pow, coeff_X_pow_mul3, coeff_X_pow] at hcoeff
        have hnot_pair : ∀ (a b : Fin (k + 2)) (da db : ℕ),
            ¬ (m = Finsupp.single a da + Finsupp.single b db) := by
          intro a b da db e
          have hsub : m.support ⊆ {a, b} := by
            intro x hx
            have := Finsupp.mem_support_iff.mp hx
            rw [e] at this
            simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
              Finset.mem_singleton] at this ⊢
            by_contra hnot; push Not at hnot; simp [hnot.1.symm, hnot.2.symm] at this
          have hle := Finset.card_le_card hsub
          have hle2 : ({a, b} : Finset (Fin (k + 2))).card ≤ 2 := Finset.card_le_two
          omega
        have hnot_sing : ∀ (a : Fin (k + 2)), Finsupp.single a 6 ≠ m := by
          intro a e
          have hsub : m.support ⊆ {a} := by
            intro x hx
            have := Finsupp.mem_support_iff.mp hx
            rw [← e] at this
            simp only [Finsupp.single_apply, Finset.mem_singleton] at this ⊢
            by_contra hnot; simp [Ne.symm hnot] at this
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
        simp [m, hnot_sing, hnot_pair] at hcoeff
        linarith
      · intro h' _ hne
        simp only [embedMonotone_eq_rename,
          polyF63_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
          rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq, coeff_add_eq, mul_add, ofNat_mul_assoc,
          coeff_ofNat_mul, coeff_X_pow_mul_X_pow, coeff_X_pow_mul3, coeff_X_pow]
        have hnot_pair : ∀ (a b : Fin (k + 2)) (da db : ℕ),
            ¬ (m = Finsupp.single a da + Finsupp.single b db) := by
          intro a b da db e
          have hsub : m.support ⊆ {a, b} := by
            intro x hx
            have := Finsupp.mem_support_iff.mp hx
            rw [e] at this
            simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
              Finset.mem_singleton] at this ⊢
            by_contra hnot; push Not at hnot; simp [hnot.1.symm, hnot.2.symm] at this
          have hle := Finset.card_le_card hsub
          have hle2 : ({a, b} : Finset (Fin (k + 2))).card ≤ 2 := Finset.card_le_two
          omega
        have hnot_sing : ∀ (a : Fin (k + 2)), Finsupp.single a 6 ≠ m := by
          intro a e
          have hsub : m.support ⊆ {a} := by
            intro x hx
            have := Finsupp.mem_support_iff.mp hx
            rw [← e] at this
            simp only [Finsupp.single_apply, Finset.mem_singleton] at this ⊢
            by_contra hnot; simp [Ne.symm hnot] at this
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
        have hnot_trip : ¬ (m = Finsupp.single (h'.1 0) 2 + Finsupp.single (h'.1 1) 2 +
            Finsupp.single (h'.1 2) 2) := by
          rw [triple_two_eq_iff (strictMono_vec3 h) (strictMono_vec3 h')]
          rintro ⟨e0, e1, e2⟩
          apply hne; apply Subtype.ext; funext a; fin_cases a
          · exact e0.symm
          · exact e1.symm
          · exact e2.symm
        simp [hnot_sing, hnot_pair, hnot_trip]
      · intro h'
        exact False.elim (h' (Finset.mem_univ _))
    have hc_inl : ∀ g : StrictMonoEmb (k + 2) 2, c (.inl g) = 0 := by
      intro g
      have hpoly1 : ∑ g' : StrictMonoEmb (k + 2) 2, c (.inl g') • embedMonotone polyF62 g' = 0 := by
        simpa [hc_inr] using hpoly
      let m := Finsupp.single (g.1 0) 4 + Finsupp.single (g.1 1) 2
      have hcoeff := congrArg (fun p : MvPolynomial (Fin (k + 2)) ℝ ↦ p.coeff m) hpoly1
      rw [coeff_zero_eq, coeff_sum, Finset.sum_eq_single g] at hcoeff
      · simp only [embedMonotone_eq_rename,
          polyF62_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
          rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq, coeff_add_eq, ofNat_mul_assoc,
          coeff_ofNat_mul, coeff_X_pow_mul_X_pow, coeff_X_pow] at hcoeff
        have hg01 : g.1 0 ≠ g.1 1 := (g.2 (by decide : (0 : Fin 2) < 1)).ne
        have h1 : Finsupp.single (g.1 0) 6 ≠ m := fun e ↦ by
          have := DFunLike.congr_fun e (g.1 1); simp [m, hg01] at this
        have h2 : ¬ (m = Finsupp.single (g.1 0) 2 + Finsupp.single (g.1 1) 4) := fun e ↦ by
          have := DFunLike.congr_fun e (g.1 0); simp [m, hg01.symm] at this
        have h3 : Finsupp.single (g.1 1) 6 ≠ m := fun e ↦ by
          have := DFunLike.congr_fun e (g.1 0); simp [m, hg01.symm] at this
        simp [m, h1, h2, h3] at hcoeff
        linarith
      · intro g' _ hne
        simp only [embedMonotone_eq_rename,
          polyF62_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
          rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq, coeff_add_eq, ofNat_mul_assoc,
          coeff_ofNat_mul, coeff_X_pow_mul_X_pow, coeff_X_pow]
        have hg01 : g.1 0 ≠ g.1 1 := (g.2 (by decide : (0 : Fin 2) < 1)).ne
        have hg'01 : g'.1 0 ≠ g'.1 1 := (g'.2 (by decide : (0 : Fin 2) < 1)).ne
        have h1 : Finsupp.single (g'.1 0) 6 ≠ m := fun e ↦ by
          have := DFunLike.congr_fun e (g.1 1)
          by_cases h : g'.1 0 = g.1 1 <;> simp [m, hg01, h] at this
        have h2 : ¬ (m = Finsupp.single (g'.1 0) 4 + Finsupp.single (g'.1 1) 2) := by
          rw [four_two_eq_iff hg01 hg'01]
          rintro ⟨e0, e1⟩
          apply hne; apply Subtype.ext; funext a; fin_cases a
          · exact e0.symm
          · exact e1.symm
        have h3 : ¬ (m = Finsupp.single (g'.1 0) 2 + Finsupp.single (g'.1 1) 4) := by
          rw [add_comm (Finsupp.single (g'.1 0) 2), four_two_eq_iff hg01 hg'01.symm]
          rintro ⟨e0, e1⟩
          have lt1 := g.2 (by decide : (0 : Fin 2) < 1)
          have lt2 := g'.2 (by decide : (0 : Fin 2) < 1)
          omega
        have h4 : Finsupp.single (g'.1 1) 6 ≠ m := fun e ↦ by
          have := DFunLike.congr_fun e (g.1 0)
          by_cases h : g'.1 1 = g.1 0 <;> simp [m, hg01.symm, h] at this
        simp [h1, h2, h3, h4]
      · intro g'
        exact False.elim (g' (Finset.mem_univ _))
    rintro (g | h)
    · exact hc_inl g
    · exact hc_inr h
  have : Nonempty (StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3) :=
    ⟨.inl ⟨fun a : Fin 2 ↦ ⟨a.1, by omega⟩, fun _ _ h ↦ h⟩⟩
  basisOfLinearIndependentOfCardEqFinrank hv_li
    (by
      rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        card_strictMonoEmb, card_strictMonoEmb, finrank_fEvenHarm k 6 (by decide)]
      simp only [Nat.reduceDiv]
      rw [← Nat.choose_succ_succ (k + 2) 2, Nat.choose_symm_add])

/-- Evaluation of `basisFEvenHarm6 k` on the `.inl g` branch yields `embedMonotone polyF62 g`. -/
@[simp]
theorem coe_basisFEvenHarm6_inl_apply (k : ℕ) (g : StrictMonoEmb (k + 2) 2) :
    ((basisFEvenHarm6 k (.inl g) : FEvenHarm (k + 2) 6).1 : MvPolynomial (Fin (k + 2)) ℝ) =
      embedMonotone polyF62 g := by
  have : Nonempty (StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3) := ⟨.inl g⟩
  have hcoe : (basisFEvenHarm6 k :
      StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3 → FEvenHarm (k + 2) 6) = _ :=
    coe_basisOfLinearIndependentOfCardEqFinrank _
      (by
        rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          card_strictMonoEmb, card_strictMonoEmb, finrank_fEvenHarm k 6 (by decide)]
        simp only [Nat.reduceDiv]
        rw [← Nat.choose_succ_succ (k + 2) 2, Nat.choose_symm_add])
  exact congrArg (fun u : FEvenHarm (k + 2) 6 ↦ (u.1 : MvPolynomial (Fin (k + 2)) ℝ))
    (congrFun hcoe (.inl g))

/-- Evaluation of `basisFEvenHarm6 k` on the `.inr h` branch yields `embedMonotone polyF63 h`. -/
@[simp]
theorem coe_basisFEvenHarm6_inr_apply (k : ℕ) (h : StrictMonoEmb (k + 2) 3) :
    ((basisFEvenHarm6 k (.inr h) : FEvenHarm (k + 2) 6).1 : MvPolynomial (Fin (k + 2)) ℝ) =
      embedMonotone polyF63 h := by
  have : Nonempty (StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3) := ⟨.inr h⟩
  have hcoe : (basisFEvenHarm6 k :
      StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3 → FEvenHarm (k + 2) 6) = _ :=
    coe_basisOfLinearIndependentOfCardEqFinrank _
      (by
        rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          card_strictMonoEmb, card_strictMonoEmb, finrank_fEvenHarm k 6 (by decide)]
        simp only [Nat.reduceDiv]
        rw [← Nat.choose_succ_succ (k + 2) 2, Nat.choose_symm_add])
  exact congrArg (fun u : FEvenHarm (k + 2) 6 ↦ (u.1 : MvPolynomial (Fin (k + 2)) ℝ))
    (congrFun hcoe (.inr h))

private lemma deg8_coeff_two_eq_zero (k : ℕ)
    (c2 : StrictMonoEmb (k + 2) 2 → ℝ)
    (hpoly2 : ∑ g' : StrictMonoEmb (k + 2) 2, c2 g' • embedMonotone polyF82 g' = 0) :
    ∀ g : StrictMonoEmb (k + 2) 2, c2 g = 0 := by
  intro g
  let m := Finsupp.single (g.1 0) 4 + Finsupp.single (g.1 1) 4
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (k + 2)) ℝ ↦ p.coeff m) hpoly2
  rw [coeff_zero_eq, coeff_sum, Finset.sum_eq_single g] at hcoeff
  · simp only [embedMonotone_eq_rename,
          polyF82_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
      rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq, coeff_add_eq, mul_add, ofNat_mul_assoc,
      coeff_ofNat_mul, coeff_X_pow_mul_X_pow, coeff_X_pow] at hcoeff
    have hg01 : g.1 0 ≠ g.1 1 := (g.2 (by decide : (0 : Fin 2) < 1)).ne
    have h1 : Finsupp.single (g.1 0) 8 ≠ m := fun e ↦ by
      have := DFunLike.congr_fun e (g.1 1); simp [m, hg01] at this
    have h2 : ¬ (m = Finsupp.single (g.1 0) 6 + Finsupp.single (g.1 1) 2) := fun e ↦ by
      have := DFunLike.congr_fun e (g.1 0); simp [m, hg01] at this
    have h3 : ¬ (m = Finsupp.single (g.1 0) 2 + Finsupp.single (g.1 1) 6) := fun e ↦ by
      have := DFunLike.congr_fun e (g.1 0); simp [m, hg01] at this
    have h4 : Finsupp.single (g.1 1) 8 ≠ m := fun e ↦ by
      have := DFunLike.congr_fun e (g.1 0); simp [m, hg01.symm] at this
    simp [m, h1, h2, h3, h4] at hcoeff
    linarith
  · intro g' _ hne
    simp only [embedMonotone_eq_rename,
          polyF82_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
      rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq, coeff_add_eq, mul_add, ofNat_mul_assoc,
      coeff_ofNat_mul, coeff_X_pow_mul_X_pow, coeff_X_pow]
    have hg01 : g.1 0 ≠ g.1 1 := (g.2 (by decide : (0 : Fin 2) < 1)).ne
    have hg'01 : g'.1 0 ≠ g'.1 1 := (g'.2 (by decide : (0 : Fin 2) < 1)).ne
    have h1 : Finsupp.single (g'.1 0) 8 ≠ m := fun e ↦ by
      have := DFunLike.congr_fun e (g.1 1)
      by_cases h : g'.1 0 = g.1 1 <;> simp [m, hg01, h] at this
    have h2 : ¬ (m = Finsupp.single (g'.1 0) 6 + Finsupp.single (g'.1 1) 2) := fun e ↦ by
      have := DFunLike.congr_fun e (g'.1 0)
      simp only [m, Finsupp.add_apply, Finsupp.single_apply, ite_true, hg'01.symm, ite_false,
        add_zero] at this
      split_ifs at this <;> omega
    have h3 : ¬ (m = Finsupp.single (g'.1 0) 4 + Finsupp.single (g'.1 1) 4) := by
      rw [four_four_eq_iff hg01 hg'01]
      rintro (⟨e0, e1⟩ | ⟨e0, e1⟩)
      · apply hne; apply Subtype.ext; funext a; fin_cases a
        · exact e0.symm
        · exact e1.symm
      · have lt1 := g.2 (by decide : (0 : Fin 2) < 1)
        have lt2 := g'.2 (by decide : (0 : Fin 2) < 1)
        omega
    have h4 : ¬ (m = Finsupp.single (g'.1 0) 2 + Finsupp.single (g'.1 1) 6) := fun e ↦ by
      have := DFunLike.congr_fun e (g'.1 0)
      simp only [m, Finsupp.add_apply, Finsupp.single_apply, ite_true, hg'01.symm, ite_false,
        add_zero] at this
      split_ifs at this <;> omega
    have h5 : Finsupp.single (g'.1 1) 8 ≠ m := fun e ↦ by
      have := DFunLike.congr_fun e (g.1 0)
      by_cases h : g'.1 1 = g.1 0 <;> simp [m, hg01.symm, h] at this
    simp [h1, h2, h3, h4, h5]
  · intro g'
    exact False.elim (g' (Finset.mem_univ _))

private lemma ne_of_support_subset_card_lt {α : Type*}
    {m : α →₀ ℕ} {S : Finset α} {c : ℕ} (hm : m.support.card = c) (hS : S.card < c)
    (d : α →₀ ℕ) (hd : d.support ⊆ S) : d ≠ m := by
  intro e
  rw [e] at hd
  have := Finset.card_le_card hd
  omega

private lemma deg8_coeff_four_eq_zero (k : ℕ)
    (c2 : StrictMonoEmb (k + 2) 2 → ℝ)
    (c31 : StrictMonoEmb (k + 2) 3 → ℝ)
    (c32 : StrictMonoEmb (k + 2) 3 → ℝ)
    (c4 : StrictMonoEmb (k + 2) 4 → ℝ)
    (hpoly :
      (∑ g : StrictMonoEmb (k + 2) 2, c2 g • embedMonotone polyF82 g) +
      (∑ h₁ : StrictMonoEmb (k + 2) 3, c31 h₁ • embedMonotone polyF831 h₁) +
      (∑ h₂ : StrictMonoEmb (k + 2) 3, c32 h₂ • embedMonotone polyF832 h₂) +
      (∑ q : StrictMonoEmb (k + 2) 4, c4 q • embedMonotone polyF84 q) = 0) :
    ∀ q : StrictMonoEmb (k + 2) 4, c4 q = 0 := by
  intro q
  let m := Finsupp.single (q.1 0) 2 + Finsupp.single (q.1 1) 2 +
    Finsupp.single (q.1 2) 2 + Finsupp.single (q.1 3) 2
  have hsupp_card : m.support.card = 4 := by
    have h_inj := q.2.injective
    have h01 : q.1 0 ≠ q.1 1 := fun e ↦ by have := h_inj e; contradiction
    have h02 : q.1 0 ≠ q.1 2 := fun e ↦ by have := h_inj e; contradiction
    have h03 : q.1 0 ≠ q.1 3 := fun e ↦ by have := h_inj e; contradiction
    have h12 : q.1 1 ≠ q.1 2 := fun e ↦ by have := h_inj e; contradiction
    have h13 : q.1 1 ≠ q.1 3 := fun e ↦ by have := h_inj e; contradiction
    have h23 : q.1 2 ≠ q.1 3 := fun e ↦ by have := h_inj e; contradiction
    have hsupp : m.support = {q.1 0, q.1 1, q.1 2, q.1 3} := by
      ext x
      simp only [m, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases k0 : q.1 0 = x <;> by_cases k1 : q.1 1 = x <;>
        by_cases k2 : q.1 2 = x <;> by_cases k3 : q.1 3 = x <;> simp_all [eq_comm]
    rw [hsupp, Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hnot_le3 : ∀ {j : ℕ} (hj : j ≤ 3) (f : MvPolynomial (Fin j) ℝ)
      (g : StrictMonoEmb (k + 2) j), (embedMonotone f g).coeff m = 0 := by
    intro j hj f g
    by_contra hne
    have hsub : m.support ⊆ Finset.univ.image g.1 :=
      support_coeff_embedMonotone_subset f g hne
    have hle := Finset.card_le_card hsub
    have himg_le : (Finset.univ.image g.1).card ≤ 3 :=
      (Finset.card_image_le).trans (by simp [hj])
    omega
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (k + 2)) ℝ ↦ p.coeff m) hpoly
  rw [coeff_zero_eq, coeff_add_eq, coeff_add_eq, coeff_add_eq] at hcoeff
  have hz1 : (∑ g : StrictMonoEmb (k + 2) 2,
      c2 g • embedMonotone polyF82 g).coeff m = 0 := by
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun g _ ↦ by
      rw [coeff_smul, smul_eq_mul, hnot_le3 (by omega) polyF82 g, mul_zero]
  have hz2 : (∑ h₁ : StrictMonoEmb (k + 2) 3,
      c31 h₁ • embedMonotone polyF831 h₁).coeff m = 0 := by
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun h₁ _ ↦ by
      rw [coeff_smul, smul_eq_mul, hnot_le3 (by omega) polyF831 h₁, mul_zero]
  have hz3 : (∑ h₂ : StrictMonoEmb (k + 2) 3,
      c32 h₂ • embedMonotone polyF832 h₂).coeff m = 0 := by
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun h₂ _ ↦ by
      rw [coeff_smul, smul_eq_mul, hnot_le3 (by omega) polyF832 h₂, mul_zero]
  have hs1 : ∀ a : Fin (k + 2), Finsupp.single a 8 ≠ m := fun a ↦
    ne_of_support_subset_card_lt hsupp_card (by simp : ({a} : Finset _).card < 4) _
      Finsupp.support_single_subset
  have hs2 : ∀ (a b : Fin (k + 2)) (da db : ℕ),
      ¬ (m = Finsupp.single a da + Finsupp.single b db) := fun a b da db e ↦
    ne_of_support_subset_card_lt hsupp_card
      (Finset.card_le_two.trans_lt (by omega) : ({a, b} : Finset _).card < 4) _
      (Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_single_subset.trans (by simp))
        (Finsupp.support_single_subset.trans (by simp)))) e.symm
  have hs3 : ∀ (a b c : Fin (k + 2)) (da db dc : ℕ),
      ¬ (m = Finsupp.single a da + Finsupp.single b db + Finsupp.single c dc) :=
    fun a b c da db dc e ↦
      ne_of_support_subset_card_lt hsupp_card (by
        calc ({a, b, c} : Finset (Fin (k + 2))).card ≤ ({b, c} : Finset _).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          _ < 4 := by omega) _
        (Finsupp.support_add.trans (Finset.union_subset
          (Finsupp.support_add.trans (Finset.union_subset
            (Finsupp.support_single_subset.trans (by simp))
            (Finsupp.support_single_subset.trans (by simp))))
          (Finsupp.support_single_subset.trans (by simp)))) e.symm
  rw [hz1, hz2, hz3, zero_add, zero_add, zero_add, coeff_sum,
    Finset.sum_eq_single q] at hcoeff
  · simp only [embedMonotone_eq_rename,
      polyF84_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
      rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq, coeff_add_eq, mul_add, ofNat_mul_assoc,
      coeff_ofNat_mul, coeff_X_pow_mul_X_pow, coeff_X_pow_mul3, coeff_X_pow_mul4,
      coeff_X_pow] at hcoeff
    simp [m, hs1, hs2, hs3] at hcoeff
    linarith
  · intro q' _ hne
    simp only [embedMonotone_eq_rename,
      polyF84_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
      rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq, coeff_add_eq, mul_add, ofNat_mul_assoc,
      coeff_ofNat_mul, coeff_X_pow_mul_X_pow, coeff_X_pow_mul3, coeff_X_pow_mul4,
      coeff_X_pow]
    have hs4 : ¬ (m = Finsupp.single (q'.1 0) 2 + Finsupp.single (q'.1 1) 2 +
        Finsupp.single (q'.1 2) 2 + Finsupp.single (q'.1 3) 2) := by
      rw [quad_two_eq_iff (strictMono_vec4 q) (strictMono_vec4 q')]
      rintro ⟨e0, e1, e2, e3⟩
      apply hne; apply Subtype.ext; funext a; fin_cases a
      · exact e0.symm
      · exact e1.symm
      · exact e2.symm
      · exact e3.symm
    simp [hs1, hs2, hs3, hs4]
  · intro q'
    exact False.elim (q' (Finset.mem_univ _))

private lemma deg8_coeff_three1_eq_zero (k : ℕ)
    (c2 : StrictMonoEmb (k + 2) 2 → ℝ)
    (c31 : StrictMonoEmb (k + 2) 3 → ℝ)
    (c32 : StrictMonoEmb (k + 2) 3 → ℝ)
    (hpoly3 :
      (∑ g : StrictMonoEmb (k + 2) 2, c2 g • embedMonotone polyF82 g) +
      (∑ h₁ : StrictMonoEmb (k + 2) 3, c31 h₁ • embedMonotone polyF831 h₁) +
      (∑ h₂ : StrictMonoEmb (k + 2) 3, c32 h₂ • embedMonotone polyF832 h₂) = 0) :
    ∀ h : StrictMonoEmb (k + 2) 3, c31 h = 0 := by
  intro h
  let m := Finsupp.single (h.1 0) 2 + Finsupp.single (h.1 1) 4 + Finsupp.single (h.1 2) 2
  have hm_eq :
      m = Finsupp.single (h.1 1) 4 + Finsupp.single (h.1 0) 2 + Finsupp.single (h.1 2) 2 := by
    dsimp only [m]
    rw [add_comm (Finsupp.single (h.1 0) 2) (Finsupp.single (h.1 1) 4)]
  have h01 : h.1 0 ≠ h.1 1 := (h.2 (by decide : (0 : Fin 3) < 1)).ne
  have h02 : h.1 0 ≠ h.1 2 := (h.2 (by decide : (0 : Fin 3) < 2)).ne
  have h12 : h.1 1 ≠ h.1 2 := (h.2 (by decide : (1 : Fin 3) < 2)).ne
  have hsupp : m.support = {h.1 0, h.1 1, h.1 2} := by
    ext x
    simp only [m, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases k0 : x = h.1 0 <;> by_cases k1 : x = h.1 1 <;> by_cases k2 : x = h.1 2 <;>
      simp [k0, k1, k2, Ne.symm]
  have hm3 : m.support.card = 3 := by
    rw [hsupp, Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hs1 : ∀ a : Fin (k + 2), Finsupp.single a 8 ≠ m := fun a ↦
    ne_of_support_subset_card_lt hm3 (by simp : ({a} : Finset _).card < 3) _
      Finsupp.support_single_subset
  have hs2 : ∀ (a b : Fin (k + 2)) (da db : ℕ),
      ¬ (m = Finsupp.single a da + Finsupp.single b db) := fun a b da db e ↦
    ne_of_support_subset_card_lt hm3
      (Finset.card_le_two.trans_lt (by omega) : ({a, b} : Finset _).card < 3) _
      (Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_single_subset.trans (by simp))
        (Finsupp.support_single_subset.trans (by simp)))) e.symm
  have hz2 : (∑ h₂ : StrictMonoEmb (k + 2) 3,
      c32 h₂ • embedMonotone polyF832 h₂).coeff m = 0 := by
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun h₂ _ ↦ ?_
    rw [coeff_smul, smul_eq_mul]
    have h0 : (embedMonotone polyF832 h₂).coeff m = 0 := by
      simp only [embedMonotone_eq_rename,
        polyF832_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
        rename_X, coeff_sub_eq, coeff_add_eq, mul_add,
        ofNat_mul_assoc, coeff_ofNat_mul, coeff_X_pow_mul_X_pow, coeff_X_pow_mul3,
        coeff_X_pow]
      have h201 : h₂.1 0 ≠ h₂.1 1 := (h₂.2 (by decide : (0 : Fin 3) < 1)).ne
      have h202 : h₂.1 0 ≠ h₂.1 2 := (h₂.2 (by decide : (0 : Fin 3) < 2)).ne
      have h212 : h₂.1 1 ≠ h₂.1 2 := (h₂.2 (by decide : (1 : Fin 3) < 2)).ne
      have ht1 : ¬ (m = Finsupp.single (h₂.1 0) 4 + Finsupp.single (h₂.1 1) 2 +
          Finsupp.single (h₂.1 2) 2) := by
        rw [hm_eq, single4_single2_single2_eq_iff h01.symm h12 h02 h201 h202 h212]
        have hlt01 := h.2 (by decide : (0 : Fin 3) < 1)
        have hlt201 := h₂.2 (by decide : (0 : Fin 3) < 1)
        have hlt202 := h₂.2 (by decide : (0 : Fin 3) < 2)
        rintro ⟨e0, ⟨e1, _⟩ | ⟨e1, _⟩⟩ <;> omega
      have ht2 : ¬ (m = Finsupp.single (h₂.1 0) 2 + Finsupp.single (h₂.1 1) 2 +
          Finsupp.single (h₂.1 2) 4) := by
        have hrhs : Finsupp.single (h₂.1 0) 2 + Finsupp.single (h₂.1 1) 2 +
            Finsupp.single (h₂.1 2) 4 =
            Finsupp.single (h₂.1 2) 4 + Finsupp.single (h₂.1 0) 2 +
            Finsupp.single (h₂.1 1) 2 := by
          rw [add_comm (Finsupp.single (h₂.1 0) 2 + Finsupp.single (h₂.1 1) 2), ← add_assoc]
        rw [hm_eq, hrhs,
          single4_single2_single2_eq_iff h01.symm h12 h02 h202.symm h212.symm h201]
        have hlt12 := h.2 (by decide : (1 : Fin 3) < 2)
        have hlt202 := h₂.2 (by decide : (0 : Fin 3) < 2)
        have hlt212 := h₂.2 (by decide : (1 : Fin 3) < 2)
        rintro ⟨e0, ⟨_, e2⟩ | ⟨_, e2⟩⟩ <;> omega
      simp [hs1, hs2, ht1, ht2]
    rw [h0, mul_zero]
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (k + 2)) ℝ ↦ p.coeff m) hpoly3
  rw [coeff_zero_eq, coeff_add_eq, coeff_add_eq, hz2, add_zero] at hcoeff
  have hz0 : (∑ g : StrictMonoEmb (k + 2) 2,
      c2 g • embedMonotone polyF82 g).coeff m = 0 := by
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [coeff_smul, smul_eq_mul]
    have h0 : (embedMonotone polyF82 g).coeff m = 0 := by
      by_contra hne
      have hsub : m.support ⊆ Finset.univ.image g.1 :=
        support_coeff_embedMonotone_subset polyF82 g hne
      have himg_le : (Finset.univ.image g.1).card ≤ 2 :=
        Finset.card_image_le.trans (by simp)
      have hle := (Finset.card_le_card hsub).trans himg_le
      omega
    rw [h0, mul_zero]
  rw [hz0, zero_add, coeff_sum, Finset.sum_eq_single h] at hcoeff
  · simp only [embedMonotone_eq_rename,
      polyF831_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
      rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq,
      coeff_add_eq, mul_add, ofNat_mul_assoc, coeff_ofNat_mul,
      coeff_X_pow_mul_X_pow, coeff_X_pow_mul3, coeff_X_pow] at hcoeff
    have ht1 : ¬ (m = Finsupp.single (h.1 0) 4 + Finsupp.single (h.1 1) 2 +
        Finsupp.single (h.1 2) 2) := by
      rw [hm_eq, single4_single2_single2_eq_iff h01.symm h12 h02 h01 h02 h12]
      rintro ⟨e0, _⟩
      exact h01.symm e0
    simp [m, hs1, hs2, ht1] at hcoeff
    linarith
  · intro h' _ hne
    simp only [embedMonotone_eq_rename,
      polyF831_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
      rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq,
      coeff_add_eq, mul_add, ofNat_mul_assoc, coeff_ofNat_mul,
      coeff_X_pow_mul_X_pow, coeff_X_pow_mul3, coeff_X_pow]
    have h'01 : h'.1 0 ≠ h'.1 1 := (h'.2 (by decide : (0 : Fin 3) < 1)).ne
    have h'02 : h'.1 0 ≠ h'.1 2 := (h'.2 (by decide : (0 : Fin 3) < 2)).ne
    have h'12 : h'.1 1 ≠ h'.1 2 := (h'.2 (by decide : (1 : Fin 3) < 2)).ne
    have ht1 : ¬ (m = Finsupp.single (h'.1 0) 4 + Finsupp.single (h'.1 1) 2 +
        Finsupp.single (h'.1 2) 2) := by
      rw [hm_eq, single4_single2_single2_eq_iff h01.symm h12 h02 h'01 h'02 h'12]
      have hlt01 := h.2 (by decide : (0 : Fin 3) < 1)
      have hlt'01 := h'.2 (by decide : (0 : Fin 3) < 1)
      have hlt'02 := h'.2 (by decide : (0 : Fin 3) < 2)
      rintro ⟨e0, ⟨e1, _⟩ | ⟨e1, _⟩⟩ <;> omega
    have ht2 : ¬ (m = Finsupp.single (h'.1 0) 2 + Finsupp.single (h'.1 1) 4 +
        Finsupp.single (h'.1 2) 2) := by
      have hrhs : Finsupp.single (h'.1 0) 2 + Finsupp.single (h'.1 1) 4 +
          Finsupp.single (h'.1 2) 2 =
          Finsupp.single (h'.1 1) 4 + Finsupp.single (h'.1 0) 2 +
          Finsupp.single (h'.1 2) 2 := by
        rw [add_comm (Finsupp.single (h'.1 0) 2) (Finsupp.single (h'.1 1) 4)]
      rw [hm_eq, hrhs, single4_single2_single2_eq_iff h01.symm h12 h02 h'01.symm h'12 h'02]
      have hlt01 := h.2 (by decide : (0 : Fin 3) < 1)
      have hlt'12 := h'.2 (by decide : (1 : Fin 3) < 2)
      rintro ⟨e1, ⟨e0, e2⟩ | ⟨e0, e2⟩⟩
      · apply hne; apply Subtype.ext; funext a; fin_cases a
        · exact e0.symm
        · exact e1.symm
        · exact e2.symm
      · omega
    simp [hs1, hs2, ht1, ht2]
  · intro h'
    exact False.elim (h' (Finset.mem_univ _))

private lemma deg8_coeff_three2_eq_zero (k : ℕ)
    (c2 : StrictMonoEmb (k + 2) 2 → ℝ)
    (c32 : StrictMonoEmb (k + 2) 3 → ℝ)
    (hpoly32 :
      (∑ g : StrictMonoEmb (k + 2) 2, c2 g • embedMonotone polyF82 g) +
      (∑ h₂ : StrictMonoEmb (k + 2) 3, c32 h₂ • embedMonotone polyF832 h₂) = 0) :
    ∀ h : StrictMonoEmb (k + 2) 3, c32 h = 0 := by
  intro h
  let m := Finsupp.single (h.1 0) 2 + Finsupp.single (h.1 1) 2 + Finsupp.single (h.1 2) 4
  have hm_eq :
      m = Finsupp.single (h.1 2) 4 + Finsupp.single (h.1 0) 2 + Finsupp.single (h.1 1) 2 := by
    dsimp only [m]
    rw [add_comm (Finsupp.single (h.1 0) 2 + Finsupp.single (h.1 1) 2), ← add_assoc]
  have h01 : h.1 0 ≠ h.1 1 := (h.2 (by decide : (0 : Fin 3) < 1)).ne
  have h02 : h.1 0 ≠ h.1 2 := (h.2 (by decide : (0 : Fin 3) < 2)).ne
  have h12 : h.1 1 ≠ h.1 2 := (h.2 (by decide : (1 : Fin 3) < 2)).ne
  have hsupp : m.support = {h.1 0, h.1 1, h.1 2} := by
    ext x
    simp only [m, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases k0 : x = h.1 0 <;> by_cases k1 : x = h.1 1 <;> by_cases k2 : x = h.1 2 <;>
      simp [k0, k1, k2, Ne.symm]
  have hm3 : m.support.card = 3 := by
    rw [hsupp, Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hs1 : ∀ a : Fin (k + 2), Finsupp.single a 8 ≠ m := fun a ↦
    ne_of_support_subset_card_lt hm3 (by simp : ({a} : Finset _).card < 3) _
      Finsupp.support_single_subset
  have hs2 : ∀ (a b : Fin (k + 2)) (da db : ℕ),
      ¬ (m = Finsupp.single a da + Finsupp.single b db) := fun a b da db e ↦
    ne_of_support_subset_card_lt hm3
      (Finset.card_le_two.trans_lt (by omega) : ({a, b} : Finset _).card < 3) _
      (Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_single_subset.trans (by simp))
        (Finsupp.support_single_subset.trans (by simp)))) e.symm
  have hz0 : (∑ g : StrictMonoEmb (k + 2) 2,
      c2 g • embedMonotone polyF82 g).coeff m = 0 := by
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [coeff_smul, smul_eq_mul]
    have h0 : (embedMonotone polyF82 g).coeff m = 0 := by
      by_contra hne
      have hsub : m.support ⊆ Finset.univ.image g.1 :=
        support_coeff_embedMonotone_subset polyF82 g hne
      have himg_le : (Finset.univ.image g.1).card ≤ 2 :=
        Finset.card_image_le.trans (by simp)
      have hle := (Finset.card_le_card hsub).trans himg_le
      omega
    rw [h0, mul_zero]
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (k + 2)) ℝ ↦ p.coeff m) hpoly32
  rw [coeff_zero_eq, coeff_add_eq, hz0, zero_add, coeff_sum,
    Finset.sum_eq_single h] at hcoeff
  · simp only [embedMonotone_eq_rename,
      polyF832_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
      rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq,
      coeff_add_eq, mul_add, ofNat_mul_assoc, coeff_ofNat_mul,
      coeff_X_pow_mul_X_pow, coeff_X_pow_mul3, coeff_X_pow] at hcoeff
    have ht1 : ¬ (m = Finsupp.single (h.1 0) 4 + Finsupp.single (h.1 1) 2 +
        Finsupp.single (h.1 2) 2) := by
      rw [hm_eq, single4_single2_single2_eq_iff h02.symm h12.symm h01 h01 h02 h12]
      rintro ⟨e0, _⟩
      exact h02.symm e0
    simp [m, hs1, hs2, ht1] at hcoeff
    linarith
  · intro h' _ hne
    simp only [embedMonotone_eq_rename,
      polyF832_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
      rename_X, coeff_smul, smul_eq_mul, coeff_sub_eq,
      coeff_add_eq, mul_add, ofNat_mul_assoc, coeff_ofNat_mul,
      coeff_X_pow_mul_X_pow, coeff_X_pow_mul3, coeff_X_pow]
    have h'01 : h'.1 0 ≠ h'.1 1 := (h'.2 (by decide : (0 : Fin 3) < 1)).ne
    have h'02 : h'.1 0 ≠ h'.1 2 := (h'.2 (by decide : (0 : Fin 3) < 2)).ne
    have h'12 : h'.1 1 ≠ h'.1 2 := (h'.2 (by decide : (1 : Fin 3) < 2)).ne
    have ht1 : ¬ (m = Finsupp.single (h'.1 0) 4 + Finsupp.single (h'.1 1) 2 +
        Finsupp.single (h'.1 2) 2) := by
      rw [hm_eq, single4_single2_single2_eq_iff h02.symm h12.symm h01 h'01 h'02 h'12]
      have hlt02 := h.2 (by decide : (0 : Fin 3) < 2)
      have hlt'01 := h'.2 (by decide : (0 : Fin 3) < 1)
      have hlt'02 := h'.2 (by decide : (0 : Fin 3) < 2)
      rintro ⟨e0, ⟨e1, _⟩ | ⟨e1, _⟩⟩ <;> omega
    have ht2 : ¬ (m = Finsupp.single (h'.1 0) 2 + Finsupp.single (h'.1 1) 2 +
        Finsupp.single (h'.1 2) 4) := by
      have hrhs : Finsupp.single (h'.1 0) 2 + Finsupp.single (h'.1 1) 2 +
          Finsupp.single (h'.1 2) 4 =
          Finsupp.single (h'.1 2) 4 + Finsupp.single (h'.1 0) 2 +
          Finsupp.single (h'.1 1) 2 := by
        rw [add_comm (Finsupp.single (h'.1 0) 2 + Finsupp.single (h'.1 1) 2), ← add_assoc]
      rw [hm_eq, hrhs,
        single4_single2_single2_eq_iff h02.symm h12.symm h01 h'02.symm h'12.symm h'01]
      have hlt01 := h.2 (by decide : (0 : Fin 3) < 1)
      have hlt'01 := h'.2 (by decide : (0 : Fin 3) < 1)
      rintro ⟨e2, ⟨e0, e1⟩ | ⟨e0, e1⟩⟩
      · apply hne; apply Subtype.ext; funext a; fin_cases a
        · exact e0.symm
        · exact e1.symm
        · exact e2.symm
      · omega
    simp [hs1, hs2, ht1, ht2]
  · intro h'
    exact False.elim (h' (Finset.mem_univ _))

/-- Explicit basis
$F_8 = f_{8,2}^{S_{k+2, 2}} \cup f_{8,3,1}^{S_{k+2, 3}} \cup f_{8,3,2}^{S_{k+2, 3}} \cup
f_{8,4}^{S_{k+2, 4}}$ of $\mathrm{FEvenHarm}_8(\mathbb{R}^{k + 2})$. -/
noncomputable def basisFEvenHarm8 (k : ℕ) :
    Module.Basis
      ((StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3) ⊕
        (StrictMonoEmb (k + 2) 3 ⊕ StrictMonoEmb (k + 2) 4))
      ℝ (FEvenHarm (k + 2) 8) :=
  let v :
      ((StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3) ⊕
        (StrictMonoEmb (k + 2) 3 ⊕ StrictMonoEmb (k + 2) 4)) → FEvenHarm (k + 2) 8
    | .inl (.inl g) =>
      ⟨⟨embedMonotone polyF82 g,
          embedMonotone_mem_harmonicSubmodule polyF82_mem_harmonicSubmodule g⟩,
        embedMonotone_isFullyEvenPoly polyF82_isFullyEvenPoly g⟩
    | .inl (.inr h₁) =>
      ⟨⟨embedMonotone polyF831 h₁,
          embedMonotone_mem_harmonicSubmodule polyF831_mem_harmonicSubmodule h₁⟩,
        embedMonotone_isFullyEvenPoly polyF831_isFullyEvenPoly h₁⟩
    | .inr (.inl h₂) =>
      ⟨⟨embedMonotone polyF832 h₂,
          embedMonotone_mem_harmonicSubmodule polyF832_mem_harmonicSubmodule h₂⟩,
        embedMonotone_isFullyEvenPoly polyF832_isFullyEvenPoly h₂⟩
    | .inr (.inr q) =>
      ⟨⟨embedMonotone polyF84 q,
          embedMonotone_mem_harmonicSubmodule polyF84_mem_harmonicSubmodule q⟩,
        embedMonotone_isFullyEvenPoly polyF84_isFullyEvenPoly q⟩
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpoly :
        (∑ g : StrictMonoEmb (k + 2) 2, c (.inl (.inl g)) • embedMonotone polyF82 g) +
        (∑ h₁ : StrictMonoEmb (k + 2) 3, c (.inl (.inr h₁)) • embedMonotone polyF831 h₁) +
        (∑ h₂ : StrictMonoEmb (k + 2) 3, c (.inr (.inl h₂)) • embedMonotone polyF832 h₂) +
        (∑ q : StrictMonoEmb (k + 2) 4, c (.inr (.inr q)) • embedMonotone polyF84 q) = 0 := by
      have h := congrArg (fun f : FEvenHarm (k + 2) 8 ↦ (f.1 : MvPolynomial (Fin (k + 2)) ℝ)) hc
      simpa [v, Fintype.sum_sum_type, add_assoc] using h
    have hc4 : ∀ q : StrictMonoEmb (k + 2) 4, c (.inr (.inr q)) = 0 :=
      deg8_coeff_four_eq_zero k _ _ _ _ hpoly
    have hpoly3 :
        (∑ g : StrictMonoEmb (k + 2) 2, c (.inl (.inl g)) • embedMonotone polyF82 g) +
        (∑ h₁ : StrictMonoEmb (k + 2) 3, c (.inl (.inr h₁)) • embedMonotone polyF831 h₁) +
        (∑ h₂ : StrictMonoEmb (k + 2) 3, c (.inr (.inl h₂)) • embedMonotone polyF832 h₂) = 0 := by
      simpa [hc4] using hpoly
    have hc31 : ∀ h : StrictMonoEmb (k + 2) 3, c (.inl (.inr h)) = 0 :=
      deg8_coeff_three1_eq_zero k _ _ _ hpoly3
    have hpoly32 :
        (∑ g : StrictMonoEmb (k + 2) 2, c (.inl (.inl g)) • embedMonotone polyF82 g) +
        (∑ h₂ : StrictMonoEmb (k + 2) 3, c (.inr (.inl h₂)) • embedMonotone polyF832 h₂) = 0 := by
      simpa [hc31] using hpoly3
    have hc32 : ∀ h : StrictMonoEmb (k + 2) 3, c (.inr (.inl h)) = 0 :=
      deg8_coeff_three2_eq_zero k _ _ hpoly32
    have hc2 : ∀ g : StrictMonoEmb (k + 2) 2, c (.inl (.inl g)) = 0 := by
      have hpoly2 : ∑ g' : StrictMonoEmb (k + 2) 2,
          c (.inl (.inl g')) • embedMonotone polyF82 g' = 0 := by
        simpa [hc31, hc32] using hpoly3
      exact deg8_coeff_two_eq_zero k _ hpoly2
    rintro ((g | h₁) | (h₂ | q))
    · exact hc2 g
    · exact hc31 h₁
    · exact hc32 h₂
    · exact hc4 q
  have : Nonempty
      ((StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3) ⊕
        (StrictMonoEmb (k + 2) 3 ⊕ StrictMonoEmb (k + 2) 4)) :=
    ⟨.inl (.inl ⟨fun a : Fin 2 ↦ ⟨a.1, by omega⟩, fun _ _ h ↦ h⟩)⟩
  basisOfLinearIndependentOfCardEqFinrank hv_li
    (by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        card_strictMonoEmb, card_strictMonoEmb, card_strictMonoEmb,
        finrank_fEvenHarm k 8 (by decide)]
      simp only [Nat.reduceDiv]
      have h1 : (k + 3).choose 3 = (k + 2).choose 2 + (k + 2).choose 3 :=
        Nat.choose_succ_succ (k + 2) 2
      have h2 : (k + 3).choose 4 = (k + 2).choose 3 + (k + 2).choose 4 :=
        Nat.choose_succ_succ (k + 2) 3
      have h3 : (k + 4).choose 4 = (k + 3).choose 3 + (k + 3).choose 4 :=
        Nat.choose_succ_succ (k + 3) 3
      rw [Nat.choose_symm_add]
      omega)

private lemma coe_basisFEvenHarm8_eq (k : ℕ) :
    (basisFEvenHarm8 k :
      (StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3) ⊕
        (StrictMonoEmb (k + 2) 3 ⊕ StrictMonoEmb (k + 2) 4) → FEvenHarm (k + 2) 8) =
      fun x ↦ match x with
      | .inl (.inl g) =>
        ⟨⟨embedMonotone polyF82 g,
            embedMonotone_mem_harmonicSubmodule polyF82_mem_harmonicSubmodule g⟩,
          embedMonotone_isFullyEvenPoly polyF82_isFullyEvenPoly g⟩
      | .inl (.inr h₁) =>
        ⟨⟨embedMonotone polyF831 h₁,
            embedMonotone_mem_harmonicSubmodule polyF831_mem_harmonicSubmodule h₁⟩,
          embedMonotone_isFullyEvenPoly polyF831_isFullyEvenPoly h₁⟩
      | .inr (.inl h₂) =>
        ⟨⟨embedMonotone polyF832 h₂,
            embedMonotone_mem_harmonicSubmodule polyF832_mem_harmonicSubmodule h₂⟩,
          embedMonotone_isFullyEvenPoly polyF832_isFullyEvenPoly h₂⟩
      | .inr (.inr q) =>
        ⟨⟨embedMonotone polyF84 q,
            embedMonotone_mem_harmonicSubmodule polyF84_mem_harmonicSubmodule q⟩,
          embedMonotone_isFullyEvenPoly polyF84_isFullyEvenPoly q⟩ := by
  have : Nonempty
      ((StrictMonoEmb (k + 2) 2 ⊕ StrictMonoEmb (k + 2) 3) ⊕
        (StrictMonoEmb (k + 2) 3 ⊕ StrictMonoEmb (k + 2) 4)) :=
    ⟨.inl (.inl ⟨fun a : Fin 2 ↦ ⟨a.1, by omega⟩, fun _ _ h ↦ h⟩)⟩
  exact coe_basisOfLinearIndependentOfCardEqFinrank _
    (by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        card_strictMonoEmb, card_strictMonoEmb, card_strictMonoEmb,
        finrank_fEvenHarm k 8 (by decide)]
      simp only [Nat.reduceDiv]
      have h1 : (k + 3).choose 3 = (k + 2).choose 2 + (k + 2).choose 3 :=
        Nat.choose_succ_succ (k + 2) 2
      have h2 : (k + 3).choose 4 = (k + 2).choose 3 + (k + 2).choose 4 :=
        Nat.choose_succ_succ (k + 2) 3
      have h3 : (k + 4).choose 4 = (k + 3).choose 3 + (k + 3).choose 4 :=
        Nat.choose_succ_succ (k + 3) 3
      rw [Nat.choose_symm_add]
      omega)

/-- Evaluation of `basisFEvenHarm8 k` on `.inl (.inl g)` yields `embedMonotone polyF82 g`. -/
@[simp]
theorem coe_basisFEvenHarm8_inl_inl_apply (k : ℕ) (g : StrictMonoEmb (k + 2) 2) :
    ((basisFEvenHarm8 k (.inl (.inl g)) : FEvenHarm (k + 2) 8).1 :
        MvPolynomial (Fin (k + 2)) ℝ) =
      embedMonotone polyF82 g :=
  congrArg (fun u : FEvenHarm (k + 2) 8 ↦ (u.1 : MvPolynomial (Fin (k + 2)) ℝ))
    (congrFun (coe_basisFEvenHarm8_eq k) (.inl (.inl g)))

/-- Evaluation of `basisFEvenHarm8 k` on `.inl (.inr h₁)` yields `embedMonotone polyF831 h₁`. -/
@[simp]
theorem coe_basisFEvenHarm8_inl_inr_apply (k : ℕ) (h₁ : StrictMonoEmb (k + 2) 3) :
    ((basisFEvenHarm8 k (.inl (.inr h₁)) : FEvenHarm (k + 2) 8).1 :
        MvPolynomial (Fin (k + 2)) ℝ) =
      embedMonotone polyF831 h₁ :=
  congrArg (fun u : FEvenHarm (k + 2) 8 ↦ (u.1 : MvPolynomial (Fin (k + 2)) ℝ))
    (congrFun (coe_basisFEvenHarm8_eq k) (.inl (.inr h₁)))

/-- Evaluation of `basisFEvenHarm8 k` on `.inr (.inl h₂)` yields `embedMonotone polyF832 h₂`. -/
@[simp]
theorem coe_basisFEvenHarm8_inr_inl_apply (k : ℕ) (h₂ : StrictMonoEmb (k + 2) 3) :
    ((basisFEvenHarm8 k (.inr (.inl h₂)) : FEvenHarm (k + 2) 8).1 :
        MvPolynomial (Fin (k + 2)) ℝ) =
      embedMonotone polyF832 h₂ :=
  congrArg (fun u : FEvenHarm (k + 2) 8 ↦ (u.1 : MvPolynomial (Fin (k + 2)) ℝ))
    (congrFun (coe_basisFEvenHarm8_eq k) (.inr (.inl h₂)))

/-- Evaluation of `basisFEvenHarm8 k` on `.inr (.inr q)` yields `embedMonotone polyF84 q`. -/
@[simp]
theorem coe_basisFEvenHarm8_inr_inr_apply (k : ℕ) (q : StrictMonoEmb (k + 2) 4) :
    ((basisFEvenHarm8 k (.inr (.inr q)) : FEvenHarm (k + 2) 8).1 :
        MvPolynomial (Fin (k + 2)) ℝ) =
      embedMonotone polyF84 q :=
  congrArg (fun u : FEvenHarm (k + 2) 8 ↦ (u.1 : MvPolynomial (Fin (k + 2)) ℝ))
    (congrFun (coe_basisFEvenHarm8_eq k) (.inr (.inr q)))

end Papers.arxiv_2406_04023
