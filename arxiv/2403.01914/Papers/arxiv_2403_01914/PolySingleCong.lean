module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences in several variables with congruence restrictions", arXiv:2403.01914,
   https://arxiv.org/abs/2403.01914, DOI: https://doi.org/10.1007/s00605-026-02221-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01914.PolyRamanujan
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Character
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Polynomial GCD/LCM Lemmas, CRT, Single Restricted Congruence, and Restricted Sum

This module formalizes the polynomial analogues of the preliminary GCD/LCM lemmas, pairwise-coprime
Chinese remainder theorem, single restricted linear congruence (Theorem 5, `sing lin thm ff`), and
restricted unit-coefficient sum formula (Theorem 6, `without coeff thm ff`) over `F[X]` for a
finite field `F`, from Karthick Babu, Bera, and Sury (arXiv:2403.01914), Sections 5 and 6.1.

## Main definitions and results

* `poly_gcd_prod_of_pairwise_isCoprime`, `poly_lcm_div_gcd_eq_div_gcd`,
  `poly_lcm_prod_div_prod_gcd`: polynomial GCD/LCM identities analogous to Lemmas 2–4.
* `exists_poly_crt_of_pairwise_isCoprime`: pairwise-coprime Chinese remainder theorem over `F[X]`.
* `polySingleCongResSet`, `polySingleCongResCount`, `polySingleCongResCount_pos_iff`,
  `polySingleCongResCount_eq`: **Theorem 5** (`sing lin thm ff`).
* `polyRestrictedSumSolSet`, `polyRestrictedSumSolCount`,
  `polyRestrictedSumSolCount_eq_polyTwistedOrbicyclic`,
  `polyRestrictedSumSolCount_eq_divisor_sum`: **Theorem 6** (`without coeff thm ff`).

All proofs use only standard Lean axioms.
-/

public section

open Polynomial Function
open scoped Polynomial

namespace Papers.arxiv_2403_01914

variable {F : Type*} [Field F]

/-! ### 1. Polynomial GCD/LCM identities and pairwise-coprime CRT -/

private theorem poly_bezout [DecidableEq F] (X Y : F[X]) :
    ∃ u v : F[X], u * X + v * Y = gcd X Y := by
  by_cases hg0 : gcd X Y = 0
  · exact ⟨0, 0, by simp [hg0]⟩
  · obtain ⟨u, v, huv⟩ := polyIsCoprime_div_gcd hg0
    refine ⟨u, v, ?_⟩
    have hmul := congrArg (gcd X Y * ·) huv
    calc u * X + v * Y
        = gcd X Y * (u * (X / gcd X Y) + v * (Y / gcd X Y)) := by
          rw [mul_add, ← mul_assoc, mul_comm (gcd X Y) u, mul_assoc,
            polyMul_div_cancel_of_dvd (gcd_dvd_left X Y), ← mul_assoc, mul_comm (gcd X Y) v,
            mul_assoc, polyMul_div_cancel_of_dvd (gcd_dvd_right X Y)]
      _ = gcd X Y := by rw [hmul, mul_one]

/-- Product rule for polynomial gcd against a pairwise-coprime family. -/
theorem poly_gcd_prod_of_pairwise_isCoprime [DecidableEq F] {ι : Type*}
    (s : Finset ι) (H : ι → F[X]) (hcop : (s : Set ι).Pairwise (IsCoprime on H)) (A : F[X]) :
    Associated (gcd A (∏ i ∈ s, H i)) (∏ i ∈ s, gcd A (H i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one (gcd_dvd_right A 1))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : IsCoprime (H a) (∏ i ∈ s, H i) :=
      IsCoprime.prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hcop_s : (s : Set ι).Pairwise (IsCoprime on H) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    exact (polyGcd_mul_coprime_associated hcop_a).trans
      (Associated.mul_left (gcd A (H a)) (ih hcop_s))

/-- Pairwise coprimality of a polynomial against a finite `lcm`. -/
private theorem poly_isCoprime_finset_lcm_right [DecidableEq F] {ι : Type*}
    {s : Finset ι} {A : F[X]} {f : ι → F[X]} (h : ∀ i ∈ s, IsCoprime A (f i)) :
    IsCoprime A (s.lcm f) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isCoprime_one_right]
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact polyIsCoprime_of_dvd (h1.mul_right h2) dvd_rfl
      (dvd_trans (dvd_mul_left _ _) (gcd_mul_lcm (f a) (s.lcm f)).dvd)

/-- Polynomial analogue of `lcm (H / D₁) (H / D₂) = H / gcd D₁ D₂`. -/
theorem poly_lcm_div_eq_div_gcd [DecidableEq F] {H D₁ D₂ : F[X]} (hH : H ≠ 0)
    (h1 : D₁ ∣ H) (h2 : D₂ ∣ H) :
    Associated (lcm (H / D₁) (H / D₂)) (H / gcd D₁ D₂) := by
  have hD1 : D₁ ≠ 0 := fun h0 ↦ hH (zero_dvd_iff.mp (h0 ▸ h1))
  have hD2 : D₂ ≠ 0 := fun h0 ↦ hH (zero_dvd_iff.mp (h0 ▸ h2))
  have hg0 : gcd D₁ D₂ ≠ 0 := polyGcd_ne_zero_of_left hD1
  have hgH : gcd D₁ D₂ ∣ H := dvd_trans (gcd_dvd_left D₁ D₂) h1
  refine associated_of_dvd_dvd (lcm_dvd ?_ ?_) ?_
  · refine (mul_dvd_mul_iff_left hg0).mp ?_
    rw [polyMul_div_cancel_of_dvd hgH]
    exact dvd_trans (mul_dvd_mul_right (gcd_dvd_left D₁ D₂) (H / D₁))
      (polyMul_div_cancel_of_dvd h1).dvd
  · refine (mul_dvd_mul_iff_left hg0).mp ?_
    rw [polyMul_div_cancel_of_dvd hgH]
    exact dvd_trans (mul_dvd_mul_right (gcd_dvd_right D₁ D₂) (H / D₂))
      (polyMul_div_cancel_of_dvd h2).dvd
  · obtain ⟨u, v, huv⟩ := poly_bezout D₁ D₂
    refine (mul_dvd_mul_iff_left hg0).mp ?_
    rw [polyMul_div_cancel_of_dvd hgH, ← huv, add_mul, mul_assoc, mul_assoc]
    have hd1 : H ∣ D₁ * lcm (H / D₁) (H / D₂) := by
      conv_lhs => rw [← polyMul_div_cancel_of_dvd h1]
      exact mul_dvd_mul_left D₁ (dvd_lcm_left _ _)
    have hd2 : H ∣ D₂ * lcm (H / D₁) (H / D₂) := by
      conv_lhs => rw [← polyMul_div_cancel_of_dvd h2]
      exact mul_dvd_mul_left D₂ (dvd_lcm_right _ _)
    exact dvd_add (dvd_mul_of_dvd_right hd1 u) (dvd_mul_of_dvd_right hd2 v)

/-- Polynomial analogue of Lemma 3 (`1var lcmgcd lem`):
`[H / (A₁, H), …, H / (A_n, H)]` is associated to `H / (A₁, …, A_n, H)`. -/
theorem poly_lcm_div_gcd_eq_div_gcd [DecidableEq F] {n : ℕ} {H : F[X]} (hH : H ≠ 0)
    (A : Fin n → F[X]) :
    Associated (Finset.univ.lcm (fun j ↦ H / gcd (A j) H))
      (H / gcd (Finset.univ.gcd A) H) := by
  suffices ∀ s : Finset (Fin n),
      Associated (s.lcm (fun j ↦ H / gcd (A j) H)) (H / gcd (s.gcd A) H) from this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.lcm_empty, Finset.gcd_empty, gcd_zero_left]
    have h1 := polyAssociated_div_of_associated Associated.rfl (associated_normalize H) dvd_rfl
    rw [EuclideanDomain.div_self hH] at h1
    exact h1
  | insert a s ha ih =>
    rw [Finset.lcm_insert, Finset.gcd_insert]
    have hstep : Associated (lcm (H / gcd (A a) H) (s.lcm (fun j ↦ H / gcd (A j) H)))
        (lcm (H / gcd (A a) H) (H / gcd (s.gcd A) H)) :=
      associated_of_dvd_dvd
        (lcm_dvd (dvd_lcm_left _ _) (dvd_trans ih.dvd (dvd_lcm_right _ _)))
        (lcm_dvd (dvd_lcm_left _ _) (dvd_trans ih.symm.dvd (dvd_lcm_right _ _)))
    refine hstep.trans ((poly_lcm_div_eq_div_gcd hH (gcd_dvd_right _ _) (gcd_dvd_right _ _)).trans
      ?_)
    refine polyAssociated_div_of_associated Associated.rfl ?_
      (dvd_trans (gcd_dvd_left _ _) (gcd_dvd_right _ _))
    exact associated_of_dvd_dvd
      (dvd_gcd (dvd_gcd (dvd_trans (gcd_dvd_left _ _) (gcd_dvd_left _ _))
        (dvd_trans (gcd_dvd_right _ _) (gcd_dvd_left _ _)))
        (dvd_trans (gcd_dvd_left _ _) (gcd_dvd_right _ _)))
      (dvd_gcd (dvd_gcd (dvd_trans (gcd_dvd_left _ _) (gcd_dvd_left _ _)) (gcd_dvd_right _ _))
        (dvd_gcd (dvd_trans (gcd_dvd_left _ _) (gcd_dvd_right _ _)) (gcd_dvd_right _ _)))

/-- For pairwise-coprime rows, `lcm` commutes with product. -/
private theorem poly_lcm_prod_of_pairwise_isCoprime [DecidableEq F] {k n : ℕ}
    (f : Fin k → Fin n → F[X])
    (hcop : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, IsCoprime (f i₁ j₁) (f i₂ j₂)) :
    Associated (Finset.univ.lcm (fun j ↦ ∏ i, f i j))
      (∏ i, Finset.univ.lcm (fun j ↦ f i j)) := by
  refine associated_of_dvd_dvd (Finset.lcm_dvd fun j _ ↦
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ Finset.dvd_lcm (Finset.mem_univ j)) ?_
  refine Finset.prod_dvd_of_coprime ?_ fun i _ ↦
    Finset.lcm_dvd fun j _ ↦
      dvd_trans (Finset.dvd_prod_of_mem (fun r ↦ f r j) (Finset.mem_univ i))
        (Finset.dvd_lcm (Finset.mem_univ j))
  intro i₁ _ i₂ _ hne
  refine poly_isCoprime_finset_lcm_right fun j₂ _ ↦ ?_
  exact (poly_isCoprime_finset_lcm_right fun j₁ _ ↦ (hcop i₁ i₂ hne j₁ j₂).symm).symm

/-- Polynomial analogue of Lemma 4 (`lcmgcd lem`): for pairwise-coprime nonzero `H_i`,
`[M / D₁, …, M / D_n]` is associated to `M / (L₁ ⋯ L_k)`. -/
theorem poly_lcm_prod_div_prod_gcd [DecidableEq F] {k n : ℕ} (H : Fin k → F[X])
    (hH : ∀ i, H i ≠ 0) (hcop : Pairwise (IsCoprime on H)) (A : Fin k → Fin n → F[X]) :
    Associated
      (Finset.univ.lcm (fun j ↦ (∏ i, H i) / ∏ i, gcd (A i j) (H i)))
      ((∏ i, H i) / ∏ i, gcd (Finset.univ.gcd (A i)) (H i)) := by
  have hprod_div : ∀ (D : Fin k → F[X]), (∀ i, D i ∣ H i) →
      (∏ i, H i) / (∏ i, D i) = ∏ i, (H i / D i) := fun D hD ↦ by
    have hD0 : ∀ i, D i ≠ 0 := fun i h0 ↦ hH i (zero_dvd_iff.mp (h0 ▸ hD i))
    apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD0 i)
    rw [polyMul_div_cancel_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hD i),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (polyMul_div_cancel_of_dvd (hD i)).symm
  have h1 : Finset.univ.lcm (fun j ↦ (∏ i, H i) / ∏ i, gcd (A i j) (H i)) =
      Finset.univ.lcm (fun j ↦ ∏ i, (H i / gcd (A i j) (H i))) := by
    congr 1; funext j; exact hprod_div (fun i ↦ gcd (A i j) (H i)) (fun i ↦ gcd_dvd_right _ _)
  have h2 : (∏ i, H i) / ∏ i, gcd (Finset.univ.gcd (A i)) (H i) =
      ∏ i, (H i / gcd (Finset.univ.gcd (A i)) (H i)) :=
    hprod_div (fun i ↦ gcd (Finset.univ.gcd (A i)) (H i)) (fun i ↦ gcd_dvd_right _ _)
  rw [h1, h2]
  have hstep1 := poly_lcm_prod_of_pairwise_isCoprime (fun i j ↦ H i / gcd (A i j) (H i))
    fun i₁ i₂ hne j₁ j₂ ↦ polyIsCoprime_of_dvd (hcop hne)
      (polyDiv_dvd_of_dvd (gcd_dvd_right _ _))
      (polyDiv_dvd_of_dvd (gcd_dvd_right _ _))
  have hstep2 : Associated (∏ i : Fin k, Finset.univ.lcm (fun j ↦ H i / gcd (A i j) (H i)))
      (∏ i : Fin k, (H i / gcd (Finset.univ.gcd (A i)) (H i))) := by
    suffices ∀ s : Finset (Fin k),
        Associated (∏ i ∈ s, Finset.univ.lcm (fun j ↦ H i / gcd (A i j) (H i)))
          (∏ i ∈ s, (H i / gcd (Finset.univ.gcd (A i)) (H i))) from this Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (poly_lcm_div_gcd_eq_div_gcd (hH a) (A a)).mul_mul ih
  exact hstep1.trans hstep2

/-- Pairwise-coprime Chinese remainder theorem over `F[X]`. -/
theorem exists_poly_crt_of_pairwise_isCoprime {k : ℕ} (H : Fin k → F[X])
    (hcop : Pairwise (IsCoprime on H)) (B : Fin k → F[X]) :
    ∃ B_crt : F[X], ∀ i, H i ∣ B_crt - B i := by
  classical
  suffices ∀ s : Finset (Fin k), ∃ x : F[X], ∀ i ∈ s, H i ∣ x - B i by
    obtain ⟨x, hx⟩ := this Finset.univ
    exact ⟨x, fun i ↦ hx i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih
    have hcop_a : IsCoprime (H a) (∏ i ∈ s, H i) :=
      IsCoprime.prod_right fun i hi ↦ hcop (fun h ↦ ha (h ▸ hi))
    obtain ⟨u, v, huv⟩ := hcop_a
    refine ⟨x + (∏ i ∈ s, H i) * v * (B a - x), fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · have heq : x + (∏ j ∈ s, H j) * v * (B i - x) - B i = -(u * H i * (B i - x)) := by
        linear_combination (B i - x) * huv
      rw [heq]; exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_left (H i) u) _)
    · have hdiv : H i ∣ (∏ j ∈ s, H j) * v * (B a - x) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem H his) v) _
      rw [add_sub_right_comm]; exact dvd_add (hx i his) hdiv

/-- Uniqueness part of CRT: if `H_i` are pairwise coprime, `∏ H_i ∣ X ↔ ∀ i, H_i ∣ X`. -/
theorem poly_prod_dvd_iff_of_pairwise_isCoprime {k : ℕ} {H : Fin k → F[X]}
    (hcop : Pairwise (IsCoprime on H)) {X : F[X]} :
    (∏ i, H i) ∣ X ↔ ∀ i, H i ∣ X :=
  ⟨fun h i ↦ dvd_trans (Finset.dvd_prod_of_mem H (Finset.mem_univ i)) h,
   fun h ↦ Finset.prod_dvd_of_coprime (fun _ _ _ _ hne ↦ hcop hne) (fun i _ ↦ h i)⟩

/-! ### 2. Single restricted polynomial linear congruence (Theorem 5, `sing lin thm ff`) -/

/-- The set of residue classes `x ∈ F[X] / (H)` solving `A * x ≡ B (mod H)` with `(x, H) = T`
(up to associates). -/
noncomputable def polySingleCongResSet [DecidableEq F] (H A B T : F[X]) :
    Set (F[X] ⧸ Ideal.span {H}) :=
  {x | Ideal.Quotient.mk (Ideal.span {H}) A * x = Ideal.Quotient.mk (Ideal.span {H}) B ∧
    Associated (gcd (Quotient.out x) H) T}

/-- Definitional unfolding of `polySingleCongResSet`. -/
theorem polySingleCongResSet_def [DecidableEq F] (H A B T : F[X]) :
    polySingleCongResSet H A B T =
      {x | Ideal.Quotient.mk (Ideal.span {H}) A * x = Ideal.Quotient.mk (Ideal.span {H}) B ∧
        Associated (gcd (Quotient.out x) H) T} := by rfl

@[simp] theorem mem_polySingleCongResSet [DecidableEq F] {H A B T : F[X]}
    {x : F[X] ⧸ Ideal.span {H}} :
    x ∈ polySingleCongResSet H A B T ↔
      Ideal.Quotient.mk (Ideal.span {H}) A * x = Ideal.Quotient.mk (Ideal.span {H}) B ∧
        Associated (gcd (Quotient.out x) H) T := by rfl

/-- The number of solutions modulo `H` to `A * X ≡ B (mod H)` with `(X, H) = T`. -/
noncomputable def polySingleCongResCount [DecidableEq F] (H A B T : F[X]) : ℕ :=
  Nat.card (polySingleCongResSet H A B T)

/-- Definitional unfolding of `polySingleCongResCount`. -/
theorem polySingleCongResCount_def [DecidableEq F] (H A B T : F[X]) :
    polySingleCongResCount H A B T = Nat.card (polySingleCongResSet H A B T) := by rfl

private theorem poly_gcd_mul_right_of_isCoprime [DecidableEq F] {A U H : F[X]}
    (hcop : IsCoprime U H) : gcd (A * U) H = gcd A H := by
  have hnorm := polyNormalize_eq_of_associated (associated_of_dvd_dvd
    (dvd_gcd
      ((polyIsCoprime_of_dvd hcop.symm (gcd_dvd_right (A * U) H) dvd_rfl).dvd_of_dvd_mul_right
        (gcd_dvd_left (A * U) H))
      (gcd_dvd_right (A * U) H))
    (dvd_gcd (dvd_mul_of_dvd_left (gcd_dvd_left A H) U) (gcd_dvd_right A H)))
  rwa [normalize_gcd, normalize_gcd] at hnorm

/-- **Theorem 5** (`sing lin thm ff`, exact solution count): when `H ≠ 0`, `T ≠ 0`,
`T ∣ (B, H)`, and `(A, H / T) = (B / T, H / T)`, the number of solutions modulo `H` to
`A * X ≡ B (mod H)` with `(X, H) = T` is `φ(H / T) / φ(H / (D * T))`, where `D = (A, H / T)`. -/
theorem polySingleCongResCount_eq [DecidableEq F] [Finite F] {H A B T : F[X]}
    (hH : H ≠ 0) (hT : T ≠ 0) (hTBH : T ∣ gcd B H)
    (hgcd : gcd A (H / T) = gcd (B / T) (H / T)) :
    polySingleCongResCount H A B T =
      Polynomial.polyTotient (H / T) /
        Polynomial.polyTotient (H / (gcd A (H / T) * T)) := by
  have hTH : T ∣ H := dvd_trans hTBH (gcd_dvd_right B H)
  have hTB : T ∣ B := dvd_trans hTBH (gcd_dvd_left B H)
  set T₀ : F[X] := normalize T
  have hT₀m : T₀.Monic := Polynomial.monic_normalize hT
  have hT₀a : Associated T₀ T := (associated_normalize T).symm
  have hT₀H : T₀ ∣ H := hT₀a.dvd_iff_dvd_left.mpr hTH
  have hT₀B : T₀ ∣ B := hT₀a.dvd_iff_dvd_left.mpr hTB
  set H' : F[X] := H / T₀
  have hH'0 : H' ≠ 0 := polyDiv_ne_zero_of_dvd hH hT₀H
  have hH'_assoc : Associated H' (H / T) :=
    polyAssociated_div_of_associated Associated.rfl hT₀a hT₀H
  have hBT_assoc : Associated (B / T₀) (B / T) :=
    polyAssociated_div_of_associated Associated.rfl hT₀a hT₀B
  set D : F[X] := gcd A H'
  have hD0 : D ≠ 0 := polyGcd_ne_zero_of_right hH'0
  have hDH' : D ∣ H' := gcd_dvd_right A H'
  have hDA : D ∣ A := gcd_dvd_left A H'
  have hD_eq : D = gcd A (H / T) := by
    have hnorm := polyNormalize_eq_of_associated (associated_of_dvd_dvd
      (dvd_gcd (gcd_dvd_left A H') (hH'_assoc.dvd_iff_dvd_right.mp (gcd_dvd_right A H')))
      (dvd_gcd (gcd_dvd_left A (H / T))
        (hH'_assoc.symm.dvd_iff_dvd_right.mp (gcd_dvd_right A (H / T)))))
    rwa [normalize_gcd, normalize_gcd] at hnorm
  have hD_eqB : D = gcd (B / T₀) H' := by
    rw [hD_eq, hgcd]
    have hnorm := polyNormalize_eq_of_associated (associated_of_dvd_dvd
      (dvd_gcd (hBT_assoc.symm.dvd_iff_dvd_right.mp (gcd_dvd_left _ _))
        (hH'_assoc.symm.dvd_iff_dvd_right.mp (gcd_dvd_right _ _)))
      (dvd_gcd (hBT_assoc.dvd_iff_dvd_right.mp (gcd_dvd_left _ _))
        (hH'_assoc.dvd_iff_dvd_right.mp (gcd_dvd_right _ _))))
    rwa [normalize_gcd, normalize_gcd] at hnorm
  have hDB' : D ∣ B / T₀ := hD_eqB ▸ gcd_dvd_left (B / T₀) H'
  set H'' : F[X] := H' / D
  have hH''0 : H'' ≠ 0 := polyDiv_ne_zero_of_dvd hH'0 hDH'
  have hH''H' : H'' ∣ H' := polyDiv_dvd_of_dvd hDH'
  have hH''_assoc : Associated H'' (H / (gcd A (H / T) * T)) := by
    have hDT_dvd : D * T₀ ∣ H := by
      rw [mul_comm, ← polyMul_div_cancel_of_dvd hT₀H]; exact mul_dvd_mul_left T₀ hDH'
    have hH''_eq : H'' = H / (D * T₀) := by
      apply mul_left_cancel₀ (mul_ne_zero hD0 hT₀m.ne_zero)
      rw [polyMul_div_cancel_of_dvd hDT_dvd]
      calc D * T₀ * (H' / D) = T₀ * (D * (H' / D)) := by ring
        _ = T₀ * H' := by rw [polyMul_div_cancel_of_dvd hDH']
        _ = H := polyMul_div_cancel_of_dvd hT₀H
    rw [hH''_eq, ← hD_eq]
    exact polyAssociated_div_of_associated Associated.rfl (Associated.mul_left D hT₀a) hDT_dvd
  set A' : F[X] := A / D
  set B' : F[X] := (B / T₀) / D
  have hA'cop : IsCoprime A' H'' := polyIsCoprime_div_gcd hD0
  have hB'cop : IsCoprime B' H'' := by
    have hcop := polyIsCoprime_div_gcd (hD_eqB ▸ hD0)
    rwa [← hD_eqB] at hcop
  obtain ⟨uA, huA⟩ := PaperLib.Polynomial.isUnit_quotient_span_mk_iff.mpr hA'cop
  obtain ⟨uB, huB⟩ := PaperLib.Polynomial.isUnit_quotient_span_mk_iff.mpr hB'cop
  let f : (F[X] ⧸ Ideal.span {H'})ˣ →* (F[X] ⧸ Ideal.span {H''})ˣ :=
    Units.map
      (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hH''H')).toMonoidHom
  have hf_surj : Function.Surjective f :=
    PaperLib.Polynomial.unitsMap_quotient_factor_surjective hH'0 hH''H'
  have hcond_iff : ∀ u : (F[X] ⧸ Ideal.span {H'})ˣ,
      polyMulQuotMap H T₀ (u : F[X] ⧸ Ideal.span {H'}) ∈ polySingleCongResSet H A B T ↔
        f u = uA⁻¹ * uB := by
    intro u
    set U : F[X] := Quotient.out (u : F[X] ⧸ Ideal.span {H'})
    have hUcop : IsCoprime U H' := by
      rw [← PaperLib.Polynomial.isUnit_quotient_span_mk_iff, Ideal.Quotient.mk_out]; exact u.isUnit
    have hgcd_u : Associated (gcd (Quotient.out (polyMulQuotMap H T₀ u)) H) T := by
      rw [polyMulQuotMap_def, polyGcd_eq_of_dvd_sub
          (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _))),
        polyGcd_mul_right_of_monic_dvd hT₀m hT₀H hUcop]
      exact hT₀a
    rw [mem_polySingleCongResSet, and_iff_left hgcd_u, polyMulQuotMap_def,
      ← map_mul (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hstep1 : H ∣ A * (T₀ * U) - B ↔ H' ∣ A * U - B / T₀ := by
      have hsub : A * (T₀ * U) - B = T₀ * (A * U - B / T₀) := by
        rw [mul_sub, polyMul_div_cancel_of_dvd hT₀B]; ring
      rw [hsub, ← polyMul_div_cancel_of_dvd hT₀H]
      exact mul_dvd_mul_iff_left hT₀m.ne_zero
    have hstep2 : H' ∣ A * U - B / T₀ ↔ H'' ∣ A' * U - B' := by
      have hsub : A * U - B / T₀ = D * (A' * U - B') := by
        rw [mul_sub, ← mul_assoc, polyMul_div_cancel_of_dvd hDA, polyMul_div_cancel_of_dvd hDB']
      rw [hsub, ← polyMul_div_cancel_of_dvd hDH']
      exact mul_dvd_mul_iff_left hD0
    have hstep3 : H'' ∣ A' * U - B' ↔ f u = uA⁻¹ * uB := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, ← huA, ← huB]
      have hfu : ((f u : (F[X] ⧸ Ideal.span {H''})ˣ) : F[X] ⧸ Ideal.span {H''}) =
          Ideal.Quotient.mk (Ideal.span {H''}) U := by
        change Ideal.Quotient.factor _ (u : F[X] ⧸ Ideal.span {H'}) = _
        rw [← Ideal.Quotient.mk_out (u : F[X] ⧸ Ideal.span {H'})]; rfl
      rw [← hfu, ← Units.val_mul, Units.val_inj, eq_inv_mul_iff_mul_eq]
    exact hstep1.trans (hstep2.trans hstep3)
  have hbij : Function.Bijective (fun u : {u : (F[X] ⧸ Ideal.span {H'})ˣ // f u = uA⁻¹ * uB} ↦
      (⟨polyMulQuotMap H T₀ (u.1 : F[X] ⧸ Ideal.span {H'}),
        (hcond_iff u.1).mpr u.2⟩ : polySingleCongResSet H A B T)) := by
    refine ⟨fun u₁ u₂ h ↦ Subtype.ext (Units.ext (polyMulQuotMap_injective hT₀m.ne_zero hT₀H
        (congrArg Subtype.val h))), fun ⟨x, hx⟩ ↦ ?_⟩
    have hgcd_x : gcd (Quotient.out x) H = T₀ := by
      have hnorm := polyNormalize_eq_of_associated (hx.2.trans hT₀a.symm)
      rwa [normalize_gcd, hT₀m.normalize_eq_self] at hnorm
    have hUcop : IsCoprime (Quotient.out x / T₀) H' := by
      have h := polyIsCoprime_div_gcd (hgcd_x.symm ▸ hT₀m.ne_zero)
      rwa [hgcd_x] at h
    obtain ⟨u, hu⟩ := PaperLib.Polynomial.isUnit_quotient_span_mk_iff.mpr hUcop
    have hmap : polyMulQuotMap H T₀ (u : F[X] ⧸ Ideal.span {H'}) = x := by
      rw [hu]; exact polyExists_mulQuotMap_of_dvd hT₀H (hgcd_x ▸ gcd_dvd_left _ _)
    exact ⟨⟨u, (hcond_iff u).mp (hmap.symm ▸ hx)⟩, Subtype.ext hmap⟩
  rw [polySingleCongResCount_def, ← Nat.card_congr (Equiv.ofBijective _ hbij)]
  obtain ⟨u₀, hu₀⟩ := hf_surj (uA⁻¹ * uB)
  have hfib_bij : Function.Bijective (fun k : f.ker ↦
      (⟨u₀ * k.1, by simp [map_mul, hu₀, MonoidHom.mem_ker.mp k.2]⟩ :
        {u : (F[X] ⧸ Ideal.span {H'})ˣ // f u = uA⁻¹ * uB})) := by
    refine ⟨fun k₁ k₂ h ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val h)), fun ⟨u, hu⟩ ↦ ?_⟩
    exact ⟨⟨u₀⁻¹ * u, by simp [map_mul, hu₀, hu]⟩, Subtype.ext (by simp)⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hfib_bij)]
  have hcard_mul := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
    ← Polynomial.polyTotient_of_ne_zero hH'0,
    ← Polynomial.polyTotient_of_ne_zero hH''0] at hcard_mul
  rw [Polynomial.polyTotient_associated hH'_assoc.symm,
    Polynomial.polyTotient_associated hH''_assoc.symm, ← hcard_mul,
    Nat.mul_div_cancel _ (PaperLib.Polynomial.polyTotient_pos hH''0)]

/-- **Theorem 5** (`sing lin thm ff`, solvability criterion): for `H ≠ 0` and `T ≠ 0`,
`A * X ≡ B (mod H)` has a solution `X` with `(X, H) = T` if and only if `T ∣ (B, H)` and
`(A, H / T) = (B / T, H / T)`. -/
theorem polySingleCongResCount_pos_iff [DecidableEq F] [Finite F] {H A B T : F[X]}
    (hH : H ≠ 0) (hT : T ≠ 0) :
    0 < polySingleCongResCount H A B T ↔
      T ∣ gcd B H ∧ gcd A (H / T) = gcd (B / T) (H / T) := by
  constructor
  · intro hpos
    rw [polySingleCongResCount_def, Nat.card_pos_iff] at hpos
    obtain ⟨⟨x, hcong, hgcd_x⟩, _⟩ := hpos
    set X : F[X] := Quotient.out x
    have hHX : H ∣ A * X - B := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, Ideal.Quotient.mk_out]
      exact hcong
    have hTH : T ∣ H := hgcd_x.dvd_iff_dvd_left.mp (gcd_dvd_right X H)
    have hTX : T ∣ X := hgcd_x.dvd_iff_dvd_left.mp (gcd_dvd_left X H)
    have hTB : T ∣ B := by
      have h1 := dvd_sub (dvd_mul_of_dvd_right hTX A) (dvd_trans hTH hHX)
      simpa using h1
    refine ⟨dvd_gcd hTB hTH, ?_⟩
    have hsub : H / T ∣ A * (X / T) - B / T := by
      refine (mul_dvd_mul_iff_left hT).mp ?_
      rw [polyMul_div_cancel_of_dvd hTH, mul_sub, ← mul_assoc, mul_comm T A, mul_assoc,
        polyMul_div_cancel_of_dvd hTX, polyMul_div_cancel_of_dvd hTB]
      exact hHX
    have hUcop : IsCoprime (X / T) (H / T) := by
      have hg0 : gcd X H ≠ 0 := polyGcd_ne_zero_of_right hH
      have h1 := polyIsCoprime_div_gcd (X := X) (Y := H) hg0
      have hX_a := polyAssociated_div_of_associated Associated.rfl hgcd_x (gcd_dvd_left X H)
      have hH_a := polyAssociated_div_of_associated Associated.rfl hgcd_x (gcd_dvd_right X H)
      exact polyIsCoprime_of_dvd h1 hX_a.symm.dvd hH_a.symm.dvd
    rw [← poly_gcd_mul_right_of_isCoprime hUcop, polyGcd_eq_of_dvd_sub hsub]
  · rintro ⟨hTBH, hgcd⟩
    rw [polySingleCongResCount_eq hH hT hTBH hgcd]
    have hTH : T ∣ H := dvd_trans hTBH (gcd_dvd_right B H)
    have hHT0 : H / T ≠ 0 := polyDiv_ne_zero_of_dvd hH hTH
    have hDT_dvd : gcd A (H / T) * T ∣ H := by
      conv_rhs => rw [← polyMul_div_cancel_of_dvd hTH]
      rw [mul_comm]
      exact mul_dvd_mul_left T (gcd_dvd_right A (H / T))
    have hdiv_dvd : H / (gcd A (H / T) * T) ∣ H / T := by
      refine (mul_dvd_mul_iff_left hT).mp ?_
      rw [polyMul_div_cancel_of_dvd hTH]
      exact dvd_trans (dvd_mul_left _ (gcd A (H / T)))
        (by rw [← mul_assoc, polyMul_div_cancel_of_dvd hDT_dvd])
    exact Nat.div_pos
      (Nat.le_of_dvd (PaperLib.Polynomial.polyTotient_pos hHT0)
        (polyTotient_dvd_of_dvd hHT0 hdiv_dvd))
      (PaperLib.Polynomial.polyTotient_pos (polyDiv_ne_zero_of_dvd hH hDT_dvd))

/-- Existential form of **Theorem 5** (`sing lin thm ff`) over `F[X]`. -/
theorem exists_poly_singleCongRes_iff [DecidableEq F] [Finite F] {H A B T : F[X]}
    (hH : H ≠ 0) (hT : T ≠ 0) :
    (∃ X : F[X], H ∣ A * X - B ∧ Associated (gcd X H) T) ↔
      T ∣ gcd B H ∧ gcd A (H / T) = gcd (B / T) (H / T) := by
  rw [← polySingleCongResCount_pos_iff hH hT, polySingleCongResCount_def, Nat.card_pos_iff]
  have _ := PaperLib.Polynomial.finite_quotient_span hH
  refine ⟨fun ⟨X, hcong, hgcd⟩ ↦ ⟨⟨⟨Ideal.Quotient.mk (Ideal.span {H}) X, ?_, ?_⟩⟩,
    Subtype.finite⟩, fun ⟨⟨⟨x, hcong, hgcd⟩⟩, _⟩ ↦ ⟨Quotient.out x, ?_, hgcd⟩⟩
  · rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hcong
  · rw [polyGcd_eq_of_dvd_sub
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _)))]
    exact hgcd
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, Ideal.Quotient.mk_out]
    exact hcong

/-! ### 3. Restricted polynomial linear sum (Theorem 6, `without coeff thm ff`) -/

/-- The set of `k`-tuples `x : Fin k → F[X] / (H)` satisfying `∑ i, x i = B mod H` and
`(x i, H) = Hs i` (up to associates) for each `i`. -/
noncomputable def polyRestrictedSumSolSet [DecidableEq F] (H B : F[X]) {k : ℕ}
    (Hs : Fin k → F[X]) : Set (Fin k → F[X] ⧸ Ideal.span {H}) :=
  {x | ∑ i, x i = Ideal.Quotient.mk (Ideal.span {H}) B ∧
    ∀ i, Associated (gcd (Quotient.out (x i)) H) (Hs i)}

/-- Definitional unfolding of `polyRestrictedSumSolSet`. -/
theorem polyRestrictedSumSolSet_def [DecidableEq F] (H B : F[X]) {k : ℕ} (Hs : Fin k → F[X]) :
    polyRestrictedSumSolSet H B Hs =
      {x | ∑ i, x i = Ideal.Quotient.mk (Ideal.span {H}) B ∧
        ∀ i, Associated (gcd (Quotient.out (x i)) H) (Hs i)} := by rfl

@[simp] theorem mem_polyRestrictedSumSolSet [DecidableEq F] {H B : F[X]} {k : ℕ}
    {Hs : Fin k → F[X]} {x : Fin k → F[X] ⧸ Ideal.span {H}} :
    x ∈ polyRestrictedSumSolSet H B Hs ↔
      ∑ i, x i = Ideal.Quotient.mk (Ideal.span {H}) B ∧
        ∀ i, Associated (gcd (Quotient.out (x i)) H) (Hs i) := by rfl

/-- The number of solutions modulo `H` to `X₁ + ⋯ + X_k ≡ B (mod H)` with `(X_i, H) = H_i`. -/
noncomputable def polyRestrictedSumSolCount [DecidableEq F] (H B : F[X]) {k : ℕ}
    (Hs : Fin k → F[X]) : ℕ :=
  Nat.card (polyRestrictedSumSolSet H B Hs)

/-- Definitional unfolding of `polyRestrictedSumSolCount`. -/
theorem polyRestrictedSumSolCount_def [DecidableEq F] (H B : F[X]) {k : ℕ} (Hs : Fin k → F[X]) :
    polyRestrictedSumSolCount H B Hs = Nat.card (polyRestrictedSumSolSet H B Hs) := by rfl

/-- The restricted-sum solution count equals the `k`-fold Cauchy convolution of `ρ_{H, H_i}`. -/
theorem polyRestrictedSumSolCount_eq_polyFinCauchyConv [DecidableEq F] [Finite F]
    {H : F[X]} (hH : H ≠ 0) (B : F[X]) {k : ℕ} (Hs : Fin k → F[X]) :
    (polyRestrictedSumSolCount H B Hs : ℂ) =
      polyFinCauchyConv H (fun i ↦ polyGcdIndicator H (Hs i)) B := by
  classical
  have _ := PaperLib.Polynomial.finite_quotient_span hH
  let _ : Fintype (F[X] ⧸ Ideal.span {H}) := Fintype.ofFinite _
  induction k generalizing B with
  | zero =>
    rw [polyFinCauchyConv_zero, polyRestrictedSumSolCount_def, Nat.card_eq_fintype_card]
    by_cases hHB : H ∣ B
    · have huniq : Unique (polyRestrictedSumSolSet H B Hs) :=
        ⟨⟨⟨Fin.elim0, by
          simp [mem_polyRestrictedSumSolSet,
            (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hHB)).symm]⟩⟩,
         fun ⟨x, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
      rw [Fintype.card_unique, Nat.cast_one, ite_eq_left hHB]
    · have hemp : IsEmpty (polyRestrictedSumSolSet H B Hs) := ⟨fun ⟨_, hx⟩ ↦ hHB <| by
        rw [mem_polyRestrictedSumSolSet, Finset.univ_eq_empty, Finset.sum_empty] at hx
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx.1.symm)⟩
      rw [Fintype.card_eq_zero, Nat.cast_zero, ite_eq_right hHB]
  | succ k ih =>
    rw [polyFinCauchyConv_succ, polyCauchyConv_def, finsum_eq_sum_of_fintype]
    simp_rw [← ih]
    rw [polyRestrictedSumSolCount_def, Nat.card_eq_fintype_card]
    have hpart : Fintype.card (polyRestrictedSumSolSet H B Hs) =
        ∑ x₀ : F[X] ⧸ Ideal.span {H},
          if Associated (gcd (Quotient.out x₀) H) (Hs 0) then
            polyRestrictedSumSolCount H (B - Quotient.out x₀) (fun i ↦ Hs i.succ)
          else 0 := by
      have hcard_fin : Fintype.card (polyRestrictedSumSolSet H B Hs) =
          (Finset.univ.filter (fun x : Fin (k + 1) → F[X] ⧸ Ideal.span {H} ↦
            x ∈ polyRestrictedSumSolSet H B Hs)).card := by
        rw [Fintype.card_subtype]
      rw [hcard_fin, Finset.card_eq_sum_card_fiberwise (f := fun x ↦ x 0)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      split_ifs with hx₀
      · rw [polyRestrictedSumSolCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_nbij (fun x i ↦ x i.succ)
          (fun x hx ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              mem_polyRestrictedSumSolSet] at hx ⊢
            have hsum := hx.1.1
            rw [Fin.sum_univ_succ, hx.2] at hsum
            refine ⟨?_, fun i ↦ hx.1.2 i.succ⟩
            rw [map_sub, Ideal.Quotient.mk_out, eq_sub_iff_add_eq', hsum])
          (fun x₁ hx₁ x₂ hx₂ heq ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
            funext i; refine Fin.cases ?_ (fun j ↦ congrFun heq j) i
            exact hx₁.2.trans hx₂.2.symm)
          (fun y hy ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              mem_polyRestrictedSumSolSet] at hy
            refine ⟨Fin.cons x₀ y, Finset.mem_coe.mpr (by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                mem_polyRestrictedSumSolSet, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
              refine ⟨⟨?_, fun i ↦ Fin.cases hx₀ hy.2 i⟩, trivial⟩
              rw [hy.1, map_sub, Ideal.Quotient.mk_out, add_sub_cancel]), funext fun _ ↦ rfl⟩)
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_polyRestrictedSumSolSet] at hx
        exact hx₀ (hmem ▸ hx.2 0)
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [polyGcdIndicator_def]
    split_ifs <;> simp

/-- Ramanujan-sum / twisted-orbicyclic representation of `polyRestrictedSumSolCount`. -/
theorem polyRestrictedSumSolCount_eq_polyTwistedOrbicyclic [DecidableEq F] [Finite F]
    {H : F[X]} (hH : H ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (B : F[X]) {k : ℕ}
    {Hs : Fin k → F[X]} (hHs0 : ∀ i, Hs i ≠ 0) (hHs : ∀ i, Hs i ∣ H) :
    (polyRestrictedSumSolCount H B Hs : ℂ) =
      polyTwistedOrbicyclic ψ H (-B) (fun i ↦ H / Hs i) := by
  rw [polyRestrictedSumSolCount_eq_polyFinCauchyConv hH B Hs,
    polyIdft_polyDft hH hψ (isPolyPeriodicMod_polyFinCauchyConv _) B, polyTwistedOrbicyclic_def]
  congr 1; refine finsum_congr fun x ↦ ?_
  rw [polyDft_polyFinCauchyConv hH ψ]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ polyDft_polyGcdIndicator hH (hHs0 i) (hHs i) ψ _

/-- **Theorem 6** (`without coeff thm ff`): for nonzero `H` and nonzero divisors `H_i ∣ H`,
the number of solutions modulo `H` to `X₁ + ⋯ + X_k ≡ B (mod H)` with `(X_i, H) = H_i` is
`|H|⁻¹ ∑_{D ∣ H} η(B, D) ∏_{i=1}^k η(H / D, H / H_i)`. -/
theorem polyRestrictedSumSolCount_eq_divisor_sum [DecidableEq F] [Finite F]
    {H : F[X]} (hH : H ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (B : F[X]) {k : ℕ}
    {Hs : Fin k → F[X]} (hHs0 : ∀ i, Hs i ≠ 0) (hHs : ∀ i, Hs i ∣ H) :
    (polyRestrictedSumSolCount H B Hs : ℂ) =
      (Polynomial.polyNorm H : ℂ)⁻¹ *
        ∑ D ∈ monicDivisors H, polyRamanujanSum ψ B D *
          ∏ i, polyRamanujanSum ψ (H / D) (H / Hs i) := by
  classical
  have _ := PaperLib.Polynomial.finite_quotient_span hH
  let _ : Fintype (F[X] ⧸ Ideal.span {H}) := Fintype.ofFinite _
  rw [polyRestrictedSumSolCount_eq_polyTwistedOrbicyclic hH hψ B hHs0 hHs,
    polyTwistedOrbicyclic_def]
  congr 1
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := monicDivisors H) (g := fun x : F[X] ⧸ Ideal.span {H} ↦ gcd (Quotient.out x) H)
    (fun x _ ↦ (mem_monicDivisors_of_ne_zero hH).mpr
      ⟨by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hH),
       gcd_dvd_right _ _⟩)]
  have hpart : ∀ D ∈ monicDivisors H,
      ∑ x ∈ Finset.univ.filter (fun x : F[X] ⧸ Ideal.span {H} ↦ gcd (Quotient.out x) H = D),
          (∏ i, polyRamanujanSum ψ (Quotient.out x) (H / Hs i)) *
            polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) (-B) * x) =
        polyRamanujanSum ψ B (H / D) * ∏ i, polyRamanujanSum ψ D (H / Hs i) := by
    intro D hD
    have hDm := (mem_monicDivisors_of_ne_zero hH).mp hD
    have hq0 : H / D ≠ 0 := polyDiv_ne_zero_of_dvd hH hDm.2
    have _ := PaperLib.Polynomial.finite_quotient_span hq0
    let _ : Fintype (F[X] ⧸ Ideal.span {H / D})ˣ := Fintype.ofFinite _
    have hprod_eq : ∀ x ∈ Finset.univ.filter
        (fun x : F[X] ⧸ Ideal.span {H} ↦ gcd (Quotient.out x) H = D),
        ∏ i, polyRamanujanSum ψ (Quotient.out x) (H / Hs i) =
          ∏ i, polyRamanujanSum ψ D (H / Hs i) := by
      intro x hx
      have hgx : gcd (Quotient.out x) H = D := (Finset.mem_filter.mp hx).2
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi0 : H / Hs i ≠ 0 := polyDiv_ne_zero_of_dvd hH (hHs i)
      rw [← polyRamanujanSum_gcd_left hi0 hψ (Quotient.out x),
        ← polyRamanujanSum_gcd_left hi0 hψ D]
      refine polyRamanujanSum_associated_left hi0 hψ ?_
      rw [← hgx]
      exact associated_of_dvd_dvd
        (dvd_gcd (dvd_gcd (gcd_dvd_left _ _) (dvd_trans (gcd_dvd_right _ _)
          (polyDiv_dvd_of_dvd (hHs i)))) (gcd_dvd_right _ _))
        (dvd_gcd (dvd_trans (gcd_dvd_left _ _) (gcd_dvd_left _ _)) (gcd_dvd_right _ _))
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [hprod_eq x hx], ← Finset.mul_sum, mul_comm]
    congr 1
    rw [← polyRamanujanSum_neg_left hq0 hψ B, polyRamanujanSum_eq_sum _ _ hq0]
    refine (Finset.sum_nbij (fun u : (F[X] ⧸ Ideal.span {H / D})ˣ ↦ polyMulQuotMap H D u)
      (fun u _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hBcop : IsCoprime (Quotient.out (u : F[X] ⧸ Ideal.span {H / D})) (H / D) := by
          rw [← PaperLib.Polynomial.isUnit_quotient_span_mk_iff, Ideal.Quotient.mk_out]
          exact u.isUnit
        rw [polyMulQuotMap_def, polyGcd_eq_of_dvd_sub
          (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _)))]
        exact polyGcd_mul_right_of_monic_dvd hDm.1 hDm.2 hBcop)
      (fun _ _ _ _ hgu ↦ Units.ext (polyMulQuotMap_injective hDm.1.ne_zero hDm.2 hgu))
      (fun x hx ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hBcop : IsCoprime (Quotient.out x / D) (H / D) := by
          rw [← hx]; exact polyIsCoprime_div_gcd (hx.symm ▸ hDm.1.ne_zero)
        obtain ⟨u, hu⟩ := PaperLib.Polynomial.isUnit_quotient_span_mk_iff.mpr hBcop
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_univ u), by
          dsimp only; rw [hu]
          exact polyExists_mulQuotMap_of_dvd hDm.2 (hx ▸ gcd_dvd_left _ _)⟩)
      (fun u _ ↦ by
        rw [polyMulQuotMap_def, ← map_mul (Ideal.Quotient.mk _), ← polyAddChar_def,
          polyAddChar_mul_dvd ψ (-B) hH hDm.1 hDm.2, polyAddChar_def,
          map_mul (Ideal.Quotient.mk _), Ideal.Quotient.mk_out])).symm
  rw [Finset.sum_congr rfl hpart]
  refine Finset.sum_nbij (fun D ↦ normalize (H / D))
    (fun D hD ↦ polyNormalize_div_mem_monicDivisors hH hD)
    (fun D₁ hD₁ D₂ hD₂ h ↦ by
      simpa [polyNormalize_div_normalize_div hH (Finset.mem_coe.mp hD₁),
        polyNormalize_div_normalize_div hH (Finset.mem_coe.mp hD₂)] using
        congrArg (fun E ↦ normalize (H / E)) h)
    (fun E hE ↦ ⟨normalize (H / E),
      Finset.mem_coe.mpr (polyNormalize_div_mem_monicDivisors hH (Finset.mem_coe.mp hE)),
      polyNormalize_div_normalize_div hH (Finset.mem_coe.mp hE)⟩)
    (fun D hD ↦ by
      congr 1
      · exact polyRamanujanSum_associated_right ψ B (associated_normalize (H / D))
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hinv : Associated D (H / normalize (H / D)) := by
          conv_lhs => rw [← polyNormalize_div_normalize_div hH hD]
          exact (associated_normalize (H / normalize (H / D))).symm
        exact polyRamanujanSum_associated_left (polyDiv_ne_zero_of_dvd hH (hHs i)) hψ hinv)

end Papers.arxiv_2403_01914
