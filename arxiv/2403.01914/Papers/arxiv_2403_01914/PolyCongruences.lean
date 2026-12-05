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

public import Papers.arxiv_2403_01914.PolySingleCong
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Character

/-!
# Systems of Polynomial Linear Congruences with Congruence Restrictions

This module formalizes the polynomial-ring main theorems of Karthick Babu, Bera, and Sury
(arXiv:2403.01914), Sections 5 and 6.1, over `F[X]` for a finite field `F`:

* **Theorem 4** (`soln of congs thm ff`): solvability criterion and exact solution count
  `|H|^(n - 1) ∏_i |L_i|` for a system of `k` linear congruences in `n` unknowns with pairwise
  coprime moduli `H_1, …, H_k` (`polyLinearCongSysCount_eq_ite`, `polyLinearCongSys_nonempty_iff`,
  `exists_poly_linearCongSys_iff`, `polyLinearCongSysCount_eq`).
* **Theorem 7** (`res lin cong ff`): exact Ramanujan-sum formula for the number of solutions to
  the system with gcd restrictions `(X_j, H_i) = T_{ij}` (`polyRestrictedLinearCongSysCount_eq`).

All proofs use only standard Lean axioms.
-/

public section

open Polynomial Function
open scoped Polynomial

namespace Papers.arxiv_2403_01914

variable {F : Type*} [Field F]

/-! ### 1. Solution sets and CRT reduction -/

/-- The solution set in `(F[X] / (∏ H_i))^n` of the system of polynomial linear congruences
`∑_j A_{ij} X_j ≡ B_i (mod H_i)` (`1 ≤ i ≤ k`). -/
noncomputable def polyLinearCongSysSet {k n : ℕ} (H : Fin k → F[X])
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) :
    Set (Fin n → F[X] ⧸ Ideal.span {∏ i, H i}) :=
  {x | ∀ i, H i ∣ (∑ j, A i j * Quotient.out (x j)) - B i}

/-- Definitional unfolding of `polyLinearCongSysSet`. -/
theorem polyLinearCongSysSet_def {k n : ℕ} (H : Fin k → F[X])
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) :
    polyLinearCongSysSet H A B =
      {x | ∀ i, H i ∣ (∑ j, A i j * Quotient.out (x j)) - B i} := by rfl

@[simp] theorem mem_polyLinearCongSysSet {k n : ℕ} {H : Fin k → F[X]}
    {A : Fin k → Fin n → F[X]} {B : Fin k → F[X]}
    {x : Fin n → F[X] ⧸ Ideal.span {∏ i, H i}} :
    x ∈ polyLinearCongSysSet H A B ↔
      ∀ i, H i ∣ (∑ j, A i j * Quotient.out (x j)) - B i := by rfl

/-- The number of solutions modulo `∏ H_i` to the system `∑_j A_{ij} X_j ≡ B_i (mod H_i)`. -/
noncomputable def polyLinearCongSysCount {k n : ℕ} (H : Fin k → F[X])
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) : ℕ :=
  Nat.card (polyLinearCongSysSet H A B)

/-- Definitional unfolding of `polyLinearCongSysCount`. -/
theorem polyLinearCongSysCount_def {k n : ℕ} (H : Fin k → F[X])
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) :
    polyLinearCongSysCount H A B = Nat.card (polyLinearCongSysSet H A B) := by rfl

/-- The solution set in `(F[X] / (∏ H_i))^n` of the system with gcd restrictions
`(X_j, H_i) = T_{ij}` (up to associates). -/
noncomputable def polyRestrictedLinearCongSysSet [DecidableEq F] {k n : ℕ} (H : Fin k → F[X])
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) (T : Fin k → Fin n → F[X]) :
    Set (Fin n → F[X] ⧸ Ideal.span {∏ i, H i}) :=
  {x | x ∈ polyLinearCongSysSet H A B ∧
    ∀ i j, Associated (gcd (Quotient.out (x j)) (H i)) (T i j)}

/-- Definitional unfolding of `polyRestrictedLinearCongSysSet`. -/
theorem polyRestrictedLinearCongSysSet_def [DecidableEq F] {k n : ℕ} (H : Fin k → F[X])
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) (T : Fin k → Fin n → F[X]) :
    polyRestrictedLinearCongSysSet H A B T =
      {x | x ∈ polyLinearCongSysSet H A B ∧
        ∀ i j, Associated (gcd (Quotient.out (x j)) (H i)) (T i j)} := by rfl

@[simp] theorem mem_polyRestrictedLinearCongSysSet [DecidableEq F] {k n : ℕ} {H : Fin k → F[X]}
    {A : Fin k → Fin n → F[X]} {B : Fin k → F[X]} {T : Fin k → Fin n → F[X]}
    {x : Fin n → F[X] ⧸ Ideal.span {∏ i, H i}} :
    x ∈ polyRestrictedLinearCongSysSet H A B T ↔
      x ∈ polyLinearCongSysSet H A B ∧
        ∀ i j, Associated (gcd (Quotient.out (x j)) (H i)) (T i j) := by rfl

/-- The number of solutions modulo `∏ H_i` to the restricted system. -/
noncomputable def polyRestrictedLinearCongSysCount [DecidableEq F] {k n : ℕ} (H : Fin k → F[X])
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) (T : Fin k → Fin n → F[X]) : ℕ :=
  Nat.card (polyRestrictedLinearCongSysSet H A B T)

/-- Definitional unfolding of `polyRestrictedLinearCongSysCount`. -/
theorem polyRestrictedLinearCongSysCount_def [DecidableEq F] {k n : ℕ} (H : Fin k → F[X])
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) (T : Fin k → Fin n → F[X]) :
    polyRestrictedLinearCongSysCount H A B T =
      Nat.card (polyRestrictedLinearCongSysSet H A B T) := by rfl

/-- Membership of an explicit polynomial tuple `X` in `polyLinearCongSysSet`. -/
theorem mem_polyLinearCongSysSet_mk {k n : ℕ} (H : Fin k → F[X])
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) (X : Fin n → F[X]) :
    (fun j ↦ Ideal.Quotient.mk (Ideal.span {∏ i, H i}) (X j)) ∈ polyLinearCongSysSet H A B ↔
      ∀ i, H i ∣ (∑ j, A i j * X j) - B i := by
  rw [mem_polyLinearCongSysSet]
  refine forall_congr' fun i ↦ ?_
  have hdiff : H i ∣ (∑ j, A i j * Quotient.out (Ideal.Quotient.mk (Ideal.span {∏ r, H r}) (X j)))
      - (∑ j, A i j * X j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right (dvd_trans (Finset.dvd_prod_of_mem H (Finset.mem_univ i)) ?_) _
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _))
  constructor
  · intro h
    have hsub := dvd_sub h hdiff
    simpa [sub_sub_sub_cancel_left] using hsub
  · intro h
    have hadd := dvd_add hdiff h
    simpa [sub_add_sub_cancel] using hadd

/-- Existence of a polynomial solution is equivalent to nonemptiness of `polyLinearCongSysSet`. -/
theorem exists_poly_sol_iff_polyLinearCongSysSet_nonempty {k n : ℕ} (H : Fin k → F[X])
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) :
    (∃ X : Fin n → F[X], ∀ i, H i ∣ (∑ j, A i j * X j) - B i) ↔
      (polyLinearCongSysSet H A B).Nonempty :=
  ⟨fun ⟨X, hX⟩ ↦ ⟨fun j ↦ Ideal.Quotient.mk (Ideal.span {∏ i, H i}) (X j),
      (mem_polyLinearCongSysSet_mk H A B X).mpr hX⟩,
   fun ⟨x, hx⟩ ↦ ⟨fun j ↦ Quotient.out (x j), hx⟩⟩

/-- CRT reformulation of the system `∑_j A_{ij} X_j ≡ B_i (mod H_i)` as a single congruence
modulo `M = ∏ H_i`. -/
private theorem mem_polyLinearCongSysSet_iff_sum_crt {k n : ℕ} (H : Fin k → F[X])
    (hcop : Pairwise (IsCoprime on H)) (A : Fin k → Fin n → F[X]) (B : Fin k → F[X])
    {A_crt : Fin n → F[X]} (hA : ∀ j i, H i ∣ A_crt j - A i j)
    {B_crt : F[X]} (hB : ∀ i, H i ∣ B_crt - B i)
    (x : Fin n → F[X] ⧸ Ideal.span {∏ i, H i}) :
    x ∈ polyLinearCongSysSet H A B ↔
      ∑ j, Ideal.Quotient.mk (Ideal.span {∏ i, H i}) (A_crt j) * x j =
        Ideal.Quotient.mk (Ideal.span {∏ i, H i}) B_crt := by
  have hmk : ∑ j, Ideal.Quotient.mk (Ideal.span {∏ i, H i}) (A_crt j) * x j =
      Ideal.Quotient.mk (Ideal.span {∏ i, H i}) (∑ j, A_crt j * Quotient.out (x j)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Ideal.Quotient.mk_out]
  rw [hmk, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    poly_prod_dvd_iff_of_pairwise_isCoprime hcop, mem_polyLinearCongSysSet]
  refine forall_congr' fun i ↦ ?_
  have hdiff : H i ∣ ((∑ j, A_crt j * Quotient.out (x j)) - B_crt) -
      ((∑ j, A i j * Quotient.out (x j)) - B i) := by
    have heq : ((∑ j, A_crt j * Quotient.out (x j)) - B_crt) -
        ((∑ j, A i j * Quotient.out (x j)) - B i) =
        (∑ j, (A_crt j - A i j) * Quotient.out (x j)) - (B_crt - B i) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [heq]
    exact dvd_sub (Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hA j i) _) (hB i)
  exact ⟨fun h ↦ by simpa using dvd_add hdiff h, fun h ↦ by simpa using dvd_sub h hdiff⟩

/-! ### 2. Single unrestricted linear congruence fiber cardinality -/

/-- Exact fiber cardinality for `x ↦ mk M A * x` on `F[X] / (M)`: for `M ≠ 0`, `A * x ≡ Y (mod M)`
is solvable iff `gcd A M ∣ Y`, and in that case has `|gcd A M|` solutions modulo `M`. -/
private theorem natCard_single_linear_eq [DecidableEq F] [Finite F] {M A Y : F[X]} (hM : M ≠ 0)
    (hdiv : gcd A M ∣ Y) :
    Nat.card {x : F[X] ⧸ Ideal.span {M} //
        Ideal.Quotient.mk (Ideal.span {M}) A * x = Ideal.Quotient.mk (Ideal.span {M}) Y} =
      Polynomial.polyNorm (gcd A M) := by
  set D : F[X] := gcd A M
  have hD0 : D ≠ 0 := polyGcd_ne_zero_of_right hM
  have hDM : D ∣ M := gcd_dvd_right A M
  have hDA : D ∣ A := gcd_dvd_left A M
  set M' : F[X] := M / D
  have hM'0 : M' ≠ 0 := polyDiv_ne_zero_of_dvd hM hDM
  have hM'M : M' ∣ M := polyDiv_dvd_of_dvd hDM
  have hA'cop : IsCoprime (A / D) M' := polyIsCoprime_div_gcd hD0
  obtain ⟨uA, huA⟩ := PaperLib.Polynomial.isUnit_quotient_span_mk_iff.mpr hA'cop
  let f : (F[X] ⧸ Ideal.span {M}) →+ (F[X] ⧸ Ideal.span {M'}) :=
    (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hM'M)).toAddMonoidHom
  have hf_surj : Function.Surjective f :=
    Ideal.Quotient.factor_surjective (Ideal.span_singleton_le_span_singleton.mpr hM'M)
  set y₀ : F[X] ⧸ Ideal.span {M'} :=
    (uA⁻¹ : (F[X] ⧸ Ideal.span {M'})ˣ) * Ideal.Quotient.mk (Ideal.span {M'}) (Y / D)
  have hcond : ∀ x : F[X] ⧸ Ideal.span {M},
      Ideal.Quotient.mk (Ideal.span {M}) A * x = Ideal.Quotient.mk (Ideal.span {M}) Y ↔
        f x = y₀ := by
    intro x
    set X : F[X] := Quotient.out x
    have hstep1 : Ideal.Quotient.mk (Ideal.span {M}) A * x =
        Ideal.Quotient.mk (Ideal.span {M}) Y ↔ M ∣ A * X - Y := by
      rw [← Ideal.Quotient.mk_out x, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hstep2 : M ∣ A * X - Y ↔ M' ∣ (A / D) * X - Y / D := by
      have hsub : A * X - Y = D * ((A / D) * X - Y / D) := by
        rw [mul_sub, ← mul_assoc, polyMul_div_cancel_of_dvd hDA, polyMul_div_cancel_of_dvd hdiv]
      rw [hsub, ← polyMul_div_cancel_of_dvd hDM]
      exact mul_dvd_mul_iff_left hD0
    have hstep3 : M' ∣ (A / D) * X - Y / D ↔ f x = y₀ := by
      have hfx : f x = Ideal.Quotient.mk (Ideal.span {M'}) X := by
        change Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hM'M) x = _
        rw [← Ideal.Quotient.mk_out x]; rfl
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, ← huA, ← hfx]
      constructor
      · intro h; simp only [y₀]; rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
      · intro h; rw [h]; simp only [y₀]; rw [← mul_assoc, Units.mul_inv, one_mul]
    exact hstep1.trans (hstep2.trans hstep3)
  have hbij1 : Function.Bijective
      (fun x : {x : F[X] ⧸ Ideal.span {M} // f x = y₀} ↦
        (⟨x.1, (hcond x.1).mpr x.2⟩ : {x : F[X] ⧸ Ideal.span {M} //
          Ideal.Quotient.mk (Ideal.span {M}) A * x = Ideal.Quotient.mk (Ideal.span {M}) Y})) :=
    ⟨fun x₁ x₂ h ↦ by cases x₁; cases x₂; simp only [Subtype.mk.injEq] at h ⊢; exact h,
     fun ⟨x, hx⟩ ↦ ⟨⟨x, (hcond x).mp hx⟩, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij1)]
  obtain ⟨x₀, hx₀⟩ := hf_surj y₀
  have hbij2 : Function.Bijective (fun k : f.ker ↦
      (⟨x₀ + k.1, by simp [map_add, hx₀, AddMonoidHom.mem_ker.mp k.2]⟩ :
        {x : F[X] ⧸ Ideal.span {M} // f x = y₀})) :=
    ⟨fun _ _ h ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val h)),
     fun ⟨x, hx⟩ ↦ ⟨⟨x - x₀, by simp [map_sub, hx₀, hx]⟩, Subtype.ext (by simp)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij2)]
  have hcard_mul := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
    Polynomial.natCard_quotient_span_eq_polyNorm hM,
    Polynomial.natCard_quotient_span_eq_polyNorm hM'0] at hcard_mul
  have hnorm_mul : Polynomial.polyNorm M = Polynomial.polyNorm D * Polynomial.polyNorm M' := by
    rw [← Polynomial.polyNorm_mul, polyMul_div_cancel_of_dvd hDM]
  rw [hnorm_mul] at hcard_mul
  exact Nat.eq_of_mul_eq_mul_right (Polynomial.polyNorm_pos_iff.mpr hM'0) hcard_mul

/-- Helper: product of quotients equals quotient of products when `D i ∣ H i`. -/
private theorem poly_prod_div_prod {ι : Type*} (s : Finset ι) (H D : ι → F[X])
    (hH : ∀ i ∈ s, H i ≠ 0) (hD : ∀ i ∈ s, D i ∣ H i) :
    (∏ i ∈ s, H i) / (∏ i ∈ s, D i) = ∏ i ∈ s, (H i / D i) := by
  have hD0 : ∀ i ∈ s, D i ≠ 0 := fun i hi h0 ↦ hH i hi (zero_dvd_iff.mp (h0 ▸ hD i hi))
  apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr hD0)
  rw [polyMul_div_cancel_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ hD), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi ↦ (polyMul_div_cancel_of_dvd (hD i hi)).symm

/-- Helper: from `Associated (gcd X (∏ H_i)) (∏ T_i)` with `T_i ∣ H_i` pairwise coprime,
recover `Associated (gcd X (H_i)) (T_i)` for every `i`. -/
private theorem poly_associated_of_gcd_prod_associated [DecidableEq F] {k : ℕ}
    {H T : Fin k → F[X]} (hH : ∀ i, H i ≠ 0) (hcop : Pairwise (IsCoprime on H))
    (hT : ∀ i, T i ∣ H i) (X : F[X])
    (hprod : Associated (gcd X (∏ i, H i)) (∏ i, T i)) (i : Fin k) :
    Associated (gcd X (H i)) (T i) := by
  have hsplit : Associated (gcd X (∏ r, H r)) (∏ r, gcd X (H r)) :=
    poly_gcd_prod_of_pairwise_isCoprime Finset.univ H (fun _ _ _ _ h ↦ hcop h) X
  have hprod_eq : Associated (∏ r, gcd X (H r)) (∏ r, T r) := hsplit.symm.trans hprod
  have hcop_rem : ∀ j, j ≠ i → IsCoprime (H i) (H j) := fun j hne ↦ hcop hne.symm
  have hcop_T_other : IsCoprime (H i) (∏ r ∈ Finset.univ.erase i, T r) :=
    IsCoprime.prod_right fun r hr ↦
      polyIsCoprime_of_dvd (hcop_rem r (Finset.ne_of_mem_erase hr)) dvd_rfl (hT r)
  have hcop_g_other : IsCoprime (H i) (∏ r ∈ Finset.univ.erase i, gcd X (H r)) :=
    IsCoprime.prod_right fun r hr ↦
      polyIsCoprime_of_dvd (hcop_rem r (Finset.ne_of_mem_erase hr)) dvd_rfl (gcd_dvd_right X (H r))
  have hgi_dvd_Ti : gcd X (H i) ∣ T i := by
    have h1 : gcd X (H i) ∣ ∏ r, T r :=
      dvd_trans (Finset.dvd_prod_of_mem (fun r ↦ gcd X (H r)) (Finset.mem_univ i)) hprod_eq.dvd
    rw [← Finset.mul_prod_erase Finset.univ T (Finset.mem_univ i)] at h1
    exact (polyIsCoprime_of_dvd hcop_T_other (gcd_dvd_right X (H i)) dvd_rfl).dvd_of_dvd_mul_right
      h1
  have hTi_dvd_gi : T i ∣ gcd X (H i) := by
    have h1 : T i ∣ ∏ r, gcd X (H r) :=
      dvd_trans (Finset.dvd_prod_of_mem T (Finset.mem_univ i)) hprod_eq.symm.dvd
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ gcd X (H r)) (Finset.mem_univ i)] at h1
    exact (polyIsCoprime_of_dvd hcop_g_other (hT i) dvd_rfl).dvd_of_dvd_mul_right h1
  have _ := hH i
  exact associated_of_dvd_dvd hgi_dvd_Ti hTi_dvd_gi

/-! ### 3. Theorem 4 (`soln of congs thm ff`): unrestricted polynomial systems -/

/-- Unified solution-count formula for **Theorem 4** (`soln of congs thm ff`):
`|M|^(n - 1) ∏_i |L_i|` if `L_i ∣ B_i` for every `i`, and `0` otherwise. -/
theorem polyLinearCongSysCount_eq_ite [DecidableEq F] [Finite F] {k n : ℕ} (hn : 0 < n)
    (H : Fin k → F[X]) (hH : ∀ i, H i ≠ 0) (hcop : Pairwise (IsCoprime on H))
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X])
    [Decidable (∀ i, gcd (Finset.univ.gcd (A i)) (H i) ∣ B i)] :
    polyLinearCongSysCount H A B =
      if ∀ i, gcd (Finset.univ.gcd (A i)) (H i) ∣ B i then
        Polynomial.polyNorm (∏ i, H i) ^ (n - 1) *
          ∏ i, Polynomial.polyNorm (gcd (Finset.univ.gcd (A i)) (H i))
      else 0 := by
  classical
  set M : F[X] := ∏ i, H i
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hH i
  have _ := PaperLib.Polynomial.finite_quotient_span hM0
  let _ : Fintype (F[X] ⧸ Ideal.span {M}) := Fintype.ofFinite _
  obtain ⟨ψ, hψ⟩ := Polynomial.exists_addChar_complex_ne_one (F := F)
  obtain ⟨B_crt, hB_crt⟩ := exists_poly_crt_of_pairwise_isCoprime H hcop B
  choose A_crt hA_crt using fun j ↦ exists_poly_crt_of_pairwise_isCoprime H hcop (fun i ↦ A i j)
  let D : Fin n → F[X] := fun j ↦ ∏ i, gcd (A i j) (H i)
  have hD_monic : ∀ j, (D j).Monic := fun j ↦
    monic_prod_of_monic _ _ fun i _ ↦ by
      rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right (hH i))
  have hD0 : ∀ j, D j ≠ 0 := fun j ↦ (hD_monic j).ne_zero
  have hD_dvd : ∀ j, D j ∣ M := fun j ↦ Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ gcd_dvd_right _ _
  have hA_gcd : ∀ j, gcd (A_crt j) M = D j := fun j ↦ by
    have h1 := poly_gcd_prod_of_pairwise_isCoprime Finset.univ H (fun _ _ _ _ h ↦ hcop h) (A_crt j)
    have h2 : (∏ i, gcd (A_crt j) (H i)) = D j :=
      Finset.prod_congr rfl fun i _ ↦ polyGcd_eq_of_dvd_sub (hA_crt j i)
    rw [h2] at h1
    exact Polynomial.eq_of_monic_of_associated
      (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hM0))
      (hD_monic j) h1
  let L : Fin k → F[X] := fun i ↦ gcd (Finset.univ.gcd (A i)) (H i)
  have hL_dvd : ∀ i, L i ∣ H i := fun i ↦ gcd_dvd_right _ _
  have hL0 : ∀ i, L i ≠ 0 := fun i ↦ polyGcd_ne_zero_of_right (hH i)
  let Φ : (Fin n → F[X] ⧸ Ideal.span {M}) → (Fin n → F[X] ⧸ Ideal.span {M}) :=
    fun x j ↦ Ideal.Quotient.mk (Ideal.span {M}) (A_crt j) * x j
  have hsys_iff := fun x ↦ mem_polyLinearCongSysSet_iff_sum_crt H hcop A B hA_crt hB_crt x
  have hcard_sum : polyLinearCongSysCount H A B =
      (∏ j : Fin n, Polynomial.polyNorm (D j)) *
        ∑ t ∈ Fintype.piFinset (fun j ↦ monicDivisors (M / D j)),
          polyRestrictedSumSolCount M B_crt (fun j ↦ D j * t j) := by
    rw [polyLinearCongSysCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    let S_y : Finset (Fin n → F[X] ⧸ Ideal.span {M}) :=
      Finset.univ.filter fun y ↦
        ∑ j, y j = Ideal.Quotient.mk (Ideal.span {M}) B_crt ∧ ∀ j, D j ∣ Quotient.out (y j)
    have hmaps : ∀ x ∈ Finset.univ.filter (fun x ↦ x ∈ polyLinearCongSysSet H A B), Φ x ∈ S_y := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsys_iff] at hx
      simp only [S_y, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hx, fun j ↦ ?_⟩
      have h1 : M ∣ Quotient.out (Φ x j) - A_crt j * Quotient.out (x j) := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out,
          map_mul, Ideal.Quotient.mk_out]
      have h2 := dvd_add (dvd_trans (hD_dvd j) h1)
        (dvd_mul_of_dvd_left (hA_gcd j ▸ gcd_dvd_left (A_crt j) M) (Quotient.out (x j)))
      rwa [sub_add_cancel] at h2
    have hfiber : ∀ y ∈ S_y,
        ((Finset.univ.filter (fun x ↦ x ∈ polyLinearCongSysSet H A B)).filter
          (fun x ↦ Φ x = y)).card = ∏ j : Fin n, Polynomial.polyNorm (D j) := by
      intro y hy
      simp only [S_y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hfilt : (Finset.univ.filter (fun x ↦ x ∈ polyLinearCongSysSet H A B)).filter
          (fun x ↦ Φ x = y) =
          Fintype.piFinset fun j ↦ Finset.univ.filter fun u : F[X] ⧸ Ideal.span {M} ↦
            Ideal.Quotient.mk (Ideal.span {M}) (A_crt j) * u = y j := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsys_iff, Fintype.mem_piFinset]
        exact ⟨fun ⟨_, hΦ⟩ j ↦ congrFun hΦ j,
          fun h ↦ ⟨by
            have hΦ : Φ x = y := funext h
            change ∑ j, Φ x j = _; rw [hΦ]; exact hy.1, funext h⟩⟩
      rw [hfilt, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hcard_j := natCard_single_linear_eq (M := M) (A := A_crt j)
        (Y := Quotient.out (y j)) hM0 (hA_gcd j ▸ hy.2 j)
      rw [hA_gcd j, Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard_j
      simpa [Ideal.Quotient.mk_out] using hcard_j
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul, mul_comm]
    congr 1
    have hpart_y : S_y.card =
        ∑ t ∈ Fintype.piFinset (fun j ↦ monicDivisors (M / D j)),
          (S_y.filter (fun y ↦ (fun j ↦ gcd (Quotient.out (y j)) M / D j) = t)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun y hy ↦ ?_
      simp only [S_y, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      have hDj_gcd : D j ∣ gcd (Quotient.out (y j)) M := dvd_gcd (hy.2 j) (hD_dvd j)
      have hgm : (gcd (Quotient.out (y j)) M).Monic := by
        rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hM0)
      refine (mem_monicDivisors_of_ne_zero (polyDiv_ne_zero_of_dvd hM0 (hD_dvd j))).mpr ⟨?_, ?_⟩
      · have hlc : (D j * (gcd (Quotient.out (y j)) M / D j)).leadingCoeff = 1 := by
          rw [polyMul_div_cancel_of_dvd hDj_gcd]; exact hgm.leadingCoeff
        rwa [leadingCoeff_mul, (hD_monic j).leadingCoeff, one_mul] at hlc
      · refine (mul_dvd_mul_iff_left (hD0 j)).mp ?_
        rw [polyMul_div_cancel_of_dvd hDj_gcd, polyMul_div_cancel_of_dvd (hD_dvd j)]
        exact gcd_dvd_right _ _
    rw [hpart_y]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Fintype.mem_piFinset] at ht
    rw [polyRestrictedSumSolCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext y
    simp only [S_y, Finset.mem_filter, Finset.mem_univ, true_and, mem_polyRestrictedSumSolSet]
    constructor
    · rintro ⟨⟨hsum, hD_y⟩, hquot⟩
      refine ⟨hsum, fun j ↦ ?_⟩
      have hDj_gcd : D j ∣ gcd (Quotient.out (y j)) M := dvd_gcd (hD_y j) (hD_dvd j)
      have heq : gcd (Quotient.out (y j)) M = D j * t j := by
        rw [← congrFun hquot j, polyMul_div_cancel_of_dvd hDj_gcd]
      rw [heq]
    · rintro ⟨hsum, hassoc⟩
      have hmon : ∀ j, (D j * t j).Monic := fun j ↦
        (hD_monic j).mul ((mem_monicDivisors_of_ne_zero (polyDiv_ne_zero_of_dvd hM0 (hD_dvd j))).mp
          (ht j)).1
      have hgcd_eq : ∀ j, gcd (Quotient.out (y j)) M = D j * t j := fun j ↦
        Polynomial.eq_of_monic_of_associated
          (by rw [← normalize_gcd]; exact Polynomial.monic_normalize (polyGcd_ne_zero_of_right hM0))
          (hmon j) (hassoc j)
      refine ⟨⟨hsum, fun j ↦ dvd_trans (dvd_mul_right (D j) (t j))
        (hgcd_eq j ▸ gcd_dvd_left _ _)⟩, funext fun j ↦ ?_⟩
      rw [hgcd_eq j]
      exact mul_left_cancel₀ (hD0 j) (polyMul_div_cancel_of_dvd (dvd_mul_right (D j) (t j)))
  have hcond_iff : (∏ i, L i) ∣ -B_crt ↔ ∀ i, L i ∣ B i := by
    have hcop_L : Pairwise (IsCoprime on L) := fun i₁ i₂ hne ↦
      polyIsCoprime_of_dvd (hcop hne) (hL_dvd i₁) (hL_dvd i₂)
    rw [dvd_neg, poly_prod_dvd_iff_of_pairwise_isCoprime hcop_L]
    refine forall_congr' fun i ↦ ?_
    have hmod : L i ∣ B_crt - B i := dvd_trans (hL_dvd i) (hB_crt i)
    exact ⟨fun h ↦ by simpa using dvd_sub h hmod, fun h ↦ by simpa using dvd_add hmod h⟩
  have hC : (polyLinearCongSysCount H A B : ℂ) =
      if ∀ i, L i ∣ B i then
        ((Polynomial.polyNorm M ^ (n - 1) * ∏ i, Polynomial.polyNorm (L i) : ℕ) : ℂ)
      else 0 := by
    rw [hcard_sum]; push_cast
    have hsum_eq :
        ∑ t ∈ Fintype.piFinset (fun j ↦ monicDivisors (M / D j)),
          (polyRestrictedSumSolCount M B_crt (fun j ↦ D j * t j) : ℂ) =
        ∑ u ∈ Fintype.piFinset (fun j ↦ monicDivisors (M / D j)),
          polyTwistedOrbicyclic ψ M (-B_crt) u := by
      refine Finset.sum_nbij (fun t j ↦ normalize ((M / D j) / t j))
        (fun t ht ↦ Fintype.mem_piFinset.mpr fun j ↦
          polyNormalize_div_mem_monicDivisors (polyDiv_ne_zero_of_dvd hM0 (hD_dvd j))
            (Fintype.mem_piFinset.mp ht j))
        (fun t₁ ht₁ t₂ ht₂ heq ↦ funext fun j ↦ by
          simpa [polyNormalize_div_normalize_div (polyDiv_ne_zero_of_dvd hM0 (hD_dvd j))
              (Fintype.mem_piFinset.mp (Finset.mem_coe.mp ht₁) j),
            polyNormalize_div_normalize_div (polyDiv_ne_zero_of_dvd hM0 (hD_dvd j))
              (Fintype.mem_piFinset.mp (Finset.mem_coe.mp ht₂) j)] using
            congrArg (fun E ↦ normalize ((M / D j) / E)) (congrFun heq j))
        (fun u hu ↦ ⟨fun j ↦ normalize ((M / D j) / u j),
          Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j ↦
            polyNormalize_div_mem_monicDivisors (polyDiv_ne_zero_of_dvd hM0 (hD_dvd j))
              (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hu) j)),
          funext fun j ↦ polyNormalize_div_normalize_div (polyDiv_ne_zero_of_dvd hM0 (hD_dvd j))
            (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hu) j)⟩)
        (fun t ht ↦ by
          have htm := fun j ↦ (mem_monicDivisors_of_ne_zero
            (polyDiv_ne_zero_of_dvd hM0 (hD_dvd j))).mp (Fintype.mem_piFinset.mp ht j)
          have hDt0 : ∀ j, D j * t j ≠ 0 := fun j ↦ mul_ne_zero (hD0 j) (htm j).1.ne_zero
          have hDt_dvd : ∀ j, D j * t j ∣ M := fun j ↦ by
            conv_rhs => rw [← polyMul_div_cancel_of_dvd (hD_dvd j)]
            exact mul_dvd_mul_left (D j) (htm j).2
          rw [polyRestrictedSumSolCount_eq_polyTwistedOrbicyclic hM0 hψ B_crt hDt0 hDt_dvd,
            polyTwistedOrbicyclic_def, polyTwistedOrbicyclic_def]
          congr 1; refine finsum_congr fun x ↦ ?_; congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hdiv_eq : M / (D j * t j) = (M / D j) / t j := by
            rw [polyDiv_div_of_dvd (hDt_dvd j) (dvd_mul_right (D j) (t j)) (hDt0 j)]
            congr 1
            exact mul_left_cancel₀ (hD0 j)
              (polyMul_div_cancel_of_dvd (dvd_mul_right (D j) (t j)))
          rw [hdiv_eq]
          exact polyRamanujanSum_associated_right ψ _ (associated_normalize _))
    rw [hsum_eq]
    have hq0 : ∀ j, M / D j ≠ 0 := fun j ↦ polyDiv_ne_zero_of_dvd hM0 (hD_dvd j)
    have hlcm_dvd : Finset.univ.lcm (fun j ↦ M / D j) ∣ M :=
      Finset.lcm_dvd fun j _ ↦ polyDiv_dvd_of_dvd (hD_dvd j)
    rw [sum_monicDivisors_polyTwistedOrbicyclic hM0 hψ (-B_crt) (fun j ↦ M / D j) hq0 hlcm_dvd,
      polyTwistedOrbicyclicSum_def]
    have hlcm_assoc : Associated (Finset.univ.lcm (fun j ↦ M / D j)) (M / ∏ i, L i) :=
      poly_lcm_prod_div_prod_gcd H hH hcop A
    have hprodL_dvd : (∏ i, L i) ∣ M := Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hL_dvd i
    have hprodL0 : ∏ i, L i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hL0 i
    have hMdivL_assoc : Associated (M / Finset.univ.lcm (fun j ↦ M / D j)) (∏ i, L i) := by
      have h1 := polyAssociated_div_of_associated Associated.rfl hlcm_assoc hlcm_dvd
      have h2 : M / (M / ∏ i, L i) = ∏ i, L i :=
        mul_left_cancel₀ (polyDiv_ne_zero_of_dvd hM0 hprodL_dvd) <| by
          rw [polyMul_div_cancel_of_dvd (polyDiv_dvd_of_dvd hprodL_dvd),
            mul_comm, polyMul_div_cancel_of_dvd hprodL_dvd]
      rwa [h2] at h1
    rw [polyIte_congr (hMdivL_assoc.dvd_iff_dvd_left.trans hcond_iff)]
    by_cases hcond : ∀ i, L i ∣ B i
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      have hnum : (∏ j : Fin n, Polynomial.polyNorm (D j) * Polynomial.polyNorm (M / D j)) =
          Polynomial.polyNorm M ^ n := by
        calc ∏ j : Fin n, Polynomial.polyNorm (D j) * Polynomial.polyNorm (M / D j)
            = ∏ _j : Fin n, Polynomial.polyNorm M := Finset.prod_congr rfl fun j _ ↦ by
                rw [← Polynomial.polyNorm_mul, polyMul_div_cancel_of_dvd (hD_dvd j)]
          _ = Polynomial.polyNorm M ^ n := by simp
      have hnorm_lcm : Polynomial.polyNorm (Finset.univ.lcm (fun j ↦ M / D j)) =
          Polynomial.polyNorm (M / ∏ i, L i) := Polynomial.polyNorm_associated hlcm_assoc
      have hnorm_M : Polynomial.polyNorm M =
          Polynomial.polyNorm (∏ i, L i) * Polynomial.polyNorm (M / ∏ i, L i) := by
        rw [← Polynomial.polyNorm_mul, polyMul_div_cancel_of_dvd hprodL_dvd]
      have hnorm_prodL : Polynomial.polyNorm (∏ i, L i) = ∏ i, Polynomial.polyNorm (L i) := by
        suffices ∀ s : Finset (Fin k),
            Polynomial.polyNorm (∏ i ∈ s, L i) = ∏ i ∈ s, Polynomial.polyNorm (L i) from
          this Finset.univ
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.polyNorm_mul, ih]
      have hLnorm_ne : (Polynomial.polyNorm (Finset.univ.lcm (fun j ↦ M / D j)) : ℂ) ≠ 0 := by
        rw [hnorm_lcm]
        exact_mod_cast (Polynomial.polyNorm_pos_iff.mpr (polyDiv_ne_zero_of_dvd hM0 hprodL_dvd)).ne'
      have hmul_eq : Polynomial.polyNorm (Finset.univ.lcm (fun j ↦ M / D j)) *
          (Polynomial.polyNorm M ^ (n - 1) * ∏ i, Polynomial.polyNorm (L i)) =
          Polynomial.polyNorm M ^ n := by
        rw [hnorm_lcm, ← hnorm_prodL]
        calc Polynomial.polyNorm (M / ∏ i, L i) *
              (Polynomial.polyNorm M ^ (n - 1) * Polynomial.polyNorm (∏ i, L i))
            = (Polynomial.polyNorm (∏ i, L i) * Polynomial.polyNorm (M / ∏ i, L i)) *
              Polynomial.polyNorm M ^ (n - 1) := by ring
          _ = Polynomial.polyNorm M * Polynomial.polyNorm M ^ (n - 1) := by rw [← hnorm_M]
          _ = Polynomial.polyNorm M ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [← mul_div_assoc, ← Finset.prod_mul_distrib]
      have hprodC : (∏ j : Fin n, (Polynomial.polyNorm (D j) : ℂ) *
          (Polynomial.polyNorm (M / D j) : ℂ)) = (Polynomial.polyNorm M ^ n : ℂ) := by
        exact_mod_cast hnum
      rw [hprodC]
      refine (div_eq_iff hLnorm_ne).mpr ?_
      exact_mod_cast (mul_comm _ _).trans hmul_eq |>.symm
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
  apply Nat.cast_injective (R := ℂ)
  rw [hC]
  split_ifs <;> simp [M, L]

/-- **Theorem 4** (`soln of congs thm ff`, solvability modulo `∏ H_i`): the solution set is
nonempty if and only if `gcd(A_{i1}, …, A_{in}, H_i) ∣ B_i` for every `i`. -/
theorem polyLinearCongSys_nonempty_iff [DecidableEq F] [Finite F] {k n : ℕ} (hn : 0 < n)
    (H : Fin k → F[X]) (hH : ∀ i, H i ≠ 0) (hcop : Pairwise (IsCoprime on H))
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) :
    (polyLinearCongSysSet H A B).Nonempty ↔
      ∀ i, gcd (Finset.univ.gcd (A i)) (H i) ∣ B i := by
  classical
  have hM0 : ∏ i, H i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hH i
  have _ := PaperLib.Polynomial.finite_quotient_span hM0
  have hfin : Finite (polyLinearCongSysSet H A B) := Subtype.finite
  rw [← Set.nonempty_coe_sort, ← Nat.card_pos_iff.trans (and_iff_left hfin),
    ← polyLinearCongSysCount_def, polyLinearCongSysCount_eq_ite hn H hH hcop A B]
  have hpos : 0 < Polynomial.polyNorm (∏ i, H i) ^ (n - 1) *
      ∏ i, Polynomial.polyNorm (gcd (Finset.univ.gcd (A i)) (H i)) :=
    Nat.mul_pos (pow_pos (Polynomial.polyNorm_pos_iff.mpr hM0) _)
      (Finset.prod_pos fun i _ ↦ Polynomial.polyNorm_pos_iff.mpr (polyGcd_ne_zero_of_right (hH i)))
  split_ifs with h <;> simp [h, hpos]

/-- **Theorem 4** (`soln of congs thm ff`, solvability in `F[X]^n`): the system has a solution
`(X_1, …, X_n) ∈ F[X]^n` if and only if `gcd(A_{i1}, …, A_{in}, H_i) ∣ B_i` for every `i`. -/
theorem exists_poly_linearCongSys_iff [DecidableEq F] [Finite F] {k n : ℕ} (hn : 0 < n)
    (H : Fin k → F[X]) (hH : ∀ i, H i ≠ 0) (hcop : Pairwise (IsCoprime on H))
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) :
    (∃ X : Fin n → F[X], ∀ i, H i ∣ (∑ j, A i j * X j) - B i) ↔
      ∀ i, gcd (Finset.univ.gcd (A i)) (H i) ∣ B i := by
  rw [exists_poly_sol_iff_polyLinearCongSysSet_nonempty,
    polyLinearCongSys_nonempty_iff hn H hH hcop]

/-- **Theorem 4** (`soln of congs thm ff`, exact count): when solvable, the number of solutions
modulo `∏ H_i` is `|∏ H_i|^(n - 1) ∏_i |gcd(A_{i1}, …, A_{in}, H_i)|`. -/
theorem polyLinearCongSysCount_eq [DecidableEq F] [Finite F] {k n : ℕ} (hn : 0 < n)
    (H : Fin k → F[X]) (hH : ∀ i, H i ≠ 0) (hcop : Pairwise (IsCoprime on H))
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X])
    (hB : ∀ i, gcd (Finset.univ.gcd (A i)) (H i) ∣ B i) :
    polyLinearCongSysCount H A B =
      Polynomial.polyNorm (∏ i, H i) ^ (n - 1) *
        ∏ i, Polynomial.polyNorm (gcd (Finset.univ.gcd (A i)) (H i)) := by
  classical
  rw [polyLinearCongSysCount_eq_ite hn H hH hcop A B, ite_eq_left hB]

/-! ### 4. Theorem 7 (`res lin cong ff`): restricted polynomial systems -/

/-- **Theorem 7** (`res lin cong ff`): exact Ramanujan-sum formula for the number of solutions
modulo `H = ∏ H_i` to the system `∑_j A_{ij} X_j ≡ B_i (mod H_i)` with gcd restrictions
`(X_j, H_i) = T_{ij}` (`T_{ij} ∣ H_i` nonzero). -/
theorem polyRestrictedLinearCongSysCount_eq [DecidableEq F] [Finite F] {k n : ℕ}
    (H : Fin k → F[X]) (hH : ∀ i, H i ≠ 0) (hcop : Pairwise (IsCoprime on H))
    (A : Fin k → Fin n → F[X]) (B : Fin k → F[X]) {T : Fin k → Fin n → F[X]}
    (hT0 : ∀ i j, T i j ≠ 0) (hT : ∀ i j, T i j ∣ H i)
    {B_crt : F[X]} (hB : ∀ i, H i ∣ B_crt - B i) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    (polyRestrictedLinearCongSysCount H A B T : ℂ) =
      (Polynomial.polyNorm (∏ i, H i) : ℂ)⁻¹ *
        (∏ j : Fin n,
          (Polynomial.polyTotient ((∏ i, H i) / ∏ i, T i j) : ℂ) /
            (Polynomial.polyTotient ((∏ i, H i) /
              ((∏ i, T i j) * ∏ i, gcd (A i j) (H i / T i j))) : ℂ)) *
        ∑ D ∈ monicDivisors (∏ i, H i),
          polyRamanujanSum ψ B_crt D *
            ∏ l : Fin n, polyRamanujanSum ψ ((∏ i, H i) / D)
              ((∏ i, H i) / ((∏ i, T i l) * ∏ i, gcd (A i l) (H i / T i l))) := by
  classical
  set M : F[X] := ∏ i, H i
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hH i
  have _ := PaperLib.Polynomial.finite_quotient_span hM0
  let _ : Fintype (F[X] ⧸ Ideal.span {M}) := Fintype.ofFinite _
  let Tj : Fin n → F[X] := fun j ↦ ∏ i, T i j
  let d : Fin k → Fin n → F[X] := fun i j ↦ gcd (A i j) (H i / T i j)
  let Dj : Fin n → F[X] := fun j ↦ ∏ i, d i j
  have hTj0 : ∀ j, Tj j ≠ 0 := fun j ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hT0 i j
  have hTj_dvd : ∀ j, Tj j ∣ M := fun j ↦ Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hT i j
  have hTd_dvd : ∀ i j, T i j * d i j ∣ H i := fun i j ↦ by
    conv_rhs => rw [← polyMul_div_cancel_of_dvd (hT i j)]
    exact mul_dvd_mul_left (T i j) (gcd_dvd_right _ _)
  have hTD_dvd : ∀ j, Tj j * Dj j ∣ M := fun j ↦ by
    change (∏ i, T i j) * (∏ i, d i j) ∣ ∏ i, H i
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hTd_dvd i j
  have hDj_monic : ∀ j, (Dj j).Monic := fun j ↦
    monic_prod_of_monic _ _ fun i _ ↦ by
      dsimp only [d]; rw [← normalize_gcd]
      exact Polynomial.monic_normalize
        (polyGcd_ne_zero_of_right (polyDiv_ne_zero_of_dvd (hH i) (hT i j)))
  have hDj0 : ∀ j, Dj j ≠ 0 := fun j ↦ (hDj_monic j).ne_zero
  have hTD0 : ∀ j, Tj j * Dj j ≠ 0 := fun j ↦ mul_ne_zero (hTj0 j) (hDj0 j)
  choose A_crt hA_crt using fun j ↦ exists_poly_crt_of_pairwise_isCoprime H hcop (fun i ↦ A i j)
  have hA_gcd : ∀ j, gcd (A_crt j) (M / Tj j) = Dj j := fun j ↦ by
    have hquot : M / Tj j = ∏ i, (H i / T i j) :=
      poly_prod_div_prod Finset.univ H (fun i ↦ T i j) (fun i _ ↦ hH i) (fun i _ ↦ hT i j)
    have hcop_q : Pairwise (IsCoprime on fun i ↦ H i / T i j) := fun i₁ i₂ hne ↦
      polyIsCoprime_of_dvd (hcop hne)
        (polyDiv_dvd_of_dvd (hT i₁ j)) (polyDiv_dvd_of_dvd (hT i₂ j))
    have h1 := poly_gcd_prod_of_pairwise_isCoprime Finset.univ (fun i ↦ H i / T i j)
      (fun _ _ _ _ h ↦ hcop_q h) (A_crt j)
    rw [← hquot] at h1
    have h2 : (∏ i, gcd (A_crt j) (H i / T i j)) = Dj j :=
      Finset.prod_congr rfl fun i _ ↦
        polyGcd_eq_of_dvd_sub (dvd_trans (polyDiv_dvd_of_dvd (hT i j)) (hA_crt j i))
    rw [h2] at h1
    exact Polynomial.eq_of_monic_of_associated
      (by rw [← normalize_gcd]
          exact Polynomial.monic_normalize
            (polyGcd_ne_zero_of_right (polyDiv_ne_zero_of_dvd hM0 (hTj_dvd j))))
      (hDj_monic j) h1
  let Φ : (Fin n → F[X] ⧸ Ideal.span {M}) → (Fin n → F[X] ⧸ Ideal.span {M}) :=
    fun x j ↦ Ideal.Quotient.mk (Ideal.span {M}) (A_crt j) * x j
  have hsys_iff := fun x ↦ mem_polyLinearCongSysSet_iff_sum_crt H hcop A B hA_crt hB x
  have hgcd_x_iff : ∀ (x : Fin n → F[X] ⧸ Ideal.span {M}) (j : Fin n),
      (∀ i, Associated (gcd (Quotient.out (x j)) (H i)) (T i j)) ↔
        Associated (gcd (Quotient.out (x j)) M) (Tj j) := by
    intro x j
    constructor
    · intro hx
      have h1 := poly_gcd_prod_of_pairwise_isCoprime Finset.univ H (fun _ _ _ _ h ↦ hcop h)
        (Quotient.out (x j))
      refine h1.trans ?_
      suffices ∀ s : Finset (Fin k),
          Associated (∏ i ∈ s, gcd (Quotient.out (x j)) (H i)) (∏ i ∈ s, T i j) from
        this Finset.univ
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact (hx a).mul_mul ih
    · intro hx i
      exact poly_associated_of_gcd_prod_associated hH hcop (fun r ↦ hT r j) (Quotient.out (x j))
        hx i
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x ↦ x ∈ polyRestrictedLinearCongSysSet H A B T),
      Φ x ∈ Finset.univ.filter (fun y ↦ y ∈ polyRestrictedSumSolSet M B_crt
        (fun j ↦ Tj j * Dj j)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_polyRestrictedLinearCongSysSet,
      hsys_iff, mem_polyRestrictedSumSolSet] at hx ⊢
    refine ⟨hx.1, fun j ↦ ?_⟩
    have hsplit := poly_gcd_prod_of_pairwise_isCoprime Finset.univ H (fun _ _ _ _ h ↦ hcop h)
      (Quotient.out (Φ x j))
    refine hsplit.trans ?_
    change Associated (∏ i, gcd (Quotient.out (Φ x j)) (H i)) ((∏ i, T i j) * (∏ i, d i j))
    rw [← Finset.prod_mul_distrib]
    suffices ∀ s : Finset (Fin k),
        Associated (∏ i ∈ s, gcd (Quotient.out (Φ x j)) (H i))
          (∏ i ∈ s, (T i j * d i j)) from this Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      refine Associated.mul_mul ?_ ih
      have hmod_Φ : H i ∣ Quotient.out (Φ x j) - A i j * Quotient.out (x j) := by
        have h1 : M ∣ Quotient.out (Φ x j) - A_crt j * Quotient.out (x j) := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out,
            map_mul, Ideal.Quotient.mk_out]
        have h2 := dvd_add (dvd_trans (Finset.dvd_prod_of_mem H (Finset.mem_univ i)) h1)
          (dvd_mul_of_dvd_left (hA_crt j i) (Quotient.out (x j)))
        simpa [sub_mul] using h2
      rw [polyGcd_eq_of_dvd_sub hmod_Φ]
      have hxi : Associated (gcd (Quotient.out (x j)) (H i)) (T i j) := hx.2 i j
      have hTx : T i j ∣ Quotient.out (x j) := hxi.dvd_iff_dvd_left.mp (gcd_dvd_left _ _)
      set U : F[X] := Quotient.out (x j) / T i j
      have hUcop : IsCoprime U (H i / T i j) := by
        have h1 := polyIsCoprime_div_gcd (X := Quotient.out (x j)) (Y := H i)
          (polyGcd_ne_zero_of_right (hH i))
        have hX_a := polyAssociated_div_of_associated Associated.rfl hxi (gcd_dvd_left _ _)
        have hH_a := polyAssociated_div_of_associated Associated.rfl hxi (gcd_dvd_right _ _)
        exact polyIsCoprime_of_dvd h1 hX_a.symm.dvd hH_a.symm.dvd
      have hmul_eq : A i j * Quotient.out (x j) = T i j * (A i j * U) := by
        rw [← mul_assoc, mul_comm (T i j) (A i j), mul_assoc, polyMul_div_cancel_of_dvd hTx]
      have hHi_eq : H i = T i j * (H i / T i j) := (polyMul_div_cancel_of_dvd (hT i j)).symm
      rw [hmul_eq]; conv_lhs => rw [hHi_eq]
      refine (gcd_mul_left' (T i j) (A i j * U) (H i / T i j)).trans ?_
      have hgcd_U : gcd (A i j * U) (H i / T i j) = d i j := by
        have hnorm := polyNormalize_eq_of_associated (associated_of_dvd_dvd
          (dvd_gcd ((polyIsCoprime_of_dvd hUcop.symm (gcd_dvd_right (A i j * U) (H i / T i j))
            dvd_rfl).dvd_of_dvd_mul_right (gcd_dvd_left _ _)) (gcd_dvd_right _ _))
          (dvd_gcd (dvd_mul_of_dvd_left (gcd_dvd_left _ _) U) (gcd_dvd_right _ _)))
        rwa [normalize_gcd, normalize_gcd] at hnorm
      rw [hgcd_U]
      exact Associated.rfl
  have hfiber : ∀ y ∈ Finset.univ.filter
      (fun y ↦ y ∈ polyRestrictedSumSolSet M B_crt (fun j ↦ Tj j * Dj j)),
      ((Finset.univ.filter (fun x ↦ x ∈ polyRestrictedLinearCongSysSet H A B T)).filter
        (fun x ↦ Φ x = y)).card =
      ∏ j : Fin n,
        Polynomial.polyTotient (M / Tj j) / Polynomial.polyTotient (M / (Tj j * Dj j)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_polyRestrictedSumSolSet] at hy
    have hfilt : (Finset.univ.filter (fun x ↦ x ∈ polyRestrictedLinearCongSysSet H A B T)).filter
        (fun x ↦ Φ x = y) =
        Fintype.piFinset fun j ↦ Finset.univ.filter fun u : F[X] ⧸ Ideal.span {M} ↦
          u ∈ polySingleCongResSet M (A_crt j) (Quotient.out (y j)) (Tj j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_polyRestrictedLinearCongSysSet,
        hsys_iff, Fintype.mem_piFinset, mem_polySingleCongResSet]
      constructor
      · rintro ⟨⟨_, hgcd⟩, hΦ⟩ j
        refine ⟨?_, (hgcd_x_iff x j).mp (fun i ↦ hgcd i j)⟩
        simpa [Φ, Ideal.Quotient.mk_out] using congrFun hΦ j
      · intro h
        have hΦ : Φ x = y := funext fun j ↦ by
          simpa [Φ, Ideal.Quotient.mk_out] using (h j).1
        have hsum : ∑ j, Ideal.Quotient.mk (Ideal.span {M}) (A_crt j) * x j =
            Ideal.Quotient.mk (Ideal.span {M}) B_crt := by
          change ∑ j, Φ x j = _; rw [hΦ]; exact hy.1
        exact ⟨⟨hsum, fun i j ↦ (hgcd_x_iff x j).mpr (h j).2 i⟩, hΦ⟩
    rw [hfilt, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcard_j : (Finset.univ.filter fun u : F[X] ⧸ Ideal.span {M} ↦
        u ∈ polySingleCongResSet M (A_crt j) (Quotient.out (y j)) (Tj j)).card =
        polySingleCongResCount M (A_crt j) (Quotient.out (y j)) (Tj j) := by
      rw [polySingleCongResCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_j]
    have hyj : Associated (gcd (Quotient.out (y j)) M) (Tj j * Dj j) := hy.2 j
    have hTy_dvd : Tj j ∣ gcd (Quotient.out (y j)) M :=
      hyj.symm.dvd_iff_dvd_right.mp (dvd_mul_right (Tj j) (Dj j))
    have hTy_gcd : gcd (A_crt j) (M / Tj j) = gcd (Quotient.out (y j) / Tj j) (M / Tj j) := by
      rw [hA_gcd j]
      have hT_y : Tj j ∣ Quotient.out (y j) := dvd_trans hTy_dvd (gcd_dvd_left _ _)
      have hmul_g := gcd_mul_left' (Tj j) (Quotient.out (y j) / Tj j) (M / Tj j)
      rw [polyMul_div_cancel_of_dvd hT_y, polyMul_div_cancel_of_dvd (hTj_dvd j)] at hmul_g
      have hD_a := polyAssociated_mul_left_cancel (hTj0 j) (hyj.symm.trans hmul_g)
      exact Polynomial.eq_of_monic_of_associated (hDj_monic j)
        (by rw [← normalize_gcd]
            exact Polynomial.monic_normalize
              (polyGcd_ne_zero_of_right (polyDiv_ne_zero_of_dvd hM0 (hTj_dvd j))))
        hD_a
    rw [polySingleCongResCount_eq hM0 (hTj0 j) hTy_dvd hTy_gcd, hA_gcd j, mul_comm (Dj j) (Tj j)]
  have hcard_eq : polyRestrictedLinearCongSysCount H A B T =
      (∏ j : Fin n,
        Polynomial.polyTotient (M / Tj j) / Polynomial.polyTotient (M / (Tj j * Dj j))) *
        polyRestrictedSumSolCount M B_crt (fun j ↦ Tj j * Dj j) := by
    rw [polyRestrictedLinearCongSysCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul, mul_comm, polyRestrictedSumSolCount_def, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hcard_eq, Nat.cast_mul, Nat.cast_prod]
  have hprod_tot :
      (∏ j : Fin n,
        ((Polynomial.polyTotient (M / Tj j) / Polynomial.polyTotient (M / (Tj j * Dj j)) : ℕ) :
          ℂ)) =
        ∏ j : Fin n,
          (Polynomial.polyTotient (M / Tj j) : ℂ) /
            (Polynomial.polyTotient (M / (Tj j * Dj j)) : ℂ) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdiv_dvd : M / (Tj j * Dj j) ∣ M / Tj j := by
      refine (mul_dvd_mul_iff_left (hTj0 j)).mp ?_
      rw [polyMul_div_cancel_of_dvd (hTj_dvd j)]
      exact dvd_trans (dvd_mul_right _ (Dj j))
        (by rw [mul_right_comm, polyMul_div_cancel_of_dvd (hTD_dvd j)])
    have hq_ne0 : M / (Tj j * Dj j) ≠ 0 := polyDiv_ne_zero_of_dvd hM0 (hTD_dvd j)
    exact Nat.cast_div
      (polyTotient_dvd_of_dvd (polyDiv_ne_zero_of_dvd hM0 (hTj_dvd j)) hdiv_dvd)
      (Nat.cast_ne_zero.mpr (PaperLib.Polynomial.polyTotient_pos hq_ne0).ne')
  rw [hprod_tot, polyRestrictedSumSolCount_eq_divisor_sum hM0 hψ B_crt hTD0 hTD_dvd]
  dsimp only [M, Tj, Dj, d]
  ring

end Papers.arxiv_2403_01914
