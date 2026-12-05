module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2406_07569.FirstWeylSubalgebras
public import Papers.arxiv_2406_07569.GeneralizedWeyl

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Subalgebras $R_1$ and $R_2$ of the First Weyl Algebra

This module formalizes under standard Lean axioms the strict subalgebra inclusions
$K[x] \subsetneq R_0 \subsetneq R_1 \subsetneq R_2 \subsetneq A_1$ together with Parts 3 and 4 of
Proposition 2.4 (`\label{A25Dec19}`) of Bavula (arXiv:2406.07569v1) inside the first Weyl algebra
$A_1 = K\langle x, \partial \rangle$:

- **Strict chain**: `polyXSubalgebra_lt_R0`, `R0_lt_R1`, `R1_lt_R2`, `R2_lt_top`.
- **Part 3 ($R_1$)**: GWA isomorphism $K[h][x, y; \sigma, h(h + 1)] \simeq_K R_1$
  (`R1GWA1AlgEquiv`), graded membership `mem_R1_iff`, augmentation `augR1`, unique proper nonzero
  ideal $\mathfrak{m}_1 = (y, h, x) = \ker(\varepsilon_1)$ (`idealM1_eq_ker_augR1`,
  `isCompl_base_idealM1`, `quotientM1RingEquiv`, `idealM1_isMaximal`, `idealM1_sq_eq_self`,
  `eq_idealM1_of_ne_bot_of_ne_top`), and $\mathrm{Spec}(R_1) = \{ 0, \mathfrak{m}_1 \}$
  (`isPrime_R1_iff`, `primeSpectrum_R1`).
- **Part 4 ($R_2$)**: graded decomposition $R_2 = \bigoplus_{i \ge 1} K[h] h \partial^i \oplus R_0$
  (`h_mul_d_pow_mem_R2`, `mem_R2_iff`), maximality of $R_2$ in $A_1$ (`R2_isMaximal_subalgebra`),
  unique proper nonzero ideal $\mathfrak{m}_2 = (h) = \ker(\varepsilon_2)$ (`idealM2_eq_ker_augR2`,
  `mem_idealM2_iff`, `isCompl_base_idealM2`, `quotientM2RingEquiv`, `idealM2_isMaximal`,
  `idealM2_sq_eq_self`, `eq_idealM2_of_ne_bot_of_ne_top`), and
  $\mathrm{Spec}(R_2) = \{ 0, \mathfrak{m}_2 \}$ (`isPrime_R2_iff`, `primeSpectrum_R2`).

## Source correspondence

- `main.tex` Proposition 2.4 (`\label{A25Dec19}`, lines 1480–1528),
  Parts 3 and 4.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_07569

namespace FirstWeylSubalgebras

/-! ### 1. Auxiliary algebraic identities in $A_1$ and $K[h]$ -/

private theorem h_eq_x_mul_d (K : Type*) [CommRing K] : h K = x K * d K := rfl

private theorem vBasis_neg_nat (K : Type*) [CommRing K] (k : ℕ) :
    vBasis K (-((k + 1 : ℕ) : ℤ)) = d K ^ (k + 1) := by simpa using vBasis_neg_succ K k

private theorem h_mul_x_sub (K : Type*) [CommRing K] : h K * x K - x K * h K = x K := by
  have h1 : h K * x K = x K * (h K + 1) := by
    calc h K * x K = x K * (d K * x K) := by rw [h_eq_x_mul_d, mul_assoc]
      _ = x K * (h K + 1) := by rw [d_mul_x]
  rw [h1, mul_add, mul_one, add_sub_cancel_left]

private theorem d_mul_h (K : Type*) [CommRing K] : d K * h K = h K * d K + d K := by
  have h0 := d_mul_aeval_h K Polynomial.X
  rw [Polynomial.aeval_X, polyShiftSubOne_symm_X, map_add, map_one, Polynomial.aeval_X,
    add_mul, one_mul] at h0
  exact h0

private theorem aeval_h_comm (K : Type*) [CommRing K] (p q : Polynomial K) :
    Polynomial.aeval (h K) p * Polynomial.aeval (h K) q =
      Polynomial.aeval (h K) q * Polynomial.aeval (h K) p := by
  rw [← map_mul, mul_comm, map_mul]

private theorem x_pow_mul_aeval_h (K : Type*) [CommRing K] (k : ℕ) (p : Polynomial K) :
    x K ^ k * Polynomial.aeval (h K) p =
      Polynomial.aeval (h K) (((polyShiftSubOne K) ^ k) p) * x K ^ k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, x_mul_aeval_h, ← mul_assoc, ih, ← mul_assoc]; rfl

private theorem d_pow_mul_aeval_h (K : Type*) [CommRing K] (k : ℕ) (p : Polynomial K) :
    d K ^ k * Polynomial.aeval (h K) p =
      Polynomial.aeval (h K) (((polyShiftSubOne K).symm ^ k) p) * d K ^ k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, d_mul_aeval_h, ← mul_assoc, ih, ← mul_assoc]; rfl

private theorem algEquiv_eq_comp {K : Type*} [CommRing K] (τ : Polynomial K ≃ₐ[K] Polynomial K)
    (p : Polynomial K) : τ p = p.comp (τ Polynomial.X) := by
  induction p using Polynomial.induction_on with
  | C k =>
    rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_eq, Polynomial.C_comp]
  | add _ _ hp hq => simp [map_add, Polynomial.add_comp, hp, hq]
  | monomial m c ih =>
    have hstep : Polynomial.C c * Polynomial.X ^ (m + 1) =
        (Polynomial.C c * Polynomial.X ^ m) * Polynomial.X := by rw [pow_succ, ← mul_assoc]
    rw [hstep, map_mul, Polynomial.mul_comp, ih, Polynomial.X_comp]

private theorem polyShiftSubOne_symm_pow_X (K : Type*) [CommRing K] (k : ℕ) :
    ((polyShiftSubOne K).symm ^ k) Polynomial.X = Polynomial.X + (k : Polynomial K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, polyShiftSubOne_symm_X, map_natCast,
      Nat.cast_succ]; ring

private theorem risingProd_monic (K : Type*) [CommRing K] (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X + (j : Polynomial K))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ by
    simpa [Polynomial.C_eq_natCast] using Polynomial.monic_X_add_C (j : K)

private theorem fallingProd_monic (K : Type*) [CommRing K] (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X - (j : Polynomial K))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ by
    simpa [Polynomial.C_eq_natCast] using Polynomial.monic_X_sub_C (j : K)

private theorem risingSuccProd_monic (K : Type*) [CommRing K] (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X + ((j + 1 : ℕ) : Polynomial K))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ by
    simpa [Polynomial.C_eq_natCast] using Polynomial.monic_X_add_C ((j + 1 : ℕ) : K)

private theorem X_dvd_fallingProd_of_pos (K : Type*) [CommRing K] {k : ℕ} (hk : 1 ≤ k) :
    Polynomial.X ∣ ∏ j ∈ Finset.range k, (Polynomial.X - (j : Polynomial K)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero]; exact dvd_mul_left _ _

private theorem hd_pow_eq (K : Type*) [CommRing K] (k : ℕ) :
    (h K * d K) ^ k =
      Polynomial.aeval (h K) (∏ j ∈ Finset.range k, (Polynomial.X + (j : Polynomial K))) *
        d K ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdh : d K ^ k * h K = Polynomial.aeval (h K) (Polynomial.X + (k : Polynomial K)) *
        d K ^ k := by
      have h0 := d_pow_mul_aeval_h K k Polynomial.X
      rw [Polynomial.aeval_X, polyShiftSubOne_symm_pow_X] at h0; exact h0
    calc (h K * d K) ^ (k + 1)
        = (Polynomial.aeval (h K) (∏ j ∈ Finset.range k, (Polynomial.X + (j : Polynomial K))) *
            d K ^ k) * (h K * d K) := by rw [pow_succ, ih]
      _ = Polynomial.aeval (h K) (∏ j ∈ Finset.range k, (Polynomial.X + (j : Polynomial K))) *
            (d K ^ k * h K) * d K := by simp only [mul_assoc]
      _ = Polynomial.aeval (h K) (∏ j ∈ Finset.range k, (Polynomial.X + (j : Polynomial K))) *
            Polynomial.aeval (h K) (Polynomial.X + (k : Polynomial K)) * (d K ^ k * d K) := by
          rw [hdh]; simp only [mul_assoc]
      _ = Polynomial.aeval (h K) (∏ j ∈ Finset.range (k + 1), (Polynomial.X + (j : Polynomial K))) *
            d K ^ (k + 1) := by rw [← map_mul, ← pow_succ, Finset.prod_range_succ]

private theorem d_pow_mul_x_pow_eq (K : Type*) [CommRing K] (k : ℕ) :
    d K ^ k * x K ^ k =
      Polynomial.aeval (h K)
        (∏ j ∈ Finset.range k, (Polynomial.X + ((j + 1 : ℕ) : Polynomial K))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : d K ^ (k + 1) * x K ^ (k + 1) = d K * (d K ^ k * x K ^ k) * x K := by
      rw [pow_succ', pow_succ]; simp only [mul_assoc]
    have hshift : (polyShiftSubOne K).symm
        (∏ j ∈ Finset.range k, (Polynomial.X + ((j + 1 : ℕ) : Polynomial K))) *
          (Polynomial.X + 1) =
        ∏ j ∈ Finset.range (k + 1), (Polynomial.X + ((j + 1 : ℕ) : Polynomial K)) := by
      rw [map_prod, Finset.prod_range_succ' (f := fun j : ℕ ↦
        (Polynomial.X + ((j + 1 : ℕ) : Polynomial K))), Nat.zero_add, Nat.cast_one]
      refine congrArg (· * ((Polynomial.X : Polynomial K) + 1)) (Finset.prod_congr rfl fun j _ ↦ ?_)
      rw [map_add, polyShiftSubOne_symm_X, map_natCast]; push_cast; ring
    rw [hstep, ih, d_mul_aeval_h, mul_assoc, d_mul_x, ← hshift, map_mul, map_add, map_one,
      Polynomial.aeval_X]

private theorem x_pow_mul_d_pow_eq (K : Type*) [CommRing K] (k : ℕ) :
    x K ^ k * d K ^ k =
      Polynomial.aeval (h K) (∏ j ∈ Finset.range k, (Polynomial.X - (j : Polynomial K))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : x K ^ (k + 1) * d K ^ (k + 1) = x K * (x K ^ k * d K ^ k) * d K := by
      rw [pow_succ', pow_succ]; simp only [mul_assoc]
    have hshift : polyShiftSubOne K
        (∏ j ∈ Finset.range k, (Polynomial.X - (j : Polynomial K))) * Polynomial.X =
        ∏ j ∈ Finset.range (k + 1), (Polynomial.X - (j : Polynomial K)) := by
      rw [map_prod, Finset.prod_range_succ' (f := fun j : ℕ ↦
        (Polynomial.X - (j : Polynomial K))), Nat.cast_zero, sub_zero]
      refine congrArg (· * (Polynomial.X : Polynomial K)) (Finset.prod_congr rfl fun j _ ↦ ?_)
      rw [map_sub, polyShiftSubOne_X, map_natCast]; push_cast; ring
    rw [hstep, ih, x_mul_aeval_h, mul_assoc, ← hshift, map_mul, Polynomial.aeval_X]; rfl

private theorem exists_coeff_ne_zero (K : Type*) [CommRing K] {w : A1 K} (hw : w ≠ 0) :
    ∃ m : ℤ, coeff K m w ≠ 0 := by
  by_contra! hall; apply hw; rw [← sum_coeff_mul_vBasis K w]
  exact Finset.sum_eq_zero fun m _ ↦ by simp [hall m]

private theorem vBasis_zero_eq_one (K : Type*) [CommRing K] : vBasis K 0 = 1 := by
  simpa using vBasis_ofNat K 0

private theorem coeff_zero_eq (K : Type*) [CommRing K] (m : ℤ) : coeff K m (0 : A1 K) = 0 := by
  rw [coeff_def, map_zero]; rfl

private theorem exists_mem_ne_zero {R : Type*} [Ring R] {I : TwoSidedIdeal R} (hI : I ≠ ⊥) :
    ∃ u : R, u ∈ I ∧ u ≠ 0 := by
  by_contra! hall; exact hI (le_antisymm (fun u hu ↦ by simp [hall u hu]) bot_le)

private def idealSubmodule {K : Type*} [CommRing K] {S : Subalgebra K (A1 K)}
    (I : TwoSidedIdeal S) : Submodule K (A1 K) where
  carrier := {w | ∃ hw : w ∈ S, (⟨w, hw⟩ : S) ∈ I}
  add_mem' := fun ⟨ha, haI⟩ ⟨hb, hbI⟩ ↦ ⟨S.add_mem ha hb, I.add_mem haI hbI⟩
  zero_mem' := ⟨S.zero_mem, I.zero_mem⟩
  smul_mem' := fun c u ⟨ha, haI⟩ ↦ ⟨S.smul_mem ha c, by
    have hsm : algebraMap K S c * ⟨u, ha⟩ ∈ I := I.mul_mem_left _ _ haI
    rwa [← Algebra.smul_def] at hsm⟩

private theorem idealSubmodule_ad_h {K : Type*} [CommRing K] {S : Subalgebra K (A1 K)}
    (hh : h K ∈ S) (I : TwoSidedIdeal S) :
    ∀ w ∈ idealSubmodule I, h K * w - w * h K ∈ idealSubmodule I := fun _ ⟨hw, hwI⟩ ↦
  ⟨S.sub_mem (S.mul_mem hh hw) (S.mul_mem hw hh),
    I.sub_mem (I.mul_mem_left ⟨h K, hh⟩ _ hwI) (I.mul_mem_right _ ⟨h K, hh⟩ hwI)⟩

private theorem isMaximal_of_ker_surj_field {K R : Type*} [Field K] [Ring R] [Algebra K R]
    {I : TwoSidedIdeal R} {ε : R →ₐ[K] K} (hI : I = TwoSidedIdeal.ker ε) : I.IsMaximal := by
  rw [TwoSidedIdeal.isMaximal_iff]
  refine ⟨fun htop ↦ ?_, fun J hIJ ↦ ?_⟩
  · have h1 : (1 : R) ∈ I := htop ▸ TwoSidedIdeal.mem_top R
    rw [hI, TwoSidedIdeal.mem_ker, map_one] at h1; exact one_ne_zero h1
  · obtain ⟨u, huJ, huI⟩ : ∃ u ∈ J, u ∉ I := by by_contra! hle; exact hIJ.not_ge hle
    have hεu : ε u ≠ 0 := fun h0 ↦ huI (hI ▸ (TwoSidedIdeal.mem_ker ε).mpr h0)
    have hdiff : u - algebraMap K R (ε u) ∈ I := by
      rw [hI, TwoSidedIdeal.mem_ker, map_sub, AlgHom.commutes]; simp
    have halg : algebraMap K R (ε u) ∈ J := by
      have hs := J.sub_mem huJ (hIJ.le hdiff); rwa [sub_sub_cancel] at hs
    have h1 : (1 : R) ∈ J := by
      have hm := J.mul_mem_left (algebraMap K R (ε u)⁻¹) _ halg
      rwa [← map_mul, inv_mul_cancel₀ hεu, map_one] at hm
    exact eq_top_iff.mpr fun r _ ↦ by simpa using J.mul_mem_left r 1 h1

private theorem isCompl_base_of_ker_aug {K R : Type*} [CommRing K] [Ring R] [Algebra K R]
    {I : TwoSidedIdeal R} {ε : R →ₐ[K] K} (hI : I = TwoSidedIdeal.ker ε) :
    IsCompl (⊥ : Subalgebra K R).toSubmodule (Submodule.restrictScalars K I.asIdeal) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]; intro u ⟨hu1, hu2⟩
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hu1
    have hker : algebraMap K R c ∈ TwoSidedIdeal.ker ε :=
      hI ▸ TwoSidedIdeal.mem_asIdeal.mp hu2
    have hc0 : c = 0 := by simpa [TwoSidedIdeal.mem_ker] using hker
    simp [hc0]
  · rw [eq_top_iff]; intro u _
    rw [Submodule.mem_sup]
    refine ⟨algebraMap K R (ε u), Algebra.mem_bot.mpr ⟨ε u, rfl⟩,
      u - algebraMap K R (ε u), ?_, add_sub_cancel _ _⟩
    change u - algebraMap K R (ε u) ∈ I
    rw [hI, TwoSidedIdeal.mem_ker, map_sub, AlgHom.commutes]; simp

private theorem ker_le_of_adjoin_gens {K E : Type*} [CommRing K] [Ring E] [Algebra K E]
    {S : Subalgebra K E} {G : Set E} (hSG : S = Algebra.adjoin K G)
    {ε : S →ₐ[K] K} {I : TwoSidedIdeal S}
    (hG : ∀ g (hg : g ∈ G), (⟨g, hSG ▸ Algebra.subset_adjoin hg⟩ : S) ∈ I)
    (hεG : ∀ g (hg : g ∈ G), ε ⟨g, hSG ▸ Algebra.subset_adjoin hg⟩ = 0) :
    TwoSidedIdeal.ker ε ≤ I := fun u hu ↦ by
  have hmem : ∀ (w : E) (hw : w ∈ S), (⟨w, hw⟩ : S) - algebraMap K S (ε ⟨w, hw⟩) ∈ I :=
    fun w hw ↦ by
      have hw' : w ∈ Algebra.adjoin K G := hSG ▸ hw
      refine Algebra.adjoin_induction (p := fun w hw' ↦
          let hwS : w ∈ S := hSG ▸ hw'
          (⟨w, hwS⟩ : S) - algebraMap K S (ε ⟨w, hwS⟩) ∈ I) ?_ ?_ ?_ ?_ hw'
      · intro g hg
        change (⟨g, hSG ▸ Algebra.subset_adjoin hg⟩ : S) -
            algebraMap K S (ε ⟨g, hSG ▸ Algebra.subset_adjoin hg⟩) ∈ I
        rw [hεG g hg, map_zero, sub_zero]; exact hG g hg
      · intro c
        change algebraMap K S c - algebraMap K S (ε (algebraMap K S c)) ∈ I
        simp [I.zero_mem]
      · rintro w₁ w₂ hw₁ hw₂ ih₁ ih₂
        set a : S := ⟨w₁, hSG ▸ hw₁⟩; set b : S := ⟨w₂, hSG ▸ hw₂⟩
        have heq : (a + b) - algebraMap K S (ε (a + b)) =
            (a - algebraMap K S (ε a)) + (b - algebraMap K S (ε b)) := by
          rw [map_add, map_add]; abel
        change (a + b) - algebraMap K S (ε (a + b)) ∈ I; rw [heq]; exact I.add_mem ih₁ ih₂
      · rintro w₁ w₂ hw₁ hw₂ ih₁ ih₂
        set a : S := ⟨w₁, hSG ▸ hw₁⟩; set b : S := ⟨w₂, hSG ▸ hw₂⟩
        have heq : a * b - algebraMap K S (ε (a * b)) =
            (a - algebraMap K S (ε a)) * b +
              algebraMap K S (ε a) * (b - algebraMap K S (ε b)) := by
          rw [map_mul, map_mul, sub_mul, mul_sub]; abel
        change a * b - algebraMap K S (ε (a * b)) ∈ I; rw [heq]
        exact I.add_mem (I.mul_mem_right _ b ih₁) (I.mul_mem_left _ _ ih₂)
  have h0 : ε u = 0 := (TwoSidedIdeal.mem_ker ε).mp hu
  have hsub := hmem u.1 u.2; rw [h0, map_zero, sub_zero] at hsub; exact hsub

/-! ### 2. Proposition 2.4(3): GWA structure, $\mathfrak{m}_1$, and $\mathrm{Spec}(R_1)$ -/

/-- Coordinate generator $x$ viewed as an element of $R_1$. -/
@[expose] noncomputable def xR1 (K : Type*) [CommRing K] : R1 K := ⟨x K, mem_R1_x K⟩
/-- Euler element $h = x\partial$ viewed as an element of $R_1$. -/
@[expose] noncomputable def hR1 (K : Type*) [CommRing K] : R1 K := ⟨h K, mem_R1_h K⟩
/-- Negative GWA generator $y = h\partial$ viewed as an element of $R_1$. -/
@[expose] noncomputable def yR1 (K : Type*) [CommRing K] : R1 K := ⟨h K * d K, mem_R1_y K⟩

/-- Canonical augmentation $K$-algebra homomorphism $\varepsilon_1 : R_1 \to_K K$ sending
$x, h, h\partial \mapsto 0$. -/
noncomputable def augR1 (K : Type*) [CommRing K] : R1 K →ₐ[K] K :=
  (augR2 K).comp (Subalgebra.inclusion (R1_le_R2 K))

/-- Evaluation of `augR1` on `xR1 K`. -/
@[simp] theorem augR1_xR1 (K : Type*) [CommRing K] : augR1 K (xR1 K) = 0 := augR2_x K
/-- Evaluation of `augR1` on `hR1 K`. -/
@[simp] theorem augR1_hR1 (K : Type*) [CommRing K] : augR1 K (hR1 K) = 0 := augR2_h K
/-- Evaluation of `augR1` on `yR1 K`. -/
@[simp] theorem augR1_yR1 (K : Type*) [CommRing K] : augR1 K (yR1 K) = 0 := augR2_hd K

/-- The two-sided ideal $\mathfrak{m}_1 = (y, h, x) \triangleleft R_1$. -/
noncomputable def idealM1 (K : Type*) [CommRing K] : TwoSidedIdeal (R1 K) :=
  TwoSidedIdeal.span {yR1 K, hR1 K, xR1 K}

private noncomputable def hAlgHomR1 (K : Type*) [CommRing K] : Polynomial K →ₐ[K] R1 K :=
  Polynomial.aeval (hR1 K)

private theorem hAlgHomR1_val (K : Type*) [CommRing K] (p : Polynomial K) :
    (hAlgHomR1 K p : A1 K) = Polynomial.aeval (h K) p :=
  AlgHom.congr_fun (Polynomial.algHom_ext (f := (R1 K).val.comp (hAlgHomR1 K))
    (g := Polynomial.aeval (h K)) (by simp [hAlgHomR1, hR1])) p

private theorem isLiftTarget_R1 (K : Type*) [CommRing K] :
    GWA.IsLiftTarget (fun _ : Fin 1 ↦ polyShiftSubOne K)
      (fun _ : Fin 1 ↦ Polynomial.X * (Polynomial.X + 1))
      (hAlgHomR1 K) (fun _ : Fin 1 ↦ xR1 K) (fun _ : Fin 1 ↦ yR1 K) where
  y_mul_x _ := Subtype.ext <| by
    change (h K * d K) * x K = (hAlgHomR1 K (Polynomial.X * (Polynomial.X + 1)) : A1 K)
    rw [hAlgHomR1_val, mul_assoc, d_mul_x, map_mul, map_add, map_one, Polynomial.aeval_X]
  x_mul_y _ := Subtype.ext <| by
    change x K * (h K * d K) =
      (hAlgHomR1 K (polyShiftSubOne K (Polynomial.X * (Polynomial.X + 1))) : A1 K)
    rw [hAlgHomR1_val, map_mul, map_add, polyShiftSubOne_X, map_one, sub_add_cancel,
      map_mul, map_sub, map_one, Polynomial.aeval_X, ← mul_assoc]
    have hx := x_mul_aeval_h K Polynomial.X
    rw [Polynomial.aeval_X, polyShiftSubOne_X, map_sub, map_one, Polynomial.aeval_X] at hx
    rw [hx, mul_assoc]; rfl
  x_mul_base _ p := Subtype.ext <| by
    change x K * (hAlgHomR1 K p : A1 K) = (hAlgHomR1 K (polyShiftSubOne K p) : A1 K) * x K
    rw [hAlgHomR1_val, hAlgHomR1_val, x_mul_aeval_h]
  y_mul_base _ p := Subtype.ext <| by
    change (h K * d K) * (hAlgHomR1 K p : A1 K) =
      (hAlgHomR1 K ((polyShiftSubOne K).symm p) : A1 K) * (h K * d K)
    rw [hAlgHomR1_val, hAlgHomR1_val, mul_assoc, d_mul_aeval_h, ← mul_assoc]
    have hcomm : h K * Polynomial.aeval (h K) ((polyShiftSubOne K).symm p) =
        Polynomial.aeval (h K) ((polyShiftSubOne K).symm p) * h K := by
      simpa using aeval_h_comm K Polynomial.X ((polyShiftSubOne K).symm p)
    rw [hcomm, mul_assoc]
  x_comm _ _ := rfl
  y_comm _ _ := rfl
  x_y_comm i j hij := by fin_cases i; fin_cases j; exact False.elim (hij rfl)

private noncomputable def R1GWAMap (K : Type*) [CommRing K] :
    GWA1 K (Polynomial K) (polyShiftSubOne K) (Polynomial.X * (Polynomial.X + 1)) →ₐ[K] R1 K :=
  GWA.lift ⟨(hAlgHomR1 K, fun _ ↦ xR1 K, fun _ ↦ yR1 K), isLiftTarget_R1 K⟩

private theorem R1GWAMap_single_val (K : Type*) [CommRing K] (m : ℤ) (p : Polynomial K) :
    (R1GWAMap K (GWA1.pbwLinearEquiv (K := K) (σ := polyShiftSubOne K)
      (a := Polynomial.X * (Polynomial.X + 1))
      (Subring.mem_center_iff.mpr fun q ↦ mul_comm q _) (Finsupp.single m p)) : A1 K) =
      Polynomial.aeval (h K) (if 0 ≤ m then p else
        p * ∏ j ∈ Finset.range (-m).toNat, (Polynomial.X + (j : Polynomial K))) *
        vBasis K m := by
  rw [GWA1.pbwLinearEquiv_single, map_mul, Subalgebra.coe_mul]
  have hι : (R1GWAMap K (GWA1.ιD p) : A1 K) = Polynomial.aeval (h K) p := by
    change (R1GWAMap K (GWA.ιD p) : A1 K) = _; simp [R1GWAMap, hAlgHomR1_val]
  rw [hι]
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm)), GWA1.v₁_ofNat, map_pow, vBasis_ofNat]
    change Polynomial.aeval (h K) p * ((R1GWAMap K (GWA.X 0) : R1 K) : A1 K) ^ k = _
    simp [R1GWAMap, xR1]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), GWA1.v₁_neg_ofNat, map_pow]
    have hv : vBasis K (-((k + 1 : ℕ) : ℤ)) = d K ^ (k + 1) := by simpa using vBasis_neg_succ K k
    have hnat : (- -((k + 1 : ℕ) : ℤ)).toNat = k + 1 := by omega
    rw [hv, hnat]
    change Polynomial.aeval (h K) p * ((R1GWAMap K (GWA.Y 0) : R1 K) : A1 K) ^ (k + 1) = _
    simp only [R1GWAMap, GWA.lift_Y, yR1, hd_pow_eq, ← mul_assoc, ← map_mul]

private theorem R1GWAMap_pbw_expand (K : Type*) [CommRing K]
    (w : GWA1 K (Polynomial K) (polyShiftSubOne K) (Polynomial.X * (Polynomial.X + 1))) :
    let ha : Polynomial.X * (Polynomial.X + 1) ∈ Subring.center (Polynomial K) :=
      Subring.mem_center_iff.mpr fun q ↦ mul_comm q _
    let f := (GWA1.pbwLinearEquiv (K := K) (σ := polyShiftSubOne K) ha).symm w
    (R1GWAMap K w : A1 K) =
      ∑ m ∈ f.support, Polynomial.aeval (h K) (if 0 ≤ m then f m else
        f m * ∏ j ∈ Finset.range (-m).toNat, (Polynomial.X + (j : Polynomial K))) *
        vBasis K m := by
  intro ha f
  let e := GWA1.pbwLinearEquiv (K := K) (σ := polyShiftSubOne K) ha
  have h1 : w = ∑ m ∈ f.support, e (Finsupp.single m (f m)) := by
    have hsum : ∑ m ∈ f.support, Finsupp.single m (f m) = f := Finsupp.sum_single f
    rw [← map_sum, hsum]; exact (e.apply_symm_apply w).symm
  conv_lhs => rw [h1, map_sum, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun m _ ↦ R1GWAMap_single_val K m (f m)

/-- Canonical $K$-algebra isomorphism
$K[h][x, y; \sigma, h(h + 1)] \simeq_K R_1$ with $\sigma(h) = h - 1$, sending $h \mapsto h$,
$x \mapsto x$, and $y \mapsto h\partial$. -/
noncomputable def R1GWA1AlgEquiv (K : Type*) [CommRing K] :
    GWA1 K (Polynomial K) (polyShiftSubOne K) (Polynomial.X * (Polynomial.X + 1)) ≃ₐ[K] R1 K :=
  AlgEquiv.ofBijective (R1GWAMap K)
    ⟨fun w₁ w₂ hw ↦ by
      let ha : Polynomial.X * (Polynomial.X + 1) ∈ Subring.center (Polynomial K) :=
        Subring.mem_center_iff.mpr fun q ↦ mul_comm q _
      let e := GWA1.pbwLinearEquiv (K := K) (σ := polyShiftSubOne K) ha
      rw [← sub_eq_zero] at hw ⊢; set w := w₁ - w₂
      have hw0 : (R1GWAMap K w : A1 K) = 0 := by
        have : R1GWAMap K w = 0 := by simpa [w] using hw
        rw [this]; rfl
      set f := e.symm w with hf_def
      have hsum := R1GWAMap_pbw_expand K w
      have hf0 : f = 0 := by
        apply Finsupp.ext; intro m
        have hcm : coeff K m (R1GWAMap K w : A1 K) = 0 := by rw [hw0, coeff_zero_eq]
        rw [hsum, coeff_def, map_sum, Finsupp.finsetSum_apply] at hcm
        have hterm : ∀ i ∈ f.support,
            ((pbwEquiv K).symm (Polynomial.aeval (h K) (if 0 ≤ i then f i else
              f i * ∏ j ∈ Finset.range (-i).toNat, (Polynomial.X + (j : Polynomial K))) *
              vBasis K i)) m =
            if i = m then (if 0 ≤ m then f m else
              f m * ∏ j ∈ Finset.range (-m).toNat, (Polynomial.X + (j : Polynomial K))) else 0 := by
          intro i _
          have hc := coeff_aeval_mul_vBasis K m i (if 0 ≤ i then f i else
            f i * ∏ j ∈ Finset.range (-i).toNat, (Polynomial.X + (j : Polynomial K)))
          rw [coeff_def] at hc; rw [hc]; split_ifs with h1 <;> simp_all
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcm
        by_cases hms : m ∈ f.support
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hms))] at hcm
          split_ifs at hcm with hm0
          · exact hcm
          · rw [mul_comm] at hcm
            exact (risingProd_monic K (-m).toNat).mul_right_eq_zero_iff.mp hcm
        · exact Finsupp.notMem_support_iff.mp hms
      rw [← e.apply_symm_apply w, ← hf_def, hf0, map_zero],
    fun u ↦ by
      have hsub : Algebra.adjoin K {h K * d K, h K, x K} ≤
          ((R1 K).val.comp (R1GWAMap K)).range := Algebra.adjoin_le <| by
        rintro _ (rfl | rfl | rfl)
        · exact ⟨GWA.Y 0, by simp [R1GWAMap, yR1]⟩
        · exact ⟨GWA.ιD Polynomial.X, by simp [R1GWAMap, hAlgHomR1_val]⟩
        · exact ⟨GWA.X 0, by simp [R1GWAMap, xR1]⟩
      have hu' : u.1 ∈ Algebra.adjoin K {h K * d K, h K, x K} := by rw [← R1_def]; exact u.2
      obtain ⟨q, hq⟩ := hsub hu'; exact ⟨q, Subtype.ext hq⟩⟩

/-- `R1GWA1AlgEquiv` sends `GWA.ιD Polynomial.X` to `hR1 K`. -/
@[simp] theorem R1GWA1AlgEquiv_ιD_X (K : Type*) [CommRing K] :
    R1GWA1AlgEquiv K (GWA.ιD Polynomial.X) = hR1 K := by simp [R1GWA1AlgEquiv, R1GWAMap, hAlgHomR1]

/-- `R1GWA1AlgEquiv` sends `GWA.X 0` to `xR1 K`. -/
@[simp] theorem R1GWA1AlgEquiv_X (K : Type*) [CommRing K] :
    R1GWA1AlgEquiv K (GWA.X 0) = xR1 K := by simp [R1GWA1AlgEquiv, R1GWAMap]

/-- `R1GWA1AlgEquiv` sends `GWA.Y 0` to `yR1 K`. -/
@[simp] theorem R1GWA1AlgEquiv_Y (K : Type*) [CommRing K] :
    R1GWA1AlgEquiv K (GWA.Y 0) = yR1 K := by simp [R1GWA1AlgEquiv, R1GWAMap]

/-- Graded membership criterion for $R_1$: an element $w \in A_1$ belongs to $R_1$ if and only if
for every $k \ge 1$, $\prod_{j=0}^{k-1} (h + j)$ divides the degree-`(-k)` coefficient of $w$. -/
theorem mem_R1_iff (K : Type*) [CommRing K] (w : A1 K) :
    w ∈ R1 K ↔ ∀ k : ℕ, 1 ≤ k →
      (∏ j ∈ Finset.range k, (Polynomial.X + (j : Polynomial K))) ∣ coeff K (-(k : ℤ)) w := by
  let ha : Polynomial.X * (Polynomial.X + 1) ∈ Subring.center (Polynomial K) :=
    Subring.mem_center_iff.mpr fun q ↦ mul_comm q _
  let e := GWA1.pbwLinearEquiv (K := K) (σ := polyShiftSubOne K) ha
  constructor
  · intro hw k hk
    obtain ⟨g, hg⟩ := (R1GWA1AlgEquiv K).surjective ⟨w, hw⟩
    set f := e.symm g
    have hsum : w = ∑ m ∈ f.support, Polynomial.aeval (h K) (if 0 ≤ m then f m else
        f m * ∏ j ∈ Finset.range (-m).toNat, (Polynomial.X + (j : Polynomial K))) *
        vBasis K m := by
      have hval : w = (R1GWAMap K g : A1 K) := congrArg Subtype.val hg.symm
      rw [hval]; exact R1GWAMap_pbw_expand K g
    rw [hsum, coeff_def, map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ i ∈ f.support,
        ((pbwEquiv K).symm (Polynomial.aeval (h K) (if 0 ≤ i then f i else
          f i * ∏ j ∈ Finset.range (-i).toNat, (Polynomial.X + (j : Polynomial K))) *
          vBasis K i)) (-(k : ℤ)) =
        if i = -(k : ℤ) then
          f (-(k : ℤ)) * ∏ j ∈ Finset.range k, (Polynomial.X + (j : Polynomial K))
        else 0 := by
      intro i _
      have hc := coeff_aeval_mul_vBasis K (-(k : ℤ)) i (if 0 ≤ i then f i else
        f i * ∏ j ∈ Finset.range (-i).toNat, (Polynomial.X + (j : Polynomial K)))
      rw [coeff_def] at hc; rw [hc]
      split_ifs with h1 h2
      · exfalso; omega
      · subst h1
        have hnat : (- -(k : ℤ)).toNat = k := by omega
        rw [hnat]
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs; exacts [dvd_mul_left _ _, dvd_zero _]
  · intro hdvd
    rw [← sum_coeff_mul_vBasis K w]
    refine (R1 K).sum_mem fun m _ ↦ ?_
    by_cases hm : 0 ≤ m
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
      rw [vBasis_ofNat, ← hAlgHomR1_val]
      exact (R1 K).mul_mem (hAlgHomR1 K _).2 ((R1 K).pow_mem (mem_R1_x K) k)
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
      obtain ⟨q, hq⟩ := hdvd (k + 1) (Nat.succ_pos k)
      have hv : vBasis K (-((k + 1 : ℕ) : ℤ)) = d K ^ (k + 1) := by simpa using vBasis_neg_succ K k
      rw [hv, hq, mul_comm, map_mul, mul_assoc, ← hd_pow_eq, ← hAlgHomR1_val]
      exact (R1 K).mul_mem (hAlgHomR1 K q).2 ((R1 K).pow_mem (mem_R1_y K) (k + 1))

/-- The ideal $\mathfrak{m}_1 = (y, h, x)$ coincides with $\ker(\varepsilon_1)$. -/
theorem idealM1_eq_ker_augR1 (K : Type*) [CommRing K] :
    idealM1 K = TwoSidedIdeal.ker (augR1 K) := by
  refine le_antisymm ?_ (ker_le_of_adjoin_gens (R1_def K) ?_ ?_)
  · rw [idealM1, TwoSidedIdeal.span_le]
    rintro _ (rfl | rfl | rfl) <;> simp [TwoSidedIdeal.mem_ker]
  · rintro _ (rfl | rfl | rfl) <;> exact TwoSidedIdeal.subset_span (by simp [yR1, hR1, xR1])
  · rintro _ (rfl | rfl | rfl)
    exacts [augR1_yR1 K, augR1_hR1 K, augR1_xR1 K]

/-- Direct-sum decomposition $R_1 = K \oplus \mathfrak{m}_1$ as $K$-submodules. -/
theorem isCompl_base_idealM1 (K : Type*) [CommRing K] :
    IsCompl (⊥ : Subalgebra K (R1 K)).toSubmodule
      (Submodule.restrictScalars K (idealM1 K).asIdeal) :=
  isCompl_base_of_ker_aug (idealM1_eq_ker_augR1 K)

/-- Canonical ring isomorphism $R_1 / \mathfrak{m}_1 \simeq+* K$. -/
noncomputable def quotientM1RingEquiv (K : Type*) [CommRing K] :
    (R1 K ⧸ idealM1 K) ≃+* K :=
  (TwoSidedIdeal.quotEquivOfEq (idealM1_eq_ker_augR1 K)).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective ((augR1 K).toRingHom : R1 K →ₙ+* K)
      fun c ↦ ⟨algebraMap K (R1 K) c, (augR1 K).commutes c⟩)

/-- Over a field `K`, $\mathfrak{m}_1$ is a maximal two-sided ideal of $R_1$. -/
theorem idealM1_isMaximal (K : Type*) [Field K] : (idealM1 K).IsMaximal :=
  isMaximal_of_ker_surj_field (idealM1_eq_ker_augR1 K)

/-- The ideal $\mathfrak{m}_1$ is idempotent: $\mathfrak{m}_1^2 = \mathfrak{m}_1$. -/
theorem idealM1_sq_eq_self (K : Type*) [CommRing K] :
    idealM1 K * idealM1 K = idealM1 K := by
  refine le_antisymm TwoSidedIdeal.mul_le_left ?_
  have hxM : xR1 K ∈ idealM1 K := TwoSidedIdeal.subset_span (by simp)
  have hhM : hR1 K ∈ idealM1 K := TwoSidedIdeal.subset_span (by simp)
  have hyM : yR1 K ∈ idealM1 K := TwoSidedIdeal.subset_span (by simp)
  have hle : TwoSidedIdeal.span {yR1 K, hR1 K, xR1 K} ≤ idealM1 K * idealM1 K := by
    rw [TwoSidedIdeal.span_le]
    rintro _ (rfl | rfl | rfl)
    · have hy : yR1 K = yR1 K * hR1 K - hR1 K * yR1 K := Subtype.ext <| by
        change h K * d K = (h K * d K) * h K - h K * (h K * d K)
        rw [mul_assoc (h K) (d K) (h K), d_mul_h, mul_add, ← mul_assoc, add_sub_cancel_left]
      rw [SetLike.mem_coe, hy]
      exact (idealM1 K * idealM1 K).sub_mem (TwoSidedIdeal.mul_mem_mul hyM hhM)
        (TwoSidedIdeal.mul_mem_mul hhM hyM)
    · have hh : hR1 K = yR1 K * xR1 K - hR1 K * hR1 K := Subtype.ext <| by
        change h K = (h K * d K) * x K - h K * h K
        rw [mul_assoc, d_mul_x, mul_add, mul_one, add_sub_cancel_left]
      rw [SetLike.mem_coe, hh]
      exact (idealM1 K * idealM1 K).sub_mem (TwoSidedIdeal.mul_mem_mul hyM hxM)
        (TwoSidedIdeal.mul_mem_mul hhM hhM)
    · have hx : xR1 K = hR1 K * xR1 K - xR1 K * hR1 K := Subtype.ext (h_mul_x_sub K).symm
      rw [SetLike.mem_coe, hx]
      exact (idealM1 K * idealM1 K).sub_mem (TwoSidedIdeal.mul_mem_mul hhM hxM)
        (TwoSidedIdeal.mul_mem_mul hxM hhM)
  exact hle

private theorem shift_dvd_of_ideal_R1 {K : Type*} [Field K] [CharZero K]
    {g : Polynomial K} (hgM : g.Monic)
    (hdown : g ∣ Polynomial.X * (Polynomial.X - 1) * polyShiftSubOne K g)
    (hup : g ∣ Polynomial.X * (Polynomial.X + 1) * (polyShiftSubOne K).symm g) :
    g = 1 ∨ g = Polynomial.X := by
  classical
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let gL : Polynomial L := g.map ι
  have hgLM : gL.Monic := hgM.map ι
  have hgL0 : gL ≠ 0 := hgLM.ne_zero
  have hshift_down_eval : ∀ r : L, (polyShiftSubOne K g).eval₂ ι r = gL.eval (r - 1) := fun r ↦ by
    rw [algEquiv_eq_comp, polyShiftSubOne_X, ← Polynomial.eval_map, Polynomial.map_comp,
      Polynomial.eval_comp]; simp [gL]
  have hshift_up_eval : ∀ r : L,
      ((polyShiftSubOne K).symm g).eval₂ ι r = gL.eval (r + 1) := fun r ↦ by
    rw [algEquiv_eq_comp, polyShiftSubOne_symm_X, ← Polynomial.eval_map, Polynomial.map_comp,
      Polynomial.eval_comp]; simp [gL]
  have hroot_down : ∀ r : L, gL.eval r = 0 → r = 0 ∨ r = 1 ∨ gL.eval (r - 1) = 0 := fun r hr ↦ by
    obtain ⟨q, hq⟩ := hdown
    have h0 := congrArg (Polynomial.eval₂ ι r) hq
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_one, hshift_down_eval, ← Polynomial.eval_map] at h0
    change r * (r - 1) * gL.eval (r - 1) = gL.eval r * q.eval₂ ι r at h0
    rw [hr, zero_mul] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact Or.inl h1a
      · exact Or.inr (Or.inl (sub_eq_zero.mp h1b))
    · exact Or.inr (Or.inr h2)
  have hroot_up : ∀ r : L, gL.eval r = 0 → r = 0 ∨ r = -1 ∨ gL.eval (r + 1) = 0 := fun r hr ↦ by
    obtain ⟨q, hq⟩ := hup
    have h0 := congrArg (Polynomial.eval₂ ι r) hq
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_one, hshift_up_eval, ← Polynomial.eval_map] at h0
    change r * (r + 1) * gL.eval (r + 1) = gL.eval r * q.eval₂ ι r at h0
    rw [hr, zero_mul] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact Or.inl h1a
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h1b))
    · exact Or.inr (Or.inr h2)
  have hroot_zero : ∀ r : L, gL.eval r = 0 → r = 0 := fun r hr ↦ by
    have hnat : ∃ n : ℕ, r = (n : L) := by
      by_contra! hnotnat
      have hall : ∀ n : ℕ, gL.eval (r - (n : L)) = 0 := fun n ↦ by
        induction n with
        | zero => simpa using hr
        | succ n ih =>
          rcases hroot_down (r - (n : L)) ih with h0 | h1 | hstep
          · exact False.elim (hnotnat n (sub_eq_zero.mp h0))
          · exact False.elim (hnotnat (n + 1) (by push_cast; linear_combination h1))
          · simpa [Nat.cast_succ, sub_sub] using hstep
      have hfin : (Finset.image (fun n : ℕ ↦ r - (n : L))
          (Finset.range (gL.roots.card + 1))).card ≤ gL.roots.card :=
        (Finset.card_le_card fun z hz ↦ by
          obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hgL0]; exact hall n).trans
          (Multiset.toFinset_card_le _)
      have hinj : Function.Injective (fun n : ℕ ↦ r - (n : L)) := fun a b hab ↦
        Nat.cast_injective (by linear_combination -hab : (a : L) = (b : L))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hfin; omega
    have hneg : ∃ m : ℕ, r = -((m : L)) := by
      by_contra! hnotneg
      have hall : ∀ m : ℕ, gL.eval (r + (m : L)) = 0 := fun m ↦ by
        induction m with
        | zero => simpa using hr
        | succ m ih =>
          rcases hroot_up (r + (m : L)) ih with h0 | h1 | hstep
          · exact False.elim (hnotneg m (eq_neg_of_add_eq_zero_left h0))
          · exact False.elim (hnotneg (m + 1) (by push_cast; linear_combination h1))
          · simpa [Nat.cast_succ, add_assoc] using hstep
      have hfin : (Finset.image (fun m : ℕ ↦ r + (m : L))
          (Finset.range (gL.roots.card + 1))).card ≤ gL.roots.card :=
        (Finset.card_le_card fun z hz ↦ by
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hgL0]; exact hall m).trans
          (Multiset.toFinset_card_le _)
      have hinj : Function.Injective (fun m : ℕ ↦ r + (m : L)) := fun a b hab ↦
        Nat.cast_injective (by linear_combination hab : (a : L) = (b : L))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hfin; omega
    obtain ⟨n, hn⟩ := hnat; obtain ⟨m, hm⟩ := hneg
    have hsum0 : ((n + m : ℕ) : L) = 0 := by push_cast; rw [← hn, hm]; ring
    have hnm : n + m = 0 := Nat.cast_eq_zero.mp hsum0
    have hn0 : n = 0 := by omega
    rw [hn, hn0, Nat.cast_zero]
  set k := gL.roots.card
  have hgL_pow : gL = Polynomial.X ^ k := by
    have heq := (IsAlgClosed.splits gL).eq_prod_roots_of_monic hgLM
    have hroots : gL.roots = Multiset.replicate k 0 :=
      Multiset.eq_replicate_card.mpr fun r hr ↦ hroot_zero r ((Polynomial.mem_roots hgL0).mp hr)
    rw [heq, hroots, Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero]
  have hg_pow : g = Polynomial.X ^ k :=
    Polynomial.map_injective ι ι.injective (by simpa [gL] using hgL_pow)
  rcases eq_or_ne k 0 with hk0 | hk0
  · exact Or.inl (by simpa [hk0] using hg_pow)
  · rcases eq_or_ne k 1 with hk1 | hk1
    · exact Or.inr (by simpa [hk1] using hg_pow)
    · exfalso; have hk2 : 2 ≤ k := by omega
      rw [hg_pow, map_pow, polyShiftSubOne_X] at hdown
      obtain ⟨q, hq⟩ := hdown
      obtain ⟨r, hr⟩ := (pow_dvd_pow (Polynomial.X : Polynomial K) hk2).trans ⟨q, hq⟩
      have hmulX : (Polynomial.X : Polynomial K) * ((Polynomial.X - 1) * (Polynomial.X - 1) ^ k) =
          Polynomial.X * (Polynomial.X * r) := by
        calc (Polynomial.X : Polynomial K) * ((Polynomial.X - 1) * (Polynomial.X - 1) ^ k)
            = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 1) ^ k := by ring
          _ = Polynomial.X ^ 2 * r := hr
          _ = Polynomial.X * (Polynomial.X * r) := by ring
      have hc := mul_left_cancel₀ Polynomial.X_ne_zero hmulX
      have heval0 := congrArg (Polynomial.eval (0 : K)) hc
      simp at heval0

/-- Over a field `K` of characteristic zero, $\mathfrak{m}_1$ is the unique proper nonzero
two-sided ideal of $R_1$. -/
theorem eq_idealM1_of_ne_bot_of_ne_top {K : Type*} [Field K] [CharZero K]
    {I : TwoSidedIdeal (R1 K)} (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) : I = idealM1 K := by
  classical
  obtain ⟨u₀, hu₀I, hu₀0⟩ := exists_mem_ne_zero hI0
  obtain ⟨m, hm0⟩ := exists_coeff_ne_zero K (Subtype.coe_ne_coe.mpr hu₀0)
  obtain ⟨hw_hom, hI_hom⟩ := mem_of_ad_h_invariant (idealSubmodule_ad_h (mem_R1_h K) I)
    ⟨u₀.2, hu₀I⟩ m
  have hex_poly : ∃ p : Polynomial K, p ≠ 0 ∧ hAlgHomR1 K p ∈ I := by
    by_cases hm : 0 ≤ m
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
      let p := coeff K (k : ℤ) u₀.1 *
        ((polyShiftSubOne K) ^ k) (∏ j ∈ Finset.range k, (Polynomial.X + (j : Polynomial K))) *
        ∏ j ∈ Finset.range k, (Polynomial.X - (j : Polynomial K))
      have hp_ne : p ≠ 0 := mul_ne_zero (mul_ne_zero hm0 fun h0 ↦
        (risingProd_monic K k).ne_zero (((polyShiftSubOne K) ^ k).injective (by simpa using h0)))
        (fallingProd_monic K k).ne_zero
      refine ⟨p, hp_ne, ?_⟩
      have heq : hAlgHomR1 K p = (⟨Polynomial.aeval (h K) (coeff K (k : ℤ) u₀.1) *
          vBasis K (k : ℤ), hw_hom⟩ : R1 K) * yR1 K ^ k := Subtype.ext <| by
        change (hAlgHomR1 K p : A1 K) =
          (Polynomial.aeval (h K) (coeff K (k : ℤ) u₀.1) * vBasis K (k : ℤ)) * (h K * d K) ^ k
        rw [hAlgHomR1_val, vBasis_ofNat, hd_pow_eq, mul_assoc, ← mul_assoc (x K ^ k),
          x_pow_mul_aeval_h, mul_assoc, x_pow_mul_d_pow_eq, ← mul_assoc, ← map_mul, ← map_mul]
      rw [heq]; exact I.mul_mem_right _ _ hI_hom
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
      let p := coeff K (-((k + 1 : ℕ) : ℤ)) u₀.1 *
        ∏ j ∈ Finset.range (k + 1), (Polynomial.X + ((j + 1 : ℕ) : Polynomial K))
      refine ⟨p, mul_ne_zero hm0 (risingSuccProd_monic K (k + 1)).ne_zero, ?_⟩
      have heq : hAlgHomR1 K p = (⟨Polynomial.aeval (h K) (coeff K (-((k + 1 : ℕ) : ℤ)) u₀.1) *
          vBasis K (-((k + 1 : ℕ) : ℤ)), hw_hom⟩ : R1 K) * xR1 K ^ (k + 1) := Subtype.ext <| by
        have hv : vBasis K (-((k + 1 : ℕ) : ℤ)) = d K ^ (k + 1) := by
          simpa using vBasis_neg_succ K k
        change (hAlgHomR1 K p : A1 K) =
          (Polynomial.aeval (h K) (coeff K (-((k + 1 : ℕ) : ℤ)) u₀.1) *
            vBasis K (-((k + 1 : ℕ) : ℤ))) * x K ^ (k + 1)
        rw [hAlgHomR1_val, hv, mul_assoc, d_pow_mul_x_pow_eq, ← map_mul]
      rw [heq]; exact I.mul_mem_right _ _ hI_hom
  let J : Ideal (Polynomial K) :=
    { carrier := {p : Polynomial K | hAlgHomR1 K p ∈ I}
      add_mem' := fun ha hb ↦ by change hAlgHomR1 K (_ + _) ∈ I; rw [map_add]; exact I.add_mem ha hb
      zero_mem' := by change hAlgHomR1 K 0 ∈ I; rw [map_zero]; exact I.zero_mem
      smul_mem' := fun q _ hp ↦ by
        change hAlgHomR1 K (q * _) ∈ I; rw [map_mul]; exact I.mul_mem_left _ _ hp }
  have hJne : J ≠ ⊥ := by
    obtain ⟨p, hp0, hpI⟩ := hex_poly
    intro hbot; exact hp0 (Ideal.mem_bot.mp (hbot ▸ hpI))
  let g₀ := Submodule.IsPrincipal.generator J
  have hspan₀ : Ideal.span {g₀} = J := Submodule.IsPrincipal.span_singleton_generator J
  have hg₀0 : g₀ ≠ 0 := fun h0 ↦ hJne (by rw [← hspan₀, h0, Ideal.span_singleton_eq_bot])
  let g := normalize g₀
  have hgM : g.Monic := Polynomial.monic_normalize hg₀0
  have hspan : Ideal.span {g} = J := by
    rw [← hspan₀]; exact Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize g₀).symm
  have hgI : hAlgHomR1 K g ∈ I := show g ∈ J from hspan ▸ Ideal.subset_span rfl
  have hdown : g ∣ Polynomial.X * (Polynomial.X - 1) * polyShiftSubOne K g := by
    have hmem : xR1 K * hAlgHomR1 K g * yR1 K ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _ hgI)
    have hval : xR1 K * hAlgHomR1 K g * yR1 K =
        hAlgHomR1 K (Polynomial.X * (Polynomial.X - 1) * polyShiftSubOne K g) := Subtype.ext <| by
      simp only [Subalgebra.coe_mul, hAlgHomR1_val, xR1, yR1]
      rw [x_mul_aeval_h, mul_assoc, ← mul_assoc (x K) (h K) (d K)]
      have hxhd : x K * h K * d K =
          Polynomial.aeval (h K) ((Polynomial.X : Polynomial K) * (Polynomial.X - 1)) := by
        have hx := x_mul_aeval_h K Polynomial.X
        rw [Polynomial.aeval_X, polyShiftSubOne_X, map_sub, map_one, Polynomial.aeval_X] at hx
        rw [hx, mul_assoc]; change (h K - 1) * h K = _
        rw [map_mul, map_sub, map_one, Polynomial.aeval_X, sub_mul, mul_sub, one_mul, mul_one]
      rw [hxhd, aeval_h_comm, ← map_mul]
    have hmemJ : Polynomial.X * (Polynomial.X - 1) * polyShiftSubOne K g ∈ J := by
      change hAlgHomR1 K _ ∈ I; rwa [← hval]
    rwa [← hspan, Ideal.mem_span_singleton] at hmemJ
  have hup : g ∣ Polynomial.X * (Polynomial.X + 1) * (polyShiftSubOne K).symm g := by
    have hmem : yR1 K * hAlgHomR1 K g * xR1 K ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _ hgI)
    have hval : yR1 K * hAlgHomR1 K g * xR1 K =
        hAlgHomR1 K (Polynomial.X * (Polynomial.X + 1) * (polyShiftSubOne K).symm g) :=
      Subtype.ext <| by
        simp only [Subalgebra.coe_mul, hAlgHomR1_val, xR1, yR1]
        have hy : (h K * d K) * Polynomial.aeval (h K) g =
            Polynomial.aeval (h K) ((polyShiftSubOne K).symm g) * (h K * d K) := by
          rw [mul_assoc, d_mul_aeval_h, ← mul_assoc]
          have hc : h K * Polynomial.aeval (h K) ((polyShiftSubOne K).symm g) =
              Polynomial.aeval (h K) ((polyShiftSubOne K).symm g) * h K := by
            simpa using aeval_h_comm K Polynomial.X ((polyShiftSubOne K).symm g)
          rw [hc, mul_assoc]
        rw [hy, mul_assoc, mul_assoc (h K) (d K) (x K), d_mul_x]
        have hhh : h K * (h K + 1) =
            Polynomial.aeval (h K) ((Polynomial.X : Polynomial K) * (Polynomial.X + 1)) := by
          simp [map_mul, map_add]
        rw [hhh, aeval_h_comm, ← map_mul]
    have hmemJ : Polynomial.X * (Polynomial.X + 1) * (polyShiftSubOne K).symm g ∈ J := by
      change hAlgHomR1 K _ ∈ I; rwa [← hval]
    rwa [← hspan, Ideal.mem_span_singleton] at hmemJ
  rcases shift_dvd_of_ideal_R1 hgM hdown hup with hg1 | hgX
  · exfalso; apply hItop; rw [eq_top_iff]; intro u _
    have h1I : (1 : R1 K) ∈ I := by simpa [hg1] using hgI
    simpa using I.mul_mem_left u 1 h1I
  · have hhI : hR1 K ∈ I := by simpa [hgX, hAlgHomR1] using hgI
    have hxI : xR1 K ∈ I := by
      have hx : xR1 K = hR1 K * xR1 K - xR1 K * hR1 K := Subtype.ext (h_mul_x_sub K).symm
      rw [hx]; exact I.sub_mem (I.mul_mem_right _ _ hhI) (I.mul_mem_left _ _ hhI)
    have hyI : yR1 K ∈ I := by
      have hy : yR1 K = yR1 K * hR1 K - hR1 K * yR1 K := Subtype.ext <| by
        change h K * d K = (h K * d K) * h K - h K * (h K * d K)
        rw [mul_assoc (h K) (d K) (h K), d_mul_h, mul_add, ← mul_assoc, add_sub_cancel_left]
      rw [hy]; exact I.sub_mem (I.mul_mem_left _ _ hhI) (I.mul_mem_right _ _ hhI)
    have hMle : idealM1 K ≤ I := by
      rw [idealM1, TwoSidedIdeal.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
    exact ((idealM1_isMaximal K).eq_of_le hItop hMle).symm

/-- Classification of prime two-sided ideals of $R_1$ over a field $K$ of characteristic zero:
$\mathrm{Spec}(R_1) = \{ 0, \mathfrak{m}_1 \}$. -/
theorem isPrime_R1_iff {K : Type*} [Field K] [CharZero K] (P : TwoSidedIdeal (R1 K)) :
    P.IsPrime ↔ P = ⊥ ∨ P = idealM1 K := by
  constructor
  · intro hP; rcases eq_or_ne P ⊥ with rfl | hP0
    exacts [Or.inl rfl, Or.inr (eq_idealM1_of_ne_bot_of_ne_top hP0 hP.ne_top)]
  · rintro (rfl | rfl)
    exacts [TwoSidedIdeal.isPrime_bot, (idealM1_isMaximal K).isPrime]

/-- Explicit description of `TwoSidedIdeal.PrimeSpectrum (R1 K)` over a field `K` of characteristic
zero. -/
theorem primeSpectrum_R1 (K : Type*) [Field K] [CharZero K] :
    Set.range (TwoSidedIdeal.PrimeSpectrum.asTwoSidedIdeal (R := R1 K)) = {⊥, idealM1 K} := by
  ext P; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨Q, hQ⟩ ↦ (isPrime_R1_iff Q.asTwoSidedIdeal).mp Q.isPrime |>.imp (hQ.symm.trans ·)
      (hQ.symm.trans ·), fun h ↦ ⟨⟨P, (isPrime_R1_iff P).mpr h⟩, rfl⟩⟩

/-! ### 3. Proposition 2.4(4): Decomposition, maximality, $\mathfrak{m}_2$, and $\mathrm{Spec}(R_2)$
-/

/-- Coordinate generator $x$ viewed as an element of $R_2$. -/
@[expose] noncomputable def xR2 (K : Type*) [CommRing K] : R2 K := ⟨x K, mem_R2_x K⟩
/-- Euler element $h = x\partial$ viewed as an element of $R_2$. -/
@[expose] noncomputable def hR2 (K : Type*) [CommRing K] : R2 K := ⟨h K, mem_R2_h K⟩
/-- Element $h\partial$ viewed as an element of $R_2$. -/
@[expose] noncomputable def hdR2 (K : Type*) [CommRing K] : R2 K := ⟨h K * d K, mem_R2_hd K⟩
/-- Element $h\partial^2$ viewed as an element of $R_2$. -/
@[expose] noncomputable def hd2R2 (K : Type*) [CommRing K] : R2 K := ⟨h K * d K ^ 2, mem_R2_hd2 K⟩

/-- The two-sided ideal $\mathfrak{m}_2 = (h) \triangleleft R_2$. -/
noncomputable def idealM2 (K : Type*) [CommRing K] : TwoSidedIdeal (R2 K) :=
  TwoSidedIdeal.span {hR2 K}

private theorem comm_h_d_pow_hd (K : Type*) [CommRing K] (i : ℕ) :
    (h K * d K ^ i) * (h K * d K) - (h K * d K) * (h K * d K ^ i) =
      ((i : ℤ) - 1) • (h K * d K ^ (i + 1)) := by
  have hd_i_h : d K ^ i * h K = (h K + (i : A1 K)) * d K ^ i := by
    have h0 := d_pow_mul_aeval_h K i Polynomial.X
    rw [Polynomial.aeval_X, polyShiftSubOne_symm_pow_X, map_add, Polynomial.aeval_X,
      map_natCast] at h0; exact h0
  have hd_1_h : d K * h K = (h K + 1) * d K := by rw [d_mul_h, add_mul, one_mul]
  have h1 : (h K * d K ^ i) * (h K * d K) =
      (h K * h K + (i : A1 K) * h K) * d K ^ (i + 1) := by
    calc (h K * d K ^ i) * (h K * d K) = h K * (d K ^ i * h K) * d K := by simp only [mul_assoc]
      _ = h K * ((h K + (i : A1 K)) * d K ^ i) * d K := by rw [hd_i_h]
      _ = (h K * (h K + (i : A1 K))) * (d K ^ i * d K) := by simp only [mul_assoc]
      _ = (h K * h K + (i : A1 K) * h K) * d K ^ (i + 1) := by
          rw [mul_add, ← pow_succ, Nat.cast_comm]
  have h2 : (h K * d K) * (h K * d K ^ i) = (h K * h K + h K) * d K ^ (i + 1) := by
    calc (h K * d K) * (h K * d K ^ i) = h K * (d K * h K) * d K ^ i := by simp only [mul_assoc]
      _ = h K * ((h K + 1) * d K) * d K ^ i := by rw [hd_1_h]
      _ = (h K * (h K + 1)) * (d K * d K ^ i) := by simp only [mul_assoc]
      _ = (h K * h K + h K) * d K ^ (i + 1) := by rw [mul_add, mul_one, ← pow_succ']
  rw [h1, h2, ← sub_mul]
  have hsub : (h K * h K + (i : A1 K) * h K) - (h K * h K + h K) = ((i : ℤ) - 1) • h K := by
    rw [sub_smul, natCast_zsmul, one_smul, nsmul_eq_mul]; abel
  rw [hsub, smul_mul_assoc]

/-- Over a field `K` of characteristic zero, $h \partial^k \in R_2$ for all $k \in \mathbb{N}$. -/
theorem h_mul_d_pow_mem_R2 {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    h K * d K ^ k ∈ R2 K := by
  induction k with
  | zero => simpa using mem_R2_h K
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using mem_R2_hd K
    · rcases eq_or_ne k 1 with rfl | hk1
      · exact mem_R2_hd2 K
      · have hcomm : (h K * d K ^ k) * (h K * d K) - (h K * d K) * (h K * d K ^ k) ∈ R2 K :=
          (R2 K).sub_mem ((R2 K).mul_mem ih (mem_R2_hd K)) ((R2 K).mul_mem (mem_R2_hd K) ih)
        rw [comm_h_d_pow_hd] at hcomm
        set c : K := (((k : ℤ) - 1 : ℤ) : K)
        have hc : c ≠ 0 := Int.cast_ne_zero.mpr (by omega)
        have hsm : c • (h K * d K ^ (k + 1)) ∈ R2 K := by rwa [Int.cast_smul_eq_zsmul]
        have hinv := (R2 K).smul_mem hsm c⁻¹
        rwa [inv_smul_smul₀ hc] at hinv

private theorem aeval_h_mul_d_pow_mem_R2 {K : Type*} [Field K] [CharZero K]
    (p : Polynomial K) (k : ℕ) :
    Polynomial.aeval (h K) (p * Polynomial.X) * d K ^ k ∈ R2 K := by
  rw [map_mul, Polynomial.aeval_X, mul_assoc]
  have hp : Polynomial.aeval (h K) p ∈ R2 K := by
    have heq : (R2 K).val.comp (Polynomial.aeval (hR2 K)) = Polynomial.aeval (h K) :=
      Polynomial.algHom_ext (by simp [hR2])
    rw [← AlgHom.congr_fun heq p]; exact (Polynomial.aeval (hR2 K) p).2
  exact (R2 K).mul_mem hp (h_mul_d_pow_mem_R2 k)

/-- Graded membership criterion for $R_2$ over a field `K` of characteristic zero:
$w \in R_2 \iff \forall m < 0,\; X \mid \mathrm{coeff}_m(w)$, corresponding to
$R_2 = \bigoplus_{i \ge 1} K[h] h \partial^i \oplus R_0$. -/
theorem mem_R2_iff {K : Type*} [Field K] [CharZero K] (w : A1 K) :
    w ∈ R2 K ↔ ∀ m : ℤ, m < 0 → Polynomial.X ∣ coeff K m w := by
  let S : Subalgebra K (A1 K) :=
    { carrier := {w : A1 K | ∀ m : ℤ, m < 0 → Polynomial.X ∣ coeff K m w}
      mul_mem' := fun {u v} hu hv ↦ by
        have hmul_hom : ∀ (m₁ m₂ : ℤ) (p₁ p₂ : Polynomial K),
            (m₁ < 0 → Polynomial.X ∣ p₁) → (m₂ < 0 → Polynomial.X ∣ p₂) →
            ∀ m : ℤ, m < 0 → Polynomial.X ∣ coeff K m
              ((Polynomial.aeval (h K) p₁ * vBasis K m₁) *
                (Polynomial.aeval (h K) p₂ * vBasis K m₂)) := fun m₁ m₂ p₁ p₂ hp₁ hp₂ m hm ↦ by
          by_cases hm₁ : 0 ≤ m₁
          · obtain ⟨a, rfl⟩ : ∃ a : ℕ, m₁ = (a : ℤ) := ⟨m₁.toNat, by omega⟩
            rw [vBasis_ofNat]
            by_cases hm₂ : 0 ≤ m₂
            · obtain ⟨b, rfl⟩ : ∃ b : ℕ, m₂ = (b : ℤ) := ⟨m₂.toNat, by omega⟩
              rw [vBasis_ofNat, mul_assoc (Polynomial.aeval (h K) p₁), ← mul_assoc (x K ^ a),
                x_pow_mul_aeval_h, mul_assoc, ← pow_add, ← mul_assoc, ← map_mul, ← vBasis_ofNat,
                coeff_aeval_mul_vBasis]
              split_ifs with hEq; exacts [False.elim (by omega), dvd_zero _]
            · obtain ⟨b, rfl⟩ : ∃ b : ℕ, m₂ = -((b + 1 : ℕ) : ℤ) := ⟨(-m₂ - 1).toNat, by omega⟩
              have hv₂ : vBasis K (-((b + 1 : ℕ) : ℤ)) = d K ^ (b + 1) := by
                simpa using vBasis_neg_succ K b
              have hp₂X : Polynomial.X ∣ p₂ := hp₂ (by omega)
              rw [hv₂, mul_assoc (Polynomial.aeval (h K) p₁), ← mul_assoc (x K ^ a),
                x_pow_mul_aeval_h, mul_assoc]
              by_cases hab : a ≤ b + 1
              · obtain ⟨c, hc⟩ : ∃ c : ℕ, b + 1 = a + c := ⟨b + 1 - a, by omega⟩
                have hxd : x K ^ a * d K ^ (b + 1) =
                    Polynomial.aeval (h K)
                      (∏ j ∈ Finset.range a, (Polynomial.X - (j : Polynomial K))) * d K ^ c := by
                  rw [hc, pow_add, ← mul_assoc, x_pow_mul_d_pow_eq]
                rw [hxd, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
                rcases eq_or_ne c 0 with rfl | hc0
                · rw [pow_zero, ← vBasis_zero_eq_one K, coeff_aeval_mul_vBasis]
                  split_ifs with hEq; exacts [False.elim (by omega), dvd_zero _]
                · obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
                  have hvc : d K ^ (c' + 1) = vBasis K (-((c' + 1 : ℕ) : ℤ)) :=
                    (by simpa using vBasis_neg_succ K c' : vBasis K (-((c' + 1 : ℕ) : ℤ)) = _).symm
                  rw [hvc, coeff_aeval_mul_vBasis]
                  split_ifs
                  · rcases eq_or_ne a 0 with rfl | ha0
                    · simp only [pow_zero, AlgEquiv.one_apply, Finset.range_zero, Finset.prod_empty,
                        mul_one]; exact dvd_mul_of_dvd_right hp₂X _
                    · exact dvd_mul_of_dvd_right (X_dvd_fallingProd_of_pos K (by omega)) _
                  · exact dvd_zero _
              · obtain ⟨c, hc⟩ : ∃ c : ℕ, a = c + (b + 1) := ⟨a - (b + 1), by omega⟩
                have hxd : x K ^ a * d K ^ (b + 1) =
                    Polynomial.aeval (h K) (((polyShiftSubOne K) ^ c)
                      (∏ j ∈ Finset.range (b + 1), (Polynomial.X - (j : Polynomial K)))) *
                      x K ^ c := by
                  rw [hc, pow_add, mul_assoc, x_pow_mul_d_pow_eq, x_pow_mul_aeval_h]
                rw [hxd, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← vBasis_ofNat,
                  coeff_aeval_mul_vBasis]
                split_ifs with hEq; exacts [False.elim (by omega), dvd_zero _]
          · obtain ⟨a, rfl⟩ : ∃ a : ℕ, m₁ = -((a + 1 : ℕ) : ℤ) := ⟨(-m₁ - 1).toNat, by omega⟩
            have hv₁ : vBasis K (-((a + 1 : ℕ) : ℤ)) = d K ^ (a + 1) := by
              simpa using vBasis_neg_succ K a
            have hp₁X : Polynomial.X ∣ p₁ := hp₁ (by omega)
            rw [hv₁]
            by_cases hm₂ : 0 ≤ m₂
            · obtain ⟨b, rfl⟩ : ∃ b : ℕ, m₂ = (b : ℤ) := ⟨m₂.toNat, by omega⟩
              rw [vBasis_ofNat, mul_assoc (Polynomial.aeval (h K) p₁), ← mul_assoc (d K ^ (a + 1)),
                d_pow_mul_aeval_h, mul_assoc]
              by_cases hab : a + 1 ≤ b
              · obtain ⟨c, hc⟩ : ∃ c : ℕ, b = (a + 1) + c := ⟨b - (a + 1), by omega⟩
                have hdx : d K ^ (a + 1) * x K ^ b =
                    Polynomial.aeval (h K) (∏ j ∈ Finset.range (a + 1),
                      (Polynomial.X + ((j + 1 : ℕ) : Polynomial K))) * x K ^ c := by
                  have hxb : x K ^ b = x K ^ (a + 1) * x K ^ c := by rw [hc, pow_add]
                  rw [hxb, ← mul_assoc, d_pow_mul_x_pow_eq]
                rw [hdx, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← vBasis_ofNat,
                  coeff_aeval_mul_vBasis]
                split_ifs with hEq; exacts [False.elim (by omega), dvd_zero _]
              · obtain ⟨c, hc⟩ : ∃ c : ℕ, a + 1 = c + b := ⟨a + 1 - b, by omega⟩
                obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
                have hdx : d K ^ (a + 1) * x K ^ b =
                    Polynomial.aeval (h K) (((polyShiftSubOne K).symm ^ (c' + 1))
                      (∏ j ∈ Finset.range b,
                        (Polynomial.X + ((j + 1 : ℕ) : Polynomial K)))) * d K ^ (c' + 1) := by
                  have hda : d K ^ (a + 1) = d K ^ (c' + 1) * d K ^ b := by rw [hc, pow_add]
                  rw [hda, mul_assoc, d_pow_mul_x_pow_eq, d_pow_mul_aeval_h]
                have hvc : d K ^ (c' + 1) = vBasis K (-((c' + 1 : ℕ) : ℤ)) :=
                  (by simpa using vBasis_neg_succ K c' : vBasis K (-((c' + 1 : ℕ) : ℤ)) = _).symm
                rw [hdx, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hvc,
                  coeff_aeval_mul_vBasis]
                split_ifs; exacts [dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp₁X _) _, dvd_zero _]
            · obtain ⟨b, rfl⟩ : ∃ b : ℕ, m₂ = -((b + 1 : ℕ) : ℤ) := ⟨(-m₂ - 1).toNat, by omega⟩
              have hv₂ : vBasis K (-((b + 1 : ℕ) : ℤ)) = d K ^ (b + 1) := by
                simpa using vBasis_neg_succ K b
              rw [hv₂, mul_assoc (Polynomial.aeval (h K) p₁), ← mul_assoc (d K ^ (a + 1)),
                d_pow_mul_aeval_h, mul_assoc, ← pow_add, ← mul_assoc, ← map_mul]
              have hvc : d K ^ (a + 1 + (b + 1)) = vBasis K (-((a + b + 1 + 1 : ℕ) : ℤ)) := by
                have h2 : a + 1 + (b + 1) = a + b + 1 + 1 := by omega
                rw [h2]; exact (vBasis_neg_succ K (a + b + 1)).symm
              rw [hvc, coeff_aeval_mul_vBasis]
              split_ifs; exacts [dvd_mul_of_dvd_left hp₁X _, dvd_zero _]
        intro m hm
        rw [← sum_coeff_mul_vBasis K u, ← sum_coeff_mul_vBasis K v, Finset.sum_mul, coeff_def,
          map_sum, Finsupp.finsetSum_apply]
        refine Finset.dvd_sum fun m₁ _ ↦ ?_
        rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
        refine Finset.dvd_sum fun m₂ _ ↦ ?_
        rw [← coeff_def]; exact hmul_hom m₁ m₂ _ _ (hu m₁) (hv m₂) m hm
      one_mem' := fun m hm ↦ by
        have h1 : (1 : A1 K) = Polynomial.aeval (h K) (1 : Polynomial K) * vBasis K 0 := by
          rw [vBasis_zero_eq_one, map_one, one_mul]
        rw [h1, coeff_aeval_mul_vBasis]
        split_ifs with h0; exacts [False.elim (by omega), dvd_zero _]
      add_mem' := fun {u v} hu hv m hm ↦ by
        rw [coeff_def, map_add, Finsupp.add_apply, ← coeff_def, ← coeff_def]
        exact dvd_add (hu m hm) (hv m hm)
      zero_mem' := fun m _ ↦ by rw [coeff_zero_eq]; exact dvd_zero _
      algebraMap_mem' := fun c m hm ↦ by
        have hc : algebraMap K (A1 K) c =
            Polynomial.aeval (h K) (Polynomial.C c) * vBasis K 0 := by
          rw [vBasis_zero_eq_one, mul_one, Polynomial.aeval_C]
        rw [hc, coeff_aeval_mul_vBasis]
        split_ifs with h0; exacts [False.elim (by omega), dvd_zero _] }
  constructor
  · intro hw
    have hle : R2 K ≤ S := by
      rw [R2_def]; refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl | rfl | rfl)
      · intro m _
        have h2 : h K * d K ^ 2 = Polynomial.aeval (h K) (Polynomial.X : Polynomial K) *
            vBasis K (-((1 + 1 : ℕ) : ℤ)) := by rw [vBasis_neg_nat, Polynomial.aeval_X]
        rw [h2, coeff_aeval_mul_vBasis]; split_ifs; exacts [dvd_rfl, dvd_zero _]
      · intro m _
        have h1 : h K * d K = Polynomial.aeval (h K) (Polynomial.X : Polynomial K) *
            vBasis K (-((0 + 1 : ℕ) : ℤ)) := by rw [vBasis_neg_nat, pow_one, Polynomial.aeval_X]
        rw [h1, coeff_aeval_mul_vBasis]; split_ifs; exacts [dvd_rfl, dvd_zero _]
      · intro m hm
        have h0 : h K = Polynomial.aeval (h K) (Polynomial.X : Polynomial K) * vBasis K 0 := by
          rw [vBasis_zero_eq_one, mul_one, Polynomial.aeval_X]
        rw [h0, coeff_aeval_mul_vBasis]
        split_ifs with hEq; exacts [False.elim (by omega), dvd_zero _]
      · intro m hm
        have hx : x K = Polynomial.aeval (h K) (1 : Polynomial K) * vBasis K 1 := by
          have hv1 : vBasis K 1 = x K := by simpa using vBasis_ofNat K 1
          rw [hv1, map_one, one_mul]
        rw [hx, coeff_aeval_mul_vBasis]
        split_ifs with hEq; exacts [False.elim (by omega), dvd_zero _]
    exact hle hw
  · intro hdvd
    rw [← sum_coeff_mul_vBasis K w]
    refine (R2 K).sum_mem fun m _ ↦ ?_
    by_cases hm : 0 ≤ m
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
      rw [vBasis_ofNat]
      have hp : Polynomial.aeval (h K) (coeff K (k : ℤ) w) ∈ R2 K := by
        have heq : (R2 K).val.comp (Polynomial.aeval (hR2 K)) = Polynomial.aeval (h K) :=
          Polynomial.algHom_ext (by simp [hR2])
        rw [← AlgHom.congr_fun heq _]; exact (Polynomial.aeval (hR2 K) _).2
      exact (R2 K).mul_mem hp ((R2 K).pow_mem (mem_R2_x K) k)
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
      obtain ⟨q, hq⟩ := hdvd (-((k + 1 : ℕ) : ℤ)) (by omega)
      rw [vBasis_neg_nat, hq, mul_comm]; exact aeval_h_mul_d_pow_mem_R2 q (k + 1)

private theorem comm_d_pow_x (K : Type*) [CommRing K] (i : ℕ) :
    d K ^ (i + 1) * x K - x K * d K ^ (i + 1) = ((i + 1 : ℕ) : K) • d K ^ i := by
  have hdx1 : d K * x K - x K * d K = 1 := by
    rw [d_mul_x, ← h_eq_x_mul_d, add_sub_cancel_left]
  induction i with
  | zero => simpa using hdx1
  | succ i ih =>
    have hid : d K ^ (i + 2) * x K - x K * d K ^ (i + 2) =
        d K * (d K ^ (i + 1) * x K - x K * d K ^ (i + 1)) +
          (d K * x K - x K * d K) * d K ^ (i + 1) := by
      rw [pow_succ' (d K) (i + 1)]; simp only [mul_sub, sub_mul, mul_assoc]; abel
    rw [hid, ih, hdx1, one_mul, mul_smul_comm, ← pow_succ', Nat.cast_succ (i + 1), add_smul,
      one_smul]

/-- Over a field `K` of characteristic zero, $R_2$ is a maximal $K$-subalgebra of the first Weyl
algebra $A_1$. -/
theorem R2_isMaximal_subalgebra {K : Type*} [Field K] [CharZero K] :
    ∀ A : Subalgebra K (A1 K), R2 K < A → A = ⊤ := by
  intro A hR2A
  obtain ⟨w, hwA, hwR2⟩ : ∃ w ∈ A, w ∉ R2 K := by by_contra! hle; exact hR2A.not_ge hle
  have hex_m : ∃ m : ℤ, m < 0 ∧ ¬ Polynomial.X ∣ coeff K m w := by
    by_contra! hall; exact hwR2 ((mem_R2_iff w).mpr hall)
  obtain ⟨m, hmneg, hndvd⟩ := hex_m
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -((i + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
  have hWh : ∀ u ∈ A.toSubmodule, h K * u - u * h K ∈ A.toSubmodule := fun u hu ↦
    A.sub_mem (A.mul_mem (hR2A.le (mem_R2_h K)) hu) (A.mul_mem hu (hR2A.le (mem_R2_h K)))
  have hhom : Polynomial.aeval (h K) (coeff K (-((i + 1 : ℕ) : ℤ)) w) * d K ^ (i + 1) ∈ A := by
    have h0 := mem_of_ad_h_invariant hWh hwA (-((i + 1 : ℕ) : ℤ))
    rwa [vBasis_neg_nat] at h0
  set p := coeff K (-((i + 1 : ℕ) : ℤ)) w
  have hc0 : p.coeff 0 ≠ 0 := fun h0 ↦ hndvd (Polynomial.X_dvd_iff.mpr h0)
  have htail : Polynomial.aeval (h K) (p.divX * Polynomial.X) * d K ^ (i + 1) ∈ A :=
    hR2A.le (aeval_h_mul_d_pow_mem_R2 p.divX (i + 1))
  have hconst : (p.coeff 0) • d K ^ (i + 1) ∈ A := by
    have hsub := A.sub_mem hhom htail
    have hpeq : p - p.divX * Polynomial.X = Polynomial.C (p.coeff 0) := by
      have h0 := Polynomial.X_mul_divX_add p; rw [mul_comm] at h0
      exact sub_eq_iff_eq_add'.mpr h0.symm
    have heq : Polynomial.aeval (h K) p * d K ^ (i + 1) -
        Polynomial.aeval (h K) (p.divX * Polynomial.X) * d K ^ (i + 1) =
        (p.coeff 0) • d K ^ (i + 1) := by
      rw [← sub_mul, ← map_sub, hpeq, Polynomial.aeval_C, Algebra.smul_def]
    rwa [heq] at hsub
  have hdi : d K ^ (i + 1) ∈ A := by
    simpa [inv_smul_smul₀ hc0] using A.smul_mem hconst (p.coeff 0)⁻¹
  have hd_mem : d K ∈ A := by
    have hdesc : ∀ n : ℕ, d K ^ (n + 1) ∈ A → d K ∈ A := fun n ↦ by
      induction n with
      | zero => intro h1; simpa using h1
      | succ n ih =>
        intro hn2
        have hcomm : d K ^ (n + 2) * x K - x K * d K ^ (n + 2) ∈ A :=
          A.sub_mem (A.mul_mem hn2 (hR2A.le (mem_R2_x K))) (A.mul_mem (hR2A.le (mem_R2_x K)) hn2)
        rw [comm_d_pow_x] at hcomm
        have hne : ((n + 1 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hinv := A.smul_mem hcomm ((n + 1 + 1 : ℕ) : K)⁻¹
        rw [inv_smul_smul₀ hne] at hinv; exact ih hinv
    exact hdesc i hdi
  rw [eq_top_iff]; intro u _
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective K (WeylAlgebra.Rel K Unit) u
  have hall : ∀ g : FreeAlgebra K (Unit ⊕ Unit),
      RingQuot.mkAlgHom K (WeylAlgebra.Rel K Unit) g ∈ A := fun g ↦ by
    induction g with
    | grade0 c => rw [AlgHom.commutes]; exact A.algebraMap_mem c
    | grade1 s => rcases s with ⟨⟩ | ⟨⟩; exacts [hR2A.le (mem_R2_x K), hd_mem]
    | add _ _ ih₁ ih₂ => rw [map_add]; exact A.add_mem ih₁ ih₂
    | mul _ _ ih₁ ih₂ => rw [map_mul]; exact A.mul_mem ih₁ ih₂
  exact hall f

/-- Over a field `K` of characteristic zero, $\mathfrak{m}_2 = (h) = \ker(\varepsilon_2)$. -/
theorem idealM2_eq_ker_augR2 {K : Type*} [Field K] [CharZero K] :
    idealM2 K = TwoSidedIdeal.ker (augR2 K) := by
  refine le_antisymm ?_ (ker_le_of_adjoin_gens (R2_def K) ?_ ?_)
  · rw [idealM2, TwoSidedIdeal.span_le]; rintro _ rfl; simp [TwoSidedIdeal.mem_ker, hR2]
  · rintro _ (rfl | rfl | rfl | rfl)
    · have hcomm : hR2 K * hd2R2 K - hd2R2 K * hR2 K = (-2 : K) • hd2R2 K := Subtype.ext <| by
        change h K * (h K * d K ^ 2) - (h K * d K ^ 2) * h K = (-2 : K) • (h K * d K ^ 2)
        have hv : vBasis K (-(2 : ℤ)) = d K ^ 2 := by simpa using vBasis_neg_succ K 1
        have had := ad_h_vBasis K (-(2 : ℤ)); rw [hv] at had
        calc h K * (h K * d K ^ 2) - (h K * d K ^ 2) * h K
            = h K * (h K * d K ^ 2 - d K ^ 2 * h K) := by rw [mul_sub, mul_assoc]
          _ = h K * (((-(2 : ℤ) : ℤ) : K) • d K ^ 2) := by rw [had]
          _ = (-2 : K) • (h K * d K ^ 2) := by rw [mul_smul_comm]; norm_num
      have hmem : (-2 : K) • hd2R2 K ∈ idealM2 K := by
        rw [← hcomm]
        exact (idealM2 K).sub_mem ((idealM2 K).mul_mem_right _ _ (TwoSidedIdeal.subset_span rfl))
          ((idealM2 K).mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl))
      have hne : (-2 : K) ≠ 0 := neg_ne_zero.mpr two_ne_zero
      have hmul := (idealM2 K).mul_mem_left (algebraMap K (R2 K) (-2 : K)⁻¹) _ hmem
      rw [← Algebra.smul_def, inv_smul_smul₀ hne] at hmul; exact hmul
    · have h1 : hdR2 K = hdR2 K * hR2 K - hR2 K * hdR2 K := Subtype.ext <| by
        change h K * d K = (h K * d K) * h K - h K * (h K * d K)
        rw [mul_assoc (h K) (d K) (h K), d_mul_h, mul_add, ← mul_assoc, add_sub_cancel_left]
      change hdR2 K ∈ idealM2 K; rw [h1]
      exact (idealM2 K).sub_mem ((idealM2 K).mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl))
        ((idealM2 K).mul_mem_right _ _ (TwoSidedIdeal.subset_span rfl))
    · exact TwoSidedIdeal.subset_span rfl
    · have hx : xR2 K = hR2 K * xR2 K - xR2 K * hR2 K := Subtype.ext (h_mul_x_sub K).symm
      change xR2 K ∈ idealM2 K; rw [hx]
      exact (idealM2 K).sub_mem ((idealM2 K).mul_mem_right _ _ (TwoSidedIdeal.subset_span rfl))
        ((idealM2 K).mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl))
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [augR2_hd2 K, augR2_hd K, augR2_h K, augR2_x K]

/-- Graded membership criterion for $\mathfrak{m}_2 \triangleleft R_2$: an element $u \in R_2$
belongs to $\mathfrak{m}_2$ if and only if the constant term of its degree-$0$ $K[h]$-coefficient
vanishes, matching
$\mathfrak{m}_2 = \bigoplus_{i \ge 1} K[h] h \partial^i \oplus h K[h] \oplus \bigoplus_{i \ge 1}
K[h] x^i$. -/
theorem mem_idealM2_iff {K : Type*} [Field K] [CharZero K] (u : R2 K) :
    u ∈ idealM2 K ↔ (coeff K 0 u.1).coeff 0 = 0 := by
  have hvalR2 : ∀ p : Polynomial K,
      (Polynomial.aeval (hR2 K) p : A1 K) = Polynomial.aeval (h K) p := fun p ↦
    AlgHom.congr_fun (Polynomial.algHom_ext
      (f := (R2 K).val.comp (Polynomial.aeval (hR2 K)))
      (g := Polynomial.aeval (h K)) (by simp [hR2])) p
  have haug_eq : augR2 K u = (coeff K 0 u.1).coeff 0 := by
    have haeval_aug : ∀ p : Polynomial K, augR2 K (Polynomial.aeval (hR2 K) p) = p.coeff 0 := by
      intro p; induction p using Polynomial.induction_on with
      | C c => simp
      | add _ _ hp hq => simp [map_add, hp, hq]
      | monomial n c _ =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul, Polynomial.aeval_X,
          show augR2 K (hR2 K) = 0 from augR2_h K, mul_zero]; simp
    have hterm : ∀ m : ℤ, ∀ hm : Polynomial.aeval (h K) (coeff K m u.1) * vBasis K m ∈ R2 K,
        augR2 K ⟨Polynomial.aeval (h K) (coeff K m u.1) * vBasis K m, hm⟩ =
          if m = 0 then (coeff K 0 u.1).coeff 0 else 0 := fun m hm ↦ by
      by_cases hm0 : m = 0
      · subst hm0
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
        have heq : (⟨Polynomial.aeval (h K) (coeff K 0 u.1) * vBasis K 0, hm⟩ : R2 K) =
            Polynomial.aeval (hR2 K) (coeff K 0 u.1) := Subtype.ext <| by
          change Polynomial.aeval (h K) (coeff K 0 u.1) * vBasis K 0 =
            (Polynomial.aeval (hR2 K) (coeff K 0 u.1) : A1 K)
          rw [vBasis_zero_eq_one, mul_one, hvalR2]
        rw [heq, haeval_aug]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm0 h))]
        by_cases hpos : 0 ≤ m
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨m.toNat - 1, by omega⟩
          have heq : (⟨Polynomial.aeval (h K) (coeff K ((k + 1 : ℕ) : ℤ) u.1) *
              vBasis K ((k + 1 : ℕ) : ℤ), hm⟩ : R2 K) =
              Polynomial.aeval (hR2 K) (coeff K ((k + 1 : ℕ) : ℤ) u.1) * xR2 K ^ (k + 1) :=
            Subtype.ext <| by
              change Polynomial.aeval (h K) (coeff K ((k + 1 : ℕ) : ℤ) u.1) *
                  vBasis K ((k + 1 : ℕ) : ℤ) =
                (Polynomial.aeval (hR2 K) (coeff K ((k + 1 : ℕ) : ℤ) u.1) : A1 K) * x K ^ (k + 1)
              rw [vBasis_ofNat, hvalR2]
          rw [heq, map_mul, map_pow, show augR2 K (xR2 K) = 0 from augR2_x K,
            zero_pow (Nat.succ_ne_zero k), mul_zero]
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
          obtain ⟨q, hq⟩ := (mem_R2_iff u.1).mp u.2 (-((k + 1 : ℕ) : ℤ)) (by omega)
          have hmem_hd : h K * d K ^ (k + 1) ∈ R2 K := h_mul_d_pow_mem_R2 (k + 1)
          have heq : (⟨Polynomial.aeval (h K) (coeff K (-((k + 1 : ℕ) : ℤ)) u.1) *
              vBasis K (-((k + 1 : ℕ) : ℤ)), hm⟩ : R2 K) =
              Polynomial.aeval (hR2 K) q * ⟨h K * d K ^ (k + 1), hmem_hd⟩ := Subtype.ext <| by
            change Polynomial.aeval (h K) (coeff K (-((k + 1 : ℕ) : ℤ)) u.1) *
                vBasis K (-((k + 1 : ℕ) : ℤ)) =
              (Polynomial.aeval (hR2 K) q : A1 K) * (h K * d K ^ (k + 1))
            rw [hvalR2, vBasis_neg_nat, hq, mul_comm, map_mul, Polynomial.aeval_X, mul_assoc]
          have haug_hd : augR2 K ⟨h K * d K ^ (k + 1), hmem_hd⟩ = 0 := by
            have hcomm : hR2 K * ⟨h K * d K ^ (k + 1), hmem_hd⟩ -
                ⟨h K * d K ^ (k + 1), hmem_hd⟩ * hR2 K =
                (-((k + 1 : ℕ) : K)) • ⟨h K * d K ^ (k + 1), hmem_hd⟩ := Subtype.ext <| by
              change h K * (h K * d K ^ (k + 1)) - (h K * d K ^ (k + 1)) * h K =
                (-((k + 1 : ℕ) : K)) • (h K * d K ^ (k + 1))
              have had := ad_h_vBasis K (-((k + 1 : ℕ) : ℤ))
              rw [vBasis_neg_nat, Int.cast_neg, Int.cast_natCast] at had
              rw [mul_assoc, ← mul_sub, had, mul_smul_comm]
            have h0 := congrArg (augR2 K) hcomm
            simp only [map_sub, map_mul, map_smul, show augR2 K (hR2 K) = 0 from augR2_h K,
              zero_mul, mul_zero, sub_self, smul_eq_mul] at h0
            have hne : (-((k + 1 : ℕ) : K)) ≠ 0 :=
              neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
            exact (mul_eq_zero.mp h0.symm).resolve_left hne
          rw [heq, map_mul, haug_hd, mul_zero]
    have hWh : ∀ w ∈ (R2 K).toSubmodule, h K * w - w * h K ∈ (R2 K).toSubmodule := fun w hw ↦
      (R2 K).sub_mem ((R2 K).mul_mem (mem_R2_h K) hw) ((R2 K).mul_mem hw (mem_R2_h K))
    have hmem_all : ∀ m : ℤ, Polynomial.aeval (h K) (coeff K m u.1) * vBasis K m ∈ R2 K :=
      fun m ↦ mem_of_ad_h_invariant hWh u.2 m
    have hu_eq : u = ∑ m ∈ ((pbwEquiv K).symm u.1).support,
        (⟨Polynomial.aeval (h K) (coeff K m u.1) * vBasis K m, hmem_all m⟩ : R2 K) :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (sum_coeff_mul_vBasis K u.1).symm)
    conv_lhs => rw [hu_eq, map_sum]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m (hmem_all m), Finset.sum_ite_eq']
    split_ifs with h0
    · rfl
    · have hc0 : coeff K 0 u.1 = 0 := by rw [coeff_def]; exact Finsupp.notMem_support_iff.mp h0
      simp [hc0]
  rw [idealM2_eq_ker_augR2, TwoSidedIdeal.mem_ker, haug_eq]

/-- Direct-sum decomposition $R_2 = K \oplus \mathfrak{m}_2$ as $K$-submodules. -/
theorem isCompl_base_idealM2 {K : Type*} [Field K] [CharZero K] :
    IsCompl (⊥ : Subalgebra K (R2 K)).toSubmodule
      (Submodule.restrictScalars K (idealM2 K).asIdeal) :=
  isCompl_base_of_ker_aug idealM2_eq_ker_augR2

/-- Canonical ring isomorphism $R_2 / \mathfrak{m}_2 \simeq+* K$. -/
noncomputable def quotientM2RingEquiv (K : Type*) [Field K] [CharZero K] :
    (R2 K ⧸ idealM2 K) ≃+* K :=
  (TwoSidedIdeal.quotEquivOfEq idealM2_eq_ker_augR2).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective ((augR2 K).toRingHom : R2 K →ₙ+* K)
      fun c ↦ ⟨algebraMap K (R2 K) c, (augR2 K).commutes c⟩)

/-- Over a field `K` of characteristic zero, $\mathfrak{m}_2$ is a maximal two-sided ideal of
$R_2$. -/
theorem idealM2_isMaximal (K : Type*) [Field K] [CharZero K] : (idealM2 K).IsMaximal :=
  isMaximal_of_ker_surj_field idealM2_eq_ker_augR2

/-- Over a field `K` of characteristic zero, $\mathfrak{m}_2$ is idempotent:
$\mathfrak{m}_2^2 = \mathfrak{m}_2$. -/
theorem idealM2_sq_eq_self (K : Type*) [Field K] [CharZero K] :
    idealM2 K * idealM2 K = idealM2 K := by
  refine le_antisymm TwoSidedIdeal.mul_le_left ?_
  have hhM : hR2 K ∈ idealM2 K := TwoSidedIdeal.subset_span rfl
  have hxM : xR2 K ∈ idealM2 K := by
    rw [idealM2_eq_ker_augR2, TwoSidedIdeal.mem_ker]; exact augR2_x K
  have hhdM : hdR2 K ∈ idealM2 K := by
    rw [idealM2_eq_ker_augR2, TwoSidedIdeal.mem_ker]; exact augR2_hd K
  have hle : TwoSidedIdeal.span {hR2 K} ≤ idealM2 K * idealM2 K := by
    rw [TwoSidedIdeal.span_le]; rintro _ rfl
    have hh : hR2 K = hdR2 K * xR2 K - hR2 K * hR2 K := Subtype.ext <| by
      change h K = (h K * d K) * x K - h K * h K
      rw [mul_assoc, d_mul_x, mul_add, mul_one, add_sub_cancel_left]
    rw [SetLike.mem_coe, hh]
    exact (idealM2 K * idealM2 K).sub_mem (TwoSidedIdeal.mul_mem_mul hhdM hxM)
      (TwoSidedIdeal.mul_mem_mul hhM hhM)
  exact hle

/-- Over a field `K` of characteristic zero, $\mathfrak{m}_2$ is the unique proper nonzero
two-sided ideal of $R_2$. -/
theorem eq_idealM2_of_ne_bot_of_ne_top {K : Type*} [Field K] [CharZero K]
    {I : TwoSidedIdeal (R2 K)} (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) : I = idealM2 K := by
  let ι : R1 K →+* R2 K := (Subalgebra.inclusion (R1_le_R2 K)).toRingHom
  let I₁ : TwoSidedIdeal (R1 K) := I.comap ι
  have hI₁_ne_top : I₁ ≠ ⊤ := fun htop ↦ hItop <| eq_top_iff.mpr fun u _ ↦ by
    have h1 : (1 : R1 K) ∈ I₁ := htop ▸ TwoSidedIdeal.mem_top (R1 K)
    rw [TwoSidedIdeal.mem_comap, map_one] at h1; simpa using I.mul_mem_left u 1 h1
  have hI₁_ne_bot : I₁ ≠ ⊥ := by
    intro hbot
    obtain ⟨u₀, hu₀I, hu₀0⟩ := exists_mem_ne_zero hI0
    obtain ⟨m, hm0⟩ := exists_coeff_ne_zero K (Subtype.coe_ne_coe.mpr hu₀0)
    obtain ⟨hw_hom, hI_hom⟩ := mem_of_ad_h_invariant (idealSubmodule_ad_h (mem_R2_h K) I)
      ⟨u₀.2, hu₀I⟩ m
    by_cases hm : 0 ≤ m
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
      have hmemR1 : Polynomial.aeval (h K) (coeff K (k : ℤ) u₀.1) * vBasis K (k : ℤ) ∈ R1 K := by
        rw [vBasis_ofNat, ← hAlgHomR1_val]
        exact (R1 K).mul_mem (hAlgHomR1 K _).2 ((R1 K).pow_mem (mem_R1_x K) k)
      have h0 : (⟨Polynomial.aeval (h K) (coeff K (k : ℤ) u₀.1) * vBasis K (k : ℤ),
          hmemR1⟩ : R1 K) = 0 := (TwoSidedIdeal.mem_bot (R1 K)).mp (hbot ▸ hI_hom)
      have hc0 := congrArg (coeff K (k : ℤ)) (congrArg Subtype.val h0)
      rw [coeff_aeval_mul_vBasis, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        Subalgebra.coe_zero, coeff_zero_eq] at hc0
      exact hm0 hc0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
      have hprodI : (⟨Polynomial.aeval (h K) (coeff K (-((k + 1 : ℕ) : ℤ)) u₀.1) *
          vBasis K (-((k + 1 : ℕ) : ℤ)), hw_hom⟩ : R2 K) * xR2 K ^ (k + 1) ∈ I :=
        I.mul_mem_right _ _ hI_hom
      let p := coeff K (-((k + 1 : ℕ) : ℤ)) u₀.1 *
        ∏ j ∈ Finset.range (k + 1), (Polynomial.X + ((j + 1 : ℕ) : Polynomial K))
      have hp0 : p ≠ 0 := mul_ne_zero hm0 (risingSuccProd_monic K (k + 1)).ne_zero
      have hprod_eq : ι (hAlgHomR1 K p) =
          (⟨Polynomial.aeval (h K) (coeff K (-((k + 1 : ℕ) : ℤ)) u₀.1) *
            vBasis K (-((k + 1 : ℕ) : ℤ)), hw_hom⟩ : R2 K) * xR2 K ^ (k + 1) := Subtype.ext <| by
        change (hAlgHomR1 K p : A1 K) =
          (Polynomial.aeval (h K) (coeff K (-((k + 1 : ℕ) : ℤ)) u₀.1) *
            vBasis K (-((k + 1 : ℕ) : ℤ))) * x K ^ (k + 1)
        rw [hAlgHomR1_val, vBasis_neg_nat, mul_assoc, d_pow_mul_x_pow_eq, ← map_mul]
      have hmemI₁ : hAlgHomR1 K p ∈ I₁ := by rw [TwoSidedIdeal.mem_comap, hprod_eq]; exact hprodI
      have h0 : hAlgHomR1 K p = 0 := (TwoSidedIdeal.mem_bot (R1 K)).mp (hbot ▸ hmemI₁)
      have h0A : Polynomial.aeval (h K) p * vBasis K 0 = 0 := by
        rw [vBasis_zero_eq_one, mul_one, ← hAlgHomR1_val, h0]; rfl
      have hc0 := congrArg (coeff K 0) h0A
      rw [coeff_aeval_mul_vBasis, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        coeff_zero_eq] at hc0
      exact hp0 hc0
  have hI₁_eq : I₁ = idealM1 K := eq_idealM1_of_ne_bot_of_ne_top hI₁_ne_bot hI₁_ne_top
  have hhI₁ : hR1 K ∈ I₁ := by rw [hI₁_eq]; exact TwoSidedIdeal.subset_span (by simp)
  have hhI : hR2 K ∈ I := (TwoSidedIdeal.mem_comap ι).mp hhI₁
  have hM2le : idealM2 K ≤ I := by rw [idealM2, TwoSidedIdeal.span_le]; rintro _ rfl; exact hhI
  exact ((idealM2_isMaximal K).eq_of_le hItop hM2le).symm

/-- Classification of prime two-sided ideals of $R_2$ over a field $K$ of characteristic zero:
$\mathrm{Spec}(R_2) = \{ 0, \mathfrak{m}_2 \}$. -/
theorem isPrime_R2_iff {K : Type*} [Field K] [CharZero K] (P : TwoSidedIdeal (R2 K)) :
    P.IsPrime ↔ P = ⊥ ∨ P = idealM2 K := by
  constructor
  · intro hP; rcases eq_or_ne P ⊥ with rfl | hP0
    exacts [Or.inl rfl, Or.inr (eq_idealM2_of_ne_bot_of_ne_top hP0 hP.ne_top)]
  · rintro (rfl | rfl)
    exacts [TwoSidedIdeal.isPrime_bot, (idealM2_isMaximal K).isPrime]

/-- Explicit description of `TwoSidedIdeal.PrimeSpectrum (R2 K)` over a field `K` of characteristic
zero. -/
theorem primeSpectrum_R2 (K : Type*) [Field K] [CharZero K] :
    Set.range (TwoSidedIdeal.PrimeSpectrum.asTwoSidedIdeal (R := R2 K)) = {⊥, idealM2 K} := by
  ext P; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨Q, hQ⟩ ↦ (isPrime_R2_iff Q.asTwoSidedIdeal).mp Q.isPrime |>.imp (hQ.symm.trans ·)
      (hQ.symm.trans ·), fun h ↦ ⟨⟨P, (isPrime_R2_iff P).mpr h⟩, rfl⟩⟩

/-! ### 4. Strict chain inclusions $K[x] \subsetneq R_0 \subsetneq R_1 \subsetneq R_2 \subsetneq
A_1$ -/

/-- Strict inclusion $K[x] \subsetneq R_0$ over any nontrivial commutative ring `K`. -/
theorem polyXSubalgebra_lt_R0 (K : Type*) [CommRing K] [Nontrivial K] :
    polyXSubalgebra K < R0 K := by
  refine lt_of_le_of_ne (polyXSubalgebra_le_R0 K) fun hEq ↦ ?_
  have hh : h K ∈ polyXSubalgebra K := hEq ▸ mem_R0_h K
  have hcomm : Commute (x K) (h K) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (by rwa [← polyXSubalgebra_def])
      (Commute.refl (x K))
  have hx0 : x K = 0 := by
    have hsub := h_mul_x_sub K; rw [hcomm.symm.eq, sub_self] at hsub; exact hsub.symm
  exact x_ne_zero K hx0

/-- Strict inclusion $R_0 \subsetneq R_1$ over any nontrivial commutative ring `K`. -/
theorem R0_lt_R1 (K : Type*) [CommRing K] [Nontrivial K] : R0 K < R1 K := by
  refine lt_of_le_of_ne (R0_le_R1 K) fun hEq ↦ ?_
  have hy : h K * d K ∈ R0 K := hEq ▸ mem_R1_y K
  have hc0 := (mem_R0_iff K (h K * d K)).mp hy (-1) (by omega)
  have hv : h K * d K = Polynomial.aeval (h K) (Polynomial.X : Polynomial K) *
      vBasis K (-(1 : ℤ)) := by
    have h1 : vBasis K (-(1 : ℤ)) = d K := by simpa using vBasis_neg_succ K 0
    rw [h1, Polynomial.aeval_X]
  rw [hv, coeff_aeval_mul_vBasis, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))] at hc0
  exact Polynomial.X_ne_zero hc0

/-- Strict inclusion $R_1 \subsetneq R_2$ over any nontrivial commutative ring `K`. -/
theorem R1_lt_R2 (K : Type*) [CommRing K] [Nontrivial K] : R1 K < R2 K := by
  refine lt_of_le_of_ne (R1_le_R2 K) fun hEq ↦ ?_
  have hhd2 : h K * d K ^ 2 ∈ R1 K := hEq ▸ mem_R2_hd2 K
  have hdvd := (mem_R1_iff K (h K * d K ^ 2)).mp hhd2 2 (by omega)
  have hv : h K * d K ^ 2 = Polynomial.aeval (h K) (Polynomial.X : Polynomial K) *
      vBasis K (-((2 : ℕ) : ℤ)) := by
    have h2 : vBasis K (-((2 : ℕ) : ℤ)) = d K ^ 2 := vBasis_neg_nat K 1
    rw [h2, Polynomial.aeval_X]
  rw [hv, coeff_aeval_mul_vBasis, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))] at hdvd
  have hprod : ∏ j ∈ Finset.range 2, (Polynomial.X + (j : Polynomial K)) =
      Polynomial.X * (Polynomial.X + 1) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; simp
  rw [hprod] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have h1 : (Polynomial.X : Polynomial K) * 1 = Polynomial.X * ((Polynomial.X + 1) * q) := by
    calc (Polynomial.X : Polynomial K) * 1 = Polynomial.X := mul_one _
      _ = Polynomial.X * (Polynomial.X + 1) * q := hq
      _ = Polynomial.X * ((Polynomial.X + 1) * q) := by ring
  have hcancel : (1 : Polynomial K) = (Polynomial.X + 1) * q :=
    (Polynomial.monic_X (R := K)).isRegular.left h1
  have heval := congrArg (Polynomial.eval (-1 : K)) hcancel
  simp at heval

/-- Strict inclusion $R_2 \subsetneq A_1$ over any field `K` of characteristic zero. -/
theorem R2_lt_top (K : Type*) [Field K] [CharZero K] : R2 K < ⊤ := by
  refine lt_of_le_of_ne le_top fun hEq ↦ ?_
  have hd : d K ∈ R2 K := hEq ▸ (Algebra.mem_top (R := K) (x := d K))
  have hdvd := (mem_R2_iff (d K)).mp hd (-1) (by omega)
  have hv : d K = Polynomial.aeval (h K) (1 : Polynomial K) * vBasis K (-(1 : ℤ)) := by
    have h1 : vBasis K (-(1 : ℤ)) = d K := by simpa using vBasis_neg_succ K 0
    rw [h1, map_one, one_mul]
  rw [hv, coeff_aeval_mul_vBasis, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))] at hdvd
  have heval := Polynomial.X_dvd_iff.mp hdvd
  simp at heval

end FirstWeylSubalgebras

end Papers.arxiv_2406_07569
