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

public import Papers.arxiv_2406_07569.GeneralizedWeyl
public import Papers.arxiv_2406_07569.Localization
public import Papers.arxiv_2406_07569.LocallyNilpotent

import PaperLib.Algebra.OreExtension.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Subalgebras $K[x] \subset R_0 \subset R_1 \subset R_2 \subset A_1$ of the First Weyl Algebra

This module formalizes under standard Lean axioms Parts 1 and 2 of Proposition 2.4
(`\label{A25Dec19}`) of Bavula (arXiv:2406.07569) (with Parts 3 and 4 in
`FirstWeylSubalgebrasR1R2.lean`), establishing the structural, ideal-theoretic, and spectral
properties of the subalgebra chain $K[x] \subset R_0 \subset R_1 \subset R_2 \subset A_1$ inside
the first Weyl algebra $A_1 = K\langle x, \partial \rangle$ over a field $K$ of characteristic
zero:

- Part 1: $R_0$, $R_1$, $R_2$ are non-simple, $\Delta$-locally nilpotent algebras where
  $\Delta = \{ \mathrm{ad}_a \mid a \in K[x] \}$.
- Part 2: $R_0 \simeq K[h][x; \sigma]$ is a skew polynomial ring with $\sigma(h) = h - 1$, $x$
  is a normal element, and
  $\mathrm{Spec}(R_0) = \{ 0,\; (x),\; (x, p) \mid p \in \mathrm{Irr}_1(K[h]) \}$.
- Carriers and bridges (`R1`, `R2`, `augR2`, `pbwEquiv`, `coeff`) used in Parts 3 and 4
  (`FirstWeylSubalgebrasR1R2.lean`).

## Source correspondence

- `main.tex` Proposition 2.4 (`\label{A25Dec19}`, lines 1480–1528).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_07569

namespace FirstWeylSubalgebras

/-! ### 1. Chain $K[x] \subset R_0 \subset R_1 \subset R_2 \subset A_1$ and $\mathbb{Z}$-grading -/

/-- Shorthand for the first Weyl algebra $A_1 = K\langle x, \partial \rangle$. -/
abbrev A1 (K : Type*) [CommRing K] : Type _ := WeylAlgebra K Unit
/-- Coordinate generator $x \in A_1$. -/
@[expose] def x (K : Type*) [CommRing K] : A1 K := WeylAlgebra.X K ()
/-- Differential generator $\partial \in A_1$. -/
@[expose] def d (K : Type*) [CommRing K] : A1 K := WeylAlgebra.D K ()
/-- Euler element $h = x \partial \in A_1$. -/
@[expose] def h (K : Type*) [CommRing K] : A1 K := x K * d K

/-- Polynomial subalgebra $K[x] \subseteq A_1$. -/
def polyXSubalgebra (K : Type*) [CommRing K] : Subalgebra K (A1 K) := Algebra.adjoin K {x K}
/-- Unfolding lemma for `polyXSubalgebra`. -/
theorem polyXSubalgebra_def (K : Type*) [CommRing K] :
    polyXSubalgebra K = Algebra.adjoin K {x K} := by rfl
/-- Subalgebra $R_0 = K\langle h, x \rangle \subseteq A_1$. -/
def R0 (K : Type*) [CommRing K] : Subalgebra K (A1 K) := Algebra.adjoin K {h K, x K}
/-- Unfolding lemma for `R0`. -/
theorem R0_def (K : Type*) [CommRing K] : R0 K = Algebra.adjoin K {h K, x K} := by rfl
/-- Subalgebra $R_1 = K\langle h\partial, h, x \rangle \subseteq A_1$. -/
def R1 (K : Type*) [CommRing K] : Subalgebra K (A1 K) := Algebra.adjoin K {h K * d K, h K, x K}
/-- Unfolding lemma for `R1`. -/
theorem R1_def (K : Type*) [CommRing K] : R1 K = Algebra.adjoin K {h K * d K, h K, x K} := by rfl
/-- Subalgebra $R_2 = K\langle h\partial^2, h\partial, h, x \rangle \subseteq A_1$. -/
def R2 (K : Type*) [CommRing K] : Subalgebra K (A1 K) :=
  Algebra.adjoin K {h K * d K ^ 2, h K * d K, h K, x K}
/-- Unfolding lemma for `R2`. -/
theorem R2_def (K : Type*) [CommRing K] :
    R2 K = Algebra.adjoin K {h K * d K ^ 2, h K * d K, h K, x K} := by rfl

/-- Inclusion $K[x] \subseteq R_0$. -/
theorem polyXSubalgebra_le_R0 (K : Type*) [CommRing K] : polyXSubalgebra K ≤ R0 K :=
  Algebra.adjoin_mono (by intro u hu; simp_all)
/-- Inclusion $R_0 \subseteq R_1$. -/
theorem R0_le_R1 (K : Type*) [CommRing K] : R0 K ≤ R1 K :=
  Algebra.adjoin_mono (by intro u hu; simp_all)
/-- Inclusion $R_1 \subseteq R_2$. -/
theorem R1_le_R2 (K : Type*) [CommRing K] : R1 K ≤ R2 K :=
  Algebra.adjoin_mono (by intro u hu; simp_all)

theorem mem_R0_x (K : Type*) [CommRing K] : x K ∈ R0 K := Algebra.subset_adjoin (by simp)
theorem mem_R0_h (K : Type*) [CommRing K] : h K ∈ R0 K := Algebra.subset_adjoin (by simp)
theorem mem_R1_x (K : Type*) [CommRing K] : x K ∈ R1 K := R0_le_R1 K (mem_R0_x K)
theorem mem_R1_h (K : Type*) [CommRing K] : h K ∈ R1 K := R0_le_R1 K (mem_R0_h K)
theorem mem_R1_y (K : Type*) [CommRing K] : h K * d K ∈ R1 K :=
  Algebra.subset_adjoin (by simp)
theorem mem_R2_x (K : Type*) [CommRing K] : x K ∈ R2 K := R1_le_R2 K (mem_R1_x K)
theorem mem_R2_h (K : Type*) [CommRing K] : h K ∈ R2 K := R1_le_R2 K (mem_R1_h K)
theorem mem_R2_hd (K : Type*) [CommRing K] : h K * d K ∈ R2 K := R1_le_R2 K (mem_R1_y K)
theorem mem_R2_hd2 (K : Type*) [CommRing K] : h K * d K ^ 2 ∈ R2 K :=
  Algebra.subset_adjoin (by simp)

/-- Signed generator power $v_m \in A_1$, equal to $x^m$ ($m \ge 0$) or $\partial^{-m}$ ($m < 0$).
-/
def vBasis (K : Type*) [CommRing K] (m : ℤ) : A1 K :=
  if 0 ≤ m then x K ^ m.toNat else d K ^ (-m).toNat

/-- Unfolding lemma for `vBasis`. -/
theorem vBasis_def (K : Type*) [CommRing K] (m : ℤ) :
    vBasis K m = if 0 ≤ m then x K ^ m.toNat else d K ^ (-m).toNat := by rfl

/-- Evaluation of `vBasis` on non-negative integer degrees. -/
@[simp] theorem vBasis_ofNat (K : Type*) [CommRing K] (n : ℕ) :
    vBasis K (n : ℤ) = x K ^ n := by simp [vBasis]

/-- Evaluation of `vBasis` on strictly negative integer degrees. -/
theorem vBasis_neg_succ (K : Type*) [CommRing K] (n : ℕ) :
    vBasis K (-(n + 1 : ℤ)) = d K ^ (n + 1) := by
  have hneg : ¬ (0 : ℤ) ≤ -(n + 1 : ℤ) := by omega
  dsimp only [vBasis]; rw [ite_eq_right hneg]; simp

/-- $\mathbb{Z}$-graded PBW $K$-linear equivalence `(ℤ →₀ Polynomial K) ≃ₗ[K] A1 K` induced by
`firstWeylAlgebraGWA1AlgEquiv` and `GWA1.pbwLinearEquiv`. -/
noncomputable def pbwEquiv (K : Type*) [CommRing K] : (ℤ →₀ Polynomial K) ≃ₗ[K] A1 K :=
  (GWA1.pbwLinearEquiv (K := K) (σ := polyShiftSubOne K)
    (Subring.mem_center_iff.mpr fun p ↦ mul_comm p (Polynomial.X + 1))).trans
    (firstWeylAlgebraGWA1AlgEquiv K).symm.toLinearEquiv

/-- Evaluation of `pbwEquiv` on `Finsupp.single m p`. -/
@[simp, grind =] theorem pbwEquiv_single (K : Type*) [CommRing K] (m : ℤ) (p : Polynomial K) :
    pbwEquiv K (Finsupp.single m p) = Polynomial.aeval (h K) p * vBasis K m := by
  have hv : (firstWeylAlgebraGWA1AlgEquiv K).symm (GWA1.v₁ m) = vBasis K m := by
    by_cases hm : 0 ≤ m
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
      rw [GWA1.v₁_ofNat, map_pow, ← firstWeylAlgebraGWA1AlgEquiv_X K, AlgEquiv.symm_apply_apply]
      simp [vBasis, x]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
      have hk : k ≠ 0 := fun h0 ↦ hm (by simp [h0])
      rw [GWA1.v₁_neg_ofNat, map_pow, ← firstWeylAlgebraGWA1AlgEquiv_D K, AlgEquiv.symm_apply_apply]
      dsimp only [vBasis, d]
      rw [ite_eq_right hm]; simp
  simp [pbwEquiv, GWA1.pbwLinearEquiv_single, map_mul, firstWeylAlgebraGWA1AlgEquiv_symm_ιD, h, x,
    d, hv]

/-- Homogeneous degree-$m$ polynomial coefficient of $w \in A_1$ in $K[h]$. -/
noncomputable def coeff (K : Type*) [CommRing K] (m : ℤ) (w : A1 K) : Polynomial K :=
  (pbwEquiv K).symm w m

/-- Unfolding lemma for `coeff`. -/
theorem coeff_def (K : Type*) [CommRing K] (m : ℤ) (w : A1 K) :
    coeff K m w = (pbwEquiv K).symm w m := by rfl

/-- Coefficient extraction on homogeneous PBW terms. -/
@[simp] theorem coeff_aeval_mul_vBasis (K : Type*) [CommRing K] (m m' : ℤ)
    (p : Polynomial K) :
    coeff K m (Polynomial.aeval (h K) p * vBasis K m') = if m' = m then p else 0 := by
  rw [coeff, ← pbwEquiv_single, LinearEquiv.symm_apply_apply, Finsupp.single_apply]

/-- PBW expansion of an element of $A_1$ in terms of its homogeneous coefficients. -/
theorem sum_coeff_mul_vBasis (K : Type*) [CommRing K] (w : A1 K) :
    ∑ m ∈ ((pbwEquiv K).symm w).support, Polynomial.aeval (h K) (coeff K m w) * vBasis K m = w := by
  conv_rhs => rw [← (pbwEquiv K).apply_symm_apply w, ← Finsupp.sum_single ((pbwEquiv K).symm w)]
  rw [Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pbwEquiv_single]; rfl

/-- Weyl commutation identity $\partial x = h + 1$. -/
theorem d_mul_x (K : Type*) [CommRing K] : d K * x K = h K + 1 :=
  WeylAlgebra.D_mul_X_self ()

private theorem commute_aeval_of_shift {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (u h₀ : A) (τ : Polynomial K ≃ₐ[K] Polynomial K)
    (huh : u * h₀ = Polynomial.aeval h₀ (τ Polynomial.X) * u) (p : Polynomial K) :
    u * Polynomial.aeval h₀ p = Polynomial.aeval h₀ (τ p) * u := by
  induction p using Polynomial.induction_on with
  | C k => rw [← Polynomial.algebraMap_eq, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes,
      Algebra.commutes]
  | add _ _ hp hq => simp [map_add, mul_add, add_mul, hp, hq]
  | monomial m c ih =>
    have hstep : Polynomial.C c * Polynomial.X ^ (m + 1) =
        (Polynomial.C c * Polynomial.X ^ m) * Polynomial.X := by rw [pow_succ, ← mul_assoc]
    rw [hstep, map_mul (Polynomial.aeval h₀) _ Polynomial.X, map_mul τ _ Polynomial.X,
      map_mul (Polynomial.aeval h₀) (τ _) (τ Polynomial.X), ← mul_assoc, ih, Polynomial.aeval_X,
      mul_assoc, huh, ← mul_assoc]

/-- Commutation relation $x \cdot p(h) = p(h - 1) \cdot x$ in $A_1$. -/
theorem x_mul_aeval_h (K : Type*) [CommRing K] (p : Polynomial K) :
    x K * Polynomial.aeval (h K) p = Polynomial.aeval (h K) (polyShiftSubOne K p) * x K := by
  refine commute_aeval_of_shift (x K) (h K) (polyShiftSubOne K) ?_ p
  simp only [polyShiftSubOne_X, map_sub, map_one, Polynomial.aeval_X, sub_mul, one_mul]
  rw [h, mul_assoc, d_mul_x, mul_add, mul_one, h, add_sub_cancel_right]

/-- Commutation relation $\partial \cdot p(h) = p(h + 1) \cdot \partial$ in $A_1$. -/
theorem d_mul_aeval_h (K : Type*) [CommRing K] (p : Polynomial K) :
    d K * Polynomial.aeval (h K) p = Polynomial.aeval (h K) ((polyShiftSubOne K).symm p) * d K := by
  refine commute_aeval_of_shift (d K) (h K) (polyShiftSubOne K).symm ?_ p
  simp only [polyShiftSubOne_symm_X, map_add, map_one, Polynomial.aeval_X, h, ← mul_assoc, d_mul_x]

/-- Eigenvector identity $[h, v_m] = m \cdot v_m$ in $A_1$. -/
theorem ad_h_vBasis (K : Type*) [CommRing K] (m : ℤ) :
    h K * vBasis K m - vBasis K m * h K = (m : K) • vBasis K m := by
  have hxh : h K * x K - x K * h K = x K := by
    rw [h, mul_assoc, d_mul_x, mul_add, mul_one, ← h, add_sub_cancel_left]
  have hdh : h K * d K - d K * h K = -d K := by
    have hxd : x K * d K = d K * x K - 1 := eq_sub_of_add_eq (d_mul_x K).symm
    calc h K * d K - d K * h K = (d K * x K - 1) * d K - d K * (x K * d K) := by rw [← hxd]; rfl
      _ = -d K := by rw [sub_mul, one_mul, mul_assoc]; abel
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
    have hv : vBasis K (k : ℤ) = x K ^ k := by simp [vBasis]
    rw [hv, Int.cast_natCast]; clear hm hv
    induction k with
    | zero => simp
    | succ k ih =>
      have hid : h K * x K ^ (k + 1) - x K ^ (k + 1) * h K =
          (h K * x K ^ k - x K ^ k * h K) * x K + x K ^ k * (h K * x K - x K * h K) := by
        rw [pow_succ]; simp only [sub_mul, mul_sub, mul_assoc]; abel
      rw [hid, ih, hxh, smul_mul_assoc, ← pow_succ, Nat.cast_succ, add_smul, one_smul]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hv : vBasis K (-(k : ℤ)) = d K ^ k := by
      dsimp only [vBasis]
      rw [ite_eq_right hm]; simp
    rw [hv, Int.cast_neg, Int.cast_natCast, neg_smul]; clear hm hv
    induction k with
    | zero => simp
    | succ k ih =>
      have hid : h K * d K ^ (k + 1) - d K ^ (k + 1) * h K =
          (h K * d K ^ k - d K ^ k * h K) * d K + d K ^ k * (h K * d K - d K * h K) := by
        rw [pow_succ]; simp only [sub_mul, mul_sub, mul_assoc]; abel
      rw [hid, ih, hdh, neg_mul, smul_mul_assoc, mul_neg, ← pow_succ]
      simp only [← neg_add, Nat.cast_succ, add_smul, one_smul]

/-- Every $\mathrm{ad}_h$-invariant $K$-subspace of $A_1$ in characteristic zero is
$\mathbb{Z}$-graded with respect to the PBW decomposition. -/
theorem mem_of_ad_h_invariant {K : Type*} [Field K] [CharZero K]
    {W : Submodule K (A1 K)} (hW : ∀ u ∈ W, h K * u - u * h K ∈ W)
    {w : A1 K} (hw : w ∈ W) (m : ℤ) :
    Polynomial.aeval (h K) (coeff K m w) * vBasis K m ∈ W := by
  have heig : ∀ (m : ℤ) (p : Polynomial K),
      h K * (Polynomial.aeval (h K) p * vBasis K m) -
        (Polynomial.aeval (h K) p * vBasis K m) * h K =
        (m : K) • (Polynomial.aeval (h K) p * vBasis K m) := fun m p ↦ by
    have hc : h K * Polynomial.aeval (h K) p = Polynomial.aeval (h K) p * h K :=
      commute_aeval_of_shift (h K) (h K) (AlgEquiv.refl) (by simp) p
    calc h K * (Polynomial.aeval (h K) p * vBasis K m) -
          (Polynomial.aeval (h K) p * vBasis K m) * h K
        = Polynomial.aeval (h K) p * (h K * vBasis K m - vBasis K m * h K) := by
          rw [← mul_assoc, hc, mul_assoc, mul_sub, mul_assoc]
      _ = (m : K) • (Polynomial.aeval (h K) p * vBasis K m) := by
          rw [ad_h_vBasis, mul_smul_comm]
  have hvan : ∀ (S : Finset ℤ) (g : ℤ → A1 K),
      (∀ i ∈ S, h K * g i - g i * h K = (i : K) • g i) →
        ∑ i ∈ S, g i ∈ W → ∀ i ∈ S, g i ∈ W := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => intro _ _ _ i hi; exact False.elim (Finset.notMem_empty i hi)
    | insert a S ha ih =>
      intro g hg hsum i hi
      have hcomb : ∑ j ∈ S, ((j : K) - (a : K)) • g j ∈ W := by
        have h1 := W.sub_mem (hW _ hsum) (W.smul_mem (a : K) hsum)
        have heq : h K * (∑ j ∈ insert a S, g j) - (∑ j ∈ insert a S, g j) * h K -
            (a : K) • ∑ j ∈ insert a S, g j = ∑ j ∈ S, ((j : K) - (a : K)) • g j := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum,
            ← Finset.sum_sub_distrib, Finset.sum_insert ha]
          have h0 : h K * g a - g a * h K - (a : K) • g a = 0 := by
            rw [hg a (Finset.mem_insert_self a S), sub_self]
          rw [h0, zero_add]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hg j (Finset.mem_insert_of_mem hj), sub_smul]
        rwa [← heq]
      have hmemS : ∀ j ∈ S, g j ∈ W := fun j hj ↦ by
        have hj' := ih (fun k ↦ ((k : K) - (a : K)) • g k)
          (fun k hk ↦ by
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hg k (Finset.mem_insert_of_mem hk),
              smul_comm]) hcomb j hj
        have hne : ((j : K) - (a : K)) ≠ 0 :=
          sub_ne_zero.mpr (Int.cast_injective.ne fun hjm ↦ ha (hjm ▸ hj))
        simpa [inv_smul_smul₀ hne] using W.smul_mem ((j : K) - (a : K))⁻¹ hj'
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · have hga : g i = (∑ j ∈ insert i S, g j) - ∑ j ∈ S, g j := by
          rw [Finset.sum_insert ha, add_sub_cancel_right]
        rw [hga]; exact W.sub_mem hsum (W.sum_mem hmemS)
      · exact hmemS i hiS
  by_cases hsupp : m ∈ ((pbwEquiv K).symm w).support
  · exact hvan _ (fun j ↦ Polynomial.aeval (h K) (coeff K j w) * vBasis K j)
      (fun j _ ↦ heig j _) (by rwa [sum_coeff_mul_vBasis]) m hsupp
  · have h0 : coeff K m w = 0 := Finsupp.notMem_support_iff.mp hsupp
    simp [h0, W.zero_mem]

/-! ### 2. Proposition 2.4(1): Domains, non-simplicity, and $\Delta$-local nilpotence -/

private noncomputable def fockRep (K : Type*) [CommRing K] :
    A1 K →ₐ[K] Module.End K (Polynomial K) :=
  WeylAlgebra.lift K ⟨(fun _ ↦ LinearMap.mulLeft K Polynomial.X, fun _ ↦ Polynomial.derivative),
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ False.elim (h rfl), fun _ ↦ by
      refine LinearMap.ext fun (p : Polynomial K) ↦ ?_
      change Polynomial.derivative (Polynomial.X * p) =
        Polynomial.X * Polynomial.derivative p + p
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_comm]⟩⟩

private theorem eval_zero_fockRep_R2 (K : Type*) [CommRing K] {u : A1 K} (hu : u ∈ R2 K) :
    ∃ c : K, ∀ p : Polynomial K, (fockRep K u p).eval 0 = c * p.eval 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
  · rintro _ (rfl | rfl | rfl | rfl)
    all_goals exact ⟨0, fun p ↦ by simp [fockRep, h, x, d, mul_apply_eq_comp, pow_two]⟩
  · exact fun c ↦ ⟨c, fun p ↦ by simp [Algebra.smul_def]⟩
  · rintro u₁ u₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, fun p ↦ by simp [hc₁ p, hc₂ p, add_mul]⟩
  · rintro u₁ u₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    exact ⟨c₁ * c₂, fun p ↦ by simp [mul_apply_eq_comp, hc₁ _, hc₂ p, mul_assoc]⟩

/-- Canonical augmentation $K$-algebra homomorphism $\varepsilon_2 : R_2 \to_K K$ sending
$x, h, h\partial, h\partial^2 \mapsto 0$. -/
noncomputable def augR2 (K : Type*) [CommRing K] : R2 K →ₐ[K] K where
  toFun u := (fockRep K u.1 1).eval 0
  map_one' := by simp
  map_mul' u v := by
    obtain ⟨c, hc⟩ := eval_zero_fockRep_R2 K u.2
    have hc1 : c = (fockRep K u.1 1).eval 0 := by simpa using (hc 1).symm
    change (fockRep K (u.1 * v.1) 1).eval 0 =
      (fockRep K u.1 1).eval 0 * (fockRep K v.1 1).eval 0
    rw [map_mul, mul_apply_eq_comp, hc _, hc1]
  map_zero' := by simp
  map_add' u v := by simp
  commutes' k := by simp [Algebra.smul_def]

/-- Augmentation `augR2` annihilates $x$. -/
@[simp] theorem augR2_x (K : Type*) [CommRing K] : augR2 K ⟨x K, mem_R2_x K⟩ = 0 := by
  simp [augR2, fockRep, x]
/-- Augmentation `augR2` annihilates $h$. -/
@[simp] theorem augR2_h (K : Type*) [CommRing K] : augR2 K ⟨h K, mem_R2_h K⟩ = 0 := by
  simp [augR2, fockRep, h, x, d]
/-- Augmentation `augR2` annihilates $h\partial$. -/
@[simp] theorem augR2_hd (K : Type*) [CommRing K] :
    augR2 K ⟨h K * d K, mem_R2_hd K⟩ = 0 := by simp [augR2, fockRep, h, x, d]
/-- Augmentation `augR2` annihilates $h\partial^2$. -/
@[simp] theorem augR2_hd2 (K : Type*) [CommRing K] :
    augR2 K ⟨h K * d K ^ 2, mem_R2_hd2 K⟩ = 0 := by
  simp [augR2, fockRep, h, x, d, pow_two]

/-- The generator $x \in A_1$ is nonzero over any nontrivial ring. -/
theorem x_ne_zero (K : Type*) [CommRing K] [Nontrivial K] : x K ≠ 0 := fun hx0 ↦
  one_ne_zero (α := K) <| by
    have h1 : coeff K 1 (Polynomial.aeval (h K) (1 : Polynomial K) * vBasis K 1) = coeff K 1 0 := by
      congr 1; simp [vBasis, hx0]
    rw [coeff_aeval_mul_vBasis] at h1; simp only [ite_true] at h1
    have h0 : coeff K 1 (0 : A1 K) = 0 := by simp [coeff]
    simpa [h0] using congrArg (fun p : Polynomial K ↦ p.coeff 0) h1

private theorem not_isSimpleRing_of_aug {K R : Type*} [CommRing K] [Nontrivial K] [Ring R]
    [Algebra K R] (ε : R →ₐ[K] K) {r : R} (hr0 : r ≠ 0) (hεr : ε r = 0) : ¬ IsSimpleRing R := by
  intro hS
  rcases IsSimpleRing.simple.eq_bot_or_eq_top (TwoSidedIdeal.ker ε) with hbot | htop
  · exact hr0 ((TwoSidedIdeal.mem_bot (R := R)).mp (hbot ▸ (TwoSidedIdeal.mem_ker ε).mpr hεr))
  · have h1ker : (1 : R) ∈ TwoSidedIdeal.ker ε := by
      rw [htop]; exact TwoSidedIdeal.mem_top R
    exact one_ne_zero (α := K) (by simpa using (TwoSidedIdeal.mem_ker ε).mp h1ker)

/-- Over a nontrivial commutative ring `K`, `R0 K` is not a simple ring. -/
theorem not_isSimpleRing_R0 (K : Type*) [CommRing K] [Nontrivial K] : ¬ IsSimpleRing (R0 K) :=
  not_isSimpleRing_of_aug ((augR2 K).comp (Subalgebra.inclusion ((R0_le_R1 K).trans (R1_le_R2 K))))
    (r := ⟨x K, mem_R0_x K⟩) (Subtype.coe_ne_coe.mp (x_ne_zero K)) (augR2_x K)

/-- Over a nontrivial commutative ring `K`, `R1 K` is not a simple ring. -/
theorem not_isSimpleRing_R1 (K : Type*) [CommRing K] [Nontrivial K] : ¬ IsSimpleRing (R1 K) :=
  not_isSimpleRing_of_aug ((augR2 K).comp (Subalgebra.inclusion (R1_le_R2 K)))
    (r := ⟨x K, mem_R1_x K⟩) (Subtype.coe_ne_coe.mp (x_ne_zero K)) (augR2_x K)

/-- Over a nontrivial commutative ring `K`, `R2 K` is not a simple ring. -/
theorem not_isSimpleRing_R2 (K : Type*) [CommRing K] [Nontrivial K] : ¬ IsSimpleRing (R2 K) :=
  not_isSimpleRing_of_aug (augR2 K) (r := ⟨x K, mem_R2_x K⟩)
    (Subtype.coe_ne_coe.mp (x_ne_zero K)) (augR2_x K)

private noncomputable def diffFiltration (K : Type*) [CommRing K] : ℕ → Submodule K (A1 K)
  | 0 => (polyXSubalgebra K).toSubmodule
  | n + 1 => diffFiltration K n ⊔ Submodule.map (LinearMap.mulRight K (d K)) (diffFiltration K n)

private theorem le_diffFiltration_succ (K : Type*) [CommRing K] (n : ℕ) :
    diffFiltration K n ≤ diffFiltration K (n + 1) := le_sup_left

private theorem x_mul_and_ad_diffFiltration (K : Type*) [CommRing K] :
    ∀ n : ℕ, ∀ w ∈ diffFiltration K n,
      x K * w ∈ diffFiltration K n ∧ w * x K ∈ diffFiltration K n ∧
        (n = 0 → x K * w - w * x K = 0) ∧
        ∀ m, n = m + 1 → x K * w - w * x K ∈ diffFiltration K m := fun n ↦ by
  induction n with
  | zero =>
    intro w hw
    have hcomm : Commute (x K) w :=
      Algebra.commute_of_mem_adjoin_singleton_of_commute hw (Commute.refl (x K))
    exact ⟨(polyXSubalgebra K).mul_mem (Algebra.subset_adjoin rfl) hw,
      (polyXSubalgebra K).mul_mem hw (Algebra.subset_adjoin rfl),
      fun _ ↦ sub_eq_zero.mpr hcomm.eq, fun m hm ↦ by cases hm⟩
  | succ n ih =>
    let P : Submodule K (A1 K) :=
      { carrier := {w : A1 K | x K * w ∈ diffFiltration K (n + 1) ∧
          w * x K ∈ diffFiltration K (n + 1) ∧ x K * w - w * x K ∈ diffFiltration K n}
        add_mem' := fun {u₁ u₂} ⟨hl₁, hr₁, ha₁⟩ ⟨hl₂, hr₂, ha₂⟩ ↦
          ⟨by rw [mul_add]; exact Submodule.add_mem _ hl₁ hl₂,
           by rw [add_mul]; exact Submodule.add_mem _ hr₁ hr₂,
           by have hadd : x K * (u₁ + u₂) - (u₁ + u₂) * x K =
                  (x K * u₁ - u₁ * x K) + (x K * u₂ - u₂ * x K) := by
                simp only [mul_add, add_mul]; abel
              rw [hadd]; exact Submodule.add_mem _ ha₁ ha₂⟩
        zero_mem' := ⟨by simp, by simp, by simp⟩
        smul_mem' := fun c u ⟨hl, hr, ha⟩ ↦
          ⟨by rw [mul_smul_comm]; exact (diffFiltration K (n + 1)).smul_mem c hl,
           by rw [smul_mul_assoc]; exact (diffFiltration K (n + 1)).smul_mem c hr,
           by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
              exact (diffFiltration K n).smul_mem c ha⟩ }
    have hstep : diffFiltration K (n + 1) ≤ P := by
      refine sup_le (fun w hw ↦ ?_) (Submodule.map_le_iff_le_comap.mpr fun u hu ↦ ?_)
      · obtain ⟨hl, hr, h0, hs⟩ := ih w hw
        refine ⟨le_diffFiltration_succ K n hl, le_diffFiltration_succ K n hr, ?_⟩
        rcases eq_or_ne n 0 with rfl | hn
        · rw [h0 rfl]; exact Submodule.zero_mem _
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          exact le_diffFiltration_succ K m (hs m rfl)
      · obtain ⟨hl, hr, h0, hs⟩ := ih u hu
        have hudx : u * d K * x K = u * x K * d K + u := by
          rw [mul_assoc u, d_mul_x, h, mul_add, mul_one, ← mul_assoc]
        have hxud : x K * (u * d K) - u * d K * x K = (x K * u - u * x K) * d K - u := by
          rw [hudx, sub_mul, ← mul_assoc]; abel
        refine ⟨by change x K * (u * d K) ∈ _; rw [← mul_assoc]
                   exact le_sup_right (a := diffFiltration K n) ⟨x K * u, hl, rfl⟩,
          by change u * d K * x K ∈ _; rw [hudx]
             exact Submodule.add_mem _
               (le_sup_right (a := diffFiltration K n) ⟨u * x K, hr, rfl⟩)
               (le_diffFiltration_succ K n hu), ?_⟩
        change x K * (u * d K) - u * d K * x K ∈ _
        rw [hxud]; refine Submodule.sub_mem _ ?_ hu
        rcases eq_or_ne n 0 with rfl | hn
        · rw [h0 rfl, zero_mul]; exact Submodule.zero_mem _
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          exact le_sup_right (a := diffFiltration K m) ⟨x K * u - u * x K, hs m rfl, rfl⟩
    intro w hw; obtain ⟨hl, hr, had⟩ := hstep hw
    exact ⟨hl, hr, fun h0 ↦ absurd h0 (Nat.succ_ne_zero n), fun m hm ↦ by
      have hm' : n = m := Nat.succ_inj.mp hm; exact hm' ▸ had⟩

private theorem polyX_ad_diffFiltration (K : Type*) [CommRing K] {a : A1 K}
    (ha : a ∈ polyXSubalgebra K) :
    (∀ n, ∀ w ∈ diffFiltration K n, a * w ∈ diffFiltration K n ∧ w * a ∈ diffFiltration K n) ∧
      (∀ w ∈ diffFiltration K 0, a * w - w * a = 0) ∧
      ∀ n, ∀ w ∈ diffFiltration K (n + 1), a * w - w * a ∈ diffFiltration K n := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
  · rintro _ rfl
    exact ⟨fun n w hw ↦ ⟨(x_mul_and_ad_diffFiltration K n w hw).1,
      (x_mul_and_ad_diffFiltration K n w hw).2.1⟩,
      fun w hw ↦ (x_mul_and_ad_diffFiltration K 0 w hw).2.2.1 rfl,
      fun n w hw ↦ (x_mul_and_ad_diffFiltration K (n + 1) w hw).2.2.2 n rfl⟩
  · intro c
    exact ⟨fun n w hw ↦ ⟨by rw [← Algebra.smul_def]; exact (diffFiltration K n).smul_mem c hw,
        by rw [← Algebra.commutes, ← Algebra.smul_def]; exact (diffFiltration K n).smul_mem c hw⟩,
      fun w _ ↦ by rw [Algebra.commutes, sub_self],
      fun n w _ ↦ by rw [Algebra.commutes, sub_self]; exact Submodule.zero_mem _⟩
  · rintro u v _ _ ⟨hu₁, hu₀, hus⟩ ⟨hv₁, hv₀, hvs⟩
    exact ⟨fun n w hw ↦ ⟨by rw [add_mul]; exact Submodule.add_mem _ (hu₁ n w hw).1 (hv₁ n w hw).1,
        by rw [mul_add]; exact Submodule.add_mem _ (hu₁ n w hw).2 (hv₁ n w hw).2⟩,
      fun w hw ↦ by
        have hadd : (u + v) * w - w * (u + v) = (u * w - w * u) + (v * w - w * v) := by
          simp only [add_mul, mul_add]; abel
        rw [hadd, hu₀ w hw, hv₀ w hw, add_zero],
      fun n w hw ↦ by
        have hadd : (u + v) * w - w * (u + v) = (u * w - w * u) + (v * w - w * v) := by
          simp only [add_mul, mul_add]; abel
        rw [hadd]; exact Submodule.add_mem _ (hus n w hw) (hvs n w hw)⟩
  · rintro u v _ _ ⟨hu₁, hu₀, hus⟩ ⟨hv₁, hv₀, hvs⟩
    have hid : ∀ w : A1 K, (u * v) * w - w * (u * v) = u * (v * w - w * v) + (u * w - w * u) * v :=
      fun w ↦ by simp only [mul_sub, sub_mul, mul_assoc]; abel
    exact ⟨fun n w hw ↦ ⟨by rw [mul_assoc]; exact (hu₁ n _ (hv₁ n w hw).1).1,
        by rw [← mul_assoc]; exact (hv₁ n _ (hu₁ n w hw).2).2⟩,
      fun w hw ↦ by rw [hid, hv₀ w hw, hu₀ w hw, mul_zero, zero_mul, add_zero],
      fun n w hw ↦ by
        rw [hid]; exact Submodule.add_mem _ (hu₁ n _ (hvs n w hw)).1 (hv₁ n _ (hus n w hw)).2⟩

private theorem exists_mem_diffFiltration (K : Type*) [CommRing K] (w : A1 K) :
    ∃ n : ℕ, w ∈ diffFiltration K n := by
  have hmul : ∀ m n : ℕ, ∀ u ∈ diffFiltration K m, ∀ v ∈ diffFiltration K n,
      u * v ∈ diffFiltration K (m + n) := fun m n ↦ by
    induction n with
    | zero => intro u hu v hv; exact (polyX_ad_diffFiltration K hv).1 m u hu |>.2
    | succ n ih =>
      intro u hu
      have hsub : diffFiltration K (n + 1) ≤ Submodule.comap (LinearMap.mulLeft K u)
          (diffFiltration K (m + (n + 1))) :=
        sup_le (fun v hv ↦ le_diffFiltration_succ K (m + n) (ih u hu v hv))
          (Submodule.map_le_iff_le_comap.mpr fun v hv ↦ by
            change u * (v * d K) ∈ diffFiltration K (m + n + 1)
            rw [← mul_assoc]; exact le_sup_right (a := diffFiltration K (m + n))
              ⟨u * v, ih u hu v hv, rfl⟩)
      exact fun v hv ↦ hsub hv
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective K (WeylAlgebra.Rel K Unit) w
  induction u with
  | grade0 k =>
    exact ⟨0, by rw [AlgHom.commutes]; exact (polyXSubalgebra K).algebraMap_mem k⟩
  | grade1 s =>
    rcases s with ⟨⟩ | ⟨⟩
    · exact ⟨0, Algebra.subset_adjoin rfl⟩
    · exact ⟨1, le_sup_right (a := diffFiltration K 0) ⟨1, (polyXSubalgebra K).one_mem, one_mul _⟩⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨n₁, h₁⟩ := ih₁; obtain ⟨n₂, h₂⟩ := ih₂
    have hmono : ∀ a b : ℕ, a ≤ b → diffFiltration K a ≤ diffFiltration K b := fun a b hab ↦ by
      induction hab with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (le_diffFiltration_succ K _)
    rw [map_add]; exact ⟨max n₁ n₂, Submodule.add_mem _
      (hmono _ _ (le_max_left _ _) h₁) (hmono _ _ (le_max_right _ _) h₂)⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨n₁, h₁⟩ := ih₁; obtain ⟨n₂, h₂⟩ := ih₂
    rw [map_mul]; exact ⟨n₁ + n₂, hmul n₁ n₂ _ h₁ _ h₂⟩

/-- Set $\Delta = \{ \mathrm{ad}_a \mid a \in K[x] \}$ of inner derivations restricted to any
$K$-subalgebra $S \subseteq A_1$ containing $K[x]$. -/
def deltaPolyX {K : Type*} [CommRing K] (S : Subalgebra K (A1 K))
    (hS : polyXSubalgebra K ≤ S) : Set (Module.End K S) :=
  Set.range fun a : polyXSubalgebra K ↦
    LinearMap.mulLeft K (⟨a.1, hS a.2⟩ : S) - LinearMap.mulRight K (⟨a.1, hS a.2⟩ : S)

/-- Every $K$-subalgebra $S$ of $A_1$ with $K[x] \subseteq S$ (in particular $R_0$, $R_1$, $R_2$,
and $A_1$) is $\Delta$-locally nilpotent with respect to $\Delta = \{ \mathrm{ad}_a \mid a \in
K[x] \}$. -/
theorem isUniformlyLocallyNilpotentSet_deltaPolyX {K : Type*} [CommRing K]
    (S : Subalgebra K (A1 K)) (hS : polyXSubalgebra K ≤ S) :
    Module.End.IsUniformlyLocallyNilpotentSet (deltaPolyX S hS) := by
  rw [Module.End.isUniformlyLocallyNilpotentSet_iff]; intro s
  obtain ⟨n, hn⟩ := exists_mem_diffFiltration K s.1
  refine ⟨n + 1, Nat.succ_pos _, fun w hw hlen ↦ ?_⟩
  suffices haux : ∀ (m : ℕ) (w : List (Module.End K S)),
      (∀ F ∈ w, F ∈ deltaPolyX S hS) → w.length = m + 1 →
      ∀ u : S, u.1 ∈ diffFiltration K m → w.prod u = 0 from haux n w hw hlen s hn
  intro m; induction m with
  | zero =>
    intro w hw hlen u hu
    rcases w with _ | ⟨F, _ | _⟩ <;> simp at hlen
    obtain ⟨a, rfl⟩ := hw F List.mem_cons_self
    ext; simpa using (polyX_ad_diffFiltration K a.2).2.1 u.1 hu
  | succ m ih =>
    intro w hw hlen u hu
    rcases w with _ | ⟨F, tl⟩; · simp at hlen
    rw [List.length_cons, Nat.succ_inj] at hlen
    rcases tl.eq_nil_or_concat with rfl | ⟨init, G, htl⟩
    · simp at hlen
    · rw [htl] at hw hlen ⊢
      have hG : G ∈ deltaPolyX S hS :=
        hw G (List.mem_cons_of_mem _ (by rw [List.concat_eq_append]; exact List.mem_concat_self))
      obtain ⟨a, hGa⟩ := hG
      have hlen' : (F :: init).length = m + 1 := by
        simpa [List.concat_eq_append, List.length_append] using hlen
      have hw' : ∀ H ∈ F :: init, H ∈ deltaPolyX S hS := fun H hH ↦ by
        rcases List.mem_cons.mp hH with rfl | hHi
        · exact hw H List.mem_cons_self
        · exact hw H (List.mem_cons_of_mem _ (by
            rw [List.concat_eq_append]; exact List.mem_append_left _ hHi))
      have hprod : (F :: init.concat G).prod u = (F :: init).prod (G u) := by
        rw [List.concat_eq_append]; simp [List.prod_cons, List.prod_append, mul_apply_eq_comp]
      rw [hprod, ← hGa]
      exact ih (F :: init) hw' hlen' _ ((polyX_ad_diffFiltration K a.2).2.2 m u.1 hu)

/-! ### 3. Proposition 2.4(2): Skew polynomial structure, normal element, and $\mathrm{Spec}(R_0)$
-/

private noncomputable def hAlgHomR0 (K : Type*) [CommRing K] : Polynomial K →ₐ[K] R0 K :=
  Polynomial.aeval ⟨h K, mem_R0_h K⟩

private noncomputable def R0OreMap (K : Type*) [CommRing K] :
    TauCeti.OreExtension (polyShiftSubOne K).toAlgHom 0 →ₐ[K] R0 K :=
  TauCeti.OreExtension.liftAlgHom (hAlgHomR0 K) ⟨x K, mem_R0_x K⟩ fun p ↦ by
    ext; simpa [hAlgHomR0] using x_mul_aeval_h K p

/-- Canonical $K$-algebra isomorphism $K[h][x; \sigma] \simeq_K R_0$ with $\sigma(h) = h - 1$. -/
noncomputable def R0OreAlgEquiv (K : Type*) [CommRing K] :
    TauCeti.OreExtension (polyShiftSubOne K).toAlgHom 0 ≃ₐ[K] R0 K :=
  AlgEquiv.ofBijective (R0OreMap K)
    ⟨fun q₁ q₂ hq ↦ by
      have hmon : ∀ (m : ℕ) (p : Polynomial K),
          (R0OreMap K (TauCeti.OreExtension.monomial m p) : A1 K) =
            pbwEquiv K (Finsupp.single (m : ℤ) p) := fun m p ↦ by
        rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        simp [R0OreMap, hAlgHomR0, pbwEquiv_single, vBasis]
      rw [← sub_eq_zero] at hq ⊢; set q := q₁ - q₂
      have hsum : (R0OreMap K q : A1 K) =
          pbwEquiv K (∑ m ∈ q.toFinsupp.support, Finsupp.single (m : ℤ) (q.coeff m)) := by
        rw [map_sum]; conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq q, map_sum]
        rw [AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun m _ ↦ hmon m (q.coeff m)
      have h0 : (pbwEquiv K).symm (R0OreMap K q : A1 K) = 0 := by
        have hq' : (R0OreMap K q : A1 K) = 0 := by
          have : R0OreMap K q = 0 := by simpa [q] using hq
          rw [this]; rfl
        rw [hq', map_zero]
      rw [hsum, LinearEquiv.symm_apply_apply] at h0
      rw [← TauCeti.OreExtension.sum_monomial_eq q]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hcoeff : q.coeff m = 0 := by
        have h0m := congrArg (fun f : ℤ →₀ Polynomial K ↦ f (m : ℤ)) h0
        rw [Finsupp.finsetSum_apply, Finsupp.zero_apply] at h0m
        have hterm : ∀ i ∈ q.toFinsupp.support,
            Finsupp.single (i : ℤ) (q.coeff i) (m : ℤ) = if i = m then q.coeff m else 0 :=
          fun i _ ↦ by rw [Finsupp.single_apply]; split_ifs with h1 <;> simp_all
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0m
        split_ifs at h0m
        · exact h0m
      simp [hcoeff],
    fun u ↦ by
      have hsub : R0 K ≤ ((R0 K).val.comp (R0OreMap K)).range := Algebra.adjoin_le <| by
        rintro _ (rfl | rfl)
        · exact ⟨TauCeti.OreExtension.CAlgHom Polynomial.X, by simp [R0OreMap, hAlgHomR0]⟩
        · exact ⟨TauCeti.OreExtension.X, by simp [R0OreMap]⟩
      obtain ⟨q, hq⟩ := hsub u.2; exact ⟨q, Subtype.ext hq⟩⟩

private theorem R0OreAlgEquiv_CAlgHom (K : Type*) [CommRing K] (p : Polynomial K) :
    R0OreAlgEquiv K (TauCeti.OreExtension.CAlgHom p) = hAlgHomR0 K p := by
  simp [R0OreAlgEquiv, R0OreMap]

@[simp] private theorem R0OreAlgEquiv_X (K : Type*) [CommRing K] :
    R0OreAlgEquiv K TauCeti.OreExtension.X = ⟨x K, mem_R0_x K⟩ := by
  simp [R0OreAlgEquiv, R0OreMap]

/-- Canonical $K$-algebra isomorphism between `R0 K` and Mathlib's `SkewPolynomial (Polynomial K)`
with twist $\sigma(h) = h - 1$. -/
noncomputable def R0SkewPolyAlgEquiv (K : Type*) [CommRing K] :
    let := ((polyShiftSubOne K).toAlgHom : Polynomial K →+* Polynomial K).powersMulSemiringAction
    have := AlgHom.smulCommClass_powersMulSemiringAction (polyShiftSubOne K).toAlgHom
    R0 K ≃ₐ[K] SkewPolynomial (Polynomial K) :=
  let := ((polyShiftSubOne K).toAlgHom : Polynomial K →+* Polynomial K).powersMulSemiringAction
  have := AlgHom.smulCommClass_powersMulSemiringAction (polyShiftSubOne K).toAlgHom
  (R0OreAlgEquiv K).symm.trans
    (TauCeti.OreExtension.skewPolynomialAlgEquiv (σ := (polyShiftSubOne K).toAlgHom)
      (by intro p; simp))

/-- Coordinate generator $x$ viewed as an element of $R_0$. -/
@[expose] noncomputable def xR0 (K : Type*) [CommRing K] : R0 K := ⟨x K, mem_R0_x K⟩
/-- Euler element $h = x\partial$ viewed as an element of $R_0$. -/
@[expose] noncomputable def hR0 (K : Type*) [CommRing K] : R0 K := ⟨h K, mem_R0_h K⟩

/-- Membership in `R0 K` is characterized by vanishing of all negative-degree PBW coefficients. -/
theorem mem_R0_iff (K : Type*) [CommRing K] (w : A1 K) :
    w ∈ R0 K ↔ ∀ m < 0, coeff K m w = 0 := by
  refine ⟨fun hw m hm ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨q, hq⟩ := (R0OreAlgEquiv K).surjective ⟨w, hw⟩
    have hsum : w = pbwEquiv K (∑ k ∈ q.toFinsupp.support, Finsupp.single (k : ℤ) (q.coeff k)) := by
      have hw' : w = (R0OreMap K q : A1 K) := congrArg Subtype.val hq.symm
      rw [hw', map_sum]; conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq q, map_sum]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      simp [R0OreMap, hAlgHomR0, pbwEquiv_single, vBasis]
    rw [coeff, hsum, LinearEquiv.symm_apply_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Finsupp.single_apply]; split_ifs with hkm
      · exact False.elim (by omega)
      · rfl
  · rw [← sum_coeff_mul_vBasis K w]
    refine (R0 K).sum_mem fun m _ ↦ ?_
    by_cases hneg : m < 0
    · simp [hw m hneg]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
      have hv : vBasis K (k : ℤ) = x K ^ k := by simp [vBasis]
      rw [hv]
      have hmem : Polynomial.aeval (h K) (coeff K (k : ℤ) w) ∈ R0 K := by
        simpa [hAlgHomR0] using (hAlgHomR0 K (coeff K (k : ℤ) w)).2
      exact (R0 K).mul_mem hmem ((R0 K).pow_mem (mem_R0_x K) k)

/-- The element $x \in R_0$ is a normal element ($x R_0 = R_0 x$). -/
theorem isNormalElement_x_R0 (K : Type*) [CommRing K] : Ring.IsNormalElement (xR0 K) := by
  rw [Ring.isNormalElement_iff]
  suffices hboth : ∀ u : R0 K, (∃ v : R0 K, xR0 K * u = v * xR0 K) ∧
      ∃ w : R0 K, u * xR0 K = xR0 K * w from
    ⟨fun u ↦ (hboth u).1, fun u ↦ (hboth u).2⟩
  intro ⟨u, hu⟩
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
  · rintro _ (rfl | rfl)
    · refine ⟨⟨hR0 K - 1, ?_⟩, ⟨hR0 K + 1, ?_⟩⟩
      · ext; simpa [xR0, hR0, polyShiftSubOne_X] using x_mul_aeval_h K Polynomial.X
      · ext; simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_one, xR0, hR0]
        rw [h, mul_assoc, d_mul_x, h]
    · exact ⟨⟨xR0 K, rfl⟩, ⟨xR0 K, rfl⟩⟩
  · intro c
    exact ⟨⟨algebraMap K (R0 K) c, (Algebra.commutes c (xR0 K)).symm⟩,
      ⟨algebraMap K (R0 K) c, Algebra.commutes c (xR0 K)⟩⟩
  · rintro u₁ u₂ hu₁ hu₂ ⟨⟨v₁, hv₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨v₂, hv₂⟩, ⟨w₂, hw₂⟩⟩
    exact ⟨⟨v₁ + v₂, by
        change xR0 K * (⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩) = _
        rw [mul_add, hv₁, hv₂, add_mul]⟩,
      ⟨w₁ + w₂, by
        change (⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩) * xR0 K = _
        rw [add_mul, hw₁, hw₂, mul_add]⟩⟩
  · rintro u₁ u₂ hu₁ hu₂ ⟨⟨v₁, hv₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨v₂, hv₂⟩, ⟨w₂, hw₂⟩⟩
    exact ⟨⟨v₁ * v₂, by
        change xR0 K * (⟨u₁, hu₁⟩ * ⟨u₂, hu₂⟩) = _
        rw [← mul_assoc, hv₁, mul_assoc, hv₂, ← mul_assoc]⟩,
      ⟨w₁ * w₂, by
        change (⟨u₁, hu₁⟩ * ⟨u₂, hu₂⟩) * xR0 K = _
        rw [mul_assoc, hw₂, ← mul_assoc, hw₁, mul_assoc]⟩⟩

/-- Principal two-sided ideal $(x) \triangleleft R_0$. -/
noncomputable def idealX (K : Type*) [CommRing K] : TwoSidedIdeal (R0 K) :=
  TwoSidedIdeal.span {xR0 K}

/-- Two-sided ideal $(x, p(h)) \triangleleft R_0$ associated to $p \in K[h]$. -/
noncomputable def idealXP (K : Type*) [CommRing K] (p : Polynomial K) : TwoSidedIdeal (R0 K) :=
  TwoSidedIdeal.span {xR0 K, hAlgHomR0 K p}

private noncomputable def constR0Aux (K : Type*) [CommRing K] :
    TauCeti.OreExtension (polyShiftSubOne K).toAlgHom 0 →ₐ[K] Polynomial K where
  toFun q := q.coeff 0
  map_one' := by
    rw [← TauCeti.OreExtension.C_one, ← TauCeti.OreExtension.monomial_zero_left,
      TauCeti.OreExtension.coeff_monomial]; simp
  map_mul' p q := by
    simpa using TauCeti.OreExtension.coeff_mul_zero_derivation
      (σ := (polyShiftSubOne K).toAlgHom) p q 0
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' k := by
    rw [TauCeti.OreExtension.algebraMap_apply, ← TauCeti.OreExtension.monomial_zero_left,
      TauCeti.OreExtension.coeff_monomial]; simp [Polynomial.algebraMap_eq]

private noncomputable def constR0 (K : Type*) [CommRing K] : R0 K →ₐ[K] Polynomial K :=
  (constR0Aux K).comp (R0OreAlgEquiv K).symm

@[simp] private theorem constR0_hAlgHomR0 (K : Type*) [CommRing K] (p : Polynomial K) :
    constR0 K (hAlgHomR0 K p) = p := by
  have heq : (R0OreAlgEquiv K).symm (hAlgHomR0 K p) = TauCeti.OreExtension.CAlgHom p :=
    (R0OreAlgEquiv K).symm_apply_eq.mpr (R0OreAlgEquiv_CAlgHom K p).symm
  change constR0Aux K ((R0OreAlgEquiv K).symm (hAlgHomR0 K p)) = p
  rw [heq, TauCeti.OreExtension.CAlgHom_eq_C]
  change (TauCeti.OreExtension.C (σ := (polyShiftSubOne K).toAlgHom) (δ := 0) p).coeff 0 = p
  rw [← TauCeti.OreExtension.monomial_zero_left, TauCeti.OreExtension.coeff_monomial]
  simp

@[simp] private theorem constR0_xR0 (K : Type*) [CommRing K] : constR0 K (xR0 K) = 0 := by
  have heq : (R0OreAlgEquiv K).symm (xR0 K) = TauCeti.OreExtension.X :=
    (R0OreAlgEquiv K).symm_apply_eq.mpr (R0OreAlgEquiv_X K).symm
  change constR0Aux K ((R0OreAlgEquiv K).symm (xR0 K)) = 0
  rw [heq]
  change (TauCeti.OreExtension.X (σ := (polyShiftSubOne K).toAlgHom) (δ := 0)).coeff 0 = 0
  rw [TauCeti.OreExtension.X_eq_monomial, TauCeti.OreExtension.coeff_monomial]
  simp

private theorem ker_constR0_eq_idealX (K : Type*) [CommRing K] :
    TwoSidedIdeal.ker (constR0 K) = idealX K := by
  refine le_antisymm (fun u hu ↦ ?_) ?_
  · rw [TwoSidedIdeal.mem_ker] at hu
    set q := (R0OreAlgEquiv K).symm u
    have hq0 : q.coeff 0 = 0 := hu
    have huq : u = R0OreAlgEquiv K q := ((R0OreAlgEquiv K).apply_symm_apply u).symm
    rw [huq, ← TauCeti.OreExtension.sum_monomial_eq q, map_sum]
    refine sum_mem fun m _ ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hq0]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, pow_succ, ← mul_assoc, map_mul,
        R0OreAlgEquiv_X]
      exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl)
  · rw [idealX, TwoSidedIdeal.span_le]; rintro _ rfl
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, constR0_xR0]

/-- Canonical ring isomorphism $R_0 / (x) \simeq+* K[h]$. -/
noncomputable def quotientXRingEquiv (K : Type*) [CommRing K] :
    (R0 K ⧸ idealX K) ≃+* Polynomial K :=
  (TwoSidedIdeal.quotEquivOfEq (ker_constR0_eq_idealX K).symm).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective ((constR0 K).toRingHom : R0 K →ₙ+* Polynomial K)
      fun p ↦ ⟨hAlgHomR0 K p, constR0_hAlgHomR0 K p⟩)

private theorem sub_hAlgHomR0_constR0_mem_idealX (K : Type*) [CommRing K] (u : R0 K) :
    u - hAlgHomR0 K (constR0 K u) ∈ idealX K := by
  rw [← ker_constR0_eq_idealX, TwoSidedIdeal.mem_ker, map_sub, constR0_hAlgHomR0, sub_self]

private theorem poly_sub_shift_deg {K : Type*} [Field K] [CharZero K] {p : Polynomial K}
    {d : ℕ} (hdeg : p.natDegree = d + 1) :
    p - polyShiftSubOne K p ≠ 0 ∧ (p - polyShiftSubOne K p).natDegree ≤ d := by
  have hpow : ∀ m : ℕ,
      (∀ j > m, (Polynomial.X ^ (m + 1) - (Polynomial.X - 1 : Polynomial K) ^ (m + 1)).coeff j = 0)
        ∧ (Polynomial.X ^ (m + 1) - (Polynomial.X - 1 : Polynomial K) ^ (m + 1)).coeff m =
          ((m + 1 : ℕ) : K) := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨fun j hj ↦ ?_, by simp⟩
      have h1 : (Polynomial.X ^ 1 - (Polynomial.X - 1 : Polynomial K) ^ 1) = 1 := by ring
      have hj0 : j ≠ 0 := by omega
      rw [h1, Polynomial.coeff_one]; split_ifs
      · exact False.elim (hj0 ‹_›)
      · rfl
    | succ m ih =>
      have hid : Polynomial.X ^ (m + 2) - (Polynomial.X - 1 : Polynomial K) ^ (m + 2) =
          Polynomial.X * (Polynomial.X ^ (m + 1) - (Polynomial.X - 1) ^ (m + 1)) +
            (Polynomial.X - 1) ^ (m + 1) := by ring
      have hmon : ((Polynomial.X - 1 : Polynomial K) ^ (m + 1)).Monic :=
        (Polynomial.monic_X_sub_C 1).pow (m + 1)
      have hnd : ((Polynomial.X - 1 : Polynomial K) ^ (m + 1)).natDegree = m + 1 := by
        have h1 : (Polynomial.X - (1 : Polynomial K)).Monic := Polynomial.monic_X_sub_C 1
        rw [Polynomial.Monic.natDegree_pow h1 (m + 1)]
        have hdeg1 : (Polynomial.X - (1 : Polynomial K)).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C 1
        rw [hdeg1, mul_one]
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [hid, Polynomial.coeff_add, Polynomial.coeff_X_mul, ih.1 k (by omega), zero_add,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · rw [hid, Polynomial.coeff_add, Polynomial.coeff_X_mul, ih.2]
        have hlead : ((Polynomial.X - 1 : Polynomial K) ^ (m + 1)).coeff (m + 1) = 1 := by
          simpa [hnd] using hmon.coeff_natDegree
        rw [hlead]; push_cast; ring
  have hexp : p - polyShiftSubOne K p =
      ∑ i ∈ p.support, Polynomial.C (p.coeff i) * (Polynomial.X ^ i - (Polynomial.X - 1) ^ i) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, polyShiftSubOne_X,
      show polyShiftSubOne K (Polynomial.C (p.coeff i)) = Polynomial.C (p.coeff i) from
        (polyShiftSubOne K).commutes (p.coeff i),
      ← mul_sub]
  have hvan : ∀ j > d, (p - polyShiftSubOne K p).coeff j = 0 := fun j hj ↦ by
    rw [hexp, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Polynomial.coeff_C_mul]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hle : m + 1 ≤ d + 1 := hdeg ▸ Polynomial.le_natDegree_of_mem_supp _ hi
      rw [(hpow m).1 j (by omega), mul_zero]
  have hcd : (p - polyShiftSubOne K p).coeff d = p.leadingCoeff * ((d + 1 : ℕ) : K) := by
    rw [hexp, Polynomial.finsetSum_coeff, Finset.sum_eq_single (d + 1)]
    · rw [Polynomial.coeff_C_mul, (hpow d).2, ← hdeg, Polynomial.leadingCoeff]
    · intro i hi hid1
      rw [Polynomial.coeff_C_mul]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        have hle : m + 1 ≤ d + 1 := hdeg ▸ Polynomial.le_natDegree_of_mem_supp _ hi
        rw [(hpow m).1 d (by omega), mul_zero]
    · intro hns; rw [Polynomial.mem_support_iff, ← hdeg] at hns
      exact False.elim (hns (by
        intro hc0; rw [← Polynomial.leadingCoeff, Polynomial.leadingCoeff_eq_zero] at hc0
        simp [hc0] at hdeg))
  have hne0 : (p - polyShiftSubOne K p).coeff d ≠ 0 := by
    rw [hcd]; refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
    intro hlc; rw [Polynomial.leadingCoeff_eq_zero] at hlc; simp [hlc] at hdeg
  exact ⟨fun h0 ↦ hne0 (by simp [h0]), Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hvan⟩

private theorem exists_x_pow_mem_of_ad_h_x_stable {K : Type*} [Field K] [CharZero K]
    {W : Submodule K (A1 K)} (hWh : ∀ u ∈ W, h K * u - u * h K ∈ W)
    (hWx : ∀ u ∈ W, u * x K - x K * u ∈ W)
    {u : A1 K} (huW : u ∈ W) (hu0 : u ≠ 0) (huR0 : ∀ m < 0, coeff K m u = 0) :
    ∃ M : ℕ, x K ^ M ∈ W := by
  have hex_m : ∃ m : ℤ, coeff K m u ≠ 0 := by
    by_contra! hall
    apply hu0; rw [← sum_coeff_mul_vBasis K u]
    exact Finset.sum_eq_zero fun m _ ↦ by simp [hall m]
  obtain ⟨m, hm⟩ := hex_m
  have hm0 : 0 ≤ m := by by_contra! hneg; exact hm (huR0 m hneg)
  obtain ⟨k₀, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
  have hmem0 : Polynomial.aeval (h K) (coeff K (k₀ : ℤ) u) * x K ^ k₀ ∈ W := by
    simpa [vBasis] using mem_of_ad_h_invariant hWh huW (k₀ : ℤ)
  suffices hdesc : ∀ (n : ℕ) (p : Polynomial K) (k : ℕ),
      p.natDegree ≤ n → p ≠ 0 → Polynomial.aeval (h K) p * x K ^ k ∈ W →
      ∃ M : ℕ, x K ^ M ∈ W from
    hdesc (coeff K (k₀ : ℤ) u).natDegree _ k₀ le_rfl hm hmem0
  intro n; induction n with
  | zero =>
    intro p k hnd hp0 hpW
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero hnd)
    have hc0 : p.coeff 0 ≠ 0 := fun h0 ↦ hp0 (hpC.trans (by simp [h0]))
    refine ⟨k, ?_⟩
    have hsm : (p.coeff 0) • x K ^ k ∈ W := by
      rw [hpC, ← Polynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def] at hpW
      exact hpW
    simpa [inv_smul_smul₀ hc0] using W.smul_mem (p.coeff 0)⁻¹ hsm
  | succ n ih =>
    intro p k hnd hp0 hpW
    rcases lt_or_eq_of_le hnd with hlt | heq
    · exact ih p k (Nat.lt_succ_iff.mp hlt) hp0 hpW
    · obtain ⟨hne, hle⟩ := poly_sub_shift_deg heq
      have hcomm_mem := hWx _ hpW
      have hcalc : (Polynomial.aeval (h K) p * x K ^ k) * x K -
          x K * (Polynomial.aeval (h K) p * x K ^ k) =
          Polynomial.aeval (h K) (p - polyShiftSubOne K p) * x K ^ (k + 1) := by
        rw [mul_assoc, ← pow_succ, ← mul_assoc, x_mul_aeval_h, mul_assoc, ← pow_succ', ← sub_mul,
          map_sub]
      exact ih (p - polyShiftSubOne K p) (k + 1) hle hne (hcalc ▸ hcomm_mem)

private theorem idealX_le_of_ne_bot_of_isPrime {K : Type*} [Field K] [CharZero K]
    {P : TwoSidedIdeal (R0 K)} (hP0 : P ≠ ⊥) (hP : P.IsPrime) : idealX K ≤ P := by
  have hex : ∃ u : R0 K, u ∈ P ∧ u ≠ 0 := by
    by_contra! hall; exact hP0 (le_antisymm (fun u hu ↦ by simp [hall u hu]) bot_le)
  obtain ⟨u₀, hu₀P, hu₀0⟩ := hex
  let W : Submodule K (A1 K) :=
    { carrier := {w | ∃ hw : w ∈ R0 K, (⟨w, hw⟩ : R0 K) ∈ P}
      add_mem' := fun ⟨ha, haP⟩ ⟨hb, hbP⟩ ↦ ⟨(R0 K).add_mem ha hb, P.add_mem haP hbP⟩
      zero_mem' := ⟨(R0 K).zero_mem, P.zero_mem⟩
      smul_mem' := fun c u ⟨ha, haP⟩ ↦ ⟨(R0 K).smul_mem ha c, by
        have hsm : algebraMap K (R0 K) c * ⟨u, ha⟩ ∈ P := P.mul_mem_left _ _ haP
        rwa [← Algebra.smul_def] at hsm⟩ }
  obtain ⟨M, ⟨hxM, hxMP⟩⟩ := exists_x_pow_mem_of_ad_h_x_stable
    (W := W)
    (fun w ⟨hw, hwP⟩ ↦ ⟨(R0 K).sub_mem ((R0 K).mul_mem (mem_R0_h K) hw)
      ((R0 K).mul_mem hw (mem_R0_h K)),
      P.sub_mem (P.mul_mem_left (hR0 K) _ hwP) (P.mul_mem_right _ (hR0 K) hwP)⟩)
    (fun w ⟨hw, hwP⟩ ↦ ⟨(R0 K).sub_mem ((R0 K).mul_mem hw (mem_R0_x K))
      ((R0 K).mul_mem (mem_R0_x K) hw),
      P.sub_mem (P.mul_mem_right _ (xR0 K) hwP) (P.mul_mem_left (xR0 K) _ hwP)⟩)
    ⟨u₀.2, hu₀P⟩ (Subtype.coe_ne_coe.mpr hu₀0) ((mem_R0_iff K u₀.1).mp u₀.2)
  have hpow : xR0 K ^ M ∈ P := by
    have hcoe : (⟨x K ^ M, hxM⟩ : R0 K) = xR0 K ^ M := Subtype.ext (by simp [xR0])
    exact hcoe ▸ hxMP
  have hmem_cl : xR0 K ^ M ∈ Submonoid.closure ({xR0 K} : Set (R0 K)) :=
    Submonoid.pow_mem _ (Submonoid.subset_closure rfl) M
  obtain ⟨_, hzmem, hxP⟩ := TwoSidedIdeal.exists_mem_of_mem_submonoid_closure_of_isPrime
    (fun _ hz ↦ (Set.mem_singleton_iff.mp hz) ▸ isNormalElement_x_R0 K) hP hmem_cl hpow
  rw [Set.mem_singleton_iff] at hzmem; subst hzmem
  rwa [idealX, TwoSidedIdeal.span_le, Set.singleton_subset_iff]

private def polyPullbackIdeal {K : Type*} [CommRing K] (P : TwoSidedIdeal (R0 K)) :
    Ideal (Polynomial K) where
  carrier := {p : Polynomial K | hAlgHomR0 K p ∈ P}
  add_mem' ha hb := by change hAlgHomR0 K (_ + _) ∈ P; rw [map_add]; exact P.add_mem ha hb
  zero_mem' := by change hAlgHomR0 K 0 ∈ P; rw [map_zero]; exact P.zero_mem
  smul_mem' q _ hp := by change hAlgHomR0 K (q * _) ∈ P; rw [map_mul]; exact P.mul_mem_left _ _ hp

private theorem isPrime_of_idealX_le_iff {K : Type*} [CommRing K]
    {P : TwoSidedIdeal (R0 K)} (hXP : idealX K ≤ P) :
    P.IsPrime ↔ (polyPullbackIdeal P).IsPrime := by
  let J := polyPullbackIdeal P
  have hmem : ∀ u : R0 K, u ∈ P ↔ constR0 K u ∈ J := fun u ↦ by
    have hdiff := hXP (sub_hAlgHomR0_constR0_mem_idealX K u)
    refine ⟨fun hu ↦ ?_, fun hj ↦ ?_⟩
    · change hAlgHomR0 K (constR0 K u) ∈ P
      have hs := P.sub_mem hu hdiff; rwa [sub_sub_cancel] at hs
    · have ha := P.add_mem hdiff hj; rwa [sub_add_cancel] at ha
  rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem, Ideal.isPrime_iff]
  refine ⟨fun ⟨hne, hpr⟩ ↦
      ⟨fun hJtop ↦ hne (eq_top_iff.mpr fun u _ ↦ (hmem u).mpr (by
          change constR0 K u ∈ polyPullbackIdeal P; rw [hJtop]; trivial)),
      fun {p q} hpq ↦ ?_⟩,
    fun ⟨hJne, hJpr⟩ ↦ ⟨fun hPtop ↦ hJne ((Ideal.eq_top_iff_one _).mpr (by
        change hAlgHomR0 K 1 ∈ P; rw [map_one, hPtop]; exact TwoSidedIdeal.mem_top (R0 K))),
      fun u v huv ↦ ?_⟩⟩
  · refine hpr (hAlgHomR0 K p) (hAlgHomR0 K q) fun r ↦ ?_
    have hrd := hXP (sub_hAlgHomR0_constR0_mem_idealX K r)
    have heq : hAlgHomR0 K p * r * hAlgHomR0 K q =
        hAlgHomR0 K p * (r - hAlgHomR0 K (constR0 K r)) * hAlgHomR0 K q +
          hAlgHomR0 K (constR0 K r) * hAlgHomR0 K (p * q) := by
      have hm1 : hAlgHomR0 K p * (r - hAlgHomR0 K (constR0 K r)) * hAlgHomR0 K q =
          hAlgHomR0 K p * r * hAlgHomR0 K q -
            hAlgHomR0 K p * hAlgHomR0 K (constR0 K r) * hAlgHomR0 K q := by
        rw [mul_sub, sub_mul]
      have hm2 : hAlgHomR0 K p * hAlgHomR0 K (constR0 K r) * hAlgHomR0 K q =
          hAlgHomR0 K (constR0 K r) * hAlgHomR0 K (p * q) := by
        rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
      rw [hm1, hm2, sub_add_cancel]
    rw [heq]
    exact P.add_mem (P.mul_mem_right _ _ (P.mul_mem_left _ _ hrd)) (P.mul_mem_left _ _ hpq)
  · have h1 : constR0 K u * constR0 K v ∈ J := by
      rw [← map_mul, ← hmem]; simpa using huv 1
    rcases hJpr h1 with hu | hv
    · exact Or.inl ((hmem u).mpr hu)
    · exact Or.inr ((hmem v).mpr hv)

private theorem idealXP_eq_of_ideal {K : Type*} [CommRing K] (p : Polynomial K)
    (u : R0 K) : u ∈ idealXP K p ↔ p ∣ constR0 K u := by
  refine ⟨fun hu ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hle : idealXP K p ≤ TwoSidedIdeal.comap (constR0 K).toRingHom
        (Ideal.span {p}).toTwoSided := by
      rw [idealXP, TwoSidedIdeal.span_le]
      rintro _ (rfl | rfl) <;> simp [TwoSidedIdeal.mem_comap]
    simpa [TwoSidedIdeal.mem_comap, Ideal.mem_span_singleton] using hle hu
  · have h1 : idealX K ≤ idealXP K p := TwoSidedIdeal.span_mono (by intro z hz; simp_all)
    have hdiff := h1 (sub_hAlgHomR0_constR0_mem_idealX K u)
    have hp_mem : hAlgHomR0 K (constR0 K u) ∈ idealXP K p := by
      rw [hq, mul_comm, map_mul]
      exact (idealXP K p).mul_mem_left _ _ (TwoSidedIdeal.subset_span (by simp))
    have hsum := (idealXP K p).add_mem hdiff hp_mem
    rwa [sub_add_cancel] at hsum

/-- Classification of prime two-sided ideals of $R_0 = K[h][x; \sigma]$ over a field $K$ of
characteristic zero:
$\mathrm{Spec}(R_0) = \{ 0,\; (x),\; (x, p) \mid p \in \mathrm{Irr}_1(K[h]) \}$. -/
theorem isPrime_R0_iff {K : Type*} [Field K] [CharZero K] (P : TwoSidedIdeal (R0 K)) :
    P.IsPrime ↔ P = ⊥ ∨ P = idealX K ∨
      ∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ P = idealXP K p := by
  classical
  constructor
  · intro hP
    rcases eq_or_ne P ⊥ with rfl | hP0; · exact Or.inl rfl
    have hXP := idealX_le_of_ne_bot_of_isPrime hP0 hP
    let J := polyPullbackIdeal P
    have hJpr : J.IsPrime := (isPrime_of_idealX_le_iff hXP).mp hP
    have hmemP : ∀ u : R0 K, u ∈ P ↔ constR0 K u ∈ J := fun u ↦ by
      have hdiff := hXP (sub_hAlgHomR0_constR0_mem_idealX K u)
      refine ⟨fun hu ↦ ?_, fun hj ↦ ?_⟩
      · change hAlgHomR0 K (constR0 K u) ∈ P
        have hs := P.sub_mem hu hdiff; rwa [sub_sub_cancel] at hs
      · have ha := P.add_mem hdiff hj; rwa [sub_add_cancel] at ha
    rcases eq_or_ne J ⊥ with hJ0 | hJne
    · refine Or.inr (Or.inl (le_antisymm (fun u hu ↦ ?_) hXP))
      have hc0 : constR0 K u = 0 := Ideal.mem_bot.mp (hJ0 ▸ (hmemP u).mp hu)
      rw [← ker_constR0_eq_idealX, TwoSidedIdeal.mem_ker]; exact hc0
    · let g := Submodule.IsPrincipal.generator J
      have hspan : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
      have hg0 : g ≠ 0 := fun h0 ↦ hJne (by rw [← hspan, h0, Ideal.span_singleton_eq_bot])
      have hpg : Prime g := (Ideal.span_singleton_prime hg0).mp (hspan.symm ▸ hJpr)
      let p := normalize g
      have hmon : p.Monic := Polynomial.monic_normalize hg0
      have hirr : Irreducible p := (associated_normalize g).irreducible_iff.mp hpg.irreducible
      have hspan_p : Ideal.span {p} = J := by
        rw [← hspan]; exact Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize g).symm
      refine Or.inr (Or.inr ⟨p, hmon, hirr, ?_⟩)
      ext u; rw [hmemP, ← hspan_p, Ideal.mem_span_singleton, idealXP_eq_of_ideal]
  · rintro (rfl | rfl | ⟨p, hmon, hirr, rfl⟩)
    · exact TwoSidedIdeal.isPrime_bot
    · rw [isPrime_of_idealX_le_iff le_rfl]
      have hbot : polyPullbackIdeal (idealX K) = ⊥ := by
        ext q; change hAlgHomR0 K q ∈ idealX K ↔ q = 0
        rw [← ker_constR0_eq_idealX, TwoSidedIdeal.mem_ker, constR0_hAlgHomR0]
      rw [hbot]; exact Ideal.isPrime_bot
    · have hXP : idealX K ≤ idealXP K p := TwoSidedIdeal.span_mono (by intro z hz; simp_all)
      rw [isPrime_of_idealX_le_iff hXP]
      have heqJ : polyPullbackIdeal (idealXP K p) = Ideal.span {p} := by
        ext q; change hAlgHomR0 K q ∈ idealXP K p ↔ q ∈ Ideal.span {p}
        rw [idealXP_eq_of_ideal, constR0_hAlgHomR0, Ideal.mem_span_singleton]
      rw [heqJ, Ideal.span_singleton_prime hmon.ne_zero]
      exact irreducible_iff_prime.mp hirr

/-- Explicit description of `TwoSidedIdeal.PrimeSpectrum (R0 K)` over a field `K` of characteristic
zero. -/
theorem primeSpectrum_R0 (K : Type*) [Field K] [CharZero K] :
    Set.range (TwoSidedIdeal.PrimeSpectrum.asTwoSidedIdeal (R := R0 K)) =
      {⊥, idealX K} ∪ {P | ∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ P = idealXP K p} := by
  ext P; simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨Q, hQ⟩ ↦ by
      rcases (isPrime_R0_iff Q.asTwoSidedIdeal).mp Q.isPrime with h | h | h
      · exact Or.inl (Or.inl (hQ.symm.trans h))
      · exact Or.inl (Or.inr (hQ.symm.trans h))
      · exact Or.inr (hQ ▸ h),
    fun h ↦ ⟨⟨P, (isPrime_R0_iff P).mpr (by
      rcases h with (rfl | rfl) | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h))⟩, rfl⟩⟩

end FirstWeylSubalgebras

/-! ### 5. Cross-module bridges to `LocallyNilpotent` carriers -/
section CrossModuleBridges
/-- `IsLocNilpotentModule` coincides with `Module.End.IsUniformlyLocallyNilpotentSet`. -/
theorem isLocNilpotentModule_iff_isUniformlyLocallyNilpotentSet {A M : Type*} [Ring A]
    [AddCommGroup M] [Module A M] {Δ : Set (Module.End A M)} :
    IsLocNilpotentModule Δ ↔ Module.End.IsUniformlyLocallyNilpotentSet Δ := by
  rw [isLocNilpotentModule_iff, Module.End.isUniformlyLocallyNilpotentSet_iff]
  refine ⟨fun h m ↦ (h m).elim fun i hi ↦ ⟨i + 1, Nat.succ_pos _, fun w hw hl ↦
    hi w.prod (mem_endSetPow_iff.mpr ⟨w, hl, hw, rfl⟩)⟩, fun h m ↦ ?_⟩
  obtain ⟨n, hn, hw⟩ := h m; obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨i, fun T hT ↦ let ⟨w, hl, hm, hp⟩ := mem_endSetPow_iff.mp hT; hp ▸ hw w hm hl⟩
/-- An algebra $E$ is $\Delta$-locally nilpotent iff $N_\Delta(E) = \top$. -/
theorem locNilpotentAlg_eq_top_iff_isLocNilpotentModule {K E : Type*} [CommRing K] [Ring E]
    [Algebra K E] {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y) :
    locNilpotentAlg Δ hΔ = ⊤ ↔ IsLocNilpotentModule (A := K) (M := E) Δ := by
  rw [isLocNilpotentModule_def, Submodule.eq_top_iff', SetLike.ext_iff]; simp
/-- Bridge between `IsSubalgebraDerivation` (`Localization`) and `IsRelDerivation`. -/
theorem isSubalgebraDerivation_iff_isRelDerivation {K E : Type*} [CommRing K] [Ring E]
    [Algebra K E] {A : Subalgebra K E} {δ : Module.End K E} :
    IsSubalgebraDerivation A δ ↔ IsRelDerivation A δ :=
  isSubalgebraDerivation_iff_leibniz_and_map_mul_left.trans isRelDerivation_iff.symm
/-- Identification of `deltaNilpotentComp` (`Localization`) with `locNilpotentAlgFiltration`. -/
theorem deltaNilpotentComp_eq_locNilpotentAlgFiltration {K E : Type*} [CommRing K] [Ring E]
    [Algebra K E] (Δ : Set (Module.End K E)) (i : ℕ) :
    deltaNilpotentComp Δ i = locNilpotentAlgFiltration (K := K) Δ i := by
  rw [locNilpotentAlgFiltration_def, locNilpotentSubmoduleFiltration_eq_wordKer]; rfl
/-- Identification of `constSubalgebra` (`Localization`) with `algConstants`. -/
theorem constSubalgebra_eq_algConstants {K E : Type*} [CommRing K] [Ring E] [Algebra K E]
    {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) :
    constSubalgebra hΔ =
      algConstants Δ (fun δ hδ ↦ TauCeti.mem_derivationLieAlgebra.mp (hΔ δ hδ)) := by
  ext e; exact mem_deltaNilpotentComp_zero_iff.trans mem_algConstants_iff.symm
/-- Identification of `deltaNilpotentSubalgebra` (`Localization`) with `locNilpotentAlg`. -/
theorem deltaNilpotentSubalgebra_eq_locNilpotentAlg {K E : Type*} [CommRing K] [Ring E]
    [Algebra K E] {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) : deltaNilpotentSubalgebra hΔ =
      locNilpotentAlg Δ (fun δ hδ ↦ TauCeti.mem_derivationLieAlgebra.mp (hΔ δ hδ)) := by
  ext e; simp [deltaNilpotentComp_eq_locNilpotentAlgFiltration]
/-- `deltaNilpotentSubalgebra hΔ = ⊤` iff `IsLocNilpotentModule Δ`. -/
theorem deltaNilpotentSubalgebra_eq_top_iff_isLocNilpotentModule {K E : Type*} [CommRing K]
    [Ring E] [Algebra K E] {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) :
    deltaNilpotentSubalgebra hΔ = ⊤ ↔ IsLocNilpotentModule (A := K) (M := E) Δ := by
  rw [deltaNilpotentSubalgebra_eq_locNilpotentAlg hΔ,
    locNilpotentAlg_eq_top_iff_isLocNilpotentModule]
/-- Identification of `adLeft s` (`Localization`) with `innerDer (K := ℤ) s`. -/
theorem adLeft_eq_innerDer {R : Type*} [Ring R] (s : R) : adLeft s = innerDer (K := ℤ) s :=
  LinearMap.ext fun r ↦ (adLeft_apply s r).trans (innerDer_apply (K := ℤ) s r).symm

namespace GWA
variable {K D : Type*} [CommRing K] [Ring D] [Algebra K D] {n : ℕ}
  {σ : Fin n → (D ≃ₐ[K] D)} {a : Fin n → D}
/-- Identification of `GWA.adX i` with `innerDer (K := K) (X i)`. -/
theorem adX_eq_innerDer (i : Fin n) :
    adX (K := K) (σ := σ) (a := a) i = innerDer (K := K) (X i) := LinearMap.ext fun _ ↦ rfl
/-- Identification of `GWA.adY i` with `innerDer (K := K) (Y i)`. -/
theorem adY_eq_innerDer (i : Fin n) :
    adY (K := K) (σ := σ) (a := a) i = innerDer (K := K) (Y i) := LinearMap.ext fun _ ↦ rfl
/-- Every `GWA.adX i` is a relative $P_n$-derivation. -/
theorem isRelDerivation_adX (i : Fin n) :
    IsRelDerivation (polySubalgebraX (K := K) (σ := σ) (a := a)) (adX i) :=
  isRelDerivation_iff_leibniz_and_apply_eq_zero.mpr
    ⟨by rw [adX_eq_innerDer]; exact innerDer_leibniz _,
      fun _ hp ↦ adX_eq_zero_of_mem_polySubalgebraX i hp⟩
/-- Every `GWA.adY i` is a relative $P_n'$-derivation. -/
theorem isRelDerivation_adY (i : Fin n) :
    IsRelDerivation (polySubalgebraY (K := K) (σ := σ) (a := a)) (adY i) :=
  isRelDerivation_iff_leibniz_and_apply_eq_zero.mpr
    ⟨by rw [adY_eq_innerDer]; exact innerDer_leibniz _,
      fun _ hp ↦ adY_eq_zero_of_mem_polySubalgebraY i hp⟩
/-- `IsLocNilpotentModule` form of Lemma 2.3 (`\label{a1Jan20}`) for `deltaX`. -/
theorem isLocNilpotentModule_deltaX_iff (h : IsGWAData σ a) :
    IsLocNilpotentModule (A := K) (deltaX (K := K) (σ := σ) (a := a)) ↔
      ∀ (i : Fin n) (d : D), ∃ m : ℕ, ((sigmaSubOne (σ i)).toLinearMap ^ m) d = 0 :=
  isLocNilpotentModule_iff_isUniformlyLocallyNilpotentSet.trans
    (isUniformlyLocallyNilpotentSet_deltaX_iff h)
/-- `IsLocNilpotentModule` form of Lemma 2.3 (`\label{a1Jan20}`) for `deltaY`. -/
theorem isLocNilpotentModule_deltaY_iff (h : IsGWAData σ a) :
    IsLocNilpotentModule (A := K) (deltaY (K := K) (σ := σ) (a := a)) ↔
      ∀ (i : Fin n) (d : D), ∃ m : ℕ, ((sigmaInvSubOne (σ i)).toLinearMap ^ m) d = 0 :=
  isLocNilpotentModule_iff_isUniformlyLocallyNilpotentSet.trans
    (isUniformlyLocallyNilpotentSet_deltaY_iff h)
/-- `IsLocNilpotentEnd` formulation of Lemma 2.3 for `deltaX`. -/
theorem isLocNilpotentModule_deltaX_iff_isLocNilpotentEnd (h : IsGWAData σ a) :
    IsLocNilpotentModule (A := K) (deltaX (K := K) (σ := σ) (a := a)) ↔
      ∀ i : Fin n, IsLocNilpotentEnd (sigmaSubOne (σ i)).toLinearMap :=
  (isLocNilpotentModule_deltaX_iff h).trans
    (forall_congr' fun _ ↦ isLocNilpotentEnd_iff_exists_pow.symm)
/-- `IsLocNilpotentEnd` formulation of Lemma 2.3 for `deltaY`. -/
theorem isLocNilpotentModule_deltaY_iff_isLocNilpotentEnd (h : IsGWAData σ a) :
    IsLocNilpotentModule (A := K) (deltaY (K := K) (σ := σ) (a := a)) ↔
      ∀ i : Fin n, IsLocNilpotentEnd (sigmaInvSubOne (σ i)).toLinearMap :=
  (isLocNilpotentModule_deltaY_iff h).trans
    (forall_congr' fun _ ↦ isLocNilpotentEnd_iff_exists_pow.symm)
end GWA

namespace FirstWeylSubalgebras
/-- Description of `deltaPolyX S hS` as inner derivations `innerDer` of elements of $K[x]$. -/
theorem deltaPolyX_eq_range_innerDer {K : Type*} [CommRing K] (S : Subalgebra K (A1 K))
    (hS : polyXSubalgebra K ≤ S) : deltaPolyX S hS =
      Set.range fun a : polyXSubalgebra K ↦ innerDer (K := K) (⟨a.1, hS a.2⟩ : S) :=
  Set.ext fun _ ↦ ⟨fun ⟨a, h⟩ ↦ ⟨a, h ▸ LinearMap.ext fun _ ↦ rfl⟩,
    fun ⟨a, h⟩ ↦ ⟨a, h ▸ LinearMap.ext fun _ ↦ rfl⟩⟩
/-- Every element of `deltaPolyX S hS` satisfies the Leibniz rule on $S$. -/
theorem mem_deltaPolyX_leibniz {K : Type*} [CommRing K] {S : Subalgebra K (A1 K)}
    {hS : polyXSubalgebra K ≤ S} {δ : Module.End K S} (hδ : δ ∈ deltaPolyX S hS) :
    ∀ u v : S, δ (u * v) = δ u * v + u * δ v := by
  rw [deltaPolyX_eq_range_innerDer S hS] at hδ; obtain ⟨a, rfl⟩ := hδ; exact innerDer_leibniz _
/-- Every element of `deltaPolyX S hS` is a relative $K[x]$-derivation of $S$. -/
theorem isRelDerivation_of_mem_deltaPolyX {K : Type*} [CommRing K] {S : Subalgebra K (A1 K)}
    {hS : polyXSubalgebra K ≤ S} {δ : Module.End K S} (hδ : δ ∈ deltaPolyX S hS) :
    IsRelDerivation ((polyXSubalgebra K).comap S.val) δ := by
  rw [deltaPolyX_eq_range_innerDer S hS] at hδ; obtain ⟨a, rfl⟩ := hδ
  refine isRelDerivation_innerDer_of_commute fun b hb ↦ Subtype.ext ?_
  have hx := Algebra.commute_of_mem_adjoin_singleton_of_commute a.2 (Commute.refl (x K))
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (show (b : A1 K) ∈ polyXSubalgebra K from hb) hx.symm).eq
/-- `IsLocNilpotentModule` form of Proposition 2.4(1) (`\label{A25Dec19}`) for `deltaPolyX`. -/
theorem isLocNilpotentModule_deltaPolyX {K : Type*} [CommRing K] (S : Subalgebra K (A1 K))
    (hS : polyXSubalgebra K ≤ S) : IsLocNilpotentModule (A := K) (deltaPolyX S hS) :=
  isLocNilpotentModule_iff_isUniformlyLocallyNilpotentSet.mpr
    (isUniformlyLocallyNilpotentSet_deltaPolyX S hS)
/-- Equality `locNilpotentAlg (deltaPolyX S hS) _ = ⊤` for any $K[x] \le S \le A_1$. -/
theorem locNilpotentAlg_deltaPolyX_eq_top {K : Type*} [CommRing K] (S : Subalgebra K (A1 K))
    (hS : polyXSubalgebra K ≤ S) :
    locNilpotentAlg (deltaPolyX S hS) (fun _ hδ ↦ mem_deltaPolyX_leibniz hδ) = ⊤ :=
  (locNilpotentAlg_eq_top_iff_isLocNilpotentModule _).mpr (isLocNilpotentModule_deltaPolyX S hS)
/-- Proposition 2.4(1): `R0 K` is $\Delta$-locally nilpotent for `deltaPolyX`. -/
theorem R0_deltaPolyX_locNilpotent (K : Type*) [CommRing K] : IsLocNilpotentModule (A := K)
    (deltaPolyX (R0 K) (polyXSubalgebra_le_R0 K)) := isLocNilpotentModule_deltaPolyX (R0 K) _
/-- Proposition 2.4(1): `R1 K` is $\Delta$-locally nilpotent for `deltaPolyX`. -/
theorem R1_deltaPolyX_locNilpotent (K : Type*) [CommRing K] : IsLocNilpotentModule (A := K)
    (deltaPolyX (R1 K) ((polyXSubalgebra_le_R0 K).trans (R0_le_R1 K))) :=
  isLocNilpotentModule_deltaPolyX (R1 K) _
/-- Proposition 2.4(1): `R2 K` is $\Delta$-locally nilpotent for `deltaPolyX`. -/
theorem R2_deltaPolyX_locNilpotent (K : Type*) [CommRing K] : IsLocNilpotentModule (A := K)
    (deltaPolyX (R2 K) (((polyXSubalgebra_le_R0 K).trans (R0_le_R1 K)).trans (R1_le_R2 K))) :=
  isLocNilpotentModule_deltaPolyX (R2 K) _
end FirstWeylSubalgebras
end CrossModuleBridges
end Papers.arxiv_2406_07569
