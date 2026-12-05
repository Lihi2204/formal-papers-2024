module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jooyoung Shin, "Jacobson radicals of Ore
   extensions", arXiv:2405.16342, https://arxiv.org/abs/2405.16342v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16342.Defs
public import Papers.arxiv_2405_16342.Section2ZeroDerivHomogeneity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2405_16342.Section2Setup

/-!
# Section 2 (Part 2): Bedi–Ram (1980) $D = 0$ Theory and Sharp $D = 0$ Theorem 1

This module formalizes the Bedi–Ram (1980) $D = 0$ theory over an arbitrary field $F$ of any
characteristic (background cited in `main.tex:64,171`) together with the sharp $D = 0$ restriction
of **Theorem 1 (`\label{t1}`, `main.tex:240-244`)** of Jooyoung Shin, *"Jacobson radicals of Ore
extensions"* (`arXiv:2405.16342v3`), building on `Section2ZeroDerivHomogeneity`. The general-$D$
statement of Theorem 1 is refuted in `Papers/arxiv_2405_16342/Section2Counterexamples.lean`.

## Main definitions and results

- `bediRam_leadingMonomial_mem_jacobson_part1`, `bediRam_leadingMonomial_mem_jacobson_part2`:
  Bedi–Ram leading-monomial extraction in left- and right-coefficient form.
- `bediRam_minimalDegree_eq_monomial`: minimal-degree elements of $J(R[x;\sigma,0])$ are
  monomials.
- `bediRamMonomialPreimageLeftIdeal`, `bediRam_monomialPreimageLeftIdeal_isTwoSided`,
  `bediRam_monomialPreimageLeftIdeal_le_shiftedJacobsonLeftIdeal`: $A_k$ is two-sided and
  $A_k \subseteq I = A_1$ for $k \ge 1$.
- `bediRam_shiftedJacobsonLeftIdeal_ne_bot`: $J(R[x;\sigma,0]) \neq 0 \implies I \neq 0$.
- `bediRamTailAddSubgroup`, `bediRam_subset_jacobson`, `bediRam_addSubgroup_le_jacobson`,
  `bediRam_jacobson_eq`, `bediRam_jacobson_addSubgroup_eq`: Bedi–Ram decomposition
  $J(R[x;\sigma,0]) = (I \cap J(R)) + I_0$.
- `theorem1_zeroDeriv_subset_oreCoeff`: sharp $D = 0$ restriction of Theorem 1 (`\label{t1}`,
  `main.tex:240-244`) over fields: $J(R[x;\sigma,0]) \subseteq A[x;\sigma,0]$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_16342

open TauCeti TauCeti.OreExtension
open scoped BigOperators

/-! ### Sharp $D = 0$ Bedi–Ram (1980) Theorems -/

section ZeroDeriv

/-- **Bedi–Ram (1980) leading-monomial extraction, left-coefficient form** (background cited in
`main.tex:64,171`): for any field `F` and $f \in J(R[x;\sigma,0])$, the leading monomial
$C(\mathrm{coeff}\ f\ n) X^n$ (with $n = \deg f$) lies in $J(R[x;\sigma,0])$. -/
theorem bediRam_leadingMonomial_mem_jacobson_part1 {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {σ : R ≃ₐ[F] R} {f : OreExtension σ.toAlgHom 0}
    (hf : f ∈ Ring.jacobson (OreExtension σ.toAlgHom 0)) :
    C (coeff f f.natDegree) * X ^ f.natDegree ∈ Ring.jacobson (OreExtension σ.toAlgHom 0) :=
  monomial_coeff_mem_jacobson_zeroDeriv hf f.natDegree

/-- **Bedi–Ram (1980) leading-monomial extraction, right-coefficient form** (background cited in
`main.tex:64,171`): for any field `F` and $f \in J(R[x;\sigma,0])$ written in right-coefficient
form, $X^n C(b_n) \in J(R[x;\sigma,0])$ where $n = \deg f$ and
$b = \mathrm{rightCoeffLinearEquiv}(f)$. -/
theorem bediRam_leadingMonomial_mem_jacobson_part2 {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {σ : R ≃ₐ[F] R} {f : OreExtension σ.toAlgHom 0}
    (hf : f ∈ Ring.jacobson (OreExtension σ.toAlgHom 0)) :
    X ^ f.natDegree * C ((rightCoeffLinearEquiv (δ := (0 : SigmaDerivation σ.toAlgHom))
      σ.bijective f) f.natDegree) ∈ Ring.jacobson (OreExtension σ.toAlgHom 0) := by
  let b := rightCoeffLinearEquiv (δ := (0 : SigmaDerivation σ.toAlgHom)) σ.bijective f
  have hbo : ofRightCoeff (σ := σ.toAlgHom) (δ := 0) b = f :=
    ofRightCoeff_rightCoeffLinearEquiv (δ := (0 : SigmaDerivation σ.toAlgHom)) σ.bijective f
  have hle : ∀ m ∈ b.support, m ≤ f.natDegree := by
    intro m hm
    have hdeg := natDegree_ofRightCoeff (σ := σ.toAlgHom) (δ := 0) σ.injective b
    rw [hbo] at hdeg
    rw [hdeg]
    exact Finset.le_sup (f := id) hm
  have hcoeff := coeff_ofRightCoeff_of_forall_le (σ := σ.toAlgHom) (δ := 0) hle
  rw [hbo] at hcoeff
  rw [X_pow_mul_C_zero, ← hcoeff]
  exact bediRam_leadingMonomial_mem_jacobson_part1 hf

/-- **Bedi–Ram (1980) minimal-degree monomial property** (background cited in `main.tex:64,171`):
every polynomial of minimal degree among nonzero elements of $J(R[x;\sigma,0])$ is a monomial
(in both left- and right-coefficient form). -/
theorem bediRam_minimalDegree_eq_monomial {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {σ : R ≃ₐ[F] R} {f : OreExtension σ.toAlgHom 0}
    (hf : f ∈ Ring.jacobson (OreExtension σ.toAlgHom 0))
    (hmin : ∀ g ∈ Ring.jacobson (OreExtension σ.toAlgHom 0), g ≠ 0 → f.natDegree ≤ g.natDegree) :
    f = C (coeff f f.natDegree) * X ^ f.natDegree ∧
      f = X ^ f.natDegree * C ((rightCoeffLinearEquiv (δ := (0 : SigmaDerivation σ.toAlgHom))
        σ.bijective f) f.natDegree) := by
  let n := f.natDegree
  have hlead : C (coeff f n) * X ^ n ∈ Ring.jacobson (OreExtension σ.toAlgHom 0) :=
    bediRam_leadingMonomial_mem_jacobson_part1 hf
  have hdiff_mem : f - C (coeff f n) * X ^ n ∈ Ring.jacobson (OreExtension σ.toAlgHom 0) :=
    sub_mem hf hlead
  have hdiff_zero : f - C (coeff f n) * X ^ n = 0 := by
    by_contra hne
    have hdeg_lt : (f - C (coeff f n) * X ^ n).natDegree < n := by
      have hne_zero_n : n ≠ 0 := by
        intro hn0
        apply hne
        ext m
        rw [coeff_sub, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_zero]
        by_cases hm : m = 0
        · subst hm; simp [hn0]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < m),
            ite_eq_right_iff.mpr (by omega), sub_zero]
      have hle_pred : (f - C (coeff f n) * X ^ n).natDegree ≤ n - 1 := by
        apply natDegree_le_iff.mpr
        intro m hm
        rw [coeff_sub, C_mul_X_pow_eq_monomial, coeff_monomial]
        by_cases hmn : m = n
        · subst hmn; simp
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < m),
            ite_eq_right_iff.mpr (by omega), sub_zero]
      omega
    exact not_le_of_gt hdeg_lt (hmin _ hdiff_mem hne)
  have hleft : f = C (coeff f n) * X ^ n := sub_eq_zero.mp hdiff_zero
  refine ⟨hleft, ?_⟩
  let b := rightCoeffLinearEquiv (δ := (0 : SigmaDerivation σ.toAlgHom)) σ.bijective f
  have hbo : ofRightCoeff (σ := σ.toAlgHom) (δ := 0) b = f :=
    ofRightCoeff_rightCoeffLinearEquiv (δ := (0 : SigmaDerivation σ.toAlgHom)) σ.bijective f
  have hle : ∀ m ∈ b.support, m ≤ n := by
    intro m hm
    have hdeg := natDegree_ofRightCoeff (σ := σ.toAlgHom) (δ := 0) σ.injective b
    rw [hbo] at hdeg
    rw [show n = f.natDegree from rfl, hdeg]
    exact Finset.le_sup (f := id) hm
  have hcoeff := coeff_ofRightCoeff_of_forall_le (σ := σ.toAlgHom) (δ := 0) hle
  rw [hbo] at hcoeff
  rw [X_pow_mul_C_zero, ← hcoeff]
  exact hleft

/-- The left ideal $A_k = \{r \in R \mid r x^k \in J(R[x;\sigma,D])\}$ of $R$ in the
Bedi–Ram (1980) decomposition (`main.tex:64,171`). -/
noncomputable def bediRamMonomialPreimageLeftIdeal {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] (σ : R →ₐ[F] R) (D : SigmaDerivation σ) (k : ℕ) : Ideal R where
  carrier := {r : R | (C r : OreExtension σ D) * X ^ k ∈ Ring.jacobson (OreExtension σ D)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (C (a + b) : OreExtension σ D) * X ^ k ∈ Ring.jacobson (OreExtension σ D)
    rw [map_add, add_mul]
    exact add_mem ha hb
  smul_mem' r {a} ha := by
    change (C (r * a) : OreExtension σ D) * X ^ k ∈ Ring.jacobson (OreExtension σ D)
    rw [C_mul, mul_assoc]
    exact Ideal.mul_mem_left _ (C r) ha

@[simp]
theorem mem_bediRamMonomialPreimageLeftIdeal_iff {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {k : ℕ} {r : R} :
    r ∈ bediRamMonomialPreimageLeftIdeal σ D k ↔
      (C r : OreExtension σ D) * X ^ k ∈ Ring.jacobson (OreExtension σ D) :=
  Iff.rfl

/-- **Bedi–Ram (1980) two-sidedness of $A_k$** (`main.tex:64,171`): for any automorphism $\sigma$
and $D = 0$, $A_k = \{r \in R \mid r x^k \in J(R[x;\sigma,0])\}$ is a two-sided ideal of $R$. -/
theorem bediRam_monomialPreimageLeftIdeal_isTwoSided {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] (σ : R ≃ₐ[F] R) (k : ℕ) :
    (bediRamMonomialPreimageLeftIdeal σ.toAlgHom 0 k).IsTwoSided where
  mul_mem_of_left {a} r ha := by
    rw [mem_bediRamMonomialPreimageLeftIdeal_iff] at ha ⊢
    let t : R := (σ.symm : R → R)^[k] r
    have hσt : (σ.toAlgHom : R → R)^[k] t = r := by
      clear ha
      dsimp only [t]
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', AlgEquiv.coe_toAlgHom,
          AlgEquiv.apply_symm_apply]
        exact ih
    have hmul : (C a * (X : OreExtension σ.toAlgHom 0) ^ k) * C t ∈
        Ring.jacobson (OreExtension σ.toAlgHom 0) := Ideal.mul_mem_right (C t) _ ha
    rwa [mul_assoc, X_pow_mul_C_zero, hσt, ← mul_assoc, ← C_mul] at hmul

/-- If `a` is nilpotent modulo `Ring.jacobson A` in every left multiple `g * a`, then
`a ∈ Ring.jacobson A`. -/
private theorem mem_jacobson_of_forall_pow_mem_jacobson {A : Type*} [Ring A] {a : A}
    (h : ∀ g : A, ∃ m : ℕ, 1 ≤ m ∧ (g * a) ^ m ∈ Ring.jacobson A) :
    a ∈ Ring.jacobson A := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro g
  obtain ⟨m, hm, hpow⟩ := h g
  let y : A := g * a
  let s : A := ∑ j ∈ Finset.range m, (-y) ^ j
  have hneg_pow : (-y) ^ m ∈ Ring.jacobson A := by
    rw [neg_eq_neg_one_mul, Commute.mul_pow (Commute.neg_one_left y)]
    exact Ideal.mul_mem_left _ ((-1 : A) ^ m) hpow
  have hz : -((-y) ^ m) ∈ Ring.jacobson A := neg_mem hneg_pow
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hz 1
  have hu' : (u : A) = 1 - (-y) ^ m := by
    rw [hu, one_mul, sub_eq_add_neg]
  have hright : (1 + y) * s = (u : A) := by
    rw [hu']
    have hgeom := congrArg Neg.neg (mul_geom_sum (-y) m)
    have h1 : -(-y - 1) = 1 + y := by abel
    have h2 : -((-y) ^ m - 1) = 1 - (-y) ^ m := by abel
    rw [← neg_mul, h1, h2] at hgeom
    exact hgeom
  have hleft : s * (1 + y) = (u : A) := by
    rw [hu']
    have hgeom := congrArg Neg.neg (geom_sum_mul (-y) m)
    have h1 : -(-y - 1) = 1 + y := by abel
    have h2 : -((-y) ^ m - 1) = 1 - (-y) ^ m := by abel
    rw [← mul_neg, h1, h2] at hgeom
    exact hgeom
  have hr_inv : (1 + y) * (s * (↑u⁻¹ : A)) = 1 := by
    rw [← mul_assoc, hright, Units.mul_inv]
  have hl_inv : ((↑u⁻¹ : A) * s) * (1 + y) = 1 := by
    rw [mul_assoc, hleft, Units.inv_mul]
  have hinv_eq : (↑u⁻¹ : A) * s = s * (↑u⁻¹ : A) := by
    calc (↑u⁻¹ : A) * s = ((↑u⁻¹ : A) * s) * ((1 + y) * (s * (↑u⁻¹ : A))) := by rw [hr_inv, mul_one]
      _ = (((↑u⁻¹ : A) * s) * (1 + y)) * (s * (↑u⁻¹ : A)) := by simp only [mul_assoc]
      _ = s * (↑u⁻¹ : A) := by rw [hl_inv, one_mul]
  exact ⟨⟨1 + y, s * (↑u⁻¹ : A), hr_inv, hinv_eq ▸ hl_inv⟩, rfl⟩

/-- **Bedi–Ram (1980) ideal reduction** (`main.tex:64,171`): for every $k \ge 1$,
$A_k \subseteq I = A_1$. -/
theorem bediRam_monomialPreimageLeftIdeal_le_shiftedJacobsonLeftIdeal {F R : Type*}
    [CommSemiring F] [Ring R] [Algebra F R] (σ : R ≃ₐ[F] R) {k : ℕ} (hk : 1 ≤ k) :
    bediRamMonomialPreimageLeftIdeal σ.toAlgHom 0 k ≤ shiftedJacobsonLeftIdeal σ.toAlgHom 0 := by
  have : (bediRamMonomialPreimageLeftIdeal σ.toAlgHom 0 k).IsTwoSided :=
    bediRam_monomialPreimageLeftIdeal_isTwoSided σ k
  intro a ha
  rw [mem_shiftedJacobsonLeftIdeal_iff]
  refine mem_jacobson_of_forall_pow_mem_jacobson fun g ↦ ⟨k + 1, Nat.succ_pos k, ?_⟩
  let P : ℕ → OreExtension σ.toAlgHom 0 → Prop := fun m p ↦
    ∀ d : ℕ, (d < m → coeff p d = 0) ∧ coeff p d ∈ bediRamMonomialPreimageLeftIdeal σ.toAlgHom 0 k
  have h1 : P 1 ((C a * X) * g) := by
    intro d
    rw [coeff_mul_zero_derivation]
    have hcx : ∀ j : ℕ, coeff (C a * (X : OreExtension σ.toAlgHom 0)) j =
        if j = 1 then a else 0 := fun j ↦ by
      rw [coeff_C_mul, coeff_X]
      split_ifs <;> simp
    cases d with
    | zero =>
      simp [hcx]
    | succ d =>
      refine ⟨fun h ↦ (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h)).elim, ?_⟩
      refine Submodule.sum_mem _ fun ij _ ↦ ?_
      rw [hcx ij.1]
      split_ifs
      · exact Ideal.mul_mem_right _ _ ha
      · simp
  have hmul : ∀ {m : ℕ} {u v : OreExtension σ.toAlgHom 0}, P m u → P 1 v → P (m + 1) (u * v) := by
    intro m u v hu hv d
    rw [coeff_mul_zero_derivation]
    constructor
    · intro hd
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hij
      by_cases hi : ij.1 < m
      · rw [(hu ij.1).1 hi, zero_mul]
      · have hj0 : ij.2 < 1 := by omega
        rw [(hv ij.2).1 hj0]
        have hiter0 : (σ.toAlgHom : R → R)^[ij.1] 0 = 0 := by
          clear * -
          induction ij.1 with
          | zero => rfl
          | succ t ih => rw [Function.iterate_succ_apply', ih, map_zero]
        rw [hiter0, mul_zero]
    · refine Submodule.sum_mem _ fun ij _ ↦ ?_
      exact Ideal.mul_mem_right _ _ (hu ij.1).2
  have hpowP : ∀ m : ℕ, 1 ≤ m → P m (((C a * X) * g) ^ m) := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
    induction m' with
    | zero => simpa using h1
    | succ m' ih =>
      rw [pow_succ]
      exact hmul (ih (Nat.succ_pos m')) h1
  have hPk := hpowP k hk
  have hpow_mem : ((C a * (X : OreExtension σ.toAlgHom 0)) * g) ^ k ∈
      Ring.jacobson (OreExtension σ.toAlgHom 0) := by
    rw [← sum_monomial_eq (((C a * X) * g) ^ k)]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hkd : k ≤ d := by
      by_contra hlt
      exact (Finsupp.mem_support_iff.mp hd)
        (by rw [← coeff_def]; exact (hPk d).1 (Nat.lt_of_not_ge hlt))
    have hcoeff : coeff (((C a * X) * g) ^ k) d ∈
        bediRamMonomialPreimageLeftIdeal σ.toAlgHom 0 k :=
      (hPk d).2
    rw [mem_bediRamMonomialPreimageLeftIdeal_iff] at hcoeff
    have hpow_d : (X : OreExtension σ.toAlgHom 0) ^ d = X ^ k * X ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkd]
    rw [← C_mul_X_pow_eq_monomial, hpow_d, ← mul_assoc]
    exact Ideal.mul_mem_right (X ^ (d - k)) _ hcoeff
  have hshift_pow : ∀ m : ℕ, (g * (C a * (X : OreExtension σ.toAlgHom 0))) ^ (m + 1) =
      g * ((C a * X) * g) ^ m * (C a * X) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      noncomm_ring
  rw [hshift_pow k]
  exact Ideal.mul_mem_right (C a * X) _ (Ideal.mul_mem_left _ g hpow_mem)

/-- **Bedi–Ram (1980) nonvanishing criterion** (`main.tex:64,171`): for any field `F` and
automorphism $\sigma$, if $J(R[x;\sigma,0]) \neq 0$, then
$I = \{r \in R \mid r x \in J(R[x;\sigma,0])\} \neq 0$. -/
theorem bediRam_shiftedJacobsonLeftIdeal_ne_bot {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {σ : R ≃ₐ[F] R} (hJ : Ring.jacobson (OreExtension σ.toAlgHom 0) ≠ ⊥) :
    shiftedJacobsonLeftIdeal σ.toAlgHom 0 ≠ ⊥ := by
  have hex : ∃ f : OreExtension σ.toAlgHom 0,
      f ∈ Ring.jacobson (OreExtension σ.toAlgHom 0) ∧ f ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hJ (eq_bot_iff.mpr fun f hf ↦ Ideal.mem_bot.mpr (hall f hf))
  obtain ⟨f, hf, hf0⟩ := hex
  have hlead_ne : coeff f f.natDegree ≠ 0 := by
    rw [← leadingCoeff_def]
    exact mt leadingCoeff_eq_zero.mp hf0
  have hlead_mem : C (coeff f f.natDegree) * X ^ f.natDegree ∈
      Ring.jacobson (OreExtension σ.toAlgHom 0) :=
    bediRam_leadingMonomial_mem_jacobson_part1 hf
  generalize f.natDegree = n at hlead_ne hlead_mem
  have hmemI : coeff f n ∈ shiftedJacobsonLeftIdeal σ.toAlgHom 0 := by
    cases n with
    | zero =>
      rw [mem_shiftedJacobsonLeftIdeal_iff]
      simp only [pow_zero, mul_one] at hlead_mem
      exact Ideal.mul_mem_right X _ hlead_mem
    | succ m =>
      exact bediRam_monomialPreimageLeftIdeal_le_shiftedJacobsonLeftIdeal σ (Nat.succ_pos m)
        (mem_bediRamMonomialPreimageLeftIdeal_iff.mpr hlead_mem)
  intro hbot
  rw [hbot, Ideal.mem_bot] at hmemI
  exact hlead_ne hmemI

/-- The additive subgroup
$I_0 = \{q \in R[x;\sigma,D] \mid q_0 = 0 \land \forall i \ge 1,\; q_i \in I\}$ of Ore
polynomials with zero constant term and higher-degree coefficients in
$I = \{r \in R \mid r x \in J(R[x;\sigma,D])\}$ (`main.tex:64,171`). -/
noncomputable def bediRamTailAddSubgroup {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) : AddSubgroup (OreExtension σ D) where
  carrier := {q : OreExtension σ D |
    coeff q 0 = 0 ∧ ∀ i : ℕ, 1 ≤ i → coeff q i ∈ shiftedJacobsonLeftIdeal σ D}
  zero_mem' := by
    refine ⟨by simp, fun i _ ↦ ?_⟩
    simp
  add_mem' {a b} ha hb := by
    refine ⟨by simp [coeff_add, ha.1, hb.1], fun i hi ↦ ?_⟩
    rw [coeff_add]
    exact add_mem (ha.2 i hi) (hb.2 i hi)
  neg_mem' {a} ha := by
    refine ⟨by simp [coeff_neg, ha.1], fun i hi ↦ ?_⟩
    rw [coeff_neg]
    exact neg_mem (ha.2 i hi)

theorem mem_bediRamTailAddSubgroup_iff {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {q : OreExtension σ D} :
    q ∈ bediRamTailAddSubgroup σ D ↔
      coeff q 0 = 0 ∧ ∀ i : ℕ, 1 ≤ i → coeff q i ∈ shiftedJacobsonLeftIdeal σ D :=
  Iff.rfl

private theorem C_mem_jacobson_zeroDeriv_of_mem_inter {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {σ : R ≃ₐ[F] R} {r : R}
    (hrI : r ∈ shiftedJacobsonLeftIdeal σ.toAlgHom 0) (hrJ : r ∈ Ring.jacobson R) :
    (C r : OreExtension σ.toAlgHom 0) ∈ Ring.jacobson (OreExtension σ.toAlgHom 0) := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro g
  let h : OreExtension σ.toAlgHom 0 :=
    ∑ i ∈ Finset.range g.natDegree, monomial i (σ.symm (coeff g (i + 1)))
  have hXh : (X : OreExtension σ.toAlgHom 0) * h =
      ∑ i ∈ Finset.range g.natDegree, monomial (i + 1) (coeff g (i + 1)) := by
    dsimp only [h]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, X_mul_C_zero, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply, mul_assoc, ← pow_succ', C_mul_X_pow_eq_monomial]
  have hg_eq : g = C (coeff g 0) + X * h := by
    ext m
    rw [coeff_add, coeff_C, hXh, finsetSum_coeff]
    simp only [coeff_monomial]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      by_cases hm : m < g.natDegree
      · rw [Finset.sum_eq_single m]
        · simp
        · intro i _ him
          exact ite_eq_right_iff.mpr fun heq ↦ (him (by omega)).elim
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hm)).elim
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < m + 1)]
        symm
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi' : i < g.natDegree := Finset.mem_range.mp hi
        exact ite_eq_right_iff.mpr fun heq ↦ by omega
  have huR : IsUnit (1 + r * coeff g 0) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hrJ (coeff g 0)
  have huOre : IsUnit (1 + C (σ := σ.toAlgHom) (δ := 0) (r * coeff g 0)) := by
    have hmap : CRingHom (σ := σ.toAlgHom) (δ := (0 : SigmaDerivation σ.toAlgHom))
        (1 + r * coeff g 0) = 1 + C (r * coeff g 0) := by
      rw [map_add, map_one, CRingHom_eq_C]
    rw [← hmap]
    exact huR.map CRingHom
  obtain ⟨u, hu⟩ := huOre
  have hj : (C r * (X : OreExtension σ.toAlgHom 0)) * h ∈
      Ring.jacobson (OreExtension σ.toAlgHom 0) :=
    Ideal.mul_mem_right h _ (mem_shiftedJacobsonLeftIdeal_iff.mp hrI)
  have hj' : (↑u⁻¹ : OreExtension σ.toAlgHom 0) * ((C r * X) * h) ∈
      Ring.jacobson (OreExtension σ.toAlgHom 0) :=
    Ideal.mul_mem_left _ _ hj
  have hu2 : IsUnit (1 + (↑u⁻¹ : OreExtension σ.toAlgHom 0) * ((C r * X) * h)) := by
    simpa only [mul_one] using
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hj' 1
  have hprod : (u : OreExtension σ.toAlgHom 0) *
      (1 + (↑u⁻¹ : OreExtension σ.toAlgHom 0) * ((C r * X) * h)) =
      1 + C r * g := by
    conv_rhs => rw [hg_eq]
    rw [mul_add, mul_one, ← mul_assoc (u : OreExtension σ.toAlgHom 0), Units.mul_inv, one_mul,
      hu, mul_add (C r), ← C_mul, ← mul_assoc (C r) X h, add_assoc]
  rw [← hprod]
  exact u.isUnit.mul hu2

private theorem tail_mem_jacobson_zeroDeriv {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {q : OreExtension σ D}
    (hq : q ∈ bediRamTailAddSubgroup σ D) :
    q ∈ Ring.jacobson (OreExtension σ D) := by
  obtain ⟨hq0, hqi⟩ := mem_bediRamTailAddSubgroup_iff.mp hq
  rw [← sum_monomial_eq q]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hi_ne0 : i ≠ 0 := by
    intro hi0
    subst hi0
    exact (Finsupp.mem_support_iff.mp hi) (by rw [← coeff_def, hq0])
  have hi1 : 1 ≤ i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi_ne0)
  have hci : (C (coeff q i) : OreExtension σ D) * X ∈ Ring.jacobson (OreExtension σ D) :=
    mem_shiftedJacobsonLeftIdeal_iff.mp (hqi i hi1)
  have hpow : (X : OreExtension σ D) ^ i = X * X ^ (i - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hi1, pow_add, pow_one]
  rw [← C_mul_X_pow_eq_monomial, hpow, ← mul_assoc]
  exact Ideal.mul_mem_right (X ^ (i - 1)) _ hci

/-- **Bedi–Ram (1980) inclusion $(I \cap J(R)) + I_0 \subseteq J(R[x;\sigma,0])$**
(`main.tex:64,171`). -/
theorem bediRam_subset_jacobson {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R ≃ₐ[F] R} {r : R} {q : OreExtension σ.toAlgHom 0}
    (hrI : r ∈ shiftedJacobsonLeftIdeal σ.toAlgHom 0) (hrJ : r ∈ Ring.jacobson R)
    (hq : q ∈ bediRamTailAddSubgroup σ.toAlgHom 0) :
    C r + q ∈ Ring.jacobson (OreExtension σ.toAlgHom 0) :=
  add_mem (C_mem_jacobson_zeroDeriv_of_mem_inter hrI hrJ) (tail_mem_jacobson_zeroDeriv hq)

/-- Additive-subgroup inclusion $(I \cap J(R)) + I_0 \le J(R[x;\sigma,0])$ for $D = 0$
(`main.tex:64,171`). -/
theorem bediRam_addSubgroup_le_jacobson {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R ≃ₐ[F] R) :
    (shiftedJacobsonLeftIdeal σ.toAlgHom 0 ⊓ Ring.jacobson R).toAddSubgroup.map
        (C (σ := σ.toAlgHom) (δ := 0)).toAddMonoidHom ⊔
      bediRamTailAddSubgroup σ.toAlgHom 0 ≤
    (Ring.jacobson (OreExtension σ.toAlgHom 0)).toAddSubgroup := by
  refine sup_le ?_ ?_
  · rintro _ ⟨r, ⟨hrI, hrJ⟩, rfl⟩
    exact C_mem_jacobson_zeroDeriv_of_mem_inter hrI hrJ
  · intro q hq
    exact tail_mem_jacobson_zeroDeriv hq

/-- **Bedi–Ram (1980) Jacobson radical decomposition** (`main.tex:64,171`): for any field `F`,
any $F$-algebra ring `R`, and any automorphism $\sigma : R \simeqₐ[F] R$,
$$J(R[x;\sigma,0]) = (I \cap J(R)) + I_0.$$ -/
theorem bediRam_jacobson_eq {F R : Type*} [Field F] [Ring R] [Algebra F R] {σ : R ≃ₐ[F] R}
    (p : OreExtension σ.toAlgHom 0) :
    p ∈ Ring.jacobson (OreExtension σ.toAlgHom 0) ↔
      ∃ r ∈ shiftedJacobsonLeftIdeal σ.toAlgHom 0 ⊓ Ring.jacobson R,
        ∃ q ∈ bediRamTailAddSubgroup σ.toAlgHom 0, p = C r + q := by
  constructor
  · intro hp
    have hc0 : C (coeff p 0) ∈ Ring.jacobson (OreExtension σ.toAlgHom 0) := by
      simpa using monomial_coeff_mem_jacobson_zeroDeriv hp 0
    have hrI : coeff p 0 ∈ shiftedJacobsonLeftIdeal σ.toAlgHom 0 := by
      rw [mem_shiftedJacobsonLeftIdeal_iff]
      exact Ideal.mul_mem_right X _ hc0
    have hrJ : coeff p 0 ∈ Ring.jacobson R :=
      jacobsonInterIdeal_le_jacobson σ.toAlgHom 0 (mem_jacobsonInterIdeal_iff.mpr hc0)
    refine ⟨coeff p 0, ⟨hrI, hrJ⟩, p - C (coeff p 0), ?_, (add_sub_cancel _ _).symm⟩
    rw [mem_bediRamTailAddSubgroup_iff]
    refine ⟨by simp [coeff_sub], fun i hi ↦ ?_⟩
    have hci : coeff (p - C (coeff p 0)) i = coeff p i := by
      rw [coeff_sub, coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero]
    rw [hci]
    exact bediRam_monomialPreimageLeftIdeal_le_shiftedJacobsonLeftIdeal σ hi
      (mem_bediRamMonomialPreimageLeftIdeal_iff.mpr
        (monomial_coeff_mem_jacobson_zeroDeriv hp i))
  · rintro ⟨r, ⟨hrI, hrJ⟩, q, hq, rfl⟩
    exact bediRam_subset_jacobson hrI hrJ hq

/-- Additive-subgroup equality form of `bediRam_jacobson_eq`:
$J(R[x;\sigma,0]) = (I \cap J(R)) + I_0$. -/
theorem bediRam_jacobson_addSubgroup_eq {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (σ : R ≃ₐ[F] R) :
    (Ring.jacobson (OreExtension σ.toAlgHom 0)).toAddSubgroup =
      (shiftedJacobsonLeftIdeal σ.toAlgHom 0 ⊓ Ring.jacobson R).toAddSubgroup.map
          (C (σ := σ.toAlgHom) (δ := 0)).toAddMonoidHom ⊔
        bediRamTailAddSubgroup σ.toAlgHom 0 := by
  refine le_antisymm ?_ (bediRam_addSubgroup_le_jacobson σ)
  intro p hp
  obtain ⟨r, hr, q, hq, rfl⟩ := (bediRam_jacobson_eq p).mp hp
  exact AddSubgroup.mem_sup.mpr ⟨C r, ⟨r, hr, rfl⟩, q, hq, rfl⟩

/-- **Sharp $D = 0$ restriction of Theorem 1 (`\label{t1}`, `main.tex:240-244`) over fields**:
for any field `F`, any $F$-algebra ring `R`, and any $F$-algebra endomorphism $\sigma : R \to_F R$,
$$J(R[x;\sigma,0]) \subseteq A[x;\sigma,0]$$
where $A = \{\mathrm{lc}(g) \mid g \in J(R[x;\sigma,0])\}$. -/
theorem theorem1_zeroDeriv_subset_oreCoeff {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) {f : OreExtension σ 0}
    (hf : f ∈ Ring.jacobson (OreExtension σ 0)) :
    f ∈ oreCoeffMemSet σ 0 (leadingCoeffJacobsonSet σ 0) := by
  rw [mem_oreCoeffMemSet_iff]
  intro i
  refine mem_leadingCoeffJacobsonSet_iff.mpr
    ⟨C (coeff f i) * X ^ i, monomial_coeff_mem_jacobson_zeroDeriv hf i, ?_⟩
  rw [C_mul_X_pow_eq_monomial, leadingCoeff_monomial]

end ZeroDeriv

end Papers.arxiv_2405_16342

