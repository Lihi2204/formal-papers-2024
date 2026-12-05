module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jooyoung Shin, "Jacobson radicals of Ore
   extensions", arXiv:2405.16342, https://arxiv.org/abs/2405.16342v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.OrePowerSeries
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2405_16342.Defs

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic
import TauCeti.Algebra.OreExtension.Degree

/-!
# Skew Power Series and Nilness of $J(R[x;\sigma,D]) \cap R$ in Char $p > 0$ (`arxiv-2405.16342`)

This module formalizes the opening Ore power series lemma and the positive-characteristic
theorem of Section 3 of Jooyoung Shin, *"Jacobson radicals of Ore extensions"*
(`arXiv:2405.16342v3`), all proved unconditionally under standard Lean axioms:

1. **Lemma 4 (`\label{l10}`, `main.tex:296-298`, Greenfeld–Smoktunowicz–Ziembowski Theorem 5.3)**:
   - `lemma4_orePowerSeries_ring`, `lemma4_ofOreExtension_injective`, and `lemma4_X_mul_C`: when
     $D$ is a locally nilpotent $\sigma$-derivation on a ring $R$, the skew power series ring
     $R[[x;\sigma,D]]$ (`OrePowerSeries σ D hD`) is an associative unital ring and the canonical
     embedding $R[x;\sigma,D] \hookrightarrow R[[x;\sigma,D]]$ is an injective ring homomorphism
     satisfying $x a = \sigma(a) x + D(a)$.
2. **Theorem 3 (`\label{t4}`, `main.tex:478-526`)**:
   - `theorem3_jacobson_inter_nil` and `theorem3_jacobson_inter_le_upperNilradical`: for an
     algebra $R$ over a field $F$ of characteristic $p > 0$, a locally torsion automorphism
     $\sigma$ of $R$, and a locally nilpotent $\sigma$-derivation $D$ commuting with $\sigma$,
     every element of $J(R[x;\sigma,D]) \cap R$ is nilpotent (equivalently,
     $J(R[x;\sigma,D]) \cap R \le N^*(R)$).
   - `theorem3_nonvacuity_witness`: concrete non-degenerate witness on the infinite-dimensional
     characteristic-$2$ algebra $\mathbb{F}_2[t] \times \mathbb{F}_2[t]$ with coordinate swap
     $\sigma$ and nonzero locally nilpotent commuting $\sigma$-derivation
     $D = \sigma - \mathrm{id}$.
-/

public section

namespace Papers.arxiv_2405_16342

open TauCeti TauCeti.OreExtension PowerSeries

/-! ### 1. Lemma 4: Skew Power Series Ring under Local Nilpotency -/

/-- **Lemma 4 (`\label{l10}`, `main.tex:296-298`, Greenfeld–Smoktunowicz–Ziembowski Theorem 5.3,
ring structure)**: When $D$ is a locally nilpotent $\sigma$-derivation on a ring $R$, the skew
power series ring $R[[x;\sigma,D]]$ (`OrePowerSeries σ D hD`) carries a well-defined associative
unital ring structure. -/
theorem lemma4_orePowerSeries_ring {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R →ₐ[k] R) (D : SigmaDerivation σ) (hD : IsLocallyNilpotent (D : R → R)) :
    Nonempty (Ring (OrePowerSeries σ D ((isLocallyNilpotent_iff (D : R → R)).mp hD))) :=
  ⟨inferInstance⟩

/-- **Lemma 4 (`\label{l10}`, `main.tex:296-298`, Greenfeld–Smoktunowicz–Ziembowski Theorem 5.3,
canonical embedding)**: The natural map
`OrePowerSeries.ofOreExtension : OreExtension σ D →+* OrePowerSeries σ D hD` is an injective
ring homomorphism. -/
theorem lemma4_ofOreExtension_injective {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R →ₐ[k] R) (D : SigmaDerivation σ) (hD : IsLocallyNilpotent (D : R → R)) :
    Function.Injective
      (OrePowerSeries.ofOreExtension (σ := σ) (D := D)
        (hD := (isLocallyNilpotent_iff (D : R → R)).mp hD)) :=
  OrePowerSeries.ofOreExtension_injective

/-- **Lemma 4 (`\label{l10}`, `main.tex:296-298`, Greenfeld–Smoktunowicz–Ziembowski Theorem 5.3,
Ore commutation relation)**: In $R[[x;\sigma,D]]$, multiplication satisfies the Ore relation
$x a = \sigma(a) x + D(a)$ for all $a \in R$. -/
theorem lemma4_X_mul_C {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R →ₐ[k] R) (D : SigmaDerivation σ) (hD : IsLocallyNilpotent (D : R → R)) (a : R) :
    (OrePowerSeries.X (σ := σ) (D := D)
        (hD := (isLocallyNilpotent_iff (D : R → R)).mp hD)) *
      OrePowerSeries.C a =
      OrePowerSeries.C (σ a) * OrePowerSeries.X + OrePowerSeries.C (D a) :=
  OrePowerSeries.X_mul_C a

/-! ### 2. Theorem 3: Nilness of $J(R[x;\sigma,D]) \cap R$ in Char $p > 0$ -/

private theorem iterate_fixed_mul {α : Type*} (f : α → α) {a : α} {m : ℕ}
    (hm : f^[m] a = a) (k : ℕ) : f^[k * m] a = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hm]

private theorem iterate_deriv_zero {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {σ : R →ₐ[F] R} (D : SigmaDerivation σ) (n : ℕ) : (D : R → R)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem iterate_deriv_eq_zero_of_le {F R : Type*} [CommSemiring F] [Semiring R]
    [Algebra F R] {σ : R →ₐ[F] R} (D : SigmaDerivation σ) {a : R} {m n : ℕ}
    (hm : (D : R → R)^[m] a = 0) (hmn : m ≤ n) : (D : R → R)^[n] a = 0 := by
  have hsub : (n - m) + m = n := Nat.sub_add_cancel hmn
  rw [← hsub, Function.iterate_add_apply, hm, iterate_deriv_zero]

private theorem X_pow_prime_pow_mul_C {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {p : ℕ} (hp_prime : Nat.Prime p) [CharP F p]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hcomm : ∀ a : R, σ (D a) = D (σ a)) (m : ℕ) (r : R) :
    (X : OreExtension σ D) ^ (p ^ m) * C r =
      C ((σ : R → R)^[p ^ m] r) * X ^ (p ^ m) + C ((D : R → R)^[p ^ m] r) := by
  have hq : IsQSkewSigmaDerivation (1 : F) σ D :=
    isQSkewSigmaDerivation_one_of_commute (fun a ↦ (hcomm a).symm)
  rw [prop1_X_pow_mul_C hq (p ^ m) r]
  have hpm_pos : 0 < p ^ m := pow_pos hp_prime.pos m
  obtain ⟨t, ht⟩ : ∃ t : ℕ, p ^ m = t + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpm_pos)
  rw [Finset.sum_range_succ, ht, Finset.sum_range_succ', ← ht]
  have hmid :
      ∑ i ∈ Finset.range t,
        qBinom (1 : F) (p ^ m) (i + 1) •
          (C (σ := σ) (δ := D) ((σ : R → R)^[i + 1] ((D : R → R)^[p ^ m - (i + 1)] r)) *
            X ^ (i + 1)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hit : i < t := Finset.mem_range.mp hi
    have hne0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
    have hnepm : i + 1 ≠ p ^ m := by omega
    have hdvd : p ∣ (p ^ m).choose (i + 1) := hp_prime.dvd_choose_pow hne0 hnepm
    have hcast : (((p ^ m).choose (i + 1) : ℕ) : F) = 0 :=
      (CharP.cast_eq_zero_iff F p _).mpr hdvd
    rw [qBinom_one_eq_choose, hcast, zero_smul]
  rw [hmid, zero_add]
  simp only [qBinom_self, qBinom_zero_right, Nat.sub_self, Nat.sub_zero,
    Function.iterate_zero_apply, pow_zero, one_smul, mul_one, add_comm]

private theorem X_pow_mul_prime_pow_mul_C {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {p : ℕ} (hp_prime : Nat.Prime p) [CharP F p]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hcomm : ∀ a : R, σ (D a) = D (σ a)) {m : ℕ} {a : R}
    (hDa : (D : R → R)^[p ^ m] a = 0) (s : ℕ) :
    (X : OreExtension σ D) ^ (s * p ^ m) * C a =
      C ((σ : R → R)^[s * p ^ m] a) * X ^ (s * p ^ m) := by
  have hq : IsQSkewSigmaDerivation (1 : F) σ D :=
    isQSkewSigmaDerivation_one_of_commute (fun r ↦ (hcomm r).symm)
  induction s with
  | zero => simp
  | succ s ih =>
    have hD_iter : (D : R → R)^[p ^ m] ((σ : R → R)^[s * p ^ m] a) = 0 := by
      rw [isQSkew_iterate_deriv_iterate_sigma hq, one_pow, one_smul, hDa]
      clear ih
      induction (s * p ^ m) with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_zero]
    rw [Nat.succ_mul, add_comm, pow_add, mul_assoc, ih, ← mul_assoc,
      X_pow_prime_pow_mul_C hp_prime hcomm m, hD_iter, map_zero, add_zero, mul_assoc,
      ← pow_add, ← Function.iterate_add_apply]

private theorem X_pow_mul_C_neg_pow {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {M : ℕ} {a : R}
    (hMa : (X : OreExtension σ D) ^ M * C a = C a * X ^ M) (k : ℕ) :
    (X : OreExtension σ D) ^ M * C ((-a) ^ k) = C ((-a) ^ k) * X ^ M := by
  have hneg : (X : OreExtension σ D) ^ M * C (-a) = C (-a) * X ^ M := by
    rw [map_neg, mul_neg, neg_mul, hMa]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, C_mul, ← mul_assoc, ih, mul_assoc, hneg, ← mul_assoc]

private theorem wordSum_of_X_pow_commute {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {M : ℕ} {b : R}
    (hMb : (X : OreExtension σ D) ^ M * C b = C b * X ^ M) :
    OrePowerSeries.wordSum σ D M 0 b = b ∧
      ∀ j < M, OrePowerSeries.wordSum σ D j (M - j) b = 0 := by
  have hcoeff : ∀ j : ℕ,
      (if j ≤ M then OrePowerSeries.wordSum σ D j (M - j) b else 0) =
        if M = j then b else 0 := by
    intro j
    have h := congrArg (fun p : OreExtension σ D ↦ coeff p j) hMb
    rw [OrePowerSeries.coeff_X_pow_mul_C, C_mul_X_pow_eq_monomial, coeff_monomial] at h
    exact h
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hM := hcoeff M
    simpa only [le_refl, ↓reduceIte, Nat.sub_self] using hM
  · have hj' := hcoeff j
    have hle : j ≤ M := le_of_lt hj
    have hne : M ≠ j := Nat.ne_of_gt hj
    simpa only [hle, hne, ↓reduceIte] using hj'

private theorem coeff_mul_C_mul_X_pow_geometric {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    {hD : ∀ a : R, ∃ m : ℕ, 0 < m ∧ (D : R → R)^[m] a = 0}
    {M : ℕ} {a : R}
    (hMa : (X : OreExtension σ D) ^ M * C a = C a * X ^ M) (n : ℕ) :
    let f : OrePowerSeries σ D hD :=
      OrePowerSeries.ofOreExtension (C a * (X : OreExtension σ D) ^ M)
    let r : OrePowerSeries σ D hD :=
      OrePowerSeries.mk fun k ↦ if M ∣ k then (-a) ^ (k / M) else 0
    (f * r).coeff n = if M ≤ n then a * r.coeff (n - M) else 0 := by
  intro f r
  have hf : ∀ i : ℕ, f.coeff i = if M = i then a else 0 := fun i ↦ by
    rw [show f.coeff i = OreExtension.coeff (C a * (X : OreExtension σ D) ^ M) i from
      OrePowerSeries.coeff_ofOreExtension _ _, C_mul_X_pow_eq_monomial, coeff_monomial]
  have hws : ∀ k : ℕ,
      OrePowerSeries.wordSum σ D M 0 (r.coeff k) = r.coeff k ∧
        ∀ j < M, OrePowerSeries.wordSum σ D j (M - j) (r.coeff k) = 0 := by
    intro k
    have hrk : r.coeff k = if M ∣ k then (-a) ^ (k / M) else 0 := rfl
    rw [hrk]
    split_ifs with hMk
    · exact wordSum_of_X_pow_commute (X_pow_mul_C_neg_pow hMa (k / M))
    · exact ⟨map_zero _, fun j _ ↦ map_zero _⟩
  rw [OrePowerSeries.coeff_mul]
  have hterm : ∀ mj ∈ Finset.antidiagonal n,
      (∑ᶠ t : ℕ, f.coeff (mj.1 + t) * OrePowerSeries.wordSum σ D mj.1 t (r.coeff mj.2)) =
        if mj.1 = M then a * r.coeff mj.2 else 0 := by
    intro mj _
    by_cases h1 : mj.1 = M
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)), h1]
      rw [finsum_eq_single _ 0]
      · rw [add_zero, hf M, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), (hws mj.2).1]
      · intro t ht
        have hne : M ≠ M + t := by omega
        rw [hf (M + t), ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
      by_cases hlt : mj.1 < M
      · rw [finsum_eq_single _ (M - mj.1)]
        · rw [(hws mj.2).2 mj.1 hlt, mul_zero]
        · intro t ht
          have hne : M ≠ mj.1 + t := by omega
          rw [hf (mj.1 + t), ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), zero_mul]
      · refine finsum_eq_zero_of_forall_eq_zero fun t ↦ ?_
        have hne : M ≠ mj.1 + t := by omega
        rw [hf (mj.1 + t), ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), zero_mul]
  rw [Finset.sum_congr rfl hterm]
  by_cases hMn : M ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hMn))]
    rw [Finset.sum_eq_single (M, n - M)]
    · simp
    · rintro ⟨m, l⟩ hml hne
      rw [Finset.mem_antidiagonal] at hml
      have hmM : m ≠ M := fun hm ↦ hne (Prod.ext hm (by omega))
      simp [hmM]
    · intro hmem
      exact False.elim (hmem (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hMn)))
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hMn h))]
    refine Finset.sum_eq_zero fun mj hmj ↦ ?_
    rw [Finset.mem_antidiagonal] at hmj
    have hmM : mj.1 ≠ M := by omega
    simp [hmM]

private theorem one_add_mul_geometric_eq_one {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    {hD : ∀ a : R, ∃ m : ℕ, 0 < m ∧ (D : R → R)^[m] a = 0}
    {M : ℕ} (hM : 0 < M) {a : R}
    (hMa : (X : OreExtension σ D) ^ M * C a = C a * X ^ M) :
    (1 + OrePowerSeries.ofOreExtension (hD := hD) (C a * (X : OreExtension σ D) ^ M)) *
      OrePowerSeries.mk (σ := σ) (D := D) (hD := hD)
        (fun k ↦ if M ∣ k then (-a) ^ (k / M) else 0) = 1 := by
  set f : OrePowerSeries σ D hD :=
    OrePowerSeries.ofOreExtension (C a * (X : OreExtension σ D) ^ M)
  set r : OrePowerSeries σ D hD :=
    OrePowerSeries.mk fun k ↦ if M ∣ k then (-a) ^ (k / M) else 0
  ext n
  rw [add_mul, one_mul, OrePowerSeries.coeff_add, coeff_mul_C_mul_X_pow_geometric hMa n,
    OrePowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ M ≤ 0 := Nat.not_le_of_gt hM
    simp only [hnot, ↓reduceIte, add_zero, r, dvd_zero, Nat.zero_div, pow_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn0 h))]
    by_cases hMn : M ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hMn))]
      have hdvd_iff : M ∣ n ↔ M ∣ (n - M) :=
        ⟨fun h ↦ Nat.dvd_sub h (dvd_refl M),
          fun h ↦ by rw [← Nat.sub_add_cancel hMn]; exact dvd_add h (dvd_refl M)⟩
      by_cases hdvd : M ∣ n
      · have hdvd' : M ∣ (n - M) := hdvd_iff.mp hdvd
        have hdiv : n / M = (n - M) / M + 1 := by
          rw [Nat.div_eq_sub_div hM hMn]
        simp only [r, hdvd, hdvd', ↓reduceIte, hdiv, pow_succ', neg_mul, neg_add_cancel]
      · have hdvd' : ¬ M ∣ (n - M) := fun h ↦ hdvd (hdvd_iff.mpr h)
        simp only [r, hdvd, hdvd', ↓reduceIte, mul_zero, add_zero]
    · have hndvd : ¬ M ∣ n := fun h ↦ hMn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      simp only [r, hMn, hndvd, ↓reduceIte, add_zero]

/-- **Theorem 3 (`\label{t4}`, `main.tex:478-526`)**: Let $R$ be an algebra over a field $F$ of
characteristic $p > 0$, $\sigma$ be a locally torsion automorphism of $R$, and $D$ be a locally
nilpotent $\sigma$-derivation on $R$. If $\sigma D = D \sigma$, then every element of
$J(R[x;\sigma,D]) \cap R$ is nilpotent. -/
theorem theorem3_jacobson_inter_nil {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {p : ℕ} (hp : 0 < p) [CharP F p]
    (σ : R ≃ₐ[F] R) (D : SigmaDerivation σ.toAlgHom)
    (hσ : IsLocallyTorsion σ) (hD : IsLocallyNilpotent D)
    (hcomm : ∀ a : R, σ (D a) = D (σ a)) :
    ∀ a ∈ jacobsonInterIdeal σ.toAlgHom D, IsNilpotent a := by
  have hp_prime : Nat.Prime p :=
    (CharP.char_is_prime_or_zero F p).resolve_right (Nat.ne_of_gt hp)
  have hD' : ∀ r : R, ∃ m : ℕ, 0 < m ∧ (D : R → R)^[m] r = 0 :=
    (isLocallyNilpotent_iff (D : R → R)).mp hD
  intro a ha
  obtain ⟨m₁, hm₁_pos, hm₁⟩ := (isLocallyTorsion_iff σ).mp hσ a
  obtain ⟨m₂, hm₂_pos, hm₂⟩ := hD' a
  let m : ℕ := m₁ * m₂
  have hm_pos : 0 < m := Nat.mul_pos hm₁_pos hm₂_pos
  have hσ_m : (σ.toAlgHom : R → R)^[m] a = a := by
    have hmul : m = m₂ * m₁ := Nat.mul_comm m₁ m₂
    rw [hmul]
    exact iterate_fixed_mul (σ.toAlgHom : R → R) hm₁ m₂
  have hm₂_le_pm : m₂ ≤ p ^ m := by
    have h1 : m₂ ≤ m := Nat.le_mul_of_pos_left m₂ hm₁_pos
    have h2 : m < 2 ^ m := Nat.lt_two_pow_self
    have h3 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp_prime.two_le m
    omega
  have hD_pm : (D : R → R)^[p ^ m] a = 0 :=
    iterate_deriv_eq_zero_of_le D hm₂ hm₂_le_pm
  let M : ℕ := m * p ^ m
  have hM_pos : 0 < M := Nat.mul_pos hm_pos (pow_pos hp_prime.pos m)
  have hσ_M : (σ.toAlgHom : R → R)^[M] a = a := by
    have hmul : M = p ^ m * m := Nat.mul_comm m (p ^ m)
    rw [hmul]
    exact iterate_fixed_mul (σ.toAlgHom : R → R) hσ_m (p ^ m)
  have hMa : (X : OreExtension σ.toAlgHom D) ^ M * C a = C a * X ^ M := by
    have h := X_pow_mul_prime_pow_mul_C hp_prime hcomm hD_pm m
    simpa only [M, hσ_M] using h
  have haJ : (C a : OreExtension σ.toAlgHom D) ∈ Ring.jacobson (OreExtension σ.toAlgHom D) :=
    mem_jacobsonInterIdeal_iff.mp ha
  have hunit : IsUnit (1 + (C a : OreExtension σ.toAlgHom D) * X ^ M) :=
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp haJ) (X ^ M)
  obtain ⟨u, hu⟩ := hunit
  let v : OreExtension σ.toAlgHom D := ↑(u⁻¹)
  have hv_mul : v * (1 + C a * (X : OreExtension σ.toAlgHom D) ^ M) = 1 := by
    change (↑(u⁻¹) : OreExtension σ.toAlgHom D) * (1 + C a * X ^ M) = 1
    rw [← hu]
    exact Units.inv_mul u
  set f : OrePowerSeries σ.toAlgHom D hD' :=
    OrePowerSeries.ofOreExtension (C a * (X : OreExtension σ.toAlgHom D) ^ M)
  set r : OrePowerSeries σ.toAlgHom D hD' :=
    OrePowerSeries.mk fun k ↦ if M ∣ k then (-a) ^ (k / M) else 0
  have hfr : (1 + f) * r = 1 := one_add_mul_geometric_eq_one hM_pos hMa
  have hvf : OrePowerSeries.ofOreExtension (hD := hD') v * (1 + f) = 1 := by
    have h := congrArg (OrePowerSeries.ofOreExtension (hD := hD')) hv_mul
    simpa only [map_mul, map_add, map_one, f] using h
  have hvr : OrePowerSeries.ofOreExtension (hD := hD') v = r := by
    calc OrePowerSeries.ofOreExtension (hD := hD') v
        = OrePowerSeries.ofOreExtension (hD := hD') v * 1 := (mul_one _).symm
      _ = OrePowerSeries.ofOreExtension (hD := hD') v * ((1 + f) * r) := by rw [hfr]
      _ = (OrePowerSeries.ofOreExtension (hD := hD') v * (1 + f)) * r := (mul_assoc _ _ _).symm
      _ = 1 * r := by rw [hvf]
      _ = r := one_mul r
  let d : ℕ := v.natDegree + 1
  have hdeg_lt : v.natDegree < d * M := by
    have hd_le : d ≤ d * M := Nat.le_mul_of_pos_right d hM_pos
    omega
  have hcoeff_eq := congrArg (fun s : OrePowerSeries σ.toAlgHom D hD' ↦ s.coeff (d * M)) hvr
  rw [OrePowerSeries.coeff_ofOreExtension, coeff_eq_zero_of_natDegree_lt hdeg_lt] at hcoeff_eq
  have hdvd : M ∣ d * M := dvd_mul_left M d
  have hdiv : d * M / M = d := Nat.mul_div_cancel d hM_pos
  simp only [r, hdvd, ↓reduceIte, hdiv] at hcoeff_eq
  refine ⟨d, ?_⟩
  have hpow : a ^ d = (-1 : R) ^ d * (-a) ^ d := by
    rw [← (Commute.neg_one_left (-a)).mul_pow, neg_one_mul, neg_neg]
  rw [hpow, ← hcoeff_eq, mul_zero]

/-- **Theorem 3 (`\label{t4}`, `main.tex:478-526`), ideal formulation**: Under the hypotheses of
Theorem 3, $J(R[x;\sigma,D]) \cap R$ is a nil two-sided ideal of $R$, hence contained in the upper
nilradical `Ring.upperNilradical R`. -/
theorem theorem3_jacobson_inter_le_upperNilradical {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {p : ℕ} (hp : 0 < p) [CharP F p]
    (σ : R ≃ₐ[F] R) (D : SigmaDerivation σ.toAlgHom)
    (hσ : IsLocallyTorsion σ) (hD : IsLocallyNilpotent D)
    (hcomm : ∀ a : R, σ (D a) = D (σ a)) :
    jacobsonInterIdeal σ.toAlgHom D ≤ Ring.upperNilradical R :=
  Ring.le_upperNilradical_of_forall_isNilpotent
    (theorem3_jacobson_inter_nil hp σ D hσ hD hcomm)

/-! ### 3. Concrete Non-Vacuity Witness in Characteristic $2$ -/

private noncomputable def swapAlgEquivF2Poly :
    (Polynomial (ZMod 2) × Polynomial (ZMod 2)) ≃ₐ[ZMod 2]
      (Polynomial (ZMod 2) × Polynomial (ZMod 2)) where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private noncomputable def swapDiffSigmaDerivF2Poly :
    SigmaDerivation swapAlgEquivF2Poly.toAlgHom where
  toFun x := (x.2 - x.1, x.1 - x.2)
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  map_smul' c x := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub]
  map_one' := by
    refine Prod.ext ?_ ?_ <;> exact sub_self 1
  leibniz' x y := by
    refine Prod.ext ?_ ?_
    · change x.2 * y.2 - x.1 * y.1 = x.2 * (y.2 - y.1) + (x.2 - x.1) * y.1
      ring
    · change x.1 * y.1 - x.2 * y.2 = x.1 * (y.1 - y.2) + (x.1 - x.2) * y.2
      ring

/-- **Non-vacuity witness for Theorem 3 (`\label{t4}`, `main.tex:478-526`)**: On the
infinite-dimensional characteristic-$2$ algebra $R = \mathbb{F}_2[t] \times \mathbb{F}_2[t]$, the
coordinate swap $\sigma(f, g) = (g, f)$ and the $\sigma$-derivation $D = \sigma - \mathrm{id}$
satisfy all hypotheses of Theorem 3 with $\sigma \neq \mathrm{id}$ and $D \neq 0$, and Theorem 3
yields $J(R[x;\sigma,D]) \cap R = 0$. -/
theorem theorem3_nonvacuity_witness :
    let R := Polynomial (ZMod 2) × Polynomial (ZMod 2)
    ∃ (σ : R ≃ₐ[ZMod 2] R) (D : SigmaDerivation σ.toAlgHom),
      (∃ a : R, σ a ≠ a) ∧
      (∃ a : R, D a ≠ 0) ∧
      IsLocallyTorsion σ ∧
      IsLocallyNilpotent D ∧
      (∀ a : R, σ (D a) = D (σ a)) ∧
      jacobsonInterIdeal σ.toAlgHom D = ⊥ := by
  have hprime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htwo : ∀ p : Polynomial (ZMod 2), p + p = 0 := fun p ↦ by
    have h2 : (1 + 1 : ZMod 2) = 0 := rfl
    calc p + p = (1 + 1 : ZMod 2) • p := by rw [add_smul, one_smul]
      _ = (0 : ZMod 2) • p := by rw [h2]
      _ = 0 := zero_smul _ _
  have hσ : IsLocallyTorsion swapAlgEquivF2Poly := by
    rw [isLocallyTorsion_iff]
    intro a
    exact ⟨2, by decide, by rcases a with ⟨f, g⟩; rfl⟩
  have hD : IsLocallyNilpotent swapDiffSigmaDerivF2Poly := by
    rw [isLocallyNilpotent_iff]
    intro a
    refine ⟨2, by decide, ?_⟩
    rcases a with ⟨f, g⟩
    change ((f - g) - (g - f), (g - f) - (f - g)) = (0, 0)
    refine Prod.ext ?_ ?_
    · calc (f - g) - (g - f) = (f + f) - (g + g) := by abel
        _ = 0 - 0 := by rw [htwo f, htwo g]
        _ = 0 := sub_self 0
    · calc (g - f) - (f - g) = (g + g) - (f + f) := by abel
        _ = 0 - 0 := by rw [htwo g, htwo f]
        _ = 0 := sub_self 0
  have hcomm : ∀ a, swapAlgEquivF2Poly (swapDiffSigmaDerivF2Poly a) =
      swapDiffSigmaDerivF2Poly (swapAlgEquivF2Poly a) := fun ⟨_, _⟩ ↦ rfl
  refine ⟨swapAlgEquivF2Poly, swapDiffSigmaDerivF2Poly, ?_, ?_, hσ, hD, hcomm, ?_⟩
  · refine ⟨(1, 0), ?_⟩
    intro h
    exact zero_ne_one (congrArg Prod.fst h)
  · refine ⟨(1, 0), ?_⟩
    intro h
    have h1 := congrArg Prod.snd h
    change (1 : Polynomial (ZMod 2)) - 0 = 0 at h1
    rw [sub_zero] at h1
    exact one_ne_zero h1
  · have hnil := theorem3_jacobson_inter_nil (p := 2) (by decide)
      swapAlgEquivF2Poly swapDiffSigmaDerivF2Poly hσ hD hcomm
    rw [eq_bot_iff]
    intro a ha
    obtain ⟨n, hn⟩ := hnil a ha
    have h1 : a.1 ^ n = 0 := congrArg Prod.fst hn
    have h2 : a.2 ^ n = 0 := congrArg Prod.snd hn
    rw [Ideal.mem_bot]
    exact Prod.ext (eq_zero_of_pow_eq_zero h1) (eq_zero_of_pow_eq_zero h2)

end Papers.arxiv_2405_16342
