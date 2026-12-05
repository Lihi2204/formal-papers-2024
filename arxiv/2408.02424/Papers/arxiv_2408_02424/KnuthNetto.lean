module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Bisnomial.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2408_02424.SymmetricMahonian
public import Papers.arxiv_2408_02424.TypeBMahonian

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Int

/-!
# The Knuth–Netto Formula for Mahonian Numbers of Type $B$

Formalizes Subsection 3.1 of Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`):

- Pentagonal identity `pentagonal_neg_nat`, Euler's pentagonal number theorem
  (`hasProd_eulerPentagonal`, `hasSum_eulerPentagonal_int`, `hasSum_eulerPentagonal_nat`), and its
  $q \mapsto q^2$ analogue `evenPentagonalSeries` (`hasProd_one_sub_X_pow_two_mul`,
  `hasSum_evenPentagonalSeries`, `hasSum_evenPentagonalSeries_nat`).
- Integer-argument binomial helper `knuthBinom` with finite-support convergence
  (`hasSum_knuthNetto_term`, `summable_knuthNetto_term`).
- Classical Knuth–Netto formula (`symmMahonian_knuthNetto`, `symmMahonian_knuthNetto_finset`),
  type-$B$ generating-function factorization `sum_typeBMahonian_eq_prod_mul_invOneSubPow`,
  sharp degree-$2n + 1$ type-$B$ Knuth–Netto formula
  (`typeBMahonian_knuthNetto_of_le_two_mul_add_one`), printed-range specialization
  `typeBMahonian_knuthNetto`, and worked evaluation `i_B(4, 7) = 44`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`, lines 403–468):
- Classical Knuth–Netto (`\label{KN}`, lines 408–418): `knuthBinom`, `symmMahonian_knuthNetto`,
  `symmMahonian_knuthNetto_finset`.
- Euler's pentagonal number theorem (`\label{Euler}`, lines 423–427): `hasProd_eulerPentagonal`,
  `hasSum_eulerPentagonal_int`, `hasSum_eulerPentagonal_nat`.
- Even pentagonal corollary (`\label{cre}`, lines 431–435):
  `evenPentagonalSeries`, `hasProd_one_sub_X_pow_two_mul`, `hasSum_evenPentagonalSeries`,
  `hasSum_evenPentagonalSeries_nat`.
- Type-$B$ Knuth–Netto formula (`\label{knuth-netto}`, lines 437–461):
  `sum_typeBMahonian_eq_prod_mul_invOneSubPow`, `typeBMahonian_knuthNetto_of_le_two_mul_add_one`,
  `typeBMahonian_knuthNetto_finset_of_le_two_mul_add_one`, `typeBMahonian_knuthNetto`.
- Worked example (`(n, k) = (4, 7)`, lines 463–467): `typeBMahonian_four_seven`,
  `typeBMahonian_four_seven_knuthNetto`.

## Formalization Notes

Theorem `\label{knuth-netto}` (`paper.tex:437`) states $0 \le k \le n$, while the worked example
(`paper.tex:465`) evaluates $(n, k) = (4, 7)$ with $7 > 4$ and prints $\binom{9}{5}$ in place of
$\binom{4 + 7 - 1}{7} = \binom{10}{7} = 120$. The formula holds sharply on $0 \le k \le 2n + 1$
(`typeBMahonian_knuthNetto_of_le_two_mul_add_one`), and `typeBMahonian_four_seven_knuthNetto`
proves the corrected evaluation $120 - 20 - 56 = 44$; `Errata.lean` refutes the printed expression
and proves sharpness at $(1, 4)$.
-/

public section

namespace Papers.arxiv_2408_02424

open PaperLib PowerSeries
open scoped Finset PowerSeries PowerSeries.WithPiTopology

private lemma pentagonal_zero_eq : pentagonal 0 = 0 := by rw [pentagonal_def]; decide

/-- Negative-index pentagonal identity $u_{-j} = u_j + j$ for `j : ℕ`. -/
theorem pentagonal_neg_nat (j : ℕ) : pentagonal (-(j : ℤ)) = pentagonal (j : ℤ) + j := by
  have h1 := two_mul_natCast_pentagonal (j : ℤ)
  have h2 := two_mul_natCast_pentagonal_neg (j : ℤ)
  have h3 : (j : ℤ) * (3 * j + 1) = j * (3 * j - 1) + 2 * j := by ring
  exact_mod_cast (show (pentagonal (-(j : ℤ)) : ℤ) = pentagonal (j : ℤ) + j by omega)

private lemma two_mul_pentagonal_nat (j : ℕ) : 2 * pentagonal (j : ℤ) = j * (3 * j - 1) := by
  rcases j with _ | m; · simp [pentagonal_zero_eq]
  have h := two_mul_natCast_pentagonal ((m + 1 : ℕ) : ℤ)
  have hsub : ((3 * (m + 1) - 1 : ℕ) : ℤ) = 3 * ((m + 1 : ℕ) : ℤ) - 1 := by omega
  exact Int.ofNat.inj (by push_cast [hsub]; simpa using h)

private lemma two_mul_pentagonal_neg_nat (j : ℕ) : 2 * pentagonal (-(j : ℤ)) = j * (3 * j + 1) := by
  exact_mod_cast two_mul_natCast_pentagonal_neg (j : ℤ)

private lemma pentagonal_nat_eq (j : ℕ) : pentagonal (j : ℤ) = j * (3 * j - 1) / 2 := by
  rw [← two_mul_pentagonal_nat j, Nat.mul_div_right _ Nat.zero_lt_two]

private lemma pentagonal_neg_nat_eq (j : ℕ) : pentagonal (-(j : ℤ)) = j * (3 * j + 1) / 2 := by
  rw [← two_mul_pentagonal_neg_nat j, Nat.mul_div_right _ Nat.zero_lt_two]

private lemma le_pentagonal_nat (j : ℕ) : j ≤ pentagonal (j : ℤ) := by
  rcases j with _ | m; · simp [pentagonal_zero_eq]
  have := two_mul_pentagonal_nat (m + 1); have : 2 ≤ 3 * (m + 1) - 1 := by omega
  nlinarith

private lemma coeff_mul_prod_one_sub_X_pow_of_forall_lt {R : Type*} [CommRing R] (f : R⟦X⟧)
    (t : Finset ℕ) (d : ℕ) (ht : ∀ j ∈ t, d < j + 1) :
    (f * ∏ j ∈ t, (1 - X ^ (j + 1))).coeff d = f.coeff d := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, mul_right_comm f (1 - X ^ (a + 1)), mul_sub, mul_one,
      map_sub, mul_comm _ (X ^ (a + 1)), coeff_X_pow_mul']
    simp only [not_le.mpr (ht a (Finset.mem_insert_self a s)), ↓reduceIte, sub_zero]
    exact ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)

private lemma coeff_prod_range_one_sub_X_pow_eq (R : Type*) [CommRing R] {n d : ℕ} (hd : d ≤ n) :
    (∏ j ∈ Finset.range n, (1 - X ^ (j + 1) : R⟦X⟧)).coeff d = (pentagonalSeries R).coeff d := by
  classical
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq R d)
  let s : Finset ℕ := s₀ ∪ Finset.range n
  rw [← hs₀ s Finset.subset_union_left,
    ← Finset.prod_sdiff (Finset.subset_union_right : Finset.range n ⊆ s), mul_comm]
  refine (coeff_mul_prod_one_sub_X_pow_of_forall_lt _ _ d fun j hj ↦ ?_).symm
  have hjnot := (Finset.mem_sdiff.mp hj).2; rw [Finset.mem_range] at hjnot; omega

private lemma coeff_one_add_sum_pentagonal_eq (R : Type*) [CommRing R] {N d : ℕ} (hd : d ≤ N) :
    ((1 : R⟦X⟧) + ∑ j ∈ Finset.Icc 1 N,
        (-1 : R⟦X⟧) ^ j * (X ^ pentagonal (j : ℤ) + X ^ pentagonal (-(j : ℤ)))).coeff d =
      (pentagonalSeries R).coeff d := by
  rw [map_add, map_sum]
  have hterm : ∀ j : ℕ, ((-1 : R⟦X⟧) ^ j * (X ^ pentagonal (j : ℤ) +
      X ^ pentagonal (-(j : ℤ)))).coeff d = (-1 : R) ^ j * ((if d = pentagonal (j : ℤ) then 1
        else 0) + (if d = pentagonal (-(j : ℤ)) then 1 else 0)) := fun j ↦ by
    rw [show (-1 : R⟦X⟧) ^ j = C ((-1 : R) ^ j) by simp, coeff_C_mul, map_add, coeff_X_pow,
      coeff_X_pow]
  simp_rw [hterm]
  rcases eq_or_ne d 0 with rfl | hd0
  · have hp0 : (pentagonalSeries R).coeff 0 = 1 := by
      simpa [pentagonal_zero_eq] using coeff_pentagonalSeries_pentagonal (R := R) 0
    rw [show (1 : R⟦X⟧).coeff 0 = 1 by simp, hp0, Finset.sum_eq_zero (fun j hj ↦ ?_), add_zero]
    rw [Finset.mem_Icc] at hj; have := le_pentagonal_nat j
    simp [show 0 ≠ pentagonal (j : ℤ) by omega,
      show 0 ≠ pentagonal (-(j : ℤ)) by rw [pentagonal_neg_nat]; omega]
  · rw [show (1 : R⟦X⟧).coeff d = 0 by simp [coeff_one, hd0], zero_add]
    by_cases hmem : d ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hmem
      rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
      have hk0 : k ≠ 0 := fun hk ↦ hd0 (hk ▸ pentagonal_zero_eq)
      have hjle : k.natAbs ≤ N := by
        have := le_pentagonal_nat k.natAbs
        rcases Int.natAbs_eq k with h | h <;> rw [h] at hd
        · omega
        · rw [pentagonal_neg_nat] at hd; omega
      rw [Finset.sum_eq_single k.natAbs]
      · simp only [pentagonal_inj]; have := Int.natAbs_eq k; split_ifs <;> first | omega | simp
      · intro j _ hjne; simp only [pentagonal_inj]
        simp [show k ≠ (j : ℤ) by omega, show k ≠ -(j : ℤ) by omega]
      · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hk0, hjle⟩) hnot
    · rw [coeff_pentagonalSeries_eq_zero R hmem]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [show d ≠ pentagonal (j : ℤ) from fun h ↦ hmem ⟨j, h.symm⟩,
          show d ≠ pentagonal (-(j : ℤ)) from fun h ↦ hmem ⟨-j, h.symm⟩]

private lemma hasSum_paired_nat_of_coeff {R : Type*} [CommRing R] [TopologicalSpace R]
    (S : R⟦X⟧) (e₁ e₂ : ℕ → ℕ) (hle : ∀ k : ℕ, 1 ≤ k → k ≤ e₁ k ∧ k ≤ e₂ k)
    (hpart : ∀ d : ℕ, ((1 : R⟦X⟧) + ∑ k ∈ Finset.Icc 1 d,
      (-1 : R⟦X⟧) ^ k * (X ^ e₁ k + X ^ e₂ k)).coeff d = S.coeff d) :
    HasSum (fun k : ℕ ↦ if k = 0 then (1 : R⟦X⟧) else
      (-1 : R⟦X⟧) ^ k * (X ^ e₁ k + X ^ e₂ k)) S := by
  classical
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  let s : Finset ℕ := insert 0 (Finset.Icc 1 d)
  have hz : ∀ k ∉ s, (if k = 0 then (1 : R⟦X⟧) else
      (-1 : R⟦X⟧) ^ k * (X ^ e₁ k + X ^ e₂ k)).coeff d = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := fun h ↦ hk (h ▸ Finset.mem_insert_self 0 _)
    have hkIcc : k ∉ Finset.Icc 1 d := fun h ↦ hk (Finset.mem_insert_of_mem h)
    rw [Finset.mem_Icc] at hkIcc; obtain ⟨h1, h2⟩ := hle k (by omega)
    simp only [hk0, ↓reduceIte]
    rw [show (-1 : R⟦X⟧) ^ k = C ((-1 : R) ^ k) by simp, coeff_C_mul, map_add, coeff_X_pow,
      coeff_X_pow]
    simp [show d ≠ e₁ k by omega, show d ≠ e₂ k by omega]
  have hsum : ∑ k ∈ s, (if k = 0 then (1 : R⟦X⟧) else
      (-1 : R⟦X⟧) ^ k * (X ^ e₁ k + X ^ e₂ k)).coeff d = S.coeff d := by
    rw [← map_sum, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 d), ← hpart d]
    simp only [↓reduceIte]
    refine congrArg (fun x ↦ ((1 : R⟦X⟧) + x).coeff d) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk; simp [show k ≠ 0 by omega]
  exact hsum ▸ hasSum_sum_of_ne_finset_zero hz

/-- Euler's pentagonal number theorem (infinite product identity for `pentagonalSeries R`). -/
theorem hasProd_eulerPentagonal (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun j : ℕ ↦ (1 - X ^ (j + 1) : R⟦X⟧)) (pentagonalSeries R) :=
  WithPiTopology.hasProd_one_sub_X_pow R

/-- Euler's pentagonal number theorem (bilateral infinite series over `ℤ`). -/
theorem hasSum_eulerPentagonal_int (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (Int.negOnePow k : R⟦X⟧) * X ^ pentagonal k) (pentagonalSeries R) :=
  WithPiTopology.hasSum_pentagonalSeries R

/-- Euler's pentagonal number theorem (paired positive-index series over `ℕ`). -/
theorem hasSum_eulerPentagonal_nat (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ if k = 0 then (1 : R⟦X⟧) else
      (-1 : R⟦X⟧) ^ k * (X ^ (k * (3 * k - 1) / 2) + X ^ (k * (3 * k + 1) / 2)))
      (pentagonalSeries R) := by
  refine hasSum_paired_nat_of_coeff (pentagonalSeries R) (fun k ↦ k * (3 * k - 1) / 2)
    (fun k ↦ k * (3 * k + 1) / 2) (fun k _ ↦ by
      rw [← pentagonal_nat_eq, ← pentagonal_neg_nat_eq, pentagonal_neg_nat]
      have := le_pentagonal_nat k; omega) fun d ↦ ?_
  simp_rw [← pentagonal_nat_eq, ← pentagonal_neg_nat_eq]
  exact coeff_one_add_sum_pentagonal_eq R le_rfl

/-- The $q \mapsto q^2$ pentagonal power series $\sum_{k \in \mathbb{Z}} (-1)^k X^{2 u_k}$. -/
noncomputable def evenPentagonalSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  (pentagonalSeries R).subst (X ^ 2)

lemma evenPentagonalSeries_def (R : Type*) [CommRing R] :
    evenPentagonalSeries R = (pentagonalSeries R).subst (X ^ 2) := by rfl

@[simp] theorem coeff_evenPentagonalSeries_two_mul (R : Type*) [CommRing R] (n : ℕ) :
    (evenPentagonalSeries R).coeff (2 * n) = (pentagonalSeries R).coeff n := by
  rw [evenPentagonalSeries_def, coeff_subst_X_pow (by decide : 2 ≠ 0)]; simp [dvd_mul_right 2 n]

/-- Odd-degree coefficients of `evenPentagonalSeries R` vanish. -/
theorem coeff_evenPentagonalSeries_odd (R : Type*) [CommRing R] {n : ℕ} (hn : ¬ 2 ∣ n) :
    (evenPentagonalSeries R).coeff n = 0 := by
  rw [evenPentagonalSeries_def, coeff_subst_X_pow (by decide : 2 ≠ 0)]; simp [hn]

@[simp] theorem coeff_evenPentagonalSeries_two_mul_add_one (R : Type*) [CommRing R] (n : ℕ) :
    (evenPentagonalSeries R).coeff (2 * n + 1) = 0 := coeff_evenPentagonalSeries_odd R (by omega)

/-- Coefficient of `evenPentagonalSeries R` at `2 * pentagonal k` equals `(-1)^k`. -/
theorem coeff_evenPentagonalSeries_two_mul_pentagonal (R : Type*) [CommRing R] (k : ℤ) :
    (evenPentagonalSeries R).coeff (2 * pentagonal k) = Int.negOnePow k := by
  rw [coeff_evenPentagonalSeries_two_mul, coeff_pentagonalSeries_pentagonal]

/-- Coefficients of `evenPentagonalSeries R` outside `{2 * pentagonal k | k : ℤ}` vanish. -/
theorem coeff_evenPentagonalSeries_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    (hn : n ∉ Set.range (fun k : ℤ ↦ 2 * pentagonal k)) : (evenPentagonalSeries R).coeff n = 0 := by
  by_cases hdvd : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hdvd; rw [coeff_evenPentagonalSeries_two_mul]
    exact coeff_pentagonalSeries_eq_zero R fun ⟨k, hk⟩ ↦ hn ⟨k, congrArg (2 * ·) hk⟩
  · exact coeff_evenPentagonalSeries_odd R hdvd

private noncomputable def substSqHom (R : Type*) [CommRing R] : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  substAlgHom (HasSubst.X_pow (by decide : 2 ≠ 0))

private lemma subst_X_sq_eq (R : Type*) [CommRing R] (f : R⟦X⟧) :
    f.subst (X ^ 2) = substSqHom R f :=
  (congrFun (coe_substAlgHom (HasSubst.X_pow (by decide : 2 ≠ 0))) f).symm

private lemma subst_X_sq_prod_one_sub (R : Type*) [CommRing R] (s : Finset ℕ) :
    (∏ j ∈ s, (1 - X ^ (j + 1) : R⟦X⟧)).subst (X ^ 2) =
      ∏ j ∈ s, (1 - X ^ (2 * (j + 1)) : R⟦X⟧) := by
  rw [subst_X_sq_eq, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp only [substSqHom, map_sub, map_one, map_pow, substAlgHom_X, ← pow_mul]

/-- Sharp finite-product agreement: $\prod_{j = 1}^n (1 - X^{2j})$ agrees with
`evenPentagonalSeries R` up to degree `2 * n + 1`. -/
theorem coeff_prod_range_one_sub_X_pow_two_mul_eq (R : Type*) [CommRing R] {n d : ℕ}
    (hd : d ≤ 2 * n + 1) :
    (∏ j ∈ Finset.range n, (1 - X ^ (2 * (j + 1)) : R⟦X⟧)).coeff d =
      (evenPentagonalSeries R).coeff d := by
  rw [← subst_X_sq_prod_one_sub, coeff_subst_X_pow (by decide : 2 ≠ 0)]
  by_cases hdvd : 2 ∣ d
  · obtain ⟨m, rfl⟩ := hdvd
    simp [dvd_mul_right 2 m, coeff_prod_range_one_sub_X_pow_eq R (by omega : m ≤ n)]
  · simp [hdvd, coeff_evenPentagonalSeries_odd R hdvd]

private lemma coeff_prod_one_sub_X_pow_two_mul_eventually_eq (R : Type*) [CommRing R] (d : ℕ) :
    ∀ᶠ s in Filter.atTop, (∏ j ∈ s, (1 - X ^ (2 * (j + 1)) : R⟦X⟧)).coeff d =
      (evenPentagonalSeries R).coeff d := by
  by_cases hdvd : 2 ∣ d
  · obtain ⟨m, rfl⟩ := hdvd
    refine (coeff_prod_one_sub_X_pow_eventually_eq R m).mono fun s hs ↦ ?_
    rw [← subst_X_sq_prod_one_sub, coeff_subst_X_pow (by decide : 2 ≠ 0)]
    simp [dvd_mul_right 2 m, hs]
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [← subst_X_sq_prod_one_sub, coeff_subst_X_pow (by decide : 2 ≠ 0)]
    simp [hdvd, coeff_evenPentagonalSeries_odd R hdvd]

private lemma coeff_one_add_sum_evenPentagonal_eq (R : Type*) [CommRing R] {N d : ℕ}
    (hd : d ≤ 2 * N + 1) :
    ((1 : R⟦X⟧) + ∑ j ∈ Finset.Icc 1 N, (-1 : R⟦X⟧) ^ j *
        (X ^ (2 * pentagonal (j : ℤ)) + X ^ (2 * pentagonal (-(j : ℤ))))).coeff d =
      (evenPentagonalSeries R).coeff d := by
  have hsub : ((1 : R⟦X⟧) + ∑ j ∈ Finset.Icc 1 N, (-1 : R⟦X⟧) ^ j *
      (X ^ pentagonal (j : ℤ) + X ^ pentagonal (-(j : ℤ)))).subst (X ^ 2) =
      (1 : R⟦X⟧) + ∑ j ∈ Finset.Icc 1 N,
        (-1 : R⟦X⟧) ^ j * (X ^ (2 * pentagonal (j : ℤ)) + X ^ (2 * pentagonal (-(j : ℤ)))) := by
    rw [subst_X_sq_eq, map_add, map_one, map_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, map_neg, map_one, map_add, map_pow, map_pow]
    simp only [substSqHom, substAlgHom_X, ← pow_mul]
  rw [← hsub, coeff_subst_X_pow (by decide : 2 ≠ 0)]
  by_cases hdvd : 2 ∣ d
  · obtain ⟨m, rfl⟩ := hdvd
    simp [dvd_mul_right 2 m, coeff_one_add_sum_pentagonal_eq R (by omega : m ≤ N)]
  · simp [hdvd, coeff_evenPentagonalSeries_odd R hdvd]

/-- Even-exponent pentagonal number theorem (infinite product identity for
`evenPentagonalSeries R`). -/
theorem hasProd_one_sub_X_pow_two_mul (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun j : ℕ ↦ (1 - X ^ (2 * (j + 1)) : R⟦X⟧)) (evenPentagonalSeries R) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq
    (by simpa using coeff_prod_one_sub_X_pow_two_mul_eventually_eq R d)

/-- Even-exponent pentagonal number theorem (bilateral infinite series over `ℤ`). -/
theorem hasSum_evenPentagonalSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (Int.negOnePow k : R⟦X⟧) * X ^ (2 * pentagonal k))
      (evenPentagonalSeries R) := by
  have hinj : Function.Injective (fun k : ℤ ↦ 2 * pentagonal k) :=
    fun _ _ h ↦ pentagonal_injective (Nat.mul_left_cancel Nat.zero_lt_two h)
  suffices HasSum ((fun n : ℕ ↦ C ((evenPentagonalSeries R).coeff n) * X ^ n) ∘
      fun k : ℤ ↦ 2 * pentagonal k) (evenPentagonalSeries R) by convert this with k; simp
  rw [hinj.hasSum_iff fun n hn ↦ by simp [coeff_evenPentagonalSeries_eq_zero R hn]]
  simpa [monomial_eq_C_mul_X_pow] using (evenPentagonalSeries R).hasSum_of_monomials_self

/-- Even-exponent pentagonal number theorem (paired positive-index series over `ℕ`). -/
theorem hasSum_evenPentagonalSeries_nat (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ if k = 0 then (1 : R⟦X⟧) else
      (-1 : R⟦X⟧) ^ k * (X ^ (k * (3 * k - 1)) + X ^ (k * (3 * k + 1))))
      (evenPentagonalSeries R) := by
  refine hasSum_paired_nat_of_coeff (evenPentagonalSeries R) (fun k ↦ k * (3 * k - 1))
    (fun k ↦ k * (3 * k + 1)) (fun k _ ↦ by
      rw [← two_mul_pentagonal_nat, ← two_mul_pentagonal_neg_nat, pentagonal_neg_nat]
      have := le_pentagonal_nat k; omega) fun d ↦ ?_
  simp_rw [← two_mul_pentagonal_nat, ← two_mul_pentagonal_neg_nat]
  exact coeff_one_add_sum_evenPentagonal_eq R (by omega)

/-- Elementary binomial coefficient $\binom{a}{b}$ for `a b : ℤ`, extending
`Combinatorics.elemChoose` by zero for `b < 0`. -/
def knuthBinom (a b : ℤ) : ℤ := if 0 ≤ b then Combinatorics.elemChoose a b.toNat else 0

lemma knuthBinom_def (a b : ℤ) :
    knuthBinom a b = if 0 ≤ b then Combinatorics.elemChoose a b.toNat else 0 := by rfl

@[simp, grind =] theorem knuthBinom_natCast_right (a : ℤ) (k : ℕ) :
    knuthBinom a (k : ℤ) = Combinatorics.elemChoose a k := by simp [knuthBinom_def]

/-- Evaluation of `knuthBinom` on cast natural numbers recovers `Nat.choose`. -/
theorem knuthBinom_natCast (n k : ℕ) : knuthBinom (n : ℤ) (k : ℤ) = (n.choose k : ℤ) := by simp

@[simp, grind =] theorem knuthBinom_of_neg_right (a : ℤ) {b : ℤ} (hb : b < 0) :
    knuthBinom a b = 0 := by simp [knuthBinom_def, not_le.mpr hb]

/-- `knuthBinom a b = 0` whenever `a < b`. -/
theorem knuthBinom_of_lt {a b : ℤ} (h : a < b) : knuthBinom a b = 0 := by
  by_cases hb : 0 ≤ b
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    exact knuthBinom_natCast_right a m ▸ (Combinatorics.elemChoose_eq_zero_iff a m).mpr h
  · exact knuthBinom_of_neg_right a (not_le.mp hb)

/-- Coefficient of $X^k$ in $X^m (1 - X)^{-n}$ expressed via `knuthBinom` for `1 ≤ n`. -/
theorem coeff_X_pow_mul_invOneSubPow_eq_knuthBinom {n : ℕ} (hn : 1 ≤ n) (k m : ℕ) :
    ((X : ℤ⟦X⟧) ^ m * (invOneSubPow ℤ n).val).coeff k = knuthBinom (n + k - m - 1) (k - m) := by
  rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos (S := ℤ) (d := n) (by omega),
    coeff_X_pow_mul']
  split_ifs with hmk
  · rw [coeff_mk, Nat.choose_symm_add, show (k : ℤ) - m = ((k - m : ℕ) : ℤ) by omega,
      show (n : ℤ) + k - m - 1 = ((n - 1 + (k - m) : ℕ) : ℤ) by omega, knuthBinom_natCast]
  · rw [knuthBinom_of_neg_right _ (by omega)]

/-- Finite-support `HasSum` for pentagonal-shifted `knuthBinom` series (`c ≥ 1`). -/
theorem hasSum_knuthNetto_term (n k : ℕ) {c d : ℕ} (hc : 1 ≤ c) :
    HasSum (fun j : ℕ ↦ if j = 0 then 0 else (-1 : ℤ) ^ j *
        knuthBinom (n + k - c * pentagonal (j : ℤ) - d * j - 1)
          (k - c * pentagonal (j : ℤ) - d * j))
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ j *
        knuthBinom (n + k - c * pentagonal (j : ℤ) - d * j - 1)
          (k - c * pentagonal (j : ℤ) - d * j)) := by
  have hz : ∀ j ∉ Finset.Icc 1 k, (if j = 0 then (0 : ℤ) else (-1 : ℤ) ^ j *
      knuthBinom (n + k - c * pentagonal (j : ℤ) - d * j - 1)
        (k - c * pentagonal (j : ℤ) - d * j)) = 0 := by
    intro j hj; rcases eq_or_ne j 0 with rfl | hj0; · simp
    simp only [hj0, ↓reduceIte]; rw [Finset.mem_Icc] at hj
    have hcp : (j : ℤ) ≤ (c : ℤ) * pentagonal (j : ℤ) := by
      exact_mod_cast (one_mul j).symm.le.trans (Nat.mul_le_mul hc (le_pentagonal_nat j))
    have hdj : 0 ≤ (d : ℤ) * j := by positivity
    rw [knuthBinom_of_neg_right _ (by omega), mul_zero]
  have hcongr : ∑ j ∈ Finset.Icc 1 k, (if j = 0 then (0 : ℤ) else (-1 : ℤ) ^ j *
        knuthBinom (n + k - c * pentagonal (j : ℤ) - d * j - 1)
          (k - c * pentagonal (j : ℤ) - d * j)) =
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ j * knuthBinom (n + k - c * pentagonal (j : ℤ) - d * j - 1)
        (k - c * pentagonal (j : ℤ) - d * j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [show j ≠ 0 by omega]
  exact hcongr ▸ hasSum_sum_of_ne_finset_zero hz

/-- Unconditional summability of pentagonal-shifted `knuthBinom` series (`c ≥ 1`). -/
theorem summable_knuthNetto_term (n k : ℕ) {c d : ℕ} (hc : 1 ≤ c) :
    Summable (fun j : ℕ ↦ if j = 0 then 0 else (-1 : ℤ) ^ j *
      knuthBinom (n + k - c * pentagonal (j : ℤ) - d * j - 1)
        (k - c * pentagonal (j : ℤ) - d * j)) := (hasSum_knuthNetto_term n k hc).summable

private lemma coeff_mul_eq_of_coeff_eq_le {R : Type*} [CommSemiring R] {f g : R⟦X⟧} (h : R⟦X⟧)
    {N k : ℕ} (hk : k ≤ N) (hfg : ∀ d ≤ N, f.coeff d = g.coeff d) :
    (f * h).coeff k = (g * h).coeff k := by
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [Finset.mem_antidiagonal] at hp; rw [hfg p.1 (by omega)]

private lemma prod_geom_eq_prod_mul_invOneSubPow (s : ℕ → ℕ) (n : ℕ) :
    (∏ j ∈ Finset.range n, ∑ t ∈ Finset.range (s j), (X : ℤ⟦X⟧) ^ t) =
      (∏ j ∈ Finset.range n, (1 - X ^ s j : ℤ⟦X⟧)) * (invOneSubPow ℤ n).val := by
  have hprod : (∏ j ∈ Finset.range n, ∑ t ∈ Finset.range (s j), (X : ℤ⟦X⟧) ^ t) *
      (1 - (X : ℤ⟦X⟧)) ^ n = ∏ j ∈ Finset.range n, (1 - X ^ s j : ℤ⟦X⟧) := by
    rw [show (1 - (X : ℤ⟦X⟧)) ^ n = ∏ _j ∈ Finset.range n, (1 - (X : ℤ⟦X⟧)) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ geom_sum_mul_neg X (s j)
  rw [← hprod, mul_assoc, ← invOneSubPow_inv_eq_one_sub_pow, Units.inv_val, mul_one]

private lemma coeff_sum_range_nat_mul_X_pow {a : ℕ → ℕ} {M k : ℕ} (hout : M ≤ k → a k = 0) :
    (∑ r ∈ Finset.range M, (a r : ℤ⟦X⟧) * X ^ r).coeff k = (a k : ℤ) := by
  rw [map_sum]
  have hterm : ∀ r : ℕ, ((a r : ℤ⟦X⟧) * X ^ r).coeff k =
      if k = r then (a r : ℤ) else 0 := fun r ↦ by
    rw [show (a r : ℤ⟦X⟧) = C (a r : ℤ) by simp, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
      mul_zero]
  simp_rw [hterm]
  by_cases hk : k < M
  · rw [Finset.sum_eq_single k (fun r _ hrne ↦ by simp [Ne.symm hrne])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]; simp
  · rw [hout (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun r hr ↦ by rw [Finset.mem_range] at hr; simp [show k ≠ r by omega]

private lemma coeff_paired_sum_mul_invOneSubPow {n : ℕ} (hn : 1 ≤ n) (c k : ℕ) :
    (((1 : ℤ⟦X⟧) + ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ⟦X⟧) ^ j *
        (X ^ (c * pentagonal (j : ℤ)) + X ^ (c * pentagonal (-(j : ℤ))))) *
      (invOneSubPow ℤ n).val).coeff k =
    knuthBinom (n + k - 1) k +
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ j * knuthBinom (n + k - c * pentagonal (j : ℤ) - c * j - 1)
        (k - c * pentagonal (j : ℤ) - c * j)) +
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ j *
        knuthBinom (n + k - c * pentagonal (j : ℤ) - 1) (k - c * pentagonal (j : ℤ))) := by
  rw [add_mul, one_mul, Finset.sum_mul, map_add, map_sum,
    show ((invOneSubPow ℤ n).val).coeff k = knuthBinom (n + k - 1) k by
      simpa using coeff_X_pow_mul_invOneSubPow_eq_knuthBinom hn k 0,
    add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, show (-1 : ℤ⟦X⟧) ^ j = C ((-1 : ℤ) ^ j) by simp, coeff_C_mul, add_mul, map_add,
    coeff_X_pow_mul_invOneSubPow_eq_knuthBinom hn k (c * pentagonal (j : ℤ)),
    coeff_X_pow_mul_invOneSubPow_eq_knuthBinom hn k (c * pentagonal (-(j : ℤ))),
    pentagonal_neg_nat, Nat.mul_add,
    show (n : ℤ) + k - ↑(c * pentagonal (j : ℤ)) - 1 =
      n + k - c * pentagonal (j : ℤ) - 1 by push_cast; ring,
    show (k : ℤ) - ↑(c * pentagonal (j : ℤ)) = k - c * pentagonal (j : ℤ) by push_cast; ring,
    show (n : ℤ) + k - ↑(c * pentagonal (j : ℤ) + c * j) - 1 =
      n + k - c * pentagonal (j : ℤ) - c * j - 1 by push_cast; ring,
    show (k : ℤ) - ↑(c * pentagonal (j : ℤ) + c * j) =
      k - c * pentagonal (j : ℤ) - c * j by push_cast; ring]
  ring

/-- Finite-sum form of the classical Knuth–Netto formula for `1 ≤ n` and `k ≤ n`. -/
theorem symmMahonian_knuthNetto_finset {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (symmMahonian n k : ℤ) = knuthBinom (n + k - 1) k +
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ j *
        knuthBinom (n + k - pentagonal (j : ℤ) - j - 1) (k - pentagonal (j : ℤ) - j)) +
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ j *
        knuthBinom (n + k - pentagonal (j : ℤ) - 1) (k - pentagonal (j : ℤ))) := by
  rw [← coeff_sum_range_nat_mul_X_pow (a := fun r ↦ symmMahonian n r) (M := n.choose 2 + 1)
      (fun hle ↦ symmMahonian_eq_zero_of_choose_two_lt (by omega)),
    sum_range_symmMahonian_mul_pow n (X : ℤ⟦X⟧), prod_geom_eq_prod_mul_invOneSubPow,
    coeff_mul_eq_of_coeff_eq_le _ hk (fun d hd ↦ coeff_prod_range_one_sub_X_pow_eq ℤ hd),
    coeff_mul_eq_of_coeff_eq_le _ le_rfl (fun d hd ↦ (coeff_one_add_sum_pentagonal_eq ℤ hd).symm)]
  simpa using coeff_paired_sum_mul_invOneSubPow hn 1 k

/-- Classical Knuth–Netto alternating pentagonal-binomial formula for `symmMahonian n k` when
`1 ≤ n` and `k ≤ n`. -/
theorem symmMahonian_knuthNetto {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (symmMahonian n k : ℤ) = knuthBinom (n + k - 1) k +
      (∑' j : ℕ, if j = 0 then 0 else (-1 : ℤ) ^ j *
        knuthBinom (n + k - pentagonal (j : ℤ) - j - 1) (k - pentagonal (j : ℤ) - j)) +
      (∑' j : ℕ, if j = 0 then 0 else (-1 : ℤ) ^ j *
        knuthBinom (n + k - pentagonal (j : ℤ) - 1) (k - pentagonal (j : ℤ))) := by
  have hs1 := (hasSum_knuthNetto_term n k (c := 1) (d := 1) le_rfl).tsum_eq
  have hs2 := (hasSum_knuthNetto_term n k (c := 1) (d := 0) le_rfl).tsum_eq
  simp only [Nat.cast_one, one_mul] at hs1
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero] at hs2
  rw [hs1, hs2, symmMahonian_knuthNetto_finset hn hk]

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, f j) = ∏ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), Finset.prod_range_succ, ih]

/-- Generating-function factorization of type-$B$ Mahonian numbers as
$\prod_{j = 1}^n (1 - X^{2j}) \cdot (1 - X)^{-n}$. -/
theorem sum_typeBMahonian_eq_prod_mul_invOneSubPow (n : ℕ) :
    (∑ r ∈ Finset.range (n ^ 2 + 1), (typeBMahonian n r : ℤ⟦X⟧) * X ^ r) =
      (∏ j ∈ Finset.range n, (1 - X ^ (2 * (j + 1)) : ℤ⟦X⟧)) * (invOneSubPow ℤ n).val := by
  rw [sum_range_typeBMahonian_mul_pow n (X : ℤ⟦X⟧), prod_Icc_one_eq_prod_range,
    prod_geom_eq_prod_mul_invOneSubPow]

/-- Finite-sum form of the sharp type-$B$ Knuth–Netto formula (`1 ≤ n`, `k ≤ 2 * n + 1`). -/
theorem typeBMahonian_knuthNetto_finset_of_le_two_mul_add_one {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ 2 * n + 1) :
    (typeBMahonian n k : ℤ) = knuthBinom (n + k - 1) k +
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ j *
        knuthBinom (n + k - 2 * pentagonal (j : ℤ) - 2 * j - 1)
          (k - 2 * pentagonal (j : ℤ) - 2 * j)) +
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ j *
        knuthBinom (n + k - 2 * pentagonal (j : ℤ) - 1) (k - 2 * pentagonal (j : ℤ))) := by
  rw [← coeff_sum_range_nat_mul_X_pow (a := fun r ↦ typeBMahonian n r) (M := n ^ 2 + 1)
      (fun hle ↦ typeBMahonian_eq_zero_of_sq_lt (by exact_mod_cast (show n ^ 2 < k by omega))),
    sum_typeBMahonian_eq_prod_mul_invOneSubPow,
    coeff_mul_eq_of_coeff_eq_le _ hk (fun d hd ↦ coeff_prod_range_one_sub_X_pow_two_mul_eq ℤ hd),
    coeff_mul_eq_of_coeff_eq_le _ (N := k) le_rfl
      (fun d hd ↦ (coeff_one_add_sum_evenPentagonal_eq ℤ (N := k) (by omega)).symm)]
  simpa using coeff_paired_sum_mul_invOneSubPow hn 2 k

/-- Sharp type-$B$ Knuth–Netto formula valid across `1 ≤ n` and `k ≤ 2 * n + 1`. -/
theorem typeBMahonian_knuthNetto_of_le_two_mul_add_one {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ 2 * n + 1) :
    (typeBMahonian n k : ℤ) = knuthBinom (n + k - 1) k +
      (∑' j : ℕ, if j = 0 then 0 else (-1 : ℤ) ^ j *
        knuthBinom (n + k - 2 * pentagonal (j : ℤ) - 2 * j - 1)
          (k - 2 * pentagonal (j : ℤ) - 2 * j)) +
      (∑' j : ℕ, if j = 0 then 0 else (-1 : ℤ) ^ j *
        knuthBinom (n + k - 2 * pentagonal (j : ℤ) - 1) (k - 2 * pentagonal (j : ℤ))) := by
  have hs1 := (hasSum_knuthNetto_term n k (c := 2) (d := 2) (by decide)).tsum_eq
  have hs2 := (hasSum_knuthNetto_term n k (c := 2) (d := 0) (by decide)).tsum_eq
  simp only [Nat.cast_ofNat] at hs1
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, sub_zero] at hs2
  rw [hs1, hs2, typeBMahonian_knuthNetto_finset_of_le_two_mul_add_one hn hk]

/-- Type-$B$ Knuth–Netto alternating pentagonal-binomial formula for `1 ≤ n` and `k ≤ n`. -/
theorem typeBMahonian_knuthNetto {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (typeBMahonian n k : ℤ) = knuthBinom (n + k - 1) k +
      (∑' j : ℕ, if j = 0 then 0 else (-1 : ℤ) ^ j *
        knuthBinom (n + k - 2 * pentagonal (j : ℤ) - 2 * j - 1)
          (k - 2 * pentagonal (j : ℤ) - 2 * j)) +
      (∑' j : ℕ, if j = 0 then 0 else (-1 : ℤ) ^ j *
        knuthBinom (n + k - 2 * pentagonal (j : ℤ) - 1) (k - 2 * pentagonal (j : ℤ))) :=
  typeBMahonian_knuthNetto_of_le_two_mul_add_one hn (by omega)

/-- Evaluation $i_B(4, 7) = 44$. -/
theorem typeBMahonian_four_seven : typeBMahonian 4 7 = 44 := by
  have h := congrArg (fun l : List ℕ ↦ l[7]?) table1_row4
  have hr : ((List.range 17).map (Nat.cast (R := ℤ)))[7]? = some 7 := by decide
  rw [List.getElem?_map] at h
  change Option.map (fun k ↦ typeBMahonian 4 k)
    (((List.range 17).map (Nat.cast (R := ℤ)))[7]?) = _ at h
  rw [hr] at h; exact Option.some.inj h

/-- Worked type-$B$ Knuth–Netto evaluation at $(n, k) = (4, 7)$:
$i_B(4, 7) = \binom{10}{7} - \binom{6}{3} - \binom{8}{5} = 120 - 20 - 56 = 44$. -/
theorem typeBMahonian_four_seven_knuthNetto :
    pentagonal 1 = 1 ∧
      (typeBMahonian 4 7 : ℤ) = knuthBinom 10 7 -
        knuthBinom (8 - 2 * pentagonal 1) (5 - 2 * pentagonal 1) -
        knuthBinom (10 - 2 * pentagonal 1) (7 - 2 * pentagonal 1) ∧
      (typeBMahonian 4 7 : ℤ) = knuthBinom 10 7 - knuthBinom 6 3 - knuthBinom 8 5 ∧
      knuthBinom 10 7 - knuthBinom 6 3 - knuthBinom 8 5 = 44 := by
  have hp1 : pentagonal 1 = 1 := by rw [pentagonal_def]; decide
  have hb1 : knuthBinom 10 7 = 120 := by
    rw [show (10 : ℤ) = (10 : ℕ) by rfl, show (7 : ℤ) = (7 : ℕ) by rfl, knuthBinom_natCast]; decide
  have hb2 : knuthBinom 6 3 = 20 := by
    rw [show (6 : ℤ) = (6 : ℕ) by rfl, show (3 : ℤ) = (3 : ℕ) by rfl, knuthBinom_natCast]; decide
  have hb3 : knuthBinom 8 5 = 56 := by
    rw [show (8 : ℤ) = (8 : ℕ) by rfl, show (5 : ℤ) = (5 : ℕ) by rfl, knuthBinom_natCast]; decide
  refine ⟨hp1, ?_, ?_, by omega⟩
  · rw [typeBMahonian_four_seven, hp1]; norm_num [hb1, hb2, hb3]
  · rw [typeBMahonian_four_seven, hb1, hb2, hb3]; norm_num

end Papers.arxiv_2408_02424
