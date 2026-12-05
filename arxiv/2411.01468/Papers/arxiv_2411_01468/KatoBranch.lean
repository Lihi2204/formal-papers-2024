module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk on Johnson graph", arXiv:2411.01468 (v1), https://arxiv.org/abs/2411.01468.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01468.JohnsonReduction
public import Papers.arxiv_2411_01468.KatoCoeffIdentity
public import Papers.arxiv_2411_01468.Perturbation

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytic Kato Eigenbranch, Asymptotic Expansion, and Projected Walk Eigenpair

Formalizes the convergent Kato perturbation branch $(\lambda(\varepsilon), u(\varepsilon))$ of the
simple eigenvalue $1$ of $T^{(0)}$, its asymptotic expansion `\eqref{eq: lambda expand}`, the
eigenvector approximation `\eqref{eq: perturbed_vec}`, and the resulting perturbed eigenpair of the
projected random walk matrix $T$ and symmetrized walk matrix $J$ from Section 4
(`\label{sec_proof}`, lines 706--925) of Taisuke Hosaka and Etsuo Segawa, *Pulsation of quantum
walk on Johnson graph* (`arXiv:2411.01468v1`).

## Main declarations

- `katoEigenBranch`, `katoEigvecBranch`: convergent eigenvalue and right-eigenvector branches
  $\lambda(\varepsilon)$ and $u(\varepsilon)$ of $T(\varepsilon)$ perturbed from
  $(1, [1, \dots, 1]^T)$.
- `katoEigvecBranch_last`: normalization $u(\varepsilon)_k = 1$.
- `perturbT_mulVec_katoEigvecBranch`: exact eigenpair identity $T(\varepsilon) u(\varepsilon) =
  \lambda(\varepsilon) u(\varepsilon)$ for small $|\varepsilon|$.
- `katoEigenBranch_asymptotic`: asymptotic expansion
  $\lambda(\varepsilon) = 1 - m k! k^k \varepsilon^{k+1} + O(\varepsilon^{k+2})$
  (`\eqref{eq: lambda expand}`).
- `katoEigvecBranch_sub_one_bound`: eigenvector approximation $\|u(\varepsilon) - u\|_\infty =
  O(\varepsilon)$ (`\eqref{eq: perturbed_vec}`).
- `projWalkMatrix_eq_perturbT`: identification $T = T((k(n - k))^{-1})$ for $m < k(n - k)$.
- `symWalkMatrix_perturbed_eigenpair`: perturbed eigenpair and asymptotic bounds for the projected
  walk matrix $T$ and symmetrized walk matrix $J$ on $J(n, k) \wedge_{v^*} S_m$ for large $n$.

## Source correspondence

- `main.tex` (`arXiv:2411.01468v1`), Section 4 (`\label{sec_proof}`,
  lines 706--925): `\label{prop: perturbation}`, `\eqref{eq: lambda}`, `\eqref{eq: perturbed_vec}`,
  and `\eqref{eq: lambda expand}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_01468

open scoped Matrix BigOperators

/-! ### 1. Convergent Kato Eigenbranch and Eigenvector Branch -/

/-- The analytic eigenvalue branch `λ(ε) = 1 + ∑_{n ≥ 1} ε^n λ^{(n)}` of `perturbT k m ε`
perturbed from the simple eigenvalue `1` of `perturbT0 k`. -/
noncomputable def katoEigenBranch (k : ℕ) (m ε : ℝ) : ℝ :=
  1 + ∑' n : ℕ, ε ^ (n + 1) * (katoSeriesPair k m (n + 1)).1

/-- The analytic right-eigenvector branch `u(ε) = [1, …, 1]ᵀ + ∑_{n ≥ 1} ε^n u^{(n)}` of
`perturbT k m ε` associated to `katoEigenBranch k m ε`. -/
noncomputable def katoEigvecBranch (k : ℕ) (m ε : ℝ) (i : Fin (k + 1)) : ℝ :=
  1 + ∑' n : ℕ, ε ^ (n + 1) * (katoSeriesPair k m (n + 1)).2 i

/-- Every higher-order eigenvector correction vanishes at the last coordinate `Fin.last k`, so
`katoEigvecBranch k m ε (Fin.last k) = 1` for all `ε : ℝ`. -/
theorem katoEigvecBranch_last {k : ℕ} (hk : 1 ≤ k) (m ε : ℝ) :
    katoEigvecBranch k m ε (Fin.last k) = 1 := by
  simp [katoEigvecBranch, katoSeriesPair_last_eq_zero hk]

private lemma katoSeriesPair_fst_le_pow (k : ℕ) (m : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ n : ℕ, |(katoSeriesPair k m n).1| ≤ R ^ n := by
  rcases katoSeriesPair_bound k m with ⟨R, hR1, hR⟩
  refine ⟨R, hR1, fun n ↦ le_trans (hR n).1 ?_⟩
  have hden : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 *
      (16 * ((∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |reducedResolventT0 k i j|) + 1) ^ 2) := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : (1 : ℝ) ≤
        (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |reducedResolventT0 k i j|) + 1 := by
      linarith [show (0 : ℝ) ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |reducedResolventT0 k i j| from
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
    have h3 : (1 : ℝ) ≤ 16 *
        ((∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |reducedResolventT0 k i j|) + 1) ^ 2 := by
      nlinarith [one_le_pow₀ h2 (n := 2)]
    nlinarith
  exact div_le_self (pow_nonneg (by linarith) n) hden

private lemma katoSeriesPair_snd_le_pow (k : ℕ) (m : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ n : ℕ, ∀ i : Fin (k + 1), |(katoSeriesPair k m n).2 i| ≤ R ^ n := by
  rcases katoSeriesPair_bound k m with ⟨R, hR1, hR⟩
  refine ⟨R, hR1, fun n i ↦ le_trans ((hR n).2 i) ?_⟩
  have hden : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact div_le_self (pow_nonneg (by linarith) n) hden

private lemma hasSum_katoEigenBranch_of_lt {k : ℕ} {m R ε : ℝ} (hR1 : 1 ≤ R)
    (hbound : ∀ n : ℕ, |(katoSeriesPair k m n).1| ≤ R ^ n) (hε : |ε| * R < 1) :
    HasSum (fun n : ℕ ↦ ε ^ n * (if n = 0 then 1 else (katoSeriesPair k m n).1))
      (katoEigenBranch k m ε) := by
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖ε ^ n * (if n = 0 then (1 : ℝ) else (katoSeriesPair k m n).1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (mul_nonneg (abs_nonneg ε) (by linarith)) hε)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg ε) n)
    split_ifs with hn
    · subst hn; simp
    · exact hbound n
  have hshift : HasSum (fun n : ℕ ↦ ε ^ (n + 1) *
      (if n + 1 = 0 then (1 : ℝ) else (katoSeriesPair k m (n + 1)).1))
      (katoEigenBranch k m ε - 1) := by
    have hs : Summable (fun n : ℕ ↦ ε ^ (n + 1) * (katoSeriesPair k m (n + 1)).1) := by
      simpa using (summable_nat_add_iff 1).mpr hnorm_sum.of_norm
    have h2 := hs.hasSum
    rw [show (∑' n : ℕ, ε ^ (n + 1) * (katoSeriesPair k m (n + 1)).1) =
      katoEigenBranch k m ε - 1 by simp [katoEigenBranch]] at h2
    simpa using h2
  have hsum_eq : (katoEigenBranch k m ε - 1) +
      ∑ i ∈ Finset.range 1, ε ^ i * (if i = 0 then (1 : ℝ) else (katoSeriesPair k m i).1) =
      katoEigenBranch k m ε := by
    simp [katoEigenBranch, add_comm]
  exact hsum_eq ▸ (hasSum_nat_add_iff 1).mp hshift

private lemma hasSum_katoEigvecBranch_of_lt {k : ℕ} {m R ε : ℝ} (hR1 : 1 ≤ R)
    (hbound : ∀ n : ℕ, ∀ i : Fin (k + 1), |(katoSeriesPair k m n).2 i| ≤ R ^ n)
    (hε : |ε| * R < 1) (i : Fin (k + 1)) :
    HasSum (fun n : ℕ ↦ ε ^ n * (if n = 0 then 1 else (katoSeriesPair k m n).2 i))
      (katoEigvecBranch k m ε i) := by
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖ε ^ n * (if n = 0 then (1 : ℝ) else (katoSeriesPair k m n).2 i)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (mul_nonneg (abs_nonneg ε) (by linarith)) hε)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg ε) n)
    split_ifs with hn
    · subst hn; simp
    · exact hbound n i
  have hshift : HasSum (fun n : ℕ ↦ ε ^ (n + 1) *
      (if n + 1 = 0 then (1 : ℝ) else (katoSeriesPair k m (n + 1)).2 i))
      (katoEigvecBranch k m ε i - 1) := by
    have hs : Summable (fun n : ℕ ↦ ε ^ (n + 1) * (katoSeriesPair k m (n + 1)).2 i) := by
      simpa using (summable_nat_add_iff 1).mpr hnorm_sum.of_norm
    have h2 := hs.hasSum
    rw [show (∑' n : ℕ, ε ^ (n + 1) * (katoSeriesPair k m (n + 1)).2 i) =
      katoEigvecBranch k m ε i - 1 by simp [katoEigvecBranch]] at h2
    simpa using h2
  have hsum_eq : (katoEigvecBranch k m ε i - 1) +
      ∑ n ∈ Finset.range 1, ε ^ n * (if n = 0 then (1 : ℝ) else (katoSeriesPair k m n).2 i) =
      katoEigvecBranch k m ε i := by
    simp [katoEigvecBranch, add_comm]
  exact hsum_eq ▸ (hasSum_nat_add_iff 1).mp hshift

private lemma hasSum_katoTMat_entry {k : ℕ} (m : ℝ) {ε : ℝ} (hε : |m * ε| < 1)
    (i j : Fin (k + 1)) :
    HasSum (fun q : ℕ ↦ ε ^ q * katoTMat k m q i j) (perturbT k m ε i j) := by
  have hfull := hasSum_perturbT (k := k) hε
  have hij := Pi.hasSum.mp (Pi.hasSum.mp hfull i) j
  have hfn_eq : (fun q : ℕ ↦ (ε ^ (q + 2) • perturbTq k m (q + 2)) i j) =
      (fun q : ℕ ↦ ε ^ (q + 2) * katoTMat k m (q + 2) i j) := by
    ext q; simp [katoTMat_def, smul_eq_mul]
  rw [hfn_eq] at hij
  have hsum_eq : ((perturbT k m ε - perturbT0 k - ε • perturbT1 k m) i j) +
      ∑ q ∈ Finset.range 2, ε ^ q * katoTMat k m q i j = perturbT k m ε i j := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mul,
      katoTMat_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  exact hsum_eq ▸ (hasSum_nat_add_iff 2).mp hij

/-- For `1 ≤ k` and `m : ℝ`, there exists `ε₁ > 0` such that for all `|ε| < ε₁`,
`katoEigvecBranch k m ε` is a right eigenvector of `perturbT k m ε` with eigenvalue
`katoEigenBranch k m ε`. -/
theorem perturbT_mulVec_katoEigvecBranch {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, |ε| < ε₁ →
      perturbT k m ε *ᵥ katoEigvecBranch k m ε =
        katoEigenBranch k m ε • katoEigvecBranch k m ε := by
  rcases katoSeriesPair_fst_le_pow k m with ⟨R₁, hR₁1, hR₁⟩
  rcases katoSeriesPair_snd_le_pow k m with ⟨R₂, hR₂1, hR₂⟩
  set Rmax := max R₁ R₂
  have hRmax1 : 1 ≤ Rmax := le_trans hR₁1 (le_max_left _ _)
  have hR₁' : ∀ n : ℕ, |(katoSeriesPair k m n).1| ≤ Rmax ^ n := fun n ↦
    le_trans (hR₁ n) (pow_le_pow_left₀ (by linarith) (le_max_left _ _) n)
  have hR₂' : ∀ n : ℕ, ∀ i : Fin (k + 1), |(katoSeriesPair k m n).2 i| ≤ Rmax ^ n := fun n i ↦
    le_trans (hR₂ n i) (pow_le_pow_left₀ (by linarith) (le_max_right _ _) n)
  refine ⟨min (1 / (|m| + 1)) (1 / (2 * Rmax)),
    lt_min (by positivity) (by positivity), fun ε hε ↦ ?_⟩
  have hme : |m * ε| < 1 := by
    rw [abs_mul]
    have hlt : |ε| < 1 / (|m| + 1) := lt_of_lt_of_le hε (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith [abs_nonneg m, abs_nonneg ε]
  have hεR : |ε| * Rmax < 1 := by
    have hlt : |ε| < 1 / (2 * Rmax) := lt_of_lt_of_le hε (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hlt
    linarith [abs_nonneg ε]
  have hlam_sum := hasSum_katoEigenBranch_of_lt hRmax1 hR₁' hεR
  have hu_sum := hasSum_katoEigvecBranch_of_lt hRmax1 hR₂' hεR
  have hlam_norm : Summable (fun n : ℕ ↦ ‖ε ^ n * katoScalarCoeff k m n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (mul_nonneg (abs_nonneg ε) (by linarith)) hεR)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg ε) n)
    rw [katoScalarCoeff_def]; split_ifs with hn
    · subst hn; simp
    · exact hR₁' n
  have hu_norm : ∀ j : Fin (k + 1), Summable (fun n : ℕ ↦ ‖ε ^ n * katoVecCoeff k m n j‖) := by
    intro j
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (mul_nonneg (abs_nonneg ε) (by linarith)) hεR)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg ε) n)
    rw [katoVecCoeff_def]; split_ifs with hn
    · subst hn; simp
    · exact hR₂' n j
  have hT_norm : ∀ i j : Fin (k + 1), Summable (fun q : ℕ ↦ ‖ε ^ q * katoTMat k m q i j‖) := by
    intro i j
    have hshift : Summable (fun q : ℕ ↦ ‖ε ^ (q + 2) * katoTMat k m (q + 2) i j‖) := by
      have hgeom : Summable (fun q : ℕ ↦ |ε| ^ 2 * |m| ^ 2 * |m * ε| ^ q) :=
        (summable_geometric_of_lt_one (abs_nonneg _) hme).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hgeom
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      simp only [katoTMat_def, perturbTq_def, Matrix.of_apply]
      split_ifs
      · rw [abs_pow, abs_neg, abs_mul, mul_pow, pow_add, pow_add]
        nlinarith [pow_nonneg (abs_nonneg ε) 2, pow_nonneg (abs_nonneg m) 2,
          pow_nonneg (abs_nonneg ε) q, pow_nonneg (abs_nonneg m) q]
      · simp only [abs_zero, mul_zero]; positivity
    exact (summable_nat_add_iff 2).mp hshift
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hu_tsum : ∀ j : Fin (k + 1),
      (∑' n : ℕ, ε ^ n * katoVecCoeff k m n j) = katoEigvecBranch k m ε j := fun j ↦ by
    convert (hu_sum j).tsum_eq using 2
    ext n; rw [katoVecCoeff_def]; split_ifs <;> simp
  have hlam_tsum : (∑' n : ℕ, ε ^ n * katoScalarCoeff k m n) = katoEigenBranch k m ε := by
    simpa [katoScalarCoeff_def] using hlam_sum.tsum_eq
  have hT_tsum : ∀ i j : Fin (k + 1),
      (∑' q : ℕ, ε ^ q * katoTMat k m q i j) = perturbT k m ε i j := fun i j ↦
    (hasSum_katoTMat_entry m hme i j).tsum_eq
  have hL_j : ∀ j : Fin (k + 1),
      HasSum (fun N : ℕ ↦ ∑ q ∈ Finset.range (N + 1),
        (ε ^ q * katoTMat k m q i j) * (ε ^ (N - q) * katoVecCoeff k m (N - q) j))
        (perturbT k m ε i j * katoEigvecBranch k m ε j) := fun j ↦ by
    have hc := hasSum_sum_range_mul_of_summable_norm (hT_norm i j) (hu_norm j)
    rw [hT_tsum, hu_tsum] at hc
    exact hc
  have hL : HasSum (fun N : ℕ ↦ ε ^ N *
      ∑ q ∈ Finset.range (N + 1), (katoTMat k m q *ᵥ katoVecCoeff k m (N - q)) i)
      (∑ j : Fin (k + 1), perturbT k m ε i j * katoEigvecBranch k m ε j) := by
    convert hasSum_sum (fun j _ ↦ hL_j j) using 1
    ext N
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqN : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : ε ^ q * ε ^ (N - q) = ε ^ N := by rw [← pow_add, Nat.add_sub_of_le hqN]
    calc
      ε ^ N * (katoTMat k m q i j * katoVecCoeff k m (N - q) j)
          = (ε ^ q * ε ^ (N - q)) * (katoTMat k m q i j * katoVecCoeff k m (N - q) j) := by
              rw [hpow]
      _ = (ε ^ q * katoTMat k m q i j) * (ε ^ (N - q) * katoVecCoeff k m (N - q) j) := by ring
  have hR_raw : HasSum (fun N : ℕ ↦ ∑ r ∈ Finset.range (N + 1),
      (ε ^ r * katoScalarCoeff k m r) * (ε ^ (N - r) * katoVecCoeff k m (N - r) i))
      (katoEigenBranch k m ε * katoEigvecBranch k m ε i) := by
    have hc := hasSum_sum_range_mul_of_summable_norm hlam_norm (hu_norm i)
    rw [hlam_tsum, hu_tsum] at hc
    exact hc
  have hR : HasSum (fun N : ℕ ↦ ε ^ N *
      (∑ r ∈ Finset.range (N + 1), katoScalarCoeff k m r • katoVecCoeff k m (N - r)) i)
      (katoEigenBranch k m ε * katoEigvecBranch k m ε i) := by
    convert hR_raw using 1
    ext N
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpow : ε ^ r * ε ^ (N - r) = ε ^ N := by rw [← pow_add, Nat.add_sub_of_le hrN]
    calc
      ε ^ N * (katoScalarCoeff k m r * katoVecCoeff k m (N - r) i)
          = (ε ^ r * ε ^ (N - r)) * (katoScalarCoeff k m r * katoVecCoeff k m (N - r) i) := by
              rw [hpow]
      _ = (ε ^ r * katoScalarCoeff k m r) * (ε ^ (N - r) * katoVecCoeff k m (N - r) i) := by ring
  have h_eq_fn : (fun N : ℕ ↦ ε ^ N *
      ∑ q ∈ Finset.range (N + 1), (katoTMat k m q *ᵥ katoVecCoeff k m (N - q)) i) =
      (fun N : ℕ ↦ ε ^ N *
        (∑ r ∈ Finset.range (N + 1), katoScalarCoeff k m r • katoVecCoeff k m (N - r)) i) := by
    ext N
    have hN := congrFun (katoSeriesPair_cauchy_coeff hk m N) i
    simp only [← Finset.sum_apply, hN]
  rw [h_eq_fn] at hL
  exact hL.unique hR

/-! ### 2. Asymptotic Eigenvalue and Eigenvector Bounds (`\eqref{eq: lambda expand}`) -/

/-- Leading-order asymptotic expansion
`katoEigenBranch k m ε = 1 - m * k! * k^k * ε^{k+1} + O(ε^{k+2})` as `ε → 0⁺` for `1 ≤ k`
(`\eqref{eq: lambda expand}`). -/
theorem katoEigenBranch_asymptotic {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        |katoEigenBranch k m ε - (1 - m * (Nat.factorial k : ℝ) * (k : ℝ) ^ k * ε ^ (k + 1))| ≤
          C * ε ^ (k + 2) := by
  rcases katoSeriesPair_fst_le_pow k m with ⟨R, hR1, hR⟩
  have hcoeff_bound : ∀ n : ℕ, |katoEigenCoeff k m n| ≤ R ^ n := by
    intro n
    rcases n with _ | n
    · simp [katoEigenCoeff_def]
    · rw [← katoSeriesPair_fst_eq_katoEigenCoeff hk m (by omega)]
      exact hR (n + 1)
  have hser : ∀ ε : ℝ, |ε| < 1 / (2 * R) →
      HasSum (fun n : ℕ ↦ ε ^ n * (if n = 0 then 1 else katoEigenCoeff k m n))
        (katoEigenBranch k m ε) := by
    intro ε hε
    have hεR : |ε| * R < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hε
      linarith [abs_nonneg ε]
    convert hasSum_katoEigenBranch_of_lt hR1 hR hεR using 2
    split_ifs with hn
    · rfl
    · rw [katoSeriesPair_fst_eq_katoEigenCoeff hk m (Nat.one_le_iff_ne_zero.mpr hn)]
  rcases perturbT_eigenvalue_asymptotic_of_branch hk m (1 / (2 * R)) (katoEigenBranch k m)
    (by positivity) hser ⟨R, hR1, hcoeff_bound⟩ with ⟨ε₀, C, hε₀, hC, _, hbound⟩
  exact ⟨ε₀, C, hε₀, hC, hbound⟩

/-- The eigenvector branch satisfies `‖katoEigvecBranch k m ε - 1‖_∞ ≤ C * ε` for small `ε > 0`
(`\eqref{eq: perturbed_vec}`). -/
theorem katoEigvecBranch_sub_one_bound {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ i : Fin (k + 1), |katoEigvecBranch k m ε i - 1| ≤ C * ε := by
  have _ := hk
  rcases katoSeriesPair_snd_le_pow k m with ⟨R, hR1, hRbound⟩
  refine ⟨1 / (2 * R), 2 * R, by positivity, by positivity, fun ε hε i ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hεR : ε * R < 1 / 2 := by
    have hlt : ε < 1 / (2 * R) := hε.2
    rw [lt_div_iff₀ (by positivity)] at hlt
    linarith
  have hdom : HasSum (fun n : ℕ ↦ (ε * R) * (1 / 2 : ℝ) ^ n) (2 * R * ε) := by
    convert (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)).mul_left (ε * R) using 1
    have : (1 - 1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [this]; ring
  have hnorm : Summable (fun n : ℕ ↦ ‖ε ^ (n + 1) * (katoSeriesPair k m (n + 1)).2 i‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom.summable
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hε_pos]
    calc
      ε ^ (n + 1) * |(katoSeriesPair k m (n + 1)).2 i|
          ≤ ε ^ (n + 1) * R ^ (n + 1) :=
            mul_le_mul_of_nonneg_left (hRbound (n + 1) i) (by positivity)
      _ = (ε * R) * (ε * R) ^ n := by rw [← mul_pow, pow_succ']
      _ ≤ (ε * R) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_lt hεR) n)
              (by positivity)
  rw [katoEigvecBranch, add_sub_cancel_left, ← hdom.tsum_eq]
  refine le_trans (norm_tsum_le_tsum_norm hnorm) (hnorm.tsum_le_tsum (fun n ↦ ?_) hdom.summable)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hε_pos]
  calc
    ε ^ (n + 1) * |(katoSeriesPair k m (n + 1)).2 i|
        ≤ ε ^ (n + 1) * R ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (hRbound (n + 1) i) (by positivity)
    _ = (ε * R) * (ε * R) ^ n := by rw [← mul_pow, pow_succ']
    _ ≤ (ε * R) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_lt hεR) n)
            (by positivity)

/-! ### 3. Matrix Identification and Perturbed Walk Eigenpair -/

/-- Identification of the projected walk matrix `projWalkMatrix n k m` with `perturbT k m ε` at
`ε = (k * (n - k))⁻¹` (`\eqref{eq: expand of T}`). -/
theorem projWalkMatrix_eq_perturbT {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (hm : m < k * (n - k)) :
    projWalkMatrix n k m = perturbT k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) := by
  have _ := hm
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hnk_pos : 0 < n - k := by omega
  have hnk0 : (n : ℝ) - (k : ℝ) ≠ 0 := by
    rw [← Nat.cast_sub (by omega : k ≤ n)]; exact Nat.cast_ne_zero.mpr hnk_pos.ne'
  have hd_pos : 0 < k * (n - k) := Nat.mul_pos (by omega) hnk_pos
  have hd0 : ((k * (n - k) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hkn_cast : ((k * (n - k) : ℕ) : ℝ) = (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n)]
  have hd0' : (k : ℝ) * ((n : ℝ) - (k : ℝ)) ≠ 0 := hkn_cast ▸ hd0
  ext j ℓ
  rw [projWalkMatrix_apply]
  simp only [perturbT_def, Matrix.of_apply]
  by_cases h01 : j.1 = 0 ∧ ℓ.1 = 1
  · rcases h01 with ⟨hj0, hℓ1⟩
    simp only [hj0, hℓ1, and_self, ↓reduceIte]
    have hdm0 : ((k * (n - k) + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_add, hkn_cast] at hdm0 ⊢
    field_simp [hd0', hdm0]
  · simp only [h01, ↓reduceIte]
    by_cases hj0 : j.1 = 0
    · have hℓ_ne1 : ℓ.1 ≠ 1 := fun h ↦ h01 ⟨hj0, h⟩
      simp only [hj0, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte, Nat.cast_zero,
        zero_div, mul_zero]
      split_ifs <;> simp_all
    · have hj1 : 1 ≤ j.1 := by omega
      by_cases hpred : ℓ.1 + 1 = j.1
      · have hne : j ≠ ℓ := fun h ↦ by have := congrArg Fin.val h; omega
        have hsucc : ¬ (j.1 + 1 = ℓ.1) := by omega
        simp only [hj1, hpred, and_self, hne, hsucc, ↓reduceIte, johnsonC_def, Nat.cast_pow]
        field_simp [hd0']
      · by_cases hjeq : j = ℓ
        · subst hjeq
          simp only [hj1, hpred, and_false, and_self, ↓reduceIte, johnsonA_def]
          have h2j : 2 * j.1 ≤ n := by have := j.2; omega
          rw [Nat.cast_mul, Nat.cast_sub h2j]
          push_cast
          field_simp [hnk0, hd0', hk0]; ring
        · by_cases hsucc : j.1 + 1 = ℓ.1
          · simp only [hj1, hpred, and_false, hjeq, hsucc, and_self, ↓reduceIte, johnsonB_def]
            have hjk : j.1 ≤ k := Nat.le_of_lt_succ j.2
            have hjnk : j.1 ≤ n - k := by omega
            rw [Nat.cast_mul, Nat.cast_sub hjk, Nat.cast_sub hjnk, Nat.cast_sub (by omega : k ≤ n)]
            field_simp [hnk0, hd0', hk0]; ring
          · simp [hj1, hpred, hjeq, hsucc]

/-- Existence of the perturbed eigenvalue `λ ∈ (0, 1)` and eigenvectors of `projWalkMatrix n k m`
and `symWalkMatrix n k m` with asymptotic expansion `λ = 1 - m k! k^k ε^{k+1} + O(ε^{k+2})` and
eigenvector approximation `f = 1 + O(ε)` for all sufficiently large `n`
(`\label{prop: perturbation}`, `\eqref{eq: lambda expand}`). -/
theorem symWalkMatrix_perturbed_eigenpair {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ (N₀ : ℕ) (C₁ C₂ : ℝ), 2 * k + 1 ≤ N₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ n ≥ N₀,
        let ε : ℝ := ((k * (n - k) : ℝ))⁻¹
        let lam : ℝ := katoEigenBranch k (m : ℝ) ε
        let f : Fin (k + 1) → ℝ := katoEigvecBranch k (m : ℝ) ε
        lam ∈ Set.Ioo (0 : ℝ) 1 ∧
        projWalkMatrix n k m *ᵥ f = lam • f ∧
        symWalkMatrix n k m *ᵥ (fun j ↦ Real.sqrt (normPiWeight n k m j) * f j) =
          lam • (fun j ↦ Real.sqrt (normPiWeight n k m j) * f j) ∧
        |lam - (1 - (m : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k * ε ^ (k + 1))| ≤
          C₁ * ε ^ (k + 2) ∧
        ∀ j : Fin (k + 1), |f j - 1| ≤ C₂ * ε := by
  rcases perturbT_mulVec_katoEigvecBranch hk (m : ℝ) with ⟨ε₁, hε₁, heig_branch⟩
  rcases katoEigenBranch_asymptotic hk (m : ℝ) with ⟨ε₂, C₁, hε₂, hC₁, hasymp⟩
  rcases katoEigvecBranch_sub_one_bound hk (m : ℝ) with ⟨ε₃, C₂, hε₃, hC₂, hfbound⟩
  let A : ℝ := (m : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k
  have hA_pos : 0 < A := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hf_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    dsimp only [A]; positivity
  let ε_min : ℝ := min (min ε₁ ε₂) (min ε₃ (min (1 / 2) (min (A / (2 * C₁)) (1 / (2 * A)))))
  have hε_min_pos : 0 < ε_min := by
    dsimp only [ε_min]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε_min)
  let N₀ : ℕ := max (2 * k + 1) (max (m + k + 1) (M + k + 1))
  refine ⟨N₀, C₁, C₂, le_max_left _ _, hC₁, hC₂, fun n hn ↦ ?_⟩
  have h2k : 2 * k + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnk_pos : 0 < n - k := by omega
  have hd_pos : 0 < k * (n - k) := Nat.mul_pos (by omega) hnk_pos
  have hd_real_pos : (0 : ℝ) < (k * (n - k) : ℝ) := by
    rw [← Nat.cast_sub (by omega : k ≤ n), ← Nat.cast_mul]; exact Nat.cast_pos.mpr hd_pos
  have hm_lt : m < k * (n - k) := by
    have h1 : m + k + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have h2 : 1 * (n - k) ≤ k * (n - k) := Nat.mul_le_mul_right _ hk
    omega
  let ε : ℝ := ((k * (n - k) : ℝ))⁻¹
  let lam : ℝ := katoEigenBranch k (m : ℝ) ε
  let f : Fin (k + 1) → ℝ := katoEigvecBranch k (m : ℝ) ε
  have hε_pos : 0 < ε := inv_pos.mpr hd_real_pos
  have hε_lt_min : ε < ε_min := by
    have hM_lt : (M : ℝ) < (k * (n - k) : ℝ) := by
      have h1 : M + k + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have h2 : M < k * (n - k) := by
        have h3 : 1 * (n - k) ≤ k * (n - k) := Nat.mul_le_mul_right _ hk
        omega
      rw [← Nat.cast_sub (by omega : k ≤ n), ← Nat.cast_mul]
      exact Nat.cast_lt.mpr h2
    have hinv_gt : 1 / ε_min < (k * (n - k) : ℝ) := lt_trans hM hM_lt
    rw [div_lt_iff₀ hε_min_pos] at hinv_gt
    have hmul := mul_lt_mul_of_pos_left hinv_gt hε_pos
    have hcancel : ε * ((k * (n - k) : ℝ) * ε_min) = ε_min := by
      dsimp only [ε]
      rw [← mul_assoc, inv_mul_cancel₀ hd_real_pos.ne', one_mul]
    linarith
  have hε_lt1 : ε < ε₁ := lt_of_lt_of_le hε_lt_min
    (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_lt2 : ε < ε₂ := lt_of_lt_of_le hε_lt_min
    (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_lt3 : ε < ε₃ := lt_of_lt_of_le hε_lt_min
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε_lt_min
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_AC : ε < A / (2 * C₁) := lt_of_lt_of_le hε_lt_min
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hε_A : ε < 1 / (2 * A) := lt_of_lt_of_le hε_lt_min
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hasymp_n := hasymp ε ⟨hε_pos, hε_lt2⟩
  have heig_T : projWalkMatrix n k m *ᵥ f = lam • f := by
    rw [projWalkMatrix_eq_perturbT hk h2k hm_lt]
    exact heig_branch ε (by rw [abs_of_pos hε_pos]; exact hε_lt1)
  have heig_J_unnorm := (projWalkMatrix_mulVec_iff_symWalkMatrix_mulVec hk h2k lam f).mp heig_T
  let Z : ℝ := ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ)
  have hZ_pos : 0 < Z := Nat.cast_pos.mpr (by omega)
  have hsqrtZ_pos : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ_pos
  have hnorm_vec : (fun j : Fin (k + 1) ↦ Real.sqrt (normPiWeight n k m j) * f j) =
      (Real.sqrt Z)⁻¹ • (fun j : Fin (k + 1) ↦ Real.sqrt (unnormPiWeight n k m j) * f j) := by
    ext j
    simp only [normPiWeight_def, Pi.smul_apply, smul_eq_mul]
    rw [Real.sqrt_div (unnormPiWeight_pos m hk h2k j).le]
    ring
  have heig_J : symWalkMatrix n k m *ᵥ (fun j ↦ Real.sqrt (normPiWeight n k m j) * f j) =
      lam • (fun j ↦ Real.sqrt (normPiWeight n k m j) * f j) := by
    rw [hnorm_vec, Matrix.mulVec_smul, heig_J_unnorm, smul_comm]
  have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 := by
    have herr := abs_le.mp hasymp_n
    have hC1_eps : C₁ * ε ≤ A / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hε_AC; linarith
    have hpow_pos : 0 < ε ^ (k + 1) := pow_pos hε_pos (k + 1)
    have hC1_pow : C₁ * ε ^ (k + 2) ≤ (A * ε ^ (k + 1)) / 2 := by
      calc
        C₁ * ε ^ (k + 2) = (C₁ * ε) * ε ^ (k + 1) := by rw [pow_succ']; ring
        _ ≤ (A / 2) * ε ^ (k + 1) := mul_le_mul_of_nonneg_right hC1_eps hpow_pos.le
        _ = (A * ε ^ (k + 1)) / 2 := by ring
    have hpow_le_eps : ε ^ (k + 1) ≤ ε := by
      have h1 : ε ^ (k + 1) ≤ ε ^ 1 :=
        pow_le_pow_of_le_one hε_pos.le (by linarith) (by omega : 1 ≤ k + 1)
      simpa using h1
    have hA_eps : A * ε < 1 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hε_A; linarith
    have hA_pow : A * ε ^ (k + 1) < 1 / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le_eps hA_pos.le) hA_eps
    have hX_pos : 0 < (m : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k * ε ^ (k + 1) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    refine ⟨?_, ?_⟩
    · dsimp only [A, lam] at hA_pow hC1_pow ⊢
      linarith [herr.1]
    · dsimp only [A, lam] at hA_pow hC1_pow ⊢
      linarith [herr.2, hX_pos]
  exact ⟨hlam_mem, heig_T, heig_J, hasymp_n, hfbound ε ⟨hε_pos, hε_lt3⟩⟩

end Papers.arxiv_2411_01468
