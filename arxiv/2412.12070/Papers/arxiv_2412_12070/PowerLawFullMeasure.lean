module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.MomentTransference
public import Papers.arxiv_2412_12070.OverlapLemmas
public import Papers.arxiv_2412_12070.LebesgueSecondMoment

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Upper-Regularization, Specializations of Theorem 2.8, and Power-Law Full Measure (§2.5–§2.6)

This module formalizes the remaining Section 2.5–2.6 results of Chow–Yu, *Simultaneous and
multiplicative Diophantine approximation on missing-digit fractals* (`arXiv:2412.12070`),
proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Upper-regularization of divergent approximation functions (Remark 2.7 `\label{AssumeUpper}`)**:
   `exists_antitone_le_khinchin` and `exists_antitone_le_gallagher`.
2. **Specializations of Theorem 2.8 and weighted bridge**:
   `simulAdmissibleSet`, `lebesgue_secondMoment_simultaneous`,
   `lebesgue_secondMoment_multiplicative`, and `lebesgue_qia_of_indicator_bound`.
3. **Full-measure inhomogeneous power-law lemma**: `volume_inhomSimulApproxSet_rpow_eq_one`,
   proving $\lambda_k(W_k(n \mapsto n^{-(1-\eta)/k}, \mathbf{y})) = 1$ for all $k \ge 1$,
   $\eta \in (0, 1/2)$, and $\mathbf{y} \in \mathbb{R}^k$.

## Main declarations

- `Papers.arxiv_2412_12070.exists_antitone_le_khinchin`,
  `Papers.arxiv_2412_12070.exists_antitone_le_gallagher`.
- `Papers.arxiv_2412_12070.simulAdmissibleSet`,
  `Papers.arxiv_2412_12070.lebesgue_secondMoment_simultaneous`,
  `Papers.arxiv_2412_12070.lebesgue_secondMoment_multiplicative`,
  `Papers.arxiv_2412_12070.lebesgue_qia_of_indicator_bound`.
- `Papers.arxiv_2412_12070.volume_inhomSimulApproxSet_rpow_eq_one`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 1188–1297 (§2.5 Remark 2.7
`\label{AssumeUpper}` and §2.6 Theorem 2.8 `\label{LebesgueEstimate}`), together with the
inhomogeneous full-measure power-law lemma used in the divergence proofs.
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Upper-regularization of divergent approximation functions (Remark 2.7) -/

private lemma sum_Icc_one_sub_one (M : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) M, g (n - 1) = ∑ n ∈ Finset.range M, g n :=
  Finset.sum_bij (fun n _ ↦ n - 1)
    (fun _ hn ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hn; omega))
    (fun _ h₁ _ h₂ _ ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega)
    (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hm; omega⟩,
      by omega⟩) (fun _ _ ↦ rfl)

private lemma not_summable_of_infinitely_many_dyadic_blocks {w : ℕ → ℝ}
    (hw_nn : ∀ n, 0 ≤ w n) {c : ℝ} (hc : 0 < c)
    (hstep : ∀ M : ℕ, ∃ m : ℕ, 2 * max M 1 ≤ m ∧ c ≤ ∑ n ∈ Finset.Ioc M m, w (n - 1)) :
    ¬Summable w := by
  intro hsum
  obtain ⟨J, hJ⟩ := exists_nat_gt ((∑' n : ℕ, w n) / c)
  have hex : ∀ j : ℕ, ∃ seq : Fin (j + 1) → ℕ, ∀ i : Fin j,
      2 * max (seq i.castSucc) 1 ≤ seq i.succ ∧
        c ≤ ∑ n ∈ Finset.Ioc (seq i.castSucc) (seq i.succ), w (n - 1) := by
    intro j; induction j with
    | zero => exact ⟨fun _ ↦ 0, fun i ↦ i.elim0⟩
    | succ j ih =>
      obtain ⟨seq, hseq⟩ := ih; obtain ⟨m, hm1, hm2⟩ := hstep (seq (Fin.last j))
      refine ⟨Fin.snoc seq m, fun i ↦ ?_⟩
      by_cases hi : i.1 < j
      · let i' : Fin j := ⟨i.1, hi⟩
        rw [show i.castSucc = i'.castSucc.castSucc from Fin.ext rfl,
          show i.succ = i'.succ.castSucc from Fin.ext rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hseq i'
      · obtain rfl : i = Fin.last j := Fin.ext (by dsimp [Fin.last]; omega)
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact ⟨hm1, hm2⟩
  obtain ⟨seq, hseq⟩ := hex J
  have hmono : StrictMono seq := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by have := (hseq i).1; omega
  have hsub : (Finset.univ.biUnion fun i : Fin J ↦ Finset.Ioc (seq i.castSucc) (seq i.succ)) ⊆
      Finset.Icc (1 : ℕ) (seq (Fin.last J)) := by
    intro n hn; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hn; simp only [Finset.mem_Ioc] at hi
    exact Finset.mem_Icc.mpr ⟨by omega, hi.2.trans (hmono.monotone (Fin.le_last i.succ))⟩
  have hsum_ge : (J : ℝ) * c ≤ ∑ n ∈ Finset.range (seq (Fin.last J)), w n := calc
    (J : ℝ) * c = ∑ _i : Fin J, c := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i : Fin J, ∑ n ∈ Finset.Ioc (seq i.castSucc) (seq i.succ), w (n - 1) :=
        Finset.sum_le_sum fun i _ ↦ (hseq i).2
    _ = ∑ n ∈ Finset.univ.biUnion (fun i : Fin J ↦ Finset.Ioc (seq i.castSucc) (seq i.succ)),
          w (n - 1) := (Finset.sum_biUnion fun i₁ _ i₂ _ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Ioc] at h1 h2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hmono.monotone (show i₁.succ ≤ i₂.castSucc from Fin.le_def.mpr (by simp; omega))
          omega
        · have := hmono.monotone (show i₂.succ ≤ i₁.castSucc from Fin.le_def.mpr (by simp; omega))
          omega).symm
    _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (seq (Fin.last J)), w (n - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hw_nn _
    _ = ∑ n ∈ Finset.range (seq (Fin.last J)), w n := sum_Icc_one_sub_one _ _
  linarith [hsum.sum_le_tsum (Finset.range (seq (Fin.last J))) fun n _ ↦ hw_nn n,
    (div_lt_iff₀ hc).mp hJ]

private lemma exists_antitone_min_upper {ψ u : ℕ → ℝ} (hψ : IsApproximationFunction ψ)
    (hu_nn : ∀ n, 0 ≤ u n) (hu_anti : AntitoneOn u (Set.Ici 1))
    (Φ : ℕ → ℝ → ℝ) (hΦ_nn : ∀ n x, 1 ≤ n → 0 ≤ x → 0 ≤ Φ n x)
    (hΦ_mono : ∀ n, 1 ≤ n → MonotoneOn (Φ n) (Set.Ici 0))
    (hdiv : ¬Summable (fun n : ℕ ↦ Φ (n + 1) (ψ (n + 1)))) {c : ℝ} (hc : 0 < c)
    (hblock : ∀ M m : ℕ, 2 * max M 1 ≤ m → c ≤ ∑ n ∈ Finset.Ioc M m, Φ n (u m)) :
    ∃ ψ' : ℕ → ℝ, IsApproximationFunction ψ' ∧ (∀ n, 1 ≤ n → ψ' n ≤ ψ n) ∧
      (∀ n, 1 ≤ n → ψ' n ≤ u n) ∧ ¬Summable (fun n : ℕ ↦ Φ (n + 1) (ψ' (n + 1))) := by
  obtain ⟨hψ_b, hψ_a⟩ := (isApproximationFunction_def ψ).mp hψ
  let ψ' : ℕ → ℝ := fun n ↦ min (ψ n) (u n)
  refine ⟨ψ', (isApproximationFunction_def ψ').mpr ⟨fun n hn ↦ ⟨le_min (hψ_b n hn).1 (hu_nn n),
      (min_le_left _ _).trans_lt (hψ_b n hn).2⟩,
      fun m hm n hn hmn ↦ min_le_min (hψ_a hm hn hmn) (hu_anti hm hn hmn)⟩,
    fun n _ ↦ min_le_left _ _, fun n _ ↦ min_le_right _ _, ?_⟩
  by_cases hev : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ψ (n + 1) ≤ u (n + 1)
  · obtain ⟨N₀, hN₀⟩ := hev; intro hsum'
    have hshift : Summable (fun n : ℕ ↦ Φ (n + N₀ + 1) (ψ (n + N₀ + 1))) :=
      ((summable_nat_add_iff N₀).mpr hsum').congr fun n ↦ by
        dsimp only [ψ']; rw [min_eq_left (hN₀ (n + N₀) (by omega)), Nat.add_right_comm]
    exact hdiv ((summable_nat_add_iff N₀).mp (by simpa [Nat.add_right_comm] using hshift))
  · push Not at hev
    refine not_summable_of_infinitely_many_dyadic_blocks
      (fun n ↦ hΦ_nn (n + 1) (ψ' (n + 1)) (by omega)
        (le_min (hψ_b (n + 1) (by omega)).1 (hu_nn (n + 1)))) hc fun M ↦ ?_
    obtain ⟨m₀, hm₀_ge, hm₀_gt⟩ := hev (2 * max M 1)
    have hM1 : 1 ≤ max M 1 := le_max_right M 1
    refine ⟨m₀ + 1, by omega,
      (hblock M (m₀ + 1) (by omega)).trans (Finset.sum_le_sum fun n hn ↦ ?_)⟩
    simp only [Finset.mem_Ioc] at hn; rw [show n - 1 + 1 = n by omega]
    have hn1 : (1 : ℕ) ≤ n := by omega
    have hm1 : (1 : ℕ) ≤ m₀ + 1 := by omega
    exact hΦ_mono n hn1 (hu_nn (m₀ + 1)) (le_min (hψ_b n hn1).1 (hu_nn n))
      (le_min (hm₀_gt.le.trans (hψ_a hn1 hm1 hn.2)) (hu_anti hn1 hm1 hn.2))

/-- **Remark 2.7 (`\label{AssumeUpper}`, simultaneous case)**: for $k \ge 1$ and any admissible
approximation function $\psi$ with $\sum_{n=1}^\infty \psi(n)^k = \infty$, there exists an
admissible approximation function $\psi' \le \psi$ satisfying $\psi'(n) \le \frac{1}{2} n^{-1/k}$
for all $n \ge 1$ and $\sum_{n=1}^\infty \psi'(n)^k = \infty$. -/
theorem exists_antitone_le_khinchin {k : ℕ} (hk : 1 ≤ k) {ψ : ℕ → ℝ}
    (hψ : IsApproximationFunction ψ)
    (hdiv : ¬Summable (fun n : ℕ ↦ ψ (n + 1) ^ k)) :
    ∃ ψ' : ℕ → ℝ,
      IsApproximationFunction ψ' ∧
      (∀ n, 1 ≤ n → ψ' n ≤ ψ n) ∧
      (∀ n, 1 ≤ n → ψ' n ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) ∧
      ¬Summable (fun n : ℕ ↦ ψ' (n + 1) ^ k) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine exists_antitone_min_upper hψ (fun n ↦ by positivity)
    (fun m hm _ _ hmn ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 1 ≤ m from hm))
        (by exact_mod_cast hmn) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hkR.le))
      (by norm_num))
    (fun _ x ↦ x ^ k) (fun _ _ _ hx ↦ pow_nonneg hx k)
    (fun _ _ _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab k)
    hdiv (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1)) fun M m hm ↦ ?_
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hcard : (m : ℝ) / 2 ≤ ((Finset.Ioc M m).card : ℝ) := by
    rw [Nat.card_Ioc]
    have h2m : (m : ℝ) ≤ ((2 * (m - M) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by have := le_max_left M 1; omega)
    push_cast at h2m; linarith
  have huk : ((1 / 2 : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) ^ k = (1 / 2 : ℝ) ^ k * (m : ℝ)⁻¹ := by
    rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) k, ← Real.rpow_mul hmR.le,
      show -(1 : ℝ) / (k : ℝ) * (k : ℝ) = -1 by field_simp [hkR.ne'], Real.rpow_neg_one]
  rw [Finset.sum_const, nsmul_eq_mul, huk]
  calc (1 / 2 : ℝ) ^ (k + 1) = ((m : ℝ) / 2) * ((1 / 2 : ℝ) ^ k * (m : ℝ)⁻¹) := by
        rw [pow_succ']; field_simp [hmR.ne']
    _ ≤ ((Finset.Ioc M m).card : ℝ) * ((1 / 2 : ℝ) ^ k * (m : ℝ)⁻¹) := by gcongr

/-- **Remark 2.7 (`\label{AssumeUpper}`, multiplicative case)**: for $k \in \mathbb{N}$ (in
particular $k \ge 2$) and any admissible approximation function $\psi$ with
$\sum_{n=1}^\infty \psi(n) (\log n)^{k-1} = \infty$, there exists an admissible approximation
function $\psi' \le \psi$ satisfying $\psi'(n) \le \frac{1}{2} n^{-1}$ for all $n \ge 1$ and
$\sum_{n=1}^\infty \psi'(n) (\log n)^{k-1} = \infty$. -/
theorem exists_antitone_le_gallagher {k : ℕ} {ψ : ℕ → ℝ}
    (hψ : IsApproximationFunction ψ)
    (hdiv : ¬Summable (fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1))) :
    ∃ ψ' : ℕ → ℝ,
      IsApproximationFunction ψ' ∧
      (∀ n, 1 ≤ n → ψ' n ≤ ψ n) ∧
      (∀ n, 1 ≤ n → ψ' n ≤ (1 / 2 : ℝ) * (n : ℝ)⁻¹) ∧
      ¬Summable (fun n : ℕ ↦ ψ' (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine exists_antitone_min_upper hψ (fun n ↦ by positivity)
    (fun m hm _ _ hmn ↦ mul_le_mul_of_nonneg_left
      (inv_anti₀ (by exact_mod_cast (show 1 ≤ m from hm)) (by exact_mod_cast hmn)) (by norm_num))
    (fun n x ↦ x * Real.log (n : ℝ) ^ (k - 1))
    (fun n _ _ hx ↦ mul_nonneg hx
      (pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) _))
    (fun n _ _ _ _ _ hab ↦ mul_le_mul_of_nonneg_right hab
      (pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) _))
    hdiv (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * Real.log 2 ^ (k - 1)) fun M m hm ↦ ?_
  let M' : ℕ := max M 1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hcard : (m : ℝ) / 2 ≤ ((Finset.Ioc M' m).card : ℝ) := by
    rw [Nat.card_Ioc]
    have h2m : (m : ℝ) ≤ ((2 * (m - M') : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by dsimp only [M'] at hm ⊢; omega)
    push_cast at h2m; linarith
  calc (1 / 4 : ℝ) * Real.log 2 ^ (k - 1)
      = ((m : ℝ) / 2) * ((1 / 2 : ℝ) * (m : ℝ)⁻¹ * Real.log 2 ^ (k - 1)) := by
          linear_combination ((1 / 4 : ℝ) * Real.log 2 ^ (k - 1)) * (mul_inv_cancel₀ hmR.ne').symm
    _ ≤ ((Finset.Ioc M' m).card : ℝ) * ((1 / 2 : ℝ) * (m : ℝ)⁻¹ * Real.log 2 ^ (k - 1)) := by gcongr
    _ = ∑ _n ∈ Finset.Ioc M' m, ((1 / 2 : ℝ) * (m : ℝ)⁻¹ * Real.log 2 ^ (k - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.Ioc M' m, ((1 / 2 : ℝ) * (m : ℝ)⁻¹) * Real.log (n : ℝ) ^ (k - 1) :=
          Finset.sum_le_sum fun n hn ↦ by
            simp only [Finset.mem_Ioc, M'] at hn
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
            have := pow_le_pow_left₀ hlog2.le (Real.log_le_log two_pos hn2) (k - 1)
            nlinarith [inv_nonneg.mpr hmR.le]
    _ ≤ ∑ n ∈ Finset.Ioc M m, ((1 / 2 : ℝ) * (m : ℝ)⁻¹) * Real.log (n : ℝ) ^ (k - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc (le_max_left M 1) le_rfl)
            fun n hn _ ↦ by
              simp only [Finset.mem_Ioc] at hn
              have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n)
              positivity

/-! ### Specializations of Theorem 2.8 and weighted quasi-independence bridge -/

private lemma min_le_rpow_quarter_three_quarters {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul, min_eq_left hb]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [Real.zero_rpow (by norm_num), mul_zero, min_eq_right ha]
    · rcases le_total a b with h | h
      · rw [min_eq_left h]
        calc a = a ^ ((1 / 4 : ℝ) + (3 / 4 : ℝ)) := by norm_num
          _ = a ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) := Real.rpow_add ha_pos _ _
          _ ≤ a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) := by gcongr
      · rw [min_eq_right h]
        calc b = b ^ ((1 / 4 : ℝ) + (3 / 4 : ℝ)) := by norm_num
          _ = b ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) := Real.rpow_add hb_pos _ _
          _ ≤ a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) := by gcongr

/-- Simultaneous admissible set system $A_n = A_n^\circ(\psi(2^r)/2^r)$ for $n \in [2^{r-1}, 2^r)$
when $\psi(2^r) > 0$, and $\emptyset$ otherwise. -/
@[expose] noncomputable def simulAdmissibleSet {k : ℕ} (y : Fin k → ℝ) (ψ : ℕ → ℝ) (n : ℕ) :
    Set (Fin k → ℝ) :=
  if 1 ≤ n ∧ 0 < ψ (2 ^ dyadicBlockOf n) then
    approxAnnulus y n (fun _ ↦ ψ (2 ^ dyadicBlockOf n) / (2 : ℝ) ^ dyadicBlockOf n)
  else ∅

/-- Evaluation of `simulAdmissibleSet` when $n \ge 1$ and $\psi(2^r) > 0$. -/
theorem simulAdmissibleSet_of_pos {k : ℕ} (y : Fin k → ℝ) (ψ : ℕ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hψ : 0 < ψ (2 ^ dyadicBlockOf n)) :
    simulAdmissibleSet y ψ n =
      approxAnnulus y n (fun _ ↦ ψ (2 ^ dyadicBlockOf n) / (2 : ℝ) ^ dyadicBlockOf n) := by
  dsimp only [simulAdmissibleSet]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, hψ⟩ h

/-- Evaluation of `simulAdmissibleSet` on an inactive index. -/
theorem simulAdmissibleSet_of_not_pos {k : ℕ} (y : Fin k → ℝ) (ψ : ℕ → ℝ) {n : ℕ}
    (h : ¬(1 ≤ n ∧ 0 < ψ (2 ^ dyadicBlockOf n))) :
    simulAdmissibleSet y ψ n = ∅ := by
  dsimp only [simulAdmissibleSet]
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

/-- **Theorem 2.8 (`\label{LebesgueEstimate}`, simultaneous specialization)**: for $k \ge 2$,
$\mathbf{y} \in \mathbb{R}^k$, and an admissible approximation function $\psi$ satisfying
$\psi(n) \le \frac{1}{2} n^{-1/k}$ and the dyadic lower bound
$\psi(2^r)/2^r \ge c_0 2^{-(1 + (1+\tau)/k) r}$, the simultaneous system satisfies
$M_N(\lambda_k) \le E_N(\lambda_k)^2 + C_{\mathrm{err}} E_N(\lambda_k)$. -/
theorem lebesgue_secondMoment_simultaneous {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ)
    {ψ : ℕ → ℝ} (hψ : IsApproximationFunction ψ)
    (hψ_ub : ∀ n, 1 ≤ n → ψ n ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (k : ℝ)))
    {τ c₀ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / (2 * (k : ℝ))) (hc₀ : 0 < c₀)
    (hd_lo : ∀ r : ℕ, 1 ≤ r → 0 < ψ (2 ^ r) →
      c₀ * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ)) ≤ ψ (2 ^ r) / (2 : ℝ) ^ r) :
    let f : ℕ → (Fin k → ℝ) → ℝ := fun n x ↦ (simulAdmissibleSet y ψ n).indicator 1 x
    ∃ C_err > 0, ∀ N : ℕ,
      secondMomentMN (unitCubeLebesgue k) f N ≤
        momentEN (unitCubeLebesgue k) f N ^ 2 + C_err * momentEN (unitCubeLebesgue k) f N := by
  obtain ⟨hψ_b, hψ_a⟩ := (isApproximationFunction_def ψ).mp hψ
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let p : ℕ → ℝ := fun r ↦ ψ (2 ^ r) ^ k
  let M : Set ℕ := {r | 1 ≤ r ∧ 0 < p r}
  let I : ℕ → Finset Unit := fun _ ↦ Finset.univ
  let d : ℕ → Unit → Fin k → ℝ := fun r _ _ ↦ ψ (2 ^ r) / (2 : ℝ) ^ r
  have hp_anti : AntitoneOn p (Set.Ici 1) := fun _ _ _ _ hrs ↦
    pow_le_pow_left₀ (hψ_b _ Nat.one_le_two_pow).1
      (hψ_a Nat.one_le_two_pow Nat.one_le_two_pow (Nat.pow_le_pow_right (by omega) hrs)) k
  have hp_bounds : ∀ r, 1 ≤ r → 0 ≤ p r ∧ p r ≤ (2 : ℝ) ^ (-(r : ℤ)) := fun r _ ↦ by
    have hnn := (hψ_b (2 ^ r) Nat.one_le_two_pow).1; refine ⟨pow_nonneg hnn k, ?_⟩
    calc ψ (2 ^ r) ^ k ≤ ((1 / 2 : ℝ) * ((2 ^ r : ℕ) : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ hnn (hψ_ub (2 ^ r) Nat.one_le_two_pow) k
      _ = (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (-(r : ℤ)) := by
          rw [mul_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) r,
            ← Real.rpow_mul two_pos.le,
            ← Real.rpow_natCast ((2 : ℝ) ^ ((r : ℝ) * (-(1 : ℝ) / (k : ℝ)))) k,
            ← Real.rpow_mul two_pos.le,
            show (r : ℝ) * (-(1 : ℝ) / (k : ℝ)) * (k : ℝ) = -(r : ℝ) by field_simp [hkR.ne'],
            zpow_neg, zpow_natCast, Real.rpow_neg two_pos.le, Real.rpow_natCast]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num))
          (by positivity)).trans_eq (one_mul _)
  have hAdm_eq : simulAdmissibleSet y ψ = admissibleSet y M I d := by
    funext n
    have hiff : (1 ≤ n ∧ 0 < ψ (2 ^ dyadicBlockOf n)) ↔
        (1 ≤ n ∧ dyadicBlockOf n ∈ M) := by
      refine ⟨fun ⟨hn, hψp⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, hrM⟩ ↦ ⟨hn, ?_⟩⟩
      · exact ⟨by rw [dyadicBlockOf_def]; omega, pow_pos hψp k⟩
      · by_contra hle; push Not at hle
        have hpow : 0 < ψ (2 ^ dyadicBlockOf n) ^ k := hrM.2
        rw [le_antisymm hle (hψ_b _ Nat.one_le_two_pow).1, zero_pow (by omega)] at hpow
        exact lt_irrefl 0 hpow
    by_cases h1 : 1 ≤ n ∧ 0 < ψ (2 ^ dyadicBlockOf n)
    · have h2 := hiff.mp h1
      rw [admissibleSet_of_mem y M I d h2.1 h2.2]
      dsimp only [simulAdmissibleSet, I, d]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      simp [Set.iUnion_const]
    · have h2 := mt hiff.mpr h1
      rw [admissibleSet_of_not_mem y M I d h2]
      dsimp only [simulAdmissibleSet]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h h1
  obtain ⟨C_err, hCerr, hbound⟩ := lebesgue_secondMoment_admissible hk y hτ0 hτ1 hc₀ zero_lt_one
    p hp_anti hp_bounds M (fun r hr ↦ hr) I
    (fun r _ ↦ by
      simp [I, one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r] : (1 : ℝ) ≤ r + 1)])
    d
    (fun r hr _ _ _ ↦ by
      have hψp : 0 < ψ (2 ^ r) := by
        by_contra hle; push Not at hle
        have : 0 < p r := hr.2; dsimp only [p] at this
        rw [le_antisymm hle (hψ_b _ Nat.one_le_two_pow).1, zero_pow (by omega)] at this
        exact lt_irrefl 0 this
      refine ⟨hd_lo r hr.1 hψp, ?_⟩
      dsimp only [d]
      have hub := hψ_ub (2 ^ r) Nat.one_le_two_pow
      have hrpow_le : ((2 ^ r : ℕ) : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast Nat.one_le_two_pow (n := r) : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ))
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hkR.le)
      rw [zpow_neg, zpow_natCast]
      calc ψ (2 ^ r) / (2 : ℝ) ^ r
          ≤ ((1 / 2 : ℝ) * ((2 ^ r : ℕ) : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) / (2 : ℝ) ^ r := by gcongr
        _ ≤ ((1 / 2 : ℝ) * 1) / (2 : ℝ) ^ r := by gcongr
        _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by ring)
    (fun _ _ _ _ ↦ by dsimp only [d, p]; simp [← pow_mul, mul_comm _ k])
    (fun _ _ _ _ _ _ _ _ hne ↦ absurd (Subsingleton.elim _ _) hne)
    ⟨1, zero_lt_one, fun r _ s _ _ _ _ ↦ by
      dsimp only [I, d]; simp only [Finset.univ_unique, Finset.sum_singleton, one_mul,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hr0 : 0 ≤ ψ (2 ^ r) / (2 : ℝ) ^ r :=
        div_nonneg (hψ_b (2 ^ r) Nat.one_le_two_pow).1 (by positivity)
      have hs0 : 0 ≤ ψ (2 ^ s) / (2 : ℝ) ^ s :=
        div_nonneg (hψ_b (2 ^ s) Nat.one_le_two_pow).1 (by positivity)
      refine (pow_le_pow_left₀ (le_min hr0 hs0)
        (min_le_rpow_quarter_three_quarters hr0 hs0) k).trans_eq ?_
      dsimp only [p]
      rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) k,
        ← Real.rpow_natCast (_ ^ (3 / 4 : ℝ)) k, ← Real.rpow_mul hr0, ← Real.rpow_mul hs0]
      congr 1
      · rw [show ψ (2 ^ r) ^ k / (2 : ℝ) ^ (k * r) = (ψ (2 ^ r) / (2 : ℝ) ^ r) ^ k by
          rw [div_pow, ← pow_mul, mul_comm r k], ← Real.rpow_natCast _ k, ← Real.rpow_mul hr0]
        congr 1; ring
      · rw [show ψ (2 ^ s) ^ k / (2 : ℝ) ^ (k * s) = (ψ (2 ^ s) / (2 : ℝ) ^ s) ^ k by
          rw [div_pow, ← pow_mul, mul_comm s k], ← Real.rpow_natCast _ k, ← Real.rpow_mul hs0]
        congr 1; ring⟩
  exact ⟨C_err, hCerr, fun N ↦ by simpa only [hAdm_eq] using hbound N⟩

/-- **Theorem 2.8 (`\label{LebesgueEstimate}`, multiplicative specialization)**: for $k \ge 2$,
$\mathbf{y} \in \mathbb{R}^k$, and a multiplicative admissible system indexed by
$I_r \subset \mathbb{Z}^{k-1}$ with side lengths `dyadicBoxSide k (p r / 2 ^ (k * r)) i`,
$M_N(\lambda_k) \le E_N(\lambda_k)^2 + C_{\mathrm{err}} E_N(\lambda_k)$. -/
theorem lebesgue_secondMoment_multiplicative {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ)
    {τ c₀ C_I : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / (2 * (k : ℝ)))
    (hc₀ : 0 < c₀) (hCI : 0 < C_I)
    (p : ℕ → ℝ) (hp_anti : AntitoneOn p (Set.Ici 1))
    (hp_bounds : ∀ r, 1 ≤ r → 0 ≤ p r ∧ p r ≤ (2 : ℝ) ^ (-(r : ℤ)))
    (M : Set ℕ) (hM : ∀ r ∈ M, 1 ≤ r ∧ 0 < p r)
    (I : ℕ → Finset (Fin (k - 1) → ℤ))
    (hI_card : ∀ r ∈ M, ((I r).card : ℝ) ≤ C_I * (r + 1 : ℝ) ^ (k - 1))
    (hd_bounds : ∀ r ∈ M, ∀ i ∈ I r, ∀ j : Fin k,
      c₀ * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ)) ≤
          dyadicBoxSide k (p r / (2 : ℝ) ^ (k * r)) i j ∧
        dyadicBoxSide k (p r / (2 : ℝ) ^ (k * r)) i j ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))
    (hd_disj : ∀ r ∈ M, ∀ n ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r),
      (I r : Set (Fin (k - 1) → ℤ)).PairwiseDisjoint
        (fun i ↦ approxAnnulus y n (dyadicBoxSide k (p r / (2 : ℝ) ^ (k * r)) i))) :
    let d := fun r i ↦ dyadicBoxSide k (p r / (2 : ℝ) ^ (k * r)) i
    let A := admissibleSet y M I d
    let f : ℕ → (Fin k → ℝ) → ℝ := fun n x ↦ (A n).indicator 1 x
    ∃ C_err > 0, ∀ N : ℕ,
      secondMomentMN (unitCubeLebesgue k) f N ≤
        momentEN (unitCubeLebesgue k) f N ^ 2 + C_err * momentEN (unitCubeLebesgue k) f N :=
  lebesgue_secondMoment_admissible hk y hτ0 hτ1 hc₀ hCI p hp_anti hp_bounds M hM I hI_card
    (fun r i ↦ dyadicBoxSide k (p r / (2 : ℝ) ^ (k * r)) i) hd_bounds
    (fun r _ i _ ↦ prod_dyadicBoxSide hk (p r / (2 : ℝ) ^ (k * r)) i) hd_disj
    ⟨(13 : ℝ) ^ (k - 1), by positivity, fun r hr s hs _ i _ ↦
      sum_prod_min_dyadic_rpow_le hk (div_nonneg (hM r hr).2.le (by positivity))
        (div_nonneg (hM s hs).2.le (by positivity)) (I s) i⟩

/-- **Weighted indicator quasi-independence bridge**: if $0 \le f_n \le \mathbf{1}_{A_n}$,
$\alpha \lambda_k(A_n) \le \int_{[0,1]^k} f_n\,d\lambda_k$ for $n \ge 1$ ($\alpha > 0$), and
$M_N(\mathbf{1}_A) \le E_N(\mathbf{1}_A)^2 + C_{\mathrm{err}} E_N(\mathbf{1}_A)$, then for every
$C > \alpha^{-2}$ there exists $B_0 \ge 0$ such that
$M_N(f) \le C E_N(f)^2 + B_0$ for all $N$. -/
theorem lebesgue_qia_of_indicator_bound {k : ℕ}
    {A : ℕ → Set (Fin k → ℝ)} (hA_meas : ∀ n, MeasurableSet (A n))
    {f : ℕ → (Fin k → ℝ) → ℝ} (hf_meas : ∀ n, Measurable (f n))
    (hf_nn : ∀ n x, 0 ≤ f n x)
    (hf_le : ∀ n x, f n x ≤ (A n).indicator 1 x)
    {α C_err : ℝ} (hα0 : 0 < α)
    (hf_int_ge : ∀ n, 1 ≤ n →
      α * lebesgueCubeIntegral (fun x ↦ (A n).indicator 1 x) ≤ lebesgueCubeIntegral (f n))
    (hA_qia : ∀ N : ℕ,
      secondMomentMN (unitCubeLebesgue k) (fun n x ↦ (A n).indicator 1 x) N ≤
        momentEN (unitCubeLebesgue k) (fun n x ↦ (A n).indicator 1 x) N ^ 2 +
          C_err * momentEN (unitCubeLebesgue k) (fun n x ↦ (A n).indicator 1 x) N)
    {C : ℝ} (hC_gt : α ^ (-2 : ℤ) < C) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ N : ℕ,
      secondMomentMN (unitCubeLebesgue k) f N ≤ C * momentEN (unitCubeLebesgue k) f N ^ 2 + B₀ := by
  let μ := unitCubeLebesgue k
  let g : ℕ → (Fin k → ℝ) → ℝ := fun n x ↦ (A n).indicator 1 x
  have hg_memLp : ∀ n, MemLp (g n) 2 μ := fun n ↦
    (memLp_const (1 : ℝ)).indicator (hA_meas n).nullMeasurableSet
  have hf_memLp : ∀ n, MemLp (f n) 2 μ := fun n ↦
    (hg_memLp n).mono' (hf_meas n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hf_nn n x)]; exact hf_le n x)
  have hprod_int_le : ∀ m n,
      cubeIntegral μ (fun x ↦ f m x * f n x) ≤ cubeIntegral μ (fun x ↦ g m x * g n x) :=
    fun m n ↦ by
    rw [cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k),
      cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k)]
    have hg_int : Integrable (fun x ↦ g m x * g n x) μ := by
      rw [show (fun x ↦ g m x * g n x) = (A m ∩ A n).indicator 1 by
        ext x; by_cases hm : x ∈ A m <;> by_cases hn : x ∈ A n <;> simp [g, hm, hn]]
      exact (integrable_const (1 : ℝ)).indicator ((hA_meas m).inter (hA_meas n))
    have hpt : ∀ x, f m x * f n x ≤ g m x * g n x := fun x ↦
      mul_le_mul (hf_le m x) (hf_le n x) (hf_nn n x)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    exact integral_mono (hg_int.mono' ((hf_meas m).mul (hf_meas n)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hf_nn m x) (hf_nn n x))]; exact hpt x)) hg_int hpt
  let δ : ℝ := C - α ^ (-2 : ℤ); have hδ : 0 < δ := sub_pos.mpr hC_gt
  let K : ℝ := max C_err 0 * α⁻¹
  refine ⟨K ^ 2 / (4 * δ), by positivity, fun N ↦ ?_⟩
  have hEN_g_nn : 0 ≤ momentEN μ g N :=
    momentEN_nonneg μ (fun n x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) N
  have hEN_f_nn : 0 ≤ momentEN μ f N := momentEN_nonneg μ hf_nn N
  have hEN_g_le : momentEN μ g N ≤ α⁻¹ * momentEN μ f N := by
    have hrel : α * momentEN μ g N ≤ momentEN μ f N := by
      rw [momentEN_def, momentEN_def, Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [cubeIntegral_unitCubeLebesgue, cubeIntegral_unitCubeLebesgue]
      exact hf_int_ge n (Finset.mem_Icc.mp hn).1
    exact (by field_simp [hα0.ne'] : momentEN μ g N = α⁻¹ * (α * momentEN μ g N)).trans_le
      (mul_le_mul_of_nonneg_left hrel (by positivity))
  have hMN_le : secondMomentMN μ f N ≤ secondMomentMN μ g N := by
    rw [secondMomentMN_eq_double_sum (unitCubeLebesgue_compl_Icc k) hf_memLp,
      secondMomentMN_eq_double_sum (unitCubeLebesgue_compl_Icc k) hg_memLp]
    exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hprod_int_le m n
  calc secondMomentMN μ f N ≤ momentEN μ g N ^ 2 + C_err * momentEN μ g N := hMN_le.trans (hA_qia N)
    _ ≤ momentEN μ g N ^ 2 + max C_err 0 * momentEN μ g N := by gcongr; exact le_max_left _ _
    _ ≤ (α⁻¹ * momentEN μ f N) ^ 2 + max C_err 0 * (α⁻¹ * momentEN μ f N) := by gcongr
    _ = α ^ (-2 : ℤ) * momentEN μ f N ^ 2 + K * momentEN μ f N := by
        dsimp only [K]; rw [zpow_neg, zpow_ofNat, mul_pow, ← inv_pow]; ring
    _ ≤ C * momentEN μ f N ^ 2 + K ^ 2 / (4 * δ) := by
        have hid : (C * momentEN μ f N ^ 2 + K ^ 2 / (4 * δ) -
            (α ^ (-2 : ℤ) * momentEN μ f N ^ 2 + K * momentEN μ f N)) * (4 * δ) =
            (2 * δ * momentEN μ f N - K) ^ 2 := by
          rw [show C = α ^ (-2 : ℤ) + δ by dsimp only [δ]; ring]; field_simp [hδ.ne']; ring
        nlinarith [sq_nonneg (2 * δ * momentEN μ f N - K)]

/-! ### Full-measure inhomogeneous power-law lemma -/

private lemma sum_rpow_neg_one_sub_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ) :
    ∑ b ∈ Finset.Icc (1 : ℕ) M, (b : ℝ) ^ (-(1 - η)) ≤ (M : ℝ) ^ η / η := by
  induction M with
  | zero => simp [Real.zero_rpow hη0.ne']
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, zero_add,
        Nat.cast_one, Real.one_rpow]
      rw [le_div_iff₀ hη0]; linarith
    · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hgm := Real.geom_mean_le_arith_mean2_weighted hη0.le (sub_nonneg.mpr hη1.le)
        (div_nonneg hmR.le hm1R.le) zero_le_one (add_sub_cancel η 1)
      rw [Real.one_rpow, mul_one, Real.div_rpow hmR.le hm1R.le,
        div_le_iff₀ (Real.rpow_pos_of_pos hm1R _)] at hgm
      have hrpow : ((m + 1 : ℕ) : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ) ^ η =
          ((m + 1 : ℕ) : ℝ) ^ (-(1 - η)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hm1R]; congr 1; ring
      have hmul : (η * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) + (1 - η)) * ((m + 1 : ℕ) : ℝ) ^ η =
          ((m + 1 : ℕ) : ℝ) ^ η - η * ((m + 1 : ℕ) : ℝ) ^ (-(1 - η)) := by
        rw [← hrpow]; field_simp [hm1R.ne']; push_cast; ring
      have hstep : ((m + 1 : ℕ) : ℝ) ^ (-(1 - η)) ≤
          (((m + 1 : ℕ) : ℝ) ^ η - (m : ℝ) ^ η) / η := by rw [le_div_iff₀ hη0]; linarith
      linarith [show (m : ℝ) ^ η / η + (((m + 1 : ℕ) : ℝ) ^ η - (m : ℝ) ^ η) / η =
        ((m + 1 : ℕ) : ℝ) ^ η / η by ring]

private lemma sum_rpow_neg_one_sub_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (N : ℕ) :
    ((N + 1 : ℝ) ^ η - (N₀ : ℝ) ^ η) / η ≤ ∑ n ∈ Finset.Icc N₀ N, (n : ℝ) ^ (-(1 - η)) := by
  have h1step : ∀ m : ℕ, 1 ≤ m →
      (((m + 1 : ℕ) : ℝ) ^ η - (m : ℝ) ^ η) / η ≤ (m : ℝ) ^ (-(1 - η)) := fun m hm ↦ by
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hgm := Real.geom_mean_le_arith_mean2_weighted hη0.le (sub_nonneg.mpr hη1.le)
      (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) zero_le_one (add_sub_cancel η 1)
    rw [Real.div_rpow (Nat.cast_nonneg _) hmR.le, Real.one_rpow, mul_one,
      div_le_iff₀ (Real.rpow_pos_of_pos hmR _)] at hgm
    rw [div_le_iff₀ hη0]
    have hrpow : (m : ℝ)⁻¹ * (m : ℝ) ^ η = (m : ℝ) ^ (-(1 - η)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hmR]; congr 1; ring
    have hmul : (η * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) + (1 - η)) * (m : ℝ) ^ η =
        (m : ℝ) ^ η + η * (m : ℝ) ^ (-(1 - η)) := by
      rw [← hrpow]; field_simp [hmR.ne']; push_cast; ring
    linarith
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, div_le_iff₀ hη0, zero_mul,
      sub_nonpos]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN₀) hη0.le
  | succ m ih =>
    by_cases hlt : m + 1 < N₀
    · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, div_le_iff₀ hη0, zero_mul, sub_nonpos]
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (show m + 1 + 1 ≤ N₀ by omega)) hη0.le
    · rw [Finset.sum_Icc_succ_top (by omega)]
      rcases eq_or_lt_of_le (show N₀ ≤ m + 1 by omega) with heq | _
      · subst heq; rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, zero_add]
        have hs := h1step (m + 1) (by omega); push_cast at hs ⊢; exact hs
      · have hs := h1step (m + 1) (by omega); push_cast at hs ⊢
        linarith [show (((m + 1 : ℝ) ^ η - (N₀ : ℝ) ^ η) / η +
          ((m + 1 + 1 : ℝ) ^ η - (m + 1 : ℝ) ^ η) / η =
          ((m + 1 + 1 : ℝ) ^ η - (N₀ : ℝ) ^ η) / η) by ring]

private lemma sum_inv_Icc_le (N : ℕ) :
    ∑ g ∈ Finset.Icc (1 : ℕ) N, (g : ℝ)⁻¹ ≤ 1 + Real.log (max N 1 : ℕ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp
    · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hmR hm1R)
      rw [Real.log_div hmR.ne' hm1R.ne'] at hlog
      have : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ := by
        field_simp [hm1R.ne']; push_cast; ring
      rw [max_eq_left hm_pos] at ih; rw [max_eq_left (by omega)]; linarith

/-- **Full-measure inhomogeneous power-law lemma**: for every $k \ge 1$, $\eta \in (0, 1/2)$, and
shift $\mathbf{y} \in \mathbb{R}^k$, the set $W_k(n \mapsto n^{-(1-\eta)/k}, \mathbf{y})$ has
full $k$-dimensional Lebesgue measure $1$. -/
theorem volume_inhomSimulApproxSet_rpow_eq_one {k : ℕ} (hk : 1 ≤ k) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (y : Fin k → ℝ) :
    unitCubeLebesgue k
      (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - η) / (k : ℝ))) y) = 1 := by
  classical
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1η : 0 < 1 - η := by linarith
  have hη_lt1 : η < 1 := by linarith
  let ψ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 - η) / (k : ℝ))
  let N₀ : ℕ := Nat.ceil ((2 : ℝ) ^ ((k : ℝ) / (1 - η))) + 2
  have hN₀_ge : 2 ≤ N₀ := by omega
  have hψ_pow_k : ∀ {n : ℕ}, 1 ≤ n → ψ n ^ k = (n : ℝ) ^ (-(1 - η)) := fun {n} hn ↦ by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [ψ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; congr 1; field_simp [hkR.ne']
  have hψ_half : ∀ n, N₀ ≤ n → ψ n ≤ 1 / 2 := fun n hn ↦ by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hceil : (2 : ℝ) ^ ((k : ℝ) / (1 - η)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil _ ≤ n by omega))
    have hpow := Real.rpow_le_rpow (by positivity) hceil (div_nonneg h1η.le hkR.le)
    rw [← Real.rpow_mul two_pos.le,
      show (k : ℝ) / (1 - η) * ((1 - η) / (k : ℝ)) = 1 by field_simp [h1η.ne', hkR.ne'],
      Real.rpow_one] at hpow
    dsimp only [ψ]
    rw [show -(1 - η) / (k : ℝ) = -((1 - η) / (k : ℝ)) by ring, Real.rpow_neg hnR.le]
    exact (inv_anti₀ (by positivity) hpow).trans_eq (by norm_num)
  let A : ℕ → Set (Fin k → ℝ) := fun n ↦
    if N₀ ≤ n then approxRect y n (fun _ ↦ ψ n / (n : ℝ)) else ∅
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ by
    dsimp only [A]; split_ifs
    · exact measurableSet_approxRect y n _
    · exact MeasurableSet.empty
  let μ := unitCubeLebesgue k
  let f : ℕ → (Fin k → ℝ) → ℝ := fun n x ↦ (A n).indicator 1 x
  have hf_memLp : ∀ n, MemLp (f n) 2 μ := fun n ↦
    (memLp_const (1 : ℝ)).indicator (hA_meas n).nullMeasurableSet
  have hvol_An : ∀ n, N₀ ≤ n → μ.real (A n) = (2 : ℝ) ^ k * (n : ℝ) ^ (-(1 - η)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hAn : A n = approxRect y n (fun _ ↦ ψ n / (n : ℝ)) := by simp [A, hn]
    rw [hAn, Measure.real]
    have hd_pos : ∀ _ : Fin k, 0 < ψ n / (n : ℝ) := fun _ ↦
      div_pos (Real.rpow_pos_of_pos hnR _) hnR
    have hd_half : ∀ _ : Fin k, (n : ℝ) * (ψ n / (n : ℝ)) ≤ 1 / 2 := fun _ ↦ by
      rw [mul_div_cancel₀ _ hnR.ne']; exact hψ_half n hn
    rw [unitCubeLebesgue_approxRect y hn1 hd_pos hd_half,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ by have := hd_pos ⟨0, hk⟩; positivity)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show 2 * (n : ℝ) * (ψ n / (n : ℝ)) = 2 * ψ n by field_simp [hnR.ne'], mul_pow,
      hψ_pow_k hn1]
  have hlimsup_sub : unitHalfOpenCube k ∩ Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop ⊆
      inhomSimulApproxSet k ψ y := by
    rintro x ⟨hx_cube, hx_lim⟩; rw [mem_inhomSimulApproxSet]; refine ⟨hx_cube, ?_⟩
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx_lim
    have hinf : {n : ℕ | N₀ ≤ n + 1 ∧ x ∈ A (n + 1)}.Infinite := by
      rw [Set.infinite_iff_exists_gt]; intro M
      obtain ⟨n, hn_ge, hxn⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx_lim (max (M + 1) N₀))
      exact ⟨n, ⟨by omega, hxn⟩, by omega⟩
    refine (hinf.image (add_left_injective 1).injOn).mono ?_
    rintro _ ⟨n, ⟨hn_ge, hxn⟩, rfl⟩
    simp only [A, hn_ge, ↓reduceIte, mem_approxRect_iff] at hxn
    refine ⟨Nat.succ_pos n, fun j ↦ ?_⟩
    have hnR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlt := hxn.2 j; rwa [mul_div_cancel₀ _ hnR.ne'] at hlt
  have hEN_ge : ∀ N : ℕ, N₀ ≤ N →
      (2 : ℝ) ^ k * (((N + 1 : ℝ) ^ η - (N₀ : ℝ) ^ η) / η) ≤ momentEN μ f N := fun N hN ↦ by
    rw [momentEN_def, Finset.sum_congr rfl fun n _ ↦ by
      rw [cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k),
        integral_indicator_one (hA_meas n)]]
    calc (2 : ℝ) ^ k * (((N + 1 : ℝ) ^ η - (N₀ : ℝ) ^ η) / η)
        ≤ (2 : ℝ) ^ k * ∑ n ∈ Finset.Icc N₀ N, (n : ℝ) ^ (-(1 - η)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_one_sub_ge hη0 hη_lt1 (by omega) N)
            (by positivity)
      _ = ∑ n ∈ Finset.Icc N₀ N, μ.real (A n) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n hn ↦
            (hvol_An n (Finset.mem_Icc.mp hn).1).symm
      _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) N, μ.real (A n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
            fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hdiv_f : ¬Summable (fun n : ℕ ↦ lebesgueCubeIntegral (f (n + 1))) := by
    intro hsum
    have hbd : ∀ N : ℕ, momentEN μ f N ≤ ∑' n : ℕ, lebesgueCubeIntegral (f (n + 1)) := fun N ↦ by
      rw [momentEN_eq_sum_range]
      dsimp only [μ]; simp_rw [cubeIntegral_unitCubeLebesgue]
      exact hsum.sum_le_tsum _ fun n _ ↦ by
        rw [← cubeIntegral_unitCubeLebesgue,
          cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k),
          integral_indicator_one (hA_meas (n + 1))]; exact ENNReal.toReal_nonneg
    let S_tot := ∑' n : ℕ, lebesgueCubeIntegral (f (n + 1))
    obtain ⟨N, hN⟩ := exists_nat_gt ((max S_tot 0 * η / (2 : ℝ) ^ k + (N₀ : ℝ) ^ η) ^ (1 / η) + N₀)
    have hN_ge : N₀ ≤ N := by
      have : 0 ≤ (max S_tot 0 * η / (2 : ℝ) ^ k + (N₀ : ℝ) ^ η) ^ (1 / η) :=
        Real.rpow_nonneg (by positivity) _
      exact_mod_cast (show (N₀ : ℝ) ≤ (N : ℝ) by linarith)
    have hpow_lt : max S_tot 0 * η / (2 : ℝ) ^ k + (N₀ : ℝ) ^ η < (N + 1 : ℝ) ^ η := by
      have h2 := Real.rpow_lt_rpow (by positivity)
        (show (max S_tot 0 * η / (2 : ℝ) ^ k + (N₀ : ℝ) ^ η) ^ (1 / η) < (N + 1 : ℝ) by linarith)
        hη0
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hη0.ne', Real.rpow_one] at h2
    have hlow := (hEN_ge N hN_ge).trans ((hbd N).trans (le_max_left S_tot 0))
    rw [mul_div_assoc', div_le_iff₀ hη0] at hlow
    have hlt_div : max S_tot 0 * η / (2 : ℝ) ^ k < (N + 1 : ℝ) ^ η - (N₀ : ℝ) ^ η := by linarith
    rw [div_lt_iff₀ (by positivity)] at hlt_div; linarith
  have hMN_bound : ∀ N : ℕ, secondMomentMN μ f N ≤
      momentEN μ f N ^ 2 +
        (2 * (8 : ℝ) ^ k * ((N : ℝ) ^ η / η) * (1 + Real.log (max N 1 : ℕ))) := by
    intro N
    rw [secondMomentMN_eq_double_sum (unitCubeLebesgue_compl_Icc k) hf_memLp]
    have hEN_sq : momentEN μ f N ^ 2 =
        ∑ m ∈ Finset.Icc (1 : ℕ) N, ∑ n ∈ Finset.Icc (1 : ℕ) N, μ.real (A m) * μ.real (A n) := by
      rw [sq, momentEN_def, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k),
        cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k),
        integral_indicator_one (hA_meas m), integral_indicator_one (hA_meas n)]
    have hint_eq : ∀ m n, cubeIntegral μ (fun x ↦ f m x * f n x) = μ.real (A m ∩ A n) := by
      intro m n; rw [cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k)]
      rw [show (fun x ↦ f m x * f n x) = (A m ∩ A n).indicator (1 : (Fin k → ℝ) → ℝ) by
        ext x; by_cases hxm : x ∈ A m <;> by_cases hxn : x ∈ A n <;> simp [f, hxm, hxn],
        integral_indicator_one ((hA_meas m).inter (hA_meas n))]
    let w : ℕ → ℕ → ℝ := fun m n ↦
      if N₀ ≤ m ∧ m ≤ n then
        (8 : ℝ) ^ k * (((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η)))
      else 0
    have hw_nn : ∀ m n, 0 ≤ w m n := fun m n ↦ by
      dsimp only [w]; split_ifs
      · positivity
      · exact le_rfl
    have hpair_le : ∀ {m n : ℕ}, N₀ ≤ m → m ≤ n →
        μ.real (A m ∩ A n) ≤ μ.real (A m) * μ.real (A n) +
          (8 : ℝ) ^ k * (((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η))) :=
      fun {m n} hm hmn ↦ by
      have hm1 : 1 ≤ m := by omega
      have hn1 : 1 ≤ n := by omega
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hnN₀ : N₀ ≤ n := hm.trans hmn
      have hAm : A m = approxRect y m (fun _ ↦ ψ m / (m : ℝ)) := by simp [A, hm]
      have hAn : A n = approxRect y n (fun _ ↦ ψ n / (n : ℝ)) := by simp [A, hnN₀]
      rw [hAm, hAn, Measure.real]
      have hov := unitCubeLebesgue_approxRect_inter_le y hm1 hn1
        (d₁ := fun _ ↦ ψ m / (m : ℝ)) (d₂ := fun _ ↦ ψ n / (n : ℝ))
        (fun _ ↦ div_pos (Real.rpow_pos_of_pos hmR _) hmR)
        (fun _ ↦ by rw [mul_div_cancel₀ _ hmR.ne']; exact hψ_half m hm)
        (fun _ ↦ div_pos (Real.rpow_pos_of_pos hnR _) hnR)
        (fun _ ↦ by rw [mul_div_cancel₀ _ hnR.ne']; exact hψ_half n hnN₀)
      let u := ψ m; let v := ψ n; let q := (Nat.gcd m n : ℝ) / (n : ℝ)
      let a := 4 * u * v; let b := 2 * q * v
      have hu0 : 0 ≤ u := by dsimp only [u, ψ]; positivity
      have hu1 : u ≤ 1 := (hψ_half m hm).trans (by norm_num)
      have hv0 : 0 ≤ v := by dsimp only [v, ψ]; positivity
      have hq0 : 0 ≤ q := by dsimp only [q]; positivity
      have hq1 : q ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast Nat.gcd_le_right m hn1)
      have htoR : (μ (approxRect y m (fun _ ↦ ψ m / (m : ℝ)) ∩
            approxRect y n (fun _ ↦ ψ n / (n : ℝ)))).toReal ≤ (a + b) ^ k := by
        refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hov).trans ?_
        rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ by positivity)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        refine pow_le_pow_left₀ (by positivity) ?_ k
        rw [show 2 * (m : ℝ) * (ψ m / (m : ℝ)) = 2 * ψ m by field_simp [hmR.ne'],
          show 2 * (n : ℝ) * (ψ n / (n : ℝ)) = 2 * ψ n by field_simp [hnR.ne']]
        dsimp only [a, b, u, v, q]
        have := min_le_right (ψ m / (m : ℝ)) (ψ n / (n : ℝ))
        have h2q : 2 * (Nat.gcd m n : ℝ) * (ψ n / (n : ℝ)) =
            2 * ((Nat.gcd m n : ℝ) / (n : ℝ)) * ψ n := by ring
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.gcd m n)]
      have hbin : (a + b) ^ k ≤ a ^ k + (8 : ℝ) ^ k * (q * v ^ k) := by
        rw [add_pow]
        have hsplit := Finset.sum_range_succ_comm (fun j ↦ a ^ j * b ^ (k - j) * (k.choose j : ℝ)) k
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hsplit
        rw [hsplit]; refine add_le_add_right ?_ _
        calc ∑ j ∈ Finset.range k, a ^ j * b ^ (k - j) * (k.choose j : ℝ)
            ≤ ∑ j ∈ Finset.range k, ((4 : ℝ) ^ k * (q * v ^ k)) * (k.choose j : ℝ) :=
              Finset.sum_le_sum fun j hj ↦ by
                have hjk : j + (k - j) = k := by have := Finset.mem_range.mp hj; omega
                have h42 : (4 : ℝ) ^ j * (2 : ℝ) ^ (k - j) ≤ (4 : ℝ) ^ k :=
                  (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) (k - j))
                    (by positivity)).trans_eq (by rw [← pow_add, hjk])
                have huj : u ^ j ≤ 1 := pow_le_one₀ hu0 hu1
                have hqkj : q ^ (k - j) ≤ q :=
                  (pow_le_pow_of_le_one hq0 hq1
                    (by have := Finset.mem_range.mp hj; omega)).trans_eq (pow_one q)
                refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                calc a ^ j * b ^ (k - j)
                    = ((4 : ℝ) ^ j * (2 : ℝ) ^ (k - j)) * u ^ j * q ^ (k - j) *
                        (v ^ j * v ^ (k - j)) := by
                      dsimp only [a, b]; rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
                  _ = ((4 : ℝ) ^ j * (2 : ℝ) ^ (k - j)) * u ^ j * q ^ (k - j) * v ^ k := by
                      rw [← pow_add, hjk]
                  _ ≤ (4 : ℝ) ^ k * 1 * q * v ^ k := by gcongr
                  _ = (4 : ℝ) ^ k * (q * v ^ k) := by ring
          _ ≤ ((4 : ℝ) ^ k * (q * v ^ k)) * (2 : ℝ) ^ k := by
              rw [← Finset.mul_sum]
              have hch : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) = (2 : ℝ) ^ k := by
                exact_mod_cast Nat.sum_range_choose k
              exact mul_le_mul_of_nonneg_left (hch ▸ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.le_succ k)) fun _ _ _ ↦ Nat.cast_nonneg _) (by positivity)
          _ = (8 : ℝ) ^ k * (q * v ^ k) := by
              rw [show (8 : ℝ) ^ k = (4 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
      have hprod_eq : μ.real (approxRect y m (fun _ ↦ ψ m / (m : ℝ))) *
            μ.real (approxRect y n (fun _ ↦ ψ n / (n : ℝ))) = a ^ k := by
        rw [← hAm, ← hAn, hvol_An m hm, hvol_An n hnN₀, ← hψ_pow_k hm1, ← hψ_pow_k hn1]
        dsimp only [a, u, v]; rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow, mul_pow]; ring
      rw [hprod_eq]; exact htoR.trans (hbin.trans_eq (by dsimp only [q, v]; rw [hψ_pow_k hn1]))
    have hdiag_le : (∑ m ∈ Finset.Icc (1 : ℕ) N,
          ∑ n ∈ Finset.Icc (1 : ℕ) N, cubeIntegral μ (fun x ↦ f m x * f n x)) ≤
        momentEN μ f N ^ 2 +
          2 * ∑ n ∈ Finset.Icc N₀ N, ∑ m ∈ Finset.Icc N₀ n,
            (8 : ℝ) ^ k * (((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η))) := by
      rw [Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hint_eq m n, hEN_sq]
      have hterm_all : ∀ m n,
          μ.real (A m ∩ A n) ≤ μ.real (A m) * μ.real (A n) + w m n + w n m := fun m n ↦ by
        by_cases hmN₀ : N₀ ≤ m
        · by_cases hnN₀ : N₀ ≤ n
          · rcases le_total m n with hmn | hnm
            · have h1 := hpair_le hmN₀ hmn
              have hw1 : w m n =
                  (8 : ℝ) ^ k * (((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η))) := by
                dsimp only [w]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmN₀, hmn⟩ h
              linarith [hw_nn n m]
            · have h1 := hpair_le hnN₀ hnm
              have hw2 : w n m =
                  (8 : ℝ) ^ k * (((Nat.gcd n m : ℝ) / (m : ℝ)) * (m : ℝ) ^ (-(1 - η))) := by
                dsimp only [w]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hnN₀, hnm⟩ h
              rw [Set.inter_comm, mul_comm (μ.real (A n))] at h1
              linarith [hw_nn m n]
          · simp [show A n = ∅ by simp [A, hnN₀]]; linarith [hw_nn m n, hw_nn n m]
        · simp [show A m = ∅ by simp [A, hmN₀]]; linarith [hw_nn m n, hw_nn n m]
      have hs1 : (∑ m ∈ Finset.Icc (1 : ℕ) N, ∑ n ∈ Finset.Icc (1 : ℕ) N, w m n) =
          ∑ n ∈ Finset.Icc N₀ N, ∑ m ∈ Finset.Icc N₀ n,
            (8 : ℝ) ^ k * (((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η))) := by
        rw [Finset.sum_comm]
        have hfilter : ∀ n ∈ Finset.Icc (1 : ℕ) N,
            (∑ m ∈ Finset.Icc (1 : ℕ) N, w m n) =
            if N₀ ≤ n then ∑ m ∈ Finset.Icc N₀ n,
              (8 : ℝ) ^ k * (((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η))) else 0 :=
          fun n hn ↦ by
            have hnN := (Finset.mem_Icc.mp hn).2
            dsimp only [w]; split_ifs with hn₀
            · rw [← Finset.sum_filter]; congr 1; ext m
              simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            · exact Finset.sum_eq_zero fun m _ ↦
                ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2) hn₀
        rw [Finset.sum_congr rfl hfilter, ← Finset.sum_filter]
        congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      calc ∑ m ∈ Finset.Icc (1 : ℕ) N, ∑ n ∈ Finset.Icc (1 : ℕ) N, μ.real (A m ∩ A n)
          ≤ ∑ m ∈ Finset.Icc (1 : ℕ) N, ∑ n ∈ Finset.Icc (1 : ℕ) N,
              (μ.real (A m) * μ.real (A n) + w m n + w n m) :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hterm_all m n
        _ = (∑ m ∈ Finset.Icc (1 : ℕ) N, ∑ n ∈ Finset.Icc (1 : ℕ) N, μ.real (A m) * μ.real (A n)) +
              2 * ∑ n ∈ Finset.Icc N₀ N, ∑ m ∈ Finset.Icc N₀ n,
                (8 : ℝ) ^ k * (((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η))) := by
            simp_rw [Finset.sum_add_distrib]
            rw [hs1, Finset.sum_comm (f := fun m n ↦ w n m), hs1]; ring
    have hgcd_double : 2 * (∑ n ∈ Finset.Icc N₀ N, ∑ m ∈ Finset.Icc N₀ n,
          (8 : ℝ) ^ k * (((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η)))) ≤
        2 * (8 : ℝ) ^ k * ((N : ℝ) ^ η / η) * (1 + Real.log (max N 1 : ℕ)) := by
      let dom := (Finset.Icc N₀ N).sigma (fun n ↦ Finset.Icc N₀ n)
      let cod := (Finset.Icc (1 : ℕ) N).sigma
        (fun g ↦ (Finset.Icc (1 : ℕ) (N / g)).sigma (fun b ↦ Finset.Icc (1 : ℕ) b))
      let φ : (Σ _ : ℕ, ℕ) → Σ _ : ℕ, Σ _ : ℕ, ℕ := fun p ↦
        ⟨Nat.gcd p.2 p.1, ⟨p.1 / Nat.gcd p.2 p.1, p.2 / Nat.gcd p.2 p.1⟩⟩
      let W : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ := fun q ↦
        ((q.1 : ℝ) / ((q.1 * q.2.1 : ℕ) : ℝ)) * ((q.1 * q.2.1 : ℕ) : ℝ) ^ (-(1 - η))
      have hmaps : Set.MapsTo φ dom cod := by
        rintro ⟨n, m⟩ hp
        simp only [dom, cod, φ, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        obtain ⟨⟨hn₀, hnN⟩, ⟨hm₀, hmn⟩⟩ := hp
        have hn1 : 1 ≤ n := by have := hN₀_ge; omega
        have hm1 : 1 ≤ m := by have := hN₀_ge; omega
        let g := Nat.gcd m n
        have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left n hm1
        have hgb : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
        have hga : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
        refine ⟨⟨hg1, (Nat.gcd_le_right m hn1).trans hnN⟩,
          ⟨⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgb; omega,
              (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm]; exact hgb.le.trans hnN)⟩,
            ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hga; omega,
              Nat.div_le_div_right hmn⟩⟩⟩
      have hinj : Set.InjOn φ dom := by
        rintro ⟨n₁, m₁⟩ _ ⟨n₂, m₂⟩ _ heq
        have hg_eq : Nat.gcd m₁ n₁ = Nat.gcd m₂ n₂ := congrArg Sigma.fst heq
        have h21 : n₁ / Nat.gcd m₁ n₁ = n₂ / Nat.gcd m₂ n₂ := congrArg (fun q ↦ q.2.1) heq
        have h22 : m₁ / Nat.gcd m₁ n₁ = m₂ / Nat.gcd m₂ n₂ := congrArg (fun q ↦ q.2.2) heq
        have hn_eq : n₁ = n₂ := by
          rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ n₁),
            ← Nat.mul_div_cancel' (Nat.gcd_dvd_right m₂ n₂), h21, hg_eq]
        have hm_eq : m₁ = m₂ := by
          rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ n₁),
            ← Nat.mul_div_cancel' (Nat.gcd_dvd_left m₂ n₂), h22, hg_eq]
        exact Sigma.ext hn_eq (heq_of_eq hm_eq)
      have hdom_le : (∑ n ∈ Finset.Icc N₀ N, ∑ m ∈ Finset.Icc N₀ n,
            ((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η))) ≤
          ∑ g ∈ Finset.Icc (1 : ℕ) N, ∑ b ∈ Finset.Icc (1 : ℕ) (N / g),
            (g : ℝ) ^ (-(1 - η)) * (b : ℝ) ^ (-(1 - η)) := by
        calc _ = ∑ p ∈ dom, ((Nat.gcd p.2 p.1 : ℝ) / (p.1 : ℝ)) * (p.1 : ℝ) ^ (-(1 - η)) := by
              dsimp only [dom]; exact Finset.sum_sigma' _ _ _
          _ = ∑ p ∈ dom, W (φ p) := Finset.sum_congr rfl fun ⟨n, m⟩ _ ↦ by
              dsimp only [W, φ]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
          _ = ∑ q ∈ dom.image φ, W q := (Finset.sum_image hinj).symm
          _ ≤ ∑ q ∈ cod, W q :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.image_subset_iff.mpr fun p hp ↦ hmaps hp)
                (fun _ _ _ ↦ by dsimp only [W]; positivity)
          _ = ∑ g ∈ Finset.Icc (1 : ℕ) N, ∑ b ∈ Finset.Icc (1 : ℕ) (N / g),
                ∑ _a ∈ Finset.Icc (1 : ℕ) b,
                  ((g : ℝ) / ((g * b : ℕ) : ℝ)) * ((g * b : ℕ) : ℝ) ^ (-(1 - η)) := by
              dsimp only [cod, W]; simp_rw [Finset.sum_sigma']
          _ = _ := by
              refine Finset.sum_congr rfl fun g hg ↦ Finset.sum_congr rfl fun b hb ↦ ?_
              have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hg).1
              have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel,
                Nat.cast_mul, Real.mul_rpow hgR.le hbR.le]; field_simp [hgR.ne', hbR.ne']
      have hgb_sum : (∑ g ∈ Finset.Icc (1 : ℕ) N, ∑ b ∈ Finset.Icc (1 : ℕ) (N / g),
            (g : ℝ) ^ (-(1 - η)) * (b : ℝ) ^ (-(1 - η))) ≤
          ((N : ℝ) ^ η / η) * (1 + Real.log (max N 1 : ℕ)) := by
        calc _ = ∑ g ∈ Finset.Icc (1 : ℕ) N,
                (g : ℝ) ^ (-(1 - η)) * ∑ b ∈ Finset.Icc (1 : ℕ) (N / g), (b : ℝ) ^ (-(1 - η)) :=
              Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ g ∈ Finset.Icc (1 : ℕ) N,
                (g : ℝ) ^ (-(1 - η)) * (((N / g : ℕ) : ℝ) ^ η / η) :=
              Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left
                (sum_rpow_neg_one_sub_le hη0 hη_lt1 (N / g))
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ ∑ g ∈ Finset.Icc (1 : ℕ) N, ((N : ℝ) ^ η / η) * (g : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun g hg ↦ ?_
              have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hg).1
              have hdiv_le : ((N / g : ℕ) : ℝ) ≤ (N : ℝ) / (g : ℝ) :=
                (le_div_iff₀ hgR).mpr (by exact_mod_cast Nat.div_mul_le_self N g)
              have hrpow_div : ((N / g : ℕ) : ℝ) ^ η ≤ (N : ℝ) ^ η * (g : ℝ) ^ (-η) :=
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le hη0.le).trans_eq
                  (by rw [Real.div_rpow (Nat.cast_nonneg _) hgR.le, div_eq_mul_inv,
                        Real.rpow_neg hgR.le])
              have hg_comb : (g : ℝ) ^ (-(1 - η)) * (g : ℝ) ^ (-η) = (g : ℝ)⁻¹ := by
                rw [← Real.rpow_add hgR, ← Real.rpow_neg_one]; congr 1; ring
              calc (g : ℝ) ^ (-(1 - η)) * (((N / g : ℕ) : ℝ) ^ η / η)
                  ≤ (g : ℝ) ^ (-(1 - η)) * ((N : ℝ) ^ η * (g : ℝ) ^ (-η) / η) := by gcongr
                _ = ((N : ℝ) ^ η / η) * ((g : ℝ) ^ (-(1 - η)) * (g : ℝ) ^ (-η)) := by ring
                _ = ((N : ℝ) ^ η / η) * (g : ℝ)⁻¹ := by rw [hg_comb]
          _ = ((N : ℝ) ^ η / η) * ∑ g ∈ Finset.Icc (1 : ℕ) N, (g : ℝ)⁻¹ := by rw [← Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_Icc_le N) (by positivity)
      calc 2 * (∑ n ∈ Finset.Icc N₀ N, ∑ m ∈ Finset.Icc N₀ n,
            (8 : ℝ) ^ k * (((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η))))
          = 2 * (8 : ℝ) ^ k * (∑ n ∈ Finset.Icc N₀ N, ∑ m ∈ Finset.Icc N₀ n,
              ((Nat.gcd m n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(1 - η))) := by
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ 2 * (8 : ℝ) ^ k * (((N : ℝ) ^ η / η) * (1 + Real.log (max N 1 : ℕ))) :=
            mul_le_mul_of_nonneg_left (hdom_le.trans hgb_sum) (by positivity)
        _ = _ := by ring
    linarith
  have hlim_meas : MeasurableSet (Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      hA_meas (n + 1)
  have hlimsup_one : μ (Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop) = 1 := by
    refine le_antisymm prob_le_one (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    let C : ℝ := 1 + (ε : ℝ)
    have hC_gt1 : 1 < C := by dsimp only [C]; linarith [NNReal.coe_pos.mpr hε]
    let δ : ℝ := C - 1; have hδ : 0 < δ := sub_pos.mpr hC_gt1
    let c_low : ℝ := (2 : ℝ) ^ k / (2 * η); have hc_low : 0 < c_low := by positivity
    let K_err : ℝ := 2 * (8 : ℝ) ^ k / η * (1 + 2 / η); have hK_err : 0 < K_err := by positivity
    let N₁ : ℕ := max (max (N₀ + 2) (Nat.ceil ((2 * (N₀ : ℝ) ^ η) ^ (1 / η)) + 2))
      (Nat.ceil ((K_err / (δ * c_low ^ 2)) ^ (2 / η)) + 2)
    let B₀ : ℝ := ∑ N ∈ Finset.range N₁, secondMomentMN μ f N
    have hMN_nn : ∀ N, 0 ≤ secondMomentMN μ f N := fun N ↦ by
      rw [secondMomentMN_eq_double_sum (unitCubeLebesgue_compl_Icc k) hf_memLp]
      refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ ?_
      rw [cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k)]
      exact integral_nonneg fun x ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun N _ ↦ hMN_nn N
    have hqia : ∀ N : ℕ, secondMomentMN μ f N ≤ C * momentEN μ f N ^ 2 + B₀ := by
      intro N
      by_cases hN_lt : N < N₁
      · have hle_B₀ := Finset.single_le_sum (fun m _ ↦ hMN_nn m) (Finset.mem_range.mpr hN_lt)
        have hEN_nn : 0 ≤ momentEN μ f N :=
          momentEN_nonneg μ (fun _ x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) N
        nlinarith [sq_nonneg (momentEN μ f N)]
      · push Not at hN_lt
        have hN₁_ge : N₀ + 2 ≤ N₁ := (le_max_left _ _).trans (le_max_left _ _)
        have hN_ge_N₀ : N₀ ≤ N := by omega
        have hn1 : 1 ≤ N := by omega
        have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn1
        have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
        have hEN_N : c_low * (N : ℝ) ^ η ≤ momentEN μ f N := by
          have h2N₀ : 2 * (N₀ : ℝ) ^ η ≤ (N : ℝ) ^ η := by
            have h1 : (2 * (N₀ : ℝ) ^ η) ^ (1 / η) ≤ (N : ℝ) :=
              (Nat.le_ceil _).trans (by
                exact_mod_cast (show Nat.ceil ((2 * (N₀ : ℝ) ^ η) ^ (1 / η)) ≤ N by
                  have := (le_max_right (N₀ + 2)
                    (Nat.ceil ((2 * (N₀ : ℝ) ^ η) ^ (1 / η)) + 2)).trans
                    (le_max_left _ (Nat.ceil ((K_err / (δ * c_low ^ 2)) ^ (2 / η)) + 2))
                  omega))
            have h2 := Real.rpow_le_rpow (by positivity) h1 hη0.le
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hη0.ne', Real.rpow_one] at h2
          have hN1_pow : (N : ℝ) ^ η ≤ (N + 1 : ℝ) ^ η :=
            Real.rpow_le_rpow (by positivity) (by linarith) hη0.le
          calc c_low * (N : ℝ) ^ η = (2 : ℝ) ^ k * (((N : ℝ) ^ η / 2) / η) := by dsimp [c_low]; ring
            _ ≤ (2 : ℝ) ^ k * (((N + 1 : ℝ) ^ η - (N₀ : ℝ) ^ η) / η) := by gcongr; linarith
            _ ≤ momentEN μ f N := hEN_ge N hN_ge_N₀
        have hlog_le : Real.log (N : ℝ) ≤ (2 / η) * (N : ℝ) ^ (η / 2) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (η / 2))
          rw [Real.log_rpow hN_pos] at h1
          calc Real.log (N : ℝ) = (2 / η) * ((η / 2) * Real.log (N : ℝ)) := by field_simp [hη0.ne']
            _ ≤ (2 / η) * (N : ℝ) ^ (η / 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hN_half_ge : 1 ≤ (N : ℝ) ^ (η / 2) := Real.one_le_rpow hNR (by positivity)
        have herr_le : 2 * (8 : ℝ) ^ k * ((N : ℝ) ^ η / η) * (1 + Real.log (max N 1 : ℕ)) ≤
            K_err * (N : ℝ) ^ (3 * η / 2) := by
          rw [max_eq_left hn1]
          have hrpow_prod : (N : ℝ) ^ η * (N : ℝ) ^ (η / 2) = (N : ℝ) ^ (3 * η / 2) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
          calc 2 * (8 : ℝ) ^ k * ((N : ℝ) ^ η / η) * (1 + Real.log (N : ℝ))
              ≤ 2 * (8 : ℝ) ^ k * ((N : ℝ) ^ η / η) *
                  (1 * (N : ℝ) ^ (η / 2) + (2 / η) * (N : ℝ) ^ (η / 2)) := by gcongr; linarith
            _ = K_err * ((N : ℝ) ^ η * (N : ℝ) ^ (η / 2)) := by dsimp [K_err]; ring
            _ = _ := by rw [hrpow_prod]
        have hK_N : K_err * (N : ℝ) ^ (3 * η / 2) ≤ δ * (c_low * (N : ℝ) ^ η) ^ 2 := by
          have h1 : (K_err / (δ * c_low ^ 2)) ^ (2 / η) ≤ (N : ℝ) :=
            (Nat.le_ceil _).trans (by
              exact_mod_cast (show Nat.ceil ((K_err / (δ * c_low ^ 2)) ^ (2 / η)) ≤ N by
                have := le_max_right
                  (max (N₀ + 2) (Nat.ceil ((2 * (N₀ : ℝ) ^ η) ^ (1 / η)) + 2))
                  (Nat.ceil ((K_err / (δ * c_low ^ 2)) ^ (2 / η)) + 2)
                omega))
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ η / 2)
          rw [← Real.rpow_mul (by positivity),
            show (2 / η) * (η / 2) = 1 by field_simp [hη0.ne'], Real.rpow_one,
            div_le_iff₀ (by positivity)] at h2
          have hrpow2 : (N : ℝ) ^ (3 * η / 2) * (N : ℝ) ^ (η / 2) = ((N : ℝ) ^ η) ^ 2 := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ η), ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le (3 * η / 2))
          calc K_err * (N : ℝ) ^ (3 * η / 2)
              ≤ (N : ℝ) ^ (η / 2) * (δ * c_low ^ 2) * (N : ℝ) ^ (3 * η / 2) := h3
            _ = δ * c_low ^ 2 * ((N : ℝ) ^ (3 * η / 2) * (N : ℝ) ^ (η / 2)) := by ring
            _ = δ * (c_low * (N : ℝ) ^ η) ^ 2 := by rw [hrpow2]; ring
        have hEN_sq_le : (c_low * (N : ℝ) ^ η) ^ 2 ≤ momentEN μ f N ^ 2 :=
          pow_le_pow_left₀ (by positivity) hEN_N 2
        calc secondMomentMN μ f N
            ≤ momentEN μ f N ^ 2 +
                2 * (8 : ℝ) ^ k * ((N : ℝ) ^ η / η) * (1 + Real.log (max N 1 : ℕ)) := hMN_bound N
          _ ≤ momentEN μ f N ^ 2 + K_err * (N : ℝ) ^ (3 * η / 2) := by linarith
          _ ≤ momentEN μ f N ^ 2 + δ * (c_low * (N : ℝ) ^ η) ^ 2 := by linarith
          _ ≤ momentEN μ f N ^ 2 + δ * momentEN μ f N ^ 2 := by gcongr
          _ = C * momentEN μ f N ^ 2 := by dsimp [δ]; ring
          _ ≤ C * momentEN μ f N ^ 2 + B₀ := le_add_of_nonneg_right hB₀_nn
    have hlim_ge := le_measure_limsup_of_ETP_VTP μ (unitCubeLebesgue_compl_Icc k) A hA_meas f
      (fun n x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) hf_memLp hf_memLp
      (fun _ _ _ _ hxA ↦ Set.indicator_of_notMem hxA 1) hdiv_f
      (satisfiesETP_unitCubeLebesgue f)
      (satisfiesVTP_unitCubeLebesgue f) hC_gt1.le hqia
    have hC_pos : (0 : ℝ) < C := by linarith
    have hreal : (1 : ℝ) ≤ C⁻¹ + (ε : ℝ) := by
      rw [inv_eq_one_div, div_add' _ _ _ hC_pos.ne', le_div_iff₀ hC_pos]
      dsimp only [C]; nlinarith [NNReal.coe_nonneg ε]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (1 / C + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by simpa [one_div] using hreal)
      _ = ENNReal.ofReal (1 / C) + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg ε)
      _ ≤ μ (Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop) + ε := by
          rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add_left hlim_ge _
  have hcompl_null :
      μ (unitHalfOpenCube k ∩ Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop)ᶜ = 0 := by
    rw [Set.compl_inter, measure_union_null_iff]
    exact ⟨(prob_compl_eq_zero_iff (measurableSet_unitHalfOpenCube k)).mpr
        (unitCubeLebesgue_unitHalfOpenCube k),
      (prob_compl_eq_zero_iff hlim_meas).mpr hlimsup_one⟩
  exact le_antisymm prob_le_one
    (((prob_compl_eq_zero_iff ((measurableSet_unitHalfOpenCube k).inter hlim_meas)).mp
      hcompl_null).symm.trans_le (measure_mono hlimsup_sub))

end Papers.arxiv_2412_12070
