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
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.AppendixBridge
public import Papers.arxiv_2412_12070.RationalCounting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Sharp Counting Examples, Near-Optimal Counting, and Intrinsic Approximation (§1.6–1.7, §5.5–5.6)

This module completes the formalization of Sections 1.5–1.6 and 5.5–5.6 of Chow–Yu,
*Simultaneous and multiplicative Diophantine approximation on missing-digit fractals*
(`arXiv:2412.12070`), building on `RationalCounting.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Example 1.19**: `example_sharp_counting_lower`,
   `example_sharp_counting_exists_small_dimH`, and `example_sharp_counting_heuristic_le`, showing
   the sharpness of the Fourier / Hausdorff dimension threshold for counting rational points on
   missing-digit fractals containing $[0, 1]^{k-1} \times \{0\}$.
2. **Theorem 1.20 (§5.5)**:
   `exists_missingDigitFractal_near_optimal_counting`, constructing missing-digit fractals
   containing $[0, 1]^{k-1} \times \{0\}$ with Hausdorff dimension $> k - \eta$ and
   $\#\mathcal{N}_{\mathcal{K}}(Q, 0) \ll Q^{k + \eta}$.
3. **Theorem 1.22 (§5.6)**: `intrinsic_approx_measure_zero`, proving
   that under the weak Fourier $\ell^1$ dimension assumption there exists $\varepsilon > 0$ such
   that $\mu(W_k^{\mathcal{K}}(\tau)) = 0$ for every $\tau > 1/k - \varepsilon$.

4. **Euclidean $\ell^2$-metric Theorem 1.17 and Corollary 1.18**: `rationalNearSetEuclid`,
   `rationalNearCountEuclid`, `rationalNearSetEuclid_zero_eq`,
   `rational_counting_missingDigit_euclid`, and `counting_rational_points_on_fractal_euclid`.

## Main declarations

- `Papers.arxiv_2412_12070.example_sharp_counting_lower`,
  `Papers.arxiv_2412_12070.example_sharp_counting_exists_small_dimH`,
  `Papers.arxiv_2412_12070.example_sharp_counting_heuristic_le`.
- `Papers.arxiv_2412_12070.exists_missingDigitFractal_near_optimal_counting`.
- `Papers.arxiv_2412_12070.intrinsic_approx_measure_zero`.
- `Papers.arxiv_2412_12070.rationalNearSetEuclid`,
  `Papers.arxiv_2412_12070.rationalNearCountEuclid`,
  `Papers.arxiv_2412_12070.rationalNearSetEuclid_zero_eq`,
  `Papers.arxiv_2412_12070.rational_counting_missingDigit_euclid`,
  `Papers.arxiv_2412_12070.counting_rational_points_on_fractal_euclid`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070v2`), lines 736–880 (§1.6–1.7) and
lines 1871–1990 (§5.4–5.6):
- Theorem 1.17 & Corollary 1.18 (Euclidean $\ell^2$ metric):
  `rational_counting_missingDigit_euclid`, `counting_rational_points_on_fractal_euclid`.
- Example 1.19: `example_sharp_counting_lower`,
  `example_sharp_counting_exists_small_dimH`, `example_sharp_counting_heuristic_le`.
- Theorem 1.20: `exists_missingDigitFractal_near_optimal_counting`.
- Theorem 1.22: `intrinsic_approx_measure_zero`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Example 1.19 -/

private lemma slice_subset_missingDigitFractal {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)}
    (hD : ∀ d : Fin k → Fin b, (d ⟨k - 1, by omega⟩ : ℕ) = 0 → d ∈ D)
    {x : Fin k → ℝ} (hx_cube : ∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1)
    (hx_last : x ⟨k - 1, by omega⟩ = 0) :
    x ∈ missingDigitFractal D := by
  let _ : NeZero b := ⟨by omega⟩
  have hsurj : ∀ j : Fin k, ∃ a : ℕ → Fin b, Real.ofDigits a = x j := fun j ↦ by
    obtain ⟨a, -, ha⟩ := Real.ofDigits_SurjOn (b := b) (by omega) (hx_cube j)
    exact ⟨a, ha⟩
  choose a ha using hsurj
  let ω : ℕ → Fin k → Fin b := fun m j ↦
    if j = ⟨k - 1, by omega⟩ then (0 : Fin b) else a j m
  refine mem_missingDigitFractal.mpr ⟨ω, fun m ↦ hD (ω m) (by simp [ω]), ?_⟩
  ext j
  by_cases hj : j = ⟨k - 1, by omega⟩
  · subst hj
    simp [missingDigitEval_apply, ω, hx_last]
  · rw [missingDigitEval_apply_eq_ofDigits]
    simp only [ω, hj, ↓reduceIte, ha j]

/-- **Example 1.19 (lower bound)**: if
$\mathcal{D} \supseteq \{0,\dots,b-1\}^{k-1} \times \{0\}$, then
$[0, 1]^{k-1} \times \{0\} \subseteq \mathcal{K}_{b,\mathcal{D}}$ and
$\#\mathcal{N}_{\mathcal{K}}(Q, 0) \gg Q^k$ for all $Q \ge 2$. -/
theorem example_sharp_counting_lower {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)}
    (hD : ∀ d : Fin k → Fin b, (d ⟨k - 1, by omega⟩ : ℕ) = 0 → d ∈ D) :
    (∀ x : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1) →
      x ⟨k - 1, by omega⟩ = 0 → x ∈ missingDigitFractal D) ∧
    ∃ c > (0 : ℝ), ∀ Q : ℝ, 2 ≤ Q →
      c * Q ^ k ≤ (rationalNearCount (missingDigitFractal D) Q 0 : ℝ) := by
  refine ⟨fun x hx hx0 ↦ slice_subset_missingDigitFractal hk hb hD hx hx0, ?_⟩
  have hD_ne : D.Nonempty := ⟨fun _ ↦ ⟨0, by omega⟩, hD _ rfl⟩
  have hK_ne : (missingDigitFractal D).Nonempty := missingDigitFractal_nonempty hD_ne
  have hK_sub : missingDigitFractal D ⊆ Set.Icc (0 : Fin k → ℝ) 1 :=
    missingDigitFractal_subset_Icc D
  refine ⟨(1 / 4 : ℝ) ^ k, by positivity, fun Q hQ ↦ ?_⟩
  have hQ1 : 1 ≤ Q := by linarith
  have hQ_pos : 0 < Q := by linarith
  let N : ℕ := ⌊Q / 2⌋₊
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (by linarith)
  have hN_ge : Q / 4 ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Q / 2)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have h2N_le : (2 * N : ℝ) ≤ Q := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ Q / 2)
    linarith
  let box : Finset ((Fin k → ℤ) × ℕ) :=
    (Fintype.piFinset fun j : Fin k ↦
      if j = ⟨k - 1, by omega⟩ then ({0} : Finset ℤ) else Finset.Ico (0 : ℤ) (N : ℤ)) ×ˢ
    Finset.Ico N (2 * N)
  have hsub : (box : Set ((Fin k → ℤ) × ℕ)) ⊆ rationalNearSet (missingDigitFractal D) Q 0 := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ico] at hp
    rw [rationalNearSet_zero_iff (isClosed_missingDigitFractal D) hK_ne hQ_pos]
    refine ⟨by omega, ?_, ?_⟩
    · have : (p.2 : ℝ) ≤ (2 * N : ℝ) := by exact_mod_cast hp.2.2.le
      exact this.trans h2N_le
    · refine slice_subset_missingDigitFractal hk hb hD (fun j ↦ ?_) ?_
      · have hpj := hp.1 j
        have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast (by omega : 0 < p.2)
        split_ifs at hpj with hj
        · rw [Finset.mem_singleton] at hpj; simp [hpj]
        · rw [Finset.mem_Ico] at hpj
          refine ⟨div_nonneg (by exact_mod_cast hpj.1) hp2_pos.le, (div_le_one hp2_pos).mpr ?_⟩
          have h1 : (p.1 j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpj.2.le
          have h2 : (N : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2.1
          exact h1.trans h2
      · have hp_last := hp.1 ⟨k - 1, by omega⟩
        simp only [↓reduceIte, Finset.mem_singleton] at hp_last
        simp [hp_last]
  have hcard_box : box.card = N ^ k := by
    dsimp only [box]
    rw [Finset.card_product, Fintype.card_piFinset, Nat.card_Ico, show 2 * N - N = N by omega]
    have hprod : (∏ j : Fin k,
        (if j = ⟨k - 1, by omega⟩ then ({0} : Finset ℤ) else Finset.Ico (0 : ℤ) (N : ℤ)).card) =
        N ^ (k - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k - 1, by omega⟩)]
      simp only [↓reduceIte, Finset.card_singleton, one_mul]
      have hcongr : ∀ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k),
          (if j = ⟨k - 1, by omega⟩ then ({0} : Finset ℤ) else Finset.Ico (0 : ℤ) (N : ℤ)).card =
            N := fun j hj ↦ by
        have hne := (Finset.mem_erase.mp hj).1
        simp only [hne, ↓reduceIte, Int.card_Ico, sub_zero, Int.toNat_natCast]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hprod, ← pow_succ, show k - 1 + 1 = k by omega]
  have hnc : box.card ≤ rationalNearCount (missingDigitFractal D) Q 0 := by
    rw [rationalNearCount_def, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (finite_rationalNearSet hK_ne hK_sub hQ1 le_rfl)
  calc (1 / 4 : ℝ) ^ k * Q ^ k = (Q / 4) ^ k := by rw [div_eq_mul_inv, mul_comm, mul_pow]; ring
    _ ≤ (N : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hN_ge k
    _ = (box.card : ℝ) := by exact_mod_cast hcard_box.symm
    _ ≤ (rationalNearCount (missingDigitFractal D) Q 0 : ℝ) := by exact_mod_cast hnc

/-- **Example 1.19 (existence with small Hausdorff dimension)**:
for every $k \ge 1$, there exist $b \ge 2$ and $\mathcal{D} \supseteq \{0,\dots,b-1\}^{k-1} \times
\{0\}$ with $\dim_{\mathrm{H}}(\mathcal{K}_{b,\mathcal{D}}) < k - \frac{k}{k+1}$ and
$\#\mathcal{N}_{\mathcal{K}}(Q, 0) \gg Q^k$. -/
theorem example_sharp_counting_exists_small_dimH {k : ℕ} (hk : 1 ≤ k) :
    ∃ b : ℕ, 2 ≤ b ∧ ∃ D : Finset (Fin k → Fin b),
      (∀ d : Fin k → Fin b, (d ⟨k - 1, by omega⟩ : ℕ) = 0 → d ∈ D) ∧
      (dimH (missingDigitFractal D)).toReal < (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) ∧
      ∃ c > (0 : ℝ), ∀ Q : ℝ, 2 ≤ Q →
        c * Q ^ k ≤ (rationalNearCount (missingDigitFractal D) Q 0 : ℝ) := by
  let D : Finset (Fin k → Fin 2) := Finset.univ.filter fun d ↦ (d ⟨k - 1, by omega⟩ : ℕ) = 0
  have hD_contains : ∀ d : Fin k → Fin 2, (d ⟨k - 1, by omega⟩ : ℕ) = 0 → d ∈ D := fun d hd ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩
  have hD_ne : D.Nonempty := ⟨fun _ ↦ 0, hD_contains _ rfl⟩
  have hD_card : D.card = 2 ^ (k - 1) := by
    let last : Fin k := ⟨k - 1, by omega⟩
    have hD_eq : D = Fintype.piFinset fun j : Fin k ↦
        if j = last then ({0} : Finset (Fin 2)) else Finset.univ := by
      ext d
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, last]
      refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
      · split_ifs with hj
        · subst hj; exact Finset.mem_singleton.mpr (Fin.ext h)
        · exact Finset.mem_univ _
      · have h0 := h ⟨k - 1, by omega⟩
        simp only [↓reduceIte, Finset.mem_singleton] at h0
        simp [h0]
    rw [hD_eq, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    simp only [↓reduceIte, Finset.card_singleton, one_mul]
    have hcongr : ∀ j ∈ Finset.univ.erase last,
        (if j = last then ({0} : Finset (Fin 2)) else Finset.univ).card = 2 := fun j hj ↦ by
      have hne := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hdim_eq : (dimH (missingDigitFractal D)).toReal = (k : ℝ) - 1 := by
    rw [dimH_missingDigitFractal (by omega) hD_ne,
      ENNReal.toReal_ofReal (missingDigitDim_nonneg (by omega) hD_ne),
      missingDigitDim_def, hD_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [mul_div_cancel_right₀ _ hlog2, Nat.cast_sub hk, Nat.cast_one]
  have hdim_lt : (dimH (missingDigitFractal D)).toReal < (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) := by
    rw [hdim_eq]
    have hfrac : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  exact ⟨2, le_rfl, D, hD_contains, hdim_lt, (example_sharp_counting_lower hk le_rfl hD_contains).2⟩

/-- **Example 1.19 (heuristic comparison lines 810–813)**:
when $\kappa_2 < k - \frac{k}{k+1}$ and $0 < \delta \le Q^{-1/k}$ ($Q \ge 1$), the heuristic
quantity $\delta^{k - \kappa_2} Q^{\kappa_2 + 1}$ is bounded by $Q^{(k+1)\kappa_2 / k}$ with
strict exponent drop $(k+1)\kappa_2 / k < k$. -/
theorem example_sharp_counting_heuristic_le {k : ℕ} (hk : 1 ≤ k) {κ₂ Q δ : ℝ}
    (hκ₂_lt : κ₂ < (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1)) (hQ : 1 ≤ Q) (hδ0 : 0 < δ)
    (hδ_le : δ ≤ Q ^ (-1 / (k : ℝ))) :
    δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1) ≤ Q ^ (((k : ℝ) + 1) * κ₂ / (k : ℝ)) ∧
    ((k : ℝ) + 1) * κ₂ / (k : ℝ) < (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  have hκ₂_le_k : κ₂ ≤ (k : ℝ) := by
    have : 0 < (k : ℝ) / ((k : ℝ) + 1) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · calc δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)
        ≤ (Q ^ (-1 / (k : ℝ))) ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1) := by
          gcongr
      _ = Q ^ (((k : ℝ) + 1) * κ₂ / (k : ℝ)) := by
          rw [← Real.rpow_mul hQ_pos.le, ← Real.rpow_add hQ_pos]
          congr 1; field_simp [hk_pos.ne']; ring
  · rw [div_lt_iff₀ hk_pos]
    have hmul : ((k : ℝ) + 1) * κ₂ < ((k : ℝ) + 1) * ((k : ℝ) - (k : ℝ) / ((k : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hκ₂_lt (by positivity)
    have hrhs : ((k : ℝ) + 1) * ((k : ℝ) - (k : ℝ) / ((k : ℝ) + 1)) = (k : ℝ) * (k : ℝ) := by
      field_simp; ring
    linarith

/-! ### Theorem 1.20 (§5.5) -/

private lemma tendsto_log_two_log_div_log :
    Filter.Tendsto (fun b : ℕ ↦ Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ))
      atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log (2 * x) / x) atTop (𝓝 0) := by
    have hcomp := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (Filter.tendsto_id.const_mul_atTop zero_lt_two)
    have h2 : Filter.Tendsto (fun x : ℝ ↦ 2 * (Real.log (2 * x) / (2 * x))) atTop (𝓝 0) := by
      simpa using hcomp.const_mul (2 : ℝ)
    refine h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    field_simp [hx.ne']
  have hlog : Filter.Tendsto (fun b : ℕ ↦ Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h1.comp hlog

/-- **Theorem 1.20 (§5.5)**: for every $k \ge 1$ and $\eta > 0$, there exist
a base $b \ge 2$ and digit alphabet $\mathcal{D} \subseteq \{0,\dots,b-1\}^k$ such that
$[0, 1]^{k-1} \times \{0\} \subseteq \mathcal{K}_{b,\mathcal{D}}$,
$\dim_{\mathrm{H}}(\mathcal{K}_{b,\mathcal{D}}) > k - \eta$, and
$\#\mathcal{N}_{\mathcal{K}}(Q, 0) \ll Q^{k + \eta}$ for all $Q \ge 1$. -/
theorem exists_missingDigitFractal_near_optimal_counting {k : ℕ} (hk : 1 ≤ k) {η : ℝ}
    (hη : 0 < η) :
    ∃ b : ℕ, 2 ≤ b ∧ ∃ D : Finset (Fin k → Fin b),
      (∀ x : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1) →
        x ⟨k - 1, by omega⟩ = 0 → x ∈ missingDigitFractal D) ∧
      (k : ℝ) - η < (dimH (missingDigitFractal D)).toReal ∧
      ∃ C > (0 : ℝ), ∀ Q : ℝ, 1 ≤ Q →
        (rationalNearCount (missingDigitFractal D) Q 0 : ℝ) ≤ C * Q ^ ((k : ℝ) + η) := by
  let η' : ℝ := min η (1 / 200)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le : η' ≤ η := min_le_left _ _
  have hη'_small : η' ≤ 1 / 200 := min_le_right _ _
  let ε : ℝ := η' ^ 3
  have hε_pos : 0 < ε := pow_pos hη'_pos 3
  have htend_l1 : Filter.Tendsto
      (fun b : ℕ ↦ (k : ℝ) * Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_log_two_log_div_log.const_mul (k : ℝ)
    simpa [mul_div_assoc] using h
  obtain ⟨B₁, hB₁⟩ := ((tendsto_order.mp htend_l1).2 ε hε_pos).exists_forall_of_atTop
  have hβ_pos : 0 < 1 - η' := by linarith
  have hdiff_tend : Filter.Tendsto
      (fun b : ℕ ↦ (b : ℝ) ^ (1 - η' / 2) - (b : ℝ) ^ (1 - η')) atTop atTop := by
    have hfac : ∀ᶠ b : ℕ in atTop,
        (b : ℝ) ^ (1 - η' / 2) - (b : ℝ) ^ (1 - η') =
          (b : ℝ) ^ (1 - η') * ((b : ℝ) ^ (η' / 2) - 1) := by
      refine (eventually_ge_atTop 1).mono fun b hb ↦ ?_
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      rw [mul_sub, mul_one, ← Real.rpow_add hb_pos]
      congr 2; ring
    refine Filter.Tendsto.congr' (hfac.mono fun _ h ↦ h.symm) ?_
    exact Filter.Tendsto.atTop_mul_atTop₀
      ((tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop)
      (tendsto_atTop_add_const_right _ (-1)
        ((tendsto_rpow_atTop (half_pos hη'_pos)).comp tendsto_natCast_atTop_atTop))
  obtain ⟨B₂, hB₂⟩ := (hdiff_tend.eventually (eventually_ge_atTop (2 : ℝ))).exists_forall_of_atTop
  have hlo_tend : Filter.Tendsto (fun b : ℕ ↦ (b : ℝ) ^ (1 - η')) atTop atTop :=
    (tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨B₃, hB₃⟩ := (hlo_tend.eventually (eventually_ge_atTop (2 : ℝ))).exists_forall_of_atTop
  let b : ℕ := max 4 (max B₁ (max B₂ B₃))
  have hb4 : 4 ≤ b := le_max_left _ _
  have hb2 : 2 ≤ b := by omega
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hb_l1 : (k : ℝ) * Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ) < ε :=
    hB₁ b ((le_max_left _ _).trans (le_max_right _ _))
  have hb_diff : 2 ≤ (b : ℝ) ^ (1 - η' / 2) - (b : ℝ) ^ (1 - η') :=
    hB₂ b (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hb_lo : 2 ≤ (b : ℝ) ^ (1 - η') :=
    hB₃ b (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  let a : ℕ := ⌊(b : ℝ) ^ (1 - η')⌋₊ + 1
  have ha_ge1 : 1 ≤ a := by omega
  have ha_gt : (b : ℝ) ^ (1 - η') < (a : ℝ) := by
    dsimp only [a]; push_cast; exact Nat.lt_floor_add_one _
  have ha_lt_upper : (a : ℝ) < (b : ℝ) ^ (1 - η' / 2) := by
    have hfl : (⌊(b : ℝ) ^ (1 - η')⌋₊ : ℝ) ≤ (b : ℝ) ^ (1 - η') := Nat.floor_le (by positivity)
    dsimp only [a]; push_cast; linarith
  have ha_lt_b : a < b := by
    have hupper_lt : (b : ℝ) ^ (1 - η' / 2) < (b : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (b : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hb1 (by linarith)
    exact_mod_cast ha_lt_upper.trans hupper_lt
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_ge1
  let last : Fin k := ⟨k - 1, by omega⟩
  let D : Finset (Fin k → Fin b) := Finset.univ.filter fun d ↦ (d last : ℕ) < a
  have hD_contains : ∀ d : Fin k → Fin b, (d last : ℕ) = 0 → d ∈ D := fun d hd ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, by omega⟩
  have hD_ne : D.Nonempty := ⟨fun _ ↦ ⟨0, by omega⟩, hD_contains _ rfl⟩
  have hD_box : D = Finset.univ.filter fun d : Fin k → Fin b ↦
      ∀ r : Fin k, (0 : ℝ) ≤ ((d r : ℕ) : ℝ) ∧
        ((d r : ℕ) : ℝ) ≤ (if r = last then ((a - 1 : ℕ) : ℝ) else ((b - 1 : ℕ) : ℝ)) := by
    ext d
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h r ↦ ⟨Nat.cast_nonneg _, ?_⟩, fun h ↦ ?_⟩
    · split_ifs with hr
      · subst hr; exact_mod_cast (by omega : (d last : ℕ) ≤ a - 1)
      · exact_mod_cast (by omega : (d r : ℕ) ≤ b - 1)
    · have hlast := (h last).2
      simp only [↓reduceIte] at hlast
      have hnat : (d last : ℕ) ≤ a - 1 := by exact_mod_cast hlast
      omega
  have hD_card : D.card = b ^ (k - 1) * a := by
    have hD_pi : D = Fintype.piFinset fun r : Fin k ↦
        if r = last then Finset.univ.filter fun c : Fin b ↦ (c : ℕ) < a else Finset.univ := by
      ext d
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
      · split_ifs with hr
        · subst hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · exact Finset.mem_univ _
      · have hlast := h last
        simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hlast
        exact hlast
    rw [hD_pi, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    simp only [↓reduceIte]
    have hcard_a : (Finset.univ.filter fun c : Fin b ↦ (c : ℕ) < a).card = a := by
      let emb : Fin a ↪ Fin b := ⟨fun i ↦ ⟨i.1, lt_trans i.2 ha_lt_b⟩,
        fun i₁ i₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have heq : Finset.univ.filter (fun c : Fin b ↦ (c : ℕ) < a) = Finset.univ.map emb := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun hc ↦ ⟨⟨c.1, hc⟩, rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.2⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcongr : ∀ r ∈ Finset.univ.erase last,
        (if r = last then Finset.univ.filter fun c : Fin b ↦ (c : ℕ) < a else Finset.univ).card =
          b := fun r hr ↦ by
      have hne := (Finset.mem_erase.mp hr).1
      simp [hne]
    rw [hcard_a, Finset.prod_congr rfl hcongr, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, mul_comm]
  let K := missingDigitFractal D
  let μ := cantorLebesgueMeasure D
  let κ := fourierL1Dim μ
  let κ₂ := (dimH K).toReal
  have hκ₂_eq : κ₂ = (k : ℝ) - 1 + Real.log (a : ℝ) / Real.log (b : ℝ) := by
    rw [show κ₂ = missingDigitDim b D from by
        dsimp only [κ₂, K]
        rw [dimH_missingDigitFractal hb2 hD_ne,
          ENNReal.toReal_ofReal (missingDigitDim_nonneg hb2 hD_ne)],
      missingDigitDim_def, hD_card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (pow_pos hb_pos _).ne' ha_pos.ne', Real.log_pow, add_div,
      mul_div_cancel_right₀ _ hlogb_pos.ne', Nat.cast_sub hk, Nat.cast_one]
  have hlog_a_gt : (1 - η') * Real.log (b : ℝ) < Real.log (a : ℝ) := by
    have h1 := Real.log_lt_log (by positivity) ha_gt
    rwa [Real.log_rpow hb_pos] at h1
  have hlog_a_lt : Real.log (a : ℝ) < (1 - η' / 2) * Real.log (b : ℝ) := by
    have h1 := Real.log_lt_log ha_pos ha_lt_upper
    rwa [Real.log_rpow hb_pos] at h1
  have hk_sub_κ₂_gt : η' / 2 < (k : ℝ) - κ₂ := by
    have hdiv : Real.log (a : ℝ) / Real.log (b : ℝ) < 1 - η' / 2 :=
      (div_lt_iff₀ hlogb_pos).mpr hlog_a_lt
    linarith [hκ₂_eq]
  have hk_sub_κ₂_lt : (k : ℝ) - κ₂ < η' := by
    have hdiv : 1 - η' < Real.log (a : ℝ) / Real.log (b : ℝ) :=
      (lt_div_iff₀ hlogb_pos).mpr hlog_a_gt
    linarith [hκ₂_eq]
  have hκ₂_gt : (k : ℝ) - η < κ₂ := by linarith
  have hbox_l1 : κ₂ - ε < κ := by
    have hbox := fourierL1Dim_cantorLebesgueMeasure_box_ge_dimH hb4 (fun _ ↦ 0)
      (fun r ↦ if r = last then ((a - 1 : ℕ) : ℝ) else ((b - 1 : ℕ) : ℝ)) hD_ne hD_box
    change κ₂ - (k : ℝ) * Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ) ≤ κ at hbox
    linarith
  obtain ⟨C_up, hC_up, hup⟩ := rationalNearCount_upper_general hk hb2 hD_ne hε_pos
  have hK_ne : K.Nonempty := missingDigitFractal_nonempty hD_ne
  have hK_sub : K ⊆ Set.Icc (0 : Fin k → ℝ) 1 := missingDigitFractal_subset_Icc D
  let C_eff : ℝ := C_up * ((1 / 2 : ℝ) ^ ((k : ℝ) - κ₂) + (1 / 2 : ℝ) ^ (κ - κ₂ - ε))
  refine ⟨b, hb2, D, fun x hx hx0 ↦ slice_subset_missingDigitFractal hk hb2 hD_contains hx hx0,
    hκ₂_gt, C_eff, by positivity, fun Q hQ ↦ ?_⟩
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  let δ : ℝ := (1 / 2 : ℝ) * Q ^ (-2 / η')
  have hδ0 : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have hneg : -2 / η' ≤ 0 := by rw [neg_div]; exact neg_nonpos.mpr (by positivity)
    have hpow : Q ^ (-2 / η') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ hneg
    dsimp only [δ]; linarith
  have hmono : (rationalNearCount K Q 0 : ℝ) ≤ (rationalNearCount K Q δ : ℝ) := by
    exact_mod_cast rationalNearCount_mono_delta hK_ne hK_sub hQ hδ0.le hδ0.le
  have hup_bd := hup Q hQ δ hδ0 hδ_le1
  have hexp1 : (-2 / η') * ((k : ℝ) - κ₂) + (κ₂ + 1) ≤ (k : ℝ) + η := by
    have hneg : -2 / η' < 0 := by rw [neg_div]; exact neg_neg_of_pos (div_pos two_pos hη'_pos)
    have h1 : (-2 / η') * ((k : ℝ) - κ₂) < -1 := by
      have hmul := mul_lt_mul_of_neg_left hk_sub_κ₂_gt hneg
      have hsimp : (-2 / η') * (η' / 2) = -1 := by field_simp [hη'_pos.ne']
      linarith
    linarith
  have hexp2 : (-2 / η') * (κ - κ₂ - ε) + (κ₂ + (k : ℝ) - κ + 2 * ε) ≤ (k : ℝ) + η := by
    have hgap : κ₂ - κ + ε < 2 * ε := by linarith
    have h1 : (-2 / η') * (κ - κ₂ - ε) < 4 * η' ^ 2 := by
      have hrew : (-2 / η') * (κ - κ₂ - ε) = (2 / η') * (κ₂ - κ + ε) := by ring
      rw [hrew]
      calc (2 / η') * (κ₂ - κ + ε) < (2 / η') * (2 * ε) :=
            mul_lt_mul_of_pos_left hgap (by positivity)
        _ = 4 * η' ^ 2 := by dsimp only [ε]; field_simp [hη'_pos.ne']; ring
    have h2 : κ₂ + (k : ℝ) - κ + 2 * ε < (k : ℝ) + 3 * η' ^ 3 := by
      dsimp only [ε]; linarith
    have h3 : 4 * η' ^ 2 + 3 * η' ^ 3 ≤ η' := by nlinarith [sq_nonneg η']
    linarith
  have hterm1_le : δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1) ≤
      (1 / 2 : ℝ) ^ ((k : ℝ) - κ₂) * Q ^ ((k : ℝ) + η) := by
    dsimp only [δ]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ_pos.le, mul_assoc,
      ← Real.rpow_add hQ_pos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hexp1) (by positivity)
  have hterm2_le : δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε) ≤
      (1 / 2 : ℝ) ^ (κ - κ₂ - ε) * Q ^ ((k : ℝ) + η) := by
    dsimp only [δ]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ_pos.le, mul_assoc,
      ← Real.rpow_add hQ_pos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hexp2) (by positivity)
  calc (rationalNearCount K Q 0 : ℝ) ≤ (rationalNearCount K Q δ : ℝ) := hmono
    _ ≤ C_up * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1) +
          δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := hup_bd
    _ ≤ C_up * ((1 / 2 : ℝ) ^ ((k : ℝ) - κ₂) * Q ^ ((k : ℝ) + η) +
          (1 / 2 : ℝ) ^ (κ - κ₂ - ε) * Q ^ ((k : ℝ) + η)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1_le hterm2_le) hC_up.le
    _ = C_eff * Q ^ ((k : ℝ) + η) := by dsimp only [C_eff]; ring

/-! ### Theorem 1.22 (§5.6) -/

private lemma fourierL1Dim_eq_zero_of_card_eq_one {k b : ℕ}
    {D : Finset (Fin k → Fin b)} (hcard : D.card = 1) :
    fourierL1Dim (cantorLebesgueMeasure D) = 0 := by
  obtain ⟨d₀, rfl⟩ := Finset.card_eq_one.mp hcard
  have hD : ({d₀} : Finset (Fin k → Fin b)).Nonempty := ⟨d₀, Finset.mem_singleton_self d₀⟩
  let μ := cantorLebesgueMeasure ({d₀} : Finset (Fin k → Fin b))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_cantorLebesgueMeasure hD
  let x₀ : Fin k → ℝ := missingDigitEval k b (fun _ ↦ d₀)
  have hsupp : μ.support = {x₀} := by
    rw [support_cantorLebesgueMeasure hD]
    ext x
    simp only [mem_missingDigitFractal, Finset.mem_singleton, Set.mem_singleton_iff]
    refine ⟨fun ⟨ω, hω, hx⟩ ↦ ?_, fun hx ↦ ⟨fun _ ↦ d₀, fun _ ↦ rfl, hx.symm⟩⟩
    rw [← hx]; congr 1; exact funext hω
  have hdirac : μ = Measure.dirac x₀ := by
    have hcompl : μ ({x₀}ᶜ) = 0 := by
      rw [← hsupp]; exact Measure.measure_compl_support
    have hsing : μ {x₀} = 1 :=
      (prob_compl_eq_zero_iff (measurableSet_singleton x₀)).mp hcompl
    ext s hs
    by_cases hx : x₀ ∈ s
    · have h1 : μ s = 1 := le_antisymm prob_le_one (hsing.symm.trans_le
        (measure_mono (Set.singleton_subset_iff.mpr hx)))
      simp [h1, Measure.dirac_apply' _ hs, hx]
    · have h0 : μ s = 0 := measure_mono_null (Set.subset_compl_singleton_iff.mpr hx) hcompl
      simp [h0, Measure.dirac_apply' _ hs, hx]
  have hcompl_Icc : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := by
    dsimp only [μ]; rw [cantorLebesgueMeasure_def]
    exact missingDigitMeasure_compl_Icc_eq_zero _
  have hnorm_one : ∀ ξ : Fin k → ℤ, ‖measureFourierCoeff μ ξ‖ = 1 := fun ξ ↦ by
    rw [measureFourierCoeff_eq_integral hcompl_Icc, hdirac, integral_dirac]
    exact norm_stdAddChar _
  have hμ_Icc : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [(prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hcompl_Icc]; exact zero_lt_one
  refine le_antisymm ?_ ?_
  · rw [fourierL1Dim_def, fourierLtDim_def]
    refine csSup_le ⟨0, zero_mem_fourierLtGrowthSet zero_le_one μ⟩ fun s hs ↦ ?_
    rw [fourierLtGrowthSet_def] at hs
    obtain ⟨_, C, hC, hbound⟩ := hs
    by_contra hs_pos
    push Not at hs_pos
    have htend : Filter.Tendsto (fun Q : ℕ ↦ C * (Q : ℝ) ^ (-s)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_rpow_neg_atTop hs_pos).comp tendsto_natCast_atTop_atTop).const_mul C
    obtain ⟨Q, hQ⟩ := ((tendsto_order.mp htend).2 (1 : ℝ) zero_lt_one).exists_forall_of_atTop
    let N : ℕ := max 1 Q
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left 1 Q
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hbd := hbound (N : ℝ) hN1
    have hlhs : (N : ℝ) ^ k ≤ ∑ ξ ∈ freqBox k (N : ℝ), ‖measureFourierCoeff μ ξ‖ ^ (1 : ℝ) := by
      simp_rw [hnorm_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [card_freqBox hN_pos.le, Nat.floor_natCast]
      have hle : N ^ k ≤ (2 * N + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      exact_mod_cast hle
    have hcomb : (N : ℝ) ^ k ≤ C * (N : ℝ) ^ ((k : ℝ) - s) := hlhs.trans hbd
    have hdiv : (1 : ℝ) ≤ C * (N : ℝ) ^ (-s) := by
      have hsplit : (N : ℝ) ^ ((k : ℝ) - s) = (N : ℝ) ^ k * (N : ℝ) ^ (-s) := by
        rw [← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_add hN_pos, ← sub_eq_add_neg]
      rw [hsplit] at hcomb
      have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hN_pos k
      nlinarith
    exact hdiv.not_gt (hQ N (le_max_right 1 Q))
  · rw [fourierL1Dim_def]
    exact fourierLtDim_nonneg zero_le_one μ hμ_Icc

/-- **Theorem 1.22 (§5.6)**: for $k \ge 1$, $b \ge 2$, and a proper
missing-digit fractal $\mathcal{K} = \mathcal{K}_{b,\mathcal{D}}$ ($1 \le \#\mathcal{D} < b^k$)
whose Cantor–Lebesgue measure $\mu = \mu_{b,\mathcal{D}}$ satisfies
$\dim_{\ell^1}(\mu) > k - \frac{k}{k+1}$, there exists $\varepsilon > 0$ such that
$\mu(W_k^{\mathcal{K}}(\tau)) = 0$ for every $\tau > 1 / k - \varepsilon$. -/
theorem intrinsic_approx_measure_zero {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD_proper : 1 ≤ D.card ∧ D.card < b ^ k)
    (hweak : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D)) :
    ∃ ε > (0 : ℝ), ∀ τ : ℝ, 1 / (k : ℝ) - ε < τ →
      cantorLebesgueMeasure D (intrinsicPowerApproxSet k (missingDigitFractal D) τ) = 0 := by
  classical
  let K := missingDigitFractal D
  let μ := cantorLebesgueMeasure D
  let κ₂ := (dimH K).toReal
  have hD : D.Nonempty := Finset.card_pos.mp hD_proper.1
  have hK_ne : K.Nonempty := missingDigitFractal_nonempty hD
  have hK_sub : K ⊆ Set.Icc (0 : Fin k → ℝ) 1 := missingDigitFractal_subset_Icc D
  have hD_ge2 : 2 ≤ D.card := by
    by_contra hlt
    have h1 : D.card = 1 := by omega
    have h0 : fourierL1Dim μ = 0 := fourierL1Dim_eq_zero_of_card_eq_one h1
    rw [show cantorLebesgueMeasure D = μ from rfl, h0] at hweak
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hge : 0 ≤ (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hκ₂_eq : κ₂ = missingDigitDim b D := by
    dsimp only [κ₂, K]
    rw [dimH_missingDigitFractal hb hD, ENNReal.toReal_ofReal (missingDigitDim_nonneg hb hD)]
  have hκ₂_pos : 0 < κ₂ := by
    rw [hκ₂_eq, missingDigitDim_def]
    have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hD1 : (1 : ℝ) < (D.card : ℝ) := by exact_mod_cast (by omega : 1 < D.card)
    exact div_pos (Real.log_pos hD1) (Real.log_pos hb1)
  obtain ⟨η, hη, C, hC, hcount⟩ := counting_rational_points_on_fractal hk hb hD_proper hweak
  let ε : ℝ := min (1 / (k : ℝ)) (η / (2 * κ₂))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos hη (by positivity))
  refine ⟨ε, hε_pos, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := by
    have : ε ≤ 1 / (k : ℝ) := min_le_left _ _
    linarith
  have hτ_gt : 1 / (k : ℝ) - η / (2 * κ₂) < τ := by
    have : ε ≤ η / (2 * κ₂) := min_le_right _ _
    linarith
  let A (m : ℕ) : Set (Fin k → ℝ) :=
    ⋃ p ∈ rationalNearSet K ((2 : ℝ) ^ (m + 1)) 0,
      Metric.ball (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) (((2 : ℝ) ^ m) ^ (-(1 + τ)))
  have hsub_limsup : intrinsicPowerApproxSet k K τ ⊆ Filter.limsup A atTop := by
    intro x hx
    rw [mem_intrinsicPowerApproxSet] at hx
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    refine Set.mem_iInter.mpr fun N ↦ ?_
    let bad : Set ((Fin k → ℤ) × ℕ) :=
      {p ∈ rationalNearSet K ((2 : ℝ) ^ N) 0 | p.2 < 2 ^ N}
    have hbad_fin : bad.Finite :=
      (finite_rationalNearSet hK_ne hK_sub (one_le_pow₀ one_le_two) le_rfl).subset fun _ hp ↦ hp.1
    have hdiff_ne : ({p : (Fin k → ℤ) × ℕ |
        1 ≤ p.2 ∧ (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) ∈ K ∧
          ∀ j : Fin k, |x j - (p.1 j : ℝ) / (p.2 : ℝ)| < (p.2 : ℝ) ^ (-τ) / (p.2 : ℝ)} \
        bad).Nonempty := (hx.2.sdiff hbad_fin).nonempty
    obtain ⟨p, ⟨hp1, hpK, hp_dist⟩, hp_not_bad⟩ := hdiff_ne
    have hp2_ge : 2 ^ N ≤ p.2 := by
      by_contra hlt
      push Not at hlt
      apply hp_not_bad
      refine ⟨?_, hlt⟩
      rw [rationalNearSet_zero_iff (isClosed_missingDigitFractal D) hK_ne (by positivity)]
      exact ⟨hp1, by exact_mod_cast hlt.le, hpK⟩
    let m : ℕ := Nat.log 2 p.2
    have hm_ge : N ≤ m := Nat.le_log_of_pow_le (by omega) hp2_ge
    have hm_lo : 2 ^ m ≤ p.2 := Nat.pow_log_le_self 2 (by omega)
    have hm_hi : p.2 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) p.2
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm_ge, ?_⟩⟩
    refine Set.mem_biUnion (x := p) ?_ ?_
    · rw [rationalNearSet_zero_iff (isClosed_missingDigitFractal D) hK_ne (by positivity)]
      exact ⟨hp1, by exact_mod_cast hm_hi.le, hpK⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]
      intro j
      rw [Real.dist_eq]
      have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp1
      have hdiv_eq : (p.2 : ℝ) ^ (-τ) / (p.2 : ℝ) = (p.2 : ℝ) ^ (-(1 + τ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one (p.2 : ℝ)]
        rw [← Real.rpow_sub hp2_pos]; congr 1; ring
      have hrad_le : (p.2 : ℝ) ^ (-(1 + τ)) ≤ ((2 : ℝ) ^ m) ^ (-(1 + τ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hm_lo) (by linarith)
      exact (hp_dist j).trans_le (hdiv_eq.trans_le hrad_le)
  let θ : ℝ := ((1 + 1 / (k : ℝ)) * κ₂ - η) - (1 + τ) * κ₂
  have hθ_neg : θ < 0 := by
    have hmul : (1 / (k : ℝ) - η / (2 * κ₂)) * κ₂ < τ * κ₂ :=
      mul_lt_mul_of_pos_right hτ_gt hκ₂_pos
    have hrew : (1 / (k : ℝ) - η / (2 * κ₂)) * κ₂ = (1 / (k : ℝ)) * κ₂ - η / 2 := by
      field_simp [hκ₂_pos.ne']
    dsimp only [θ]
    linarith
  let C_bc : ℝ := (4 : ℝ) ^ k * (D.card : ℝ) * C * (2 : ℝ) ^ ((1 + 1 / (k : ℝ)) * κ₂ - η)
  have hmeas_le : ∀ m : ℕ, μ (A m) ≤ ENNReal.ofReal (C_bc * ((2 : ℝ) ^ θ) ^ m) := by
    intro m
    have h2m1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ one_le_two
    have hfin := finite_rationalNearSet hK_ne hK_sub h2m1 le_rfl
    let r : ℝ := ((2 : ℝ) ^ m) ^ (-(1 + τ))
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ one_le_two) (by linarith)
    have hA_eq : A m = ⋃ p ∈ hfin.toFinset,
        Metric.ball (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) r := by
      ext x; simp [A, r]
    rw [hA_eq]
    have hcard_eq : (hfin.toFinset.card : ℝ) = (rationalNearCount K ((2 : ℝ) ^ (m + 1)) 0 : ℝ) := by
      have hnat : hfin.toFinset.card = rationalNearCount K ((2 : ℝ) ^ (m + 1)) 0 := by
        rw [rationalNearCount_def, ← Set.ncard_coe_finset, hfin.coe_toFinset]
      exact_mod_cast hnat
    have hball_le : ∀ p ∈ hfin.toFinset,
        μ (Metric.ball (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) r) ≤
          ENNReal.ofReal ((4 : ℝ) ^ k * (D.card : ℝ) * r ^ κ₂) := fun p _ ↦ by
      rw [hκ₂_eq]
      exact cantorLebesgueMeasure_ball_le hb hD _ hr0 hr1
    calc μ (⋃ p ∈ hfin.toFinset, Metric.ball (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) r)
        ≤ ∑ p ∈ hfin.toFinset, μ (Metric.ball (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) r) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ hfin.toFinset, ENNReal.ofReal ((4 : ℝ) ^ k * (D.card : ℝ) * r ^ κ₂) :=
          Finset.sum_le_sum hball_le
      _ = ENNReal.ofReal ((4 : ℝ) ^ k * (D.card : ℝ) * r ^ κ₂ * (hfin.toFinset.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm ((hfin.toFinset.card : ℝ))]
      _ ≤ ENNReal.ofReal (C_bc * ((2 : ℝ) ^ θ) ^ m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hcard_eq]
          have hcnt := hcount ((2 : ℝ) ^ (m + 1)) h2m1
          have hr_pow : r ^ κ₂ = ((2 : ℝ) ^ m) ^ (-(1 + τ) * κ₂) := by
            dsimp only [r]; rw [← Real.rpow_mul (by positivity)]
          have h2m1_pow : ((2 : ℝ) ^ (m + 1)) ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) =
              (2 : ℝ) ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) *
                ((2 : ℝ) ^ m) ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) := by
            rw [pow_succ', Real.mul_rpow zero_le_two (by positivity)]
          have hcomb_pow : ((2 : ℝ) ^ m) ^ (-(1 + τ) * κ₂) *
              ((2 : ℝ) ^ m) ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) = ((2 : ℝ) ^ θ) ^ m := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
              ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
            congr 2; dsimp only [θ]; ring
          calc (4 : ℝ) ^ k * (D.card : ℝ) * r ^ κ₂ *
                  (rationalNearCount K ((2 : ℝ) ^ (m + 1)) 0 : ℝ)
              ≤ (4 : ℝ) ^ k * (D.card : ℝ) * r ^ κ₂ *
                  (C * ((2 : ℝ) ^ (m + 1)) ^ ((1 + 1 / (k : ℝ)) * κ₂ - η)) := by gcongr
            _ = C_bc * (((2 : ℝ) ^ m) ^ (-(1 + τ) * κ₂) *
                  ((2 : ℝ) ^ m) ^ ((1 + 1 / (k : ℝ)) * κ₂ - η)) := by
                rw [hr_pow, h2m1_pow]; dsimp only [C_bc]; ring
            _ = C_bc * ((2 : ℝ) ^ θ) ^ m := by rw [hcomb_pow]
  have htsum_ne_top : ∑' m : ℕ, μ (A m) ≠ ⊤ := by
    have hlt1 : (2 : ℝ) ^ θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hθ_neg
    have hsum_real : Summable (fun m : ℕ ↦ C_bc * ((2 : ℝ) ^ θ) ^ m) :=
      (summable_geometric_of_lt_one (by positivity) hlt1).mul_left C_bc
    have htsum_le : (∑' m : ℕ, μ (A m)) ≤
        ENNReal.ofReal (∑' m : ℕ, C_bc * ((2 : ℝ) ^ θ) ^ m) := by
      calc (∑' m : ℕ, μ (A m))
          ≤ ∑' m : ℕ, ENNReal.ofReal (C_bc * ((2 : ℝ) ^ θ) ^ m) :=
            tsum_le_tsum hmeas_le
        _ = ENNReal.ofReal (∑' m : ℕ, C_bc * ((2 : ℝ) ^ θ) ^ m) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_real).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
  exact measure_mono_null hsub_limsup (MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne_top)

/-! ### Euclidean $\ell^2$-metric variants of Theorem 1.17 and Corollary 1.18 -/

/-- Rational pairs $(\mathbf{a}, q) \in \mathbb{Z}^k \times (\mathbb{N} \cap [1, Q])$ within
Euclidean $\ell^2$ distance $\delta / Q$ of $\mathcal{K}$. -/
noncomputable def rationalNearSetEuclid {k : ℕ} (K : Set (Fin k → ℝ)) (Q δ : ℝ) :
    Set ((Fin k → ℤ) × ℕ) :=
  {p | 1 ≤ p.2 ∧ (p.2 : ℝ) ≤ Q ∧
    Metric.infDist (WithLp.toLp 2 (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)))
      (WithLp.toLp 2 '' K) ≤ δ / Q}

/-- Definitional expansion of `rationalNearSetEuclid`. -/
theorem rationalNearSetEuclid_def {k : ℕ} (K : Set (Fin k → ℝ)) (Q δ : ℝ) :
    rationalNearSetEuclid K Q δ =
      {p | 1 ≤ p.2 ∧ (p.2 : ℝ) ≤ Q ∧
        Metric.infDist (WithLp.toLp 2 (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)))
          (WithLp.toLp 2 '' K) ≤ δ / Q} := by
  rw [rationalNearSetEuclid]

/-- Membership characterization for `rationalNearSetEuclid`. -/
@[simp, grind =]
theorem mem_rationalNearSetEuclid_iff {k : ℕ} {K : Set (Fin k → ℝ)} {Q δ : ℝ}
    {p : (Fin k → ℤ) × ℕ} :
    p ∈ rationalNearSetEuclid K Q δ ↔
      1 ≤ p.2 ∧ (p.2 : ℝ) ≤ Q ∧
        Metric.infDist (WithLp.toLp 2 (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)))
          (WithLp.toLp 2 '' K) ≤ δ / Q := by
  rw [rationalNearSetEuclid_def]; rfl

/-- Cardinality of `rationalNearSetEuclid K Q δ`. -/
noncomputable def rationalNearCountEuclid {k : ℕ} (K : Set (Fin k → ℝ)) (Q δ : ℝ) : ℕ :=
  (rationalNearSetEuclid K Q δ).ncard

/-- Definitional expansion of `rationalNearCountEuclid`. -/
theorem rationalNearCountEuclid_def {k : ℕ} (K : Set (Fin k → ℝ)) (Q δ : ℝ) :
    rationalNearCountEuclid K Q δ = (rationalNearSetEuclid K Q δ).ncard := by
  rw [rationalNearCountEuclid]

private lemma infDist_pi_le_euclid {k : ℕ} {K : Set (Fin k → ℝ)} (hK : K.Nonempty)
    (x : Fin k → ℝ) :
    Metric.infDist x K ≤ Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' K) := by
  refine (Metric.le_infDist (hK.image _)).mpr fun w ⟨z, hz, hw⟩ ↦ hw ▸
    (Metric.infDist_le_dist_of_mem hz).trans ((dist_pi_le_iff dist_nonneg).mpr fun j ↦ ?_)
  rw [PiLp.dist_eq_of_L2]
  simpa [Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun i : Fin k ↦ dist (x i) (z i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

private lemma infDist_euclid_le_sqrt_mul_pi {k : ℕ} (hk : 1 ≤ k) {K : Set (Fin k → ℝ)}
    (hK : K.Nonempty) (x : Fin k → ℝ) :
    Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' K) ≤ Real.sqrt k * Metric.infDist x K := by
  have hsq : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hle : Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' K) / Real.sqrt k ≤
      Metric.infDist x K := (Metric.le_infDist hK).mpr fun z hz ↦ (div_le_iff₀ hsq).mpr <| by
    refine (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hz)).trans ?_
    rw [PiLp.dist_eq_of_L2]
    have hsum : ∑ j : Fin k, dist (x j) (z j) ^ 2 ≤ (k : ℝ) * dist x z ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x z j) 2).trans_eq (by simp)
    exact (Real.sqrt_le_sqrt hsum).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq dist_nonneg, mul_comm])
  exact ((div_le_iff₀ hsq).mp hle).trans_eq (mul_comm _ _)

/-- At $\delta = 0$, the Euclidean $\ell^2$ and $\ell^\infty$ rational counting sets coincide. -/
theorem rationalNearSetEuclid_zero_eq {k : ℕ} {K : Set (Fin k → ℝ)} (hK_closed : IsClosed K)
    (hK_ne : K.Nonempty) {Q : ℝ} (hQ : 0 < Q) :
    rationalNearSetEuclid K Q 0 = rationalNearSet K Q 0 := by
  ext p
  rw [rationalNearSetEuclid, rationalNearSet_zero_iff hK_closed hK_ne hQ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [zero_div]
  exact ⟨fun h ↦ (hK_closed.mem_iff_infDist_zero hK_ne).mpr
      (le_antisymm ((infDist_pi_le_euclid hK_ne _).trans h) Metric.infDist_nonneg),
    fun h ↦ by rw [Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ h)]⟩

/-- **Theorem 1.17 (Euclidean $\ell^2$ metric)**. -/
theorem rational_counting_missingDigit_euclid {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD_proper : 1 ≤ D.card ∧ D.card < b ^ k)
    (hweak : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D)) :
    let K := missingDigitFractal D; let κ₂ := (dimH K).toReal
    ∃ η > (0 : ℝ), ∀ c > (0 : ℝ), ∃ Q₀ ≥ (1 : ℝ), ∃ c_lo > (0 : ℝ), ∃ C_hi > (0 : ℝ),
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ δ : ℝ, c * Q ^ (-η - 1 / (k : ℝ)) ≤ δ → δ < 1 →
        c_lo * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) ≤ (rationalNearCountEuclid K Q δ : ℝ) ∧
        (rationalNearCountEuclid K Q δ : ℝ) ≤ C_hi * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by
  intro K κ₂
  have hD : D.Nonempty := Finset.card_pos.mp hD_proper.1
  have hK_ne : K.Nonempty := missingDigitFractal_nonempty hD
  have hsq : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hsq1 : (1 : ℝ) ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  obtain ⟨η, hη, hmain⟩ := rational_counting_missingDigit hk hb hD_proper hweak
  refine ⟨η, hη, fun c hc ↦ ?_⟩
  obtain ⟨Q₁, hQ₁, _, _, C_hi, hC_hi, hup_orig⟩ := hmain c hc
  obtain ⟨Q₂, hQ₂, c_lo', hc_lo', _, _, hlo_orig⟩ := hmain (c / Real.sqrt k) (div_pos hc hsq)
  refine ⟨max Q₁ Q₂, le_trans hQ₁ (le_max_left _ _), c_lo' * (Real.sqrt k) ^ (-((k : ℝ) - κ₂)),
    by positivity, C_hi, hC_hi, fun Q hQ δ hδ_lo hδ_hi ↦ ?_⟩
  have hQ1 : 1 ≤ Q := le_trans (le_trans hQ₁ (le_max_left _ _)) hQ
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_lo
  have hsub_hi : rationalNearSetEuclid K Q δ ⊆ rationalNearSet K Q δ := fun p hp ↦
    mem_rationalNearSet_iff.mpr ⟨hp.1, hp.2.1, (infDist_pi_le_euclid hK_ne _).trans hp.2.2⟩
  have hsub_lo : rationalNearSet K Q (δ / Real.sqrt k) ⊆ rationalNearSetEuclid K Q δ := by
    intro p hp
    rw [mem_rationalNearSet_iff] at hp
    exact ⟨hp.1, hp.2.1, (infDist_euclid_le_sqrt_mul_pi hk hK_ne _).trans
      ((mul_le_mul_of_nonneg_left hp.2.2 hsq.le).trans_eq
        (by rw [mul_div_assoc', mul_div_cancel₀ _ hsq.ne']))⟩
  have hfin := finite_rationalNearSet hK_ne (missingDigitFractal_subset_Icc D) hQ1 hδ0
  have hlo := (hlo_orig Q ((le_max_right Q₁ Q₂).trans hQ) (δ / Real.sqrt k)
    (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hδ_lo hsq.le)
    ((div_lt_one hsq).mpr (hδ_hi.trans_le hsq1))).1
  have hpow : (δ / Real.sqrt k) ^ ((k : ℝ) - κ₂) =
      (Real.sqrt k) ^ (-((k : ℝ) - κ₂)) * δ ^ ((k : ℝ) - κ₂) := by
    rw [div_eq_mul_inv, Real.mul_rpow hδ0 (by positivity), Real.inv_rpow hsq.le,
      ← Real.rpow_neg hsq.le, mul_comm]
  refine ⟨?_, (by
    rw [rationalNearCountEuclid, rationalNearCount_def]
    exact_mod_cast Set.ncard_le_ncard hsub_hi hfin :
      (rationalNearCountEuclid K Q δ : ℝ) ≤ (rationalNearCount K Q δ : ℝ)).trans
      (hup_orig Q ((le_max_left Q₁ Q₂).trans hQ) δ hδ_lo hδ_hi).2⟩
  calc c_lo' * (Real.sqrt k) ^ (-((k : ℝ) - κ₂)) * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1))
      = c_lo' * ((δ / Real.sqrt k) ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by rw [hpow]; ring
    _ ≤ (rationalNearCount K Q (δ / Real.sqrt k) : ℝ) := hlo
    _ ≤ (rationalNearCountEuclid K Q δ : ℝ) := by
        rw [rationalNearCountEuclid, rationalNearCount_def]
        exact_mod_cast Set.ncard_le_ncard hsub_lo (hfin.subset hsub_hi)

/-- **Corollary 1.18 (Euclidean $\ell^2$ metric)**. -/
theorem counting_rational_points_on_fractal_euclid {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD_proper : 1 ≤ D.card ∧ D.card < b ^ k)
    (hweak : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D)) :
    let K := missingDigitFractal D; let κ₂ := (dimH K).toReal
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ Q : ℝ, 1 ≤ Q →
      (rationalNearCountEuclid K Q 0 : ℝ) ≤ C * Q ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) := by
  intro K κ₂
  obtain ⟨η, hη, C, hC, hbound⟩ := counting_rational_points_on_fractal hk hb hD_proper hweak
  refine ⟨η, hη, C, hC, fun Q hQ ↦ ?_⟩
  rw [rationalNearCountEuclid, rationalNearSetEuclid_zero_eq (isClosed_missingDigitFractal D)
    (missingDigitFractal_nonempty (Finset.card_pos.mp hD_proper.1)) (zero_lt_one.trans_le hQ),
    ← rationalNearCount_def]
  exact hbound Q hQ

end Papers.arxiv_2412_12070
