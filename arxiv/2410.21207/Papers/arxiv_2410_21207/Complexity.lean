module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Owais Aijaz, Syed Muhammad Ali,
and Yousuf Uyghur, "Analysis of Different Algorithmic Design Techniques for Seam
Carving", arXiv:2410.21207 (v1), https://arxiv.org/abs/2410.21207v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv-2410.21207/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Positivity

/-!
# Time-Complexity Analysis of Seam Carving Design Paradigms

This module formalizes the exact step-count recurrences, closed-form evaluations, multi-seam
retargeting cost sums, and Landau asymptotic bounds (`=Θ[Filter.atTop]`, `=O[Filter.atTop]`,
and `=o[Filter.atTop]`) for the four vertical seam carving design techniques analyzed in Owais
Aijaz, Syed Muhammad Ali, and Yousuf Uyghur, *Analysis of Different Algorithmic Design Techniques
for Seam Carving* (`arXiv:2410.21207v1`):

1. **Multi-seam retargeting sum (`multiSeamCost`)**: cumulative cost
   $\sum_{k=0}^{K-1} T(n, m - k)$ of sequentially removing $K$ vertical seams from an $n \times m$
   image, together with single-seam lower bounds and full-width $O(m \, T(n, m))$ upper bounds.
2. **Brute-force search (`bruteColTime`, `bruteSeamTime`)**: column recurrence
   $T(n, c) = 3 T(n - 1, c)$ with characteristic equation $r^n = 3 r^{n-1}$, closed form
   $T(n, m) = m \, 3^n$, bivariate and square-grid $\Theta$-bounds, exact triangular multi-seam
   summation, characterization of the discrepancy in the intermediate multi-seam expression, and
   $\Theta(m^2 3^n)$ / $\Theta(n^2 3^n)$ retargeting bounds for constant scale ratios.
3. **Greedy row-local selection (`greedyRowTime`, `greedySeamTime`)**: row recurrence
   $R(n) = R(n - 1) + c$, closed form $T(n, m) = m + n c$, bivariate $\Theta(m + n)$ and
   $\Theta(\max(m, n))$ bounds, square-grid $\Theta(n)$ bound, and $\Theta(n^2)$ multi-seam cost.
4. **Dynamic programming (`dpSeamTime`)**: exact step count $T(n, m) = n m c + m + n$, bivariate
   $\Theta(n m + m + n)$ and $\Theta(n m)$ bounds on `Filter.atTop`, square-grid $\Theta(n^2)$
   bound, and $\Theta(n^3)$ multi-seam cost.
5. **Parallel GPU dynamic programming (`gpuSeamTime`)**: parallelized step count
   $T(n, m) = n c + n + m$, sharp bivariate $\Theta(n + m)$ bound, refutation of unrestricted
   bivariate $O(n)$ growth, repaired $\Theta(n)$ / $O(n)$ bound under bounded aspect ratio
   $m = O(n)$, square-grid $\Theta(n)$ bound, and $\Theta(n^2)$ multi-seam cost.
6. **Cross-paradigm asymptotic hierarchy**: strict `=o[Filter.atTop]` separations between greedy /
   GPU linear-time passes, quadratic dynamic programming, and exponential brute-force search on
   $n \times n$ grids (both single-seam and multi-seam).

## Main declarations

- `SeamCarving.multiSeamCost`, `SeamCarving.le_multiSeamCost_of_pos`,
  `SeamCarving.isBigOmega_multiSeamCost_of_pos`, `SeamCarving.multiSeamCost_le_mul`,
  `SeamCarving.multiSeamCost_le_col_mul`, `SeamCarving.isBigO_multiSeamCost_full`
- `SeamCarving.bruteColTime`, `SeamCarving.bruteForce_char_poly_factor`,
  `SeamCarving.bruteForce_char_root_iff`, `SeamCarving.bruteForce_char_root_pos_iff`,
  `SeamCarving.bruteSeamTime`, `SeamCarving.isTheta_bruteSeamTime`,
  `SeamCarving.isBigO_bruteSeamTime`, `SeamCarving.isBigOmega_bruteSeamTime`,
  `SeamCarving.isTheta_bruteSeamTime_diag`, `SeamCarving.multiSeamCost_bruteSeamTime_eq`,
  `SeamCarving.multiSeamCost_bruteSeamTime_ratio`, `SeamCarving.paperBruteMultiSeamFormula`,
  `SeamCarving.multiSeamCost_bruteSeamTime_eq_paperFormula_iff`,
  `SeamCarving.bruteMultiSeam_paper_formula_counterexample`,
  `SeamCarving.isTheta_multiSeamCost_bruteSeamTime`,
  `SeamCarving.isTheta_multiSeamCost_bruteSeamTime_diag`
- `SeamCarving.greedyRowTime`, `SeamCarving.isTheta_greedyRowTime`,
  `SeamCarving.greedySeamTime`, `SeamCarving.isTheta_greedySeamTime_add`,
  `SeamCarving.isTheta_greedySeamTime_max`, `SeamCarving.isBigO_greedySeamTime_max`,
  `SeamCarving.isTheta_greedySeamTime_diag`, `SeamCarving.isTheta_multiSeamCost_greedy_diag`
- `SeamCarving.dpSeamTime`, `SeamCarving.isTheta_dpSeamTime_sum`,
  `SeamCarving.isBigO_dpSeamTime_sum`, `SeamCarving.isTheta_dpSeamTime`,
  `SeamCarving.isBigO_dpSeamTime`, `SeamCarving.isTheta_dpSeamTime_diag`,
  `SeamCarving.isTheta_multiSeamCost_dp_diag`
- `SeamCarving.gpuSeamTime`, `SeamCarving.isTheta_gpuSeamTime`,
  `SeamCarving.not_isBigO_gpuSeamTime_sq`, `SeamCarving.not_isBigO_gpuSeamTime_fst`,
  `SeamCarving.isTheta_gpuSeamTime_of_col_isBigO_row`,
  `SeamCarving.isBigO_gpuSeamTime_of_col_isBigO_row`, `SeamCarving.isTheta_gpuSeamTime_diag`,
  `SeamCarving.isTheta_multiSeamCost_gpu_diag`
- `SeamCarving.isLittleO_greedy_dp_diag`, `SeamCarving.isLittleO_gpu_dp_diag`,
  `SeamCarving.isLittleO_dp_brute_diag`, `SeamCarving.isLittleO_multiSeamCost_greedy_dp_diag`,
  `SeamCarving.isLittleO_multiSeamCost_gpu_dp_diag`,
  `SeamCarving.isLittleO_multiSeamCost_dp_brute_diag`

## Source correspondence

- Section 4.1.1 (`sample-sigplan.tex`, lines 361–394) & Section 5.2 (line 578): `multiSeamCost`,
  `bruteColTime`, `bruteSeamTime`, `multiSeamCost_bruteSeamTime_eq`,
  `isTheta_multiSeamCost_bruteSeamTime`, `isTheta_multiSeamCost_bruteSeamTime_diag`.
- Section 4.2.1 (`sample-sigplan.tex`, lines 426–450) & Section 5.3 (line 596): `greedyRowTime`,
  `greedySeamTime`, `isTheta_greedySeamTime_add`, `isTheta_greedySeamTime_max`,
  `isTheta_greedySeamTime_diag`, `isTheta_multiSeamCost_greedy_diag`.
- Section 4.3.3 (`sample-sigplan.tex`, lines 499–507) & Section 5.4 (line 615): `dpSeamTime`,
  `isBigO_dpSeamTime_sum`, `isTheta_dpSeamTime`, `isTheta_dpSeamTime_diag`,
  `isTheta_multiSeamCost_dp_diag`.
- Section 4.4.1 (`sample-sigplan.tex`, lines 543–550) & Section 5.5 (line 632): `gpuSeamTime`,
  `isTheta_gpuSeamTime`, `isTheta_gpuSeamTime_of_col_isBigO_row`, `isTheta_gpuSeamTime_diag`,
  `isTheta_multiSeamCost_gpu_diag`.
- Section 5.6 (`sample-sigplan.tex`, lines 648–663): `isLittleO_greedy_dp_diag`,
  `isLittleO_gpu_dp_diag`, `isLittleO_dp_brute_diag`.

## Formalization notes

- **Section 4.1.1 (`sample-sigplan.tex`, lines 380–384, `arXiv:2410.21207v1`)**: When expanding
  $C(n, m, s') = \sum_{k=0}^{s'm - 1} (m - k) 3^n$, the derivation replaces the number of terms
  $s'm$ by $m$ in the leading sum, writing $m^2 3^n - 3^n s'm(s'm - 1)/2 = m 3^n(m - s'(s'm - 1)/2)$
  (`paperBruteMultiSeamFormula`). The exact sum is $m 3^n(s'm - s'(s'm - 1)/2)$
  (`multiSeamCost_bruteSeamTime_ratio`); the two expressions coincide for $m > 0$ and
  $K = s'm \le m$ if and only if $s' = 1$ (`multiSeamCost_bruteSeamTime_eq_paperFormula_iff`),
  and disagree at $n = 2, m = 4, K = 2, s' = 1/2$ (`bruteMultiSeam_paper_formula_counterexample`:
  $63 \ne 135$). For any fixed $s' \in (0, 1]$, the asymptotic order $\Theta(m^2 3^n)$ stated on
  line 386 holds (`isTheta_multiSeamCost_bruteSeamTime`).
- **Section 4.4.1 (`sample-sigplan.tex`, lines 546–547, `arXiv:2410.21207v1`)**: Line 546 writes
  $T(n, m) = n c + n + m$ (`gpuSeamTime`) because selecting the minimum entry of the final row of
  width $m$ is sequential in Algorithm 4 (line 532), and line 547 concludes $T(n, m) = O(n)$. As a
  bivariate function on $\mathbb{N} \times \mathbb{N}$, $n c + n + m$ is $\Theta(n + m)$
  (`isTheta_gpuSeamTime`) and is not $O(n)$ (`not_isBigO_gpuSeamTime_fst`, witnessed along
  $(k, k^2)$ by `not_isBigO_gpuSeamTime_sq`). Under the bounded aspect-ratio regime $m = O(n)$ used
  in Section 5 (`sample-sigplan.tex`, line 556), $T(n, m) = \Theta(n)$ holds
  (`isTheta_gpuSeamTime_of_col_isBigO_row`, `isTheta_gpuSeamTime_diag`).
-/

@[expose] public section

namespace Papers.arxiv_2410_21207

open Asymptotics Filter

namespace SeamCarving

/-! ### 1. General Multi-Seam Retargeting Sum -/

/-- Cumulative step count `∑ k ∈ Finset.range K, T n (m - k)` for sequentially removing `K`
vertical seams from an `n × m` image when a single-seam pass on an `n × w` image costs `T n w`. -/
def multiSeamCost (T : ℕ → ℕ → ℝ) (n m K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, T n (m - k)

/-- Unfolding equation for `multiSeamCost`. -/
theorem multiSeamCost_def (T : ℕ → ℕ → ℝ) (n m K : ℕ) :
    multiSeamCost T n m K = ∑ k ∈ Finset.range K, T n (m - k) := rfl

@[simp, grind =]
theorem multiSeamCost_zero (T : ℕ → ℕ → ℝ) (n m : ℕ) : multiSeamCost T n m 0 = 0 := by
  simp [multiSeamCost]

/-- Removing a single seam from an `n × m` image has cost `T n m`. -/
theorem multiSeamCost_one (T : ℕ → ℕ → ℝ) (n m : ℕ) : multiSeamCost T n m 1 = T n m := by
  simp [multiSeamCost]

@[simp, grind =]
theorem multiSeamCost_succ (T : ℕ → ℕ → ℝ) (n m K : ℕ) :
    multiSeamCost T n m (K + 1) = multiSeamCost T n m K + T n (m - K) := by
  simp [multiSeamCost, Finset.sum_range_succ]

/-- If every intermediate single-seam step has nonnegative cost, the cumulative `K`-seam cost is
nonnegative. -/
theorem multiSeamCost_nonneg {T : ℕ → ℕ → ℝ} {n m K : ℕ}
    (hT : ∀ k < K, 0 ≤ T n (m - k)) :
    0 ≤ multiSeamCost T n m K :=
  Finset.sum_nonneg fun k hk ↦ hT k (Finset.mem_range.mp hk)

/-- Removing at least one seam (`1 ≤ K`) with nonnegative per-seam costs incurs at least the
initial single-seam cost `T n m`. -/
theorem le_multiSeamCost_of_pos {T : ℕ → ℕ → ℝ} {n m K : ℕ} (hK : 1 ≤ K)
    (hT : ∀ k < K, 0 ≤ T n (m - k)) :
    T n m ≤ multiSeamCost T n m K := by
  have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr hK
  simpa [multiSeamCost] using
    Finset.single_le_sum (fun k hk ↦ hT k (Finset.mem_range.mp hk)) h0

/-- Asymptotic $\Omega(T(n, m))$ lower bound for multi-seam retargeting whenever at least one seam
is removed eventually and `T` is nonnegative. -/
theorem isBigOmega_multiSeamCost_of_pos {T : ℕ → ℕ → ℝ} {K : ℕ → ℕ → ℕ}
    (hT : ∀ n m, 0 ≤ T n m) (hK : ∀ᶠ p : ℕ × ℕ in atTop, 1 ≤ K p.1 p.2) :
    (fun p : ℕ × ℕ ↦ T p.1 p.2) =O[atTop]
      (fun p : ℕ × ℕ ↦ multiSeamCost T p.1 p.2 (K p.1 p.2)) := by
  refine IsBigO.of_bound 1 (hK.mono fun p hp ↦ ?_)
  have hle : T p.1 p.2 ≤ multiSeamCost T p.1 p.2 (K p.1 p.2) :=
    le_multiSeamCost_of_pos hp fun k _ ↦ hT p.1 (p.2 - k)
  have h0 : 0 ≤ T p.1 p.2 := hT p.1 p.2
  rw [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]
  exact hle

/-- If `T n w ≤ T n m` for all `w ≤ m`, removing `K` seams from an `n × m` image costs at most
`K * T n m`. -/
theorem multiSeamCost_le_mul {T : ℕ → ℕ → ℝ} {n m K : ℕ}
    (hmono : ∀ m' ≤ m, T n m' ≤ T n m) :
    multiSeamCost T n m K ≤ (K : ℝ) * T n m := by
  calc
    multiSeamCost T n m K = ∑ k ∈ Finset.range K, T n (m - k) := rfl
    _ ≤ ∑ _k ∈ Finset.range K, T n m :=
      Finset.sum_le_sum fun k _ ↦ hmono (m - k) (Nat.sub_le m k)
    _ = (K : ℝ) * T n m := by simp

/-- If `K ≤ m`, `0 ≤ T n m`, and `T n` is bounded by `T n m` on widths `≤ m`, removing `K` seams
costs at most `m * T n m`. -/
theorem multiSeamCost_le_col_mul {T : ℕ → ℕ → ℝ} {n m K : ℕ} (hK : K ≤ m) (hT0 : 0 ≤ T n m)
    (hmono : ∀ m' ≤ m, T n m' ≤ T n m) :
    multiSeamCost T n m K ≤ (m : ℝ) * T n m := by
  refine (multiSeamCost_le_mul hmono).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) hT0

/-- Worst-case full-width retargeting ($K = m$) satisfies `multiSeamCost T n m m = O(m * T(n, m))`
for any nonnegative cost function `T` monotone in the column count. -/
theorem isBigO_multiSeamCost_full {T : ℕ → ℕ → ℝ} (hT_nonneg : ∀ n m, 0 ≤ T n m)
    (hT_mono : ∀ n m' m, m' ≤ m → T n m' ≤ T n m) :
    (fun p : ℕ × ℕ ↦ multiSeamCost T p.1 p.2 p.2) =O[atTop]
      (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * T p.1 p.2) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun p ↦ ?_)
  have h0 : 0 ≤ multiSeamCost T p.1 p.2 p.2 :=
    multiSeamCost_nonneg fun k _ ↦ hT_nonneg p.1 (p.2 - k)
  have hle : multiSeamCost T p.1 p.2 p.2 ≤ (p.2 : ℝ) * T p.1 p.2 :=
    multiSeamCost_le_mul fun m' hm' ↦ hT_mono p.1 m' p.2 hm'
  rw [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]
  exact hle

/-- Reusable sandwich helper for `multiSeamCost` at `K = ⌊s' * m⌋₊` with `s' ∈ (0, 1]`: for
`m ≥ ⌈4 / s'⌉₊`, the first `H = ⌊(s' / 2) * m⌋₊` terms all have width at least `m / 2` and count
at least `(s' / 4) * m`. -/
private theorem multiSeamCost_floor_lower_bound {T : ℕ → ℕ → ℝ} {n m : ℕ} {s' L : ℝ}
    (hs₀ : 0 < s') (hs₁ : s' ≤ 1) (hm : 4 / s' ≤ (m : ℝ)) (hL : 0 ≤ L)
    (hT_nonneg : ∀ w ≤ m, 0 ≤ T n w)
    (hT_half : ∀ w ≤ m, (m : ℝ) / 2 ≤ (w : ℝ) → L ≤ T n w) :
    s' / 4 * (m : ℝ) * L ≤ multiSeamCost T n m ⌊s' * (m : ℝ)⌋₊ := by
  set K := ⌊s' * (m : ℝ)⌋₊
  set H := ⌊s' / 2 * (m : ℝ)⌋₊
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
  have hHK : H ≤ K := by
    apply Nat.floor_mono
    nlinarith
  have hKm : K ≤ m := Nat.floor_le_of_le (by nlinarith)
  have hH_card : s' / 4 * (m : ℝ) ≤ (H : ℝ) := by
    have hlt : s' / 2 * (m : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one (s' / 2 * (m : ℝ))
    have hsm : 4 ≤ (m : ℝ) * s' := (div_le_iff₀ hs₀).mp hm
    linarith
  have hsub_sum : ∑ k ∈ Finset.range H, T n (m - k) ≤ multiSeamCost T n m K := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hHK) fun k hk _ ↦ ?_
    exact hT_nonneg (m - k) (Nat.sub_le m k)
  have hterm : ∀ k ∈ Finset.range H, L ≤ T n (m - k) := by
    intro k hk
    have hkH : k < H := Finset.mem_range.mp hk
    have hk_le_m : k ≤ m := (hkH.le.trans hHK).trans hKm
    have hH_le : (H : ℝ) ≤ s' / 2 * (m : ℝ) := Nat.floor_le (by positivity)
    have hk_real : (k : ℝ) ≤ (m : ℝ) / 2 := by
      have hkH' : (k : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hkH.le
      nlinarith
    refine hT_half (m - k) (Nat.sub_le m k) ?_
    rw [Nat.cast_sub hk_le_m]
    linarith
  calc
    s' / 4 * (m : ℝ) * L ≤ (H : ℝ) * L := mul_le_mul_of_nonneg_right hH_card hL
    _ = ∑ _k ∈ Finset.range H, L := by simp
    _ ≤ ∑ k ∈ Finset.range H, T n (m - k) := Finset.sum_le_sum hterm
    _ ≤ multiSeamCost T n m K := hsub_sum

private theorem isTheta_of_eventually_pos_bounds {α : Type*} {l : Filter α} {f g : α → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h : ∀ᶠ x in l, 0 ≤ g x ∧ c₁ * g x ≤ f x ∧ f x ≤ c₂ * g x) :
    f =Θ[l] g := by
  refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound c₁⁻¹ ?_⟩
  · refine h.mono fun x ⟨hg0, hlo, hhi⟩ ↦ ?_
    have hf0 : 0 ≤ f x := (mul_nonneg hc₁.le hg0).trans hlo
    rw [Real.norm_of_nonneg hf0, Real.norm_of_nonneg hg0]
    exact hhi
  · refine h.mono fun x ⟨hg0, hlo, _⟩ ↦ ?_
    have hf0 : 0 ≤ f x := (mul_nonneg hc₁.le hg0).trans hlo
    rw [Real.norm_of_nonneg hg0, Real.norm_of_nonneg hf0]
    exact (le_inv_mul_iff₀ hc₁).mpr (by linarith)

private theorem tendsto_diag_atTop : Tendsto (fun n : ℕ ↦ (n, n)) atTop atTop := by
  rw [tendsto_atTop]
  intro ⟨a, b⟩
  rw [eventually_atTop]
  exact ⟨max a b, fun n hn ↦ ⟨(le_max_left a b).trans hn, (le_max_right a b).trans hn⟩⟩

/-! ### 2. Brute-Force Time Complexity and Multi-Seam Discrepancy -/

/-- Single-column recursive brute-force step count `T(n, c)` over `n` rows (`T(0, c) = 1` and
`T(n + 1, c) = 3 * T(n, c)`). -/
def bruteColTime (n c : ℕ) : ℝ :=
  match n with
  | 0 => 1
  | n + 1 => 3 * bruteColTime n c

/-- Base case `T(0, c) = 1` for the brute-force column recursion. -/
theorem bruteColTime_zero (c : ℕ) : bruteColTime 0 c = 1 := rfl

/-- Recursive step `T(n + 1, c) = 3 * T(n, c)` for the brute-force column search. -/
theorem bruteColTime_succ (n c : ℕ) : bruteColTime (n + 1) c = 3 * bruteColTime n c := rfl

@[simp, grind =]
theorem bruteColTime_eq (n c : ℕ) : bruteColTime n c = (3 : ℝ) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bruteColTime_succ, ih]; ring

/-- Characteristic polynomial factorization $r^n - 3 r^{n-1} = r^{n-1}(r - 3)$ for $n \ge 1$. -/
theorem bruteForce_char_poly_factor {n : ℕ} {r : ℝ} (hn : 1 ≤ n) :
    r ^ n - 3 * r ^ (n - 1) = r ^ (n - 1) * (r - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  ring

/-- For $n \ge 2$, the characteristic equation $r^n = 3 r^{n-1}$ of `bruteColTime` holds if and
only if $r = 0$ or $r = 3$. -/
theorem bruteForce_char_root_iff {n : ℕ} {r : ℝ} (hn : 2 ≤ n) :
    r ^ n = 3 * r ^ (n - 1) ↔ r = 0 ∨ r = 3 := by
  have hn1 : 1 ≤ n := by omega
  have hsub_ne : n - 1 ≠ 0 := by omega
  rw [← sub_eq_zero, bruteForce_char_poly_factor hn1, mul_eq_zero, pow_eq_zero_iff hsub_ne,
    sub_eq_zero]

/-- For $n \ge 1$ and $r > 0$, the characteristic equation $r^n = 3 r^{n-1}$ has the unique
positive root $r = 3$. -/
theorem bruteForce_char_root_pos_iff {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : 0 < r) :
    r ^ n = 3 * r ^ (n - 1) ↔ r = 3 := by
  have hr_pow : r ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hr.ne'
  rw [← sub_eq_zero, bruteForce_char_poly_factor hn, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hr_pow, Or.inr⟩

/-- Total brute-force step count `T(n, m) = ∑_{c=1}^m T(n, c)` to find a minimum vertical seam
in an `n × m` image across all `m` starting columns. -/
def bruteSeamTime (n m : ℕ) : ℝ := ∑ c ∈ Finset.Icc 1 m, bruteColTime n c

/-- Unfolding equation for `bruteSeamTime`. -/
theorem bruteSeamTime_def (n m : ℕ) :
    bruteSeamTime n m = ∑ c ∈ Finset.Icc 1 m, bruteColTime n c := rfl

@[simp, grind =]
theorem bruteSeamTime_eq (n m : ℕ) : bruteSeamTime n m = (m : ℝ) * (3 : ℝ) ^ n := by
  simp [bruteSeamTime]

/-- Bivariate $\Theta(m \, 3^n)$ complexity of single-seam brute-force seam carving. -/
theorem isTheta_bruteSeamTime :
    (fun p : ℕ × ℕ ↦ bruteSeamTime p.1 p.2) =Θ[atTop]
      (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * (3 : ℝ) ^ p.1) := by
  simpa only [bruteSeamTime_eq] using
    isTheta_refl (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * (3 : ℝ) ^ p.1) atTop

/-- Bivariate $O(m \, 3^n)$ upper bound for single-seam brute-force seam carving. -/
theorem isBigO_bruteSeamTime :
    (fun p : ℕ × ℕ ↦ bruteSeamTime p.1 p.2) =O[atTop]
      (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * (3 : ℝ) ^ p.1) :=
  isTheta_bruteSeamTime.isBigO

/-- Bivariate $\Omega(m \, 3^n)$ lower bound for single-seam brute-force seam carving. -/
theorem isBigOmega_bruteSeamTime :
    (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * (3 : ℝ) ^ p.1) =O[atTop]
      (fun p : ℕ × ℕ ↦ bruteSeamTime p.1 p.2) :=
  isTheta_bruteSeamTime.isBigO_symm

/-- Square-grid $\Theta(n \, 3^n)$ complexity of single-seam brute-force seam carving ($m = n$). -/
theorem isTheta_bruteSeamTime_diag :
    (fun n : ℕ ↦ bruteSeamTime n n) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) * (3 : ℝ) ^ n) := by
  simpa only [bruteSeamTime_eq] using isTheta_refl (fun n : ℕ ↦ (n : ℝ) * (3 : ℝ) ^ n) atTop

/-- Square-grid $O(n \, 3^n)$ upper bound for single-seam brute-force seam carving ($m = n$). -/
theorem isBigO_bruteSeamTime_diag :
    (fun n : ℕ ↦ bruteSeamTime n n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) * (3 : ℝ) ^ n) :=
  isTheta_bruteSeamTime_diag.isBigO

private theorem sum_range_cast_real (K : ℕ) :
    (∑ k ∈ Finset.range K, (k : ℝ)) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Exact closed form for removing `K ≤ m` seams under brute-force seam carving:
$\sum_{k=0}^{K-1} (m - k) 3^n = 3^n (K m - K(K - 1)/2)$. -/
theorem multiSeamCost_bruteSeamTime_eq {n m K : ℕ} (hK : K ≤ m) :
    multiSeamCost bruteSeamTime n m K =
      (3 : ℝ) ^ n * ((K : ℝ) * (m : ℝ) - (K : ℝ) * ((K : ℝ) - 1) / 2) := by
  rw [multiSeamCost_def]
  have hcast :
      ∑ k ∈ Finset.range K, bruteSeamTime n (m - k) =
        ∑ k ∈ Finset.range K, ((m : ℝ) - (k : ℝ)) * (3 : ℝ) ^ n := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := (Finset.mem_range.mp hk).le.trans hK
    rw [bruteSeamTime_eq, Nat.cast_sub hkm]
  rw [hcast, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_cast_real]
  ring

/-- Repaired closed form in terms of the column-reduction fraction $s' = K / m$: when $K \le m$
and $K = s' m$, the exact cost is $m \, 3^n (s' m - s'(s' m - 1)/2)$. -/
theorem multiSeamCost_bruteSeamTime_ratio {n m K : ℕ} {s' : ℝ} (hK : K ≤ m)
    (hs' : (K : ℝ) = s' * (m : ℝ)) :
    multiSeamCost bruteSeamTime n m K =
      (m : ℝ) * (3 : ℝ) ^ n * (s' * (m : ℝ) - s' * (s' * (m : ℝ) - 1) / 2) := by
  rw [multiSeamCost_bruteSeamTime_eq hK, hs']
  ring

/-- The intermediate algebraic formula $m \, 3^n (m - s'(s' m - 1)/2)$ written on line 384 of
`sample-sigplan.tex` for brute-force multi-seam removal. -/
noncomputable def paperBruteMultiSeamFormula (n m : ℕ) (s' : ℝ) : ℝ :=
  (m : ℝ) * (3 : ℝ) ^ n * ((m : ℝ) - s' * (s' * (m : ℝ) - 1) / 2)

/-- Unfolding equation for `paperBruteMultiSeamFormula`. -/
theorem paperBruteMultiSeamFormula_def (n m : ℕ) (s' : ℝ) :
    paperBruteMultiSeamFormula n m s' =
      (m : ℝ) * (3 : ℝ) ^ n * ((m : ℝ) - s' * (s' * (m : ℝ) - 1) / 2) :=
  rfl

/-- For any positive width `0 < m` and `K ≤ m` with `K = s' * m`, the true brute-force multi-seam
cost equals `paperBruteMultiSeamFormula n m s'` if and only if `s' = 1` (i.e. all `m` columns are
removed). -/
theorem multiSeamCost_bruteSeamTime_eq_paperFormula_iff {n m K : ℕ} {s' : ℝ} (hm : 0 < m)
    (hK : K ≤ m) (hs' : (K : ℝ) = s' * (m : ℝ)) :
    multiSeamCost bruteSeamTime n m K = paperBruteMultiSeamFormula n m s' ↔ s' = 1 := by
  rw [multiSeamCost_bruteSeamTime_ratio hK hs', paperBruteMultiSeamFormula_def]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpow_ne : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hdiff :
      (m : ℝ) * (3 : ℝ) ^ n * (s' * (m : ℝ) - s' * (s' * (m : ℝ) - 1) / 2) -
          (m : ℝ) * (3 : ℝ) ^ n * ((m : ℝ) - s' * (s' * (m : ℝ) - 1) / 2) =
        (m : ℝ) ^ 2 * (3 : ℝ) ^ n * (s' - 1) := by
    ring
  rw [← sub_eq_zero, hdiff, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by omega : 2 ≠ 0),
    sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (not_or.mpr ⟨hm_ne, hpow_ne⟩), Or.inr⟩

/-- Concrete evaluation at `n = 2, m = 4, K = 2, s' = 1 / 2` (retaining `50%` width, as in
Section 5.1 of the source paper): the true brute-force 2-seam cost is `63`, whereas
`paperBruteMultiSeamFormula 2 4 (1 / 2)` evaluates to `135`. -/
theorem bruteMultiSeam_paper_formula_counterexample :
    multiSeamCost bruteSeamTime 2 4 2 = 63 ∧
      paperBruteMultiSeamFormula 2 4 (1 / 2) = 135 ∧
      multiSeamCost bruteSeamTime 2 4 2 ≠ paperBruteMultiSeamFormula 2 4 (1 / 2) := by
  have htrue : multiSeamCost bruteSeamTime 2 4 2 = 63 := by
    rw [multiSeamCost_bruteSeamTime_eq (by omega)]; norm_num
  have hpaper : paperBruteMultiSeamFormula 2 4 (1 / 2) = 135 := by
    rw [paperBruteMultiSeamFormula_def]; norm_num
  exact ⟨htrue, hpaper, by linarith⟩

/-- For any fixed fraction $s' \in (0, 1]$, removing $\lfloor s' m \rfloor$ vertical seams by
brute force has bivariate complexity $\Theta(m^2 \, 3^n)$. -/
theorem isTheta_multiSeamCost_bruteSeamTime {s' : ℝ} (hs₀ : 0 < s') (hs₁ : s' ≤ 1) :
    (fun p : ℕ × ℕ ↦ multiSeamCost bruteSeamTime p.1 p.2 ⌊s' * (p.2 : ℝ)⌋₊) =Θ[atTop]
      (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ 2 * (3 : ℝ) ^ p.1) := by
  refine isTheta_of_eventually_pos_bounds (c₁ := s' / 8) (c₂ := 1) (by positivity) ?_
  rw [eventually_atTop]
  refine ⟨(0, ⌈4 / s'⌉₊), fun p hp ↦ ?_⟩
  have hm : 4 / s' ≤ (p.2 : ℝ) := (Nat.le_ceil (4 / s')).trans (Nat.cast_le.mpr hp.2)
  have hg0 : 0 ≤ (p.2 : ℝ) ^ 2 * (3 : ℝ) ^ p.1 := by positivity
  have hlo :
      s' / 8 * ((p.2 : ℝ) ^ 2 * (3 : ℝ) ^ p.1) ≤
        multiSeamCost bruteSeamTime p.1 p.2 ⌊s' * (p.2 : ℝ)⌋₊ := by
    have h :=
      multiSeamCost_floor_lower_bound (T := bruteSeamTime) (n := p.1) hs₀ hs₁ hm
        (L := (p.2 : ℝ) / 2 * (3 : ℝ) ^ p.1) (by positivity)
        (fun w _ ↦ by rw [bruteSeamTime_eq]; positivity)
        (fun w _ hw ↦ by
          rw [bruteSeamTime_eq]
          exact mul_le_mul_of_nonneg_right hw (by positivity))
    linarith
  have hhi :
      multiSeamCost bruteSeamTime p.1 p.2 ⌊s' * (p.2 : ℝ)⌋₊ ≤
        1 * ((p.2 : ℝ) ^ 2 * (3 : ℝ) ^ p.1) := by
    have hKm : ⌊s' * (p.2 : ℝ)⌋₊ ≤ p.2 :=
      Nat.floor_le_of_le (by have := p.2.cast_nonneg (α := ℝ); nlinarith)
    have h :=
      multiSeamCost_le_col_mul (T := bruteSeamTime) (n := p.1) hKm
        (by rw [bruteSeamTime_eq]; positivity)
        (fun m' hm' ↦ by
          rw [bruteSeamTime_eq, bruteSeamTime_eq]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm') (by positivity))
    rw [bruteSeamTime_eq] at h
    linarith
  exact ⟨hg0, hlo, hhi⟩

/-- On square $n \times n$ grids, removing $\lfloor s' n \rfloor$ seams by brute force for a fixed
fraction $s' \in (0, 1]$ has complexity $\Theta(n^2 \, 3^n)$. -/
theorem isTheta_multiSeamCost_bruteSeamTime_diag {s' : ℝ} (hs₀ : 0 < s') (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost bruteSeamTime n n ⌊s' * (n : ℝ)⌋₊) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (3 : ℝ) ^ n) :=
  ⟨(isTheta_multiSeamCost_bruteSeamTime hs₀ hs₁).isBigO.comp_tendsto tendsto_diag_atTop,
    (isTheta_multiSeamCost_bruteSeamTime hs₀ hs₁).isBigO_symm.comp_tendsto tendsto_diag_atTop⟩

/-- On square $n \times n$ grids, removing $\lfloor s' n \rfloor$ seams by brute force for a fixed
fraction $s' \in (0, 1]$ satisfies $O(n^2 \, 3^n)$. -/
theorem isBigO_multiSeamCost_bruteSeamTime_diag {s' : ℝ} (hs₀ : 0 < s') (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost bruteSeamTime n n ⌊s' * (n : ℝ)⌋₊) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (3 : ℝ) ^ n) :=
  (isTheta_multiSeamCost_bruteSeamTime_diag hs₀ hs₁).isBigO

/-! ### 3. Greedy Seam Carving Time Complexity -/

/-- Row-iteration step count `R(n)` for greedy seam carving (`R(0) = 0` and
`R(n + 1) = R(n) + c`, where `c` is the per-row work of comparing three adjacent pixels). -/
def greedyRowTime (c : ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | n + 1 => greedyRowTime c n + c

/-- Base case `R(0) = 0` for the greedy row recurrence. -/
theorem greedyRowTime_zero (c : ℝ) : greedyRowTime c 0 = 0 := rfl

/-- Step equation `R(n + 1) = R(n) + c` for the greedy row recurrence. -/
theorem greedyRowTime_succ (c : ℝ) (n : ℕ) :
    greedyRowTime c (n + 1) = greedyRowTime c n + c := rfl

@[simp, grind =]
theorem greedyRowTime_eq (c : ℝ) (n : ℕ) : greedyRowTime c n = (n : ℝ) * c := by
  induction n with
  | zero => simp [greedyRowTime]
  | succ n ih => rw [greedyRowTime_succ, ih, Nat.cast_add, Nat.cast_one]; ring

/-- For any positive step cost `0 < c`, the greedy row recurrence satisfies `R(n) = Θ(n)`. -/
theorem isTheta_greedyRowTime {c : ℝ} (hc : 0 < c) :
    greedyRowTime c =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine isTheta_of_eventually_pos_bounds (c₁ := c) (c₂ := c) hc (Eventually.of_forall fun n ↦ ?_)
  exact ⟨n.cast_nonneg, by rw [greedyRowTime_eq]; linarith, by rw [greedyRowTime_eq]; linarith⟩

/-- Single-seam step count `T(n, m) = m + R(n)` for greedy seam carving on an `n × m` image. -/
def greedySeamTime (c : ℝ) (n m : ℕ) : ℝ := (m : ℝ) + greedyRowTime c n

/-- Unfolding equation for `greedySeamTime`. -/
theorem greedySeamTime_def (c : ℝ) (n m : ℕ) :
    greedySeamTime c n m = (m : ℝ) + greedyRowTime c n := rfl

@[simp, grind =]
theorem greedySeamTime_eq (c : ℝ) (n m : ℕ) :
    greedySeamTime c n m = (m : ℝ) + (n : ℝ) * c := by
  simp [greedySeamTime]

/-- For `0 < c`, single-seam greedy seam carving has bivariate complexity $\Theta(m + n)$. -/
theorem isTheta_greedySeamTime_add {c : ℝ} (hc : 0 < c) :
    (fun p : ℕ × ℕ ↦ greedySeamTime c p.1 p.2) =Θ[atTop]
      (fun p : ℕ × ℕ ↦ (p.2 : ℝ) + (p.1 : ℝ)) := by
  refine isTheta_of_eventually_pos_bounds (c₁ := min 1 c) (c₂ := max 1 c) (by positivity)
    (Eventually.of_forall fun p ↦ ?_)
  have hn : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.cast_nonneg
  have hm : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.cast_nonneg
  have hmin1 : min 1 c ≤ 1 := min_le_left 1 c
  have hminc : min 1 c ≤ c := min_le_right 1 c
  have hmax1 : 1 ≤ max 1 c := le_max_left 1 c
  have hmaxc : c ≤ max 1 c := le_max_right 1 c
  exact ⟨by positivity, by rw [greedySeamTime_eq]; nlinarith,
    by rw [greedySeamTime_eq]; nlinarith⟩

/-- For `0 < c`, single-seam greedy seam carving has bivariate complexity
$\Theta(\max(m, n))$. -/
theorem isTheta_greedySeamTime_max {c : ℝ} (hc : 0 < c) :
    (fun p : ℕ × ℕ ↦ greedySeamTime c p.1 p.2) =Θ[atTop]
      (fun p : ℕ × ℕ ↦ max (p.2 : ℝ) (p.1 : ℝ)) := by
  refine (isTheta_greedySeamTime_add hc).trans ?_
  refine isTheta_of_eventually_pos_bounds (c₁ := 1) (c₂ := 2) zero_lt_one
    (Eventually.of_forall fun p ↦ ?_)
  have hn : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.cast_nonneg
  have hm : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.cast_nonneg
  have hle1 : (p.2 : ℝ) ≤ max (p.2 : ℝ) (p.1 : ℝ) := le_max_left _ _
  have hle2 : (p.1 : ℝ) ≤ max (p.2 : ℝ) (p.1 : ℝ) := le_max_right _ _
  refine ⟨by positivity, ?_, by linarith⟩
  rcases max_choice (p.2 : ℝ) (p.1 : ℝ) with h | h <;> linarith

/-- For `0 < c`, single-seam greedy seam carving satisfies $T(n, m) = O(\max(m, n))$. -/
theorem isBigO_greedySeamTime_max {c : ℝ} (hc : 0 < c) :
    (fun p : ℕ × ℕ ↦ greedySeamTime c p.1 p.2) =O[atTop]
      (fun p : ℕ × ℕ ↦ max (p.2 : ℝ) (p.1 : ℝ)) :=
  (isTheta_greedySeamTime_max hc).isBigO

/-- On square $n \times n$ grids, single-seam greedy seam carving has linear complexity
$\Theta(n)$ for any `0 < c`. -/
theorem isTheta_greedySeamTime_diag {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ greedySeamTime c n n) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine isTheta_of_eventually_pos_bounds (c₁ := 1 + c) (c₂ := 1 + c) (by positivity)
    (Eventually.of_forall fun n ↦ ?_)
  exact ⟨n.cast_nonneg, by rw [greedySeamTime_eq]; linarith, by rw [greedySeamTime_eq]; linarith⟩

/-- On square $n \times n$ grids, single-seam greedy seam carving satisfies $O(n)$ for `0 < c`. -/
theorem isBigO_greedySeamTime_diag {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ greedySeamTime c n n) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  (isTheta_greedySeamTime_diag hc).isBigO

/-- Removing $\lfloor s' n \rfloor$ seams via the greedy algorithm on an $n \times n$ image for
`0 < c` and fixed $s' \in (0, 1]$ has quadratic complexity $\Theta(n^2)$. -/
theorem isTheta_multiSeamCost_greedy_diag {c s' : ℝ} (hc : 0 < c) (hs₀ : 0 < s')
    (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost (greedySeamTime c) n n ⌊s' * (n : ℝ)⌋₊) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine isTheta_of_eventually_pos_bounds (c₁ := s' / 4 * c) (c₂ := 1 + c) (by positivity) ?_
  rw [eventually_atTop]
  refine ⟨⌈4 / s'⌉₊, fun n hn ↦ ?_⟩
  have hm : 4 / s' ≤ (n : ℝ) := (Nat.le_ceil (4 / s')).trans (Nat.cast_le.mpr hn)
  have hlo :
      s' / 4 * c * (n : ℝ) ^ 2 ≤ multiSeamCost (greedySeamTime c) n n ⌊s' * (n : ℝ)⌋₊ := by
    have h :=
      multiSeamCost_floor_lower_bound (T := greedySeamTime c) (n := n) hs₀ hs₁ hm
        (L := (n : ℝ) * c) (by positivity)
        (fun w _ ↦ by rw [greedySeamTime_eq]; positivity)
        (fun w _ _ ↦ by rw [greedySeamTime_eq]; linarith [w.cast_nonneg (α := ℝ)])
    linarith
  have hhi :
      multiSeamCost (greedySeamTime c) n n ⌊s' * (n : ℝ)⌋₊ ≤ (1 + c) * (n : ℝ) ^ 2 := by
    have hKn : ⌊s' * (n : ℝ)⌋₊ ≤ n :=
      Nat.floor_le_of_le (by have := n.cast_nonneg (α := ℝ); nlinarith)
    have h :=
      multiSeamCost_le_col_mul (T := greedySeamTime c) (n := n) hKn
        (by rw [greedySeamTime_eq]; positivity)
        (fun m' hm' ↦ by
          rw [greedySeamTime_eq, greedySeamTime_eq]
          linarith [Nat.cast_le (α := ℝ).mpr hm'])
    rw [greedySeamTime_eq] at h
    linarith
  exact ⟨by positivity, hlo, hhi⟩

/-- Removing $\lfloor s' n \rfloor$ seams via the greedy algorithm on an $n \times n$ image for
`0 < c` and fixed $s' \in (0, 1]$ satisfies $O(n^2)$. -/
theorem isBigO_multiSeamCost_greedy_diag {c s' : ℝ} (hc : 0 < c) (hs₀ : 0 < s')
    (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost (greedySeamTime c) n n ⌊s' * (n : ℝ)⌋₊) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  (isTheta_multiSeamCost_greedy_diag hc hs₀ hs₁).isBigO

/-! ### 4. Dynamic Programming Time Complexity -/

/-- Single-seam dynamic programming step count `T(n, m) = n * m * c + m + n` on an `n × m` image,
combining `n * m * c` table-fill work, `m` bottom-row comparisons, and `n` backtracking steps. -/
def dpSeamTime (c : ℝ) (n m : ℕ) : ℝ := (n : ℝ) * (m : ℝ) * c + (m : ℝ) + (n : ℝ)

/-- Unfolding equation for `dpSeamTime`. -/
theorem dpSeamTime_def (c : ℝ) (n m : ℕ) :
    dpSeamTime c n m = (n : ℝ) * (m : ℝ) * c + (m : ℝ) + (n : ℝ) := rfl

/-- For `0 < c`, `dpSeamTime` satisfies $\Theta(n m + m + n)$ on $\mathbb{N} \times \mathbb{N}$. -/
theorem isTheta_dpSeamTime_sum {c : ℝ} (hc : 0 < c) :
    (fun p : ℕ × ℕ ↦ dpSeamTime c p.1 p.2) =Θ[atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) + (p.1 : ℝ)) := by
  refine isTheta_of_eventually_pos_bounds (c₁ := min 1 c) (c₂ := max 1 c) (by positivity)
    (Eventually.of_forall fun p ↦ ?_)
  have hnm : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by positivity
  have hm : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.cast_nonneg
  have hn : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.cast_nonneg
  have hmin1 : min 1 c ≤ 1 := min_le_left 1 c
  have hminc : min 1 c ≤ c := min_le_right 1 c
  have hmax1 : 1 ≤ max 1 c := le_max_left 1 c
  have hmaxc : c ≤ max 1 c := le_max_right 1 c
  exact ⟨by positivity, by rw [dpSeamTime_def]; nlinarith, by rw [dpSeamTime_def]; nlinarith⟩

/-- For `0 < c`, `dpSeamTime` satisfies $O(n m + m + n)$ on $\mathbb{N} \times \mathbb{N}$. -/
theorem isBigO_dpSeamTime_sum {c : ℝ} (hc : 0 < c) :
    (fun p : ℕ × ℕ ↦ dpSeamTime c p.1 p.2) =O[atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) + (p.1 : ℝ)) :=
  (isTheta_dpSeamTime_sum hc).isBigO

/-- Along `Filter.atTop` on $\mathbb{N} \times \mathbb{N}$ (where both dimensions grow large),
single-seam dynamic programming has complexity $\Theta(n m)$ for `0 < c`. -/
theorem isTheta_dpSeamTime {c : ℝ} (hc : 0 < c) :
    (fun p : ℕ × ℕ ↦ dpSeamTime c p.1 p.2) =Θ[atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ)) := by
  refine isTheta_of_eventually_pos_bounds (c₁ := c) (c₂ := c + 2) hc ?_
  rw [eventually_atTop]
  refine ⟨(1, 1), fun p ⟨hp1, hp2⟩ ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (p.1 : ℝ) := Nat.one_le_cast.mpr hp1
  have hm1 : (1 : ℝ) ≤ (p.2 : ℝ) := Nat.one_le_cast.mpr hp2
  refine ⟨by positivity, ?_, ?_⟩
  · rw [dpSeamTime_def]
    linarith
  · rw [dpSeamTime_def]
    nlinarith

/-- Along `Filter.atTop` on $\mathbb{N} \times \mathbb{N}$, single-seam dynamic programming
satisfies $T(n, m) = O(n m)$ for `0 < c`. -/
theorem isBigO_dpSeamTime {c : ℝ} (hc : 0 < c) :
    (fun p : ℕ × ℕ ↦ dpSeamTime c p.1 p.2) =O[atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ)) :=
  (isTheta_dpSeamTime hc).isBigO

/-- On square $n \times n$ grids, single-seam dynamic programming has quadratic complexity
$\Theta(n^2)$ for `0 < c`. -/
theorem isTheta_dpSeamTime_diag {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ dpSeamTime c n n) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have h := isTheta_dpSeamTime hc
  refine ⟨(h.isBigO.comp_tendsto tendsto_diag_atTop).trans_eventuallyEq ?_,
    EventuallyEq.trans_isBigO ?_ (h.isBigO_symm.comp_tendsto tendsto_diag_atTop)⟩
  · exact Eventually.of_forall fun n ↦ by simp [sq]
  · exact Eventually.of_forall fun n ↦ by simp [sq]

/-- On square $n \times n$ grids, single-seam dynamic programming satisfies $O(n^2)$ for `0 < c`. -/
theorem isBigO_dpSeamTime_diag {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ dpSeamTime c n n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  (isTheta_dpSeamTime_diag hc).isBigO

/-- Removing $\lfloor s' n \rfloor$ seams via dynamic programming on an $n \times n$ image for
`0 < c` and fixed $s' \in (0, 1]$ has cubic complexity $\Theta(n^3)$. -/
theorem isTheta_multiSeamCost_dp_diag {c s' : ℝ} (hc : 0 < c) (hs₀ : 0 < s') (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost (dpSeamTime c) n n ⌊s' * (n : ℝ)⌋₊) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  refine isTheta_of_eventually_pos_bounds (c₁ := s' * c / 8) (c₂ := c + 2) (by positivity) ?_
  rw [eventually_atTop]
  refine ⟨max 1 ⌈4 / s'⌉₊, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr ((le_max_left _ _).trans hn)
  have hm : 4 / s' ≤ (n : ℝ) :=
    (Nat.le_ceil (4 / s')).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hlo :
      s' * c / 8 * (n : ℝ) ^ 3 ≤ multiSeamCost (dpSeamTime c) n n ⌊s' * (n : ℝ)⌋₊ := by
    have h :=
      multiSeamCost_floor_lower_bound (T := dpSeamTime c) (n := n) hs₀ hs₁ hm
        (L := c / 2 * (n : ℝ) ^ 2) (by positivity)
        (fun w _ ↦ by rw [dpSeamTime_def]; positivity)
        (fun w _ hw ↦ by
          rw [dpSeamTime_def]
          have hw0 : (0 : ℝ) ≤ (w : ℝ) := w.cast_nonneg
          have hmul : (n : ℝ) * c * ((n : ℝ) / 2) ≤ (n : ℝ) * c * (w : ℝ) :=
            mul_le_mul_of_nonneg_left hw (by positivity)
          have hid1 : (n : ℝ) * c * ((n : ℝ) / 2) = c / 2 * (n : ℝ) ^ 2 := by ring
          have hid2 : (n : ℝ) * c * (w : ℝ) = (n : ℝ) * (w : ℝ) * c := by ring
          linarith)
    linarith
  have hhi :
      multiSeamCost (dpSeamTime c) n n ⌊s' * (n : ℝ)⌋₊ ≤ (c + 2) * (n : ℝ) ^ 3 := by
    have hKn : ⌊s' * (n : ℝ)⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
    have h :=
      multiSeamCost_le_col_mul (T := dpSeamTime c) (n := n) hKn
        (by rw [dpSeamTime_def]; positivity)
        (fun m' hm' ↦ by
          rw [dpSeamTime_def, dpSeamTime_def]
          have hm'_le : (m' : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm'
          have hmul : (n : ℝ) * (m' : ℝ) * c ≤ (n : ℝ) * (n : ℝ) * c :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm'_le n.cast_nonneg) hc.le
          linarith)
    rw [dpSeamTime_def] at h
    have hexp :
        (n : ℝ) * ((n : ℝ) * (n : ℝ) * c + (n : ℝ) + (n : ℝ)) =
          c * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 := by ring
    have h23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
      have h3 : (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * (n : ℝ) := by ring
      nlinarith
    linarith
  exact ⟨by positivity, hlo, hhi⟩

/-- Removing $\lfloor s' n \rfloor$ seams via dynamic programming on an $n \times n$ image for
`0 < c` and fixed $s' \in (0, 1]$ satisfies $O(n^3)$. -/
theorem isBigO_multiSeamCost_dp_diag {c s' : ℝ} (hc : 0 < c) (hs₀ : 0 < s') (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost (dpSeamTime c) n n ⌊s' * (n : ℝ)⌋₊) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3) :=
  (isTheta_multiSeamCost_dp_diag hc hs₀ hs₁).isBigO

/-! ### 5. Parallel (GPU) Dynamic Programming Complexity and Bivariate Discrepancy -/

/-- Single-seam GPU-parallelized dynamic programming step count `T(n, m) = n * c + n + m`,
reflecting `n` parallelized row updates of cost `c`, `m` comparisons to select the minimum entry
of the bottom row, and `n` backtracking steps. -/
def gpuSeamTime (c : ℝ) (n m : ℕ) : ℝ := (n : ℝ) * c + (n : ℝ) + (m : ℝ)

/-- Unfolding equation for `gpuSeamTime`. -/
theorem gpuSeamTime_def (c : ℝ) (n m : ℕ) :
    gpuSeamTime c n m = (n : ℝ) * c + (n : ℝ) + (m : ℝ) := rfl

/-- Sharp bivariate asymptotic characterization of `gpuSeamTime`: for `0 < c`,
`gpuSeamTime c n m = Θ(n + m)` on $\mathbb{N} \times \mathbb{N}$. -/
theorem isTheta_gpuSeamTime {c : ℝ} (hc : 0 < c) :
    (fun p : ℕ × ℕ ↦ gpuSeamTime c p.1 p.2) =Θ[atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ)) := by
  refine isTheta_of_eventually_pos_bounds (c₁ := 1) (c₂ := c + 1) zero_lt_one
    (Eventually.of_forall fun p ↦ ?_)
  have hn : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.cast_nonneg
  have hm : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.cast_nonneg
  exact ⟨by positivity, by rw [gpuSeamTime_def]; nlinarith, by rw [gpuSeamTime_def]; nlinarith⟩

/-- Explicit parabolic-width witness refuting $O(n)$ growth without an aspect-ratio bound: for any
`0 ≤ c`, along $(n, m) = (k, k^2)$ the cost `gpuSeamTime c k (k ^ 2)` is not $O(k)$. -/
theorem not_isBigO_gpuSeamTime_sq {c : ℝ} (hc : 0 ≤ c) :
    ¬ ((fun k : ℕ ↦ gpuSeamTime c k (k ^ 2)) =O[atTop] (fun k : ℕ ↦ (k : ℝ))) := by
  intro h
  rw [isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  rw [eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  set k : ℕ := max N (⌈C⌉₊ + 1)
  have hkN : N ≤ k := le_max_left _ _
  have hkC_nat : ⌈C⌉₊ + 1 ≤ k := le_max_right _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := by omega
    exact Nat.cast_pos.mpr this
  have hCk : C < (k : ℝ) := by
    calc
      C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      _ < (⌈C⌉₊ : ℝ) + 1 := lt_add_one _
      _ ≤ (k : ℝ) := by exact_mod_cast hkC_nat
  have hbound := hN k hkN
  have hgpu_nonneg : 0 ≤ gpuSeamTime c k (k ^ 2) := by
    rw [gpuSeamTime_def]
    positivity
  rw [Real.norm_of_nonneg hgpu_nonneg, Real.norm_of_nonneg hk_pos.le] at hbound
  have hsq_le : (k : ℝ) ^ 2 ≤ gpuSeamTime c k (k ^ 2) := by
    rw [gpuSeamTime_def, Nat.cast_pow]
    nlinarith
  nlinarith

/-- Bivariate refutation of unrestricted $T(n, m) = O(n)$ for `gpuSeamTime`: for any `0 ≤ c`,
`(n, m) ↦ gpuSeamTime c n m` is not $O(n)$ along `Filter.atTop` on
$\mathbb{N} \times \mathbb{N}$. -/
theorem not_isBigO_gpuSeamTime_fst {c : ℝ} (hc : 0 ≤ c) :
    ¬ ((fun p : ℕ × ℕ ↦ gpuSeamTime c p.1 p.2) =O[atTop] (fun p : ℕ × ℕ ↦ (p.1 : ℝ))) := by
  intro h
  have hsq_tendsto : Tendsto (fun k : ℕ ↦ (k, k ^ 2)) atTop atTop := by
    rw [tendsto_atTop]
    intro ⟨a, b⟩
    rw [eventually_atTop]
    exact ⟨max a b, fun k hk ↦
      ⟨(le_max_left a b).trans hk,
        ((le_max_right a b).trans hk).trans (Nat.le_self_pow (by omega) k)⟩⟩
  exact not_isBigO_gpuSeamTime_sq hc (h.comp_tendsto hsq_tendsto)

/-- Repaired linear-time complexity for parallel GPU seam carving under bounded aspect ratio:
along any filter `l`, if the column count satisfies `col = O[l](row)` and `0 < c`, then
`gpuSeamTime c (row x) (col x) = Θ[l](row x)`. -/
theorem isTheta_gpuSeamTime_of_col_isBigO_row {α : Type*} {l : Filter α} {c : ℝ}
    {row col : α → ℕ} (hc : 0 < c) (hcol : (fun x ↦ (col x : ℝ)) =O[l] (fun x ↦ (row x : ℝ))) :
    (fun x ↦ gpuSeamTime c (row x) (col x)) =Θ[l] (fun x ↦ (row x : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hrow : (fun x ↦ (row x : ℝ) * (c + 1)) =O[l] (fun x ↦ (row x : ℝ)) := by
      simpa only [mul_comm _ (c + 1)] using
        (isBigO_refl (fun x ↦ (row x : ℝ)) l).const_mul_left (c + 1)
    refine (hrow.add hcol).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [gpuSeamTime_def]
    ring
  · refine IsBigO.of_bound c⁻¹ (Eventually.of_forall fun x ↦ ?_)
    have hr0 : (0 : ℝ) ≤ (row x : ℝ) := (row x).cast_nonneg
    have hc0 : (0 : ℝ) ≤ (col x : ℝ) := (col x).cast_nonneg
    have hgpu0 : 0 ≤ gpuSeamTime c (row x) (col x) := by rw [gpuSeamTime_def]; positivity
    rw [Real.norm_of_nonneg hr0, Real.norm_of_nonneg hgpu0]
    refine (le_inv_mul_iff₀ hc).mpr ?_
    rw [gpuSeamTime_def]
    linarith

/-- Under bounded aspect ratio `col = O[l](row)` and `0 < c`, parallel GPU seam carving satisfies
`gpuSeamTime c (row x) (col x) = O[l](row x)`. -/
theorem isBigO_gpuSeamTime_of_col_isBigO_row {α : Type*} {l : Filter α} {c : ℝ}
    {row col : α → ℕ} (hc : 0 < c) (hcol : (fun x ↦ (col x : ℝ)) =O[l] (fun x ↦ (row x : ℝ))) :
    (fun x ↦ gpuSeamTime c (row x) (col x)) =O[l] (fun x ↦ (row x : ℝ)) :=
  (isTheta_gpuSeamTime_of_col_isBigO_row hc hcol).isBigO

/-- On square $n \times n$ grids, single-seam GPU seam carving has linear complexity $\Theta(n)$
for `0 < c`. -/
theorem isTheta_gpuSeamTime_diag {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ gpuSeamTime c n n) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  isTheta_gpuSeamTime_of_col_isBigO_row hc (isBigO_refl _ _)

/-- On square $n \times n$ grids, single-seam GPU seam carving satisfies $O(n)$ for `0 < c`. -/
theorem isBigO_gpuSeamTime_diag {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ gpuSeamTime c n n) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  (isTheta_gpuSeamTime_diag hc).isBigO

/-- Removing $\lfloor s' n \rfloor$ seams via the GPU-parallelized dynamic algorithm on an
$n \times n$ image for `0 < c` and fixed $s' \in (0, 1]$ has quadratic complexity $\Theta(n^2)$. -/
theorem isTheta_multiSeamCost_gpu_diag {c s' : ℝ} (hc : 0 < c) (hs₀ : 0 < s') (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost (gpuSeamTime c) n n ⌊s' * (n : ℝ)⌋₊) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine isTheta_of_eventually_pos_bounds (c₁ := s' / 4 * (c + 1)) (c₂ := c + 2) (by positivity) ?_
  rw [eventually_atTop]
  refine ⟨⌈4 / s'⌉₊, fun n hn ↦ ?_⟩
  have hm : 4 / s' ≤ (n : ℝ) := (Nat.le_ceil (4 / s')).trans (Nat.cast_le.mpr hn)
  have hlo :
      s' / 4 * (c + 1) * (n : ℝ) ^ 2 ≤
        multiSeamCost (gpuSeamTime c) n n ⌊s' * (n : ℝ)⌋₊ := by
    have h :=
      multiSeamCost_floor_lower_bound (T := gpuSeamTime c) (n := n) hs₀ hs₁ hm
        (L := (c + 1) * (n : ℝ)) (by positivity)
        (fun w _ ↦ by rw [gpuSeamTime_def]; positivity)
        (fun w _ _ ↦ by rw [gpuSeamTime_def]; linarith [w.cast_nonneg (α := ℝ)])
    linarith
  have hhi :
      multiSeamCost (gpuSeamTime c) n n ⌊s' * (n : ℝ)⌋₊ ≤ (c + 2) * (n : ℝ) ^ 2 := by
    have hKn : ⌊s' * (n : ℝ)⌋₊ ≤ n :=
      Nat.floor_le_of_le (by have := n.cast_nonneg (α := ℝ); nlinarith)
    have h :=
      multiSeamCost_le_col_mul (T := gpuSeamTime c) (n := n) hKn
        (by rw [gpuSeamTime_def]; positivity)
        (fun m' hm' ↦ by
          rw [gpuSeamTime_def, gpuSeamTime_def]
          linarith [Nat.cast_le (α := ℝ).mpr hm'])
    rw [gpuSeamTime_def] at h
    linarith
  exact ⟨by positivity, hlo, hhi⟩

/-- Removing $\lfloor s' n \rfloor$ seams via the GPU-parallelized dynamic algorithm on an
$n \times n$ image for `0 < c` and fixed $s' \in (0, 1]$ satisfies $O(n^2)$. -/
theorem isBigO_multiSeamCost_gpu_diag {c s' : ℝ} (hc : 0 < c) (hs₀ : 0 < s') (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost (gpuSeamTime c) n n ⌊s' * (n : ℝ)⌋₊) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  (isTheta_multiSeamCost_gpu_diag hc hs₀ hs₁).isBigO

/-! ### 6. Cross-Paradigm Asymptotic Hierarchy -/

private theorem natCast_pow_succ_isLittleO (d : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ d) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d + 1)) := by
  rw [isLittleO_iff]
  intro ε hε
  rw [eventually_atTop]
  refine ⟨⌈ε⁻¹⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn_inv : ε⁻¹ ≤ (n : ℝ) := by
    calc
      ε⁻¹ ≤ (⌈ε⁻¹⌉₊ : ℝ) := Nat.le_ceil ε⁻¹
      _ ≤ (n : ℝ) := by exact_mod_cast (Nat.le_succ ⌈ε⁻¹⌉₊).trans hn
  have h1 : (1 : ℝ) ≤ ε * (n : ℝ) := (inv_le_iff_one_le_mul₀' hε).mp hn_inv
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
  have hd0 : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
  nlinarith

private theorem natCast_sq_le_three_pow : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | n + 3 => by
    have ih := natCast_sq_le_three_pow (n + 2)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := n.cast_nonneg
    have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    have hstep : ((n + 3 : ℕ) : ℝ) ^ 2 ≤ 3 * ((n + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    calc
      ((n + 3 : ℕ) : ℝ) ^ 2 ≤ 3 * ((n + 2 : ℕ) : ℝ) ^ 2 := hstep
      _ ≤ 3 * (3 : ℝ) ^ (n + 2) := by linarith
      _ = (3 : ℝ) ^ (n + 3) := by ring

private theorem natCast_pow_two_isLittleO_mul_three_pow :
    (fun n : ℕ ↦ (n : ℝ) ^ 2) =o[atTop] (fun n : ℕ ↦ (n : ℝ) * (3 : ℝ) ^ n) := by
  rw [isLittleO_iff]
  intro ε hε
  rw [eventually_atTop]
  refine ⟨⌈ε⁻¹⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn_inv : ε⁻¹ ≤ (n : ℝ) := by
    calc
      ε⁻¹ ≤ (⌈ε⁻¹⌉₊ : ℝ) := Nat.le_ceil ε⁻¹
      _ ≤ (n : ℝ) := by exact_mod_cast (Nat.le_succ ⌈ε⁻¹⌉₊).trans hn
  have h1 : (1 : ℝ) ≤ ε * (n : ℝ) := (inv_le_iff_one_le_mul₀' hε).mp hn_inv
  have h3 : (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ n := natCast_sq_le_three_pow n
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have step1 : (n : ℝ) ^ 2 ≤ ε * (n : ℝ) * (n : ℝ) ^ 2 := by nlinarith
  have step2 : ε * (n : ℝ) * (n : ℝ) ^ 2 ≤ ε * ((n : ℝ) * (3 : ℝ) ^ n) := by
    have hεn : 0 ≤ ε * (n : ℝ) := by positivity
    nlinarith
  exact step1.trans step2

/-- On square $n \times n$ grids with `0 < c`, single-seam greedy seam carving is asymptotically
strictly faster than dynamic programming: `greedySeamTime c n n = o(dpSeamTime c n n)`. -/
theorem isLittleO_greedy_dp_diag {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ greedySeamTime c n n) =o[atTop] (fun n : ℕ ↦ dpSeamTime c n n) := by
  rw [(isTheta_greedySeamTime_diag hc).isLittleO_congr_left,
    (isTheta_dpSeamTime_diag hc).isLittleO_congr_right]
  simpa only [pow_one] using natCast_pow_succ_isLittleO 1

/-- On square $n \times n$ grids with `0 < c`, single-seam GPU-parallelized dynamic programming is
asymptotically strictly faster than sequential dynamic programming:
`gpuSeamTime c n n = o(dpSeamTime c n n)`. -/
theorem isLittleO_gpu_dp_diag {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ gpuSeamTime c n n) =o[atTop] (fun n : ℕ ↦ dpSeamTime c n n) := by
  rw [(isTheta_gpuSeamTime_diag hc).isLittleO_congr_left,
    (isTheta_dpSeamTime_diag hc).isLittleO_congr_right]
  simpa only [pow_one] using natCast_pow_succ_isLittleO 1

/-- On square $n \times n$ grids with `0 < c`, single-seam dynamic programming is asymptotically
strictly faster than brute-force search: `dpSeamTime c n n = o(bruteSeamTime n n)`. -/
theorem isLittleO_dp_brute_diag {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ dpSeamTime c n n) =o[atTop] (fun n : ℕ ↦ bruteSeamTime n n) := by
  rw [(isTheta_dpSeamTime_diag hc).isLittleO_congr_left,
    isTheta_bruteSeamTime_diag.isLittleO_congr_right]
  exact natCast_pow_two_isLittleO_mul_three_pow

/-- Multi-seam strict asymptotic separation between greedy seam carving ($\Theta(n^2)$) and
dynamic programming ($\Theta(n^3)$) on $n \times n$ grids for `0 < c` and $s' \in (0, 1]$. -/
theorem isLittleO_multiSeamCost_greedy_dp_diag {c s' : ℝ} (hc : 0 < c) (hs₀ : 0 < s')
    (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost (greedySeamTime c) n n ⌊s' * (n : ℝ)⌋₊) =o[atTop]
      (fun n : ℕ ↦ multiSeamCost (dpSeamTime c) n n ⌊s' * (n : ℝ)⌋₊) := by
  rw [(isTheta_multiSeamCost_greedy_diag hc hs₀ hs₁).isLittleO_congr_left,
    (isTheta_multiSeamCost_dp_diag hc hs₀ hs₁).isLittleO_congr_right]
  exact natCast_pow_succ_isLittleO 2

/-- Multi-seam strict asymptotic separation between GPU-parallelized dynamic programming
($\Theta(n^2)$) and sequential dynamic programming ($\Theta(n^3)$) on $n \times n$ grids for
`0 < c` and $s' \in (0, 1]$. -/
theorem isLittleO_multiSeamCost_gpu_dp_diag {c s' : ℝ} (hc : 0 < c) (hs₀ : 0 < s')
    (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost (gpuSeamTime c) n n ⌊s' * (n : ℝ)⌋₊) =o[atTop]
      (fun n : ℕ ↦ multiSeamCost (dpSeamTime c) n n ⌊s' * (n : ℝ)⌋₊) := by
  rw [(isTheta_multiSeamCost_gpu_diag hc hs₀ hs₁).isLittleO_congr_left,
    (isTheta_multiSeamCost_dp_diag hc hs₀ hs₁).isLittleO_congr_right]
  exact natCast_pow_succ_isLittleO 2

/-- Multi-seam strict asymptotic separation between dynamic programming ($\Theta(n^3)$) and
brute-force search ($\Theta(n^2 3^n)$) on $n \times n$ grids for `0 < c` and $s' \in (0, 1]$. -/
theorem isLittleO_multiSeamCost_dp_brute_diag {c s' : ℝ} (hc : 0 < c) (hs₀ : 0 < s')
    (hs₁ : s' ≤ 1) :
    (fun n : ℕ ↦ multiSeamCost (dpSeamTime c) n n ⌊s' * (n : ℝ)⌋₊) =o[atTop]
      (fun n : ℕ ↦ multiSeamCost bruteSeamTime n n ⌊s' * (n : ℝ)⌋₊) := by
  rw [(isTheta_multiSeamCost_dp_diag hc hs₀ hs₁).isLittleO_congr_left,
    (isTheta_multiSeamCost_bruteSeamTime_diag hs₀ hs₁).isLittleO_congr_right]
  refine ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO
    natCast_pow_two_isLittleO_mul_three_pow).congr'
    (Eventually.of_forall fun n ↦ by ring) (Eventually.of_forall fun n ↦ by ring)

end SeamCarving

end Papers.arxiv_2410_21207
