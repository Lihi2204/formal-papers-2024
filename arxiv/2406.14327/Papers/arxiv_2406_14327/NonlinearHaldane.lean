module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Kumar Roy, "Application of
   Haldane's statistical correlation theory in classical systems", arXiv:2406.14327 (v3),
   https://arxiv.org/abs/2406.14327v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14327.Defs

/-!
# Non-Linear Haldane Statistical Correlation Theory

Formalization of the Section 1 background identities and Section 2 zero-moment reduction of
state-resolved non-linear Haldane statistical correlation theory from Projesh Kumar Roy,
*Application of Haldane's statistical correlation theory in classical systems*
(`arXiv:2406.14327v3`, `CFES_part2.tex`, lines 40–116).

## Main declarations

- `Papers.arxiv_2406_14327.equalAPriori_sum_eq`: recovery of total level population
  $\sum_k n_{jk} = n_j$ from equal-a-priori state occupation.
- `Papers.arxiv_2406_14327.equalAPriori_centralMoment_eq_zero`: vanishing of all deviation
  functionals $\sigma_m = 0$ under equal-a-priori occupation (`eqn:std_dev`).
- `Papers.arxiv_2406_14327.equalAPriori_sum_pow_eq`,
  `Papers.arxiv_2406_14327.equalAPriori_sum_zpow_eq`, and
  `Papers.arxiv_2406_14327.equalAPriori_sum_rpow_eq`: equal-a-priori power-sum identities
  $\sum_k n_{jk}^m = n_j^m / g_j^{m - 1}$ for natural, integer, and real exponents
  (`eqn:std_dev_summand`).
- `Papers.arxiv_2406_14327.centralMoment_eq_zero_iff`: equivalence between $\sigma_m = 0$ and
  the power-sum reduction formula (`eqn:std_dev` $\leftrightarrow$ `eqn:std_dev_summand`).
- `Papers.arxiv_2406_14327.stateResolvedDegeneracy_eq_nonlinearHaldane`: reduction of
  state-resolved non-linear Haldane degeneracy (`eqn:nonlinear_haldane`) to level-averaged
  effective degeneracy (`eqn:nonlinear_haldane_modified`).
- `Papers.arxiv_2406_14327.nonlinearHaldaneDegeneracy_one`: recovery of linear Haldane
  degeneracy (`eqn:haldane`) at $m = 1$.
- `Papers.arxiv_2406_14327.nonlinearHaldaneDegeneracy_le_linear`: maximal correlation
  reduction property at $m = 1$ for repulsive couplings $\gamma_{ij} \ge 0$ and physical
  occupancies $0 \le n_j \le g_j$.
- `Papers.arxiv_2406_14327.cfesConstraint_zero`,
  `Papers.arxiv_2406_14327.cfesConstraint_eq_sum_pow_ratio`,
  `Papers.arxiv_2406_14327.cfesConstraint_eq_sum_rpow_ratio`,
  `Papers.arxiv_2406_14327.beMbEntropyBridge_sub_sMB`, and
  `Papers.arxiv_2406_14327.beMbEntropyBridge_cfesConstraint`: $S_0 = \sum_i g_i$,
  normalized-occupation-ratio forms of $S_a$ (`eqn:constraint`), and the Bose-Einstein to
  Maxwell-Boltzmann entropy bridge (`CFES_part2.tex`, line 72).

## Source correspondence

- `equalAPriori_sum_eq`: `CFES_part2.tex`, line 94 ($p(n_{jk}) \equiv n_j / g_j$).
- `equalAPriori_centralMoment_eq_zero`: `CFES_part2.tex`, `eqn:std_dev` (lines 97–99).
- `equalAPriori_sum_pow_eq`, `equalAPriori_sum_zpow_eq`, `equalAPriori_sum_rpow_eq`:
  `CFES_part2.tex`, `eqn:std_dev_summand` (lines 104–108).
- `stateResolvedDegeneracy_eq_nonlinearHaldane`: `CFES_part2.tex`, `eqn:nonlinear_haldane`
  to `eqn:nonlinear_haldane_modified` (lines 90–113).
- `nonlinearHaldaneDegeneracy_one` and `nonlinearHaldaneDegeneracy_le_linear`:
  `CFES_part2.tex`, line 115.
- `cfesConstraint_zero`, `cfesConstraint_eq_sum_pow_ratio`, `cfesConstraint_eq_sum_rpow_ratio`,
  `beMbEntropyBridge_sub_sMB`, `beMbEntropyBridge_cfesConstraint`: `CFES_part2.tex`,
  `eqn:constraint` (line 56) and line 72.

## Formalization Notes

See `README.md#formalization-notes` for discrepancies regarding the central-moment name in
`eqn:std_dev` ($m \ge 3$), the integer-$m$ necessity claim (lines 108, 175), and the unstated
dilute/repulsive hypotheses in line 115.
-/

public section

namespace Papers.arxiv_2406_14327

open scoped BigOperators

section ZeroMomentTheorem

/-- Under the equal-a-priori occupation condition $n_{jk} = n_j / g_j$ on a level with positive
degeneracy $g_j > 0$, summing the state-resolved occupations recovers the total level population
$\sum_k n_{jk} = n_j$ (`sect:zero_moment_theorem`, line 94). -/
theorem equalAPriori_sum_eq {ι : Type*} {gDeg : ι → ℕ} {n : ι → ℝ}
    {nState : ∀ j : ι, Fin (gDeg j) → ℝ} (h : IsEqualAPriori gDeg n nState)
    {j : ι} (hg : 0 < gDeg j) :
    ∑ k : Fin (gDeg j), nState j k = n j := by
  simp only [isEqualAPriori_iff] at h
  simp only [h j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ (n j) (Nat.cast_ne_zero.mpr hg.ne')

/-- Zero-moment theorem (`eqn:std_dev`): under equal-a-priori state occupation
$n_{jk} = n_j / g_j$ on a level with positive degeneracy $g_j > 0$, every $m$-th deviation
functional $\sigma_m$ vanishes identically for all $m \in \mathbb{N}$. -/
theorem equalAPriori_centralMoment_eq_zero {ι : Type*} {gDeg : ι → ℕ} {n : ι → ℝ}
    {nState : ∀ j : ι, Fin (gDeg j) → ℝ} (h : IsEqualAPriori gDeg n nState)
    {j : ι} (hg : 0 < gDeg j) (m : ℕ) :
    centralMoment (nState j) m = 0 := by
  have hg0 : (gDeg j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hsum : ∑ k : Fin (gDeg j), nState j k = n j := equalAPriori_sum_eq h hg
  simp only [isEqualAPriori_iff] at h
  rw [centralMoment_apply, hsum]
  simp only [h j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hg0, sub_self]

/-- Equal-a-priori power-sum identity (`eqn:std_dev_summand`): for $m \ge 1$ and $g_j > 0$,
uniform state occupation $n_{jk} = n_j / g_j$ implies
$\sum_k n_{jk}^m = n_j^m / g_j^{m - 1}$. -/
theorem equalAPriori_sum_pow_eq {ι : Type*} {gDeg : ι → ℕ} {n : ι → ℝ}
    {nState : ∀ j : ι, Fin (gDeg j) → ℝ} (h : IsEqualAPriori gDeg n nState)
    {j : ι} (hg : 0 < gDeg j) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k : Fin (gDeg j), nState j k ^ m = n j ^ m / (gDeg j : ℝ) ^ ((m : ℤ) - 1) := by
  have hg0 : (gDeg j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  simp only [isEqualAPriori_iff] at h
  simp only [h j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  push_cast
  rw [add_sub_cancel_right, zpow_natCast, pow_succ]
  field_simp [hg0]
  ring

/-- Integer-exponent extension of the equal-a-priori power-sum identity (`eqn:std_dev_summand`,
line 108): for any $m \in \mathbb{Z}$, $g_j > 0$, and $n_j \ne 0$ when $m \le 0$, uniform state
occupation $n_{jk} = n_j / g_j$ implies $\sum_k n_{jk}^m = n_j^m / g_j^{m - 1}$. -/
theorem equalAPriori_sum_zpow_eq {ι : Type*} {gDeg : ι → ℕ} {n : ι → ℝ}
    {nState : ∀ j : ι, Fin (gDeg j) → ℝ} (h : IsEqualAPriori gDeg n nState)
    {j : ι} (hg : 0 < gDeg j) (m : ℤ) (hn : 1 ≤ m ∨ n j ≠ 0) :
    ∑ k : Fin (gDeg j), nState j k ^ m = n j ^ m / (gDeg j : ℝ) ^ (m - 1) := by
  have hg0 : (gDeg j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  simp only [isEqualAPriori_iff] at h
  rcases hn with hm | hn0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hk : 1 ≤ k := by omega
    have hnat := equalAPriori_sum_pow_eq (isEqualAPriori_iff gDeg n nState |>.mpr h) hg hk
    simpa only [zpow_natCast] using hnat
  · simp only [h j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_zpow]
    rw [zpow_sub_one₀ hg0 m]
    field_simp [hg0, zpow_ne_zero m hn0]

/-- Real-exponent extension of the equal-a-priori power-sum identity (`eqn:std_dev_summand`,
line 108): for any $r \in \mathbb{R}$, $g_j > 0$, and $n_j > 0$ (or $r > 0$ and $n_j \ge 0$),
uniform state occupation $n_{jk} = n_j / g_j$ implies $\sum_k n_{jk}^r = n_j^r / g_j^{r - 1}$. -/
theorem equalAPriori_sum_rpow_eq {ι : Type*} {gDeg : ι → ℕ} {n : ι → ℝ}
    {nState : ∀ j : ι, Fin (gDeg j) → ℝ} (h : IsEqualAPriori gDeg n nState)
    {j : ι} (hg : 0 < gDeg j) (hn : 0 ≤ n j) (r : ℝ) (hrn : 0 < r ∨ 0 < n j) :
    ∑ k : Fin (gDeg j), nState j k ^ r = n j ^ r / (gDeg j : ℝ) ^ (r - 1) := by
  have hgPos : (0 : ℝ) < (gDeg j : ℝ) := Nat.cast_pos.mpr hg
  have hg0 : (gDeg j : ℝ) ≠ 0 := hgPos.ne'
  simp only [isEqualAPriori_iff] at h
  simp only [h j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.div_rpow hn hgPos.le]
  rcases hrn with hr | hnPos
  · by_cases hn0 : n j = 0
    · simp [hn0, Real.zero_rpow hr.ne']
    · rw [Real.rpow_sub_one hg0 r]
      field_simp [hg0, (Real.rpow_pos_of_pos (lt_of_le_of_ne hn (Ne.symm hn0)) r).ne']
  · rw [Real.rpow_sub_one hg0 r]
    field_simp [hg0, (Real.rpow_pos_of_pos hnPos r).ne']

/-- Equivalence between vanishing of the $m$-th deviation functional $\sigma_m$
(`eqn:std_dev`) and the power-sum reduction formula (`eqn:std_dev_summand`) for $g > 0$ and
$m \ge 1$. -/
theorem centralMoment_eq_zero_iff {g : ℕ} (hg : 0 < g) (nState : Fin g → ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    centralMoment nState m = 0 ↔
      ∑ k : Fin g, nState k ^ m = (∑ k : Fin g, nState k) ^ m / (g : ℝ) ^ ((m : ℤ) - 1) := by
  have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  rw [centralMoment_apply, sub_eq_zero, div_eq_iff hg0, div_pow]
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  push_cast
  rw [add_sub_cancel_right, zpow_natCast]
  constructor <;> intro hEq
  · field_simp [hg0] at hEq ⊢
    rw [pow_succ'] at hEq
    exact mul_right_cancel₀ hg0 (by linear_combination hEq)
  · field_simp [hg0] at hEq ⊢
    rw [pow_succ']
    linear_combination (g : ℝ) * hEq

end ZeroMomentTheorem

section NonlinearReduction

variable {ι : Type*} [Fintype ι]

/-- Reduction of state-resolved non-linear Haldane degeneracy (`eqn:nonlinear_haldane`) to the
level-averaged effective degeneracy (`eqn:nonlinear_haldane_modified`) under equal-a-priori
occupation (`sect:zero_moment_theorem`, lines 108–113). -/
theorem stateResolvedDegeneracy_eq_nonlinearHaldane {gDeg : ι → ℕ} {γ : ι → ι → ℝ} {n : ι → ℝ}
    {nState : ∀ j : ι, Fin (gDeg j) → ℝ} (h : IsEqualAPriori gDeg n nState)
    (hg : ∀ j : ι, 0 < gDeg j) {m : ℕ} (hm : 1 ≤ m) (i : ι) :
    stateResolvedDegeneracy gDeg γ nState m i =
      nonlinearHaldaneDegeneracy (fun j ↦ (gDeg j : ℝ)) γ n m i := by
  rw [stateResolvedDegeneracy_apply, nonlinearHaldaneDegeneracy_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, equalAPriori_sum_pow_eq h (hg j) hm]

/-- Linear specialization (`eqn:nonlinear_haldane_modified` at $m = 1$ recovering `eqn:haldane`):
when $m = 1$, non-linear Haldane effective degeneracy reduces identically to linear Haldane
effective degeneracy (`sect:zero_moment_theorem`, line 115). -/
theorem nonlinearHaldaneDegeneracy_one (g : ι → ℝ) (γ : ι → ι → ℝ) (n : ι → ℝ) (i : ι) :
    nonlinearHaldaneDegeneracy g γ n 1 i = linearHaldaneDegeneracy g γ n i := by
  simp [nonlinearHaldaneDegeneracy_apply, linearHaldaneDegeneracy_apply]

/-- Maximal correlation reduction at $m = 1$ (`sect:zero_moment_theorem`, line 115): under
non-negative couplings $\gamma_{ij} \ge 0$ and physical level occupancies $0 \le n_j \le g_j$
with $g_j > 0$, linear correlation ($m = 1$) reduces the effective degeneracy $\tilde{g}_i$ at
least as strongly as any non-linear exponent $m \ge 1$. -/
theorem nonlinearHaldaneDegeneracy_le_linear {g : ι → ℝ} {γ : ι → ι → ℝ} {n : ι → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hg : ∀ j : ι, 0 < g j) (hn0 : ∀ j : ι, 0 ≤ n j)
    (hng : ∀ j : ι, n j ≤ g j) {i : ι} (hγ : ∀ j : ι, 0 ≤ γ i j) :
    linearHaldaneDegeneracy g γ n i ≤ nonlinearHaldaneDegeneracy g γ n m i := by
  rw [linearHaldaneDegeneracy_apply, nonlinearHaldaneDegeneracy_apply]
  refine sub_le_sub_left (Finset.sum_le_sum fun j _ ↦ ?_) (g i)
  refine mul_le_mul_of_nonneg_left ?_ (hγ j)
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  push_cast
  rw [add_sub_cancel_right, zpow_natCast]
  have hgp : 0 < g j ^ d := pow_pos (hg j) d
  rw [div_le_iff₀ hgp, pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn0 j) (hng j) d) (hn0 j)

end NonlinearReduction

section BackgroundBridges

variable {ι : Type*} [Fintype ι]

/-- At $a = 0$, the CFES special constraint functional $S_0 = \sum_i n_i^0 / g_i^{-1}$ equals
the total number of bare degenerate states $G = \sum_i g_i$ (`CFES_part2.tex`, line 72). -/
theorem cfesConstraint_zero (g n : ι → ℝ) :
    cfesConstraint g n 0 = ∑ i : ι, g i := by
  simp [cfesConstraint_apply, div_inv_eq_mul]

/-- Rewrites the CFES constraint functional $S_a$ (`eqn:constraint`) for $a \ge 1$ in terms of
normalized level occupation ratios $n_i / g_i$. -/
theorem cfesConstraint_eq_sum_pow_ratio (g n : ι → ℝ) {a : ℕ} (ha : 1 ≤ a) :
    cfesConstraint g n a = ∑ i : ι, n i * (n i / g i) ^ (a - 1) := by
  rw [cfesConstraint_apply]
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, a = d + 1 := ⟨a - 1, (Nat.sub_add_cancel ha).symm⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  rw [add_sub_cancel_right, zpow_natCast]
  simp only [pow_succ', div_pow, mul_div_assoc]

/-- Real-exponent form of `cfesConstraint_eq_sum_pow_ratio` (`eqn:constraint`) for $a \ge 1$,
$g_i > 0$, and $n_i \ge 0$. -/
theorem cfesConstraint_eq_sum_rpow_ratio {g n : ι → ℝ} (hg : ∀ i : ι, 0 < g i)
    (hn : ∀ i : ι, 0 ≤ n i) {a : ℕ} (ha : 1 ≤ a) :
    cfesConstraint g n a = ∑ i : ι, n i * (n i / g i) ^ ((a : ℝ) - 1) := by
  rw [cfesConstraint_eq_sum_pow_ratio g n ha]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hratio : 0 ≤ n i / g i := div_nonneg (hn i) (hg i).le
  have hnat : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by simp [Nat.cast_sub ha]
  rw [← Real.rpow_natCast (n i / g i) (a - 1), hnat]

/-- Entropy difference $S_{\mathrm{BE}} - S_{\mathrm{MB}}$ in the Bose-Einstein to
Maxwell-Boltzmann entropy bridge (`CFES_part2.tex`, line 72). -/
theorem beMbEntropyBridge_sub_sMB (sMB : ℝ) (f s : ℕ → ℝ) (N G : ℝ) :
    beMbEntropyBridge sMB f s N G - sMB =
      (∑' a : ℕ, f a * s a) - (N * Real.log N + G) := by
  rw [beMbEntropyBridge_apply, add_sub_cancel_left]

/-- Bose-Einstein to Maxwell-Boltzmann entropy difference evaluated on the CFES constraint
sequence $a \mapsto S_a(g, n)$ with $G = \sum_i g_i = S_0$ (`CFES_part2.tex`, line 72). -/
theorem beMbEntropyBridge_cfesConstraint (sMB : ℝ) (f : ℕ → ℝ) (g n : ι → ℝ) (N : ℝ) :
    beMbEntropyBridge sMB f (cfesConstraint g n) N (cfesConstraint g n 0) - sMB =
      (∑' a : ℕ, f a * ∑ i : ι, n i ^ a / g i ^ ((a : ℤ) - 1)) -
        (N * Real.log N + ∑ i : ι, g i) := by
  rw [beMbEntropyBridge_sub_sMB, cfesConstraint_zero]
  simp only [cfesConstraint_apply]

end BackgroundBridges

end Papers.arxiv_2406_14327
