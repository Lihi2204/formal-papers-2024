module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang and Ze Yang, "Refined Diameter Bounds under Curvature Dimension Conditions",
arXiv:2405.11174, https://arxiv.org/abs/2405.11174. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2405_11174.Defs

/-!
# Counterexamples for Unbounded-Curvature Diameter Bounds (`arXiv:2405.11174`)

This module formalizes counterexamples to the literal diameter inequality stated in
`main.tex` (`\label{coro1.10}`, lines 175–181), which omits
the positive-curvature hypothesis $K > 0$ required by the upstream resistance-distance bound
(`\label{them 1.8}`, line 159) and used in the proof (line 242). Because
`Papers.arxiv_2405_11174.SatisfiesCD` allows arbitrary $K \in \mathbb{R}$, weighted graphs
satisfying $CD(K, n)$ with $K \le 0$ and $0 < n < \infty$ fulfill every stated hypothesis of
the corollary while violating the literal inequality (and producing a nonpositive radicand in
real arithmetic when $K < 0$, or division by zero when $K = 0$).

## Main declarations

- **Bi-infinite integer line $\mathbb{Z}$**: `Papers.arxiv_2405_11174.intLineWeight`,
  `Papers.arxiv_2405_11174.intUnitMeasure`,
  `Papers.arxiv_2405_11174.isGraphWeight_intLineWeight`,
  `Papers.arxiv_2405_11174.locallyFinite_intLineWeight`,
  `Papers.arxiv_2405_11174.connected_intLineWeight`,
  `Papers.arxiv_2405_11174.isNonDegenerateMeasure_intUnitMeasure`,
  `Papers.arxiv_2405_11174.hasBoundedNormDeg_intLineWeight`,
  `Papers.arxiv_2405_11174.maxNormDeg_intLineWeight`,
  `Papers.arxiv_2405_11174.isCompleteGraph_intLineWeight`,
  `Papers.arxiv_2405_11174.beGamma2_intLineWeight`,
  `Papers.arxiv_2405_11174.intLineWeight_satisfiesCD_nonpos_two`,
  `Papers.arxiv_2405_11174.combDist_intLineWeight_zero_nat`,
  `Papers.arxiv_2405_11174.combEDiam_intLineWeight_eq_top`,
  `Papers.arxiv_2405_11174.not_bddAbove_combDist_intLineWeight`,
  `Papers.arxiv_2405_11174.coro1_10_false_on_intLine`,
  `Papers.arxiv_2405_11174.coro1_10_dist_false_on_intLine`.
- **Complete two-vertex graph $K_2$**: `Papers.arxiv_2405_11174.fin2TopWeight`,
  `Papers.arxiv_2405_11174.fin2UnitMeasure`,
  `Papers.arxiv_2405_11174.isGraphWeight_fin2TopWeight`,
  `Papers.arxiv_2405_11174.locallyFinite_fin2TopWeight`,
  `Papers.arxiv_2405_11174.supportGraph_fin2TopWeight`,
  `Papers.arxiv_2405_11174.connected_fin2TopWeight`,
  `Papers.arxiv_2405_11174.isCompleteGraph_fin2TopWeight`,
  `Papers.arxiv_2405_11174.isNonDegenerateMeasure_fin2UnitMeasure`,
  `Papers.arxiv_2405_11174.hasBoundedNormDeg_fin2TopWeight`,
  `Papers.arxiv_2405_11174.maxNormDeg_fin2TopWeight`,
  `Papers.arxiv_2405_11174.combDiam_fin2TopWeight`,
  `Papers.arxiv_2405_11174.combEDiam_fin2TopWeight`,
  `Papers.arxiv_2405_11174.fin2TopWeight_satisfiesCD_nonpos_one`,
  `Papers.arxiv_2405_11174.fin2TopWeight_radicand_neg_of_neg`,
  `Papers.arxiv_2405_11174.fin2TopWeight_radicand_neg_at_neg_one`,
  `Papers.arxiv_2405_11174.coro1_10_false_on_fin2Top`,
  `Papers.arxiv_2405_11174.coro1_10_false_on_fin2Top_neg_one`,
  `Papers.arxiv_2405_11174.coro1_10_false_on_fin2Top_zero`,
  `Papers.arxiv_2405_11174.coro1_10_ediam_false_on_fin2Top`.
- **Six-vertex cycle $C_6$**: `Papers.arxiv_2405_11174.cycle6Weight`,
  `Papers.arxiv_2405_11174.cycle6UnitMeasure`,
  `Papers.arxiv_2405_11174.isGraphWeight_cycle6Weight`,
  `Papers.arxiv_2405_11174.supportGraph_cycle6Weight`,
  `Papers.arxiv_2405_11174.locallyFinite_cycle6Weight`,
  `Papers.arxiv_2405_11174.connected_cycle6Weight`,
  `Papers.arxiv_2405_11174.isCompleteGraph_cycle6Weight`,
  `Papers.arxiv_2405_11174.isNonDegenerateMeasure_cycle6UnitMeasure`,
  `Papers.arxiv_2405_11174.hasBoundedNormDeg_cycle6Weight`,
  `Papers.arxiv_2405_11174.maxNormDeg_cycle6Weight`,
  `Papers.arxiv_2405_11174.beGamma2_cycle6Weight`,
  `Papers.arxiv_2405_11174.cycle6Weight_satisfiesCD_nonpos_two`,
  `Papers.arxiv_2405_11174.cycle6Weight_satisfiesCD_zero_two`,
  `Papers.arxiv_2405_11174.combDiam_cycle6Weight`,
  `Papers.arxiv_2405_11174.combEDiam_cycle6Weight`,
  `Papers.arxiv_2405_11174.coro1_10_false_on_cycle6`,
  `Papers.arxiv_2405_11174.coro1_10_ediam_false_on_cycle6`.

## Source correspondence

- `main.tex` (`\label{coro1.10}`, lines 175–181; proof lines
  237–246): counterexamples with $K \le 0$ demonstrating necessity of the positive-curvature
  hypothesis $K > 0$ from `\label{them 1.8}` (line 159).

## Formalization Notes

Statement discrepancy in `main.tex` (`\label{coro1.10}`, lines
175–181): the corollary omits the hypothesis $K > 0$, even though $CD(K, n)$ is defined for all
$K \in \mathbb{R}$ (lines 126–129) and the proof invokes the $K > 0$ resistance bound at line 242.
Adding $K > 0$ repairs the statement. The counterexamples on $\mathbb{Z}$, $K_2$, and $C_6$
satisfy all stated assumptions with $K \le 0$ while the literal bound fails.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2405_11174

open WeightedGraph

private lemma path_gamma2_identity (fa fb fc fd fe : ℝ) :
    (1 / 2 : ℝ) * (((1 / 2 : ℝ) * ((fd - fb) ^ 2 + (fa - fb) ^ 2) -
        (1 / 2 : ℝ) * ((fb - fa) ^ 2 + (fc - fa) ^ 2)) +
      ((1 / 2 : ℝ) * ((fa - fc) ^ 2 + (fe - fc) ^ 2) -
        (1 / 2 : ℝ) * ((fb - fa) ^ 2 + (fc - fa) ^ 2))) -
    (1 / 2 : ℝ) * ((fb - fa) * (((fd - fb) + (fa - fb)) - ((fb - fa) + (fc - fa))) +
      (fc - fa) * (((fa - fc) + (fe - fc)) - ((fb - fa) + (fc - fa)))) =
    (1 / 4 : ℝ) * (fd - 2 * fb + fa) ^ 2 + (1 / 4 : ℝ) * (fe - 2 * fc + fa) ^ 2 +
      (1 / 2 : ℝ) * ((fb + fc - 2 * fa) ^ 2) := by
  ring

private lemma sqrt_div_nonpos_mul_arcsin_eq_zero {a K b : ℝ} (ha : 0 ≤ a) (hK : K ≤ 0) :
    Real.sqrt (a / K) * Real.arcsin b = 0 := by
  rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos ha hK), zero_mul]

/-! ### Bi-Infinite Integer Line $\mathbb{Z}$ -/

section IntLine

/-- Nearest-neighbor unit edge weight on the bi-infinite integer line `ℤ`. -/
def intLineWeight (x y : ℤ) : ℝ :=
  if x + 1 = y ∨ y + 1 = x then 1 else 0

lemma intLineWeight_def (x y : ℤ) :
    intLineWeight x y = if x + 1 = y ∨ y + 1 = x then 1 else 0 := rfl

/-- Constant unit vertex measure on `ℤ`. -/
def intUnitMeasure (_ : ℤ) : ℝ := 1

lemma intUnitMeasure_def (x : ℤ) : intUnitMeasure x = 1 := rfl

@[simp] lemma intUnitMeasure_apply (x : ℤ) : intUnitMeasure x = 1 := rfl

private lemma intLineWeight_eq_zero_of_not_mem {x y : ℤ}
    (hy : y ∉ ({x - 1, x + 1} : Finset ℤ)) : intLineWeight x y = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  rw [intLineWeight_def, ite_eq_right_iff]
  intro h
  omega

/-- The nearest-neighbor unit weight `intLineWeight` is a locally summable graph weight on `ℤ`. -/
theorem isGraphWeight_intLineWeight : IsGraphWeight intLineWeight := by
  rw [isGraphWeight_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [intLineWeight_def]; split_ifs <;> norm_num
  · rw [intLineWeight_def, intLineWeight_def]; simp only [or_comm]
  · rw [intLineWeight_def, ite_eq_right_iff]; intro h; omega
  · refine summable_of_ne_finset_zero (s := ({x - 1, x + 1} : Finset ℤ)) fun y hy ↦ ?_
    exact intLineWeight_eq_zero_of_not_mem hy

/-- Combinatorial local finiteness instance for the support graph of `intLineWeight`. -/
scoped instance instLocallyFiniteSupportGraphIntLine :
    (supportGraph intLineWeight isGraphWeight_intLineWeight).LocallyFinite :=
  fun x ↦ Fintype.ofFinset ({x - 1, x + 1} : Finset ℤ) fun y ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborSet,
      supportGraph_adj, intLineWeight_def]
    by_cases h : x + 1 = y ∨ y + 1 = x <;> simp [h] <;> omega

/-- The support graph of `intLineWeight` is combinatorially locally finite. -/
theorem locallyFinite_intLineWeight :
    Nonempty (supportGraph intLineWeight isGraphWeight_intLineWeight).LocallyFinite :=
  ⟨inferInstance⟩

private lemma intLine_reachable_zero :
    ∀ x : ℤ, (supportGraph intLineWeight isGraphWeight_intLineWeight).Reachable 0 x := by
  intro x
  induction x using Int.induction_on with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ i ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    rw [supportGraph_adj, intLineWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
    exact zero_lt_one
  | pred i ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    rw [supportGraph_adj, intLineWeight_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by omega)) h]
    exact zero_lt_one

/-- The support graph of `intLineWeight` on `ℤ` is connected. -/
theorem connected_intLineWeight :
    (supportGraph intLineWeight isGraphWeight_intLineWeight).Connected :=
  SimpleGraph.Connected.mk fun x y ↦
    (intLine_reachable_zero x).symm.trans (intLine_reachable_zero y)

/-- The unit measure `intUnitMeasure` on `ℤ` is non-degenerate. -/
theorem isNonDegenerateMeasure_intUnitMeasure : IsNonDegenerateMeasure intUnitMeasure :=
  ⟨fun _ ↦ zero_lt_one, 1, zero_lt_one, fun _ ↦ le_rfl⟩

private lemma tsum_intLineWeight_mul (g : ℤ → ℝ) (x : ℤ) :
    (∑' y, intLineWeight x y * g y) = g (x - 1) + g (x + 1) := by
  rw [tsum_eq_sum (s := ({x - 1, x + 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by omega)]
    have h1 : intLineWeight x (x - 1) = 1 := by
      rw [intLineWeight_def, ite_eq_left_iff]; intro h; exact absurd (Or.inr (by omega)) h
    have h2 : intLineWeight x (x + 1) = 1 := by
      rw [intLineWeight_def, ite_eq_left_iff]; intro h; exact absurd (Or.inl rfl) h
    rw [h1, h2, one_mul, one_mul]
  · intro y hy
    rw [intLineWeight_eq_zero_of_not_mem hy, zero_mul]

private lemma weightedDegree_intLineWeight (x : ℤ) : weightedDegree intLineWeight x = 2 := by
  rw [weightedDegree_def]
  have hts : (∑' y, intLineWeight x y) = ∑' y, intLineWeight x y * (1 : ℝ) :=
    tsum_congr fun _ ↦ (mul_one _).symm
  rw [hts, tsum_intLineWeight_mul]
  norm_num

private lemma normDeg_intLineWeight (x : ℤ) : normDeg intLineWeight intUnitMeasure x = 2 := by
  rw [normDeg_def, weightedDegree_intLineWeight, intUnitMeasure_apply, div_one]

/-- The bi-infinite line `(ℤ, intLineWeight, intUnitMeasure)` has uniformly bounded normalized
degree. -/
theorem hasBoundedNormDeg_intLineWeight : HasBoundedNormDeg intLineWeight intUnitMeasure := by
  rw [hasBoundedNormDeg_iff]
  exact ⟨2, by rintro _ ⟨x, rfl⟩; exact (normDeg_intLineWeight x).le⟩

/-- The maximum normalized degree on `(ℤ, intLineWeight, intUnitMeasure)` equals `2`. -/
theorem maxNormDeg_intLineWeight : maxNormDeg intLineWeight intUnitMeasure = 2 := by
  rw [maxNormDeg_def]
  have hr : Set.range (normDeg intLineWeight intUnitMeasure) = {2} := by
    ext r
    simp [normDeg_intLineWeight, eq_comm]
  rw [hr, csSup_singleton]

/-- The bi-infinite integer line `(ℤ, intLineWeight, intUnitMeasure)` is a complete graph. -/
theorem isCompleteGraph_intLineWeight : IsCompleteGraph intLineWeight intUnitMeasure :=
  isCompleteGraph_of_locallyFinite_hasBoundedNormDeg isGraphWeight_intLineWeight
    connected_intLineWeight isNonDegenerateMeasure_intUnitMeasure.pos
    hasBoundedNormDeg_intLineWeight

private lemma measureLaplacian_intLineWeight (f : ℤ → ℝ) (x : ℤ) :
    measureLaplacian intLineWeight intUnitMeasure f x = f (x - 1) + f (x + 1) - 2 * f x := by
  rw [measureLaplacian_def, intUnitMeasure_apply, inv_one, one_mul, tsum_intLineWeight_mul]
  ring

private lemma beGammaBilin_intLineWeight (f g : ℤ → ℝ) (x : ℤ) :
    beGammaBilin intLineWeight intUnitMeasure f g x =
      (1 / 2 : ℝ) * ((f (x - 1) - f x) * (g (x - 1) - g x) +
        (f (x + 1) - f x) * (g (x + 1) - g x)) := by
  have hts : (∑' y, intLineWeight x y * (f y - f x) * (g y - g x)) =
      ∑' y, intLineWeight x y * ((f y - f x) * (g y - g x)) :=
    tsum_congr fun _ ↦ mul_assoc _ _ _
  rw [beGammaBilin_def, intUnitMeasure_apply, inv_one, mul_one, hts, tsum_intLineWeight_mul]

private lemma beGamma_intLineWeight (f : ℤ → ℝ) (x : ℤ) :
    beGamma intLineWeight intUnitMeasure f x =
      (1 / 2 : ℝ) * ((f (x - 1) - f x) ^ 2 + (f (x + 1) - f x) ^ 2) := by
  rw [beGamma_def, beGammaBilin_intLineWeight]
  ring

/-- Exact Bakry–Émery $\Gamma_2$ identity on the bi-infinite integer line `ℤ`:
$\Gamma_2 f(x) = \frac{1}{4}(f(x+2)-2f(x+1)+f(x))^2 + \frac{1}{4}(f(x-2)-2f(x-1)+f(x))^2
+ \frac{1}{2}(\Delta f(x))^2$. -/
theorem beGamma2_intLineWeight (f : ℤ → ℝ) (x : ℤ) :
    beGamma2 intLineWeight intUnitMeasure f x =
      (1 / 4 : ℝ) * (f (x + 2) - 2 * f (x + 1) + f x) ^ 2 +
        (1 / 4 : ℝ) * (f (x - 2) - 2 * f (x - 1) + f x) ^ 2 +
        (1 / 2 : ℝ) * (measureLaplacian intLineWeight intUnitMeasure f x) ^ 2 := by
  rw [beGamma2_def, measureLaplacian_intLineWeight, beGammaBilin_intLineWeight,
    beGamma_intLineWeight, beGamma_intLineWeight, beGamma_intLineWeight,
    measureLaplacian_intLineWeight, measureLaplacian_intLineWeight,
    measureLaplacian_intLineWeight]
  have h1 : (x - 1 : ℤ) - 1 = x - 2 := by omega
  have h2 : (x - 1 : ℤ) + 1 = x := by omega
  have h3 : (x + 1 : ℤ) - 1 = x := by omega
  have h4 : (x + 1 : ℤ) + 1 = x + 2 := by omega
  rw [h1, h2, h3, h4]
  have hid := path_gamma2_identity (f x) (f (x - 1)) (f (x + 1)) (f (x - 2)) (f (x + 2))
  linarith

/-- The bi-infinite integer line `(ℤ, intLineWeight, intUnitMeasure)` satisfies $CD(K, 2)$ for
every curvature bound $K \le 0$. -/
theorem intLineWeight_satisfiesCD_nonpos_two :
    ∀ K ≤ 0, SatisfiesCD intLineWeight intUnitMeasure K 2 := by
  intro K hK f _ x
  have hγ : 0 ≤ beGamma intLineWeight intUnitMeasure f x :=
    beGamma_nonneg isGraphWeight_intLineWeight (intUnitMeasure_apply x ▸ zero_le_one) f
  have hmul : K * beGamma intLineWeight intUnitMeasure f x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hK hγ
  rw [beGamma2_intLineWeight]
  linarith [sq_nonneg (f (x + 2) - 2 * f (x + 1) + f x),
    sq_nonneg (f (x - 2) - 2 * f (x - 1) + f x)]

private lemma intLine_natAbs_sub_le_length {x y : ℤ}
    (p : (supportGraph intLineWeight isGraphWeight_intLineWeight).Walk x y) :
    (y - x).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hadj : a + 1 = b ∨ b + 1 = a := by
      rw [supportGraph_adj, intLineWeight_def] at hab
      split_ifs at hab with h
      · exact h
      · exact False.elim (lt_irrefl 0 hab)
    rw [SimpleGraph.Walk.length_cons]
    omega

private def intLineWalk :
    ∀ k : ℕ, (supportGraph intLineWeight isGraphWeight_intLineWeight).Walk 0 (k : ℤ)
  | 0 => SimpleGraph.Walk.nil
  | k + 1 =>
    (intLineWalk k).concat (by
      rw [supportGraph_adj, intLineWeight_def,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by push_cast; rfl)) h]
      exact zero_lt_one)

private lemma intLineWalk_length (k : ℕ) : (intLineWalk k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [intLineWalk, ih]

/-- Exact combinatorial distance from `0` to `(k : ℤ)` along `intLineWeight` equals `k`. -/
theorem combDist_intLineWeight_zero_nat :
    ∀ k : ℕ, combDist isGraphWeight_intLineWeight 0 (k : ℤ) = k := by
  intro k
  have hle : (supportGraph intLineWeight isGraphWeight_intLineWeight).dist 0 (k : ℤ) ≤ k := by
    simpa [intLineWalk_length k] using SimpleGraph.dist_le (intLineWalk k)
  obtain ⟨p, hp⟩ := connected_intLineWeight.exists_walk_length_eq_dist 0 (k : ℤ)
  have hge : k ≤ (supportGraph intLineWeight isGraphWeight_intLineWeight).dist 0 (k : ℤ) := by
    have hnat := intLine_natAbs_sub_le_length p
    rw [hp] at hnat
    simpa using hnat
  rw [combDist_def, le_antisymm hle hge]

/-- Combinatorial distances on `(ℤ, intLineWeight)` are unbounded above. -/
theorem not_bddAbove_combDist_intLineWeight :
    ¬ ∃ C : ℝ, ∀ x y : ℤ, combDist isGraphWeight_intLineWeight x y ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hdist := hC 0 (k : ℤ)
  rw [combDist_intLineWeight_zero_nat] at hdist
  linarith

/-- The extended combinatorial diameter of `(ℤ, intLineWeight)` is `⊤`. -/
theorem combEDiam_intLineWeight_eq_top : combEDiam isGraphWeight_intLineWeight = ⊤ := by
  by_contra hne
  have hle : combEDiam isGraphWeight_intLineWeight ≤
      ENNReal.ofReal (combEDiam isGraphWeight_intLineWeight).toReal :=
    (ENNReal.ofReal_toReal hne).ge
  exact not_bddAbove_combDist_intLineWeight
    ⟨(combEDiam isGraphWeight_intLineWeight).toReal,
      (combEDiam_le_ofReal_iff isGraphWeight_intLineWeight ENNReal.toReal_nonneg).mp hle⟩

/-- For every `K ≤ 0`, the bi-infinite integer line `ℤ` satisfies all hypotheses of the
unconstrained diameter bound with `n = 2` while having extended diameter `⊤`, refuting the
extended-diameter inequality without `K > 0`. -/
theorem coro1_10_false_on_intLine :
    ∀ K ≤ 0, ∃ (n : ℝ), 0 < n ∧
      IsGraphWeight intLineWeight ∧
      Nonempty (supportGraph intLineWeight isGraphWeight_intLineWeight).LocallyFinite ∧
      (supportGraph intLineWeight isGraphWeight_intLineWeight).Connected ∧
      IsCompleteGraph intLineWeight intUnitMeasure ∧
      IsNonDegenerateMeasure intUnitMeasure ∧
      SatisfiesCD intLineWeight intUnitMeasure K n ∧
      HasBoundedNormDeg intLineWeight intUnitMeasure ∧
      combEDiam isGraphWeight_intLineWeight = ⊤ ∧
      ¬ (combEDiam isGraphWeight_intLineWeight ≤
        ENNReal.ofReal
          (Real.sqrt (2 * n * maxNormDeg intLineWeight intUnitMeasure / K) *
            Real.arcsin
              (1 / Real.sqrt (K * n / (2 * maxNormDeg intLineWeight intUnitMeasure) + 1)))) := by
  intro K hK
  refine ⟨2, by norm_num, isGraphWeight_intLineWeight, locallyFinite_intLineWeight,
    connected_intLineWeight, isCompleteGraph_intLineWeight,
    isNonDegenerateMeasure_intUnitMeasure, intLineWeight_satisfiesCD_nonpos_two K hK,
    hasBoundedNormDeg_intLineWeight, combEDiam_intLineWeight_eq_top, ?_⟩
  rw [combEDiam_intLineWeight_eq_top, top_le_iff]
  exact ENNReal.ofReal_ne_top

/-- For every `K ≤ 0`, the pairwise combinatorial distances on `(ℤ, intLineWeight)` violate the
uniform upper bound formula stated without `K > 0`. -/
theorem coro1_10_dist_false_on_intLine :
    ∀ K ≤ 0, ¬ ∀ x y : ℤ,
      combDist isGraphWeight_intLineWeight x y ≤
        Real.sqrt (2 * 2 * maxNormDeg intLineWeight intUnitMeasure / K) *
          Real.arcsin
            (1 / Real.sqrt (K * 2 / (2 * maxNormDeg intLineWeight intUnitMeasure) + 1)) := by
  intro K hK h
  have ha : 0 ≤ 2 * 2 * maxNormDeg intLineWeight intUnitMeasure := by
    rw [maxNormDeg_intLineWeight]
    norm_num
  have h01 := h 0 ((1 : ℕ) : ℤ)
  rw [sqrt_div_nonpos_mul_arcsin_eq_zero ha hK, combDist_intLineWeight_zero_nat 1] at h01
  norm_num at h01

end IntLine

/-! ### Complete Two-Vertex Graph $K_2$ -/

section Fin2Top

/-- Unit edge weight of the complete graph $K_2$ on `Fin 2`. -/
def fin2TopWeight (x y : Fin 2) : ℝ :=
  if x = y then 0 else 1

lemma fin2TopWeight_def (x y : Fin 2) : fin2TopWeight x y = if x = y then 0 else 1 := rfl

/-- Constant unit vertex measure on `Fin 2`. -/
def fin2UnitMeasure (_ : Fin 2) : ℝ := 1

lemma fin2UnitMeasure_def (x : Fin 2) : fin2UnitMeasure x = 1 := rfl

@[simp] lemma fin2UnitMeasure_apply (x : Fin 2) : fin2UnitMeasure x = 1 := rfl

/-- `fin2TopWeight` is a locally summable graph weight on `Fin 2`. -/
theorem isGraphWeight_fin2TopWeight : IsGraphWeight fin2TopWeight := by
  rw [isGraphWeight_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun _ ↦ Summable.of_finite⟩
  · rw [fin2TopWeight_def]; split_ifs <;> norm_num
  · rw [fin2TopWeight_def, fin2TopWeight_def]; simp only [eq_comm]
  · rw [fin2TopWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- The support graph of `fin2TopWeight` coincides with `⊤ : SimpleGraph (Fin 2)`. -/
theorem supportGraph_fin2TopWeight :
    supportGraph fin2TopWeight isGraphWeight_fin2TopWeight = (⊤ : SimpleGraph (Fin 2)) := by
  ext x y
  rw [supportGraph_adj, fin2TopWeight_def]
  fin_cases x <;> fin_cases y <;> simp

/-- Combinatorial local finiteness instance for the support graph of `fin2TopWeight`. -/
noncomputable scoped instance instLocallyFiniteSupportGraphFin2Top :
    (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

/-- The support graph of `fin2TopWeight` is combinatorially locally finite. -/
theorem locallyFinite_fin2TopWeight :
    Nonempty (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).LocallyFinite :=
  ⟨inferInstance⟩

/-- The support graph of `fin2TopWeight` on `Fin 2` is connected. -/
theorem connected_fin2TopWeight :
    (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).Connected := by
  rw [supportGraph_fin2TopWeight]
  exact SimpleGraph.connected_top

/-- The two-vertex complete graph `(Fin 2, fin2TopWeight, fin2UnitMeasure)` is complete. -/
theorem isCompleteGraph_fin2TopWeight : IsCompleteGraph fin2TopWeight fin2UnitMeasure :=
  isCompleteGraph_of_finite fin2TopWeight fin2UnitMeasure

/-- The unit measure `fin2UnitMeasure` on `Fin 2` is non-degenerate. -/
theorem isNonDegenerateMeasure_fin2UnitMeasure : IsNonDegenerateMeasure fin2UnitMeasure :=
  ⟨fun _ ↦ zero_lt_one, 1, zero_lt_one, fun _ ↦ le_rfl⟩

private lemma weightedDegree_fin2TopWeight (x : Fin 2) : weightedDegree fin2TopWeight x = 1 := by
  rw [weightedDegree_def, tsum_fintype, Fin.sum_univ_two]
  fin_cases x <;> simp [fin2TopWeight_def]

private lemma normDeg_fin2TopWeight (x : Fin 2) :
    normDeg fin2TopWeight fin2UnitMeasure x = 1 := by
  rw [normDeg_def, weightedDegree_fin2TopWeight, fin2UnitMeasure_apply, div_one]

/-- The two-vertex complete graph has bounded normalized degree. -/
theorem hasBoundedNormDeg_fin2TopWeight : HasBoundedNormDeg fin2TopWeight fin2UnitMeasure :=
  Set.Finite.bddAbove (Set.finite_range _)

/-- The maximum normalized degree of `(Fin 2, fin2TopWeight, fin2UnitMeasure)` equals `1`. -/
theorem maxNormDeg_fin2TopWeight : maxNormDeg fin2TopWeight fin2UnitMeasure = 1 := by
  rw [maxNormDeg_def]
  have hr : Set.range (normDeg fin2TopWeight fin2UnitMeasure) = {1} := by
    ext r
    simp [normDeg_fin2TopWeight, eq_comm]
  rw [hr, csSup_singleton]

/-- The combinatorial diameter of `fin2TopWeight` equals `1`. -/
theorem combDiam_fin2TopWeight : combDiam isGraphWeight_fin2TopWeight = 1 := by
  rw [combDiam_def, supportGraph_fin2TopWeight, SimpleGraph.diam_top, Nat.cast_one]

/-- The extended combinatorial diameter of `fin2TopWeight` equals `1`. -/
theorem combEDiam_fin2TopWeight : combEDiam isGraphWeight_fin2TopWeight = 1 := by
  have hfin : (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).ediam ≠ ⊤ := by
    rw [supportGraph_fin2TopWeight, SimpleGraph.ediam_top]
    exact WithTop.one_ne_top
  rw [combEDiam_eq_ofReal_combDiam isGraphWeight_fin2TopWeight connected_fin2TopWeight hfin,
    combDiam_fin2TopWeight, ENNReal.ofReal_one]

private lemma fin2TopWeight_operators (f : Fin 2 → ℝ) (x : Fin 2) :
    (measureLaplacian fin2TopWeight fin2UnitMeasure f x) ^ 2 = (f 1 - f 0) ^ 2 ∧
      beGamma fin2TopWeight fin2UnitMeasure f x = (1 / 2 : ℝ) * (f 1 - f 0) ^ 2 ∧
      beGamma2 fin2TopWeight fin2UnitMeasure f x = (f 1 - f 0) ^ 2 := by
  have hΔ0 : measureLaplacian fin2TopWeight fin2UnitMeasure f 0 = f 1 - f 0 := by
    rw [measureLaplacian_def, fin2UnitMeasure_apply, inv_one, one_mul, tsum_fintype,
      Fin.sum_univ_two]
    simp [fin2TopWeight_def]
  have hΔ1 : measureLaplacian fin2TopWeight fin2UnitMeasure f 1 = f 0 - f 1 := by
    rw [measureLaplacian_def, fin2UnitMeasure_apply, inv_one, one_mul, tsum_fintype,
      Fin.sum_univ_two]
    simp [fin2TopWeight_def]
  have hΓ0 : beGamma fin2TopWeight fin2UnitMeasure f 0 = (1 / 2 : ℝ) * (f 1 - f 0) ^ 2 := by
    rw [beGamma_eq_tsum, fin2UnitMeasure_apply, inv_one, mul_one, tsum_fintype, Fin.sum_univ_two]
    simp [fin2TopWeight_def]
  have hΓ1 : beGamma fin2TopWeight fin2UnitMeasure f 1 = (1 / 2 : ℝ) * (f 1 - f 0) ^ 2 := by
    rw [beGamma_eq_tsum, fin2UnitMeasure_apply, inv_one, mul_one, tsum_fintype, Fin.sum_univ_two]
    simp only [fin2TopWeight_def, Fin.isValue]
    norm_num
    ring
  have hB0 : beGammaBilin fin2TopWeight fin2UnitMeasure f
      (measureLaplacian fin2TopWeight fin2UnitMeasure f) 0 = -(f 1 - f 0) ^ 2 := by
    rw [beGammaBilin_def, fin2UnitMeasure_apply, inv_one, mul_one, tsum_fintype, Fin.sum_univ_two,
      hΔ0, hΔ1]
    simp only [fin2TopWeight_def, Fin.isValue]
    norm_num
    ring
  have hB1 : beGammaBilin fin2TopWeight fin2UnitMeasure f
      (measureLaplacian fin2TopWeight fin2UnitMeasure f) 1 = -(f 1 - f 0) ^ 2 := by
    rw [beGammaBilin_def, fin2UnitMeasure_apply, inv_one, mul_one, tsum_fintype, Fin.sum_univ_two,
      hΔ0, hΔ1]
    simp only [fin2TopWeight_def, Fin.isValue]
    norm_num
    ring
  revert x
  rw [Fin.forall_fin_two]
  refine ⟨⟨by rw [hΔ0], hΓ0, ?_⟩, ⟨by rw [hΔ1]; ring, hΓ1, ?_⟩⟩
  · rw [beGamma2_def, measureLaplacian_def, fin2UnitMeasure_apply, inv_one, one_mul, tsum_fintype,
      Fin.sum_univ_two, hΓ0, hΓ1, hB0]
    simp only [fin2TopWeight_def, Fin.isValue]
    norm_num
  · rw [beGamma2_def, measureLaplacian_def, fin2UnitMeasure_apply, inv_one, one_mul, tsum_fintype,
      Fin.sum_univ_two, hΓ0, hΓ1, hB1]
    simp only [fin2TopWeight_def, Fin.isValue]
    norm_num

/-- On the two-vertex complete graph $K_2$, `(fin2TopWeight, fin2UnitMeasure)` satisfies
$CD(K, 1)$ for every curvature bound $K \le 0$. -/
theorem fin2TopWeight_satisfiesCD_nonpos_one :
    ∀ K ≤ 0, SatisfiesCD fin2TopWeight fin2UnitMeasure K 1 := by
  intro K hK f _ x
  obtain ⟨hΔ, hΓ, hΓ2⟩ := fin2TopWeight_operators f x
  rw [hΔ, hΓ, hΓ2, div_one, one_mul]
  nlinarith [sq_nonneg (f 1 - f 0)]

/-- For any strictly negative curvature bound `K < 0`, the radicand
$2 \cdot 1 \cdot \mathrm{Deg}_{\max} / K$ on $K_2$ is strictly negative in real arithmetic. -/
theorem fin2TopWeight_radicand_neg_of_neg {K : ℝ} (hK : K < 0) :
    2 * 1 * maxNormDeg fin2TopWeight fin2UnitMeasure / K < 0 := by
  rw [maxNormDeg_fin2TopWeight]
  exact div_neg_of_pos_of_neg (by norm_num) hK

/-- At `K = -1, n = 1`, the radicand $2 \cdot 1 \cdot \mathrm{Deg}_{\max} / (-1)$ on $K_2$ is
strictly negative in real arithmetic. -/
theorem fin2TopWeight_radicand_neg_at_neg_one :
    2 * 1 * maxNormDeg fin2TopWeight fin2UnitMeasure / (-1 : ℝ) < 0 :=
  fin2TopWeight_radicand_neg_of_neg (by norm_num)

/-- For every `K ≤ 0` (including `K = -1` and `K = 0`), $K_2$ satisfies all stated assumptions of
the curvature-dimension diameter bound with `n = 1` while `combDiam = 1` violates the literal
formula. -/
theorem coro1_10_false_on_fin2Top :
    ∀ K ≤ 0,
      IsGraphWeight fin2TopWeight ∧
      Nonempty (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).LocallyFinite ∧
      (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).Connected ∧
      IsCompleteGraph fin2TopWeight fin2UnitMeasure ∧
      IsNonDegenerateMeasure fin2UnitMeasure ∧
      SatisfiesCD fin2TopWeight fin2UnitMeasure K 1 ∧
      HasBoundedNormDeg fin2TopWeight fin2UnitMeasure ∧
      combDiam isGraphWeight_fin2TopWeight = 1 ∧
      ¬ (combDiam isGraphWeight_fin2TopWeight ≤
        Real.sqrt (2 * 1 * maxNormDeg fin2TopWeight fin2UnitMeasure / K) *
          Real.arcsin
            (1 / Real.sqrt (K * 1 / (2 * maxNormDeg fin2TopWeight fin2UnitMeasure) + 1))) := by
  intro K hK
  refine ⟨isGraphWeight_fin2TopWeight, locallyFinite_fin2TopWeight, connected_fin2TopWeight,
    isCompleteGraph_fin2TopWeight, isNonDegenerateMeasure_fin2UnitMeasure,
    fin2TopWeight_satisfiesCD_nonpos_one K hK, hasBoundedNormDeg_fin2TopWeight,
    combDiam_fin2TopWeight, ?_⟩
  have ha : 0 ≤ 2 * 1 * maxNormDeg fin2TopWeight fin2UnitMeasure := by
    rw [maxNormDeg_fin2TopWeight]
    norm_num
  rw [sqrt_div_nonpos_mul_arcsin_eq_zero ha hK, combDiam_fin2TopWeight]
  norm_num

/-- Explicit `K = -1, n = 1` counterexample on $K_2$: the radicand is strictly negative, all
curvature-dimension hypotheses hold, and the literal diameter bound fails. -/
theorem coro1_10_false_on_fin2Top_neg_one :
    2 * 1 * maxNormDeg fin2TopWeight fin2UnitMeasure / (-1 : ℝ) < 0 ∧
      IsGraphWeight fin2TopWeight ∧
      Nonempty (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).LocallyFinite ∧
      (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).Connected ∧
      IsCompleteGraph fin2TopWeight fin2UnitMeasure ∧
      IsNonDegenerateMeasure fin2UnitMeasure ∧
      SatisfiesCD fin2TopWeight fin2UnitMeasure (-1) 1 ∧
      HasBoundedNormDeg fin2TopWeight fin2UnitMeasure ∧
      combDiam isGraphWeight_fin2TopWeight = 1 ∧
      ¬ (combDiam isGraphWeight_fin2TopWeight ≤
        Real.sqrt (2 * 1 * maxNormDeg fin2TopWeight fin2UnitMeasure / (-1 : ℝ)) *
          Real.arcsin
            (1 / Real.sqrt ((-1 : ℝ) * 1 / (2 * maxNormDeg fin2TopWeight fin2UnitMeasure) + 1))) :=
  ⟨fin2TopWeight_radicand_neg_at_neg_one, coro1_10_false_on_fin2Top (-1) (by norm_num)⟩

/-- Explicit `K = 0, n = 1` counterexample on $K_2$: all curvature-dimension hypotheses hold and
the literal `K = 0` diameter bound fails. -/
theorem coro1_10_false_on_fin2Top_zero :
    IsGraphWeight fin2TopWeight ∧
      Nonempty (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).LocallyFinite ∧
      (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).Connected ∧
      IsCompleteGraph fin2TopWeight fin2UnitMeasure ∧
      IsNonDegenerateMeasure fin2UnitMeasure ∧
      SatisfiesCD fin2TopWeight fin2UnitMeasure 0 1 ∧
      HasBoundedNormDeg fin2TopWeight fin2UnitMeasure ∧
      combDiam isGraphWeight_fin2TopWeight = 1 ∧
      ¬ (combDiam isGraphWeight_fin2TopWeight ≤
        Real.sqrt (2 * 1 * maxNormDeg fin2TopWeight fin2UnitMeasure / 0) *
          Real.arcsin
            (1 / Real.sqrt (0 * 1 / (2 * maxNormDeg fin2TopWeight fin2UnitMeasure) + 1))) :=
  coro1_10_false_on_fin2Top 0 le_rfl

/-- Extended-diameter version of `coro1_10_false_on_fin2Top`: for every `K ≤ 0`,
`combEDiam = 1` exceeds the literal `ENNReal.ofReal` bound on $K_2$. -/
theorem coro1_10_ediam_false_on_fin2Top :
    ∀ K ≤ 0,
      ¬ (combEDiam isGraphWeight_fin2TopWeight ≤
        ENNReal.ofReal
          (Real.sqrt (2 * 1 * maxNormDeg fin2TopWeight fin2UnitMeasure / K) *
            Real.arcsin
              (1 / Real.sqrt (K * 1 / (2 * maxNormDeg fin2TopWeight fin2UnitMeasure) + 1)))) := by
  intro K hK
  have ha : 0 ≤ 2 * 1 * maxNormDeg fin2TopWeight fin2UnitMeasure := by
    rw [maxNormDeg_fin2TopWeight]
    norm_num
  rw [sqrt_div_nonpos_mul_arcsin_eq_zero ha hK, combEDiam_fin2TopWeight, ENNReal.ofReal_zero]
  exact not_le_of_gt zero_lt_one

end Fin2Top

/-! ### Six-Vertex Cycle $C_6$ -/

section Cycle6

/-- Nearest-neighbor unit edge weight of the six-vertex cycle $C_6$ on `Fin 6`. -/
def cycle6Weight (x y : Fin 6) : ℝ :=
  if x - y = 1 ∨ y - x = 1 then 1 else 0

lemma cycle6Weight_def (x y : Fin 6) :
    cycle6Weight x y = if x - y = 1 ∨ y - x = 1 then 1 else 0 := rfl

/-- Constant unit vertex measure on `Fin 6`. -/
def cycle6UnitMeasure (_ : Fin 6) : ℝ := 1

lemma cycle6UnitMeasure_def (x : Fin 6) : cycle6UnitMeasure x = 1 := rfl

@[simp] lemma cycle6UnitMeasure_apply (x : Fin 6) : cycle6UnitMeasure x = 1 := rfl

/-- `cycle6Weight` is a locally summable graph weight on `Fin 6`. -/
theorem isGraphWeight_cycle6Weight : IsGraphWeight cycle6Weight := by
  rw [isGraphWeight_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun _ ↦ Summable.of_finite⟩
  · rw [cycle6Weight_def]; split_ifs <;> norm_num
  · rw [cycle6Weight_def, cycle6Weight_def]; simp only [or_comm]
  · rw [cycle6Weight_def, ite_eq_right_iff]; simp

/-- The support graph of `cycle6Weight` coincides with `SimpleGraph.cycleGraph 6`. -/
theorem supportGraph_cycle6Weight :
    supportGraph cycle6Weight isGraphWeight_cycle6Weight = SimpleGraph.cycleGraph 6 := by
  ext x y
  rw [supportGraph_adj, cycle6Weight_def, SimpleGraph.cycleGraph_adj]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Combinatorial local finiteness instance for the support graph of `cycle6Weight`. -/
noncomputable scoped instance instLocallyFiniteSupportGraphCycle6 :
    (supportGraph cycle6Weight isGraphWeight_cycle6Weight).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

/-- The support graph of `cycle6Weight` is combinatorially locally finite. -/
theorem locallyFinite_cycle6Weight :
    Nonempty (supportGraph cycle6Weight isGraphWeight_cycle6Weight).LocallyFinite :=
  ⟨inferInstance⟩

/-- The support graph of `cycle6Weight` on `Fin 6` is connected. -/
theorem connected_cycle6Weight :
    (supportGraph cycle6Weight isGraphWeight_cycle6Weight).Connected := by
  rw [supportGraph_cycle6Weight]
  exact SimpleGraph.connected_cycleGraph_add_one (n := 5)

/-- The six-vertex cycle `(Fin 6, cycle6Weight, cycle6UnitMeasure)` is complete. -/
theorem isCompleteGraph_cycle6Weight : IsCompleteGraph cycle6Weight cycle6UnitMeasure :=
  isCompleteGraph_of_finite cycle6Weight cycle6UnitMeasure

/-- The unit measure `cycle6UnitMeasure` on `Fin 6` is non-degenerate. -/
theorem isNonDegenerateMeasure_cycle6UnitMeasure : IsNonDegenerateMeasure cycle6UnitMeasure :=
  ⟨fun _ ↦ zero_lt_one, 1, zero_lt_one, fun _ ↦ le_rfl⟩

private lemma cycle6_adj_iff (x y : Fin 6) :
    (x - y = 1 ∨ y - x = 1) ↔ y = x - 1 ∨ y = x + 1 := by
  revert x y
  decide

private lemma cycle6_shift_rels (x : Fin 6) :
    x - 1 ≠ x + 1 ∧ x - 1 - 1 = x - 2 ∧ x - 1 + 1 = x ∧ x + 1 - 1 = x ∧ x + 1 + 1 = x + 2 := by
  revert x
  decide

private lemma tsum_cycle6Weight_mul (g : Fin 6 → ℝ) (x : Fin 6) :
    (∑' y, cycle6Weight x y * g y) = g (x - 1) + g (x + 1) := by
  rw [tsum_eq_sum (s := ({x - 1, x + 1} : Finset (Fin 6)))]
  · rw [Finset.sum_pair (cycle6_shift_rels x).1]
    have h1 : cycle6Weight x (x - 1) = 1 := by
      rw [cycle6Weight_def, ite_eq_left_iff]
      intro h
      exact absurd ((cycle6_adj_iff x (x - 1)).mpr (Or.inl rfl)) h
    have h2 : cycle6Weight x (x + 1) = 1 := by
      rw [cycle6Weight_def, ite_eq_left_iff]
      intro h
      exact absurd ((cycle6_adj_iff x (x + 1)).mpr (Or.inr rfl)) h
    rw [h1, h2, one_mul, one_mul]
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [cycle6Weight_def, ite_eq_right_iff.mpr (by rw [cycle6_adj_iff]; tauto), zero_mul]

private lemma weightedDegree_cycle6Weight (x : Fin 6) : weightedDegree cycle6Weight x = 2 := by
  rw [weightedDegree_def]
  have hts : (∑' y, cycle6Weight x y) = ∑' y, cycle6Weight x y * (1 : ℝ) :=
    tsum_congr fun _ ↦ (mul_one _).symm
  rw [hts, tsum_cycle6Weight_mul]
  norm_num

private lemma normDeg_cycle6Weight (x : Fin 6) :
    normDeg cycle6Weight cycle6UnitMeasure x = 2 := by
  rw [normDeg_def, weightedDegree_cycle6Weight, cycle6UnitMeasure_apply, div_one]

/-- The six-vertex cycle has bounded normalized degree. -/
theorem hasBoundedNormDeg_cycle6Weight : HasBoundedNormDeg cycle6Weight cycle6UnitMeasure :=
  Set.Finite.bddAbove (Set.finite_range _)

/-- The maximum normalized degree of `(Fin 6, cycle6Weight, cycle6UnitMeasure)` equals `2`. -/
theorem maxNormDeg_cycle6Weight : maxNormDeg cycle6Weight cycle6UnitMeasure = 2 := by
  rw [maxNormDeg_def]
  have hr : Set.range (normDeg cycle6Weight cycle6UnitMeasure) = {2} := by
    ext r
    simp [normDeg_cycle6Weight, eq_comm]
  rw [hr, csSup_singleton]

private lemma measureLaplacian_cycle6Weight (f : Fin 6 → ℝ) (x : Fin 6) :
    measureLaplacian cycle6Weight cycle6UnitMeasure f x = f (x - 1) + f (x + 1) - 2 * f x := by
  rw [measureLaplacian_def, cycle6UnitMeasure_apply, inv_one, one_mul, tsum_cycle6Weight_mul]
  ring

private lemma beGammaBilin_cycle6Weight (f g : Fin 6 → ℝ) (x : Fin 6) :
    beGammaBilin cycle6Weight cycle6UnitMeasure f g x =
      (1 / 2 : ℝ) * ((f (x - 1) - f x) * (g (x - 1) - g x) +
        (f (x + 1) - f x) * (g (x + 1) - g x)) := by
  have hts : (∑' y, cycle6Weight x y * (f y - f x) * (g y - g x)) =
      ∑' y, cycle6Weight x y * ((f y - f x) * (g y - g x)) :=
    tsum_congr fun _ ↦ mul_assoc _ _ _
  rw [beGammaBilin_def, cycle6UnitMeasure_apply, inv_one, mul_one, hts, tsum_cycle6Weight_mul]

private lemma beGamma_cycle6Weight (f : Fin 6 → ℝ) (x : Fin 6) :
    beGamma cycle6Weight cycle6UnitMeasure f x =
      (1 / 2 : ℝ) * ((f (x - 1) - f x) ^ 2 + (f (x + 1) - f x) ^ 2) := by
  rw [beGamma_def, beGammaBilin_cycle6Weight]
  ring

/-- Exact Bakry–Émery $\Gamma_2$ identity on $C_6$:
$\Gamma_2 f(x) = \frac{1}{4}(f(x+2)-2f(x+1)+f(x))^2 + \frac{1}{4}(f(x-2)-2f(x-1)+f(x))^2
+ \frac{1}{2}(\Delta f(x))^2$. -/
theorem beGamma2_cycle6Weight (f : Fin 6 → ℝ) (x : Fin 6) :
    beGamma2 cycle6Weight cycle6UnitMeasure f x =
      (1 / 4 : ℝ) * (f (x + 2) - 2 * f (x + 1) + f x) ^ 2 +
        (1 / 4 : ℝ) * (f (x - 2) - 2 * f (x - 1) + f x) ^ 2 +
        (1 / 2 : ℝ) * (measureLaplacian cycle6Weight cycle6UnitMeasure f x) ^ 2 := by
  rw [beGamma2_def, measureLaplacian_cycle6Weight, beGammaBilin_cycle6Weight,
    beGamma_cycle6Weight, beGamma_cycle6Weight, beGamma_cycle6Weight,
    measureLaplacian_cycle6Weight, measureLaplacian_cycle6Weight,
    measureLaplacian_cycle6Weight]
  obtain ⟨_, h1, h2, h3, h4⟩ := cycle6_shift_rels x
  rw [h1, h2, h3, h4]
  have hid := path_gamma2_identity (f x) (f (x - 1)) (f (x + 1)) (f (x - 2)) (f (x + 2))
  linarith

/-- On the six-vertex cycle $C_6$, `(cycle6Weight, cycle6UnitMeasure)` satisfies $CD(K, 2)$ for
every curvature bound $K \le 0$. -/
theorem cycle6Weight_satisfiesCD_nonpos_two :
    ∀ K ≤ 0, SatisfiesCD cycle6Weight cycle6UnitMeasure K 2 := by
  intro K hK f _ x
  have hγ : 0 ≤ beGamma cycle6Weight cycle6UnitMeasure f x :=
    beGamma_nonneg isGraphWeight_cycle6Weight (cycle6UnitMeasure_apply x ▸ zero_le_one) f
  have hmul : K * beGamma cycle6Weight cycle6UnitMeasure f x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hK hγ
  rw [beGamma2_cycle6Weight]
  linarith [sq_nonneg (f (x + 2) - 2 * f (x + 1) + f x),
    sq_nonneg (f (x - 2) - 2 * f (x - 1) + f x)]

/-- On the six-vertex cycle $C_6$, `(cycle6Weight, cycle6UnitMeasure)` satisfies $CD(0, 2)$. -/
theorem cycle6Weight_satisfiesCD_zero_two :
    SatisfiesCD cycle6Weight cycle6UnitMeasure 0 2 :=
  cycle6Weight_satisfiesCD_nonpos_two 0 le_rfl

private def cycle6Shift (k : Fin 6) : SimpleGraph.cycleGraph 6 ≃g SimpleGraph.cycleGraph 6 where
  toFun x := x + k
  invFun x := x - k
  left_inv x := add_sub_cancel_right x k
  right_inv x := sub_add_cancel x k
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]

private lemma cycle6_edist_zero_le_three (k : Fin 6) :
    (SimpleGraph.cycleGraph 6).edist 0 k ≤ 3 := by
  fin_cases k
  · simp
  · exact (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
      SimpleGraph.Walk.nil).edist_le.trans (by decide)
  · exact (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2)
        SimpleGraph.Walk.nil)).edist_le.trans (by decide)
  · exact (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3)
          SimpleGraph.Walk.nil))).edist_le.trans (by decide)
  · exact (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 5 4)
        SimpleGraph.Walk.nil)).edist_le.trans (by decide)
  · exact (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5)
      SimpleGraph.Walk.nil).edist_le.trans (by decide)

private lemma cycle6_ediam_eq_three : (SimpleGraph.cycleGraph 6).ediam = 3 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_) ?_
  · have hshift := (cycle6Shift (-x)).edist_eq x y
    change (SimpleGraph.cycleGraph 6).edist (x + -x) (y + -x) =
        (SimpleGraph.cycleGraph 6).edist x y at hshift
    rw [add_neg_cancel] at hshift
    rw [← hshift]
    exact cycle6_edist_zero_le_three (y + -x)
  · have h2 : (2 : ℕ∞) < (SimpleGraph.cycleGraph 6).edist 0 3 := by
      rw [SimpleGraph.two_lt_edist_iff]
      refine ⟨by decide, by decide, ?_⟩
      ext z
      simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
      revert z
      decide
    exact (Order.add_one_le_of_lt h2).trans SimpleGraph.edist_le_ediam

/-- The combinatorial diameter of `cycle6Weight` equals `3`. -/
theorem combDiam_cycle6Weight : combDiam isGraphWeight_cycle6Weight = 3 := by
  have hne : (SimpleGraph.cycleGraph 6).ediam ≠ ⊤ := by
    rw [cycle6_ediam_eq_three]
    exact ENat.natCast_ne_top 3
  have hcoe : ((SimpleGraph.cycleGraph 6).diam : ℕ∞) = 3 :=
    (SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne).trans cycle6_ediam_eq_three
  have hdiam : (SimpleGraph.cycleGraph 6).diam = 3 := Nat.cast_injective hcoe
  rw [combDiam_def, supportGraph_cycle6Weight, hdiam]
  norm_num

/-- The extended combinatorial diameter of `cycle6Weight` equals `3`. -/
theorem combEDiam_cycle6Weight : combEDiam isGraphWeight_cycle6Weight = 3 := by
  have hfin : (supportGraph cycle6Weight isGraphWeight_cycle6Weight).ediam ≠ ⊤ := by
    rw [supportGraph_cycle6Weight, cycle6_ediam_eq_three]
    exact ENat.natCast_ne_top 3
  rw [combEDiam_eq_ofReal_combDiam isGraphWeight_cycle6Weight connected_cycle6Weight hfin,
    combDiam_cycle6Weight]
  norm_num

/-- At `K = 0, n = 2`, the six-vertex cycle $C_6$ satisfies all stated assumptions of the
curvature-dimension diameter bound while `combDiam = 3` violates the literal `K = 0` formula. -/
theorem coro1_10_false_on_cycle6 :
    IsGraphWeight cycle6Weight ∧
    Nonempty (supportGraph cycle6Weight isGraphWeight_cycle6Weight).LocallyFinite ∧
    (supportGraph cycle6Weight isGraphWeight_cycle6Weight).Connected ∧
    IsCompleteGraph cycle6Weight cycle6UnitMeasure ∧
    IsNonDegenerateMeasure cycle6UnitMeasure ∧
    SatisfiesCD cycle6Weight cycle6UnitMeasure 0 2 ∧
    HasBoundedNormDeg cycle6Weight cycle6UnitMeasure ∧
    combDiam isGraphWeight_cycle6Weight = 3 ∧
    ¬ (combDiam isGraphWeight_cycle6Weight ≤
      Real.sqrt (2 * 2 * maxNormDeg cycle6Weight cycle6UnitMeasure / 0) *
        Real.arcsin
          (1 / Real.sqrt (0 * 2 / (2 * maxNormDeg cycle6Weight cycle6UnitMeasure) + 1))) := by
  refine ⟨isGraphWeight_cycle6Weight, locallyFinite_cycle6Weight, connected_cycle6Weight,
    isCompleteGraph_cycle6Weight, isNonDegenerateMeasure_cycle6UnitMeasure,
    cycle6Weight_satisfiesCD_zero_two, hasBoundedNormDeg_cycle6Weight,
    combDiam_cycle6Weight, ?_⟩
  rw [div_zero, Real.sqrt_zero, zero_mul, combDiam_cycle6Weight]
  norm_num

/-- Extended-diameter version of `coro1_10_false_on_cycle6` at `K = 0, n = 2`. -/
theorem coro1_10_ediam_false_on_cycle6 :
    ¬ (combEDiam isGraphWeight_cycle6Weight ≤
      ENNReal.ofReal
        (Real.sqrt (2 * 2 * maxNormDeg cycle6Weight cycle6UnitMeasure / 0) *
          Real.arcsin
            (1 / Real.sqrt (0 * 2 / (2 * maxNormDeg cycle6Weight cycle6UnitMeasure) + 1)))) := by
  rw [div_zero, Real.sqrt_zero, zero_mul, ENNReal.ofReal_zero, combEDiam_cycle6Weight]
  norm_num

end Cycle6

end Papers.arxiv_2405_11174
