module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ivanov, D. Kamburova, N. Zlateva, "On
   Long Orbit Empty Value (LOEV) principle", arXiv:2407.07189, https://arxiv.org/abs/2407.07189,
   DOI: https://doi.org/10.1080/02331934.2026.2661838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Bounded Equivalent Metric, Reciprocal Boundary Distance, and $G_\delta$ Premetrics

This module formalizes, under standard Lean axioms, the metric and analytic constructions used in
Section 5 of M. Ivanov, D. Kamburova, and N. Zlateva, *On Long Orbit Empty Value (LOEV) principle*
(`arXiv:2407.07189`) to build a bounded, continuous, and $\Sigma_g$-complete premetric on a
countable intersection $Y = \bigcap_{n=0}^\infty U_n$ of open sets in a complete metric space $X$.

## Main declarations

- **Summability comparison**:
  - `Papers.«arxiv-2407.07189».summable_div_one_add_iff`: for $a_i \ge 0$,
    $\sum_i \frac{a_i}{1 + a_i} < \infty \iff \sum_i a_i < \infty$.
- **Bounded equivalent metric $d / (1 + d)$**:
  - `Papers.«arxiv-2407.07189».boundedMetricDist`, `boundedMetricDist_nonneg`,
    `boundedMetricDist_lt_one`, `boundedMetricDist_le_dist`, `boundedMetricDist_self`,
    `boundedMetricDist_eq_zero_iff`, `boundedMetricDist_pos_iff`, `boundedMetricDist_comm`,
    `boundedMetricDist_triangle`, `continuous_boundedMetricDist`,
    `summable_boundedMetricDist_iff`.
- **Reciprocal boundary distance and closed sublevel sets**:
  - `Papers.«arxiv-2407.07189».invInfDist`, `invInfDist_nonneg`, `invInfDist_eq_of_nonempty`,
    `invInfDist_eq_zero_of_not_nonempty`, `invInfDist_univ`, `invInfDist_pos`,
    `continuousAt_invInfDist`, `continuousOn_invInfDist`.
  - `Papers.«arxiv-2407.07189».invInfDistSublevel`, `mem_invInfDistSublevel`,
    `isClosed_invInfDistSublevel`.
- **$G_\delta$ premetrics and $\Sigma_g$-completeness on $Y = \bigcap_n U_n$**:
  - `Papers.«arxiv-2407.07189».gDeltaPremetric`, `Papers.«arxiv-2407.07189».gDeltaPremetricRaw`,
    `gDeltaPremetric_nonneg`, `gDeltaPremetricRaw_nonneg`, `gDeltaPremetric_self`,
    `gDeltaPremetricRaw_self`, `gDeltaPremetric_eq_zero_iff`, `gDeltaPremetricRaw_eq_zero_iff`,
    `gDeltaPremetric_pos_iff`, `gDeltaPremetricRaw_pos_iff`, `gDeltaPremetric_symm`,
    `gDeltaPremetricRaw_symm`, `gDeltaPremetric_triangle`, `gDeltaPremetricRaw_triangle`,
    `gDeltaPremetric_lt_two`, `gDeltaPremetric_le_two`, `gDeltaPremetric_le_gDeltaPremetricRaw`,
    `continuousOn_gDeltaPremetric`, `continuousOn_gDeltaPremetricRaw`,
    `continuous_gDeltaPremetric_subtype`, `continuous_gDeltaPremetricRaw_subtype`,
    `continuous_gDeltaPremetric_subtype_right`, `continuous_gDeltaPremetricRaw_subtype_right`.
  - `Papers.«arxiv-2407.07189».tendsto_mem_iInter_of_summable_gDeltaPremetric`,
    `Papers.«arxiv-2407.07189».tendsto_mem_iInter_of_summable_gDeltaPremetricRaw`:
    every sequence in $Y = \bigcap_n U_n$ with finite $g$-length converges to a point in $Y$.

## Source correspondence

Formalizes the metric and analysis components of Section 5 (`\label{sec:gd}`, lines 732–815) of
`LOEV-arxive.tex` (`arXiv:2407.07189`):
- Bounded metric $d(x, y) / (1 + d(x, y))$ (line 742): `boundedMetricDist`.
- Reciprocal distance $\varphi_n(x) = 1 / d(x, X \setminus U_n)$ (lines 744–751): `invInfDist`,
  with the vacuous-complement case $U = X$ assigned value $0$.
- Premetric $g$ of `\label{eq:gd-g-def}` (line 755): `gDeltaPremetric` (over `boundedMetricDist`)
  and `gDeltaPremetricRaw` (over raw `dist`), shifting the paper's $1$-based index $n \ge 1$ to
  $n : \mathbb{N}$ via $2^{n + 1}$.
- Lemma `\label{lem:gd}` (lines 761–773): `summable_div_one_add_iff`.
- Lemma `\label{lem:gd-2}` (lines 774–786): `invInfDistSublevel` and `isClosed_invInfDistSublevel`
  (proved for all $K : \mathbb{R}$, generalizing $K > 0$).
- Core convergence step of Proposition `\label{pro:gd}` (lines 789–815):
  `tendsto_mem_iInter_of_summable_gDeltaPremetric` and
  `tendsto_mem_iInter_of_summable_gDeltaPremetricRaw`.

-/

@[expose] public section

namespace Papers.arxiv_2407_07189

open Filter Set Topology

/-! ### Compression $t \mapsto t / (1 + t)$ and summability comparison -/

private lemma div_one_add_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ a / (1 + a) :=
  div_nonneg ha (by linarith)

private lemma div_one_add_lt_one {a : ℝ} (ha : 0 ≤ a) : a / (1 + a) < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

private lemma div_one_add_le_self {a : ℝ} (ha : 0 ≤ a) : a / (1 + a) ≤ a :=
  div_le_self ha (by linarith)

private lemma div_one_add_eq_zero_iff {a : ℝ} (ha : 0 ≤ a) : a / (1 + a) = 0 ↔ a = 0 := by
  have hpos : (1 : ℝ) + a ≠ 0 := by linarith
  simp [div_eq_zero_iff, hpos]

private lemma div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

private lemma div_one_add_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ a + b) : c / (1 + c) ≤ a / (1 + a) + b / (1 + b) := by
  calc
    c / (1 + c) ≤ (a + b) / (1 + (a + b)) := div_one_add_mono hc h
    _ = a / (1 + a + b) + b / (1 + a + b) := by rw [← add_assoc, add_div]
    _ ≤ a / (1 + a) + b / (1 + b) := add_le_add
        (div_le_div_of_nonneg_left ha (by linarith) (by linarith))
        (div_le_div_of_nonneg_left hb (by linarith) (by linarith))

/-- Summability comparison for $t \mapsto t / (1 + t)$ on nonnegative sequences:
$\sum_{i=0}^\infty \frac{a_i}{1 + a_i} < \infty \iff \sum_{i=0}^\infty a_i < \infty$. -/
theorem summable_div_one_add_iff {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Summable (fun i ↦ a i / (1 + a i)) ↔ Summable a := by
  constructor
  · intro hsum
    have hlt : ∀ᶠ i in atTop, a i / (1 + a i) < 1 / 2 :=
      hsum.tendsto_atTop_zero (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [eventually_atTop] at hlt
    obtain ⟨N, hN⟩ := hlt
    have hshift : Summable (fun j ↦ 2 * (a (j + N) / (1 + a (j + N)))) :=
      (summable_nat_add_iff N).mpr (hsum.mul_left 2)
    have hle : ∀ j, a (j + N) ≤ 2 * (a (j + N) / (1 + a (j + N))) := by
      intro j
      have hj : a (j + N) / (1 + a (j + N)) < 1 / 2 := hN (j + N) (Nat.le_add_left N j)
      have hpos : 0 < 1 + a (j + N) := by linarith [ha (j + N)]
      have ha_lt : a (j + N) < 1 := by
        have := (div_lt_iff₀ hpos).mp hj
        linarith
      rw [mul_div_assoc', le_div_iff₀ hpos]
      nlinarith [ha (j + N)]
    exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun j ↦ ha (j + N)) hle hshift)
  · intro hsum
    exact Summable.of_nonneg_of_le (fun i ↦ div_one_add_nonneg (ha i))
      (fun i ↦ div_one_add_le_self (ha i)) hsum

/-! ### Bounded equivalent metric $d / (1 + d)$ -/

section BoundedMetric

variable {X : Type*}

section PseudoMetric

variable [PseudoMetricSpace X]

/-- Bounded equivalent distance $d(x, y) / (1 + d(x, y))$ on a pseudometric space. -/
noncomputable def boundedMetricDist (x y : X) : ℝ := dist x y / (1 + dist x y)

/-- Function-level unfolding of `boundedMetricDist`. -/
lemma boundedMetricDist_def :
    (boundedMetricDist : X → X → ℝ) = fun x y ↦ dist x y / (1 + dist x y) := rfl

@[simp, grind =]
lemma boundedMetricDist_apply (x y : X) :
    boundedMetricDist x y = dist x y / (1 + dist x y) := rfl

/-- `boundedMetricDist` is nonnegative. -/
theorem boundedMetricDist_nonneg {x y : X} : 0 ≤ boundedMetricDist x y :=
  div_one_add_nonneg dist_nonneg

/-- `boundedMetricDist` is strictly bounded above by `1`. -/
theorem boundedMetricDist_lt_one {x y : X} : boundedMetricDist x y < 1 :=
  div_one_add_lt_one dist_nonneg

/-- `boundedMetricDist x y` is bounded above by `dist x y`. -/
theorem boundedMetricDist_le_dist {x y : X} : boundedMetricDist x y ≤ dist x y :=
  div_one_add_le_self dist_nonneg

/-- `boundedMetricDist` vanishes on the diagonal. -/
theorem boundedMetricDist_self (x : X) : boundedMetricDist x x = 0 := by
  simp [boundedMetricDist_apply]

/-- `boundedMetricDist` is symmetric. -/
theorem boundedMetricDist_comm (x y : X) : boundedMetricDist x y = boundedMetricDist y x := by
  simp only [boundedMetricDist_apply, dist_comm]

/-- `boundedMetricDist` satisfies the triangle inequality. -/
theorem boundedMetricDist_triangle (x y z : X) :
    boundedMetricDist x z ≤ boundedMetricDist x y + boundedMetricDist y z :=
  div_one_add_triangle dist_nonneg dist_nonneg dist_nonneg (dist_triangle x y z)

/-- `boundedMetricDist` is jointly continuous on `X × X`. -/
theorem continuous_boundedMetricDist :
    Continuous (fun p : X × X ↦ boundedMetricDist p.1 p.2) := by
  simp_rw [boundedMetricDist_apply]
  refine continuous_dist.div (continuous_const.add continuous_dist) fun p ↦ ?_
  linarith [dist_nonneg (x := p.1) (y := p.2)]

/-- Summability of `boundedMetricDist (u i) (v i)` is equivalent to summability of
`dist (u i) (v i)`. -/
theorem summable_boundedMetricDist_iff {u v : ℕ → X} :
    Summable (fun i ↦ boundedMetricDist (u i) (v i)) ↔ Summable (fun i ↦ dist (u i) (v i)) := by
  simp_rw [boundedMetricDist_apply]
  exact summable_div_one_add_iff fun i ↦ dist_nonneg

end PseudoMetric

section Metric

variable [MetricSpace X]

/-- In a metric space, `boundedMetricDist x y = 0` iff `x = y`. -/
theorem boundedMetricDist_eq_zero_iff {x y : X} : boundedMetricDist x y = 0 ↔ x = y := by
  rw [boundedMetricDist_apply, div_one_add_eq_zero_iff dist_nonneg, dist_eq_zero]

/-- In a metric space, `0 < boundedMetricDist x y` iff `x ≠ y`. -/
theorem boundedMetricDist_pos_iff {x y : X} : 0 < boundedMetricDist x y ↔ x ≠ y :=
  boundedMetricDist_nonneg.lt_iff_ne'.trans boundedMetricDist_eq_zero_iff.not

end Metric

end BoundedMetric

/-! ### Reciprocal distance to the complement and closed sublevel sets -/

section InvInfDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Reciprocal distance $1 / d(x, U^c)$ from `x` to the complement of `U`, defined as `0` when
`Uᶜ` is empty ($U = \mathrm{univ}$). -/
noncomputable def invInfDist (U : Set X) (x : X) : ℝ := by
  classical exact if Uᶜ.Nonempty then (Metric.infDist x Uᶜ)⁻¹ else 0

/-- Definitional unfolding of `invInfDist`. -/
lemma invInfDist_def (U : Set X) (x : X) :
    invInfDist U x = by classical exact if Uᶜ.Nonempty then (Metric.infDist x Uᶜ)⁻¹ else 0 := rfl

/-- `invInfDist U x` is always nonnegative. -/
theorem invInfDist_nonneg {U : Set X} {x : X} : 0 ≤ invInfDist U x := by
  classical
  rw [invInfDist_def]
  split_ifs
  · exact inv_nonneg.mpr Metric.infDist_nonneg
  · exact le_rfl

/-- When `Uᶜ` is nonempty, `invInfDist U x = (Metric.infDist x Uᶜ)⁻¹`. -/
theorem invInfDist_eq_of_nonempty {U : Set X} {x : X} (hU : Uᶜ.Nonempty) :
    invInfDist U x = (Metric.infDist x Uᶜ)⁻¹ := by
  classical
  rw [invInfDist_def]
  split_ifs
  rfl

/-- When `Uᶜ` is empty, `invInfDist U x = 0`. -/
theorem invInfDist_eq_zero_of_not_nonempty {U : Set X} {x : X} (hU : ¬ Uᶜ.Nonempty) :
    invInfDist U x = 0 := by
  classical
  rw [invInfDist_def]
  split_ifs
  rfl

/-- On `Set.univ`, `invInfDist` vanishes identically. -/
@[simp, grind =]
theorem invInfDist_univ (x : X) : invInfDist (Set.univ : Set X) x = 0 :=
  invInfDist_eq_zero_of_not_nonempty (by simp)

/-- On an open set `U` with nonempty complement, `invInfDist U x` is strictly positive for every
`x ∈ U`. -/
theorem invInfDist_pos {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (hne : Uᶜ.Nonempty) :
    0 < invInfDist U x := by
  rw [invInfDist_eq_of_nonempty hne, inv_pos]
  exact (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (Set.notMem_compl_iff.mpr hx)

/-- When `U` is open, `invInfDist U` is continuous at every point of `U`. -/
theorem continuousAt_invInfDist {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ContinuousAt (invInfDist U) x := by
  by_cases hne : Uᶜ.Nonempty
  · have heq : invInfDist U = fun y ↦ (Metric.infDist y Uᶜ)⁻¹ :=
      funext fun y ↦ invInfDist_eq_of_nonempty hne
    rw [heq]
    refine Metric.continuousAt_inv_infDist_pt ?_
    rw [hU.isClosed_compl.closure_eq]
    simpa using hx
  · have heq : invInfDist U = fun _ ↦ 0 :=
      funext fun y ↦ invInfDist_eq_zero_of_not_nonempty hne
    rw [heq]
    exact continuousAt_const

/-- When `U` is open, `invInfDist U` is continuous on `U`. -/
theorem continuousOn_invInfDist {U : Set X} (hU : IsOpen U) :
    ContinuousOn (invInfDist U) U :=
  fun _ hx ↦ (continuousAt_invInfDist hU hx).continuousWithinAt

/-- Sublevel set $\{x \in U : \mathrm{invInfDist}\, U\, x \le K\}$. -/
def invInfDistSublevel (U : Set X) (K : ℝ) : Set X :=
  {x ∈ U | invInfDist U x ≤ K}

/-- Definitional unfolding of `invInfDistSublevel`. -/
lemma invInfDistSublevel_def (U : Set X) (K : ℝ) :
    invInfDistSublevel U K = {x ∈ U | invInfDist U x ≤ K} := rfl

@[simp, grind =]
lemma mem_invInfDistSublevel {U : Set X} {K : ℝ} {x : X} :
    x ∈ invInfDistSublevel U K ↔ x ∈ U ∧ invInfDist U x ≤ K := Iff.rfl

/-- For every open set `U` and every real `K`, the sublevel set
$\{x \in U : \mathrm{invInfDist}\, U\, x \le K\}$ is closed in `X`. -/
theorem isClosed_invInfDistSublevel {U : Set X} (hU : IsOpen U) {K : ℝ} :
    IsClosed (invInfDistSublevel U K) := by
  by_cases hne : Uᶜ.Nonempty
  · by_cases hK : 0 < K
    · have heq : invInfDistSublevel U K = {x : X | K⁻¹ ≤ Metric.infDist x Uᶜ} := by
        ext x
        rw [mem_invInfDistSublevel, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hx, hle⟩
          rw [invInfDist_eq_of_nonempty hne] at hle
          have hpos : 0 < Metric.infDist x Uᶜ :=
            (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (Set.notMem_compl_iff.mpr hx)
          exact (inv_le_comm₀ hpos hK).mp hle
        · intro hle
          have hpos : 0 < Metric.infDist x Uᶜ := lt_of_lt_of_le (inv_pos.mpr hK) hle
          have hx : x ∈ U :=
            Set.notMem_compl_iff.mp ((hU.isClosed_compl.notMem_iff_infDist_pos hne).mpr hpos)
          refine ⟨hx, ?_⟩
          rw [invInfDist_eq_of_nonempty hne]
          exact (inv_le_comm₀ hK hpos).mp hle
      rw [heq]
      exact isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    · push Not at hK
      have heq : invInfDistSublevel U K = ∅ := by
        ext x
        simp only [mem_invInfDistSublevel, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro hx
        exact lt_of_le_of_lt hK (invInfDist_pos hU hx hne)
      rw [heq]
      exact isClosed_empty
  · have hU_univ : U = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      exact hne ⟨x, hx⟩
    rw [hU_univ]
    by_cases hK : 0 ≤ K
    · have heq : invInfDistSublevel (Set.univ : Set X) K = Set.univ := by
        ext x
        simp only [mem_invInfDistSublevel, Set.mem_univ, invInfDist_univ, true_and, hK]
      rw [heq]
      exact isClosed_univ
    · push Not at hK
      have heq : invInfDistSublevel (Set.univ : Set X) K = ∅ := by
        ext x
        simp only [mem_invInfDistSublevel, Set.mem_univ, invInfDist_univ, true_and,
          Set.mem_empty_iff_false, not_le.mpr hK]
      rw [heq]
      exact isClosed_empty

end InvInfDist

/-! ### $G_\delta$ premetrics `gDeltaPremetric` and `gDeltaPremetricRaw` -/

section GDeltaPremetric

variable {X : Type*}

section PseudoMetric

variable [PseudoMetricSpace X]

private noncomputable def gDeltaTerm (U : ℕ → Set X) (n : ℕ) (x y : X) : ℝ :=
  |invInfDist (U n) x - invInfDist (U n) y| /
    ((2 : ℝ) ^ (n + 1) * (1 + |invInfDist (U n) x - invInfDist (U n) y|))

private lemma gDeltaTerm_eq (U : ℕ → Set X) (n : ℕ) (x y : X) :
    gDeltaTerm U n x y =
      (|invInfDist (U n) x - invInfDist (U n) y| /
        (1 + |invInfDist (U n) x - invInfDist (U n) y|)) / (2 : ℝ) ^ (n + 1) := by
  rw [gDeltaTerm, div_div, mul_comm]

private lemma gDeltaTerm_nonneg (U : ℕ → Set X) (n : ℕ) (x y : X) :
    0 ≤ gDeltaTerm U n x y := by
  rw [gDeltaTerm_eq]
  exact div_nonneg (div_one_add_nonneg (abs_nonneg _)) (by positivity)

private lemma gDeltaTerm_le_half_pow (U : ℕ → Set X) (n : ℕ) (x y : X) :
    gDeltaTerm U n x y ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  rw [gDeltaTerm_eq, one_div_pow]
  exact div_le_div_of_nonneg_right (div_one_add_lt_one (abs_nonneg _)).le (by positivity)

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  simp_rw [pow_succ']
  exact summable_geometric_two.mul_left (1 / 2)

private lemma tsum_half_pow_succ : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  simp_rw [pow_succ', tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma summable_gDeltaTerm (U : ℕ → Set X) (x y : X) :
    Summable (fun n : ℕ ↦ gDeltaTerm U n x y) :=
  Summable.of_nonneg_of_le (fun n ↦ gDeltaTerm_nonneg U n x y)
    (fun n ↦ gDeltaTerm_le_half_pow U n x y) summable_half_pow_succ

private lemma gDeltaTerm_triangle (U : ℕ → Set X) (n : ℕ) (x y z : X) :
    gDeltaTerm U n x z ≤ gDeltaTerm U n x y + gDeltaTerm U n y z := by
  simp_rw [gDeltaTerm_eq, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine div_one_add_triangle (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) ?_
  exact abs_sub_le _ _ _

private lemma continuousOn_gDeltaTerm {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) (n : ℕ) :
    ContinuousOn (fun p : X × X ↦ gDeltaTerm U n p.1 p.2) ((⋂ m, U m) ×ˢ (⋂ m, U m)) := by
  have hf1 : ContinuousOn (fun p : X × X ↦ invInfDist (U n) p.1) ((⋂ m, U m) ×ˢ (⋂ m, U m)) :=
    (continuousOn_invInfDist (hU n)).comp continuousOn_fst fun _ hp ↦ Set.mem_iInter.mp hp.1 n
  have hf2 : ContinuousOn (fun p : X × X ↦ invInfDist (U n) p.2) ((⋂ m, U m) ×ˢ (⋂ m, U m)) :=
    (continuousOn_invInfDist (hU n)).comp continuousOn_snd fun _ hp ↦ Set.mem_iInter.mp hp.2 n
  have habs : ContinuousOn (fun p : X × X ↦ |invInfDist (U n) p.1 - invInfDist (U n) p.2|)
      ((⋂ m, U m) ×ˢ (⋂ m, U m)) := (hf1.sub hf2).abs
  refine habs.div (continuousOn_const.mul (continuousOn_const.add habs)) fun p _ ↦ ?_
  positivity

private lemma continuousOn_gDeltaTail {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) :
    ContinuousOn (fun p : X × X ↦
      ∑' n : ℕ, |invInfDist (U n) p.1 - invInfDist (U n) p.2| /
        ((2 : ℝ) ^ (n + 1) * (1 + |invInfDist (U n) p.1 - invInfDist (U n) p.2|)))
      ((⋂ n, U n) ×ˢ (⋂ n, U n)) := by
  change ContinuousOn (fun p : X × X ↦ ∑' n : ℕ, gDeltaTerm U n p.1 p.2)
    ((⋂ n, U n) ×ˢ (⋂ n, U n))
  refine continuousOn_tsum (continuousOn_gDeltaTerm hU) summable_half_pow_succ fun n p _ ↦ ?_
  rw [Real.norm_of_nonneg (gDeltaTerm_nonneg U n p.1 p.2)]
  exact gDeltaTerm_le_half_pow U n p.1 p.2

/-- Bounded $G_\delta$ premetric on `X` associated to a sequence of sets `U : ℕ → Set X`, defined
using the bounded equivalent metric `boundedMetricDist`:
$$g(x, y) = \frac{d(x, y)}{1 + d(x, y)} +
  \sum_{n=0}^\infty \frac{\lvert \varphi_n(x) - \varphi_n(y) \rvert}
    {2^{n+1}(1 + \lvert \varphi_n(x) - \varphi_n(y) \rvert)}.$$ -/
noncomputable def gDeltaPremetric (U : ℕ → Set X) (x y : X) : ℝ :=
  boundedMetricDist x y +
    ∑' n : ℕ, |invInfDist (U n) x - invInfDist (U n) y| /
      ((2 : ℝ) ^ (n + 1) * (1 + |invInfDist (U n) x - invInfDist (U n) y|))

/-- Function-level unfolding of `gDeltaPremetric`. -/
lemma gDeltaPremetric_def (U : ℕ → Set X) :
    gDeltaPremetric U = fun x y ↦ boundedMetricDist x y +
      ∑' n : ℕ, |invInfDist (U n) x - invInfDist (U n) y| /
        ((2 : ℝ) ^ (n + 1) * (1 + |invInfDist (U n) x - invInfDist (U n) y|)) := rfl

@[simp, grind =]
lemma gDeltaPremetric_apply (U : ℕ → Set X) (x y : X) :
    gDeltaPremetric U x y = boundedMetricDist x y +
      ∑' n : ℕ, |invInfDist (U n) x - invInfDist (U n) y| /
        ((2 : ℝ) ^ (n + 1) * (1 + |invInfDist (U n) x - invInfDist (U n) y|)) := rfl

/-- Unbounded-metric variant of `gDeltaPremetric` using `dist x y` directly instead of
`boundedMetricDist x y`. -/
noncomputable def gDeltaPremetricRaw (U : ℕ → Set X) (x y : X) : ℝ :=
  dist x y +
    ∑' n : ℕ, |invInfDist (U n) x - invInfDist (U n) y| /
      ((2 : ℝ) ^ (n + 1) * (1 + |invInfDist (U n) x - invInfDist (U n) y|))

/-- Function-level unfolding of `gDeltaPremetricRaw`. -/
lemma gDeltaPremetricRaw_def (U : ℕ → Set X) :
    gDeltaPremetricRaw U = fun x y ↦ dist x y +
      ∑' n : ℕ, |invInfDist (U n) x - invInfDist (U n) y| /
        ((2 : ℝ) ^ (n + 1) * (1 + |invInfDist (U n) x - invInfDist (U n) y|)) := rfl

@[simp, grind =]
lemma gDeltaPremetricRaw_apply (U : ℕ → Set X) (x y : X) :
    gDeltaPremetricRaw U x y = dist x y +
      ∑' n : ℕ, |invInfDist (U n) x - invInfDist (U n) y| /
        ((2 : ℝ) ^ (n + 1) * (1 + |invInfDist (U n) x - invInfDist (U n) y|)) := rfl

/-- `gDeltaPremetric` is nonnegative everywhere. -/
theorem gDeltaPremetric_nonneg {U : ℕ → Set X} {x y : X} : 0 ≤ gDeltaPremetric U x y := by
  rw [gDeltaPremetric_apply]
  exact add_nonneg boundedMetricDist_nonneg (tsum_nonneg fun n ↦ gDeltaTerm_nonneg U n x y)

/-- `gDeltaPremetricRaw` is nonnegative everywhere. -/
theorem gDeltaPremetricRaw_nonneg {U : ℕ → Set X} {x y : X} : 0 ≤ gDeltaPremetricRaw U x y := by
  rw [gDeltaPremetricRaw_apply]
  exact add_nonneg dist_nonneg (tsum_nonneg fun n ↦ gDeltaTerm_nonneg U n x y)

/-- `gDeltaPremetric` vanishes on the diagonal. -/
theorem gDeltaPremetric_self (U : ℕ → Set X) (x : X) : gDeltaPremetric U x x = 0 := by
  simp [gDeltaPremetric_apply]

/-- `gDeltaPremetricRaw` vanishes on the diagonal. -/
theorem gDeltaPremetricRaw_self (U : ℕ → Set X) (x : X) : gDeltaPremetricRaw U x x = 0 := by
  simp [gDeltaPremetricRaw_apply]

/-- `gDeltaPremetric` is symmetric. -/
theorem gDeltaPremetric_symm (U : ℕ → Set X) (x y : X) :
    gDeltaPremetric U x y = gDeltaPremetric U y x := by
  simp only [gDeltaPremetric_apply, boundedMetricDist_comm, abs_sub_comm]

/-- `gDeltaPremetricRaw` is symmetric. -/
theorem gDeltaPremetricRaw_symm (U : ℕ → Set X) (x y : X) :
    gDeltaPremetricRaw U x y = gDeltaPremetricRaw U y x := by
  simp only [gDeltaPremetricRaw_apply, dist_comm, abs_sub_comm]

/-- `gDeltaPremetric` satisfies the triangle inequality. -/
theorem gDeltaPremetric_triangle (U : ℕ → Set X) (x y z : X) :
    gDeltaPremetric U x z ≤ gDeltaPremetric U x y + gDeltaPremetric U y z := by
  simp only [gDeltaPremetric_apply]
  have hsum :
      ∑' n : ℕ, gDeltaTerm U n x z ≤
        ∑' n : ℕ, gDeltaTerm U n x y + ∑' n : ℕ, gDeltaTerm U n y z := by
    rw [← (summable_gDeltaTerm U x y).tsum_add (summable_gDeltaTerm U y z)]
    exact (summable_gDeltaTerm U x z).tsum_le_tsum (fun n ↦ gDeltaTerm_triangle U n x y z)
      ((summable_gDeltaTerm U x y).add (summable_gDeltaTerm U y z))
  change boundedMetricDist x z + ∑' n : ℕ, gDeltaTerm U n x z ≤
    boundedMetricDist x y + ∑' n : ℕ, gDeltaTerm U n x y +
      (boundedMetricDist y z + ∑' n : ℕ, gDeltaTerm U n y z)
  linarith [boundedMetricDist_triangle x y z, hsum]

/-- `gDeltaPremetricRaw` satisfies the triangle inequality. -/
theorem gDeltaPremetricRaw_triangle (U : ℕ → Set X) (x y z : X) :
    gDeltaPremetricRaw U x z ≤ gDeltaPremetricRaw U x y + gDeltaPremetricRaw U y z := by
  simp only [gDeltaPremetricRaw_apply]
  have hsum :
      ∑' n : ℕ, gDeltaTerm U n x z ≤
        ∑' n : ℕ, gDeltaTerm U n x y + ∑' n : ℕ, gDeltaTerm U n y z := by
    rw [← (summable_gDeltaTerm U x y).tsum_add (summable_gDeltaTerm U y z)]
    exact (summable_gDeltaTerm U x z).tsum_le_tsum (fun n ↦ gDeltaTerm_triangle U n x y z)
      ((summable_gDeltaTerm U x y).add (summable_gDeltaTerm U y z))
  change dist x z + ∑' n : ℕ, gDeltaTerm U n x z ≤
    dist x y + ∑' n : ℕ, gDeltaTerm U n x y + (dist y z + ∑' n : ℕ, gDeltaTerm U n y z)
  linarith [dist_triangle x y z, hsum]

/-- `gDeltaPremetric` is strictly bounded above by `2`. -/
theorem gDeltaPremetric_lt_two (U : ℕ → Set X) (x y : X) : gDeltaPremetric U x y < 2 := by
  rw [gDeltaPremetric_apply]
  have htail :
      ∑' n : ℕ, gDeltaTerm U n x y ≤ 1 := by
    calc
      ∑' n : ℕ, gDeltaTerm U n x y ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
        (summable_gDeltaTerm U x y).tsum_le_tsum (fun n ↦ gDeltaTerm_le_half_pow U n x y)
          summable_half_pow_succ
      _ = 1 := tsum_half_pow_succ
  change boundedMetricDist x y + ∑' n : ℕ, gDeltaTerm U n x y < 2
  linarith [boundedMetricDist_lt_one (x := x) (y := y), htail]

/-- `gDeltaPremetric` is bounded above by `2`. -/
theorem gDeltaPremetric_le_two (U : ℕ → Set X) (x y : X) : gDeltaPremetric U x y ≤ 2 :=
  (gDeltaPremetric_lt_two U x y).le

/-- `boundedMetricDist x y ≤ gDeltaPremetric U x y`. -/
theorem boundedMetricDist_le_gDeltaPremetric (U : ℕ → Set X) (x y : X) :
    boundedMetricDist x y ≤ gDeltaPremetric U x y := by
  rw [gDeltaPremetric_apply]
  exact le_add_of_nonneg_right (tsum_nonneg fun n ↦ gDeltaTerm_nonneg U n x y)

/-- `dist x y ≤ gDeltaPremetricRaw U x y`. -/
theorem dist_le_gDeltaPremetricRaw (U : ℕ → Set X) (x y : X) :
    dist x y ≤ gDeltaPremetricRaw U x y := by
  rw [gDeltaPremetricRaw_apply]
  exact le_add_of_nonneg_right (tsum_nonneg fun n ↦ gDeltaTerm_nonneg U n x y)

/-- `gDeltaPremetric` is bounded above by `gDeltaPremetricRaw`. -/
theorem gDeltaPremetric_le_gDeltaPremetricRaw (U : ℕ → Set X) (x y : X) :
    gDeltaPremetric U x y ≤ gDeltaPremetricRaw U x y := by
  rw [gDeltaPremetric_apply, gDeltaPremetricRaw_apply]
  exact add_le_add (boundedMetricDist_le_dist (x := x) (y := y)) le_rfl

/-- When every `U n` is open, `gDeltaPremetric U` is jointly continuous on `Y ×ˢ Y`, where
`Y = ⋂ n, U n`. -/
theorem continuousOn_gDeltaPremetric {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) :
    ContinuousOn (fun p : X × X ↦ gDeltaPremetric U p.1 p.2) ((⋂ n, U n) ×ˢ (⋂ n, U n)) := by
  simp_rw [gDeltaPremetric_apply]
  exact continuous_boundedMetricDist.continuousOn.add (continuousOn_gDeltaTail hU)

/-- When every `U n` is open, `gDeltaPremetricRaw U` is jointly continuous on `Y ×ˢ Y`, where
`Y = ⋂ n, U n`. -/
theorem continuousOn_gDeltaPremetricRaw {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) :
    ContinuousOn (fun p : X × X ↦ gDeltaPremetricRaw U p.1 p.2) ((⋂ n, U n) ×ˢ (⋂ n, U n)) := by
  simp_rw [gDeltaPremetricRaw_apply]
  exact continuous_dist.continuousOn.add (continuousOn_gDeltaTail hU)

/-- When every `U n` is open, `gDeltaPremetric U` is jointly continuous on the subtype
`↥(⋂ n, U n) × ↥(⋂ n, U n)`. -/
theorem continuous_gDeltaPremetric_subtype {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) :
    Continuous (fun p : ↥(⋂ n, U n) × ↥(⋂ n, U n) ↦ gDeltaPremetric U p.1.1 p.2.1) :=
  (continuousOn_gDeltaPremetric hU).comp_continuous
    (continuous_subtype_val.prodMap continuous_subtype_val) fun p ↦ ⟨p.1.2, p.2.2⟩

/-- When every `U n` is open, `gDeltaPremetricRaw U` is jointly continuous on the subtype
`↥(⋂ n, U n) × ↥(⋂ n, U n)`. -/
theorem continuous_gDeltaPremetricRaw_subtype {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) :
    Continuous (fun p : ↥(⋂ n, U n) × ↥(⋂ n, U n) ↦ gDeltaPremetricRaw U p.1.1 p.2.1) :=
  (continuousOn_gDeltaPremetricRaw hU).comp_continuous
    (continuous_subtype_val.prodMap continuous_subtype_val) fun p ↦ ⟨p.1.2, p.2.2⟩

/-- For each fixed `x : ↥(⋂ n, U n)`, `y ↦ gDeltaPremetric U x.1 y.1` is continuous on
`↥(⋂ n, U n)`. -/
theorem continuous_gDeltaPremetric_subtype_right {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n))
    (x : ↥(⋂ n, U n)) :
    Continuous (fun y : ↥(⋂ n, U n) ↦ gDeltaPremetric U x.1 y.1) :=
  (continuous_gDeltaPremetric_subtype hU).comp (continuous_const.prodMk continuous_id)

/-- For each fixed `x : ↥(⋂ n, U n)`, `y ↦ gDeltaPremetricRaw U x.1 y.1` is continuous on
`↥(⋂ n, U n)`. -/
theorem continuous_gDeltaPremetricRaw_subtype_right {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n))
    (x : ↥(⋂ n, U n)) :
    Continuous (fun y : ↥(⋂ n, U n) ↦ gDeltaPremetricRaw U x.1 y.1) :=
  (continuous_gDeltaPremetricRaw_subtype hU).comp (continuous_const.prodMk continuous_id)

/-- Core convergence theorem in a complete pseudometric space (in particular, a complete metric
space): if each `U n` is open and a sequence `u : ℕ → X` lies in `⋂ n, U n` with finite
`gDeltaPremetric U`-length, then `u` converges to a point `x ∈ ⋂ n, U n`. -/
theorem tendsto_mem_iInter_of_summable_gDeltaPremetric [CompleteSpace X]
    {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) {u : ℕ → X} (hu : ∀ i, u i ∈ ⋂ n, U n)
    (hsum : Summable (fun i ↦ gDeltaPremetric U (u (i + 1)) (u i))) :
    ∃ x ∈ ⋂ n, U n, Tendsto u atTop (𝓝 x) := by
  have hbm : Summable (fun i ↦ boundedMetricDist (u (i + 1)) (u i)) :=
    Summable.of_nonneg_of_le (fun _ ↦ boundedMetricDist_nonneg)
      (fun i ↦ boundedMetricDist_le_gDeltaPremetric U (u (i + 1)) (u i)) hsum
  have hdist : Summable (fun i ↦ dist (u i) (u (i + 1))) := by
    simpa only [dist_comm] using summable_boundedMetricDist_iff.mp hbm
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
  refine ⟨x, Set.mem_iInter.mpr fun n ↦ ?_, hx_lim⟩
  let d : ℕ → ℝ := fun i ↦ |invInfDist (U n) (u (i + 1)) - invInfDist (U n) (u i)|
  have hterm : Summable (fun i ↦ gDeltaTerm U n (u (i + 1)) (u i)) := by
    refine Summable.of_nonneg_of_le (fun i ↦ gDeltaTerm_nonneg U n _ _) (fun i ↦ ?_) hsum
    calc
      gDeltaTerm U n (u (i + 1)) (u i)
          ≤ ∑' m : ℕ, gDeltaTerm U m (u (i + 1)) (u i) :=
        (summable_gDeltaTerm U (u (i + 1)) (u i)).le_tsum n fun m _ ↦ gDeltaTerm_nonneg U m _ _
      _ ≤ boundedMetricDist (u (i + 1)) (u i) + ∑' m : ℕ, gDeltaTerm U m (u (i + 1)) (u i) :=
        le_add_of_nonneg_left boundedMetricDist_nonneg
      _ = gDeltaPremetric U (u (i + 1)) (u i) := rfl
  have hdiv : Summable (fun i ↦ d i / (1 + d i)) := by
    have hmul := hterm.mul_left ((2 : ℝ) ^ (n + 1))
    refine hmul.congr fun i ↦ ?_
    have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    simp only [d, gDeltaTerm]
    field_simp [hpow]
  have hd_sum : Summable d := (summable_div_one_add_iff fun i ↦ abs_nonneg _).mp hdiv
  let K : ℝ := invInfDist (U n) (u 0) + ∑' i : ℕ, d i
  have hbound : ∀ i : ℕ, invInfDist (U n) (u i) ≤ K := by
    have htele : ∀ i : ℕ,
        invInfDist (U n) (u i) ≤ invInfDist (U n) (u 0) + ∑ j ∈ Finset.range i, d j := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        have hstep : invInfDist (U n) (u (i + 1)) - invInfDist (U n) (u i) ≤ d i := le_abs_self _
        linarith
    intro i
    exact (htele i).trans (add_le_add_right
      (hd_sum.sum_le_tsum (Finset.range i) fun _ _ ↦ abs_nonneg _) _)
  have hmem_sublevel : ∀ i : ℕ, u i ∈ invInfDistSublevel (U n) K :=
    fun i ↦ ⟨Set.mem_iInter.mp (hu i) n, hbound i⟩
  have hx_sublevel : x ∈ invInfDistSublevel (U n) K :=
    (isClosed_invInfDistSublevel (hU n)).mem_of_tendsto hx_lim (Eventually.of_forall hmem_sublevel)
  exact hx_sublevel.1

/-- Core convergence theorem for the raw distance variant `gDeltaPremetricRaw`. -/
theorem tendsto_mem_iInter_of_summable_gDeltaPremetricRaw [CompleteSpace X]
    {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) {u : ℕ → X} (hu : ∀ i, u i ∈ ⋂ n, U n)
    (hsum : Summable (fun i ↦ gDeltaPremetricRaw U (u (i + 1)) (u i))) :
    ∃ x ∈ ⋂ n, U n, Tendsto u atTop (𝓝 x) := by
  have hsum' : Summable (fun i ↦ gDeltaPremetric U (u (i + 1)) (u i)) :=
    Summable.of_nonneg_of_le (fun _ ↦ gDeltaPremetric_nonneg)
      (fun i ↦ gDeltaPremetric_le_gDeltaPremetricRaw U (u (i + 1)) (u i)) hsum
  exact tendsto_mem_iInter_of_summable_gDeltaPremetric hU hu hsum'

end PseudoMetric

section Metric

variable [MetricSpace X]

/-- In a metric space, `gDeltaPremetric U x y = 0` iff `x = y`. -/
theorem gDeltaPremetric_eq_zero_iff {U : ℕ → Set X} {x y : X} :
    gDeltaPremetric U x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle : boundedMetricDist x y ≤ 0 :=
      (boundedMetricDist_le_gDeltaPremetric U x y).trans_eq h
    exact boundedMetricDist_eq_zero_iff.mp (le_antisymm hle boundedMetricDist_nonneg)
  · rintro rfl
    exact gDeltaPremetric_self U x

/-- In a metric space, `gDeltaPremetricRaw U x y = 0` iff `x = y`. -/
theorem gDeltaPremetricRaw_eq_zero_iff {U : ℕ → Set X} {x y : X} :
    gDeltaPremetricRaw U x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle : dist x y ≤ 0 := (dist_le_gDeltaPremetricRaw U x y).trans_eq h
    exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)
  · rintro rfl
    exact gDeltaPremetricRaw_self U x

/-- In a metric space, `0 < gDeltaPremetric U x y` iff `x ≠ y`. -/
theorem gDeltaPremetric_pos_iff {U : ℕ → Set X} {x y : X} :
    0 < gDeltaPremetric U x y ↔ x ≠ y :=
  gDeltaPremetric_nonneg.lt_iff_ne'.trans gDeltaPremetric_eq_zero_iff.not

/-- In a metric space, `0 < gDeltaPremetricRaw U x y` iff `x ≠ y`. -/
theorem gDeltaPremetricRaw_pos_iff {U : ℕ → Set X} {x y : X} :
    0 < gDeltaPremetricRaw U x y ↔ x ≠ y :=
  gDeltaPremetricRaw_nonneg.lt_iff_ne'.trans gDeltaPremetricRaw_eq_zero_iff.not

end Metric

end GDeltaPremetric

end Papers.arxiv_2407_07189
