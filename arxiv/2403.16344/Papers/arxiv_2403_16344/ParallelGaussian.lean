module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Ali Khan, Raviraj Adve, "Percentile
   Optimization in Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate
   Maximization (and Everything in Between)", arXiv:2403.16344 (v1),
   https://arxiv.org/abs/2403.16344v1, DOI: https://doi.org/10.1109/TSP.2024.3372250. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16344.PercentileProperties

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-Least-Percentile Optimization for Parallel Gaussian Channels (Section III-A)

Formalizes Section III-A of `arXiv:2403.16344v1` under standard Lean axioms:
compactness, convexity, and existence of optimal power allocations on the sum-power simplex;
sum-rate and min-rate special cases; the concave-monotone vector composition rule and convexity
of the parallel Gaussian SLqP rate maximization program; monotonicity of optimal SLqP values in
the percentile number; and equalization of the $K - K_q + 1$ largest rates at any SLqP optimum
(both in sorted order and, under descending noise powers, across user indices $K_q, \ldots, K$).

## Main declarations

- **Feasible simplex, rate monotonicity, and existence of optima**:
  `Papers.arxiv_2403_16344.convex_parallelFeasibleSet`,
  `Papers.arxiv_2403_16344.isClosed_parallelFeasibleSet`,
  `Papers.arxiv_2403_16344.isCompact_parallelFeasibleSet`,
  `Papers.arxiv_2403_16344.nonempty_parallelFeasibleSet`,
  `Papers.arxiv_2403_16344.parallelRate_le_of_le`,
  `Papers.arxiv_2403_16344.parallelRate_lt_of_lt`,
  `Papers.arxiv_2403_16344.exists_isMaxOn_parallelSLqPObj`.
- **Sum-rate and min-rate special cases**:
  `Papers.arxiv_2403_16344.parallelSLqPObj_full_eq_sum`,
  `Papers.arxiv_2403_16344.parallelSLqPObj_one_eq_inf'`,
  `Papers.arxiv_2403_16344.isMaxOn_parallelSLqPObj_full_iff`,
  `Papers.arxiv_2403_16344.isMaxOn_parallelSLqPObj_one_iff`,
  `Papers.arxiv_2403_16344.isMaxOn_parallelSLqPObj_percentile_special_cases`.
- **Composition rule and program convexity**:
  `Papers.arxiv_2403_16344.concaveOn_comp_concaveOn_of_monotone`,
  `Papers.arxiv_2403_16344.concaveOn_parallelRate_nonneg`,
  `Papers.arxiv_2403_16344.concaveOn_parallelSLqPObj_nonneg`,
  `Papers.arxiv_2403_16344.concaveOn_parallelSLqPObj`,
  `Papers.arxiv_2403_16344.concaveOn_parallelSLqPObj_percentile`.
- **Ordering of optimal SLqP values**:
  `Papers.arxiv_2403_16344.parallelSLqPOptVal`,
  `Papers.arxiv_2403_16344.parallelSLqPOptVal_eq_of_isMaxOn`,
  `Papers.arxiv_2403_16344.parallelSLqPOptVal_mono`,
  `Papers.arxiv_2403_16344.parallelSLqPOptVal_le_of_percentileNum_lt`,
  `Papers.arxiv_2403_16344.parallelSLqPOptVal_one_le_full`.
- **Top-rate equalization at SLqP optima**:
  `Papers.arxiv_2403_16344.incSort_parallelRate_eq_of_isMaxOn_parallelSLqPObj`,
  `Papers.arxiv_2403_16344.parallelRate_eq_of_isMaxOn_parallelSLqPObj`,
  `Papers.arxiv_2403_16344.parallelRate_eq_of_isMaxOn_parallelSLqPObj_one`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2403.16344v1`, Section III-A, lines
  343–419): `\label{gaussian}`, Remark 1 (lines 361–366), Remark 2 and
  `\label{composition_rule}` (lines 368–388), `\label{ordering_by_percentile}` (lines 390–408),
  and `\label{largest_K_minus_Kq_rates_equal}` (lines 411–418).

## Formalization Notes

None in Section III-A.
-/

public section

namespace Papers.arxiv_2403_16344

open TauCeti

/-! ### 1. Feasible Simplex and Existence of Optimal Allocations -/

/-- The parallel Gaussian feasible simplex
$\mathcal{P} = \{ p \ge 0 \mid \sum_k p_k \le P_{\max} \}$ is convex. -/
theorem convex_parallelFeasibleSet (K : ℕ) (Pmax : ℝ) :
    Convex ℝ (parallelFeasibleSet K Pmax) := by
  intro p hp q hq a b ha hb hab
  rw [mem_parallelFeasibleSet_iff] at hp hq ⊢
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hp.1 k)) (mul_nonneg hb (hq.1 k)), ?_⟩
  calc
    ∑ k, (a • p + b • q) k = a * ∑ k, p k + b * ∑ k, q k := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * Pmax + b * Pmax :=
      add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
    _ = Pmax := by linear_combination Pmax * hab

/-- The parallel Gaussian feasible simplex is closed in $\mathbb{R}^K$. -/
theorem isClosed_parallelFeasibleSet (K : ℕ) (Pmax : ℝ) :
    IsClosed (parallelFeasibleSet K Pmax) := by
  let sumCLM : (Fin K → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin K, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
  have heq : parallelFeasibleSet K Pmax =
      (⋂ k : Fin K, {p : Fin K → ℝ | 0 ≤ p k}) ∩ {p : Fin K → ℝ | sumCLM p ≤ Pmax} := by
    ext p; simp [mem_parallelFeasibleSet_iff, sumCLM]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))
    (isClosed_le sumCLM.continuous continuous_const)

/-- The parallel Gaussian feasible simplex is compact in $\mathbb{R}^K$. -/
theorem isCompact_parallelFeasibleSet (K : ℕ) (Pmax : ℝ) :
    IsCompact (parallelFeasibleSet K Pmax) := by
  refine (isCompact_shortTermFeasibleSet K Pmax).of_isClosed_subset
    (isClosed_parallelFeasibleSet K Pmax) fun p hp ↦ ?_
  rw [mem_parallelFeasibleSet_iff] at hp
  exact mem_shortTermFeasibleSet_iff.mpr fun k ↦
    ⟨hp.1 k, (Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ k)).trans hp.2⟩

/-- For $P_{\max} \ge 0$, the parallel Gaussian feasible simplex is nonempty. -/
theorem nonempty_parallelFeasibleSet (K : ℕ) {Pmax : ℝ} (hP : 0 ≤ Pmax) :
    (parallelFeasibleSet K Pmax).Nonempty :=
  ⟨0, by simp [mem_parallelFeasibleSet_iff, hP]⟩

/-- User $k$'s parallel Gaussian rate is non-decreasing in transmit power $p_k$ when $z_k > 0$. -/
theorem parallelRate_le_of_le {K : ℕ} {z p q : Fin K → ℝ} {k : Fin K} (hzk : 0 < z k)
    (hpk : 0 ≤ p k) (hle : p k ≤ q k) : parallelRate z p k ≤ parallelRate z q k := by
  rw [parallelRate_apply, parallelRate_apply]
  exact Real.log_le_log (by linarith [div_nonneg hpk hzk.le])
    (by linarith [div_le_div_of_nonneg_right hle hzk.le])

/-- User $k$'s parallel Gaussian rate is strictly increasing in transmit power $p_k$ when
$z_k > 0$. -/
theorem parallelRate_lt_of_lt {K : ℕ} {z p q : Fin K → ℝ} {k : Fin K} (hzk : 0 < z k)
    (hpk : 0 ≤ p k) (hlt : p k < q k) : parallelRate z p k < parallelRate z q k := by
  rw [parallelRate_apply, parallelRate_apply]
  exact Real.log_lt_log (by linarith [div_nonneg hpk hzk.le])
    (by linarith [div_lt_div_of_pos_right hlt hzk])

/-- When $z_k > 0$, user $k$'s rate $p \mapsto \log(1 + p_k / z_k)$ is continuous on the
non-negative orthant $\mathbb{R}_+^K$. -/
theorem continuousOn_parallelRate_nonneg {K : ℕ} {z : Fin K → ℝ} {k : Fin K} (hzk : 0 < z k) :
    ContinuousOn (fun p : Fin K → ℝ ↦ parallelRate z p k) {p | ∀ j, 0 ≤ p j} := by
  have hcont : Continuous (fun p : Fin K → ℝ ↦ 1 + (z k)⁻¹ * p k) :=
    continuous_const.add (continuous_const.mul (continuous_apply k))
  have heq : (fun p : Fin K → ℝ ↦ parallelRate z p k) =
      fun p ↦ Real.log (1 + (z k)⁻¹ * p k) := by ext p; rw [parallelRate_apply, div_eq_inv_mul]
  rw [heq]
  exact ContinuousOn.log hcont.continuousOn fun p hp ↦ by
    linarith [mul_nonneg (inv_nonneg.mpr hzk.le) (hp k)]

/-- When $z_k > 0$, user $k$'s rate is continuous on `parallelFeasibleSet K Pmax`. -/
theorem continuousOn_parallelRate {K : ℕ} {z : Fin K → ℝ} {Pmax : ℝ} {k : Fin K}
    (hzk : 0 < z k) :
    ContinuousOn (fun p : Fin K → ℝ ↦ parallelRate z p k) (parallelFeasibleSet K Pmax) :=
  (continuousOn_parallelRate_nonneg hzk).mono fun _ hp ↦ (mem_parallelFeasibleSet_iff.mp hp).1

/-- When $z_k > 0$ for all $k$, the SLqP rate objective `parallelSLqPObj m z` is continuous on
`parallelFeasibleSet K Pmax`. -/
theorem continuousOn_parallelSLqPObj {K : ℕ} (m : ℕ) {z : Fin K → ℝ} (hz : ∀ k, 0 < z k)
    (Pmax : ℝ) : ContinuousOn (parallelSLqPObj m z) (parallelFeasibleSet K Pmax) := by
  have heq : parallelSLqPObj m z = slqp m ∘ parallelRate z := by
    ext p; exact parallelSLqPObj_def m z p
  rw [heq]
  exact (continuous_slqp m).comp_continuousOn
    (continuousOn_pi.mpr fun k ↦ continuousOn_parallelRate (hz k))

/-- Existence of a globally optimal power allocation for the parallel Gaussian SLqP rate
maximization problem whenever $P_{\max} \ge 0$ and $z_k > 0$ for all $k$. -/
theorem exists_isMaxOn_parallelSLqPObj {K : ℕ} (m : ℕ) {z : Fin K → ℝ} {Pmax : ℝ}
    (hP : 0 ≤ Pmax) (hz : ∀ k, 0 < z k) :
    ∃ p ∈ parallelFeasibleSet K Pmax,
      IsMaxOn (parallelSLqPObj m z) (parallelFeasibleSet K Pmax) p :=
  (isCompact_parallelFeasibleSet K Pmax).exists_isMaxOn (nonempty_parallelFeasibleSet K hP)
    (continuousOn_parallelSLqPObj m hz Pmax)

/-! ### 2. Sum-Rate and Min-Rate Special Cases -/

/-- When $m = K$, the parallel Gaussian SLqP objective equals the sum-rate $\sum_k r_k(p)$. -/
theorem parallelSLqPObj_full_eq_sum {K : ℕ} (z p : Fin K → ℝ) :
    parallelSLqPObj K z p = ∑ k, parallelRate z p k := by
  rw [parallelSLqPObj_def, slqp_full_eq_sum]

/-- When $m = 1$ and $K \ge 1$, the parallel Gaussian SLqP objective equals the minimum user rate
$\min_k r_k(p)$. -/
theorem parallelSLqPObj_one_eq_inf' {K : ℕ} [NeZero K] (z p : Fin K → ℝ) :
    parallelSLqPObj 1 z p = Finset.univ.inf' Finset.univ_nonempty (parallelRate z p) := by
  rw [parallelSLqPObj_def, slqp_one_eq_inf']

/-- Maximizing `parallelSLqPObj K z` over `parallelFeasibleSet K Pmax` is equivalent to sum-rate
maximization. -/
theorem isMaxOn_parallelSLqPObj_full_iff {K : ℕ} (z : Fin K → ℝ) (Pmax : ℝ) (p : Fin K → ℝ) :
    IsMaxOn (parallelSLqPObj K z) (parallelFeasibleSet K Pmax) p ↔
      IsMaxOn (fun q ↦ ∑ k, parallelRate z q k) (parallelFeasibleSet K Pmax) p := by
  rw [show parallelSLqPObj K z = fun q ↦ ∑ k, parallelRate z q k from
    funext (parallelSLqPObj_full_eq_sum z)]

/-- Maximizing `parallelSLqPObj 1 z` over `parallelFeasibleSet K Pmax` is equivalent to
minimum-rate maximization for $K \ge 1$. -/
theorem isMaxOn_parallelSLqPObj_one_iff {K : ℕ} [NeZero K] (z : Fin K → ℝ) (Pmax : ℝ)
    (p : Fin K → ℝ) :
    IsMaxOn (parallelSLqPObj 1 z) (parallelFeasibleSet K Pmax) p ↔
      IsMaxOn (fun q ↦ Finset.univ.inf' Finset.univ_nonempty (parallelRate z q))
        (parallelFeasibleSet K Pmax) p := by
  rw [show parallelSLqPObj 1 z =
    fun q ↦ Finset.univ.inf' Finset.univ_nonempty (parallelRate z q) from
      funext (parallelSLqPObj_one_eq_inf' z)]

/-- Percentile-parameterized equivalence of SLqP rate maximization to sum-rate maximization at
$q = 100$ and to minimum-rate maximization at $q = 100 / K$. -/
theorem isMaxOn_parallelSLqPObj_percentile_special_cases {K : ℕ} [NeZero K] (z : Fin K → ℝ)
    (Pmax : ℝ) (p : Fin K → ℝ) :
    (IsMaxOn (parallelSLqPObj (percentileNum K 100) z) (parallelFeasibleSet K Pmax) p ↔
      IsMaxOn (fun q ↦ ∑ k, parallelRate z q k) (parallelFeasibleSet K Pmax) p) ∧
    (IsMaxOn (parallelSLqPObj (percentileNum K (100 / (K : ℝ))) z)
        (parallelFeasibleSet K Pmax) p ↔
      IsMaxOn (fun q ↦ Finset.univ.inf' Finset.univ_nonempty (parallelRate z q))
        (parallelFeasibleSet K Pmax) p) := by
  have hK : 0 < K := NeZero.pos K
  rw [percentileNum_hundred hK, percentileNum_hundred_div hK]
  exact ⟨isMaxOn_parallelSLqPObj_full_iff z Pmax p, isMaxOn_parallelSLqPObj_one_iff z Pmax p⟩

/-! ### 3. Concave-Monotone Composition Rule and Convexity of the SLqP Program -/

/-- Vector composition rule for concave functions: if $h : \mathbb{R}^K \to \mathbb{R}$ is concave
and componentwise non-decreasing, and each $g_k : E \to \mathbb{R}$ is concave on a convex set $S$,
then $x \mapsto h(g_1(x), \ldots, g_K(x))$ is concave on $S$. -/
theorem concaveOn_comp_concaveOn_of_monotone {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    {S : Set E} (hS : Convex ℝ S) {h : (Fin K → ℝ) → ℝ} (hh_conc : ConcaveOn ℝ Set.univ h)
    (hh_mono : Monotone h) {g : Fin K → E → ℝ} (hg : ∀ k, ConcaveOn ℝ S (g k)) :
    ConcaveOn ℝ S (fun x ↦ h (fun k ↦ g k x)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : a • (fun k ↦ g k x) + b • (fun k ↦ g k y) ≤ fun k ↦ g k (a • x + b • y) :=
    fun k ↦ by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (hg k).2 hx hy ha hb hab
  exact (hh_conc.2 trivial trivial ha hb hab).trans (hh_mono hcomb)

/-- When $z_k > 0$, user $k$'s achievable rate $p \mapsto \log(1 + p_k / z_k)$ is concave on the
non-negative orthant $\mathbb{R}_+^K$. -/
theorem concaveOn_parallelRate_nonneg {K : ℕ} {z : Fin K → ℝ} {k : Fin K} (hzk : 0 < z k) :
    ConcaveOn ℝ {p : Fin K → ℝ | ∀ j, 0 ≤ p j} (fun p ↦ parallelRate z p k) := by
  have hconv : Convex ℝ {p : Fin K → ℝ | ∀ j, 0 ≤ p j} := fun p hp q hq a b ha hb _ j ↦
    add_nonneg (mul_nonneg ha (hp j)) (mul_nonneg hb (hq j))
  refine ⟨hconv, fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hup : 1 + p k / z k ∈ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_Ioi]; linarith [div_nonneg (hp k) hzk.le]
  have huq : 1 + q k / z k ∈ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_Ioi]; linarith [div_nonneg (hq k) hzk.le]
  have haff : a • (1 + p k / z k) + b • (1 + q k / z k) = 1 + (a • p + b • q) k / z k := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hzk.ne']; linear_combination z k * hab
  simp only [parallelRate_apply, ← haff]
  exact strictConcaveOn_log_Ioi.concaveOn.2 hup huq ha hb hab

/-- When $z_k > 0$ for all $k$, `parallelSLqPObj m z` is concave on the non-negative orthant
$\mathbb{R}_+^K$. -/
theorem concaveOn_parallelSLqPObj_nonneg {K : ℕ} (m : ℕ) {z : Fin K → ℝ} (hz : ∀ k, 0 < z k) :
    ConcaveOn ℝ {p : Fin K → ℝ | ∀ k, 0 ≤ p k} (parallelSLqPObj m z) := by
  have hconv : Convex ℝ {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := fun p hp q hq a b ha hb _ k ↦
    add_nonneg (mul_nonneg ha (hp k)) (mul_nonneg hb (hq k))
  rw [show parallelSLqPObj m z = fun p ↦ slqp m (fun k ↦ parallelRate z p k) from
    funext (parallelSLqPObj_def m z)]
  exact concaveOn_comp_concaveOn_of_monotone hconv (concaveOn_slqp m)
    (fun _ _ hxy ↦ slqp_mono m hxy) (fun k ↦ concaveOn_parallelRate_nonneg (hz k))

/-- When $z_k > 0$ for all $k$, `parallelSLqPObj m z` is concave on `parallelFeasibleSet K Pmax`,
establishing that the parallel Gaussian SLqP maximization problem is a convex program. -/
theorem concaveOn_parallelSLqPObj {K : ℕ} (m : ℕ) {z : Fin K → ℝ} (hz : ∀ k, 0 < z k)
    (Pmax : ℝ) : ConcaveOn ℝ (parallelFeasibleSet K Pmax) (parallelSLqPObj m z) :=
  (concaveOn_parallelSLqPObj_nonneg m hz).subset
    (fun _ hp ↦ (mem_parallelFeasibleSet_iff.mp hp).1) (convex_parallelFeasibleSet K Pmax)

/-- Concavity of the percentile-indexed SLqP objective `parallelSLqPObj (percentileNum K q) z` on
`parallelFeasibleSet K Pmax`. -/
theorem concaveOn_parallelSLqPObj_percentile {K : ℕ} (q : ℝ) {z : Fin K → ℝ}
    (hz : ∀ k, 0 < z k) (Pmax : ℝ) :
    ConcaveOn ℝ (parallelFeasibleSet K Pmax) (parallelSLqPObj (percentileNum K q) z) :=
  concaveOn_parallelSLqPObj (percentileNum K q) hz Pmax

/-! ### 4. Ordering of Optimal SLqP Objective Values -/

/-- Optimal objective value $f_{m,\mathrm{opt}} = \sup_{p \in \mathcal{P}} f_m(r(p))$ of the
parallel Gaussian SLqP rate maximization problem. -/
noncomputable def parallelSLqPOptVal {K : ℕ} (m : ℕ) (z : Fin K → ℝ) (Pmax : ℝ) : ℝ :=
  sSup (parallelSLqPObj m z '' parallelFeasibleSet K Pmax)

lemma parallelSLqPOptVal_def {K : ℕ} (m : ℕ) (z : Fin K → ℝ) (Pmax : ℝ) :
    parallelSLqPOptVal m z Pmax = sSup (parallelSLqPObj m z '' parallelFeasibleSet K Pmax) := by
  rfl

private lemma csSup_image_eq_of_isMaxOn {α : Type*} {s : Set α} {f : α → ℝ} {p : α}
    (hp_mem : p ∈ s) (hp_max : IsMaxOn f s p) : sSup (f '' s) = f p :=
  IsLUB.csSup_eq ⟨fun _ ⟨q, hq, hfq⟩ ↦ hfq ▸ isMaxOn_iff.mp hp_max q hq,
    fun _ hb ↦ hb ⟨p, hp_mem, rfl⟩⟩ ⟨f p, p, hp_mem, rfl⟩

/-- At any optimal solution $p \in \mathcal{P}$ of `parallelSLqPObj m z`, the supremum
`parallelSLqPOptVal m z Pmax` equals `parallelSLqPObj m z p`. -/
theorem parallelSLqPOptVal_eq_of_isMaxOn {K : ℕ} {m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ}
    {p : Fin K → ℝ} (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelSLqPObj m z) (parallelFeasibleSet K Pmax) p) :
    parallelSLqPOptVal m z Pmax = parallelSLqPObj m z p := by
  rw [parallelSLqPOptVal_def]; exact csSup_image_eq_of_isMaxOn hp_mem hp_max

/-- Monotonicity of the optimal SLqP value in the cardinality parameter $m$: for $P_{\max} \ge 0$,
$z_k > 0$, and $m_1 \le m_2$, $f_{m_1,\mathrm{opt}} \le f_{m_2,\mathrm{opt}}$. -/
theorem parallelSLqPOptVal_mono {K m₁ m₂ : ℕ} {z : Fin K → ℝ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (hz : ∀ k, 0 < z k) (hm : m₁ ≤ m₂) :
    parallelSLqPOptVal m₁ z Pmax ≤ parallelSLqPOptVal m₂ z Pmax := by
  obtain ⟨p₁, hp₁_mem, hp₁_max⟩ := exists_isMaxOn_parallelSLqPObj m₁ hP hz
  obtain ⟨p₂, hp₂_mem, hp₂_max⟩ := exists_isMaxOn_parallelSLqPObj m₂ hP hz
  rw [parallelSLqPOptVal_eq_of_isMaxOn hp₁_mem hp₁_max,
    parallelSLqPOptVal_eq_of_isMaxOn hp₂_mem hp₂_max]
  have hr_nonneg : 0 ≤ parallelRate z p₁ := fun k ↦
    parallelRate_nonneg (hz k) ((mem_parallelFeasibleSet_iff.mp hp₁_mem).1 k)
  have hstep : parallelSLqPObj m₁ z p₁ ≤ parallelSLqPObj m₂ z p₁ := by
    rw [parallelSLqPObj_def, parallelSLqPObj_def]; exact slqp_le_slqp_of_le hr_nonneg hm
  exact hstep.trans (isMaxOn_iff.mp hp₂_max p₁ hp₁_mem)

/-- Ordering of optimal SLqP values by the percentile number: if $K_{q_1} < K_{q_2}$, then
$f_{K_{q_1},\mathrm{opt}} \le f_{K_{q_2},\mathrm{opt}}$. -/
theorem parallelSLqPOptVal_le_of_percentileNum_lt {K : ℕ} {q₁ q₂ : ℝ} {z : Fin K → ℝ} {Pmax : ℝ}
    (hP : 0 ≤ Pmax) (hz : ∀ k, 0 < z k) (hlt : percentileNum K q₁ < percentileNum K q₂) :
    parallelSLqPOptVal (percentileNum K q₁) z Pmax ≤
      parallelSLqPOptVal (percentileNum K q₂) z Pmax :=
  parallelSLqPOptVal_mono hP hz hlt.le

/-- Special case of optimal-value ordering: the optimal minimum rate ($m = 1$) does not exceed the
optimal sum-rate ($m = K$). -/
theorem parallelSLqPOptVal_one_le_full {K : ℕ} {z : Fin K → ℝ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (hz : ∀ k, 0 < z k) :
    parallelSLqPOptVal 1 z Pmax ≤ parallelSLqPOptVal K z Pmax := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have heq : parallelSLqPObj 1 z = parallelSLqPObj 0 z := by
      ext p; rw [parallelSLqPObj_def, parallelSLqPObj_def, slqp_def, slqp_zero, prefixSum_def]
      simp
    rw [parallelSLqPOptVal_def, parallelSLqPOptVal_def, heq]
  · exact parallelSLqPOptVal_mono hP hz hK

/-! ### 5. Equalization of the $K - K_q + 1$ Largest Rates at SLqP Optima -/

private lemma apply_sort_eq_incSort {K : ℕ} (r : Fin K → ℝ) (i : Fin K) :
    r (Tuple.sort r i) = incSort r i := by
  rw [incSort_def]; rfl

private lemma incSort_nonneg_of_nonneg {K : ℕ} {r : Fin K → ℝ} (hr : ∀ k, 0 ≤ r k) (i : Fin K) :
    0 ≤ incSort r i := by
  rw [← apply_sort_eq_incSort]; exact hr _

private lemma card_filter_lt_eq' {K n : ℕ} (hn : n ≤ K) :
    (Finset.univ.filter fun i : Fin K ↦ i.val < n).card = n := by
  have hbij : (Finset.univ.filter fun i : Fin K ↦ i.val < n) =
      Finset.univ.map (Fin.castLEEmb hn) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma card_filter_ge_eq {K n : ℕ} (hn : n ≤ K) :
    (Finset.univ.filter fun i : Fin K ↦ n ≤ i.val).card = K - n := by
  let emb : Fin (K - n) ↪ Fin K :=
    ⟨fun j ↦ ⟨n + j.val, by omega⟩,
      fun j₁ j₂ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hbij : (Finset.univ.filter fun i : Fin K ↦ n ≤ i.val) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val - n, by omega⟩, Fin.ext (by change n + (i.val - n) = i.val; omega)⟩,
      fun ⟨j, hj⟩ ↦ by subst hj; change n ≤ n + j.val; omega⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma card_le_incSort_ge {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) (r : Fin K → ℝ) :
    m ≤ (Finset.univ.filter fun k : Fin K ↦ r k ≤ incSort r ⟨m - 1, by omega⟩).card := by
  let A : Finset (Fin K) :=
    (Finset.univ.filter fun i : Fin K ↦ i.val < m).map (Tuple.sort r).toEmbedding
  have hA_sub : A ⊆ Finset.univ.filter fun k : Fin K ↦ r k ≤ incSort r ⟨m - 1, by omega⟩ := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    have hi_lt : i.val < m := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Equiv.toEmbedding_apply, apply_sort_eq_incSort]
    exact incSort_monotone r (Fin.le_def.mpr (by change i.val ≤ m - 1; omega))
  have hA_card : A.card = m := by rw [Finset.card_map, card_filter_lt_eq' hmK]
  exact hA_card.symm.trans_le (Finset.card_le_card hA_sub)

private lemma slqp_lt_sum_of_not_subset_le {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (r : Fin K → ℝ) {S : Finset (Fin K)} (hScard : S.card = m)
    (hnot : ¬ S ⊆ Finset.univ.filter (fun k : Fin K ↦ r k ≤ incSort r ⟨m - 1, by omega⟩)) :
    slqp m r < ∑ k ∈ S, r k := by
  classical
  set v := incSort r ⟨m - 1, by omega⟩
  set L := Finset.univ.filter fun k : Fin K ↦ r k ≤ v
  have hL_card : m ≤ L.card := card_le_incSort_ge hm1 hmK r
  obtain ⟨k₁, hk₁S, hk₁L⟩ := Finset.not_subset.mp hnot
  have hk₁_gt : v < r k₁ :=
    not_le.mp fun hle ↦ hk₁L (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  have hnotLS : ¬ L ⊆ S := by
    intro hLS
    have hcard := Finset.card_le_card (s := L) (t := S.erase k₁) fun k hk ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hk₁L (h ▸ hk), hLS hk⟩
    rw [Finset.card_erase_of_mem hk₁S, hScard] at hcard; omega
  obtain ⟨k₂, hk₂L, hk₂S⟩ := Finset.not_subset.mp hnotLS
  have hk₂_le : r k₂ ≤ v := (Finset.mem_filter.mp hk₂L).2
  let S' : Finset (Fin K) := insert k₂ (S.erase k₁)
  have hk₂_erase : k₂ ∉ S.erase k₁ := fun h ↦ hk₂S (Finset.mem_of_mem_erase h)
  have hS'_card : S'.card = m := by
    rw [Finset.card_insert_of_notMem hk₂_erase, Finset.card_erase_of_mem hk₁S, hScard]; omega
  have hsum_S' : ∑ k ∈ S', r k = r k₂ + ∑ k ∈ S.erase k₁, r k := Finset.sum_insert hk₂_erase
  have hsum_S : ∑ k ∈ S, r k = r k₁ + ∑ k ∈ S.erase k₁, r k :=
    (Finset.add_sum_erase S r hk₁S).symm
  have hle : slqp m r ≤ ∑ k ∈ S', r k := hS'_card ▸ slqp_le_sum_subset r S'
  linarith

private noncomputable def shiftPower {K : ℕ} (p : Fin K → ℝ) (k₀ : Fin K)
    (U : Finset (Fin K)) (ε : ℝ) (k : Fin K) : ℝ :=
  p k - (if k = k₀ then ε else 0) + (if k ∈ U then ε / (U.card : ℝ) else 0)

private lemma shiftPower_mem {K : ℕ} {Pmax : ℝ} {p : Fin K → ℝ}
    (hp_mem : p ∈ parallelFeasibleSet K Pmax) {k₀ : Fin K} {U : Finset (Fin K)}
    (hk₀U : k₀ ∉ U) (hU_ne : U.Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) (hεp : ε ≤ p k₀) :
    shiftPower p k₀ U ε ∈ parallelFeasibleSet K Pmax := by
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
  have hdiv_nn : 0 ≤ ε / (U.card : ℝ) := div_nonneg hε0 hU_pos.le
  rw [mem_parallelFeasibleSet_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hpk := hp_nn k
    by_cases hk : k = k₀
    · subst hk; simp only [shiftPower, ↓reduceIte, hk₀U, add_zero]; linarith
    · by_cases hkU : k ∈ U <;>
        simp only [shiftPower, hk, hkU, ↓reduceIte, sub_zero, add_zero] <;> linarith
  · have hsum : ∑ k, shiftPower p k₀ U ε k = ∑ k, p k := by
      simp only [shiftPower, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hU_pos.ne']; ring
    exact hsum.trans_le hp_sum

/-- At any optimal solution $p \in \mathcal{P}$ of `parallelSLqPObj m z` ($1 \le m \le K$,
$z_k > 0$), the $K - m + 1$ largest sorted rates all equal the $m^{\mathrm{th}}$ smallest rate
$r^\uparrow_m(p)$. -/
theorem incSort_parallelRate_eq_of_isMaxOn_parallelSLqPObj {K m : ℕ} {z : Fin K → ℝ}
    {Pmax : ℝ} {p : Fin K → ℝ} (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelSLqPObj m z) (parallelFeasibleSet K Pmax) p)
    {j : Fin K} (hj : m - 1 ≤ j.val) :
    incSort (parallelRate z p) j = incSort (parallelRate z p) ⟨m - 1, by omega⟩ := by
  classical
  set r := parallelRate z p
  set v := incSort r ⟨m - 1, by omega⟩
  have hle_j : v ≤ incSort r j := incSort_monotone r (Fin.le_def.mpr hj)
  by_contra hne
  have hgt_j : v < incSort r j := lt_of_le_of_ne hle_j (Ne.symm hne)
  obtain ⟨hp_nn, _⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ parallelRate_nonneg (hz k) (hp_nn k)
  let k₀ : Fin K := Tuple.sort r j
  have hrk₀ : v < r k₀ := by simpa only [k₀, apply_sort_eq_incSort] using hgt_j
  have hv_nn : 0 ≤ v := incSort_nonneg_of_nonneg hr_nn _
  have hpk₀_pos : 0 < p k₀ := by
    by_contra hnp
    have hpk₀_zero : p k₀ = 0 := le_antisymm (not_lt.mp hnp) (hp_nn k₀)
    have hrk₀_zero : r k₀ = 0 := by simp [r, parallelRate_apply, hpk₀_zero]
    linarith
  let L : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ r k ≤ v
  have hk₀_notL : k₀ ∉ L := by simp [L, not_le.mpr hrk₀]
  have hL_card : m ≤ L.card := card_le_incSort_ge hm1 hmK r
  have hL_ne : L.Nonempty := Finset.card_pos.mp (by omega)
  have hL_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL_ne.card_pos
  let ℱ₀ : Finset (Finset (Fin K)) := (Finset.univ.powersetCard m).filter fun S ↦ k₀ ∈ S
  let Δ : ℝ := if hℱ : ℱ₀.Nonempty then ℱ₀.inf' hℱ (fun S ↦ (∑ k ∈ S, r k) - slqp m r) else 1
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]; split_ifs with hℱ
    · rw [Finset.lt_inf'_iff]; intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      exact sub_pos.mpr
        (slqp_lt_sum_of_not_subset_le hm1 hmK r hS.1.2 fun hsub ↦ hk₀_notL (hsub hS.2))
    · exact zero_lt_one
  let ε : ℝ := min (p k₀) (z k₀ * Δ / 2)
  have hzk₀ : 0 < z k₀ := hz k₀
  have hε_pos : 0 < ε := lt_min hpk₀_pos (by positivity)
  have hε_le : ε ≤ p k₀ := min_le_left _ _
  have hε_bound : ε / z k₀ < Δ := by
    rw [div_lt_iff₀ hzk₀]; linarith [min_le_right (p k₀) (z k₀ * Δ / 2)]
  let q := shiftPower p k₀ L ε
  have hq_mem : q ∈ parallelFeasibleSet K Pmax :=
    shiftPower_mem hp_mem hk₀_notL hL_ne hε_pos.le hε_le
  have hdrop : r k₀ - parallelRate z q k₀ < Δ := by
    have hqk₀ : q k₀ = p k₀ - ε := by simp [q, shiftPower, hk₀_notL]
    set u := 1 + p k₀ / z k₀; set w := 1 + (p k₀ - ε) / z k₀
    have hw_ge_one : 1 ≤ w := by linarith [div_nonneg (sub_nonneg.mpr hε_le) hzk₀.le]
    have hw_pos : 0 < w := by linarith
    have hu_pos : 0 < u := by linarith [div_nonneg (hp_nn k₀) hzk₀.le]
    have huw : u - w = ε / z k₀ := by simp only [u, w]; field_simp [hzk₀.ne']; ring
    have hlog_diff : r k₀ - parallelRate z q k₀ = Real.log (u / w) := by
      simp only [r, parallelRate_apply, hqk₀, u, w, Real.log_div hu_pos.ne' hw_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hw_pos)
    have h2 : u / w - 1 = (u - w) / w := by field_simp [hw_pos.ne']
    have h3 : (u - w) / w ≤ u - w := div_le_self (by rw [huw]; positivity) hw_ge_one
    linarith
  have hq_ge : ∀ k ≠ k₀, r k ≤ parallelRate z q k := fun k hk ↦
    parallelRate_le_of_le (hz k) (hp_nn k) (by
      by_cases hkL : k ∈ L <;>
        simp only [q, shiftPower, hk, hkL, ↓reduceIte, sub_zero, add_zero]
      · linarith [div_pos hε_pos hL_pos]
      · exact le_rfl)
  have hq_gt_L : ∀ k ∈ L, r k < parallelRate z q k := fun k hkL ↦
    parallelRate_lt_of_lt (hz k) (hp_nn k) (by
      have hk_ne : k ≠ k₀ := fun h ↦ hk₀_notL (h ▸ hkL)
      simp only [q, shiftPower, hk_ne, hkL, ↓reduceIte, sub_zero]
      linarith [div_pos hε_pos hL_pos])
  obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_slqp hmK (parallelRate z q)
  have hslqp_lt : slqp m r < ∑ k ∈ S, parallelRate z q k := by
    by_cases hk₀S : k₀ ∈ S
    · have hS_mem : S ∈ ℱ₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, hk₀S⟩
      have hℱ_ne : ℱ₀.Nonempty := ⟨S, hS_mem⟩
      have hΔ_le : Δ ≤ (∑ k ∈ S, r k) - slqp m r := by
        simp only [Δ, hℱ_ne, ↓reduceDIte]; exact Finset.inf'_le _ hS_mem
      have herase_le : ∑ k ∈ S.erase k₀, r k ≤ ∑ k ∈ S.erase k₀, parallelRate z q k :=
        Finset.sum_le_sum fun k hk ↦ hq_ge k (Finset.ne_of_mem_erase hk)
      linarith [(Finset.add_sum_erase S (parallelRate z q) hk₀S).symm,
        (Finset.add_sum_erase S r hk₀S).symm]
    · by_cases hSL : S ⊆ L
      · exact (hScard ▸ slqp_le_sum_subset r S).trans_lt
          (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
            fun k hk ↦ hq_gt_L k (hSL hk))
      · exact (slqp_lt_sum_of_not_subset_le hm1 hmK r hScard hSL).trans_le
          (Finset.sum_le_sum fun k hk ↦ hq_ge k fun h ↦ hk₀S (h ▸ hk))
  have hmax_le : parallelSLqPObj m z q ≤ parallelSLqPObj m z p := isMaxOn_iff.mp hp_max q hq_mem
  rw [parallelSLqPObj_def, parallelSLqPObj_def, ← hSsum] at hmax_le; linarith

private lemma parallelRate_le_incSort_of_isMaxOn {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ}
    {p : Fin K → ℝ} (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelSLqPObj m z) (parallelFeasibleSet K Pmax) p) (k : Fin K) :
    parallelRate z p k ≤ incSort (parallelRate z p) ⟨m - 1, by omega⟩ := by
  let idx := (Tuple.sort (parallelRate z p)).symm k
  rw [show parallelRate z p k = incSort (parallelRate z p) idx by simp [idx, incSort_def]]
  rcases le_or_gt (m - 1) idx.val with hge | hlt
  · exact (incSort_parallelRate_eq_of_isMaxOn_parallelSLqPObj hz hm1 hmK hp_mem hp_max hge).le
  · exact incSort_monotone (parallelRate z p) (Fin.le_def.mpr hlt.le)

private lemma not_isMaxOn_of_snr_gt_noise_gt {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ}
    {p : Fin K → ℝ} (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelSLqPObj m z) (parallelFeasibleSet K Pmax) p)
    {i j : Fin K} (hij_ne : i ≠ j) (hsnr_lt : p j / z j < p i / z i) (hzj_lt_zi : z j < z i) :
    False := by
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  have hzi := hz i; have hzj := hz j
  have two_decomp : ∀ f : Fin K → ℝ,
      ∑ u, f u = f i + (f j + ∑ u ∈ (Finset.univ.erase i).erase j, f u) := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)]
  let p' : Fin K → ℝ := fun u ↦
    if u = i then p j * (z i / z j) else if u = j then p i * (z j / z i) else p u
  have hp'_nn : ∀ u, 0 ≤ p' u := fun u ↦ by
    have hpi := hp_nn i; have hpj := hp_nn j; have hpu := hp_nn u
    dsimp [p']; split_ifs <;> positivity
  have hp'_rate : parallelRate z p' = parallelRate z p ∘ Equiv.swap i j := by
    ext u; by_cases hui : u = i
    · subst hui
      simp only [Function.comp_apply, Equiv.swap_apply_left, parallelRate_apply, p', ↓reduceIte]
      congr 1; field_simp [hzi.ne', hzj.ne']
    · by_cases huj : u = j
      · subst huj
        simp only [Function.comp_apply, Equiv.swap_apply_right, parallelRate_apply, p',
          hij_ne.symm, ↓reduceIte]
        congr 1; field_simp [hzi.ne', hzj.ne']
      · simp [p', hui, huj, Equiv.swap_apply_of_ne_of_ne hui huj]
  have hrest : ∑ u ∈ (Finset.univ.erase i).erase j, p' u =
      ∑ u ∈ (Finset.univ.erase i).erase j, p u :=
    Finset.sum_congr rfl fun u hu ↦ by
      simp [p', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu), Finset.ne_of_mem_erase hu]
  let δ : ℝ := (∑ u, p u) - ∑ u, p' u
  have hδ_pos : 0 < δ := by
    have hdiff : δ = (z i - z j) * (p i / z i - p j / z j) := by
      simp only [δ, two_decomp p, two_decomp p', hrest, p', ↓reduceIte, hij_ne.symm]
      field_simp [hzi.ne', hzj.ne']; ring
    exact hdiff ▸ mul_pos (sub_pos.mpr hzj_lt_zi) (sub_pos.mpr hsnr_lt)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let p'' : Fin K → ℝ := fun u ↦ p' u + δ / (K : ℝ)
  have hp''_mem : p'' ∈ parallelFeasibleSet K Pmax := by
    rw [mem_parallelFeasibleSet_iff]
    refine ⟨fun u ↦ add_nonneg (hp'_nn u) (div_nonneg hδ_pos.le hK_pos.le), ?_⟩
    have hsum_p'' : ∑ u, p'' u = ∑ u, p u := by
      simp only [p'', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hK_pos.ne']; dsimp [δ]; ring
    exact hsum_p''.trans_le hp_sum
  obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_slqp hmK (parallelRate z p'')
  have hslqp_p' : slqp m (parallelRate z p') = slqp m (parallelRate z p) := by
    rw [hp'_rate, slqp_comp_perm]
  have hlt_sum : ∑ u ∈ S, parallelRate z p' u < ∑ u ∈ S, parallelRate z p'' u :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun u _ ↦
      parallelRate_lt_of_lt (hz u) (hp'_nn u) (by dsimp [p'']; linarith [div_pos hδ_pos hK_pos])
  have hle_sum : slqp m (parallelRate z p') ≤ ∑ u ∈ S, parallelRate z p' u :=
    hScard ▸ slqp_le_sum_subset (parallelRate z p') S
  have hmax_le : parallelSLqPObj m z p'' ≤ parallelSLqPObj m z p :=
    isMaxOn_iff.mp hp_max p'' hp''_mem
  rw [parallelSLqPObj_def, parallelSLqPObj_def, ← hSsum, ← hslqp_p'] at hmax_le; linarith

private lemma not_isMaxOn_of_snr_gt_noise_eq {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ}
    {p : Fin K → ℝ} (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelSLqPObj m z) (parallelFeasibleSet K Pmax) p)
    {v : ℝ} {E : Finset (Fin K)} (hE_eq : ∀ u ∈ E, parallelRate z p u = v)
    (hE_card : K - (m - 1) ≤ E.card) {i j : Fin K} (hij_ne : i ≠ j) (hiE : i ∈ E)
    (hj_notE : j ∉ E) (hsnr_lt : p j / z j < p i / z i) (hzj_eq_zi : z j = z i) : False := by
  classical
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  have hzi := hz i; have hri_eq : parallelRate z p i = v := hE_eq i hiE
  have two_decomp : ∀ f : Fin K → ℝ,
      ∑ u, f u = f i + (f j + ∑ u ∈ (Finset.univ.erase i).erase j, f u) := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)]
  let p_avg : Fin K → ℝ := fun u ↦ if u = i ∨ u = j then (p i + p j) / 2 else p u
  have hp_avg_mem : p_avg ∈ parallelFeasibleSet K Pmax := by
    rw [mem_parallelFeasibleSet_iff]
    refine ⟨fun u ↦ by dsimp [p_avg]; split_ifs <;> linarith [hp_nn i, hp_nn j, hp_nn u], ?_⟩
    have hrest : ∑ u ∈ (Finset.univ.erase i).erase j, p_avg u =
        ∑ u ∈ (Finset.univ.erase i).erase j, p u :=
      Finset.sum_congr rfl fun u hu ↦ by
        simp [p_avg, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu), Finset.ne_of_mem_erase hu]
    have hsum_eq : ∑ u, p_avg u = ∑ u, p u := by
      rw [two_decomp p_avg, two_decomp p, hrest]; simp only [p_avg, true_or, or_true, ↓reduceIte]
      ring
    exact hsum_eq.trans_le hp_sum
  set r := parallelRate z p; set r' := parallelRate z p_avg
  have hpj_lt_pi : p j < p i := (div_lt_div_iff_of_pos_right hzi).mp (hzj_eq_zi ▸ hsnr_lt)
  have hr'_i_eq_j : r' i = r' j := by simp [r', parallelRate_apply, p_avg, hzj_eq_zi]
  have hrj_lt_r'j : r j < r' j :=
    parallelRate_lt_of_lt (hzj_eq_zi ▸ hzi) (hp_nn j) (by simp [p_avg]; linarith)
  have hr'j_lt_v : r' j < v := by
    rw [← hri_eq, ← hr'_i_eq_j]
    exact parallelRate_lt_of_lt hzi (by simp [p_avg]; linarith [hp_nn i, hp_nn j])
      (by simp [p_avg]; linarith)
  have hsum_strict : r i + r j < r' i + r' j := by
    set a := 1 + p i / z i; set b := 1 + p j / z i
    have ha : a ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi, a]; linarith [div_nonneg (hp_nn i) hzi.le]
    have hb : b ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi, b]; linarith [div_nonneg (hp_nn j) hzi.le]
    have hab_ne : a ≠ b := fun heq ↦ by
      have hdiv := div_lt_div_of_pos_right hpj_lt_pi hzi; linarith
    have hsc := strictConcaveOn_log_Ioi.2 ha hb hab_ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hsc
    have hmid : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = 1 + ((p i + p j) / 2) / z i := by
      simp only [a, b]; field_simp [hzi.ne']; ring
    have hr'i_val : r' i = Real.log ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) := by
      rw [hmid]; simp [r', parallelRate_apply, p_avg]
    have hri_val : r i = Real.log a := by simp [r, parallelRate_apply, a]
    have hrj_val : r j = Real.log b := by simp [r, parallelRate_apply, b, hzj_eq_zi]
    linarith [hr'_i_eq_j]
  obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_slqp hmK r'
  have hjS : j ∈ S := by
    by_contra hj_notS
    let E' : Finset (Fin K) := E.erase i
    have hE'_card : K - m ≤ E'.card := by rw [Finset.card_erase_of_mem hiE]; omega
    have hnot_disj : ¬ Disjoint S E' := by
      intro hdisj
      have hsub : S ∪ E' ⊆ Finset.univ.erase j := fun u hu ↦ by
        rcases Finset.mem_union.mp hu with huS | huE'
        · exact Finset.mem_erase.mpr ⟨fun h ↦ hj_notS (h ▸ huS), Finset.mem_univ u⟩
        · exact Finset.mem_erase.mpr
            ⟨fun h ↦ hj_notE (h ▸ Finset.mem_of_mem_erase huE'), Finset.mem_univ u⟩
      have hcard1 := Finset.card_union_of_disjoint hdisj
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin] at hcard2; omega
    obtain ⟨u, huS, huE'⟩ := Finset.not_disjoint_iff.mp hnot_disj
    have hui : u ≠ i := Finset.ne_of_mem_erase huE'
    have huE : u ∈ E := Finset.mem_of_mem_erase huE'
    have huj : u ≠ j := fun h ↦ hj_notE (h ▸ huE)
    have hr'u : r' u = v := by simpa [r', r, parallelRate_apply, p_avg, hui, huj] using hE_eq u huE
    let S' : Finset (Fin K) := insert j (S.erase u)
    have hj_erase : j ∉ S.erase u := fun h ↦ hj_notS (Finset.mem_of_mem_erase h)
    have hS'_card : S'.card = m := by
      rw [Finset.card_insert_of_notMem hj_erase, Finset.card_erase_of_mem huS, hScard]; omega
    linarith [Finset.sum_insert (f := r') hj_erase, (Finset.add_sum_erase S r' huS).symm,
      show slqp m r' ≤ ∑ w ∈ S', r' w from hS'_card ▸ slqp_le_sum_subset r' S']
  have hslqp_lt : slqp m r < ∑ u ∈ S, r' u := by
    by_cases hiS : i ∈ S
    · have hj_er : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, hjS⟩
      have hrest_eq : ∑ u ∈ (S.erase i).erase j, r' u = ∑ u ∈ (S.erase i).erase j, r u :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp [r', r, parallelRate_apply, p_avg,
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu), Finset.ne_of_mem_erase hu]
      have hSr' : ∑ u ∈ S, r' u = r' i + (r' j + ∑ u ∈ (S.erase i).erase j, r' u) := by
        rw [← Finset.add_sum_erase _ _ hiS, ← Finset.add_sum_erase _ _ hj_er]
      have hSr : ∑ u ∈ S, r u = r i + (r j + ∑ u ∈ (S.erase i).erase j, r u) := by
        rw [← Finset.add_sum_erase _ _ hiS, ← Finset.add_sum_erase _ _ hj_er]
      linarith [show slqp m r ≤ ∑ u ∈ S, r u from hScard ▸ slqp_le_sum_subset r S]
    · have hrest_eq : ∑ u ∈ S.erase j, r' u = ∑ u ∈ S.erase j, r u :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp [r', r, parallelRate_apply, p_avg,
            show u ≠ i from fun h ↦ hiS (h ▸ Finset.mem_of_mem_erase hu),
            Finset.ne_of_mem_erase hu]
      linarith [(Finset.add_sum_erase S r' hjS).symm, (Finset.add_sum_erase S r hjS).symm,
        show slqp m r ≤ ∑ u ∈ S, r u from hScard ▸ slqp_le_sum_subset r S]
  have hmax_le : parallelSLqPObj m z p_avg ≤ parallelSLqPObj m z p :=
    isMaxOn_iff.mp hp_max p_avg hp_avg_mem
  rw [parallelSLqPObj_def, parallelSLqPObj_def, ← hSsum] at hmax_le; linarith

/-- Under descending noise powers $z_1 \ge z_2 \ge \cdots \ge z_K > 0$, at every optimal solution
$p \in \mathcal{P}$ of `parallelSLqPObj m z` ($1 \le m \le K$), users $m, \ldots, K$ (indices
`m - 1 ≤ k.val`) achieve identical rates $r_k(p) = r_{m}(p)$. -/
theorem parallelRate_eq_of_isMaxOn_parallelSLqPObj {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ}
    {p : Fin K → ℝ} (hz_anti : Antitone z) (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelSLqPObj m z) (parallelFeasibleSet K Pmax) p)
    {k : Fin K} (hk : m - 1 ≤ k.val) :
    parallelRate z p k = parallelRate z p ⟨m - 1, by omega⟩ := by
  classical
  set r := parallelRate z p; set v := incSort r ⟨m - 1, by omega⟩
  suffices h_eq_v : ∀ j : Fin K, m - 1 ≤ j.val → r j = v by
    rw [h_eq_v k hk, h_eq_v ⟨m - 1, by omega⟩ le_rfl]
  intro j hj
  have hr_le : ∀ u : Fin K, r u ≤ v :=
    parallelRate_le_incSort_of_isMaxOn hz hm1 hmK hp_mem hp_max
  obtain ⟨hp_nn, _⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  let E : Finset (Fin K) := Finset.univ.filter fun u : Fin K ↦ r u = v
  let T : Finset (Fin K) := Finset.univ.filter fun u : Fin K ↦ m - 1 ≤ u.val
  have hT_card : T.card = K - (m - 1) := card_filter_ge_eq (by omega)
  have hE_card : K - (m - 1) ≤ E.card := by
    have hmap_sub : T.map (Tuple.sort r).toEmbedding ⊆ E := fun u hu ↦ by
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_map.mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.toEmbedding_apply, r, apply_sort_eq_incSort]
      exact incSort_parallelRate_eq_of_isMaxOn_parallelSLqPObj hz hm1 hmK hp_mem hp_max
        (Finset.mem_filter.mp hidx).2
    rw [← hT_card, ← Finset.card_map (Tuple.sort r).toEmbedding]
    exact Finset.card_le_card hmap_sub
  by_contra hne
  have hrj_lt : r j < v := lt_of_le_of_ne (hr_le j) hne
  have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hj_notE : j ∉ E := by simp [E, hne]
  have hnot_ET : ¬ E ⊆ T := by
    intro hET
    have hcard := Finset.card_le_card (s := E) (t := T.erase j) fun u hu ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hj_notE (h ▸ hu), hET hu⟩
    rw [Finset.card_erase_of_mem hjT, hT_card] at hcard; omega
  obtain ⟨i, hiE, hi_notT⟩ := Finset.not_subset.mp hnot_ET
  have hri_eq : r i = v := (Finset.mem_filter.mp hiE).2
  have hi_lt_m : i.val < m - 1 :=
    not_le.mp fun hge ↦ hi_notT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
  have hij_lt : i < j := Fin.lt_def.mpr (by omega)
  have hsnr_lt : p j / z j < p i / z i := by
    have hrj_lt_ri : r j < r i := hri_eq.symm ▸ hrj_lt
    have hlog_lt : Real.log (1 + p j / z j) < Real.log (1 + p i / z i) := by
      simpa only [r, parallelRate_apply] using hrj_lt_ri
    linarith [(Real.log_lt_log_iff (by linarith [div_nonneg (hp_nn j) (hz j).le])
      (by linarith [div_nonneg (hp_nn i) (hz i).le])).mp hlog_lt]
  rcases lt_or_eq_of_le (hz_anti hij_lt.le) with hzj_lt_zi | hzj_eq_zi
  · exact not_isMaxOn_of_snr_gt_noise_gt hz hm1 hmK hp_mem hp_max hij_lt.ne hsnr_lt hzj_lt_zi
  · exact not_isMaxOn_of_snr_gt_noise_eq hz hm1 hmK hp_mem hp_max
      (fun u hu ↦ (Finset.mem_filter.mp hu).2) hE_card hij_lt.ne hiE hj_notE hsnr_lt hzj_eq_zi

/-- For the max-min-rate problem ($m = 1$, $K \ge 1$), every optimal solution achieves equal rates
across all users. -/
theorem parallelRate_eq_of_isMaxOn_parallelSLqPObj_one {K : ℕ} [NeZero K] {z : Fin K → ℝ}
    {Pmax : ℝ} {p : Fin K → ℝ} (hz : ∀ k, 0 < z k)
    (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelSLqPObj 1 z) (parallelFeasibleSet K Pmax) p)
    (k₁ k₂ : Fin K) :
    parallelRate z p k₁ = parallelRate z p k₂ := by
  have hK : 1 ≤ K := NeZero.pos K
  have hall : ∀ k : Fin K, parallelRate z p k = incSort (parallelRate z p) ⟨0, hK⟩ := fun k ↦ by
    let idx := (Tuple.sort (parallelRate z p)).symm k
    rw [show parallelRate z p k = incSort (parallelRate z p) idx by simp [idx, incSort_def]]
    exact incSort_parallelRate_eq_of_isMaxOn_parallelSLqPObj hz le_rfl hK hp_mem hp_max
      (Nat.zero_le idx.val)
  rw [hall k₁, hall k₂]

end Papers.arxiv_2403_16344
