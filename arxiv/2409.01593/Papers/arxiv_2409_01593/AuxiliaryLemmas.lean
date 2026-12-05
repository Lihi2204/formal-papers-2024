module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Wei Su, Wenjun Mei, Francesco
   Bullo, "Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some
   Extensions", arXiv:2409.01593, https://arxiv.org/abs/2409.01593. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01593/README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2409_01593.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Deffuant-Weisbuch Model: Geometric and Matrix Mixing Lemmas

Geometric contraction bound for convex combinations inside intersecting balls (`Lemma app1`),
Dobrushin oscillation contraction for row-stochastic matrices, geometric oscillation decay for
irreducible aperiodic row-stochastic matrices (`Lemma app2`), and diagonal-positive matrix
product lower bounds.

## Main declarations

* `Papers.arxiv_2409_01593.convex_step_dist_le`: Euclidean ball intersection contraction
  bound (`Lemma app1`).
* `Papers.arxiv_2409_01593.rowOscillation`: maximum pairwise norm diameter among rows of a
  vector-valued array.
* `Papers.arxiv_2409_01593.oscillation_stochastic_mul_le_of_tvDist`: Dobrushin oscillation
  contraction governed by pairwise row total-variation distance.
* `Papers.arxiv_2409_01593.dobrushin_contraction_of_min_col`: Dobrushin ergodicity coefficient
  contraction bound.
* `Papers.arxiv_2409_01593.primitive_stochastic_pow_oscillation_le`: geometric oscillation decay
  for powers of a row-stochastic, irreducible, and aperiodic matrix (`Lemma app2`).
* `Papers.arxiv_2409_01593.matProd`,
  `Papers.arxiv_2409_01593.diag_pos_matProd_entry_ge`: entrywise lower bound on products of
  nonnegative matrices with strictly positive diagonal entries.

## Source correspondence

`main.tex` (`arXiv:2409.01593`, Appendix A `\label{app1}`, and Appendix B equation `(\ref{vc_7})`):
* Lemma `\label{app1}`: `convex_step_dist_le`.
* Lemma `\label{app2}`: `primitive_stochastic_pow_oscillation_le`.
* Equation `(\ref{vc_7})` and Proposition 5 of Lorenz (2005): `diag_pos_matProd_entry_ge`,
  `dobrushin_contraction_of_min_col`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_01593

/-! ### 1. Euclidean ball intersection lemma (`Lemma app1`) -/

/-- **Lemma `app1`**: If $x, y, z \in \mathbb{R}^d$ satisfy $\|x - y\| = r$, $\|x - z\| \le r$,
and $\|y - z\| \le r$, and $x^* = (1 - \mu) x + \mu y$ with $\mu \in (0, 1)$, then
$\|z - x^*\| \le r \sqrt{1 - \mu + \mu^2}$. -/
theorem convex_step_dist_le {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)} {r μ : ℝ}
    (hr : 0 ≤ r) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hxy : ‖x - y‖ = r) (hxz : ‖x - z‖ ≤ r) (hyz : ‖y - z‖ ≤ r) :
    ‖z - ((1 - μ) • x + μ • y)‖ ≤ r * Real.sqrt (1 - μ + μ ^ 2) := by
  set u : EuclideanSpace ℝ (Fin d) := z - x
  set v : EuclideanSpace ℝ (Fin d) := y - x
  have hu : ‖u‖ ≤ r := by simpa [u, norm_sub_rev] using hxz
  have hv : ‖v‖ = r := by simpa [v, norm_sub_rev] using hxy
  have huv : ‖u - v‖ ≤ r := by
    have hdiff : u - v = z - y := by simp only [u, v]; abel
    rw [hdiff, norm_sub_rev]
    exact hyz
  have htarget : z - ((1 - μ) • x + μ • y) = u - μ • v := by
    simp only [u, v]
    module
  rw [htarget]
  have huv_sq : ‖u - v‖ ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) huv 2
  have hu_sq : ‖u‖ ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hv_sq : ‖v‖ ^ 2 = r ^ 2 := by rw [hv]
  have hinner_sub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 :=
    norm_sub_sq_real u v
  have hinner_le : ‖u‖ ^ 2 - 2 * inner ℝ u v ≤ 0 := by linarith
  have hmu_inner : μ * ‖u‖ ^ 2 - 2 * μ * inner ℝ u v ≤ 0 := by
    nlinarith
  have hexpand : ‖u - μ • v‖ ^ 2 =
      (1 - μ) * ‖u‖ ^ 2 + (μ * ‖u‖ ^ 2 - 2 * μ * inner ℝ u v) + μ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real u (μ • v), norm_smul, Real.norm_of_nonneg hμ₀.le, inner_smul_right]
    ring
  have hsq_bound : ‖u - μ • v‖ ^ 2 ≤ (r * Real.sqrt (1 - μ + μ ^ 2)) ^ 2 := by
    have hpoly : 0 ≤ 1 - μ + μ ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hpoly, hexpand, hv_sq]
    nlinarith
  have hrhs_nonneg : 0 ≤ r * Real.sqrt (1 - μ + μ ^ 2) :=
    mul_nonneg hr (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (u - μ • v)]

/-! ### 2. Row oscillation and Dobrushin contraction -/

/-- Maximum pairwise norm distance $\max_{i, j \in S} \|Z_i - Z_j\|$ among rows of `Z : S → E`. -/
noncomputable def rowOscillation {S E : Type*} [Fintype S] [NormedAddCommGroup E]
    (Z : S → E) : ℝ :=
  if h : (Finset.univ : Finset S).Nonempty then
    ((Finset.univ : Finset S) ×ˢ Finset.univ).sup' (Finset.Nonempty.product h h)
      fun p ↦ ‖Z p.1 - Z p.2‖
  else 0

lemma rowOscillation_def {S E : Type*} [Fintype S] [NormedAddCommGroup E] (Z : S → E) :
    rowOscillation Z = if h : (Finset.univ : Finset S).Nonempty then
      ((Finset.univ : Finset S) ×ˢ Finset.univ).sup' (Finset.Nonempty.product h h)
        fun p ↦ ‖Z p.1 - Z p.2‖ else 0 := rfl

lemma rowOscillation_nonneg {S E : Type*} [Fintype S] [NormedAddCommGroup E] (Z : S → E) :
    0 ≤ rowOscillation Z := by
  simp only [rowOscillation_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun p : S × S ↦ ‖Z p.1 - Z p.2‖) (Finset.mk_mem_product hi hi))
  · exact le_rfl

lemma norm_sub_le_rowOscillation {S E : Type*} [Fintype S] [NormedAddCommGroup E]
    (Z : S → E) (i j : S) :
    ‖Z i - Z j‖ ≤ rowOscillation Z := by
  have hne : (Finset.univ : Finset S).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [rowOscillation_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : S × S ↦ ‖Z p.1 - Z p.2‖)
    (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_univ j))

lemma rowOscillation_le_iff {S E : Type*} [Fintype S] [NormedAddCommGroup E]
    (Z : S → E) {c : ℝ} (hc : 0 ≤ c) :
    rowOscillation Z ≤ c ↔ ∀ i j : S, ‖Z i - Z j‖ ≤ c := by
  simp only [rowOscillation_def]
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    constructor
    · intro h i j; exact h (i, j) (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_univ j))
    · intro h p _; exact h p.1 p.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    constructor
    · intro _ i; exact absurd (Finset.mem_univ i) (by simp [hne])
    · intro _; exact hc

/-- Dobrushin oscillation contraction governed by uniform pairwise row total-variation bound. -/
theorem oscillation_stochastic_mul_le_of_tvDist {S E : Type*} [Fintype S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Matrix S S ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {β : ℝ} (hβ : ∀ i₁ i₂ : S, ProbabilityTheory.tvDistVec (P i₁) (P i₂) ≤ β)
    (Z : S → E) :
    rowOscillation (fun i ↦ ∑ j : S, P i j • Z j) ≤ β * rowOscillation Z := by
  by_cases hS : (Finset.univ : Finset S).Nonempty
  · have hβ_nonneg : 0 ≤ β := by
      obtain ⟨i₀, _⟩ := hS
      exact (ProbabilityTheory.tvDistVec_nonneg (P i₀) (P i₀)).trans (hβ i₀ i₀)
    rw [rowOscillation_le_iff _ (mul_nonneg hβ_nonneg (rowOscillation_nonneg Z))]
    intro i₁ i₂
    set p : S → ℝ := P i₁
    set q : S → ℝ := P i₂
    set a : S → ℝ := fun j ↦ max (p j - q j) 0
    set b : S → ℝ := fun j ↦ max (q j - p j) 0
    set γ : ℝ := ProbabilityTheory.tvDistVec p q
    have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ le_max_right _ _
    have hb_nonneg : ∀ j, 0 ≤ b j := fun j ↦ le_max_right _ _
    have hab_sub : ∀ j, a j - b j = p j - q j := fun j ↦ by
      simp only [a, b]
      rcases le_total (p j) (q j) with hle | hle
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
    have hab_add : ∀ j, a j + b j = |p j - q j| := fun j ↦ by
      simp only [a, b]
      rcases le_total (p j) (q j) with hle | hle
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle),
          abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle),
          abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    have hsum_pq : ∑ j : S, (p j - q j) = 0 := by
      rw [Finset.sum_sub_distrib, hP.row_sum i₁, hP.row_sum i₂, sub_self]
    have hsum_ab_eq : ∑ j : S, a j = ∑ j : S, b j := by
      have : ∑ j : S, (a j - b j) = 0 := by simp_rw [hab_sub]; exact hsum_pq
      rw [Finset.sum_sub_distrib] at this
      linarith
    have hsum_ab_add : ∑ j : S, a j + ∑ j : S, b j = 2 * γ := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hab_add]
      simp only [γ, ProbabilityTheory.tvDistVec_apply]
      ring
    have hsum_a : ∑ j : S, a j = γ := by linarith
    have hsum_b : ∑ j : S, b j = γ := by linarith
    have hγ_nonneg : 0 ≤ γ := ProbabilityTheory.tvDistVec_nonneg p q
    have hγ_le : γ ≤ β := hβ i₁ i₂
    rcases eq_or_lt_of_le hγ_nonneg with hγ0 | hγ_pos
    · have ha0 : ∀ j, a j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ ha_nonneg x).mp
          (hsum_a.trans hγ0.symm) j (Finset.mem_univ j)
      have hb0 : ∀ j, b j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hb_nonneg x).mp
          (hsum_b.trans hγ0.symm) j (Finset.mem_univ j)
      have hpq : ∀ j, p j = q j := fun j ↦ by
        have := hab_sub j; rw [ha0 j, hb0 j] at this; linarith
      have heq : ∑ j : S, p j • Z j = ∑ j : S, q j • Z j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hpq j]
      rw [heq, sub_self, norm_zero]
      exact mul_nonneg hβ_nonneg (rowOscillation_nonneg Z)
    · have hvec : γ • (∑ j : S, p j • Z j - ∑ j : S, q j • Z j) =
          ∑ j₁ : S, ∑ j₂ : S, (a j₁ * b j₂) • (Z j₁ - Z j₂) := by
        have h1 : γ • (∑ j : S, p j • Z j - ∑ j : S, q j • Z j) =
            (∑ j₂ : S, b j₂) • (∑ j₁ : S, a j₁ • Z j₁) -
              (∑ j₁ : S, a j₁) • (∑ j₂ : S, b j₂ • Z j₂) := by
          rw [hsum_a, hsum_b, ← smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← sub_smul, ← hab_sub j, sub_smul]
        rw [h1, Finset.sum_smul, Finset.sum_smul]
        simp_rw [Finset.smul_sum, smul_smul, smul_sub]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun j₂ j₁ ↦ (b j₂ * a j₁) • Z j₁)]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [mul_comm (b j₂) (a j₁)]
      have hnorm_le : γ * ‖∑ j : S, p j • Z j - ∑ j : S, q j • Z j‖ ≤
          γ * (γ * rowOscillation Z) := by
        have hlhs : γ * ‖∑ j : S, p j • Z j - ∑ j : S, q j • Z j‖ =
            ‖γ • (∑ j : S, p j • Z j - ∑ j : S, q j • Z j)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hγ_pos.le]
        rw [hlhs, hvec]
        calc ‖∑ j₁ : S, ∑ j₂ : S, (a j₁ * b j₂) • (Z j₁ - Z j₂)‖
            ≤ ∑ j₁ : S, ‖∑ j₂ : S, (a j₁ * b j₂) • (Z j₁ - Z j₂)‖ := norm_sum_le _ _
          _ ≤ ∑ j₁ : S, ∑ j₂ : S, ‖(a j₁ * b j₂) • (Z j₁ - Z j₂)‖ :=
              Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
          _ = ∑ j₁ : S, ∑ j₂ : S, (a j₁ * b j₂) * ‖Z j₁ - Z j₂‖ := by
              refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (ha_nonneg j₁) (hb_nonneg j₂))]
          _ ≤ ∑ j₁ : S, ∑ j₂ : S, (a j₁ * b j₂) * rowOscillation Z := by
              refine Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (norm_sub_le_rowOscillation Z j₁ j₂)
                (mul_nonneg (ha_nonneg j₁) (hb_nonneg j₂))
          _ = (∑ j₁ : S, a j₁) * ((∑ j₂ : S, b j₂) * rowOscillation Z) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              rw [← Finset.sum_mul, mul_assoc]
          _ = γ * (γ * rowOscillation Z) := by rw [hsum_a, hsum_b]
      have hdiv : ‖∑ j : S, p j • Z j - ∑ j : S, q j • Z j‖ ≤ γ * rowOscillation Z :=
        le_of_mul_le_mul_left hnorm_le hγ_pos
      exact hdiv.trans (mul_le_mul_of_nonneg_right hγ_le (rowOscillation_nonneg Z))
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [rowOscillation_def, hS]

/-- Dobrushin ergodicity coefficient contraction (Lorenz 2005, Proposition 5): if a row-stochastic
matrix $P$ satisfies $\sum_m \min(P_{hm}, P_{lm}) \ge \delta$ for all $h, l$, then
$\mathrm{osc}(P Z) \le (1 - \delta)\,\mathrm{osc}(Z)$. -/
theorem dobrushin_contraction_of_min_col {S E : Type*} [Fintype S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Matrix S S ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {δ : ℝ} (hδ : ∀ h l : S, δ ≤ ∑ m : S, min (P h m) (P l m))
    (Z : S → E) :
    rowOscillation (fun i ↦ ∑ j : S, P i j • Z j) ≤ (1 - δ) * rowOscillation Z := by
  refine oscillation_stochastic_mul_le_of_tvDist hP (fun i₁ i₂ ↦ ?_) Z
  have hsum : ∑ m : S, |P i₁ m - P i₂ m| =
      ∑ m : S, (P i₁ m + P i₂ m - 2 * min (P i₁ m) (P i₂ m)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rcases le_total (P i₁ m) (P i₂ m) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle]; ring
  rw [ProbabilityTheory.tvDistVec_apply, hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hP.row_sum i₁, hP.row_sum i₂]
  linarith [hδ i₁ i₂]

/-! ### 3. Geometric oscillation decay for primitive stochastic matrices (`Lemma app2`) -/

/-- **Lemma `app2`**: Suppose $P \in [0, 1]^{m \times m}$ ($m \ge 2$) is row-stochastic,
irreducible, and aperiodic. Then there exist constants $c > 0$ and $\alpha \in (0, 1)$
depending only on $P$ such that for every $k \in \mathbb{N}$ and $Z \in \mathbb{R}^{m \times d}$,
$\mathrm{osc}(P^k Z) \le c \alpha^k \mathrm{osc}(Z)$. -/
theorem primitive_stochastic_pow_oscillation_le {S : Type*} [Fintype S] [DecidableEq S]
    (hm : 2 ≤ Fintype.card S) {P : Matrix S S ℝ}
    (hStoch : ProbabilityTheory.IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) :
    ∃ c : ℝ, 0 < c ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ (k d : ℕ) (Z : S → EuclideanSpace ℝ (Fin d)),
        rowOscillation (fun i ↦ ∑ j : S, (P ^ k) i j • Z j) ≤
          c * α ^ k * rowOscillation Z := by
  have hNonempty : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hUnichain : P.IsUnichain := hIrr.isUnichain hStoch
  have hPrim : P.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩
  have htend := hPrim.tendsto_maxTvDist hStoch
    hUnichain.isStationaryMeasure_stationary hUnichain.isProbDist_stationary
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (1 / 4 : ℝ) (by norm_num)
  set N : ℕ := max N₀ 1
  have hN_pos : 0 < N := by omega
  have hN_ge : N₀ ≤ N := le_max_left N₀ 1
  have hmaxTv : P.maxTvDist hUnichain.stationary N ≤ 1 / 4 := by
    have h := hN₀ N hN_ge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Matrix.maxTvDist_nonneg P hUnichain.stationary N)] at h
    exact h.le
  have hPN_tv : ∀ i₁ i₂ : S, ProbabilityTheory.tvDistVec ((P ^ N) i₁) ((P ^ N) i₂) ≤ 1 / 2 := by
    intro i₁ i₂
    have hrow : ∀ i : S,
        ProbabilityTheory.tvDistVec ((P ^ N) i) hUnichain.stationary ≤
          P.maxTvDist hUnichain.stationary N := by
      intro i
      have hdirac : ProbabilityTheory.IsProbDist (Pi.single i (1 : ℝ)) := by
        refine ⟨fun x ↦ ?_, ?_⟩
        · by_cases hxi : x = i <;> simp [hxi]
        · simp
      have heq : (Pi.single i (1 : ℝ)) ᵥ* P ^ N = (P ^ N) i := by
        ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      rw [← heq]
      exact Matrix.tvDistVec_vecMul_pow_le_maxTvDist P hUnichain.stationary N hdirac
    calc ProbabilityTheory.tvDistVec ((P ^ N) i₁) ((P ^ N) i₂)
        ≤ ProbabilityTheory.tvDistVec ((P ^ N) i₁) hUnichain.stationary +
            ProbabilityTheory.tvDistVec hUnichain.stationary ((P ^ N) i₂) :=
          ProbabilityTheory.tvDistVec_triangle _ _ _
      _ = ProbabilityTheory.tvDistVec ((P ^ N) i₁) hUnichain.stationary +
            ProbabilityTheory.tvDistVec ((P ^ N) i₂) hUnichain.stationary := by
          rw [ProbabilityTheory.tvDistVec_comm hUnichain.stationary]
      _ ≤ 1 / 4 + 1 / 4 := add_le_add ((hrow i₁).trans hmaxTv) ((hrow i₂).trans hmaxTv)
      _ = 1 / 2 := by norm_num
  have hstepN : ∀ (d : ℕ) (W : S → EuclideanSpace ℝ (Fin d)),
      rowOscillation (fun i ↦ ∑ j : S, (P ^ N) i j • W j) ≤ (1 / 2 : ℝ) * rowOscillation W :=
    fun d W ↦ oscillation_stochastic_mul_le_of_tvDist (hStoch.pow N) hPN_tv W
  have hblock : ∀ (q d : ℕ) (W : S → EuclideanSpace ℝ (Fin d)),
      rowOscillation (fun i ↦ ∑ j : S, (P ^ (q * N)) i j • W j) ≤
        (1 / 2 : ℝ) ^ q * rowOscillation W := by
    intro q
    induction q with
    | zero =>
      intro d W
      simp [pow_zero, Matrix.one_apply]
    | succ q ih =>
      intro d W
      have hsplit : (fun i ↦ ∑ j : S, (P ^ ((q + 1) * N)) i j • W j) =
          (fun i ↦ ∑ j : S, (P ^ N) i j • (fun m ↦ ∑ l : S, (P ^ (q * N)) m l • W l) j) := by
        funext i
        rw [Nat.add_mul, one_mul, add_comm, pow_add]
        simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
      rw [hsplit]
      calc rowOscillation (fun i ↦ ∑ j : S, (P ^ N) i j •
              (fun m ↦ ∑ l : S, (P ^ (q * N)) m l • W l) j)
          ≤ (1 / 2 : ℝ) * rowOscillation (fun m ↦ ∑ l : S, (P ^ (q * N)) m l • W l) :=
            hstepN d _
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q * rowOscillation W) :=
            mul_le_mul_of_nonneg_left (ih d W) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (q + 1) * rowOscillation W := by ring
  have hrem : ∀ (r d : ℕ) (W : S → EuclideanSpace ℝ (Fin d)),
      rowOscillation (fun i ↦ ∑ j : S, (P ^ r) i j • W j) ≤ rowOscillation W := by
    intro r d W
    have h1 : rowOscillation (fun i ↦ ∑ j : S, (P ^ r) i j • W j) ≤ 1 * rowOscillation W := by
      refine oscillation_stochastic_mul_le_of_tvDist (hStoch.pow r) (fun i₁ i₂ ↦ ?_) W
      exact ProbabilityTheory.tvDistVec_le_one
        ⟨fun j ↦ (hStoch.pow r).nonneg i₁ j, (hStoch.pow r).row_sum i₁⟩
        ⟨fun j ↦ (hStoch.pow r).nonneg i₂ j, (hStoch.pow r).row_sum i₂⟩
    linarith
  set α : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / (N : ℝ))
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα_lt_one : α < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hN_real_pos)
  have hα_pow_N : α ^ N = 1 / 2 := by
    rw [← Real.rpow_natCast α N, ← Real.rpow_mul (by norm_num)]
    have hmul : (1 : ℝ) / (N : ℝ) * (N : ℝ) = 1 := one_div_mul_cancel hN_real_pos.ne'
    rw [hmul, Real.rpow_one]
  refine ⟨2, by norm_num, α, hα_pos, hα_lt_one, fun k d Z ↦ ?_⟩
  set q : ℕ := k / N
  set r : ℕ := k % N
  have hdecomp : (fun i ↦ ∑ j : S, (P ^ k) i j • Z j) =
      (fun i ↦ ∑ j : S, (P ^ (q * N)) i j • (fun m ↦ ∑ l : S, (P ^ r) m l • Z l) j) := by
    funext i
    have hk : k = q * N + r := (Nat.div_add_mod' k N).symm
    conv_lhs => rw [hk, pow_add]
    simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  rw [hdecomp]
  have hbound1 : rowOscillation (fun i ↦ ∑ j : S, (P ^ (q * N)) i j •
      (fun m ↦ ∑ l : S, (P ^ r) m l • Z l) j) ≤ (1 / 2 : ℝ) ^ q * rowOscillation Z := by
    calc rowOscillation (fun i ↦ ∑ j : S, (P ^ (q * N)) i j •
            (fun m ↦ ∑ l : S, (P ^ r) m l • Z l) j)
        ≤ (1 / 2 : ℝ) ^ q * rowOscillation (fun m ↦ ∑ l : S, (P ^ r) m l • Z l) :=
          hblock q d _
      _ ≤ (1 / 2 : ℝ) ^ q * rowOscillation Z :=
          mul_le_mul_of_nonneg_left (hrem r d Z) (by positivity)
  have hk_lt : k ≤ (q + 1) * N := by
    have hmod : r < N := Nat.mod_lt k hN_pos
    have hk : k = q * N + r := (Nat.div_add_mod' k N).symm
    nlinarith
  have hpow_le : (1 / 2 : ℝ) ^ q ≤ 2 * α ^ k := by
    calc (1 / 2 : ℝ) ^ q = 2 * (1 / 2 : ℝ) ^ (q + 1) := by ring
      _ = 2 * (α ^ N) ^ (q + 1) := by rw [hα_pow_N]
      _ = 2 * α ^ ((q + 1) * N) := by rw [← pow_mul, mul_comm N (q + 1)]
      _ ≤ 2 * α ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα_pos.le hα_lt_one.le hk_lt)
            (by norm_num)
  exact hbound1.trans (mul_le_mul_of_nonneg_right hpow_le (rowOscillation_nonneg Z))

/-! ### 4. Lower bound for products of nonnegative diagonal-positive matrices -/

/-- Right-to-left ordered product $A_{T-1} A_{T-2} \cdots A_0$ of matrices indexed by `ℕ`. -/
def matProd {S : Type*} [Fintype S] [DecidableEq S]
    (A : ℕ → Matrix S S ℝ) : ℕ → Matrix S S ℝ
  | 0 => 1
  | k + 1 => A k * matProd A k

@[simp]
lemma matProd_zero {S : Type*} [Fintype S] [DecidableEq S] (A : ℕ → Matrix S S ℝ) :
    matProd A 0 = 1 := rfl

@[simp]
lemma matProd_succ {S : Type*} [Fintype S] [DecidableEq S] (A : ℕ → Matrix S S ℝ) (k : ℕ) :
    matProd A (k + 1) = A k * matProd A k := rfl

lemma matProd_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℕ → Matrix S S ℝ} {T : ℕ} (hnonneg : ∀ s < T, ∀ i j : S, 0 ≤ A s i j) :
    ∀ i j : S, 0 ≤ matProd A T i j := by
  induction T with
  | zero =>
    intro i j
    by_cases hij : i = j <;> simp [hij]
  | succ T ih =>
    intro i j
    rw [matProd_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnonneg T (Nat.lt_succ_self T) i m) ?_
    exact ih (fun s hs ↦ hnonneg s (Nat.lt_succ_of_lt hs)) m j

lemma matProd_diag_ge {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℕ → Matrix S S ℝ} {T : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hnonneg : ∀ s < T, ∀ i j : S, 0 ≤ A s i j)
    (hdiag : ∀ s < T, ∀ i : S, η ≤ A s i i) (i : S) :
    η ^ T ≤ matProd A T i i := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [matProd_succ, Matrix.mul_apply, pow_succ']
    have hnonneg' : ∀ s < T, ∀ a b : S, 0 ≤ A s a b := fun s hs ↦ hnonneg s (Nat.lt_succ_of_lt hs)
    have hterm : A T i i * matProd A T i i ≤ ∑ m : S, A T i m * matProd A T m i :=
      Finset.single_le_sum (fun m _ ↦ mul_nonneg (hnonneg T (Nat.lt_succ_self T) i m)
        (matProd_nonneg hnonneg' m i)) (Finset.mem_univ i)
    calc η * η ^ T ≤ A T i i * matProd A T i i :=
          mul_le_mul (hdiag T (Nat.lt_succ_self T) i) (ih hnonneg' fun s hs ↦
            hdiag s (Nat.lt_succ_of_lt hs)) (pow_nonneg hη T) (hnonneg T (Nat.lt_succ_self T) i i)
      _ ≤ ∑ m : S, A T i m * matProd A T m i := hterm

/-- Entrywise lower bound on products of $T$ nonnegative matrices with diagonals $\ge \eta \ge 0$:
$(A_{T-1} \cdots A_0)_{i, j} \ge \eta^{T-1} (A_r)_{i, j}$ for $r < T$. -/
theorem diag_pos_matProd_entry_ge {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℕ → Matrix S S ℝ} {T : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hnonneg : ∀ s < T, ∀ i j : S, 0 ≤ A s i j)
    (hdiag : ∀ s < T, ∀ i : S, η ≤ A s i i)
    {r : ℕ} (hr : r < T) (i j : S) :
    η ^ (T - 1) * A r i j ≤ matProd A T i j := by
  induction T with
  | zero => omega
  | succ T ih =>
    have hnonneg' : ∀ s < T, ∀ a b : S, 0 ≤ A s a b := fun s hs ↦ hnonneg s (Nat.lt_succ_of_lt hs)
    have hdiag' : ∀ s < T, ∀ a : S, η ≤ A s a a := fun s hs ↦ hdiag s (Nat.lt_succ_of_lt hs)
    rw [matProd_succ, Matrix.mul_apply, Nat.add_sub_cancel]
    by_cases hEq : r = T
    · subst hEq
      have hterm : A r i j * matProd A r j j ≤ ∑ m : S, A r i m * matProd A r m j :=
        Finset.single_le_sum (fun m _ ↦ mul_nonneg (hnonneg r (Nat.lt_succ_self r) i m)
          (matProd_nonneg hnonneg' m j)) (Finset.mem_univ j)
      calc η ^ r * A r i j = A r i j * η ^ r := mul_comm _ _
        _ ≤ A r i j * matProd A r j j :=
            mul_le_mul_of_nonneg_left (matProd_diag_ge hη hnonneg' hdiag' j)
              (hnonneg r (Nat.lt_succ_self r) i j)
        _ ≤ ∑ m : S, A r i m * matProd A r m j := hterm
    · have hr' : r < T := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hEq
      have hT_pos : 1 ≤ T := by omega
      have hterm : A T i i * matProd A T i j ≤ ∑ m : S, A T i m * matProd A T m j :=
        Finset.single_le_sum (fun m _ ↦ mul_nonneg (hnonneg T (Nat.lt_succ_self T) i m)
          (matProd_nonneg hnonneg' m j)) (Finset.mem_univ i)
      have hpow : η ^ T = η * η ^ (T - 1) := by
        conv_lhs => rw [show T = (T - 1) + 1 by omega, pow_succ']
      rw [hpow, mul_assoc]
      calc η * (η ^ (T - 1) * A r i j) ≤ A T i i * matProd A T i j :=
            mul_le_mul (hdiag T (Nat.lt_succ_self T) i) (ih hnonneg' hdiag' hr')
              (mul_nonneg (pow_nonneg hη _) (hnonneg r (Nat.lt_succ_of_lt hr') i j))
              (hnonneg T (Nat.lt_succ_self T) i i)
        _ ≤ ∑ m : S, A T i m * matProd A T m j := hterm

end Papers.arxiv_2409_01593
