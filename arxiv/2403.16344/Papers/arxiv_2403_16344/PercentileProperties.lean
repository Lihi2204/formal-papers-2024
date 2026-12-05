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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2403_16344.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of Sum-Percentile Utility Functions (Section II-B)

Formalizes Properties 1–7 of Section II-B of `arXiv:2403.16344v1`: convexity of the SGqP utility
$F_{K_q}$, concavity of the SLqP utility $f_{K_q}$, componentwise monotonicity, sum/max/min
special cases, global Lipschitz continuity, non-smoothness for $K_q \ne K$ together with $C^\infty$
smoothness at $K_q = K$, reflection symmetry $F_{K_q}(x) = -f_{K_q}(-x)$, and monotonicity in the
percentile number on the non-negative orthant $\mathbb{R}_+^K$.

## Main declarations

- **Property 1**: `Papers.arxiv_2403_16344.convexOn_sgqp`,
  `Papers.arxiv_2403_16344.concaveOn_slqp`,
  `Papers.arxiv_2403_16344.convexOn_and_concaveOn_percentile`.
- **Property 2**: `Papers.arxiv_2403_16344.sgqp_mono`,
  `Papers.arxiv_2403_16344.slqp_mono`.
- **Property 3**: `Papers.arxiv_2403_16344.sgqp_full_eq_sum`,
  `Papers.arxiv_2403_16344.sgqp_one_eq_sup'`,
  `Papers.arxiv_2403_16344.sgqp_percentile_special_cases`.
- **Property 4**: `Papers.arxiv_2403_16344.slqp_full_eq_sum`,
  `Papers.arxiv_2403_16344.slqp_one_eq_inf'`,
  `Papers.arxiv_2403_16344.slqp_percentile_special_cases`.
- **Property 5**:
  `Papers.arxiv_2403_16344.not_differentiableAt_zero_sgqp`,
  `Papers.arxiv_2403_16344.not_differentiableAt_zero_slqp`,
  `Papers.arxiv_2403_16344.not_differentiable_sgqp`,
  `Papers.arxiv_2403_16344.not_differentiable_slqp`,
  `Papers.arxiv_2403_16344.not_contDiff_sgqp_and_slqp_percentile`,
  `Papers.arxiv_2403_16344.contDiff_sgqp_and_slqp_full`.
- **Property 6 (lines 320–329)**: `Papers.arxiv_2403_16344.sgqp_eq_neg_slqp_neg`,
  `Papers.arxiv_2403_16344.slqp_eq_neg_sgqp_neg`.
- **Property 7**: `Papers.arxiv_2403_16344.slqp_le_slqp_of_le`,
  `Papers.arxiv_2403_16344.sgqp_le_sgqp_of_le`,
  `Papers.arxiv_2403_16344.slqp_and_sgqp_ordering`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2403.16344v1`, Section II-B, lines
  256–341): `\label{convexity_concavity}`,
  Property 6 (lines 320–329), and `\label{ordering}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_16344

open TauCeti

/-- **Property 6** (`bare_jrnl.tex`, lines 320–329): Symmetry $F_m(x) = -f_m(-x)$ between the SGqP
and SLqP utility functions. -/
theorem sgqp_eq_neg_slqp_neg {K : ℕ} (m : ℕ) (x : Fin K → ℝ) :
    sgqp m x = -slqp m (-x) := by
  rw [slqp_def, incSort_neg, prefixSum_def]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_neg]
  rw [← prefixSum_def, ← sgqp_def]

theorem slqp_eq_neg_sgqp_neg {K : ℕ} (m : ℕ) (x : Fin K → ℝ) :
    slqp m x = -sgqp m (-x) := by
  have h := sgqp_eq_neg_slqp_neg m (-x)
  rw [neg_neg] at h
  linarith

/-- **Property 1 (SGqP convexity)** (`bare_jrnl.tex`): $F_m$ is
convex on $\mathbb{R}^K$ for every $m : \mathbb{N}$. -/
theorem convexOn_sgqp {K : ℕ} (m : ℕ) : ConvexOn ℝ Set.univ (sgqp m : (Fin K → ℝ) → ℝ) := by
  rcases le_or_gt m K with hm | hm
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [sgqp_eq_sup'_binaryWeightFinset hm]
    refine Finset.sup'_le _ _ fun w hw ↦ ?_
    have hwx : ∑ i, w i * x i ≤ sgqp m x := by
      rw [sgqp_eq_sup'_binaryWeightFinset hm]
      exact Finset.le_sup' (fun v : Fin K → ℝ ↦ ∑ i, v i * x i) hw
    have hwy : ∑ i, w i * y i ≤ sgqp m y := by
      rw [sgqp_eq_sup'_binaryWeightFinset hm]
      exact Finset.le_sup' (fun v : Fin K → ℝ ↦ ∑ i, v i * y i) hw
    have hlin : ∑ i, w i * (a • x + b • y) i = a * (∑ i, w i * x i) + b * (∑ i, w i * y i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin]
    simp only [smul_eq_mul]
    nlinarith
  · have hfull : (sgqp m : (Fin K → ℝ) → ℝ) = fun x ↦ ∑ i, x i := by
      ext x
      rw [sgqp_def, prefixSum_of_le hm.le, sum_decSort]
    rw [hfull]
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum,
      le_refl]

/-- **Property 1 (SLqP concavity)** (`bare_jrnl.tex`): $f_m$ is
concave on $\mathbb{R}^K$ for every $m : \mathbb{N}$. -/
theorem concaveOn_slqp {K : ℕ} (m : ℕ) : ConcaveOn ℝ Set.univ (slqp m : (Fin K → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_sgqp (K := K) m).2 trivial trivial ha hb hab (x := -x) (y := -y)
  have hcomb : a • (-x) + b • (-y) = -(a • x + b • y) := by
    ext i; simp [Pi.add_apply, Pi.smul_apply]; ring
  rw [hcomb] at hconv
  rw [slqp_eq_neg_sgqp_neg, slqp_eq_neg_sgqp_neg, slqp_eq_neg_sgqp_neg]
  simp only [smul_eq_mul] at hconv ⊢
  linarith

/-- **Property 1 (percentile form)** (`bare_jrnl.tex`): For all
$K \in \mathbb{N}$ and $q \in \mathbb{R}$, $F_{K_q}$ is convex and $f_{K_q}$ is concave on
$\mathbb{R}^K$. -/
theorem convexOn_and_concaveOn_percentile (K : ℕ) (q : ℝ) :
    ConvexOn ℝ Set.univ (sgqp (percentileNum K q) : (Fin K → ℝ) → ℝ) ∧
      ConcaveOn ℝ Set.univ (slqp (percentileNum K q) : (Fin K → ℝ) → ℝ) :=
  ⟨convexOn_sgqp _, concaveOn_slqp _⟩

/-- **Property 2 (SGqP monotonicity)** (`bare_jrnl.tex`): $F_m$
is non-decreasing in each component. -/
theorem sgqp_mono {K : ℕ} (m : ℕ) {x y : Fin K → ℝ} (hxy : x ≤ y) :
    sgqp m x ≤ sgqp m y := by
  rw [sgqp_def, sgqp_def]
  exact prefixSum_mono m (decSort_mono hxy)

/-- **Property 2 (SLqP monotonicity)** (`bare_jrnl.tex`): $f_m$
is non-decreasing in each component. -/
theorem slqp_mono {K : ℕ} (m : ℕ) {x y : Fin K → ℝ} (hxy : x ≤ y) :
    slqp m x ≤ slqp m y := by
  rw [slqp_def, slqp_def]
  exact prefixSum_mono m (incSort_mono hxy)

/-- **Property 3 (SGqP sum special case)** (`bare_jrnl.tex`):
$F_K(x) = \sum_i x_i$. -/
@[simp]
theorem sgqp_full_eq_sum {K : ℕ} (x : Fin K → ℝ) : sgqp K x = ∑ i, x i := by
  rw [sgqp_def, prefixSum_of_le le_rfl, sum_decSort]

/-- **Property 3 (SGqP max special case)** (`bare_jrnl.tex`):
$F_1(x) = \max_i x_i$ for $K \ge 1$. -/
theorem sgqp_one_eq_sup' {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    sgqp 1 x = Finset.univ.sup' Finset.univ_nonempty x := by
  have hK : 0 < K := NeZero.pos K
  have h1 : sgqp 1 x = decSort x ⟨0, hK⟩ := by
    simpa [sgqp_def] using prefixSum_succ (k := 0) hK (decSort x)
  rw [h1]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ le_decSort_zero x hK i)
  obtain ⟨σ, hσ⟩ := exists_perm_decSort x
  rw [hσ]
  exact Finset.le_sup' x (Finset.mem_univ (σ ⟨0, hK⟩))

theorem sgqp_percentile_special_cases {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    sgqp (percentileNum K 100) x = ∑ i, x i ∧
      sgqp (percentileNum K (100 / (K : ℝ))) x = Finset.univ.sup' Finset.univ_nonempty x := by
  have hK : 0 < K := NeZero.pos K
  rw [percentileNum_hundred hK, percentileNum_hundred_div hK]
  exact ⟨sgqp_full_eq_sum x, sgqp_one_eq_sup' x⟩

/-- **Property 4 (SLqP sum special case)** (`bare_jrnl.tex`):
$f_K(x) = \sum_i x_i$. -/
@[simp]
theorem slqp_full_eq_sum {K : ℕ} (x : Fin K → ℝ) : slqp K x = ∑ i, x i := by
  rw [slqp_def, prefixSum_of_le le_rfl, sum_incSort]

/-- **Property 4 (SLqP min special case)** (`bare_jrnl.tex`):
$f_1(x) = \min_i x_i$ for $K \ge 1$. -/
theorem slqp_one_eq_inf' {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    slqp 1 x = Finset.univ.inf' Finset.univ_nonempty x := by
  have hK : 0 < K := NeZero.pos K
  have h1 : slqp 1 x = incSort x ⟨0, hK⟩ := by
    simpa [slqp_def] using prefixSum_succ (k := 0) hK (incSort x)
  rw [h1]
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ incSort_zero_le x hK i) ?_
  obtain ⟨σ, hσ⟩ := exists_perm_incSort x
  rw [hσ]
  exact Finset.inf'_le x (Finset.mem_univ (σ ⟨0, hK⟩))

theorem slqp_percentile_special_cases {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    slqp (percentileNum K 100) x = ∑ i, x i ∧
      slqp (percentileNum K (100 / (K : ℝ))) x = Finset.univ.inf' Finset.univ_nonempty x := by
  have hK : 0 < K := NeZero.pos K
  rw [percentileNum_hundred hK, percentileNum_hundred_div hK]
  exact ⟨slqp_full_eq_sum x, slqp_one_eq_inf' x⟩

/-- $\ell_1$-Lipschitz bound for `sgqp`. -/
theorem abs_sgqp_sub_sgqp_le_sum {K : ℕ} (m : ℕ) (x y : Fin K → ℝ) :
    |sgqp m x - sgqp m y| ≤ ∑ i, |x i - y i| := by
  have hle : ∀ u v : Fin K → ℝ, sgqp m u - sgqp m v ≤ ∑ i, |u i - v i| := by
    intro u v
    rcases le_or_gt m K with hm | hm
    · obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_sgqp hm u
      have hv : ∑ i ∈ S, v i ≤ sgqp m v := by
        rw [← hScard]; exact sum_subset_le_sgqp v S
      calc
        sgqp m u - sgqp m v ≤ (∑ i ∈ S, u i) - ∑ i ∈ S, v i := by linarith
        _ = ∑ i ∈ S, (u i - v i) := by rw [← Finset.sum_sub_distrib]
        _ ≤ ∑ i ∈ S, |u i - v i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ ≤ ∑ i, |u i - v i| :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg _
    · rw [sgqp_def, sgqp_def, prefixSum_of_le hm.le, prefixSum_of_le hm.le, sum_decSort,
        sum_decSort, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ le_abs_self _
  refine abs_le.mpr ⟨?_, hle x y⟩
  have h := hle y x
  have hsymm : ∑ i, |y i - x i| = ∑ i, |x i - y i| :=
    Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
  linarith

/-- $\ell_1$-Lipschitz bound for `slqp`. -/
theorem abs_slqp_sub_slqp_le_sum {K : ℕ} (m : ℕ) (x y : Fin K → ℝ) :
    |slqp m x - slqp m y| ≤ ∑ i, |x i - y i| := by
  rw [slqp_eq_neg_sgqp_neg, slqp_eq_neg_sgqp_neg]
  have h : -sgqp m (-x) - -sgqp m (-y) = -(sgqp m (-x) - sgqp m (-y)) := by ring
  rw [h, abs_neg]
  refine (abs_sgqp_sub_sgqp_le_sum m (-x) (-y)).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [Pi.neg_apply]
  rw [show -x i - -y i = -(x i - y i) by ring, abs_neg]

theorem continuous_sgqp {K : ℕ} (m : ℕ) : Continuous (sgqp m : (Fin K → ℝ) → ℝ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hK : K = 0
  · subst hK
    refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy; simpa using hε
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    refine ⟨ε / (2 * K), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |sgqp m y - sgqp m x| ≤ ∑ i, |y i - x i| := abs_sgqp_sub_sgqp_le_sum m y x
      _ ≤ ∑ _i : Fin K, dist y x :=
        Finset.sum_le_sum fun i _ ↦ by simpa [Real.dist_eq] using dist_le_pi_dist y x i
      _ = (K : ℝ) * dist y x := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < (K : ℝ) * (ε / (2 * K)) := mul_lt_mul_of_pos_left hy hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := by linarith

theorem continuous_slqp {K : ℕ} (m : ℕ) : Continuous (slqp m : (Fin K → ℝ) → ℝ) := by
  have h : (slqp m : (Fin K → ℝ) → ℝ) = fun x ↦ -sgqp m (-x) := by
    ext x; exact slqp_eq_neg_sgqp_neg m x
  rw [h]
  exact (continuous_sgqp m).comp continuous_neg |>.neg

/-- **Property 5 (SGqP non-smoothness)** (`bare_jrnl.tex`):
For $1 \le m < K$, `sgqp m` is not differentiable at $0$ (hence neither everywhere differentiable
nor $C^1$-smooth). -/
theorem not_differentiableAt_zero_sgqp {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m < K) :
    ¬ DifferentiableAt ℝ (sgqp m : (Fin K → ℝ) → ℝ) 0 := by
  intro hdiff
  let f' := fderiv ℝ (sgqp m : (Fin K → ℝ) → ℝ) 0
  have hf' : HasFDerivAt (sgqp m : (Fin K → ℝ) → ℝ) f' 0 := hdiff.hasFDerivAt
  let e₀ : Fin K → ℝ := Pi.single ⟨0, by omega⟩ 1
  have hsgqp_e₀ : sgqp m e₀ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [sgqp_eq_sup'_binaryWeightFinset hmK.le]
      refine Finset.sup'_le _ _ fun a ha ↦ ?_
      rw [← Finset.mem_coe, coe_binaryWeightFinset, mem_binaryWeightSet_iff] at ha
      have hsum : ∑ i, a i * e₀ i = a ⟨0, by omega⟩ := by
        simp [e₀, Pi.single_apply]
      rw [hsum]
      rcases ha.1 ⟨0, by omega⟩ with h0 | h1 <;> linarith
    · let S : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ i.val < m
      have hScard : S.card = m := by
        have hbij : S = Finset.univ.map (Fin.castLEEmb hmK.le) := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castLEEmb_apply]
          exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
        rw [hbij, Finset.card_map, Finset.card_fin]
      have h0S : (⟨0, by omega⟩ : Fin K) ∈ S := by simp [S]; omega
      have hsumS : ∑ i ∈ S, e₀ i = 1 := by
        simp [e₀, Pi.single_apply, h0S]
      rw [← hsumS, ← hScard]
      exact sum_subset_le_sgqp e₀ S
  have hsgqp_neg_e₀ : sgqp m (-e₀) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [sgqp_eq_sup'_binaryWeightFinset hmK.le]
      refine Finset.sup'_le _ _ fun a ha ↦ ?_
      rw [← Finset.mem_coe, coe_binaryWeightFinset, mem_binaryWeightSet_iff] at ha
      have hsum : ∑ i, a i * (-e₀) i = -a ⟨0, by omega⟩ := by
        simp [e₀, Pi.single_apply]
      rw [hsum]
      rcases ha.1 ⟨0, by omega⟩ with h0 | h1 <;> linarith
    · let S : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ 0 < i.val ∧ i.val ≤ m
      have hScard : S.card = m := by
        let f : Fin m → Fin K := fun j ↦ ⟨j.val + 1, by omega⟩
        have hfinj : Function.Injective f := by
          intro j₁ j₂ h
          have hv : j₁.val + 1 = j₂.val + 1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        let emb : Fin m ↪ Fin K := ⟨f, hfinj⟩
        have hbij : S = Finset.univ.map emb := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · rintro ⟨hpos, hle⟩
            refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
            apply Fin.ext
            change (i.val - 1) + 1 = i.val
            omega
          · rintro ⟨j, rfl⟩
            change 0 < j.val + 1 ∧ j.val + 1 ≤ m
            exact ⟨by omega, by omega⟩
        rw [hbij, Finset.card_map, Finset.card_fin]
      have h0_not_S : (⟨0, by omega⟩ : Fin K) ∉ S := by simp [S]
      have hsumS : ∑ i ∈ S, (-e₀) i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ h0_not_S (h ▸ hi)
        simp [e₀, hne]
      rw [← hsumS, ← hScard]
      exact sum_subset_le_sgqp (-e₀) S
  have hscale : ∀ (v : Fin K → ℝ) {t : ℝ}, 0 ≤ t → sgqp m (t • v) = t * sgqp m v := by
    intro v t ht
    have hsmul : t • v = fun i ↦ t * v i := rfl
    rw [sgqp_def, hsmul, decSort_const_mul ht, prefixSum_def, ← Finset.mul_sum, ← prefixSum_def,
      ← sgqp_def]
  have hzero : sgqp m (0 : Fin K → ℝ) = 0 := by
    simpa using hscale 0 le_rfl
  have hline_pos := (hf'.hasLineDerivAt e₀).tendsto_slope_zero_right
  have hpos_eq : Filter.EventuallyEq (nhdsWithin 0 (Set.Ioi 0))
      (fun t : ℝ ↦ t⁻¹ • (sgqp m ((0 : Fin K → ℝ) + t • e₀) - sgqp m (0 : Fin K → ℝ)))
      (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    simp [zero_add, hzero, hscale e₀ ht_pos.le, hsgqp_e₀, smul_eq_mul, ht_pos.ne']
  have hf'_e₀ : f' e₀ = 1 :=
    tendsto_nhds_unique (hline_pos.congr' hpos_eq) tendsto_const_nhds
  have hline_neg := (hf'.hasLineDerivAt (-e₀)).tendsto_slope_zero_right
  have hneg_eq : Filter.EventuallyEq (nhdsWithin 0 (Set.Ioi 0))
      (fun t : ℝ ↦ t⁻¹ • (sgqp m ((0 : Fin K → ℝ) + t • (-e₀)) - sgqp m (0 : Fin K → ℝ)))
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    rw [zero_add, hscale (-e₀) ht_pos.le, hsgqp_neg_e₀, hzero]
    simp
  have hf'_neg_e₀ : f' (-e₀) = 0 :=
    tendsto_nhds_unique (hline_neg.congr' hneg_eq) tendsto_const_nhds
  rw [map_neg] at hf'_neg_e₀
  linarith

/-- **Property 5 (SLqP non-smoothness)** (`bare_jrnl.tex`):
For $1 \le m < K$, `slqp m` is not differentiable at $0$. -/
theorem not_differentiableAt_zero_slqp {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m < K) :
    ¬ DifferentiableAt ℝ (slqp m : (Fin K → ℝ) → ℝ) 0 := by
  intro hdiff
  have hsgqp : DifferentiableAt ℝ (sgqp m : (Fin K → ℝ) → ℝ) 0 := by
    have heq : (sgqp m : (Fin K → ℝ) → ℝ) = fun x ↦ -slqp m (-x) := by
      ext x; exact sgqp_eq_neg_slqp_neg m x
    rw [heq]
    have hneg : DifferentiableAt ℝ (fun x : Fin K → ℝ ↦ -x) 0 := differentiableAt_id.neg
    have hdiff0 : DifferentiableAt ℝ (slqp m : (Fin K → ℝ) → ℝ) (-(0 : Fin K → ℝ)) := by
      simpa using hdiff
    exact (DifferentiableAt.comp (g := slqp m) (f := fun x : Fin K → ℝ ↦ -x) 0 hdiff0 hneg).neg
  exact not_differentiableAt_zero_sgqp hm1 hmK hsgqp

theorem not_differentiable_sgqp {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m < K) :
    ¬ Differentiable ℝ (sgqp m : (Fin K → ℝ) → ℝ) :=
  fun h ↦ not_differentiableAt_zero_sgqp hm1 hmK (h 0)

theorem not_differentiable_slqp {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m < K) :
    ¬ Differentiable ℝ (slqp m : (Fin K → ℝ) → ℝ) :=
  fun h ↦ not_differentiableAt_zero_slqp hm1 hmK (h 0)

theorem not_contDiff_sgqp {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m < K) :
    ¬ ContDiff ℝ 1 (sgqp m : (Fin K → ℝ) → ℝ) :=
  fun h ↦ not_differentiable_sgqp hm1 hmK (h.differentiable one_ne_zero)

theorem not_contDiff_slqp {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m < K) :
    ¬ ContDiff ℝ 1 (slqp m : (Fin K → ℝ) → ℝ) :=
  fun h ↦ not_differentiable_slqp hm1 hmK (h.differentiable one_ne_zero)

/-- **Property 5 (percentile form)** (`bare_jrnl.tex`):
For $K \ge 1$, $q \le 100$, and $K_q \ne K$, both $F_{K_q}$ and $f_{K_q}$ are non-smooth. -/
theorem not_contDiff_sgqp_and_slqp_percentile {K : ℕ} {q : ℝ} (hK : 0 < K)
    (hq100 : q ≤ 100) (hne : percentileNum K q ≠ K) :
    ¬ ContDiff ℝ 1 (sgqp (percentileNum K q) : (Fin K → ℝ) → ℝ) ∧
      ¬ ContDiff ℝ 1 (slqp (percentileNum K q) : (Fin K → ℝ) → ℝ) := by
  have hm1 := one_le_percentileNum hK hq100
  have hm_le := percentileNum_le hK hq100
  have hmK : percentileNum K q < K := lt_of_le_of_ne hm_le hne
  exact ⟨not_contDiff_sgqp hm1 hmK, not_contDiff_slqp hm1 hmK⟩

/-- Smoothness exception when $K_q = K$ (`bare_jrnl.tex`, line 318): $F_K$ and $f_K$ are $C^\infty$
smooth. -/
theorem contDiff_sgqp_and_slqp_full (K : ℕ) :
    ContDiff ℝ ⊤ (sgqp K : (Fin K → ℝ) → ℝ) ∧ ContDiff ℝ ⊤ (slqp K : (Fin K → ℝ) → ℝ) := by
  let sumCLM : (Fin K → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin K, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i
  have hsum : ContDiff ℝ ⊤ (fun x : Fin K → ℝ ↦ ∑ i, x i) := by
    have heq : (fun x : Fin K → ℝ ↦ ∑ i, x i) = sumCLM := by
      ext x; simp [sumCLM]
    rw [heq]
    exact sumCLM.contDiff
  have h1 : (sgqp K : (Fin K → ℝ) → ℝ) = fun x ↦ ∑ i, x i := by ext x; exact sgqp_full_eq_sum x
  have h2 : (slqp K : (Fin K → ℝ) → ℝ) = fun x ↦ ∑ i, x i := by ext x; exact slqp_full_eq_sum x
  rw [h1, h2]
  exact ⟨hsum, hsum⟩

/-- **Property 7 (SLqP ordering)** (`bare_jrnl.tex`): For $x \in \mathbb{R}_+^K$
and $m_1 \le m_2$, $f_{m_1}(x) \le f_{m_2}(x)$. -/
theorem slqp_le_slqp_of_le {K m₁ m₂ : ℕ} {x : Fin K → ℝ} (hx : 0 ≤ x) (hm : m₁ ≤ m₂) :
    slqp m₁ x ≤ slqp m₂ x := by
  rw [slqp_def, slqp_def]
  have hinc : 0 ≤ incSort x := by
    have h0 : incSort (0 : Fin K → ℝ) = 0 := by
      ext i; obtain ⟨σ, hσ⟩ := exists_perm_incSort (0 : Fin K → ℝ); simp [hσ]
    rw [← h0]
    exact incSort_mono hx
  exact monotone_prefixSum hinc hm

/-- **Property 7 (SGqP ordering)** (`bare_jrnl.tex`): For $x \in \mathbb{R}_+^K$
and $m_1 \le m_2$, $F_{m_1}(x) \le F_{m_2}(x)$. -/
theorem sgqp_le_sgqp_of_le {K m₁ m₂ : ℕ} {x : Fin K → ℝ} (hx : 0 ≤ x) (hm : m₁ ≤ m₂) :
    sgqp m₁ x ≤ sgqp m₂ x := by
  rw [sgqp_def, sgqp_def]
  have hdec : 0 ≤ decSort x := by
    have h0 : decSort (0 : Fin K → ℝ) = 0 := by
      ext i; obtain ⟨σ, hσ⟩ := exists_perm_decSort (0 : Fin K → ℝ); simp [hσ]
    rw [← h0]
    exact decSort_mono hx
  exact monotone_prefixSum hdec hm

/-- **Property 7 (strict percentile number form)** (`bare_jrnl.tex`). -/
theorem slqp_and_sgqp_ordering {K : ℕ} {q₁ q₂ : ℝ} {x : Fin K → ℝ} (hx : 0 ≤ x)
    (hlt : percentileNum K q₁ < percentileNum K q₂) :
    slqp (percentileNum K q₁) x ≤ slqp (percentileNum K q₂) x ∧
      sgqp (percentileNum K q₁) x ≤ sgqp (percentileNum K q₂) x :=
  ⟨slqp_le_slqp_of_le hx hlt.le, sgqp_le_sgqp_of_le hx hlt.le⟩

end Papers.arxiv_2403_16344
