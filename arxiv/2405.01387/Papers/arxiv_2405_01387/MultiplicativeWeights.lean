module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Abernethy, Robert E. Schapire, Umar
   Syed, "Lexicographic Optimization: Algorithms and Stability", arXiv:2405.01387,
   https://arxiv.org/abs/2405.01387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01387.ZeroSumMWU
public import Papers.arxiv_2405_01387.ConvexPolytopeStability
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FrankWolfe.LineSearch
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Exponential Smoothness, Frank–Wolfe Equivalence, and MWU Convergence

Formalization of the smooth log-exponential objective `H_c`, its exact gradient and
`(c * ‖M‖_F²)`-smoothness (with counterexample to unnormalized `c`-smoothness), equivalence
between Algorithm 2 (`alg:mwu`, `η_t = c / t`) and Frank–Wolfe (`γ_t = 1 / t`), the
`O(c log T / T)` rate, and lexicographic convergence on polytopes `{M q : q ∈ Δ_n}` from
Section 5.3 of Abernethy, Schapire, and Syed, *Lexicographic Optimization: Algorithms and
Stability* (`arXiv:2405.01387`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_01387.logExpLoss`, `Papers.arxiv_2405_01387.softmaxWeights`,
  `Papers.arxiv_2405_01387.matrixFrobNormSq`,
  `Papers.arxiv_2405_01387.isMinOn_logExpLoss_iff_isMinOn_expLoss`: log-exponential objective
  `H_c` and equivalence of minimizers with `expLoss`.
- `Papers.arxiv_2405_01387.hasFDerivAt_logExpLoss`,
  `Papers.arxiv_2405_01387.hasLipschitzGrad_logExpLoss`,
  `Papers.arxiv_2405_01387.not_unnormalized_c_smooth_logExpLoss`,
  `Papers.arxiv_2405_01387.convexOn_logExpLoss`: exact gradient `-Mᵀ softmaxWeights M c q`,
  `(c * ‖M‖_F²)`-Lipschitz gradient, counterexample to unnormalized `c`-smoothness, and
  convexity.
- `Papers.arxiv_2405_01387.mwu_eq_frankWolfe`, `Papers.arxiv_2405_01387.mwu_logExpLoss_rate`:
  equivalence between `alg:mwu` (`η_t = c / t`) and Frank–Wolfe (`γ_t = 1 / t`), and the
  `O(c log T / T)` rate (`paper.tex:713-745`).
- `Papers.arxiv_2405_01387.image_mulVec_stdSimplex_eq_convexHull`,
  `Papers.arxiv_2405_01387.isLexStable_image_mulVec_stdSimplex`,
  `Papers.arxiv_2405_01387.mwu_isNearExpLossMin_eventually`,
  `Papers.arxiv_2405_01387.mwu_lexDistort_eventually_lt`: polytope characterization of
  `{M q : q ∈ Δ_n}`, lexicographic stability, and lexicographic convergence of `mwuAvgQ q T`.

## Formalization Notes

- `paper.tex:707` claims `H_c` is `c`-smooth without normalizing by `M`; this fails unnormalized
  (`not_unnormalized_c_smooth_logExpLoss`), and the exact Lipschitz-gradient constant in `ℓ₂`
  is `c * ‖M‖_F²` (`hasLipschitzGrad_logExpLoss`).
- `paper.tex:738-742` omits `Mᵀ` in `∇ H_c(q̄)` (`hasFDerivAt_logExpLoss`) and initializes
  Frank–Wolfe at `q̄₀ ∈ Δ_n` despite `mwuAvgQ q 0 = 0`; exact equivalence with `alg:mwu` holds
  from iterate `t ≥ 1` (`mwu_eq_frankWolfe`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2405_01387

section LogExpSmoothnessAndRate

variable {m n : ℕ}

/-- The log-exponential objective `H_c(q) = (1 / c) * log (∑ i, exp (-c * (M *ᵥ q) i))`. -/
noncomputable def logExpLoss (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / c) * Real.log (∑ i : Fin m, Real.exp (-c * (M *ᵥ q.ofLp) i))

theorem logExpLoss_def (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    logExpLoss M c q =
      (1 / c) * Real.log (∑ i : Fin m, Real.exp (-c * (M *ᵥ q.ofLp) i)) := by rfl

@[simp]
theorem logExpLoss_apply (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    logExpLoss M c q =
      (1 / c) * Real.log (∑ i : Fin m, Real.exp (-c * (M *ᵥ q.ofLp) i)) := by rfl

theorem logExpLoss_eq_div_mul_log_expLoss (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    logExpLoss M c q = (1 / c) * Real.log (expLoss c (M *ᵥ q.ofLp)) := by
  rw [logExpLoss_apply, expLoss_apply]

/-- Softmax weights `softmaxWeights M c q i = exp (-c * (M *ᵥ q) i) / ∑ j, exp (-c * (M *ᵥ q) j)`.
-/
noncomputable def softmaxWeights (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (q : Fin n → ℝ) (i : Fin m) : ℝ :=
  Real.exp (-c * (M *ᵥ q) i) / ∑ j : Fin m, Real.exp (-c * (M *ᵥ q) j)

theorem softmaxWeights_def (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (q : Fin n → ℝ) :
    softmaxWeights M c q =
      fun i ↦ Real.exp (-c * (M *ᵥ q) i) / ∑ j : Fin m, Real.exp (-c * (M *ᵥ q) j) := by rfl

@[simp]
theorem softmaxWeights_apply (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (q : Fin n → ℝ) (i : Fin m) :
    softmaxWeights M c q i =
      Real.exp (-c * (M *ᵥ q) i) / ∑ j : Fin m, Real.exp (-c * (M *ᵥ q) j) := by rfl

/-- Squared Frobenius norm `‖M‖_F² = ∑ i, ∑ j, (M i j) ^ 2`. -/
def matrixFrobNormSq (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

theorem matrixFrobNormSq_def (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobNormSq M = ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by rfl

theorem matrixFrobNormSq_nonneg (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matrixFrobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma softmaxWeights_nonneg (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (q : Fin n → ℝ)
    (i : Fin m) : 0 ≤ softmaxWeights M c q i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

private lemma sum_softmaxWeights (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (q : Fin n → ℝ)
    (hm : 0 < m) : ∑ i : Fin m, softmaxWeights M c q i = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpos : 0 < ∑ j : Fin m, Real.exp (-c * (M *ᵥ q) j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  simp_rw [softmaxWeights_apply, ← Finset.sum_div, div_self hpos.ne']

/-- For `0 < m` and `0 < c`, `q ∈ Δ_n` minimizes `H_c` iff it minimizes `expLoss c (M *ᵥ q)`. -/
theorem isMinOn_logExpLoss_iff_isMinOn_expLoss (M : Matrix (Fin m) (Fin n) ℝ)
    (hm : 0 < m) {c : ℝ} (hc : 0 < c) {q : Fin n → ℝ} :
    IsMinOn (fun qv : Fin n → ℝ ↦ logExpLoss M c (WithLp.toLp 2 qv))
        (Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) q ↔
      IsMinOn (fun qv : Fin n → ℝ ↦ expLoss c (M *ᵥ qv))
        (Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) q := by
  have : NeZero m := ⟨hm.ne'⟩
  have hne : ∀ u : Fin n → ℝ, 0 < expLoss c (M *ᵥ u) := fun u ↦ expLoss_pos c (M *ᵥ u)
  simp only [isMinOn_iff, logExpLoss_eq_div_mul_log_expLoss]
  exact forall₂_congr fun u _ ↦
    by rw [mul_le_mul_iff_right₀ (one_div_pos.mpr hc), Real.log_le_log_iff (hne q) (hne u)]

private lemma inner_toLp_neg_transpose_mulVec (M : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (-(Mᵀ *ᵥ w)), v⟫_ℝ = -∑ i : Fin m, w i * (M *ᵥ v.ofLp) i := by
  rw [PiLp.inner_apply]
  simp only [Pi.neg_apply, RCLike.inner_apply, conj_trivial, mul_neg, Finset.sum_neg_distrib,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toLp_row (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪WithLp.toLp 2 (M i), v⟫_ℝ = (M *ᵥ v.ofLp) i := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Exact Fréchet derivative `∇ H_c(q) = -Mᵀ softmaxWeights M c q` (`paper.tex:739` omitted
`Mᵀ`). -/
theorem hasFDerivAt_logExpLoss (M : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0)
    (hm : 0 < m) (q : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (logExpLoss M c)
      (innerSL ℝ (WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c q.ofLp)))) q := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let L : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i ↦ (-c) • innerSL ℝ (WithLp.toLp 2 (M i))
  have hlin : ∀ i : Fin m,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ -c * (M *ᵥ x.ofLp) i) (L i) q := fun i ↦ by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ -c * (M *ᵥ x.ofLp) i) = fun x ↦ L i x from
      funext fun x ↦ by simp [L, inner_toLp_row]]
    exact (L i).hasFDerivAt
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin m, Real.exp (-c * (M *ᵥ x.ofLp) i))
      (∑ i : Fin m, Real.exp (-c * (M *ᵥ q.ofLp) i) • L i) q := by
    simpa using HasFDerivAt.fun_sum fun i _ ↦ (hlin i).exp
  have hden_pos : 0 < ∑ j : Fin m, Real.exp (-c * (M *ᵥ q.ofLp) j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine (((hsum.log hden_pos.ne').const_smul (1 / c)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [logExpLoss_apply])).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, smul_eq_mul, L, coe_innerSL_apply, inner_toLp_row,
    inner_toLp_neg_transpose_mulVec, softmaxWeights_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hc, hden_pos.ne']

private lemma sq_mulVec_le_frob (M : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, ((M *ᵥ v.ofLp) i) ^ 2 ≤ matrixFrobNormSq M * ‖v‖ ^ 2 := by
  have hv : ‖v‖ ^ 2 = ∑ j : Fin n, (v.ofLp j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]
  rw [matrixFrobNormSq_def, hv, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v.ofLp

/-- `logExpLoss M c` has `(c * matrixFrobNormSq M)`-Lipschitz gradient for `0 < m` and `0 < c`.
-/
theorem hasLipschitzGrad_logExpLoss (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) :
    TauCeti.HasLipschitzGrad (c * matrixFrobNormSq M) (logExpLoss M c)
      (fun q ↦ WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c q.ofLp))) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨mul_nonneg hc.le (matrixFrobNormSq_nonneg M),
    fun q ↦ hasFDerivAt_logExpLoss M hc.ne' hm q, fun q q' ↦ ?_⟩
  set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c x.ofLp))
  set r : EuclideanSpace ℝ (Fin n) := g q - g q'
  by_cases hr0 : r = 0
  · rw [hr0, norm_zero]
    exact mul_nonneg (mul_nonneg hc.le (matrixFrobNormSq_nonneg M)) (norm_nonneg _)
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  let a : Fin m → ℝ := fun i ↦ -c * (M *ᵥ q'.ofLp) i
  let dz : Fin m → ℝ := fun i ↦ -c * (M *ᵥ q.ofLp) i - a i
  let z : ℝ → Fin m → ℝ := fun t i ↦ a i + t * dz i
  let Z : ℝ → ℝ := fun t ↦ ∑ j : Fin m, Real.exp (z t j)
  let w : ℝ → Fin m → ℝ := fun t i ↦ Real.exp (z t i) / Z t
  let mr : Fin m → ℝ := fun i ↦ (M *ᵥ r.ofLp) i
  let ψ : ℝ → ℝ := fun t ↦ -∑ i : Fin m, w t i * mr i
  have hZ_pos : ∀ t : ℝ, 0 < Z t :=
    fun t ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw_nn : ∀ t i, 0 ≤ w t i := fun t i ↦ div_nonneg (Real.exp_pos _).le (hZ_pos t).le
  have hw_sum : ∀ t, ∑ i : Fin m, w t i = 1 := fun t ↦ by
    dsimp only [w, Z]; rw [← Finset.sum_div, div_self (by simpa [Z] using (hZ_pos t).ne')]
  have hr_sq : ‖r‖ ^ 2 = ψ 1 - ψ 0 := by
    have hin : ‖r‖ ^ 2 = ⟪g q, r⟫_ℝ - ⟪g q', r⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, show r = g q - g q' from rfl, inner_sub_left]
    rw [hin, inner_toLp_neg_transpose_mulVec, inner_toLp_neg_transpose_mulVec]
    simp only [ψ, w, z, Z, dz, a, zero_mul, add_zero, one_mul, add_sub_cancel,
      softmaxWeights_apply, mr]
  let μ : ℝ → ℝ := fun t ↦ ∑ j : Fin m, w t j * dz j
  let ψ' : ℝ → ℝ := fun t ↦ -∑ i : Fin m, w t i * (dz i - μ t) * mr i
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hexp : ∀ i : Fin m, HasDerivAt (fun s ↦ Real.exp (z s i)) (Real.exp (z t i) * dz i) t :=
      fun i ↦ by
        have hlin : HasDerivAt (fun s ↦ z s i) (dz i) t := by
          simpa [z] using ((hasDerivAt_id t).mul_const (dz i)).const_add (a i)
        exact (Real.hasDerivAt_exp (z t i)).comp t hlin
    have hZ_der : HasDerivAt Z (∑ j : Fin m, Real.exp (z t j) * dz j) t := by
      simpa using HasDerivAt.fun_sum fun j _ ↦ hexp j
    have hw_der : ∀ i : Fin m, HasDerivAt (fun s ↦ w s i) (w t i * (dz i - μ t)) t := fun i ↦ by
      refine ((hexp i).div hZ_der (hZ_pos t).ne').congr_deriv ?_
      simp only [w, μ]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      field_simp [(hZ_pos t).ne']
    have hsum_w : HasDerivAt (fun s ↦ ∑ i : Fin m, w s i * mr i)
        (∑ i : Fin m, w t i * (dz i - μ t) * mr i) t := by
      simpa using HasDerivAt.fun_sum fun i _ ↦ (hw_der i).mul_const (mr i)
    exact hsum_w.neg.congr_deriv (by simp [ψ'])
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
    (continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt).continuousOn
    fun s _ ↦ hderiv s
  rw [sub_zero, div_one, ← hr_sq] at ht
  have hcs : (ψ' t) ^ 2 ≤
      (∑ i : Fin m, w t i * (dz i - μ t) ^ 2) * (∑ i : Fin m, w t i * (mr i) ^ 2) := by
    have hrew : ψ' t =
        -(∑ i : Fin m, (Real.sqrt (w t i) * (dz i - μ t)) * (Real.sqrt (w t i) * mr i)) := by
      simp only [ψ']; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc w t i * (dz i - μ t) * mr i
          = (Real.sqrt (w t i) * Real.sqrt (w t i)) * (dz i - μ t) * mr i := by
            rw [Real.mul_self_sqrt (hw_nn t i)]
        _ = (Real.sqrt (w t i) * (dz i - μ t)) * (Real.sqrt (w t i) * mr i) := by ring
    rw [hrew, neg_sq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn t i)]
  have hvar : ∑ i : Fin m, w t i * (dz i - μ t) ^ 2 ≤ ∑ i : Fin m, w t i * (dz i) ^ 2 := by
    have h1 : ∀ i : Fin m, w t i * (dz i - μ t) ^ 2 =
        w t i * (dz i) ^ 2 - 2 * μ t * (w t i * dz i) + (μ t) ^ 2 * w t i := fun i ↦ by ring
    have heq : ∑ i : Fin m, w t i * (dz i - μ t) ^ 2 =
        (∑ i : Fin m, w t i * (dz i) ^ 2) - (μ t) ^ 2 := by
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum t]
      simp only [μ]; ring
    rw [heq]; linarith [sq_nonneg (μ t)]
  have hdz_eq : ∀ i : Fin m, dz i = -c * (M *ᵥ (q - q').ofLp) i := fun i ↦ by
    simp only [dz, a, PiLp.sub_apply, Matrix.mulVec, dotProduct]
    rw [← mul_sub]; congr 1; simp only [Finset.sum_sub_distrib, mul_sub]
  have hw_le_one : ∀ i : Fin m, w t i ≤ 1 := fun i ↦ by
    rw [← hw_sum t]; exact Finset.single_le_sum (fun j _ ↦ hw_nn t j) (Finset.mem_univ i)
  have hbd1 : ∑ i : Fin m, w t i * (dz i) ^ 2 ≤ c ^ 2 * matrixFrobNormSq M * ‖q - q'‖ ^ 2 := by
    calc ∑ i : Fin m, w t i * (dz i) ^ 2
        ≤ ∑ i : Fin m, (dz i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hw_le_one i)
      _ = c ^ 2 * ∑ i : Fin m, ((M *ᵥ (q - q').ofLp) i) ^ 2 := by
          simp_rw [hdz_eq, mul_pow, neg_sq, ← Finset.mul_sum]
      _ ≤ c ^ 2 * (matrixFrobNormSq M * ‖q - q'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_mulVec_le_frob M (q - q')) (sq_nonneg c)
      _ = c ^ 2 * matrixFrobNormSq M * ‖q - q'‖ ^ 2 := by ring
  have hbd2 : ∑ i : Fin m, w t i * (mr i) ^ 2 ≤ matrixFrobNormSq M * ‖r‖ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hw_le_one i)).trans <|
      by simpa [mr] using sq_mulVec_le_frob M r
  have hsq_final : (‖r‖ ^ 2) ^ 2 ≤ (c * matrixFrobNormSq M * ‖q - q'‖ * ‖r‖) ^ 2 := by
    rw [← ht]
    exact hcs.trans ((mul_le_mul (hvar.trans hbd1) hbd2
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn t i) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg c) (matrixFrobNormSq_nonneg M))
        (sq_nonneg _))).trans_eq (by ring))
  have hrhs_nn : 0 ≤ c * matrixFrobNormSq M * ‖q - q'‖ * ‖r‖ := by
    have := matrixFrobNormSq_nonneg M; positivity
  have hr2_le : ‖r‖ ^ 2 ≤ c * matrixFrobNormSq M * ‖q - q'‖ * ‖r‖ := by nlinarith [sq_nonneg ‖r‖]
  rw [sq] at hr2_le; exact le_of_mul_le_mul_right hr2_le hr_pos

/-- Counterexample refuting the unnormalized `c`-smoothness claim in `paper.tex:707`. -/
theorem not_unnormalized_c_smooth_logExpLoss :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q q' : EuclideanSpace ℝ (Fin 2)),
      q.ofLp ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑t.weights) ∧
      q'.ofLp ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑t.weights) ∧
      (1 : ℝ) * ‖q - q'‖ < ‖WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 q.ofLp)) -
        WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 q'.ofLp))‖ ∧
      ¬ TauCeti.HasLipschitzGrad 1 (logExpLoss M 1)
          (fun x ↦ WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 x.ofLp))) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 2]]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hq : q.ofLp ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑t.weights) :=
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num [q], by simp [q, Fin.sum_univ_two]⟩
  have hq' : q'.ofLp ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑t.weights) :=
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num [q'], by simp [q', Fin.sum_univ_two]⟩
  have hqq'_sq : ‖q - q'‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [q, q', Fin.sum_univ_two]; norm_num
  set eneg : ℝ := Real.exp (-2)
  have hepos_gt : 3 < Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hdiff_gt : 1 < 2 * (1 - eneg) / (eneg + 1) := by
    rw [lt_div_iff₀ (by positivity : 0 < eneg + 1), show eneg = (Real.exp 2)⁻¹ from Real.exp_neg 2]
    have h1 : (1 + (Real.exp 2)⁻¹) * Real.exp 2 = Real.exp 2 + 1 := by
      field_simp [(Real.exp_pos 2).ne']
    have h2 : 2 * (1 - (Real.exp 2)⁻¹) * Real.exp 2 = 2 * (Real.exp 2 - 1) := by
      field_simp [(Real.exp_pos 2).ne']
    nlinarith [Real.exp_pos 2]
  have hgrad_diff :
      ‖WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 q.ofLp)) -
        WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 q'.ofLp))‖ ^ 2 =
        2 * (2 * (1 - eneg) / (eneg + 1)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h0 : -(Mᵀ *ᵥ softmaxWeights M 1 q.ofLp) 0 -
        (-(Mᵀ *ᵥ softmaxWeights M 1 q'.ofLp) 0) = 2 * (1 - eneg) / (eneg + 1) := by
      simp [M, q, q', softmaxWeights_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, eneg]; ring
    have h1 : -(Mᵀ *ᵥ softmaxWeights M 1 q.ofLp) 1 -
        (-(Mᵀ *ᵥ softmaxWeights M 1 q'.ofLp) 1) = -(2 * (1 - eneg) / (eneg + 1)) := by
      simp [M, q, q', softmaxWeights_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, eneg]; ring
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change (-(Mᵀ *ᵥ softmaxWeights M 1 q.ofLp) 0 - (-(Mᵀ *ᵥ softmaxWeights M 1 q'.ofLp) 0)) ^ 2 +
      (-(Mᵀ *ᵥ softmaxWeights M 1 q.ofLp) 1 - (-(Mᵀ *ᵥ softmaxWeights M 1 q'.ofLp) 1)) ^ 2 = _
    rw [h0, h1, neg_sq]; ring
  have hlt_sq : ((1 : ℝ) * ‖q - q'‖) ^ 2 <
      ‖WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 q.ofLp)) -
        WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 q'.ofLp))‖ ^ 2 := by
    rw [one_mul, hqq'_sq, hgrad_diff]; nlinarith [hdiff_gt]
  have hlt : (1 : ℝ) * ‖q - q'‖ <
      ‖WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 q.ofLp)) -
        WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 q'.ofLp))‖ := by
    nlinarith [norm_nonneg (q - q'),
      norm_nonneg (WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 q.ofLp)) -
        WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M 1 q'.ofLp)))]
  exact ⟨M, q, q', hq, hq', hlt, fun hsm ↦ by linarith [hsm.lipschitz q q']⟩

/-- Supporting-hyperplane inequality for `logExpLoss M c` when `0 < m` and `0 < c`. -/
theorem logExpLoss_add_inner_le (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) (x y : EuclideanSpace ℝ (Fin n)) :
    logExpLoss M c x + ⟪WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c x.ofLp)), y - x⟫_ℝ ≤
      logExpLoss M c y := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set w : Fin m → ℝ := softmaxWeights M c x.ofLp
  have hw_nn : ∀ i : Fin m, 0 ≤ w i := softmaxWeights_nonneg M c x.ofLp
  have hw_sum : ∑ i : Fin m, w i = 1 := sum_softmaxWeights M c x.ofLp hm
  let u : Fin m → ℝ := fun i ↦ -c * (M *ᵥ y.ofLp) i - (-c * (M *ᵥ x.ofLp) i)
  let μ : ℝ := ∑ i : Fin m, w i * u i
  have hsum_exp : ∑ i : Fin m, w i * Real.exp (u i) =
      (∑ i : Fin m, Real.exp (-c * (M *ᵥ y.ofLp) i)) /
        (∑ j : Fin m, Real.exp (-c * (M *ᵥ x.ofLp) j)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, softmaxWeights_apply, u, Real.exp_sub]
    field_simp [(Real.exp_pos (-c * (M *ᵥ x.ofLp) i)).ne']
  have hx_pos : 0 < ∑ j : Fin m, Real.exp (-c * (M *ᵥ x.ofLp) j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hy_pos : 0 < ∑ i : Fin m, Real.exp (-c * (M *ᵥ y.ofLp) i) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hgibbs : Real.exp μ ≤ ∑ i : Fin m, w i * Real.exp (u i) := by
    have h1 : 1 ≤ ∑ i : Fin m, w i * Real.exp (u i - μ) := by
      have hterm : ∑ i : Fin m, w i * ((u i - μ) + 1) = 1 := by
        have hrew : ∀ i : Fin m, w i * ((u i - μ) + 1) = (w i + w i * u i) - μ * w i :=
          fun i ↦ by ring
        simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum]
        dsimp [μ]; ring
      rw [← hterm]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u i - μ)) (hw_nn i)
    have hexp_eq : ∑ i : Fin m, w i * Real.exp (u i - μ) =
        Real.exp (-μ) * ∑ i : Fin m, w i * Real.exp (u i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.exp_sub, Real.exp_neg]; ring
    rw [hexp_eq, Real.exp_neg] at h1
    simpa [mul_inv_cancel₀ (Real.exp_pos μ).ne'] using
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos μ).le
  have hlog : μ ≤ c * (logExpLoss M c y - logExpLoss M c x) := by
    have hle := Real.log_le_log (Real.exp_pos μ) hgibbs
    rw [Real.log_exp, hsum_exp, Real.log_div hy_pos.ne' hx_pos.ne'] at hle
    simp only [logExpLoss_apply]
    have hc_ne : c ≠ 0 := hc.ne'
    have hmul : c * ((1 / c) * Real.log (∑ i, Real.exp (-c * (M *ᵥ y.ofLp) i)) -
        (1 / c) * Real.log (∑ i, Real.exp (-c * (M *ᵥ x.ofLp) i))) =
      Real.log (∑ i, Real.exp (-c * (M *ᵥ y.ofLp) i)) -
        Real.log (∑ i, Real.exp (-c * (M *ᵥ x.ofLp) i)) := by field_simp [hc_ne]
    linarith
  have hμ_eq : μ = c * ⟪WithLp.toLp 2 (-(Mᵀ *ᵥ w)), y - x⟫_ℝ := by
    rw [inner_toLp_neg_transpose_mulVec, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff : (M *ᵥ (y - x).ofLp) i = (M *ᵥ y.ofLp) i - (M *ᵥ x.ofLp) i := by
      simp only [Matrix.mulVec, dotProduct, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    dsimp only [μ, u]; rw [hdiff]; ring
  rw [hμ_eq] at hlog; linarith [le_of_mul_le_mul_left hlog hc]

/-- For `0 < m` and `0 < c`, `logExpLoss M c` is convex on `Set.univ`. -/
theorem convexOn_logExpLoss (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) : ConvexOn ℝ Set.univ (logExpLoss M c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : EuclideanSpace ℝ (Fin n) := a • x + b • y
  set g := WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c z.ofLp))
  have hcomb := add_le_add
    (mul_le_mul_of_nonneg_left (logExpLoss_add_inner_le M hm hc z x) ha)
    (mul_le_mul_of_nonneg_left (logExpLoss_add_inner_le M hm hc z y) hb)
  have hlin : a * ⟪g, x - z⟫_ℝ + b * ⟪g, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have h0 : a • (x - z) + b • (y - z) = 0 := by
      calc a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z := by module
        _ = 0 := by rw [hab, one_smul]; simp [z]
    rw [h0, inner_zero_right]
  have hz_sum : a * logExpLoss M c z + b * logExpLoss M c z = logExpLoss M c z := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]; linarith

/-- Equivalence between Algorithm 2 (`alg:mwu`) with `η t = c / (t + 1)` and Frank–Wolfe with
`γ t = 1 / (t + 1)` on `logExpLoss M c`. -/
theorem mwu_eq_frankWolfe (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) {p : ℕ → Fin m → ℝ}
    {q : ℕ → Fin n → ℝ} (htraj : IsMwuTrajectory M (fun t ↦ c / (t + 1 : ℝ)) p q) :
    (∀ t : ℕ, p t = softmaxWeights M c (mwuAvgQ q t)) ∧
    (∀ t : ℕ, Optimization.IsLinearMinOracle
      (WithLp.toLp 2 '' Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights))
      (WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c (mwuAvgQ q t)))) (WithLp.toLp 2 (q t))) ∧
    (∀ t : ℕ, mwuAvgQ q (t + 1) =
      (1 - 1 / (t + 1 : ℝ)) • mwuAvgQ q t + (1 / (t + 1 : ℝ)) • q t) ∧
    Optimization.IsFrankWolfeSeq
      (WithLp.toLp 2 '' Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights))
      (fun z ↦ WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c z.ofLp)))
      (fun t ↦ WithLp.toLp 2 (mwuAvgQ q (t + 1))) (fun t ↦ WithLp.toLp 2 (q (t + 1)))
      (fun t ↦ 1 / (t + 2 : ℝ)) := by
  have htr := isMwuTrajectory_iff.mp htraj
  have hp_eq : ∀ t : ℕ, p t = softmaxWeights M c (mwuAvgQ q t) := fun t ↦ by
    cases t with
    | zero =>
      rw [htr.2.2.2]; ext i
      have h0 : mwuAvgQ q 0 = 0 := by ext j; simp [mwuAvgQ_apply]
      rw [mwuWeights_zero_apply, h0, softmaxWeights_apply]; simp
    | succ t =>
      rw [htr.2.2.2]; ext i; rw [mwuWeights_succ_apply, softmaxWeights_apply]
      have harg : ∀ r : Fin m,
          -(c / (t + 1 : ℝ)) * ∑ s' ∈ Finset.range (t + 1), (M *ᵥ q s') r =
            -c * (M *ᵥ mwuAvgQ q (t + 1)) r := fun r ↦ by
        simp only [mwuAvgQ_apply, Matrix.mulVec, dotProduct]
        have hterm : ∀ s' ∈ Finset.range (t + 1),
            -(c / (t + 1 : ℝ)) * ∑ j : Fin n, M r j * q s' j =
              ∑ j : Fin n, -c * (M r j * ((1 / (t + 1 : ℝ)) * q s' j)) := fun s' _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; simp_rw [Finset.mul_sum]
      simp_rw [harg]
  have hlmo : ∀ t : ℕ, Optimization.IsLinearMinOracle
      (WithLp.toLp 2 '' Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights))
      (WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c (mwuAvgQ q t))))
      (WithLp.toLp 2 (q t)) := fun t ↦ by
    rw [Optimization.isLinearMinOracle_iff]
    refine ⟨⟨q t, (htr.2.2.1 t).1, rfl⟩, fun _ ⟨q', hq', hqe⟩ ↦ ?_⟩; subst hqe
    have hinner : ∀ u : Fin n → ℝ,
        ⟪WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c (mwuAvgQ q t))), WithLp.toLp 2 u⟫_ℝ =
          -(∑ i : Fin m, ∑ j : Fin n, p t i * M i j * u j) := fun u ↦ by
      rw [inner_toLp_neg_transpose_mulVec, ← hp_eq t]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦
        by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hinner (q t), hinner q', neg_le_neg_iff]; exact (htr.2.2.1 t).2 q' hq'
  have hrec : ∀ t : ℕ, mwuAvgQ q (t + 1) =
      (1 - 1 / (t + 1 : ℝ)) • mwuAvgQ q t + (1 / (t + 1 : ℝ)) • q t := fun t ↦ by
    ext j
    simp only [mwuAvgQ_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ]
    cases t with
    | zero => simp
    | succ t =>
      have ht1 : (t + 1 : ℝ) ≠ 0 := by positivity
      have ht2 : (t + 1 + 1 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [ht1, ht2]; ring
  have hfw : Optimization.IsFrankWolfeSeq
      (WithLp.toLp 2 '' Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights))
      (fun z ↦ WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c z.ofLp)))
      (fun t ↦ WithLp.toLp 2 (mwuAvgQ q (t + 1))) (fun t ↦ WithLp.toLp 2 (q (t + 1)))
      (fun t ↦ 1 / (t + 2 : ℝ)) := by
    rw [Optimization.isFrankWolfeSeq_iff]
    refine ⟨⟨mwuAvgQ q 1, htraj.mwuAvgQ_mem_stdSimplex one_pos, rfl⟩, fun t ↦ ?_⟩
    refine ⟨hlmo (t + 1), ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩, ?_⟩
    have hrec' := hrec (t + 1)
    rw [show ((t + 1 : ℕ) + 1 : ℝ) = (t + 2 : ℝ) by push_cast; ring] at hrec'
    ext j; simpa using congr_fun hrec' j
  exact ⟨hp_eq, hlmo, hrec, hfw⟩

private lemma norm_sq_le_one_of_mem_simplex {n : ℕ} {q : Fin n → ℝ}
    (hq : q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) :
    ‖WithLp.toLp 2 q‖ ^ 2 ≤ 1 := by
  have hmem := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq hmem.2
  rw [Real.norm_eq_abs, sq_abs]
  have hj : q j ≤ 1 := hmem.2 ▸ Finset.single_le_sum (fun k _ ↦ hmem.1 k) (Finset.mem_univ j)
  nlinarith [hmem.1 j]

private lemma norm_sq_sub_le_two_of_mem_simplex {n : ℕ} {q₁ q₂ : Fin n → ℝ}
    (hq₁ : q₁ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights))
    (hq₂ : q₂ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) :
    ‖WithLp.toLp 2 q₁ - WithLp.toLp 2 q₂‖ ^ 2 ≤ 2 := by
  have h1 := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq₁
  have h2 := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq₂
  have hsub : ‖WithLp.toLp 2 q₁ - WithLp.toLp 2 q₂‖ ^ 2 ≤
      ‖WithLp.toLp 2 q₁‖ ^ 2 + ‖WithLp.toLp 2 q₂‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by nlinarith [h1.1 j, h2.1 j]
  linarith [norm_sq_le_one_of_mem_simplex hq₁, norm_sq_le_one_of_mem_simplex hq₂]

/-- Convergence rate `O(c log T / T)` (`paper.tex:713-718`) for Algorithm 2 (`alg:mwu`) with
learning rate `η t = c / (t + 1)`. -/
theorem mwu_logExpLoss_rate (M : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 < c)
    {p : ℕ → Fin m → ℝ} {q : ℕ → Fin n → ℝ}
    (htraj : IsMwuTrajectory M (fun t ↦ c / (t + 1 : ℝ)) p q) :
    (∀ T ≥ 1,
      logExpLoss M c (WithLp.toLp 2 (mwuAvgQ q T)) -
          sInf ((fun qv : Fin n → ℝ ↦ logExpLoss M c (WithLp.toLp 2 qv)) ''
            Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) ≤
        ((1 / 2 + Real.log T) / T) * (c * matrixFrobNormSq M)) ∧
    (∀ T ≥ 2,
      logExpLoss M c (WithLp.toLp 2 (mwuAvgQ q T)) -
          sInf ((fun qv : Fin n → ℝ ↦ logExpLoss M c (WithLp.toLp 2 qv)) ''
            Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) ≤
        (2 * matrixFrobNormSq M * c * Real.log T) / T) := by
  have htr := isMwuTrajectory_iff.mp htraj
  have hm := htr.1
  have hsmooth := hasLipschitzGrad_logExpLoss M hm hc
  obtain ⟨_, hlmo, hrec, _⟩ := mwu_eq_frankWolfe M c htraj
  let S : Set (Fin n → ℝ) := Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)
  have hS_comp : IsCompact S := isCompact_range <| continuous_pi fun j ↦
    (continuous_apply j).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ := hS_comp.exists_isMinOn ⟨q 0, (htr.2.2.1 0).1⟩
    (hsmooth.continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ))).continuousOn
  have hinf_eq : sInf ((fun qv : Fin n → ℝ ↦ logExpLoss M c (WithLp.toLp 2 qv)) '' S) =
      logExpLoss M c (WithLp.toLp 2 qStar) := le_antisymm
    (csInf_le ⟨logExpLoss M c (WithLp.toLp 2 qStar), by rintro _ ⟨u, hu, rfl⟩; exact hqStar_min hu⟩
      (Set.mem_image_of_mem _ hqStar_mem))
    (le_csInf (Set.image_nonempty.mpr ⟨q 0, (htr.2.2.1 0).1⟩)
      (by rintro _ ⟨u, hu, rfl⟩; exact hqStar_min hu))
  rw [hinf_eq]
  let f : EuclideanSpace ℝ (Fin n) → ℝ := logExpLoss M c
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 (-(Mᵀ *ᵥ softmaxWeights M c z.ofLp))
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ WithLp.toLp 2 (mwuAvgQ q t)
  let Δ : ℕ → ℝ := fun t ↦ f (x t) - f (WithLp.toLp 2 qStar)
  let L : ℝ := c * matrixFrobNormSq M
  have hL_nn : 0 ≤ L := mul_nonneg hc.le (matrixFrobNormSq_nonneg M)
  have hΔ1 : Δ 1 ≤ L / 2 := by
    have hx0 : x 0 = 0 := by ext j; simp [x, mwuAvgQ_apply]
    have hx1 : x 1 = WithLp.toLp 2 (q 0) := by ext j; simp [x, mwuAvgQ_apply]
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x 0) (x 1)
    have hconv0 := logExpLoss_add_inner_le M hm hc (x 0) (WithLp.toLp 2 qStar)
    have hnorm0 : ‖x 1 - x 0‖ ^ 2 ≤ 1 := by
      rw [hx0, sub_zero, hx1]; exact norm_sq_le_one_of_mem_simplex (htr.2.2.1 0).1
    have hlin0 : ⟪g (x 0), x 1 - x 0⟫_ℝ ≤ ⟪g (x 0), WithLp.toLp 2 qStar - x 0⟫_ℝ := by
      rw [hx1, inner_sub_right, inner_sub_right]
      have h0eq : mwuAvgQ q 0 = 0 := by ext j; simp [mwuAvgQ_apply]
      have h1' : ⟪g (x 0), WithLp.toLp 2 (q 0)⟫_ℝ ≤ ⟪g (x 0), WithLp.toLp 2 qStar⟫_ℝ := by
        simpa [x, g, h0eq] using (hlmo 0).inner_le (Set.mem_image_of_mem _ hqStar_mem)
      linarith
    have hmul : L / 2 * ‖x 1 - x 0‖ ^ 2 ≤ L / 2 * 1 :=
      mul_le_mul_of_nonneg_left hnorm0 (by positivity)
    dsimp only [Δ, f] at hdesc hconv0 ⊢; linarith
  have hstep : ∀ t : ℕ, 1 ≤ t →
      ((t : ℝ) + 1) * Δ (t + 1) ≤ (t : ℝ) * Δ t + L / ((t : ℝ) + 1) := by
    intro t ht; set γ : ℝ := 1 / ((t : ℝ) + 1)
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hx_step : x (t + 1) = (1 - γ) • x t + γ • WithLp.toLp 2 (q t) := by
      ext j; simpa [x, γ] using congr_fun (hrec t) j
    have hsub : x (t + 1) - x t = γ • (WithLp.toLp 2 (q t) - x t) := by rw [hx_step]; module
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x t) (x (t + 1))
    rw [hsub, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hdesc
    have hlmo_t : ⟪g (x t), WithLp.toLp 2 (q t) - x t⟫_ℝ ≤
        ⟪g (x t), WithLp.toLp 2 qStar - x t⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]
      exact sub_le_sub_right (by
        simpa [x, g] using (hlmo t).inner_le (Set.mem_image_of_mem _ hqStar_mem)) _
    have hconv_t := logExpLoss_add_inner_le M hm hc (x t) (WithLp.toLp 2 qStar)
    have hnorm_t : ‖WithLp.toLp 2 (q t) - x t‖ ^ 2 ≤ 2 :=
      norm_sq_sub_le_two_of_mem_simplex (htr.2.2.1 t).1 (htraj.mwuAvgQ_mem_stdSimplex ht)
    have hΔ_step : Δ (t + 1) ≤ (1 - γ) * Δ t + L * γ ^ 2 := by
      have h1 : ⟪g (x t), WithLp.toLp 2 (q t) - x t⟫_ℝ ≤ -Δ t := by
        dsimp only [Δ, f] at hconv_t ⊢; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr ht1_pos).le
      have h3 : L / 2 * (γ ^ 2 * ‖WithLp.toLp 2 (q t) - x t‖ ^ 2) ≤ L / 2 * (γ ^ 2 * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_t (sq_nonneg γ)) (by positivity)
      dsimp only [Δ, f] at hdesc ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_left hΔ_step ht1_pos.le
    have hid1 : ((t : ℝ) + 1) * ((1 - γ) * Δ t + L * γ ^ 2) =
        (t : ℝ) * Δ t + L / ((t : ℝ) + 1) := by
      simp only [γ]; field_simp [ht1_pos.ne']; ring
    linarith
  have hsum_step : ∀ T : ℕ, 1 ≤ T →
      (T : ℝ) * Δ T ≤ L / 2 + L * ∑ k ∈ Finset.Ico 1 T, (1 / ((k : ℝ) + 1)) := by
    intro T hT; induction T, hT using Nat.le_induction with
    | base => simp [hΔ1]
    | succ T hT ih =>
      rw [Finset.sum_Ico_succ_top hT, mul_add, mul_one_div]; push_cast; linarith [hstep T hT]
  have hlog_step : ∀ k : ℕ, 1 ≤ k →
      (1 / ((k : ℝ) + 1)) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hle
    have heq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
      field_simp [hk1_pos.ne']; ring
    linarith
  have hsum_log : ∀ T : ℕ, 1 ≤ T → ∑ k ∈ Finset.Ico 1 T, (1 / ((k : ℝ) + 1)) ≤ Real.log T := by
    intro T hT; induction T, hT using Nat.le_induction with
    | base => simp
    | succ T hT ih => rw [Finset.sum_Ico_succ_top hT]; push_cast; linarith [hlog_step T hT]
  have hrate1 : ∀ T ≥ 1, Δ T ≤ ((1 / 2 + Real.log T) / T) * L := fun T hT ↦ by
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have h1 := hsum_step T hT
    have h2 := mul_le_mul_of_nonneg_left (hsum_log T hT) hL_nn
    rw [div_mul_eq_mul_div, le_div_iff₀ hT_pos]; linarith
  refine ⟨hrate1, fun T hT ↦ ?_⟩
  have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa only [Nat.cast_one, one_add_one_eq_two, Real.log_one, sub_zero, one_div] using
      hlog_step 1 le_rfl
  have h2T : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hcoeff : (1 / 2 + Real.log T) / T ≤ (2 * Real.log T) / T :=
    div_le_div_of_nonneg_right (by linarith) hT_pos.le
  exact (hrate1 T (by omega)).trans <| (mul_le_mul_of_nonneg_right hcoeff hL_nn).trans_eq <| by
    simp only [L]; ring

end LogExpSmoothnessAndRate

section PolytopeConvergence

variable {m n : ℕ}

/-- The image of the simplex under `M *ᵥ ·` equals the convex hull of the columns of `M`
(`paper.tex:680-681`). -/
theorem image_mulVec_stdSimplex_eq_convexHull (M : Matrix (Fin m) (Fin n) ℝ) :
    ((fun q ↦ M *ᵥ q) '' Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) =
      convexHull ℝ ((Finset.univ.image (fun j : Fin n ↦ fun i : Fin m ↦ M i j) :
        Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) := by
  let S : Set (Fin n → ℝ) := Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)
  let V : Finset (Fin m → ℝ) := Finset.univ.image (fun j : Fin n ↦ fun i : Fin m ↦ M i j)
  apply le_antisymm
  · rintro _ ⟨q, hq, rfl⟩
    have hm := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq
    have hcm_eq : Finset.univ.centerMass q (fun j : Fin n ↦ fun i : Fin m ↦ M i j) = M *ᵥ q := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hm.2]
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    dsimp only
    rw [← hcm_eq]
    exact Finset.centerMass_mem_convexHull Finset.univ
      (fun j _ ↦ hm.1 j) (by linarith [hm.2])
      fun j _ ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  · have hconv_S : Convex ℝ S := by
      rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ a b ha hb hab
      refine ⟨⟨a • q₁.weights + b • q₂.weights, fun j ↦
        add_nonneg (mul_nonneg ha (q₁.weights_nonneg j)) (mul_nonneg hb (q₂.weights_nonneg j)),
        by simp [Finsupp.sum_add_index', Finsupp.sum_smul_index', ← Finsupp.mul_sum,
          q₁.total, q₂.total, hab]⟩, rfl⟩
    have hconv_img : Convex ℝ ((fun q ↦ M *ᵥ q) '' S) :=
      hconv_S.linear_image (Matrix.mulVecLin M)
    refine convexHull_min (fun v hv ↦ ?_) hconv_img
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, _, rfl⟩
    refine ⟨Pi.single j 1, piSingle_mem_stdSimplex j, ?_⟩
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- For every matrix `M : Matrix (Fin m) (Fin n) ℝ`, the polytope `{M q : q ∈ Δ_n}` is
lexicographically stable (`paper.tex:680-681` and `thm:convex`). -/
theorem isLexStable_image_mulVec_stdSimplex (M : Matrix (Fin m) (Fin n) ℝ) :
    Multiobjective.IsLexStable ((fun q ↦ M *ᵥ q) ''
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) := by
  rw [image_mulVec_stdSimplex_eq_convexHull]
  exact isLexStable_convexHull_finset _

private lemma tendsto_log_nat_div :
    Filter.Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ)) Filter.atTop (nhds 0) := by
  refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop).congr fun T ↦ ?_
  simp

/-- For fixed `c > 0` and any `γ > 0`, there exists `T₀ ≥ 2` (depending only on `M`, `c`, `γ`)
such that EVERY MWU trajectory with learning rate `η t = c / (t + 1)` produces a `(c, γ)`-near
minimizer of `expLoss c` on `{M q : q ∈ Δ_n}` for all `T ≥ T₀`. -/
theorem mwu_isNearExpLossMin_eventually (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) (hn : 0 < n)
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∃ T₀ ≥ 2, ∀ {p : ℕ → Fin m → ℝ} {q : ℕ → Fin n → ℝ},
      IsMwuTrajectory M (fun t ↦ c / (t + 1 : ℝ)) p q →
      ∀ T ≥ T₀, IsNearExpLossMin
        ((fun u ↦ M *ᵥ u) '' Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights))
        c γ (M *ᵥ mwuAvgQ q T) := by
  have : NeZero m := ⟨hm.ne'⟩
  let S : Set (Fin n → ℝ) := Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)
  let X : Set (Fin m → ℝ) := (fun u ↦ M *ᵥ u) '' S
  have hS_comp : IsCompact S := isCompact_range <| continuous_pi fun j ↦
    (continuous_apply j).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous
  have hcont_mulVec : Continuous (fun u : Fin n → ℝ ↦ M *ᵥ u) :=
    (Matrix.mulVecLin M).continuous_of_finiteDimensional
  have hX_comp : IsCompact X := hS_comp.image hcont_mulVec
  have hX_ne : X.Nonempty := ⟨M *ᵥ Pi.single ⟨0, hn⟩ 1, ⟨_, piSingle_mem_stdSimplex ⟨0, hn⟩, rfl⟩⟩
  obtain ⟨xMin, hxMin_mem, hxMin_min⟩ := hX_comp.exists_isMinOn hX_ne
    (continuous_expLoss c).continuousOn
  have hxMin_inf : sInf (expLoss c '' X) = expLoss c xMin := le_antisymm
    (csInf_le ⟨expLoss c xMin, by rintro _ ⟨y, hy, rfl⟩; exact hxMin_min hy⟩
      (Set.mem_image_of_mem _ hxMin_mem))
    (le_csInf (hX_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxMin_min hy))
  have hlog_inf : sInf ((fun qv : Fin n → ℝ ↦ logExpLoss M c (WithLp.toLp 2 qv)) '' S) =
      (1 / c) * Real.log (expLoss c xMin) := by
    obtain ⟨qMin, hqMin_mem, hqMin_eq⟩ := hxMin_mem
    have hqMin_eq' : M *ᵥ qMin = xMin := hqMin_eq
    have hqMin_min : ∀ u ∈ S,
        logExpLoss M c (WithLp.toLp 2 qMin) ≤ logExpLoss M c (WithLp.toLp 2 u) := by
      intro u hu
      have hpos1 : 0 < expLoss c xMin := expLoss_pos c xMin
      have hpos2 : 0 < expLoss c (M *ᵥ u) := expLoss_pos c (M *ᵥ u)
      simp only [logExpLoss_eq_div_mul_log_expLoss, hqMin_eq']
      exact mul_le_mul_of_nonneg_left ((Real.log_le_log_iff hpos1 hpos2).mpr
        (hxMin_min ⟨u, hu, rfl⟩)) (by positivity)
    have hqMin_val :
        logExpLoss M c (WithLp.toLp 2 qMin) = (1 / c) * Real.log (expLoss c xMin) := by
      rw [logExpLoss_eq_div_mul_log_expLoss]
      exact congrArg (fun x ↦ (1 / c) * Real.log (expLoss c x)) hqMin_eq'
    rw [← hqMin_val]
    refine le_antisymm
      (csInf_le ⟨logExpLoss M c (WithLp.toLp 2 qMin),
          by rintro _ ⟨u, hu, rfl⟩; exact hqMin_min u hu⟩
        ⟨qMin, hqMin_mem, rfl⟩) ?_
    refine le_csInf (Set.image_nonempty.mpr ⟨_, piSingle_mem_stdSimplex ⟨0, hn⟩⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hqMin_min u hu
  let rate : ℕ → ℝ := fun T ↦ (2 * matrixFrobNormSq M * c ^ 2 * Real.log T) / T
  have hrate_tend : Filter.Tendsto rate Filter.atTop (nhds 0) := by
    have heq : rate = fun T : ℕ ↦ (2 * matrixFrobNormSq M * c ^ 2) * (Real.log (T : ℝ) / T) := by
      ext T; simp only [rate]; ring
    rw [heq]; simpa using tendsto_log_nat_div.const_mul (2 * matrixFrobNormSq M * c ^ 2)
  have hexp_tend : Filter.Tendsto
      (fun T : ℕ ↦ expLoss c xMin * (Real.exp (rate T) - 1)) Filter.atTop (nhds 0) := by
    have hc1 : Continuous (fun u : ℝ ↦ expLoss c xMin * (Real.exp u - 1)) :=
      continuous_const.mul (Real.continuous_exp.sub continuous_const)
    have h1 : Filter.Tendsto (fun u : ℝ ↦ expLoss c xMin * (Real.exp u - 1)) (nhds 0) (nhds 0) := by
      simpa using hc1.tendsto 0
    exact h1.comp hrate_tend
  have htol_pos : 0 < γ * expNegSetLInfNorm c X := by
    rw [expNegSetLInfNorm_of_isBounded c hX_comp.isBounded]
    exact mul_pos hγ (Real.exp_pos _)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hexp_tend) (γ * expNegSetLInfNorm c X) htol_pos
  refine ⟨max N 2, le_max_right N 2, fun {p q} htraj T hT ↦ ?_⟩
  have hT2 : 2 ≤ T := le_trans (le_max_right N 2) hT
  have hT1 : 1 ≤ T := by omega
  have hmem : M *ᵥ mwuAvgQ q T ∈ X := ⟨mwuAvgQ q T, htraj.mwuAvgQ_mem_stdSimplex hT1, rfl⟩
  have hlog_bd := (mwu_logExpLoss_rate M hc htraj).2 T hT2
  rw [hlog_inf] at hlog_bd
  have hmul_c : Real.log (expLoss c (M *ᵥ mwuAvgQ q T)) - Real.log (expLoss c xMin) ≤ rate T := by
    have heq : c * (logExpLoss M c (WithLp.toLp 2 (mwuAvgQ q T)) -
        (1 / c) * Real.log (expLoss c xMin)) =
        Real.log (expLoss c (M *ᵥ mwuAvgQ q T)) - Real.log (expLoss c xMin) := by
      rw [logExpLoss_eq_div_mul_log_expLoss]; field_simp [hc.ne']
    have hmul := mul_le_mul_of_nonneg_left hlog_bd hc.le
    rw [heq] at hmul
    exact hmul.trans_eq (by simp only [rate]; ring)
  have hexp_bd : expLoss c (M *ᵥ mwuAvgQ q T) ≤ expLoss c xMin * Real.exp (rate T) := by
    have hpos_mwu := expLoss_pos c (M *ᵥ mwuAvgQ q T)
    have hpos_min := expLoss_pos c xMin
    have hle := Real.exp_le_exp.mpr hmul_c
    rw [Real.exp_sub, Real.exp_log hpos_mwu, Real.exp_log hpos_min, div_le_iff₀ hpos_min,
      mul_comm] at hle
    exact hle
  have hdist := hN T (le_trans (le_max_left N 2) hT)
  rw [Real.dist_eq, sub_zero, abs_lt] at hdist
  rw [isNearExpLossMin_iff, hxMin_inf]
  exact ⟨hmem, by linarith⟩

/-- Lexicographic convergence of Algorithm 2 (`alg:mwu`) on `{M q : q ∈ Δ_n}` (`paper.tex:747`):
for any `0 < m`, `0 < n`, `xStar ∈ lexmaxSet ((M *ᵥ ·) '' Δ_n)`, and `δ > 0`, there exist `c > 0`
and `T₀ ≥ 2` such that for any MWU trajectory with learning rate `η t = c / (t + 1)` and any
`T ≥ T₀`, `lexDistort Set.univ xStar (M *ᵥ mwuAvgQ q T) < δ`. -/
theorem mwu_lexDistort_eventually_lt (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) (hn : 0 < n)
    {xStar : Fin m → ℝ}
    (hxStar : xStar ∈ Multiobjective.lexmaxSet ((fun q ↦ M *ᵥ q) ''
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℝ) (T₀ : ℕ), 0 < c ∧ 2 ≤ T₀ ∧
      ∀ {p : ℕ → Fin m → ℝ} {q : ℕ → Fin n → ℝ},
        IsMwuTrajectory M (fun t ↦ c / (t + 1 : ℝ)) p q →
        ∀ T ≥ T₀, Multiobjective.lexDistort Set.univ xStar (M *ᵥ mwuAvgQ q T) < δ := by
  let X : Set (Fin m → ℝ) := (fun q ↦ M *ᵥ q) ''
    Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)
  have hstable : Multiobjective.IsLexStable X := isLexStable_image_mulVec_stdSimplex M
  obtain ⟨ε, hε_pos, hε⟩ := (Multiobjective.isLexStable_iff X).mp hstable δ hδ
  let C : ℝ := Real.log (((m + 1 : ℕ) : ℝ) / (1 - (1 / 2 : ℝ)))
  have hC_pos : 0 < C := by
    refine Real.log_pos ?_
    rw [one_lt_div (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
    have h2m : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
    linarith
  let c : ℝ := max 1 (C / ε)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨T₀, hT₀, hnear⟩ :=
    mwu_isNearExpLossMin_eventually M hm hn hc_pos (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨c, T₀, hc_pos, hT₀, fun {p q} htraj T hT ↦ ?_⟩
  have hmin := hnear htraj T hT
  have hx_iter : M *ᵥ mwuAvgQ q T ∈ Multiobjective.iterativeLexMaxSet X ε := by
    rw [Multiobjective.mem_iterativeLexMaxSet_iff_forall_le hmin.mem]
    intro k z hz
    have hpt := sortedCoord_sub_log_le_of_mem_lexPrefixConstraintSet hc_pos (by norm_num)
      (by norm_num) hmin k hz
    have hnum_pos : 0 < ((m - k.val : ℕ) : ℝ) / (1 - (1 / 2 : ℝ)) :=
      div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt)) (by norm_num)
    have hnum_le : ((m - k.val : ℕ) : ℝ) / (1 - (1 / 2 : ℝ)) ≤
        ((m + 1 : ℕ) : ℝ) / (1 - (1 / 2 : ℝ)) :=
      div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_trans (Nat.sub_le m k.val) (Nat.le_succ m)) (by norm_num)
    have hlog_le : Real.log (((m - k.val : ℕ) : ℝ) / (1 - (1 / 2 : ℝ))) ≤ C :=
      Real.log_le_log hnum_pos hnum_le
    have hC_le : C ≤ c * ε := (div_le_iff₀ hε_pos).mp (le_max_right 1 (C / ε))
    have hCeps : (1 / c) * C ≤ ε := by
      rw [one_div, inv_mul_eq_div]; exact (div_le_iff₀ hc_pos).mpr (by linarith)
    have hbound : (1 / c) * Real.log (((m - k.val : ℕ) : ℝ) / (1 - (1 / 2 : ℝ))) ≤ ε :=
      le_trans (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hCeps
    linarith
  exact hε (M *ᵥ mwuAvgQ q T) hx_iter xStar hxStar

end PolytopeConvergence

end Papers.arxiv_2405_01387
