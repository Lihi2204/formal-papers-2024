module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, "When big data
   actually are low-rank, or entrywise approximation of certain function-generated matrices",
   arXiv:2407.03250, https://arxiv.org/abs/2407.03250, DOI: https://doi.org/10.1137/24M1687133.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.RandomFourierFeaturesExt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_03250.Defs
public import Papers.arxiv_2407_03250.EuclideanDistance
public import Papers.arxiv_2407_03250.InnerProduct
public import Papers.arxiv_2407_03250.Kernels
public import Papers.arxiv_2407_03250.MultivariateTaylor
public import Papers.arxiv_2407_03250.Tensors
import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Rank Bound Comparisons and Intended-Domain Non-Vacuity Witnesses

Formalizes Appendix C (`rank_ut_gt_analytical_*`, `one_add_exp_two_mul_lt_exp_sq`,
`rank_ut_tighter_gt_analytical_*`), the Section 2 Gaussian comparison remark
(`one_le_const_of_example_multi_dimensions`, `four_lt_gaussian_comparison_threshold`,
`rank_ut_gt_analytical_gaussian_*`), the combinatorial-to-exponential bridge
(`choose_epsRank_lt_exp_mul_max`), `isAnalyticGrowthOnInterval_exp_Icc`, and joint
intended-domain non-vacuity witnesses (`witness_*`) for `arXiv:2407.03250` under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2407_03250

open scoped ContDiff Matrix Matrix.Norms.L2Operator

/-! ### Combinatorial-to-Exponential Rank Bridge -/

/-- The combinatorial $\varepsilon$-rank bound $\binom{m + \rho_* - 1}{m}$ from
`example_multi_dimensions_eps_rank_bound` is strictly bounded above by
$e^m \max\{C / \varepsilon, (1 + e^2 M)^m\}$ whenever $m \ge 1$, $\varepsilon \in (0, 1)$,
$C \ge 1$, and $M > 0$. -/
theorem choose_epsRank_lt_exp_mul_max {m : ℕ} (hm : 1 ≤ m) {ε C M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 1 ≤ C) (hM : 0 < M) :
    let ρ_star : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * (m : ℝ) * M)⌉₊
    (Nat.choose (m + ρ_star - 1) m : ℝ) <
      Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * M) ^ m) := by
  intro ρ_star
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have he2mM_pos : 0 < Real.exp 1 ^ 2 * (m : ℝ) * M := by positivity
  have hρ1 : 1 ≤ ρ_star := Nat.ceil_pos.mpr (lt_of_lt_of_le he2mM_pos (le_max_right _ _))
  have hC_pos : 0 < C := by linarith
  obtain ⟨h1, _, _, h4⟩ := analytical_rank_bound_ineq hm hρ1
  rcases le_or_gt (Real.exp 1 ^ 2 * (m : ℝ) * M) (Real.log (C / ε)) with hc | hc
  · have hlog0 : 0 ≤ Real.log (C / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
    have hρ_lt : (ρ_star : ℝ) < Real.log (C / ε) + 1 := by
      dsimp only [ρ_star]; rw [max_eq_left hc]; exact Nat.ceil_lt_add_one hlog0
    have hexp_lt :
        Real.exp ((m : ℝ) + (ρ_star : ℝ) - 1) < Real.exp ((m : ℝ) + Real.log (C / ε)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hexp_eq : Real.exp ((m : ℝ) + Real.log (C / ε)) = Real.exp (m : ℝ) * (C / ε) := by
      rw [Real.exp_add, Real.exp_log (div_pos hC_pos hε0)]
    exact h4.trans (hexp_lt.trans_le
      (hexp_eq ▸ mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le))
  · have hρ_lt : (ρ_star : ℝ) < Real.exp 1 ^ 2 * (m : ℝ) * M + 1 := by
      dsimp only [ρ_star]; rw [max_eq_right hc.le]; exact Nat.ceil_lt_add_one he2mM_pos.le
    have hdiv : ((ρ_star : ℝ) - 1) / (m : ℝ) < Real.exp 1 ^ 2 * M :=
      (div_lt_iff₀ hm_pos).mpr (by linarith)
    have hρ_one : (1 : ℝ) ≤ ρ_star := by exact_mod_cast hρ1
    have hpow : (1 + ((ρ_star : ℝ) - 1) / (m : ℝ)) ^ m < (1 + Real.exp 1 ^ 2 * M) ^ m :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
    exact (h1.trans_lt (mul_lt_mul_of_pos_left hpow (Real.exp_pos _))).trans_le
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)

/-! ### Appendix C.1: Comparison of Theorem 2.1 (`theorem_ut`) and Eq. (1.1) -/

private lemma lower_bound_ut_rhs {m n : ℕ} (hn : 1 ≤ n) {ε C C_u C_v : ℝ} (hε0 : 0 < ε)
    (hCu : C ^ 2 * (m : ℝ) ^ m < C_u) (hCv : 0 < C_v) :
    32 * (C ^ 4 / ε ^ 2) * (m : ℝ) ^ (2 * m) <
      8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2 := by
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 < Real.log (2 * (n : ℝ) + 1) := lt_of_eq_of_lt (Real.log_exp 1).symm
    (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hbase_lt : (2 / ε) * (C ^ 2 * (m : ℝ) ^ m) < 1 + (2 / ε) * (C_u + C_v + 1) := by
    have := mul_lt_mul_of_pos_left (by linarith : C ^ 2 * (m : ℝ) ^ m < C_u + C_v + 1)
      (div_pos zero_lt_two hε0)
    linarith
  have hsq_lt : ((2 / ε) * (C ^ 2 * (m : ℝ) ^ m)) ^ 2 <
      (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2 := by gcongr
  have hsq_eq : ((2 / ε) * (C ^ 2 * (m : ℝ) ^ m)) ^ 2 =
      4 * (C ^ 4 / ε ^ 2) * (m : ℝ) ^ (2 * m) := by
    rw [mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2]; ring
  have hmul_log : 8 * (1 : ℝ) * (4 * (C ^ 4 / ε ^ 2) * (m : ℝ) ^ (2 * m)) <
      8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2 :=
    mul_lt_mul' (by linarith) (hsq_eq ▸ hsq_lt) (by positivity) (by linarith)
  linarith

private lemma rank_ut_gt_analytical_core {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {ε C C_u C_v M K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 1 ≤ C) (hM0 : 0 < M)
    (hCu : C ^ 2 * (m : ℝ) ^ m < C_u) (hCv : 0 < C_v) (hKm : K ^ m ≤ C ^ 4)
    (hM_mul : Real.exp 1 * (1 + Real.exp 1 ^ 2 * M) < K * (m : ℝ) ^ 2) :
    (Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * M) ^ m) <
      8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2) ∧
    (Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * M) ^ m) <
      1 + 8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2) ∧
    (let ρ_star : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * (m : ℝ) * M)⌉₊
    Nat.choose (m + ρ_star - 1) m <
      ⌈8 * Real.log ((n : ℝ) + (n : ℝ) + 1) * (1 + 2 * (C_u + C_v + 1) / ε) ^ 2⌉₊) := by
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have he_lt_sq : Real.exp 1 < (m : ℝ) ^ 2 := by nlinarith [Real.exp_one_lt_d9]
  have hexp_m_lt : Real.exp (m : ℝ) < (m : ℝ) ^ (2 * m) := by
    calc Real.exp (m : ℝ) = Real.exp ((m : ℝ) * 1) := by rw [mul_one]
      _ = Real.exp 1 ^ m := Real.exp_nat_mul 1 m
      _ < ((m : ℝ) ^ 2) ^ m := pow_lt_pow_left₀ he_lt_sq (Real.exp_pos 1).le (by omega)
      _ = (m : ℝ) ^ (2 * m) := (pow_mul (m : ℝ) 2 m).symm
  have hε2_lt : ε ^ 2 < 1 := sq_lt_one_iff₀ hε0.le |>.mpr hε1
  have hbranch1 : Real.exp (m : ℝ) * (C / ε) < 32 * (C ^ 4 / ε ^ 2) * (m : ℝ) ^ (2 * m) := by
    have hC4 : C ≤ C ^ 4 := by
      calc C = C ^ 1 := (pow_one C).symm
        _ ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
    have h1 : C / ε ≤ C ^ 4 / ε ^ 2 :=
      div_le_div₀ (by positivity) hC4 (sq_pos_of_pos hε0) (by nlinarith)
    have hpos : 0 < C ^ 4 / ε ^ 2 := by positivity
    have hce_lt : C / ε < 32 * (C ^ 4 / ε ^ 2) := by linarith
    calc Real.exp (m : ℝ) * (C / ε) < (m : ℝ) ^ (2 * m) * (C / ε) :=
          mul_lt_mul_of_pos_right hexp_m_lt (div_pos (by linarith) hε0)
      _ < (m : ℝ) ^ (2 * m) * (32 * (C ^ 4 / ε ^ 2)) :=
          mul_lt_mul_of_pos_left hce_lt (by positivity)
      _ = 32 * (C ^ 4 / ε ^ 2) * (m : ℝ) ^ (2 * m) := by ring
  have hbranch2 : Real.exp (m : ℝ) * (1 + Real.exp 1 ^ 2 * M) ^ m <
      32 * (C ^ 4 / ε ^ 2) * (m : ℝ) ^ (2 * m) := by
    have hpow := pow_lt_pow_left₀ hM_mul
      (by positivity : 0 ≤ Real.exp 1 * (1 + Real.exp 1 ^ 2 * M)) (by omega : m ≠ 0)
    have hpow_eq : (Real.exp 1 * (1 + Real.exp 1 ^ 2 * M)) ^ m =
        Real.exp (m : ℝ) * (1 + Real.exp 1 ^ 2 * M) ^ m := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one]
    have hKm_le : (K * (m : ℝ) ^ 2) ^ m ≤ C ^ 4 * (m : ℝ) ^ (2 * m) := by
      rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_right hKm (by positivity)
    have hlt_C4 : Real.exp (m : ℝ) * (1 + Real.exp 1 ^ 2 * M) ^ m <
        C ^ 4 * (m : ℝ) ^ (2 * m) := by linarith
    have hε2_gt : 1 < 32 / ε ^ 2 := (one_lt_div (sq_pos_of_pos hε0)).mpr (by linarith)
    exact (hlt_C4.trans (lt_mul_of_one_lt_left (by positivity) hε2_gt)).trans_eq (by ring)
  have hmax_lt : Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * M) ^ m) <
      32 * (C ^ 4 / ε ^ 2) * (m : ℝ) ^ (2 * m) := by
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]; exact max_lt hbranch1 hbranch2
  have hmain := hmax_lt.trans (lower_bound_ut_rhs hn hε0 hCu hCv)
  refine ⟨hmain, by linarith, ?_⟩
  intro ρ_star
  have hchoose := choose_epsRank_lt_exp_mul_max (m := m) (by omega) hε0 hε1 hC hM0
  have heq : 8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2 =
      8 * Real.log ((n : ℝ) + (n : ℝ) + 1) * (1 + 2 * (C_u + C_v + 1) / ε) ^ 2 := by ring_nf
  exact Nat.cast_lt.mp (((hchoose.trans hmain).trans_eq heq).trans_le (Nat.le_ceil _))

/-- When $m \ge 2$ and $M < (m^2 - e) / e^3$, the Udell–Townsend rank bound
from `theorem_ut` is strictly looser than both the exponential surrogate and the combinatorial
rank bound for every $n \ge 1$. -/
theorem rank_ut_gt_analytical_alg {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {ε C C_u C_v M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 1 ≤ C) (hM0 : 0 < M)
    (hCu : C ^ 2 * (m : ℝ) ^ m < C_u) (hCv : 0 < C_v)
    (hM_lt : M < ((m : ℝ) ^ 2 - Real.exp 1) / Real.exp 1 ^ 3) :
    (Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * M) ^ m) <
      8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2) ∧
    (Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * M) ^ m) <
      1 + 8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2) ∧
    (let ρ_star : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * (m : ℝ) * M)⌉₊
    Nat.choose (m + ρ_star - 1) m <
      ⌈8 * Real.log ((n : ℝ) + (n : ℝ) + 1) * (1 + 2 * (C_u + C_v + 1) / ε) ^ 2⌉₊) := by
  have h3 := (lt_div_iff₀ (pow_pos (Real.exp_pos 1) 3)).mp hM_lt
  have hM_mul : Real.exp 1 * (1 + Real.exp 1 ^ 2 * M) < 1 * (m : ℝ) ^ 2 := by
    linarith [show Real.exp 1 * (1 + Real.exp 1 ^ 2 * M) =
      Real.exp 1 + M * Real.exp 1 ^ 3 by ring]
  exact rank_ut_gt_analytical_core hm hn hε0 hε1 hC hM0 hCu hCv
    (by rw [one_pow]; exact one_le_pow₀ hC) hM_mul

/-- Specialization of `rank_ut_gt_analytical_alg` to the explicit Udell–Townsend constants
`utConstU m C M` and `utConstV m` from `lemma_ut` and `theorem_ut`. -/
theorem rank_ut_gt_analytical_utConsts {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {ε C M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 1 ≤ C) (hM0 : 0 < M)
    (hM_lt : M < ((m : ℝ) ^ 2 - Real.exp 1) / Real.exp 1 ^ 3) :
    let C_u : ℝ := utConstU m C M
    let C_v : ℝ := utConstV m
    (Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * M) ^ m) <
      8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2) ∧
    (Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * M) ^ m) <
      1 + 8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2) ∧
    (let ρ_star : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * (m : ℝ) * M)⌉₊
    Nat.choose (m + ρ_star - 1) m <
      ⌈8 * Real.log ((n : ℝ) + (n : ℝ) + 1) * (1 + 2 * (C_u + C_v + 1) / ε) ^ 2⌉₊) := by
  have hm_pow_pos : 0 < (m : ℝ) ^ m := pow_pos (by exact_mod_cast (by omega : 0 < m)) m
  exact rank_ut_gt_analytical_alg hm hn hε0 hε1 hC hM0 (mul_pow_lt_utConstU m C M)
    (hm_pow_pos.trans (pow_lt_utConstV m)) hM_lt

/-! ### Comparison of `theorem_ut_tighter` and Analytical Rank Bounds -/

/-- For every $M \ge 1.597$, one has $1 + e^2 M < e^{M^2}$. -/
theorem one_add_exp_two_mul_lt_exp_sq {M : ℝ} (hM : 1.597 ≤ M) :
    1 + Real.exp 1 ^ 2 * M < Real.exp (M ^ 2) := by
  have hat0 : 1 + Real.exp 1 ^ 2 * (1.597 : ℝ) < Real.exp ((1.597 : ℝ) ^ 2) := by
    have hsum : ∑ i ∈ Finset.range 12, ((1.597 : ℝ) ^ 2) ^ i / (i.factorial : ℝ) ≤
        Real.exp ((1.597 : ℝ) ^ 2) := Real.sum_le_exp_of_nonneg (by positivity) 12
    have hsum_gt : (12.81 : ℝ) <
        ∑ i ∈ Finset.range 12, ((1.597 : ℝ) ^ 2) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    have he2 : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    linarith
  rcases eq_or_lt_of_le hM with rfl | hlt
  · exact hat0
  · let g : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2) - (1 + Real.exp 1 ^ 2 * t)
    let g' : ℝ → ℝ := fun t ↦ 2 * t * Real.exp (t ^ 2) - Real.exp 1 ^ 2
    have hcont : ContinuousOn g (Set.Icc 1.597 M) :=
      ((Real.continuous_exp.comp (continuous_pow 2)).sub
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo 1.597 M, HasDerivAt g (g' t) t := fun t _ ↦ by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 2)) (2 * t * Real.exp (t ^ 2)) t := by
        rw [mul_comm (2 * t)]; exact hsq.exp
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp 1 ^ 2 * x) (Real.exp 1 ^ 2) t := by
        have h := ((hasDerivAt_id' t).const_mul (Real.exp 1 ^ 2)).const_add 1
        rwa [mul_one] at h
      exact hexp.sub hlin
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hderiv
    have hc_gt : (1.597 : ℝ) < c := hc.1
    have hexp_c : (6.8 : ℝ) < Real.exp (c ^ 2) := by
      have hsum3 := Real.sum_le_exp_of_nonneg (sq_nonneg c) 3
      have h3_eq : ∑ i ∈ Finset.range 3, (c ^ 2) ^ i / (i.factorial : ℝ) =
          1 + c ^ 2 + c ^ 4 / 2 := by simp [Finset.sum_range_succ]; ring
      have hc2 : (2.55 : ℝ) < c ^ 2 := by nlinarith
      nlinarith
    have he2 : Real.exp 1 ^ 2 < 8 := by have := Real.exp_one_lt_d9; nlinarith [Real.exp_pos 1]
    have hg'_pos : 0 < g' c := by dsimp only [g']; nlinarith
    have hdiff_pos : 0 < g M - g 1.597 :=
      (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp (hslope ▸ hg'_pos)
    have hg0_pos : 0 < g 1.597 := sub_pos.mpr hat0
    exact sub_pos.mp (by linarith)

/-- Exponential surrogate comparison: when $M > 1.597$, the improved `theorem_ut_tighter` bound
strictly exceeds $e^m \max\{C / \varepsilon, (1 + e^2 M)^m\}$ for every $n \ge 1$ and
$m \in \mathbb{N}$. -/
theorem rank_ut_tighter_gt_analytical_alg {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {ε C M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 1 ≤ C) (hM : 1.597 < M) :
    Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * M) ^ m) <
      9 * C ^ 2 / ε ^ 2 * Real.log (3 * (n : ℝ) ^ 2) * Real.exp ((m : ℝ) * (1 + M ^ 2)) := by
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 < Real.log (3 * (n : ℝ) ^ 2) := lt_of_eq_of_lt (Real.log_exp 1).symm
    (Real.log_lt_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9]))
  have hexp_eq : Real.exp (m : ℝ) * Real.exp ((m : ℝ) * M ^ 2) =
      Real.exp ((m : ℝ) * (1 + M ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
  have hC2e2_ge : 1 ≤ C ^ 2 / ε ^ 2 :=
    (one_le_div (sq_pos_of_pos hε0)).mpr (by nlinarith : ε ^ 2 ≤ C ^ 2)
  have hcoeff_gt : C / ε < 9 * C ^ 2 / ε ^ 2 * Real.log (3 * (n : ℝ) ^ 2) := by
    have h1 : C / ε ≤ C ^ 2 / ε ^ 2 :=
      div_le_div₀ (by positivity) (by nlinarith) (sq_pos_of_pos hε0) (by nlinarith)
    have h9 : C ^ 2 / ε ^ 2 < 9 * (C ^ 2 / ε ^ 2) * Real.log (3 * (n : ℝ) ^ 2) := by nlinarith
    linarith [show 9 * (C ^ 2 / ε ^ 2) * Real.log (3 * (n : ℝ) ^ 2) =
      9 * C ^ 2 / ε ^ 2 * Real.log (3 * (n : ℝ) ^ 2) by ring]
  have hbranch1 : Real.exp (m : ℝ) * (C / ε) <
      9 * C ^ 2 / ε ^ 2 * Real.log (3 * (n : ℝ) ^ 2) * Real.exp ((m : ℝ) * (1 + M ^ 2)) := by
    have hexp_m_le : Real.exp (m : ℝ) ≤ Real.exp ((m : ℝ) * (1 + M ^ 2)) :=
      hexp_eq ▸ le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by positivity))
    calc Real.exp (m : ℝ) * (C / ε)
          < Real.exp (m : ℝ) * (9 * C ^ 2 / ε ^ 2 * Real.log (3 * (n : ℝ) ^ 2)) :=
            mul_lt_mul_of_pos_left hcoeff_gt (Real.exp_pos _)
      _ ≤ Real.exp ((m : ℝ) * (1 + M ^ 2)) *
            (9 * C ^ 2 / ε ^ 2 * Real.log (3 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hexp_m_le (by positivity)
      _ = 9 * C ^ 2 / ε ^ 2 * Real.log (3 * (n : ℝ) ^ 2) *
            Real.exp ((m : ℝ) * (1 + M ^ 2)) := mul_comm _ _
  have hbranch2 : Real.exp (m : ℝ) * (1 + Real.exp 1 ^ 2 * M) ^ m <
      9 * C ^ 2 / ε ^ 2 * Real.log (3 * (n : ℝ) ^ 2) * Real.exp ((m : ℝ) * (1 + M ^ 2)) := by
    have hpow_le : (1 + Real.exp 1 ^ 2 * M) ^ m ≤ Real.exp ((m : ℝ) * M ^ 2) :=
      (pow_le_pow_left₀ (by positivity) (one_add_exp_two_mul_lt_exp_sq hM.le).le m).trans_eq
        (Real.exp_nat_mul (M ^ 2) m).symm
    have hle_exp : Real.exp (m : ℝ) * (1 + Real.exp 1 ^ 2 * M) ^ m ≤
        Real.exp ((m : ℝ) * (1 + M ^ 2)) :=
      hexp_eq ▸ mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    have h9_gt : 1 < 9 * C ^ 2 / ε ^ 2 * Real.log (3 * (n : ℝ) ^ 2) := by
      have : 1 < C / ε := (one_lt_div hε0).mpr (by linarith)
      linarith
    exact hle_exp.trans_lt (lt_mul_of_one_lt_left (Real.exp_pos _) h9_gt)
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]; exact max_lt hbranch1 hbranch2

/-- Combinatorial rank comparison: for $m \ge 1$, $n \ge 1$, $\varepsilon \in (0, 1)$, $C \ge 1$,
and $M > 1.597$, the combinatorial rank bound from `example_multi_dimensions_eps_rank_bound` is
strictly smaller than the improved `theorem_ut_tighter` rank bound for $n_1 = n_2 = n$. -/
theorem rank_ut_tighter_gt_analytical_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ε C M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 1 ≤ C) (hM : 1.597 < M) :
    let ρ_star : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * (m : ℝ) * M)⌉₊
    Nat.choose (m + ρ_star - 1) m <
      ⌈9 * Real.log (3 * (n : ℝ) * (n : ℝ)) * (C ^ 2 / ε ^ 2) *
        Real.exp ((m : ℝ) * (1 + M ^ 2))⌉₊ := by
  intro ρ_star
  have hchoose := choose_epsRank_lt_exp_mul_max hm hε0 hε1 hC (by linarith)
  have halg := rank_ut_tighter_gt_analytical_alg hn m hε0 hε1 hC hM
  have heq : 9 * C ^ 2 / ε ^ 2 * Real.log (3 * (n : ℝ) ^ 2) * Real.exp ((m : ℝ) * (1 + M ^ 2)) =
      9 * Real.log (3 * (n : ℝ) * (n : ℝ)) * (C ^ 2 / ε ^ 2) *
        Real.exp ((m : ℝ) * (1 + M ^ 2)) := by ring_nf
  exact Nat.cast_lt.mp (((hchoose.trans halg).trans_eq heq).trans_le (Nat.le_ceil _))

/-! ### Gaussian Kernel Comparison ($C = m 4^m$, $M = 4$) and $C \ge 1$ -/

/-- Every non-identically-zero bounded function on $\mathbb{B}_m^2$ satisfying the zero-order
bound $|f(x, y)| \le C M^0 \|f\|_{L^\infty(\mathbb{B}_m^2)}$ automatically satisfies $1 \le C$. -/
theorem one_le_const_of_example_multi_dimensions {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hne : ∃ x ∈ unitEuclideanBall m, ∃ y ∈ unitEuclideanBall m, f x y ≠ 0)
    {C M : ℝ}
    (h0 : ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m,
      |f x y| ≤ C * M ^ 0 * linfNormOnBallM f) :
    1 ≤ C := by
  have hL_pos : 0 < linfNormOnBallM f := linfNormOnBallM_pos_of_ne_zero hbdd hne
  have hne_set : (unitEuclideanBall m ×ˢ unitEuclideanBall m).Nonempty :=
    ⟨(0, 0), Set.mk_mem_prod (zero_mem_unitEuclideanBall m) (zero_mem_unitEuclideanBall m)⟩
  have hle : linfNormOnBallM f ≤ C * linfNormOnBallM f := by
    conv_lhs => rw [linfNormOnBallM_def]
    refine supAbsOn_le hne_set fun p hp ↦ ?_
    simpa [Function.uncurry, pow_zero, mul_one] using h0 p.1 hp.1 p.2 hp.2
  nlinarith

/-- For every dimension $m \ge 2$, the Gaussian-kernel growth constant $M = 4$ satisfies
$4 < (64 m^2 - e) / e^3$. -/
theorem four_lt_gaussian_comparison_threshold {m : ℕ} (hm : 2 ≤ m) :
    (4 : ℝ) < (64 * (m : ℝ) ^ 2 - Real.exp 1) / Real.exp 1 ^ 3 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := by nlinarith
  have he3 : Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by nlinarith
  rw [lt_div_iff₀ (pow_pos he_pos 3)]; nlinarith

/-- For the Gaussian-kernel constant $C = m 4^m$ with $m \ge 2$, the `theorem_ut` bound is
strictly looser than both the exponential surrogate and the combinatorial rank bound for all
$n \ge 1$ whenever $0 < M < (64 m^2 - e) / e^3$. -/
theorem rank_ut_gt_analytical_gaussian_params {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {ε C C_u C_v M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC_eq : C = (m : ℝ) * (4 : ℝ) ^ m)
    (hCu : C ^ 2 * (m : ℝ) ^ m < C_u) (hCv : 0 < C_v)
    (hM0 : 0 < M) (hM_lt : M < (64 * (m : ℝ) ^ 2 - Real.exp 1) / Real.exp 1 ^ 3) :
    (Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * M) ^ m) <
      8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2) ∧
    (let ρ_star : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * (m : ℝ) * M)⌉₊
    Nat.choose (m + ρ_star - 1) m <
      ⌈8 * Real.log ((n : ℝ) + (n : ℝ) + 1) * (1 + 2 * (C_u + C_v + 1) / ε) ^ 2⌉₊) := by
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hC : 1 ≤ C := by rw [hC_eq]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := m)]
  have h64 : (64 : ℝ) ^ m ≤ C ^ 4 := by
    rw [hC_eq, mul_pow]
    have h4pow : (64 : ℝ) ^ m ≤ ((4 : ℝ) ^ m) ^ 4 := by
      rw [← pow_mul, mul_comm m 4, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (64 : ℝ) ≤ 4 ^ 4) m
    exact h4pow.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
  have h3 := (lt_div_iff₀ (pow_pos (Real.exp_pos 1) 3)).mp hM_lt
  have hM_mul : Real.exp 1 * (1 + Real.exp 1 ^ 2 * M) < 64 * (m : ℝ) ^ 2 := by
    linarith [show Real.exp 1 * (1 + Real.exp 1 ^ 2 * M) =
      Real.exp 1 + M * Real.exp 1 ^ 3 by ring]
  have res := rank_ut_gt_analytical_core hm hn hε0 hε1 hC hM0 hCu hCv h64 hM_mul
  exact ⟨res.1, res.2.2⟩

/-- Specialization of `rank_ut_gt_analytical_gaussian_params` to the Gaussian kernel parameter
$M = 4$ for all $m \ge 2$ and $n \ge 1$. -/
theorem rank_ut_gt_analytical_gaussian_M_four {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {ε C C_u C_v : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC_eq : C = (m : ℝ) * (4 : ℝ) ^ m)
    (hCu : C ^ 2 * (m : ℝ) ^ m < C_u) (hCv : 0 < C_v) :
    (Real.exp (m : ℝ) * max (C / ε) ((1 + Real.exp 1 ^ 2 * 4) ^ m) <
      8 * Real.log (2 * (n : ℝ) + 1) * (1 + (2 / ε) * (C_u + C_v + 1)) ^ 2) ∧
    (let ρ_star : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * (m : ℝ) * 4)⌉₊
    Nat.choose (m + ρ_star - 1) m <
      ⌈8 * Real.log ((n : ℝ) + (n : ℝ) + 1) * (1 + 2 * (C_u + C_v + 1) / ε) ^ 2⌉₊) :=
  rank_ut_gt_analytical_gaussian_params hm hn hε0 hε1 hC_eq hCu hCv (by norm_num)
    (four_lt_gaussian_comparison_threshold hm)

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma iteratedDeriv_exp (s : ℕ) (x : ℝ) :
    iteratedDeriv s Real.exp x = Real.exp x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv s Real.exp = Real.exp from funext ih,
      Real.deriv_exp]

private lemma iteratedDerivWithin_singleton_zero_succ (s : ℕ) (g : ℝ → ℝ) :
    iteratedDerivWithin (s + 1) g {0} 0 = 0 := by
  rw [iteratedDerivWithin_succ, derivWithin]
  have hnot : ¬ UniqueDiffWithinAt ℝ ({0} : Set ℝ) 0 := by
    intro h
    have htc : tangentConeAt ℝ ({0} : Set ℝ) 0 = ({0} : Set ℝ) := by
      simpa using Submodule.tangentConeAt_eq (⊥ : Submodule ℝ ℝ) isClosed_singleton
        (Set.mem_singleton 0)
    have hdense := ((uniqueDiffWithinAt_iff ℝ ({0} : Set ℝ) 0).mp h).1
    rw [htc, Submodule.span_eq_bot.mpr (fun _ hz ↦ hz), Submodule.bot_coe] at hdense
    have huniv : ({0} : Set ℝ) = Set.univ := by
      simpa [closure_singleton] using dense_iff_closure_eq.mp hdense
    have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := by rw [huniv]; trivial
    simp at h1
  rw [fderivWithin_zero_of_not_uniqueDiffWithinAt hnot]; simp

/-- The exponential function satisfies `IsAnalyticGrowthOnInterval` on $[-R, R]$ for any $R \ge 0$
with constants $C = \exp(R)$ and $M = 1$. -/
theorem isAnalyticGrowthOnInterval_exp_Icc {R : ℝ} (hR : 0 ≤ R) :
    IsAnalyticGrowthOnInterval (Set.Icc (-R) R) Real.exp (Real.exp R) 1 := by
  rw [isAnalyticGrowthOnInterval_iff, isSmoothOnInterval_iff]
  refine ⟨⟨convex_Icc (-R) R, Real.contDiff_exp.contDiffOn⟩, (Real.exp_pos R).le, zero_lt_one, ?_⟩
  intro s x hx; rw [one_pow, mul_one]
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hx0 : x = 0 := by linarith [hx.1, hx.2]
    subst hx0; rw [neg_zero, Set.Icc_self]
    rcases s with _ | s
    · simp [iteratedDerivWithin_zero]
    · rw [iteratedDerivWithin_singleton_zero_succ, abs_zero]; exact (Real.exp_pos 0).le
  · have huniq : UniqueDiffOn ℝ (Set.Icc (-R) R) := uniqueDiffOn_Icc (by linarith)
    have hcont : ContDiffAt ℝ s Real.exp x := (Real.contDiff_exp.of_le le_top).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq hcont hx, iteratedDeriv_exp,
      abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2

private lemma iteratedFDerivAlong_exp_inner {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ∀ (vs : List (EuclideanSpace ℝ (Fin m))) (y : EuclideanSpace ℝ (Fin m)),
      TauCeti.iteratedFDerivAlong ℝ vs (fun z ↦ Real.exp (@inner ℝ _ _ x z)) y =
        (vs.map (fun w ↦ @inner ℝ _ _ x w)).prod * Real.exp (@inner ℝ _ _ x y)
  | [], y => by simp [TauCeti.iteratedFDerivAlong_nil]
  | v :: vs, y => by
    have hfun : TauCeti.iteratedFDerivAlong ℝ vs (fun z ↦ Real.exp (@inner ℝ _ _ x z)) =
        fun z ↦ (vs.map (fun w ↦ @inner ℝ _ _ x w)).prod * Real.exp (@inner ℝ _ _ x z) :=
      funext (iteratedFDerivAlong_exp_inner x vs)
    rw [TauCeti.iteratedFDerivAlong_cons_apply, hfun]
    let c : ℝ := (vs.map (fun w ↦ @inner ℝ _ _ x w)).prod
    have hmul : HasFDerivAt (fun z ↦ c * Real.exp (@inner ℝ _ _ x z))
        (c • (Real.exp (@inner ℝ _ _ x y) • innerSL ℝ x)) y :=
      (innerSL ℝ x).hasFDerivAt.exp.const_smul c
    rw [hmul.fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, List.map_cons, List.prod_cons, c]
    ring

private lemma abs_list_prod_le_one : ∀ (l : List ℝ), (∀ a ∈ l, |a| ≤ 1) → |l.prod| ≤ 1
  | [], _ => by simp
  | a :: l, hl => by
    rw [List.prod_cons, abs_mul]
    exact (mul_le_mul (hl a (by simp)) (abs_list_prod_le_one l fun z hz ↦ hl z (by simp [hz]))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma exp_inner_le_exp_one {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitEuclideanBall m) (hy : y ∈ unitEuclideanBall m) :
    Real.exp (@inner ℝ _ _ x y) ≤ Real.exp 1 := by
  have hx_lt : ‖x‖ < 1 := (mem_unitEuclideanBall_iff x).mp hx
  have hy_lt : ‖y‖ < 1 := (mem_unitEuclideanBall_iff y).mp hy
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm x y).trans
    ((mul_le_mul hx_lt.le hy_lt.le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))))

private lemma abs_multiPartialDeriv_exp_inner_le {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitEuclideanBall m) (hy : y ∈ unitEuclideanBall m) (γ : MultiIndex m) :
    |multiPartialDeriv γ (fun z ↦ Real.exp (@inner ℝ _ _ x z)) y| ≤ Real.exp 1 := by
  have hcont_k : ContDiff ℝ γ.degree (fun z : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (@inner ℝ _ _ x z)) := (innerSL ℝ x).contDiff.exp
  let v : Fin γ.degree → EuclideanSpace ℝ (Fin m) := fun i ↦ EuclideanSpace.single
    ((ContDiffCompactMap.wordOfMultiIndex γ).get
      (i.cast (ContDiffCompactMap.length_wordOfMultiIndex γ).symm)) (1 : ℝ)
  rw [multiPartialDeriv_def,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hcont_k v y,
    iteratedFDerivAlong_exp_inner, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hx_lt : ‖x‖ < 1 := (mem_unitEuclideanBall_iff x).mp hx
  have hprod_le : |((List.ofFn v).map (fun w ↦ @inner ℝ _ _ x w)).prod| ≤ 1 := by
    refine abs_list_prod_le_one _ fun z hz ↦ ?_
    rw [List.mem_map] at hz; obtain ⟨w, hw, rfl⟩ := hz
    rw [List.mem_ofFn] at hw; obtain ⟨i, rfl⟩ := hw
    have hsingle : ‖v i‖ = 1 := by simp [v, PiLp.norm_single]
    exact (abs_real_inner_le_norm x (v i)).trans
      ((mul_le_mul hx_lt.le hsingle.le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  exact (mul_le_mul hprod_le (exp_inner_le_exp_one hx hy) (Real.exp_pos _).le zero_le_one
    ).trans_eq (one_mul _)

private noncomputable def expInnerFun (m : ℕ) :
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
  fun u v ↦ Real.exp (@inner ℝ _ _ u v)

private noncomputable def witnessPair : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 0 (1 / 2 : ℝ), EuclideanSpace.single 1 (1 / 2 : ℝ)]

private lemma expInner_witness_props :
    (∃ B : ℝ, ∀ u ∈ unitEuclideanBall 2, ∀ v ∈ unitEuclideanBall 2, |expInnerFun 2 u v| ≤ B) ∧
    (∀ u ∈ unitEuclideanBall 2, ContDiffOn ℝ (⊤ : ℕ∞) (expInnerFun 2 u) (unitEuclideanBall 2)) ∧
    1 ≤ Real.exp 1 ∧
    (∀ u ∈ unitEuclideanBall 2, ∀ γ : MultiIndex 2, ∀ v ∈ unitEuclideanBall 2,
      |multiPartialDeriv γ (expInnerFun 2 u) v| ≤
        Real.exp 1 * (1 : ℝ) ^ γ.degree * linfNormOnBallM (expInnerFun 2)) ∧
    (∀ i, witnessPair i ∈ unitEuclideanBall 2) ∧
    (∀ i, ‖witnessPair i‖ ≤ (1 : ℝ)) ∧
    witnessPair 0 ≠ 0 ∧ witnessPair 1 ≠ 0 ∧ witnessPair 0 ≠ witnessPair 1 ∧
    @inner ℝ _ _ (witnessPair 0) (witnessPair 0) = (1 / 4 : ℝ) ∧
    @inner ℝ _ _ (witnessPair 0) (witnessPair 1) = (0 : ℝ) ∧
    @inner ℝ _ _ (witnessPair 1) (witnessPair 1) = (1 / 4 : ℝ) ∧
    funcGenMatrix (expInnerFun 2) witnessPair witnessPair 0 0 ≠
      funcGenMatrix (expInnerFun 2) witnessPair witnessPair 0 1 := by
  have hbdd : ∃ B : ℝ, ∀ u ∈ unitEuclideanBall 2, ∀ v ∈ unitEuclideanBall 2,
      |expInnerFun 2 u v| ≤ B := ⟨Real.exp 1, fun u hu v hv ↦ by
    dsimp only [expInnerFun]; rw [abs_of_pos (Real.exp_pos _)]; exact exp_inner_le_exp_one hu hv⟩
  have hsmooth : ∀ u ∈ unitEuclideanBall 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (expInnerFun 2 u) (unitEuclideanBall 2) := fun u _ ↦
    (innerSL ℝ u).contDiff.exp.contDiffOn
  have h1_le : 1 ≤ linfNormOnBallM (expInnerFun 2) := by
    simpa [expInnerFun] using
      abs_le_linfNormOnBallM hbdd (zero_mem_unitEuclideanBall 2) (zero_mem_unitEuclideanBall 2)
  have hderiv : ∀ u ∈ unitEuclideanBall 2, ∀ γ : MultiIndex 2, ∀ v ∈ unitEuclideanBall 2,
      |multiPartialDeriv γ (expInnerFun 2 u) v| ≤
        Real.exp 1 * (1 : ℝ) ^ γ.degree * linfNormOnBallM (expInnerFun 2) := fun u hu γ v hv ↦ by
    rw [one_pow, mul_one]
    exact (abs_multiPartialDeriv_exp_inner_le hu hv γ).trans
      (le_mul_of_one_le_right (Real.exp_pos 1).le h1_le)
  have hn0 : ‖witnessPair 0‖ = (1 / 2 : ℝ) := by simp [witnessPair, PiLp.norm_single]
  have hn1 : ‖witnessPair 1‖ = (1 / 2 : ℝ) := by simp [witnessPair, PiLp.norm_single]
  have hball : ∀ i : Fin 2, witnessPair i ∈ unitEuclideanBall 2 := fun i ↦ by
    fin_cases i <;> simp [mem_unitEuclideanBall_iff, hn0, hn1] <;> norm_num
  have hnorm : ∀ i : Fin 2, ‖witnessPair i‖ ≤ (1 : ℝ) := fun i ↦ by
    fin_cases i <;> simp [hn0, hn1] <;> norm_num
  have h00 : @inner ℝ _ _ (witnessPair 0) (witnessPair 0) = (1 / 4 : ℝ) := by
    simp [witnessPair]; norm_num
  have h01 : @inner ℝ _ _ (witnessPair 0) (witnessPair 1) = (0 : ℝ) := by
    simp [witnessPair, EuclideanSpace.inner_single_left]
  have h11 : @inner ℝ _ _ (witnessPair 1) (witnessPair 1) = (1 / 4 : ℝ) := by
    simp [witnessPair]; norm_num
  have hne0 : witnessPair 0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn0; norm_num at hn0
  have hne1 : witnessPair 1 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn1; norm_num at hn1
  have hne01 : witnessPair 0 ≠ witnessPair 1 := fun h ↦ by
    have h0' := h01; rw [← h] at h0'; linarith [h00, h0']
  have hf_ne : funcGenMatrix (expInnerFun 2) witnessPair witnessPair 0 0 ≠
      funcGenMatrix (expInnerFun 2) witnessPair witnessPair 0 1 := by
    simp only [funcGenMatrix_apply, expInnerFun, h00, h01, Real.exp_zero, ne_eq,
      Real.exp_eq_one_iff]
    norm_num
  exact ⟨hbdd, hsmooth, by linarith [Real.add_one_le_exp (1 : ℝ)], hderiv, hball, hnorm, hne0,
    hne1, hne01, h00, h01, h11, hf_ne⟩

private lemma one_toEuclideanLin_eq_id {m : ℕ} :
    (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin = LinearMap.id := by
  ext v k
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) v,
    Matrix.toEuclideanCLM_apply_apply]
  simp [Matrix.one_apply]

/-- Non-degenerate joint intended-domain witness for `example_multi_dimensions_eps_rank_bound`
with $m = 2$, $n_1 = n_2 = 2$, $f(x, y) = \exp(\langle x, y \rangle)$, $C = e$, $M = 1$, and
$\varepsilon = 1/2$. -/
theorem witness_example_multi_dimensions :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) (C M ε : ℝ)
      (x y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∃ B : ℝ, ∀ u ∈ unitEuclideanBall 2, ∀ v ∈ unitEuclideanBall 2, |f u v| ≤ B) ∧
      (∀ u ∈ unitEuclideanBall 2, ContDiffOn ℝ (⊤ : ℕ∞) (f u) (unitEuclideanBall 2)) ∧
      1 ≤ C ∧ 0 < M ∧ 0 < ε ∧ ε < 1 ∧
      (∀ u ∈ unitEuclideanBall 2, ∀ γ : MultiIndex 2, ∀ v ∈ unitEuclideanBall 2,
        |multiPartialDeriv γ (f u) v| ≤ C * M ^ γ.degree * linfNormOnBallM f) ∧
      (∀ i, x i ∈ unitEuclideanBall 2) ∧ (∀ j, y j ∈ unitEuclideanBall 2) ∧
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1 ∧
      funcGenMatrix f x y 0 0 ≠ funcGenMatrix f x y 0 1 ∧
      let ρ_star : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * (2 : ℝ) * M)⌉₊
      1 ≤ ρ_star ∧ ∃ G : Matrix (Fin 2) (Fin 2) ℝ,
        G.rank ≤ Nat.choose (2 + ρ_star - 1) 2 ∧
        (funcGenMatrix f x y - G).linfNorm ≤ ε * linfNormOnBallM f := by
  obtain ⟨hbdd, hsmooth, hC, hderiv, hball, _, hne0, hne1, hne01, _, _, _, hf_ne⟩ :=
    expInner_witness_props
  obtain ⟨hρ1, G, hGrank, hGerr⟩ := example_multi_dimensions_eps_rank_bound (by norm_num : 1 ≤ 2)
    hbdd hsmooth hC zero_lt_one hderiv (by norm_num : (0 : ℝ) < 1 / 2)
    witnessPair hball witnessPair hball
  exact ⟨expInnerFun 2, Real.exp 1, 1, 1 / 2, witnessPair, witnessPair, hbdd, hsmooth, hC,
    zero_lt_one, by norm_num, by norm_num, hderiv, hball, hball, hne0, hne1, hne01, hf_ne, hρ1,
    G, hGrank, hGerr⟩

/-- Non-degenerate joint intended-domain witness for `theorem_ut` with $m = 2$, $n_1 = n_2 = 2$,
and $f(x, y) = \exp(\langle x, y \rangle)$. -/
theorem witness_theorem_ut :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) (C M ε C_u C_v : ℝ)
      (x y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∃ B : ℝ, ∀ u ∈ unitEuclideanBall 2, ∀ v ∈ unitEuclideanBall 2, |f u v| ≤ B) ∧
      (∀ u ∈ unitEuclideanBall 2, ContDiffOn ℝ (⊤ : ℕ∞) (f u) (unitEuclideanBall 2)) ∧
      1 ≤ C ∧ 0 < M ∧ 0 < ε ∧ ε < 1 ∧
      (∀ u ∈ unitEuclideanBall 2, ∀ γ : MultiIndex 2, ∀ v ∈ unitEuclideanBall 2,
        |multiPartialDeriv γ (f u) v| ≤ C * M ^ γ.degree * linfNormOnBallM f) ∧
      (∀ i, x i ∈ unitEuclideanBall 2) ∧ (∀ j, y j ∈ unitEuclideanBall 2) ∧
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1 ∧
      funcGenMatrix f x y 0 0 ≠ funcGenMatrix f x y 0 1 ∧
      C ^ 2 * (2 : ℝ) ^ 2 < C_u ∧ (2 : ℝ) ^ 2 < C_v ∧
      let r : ℕ := ⌈8 * Real.log ((2 : ℝ) + (2 : ℝ) + 1) *
        (1 + 2 * (C_u + C_v + 1) / ε) ^ 2⌉₊
      ∃ G : Matrix (Fin 2) (Fin 2) ℝ, G.rank ≤ r ∧
        (funcGenMatrix f x y - G).linfNorm ≤ ε * linfNormOnBallM f := by
  obtain ⟨hbdd, hsmooth, hC, hderiv, hball, _, hne0, hne1, hne01, _, _, _, hf_ne⟩ :=
    expInner_witness_props
  obtain ⟨C_u, C_v, hCu, hCv, hut⟩ :=
    theorem_ut (by norm_num : 1 ≤ 2) hbdd hsmooth hC zero_lt_one hderiv
  obtain ⟨G, hGrank, hGerr⟩ := hut (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) witnessPair hball witnessPair hball
  exact ⟨expInnerFun 2, Real.exp 1, 1, 1 / 2, C_u, C_v, witnessPair, witnessPair, hbdd, hsmooth,
    hC, zero_lt_one, by norm_num, by norm_num, hderiv, hball, hball, hne0, hne1, hne01, hf_ne,
    hCu, hCv, G, hGrank, hGerr⟩

/-- Non-degenerate joint intended-domain witness for `theorem_ut_tighter` with $m = 2$,
$n_1 = n_2 = 2$, and $f(x, y) = \exp(\langle x, y \rangle)$. -/
theorem witness_theorem_ut_tighter :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) (C M ε : ℝ)
      (x y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∃ B : ℝ, ∀ u ∈ unitEuclideanBall 2, ∀ v ∈ unitEuclideanBall 2, |f u v| ≤ B) ∧
      (∀ u ∈ unitEuclideanBall 2, ContDiffOn ℝ (⊤ : ℕ∞) (f u) (unitEuclideanBall 2)) ∧
      1 ≤ C ∧ 0 < M ∧ 0 < ε ∧ ε < 1 ∧
      (∀ u ∈ unitEuclideanBall 2, ∀ γ : MultiIndex 2, ∀ v ∈ unitEuclideanBall 2,
        |multiPartialDeriv γ (f u) v| ≤ C * M ^ γ.degree * linfNormOnBallM f) ∧
      (∀ i, x i ∈ unitEuclideanBall 2) ∧ (∀ j, y j ∈ unitEuclideanBall 2) ∧
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1 ∧
      funcGenMatrix f x y 0 0 ≠ funcGenMatrix f x y 0 1 ∧
      let r : ℕ := ⌈9 * Real.log (3 * (2 : ℝ) * (2 : ℝ)) * (C ^ 2 / ε ^ 2) *
        Real.exp ((2 : ℝ) * (1 + M ^ 2))⌉₊
      ∃ G : Matrix (Fin 2) (Fin 2) ℝ, G.rank ≤ r ∧
        (funcGenMatrix f x y - G).linfNorm ≤ ε * linfNormOnBallM f := by
  obtain ⟨hbdd, hsmooth, hC, hderiv, hball, _, hne0, hne1, hne01, _, _, _, hf_ne⟩ :=
    expInner_witness_props
  obtain ⟨G, hGrank, hGerr⟩ := theorem_ut_tighter hbdd hsmooth hC zero_lt_one hderiv
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    witnessPair hball witnessPair hball
  exact ⟨expInnerFun 2, Real.exp 1, 1, 1 / 2, witnessPair, witnessPair, hbdd, hsmooth, hC,
    zero_lt_one, by norm_num, by norm_num, hderiv, hball, hball, hne0, hne1, hne01, hf_ne, G,
    hGrank, hGerr⟩

/-- Non-degenerate joint intended-domain witness for `theorem_1d_function_dotp_gen` with $m = 2$,
$n_1 = n_2 = 2$, $W = I_2$, $h = \exp$, and $t = 8$. -/
theorem witness_theorem_1d_function_dotp_gen :
    ∃ (Ω : Set ℝ) (h : ℝ → ℝ) (C M σ R ε : ℝ) (t : ℕ) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (x y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsAnalyticGrowthOnInterval Ω h C M ∧ Set.Icc (-(σ * R ^ 2)) (σ * R ^ 2) ⊆ Ω ∧
      0 < σ ∧ 0 < R ∧ 0 < ε ∧ ε < 1 ∧ W.PosDef ∧ ‖W‖ ≤ σ ∧
      (∀ i, ‖x i‖ ≤ R) ∧ (∀ j, ‖y j‖ ≤ R) ∧ Real.exp 1 ^ 2 * M * ‖W‖ * R ^ 2 ≤ (t : ℝ) ∧
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1 ∧
      funcGenMatrix (fun u v ↦ h (@inner ℝ _ _ u (W.toEuclideanLin v))) x y 0 0 ≠
        funcGenMatrix (fun u v ↦ h (@inner ℝ _ _ u (W.toEuclideanLin v))) x y 0 1 ∧
      ∃ G : Matrix (Fin 2) (Fin 2) ℝ, G.rank ≤ 1 + (t - 1) * Matrix.srebroShraibmanRank 2 2 ε ∧
        (funcGenMatrix (fun u v ↦ h (@inner ℝ _ _ u (W.toEuclideanLin v))) x y - G).linfNorm ≤
          C * (Real.exp (-(t : ℝ)) + ε * (Real.exp (M * ‖W‖ * R ^ 2) - 1)) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hh := isAnalyticGrowthOnInterval_exp_Icc zero_le_one
  have hW : W.PosDef := Matrix.PosDef.one
  have hW_norm : ‖W‖ ≤ (1 : ℝ) := Matrix.l2_opNorm_one_le
  have ht : Real.exp 1 ^ 2 * 1 * ‖W‖ * (1 : ℝ) ^ 2 ≤ ((8 : ℕ) : ℝ) := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp 1 ^ 2 * 1 * ‖W‖ * (1 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by
      rw [one_pow, mul_one, mul_one]; exact mul_le_of_le_one_right (sq_nonneg _) hW_norm
    exact hpow.trans ((by nlinarith [Real.exp_pos 1] : Real.exp 1 ^ 2 ≤ (8 : ℝ)).trans_eq
      (by norm_num))
  obtain ⟨_, _, _, _, _, hx, hne0, hne1, hne01, h00, h01, _, _⟩ := expInner_witness_props
  have hf_ne :
      funcGenMatrix (fun u v ↦ Real.exp (@inner ℝ _ _ u (W.toEuclideanLin v)))
        witnessPair witnessPair 0 0 ≠
      funcGenMatrix (fun u v ↦ Real.exp (@inner ℝ _ _ u (W.toEuclideanLin v)))
        witnessPair witnessPair 0 1 := by
    dsimp only [W]
    simp only [funcGenMatrix_apply, one_toEuclideanLin_eq_id, LinearMap.id_apply, h00, h01,
      Real.exp_zero, ne_eq, Real.exp_eq_one_iff]; norm_num
  obtain ⟨G, hGrank, hGerr⟩ := theorem_1d_function_dotp_gen (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hh (by norm_num) zero_lt_one
    zero_lt_one hW hW_norm witnessPair witnessPair hx hx ht
  exact ⟨Set.Icc (-1 : ℝ) 1, Real.exp, Real.exp 1, 1, 1, 1, 1 / 2, 8, W, witnessPair,
    witnessPair, hh, by norm_num, zero_lt_one, zero_lt_one, by norm_num,
    by norm_num, hW, hW_norm, hx, hx, ht, hne0, hne1, hne01, hf_ne, G, hGrank, hGerr⟩

/-- Non-degenerate joint intended-domain witness for `remark_1d_function_dotp_gen_rect` with
$m_1 = 2$, $m_2 = 3$, rectangular $W \in \mathbb{R}^{2 \times 3}$, $h = \exp$, and $t = 16$. -/
theorem witness_remark_1d_function_dotp_gen_rect :
    ∃ (Ω : Set ℝ) (h : ℝ → ℝ) (C M σ R ε : ℝ) (t : ℕ) (W : Matrix (Fin 2) (Fin 3) ℝ)
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      IsAnalyticGrowthOnInterval Ω h C M ∧ Set.Icc (-(σ * R ^ 2)) (σ * R ^ 2) ⊆ Ω ∧
      0 < σ ∧ 0 < R ∧ 0 < ε ∧ ε < 1 ∧ ‖W‖ ≤ σ ∧
      (∀ i, ‖x i‖ ≤ R) ∧ (∀ j, ‖y j‖ ≤ R) ∧ Real.exp 1 ^ 2 * M * ‖W‖ * R ^ 2 ≤ (t : ℝ) ∧
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1 ∧
      funcGenMatrix (fun u v ↦ h (@inner ℝ _ _ u (W.toEuclideanLin v))) x y 0 0 ≠
        funcGenMatrix (fun u v ↦ h (@inner ℝ _ _ u (W.toEuclideanLin v))) x y 0 1 ∧
      ∃ G : Matrix (Fin 2) (Fin 2) ℝ, G.rank ≤ 1 + (t - 1) * Matrix.srebroShraibmanRank 2 2 ε ∧
        (funcGenMatrix (fun u v ↦ h (@inner ℝ _ _ u (W.toEuclideanLin v))) x y - G).linfNorm ≤
          C * (Real.exp (-(t : ℝ)) + ε * (Real.exp (M * ‖W‖ * R ^ 2) - 1)) := by
  let W : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let y : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single 0 (1 / 2 : ℝ), EuclideanSpace.single 1 (1 / 2 : ℝ)]
  have hh := isAnalyticGrowthOnInterval_exp_Icc (by norm_num : (0 : ℝ) ≤ 2)
  have hW_norm : ‖W‖ ≤ (2 : ℝ) := by
    have hsq : ∑ i : Fin 2, ∑ j : Fin 3, W i j ^ 2 = (2 : ℝ) := by
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, W, Matrix.of_apply]
      norm_num
    have hle := Matrix.l2_opNorm_le_sqrt_sum_sq_entries W
    rw [hsq] at hle
    exact hle.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have ht : Real.exp 1 ^ 2 * 1 * ‖W‖ * (1 : ℝ) ^ 2 ≤ ((16 : ℕ) : ℝ) := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp 1 ^ 2 * 1 * ‖W‖ * (1 : ℝ) ^ 2 ≤ 2 * Real.exp 1 ^ 2 := by
      rw [one_pow, mul_one, mul_one]
      exact (mul_le_mul_of_nonneg_left hW_norm (by positivity : 0 ≤ Real.exp 1 ^ 2)).trans_eq
        (mul_comm _ _)
    exact hpow.trans ((by nlinarith [Real.exp_pos 1] : 2 * Real.exp 1 ^ 2 ≤ (16 : ℝ)).trans_eq
      (by norm_num))
  obtain ⟨_, _, _, _, _, hx, hne0, hne1, hne01, _, _, _, _⟩ := expInner_witness_props
  have hy : ∀ j : Fin 2, ‖y j‖ ≤ (1 : ℝ) := fun j ↦ by
    fin_cases j <;> simp [y, PiLp.norm_single] <;> norm_num
  have hf_ne :
      funcGenMatrix (fun u v ↦ Real.exp (@inner ℝ _ _ u (W.toEuclideanLin v)))
        witnessPair y 0 0 ≠
      funcGenMatrix (fun u v ↦ Real.exp (@inner ℝ _ _ u (W.toEuclideanLin v)))
        witnessPair y 0 1 := by
    simp only [funcGenMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three, W, Matrix.of_apply, witnessPair, y]
    norm_num
  obtain ⟨G, hGrank, hGerr⟩ := remark_1d_function_dotp_gen_rect (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hh (by norm_num) (by norm_num) zero_lt_one W hW_norm
    witnessPair y hx hy ht
  exact ⟨Set.Icc (-2 : ℝ) 2, Real.exp, Real.exp 2, 1, 2, 1, 1 / 2, 16, W, witnessPair, y, hh,
    by norm_num, by norm_num, zero_lt_one, by norm_num, by norm_num, hW_norm, hx, hy, ht,
    hne0, hne1, hne01, hf_ne, G, hGrank, hGerr⟩

/-- Non-degenerate joint intended-domain witness for `theorem_1d_function_dist_gen` with $m = 2$,
$n_1 = n_2 = 2$, $W = I_2$, $h = \exp$, and $t = 30$. -/
theorem witness_theorem_1d_function_dist_gen :
    ∃ (Ω : Set ℝ) (h : ℝ → ℝ) (C M σ R ε : ℝ) (t : ℕ) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (x y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsAnalyticGrowthOnInterval Ω h C M ∧
      Set.Icc (-(4 * σ * R ^ 2)) (4 * σ * R ^ 2) ⊆ Ω ∧
      0 < σ ∧ 0 < R ∧ 0 < ε ∧ ε < 1 ∧ W.PosDef ∧ ‖W‖ ≤ σ ∧
      (∀ i, ‖x i‖ ≤ R) ∧ (∀ j, ‖y j‖ ≤ R) ∧ 4 * Real.exp 1 ^ 2 * M * ‖W‖ * R ^ 2 ≤ (t : ℝ) ∧
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1 ∧
      funcGenMatrix (fun u v ↦ h (Matrix.weightedNorm W (u - v) ^ 2)) x y 0 0 ≠
        funcGenMatrix (fun u v ↦ h (Matrix.weightedNorm W (u - v) ^ 2)) x y 0 1 ∧
      ∃ G : Matrix (Fin 2) (Fin 2) ℝ, G.rank ≤ 1 + (t - 1) * Matrix.srebroShraibmanRank 2 2 ε ∧
        (funcGenMatrix (fun u v ↦ h (Matrix.weightedNorm W (u - v) ^ 2)) x y - G).linfNorm ≤
          C * (Real.exp (-(t : ℝ)) + ε * (Real.exp (4 * M * ‖W‖ * R ^ 2) - 1)) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hh := isAnalyticGrowthOnInterval_exp_Icc (by norm_num : (0 : ℝ) ≤ 4)
  have hW : W.PosDef := Matrix.PosDef.one
  have hW_norm : ‖W‖ ≤ (1 : ℝ) := Matrix.l2_opNorm_one_le
  have ht : 4 * Real.exp 1 ^ 2 * 1 * ‖W‖ * (1 : ℝ) ^ 2 ≤ ((30 : ℕ) : ℝ) := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : 4 * Real.exp 1 ^ 2 * 1 * ‖W‖ * (1 : ℝ) ^ 2 ≤ 4 * Real.exp 1 ^ 2 := by
      rw [one_pow, mul_one, mul_one]; exact mul_le_of_le_one_right (by positivity) hW_norm
    exact hpow.trans ((by nlinarith [Real.exp_pos 1] :
      4 * Real.exp 1 ^ 2 ≤ (30 : ℝ)).trans_eq (by norm_num))
  obtain ⟨_, _, _, _, _, hx, hne0, hne1, hne01, h00, h01, h11, _⟩ := expInner_witness_props
  have hf_ne :
      funcGenMatrix (fun u v ↦ Real.exp (Matrix.weightedNorm W (u - v) ^ 2))
        witnessPair witnessPair 0 0 ≠
      funcGenMatrix (fun u v ↦ Real.exp (Matrix.weightedNorm W (u - v) ^ 2))
        witnessPair witnessPair 0 1 := by
    have h10 : @inner ℝ _ _ (witnessPair 1) (witnessPair 0) = 0 := (real_inner_comm _ _).trans h01
    rw [funcGenMatrix_apply, funcGenMatrix_apply,
      Matrix.weightedNorm_sq_of_posSemidef hW.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hW.posSemidef]
    dsimp only [W]
    simp only [one_toEuclideanLin_eq_id, LinearMap.id_apply, sub_self, inner_zero_right,
      Real.exp_zero]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h00, h01, h10, h11]
    intro heq; rw [← Real.exp_zero] at heq; have hlin := Real.exp_injective heq; norm_num at hlin
  obtain ⟨G, hGrank, hGerr⟩ := theorem_1d_function_dist_gen (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hh (by norm_num) zero_lt_one
    zero_lt_one hW hW_norm witnessPair witnessPair hx hx ht
  exact ⟨Set.Icc (-4 : ℝ) 4, Real.exp, Real.exp 4, 1, 1, 1, 1 / 2, 30, W, witnessPair,
    witnessPair, hh, by norm_num, zero_lt_one, zero_lt_one, by norm_num,
    by norm_num, hW, hW_norm, hx, hx, ht, hne0, hne1, hne01, hf_ne, G, hGrank, hGerr⟩

/-- Non-degenerate joint intended-domain witness for `remark_1d_function_dist_gen` with $m = 2$,
$n_1 = n_2 = 2$, indefinite non-PSD diagonal $W = \mathrm{diag}(1, -2)$, $h = \exp$,
and $t = 60$. -/
theorem witness_remark_1d_function_dist_gen :
    ∃ (Ω : Set ℝ) (h : ℝ → ℝ) (C M σ R ε : ℝ) (t : ℕ) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (x y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsAnalyticGrowthOnInterval Ω h C M ∧
      Set.Icc (-(4 * σ * R ^ 2)) (4 * σ * R ^ 2) ⊆ Ω ∧
      0 < σ ∧ 0 < R ∧ 0 < ε ∧ ε < 1 ∧ ¬ W.PosSemidef ∧ ‖W‖ ≤ σ ∧
      (∀ i, ‖x i‖ ≤ R) ∧ (∀ j, ‖y j‖ ≤ R) ∧ 4 * Real.exp 1 ^ 2 * M * ‖W‖ * R ^ 2 ≤ (t : ℝ) ∧
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1 ∧
      @inner ℝ _ _ (x 0 - y 1) (W.toEuclideanLin (x 0 - y 1)) < 0 ∧
      funcGenMatrix (fun u v ↦ h (@inner ℝ _ _ (u - v) (W.toEuclideanLin (u - v)))) x y 0 0 ≠
        funcGenMatrix (fun u v ↦ h (@inner ℝ _ _ (u - v) (W.toEuclideanLin (u - v)))) x y 0 1 ∧
      ∃ G : Matrix (Fin 2) (Fin 2) ℝ, G.rank ≤ 1 + (t - 1) * Matrix.srebroShraibmanRank 2 2 ε ∧
        (funcGenMatrix (fun u v ↦ h (@inner ℝ _ _ (u - v) (W.toEuclideanLin (u - v)))) x y -
            G).linfNorm ≤
          C * (Real.exp (-(t : ℝ)) + ε * (Real.exp (4 * M * ‖W‖ * R ^ 2) - 1)) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (-2 : ℝ)]
  have hh := isAnalyticGrowthOnInterval_exp_Icc (by norm_num : (0 : ℝ) ≤ 8)
  have hW_norm : ‖W‖ ≤ (2 : ℝ) := by
    dsimp only [W]
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i <;> norm_num
  have hnot_psd : ¬ W.PosSemidef := by
    intro hpsd
    have hdot := hpsd.dotProduct_mulVec_nonneg ![0, (1 : ℝ)]
    simp [W, Matrix.mulVec_diagonal, dotProduct] at hdot
    linarith
  have ht : 4 * Real.exp 1 ^ 2 * 1 * ‖W‖ * (1 : ℝ) ^ 2 ≤ ((60 : ℕ) : ℝ) := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : 4 * Real.exp 1 ^ 2 * 1 * ‖W‖ * (1 : ℝ) ^ 2 ≤ 8 * Real.exp 1 ^ 2 := by
      rw [one_pow, mul_one, mul_one]
      calc
        4 * Real.exp 1 ^ 2 * ‖W‖ ≤ 4 * Real.exp 1 ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left hW_norm (by positivity)
        _ = 8 * Real.exp 1 ^ 2 := by ring
    exact hpow.trans ((by nlinarith [Real.exp_pos 1] : 8 * Real.exp 1 ^ 2 ≤ (60 : ℝ)).trans_eq
      (by norm_num))
  obtain ⟨_, _, _, _, _, hx, hne0, hne1, hne01, _, _, _, _⟩ := expInner_witness_props
  have hquad01 : @inner ℝ _ _ (witnessPair 0 - witnessPair 1)
      (W.toEuclideanLin (witnessPair 0 - witnessPair 1)) = -(1 / 4 : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two, PiLp.sub_apply,
      witnessPair, W]
    norm_num
  have hneg01 : @inner ℝ _ _ (witnessPair 0 - witnessPair 1)
      (W.toEuclideanLin (witnessPair 0 - witnessPair 1)) < 0 := by linarith
  have hf_ne :
      funcGenMatrix (fun u v ↦ Real.exp (@inner ℝ _ _ (u - v) (W.toEuclideanLin (u - v))))
        witnessPair witnessPair 0 0 ≠
      funcGenMatrix (fun u v ↦ Real.exp (@inner ℝ _ _ (u - v) (W.toEuclideanLin (u - v))))
        witnessPair witnessPair 0 1 := by
    simp only [funcGenMatrix_apply, sub_self, map_zero, inner_zero_right, Real.exp_zero, hquad01]
    intro heq; rw [← Real.exp_zero] at heq; have hlin := Real.exp_injective heq; norm_num at hlin
  obtain ⟨G, hGrank, hGerr⟩ := remark_1d_function_dist_gen (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hh (by norm_num) (by norm_num) zero_lt_one W hW_norm
    witnessPair witnessPair hx hx ht
  exact ⟨Set.Icc (-8 : ℝ) 8, Real.exp, Real.exp 8, 1, 2, 1, 1 / 2, 60, W, witnessPair,
    witnessPair, hh, by norm_num, by norm_num, zero_lt_one, by norm_num, by norm_num,
    hnot_psd, hW_norm, hx, hx, ht, hne0, hne1, hne01, hneg01, hf_ne, G, hGrank, hGerr⟩

/-- Non-degenerate joint intended-domain witness for `theorem_kernel_function` with $m = 2$,
$n_1 = n_2 = 2$, and the cosine kernel $f(x, y) = \cos\langle e_0, x - y \rangle$. -/
theorem witness_theorem_kernel_function :
    ∃ (ε : ℝ) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      0 < ε ∧ ε < 1 ∧ MeasureTheory.IsShiftInvariantPosSemidefKernel f ∧
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1 ∧
      funcGenMatrix f x y 0 0 ≠ funcGenMatrix f x y 0 1 ∧
      ∃ G : Matrix (Fin 2) (Fin 2) ℝ, G.rank ≤ Matrix.srebroShraibmanRank 2 2 ε ∧
        (funcGenMatrix f x y - G).linfNorm ≤ ε := by
  let freq : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u v ↦ Real.cos (@inner ℝ _ _ freq (u - v))
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 Real.pi, EuclideanSpace.single 1 1]
  have hf := MeasureTheory.isShiftInvariantPosSemidefKernel_cos_inner freq
  have hne0 : x 0 ≠ 0 := fun h ↦ Real.pi_ne_zero (by
    have hn : ‖x 0‖ = Real.pi := by simp [x, PiLp.norm_single, abs_of_pos Real.pi_pos]
    rw [h, norm_zero] at hn; exact hn.symm)
  have hne1 : x 1 ≠ 0 := fun h ↦ by
    have hn : ‖x 1‖ = 1 := by simp [x, PiLp.norm_single]
    rw [h, norm_zero] at hn; norm_num at hn
  have hne01 : x 0 ≠ x 1 := fun h ↦ Real.pi_ne_zero (by
    have h0 : (x 0) 0 = Real.pi := by simp [x]
    have h1 : (x 1) 0 = 0 := by simp [x]
    rw [h, h1] at h0; exact h0.symm)
  have hf_ne : funcGenMatrix f x x 0 0 ≠ funcGenMatrix f x x 0 1 := by
    have hf00 : funcGenMatrix f x x 0 0 = 1 := by simp [f]
    have hf01 : funcGenMatrix f x x 0 1 = -1 := by
      simp only [funcGenMatrix_apply, f, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_sub_right]
      simp [freq, EuclideanSpace.inner_single_left]
    rw [hf00, hf01]; norm_num
  obtain ⟨G, hGrank, hGerr⟩ := theorem_kernel_function (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hf x x
  exact ⟨1 / 2, f, x, x, by norm_num, by norm_num, hf, hne0, hne1, hne01, hf_ne, G, hGrank, hGerr⟩

/-- Non-degenerate joint intended-domain witness for `theorem_1d_function_tensor` with $d = 3$,
$m = 2$, $n = (2, 2, 2)$, $h = \exp$, and $t = 8$. -/
theorem witness_theorem_1d_function_tensor :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    ∃ (Ω : Set ℝ) (h : ℝ → ℝ) (C M R ε : ℝ) (t : ℕ)
      (x : (j : Fin 3) → Fin (n j) → EuclideanSpace ℝ (Fin 2)),
      IsAnalyticGrowthOnInterval Ω h C M ∧ Set.Icc (-(R ^ 3)) (R ^ 3) ⊆ Ω ∧
      0 < R ∧ 0 < ε ∧ ε < 1 ∧ (∀ j : Fin 3, ∀ k : Fin (n j), ‖x j k‖ ≤ R) ∧
      Real.exp 1 ^ 2 * M * R ^ 3 ≤ (t : ℝ) ∧
      (∀ j : Fin 3, x j 0 ≠ 0 ∧ x j 1 ≠ 0 ∧ x j 0 ≠ x j 1) ∧
      h (higherOrderInnerProd (fun j ↦ x j 0)) ≠
        h (higherOrderInnerProd (fun j ↦ x j (![0, 0, 1] j))) ∧
      ∃ G : ((j : Fin 3) → Fin (n j)) → ℝ,
        TensorTrain.AdmitsTTRankLe (1 + (t - 1) * TensorTrain.cpCompressionRank n ε) G ∧
        ‖(fun i ↦ h (higherOrderInnerProd (fun j ↦ x j (i j)))) - G‖ ≤
          C * (Real.exp (-(t : ℝ)) + ε * (Real.exp (M * R ^ 3) - 1)) := by
  intro n
  let x : (j : Fin 3) → Fin (n j) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ witnessPair
  have hh := isAnalyticGrowthOnInterval_exp_Icc zero_le_one
  have ht : Real.exp 1 ^ 2 * 1 * (1 : ℝ) ^ 3 ≤ ((8 : ℕ) : ℝ) := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    exact (by nlinarith [Real.exp_pos 1] :
      Real.exp 1 ^ 2 * 1 * (1 : ℝ) ^ 3 ≤ (8 : ℝ)).trans_eq (by norm_num)
  obtain ⟨_, _, _, _, _, hx_norm, hne0, hne1, hne01, _, _, _, _⟩ := expInner_witness_props
  have hx : ∀ j : Fin 3, ∀ k : Fin (n j), ‖x j k‖ ≤ (1 : ℝ) := fun _ k ↦ hx_norm k
  have hval0 : higherOrderInnerProd (fun j : Fin 3 ↦ x j 0) = (1 / 8 : ℝ) := by
    rw [higherOrderInnerProd_apply, Fin.sum_univ_two]; simp_rw [Fin.prod_univ_three]
    simp [x, witnessPair]; norm_num
  have hval1 : higherOrderInnerProd (fun j : Fin 3 ↦ x j (![0, 0, 1] j)) = 0 := by
    rw [higherOrderInnerProd_apply, Fin.sum_univ_two]; simp_rw [Fin.prod_univ_three]
    simp [x, witnessPair]
  have hf_ne : Real.exp (higherOrderInnerProd (fun j : Fin 3 ↦ x j 0)) ≠
      Real.exp (higherOrderInnerProd (fun j : Fin 3 ↦ x j (![0, 0, 1] j))) := by
    rw [hval0, hval1]; intro heq; have hlin := Real.exp_injective heq; norm_num at hlin
  obtain ⟨G, hGrank, hGerr⟩ := theorem_1d_function_tensor (by norm_num : 2 ≤ 3) (n := n)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hh (by norm_num)
    zero_lt_one x hx ht
  exact ⟨Set.Icc (-1 : ℝ) 1, Real.exp, Real.exp 1, 1, 1, 1 / 2, 8, x, hh, by norm_num,
    zero_lt_one, by norm_num, by norm_num, hx, ht, fun _ ↦ ⟨hne0, hne1, hne01⟩, hf_ne,
    G, hGrank, hGerr⟩

end Papers.arxiv_2407_03250
