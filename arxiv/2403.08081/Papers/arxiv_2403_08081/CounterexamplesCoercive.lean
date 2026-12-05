module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Yixiao Huang, M. Emrullah
   Ildiz, Ankit Singh Rawat, Samet Oymak, "Mechanics of Next Token Prediction with
   Self-Attention", arXiv:2403.08081 (v1), https://arxiv.org/abs/2403.08081. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2403_08081.RegularizationPath
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Non-Coercive Cyclic Regularization-Path Counterexample

Machine-checked counterexample on a genuine non-degenerate cyclic dataset (`n = 2`, `K = 3`,
`d = 3`) satisfying `IsAlignedHead`, `IsRealizable`, `graphSVMSol E D ≠ 0`, and a smooth
strictly decreasing bounded-derivative loss with `∀ u, deriv ℓ u < 0` and singleton bounded
`cyclicSolSet E c ℓ D = {0}`, yet lacking an asymptotic coercivity gap on `cyclicSubspace E D`
(`arXiv:2403.08081v1`, Sec. 4, Theorem 3), proved under standard Lean axioms.

## Main declarations
- `counterexample_noncoercive_cyclic_reg_path`: proves that boundedness of `cyclicSolSet E c ℓ D`
  alone does not prevent `‖(cyclicSubspace E D).starProjection (W_R R)‖ → ∞` or directional drift
  away from `(‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D` along every regularization-path minimizer
  family.

## Source correspondence
- `arXiv:2403.08081v1`, Sec. 4 (`sec/reg_path.tex`, Theorem 3):
  `counterexample_noncoercive_cyclic_reg_path` supplies the concrete counterexample accompanying
  `Papers.arxiv_2403_08081.RegularizationPath` for the asymptotic cyclic-subspace coercivity gap
  condition in Theorem 3.
-/

@[expose] public section
namespace Papers.arxiv_2403_08081

open Filter Finset Function Matrix Metric Relation Set Topology WithLp
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### 1. Standard-Basis, Softmax, and Graph Helpers -/

private abbrev SqMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev stdHead (d : ℕ) : Fin d → Fin d → ℝ := fun i ↦ (1 : SqMat d) i
private abbrev sample3 (d : ℕ) (a b m y : Fin d) : Sample d := ⟨3, by omega, ![a, b, m], y⟩
private lemma isAlignedHead_one (d : ℕ) : IsAlignedHead (1 : SqMat d) (stdHead d) :=
  isAlignedHead_iff.mpr fun y k ↦ by simp [stdHead, dotProduct, Matrix.one_apply, eq_comm]
private lemma dotProduct_one_mulVec {d : ℕ} (W : SqMat d) (i k : Fin d) :
    dotProduct ((1 : SqMat d) i) (W.mulVec ((1 : SqMat d) k)) = W i k := by
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
private lemma dotProduct_sub_one_mulVec {d : ℕ} (W : SqMat d) (i j k : Fin d) :
    dotProduct ((1 : SqMat d) i - (1 : SqMat d) j) (W.mulVec ((1 : SqMat d) k)) = W i k - W j k :=
  by rw [sub_dotProduct, dotProduct_one_mulVec, dotProduct_one_mulVec]
private lemma attnLogits_one {d : ℕ} (W : SqMat d) (s : Sample d) (t : Fin s.len) :
    attnLogits (1 : SqMat d) W s t = W (s.tokens t) s.lastToken := by
  rw [attnLogits_def]; exact dotProduct_one_mulVec W (s.tokens t) s.lastToken
private lemma norm_tokenPairMat_one_sq {d : ℕ} {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    ‖tokenPairMat (1 : SqMat d) i j k‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_tokenPairMat_left, dotProduct_sub_one_mulVec]
  simp [tokenPairMat_def, Matrix.vecMulVec_apply, hij, hij.symm]; ring
private lemma norm_tokenPairMat_one {d : ℕ} {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    ‖tokenPairMat (1 : SqMat d) i j k‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_tokenPairMat_one_sq hij k]
private lemma single_eq_vecMulVec {d : ℕ} (i j : Fin d) :
    (Matrix.single i j 1 : SqMat d) = Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
  ext a b; simp only [Matrix.single, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.of_apply]
  grind
private lemma norm_single_one {d : ℕ} (i j : Fin d) : ‖(Matrix.single i j 1 : SqMat d)‖ = 1 := by
  have hsq : ‖(Matrix.single i j 1 : SqMat d)‖ ^ 2 = 1 := by
    rw [single_eq_vecMulVec, ← real_inner_self_eq_norm_sq, inner_vecMulVec_left]
    simp [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
  nlinarith [norm_nonneg (Matrix.single i j 1 : SqMat d)]
private lemma abs_entry_le_norm {d : ℕ} (A : SqMat d) (i j : Fin d) : |A i j| ≤ ‖A‖ := by
  have h : A i j = ⟪(Matrix.single i j 1 : SqMat d), A⟫_ℝ := by
    rw [single_eq_vecMulVec, inner_vecMulVec_left]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  simpa [h, norm_single_one] using abs_real_inner_le_norm (Matrix.single i j 1 : SqMat d) A
private lemma abs_entry_sub_mul_lt {d : ℕ} {W U : SqMat d} {R δ : ℝ} (hR : 0 < R)
    (hdist : ‖R⁻¹ • W - U‖ < δ) (i j : Fin d) : |W i j - R * U i j| < δ * R := by
  have h2 := mul_lt_mul_of_pos_left ((abs_entry_le_norm (R⁻¹ • W - U) i j).trans_lt hdist) hR
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h2
  have heq : |R| * |R⁻¹ * W i j - U i j| = |W i j - R * U i j| := by
    rw [← abs_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [abs_of_pos hR] at heq; linarith
private lemma entry_diff_bounds {d : ℕ} {W U : SqMat d} {R δ : ℝ} (hR : 0 < R)
    (hdist : ‖R⁻¹ • W - U‖ < δ) (i j k : Fin d) :
    R * (U i k - U j k - 2 * δ) < W i k - W j k ∧ W i k - W j k < R * (U i k - U j k + 2 * δ) := by
  have hi := abs_lt.mp (abs_entry_sub_mul_lt hR hdist i k)
  have hj := abs_lt.mp (abs_entry_sub_mul_lt hR hdist j k)
  exact ⟨by linarith, by linarith⟩
private lemma sqrt_lt {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x < b ^ 2) : Real.sqrt x < b := by
  rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt hx h
private lemma inv_sqrt_lt {x b : ℝ} (hx : 0 < x) (hb : 0 < b) (h : b⁻¹ ^ 2 < x) :
    (Real.sqrt x)⁻¹ < b := by
  rw [← inv_inv b, inv_lt_inv₀ (Real.sqrt_pos.mpr hx) (inv_pos.mpr hb),
    ← Real.sqrt_sq (inv_nonneg.mpr hb.le)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h
private lemma exp2_pos (a b : ℝ) : 0 < Real.exp a + Real.exp b :=
  add_pos (Real.exp_pos a) (Real.exp_pos b)
private lemma exp3_pos (a b c : ℝ) : 0 < Real.exp a + Real.exp b + Real.exp c :=
  add_pos (exp2_pos a b) (Real.exp_pos c)
private lemma div_add_self_left_sub_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y / (x + y) = 1 - x / (x + y) := by
  have hne : x + y ≠ 0 := (add_pos hx hy).ne'; field_simp; ring
private lemma exp_div_three_last_eq {a b c : ℝ} :
    Real.exp c / (Real.exp a + Real.exp b + Real.exp c) =
      (Real.exp (a - c) + Real.exp (b - c) + 1)⁻¹ := by
  rw [← mul_div_mul_right _ _ (Real.exp_pos (-c)).ne', add_mul, add_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_div]
  simp only [sub_eq_add_neg]
private lemma sampleScore_sample3_first {d : ℕ} {a b m : Fin d} (hab : a ≠ b) (ham : a ≠ m)
    (W : SqMat d) : sampleScore (1 : SqMat d) (stdHead d) W (sample3 d a b m a) =
      Real.exp (W a m) / (Real.exp (W a m) + Real.exp (W b m) + Real.exp (W m m)) := by
  rw [(isAlignedHead_one d).sampleScore_eq_sum_filter]
  have hf : (Finset.univ.filter fun t : Fin 3 ↦ (![a, b, m] : Fin 3 → Fin d) t = a) = {0} := by
    ext t; fin_cases t <;> simp [hab.symm, ham.symm]
  rw [hf, Finset.sum_singleton, attnProb_apply, Fin.sum_univ_three]
  simp [sample3, attnLogits_one, Sample.lastToken_def, Sample.lastIdx_def]
private lemma sampleScore_sample3_second {d : ℕ} {a b m : Fin d} (hab : a ≠ b) (hbm : b ≠ m)
    (W : SqMat d) : sampleScore (1 : SqMat d) (stdHead d) W (sample3 d a b m b) =
      Real.exp (W b m) / (Real.exp (W a m) + Real.exp (W b m) + Real.exp (W m m)) := by
  rw [(isAlignedHead_one d).sampleScore_eq_sum_filter]
  have hf : (Finset.univ.filter fun t : Fin 3 ↦ (![a, b, m] : Fin 3 → Fin d) t = b) = {1} := by
    ext t; fin_cases t <;> simp [hab, hbm.symm]
  rw [hf, Finset.sum_singleton, attnProb_apply, Fin.sum_univ_three]
  simp [sample3, attnLogits_one, Sample.lastToken_def, Sample.lastIdx_def]
private lemma sameSCC_out_edges {n K : ℕ} {D : Dataset n K} {k i j : Fin K}
    (hscc : SameSCC D k i j) :
    i ≠ j ∧ (∃ z, (tpg D k).Adj i z) ∧ (∃ w, (tpg D k).Adj j w) := by
  obtain ⟨hne, heq⟩ := sameSCC_iff.mp hscc; obtain ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp heq
  obtain ⟨z, hiz, _⟩ := (Relation.ReflTransGen.cases_head_iff.mp h1).resolve_left hne
  obtain ⟨w, hjw, _⟩ := (Relation.ReflTransGen.cases_head_iff.mp h2).resolve_left hne.symm
  exact ⟨hne, ⟨z, hiz⟩, ⟨w, hjw⟩⟩
private lemma sameSCC_of_adj_symm {n K : ℕ} {D : Dataset n K} {k i j : Fin K} (hne : i ≠ j)
    (hij : (tpg D k).Adj i j) (hji : (tpg D k).Adj j i) : SameSCC D k i j :=
  sameSCC_iff.mpr ⟨hne, Digraph.toSCC_eq_iff.mpr ⟨.single hij, .single hji⟩⟩
private lemma cyclicSubspace_eq_span_of_twoCycle {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    {D : Dataset n K} {k₀ a b : Fin K}
    (hscc_iff : ∀ k i j, SameSCC D k i j ↔ k = k₀ ∧ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) :
    cyclicSubspace E D = ℝ ∙ tokenPairMat E a b k₀ := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (tokenPairMat_mem_cyclicSubspace E ((hscc_iff k₀ a b).mpr ⟨rfl, .inl ⟨rfl, rfl⟩⟩)))
  rw [cyclicSubspace_def, Submodule.span_le]; rintro _ ⟨k, i, j, hscc, rfl⟩
  rcases (hscc_iff k i j).mp hscc with ⟨hk, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
  · rw [hk, hi, hj]; exact Submodule.mem_span_singleton_self _
  · rw [hk, hi, hj]
    have hmem : -tokenPairMat E a b k₀ ∈ ℝ ∙ tokenPairMat E a b k₀ :=
      Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    rwa [← tokenPairMat_swap] at hmem
private lemma exp_ratio_lt_of_coeff {c₁ c₂ A R : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hA : 0 < A)
    (hR : Real.log (c₁ / c₂) / A < R) : c₁ * Real.exp (-A * R) < c₂ := by
  have h2 : c₁ < Real.exp (A * R) * c₂ := by
    rw [← div_lt_iff₀ hc₂, ← Real.exp_log (div_pos hc₁ hc₂), Real.exp_lt_exp]
    linarith [(div_lt_iff₀ hA).mp hR]
  have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-A * R))
  rwa [mul_right_comm, ← Real.exp_add, show A * R + -A * R = 0 by ring, Real.exp_zero,
    one_mul] at h3
private lemma exp_mul_lt_exp_mul {c₁ c₂ r₁ r₂ R : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr : r₂ < r₁)
    (hR : Real.log (c₁ / c₂) / (r₁ - r₂) < R) :
    c₁ * Real.exp (-(r₁ * R)) < c₂ * Real.exp (-(r₂ * R)) := by
  have hmul := mul_lt_mul_of_pos_right
    (exp_ratio_lt_of_coeff hc₁ hc₂ (sub_pos.mpr hr) hR) (Real.exp_pos (-(r₂ * R)))
  rwa [mul_assoc, ← Real.exp_add, show -(r₁ - r₂) * R + -(r₂ * R) = -(r₁ * R) by ring] at hmul
private lemma not_tendsto_inv_smul_of_competitor {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ} {D : Dataset n K} {U : SqMat d} {δ R₀ : ℝ} (hδ : 0 < δ)
    (hR₀ : 0 < R₀) (V : ℝ → SqMat d) (hV : ∀ R ≥ R₀, V R ∈ Metric.closedBall 0 R ∧
      ∀ W : SqMat d, ‖R⁻¹ • W - U‖ < δ → ermRisk E c ℓ D (V R) < ermRisk E c ℓ D W)
    {W_R : ℝ → SqMat d} (hRP : ∀ R > 0, IsRegPathSol E c ℓ D R (W_R R)) :
    ¬ Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_R R) Filter.atTop (nhds U) := by
  intro htend; obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  set R := max R₀ R₁
  have hdist : ‖R⁻¹ • W_R R - U‖ < δ := by simpa [dist_eq_norm] using hR₁ R (le_max_right _ _)
  obtain ⟨hVmem, hVlt⟩ := hV R (le_max_left _ _)
  exact (hVlt (W_R R) hdist).not_ge
    ((isRegPathSol_iff.mp (hRP R (hR₀.trans_le (le_max_left _ _)))).2 (V R) hVmem)

/-! ### 2. Non-Coercive Cyclic Regularization-Path Counterexample -/

private noncomputable def noncoerciveBump (x : ℝ) : ℝ := x ^ 2 * (1 / 4 - x ^ 2) ^ 2 / (1 + x ^ 8)
private noncomputable def noncoerciveLoss (u : ℝ) : ℝ :=
  -30 * (u - 1 / 2) + noncoerciveBump (u - 1 / 2)
private lemma noncoerciveBump_nonneg (x : ℝ) : 0 ≤ noncoerciveBump x :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
private lemma noncoerciveBump_neg (x : ℝ) : noncoerciveBump (-x) = noncoerciveBump x := by
  dsimp only [noncoerciveBump]; ring
private lemma noncoerciveBump_eq_zero_iff_of_abs_lt {x : ℝ} (hx : |x| < 1 / 2) :
    noncoerciveBump x = 0 ↔ x = 0 := by
  dsimp only [noncoerciveBump]
  rw [div_eq_zero_iff, or_iff_left (by positivity : (1 + x ^ 8) ≠ 0), mul_eq_zero, sq_eq_zero_iff,
    sq_eq_zero_iff]
  have hsq : x ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  exact or_iff_left (by linarith)
private lemma noncoerciveBump_half_sub_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    noncoerciveBump (1 / 2 - δ) ≤ δ ^ 2 := by
  dsimp only [noncoerciveBump]; have h1 : (1 / 2 - δ) ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : (1 / 4 - (1 / 2 - δ) ^ 2) ^ 2 ≤ δ ^ 2 := by
    rw [show 1 / 4 - (1 / 2 - δ) ^ 2 = δ * (1 - δ) by ring, mul_pow]
    have hs : (1 - δ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg δ]
  have hnum : (1 / 2 - δ) ^ 2 * (1 / 4 - (1 / 2 - δ) ^ 2) ^ 2 ≤ δ ^ 2 := by
    nlinarith [sq_nonneg (1 / 4 - (1 / 2 - δ) ^ 2), sq_nonneg δ]
  exact (div_le_self (by positivity) (by linarith [pow_nonneg (sq_nonneg (1 / 2 - δ)) 4])).trans
    hnum
private lemma hasDerivAt_noncoerciveBump (x : ℝ) :
    HasDerivAt noncoerciveBump
      (((1 / 8 * x - 2 * x ^ 3 + 6 * x ^ 5) * (1 + x ^ 8) -
        (1 / 16 * x ^ 2 - 1 / 2 * x ^ 4 + x ^ 6) * (8 * x ^ 7)) / (1 + x ^ 8) ^ 2) x := by
  rw [show noncoerciveBump = fun y : ℝ ↦ (1 / 16 * y ^ 2 - 1 / 2 * y ^ 4 + y ^ 6) / (1 + y ^ 8) by
    ext y; dsimp only [noncoerciveBump]; ring]
  have hp : HasDerivAt (fun y : ℝ ↦ 1 / 16 * y ^ 2 - 1 / 2 * y ^ 4 + y ^ 6)
      (1 / 8 * x - 2 * x ^ 3 + 6 * x ^ 5) x :=
    (((hasDerivAt_pow 2 x).const_mul (1 / 16 : ℝ)).congr_deriv (by ring)).sub
      (((hasDerivAt_pow 4 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)) |>.add
      ((hasDerivAt_pow 6 x).congr_deriv (by ring))
  have hq : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 8) (8 * x ^ 7) x :=
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 8 x)).congr_deriv (by ring)
  exact hp.div hq (by positivity)
private lemma abs_pow_le_one_add_pow_eight {k : ℕ} (hk : k ≤ 8) (x : ℝ) :
    |x| ^ k ≤ 1 + x ^ 8 := by
  have h8 : |x| ^ 8 = x ^ 8 := by
    calc |x| ^ 8 = (|x| ^ 2) ^ 4 := by ring
      _ = x ^ 8 := by rw [sq_abs]; ring
  rcases le_or_gt |x| 1 with h | h
  · linarith [pow_le_one₀ (n := k) (abs_nonneg x) h, show 0 ≤ x ^ 8 by positivity]
  · linarith [pow_le_pow_right₀ h.le hk]
private lemma abs_deriv_noncoerciveBump_le (x : ℝ) : |deriv noncoerciveBump x| ≤ 22 := by
  rw [(hasDerivAt_noncoerciveBump x).deriv, abs_div,
    abs_of_pos (by positivity : 0 < (1 + x ^ 8) ^ 2), div_le_iff₀ (by positivity)]
  set D8 : ℝ := 1 + x ^ 8
  have hD8 : 0 < D8 := by dsimp only [D8]; positivity
  have hp1 : |1 / 8 * x - 2 * x ^ 3 + 6 * x ^ 5| ≤ 65 / 8 * D8 := by
    have ha := abs_add_le (1 / 8 * x + -(2 * x ^ 3)) (6 * x ^ 5)
    have hb := abs_add_le (1 / 8 * x) (-(2 * x ^ 3))
    rw [show 1 / 8 * x - 2 * x ^ 3 + 6 * x ^ 5 = 1 / 8 * x + -(2 * x ^ 3) + 6 * x ^ 5 by ring]
    simp only [abs_neg, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at ha hb
    linarith [abs_pow_le_one_add_pow_eight (k := 1) (by omega) x,
      abs_pow_le_one_add_pow_eight (k := 3) (by omega) x,
      abs_pow_le_one_add_pow_eight (k := 5) (by omega) x]
  have hp2 : |1 / 16 * x ^ 2 - 1 / 2 * x ^ 4 + x ^ 6| ≤ 25 / 16 * D8 := by
    have ha := abs_add_le (1 / 16 * x ^ 2 + -(1 / 2 * x ^ 4)) (x ^ 6)
    have hb := abs_add_le (1 / 16 * x ^ 2) (-(1 / 2 * x ^ 4))
    rw [show 1 / 16 * x ^ 2 - 1 / 2 * x ^ 4 + x ^ 6 =
      1 / 16 * x ^ 2 + -(1 / 2 * x ^ 4) + x ^ 6 by ring]
    simp only [abs_neg, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ha hb
    linarith [abs_pow_le_one_add_pow_eight (k := 2) (by omega) x,
      abs_pow_le_one_add_pow_eight (k := 4) (by omega) x,
      abs_pow_le_one_add_pow_eight (k := 6) (by omega) x]
  have hp3 : |8 * x ^ 7| ≤ 8 * D8 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), abs_pow]
    linarith [abs_pow_le_one_add_pow_eight (k := 7) (by omega) x]
  have hsub := abs_add_le ((1 / 8 * x - 2 * x ^ 3 + 6 * x ^ 5) * D8)
    (-((1 / 16 * x ^ 2 - 1 / 2 * x ^ 4 + x ^ 6) * (8 * x ^ 7)))
  rw [sub_eq_add_neg]; refine hsub.trans ?_
  rw [abs_neg, abs_mul, abs_of_pos hD8, abs_mul]
  nlinarith [mul_le_mul hp2 hp3 (abs_nonneg _) (by positivity)]
private lemma contDiff_noncoerciveLoss : ContDiff ℝ 1 noncoerciveLoss := by
  have hbump : ContDiff ℝ 1 noncoerciveBump :=
    (((contDiff_id.pow 2).mul ((contDiff_const.sub (contDiff_id.pow 2)).pow 2)).div
      (contDiff_const.add (contDiff_id.pow 8)) fun _ ↦ by positivity)
  exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).add
    (hbump.comp (contDiff_id.sub contDiff_const))
private lemma deriv_noncoerciveLoss_bounds (u : ℝ) :
    deriv noncoerciveLoss u < 0 ∧ |deriv noncoerciveLoss u| ≤ 52 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -30 * (x - 1 / 2)) (-30) u :=
    (((hasDerivAt_id' u).sub_const (1 / 2 : ℝ)).const_mul (-30 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ noncoerciveBump (x - 1 / 2))
      (deriv noncoerciveBump (u - 1 / 2)) u := by
    have hb := HasDerivAt.comp_sub_const u (1 / 2) (hasDerivAt_noncoerciveBump (u - 1 / 2))
    rwa [(hasDerivAt_noncoerciveBump (u - 1 / 2)).deriv]
  have hd : HasDerivAt noncoerciveLoss (-30 + deriv noncoerciveBump (u - 1 / 2)) u := h1.add h2
  rw [hd.deriv]
  have hb := abs_le.mp (abs_deriv_noncoerciveBump_le (u - 1 / 2))
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
private def cex5Dataset : Dataset 2 3 := ![sample3 3 0 1 2 0, sample3 3 0 1 2 1]
private lemma isRealizable_cex5Dataset : IsRealizable cex5Dataset :=
  isRealizable_iff.mpr fun i ↦ by
    fin_cases i <;> [exact ⟨⟨0, by decide⟩, rfl⟩; exact ⟨⟨1, by decide⟩, rfl⟩]
private lemma cex5_adj_iff (k i j : Fin 3) :
    (tpg cex5Dataset k).Adj i j ↔
      k = 2 ∧ ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2))) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [tpg_adj, cex5Dataset, sample3, Sample.lastToken_def, Sample.lastIdx_def,
      Fin.exists_fin_succ]
private lemma cex5_sameSCC_iff (k i j : Fin 3) :
    SameSCC cex5Dataset k i j ↔ k = 2 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  refine ⟨fun hscc ↦ ?_, ?_⟩
  · obtain ⟨hne, ⟨z, hiz⟩, ⟨w, hjw⟩⟩ := sameSCC_out_edges hscc
    rw [cex5_adj_iff] at hiz hjw
    rcases hiz with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      rcases hjw with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp_all
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact sameSCC_of_adj_symm (by decide)
        ((cex5_adj_iff 2 0 1).mpr (by simp)) ((cex5_adj_iff 2 1 0).mpr (by simp))
    · exact sameSCC_of_adj_symm (by decide)
        ((cex5_adj_iff 2 1 0).mpr (by simp)) ((cex5_adj_iff 2 0 1).mpr (by simp))
private lemma cex5_strictPriority_iff (k i j : Fin 3) :
    StrictPriority cex5Dataset k i j ↔ k = 2 ∧ (i = 0 ∨ i = 1) ∧ j = 2 := by
  rw [strictPriority_iff]; refine ⟨fun ⟨hadj, hback⟩ ↦ ?_, ?_⟩
  · rw [cex5_adj_iff] at hadj
    rcases hadj with ⟨rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩
    · exact (hback (.single ((cex5_adj_iff 2 1 0).mpr (by simp)))).elim
    · simp
    · exact (hback (.single ((cex5_adj_iff 2 0 1).mpr (by simp)))).elim
    · simp
  · have hno2 (u : Fin 3) (hp : Relation.ReflTransGen (tpg cex5Dataset 2).Adj 2 u) : 2 = u := by
      rcases Relation.ReflTransGen.cases_head_iff.mp hp with rfl | ⟨z, h2z, _⟩
      · rfl
      · rw [cex5_adj_iff] at h2z; simp at h2z
    rintro ⟨rfl, rfl | rfl, rfl⟩
    · exact ⟨(cex5_adj_iff 2 0 2).mpr (by simp), fun hp ↦ absurd (hno2 0 hp) (by decide)⟩
    · exact ⟨(cex5_adj_iff 2 1 2).mpr (by simp), fun hp ↦ absurd (hno2 1 hp) (by decide)⟩
private lemma cyclicSubspace_cex5Dataset :
    cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) cex5Dataset =
      ℝ ∙ tokenPairMat (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 2 :=
  cyclicSubspace_eq_span_of_twoCycle 1 cex5_sameSCC_iff
private noncomputable def cex5Wmm : Matrix (Fin 3) (Fin 3) ℝ :=
  (3 : ℝ)⁻¹ • (tokenPairMat (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 2 +
    tokenPairMat (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 2)
private lemma inner_cex5Wmm_left (W : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪cex5Wmm, W⟫_ℝ = (3 : ℝ)⁻¹ * (W 0 2 - W 2 2 + (W 1 2 - W 2 2)) := by
  simp only [cex5Wmm, inner_add_left, inner_smul_left, inner_tokenPairMat_left,
    dotProduct_sub_one_mulVec, RCLike.conj_to_real]
private lemma cex5Wmm_entries :
    cex5Wmm 0 2 = 3⁻¹ ∧ cex5Wmm 1 2 = 3⁻¹ ∧ cex5Wmm 2 2 = -(2 / 3) := by
  simp only [cex5Wmm, tokenPairMat_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.one_apply, smul_eq_mul]; norm_num
private lemma norm_cex5Wmm_sq : ‖cex5Wmm‖ ^ 2 = 2 / 3 := by
  rw [← real_inner_self_eq_norm_sq, inner_cex5Wmm_left, cex5Wmm_entries.1, cex5Wmm_entries.2.1,
    cex5Wmm_entries.2.2]; norm_num
private lemma graphSVMSol_cex5Dataset :
    graphSVMSol (1 : Matrix (Fin 3) (Fin 3) ℝ) cex5Dataset = cex5Wmm := by
  symm
  refine eq_graphSVMSol_of_isGraphSVMSol
    (isGraphSVMSol_iff_forall_norm_sq_le_inner.mpr ⟨?_, ?_⟩)
  · obtain ⟨h0, h1, h2⟩ := cex5Wmm_entries
    refine isGraphSVMFeasible_iff.mpr ⟨fun k i j hscc ↦ ?_, fun k i j hsp ↦ ?_⟩
    · rw [dotProduct_sub_one_mulVec]
      rcases (cex5_sameSCC_iff k i j).mp hscc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> linarith
    · rw [dotProduct_sub_one_mulVec]
      rcases (cex5_strictPriority_iff k i j).mp hsp with ⟨rfl, rfl | rfl, rfl⟩ <;> linarith
  · intro W' hW'; rw [norm_cex5Wmm_sq, inner_cex5Wmm_left]
    have hfeas := (isGraphSVMFeasible_iff.mp hW').2
    have hm0 := hfeas 2 0 2 ((cex5_strictPriority_iff 2 0 2).mpr (by simp))
    have hm1 := hfeas 2 1 2 ((cex5_strictPriority_iff 2 1 2).mpr (by simp))
    rw [dotProduct_sub_one_mulVec] at hm0 hm1; linarith
private lemma cyclicErmRisk_cex5Dataset (W : SqMat 3) :
    cyclicErmRisk (1 : SqMat 3) (stdHead 3) noncoerciveLoss cex5Dataset W =
      noncoerciveBump (Real.exp (W 0 2) / (Real.exp (W 0 2) + Real.exp (W 1 2)) - 1 / 2) := by
  have hc := isAlignedHead_one 3
  have hlp0 : labelPosSet (cex5Dataset 0) = {⟨0, by decide⟩} := by ext t; fin_cases t <;> decide
  have hlp1 : labelPosSet (cex5Dataset 1) = {⟨1, by decide⟩} := by ext t; fin_cases t <;> decide
  have hscc0 : sccPosSet cex5Dataset 0 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    have hl : (cex5Dataset 0).lastToken = 2 := rfl; have hy : (cex5Dataset 0).label = 0 := rfl
    ext t; rw [mem_sccPosSet_iff, hl, hy, cex5_sameSCC_iff]; fin_cases t <;> decide
  have hscc1 : sccPosSet cex5Dataset 1 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    have hl : (cex5Dataset 1).lastToken = 2 := rfl; have hy : (cex5Dataset 1).label = 1 := rfl
    ext t; rw [mem_sccPosSet_iff, hl, hy, cex5_sameSCC_iff]; fin_cases t <;> decide
  have hcyc : cyclicSampleSet cex5Dataset = Finset.univ := by
    ext idx; fin_cases idx
    · refine iff_of_true (mem_cyclicSampleSet.mpr ⟨⟨1, by decide⟩, ?_⟩) (Finset.mem_univ _)
      change ⟨1, by decide⟩ ∈ sccPosSet cex5Dataset 0 \ labelPosSet (cex5Dataset 0)
      rw [hscc0, hlp0]; decide
    · refine iff_of_true (mem_cyclicSampleSet.mpr ⟨⟨0, by decide⟩, ?_⟩) (Finset.mem_univ _)
      change ⟨0, by decide⟩ ∈ sccPosSet cex5Dataset 1 \ labelPosSet (cex5Dataset 1)
      rw [hscc1, hlp1]; decide
  set p : ℝ := Real.exp (W 0 2) / (Real.exp (W 0 2) + Real.exp (W 1 2))
  have hcs0 : cyclicSampleScore (1 : SqMat 3) (stdHead 3) cex5Dataset W 0 = p := by
    rw [hc.cyclicSampleScore_eq_div_sum_exp, hlp0, hscc0, Finset.sum_singleton,
      Finset.sum_pair (by decide), attnLogits_one, attnLogits_one]; rfl
  have hcs1 : cyclicSampleScore (1 : SqMat 3) (stdHead 3) cex5Dataset W 1 = 1 - p := by
    rw [hc.cyclicSampleScore_eq_div_sum_exp, hlp1, hscc1, Finset.sum_singleton,
      Finset.sum_pair (by decide), attnLogits_one, attnLogits_one]
    exact div_add_self_left_sub_one (Real.exp_pos _) (Real.exp_pos _)
  rw [cyclicErmRisk_def, hcyc, Fin.sum_univ_two, hcs0, hcs1]
  simp only [noncoerciveLoss, show 1 - p - 1 / 2 = -(p - 1 / 2) by ring, noncoerciveBump_neg]; ring
private lemma cyclicSolSet_cex5Dataset :
    cyclicSolSet (1 : SqMat 3) (stdHead 3) noncoerciveLoss cex5Dataset = {0} := by
  let E : SqMat 3 := 1; let Mcyc : SqMat 3 := tokenPairMat E 0 1 2
  have hMcyc_entries (α : ℝ) : (α • Mcyc) 0 2 = α ∧ (α • Mcyc) 1 2 = -α := by
    simp [Mcyc, E, tokenPairMat_def, Matrix.vecMulVec_apply]
  have hcyc0 : cyclicErmRisk E (stdHead 3) noncoerciveLoss cex5Dataset 0 = 0 := by
    rw [cyclicErmRisk_cex5Dataset]; simp [noncoerciveBump]; norm_num
  have hcyc_nonneg (W : SqMat 3) : 0 ≤ cyclicErmRisk E (stdHead 3) noncoerciveLoss cex5Dataset W :=
    by rw [cyclicErmRisk_cex5Dataset]; exact noncoerciveBump_nonneg _
  ext W; simp only [mem_cyclicSolSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨hWmem, hWmin⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [cyclicSubspace_cex5Dataset, Submodule.mem_span_singleton] at hWmem; obtain ⟨α, rfl⟩ := hWmem
    have hle := hWmin 0 (Submodule.zero_mem _)
    change cyclicErmRisk E (stdHead 3) noncoerciveLoss cex5Dataset (α • Mcyc) ≤ _ at hle
    have heq0 : cyclicErmRisk E (stdHead 3) noncoerciveLoss cex5Dataset (α • Mcyc) = 0 :=
      le_antisymm (hle.trans_eq hcyc0) (hcyc_nonneg _)
    rw [cyclicErmRisk_cex5Dataset, (hMcyc_entries α).1, (hMcyc_entries α).2] at heq0
    set p : ℝ := Real.exp α / (Real.exp α + Real.exp (-α))
    have hp_Ioo : p ∈ Set.Ioo 0 1 := ⟨div_pos (Real.exp_pos _) (exp2_pos _ _),
      (div_lt_one (exp2_pos _ _)).mpr (by linarith [Real.exp_pos (-α)])⟩
    have hx_eq := (noncoerciveBump_eq_zero_iff_of_abs_lt
      (abs_lt.mpr ⟨by linarith [hp_Ioo.1], by linarith [hp_Ioo.2]⟩)).mp heq0
    have hp_half : p = 1 / 2 := by linarith
    dsimp only [p] at hp_half
    have hexp_eq : Real.exp α = Real.exp (-α) := by
      have hpos : (Real.exp α + Real.exp (-α)) ≠ 0 := (exp2_pos _ _).ne'
      field_simp at hp_half; linarith
    have hα0 : α = 0 := by linarith [Real.exp_injective hexp_eq]
    simp [hα0]
  · rw [h0]; exact ⟨Submodule.zero_mem _, fun W' _ ↦ hcyc0.le.trans (hcyc_nonneg W')⟩
private noncomputable def cex5Competitor (R : ℝ) : SqMat 3 :=
  (9 / 10 * R) • cex5Wmm + (2 / 5 * R) • tokenPairMat (1 : SqMat 3) 0 1 2
private lemma cex5_ermRisk_bounds :
    (∀ {R B : ℝ}, 0 ≤ R → 0 ≤ B → ∀ W : SqMat 3,
      W 0 2 - W 2 2 ≤ 5 / 4 * R + B → W 1 2 - W 2 2 ≤ 5 / 4 * R + B →
      5 * Real.exp (-B) * Real.exp (-(5 / 4 * R)) ≤
        ermRisk (1 : SqMat 3) (stdHead 3) noncoerciveLoss cex5Dataset W) ∧
    (∀ {R : ℝ}, 0 ≤ R → cex5Competitor R ∈ Metric.closedBall 0 R) ∧
    (∀ {R : ℝ}, 1 ≤ R → ermRisk (1 : SqMat 3) (stdHead 3) noncoerciveLoss cex5Dataset
        (cex5Competitor R) ≤ 18 * Real.exp (-(13 / 10 * R))) := by
  let E : SqMat 3 := 1; let c := stdHead 3; let D := cex5Dataset; let ℓ := noncoerciveLoss
  let Mcyc := tokenPairMat E 0 1 2
  have hscores (W : SqMat 3) :
      sampleScore E c W (D 0) =
        Real.exp (W 0 2) / (Real.exp (W 0 2) + Real.exp (W 1 2) + Real.exp (W 2 2)) ∧
      sampleScore E c W (D 1) =
        Real.exp (W 1 2) / (Real.exp (W 0 2) + Real.exp (W 1 2) + Real.exp (W 2 2)) :=
    ⟨sampleScore_sample3_first (by decide) (by decide) W,
     sampleScore_sample3_second (by decide) (by decide) W⟩
  have herm_formula (W : Matrix (Fin 3) (Fin 3) ℝ) :
      2 * ermRisk E c ℓ D W =
        30 * (Real.exp (W 2 2) / (Real.exp (W 0 2) + Real.exp (W 1 2) + Real.exp (W 2 2))) +
          noncoerciveBump (sampleScore E c W (D 0) - 1 / 2) +
          noncoerciveBump (sampleScore E c W (D 1) - 1 / 2) := by
    rw [ermRisk_def, Fin.sum_univ_two]; dsimp only [ℓ, noncoerciveLoss]
    have hsum1 : sampleScore E c W (D 0) + sampleScore E c W (D 1) +
        Real.exp (W 2 2) / (Real.exp (W 0 2) + Real.exp (W 1 2) + Real.exp (W 2 2)) = 1 := by
      rw [(hscores W).1, (hscores W).2]
      have hpos : (Real.exp (W 0 2) + Real.exp (W 1 2) + Real.exp (W 2 2)) ≠ 0 :=
        (exp3_pos _ _ _).ne'
      field_simp
    linarith
  refine ⟨fun {R B} hR hB W hd0 hd1 ↦ ?_, fun {R} hR ↦ ?_, fun {R} hR ↦ ?_⟩
  · have hden : Real.exp (W 0 2 - W 2 2) + Real.exp (W 1 2 - W 2 2) + 1 ≤
        3 * Real.exp (5 / 4 * R + B) := by
      linarith [Real.exp_le_exp.mpr hd0, Real.exp_le_exp.mpr hd1,
        Real.one_le_exp (by positivity : 0 ≤ 5 / 4 * R + B)]
    have hinv := inv_anti₀ (add_pos (exp2_pos _ _) zero_lt_one) hden
    have halg : 5 * Real.exp (-B) * Real.exp (-(5 / 4 * R)) =
        15 * (3 * Real.exp (5 / 4 * R + B))⁻¹ := by
      rw [mul_inv, ← Real.exp_neg, show 5 * Real.exp (-B) * Real.exp (-(5 / 4 * R)) =
        5 * (Real.exp (-B) * Real.exp (-(5 / 4 * R))) by ring, ← Real.exp_add,
        show -B + -(5 / 4 * R) = -(5 / 4 * R + B) by ring]; ring
    have hf := herm_formula W; rw [exp_div_three_last_eq] at hf
    change _ ≤ ermRisk E c ℓ D W
    linarith [noncoerciveBump_nonneg (sampleScore E c W (D 0) - 1 / 2),
      noncoerciveBump_nonneg (sampleScore E c W (D 1) - 1 / 2)]
  · have horth : ⟪cex5Wmm, Mcyc⟫_ℝ = 0 := by
      rw [real_inner_comm, ← graphSVMSol_cex5Dataset]
      exact inner_graphSVMSol_eq_zero_of_mem_cyclicSubspace
        (by rw [cyclicSubspace_cex5Dataset]; exact Submodule.mem_span_singleton_self _)
    have hsq : ‖cex5Competitor R‖ ^ 2 ≤ R ^ 2 := by
      change ‖(9 / 10 * R) • cex5Wmm + (2 / 5 * R) • Mcyc‖ ^ 2 ≤ R ^ 2
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero,
        mul_zero, add_zero, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, norm_cex5Wmm_sq,
        norm_tokenPairMat_one_sq (d := 3) (by decide) 2]
      nlinarith [sq_nonneg R]
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (cex5Competitor R)]
  · have hVE : (cex5Competitor R) 0 2 = 7 / 10 * R ∧ (cex5Competitor R) 1 2 = -(1 / 10 * R) ∧
        (cex5Competitor R) 2 2 = -(3 / 5 * R) := by
      simp only [cex5Competitor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        cex5Wmm_entries.1, cex5Wmm_entries.2.1, cex5Wmm_entries.2.2, tokenPairMat_def,
        Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.one_apply]
      norm_num; constructor <;> [ring; constructor <;> ring]
    set Z : ℝ := Real.exp ((cex5Competitor R) 0 2) + Real.exp ((cex5Competitor R) 1 2) +
      Real.exp ((cex5Competitor R) 2 2)
    have hZ_pos : 0 < Z := exp3_pos _ _ _
    have hZ_ge : Real.exp ((cex5Competitor R) 0 2) ≤ Z := by
      dsimp only [Z]
      linarith [Real.exp_pos ((cex5Competitor R) 1 2), Real.exp_pos ((cex5Competitor R) 2 2)]
    have hp2_le : Real.exp ((cex5Competitor R) 2 2) / Z ≤ Real.exp (-(13 / 10 * R)) :=
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ_ge).trans_eq
        (by rw [← Real.exp_sub, hVE.2.2, hVE.1]; congr 1; ring)
    have hs1_le : sampleScore E c (cex5Competitor R) (D 1) ≤ Real.exp (-(4 / 5 * R)) := by
      rw [(hscores (cex5Competitor R)).2]
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ_ge).trans_eq
        (by rw [← Real.exp_sub, hVE.2.1, hVE.1]; congr 1; ring)
    have hexp13_le : Real.exp (-(13 / 10 * R)) ≤ Real.exp (-(4 / 5 * R)) :=
      Real.exp_le_exp.mpr (by linarith)
    set δ₀ : ℝ := 1 - sampleScore E c (cex5Competitor R) (D 0)
    have hδ₀_eq : δ₀ = sampleScore E c (cex5Competitor R) (D 1) +
        Real.exp ((cex5Competitor R) 2 2) / Z := by
      dsimp only [δ₀]; rw [(hscores (cex5Competitor R)).1, (hscores (cex5Competitor R)).2]
      have hpos : Z ≠ 0 := hZ_pos.ne'
      change 1 - _ / Z = _ / Z + _ / Z; field_simp; dsimp only [Z]; ring
    have hs1_nonneg : 0 ≤ sampleScore E c (cex5Competitor R) (D 1) := by
      rw [(hscores (cex5Competitor R)).2]; exact (div_pos (Real.exp_pos _) hZ_pos).le
    have hδ₀_nonneg : 0 ≤ δ₀ := by
      rw [hδ₀_eq]; exact add_nonneg hs1_nonneg (div_pos (Real.exp_pos _) hZ_pos).le
    have hδ₀_le_one : δ₀ ≤ 1 := by
      dsimp only [δ₀]; rw [(hscores (cex5Competitor R)).1]
      linarith [(div_pos (Real.exp_pos ((cex5Competitor R) 0 2)) hZ_pos).le]
    have hδ₀_le : δ₀ ≤ 2 * Real.exp (-(4 / 5 * R)) := by rw [hδ₀_eq]; linarith
    have hs1_le_one : sampleScore E c (cex5Competitor R) (D 1) ≤ 1 :=
      hs1_le.trans (Real.exp_le_one_iff.mpr (by linarith))
    have hg0 : noncoerciveBump (sampleScore E c (cex5Competitor R) (D 0) - 1 / 2) ≤
        4 * Real.exp (-(8 / 5 * R)) := by
      rw [show sampleScore E c (cex5Competitor R) (D 0) - 1 / 2 = 1 / 2 - δ₀ by
        dsimp only [δ₀]; ring]
      refine (noncoerciveBump_half_sub_le hδ₀_nonneg hδ₀_le_one).trans
        ((pow_le_pow_left₀ hδ₀_nonneg hδ₀_le 2).trans_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul]; congr 1 <;> [norm_num; (congr 1; ring)]
    have hg1 : noncoerciveBump (sampleScore E c (cex5Competitor R) (D 1) - 1 / 2) ≤
        Real.exp (-(8 / 5 * R)) := by
      rw [show sampleScore E c (cex5Competitor R) (D 1) - 1 / 2 =
          -(1 / 2 - sampleScore E c (cex5Competitor R) (D 1)) by ring, noncoerciveBump_neg]
      refine (noncoerciveBump_half_sub_le hs1_nonneg hs1_le_one).trans
        ((pow_le_pow_left₀ hs1_nonneg hs1_le 2).trans_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp16_le : Real.exp (-(8 / 5 * R)) ≤ Real.exp (-(13 / 10 * R)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc ermRisk E c ℓ D (cex5Competitor R)
        = 15 * (Real.exp ((cex5Competitor R) 2 2) / Z) +
            (1 / 2) * (noncoerciveBump (sampleScore E c (cex5Competitor R) (D 0) - 1 / 2) +
              noncoerciveBump (sampleScore E c (cex5Competitor R) (D 1) - 1 / 2)) := by
          have hf := herm_formula (cex5Competitor R); dsimp only [Z]; linarith
      _ ≤ 15 * Real.exp (-(13 / 10 * R)) +
            (1 / 2) * (4 * Real.exp (-(8 / 5 * R)) + Real.exp (-(8 / 5 * R))) := by gcongr
      _ ≤ 18 * Real.exp (-(13 / 10 * R)) := by linarith [Real.exp_pos (-(13 / 10 * R))]

/-- Aligned, realizable cyclic dataset (`n = 2, K = 3, d = 3`) with `graphSVMSol E D ≠ 0` and
smooth bounded-derivative loss satisfying `∀ u, deriv ℓ u < 0` and singleton bounded
`cyclicSolSet E c ℓ D = {0}`, yet lacking an asymptotic coercivity gap on `cyclicSubspace E D`,
causing `‖(cyclicSubspace E D).starProjection (W_R R)‖ → ∞` and refuting both cyclic-component
and global directional convergence along every regularization-path minimizer family. -/
theorem counterexample_noncoercive_cyclic_reg_path :
    ∃ (E : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → Fin 3 → ℝ) (D : Dataset 2 3) (ℓ : ℝ → ℝ),
      IsAlignedHead E c ∧ IsRealizable D ∧ graphSVMSol E D ≠ 0 ∧ ContDiff ℝ 1 ℓ ∧
      StrictAnti ℓ ∧ (∀ u, deriv ℓ u < 0) ∧ (∃ M, ∀ u, |deriv ℓ u| ≤ M) ∧
      cyclicSolSet E c ℓ D = {0} ∧ (cyclicSolSet E c ℓ D).Nonempty ∧
      Bornology.IsBounded (cyclicSolSet E c ℓ D) ∧
      ∀ W_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ R > 0, IsRegPathSol E c ℓ D R (W_R R)) →
        Filter.Tendsto (fun R : ℝ ↦ ‖(cyclicSubspace E D).starProjection (W_R R)‖)
          Filter.atTop Filter.atTop ∧
        ¬ Filter.Tendsto (fun R : ℝ ↦
          Metric.infDist ((cyclicSubspace E D).starProjection (W_R R)) (cyclicSolSet E c ℓ D))
          Filter.atTop (nhds 0) ∧
        ¬ Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_R R) Filter.atTop
          (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D)) := by
  let E : SqMat 3 := 1; let c := stdHead 3; let D := cex5Dataset; let ℓ := noncoerciveLoss
  have hWmm_eq : graphSVMSol E D = cex5Wmm := graphSVMSol_cex5Dataset
  have hWmm_norm : ‖graphSVMSol E D‖ = Real.sqrt (2 / 3) := by
    rw [hWmm_eq, ← Real.sqrt_sq (norm_nonneg _), norm_cex5Wmm_sq]
  have hWmm_ne : graphSVMSol E D ≠ 0 := fun h0 ↦ by
    have hsq := norm_cex5Wmm_sq; rw [← hWmm_eq, h0, norm_zero] at hsq; norm_num at hsq
  have hℓ_neg : ∀ u, deriv ℓ u < 0 := fun u ↦ (deriv_noncoerciveLoss_bounds u).1
  have hcyc_sol := cyclicSolSet_cex5Dataset
  obtain ⟨herm_low, hV_ball, hV_risk⟩ := cex5_ermRisk_bounds
  let Mcyc : SqMat 3 := tokenPairMat E 0 1 2
  have hMcyc_mem : Mcyc ∈ cyclicSubspace E D :=
    cyclicSubspace_cex5Dataset ▸ Submodule.mem_span_singleton_self _
  refine ⟨E, c, D, ℓ, isAlignedHead_one 3, isRealizable_cex5Dataset, hWmm_ne,
    contDiff_noncoerciveLoss, strictAnti_of_deriv_neg hℓ_neg, hℓ_neg,
    ⟨52, fun u ↦ (deriv_noncoerciveLoss_bounds u).2⟩, hcyc_sol,
    by rw [hcyc_sol]; exact Set.singleton_nonempty 0,
    by rw [hcyc_sol]; exact Bornology.isBounded_singleton, fun W_R hRP ↦ ?_⟩
  have hnorm_atTop : Filter.Tendsto
      (fun R : ℝ ↦ ‖(cyclicSubspace E D).starProjection (W_R R)‖) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro B₀
    let B : ℝ := max 0 B₀; let R_thr : ℝ := Real.log (18 / (5 * Real.exp (-B))) / (13 / 10 - 5 / 4)
    refine Filter.eventually_atTop.mpr ⟨max 1 R_thr + 1, fun R hR ↦ (le_max_right 0 B₀).trans ?_⟩
    have hR1 : 1 ≤ R := by linarith [le_max_left (1 : ℝ) R_thr]
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    by_contra hnot_gt; push Not at hnot_gt
    set P : SqMat 3 := (cyclicSubspace E D).starProjection (W_R R)
    have hW_norm : ‖W_R R‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (isRegPathSol_iff.mp (hRP R hR_pos)).1
    have hcs_sum : (W_R R 0 2 - W_R R 2 2) + (W_R R 1 2 - W_R R 2 2) ≤ 5 / 2 * R := by
      have hin := real_inner_le_norm cex5Wmm (W_R R)
      rw [inner_cex5Wmm_left, ← hWmm_eq, hWmm_norm] at hin
      nlinarith [sqrt_lt (x := 2 / 3) (b := 5 / 6) (by norm_num) (by norm_num) (by norm_num),
        Real.sqrt_nonneg (2 / 3)]
    have habs_diff : |W_R R 0 2 - W_R R 1 2| ≤ 2 * B := by
      have h0 := (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal (W_R R)) Mcyc hMcyc_mem
      rw [inner_sub_right, sub_eq_zero] at h0
      rw [show W_R R 0 2 - W_R R 1 2 = ⟪Mcyc, P⟫_ℝ by
        rw [← h0, inner_tokenPairMat_left, dotProduct_sub_one_mulVec]]
      refine (abs_real_inner_le_norm Mcyc P).trans ?_
      rw [norm_tokenPairMat_one (d := 3) (by decide) 2]
      nlinarith [(sqrt_lt (x := 2) (b := 2) (by norm_num) (by norm_num) (by norm_num)).le,
        norm_nonneg P]
    have hlow := herm_low hR_pos.le (le_max_left 0 B₀) (W_R R)
      (by linarith [(abs_le.mp habs_diff).2]) (by linarith [(abs_le.mp habs_diff).1])
    have hR_log : R_thr < R := by linarith [le_max_right (1 : ℝ) R_thr]
    have hlt := exp_mul_lt_exp_mul (c₁ := 18) (c₂ := 5 * Real.exp (-B))
      (r₁ := 13 / 10) (r₂ := 5 / 4) (by norm_num) (mul_pos (by norm_num) (Real.exp_pos _))
      (by norm_num) hR_log
    have hopt := (isRegPathSol_iff.mp (hRP R hR_pos)).2 (cex5Competitor R) (hV_ball hR_pos.le)
    linarith [hV_risk hR1]
  refine ⟨hnorm_atTop, ?_, ?_⟩
  · intro hinf; rw [hcyc_sol] at hinf; simp_rw [Metric.infDist_singleton, dist_zero_right] at hinf
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hinf).2 1 zero_lt_one)
    obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hnorm_atTop 2)
    linarith [hR₁ (max R₁ R₂) (le_max_left _ _), hR₂ (max R₁ R₂) (le_max_right _ _)]
  · set U : SqMat 3 := (‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D
    have hU_lt : U 0 2 - U 2 2 < 123 / 100 ∧ U 1 2 - U 2 2 < 123 / 100 := by
      have hinv : (Real.sqrt (2 / 3))⁻¹ < 123 / 100 :=
        inv_sqrt_lt (by norm_num) (by norm_num) (by norm_num)
      have hU_eq : U = (Real.sqrt (2 / 3))⁻¹ • cex5Wmm := by
        change (‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D = _; rw [hWmm_norm, hWmm_eq]
      have hd0 : U 0 2 - U 2 2 = (Real.sqrt (2 / 3))⁻¹ := by
        rw [hU_eq]; simp [cex5Wmm_entries.1, cex5Wmm_entries.2.2]; ring
      have hd1 : U 1 2 - U 2 2 = (Real.sqrt (2 / 3))⁻¹ := by
        rw [hU_eq]; simp [cex5Wmm_entries.2.1, cex5Wmm_entries.2.2]; ring
      exact ⟨hd0 ▸ hinv, hd1 ▸ hinv⟩
    let R_thr : ℝ := Real.log (18 / 5) / (13 / 10 - 5 / 4); let R₀ : ℝ := max 1 R_thr + 1
    have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
    refine not_tendsto_inv_smul_of_competitor (δ := 1 / 100) (R₀ := R₀) (by norm_num) hR₀_pos
      cex5Competitor (fun R hR ↦ ⟨hV_ball (hR₀_pos.trans_le hR).le, fun W hdist ↦ ?_⟩) hRP
    have hR1 : 1 ≤ R := by dsimp only [R₀] at hR; linarith [le_max_left (1 : ℝ) R_thr]
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    obtain ⟨_, hd0_hi⟩ := entry_diff_bounds hR_pos hdist 0 2 2
    obtain ⟨_, hd1_hi⟩ := entry_diff_bounds hR_pos hdist 1 2 2
    have hlow := herm_low hR_pos.le le_rfl W (by rw [add_zero]; nlinarith [hU_lt.1])
      (by rw [add_zero]; nlinarith [hU_lt.2])
    rw [neg_zero, Real.exp_zero, mul_one] at hlow
    have hR_log : R_thr < R := by dsimp only [R₀] at hR; linarith [le_max_right (1 : ℝ) R_thr]
    have hlt := exp_mul_lt_exp_mul (c₁ := 18) (c₂ := 5) (r₁ := 13 / 10) (r₂ := 5 / 4)
      (by norm_num) (by norm_num) (by norm_num) hR_log
    linarith [hV_risk hR1]

end Papers.arxiv_2403_08081
