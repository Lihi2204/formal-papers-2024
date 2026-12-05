module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.DFOBatchTrace
public import Papers.arxiv_2405_16126.LowerBoundsCC
public import Papers.arxiv_2405_16126.LowerBoundsSCSC
public import Papers.arxiv_2405_16126.LowerBoundsSCSCRounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core SCSC Row-Split Instance and Batch DFO Frontier Lemmas (Appendix F.1)

Core formalization extracted from Appendix F.1 (`main.tex`, `arXiv:2405.16126`, lines 1716–1765):
- Row-split SCSC instance `scscCommObj` with
  $L$-smoothness ($L \ge \mu + \sqrt{n}\delta / 2$), $\mu$-SCSC average, and $\delta$-mean-squared
  similarity (`IsMeanSquaredSimilar`).
- Prefix-adapted randomized batch DFO frontier (`scscFrontierAt`, `scscFrontier`),
  `lem_lower_scsc_000` ($\mathbb{E}[\mathrm{frontier}] \le 2V/n$), and `lem_lower_scsc_001`
  (general and exact Appendix F exponent for $\delta \ge \sqrt{n}\mu$).
- Shared helper lemmas (`scscCommMat_adj`, `sum_norm_sub_avg_sq_le`, `log_16_inv_ge_16`,
  `ceil_sub_one_bounds`, `exp_neg_mul_gt_two_eps`) used in `LowerBoundsSCSCComm`.

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 6–7): 0-indexed clients
$i \ge 1$ ($i > 2$ omitted $i = 2$), cyclic row-split for $n \ge 3$,
$L \ge \mu + \sqrt{n}\delta / 2$, `IsMeanSquaredSimilar`, and $\delta \ge \sqrt{n}\mu$
($\alpha \le 16$).
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Row-Split SCSC Instance (`\label{eq121-badfi}` & `\label{eq120-badf}`) -/

section RowSplitInstance

/-- Client index owning row `j` in the `(n - 1)`-client row-split SCSC construction (`n ≥ 3`):
`rowOwner j = 1 + (j mod (n - 1)) ∈ {1, ..., n - 1}`. -/
def scscRowOwner {n : ℕ} (hn : 3 ≤ n) (j : ℕ) : Fin n :=
  ⟨1 + j % (n - 1), by have := Nat.mod_lt j (by omega : 0 < n - 1); omega⟩
/-- Every row is owned by a client (`≠ 0`), never by the server. -/
theorem scscRowOwner_ne_zero {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    scscRowOwner hn j ≠ ⟨0, by omega⟩ := fun h ↦ by
  have := congrArg Fin.val h; dsimp [scscRowOwner] at this; omega
/-- Consecutive rows are owned by distinct clients whenever `n ≥ 3`. -/
theorem scscRowOwner_succ_ne {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    scscRowOwner hn (j + 1) ≠ scscRowOwner hn j := by
  intro h; have hv := congrArg Fin.val h; dsimp [scscRowOwner] at hv
  set m := n - 1; have hmod : (j + 1) % m = j % m := by omega
  have hlt : j % m < m := Nat.mod_lt j (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)] at hmod
  by_cases htop : j % m + 1 < m
  · rw [Nat.mod_eq_of_lt htop] at hmod; omega
  · rw [show j % m + 1 = m by omega, Nat.mod_self] at hmod; omega

/-- Row-ownership predicate for client `i` (`False` for server `i = 0`). -/
abbrev scscCommPred {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : ℕ) : Prop := scscRowOwner hn j = i
/-- Matrix operator $(\sqrt{n}\delta / 4) A_i$ for node `i` (`0` on server `i = 0`). -/
noncomputable def scscCommMat {n : ℕ} (hn : 3 ≤ n) (d : ℕ) (δ : ℝ) (i : Fin n) :
    Vec d →L[ℝ] Vec d := (Real.sqrt n * δ / 4) • maskedUpperBidiag (scscCommPred hn i) d
/-- Adjoint matrix operator $(\sqrt{n}\delta / 4) A_i^\top$ for node `i`. -/
noncomputable def scscCommMatT {n : ℕ} (hn : 3 ≤ n) (d : ℕ) (δ : ℝ) (i : Fin n) :
    Vec d →L[ℝ] Vec d := (Real.sqrt n * δ / 4) • maskedLowerBidiag (scscCommPred hn i) d
/-- Linear $e_0$-weight for node `i`: $n b_0$ on server `i = 0`, and `0` on clients `i ≥ 1`. -/
noncomputable def scscCommLin {n : ℕ} (hn : 3 ≤ n) (b₀ : ℝ) (i : Fin n) : ℝ :=
  if i = ⟨0, by omega⟩ then (n : ℝ) * b₀ else 0
/-- Local SCSC objective `f_i` for the repaired row-split instance. -/
noncomputable def scscCommObj {n : ℕ} (hn : 3 ≤ n) (d : ℕ) (μ δ b₀ : ℝ) (i : Fin n) :
    SaddleSpace (Vec d) (Vec d) → ℝ :=
  quadBilinearObj (scscCommMat hn d δ i) μ (scscCommLin hn b₀ i)

/-- Adjointness of `scscCommMat` and `scscCommMatT` under the standard inner product
on `Vec d`. -/
theorem scscCommMat_adj {n d : ℕ} (hn : 3 ≤ n) (δ : ℝ) (i : Fin n) (x y : Vec d) :
    inner ℝ x (scscCommMat hn d δ i y) = inner ℝ (scscCommMatT hn d δ i x) y := by
  simp only [scscCommMat, scscCommMatT, smul_apply, inner_smul_right, inner_smul_left, conj_trivial]
  rw [inner_maskedUpperBidiag]

/-- Exact average objective of `scscCommObj`:
$f(x, y) = \frac{\delta}{4\sqrt{n}} \langle x, A y \rangle + \frac{\mu}{2}\|x\|^2
  - \frac{\mu}{2}\|y\|^2 + b_0 \langle e_0, y \rangle$. -/
theorem avgObjective_scscCommObj {n d : ℕ} (hn : 3 ≤ n) (μ δ b₀ : ℝ) :
    avgObjective (scscCommObj hn d μ δ b₀) =
      quadBilinearObj ((δ / (4 * Real.sqrt n)) • upperBidiagCLM d) μ b₀ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hsum_mat : ∀ y : Vec d, ∑ i : Fin n, scscCommMat hn d δ i y =
      (Real.sqrt n * δ / 4) • upperBidiagCLM d y := fun y ↦
    WithLp.ofLp_injective 2 <| funext fun j ↦ by
      rw [show (∑ i : Fin n, scscCommMat hn d δ i y).ofLp j =
        ∑ i : Fin n, (scscCommMat hn d δ i y).ofLp j by simp]
      simp only [scscCommMat, smul_apply, PiLp.smul_apply, smul_eq_mul, maskedUpperBidiag_apply,
        coordMask_apply, upperBidiagCLM_apply]
      rw [Finset.sum_eq_single_of_mem (scscRowOwner hn j.val) (Finset.mem_univ _)]
      · simp [scscCommPred]
      · intro i _ hi; simp [scscCommPred, Ne.symm hi]
  have hsum_lin : ∑ i : Fin n, scscCommLin hn b₀ i = (n : ℝ) * b₀ := by
    unfold scscCommLin
    rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]; · simp
    · intro i _ hi; simp [hi]
  have hscale : (n : ℝ)⁻¹ * (Real.sqrt n * δ / 4) = δ / (4 * Real.sqrt n) := by
    field_simp [hnR.ne', hsn.ne']; rw [Real.sq_sqrt hnR.le]
  funext z; rw [avgObjective_def, quadBilinearObj_def]
  simp only [scscCommObj, quadBilinearObj_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← inner_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum_mat, hsum_lin, smul_apply, inner_smul_right]
  rw [mul_add, mul_sub, mul_add, ← mul_assoc, hscale]
  linear_combination (μ / 2 * ‖z.fst‖ ^ 2 - μ / 2 * ‖z.snd‖ ^ 2 +
    b₀ * inner ℝ (stdBasis0 d) z.snd) * inv_mul_cancel₀ hnR.ne'

/-- Sum of squared norms after centering by the empirical average is at most the uncentered
sum of squared norms. -/
theorem sum_norm_sub_avg_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) (v : Fin n → E) :
    ∑ i : Fin n, ‖v i - ((n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖ ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := by
  set avg : E := (n : ℝ)⁻¹ • ∑ k : Fin n, v k; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_v : ∑ i : Fin n, v i = (n : ℝ) • avg := by
    simp only [avg, smul_smul, mul_inv_cancel₀ hnR.ne', one_smul]
  have hexp : ∑ i : Fin n, ‖v i - avg‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 - (n : ℝ) * ‖avg‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, hsum_v, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hexp]; nlinarith [sq_nonneg ‖avg‖]

private theorem sum_coordMask_rowOwner_sq {n d : ℕ} (hn : 3 ≤ n) (u : Vec d) :
    ∑ i : Fin n, ‖coordMask (scscCommPred hn i) d u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, coordMask_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (scscRowOwner hn j.val) (Finset.mem_univ _)]
  · simp [scscCommPred]
  · intro i _ hi; simp [scscCommPred, Ne.symm hi]

/-- Smoothness, convex-concavity, SCSC, and $\delta$-mean-squared similarity of `scscCommObj`. -/
theorem scscCommObj_assumptions {n d : ℕ} (hn : 3 ≤ n) {μ δ L b₀ : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hL : μ + Real.sqrt n * δ / 2 ≤ L) :
    let f := scscCommObj hn d μ δ b₀
    (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
    (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
    IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
    IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f i)) δ := by
  intro f; have hn0 : 0 < n := (by omega); have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hcoeff_nn : 0 ≤ Real.sqrt n * δ / 4 := by positivity
  have havg := avgObjective_scscCommObj hn μ δ b₀ (d := d)
  refine ⟨fun i ↦ isSmoothOp_quadBilinear (scscCommMat_adj hn δ i) hμ.le
      (C := Real.sqrt n * δ / 2) (by positivity) (by linarith)
      (fun y ↦ by rw [scscCommMat, smul_apply, norm_smul, Real.norm_of_nonneg hcoeff_nn]
                  linarith [mul_le_mul_of_nonneg_left
                    (norm_maskedUpperBidiag_le (p := scscCommPred hn i) y) hcoeff_nn])
      (fun x ↦ by rw [scscCommMatT, smul_apply, norm_smul, Real.norm_of_nonneg hcoeff_nn]
                  linarith [mul_le_mul_of_nonneg_left
                    (norm_maskedLowerBidiag_le (p := scscCommPred hn i) x) hcoeff_nn]),
    fun i ↦
      (isStronglyConvexConcave_quadBilinear (scscCommMat_adj hn δ i) μ _).isConvexConcave hμ.le,
    by rw [havg]; exact isStronglyConvexConcave_quadBilinear (inner_smul_upperBidiagCLM _) μ b₀, ?_⟩
  intro z₁ z₂
  let v : Fin n → SaddleSpace (Vec d) (Vec d) := fun i ↦
    mkZ (scscCommMat hn d δ i (z₁.snd - z₂.snd)) (-(scscCommMatT hn d δ i (z₁.fst - z₂.fst)))
  have hdiff_i : ∀ i : Fin n,
      canonicalSaddleOp (f i) z₁ - canonicalSaddleOp (f i) z₂ = v i + μ • (z₁ - z₂) :=
    fun i ↦ canonicalSaddleOp_quadBilinear_sub (scscCommMat_adj hn δ i) μ _ z₁ z₂
  have hcenter : ∀ i : Fin n,
      (canonicalSaddleOp (f i) z₁ - avgOp (fun k ↦ canonicalSaddleOp (f k)) z₁) -
      (canonicalSaddleOp (f i) z₂ - avgOp (fun k ↦ canonicalSaddleOp (f k)) z₂) =
      v i - ((n : ℝ)⁻¹ • ∑ k : Fin n, v k) := fun i ↦ by
    have havg_diff : avgOp (fun k ↦ canonicalSaddleOp (f k)) z₁ -
        avgOp (fun k ↦ canonicalSaddleOp (f k)) z₂ =
        ((n : ℝ)⁻¹ • ∑ k : Fin n, v k) + μ • (z₁ - z₂) := by
      rw [avgOp_def, avgOp_def, ← smul_sub, ← Finset.sum_sub_distrib]; simp_rw [hdiff_i]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnR.ne', one_smul]
    calc (canonicalSaddleOp (f i) z₁ - avgOp (fun k ↦ canonicalSaddleOp (f k)) z₁) -
          (canonicalSaddleOp (f i) z₂ - avgOp (fun k ↦ canonicalSaddleOp (f k)) z₂)
        = (canonicalSaddleOp (f i) z₁ - canonicalSaddleOp (f i) z₂) -
          (avgOp (fun k ↦ canonicalSaddleOp (f k)) z₁ -
            avgOp (fun k ↦ canonicalSaddleOp (f k)) z₂) := by abel
      _ = v i - ((n : ℝ)⁻¹ • ∑ k : Fin n, v k) := by rw [hdiff_i, havg_diff]; abel
  simp_rw [hcenter]
  have hsum_v : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ ((n : ℝ) * δ ^ 2 / 4) * ‖z₁ - z₂‖ ^ 2 := by
    have hv_sq : ∀ i : Fin n, ‖v i‖ ^ 2 = (Real.sqrt n * δ / 4) ^ 2 *
        (‖coordMask (scscCommPred hn i) d (upperBidiagMul (z₁.snd - z₂.snd))‖ ^ 2 +
         ‖lowerBidiagMul (coordMask (scscCommPred hn i) d (z₁.fst - z₂.fst))‖ ^ 2) := fun i ↦ by
      simp only [v, norm_mkZ_sq, norm_neg, scscCommMat, scscCommMatT, smul_apply,
        maskedUpperBidiag_apply, maskedLowerBidiag_apply, norm_smul,
        Real.norm_of_nonneg hcoeff_nn, mul_pow]; ring
    simp_rw [hv_sq, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n,
        ‖coordMask (scscCommPred hn i) d (upperBidiagMul (z₁.snd - z₂.snd))‖ ^ 2 ≤
        4 * ‖z₁.snd - z₂.snd‖ ^ 2 := by
      rw [sum_coordMask_rowOwner_sq hn]
      nlinarith [norm_upperBidiagMul_le (z₁.snd - z₂.snd),
        norm_nonneg (upperBidiagMul (z₁.snd - z₂.snd))]
    have h2 : ∑ i : Fin n,
        ‖lowerBidiagMul (coordMask (scscCommPred hn i) d (z₁.fst - z₂.fst))‖ ^ 2 ≤
        4 * ‖z₁.fst - z₂.fst‖ ^ 2 :=
      calc ∑ i : Fin n, ‖lowerBidiagMul (coordMask (scscCommPred hn i) d (z₁.fst - z₂.fst))‖ ^ 2
          ≤ ∑ i : Fin n, 4 * ‖coordMask (scscCommPred hn i) d (z₁.fst - z₂.fst)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              nlinarith [norm_lowerBidiagMul_le (coordMask (scscCommPred hn i) d (z₁.fst - z₂.fst)),
                norm_nonneg (lowerBidiagMul (coordMask (scscCommPred hn i) d (z₁.fst - z₂.fst)))]
        _ = 4 * ‖z₁.fst - z₂.fst‖ ^ 2 := by rw [← Finset.mul_sum, sum_coordMask_rowOwner_sq hn]
    have hcoef : (Real.sqrt n * δ / 4) ^ 2 * 4 = (n : ℝ) * δ ^ 2 / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hnR.le]; ring
    rw [norm_sq_eq (z₁ - z₂)]
    calc (Real.sqrt n * δ / 4) ^ 2 * _
        ≤ (Real.sqrt n * δ / 4) ^ 2 * (4 * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = ((n : ℝ) * δ ^ 2 / 4) * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
          rw [← mul_assoc, hcoef]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - (n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ ^ 2
      ≤ (n : ℝ)⁻¹ * (((n : ℝ) * δ ^ 2 / 4) * ‖z₁ - z₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans (sum_norm_sub_avg_sq_le hn0 v) hsum_v)
          (inv_nonneg.mpr hnR.le)
    _ = (δ ^ 2 / 4) * ‖z₁ - z₂‖ ^ 2 := by field_simp [hnR.ne']
    _ ≤ δ ^ 2 * ‖z₁ - z₂‖ ^ 2 := by nlinarith [sq_nonneg δ, sq_nonneg ‖z₁ - z₂‖]

end RowSplitInstance

/-! ### Part 1: Randomized Batch DFO Frontier & Theorem `\label{thm:lowerboundVG1scsc}` -/

section BatchDFOAndVG1

private theorem filter_fin_lt_succ {R r : ℕ} (hlt : r < R) :
    Finset.univ.filter (fun k : Fin R ↦ k.val < r + 1) =
      insert ⟨r, hlt⟩ (Finset.univ.filter (fun k : Fin R ↦ k.val < r)) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  refine ⟨fun hk ↦ ?_, ?_⟩
  · by_cases he : k.val = r
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (by omega)
  · rintro (rfl | hk); · dsimp; omega
    · omega

/-- Prefix-adapted coordinate frontier after `r ≤ R` uniform batch communication rounds on the
row-split SCSC instance: advances by `+1` whenever `scscRowOwner hn m ∈ (ω ⟨r, hr⟩).val`. -/
def scscFrontierAt {n R : ℕ} (hn : 3 ≤ n) (bs : Fin R → ℕ)
    (ω : BatchDFOOutcome (by omega : 0 < n) bs) : (r : ℕ) → r ≤ R → ℕ
  | 0, _ => 0
  | r + 1, hr =>
    let m := scscFrontierAt hn bs ω r (Nat.le_of_succ_le hr)
    m + if scscRowOwner hn m ∈ (ω ⟨r, hr⟩).val then 1 else 0
/-- Final coordinate frontier after all `R` rounds. -/
def scscFrontier {n R : ℕ} (hn : 3 ≤ n) (bs : Fin R → ℕ)
    (ω : BatchDFOOutcome (by omega : 0 < n) bs) : ℕ := scscFrontierAt hn bs ω R le_rfl

private theorem scscFrontierAt_prefix {n R : ℕ} (hn : 3 ≤ n) (bs : Fin R → ℕ)
    (ω₁ ω₂ : BatchDFOOutcome (by omega : 0 < n) bs) (r : ℕ) (hr : r ≤ R)
    (hpre : ∀ j : Fin R, j.val < r → ω₁ j = ω₂ j) :
    scscFrontierAt hn bs ω₁ r hr = scscFrontierAt hn bs ω₂ r hr := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [scscFrontierAt]
    rw [ih (Nat.le_of_succ_le hr) (fun j hj ↦ hpre j (by omega)), hpre ⟨r, hr⟩ (Nat.lt_succ_self r)]

private theorem scscFrontier_eq_sum {n R : ℕ} (hn : 3 ≤ n) (bs : Fin R → ℕ)
    (ω : BatchDFOOutcome (by omega : 0 < n) bs) :
    (scscFrontier hn bs ω : ℝ) =
      ∑ r : Fin R, if scscRowOwner hn (scscFrontierAt hn bs ω r.val r.isLt.le) ∈ (ω r).val
        then (1 : ℝ) else 0 := by
  have haux : ∀ (r : ℕ) (hr : r ≤ R), (scscFrontierAt hn bs ω r hr : ℝ) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ k.val < r),
        if scscRowOwner hn (scscFrontierAt hn bs ω k.val k.isLt.le) ∈ (ω k).val
          then (1 : ℝ) else 0 := by
    intro r; induction r with
    | zero => intro _; simp [scscFrontierAt]
    | succ r ih =>
      intro hr; rw [filter_fin_lt_succ hr, Finset.sum_insert (by simp), ← ih (Nat.le_of_succ_le hr),
        scscFrontierAt]; push_cast; split_ifs <;> ring
  rw [scscFrontier, haux R le_rfl]; congr 1; ext k; simp

/-- **Lemma**: for the repaired row-split SCSC instance
`scscCommObj` ($n \ge 3$) and any randomized batch DFO protocol with batch sizes $1 \le b_r \le n$:
1. Pathwise for every `ω` and `BatchDFOTrace`, `M.memX 0 ≤ F_{scscFrontier ω}` and
   `M.memY 0 ≤ F_{scscFrontier ω + 1}`.
2. In expectation, $\mathbb{E}[\mathrm{scscFrontier}] \le \frac{2}{n} \sum_{r=0}^{R-1} b_r$. -/
theorem lem_lower_scsc_000 {n d R : ℕ} (hn : 3 ≤ n) (bs : Fin R → ℕ)
    (hbs1 : ∀ r, 1 ≤ bs r) (hbsn : ∀ r, bs r ≤ n) (μ δ b₀ : ℝ) :
    (∀ (ω : BatchDFOOutcome (by omega : 0 < n) bs) {M : DFOMemory n d} {comm grads : ℕ},
      BatchDFOTrace (by omega : 0 < n) bs
        (fun i x y ↦ (gradient (scscCommObj hn d μ δ b₀ i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (scscCommObj hn d μ δ b₀ i) (mkZ x y)).snd) ω M R le_rfl comm grads →
      M.memX ⟨0, by omega⟩ ≤ zeroChainSubspace d (scscFrontier hn bs ω) ∧
      M.memY ⟨0, by omega⟩ ≤ zeroChainSubspace d (scscFrontier hn bs ω + 1)) ∧
    batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (scscFrontier hn bs ω : ℝ)) ≤
      2 * (∑ r : Fin R, (bs r : ℝ)) / (n : ℝ) := by
  constructor
  · intro ω M comm grads htr
    let InvM : ℕ → DFOMemory n d → Prop := fun m M' ↦ ∀ i : Fin n,
      (i = scscRowOwner hn m →
        M'.memX i ≤ zeroChainSubspace d (m + 1) ∧ M'.memY i ≤ zeroChainSubspace d (m + 2)) ∧
      (i ≠ scscRowOwner hn m →
        M'.memX i ≤ zeroChainSubspace d m ∧ M'.memY i ≤ zeroChainSubspace d (m + 1))
    have hall_of : ∀ {m M'}, InvM m M' → ∀ j,
        M'.memX j ≤ zeroChainSubspace d (m + 1) ∧ M'.memY j ≤ zeroChainSubspace d (m + 2) :=
      fun {m _} h j ↦ by
        by_cases hj : j = scscRowOwner hn m
        · exact (h j).1 hj
        · exact ⟨le_trans ((h j).2 hj).1 (zeroChainSubspace_mono (by omega)),
                 le_trans ((h j).2 hj).2 (zeroChainSubspace_mono (by omega))⟩
    have hlift : ∀ {m M'},
        (∀ j, M'.memX j ≤ zeroChainSubspace d (m + 1) ∧ M'.memY j ≤ zeroChainSubspace d (m + 2)) →
        InvM (m + 1) M' :=
      fun h i ↦ ⟨fun _ ↦ ⟨le_trans (h i).1 (zeroChainSubspace_mono (by omega)),
          le_trans (h i).2 (zeroChainSubspace_mono (by omega))⟩, fun _ ↦ h i⟩
    have hstep : ∀ {k : ℕ} {S₁ S₂ : Submodule ℝ (Vec d)} (i : Fin n) {x' y' : Vec d},
        scscRowOwner hn k ≠ i → S₁ ≤ zeroChainSubspace d k → S₂ ≤ zeroChainSubspace d (k + 1) →
        x' ∈ S₁ → y' ∈ S₂ →
        S₁ ⊔ Submodule.span ℝ {(gradient (scscCommObj hn d μ δ b₀ i) (mkZ x' y')).fst} ≤
          zeroChainSubspace d k ∧
        S₂ ⊔ Submodule.span ℝ {(gradient (scscCommObj hn d μ δ b₀ i) (mkZ x' y')).snd} ≤
          zeroChainSubspace d (k + 1) := by
      intro k S₁ S₂ i x' y' hnp hX hY hx' hy'
      rw [scscCommObj, gradient_quadBilinear (scscCommMat_adj hn δ i)]
      simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_fst, mkZ_snd, add_zero, scscCommMat,
        scscCommMatT, smul_apply]
      exact ⟨sup_le hX (Submodule.span_le.mpr (singleton_subset_iff.mpr (inZeroChain_add
          (inZeroChain_smul _ (inZeroChain_maskedUpperBidiag_of_not hnp (hY hy')))
          (inZeroChain_smul μ (hX hx'))))),
        sup_le hY (Submodule.span_le.mpr (singleton_subset_iff.mpr (inZeroChain_add
          (inZeroChain_sub (inZeroChain_smul _ (inZeroChain_maskedLowerBidiag (hX hx')))
            (inZeroChain_smul μ (hY hy')))
          (inZeroChain_smul _ (inZeroChain_mono (by omega) (inZeroChain_one_stdBasis0 d))))))⟩
    have hinv : ∀ {r : ℕ} {hr : r ≤ R} {M' : DFOMemory n d} {c' g' : ℕ},
        BatchDFOTrace (by omega : 0 < n) bs
          (fun i x y ↦ (gradient (scscCommObj hn d μ δ b₀ i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (scscCommObj hn d μ δ b₀ i) (mkZ x y)).snd) ω M' r hr c' g' →
        InvM (scscFrontierAt hn bs ω r hr) M' := fun h ↦ by
      induction h with
      | init => intro _; exact ⟨fun _ ↦ ⟨bot_le, bot_le⟩, fun _ ↦ ⟨bot_le, bot_le⟩⟩
      | @clientToServer M r hr _ _ hlt _ ih =>
        set m := scscFrontierAt hn bs ω r hr
        by_cases hhit : scscRowOwner hn m ∈ (ω ⟨r, hlt⟩).val
        · rw [show scscFrontierAt hn bs ω (r + 1) hlt = m + 1 by simp [scscFrontierAt, m, hhit]]
          have hall := hall_of ih; refine hlift fun j ↦ ?_
          simp only [DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]
          split_ifs
          · exact ⟨sup_le (hall _).1 (Finset.sup_le fun k _ ↦ (hall k).1),
                   sup_le (hall _).2 (Finset.sup_le fun k _ ↦ (hall k).2)⟩
          · exact hall j
        · rw [show scscFrontierAt hn bs ω (r + 1) hlt = m by simp [scscFrontierAt, m, hhit]]
          have h0 := (ih ⟨0, by omega⟩).2 (Ne.symm (scscRowOwner_ne_zero hn m))
          have hS : ∀ k ∈ (ω ⟨r, hlt⟩).val, M.memX k ≤ zeroChainSubspace d m ∧
              M.memY k ≤ zeroChainSubspace d (m + 1) :=
            fun k hk ↦ (ih k).2 (fun heq ↦ hhit (heq ▸ hk))
          intro i; simp only [DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]
          by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0; simp only [↓reduceIte]
            exact ⟨fun h ↦ absurd h.symm (scscRowOwner_ne_zero hn m),
              fun _ ↦ ⟨sup_le h0.1 (Finset.sup_le fun k hk ↦ (hS k hk).1),
                       sup_le h0.2 (Finset.sup_le fun k hk ↦ (hS k hk).2)⟩⟩
          · simp only [hi0, ↓reduceIte]; exact ih i
      | @serverToClient M r hr _ _ hlt _ ih =>
        set m := scscFrontierAt hn bs ω r hr
        have h0 := (ih ⟨0, by omega⟩).2 (Ne.symm (scscRowOwner_ne_zero hn m))
        have hpres : InvM m (M.commServerToClient (by omega) (ω ⟨r, hlt⟩).val) := fun i ↦ by
          simp only [DFOMemory.commServerToClient_memX, DFOMemory.commServerToClient_memY]
          split_ifs
          · exact ⟨fun h ↦
              ⟨sup_le ((ih i).1 h).1 (le_trans h0.1 (zeroChainSubspace_mono (by omega))),
               sup_le ((ih i).1 h).2 (le_trans h0.2 (zeroChainSubspace_mono (by omega)))⟩,
                   fun h ↦ ⟨sup_le ((ih i).2 h).1 h0.1, sup_le ((ih i).2 h).2 h0.2⟩⟩
          · exact ih i
        by_cases hhit : scscRowOwner hn m ∈ (ω ⟨r, hlt⟩).val
        · rw [show scscFrontierAt hn bs ω (r + 1) hlt = m + 1 by simp [scscFrontierAt, m, hhit]]
          exact hlift (hall_of hpres)
        · rw [show scscFrontierAt hn bs ω (r + 1) hlt = m by simp [scscFrontierAt, m, hhit]]
          exact hpres
      | @localCall M r hr _ _ i x' y' hx hy _ ih =>
        set m := scscFrontierAt hn bs ω r hr
        intro j; by_cases hji : j = i
        · subst hji
          simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY, ↓reduceIte]
          exact ⟨fun hown ↦ hstep j (hown ▸ scscRowOwner_succ_ne hn m) ((ih j).1 hown).1
              ((ih j).1 hown).2 hx hy,
            fun hne ↦ hstep j (Ne.symm hne) ((ih j).2 hne).1 ((ih j).2 hne).2 hx hy⟩
        · simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY, hji, ↓reduceIte]
          exact ih j
    exact (hinv htr ⟨0, by omega⟩).2 (Ne.symm (scscRowOwner_ne_zero hn _))
  · simp_rw [scscFrontier_eq_sum hn bs]
    exact batchDFOExp_sum_adapted_hits_le (by omega : 2 ≤ n) bs hbs1 hbsn
      (fun r ω ↦ scscRowOwner hn (scscFrontierAt hn bs ω r.val r.isLt.le))
      (fun r ω ↦ scscRowOwner_ne_zero hn _)
      (fun r ω₁ ω₂ hpre ↦ congrArg (scscRowOwner hn)
        (scscFrontierAt_prefix hn bs ω₁ ω₂ r.val r.isLt.le hpre))

/-- **Lemma**: for the row-split SCSC problem with
$c = \delta / (4\sqrt{n})$, $\alpha = 16 n \mu^2 / \delta^2$, $d \ge M + 2 L_0$
($q(\alpha)^{2 L_0} \le 1/2$), and $\hat{y} \in \mathcal{F}_M$, gives the general tail bound
($\mu, \delta > 0$) and the exact Appendix F bound ($\delta \ge \sqrt{n}\mu$). -/
theorem lem_lower_scsc_001 {n d M L₀ : ℕ} (hn : 3 ≤ n) {μ δ b₀ : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hL₀ : 0 < L₀) (hd : M + 2 * L₀ ≤ d)
    (hqL : tridiagDecayRate (16 * (n : ℝ) * μ ^ 2 / δ ^ 2) ^ (2 * L₀) ≤ 1 / 2)
    {xHat yHat : Vec d} (hyHat : inZeroChain M yHat) :
    let c := δ / (4 * Real.sqrt n); let α := 16 * (n : ℝ) * μ ^ 2 / δ ^ 2
    let xStar := tridiagSaddleX d c μ b₀; let yStar := tridiagSaddleY d α (μ * b₀ / c ^ 2)
    ((1 / 8 : ℝ) * Real.exp (-(8 * Real.sqrt n * μ / δ * (M : ℝ))) * ‖yStar‖ ^ 2 ≤
      ‖xHat - xStar‖ ^ 2 + ‖yHat - yStar‖ ^ 2) ∧
    (Real.sqrt n * μ ≤ δ →
      (1 / 8 : ℝ) *
        Real.exp (-(16 / (1 + Real.sqrt (δ ^ 2 / (16 * (n : ℝ) * μ ^ 2) + 1)) * (M : ℝ))) *
        ‖yStar‖ ^ 2 ≤ ‖xHat - xStar‖ ^ 2 + ‖yHat - yStar‖ ^ 2) := by
  intro c α xStar yStar
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR; have hα_pos : 0 < α := by positivity
  have htail := tridiagSaddleY_zeroChain_dist_sq_ge hα_pos hL₀ hd hqL hyHat (r := μ * b₀ / c ^ 2)
  have hadd : ‖yHat - yStar‖ ^ 2 ≤ ‖xHat - xStar‖ ^ 2 + ‖yHat - yStar‖ ^ 2 := by
    linarith [sq_nonneg ‖xHat - xStar‖]
  constructor
  · have hsqrt : 2 * Real.sqrt α = 8 * Real.sqrt n * μ / δ := by
      have heq : α = (4 * Real.sqrt n * μ / δ) ^ 2 := by
        simp only [α, div_pow, mul_pow, Real.sq_sqrt hnR.le]; ring
      rw [heq, Real.sqrt_sq (by positivity)]; ring
    have hexp := exp_neg_mul_le_tridiagDecayRate_pow hα_pos M
      (hsqrt ▸ two_log_inv_tridiagDecayRate_le_two_sqrt hα_pos)
    exact le_trans (by gcongr) (le_trans htail hadd)
  · intro hδ_ge
    have hα16 : α ≤ 16 := by
      simp only [α]; rw [div_le_iff₀ (by positivity)]
      have hsq : (Real.sqrt n * μ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hδ_ge 2
      rw [mul_pow, Real.sq_sqrt hnR.le] at hsq; linarith
    have hinv : 1 / α = δ ^ 2 / (16 * (n : ℝ) * μ ^ 2) := by simp only [α, one_div, inv_div]
    have hexp := exp_neg_mul_le_tridiagDecayRate_pow hα_pos M
      (hinv ▸ two_log_inv_tridiagDecayRate_le_appendixF hα_pos hα16)
    exact le_trans (by gcongr) (le_trans htail hadd)

/-- For `0 < ε ≤ exp (-16) / 16`, `16 ≤ log (1 / (16 * ε))`. -/
theorem log_16_inv_ge_16 {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-16) / 16) :
    16 ≤ Real.log (1 / (16 * ε)) := by
  have h1 : Real.exp 16 ≤ 1 / (16 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp 16 * (16 * ε) ≤ Real.exp 16 * Real.exp (-16) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact (Real.log_exp 16).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)

/-- Bounds on `Nat.ceil T - 1` when `2 < T`: at least `2`, strictly less than `T`, and
at least `T / 2`. -/
theorem ceil_sub_one_bounds {T : ℝ} (hT : 2 < T) :
    2 ≤ Nat.ceil T - 1 ∧ ((Nat.ceil T - 1 : ℕ) : ℝ) < T ∧ T / 2 ≤ ((Nat.ceil T - 1 : ℕ) : ℝ) := by
  have hceil3 : 3 ≤ Nat.ceil T := by
    by_contra hlt; push Not at hlt
    have : (Nat.ceil T : ℝ) ≤ 2 := by exact_mod_cast (show Nat.ceil T ≤ 2 by omega)
    linarith [Nat.le_ceil T]
  have hceq : (Nat.ceil T : ℝ) = ((Nat.ceil T - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show Nat.ceil T = (Nat.ceil T - 1) + 1 by omega)
  exact ⟨by omega, Nat.lt_ceil.mp (by omega), by linarith [Nat.le_ceil T]⟩

/-- An upper bound on `M₀` in terms of `log (1 / (16 * ε)) / E` yields
`2 * ε < (1 / 8) * exp (-(E * M₀))`. -/
theorem exp_neg_mul_gt_two_eps {ε E : ℝ} {M₀ : ℕ} (hε0 : 0 < ε) (hE : 0 < E)
    (hM : (M₀ : ℝ) < Real.log (1 / (16 * ε)) / E) :
    2 * ε < (1 / 8 : ℝ) * Real.exp (-(E * (M₀ : ℝ))) := by
  have hEM : E * (M₀ : ℝ) < Real.log (1 / (16 * ε)) := by have := (lt_div_iff₀ hE).mp hM; linarith
  have hgt := Real.exp_lt_exp.mpr (show -Real.log (1 / (16 * ε)) < -(E * (M₀ : ℝ)) by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv] at hgt; linarith

end BatchDFOAndVG1

end Papers.arxiv_2405_16126
