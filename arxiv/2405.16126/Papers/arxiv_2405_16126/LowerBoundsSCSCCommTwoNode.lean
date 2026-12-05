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

public import Papers.arxiv_2405_16126.LowerBoundsSCSCCommCore

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Two-Node Parity-Split SCSC Lower Bound (`n = 2`, Appendix F)

Formalization of the $n = 2$ parity-split SCSC construction (`twoSCSCObj`, `twoSCSCObj_assumptions`)
and communication-volume lower bound (`twoSCSC_comm_lb`) for `arXiv:2405.16126`, Appendix F.

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 6–7): parity-split
construction at $n = 2$ ($i = 0$ owns even rows, $i = 1$ owns odd rows),
$L \ge \mu + \sqrt{2}\delta / 2$, `IsMeanSquaredSimilar`, and $\delta \ge \sqrt{2}\mu$.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Two-Node Parity-Split SCSC Instance (`n = 2`) -/

section TwoNodeParitySplit

/-- Coordinate-mask predicate for the $n = 2$ parity-split SCSC instance: node `0` owns even
rows and node `1` owns odd rows. -/
abbrev twoSCSCPred (i : Fin 2) (k : ℕ) : Prop :=
  if i.val = 0 then k % 2 = 0 else k % 2 = 1

/-- Matrix operator $2c A_i$ for node `i : Fin 2` in the $n = 2$ parity-split SCSC
construction. -/
noncomputable def twoSCSCMat (d : ℕ) (c : ℝ) (i : Fin 2) : Vec d →L[ℝ] Vec d :=
  (2 * c) • maskedUpperBidiag (twoSCSCPred i) d

/-- Adjoint matrix operator $2c A_i^\top$ for node `i : Fin 2` in the $n = 2$ parity-split
SCSC construction. -/
noncomputable def twoSCSCMatT (d : ℕ) (c : ℝ) (i : Fin 2) : Vec d →L[ℝ] Vec d :=
  (2 * c) • maskedLowerBidiag (twoSCSCPred i) d

/-- Linear $e_0$-weight for node `i : Fin 2`: `2 * b₀` on node `0`, and `0` on node `1`. -/
noncomputable def twoSCSCLin (b₀ : ℝ) (i : Fin 2) : ℝ :=
  if i.val = 0 then 2 * b₀ else 0

/-- Local SCSC objective `f_i` for the $n = 2$ parity-split SCSC instance. -/
noncomputable def twoSCSCObj (d : ℕ) (μ c b₀ : ℝ) (i : Fin 2) :
    SaddleSpace (Vec d) (Vec d) → ℝ :=
  quadBilinearObj (twoSCSCMat d c i) μ (twoSCSCLin b₀ i)

/-- Adjointness of `twoSCSCMat` and `twoSCSCMatT` under the standard inner product
on `Vec d`. -/
theorem twoSCSCMat_adj {d : ℕ} (c : ℝ) (i : Fin 2) (x y : Vec d) :
    inner ℝ x (twoSCSCMat d c i y) = inner ℝ (twoSCSCMatT d c i x) y := by
  simp only [twoSCSCMat, twoSCSCMatT, smul_apply, inner_smul_right, inner_smul_left,
    conj_trivial, inner_maskedUpperBidiag]

/-- Exact average objective of `twoSCSCObj`:
$f(x, y) = c \langle x, A y \rangle + \frac{\mu}{2}\|x\|^2 - \frac{\mu}{2}\|y\|^2
  + b_0 \langle e_0, y \rangle$. -/
theorem avgObjective_twoSCSCObj {d : ℕ} (μ c b₀ : ℝ) :
    avgObjective (twoSCSCObj d μ c b₀) = quadBilinearObj (c • upperBidiagCLM d) μ b₀ := by
  have hsum_mat : ∀ y : Vec d, ∑ i : Fin 2, twoSCSCMat d c i y = (2 * c) • upperBidiagCLM d y :=
    fun y ↦ WithLp.ofLp_injective 2 <| funext fun j ↦ by
      rw [Fin.sum_univ_two]
      change (twoSCSCMat d c 0 y).ofLp j + (twoSCSCMat d c 1 y).ofLp j =
        ((2 * c) • upperBidiagCLM d y).ofLp j
      simp only [twoSCSCMat, smul_apply, PiLp.smul_apply, smul_eq_mul,
        maskedUpperBidiag_apply, coordMask_apply, upperBidiagCLM_apply, twoSCSCPred,
        Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      rcases Nat.mod_two_eq_zero_or_one j.val with hm0 | hm1
      · simp [hm0]
      · simp [hm1]
  have hsum_lin : ∑ i : Fin 2, twoSCSCLin b₀ i = 2 * b₀ := by
    rw [Fin.sum_univ_two]; simp [twoSCSCLin]
  funext z; rw [avgObjective_def, quadBilinearObj_def]
  simp only [twoSCSCObj, quadBilinearObj_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← inner_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum_mat, hsum_lin, smul_apply, inner_smul_right, Nat.cast_ofNat]
  ring

/-- Smoothness, convex-concavity, $\mu$-SCSC average, and $\delta$-mean-squared similarity of
`twoSCSCObj` for $c = \delta / (4\sqrt{2})$ and $L \ge \mu + \sqrt{2}\delta / 2$. -/
theorem twoSCSCObj_assumptions {d : ℕ} {μ δ L b₀ : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hL : μ + Real.sqrt 2 * δ / 2 ≤ L) :
    let c := δ / (4 * Real.sqrt 2)
    (∀ i, IsSmoothOp (canonicalSaddleOp (twoSCSCObj d μ c b₀ i)) L) ∧
    (∀ i, IsConvexConcave (twoSCSCObj d μ c b₀ i)
      (canonicalSaddleOp (twoSCSCObj d μ c b₀ i))) ∧
    IsStronglyConvexConcave (avgObjective (twoSCSCObj d μ c b₀))
      (canonicalSaddleOp (avgObjective (twoSCSCObj d μ c b₀))) μ ∧
    IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (twoSCSCObj d μ c b₀ i)) δ := by
  intro c
  have hc_pos : 0 < c := by positivity
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hnm : ∀ i y, ‖twoSCSCMat d c i y‖ ≤ (4 * c) * ‖y‖ := fun i y ↦ by
    rw [show twoSCSCMat d c i y = ((2 * c) • maskedUpperBidiag (twoSCSCPred i) d) y from rfl,
      smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (norm_maskedUpperBidiag_le (p := twoSCSCPred i) y)
      (by positivity : (0 : ℝ) ≤ 2 * c)]
  have hnmT : ∀ i x, ‖twoSCSCMatT d c i x‖ ≤ (4 * c) * ‖x‖ := fun i x ↦ by
    rw [show twoSCSCMatT d c i x = ((2 * c) • maskedLowerBidiag (twoSCSCPred i) d) x from rfl,
      smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (norm_maskedLowerBidiag_le (p := twoSCSCPred i) x)
      (by positivity : (0 : ℝ) ≤ 2 * c)]
  have h4c_L : 4 * c + μ ≤ L := by
    have hc_eq : 4 * c = Real.sqrt 2 * δ / 2 := by
      simp only [c]
      calc 4 * (δ / (4 * Real.sqrt 2))
          = (Real.sqrt 2 * Real.sqrt 2) * δ / (2 * Real.sqrt 2) := by rw [h2]; ring
        _ = Real.sqrt 2 * δ / 2 := by field_simp [hs2_pos.ne']
    linarith
  have havg := avgObjective_twoSCSCObj (d := d) μ c b₀
  refine ⟨fun i ↦ isSmoothOp_quadBilinear (twoSCSCMat_adj c i) hμ.le (C := 4 * c)
      (by positivity) h4c_L (hnm i) (hnmT i),
    fun i ↦ (isStronglyConvexConcave_quadBilinear (twoSCSCMat_adj c i) μ _).isConvexConcave hμ.le,
    by rw [havg]; exact isStronglyConvexConcave_quadBilinear (inner_smul_upperBidiagCLM c) μ b₀, ?_⟩
  intro z₁ z₂
  let v : Fin 2 → SaddleSpace (Vec d) (Vec d) := fun i ↦
    mkZ (twoSCSCMat d c i (z₁.snd - z₂.snd)) (-(twoSCSCMatT d c i (z₁.fst - z₂.fst)))
  have hdiff_i : ∀ i : Fin 2,
      canonicalSaddleOp (twoSCSCObj d μ c b₀ i) z₁ -
      canonicalSaddleOp (twoSCSCObj d μ c b₀ i) z₂ = v i + μ • (z₁ - z₂) :=
    fun i ↦ canonicalSaddleOp_quadBilinear_sub (twoSCSCMat_adj c i) μ _ z₁ z₂
  have hcenter : ∀ i : Fin 2,
      (canonicalSaddleOp (twoSCSCObj d μ c b₀ i) z₁ -
        avgOp (fun k ↦ canonicalSaddleOp (twoSCSCObj d μ c b₀ k)) z₁) -
      (canonicalSaddleOp (twoSCSCObj d μ c b₀ i) z₂ -
        avgOp (fun k ↦ canonicalSaddleOp (twoSCSCObj d μ c b₀ k)) z₂) =
      v i - ((2 : ℝ)⁻¹ • ∑ k : Fin 2, v k) := fun i ↦ by
    have havg_diff : avgOp (fun k ↦ canonicalSaddleOp (twoSCSCObj d μ c b₀ k)) z₁ -
        avgOp (fun k ↦ canonicalSaddleOp (twoSCSCObj d μ c b₀ k)) z₂ =
        ((2 : ℝ)⁻¹ • ∑ k : Fin 2, v k) + μ • (z₁ - z₂) := by
      rw [avgOp_def, avgOp_def, ← smul_sub, ← Finset.sum_sub_distrib]; simp_rw [hdiff_i]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul]
      have htwo : ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
      have hone : (2 : ℝ)⁻¹ * (2 : ℝ) = 1 := by norm_num
      rw [htwo, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hone, one_smul]
    calc (canonicalSaddleOp (twoSCSCObj d μ c b₀ i) z₁ -
            avgOp (fun k ↦ canonicalSaddleOp (twoSCSCObj d μ c b₀ k)) z₁) -
          (canonicalSaddleOp (twoSCSCObj d μ c b₀ i) z₂ -
            avgOp (fun k ↦ canonicalSaddleOp (twoSCSCObj d μ c b₀ k)) z₂)
        = (canonicalSaddleOp (twoSCSCObj d μ c b₀ i) z₁ -
            canonicalSaddleOp (twoSCSCObj d μ c b₀ i) z₂) -
          (avgOp (fun k ↦ canonicalSaddleOp (twoSCSCObj d μ c b₀ k)) z₁ -
            avgOp (fun k ↦ canonicalSaddleOp (twoSCSCObj d μ c b₀ k)) z₂) := by abel
      _ = v i - ((2 : ℝ)⁻¹ • ∑ k : Fin 2, v k) := by rw [hdiff_i, havg_diff]; abel
  have hcast2 : ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  simp_rw [hcenter, hcast2]
  have hmask_part : ∀ w : Vec d,
      ∑ i : Fin 2, ‖coordMask (twoSCSCPred i) d w‖ ^ 2 = ‖w‖ ^ 2 := fun w ↦ by
    rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, coordMask_apply, twoSCSCPred, Fin.val_zero, ↓reduceIte,
      Fin.val_one, one_ne_zero]
    rcases Nat.mod_two_eq_zero_or_one j.val with hm0 | hm1
    · simp [hm0]
    · simp [hm1]
  have hsum_v : ∑ i : Fin 2, ‖v i‖ ^ 2 ≤ (δ ^ 2 / 2) * ‖z₁ - z₂‖ ^ 2 := by
    have hv_sq : ∀ i : Fin 2, ‖v i‖ ^ 2 = (2 * c) ^ 2 *
        (‖coordMask (twoSCSCPred i) d (upperBidiagMul (z₁.snd - z₂.snd))‖ ^ 2 +
         ‖lowerBidiagMul (coordMask (twoSCSCPred i) d (z₁.fst - z₂.fst))‖ ^ 2) := fun i ↦ by
      simp only [v, norm_mkZ_sq, norm_neg, twoSCSCMat, twoSCSCMatT, smul_apply,
        maskedUpperBidiag_apply, maskedLowerBidiag_apply, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * c), mul_pow]; ring
    simp_rw [hv_sq, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin 2,
        ‖coordMask (twoSCSCPred i) d (upperBidiagMul (z₁.snd - z₂.snd))‖ ^ 2 ≤
        4 * ‖z₁.snd - z₂.snd‖ ^ 2 := by
      rw [hmask_part]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_upperBidiagMul_le (z₁.snd - z₂.snd)) 2
      linarith [show (2 * ‖z₁.snd - z₂.snd‖) ^ 2 = 4 * ‖z₁.snd - z₂.snd‖ ^ 2 by ring]
    have h2 : ∑ i : Fin 2,
        ‖lowerBidiagMul (coordMask (twoSCSCPred i) d (z₁.fst - z₂.fst))‖ ^ 2 ≤
        4 * ‖z₁.fst - z₂.fst‖ ^ 2 :=
      calc ∑ i : Fin 2,
            ‖lowerBidiagMul (coordMask (twoSCSCPred i) d (z₁.fst - z₂.fst))‖ ^ 2
          ≤ ∑ i : Fin 2, 4 * ‖coordMask (twoSCSCPred i) d (z₁.fst - z₂.fst)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have hsq := pow_le_pow_left₀ (norm_nonneg _)
                (norm_lowerBidiagMul_le (coordMask (twoSCSCPred i) d (z₁.fst - z₂.fst))) 2
              linarith [show (2 * ‖coordMask (twoSCSCPred i) d (z₁.fst - z₂.fst)‖) ^ 2 =
                4 * ‖coordMask (twoSCSCPred i) d (z₁.fst - z₂.fst)‖ ^ 2 by ring]
        _ = 4 * ‖z₁.fst - z₂.fst‖ ^ 2 := by rw [← Finset.mul_sum, hmask_part]
    have hcoef : (2 * c) ^ 2 * 4 = δ ^ 2 / 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (2 * (δ / (4 * Real.sqrt 2))) ^ 2 * 4
          = δ ^ 2 / (Real.sqrt 2 ^ 2) := by ring
        _ = δ ^ 2 / 2 := by rw [hs2]
    rw [norm_sq_eq (z₁ - z₂)]
    calc (2 * c) ^ 2 * _
        ≤ (2 * c) ^ 2 * (4 * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (δ ^ 2 / 2) * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
          rw [← mul_assoc, hcoef]
  have hquarter : δ ^ 2 / 4 ≤ δ ^ 2 := by linarith [sq_nonneg δ]
  calc (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖v i - (2 : ℝ)⁻¹ • ∑ k : Fin 2, v k‖ ^ 2
      ≤ (2 : ℝ)⁻¹ * ((δ ^ 2 / 2) * ‖z₁ - z₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (le_trans (sum_norm_sub_avg_sq_le (by norm_num : 0 < 2) v) hsum_v)
          (by norm_num)
    _ = (δ ^ 2 / 4) * ‖z₁ - z₂‖ ^ 2 := by ring
    _ ≤ δ ^ 2 * ‖z₁ - z₂‖ ^ 2 := mul_le_mul_of_nonneg_right hquarter (sq_nonneg _)

/-- Communication-volume lower bound for the $n = 2$ parity-split SCSC instance under
$\delta \ge \sqrt{2}\mu$ and $0 < \varepsilon \le e^{-16} / 16$. -/
theorem twoSCSC_comm_lb {μ δ ε : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hδ_ge : Real.sqrt 2 * μ ≤ δ)
    (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-16) / 16) :
    let c := δ / (4 * Real.sqrt 2)
    let α := μ ^ 2 / c ^ 2
    let E := 16 / (1 + Real.sqrt (1 / α + 1))
    let T := Real.log (1 / (16 * ε)) / E
    let M₀ := Nat.ceil T - 1
    ∀ {L₀ d : ℕ} (hL₀ : 0 < L₀) (hd_le : M₀ + 2 * L₀ ≤ d)
      (hqL : tridiagDecayRate α ^ (2 * L₀) ≤ 1 / 2)
      {b₀ : ℝ} (hy_unit : ‖tridiagSaddleY d α (μ * b₀ / c ^ 2)‖ = 1)
      {R : ℕ} (bs : Fin R → ℕ) (hbs1 : ∀ r, 1 ≤ bs r)
      {M : BatchDFOOutcome (by norm_num : 0 < 2) bs → DFOMemory 2 d}
      {comm grads : BatchDFOOutcome (by norm_num : 0 < 2) bs → ℕ}
      (htr : ∀ ω, BatchDFOTrace (by norm_num : 0 < 2) bs
        (fun i x y ↦ (gradient (twoSCSCObj d μ c b₀ i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (twoSCSCObj d μ c b₀ i) (mkZ x y)).snd)
        ω (M ω) R le_rfl (comm ω) (grads ω))
      {xHat yHat : BatchDFOOutcome (by norm_num : 0 < 2) bs → Vec d}
      (hy : ∀ ω, yHat ω ∈ (M ω).memY ⟨0, by norm_num⟩)
      (_herr : batchDFOExp (by norm_num : 0 < 2) bs
        (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) -
          mkZ (tridiagSaddleX d c μ b₀) (tridiagSaddleY d α (μ * b₀ / c ^ 2))‖ ^ 2) ≤ ε),
      ((2 : ℝ) + Real.sqrt 2 * δ / μ) / 1024 * Real.log (1 / (16 * ε)) ≤
        ∑ r : Fin R, (bs r : ℝ) := by
  intro c α E T M₀ L₀ d hL₀ hd_le hqL b₀ hy_unit R bs hbs1 M comm grads htr xHat yHat hy herr
  have hc_pos : 0 < c := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hα_pos : 0 < α := by positivity
  have hα_eq : α = 32 * μ ^ 2 / δ ^ 2 := by
    have hdn : δ ≠ 0 := hδ.ne'
    calc α = μ ^ 2 / (δ ^ 2 / (16 * (Real.sqrt 2 * Real.sqrt 2))) := by
          simp only [α, c, div_pow, mul_pow, ← sq]; ring
      _ = 32 * μ ^ 2 / δ ^ 2 := by rw [h2]; field_simp; ring
  have hα16 : α ≤ 16 := by
    rw [hα_eq, div_le_iff₀ (by positivity)]
    have hsq : (Real.sqrt 2 * μ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hδ_ge 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hE_pos : 0 < E := by positivity
  have hsqrt_gt1 : 1 < Real.sqrt (1 / α + 1) := by
    have h1 : (1 : ℝ) < 1 / α + 1 := by linarith [div_pos one_pos hα_pos]
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one h1
  have hE_lt8 : E < 8 := by simp only [E]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hlog16 : 16 ≤ Real.log (1 / (16 * ε)) := log_16_inv_ge_16 hε0 hε
  have hT_gt2 : 2 < T := by
    have h16_gt : 2 * E < Real.log (1 / (16 * ε)) := by linarith
    simp only [T]; exact (lt_div_iff₀ hE_pos).mpr h16_gt
  obtain ⟨hM₀_ge2, hM₀_lt, _⟩ := ceil_sub_one_bounds hT_gt2
  set V : ℝ := ∑ r : Fin R, (bs r : ℝ)
  have hR_le_V : (R : ℝ) ≤ V := by
    simpa [V] using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
      show (1 : ℝ) ≤ (bs r : ℝ) by exact_mod_cast hbs1 r
  by_contra hlt
  have hV_lt : V < (2 + Real.sqrt 2 * δ / μ) / 1024 * Real.log (1 / (16 * ε)) :=
    lt_of_not_ge hlt
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2R2 : 2 * R + 2 ≤ M₀ ∧ ((2 * R + 2 : ℕ) : ℝ) < T := by
    by_cases hR0 : R = 0
    · subst hR0; exact ⟨hM₀_ge2, by simpa using hT_gt2⟩
    · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
      have hsqrt_inv : δ / (4 * Real.sqrt 2 * μ) ≤ Real.sqrt (1 / α + 1) := by
        have h1eq : (δ / (4 * Real.sqrt 2 * μ)) ^ 2 = 1 / α := by
          rw [hα_eq, one_div, inv_div, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
        have h2sqrt := Real.sqrt_le_sqrt (show (δ / (4 * Real.sqrt 2 * μ)) ^ 2 ≤ 1 / α + 1 by
          rw [h1eq]; exact le_add_of_nonneg_right zero_le_one)
        rwa [Real.sqrt_sq (by positivity)] at h2sqrt
      have hTeq : T = ((1 + Real.sqrt (1 / α + 1)) / 16) * Real.log (1 / (16 * ε)) := by
        have hne : (1 + Real.sqrt (1 / α + 1)) ≠ 0 := by positivity
        simp only [T, E]; field_simp [hne]
      have hfactor : ((2 : ℝ) + Real.sqrt 2 * δ / μ) / 4 ≤ 2 * (1 + Real.sqrt (1 / α + 1)) := by
        have hmul : (2 : ℝ) * (1 + δ / (4 * Real.sqrt 2 * μ)) = 2 + (Real.sqrt 2 * δ / μ) / 4 := by
          field_simp [hs2_pos.ne', hμ.ne']; linear_combination -δ * h2
        have hle1 := mul_le_mul_of_nonneg_left (add_le_add_right hsqrt_inv 1)
          (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      have hlog_nn : 0 ≤ Real.log (1 / (16 * ε)) := le_trans (by norm_num) hlog16
      have hT_bound : ((2 : ℝ) + Real.sqrt 2 * δ / μ) / 1024 * Real.log (1 / (16 * ε)) ≤
          (2 : ℝ) * T / 16 := by
        calc ((2 : ℝ) + Real.sqrt 2 * δ / μ) / 1024 * Real.log (1 / (16 * ε))
            = (((2 : ℝ) + Real.sqrt 2 * δ / μ) / 4 / 256) * Real.log (1 / (16 * ε)) := by ring
          _ ≤ (2 * (1 + Real.sqrt (1 / α + 1)) / 256) * Real.log (1 / (16 * ε)) := by gcongr
          _ = (2 : ℝ) * T / 16 := by rw [hTeq]; ring
      have hV_lt_T : 8 * V < T := by have := lt_of_lt_of_le hV_lt hT_bound; linarith
      have hR1_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      have hT_gt8 : (4 * R + 4 : ℝ) < T := by
        have hR_mul : (8 : ℝ) * (R : ℝ) ≤ 8 * V := mul_le_mul_of_nonneg_left hR_le_V (by norm_num)
        linarith
      have hM0_ge : T - 1 ≤ (M₀ : ℝ) := by
        have : (Nat.ceil T : ℝ) ≤ ((Nat.ceil T - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show Nat.ceil T ≤ (Nat.ceil T - 1) + 1 by omega)
        linarith [Nat.le_ceil T]
      exact ⟨by exact_mod_cast (show ((2 * R + 2 : ℕ) : ℝ) ≤ (M₀ : ℝ) by push_cast; linarith),
        by push_cast; linarith⟩
  obtain ⟨h2R2_le, h2R2_lt_T⟩ := h2R2
  let ω₀ : BatchDFOOutcome (by norm_num : 0 < 2) bs := fun r ↦
    let hne := Finset.card_pos.mp (batchSampleSpace_card_pos (n := 2) (b := bs r) (by norm_num))
    ⟨Classical.choose hne, Classical.choose_spec hne⟩
  let act : ℕ → Fin 2 → Prop := fun r i ↦
    if Even r then i.val = 0 else i.val = 1
  let yLim : ℕ → ℕ := fun r ↦ if r = 0 then 0 else r + 1
  let Inv : ℕ → DFOMemory 2 d → Prop := fun r M' ↦ ∀ i : Fin 2,
    (act r i → M'.memX i ≤ zeroChainSubspace d (r + 1) ∧
      M'.memY i ≤ zeroChainSubspace d (r + 2)) ∧
    (¬ act r i → M'.memX i ≤ zeroChainSubspace d r ∧ M'.memY i ≤ zeroChainSubspace d (yLim r))
  have hpred_iff : ∀ k i, twoSCSCPred i k ↔ act k i := fun k i ↦ by
    have hi2 := i.isLt
    have hi01 : i.val = 0 ∨ i.val = 1 := by omega
    simp only [twoSCSCPred, act]
    rcases Nat.even_or_odd k with he | ho
    · have hm0 : k % 2 = 0 := Nat.even_iff.mp he
      rcases hi01 with h0 | h1
      · simp [he, hm0, h0]
      · simp [he, hm0, h1]
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
      have hm1 : k % 2 = 1 := Nat.odd_iff.mp ho
      rcases hi01 with h0 | h1
      · simp [hne, hm1, h0]
      · simp [hne, hm1, h1]
  have hact_succ : ∀ r i, act r i → ¬ act (r + 1) i := fun r i ha ↦ by
    have hi2 := i.isLt
    simp only [act] at ha ⊢; by_cases hr : Even r
    · simp only [hr, ↓reduceIte, Nat.not_even_iff_odd.mpr hr.add_one] at ha ⊢; omega
    · simp only [hr, ↓reduceIte, (Nat.not_even_iff_odd.mp hr).add_one] at ha ⊢; omega
  have hall_of : ∀ {r M'}, Inv r M' → ∀ j,
      M'.memX j ≤ zeroChainSubspace d (r + 1) ∧ M'.memY j ≤ zeroChainSubspace d (r + 2) :=
    fun {r _} h j ↦ by
      by_cases ha : act r j
      · exact (h j).1 ha
      · exact ⟨le_trans ((h j).2 ha).1 (zeroChainSubspace_mono (by omega)),
          le_trans ((h j).2 ha).2
            (zeroChainSubspace_mono (by dsimp [yLim]; split_ifs <;> omega))⟩
  have hlift : ∀ {r M'},
      (∀ j, M'.memX j ≤ zeroChainSubspace d (r + 1) ∧ M'.memY j ≤ zeroChainSubspace d (r + 2)) →
      Inv (r + 1) M' := fun h i ↦
    ⟨fun _ ↦ ⟨le_trans (h i).1 (zeroChainSubspace_mono (by omega)),
      le_trans (h i).2 (zeroChainSubspace_mono (by omega))⟩, fun _ ↦ by simpa [yLim] using h i⟩
  have hstep : ∀ {k : ℕ} {S₁ S₂ : Submodule ℝ (Vec d)} (i : Fin 2) {x' y' : Vec d},
      ¬ act k i → S₁ ≤ zeroChainSubspace d k → S₂ ≤ zeroChainSubspace d (k + 1) →
      x' ∈ S₁ → y' ∈ S₂ →
      S₁ ⊔ Submodule.span ℝ {(gradient (twoSCSCObj d μ c b₀ i) (mkZ x' y')).fst} ≤
        zeroChainSubspace d k ∧
      S₂ ⊔ Submodule.span ℝ {(gradient (twoSCSCObj d μ c b₀ i) (mkZ x' y')).snd} ≤
        zeroChainSubspace d (k + 1) := by
    intro k S₁ S₂ i x' y' hna hX hY hx' hy'
    dsimp only [twoSCSCObj]
    rw [gradient_quadBilinear (twoSCSCMat_adj c i)]
    simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_fst, mkZ_snd, add_zero,
      twoSCSCMat, twoSCSCMatT, smul_apply]
    exact ⟨sup_le hX (Submodule.span_le.mpr (singleton_subset_iff.mpr (inZeroChain_add
        (inZeroChain_smul _ (inZeroChain_maskedUpperBidiag_of_not ((hpred_iff k i).not.mpr hna)
          (hY hy')))
        (inZeroChain_smul μ (hX hx'))))),
      sup_le hY (Submodule.span_le.mpr (singleton_subset_iff.mpr (inZeroChain_add
        (inZeroChain_sub (inZeroChain_smul _ (inZeroChain_maskedLowerBidiag (hX hx')))
          (inZeroChain_smul μ (hY hy')))
        (inZeroChain_smul _ (inZeroChain_mono (by omega) (inZeroChain_one_stdBasis0 d))))))⟩
  have htr0 := (htr ω₀).toDFOTrace
  have hy_chain : inZeroChain (2 * R + 2) (yHat ω₀) := by
    by_cases hR0 : R = 0
    · subst hR0
      have h0 : ∀ {M' r cm gr}, DFOTrace (by norm_num : 0 < 2)
          (fun i x y ↦ (gradient (twoSCSCObj d μ c b₀ i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (twoSCSCObj d μ c b₀ i) (mkZ x y)).snd)
          M' r cm gr → r = 0 →
          M'.memX ⟨0, by norm_num⟩ ≤ zeroChainSubspace d 1 ∧
          M'.memY ⟨0, by norm_num⟩ ≤ zeroChainSubspace d 2 ∧
          M'.memX ⟨1, by norm_num⟩ = ⊥ ∧
          M'.memY ⟨1, by norm_num⟩ ≤ zeroChainSubspace d 1 := by
        intro M' r cm gr ht
        induction ht with
        | init => intro _; exact ⟨bot_le, bot_le, rfl, bot_le⟩
        | clientToServer => intro hr; omega
        | serverToClient => intro hr; omega
        | @localCall M₁ r₁ _ _ i x' y' hx hy _ ih =>
          intro hr
          obtain ⟨hX0, hY0, hX1, hY1⟩ := ih hr
          fin_cases i
          · have hx1 : x' ∈ zeroChainSubspace d 1 := hX0 hx
            have hy2 : y' ∈ zeroChainSubspace d 2 := hY0 hy
            simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY]
            have hx_new : (gradient (twoSCSCObj d μ c b₀ 0) (mkZ x' y')).fst ∈
                zeroChainSubspace d 1 := by
              dsimp only [twoSCSCObj]; rw [gradient_quadBilinear (twoSCSCMat_adj c 0)]
              simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_fst, mkZ_snd, add_zero,
                twoSCSCMat, smul_apply]
              refine inZeroChain_add (inZeroChain_smul _ fun k hk ↦ ?_) (inZeroChain_smul μ hx1)
              rw [maskedUpperBidiag_apply, coordMask_apply, upperBidiagMul_apply]
              split_ifs with hp hlt
              · have hk2 : 2 ≤ k.val := by have : k.val % 2 = 0 := hp; omega
                rw [hy2 k hk2, hy2 ⟨k.val + 1, hlt⟩ (by dsimp; omega), sub_self]
              · exact hy2 k (by have : k.val % 2 = 0 := hp; omega)
              · rfl
            have hy_new : (gradient (twoSCSCObj d μ c b₀ 0) (mkZ x' y')).snd ∈
                zeroChainSubspace d 2 := by
              dsimp only [twoSCSCObj]; rw [gradient_quadBilinear (twoSCSCMat_adj c 0)]
              simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_fst, mkZ_snd, twoSCSCMatT,
                smul_apply]
              exact inZeroChain_add
                (inZeroChain_sub (inZeroChain_smul _ (inZeroChain_maskedLowerBidiag hx1))
                  (inZeroChain_smul μ hy2))
                (inZeroChain_smul _ (inZeroChain_mono (by omega) (inZeroChain_one_stdBasis0 d)))
            exact ⟨sup_le hX0 (Submodule.span_le.mpr (singleton_subset_iff.mpr hx_new)),
              sup_le hY0 (Submodule.span_le.mpr (singleton_subset_iff.mpr hy_new)),
              by split_ifs <;> [exact absurd ‹_› (by decide); exact hX1],
              by split_ifs <;> [exact absurd ‹_› (by decide); exact hY1]⟩
          · have hx0 : x' = 0 := by rw [hX1] at hx; exact hx
            have hy1 : y' ∈ zeroChainSubspace d 1 := hY1 hy
            simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY]
            have hx_new : (gradient (twoSCSCObj d μ c b₀ ⟨1, by norm_num⟩) (mkZ x' y')).fst =
                0 := by
              dsimp only [twoSCSCObj]
              rw [gradient_quadBilinear (twoSCSCMat_adj c ⟨1, by norm_num⟩)]
              simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_fst, mkZ_snd, add_zero,
                twoSCSCMat, smul_apply, hx0, smul_zero]
              have hmask0 : maskedUpperBidiag (twoSCSCPred ⟨1, by norm_num⟩) d y' = 0 := by
                apply WithLp.ofLp_injective 2; ext k
                rw [maskedUpperBidiag_apply, coordMask_apply, upperBidiagMul_apply]
                simp only [twoSCSCPred, one_ne_zero, ↓reduceIte, PiLp.zero_apply]
                split_ifs with hp hlt
                · rw [hy1 k (by omega), hy1 ⟨k.val + 1, hlt⟩ (by dsimp; omega), sub_self]
                · exact hy1 k (by omega)
                · rfl
              rw [hmask0, smul_zero]
            have hy_new : (gradient (twoSCSCObj d μ c b₀ ⟨1, by norm_num⟩) (mkZ x' y')).snd ∈
                zeroChainSubspace d 1 := by
              dsimp only [twoSCSCObj]
              rw [gradient_quadBilinear (twoSCSCMat_adj c ⟨1, by norm_num⟩)]
              simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_fst, mkZ_snd, twoSCSCMatT,
                hx0, map_zero, smul_zero, zero_sub]
              exact inZeroChain_add ((zeroChainSubspace d 1).neg_mem (inZeroChain_smul μ hy1))
                (inZeroChain_smul _ (inZeroChain_one_stdBasis0 d))
            refine ⟨by split_ifs <;> [exact absurd ‹_› (by decide); exact hX0],
              by split_ifs <;> [exact absurd ‹_› (by decide); exact hY0],
              ?_, sup_le hY1 (Submodule.span_le.mpr (singleton_subset_iff.mpr hy_new))⟩
            · change (if (⟨1, by norm_num⟩ : Fin 2) = ⟨1, by norm_num⟩ then
                  M₁.memX ⟨1, by norm_num⟩ ⊔ Submodule.span ℝ
                    {(gradient (twoSCSCObj d μ c b₀ ⟨1, by norm_num⟩) (mkZ x' y')).fst}
                else M₁.memX ⟨1, by norm_num⟩) = ⊥
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hx_new, hX1,
                Submodule.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
      exact inZeroChain_mono (by omega) ((h0 htr0 rfl).2.1 (hy ω₀))
    · have hinv_all : ∀ {M' r cm gr}, DFOTrace (by norm_num : 0 < 2)
          (fun i x y ↦ (gradient (twoSCSCObj d μ c b₀ i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (twoSCSCObj d μ c b₀ i) (mkZ x y)).snd)
          M' r cm gr → Inv r M' := by
        intro M' r cm gr ht
        induction ht with
        | init => intro _; exact ⟨fun _ ↦ ⟨bot_le, bot_le⟩, fun _ ↦ ⟨bot_le, bot_le⟩⟩
        | clientToServer S _ ih =>
          have hall := hall_of ih; refine hlift fun j ↦ ?_
          simp only [DFOMemory.commClientToServer_memX,
            DFOMemory.commClientToServer_memY]; split_ifs
          · exact ⟨sup_le (hall _).1 (Finset.sup_le fun k _ ↦ (hall k).1),
                   sup_le (hall _).2 (Finset.sup_le fun k _ ↦ (hall k).2)⟩
          · exact hall j
        | serverToClient S _ ih =>
          have hall := hall_of ih; refine hlift fun j ↦ ?_
          simp only [DFOMemory.commServerToClient_memX,
            DFOMemory.commServerToClient_memY]; split_ifs
          · exact ⟨sup_le (hall j).1 (hall _).1, sup_le (hall j).2 (hall _).2⟩
          · exact hall j
        | @localCall M₁ r₁ _ _ i x' y' hx hy _ ih =>
          intro j; by_cases hji : j = i
          · subst hji
            simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY, ↓reduceIte]
            refine ⟨fun ha ↦ hstep j (hact_succ r₁ j ha) ((ih j).1 ha).1 ((ih j).1 ha).2 hx hy,
              fun hna ↦ ?_⟩
            obtain ⟨hX, hY⟩ := (ih j).2 hna
            by_cases hr0 : r₁ = 0
            · subst hr0; dsimp [yLim] at hY ⊢
              have hx0 : x' = 0 := WithLp.ofLp_injective 2 <| funext fun k ↦ hX hx k (Nat.zero_le _)
              have hy0 : y' = 0 := WithLp.ofLp_injective 2 <| funext fun k ↦ hY hy k (Nat.zero_le _)
              have hl0 : twoSCSCLin b₀ j = 0 := by
                have hj0 : j.val ≠ 0 := by simpa [act] using hna
                simp [twoSCSCLin, hj0]
              subst hx0; subst hy0; dsimp only [twoSCSCObj]
              rw [gradient_quadBilinear (twoSCSCMat_adj c j)]
              simp [quadBilinearGradMap_apply, hl0, hX, hY]
            · simp only [yLim, hr0, ↓reduceIte] at hY ⊢; exact hstep j hna hX hY hx hy
          · simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY, hji, ↓reduceIte]
            exact ih j
      exact inZeroChain_mono (by omega) ((hall_of (hinv_all htr0) ⟨0, by norm_num⟩).2 (hy ω₀))
  have h2R2_d : (2 * R + 2) + 2 * L₀ ≤ d := by
    have hM0_le : M₀ + 2 * L₀ ≤ d := hd_le
    omega
  have htail := tridiagSaddleY_zeroChain_dist_sq_ge hα_pos hL₀ h2R2_d hqL hy_chain
    (r := μ * b₀ / c ^ 2)
  have hexp : Real.exp (-(E * ((2 * R + 2 : ℕ) : ℝ))) ≤
      tridiagDecayRate α ^ (2 * (2 * R + 2)) := by
    have hinv : 1 / α = δ ^ 2 / (32 * μ ^ 2) := by rw [hα_eq, one_div, inv_div]
    have hbase := two_log_inv_tridiagDecayRate_le_appendixF hα_pos hα16
    have hEeq : 16 / (1 + Real.sqrt (1 / α + 1)) = E := rfl
    rw [hEeq] at hbase
    exact exp_neg_mul_le_tridiagDecayRate_pow hα_pos (2 * R + 2) hbase
  have hmul_lt : E * ((2 * R + 2 : ℕ) : ℝ) < Real.log (1 / (16 * ε)) := by
    rw [mul_comm]; exact (lt_div_iff₀ hE_pos).mp h2R2_lt_T
  have hgt_eps : 2 * ε < (1 / 8 : ℝ) * Real.exp (-(E * ((2 * R + 2 : ℕ) : ℝ))) := by
    have h1 := Real.exp_lt_exp.mpr
      (show -Real.log (1 / (16 * ε)) < -(E * ((2 * R + 2 : ℕ) : ℝ)) by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv] at h1; linarith
  set zStar := mkZ (tridiagSaddleX d c μ b₀) (tridiagSaddleY d α (μ * b₀ / c ^ 2))
  have hsq_pos : (1 / 8 : ℝ) * Real.exp (-(E * ((2 * R + 2 : ℕ) : ℝ))) ≤
      ‖mkZ (xHat ω₀) (yHat ω₀) - zStar‖ ^ 2 := by
    rw [mkZ_sub, norm_mkZ_sq]
    have h1 : (1 / 8 : ℝ) * Real.exp (-(E * ((2 * R + 2 : ℕ) : ℝ))) * 1 ≤
        (1 / 8 : ℝ) * tridiagDecayRate α ^ (2 * (2 * R + 2)) *
          ‖tridiagSaddleY d α (μ * b₀ / c ^ 2)‖ ^ 2 := by
      rw [hy_unit, one_pow, mul_one, mul_one]; gcongr
    linarith [sq_nonneg ‖xHat ω₀ - tridiagSaddleX d c μ b₀‖]
  have hmin_ge : 2 * ε < batchDFOExp (by norm_num : 0 < 2) bs
      (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) := by
    have h1 : ‖mkZ (xHat ω₀) (yHat ω₀) - zStar‖ ^ 2 ≤
        ∑ ω : BatchDFOOutcome (by norm_num : 0 < 2) bs,
          ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2 :=
      Finset.single_le_sum
        (fun (ω : BatchDFOOutcome (by norm_num : 0 < 2) bs) _ ↦
          sq_nonneg ‖mkZ (xHat ω) (yHat ω) - zStar‖)
        (Finset.mem_univ ω₀)
    have hcard_eq : ∀ r : Fin R, ((batchSampleSpace (by norm_num : 0 < 2) (bs r)).card : ℝ) =
        1 := by
      intro r; rw [batchSampleSpace_card]
      by_cases hlt2 : bs r < 2
      · have hbs_eq1 : bs r = 1 := by have := hbs1 r; omega
        simp [hbs_eq1]
      · simp [hlt2]
    have hprod_eq : ∏ r : Fin R, ((batchSampleSpace (by norm_num : 0 < 2) (bs r)).card : ℝ) =
        1 := Finset.prod_eq_one (fun r _ ↦ hcard_eq r)
    rw [batchDFOExp_def, hprod_eq, inv_one, one_mul]
    exact lt_of_lt_of_le hgt_eps (le_trans hsq_pos h1)
  linarith

end TwoNodeParitySplit

end Papers.arxiv_2405_16126
