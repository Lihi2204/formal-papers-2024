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
public import Papers.arxiv_2405_16126.LowerBoundsSCSCCommTwoNode

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SCSC Communication-Hard and Gradient-Hard Instance Lemmas (Appendix F)

Witness instances (`scscComm_instance`, `scscGrad_instance`, `scscGrad_instance_full`) and
parameter bounds (`scsc_param_bounds`, `scscGrad_param_bound`) extracted to support the Theorem 7
constructions in `arXiv:2405.16126`, Appendix F.

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 6–7): cyclic row-split
for $n \ge 3$ and parity-split for $n = 2$, $L \ge \mu + \sqrt{n}\delta / 2$,
`IsMeanSquaredSimilar`, and $\delta \ge \sqrt{n}\mu$ ($\alpha \le 16$) for `scscComm_instance`,
while `scscGrad_instance_full` requires only $L \ge 2\mu$ and $0 < \varepsilon < 1 / 8$, and
`scscGrad_param_bound` requires only $\mu > 0$ and $n \mu + \sqrt{n}\delta \le 63 L$.
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Component SCSC Lower-Bound Instances and Parameter Bounds -/

section SCSCCommInstances

/-- Communication-hard SCSC instance for `n ≥ 2` (`scscCommObj` for `n ≥ 3` and
`twoSCSCObj` for `n = 2`), yielding total communication lower bound
`((n + √n δ / μ) / 1024) * log (1 / (16 ε))`. -/
lemma scscComm_instance {n : ℕ} (hn : 2 ≤ n) {μ δ L ε : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hL : μ + Real.sqrt n * δ / 2 ≤ L)
    (hδ_ge : Real.sqrt n * μ ≤ δ) (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-16) / 16) :
    ∃ (d : ℕ) (_ : 0 < d) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (zStar : SaddleSpace (Vec d) (Vec d)),
      (∀ i, Differentiable ℝ (f i)) ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
      IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f i)) δ ∧
      canonicalSaddleOp (avgObjective f) zStar = 0 ∧ zStar ≠ 0 ∧
      ∀ {R : ℕ} (bs : Fin R → ℕ) (_hbs1 : ∀ r, 1 ≤ bs r) (_hbsn : ∀ r, bs r ≤ n)
        {M : BatchDFOOutcome (by omega : 0 < n) bs → DFOMemory n d}
        {comm grads : BatchDFOOutcome (by omega : 0 < n) bs → ℕ}
        (_htr : ∀ ω, BatchDFOTrace (by omega : 0 < n) bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω (M ω) R le_rfl (comm ω) (grads ω))
        {xHat yHat : BatchDFOOutcome (by omega : 0 < n) bs → Vec d}
        (_hx : ∀ ω, xHat ω ∈ (M ω).memX ⟨0, by omega⟩)
        (_hy : ∀ ω, yHat ω ∈ (M ω).memY ⟨0, by omega⟩),
        batchDFOExp (by omega : 0 < n) bs (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) ≤ ε →
        (((n : ℝ) + Real.sqrt n * δ / μ) / 1024) * Real.log (1 / (16 * ε)) ≤
          ∑ r : Fin R, (bs r : ℝ) := by
  have hn0 : 0 < n := (by omega); have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  by_cases hn3 : 3 ≤ n
  · set c : ℝ := δ / (4 * Real.sqrt n); have hc_pos : 0 < c := by positivity
    set α : ℝ := μ ^ 2 / c ^ 2; have hα_pos : 0 < α := by positivity
    have hα_eq : α = 16 * (n : ℝ) * μ ^ 2 / δ ^ 2 := by
      simp only [α, c, div_pow, mul_pow, Real.sq_sqrt hnR.le]; field_simp [hnR.ne', hδ.ne']; ring
    have hα16 : α ≤ 16 := by
      rw [hα_eq, div_le_iff₀ (by positivity)]
      have hsq : (Real.sqrt n * μ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hδ_ge 2
      rw [mul_pow, Real.sq_sqrt hnR.le] at hsq; linarith
    set E : ℝ := 16 / (1 + Real.sqrt (1 / α + 1)); have hE_pos : 0 < E := by positivity
    have hsqrt_gt1 : 1 < Real.sqrt (1 / α + 1) := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_lt_sqrt zero_le_one (by linarith [div_pos one_pos hα_pos] : (1 : ℝ) < 1 / α + 1)
    have hE_lt8 : E < 8 := by simp only [E]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hlog16 : 16 ≤ Real.log (1 / (16 * ε)) := log_16_inv_ge_16 hε0 hε
    set T : ℝ := Real.log (1 / (16 * ε)) / E
    have hT_gt2 : 2 < T := by simp only [T]; rw [lt_div_iff₀ hE_pos]; linarith
    set M₀ : ℕ := Nat.ceil T - 1
    obtain ⟨hM₀_ge2, hM₀_lt, hM₀_ge_half⟩ := ceil_sub_one_bounds hT_gt2
    set M₀' : ℕ := M₀ - 1; have hM₀'_pos : 0 < M₀' := by omega
    have hM₀'_ge : T / 4 ≤ (M₀' : ℝ) := by
      have : (M₀ : ℝ) ≤ 2 * (M₀' : ℝ) := by exact_mod_cast (show M₀ ≤ 2 * M₀' by omega)
      linarith
    obtain ⟨L₀, hL₀, hqL⟩ := exists_tridiag_L0 hα_pos (by norm_num : (0 : ℝ) < 1 / 2)
    set d : ℕ := M₀ + 2 * L₀; have hd : 0 < d := by omega
    obtain ⟨b₀, _, hy_unit⟩ := exists_unit_tridiag_b0 hd hc_pos hμ
    set f := scscCommObj hn3 d μ δ b₀
    set zStar := mkZ (tridiagSaddleX d c μ b₀) (tridiagSaddleY d α (μ * b₀ / c ^ 2))
    obtain ⟨hsm, hcc, hsc, hms⟩ := scscCommObj_assumptions hn3 hμ hδ hL (d := d) (b₀ := b₀)
    refine ⟨d, hd, f, zStar, fun i ↦ (quadBilinear_hessian (scscCommMat_adj hn3 δ i) μ _).1,
      hsm, hcc, hsc, hms,
      by rw [avgObjective_scscCommObj hn3 μ δ b₀]
         exact canonicalSaddleOp_tridiag_zero hd hc_pos hμ,
      mkZ_ne_zero_of_norm_snd_eq_one hy_unit, ?_⟩
    intro R bs hbs1 hbsn M comm grads htr xHat yHat _hx hy herr
    set V : ℝ := ∑ r : Fin R, (bs r : ℝ)
    have hfront := lem_lower_scsc_000 hn3 bs hbs1 hbsn μ δ b₀ (d := d)
    set ε₀ : ℝ := (1 / 8 : ℝ) * Real.exp (-(E * (M₀ : ℝ)))
    have hε₀_gt : 2 * ε < ε₀ := exp_neg_mul_gt_two_eps hε0 hE_pos hM₀_lt
    have hV_gt : (M₀' : ℝ) / 2 < 2 * V / (n : ℝ) := by
      by_contra hle; push Not at hle
      have hmarkov := batchDFOExp_markov_lower hn0 bs hM₀'_pos (by positivity : 0 ≤ ε₀)
        (fun ω ↦ scscFrontier hn3 bs ω) (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2)
        (fun _ ↦ sq_nonneg _)
        (fun ω hω ↦ by
          have htail := (lem_lower_scsc_001 hn3 hμ hδ hL₀ (by omega : M₀ + 2 * L₀ ≤ d)
            (hα_eq ▸ hqL) (inZeroChain_mono (by omega : scscFrontier hn3 bs ω + 1 ≤ M₀)
              ((hfront.1 ω (htr ω)).2 (hy ω))) (b₀ := b₀) (xHat := xHat ω)).2 hδ_ge
          rw [← hα_eq, hy_unit, one_pow, mul_one, ← show 1 / α = δ ^ 2 / (16 * (n : ℝ) * μ ^ 2)
            by rw [hα_eq, one_div, inv_div]] at htail
          rw [mkZ_sub, norm_mkZ_sq]; exact htail)
        (le_trans hfront.2 hle)
      linarith
    have hT_bound : (n : ℝ) * T / 16 ≤ V := by have := (lt_div_iff₀ hnR).mp hV_gt; nlinarith
    have hsqrt_inv : δ / (4 * Real.sqrt n * μ) ≤ Real.sqrt (1 / α + 1) := by
      have h1 : (δ / (4 * Real.sqrt n * μ)) ^ 2 ≤ 1 / α + 1 := by
        rw [hα_eq, one_div, inv_div, div_pow, mul_pow, mul_pow, Real.sq_sqrt hnR.le,
          show δ ^ 2 / (4 ^ 2 * (n : ℝ) * μ ^ 2) = δ ^ 2 / (16 * (n : ℝ) * μ ^ 2) by ring]
        linarith
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ δ / (4 * Real.sqrt n * μ))] using
        Real.sqrt_le_sqrt h1
    have hTeq : T = ((1 + Real.sqrt (1 / α + 1)) / 16) * Real.log (1 / (16 * ε)) := by
      have hne : (1 + Real.sqrt (1 / α + 1)) ≠ 0 := by positivity
      simp only [T, E]; field_simp [hne]
    have hfactor : ((n : ℝ) + Real.sqrt n * δ / μ) / 4 ≤
        (n : ℝ) * (1 + Real.sqrt (1 / α + 1)) := by
      have hmul : (n : ℝ) * (1 + δ / (4 * Real.sqrt n * μ)) =
          (n : ℝ) + (Real.sqrt n * δ / μ) / 4 := by
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hnR.le
        field_simp [hsn.ne', hμ.ne']; nlinarith
      have hle1 := mul_le_mul_of_nonneg_left (show 1 + δ / (4 * Real.sqrt n * μ) ≤
        1 + Real.sqrt (1 / α + 1) by linarith) hnR.le
      rw [hmul] at hle1; linarith [show 0 ≤ Real.sqrt n * δ / μ by positivity]
    have hlog_nn : 0 ≤ Real.log (1 / (16 * ε)) := by linarith
    calc (((n : ℝ) + Real.sqrt n * δ / μ) / 1024) * Real.log (1 / (16 * ε))
        = (((n : ℝ) + Real.sqrt n * δ / μ) / 4) / 256 * Real.log (1 / (16 * ε)) := by ring
      _ ≤ ((n : ℝ) * (1 + Real.sqrt (1 / α + 1))) / 256 * Real.log (1 / (16 * ε)) := by gcongr
      _ = (n : ℝ) * T / 16 := by rw [hTeq]; ring
      _ ≤ V := hT_bound
  · have hn2 : n = 2 := by omega
    subst hn2
    have hL2 : μ + Real.sqrt 2 * δ / 2 ≤ L := by simpa using hL
    have hδ2 : Real.sqrt 2 * μ ≤ δ := by simpa using hδ_ge
    set c : ℝ := δ / (4 * Real.sqrt 2); have hc_pos : 0 < c := by positivity
    set α : ℝ := μ ^ 2 / c ^ 2; have hα_pos : 0 < α := by positivity
    set E : ℝ := 16 / (1 + Real.sqrt (1 / α + 1)); have hE_pos : 0 < E := by positivity
    have hsqrt_gt1 : 1 < Real.sqrt (1 / α + 1) := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_lt_sqrt zero_le_one (by linarith [div_pos one_pos hα_pos] : (1 : ℝ) < 1 / α + 1)
    have hE_lt8 : E < 8 := by simp only [E]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hlog16 : 16 ≤ Real.log (1 / (16 * ε)) := log_16_inv_ge_16 hε0 hε
    set T : ℝ := Real.log (1 / (16 * ε)) / E
    have hT_gt2 : 2 < T := by simp only [T]; exact (lt_div_iff₀ hE_pos).mpr (by linarith)
    set M₀ : ℕ := Nat.ceil T - 1
    obtain ⟨L₀, hL₀, hqL⟩ := exists_tridiag_L0 hα_pos (by norm_num : (0 : ℝ) < 1 / 2)
    set d : ℕ := M₀ + 2 * L₀; have hd : 0 < d := by omega
    obtain ⟨b₀, _, hy_unit⟩ := exists_unit_tridiag_b0 hd hc_pos hμ
    obtain ⟨hsm, hcc, hsc, hms⟩ := twoSCSCObj_assumptions (d := d) (b₀ := b₀) hμ hδ hL2
    set zStar := mkZ (tridiagSaddleX d c μ b₀) (tridiagSaddleY d α (μ * b₀ / c ^ 2))
    refine ⟨d, hd, twoSCSCObj d μ c b₀, zStar,
      fun i ↦ (quadBilinear_hessian (twoSCSCMat_adj c i) μ _).1, hsm, hcc, hsc, hms,
      by rw [avgObjective_twoSCSCObj]; exact canonicalSaddleOp_tridiag_zero hd hc_pos hμ,
      mkZ_ne_zero_of_norm_snd_eq_one hy_unit, ?_⟩
    intro R bs hbs1 _ M comm grads htr xHat yHat _hx hy herr
    simpa using twoSCSC_comm_lb hμ hδ hδ2 hε0 hε hL₀ le_rfl hqL hy_unit bs hbs1 htr hy herr

/-- Smoothness-hard SCSC instance (`scscGradObj`) for `n ≥ 1` and `2 μ ≤ L`, yielding
expected local gradient-call lower bound `(L / (32 μ)) * log (1 / (16 ε))`. -/
lemma scscGrad_instance {n : ℕ} (hn0 : 0 < n) {μ δ L ε : ℝ}
    (hμ : 0 < μ) (hδ0 : 0 ≤ δ) (hL2 : 2 * μ ≤ L)
    (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-16) / 16) :
    ∃ (d : ℕ) (_ : 0 < d) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (zStar : SaddleSpace (Vec d) (Vec d)),
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
      IsSecondOrderSimilar f δ ∧
      canonicalSaddleOp (avgObjective f) zStar = 0 ∧ zStar ≠ 0 ∧
      ∀ {R : ℕ} (bs : Fin R → ℕ)
        {M : BatchDFOOutcome hn0 bs → DFOMemory n d}
        {comm grads : BatchDFOOutcome hn0 bs → ℕ}
        (_htr : ∀ ω, BatchDFOTrace hn0 bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω (M ω) R le_rfl (comm ω) (grads ω))
        {xHat yHat : BatchDFOOutcome hn0 bs → Vec d}
        (_hx : ∀ ω, xHat ω ∈ (M ω).memX ⟨0, hn0⟩)
        (_hy : ∀ ω, yHat ω ∈ (M ω).memY ⟨0, hn0⟩),
        batchDFOExp hn0 bs (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) ≤ ε →
        (L / (32 * μ)) * Real.log (1 / (16 * ε)) ≤
          batchDFOExp hn0 bs (fun ω ↦ (grads ω : ℝ)) := by
  have hL_pos : 0 < L := by linarith
  have hlog16 : 16 ≤ Real.log (1 / (16 * ε)) := log_16_inv_ge_16 hε0 hε
  set c : ℝ := (L - μ) / 2; have hc_pos : 0 < c := by simp only [c]; linarith
  set α : ℝ := μ ^ 2 / c ^ 2; have hα_pos : 0 < α := by positivity
  set E : ℝ := 8 * μ / L; have hE_pos : 0 < E := by positivity
  set T : ℝ := Real.log (1 / (16 * ε)) / E
  have hT_gt2 : 2 < T := by
    simp only [T, E]; rw [lt_div_iff₀ hE_pos]
    have h2E_le8 : 2 * (8 * μ / L) ≤ 8 := by rw [← mul_div_assoc, div_le_iff₀ hL_pos]; linarith
    linarith
  set M₀ : ℕ := Nat.ceil T - 1
  obtain ⟨hM₀_ge2, hM₀_lt, hM₀_half⟩ := ceil_sub_one_bounds hT_gt2
  obtain ⟨L₀, hL₀, hqL⟩ := exists_tridiag_L0 hα_pos (by norm_num : (0 : ℝ) < 1 / 2)
  set d : ℕ := M₀ + 2 * L₀; have hd : 0 < d := by omega
  obtain ⟨b₀, _, hy_unit⟩ := exists_unit_tridiag_b0 hd hc_pos hμ
  set f := scscGradObj n d μ L b₀
  set zStar := mkZ (tridiagSaddleX d c μ b₀) (tridiagSaddleY d α (μ * b₀ / c ^ 2))
  obtain ⟨hsm, hcc, hsc, hss⟩ := scscGradObj_assumptions hn0 hμ hδ0 hL2 (d := d) (b₀ := b₀)
  refine ⟨d, hd, f, zStar, hsm, hcc, hsc, hss,
    (avgObjective_scscGradObj hn0 μ L b₀).symm ▸ canonicalSaddleOp_tridiag_zero hd hc_pos hμ,
    mkZ_ne_zero_of_norm_snd_eq_one hy_unit, ?_⟩
  intro R bs M comm grads htr xHat yHat _hx hy herr
  set ε₀ : ℝ := (1 / 8 : ℝ) * Real.exp (-(E * (M₀ : ℝ)))
  have hε₀_gt : 2 * ε < ε₀ := exp_neg_mul_gt_two_eps hε0 hE_pos hM₀_lt
  have hG_gt : (M₀ : ℝ) / 2 < batchDFOExp hn0 bs (fun ω ↦ (grads ω : ℝ)) := by
    by_contra hle; push Not at hle
    have hmarkov := batchDFOExp_markov_lower hn0 bs (by omega : 0 < M₀) (by positivity : 0 ≤ ε₀)
      (fun ω ↦ grads ω) (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) (fun _ ↦ sq_nonneg _)
      (fun ω hω ↦ by
        obtain ⟨h1, h2⟩ := lem_lowerboundG2modified hn0 hμ hL2 hL₀ (by omega : M₀ + 2 * L₀ ≤ d)
          hqL hω (htr ω).toDFOTrace (hy ω)
        have hcomb := le_trans h1 h2; rw [hy_unit, one_pow, mul_one,
          show -(8 * μ / L) * (M₀ : ℝ) = -(E * (M₀ : ℝ)) by simp only [E]; ring] at hcomb
        rw [mkZ_sub, norm_mkZ_sq]
        simp only [ε₀]; linarith [sq_nonneg ‖xHat ω - tridiagSaddleX d c μ b₀‖])
      hle
    linarith
  have hTeq : T / 4 = (L / (32 * μ)) * Real.log (1 / (16 * ε)) := by
    simp only [T, E]; field_simp [hμ.ne', hL_pos.ne']; ring
  linarith

/-- Full smoothness-hard SCSC instance for `n ≥ 1`, `δ ≥ 0`, `2 μ ≤ L`, and `0 < ε < 1 / 8`,
wrapping `lem_lowerboundG2scsc_batch` with `(∀ i, Differentiable ℝ (f i))` and both the
`BatchDFOExecution` and `BatchDFOTrace` gradient-call lower bounds with
`(L / (32 μ)) * log (1 / (8 ε))`. -/
lemma scscGrad_instance_full {n : ℕ} (hn0 : 0 < n) {μ δ L ε : ℝ}
    (hμ : 0 < μ) (hδ0 : 0 ≤ δ) (hL2 : 2 * μ ≤ L)
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ (d : ℕ) (_ : 0 < d) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (zStar : SaddleSpace (Vec d) (Vec d)),
      (∀ i, Differentiable ℝ (f i)) ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
      IsSecondOrderSimilar f δ ∧
      canonicalSaddleOp (avgObjective f) zStar = 0 ∧ zStar ≠ 0 ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ)
        (exec : BatchDFOExecution hn0 bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd))
        (out : BatchDFOOutcome hn0 bs → SaddleSpace (Vec d) (Vec d)),
        (∀ ω, (out ω).fst ∈ (exec.mem R le_rfl ω).memX ⟨0, hn0⟩) →
        (∀ ω, (out ω).snd ∈ (exec.mem R le_rfl ω).memY ⟨0, hn0⟩) →
        batchDFOExp hn0 bs (fun ω ↦ ‖out ω - zStar‖ ^ 2) ≤ ε →
        (L / (32 * μ)) * Real.log (1 / (8 * ε)) ≤
          batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ))) ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ)
        {M : BatchDFOOutcome hn0 bs → DFOMemory n d}
        {comm grads : BatchDFOOutcome hn0 bs → ℕ}
        (_htr : ∀ ω, BatchDFOTrace hn0 bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω (M ω) R le_rfl (comm ω) (grads ω))
        {xHat yHat : BatchDFOOutcome hn0 bs → Vec d}
        (_hx : ∀ ω, xHat ω ∈ (M ω).memX ⟨0, hn0⟩)
        (_hy : ∀ ω, yHat ω ∈ (M ω).memY ⟨0, hn0⟩),
        batchDFOExp hn0 bs (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) ≤ ε →
        (L / (32 * μ)) * Real.log (1 / (8 * ε)) ≤
          batchDFOExp hn0 bs (fun ω ↦ (grads ω : ℝ))) := by
  obtain ⟨d, hd, f, zStar, hsm, hcc, hsc, hss, hstat, hne, -, hexec, htrace⟩ :=
    lem_lowerboundG2scsc_batch hn0 hμ hδ0 hL2 hε0 hε8
  exact ⟨d, hd, f, zStar, hss.1, hsm, hcc, hsc, hss, hstat, hne, hexec, htrace⟩

/-- Elementary parameter inequalities linking `2 μ ≤ L`, `0 ≤ log (1 / (16 ε))`, and the
Theorem 7 coefficient upper bounds in terms of `L / (32 μ)`. -/
lemma scsc_param_bounds {n : ℕ} (hn : 2 ≤ n) {μ δ L ε : ℝ}
    (hμ : 0 < μ) (hL : μ + Real.sqrt n * δ / 2 ≤ L)
    (hδ_ge : Real.sqrt n * μ ≤ δ) (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-16) / 16) :
    2 * μ ≤ L ∧ 0 ≤ Real.log (1 / (16 * ε)) ∧
    ((n : ℝ) + Real.sqrt n * δ / μ) / 1024 ≤ L / (32 * μ) ∧
    ((n : ℝ) + (Real.sqrt n * δ + L) / μ) / 2048 ≤ L / (32 * μ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_mul : (n : ℝ) * μ ≤ Real.sqrt n * δ := by
    have hmul := mul_le_mul_of_nonneg_left hδ_ge (Real.sqrt_nonneg n)
    have hsn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hnR.le
    nlinarith
  have hsd_le : Real.sqrt n * δ ≤ 2 * L := by linarith
  have hL2 : 2 * μ ≤ L := by nlinarith
  have hL_pos : 0 < L := by linarith
  have hlog16 : 0 ≤ Real.log (1 / (16 * ε)) := le_trans (by norm_num) (log_16_inv_ge_16 hε0 hε)
  have h1 : ((n : ℝ) + Real.sqrt n * δ / μ) / 1024 ≤ L / (32 * μ) := by
    rw [show ((n : ℝ) + Real.sqrt n * δ / μ) / 1024 =
        ((n : ℝ) * μ + Real.sqrt n * δ) / (1024 * μ) by field_simp [hμ.ne']]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsum := mul_le_mul_of_nonneg_right (show (n : ℝ) * μ + Real.sqrt n * δ ≤ 4 * L by
      linarith) (by positivity : 0 ≤ 32 * μ)
    nlinarith [mul_nonneg hL_pos.le hμ.le]
  have h2 : ((n : ℝ) + (Real.sqrt n * δ + L) / μ) / 2048 ≤ L / (32 * μ) := by
    rw [show ((n : ℝ) + (Real.sqrt n * δ + L) / μ) / 2048 =
        ((n : ℝ) * μ + Real.sqrt n * δ + L) / (2048 * μ) by field_simp [hμ.ne']; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsum := mul_le_mul_of_nonneg_right (show (n : ℝ) * μ + Real.sqrt n * δ + L ≤ 5 * L by
      linarith) (by positivity : 0 ≤ 32 * μ)
    nlinarith [mul_nonneg hL_pos.le hμ.le]
  exact ⟨hL2, hlog16, h1, h2⟩

/-- Coefficient bound `((n + (√n * δ + L) / μ) / 2048) ≤ L / (32 * μ)` whenever
`n * μ + √n * δ ≤ 63 * L`, without requiring `δ ≥ √n * μ` or `L ≥ μ + √n * δ / 2`. -/
lemma scscGrad_param_bound {n : ℕ} {μ δ L : ℝ}
    (hμ : 0 < μ) (hbound : (n : ℝ) * μ + Real.sqrt n * δ ≤ 63 * L) :
    ((n : ℝ) + (Real.sqrt n * δ + L) / μ) / 2048 ≤ L / (32 * μ) := by
  rw [show ((n : ℝ) + (Real.sqrt n * δ + L) / μ) / 2048 =
      ((n : ℝ) * μ + Real.sqrt n * δ + L) / (2048 * μ) by field_simp [hμ.ne']; ring]
  calc ((n : ℝ) * μ + Real.sqrt n * δ + L) / (2048 * μ)
      ≤ (64 * L) / (2048 * μ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = L / (32 * μ) := by ring

end SCSCCommInstances

end Papers.arxiv_2405_16126
