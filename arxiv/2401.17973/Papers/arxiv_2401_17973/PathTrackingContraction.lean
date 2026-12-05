module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.PathTrackingAnalytic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# Small-Radius Contradiction and Step-Size Convergence for Path Tracking

Formalizes the lower bound `r⁻¹ A · □f(x)` inside `algoMBox` (`algoMBox_r_inv_eval_le`),
the `r → 0` contradiction (`\label{eq:21}`, `path-continuation.tex:1076-1090`,
`eq21_contradiction`), the preconditioner limit along arbitrary sequences of `refineBox` calls
(`refineBox_precond_tendsto_of_r_zero`), and the geometric step-size/precision convergence helper
(`geom_step_tendsto_zero`) shared by `thm_track` and `thm_track_fast`.

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section ContractionAndSteps

private lemma realInterval_abs_le_of_add_zero_mem {I J : RealInterval}
    {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (h0 : J.mem 0) : I.abs.hi ≤ (mInt.boxAdd u hu0 hu1 I J).abs.hi := by
  have h1 := RealInterval.abs_le_of_mem (by simpa using mInt.mem_boxAdd hu0 hu1 I.mem_lo h0)
  have h2 := RealInterval.abs_le_of_mem (by simpa using mInt.mem_boxAdd hu0 hu1 I.mem_hi h0)
  rw [RealInterval.abs_hi_eq_max_abs]
  exact max_le h1 h2

/-- Since `0 ∈ unitVecBox n`, the linear term `-r⁻¹ A · □f(x)` is bounded in box norm by
`vecBoxNorm (algoMBox ...)`. -/
theorem algoMBox_r_inv_eval_le {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (bf : (Fin n → ComplexRectInterval) → Fin n → ComplexRectInterval)
    (bdf : (Fin n → ComplexRectInterval) → Matrix (Fin n) (Fin n) ComplexRectInterval)
    (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    vecBoxNorm (boxVecSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
      (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) (bf (singletonVecBox x)))) ≤
      vecBoxNorm (algoMBox mInt u hu0 hu1 bf bdf x r A) := by
  set e := boxVecSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
    (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) (bf (singletonVecBox x)))
  set delta := boxMatSub mInt u hu0 hu1 (idMatBox n)
    (mInt.boxMatMul u hu0 hu1 (singletonMatBox A)
      (bdf (centeredUnitVecBox mInt u hu0 hu1 x r)))
  set delB := mInt.boxMatMulVec u hu0 hu1 delta (unitVecBox n)
  have h0u : memVecBox (unitVecBox n) (0 : Fin n → ℂ) :=
    (memVecBox_unitVecBox_iff 0).mpr (by rw [realInfNorm_zero]; exact zero_le_one)
  have h0del : memVecBox delB 0 := by
    intro i
    dsimp only [delB]
    rw [mInt.boxMatMulVec_apply]
    have hsum0 : ∀ (m : ℕ) (f : Fin m → ComplexRectInterval),
        (∀ j, (f j).mem 0) → (mInt.boxCSum u hu0 hu1 m f).mem 0 := by
      intro m f hf; induction m with
      | zero => change (ComplexRectInterval.singleton 0).mem 0; simp
      | succ k ih =>
        have hstep : mInt.boxCSum u hu0 hu1 (k + 1) f =
            mInt.boxCAdd u hu0 hu1 (mInt.boxCSum u hu0 hu1 k fun j ↦ f j.castSucc)
              (f (Fin.last k)) := Fin.foldl_succ_last _ _
        rw [hstep]
        exact (add_zero (0 : ℂ)) ▸
          mInt.mem_boxCAdd hu0 hu1 (ih (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc))
            (hf (Fin.last k))
    apply hsum0 n; intro j
    have h0j : (unitVecBox n j).mem 0 := h0u j
    rw [ComplexRectInterval.mem_def] at h0j ⊢
    constructor
    · rw [mInt.boxCMul_re, Complex.zero_re]
      exact (sub_zero (0 : ℝ)) ▸ mInt.mem_boxSub hu0 hu1
        (by simpa using mInt.mem_boxMul hu0 hu1 (delta i j).re.mem_lo h0j.1)
        (by simpa using mInt.mem_boxMul hu0 hu1 (delta i j).im.mem_lo h0j.2)
    · rw [mInt.boxCMul_im, Complex.zero_im]
      exact (add_zero (0 : ℝ)) ▸ mInt.mem_boxAdd hu0 hu1
        (by simpa using mInt.mem_boxMul hu0 hu1 (delta i j).re.mem_lo h0j.2)
        (by simpa using mInt.mem_boxMul hu0 hu1 (delta i j).im.mem_lo h0j.1)
  rw [← vecBoxNorm_boxVecNeg e, vecBoxNorm_le_iff (vecBoxNorm_nonneg _)]
  intro i
  have hY := (vecBoxNorm_le_iff (vecBoxNorm_nonneg (algoMBox mInt u hu0 hu1 bf bdf x r A))).mp
    le_rfl i
  rw [algoMBox_def, mInt.boxVecAdd_apply] at hY
  have h0i := h0del i
  rw [ComplexRectInterval.mem_def, Pi.zero_apply, Complex.zero_re, Complex.zero_im] at h0i
  exact ⟨(realInterval_abs_le_of_add_zero_mem mInt hu0 hu1 h0i.1).trans hY.1,
    (realInterval_abs_le_of_add_zero_mem mInt hu0 hu1 h0i.2).trans hY.2⟩

/-- When `algoM ... r τ = true`, the residual box `w = A · □f(x)` satisfies `vecBoxNorm w ≤ τ * r`.
-/
theorem vecBoxNorm_eval_le_of_algoM {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (bf : (Fin n → ComplexRectInterval) → Fin n → ComplexRectInterval)
    (bdf : (Fin n → ComplexRectInterval) → Matrix (Fin n) (Fin n) ComplexRectInterval)
    {x : Fin n → ℂ} {r : ℝ} (hr : 0 < r) {A : Matrix (Fin n) (Fin n) ℂ} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hM : algoM mInt u hu0 hu1 bf bdf x r A τ = true) :
    vecBoxNorm (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) (bf (singletonVecBox x))) ≤
      τ * r := by
  have he_le : vecBoxNorm (boxVecSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
      (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) (bf (singletonVecBox x)))) ≤ τ :=
    (algoMBox_r_inv_eval_le mInt hu0 hu1 bf bdf x r A).trans
      ((algoM_eq_true_iff mInt hu0 hu1 bf bdf x r A τ).mp hM)
  have hinv_mem : (mInt.boxInvPos u hu0 hu1 r).mem r⁻¹ := mInt.mem_boxInvPos hu0 hu1 hr
  set w := mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) (bf (singletonVecBox x))
  rw [vecBoxNorm_le_iff (mul_nonneg hτ0 hr.le)]
  intro i
  have hei := (vecBoxNorm_le_iff hτ0).mp he_le i
  rw [boxVecSmulReal_apply, mInt.boxSmulRealInterval_re, mInt.boxSmulRealInterval_im] at hei
  have hcoord : ∀ {I : RealInterval},
      (mInt.boxMul u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r) I).abs.hi ≤ τ → I.abs.hi ≤ τ * r := by
    intro I hI
    have hpt : ∀ z, I.mem z → |z| ≤ τ * r := fun z hz ↦ by
      have hm := RealInterval.abs_le_of_mem (mInt.mem_boxMul hu0 hu1 hinv_mem hz)
      have hmul_le : |r⁻¹ * z| ≤ τ := hm.trans hI
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr)] at hmul_le
      calc |z| = r * (r⁻¹ * |z|) := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
        _ ≤ r * τ := mul_le_mul_of_nonneg_left hmul_le hr.le
        _ = τ * r := mul_comm r τ
    rw [RealInterval.abs_hi_eq_max_abs]
    exact max_le (hpt I.lo I.mem_lo) (hpt I.hi I.mem_hi)
  exact ⟨hcoord hei.1, hcoord hei.2⟩

/-- **Radius-zero contradiction (`\label{eq:21}`, `path-continuation.tex:1076-1090`)**:
if `t k → s ∈ I`, `y k → Z_s`, `A k → df_s(Z_s)⁻¹`, `r k → 0` (`r k > 0`), and `u k → 0`
(`0 < u k < 1`), it is impossible that for every `k`, `(y k, r k, A k)` passes `algoM` at
`τ = 1 / 8` while `(y k, 2 * r k, A k)` fails `algoM` at `τ = 1 / 8`. -/
theorem eq21_contradiction {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {ζ : Fin n → ℂ} {s : ℝ}
    (hsI : s ∈ maximalInterval F_circ.toMvPolynomial ζ)
    {t : ℕ → ℝ} {y : ℕ → Fin n → ℂ} {r : ℕ → ℝ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {u : ℕ → ℝ} (hr0 : ∀ k, 0 < r k) (hu0 : ∀ k, 0 < u k) (hu1 : ∀ k, u k < 1)
    (ht : Tendsto t atTop (𝓝 s))
    (hy : Tendsto y atTop (𝓝 (maximalCurve F_circ.toMvPolynomial ζ s)))
    (hr_zero : Tendsto r atTop (𝓝 0))
    (hA : Tendsto A atTop
      (𝓝 (polyJac F_circ.toMvPolynomial s (maximalCurve F_circ.toMvPolynomial ζ s))⁻¹))
    (hu_zero : Tendsto u atTop (𝓝 0))
    (hM_yes : ∀ k, algoM mInt (u k) (hu0 k) (hu1 k)
      ((F_circ.specializeParam (t k : ℂ)).evalBox mInt (u k) (hu0 k) (hu1 k))
      ((F_circ.specializeParam (t k : ℂ)).evalJacBox mInt (u k) (hu0 k) (hu1 k))
      (y k) (r k) (A k) (1 / 8) = true)
    (hM_no : ∀ k, algoM mInt (u k) (hu0 k) (hu1 k)
      ((F_circ.specializeParam (t k : ℂ)).evalBox mInt (u k) (hu0 k) (hu1 k))
      ((F_circ.specializeParam (t k : ℂ)).evalJacBox mInt (u k) (hu0 k) (hu1 k))
      (y k) (2 * r k) (A k) (1 / 8) = false) :
    False := by
  set p := F_circ.toMvPolynomial; set Z_s := maximalCurve p ζ s
  set J_s := polyJac p s Z_s
  have hJs : IsUnit J_s.det := (maximalCurve_regular hsI).2
  set R_t : ℝ := |s| + 1; set R_y : ℝ := realInfNorm Z_s + 1
  set R_in : ℝ := R_t + 2 * R_y + 4
  have hRt : 0 ≤ R_t := by dsimp [R_t]; positivity
  have hRy : 0 ≤ R_y := by dsimp [R_y]; linarith [realInfNorm_nonneg Z_s]
  have hRin : 0 ≤ R_in := by dsimp [R_in]; positivity
  set M_A : ℝ := realInfMatNorm J_s⁻¹ + 1
  have hMA : 0 ≤ M_A := add_nonneg (realInfMatNorm_nonneg _) zero_le_one
  have ht_ev : ∀ᶠ k in atTop, |t k| ≤ R_t := by
    filter_upwards [(Metric.tendsto_nhds.mp ht) 1 zero_lt_one] with k hk
    rw [Real.dist_eq] at hk; dsimp [R_t]; linarith [abs_sub_abs_le_abs_sub (t k) s]
  have hy_ev : ∀ᶠ k in atTop, realInfNorm (y k) ≤ R_y := by
    filter_upwards [(Metric.tendsto_nhds.mp hy) 1 zero_lt_one] with k hk
    have h1 : realInfNorm (y k - Z_s) ≤ 1 :=
      (realInfNorm_equiv_pi_norm _).1.trans (by simpa [dist_eq_norm] using hk.le)
    have htri := realInfNorm_add_le (y k - Z_s) Z_s
    rw [sub_add_cancel] at htri; dsimp [R_y]; linarith
  have h2r_le1 : ∀ᶠ k in atTop, 2 * r k ≤ 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp hr_zero) (1 / 2 : ℝ) (by norm_num)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr0 k)] at hk; linarith
  have hAn_ev : ∀ᶠ k in atTop, realInfMatNorm (A k) ≤ M_A := by
    filter_upwards [(Metric.tendsto_nhds.mp
      ((continuous_realInfMatNorm n).tendsto J_s⁻¹ |>.comp hA)) 1 zero_lt_one] with k hk
    rw [Real.dist_eq, Function.comp_apply] at hk
    dsimp [M_A]; linarith [(abs_le.mp hk.le).2]
  -- 1. Linear term `e_{2r}` has box norm ≤ (1 / 16) * (1 + u_k) + u_k → 1 / 16.
  have he2r_ev : ∀ᶠ k in atTop,
      vecBoxNorm (boxVecSmulReal mInt (u k) (hu0 k) (hu1 k)
        (mInt.boxInvPos (u k) (hu0 k) (hu1 k) (2 * r k))
        (mInt.boxMatMulVec (u k) (hu0 k) (hu1 k) (singletonMatBox (A k))
          ((F_circ.specializeParam (t k : ℂ)).evalBox mInt (u k) (hu0 k) (hu1 k)
            (singletonVecBox (y k))))) ≤ (3 / 32 : ℝ) := by
    filter_upwards [(Metric.tendsto_nhds.mp hu_zero) (1 / 64 : ℝ) (by norm_num)] with k hk
    have hu_small : u k ≤ 1 / 64 := by
      have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_pos (hu0 k)] at h
    have hw_bd := vecBoxNorm_eval_le_of_algoM mInt (hu0 k) (hu1 k)
      ((F_circ.specializeParam (t k : ℂ)).evalBox mInt (u k) (hu0 k) (hu1 k))
      ((F_circ.specializeParam (t k : ℂ)).evalJacBox mInt (u k) (hu0 k) (hu1 k))
      (hr0 k) (by norm_num : (0 : ℝ) ≤ 1 / 8) (hM_yes k)
    set w := mInt.boxMatMulVec (u k) (hu0 k) (hu1 k) (singletonMatBox (A k))
      ((F_circ.specializeParam (t k : ℂ)).evalBox mInt (u k) (hu0 k) (hu1 k)
        (singletonVecBox (y k)))
    set I₁ := mInt.boxInvPos (u k) (hu0 k) (hu1 k) (2 * r k)
    have h2r0 : 0 < 2 * r k := by linarith [hr0 k]
    have hI₁_bd : I₁.abs.hi ≤ (2 * r k)⁻¹ * (1 + u k) := by
      have hpt : ∀ z, I₁.mem z → |z| ≤ (2 * r k)⁻¹ * (1 + u k) := fun z hz ↦ by
        have h1 := abs_sub_abs_le_abs_sub z (2 * r k)⁻¹
        have h2 := mInt.boxInvPos_bound (hu0 k) (hu1 k) h2r0 z hz
        rw [abs_of_pos (inv_pos.mpr h2r0)] at h1; linarith
      rw [RealInterval.abs_hi_eq_max_abs]; exact max_le (hpt I₁.lo I₁.mem_lo) (hpt I₁.hi I₁.mem_hi)
    have hM₁_nn : 0 ≤ (2 * r k)⁻¹ * (1 + u k) :=
      mul_nonneg (inv_nonneg.mpr h2r0.le) (by linarith [hu0 k])
    have hM12 : (2 * r k)⁻¹ * (1 + u k) * ((1 / 8 : ℝ) * r k) = (1 / 16 : ℝ) * (1 + u k) := by
      rw [mul_inv]
      calc (2 : ℝ)⁻¹ * (r k)⁻¹ * (1 + u k) * (1 / 8 * r k)
          = (1 + u k) * (2 : ℝ)⁻¹ * (1 / 8 : ℝ) * ((r k)⁻¹ * r k) := by ring
        _ = (1 / 16 : ℝ) * (1 + u k) := by rw [inv_mul_cancel₀ (hr0 k).ne', mul_one]; ring
    rw [vecBoxNorm_le_iff (by norm_num)]; intro i
    have hwi := (vecBoxNorm_le_iff (mul_nonneg (by norm_num) (hr0 k).le)).mp hw_bd i
    have hre := abs_hi_boxMul_le mInt (hu0 k) (hu1 k) hM₁_nn
      (mul_nonneg (by norm_num) (hr0 k).le) hI₁_bd hwi.1
    have him := abs_hi_boxMul_le mInt (hu0 k) (hu1 k) hM₁_nn
      (mul_nonneg (by norm_num) (hr0 k).le) hI₁_bd hwi.2
    rw [hM12, max_eq_left (by linarith [hu1 k]), one_mul] at hre him
    rw [boxVecSmulReal_apply, mInt.boxSmulRealInterval_re, mInt.boxSmulRealInterval_im]
    exact ⟨by linarith, by linarith⟩
  -- 2. Quadratic/perturbation term `delta * B` at `2 * r k` converges to `0`.
  let delta2 : ℕ → Matrix (Fin n) (Fin n) ComplexRectInterval := fun k ↦
    boxMatSub mInt (u k) (hu0 k) (hu1 k) (idMatBox n)
      (mInt.boxMatMul (u k) (hu0 k) (hu1 k) (singletonMatBox (A k))
        ((F_circ.specializeParam (t k : ℂ)).evalJacBox mInt (u k) (hu0 k) (hu1 k)
          (centeredUnitVecBox mInt (u k) (hu0 k) (hu1 k) (y k) (2 * r k))))
  have hdelta_zero : ∀ i j : Fin n,
      Tendsto (fun k ↦ complexBoxNorm (delta2 k i j)) atTop (𝓝 0) := fun i j ↦ by
    obtain ⟨L_j, hLj, hlip_j⟩ :=
      (F_circ.partialCircuit (Fin.succ j)).evalBox_lipschitz_on_bounded mInt hRin
    set M_col : ℝ := realInfNorm ((F_circ.partialCircuit (Fin.succ j)).eval
      (Fin.cons (s : ℂ) Z_s)) + 2
    have hMcol : 0 ≤ M_col := by
      dsimp [M_col]; linarith [realInfNorm_nonneg ((F_circ.partialCircuit (Fin.succ j)).eval
        (Fin.cons (s : ℂ) Z_s))]
    obtain ⟨M_P, C_P, hMP, hCP, hmv_P⟩ := boxMatMulVec_singleton_bounds mInt (n := n) hMA hMcol
    have hpair_tendsto : Tendsto (fun k ↦ Fin.cons (α := fun _ ↦ ℂ) (t k : ℂ) (y k)) atTop
        (𝓝 (Fin.cons (α := fun _ ↦ ℂ) (s : ℂ) Z_s)) := by
      rw [tendsto_pi_nhds]; intro v
      refine Fin.cases ?_ (fun l ↦ (tendsto_pi_nhds.mp hy) l) v
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht
    have hcol_pt : ∀ᶠ k in atTop, realInfNorm ((F_circ.partialCircuit (Fin.succ j)).eval
        (Fin.cons (t k : ℂ) (y k))) ≤
        realInfNorm ((F_circ.partialCircuit (Fin.succ j)).eval (Fin.cons (s : ℂ) Z_s)) + 1 := by
      have hct :=
        ((F_circ.partialCircuit (Fin.succ j)).contDiff_eval.continuous.tendsto _).comp
          hpair_tendsto
      filter_upwards [(Metric.tendsto_nhds.mp hct) 1 zero_lt_one] with k hk
      have h1 : realInfNorm ((F_circ.partialCircuit (Fin.succ j)).eval
          (Fin.cons (t k : ℂ) (y k)) -
          (F_circ.partialCircuit (Fin.succ j)).eval (Fin.cons (s : ℂ) Z_s)) ≤ 1 :=
        (realInfNorm_equiv_pi_norm _).1.trans (by simpa [dist_eq_norm] using hk.le)
      have htri := realInfNorm_add_le
        ((F_circ.partialCircuit (Fin.succ j)).eval (Fin.cons (t k : ℂ) (y k)) -
          (F_circ.partialCircuit (Fin.succ j)).eval (Fin.cons (s : ℂ) Z_s))
        ((F_circ.partialCircuit (Fin.succ j)).eval (Fin.cons (s : ℂ) Z_s))
      rw [sub_add_cancel] at htri; linarith
    have hw_col0 : Tendsto (fun k ↦ L_j * (2 * (2 * r k) + (2 * R_y + 7) * u k))
        atTop (𝓝 0) := by
      simpa using (((hr_zero.const_mul 2).const_mul 2).add
        (hu_zero.const_mul (2 * R_y + 7))).const_mul L_j
    have hw_col1 : ∀ᶠ k in atTop, L_j * (2 * (2 * r k) + (2 * R_y + 7) * u k) ≤ 1 := by
      filter_upwards [(Metric.tendsto_nhds.mp hw_col0) 1 zero_lt_one] with k hk
      have hnn : 0 ≤ L_j * (2 * (2 * r k) + (2 * R_y + 7) * u k) :=
        mul_nonneg hLj (add_nonneg (by linarith [hr0 k]) (mul_nonneg (by linarith) (hu0 k).le))
      have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    set B_d := max 1 M_P
    let J_at : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ polyJac p (t k) (y k)
    have hij_zero : Tendsto (fun k ↦ ‖((1 : Matrix (Fin n) (Fin n) ℂ) - A k * J_at k) i j‖)
        atTop (𝓝 0) := by
      have hm_ij : Tendsto (fun k ↦ (1 : Matrix (Fin n) (Fin n) ℂ) - A k * J_at k)
          atTop (𝓝 0) := by
        have hJ_ten : Tendsto J_at atTop (𝓝 J_s) := by
          have hp : Tendsto (fun k ↦ (t k, y k)) atTop (𝓝 (s, Z_s)) := by
            rw [nhds_prod_eq]; exact ht.prodMk hy
          exact (continuous_polyJac p).continuousAt.tendsto.comp hp
        have hmul : Tendsto (fun k ↦ A k * J_at k) atTop (𝓝 1) := by
          rw [← Matrix.nonsing_inv_mul J_s hJs]; exact hA.mul hJ_ten
        simpa only [sub_self] using
          (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℂ))).sub hmul
      have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have hij := (hcont.tendsto 0 |>.comp hm_ij).norm
      simpa only [Function.comp_apply, Matrix.zero_apply, norm_zero] using hij
    let w_up : ℕ → ℝ := fun k ↦
      C_P * (L_j * (2 * (2 * r k) + (2 * R_y + 7) * u k) + u k) + 2 * B_d * u k
    have hup_zero : Tendsto (fun k ↦ ‖((1 : Matrix (Fin n) (Fin n) ℂ) - A k * J_at k) i j‖ +
        w_up k) atTop (𝓝 0) := by
      have hw0 : Tendsto w_up atTop (𝓝 0) := by
        simpa [w_up] using ((hw_col0.add hu_zero).const_mul C_P).add (hu_zero.const_mul (2 * B_d))
      simpa using hij_zero.add hw0
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ complexBoxNorm_nonneg _) ?_ hup_zero
    filter_upwards [ht_ev, hy_ev, h2r_le1, hAn_ev, hcol_pt, hw_col1]
      with k htk hyk h2rk hAk hcpt hw1
    set uk := u k; set rk2 := 2 * r k; set yk := y k; set Ak := A k
    have huk0 := hu0 k; have huk1 := hu1 k
    have hrk2_0 : 0 < rk2 := by dsimp [rk2]; linarith [hr0 k]
    set cub := centeredUnitVecBox mInt uk huk0 huk1 yk rk2
    have hcub := centeredUnitVecBox_bounds mInt huk0 huk1 hrk2_0 h2rk hRy hyk
    set consCub :=
      Fin.cons (α := fun _ ↦ ComplexRectInterval) (ComplexRectInterval.singleton (t k : ℂ)) cub
    have hconsCub_n : vecBoxNorm consCub ≤ R_in := by
      rw [vecBoxNorm_le_iff hRin]; intro v
      refine Fin.cases (motive := fun w ↦
        (consCub w).re.abs.hi ≤ R_in ∧ (consCub w).im.abs.hi ≤ R_in) ?_ ?_ v
      · simp only [consCub, Fin.cons_zero, ComplexRectInterval.singleton_re,
          ComplexRectInterval.singleton_im, RealInterval.abs_hi_eq_max_abs,
          RealInterval.singleton_lo, RealInterval.singleton_hi, Complex.ofReal_re,
          Complex.ofReal_im, abs_zero, max_self]
        exact ⟨by dsimp [R_in]; linarith [htk], by dsimp [R_in]; positivity⟩
      · intro l
        have hl := (vecBoxNorm_le_iff (by positivity : 0 ≤ 2 * R_y + 4)).mp hcub.1 l
        exact ⟨hl.1.trans (by dsimp [R_in]; linarith), hl.2.trans (by dsimp [R_in]; linarith)⟩
    have hconsCub_w : vecBoxWidth consCub ≤ 2 * rk2 + (2 * R_y + 6) * uk := by
      rw [vecBoxWidth_le_iff (by positivity)]; intro v
      refine Fin.cases (motive := fun w ↦
        (consCub w).re.wid ≤ 2 * rk2 + (2 * R_y + 6) * uk ∧
        (consCub w).im.wid ≤ 2 * rk2 + (2 * R_y + 6) * uk) ?_ ?_ v
      · simp only [consCub, Fin.cons_zero, ComplexRectInterval.singleton_re,
          ComplexRectInterval.singleton_im, RealInterval.wid_singleton]
        constructor <;> positivity
      · intro l
        exact (vecBoxWidth_le_iff (by positivity : 0 ≤ 2 * rk2 + (2 * R_y + 6) * uk)).mp
          hcub.2 l
    set col := (F_circ.partialCircuit (Fin.succ j)).evalBox mInt uk huk0 huk1 consCub
    have hcol_w : vecBoxWidth col ≤ L_j * (2 * rk2 + (2 * R_y + 7) * uk) :=
      ((hlip_j huk0 huk1 hconsCub_n hconsCub_n).1).trans
        (mul_le_mul_of_nonneg_left (by linarith [hconsCub_w]) hLj)
    have hyk_cub : memVecBox cub yk := by
      have h := memVecBox_centeredUnitVecBox mInt huk0 huk1 (x := yk) (r := rk2) (v := 0)
        (by rw [realInfNorm_zero]; exact zero_le_one)
      rwa [smul_zero, add_zero] at h
    have hyk_cons : memVecBox consCub (Fin.cons (t k : ℂ) yk) :=
      Fin.cases (⟨(RealInterval.mem_singleton _ _).mpr rfl,
        (RealInterval.mem_singleton _ _).mpr rfl⟩) hyk_cub
    have hcol_n : vecBoxNorm col ≤ M_col := by
      have h := vecBoxNorm_le_realInfNorm_add_vecBoxWidth
        ((F_circ.partialCircuit (Fin.succ j)).memVecBox_evalBox mInt huk0 huk1 hyk_cons)
      have hw_le1 := hcol_w.trans hw1
      dsimp [M_col]; linarith
    have hP_bd := hmv_P huk0 huk1 hAk hcol_n
    have hP_eq : mInt.boxMatMul uk huk0 huk1 (singletonMatBox Ak)
        ((F_circ.specializeParam (t k : ℂ)).evalJacBox mInt uk huk0 huk1 cub) i j =
        mInt.boxMatMulVec uk huk0 huk1 (singletonMatBox Ak) col i := by
      dsimp only [col]
      rw [mInt.boxMatMul_apply, mInt.boxMatMulVec_apply]; congr 1; funext l; congr 1
      rw [← paramEvalJacBox_singleton, paramEvalJacBox_apply, ofRealInterval_singleton]
    have hP_n : complexBoxNorm (mInt.boxMatMul uk huk0 huk1 (singletonMatBox Ak)
        ((F_circ.specializeParam (t k : ℂ)).evalJacBox mInt uk huk0 huk1 cub) i j) ≤ M_P := by
      rw [hP_eq]; have hn := (vecBoxNorm_le_iff hMP).mp hP_bd.1 i
      rw [complexBoxNorm_def]; exact max_le hn.1 hn.2
    have hP_w : complexBoxWidth (mInt.boxMatMul uk huk0 huk1 (singletonMatBox Ak)
        ((F_circ.specializeParam (t k : ℂ)).evalJacBox mInt uk huk0 huk1 cub) i j) ≤
        C_P * (L_j * (2 * rk2 + (2 * R_y + 7) * uk) + uk) := by
      rw [hP_eq]
      have hcw_le : vecBoxWidth col + uk ≤ L_j * (2 * rk2 + (2 * R_y + 7) * uk) + uk :=
        add_le_add hcol_w le_rfl
      have hw_rhs := hP_bd.2.trans (mul_le_mul_of_nonneg_left hcw_le hCP)
      have hpos : 0 ≤ L_j * (2 * rk2 + (2 * R_y + 7) * uk) + uk := by positivity
      have hw := (vecBoxWidth_le_iff (mul_nonneg hCP hpos)).mp hw_rhs i
      rw [complexBoxWidth_def]; exact max_le hw.1 hw.2
    have hid_n : complexBoxNorm (idMatBox n i j) ≤ 1 := by
      rw [idMatBox_apply, ← singletonMatBox_apply]
      exact (singleton_complexBoxNorm_le_mat 1 i j).trans
        (by rw [realInfMatNorm_def, complexMatCLM_one]; exact ContinuousLinearMap.norm_id_le)
    have hid_w : complexBoxWidth (idMatBox n i j) = 0 := by
      rw [idMatBox_apply]; exact singleton_complexBoxWidth_zero _
    have hsub_w : complexBoxWidth (delta2 k i j) ≤ w_up k := by
      dsimp only [delta2]; rw [boxMatSub_apply]
      have hc := (cbox_sub_bounds mInt huk0 huk1 (le_max_left 1 M_P) (le_max_left 1 M_P)
        (le_max_right 1 M_P) hid_n hP_n).2
      rw [hid_w, zero_add] at hc
      dsimp only [w_up, B_d, uk, rk2] at hc hP_w ⊢; linarith
    have hmem_d : (delta2 k i j).mem (((1 : Matrix (Fin n) (Fin n) ℂ) - Ak * J_at k) i j) := by
      have hJ_spec : TauCeti.jacobiMatrixAt
          (F_circ.specializeParam (t k : ℂ)).toMvPolynomial yk = J_at k := by
        ext a b; rw [ArithCircuit.jacobiMatrixAt_specializeParam]; rfl
      rw [← hJ_spec]
      exact memMatBox_boxMatSub mInt huk0 huk1 (memMatBox_idMatBox n)
        (mInt.memMatBox_boxMatMul huk0 huk1 ((memMatBox_singletonMatBox_iff Ak Ak).mpr rfl)
          ((F_circ.specializeParam (t k : ℂ)).memMatBox_evalJacBox mInt huk0 huk1 hyk_cub)) i j
    exact (complexBoxNorm_le_norm_add_width hmem_d).trans (by linarith)
  set ε_rem : ℝ := min (1 / 4) ((1 / 256 : ℝ) / ((n : ℝ) + 1))
  have hε_pos : 0 < ε_rem := by positivity
  have hdelta_all : ∀ᶠ k in atTop, ∀ i j : Fin n, complexBoxNorm (delta2 k i j) ≤ ε_rem :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      filter_upwards [(Metric.tendsto_nhds.mp (hdelta_zero i j)) ε_rem hε_pos] with k hk
      have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (complexBoxNorm_nonneg _)] at h
  have hu_small : ∀ᶠ k in atTop, 4 * u k ≤ ε_rem ∧
      (4 : ℝ) ^ n * u k ≤ (1 / 256 : ℝ) ∧ u k ≤ (1 / 64 : ℝ) := by
    set η := min (ε_rem / 4) (min ((1 / 256 : ℝ) / (4 : ℝ) ^ n) (1 / 64 : ℝ))
    filter_upwards [(Metric.tendsto_nhds.mp hu_zero) η (by positivity)] with k hk
    have hu_le : u k ≤ η := by
      have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_pos (hu0 k)] at h
    refine ⟨by linarith [hu_le.trans (min_le_left _ _)], ?_,
      hu_le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    exact (mul_le_mul_of_nonneg_left
      (hu_le.trans ((min_le_right _ _).trans (min_le_left _ _))) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
  have hn_eps : (n : ℝ) * (3 * ε_rem) ≤ (3 / 256 : ℝ) := by
    have hle : ε_rem ≤ (1 / 256 : ℝ) / ((n : ℝ) + 1) := min_le_right _ _
    have h1 : (n : ℝ) * ε_rem ≤ ((n : ℝ) + 1) * ((1 / 256 : ℝ) / ((n : ℝ) + 1)) :=
      mul_le_mul (by linarith) hle hε_pos.le (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith
  have hB_ev : ∀ᶠ k in atTop, vecBoxNorm
      (mInt.boxMatMulVec (u k) (hu0 k) (hu1 k) (delta2 k) (unitVecBox n)) ≤ (1 / 64 : ℝ) := by
    filter_upwards [hdelta_all, hu_small] with k hdall husm
    have hε4 : ε_rem ≤ 1 / 4 := min_le_left _ _
    rw [vecBoxNorm_le_iff (by norm_num)]; intro i; rw [mInt.boxMatMulVec_apply]
    have hterm : ∀ j : Fin n, complexBoxNorm
        (mInt.boxCMul (u k) (hu0 k) (hu1 k) (delta2 k i j) (unitVecBox n j)) ≤ 3 * ε_rem :=
      fun j ↦ by
        have hunit : complexBoxNorm (unitVecBox n j) ≤ 1 := by
          have hu : unitVecBox n j = ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩ := rfl
          rw [hu, complexBoxNorm_def]; simp
        have hm_bd := (cbox_mul_bounds mInt (hu0 k) (hu1 k) hε_pos.le zero_le_one
          (hdall i j) hunit).1
        rw [mul_one, mul_one, max_eq_left (by linarith : ε_rem ≤ 1)] at hm_bd
        have h1 : (3 * 1 + ε_rem) * u k ≤ 4 * u k :=
          mul_le_mul_of_nonneg_right (by linarith) (hu0 k).le
        linarith [husm.1]
    have hsum := cbox_sum_small_norm mInt (hu0 k) (hu1 k) n
      (by positivity : 0 ≤ 3 * ε_rem) (by linarith) hterm
    have hri : complexBoxNorm (mInt.boxCSum (u k) (hu0 k) (hu1 k) n
        (fun j ↦ mInt.boxCMul (u k) (hu0 k) (hu1 k) (delta2 k i j) (unitVecBox n j))) ≤
        (1 / 64 : ℝ) := by linarith [husm.2.1]
    exact ⟨(le_max_left _ _).trans hri, (le_max_right _ _).trans hri⟩
  obtain ⟨k, hke, hkB, hku⟩ := (he2r_ev.and (hB_ev.and hu_small)).exists
  have hM_true : algoM mInt (u k) (hu0 k) (hu1 k)
      ((F_circ.specializeParam (t k : ℂ)).evalBox mInt (u k) (hu0 k) (hu1 k))
      ((F_circ.specializeParam (t k : ℂ)).evalJacBox mInt (u k) (hu0 k) (hu1 k))
      (y k) (2 * r k) (A k) (1 / 8) = true := by
    set ne_k := AdaptiveIntervalModel.boxVecNeg
      (boxVecSmulReal mInt (u k) (hu0 k) (hu1 k)
        (mInt.boxInvPos (u k) (hu0 k) (hu1 k) (2 * r k))
        (mInt.boxMatMulVec (u k) (hu0 k) (hu1 k) (singletonMatBox (A k))
          ((F_circ.specializeParam (t k : ℂ)).evalBox mInt (u k) (hu0 k) (hu1 k)
            (singletonVecBox (y k)))))
    set rem_k := mInt.boxMatMulVec (u k) (hu0 k) (hu1 k) (delta2 k) (unitVecBox n)
    rw [algoM_eq_true_iff, algoMBox_def, vecBoxNorm_le_iff (by norm_num)]
    intro i; rw [mInt.boxVecAdd_apply]
    have hne_norm : vecBoxNorm ne_k ≤ 3 / 32 := by rw [vecBoxNorm_boxVecNeg]; exact hke
    have hAi := (vecBoxNorm_le_iff (by norm_num)).mp hne_norm i
    have hBi := (vecBoxNorm_le_iff (by norm_num)).mp hkB i
    have hAn : complexBoxNorm (ne_k i) ≤ 3 / 32 := by
      rw [complexBoxNorm_def]; exact max_le hAi.1 hAi.2
    have hBn : complexBoxNorm (rem_k i) ≤ 1 / 64 := by
      rw [complexBoxNorm_def]; exact max_le hBi.1 hBi.2
    have hadd := (cbox_add_bounds mInt (hu0 k) (hu1 k) le_rfl (by norm_num : (3 / 32 : ℝ) ≤ 1)
      (by norm_num : (1 / 64 : ℝ) ≤ 1) hAn hBn).1
    have htot : complexBoxNorm (mInt.boxCAdd (u k) (hu0 k) (hu1 k) (ne_k i) (rem_k i)) ≤
        1 / 8 := hadd.trans (by linarith [hku.2.2])
    exact ⟨(le_max_left _ _).trans htot, (le_max_right _ _).trans htot⟩
  exact absurd hM_true (by rw [hM_no k]; decide)

/-- Preconditioner convergence along any sequence of `refineBox` steps whose output radii tend
to `0`: whenever `r_in (k + 1) = (out k).s`, `A_in (k + 1) = (out k).U`, `t k → s ∈ I`,
`u k → 0`, and `(out k).s → 0`, the matrices `(out k).U` converge to `(polyJac F s Z_s)⁻¹`. -/
theorem refineBox_precond_tendsto_of_r_zero {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {ζ : Fin n → ℂ} {s : ℝ}
    (hsI : s ∈ maximalInterval F_circ.toMvPolynomial ζ)
    {t : ℕ → ℝ} {y U : ℕ → _} {r_in r_out u : ℕ → ℝ}
    (hr_in0 : 0 < r_in 0) (hr_out0 : ∀ k, 0 < r_out k)
    (hu0 : ∀ k, 0 < u k) (hu1 : ∀ k, u k < 1)
    (hr_step : ∀ k, r_in (k + 1) = r_out k)
    (hstep_or : ∀ k, U k = refinePrecond (F_circ.specializeParam (t k : ℂ)) mInt (u k) (hu0 k)
      (hu1 k) (y k) ∨ (r_in k ≤ r_out k ∧ (∀ k', k' = k + 1 → U k' = U k)))
    (hU_chain : ∀ k, r_in (k + 1) ≤ r_out (k + 1) →
      (U (k + 1) = refinePrecond (F_circ.specializeParam (t (k + 1) : ℂ)) mInt (u (k + 1))
        (hu0 (k + 1)) (hu1 (k + 1)) (y (k + 1)) ∨ U (k + 1) = U k))
    (ht : Tendsto t atTop (𝓝 s))
    (hy_mem : ∀ k, realInfNorm (maximalCurve F_circ.toMvPolynomial ζ (t k) - y k) ≤ r_out k)
    (hr_zero : Tendsto r_out atTop (𝓝 0))
    (hu_zero : Tendsto u atTop (𝓝 0)) :
    Tendsto U atTop
      (𝓝 (polyJac F_circ.toMvPolynomial s (maximalCurve F_circ.toMvPolynomial ζ s))⁻¹) := by
  classical
  let P : ℕ → Prop := fun k ↦
    U k = refinePrecond (F_circ.specializeParam (t k : ℂ)) mInt (u k) (hu0 k) (hu1 k) (y k)
  have hchain : ∀ k, P k ∨ (r_in k ≤ r_out k ∧ (k = 0 ∨ ∀ m, k = m + 1 → U k = U m)) := by
    intro k
    rcases hstep_or k with hP | ⟨hr_le, _⟩
    · exact Or.inl hP
    · rcases k with _ | m
      · exact Or.inr ⟨hr_le, Or.inl rfl⟩
      · rcases hU_chain m hr_le with hP' | hUeq
        · exact Or.inl hP'
        · exact Or.inr ⟨hr_le, Or.inr fun _ h ↦ by cases h; exact hUeq⟩
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hr_zero) (r_in 0) hr_in0
  have hex_P : ∀ k ≥ K₀, ∃ j ≤ k, P j := fun k hk ↦ by
    by_contra hnone
    push Not at hnone
    have hle : ∀ m ≤ k, r_in 0 ≤ r_out m := fun m hm ↦ by
      induction m with
      | zero =>
        rcases hchain 0 with hP0 | ⟨hr0, _⟩
        · exact absurd hP0 (hnone 0 (Nat.zero_le _))
        · exact hr0
      | succ m ih =>
        rcases hchain (m + 1) with hPm | ⟨hrm, _⟩
        · exact absurd hPm (hnone (m + 1) hm)
        · exact (ih (Nat.le_of_succ_le hm)).trans ((hr_step m).symm ▸ hrm)
    have hlt : r_out k < r_in 0 := by
      have hk' := hK₀ k hk; rw [Real.dist_eq, sub_zero, abs_of_pos (hr_out0 k)] at hk'; exact hk'
    linarith [hle k le_rfl]
  let idx : ℕ → ℕ := fun k ↦
    if h : ((Finset.range (k + 1)).filter P).Nonempty then
      ((Finset.range (k + 1)).filter P).max' h
    else 0
  have hidx_spec : ∀ k ≥ K₀, idx k ≤ k ∧ P (idx k) ∧ (∀ m, idx k < m → m ≤ k → ¬ P m) :=
    fun k hk ↦ by
      obtain ⟨j0, hj0_le, hj0_P⟩ := hex_P k hk
      have hne : ((Finset.range (k + 1)).filter P).Nonempty :=
        ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj0_le), hj0_P⟩⟩
      have hidx_eq : idx k = ((Finset.range (k + 1)).filter P).max' hne := by
        dsimp only [idx]; split_ifs; rfl
      have hmem := hidx_eq ▸ Finset.max'_mem ((Finset.range (k + 1)).filter P) hne
      rw [Finset.mem_filter, Finset.mem_range] at hmem
      refine ⟨Nat.lt_succ_iff.mp hmem.1, hmem.2, fun m hm1 hm2 hPm ↦ ?_⟩
      have hle := hidx_eq ▸ Finset.le_max' ((Finset.range (k + 1)).filter P) m
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm2), hPm⟩)
      omega
  have hprop_ev : ∀ k ≥ K₀, r_out (idx k) ≤ r_out k ∧ U k = U (idx k) := fun k hk ↦ by
    obtain ⟨hjle, _, hnoP⟩ := hidx_spec k hk
    suffices h : ∀ d, idx k + d ≤ k →
        r_out (idx k) ≤ r_out (idx k + d) ∧ U (idx k + d) = U (idx k) by
      obtain ⟨h1, h2⟩ := h (k - idx k) (by omega)
      rw [Nat.add_sub_cancel' hjle] at h1 h2; exact ⟨h1, h2⟩
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      obtain ⟨hs1, hu1'⟩ := ih (by omega)
      have hnot : ¬ P (idx k + d + 1) := hnoP (idx k + d + 1) (by omega) hd
      rcases hchain (idx k + d + 1) with hP' | ⟨hr_le, hU_or⟩
      · exact absurd hP' hnot
      · refine ⟨hs1.trans ((hr_step (idx k + d)).symm ▸ hr_le), ?_⟩
        rcases hU_or with hzero | hsucc
        · omega
        · rw [← add_assoc, hsucc (idx k + d) rfl, hu1']
  have hidx_atTop : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]; intro N
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hr_zero) (r_out N) (hr_out0 N)
    refine ⟨max K₀ (max N K₁), fun k hk ↦ ?_⟩
    by_contra hlt
    have hk₀ : k ≥ K₀ := (le_max_left _ _).trans hk
    have hkN : N ≤ k := (le_max_left N K₁ |>.trans (le_max_right _ _)).trans hk
    have hk₁ : k ≥ K₁ := (le_max_right N K₁ |>.trans (le_max_right _ _)).trans hk
    obtain ⟨_, _, hnoP⟩ := hidx_spec k hk₀
    have hnot_all : ∀ m, N < m → m ≤ k → ¬ P m :=
      fun m hNm hmk ↦ hnoP m ((lt_of_not_ge hlt).trans hNm) hmk
    have hle_Nk : r_out N ≤ r_out k := by
      suffices h : ∀ d, N + d ≤ k → r_out N ≤ r_out (N + d) by
        simpa [Nat.add_sub_cancel' hkN] using h (k - N) (by omega)
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        rcases hchain (N + d + 1) with hP' | ⟨hr_le, _⟩
        · exact absurd hP' (hnot_all (N + d + 1) (by omega) hd)
        · exact (ih (by omega)).trans ((hr_step (N + d)).symm ▸ hr_le)
    have hlt_Nk : r_out k < r_out N := by
      have hk' := hK₁ k hk₁; rw [Real.dist_eq, sub_zero, abs_of_pos (hr_out0 k)] at hk'; exact hk'
    linarith
  have hZt_idx : Tendsto (fun k ↦ maximalCurve F_circ.toMvPolynomial ζ (t (idx k))) atTop
      (𝓝 (maximalCurve F_circ.toMvPolynomial ζ s)) := by
    have hZc : ContinuousAt (maximalCurve F_circ.toMvPolynomial ζ) s :=
      (continuousOn_maximalCurve F_circ.toMvPolynomial ζ).continuousAt
        ((isOpen_maximalInterval F_circ.toMvPolynomial ζ).mem_nhds hsI)
    exact (hZc.tendsto.comp ht).comp hidx_atTop
  have hr_idx_zero : Tendsto (fun k ↦ r_out (idx k)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ (hr_out0 (idx k)).le) ?_ hr_zero
    filter_upwards [eventually_ge_atTop K₀] with k hk; exact (hprop_ev k hk).1
  have hy_idx : Tendsto (fun k ↦ y (idx k)) atTop (𝓝 (maximalCurve F_circ.toMvPolynomial ζ s)) := by
    have hdiff : Tendsto (fun k ↦ y (idx k) - maximalCurve F_circ.toMvPolynomial ζ (t (idx k)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm ?_ (by simpa using hr_idx_zero.const_mul 2)
      intro k
      have h1 : ‖y (idx k) - maximalCurve F_circ.toMvPolynomial ζ (t (idx k))‖ ≤
          2 * realInfNorm (y (idx k) - maximalCurve F_circ.toMvPolynomial ζ (t (idx k))) :=
        (realInfNorm_equiv_pi_norm _).2
      rw [realInfNorm_sub_comm] at h1; linarith [hy_mem (idx k)]
    simpa using hdiff.add hZt_idx
  have hJs :
      IsUnit (polyJac F_circ.toMvPolynomial s (maximalCurve F_circ.toMvPolynomial ζ s)).det :=
    (maximalCurve_regular hsI).2
  have hU_idx := tendsto_paramRefinePrecond F_circ mInt hJs (fun k ↦ hu0 (idx k))
    (fun k ↦ hu1 (idx k)) (ht.comp hidx_atTop) hy_idx (hu_zero.comp hidx_atTop)
  refine hU_idx.congr' ?_
  filter_upwards [eventually_ge_atTop K₀] with k hk
  obtain ⟨_, hPidx, _⟩ := hidx_spec k hk
  rw [(hprop_ev k hk).2]; exact hPidx.symm

/-- Geometric step-size and working-precision convergence for an infinite trajectory `t_k < 1`
advancing by `t (k + 1) = t k + h (k + 1)` with maximum growth factor `c ≥ 1` (`c = 2` for
`algo:track` and `c = 5 / 4` for `algo:track:fast`). -/
theorem geom_step_tendsto_zero {t h u : ℕ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hh : ∀ k, 0 < h k) (ht_step : ∀ k, t (k + 1) = t k + h (k + 1))
    (ht_lt1 : ∀ k, t k < 1) (hu0 : ∀ k, 0 < u k) (hu_mono : ∀ k, u (k + 1) ≤ u k)
    (hu_drop : ∀ k, h (k + 1) < c * h k → u (k + 1) ≤ max (u k / 2) (h (k + 1))) :
    ∃ s ∈ Set.Icc (t 0) 1,
      Tendsto t atTop (𝓝 s) ∧ Tendsto h atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 0) ∧
        (∀ K, ∃ k ≥ K, h (k + 1) < c * h k) := by
  have ht_mono : Monotone t := monotone_nat_of_le_succ fun k ↦ by
    linarith [ht_step k, hh (k + 1)]
  have ht_bdd : BddAbove (Set.range t) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (ht_lt1 k).le⟩
  set s := ⨆ k, t k
  have ht_lim : Tendsto t atTop (𝓝 s) := tendsto_atTop_ciSup ht_mono ht_bdd
  have hs_mem : s ∈ Set.Icc (t 0) 1 :=
    ⟨le_ciSup ht_bdd 0, ciSup_le fun k ↦ (ht_lt1 k).le⟩
  have hh_succ : Tendsto (fun k ↦ h (k + 1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ t (k + 1) - t k) atTop (𝓝 (s - s)) :=
      (ht_lim.comp (tendsto_add_atTop_nat 1)).sub ht_lim
    rw [sub_self] at hsub
    exact hsub.congr fun k ↦ by rw [ht_step k, add_sub_cancel_left]
  have hh_lim : Tendsto h atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hh_succ
  have hfreq : ∀ K, ∃ k ≥ K, h (k + 1) < c * h k := by
    intro K; by_contra hno; push Not at hno
    have hge : ∀ d, h K ≤ h (K + d) := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 : h (K + d) ≤ c * h (K + d) := le_mul_of_one_le_left (hh _).le hc
        exact ih.trans (h1.trans (hno (K + d) (Nat.le_add_right K d)))
    have hlt := (Metric.tendsto_nhds.mp hh_lim) (h K) (hh K)
    obtain ⟨k, hk, hlt'⟩ := (Filter.eventually_ge_atTop K |>.and hlt).exists
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh k)] at hlt'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    linarith [hge d]
  have hu_anti : Antitone u := antitone_nat_of_succ_le hu_mono
  have hu_bdd : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hu0 k).le⟩
  set L := ⨅ k, u k
  have hu_lim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hL0 : 0 ≤ L := le_ciInf fun k ↦ (hu0 k).le
  have hL_zero : L = 0 := by
    by_contra hne
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hu_lim) (L / 2) (half_pos hLpos)
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hh_succ) L hLpos
    obtain ⟨k, hk, hdrop⟩ := hfreq (max K₁ K₂)
    have hleL : L ≤ u (k + 1) := ciInf_le hu_bdd (k + 1)
    have huk_bd : u k < (3 / 2 : ℝ) * L := by
      have hk1 := hK₁ k ((le_max_left K₁ K₂).trans hk)
      rw [Real.dist_eq] at hk1; linarith [(abs_lt.mp hk1).2]
    have hhk_bd : h (k + 1) < L := by
      have hk2 := hK₂ k ((le_max_right K₁ K₂).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hh (k + 1))] at hk2; exact hk2
    rcases le_max_iff.mp (hleL.trans (hu_drop k hdrop)) with h1 | h2 <;> linarith
  rw [hL_zero] at hu_lim
  exact ⟨s, hs_mem, ht_lim, hh_lim, hu_lim, hfreq⟩

end ContractionAndSteps

end

end Papers.arxiv_2401_17973
