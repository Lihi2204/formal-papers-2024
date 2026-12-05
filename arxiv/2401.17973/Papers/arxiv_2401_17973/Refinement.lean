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

public import Papers.arxiv_2401_17973.RefinementTechnical

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# Refinement of Moore Boxes (`algo:refine`) and Theorem 4.1

Formalizes main-loop termination (`exists_refineMainLoop_stop`), the repaired radius-doubling
loop (`refineGrow`, `refineGrow_spec`), totalized `refineBox` (`RefineOutput`), and Theorem 4.1
(`thm_refine`, Section 4, `path-continuation.tex:552-858`) of *Validated numerics for algebraic
path tracking* (`arXiv:2401.17973v1`).

## Source correspondence

- Algorithm 2, `\label{algo:refine}` (`path-continuation.tex:639-677`): `RefineOutput`,
  `refineStopStep`, `refineGrow`, `refineBox`.
- Theorem 4.1 (`path-continuation.tex:684-690`): `thm_refine`, `refineBox_isMooreBox`,
  `refineBox_associatedZero`, `refineBox_algoM`, `refineBox_rep`.
- Lemma 4.2, `\label{lem:convergence-y}` (`path-continuation.tex:704-754`): `lem_convergence_y`,
  `lem_convergence_y_iter` (in `RefinementAlgo.lean`).
- Lemma 4.3, `\label{lem:track:y}` (`path-continuation.tex:757-772`): `lem_track_y`
  (in `RefinementAlgo.lean`).
- Lemma 4.4, `\label{lem:refine-technical}` (`path-continuation.tex:778-834`):
  `lem_refine_technical` (in `RefinementTechnical.lean`).

## Formalization Notes

- **Line 671 (`\label{line:refine:growloop}` of `algo:refine`, `arXiv:2401.17973v1`)**: the
  pseudocode writes `while 2s ≤ 1 and M(□f, □df, x, 2s, U, τ): s ← 2s`, testing the initial input
  center `x` instead of the refined center `y`. This contradicts the Section 4.1 prose
  (`path-continuation.tex:592-593`: *"check if, by chance, `(y, 2s, U)` is also a `τ`-Moore box"*)
  and Theorem 4.1 when `y ≠ x` and `s` has shrunk below `‖x - ζ‖ / 2` (see
  `ErratumRefine.lean`). We formalize the repaired grow-loop condition checking
  `M(□f, □df, y, 2s, U, τ)` around the current center `y`.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

/-! ### Part 4: Main-loop termination (`exists_refineMainLoop_stop`) -/

section TechnicalAndTermination

/-- Main-loop termination of Algorithm 2 (`path-continuation.tex:836-856`): starting from any
`(7/8)`-Moore box `(x, r, A)` and `τ ∈ (0, 1)`, `refineIter` reaches an iterate `k` certified by
`refineCheckM` (`algoM`). -/
theorem exists_refineMainLoop_stop {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
    ∃ k : ℕ, refineCheckM f mInt τ (refineIter f mInt r A τ st₀ k) = true := by
  classical
  obtain ⟨ζ, hζ_mem, hfζ, _, _, hpt⟩ := mooreBox_criterion f hm
  have hJζ_unit : IsUnit (TauCeti.jacobiMatrixAt f.toMvPolynomial ζ).det := (hpt ζ hζ_mem).2.1
  have hr_pos : 0 < r := ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1
  set J_ζ := TauCeti.jacobiMatrixAt f.toMvPolynomial ζ
  intro st₀; by_contra hno
  have hit_f : ∀ k, refineCheckM f mInt τ (refineIter f mInt r A τ st₀ k) = false :=
    fun k ↦ Bool.eq_false_iff.mpr fun ht ↦ hno ⟨k, ht⟩
  have hweq : ∀ k, refineWhileIter f mInt r A τ st₀ k = refineIter f mInt r A τ st₀ k := by
    intro k; induction k with
    | zero => rw [refineWhileIter_zero, refineIter_zero]
    | succ k ih =>
      rw [refineWhileIter_succ, refineIter_succ]; dsimp only; rw [ih, hit_f k]
      simp only [Bool.false_eq_true, ↓reduceIte]
  have hrun : ∀ k, refineCheckM f mInt τ (refineWhileIter f mInt r A τ st₀ k) = false :=
    fun k ↦ by rw [hweq k]; exact hit_f k
  have htech := lem_refine_technical f mInt hm hζ_mem hfζ hτ0 hτ1 hu₀0 hu₀1 hrun
  change Tendsto (fun k ↦ (refineWhileIter f mInt r A τ st₀ k).s) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (refineWhileIter f mInt r A τ st₀ k).u /
        (refineWhileIter f mInt r A τ st₀ k).s) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (refineWhileIter f mInt r A τ st₀ k).y) atTop (𝓝 ζ) ∧
      Tendsto (fun k ↦ (refineWhileIter f mInt r A τ st₀ k).U) atTop
        (𝓝 (TauCeti.jacobiMatrixAt f.toMvPolynomial ζ)⁻¹) ∧
      (∀ᶠ k in atTop, realInfNorm ((refineWhileIter f mInt r A τ st₀ k).U *ᵥ
        f.eval (refineWhileIter f mInt r A τ st₀ k).y) ≤
        (1 / 2 : ℝ) * τ * (refineWhileIter f mInt r A τ st₀ k).s) at htech
  have hs_zero : Tendsto (fun k ↦ (refineIter f mInt r A τ st₀ k).s) atTop (𝓝 0) := by
    simpa only [hweq] using htech.1
  have hus_zero : Tendsto
      (fun k ↦ (refineIter f mInt r A τ st₀ k).u / (refineIter f mInt r A τ st₀ k).s)
      atTop (𝓝 0) := by
    simpa only [hweq] using htech.2.1
  have hy_tendsto : Tendsto (fun k ↦ (refineIter f mInt r A τ st₀ k).y) atTop (𝓝 ζ) := by
    simpa only [hweq] using htech.2.2.1
  have hU_tendsto : Tendsto (fun k ↦ (refineIter f mInt r A τ st₀ k).U) atTop
      (𝓝 (TauCeti.jacobiMatrixAt f.toMvPolynomial ζ)⁻¹) := by
    simpa only [hweq] using htech.2.2.2.1
  have hUf_ev : ∀ᶠ k in atTop,
      realInfNorm ((refineIter f mInt r A τ st₀ k).U *ᵥ
        f.eval (refineIter f mInt r A τ st₀ k).y) ≤
      (1 / 2 : ℝ) * τ * (refineIter f mInt r A τ st₀ k).s := by
    simpa only [hweq] using htech.2.2.2.2
  set it := refineIter f mInt r A τ st₀
  have htrack := lem_track_y f mInt hm hζ_mem hfζ ⟨hτ0, hτ1⟩ hu₀0 hu₀1
  have hu_zero : Tendsto (fun k ↦ (it k).u) atTop (𝓝 0) :=
    squeeze_zero_norm (f := fun k ↦ (it k).u) (a := fun k ↦ (it k).u / (it k).s * r)
      (fun k ↦ by
        rw [Real.norm_of_nonneg (it k).hu_pos.le, div_mul_eq_mul_div,
          le_div_iff₀ (it k).hs_pos]
        exact mul_le_mul_of_nonneg_left (htrack k).2.2 (it k).hu_pos.le)
      (by simpa using hus_zero.mul_const r)
  set R_y : ℝ := realInfNorm x + r
  have hRy : 0 ≤ R_y := add_nonneg (realInfNorm_nonneg x) hr_pos.le
  have hy_bd : ∀ k, realInfNorm (it k).y ≤ R_y := fun k ↦ by
    have h := realInfNorm_add_le ((it k).y - x) x
    rw [sub_add_cancel] at h; dsimp [R_y]; linarith [(htrack k).2.1]
  set M_U : ℝ := realInfMatNorm J_ζ⁻¹ + 1
  have hMU : 0 ≤ M_U := add_nonneg (realInfMatNorm_nonneg _) zero_le_one
  have hUn_ev : ∀ᶠ k in atTop, realInfMatNorm (it k).U ≤ M_U := by
    filter_upwards [(Metric.tendsto_nhds.mp
      ((continuous_realInfMatNorm n).tendsto J_ζ⁻¹ |>.comp hU_tendsto)) 1 zero_lt_one] with k hk
    rw [Real.dist_eq] at hk; dsimp only [Function.comp_apply, M_U] at hk ⊢
    linarith [(abs_le.mp hk.le).2]
  obtain ⟨L_f, hLf, hlip_f⟩ := f.evalBox_lipschitz_on_bounded mInt hRy
  obtain ⟨_, C_w, _, hCw, hmv_w⟩ := boxMatMulVec_singleton_bounds mInt (n := n) hMU
    (add_nonneg zero_le_one hLf)
  set K_w : ℝ := C_w * (L_f + 1); have hKw : 0 ≤ K_w := mul_nonneg hCw (by linarith)
  have hf_ev : ∀ᶠ k in atTop, realInfNorm (f.eval (it k).y) ≤ 1 := by
    have hft : Tendsto (fun k ↦ f.eval (it k).y) atTop (𝓝 0) := by
      rw [← hfζ]; exact (f.contDiff_eval.continuous.tendsto ζ).comp hy_tendsto
    filter_upwards [(Metric.tendsto_nhds.mp hft) 1 zero_lt_one] with k hk
    exact (realInfNorm_equiv_pi_norm _).1.trans (by simpa [dist_eq_norm] using hk.le)
  have hus_lt1 : ∀ᶠ k in atTop, (it k).u ≤ (it k).s := by
    filter_upwards [(Metric.tendsto_nhds.mp hus_zero) 1 zero_lt_one] with k hk
    have h := hk.le; rwa [Real.dist_eq, sub_zero,
      abs_of_pos (div_pos (it k).hu_pos (it k).hs_pos), div_le_one (it k).hs_pos] at h
  have hwe_ev : ∀ᶠ k in atTop,
      2 * K_w * ((it k).u / (it k).s) + 6 * (1 + K_w) * (it k).u ≤ (1 / 8 : ℝ) * τ := by
    have hwe0 : Tendsto (fun k ↦ 2 * K_w * ((it k).u / (it k).s) +
        6 * (1 + K_w) * (it k).u) atTop (𝓝 0) := by
      simpa using (hus_zero.const_mul (2 * K_w)).add (hu_zero.const_mul (6 * (1 + K_w)))
    filter_upwards [(Metric.tendsto_nhds.mp hwe0) ((1 / 8 : ℝ) * τ) (by positivity)] with k hk
    have hnn : 0 ≤ 2 * K_w * ((it k).u / (it k).s) + 6 * (1 + K_w) * (it k).u :=
      add_nonneg (mul_nonneg (by linarith) (div_nonneg (it k).hu_pos.le (it k).hs_pos.le))
        (mul_nonneg (by linarith) (it k).hu_pos.le)
    have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  have hA_ev : ∀ᶠ k in atTop, vecBoxNorm (AdaptiveIntervalModel.boxVecNeg
      (boxVecSmulReal mInt (it k).u (it k).hu_pos (it k).hu_lt_one
        (mInt.boxInvPos (it k).u (it k).hu_pos (it k).hu_lt_one (it k).s)
        (mInt.boxMatMulVec (it k).u (it k).hu_pos (it k).hu_lt_one (singletonMatBox (it k).U)
          (f.evalBox mInt (it k).u (it k).hu_pos (it k).hu_lt_one (singletonVecBox (it k).y))))) ≤
      (5 / 8 : ℝ) * τ := by
    filter_upwards [hUf_ev, hUn_ev, hf_ev, hus_lt1, hwe_ev] with k hUf hUn hfk hus hwe
    set uk := (it k).u; set sk := (it k).s; set yk := (it k).y; set Uk := (it k).U
    have huk0 := (it k).hu_pos; have huk1 := (it k).hu_lt_one; have hsk0 := (it k).hs_pos
    have hsing : vecBoxNorm (singletonVecBox yk) ≤ R_y := by
      rw [vecBoxNorm_singletonVecBox]; exact hy_bd k
    have hfw : vecBoxWidth (f.evalBox mInt uk huk0 huk1 (singletonVecBox yk)) ≤ L_f * uk := by
      have h := (hlip_f huk0 huk1 hsing hsing).1; rwa [vecBoxWidth_singletonVecBox, zero_add] at h
    have hfn : vecBoxNorm (f.evalBox mInt uk huk0 huk1 (singletonVecBox yk)) ≤ 1 + L_f := by
      have h := vecBoxNorm_le_realInfNorm_add_vecBoxWidth
        (f.memVecBox_evalBox mInt huk0 huk1 ((memVecBox_singletonVecBox_iff yk yk).mpr rfl))
      linarith [mul_le_of_le_one_right hLf huk1.le]
    set wk := mInt.boxMatMulVec uk huk0 huk1 (singletonMatBox Uk)
      (f.evalBox mInt uk huk0 huk1 (singletonVecBox yk))
    have hww : vecBoxWidth wk ≤ K_w * uk :=
      (hmv_w huk0 huk1 hUn hfn).2.trans
        ((mul_le_mul_of_nonneg_left (by linarith : _ + uk ≤ (L_f + 1) * uk) hCw).trans_eq
          (by dsimp [K_w]; ring))
    have hwk_mem : memVecBox wk (Uk *ᵥ f.eval yk) :=
      mInt.memVecBox_boxMatMulVec huk0 huk1 ((memMatBox_singletonMatBox_iff Uk Uk).mpr rfl)
        (f.memVecBox_evalBox mInt huk0 huk1 ((memVecBox_singletonVecBox_iff yk yk).mpr rfl))
    have hwn : vecBoxNorm wk ≤ (1 + K_w) * sk := by
      have h1 := vecBoxNorm_le_realInfNorm_add_vecBoxWidth hwk_mem
      linarith [mul_le_of_le_one_left hsk0.le (by linarith : (1 / 2 : ℝ) * τ ≤ 1),
        mul_le_mul_of_nonneg_left hus hKw]
    set ek := boxVecSmulReal mInt uk huk0 huk1 (mInt.boxInvPos uk huk0 huk1 sk) wk
    have hinv := boxInvPos_abs_wid mInt huk0 huk1 hsk0
    set M₁ := 2 * sk⁻¹; set M₂ := (1 + K_w) * sk
    have hM12 : M₁ * M₂ = 2 * (1 + K_w) := by
      dsimp [M₁, M₂]
      rw [mul_comm (1 + K_w) sk, ← mul_assoc, mul_assoc 2 sk⁻¹ sk, inv_mul_cancel₀ hsk0.ne',
        mul_one]
    have hmax12 : max 1 (M₁ * M₂) = 2 * (1 + K_w) := by rw [hM12]; exact max_eq_right (by linarith)
    have hew : vecBoxWidth ek ≤ 2 * K_w * (uk / sk) + 6 * (1 + K_w) * uk := by
      rw [vecBoxWidth_le_iff (by positivity)]; intro i
      have hwn_i := (vecBoxNorm_le_iff (mul_nonneg (by linarith) hsk0.le)).mp hwn i
      have hww_i := (vecBoxWidth_le_iff (mul_nonneg hKw huk0.le)).mp hww i
      have hre := wid_boxMul_le mInt huk0 huk1 (by positivity)
        (mul_nonneg (by linarith) hsk0.le) hinv.1 hwn_i.1
      have him := wid_boxMul_le mInt huk0 huk1 (by positivity)
        (mul_nonneg (by linarith) hsk0.le) hinv.1 hwn_i.2
      rw [hmax12] at hre him
      have hp1_r : M₁ * (wk i).re.wid ≤ 2 * K_w * (uk / sk) :=
        (mul_le_mul_of_nonneg_left hww_i.1 (by positivity)).trans_eq
          (by dsimp [M₁]; rw [div_eq_mul_inv]; ring)
      have hp1_i : M₁ * (wk i).im.wid ≤ 2 * K_w * (uk / sk) :=
        (mul_le_mul_of_nonneg_left hww_i.2 (by positivity)).trans_eq
          (by dsimp [M₁]; rw [div_eq_mul_inv]; ring)
      have hp2 : M₂ * (mInt.boxInvPos uk huk0 huk1 sk).wid ≤ 2 * (1 + K_w) * uk :=
        (mul_le_mul_of_nonneg_left hinv.2 (mul_nonneg (by linarith) hsk0.le)).trans_eq
          (by calc M₂ * (2 * sk⁻¹ * uk) = (M₁ * M₂) * uk := by dsimp [M₁]; ring
                _ = 2 * (1 + K_w) * uk := by rw [hM12])
      dsimp only [ek]
      rw [boxVecSmulReal_apply, mInt.boxSmulRealInterval_re, mInt.boxSmulRealInterval_im]
      exact ⟨by linarith, by linarith⟩
    have hek_mem : memVecBox ek ((sk⁻¹ : ℂ) • (Uk *ᵥ f.eval yk)) := by
      dsimp only [ek, uk, sk]
      simpa only [Complex.ofReal_inv] using
        memVecBox_boxVecSmulReal mInt huk0 huk1 (mInt.mem_boxInvPos huk0 huk1 hsk0) hwk_mem
    have hek_pt : realInfNorm ((sk⁻¹ : ℂ) • (Uk *ᵥ f.eval yk)) ≤ (1 / 2 : ℝ) * τ := by
      rw [show ((sk⁻¹ : ℂ) • (Uk *ᵥ f.eval yk)) = (sk⁻¹ : ℝ) • (Uk *ᵥ f.eval yk) by
        ext i; simp [Complex.real_smul], realInfNorm_smul, abs_of_pos (inv_pos.mpr hsk0)]
      exact (mul_le_mul_of_nonneg_left hUf (inv_pos.mpr hsk0).le).trans_eq
        (by rw [mul_comm ((1 / 2 : ℝ) * τ) sk, ← mul_assoc, inv_mul_cancel₀ hsk0.ne', one_mul])
    rw [vecBoxNorm_boxVecNeg]; linarith [vecBoxNorm_le_realInfNorm_add_vecBoxWidth hek_mem]
  let delta_at : ℕ → Matrix (Fin n) (Fin n) ComplexRectInterval := fun k ↦
    boxMatSub mInt (it k).u (it k).hu_pos (it k).hu_lt_one (idMatBox n)
      (mInt.boxMatMul (it k).u (it k).hu_pos (it k).hu_lt_one (singletonMatBox (it k).U)
        (f.evalJacBox mInt (it k).u (it k).hu_pos (it k).hu_lt_one
          (centeredUnitVecBox mInt (it k).u (it k).hu_pos (it k).hu_lt_one (it k).y (it k).s)))
  have hs_le1 : ∀ᶠ k in atTop, (it k).s ≤ 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp hs_zero) 1 zero_lt_one] with k hk
    have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_pos (it k).hs_pos] at h
  have hdelta_zero : ∀ i j : Fin n,
      Tendsto (fun k ↦ complexBoxNorm (delta_at k i j)) atTop (𝓝 0) := fun i j ↦ by
    obtain ⟨L_j, hLj, hlip_j⟩ := (f.partialCircuit j).evalBox_lipschitz_on_bounded mInt
      (by linarith : 0 ≤ 2 * R_y + 4)
    set M_col : ℝ := realInfNorm ((f.partialCircuit j).eval ζ) + 2
    have hMcol : 0 ≤ M_col := by
      dsimp [M_col]; linarith [realInfNorm_nonneg ((f.partialCircuit j).eval ζ)]
    obtain ⟨M_P, C_P, hMP, hCP, hmv_P⟩ := boxMatMulVec_singleton_bounds mInt (n := n) hMU hMcol
    have hcol_pt : ∀ᶠ k in atTop, realInfNorm ((f.partialCircuit j).eval (it k).y) ≤
        realInfNorm ((f.partialCircuit j).eval ζ) + 1 := by
      have hct := ((f.partialCircuit j).contDiff_eval.continuous.tendsto ζ).comp hy_tendsto
      filter_upwards [(Metric.tendsto_nhds.mp hct) 1 zero_lt_one] with k hk
      have h1 : realInfNorm ((f.partialCircuit j).eval (it k).y -
          (f.partialCircuit j).eval ζ) ≤ 1 :=
        (realInfNorm_equiv_pi_norm _).1.trans (by simpa [dist_eq_norm] using hk.le)
      have htri := realInfNorm_add_le ((f.partialCircuit j).eval (it k).y -
        (f.partialCircuit j).eval ζ) ((f.partialCircuit j).eval ζ)
      rw [sub_add_cancel] at htri; linarith
    have hw_col0 : Tendsto (fun k ↦ L_j * (2 * (it k).s + (2 * R_y + 7) * (it k).u))
        atTop (𝓝 0) := by
      simpa using ((hs_zero.const_mul 2).add (hu_zero.const_mul (2 * R_y + 7))).const_mul L_j
    have hw_col1 : ∀ᶠ k in atTop, L_j * (2 * (it k).s + (2 * R_y + 7) * (it k).u) ≤ 1 := by
      filter_upwards [(Metric.tendsto_nhds.mp hw_col0) 1 zero_lt_one] with k hk
      have hnn : 0 ≤ L_j * (2 * (it k).s + (2 * R_y + 7) * (it k).u) :=
        mul_nonneg hLj (add_nonneg (mul_nonneg zero_le_two (it k).hs_pos.le)
          (mul_nonneg (by linarith) (it k).hu_pos.le))
      have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    set B_d := max 1 M_P
    let J_at : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun k ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial (it k).y
    have hij_zero : Tendsto (fun k ↦ ‖((1 : Matrix (Fin n) (Fin n) ℂ) - (it k).U * J_at k) i j‖)
        atTop (𝓝 0) := by
      have hm_ij : Tendsto (fun k ↦ (1 : Matrix (Fin n) (Fin n) ℂ) - (it k).U * J_at k)
          atTop (𝓝 0) := by
        have hmul : Tendsto (fun k ↦ (it k).U * J_at k) atTop (𝓝 1) := by
          rw [← Matrix.nonsing_inv_mul J_ζ hJζ_unit]
          exact hU_tendsto.mul ((continuous_jacobiMatrixAt f).tendsto ζ |>.comp hy_tendsto)
        simpa only [sub_self] using
          (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℂ))).sub hmul
      have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have hij := (hcont.tendsto 0 |>.comp hm_ij).norm
      simpa only [Function.comp_apply, Matrix.zero_apply, norm_zero] using hij
    let w_up : ℕ → ℝ := fun k ↦
      C_P * (L_j * (2 * (it k).s + (2 * R_y + 7) * (it k).u) + (it k).u) + 2 * B_d * (it k).u
    have hup_zero : Tendsto (fun k ↦ ‖((1 : Matrix (Fin n) (Fin n) ℂ) - (it k).U * J_at k) i j‖ +
        w_up k) atTop (𝓝 0) := by
      have hw0 : Tendsto w_up atTop (𝓝 0) := by
        simpa [w_up] using ((hw_col0.add hu_zero).const_mul C_P).add (hu_zero.const_mul (2 * B_d))
      simpa using hij_zero.add hw0
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ complexBoxNorm_nonneg _) ?_ hup_zero
    filter_upwards [hs_le1, hUn_ev, hcol_pt, hw_col1] with k hsk1 hUn hcpt hw1
    set uk := (it k).u; set sk := (it k).s; set yk := (it k).y; set Uk := (it k).U
    have huk0 := (it k).hu_pos; have huk1 := (it k).hu_lt_one; have hsk0 := (it k).hs_pos
    set cub := centeredUnitVecBox mInt uk huk0 huk1 yk sk
    have hcub := centeredUnitVecBox_bounds mInt huk0 huk1 hsk0 hsk1 hRy (hy_bd k)
    set col := (f.partialCircuit j).evalBox mInt uk huk0 huk1 cub
    have hcol_w : vecBoxWidth col ≤ L_j * (2 * sk + (2 * R_y + 7) * uk) :=
      ((hlip_j huk0 huk1 hcub.1 hcub.1).1).trans
        ((mul_le_mul_of_nonneg_left (by linarith [hcub.2] : vecBoxWidth cub + uk ≤
          2 * sk + (2 * R_y + 7) * uk) hLj))
    have hyk_cub : memVecBox cub yk := by
      have h := memVecBox_centeredUnitVecBox mInt huk0 huk1 (x := yk) (r := sk) (v := 0)
        (by rw [realInfNorm_zero]; exact zero_le_one)
      rwa [smul_zero, add_zero] at h
    have hcol_n : vecBoxNorm col ≤ M_col := by
      have h := vecBoxNorm_le_realInfNorm_add_vecBoxWidth
        ((f.partialCircuit j).memVecBox_evalBox mInt huk0 huk1 hyk_cub)
      have hw_le1 := hcol_w.trans hw1
      dsimp [M_col]; linarith
    have hP_bd := hmv_P huk0 huk1 hUn hcol_n
    have hP_eq : mInt.boxMatMul uk huk0 huk1 (singletonMatBox Uk)
        (f.evalJacBox mInt uk huk0 huk1 cub) i j =
        mInt.boxMatMulVec uk huk0 huk1 (singletonMatBox Uk) col i := by
      dsimp only [col]
      rw [mInt.boxMatMul_apply, mInt.boxMatMulVec_apply]; congr 1; funext l
      rw [f.evalJacBox_apply]
    have hP_n : complexBoxNorm (mInt.boxMatMul uk huk0 huk1 (singletonMatBox Uk)
        (f.evalJacBox mInt uk huk0 huk1 cub) i j) ≤ M_P := by
      rw [hP_eq]; have hn := (vecBoxNorm_le_iff hMP).mp hP_bd.1 i
      rw [complexBoxNorm_def]; exact max_le hn.1 hn.2
    have hP_w : complexBoxWidth (mInt.boxMatMul uk huk0 huk1 (singletonMatBox Uk)
        (f.evalJacBox mInt uk huk0 huk1 cub) i j) ≤
        C_P * (L_j * (2 * sk + (2 * R_y + 7) * uk) + uk) := by
      rw [hP_eq]
      have hcw_le : vecBoxWidth col + uk ≤ L_j * (2 * sk + (2 * R_y + 7) * uk) + uk :=
        add_le_add hcol_w le_rfl
      have hw_rhs := hP_bd.2.trans (mul_le_mul_of_nonneg_left hcw_le hCP)
      have hpos : 0 ≤ L_j * (2 * sk + (2 * R_y + 7) * uk) + uk := by
        have : 0 < sk := hsk0
        have : 0 < uk := huk0
        positivity
      have hw := (vecBoxWidth_le_iff (mul_nonneg hCP hpos)).mp hw_rhs i
      rw [complexBoxWidth_def]; exact max_le hw.1 hw.2
    have hid_n : complexBoxNorm (idMatBox n i j) ≤ 1 := by
      rw [idMatBox_apply, ← singletonMatBox_apply]
      exact (singleton_complexBoxNorm_le_mat 1 i j).trans
        (by rw [realInfMatNorm_def, complexMatCLM_one]; exact ContinuousLinearMap.norm_id_le)
    have hid_w : complexBoxWidth (idMatBox n i j) = 0 := by
      rw [idMatBox_apply]; exact singleton_complexBoxWidth_zero _
    have hsub_w : complexBoxWidth (delta_at k i j) ≤ w_up k := by
      dsimp only [delta_at]; rw [boxMatSub_apply]
      have hc := (cbox_sub_bounds mInt huk0 huk1 (le_max_left 1 M_P) (le_max_left 1 M_P)
        (le_max_right 1 M_P) hid_n hP_n).2
      rw [hid_w, zero_add] at hc
      dsimp only [w_up, B_d, uk, sk] at hc hP_w ⊢; linarith
    have hmem_d : (delta_at k i j).mem (((1 : Matrix (Fin n) (Fin n) ℂ) - Uk * J_at k) i j) :=
      memMatBox_boxMatSub mInt huk0 huk1 (memMatBox_idMatBox n)
        (mInt.memMatBox_boxMatMul huk0 huk1 ((memMatBox_singletonMatBox_iff Uk Uk).mpr rfl)
          (f.memMatBox_evalJacBox mInt huk0 huk1 hyk_cub)) i j
    exact (complexBoxNorm_le_norm_add_width hmem_d).trans (by linarith)
  set ε_rem : ℝ := min (1 / 4) ((1 / 32 : ℝ) * τ / ((n : ℝ) + 1))
  have hε_pos : 0 < ε_rem := by positivity
  have hdelta_all : ∀ᶠ k in atTop, ∀ i j : Fin n, complexBoxNorm (delta_at k i j) ≤ ε_rem :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      filter_upwards [(Metric.tendsto_nhds.mp (hdelta_zero i j)) ε_rem hε_pos] with k hk
      have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (complexBoxNorm_nonneg _)] at h
  have hu_small : ∀ᶠ k in atTop, 4 * (it k).u ≤ ε_rem ∧
      (4 : ℝ) ^ n * (it k).u ≤ (1 / 32 : ℝ) * τ ∧ (it k).u ≤ (1 / 4 : ℝ) * τ := by
    set η := min (ε_rem / 4) (min (((1 / 32 : ℝ) * τ) / (4 : ℝ) ^ n) ((1 / 4 : ℝ) * τ))
    filter_upwards [(Metric.tendsto_nhds.mp hu_zero) η (by positivity)] with k hk
    have hu_le : (it k).u ≤ η := by
      have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_pos (it k).hu_pos] at h
    refine ⟨by linarith [hu_le.trans (min_le_left _ _)], ?_,
      hu_le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    exact (mul_le_mul_of_nonneg_left
      (hu_le.trans ((min_le_right _ _).trans (min_le_left _ _))) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
  have hn_eps : (n : ℝ) * (3 * ε_rem) ≤ (3 / 32 : ℝ) * τ := by
    have hle : ε_rem ≤ (1 / 32 : ℝ) * τ / ((n : ℝ) + 1) := min_le_right _ _
    have h1 : (n : ℝ) * ε_rem ≤ ((n : ℝ) + 1) * ((1 / 32 : ℝ) * τ / ((n : ℝ) + 1)) :=
      mul_le_mul (by linarith) hle hε_pos.le (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith
  have hB_ev : ∀ᶠ k in atTop, vecBoxNorm
      (mInt.boxMatMulVec (it k).u (it k).hu_pos (it k).hu_lt_one (delta_at k) (unitVecBox n)) ≤
      (1 / 8 : ℝ) * τ := by
    filter_upwards [hdelta_all, hu_small] with k hdall husm
    have hε4 : ε_rem ≤ 1 / 4 := min_le_left _ _
    rw [vecBoxNorm_le_iff (by positivity)]; intro i; rw [mInt.boxMatMulVec_apply]
    have hterm : ∀ j : Fin n, complexBoxNorm
        (mInt.boxCMul (it k).u (it k).hu_pos (it k).hu_lt_one (delta_at k i j)
          (unitVecBox n j)) ≤ 3 * ε_rem := fun j ↦ by
      have hunit : complexBoxNorm (unitVecBox n j) ≤ 1 := by
        have hu : unitVecBox n j = ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩ := rfl
        rw [hu, complexBoxNorm_def]; simp
      have hm_bd := (cbox_mul_bounds mInt (it k).hu_pos (it k).hu_lt_one hε_pos.le zero_le_one
        (hdall i j) hunit).1
      rw [mul_one, mul_one, max_eq_left (by linarith : ε_rem ≤ 1)] at hm_bd
      have h1 : (3 * 1 + ε_rem) * (it k).u ≤ 4 * (it k).u :=
        mul_le_mul_of_nonneg_right (by linarith) (it k).hu_pos.le
      linarith [husm.1]
    have hsum := cbox_sum_small_norm mInt (it k).hu_pos (it k).hu_lt_one n
      (by positivity : 0 ≤ 3 * ε_rem) (by linarith) hterm
    have hri : complexBoxNorm (mInt.boxCSum (it k).u (it k).hu_pos (it k).hu_lt_one n
        (fun j ↦ mInt.boxCMul (it k).u (it k).hu_pos (it k).hu_lt_one (delta_at k i j)
          (unitVecBox n j))) ≤ (1 / 8 : ℝ) * τ := by linarith [husm.2.1]
    exact ⟨(le_max_left _ _).trans hri, (le_max_right _ _).trans hri⟩
  obtain ⟨k, hkA, hkB, hku⟩ := (hA_ev.and (hB_ev.and hu_small)).exists
  have hM_true : refineCheckM f mInt τ (it k) = true := by
    set ne_k := AdaptiveIntervalModel.boxVecNeg
      (boxVecSmulReal mInt (it k).u (it k).hu_pos (it k).hu_lt_one
        (mInt.boxInvPos (it k).u (it k).hu_pos (it k).hu_lt_one (it k).s)
        (mInt.boxMatMulVec (it k).u (it k).hu_pos (it k).hu_lt_one (singletonMatBox (it k).U)
          (f.evalBox mInt (it k).u (it k).hu_pos (it k).hu_lt_one (singletonVecBox (it k).y))))
    set rem_k := mInt.boxMatMulVec (it k).u (it k).hu_pos (it k).hu_lt_one (delta_at k)
      (unitVecBox n)
    rw [refineCheckM_eq_algoM, algoM_eq_true_iff, algoMBox_def, vecBoxNorm_le_iff hτ0.le]
    intro i; rw [mInt.boxVecAdd_apply]
    have hAi := (vecBoxNorm_le_iff (by positivity)).mp hkA i
    have hBi := (vecBoxNorm_le_iff (by positivity)).mp hkB i
    have hAn : complexBoxNorm (ne_k i) ≤ (5 / 8 : ℝ) * τ := by
      rw [complexBoxNorm_def]; exact max_le hAi.1 hAi.2
    have hBn : complexBoxNorm (rem_k i) ≤ (1 / 8 : ℝ) * τ := by
      rw [complexBoxNorm_def]; exact max_le hBi.1 hBi.2
    have hadd := (cbox_add_bounds mInt (it k).hu_pos (it k).hu_lt_one le_rfl
      (by linarith : (5 / 8 : ℝ) * τ ≤ 1) (by linarith : (1 / 8 : ℝ) * τ ≤ 1) hAn hBn).1
    have htot : complexBoxNorm
        (mInt.boxCAdd (it k).u (it k).hu_pos (it k).hu_lt_one (ne_k i) (rem_k i)) ≤ τ :=
      hadd.trans (by linarith [hku.2.2])
    exact ⟨(le_max_left _ _).trans htot, (le_max_right _ _).trans htot⟩
  exact absurd hM_true (by rw [hit_f k]; decide)

end TechnicalAndTermination

/-! ### Part 5: Repaired grow loop (`refineGrow`), totalized `refineBox`, and Theorem 4.1 -/

section GrowAndRefineBox

private def refineGrowCond {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (y : Fin n → ℂ) (U : Matrix (Fin n) (Fin n) ℂ) (τ s : ℝ) : Bool := by
  classical
  exact decide (2 * s ≤ 1) && algoM mInt u hu0 hu1 (f.evalBox mInt u hu0 hu1)
    (f.evalJacBox mInt u hu0 hu1) y (2 * s) U τ

private lemma refineGrowCond_iff {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (y : Fin n → ℂ) (U : Matrix (Fin n) (Fin n) ℂ) (τ s : ℝ) :
    (refineGrowCond f mInt u hu0 hu1 y U τ s = true ↔
      2 * s ≤ 1 ∧ algoM mInt u hu0 hu1 (f.evalBox mInt u hu0 hu1)
        (f.evalJacBox mInt u hu0 hu1) y (2 * s) U τ = true) ∧
    (refineGrowCond f mInt u hu0 hu1 y U τ s = false ↔
      1 < 2 * s ∨ algoM mInt u hu0 hu1 (f.evalBox mInt u hu0 hu1)
        (f.evalJacBox mInt u hu0 hu1) y (2 * s) U τ = false) := by
  classical
  refine ⟨by simp [refineGrowCond, Bool.and_eq_true], ?_⟩
  simp only [refineGrowCond, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]

/-- Fuel-bounded auxiliary recursion for the repaired radius-doubling loop of Algorithm 2
(`path-continuation.tex:592-593, 671-672`). -/
def refineGrowAux {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (y : Fin n → ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    (τ : ℝ) : ℕ → ℝ → ℝ
  | 0, s => s
  | fuel + 1, s =>
      if refineGrowCond f mInt u hu0 hu1 y U τ s then
        refineGrowAux f mInt u hu0 hu1 y U τ fuel (2 * s)
      else s

/-- Repaired radius-doubling loop of Algorithm 2 (`\label{line:refine:growloop}`, see Source
errata), doubling `s ← 2 * s` while `2 * s ≤ 1` and `algoM ... y (2 * s) U τ = true`. -/
def refineGrow {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (y : Fin n → ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    (τ s : ℝ) : ℝ :=
  refineGrowAux f mInt u hu0 hu1 y U τ (Nat.ceil s⁻¹ + 1) s

private lemma refineGrowAux_spec {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {y : Fin n → ℂ} {U : Matrix (Fin n) (Fin n) ℂ} {τ : ℝ} :
    ∀ (fuel : ℕ) {s : ℝ}, 0 < s →
      algoM mInt u hu0 hu1 (f.evalBox mInt u hu0 hu1) (f.evalJacBox mInt u hu0 hu1) y s U τ = true →
      let s' := refineGrowAux f mInt u hu0 hu1 y U τ fuel s
      0 < s' ∧ s ≤ s' ∧
        algoM mInt u hu0 hu1 (f.evalBox mInt u hu0 hu1)
          (f.evalJacBox mInt u hu0 hu1) y s' U τ = true ∧
        (∀ r, s ≤ max 1 r → s' ≤ max 1 r) ∧
        (s ∈ F → s' ∈ F) ∧
        (1 < (2 : ℝ) ^ fuel * s →
          1 < 2 * s' ∨ algoM mInt u hu0 hu1 (f.evalBox mInt u hu0 hu1)
            (f.evalJacBox mInt u hu0 hu1) y (2 * s') U τ = false)
  | 0, s, hs, hM =>
      ⟨hs, le_rfl, hM, fun _ hsr ↦ hsr, id,
        fun h1 ↦ Or.inl (by dsimp [refineGrowAux]; rw [pow_zero, one_mul] at h1; linarith)⟩
  | fuel + 1, s, hs, hM => by
      dsimp only [refineGrowAux]
      by_cases hc : refineGrowCond f mInt u hu0 hu1 y U τ s = true
      · simp only [hc, ↓reduceIte]
        obtain ⟨h2s, hM2⟩ := (refineGrowCond_iff f mInt hu0 hu1 y U τ s).1.mp hc
        obtain ⟨hp, hle, hM', hmax, hF, hstop⟩ :=
          refineGrowAux_spec f mInt hu0 hu1 fuel (by positivity : 0 < 2 * s) hM2
        exact ⟨hp, (by linarith : s ≤ 2 * s).trans hle, hM',
          fun r _ ↦ hmax r (h2s.trans (le_max_left 1 r)),
          fun hsF ↦ hF (mInt.two_mul_mem hsF),
          fun hpow ↦ hstop (by rw [pow_succ] at hpow; linarith)⟩
      · have hcf : refineGrowCond f mInt u hu0 hu1 y U τ s = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hs, le_rfl, hM, fun _ hsr ↦ hsr, id,
          fun _ ↦ (refineGrowCond_iff f mInt hu0 hu1 y U τ s).2.mp hcf⟩

/-- Complete postcondition of the repaired `refineGrow` loop. -/
theorem refineGrow_spec {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {y : Fin n → ℂ} {U : Matrix (Fin n) (Fin n) ℂ} {τ s : ℝ} (hs : 0 < s)
    (hM : algoM mInt u hu0 hu1 (f.evalBox mInt u hu0 hu1)
      (f.evalJacBox mInt u hu0 hu1) y s U τ = true) :
    let s' := refineGrow f mInt u hu0 hu1 y U τ s
    0 < s' ∧ s ≤ s' ∧
      algoM mInt u hu0 hu1 (f.evalBox mInt u hu0 hu1)
        (f.evalJacBox mInt u hu0 hu1) y s' U τ = true ∧
      (∀ r, s ≤ r → s' ≤ max 1 r) ∧
      (s ∈ F → s' ∈ F) ∧
      (1 < 2 * s' ∨ algoM mInt u hu0 hu1 (f.evalBox mInt u hu0 hu1)
        (f.evalJacBox mInt u hu0 hu1) y (2 * s') U τ = false) := by
  set m := Nat.ceil s⁻¹ + 1
  obtain ⟨hp, hle, hM', hmax, hF, hstop⟩ := refineGrowAux_spec f mInt hu0 hu1 m hs hM
  have hm_gt : s⁻¹ < (2 : ℝ) ^ m := by
    have h1 : s⁻¹ < (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.le_ceil s⁻¹]
    have h2 : (m : ℝ) < (2 : ℝ) ^ m := mod_cast Nat.lt_pow_self (a := 2) (by norm_num) (n := m)
    exact h1.trans h2
  have hpow : 1 < (2 : ℝ) ^ m * s := by
    calc (1 : ℝ) = s⁻¹ * s := (inv_mul_cancel₀ hs.ne').symm
      _ < (2 : ℝ) ^ m * s := mul_lt_mul_of_pos_right hm_gt hs
  exact ⟨hp, hle, hM', fun r hsr ↦ hmax r (hsr.trans (le_max_right 1 r)), hF, hstop hpow⟩

/-- Output `(y, s, U, u)` of `refineBox` (Algorithm 2), bundling the
refined `τ`-Moore box `(y, s, U)` together with the final working unit roundoff `u ∈ (0, 1)`. -/
structure RefineOutput (n : ℕ) where
  /-- Refined box center `y ∈ ℂ^n`. -/
  y : Fin n → ℂ
  /-- Refined box radius `s > 0` after `refineGrow`. -/
  s : ℝ
  /-- Refined approximate inverse Jacobian `U ∈ ℂ^{n×n}`. -/
  U : Matrix (Fin n) (Fin n) ℂ
  /-- Final working unit roundoff `u ∈ (0, 1)`. -/
  u : ℝ
  /-- Positivity `0 < s` of the output radius. -/
  hs_pos : 0 < s
  /-- Positivity `0 < u` of the final unit roundoff. -/
  hu_pos : 0 < u
  /-- Upper bound `u < 1` on the final unit roundoff. -/
  hu_lt_one : u < 1

/-- Stopping step index `k` at which the main loop of Algorithm 2 terminates. -/
def refineStopStep {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) : ℕ := by
  classical
  exact Nat.find (exists_refineMainLoop_stop f mInt hm hτ0 hτ1 hu₀0 hu₀1)

private lemma refineStopStep_algoM {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
    let st := refineIter f mInt r A τ st₀ (refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1)
    algoM mInt st.u st.hu_pos st.hu_lt_one (f.evalBox mInt st.u st.hu_pos st.hu_lt_one)
      (f.evalJacBox mInt st.u st.hu_pos st.hu_lt_one) st.y st.s st.U τ = true := by
  classical
  intro st₀ st
  rw [← refineCheckM_eq_algoM]
  exact Nat.find_spec (exists_refineMainLoop_stop f mInt hm hτ0 hτ1 hu₀0 hu₀1)

/-- Totalized Algorithm 2 (`\label{algo:refine}`, `path-continuation.tex:651-674`): runs the main
refinement loop from `(x, r, A, u₀)` until `algoM` certifies a `τ`-Moore box `(y, s, U)` and then
executes the repaired radius-doubling loop `refineGrow`. -/
def refineBox {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    RefineOutput n :=
  let st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
  let st := refineIter f mInt r A τ st₀ (refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1)
  ⟨st.y, refineGrow f mInt st.u st.hu_pos st.hu_lt_one st.y st.U τ st.s, st.U, st.u,
    (refineGrow_spec f mInt st.hu_pos st.hu_lt_one st.hs_pos
      (refineStopStep_algoM f mInt hm hτ0 hτ1 hu₀0 hu₀1)).1,
    st.hu_pos, st.hu_lt_one⟩

/-- Output radius `s` of `refineBox` is strictly positive. -/
theorem refineBox_pos_s {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    0 < (refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1).s :=
  (refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1).hs_pos

/-- Output unit roundoff `u` of `refineBox` satisfies `0 < u < 1` and `u ≤ u₀`. -/
theorem refineBox_u_bounds {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
    0 < out.u ∧ out.u < 1 ∧ out.u ≤ u₀ := by
  set st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
  have hu_mono : ∀ k, (refineIter f mInt r A τ st₀ k).u ≤ u₀ := fun k ↦ by
    induction k with
    | zero => rw [refineIter_zero, refineInitState_u]
    | succ k ih =>
      rw [refineIter_succ]
      exact (refineStep_monotone_and_precond f mInt r A τ _).2.1.trans ih
  exact ⟨(refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1).hu_pos,
    (refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1).hu_lt_one, hu_mono _⟩

/-- `refineBox` outputs `(y, s, U, u)` passing the interval test `algoM ... = true` at `τ`. -/
theorem refineBox_algoM {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
    algoM mInt out.u out.hu_pos out.hu_lt_one (f.evalBox mInt out.u out.hu_pos out.hu_lt_one)
      (f.evalJacBox mInt out.u out.hu_pos out.hu_lt_one) out.y out.s out.U τ = true := by
  set st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
  set st := refineIter f mInt r A τ st₀ (refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1)
  have hM := refineStopStep_algoM f mInt hm hτ0 hτ1 hu₀0 hu₀1
  exact (refineGrow_spec f mInt st.hu_pos st.hu_lt_one st.hs_pos hM).2.2.1

/-- `refineBox` outputs a certified `τ`-Moore box `(y, s, U)` for `f`. -/
theorem refineBox_isMooreBox {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
    IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z)
      τ out.y out.s out.U :=
  lem_moore_interval_circuit f mInt _ _ hτ0 hτ1
    (refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1).hs_pos (refineBox_algoM f mInt hm hτ0 hτ1 hu₀0 hu₀1)

/-- The `τ`-Moore box returned by `refineBox` has the exact same associated zero `ζ` as the input
`(7/8)`-Moore box `(x, r, A)` (`path-continuation.tex:774-775`). -/
theorem refineBox_associatedZero {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x) ≤ r) (hfζ : f.eval ζ = 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
    realInfNorm (ζ - out.y) ≤ out.s ∧ realInfNorm (out.y - ζ) ≤ τ * out.s ∧
      (∀ ζ' : Fin n → ℂ, realInfNorm (ζ' - out.y) ≤ out.s → f.eval ζ' = 0 → ζ' = ζ) := by
  set st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
  set k := refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1
  set st := refineIter f mInt r A τ st₀ k
  have htr := (lem_track_y f mInt hm hζ_mem hfζ ⟨hτ0, hτ1⟩ hu₀0 hu₀1 k).1
  have hM := refineStopStep_algoM f mInt hm hτ0 hτ1 hu₀0 hu₀1
  have hs_le := (refineGrow_spec f mInt st.hu_pos st.hu_lt_one st.hs_pos hM).2.1
  set out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
  have hζ_out : realInfNorm (ζ - out.y) ≤ out.s := by
    rw [realInfNorm_sub_comm]; exact htr.trans hs_le
  obtain ⟨ζ₁, _, _, huniq₁, hloc₁, _⟩ :=
    mooreBox_criterion f (refineBox_isMooreBox f mInt hm hτ0 hτ1 hu₀0 hu₀1)
  cases huniq₁ ζ hζ_out hfζ
  exact ⟨hζ_out, hloc₁, huniq₁⟩

/-- Grow-loop stopping postcondition (`path-continuation.tex:671, 1080-1081`): either `1 < 2 * s'`
or `(y', 2 * s', U')` fails `algoM`. -/
theorem refineBox_grow_stopping {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
    1 < 2 * out.s ∨ algoM mInt out.u out.hu_pos out.hu_lt_one
      (f.evalBox mInt out.u out.hu_pos out.hu_lt_one)
      (f.evalJacBox mInt out.u out.hu_pos out.hu_lt_one) out.y (2 * out.s) out.U τ = false := by
  set st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
  set st := refineIter f mInt r A τ st₀ (refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1)
  have hM := refineStopStep_algoM f mInt hm hτ0 hτ1 hu₀0 hu₀1
  exact (refineGrow_spec f mInt st.hu_pos st.hu_lt_one st.hs_pos hM).2.2.2.2.2

/-- Combined grow-loop radius bound and stopping disjunction needed in `thm:track`
(`path-continuation.tex:1053, 1080-1081`): `out.s ≤ max 1 r` and either `1 < 2 * out.s` or
`algoM ... out.y (2 * out.s) out.U τ = false`. -/
theorem refineBox_grow_max {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
    out.s ≤ max 1 r ∧ (1 < 2 * out.s ∨ algoM mInt out.u out.hu_pos out.hu_lt_one
      (f.evalBox mInt out.u out.hu_pos out.hu_lt_one)
      (f.evalJacBox mInt out.u out.hu_pos out.hu_lt_one) out.y (2 * out.s) out.U τ = false) := by
  obtain ⟨ζ, hζ_mem, hfζ, _, _, _⟩ := mooreBox_criterion f hm
  set st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
  set k := refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1
  set st := refineIter f mInt r A τ st₀ k
  have hsr := (lem_track_y f mInt hm hζ_mem hfζ ⟨hτ0, hτ1⟩ hu₀0 hu₀1 k).2.2
  have hM := refineStopStep_algoM f mInt hm hτ0 hτ1 hu₀0 hu₀1
  have hg := refineGrow_spec f mInt st.hu_pos st.hu_lt_one st.hs_pos hM
  exact ⟨hg.2.2.2.1 r hsr, hg.2.2.2.2.2⟩

/-- Either the main loop executed at least one iteration so `out.U = refinePrecond ... out.y`, or
it stopped immediately at step `0` so `(out.y, out.U, out.u) = (x, A, u₀)` and `r ≤ out.s`. -/
theorem refineBox_precond_or_unchanged {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
    out.U = refinePrecond f mInt out.u out.hu_pos out.hu_lt_one out.y ∨
      (out.y = x ∧ r ≤ out.s ∧ out.U = A ∧ out.u = u₀) := by
  set st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
  have hM0_fn : refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1 = 0 →
      algoM mInt u₀ hu₀0 hu₀1 (f.evalBox mInt u₀ hu₀0 hu₀1)
        (f.evalJacBox mInt u₀ hu₀0 hu₀1) x r A τ = true := fun hk0 ↦ by
    have hM := refineStopStep_algoM f mInt hm hτ0 hτ1 hu₀0 hu₀1
    dsimp only at hM
    rw [← refineCheckM_eq_algoM] at hM
    rw [hk0, refineIter_zero] at hM
    exact hM
  rcases hkeq : refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1 with _ | m
  · right
    have hg0 := (refineGrow_spec f mInt hu₀0 hu₀1 ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1
      (hM0_fn hkeq)).2.1
    dsimp only [refineBox]; simp only [hkeq, refineIter_zero]; exact ⟨rfl, hg0, rfl, rfl⟩
  · left
    have hpre := (refineStep_monotone_and_precond f mInt r A τ (refineIter f mInt r A τ st₀ m)).2.2
    have hstep : refineIter f mInt r A τ st₀ (refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1) =
        refineStep f mInt r A τ (refineIter f mInt r A τ st₀ m) := by
      simp only [hkeq, refineIter_succ]
    dsimp only [refineBox]
    exact (congrArg RefineState.U hstep).trans (hpre.trans
      (congrArg (fun s : RefineState n ↦ refinePrecond f mInt s.u s.hu_pos s.hu_lt_one s.y)
        hstep.symm))

/-- Whenever `out.s < r`, the main loop executed at least one step so `out.U` is the freshly
computed inverse-Jacobian preconditioner `refinePrecond` at `(out.u, out.y)`
(`path-continuation.tex:588, 1079`). -/
theorem refineBox_U_of_s_lt {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hslt : (refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1).s < r) :
    let out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
    out.U = refinePrecond f mInt out.u out.hu_pos out.hu_lt_one out.y := by
  rcases refineBox_precond_or_unchanged f mInt hm hτ0 hτ1 hu₀0 hu₀1 with hU | ⟨_, hr_le, _, _⟩
  · exact hU
  · exact absurd hslt (not_lt.mpr hr_le)

/-- `refineBox` preserves representability over `F` of `(y, s, U, u)`. -/
theorem refineBox_rep {n : ℕ} {f : ArithCircuit n n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (hf : f.HasRepConsts F)
    {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hx : IsRepComplexVecPt F x) (hr : r ∈ F) (hA : IsRepComplexMatPt F A) (hu₀ : u₀ ∈ F) :
    let out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
    IsRepComplexVecPt F out.y ∧ out.s ∈ F ∧ IsRepComplexMatPt F out.U ∧ out.u ∈ F := by
  set st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
  set st := refineIter f mInt r A τ st₀ (refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1)
  have hrep_it : ∀ k,
      let st_k := refineIter f mInt r A τ st₀ k
      IsRepComplexVecPt F st_k.y ∧ st_k.s ∈ F ∧ IsRepComplexMatPt F st_k.U ∧ st_k.u ∈ F :=
    fun k ↦ by
      induction k with
      | zero =>
        simp only [refineIter_zero]
        exact ⟨hx, hr, hA, hu₀⟩
      | succ k ih =>
        dsimp only
        rw [refineIter_succ]
        exact rep_refineStep mInt hf r hA τ ih.1 ih.2.1 ih.2.2.2
  obtain ⟨hy, hs, hU, hu⟩ := hrep_it (refineStopStep f mInt hm hτ0 hτ1 hu₀0 hu₀1)
  have hM := refineStopStep_algoM f mInt hm hτ0 hτ1 hu₀0 hu₀1
  exact ⟨hy, (refineGrow_spec f mInt st.hu_pos st.hu_lt_one st.hs_pos hM).2.2.2.2.1 hs, hU, hu⟩

/-- **Theorem 4.1 (`path-continuation.tex:684-690`, Correctness and Termination of `refine`):**
Let `f : ℂ^n → ℂ^n` be an arithmetic circuit, `(x, r, A)` a `(7/8)`-Moore box for `f` with
associated zero `ζ`, and `τ ∈ (0, 1)`. Starting at any initial unit roundoff `u₀ ∈ (0, 1)`,
Algorithm 2 (`refineBox`) terminates and outputs a certified `τ`-Moore box `(y', s', U')` for `f`
with the same associated zero `ζ`. -/
theorem thm_refine {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x) ≤ r) (hfζ : f.eval ζ = 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
    let out := refineBox f mInt hm hτ0 hτ1 hu₀0 hu₀1
    (∃ k : ℕ, refineCheckM f mInt τ (refineIter f mInt r A τ st₀ k) = true) ∧
      algoM mInt out.u out.hu_pos out.hu_lt_one (f.evalBox mInt out.u out.hu_pos out.hu_lt_one)
        (f.evalJacBox mInt out.u out.hu_pos out.hu_lt_one) out.y out.s out.U τ = true ∧
      IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z)
        τ out.y out.s out.U ∧
      realInfNorm (ζ - out.y) ≤ out.s ∧
      (∀ ζ' : Fin n → ℂ, realInfNorm (ζ' - out.y) ≤ out.s → f.eval ζ' = 0 → ζ' = ζ) := by
  have hz := refineBox_associatedZero f mInt hm hζ_mem hfζ hτ0 hτ1 hu₀0 hu₀1
  exact ⟨exists_refineMainLoop_stop f mInt hm hτ0 hτ1 hu₀0 hu₀1,
    refineBox_algoM f mInt hm hτ0 hτ1 hu₀0 hu₀1,
    refineBox_isMooreBox f mInt hm hτ0 hτ1 hu₀0 hu₀1, hz.1, hz.2.2⟩

end GrowAndRefineBox

end

end Papers.arxiv_2401_17973
