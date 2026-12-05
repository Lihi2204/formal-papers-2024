module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Kai Hinzmann, Siegfried
   Müller, and Ferdinand Thein, "Numerical Boundary Control of Multi-Dimensional Hyperbolic
   Equations", arXiv:2410.21890 (v1), https://arxiv.org/abs/2410.21890. Original paper copyright
   (c) 2024 Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2410_21890.DiscreteMultiDimDecay

/-!
# Multi-Dimensional Control Counterexamples, Quadrature, EoC, and 2D Benchmark

This module constructs an explicit 2D Lax--Friedrichs counterexample refuting the literal
start-of-step control condition in `\label{eq:Bed_u_discr-multid}` of `arXiv:2410.21890v1`,
formalizes the Section 4.2 cellwise Gauss--Legendre quadrature `\label{L_hat}` (with a
counterexample showing the trailing factor on line 1533 is extraneous) and dyadic empirical order
of convergence `\label{OrderOfConvergence}`, and exhibits a concrete non-degenerate 2D
intended-domain benchmark instantiating `decay_discLyapunovMD_wStage` on `[0, 1]^2`.

## Main declarations

* `Papers.arxiv_2410_21890.counterexample_literal_multid_control_fails`: explicit 2x2
  counterexample refuting the literal start-of-step outflow index `w^n` in
  `\label{eq:Bed_u_discr-multid}`.
* `Papers.arxiv_2410_21890.gaussLegendreLyapunov2D`,
  `Papers.arxiv_2410_21890.counterexample_literal_L_hat_fails`: Section 4.2 cellwise
  Gauss--Legendre Lyapunov quadrature and trailing-factor counterexample.
* `Papers.arxiv_2410_21890.dyadicMinCellArea`,
  `Papers.arxiv_2410_21890.empiricalConvergenceOrder`,
  `Papers.arxiv_2410_21890.eoc_area_ratio_four`,
  `Papers.arxiv_2410_21890.empiricalConvergenceOrder_eq_log_div_log_four`: dyadic refinement cell
  area and empirical convergence order identities.
* `Papers.arxiv_2410_21890.intended_domain_multid_benchmark`: concrete non-degenerate 2D
  benchmark on `[0, 1]^2` with `a = (4, 2)` and `C_L = 3`.

## Source correspondence

* Section 2.2, Theorem 2.7:
  `counterexample_literal_multid_control_fails`.
* Section 4.2 (`\label{L_hat}`, dyadic minimum cell area `A(l)`,
  and test configuration `[0, 1]^2`, `a_1 = (4, 2)`, `C_L = 3`):
  `gaussLegendreLyapunov2D`, `counterexample_literal_L_hat_fails`, `dyadicMinCellArea`,
  `empiricalConvergenceOrder`, `eoc_area_ratio_four`,
  `empiricalConvergenceOrder_eq_log_div_log_four`, `intended_domain_multid_benchmark`.

## Formalization Notes

* In Theorem 2.7, equation `\label{eq:Bed_u_discr-multid}` writes `w^n` on the outflow RHS
  instead of `w^{n,k-1}`; `counterexample_literal_multid_control_fails` refutes the literal `w^n`
  formulation.
* In Section 4.2, equation `\label{L_hat}` (line 1533) appends an extraneous trailing factor
  `\hat{L}(t)`; `counterexample_literal_L_hat_fails` exhibits the resulting contradiction.
-/

@[expose] public section

namespace Papers.arxiv_2410_21890

open MeasureTheory Set
open scoped BigOperators

section MultiDimBenchmark

/-- **Counterexample to the literal start-of-step multi-dimensional control condition**:
on $\Omega = [0, 1]^2$ with $M = (1, 1)$, $\mathbf{a} = (1, 1)$, $q = (1, 1)$ (Lax--Friedrichs),
$\Delta t = 1$, $C_L = 1/2$, $\mu_k(x) = -x/4$, and $w_{\mathrm{init}} \equiv 1$, the first
directional sweep ($k = 0$, $u^{0,0} = 0$) advects all interior mass out of the domain so
$\mathcal{L}^{0,1} = 0$. However, the literal start-of-step bound compares inflow controls against
$w^{0,0}$ (extended by outflow extrapolation $w^{0,0}_{(1,2)} = 1$) instead of the pre-sweep state
$w^{0,1}$, permitting $u^{0,1}_{(1,0)} = \exp(-1/8) > 0$ in sweep $k = 1$, which yields
$\mathcal{L}^1 = \exp(-1/4)\mathcal{L}^0$ and strictly violates the multi-dimensional discrete
Lyapunov decay inequality at $n = 1$. -/
theorem counterexample_literal_multid_control_fails :
    let d := 2
    let aBar : Fin d → ℝ := fun _ ↦ 0
    let bBar : Fin d → ℝ := fun _ ↦ 1
    let M : Fin d → ℕ := fun _ ↦ 1
    let a : Fin d → ℝ := fun _ ↦ 1
    let q : Fin d → ℝ := fun _ ↦ 1
    let dt : ℝ := 1
    let C_L : ℝ := 1 / 2
    let μComp : Fin d → ℝ → ℝ := fun _ s ↦ -(1 / 4) * s
    let μ : (Fin d → ℝ) → ℝ := separableMu μComp
    let wInit : (Fin d → ℕ) → ℝ := fun _ ↦ 1
    let u : ℕ → Fin d → (Fin d → ℕ) → ℝ := fun _ k _ ↦
      if k = 0 then 0 else Real.exp (-(1 / 8))
    let wS := wStage M (courantRatioMD aBar bBar M dt) a q wInit u
    satisfiesCFLMD aBar bBar M dt a ∧
      0 < 1 - C_L * dt ∧
      (∀ k s, a k * deriv (μComp k) s = -(C_L / (d : ℝ))) ∧
      (∀ k : Fin d, 0 < a k → ∀ j ∈ ghostLeft M k,
        a k * u 0 k j ^ 2 *
            (Real.exp (μ (cellCenterPoint aBar bBar M j)) +
              Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
          a k * (fillGhostDir M a k (u 0 k) (wS 0 0) (Function.update j k (M k + 1))) ^ 2 *
            (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
              Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1))))) / 2) ∧
      Real.exp (-C_L * (1 : ℝ) * dt) * discLyapunovMD aBar bBar M μ (wS 0 0) +
          dt * ∑ i ∈ Finset.Icc 1 (1 : ℕ), ∑ k : Fin d,
            Real.exp (-C_L * ((k : ℝ) + ((i : ℝ) - 1) * (d : ℝ)) * dt / (d : ℝ)) *
              stageResidualMD aBar bBar M dt a q C_L μComp
                (wS (1 - i) (Fin.rev k).castSucc) (u (1 - i) (Fin.rev k)) (Fin.rev k) <
        discLyapunovMD aBar bBar M μ (wS 1 0) := by
  intro d aBar bBar M a q dt C_L μComp μ wInit u wS
  have hab : ∀ l : Fin 2, aBar l < bBar l := fun _ ↦ zero_lt_one
  have hM : ∀ l : Fin 2, 0 < M l := fun _ ↦ one_pos
  have hcfl : satisfiesCFLMD aBar bBar M dt a := fun k ↦ by
    simp only [courantRatioMD_def, meshWidthMD_def, aBar, bBar, M, a, dt]
    norm_num
  have hStep : 0 < 1 - C_L * dt := by norm_num [C_L, dt]
  have hMuDeriv : ∀ k : Fin 2, ∀ s, a k * deriv (μComp k) s = -(C_L / (d : ℝ)) := fun k s ↦ by
    have hd : HasDerivAt (μComp k) (-(1 / 4)) s := by
      simpa [μComp] using (hasDerivAt_id s).const_mul (-(1 / 4 : ℝ))
    rw [hd.deriv]
    simp only [a, C_L, d, one_mul, Nat.cast_ofNat]
    norm_num
  have hdx1 : ∀ k : Fin 2, meshWidthMD aBar bBar M k = 1 := fun k ↦ by
    simp only [meshWidthMD_def, aBar, bBar, M]
    norm_num
  have hvol1 : cellVol aBar bBar M = 1 := by
    simp [cellVol_def, hdx1]
  have hcc : ∀ k : Fin 2, ∀ j : ℕ, cellCenterCoord aBar bBar M k j = (j : ℝ) - 1 / 2 := fun k j ↦ by
    simp [cellCenterCoord_def, aBar, hdx1]
  have hμ_eval : ∀ x : Fin d → ℝ, μ x = -(1 / 4) * (x 0 + x 1) := fun x ↦ by
    simp only [μ, separableMu_def, μComp]
    change ∑ k : Fin 2, -(1 / 4 : ℝ) * x k = -(1 / 4) * (x 0 + x 1)
    rw [Fin.sum_univ_two]
    ring
  have hint_one : ∀ j ∈ interiorBox M, j = fun _ ↦ 1 := by
    intro j hj
    ext l
    have h := mem_interiorBox_iff.mp hj l
    simp only [M] at h
    omega
  have hbox_eq : interiorBox M = {fun _ : Fin d ↦ 1} := by
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · exact hint_one j
    · rintro rfl
      rw [mem_interiorBox_iff]
      intro l
      simp [M]
  have hw00_11 : wS 0 0 (fun _ ↦ 1) = 1 := by
    have hmem : (fun _ : Fin d ↦ 1) ∈ interiorBox M := by
      rw [hbox_eq]
      exact Finset.mem_singleton_self _
    exact wStage_zero_zero_interior _ a q wInit u hmem
  have hL0 : discLyapunovMD aBar bBar M μ (wS 0 0) = Real.exp (-(1 / 4)) := by
    rw [discLyapunovMD_def, hbox_eq, Finset.sum_singleton, hw00_11, hvol1, hμ_eval]
    simp only [cellCenterPoint_apply, hcc]
    norm_num
  have hw00_01 : wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) 0) = 0 := by
    have hmem : insertCoord (0 : Fin d) (fun _ ↦ 1) 0 ∈ ghostLeft M (0 : Fin d) := by
      refine ⟨insertCoord_self _ _ _, fun l hl ↦ ?_⟩
      rw [insertCoord_of_ne hl]
      simp [M]
    have h0 := (wStage_ghostLeft hM (courantRatioMD aBar bBar M dt) (a := a) q wInit u 0 0
      (by norm_num [a]) hmem).1 (by norm_num [a])
    change wS 0 (0 : Fin (d + 1)) (insertCoord (0 : Fin d) (fun _ ↦ 1) 0) =
      u 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) 0) at h0
    rw [h0]
    simp [u]
  have hw00_21 : wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) 2) = 1 := by
    have hmem : insertCoord (0 : Fin d) (fun _ ↦ 1) 2 ∈ ghostRight M (0 : Fin d) := by
      refine ⟨insertCoord_self _ _ _, fun l hl ↦ ?_⟩
      rw [insertCoord_of_ne hl]
      simp [M]
    have h0 := (wStage_ghostRight hM (courantRatioMD aBar bBar M dt) (a := a) q wInit u 0 0
      (by norm_num [a]) hmem).2 (by norm_num [a])
    change wS 0 (0 : Fin (d + 1)) (insertCoord (0 : Fin d) (fun _ ↦ 1) 2) =
      wS 0 (0 : Fin (d + 1)) (Function.update (insertCoord (0 : Fin d) (fun _ ↦ 1) 2) 0 (M 0))
      at h0
    have heq : Function.update (insertCoord (0 : Fin d) (fun _ ↦ 1) 2) 0 (M 0) =
        fun _ ↦ 1 := by
      ext l
      by_cases hl : l = 0
      · subst hl; simp [M]
      · simp [hl]
    rw [h0, heq, hw00_11]
  have hw01_11 : wS 0 1 (fun _ ↦ 1) = 0 := by
    have hmem : (fun _ : Fin d ↦ 1) ∈ interiorBox M := by
      rw [hbox_eq]
      exact Finset.mem_singleton_self _
    have hs := wStage_succ_eq_splitUpdate (courantRatioMD aBar bBar M dt) a q wInit u 0 0 hmem
    change wS 0 (1 : Fin (d + 1)) (fun _ ↦ 1) =
      splitUpdate 0 (courantRatioMD aBar bBar M dt) a q (wS 0 0) (fun _ ↦ 1) at hs
    rw [hs, splitUpdate_def]
    have hupd0 : Function.update (fun _ : Fin d ↦ 1) 0 0 =
        insertCoord (0 : Fin d) (fun _ ↦ 1) 0 := by
      ext l
      by_cases hl : l = 0
      · subst hl; simp
      · simp [hl]
    have hupd2 : Function.update (fun _ : Fin d ↦ 1) 0 2 =
        insertCoord (0 : Fin d) (fun _ ↦ 1) 2 := by
      ext l
      by_cases hl : l = 0
      · subst hl; simp
      · simp [hl]
    rw [Nat.add_one_sub_one, hupd0, hupd2, hw00_01, hw00_11, hw00_21]
    simp [hdx1, a, q, dt]
    norm_num
  have hw01_10 : wS 0 1 (insertCoord (1 : Fin d) (fun _ ↦ 1) 0) = Real.exp (-(1 / 8)) := by
    have hmem : insertCoord (1 : Fin d) (fun _ ↦ 1) 0 ∈ ghostLeft M (1 : Fin d) := by
      refine ⟨insertCoord_self _ _ _, fun l hl ↦ ?_⟩
      rw [insertCoord_of_ne hl]
      simp [M]
    have h1 := (wStage_ghostLeft hM (courantRatioMD aBar bBar M dt) (a := a) q wInit u 0 1
      (by norm_num [a]) hmem).1 (by norm_num [a])
    change wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) 0) =
      u 0 1 (insertCoord (1 : Fin d) (fun _ ↦ 1) 0) at h1
    rw [h1]
    simp [u]
  have hw01_12 : wS 0 1 (insertCoord (1 : Fin d) (fun _ ↦ 1) 2) = 0 := by
    have hmem : insertCoord (1 : Fin d) (fun _ ↦ 1) 2 ∈ ghostRight M (1 : Fin d) := by
      refine ⟨insertCoord_self _ _ _, fun l hl ↦ ?_⟩
      rw [insertCoord_of_ne hl]
      simp [M]
    have h1 := (wStage_ghostRight hM (courantRatioMD aBar bBar M dt) (a := a) q wInit u 0 1
      (by norm_num [a]) hmem).2 (by norm_num [a])
    change wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) 2) =
      wS 0 (1 : Fin (d + 1)) (Function.update (insertCoord (1 : Fin d) (fun _ ↦ 1) 2) 1 (M 1))
      at h1
    have heq : Function.update (insertCoord (1 : Fin d) (fun _ ↦ 1) 2) 1 (M 1) =
        fun _ ↦ 1 := by
      ext l
      by_cases hl : l = 1
      · subst hl; simp [M]
      · simp [hl]
    rw [h1, heq, hw01_11]
  have hw10_11 : wS 1 0 (fun _ ↦ 1) = Real.exp (-(1 / 8)) := by
    rw [show wS 1 0 = wS 0 (Fin.last d) from wStage_succ_zero M _ a q wInit u 0]
    have hmem : (fun _ : Fin d ↦ 1) ∈ interiorBox M := by
      rw [hbox_eq]
      exact Finset.mem_singleton_self _
    have hs := wStage_succ_eq_splitUpdate (courantRatioMD aBar bBar M dt) a q wInit u 0 1 hmem
    change wS 0 (Fin.last d) (fun _ ↦ 1) =
      splitUpdate 1 (courantRatioMD aBar bBar M dt) a q (wS 0 1) (fun _ ↦ 1) at hs
    rw [hs, splitUpdate_def]
    have hupd0 : Function.update (fun _ : Fin d ↦ 1) 1 0 =
        insertCoord (1 : Fin d) (fun _ ↦ 1) 0 := by
      ext l
      by_cases hl : l = 1
      · subst hl; simp
      · simp [hl]
    have hupd2 : Function.update (fun _ : Fin d ↦ 1) 1 2 =
        insertCoord (1 : Fin d) (fun _ ↦ 1) 2 := by
      ext l
      by_cases hl : l = 1
      · subst hl; simp
      · simp [hl]
    rw [Nat.add_one_sub_one, hupd0, hupd2, hw01_10, hw01_11, hw01_12]
    simp [hdx1, a, q, dt]
    ring
  have hL1 : discLyapunovMD aBar bBar M μ (wS 1 0) = Real.exp (-(1 / 2)) := by
    rw [discLyapunovMD_def, hbox_eq, Finset.sum_singleton, hw10_11, hvol1, hμ_eval]
    simp only [cellCenterPoint_apply, hcc]
    have hsq : Real.exp (-(1 / 8)) ^ 2 = Real.exp (-(1 / 4)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [hsq, ← Real.exp_add]
    norm_num
  have hLitCtrl : ∀ k : Fin d, 0 < a k → ∀ j ∈ ghostLeft M k,
      a k * u 0 k j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M j)) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * (fillGhostDir M a k (u 0 k) (wS 0 0) (Function.update j k (M k + 1))) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1))))) / 2 := by
    intro k _ j hj
    have hk_cases : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by
      have hlt : (k : ℕ) < 2 := k.isLt
      omega
    rcases hk_cases with hk0 | hk1
    · have hk : k = 0 := Fin.ext hk0
      subst hk
      have hu0 : u 0 0 j = 0 := by simp [u]
      rw [hu0]
      norm_num
      positivity
    · have hk : k = 1 := Fin.ext (by simpa [d] using hk1)
      subst hk
      have hj_eq : j = insertCoord (1 : Fin d) (fun _ ↦ 1) 0 := by
        ext l
        by_cases hl : l = 1
        · subst hl; exact hj.1
        · have hl2 := hj.2 l hl
          simp only [M] at hl2
          have hj1 : j l = 1 := by omega
          rw [hj1, insertCoord_of_ne hl]
      subst hj_eq
      have hmemR : insertCoord (1 : Fin d) (fun _ ↦ 1) 2 ∈ ghostRight M (1 : Fin d) := by
        refine ⟨insertCoord_self _ _ _, fun l hl ↦ ?_⟩
        rw [insertCoord_of_ne hl]
        simp [M]
      have hupd2 : Function.update (insertCoord (1 : Fin d) (fun _ ↦ 1) 0) 1 (M 1 + 1) =
          insertCoord (1 : Fin d) (fun _ ↦ 1) 2 := by
        ext l
        by_cases hl : l = 1
        · subst hl; simp [M]
        · simp [hl]
      have hupd1b : Function.update (insertCoord (1 : Fin d) (fun _ ↦ 1) 0) 1 (M 1) =
          fun _ ↦ 1 := by
        ext l
        by_cases hl : l = 1
        · subst hl; simp [M]
        · simp [hl]
      have hfill : fillGhostDir M a 1 (u 0 1) (wS 0 0)
          (insertCoord (1 : Fin d) (fun _ ↦ 1) 2) = 1 := by
        have hf := (fillGhostDir_ghostRight hM (a := a) 1 (by norm_num [a])
          (u 0 1) (wS 0 0) hmemR).2 (by norm_num [a])
        have heq1 : Function.update (insertCoord (1 : Fin d) (fun _ ↦ 1) 2) 1 (M 1) =
            fun _ ↦ 1 := by
          ext l
          by_cases hl : l = 1
          · subst hl; simp [M]
          · simp [hl]
        rw [hf, heq1, fillGhostDir_eq_of_mem_interiorBox _ _ _ _ (by rw [hbox_eq]; simp), hw00_11]
      rw [hupd2, hupd1b, hfill]
      simp only [u, Fin.isValue, one_ne_zero, ↓reduceIte, one_pow, mul_one, a]
      have hexp_sq : Real.exp (-(1 / 8)) ^ 2 = Real.exp (-(1 / 4)) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have hμ0 : μ (cellCenterPoint aBar bBar M (insertCoord (1 : Fin d) (fun _ ↦ 1) 0)) = 0 := by
        rw [hμ_eval]
        simp only [cellCenterPoint_apply, hcc, insertCoord_def]
        norm_num
      have hμ1 : μ (cellCenterPoint aBar bBar M (fun _ ↦ 1)) = -(1 / 4) := by
        rw [hμ_eval]
        simp only [cellCenterPoint_apply, hcc]
        norm_num
      have hμ2 : μ (cellCenterPoint aBar bBar M (insertCoord (1 : Fin d) (fun _ ↦ 1) 2)) =
          -(1 / 2) := by
        rw [hμ_eval]
        simp only [cellCenterPoint_apply, hcc, insertCoord_def]
        norm_num
      rw [hexp_sq, hμ0, hμ1, hμ2, Real.exp_zero]
      have hprod1 : Real.exp (-(1 / 4)) * (1 + Real.exp (-(1 / 4))) =
          Real.exp (-(1 / 4)) + Real.exp (-(1 / 2)) := by
        rw [mul_add, mul_one, ← Real.exp_add]
        congr 1; norm_num
      linarith
  have hRes0 : stageResidualMD aBar bBar M dt a q C_L μComp (wS 0 0) (u 0 0) 0 ≤
      (37 / 256 : ℝ) * Real.exp (-(1 / 4)) := by
    have hsb : sliceBox M 0 = {fun _ ↦ 1} := by
      ext r
      simp only [mem_sliceBox_iff, Finset.mem_singleton]
      constructor
      · intro h
        ext l
        have := h l
        simp only [M] at this
        omega
      · rintro rfl l
        simp [M]
    have hins1 : insertCoord (0 : Fin d) (fun _ ↦ 1) 1 = fun _ ↦ 1 := by
      ext l
      by_cases hl : l = 0
      · subst hl; simp
      · simp [hl]
    have htw : transverseWeight aBar bBar M μComp 0 (fun _ ↦ 1) = Real.exp (-(1 / 8)) := by
      rw [transverseWeight_def]
      have huniv : (Finset.univ : Finset {l : Fin d // l ≠ 0}) = {⟨1, by decide⟩} := by
        ext ⟨l, hl⟩
        have hl_cases : (l : ℕ) = 0 ∨ (l : ℕ) = 1 := by
          have hlt : (l : ℕ) < 2 := l.isLt
          omega
        rcases hl_cases with hl0 | hl1
        · exact absurd (Fin.ext hl0) hl
        · have hl_eq : l = 1 := Fin.ext (by simpa [d] using hl1)
          subst hl_eq
          simp
      rw [huniv, Finset.prod_singleton]
      simp [μComp, hcc]
      norm_num
    rw [stageResidualMD_def, stageResidualMDWithXi_def, hsb, Finset.sum_singleton, hvol1, hdx1,
      div_one, one_mul, htw, sliceResidualWithXi_def]
    have hM0 : Finset.Icc 1 (M 0) = {1} := by simp [M]
    have hwS00_1 : wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) 1) = 1 := by
      rw [hins1, hw00_11]
    have hwS00_0 : wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) 0) = 0 := hw00_01
    have hwS00_2 : wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) 2) = 1 := hw00_21
    have hR1 : sliceR1 aBar bBar M dt a q μComp 0
        (fun i ↦ wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) i)) = 0 := by
      rw [sliceR1_def, hM0]
      dsimp only
      rw [Finset.sum_singleton, Finset.sum_singleton]
      simp only [Nat.sub_self, Nat.reduceAdd, hwS00_0, hwS00_1, hwS00_2,
        courantRatioMD_def, hdx1, dt, a, q]
      norm_num
    have hR2 : sliceR2 aBar bBar M a μComp 0
        (fun i ↦ wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) i)) =
        -(1 / 2) * Real.exp (-(1 / 8)) := by
      rw [sliceR2_def, hM0]
      dsimp only
      rw [Finset.sum_singleton]
      simp only [Nat.sub_self, Nat.reduceAdd, hwS00_0, hwS00_1, hwS00_2, μComp, hcc, a]
      norm_num
    have hRu : sliceRu aBar bBar M a μComp 0
        (fun i ↦ wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) i))
        (if 0 < a 0 then u 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) 0)
          else u 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) (M 0 + 1))) =
        (1 / 2) * Real.exp (-(1 / 8)) := by
      rw [sliceRu_def]
      simp only [a, zero_lt_one, ↓reduceIte, u, hwS00_1, μComp, hcc]
      norm_num
    have hRE2 : sliceRE2 M a C_L μComp 0 (taylorXiPlus aBar bBar M a C_L μComp 0)
        (taylorXiMinus aBar bBar M a C_L μComp 0)
        (fun i ↦ wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) i)) ≤ 0 := by
      rw [sliceRE2_def, hM0, Finset.sum_singleton]
      refine mul_nonpos_of_nonpos_of_nonneg (by norm_num [C_L, d, a]) ?_
      positivity
    have hR0 : sliceR0 aBar bBar M C_L μComp 0
        (fun i ↦ wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) i)) =
        -(1 / 8) * (Real.exp (-(3 / 8)) - 2 * Real.exp (-(1 / 8))) := by
      rw [sliceR0_def]
      simp only [hwS00_0, hwS00_1, hwS00_2, μComp, hcc, C_L, d, M]
      norm_num
      ring
    have hRE1 : sliceRE1 aBar bBar M a C_L μComp 0
        (fun i ↦ wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) i)) =
        -(1 / 64) * Real.exp (-(3 / 8)) := by
      rw [sliceRE1_def]
      simp only [hwS00_0, hwS00_1, hwS00_2, μComp, hcc, C_L, d, M, a]
      norm_num
    have hexp_ge : 3 / 4 ≤ Real.exp (-(1 / 4)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hexp38 : Real.exp (-(3 / 8)) = Real.exp (-(1 / 4)) * Real.exp (-(1 / 8)) := by
      rw [← Real.exp_add]
      congr 1; norm_num
    have hexp14 : Real.exp (-(1 / 8)) * Real.exp (-(1 / 8)) = Real.exp (-(1 / 4)) := by
      rw [← Real.exp_add]
      congr 1; norm_num
    dsimp only
    rw [hdx1, hR1, hR2, hRu, hR0, hRE1]
    have hsum_le : -(1 / 8) * (Real.exp (-(3 / 8)) - 2 * Real.exp (-(1 / 8))) * 1 +
          -(1 / 64) * Real.exp (-(3 / 8)) * 1 ^ 2 +
          sliceRE2 M a C_L μComp 0 (taylorXiPlus aBar bBar M a C_L μComp 0)
            (taylorXiMinus aBar bBar M a C_L μComp 0)
            (fun i ↦ wS 0 0 (insertCoord (0 : Fin d) (fun _ ↦ 1) i)) * 1 ^ 3 +
          1 / 2 * Real.exp (-(1 / 8)) + -(1 / 2) * Real.exp (-(1 / 8)) + 0 ≤
        (37 / 256 : ℝ) * Real.exp (-(1 / 8)) := by
      rw [hexp38]
      have hpos : 0 < Real.exp (-(1 / 8)) := Real.exp_pos _
      have hbd : -(9 / 64 : ℝ) * (Real.exp (-(1 / 4)) * Real.exp (-(1 / 8))) +
            (1 / 4 : ℝ) * Real.exp (-(1 / 8)) ≤
          (37 / 256 : ℝ) * Real.exp (-(1 / 8)) := by
        nlinarith
      linarith
    calc Real.exp (-(1 / 8)) * _ ≤ Real.exp (-(1 / 8)) * ((37 / 256 : ℝ) * Real.exp (-(1 / 8))) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = (37 / 256 : ℝ) * Real.exp (-(1 / 4)) := by
          rw [← mul_assoc, mul_comm (Real.exp (-(1 / 8))) (37 / 256 : ℝ), mul_assoc, hexp14]
  have hRes1 : stageResidualMD aBar bBar M dt a q C_L μComp
      (wS 0 (1 : Fin (d + 1))) (u 0 1) 1 ≤ -(7 / 64 : ℝ) * Real.exp (-(1 / 4)) := by
    have hsb : sliceBox M 1 = {fun _ ↦ 1} := by
      ext r
      simp only [mem_sliceBox_iff, Finset.mem_singleton]
      constructor
      · intro h
        ext l
        have := h l
        simp only [M] at this
        omega
      · rintro rfl l
        simp [M]
    have hins1 : insertCoord (1 : Fin d) (fun _ ↦ 1) 1 = fun _ ↦ 1 := by
      ext l
      by_cases hl : l = 1
      · subst hl; simp
      · simp [hl]
    have htw : transverseWeight aBar bBar M μComp 1 (fun _ ↦ 1) = Real.exp (-(1 / 8)) := by
      rw [transverseWeight_def]
      have huniv : (Finset.univ : Finset {l : Fin d // l ≠ 1}) = {⟨0, by decide⟩} := by
        ext ⟨l, hl⟩
        have hl_cases : (l : ℕ) = 0 ∨ (l : ℕ) = 1 := by
          have hlt : (l : ℕ) < 2 := l.isLt
          omega
        rcases hl_cases with hl0 | hl1
        · have hl_eq : l = 0 := Fin.ext hl0
          subst hl_eq
          simp
        · exact absurd (Fin.ext (by simpa [d] using hl1)) hl
      rw [huniv, Finset.prod_singleton]
      simp [μComp, hcc]
      norm_num
    have hw01_11' : wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) 1) = 0 := by
      rw [hins1]; exact hw01_11
    have hw01_10' : wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) 0) =
        Real.exp (-(1 / 8)) := hw01_10
    have hw01_12' : wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) 2) = 0 :=
      hw01_12
    rw [stageResidualMD_def, stageResidualMDWithXi_def, hsb, Finset.sum_singleton, hvol1, hdx1,
      div_one, one_mul, htw, sliceResidualWithXi_def]
    have hM1 : Finset.Icc 1 (M 1) = {1} := by simp [M]
    have hexp_sq : Real.exp (-(1 / 8)) ^ 2 = Real.exp (-(1 / 4)) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hexp_mul : Real.exp (-(1 / 8)) * Real.exp (-(1 / 8)) = Real.exp (-(1 / 4)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hR1 : sliceR1 aBar bBar M dt a q μComp 1
        (fun i ↦ wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) i)) =
        Real.exp (-(1 / 4)) * Real.exp (-(1 / 8)) := by
      rw [sliceR1_def, hM1]
      dsimp only
      rw [Finset.sum_singleton, Finset.sum_singleton]
      simp only [Nat.sub_self, Nat.reduceAdd, hw01_10', hw01_11', hw01_12',
        courantRatioMD_def, hdx1, dt, a, q, μComp, hcc]
      norm_num
      rw [← hexp_sq]
      ring
    have hR2 : sliceR2 aBar bBar M a μComp 1
        (fun i ↦ wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) i)) =
        -(1 / 2) * (Real.exp (-(1 / 4)) * Real.exp (-(1 / 8))) := by
      rw [sliceR2_def, hM1]
      dsimp only
      rw [Finset.sum_singleton]
      simp only [Nat.sub_self, Nat.reduceAdd, hw01_10', hw01_11', hw01_12', μComp, hcc, a]
      norm_num
      rw [← hexp_mul]
    have hRu : sliceRu aBar bBar M a μComp 1
        (fun i ↦ wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) i))
        (if 0 < a 1 then u 0 1 (insertCoord (1 : Fin d) (fun _ ↦ 1) 0)
          else u 0 1 (insertCoord (1 : Fin d) (fun _ ↦ 1) (M 1 + 1))) =
        -(1 / 2) * (Real.exp (-(1 / 4)) * Real.exp (-(1 / 8))) := by
      rw [sliceRu_def]
      simp only [a, zero_lt_one, ↓reduceIte, u, Fin.isValue, one_ne_zero, hw01_11', μComp, hcc]
      norm_num
      rw [← hexp_mul]
      ring
    have hRE2 : sliceRE2 M a C_L μComp 1 (taylorXiPlus aBar bBar M a C_L μComp 1)
        (taylorXiMinus aBar bBar M a C_L μComp 1)
        (fun i ↦ wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) i)) ≤ 0 := by
      rw [sliceRE2_def, hM1, Finset.sum_singleton]
      refine mul_nonpos_of_nonpos_of_nonneg (by norm_num [C_L, d, a]) ?_
      positivity
    have hR0 : sliceR0 aBar bBar M C_L μComp 1
        (fun i ↦ wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) i)) =
        -(1 / 8) * (Real.exp (-(1 / 4)) * Real.exp (1 / 8)) := by
      rw [sliceR0_def]
      simp only [hw01_10', hw01_11', hw01_12', μComp, hcc, C_L, d, M]
      norm_num
      rw [← hexp_mul]
      ring
    have hRE1 : sliceRE1 aBar bBar M a C_L μComp 1
        (fun i ↦ wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) i)) =
        (1 / 64) * (Real.exp (-(1 / 4)) * Real.exp (1 / 8)) := by
      rw [sliceRE1_def]
      simp only [hw01_10', hw01_11', hw01_12', μComp, hcc, C_L, d, M, a]
      norm_num
      rw [← hexp_mul]
      ring
    have hcancel : Real.exp (-(1 / 8)) * (Real.exp (-(1 / 4)) * Real.exp (1 / 8)) =
        Real.exp (-(1 / 4)) := by
      rw [← mul_assoc, mul_comm (Real.exp (-(1 / 8))), mul_assoc, ← Real.exp_add]
      simp
    dsimp only
    rw [hdx1, hR1, hR2, hRu, hR0, hRE1]
    have hsum_le : -(1 / 8) * (Real.exp (-(1 / 4)) * Real.exp (1 / 8)) * 1 +
          (1 / 64) * (Real.exp (-(1 / 4)) * Real.exp (1 / 8)) * 1 ^ 2 +
          sliceRE2 M a C_L μComp 1 (taylorXiPlus aBar bBar M a C_L μComp 1)
            (taylorXiMinus aBar bBar M a C_L μComp 1)
            (fun i ↦ wS 0 (1 : Fin (d + 1)) (insertCoord (1 : Fin d) (fun _ ↦ 1) i)) * 1 ^ 3 +
          -(1 / 2) * (Real.exp (-(1 / 4)) * Real.exp (-(1 / 8))) +
          -(1 / 2) * (Real.exp (-(1 / 4)) * Real.exp (-(1 / 8))) +
          Real.exp (-(1 / 4)) * Real.exp (-(1 / 8)) ≤
        -(7 / 64 : ℝ) * (Real.exp (-(1 / 4)) * Real.exp (1 / 8)) := by
      linarith
    have hprod_le : Real.exp (-(1 / 8)) * _ ≤
        Real.exp (-(1 / 8)) * (-(7 / 64 : ℝ) * (Real.exp (-(1 / 4)) * Real.exp (1 / 8))) :=
      mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    have hcancel2 : Real.exp (-(1 / 8)) * (-(7 / 64 : ℝ) *
        (Real.exp (-(1 / 4)) * Real.exp (1 / 8))) = -(7 / 64 : ℝ) * Real.exp (-(1 / 4)) := by
      calc Real.exp (-(1 / 8)) * (-(7 / 64 : ℝ) * (Real.exp (-(1 / 4)) * Real.exp (1 / 8)))
          = -(7 / 64 : ℝ) * (Real.exp (-(1 / 8)) * (Real.exp (-(1 / 4)) * Real.exp (1 / 8))) := by
              ring
        _ = -(7 / 64 : ℝ) * Real.exp (-(1 / 4)) := by rw [hcancel]
    exact hprod_le.trans_eq hcancel2
  refine ⟨hcfl, hStep, hMuDeriv, hLitCtrl, ?_⟩
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, hL0, hL1]
  have h12 : Real.exp (-C_L * (1 : ℝ) * dt) = Real.exp (-(1 / 2)) := by
    congr 1; norm_num [C_L, dt]
  rw [h12]
  have hsum2 : (∑ k : Fin d,
        Real.exp (-C_L * ((k : ℝ) + (((1 : ℕ) : ℝ) - 1) * (d : ℝ)) * dt / (d : ℝ)) *
          stageResidualMD aBar bBar M dt a q C_L μComp
            (wS 0 (Fin.rev k).castSucc) (u 0 (Fin.rev k)) (Fin.rev k)) =
      stageResidualMD aBar bBar M dt a q C_L μComp (wS 0 (1 : Fin (d + 1))) (u 0 1) 1 +
        Real.exp (-(1 / 4)) * stageResidualMD aBar bBar M dt a q C_L μComp (wS 0 0) (u 0 0) 0 := by
    change ∑ k : Fin 2,
        Real.exp (-C_L * ((k : ℝ) + (((1 : ℕ) : ℝ) - 1) * (d : ℝ)) * dt / (d : ℝ)) *
          stageResidualMD aBar bBar M dt a q C_L μComp
            (wS 0 (Fin.rev (k : Fin d)).castSucc)
            (u 0 (Fin.rev (k : Fin d))) (Fin.rev (k : Fin d)) =
      _
    rw [Fin.sum_univ_two]
    have hexp0 : Real.exp
        (-C_L * (((0 : Fin 2) : ℝ) + (((1 : ℕ) : ℝ) - 1) * (d : ℝ)) * dt / (d : ℝ)) = 1 := by
      simp
    have hexp1 : Real.exp
        (-C_L * (((1 : Fin 2) : ℝ) + (((1 : ℕ) : ℝ) - 1) * (d : ℝ)) * dt / (d : ℝ)) =
        Real.exp (-(1 / 4)) := by
      have harg : -C_L * (((1 : Fin 2) : ℝ) + (((1 : ℕ) : ℝ) - 1) * (d : ℝ)) * dt / (d : ℝ) =
          -(1 / 4) := by
        simp [C_L, dt, d]; ring
      rw [harg]
    have hrev0 : Fin.rev (0 : Fin d) = 1 := rfl
    have hrev1 : Fin.rev (1 : Fin d) = 0 := rfl
    rw [hexp0, hexp1, one_mul, hrev0, hrev1]
    rfl
  rw [hsum2]
  have hexp_ge : 3 / 4 ≤ Real.exp (-(1 / 4)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hexp_le : Real.exp (-(1 / 4)) ≤ 4 / 5 := by
    have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have h2 : Real.exp (-(1 / 4)) * Real.exp (1 / 4) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(1 / 4 : ℝ))]
  have hsq12 : Real.exp (-(1 / 2)) = Real.exp (-(1 / 4)) * Real.exp (-(1 / 4)) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hle12 : Real.exp (-(1 / 2)) ≤ 16 / 25 := by
    rw [hsq12]; nlinarith [Real.exp_pos (-(1 / 4 : ℝ))]
  have hge12 : (3 / 4 : ℝ) * Real.exp (-(1 / 4)) ≤ Real.exp (-(1 / 2)) := by
    rw [hsq12]; nlinarith [Real.exp_pos (-(1 / 4 : ℝ))]
  have hterm1 : Real.exp (-(1 / 2)) * Real.exp (-(1 / 4)) ≤
      (16 / 25 : ℝ) * Real.exp (-(1 / 4)) :=
    mul_le_mul_of_nonneg_right hle12 (Real.exp_pos _).le
  have hterm2 : Real.exp (-(1 / 4)) *
        stageResidualMD aBar bBar M dt a q C_L μComp (wS 0 0) (u 0 0) 0 ≤
      (4 / 5 : ℝ) * ((37 / 256 : ℝ) * Real.exp (-(1 / 4))) := by
    calc Real.exp (-(1 / 4)) * stageResidualMD aBar bBar M dt a q C_L μComp (wS 0 0) (u 0 0) 0
        ≤ Real.exp (-(1 / 4)) * ((37 / 256 : ℝ) * Real.exp (-(1 / 4))) :=
          mul_le_mul_of_nonneg_left hRes0 (Real.exp_pos _).le
      _ ≤ (4 / 5 : ℝ) * ((37 / 256 : ℝ) * Real.exp (-(1 / 4))) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
  have hpos14 : 0 < Real.exp (-(1 / 4)) := Real.exp_pos _
  have hfin : Real.exp (-(1 / 2)) * Real.exp (-(1 / 4)) +
      dt * (stageResidualMD aBar bBar M dt a q C_L μComp (wS 0 (1 : Fin (d + 1))) (u 0 1) 1 +
        Real.exp (-(1 / 4)) * stageResidualMD aBar bBar M dt a q C_L μComp (wS 0 0) (u 0 0) 0) ≤
      (517 / 800 : ℝ) * Real.exp (-(1 / 4)) := by
    simp only [dt, one_mul]
    linarith
  nlinarith

/-! ### Section 4.2 Gauss--Legendre Quadrature, Dyadic EoC, and 2D Benchmark -/

/-- Cellwise two-dimensional Gauss--Legendre quadrature approximation of the exponentially
weighted Lyapunov functional:
$\hat{L}(t) = \sum_{C \in \mathcal{J}} \frac{|C|}{4} \sum_{i_1=0}^P \sum_{i_2=0}^P
\mathbf{w}(t, \mathbf{x}_{i_1, i_2}^C)^T \mathcal{E}(\mathbf{x}_{i_1, i_2}^C)
\mathbf{w}(t, \mathbf{x}_{i_1, i_2}^C) \alpha_{i_2} \alpha_{i_1}$. -/
noncomputable def gaussLegendreLyapunov2D {ι : Type*} (cells : Finset ι) (cellArea : ι → ℝ)
    (P : ℕ) (node : ι → Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ) (alpha : Fin (P + 1) → ℝ)
    (w : (Fin 2 → ℝ) → Fin 2 → ℝ) (μ : Fin 2 → (Fin 2 → ℝ) → ℝ) : ℝ :=
  ∑ c ∈ cells, (cellArea c / 4) *
    ∑ i₁ : Fin (P + 1),
      (∑ i₂ : Fin (P + 1),
        (∑ m : Fin 2, (w (node c i₁ i₂) m) ^ 2 * Real.exp (μ m (node c i₁ i₂))) * alpha i₂) *
        alpha i₁

/-- Counterexample to the extraneous trailing factor $\hat{L}(t)$ in the Gauss--Legendre quadrature
formula: on the unit square $[0, 1]^2$ with a single cell ($|C| = 1$), $P = 0$ ($\alpha_0 = 2$),
constant unit state $\mathbf{w} = (1, 1)$, and $\mu = 0$, the quadrature sum equals
`gaussLegendreLyapunov2D = 2`, whereas any scalar `Lhat` satisfying the literal fixed-point
equation `Lhat = S * Lhat` is forced to vanish (`Lhat = 0 ≠ 2`). -/
theorem counterexample_literal_L_hat_fails :
    let cells : Finset Unit := {()}
    let cellArea : Unit → ℝ := fun _ ↦ 1
    let node : Unit → Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ _ _ ↦ 1 / 2
    let alpha : Fin 1 → ℝ := fun _ ↦ 2
    let w : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ ↦ 1
    let μ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    let S := gaussLegendreLyapunov2D cells cellArea 0 node alpha w μ
    S = 2 ∧ ∀ Lhat : ℝ, Lhat = S * Lhat → Lhat = 0 ∧ Lhat ≠ S := by
  intro cells cellArea node alpha w μ S
  have hS : S = 2 := by
    simp [S, gaussLegendreLyapunov2D, cells, cellArea, alpha, w, μ]
    norm_num
  refine ⟨hS, fun Lhat hEq ↦ ?_⟩
  rw [hS] at hEq
  exact ⟨by linarith, by linarith⟩

/-- Minimum cell area on dyadic refinement level $l$ starting from coarse size $(1/3, 1/3)$:
$A(l) := |\Omega| (3 \cdot 2^l)^{-2}$. -/
noncomputable def dyadicMinCellArea (domainArea : ℝ) (l : ℕ) : ℝ :=
  domainArea * (1 / (3 * (2 : ℝ) ^ l)) ^ 2

/-- Consecutive dyadic refinement levels have constant area ratio $A(l) / A(l+1) = 4$. -/
theorem eoc_area_ratio_four {domainArea : ℝ} (hdom : domainArea ≠ 0) (l : ℕ) :
    dyadicMinCellArea domainArea l / dyadicMinCellArea domainArea (l + 1) = 4 := by
  simp only [dyadicMinCellArea, pow_succ]
  have hpow : (2 : ℝ) ^ l ≠ 0 := pow_ne_zero l two_ne_zero
  field_simp [hdom, hpow]
  ring

/-- Empirical order of convergence between positive error levels `err₀`, `err₁` across positive
cell areas `area₀`, `area₁`: $\log_{\mathrm{area}_0 / \mathrm{area}_1}(\mathrm{err}_0 /
\mathrm{err}_1)$. -/
noncomputable def empiricalConvergenceOrder (area₀ area₁ err₀ err₁ : ℝ) : ℝ :=
  Real.logb (area₀ / area₁) (err₀ / err₁)

/-- For positive domain area and positive error levels `err₀`, `err₁`, consecutive dyadic
refinement levels satisfy `0 < A(l+1)` and `empiricalConvergenceOrder A(l) A(l+1) err₀ err₁ =
ln(err₀ / err₁) / ln 4 = (ln err₀ - ln err₁) / ln 4`. -/
theorem empiricalConvergenceOrder_eq_log_div_log_four {domainArea err₀ err₁ : ℝ}
    (hdom : 0 < domainArea) (herr₀ : 0 < err₀) (herr₁ : 0 < err₁) (l : ℕ) :
    0 < dyadicMinCellArea domainArea (l + 1) ∧
      empiricalConvergenceOrder (dyadicMinCellArea domainArea l)
        (dyadicMinCellArea domainArea (l + 1)) err₀ err₁ =
        Real.log (err₀ / err₁) / Real.log 4 ∧
      empiricalConvergenceOrder (dyadicMinCellArea domainArea l)
        (dyadicMinCellArea domainArea (l + 1)) err₀ err₁ =
        (Real.log err₀ - Real.log err₁) / Real.log 4 := by
  have hAreaPos : 0 < dyadicMinCellArea domainArea (l + 1) := by
    unfold dyadicMinCellArea
    positivity
  have hEq1 :
      empiricalConvergenceOrder (dyadicMinCellArea domainArea l)
        (dyadicMinCellArea domainArea (l + 1)) err₀ err₁ =
        Real.log (err₀ / err₁) / Real.log 4 := by
    rw [empiricalConvergenceOrder, eoc_area_ratio_four hdom.ne' l, Real.logb]
  refine ⟨hAreaPos, hEq1, ?_⟩
  rw [hEq1, Real.log_div herr₀.ne' herr₁.ne']

/-- Exact recovery of convergence rate $p \in \mathbb{R}$ for power-law errors
$\mathrm{err}_i = C \cdot \mathrm{area}_i^p$ across distinct positive cell areas
$0 < \mathrm{area}_1 < \mathrm{area}_0$ with $C > 0$. -/
theorem empiricalConvergenceOrder_power_law {area₀ area₁ C : ℝ}
    (h₁ : 0 < area₁) (h₀ : area₁ < area₀) (hC : 0 < C) (p : ℝ) :
    empiricalConvergenceOrder area₀ area₁ (C * area₀ ^ p) (C * area₁ ^ p) = p := by
  have ha₀ : 0 < area₀ := lt_trans h₁ h₀
  have hrat_gt : 1 < area₀ / area₁ := (one_lt_div h₁).2 h₀
  have hrat_pos : 0 < area₀ / area₁ := lt_trans zero_lt_one hrat_gt
  have hlog_ne : Real.log (area₀ / area₁) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hrat_pos hrat_gt.ne'
  have hdiv : (C * area₀ ^ p) / (C * area₁ ^ p) = (area₀ / area₁) ^ p := by
    rw [mul_div_mul_left _ _ hC.ne', ← Real.div_rpow ha₀.le h₁.le]
  rw [empiricalConvergenceOrder, hdiv, Real.logb, Real.log_rpow hrat_pos,
    mul_div_cancel_right₀ p hlog_ne]

/-- Feedback boundary control helper for the multi-dimensional 2D benchmark: observes the outflow
cell along direction `k` from the pre-sweep state `wPre` and enforces exact boundary dissipation
equality when `0 < a k`. -/
noncomputable def feedbackU2D (aBar bBar : Fin 2 → ℝ) (M : Fin 2 → ℕ)
    (μ : (Fin 2 → ℝ) → ℝ) (k : Fin 2) (wPre : (Fin 2 → ℕ) → ℝ) (j : Fin 2 → ℕ) : ℝ :=
  let E0 := Real.exp (μ (cellCenterPoint aBar bBar M j))
  let E1 := Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))
  let EM := Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k))))
  let EM1 := Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1))))
  Real.sqrt (wPre (Function.update j k (M k)) ^ 2 * ((EM + EM1) / (E0 + E1)))

/-- Stage-wise closed-loop interior state sequence generating the 2D feedback controls
`feedbackU2D` prior to each directional sweep. -/
noncomputable def stageRawFeedback2D (aBar bBar : Fin 2 → ℝ) (M : Fin 2 → ℕ) (lam a q : Fin 2 → ℝ)
    (μ : (Fin 2 → ℝ) → ℝ) (w₀ : (Fin 2 → ℕ) → ℝ) : ℕ → (Fin 2 → ℕ) → ℝ
  | 0 => w₀
  | s + 1 =>
    if hs : s < 2 then
      let k : Fin 2 := ⟨s, hs⟩
      let wk := stageRawFeedback2D aBar bBar M lam a q μ w₀ s
      splitUpdate k lam a q (fillGhostDir M a k (feedbackU2D aBar bBar M μ k wk) wk)
    else
      stageRawFeedback2D aBar bBar M lam a q μ w₀ s

/-- Closed-loop time sequence for the 2D benchmark. -/
noncomputable def timeRawFeedback2D (aBar bBar : Fin 2 → ℝ) (M : Fin 2 → ℕ) (lam a q : Fin 2 → ℝ)
    (μ : (Fin 2 → ℝ) → ℝ) (wInit : (Fin 2 → ℕ) → ℝ) : ℕ → (Fin 2 → ℕ) → ℝ
  | 0 => wInit
  | n + 1 =>
    stageRawFeedback2D aBar bBar M lam a q μ (timeRawFeedback2D aBar bBar M lam a q μ wInit n) 2

/-- Closed-loop directional boundary controls $u^{n,k}$ realized along `timeRawFeedback2D`. -/
noncomputable def uFeedback2D (aBar bBar : Fin 2 → ℝ) (M : Fin 2 → ℕ) (lam a q : Fin 2 → ℝ)
    (μ : (Fin 2 → ℝ) → ℝ) (wInit : (Fin 2 → ℕ) → ℝ) (n : ℕ) (k : Fin 2) :
    (Fin 2 → ℕ) → ℝ :=
  feedbackU2D aBar bBar M μ k
    (stageRawFeedback2D aBar bBar M lam a q μ (timeRawFeedback2D aBar bBar M lam a q μ wInit n) k.1)

/-- Concrete intended-domain multi-dimensional benchmark on $\Omega = [0, 1]^2$ with $M = (4, 4)$,
advection velocity $\mathbf{a} = (4, 2)$, Lax--Friedrichs viscosity $q = (1, 1)$, $C_L = 3$,
$\Delta t = 1/16$, constant unit initial cell average, and closed-loop boundary feedback control
`uFeedback2D`: simultaneously satisfies CFL, $1 - C_L \Delta t > 0$, $0 < \mathcal{L}^0$,
separable ODEs $a_k \mu_k' = -C_L / 2$, pre-sweep boundary dissipation, and the repaired
exponential discrete Lyapunov decay bound (`decay_discLyapunovMD_wStage`) for all
$n \in \mathbb{N}$. -/
theorem intended_domain_multid_benchmark :
    let aBar : Fin 2 → ℝ := fun _ ↦ 0
    let bBar : Fin 2 → ℝ := fun _ ↦ 1
    let M : Fin 2 → ℕ := fun _ ↦ 4
    let a : Fin 2 → ℝ := fun k ↦ if k = 0 then 4 else 2
    let q : Fin 2 → ℝ := fun _ ↦ 1
    let dt : ℝ := 1 / 16
    let C_L : ℝ := 3
    let μComp : Fin 2 → ℝ → ℝ := fun k s ↦ -(C_L / (2 * a k)) * s
    let μ : (Fin 2 → ℝ) → ℝ := separableMu μComp
    let wInit : (Fin 2 → ℕ) → ℝ := cellAvgMD aBar bBar M (fun _ ↦ 1)
    let lam := courantRatioMD aBar bBar M dt
    let u := uFeedback2D aBar bBar M lam a q μ wInit
    let wS := wStage M lam a q wInit u
    satisfiesCFLMD aBar bBar M dt a ∧
      0 < 1 - C_L * dt ∧
      0 < discLyapunovMD aBar bBar M μ (wS 0 0) ∧
      (∀ k s, a k * deriv (μComp k) s = -(C_L / 2)) ∧
      (∀ n, discLyapunovMD aBar bBar M μ (wS n 0) ≤
        Real.exp (-C_L * (n : ℝ) * dt) * discLyapunovMD aBar bBar M μ (wS 0 0) +
          dt * ∑ i ∈ Finset.Icc 1 n, ∑ k : Fin 2,
            Real.exp (-C_L * ((k : ℝ) + ((i : ℝ) - 1) * 2) * dt / 2) *
              stageResidualMD aBar bBar M dt a q C_L μComp
                (wS (n - i) (Fin.rev k).castSucc) (u (n - i) (Fin.rev k)) (Fin.rev k)) := by
  intro aBar bBar M a q dt C_L μComp μ wInit lam u wS
  have hab : ∀ l : Fin 2, aBar l < bBar l := fun _ ↦ zero_lt_one
  have hM : ∀ l : Fin 2, 0 < M l := fun _ ↦ by decide
  have ha_pos : ∀ k : Fin 2, 0 < a k := fun k ↦ by fin_cases k <;> norm_num [a]
  have ha : ∀ k : Fin 2, a k ≠ 0 := fun k ↦ (ha_pos k).ne'
  have hcfl : satisfiesCFLMD aBar bBar M dt a := fun k ↦ by
    fin_cases k <;> simp only [courantRatioMD_def, meshWidthMD_def, aBar, bBar, M, a, dt] <;>
      norm_num
  have hStep : 0 < 1 - C_L * dt := by norm_num [C_L, dt]
  have hDiff : ∀ k : Fin 2, Differentiable ℝ (μComp k) := fun k ↦ by
    change Differentiable ℝ (fun s ↦ -(C_L / (2 * a k)) * s)
    fun_prop
  have hMuDeriv : ∀ k : Fin 2, ∀ s, a k * deriv (μComp k) s = -(C_L / 2) := fun k s ↦ by
    have hd : HasDerivAt (μComp k) (-(C_L / (2 * a k))) s := by
      simpa [μComp] using (hasDerivAt_id s).const_mul (-(C_L / (2 * a k)))
    rw [hd.deriv]
    have hak : a k ≠ 0 := ha k
    field_simp [hak]
  have hwInit_eq : ∀ j, wInit j = 1 := fun j ↦ cellAvgMD_const hab hM 1 j
  have hL0_pos : 0 < discLyapunovMD aBar bBar M μ (wS 0 0) := by
    have h1_mem : (fun _ : Fin 2 ↦ 1) ∈ interiorBox M := by
      rw [mem_interiorBox_iff]
      intro l; simp [M]
    have hw00_1 : wS 0 0 (fun _ ↦ 1) = 1 := by
      change wStage M lam a q wInit u 0 0 (fun _ ↦ 1) = 1
      rw [wStage_zero_zero_interior _ a q wInit u h1_mem, hwInit_eq]
    have hterm_pos : 0 < (wS 0 0 (fun _ ↦ 1)) ^ 2 *
        Real.exp (μ (cellCenterPoint aBar bBar M (fun _ ↦ 1))) * cellVol aBar bBar M := by
      rw [hw00_1, one_pow, one_mul]
      exact mul_pos (Real.exp_pos _) (cellVol_pos hab hM)
    have hterm_le : (wS 0 0 (fun _ ↦ 1)) ^ 2 *
          Real.exp (μ (cellCenterPoint aBar bBar M (fun _ ↦ 1))) * cellVol aBar bBar M ≤
        discLyapunovMD aBar bBar M μ (wS 0 0) :=
      Finset.single_le_sum (f := fun j ↦ wS 0 0 j ^ 2 *
          Real.exp (μ (cellCenterPoint aBar bBar M j)) * cellVol aBar bBar M)
        (fun j _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
          (cellVol_pos hab hM).le) h1_mem
    exact hterm_pos.trans_le hterm_le
  have hStageEq : ∀ m, ∀ s : Fin 3, ∀ j ∈ interiorBox M,
      stageRawAux M lam a q (timeRaw M lam a q wInit u m) (u m) s.1 j =
        stageRawFeedback2D aBar bBar M lam a q μ
          (timeRawFeedback2D aBar bBar M lam a q μ wInit m) s.1 j := by
    intro m
    have hfill_helper : ∀ (wA wB : (Fin 2 → ℕ) → ℝ),
        (∀ idx ∈ interiorBox M, wA idx = wB idx) →
        ∀ (k : Fin 2) (j : Fin 2 → ℕ), j ∈ interiorBox M →
        ∀ i ∈ ({j k - 1, j k, j k + 1} : Finset ℕ),
          fillGhostDir M a k (feedbackU2D aBar bBar M μ k wB) wA (Function.update j k i) =
            fillGhostDir M a k (feedbackU2D aBar bBar M μ k wB) wB (Function.update j k i) := by
      intro wA wB hwAB k j hj i hi
      have hj_int := mem_interiorBox_iff.mp hj
      by_cases hi0 : i = 0
      · subst hi0
        have hmemL : Function.update j k 0 ∈ ghostLeft M k := by
          refine ⟨by simp, fun l hl ↦ by simpa [hl] using hj_int l⟩
        have h1 := (fillGhostDir_ghostLeft hM k (ha k) (feedbackU2D aBar bBar M μ k wB)
          wA hmemL).1 (ha_pos k)
        have h2 := (fillGhostDir_ghostLeft hM k (ha k) (feedbackU2D aBar bBar M μ k wB)
          wB hmemL).1 (ha_pos k)
        rw [h1, h2]
      · by_cases hiM1 : i = M k + 1
        · subst hiM1
          have hmemR : Function.update j k (M k + 1) ∈ ghostRight M k := by
            refine ⟨by simp, fun l hl ↦ by simpa [hl] using hj_int l⟩
          have h1 := (fillGhostDir_ghostRight hM k (ha k) (feedbackU2D aBar bBar M μ k wB)
            wA hmemR).2 (ha_pos k)
          have h2 := (fillGhostDir_ghostRight hM k (ha k) (feedbackU2D aBar bBar M μ k wB)
            wB hmemR).2 (ha_pos k)
          rw [h1, h2]
          have hm_mem : Function.update (Function.update j k (M k + 1)) k (M k) ∈
              interiorBox M := by
            rw [mem_interiorBox_iff]
            intro l
            by_cases hlk : l = k
            · subst hlk
              simp only [Function.update_self]
              exact ⟨Nat.succ_le_of_lt (hM l), le_rfl⟩
            · simpa [hlk] using hj_int l
          rw [fillGhostDir_eq_of_mem_interiorBox _ _ _ _ hm_mem,
            fillGhostDir_eq_of_mem_interiorBox _ _ _ _ hm_mem]
          exact hwAB _ hm_mem
        · have hmemI : Function.update j k i ∈ interiorBox M := by
            rw [mem_interiorBox_iff]
            intro l
            by_cases hlk : l = k
            · subst hlk
              have hbounds : i = j l - 1 ∨ i = j l ∨ i = j l + 1 := by simpa using hi
              have hj_l := hj_int l
              simp only [Function.update_self]
              omega
            · simpa [hlk] using hj_int l
          rw [fillGhostDir_eq_of_mem_interiorBox _ _ _ _ hmemI,
            fillGhostDir_eq_of_mem_interiorBox _ _ _ _ hmemI]
          exact hwAB _ hmemI
    have hStageLe : ∀ m p, p ≤ 2 → ∀ j ∈ interiorBox M,
        stageRawAux M lam a q (timeRaw M lam a q wInit u m) (u m) p j =
          stageRawFeedback2D aBar bBar M lam a q μ
            (timeRawFeedback2D aBar bBar M lam a q μ wInit m) p j := by
      intro m
      induction m with
      | zero =>
        intro p hp j hj
        induction p generalizing j with
        | zero => rfl
        | succ p ihp =>
          have hp2 : p < 2 := Nat.lt_of_succ_le hp
          let k : Fin 2 := ⟨p, hp2⟩
          rw [stageRawAux_succ_of_lt _ _ _ _ _ _ hp2]
          simp only [stageRawFeedback2D, hp2, dite_true]
          have ih' : ∀ idx ∈ interiorBox M,
              stageRawAux M lam a q (timeRaw M lam a q wInit u 0) (u 0) p idx =
                stageRawFeedback2D aBar bBar M lam a q μ
                  (timeRawFeedback2D aBar bBar M lam a q μ wInit 0) p idx :=
            fun idx hidx ↦ ihp hp2.le idx hidx
          have hfill := hfill_helper _ _ ih' k j hj
          have huf : u 0 k = feedbackU2D aBar bBar M μ k
              (stageRawFeedback2D aBar bBar M lam a q μ
                (timeRawFeedback2D aBar bBar M lam a q μ wInit 0) p) := rfl
          rw [huf]
          simp only [splitUpdate_def]
          have hC := hfill (j k) (by simp)
          have hL := hfill (j k - 1) (by simp)
          have hR := hfill (j k + 1) (by simp)
          simp only [Function.update_eq_self] at hC
          rw [hC, hL, hR]
      | succ m ihm =>
        have htm : ∀ j ∈ interiorBox M,
            timeRaw M lam a q wInit u (m + 1) j =
              timeRawFeedback2D aBar bBar M lam a q μ wInit (m + 1) j :=
          fun j hj ↦ ihm 2 le_rfl j hj
        intro p hp j hj
        induction p generalizing j with
        | zero => exact htm j hj
        | succ p ihp =>
          have hp2 : p < 2 := Nat.lt_of_succ_le hp
          let k : Fin 2 := ⟨p, hp2⟩
          rw [stageRawAux_succ_of_lt _ _ _ _ _ _ hp2]
          simp only [stageRawFeedback2D, hp2, dite_true]
          have ih' : ∀ idx ∈ interiorBox M,
              stageRawAux M lam a q (timeRaw M lam a q wInit u (m + 1)) (u (m + 1)) p idx =
                stageRawFeedback2D aBar bBar M lam a q μ
                  (timeRawFeedback2D aBar bBar M lam a q μ wInit (m + 1)) p idx :=
            fun idx hidx ↦ ihp hp2.le idx hidx
          have hfill := hfill_helper _ _ ih' k j hj
          have huf : u (m + 1) k = feedbackU2D aBar bBar M μ k
              (stageRawFeedback2D aBar bBar M lam a q μ
                (timeRawFeedback2D aBar bBar M lam a q μ wInit (m + 1)) p) := rfl
          rw [huf]
          simp only [splitUpdate_def]
          have hC := hfill (j k) (by simp)
          have hL := hfill (j k - 1) (by simp)
          have hR := hfill (j k + 1) (by simp)
          simp only [Function.update_eq_self] at hC
          rw [hC, hL, hR]
    exact fun s j hj ↦ hStageLe m s.1 (Nat.le_of_lt_succ s.isLt) j hj
  have hCtrlL : ∀ m, ∀ k : Fin 2, 0 < a k → ∀ j ∈ ghostLeft M k,
      a k * u m k j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M j)) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * wS m k.castSucc (Function.update j k (M k + 1)) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1))))) / 2 := by
    intro m k _ j hj
    have hjR : Function.update j k (M k + 1) ∈ ghostRight M k := by
      refine ⟨by simp, fun l hl ↦ by simpa [hl] using hj.2 l hl⟩
    have hR_eq := (wStage_ghostRight hM lam q wInit u m k (ha k) hjR).2 (ha_pos k)
    have hupd_M : Function.update (Function.update j k (M k + 1)) k (M k) =
        Function.update j k (M k) := by
      ext l
      by_cases hlk : l = k <;> simp [hlk]
    rw [hupd_M] at hR_eq
    have hjM_int : Function.update j k (M k) ∈ interiorBox M := by
      rw [mem_interiorBox_iff]
      intro l
      by_cases hlk : l = k
      · subst hlk
        simp only [Function.update_self]
        exact ⟨Nat.succ_le_of_lt (hM l), le_rfl⟩
      · simpa [hlk] using hj.2 l hlk
    have hw_match : wS m k.castSucc (Function.update j k (M k)) =
        stageRawFeedback2D aBar bBar M lam a q μ
          (timeRawFeedback2D aBar bBar M lam a q μ wInit m) k.1 (Function.update j k (M k)) := by
      change wStage M lam a q wInit u m k.castSucc (Function.update j k (M k)) = _
      rw [wStage_castSucc_eq_fillGhostDir,
        fillGhostDir_eq_of_mem_interiorBox _ _ _ _ hjM_int]
      exact hStageEq m k.castSucc _ hjM_int
    change a k * u m k j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M j)) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * wStage M lam a q wInit u m k.castSucc (Function.update j k (M k + 1)) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1))))) / 2
    rw [hR_eq]
    change a k * u m k j ^ 2 * _ / 2 ≤ a k * wS m k.castSucc (Function.update j k (M k)) ^ 2 * _ / 2
    rw [hw_match]
    dsimp only [u, uFeedback2D, feedbackU2D]
    have hE01_pos : 0 < Real.exp (μ (cellCenterPoint aBar bBar M j)) +
        Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1))) :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hEM_nn : 0 ≤ Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
        Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1)))) :=
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have harg_nn : 0 ≤ stageRawFeedback2D aBar bBar M lam a q μ
        (timeRawFeedback2D aBar bBar M lam a q μ wInit m) k.1 (Function.update j k (M k)) ^ 2 *
        ((Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
          Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1))))) /
        (Real.exp (μ (cellCenterPoint aBar bBar M j)) +
          Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1))))) :=
      mul_nonneg (sq_nonneg _) (div_nonneg hEM_nn hE01_pos.le)
    rw [Real.sq_sqrt harg_nn]
    have hne : Real.exp (μ (cellCenterPoint aBar bBar M j)) +
        Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1))) ≠ 0 := hE01_pos.ne'
    apply le_of_eq
    field_simp [hne]
  have hCtrlR : ∀ m, ∀ k : Fin 2, a k < 0 → ∀ j ∈ ghostRight M k,
      a k * wS m k.castSucc (Function.update j k 0) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 0))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * u m k j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M j))) / 2 :=
    fun _ k hneg ↦ False.elim (lt_asymm (ha_pos k) hneg)
  refine ⟨hcfl, hStep, hL0_pos, hMuDeriv, fun n ↦ ?_⟩
  exact decay_discLyapunovMD_wStage (by decide : 0 < 2) hab hM (by norm_num [dt])
    (by norm_num [C_L]) hStep (fun _ ↦ rfl) ha hDiff hMuDeriv wInit u hCtrlL hCtrlR n

end MultiDimBenchmark

end Papers.arxiv_2410_21890

