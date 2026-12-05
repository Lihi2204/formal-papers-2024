module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2407_13564.MainTheorem
public import Papers.arxiv_2407_13564.PushDiging
public import Papers.arxiv_2407_13564.SpectralMixing

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Intended-Domain Witnesses, Hybrid Phase Witness, and Source-Errata Counterexamples

Verifies non-vacuous joint satisfiability of the main theorem hypotheses on non-degenerate
asymmetric networks, documents the Phase 1/2 transition of Algorithm `\label{algo}`, and provides
formal counterexamples supporting `README.md#formalization-notes`:

- Asymmetric mixing matrix `asymTwoMat` ($\pi = (3/7, 4/7)$).
- **Asymmetric 2-agent Case 1 witness** (`twoAgent_case1_witness`): non-doubly-stochastic mixing
  matrix `asymTwoMat` with stationary vector $\pi = (3/7, 4/7)$, distinct strongly convex costs on
  $\mathbb{R}^2$, exact step bound `case1StepBound = 4/7 ≤ alphaGP`, and an explicit divergence
  proof at $\alpha = 10$ establishing `BddAbove {α | IsAdmissibleGPStepBound ... α}` and
  $4/7 \le \alpha_{GP} \le 10$.
- **Asymmetric 2-agent Case 2 witness** (`twoAgent_case2_witness`): rank-1 positive semidefinite
  quadratic Hessians $A_0 = \mathrm{diag}(1, 0)$, $A_1 = \mathrm{diag}(0, 1)$ (neither locally
  strongly convex) whose sum is positive definite, verifying `quadStepBound_isAdmissible`.
- **Algorithm 1 hybrid phase witness** (`hybrid_algorithm_phase_witness`): verifies Phase 1
  agreement (`hybridZ_of_le`), Phase 2 weight conservation (`sum_pdY_eq`), and exact
  gradient-tracking conservation across the Phase 1/2 transition (`sum_hybridPhase2V_eq_sum_grad`).
- **Source-errata counterexamples**:
  - `threeCycle_missing_edge_witness` (Assumption 1, line 163).
  - `hybrid_globalGrad_breaks_tracking_witness` (Algorithm `\label{algo}`, line 314).
  - `unifTwo_case2_eta_zero_witness` (Theorem 2.3 Case 2, line 416).
  - `oneAgent_case2_step_exceeds_avg_witness` and `unifTwo_case2_unscaled_step_witness`
    (Lemma `\label{lem-5-3}` proof, lines 1024–1029).
  - `asymTwo_gradPushOp_zero_sign_witness` (Theorem `\label{thm-2-4}` proof, line 830).

## Main declarations

- `Papers.arxiv_2407_13564.asymTwoMat`, `Papers.arxiv_2407_13564.asymTwoMat_def`
- `Papers.arxiv_2407_13564.twoAgent_case1_witness`
- `Papers.arxiv_2407_13564.twoAgent_case2_witness`
- `Papers.arxiv_2407_13564.hybrid_algorithm_phase_witness`
- `Papers.arxiv_2407_13564.threeCycle_missing_edge_witness`
- `Papers.arxiv_2407_13564.hybrid_globalGrad_breaks_tracking_witness`
- `Papers.arxiv_2407_13564.unifTwo_case2_eta_zero_witness`
- `Papers.arxiv_2407_13564.oneAgent_case2_step_exceeds_avg_witness`
- `Papers.arxiv_2407_13564.unifTwo_case2_unscaled_step_witness`
- `Papers.arxiv_2407_13564.asymTwo_gradPushOp_zero_sign_witness`

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 1 (Assumption `\label{ass-1}`, Definition 1 for $\alpha_{GP}$, Theorem `\label{thm-1-2}`,
  Algorithm `\label{algo}`).
- Section 2 (Theorem `\label{thm-2-3}` Case 2).
- Section 3 (proof of Theorem `\label{thm-2-4}`, line 830).
- Section 5 (proof of Lemma `\label{lem-5-3}`, lines 1024–1029).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace InnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section WitnessHelpers

/-- Concrete 2×2 asymmetric column-stochastic mixing matrix with stationary Perron vector
`(3/7, 4/7)`. -/
noncomputable def asymTwoMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 / 3 else 1 / 4)
    else (if j = 0 then 1 / 3 else 3 / 4)

/-- Definitional unfolding of `asymTwoMat`. -/
theorem asymTwoMat_def :
    asymTwoMat = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 / 3 else 1 / 4)
      else (if j = 0 then 1 / 3 else 3 / 4) := rfl

private lemma asymTwoMat_isMixing :
    ∃ hW : IsMixingMatrix asymTwoMat,
      hW.perronVec = (fun i : Fin 2 ↦ if i = 0 then (3 / 7 : ℝ) else 4 / 7) := by
  have hnn : ∀ i j : Fin 2, 0 ≤ asymTwoMat i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [asymTwoMat]
  have hcol : asymTwoMat ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic]
    refine ⟨hnn, ?_⟩
    ext j
    fin_cases j <;> norm_num [asymTwoMat, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hpos : ∀ i j : Fin 2, 0 < asymTwoMat i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [asymTwoMat]
  have hirr : asymTwoMat.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
    intro i j
    exact ⟨1, one_pos, by simpa [pow_one] using hpos i j⟩
  have hdiag : ∀ i : Fin 2, 0 < asymTwoMat i i := fun i ↦ hpos i i
  let hW : IsMixingMatrix asymTwoMat := ⟨hcol, hirr, hdiag⟩
  have hπ : hW.perronVec = (fun i : Fin 2 ↦ if i = 0 then (3 / 7 : ℝ) else 4 / 7) := by
    refine (hW.eq_perronVec (π := fun i : Fin 2 ↦ if i = 0 then (3 / 7 : ℝ) else 4 / 7)
      ?_ ?_ ?_).symm
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
    · ext i; fin_cases i <;> norm_num [asymTwoMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hW, hπ⟩

private lemma strongConvexOn_half_mul_norm_sq_add_inner {d : ℕ} (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (κ : ℝ) :
    StrongConvexOn Set.univ c
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖x‖ ^ 2 + ⟪v, x⟫_ℝ + κ) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hquad : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    have h1 : a - a ^ 2 = a * b := by nlinarith
    have h2 : b - b ^ 2 = a * b := by nlinarith
    nlinarith
  have hlin : ⟪v, a • x + b • y⟫_ℝ = a * ⟪v, x⟫_ℝ + b * ⟪v, y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  dsimp only
  rw [hquad, hlin]
  simp only [smul_eq_mul]
  have hκ : (a + b) * κ = κ := by rw [hab, one_mul]
  linarith

private lemma hasLipschitzGrad_quad_normSq {d : ℕ} {c L : ℝ} (hc0 : 0 ≤ c) (hcL : c ≤ L)
    (v : EuclideanSpace ℝ (Fin d)) (κ : ℝ) :
    TauCeti.HasLipschitzGrad L
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖x‖ ^ 2 + ⟪v, x⟫_ℝ + κ)
      (fun x ↦ c • x + v) := by
  refine ⟨hc0.trans hcL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hnorm := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (c / 2)
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫_ℝ) (innerSL ℝ v) x :=
      (innerSL ℝ v).hasFDerivAt
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ κ)
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
      hasFDerivAt_const κ x
    refine ((hnorm.add hlin).add hconst).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, zero_apply, innerSL_apply_apply, smul_eq_mul,
      inner_add_left, real_inner_smul_left]
    ring
  · have hsub : (c • x + v) - (c • y + v) = c • (x - y) := by
      rw [add_sub_add_right_eq_sub, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_right hcL (norm_nonneg _)

private lemma quadHessianMaxEig_one {d : ℕ} [NeZero d] :
    quadHessianMaxEig (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.PosSemidef.one = 1 := by
  have hd : 0 < d := NeZero.pos d
  have hHerm := (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).isHermitian
  have hev : ∀ i : Fin d, hHerm.eigenvalues i = 1 := fun i ↦ by
    have hv := hHerm.mulVec_eigenvectorBasis i
    rw [Matrix.one_mulVec] at hv
    have hne : hHerm.eigenvectorBasis i ≠ 0 := by
      intro h0
      have hnorm := hHerm.eigenvectorBasis.orthonormal.norm_eq_one i
      simp [h0] at hnorm
    have hne_fn : (fun m ↦ hHerm.eigenvectorBasis i m) ≠ 0 := fun h ↦
      hne (by ext m; exact congrFun h m)
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hne_fn
    have hcm := congrFun hv m
    simp only [Pi.smul_apply, smul_eq_mul] at hcm
    exact mul_right_cancel₀ hm
      (by linarith : hHerm.eigenvalues i * hHerm.eigenvectorBasis i m =
        1 * hHerm.eigenvectorBasis i m)
  simp only [quadHessianMaxEig_def, hd, ↓reduceDIte]
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun i _ ↦ (hev i).le
  · calc (1 : ℝ) = hHerm.eigenvalues ⟨0, hd⟩ := (hev ⟨0, hd⟩).symm
      _ ≤ _ := Finset.le_sup' hHerm.eigenvalues (Finset.mem_univ _)

end WitnessHelpers

section CaseWitnesses

/-- **Intended-domain Case 1 witness**: on the asymmetric strongly connected 2-agent network
`asymTwoMat` ($\pi = (3/7, 4/7)$) over $\mathbb{R}^2$, with strongly convex smooth local costs
$f_0(x) = \frac{1}{2} \|x\|^2$ ($\mu_0 = 1, L_0 = 2$) and $f_1(x) = \|x - e_0\|^2$
($\mu_1 = 2, L_1 = 2$), all hypotheses of the strongly convex smooth gradient-push theorem hold
jointly, `case1StepBound = 4 / 7` is admissible (`IsAdmissibleGPStepBound`), the
admissible stepsize set is bounded above by `10` (proved via explicit divergence of `gpZ12` at
$\alpha = 10$), and $4 / 7 \le \alpha_{GP} \le 10$. -/
theorem twoAgent_case1_witness :
    ∃ (hW : IsMixingMatrix asymTwoMat)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      hW.perronVec = (fun i : Fin 2 ↦ if i = 0 then (3 / 7 : ℝ) else 4 / 7) ∧
      IsMinOn (fun x ↦ ∑ k : Fin 2, f k x) Set.univ xStar ∧
      IsAdmissibleGPStepBound asymTwoMat g xStar (4 / 7) ∧
      BddAbove {α : ℝ | IsAdmissibleGPStepBound asymTwoMat g xStar α} ∧
      (4 / 7 : ℝ) ≤ alphaGP asymTwoMat g xStar ∧
      alphaGP asymTwoMat g xStar ≤ 10 := by
  obtain ⟨hW, hπ_eq⟩ := asymTwoMat_isMixing
  let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let L : Fin 2 → ℝ := fun _ ↦ 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k x ↦ if k = 0 then (1 / 2 : ℝ) * ‖x‖ ^ 2 else ‖x - e₀‖ ^ 2
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun k x ↦ if k = 0 then x else (2 : ℝ) • (x - e₀)
  have heq_f1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - e₀‖ ^ 2) =
      fun x ↦ ((2 : ℝ) / 2) * ‖x‖ ^ 2 + ⟪(-2 : ℝ) • e₀, x⟫_ℝ + ‖e₀‖ ^ 2 := by
    ext x
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm x e₀]
    ring
  have hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k) := fun k ↦ by
    fin_cases k <;> dsimp
    · have h := strongConvexOn_half_mul_norm_sq_add_inner (d := 2) 1 0 0
      simpa [f, μ] using h
    · have h := strongConvexOn_half_mul_norm_sq_add_inner (d := 2) 2 ((-2 : ℝ) • e₀) (‖e₀‖ ^ 2)
      simpa [f, μ, heq_f1] using h
  have hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k) := fun k ↦ by
    fin_cases k <;> dsimp
    · have h := hasLipschitzGrad_quad_normSq (d := 2) (c := 1) (L := 2) zero_le_one
        (by norm_num) 0 0
      simpa [f, g, L] using h
    · have hgeq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • (x - e₀)) =
          fun x ↦ (2 : ℝ) • x + (-2 : ℝ) • e₀ := by
        ext x m; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
      have h := hasLipschitzGrad_quad_normSq (d := 2) (c := 2) (L := 2) (by norm_num) le_rfl
        ((-2 : ℝ) • e₀) (‖e₀‖ ^ 2)
      simpa [f, g, L, heq_f1, hgeq] using h
  let xStar : EuclideanSpace ℝ (Fin 2) := (2 / 3 : ℝ) • e₀
  have hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin 2, f k x) Set.univ xStar := by
    intro x _
    dsimp only
    simp only [Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, one_ne_zero]
    have hcomp : ∀ z : EuclideanSpace ℝ (Fin 2),
        (1 / 2 : ℝ) * ‖z‖ ^ 2 + ‖z - e₀‖ ^ 2 =
          (3 / 2 : ℝ) * ‖z - xStar‖ ^ 2 + (1 / 3 : ℝ) * ‖e₀‖ ^ 2 := fun z ↦ by
      rw [norm_sub_sq_real, norm_sub_sq_real]
      have h1 : ⟪z, xStar⟫_ℝ = (2 / 3 : ℝ) * ⟪z, e₀⟫_ℝ := by
        simp [xStar, real_inner_smul_right]
      have h2 : ‖xStar‖ ^ 2 = (4 / 9 : ℝ) * ‖e₀‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
        ring
      rw [h1, h2]
      ring
    rw [Set.mem_ofPred_eq, hcomp xStar, hcomp x, sub_self, norm_zero]
    linarith [sq_nonneg ‖x - xStar‖]
  have hstep_eq : case1StepBound hW.perronVec μ L = 4 / 7 := by
    rw [case1StepBound_def, hπ_eq]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (by norm_num [μ, L])
    · refine Finset.le_inf' _ _ fun k _ ↦ ?_
      fin_cases k <;> norm_num [μ, L]
  have hadm : IsAdmissibleGPStepBound asymTwoMat g xStar (4 / 7) := by
    rw [← hstep_eq]
    exact case1StepBound_isAdmissible hW (fun k ↦ by fin_cases k <;> norm_num [μ])
      (fun k ↦ by norm_num [L]) hf_sc hf_sm hxStar_min
  -- Divergence at α = 10 along coordinate 1 for x₀ = fun _ ↦ e₁ proves α₀ ≤ 10.
  have h10_ub : ∀ α₀ ∈ {α : ℝ | IsAdmissibleGPStepBound asymTwoMat g xStar α}, α₀ ≤ 10 := by
    intro α₀ hα₀
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨_, K₂, _, hbound⟩ := hα₀
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₁
    obtain ⟨q, hq0, hq1, K₁, _, hz_bd⟩ := hbound 10 (by norm_num) hgt.le x₀
    have hy_sum : ∀ t : ℕ, ∑ i : Fin 2, gpY asymTwoMat t i = 2 := fun t ↦ by
      simpa using sum_gpY hW.mem_colStochastic t
    have hy_lt2 : ∀ t : ℕ, ∀ i : Fin 2, gpY asymTwoMat t i < 2 := fun t i ↦ by
      have hs := hy_sum t
      rw [Fin.sum_univ_two] at hs
      fin_cases i <;> dsimp
      · linarith [gpY_pos hW t 1]
      · linarith [gpY_pos hW t 0]
    have hg_coord1 : ∀ (k : Fin 2) (z : EuclideanSpace ℝ (Fin 2)),
        (g k z) 1 = (if k = 0 then (1 : ℝ) else 2) * z 1 := fun k z ↦ by
      fin_cases k
      · simp [g]
      · have he₀1 : e₀ 1 = 0 := by simp [e₀]
        simp [g, he₀1]
    have hsign_grow : ∀ t : ℕ,
        (∀ i : Fin 2, 0 < (-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1) ∧
        (4 : ℝ) ^ t * (∑ i : Fin 2, (gpW12 asymTwoMat g 10 x₀ 1 i) 1) ≤
          ∑ i : Fin 2, (-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1 := by
      intro t
      induction t with
      | zero =>
        have hpos1 : ∀ i : Fin 2, 0 < (gpW12 asymTwoMat g 10 x₀ 1 i) 1 := fun i ↦ by
          have he₁1 : e₁ 1 = 1 := by simp [e₁]
          fin_cases i <;>
            simp [gpW12_succ, mixOp_apply, Fin.sum_univ_two, asymTwoMat, x₀, he₁1] <;> norm_num
        exact ⟨fun i ↦ by simpa using hpos1 i, by simp⟩
      | succ t ih =>
        obtain ⟨ih_pos, ih_sum⟩ := ih
        have hx_pos : ∀ j : Fin 2,
            4 * ((-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) j) 1) ≤
              (-1 : ℝ) ^ (t + 1) * (gpX12 asymTwoMat g 10 x₀ (t + 1) j) 1 := by
          intro j
          have hx_eq : (gpX12 asymTwoMat g 10 x₀ (t + 1) j) 1 =
              (1 - 10 * (if j = 0 then (1 : ℝ) else 2) / gpY asymTwoMat (t + 1) j) *
                (gpW12 asymTwoMat g 10 x₀ (t + 1) j) 1 := by
            simp only [gpX12_succ, gpZ12_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              hg_coord1]
            ring
          have hcoef : 4 ≤ 10 * (if j = 0 then (1 : ℝ) else 2) / gpY asymTwoMat (t + 1) j - 1 := by
            have hyj_pos : 0 < gpY asymTwoMat (t + 1) j := gpY_pos hW (t + 1) j
            have hyj_lt : gpY asymTwoMat (t + 1) j < 2 := hy_lt2 (t + 1) j
            have hc_ge : (1 : ℝ) ≤ if j = 0 then 1 else 2 := by split_ifs <;> norm_num
            have h10 : 10 ≤ 10 * (if j = 0 then (1 : ℝ) else 2) := by linarith
            have h5 : 5 < 10 * (if j = 0 then (1 : ℝ) else 2) / gpY asymTwoMat (t + 1) j := by
              rw [lt_div_iff₀ hyj_pos]
              linarith
            linarith
          have hrew : (-1 : ℝ) ^ (t + 1) * (gpX12 asymTwoMat g 10 x₀ (t + 1) j) 1 =
              (10 * (if j = 0 then (1 : ℝ) else 2) / gpY asymTwoMat (t + 1) j - 1) *
                ((-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) j) 1) := by
            rw [hx_eq, pow_succ]
            ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hcoef (ih_pos j).le
        have hw_sum_coord : ∀ i : Fin 2,
            (-1 : ℝ) ^ (t + 1) * (gpW12 asymTwoMat g 10 x₀ (t + 2) i) 1 =
              ∑ j : Fin 2, asymTwoMat i j *
                ((-1 : ℝ) ^ (t + 1) * (gpX12 asymTwoMat g 10 x₀ (t + 1) j) 1) := fun i ↦ by
          simp only [gpW12_succ, mixOp_apply, Fin.sum_univ_two]
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hW_pos_i : ∀ i : Fin 2,
            0 < (-1 : ℝ) ^ (t + 1) * (gpW12 asymTwoMat g 10 x₀ (t + 2) i) 1 := fun i ↦ by
          rw [hw_sum_coord i]
          refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hW.nonneg i j)
            (le_trans (mul_nonneg (by norm_num) (ih_pos j).le) (hx_pos j)))
            ⟨i, Finset.mem_univ i, ?_⟩
          exact mul_pos (hW.diag_pos i)
            (lt_of_lt_of_le (mul_pos (by norm_num) (ih_pos i)) (hx_pos i))
        have hsum_grow : 4 * ∑ j : Fin 2,
              (-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) j) 1 ≤
            ∑ i : Fin 2, (-1 : ℝ) ^ (t + 1) * (gpW12 asymTwoMat g 10 x₀ (t + 2) i) 1 := by
          have hw_sum : ∑ i : Fin 2,
                (-1 : ℝ) ^ (t + 1) * (gpW12 asymTwoMat g 10 x₀ (t + 2) i) 1 =
              ∑ j : Fin 2, (-1 : ℝ) ^ (t + 1) * (gpX12 asymTwoMat g 10 x₀ (t + 1) j) 1 := by
            simp_rw [hw_sum_coord]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_mul, hW.col_sum j, one_mul]
          rw [hw_sum, Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦ hx_pos j
        refine ⟨hW_pos_i, ?_⟩
        calc (4 : ℝ) ^ (t + 1) * ∑ i : Fin 2, (gpW12 asymTwoMat g 10 x₀ 1 i) 1
            = 4 * ((4 : ℝ) ^ t * ∑ i : Fin 2, (gpW12 asymTwoMat g 10 x₀ 1 i) 1) := by
              rw [pow_succ']; ring
          _ ≤ 4 * ∑ j : Fin 2, (-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) j) 1 :=
              mul_le_mul_of_nonneg_left ih_sum (by norm_num)
          _ ≤ _ := hsum_grow
    have hinit_sum : ∑ i : Fin 2, (gpW12 asymTwoMat g 10 x₀ 1 i) 1 = 2 := by
      have he₁1 : e₁ 1 = 1 := by simp [e₁]
      norm_num [gpW12_succ, mixOp_apply, Fin.sum_univ_two, asymTwoMat, x₀, he₁1]
    have hxStar1 : xStar 1 = 0 := by
      have he₀1 : e₀ 1 = 0 := by simp [e₀]
      simp [xStar, he₀1]
    have hlow : ∀ t : ℕ, (4 : ℝ) ^ t ≤
        2 * (K₁ * q ^ (t + 1) + K₂ * 10) := fun t ↦ by
      have hz_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hz_bd (t + 1) i
      have hcoord_le : ∀ i : Fin 2,
          ((1 / 2 : ℝ) * ((-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1)) ≤
            ‖gpZ12 asymTwoMat g 10 x₀ (t + 1) i - xStar‖ := fun i ↦ by
        have hcomp_le : |(gpZ12 asymTwoMat g 10 x₀ (t + 1) i - xStar) 1| ≤
            ‖gpZ12 asymTwoMat g 10 x₀ (t + 1) i - xStar‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gpZ12 asymTwoMat g 10 x₀ (t + 1) i -
            xStar) 1
        have hval : (gpZ12 asymTwoMat g 10 x₀ (t + 1) i - xStar) 1 =
            (gpY asymTwoMat (t + 1) i)⁻¹ * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1 := by
          simp [gpZ12_apply, hxStar1]
          ring
        have hpos_i := (hsign_grow t).1 i
        have hy_inv_ge : (1 / 2 : ℝ) ≤ (gpY asymTwoMat (t + 1) i)⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (gpY_pos hW (t + 1) i) (hy_lt2 (t + 1) i).le
        have hmul1 : (1 / 2 : ℝ) * ((-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1) ≤
            (gpY asymTwoMat (t + 1) i)⁻¹ *
              ((-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1) :=
          mul_le_mul_of_nonneg_right hy_inv_ge hpos_i.le
        have habs_simp : |(gpY asymTwoMat (t + 1) i)⁻¹ *
              ((-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1)| =
            |(gpY asymTwoMat (t + 1) i)⁻¹ * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1| := by
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← abs_mul]
        calc (1 / 2 : ℝ) * ((-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1)
            ≤ (gpY asymTwoMat (t + 1) i)⁻¹ *
                ((-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1) := hmul1
          _ ≤ |(gpY asymTwoMat (t + 1) i)⁻¹ *
                ((-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1)| := le_abs_self _
          _ = |(gpZ12 asymTwoMat g 10 x₀ (t + 1) i - xStar) 1| := by rw [habs_simp, hval]
          _ ≤ ‖gpZ12 asymTwoMat g 10 x₀ (t + 1) i - xStar‖ := hcomp_le
      have hsum_low : (4 : ℝ) ^ t ≤ ∑ i : Fin 2, ‖gpZ12 asymTwoMat g 10 x₀ (t + 1) i - xStar‖ :=
        calc (4 : ℝ) ^ t
            = (1 / 2 : ℝ) * ((4 : ℝ) ^ t *
                ∑ i : Fin 2, (gpW12 asymTwoMat g 10 x₀ 1 i) 1) := by rw [hinit_sum]; ring
          _ ≤ (1 / 2 : ℝ) * ∑ i : Fin 2,
                (-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1 :=
              mul_le_mul_of_nonneg_left (hsign_grow t).2 (by norm_num)
          _ = ∑ i : Fin 2, (1 / 2 : ℝ) *
                ((-1 : ℝ) ^ t * (gpW12 asymTwoMat g 10 x₀ (t + 1) i) 1) := by
              rw [Finset.mul_sum]
          _ ≤ ∑ i : Fin 2, ‖gpZ12 asymTwoMat g 10 x₀ (t + 1) i - xStar‖ :=
              Finset.sum_le_sum fun i _ ↦ hcoord_le i
      have hsum_high : ∑ i : Fin 2, ‖gpZ12 asymTwoMat g 10 x₀ (t + 1) i - xStar‖ ≤
          2 * (K₁ * q ^ (t + 1) + K₂ * 10) := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] using hz_sum
      exact hsum_low.trans hsum_high
    have hpow_le_one : ∀ t : ℕ, q ^ (t + 1) ≤ 1 := fun t ↦ pow_le_one₀ hq0.le hq1.le
    have h4_bd : ∀ t : ℕ, (4 : ℝ) ^ t ≤ 2 * (K₁ + K₂ * 10) := fun t ↦ by
      have hK₁_nn : 0 ≤ K₁ := by
        have := hlow 0
        nlinarith [hpow_le_one 0, hq0]
      nlinarith [hlow t, hpow_le_one t]
    obtain ⟨t₀, ht₀⟩ := pow_unbounded_of_one_lt (2 * (K₁ + K₂ * 10)) (by norm_num : (1 : ℝ) < 4)
    linarith [h4_bd t₀]
  have hbdd : BddAbove {α : ℝ | IsAdmissibleGPStepBound asymTwoMat g xStar α} := ⟨10, h10_ub⟩
  exact ⟨hW, f, g, xStar, hπ_eq, hxStar_min, hadm, hbdd,
    le_alphaGP_of_isAdmissible hbdd hadm, csSup_le ⟨4 / 7, hadm⟩ h10_ub⟩

/-- **Intended-domain Case 2 witness**: on `asymTwoMat` ($\pi = (3/7, 4/7)$) over $\mathbb{R}^2$,
the rank-1 symmetric PSD quadratic costs with $A_0 = \mathrm{diag}(1, 0)$, $b_0 = (-1, 0)$ and
$A_1 = \mathrm{diag}(0, 1)$, $b_1 = (0, -2)$ are not locally strongly convex, while their aggregate
cost is $(1/2)$-strongly convex with unique minimizer $x_* = (1, 2)$, and
`quadStepBound_isAdmissible` holds for $\varepsilon = 1$. -/
theorem twoAgent_case2_witness :
    ∃ (hW : IsMixingMatrix asymTwoMat)
      (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (hA : ∀ k, (A k).PosSemidef)
      (b : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      (∀ k : Fin 2, ¬ StrongConvexOn Set.univ (1 : ℝ) (quadCost (A k) (b k))) ∧
      StrongConvexOn Set.univ (1 / 2 : ℝ)
        (fun x ↦ ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadCost (A k) (b k) x) ∧
      IsMinOn (fun x ↦ ∑ k : Fin 2, quadCost (A k) (b k) x) Set.univ xStar ∧
      IsAdmissibleGPStepBound asymTwoMat (fun k x ↦ quadGrad (A k) (b k) x) xStar
        (quadStepBound hW.perronVec A hA 1) := by
  obtain ⟨hW, _⟩ := asymTwoMat_isMixing
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    Matrix.diagonal fun m ↦ if m = k then (1 : ℝ) else 0
  have hA : ∀ k : Fin 2, (A k).PosSemidef := fun k ↦
    Matrix.posSemidef_diagonal_iff.mpr fun m ↦ by split_ifs <;> norm_num
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then -e₀ else (-2 : ℝ) • e₁
  have hnot_sc : ∀ k : Fin 2, ¬ StrongConvexOn Set.univ (1 : ℝ) (quadCost (A k) (b k)) := by
    intro k hsc
    fin_cases k
    · change StrongConvexOn Set.univ (1 : ℝ) (quadCost (A 0) (b 0)) at hsc
      have hc := hsc.2 (Set.mem_univ e₁) (Set.mem_univ 0) (by norm_num) (by norm_num)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have h0 : quadCost (A 0) (b 0) 0 = 0 := quadCost_zero _ _
      have he₁_val : quadCost (A 0) (b 0) e₁ = 0 := by
        simp [quadCost_def, A, b, e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct]
      have hhalf_val : quadCost (A 0) (b 0) ((1 / 2 : ℝ) • e₁ + (1 / 2 : ℝ) • 0) = 0 := by
        simp [quadCost_def, A, b, e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct,
          Matrix.mulVec_diagonal]
      have hnorm_e₁ : ‖e₁ - 0‖ ^ 2 = 1 := by simp [e₁]
      dsimp only at hc
      rw [h0, he₁_val, hhalf_val, hnorm_e₁] at hc
      norm_num at hc
    · change StrongConvexOn Set.univ (1 : ℝ) (quadCost (A 1) (b 1)) at hsc
      have hc := hsc.2 (Set.mem_univ e₀) (Set.mem_univ 0) (by norm_num) (by norm_num)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have h0 : quadCost (A 1) (b 1) 0 = 0 := quadCost_zero _ _
      have he₀_val : quadCost (A 1) (b 1) e₀ = 0 := by
        simp [quadCost_def, A, b, e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct]
      have hhalf_val : quadCost (A 1) (b 1) ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • 0) = 0 := by
        simp [quadCost_def, A, b, e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct,
          Matrix.mulVec_diagonal]
      have hnorm_e₀ : ‖e₀ - 0‖ ^ 2 = 1 := by simp [e₀]
      dsimp only at hc
      rw [h0, he₀_val, hhalf_val, hnorm_e₀] at hc
      norm_num at hc
  have havg_eq : (fun x ↦ ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadCost (A k) (b k) x) =
      fun x ↦ ((1 / 2 : ℝ) / 2) * ‖x‖ ^ 2 + ⟪(1 / 2 : ℝ) • (b 0 + b 1), x⟫_ℝ + 0 := by
    ext x
    have hdot : ⟪x, (EuclideanSpace.equiv (Fin 2) ℝ).symm (A 0 *ᵥ x)⟫_ℝ +
        ⟪x, (EuclideanSpace.equiv (Fin 2) ℝ).symm (A 1 *ᵥ x)⟫_ℝ = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, A, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, sq_abs, Matrix.mulVec_diagonal]
      ring
    simp only [Fin.sum_univ_two, quadCost_def, add_zero, real_inner_smul_left, inner_add_left]
    linarith
  have hf_sc : StrongConvexOn Set.univ (1 / 2 : ℝ)
      (fun x ↦ ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadCost (A k) (b k) x) := by
    rw [havg_eq]
    exact strongConvexOn_half_mul_norm_sq_add_inner (1 / 2) ((1 / 2 : ℝ) • (b 0 + b 1)) 0
  let xStar : EuclideanSpace ℝ (Fin 2) := e₀ + (2 : ℝ) • e₁
  have hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin 2, quadCost (A k) (b k) x) Set.univ xStar := by
    intro x _
    dsimp only
    have hcomp : ∀ z : EuclideanSpace ℝ (Fin 2),
        ∑ k : Fin 2, quadCost (A k) (b k) z =
          (1 / 2 : ℝ) * ‖z - xStar‖ ^ 2 - (5 / 2 : ℝ) := fun z ↦ by
      simp [Fin.sum_univ_two, quadCost_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        A, b, e₀, e₁, xStar, EuclideanSpace.norm_sq_eq, sq_abs, Matrix.mulVec_diagonal]
      ring
    rw [Set.mem_ofPred_eq, hcomp xStar, hcomp x, sub_self, norm_zero]
    linarith [sq_nonneg ‖x - xStar‖]
  exact ⟨hW, A, hA, b, xStar, hnot_sc, hf_sc, hxStar_min,
    quadStepBound_isAdmissible hW hA b (by norm_num) hf_sc one_pos hxStar_min⟩

/-- **Two-phase hybrid phase-transition witness**: verifies on `asymTwoMat` ($\mathbb{R}^2$)
with $k_{GP} = 3$, $\alpha_0 = 1 / 2$, $\alpha_1 = 1 / 10$, and $g_0(x) = x$, $g_1(x) = 2(x - e_0)$
that `hybridZ` matches gradient-push `gpZ12` in Phase 1 (`t ≤ 3`), switches to Push-DIGing `pdZ`
at `t ≥ 3`, preserves total push-sum weight $\sum_i y_i(s) = 2$, and maintains the exact
gradient-tracking sum invariant `∑ i, hybridPhase2V ... s i = ∑ i, g i (hybridZ ... (3 + s) i)`
for all Phase 2 steps `s`. -/
theorem hybrid_algorithm_phase_witness :
    ∃ x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2),
      let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun k x ↦ if k = 0 then x else (2 : ℝ) • (x - EuclideanSpace.single 0 (1 : ℝ))
      hybridZ asymTwoMat g (1 / 2) (1 / 10) 3 x₀ 2 = gpZ12 asymTwoMat g (1 / 2) x₀ 2 ∧
      (∀ s : ℕ,
        ∑ i : Fin 2, pdY asymTwoMat g (1 / 10) (gpW12 asymTwoMat g (1 / 2) x₀ 3)
          (gpY asymTwoMat 3) (gpZ12 asymTwoMat g (1 / 2) x₀ 3)
          (fun i ↦ g i (gpZ12 asymTwoMat g (1 / 2) x₀ 3 i)) s i = 2) ∧
      (∀ s : ℕ,
        ∑ i : Fin 2, hybridPhase2V asymTwoMat g (1 / 2) (1 / 10) 3 x₀ s i =
          ∑ i : Fin 2, g i (hybridZ asymTwoMat g (1 / 2) (1 / 10) 3 x₀ (3 + s) i)) := by
  obtain ⟨hW, _⟩ := asymTwoMat_isMixing
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  refine ⟨x₀, hybridZ_of_le asymTwoMat _ (1 / 2) (1 / 10) 3 x₀ (t := 2) (by norm_num),
    fun s ↦ ?_,
    fun s ↦ sum_hybridPhase2V_eq_sum_grad hW.mem_colStochastic _ (1 / 2) (1 / 10) 3 x₀ s⟩
  rw [sum_pdY_eq hW.mem_colStochastic]
  simpa using sum_gpY hW.mem_colStochastic 3

end CaseWitnesses

section ErrataCounterexamples

/-- **Counterexample for strong-connectivity remark**: the directed 3-cycle with self-loops is
column-stochastic, irreducible (strongly connected), and has strictly positive diagonal
(`IsMixingMatrix`), yet `W 0 1 = 0` (missing direct edge `(0, 1)`), refuting the remark that
every strongly connected graph contains directed edges `(i, j)` for all `i, j`. -/
theorem threeCycle_missing_edge_witness :
    let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then 1 / 2 else if i.val = (j.val + 1) % 3 then 1 / 2 else 0
    IsMixingMatrix W ∧ W 0 1 = 0 := by
  intro W
  have hnn : ∀ i j : Fin 3, 0 ≤ W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [W]
  have hcol : W ∈ Matrix.colStochastic ℝ (Fin 3) := by
    rw [Matrix.mem_colStochastic]
    refine ⟨hnn, ?_⟩
    ext j
    fin_cases j <;> norm_num [W, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hpow2 : ∀ i j : Fin 3, 0 < (W ^ 2) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      norm_num [W, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hirr : W.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
    intro i j
    exact ⟨2, by norm_num, hpow2 i j⟩
  have hdiag : ∀ i : Fin 3, 0 < W i i := fun i ↦ by
    fin_cases i <;> norm_num [W]
  exact ⟨⟨hcol, hirr, hdiag⟩, by norm_num [W]⟩

/-- **Counterexample for hybrid Phase 2 gradient initialization**: on `asymTwoMat`
($\mathbb{R}^2$) with $g_0(x) = g_1(x) = x$, initializing Phase 2 of Push-DIGing with the
global gradient $\mathbf{v}_i(0) = \sum_k g_k(z_i)$ instead of the local gradient $g_i(z_i)$
yields $\sum_i \mathbf{v}_i(0) = 2 \sum_i g_i(z_i) \neq \sum_i g_i(z_i)$ whenever
$\sum_i g_i(z_i) \neq 0$. -/
theorem hybrid_globalGrad_breaks_tracking_witness :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
    let z₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let vGlobal : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ∑ k : Fin 2, g k (z₀ i)
    ∑ i : Fin 2, pdV asymTwoMat g (1 / 10) z₀ (fun _ ↦ 1) z₀ vGlobal 0 i ≠
      ∑ i : Fin 2, g i (pdZ asymTwoMat g (1 / 10) z₀ (fun _ ↦ 1) z₀ vGlobal 0 i) := by
  intro g z₀ vGlobal h
  have h0 := congrFun (congrArg (fun u ↦ u.ofLp) h) 0
  simp [pdV_zero, pdZ_zero, vGlobal, g, z₀] at h0

/-- **Counterexample for Case 2 strict positivity of contraction factor**: for the uniform
2-agent mixing matrix $W_{ij} = 1 / 2$ over $\mathbb{R}^2$ with $A_0 = A_1 = I_2$, $b = 0$, and
$\varepsilon = 1$, we have $\alpha_0 = 1$ and $T_1 \equiv 0$, so the sharp contraction factor of
$T_{\alpha_0}$ is $0 \notin (0, 1)$. -/
theorem unifTwo_case2_eta_zero_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let hA : ∀ k, (A k).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
    ∃ hW : IsMixingMatrix W,
      StrongConvexOn Set.univ (1 : ℝ)
        (fun x ↦ ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadCost (A k) (b k) x) ∧
      quadStepBound hW.perronVec A hA 1 = 1 ∧
      ∀ w v : Fin 2 → EuclideanSpace ℝ (Fin 2),
        piVecNorm hW.perronVec
          (gradPushOp W hW.perronVec (fun k x ↦ quadGrad (A k) (b k) x) 1 w -
            gradPushOp W hW.perronVec (fun k x ↦ quadGrad (A k) (b k) x) 1 v) =
          0 * piVecNorm hW.perronVec (w - v) := by
  intro W A hA b
  obtain ⟨hW, hπ_eq, _, _⟩ := unifTwo_mixing_rho_eq_zero
  have havg_eq : (fun x ↦ ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadCost (A k) (b k) x) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ ((1 : ℝ) / 2) * ‖x‖ ^ 2 + ⟪(0 : _), x⟫_ℝ + 0 := by
    ext x
    simp [Fin.sum_univ_two, quadCost_def, A, b, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq,
      sq_abs]
  have hf_sc : StrongConvexOn Set.univ (1 : ℝ)
      (fun x ↦ ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadCost (A k) (b k) x) := by
    rw [havg_eq]
    exact strongConvexOn_half_mul_norm_sq_add_inner 1 0 0
  have hstep : quadStepBound hW.perronVec A hA 1 = 1 := by
    rw [quadStepBound_def, hπ_eq]
    have hme : ∀ k : Fin 2, quadHessianMaxEig (A k) (hA k) = 1 := fun _ ↦ quadHessianMaxEig_one
    simp [hme]
    norm_num
  refine ⟨hW, hf_sc, hstep, fun w v ↦ ?_⟩
  have hzero : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 2),
      gradPushOp W hW.perronVec (fun k x ↦ quadGrad (A k) (b k) x) 1 u = 0 := fun u ↦ by
    ext i m
    simp only [gradPushOp_apply, quadGrad_def, A, b, Pi.zero_apply, add_zero, Matrix.one_mulVec,
      hπ_eq, one_smul, Pi.zero_apply]
    norm_num [W]
  rw [hzero w, hzero v, sub_self, piVecNorm_zero, zero_mul]

/-- **Counterexample for $n = 1$ stepsize bound**: for $n = 1$, $d = 1$, $W = I_1$, $A_0 = I_1$,
$b_0 = 0$, $\mu = 1$, and $\varepsilon = 1 / 2$, all Case 2 hypotheses hold and
$\alpha_0 = \mathrm{quadStepBound} = 4 / 3 > 1 = 2 / (\mu + \bar{L})$, so the stepsize bound
$\alpha / n \le 2 / (\mu + \bar{L})$ fails at $\alpha = \alpha_0$ when $n = 1$ (where the
consensus-point bound nevertheless holds unconditionally via
`blockAvg_sub_opt_eq_zero_of_subsingleton`). -/
theorem oneAgent_case2_step_exceeds_avg_witness :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let hA : ∀ k, (A k).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
    let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := 0
    ∃ hW : IsMixingMatrix W,
      StrongConvexOn Set.univ (1 : ℝ)
        (fun x ↦ ((1 : ℝ)⁻¹) * ∑ k : Fin 1, quadCost (A k) (b k) x) ∧
      quadStepBound hW.perronVec A hA (1 / 2) = 4 / 3 ∧
      (2 : ℝ) / ((1 : ℝ) + ((1 : ℝ)⁻¹) * ∑ k : Fin 1, quadHessianMaxEig (A k) (hA k)) = 1 ∧
      (2 : ℝ) / ((1 : ℝ) + ((1 : ℝ)⁻¹) * ∑ k : Fin 1, quadHessianMaxEig (A k) (hA k)) <
        quadStepBound hW.perronVec A hA (1 / 2) / (1 : ℝ) := by
  intro W A hA b
  have hnn : ∀ i j : Fin 1, 0 ≤ W i j := fun i j ↦ by fin_cases i; fin_cases j; norm_num [W]
  have hcol : W ∈ Matrix.colStochastic ℝ (Fin 1) := by
    rw [Matrix.mem_colStochastic]
    refine ⟨hnn, ?_⟩
    ext j
    fin_cases j
    norm_num [W, Matrix.vecMul, dotProduct]
  have hirr : W.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
    intro i j
    fin_cases i; fin_cases j
    exact ⟨1, one_pos, by norm_num [W]⟩
  let hW : IsMixingMatrix W := ⟨hcol, hirr, fun i ↦ by fin_cases i; norm_num [W]⟩
  have hπ_eq : hW.perronVec = (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    refine (hW.eq_perronVec (π := fun _ ↦ 1) (fun _ ↦ one_pos) (by simp) ?_).symm
    ext i
    fin_cases i
    norm_num [W, Matrix.mulVec, dotProduct]
  have havg_eq : (fun x ↦ ((1 : ℝ)⁻¹) * ∑ k : Fin 1, quadCost (A k) (b k) x) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖x‖ ^ 2 + ⟪(0 : _), x⟫_ℝ + 0 := by
    ext x
    simp [quadCost_def, A, b, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      sq_abs]
  have hf_sc : StrongConvexOn Set.univ (1 : ℝ)
      (fun x ↦ ((1 : ℝ)⁻¹) * ∑ k : Fin 1, quadCost (A k) (b k) x) := by
    rw [havg_eq]
    exact strongConvexOn_half_mul_norm_sq_add_inner 1 0 0
  have hme : ∀ k : Fin 1, quadHessianMaxEig (A k) (hA k) = 1 := fun _ ↦ quadHessianMaxEig_one
  have hstep : quadStepBound hW.perronVec A hA (1 / 2) = 4 / 3 := by
    rw [quadStepBound_def, hπ_eq]
    simp [hme]
    norm_num
  have havg : (2 : ℝ) / ((1 : ℝ) + ((1 : ℝ)⁻¹) * ∑ k : Fin 1,
      quadHessianMaxEig (A k) (hA k)) = 1 := by
    simp [hme]
    norm_num
  exact ⟨hW, hf_sc, hstep, havg, by rw [hstep, havg]; norm_num⟩

/-- **Counterexample for 2-agent unscaled stepsize bound**: on the uniform 2-agent mixing
matrix $W_{ij} = 1 / 2$ over $\mathbb{R}^2$ with $A_0 = A_1 = I_2$, $b = 0$, $\mu = 1$, and
$\varepsilon = 1 / 2$, all Case 2 hypotheses hold and
$\alpha_0 = \mathrm{quadStepBound} = 4 / 3 > 1 = 2 / (\mu + \bar{L})$, showing that the unscaled
stepsize $\alpha_0$ exceeds $2 / (\mu + \bar{L})$ even for $n = 2$ (whereas $\alpha_0 / n \le
2 / (\mu + \bar{L})$ holds for all $n \ge 2$). -/
theorem unifTwo_case2_unscaled_step_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let hA : ∀ k, (A k).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
    ∃ hW : IsMixingMatrix W,
      StrongConvexOn Set.univ (1 : ℝ)
        (fun x ↦ ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadCost (A k) (b k) x) ∧
      quadStepBound hW.perronVec A hA (1 / 2) = 4 / 3 ∧
      (2 : ℝ) / ((1 : ℝ) + ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadHessianMaxEig (A k) (hA k)) = 1 ∧
      (2 : ℝ) / ((1 : ℝ) + ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadHessianMaxEig (A k) (hA k)) <
        quadStepBound hW.perronVec A hA (1 / 2) := by
  intro W A hA b
  obtain ⟨hW, hπ_eq, _, _⟩ := unifTwo_mixing_rho_eq_zero
  have havg_eq : (fun x ↦ ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadCost (A k) (b k) x) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ ((1 : ℝ) / 2) * ‖x‖ ^ 2 + ⟪(0 : _), x⟫_ℝ + 0 := by
    ext x
    simp [Fin.sum_univ_two, quadCost_def, A, b, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq,
      sq_abs]
  have hf_sc : StrongConvexOn Set.univ (1 : ℝ)
      (fun x ↦ ((2 : ℝ)⁻¹) * ∑ k : Fin 2, quadCost (A k) (b k) x) := by
    rw [havg_eq]
    exact strongConvexOn_half_mul_norm_sq_add_inner 1 0 0
  have hme : ∀ k : Fin 2, quadHessianMaxEig (A k) (hA k) = 1 := fun _ ↦ quadHessianMaxEig_one
  have hstep : quadStepBound hW.perronVec A hA (1 / 2) = 4 / 3 := by
    rw [quadStepBound_def, hπ_eq]
    simp [hme]
    norm_num
  have havg : (2 : ℝ) / ((1 : ℝ) + ((2 : ℝ)⁻¹) * ∑ k : Fin 2,
      quadHessianMaxEig (A k) (hA k)) = 1 := by
    simp [hme]
    norm_num
  exact ⟨hW, hf_sc, hstep, havg, by rw [hstep, havg]; norm_num⟩

/-- **Counterexample for $T_\alpha(0)$ sign**: on `asymTwoMat` ($\mathbb{R}^2$) with constant
gradient map $g_k(x) = e_0$, we have $T_1(0) = -(1 : \mathbb{R}) \cdot J(\nabla F(0)) \neq
(1 : \mathbb{R}) \cdot J(\nabla F(0))$. -/
theorem asymTwo_gradPushOp_zero_sign_witness :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    ∃ hW : IsMixingMatrix asymTwoMat,
      gradPushOp asymTwoMat hW.perronVec g 1 0 =
        -(1 : ℝ) • mixOp asymTwoMat (fun j ↦ g j 0) ∧
      gradPushOp asymTwoMat hW.perronVec g 1 0 ≠
        (1 : ℝ) • mixOp asymTwoMat (fun j ↦ g j 0) := by
  intro g
  obtain ⟨hW, _⟩ := asymTwoMat_isMixing
  have heq : gradPushOp asymTwoMat hW.perronVec g 1 0 =
      -(1 : ℝ) • mixOp asymTwoMat (fun j ↦ g j 0) := by
    ext i m
    simp [gradPushOp_apply, mixOp_apply, Fin.sum_univ_two, g]
    ring
  refine ⟨hW, heq, fun hne ↦ ?_⟩
  rw [heq] at hne
  have h0 := congrFun (congrArg (fun u ↦ (u 0).ofLp) hne) 0
  simp [mixOp_apply, Fin.sum_univ_two, asymTwoMat, g] at h0
  norm_num at h0

end ErrataCounterexamples

end Papers.arxiv_2407_13564
