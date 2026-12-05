module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Zheng, Nicolas Loizou, Pengcheng
   You, Enrique Mallada, "Dissipative Gradient Descent Ascent Method: A Control Theory Inspired
   Algorithm for Min-max Optimization", arXiv:2403.09090v1, https://arxiv.org/abs/2403.09090v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09090.Bilinear
public import Papers.arxiv_2403_09090.DissipativityLMI

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Statement Discrepancy Counterexamples (`README.md#formalization-notes`)

Compiling counterexamples on genuine carriers under the paper's standing assumptions for every
statement discrepancy recorded in `README.md#formalization-notes`.

## Main declarations

- `errata_def2_basepoint_counterexample`: Definition 2 (`def: strongly convex concave`,
  `main.tex:148-151`) gradient basepoint `∇f(w)` vs `∇f(w')` on `f(x) = x²`.
- `errata_eq6_controlled_energy_counterexample`: Eq. (3) (`eq:V-controlled`, `main.tex:233-235`)
  missing `-2 η ⟨u_k, M z_k⟩` cross term.
- `errata_augmented_saddle_weight_counterexample`: Eq. (7) (`eq:augmented saddle flow`,
  `main.tex:317-320, 351`) regularization weight `ρ` vs `ρ / η` when applying vanilla GDA with
  step size `η`.
- `errata_ppm_lagrangian_scaling_counterexample`: Proximal Point Lagrangian
  (`eq:Proximal Point Lagrangian`, `main.tex:341, 705`) coefficient `η / 2` vs `1 / (2 η)`.
- `errata_thm1_rho_ge_one_counterexample`: Theorem 2 (`thm: Bilinear linear convergence`,
  `main.tex:417-451`) non-convergence at `ρ = 1` (period-12 limit cycle).
- `errata_thm1_nonsquare_saddle_counterexample`: Theorem 2 (`thm: Bilinear linear convergence`,
  `main.tex:417-451`) non-uniqueness of saddle points when `m < n` (`2 × 1` full-rank `A`: iterates
  converge to `bilinLimSaddleX` rather than `(0, 0)`).
- `errata_thm1_boundary_jordan_counterexample`: Theorem 2 (`thm: Bilinear linear convergence`,
  `main.tex:417-451`) defective `2 × 2` Jordan block at `η = 2ρ / σ_max(A)` when `κ = 1`.
- `errata_remark2_eigenvalue_counterexample`: Remark 2 (`main.tex:849`) GDA eigenvalue squared
  modulus `1 + η² σ²` vs `1 ± (1/2) η² σ²`.
- `errata_thm2_no_prefactor_counterexample`: Theorem 3 (`thm: Strongly monotone linear convergence`,
  Eq. (11), `eq: Str Mon linear rate`, `main.tex:493-496`) strict single-step energy growth
  `V_1 > V_0` under Assumption 1 (`μ = 3`, `L = 15`), refuting `V_k ≤ r^k V_0` without a prefactor
  `β > 1`.
- `errata_appendixC_iqc_counterexample`: Appendix C (`main.tex:515, 939, 956, 978`) quadratic
  sector inequality failure for saddle operators under Assumption 1 (`μ = 3`, `L = 15`).
- `errata_appendixC_lmi_counterexample`: Appendix C (Eq. (18), `eq: Dis LMI`, `main.tex:969-997`)
  indefiniteness of the displayed `3 × 3` LMI matrix with `P = (L + μ)² I` and off-diagonal entry
  `(-μ + L)`.
-/

public section

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2403_09090

section SourceErrataCounterexamples

/-- **Errata counterexample (Definition 2, `def: strongly convex concave`, `main.tex:148-151`)**:
`f(x) = x^2` on `ℝ` is `2`-strongly convex with derivative `g(x) = 2x`, yet evaluating the
gradient at `w = 1` instead of `w' = 0` violates `f(w') + g(w)(w - w') + (μ/2)(w - w')^2 ≤ f(w)`. -/
theorem errata_def2_basepoint_counterexample :
    StrongConvexOn Set.univ (2 : ℝ) (fun x : ℝ ↦ x ^ 2) ∧
      (∀ x : ℝ, HasFDerivAt (fun t : ℝ ↦ t ^ 2) (innerSL ℝ (2 * x)) x) ∧
      ¬ ((0 : ℝ) ^ 2 + ⟪(2 : ℝ) * 1, (1 : ℝ) - 0⟫_ℝ + (2 / 2 : ℝ) * ‖(1 : ℝ) - 0‖ ^ 2 ≤
        (1 : ℝ) ^ 2) := by
  have hd : ∀ x : ℝ, HasFDerivAt (fun t : ℝ ↦ t ^ 2) (innerSL ℝ (2 * x)) x := fun x ↦ by
    have h1 : HasFDerivAt (fun t : ℝ ↦ t * t)
        (x • ContinuousLinearMap.id ℝ ℝ + x • ContinuousLinearMap.id ℝ ℝ) x :=
      (hasFDerivAt_id x).mul (hasFDerivAt_id x)
    have hfn : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t * t := by ext t; ring
    rw [hfn]
    convert h1 using 1
    ext
    simp [innerSL_apply_apply]
    ring
  refine ⟨?_, hd, by norm_num⟩
  rw [strongConvex_firstOrder_iff hd]
  intro w w'
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (w - w')]

/-- **Errata counterexample (Eq. (3), `eq:V-controlled`, `main.tex:233-235`)**:
for `η = 1`, `z = (1, 0)`, `u = (0, 1)`, omitting `-2 η ⟨u, M z⟩` gives `3` instead of `5`. -/
theorem errata_eq6_controlled_energy_counterexample :
    simpleEnergy (controlledSimpleGdaStep 1 (1, 0) (0, 1)) = 5 ∧
      (1 + (1 : ℝ) ^ 2) * simpleEnergy (1, 0) + 2 * (0 * 1 + 1 * 0) + simpleEnergy (0, 1) = 3 := by
  simp only [controlledSimpleGdaStep_apply, simpleEnergy_apply]
  norm_num

/-- **Errata counterexample (Eq. (7), `eq:augmented saddle flow`, `main.tex:317-320, 351`)**:
for `f = simpleBilin` on `ℝ` (`f(x, y) = x * y`), `η = 2`, `ρ = 1 / 2`, and `(x, xhat, y, yhat) =
(1, 0, 0, 0)`, applying vanilla GDA (`gdaStep` with step size `η = 2`) to `augmentedSaddle
simpleBilin ρ` (whose Fréchet gradients on `WithLp 2 (ℝ × ℝ)` are `gradAugX` and `gradAugY`)
produces `(0, 1, 2, 0)` (damping coefficient `η * ρ = 1`), which differs from `dgdaStep` at
`(η, ρ) = (2, 1 / 2)`, namely `(1 / 2, 1 / 2, 2, 0)` (recovering `dgdaStep` requires
regularization weight `ρ / η`). -/
theorem errata_augmented_saddle_weight_counterexample :
    let η : ℝ := 2
    let ρ : ℝ := 1 / 2
    let gradX : ℝ → ℝ → ℝ := fun _ y ↦ y
    let gradY : ℝ → ℝ → ℝ := fun x _ ↦ x
    let gradAugX : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
      fun p q ↦ WithLp.toLp 2 (gradX p.fst q.fst + ρ • (p.fst - p.snd), ρ • (p.snd - p.fst))
    let gradAugY : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
      fun p q ↦ WithLp.toLp 2 (gradY p.fst q.fst - ρ • (q.fst - q.snd), -ρ • (q.snd - q.fst))
    (∀ p q, HasFDerivAt (fun p' : WithLp 2 (ℝ × ℝ) ↦ augmentedSaddle simpleBilin ρ p'.ofLp q.ofLp)
      (innerSL ℝ (gradAugX p q)) p) ∧
    (∀ p q, HasFDerivAt (fun q' : WithLp 2 (ℝ × ℝ) ↦ augmentedSaddle simpleBilin ρ p.ofLp q'.ofLp)
      (innerSL ℝ (gradAugY p q)) q) ∧
    (let res := gdaStep gradAugX gradAugY η (WithLp.toLp 2 (1, 0), WithLp.toLp 2 (0, 0))
     (res.1.fst, res.1.snd, res.2.fst, res.2.snd) = (0, 1, 2, 0) ∧
       dgdaStep gradX gradY η ρ (1, 0, 0, 0) = (1 / 2, 1 / 2, 2, 0) ∧
       (res.1.fst, res.1.snd, res.2.fst, res.2.snd) ≠ dgdaStep gradX gradY η ρ (1, 0, 0, 0)) := by
  intro η ρ gradX gradY gradAugX gradAugY
  have hfx : ∀ x y : ℝ, HasFDerivAt (fun x' : ℝ ↦ simpleBilin x' y)
      (innerSL ℝ (gradX x y)) x := fun x y ↦ by
    have h1 : HasFDerivAt (fun x' : ℝ ↦ simpleBilin x' y)
        ((1 : ℝ) • y • ContinuousLinearMap.id ℝ ℝ) x := by
      simpa [simpleBilin_def] using (hasFDerivAt_id x).mul_const y
    refine h1.congr_fderiv ?_
    ext
    dsimp only [gradX]
    simp only [one_smul, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hfy : ∀ x y : ℝ, HasFDerivAt (fun y' : ℝ ↦ simpleBilin x y')
      (innerSL ℝ (gradY x y)) y := fun x y ↦ by
    have h1 : HasFDerivAt (fun y' : ℝ ↦ simpleBilin x y')
        (x • ContinuousLinearMap.id ℝ ℝ) y := by
      simpa [simpleBilin_def] using (hasFDerivAt_id y).const_mul x
    refine h1.congr_fderiv ?_
    ext
    dsimp only [gradY]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨fun p q ↦ hasFDerivAt_augmentedSaddle_left hfx ρ p q,
    fun p q ↦ hasFDerivAt_augmentedSaddle_right hfy ρ p q, ?_⟩
  dsimp only [η, ρ, gradX, gradY, gradAugX, gradAugY]
  simp only [gdaStep_apply, dgdaStep_apply, WithLp.sub_fst, WithLp.sub_snd, WithLp.add_fst,
    WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    smul_eq_mul]
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro hEq
  have h1 := congrArg Prod.fst hEq
  norm_num at h1

/-- **Errata counterexample (`eq:Proximal Point Lagrangian`, `main.tex:341, 705`)**:
for `f(x, y) = x * y` on `ℝ` with `η = 2` and `(x_k, y_k) = (1, 0)`, the implicit PPM step
(`eq: PPM`) is `(x_{k+1}, y_{k+1}) = (1 / 5, 2 / 5)` (the unique saddle point with regularization
`1 / (2 η)`), whereas the displayed Lagrangian `f(x, y) + (η / 2)(x - x_k)^2 - (η / 2)(y - y_k)^2`
has unique saddle point `(4 / 5, 2 / 5) ≠ (1 / 5, 2 / 5)`. -/
theorem errata_ppm_lagrangian_scaling_counterexample :
    let η : ℝ := 2
    let p_curr : ℝ × ℝ := (1, 0)
    let p_ppm : ℝ × ℝ := (1 / 5, 2 / 5)
    IsProximalPointStep (fun _ y : ℝ ↦ y) (fun x _ : ℝ ↦ x) η p_curr p_ppm ∧
      IsSaddlePoint
        (fun x y : ℝ ↦ simpleBilin x y + (1 / (2 * η)) * (x - p_curr.1) ^ 2 -
          (1 / (2 * η)) * (y - p_curr.2) ^ 2)
        p_ppm.1 p_ppm.2 ∧
      ¬ IsSaddlePoint
        (fun x y : ℝ ↦ simpleBilin x y + (η / 2) * (x - p_curr.1) ^ 2 -
          (η / 2) * (y - p_curr.2) ^ 2)
        p_ppm.1 p_ppm.2 := by
  intro η p_curr p_ppm
  refine ⟨?_, ?_, ?_⟩
  · rw [isProximalPointStep_iff]
    dsimp only [η, p_curr, p_ppm, smul_eq_mul]
    norm_num
  · rw [isSaddlePoint_def]
    intro x y
    dsimp only [η, p_curr, p_ppm]
    simp only [simpleBilin_apply]
    exact ⟨by nlinarith [sq_nonneg (y - 2 / 5)], by nlinarith [sq_nonneg (x - 1 / 5)]⟩
  · intro hsp
    have h := ((isSaddlePoint_def _ _ _).1 hsp (4 / 5) (2 / 5)).2
    dsimp only [η, p_curr, p_ppm] at h
    simp only [simpleBilin_apply] at h
    norm_num at h

/-- **Errata counterexample (Theorem 2, `ρ = 1` non-convergence, `main.tex:417-451`)**:
at `ρ = 1, η = 1` on `1 × 1` `A = 1`, DGDA iterates from `(1, 0, 0, 0)` cycle with period 12 and
keep Lyapunov energy `1 ≤ V_k` (oscillating between `1` and `2`, never converging to `0`). -/
theorem errata_thm1_rho_ge_one_counterexample (k : ℕ) :
    let gradX : ℝ → ℝ → ℝ := fun _ y ↦ y
    let gradY : ℝ → ℝ → ℝ := fun x _ ↦ x
    1 ≤ dgdaLyapunov (dgdaIter gradX gradY 1 1 1 0 0 0 k) 0 0 := by
  intro gradX gradY
  have hseq : ∀ t : ℕ,
      dgdaIter gradX gradY 1 1 1 0 0 0 t =
        if t % 12 = 0 then (1, 0, 0, 0)
        else if t % 12 = 1 then (0, 1, 1, 0)
        else if t % 12 = 2 then (0, 0, 0, 1)
        else if t % 12 = 3 then (0, 0, 1, 0)
        else if t % 12 = 4 then (-1, 0, 0, 1)
        else if t % 12 = 5 then (0, -1, 0, 0)
        else if t % 12 = 6 then (-1, 0, 0, 0)
        else if t % 12 = 7 then (0, -1, -1, 0)
        else if t % 12 = 8 then (0, 0, 0, -1)
        else if t % 12 = 9 then (0, 0, -1, 0)
        else if t % 12 = 10 then (1, 0, 0, -1)
        else (0, 1, 0, 0) := by
    intro t
    induction t with
    | zero => simp [dgdaIter_zero]
    | succ t ih =>
      rw [dgdaIter_succ, ih]
      have hmod : t % 12 < 12 := Nat.mod_lt t (by decide)
      have hsucc : (t + 1) % 12 = (t % 12 + 1) % 12 := Nat.add_mod t 1 12
      interval_cases h : t % 12 <;>
        simp [dgdaStep_apply, gradX, gradY, hsucc]
  rw [hseq k]
  have hmod : k % 12 < 12 := Nat.mod_lt k (by decide)
  interval_cases h : k % 12 <;> simp [dgdaLyapunov_apply]

/-- **Errata counterexample (Theorem 2, non-square saddle-point selection when `m < n`)**:
for `n = 2, m = 1` and `A = [[1], [0]] : Matrix (Fin 2) (Fin 1) ℝ`, `A` satisfies
`IsFullRankBilinear A` and `(0, 0)` is a saddle point of `bilinObj A`, yet starting from
`x₀ = xhat₀ = e₁ ∈ ker(Aᵀ)` and `y₀ = yhat₀ = 0`, the DGDA state stays fixed at
`(e₁, e₁, 0, 0)` with constant distance `V_k(0, 0) = 2` to `(0, 0)` for all `k` (converging
instead to `(bilinLimSaddleX hA e₁ e₁, 0) = (e₁, 0)`). -/
theorem errata_thm1_nonsquare_saddle_counterexample (η ρ : ℝ) (k : ℕ) :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    IsFullRankBilinear A ∧
      IsSaddlePoint (bilinObj A) 0 0 ∧
      IsSaddlePoint (bilinObj A) e₁ 0 ∧
      dgdaLyapunov
        (dgdaIter (bilinGradX A) (bilinGradY A) η ρ e₁ e₁
          (0 : EuclideanSpace ℝ (Fin 1)) 0 k) 0 0 = 2 := by
  intro A e₁
  have hA : IsFullRankBilinear A := by
    refine ⟨by decide, by decide, ?_⟩
    have hinj : Function.Injective A.mulVec := by
      intro u v huv
      ext j
      fin_cases j
      have h0 := congrFun huv 0
      simpa [A, Matrix.mulVec, dotProduct] using h0
    have hcard := (Matrix.rank_eq_card_iff_mulVec_injective A).2 hinj
    simpa using hcard
  have hATe₁ : Aᵀ.toEuclideanLin e₁ = 0 := by
    ext j
    fin_cases j
    simp [A, e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hsp0 : IsSaddlePoint (bilinObj A) 0 0 := by
    rw [isSaddlePoint_bilinObj_iff]; simp
  have hspe₁ : IsSaddlePoint (bilinObj A) e₁ 0 := by
    rw [isSaddlePoint_bilinObj_iff]
    exact ⟨map_zero _, hATe₁⟩
  have hiter : ∀ t : ℕ,
      dgdaIter (bilinGradX A) (bilinGradY A) η ρ e₁ e₁
        (0 : EuclideanSpace ℝ (Fin 1)) 0 t = (e₁, e₁, 0, 0) := by
    intro t
    induction t with
    | zero => simp [dgdaIter_zero]
    | succ t ih =>
      rw [dgdaIter_succ, ih, dgdaStep_apply, bilinGradX_apply, bilinGradY_apply,
        map_zero, hATe₁]
      simp
  refine ⟨hA, hsp0, hspe₁, ?_⟩
  rw [hiter k, dgdaLyapunov_apply]
  have hn : ‖e₁‖ ^ 2 = 1 := by simp [e₁]
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    hn]
  norm_num

/-- **Errata counterexample (Theorem 2, Jordan boundary `η = 2ρ / σ_max` with `κ = 1`)**:
at `ρ = 1 / 2, η = 1` on `1 × 1` `A = 1`, `r = 1 - 2ρ + 2ρ² = 1 / 2`, and from `(1, 0, 0, 0)`
the exact energy is `V_k = (k² + k + 1) * (1 / 2)^k` (with `V_0 = 1`), so
`V_k ≤ β * (1 / 2)^k * V_0` fails for every constant `β > 0` independent of `k`. -/
theorem errata_thm1_boundary_jordan_counterexample :
    ∀ β : ℝ, ∃ k : ℕ,
      let gradX : ℝ → ℝ → ℝ := fun _ y ↦ y
      let gradY : ℝ → ℝ → ℝ := fun x _ ↦ x
      β * (1 / 2 : ℝ) ^ k * dgdaLyapunov ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) 0 0 <
        dgdaLyapunov (dgdaIter gradX gradY 1 (1 / 2) 1 0 0 0 k) 0 0 := by
  intro β
  let gradX : ℝ → ℝ → ℝ := fun _ y ↦ y
  let gradY : ℝ → ℝ → ℝ := fun x _ ↦ x
  have hseq : ∀ t : ℕ, ∃ a b c d : ℝ,
      dgdaIter gradX gradY 1 (1 / 2) 1 0 0 0 t = (a, b, c, d) ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = ((t : ℝ) ^ 2 + (t : ℝ) + 1) * (1 / 2 : ℝ) ^ t ∧
      a ^ 2 + c ^ 2 = ((t : ℝ) ^ 2 + 2 * (t : ℝ) + 2) * (1 / 2 : ℝ) ^ (t + 1) ∧
      (a - b) ^ 2 + (c - d) ^ 2 = ((t : ℝ) ^ 2 + 1) * (1 / 2 : ℝ) ^ t ∧
      a * d - b * c = -((t : ℝ) * ((t : ℝ) + 1)) * (1 / 2 : ℝ) ^ (t + 1) := by
    intro t
    induction t with
    | zero =>
      refine ⟨1, 0, 0, 0, by simp [dgdaIter_zero], by norm_num, by norm_num, by norm_num,
        by norm_num⟩
    | succ t ih =>
      rcases ih with ⟨a, b, c, d, hit, hN, hP, hD, hQ⟩
      refine ⟨(1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b - c,
        (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b,
        (1 / 2 : ℝ) * c + (1 / 2 : ℝ) * d + a,
        (1 / 2 : ℝ) * c + (1 / 2 : ℝ) * d, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dgdaIter_succ, hit, dgdaStep_apply]
        dsimp only [gradX, gradY, smul_eq_mul]
        refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
      · have hid : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b - c) ^ 2 +
            ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ 2 +
            ((1 / 2 : ℝ) * c + (1 / 2 : ℝ) * d + a) ^ 2 +
            ((1 / 2 : ℝ) * c + (1 / 2 : ℝ) * d) ^ 2 =
            (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) -
              (1 / 2 : ℝ) * ((a - b) ^ 2 + (c - d) ^ 2) +
              (a ^ 2 + c ^ 2) + (a * d - b * c) := by ring
        rw [hid, hN, hD, hP, hQ]
        push_cast
        rw [pow_succ' (1 / 2 : ℝ) t]
        ring
      · have hid : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b - c) ^ 2 +
            ((1 / 2 : ℝ) * c + (1 / 2 : ℝ) * d + a) ^ 2 =
            (1 / 2 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) -
              (1 / 4 : ℝ) * ((a - b) ^ 2 + (c - d) ^ 2) +
              (a ^ 2 + c ^ 2) + (a * d - b * c) := by ring
        rw [hid, hN, hD, hP, hQ]
        push_cast
        rw [pow_succ' (1 / 2 : ℝ) (t + 1), pow_succ' (1 / 2 : ℝ) t]
        ring
      · have hid : (((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b - c) -
            ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b)) ^ 2 +
            (((1 / 2 : ℝ) * c + (1 / 2 : ℝ) * d + a) -
            ((1 / 2 : ℝ) * c + (1 / 2 : ℝ) * d)) ^ 2 = a ^ 2 + c ^ 2 := by ring
        rw [hid, hP]
        push_cast
        ring
      · have hid :
            ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b - c) *
              ((1 / 2 : ℝ) * c + (1 / 2 : ℝ) * d) -
            ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) *
              ((1 / 2 : ℝ) * c + (1 / 2 : ℝ) * d + a) =
            -(1 / 2 : ℝ) * (a ^ 2 + c ^ 2) -
              (1 / 4 : ℝ) *
                ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - ((a - b) ^ 2 + (c - d) ^ 2)) := by
          ring
        rw [hid, hP, hN, hD]
        push_cast
        rw [pow_succ' (1 / 2 : ℝ) (t + 1), pow_succ' (1 / 2 : ℝ) t]
        ring
  refine ⟨Nat.ceil |β| + 1, ?_⟩
  dsimp only
  rcases hseq (Nat.ceil |β| + 1) with ⟨a, b, c, d, hit, hN, _, _, _⟩
  rw [hit]
  have hv0 : dgdaLyapunov ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) 0 0 = 1 := by
    rw [dgdaLyapunov_apply]; norm_num
  have hvk : dgdaLyapunov (a, b, c, d) 0 0 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [dgdaLyapunov_apply]
    simp only [sub_zero, Real.norm_eq_abs, sq_abs]
    ring
  rw [hv0, hvk, hN, mul_one]
  set k : ℕ := Nat.ceil |β| + 1
  have hk_ge : |β| + 1 ≤ (k : ℝ) := by
    dsimp only [k]
    push_cast
    linarith [Nat.le_ceil |β|]
  have hβ_lt : β < (k : ℝ) ^ 2 + (k : ℝ) + 1 := by
    have h1 : β ≤ |β| := le_abs_self β
    have h2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
    linarith
  exact mul_lt_mul_of_pos_right hβ_lt (by positivity)

/-- **Errata counterexample (Remark 2, `main.tex:849`)**:
at `ρ = 0`, `η = 1`, `σ = 1`, the GDA eigenvalue `μ = 1 + i η σ` has squared modulus
`|μ|² = 1 + η² σ² = 2` (and single-step GDA energy grows by factor `2`), rather than
`1 ± (1 / 2) η² σ² ∈ {3 / 2, 1 / 2}`. -/
theorem errata_remark2_eigenvalue_counterexample :
    let μ : ℂ := 1 + Complex.I
    Complex.normSq μ = 2 ∧
      Complex.normSq μ ≠ 1 + (1 / 2 : ℝ) * 1 ^ 2 * 1 ^ 2 ∧
      Complex.normSq μ ≠ 1 - (1 / 2 : ℝ) * 1 ^ 2 * 1 ^ 2 := by
  intro μ
  have h : Complex.normSq μ = 2 := by
    have h1 := Complex.normSq_add_mul_I 1 1
    dsimp only [μ]
    simpa [one_mul] using h1.trans (by norm_num)
  refine ⟨h, ?_, ?_⟩ <;> rw [h] <;> norm_num

/-- Helper constructing the `1 × 1` strongly convex–strongly concave smooth quadratic witness
`f(x, y) = (3 / 2) x² - (3 / 2) y² + 12 x y` on `EuclideanSpace ℝ (Fin 1)` with `μ = 3` and
`L = 15` (`3 • I`, `3 • I`, `12 • I`). -/
private theorem scsc_counterexample_quad_smooth :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := (12 : ℝ) • 1
    IsStronglyConvexConcaveSmooth (scscQuadObj A A C)
      (scscQuadGradX A C) (scscQuadGradY A C) 3 15 ∧
      IsSaddlePoint (scscQuadObj A A C) 0 0 := by
  intro A C
  have hA : A.IsHermitian := by simp [A, Matrix.IsHermitian]
  have hμA : (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ A := le_rfl
  have hCL : ‖C‖ ≤ 12 := by
    dsimp only [C]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
    have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by simp
    linarith
  have hf0 := isStronglyConvexConcaveSmooth_scscQuadObj hA hA (by norm_num)
    hμA hμA hμA hμA hCL (by norm_num) (by norm_num) (by norm_num)
  have h15 : max (3 : ℝ) 3 + 12 = 15 := by norm_num
  rw [h15] at hf0
  refine ⟨hf0, ?_⟩
  rw [isSaddlePoint_iff_grad_eq_zero hf0.hasFDeriv_left hf0.hasFDeriv_right
    (fun y ↦ (hf0.strongConvex_left y).convexOn (fun _ ↦ by positivity))
    (fun x ↦ ⟨(hf0.strongConcave_right x).1, fun y₁ _ y₂ _ a b ha hb hab ↦ by
      have h := (hf0.strongConcave_right x).2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
      dsimp only at h ⊢
      have hnn : 0 ≤ a * b * ((3 : ℝ) / 2 * ‖y₁ - y₂‖ ^ 2) := by positivity
      linarith⟩)
    0 0]
  simp [scscQuadGradX_apply, scscQuadGradY_apply]

/-- **Errata counterexample (Theorem 3, Eq. (11), `eq: Str Mon linear rate`, `main.tex:493-496`)**:
on `f(x, y) = (3 / 2) x² - (3 / 2) y² + 12 x y` (`IsStronglyConvexConcaveSmooth` with `μ = 3`
and `L = 15`, unique saddle point `(0, 0)`), running DGDA with `ρ = 1 / 2` and
`η = 1 / (L + μ) = 1 / 18` from `x₀ = xhat₀ = e₀`, `y₀ = yhat₀ = 0` yields `V_0 = 2` and
`V_1 = 77 / 36 > 2 = V_0`, refuting `V_1 ≤ r * V_0` for EVERY contraction rate `r ≤ 1` unless a
leading prefactor `β > 1` is included. -/
theorem errata_thm2_no_prefactor_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := (12 : ℝ) • 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let z₀ : EuclideanSpace ℝ (Fin 1) := 0
    IsStronglyConvexConcaveSmooth (scscQuadObj A A C)
      (scscQuadGradX A C) (scscQuadGradY A C) 3 15 ∧
      IsSaddlePoint (scscQuadObj A A C) 0 0 ∧
      dgdaLyapunov (e₀, e₀, z₀, z₀) 0 0 = 2 ∧
      dgdaLyapunov
          (dgdaIter (scscQuadGradX A C) (scscQuadGradY A C)
            (1 / (15 + 3 : ℝ)) (1 / 2) e₀ e₀ z₀ z₀ 1) 0 0 = 77 / 36 ∧
      ∀ r : ℝ, r ≤ 1 →
        ¬ (dgdaLyapunov
            (dgdaIter (scscQuadGradX A C) (scscQuadGradY A C)
              (1 / (15 + 3 : ℝ)) (1 / 2) e₀ e₀ z₀ z₀ 1) 0 0 ≤
          r * dgdaLyapunov (e₀, e₀, z₀, z₀) 0 0) := by
  intro A C e₀ z₀
  rcases scsc_counterexample_quad_smooth with ⟨hf, hsp⟩
  have he0_norm : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have hV0 : dgdaLyapunov (e₀, e₀, z₀, z₀) 0 0 = 2 := by
    rw [dgdaLyapunov_apply]
    simp only [z₀, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      he0_norm]
    norm_num
  have hsmul_id : ∀ c : ℝ,
      (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin e₀ = c • e₀ := fun c ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hgx : scscQuadGradX A C e₀ z₀ = (3 : ℝ) • e₀ := by
    rw [scscQuadGradX_apply]
    dsimp only [A, C, z₀]
    rw [map_zero, add_zero, hsmul_id]
  have hgy : scscQuadGradY A C e₀ z₀ = (12 : ℝ) • e₀ := by
    rw [scscQuadGradY_apply]
    dsimp only [A, C, z₀]
    rw [map_zero, neg_zero, zero_add, Matrix.transpose_smul, Matrix.transpose_one, hsmul_id]
  have hV1 : dgdaLyapunov
      (dgdaIter (scscQuadGradX A C) (scscQuadGradY A C)
        (1 / (15 + 3 : ℝ)) (1 / 2) e₀ e₀ z₀ z₀ 1) 0 0 = 77 / 36 := by
    rw [dgdaIter_succ, dgdaIter_zero, dgdaStep_apply, hgx, hgy, dgdaLyapunov_apply]
    have hx1 : e₀ - (1 / (15 + 3 : ℝ)) • ((3 : ℝ) • e₀) - (1 / 2 : ℝ) • (e₀ - e₀) - 0 =
        (5 / 6 : ℝ) • e₀ := by module
    have hxhat1 : e₀ - (1 / 2 : ℝ) • (e₀ - e₀) - 0 = e₀ := by module
    have hy1 : z₀ + (1 / (15 + 3 : ℝ)) • ((12 : ℝ) • e₀) - (1 / 2 : ℝ) • (z₀ - z₀) - 0 =
        (2 / 3 : ℝ) • e₀ := by dsimp only [z₀]; module
    have hyhat1 : z₀ - (1 / 2 : ℝ) • (z₀ - z₀) - 0 = 0 := by dsimp only [z₀]; module
    rw [hx1, hxhat1, hy1, hyhat1]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he0_norm, mul_one, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    norm_num
  refine ⟨hf, hsp, hV0, hV1, fun r hr ↦ ?_⟩
  rw [hV0, hV1]
  linarith

/-- **Errata counterexample (Appendix C supply rate IQC, `main.tex:515, 939, 956, 978`)**:
on `f(x, y) = (3 / 2) x² - (3 / 2) y² + 12 x y` (`IsStronglyConvexConcaveSmooth` with `μ = 3`,
`L = 15`, unique saddle `(0, 0)`), at `z = (e₀, 0)` and `w = F(z) = (3 e₀, -12 e₀)`, BOTH the
displayed supply rate `2 μ L ‖z‖² + 2 (-μ + L) ⟪z, w⟫ + 2 ‖w‖² = 468 > 0` AND the co-coercive
convex-gradient sector form `2 μ L ‖z‖² - 2 (L + μ) ⟪z, w⟫ + 2 ‖w‖² = 288 > 0` are strictly
positive rather than `≤ 0` (because general saddle operators under Assumption 1 are strongly
monotone and Lipschitz, not co-coercive gradients). -/
theorem errata_appendixC_iqc_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := (12 : ℝ) • 1
    let μ : ℝ := 3
    let L : ℝ := 15
    let z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 (EuclideanSpace.single 0 1, 0)
    let w := MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY A C) z
    IsStronglyConvexConcaveSmooth (scscQuadObj A A C)
      (scscQuadGradX A C) (scscQuadGradY A C) μ L ∧
      MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY A C) 0 = 0 ∧
      0 < 2 * μ * L * ‖z‖ ^ 2 + 2 * (-μ + L) * ⟪z, w⟫_ℝ + 2 * ‖w‖ ^ 2 ∧
      0 < 2 * μ * L * ‖z‖ ^ 2 - 2 * (L + μ) * ⟪z, w⟫_ℝ + 2 * ‖w‖ ^ 2 := by
  intro A C μ L z w
  rcases scsc_counterexample_quad_smooth with ⟨hf, _⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0_norm : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have he0_inn : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm]
  have hsmul_id : ∀ c : ℝ,
      (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin e₀ = c • e₀ := fun c ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hF0 : MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY A C) 0 = 0 := by
    rw [MonotoneEquation.saddleOperator_eq_zero_iff]
    simp [scscQuadGradX_apply, scscQuadGradY_apply]
  have hwfst : w.fst = (3 : ℝ) • e₀ := by
    dsimp only [w, z]
    rw [MonotoneEquation.saddleOperator_fst, scscQuadGradX_apply]
    dsimp only [A, C]
    change ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin e₀ +
      ((12 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin 0 = (3 : ℝ) • e₀
    rw [map_zero, add_zero, hsmul_id]
  have hwsnd : w.snd = (-12 : ℝ) • e₀ := by
    dsimp only [w, z]
    rw [MonotoneEquation.saddleOperator_snd, scscQuadGradY_apply]
    dsimp only [A, C]
    change -(-((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin 0 +
      ((12 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ.toEuclideanLin e₀) = (-12 : ℝ) • e₀
    rw [map_zero, neg_zero, zero_add, Matrix.transpose_smul, Matrix.transpose_one, hsmul_id,
      neg_smul]
  have hz_norm : ‖z‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖e₀‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1
    rw [he0_norm]; simp
  have hw_norm : ‖w‖ ^ 2 = 153 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, hwfst, hwsnd]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he0_norm, mul_one]
    norm_num
  have hzw_inn : ⟪z, w⟫_ℝ = 3 := by
    rw [WithLp.prod_inner_apply]
    change ⟪e₀, w.fst⟫_ℝ + ⟪(0 : EuclideanSpace ℝ (Fin 1)), w.snd⟫_ℝ = 3
    rw [hwfst, real_inner_smul_right, he0_inn, inner_zero_left]
    norm_num
  refine ⟨hf, hF0, ?_, ?_⟩ <;>
    · rw [hz_norm, hw_norm, hzw_inn]; dsimp only [μ, L]; norm_num

/-- **Errata counterexample (Appendix C displayed `3 × 3` LMI, Eq. (18), `eq: Dis LMI`,
`main.tex:969-997`)**:
for `μ = 1`, `L = 3`, `ρ = 1 / 2`, `η = 1 / (L + μ) = 1 / 4`, `α² = dgdaScscRate 1 3 = 7 / 8`,
`P = (L + μ)² I = 16 I`, and the displayed supply matrix `X` with `(1, 3)` entry `(-μ + L) = 2`,
the matrix `-dissipativityLmiMat A B P X α²` is NOT positive semidefinite (witnessed on
`(1, 1, -4)`, where the quadratic form equals `-30 < 0`). -/
theorem errata_appendixC_lmi_counterexample :
    let μ : ℝ := 1
    let L : ℝ := 3
    let ρ : ℝ := 1 / 2
    let η : ℝ := 1 / (L + μ)
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 - ρ else ρ
    let B : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then -η else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := ((L + μ) ^ 2) • 1
    let X : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
      Matrix.of fun p q ↦
        match p, q with
        | Sum.inl 0, Sum.inl 0 => 2 * μ * L
        | Sum.inl 0, Sum.inr 0 => -μ + L
        | Sum.inr 0, Sum.inl 0 => -μ + L
        | Sum.inr 0, Sum.inr 0 => 2
        | _, _ => 0
    dgdaScscRate μ L = 7 / 8 ∧
      ¬ (-dissipativityLmiMat A B P X (dgdaScscRate μ L)).PosSemidef := by
  intro μ L ρ η A B P X
  have hrate : dgdaScscRate μ L = 7 / 8 := by
    rw [dgdaScscRate_def]
    dsimp only [μ, L]
    have hsq : (3 + 1 : ℝ) ^ 4 + 16 * 3 ^ 2 * 1 ^ 2 = 20 ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hrate, fun hpsd ↦ ?_⟩
  rw [hrate] at hpsd
  let ξ : Fin 2 → ℝ := fun _ ↦ 1
  let w : Fin 1 → ℝ := fun _ ↦ -4
  have hstep := dissipativity_lmi_step hpsd ξ w
  have hAxBw : A.mulVec ξ + B.mulVec w = fun i ↦ if i = 0 then 2 else 1 := by
    ext i
    fin_cases i <;>
      norm_num [A, B, ξ, w, ρ, η, μ, L, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hqnext : quadStorage P (A.mulVec ξ + B.mulVec w) = 80 := by
    rw [hAxBw, quadStorage_def]
    norm_num [P, μ, L, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hqξ : quadStorage P ξ = 32 := by
    rw [quadStorage_def]
    norm_num [P, ξ, μ, L, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hqX : quadStorage X (Sum.elim ξ w) = 22 := by
    rw [quadStorage_def]
    norm_num [X, ξ, w, μ, L, Fintype.sum_sum_type, Fin.sum_univ_two, dotProduct, Matrix.mulVec]
  linarith [hstep, hqnext, hqξ, hqX]

end SourceErrataCounterexamples

end Papers.arxiv_2403_09090
