module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idan Sorin, Michael Tulchinsky, "Infinite
   Bifurcations in Thomas system", arXiv:2408.09525 (v1), https://arxiv.org/abs/2408.09525v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2408_09525.GlobalStability

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Analytical Chaos Identities (`§3`) and the Conservative Limit `b = 0` (`§4`)

Formalization of the analytical content of §3 (`The chaos regime`, `main.tex:146–254`) and §4
(`The case b=0`, `main.tex:258–286`) of Sorin and Tulchinsky, `arXiv:2408.09525v1`:

1. **Phase-space divergence, variational equation, and Kaplan–Yorke dimension (`§3`)**:
   - Exact coordinate divergence `Dynamics.divergence (thomasField b) u = -3 * b` (`< 0` for
     `b > 0`, `= 0` for `b = 0`, `main.tex:150, 280`).
   - Tangent variational equation `Y'(t) = thomasJacobian b (u t) * Y(t)` with `Y(0) = 1`
     (`Eqs. (6)–(8)`, `main.tex:169–178`): global existence and uniqueness
     (`existsUnique_thomasVariationalSol`) for any continuous trajectory `u : ℝ → Fin 3 → ℝ`,
     Liouville volume contraction `(Y t).det = Real.exp (-3 * b * t)` (`→ 0` as `t → +∞` for
     `b > 0`, `= 1` for `b = 0`), and finite-time Oseledets determinant/sum identity
     `Real.log (Y t * (Y t)ᵀ).det / (2 * t) = -3 * b` for `t ≠ 0` (`Eq. (9)`, `main.tex:180–183`).
   - Canonical 3D Kaplan–Yorke dimension `kaplanYorkeDim3` (`Eq. (10)`, `main.tex:189–193`,
     `232–233`), matching Kaplan & Yorke [5] and all rows of Figure 3, with exact evaluations for
     stable fixed points (`= 0`), limit cycles (`= 1`), dissipative strange attractors
     (`= 3 - 3 * b / |λ₃| ∈ [2, 3)`), and conservative `b = 0` trajectories (`= 3`), plus the
     zero-velocity Poincaré surface `thomasPoincareSurface b = {u | b * u 2 = Real.sin (u 0)}`
     (`Eq. (11)`, `main.tex:238–242`).
2. **Dissipationless conservative limit `b = 0` (`§4`, `main.tex:258–286`)**:
   - Exact equilibrium lattice: `thomasField 0 u = 0 ↔ ∃ n m k : ℤ, u = thomasLatticePoint n m k`
     (`main.tex:260`).
   - Jacobian at `b = 0` (`Eq. (12)`) and parity-signed permutation Jacobian
     `thomasSignedPermMatrix n m k` at `(nπ, mπ, kπ)` (`Eq. (13)`), characteristic polynomial
     `det(J - λ I) = -λ³ + (-1)^(n+m+k)` and `J.charpoly = X³ - C ((-1)^(n+m+k))`, and exact
     complex eigenvalue triples `{1, -1/2 ± i √3/2}` (even `n + m + k`) vs
     `{-1, +1/2 ± i √3/2}` (odd `n + m + k`) (`main.tex:262–278`).
   - Universal Lyapunov instability: for **every** `(n, m, k) ∈ ℤ³`, `thomasLatticePoint n m k` has
     at least one eigenvalue with strictly positive real part and satisfies
     `¬ ODE.IsLyapunovStable (thomasField 0) (thomasLatticePoint n m k)` (`main.tex:278`).
   - Divergence-free invariance of every constant measure density
     `Dynamics.IsInvariantMeasureDensity (thomasField 0) (fun _ ↦ ρ₀)` (`main.tex:280–282`) and
     exact spatial root-mean-square speed `(∫ t in 0..π, sin² t) / π = 1 / 2` yielding
     `√(1/2 + 1/2 + 1/2) = √(3 / 2)` (`main.tex:283–286`).

## Main declarations

- `Papers.arxiv_2408_09525.divergence_thomasField`
- `Papers.arxiv_2408_09525.IsThomasVariationalSol`,
  `Papers.arxiv_2408_09525.existsUnique_thomasVariationalSol`,
  `Papers.arxiv_2408_09525.det_thomasVariationalSol`,
  `Papers.arxiv_2408_09525.tendsto_det_thomasVariationalSol_atTop`,
  `Papers.arxiv_2408_09525.log_det_gram_thomasVariationalSol`
- `Papers.arxiv_2408_09525.kaplanYorkeDim3`, `Papers.arxiv_2408_09525.thomasPoincareSurface`
- `Papers.arxiv_2408_09525.thomasLatticePoint`,
  `Papers.arxiv_2408_09525.thomasSignedPermMatrix`,
  `Papers.arxiv_2408_09525.thomasField_zero_eq_zero_iff`,
  `Papers.arxiv_2408_09525.thomasJacobian_zero_latticePoint`,
  `Papers.arxiv_2408_09525.det_sub_smul_thomasJacobian_zero_latticePoint`,
  `Papers.arxiv_2408_09525.charpoly_thomasJacobian_zero_latticePoint`,
  `Papers.arxiv_2408_09525.aeval_charpoly_thomasJacobian_zero_latticePoint_iff`,
  `Papers.arxiv_2408_09525.not_isLyapunovStable_thomasField_zero_latticePoint`
- `Papers.arxiv_2408_09525.isInvariantMeasureDensity_const_thomasField_zero`,
  `Papers.arxiv_2408_09525.mean_sin_sq_zero_pi`,
  `Papers.arxiv_2408_09525.rms_speed_thomasField_zero`

## Source correspondence

- `main.tex` (`arXiv:2408.09525v1`):
  - `§3` (`main.tex:148–193, 232–242`): `divergence_thomasField`, `IsThomasVariationalSol`,
    `existsUnique_thomasVariationalSol`, `det_thomasVariationalSol`,
    `tendsto_det_thomasVariationalSol_atTop`, `log_det_gram_thomasVariationalSol`,
    `kaplanYorkeDim3`, `thomasPoincareSurface`.
  - `§4` (`main.tex:258–286`): `thomasField_zero_eq_zero_iff`, `thomasJacobian_zero`,
    `thomasJacobian_zero_latticePoint`, `det_sub_smul_thomasJacobian_zero_latticePoint`,
    `aeval_charpoly_thomasJacobian_zero_latticePoint_iff`,
    `not_isLyapunovStable_thomasField_zero_latticePoint`,
    `isInvariantMeasureDensity_const_thomasField_zero`, `mean_sin_sq_zero_pi`,
    `rms_speed_thomasField_zero`.

## Formalization Notes

- In `Eq. (10)` (`main.tex:189–192`), `D_{KY} = k + (\sum_i \lambda_i) / |\lambda_{i+1}|` has a free
  denominator index `i + 1` (intended `k + 1`) and states in prose that `k` is the largest index
  with `\lambda_k > 0`, whereas Kaplan & Yorke [5] and Figure 3 (`main.tex:198`, e.g. `b = 0` where
  `\lambda_2 < 0` yet `\lambda_1 + \lambda_2 > 0` and `D_{KY} = 3`) use the largest index `j` with
  nonnegative partial sum `\sum_{i \le j} \lambda_i \ge 0`. Both agree whenever
  `\lambda_1 \ge \lambda_2 > 0 > \lambda_3` and `\lambda_1 + \lambda_2 + \lambda_3 < 0`
  (`kaplanYorkeDim3_dissipative_two_pos`), while their divergence when
  `\lambda_2 \le 0 < \lambda_1 + \lambda_2` is recorded in `kaplanYorkeDim3_zero_sum_eq_three` and
  documented in `README.md#formalization-notes`.
-/

public section

open PaperLib
open Dynamics Filter Matrix Polynomial Set Topology
open scoped ContDiff

namespace Papers.arxiv_2408_09525

/-! ### 1. Exact Divergence, Variational Equation, and Liouville Contraction (`§3`) -/

/-- Exact phase-space divergence `∇ · F_b = -3 * b` everywhere on `ℝ³` (`main.tex:150, 280`). -/
@[simp]
theorem divergence_thomasField (b : ℝ) (u : Fin 3 → ℝ) :
    Dynamics.divergence (thomasField b) u = -3 * b := by
  have htr : Dynamics.divergence (thomasField b) u =
      (Dynamics.coordJacobianMatrix (thomasField b) u).trace := by
    rw [Dynamics.divergence_def, Matrix.trace]
    rfl
  rw [htr, coordJacobianMatrix_thomasField, trace_thomasJacobian]

theorem divergence_thomasField_neg_of_pos {b : ℝ} (hb : 0 < b) (u : Fin 3 → ℝ) :
    Dynamics.divergence (thomasField b) u < 0 := by
  rw [divergence_thomasField]; linarith

/-- `IsThomasVariationalSol b u Y` states that `Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ` solves the tangent
variational initial-value problem `Y(0) = 1` and `Y'(t) = thomasJacobian b (u t) * Y(t)` along a
curve `u : ℝ → Fin 3 → ℝ` (`Eqs. (6)–(8)`, `main.tex:169–178`). -/
def IsThomasVariationalSol (b : ℝ) (u : ℝ → Fin 3 → ℝ)
    (Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Y 0 = 1 ∧ ∀ t : ℝ, HasDerivAt Y (thomasJacobian b (u t) * Y t) t

theorem isThomasVariationalSol_def (b : ℝ) (u : ℝ → Fin 3 → ℝ)
    (Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    IsThomasVariationalSol b u Y =
      (Y 0 = 1 ∧ ∀ t : ℝ, HasDerivAt Y (thomasJacobian b (u t) * Y t) t) := by rfl

@[simp, grind =]
theorem isThomasVariationalSol_iff (b : ℝ) (u : ℝ → Fin 3 → ℝ)
    (Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    IsThomasVariationalSol b u Y ↔
      Y 0 = 1 ∧ ∀ t : ℝ, HasDerivAt Y (thomasJacobian b (u t) * Y t) t := by rfl

private noncomputable def clmToMat3 :
    ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ Matrix.of fun i j ↦ L (Pi.single j 1) i
      map_add' := fun L₁ L₂ ↦ by ext i j; simp
      map_smul' := fun c L ↦ by ext i j; simp }

private noncomputable def matToClm3 :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.toLin'.toContinuousLinearMap
      map_add' := fun M₁ M₂ ↦ by ext v i; simp
      map_smul' := fun c M ↦ by ext v i; simp }

private lemma clmToMat3_one : clmToMat3 1 = 1 := by
  ext i j
  change Pi.single (M := fun _ : Fin 3 ↦ ℝ) j (1 : ℝ) i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp

private lemma vec3_eq_sum_single (v : Fin 3 → ℝ) :
    v = ∑ k : Fin 3, v k • Pi.single (M := fun _ : Fin 3 ↦ ℝ) k (1 : ℝ) := by
  ext m
  fin_cases m <;> simp [Fin.sum_univ_three]

private lemma clmToMat3_mul (L₁ L₂ : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    clmToMat3 (L₁ * L₂) = clmToMat3 L₁ * clmToMat3 L₂ := by
  ext i j
  change L₁ (L₂ (Pi.single j 1)) i = ∑ k : Fin 3, L₁ (Pi.single k 1) i * L₂ (Pi.single j 1) k
  conv_lhs => rw [vec3_eq_sum_single (L₂ (Pi.single j 1))]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma clmToMat3_fderiv_thomasField (b : ℝ) (u : Fin 3 → ℝ) :
    clmToMat3 (fderiv ℝ (thomasField b) u) = thomasJacobian b u := by
  ext i j
  change fderiv ℝ (thomasField b) u (Pi.single j 1) i = thomasJacobian b u i j
  fin_cases i <;> fin_cases j <;> simp [fderiv_thomasField_apply, thomasJacobian_apply]

private lemma matToClm3_clmToMat3 (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    matToClm3 (clmToMat3 L) = L := by
  ext v i
  conv_rhs => rw [vec3_eq_sum_single v]
  rw [map_sum]
  simp [matToClm3, clmToMat3, Matrix.mulVec, dotProduct, mul_comm]

private lemma clmToMat3_matToClm3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    clmToMat3 (matToClm3 M) = M := by
  ext i j
  simp [clmToMat3, matToClm3]

private lemma matToClm3_mul (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    matToClm3 (M₁ * M₂) = matToClm3 M₁ * matToClm3 M₂ := by
  ext v i
  simp [matToClm3, Matrix.mulVec_mulVec]

private lemma continuous_thomasJacobian_comp (b : ℝ) {u : ℝ → Fin 3 → ℝ} (hu : Continuous u) :
    Continuous (fun s : ℝ ↦ thomasJacobian b (u s)) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, thomasJacobian_apply, Fin.isValue,
      Fin.reduceAdd, Fin.reduceEq, ↓reduceIte] <;>
    fun_prop

private lemma clm_comp_hasDerivAt {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    (g : E →L[ℝ] F) {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ g (f s)) (g f') t :=
  HasFDerivAtFilter.of_isLittleOTVS <|
    (g.isBigOTVS_comp.trans_isLittleOTVS hf.isLittleOTVS).congr_left fun p ↦ by
      simp

/-- **Global Existence and Uniqueness of the Variational Propagator (`Eqs. (7)–(8)`)**: along any
continuous trajectory `u : ℝ → Fin 3 → ℝ`, there exists a unique fundamental matrix solution `Y` of
`IsThomasVariationalSol b u Y`. -/
theorem existsUnique_thomasVariationalSol (b : ℝ) {u : ℝ → Fin 3 → ℝ} (hu : Continuous u) :
    ∃! Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ, IsThomasVariationalSol b u Y := by
  let p : ℝ → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) := fun t ↦ fderiv ℝ (thomasField b) (u t)
  have hp_cont : Continuous p :=
    ((contDiff_thomasField b (n := 2)).continuous_fderiv (by decide)).comp hu
  let Γ : ℝ → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) := TauCeti.dysonSeriesLeft p
  let Y₀ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ clmToMat3 (Γ t)
  have hY₀ : IsThomasVariationalSol b u Y₀ := by
    refine ⟨?_, fun t ↦ ?_⟩
    · dsimp [Y₀, Γ]; rw [TauCeti.dysonSeriesLeft_zero, clmToMat3_one]
    · have hdY := clm_comp_hasDerivAt clmToMat3 (TauCeti.hasDerivAt_dysonSeriesLeft hp_cont t)
      have heq : clmToMat3 (p t * Γ t) = thomasJacobian b (u t) * Y₀ t := by
        dsimp [Y₀, Γ, p]
        rw [clmToMat3_mul, clmToMat3_fderiv_thomasField]
      exact heq ▸ hdY
  refine ⟨Y₀, hY₀, fun Y ⟨hY_init, hY_deriv⟩ ↦ ?_⟩
  ext t i j
  have hp_eq : ∀ s, matToClm3 (thomasJacobian b (u s)) = p s := fun s ↦ by
    rw [← clmToMat3_fderiv_thomasField, matToClm3_clmToMat3]
  have hf : ∀ s, HasDerivAt (fun r ↦ matToClm3 (Y r)) (p s * matToClm3 (Y s)) s := fun s ↦ by
    have hd := clm_comp_hasDerivAt matToClm3 (hY_deriv s)
    have heq : matToClm3 (thomasJacobian b (u s) * Y s) = p s * matToClm3 (Y s) := by
      rw [matToClm3_mul, hp_eq]
    exact heq ▸ hd
  have heq_clm := TauCeti.eq_dysonSeriesLeft_mul hp_cont hf t
  have hm0 : matToClm3 (Y 0) = 1 := by
    rw [hY_init, ← clmToMat3_one, matToClm3_clmToMat3]
  rw [hm0, mul_one] at heq_clm
  have hmat := congrArg clmToMat3 heq_clm
  rw [clmToMat3_matToClm3] at hmat
  exact congrFun (congrFun hmat i) j

/-- **Liouville Phase-Space Volume Decay (`main.tex:150–152`)**: for any variational solution `Y`
along a continuous curve `u`, `(Y t).det = Real.exp (-3 * b * t)` for all `t : ℝ`. -/
theorem det_thomasVariationalSol (b : ℝ) {u : ℝ → Fin 3 → ℝ} (hu : Continuous u)
    {Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hY : IsThomasVariationalSol b u Y) (t : ℝ) :
    (Y t).det = Real.exp (-3 * b * t) := by
  have hJ_cont : Continuous (fun s ↦ thomasJacobian b (u s)) :=
    continuous_thomasJacobian_comp b hu
  have hdet := Matrix.det_eq_exp_integral_trace_mul (J := Set.univ) Set.ordConnected_univ
    hJ_cont.continuousOn
    (fun s _ ↦ hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
      (hasDerivAt_iff_hasFDerivAt.mp (hY.2 s)).hasFDerivWithinAt)
    (mem_univ (0 : ℝ)) (mem_univ t)
  rw [hY.1, Matrix.det_one, mul_one] at hdet
  rw [hdet]
  congr 1
  simp only [trace_thomasJacobian, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- For `b > 0`, the tangent volume factor `(Y t).det` decays exponentially to `0` as `t → +∞`
(`main.tex:152`), whereas for `b = 0` it is identically `1` (`main.tex:280–282`). -/
theorem tendsto_det_thomasVariationalSol_atTop {b : ℝ} (hb : 0 < b) {u : ℝ → Fin 3 → ℝ}
    (hu : Continuous u) {Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hY : IsThomasVariationalSol b u Y) :
    Tendsto (fun t : ℝ ↦ (Y t).det) atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ (Y t).det) = fun t ↦ Real.exp ((-3 * b) * t) :=
    funext fun t ↦ by rw [det_thomasVariationalSol b hu hY t, mul_assoc]
  rw [heq]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by linarith : -3 * b < 0))

theorem det_thomasVariationalSol_zero {u : ℝ → Fin 3 → ℝ} (hu : Continuous u)
    {Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hY : IsThomasVariationalSol 0 u Y) (t : ℝ) :
    (Y t).det = 1 := by
  simp [det_thomasVariationalSol 0 hu hY t]

/-- **Oseledets / Cauchy–Green Determinant Sum Identity (`Eq. (9)`, `main.tex:180–183`)**:
`(Y t * (Y t)ᵀ).det = Real.exp (-6 * b * t)`, so for all `t ≠ 0`,
`Real.log (Y t * (Y t)ᵀ).det / (2 * t) = -3 * b` (the sum of the Lyapunov exponents equals
`-3 b`). -/
theorem log_det_gram_thomasVariationalSol (b : ℝ) {u : ℝ → Fin 3 → ℝ} (hu : Continuous u)
    {Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hY : IsThomasVariationalSol b u Y) :
    (∀ t : ℝ, (Y t * (Y t).transpose).det = Real.exp (-6 * b * t)) ∧
      (∀ t : ℝ, t ≠ 0 → Real.log (Y t * (Y t).transpose).det / (2 * t) = -3 * b) := by
  have hgram : ∀ t : ℝ, (Y t * (Y t).transpose).det = Real.exp (-6 * b * t) := fun t ↦ by
    rw [Matrix.det_mul, Matrix.det_transpose, det_thomasVariationalSol b hu hY t, ← Real.exp_add]
    congr 1; ring
  refine ⟨hgram, fun t ht ↦ ?_⟩
  rw [hgram t, Real.log_exp]
  field_simp [ht]
  ring

/-! ### 2. Kaplan–Yorke Dimension (`Eq. (10)`) and Zero-Velocity Poincaré Section (`Eq. (11)`) -/

/-- Canonical 3D Kaplan–Yorke (Lyapunov) dimension `D_KY` (`Kaplan & Yorke [5]`, `Eq. (10)`,
`main.tex:189–193`, Figure 3) for ordered exponents `lam₁ ≥ lam₂ ≥ lam₃`. -/
noncomputable def kaplanYorkeDim3 (lam₁ lam₂ lam₃ : ℝ) : ℝ :=
  if lam₁ < 0 then 0
  else if lam₁ + lam₂ < 0 then 1 + lam₁ / |lam₂|
  else if lam₁ + lam₂ + lam₃ < 0 then 2 + (lam₁ + lam₂) / |lam₃|
  else 3

theorem kaplanYorkeDim3_def (lam₁ lam₂ lam₃ : ℝ) :
    kaplanYorkeDim3 lam₁ lam₂ lam₃ =
      (if lam₁ < 0 then 0
      else if lam₁ + lam₂ < 0 then 1 + lam₁ / |lam₂|
      else if lam₁ + lam₂ + lam₃ < 0 then 2 + (lam₁ + lam₂) / |lam₃|
      else 3) := by rfl

/-- Stable equilibrium regime (`lam₁ < 0`): `kaplanYorkeDim3 = 0`. -/
theorem kaplanYorkeDim3_of_neg {lam₁ lam₂ lam₃ : ℝ} (h1 : lam₁ < 0) :
    kaplanYorkeDim3 lam₁ lam₂ lam₃ = 0 := by
  rw [kaplanYorkeDim3_def]
  split_ifs
  rfl

/-- Stable periodic-orbit / limit-cycle regime (`lam₁ = 0 > lam₂ ≥ lam₃`, `main.tex:232`):
`kaplanYorkeDim3 0 lam₂ lam₃ = 1`. -/
theorem kaplanYorkeDim3_limitCycle {lam₂ lam₃ : ℝ} (h2 : lam₂ < 0) :
    kaplanYorkeDim3 0 lam₂ lam₃ = 1 := by
  rw [kaplanYorkeDim3_def]
  split_ifs with h0 h02
  · linarith
  · simp
  · linarith
  · linarith

/-- Dissipative chaotic / hyperchaotic regime (`lam₁ + lam₂ ≥ 0`, `lam₁ + lam₂ + lam₃ = -3 * b` with
`b > 0` and `lam₃ < 0`): `kaplanYorkeDim3 = 2 + (lam₁ + lam₂) / |lam₃| = 3 - 3 * b / |lam₃|` in
`[2, 3)` (agreeing verbatim with `k = 2` in `Eq. (10)` whenever `lam₁ ≥ lam₂ > 0`). -/
theorem kaplanYorkeDim3_dissipative_two_pos {b lam₁ lam₂ lam₃ : ℝ}
    (hb : 0 < b) (h12_ge : lam₂ ≤ lam₁) (hsum12 : 0 ≤ lam₁ + lam₂)
    (hsum3 : lam₁ + lam₂ + lam₃ = -3 * b) :
    lam₃ < 0 ∧
      kaplanYorkeDim3 lam₁ lam₂ lam₃ = 2 + (lam₁ + lam₂) / |lam₃| ∧
      kaplanYorkeDim3 lam₁ lam₂ lam₃ = 3 - 3 * b / |lam₃| ∧
      2 ≤ kaplanYorkeDim3 lam₁ lam₂ lam₃ ∧
      kaplanYorkeDim3 lam₁ lam₂ lam₃ < 3 := by
  have h1_nn : 0 ≤ lam₁ := by linarith
  have h3_neg : lam₃ < 0 := by linarith
  have hval : kaplanYorkeDim3 lam₁ lam₂ lam₃ = 2 + (lam₁ + lam₂) / |lam₃| := by
    rw [kaplanYorkeDim3_def]
    split_ifs with c1 c2 c3
    · linarith
    · linarith
    · rfl
    · linarith
  have habs3 : |lam₃| = -lam₃ := abs_of_neg h3_neg
  have hpos3 : 0 < |lam₃| := abs_pos.mpr h3_neg.ne
  have hval2 : 2 + (lam₁ + lam₂) / |lam₃| = 3 - 3 * b / |lam₃| := by
    have h12_eq : lam₁ + lam₂ = |lam₃| - 3 * b := by rw [habs3]; linarith
    rw [h12_eq, sub_div, div_self hpos3.ne']
    ring
  refine ⟨h3_neg, hval, hval.trans hval2, ?_, ?_⟩
  · rw [hval]; linarith [div_nonneg hsum12 hpos3.le]
  · rw [hval, hval2]; linarith [div_pos (by positivity : 0 < 3 * b) hpos3]

/-- Conservative zero-divergence regime (`lam₁ ≥ 0`, `lam₁ + lam₂ ≥ 0`, `lam₁ + lam₂ + lam₃ = 0`,
matching `b = 0` in Row 1 of Figure 3 and `main.tex:233`): `kaplanYorkeDim3 = 3`, whereas when
`lam₂ < 0` and `lam₁ > 2 * |lam₂|` (as in Row 1 of Figure 3: `0.0049172, -0.0011661, -0.0037511`),
the literal `k = 1` ratio `1 + lam₁ / |lam₂|` exceeds `3`. -/
theorem kaplanYorkeDim3_zero_sum_eq_three {lam₁ lam₂ lam₃ : ℝ}
    (h1 : 0 ≤ lam₁) (h12 : 0 ≤ lam₁ + lam₂) (hsum : lam₁ + lam₂ + lam₃ = 0) :
    kaplanYorkeDim3 lam₁ lam₂ lam₃ = 3 ∧
      (lam₂ < 0 → 2 * |lam₂| < lam₁ → 3 < 1 + lam₁ / |lam₂|) := by
  have hval : kaplanYorkeDim3 lam₁ lam₂ lam₃ = 3 := by
    rw [kaplanYorkeDim3_def]
    split_ifs with c1 c2 c3
    · linarith
    · linarith
    · linarith
    · rfl
  refine ⟨hval, fun h2 hgt ↦ ?_⟩
  have hpos2 : 0 < |lam₂| := abs_pos.mpr h2.ne
  have hdiv : 2 < lam₁ / |lam₂| := (lt_div_iff₀ hpos2).mpr hgt
  linarith

/-- Zero-velocity Poincaré section `S_b = {u ∈ ℝ³ | b * z = sin x} = {u ∈ ℝ³ | (F_b u)_2 = 0}`
(`Eq. (11)`, `main.tex:238–242`), invariant under odd reflection `u ↦ -u`. -/
def thomasPoincareSurface (b : ℝ) : Set (Fin 3 → ℝ) :=
  {u : Fin 3 → ℝ | b * u 2 = Real.sin (u 0)}

theorem thomasPoincareSurface_def (b : ℝ) :
    thomasPoincareSurface b = {u : Fin 3 → ℝ | b * u 2 = Real.sin (u 0)} := by rfl

@[simp, grind =]
theorem mem_thomasPoincareSurface_iff (b : ℝ) (u : Fin 3 → ℝ) :
    u ∈ thomasPoincareSurface b ↔ b * u 2 = Real.sin (u 0) := by rfl

theorem mem_thomasPoincareSurface_iff_z_vel_zero (b : ℝ) (u : Fin 3 → ℝ) :
    u ∈ thomasPoincareSurface b ↔ thomasField b u 2 = 0 := by
  rw [mem_thomasPoincareSurface_iff, thomasField_apply_two]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem neg_mem_thomasPoincareSurface_iff (b : ℝ) (u : Fin 3 → ℝ) :
    -u ∈ thomasPoincareSurface b ↔ u ∈ thomasPoincareSurface b := by
  simp only [mem_thomasPoincareSurface_iff, Pi.neg_apply, Real.sin_neg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 3. The Conservative Limit `b = 0` (`§4`, `main.tex:258–286`) -/

/-- Integer-multiple-of-`π` lattice point `(n π, m π, k π) ∈ ℝ³` (`main.tex:260`). -/
noncomputable def thomasLatticePoint (n m k : ℤ) : Fin 3 → ℝ :=
  ![(n : ℝ) * Real.pi, (m : ℝ) * Real.pi, (k : ℝ) * Real.pi]

theorem thomasLatticePoint_def (n m k : ℤ) :
    thomasLatticePoint n m k = ![(n : ℝ) * Real.pi, (m : ℝ) * Real.pi, (k : ℝ) * Real.pi] := by rfl

@[simp]
theorem thomasLatticePoint_zero (n m k : ℤ) :
    thomasLatticePoint n m k 0 = (n : ℝ) * Real.pi := by rfl

@[simp]
theorem thomasLatticePoint_one (n m k : ℤ) :
    thomasLatticePoint n m k 1 = (m : ℝ) * Real.pi := by rfl

@[simp]
theorem thomasLatticePoint_two (n m k : ℤ) :
    thomasLatticePoint n m k 2 = (k : ℝ) * Real.pi := by rfl

/-- **Exact Equilibrium Lattice at `b = 0` (`main.tex:260`)**: `thomasField 0 u = 0` iff
`u = thomasLatticePoint n m k` for some `(n, m, k) ∈ ℤ³`. -/
theorem thomasField_zero_eq_zero_iff (u : Fin 3 → ℝ) :
    thomasField 0 u = 0 ↔ ∃ n m k : ℤ, u = thomasLatticePoint n m k := by
  constructor
  · intro hu
    have h0 : Real.sin (u 1) = 0 := by simpa using congrFun hu 0
    have h1 : Real.sin (u 2) = 0 := by simpa using congrFun hu 1
    have h2 : Real.sin (u 0) = 0 := by simpa using congrFun hu 2
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h2
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h1
    refine ⟨n, m, k, ?_⟩
    ext i; fin_cases i <;> simp [hn, hm, hk]
  · rintro ⟨n, m, k, rfl⟩
    ext i
    fin_cases i <;> simp [Real.sin_int_mul_pi]

/-- Jacobian matrix at `b = 0` (`Eq. (12)`, `main.tex:262–268`), constructed via `Matrix.of` for
module-system compatibility. -/
theorem thomasJacobian_zero (u : Fin 3 → ℝ) :
    thomasJacobian 0 u =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 1 then Real.cos (u 1)
        else if i = 1 ∧ j = 2 then Real.cos (u 2)
        else if i = 2 ∧ j = 0 then Real.cos (u 0)
        else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Parity-signed cyclic permutation matrix at `(nπ, mπ, kπ)` (`Eq. (13)`, `main.tex:270–277`). -/
noncomputable def thomasSignedPermMatrix (n m k : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 1 then (-1 : ℝ) ^ m
    else if i = 1 ∧ j = 2 then (-1 : ℝ) ^ k
    else if i = 2 ∧ j = 0 then (-1 : ℝ) ^ n
    else 0

theorem thomasSignedPermMatrix_def (n m k : ℤ) :
    thomasSignedPermMatrix n m k =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 1 then (-1 : ℝ) ^ m
        else if i = 1 ∧ j = 2 then (-1 : ℝ) ^ k
        else if i = 2 ∧ j = 0 then (-1 : ℝ) ^ n
        else 0 := by rfl

@[simp]
theorem thomasSignedPermMatrix_apply (n m k : ℤ) (i j : Fin 3) :
    thomasSignedPermMatrix n m k i j =
      (if i = 0 ∧ j = 1 then (-1 : ℝ) ^ m
      else if i = 1 ∧ j = 2 then (-1 : ℝ) ^ k
      else if i = 2 ∧ j = 0 then (-1 : ℝ) ^ n
      else 0) := by rfl

/-- Signed cyclic-permutation Jacobian at `thomasLatticePoint n m k` (`Eq. (13)`,
`main.tex:270–277`). -/
theorem thomasJacobian_zero_latticePoint (n m k : ℤ) :
    thomasJacobian 0 (thomasLatticePoint n m k) = thomasSignedPermMatrix n m k := by
  rw [thomasJacobian_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_int_mul_pi]

/-- Characteristic determinant `det (J - λ I) = -λ³ + (-1)^(n + m + k)` (`main.tex:278`). -/
theorem det_sub_smul_thomasJacobian_zero_latticePoint (n m k : ℤ) (lam : ℝ) :
    (thomasJacobian 0 (thomasLatticePoint n m k) - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
      -(lam ^ 3) + (-1 : ℝ) ^ (n + m + k) := by
  rw [thomasJacobian_zero_latticePoint, Matrix.det_fin_three]
  have hzpow : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ n) = (-1 : ℝ) ^ (n + m + k) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    congr 1; ring
  have h00 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 := by rfl
  have h11 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 1 := by rfl
  have h22 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by rfl
  have h01 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0 := by rfl
  have h02 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 0 := by rfl
  have h10 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 := by rfl
  have h12 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 := by rfl
  have h20 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := by rfl
  have h21 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := by rfl
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, thomasSignedPermMatrix_apply,
    h00, h11, h22, h01, h02, h10, h12, h20, h21, and_self, Fin.reduceEq, and_false, false_and,
    ↓reduceIte]
  linear_combination hzpow

/-- Characteristic polynomial `(thomasJacobian 0 (thomasLatticePoint n m k)).charpoly =
X ^ 3 - C ((-1 : ℝ) ^ (n + m + k))` (`main.tex:278`). -/
theorem charpoly_thomasJacobian_zero_latticePoint (n m k : ℤ) :
    (thomasJacobian 0 (thomasLatticePoint n m k)).charpoly =
      X ^ 3 - C ((-1 : ℝ) ^ (n + m + k)) := by
  rw [Matrix.charpoly, Matrix.charmatrix, thomasJacobian_zero_latticePoint, Matrix.det_fin_three]
  have hzpow : C ((-1 : ℝ) ^ m) * (C ((-1 : ℝ) ^ k) * C ((-1 : ℝ) ^ n)) =
      C ((-1 : ℝ) ^ (n + m + k)) := by
    rw [← map_mul, ← map_mul, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    congr 2; ring
  have hd00 : (Matrix.scalar (Fin 3) (X : ℝ[X])) 0 0 = X := by rfl
  have hd11 : (Matrix.scalar (Fin 3) (X : ℝ[X])) 1 1 = X := by rfl
  have hd22 : (Matrix.scalar (Fin 3) (X : ℝ[X])) 2 2 = X := by rfl
  have hd01 : (Matrix.scalar (Fin 3) (X : ℝ[X])) 0 1 = 0 := by rfl
  have hd02 : (Matrix.scalar (Fin 3) (X : ℝ[X])) 0 2 = 0 := by rfl
  have hd10 : (Matrix.scalar (Fin 3) (X : ℝ[X])) 1 0 = 0 := by rfl
  have hd12 : (Matrix.scalar (Fin 3) (X : ℝ[X])) 1 2 = 0 := by rfl
  have hd20 : (Matrix.scalar (Fin 3) (X : ℝ[X])) 2 0 = 0 := by rfl
  have hd21 : (Matrix.scalar (Fin 3) (X : ℝ[X])) 2 1 = 0 := by rfl
  simp only [Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    thomasSignedPermMatrix_apply, hd00, hd11, hd22, hd01, hd02, hd10, hd12, hd20, hd21,
    and_self, Fin.reduceEq, and_false, false_and, ↓reduceIte, map_zero]
  linear_combination -hzpow

/-- Parity dichotomy `(-1 : ℝ) ^ s = 1` (for `Even s`) vs `(-1 : ℝ) ^ s = -1` (for `Odd s`), and
exact complex roots of `charpoly` at `thomasLatticePoint n m k`:
- when `Even (n + m + k)` (`(-1)^(n+m+k) = 1`), the eigenvalues are `1` and `-1/2 ± i √3/2`;
- when `Odd (n + m + k)` (`(-1)^(n+m+k) = -1`), the eigenvalues are `-1` and `+1/2 ± i √3/2`
(`main.tex:278`). -/
theorem aeval_charpoly_thomasJacobian_zero_latticePoint_iff (n m k : ℤ) (z : ℂ) :
    (Even (n + m + k) →
      (Polynomial.aeval z (thomasJacobian 0 (thomasLatticePoint n m k)).charpoly = 0 ↔
        z = 1 ∨ z = ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∨ z = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩)) ∧
    (Odd (n + m + k) →
      (Polynomial.aeval z (thomasJacobian 0 (thomasLatticePoint n m k)).charpoly = 0 ↔
        z = -1 ∨ z = ⟨1 / 2, Real.sqrt 3 / 2⟩ ∨ z = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩)) := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcs3 : ((Real.sqrt 3 : ℂ) / 2) ^ 2 = (3 : ℂ) / 4 := by
    have h1 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by exact_mod_cast hs3
    calc ((Real.sqrt 3 : ℂ) / 2) ^ 2 = ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) / 4 := by ring
      _ = 3 / 4 := by rw [h1]
  rw [charpoly_thomasJacobian_zero_latticePoint]
  constructor
  · intro heven
    have hz1 : (-1 : ℝ) ^ (n + m + k) = 1 := Even.neg_one_zpow heven
    rw [hz1, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    simp only [one_smul]
    let r₁ : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
    let r₂ : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩
    have hr1 : r₁ = -(1 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I := by
      apply Complex.ext <;> simp [r₁]; ring
    have hr2 : r₂ = -(1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I := by
      apply Complex.ext <;> simp [r₂]; ring
    have hfac : z ^ 3 - 1 = (z - 1) * (z - r₁) * (z - r₂) := by
      rw [hr1, hr2]
      calc z ^ 3 - 1
          = (z - 1) * ((z + 1 / 2) ^ 2 + (3 : ℂ) / 4) := by ring
        _ = (z - 1) * ((z + 1 / 2) ^ 2 - (((Real.sqrt 3 : ℂ) / 2) * Complex.I) ^ 2) := by
            rw [mul_pow, Complex.I_sq, hcs3]; ring
        _ = (z - 1) * (z - (-(1 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I)) *
              (z - (-(1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I)) := by ring
    rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]
  · intro hodd
    have hz1 : (-1 : ℝ) ^ (n + m + k) = -1 := Odd.neg_one_zpow hodd
    rw [hz1, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    have hsub : z ^ 3 - (-1 : ℝ) • (1 : ℂ) = z ^ 3 + 1 := by simp
    rw [hsub]
    let s₁ : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
    let s₂ : ℂ := ⟨1 / 2, -(Real.sqrt 3 / 2)⟩
    have hs1 : s₁ = (1 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I := by
      apply Complex.ext <;> simp [s₁]
    have hs2 : s₂ = (1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I := by
      apply Complex.ext <;> simp [s₂]
    have hfac : z ^ 3 + 1 = (z - (-1)) * (z - s₁) * (z - s₂) := by
      rw [hs1, hs2]
      calc z ^ 3 + 1
          = (z + 1) * ((z - 1 / 2) ^ 2 + (3 : ℂ) / 4) := by ring
        _ = (z + 1) * ((z - 1 / 2) ^ 2 - (((Real.sqrt 3 : ℂ) / 2) * Complex.I) ^ 2) := by
            rw [mul_pow, Complex.I_sq, hcs3]; ring
        _ = (z - (-1)) * (z - ((1 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I)) *
              (z - ((1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I)) := by ring
    rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-- **Universal Lyapunov Instability of Every Equilibrium at `b = 0` (`main.tex:278`)**:
for every `(n, m, k) ∈ ℤ³`, `thomasJacobian 0 (thomasLatticePoint n m k)` possesses an eigenvalue
with strictly positive real part (`1` when `Even (n + m + k)`, `1/2 + i √3/2` when
`Odd (n + m + k)`), and `thomasLatticePoint n m k` is Lyapunov unstable for `thomasField 0`. -/
theorem not_isLyapunovStable_thomasField_zero_latticePoint (n m k : ℤ) :
    (∃ z : ℂ,
      Polynomial.aeval z (thomasJacobian 0 (thomasLatticePoint n m k)).charpoly = 0 ∧
        0 < z.re) ∧
      ¬ ODE.IsLyapunovStable (thomasField 0) (thomasLatticePoint n m k) := by
  have hsol : thomasField 0 (thomasLatticePoint n m k) = 0 :=
    (thomasField_zero_eq_zero_iff _).mpr ⟨n, m, k, rfl⟩
  have hex : ∃ z : ℂ,
      Polynomial.aeval z (thomasJacobian 0 (thomasLatticePoint n m k)).charpoly = 0 ∧
        0 < z.re := by
    rcases Int.even_or_odd (n + m + k) with heven | hodd
    · refine ⟨1, ?_, by simp⟩
      rw [(aeval_charpoly_thomasJacobian_zero_latticePoint_iff n m k 1).1 heven]
      exact Or.inl rfl
    · refine ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, ?_, by norm_num⟩
      rw [(aeval_charpoly_thomasJacobian_zero_latticePoint_iff n m k _).2 hodd]
      exact Or.inr (Or.inl rfl)
  exact ⟨hex,
    ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos hsol
      (contDiff_thomasField 0 (n := 1)).contDiffAt (hasFDerivAt_thomasField 0 _) hex⟩

/-- **Constant Liouville Invariant Measure Density at `b = 0` (`main.tex:280–282`)**:
since `∇ · F_0 = 0`, every constant density `fun _ ↦ ρ₀` satisfies
`Dynamics.IsInvariantMeasureDensity (thomasField 0) (fun _ ↦ ρ₀)`. -/
theorem isInvariantMeasureDensity_const_thomasField_zero (ρ₀ : ℝ) :
    Dynamics.IsInvariantMeasureDensity (thomasField 0) (fun _ : Fin 3 → ℝ ↦ ρ₀) := by
  rw [Dynamics.isInvariantMeasureDensity_iff_grad_dot_add_mul_divergence
    (differentiable_const ρ₀) ((contDiff_thomasField 0 (n := 1)).differentiable one_ne_zero)]
  intro u
  simp [Dynamics.grad_const, divergence_thomasField]

/-- Exact mean-square sine identity `(∫ t in 0..π, sin² t) / π = 1 / 2` (`main.tex:286`). -/
theorem mean_sin_sq_zero_pi :
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ 2) / Real.pi = 1 / 2 := by
  rw [integral_sin_sq, Real.sin_zero, Real.sin_pi]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Spatial Root-Mean-Square Particle Speed at `b = 0` (`main.tex:283–286`)**:
`‖F_0(x, y, z)‖₂² = sin² x + sin² y + sin² z`, and the root-mean-square speed over `[0, π]³` equals
`√(3 / 2)`. -/
theorem rms_speed_thomasField_zero :
    (∀ u : Fin 3 → ℝ,
      ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (thomasField 0 u)‖ ^ 2 =
        Real.sin (u 0) ^ 2 + Real.sin (u 1) ^ 2 + Real.sin (u 2) ^ 2) ∧
    Real.sqrt
        (((∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2) / Real.pi) +
          ((∫ y in (0 : ℝ)..Real.pi, Real.sin y ^ 2) / Real.pi) +
          ((∫ z in (0 : ℝ)..Real.pi, Real.sin z ^ 2) / Real.pi)) =
      Real.sqrt (3 / 2) := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv,
      Real.norm_eq_abs, sq_abs, thomasField_apply_zero, thomasField_apply_one,
      thomasField_apply_two, zero_mul, sub_zero]
    ring
  · rw [mean_sin_sq_zero_pi]
    norm_num

end Papers.arxiv_2408_09525
