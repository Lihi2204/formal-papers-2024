module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v3),
https://arxiv.org/abs/2403.11687v3. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2403_11687.CompositeChain
public import TauCeti.Probability.Independence.CondExp
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Moments.Variance

/-!
# Stochastic Fixed-Point Iteration and Linear System Solver Rates

Formalizes Assumption `ass:variance`, the decreasing-step stochastic fixed-point iteration
convergence rate (`lm:20240310`), and the stochastic linear system solver (`alg:lssolver`,
`lm:linsysrate`) for `arXiv:2403.11687v3` (Section 5 and Appendix D).

## Main declarations

- `Papers.arxiv_2403_11687.vecVar`, `Papers.arxiv_2403_11687.AssVariance`: vector/operator
  variance and stochastic unbiasedness / variance assumptions (Assumption `ass:variance`).
- `Papers.arxiv_2403_11687.stochFixedPointIterate`,
  `Papers.arxiv_2403_11687.stochFixedPoint_rate`: decreasing-step stochastic fixed-point
  convergence rate (Lemma `lm:20240310`).
- `Papers.arxiv_2403_11687.lsSolverIterate`, `Papers.arxiv_2403_11687.linearSystemSol`,
  `Papers.arxiv_2403_11687.linearSystem_rate`: stochastic linear system solver (`alg:lssolver`)
  and convergence rate (Lemma `lm:linsysrate`).

## Source correspondence

- `main.tex` (`arXiv:2403.11687v3`):
  - Assumption `ass:variance` (lines 496–510): `Papers.arxiv_2403_11687.AssVariance`.
  - Lemma `lm:20240310` (lines 1392–1410):
    `Papers.arxiv_2403_11687.stochFixedPointIterate` and
    `Papers.arxiv_2403_11687.stochFixedPoint_rate`.
  - Algorithm `alg:lssolver` & Lemma `lm:linsysrate` (lines 1414–1481):
    `Papers.arxiv_2403_11687.lsSolverIterate`, `Papers.arxiv_2403_11687.linearSystemSol`,
    and `Papers.arxiv_2403_11687.linearSystem_rate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped RealInnerProductSpace

/-! ### Vector Variance and Stochastic Assumptions (`ass:variance`) -/

/-- Normed-space variance $\mathrm{Var}[Z] := \mathbb{E}\lVert Z - \mathbb{E}[Z] \rVert^2$
(line 199). -/
noncomputable def vecVar {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) (Z : Ω → E) : ℝ :=
  ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ

lemma vecVar_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) (Z : Ω → E) :
    vecVar μ Z = ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ := rfl

lemma vecVar_nonneg {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) (Z : Ω → E) : 0 ≤ vecVar μ Z :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Stochastic estimator assumptions (`ass:variance`) for $\hat{T}_\xi(u, \lambda)$ and its
selected conservative derivative $\hat{T}'_\xi(u, \lambda) = [\partial_1 \hat{T}_\xi(u, \lambda),
\partial_2 \hat{T}_\xi(u, \lambda)]$. -/
structure AssVariance {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ξ : Ω → Ξ) where
  /-- Stochastic inner estimator $\hat{T}_x(u, \lambda)$. -/
  tHat : Ξ → EucSum d m → Euc d
  /-- Conservative derivative $\D{\hat{T}_x}$ of the path-differentiable map $\hat{T}_x$. -/
  DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d)
  /-- Selected conservative derivative $\hat{T}'_x(u, \lambda)$ of $\hat{T}_x$. -/
  tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d)
  isConservativeDeriv_tHat :
    ∀ x : Ξ, IsConservativeDeriv (snd2 d m ⁻¹' C.openLambda) (tHat x) (DT_hat x)
  tHatDeriv_mem :
    ∀ x : Ξ, ∀ z ∈ snd2 d m ⁻¹' C.openLambda, tHatDeriv x z ∈ DT_hat x z
  /-- Intercept variance constant $\sigma_1 \ge 0$ for $\hat{T}_\xi(u, \lambda)$. -/
  sigma1 : ℝ
  /-- Slope variance constant $\sigma_2 \ge 0$ multiplying $\lVert u - T(u, \lambda) \rVert^2$. -/
  sigma2 : ℝ
  /-- Variance bound $\sigma'_1 \ge 0$ for $\partial_1 \hat{T}_\xi(u, \lambda)$. -/
  sigmaDeriv1 : ℝ
  /-- Variance bound $\sigma'_2 \ge 0$ for $\partial_2 \hat{T}_\xi(u, \lambda)$. -/
  sigmaDeriv2 : ℝ
  sigma1_nonneg : 0 ≤ sigma1
  sigma2_nonneg : 0 ≤ sigma2
  sigmaDeriv1_nonneg : 0 ≤ sigmaDeriv1
  sigmaDeriv2_nonneg : 0 ≤ sigmaDeriv2
  measurable_ξ : Measurable ξ
  measurable_tHat : Measurable (fun p : Ξ × Euc d × Euc m ↦ tHat p.1 (pair2 p.2.1 p.2.2))
  measurable_tHatDeriv :
    Measurable (fun p : Ξ × Euc d × Euc m ↦ tHatDeriv p.1 (pair2 p.2.1 p.2.2))
  memLp_tHat : ∀ u : Euc d, ∀ l : Euc m, MemLp (fun ω ↦ tHat (ξ ω) (pair2 u l)) 2 μ
  memLp_tHatDeriv : ∀ u : Euc d, ∀ l : Euc m,
    MemLp (fun ω ↦ tHatDeriv (ξ ω) (pair2 u l)) 2 μ
  unbiased_tHat : ∀ u : Euc d, ∀ l ∈ C.openLambda,
    ∫ ω, tHat (ξ ω) (pair2 u l) ∂μ = C.tMap (pair2 u l)
  unbiased_tHatDeriv : ∀ u : Euc d, ∀ l ∈ C.openLambda,
    ∫ ω, tHatDeriv (ξ ω) (pair2 u l) ∂μ = C.tDerivSel (pair2 u l)
  var_tHat : ∀ u : Euc d, ∀ l ∈ C.Λ,
    vecVar μ (fun ω ↦ tHat (ξ ω) (pair2 u l)) ≤
      sigma1 + sigma2 * ‖u - C.tMap (pair2 u l)‖ ^ 2
  var_tHatDeriv₁ : ∀ u : Euc d, ∀ l ∈ C.Λ,
    vecVar μ (fun ω ↦ block₁ (tHatDeriv (ξ ω) (pair2 u l))) ≤ sigmaDeriv1
  var_tHatDeriv₂ : ∀ u : Euc d, ∀ l ∈ C.Λ,
    vecVar μ (fun ω ↦ block₂ (tHatDeriv (ξ ω) (pair2 u l))) ≤ sigmaDeriv2

/-! ### Stochastic Fixed-Point Iteration Rate (`lm:20240310`) -/

/-- Sample-path stochastic fixed-point iteration
$v_{i+1} = (1 - \eta_i) v_i + \eta_i \hat{\Psi}(v_i, x_i)$ starting from $v_0 = 0$. -/
def stochFixedPointIterate {E Ξ : Type*} [AddCommMonoid E] [Module ℝ E]
    (ψHat : E → Ξ → E) (η : ℕ → ℝ) (xSeq : ℕ → Ξ) : ℕ → E
  | 0 => 0
  | i + 1 => (1 - η i) • stochFixedPointIterate ψHat η xSeq i +
      η i • ψHat (stochFixedPointIterate ψHat η xSeq i) (xSeq i)

lemma stochFixedPointIterate_def {E Ξ : Type*} [AddCommMonoid E] [Module ℝ E]
    (ψHat : E → Ξ → E) (η : ℕ → ℝ) (xSeq : ℕ → Ξ) (i : ℕ) :
    stochFixedPointIterate ψHat η xSeq i =
      Nat.rec 0 (fun j v ↦ (1 - η j) • v + η j • ψHat v (xSeq j)) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [stochFixedPointIterate, ih]

@[simp] lemma stochFixedPointIterate_zero {E Ξ : Type*} [AddCommMonoid E] [Module ℝ E]
    (ψHat : E → Ξ → E) (η : ℕ → ℝ) (xSeq : ℕ → Ξ) :
    stochFixedPointIterate ψHat η xSeq 0 = 0 := rfl

@[simp] lemma stochFixedPointIterate_succ {E Ξ : Type*} [AddCommMonoid E] [Module ℝ E]
    (ψHat : E → Ξ → E) (η : ℕ → ℝ) (xSeq : ℕ → Ξ) (i : ℕ) :
    stochFixedPointIterate ψHat η xSeq (i + 1) =
      (1 - η i) • stochFixedPointIterate ψHat η xSeq i +
        η i • ψHat (stochFixedPointIterate ψHat η xSeq i) (xSeq i) := rfl

private lemma stochFixedPoint_step_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q σ₂ η : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hσ₂ : 0 ≤ σ₂) (hη0 : 0 < η)
    (hη_le : η * (1 + σ₂) ≤ 1) (a b : E) (hab : ‖a‖ ≤ q * ‖b‖) :
    ‖(1 - η) • b + η • a‖ ^ 2 + η ^ 2 * σ₂ * ‖a - b‖ ^ 2 ≤
      (1 - η * (1 - q ^ 2)) * ‖b‖ ^ 2 := by
  have h1 : ‖(1 - η) • b + η • a‖ ^ 2 =
      (1 - η) ^ 2 * ‖b‖ ^ 2 + 2 * η * (1 - η) * ⟪a, b⟫ + η ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm]
    ring
  have h2 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  set c : ℝ := 1 - η * (1 + σ₂)
  have hc0 : 0 ≤ c := sub_nonneg.mpr hη_le
  have hexpand : ‖(1 - η) • b + η • a‖ ^ 2 + η ^ 2 * σ₂ * ‖a - b‖ ^ 2 =
      ((1 - η) ^ 2 + η ^ 2 * σ₂) * ‖b‖ ^ 2 + η ^ 2 * (1 + σ₂) * ‖a‖ ^ 2 +
        2 * η * c * ⟪a, b⟫ := by
    rw [h1, h2]
    dsimp only [c]
    ring
  have hinner : ⟪a, b⟫ ≤ q * ‖b‖ ^ 2 := by
    calc ⟪a, b⟫
        ≤ |⟪a, b⟫| := le_abs_self _
      _ ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
      _ ≤ (q * ‖b‖) * ‖b‖ := mul_le_mul_of_nonneg_right hab (norm_nonneg b)
      _ = q * ‖b‖ ^ 2 := by ring
  have ha_sq : ‖a‖ ^ 2 ≤ q ^ 2 * ‖b‖ ^ 2 := by
    calc ‖a‖ ^ 2
        ≤ (q * ‖b‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg a) (mul_nonneg hq0 (norm_nonneg b))).mpr hab
      _ = q ^ 2 * ‖b‖ ^ 2 := by ring
  have hpoly : ((1 - η) ^ 2 + η ^ 2 * σ₂) + η ^ 2 * (1 + σ₂) * q ^ 2 + 2 * η * c * q =
      1 - 2 * η * (1 - q) + η ^ 2 * (1 + σ₂) * (1 - q) ^ 2 := by
    dsimp only [c]
    ring
  have hquad_le : 1 - 2 * η * (1 - q) + η ^ 2 * (1 + σ₂) * (1 - q) ^ 2 ≤
      1 - η * (1 - q ^ 2) := by
    have hmul : η ^ 2 * (1 + σ₂) * (1 - q) ^ 2 ≤ η * (1 - q) ^ 2 := by
      calc η ^ 2 * (1 + σ₂) * (1 - q) ^ 2
          = η * (η * (1 + σ₂)) * (1 - q) ^ 2 := by ring
        _ ≤ η * 1 * (1 - q) ^ 2 := by
            gcongr
        _ = η * (1 - q) ^ 2 := by ring
    have hid : 1 - 2 * η * (1 - q) + η * (1 - q) ^ 2 = 1 - η * (1 - q ^ 2) := by ring
    linarith
  rw [hexpand]
  calc ((1 - η) ^ 2 + η ^ 2 * σ₂) * ‖b‖ ^ 2 + η ^ 2 * (1 + σ₂) * ‖a‖ ^ 2 +
          2 * η * c * ⟪a, b⟫
      ≤ ((1 - η) ^ 2 + η ^ 2 * σ₂) * ‖b‖ ^ 2 + η ^ 2 * (1 + σ₂) * (q ^ 2 * ‖b‖ ^ 2) +
          2 * η * c * (q * ‖b‖ ^ 2) := by
          gcongr
    _ = (((1 - η) ^ 2 + η ^ 2 * σ₂) + η ^ 2 * (1 + σ₂) * q ^ 2 + 2 * η * c * q) *
          ‖b‖ ^ 2 := by ring
    _ = (1 - 2 * η * (1 - q) + η ^ 2 * (1 + σ₂) * (1 - q) ^ 2) * ‖b‖ ^ 2 := by rw [hpoly]
    _ ≤ (1 - η * (1 - q ^ 2)) * ‖b‖ ^ 2 := by gcongr

private lemma stochFixedPoint_seq_bound {β γ q σ₁ : ℝ}
    (_hq0 : 0 ≤ q) (_hq1 : q < 1) (hσ₁ : 0 ≤ σ₁)
    (hβ : (1 - q ^ 2)⁻¹ < β) (hγ_pos : 0 < γ) (hγ_gt : β * (1 - q ^ 2) ≤ γ)
    (e : ℕ → ℝ)
    (hstep : ∀ i : ℕ, e (i + 1) ≤ (1 - (β / (γ + i)) * (1 - q ^ 2)) * e i +
      (β / (γ + i)) ^ 2 * σ₁) (i : ℕ) :
    e i ≤ (γ + i)⁻¹ * max (γ * e 0) (β ^ 2 * σ₁ / (β * (1 - q ^ 2) - 1)) := by
  set M : ℝ := max (γ * e 0) (β ^ 2 * σ₁ / (β * (1 - q ^ 2) - 1))
  have h1q2_pos : 0 < 1 - q ^ 2 := by nlinarith
  have hβ_mul_pos : 0 < β * (1 - q ^ 2) - 1 := by
    have h1 : 1 < β * (1 - q ^ 2) := (inv_lt_iff_one_lt_mul₀ h1q2_pos).mp hβ
    linarith
  have hM_second : β ^ 2 * σ₁ ≤ (β * (1 - q ^ 2) - 1) * M := by
    have hle : β ^ 2 * σ₁ / (β * (1 - q ^ 2) - 1) ≤ M := le_max_right _ _
    exact ((div_le_iff₀ hβ_mul_pos).mp hle).trans_eq (mul_comm _ _)
  induction i with
  | zero =>
    have hle : γ * e 0 ≤ M := le_max_left _ _
    simpa only [CharP.cast_eq_zero, add_zero] using (le_inv_mul_iff₀ hγ_pos).mpr hle
  | succ i ih =>
    have hgi_pos : 0 < γ + (i : ℝ) := by positivity
    have hgi1_pos : 0 < γ + ((i + 1 : ℕ) : ℝ) := by positivity
    have hcoeff_nonneg : 0 ≤ 1 - (β / (γ + i)) * (1 - q ^ 2) := by
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hgi_pos]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have h1 : (1 - (β / (γ + i)) * (1 - q ^ 2)) * e i ≤
        (1 - (β / (γ + i)) * (1 - q ^ 2)) * ((γ + i)⁻¹ * M) :=
      mul_le_mul_of_nonneg_left ih hcoeff_nonneg
    have hnum_eq : (1 - (β / (γ + i)) * (1 - q ^ 2)) * ((γ + i)⁻¹ * M) +
        (β / (γ + i)) ^ 2 * σ₁ =
        ((γ + i - β * (1 - q ^ 2)) * M + β ^ 2 * σ₁) / (γ + i) ^ 2 := by
      field_simp [hgi_pos.ne']
    have hnum_le : (γ + i - β * (1 - q ^ 2)) * M + β ^ 2 * σ₁ ≤ (γ + i - 1) * M := by
      linarith
    have hquad : (γ + i - 1) * (γ + ((i + 1 : ℕ) : ℝ)) ≤ (γ + i) ^ 2 := by
      push_cast
      nlinarith
    have hM0 : 0 ≤ M :=
      (div_nonneg (mul_nonneg (sq_nonneg β) hσ₁) hβ_mul_pos.le).trans (le_max_right _ _)
    calc e (i + 1)
        ≤ (1 - (β / (γ + i)) * (1 - q ^ 2)) * e i + (β / (γ + i)) ^ 2 * σ₁ := hstep i
      _ ≤ (1 - (β / (γ + i)) * (1 - q ^ 2)) * ((γ + i)⁻¹ * M) + (β / (γ + i)) ^ 2 * σ₁ :=
          add_le_add h1 le_rfl
      _ = ((γ + i - β * (1 - q ^ 2)) * M + β ^ 2 * σ₁) / (γ + i) ^ 2 := hnum_eq
      _ ≤ ((γ + i - 1) * M) / (γ + i) ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      _ ≤ (γ + ((i + 1 : ℕ) : ℝ))⁻¹ * M := by
          rw [div_le_iff₀ (sq_pos_of_pos hgi_pos), inv_mul_eq_div, div_mul_eq_mul_div,
            le_div_iff₀ hgi1_pos]
          calc (γ + i - 1) * M * (γ + ((i + 1 : ℕ) : ℝ))
              = M * ((γ + i - 1) * (γ + ((i + 1 : ℕ) : ℝ))) := by ring
            _ ≤ M * (γ + i) ^ 2 := mul_le_mul_of_nonneg_left hquad hM0

private lemma stochFixedPoint_memLp {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ψ : E → E} {q : ℝ} (hq0 : 0 ≤ q)
    (hψ : ∀ u v : E, ‖ψ u - ψ v‖ ≤ q * ‖u - v‖)
    {vBar : E} (hvBar : ψ vBar = vBar)
    {ψHat : E → Ξ → E} (hψHat_meas : Measurable (Function.uncurry ψHat))
    {σ₁ σ₂ : ℝ} {ξ : Ω → Ξ} (hξ_meas : Measurable ξ)
    (hψHat_memLp : ∀ v : E, MemLp (fun ω ↦ ψHat v (ξ ω)) 2 μ)
    (hψHat_var : ∀ v : E, ∫ ω, ‖ψHat v (ξ ω) - ψ v‖ ^ 2 ∂μ ≤ σ₁ + σ₂ * ‖ψ v - v‖ ^ 2)
    {ξSeq : ℕ → Ω → Ξ} (hξSeq_meas : ∀ i : ℕ, Measurable (ξSeq i))
    (hξSeq_law : ∀ i : ℕ, μ.map (ξSeq i) = μ.map ξ)
    (η : ℕ → ℝ)
    (hv_meas : ∀ j : ℕ,
      Measurable (fun ω ↦ stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j))
    (hprod_law : ∀ j : ℕ,
      μ.map (fun ω ↦ (stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j, ξSeq j ω)) =
        (μ.map (fun ω ↦ stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j)).prod (μ.map ξ))
    (j : ℕ) :
    MemLp (fun ω ↦ stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j) 2 μ ∧
      MemLp (fun ω ↦
        ψHat (stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j) (ξSeq j ω)) 2 μ := by
  set v : ℕ → Ω → E := fun i ω ↦ stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) i
  have hψ_cont : Continuous ψ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨q, hq0⟩) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hψ x y).continuous
  have hslice_meas : ∀ w : E, Measurable (fun x : Ξ ↦ ψHat w x) :=
    fun w ↦ hψHat_meas.comp (measurable_const.prodMk measurable_id)
  induction j with
  | zero =>
    have hv0 : v 0 = fun _ ↦ (0 : E) := by ext ω; simp [v]
    have hv0_lp : MemLp (v 0) 2 μ := by rw [hv0]; exact memLp_const 0
    refine ⟨hv0_lp, ?_⟩
    have hcomp0 : (fun ω ↦ ψHat (v 0 ω) (ξSeq 0 ω)) = fun ω ↦ ψHat 0 (ξSeq 0 ω) := by
      ext ω; simp [v]
    rw [hcomp0]
    have h0 : MemLp (fun ω ↦ ψHat 0 (ξ ω)) 2 μ := hψHat_memLp 0
    have hid : Integrable (fun x : Ξ ↦ ‖ψHat 0 x‖ ^ 2) (μ.map ξ) := by
      rw [integrable_map_measure ((hslice_meas 0).norm.pow_const 2).aestronglyMeasurable
        hξ_meas.aemeasurable]
      exact (memLp_two_iff_integrable_sq_norm h0.aestronglyMeasurable).1 h0
    have hcomp_meas : Measurable (fun ω ↦ ψHat 0 (ξSeq 0 ω)) :=
      (hslice_meas 0).comp (hξSeq_meas 0)
    rw [memLp_two_iff_integrable_sq_norm hcomp_meas.aestronglyMeasurable]
    have hcomp_int : Integrable (fun x : Ξ ↦ ‖ψHat 0 x‖ ^ 2) (μ.map (ξSeq 0)) :=
      (hξSeq_law 0).symm ▸ hid
    have hcomp_eq : (fun ω ↦ ‖ψHat 0 (ξSeq 0 ω)‖ ^ 2) =
        (fun x : Ξ ↦ ‖ψHat 0 x‖ ^ 2) ∘ ξSeq 0 := rfl
    rw [hcomp_eq]
    exact (integrable_map_measure ((hslice_meas 0).norm.pow_const 2).aestronglyMeasurable
      (hξSeq_meas 0).aemeasurable).mp hcomp_int
  | succ j ih =>
    have hvj_succ : v (j + 1) = fun ω ↦ (1 - η j) • v j ω + η j • ψHat (v j ω) (ξSeq j ω) := by
      ext ω; simp [v]
    have hvj1_lp : MemLp (v (j + 1)) 2 μ := by
      rw [hvj_succ]
      exact (ih.1.const_smul _).add (ih.2.const_smul _)
    refine ⟨hvj1_lp, ?_⟩
    have hψvj : MemLp (fun ω ↦ ψ (v (j + 1) ω)) 2 μ := by
      have hsub_lp : MemLp (fun ω ↦ ψ (v (j + 1) ω) - vBar) 2 μ := by
        refine ((hvj1_lp.sub (memLp_const vBar)).norm.const_mul q).mono'
          ((hψ_cont.measurable.comp (hv_meas (j + 1))).sub measurable_const).aestronglyMeasurable
          (ae_of_all μ fun ω ↦ ?_)
        change ‖ψ (v (j + 1) ω) - vBar‖ ≤ q * ‖v (j + 1) ω - vBar‖
        have h1 := hψ (v (j + 1) ω) vBar
        rwa [hvBar] at h1
      exact (hsub_lp.add (memLp_const vBar)).ae_eq (ae_of_all μ fun ω ↦ sub_add_cancel _ _)
    have hdiff_meas : Measurable (fun p : E × Ξ ↦ ‖ψHat p.1 p.2 - ψ p.1‖ ^ 2) :=
      (continuous_sub.measurable.comp
        (hψHat_meas.prodMk (hψ_cont.measurable.comp measurable_fst))).norm.pow_const 2
    have hdiff_lp :
        MemLp (fun ω ↦ ψHat (v (j + 1) ω) (ξSeq (j + 1) ω) - ψ (v (j + 1) ω)) 2 μ := by
      have hlint :
          ∫⁻ ω, ENNReal.ofReal
            (‖ψHat (v (j + 1) ω) (ξSeq (j + 1) ω) - ψ (v (j + 1) ω)‖ ^ 2) ∂μ < ⊤ := by
        have hmap_eq :
            ∫⁻ ω, ENNReal.ofReal
              (‖ψHat (v (j + 1) ω) (ξSeq (j + 1) ω) - ψ (v (j + 1) ω)‖ ^ 2) ∂μ =
            ∫⁻ p : E × Ξ, ENNReal.ofReal (‖ψHat p.1 p.2 - ψ p.1‖ ^ 2)
              ∂((μ.map (v (j + 1))).prod (μ.map ξ)) := by
          rw [← hprod_law (j + 1),
            lintegral_map (f := fun p : E × Ξ ↦ ENNReal.ofReal (‖ψHat p.1 p.2 - ψ p.1‖ ^ 2))
              (ENNReal.continuous_ofReal.measurable.comp hdiff_meas)
              ((hv_meas (j + 1)).prodMk (hξSeq_meas (j + 1)))]
        have hprod_eq :
            ∫⁻ p : E × Ξ, ENNReal.ofReal (‖ψHat p.1 p.2 - ψ p.1‖ ^ 2)
              ∂((μ.map (v (j + 1))).prod (μ.map ξ)) =
            ∫⁻ w : E, (∫⁻ x : Ξ, ENNReal.ofReal (‖ψHat w x - ψ w‖ ^ 2) ∂(μ.map ξ))
              ∂(μ.map (v (j + 1))) :=
          lintegral_prod (fun p : E × Ξ ↦ ENNReal.ofReal (‖ψHat p.1 p.2 - ψ p.1‖ ^ 2))
            (ENNReal.continuous_ofReal.measurable.comp hdiff_meas).aemeasurable
        rw [hmap_eq, hprod_eq]
        have hinner_le : ∀ w : E,
            ∫⁻ x, ENNReal.ofReal (‖ψHat w x - ψ w‖ ^ 2) ∂(μ.map ξ) ≤
              ENNReal.ofReal (max σ₁ 0 + max σ₂ 0 * ‖ψ w - w‖ ^ 2) := by
          intro w
          have hmem := hψHat_memLp w
          have hw_meas : Measurable (fun x : Ξ ↦ ‖ψHat w x - ψ w‖ ^ 2) :=
            (continuous_sub.measurable.comp
              ((hslice_meas w).prodMk measurable_const)).norm.pow_const 2
          have hint_w : Integrable (fun x : Ξ ↦ ‖ψHat w x - ψ w‖ ^ 2) (μ.map ξ) := by
            rw [integrable_map_measure hw_meas.aestronglyMeasurable hξ_meas.aemeasurable]
            exact (memLp_two_iff_integrable_sq_norm
              (hmem.sub (memLp_const (ψ w))).aestronglyMeasurable).1
              (hmem.sub (memLp_const (ψ w)))
          rw [← ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ fun _ ↦ sq_nonneg _),
            integral_map hξ_meas.aemeasurable hw_meas.aestronglyMeasurable]
          refine ENNReal.ofReal_le_ofReal ((hψHat_var w).trans (add_le_add (le_max_left _ _) ?_))
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        calc ∫⁻ w, (∫⁻ x, ENNReal.ofReal (‖ψHat w x - ψ w‖ ^ 2) ∂(μ.map ξ))
                ∂(μ.map (v (j + 1)))
            ≤ ∫⁻ w, ENNReal.ofReal (max σ₁ 0 + max σ₂ 0 * ‖ψ w - w‖ ^ 2)
                ∂(μ.map (v (j + 1))) := lintegral_mono hinner_le
          _ < ⊤ := by
              have hmaj_meas : Measurable (fun w : E ↦ max σ₁ 0 + max σ₂ 0 * ‖ψ w - w‖ ^ 2) :=
                measurable_const.add
                  (measurable_const.mul
                    ((hψ_cont.sub continuous_id).measurable.norm.pow_const 2))
              have hmaj_int :
                  Integrable (fun w : E ↦ max σ₁ 0 + max σ₂ 0 * ‖ψ w - w‖ ^ 2)
                    (μ.map (v (j + 1))) := by
                rw [integrable_map_measure hmaj_meas.aestronglyMeasurable
                  (hv_meas (j + 1)).aemeasurable]
                have hsub_lp : MemLp (fun ω ↦ ψ (v (j + 1) ω) - v (j + 1) ω) 2 μ :=
                  hψvj.sub hvj1_lp
                exact (integrable_const (max σ₁ 0)).add
                  (((memLp_two_iff_integrable_sq_norm hsub_lp.aestronglyMeasurable).1
                    hsub_lp).const_mul (max σ₂ 0))
              have hnonneg : ∀ w : E, 0 ≤ max σ₁ 0 + max σ₂ 0 * ‖ψ w - w‖ ^ 2 := fun w ↦
                add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (sq_nonneg _))
              exact (ofReal_integral_eq_lintegral_ofReal hmaj_int
                (ae_of_all _ hnonneg)).symm ▸ ENNReal.ofReal_lt_top
      have hcomp_meas : Measurable
          (fun ω ↦ ψHat (v (j + 1) ω) (ξSeq (j + 1) ω) - ψ (v (j + 1) ω)) :=
        continuous_sub.measurable.comp
          ((hψHat_meas.comp ((hv_meas (j + 1)).prodMk (hξSeq_meas (j + 1)))).prodMk
            (hψ_cont.measurable.comp (hv_meas (j + 1))))
      rw [memLp_two_iff_integrable_sq_norm hcomp_meas.aestronglyMeasurable]
      exact ⟨(hcomp_meas.norm.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all μ fun _ ↦ sq_nonneg _)).mpr hlint⟩
    exact (hdiff_lp.add hψvj).ae_eq (ae_of_all μ fun ω ↦ sub_add_cancel _ _)

private lemma stochFixedPoint_step_exp {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ψ : E → E} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hψ : ∀ u v : E, ‖ψ u - ψ v‖ ≤ q * ‖u - v‖)
    {vBar : E} (hvBar : ψ vBar = vBar)
    {ψHat : E → Ξ → E} (hψHat_meas : Measurable (Function.uncurry ψHat))
    {σ₁ σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂)
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ)
    (hψHat_memLp : ∀ v : E, MemLp (fun ω ↦ ψHat v (ξ ω)) 2 μ)
    (hψHat_mean : ∀ v : E, ∫ ω, ψHat v (ξ ω) ∂μ = ψ v)
    (hψHat_var : ∀ v : E, ∫ ω, ‖ψHat v (ξ ω) - ψ v‖ ^ 2 ∂μ ≤ σ₁ + σ₂ * ‖ψ v - v‖ ^ 2)
    {ξSeq : ℕ → Ω → Ξ} (hξSeq_meas : ∀ i : ℕ, Measurable (ξSeq i)) {j : ℕ}
    (η : ℕ → ℝ) (hη_pos : 0 < η j) (hη_le : η j * (1 + σ₂) ≤ 1)
    (hv_meas : Measurable (fun ω ↦ stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j))
    (hv_lp : MemLp (fun ω ↦ stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j) 2 μ)
    (hhat_lp : MemLp (fun ω ↦
      ψHat (stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j) (ξSeq j ω)) 2 μ)
    (hprod_law :
      μ.map (fun ω ↦ (stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j, ξSeq j ω)) =
        (μ.map (fun ω ↦ stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j)).prod (μ.map ξ)) :
    ∫ ω, ‖stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) (j + 1) - vBar‖ ^ 2 ∂μ ≤
      (1 - η j * (1 - q ^ 2)) *
        ∫ ω, ‖stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j - vBar‖ ^ 2 ∂μ +
        η j ^ 2 * σ₁ := by
  set vj : Ω → E := fun ω ↦ stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j
  have hψ_cont : Continuous ψ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨q, hq0⟩) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hψ x y).continuous
  have hslice_meas : ∀ w : E, Measurable (fun x : Ξ ↦ ψHat w x) :=
    fun w ↦ hψHat_meas.comp (measurable_const.prodMk measurable_id)
  have hψvj_lp : MemLp (fun ω ↦ ψ (vj ω)) 2 μ := by
    have hsub : MemLp (fun ω ↦ ψ (vj ω) - vBar) 2 μ :=
      ((hv_lp.sub (memLp_const vBar)).norm.const_mul q).mono'
        ((hψ_cont.measurable.comp hv_meas).sub measurable_const).aestronglyMeasurable
        (ae_of_all μ fun ω ↦ by
          change ‖ψ (vj ω) - vBar‖ ≤ q * ‖vj ω - vBar‖
          have h1 := hψ (vj ω) vBar
          rwa [hvBar] at h1)
    exact (hsub.add (memLp_const vBar)).ae_eq (ae_of_all μ fun ω ↦ sub_add_cancel _ _)
  let w : Ω → E := fun ω ↦ (1 - η j) • (vj ω - vBar) + η j • (ψ (vj ω) - vBar)
  let Δ : Ω → E := fun ω ↦ ψHat (vj ω) (ξSeq j ω) - ψ (vj ω)
  have hw_lp : MemLp w 2 μ :=
    ((hv_lp.sub (memLp_const vBar)).const_smul _).add
      ((hψvj_lp.sub (memLp_const vBar)).const_smul _)
  have hΔ_lp : MemLp Δ 2 μ := hhat_lp.sub hψvj_lp
  have hv_decomp : ∀ ω, stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) (j + 1) - vBar =
      w ω + η j • Δ ω := fun ω ↦ by
    simp only [stochFixedPointIterate_succ, vj, w, Δ]
    module
  have hsq_eq :
      (fun ω ↦ ‖stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) (j + 1) - vBar‖ ^ 2) =
      fun ω ↦ ‖w ω‖ ^ 2 + η j ^ 2 * ‖Δ ω‖ ^ 2 + 2 * η j * ⟪w ω, Δ ω⟫ := by
    ext ω
    rw [hv_decomp ω, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    ring
  have hint_w : Integrable (fun ω ↦ ‖w ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hw_lp.aestronglyMeasurable).1 hw_lp
  have hint_Δ : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hΔ_lp.aestronglyMeasurable).1 hΔ_lp
  have hint_inner : Integrable (fun ω ↦ ⟪w ω, Δ ω⟫) μ :=
    ((hw_lp.norm.mul hΔ_lp.norm).integrable le_rfl).mono'
      (hw_lp.aestronglyMeasurable.inner hΔ_lp.aestronglyMeasurable)
      (ae_of_all μ fun ω ↦ by simpa using abs_real_inner_le_norm (w ω) (Δ ω))
  have hcross_zero : ∫ ω, ⟪w ω, Δ ω⟫ ∂μ = 0 := by
    let wFun : E → E := fun u ↦ (1 - η j) • (u - vBar) + η j • (ψ u - vBar)
    let g : E × Ξ → ℝ := fun p ↦ ⟪wFun p.1, ψHat p.1 p.2 - ψ p.1⟫
    have hwFun_meas : Measurable wFun :=
      ((continuous_const.smul (continuous_id.sub continuous_const)).add
        (continuous_const.smul (hψ_cont.sub continuous_const))).measurable
    have hg_meas : Measurable g :=
      continuous_inner.measurable.comp
        ((hwFun_meas.comp measurable_fst).prodMk
          (continuous_sub.measurable.comp
            (hψHat_meas.prodMk (hψ_cont.measurable.comp measurable_fst))))
    have hg_int : Integrable g ((μ.map vj).prod (μ.map ξ)) := by
      rw [← hprod_law, integrable_map_measure hg_meas.aestronglyMeasurable
        (hv_meas.prodMk (hξSeq_meas j)).aemeasurable]
      exact hint_inner
    have h1 : ∫ ω, ⟪w ω, Δ ω⟫ ∂μ =
        ∫ p : E × Ξ, g p ∂((μ.map vj).prod (μ.map ξ)) := by
      rw [← hprod_law, integral_map (hv_meas.prodMk (hξSeq_meas j)).aemeasurable
        hg_meas.aestronglyMeasurable]
    rw [h1, integral_prod g hg_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
    have hu_meas : Measurable (fun x : Ξ ↦ ψHat u x - ψ u) :=
      continuous_sub.measurable.comp ((hslice_meas u).prodMk measurable_const)
    have hint_x : Integrable (fun x : Ξ ↦ ψHat u x - ψ u) (μ.map ξ) := by
      rw [integrable_map_measure hu_meas.aestronglyMeasurable hξ_meas.aemeasurable]
      exact (hψHat_memLp u).integrable one_le_two |>.sub (integrable_const (ψ u))
    have hinner_eq : ∫ x : Ξ, ⟪wFun u, ψHat u x - ψ u⟫ ∂(μ.map ξ) =
        ⟪wFun u, ∫ x : Ξ, (ψHat u x - ψ u) ∂(μ.map ξ)⟫ :=
      integral_inner hint_x (wFun u)
    have hmean_zero : ∫ x : Ξ, (ψHat u x - ψ u) ∂(μ.map ξ) = 0 := by
      rw [integral_map hξ_meas.aemeasurable hu_meas.aestronglyMeasurable]
      simp only [integral_sub ((hψHat_memLp u).integrable one_le_two) (integrable_const (ψ u)),
        hψHat_mean u, integral_const, probReal_univ, one_smul, sub_self]
    change ∫ x : Ξ, ⟪wFun u, ψHat u x - ψ u⟫ ∂(μ.map ξ) = 0
    rw [hinner_eq, hmean_zero, inner_zero_right]
  have hΔ_bound : ∫ ω, ‖Δ ω‖ ^ 2 ∂μ ≤ σ₁ + σ₂ * ∫ ω, ‖ψ (vj ω) - vj ω‖ ^ 2 ∂μ := by
    let g : E × Ξ → ℝ := fun p ↦ ‖ψHat p.1 p.2 - ψ p.1‖ ^ 2
    have hg_meas : Measurable g :=
      (continuous_sub.measurable.comp
        (hψHat_meas.prodMk (hψ_cont.measurable.comp measurable_fst))).norm.pow_const 2
    have hg_int : Integrable g ((μ.map vj).prod (μ.map ξ)) := by
      rw [← hprod_law, integrable_map_measure hg_meas.aestronglyMeasurable
        (hv_meas.prodMk (hξSeq_meas j)).aemeasurable]
      exact hint_Δ
    have h1 : ∫ ω, ‖Δ ω‖ ^ 2 ∂μ =
        ∫ p : E × Ξ, g p ∂((μ.map vj).prod (μ.map ξ)) := by
      rw [← hprod_law, integral_map (hv_meas.prodMk (hξSeq_meas j)).aemeasurable
        hg_meas.aestronglyMeasurable]
    have hpsi_sub_lp : MemLp (fun ω ↦ ψ (vj ω) - vj ω) 2 μ := hψvj_lp.sub hv_lp
    have hint_psi_sub : Integrable (fun ω ↦ ‖ψ (vj ω) - vj ω‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hpsi_sub_lp.aestronglyMeasurable).1 hpsi_sub_lp
    have hrhs_meas : Measurable (fun u : E ↦ σ₁ + σ₂ * ‖ψ u - u‖ ^ 2) :=
      measurable_const.add
        (measurable_const.mul ((hψ_cont.sub continuous_id).measurable.norm.pow_const 2))
    have hint_rhs : Integrable (fun u : E ↦ σ₁ + σ₂ * ‖ψ u - u‖ ^ 2) (μ.map vj) := by
      rw [integrable_map_measure hrhs_meas.aestronglyMeasurable hv_meas.aemeasurable]
      exact (integrable_const σ₁).add (hint_psi_sub.const_mul σ₂)
    have hinner_le : ∀ u : E, ∫ x : Ξ, g (u, x) ∂(μ.map ξ) ≤ σ₁ + σ₂ * ‖ψ u - u‖ ^ 2 := by
      intro u
      have hu_meas : Measurable (fun x : Ξ ↦ ‖ψHat u x - ψ u‖ ^ 2) :=
        (continuous_sub.measurable.comp
          ((hslice_meas u).prodMk measurable_const)).norm.pow_const 2
      rw [integral_map hξ_meas.aemeasurable hu_meas.aestronglyMeasurable]
      exact hψHat_var u
    rw [h1, integral_prod g hg_int]
    calc ∫ u : E, (∫ x : Ξ, g (u, x) ∂(μ.map ξ)) ∂(μ.map vj)
        ≤ ∫ u : E, (σ₁ + σ₂ * ‖ψ u - u‖ ^ 2) ∂(μ.map vj) :=
            integral_mono hg_int.integral_prod_left hint_rhs hinner_le
      _ = ∫ ω, (σ₁ + σ₂ * ‖ψ (vj ω) - vj ω‖ ^ 2) ∂μ :=
            integral_map hv_meas.aemeasurable hrhs_meas.aestronglyMeasurable
      _ = σ₁ + σ₂ * ∫ ω, ‖ψ (vj ω) - vj ω‖ ^ 2 ∂μ := by
            rw [integral_add (integrable_const σ₁) (hint_psi_sub.const_mul σ₂),
              integral_const, probReal_univ, one_smul, integral_const_mul]
  have hpsi_sub_lp : MemLp (fun ω ↦ ψ (vj ω) - vj ω) 2 μ := hψvj_lp.sub hv_lp
  have hint_psi_sub : Integrable (fun ω ↦ ‖ψ (vj ω) - vj ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hpsi_sub_lp.aestronglyMeasurable).1 hpsi_sub_lp
  have hvj_sub_lp : MemLp (fun ω ↦ vj ω - vBar) 2 μ := hv_lp.sub (memLp_const vBar)
  have hint_vj_sub : Integrable (fun ω ↦ ‖vj ω - vBar‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hvj_sub_lp.aestronglyMeasurable).1 hvj_sub_lp
  have hquad_int : ∫ ω, (‖w ω‖ ^ 2 + η j ^ 2 * σ₂ * ‖ψ (vj ω) - vj ω‖ ^ 2) ∂μ ≤
      (1 - η j * (1 - q ^ 2)) * ∫ ω, ‖vj ω - vBar‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hint_w.add (hint_psi_sub.const_mul _)) (hint_vj_sub.const_mul _)
      fun ω ↦ ?_
    have hab : ‖ψ (vj ω) - vBar‖ ≤ q * ‖vj ω - vBar‖ := by
      simpa only [hvBar] using hψ (vj ω) vBar
    have h1 := stochFixedPoint_step_quad hq0 hq1 hσ₂ hη_pos hη_le
      (ψ (vj ω) - vBar) (vj ω - vBar) hab
    rwa [sub_sub_sub_cancel_right] at h1
  have hsplit1 :
      ∫ ω, (‖w ω‖ ^ 2 + η j ^ 2 * ‖Δ ω‖ ^ 2) + 2 * η j * ⟪w ω, Δ ω⟫ ∂μ =
      (∫ ω, ‖w ω‖ ^ 2 + η j ^ 2 * ‖Δ ω‖ ^ 2 ∂μ) + ∫ ω, 2 * η j * ⟪w ω, Δ ω⟫ ∂μ :=
    integral_add (hint_w.add (hint_Δ.const_mul _)) (hint_inner.const_mul _)
  have hsplit2 :
      ∫ ω, ‖w ω‖ ^ 2 + η j ^ 2 * ‖Δ ω‖ ^ 2 ∂μ =
      (∫ ω, ‖w ω‖ ^ 2 ∂μ) + ∫ ω, η j ^ 2 * ‖Δ ω‖ ^ 2 ∂μ :=
    integral_add hint_w (hint_Δ.const_mul _)
  have hsplit3 :
      ∫ ω, ‖w ω‖ ^ 2 + η j ^ 2 * σ₂ * ‖ψ (vj ω) - vj ω‖ ^ 2 ∂μ =
      (∫ ω, ‖w ω‖ ^ 2 ∂μ) + ∫ ω, η j ^ 2 * σ₂ * ‖ψ (vj ω) - vj ω‖ ^ 2 ∂μ :=
    integral_add hint_w (hint_psi_sub.const_mul _)
  rw [hsq_eq, hsplit1, hsplit2, integral_const_mul, integral_const_mul,
    hcross_zero, mul_zero, add_zero]
  calc ∫ ω, ‖w ω‖ ^ 2 ∂μ + η j ^ 2 * ∫ ω, ‖Δ ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ‖w ω‖ ^ 2 ∂μ +
          η j ^ 2 * (σ₁ + σ₂ * ∫ ω, ‖ψ (vj ω) - vj ω‖ ^ 2 ∂μ) := by
          gcongr
    _ = (∫ ω, ‖w ω‖ ^ 2 ∂μ + η j ^ 2 * σ₂ * ∫ ω, ‖ψ (vj ω) - vj ω‖ ^ 2 ∂μ) +
          η j ^ 2 * σ₁ := by ring
    _ = ∫ ω, (‖w ω‖ ^ 2 + η j ^ 2 * σ₂ * ‖ψ (vj ω) - vj ω‖ ^ 2) ∂μ +
          η j ^ 2 * σ₁ := by
          rw [hsplit3, integral_const_mul]
    _ ≤ (1 - η j * (1 - q ^ 2)) * ∫ ω, ‖vj ω - vBar‖ ^ 2 ∂μ + η j ^ 2 * σ₁ :=
          add_le_add hquad_int le_rfl

/-- **Lemma `lm:20240310` (Grazzi et al. 2021, Theorem 4.2)**: Let $\Psi \colon E \to E$ be a
$q$-contraction ($0 \le q < 1$) on a real Hilbert space with unique fixed point $\bar{v}$, let
$(\xi_i)_{i \in \mathbb{N}}$ be an i.i.d. sequence with common law $\mu.\mathrm{map}\,\xi$, and
let $\hat{\Psi} \colon E \times \Xi \to E$ satisfy $\mathbb{E}[\hat{\Psi}(v, \xi)] = \Psi(v)$ and
$\mathrm{Var}[\hat{\Psi}(v, \xi)] \le \hat{\sigma}_1 + \hat{\sigma}_2 \lVert \Psi(v) - v \rVert^2$
for $\hat{\sigma}_1, \hat{\sigma}_2 \ge 0$. For stepsizes $\eta_i = \beta / (\gamma + i)$ with
$\beta > (1 - q^2)^{-1}$ and $\gamma \ge \beta(1 + \hat{\sigma}_2)$, the iteration
$v_{i+1} = v_i + \eta_i (\hat{\Psi}(v_i, \xi_i) - v_i)$ starting from $v_0 = 0$ satisfies
$$\mathbb{E}[\lVert v_i - \bar{v} \rVert^2] \le \frac{1}{\gamma + i}
  \max\left\{\gamma \lVert \bar{v} \rVert^2,
    \frac{\beta^2 \hat{\sigma}_1}{\beta(1 - q^2) - 1}\right\}.$$ -/
theorem stochFixedPoint_rate {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ψ : E → E} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hψ : ∀ u v : E, ‖ψ u - ψ v‖ ≤ q * ‖u - v‖)
    {vBar : E} (hvBar : ψ vBar = vBar)
    {ψHat : E → Ξ → E} (hψHat_meas : Measurable (Function.uncurry ψHat))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ)
    (hψHat_memLp : ∀ v : E, MemLp (fun ω ↦ ψHat v (ξ ω)) 2 μ)
    (hψHat_mean : ∀ v : E, ∫ ω, ψHat v (ξ ω) ∂μ = ψ v)
    (hψHat_var : ∀ v : E, ∫ ω, ‖ψHat v (ξ ω) - ψ v‖ ^ 2 ∂μ ≤ σ₁ + σ₂ * ‖ψ v - v‖ ^ 2)
    {ξSeq : ℕ → Ω → Ξ} (hξSeq_meas : ∀ i : ℕ, Measurable (ξSeq i))
    (hξSeq_indep : iIndepFun ξSeq μ)
    (hξSeq_law : ∀ i : ℕ, μ.map (ξSeq i) = μ.map ξ)
    {β γ : ℝ} (hβ : (1 - q ^ 2)⁻¹ < β) (hγ : β * (1 + σ₂) ≤ γ) (i : ℕ) :
    let η : ℕ → ℝ := fun j ↦ β / (γ + j)
    let v : ℕ → Ω → E := fun j ω ↦ stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j
    ∫ ω, ‖v i ω - vBar‖ ^ 2 ∂μ ≤
      (γ + i)⁻¹ * max (γ * ‖vBar‖ ^ 2) (β ^ 2 * σ₁ / (β * (1 - q ^ 2) - 1)) := by
  dsimp only
  set η : ℕ → ℝ := fun j ↦ β / (γ + j)
  set v : ℕ → Ω → E := fun j ω ↦ stochFixedPointIterate ψHat η (fun k ↦ ξSeq k ω) j
  have h1q2_pos : 0 < 1 - q ^ 2 := by nlinarith
  have hβ_pos : 0 < β := (inv_pos.mpr h1q2_pos).trans hβ
  have hγ_pos : 0 < γ := (mul_pos hβ_pos (by linarith)).trans_le hγ
  have hγ_gt : β * (1 - q ^ 2) ≤ γ := by
    have h1 : 1 - q ^ 2 ≤ 1 + σ₂ := by linarith [sq_nonneg q]
    exact (mul_le_mul_of_nonneg_left h1 hβ_pos.le).trans hγ
  let F : ℕ → MeasurableSpace Ω := fun j ↦ TauCeti.Probability.blockSigma ξSeq {k : ℕ | k < j}
  have hF_le : ∀ j : ℕ, F j ≤ ‹MeasurableSpace Ω› := fun j ↦
    TauCeti.Probability.blockSigma_le _ fun k _ ↦ hξSeq_meas k
  have hv_meas_F : ∀ j : ℕ, Measurable[F j] (v j) := by
    intro j
    induction j with
    | zero =>
      have hv0 : v 0 = fun _ ↦ (0 : E) := by
        ext ω; simp [v]
      rw [hv0]
      exact measurable_const
    | succ j ih =>
      have hv_prev : Measurable[F (j + 1)] (v j) :=
        ih.mono (TauCeti.Probability.blockSigma_mono fun k (hk : k < j) ↦ Nat.lt_succ_of_lt hk)
          le_rfl
      have hξ_curr : Measurable[F (j + 1)] (ξSeq j) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Nat.lt_succ_self j)
      have hcomp : Measurable[F (j + 1)] (fun ω ↦ ψHat (v j ω) (ξSeq j ω)) :=
        hψHat_meas.comp (hv_prev.prodMk hξ_curr)
      have hsucc : v (j + 1) = fun ω ↦ (1 - η j) • v j ω + η j • ψHat (v j ω) (ξSeq j ω) := by
        ext ω; simp [v]
      rw [hsucc]
      exact (hv_prev.const_smul _).add (hcomp.const_smul _)
  have hv_meas : ∀ j : ℕ, Measurable (v j) := fun j ↦ (hv_meas_F j).mono (hF_le j) le_rfl
  have hindep_j : ∀ j : ℕ, Indep (MeasurableSpace.comap (ξSeq j) inferInstance) (F j) μ := by
    intro j
    have hdisj : Disjoint ({j} : Set ℕ) {k : ℕ | k < j} :=
      Set.disjoint_singleton_left.mpr (lt_irrefl j)
    have h1 := TauCeti.Probability.indep_blockSigma_of_disjoint hξSeq_indep hξSeq_meas hdisj
    have hsing : TauCeti.Probability.blockSigma ξSeq {j} =
        MeasurableSpace.comap (ξSeq j) inferInstance := by
      simp [TauCeti.Probability.blockSigma_def]
    rwa [hsing] at h1
  have hprod_law : ∀ j : ℕ,
      μ.map (fun ω ↦ (v j ω, ξSeq j ω)) = (μ.map (v j)).prod (μ.map ξ) := by
    intro j
    have h1 := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
      (m := F j) (hF_le j) (hv_meas_F j) (hξSeq_meas j) (hindep_j j) MeasurableSet.univ
    simpa [Measure.restrict_univ, hξSeq_law j] using h1
  have hmemLp_all : ∀ j : ℕ, MemLp (v j) 2 μ ∧
      MemLp (fun ω ↦ ψHat (v j ω) (ξSeq j ω)) 2 μ :=
    fun j ↦ stochFixedPoint_memLp hq0 hψ hvBar hψHat_meas hξ_meas hψHat_memLp hψHat_var
      hξSeq_meas hξSeq_law η hv_meas hprod_law j
  have hstep_exp : ∀ j : ℕ,
      ∫ ω, ‖v (j + 1) ω - vBar‖ ^ 2 ∂μ ≤
        (1 - η j * (1 - q ^ 2)) * ∫ ω, ‖v j ω - vBar‖ ^ 2 ∂μ + η j ^ 2 * σ₁ := by
    intro j
    have hη_pos : 0 < η j := div_pos hβ_pos (by positivity)
    have hη_le : η j * (1 + σ₂) ≤ 1 := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    exact stochFixedPoint_step_exp hq0 hq1 hψ hvBar hψHat_meas hσ₂ hξ_meas hψHat_memLp
      hψHat_mean hψHat_var hξSeq_meas η hη_pos hη_le (hv_meas j)
      (hmemLp_all j).1 (hmemLp_all j).2 (hprod_law j)
  have he0_eq : ∫ ω, ‖v 0 ω - vBar‖ ^ 2 ∂μ = ‖vBar‖ ^ 2 := by
    have hfun : (fun ω ↦ ‖v 0 ω - vBar‖ ^ 2) = fun _ ↦ ‖vBar‖ ^ 2 := by
      ext ω; simp [v]
    rw [hfun, integral_const, probReal_univ, one_smul]
  have hbound := stochFixedPoint_seq_bound hq0 hq1 hσ₁ hβ hγ_pos hγ_gt
    (fun j ↦ ∫ ω, ‖v j ω - vBar‖ ^ 2 ∂μ) hstep_exp i
  rwa [he0_eq] at hbound

/-! ### Linear System Solver (`alg:lssolver` and `lm:linsysrate`) -/

/-- Sample-path linear system stochastic fixed-point iteration (`alg:lssolver`):
$v_0 = 0$, $v_{i+1} = (1 - \eta_i) v_i + \eta_i (\partial_1 \hat{T}_{x_i}(u_1, \lambda)^\top
\partial_1 G(u_2, \lambda)^\top v_i + y)$. -/
noncomputable def lsSolverIterate {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) {Ξ : Type*}
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (l : Euc m) (u₁ u₂ y : Euc d) (η : ℕ → ℝ) (xSeq : ℕ → Ξ) : ℕ → Euc d :=
  stochFixedPointIterate
    (fun v x ↦ ((block₁ (tHatDeriv x (pair2 u₁ l))).adjoint.comp
      (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint) v + y)
    η xSeq

lemma lsSolverIterate_def {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) {Ξ : Type*}
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (l : Euc m) (u₁ u₂ y : Euc d) (η : ℕ → ℝ) (xSeq : ℕ → Ξ) :
    lsSolverIterate C tHatDeriv l u₁ u₂ y η xSeq =
      stochFixedPointIterate
        (fun v x ↦ ((block₁ (tHatDeriv x (pair2 u₁ l))).adjoint.comp
          (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint) v + y)
        η xSeq := rfl

/-- Exact solution $\bar{v} = (I - \partial_1 T(u_1, \lambda)^\top
\partial_1 G(u_2, \lambda)^\top)^{-1} y$ of the linear system \eqref{eq:20240315a}. -/
noncomputable def linearSystemSol {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) (l : Euc m) (u₁ u₂ y : Euc d) : Euc d :=
  linv (1 - (block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp
    (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint) y

lemma linearSystemSol_def {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) (l : Euc m) (u₁ u₂ y : Euc d) :
    linearSystemSol C l u₁ u₂ y =
      linv (1 - (block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp
        (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint) y := rfl

private lemma linearSystemOp_norm_le {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) {l : Euc m} (hl : l ∈ C.openLambda) (u₁ u₂ : Euc d) :
    ‖(block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp
      (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint‖ ≤ C.q := by
  calc ‖(block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp
          (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint‖
      ≤ ‖(block₁ (C.tDerivSel (pair2 u₁ l))).adjoint‖ *
          ‖(block₁ (C.gDerivSel (pair2 u₂ l))).adjoint‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖block₁ (C.tDerivSel (pair2 u₁ l))‖ * ‖block₁ (C.gDerivSel (pair2 u₂ l))‖ := by
          rw [norm_adjoint, norm_adjoint]
    _ ≤ C.contrT * C.contrG :=
          mul_le_mul (C.norm_block₁_tDerivSel_le u₁ hl) (C.norm_block₁_gDerivSel_le u₂ hl)
            (norm_nonneg _) C.contrT_nonneg
    _ = C.q := rfl

theorem norm_linearSystemSol_le {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) {l : Euc m} (hl : l ∈ C.openLambda) (u₁ u₂ y : Euc d) :
    ‖linearSystemSol C l u₁ u₂ y‖ ≤ ‖y‖ / (1 - C.q) := by
  rw [linearSystemSol_def]
  have hop : ‖linv (1 - (block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp
      (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint)‖ ≤ (1 - C.q)⁻¹ :=
    norm_linv_one_sub_le _ (linearSystemOp_norm_le C hl u₁ u₂) C.q_lt_one
  calc ‖linv (1 - (block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp
          (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint) y‖
      ≤ ‖linv (1 - (block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp
          (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ y
    _ ≤ (1 - C.q)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg y)
    _ = ‖y‖ / (1 - C.q) := by rw [inv_mul_eq_div]

theorem linearSystemSol_isFixedPt {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) {l : Euc m} (hl : l ∈ C.openLambda) (u₁ u₂ y : Euc d) :
    ((block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp
      (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint) (linearSystemSol C l u₁ u₂ y) + y =
      linearSystemSol C l u₁ u₂ y := by
  set M : Euc d →L[ℝ] Euc d :=
    (block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp
      (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint
  have hM_lt : ‖M‖ < 1 := (linearSystemOp_norm_le C hl u₁ u₂).trans_lt C.q_lt_one
  have hunit : IsUnit (1 - M) := isUnit_one_sub_of_norm_lt_one M hM_lt
  have h1 : (1 - M) (linv (1 - M) y) = y := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, linv_def,
      Ring.mul_inverse_cancel (1 - M) hunit]
    rfl
  have h2 : (1 - M) (linv (1 - M) y) = linv (1 - M) y - M (linv (1 - M) y) := by
    simp
  rw [h2] at h1
  rw [linearSystemSol_def]
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h1).symm

private lemma linearSystem_ψHat_var {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ}
    (V : AssVariance C μ ξ) {l : Euc m} (hl : l ∈ C.Λ) (u₁ u₂ y v : Euc d) :
    let B₁adj : Euc d →L[ℝ] Euc d := (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint
    let ψ : Euc d → Euc d := fun w ↦
      ((block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp B₁adj) w + y
    let ψHat : Euc d → Ξ → Euc d := fun w x ↦
      ((block₁ (V.tHatDeriv x (pair2 u₁ l))).adjoint.comp B₁adj) w + y
    let σHat₂ : ℝ := 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2
    let σHat₁ : ℝ := σHat₂ * ‖y‖ ^ 2
    ∫ ω, ‖ψHat v (ξ ω) - ψ v‖ ^ 2 ∂μ ≤ σHat₁ + σHat₂ * ‖ψ v - v‖ ^ 2 := by
  dsimp only
  have hlO : l ∈ C.openLambda := C.subset_O hl
  have h1q_pos : 0 < 1 - C.q := sub_pos.mpr C.q_lt_one
  set B₁adj : Euc d →L[ℝ] Euc d := (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint
  have hB₁_norm : ‖B₁adj‖ ≤ 1 := by
    rw [norm_adjoint]
    exact C.norm_block₁_gDerivSel_le_one u₂ hlO
  set ψ : Euc d → Euc d := fun w ↦
    ((block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp B₁adj) w + y
  set ψHat : Euc d → Ξ → Euc d := fun w x ↦
    ((block₁ (V.tHatDeriv x (pair2 u₁ l))).adjoint.comp B₁adj) w + y
  set σHat₂ : ℝ := 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2
  set σHat₁ : ℝ := σHat₂ * ‖y‖ ^ 2
  have hψ_contr : ∀ u w : Euc d, ‖ψ u - ψ w‖ ≤ C.q * ‖u - w‖ := by
    intro u w
    have hsub : ψ u - ψ w =
        ((block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp B₁adj) (u - w) := by
      simp only [ψ]
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hsub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (linearSystemOp_norm_le C hlO u₁ u₂) (norm_nonneg _))
  have hnorm_v : (1 - C.q) * ‖v‖ ≤ ‖ψ v - v‖ + ‖y‖ := by
    have htri : ‖v‖ ≤ ‖ψ v - v‖ + ‖ψ v - y‖ + ‖y‖ := by
      calc ‖v‖
          = ‖(v - ψ v) + (ψ v - y) + y‖ := by congr 1; abel
        _ ≤ ‖(v - ψ v) + (ψ v - y)‖ + ‖y‖ := norm_add_le _ _
        _ ≤ (‖v - ψ v‖ + ‖ψ v - y‖) + ‖y‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖ψ v - v‖ + ‖ψ v - y‖ + ‖y‖ := by rw [norm_sub_rev]
    have hψy : ‖ψ v - y‖ ≤ C.q * ‖v‖ := by
      have h1 : ψ v - y = ψ v - ψ 0 := by simp [ψ]
      rw [h1]
      simpa only [sub_zero] using hψ_contr v 0
    linarith
  have hv_sq : ‖v‖ ^ 2 ≤ (2 / (1 - C.q) ^ 2) * (‖ψ v - v‖ ^ 2 + ‖y‖ ^ 2) := by
    have hsq1 : (1 - C.q) ^ 2 * ‖v‖ ^ 2 ≤ (‖ψ v - v‖ + ‖y‖) ^ 2 := by
      have h1 : ((1 - C.q) * ‖v‖) ^ 2 ≤ (‖ψ v - v‖ + ‖y‖) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg h1q_pos.le (norm_nonneg v)]) hnorm_v
      linarith
    have hsq2 : (‖ψ v - v‖ + ‖y‖) ^ 2 ≤ 2 * (‖ψ v - v‖ ^ 2 + ‖y‖ ^ 2) := by
      nlinarith [sq_nonneg (‖ψ v - v‖ - ‖y‖)]
    calc ‖v‖ ^ 2
        = ((1 - C.q) ^ 2 * ‖v‖ ^ 2) / (1 - C.q) ^ 2 := by
            field_simp [h1q_pos.ne']
      _ ≤ (2 * (‖ψ v - v‖ ^ 2 + ‖y‖ ^ 2)) / (1 - C.q) ^ 2 :=
            div_le_div_of_nonneg_right (hsq1.trans hsq2) (sq_nonneg _)
      _ = (2 / (1 - C.q) ^ 2) * (‖ψ v - v‖ ^ 2 + ‖y‖ ^ 2) := by ring
  have hpt : ∀ ω, ‖ψHat v (ξ ω) - ψ v‖ ^ 2 ≤
      ‖block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
        block₁ (C.tDerivSel (pair2 u₁ l))‖ ^ 2 * ‖v‖ ^ 2 := by
    intro ω
    have hsub : ψHat v (ξ ω) - ψ v =
        ((block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
          block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp B₁adj) v := by
      simp only [ψHat, ψ]
      rw [add_sub_add_right_eq_sub, ← sub_apply, ← ContinuousLinearMap.sub_comp, ← map_sub]
    have hn : ‖ψHat v (ξ ω) - ψ v‖ ≤
        ‖block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
          block₁ (C.tDerivSel (pair2 u₁ l))‖ * ‖v‖ := by
      rw [hsub]
      calc ‖((block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
                block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp B₁adj) v‖
          ≤ ‖(block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
                block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp B₁adj‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ v
        _ ≤ (‖(block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
                block₁ (C.tDerivSel (pair2 u₁ l))).adjoint‖ * ‖B₁adj‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg v)
        _ ≤ (‖block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
                block₁ (C.tDerivSel (pair2 u₁ l))‖ * 1) * ‖v‖ := by
              rw [norm_adjoint]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hB₁_norm (norm_nonneg _)) (norm_nonneg v)
        _ = ‖block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
                block₁ (C.tDerivSel (pair2 u₁ l))‖ * ‖v‖ := by rw [mul_one]
    calc ‖ψHat v (ξ ω) - ψ v‖ ^ 2
        ≤ (‖block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
              block₁ (C.tDerivSel (pair2 u₁ l))‖ * ‖v‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (ψHat v (ξ ω) - ψ v)]) hn
      _ = ‖block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
              block₁ (C.tDerivSel (pair2 u₁ l))‖ ^ 2 * ‖v‖ ^ 2 := by ring
  let hlin_b1 : (EucSum d m →L[ℝ] Euc d) →L[ℝ] (Euc d →L[ℝ] Euc d) :=
    (ContinuousLinearMap.compL ℝ (Euc d) (EucSum d m) (Euc d)).flip (inl2 d m)
  have hb1_lp : MemLp (fun ω ↦ block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l))) 2 μ :=
    ContinuousLinearMap.comp_memLp' hlin_b1 (V.memLp_tHatDeriv u₁ l)
  have hb1_mean : ∫ ω, block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) ∂μ =
      block₁ (C.tDerivSel (pair2 u₁ l)) := by
    have hcomm : ∫ ω, hlin_b1 (V.tHatDeriv (ξ ω) (pair2 u₁ l)) ∂μ =
        hlin_b1 (∫ ω, V.tHatDeriv (ξ ω) (pair2 u₁ l) ∂μ) :=
      hlin_b1.integral_comp_comm ((V.memLp_tHatDeriv u₁ l).integrable one_le_two)
    change ∫ ω, hlin_b1 (V.tHatDeriv (ξ ω) (pair2 u₁ l)) ∂μ =
      hlin_b1 (C.tDerivSel (pair2 u₁ l))
    rw [hcomm, V.unbiased_tHatDeriv u₁ l hlO]
  have hvar_b1 : ∫ ω, ‖block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
      block₁ (C.tDerivSel (pair2 u₁ l))‖ ^ 2 ∂μ ≤ V.sigmaDeriv1 := by
    have h1 := V.var_tHatDeriv₁ u₁ l hl
    rwa [vecVar_def, hb1_mean] at h1
  let hlin_vec : (EucSum d m →L[ℝ] Euc d) →L[ℝ] Euc d :=
    { toFun := fun A ↦ ((block₁ A).adjoint.comp B₁adj) v
      map_add' := fun A₁ A₂ ↦ by
        have hb : block₁ (A₁ + A₂) = block₁ A₁ + block₁ A₂ := by ext x; simp
        rw [hb, map_add, ContinuousLinearMap.add_comp, add_apply]
      map_smul' := fun c A ↦ by
        have hb : block₁ (c • A) = c • block₁ A := by ext x; simp
        rw [hb, map_smul, ContinuousLinearMap.smul_comp, smul_apply, RingHom.id_apply]
      cont := by
        have h1 : Continuous (fun A : EucSum d m →L[ℝ] Euc d ↦
            (block₁ A).adjoint.comp B₁adj) :=
          ((ContinuousLinearMap.compL ℝ (Euc d) (Euc d) (Euc d)).flip B₁adj).continuous.comp
            (ContinuousLinearMap.adjoint.continuous.comp continuous_block₁)
        exact (ContinuousLinearMap.apply ℝ (Euc d) v).continuous.comp h1 }
  have hψHat_lp : MemLp (fun ω ↦ ψHat v (ξ ω)) 2 μ :=
    (ContinuousLinearMap.comp_memLp' hlin_vec (V.memLp_tHatDeriv u₁ l)).add (memLp_const y)
  have hint_diff : Integrable (fun ω ↦ ‖ψHat v (ξ ω) - ψ v‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm
      (hψHat_lp.sub (memLp_const (ψ v))).aestronglyMeasurable).1
      (hψHat_lp.sub (memLp_const (ψ v)))
  have hint_b1 : Integrable (fun ω ↦ ‖block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
      block₁ (C.tDerivSel (pair2 u₁ l))‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm
      (hb1_lp.sub (memLp_const (block₁ (C.tDerivSel (pair2 u₁ l))))).aestronglyMeasurable).1
      (hb1_lp.sub (memLp_const (block₁ (C.tDerivSel (pair2 u₁ l)))))
  calc ∫ ω, ‖ψHat v (ξ ω) - ψ v‖ ^ 2 ∂μ
      ≤ ∫ ω, ‖block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
          block₁ (C.tDerivSel (pair2 u₁ l))‖ ^ 2 * ‖v‖ ^ 2 ∂μ :=
          integral_mono hint_diff (hint_b1.mul_const _) hpt
    _ = (∫ ω, ‖block₁ (V.tHatDeriv (ξ ω) (pair2 u₁ l)) -
          block₁ (C.tDerivSel (pair2 u₁ l))‖ ^ 2 ∂μ) * ‖v‖ ^ 2 :=
          integral_mul_const _ _
    _ ≤ V.sigmaDeriv1 * ((2 / (1 - C.q) ^ 2) * (‖ψ v - v‖ ^ 2 + ‖y‖ ^ 2)) :=
          mul_le_mul hvar_b1 hv_sq (sq_nonneg _) V.sigmaDeriv1_nonneg
    _ = σHat₁ + σHat₂ * ‖ψ v - v‖ ^ 2 := by
          dsimp only [σHat₁, σHat₂]; ring

/-- **Lemma `lm:linsysrate` (Linear System Convergence Rate)**: Under Assumptions `ass:contlip` and
`ass:variance`, for any $\lambda \in \Lambda$ and $u_1, u_2, y \in \mathbb{R}^d$, setting
$\hat{\sigma}_2 = 2 \sigma'_1 (1 - q)^{-2}$ and $\hat{\sigma}_1 = \hat{\sigma}_2 \lVert y \rVert^2$:
1. For any stepsize parameters $\beta > (1 - q^2)^{-1}$ and $\gamma \ge \beta(1 + \hat{\sigma}_2)$
   with $\eta_i = \beta / (\gamma + i)$ and any $k \in \mathbb{N}$,
   $$\mathbb{E}[\lVert v_k - \bar{v} \rVert^2] \le \frac{\lVert y \rVert^2}{\gamma + k}
     \max\left\{\frac{\gamma}{(1 - q)^2},
       \frac{\beta^2 \hat{\sigma}_2}{\beta(1 - q^2) - 1}\right\}.$$
2. In particular, with $\beta = 2 / (1 - q^2)$ and $\gamma = 2(1 + \hat{\sigma}_2) / (1 - q^2)$,
   for every $k \ge 1$,
   $$\mathbb{E}[\lVert v_k - \bar{v} \rVert^2] \le
     \frac{1}{k} \cdot \frac{2 \lVert y \rVert^2 (1 + 4\sigma'_1)}{(1 - q)^5}.$$ -/
theorem linearSystem_rate {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ}
    (V : AssVariance C μ ξ)
    {l : Euc m} (hl : l ∈ C.Λ) (u₁ u₂ y : Euc d)
    {ξSeq : ℕ → Ω → Ξ} (hξSeq_meas : ∀ i : ℕ, Measurable (ξSeq i))
    (hξSeq_indep : iIndepFun ξSeq μ)
    (hξSeq_law : ∀ i : ℕ, μ.map (ξSeq i) = μ.map ξ) :
    let σHat₂ : ℝ := 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2
    let vBar : Euc d := linearSystemSol C l u₁ u₂ y
    (∀ {β γ : ℝ}, (1 - C.q ^ 2)⁻¹ < β → β * (1 + σHat₂) ≤ γ → ∀ k : ℕ,
      let v_k := fun ω ↦
        lsSolverIterate C V.tHatDeriv l u₁ u₂ y (fun j ↦ β / (γ + j)) (fun j ↦ ξSeq j ω) k
      ∫ ω, ‖v_k ω - vBar‖ ^ 2 ∂μ ≤
        (‖y‖ ^ 2 / (γ + k)) *
          max (γ / (1 - C.q) ^ 2) (β ^ 2 * σHat₂ / (β * (1 - C.q ^ 2) - 1))) ∧
    (∀ k ≥ 1,
      let β : ℝ := 2 / (1 - C.q ^ 2)
      let γ : ℝ := 2 * (1 + σHat₂) / (1 - C.q ^ 2)
      let v_k := fun ω ↦
        lsSolverIterate C V.tHatDeriv l u₁ u₂ y (fun j ↦ β / (γ + j)) (fun j ↦ ξSeq j ω) k
      ∫ ω, ‖v_k ω - vBar‖ ^ 2 ∂μ ≤
        (1 / (k : ℝ)) * (2 * ‖y‖ ^ 2 * (1 + 4 * V.sigmaDeriv1) / (1 - C.q) ^ 5)) := by
  dsimp only
  have hlO : l ∈ C.openLambda := C.subset_O hl
  have h1q_pos : 0 < 1 - C.q := sub_pos.mpr C.q_lt_one
  have h1q2_pos : 0 < 1 - C.q ^ 2 := by nlinarith [C.q_nonneg]
  set σHat₂ : ℝ := 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2
  set σHat₁ : ℝ := σHat₂ * ‖y‖ ^ 2
  have hσHat₂ : 0 ≤ σHat₂ := div_nonneg (mul_nonneg zero_le_two V.sigmaDeriv1_nonneg) (sq_nonneg _)
  have hσHat₁ : 0 ≤ σHat₁ := mul_nonneg hσHat₂ (sq_nonneg _)
  set B₁adj : Euc d →L[ℝ] Euc d := (block₁ (C.gDerivSel (pair2 u₂ l))).adjoint
  let ψ : Euc d → Euc d := fun v ↦
    ((block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp B₁adj) v + y
  let ψHat : Euc d → Ξ → Euc d := fun v x ↦
    ((block₁ (V.tHatDeriv x (pair2 u₁ l))).adjoint.comp B₁adj) v + y
  have hψ_contr : ∀ u v : Euc d, ‖ψ u - ψ v‖ ≤ C.q * ‖u - v‖ := by
    intro u v
    have hsub : ψ u - ψ v =
        ((block₁ (C.tDerivSel (pair2 u₁ l))).adjoint.comp B₁adj) (u - v) := by
      simp only [ψ]
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hsub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (linearSystemOp_norm_le C hlO u₁ u₂) (norm_nonneg _))
  have hvBar_fix : ψ (linearSystemSol C l u₁ u₂ y) = linearSystemSol C l u₁ u₂ y :=
    linearSystemSol_isFixedPt C hlO u₁ u₂ y
  have hψHat_meas : Measurable (Function.uncurry ψHat) := by
    have hlin : Continuous (fun A : EucSum d m →L[ℝ] Euc d ↦
        (block₁ A).adjoint.comp B₁adj) :=
      ((ContinuousLinearMap.compL ℝ (Euc d) (Euc d) (Euc d)).flip B₁adj).continuous.comp
        (ContinuousLinearMap.adjoint.continuous.comp continuous_block₁)
    have hA : Measurable (fun p : Euc d × Ξ ↦ V.tHatDeriv p.2 (pair2 u₁ l)) :=
      V.measurable_tHatDeriv.comp
        (measurable_snd.prodMk (measurable_const.prodMk measurable_const))
    have hop : Measurable (fun p : Euc d × Ξ ↦
        (block₁ (V.tHatDeriv p.2 (pair2 u₁ l))).adjoint.comp B₁adj) :=
      hlin.measurable.comp hA
    exact ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)).continuous₂.measurable.comp
      (hop.prodMk measurable_fst)).add measurable_const
  let hlin_vec : Euc d → (EucSum d m →L[ℝ] Euc d) →L[ℝ] Euc d := fun v ↦
    { toFun := fun A ↦ ((block₁ A).adjoint.comp B₁adj) v
      map_add' := fun A₁ A₂ ↦ by
        have hb : block₁ (A₁ + A₂) = block₁ A₁ + block₁ A₂ := by ext x; simp
        rw [hb, map_add, ContinuousLinearMap.add_comp, add_apply]
      map_smul' := fun c A ↦ by
        have hb : block₁ (c • A) = c • block₁ A := by ext x; simp
        rw [hb, map_smul, ContinuousLinearMap.smul_comp, smul_apply, RingHom.id_apply]
      cont := by
        have h1 : Continuous (fun A : EucSum d m →L[ℝ] Euc d ↦
            (block₁ A).adjoint.comp B₁adj) :=
          ((ContinuousLinearMap.compL ℝ (Euc d) (Euc d) (Euc d)).flip B₁adj).continuous.comp
            (ContinuousLinearMap.adjoint.continuous.comp continuous_block₁)
        exact (ContinuousLinearMap.apply ℝ (Euc d) v).continuous.comp h1 }
  have hψHat_memLp : ∀ v : Euc d, MemLp (fun ω ↦ ψHat v (ξ ω)) 2 μ :=
    fun v ↦
      (ContinuousLinearMap.comp_memLp' (hlin_vec v) (V.memLp_tHatDeriv u₁ l)).add (memLp_const y)
  have hψHat_mean : ∀ v : Euc d, ∫ ω, ψHat v (ξ ω) ∂μ = ψ v := by
    intro v
    have hint : Integrable (fun ω ↦ hlin_vec v (V.tHatDeriv (ξ ω) (pair2 u₁ l))) μ :=
      (ContinuousLinearMap.comp_memLp' (hlin_vec v) (V.memLp_tHatDeriv u₁ l)).integrable
        one_le_two
    have hcomm : ∫ ω, hlin_vec v (V.tHatDeriv (ξ ω) (pair2 u₁ l)) ∂μ =
        hlin_vec v (∫ ω, V.tHatDeriv (ξ ω) (pair2 u₁ l) ∂μ) :=
      (hlin_vec v).integral_comp_comm ((V.memLp_tHatDeriv u₁ l).integrable one_le_two)
    change ∫ ω, hlin_vec v (V.tHatDeriv (ξ ω) (pair2 u₁ l)) + y ∂μ =
      hlin_vec v (C.tDerivSel (pair2 u₁ l)) + y
    rw [integral_add hint (integrable_const y), integral_const, probReal_univ, one_smul,
      hcomm, V.unbiased_tHatDeriv u₁ l hlO]
  have hψHat_var : ∀ v : Euc d,
      ∫ ω, ‖ψHat v (ξ ω) - ψ v‖ ^ 2 ∂μ ≤ σHat₁ + σHat₂ * ‖ψ v - v‖ ^ 2 :=
    fun v ↦ linearSystem_ψHat_var V hl u₁ u₂ y v
  have hgen : ∀ {β γ : ℝ}, (1 - C.q ^ 2)⁻¹ < β → β * (1 + σHat₂) ≤ γ → ∀ k : ℕ,
      let v_k := fun ω ↦
        lsSolverIterate C V.tHatDeriv l u₁ u₂ y (fun j ↦ β / (γ + j)) (fun j ↦ ξSeq j ω) k
      ∫ ω, ‖v_k ω - linearSystemSol C l u₁ u₂ y‖ ^ 2 ∂μ ≤
        (‖y‖ ^ 2 / (γ + k)) *
          max (γ / (1 - C.q) ^ 2) (β ^ 2 * σHat₂ / (β * (1 - C.q ^ 2) - 1)) := by
    intro β γ hβ hγ k
    have hrate := stochFixedPoint_rate C.q_nonneg C.q_lt_one hψ_contr hvBar_fix hψHat_meas
      hσHat₁ hσHat₂ V.measurable_ξ hψHat_memLp hψHat_mean hψHat_var hξSeq_meas hξSeq_indep
      hξSeq_law hβ hγ k
    have hβ_pos : 0 < β := (inv_pos.mpr h1q2_pos).trans hβ
    have hγ_pos : 0 < γ := (mul_pos hβ_pos (by linarith)).trans_le hγ
    have hfirst : γ * ‖linearSystemSol C l u₁ u₂ y‖ ^ 2 ≤
        ‖y‖ ^ 2 * (γ / (1 - C.q) ^ 2) := by
      have hvBar_sq : ‖linearSystemSol C l u₁ u₂ y‖ ^ 2 ≤ ‖y‖ ^ 2 / (1 - C.q) ^ 2 := by
        have h1 := norm_linearSystemSol_le C hlO u₁ u₂ y
        calc ‖linearSystemSol C l u₁ u₂ y‖ ^ 2
            ≤ (‖y‖ / (1 - C.q)) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (linearSystemSol C l u₁ u₂ y)]) h1
          _ = ‖y‖ ^ 2 / (1 - C.q) ^ 2 := by rw [div_pow]
      calc γ * ‖linearSystemSol C l u₁ u₂ y‖ ^ 2
          ≤ γ * (‖y‖ ^ 2 / (1 - C.q) ^ 2) := mul_le_mul_of_nonneg_left hvBar_sq hγ_pos.le
        _ = ‖y‖ ^ 2 * (γ / (1 - C.q) ^ 2) := by ring
    have hsecond : β ^ 2 * σHat₁ / (β * (1 - C.q ^ 2) - 1) =
        ‖y‖ ^ 2 * (β ^ 2 * σHat₂ / (β * (1 - C.q ^ 2) - 1)) := by
      dsimp only [σHat₁]
      ring
    have hmax : max (γ * ‖linearSystemSol C l u₁ u₂ y‖ ^ 2)
        (β ^ 2 * σHat₁ / (β * (1 - C.q ^ 2) - 1)) ≤
        ‖y‖ ^ 2 * max (γ / (1 - C.q) ^ 2) (β ^ 2 * σHat₂ / (β * (1 - C.q ^ 2) - 1)) := by
      rw [mul_max_of_nonneg _ _ (sq_nonneg ‖y‖)]
      exact max_le_max hfirst (le_of_eq hsecond)
    refine hrate.trans ?_
    calc (γ + k)⁻¹ * max (γ * ‖linearSystemSol C l u₁ u₂ y‖ ^ 2)
          (β ^ 2 * σHat₁ / (β * (1 - C.q ^ 2) - 1))
        ≤ (γ + k)⁻¹ * (‖y‖ ^ 2 *
            max (γ / (1 - C.q) ^ 2) (β ^ 2 * σHat₂ / (β * (1 - C.q ^ 2) - 1))) :=
            mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr (by positivity))
      _ = (‖y‖ ^ 2 / (γ + k)) *
            max (γ / (1 - C.q) ^ 2) (β ^ 2 * σHat₂ / (β * (1 - C.q ^ 2) - 1)) := by
            ring
  refine ⟨@hgen, fun k hk1 ↦ ?_⟩
  set β : ℝ := 2 / (1 - C.q ^ 2)
  set γ : ℝ := 2 * (1 + σHat₂) / (1 - C.q ^ 2)
  have hβ : (1 - C.q ^ 2)⁻¹ < β := by
    dsimp only [β]
    rw [← one_div]
    exact div_lt_div_of_pos_right one_lt_two h1q2_pos
  have hγ : β * (1 + σHat₂) ≤ γ := by
    dsimp only [β, γ]
    ring_nf
    exact le_rfl
  have h1 := hgen hβ hγ k
  have h1q_le_1q2 : 1 - C.q ≤ 1 - C.q ^ 2 := by
    nlinarith [C.q_nonneg, C.q_lt_one]
  have h1q_le_one : 1 - C.q ≤ 1 := by linarith [C.q_nonneg]
  have hσd_nonneg : 0 ≤ V.sigmaDeriv1 := V.sigmaDeriv1_nonneg
  have hbranch1 : γ / (1 - C.q) ^ 2 ≤ 2 * (1 + 4 * V.sigmaDeriv1) / (1 - C.q) ^ 5 := by
    have hnum : (1 - C.q) ^ 2 + 2 * V.sigmaDeriv1 ≤ 1 + 4 * V.sigmaDeriv1 := by
      have hsq : (1 - C.q) ^ 2 ≤ 1 := by nlinarith
      linarith
    calc γ / (1 - C.q) ^ 2
        = 2 * ((1 - C.q) ^ 2 + 2 * V.sigmaDeriv1) / ((1 - C.q ^ 2) * (1 - C.q) ^ 4) := by
            dsimp only [γ, σHat₂]
            field_simp [h1q_pos.ne', h1q2_pos.ne']
      _ ≤ 2 * (1 + 4 * V.sigmaDeriv1) / ((1 - C.q) * (1 - C.q) ^ 4) := by
            gcongr
      _ = 2 * (1 + 4 * V.sigmaDeriv1) / (1 - C.q) ^ 5 := by ring
  have hbranch2 : β ^ 2 * σHat₂ / (β * (1 - C.q ^ 2) - 1) ≤
      2 * (1 + 4 * V.sigmaDeriv1) / (1 - C.q) ^ 5 := by
    have hdenom : β * (1 - C.q ^ 2) - 1 = 1 := by
      dsimp only [β]
      field_simp [h1q2_pos.ne']
      norm_num
    have hpow45 : (1 - C.q) ^ 5 ≤ (1 - C.q) ^ 2 * (1 - C.q ^ 2) ^ 2 := by
      have hsq : (1 - C.q) ^ 2 ≤ (1 - C.q ^ 2) ^ 2 := sq_le_sq' (by linarith) h1q_le_1q2
      calc (1 - C.q) ^ 5
          = (1 - C.q) * ((1 - C.q) ^ 2 * (1 - C.q) ^ 2) := by ring
        _ ≤ 1 * ((1 - C.q) ^ 2 * (1 - C.q ^ 2) ^ 2) := by
            gcongr
        _ = (1 - C.q) ^ 2 * (1 - C.q ^ 2) ^ 2 := one_mul _
    have hnum8 : 8 * V.sigmaDeriv1 ≤ 2 * (1 + 4 * V.sigmaDeriv1) := by linarith
    calc β ^ 2 * σHat₂ / (β * (1 - C.q ^ 2) - 1)
        = (8 * V.sigmaDeriv1) / ((1 - C.q) ^ 2 * (1 - C.q ^ 2) ^ 2) := by
            rw [hdenom, div_one]
            dsimp only [β, σHat₂]
            field_simp [h1q_pos.ne', h1q2_pos.ne']
            ring
      _ ≤ (8 * V.sigmaDeriv1) / (1 - C.q) ^ 5 := by
            gcongr
      _ ≤ 2 * (1 + 4 * V.sigmaDeriv1) / (1 - C.q) ^ 5 := by
            gcongr
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk1)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    positivity
  have hinv_k : (γ + k)⁻¹ ≤ (k : ℝ)⁻¹ :=
    inv_anti₀ hk_pos (by linarith)
  refine h1.trans ?_
  calc (‖y‖ ^ 2 / (γ + k)) *
          max (γ / (1 - C.q) ^ 2) (β ^ 2 * σHat₂ / (β * (1 - C.q ^ 2) - 1))
      = (γ + k)⁻¹ * (‖y‖ ^ 2 *
          max (γ / (1 - C.q) ^ 2) (β ^ 2 * σHat₂ / (β * (1 - C.q ^ 2) - 1))) := by ring
    _ ≤ (k : ℝ)⁻¹ * (‖y‖ ^ 2 * (2 * (1 + 4 * V.sigmaDeriv1) / (1 - C.q) ^ 5)) := by
          gcongr
          exact max_le hbranch1 hbranch2
    _ = (1 / (k : ℝ)) * (2 * ‖y‖ ^ 2 * (1 + 4 * V.sigmaDeriv1) / (1 - C.q) ^ 5) := by ring

end Papers.arxiv_2403_11687
