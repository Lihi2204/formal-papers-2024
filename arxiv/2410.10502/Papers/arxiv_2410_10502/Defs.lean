module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration

/-!
# Core Definitions for Causal Inference over Discrete-Time Stochastic Processes

Formalizes the foundational mathematical objects from Sections 2–4 and Appendix A of
`arXiv:2410.10502v1`:

1. **Hadamard product** on `EuclideanSpace ℝ ι` (`hadamard`, `⊙`) and its norm bound.
2. **Structural Causal Models (`CausalEquations`, `LinearSCM`)**: minimal parent causal graphs
   (`CausalEquations.causalGraph : Digraph ι`), hard `do`-interventions, causal effects, and exact
   closed-form and Gaussian solutions of invertible linear SCMs.
3. **Discrete-time stochastic processes (`MarkovSDE`, `FinSDE`, `MarkovRDE`)**, second-order
   and i.i.d. vector white noise (`IsVecWhiteNoise`, `IsIIDWhiteNoise`), and causal graphs of
   difference equations.
4. **Vector Autoregressive (`VectorAR`) and Structural VAR (`StructuralVAR`) models**: the
   reduced-form SVAR equivalence (`StructuralVAR.isSolution_iff_toVectorAR`), VAR causal graphs,
   time-indexed causal effects (`timeCausalEffect`), the long-run normalized mean transform
   (`tTransform`), and additive and forcing interventions (`AdditiveIntervention`,
   `ForcingIntervention`).

## Main declarations

- `Papers.arxiv_2410_10502.hadamard`, `Papers.arxiv_2410_10502.norm_hadamard_le`
- `Papers.arxiv_2410_10502.CausalEquations`, `Papers.arxiv_2410_10502.LinearSCM`
- `Papers.arxiv_2410_10502.IsVecWhiteNoise`, `Papers.arxiv_2410_10502.IsIIDWhiteNoise`
- `Papers.arxiv_2410_10502.MarkovSDE`, `Papers.arxiv_2410_10502.FinSDE`
- `Papers.arxiv_2410_10502.MarkovRDE`, `Papers.arxiv_2410_10502.RandomDiffEq`
- `Papers.arxiv_2410_10502.VectorAR`, `Papers.arxiv_2410_10502.StructuralVAR`
- `Papers.arxiv_2410_10502.timeCausalEffect`, `Papers.arxiv_2410_10502.tTransform`
- `Papers.arxiv_2410_10502.AdditiveIntervention`,
  `Papers.arxiv_2410_10502.ForcingIntervention`

## Source correspondence

- `Sections/02-preliminaries.tex`: Section 2 (SCMs, DSPs, SDEs,
  VAR, SVAR, causal graphs). Under left matrix multiplication `A_k X_{t-k}`, variable `i` enters
  the equation for variable `j` through the entry `A_k j i`; accordingly, `(i, j)` is an edge in
  `VectorAR.causalGraph` iff `∃ k, A_k j i ≠ 0`, matching the partial-derivative dependency
  `∂_{X^{(i)}} X^{(j)}`.
- `Sections/03-model.tex`: Definition 1 (time-indexed causal effect) and the `T`-transform.
- `Sections/04-interventions.tex`: additive interventions and forcing interventions.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix

namespace Papers.arxiv_2410_10502

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-! ### 1. Hadamard Product on Euclidean Space -/

section Hadamard

variable {ι : Type*}

/-- Componentwise Hadamard product `u ⊙ v` on `EuclideanSpace ℝ ι`. -/
def hadamard (u v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ u i * v i

/-- Scoped infix notation for `hadamard`. -/
scoped infixl:70 " ⊙ " => hadamard

/-- Definitional equality for `hadamard`. -/
lemma hadamard_def (u v : EuclideanSpace ℝ ι) :
    hadamard u v = WithLp.toLp 2 fun i ↦ u i * v i := rfl

@[simp] lemma hadamard_apply (u v : EuclideanSpace ℝ ι) (i : ι) :
    (u ⊙ v) i = u i * v i := rfl

/-- Constant unit vector `1` in `EuclideanSpace ℝ ι`. -/
def onesVec (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

@[simp] lemma onesVec_apply (i : ι) : onesVec ι i = 1 := rfl

lemma hadamard_comm (u v : EuclideanSpace ℝ ι) : u ⊙ v = v ⊙ u := by
  ext i; simp [mul_comm]

lemma hadamard_assoc (u v w : EuclideanSpace ℝ ι) : (u ⊙ v) ⊙ w = u ⊙ (v ⊙ w) := by
  ext i; simp [mul_assoc]

@[simp] lemma hadamard_zero_left (v : EuclideanSpace ℝ ι) : (0 : EuclideanSpace ℝ ι) ⊙ v = 0 := by
  ext i; simp

@[simp] lemma hadamard_zero_right (u : EuclideanSpace ℝ ι) : u ⊙ (0 : EuclideanSpace ℝ ι) = 0 := by
  ext i; simp

@[simp] lemma hadamard_onesVec_left (v : EuclideanSpace ℝ ι) : onesVec ι ⊙ v = v := by
  ext i; simp

@[simp] lemma hadamard_onesVec_right (u : EuclideanSpace ℝ ι) : u ⊙ onesVec ι = u := by
  ext i; simp

lemma hadamard_add_left (u₁ u₂ v : EuclideanSpace ℝ ι) :
    (u₁ + u₂) ⊙ v = u₁ ⊙ v + u₂ ⊙ v := by
  ext i; simp [add_mul]

lemma hadamard_add_right (u v₁ v₂ : EuclideanSpace ℝ ι) :
    u ⊙ (v₁ + v₂) = u ⊙ v₁ + u ⊙ v₂ := by
  ext i; simp [mul_add]

lemma hadamard_sub_left (u₁ u₂ v : EuclideanSpace ℝ ι) :
    (u₁ - u₂) ⊙ v = u₁ ⊙ v - u₂ ⊙ v := by
  ext i; simp [sub_mul]

lemma hadamard_sub_right (u v₁ v₂ : EuclideanSpace ℝ ι) :
    u ⊙ (v₁ - v₂) = u ⊙ v₁ - u ⊙ v₂ := by
  ext i; simp [mul_sub]

lemma hadamard_smul_left (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    (c • u) ⊙ v = c • (u ⊙ v) := by
  ext i; simp [mul_assoc]

lemma hadamard_smul_right (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    u ⊙ (c • v) = c • (u ⊙ v) := by
  ext i; simp [mul_left_comm]

lemma continuous_hadamard :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 ⊙ p.2) := by
  refine PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun i ↦ ?_)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)

variable [Fintype ι]

/-- Squared Euclidean norm of a Hadamard product is bounded by the product of squared norms. -/
theorem norm_hadamard_sq_le (u v : EuclideanSpace ℝ ι) :
    ‖u ⊙ v‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [hadamard_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  have hle : v i ^ 2 ≤ ∑ x : ι, v x ^ 2 :=
    Finset.single_le_sum (fun x _ ↦ sq_nonneg (v x)) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg (u i))

/-- Submultiplicativity of the Euclidean norm under the Hadamard product: `‖u ⊙ v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_hadamard_le (u v : EuclideanSpace ℝ ι) : ‖u ⊙ v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (u ⊙ v)),
    ← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v)), mul_pow]
  exact Real.sqrt_le_sqrt (norm_hadamard_sq_le u v)

/-- Left multiplication by the diagonal matrix of `v` equals `hadamard v`. -/
theorem diagonal_toEuclideanLin_eq_hadamard [DecidableEq ι] (v u : EuclideanSpace ℝ ι) :
    (Matrix.diagonal v.ofLp).toEuclideanLin u = v ⊙ u := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

end Hadamard

/-! ### 2. Structural Causal Models and Linear SCMs -/

section SCM

/-- A structural causal model `(F, E)` determining `ι`-indexed endogenous variables from
`κ`-indexed exogenous variables via structural equations `X^{(i)} = mech i X E`. -/
@[ext]
structure CausalEquations (ι κ : Type*) where
  /-- Component structural equations `f_i(x, e)`. -/
  mech : (i : ι) → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ

variable {ι κ : Type*}

/-- Simultaneous evaluation map `(x, e) ↦ (f_i(x, e))_{i ∈ ι}` of a structural causal model. -/
def CausalEquations.eval (M : CausalEquations ι κ) (x : EuclideanSpace ℝ ι)
    (e : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ M.mech i x e

lemma CausalEquations.eval_def (M : CausalEquations ι κ) :
    M.eval = fun x e ↦ WithLp.toLp 2 fun i ↦ M.mech i x e := rfl

@[simp] lemma CausalEquations.eval_apply (M : CausalEquations ι κ) (x : EuclideanSpace ℝ ι)
    (e : EuclideanSpace ℝ κ) (i : ι) : M.eval x e i = M.mech i x e := rfl

/-- `i` is a minimal causal parent of `j` if varying coordinate `i` of `x` can alter `mech j x e`.
-/
def CausalEquations.IsMinimalParent (M : CausalEquations ι κ) (i j : ι) : Prop :=
  ∃ (x y : EuclideanSpace ℝ ι) (e : EuclideanSpace ℝ κ),
    (∀ k, k ≠ i → y k = x k) ∧ M.mech j y e ≠ M.mech j x e

/-- `k` is a minimal exogenous parent of `j` if varying coordinate `k` of `e` can alter
`mech j x e` (`02-preliminaries.tex`, line 32). -/
def CausalEquations.IsMinimalExogParent (M : CausalEquations ι κ) (k : κ) (j : ι) : Prop :=
  ∃ (x : EuclideanSpace ℝ ι) (e₁ e₂ : EuclideanSpace ℝ κ),
    (∀ m, m ≠ k → e₂ m = e₁ m) ∧ M.mech j x e₂ ≠ M.mech j x e₁

/-- Causal directed graph `G_M : Digraph ι` induced by the minimal parent dependencies of `M`. -/
def CausalEquations.causalGraph (M : CausalEquations ι κ) : Digraph ι where
  Adj i j := M.IsMinimalParent i j

@[simp] lemma CausalEquations.causalGraph_adj (M : CausalEquations ι κ) (i j : ι) :
    M.causalGraph.Adj i j ↔ M.IsMinimalParent i j := Iff.rfl

/-- Random vectors `(X, E)` solve `M` under `P` if `X = M.eval X E` almost surely. -/
def CausalEquations.IsSolution (M : CausalEquations ι κ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (E : Ω → EuclideanSpace ℝ κ) : Prop :=
  ∀ᵐ ω ∂P, X ω = M.eval (X ω) (E ω)

/-- Hard intervention `do(X^{(i₀)} = α)` replacing equation `i₀` with the constant `α`. -/
def CausalEquations.doSingle [DecidableEq ι] (M : CausalEquations ι κ) (i₀ : ι) (α : ℝ) :
    CausalEquations ι κ where
  mech i x e := if i = i₀ then α else M.mech i x e

@[simp] lemma CausalEquations.doSingle_mech_self [DecidableEq ι] (M : CausalEquations ι κ)
    (i₀ : ι) (α : ℝ) (x : EuclideanSpace ℝ ι) (e : EuclideanSpace ℝ κ) :
    (M.doSingle i₀ α).mech i₀ x e = α := by simp [doSingle]

@[simp] lemma CausalEquations.doSingle_mech_of_ne [DecidableEq ι] (M : CausalEquations ι κ)
    {i i₀ : ι} (h : i ≠ i₀) (α : ℝ) (x : EuclideanSpace ℝ ι) (e : EuclideanSpace ℝ κ) :
    (M.doSingle i₀ α).mech i x e = M.mech i x e := by simp [doSingle, h]

/-- A hard `do`-intervention removes all incoming edges to the intervened node `i₀`. -/
theorem CausalEquations.not_doSingle_causalGraph_adj [DecidableEq ι] (M : CausalEquations ι κ)
    (i₀ : ι) (α : ℝ) (i : ι) : ¬ (M.doSingle i₀ α).causalGraph.Adj i i₀ := by
  rintro ⟨x, y, e, _, hne⟩
  simp at hne

/-- A hard `do`-intervention removes all exogenous parents of the intervened node `i₀`. -/
theorem CausalEquations.not_doSingle_isMinimalExogParent [DecidableEq ι]
    (M : CausalEquations ι κ) (i₀ : ι) (α : ℝ) (k : κ) :
    ¬ (M.doSingle i₀ α).IsMinimalExogParent k i₀ := by
  rintro ⟨x, e₁, e₂, _, hne⟩
  simp at hne

/-- A linear structural causal model `X = coef * X + shift + u` (Equation `(11)`). -/
@[ext]
structure LinearSCM (ι : Type*) where
  /-- Direct linear interaction matrix `Ã`. -/
  coef : Matrix ι ι ℝ
  /-- Deterministic intercept shift vector. -/
  shift : EuclideanSpace ℝ ι

variable [Fintype ι]

/-- Population causal effect `CE^I = E[X^I - X]` of an SCM intervention (Equation `(1)`). -/
def scmCausalEffect {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X_I X : Ω → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∫ ω, X_I ω - X ω ∂P

lemma scmCausalEffect_eq_sub_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_I X : Ω → EuclideanSpace ℝ ι} (hXI : Integrable X_I P) (hX : Integrable X P) :
    scmCausalEffect P X_I X = ∫ ω, X_I ω ∂P - ∫ ω, X ω ∂P :=
  integral_sub hXI hX

variable [DecidableEq ι]

/-- View a `LinearSCM` as a `CausalEquations` model with exogenous vector `u`. -/
def LinearSCM.toCausalEquations (M : LinearSCM ι) : CausalEquations ι ι where
  mech i x u := (M.coef.toEuclideanLin x + M.shift + u) i

@[simp] lemma LinearSCM.toCausalEquations_eval (M : LinearSCM ι)
    (x u : EuclideanSpace ℝ ι) :
    M.toCausalEquations.eval x u = M.coef.toEuclideanLin x + M.shift + u := by
  ext i; rfl

lemma LinearSCM.toCausalEquations_mech (M : LinearSCM ι) (i : ι)
    (x u : EuclideanSpace ℝ ι) :
    M.toCausalEquations.mech i x u = (M.coef.toEuclideanLin x + M.shift + u) i := rfl

/-- Minimal parents in a linear SCM coincide with nonzero matrix entries `(j, i)`. -/
theorem LinearSCM.causalGraph_adj_iff (M : LinearSCM ι) (i j : ι) :
    M.toCausalEquations.causalGraph.Adj i j ↔ M.coef j i ≠ 0 := by
  constructor
  · rintro ⟨x, y, u, hxy, hne⟩
    intro h0
    apply hne
    simp only [toCausalEquations, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp [h0]
    · rw [hxy k hki]
  · intro hne
    refine ⟨0, WithLp.toLp 2 (Pi.single i (1 : ℝ)), 0, fun k hki ↦ ?_, ?_⟩
    · simp [hki]
    · simp [toCausalEquations, Matrix.mulVec, dotProduct, hne]

/-- Minimal exogenous parents in a `LinearSCM` coincide with the diagonal indices `k = j`. -/
theorem LinearSCM.isMinimalExogParent_iff (M : LinearSCM ι) (k j : ι) :
    M.toCausalEquations.IsMinimalExogParent k j ↔ k = j := by
  constructor
  · rintro ⟨x, u₁, u₂, hu, hne⟩
    by_contra hkj
    apply hne
    simp [toCausalEquations, hu j (Ne.symm hkj)]
  · rintro rfl
    refine ⟨0, 0, WithLp.toLp 2 (Pi.single k (1 : ℝ)), fun m hmk ↦ by simp [hmk], ?_⟩
    simp [toCausalEquations]

/-- Unique structural solution of an invertible `LinearSCM` given exogenous noise `u`. -/
theorem LinearSCM.eq_of_isSolution {M : LinearSCM ι} (hdet : IsUnit (1 - M.coef).det)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X u : Ω → EuclideanSpace ℝ ι} (hsol : M.toCausalEquations.IsSolution P X u) :
    X =ᵐ[P] fun ω ↦ (1 - M.coef)⁻¹.toEuclideanLin (M.shift + u ω) := by
  filter_upwards [hsol] with ω hω
  have h1 : (1 - M.coef).toEuclideanLin (X ω) = M.shift + u ω := by
    have heq : X ω = M.coef.toEuclideanLin (X ω) + M.shift + u ω := hω
    have hsub : (1 - M.coef).toEuclideanLin (X ω) = X ω - M.coef.toEuclideanLin (X ω) := by
      ext i; simp [Matrix.toLpLin_apply]
    rw [hsub]; nth_rw 1 [heq]; abel
  calc X ω = ((1 - M.coef)⁻¹ * (1 - M.coef)).toEuclideanLin (X ω) := by
        rw [Matrix.nonsing_inv_mul _ hdet]; simp
    _ = (1 - M.coef)⁻¹.toEuclideanLin ((1 - M.coef).toEuclideanLin (X ω)) :=
        toEuclideanLin_mul_apply _ _ _
    _ = (1 - M.coef)⁻¹.toEuclideanLin (M.shift + u ω) := by rw [h1]

/-- Closed-form multivariate Gaussian law of the unique solution of an invertible `LinearSCM`
driven by `multivariateGaussian 0 covU`. -/
theorem LinearSCM.hasLaw_gaussian_solution {M : LinearSCM ι} (hdet : IsUnit (1 - M.coef).det)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X u : Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hcov : covU.PosSemidef)
    (hu : HasLaw u (multivariateGaussian 0 covU) P)
    (hsol : M.toCausalEquations.IsSolution P X u) :
    HasLaw X
      (multivariateGaussian ((1 - M.coef)⁻¹.toEuclideanLin M.shift)
        ((1 - M.coef)⁻¹ * covU * ((1 - M.coef)⁻¹)ᵀ)) P := by
  have hXae := M.eq_of_isSolution hdet hsol
  have hmeas_aff : Measurable fun z : EuclideanSpace ℝ ι ↦
      (1 - M.coef)⁻¹.toEuclideanLin z + (1 - M.coef)⁻¹.toEuclideanLin M.shift :=
    ((1 - M.coef)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  have hXmeas : AEMeasurable X P := by
    have haff : AEMeasurable (fun ω ↦
        (1 - M.coef)⁻¹.toEuclideanLin (u ω) + (1 - M.coef)⁻¹.toEuclideanLin M.shift) P :=
      hmeas_aff.comp_aemeasurable hu.aemeasurable
    refine haff.congr ?_
    filter_upwards [hXae] with ω hω
    simpa [map_add, add_comm] using hω.symm
  refine ⟨hXmeas, ?_⟩
  have heq : (fun ω ↦ (1 - M.coef)⁻¹.toEuclideanLin (M.shift + u ω)) =
      (fun z ↦ (1 - M.coef)⁻¹.toEuclideanLin z + (1 - M.coef)⁻¹.toEuclideanLin M.shift) ∘ u := by
    ext ω; simp [map_add, add_comm]
  rw [Measure.map_congr hXae, heq,
    ← AEMeasurable.map_map_of_aemeasurable hmeas_aff.aemeasurable hu.aemeasurable,
    hu.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hcov (1 - M.coef)⁻¹
      ((1 - M.coef)⁻¹.toEuclideanLin M.shift)]
  simp

/-- Integrability and exact expectation `(1 - M.coef)⁻¹ M.shift` of any solution to an invertible
`LinearSCM` driven by centered integrable exogenous noise `u`. -/
theorem LinearSCM.integral_eq_of_isSolution {M : LinearSCM ι} (hdet : IsUnit (1 - M.coef).det)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X u : Ω → EuclideanSpace ℝ ι} (hu_int : Integrable u P) (hu_mean : ∫ ω, u ω ∂P = 0)
    (hsol : M.toCausalEquations.IsSolution P X u) :
    Integrable X P ∧ ∫ ω, X ω ∂P = (1 - M.coef)⁻¹.toEuclideanLin M.shift := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (1 - M.coef)⁻¹.toEuclideanLin.toContinuousLinearMap
  have hXae : X =ᵐ[P] fun ω ↦ L M.shift + L (u ω) := by
    filter_upwards [M.eq_of_isSolution hdet hsol] with ω hω
    simpa [L, map_add] using hω
  have hint : Integrable (fun ω ↦ L M.shift + L (u ω)) P :=
    (integrable_const _).add (L.integrable_comp hu_int)
  refine ⟨hint.congr hXae.symm, ?_⟩
  rw [integral_congr_ae hXae, integral_add (integrable_const _) (L.integrable_comp hu_int),
    integral_const, probReal_univ, one_smul, L.integral_comp_comm hu_int, hu_mean, map_zero,
    add_zero]
  rfl

/-- Integrability and exact expectation `(1 - M.coef)⁻¹ M.shift` of a solution to an invertible
`LinearSCM` driven by centered Gaussian noise `multivariateGaussian 0 covU`. -/
theorem LinearSCM.integral_eq_of_hasLaw_gaussian {M : LinearSCM ι} (hdet : IsUnit (1 - M.coef).det)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X u : Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ}
    (hu : HasLaw u (multivariateGaussian 0 covU) P)
    (hsol : M.toCausalEquations.IsSolution P X u) :
    Integrable X P ∧ ∫ ω, X ω ∂P = (1 - M.coef)⁻¹.toEuclideanLin M.shift :=
  M.integral_eq_of_isSolution hdet (hu.integrable IsGaussian.integrable_id)
    (hu.integral_eq.trans integral_id_multivariateGaussian) hsol

/-- Exact causal effect `scmCausalEffect P X₁ X₂` between solutions of two invertible `LinearSCM`s
driven by centered integrable exogenous vectors. -/
theorem scmCausalEffect_linearSCM {M₁ M₂ : LinearSCM ι}
    (hdet₁ : IsUnit (1 - M₁.coef).det) (hdet₂ : IsUnit (1 - M₂.coef).det)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ u₁ X₂ u₂ : Ω → EuclideanSpace ℝ ι}
    (hu₁_int : Integrable u₁ P) (hu₁_mean : ∫ ω, u₁ ω ∂P = 0)
    (hsol₁ : M₁.toCausalEquations.IsSolution P X₁ u₁)
    (hu₂_int : Integrable u₂ P) (hu₂_mean : ∫ ω, u₂ ω ∂P = 0)
    (hsol₂ : M₂.toCausalEquations.IsSolution P X₂ u₂) :
    scmCausalEffect P X₁ X₂ =
      (1 - M₁.coef)⁻¹.toEuclideanLin M₁.shift - (1 - M₂.coef)⁻¹.toEuclideanLin M₂.shift := by
  obtain ⟨hX₁, hI₁⟩ := M₁.integral_eq_of_isSolution hdet₁ hu₁_int hu₁_mean hsol₁
  obtain ⟨hX₂, hI₂⟩ := M₂.integral_eq_of_isSolution hdet₂ hu₂_int hu₂_mean hsol₂
  rw [scmCausalEffect_eq_sub_of_integrable hX₁ hX₂, hI₁, hI₂]

end SCM

/-! ### 3. Discrete-Time Stochastic Processes, White Noise, and Difference Equations -/

section Processes

variable {ι κ : Type*} [Fintype ι]

/-- Centered second-order vector white noise with constant covariance matrix `covE` and
vanishing cross-time covariances. -/
def IsVecWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (ε : ℤ → Ω → EuclideanSpace ℝ ι)
    (covE : Matrix ι ι ℝ) (P : Measure Ω) : Prop :=
  (∀ t : ℤ, MemLp (ε t) 2 P) ∧
    (∀ t : ℤ, ∫ ω, ε t ω ∂P = 0) ∧
    (∀ t : ℤ, TauCeti.covMatrix (P.map (ε t)) = covE) ∧
    (∀ t s : ℤ, t ≠ s → ∀ i j : ι, cov[fun ω ↦ ε t ω i, fun ω ↦ ε s ω j; P] = 0)

/-- Strictly i.i.d. centered square-integrable vector white noise with covariance `covE`. -/
def IsIIDWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (ε : ℤ → Ω → EuclideanSpace ℝ ι)
    (covE : Matrix ι ι ℝ) (P : Measure Ω) : Prop :=
  iIndepFun ε P ∧
    (∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P) ∧
    MemLp (ε 0) 2 P ∧
    ∫ ω, ε 0 ω ∂P = 0 ∧
    TauCeti.covMatrix (P.map (ε 0)) = covE

/-- Every i.i.d. centered `L²` innovation sequence is a vector white noise. -/
theorem IsIIDWhiteNoise.isVecWhiteNoise {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℤ → Ω → EuclideanSpace ℝ ι} {covE : Matrix ι ι ℝ} {P : Measure Ω}
    (hε : IsIIDWhiteNoise ε covE P) : IsVecWhiteNoise ε covE P := by
  rcases hε with ⟨hind, hident, hL2, hmean0, hcov0⟩
  have hmem (t : ℤ) : MemLp (ε t) 2 P := (hident t).memLp_iff.mpr hL2
  refine ⟨hmem, fun t ↦ ?_, fun t ↦ ?_, fun t s hts i j ↦ ?_⟩
  · rw [(hident t).integral_eq, hmean0]
  · rw [(hident t).map_eq, hcov0]
  · have hpi : Measurable (fun z : EuclideanSpace ℝ ι ↦ z i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    have hpj : Measurable (fun z : EuclideanSpace ℝ ι ↦ z j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    have hind_ij : IndepFun (fun ω ↦ ε t ω i) (fun ω ↦ ε s ω j) P :=
      (hind.indepFun hts).comp hpi hpj
    have hmi : MemLp (fun ω ↦ ε t ω i) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hmem t)
    have hmj : MemLp (fun ω ↦ ε s ω j) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hmem s)
    exact hind_ij.covariance_eq_zero hmi hmj

/-- First-order Markovian stochastic difference equation `X_t = f(X_{t-1}) + g(X_{t-1}) ⊙ ε_t`
on `EuclideanSpace ℝ ι`. -/
@[ext]
structure MarkovSDE (ι : Type*) where
  /-- Deterministic drift mechanism `f`. -/
  drift : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι
  /-- Multiplicative diffusion weight `g`. -/
  diffusion : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι

/-- Finite-lag `p`-th order stochastic difference equation
`X_t = f(X_{t-1}, ..., X_{t-p}) + g(X_{t-1}, ..., X_{t-p}) ⊙ ε_t`. -/
@[ext]
structure FinSDE (ι : Type*) (p : ℕ) where
  /-- Deterministic lag mechanism `f`. -/
  drift : (Fin p → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι
  /-- Multiplicative lag diffusion `g`. -/
  diffusion : (Fin p → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι

/-- Sample-path solution of a finite-lag SDE driven by white noise `ε`. -/
def FinSDE.IsSolution {p : ℕ} (D : FinSDE ι p) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X ε : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℤ, ∀ᵐ ω ∂P,
    X t ω = D.drift (fun k : Fin p ↦ X (t - ((k : ℕ) + 1 : ℤ)) ω) +
      D.diffusion (fun k : Fin p ↦ X (t - ((k : ℕ) + 1 : ℤ)) ω) ⊙ ε t ω

/-- Directed causal dependency graph `G_D` of a finite-lag SDE (Section 2.2): an arc `(i, j)` is
present iff perturbing coordinate `i` at some lag `k` alters either `drift` or `diffusion` at `j`.
-/
def FinSDE.causalGraph {p : ℕ} (D : FinSDE ι p) : Digraph ι where
  Adj i j :=
    ∃ (hist₁ hist₂ : Fin p → EuclideanSpace ℝ ι),
      (∃ k₀ : Fin p, ∀ k : Fin p, ∀ m : ι, (k ≠ k₀ ∨ m ≠ i) → hist₂ k m = hist₁ k m) ∧
        (D.drift hist₂ j ≠ D.drift hist₁ j ∨ D.diffusion hist₂ j ≠ D.diffusion hist₁ j)

omit [Fintype ι] in
lemma FinSDE.causalGraph_adj {p : ℕ} (D : FinSDE ι p) (i j : ι) :
    D.causalGraph.Adj i j ↔
      ∃ (hist₁ hist₂ : Fin p → EuclideanSpace ℝ ι),
        (∃ k₀ : Fin p, ∀ k : Fin p, ∀ m : ι, (k ≠ k₀ ∨ m ≠ i) → hist₂ k m = hist₁ k m) ∧
          (D.drift hist₂ j ≠ D.drift hist₁ j ∨ D.diffusion hist₂ j ≠ D.diffusion hist₁ j) :=
  Iff.rfl

/-- First-order Markovian random difference equation `X_t(ω) = step(X_{t-1}(ω), ε(ω))`
(Appendix A.1). -/
@[ext]
structure MarkovRDE (ι κ : Type*) where
  /-- Deterministic update rule `(x_{t-1}, e) ↦ x_t`. -/
  step : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι

/-- Pathwise / almost-sure solution of a `MarkovRDE` starting from `t ≥ 1` (Equation `(16)`). -/
def MarkovRDE.IsSolution (R : MarkovRDE ι κ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (ε : Ω → EuclideanSpace ℝ κ) : Prop :=
  ∀ t : ℕ, ∀ᵐ ω ∂P, X (t + 1) ω = R.step (X t ω) (ε ω)

/-- Arbitrary-memory random difference equation `X_t(ω) = f(X_{< t}(ω), ε(ω))`. -/
@[ext]
structure RandomDiffEq (ι κ : Type*) where
  /-- Transition map taking `(past : ℕ → ℝ^d, ε)` to the new state. -/
  step : (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι

end Processes

/-! ### 4. Vector Autoregressive Models, Causal Effect over Time, T-Transform, Interventions -/

section VAR

variable {ι : Type*}

/-- Vector autoregressive model `VAR(p)` (Equations `(3)`–`(4)`):
`X_t = intercept + ∑_{k=1}^p lag_k X_{t-k} + u_t`. -/
@[ext]
structure VectorAR (ι : Type*) (p : ℕ) where
  /-- Deterministic intercept vector `ν`. -/
  intercept : EuclideanSpace ℝ ι
  /-- Autoregressive lag matrices `A_1, ..., A_p` (`lag k` represents `A_{k+1}`). -/
  lag : Fin p → Matrix ι ι ℝ

/-- Directed causal graph `G_D` of a `VAR(p)` model: `(i, j)` is an edge iff `∃ k, A_k j i ≠ 0`
(so `X_{t-k}^{(i)}` enters the equation of `X_t^{(j)}`). -/
def VectorAR.causalGraph {p : ℕ} (V : VectorAR ι p) : Digraph ι where
  Adj i j := ∃ k : Fin p, V.lag k j i ≠ 0

@[simp] lemma VectorAR.causalGraph_adj {p : ℕ} (V : VectorAR ι p) (i j : ι) :
    V.causalGraph.Adj i j ↔ ∃ k : Fin p, V.lag k j i ≠ 0 := Iff.rfl

section VAROps

variable [Fintype ι] [DecidableEq ι]

/-- Cast a `VectorAR` model as a `FinSDE` with `g ≡ 1`. -/
def VectorAR.toFinSDE {p : ℕ} (V : VectorAR ι p) : FinSDE ι p where
  drift hist := V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (hist k)
  diffusion _ := onesVec ι

lemma VectorAR.toFinSDE_drift {p : ℕ} (V : VectorAR ι p)
    (hist : Fin p → EuclideanSpace ℝ ι) :
    V.toFinSDE.drift hist = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (hist k) :=
  rfl

lemma VectorAR.toFinSDE_diffusion {p : ℕ} (V : VectorAR ι p)
    (hist : Fin p → EuclideanSpace ℝ ι) :
    V.toFinSDE.diffusion hist = onesVec ι := rfl

/-- Process `X` solves `VAR(p)` driven by `u` under `P`. -/
def VectorAR.IsSolution {p : ℕ} (V : VectorAR ι p) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X u : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℤ, ∀ᵐ ω ∂P,
    X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
      u t ω

theorem VectorAR.isSolution_iff_toFinSDE {p : ℕ} (V : VectorAR ι p) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X u : ℤ → Ω → EuclideanSpace ℝ ι} :
    V.IsSolution P X u ↔ V.toFinSDE.IsSolution P X u := by
  simp [VectorAR.IsSolution, FinSDE.IsSolution, VectorAR.toFinSDE]

/-- The `FinSDE` causal dependency graph of `V.toFinSDE` equals `V.causalGraph`. -/
theorem VectorAR.toFinSDE_causalGraph_eq {p : ℕ} (V : VectorAR ι p) :
    V.toFinSDE.causalGraph = V.causalGraph := by
  ext i j
  simp only [FinSDE.causalGraph, VectorAR.causalGraph_adj, VectorAR.toFinSDE, ne_eq,
    not_true_eq_false, or_false]
  constructor
  · rintro ⟨h₁, h₂, ⟨k₀, hagree⟩, hne⟩
    by_contra hzero
    push Not at hzero
    apply hne
    simp only [PiLp.add_apply]
    congr 1
    simp only [Finset.sum_apply, WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hkm : k = k₀ ∧ m = i
    · rcases hkm with ⟨rfl, rfl⟩; simp [hzero k]
    · have hkm' : k ≠ k₀ ∨ m ≠ i := not_and_or.mp hkm
      rw [hagree k m hkm']
  · rintro ⟨k₀, hk₀⟩
    refine ⟨fun _ ↦ 0,
      fun k ↦ if k = k₀ then WithLp.toLp 2 (Pi.single i (1 : ℝ)) else 0, ⟨k₀, ?_⟩, ?_⟩
    · intro k m hkm
      rcases hkm with hk | hm
      · simp [hk]
      · by_cases hk : k = k₀
        · subst hk; simp [hm]
        · simp [hk]
    · intro heq
      dsimp only at heq
      have hsub :
          (V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin
            (if k = k₀ then WithLp.toLp 2 (Pi.single i (1 : ℝ)) else 0)) j -
          (V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (0 : EuclideanSpace ℝ ι)) j =
          V.lag k₀ j i := by
        have hzero : (∑ k : Fin p, (V.lag k).toEuclideanLin (0 : EuclideanSpace ℝ ι)) = 0 := by
          simp
        rw [hzero, add_zero]
        simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, add_sub_cancel_left]
        rw [Finset.sum_eq_single k₀]
        · simp only [↓reduceIte, WithLp.ofLp_toLp, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ]
        · intro k _ hk; simp only [hk, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
      rw [heq, sub_self] at hsub
      exact hk₀ hsub.symm

end VAROps

/-- Structural VAR model `A₀ X_t = ν̂ + ∑ Â_k X_{t-k} + ε_t` with invertible `A₀`. -/
@[ext]
structure StructuralVAR (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) where
  /-- Contemporaneous structural matrix `Â₀` (typically triangular). -/
  a0 : Matrix ι ι ℝ
  /-- Invertibility of `Â₀`. -/
  a0_det_isUnit : IsUnit a0.det
  /-- Structural intercept `Â₀ ν`. -/
  interceptHat : EuclideanSpace ℝ ι
  /-- Structural lag matrices `Â_k = Â₀ A_k`. -/
  lagHat : Fin p → Matrix ι ι ℝ

variable [Fintype ι] [DecidableEq ι]

/-- Reduced-form `VAR(p)` associated with an `SVAR(p)` via `A_k = A₀⁻¹ Â_k` (Section 2.3). -/
def StructuralVAR.toVectorAR {p : ℕ} (S : StructuralVAR ι p) : VectorAR ι p where
  intercept := S.a0⁻¹.toEuclideanLin S.interceptHat
  lag k := S.a0⁻¹ * S.lagHat k

/-- A process solves `StructuralVAR` iff it solves the reduced-form `VectorAR` driven by
`u_t = A₀⁻¹ ε_t` (`02-preliminaries.tex`, Section 2.3). -/
theorem StructuralVAR.isSolution_iff_toVectorAR {p : ℕ} (S : StructuralVAR ι p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ε : ℤ → Ω → EuclideanSpace ℝ ι} :
    (∀ t : ℤ, ∀ᵐ ω ∂P,
      S.a0.toEuclideanLin (X t ω) =
        S.interceptHat +
          ∑ k : Fin p, (S.lagHat k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) + ε t ω) ↔
      S.toVectorAR.IsSolution P X (fun t ω ↦ S.a0⁻¹.toEuclideanLin (ε t ω)) := by
  refine forall_congr' fun t ↦ eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  have hL : S.a0⁻¹ * S.a0 = 1 := Matrix.nonsing_inv_mul _ S.a0_det_isUnit
  have hR : S.a0 * S.a0⁻¹ = 1 := Matrix.mul_nonsing_inv _ S.a0_det_isUnit
  have apply_inv (x y : EuclideanSpace ℝ ι) :
      S.a0.toEuclideanLin x = y ↔ x = S.a0⁻¹.toEuclideanLin y := by
    constructor
    · intro h
      calc x = (1 : Matrix ι ι ℝ).toEuclideanLin x := by simp
        _ = (S.a0⁻¹ * S.a0).toEuclideanLin x := by rw [hL]
        _ = S.a0⁻¹.toEuclideanLin (S.a0.toEuclideanLin x) := toEuclideanLin_mul_apply _ _ _
        _ = S.a0⁻¹.toEuclideanLin y := by rw [h]
    · intro h
      calc S.a0.toEuclideanLin x = S.a0.toEuclideanLin (S.a0⁻¹.toEuclideanLin y) := by rw [h]
        _ = (S.a0 * S.a0⁻¹).toEuclideanLin y := (toEuclideanLin_mul_apply _ _ _).symm
        _ = y := by rw [hR]; simp
  rw [apply_inv]
  simp only [StructuralVAR.toVectorAR, map_add, map_sum]
  simp only [← toEuclideanLin_mul_apply]

end VAR

section CausalQueries

variable {ι : Type*}

/-- Time-indexed causal effect `CE^I_t = E[X^I_t - X_t | mPast]` (Definition 1, Equation `(5)`),
where `mPast` is the sub-σ-algebra generated by the pre-intervention trajectory `X_{< t_I}`. -/
def timeCausalEffect [Fintype ι] {Ω : Type*} (mPast : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure[mΩ] Ω) (X_I X : ℤ → Ω → EuclideanSpace ℝ ι)
    (t : ℤ) : Ω → EuclideanSpace ℝ ι :=
  P[fun ω ↦ X_I t ω - X t ω | mPast]

/-- Prior to intervention time `t_I`, when `X_I t = X t` almost surely, `CE^I_t = 0` a.s. -/
theorem timeCausalEffect_eq_zero_of_lt [Fintype ι] {Ω : Type*} (mPast : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure[mΩ] Ω)
    {X_I X : ℤ → Ω → EuclideanSpace ℝ ι} {t t_I : ℤ} (ht : t < t_I)
    (hpre : ∀ s < t_I, X_I s =ᵐ[P] X s) :
    timeCausalEffect mPast P X_I X t =ᵐ[P] 0 := by
  have h0 : (fun ω ↦ X_I t ω - X t ω) =ᵐ[P] 0 := by
    filter_upwards [hpre t ht] with ω hω; simp [hω]
  rw [timeCausalEffect]
  exact (condExp_congr_ae h0).trans (EventuallyEq.of_eq condExp_zero)

/-- Long-run normalized mean transformation `T(X)_t = μ + (√t)⁻¹ ∑_{i=1}^t (X_i - μ)`
(Equation `(6)`). -/
def tTransform {Ω : Type*} (μ : EuclideanSpace ℝ ι) (X : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℕ)
    (ω : Ω) : EuclideanSpace ℝ ι :=
  μ + (Real.sqrt (t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (X i ω - μ)

lemma tTransform_def {Ω : Type*} (μ : EuclideanSpace ℝ ι) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) :
    tTransform μ X t =
      fun ω ↦ μ + (Real.sqrt (t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (X i ω - μ) := rfl

@[simp] lemma tTransform_apply {Ω : Type*} (μ : EuclideanSpace ℝ ι)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) :
    tTransform μ X t ω =
      μ + (Real.sqrt (t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (X i ω - μ) := rfl

/-- The `T`-transformation preserves expectation: `E[T(X)_t] = μ` whenever every `X_i` is
integrable with mean `μ`. -/
theorem integral_tTransform_eq [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ : EuclideanSpace ℝ ι) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (hint : ∀ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), Integrable (X i) P)
    (hmean : ∀ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), ∫ ω, X i ω ∂P = μ) :
    ∫ ω, tTransform μ X t ω ∂P = μ := by
  have hsub (i : ℤ) (hi : i ∈ Finset.Icc (1 : ℤ) (t : ℤ)) :
      Integrable (fun ω ↦ X i ω - μ) P := (hint i hi).sub (integrable_const μ)
  have hsum : Integrable (fun ω ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (X i ω - μ)) P :=
    integrable_finsetSum _ hsub
  simp only [tTransform_def]
  rw [integral_add (f := fun _ ↦ μ)
    (g := fun ω ↦ (Real.sqrt (t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (X i ω - μ))
    (integrable_const μ) (hsum.smul (Real.sqrt (t : ℝ))⁻¹),
    integral_const, probReal_univ, one_smul, integral_smul, integral_finsetSum _ hsub]
  have hz : ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), ∫ ω, X i ω - μ ∂P = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_sub (hint i hi) (integrable_const μ), integral_const, probReal_univ, one_smul,
      hmean i hi, sub_self]
  rw [hz, smul_zero, add_zero]

end CausalQueries

section Interventions

variable {ι : Type*}

/-- Additive intervention `I_a` starting at `t_I` with constant shift vector `F`
(Equation `(12)`). -/
@[ext]
structure AdditiveIntervention (ι : Type*) where
  /-- Time `t_I` at which the additive shift turns on. -/
  startTime : ℤ
  /-- Constant shift vector `F`. -/
  force : EuclideanSpace ℝ ι

/-- Intervened `VAR(p)` equation under an additive intervention `I_a`. -/
def AdditiveIntervention.IsIntervenedSolution [Fintype ι] [DecidableEq ι] {p : ℕ}
    (I : AdditiveIntervention ι) (V : VectorAR ι p) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X u : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℤ, ∀ᵐ ω ∂P,
    X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
      u t ω + (if I.startTime ≤ t then I.force else 0)

/-- Forcing intervention `I_f` starting at `t_I` with nonnegative attraction weights `F` and target
state `x̂` (Equation `(13)`). -/
@[ext]
structure ForcingIntervention (ι : Type*) where
  /-- Time `t_I` at which forcing turns on. -/
  startTime : ℤ
  /-- Attraction weights `F` (`0 ≤ F i` for all `i`). -/
  force : EuclideanSpace ℝ ι
  /-- Target equilibrium vector `x̂`. -/
  target : EuclideanSpace ℝ ι
  /-- Componentwise nonnegativity of attraction weights. -/
  force_nonneg : ∀ i, 0 ≤ force i

variable [DecidableEq ι]

/-- Diagonal matrix `I + F_diag` appearing on the left-hand side after rearranging forcing. -/
def ForcingIntervention.diagScale (I : ForcingIntervention ι) : Matrix ι ι ℝ :=
  1 + Matrix.diagonal I.force.ofLp

lemma ForcingIntervention.diagScale_apply (I : ForcingIntervention ι) (i j : ι) :
    I.diagScale i j = if i = j then 1 + I.force i else 0 := by
  simp only [diagScale, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

variable [Fintype ι]

/-- Intervened `VAR(p)` equation under a forcing intervention `I_f`. -/
def ForcingIntervention.IsIntervenedSolution {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X u : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℤ, ∀ᵐ ω ∂P,
    X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
      u t ω + (if I.startTime ≤ t then I.force ⊙ (I.target - X t ω) else 0)

/-- `1 + F_diag` is always invertible when `F ≥ 0`. -/
theorem ForcingIntervention.isUnit_det_diagScale (I : ForcingIntervention ι) :
    IsUnit I.diagScale.det := by
  have hdiag : I.diagScale = Matrix.diagonal fun i ↦ 1 + I.force i := by
    ext i j; simp only [diagScale_apply, Matrix.diagonal_apply]
  rw [hdiag, Matrix.det_diagonal]
  refine Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  linarith [I.force_nonneg i]

/-- Exact inverse of `1 + F_diag` is diagonal with entries `(1 + F i)⁻¹`. -/
theorem ForcingIntervention.diagScale_inv_eq (I : ForcingIntervention ι) :
    I.diagScale⁻¹ = Matrix.diagonal fun i ↦ (1 + I.force i)⁻¹ := by
  have hdiag : I.diagScale = Matrix.diagonal fun i ↦ 1 + I.force i := by
    ext i j; simp only [diagScale_apply, Matrix.diagonal_apply]
  refine Matrix.inv_eq_right_inv ?_
  rw [hdiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i
  have hpos : 0 < 1 + I.force i := by linarith [I.force_nonneg i]
  exact mul_inv_cancel₀ hpos.ne'

/-- Equivalent reduced `VectorAR` representing the post-intervention dynamics for `t ≥ t_I`
(Equation `(28)`). -/
def ForcingIntervention.toIntervenedVAR {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p) :
    VectorAR ι p where
  intercept := I.diagScale⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target)
  lag k := I.diagScale⁻¹ * V.lag k

lemma ForcingIntervention.toIntervenedVAR_intercept {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) :
    (I.toIntervenedVAR V).intercept =
      I.diagScale⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target) := rfl

lemma ForcingIntervention.toIntervenedVAR_lag {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) (k : Fin p) :
    (I.toIntervenedVAR V).lag k = I.diagScale⁻¹ * V.lag k := rfl

end Interventions

end Papers.arxiv_2410_10502
