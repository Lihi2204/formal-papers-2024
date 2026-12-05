module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Mielnik, Jesús Fuentes, "Conceptual
   Problems in Quantum Squeezing", arXiv:2406.06529 (v1), https://arxiv.org/abs/2406.06529v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.InverseHill
public import PaperLib.Analysis.UnboundedOperator.HeisenbergAlgebra
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Floquet Classification and Symmetric-Interval Toeplitz Obstruction

Formalization of Section 3 and the symmetric-interval Toeplitz obstruction of Section 4 of Bogdan
Mielnik and Jesús Fuentes, *Conceptual Problems in Quantum Squeezing* (`arXiv:2406.06529v1`,
`manuscript.tex`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06529.hillMonodromy`, `Papers.arxiv_2406_06529.hillDiscriminantOf`,
  `Papers.arxiv_2406_06529.trace_hillMonodromy_eq`,
  `Papers.arxiv_2406_06529.det_hillMonodromy`: periodic Hill monodromy matrices, unimodularity,
  and basepoint-independent discriminant `Γ`.
* `Papers.arxiv_2406_06529.FloquetRegime`, `Papers.arxiv_2406_06529.floquetRegime`,
  `Papers.arxiv_2406_06529.floquetAngle`, `Papers.arxiv_2406_06529.floquetHyperbolicParam`,
  `Papers.arxiv_2406_06529.floquetHyperbolicSign`: Class I / II / III trichotomy (`|Γ| < 2`,
  `|Γ| = 2`, `2 < |Γ|`), unit-circle eigenvalues `exp (±iσ)` (`σ = arccos (Γ / 2) ∈ (0, π)`),
  periodic and antiperiodic threshold equivalences, hyperbolic eigenvalues `± exp (±σ)`
  (`σ = arcosh (|Γ| / 2) > 0`), and `lct1DLIE` canonical observable conjugation.
* `Papers.arxiv_2406_06529.isToeplitz_linearPropagator_of_symm`,
  `Papers.arxiv_2406_06529.symmetric_interval_no_pure_squeezing`: symmetric-interval Toeplitz
  symmetry and no-go theorem for nontrivial pure `q`–`p` squeezing.

## Source correspondence

* `manuscript.tex` (`arXiv:2406.06529v1`), Section 3
  (`\label{sec:optics}`, lines 115–131) and Section 4 (`\label{sec:mathieu}`, line 142).

## Formalization Notes

* In Section 3 item I (`manuscript.tex:123`), for `|Γ| < 2` the Floquet angle `σ = arccos (Γ / 2)`
  ranges over `(0, π)` rather than `(0, π / 2)` (with `π / 2 ≤ σ < π` whenever `-2 < Γ ≤ 0`).
* In Section 3 item III (`manuscript.tex:127`), for `|Γ| > 2` the real reciprocal eigenvalues are
  `sgn(Γ) * exp (±σ)` (`σ = arcosh (|Γ| / 2) > 0`), which are negative (`-exp (±σ) < 0`) whenever
  `Γ < -2`.
-/

public section

namespace Papers.arxiv_2406_06529

open Set Matrix MeasureTheory Polynomial TauCeti ODE
open scoped MatrixGroups Matrix.Norms.Operator Topology SchwartzMap

/-! ### 1. Periodic Hill Monodromy and Basepoint-Independent Discriminant -/

section Monodromy

/-- The single-period Hill monodromy matrix `u(τ₀ + T, τ₀)` for the second-order equation
`q'' + β(τ) q = 0`, anchored at base time `τ₀`. -/
noncomputable def hillMonodromy (β : ℝ → ℝ) (T τ₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  monodromyOp (Matrix.hillCompanionMatrix β) T τ₀

/-- Unfolded propagator formula for `hillMonodromy`. -/
theorem hillMonodromy_def (β : ℝ → ℝ) (T τ₀ : ℝ) :
    hillMonodromy β T τ₀ = monodromyOp (Matrix.hillCompanionMatrix β) T τ₀ := by rfl

/-- At base time `τ₀ = 0`, `hillMonodromy` reduces to `dysonSeriesLeft`. -/
@[simp, grind =] theorem hillMonodromy_zero_right (β : ℝ → ℝ) (T : ℝ) :
    hillMonodromy β T 0 = dysonSeriesLeft (Matrix.hillCompanionMatrix β) T := by
  rw [hillMonodromy_def, monodromyOp_zero_right]

/-- Over zero period `T = 0`, `hillMonodromy` of a continuous potential is the identity. -/
@[simp, grind =] theorem hillMonodromy_zero_left {β : ℝ → ℝ} (hβ : Continuous β) (τ₀ : ℝ) :
    hillMonodromy β 0 τ₀ = 1 := by
  rw [hillMonodromy_def, monodromyOp_zero_left (Matrix.continuous_hillCompanionMatrix hβ) τ₀]

/-- Hill's discriminant `Γ(β, T) = Tr u(T, 0)` of a potential `β` over period `T`. -/
noncomputable def hillDiscriminantOf (β : ℝ → ℝ) (T : ℝ) : ℝ :=
  hillDiscriminant (Matrix.hillCompanionMatrix β) T

/-- Unfolded trace formula for `hillDiscriminantOf`. -/
theorem hillDiscriminantOf_def (β : ℝ → ℝ) (T : ℝ) :
    hillDiscriminantOf β T = hillDiscriminant (Matrix.hillCompanionMatrix β) T := by rfl

/-- At `T = 0`, Hill's discriminant equals `2`. -/
@[simp, grind =] theorem hillDiscriminantOf_zero (β : ℝ → ℝ) : hillDiscriminantOf β 0 = 2 := by
  rw [hillDiscriminantOf_def, hillDiscriminant_zero]

/-- Basepoint independence of `Γ`: `(hillMonodromy β T τ₀).trace = hillDiscriminantOf β T` for
every base time `τ₀ : ℝ`. -/
theorem trace_hillMonodromy_eq {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) (τ₀ : ℝ) :
    (hillMonodromy β T τ₀).trace = hillDiscriminantOf β T := by
  rw [hillMonodromy_def, hillDiscriminantOf_def, hillDiscriminant_def]
  exact trace_monodromyOp_eq (Matrix.continuous_hillCompanionMatrix hβ)
    (Matrix.periodic_hillCompanionMatrix hper) τ₀

/-- Unimodularity of `hillMonodromy`: `(hillMonodromy β T τ₀).det = 1` for every continuous
potential `β`. -/
theorem det_hillMonodromy {β : ℝ → ℝ} (hβ : Continuous β) (T τ₀ : ℝ) :
    (hillMonodromy β T τ₀).det = 1 := by
  rw [hillMonodromy_def, monodromyOp_def,
    det_linearPropagator_matrix (Matrix.continuous_hillCompanionMatrix hβ)]
  simp

/-- Canonical `SL(2, ℝ)` lift of `hillMonodromy β T τ₀` for a continuous potential `β`. -/
noncomputable def hillMonodromySL (β : ℝ → ℝ) (hβ : Continuous β) (T τ₀ : ℝ) : SL(2, ℝ) :=
  ⟨hillMonodromy β T τ₀, det_hillMonodromy hβ T τ₀⟩

/-- Underlying matrix of `hillMonodromySL`. -/
@[simp, grind =] theorem coe_hillMonodromySL (β : ℝ → ℝ) (hβ : Continuous β) (T τ₀ : ℝ) :
    (hillMonodromySL β hβ T τ₀ : Matrix (Fin 2) (Fin 2) ℝ) = hillMonodromy β T τ₀ := by rfl

/-- Basepoint conjugacy of `hillMonodromy` for continuous `T`-periodic potentials. -/
theorem hillMonodromy_conj {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) (τ₀ : ℝ) :
    hillMonodromy β T τ₀ =
      linearPropagator (Matrix.hillCompanionMatrix β) τ₀ 0 * hillMonodromy β T 0 *
        linearPropagator (Matrix.hillCompanionMatrix β) 0 τ₀ := by
  rw [hillMonodromy_def, hillMonodromy_def]
  exact monodromyOp_conj (Matrix.continuous_hillCompanionMatrix hβ)
    (Matrix.periodic_hillCompanionMatrix hper) τ₀

/-- Iterated-period power law for `hillMonodromy`. -/
theorem hillMonodromy_natCast_mul {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) (k : ℕ) (τ₀ : ℝ) :
    hillMonodromy β (k * T) τ₀ = hillMonodromy β T τ₀ ^ k := by
  rw [hillMonodromy_def, hillMonodromy_def]
  exact monodromyOp_natCast_mul (Matrix.continuous_hillCompanionMatrix hβ)
    (Matrix.periodic_hillCompanionMatrix hper) k τ₀

/-- Characteristic polynomial of the Hill monodromy matrix: `X² - Γ X + 1`. -/
theorem charpoly_hillMonodromy_eq {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) (τ₀ : ℝ) :
    (hillMonodromy β T τ₀).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (hillDiscriminantOf β T) * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, det_hillMonodromy hβ T τ₀, trace_hillMonodromy_eq hβ hper τ₀,
    map_one]

/-- Cayley–Hamilton identity for the Hill monodromy matrix: `M² - Γ • M + 1 = 0`. -/
theorem sq_hillMonodromy_sub_smul_add_one {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) (τ₀ : ℝ) :
    hillMonodromy β T τ₀ ^ 2 - hillDiscriminantOf β T • hillMonodromy β T τ₀ + 1 = 0 := by
  rw [Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two, det_hillMonodromy hβ T τ₀,
    trace_hillMonodromy_eq hβ hper τ₀, one_smul]
  abel

private lemma hasDerivAt_hill_pi {β q p : ℝ → ℝ}
    (hq : ∀ τ, HasDerivAt q (p τ) τ) (hp : ∀ τ, HasDerivAt p (-β τ * q τ) τ) (τ : ℝ) :
    HasDerivAt (fun s ↦ ![q s, p s]) (Matrix.hillCompanionMatrix β τ *ᵥ ![q τ, p τ]) τ := by
  refine hasDerivAt_pi.2 fun i ↦ ?_
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hq τ
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hp τ

/-- Any solution `(q, p)` of `q' = p`, `p' = -β q` evolves over one period `[τ₀, τ₀ + T]` by the
monodromy matrix `hillMonodromy β T τ₀`. -/
theorem eq_hillMonodromy_mulVec_of_hasDerivAt {β q p : ℝ → ℝ} (hβ : Continuous β)
    (hq : ∀ τ, HasDerivAt q (p τ) τ) (hp : ∀ τ, HasDerivAt p (-β τ * q τ) τ) (T τ₀ : ℝ) :
    ![q (τ₀ + T), p (τ₀ + T)] = hillMonodromy β T τ₀ *ᵥ ![q τ₀, p τ₀] := by
  have hA := Matrix.continuous_hillCompanionMatrix hβ
  let x : ℝ → Fin 2 → ℝ := fun τ ↦ ![q τ, p τ]
  have hx : ∀ τ, HasDerivAt x (Matrix.hillCompanionMatrix β τ *ᵥ x τ) τ :=
    hasDerivAt_hill_pi hq hp
  have h0 := eq_dysonSeriesLeft_mulVec hA hx (τ₀ + T)
  have h1 := eq_dysonSeriesLeft_mulVec hA hx τ₀
  have hswap : linearPropagator (Matrix.hillCompanionMatrix β) (τ₀ + T) τ₀ *
      dysonSeriesLeft (Matrix.hillCompanionMatrix β) τ₀ =
      dysonSeriesLeft (Matrix.hillCompanionMatrix β) (τ₀ + T) := by
    rw [← linearPropagator_zero_right (Matrix.hillCompanionMatrix β) τ₀,
      ← linearPropagator_zero_right (Matrix.hillCompanionMatrix β) (τ₀ + T),
      linearPropagator_mul_linearPropagator hA]
  calc x (τ₀ + T) = dysonSeriesLeft (Matrix.hillCompanionMatrix β) (τ₀ + T) *ᵥ x 0 := h0
    _ = (hillMonodromy β T τ₀ * dysonSeriesLeft (Matrix.hillCompanionMatrix β) τ₀) *ᵥ x 0 := by
        rw [hillMonodromy_def, monodromyOp_def, hswap]
    _ = hillMonodromy β T τ₀ *ᵥ (dysonSeriesLeft (Matrix.hillCompanionMatrix β) τ₀ *ᵥ x 0) := by
        rw [Matrix.mulVec_mulVec]
    _ = hillMonodromy β T τ₀ *ᵥ x τ₀ := by rw [← h1]

/-- The propagator trajectory `τ ↦ linearPropagator (hillCompanionMatrix β) τ τ₀ *ᵥ ![q₀, p₀]`
solves `q' = p`, `p' = -β q` with initial state `(q₀, p₀)` at `τ₀`. -/
theorem hasDerivAt_hillCompanionMatrix_mulVec {β : ℝ → ℝ} (hβ : Continuous β) (τ₀ q₀ p₀ : ℝ) :
    let z : ℝ → Fin 2 → ℝ :=
      fun τ ↦ linearPropagator (Matrix.hillCompanionMatrix β) τ τ₀ *ᵥ ![q₀, p₀]
    z τ₀ = ![q₀, p₀] ∧
      (∀ τ, HasDerivAt (fun s ↦ z s 0) (z τ 1) τ) ∧
      (∀ τ, HasDerivAt (fun s ↦ z s 1) (-β τ * z τ 0) τ) := by
  intro z
  have hA := Matrix.continuous_hillCompanionMatrix hβ
  have hz₀ : z τ₀ = ![q₀, p₀] := by simp [z, linearPropagator_self hA τ₀]
  have hderiv : ∀ τ, HasDerivAt z (Matrix.hillCompanionMatrix β τ *ᵥ z τ) τ := fun τ ↦ by
    let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] (Fin 2 → ℝ) :=
      ((Matrix.mulVecBilin ℝ ℝ).flip ![q₀, p₀]).toContinuousLinearMap
    refine (L.hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_linearPropagator_left hA τ τ₀)).congr_deriv ?_
    change (Matrix.hillCompanionMatrix β τ *
        linearPropagator (Matrix.hillCompanionMatrix β) τ τ₀) *ᵥ ![q₀, p₀] =
      Matrix.hillCompanionMatrix β τ *ᵥ z τ
    rw [Matrix.mulVec_mulVec]
  refine ⟨hz₀, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_pi.1 (hderiv τ) 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_pi.1 (hderiv τ) 1

end Monodromy

/-! ### 2. Floquet Class I / II / III Trichotomy and Spectral Decomposition -/

section FloquetTrichotomy

/-- The three Floquet stability regimes determined by the Hill discriminant `Γ`:
Class I (`|Γ| < 2`, elliptic/oscillatory), Class II (`|Γ| = 2`, parabolic threshold),
and Class III (`2 < |Γ|`, hyperbolic/squeezing). -/
inductive FloquetRegime
  | classI
  | classII
  | classIII
  deriving DecidableEq, Repr

/-- Classifies a real discriminant `Γ` into Floquet Class I, II, or III. -/
noncomputable def floquetRegime (Γ : ℝ) : FloquetRegime :=
  if |Γ| < 2 then .classI else if |Γ| = 2 then .classII else .classIII

/-- Unfolded conditional definition of `floquetRegime`. -/
theorem floquetRegime_def (Γ : ℝ) :
    floquetRegime Γ = if |Γ| < 2 then .classI else if |Γ| = 2 then .classII else .classIII :=
  by rfl

/-- Characterization of Floquet Class I (`|Γ| < 2`). -/
@[simp, grind =] theorem floquetRegime_eq_classI_iff (Γ : ℝ) :
    floquetRegime Γ = .classI ↔ |Γ| < 2 := by
  rw [floquetRegime_def]; split_ifs with h1 h2 <;> simp [h1]

/-- Characterization of Floquet Class II (`|Γ| = 2`). -/
@[simp, grind =] theorem floquetRegime_eq_classII_iff (Γ : ℝ) :
    floquetRegime Γ = .classII ↔ |Γ| = 2 := by
  rw [floquetRegime_def]; split_ifs with h1 h2
  · simp [ne_of_lt h1]
  · simp [h2]
  · simp [h2]

/-- Characterization of Floquet Class III (`2 < |Γ|`). -/
@[simp, grind =] theorem floquetRegime_eq_classIII_iff (Γ : ℝ) :
    floquetRegime Γ = .classIII ↔ 2 < |Γ| := by
  rw [floquetRegime_def]; split_ifs with h1 h2
  · simp [not_lt.mpr h1.le]
  · simp [h2]
  · simp [lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)]

/-- Exhaustive trichotomy for `floquetRegime`. -/
theorem floquetRegime_trichotomy (Γ : ℝ) :
    floquetRegime Γ = .classI ∨ floquetRegime Γ = .classII ∨ floquetRegime Γ = .classIII := by
  rcases lt_trichotomy |Γ| 2 with h | h | h
  · exact Or.inl ((floquetRegime_eq_classI_iff Γ).mpr h)
  · exact Or.inr (Or.inl ((floquetRegime_eq_classII_iff Γ).mpr h))
  · exact Or.inr (Or.inr ((floquetRegime_eq_classIII_iff Γ).mpr h))

/-- The Floquet regime of `hillMonodromy β T τ₀` depends only on `hillDiscriminantOf β T` and is
independent of the base time `τ₀`. -/
theorem floquetRegime_hillMonodromy {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) (τ₀ : ℝ) :
    floquetRegime (hillMonodromy β T τ₀).trace = floquetRegime (hillDiscriminantOf β T) := by
  rw [trace_hillMonodromy_eq hβ hper τ₀]

private lemma linearIndependent_of_eigenvectors {𝕜 : Type*} [Field 𝕜]
    {M : Matrix (Fin 2) (Fin 2) 𝕜} {μ₁ μ₂ : 𝕜} {v₁ v₂ : Fin 2 → 𝕜}
    (hne : μ₁ ≠ μ₂) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (he₁ : M *ᵥ v₁ = μ₁ • v₁) (he₂ : M *ᵥ v₂ = μ₂ • v₂) :
    LinearIndependent 𝕜 ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hsum : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc
  have hM : M *ᵥ (c 0 • v₁ + c 1 • v₂) = 0 := by rw [hsum, Matrix.mulVec_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, he₁, he₂] at hM
  have hkill0 : (c 0 * (μ₁ - μ₂)) • v₁ = 0 := by
    calc (c 0 * (μ₁ - μ₂)) • v₁
        = (c 0 • (μ₁ • v₁) + c 1 • (μ₂ • v₂)) - μ₂ • (c 0 • v₁ + c 1 • v₂) := by
            simp only [smul_add, smul_smul]; module
      _ = 0 := by rw [hM, hsum, smul_zero, sub_zero]
  have hc0 : c 0 = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp hkill0).resolve_right hv₁)).resolve_right
      (sub_ne_zero.mpr hne)
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_smul, zero_add] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hv₂
  fin_cases i <;> assumption

private lemma det_pair_ne_zero_of_linearIndependent {𝕜 : Type*} [Field 𝕜]
    {r₁ r₂ : Fin 2 → 𝕜} (hLI : LinearIndependent 𝕜 ![r₁, r₂]) :
    r₁ 0 * r₂ 1 - r₁ 1 * r₂ 0 ≠ 0 := by
  intro hdet
  rw [Fintype.linearIndependent_iff] at hLI
  by_cases h0 : r₂ 0 = 0 ∧ r₁ 0 = 0
  · have hdep : r₂ 1 • r₁ + (-r₁ 1) • r₂ = 0 := by
      ext j; fin_cases j
      · simp [h0.1, h0.2]
      · simp; ring
    have hz := hLI ![r₂ 1, -r₁ 1] (by simpa [Fin.sum_univ_two] using hdep) 0
    have hr1 : r₂ 1 = 0 := by simpa using hz
    have h1 := hLI ![0, 1] (by ext j; fin_cases j <;> simp [Fin.sum_univ_two, h0.1, hr1]) 1
    simp at h1
  · have hdep : r₂ 0 • r₁ + (-r₁ 0) • r₂ = 0 := by
      ext j; fin_cases j
      · simp; ring
      · simp; linear_combination -hdet
    have hz := fun i ↦ hLI ![r₂ 0, -r₁ 0] (by simpa [Fin.sum_univ_two] using hdep) i
    exact h0 ⟨by simpa using hz 0, neg_eq_zero.mp (by simpa using hz 1)⟩

private lemma rowEigenvector_of_colEigenvector {R : Type*} [CommRing R]
    {M : Matrix (Fin 2) (Fin 2) R} (hdet : M.det = 1) {μ μinv : R} (hinv : μ * μinv = 1)
    {v : Fin 2 → R} (hv_ne : v ≠ 0) (heig : M *ᵥ v = μ • v) :
    ![v 1, -v 0] ≠ 0 ∧ ![v 1, -v 0] ᵥ* M = μinv • ![v 1, -v 0] := by
  refine ⟨fun hr ↦ hv_ne (funext fun i ↦ ?_), funext fun j ↦ ?_⟩
  · fin_cases i
    · simpa using congrFun hr 1
    · simpa using congrFun hr 0
  · have h0 : M 0 0 * v 0 + M 0 1 * v 1 = μ * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
    have h1 : M 1 0 * v 0 + M 1 1 * v 1 = μ * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 1
    rw [Matrix.det_fin_two] at hdet
    fin_cases j
    · have hid : (v 1 * M 0 0 - v 0 * M 1 0) * μ = v 1 := by
        linear_combination M 1 0 * h0 - M 0 0 * h1 + v 1 * hdet
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      calc v 1 * M 0 0 + -v 0 * M 1 0
          = ((v 1 * M 0 0 - v 0 * M 1 0) * μ) * μinv := by rw [mul_assoc, hinv, mul_one]; ring
        _ = μinv * v 1 := by rw [hid, mul_comm]
    · have hid : (v 1 * M 0 1 - v 0 * M 1 1) * μ = -v 0 := by
        linear_combination M 1 1 * h0 - M 0 1 * h1 - v 0 * hdet
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      calc v 1 * M 0 1 + -v 0 * M 1 1
          = ((v 1 * M 0 1 - v 0 * M 1 1) * μ) * μinv := by rw [mul_assoc, hinv, mul_one]; ring
        _ = μinv * -v 0 := by rw [hid, mul_comm]

private lemma row_linearIndependent_of_eigenvectors {𝕜 : Type*} [Field 𝕜]
    {M : Matrix (Fin 2) (Fin 2) 𝕜} {μ₁ μ₂ : 𝕜} {r₁ r₂ : Fin 2 → 𝕜}
    (hne : μ₁ ≠ μ₂) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (he₁ : r₁ ᵥ* M = μ₁ • r₁) (he₂ : r₂ ᵥ* M = μ₂ • r₂) :
    LinearIndependent 𝕜 ![r₁, r₂] := by
  have hT₁ : Mᵀ *ᵥ r₁ = μ₁ • r₁ := by rw [← Matrix.vecMul_transpose]; simpa using he₁
  have hT₂ : Mᵀ *ᵥ r₂ = μ₂ • r₂ := by rw [← Matrix.vecMul_transpose]; simpa using he₂
  exact linearIndependent_of_eigenvectors hne hr₁ hr₂ hT₁ hT₂

private lemma lct1DLIE_symm_linearComb_lct1DLIE_toLp (A : SL(2, ℝ)) (r : Fin 2 → ℂ)
    (f : 𝓢(ℝ, ℂ)) :
    (lct1DLIE A).symm
        (r 0 • positionOp ⟨lct1DLIE A (f.toLp 2), lct1DLIE_toLp_mem_positionOp_domain A f⟩ +
          r 1 • momentumOp ⟨lct1DLIE A (f.toLp 2), lct1DLIE_toLp_mem_momentumOp_domain A f⟩) =
      ((r ᵥ* ((A : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal)) 0) •
          positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ +
        ((r ᵥ* ((A : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal)) 1) •
          momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩ := by
  rw [map_add, map_smul, map_smul, lct1DLIE_symm_positionOp_lct1DLIE_toLp,
    lct1DLIE_symm_momentumOp_lct1DLIE_toLp]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    smul_add, smul_smul, add_smul]
  abel

/-! #### 2A. Class I (`|Γ| < 2`): Elliptic Stability and Unit-Circle Ladder Operators -/

/-- Floquet phase angle `σ = arccos (Γ / 2)` for elliptic regimes `|Γ| ≤ 2`. -/
noncomputable def floquetAngle (Γ : ℝ) : ℝ :=
  Real.arccos (Γ / 2)

/-- Unfolded formula for `floquetAngle`. -/
theorem floquetAngle_def (Γ : ℝ) : floquetAngle Γ = Real.arccos (Γ / 2) := by rfl

/-- When `|Γ| < 2`, the Floquet angle `σ = arccos (Γ / 2)` lies strictly in `(0, π)` (and not
merely `(0, π / 2)` as stated in the manuscript). -/
theorem floquetAngle_mem_Ioo_zero_pi {Γ : ℝ} (hΓ : |Γ| < 2) :
    floquetAngle Γ ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hΓ
  refine ⟨?_, ?_⟩
  · rw [floquetAngle_def, Real.arccos_pos]; linarith
  · rw [floquetAngle_def, Real.arccos_lt_pi]; linarith

/-- Cosine identity `2 * cos (floquetAngle Γ) = Γ` for `|Γ| ≤ 2`. -/
theorem two_mul_cos_floquetAngle {Γ : ℝ} (hΓ : |Γ| ≤ 2) :
    2 * Real.cos (floquetAngle Γ) = Γ := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hΓ
  rw [floquetAngle_def, Real.cos_arccos (by linarith) (by linarith)]
  ring

/-- Class I (`|Γ| < 2`) uniform stability: every solution `(q, p)` of `q' = p`, `p' = -β q`
remains uniformly bounded on `ℝ`. -/
theorem bounded_solutions_of_classI {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic β T) (hΓ : |hillDiscriminantOf β T| < 2) :
    ∃ C > 0, ∀ q p : ℝ → ℝ, (∀ τ, HasDerivAt q (p τ) τ) →
      (∀ τ, HasDerivAt p (-β τ * q τ) τ) → ∀ τ : ℝ, ‖![q τ, p τ]‖ ≤ C * ‖![q 0, p 0]‖ := by
  obtain ⟨C, hC_pos, hC⟩ := TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two
    (Matrix.continuous_hillCompanionMatrix hβ) hT (Matrix.periodic_hillCompanionMatrix hper)
    (by simp) (by simpa [hillDiscriminantOf_def] using hΓ)
  exact ⟨C, hC_pos, fun q p hq hp τ ↦ hC (fun s ↦ ![q s, p s]) (hasDerivAt_hill_pi hq hp) τ⟩

/-- Class I (`|Γ| < 2`) complex eigenvalues and eigenvectors: `M_ℂ` has distinct unit-circle
eigenvalues `exp (±iσ)` with `σ = arccos (Γ / 2) ∈ (0, π)`, conjugate column eigenvectors
`w⁺, w⁻`, and conjugate row eigenvectors `r⁺, r⁻`. -/
theorem classI_eigenvalues_and_eigenvectors {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) (τ₀ : ℝ) (hΓ : |hillDiscriminantOf β T| < 2) :
    let Γ := hillDiscriminantOf β T
    let σ := floquetAngle Γ
    let μplus : ℂ := Complex.exp (Complex.I * σ)
    let μminus : ℂ := Complex.exp (-Complex.I * σ)
    let M : Matrix (Fin 2) (Fin 2) ℂ := (hillMonodromy β T τ₀).map Complex.ofReal
    σ ∈ Set.Ioo 0 Real.pi ∧ 2 * Real.cos σ = Γ ∧ ‖μplus‖ = 1 ∧ ‖μminus‖ = 1 ∧
      μplus ≠ μminus ∧ μminus = star μplus ∧ μplus * μminus = 1 ∧ μplus + μminus = (Γ : ℂ) ∧
      (∃ wplus wminus : Fin 2 → ℂ, wplus ≠ 0 ∧ wminus = star wplus ∧
        LinearIndependent ℂ ![wplus, wminus] ∧ M *ᵥ wplus = μplus • wplus ∧
        M *ᵥ wminus = μminus • wminus) ∧
      (∃ rplus rminus : Fin 2 → ℂ, rplus ≠ 0 ∧ rminus = star rplus ∧
        LinearIndependent ℂ ![rplus, rminus] ∧ rplus ᵥ* M = μplus • rplus ∧
        rminus ᵥ* M = μminus • rminus ∧ rplus 0 * rminus 1 - rplus 1 * rminus 0 ≠ 0) := by
  intro Γ σ μplus μminus M
  have hσ_mem := floquetAngle_mem_Ioo_zero_pi hΓ
  have hcos : 2 * Real.cos σ = Γ := two_mul_cos_floquetAngle hΓ.le
  have hsin_pos : 0 < Real.sin σ := Real.sin_pos_of_pos_of_lt_pi hσ_mem.1 hσ_mem.2
  have hnorm_p : ‖μplus‖ = 1 := by simp [μplus]
  have hnorm_m : ‖μminus‖ = 1 := by
    have : -Complex.I * (σ : ℂ) = ((-σ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simpa [μminus, this] using Complex.norm_exp_ofReal_mul_I (-σ)
  have hstar : μminus = star μplus := by
    simp only [μplus, μminus, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
  have hmul : μplus * μminus = 1 := by
    rw [show μplus * μminus = Complex.exp (Complex.I * σ + (-Complex.I * σ)) from
      (Complex.exp_add _ _).symm, show Complex.I * (σ : ℂ) + -Complex.I * (σ : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hadd : μplus + μminus = (Γ : ℂ) := by
    have hcos_eq : μplus + μminus = 2 * Complex.cos σ := by
      calc μplus + μminus
          = Complex.exp ((σ : ℂ) * Complex.I) + Complex.exp (-((σ : ℂ) * Complex.I)) := by
              simp [μplus, μminus, mul_comm, neg_mul]
        _ = 2 * Complex.cos σ := by simp only [Complex.cos, neg_mul]; ring
    rw [hcos_eq, ← Complex.ofReal_cos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, hcos]
  have hne : μplus ≠ μminus := fun heq ↦ by
    have him := congrArg Complex.im heq
    have hp_im : μplus.im = Real.sin σ := by
      dsimp only [μplus]; rw [mul_comm Complex.I (σ : ℂ), Complex.exp_ofReal_mul_I_im]
    have hm_im : μminus.im = -Real.sin σ := by
      dsimp only [μminus]
      rw [show -Complex.I * (σ : ℂ) = ((-σ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    linarith
  have hMdet : M.det = 1 := by
    have hd := det_hillMonodromy hβ T τ₀
    rw [Matrix.det_fin_two] at hd ⊢; simp only [M, Matrix.map_apply]; exact_mod_cast hd
  have hMtr : M.trace = (Γ : ℂ) := by
    have ht := trace_hillMonodromy_eq hβ hper τ₀
    rw [Matrix.trace_fin_two] at ht ⊢; simp only [M, Matrix.map_apply]; exact_mod_cast ht
  have hdet0 : (M - μplus • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    have hp := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M 1 μplus
    simp only [one_smul, hMdet, one_pow, one_mul, hMtr] at hp
    rw [hp, ← hadd]; linear_combination -hmul
  obtain ⟨wplus, hwplus_ne, hwplus_eig⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hwplus_eig
  let wminus : Fin 2 → ℂ := star wplus
  have hwminus_ne : wminus ≠ 0 := fun h ↦ hwplus_ne (star_eq_zero.mp h)
  have hwminus_eig : M *ᵥ wminus = μminus • wminus := by
    ext i
    have hi := congrArg star (congrFun hwplus_eig i)
    have hst_p : starRingEnd ℂ μplus = μminus := by simpa [RCLike.star_def] using hstar.symm
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, star_add, star_mul, RCLike.star_def, Complex.conj_ofReal, hst_p] at hi
    dsimp only [wminus]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, Pi.star_apply, RCLike.star_def]
    linear_combination hi
  have hLI_w := linearIndependent_of_eigenvectors hne hwplus_ne hwminus_ne hwplus_eig hwminus_eig
  obtain ⟨hrminus_ne, hrminus_eig⟩ :=
    rowEigenvector_of_colEigenvector hMdet hmul hwplus_ne hwplus_eig
  let rminus : Fin 2 → ℂ := ![wplus 1, -wplus 0]
  let rplus : Fin 2 → ℂ := star rminus
  have hrplus_ne : rplus ≠ 0 := fun h ↦ hrminus_ne (star_eq_zero.mp h)
  have hrplus_eig : rplus ᵥ* M = μplus • rplus := by
    ext j
    have hj := congrArg star (congrFun hrminus_eig j)
    have hst_m : starRingEnd ℂ μminus = μplus := by
      simpa [RCLike.star_def] using congrArg star hstar
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, M, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, star_add, star_mul, RCLike.star_def, Complex.conj_ofReal, hst_m] at hj
    dsimp only [rplus]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, M, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, Pi.star_apply, RCLike.star_def]
    linear_combination hj
  have hLI_r :=
    row_linearIndependent_of_eigenvectors hne hrplus_ne hrminus_ne hrplus_eig hrminus_eig
  exact ⟨hσ_mem, hcos, hnorm_p, hnorm_m, hne, hstar, hmul, hadd,
    ⟨wplus, wminus, hwplus_ne, rfl, hLI_w, hwplus_eig, hwminus_eig⟩,
    ⟨rplus, rminus, hrplus_ne, (star_star rminus).symm, hLI_r, hrplus_eig, hrminus_eig,
      det_pair_ne_zero_of_linearIndependent hLI_r⟩⟩

/-- Class I classical period-scaling and quantum `lct1DLIE` ladder-operator conjugation: any
row eigenvector `r` of `(hillMonodromy β T τ₀).map Complex.ofReal` with eigenvalue `μ` satisfies
both `(r 0 * q(τ₀ + T) + r 1 * p(τ₀ + T)) = μ * (r 0 * q(τ₀) + r 1 * p(τ₀))` on classical
solutions and `U⁻¹ (r 0 • Q + r 1 • P) U = μ • (r 0 • Q + r 1 • P)` on Schwartz vectors. -/
theorem classI_ladder_conjugation {β : ℝ → ℝ} (hβ : Continuous β) (T τ₀ : ℝ)
    {r : Fin 2 → ℂ} {μ : ℂ}
    (hr : r ᵥ* ((hillMonodromy β T τ₀).map Complex.ofReal) = μ • r) :
    (∀ q p : ℝ → ℝ, (∀ τ, HasDerivAt q (p τ) τ) → (∀ τ, HasDerivAt p (-β τ * q τ) τ) →
      r 0 * (q (τ₀ + T) : ℂ) + r 1 * (p (τ₀ + T) : ℂ) =
        μ * (r 0 * (q τ₀ : ℂ) + r 1 * (p τ₀ : ℂ))) ∧
    (∀ f : 𝓢(ℝ, ℂ),
      let U := lct1DLIE (hillMonodromySL β hβ T τ₀)
      U.symm (r 0 • positionOp ⟨U (f.toLp 2), lct1DLIE_toLp_mem_positionOp_domain _ f⟩ +
          r 1 • momentumOp ⟨U (f.toLp 2), lct1DLIE_toLp_mem_momentumOp_domain _ f⟩) =
        μ • (r 0 • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ +
          r 1 • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩)) := by
  refine ⟨fun q p hq hp ↦ ?_, fun f ↦ ?_⟩
  · have hev := eq_hillMonodromy_mulVec_of_hasDerivAt hβ hq hp T τ₀
    have h0 := congrArg Complex.ofReal (congrFun hev 0)
    have h1 := congrArg Complex.ofReal (congrFun hev 1)
    have hr0 : r 0 * (hillMonodromy β T τ₀ 0 0 : ℂ) + r 1 * (hillMonodromy β T τ₀ 1 0 : ℂ) =
        μ * r 0 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hr 0
    have hr1 : r 0 * (hillMonodromy β T τ₀ 0 1 : ℂ) + r 1 * (hillMonodromy β T τ₀ 1 1 : ℂ) =
        μ * r 1 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_add, Complex.ofReal_mul] at h0 h1
    rw [h0, h1]; linear_combination (q τ₀ : ℂ) * hr0 + (p τ₀ : ℂ) * hr1
  · intro U; dsimp only [U]
    rw [lct1DLIE_symm_linearComb_lct1DLIE_toLp (hillMonodromySL β hβ T τ₀) r f,
      coe_hillMonodromySL, hr]
    simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

/-! #### 2B. Class II (`|Γ| = 2`): Parabolic Stability Threshold -/

/-- Class II (`|Γ| = 2`) nilpotent shift identity: `(M - (Γ / 2) • 1)² = 0`. -/
theorem classII_nilpotent_shift {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) (τ₀ : ℝ) (hΓ : |hillDiscriminantOf β T| = 2) :
    (hillMonodromy β T τ₀ - (hillDiscriminantOf β T / 2 : ℝ) • 1) ^ 2 = 0 := by
  set M := hillMonodromy β T τ₀
  set Γ := hillDiscriminantOf β T
  have hch := sq_hillMonodromy_sub_smul_add_one hβ hper τ₀
  have hsq : (Γ / 2) ^ 2 = 1 := by
    have : Γ ^ 2 = 4 := by rw [← sq_abs, hΓ]; norm_num
    linarith
  have hexp : (M - (Γ / 2 : ℝ) • 1) ^ 2 =
      M ^ 2 - Γ • M + ((Γ / 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [sq, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, ← sq,
      smul_mul_smul_comm, one_mul, ← sq]
    ext i j; simp; ring
  rw [hexp, hsq, one_smul]
  exact hch

/-- Class II (`|Γ| = 2`) real eigenvalue `Γ / 2 ∈ {1, -1}` of `hillMonodromy β T τ₀`. -/
theorem classII_eigenvalue {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) (τ₀ : ℝ) (hΓ : |hillDiscriminantOf β T| = 2) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      hillMonodromy β T τ₀ *ᵥ v = (hillDiscriminantOf β T / 2 : ℝ) • v := by
  set M := hillMonodromy β T τ₀
  set Γ := hillDiscriminantOf β T
  have hdet0 : (M - (Γ / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    have hp := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M 1 (Γ / 2)
    have hMdet : M.det = 1 := det_hillMonodromy hβ T τ₀
    have hMtr : M.trace = Γ := trace_hillMonodromy_eq hβ hper τ₀
    rw [one_smul, one_pow, one_mul, hMdet, hMtr] at hp
    have hsq : Γ ^ 2 = 4 := by rw [← sq_abs, hΓ]; norm_num
    rw [hp]; linarith [hsq, show (1 : ℝ) * 1 - Γ * (Γ / 2) + (Γ / 2) ^ 2 = 1 - Γ ^ 2 / 4 by ring]
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
  exact ⟨v, hv, hv0⟩

private lemma exists_hill_twist_iff {β : ℝ → ℝ} (T μ : ℝ) :
    (∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧
        (∀ τ, HasDerivAt x (Matrix.hillCompanionMatrix β τ *ᵥ x τ) τ) ∧
        ∀ τ, x (τ + T) = μ • x τ) ↔
      (∃ q p : ℝ → ℝ, (q ≠ 0 ∨ p ≠ 0) ∧ (∀ τ, HasDerivAt q (p τ) τ) ∧
        (∀ τ, HasDerivAt p (-β τ * q τ) τ) ∧ (∀ τ, q (τ + T) = μ * q τ) ∧
        (∀ τ, p (τ + T) = μ * p τ)) := by
  constructor
  · rintro ⟨x, hx_ne, hx_d, hx_tw⟩
    refine ⟨fun τ ↦ x τ 0, fun τ ↦ x τ 1, ?_, fun τ ↦ ?_, fun τ ↦ ?_,
      fun τ ↦ by simpa using congrFun (hx_tw τ) 0,
      fun τ ↦ by simpa using congrFun (hx_tw τ) 1⟩
    · by_contra! hzero
      exact hx_ne (funext fun τ ↦ funext fun i ↦ by
        fin_cases i
        · exact congrFun hzero.1 τ
        · exact congrFun hzero.2 τ)
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_pi.1 (hx_d τ) 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_pi.1 (hx_d τ) 1
  · rintro ⟨q, p, hne, hq, hp, hq_tw, hp_tw⟩
    refine ⟨fun τ ↦ ![q τ, p τ], ?_, hasDerivAt_hill_pi hq hp, fun τ ↦ ?_⟩
    · intro hzero
      rcases hne with hq0 | hp0
      · exact hq0 (funext fun τ ↦ by simpa using congrFun (congrFun hzero τ) 0)
      · exact hp0 (funext fun τ ↦ by simpa using congrFun (congrFun hzero τ) 1)
    · ext i; fin_cases i
      · simpa using hq_tw τ
      · simpa using hp_tw τ

/-- Class II (`Γ = 2`) periodic orbit equivalence: `hillDiscriminantOf β T = 2` if and only if
`q'' + β q = 0` admits a nontrivial `T`-periodic solution. -/
theorem classII_periodic_iff {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) :
    hillDiscriminantOf β T = 2 ↔
      ∃ q p : ℝ → ℝ, (q ≠ 0 ∨ p ≠ 0) ∧ (∀ τ, HasDerivAt q (p τ) τ) ∧
        (∀ τ, HasDerivAt p (-β τ * q τ) τ) ∧ Function.Periodic q T ∧ Function.Periodic p T := by
  have hiff := TauCeti.hillDiscriminant_eq_two_iff (Matrix.continuous_hillCompanionMatrix hβ)
    (Matrix.periodic_hillCompanionMatrix hper) (by simp)
  rw [← hillDiscriminantOf_def] at hiff
  have htw := exists_hill_twist_iff (β := β) T 1
  simp only [one_mul, one_smul] at htw
  exact hiff.trans htw

/-- Class II (`Γ = -2`) antiperiodic orbit equivalence: `hillDiscriminantOf β T = -2` if and only
if `q'' + β q = 0` admits a nontrivial `T`-antiperiodic solution (`q (τ + T) = -q τ`). -/
theorem classII_antiperiodic_iff {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) :
    hillDiscriminantOf β T = -2 ↔
      ∃ q p : ℝ → ℝ, (q ≠ 0 ∨ p ≠ 0) ∧ (∀ τ, HasDerivAt q (p τ) τ) ∧
        (∀ τ, HasDerivAt p (-β τ * q τ) τ) ∧ (∀ τ, q (τ + T) = -q τ) ∧
        (∀ τ, p (τ + T) = -p τ) := by
  have hiff := TauCeti.hillDiscriminant_eq_neg_two_iff (Matrix.continuous_hillCompanionMatrix hβ)
    (Matrix.periodic_hillCompanionMatrix hper) (by simp)
  rw [← hillDiscriminantOf_def] at hiff
  have htw := exists_hill_twist_iff (β := β) T (-1)
  simp only [neg_one_mul, neg_one_smul] at htw
  exact hiff.trans htw

/-! #### 2C. Class III (`2 < |Γ|`): Hyperbolic Eigenvalues, Exponential Growth, and Squeezing -/

/-- Hyperbolic Floquet exponent `σ = arcosh (|Γ| / 2)` for `2 < |Γ|`. -/
noncomputable def floquetHyperbolicParam (Γ : ℝ) : ℝ :=
  Real.arcosh (|Γ| / 2)

/-- Unfolded formula for `floquetHyperbolicParam`. -/
theorem floquetHyperbolicParam_def (Γ : ℝ) :
    floquetHyperbolicParam Γ = Real.arcosh (|Γ| / 2) := by rfl

/-- Exact hyperbolic eigenvalue sign `(if 2 < Γ then 1 else -1)` for Class III (`2 < |Γ|`). -/
noncomputable def floquetHyperbolicSign (Γ : ℝ) : ℝ :=
  if 2 < Γ then 1 else -1

/-- Unfolded conditional formula for `floquetHyperbolicSign`. -/
theorem floquetHyperbolicSign_def (Γ : ℝ) :
    floquetHyperbolicSign Γ = if 2 < Γ then 1 else -1 := by rfl

/-- Algebraic identities for Class III hyperbolic eigenvalues `λ⁺ = s exp σ`, `λ⁻ = s exp (-σ)`
where `σ = arcosh (|Γ| / 2) > 0` and `s = if 2 < Γ then 1 else -1`. -/
theorem classIII_eigenvalue_identities {Γ : ℝ} (hΓ : 2 < |Γ|) :
    let σ := floquetHyperbolicParam Γ
    let s := floquetHyperbolicSign Γ
    let lamPlus := s * Real.exp σ
    let lamMinus := s * Real.exp (-σ)
    0 < σ ∧ |Γ| / 2 = Real.cosh σ ∧ lamPlus * lamMinus = 1 ∧ lamPlus + lamMinus = Γ ∧
      |lamPlus| = Real.exp σ ∧ 1 < |lamPlus| ∧ |lamMinus| = Real.exp (-σ) ∧ |lamMinus| < 1 ∧
      lamPlus ≠ lamMinus ∧ lamPlus ^ 2 - Γ * lamPlus + 1 = 0 ∧
      lamMinus ^ 2 - Γ * lamMinus + 1 = 0 := by
  intro σ s lamPlus lamMinus
  have h1 : 1 < |Γ| / 2 := by linarith
  have hσ_pos : 0 < σ := Real.arcosh_pos h1
  have hcosh : |Γ| / 2 = Real.cosh σ := (Real.cosh_arcosh h1.le).symm
  have hs_sq : s * s = 1 := by dsimp only [s, floquetHyperbolicSign]; split_ifs <;> ring
  have hmul : lamPlus * lamMinus = 1 := by
    calc lamPlus * lamMinus = (s * s) * (Real.exp σ * Real.exp (-σ)) := by ring
      _ = 1 := by rw [hs_sq, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hadd : lamPlus + lamMinus = Γ := by
    have h2cosh : Real.exp σ + Real.exp (-σ) = |Γ| := by have := Real.cosh_eq σ; linarith
    rcases lt_abs.mp hΓ with hpos | hneg
    · have hs : s = 1 := by simp [s, floquetHyperbolicSign, hpos]
      dsimp only [lamPlus, lamMinus]; rw [hs, one_mul, one_mul, h2cosh, abs_of_pos (by linarith)]
    · have hs : s = -1 := by simp [s, floquetHyperbolicSign, show ¬ (2 < Γ) by linarith]
      dsimp only [lamPlus, lamMinus]; rw [hs]; linarith [abs_of_neg (by linarith : Γ < 0)]
  have hs_abs : |s| = 1 := by dsimp only [s, floquetHyperbolicSign]; split_ifs <;> norm_num
  have habs_p : |lamPlus| = Real.exp σ := by
    rw [abs_mul, hs_abs, one_mul, abs_of_pos (Real.exp_pos σ)]
  have habs_m : |lamMinus| = Real.exp (-σ) := by
    rw [abs_mul, hs_abs, one_mul, abs_of_pos (Real.exp_pos (-σ))]
  have hgt1 : 1 < |lamPlus| := by rw [habs_p, Real.one_lt_exp_iff]; exact hσ_pos
  have hlt1 : |lamMinus| < 1 := by rw [habs_m, Real.exp_lt_one_iff]; exact neg_lt_zero.mpr hσ_pos
  have hne : lamPlus ≠ lamMinus := fun h ↦ by have := congrArg abs h; linarith
  exact ⟨hσ_pos, hcosh, hmul, hadd, habs_p, hgt1, habs_m, hlt1, hne,
    by rw [← hadd, ← hmul]; ring, by rw [← hadd, ← hmul]; ring⟩

/-- Class III (`2 < |Γ|`) real column and row eigenvectors at any base time `τ₀`, transported
from `τ₀ = 0` via `TauCeti.monodromyOp_conj` and
`TauCeti.exists_eigenvalues_of_two_lt_abs_hillDiscriminant`. -/
theorem classIII_eigenvalues_and_eigenvectors {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hper : Function.Periodic β T) (τ₀ : ℝ) (hΓ : 2 < |hillDiscriminantOf β T|) :
    let Γ := hillDiscriminantOf β T
    let lamPlus := floquetHyperbolicSign Γ * Real.exp (floquetHyperbolicParam Γ)
    let lamMinus := floquetHyperbolicSign Γ * Real.exp (-(floquetHyperbolicParam Γ))
    let M := hillMonodromy β T τ₀
    (∃ vplus vminus : Fin 2 → ℝ, vplus ≠ 0 ∧ vminus ≠ 0 ∧ LinearIndependent ℝ ![vplus, vminus] ∧
      M *ᵥ vplus = lamPlus • vplus ∧ M *ᵥ vminus = lamMinus • vminus) ∧
    (∃ rplus rminus : Fin 2 → ℝ, rplus ≠ 0 ∧ rminus ≠ 0 ∧ LinearIndependent ℝ ![rplus, rminus] ∧
      rplus ᵥ* M = lamPlus • rplus ∧ rminus ᵥ* M = lamMinus • rminus ∧
      rplus 0 * rminus 1 - rplus 1 * rminus 0 ≠ 0) := by
  intro Γ lamPlus lamMinus M
  have hA := Matrix.continuous_hillCompanionMatrix hβ
  have hsplit := TauCeti.exists_eigenvalues_of_two_lt_abs_hillDiscriminant hA (T := T)
    (by simp) (by simpa [hillDiscriminantOf_def] using hΓ)
  have hid := classIII_eigenvalue_identities hΓ
  have hσ_exp : Real.exp (floquetHyperbolicParam Γ) = (|Γ| + Real.sqrt (Γ ^ 2 - 4)) / 2 := by
    rw [floquetHyperbolicParam_def, Real.exp_arcosh (by linarith)]
    have hsq : Real.sqrt ((|Γ| / 2) ^ 2 - 1) = Real.sqrt (Γ ^ 2 - 4) / 2 := by
      rw [show (|Γ| / 2) ^ 2 - 1 = (Γ ^ 2 - 4) / 4 by rw [div_pow, sq_abs]; ring,
        Real.sqrt_div (by nlinarith [sq_abs Γ]),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    rw [hsq]; ring
  have hσ_neg_exp :
      Real.exp (-(floquetHyperbolicParam Γ)) = (|Γ| - Real.sqrt (Γ ^ 2 - 4)) / 2 := by
    rw [Real.exp_neg, hσ_exp, inv_div]
    have hdisc : Real.sqrt (Γ ^ 2 - 4) ^ 2 = Γ ^ 2 - 4 := Real.sq_sqrt (by nlinarith [sq_abs Γ])
    have hpos : 0 < |Γ| + Real.sqrt (Γ ^ 2 - 4) := by positivity
    field_simp; nlinarith [sq_abs Γ, hdisc]
  obtain ⟨v0p, hv0p_ne, hv0p_eig⟩ :
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ hillMonodromy β T 0 *ᵥ v = lamPlus • v := by
    rcases lt_abs.mp hΓ with hpos | hneg
    · have hpos' : 2 < Γ := hpos
      have hs : floquetHyperbolicSign Γ = 1 := by simp [floquetHyperbolicSign, hpos']
      rw [show lamPlus = (Γ + Real.sqrt (Γ ^ 2 - 4)) / 2 by
        dsimp only [lamPlus]; rw [hs, one_mul, hσ_exp, abs_of_pos (by linarith)],
        hillMonodromy_zero_right]; exact hsplit.2.1
    · have hlt : ¬ (2 < Γ) := by dsimp only [Γ]; linarith
      have hΓneg : Γ < 0 := by dsimp only [Γ]; linarith
      have hs : floquetHyperbolicSign Γ = -1 := by simp [floquetHyperbolicSign, hlt]
      rw [show lamPlus = (Γ - Real.sqrt (Γ ^ 2 - 4)) / 2 by
        dsimp only [lamPlus]; rw [hs, hσ_exp, abs_of_neg hΓneg]; ring,
        hillMonodromy_zero_right]; exact hsplit.2.2.1
  obtain ⟨v0m, hv0m_ne, hv0m_eig⟩ :
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ hillMonodromy β T 0 *ᵥ v = lamMinus • v := by
    rcases lt_abs.mp hΓ with hpos | hneg
    · have hpos' : 2 < Γ := hpos
      have hs : floquetHyperbolicSign Γ = 1 := by simp [floquetHyperbolicSign, hpos']
      rw [show lamMinus = (Γ - Real.sqrt (Γ ^ 2 - 4)) / 2 by
        dsimp only [lamMinus]; rw [hs, one_mul, hσ_neg_exp, abs_of_pos (by linarith)],
        hillMonodromy_zero_right]; exact hsplit.2.2.1
    · have hlt : ¬ (2 < Γ) := by dsimp only [Γ]; linarith
      have hΓneg : Γ < 0 := by dsimp only [Γ]; linarith
      have hs : floquetHyperbolicSign Γ = -1 := by simp [floquetHyperbolicSign, hlt]
      rw [show lamMinus = (Γ + Real.sqrt (Γ ^ 2 - 4)) / 2 by
        dsimp only [lamMinus]; rw [hs, hσ_neg_exp, abs_of_neg hΓneg]; ring,
        hillMonodromy_zero_right]; exact hsplit.2.1
  let P := linearPropagator (Matrix.hillCompanionMatrix β) τ₀ 0
  let Pinv := linearPropagator (Matrix.hillCompanionMatrix β) 0 τ₀
  have hPinv : Pinv * P = 1 := linearPropagator_mul_swap hA 0 τ₀
  have hconj : M = P * hillMonodromy β T 0 * Pinv := hillMonodromy_conj hβ hper τ₀
  let vplus : Fin 2 → ℝ := P *ᵥ v0p
  let vminus : Fin 2 → ℝ := P *ᵥ v0m
  have hvplus_ne : vplus ≠ 0 := fun h ↦ hv0p_ne (by
    simpa [vplus, Matrix.mulVec_mulVec, hPinv] using congrArg (Pinv *ᵥ ·) h)
  have hvminus_ne : vminus ≠ 0 := fun h ↦ hv0m_ne (by
    simpa [vminus, Matrix.mulVec_mulVec, hPinv] using congrArg (Pinv *ᵥ ·) h)
  have hvplus_eig : M *ᵥ vplus = lamPlus • vplus := by
    rw [hconj]; simp only [vplus, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPinv, Matrix.mul_one]
    rw [← Matrix.mulVec_mulVec, hv0p_eig, Matrix.mulVec_smul]
  have hvminus_eig : M *ᵥ vminus = lamMinus • vminus := by
    rw [hconj]; simp only [vminus, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPinv, Matrix.mul_one]
    rw [← Matrix.mulVec_mulVec, hv0m_eig, Matrix.mulVec_smul]
  have hne := hid.2.2.2.2.2.2.2.2.1
  have hLI_v := linearIndependent_of_eigenvectors hne hvplus_ne hvminus_ne hvplus_eig hvminus_eig
  have hmul := hid.2.2.1
  have hmul' : lamMinus * lamPlus = 1 := by rw [mul_comm]; exact hmul
  have hMdet : M.det = 1 := det_hillMonodromy hβ T τ₀
  obtain ⟨hrplus_ne, hrplus_eig⟩ :=
    rowEigenvector_of_colEigenvector hMdet hmul' hvminus_ne hvminus_eig
  obtain ⟨hrminus_ne, hrminus_eig⟩ :=
    rowEigenvector_of_colEigenvector hMdet hmul hvplus_ne hvplus_eig
  have hLI_r :=
    row_linearIndependent_of_eigenvectors hne hrplus_ne hrminus_ne hrplus_eig hrminus_eig
  exact ⟨⟨vplus, vminus, hvplus_ne, hvminus_ne, hLI_v, hvplus_eig, hvminus_eig⟩,
    ⟨![vminus 1, -vminus 0], ![vplus 1, -vplus 0], hrplus_ne, hrminus_ne, hLI_r, hrplus_eig,
      hrminus_eig, det_pair_ne_zero_of_linearIndependent hLI_r⟩⟩

/-- Iterated-period exponential scaling and continuous-time unbounded growth in Class III
(`2 < |Γ|`). -/
theorem classIII_iterated_periods_and_exp_growth {β : ℝ → ℝ} (hβ : Continuous β) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic β T) (τ₀ : ℝ) (hΓ : 2 < |hillDiscriminantOf β T|) :
    let Γ := hillDiscriminantOf β T
    let σ := floquetHyperbolicParam Γ
    let lamPlus := floquetHyperbolicSign Γ * Real.exp σ
    let lamMinus := floquetHyperbolicSign Γ * Real.exp (-σ)
    (∀ v : Fin 2 → ℝ, ∀ μ : ℝ, hillMonodromy β T τ₀ *ᵥ v = μ • v →
      ∀ k : ℕ, hillMonodromy β (k * T) τ₀ *ᵥ v = (μ ^ k) • v) ∧
    (∀ v : Fin 2 → ℝ, hillMonodromy β T τ₀ *ᵥ v = lamPlus • v →
      ∀ k : ℕ, ‖hillMonodromy β (k * T) τ₀ *ᵥ v‖ = Real.exp ((k : ℝ) * σ) * ‖v‖) ∧
    (∀ v : Fin 2 → ℝ, hillMonodromy β T τ₀ *ᵥ v = lamMinus • v →
      ∀ k : ℕ, ‖hillMonodromy β (k * T) τ₀ *ᵥ v‖ = Real.exp (-((k : ℝ) * σ)) * ‖v‖) ∧
    (∃ q p : ℝ → ℝ, (∀ τ, HasDerivAt q (p τ) τ) ∧ (∀ τ, HasDerivAt p (-β τ * q τ) τ) ∧
      (∃ lam > 0, ∃ c > 0, ∀ k : ℕ, c * Real.exp (lam * (k * T)) ≤ ‖![q (k * T), p (k * T)]‖) ∧
      ∀ B : ℝ, ∃ t ≥ 0, B < ‖![q t, p t]‖) := by
  intro Γ σ lamPlus lamMinus
  have hid := classIII_eigenvalue_identities hΓ
  have hpow : ∀ (v : Fin 2 → ℝ) (μ : ℝ), hillMonodromy β T τ₀ *ᵥ v = μ • v →
      ∀ k : ℕ, hillMonodromy β (k * T) τ₀ *ᵥ v = (μ ^ k) • v := by
    intro v μ hv k
    rw [hillMonodromy_natCast_mul hβ hper k τ₀]
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
  refine ⟨hpow, fun v hv k ↦ ?_, fun v hv k ↦ ?_, ?_⟩
  · rw [hpow v lamPlus hv k, norm_smul, Real.norm_eq_abs, abs_pow, hid.2.2.2.2.1,
      ← Real.exp_nat_mul]
  · rw [hpow v lamMinus hv k, norm_smul, Real.norm_eq_abs, abs_pow, hid.2.2.2.2.2.2.1,
      ← Real.exp_nat_mul, mul_neg]
  · obtain ⟨x, hx_deriv, hgrowth, hunb⟩ :=
      TauCeti.exists_exp_growth_of_two_lt_abs_hillDiscriminant
        (Matrix.continuous_hillCompanionMatrix hβ) hT (Matrix.periodic_hillCompanionMatrix hper)
        (by simp) (by simpa [hillDiscriminantOf_def] using hΓ)
    refine ⟨fun τ ↦ x τ 0, fun τ ↦ x τ 1, fun τ ↦ ?_, fun τ ↦ ?_, ?_, ?_⟩
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_pi.1 (hx_deriv τ) 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_pi.1 (hx_deriv τ) 1
    · obtain ⟨lam, hlam, c, hc, hk⟩ := hgrowth
      refine ⟨lam, hlam, c, hc, fun k ↦ ?_⟩
      simpa [show ![x (k * T) 0, x (k * T) 1] = x (k * T) by ext i; fin_cases i <;> rfl]
        using hk k
    · intro B
      obtain ⟨t, ht0, htB⟩ := hunb B
      exact ⟨t, ht0, by simpa [show ![x t 0, x t 1] = x t by ext i; fin_cases i <;> rfl]
        using htB⟩

/-- Class III quantum LCT squeezing: lifting `hillMonodromy β T τ₀` to `SL(2, ℝ)`, `lct1DLIE`
scales the canonical row-eigenvector observables `r 0 • Q + r 1 • P` by `λ^±` on Schwartz
vectors. -/
theorem classIII_lct_squeezing {β : ℝ → ℝ} (hβ : Continuous β) (T τ₀ : ℝ)
    {r : Fin 2 → ℂ} {μ : ℝ} (hr : r ᵥ* ((hillMonodromy β T τ₀).map Complex.ofReal) = (μ : ℂ) • r)
    (f : 𝓢(ℝ, ℂ)) :
    let U := lct1DLIE (hillMonodromySL β hβ T τ₀)
    U.symm (r 0 • positionOp ⟨U (f.toLp 2), lct1DLIE_toLp_mem_positionOp_domain _ f⟩ +
        r 1 • momentumOp ⟨U (f.toLp 2), lct1DLIE_toLp_mem_momentumOp_domain _ f⟩) =
      (μ : ℂ) • (r 0 • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ +
        r 1 • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩) :=
  (classI_ladder_conjugation hβ T τ₀ hr).2 f

end FloquetTrichotomy

/-! ### 3. Symmetric-Interval Toeplitz Obstruction Against Pure Squeezing -/

section SymmetricToeplitzObstruction

/-- If `β` is continuous and symmetric about the midpoint `t₀ = (a + b) / 2`, then the propagator
`U = linearPropagator (hillCompanionMatrix β) b a` is a `2 × 2` Toeplitz matrix, so `U 0 0 =
U 1 1`. -/
theorem isToeplitz_linearPropagator_of_symm {β : ℝ → ℝ} (hβ : Continuous β) {a b : ℝ}
    (hsymm : ∀ τ, β ((a + b) / 2 - τ) = β ((a + b) / 2 + τ)) :
    let U := linearPropagator (Matrix.hillCompanionMatrix β) b a
    U.IsToeplitz ∧ U 0 0 = U 1 1 := by
  intro U
  set t₀ : ℝ := (a + b) / 2
  set w : ℝ := (b - a) / 2
  have hb : t₀ + w = b := by dsimp [t₀, w]; ring
  have ha : t₀ - w = a := by dsimp [t₀, w]; ring
  have hU_eq : U = ODE.symmetricHillPropagator (fun s ↦ β (t₀ + s)) w := by
    dsimp only [U]
    rw [← hb, ← ha, ← ODE.symmetricHillPropagatorAt_def]
    exact ODE.symmetricHillPropagatorAt_eq_shift hβ t₀ w
  have hToep : U.IsToeplitz := by
    rw [hU_eq]
    exact ODE.isToeplitz_symmetricHillPropagator
      (hβ.comp (continuous_const.add continuous_id))
      (fun s ↦ by simpa [sub_eq_add_neg] using hsymm s) w
  exact ⟨hToep, hToep 0 0 1 1 rfl⟩

/-- **Symmetric no-go theorem for pure squeezing**: if `β` is symmetric about `(a + b) / 2` and
its propagator `U = linearPropagator (hillCompanionMatrix β) b a` is diagonal (`U 0 1 = 0 ∧
U 1 0 = 0`), then `U = 1 ∨ U = -1`; no nontrivial pure squeezing `diag(λ, λ⁻¹)` with `|λ| ≠ 1` can
occur. -/
theorem symmetric_interval_no_pure_squeezing {β : ℝ → ℝ} (hβ : Continuous β) {a b : ℝ}
    (hsymm : ∀ τ, β ((a + b) / 2 - τ) = β ((a + b) / 2 + τ))
    (h01 : linearPropagator (Matrix.hillCompanionMatrix β) b a 0 1 = 0)
    (h10 : linearPropagator (Matrix.hillCompanionMatrix β) b a 1 0 = 0) :
    let U := linearPropagator (Matrix.hillCompanionMatrix β) b a
    U 0 0 ^ 2 = 1 ∧ (U = 1 ∨ U = -1) ∧
      ¬ ∃ lam : ℝ, |lam| ≠ 1 ∧ U = Matrix.diagonal ![lam, lam⁻¹] := by
  intro U
  have hdiag : U 0 0 = U 1 1 := (isToeplitz_linearPropagator_of_symm hβ hsymm).2
  change U 0 1 = 0 at h01
  change U 1 0 = 0 at h10
  have hdet : U.det = 1 := by
    dsimp only [U]
    rw [det_linearPropagator_matrix (Matrix.continuous_hillCompanionMatrix hβ)]; simp
  rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero, ← hdiag, ← sq] at hdet
  have hpm : U 0 0 = 1 ∨ U 0 0 = -1 := sq_eq_one_iff.mp hdet
  have hmat : U = 1 ∨ U = -1 := by
    rcases hpm with h1 | hm1
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [← hdiag, h1, h01, h10]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [← hdiag, hm1, h01, h10]
  refine ⟨hdet, hmat, ?_⟩
  rintro ⟨lam, hlam, hU⟩
  have h00 : U 0 0 = lam := by simpa using congrFun (congrFun hU 0) 0
  rcases hpm with h1 | hm1
  · exact hlam (by rw [← h00, h1, abs_one])
  · exact hlam (by rw [← h00, hm1, abs_neg, abs_one])

end SymmetricToeplitzObstruction

end Papers.arxiv_2406_06529

end
