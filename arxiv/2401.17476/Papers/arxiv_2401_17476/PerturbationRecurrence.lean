module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Tim Sulimov, "Maurer-Cartan
   methods in perturbative quantum mechanics", arXiv:2401.17476 (v1),
   https://arxiv.org/abs/2401.17476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17476.MaurerCartanGauge
public import Papers.arxiv_2401_17476.CohomologyHomotopy
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Perturbative Maurer--Cartan Equation and Rayleigh--Schrödinger Recurrence

Formalizes Section 3, Subsections 3.1--3.3 of Losev--Sulimov (`arXiv:2401.17476v1`) under
standard Lean
axioms:

1. **Unperturbed & perturbed Maurer--Cartan setup**: `unperturbedMC`, `pertDiff`,
   `unperturbedHomotopy`, formal series `FormalEigensystemSeries` with `PowerSeries ℂ` pairings
   `evalFormalSeries`, and `IsFormalPerturbedMC` (coefficientwise and in `PowerSeries ℂ`).
2. **Relative twisted equation, obstruction vanishing & homotopy inversion**: order-`k` equation
   for `\tilde{Q}_0`, cohomology and `\tilde{Q}_0`-closure vanishing of obstructions,
   left-inverse `h_0 (\tilde{Q}_0 \Phi) = \Phi` on normalized ansätze, and right-inverse
   `\tilde{Q}_0 (h_0 R) = R` on `eigensystemGrading ℋ 2`.
3. **Recurrence & Rayleigh--Schrödinger equivalence**: recursive solution `pertCorrection` with
   projections `pertWavefn` and `pertEnergy`, normalization `⟪ψ₀, ψ^{(k)}⟫ = δ_{k,0}`, equivalence
   with normalized formal Maurer--Cartan solutions, `Y_0 G_0 = 0` eigenvalue simplification
   `E^{(k+1)} = ⟪ψ₀, V ψ^{(k)}⟫`, and explicit formulas at `k = 1, 2, 3`.

## Main declarations

* `unperturbedMC`, `pertDiff`, `unperturbedHomotopy`, `FormalEigensystemSeries`,
  `evalFormalSeries`, `formalBracketSeries`, `formalPerturbedMCCurvature`, `IsFormalPerturbedMC`,
  `isFormalPerturbedMC_iff_evalFormalSeries`, `isFormalPerturbedMC_iff_powerSeries_eigenvalue`,
  `isFormalPerturbedMC_iff_twistedDiff_eq`
* `obstruction_cohomologyProj_eq_zero`, `twistedDiff_obstruction_eq_zero`,
  `homotopy_twistedDiff_eq_self`, `twistedDiff_homotopy_eq_self`
* `pertCorrectionAux`, `pertCorrection`, `pertWavefn`, `pertEnergy`,
  `pertCorrection_eq_mkEigensystem`, `inner_pertWavefn`,
  `isFormalPerturbedMC_iff_eq_pertCorrection`, `rayleigh_schrodinger_order_eq`,
  `compScalarGhost_homotopy_bracket_homotopy_eq_zero`, `pertEnergy_succ`,
  `pertCorrection_one`, `pertCorrection_two`, `pertCorrection_three`,
  `pertWavefn_one`, `pertWavefn_two`, `pertWavefn_three`,
  `pertEnergy_one`, `pertEnergy_two`, `pertEnergy_three`

## Source correspondence & errata

* `main.tex` (`arXiv:2401.17476v1`, lines 615--887): Subsections
  3.1--3.3 (`\label{eq:mc_nonpert}` through `\label{rem:eig_cor}` and orders `k = 1, 2, 3`).
* Source discrepancies: None beyond the closed-range hypothesis on `H₀ - E₀ • 1` from
  `Papers.arxiv_2401_17476.CohomologyHomotopy`.
-/

public section

namespace Papers.arxiv_2401_17476

open scoped InnerProduct InnerProductSpace

/-! ### 1. Unperturbed & Perturbed Maurer--Cartan Setup and Formal Power Series -/

section AlgebraicSeries

/-- Formal power series `∑_{k ≥ 0} λ^k Ψ_k` with coefficients in `EigensystemSuperspace ℋ`. -/
abbrev FormalEigensystemSeries (ℋ : Type*) [AddCommGroup ℋ] [Module ℂ ℋ] : Type _ :=
  ℕ → EigensystemSuperspace ℋ

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]

/-- Unperturbed Maurer--Cartan element `(θ ψ₀, c E₀)` in `EigensystemSuperspace ℋ`. -/
def unperturbedMC (ψ₀ : ℋ) (E₀ : ℂ) : EigensystemSuperspace ℋ := mkEigensystem 0 ψ₀ 0 0 0 E₀
theorem unperturbedMC_def (ψ₀ : ℋ) (E₀ : ℂ) :
    unperturbedMC ψ₀ E₀ = mkEigensystem 0 ψ₀ 0 0 0 E₀ := by rfl
@[simp] theorem comp1_unperturbedMC (ψ₀ : ℋ) (E₀ : ℂ) : comp1 (unperturbedMC ψ₀ E₀) = 0 := by
  simp [unperturbedMC_def]
@[simp] theorem compTheta_unperturbedMC (ψ₀ : ℋ) (E₀ : ℂ) :
    compTheta (unperturbedMC ψ₀ E₀) = ψ₀ := by simp [unperturbedMC_def]
@[simp] theorem compGhost_unperturbedMC (ψ₀ : ℋ) (E₀ : ℂ) :
    compGhost (unperturbedMC ψ₀ E₀) = 0 := by simp [unperturbedMC_def]
@[simp] theorem compGhostTheta_unperturbedMC (ψ₀ : ℋ) (E₀ : ℂ) :
    compGhostTheta (unperturbedMC ψ₀ E₀) = 0 := by simp [unperturbedMC_def]
@[simp] theorem compScalar0_unperturbedMC (ψ₀ : ℋ) (E₀ : ℂ) :
    compScalar0 (unperturbedMC ψ₀ E₀) = 0 := by simp [unperturbedMC_def]
@[simp] theorem compScalarGhost_unperturbedMC (ψ₀ : ℋ) (E₀ : ℂ) :
    compScalarGhost (unperturbedMC ψ₀ E₀) = E₀ := by simp [unperturbedMC_def]
@[simp] theorem unperturbedMC_mem_grading_one (ψ₀ : ℋ) (E₀ : ℂ) :
    unperturbedMC ψ₀ E₀ ∈ eigensystemGrading ℋ 1 := by
  rw [unperturbedMC_def]; exact mkEigensystem_mem_grading_one ψ₀ 0 E₀

/-- `unperturbedMC ψ₀ E₀` solves the Maurer--Cartan equation for `H₀` iff `H₀ ψ₀ = E₀ • ψ₀`. -/
theorem unperturbedMC_mem_eigensystemMCSet_iff (H₀ : ℋ →ₗ[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ) :
    unperturbedMC ψ₀ E₀ ∈ eigensystemMCSet H₀ ↔ H₀ ψ₀ = E₀ • ψ₀ := by
  rw [unperturbedMC_def, eigensystemMC_mkEigensystem_iff]

/-- Formal power series `(l ∘ Ψ)(X) ∈ PowerSeries ℂ` obtained by pairing `Ψ` with `l`. -/
noncomputable def evalFormalSeries (l : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ)
    (Ψ : FormalEigensystemSeries ℋ) : PowerSeries ℂ := PowerSeries.mk fun k ↦ l (Ψ k)
theorem evalFormalSeries_def (l : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ)
    (Ψ : FormalEigensystemSeries ℋ) : evalFormalSeries l Ψ = PowerSeries.mk fun k ↦ l (Ψ k) := by
  rfl
@[simp] theorem coeff_evalFormalSeries (l : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ)
    (Ψ : FormalEigensystemSeries ℋ) (k : ℕ) :
    PowerSeries.coeff k (evalFormalSeries l Ψ) = l (Ψ k) := by
  rw [evalFormalSeries_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_evalFormalSeries (l : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ)
    (Ψ : FormalEigensystemSeries ℋ) :
    PowerSeries.constantCoeff (evalFormalSeries l Ψ) = l (Ψ 0) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalFormalSeries]

/-- A formal eigensystem series vanishes at every order `k : ℕ` iff every `ℂ`-linear functional
maps it to `0` in `PowerSeries ℂ`. -/
theorem evalFormalSeries_eq_zero_iff {Ψ : FormalEigensystemSeries ℋ} :
    (∀ l : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ, evalFormalSeries l Ψ = 0) ↔ ∀ k : ℕ, Ψ k = 0 := by
  refine ⟨fun hl k ↦ (Module.forall_dual_apply_eq_zero_iff ℂ (Ψ k)).mp fun l ↦ ?_, fun hΨ l ↦ ?_⟩
  · simpa using congrArg (PowerSeries.coeff k) (hl l)
  · ext k; simp [hΨ k]

/-- Two formal eigensystem series agree at every order iff all `ℂ`-linear functionals produce
identical scalar formal power series in `PowerSeries ℂ`. -/
theorem evalFormalSeries_eq_iff {Ψ Φ : FormalEigensystemSeries ℋ} :
    (∀ l : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ, evalFormalSeries l Ψ = evalFormalSeries l Φ) ↔
      Ψ = Φ := by
  refine ⟨fun hl ↦ funext fun k ↦ sub_eq_zero.mp ?_, by rintro rfl _; rfl⟩
  refine (evalFormalSeries_eq_zero_iff (Ψ := fun n ↦ Ψ n - Φ n)).mp (fun l ↦ ?_) k
  ext n; simpa [map_sub, sub_eq_zero] using congrArg (PowerSeries.coeff n) (hl l)

/-- Cauchy-product bracket series `k ↦ ∑_{m=0}^k {Ψ_m, Φ_{k-m}}` on formal eigensystem series. -/
noncomputable def formalBracketSeries (Ψ Φ : FormalEigensystemSeries ℋ) :
    FormalEigensystemSeries ℋ :=
  fun k ↦ ∑ m ∈ Finset.range (k + 1), eigensystemBracket ℋ (Ψ m) (Φ (k - m))
theorem formalBracketSeries_def (Ψ Φ : FormalEigensystemSeries ℋ) : formalBracketSeries Ψ Φ =
    fun k ↦ ∑ m ∈ Finset.range (k + 1), eigensystemBracket ℋ (Ψ m) (Φ (k - m)) := by rfl
@[simp] theorem formalBracketSeries_apply (Ψ Φ : FormalEigensystemSeries ℋ) (k : ℕ) :
    formalBracketSeries Ψ Φ k =
      ∑ m ∈ Finset.range (k + 1), eigensystemBracket ℋ (Ψ m) (Φ (k - m)) := by rfl

private lemma gradeOne_eq_mkEigensystem {Φ : EigensystemSuperspace ℋ}
    (hΦ : Φ ∈ eigensystemGrading ℋ 1) :
    Φ = mkEigensystem 0 (compTheta Φ) (compGhost Φ) 0 0 (compScalarGhost Φ) := by
  rcases mem_eigensystemGrading_one_iff.mp hΦ with ⟨h1, h4, h5⟩
  rw [eigensystem_ext_iff]; simp [h1, h4, h5]

private lemma gradeTwo_eq_mkEigensystem {R : EigensystemSuperspace ℋ}
    (hR : R ∈ eigensystemGrading ℋ 2) : R = mkEigensystem 0 0 0 (compGhostTheta R) 0 0 := by
  rcases mem_eigensystemGrading_two_iff.mp hR with ⟨h1, h2, h3, h5, h6⟩
  rw [eigensystem_ext_iff]; simp [h1, h2, h3, h5, h6]

private lemma half_smul_formalBracketSeries_of_gradeOne {Ψ : FormalEigensystemSeries ℋ}
    (hΨ : ∀ k : ℕ, Ψ k ∈ eigensystemGrading ℋ 1) (k : ℕ) :
    (2 : ℂ)⁻¹ • formalBracketSeries Ψ Ψ k = -mkEigensystem 0 0 0
      (∑ m ∈ Finset.range (k + 1), compScalarGhost (Ψ m) • compTheta (Ψ (k - m))) 0 0 := by
  have hterm (m : ℕ) : eigensystemBracket ℋ (Ψ m) (Ψ (k - m)) =
      -mkEigensystem 0 0 0 (compScalarGhost (Ψ (k - m)) • compTheta (Ψ m) +
        compScalarGhost (Ψ m) • compTheta (Ψ (k - m))) 0 0 := by
    conv_lhs => rw [gradeOne_eq_mkEigensystem (hΨ m), gradeOne_eq_mkEigensystem (hΨ (k - m))]
    exact eigensystemBracket_gradeOne _ _ _ _ _ _
  have hrefl : (∑ m ∈ Finset.range (k + 1), compScalarGhost (Ψ (k - m)) • compTheta (Ψ m)) =
      ∑ m ∈ Finset.range (k + 1), compScalarGhost (Ψ m) • compTheta (Ψ (k - m)) := by
    conv_lhs => rw [← Finset.sum_range_reflect
      (fun m ↦ compScalarGhost (Ψ (k - m)) • compTheta (Ψ m)) (k + 1)]
    exact Finset.sum_congr rfl fun m hm ↦ by
      simp [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  rw [eigensystem_ext_iff]
  simp only [formalBracketSeries_apply, map_smul, map_sum, map_neg, hterm, comp1_mkEigensystem,
    compTheta_mkEigensystem, compGhost_mkEigensystem, compGhostTheta_mkEigensystem,
    compScalar0_mkEigensystem, compScalarGhost_mkEigensystem, Finset.sum_const_zero, smul_zero,
    neg_zero, true_and, and_true]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hrefl, ← two_smul ℂ, smul_neg,
    smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul]

end AlgebraicSeries

section NormedPerturbedMC

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [NormedSpace ℂ ℋ]

/-- If `H₀ ψ₀ = E₀ • ψ₀`, then `unperturbedMC ψ₀ E₀` belongs to `eigensystemMCSet H₀`. -/
theorem unperturbedMC_mem_eigensystemMCSet (H₀ : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} {E₀ : ℂ}
    (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀) : unperturbedMC ψ₀ E₀ ∈ eigensystemMCSet (H₀ : ℋ →ₗ[ℂ] ℋ) :=
  (unperturbedMC_mem_eigensystemMCSet_iff (H₀ : ℋ →ₗ[ℂ] ℋ) ψ₀ E₀).mpr hψ₀eig

/-- Bridge identifying `twistedDiff H₀ ψ₀ E₀` with `eigensystemTwistedDiff` at `(θ ψ₀, c E₀)`. -/
theorem twistedDiff_eq_eigensystemTwistedDiff (H₀ : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ) :
    twistedDiff H₀ ψ₀ E₀ =
      eigensystemTwistedDiff (H₀ : ℋ →ₗ[ℂ] ℋ) (mkEigensystem 0 ψ₀ 0 0 0 E₀) := by
  rw [twistedDiff_def, eigensystemTwistedDiff_def]

/-- Pointwise decomposition `Q̃₀ Φ = Q₀ Φ + {Ψ₀, Φ}` for `twistedDiff`. -/
theorem twistedDiff_apply_eq_add_bracket (H₀ : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (Φ : EigensystemSuperspace ℋ) : twistedDiff H₀ ψ₀ E₀ Φ =
      eigensystemDiff (H₀ : ℋ →ₗ[ℂ] ℋ) Φ + eigensystemBracket ℋ (unperturbedMC ψ₀ E₀) Φ := by
  rw [twistedDiff_eq_eigensystemTwistedDiff, unperturbedMC_def, eigensystemTwistedDiff_apply]

/-- Perturbation differential `Q₁ = diag(c V, 0)` induced by a bounded perturbation `V`. -/
noncomputable def pertDiff (V : ℋ →L[ℂ] ℋ) :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ := eigensystemDiff (V : ℋ →ₗ[ℂ] ℋ)
theorem pertDiff_def (V : ℋ →L[ℂ] ℋ) : pertDiff V = eigensystemDiff (V : ℋ →ₗ[ℂ] ℋ) := by rfl
@[simp] theorem pertDiff_mkEigensystem (V : ℋ →L[ℂ] ℋ) (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    pertDiff V (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) = mkEigensystem 0 0 (V ψ₁) (V ψ₂) 0 0 := by
  rw [pertDiff_def, eigensystemDiff_mkEigensystem]; rfl

/-- `pertDiff V` raises the `ℤ`-degree by `1` on `EigensystemSuperspace ℋ`. -/
theorem pertDiff_mem_grading (V : ℋ →L[ℂ] ℋ) {p : ℤ} {Ψ : EigensystemSuperspace ℋ}
    (hΨ : Ψ ∈ eigensystemGrading ℋ p) : pertDiff V Ψ ∈ eigensystemGrading ℋ (p + 1) := by
  rw [pertDiff_def]; exact (isDGLieAlgebra_eigensystem (V : ℋ →ₗ[ℂ] ℋ)).map_mem hΨ

/-- Order-`k` coefficient of `Q₀ Ψ(λ) + λ Q₁ Ψ(λ) + (1/2) {Ψ(λ), Ψ(λ)}`. -/
noncomputable def formalPerturbedMCCurvature (H₀ V : ℋ →L[ℂ] ℋ)
    (Ψ : FormalEigensystemSeries ℋ) : FormalEigensystemSeries ℋ
  | 0 => eigensystemDiff (H₀ : ℋ →ₗ[ℂ] ℋ) (Ψ 0) + (2 : ℂ)⁻¹ • eigensystemBracket ℋ (Ψ 0) (Ψ 0)
  | k + 1 => eigensystemDiff (H₀ : ℋ →ₗ[ℂ] ℋ) (Ψ (k + 1)) + pertDiff V (Ψ k) +
      (2 : ℂ)⁻¹ • formalBracketSeries Ψ Ψ (k + 1)
@[simp] theorem formalPerturbedMCCurvature_zero (H₀ V : ℋ →L[ℂ] ℋ)
    (Ψ : FormalEigensystemSeries ℋ) : formalPerturbedMCCurvature H₀ V Ψ 0 =
      eigensystemDiff (H₀ : ℋ →ₗ[ℂ] ℋ) (Ψ 0) + (2 : ℂ)⁻¹ • eigensystemBracket ℋ (Ψ 0) (Ψ 0) := by
  rfl
@[simp] theorem formalPerturbedMCCurvature_succ (H₀ V : ℋ →L[ℂ] ℋ)
    (Ψ : FormalEigensystemSeries ℋ) (k : ℕ) : formalPerturbedMCCurvature H₀ V Ψ (k + 1) =
      eigensystemDiff (H₀ : ℋ →ₗ[ℂ] ℋ) (Ψ (k + 1)) + pertDiff V (Ψ k) +
        (2 : ℂ)⁻¹ • formalBracketSeries Ψ Ψ (k + 1) := by rfl

/-- Scalar `PowerSeries ℂ` evaluation of `formalPerturbedMCCurvature`, realizing `λ` as
multiplication by `PowerSeries.X`. -/
theorem evalFormalSeries_formalPerturbedMCCurvature (H₀ V : ℋ →L[ℂ] ℋ)
    (Ψ : FormalEigensystemSeries ℋ) (l : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ) :
    evalFormalSeries l (formalPerturbedMCCurvature H₀ V Ψ) =
      evalFormalSeries (l.comp (eigensystemDiff (H₀ : ℋ →ₗ[ℂ] ℋ))) Ψ +
        PowerSeries.X * evalFormalSeries (l.comp (pertDiff V)) Ψ +
        (2 : ℂ)⁻¹ • evalFormalSeries l (formalBracketSeries Ψ Ψ) := by
  ext (_ | k)
  · simp
  · simp only [coeff_evalFormalSeries, formalPerturbedMCCurvature_succ, map_add, map_smul,
      LinearMap.comp_apply, PowerSeries.coeff_succ_X_mul, smul_eq_mul]

/-- Formal perturbed Maurer--Cartan predicate: every coefficient `Ψ k` has Grassmann degree `1`
and `Q₀ Ψ(λ) + λ Q₁ Ψ(λ) + (1/2) {Ψ(λ), Ψ(λ)} = 0` holds at every order `k : ℕ`. -/
def IsFormalPerturbedMC (H₀ V : ℋ →L[ℂ] ℋ) (Ψ : FormalEigensystemSeries ℋ) : Prop :=
  (∀ k : ℕ, Ψ k ∈ eigensystemGrading ℋ 1) ∧ ∀ k : ℕ, formalPerturbedMCCurvature H₀ V Ψ k = 0
theorem isFormalPerturbedMC_def (H₀ V : ℋ →L[ℂ] ℋ) (Ψ : FormalEigensystemSeries ℋ) :
    IsFormalPerturbedMC H₀ V Ψ = ((∀ k : ℕ, Ψ k ∈ eigensystemGrading ℋ 1) ∧
      ∀ k : ℕ, formalPerturbedMCCurvature H₀ V Ψ k = 0) := by rfl

/-- Characterization of `IsFormalPerturbedMC` in `PowerSeries ℂ` via all scalar linear
functionals `l : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ`. -/
theorem isFormalPerturbedMC_iff_evalFormalSeries (H₀ V : ℋ →L[ℂ] ℋ)
    (Ψ : FormalEigensystemSeries ℋ) :
    IsFormalPerturbedMC H₀ V Ψ ↔ (∀ k : ℕ, Ψ k ∈ eigensystemGrading ℋ 1) ∧
      ∀ l : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ,
        evalFormalSeries (l.comp (eigensystemDiff (H₀ : ℋ →ₗ[ℂ] ℋ))) Ψ +
          PowerSeries.X * evalFormalSeries (l.comp (pertDiff V)) Ψ +
          (2 : ℂ)⁻¹ • evalFormalSeries l (formalBracketSeries Ψ Ψ) = 0 := by
  rw [isFormalPerturbedMC_def, ← evalFormalSeries_eq_zero_iff]
  simp only [evalFormalSeries_formalPerturbedMCCurvature]

private lemma formalPerturbedMCCurvature_zero_of_gradeOne (H₀ V : ℋ →L[ℂ] ℋ)
    {Ψ : FormalEigensystemSeries ℋ} (hΨ : ∀ k : ℕ, Ψ k ∈ eigensystemGrading ℋ 1) :
    formalPerturbedMCCurvature H₀ V Ψ 0 =
      mkEigensystem 0 0 0
        (H₀ (compTheta (Ψ 0)) - compScalarGhost (Ψ 0) • compTheta (Ψ 0)) 0 0 := by
  have h0 := half_smul_formalBracketSeries_of_gradeOne hΨ 0
  rw [formalBracketSeries_apply, Finset.range_one, Finset.sum_singleton] at h0
  rw [formalPerturbedMCCurvature_zero, h0]
  conv_lhs => rw [gradeOne_eq_mkEigensystem (hΨ 0)]
  simp [sub_eq_add_neg]

private lemma formalPerturbedMCCurvature_succ_of_gradeOne (H₀ V : ℋ →L[ℂ] ℋ)
    {Ψ : FormalEigensystemSeries ℋ} (hΨ : ∀ k : ℕ, Ψ k ∈ eigensystemGrading ℋ 1) (k : ℕ) :
    formalPerturbedMCCurvature H₀ V Ψ (k + 1) =
      mkEigensystem 0 0 0 (H₀ (compTheta (Ψ (k + 1))) + V (compTheta (Ψ k)) -
        ∑ m ∈ Finset.range (k + 2), compScalarGhost (Ψ m) • compTheta (Ψ (k + 1 - m))) 0 0 := by
  rw [formalPerturbedMCCurvature_succ, half_smul_formalBracketSeries_of_gradeOne hΨ (k + 1)]
  conv_lhs => rw [gradeOne_eq_mkEigensystem (hΨ (k + 1)), gradeOne_eq_mkEigensystem (hΨ k)]
  simp [sub_eq_add_neg]

/-- Equivalence between `IsFormalPerturbedMC H₀ V Ψ` and the formal power-series eigenvalue
identity `((H₀ + X V) ψ(X) = E(X) ψ(X))` in `PowerSeries ℂ` paired with all `f : ℋ →ₗ[ℂ] ℂ`. -/
theorem isFormalPerturbedMC_iff_powerSeries_eigenvalue (H₀ V : ℋ →L[ℂ] ℋ)
    (Ψ : FormalEigensystemSeries ℋ) :
    IsFormalPerturbedMC H₀ V Ψ ↔
      (∀ k : ℕ, Ψ k ∈ eigensystemGrading ℋ 1) ∧
        ∀ f : ℋ →ₗ[ℂ] ℂ,
          evalFormalSeries (f.comp (H₀.toLinearMap.comp compTheta)) Ψ +
              PowerSeries.X * evalFormalSeries (f.comp (V.toLinearMap.comp compTheta)) Ψ =
            evalFormalSeries compScalarGhost Ψ * evalFormalSeries (f.comp compTheta) Ψ := by
  rw [isFormalPerturbedMC_def]; refine and_congr_right fun hΨ ↦ ?_
  have hcoeff_mul (f : ℋ →ₗ[ℂ] ℂ) (k : ℕ) :
      PowerSeries.coeff k
          (evalFormalSeries compScalarGhost Ψ * evalFormalSeries (f.comp compTheta) Ψ) =
        f (∑ m ∈ Finset.range (k + 1), compScalarGhost (Ψ m) • compTheta (Ψ (k - m))) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (evalFormalSeries compScalarGhost Ψ) *
        PowerSeries.coeff j (evalFormalSeries (f.comp compTheta) Ψ)) k, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [smul_eq_mul]
  constructor
  · intro hcurv f; ext k; cases k with
    | zero =>
      have h0 := hcurv 0
      rw [formalPerturbedMCCurvature_zero_of_gradeOne H₀ V hΨ,
        ← mkEigensystem_zero (ℋ := ℋ), mkEigensystem_inj] at h0
      have hm := hcoeff_mul f 0; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hm
      simpa [hm] using congrArg f (sub_eq_zero.mp h0.2.2.2.1)
    | succ k =>
      have hk := hcurv (k + 1)
      rw [formalPerturbedMCCurvature_succ_of_gradeOne H₀ V hΨ k,
        ← mkEigensystem_zero (ℋ := ℋ), mkEigensystem_inj] at hk
      simpa [hcoeff_mul f (k + 1), map_add] using congrArg f (sub_eq_zero.mp hk.2.2.2.1)
  · rintro hf (_ | k)
    · rw [formalPerturbedMCCurvature_zero_of_gradeOne H₀ V hΨ,
        ← mkEigensystem_zero (ℋ := ℋ), mkEigensystem_inj]
      refine ⟨rfl, rfl, rfl, (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_, rfl, rfl⟩
      simpa [hcoeff_mul f 0, sub_eq_zero] using congrArg (PowerSeries.coeff 0) (hf f)
    · rw [formalPerturbedMCCurvature_succ_of_gradeOne H₀ V hΨ k,
        ← mkEigensystem_zero (ℋ := ℋ), mkEigensystem_inj]
      refine ⟨rfl, rfl, rfl, (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_, rfl, rfl⟩
      simpa [hcoeff_mul f (k + 1), map_add, sub_eq_zero] using
        congrArg (PowerSeries.coeff (k + 1)) (hf f)

/-! ### 2. Relative Twisted Equation, Obstruction Vanishing & Homotopy Inversion -/

private lemma sum_range_succ_eq_zero_add_Ico_add_last {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.range (k + 1), g m = g 0 + (∑ m ∈ Finset.Ico 1 k, g m) + g k := by
  rcases k with _ | n; · omega
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]

/-- Order-by-order relative twisted equation: when `Ψ 0 = unperturbedMC ψ₀ E₀` with
`H₀ ψ₀ = E₀ • ψ₀` and every higher coefficient lies in `eigensystemGrading ℋ 1`,
`IsFormalPerturbedMC H₀ V Ψ` holds iff for every `k ≥ 1`,
`twistedDiff H₀ ψ₀ E₀ (Ψ k) = -pertDiff V (Ψ (k - 1)) - (1/2) ∑_{m=1}^{k-1} {Ψ m, Ψ (k - m)}`. -/
theorem isFormalPerturbedMC_iff_twistedDiff_eq (H₀ V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} {E₀ : ℂ}
    (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀) {Ψ : FormalEigensystemSeries ℋ}
    (hΨ₀ : Ψ 0 = unperturbedMC ψ₀ E₀) (hΨ₁ : ∀ k : ℕ, Ψ (k + 1) ∈ eigensystemGrading ℋ 1) :
    IsFormalPerturbedMC H₀ V Ψ ↔
      ∀ k : ℕ, 1 ≤ k →
        twistedDiff H₀ ψ₀ E₀ (Ψ k) =
          -pertDiff V (Ψ (k - 1)) -
            (2 : ℂ)⁻¹ • ∑ m ∈ Finset.Ico 1 k, eigensystemBracket ℋ (Ψ m) (Ψ (k - m)) := by
  have hΨdeg : ∀ k : ℕ, Ψ k ∈ eigensystemGrading ℋ 1 := fun
    | 0 => hΨ₀ ▸ unperturbedMC_mem_grading_one ψ₀ E₀ | k + 1 => hΨ₁ k
  have hcurv₀ : formalPerturbedMCCurvature H₀ V Ψ 0 = 0 := by
    rw [formalPerturbedMCCurvature_zero_of_gradeOne H₀ V hΨdeg, hΨ₀,
      compTheta_unperturbedMC, compScalarGhost_unperturbedMC, hψ₀eig, sub_self,
      mkEigensystem_zero]
  have hcurv_pos (k : ℕ) (hk : 1 ≤ k) : formalPerturbedMCCurvature H₀ V Ψ k =
      twistedDiff H₀ ψ₀ E₀ (Ψ k) + pertDiff V (Ψ (k - 1)) +
        (2 : ℂ)⁻¹ • ∑ m ∈ Finset.Ico 1 k, eigensystemBracket ℋ (Ψ m) (Ψ (k - m)) := by
    rcases k with _ | n; · omega
    rw [formalPerturbedMCCurvature_succ, Nat.add_sub_cancel, formalBracketSeries_apply,
      sum_range_succ_eq_zero_add_Ico_add_last _ hk, Nat.sub_zero, Nat.sub_self]
    have hsymm := eigensystemBracket_symm_of_odd
      (mem_eigensystemZ2Grading_one_iff.mpr (hΨdeg 0))
      (mem_eigensystemZ2Grading_one_iff.mpr (hΨdeg (n + 1)))
    rw [hsymm, hΨ₀, twistedDiff_apply_eq_add_bracket]; module
  rw [isFormalPerturbedMC_def]; simp only [hΨdeg, implies_true, true_and]
  refine ⟨fun hcurv k hk ↦ ?_, ?_⟩
  · have hk0 := hcurv k; rw [hcurv_pos k hk] at hk0
    exact eq_of_sub_eq_zero (by rw [← hk0]; abel)
  · rintro htw (_ | n)
    · exact hcurv₀
    · rw [hcurv_pos (n + 1) (Nat.succ_pos n), htw (n + 1) (Nat.succ_pos n)]; abel

private lemma obstruction_mem_grading_two_of_lt (V : ℋ →L[ℂ] ℋ) {Ψ : FormalEigensystemSeries ℋ}
    {k : ℕ} (hprev : Ψ (k - 1) ∈ eigensystemGrading ℋ 1)
    (hIco : ∀ m ∈ Finset.Ico 1 k,
      Ψ m ∈ eigensystemGrading ℋ 1 ∧ Ψ (k - m) ∈ eigensystemGrading ℋ 1) :
    -pertDiff V (Ψ (k - 1)) -
        (2 : ℂ)⁻¹ • ∑ m ∈ Finset.Ico 1 k, eigensystemBracket ℋ (Ψ m) (Ψ (k - m)) ∈
      eigensystemGrading ℋ 2 := by
  refine Submodule.sub_mem _ (Submodule.neg_mem _ (by simpa using pertDiff_mem_grading V hprev))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m hm ↦ ?_))
  simpa using (isDGLieAlgebra_eigensystem (0 : ℋ →ₗ[ℂ] ℋ)).bracket_mem (hIco m hm).1 (hIco m hm).2

/-- Grassmann-degree-`2` membership of `-Q₁ Ψ_{k-1} - (1/2) ∑_{m=1}^{k-1} {Ψ_m, Ψ_{k-m}}`
whenever `Ψ_m ∈ eigensystemGrading ℋ 1`. -/
theorem obstruction_mem_grading_two (V : ℋ →L[ℂ] ℋ) {Ψ : FormalEigensystemSeries ℋ}
    (hΨ : ∀ m : ℕ, Ψ m ∈ eigensystemGrading ℋ 1) (k : ℕ) :
    -pertDiff V (Ψ (k - 1)) -
        (2 : ℂ)⁻¹ • ∑ m ∈ Finset.Ico 1 k, eigensystemBracket ℋ (Ψ m) (Ψ (k - m)) ∈
      eigensystemGrading ℋ 2 :=
  obstruction_mem_grading_two_of_lt V (hΨ (k - 1)) fun m _ ↦ ⟨hΨ m, hΨ (k - m)⟩

/-- Every element of Grassmann degree `2` lies in the kernel of `twistedDiff H₀ ψ₀ E₀`. -/
theorem twistedDiff_eq_zero_of_mem_grading_two (H₀ : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    {R : EigensystemSuperspace ℋ} (hR : R ∈ eigensystemGrading ℋ 2) :
    twistedDiff H₀ ψ₀ E₀ R = 0 := by
  rw [gradeTwo_eq_mkEigensystem hR, twistedDiff_mkEigensystem]; simp

/-- Every order-`k` perturbative right-hand side is `\tilde{Q}_0`-closed. -/
theorem twistedDiff_obstruction_eq_zero (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    {Ψ : FormalEigensystemSeries ℋ} (hΨ : ∀ m : ℕ, Ψ m ∈ eigensystemGrading ℋ 1) (k : ℕ) :
    twistedDiff H₀ ψ₀ E₀
        (-pertDiff V (Ψ (k - 1)) -
          (2 : ℂ)⁻¹ • ∑ m ∈ Finset.Ico 1 k, eigensystemBracket ℋ (Ψ m) (Ψ (k - m))) = 0 :=
  twistedDiff_eq_zero_of_mem_grading_two H₀ ψ₀ E₀ (obstruction_mem_grading_two V hΨ k)

end NormedPerturbedMC

section HilbertHomotopy

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Every element of Grassmann degree `2` has zero projection onto `\tilde{Q}_0`-cohomology. -/
theorem eigensystemCohomologyProj_eq_zero_of_mem_grading_two (H₀ : ℋ →L[ℂ] ℋ) (E₀ : ℂ)
    {R : EigensystemSuperspace ℋ} (hR : R ∈ eigensystemGrading ℋ 2) :
    eigensystemCohomologyProj H₀ E₀ R = 0 := by
  let K := (H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).ker
  have : CompleteSpace K :=
    (isClosed_singleton.preimage (H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).continuous).completeSpace_coe
  rw [eigensystemCohomologyProj_eq_cohomologyProj H₀ E₀ K rfl]
  rcases mem_eigensystemGrading_two_iff.mp hR with ⟨h1, _, h3, _, _⟩
  exact cohomologyProj_eq_zero_of_orthogonal K
    (by rw [h1]; exact Submodule.zero_mem _) (by rw [h3]; exact Submodule.zero_mem _)

/-- Vanishing of the order-`k` perturbative obstruction in `\tilde{Q}_0`-cohomology. -/
theorem obstruction_cohomologyProj_eq_zero (H₀ V : ℋ →L[ℂ] ℋ) (E₀ : ℂ)
    {Ψ : FormalEigensystemSeries ℋ} (hΨ : ∀ m : ℕ, Ψ m ∈ eigensystemGrading ℋ 1) (k : ℕ) :
    eigensystemCohomologyProj H₀ E₀
        (-pertDiff V (Ψ (k - 1)) -
          (2 : ℂ)⁻¹ • ∑ m ∈ Finset.Ico 1 k, eigensystemBracket ℋ (Ψ m) (Ψ (k - m))) = 0 :=
  eigensystemCohomologyProj_eq_zero_of_mem_grading_two H₀ E₀ (obstruction_mem_grading_two V hΨ k)

/-- Unperturbed contracting homotopy `h₀` constructed from `G₀ = eigensystemGreen H₀ E₀ hclosed₀`
and `Y₀ = ⟪ψ₀, ·⟫_ℂ`. -/
noncomputable def unperturbedHomotopy (H₀ : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ :=
  eigensystemHomotopy (eigensystemGreen H₀ E₀ hclosed₀ : ℋ →ₗ[ℂ] ℋ) (innerSL ℂ ψ₀ : ℋ →ₗ[ℂ] ℂ)
theorem unperturbedHomotopy_def (H₀ : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ =
      eigensystemHomotopy (eigensystemGreen H₀ E₀ hclosed₀ : ℋ →ₗ[ℂ] ℋ)
        (innerSL ℂ ψ₀ : ℋ →ₗ[ℂ] ℂ) := by rfl
@[simp] theorem unperturbedHomotopy_mkEigensystem (H₀ : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem (eigensystemGreen H₀ E₀ hclosed₀ ψ₃)
        (eigensystemGreen H₀ E₀ hclosed₀ ψ₄) 0 0 ⟪ψ₀, ψ₂⟫_ℂ (-⟪ψ₀, ψ₄⟫_ℂ) := by
  rw [unperturbedHomotopy_def, eigensystemHomotopy_mkEigensystem]; rfl

/-- Nilpotency `h₀ (h₀ Ψ) = 0` when `H₀ ψ₀ = E₀ • ψ₀`. -/
theorem unperturbedHomotopy_sq_zero (H₀ : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} {E₀ : ℂ}
    (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (Ψ : EigensystemSuperspace ℋ) :
    unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ Ψ) = 0 := by
  rw [unperturbedHomotopy_def]; exact eigensystemHomotopy_sq_zero H₀ hψ₀eig hclosed₀ Ψ

/-- Any ansatz element `(θ φ, c ε)` has zero `\tilde{Q}_0`-cohomology projection. -/
@[simp] theorem eigensystemCohomologyProj_mkEigensystem_ansatz (H₀ : ℋ →L[ℂ] ℋ) (E₀ : ℂ)
    (φ : ℋ) (ε : ℂ) : eigensystemCohomologyProj H₀ E₀ (mkEigensystem 0 φ 0 0 0 ε) = 0 := by
  let K := (H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).ker
  have : CompleteSpace K :=
    (isClosed_singleton.preimage (H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).continuous).completeSpace_coe
  rw [eigensystemCohomologyProj_eq_cohomologyProj H₀ E₀ K rfl, cohomologyProj_mkEigensystem]; simp

/-- A normalized ansatz element `(θ φ, c ε)` with `⟪ψ₀, φ⟫_ℂ = 0` lies in `ker h₀`. -/
theorem unperturbedHomotopy_mkEigensystem_eq_zero_of_inner_eq_zero (H₀ : ℋ →L[ℂ] ℋ)
    {ψ₀ : ℋ} (E₀ : ℂ) (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    {φ : ℋ} (hφ : ⟪ψ₀, φ⟫_ℂ = 0) (ε : ℂ) :
    unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (mkEigensystem 0 φ 0 0 0 ε) = 0 := by simp [hφ]

/-- Action of `h₀ ∘ Q̃₀` on a general ansatz `(θ φ, c ε)`, subtracting `(θ Π_{K₀} φ, 0)`. -/
theorem homotopy_twistedDiff_mkEigensystem_sub {H₀ : ℋ →L[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    {ψ₀ : ℋ} (hψ₀norm : ‖ψ₀‖ = 1) {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hK₀ : (H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ₀})
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (φ : ℋ) (ε : ℂ) :
    unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (twistedDiff H₀ ψ₀ E₀ (mkEigensystem 0 φ 0 0 0 ε)) =
      mkEigensystem 0 (φ - ⟪ψ₀, φ⟫_ℂ • ψ₀) 0 0 0 ε := by
  have hanti := eigensystemHomotopy_anticomm_apply hH₀ hψ₀norm hψ₀eig hK₀ hclosed₀
    (mkEigensystem 0 φ 0 0 0 ε)
  dsimp only at hanti
  rw [← unperturbedHomotopy_def, eigensystemCohomologyProj_mkEigensystem_ansatz,
    sub_zero] at hanti
  have hfirst : twistedDiff H₀ ψ₀ E₀
      (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (mkEigensystem 0 φ 0 0 0 ε)) =
      mkEigensystem 0 (⟪ψ₀, φ⟫_ℂ • ψ₀) 0 0 0 0 := by simp
  rw [hfirst] at hanti; simpa using eq_sub_of_add_eq' hanti

/-- Left-inverse `h₀ (Q̃₀ Φ) = Φ` on normalized ansätze `Φ = (θ φ, c ε)` with `⟪ψ₀, φ⟫_ℂ = 0`. -/
theorem homotopy_twistedDiff_eq_self {H₀ : ℋ →L[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    {ψ₀ : ℋ} (hψ₀norm : ‖ψ₀‖ = 1) {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hK₀ : (H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ₀})
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    {φ : ℋ} (hφ : ⟪ψ₀, φ⟫_ℂ = 0) (ε : ℂ) :
    unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (twistedDiff H₀ ψ₀ E₀ (mkEigensystem 0 φ 0 0 0 ε)) =
      mkEigensystem 0 φ 0 0 0 ε := by
  rw [homotopy_twistedDiff_mkEigensystem_sub hH₀ hψ₀norm hψ₀eig hK₀ hclosed₀ φ ε,
    hφ, zero_smul, sub_zero]

/-- Right-inverse property `Q̃₀ (h₀ R) = R` for any Grassmann-degree-`2` element `R ∈ ℋ̂₂`. -/
theorem twistedDiff_homotopy_eq_self {H₀ : ℋ →L[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    {ψ₀ : ℋ} (hψ₀norm : ‖ψ₀‖ = 1) {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hK₀ : (H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ₀})
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    {R : EigensystemSuperspace ℋ} (hR : R ∈ eigensystemGrading ℋ 2) :
    twistedDiff H₀ ψ₀ E₀ (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ R) = R := by
  have hanti := eigensystemHomotopy_anticomm_apply hH₀ hψ₀norm hψ₀eig hK₀ hclosed₀ R
  dsimp only at hanti
  rw [← unperturbedHomotopy_def, twistedDiff_eq_zero_of_mem_grading_two H₀ ψ₀ E₀ hR, map_zero,
    add_zero, eigensystemCohomologyProj_eq_zero_of_mem_grading_two H₀ E₀ hR, sub_zero] at hanti
  exact hanti

end HilbertHomotopy

/-! ### 3. Perturbation Recurrence Relation & Main Equivalence Theorem -/

section PerturbationRecurrence

/-- Abstract strong recursion `Ψ^{(0)} = Ψ₀`,
`Ψ^{(k+1)} = -h₀ (Q₁ Ψ^{(k)}) - (1/2) h₀ ∑_{m=1}^k {Ψ^{(m)}, Ψ^{(k+1-m)}}`. -/
noncomputable def pertCorrectionAux {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) : ℕ → EigensystemSuperspace ℋ
  | 0 => Ψ₀
  | k + 1 => -h₀ (Q₁ (pertCorrectionAux h₀ Q₁ Ψ₀ k)) -
      (2 : ℂ)⁻¹ • h₀ (∑ m ∈ (Finset.Ico 1 (k + 1)).attach,
        eigensystemBracket ℋ (pertCorrectionAux h₀ Q₁ Ψ₀ m.1)
          (pertCorrectionAux h₀ Q₁ Ψ₀ (k + 1 - m.1)))
termination_by k => k
decreasing_by
  · omega
  · exact (Finset.mem_Ico.mp m.2).2
  · have hm := (Finset.mem_Ico.mp m.2).1; omega

@[simp] theorem pertCorrectionAux_zero {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) :
    pertCorrectionAux h₀ Q₁ Ψ₀ 0 = Ψ₀ := by rw [pertCorrectionAux]

/-- Clean step equation for `pertCorrectionAux` summed over `Finset.Ico 1 (k + 1)`. -/
theorem pertCorrectionAux_succ {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) (k : ℕ) :
    pertCorrectionAux h₀ Q₁ Ψ₀ (k + 1) = -h₀ (Q₁ (pertCorrectionAux h₀ Q₁ Ψ₀ k)) -
      (2 : ℂ)⁻¹ • h₀ (∑ m ∈ Finset.Ico 1 (k + 1),
        eigensystemBracket ℋ (pertCorrectionAux h₀ Q₁ Ψ₀ m)
          (pertCorrectionAux h₀ Q₁ Ψ₀ (k + 1 - m))) := by
  conv_lhs => rw [pertCorrectionAux]
  rw [Finset.sum_attach (Finset.Ico 1 (k + 1))
    (fun m ↦ eigensystemBracket ℋ (pertCorrectionAux h₀ Q₁ Ψ₀ m)
      (pertCorrectionAux h₀ Q₁ Ψ₀ (k + 1 - m)))]

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

section RecurrenceDefs

variable (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
  (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))

/-- Order-`k` perturbative eigensystem correction `Ψ^{(k)} ∈ EigensystemSuperspace ℋ`
determined recursively from `(H₀, V, ψ₀, E₀)`. -/
noncomputable def pertCorrection (k : ℕ) : EigensystemSuperspace ℋ :=
  pertCorrectionAux (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀) (pertDiff V) (unperturbedMC ψ₀ E₀) k
theorem pertCorrection_def (k : ℕ) : pertCorrection H₀ V ψ₀ E₀ hclosed₀ k =
    pertCorrectionAux (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀) (pertDiff V)
      (unperturbedMC ψ₀ E₀) k := by rfl
@[simp] theorem pertCorrection_zero :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ 0 = unperturbedMC ψ₀ E₀ := by simp [pertCorrection_def]

/-- Successor recurrence relation for `pertCorrection` at order `k + 1`. -/
theorem pertCorrection_succ (k : ℕ) :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ (k + 1) =
      -unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (pertDiff V (pertCorrection H₀ V ψ₀ E₀ hclosed₀ k)) -
        (2 : ℂ)⁻¹ • unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (∑ m ∈ Finset.Ico 1 (k + 1),
          eigensystemBracket ℋ (pertCorrection H₀ V ψ₀ E₀ hclosed₀ m)
            (pertCorrection H₀ V ψ₀ E₀ hclosed₀ (k + 1 - m))) := by
  rw [pertCorrection_def]; exact pertCorrectionAux_succ _ _ _ k

/-- Positive-order recurrence relation `Ψ^{(k)} = -h₀ Q₁ Ψ^{(k-1)} - (1/2) h₀ ∑_{m=1}^{k-1}
{Ψ^{(m)}, Ψ^{(k-m)}}` for `k ≥ 1`. -/
theorem pertCorrection_of_pos {k : ℕ} (hk : 1 ≤ k) :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ k =
      -unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀
          (pertDiff V (pertCorrection H₀ V ψ₀ E₀ hclosed₀ (k - 1))) -
        (2 : ℂ)⁻¹ • unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (∑ m ∈ Finset.Ico 1 k,
          eigensystemBracket ℋ (pertCorrection H₀ V ψ₀ E₀ hclosed₀ m)
            (pertCorrection H₀ V ψ₀ E₀ hclosed₀ (k - m))) := by
  rcases k with _ | n; · omega
  simpa using pertCorrection_succ H₀ V ψ₀ E₀ hclosed₀ n

/-- Order-`k` eigenfunction correction `ψ^{(k)} = compTheta (Ψ^{(k)}) ∈ ℋ`. -/
noncomputable def pertWavefn (k : ℕ) : ℋ := compTheta (pertCorrection H₀ V ψ₀ E₀ hclosed₀ k)
theorem pertWavefn_def (k : ℕ) :
    pertWavefn H₀ V ψ₀ E₀ hclosed₀ k = compTheta (pertCorrection H₀ V ψ₀ E₀ hclosed₀ k) := by rfl
@[simp] theorem pertWavefn_zero :
    pertWavefn H₀ V ψ₀ E₀ hclosed₀ 0 = ψ₀ := by simp [pertWavefn_def]

/-- Order-`k` eigenvalue correction `E^{(k)} = compScalarGhost (Ψ^{(k)}) ∈ ℂ`. -/
noncomputable def pertEnergy (k : ℕ) : ℂ := compScalarGhost (pertCorrection H₀ V ψ₀ E₀ hclosed₀ k)
theorem pertEnergy_def (k : ℕ) :
    pertEnergy H₀ V ψ₀ E₀ hclosed₀ k =
      compScalarGhost (pertCorrection H₀ V ψ₀ E₀ hclosed₀ k) := by rfl
@[simp] theorem pertEnergy_zero :
    pertEnergy H₀ V ψ₀ E₀ hclosed₀ 0 = E₀ := by simp [pertEnergy_def]

private lemma pertCorrection_succ_eq_homotopy_obstruction (k : ℕ) :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ (k + 1) = unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀
      (-pertDiff V (pertCorrection H₀ V ψ₀ E₀ hclosed₀ k) -
        (2 : ℂ)⁻¹ • ∑ m ∈ Finset.Ico 1 (k + 1),
          eigensystemBracket ℋ (pertCorrection H₀ V ψ₀ E₀ hclosed₀ m)
            (pertCorrection H₀ V ψ₀ E₀ hclosed₀ (k + 1 - m))) := by
  rw [pertCorrection_succ, map_sub, map_neg, map_smul]

/-- Every perturbative correction `pertCorrection H₀ V ψ₀ E₀ hclosed₀ k` lies in the pure
`(θ ψ^{(k)}, c E^{(k)})` sector without ghost-vector `c ℋ` or even components. -/
theorem pertCorrection_eq_mkEigensystem (k : ℕ) :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ k = mkEigensystem 0 (pertWavefn H₀ V ψ₀ E₀ hclosed₀ k)
      0 0 0 (pertEnergy H₀ V ψ₀ E₀ hclosed₀ k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | n
    · simp [unperturbedMC_def]
    · have hmem (j : ℕ) (hj : j < n + 1) :
          pertCorrection H₀ V ψ₀ E₀ hclosed₀ j ∈ eigensystemGrading ℋ 1 := by
        rw [ih j hj]; exact mkEigensystem_mem_grading_one _ _ _
      have hobs := obstruction_mem_grading_two_of_lt V (k := n + 1)
        (hmem n (Nat.lt_succ_self n)) fun m hm ↦ by
          have hm1 := (Finset.mem_Ico.mp hm).1
          exact ⟨hmem m (Finset.mem_Ico.mp hm).2, hmem (n + 1 - m) (by omega)⟩
      rw [Nat.add_sub_cancel] at hobs
      have hform := pertCorrection_succ_eq_homotopy_obstruction H₀ V ψ₀ E₀ hclosed₀ n
      rw [gradeTwo_eq_mkEigensystem hobs, unperturbedHomotopy_mkEigensystem, map_zero] at hform
      rw [eigensystem_ext_iff, pertWavefn_def, pertEnergy_def]; simp [hform]

@[simp] theorem pertCorrection_mem_grading_one (k : ℕ) :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ k ∈ eigensystemGrading ℋ 1 := by
  rw [pertCorrection_eq_mkEigensystem]; exact mkEigensystem_mem_grading_one _ _ _

end RecurrenceDefs

/-- All positive-order wave-function corrections `ψ^{(k+1)}` are orthogonal to `ψ₀`. -/
theorem inner_pertWavefn_succ (H₀ V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (k : ℕ) :
    ⟪ψ₀, pertWavefn H₀ V ψ₀ E₀ hclosed₀ (k + 1)⟫_ℂ = 0 := by
  rw [pertWavefn_def, pertCorrection_succ_eq_homotopy_obstruction]
  set R := -pertDiff V (pertCorrection H₀ V ψ₀ E₀ hclosed₀ k) -
    (2 : ℂ)⁻¹ • ∑ m ∈ Finset.Ico 1 (k + 1),
      eigensystemBracket ℋ (pertCorrection H₀ V ψ₀ E₀ hclosed₀ m)
        (pertCorrection H₀ V ψ₀ E₀ hclosed₀ (k + 1 - m))
  conv_lhs => rw [eigensystem_decompose R]
  rw [unperturbedHomotopy_mkEigensystem, compTheta_mkEigensystem]
  exact innerSL_eigensystemGreen_apply H₀ hψ₀eig hclosed₀ (compGhostTheta R)

/-- Intermediate normalization `⟪ψ₀, ψ^{(k)}⟫_ℂ = δ_{k,0}` at every order `k : ℕ`. -/
theorem inner_pertWavefn (H₀ V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} (hψ₀norm : ‖ψ₀‖ = 1) {E₀ : ℂ}
    (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (k : ℕ) :
    ⟪ψ₀, pertWavefn H₀ V ψ₀ E₀ hclosed₀ k⟫_ℂ = if k = 0 then 1 else 0 := by
  rcases k with _ | n
  · simp [inner_self_eq_norm_sq_to_K, hψ₀norm]
  · simp [inner_pertWavefn_succ H₀ V hψ₀eig hclosed₀ n]

/-- The recursively constructed series `pertCorrection` solves `IsFormalPerturbedMC H₀ V`. -/
theorem isFormalPerturbedMC_pertCorrection {H₀ : ℋ →L[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    (V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} (hψ₀norm : ‖ψ₀‖ = 1) {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hK₀ : (H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ₀})
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    IsFormalPerturbedMC H₀ V (pertCorrection H₀ V ψ₀ E₀ hclosed₀) := by
  rw [isFormalPerturbedMC_iff_twistedDiff_eq H₀ V hψ₀eig (pertCorrection_zero H₀ V ψ₀ E₀ hclosed₀)
    (fun k ↦ pertCorrection_mem_grading_one H₀ V ψ₀ E₀ hclosed₀ (k + 1))]
  rintro (_ | n) hk; · omega
  rw [Nat.add_sub_cancel, pertCorrection_succ_eq_homotopy_obstruction]
  exact twistedDiff_homotopy_eq_self hH₀ hψ₀norm hψ₀eig hK₀ hclosed₀
    (obstruction_mem_grading_two V (pertCorrection_mem_grading_one H₀ V ψ₀ E₀ hclosed₀) (n + 1))

/-- **Main Equivalence Theorem**: a formal series `Ψ` with `Ψ 0 = unperturbedMC ψ₀ E₀` and
normalized ansatz `Ψ k = (θ ψ_k, c E_k)`, `⟪ψ₀, ψ_k⟫_ℂ = 0` for all `k ≥ 1` satisfies
`IsFormalPerturbedMC H₀ V Ψ` iff `∀ k : ℕ, Ψ k = pertCorrection H₀ V ψ₀ E₀ hclosed₀ k`. -/
theorem isFormalPerturbedMC_iff_eq_pertCorrection {H₀ : ℋ →L[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    (V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} (hψ₀norm : ‖ψ₀‖ = 1) {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hK₀ : (H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ₀})
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    {Ψ : FormalEigensystemSeries ℋ} (hΨ₀ : Ψ 0 = unperturbedMC ψ₀ E₀)
    (hΨansatz : ∀ k : ℕ, 1 ≤ k →
      ∃ ψ_k : ℋ, ∃ E_k : ℂ, Ψ k = mkEigensystem 0 ψ_k 0 0 0 E_k ∧ ⟪ψ₀, ψ_k⟫_ℂ = 0) :
    IsFormalPerturbedMC H₀ V Ψ ↔ ∀ k : ℕ, Ψ k = pertCorrection H₀ V ψ₀ E₀ hclosed₀ k := by
  refine ⟨fun hMC ↦ ?_, fun hEq ↦ funext hEq ▸
    isFormalPerturbedMC_pertCorrection hH₀ V hψ₀norm hψ₀eig hK₀ hclosed₀⟩
  have hΨ₁ (n : ℕ) : Ψ (n + 1) ∈ eigensystemGrading ℋ 1 := by
    rcases hΨansatz (n + 1) (Nat.succ_pos n) with ⟨_, _, hEq, _⟩
    rw [hEq]; exact mkEigensystem_mem_grading_one _ _ _
  have htw := (isFormalPerturbedMC_iff_twistedDiff_eq H₀ V hψ₀eig hΨ₀ hΨ₁).mp hMC
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | n
    · rw [hΨ₀, pertCorrection_zero]
    · rcases hΨansatz (n + 1) (Nat.succ_pos n) with ⟨ψ_k, E_k, hEq, hinner⟩
      have hstep := congrArg (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀)
        (htw (n + 1) (Nat.succ_pos n))
      rw [hEq, homotopy_twistedDiff_eq_self hH₀ hψ₀norm hψ₀eig hK₀ hclosed₀ hinner E_k,
        Nat.add_sub_cancel, ih n (Nat.lt_succ_self n)] at hstep
      have hsum_eq : (∑ m ∈ Finset.Ico 1 (n + 1), eigensystemBracket ℋ (Ψ m) (Ψ (n + 1 - m))) =
          ∑ m ∈ Finset.Ico 1 (n + 1), eigensystemBracket ℋ
            (pertCorrection H₀ V ψ₀ E₀ hclosed₀ m)
            (pertCorrection H₀ V ψ₀ E₀ hclosed₀ (n + 1 - m)) :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hm1 := (Finset.mem_Ico.mp hm).1
          rw [ih m (Finset.mem_Ico.mp hm).2, ih (n + 1 - m) (by omega)]
      rw [hEq, hstep, hsum_eq, map_sub, map_neg, map_smul,
        ← pertCorrection_succ H₀ V ψ₀ E₀ hclosed₀ n]

/-- Order-`k` vector Rayleigh--Schrödinger equation
`H₀ ψ^{(k)} + V ψ^{(k-1)} = ∑_{m=0}^k E^{(m)} • ψ^{(k-m)}` in `ℋ` for every `k ≥ 1`. -/
theorem rayleigh_schrodinger_order_eq {H₀ : ℋ →L[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    (V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} (hψ₀norm : ‖ψ₀‖ = 1) {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hK₀ : (H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ₀})
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) {k : ℕ} (hk : 1 ≤ k) :
    H₀ (pertWavefn H₀ V ψ₀ E₀ hclosed₀ k) + V (pertWavefn H₀ V ψ₀ E₀ hclosed₀ (k - 1)) =
      ∑ m ∈ Finset.range (k + 1),
        pertEnergy H₀ V ψ₀ E₀ hclosed₀ m • pertWavefn H₀ V ψ₀ E₀ hclosed₀ (k - m) := by
  rcases k with _ | n; · omega
  have hMC := isFormalPerturbedMC_pertCorrection hH₀ V hψ₀norm hψ₀eig hK₀ hclosed₀
  have hcurv := hMC.2 (n + 1)
  rw [formalPerturbedMCCurvature_succ_of_gradeOne H₀ V hMC.1 n,
    ← mkEigensystem_zero (ℋ := ℋ), mkEigensystem_inj] at hcurv
  simpa [pertWavefn_def, pertEnergy_def, sub_eq_zero] using hcurv.2.2.2.1

end PerturbationRecurrence

/-! ### 4. Eigenvalue Simplification via `Y₀ G₀ = 0` and Explicit Orders `k = 1, 2, 3` -/

section EigenvalueSimplificationAndLowOrders

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- For `h₀ = unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀` with `H₀ ψ₀ = E₀ • ψ₀`, the `c`-scalar
component of `h₀ {h₀ A, h₀ B}` vanishes identically for all `A, B : EigensystemSuperspace ℋ`. -/
theorem compScalarGhost_homotopy_bracket_homotopy_eq_zero (H₀ : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} {E₀ : ℂ}
    (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (A B : EigensystemSuperspace ℋ) :
    compScalarGhost (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀
      (eigensystemBracket ℋ (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ A)
        (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ B))) = 0 := by
  have hYG (φ : ℋ) : ⟪ψ₀, eigensystemGreen H₀ E₀ hclosed₀ φ⟫_ℂ = 0 := by
    simpa using innerSL_eigensystemGreen_apply H₀ hψ₀eig hclosed₀ φ
  conv_lhs => rw [eigensystem_decompose A, eigensystem_decompose B]
  simp [inner_add_right, inner_smul_right, hYG]

/-- For `m, n ≥ 1`, `h₀ {Ψ^{(m)}, Ψ^{(n)}}` has zero `c`-scalar projection `compScalarGhost`. -/
theorem compScalarGhost_homotopy_pertCorrection_bracket_eq_zero (H₀ V : ℋ →L[ℂ] ℋ)
    {ψ₀ : ℋ} {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    compScalarGhost (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀
      (eigensystemBracket ℋ (pertCorrection H₀ V ψ₀ E₀ hclosed₀ m)
        (pertCorrection H₀ V ψ₀ E₀ hclosed₀ n))) = 0 := by
  rcases m with _ | m'; · omega
  rcases n with _ | n'; · omega
  rw [pertCorrection_succ_eq_homotopy_obstruction H₀ V ψ₀ E₀ hclosed₀ m',
    pertCorrection_succ_eq_homotopy_obstruction H₀ V ψ₀ E₀ hclosed₀ n']
  exact compScalarGhost_homotopy_bracket_homotopy_eq_zero H₀ hψ₀eig hclosed₀ _ _

/-- Vanishing of the bracket sum's `c`-scalar contribution in the recurrence at order `k`. -/
theorem compScalarGhost_homotopy_sum_pertCorrection_bracket_eq_zero (H₀ V : ℋ →L[ℂ] ℋ)
    {ψ₀ : ℋ} {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (k : ℕ) :
    compScalarGhost (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (∑ m ∈ Finset.Ico 1 k,
      eigensystemBracket ℋ (pertCorrection H₀ V ψ₀ E₀ hclosed₀ m)
        (pertCorrection H₀ V ψ₀ E₀ hclosed₀ (k - m)))) = 0 := by
  rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm1 := (Finset.mem_Ico.mp hm).1; have hm2 := (Finset.mem_Ico.mp hm).2
  exact compScalarGhost_homotopy_pertCorrection_bracket_eq_zero
    H₀ V hψ₀eig hclosed₀ hm1 (by omega)

/-- Only the linear term `-h₀ (Q₁ Ψ^{(k)})` in the recurrence contributes to `E^{(k+1)}`. -/
theorem pertEnergy_succ_eq_compScalarGhost_first_term (H₀ V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} {E₀ : ℂ}
    (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (k : ℕ) :
    pertEnergy H₀ V ψ₀ E₀ hclosed₀ (k + 1) = compScalarGhost
      (-unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀
        (pertDiff V (pertCorrection H₀ V ψ₀ E₀ hclosed₀ k))) := by
  rw [pertEnergy_def, pertCorrection_succ, map_sub, map_smul,
    compScalarGhost_homotopy_sum_pertCorrection_bracket_eq_zero H₀ V hψ₀eig hclosed₀ (k + 1),
    smul_zero, sub_zero]

/-- General eigenvalue formula `E^{(k+1)} = ⟪ψ₀, V ψ^{(k)}⟫_ℂ` for all `k : ℕ`. -/
theorem pertEnergy_succ (H₀ V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (k : ℕ) :
    pertEnergy H₀ V ψ₀ E₀ hclosed₀ (k + 1) = ⟪ψ₀, V (pertWavefn H₀ V ψ₀ E₀ hclosed₀ k)⟫_ℂ := by
  rw [pertEnergy_succ_eq_compScalarGhost_first_term H₀ V hψ₀eig hclosed₀ k,
    pertCorrection_eq_mkEigensystem]; simp

section LowOrdersAlgebraic

variable (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
  (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))

/-- First-order superspace recurrence formula `Ψ^{(1)} = -h₀ (Q₁ Ψ^{(0)})`. -/
theorem pertCorrection_one : pertCorrection H₀ V ψ₀ E₀ hclosed₀ 1 =
    -unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (pertDiff V (unperturbedMC ψ₀ E₀)) := by
  simpa using pertCorrection_succ H₀ V ψ₀ E₀ hclosed₀ 0

/-- Second-order superspace recurrence formula
`Ψ^{(2)} = -h₀ (Q₁ Ψ^{(1)}) - (1/2) h₀ {Ψ^{(1)}, Ψ^{(1)}}`. -/
theorem pertCorrection_two : pertCorrection H₀ V ψ₀ E₀ hclosed₀ 2 =
    -unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (pertDiff V (pertCorrection H₀ V ψ₀ E₀ hclosed₀ 1)) -
      (2 : ℂ)⁻¹ • unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀
        (eigensystemBracket ℋ (pertCorrection H₀ V ψ₀ E₀ hclosed₀ 1)
          (pertCorrection H₀ V ψ₀ E₀ hclosed₀ 1)) := by
  rw [pertCorrection_succ H₀ V ψ₀ E₀ hclosed₀ 1, show Finset.Ico 1 2 = {1} by decide,
    Finset.sum_singleton]

/-- Third-order superspace recurrence `Ψ^{(3)} = -h₀ (Q₁ Ψ^{(2)}) - h₀ {Ψ^{(1)}, Ψ^{(2)}}`. -/
theorem pertCorrection_three : pertCorrection H₀ V ψ₀ E₀ hclosed₀ 3 =
    -unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ (pertDiff V (pertCorrection H₀ V ψ₀ E₀ hclosed₀ 2)) -
      unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀
        (eigensystemBracket ℋ (pertCorrection H₀ V ψ₀ E₀ hclosed₀ 1)
          (pertCorrection H₀ V ψ₀ E₀ hclosed₀ 2)) := by
  rw [pertCorrection_succ H₀ V ψ₀ E₀ hclosed₀ 2,
    show Finset.Ico 1 3 = insert 1 {2} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have hsymm := eigensystemBracket_symm_of_odd
    (mem_eigensystemZ2Grading_one_iff.mpr (pertCorrection_mem_grading_one H₀ V ψ₀ E₀ hclosed₀ 1))
    (mem_eigensystemZ2Grading_one_iff.mpr (pertCorrection_mem_grading_one H₀ V ψ₀ E₀ hclosed₀ 2))
  rw [show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, hsymm, ← two_smul ℂ, map_smul, smul_smul,
    inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul]

/-- First-order eigenfunction correction `ψ^{(1)} = -G₀ (V ψ₀)`. -/
theorem pertWavefn_one :
    pertWavefn H₀ V ψ₀ E₀ hclosed₀ 1 = -(eigensystemGreen H₀ E₀ hclosed₀ (V ψ₀)) := by
  simp [pertWavefn_def, pertCorrection_one, unperturbedMC_def]

/-- First-order eigenvalue correction `E^{(1)} = ⟪ψ₀, V ψ₀⟫_ℂ`. -/
theorem pertEnergy_one : pertEnergy H₀ V ψ₀ E₀ hclosed₀ 1 = ⟪ψ₀, V ψ₀⟫_ℂ := by
  simp [pertEnergy_def, pertCorrection_one, unperturbedMC_def]

/-- Second-order eigenfunction correction
`ψ^{(2)} = G₀ (V (G₀ (V ψ₀))) - ⟪ψ₀, V ψ₀⟫_ℂ • G₀² (V ψ₀)`. -/
theorem pertWavefn_two : pertWavefn H₀ V ψ₀ E₀ hclosed₀ 2 =
    let G₀ := eigensystemGreen H₀ E₀ hclosed₀
    G₀ (V (G₀ (V ψ₀))) - ⟪ψ₀, V ψ₀⟫_ℂ • (G₀ ^ 2) (V ψ₀) := by
  dsimp only
  rw [pertWavefn_def, pertCorrection_two,
    pertCorrection_eq_mkEigensystem H₀ V ψ₀ E₀ hclosed₀ 1, pertWavefn_one, pertEnergy_one]
  simp only [pertDiff_mkEigensystem, map_neg, unperturbedHomotopy_mkEigensystem, neg_zero,
    inner_zero_right, inner_neg_right, neg_neg, mkEigensystem_neg, eigensystemBracket_gradeOne,
    smul_neg, ← two_smul ℂ, map_smul, mkEigensystem_smul, mul_zero, smul_zero, smul_smul,
    inv_mul_cancel_left₀ (two_ne_zero' ℂ), mkEigensystem_sub, compTheta_mkEigensystem,
    sq, mul_apply_eq_comp]

end LowOrdersAlgebraic

/-- Second-order eigenvalue `E^{(2)} = -⟪ψ₀, V (G₀ (V ψ₀))⟫_ℂ` when `H₀ ψ₀ = E₀ • ψ₀`. -/
theorem pertEnergy_two (H₀ V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    pertEnergy H₀ V ψ₀ E₀ hclosed₀ 2 = -⟪ψ₀, V (eigensystemGreen H₀ E₀ hclosed₀ (V ψ₀))⟫_ℂ := by
  rw [pertEnergy_succ H₀ V hψ₀eig hclosed₀ 1, pertWavefn_one, map_neg, inner_neg_right]

/-- Third-order Rayleigh--Schrödinger eigenfunction correction `ψ^{(3)}` expanding into five
explicit `G₀`--`V` operator terms when `H₀ ψ₀ = E₀ • ψ₀`. -/
theorem pertWavefn_three (H₀ V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    pertWavefn H₀ V ψ₀ E₀ hclosed₀ 3 =
      let G₀ := eigensystemGreen H₀ E₀ hclosed₀;
      -G₀ (V (G₀ (V (G₀ (V ψ₀))))) + ⟪ψ₀, V ψ₀⟫_ℂ • G₀ (V ((G₀ ^ 2) (V ψ₀))) +
        ⟪ψ₀, V (G₀ (V ψ₀))⟫_ℂ • (G₀ ^ 2) (V ψ₀) +
        ⟪ψ₀, V ψ₀⟫_ℂ • (G₀ ^ 2) (V (G₀ (V ψ₀))) -
        (⟪ψ₀, V ψ₀⟫_ℂ ^ 2) • (G₀ ^ 3) (V ψ₀) := by
  dsimp only
  rw [pertWavefn_def, pertCorrection_three,
    pertCorrection_eq_mkEigensystem H₀ V ψ₀ E₀ hclosed₀ 1,
    pertCorrection_eq_mkEigensystem H₀ V ψ₀ E₀ hclosed₀ 2,
    pertWavefn_one, pertEnergy_one, pertWavefn_two, pertEnergy_two H₀ V hψ₀eig hclosed₀]
  simp only [pertDiff_mkEigensystem, unperturbedHomotopy_mkEigensystem, mkEigensystem_neg,
    eigensystemBracket_gradeOne, map_neg, mkEigensystem_sub, compTheta_mkEigensystem,
    map_sub, map_add, map_smul, neg_smul, smul_neg, smul_sub, smul_smul, neg_sub, sub_neg_eq_add,
    pow_succ, pow_zero, one_apply_eq_self, mul_apply_eq_comp]
  module

/-- Third-order Rayleigh--Schrödinger eigenvalue correction
`E^{(3)} = ⟪ψ₀, V (G₀ (V (G₀ (V ψ₀))))⟫_ℂ - ⟪ψ₀, V ψ₀⟫_ℂ * ⟪ψ₀, V (G₀² (V ψ₀))⟫_ℂ`
when `H₀ ψ₀ = E₀ • ψ₀`. -/
theorem pertEnergy_three (H₀ V : ℋ →L[ℂ] ℋ) {ψ₀ : ℋ} {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    pertEnergy H₀ V ψ₀ E₀ hclosed₀ 3 =
      let G₀ := eigensystemGreen H₀ E₀ hclosed₀
      ⟪ψ₀, V (G₀ (V (G₀ (V ψ₀))))⟫_ℂ - ⟪ψ₀, V ψ₀⟫_ℂ * ⟪ψ₀, V ((G₀ ^ 2) (V ψ₀))⟫_ℂ := by
  dsimp only
  rw [pertEnergy_succ H₀ V hψ₀eig hclosed₀ 2, pertWavefn_two, map_sub, map_smul,
    inner_sub_right, inner_smul_right]

end EigenvalueSimplificationAndLowOrders

end Papers.arxiv_2401_17476
