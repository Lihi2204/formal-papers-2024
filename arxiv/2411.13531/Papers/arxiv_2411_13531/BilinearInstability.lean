module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Frame and Aaron Towne, "Nonlinear space-time model reduction in the frequency domain",
arXiv:2411.13531 (2025-10-30), https://arxiv.org/abs/2411.13531. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2411_13531.PerturbationAnalysis

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Bilinear Instability, Nonzero Fixed Points, and Perturbation Witnesses

Formalization of the bilinear and $k$-linear instability analysis from Appendix B
("Bilinear right-hand side") of Frame and Towne (`arXiv:2411.13531`, 2025-10-30), together with
explicit `Fin 2` complex Euclidean witnesses for regular perturbation convergence and nonzero
fixed-point instability.

## Main declarations

- `Papers.arxiv_2411_13531.kLinearApply`, `Papers.arxiv_2411_13531.kLinearJacobian`,
  `Papers.arxiv_2411_13531.bilinearJacobian`,
  `Papers.arxiv_2411_13531.hasFDerivAt_kLinearApply`,
  `Papers.arxiv_2411_13531.hasFDerivAt_bilinearDiag`,
  `Papers.arxiv_2411_13531.spectrum_kLinearJacobian_zero`,
  `Papers.arxiv_2411_13531.hasEigenvalue_kLinearJacobian_of_fixed`,
  `Papers.arxiv_2411_13531.mem_spectrum_kLinearJacobian_of_fixed`,
  `Papers.arxiv_2411_13531.not_stable_fixedPoint_and_pseudoTime_of_fixed`,
  `Papers.arxiv_2411_13531.bilinear_perturbation_step`,
  `Papers.arxiv_2411_13531.bilinear_perturbation_line1039_discrepancy`.
- `Papers.arxiv_2411_13531.geometricPowerSeriesFin2`,
  `Papers.arxiv_2411_13531.geometricWitnessFin2_order_two`,
  `Papers.arxiv_2411_13531.coupledBilinearFin2`,
  `Papers.arxiv_2411_13531.coupledBilinearFin2_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13531`, 2025-10-30):
- Appendix `\label{app:solution_analysis}`, Subsection "Bilinear right-hand side"
  (lines 1032–1052): `Papers.arxiv_2411_13531.kLinearApply`,
  `Papers.arxiv_2411_13531.kLinearJacobian`, `Papers.arxiv_2411_13531.bilinearJacobian`,
  `Papers.arxiv_2411_13531.hasFDerivAt_kLinearApply`,
  `Papers.arxiv_2411_13531.hasFDerivAt_bilinearDiag`,
  `Papers.arxiv_2411_13531.spectrum_kLinearJacobian_zero`,
  `Papers.arxiv_2411_13531.kLinearJacobian_apply_self_of_fixed`,
  `Papers.arxiv_2411_13531.hasEigenvalue_kLinearJacobian_of_fixed`,
  `Papers.arxiv_2411_13531.mem_spectrum_kLinearJacobian_of_fixed`,
  `Papers.arxiv_2411_13531.not_stable_fixedPoint_and_pseudoTime_of_fixed`,
  `Papers.arxiv_2411_13531.bilinear_perturbation_step`,
  `Papers.arxiv_2411_13531.bilinear_perturbation_line1039_discrepancy`.

## Formalization Notes

- In `app:solution_analysis`, Subsection "Bilinear right-hand side", line 1039 of
  `main.tex` (`arXiv:2411.13531`), substituting
  $\boldsymbol{x}^i = \overline{\boldsymbol{x}} + \epsilon \boldsymbol{y}^i$ into
  $\boldsymbol{x}^{i+1} = \boldsymbol{b}(\boldsymbol{x}^i, \boldsymbol{x}^i)$ yields
  $\epsilon \boldsymbol{y}^{i+1} = \epsilon (\boldsymbol{b}(\overline{\boldsymbol{x}},
  \boldsymbol{y}^i) + \boldsymbol{b}(\boldsymbol{y}^i, \overline{\boldsymbol{x}})) +
  \epsilon^2 \boldsymbol{b}(\boldsymbol{y}^i, \boldsymbol{y}^i)$; the displayed equation divides the
  left-hand side by $\epsilon$ but omits dividing the right-hand side by $\epsilon$. For
  $\epsilon \neq 0$, the exact recurrence is
  $\boldsymbol{y}^{i+1} = (\boldsymbol{b}(\overline{\boldsymbol{x}}, \boldsymbol{y}^i) +
  \boldsymbol{b}(\boldsymbol{y}^i, \overline{\boldsymbol{x}})) +
  \epsilon \boldsymbol{b}(\boldsymbol{y}^i, \boldsymbol{y}^i)$, formalized in
  `Papers.arxiv_2411_13531.bilinear_perturbation_step` and witnessed on `coupledBilinearFin2` by
  `Papers.arxiv_2411_13531.bilinear_perturbation_line1039_discrepancy`.
-/

public section

open Filter Topology

open scoped Asymptotics NNReal ENNReal

namespace Papers.arxiv_2411_13531

/-! ### 3. Bilinear and $k$-Linear Instability at Nonzero Fixed Points -/

section MultilinearInstability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Diagonal evaluation $x \mapsto f(x, \dots, x)$ of a continuous $k$-linear map. -/
def kLinearApply {k : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) (x : E) : E :=
  f fun _ ↦ x

/-- Definitional formula for `Papers.arxiv_2411_13531.kLinearApply`. -/
theorem kLinearApply_def {k : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) (x : E) :
    kLinearApply f x = f fun _ ↦ x := by rfl

@[simp, grind =]
theorem kLinearApply_apply {k : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) (x : E) :
    kLinearApply f x = f fun _ ↦ x := by rfl

/-- Fréchet Jacobian of $x \mapsto f(x, \dots, x)$ at $\bar{x}$. -/
def kLinearJacobian {k : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) (xbar : E) :
    E →L[ℂ] E :=
  ∑ j : Fin k, f.toContinuousLinearMap (fun _ ↦ xbar) j

/-- Definitional formula for `Papers.arxiv_2411_13531.kLinearJacobian`. -/
theorem kLinearJacobian_def {k : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (xbar : E) :
    kLinearJacobian f xbar = ∑ j : Fin k, f.toContinuousLinearMap (fun _ ↦ xbar) j := by rfl

@[simp, grind =]
theorem kLinearJacobian_apply {k : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (xbar v : E) :
    kLinearJacobian f xbar v = ∑ j : Fin k, f (Function.update (fun _ ↦ xbar) j v) := by
  simp [kLinearJacobian_def]

/-- Fréchet Jacobian $v \mapsto b(\bar{x}, v) + b(v, \bar{x})$ of $x \mapsto b(x, x)$ at
$\bar{x}$. -/
noncomputable def bilinearJacobian (b : E →L[ℂ] E →L[ℂ] E) (xbar : E) : E →L[ℂ] E :=
  b xbar + b.flip xbar

/-- Definitional formula for `Papers.arxiv_2411_13531.bilinearJacobian`. -/
theorem bilinearJacobian_def (b : E →L[ℂ] E →L[ℂ] E) (xbar : E) :
    bilinearJacobian b xbar = b xbar + b.flip xbar := by rfl

@[simp, grind =]
theorem bilinearJacobian_apply (b : E →L[ℂ] E →L[ℂ] E) (xbar v : E) :
    bilinearJacobian b xbar v = b xbar v + b v xbar := by rfl

/-- The Fréchet derivative of $x \mapsto f(x, \dots, x)$ at $\bar{x}$ is
`Papers.arxiv_2411_13531.kLinearJacobian f xbar`. -/
theorem hasFDerivAt_kLinearApply {k : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (xbar : E) :
    HasFDerivAt (kLinearApply f) (kLinearJacobian f xbar) xbar := by
  have h := HasFDerivAt.multilinear_comp (f := f) (g := fun (_ : Fin k) (x : E) ↦ x)
    (g' := fun _ ↦ ContinuousLinearMap.id ℂ E) (x := xbar) (fun _ ↦ hasFDerivAt_id xbar)
  have hf : (fun x ↦ f fun _ ↦ x) = kLinearApply f := funext fun _ ↦ by rfl
  have hjac : (∑ j : Fin k, f.toContinuousLinearMap (fun _ ↦ xbar) j ∘L
      ContinuousLinearMap.id ℂ E) = kLinearJacobian f xbar := by ext v; simp
  rwa [hf, hjac] at h

/-- The Fréchet derivative of $x \mapsto b(x, x)$ at $\bar{x}$ is
`Papers.arxiv_2411_13531.bilinearJacobian b xbar`. -/
theorem hasFDerivAt_bilinearDiag (b : E →L[ℂ] E →L[ℂ] E) (xbar : E) :
    HasFDerivAt (fun x : E ↦ b x x) (bilinearJacobian b xbar) xbar := by
  have h := b.hasFDerivAt_of_bilinear (hasFDerivAt_id xbar) (hasFDerivAt_id xbar)
  dsimp only [id_eq] at h
  have hjac : b.precompR E xbar (ContinuousLinearMap.id ℂ E) +
      b.precompL E (ContinuousLinearMap.id ℂ E) xbar = bilinearJacobian b xbar := by ext v; simp
  rwa [hjac] at h

/-- For $k \ge 2$, the Jacobian of $x \mapsto f(x, \dots, x)$ at the origin vanishes. -/
theorem kLinearJacobian_zero_of_two_le {k : ℕ} (hk : 2 ≤ k)
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) :
    kLinearJacobian f 0 = 0 := by
  ext v
  simp only [kLinearJacobian_apply, zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hex : ∃ j' : Fin k, j' ≠ j := by
    by_cases hj : j.1 = 0
    · exact ⟨⟨1, hk⟩, fun h ↦ by simp [Fin.ext_iff, hj] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hj (congr_arg Fin.val h).symm⟩
  obtain ⟨j', hj'⟩ := hex
  exact f.map_coord_zero j' (by simp [Function.update_of_ne hj'])

/-- For a continuous bilinear map $b$, the Jacobian at the origin vanishes identically. -/
theorem bilinearJacobian_zero (b : E →L[ℂ] E →L[ℂ] E) : bilinearJacobian b 0 = 0 := by
  ext v; simp

private lemma eq_zero_of_mem_spectrum_zero {T : E →L[ℂ] E} (hT : T = 0) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) : μ = 0 := by
  rw [hT, spectrum.mem_iff, sub_zero] at hμ
  by_contra hne
  refine hμ ⟨⟨μ • ContinuousLinearMap.id ℂ E, μ⁻¹ • ContinuousLinearMap.id ℂ E, ?_, ?_⟩, rfl⟩
  · ext v; simp [smul_smul, hne]
  · ext v; simp [smul_smul, hne]

/-- Every spectral value of `Papers.arxiv_2411_13531.kLinearJacobian f 0` is $0$ whenever $k \ge
2$. -/
theorem spectrum_kLinearJacobian_zero {k : ℕ} (hk : 2 ≤ k)
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (kLinearJacobian f 0)) : μ = 0 :=
  eq_zero_of_mem_spectrum_zero (kLinearJacobian_zero_of_two_le hk f) hμ

/-- Every spectral value of `Papers.arxiv_2411_13531.kLinearJacobian f 0` lies in the open unit
disk for $k \ge 2$. -/
theorem norm_lt_one_of_mem_spectrum_kLinearJacobian_zero {k : ℕ} (hk : 2 ≤ k)
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (kLinearJacobian f 0)) : ‖μ‖ < 1 := by
  rw [spectrum_kLinearJacobian_zero hk f hμ]; simp

/-- Every spectral value of `Papers.arxiv_2411_13531.kLinearJacobian f 0` has real part `< 1` for
$k \ge 2$. -/
theorem re_lt_one_of_mem_spectrum_kLinearJacobian_zero {k : ℕ} (hk : 2 ≤ k)
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (kLinearJacobian f 0)) : μ.re < 1 := by
  rw [spectrum_kLinearJacobian_zero hk f hμ]; simp

/-- Every spectral value of `Papers.arxiv_2411_13531.bilinearJacobian b 0` is $0$. -/
theorem spectrum_bilinearJacobian_zero (b : E →L[ℂ] E →L[ℂ] E) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (bilinearJacobian b 0)) : μ = 0 :=
  eq_zero_of_mem_spectrum_zero (bilinearJacobian_zero b) hμ

/-- At any fixed point $\bar{x} = f(\bar{x}, \dots, \bar{x})$,
`kLinearJacobian f xbar xbar = k • xbar`. -/
theorem kLinearJacobian_apply_self_of_fixed {k : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) {xbar : E}
    (hfix : f (fun _ ↦ xbar) = xbar) :
    kLinearJacobian f xbar xbar = (k : ℂ) • xbar := by
  simp only [kLinearJacobian_apply]
  have hterm : ∀ j : Fin k, f (Function.update (fun _ ↦ xbar) j xbar) = xbar := fun j ↦ by
    simpa [Function.update_eq_self] using hfix
  simp only [hterm, Finset.sum_const, Finset.card_fin]
  exact (Nat.cast_smul_eq_nsmul ℂ k xbar).symm

/-- At any fixed point $\bar{x} = b(\bar{x}, \bar{x})$,
`bilinearJacobian b xbar xbar = 2 • xbar`. -/
theorem bilinearJacobian_apply_self_of_fixed (b : E →L[ℂ] E →L[ℂ] E) {xbar : E}
    (hfix : b xbar xbar = xbar) :
    bilinearJacobian b xbar xbar = (2 : ℂ) • xbar := by
  simp only [bilinearJacobian_apply, hfix, two_smul]

/-- At any nonzero fixed point $\bar{x} = f(\bar{x}, \dots, \bar{x})$, $(k : \mathbb{C})$ is an
eigenvalue of `Papers.arxiv_2411_13531.kLinearJacobian f xbar`. -/
theorem hasEigenvalue_kLinearJacobian_of_fixed {k : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) {xbar : E}
    (hfix : f (fun _ ↦ xbar) = xbar) (hxbar : xbar ≠ 0) :
    Module.End.HasEigenvalue (kLinearJacobian f xbar : E →ₗ[ℂ] E) (k : ℂ) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hxbar⟩
  rw [Module.End.mem_eigenspace_iff]
  exact kLinearJacobian_apply_self_of_fixed f hfix

/-- At any nonzero fixed point $\bar{x} = b(\bar{x}, \bar{x})$, $2$ is an eigenvalue of
`Papers.arxiv_2411_13531.bilinearJacobian b xbar`. -/
theorem hasEigenvalue_bilinearJacobian_of_fixed (b : E →L[ℂ] E →L[ℂ] E) {xbar : E}
    (hfix : b xbar xbar = xbar) (hxbar : xbar ≠ 0) :
    Module.End.HasEigenvalue (bilinearJacobian b xbar : E →ₗ[ℂ] E) (2 : ℂ) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hxbar⟩
  rw [Module.End.mem_eigenspace_iff]
  exact bilinearJacobian_apply_self_of_fixed b hfix

private lemma mem_spectrum_of_apply_eq_smul {T : E →L[ℂ] E} {μ : ℂ} {xbar : E}
    (hxbar : xbar ≠ 0) (heig : T xbar = μ • xbar) : μ ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hzero : (u : E →L[ℂ] E) xbar = 0 := by
    have h1 : (algebraMap ℂ (E →L[ℂ] E) μ - T) xbar = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, heig]
    rwa [← hu] at h1
  have hmul : (↑u⁻¹ : E →L[ℂ] E) ((u : E →L[ℂ] E) xbar) = xbar := by
    change (↑(u⁻¹ * u) : E →L[ℂ] E) xbar = xbar
    simp
  rw [hzero, map_zero] at hmul
  exact hxbar hmul.symm

/-- At any nonzero fixed point $\bar{x} = f(\bar{x}, \dots, \bar{x})$, $(k : \mathbb{C})$ lies in
the spectrum of `Papers.arxiv_2411_13531.kLinearJacobian f xbar`. -/
theorem mem_spectrum_kLinearJacobian_of_fixed {k : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) {xbar : E}
    (hfix : f (fun _ ↦ xbar) = xbar) (hxbar : xbar ≠ 0) :
    (k : ℂ) ∈ spectrum ℂ (kLinearJacobian f xbar) :=
  mem_spectrum_of_apply_eq_smul hxbar (kLinearJacobian_apply_self_of_fixed f hfix)

/-- At any nonzero fixed point $\bar{x} = b(\bar{x}, \bar{x})$, $2$ lies in the spectrum of
`Papers.arxiv_2411_13531.bilinearJacobian b xbar`. -/
theorem mem_spectrum_bilinearJacobian_of_fixed (b : E →L[ℂ] E →L[ℂ] E) {xbar : E}
    (hfix : b xbar xbar = xbar) (hxbar : xbar ≠ 0) :
    (2 : ℂ) ∈ spectrum ℂ (bilinearJacobian b xbar) :=
  mem_spectrum_of_apply_eq_smul hxbar (bilinearJacobian_apply_self_of_fixed b hfix)

/-- At any nonzero fixed point $\bar{x} = f(\bar{x}, \dots, \bar{x})$, $(k - 1 : \mathbb{C})$ lies
in the spectrum of `kLinearJacobian f xbar - ContinuousLinearMap.id ℂ E`. -/
theorem sub_one_mem_spectrum_kLinearJacobian_sub_id_of_fixed {k : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) {xbar : E}
    (hfix : f (fun _ ↦ xbar) = xbar) (hxbar : xbar ≠ 0) :
    ((k : ℂ) - 1) ∈ spectrum ℂ (kLinearJacobian f xbar - ContinuousLinearMap.id ℂ E) := by
  refine mem_spectrum_of_apply_eq_smul hxbar ?_
  simp [kLinearJacobian_apply_self_of_fixed f hfix, sub_smul]

/-- For $k \ge 2$ and any nonzero fixed point $\bar{x} = f(\bar{x}, \dots, \bar{x})$, neither the
fixed-point stability condition ($\|\mu\| \le 1$) nor the pseudo-time stability condition
($\mathrm{Re}(\mu) \le 1$) holds on the spectrum of
`Papers.arxiv_2411_13531.kLinearJacobian f xbar`. -/
theorem not_stable_fixedPoint_and_pseudoTime_of_fixed {k : ℕ} (hk : 2 ≤ k)
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) {xbar : E}
    (hfix : f (fun _ ↦ xbar) = xbar) (hxbar : xbar ≠ 0) :
    (∃ μ ∈ spectrum ℂ (kLinearJacobian f xbar), 1 < ‖μ‖) ∧
      (∃ μ ∈ spectrum ℂ (kLinearJacobian f xbar), 1 < μ.re) ∧
      (∃ ν ∈ spectrum ℂ (kLinearJacobian f xbar - ContinuousLinearMap.id ℂ E), 0 < ν.re) := by
  have hmem := mem_spectrum_kLinearJacobian_of_fixed f hfix hxbar
  have hmem_sub := sub_one_mem_spectrum_kLinearJacobian_sub_id_of_fixed f hfix hxbar
  have hk_real : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  refine ⟨⟨(k : ℂ), hmem, ?_⟩, ⟨(k : ℂ), hmem, ?_⟩, ⟨(k : ℂ) - 1, hmem_sub, ?_⟩⟩
  · simpa using hk_real
  · simpa using hk_real
  · simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]; linarith

private lemma real_smul_eq_complex_smul (a : ℝ) (v : E) : a • v = ((a : ℂ) • v) := by
  rw [← Complex.coe_smul]

/-- Exact perturbation step around a fixed point $\bar{x} = b(\bar{x}, \bar{x})$ for
$x^{i} = \bar{x} + \varepsilon y^{i}$ and $x^{i+1} = b(x^i, x^i)$ with $\varepsilon \neq 0$:
$y^{i+1} = \mathrm{bilinearJacobian}\;b\;\bar{x}\;y^i + \varepsilon b(y^i, y^i)$. -/
theorem bilinear_perturbation_step (b : E →L[ℂ] E →L[ℂ] E) {xbar y y' : E} {ε : ℝ}
    (hfix : b xbar xbar = xbar) (hε : ε ≠ 0)
    (hstep : xbar + ε • y' = b (xbar + ε • y) (xbar + ε • y)) :
    y' = bilinearJacobian b xbar y + ε • b y y := by
  have h_expand : b (xbar + ε • y) (xbar + ε • y) =
      xbar + ε • (bilinearJacobian b xbar y + ε • b y y) := by
    simp only [map_add, add_apply, real_smul_eq_complex_smul, map_smul, smul_apply, hfix,
      bilinearJacobian_apply, smul_add]
    abel
  rw [h_expand] at hstep
  exact smul_right_injective E hε (add_left_cancel hstep)

end MultilinearInstability

/-! ### 4. Explicit `Fin 2` Complex Euclidean Witnesses -/

section Fin2Witnesses

private lemma norm_witnessTerm_le (k : ℕ) (c : Fin k → Fin 2) (a : Fin 2) :
    ‖(((ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)).compContinuousLinearMap
      (fun m : Fin k ↦ (EuclideanSpace.proj (c m) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ))).smulRight
      (EuclideanSpace.single a (1 : ℂ)))‖ ≤ 1 := by
  let L : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin 2)) ℂ :=
    (ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)).compContinuousLinearMap
      (fun m : Fin k ↦ (EuclideanSpace.proj (c m) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ))
  have hproj : ∀ i : Fin 2,
      ‖(EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [one_mul] using PiLp.norm_apply_le x i
  have hL : ‖L‖ ≤ 1 := by
    calc
      ‖L‖ ≤ ‖ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)‖ *
          ∏ m : Fin k, ‖(EuclideanSpace.proj (c m) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ 1 * ∏ _m : Fin k, (1 : ℝ) := by
          gcongr
          · simp
          · exact hproj _
      _ = 1 := by simp
  calc
    ‖L.smulRight (EuclideanSpace.single a (1 : ℂ))‖
      = ‖L‖ * ‖(EuclideanSpace.single a (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ :=
        ContinuousMultilinearMap.norm_smulRight L _
    _ ≤ 1 * 1 := by gcongr; simp
    _ = 1 := one_mul 1

/-- Explicit convergent infinite coupled geometric multilinear series on
$\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), vanishing for $k < 2$ and coupling both coordinates
for every $k \ge 2$ with geometric weight $(1/3)^k$. -/
noncomputable def geometricPowerSeriesFin2 :
    FormalMultilinearSeries ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
  fun k ↦ if k < 2 then 0 else ((1 / 3 : ℂ) ^ k) •
    (((ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)).compContinuousLinearMap
      (fun _ : Fin k ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ))).smulRight
      (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) +
    ((ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)).compContinuousLinearMap
      (fun m : Fin k ↦ (EuclideanSpace.proj (if (m : ℕ) = 0 then 0 else 1) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ))).smulRight
      (EuclideanSpace.single 1 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)))

@[simp]
theorem geometricPowerSeriesFin2_of_lt {k : ℕ} (hk : k < 2) :
    geometricPowerSeriesFin2 k = 0 := by simp [geometricPowerSeriesFin2, hk]

/-- Evaluation formula for `Papers.arxiv_2411_13531.geometricPowerSeriesFin2` at order `k ≥ 2`. -/
theorem geometricPowerSeriesFin2_apply_of_le {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → EuclideanSpace ℂ (Fin 2)) :
    geometricPowerSeriesFin2 k v = ((1 / 3 : ℂ) ^ k) •
      ((∏ m : Fin k, v m 0) • (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) +
      (∏ m : Fin k, v m (if (m : ℕ) = 0 then 0 else 1)) •
        (EuclideanSpace.single 1 (1 : ℂ) : EuclideanSpace ℂ (Fin 2))) := by
  simp [geometricPowerSeriesFin2, Nat.not_lt.mpr hk]

/-- Every term of `Papers.arxiv_2411_13531.geometricPowerSeriesFin2` of degree `k ≥ 2` is nonzero.
-/
theorem geometricPowerSeriesFin2_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    geometricPowerSeriesFin2 k ≠ 0 := by
  intro h0
  have heval := congr_arg (fun T ↦ (T (fun _ ↦ !₂[(1 : ℂ), (1 : ℂ)])) 0) h0
  rw [geometricPowerSeriesFin2_apply_of_le hk] at heval
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, Fin.isValue,
    Matrix.cons_val_zero, Finset.prod_const_one, one_smul, zero_apply,
    PiLp.zero_apply, smul_eq_mul] at heval
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  simp only [h01, ↓reduceIte, mul_zero, add_zero, mul_one] at heval
  have hne : (1 / 3 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact hne heval

/-- Norm bound `‖geometricPowerSeriesFin2 k‖ ≤ 2 * (1 / 3) ^ k` for all `k`. -/
theorem norm_geometricPowerSeriesFin2_le (k : ℕ) :
    ‖geometricPowerSeriesFin2 k‖ ≤ 2 * (1 / 3 : ℝ) ^ k := by
  by_cases hk : k < 2
  · rw [geometricPowerSeriesFin2_of_lt hk, norm_zero]; positivity
  · have hle : 2 ≤ k := Nat.le_of_not_lt hk
    have hsum :
        ‖((ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)).compContinuousLinearMap
          (fun _ : Fin k ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ))).smulRight
          (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) +
        ((ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)).compContinuousLinearMap
          (fun m : Fin k ↦ (EuclideanSpace.proj (if (m : ℕ) = 0 then 0 else 1) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ))).smulRight
          (EuclideanSpace.single 1 (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ ≤ (2 : ℝ) := by
      refine (norm_add_le _ _).trans ?_
      exact (add_le_add (norm_witnessTerm_le k _ 0) (norm_witnessTerm_le k _ 1)).trans_eq
        (by norm_num)
    simp only [geometricPowerSeriesFin2, Nat.not_lt.mpr hle, ↓reduceIte, norm_smul, norm_pow]
    have h13 : ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) := by norm_num
    rw [h13]
    calc
      (1 / 3 : ℝ) ^ k * _ ≤ (1 / 3 : ℝ) ^ k * 2 := by gcongr
      _ = 2 * (1 / 3 : ℝ) ^ k := mul_comm _ _

/-- Base vector $(1/2, 1/2) \in \mathbb{C}^2$ for the geometric series witness. -/
noncomputable def geometricBaseVecFin2 : EuclideanSpace ℂ (Fin 2) := !₂[(1 / 2 : ℂ), (1 / 2 : ℂ)]

/-- Definitional formula for `Papers.arxiv_2411_13531.geometricBaseVecFin2`. -/
theorem geometricBaseVecFin2_def :
    geometricBaseVecFin2 = !₂[(1 / 2 : ℂ), (1 / 2 : ℂ)] := by rfl

/-- The base vector `Papers.arxiv_2411_13531.geometricBaseVecFin2` lies strictly within radius $M
= 2$, where the
norm series of `Papers.arxiv_2411_13531.geometricPowerSeriesFin2` converges geometrically. -/
theorem geometricWitnessFin2_summable :
    ‖geometricBaseVecFin2‖ < 2 ∧
      Summable fun k : ℕ ↦ ‖geometricPowerSeriesFin2 k‖ * (2 : ℝ) ^ k := by
  refine ⟨?_, ?_⟩
  · have hsq : ‖geometricBaseVecFin2‖ ^ 2 < (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [geometricBaseVecFin2_def, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  · have hgeom : Summable fun k : ℕ ↦ 2 * (2 / 3 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
    calc
      ‖geometricPowerSeriesFin2 k‖ * (2 : ℝ) ^ k
        ≤ (2 * (1 / 3 : ℝ) ^ k) * (2 : ℝ) ^ k := by gcongr; exact norm_geometricPowerSeriesFin2_le k
      _ = 2 * (2 / 3 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num

private lemma prod_complex_im_zero_re_nonneg {k : ℕ} (z : Fin k → ℂ)
    (hz : ∀ m : Fin k, (z m).im = 0 ∧ 0 ≤ (z m).re) :
    (∏ m : Fin k, z m).im = 0 ∧ 0 ≤ (∏ m : Fin k, z m).re := by
  refine Finset.prod_induction z (fun w ↦ w.im = 0 ∧ 0 ≤ w.re) ?_ (by simp) fun m _ ↦ hz m
  rintro a b ⟨hai, har⟩ ⟨hbi, hbr⟩
  refine ⟨by simp [Complex.mul_im, hai, hbi], ?_⟩
  rw [Complex.mul_re, hai, hbi, mul_zero, sub_zero]
  exact mul_nonneg har hbr

private lemma geometricWitnessFin2_term_re_nonneg {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → EuclideanSpace ℂ (Fin 2)) (hv : ∀ m a, (v m a).im = 0 ∧ 0 ≤ (v m a).re) :
    ∀ a : Fin 2,
      (geometricPowerSeriesFin2 k v a).im = 0 ∧ 0 ≤ (geometricPowerSeriesFin2 k v a).re := by
  have hc : (1 / 3 : ℂ) ^ k = (((1 / 3 : ℝ) ^ k : ℝ) : ℂ) := by norm_cast; push_cast; rfl
  have h13_prod : ∀ w : ℂ, w.im = 0 → 0 ≤ w.re →
      (((1 / 3 : ℂ) ^ k) * w).im = 0 ∧ 0 ≤ (((1 / 3 : ℂ) ^ k) * w).re := fun w hwi hwr ↦ by
    rw [hc, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hwi]
    refine ⟨by ring, ?_⟩
    simp only [mul_zero, sub_zero]
    exact mul_nonneg (by positivity) hwr
  have hp0 := prod_complex_im_zero_re_nonneg (fun m ↦ v m 0) (fun m ↦ hv m 0)
  have hp1 := prod_complex_im_zero_re_nonneg
    (fun m ↦ v m (if (m : ℕ) = 0 then 0 else 1)) (fun m ↦ hv m _)
  intro a
  rw [geometricPowerSeriesFin2_apply_of_le hk]
  fin_cases a
  · simpa [PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply] using h13_prod _ hp0.1 hp0.2
  · simpa [PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply] using h13_prod _ hp1.1 hp1.2

private lemma geometricWitnessFin2_coeff_coords_nonneg_im_zero (i : ℕ) :
    ∀ a : Fin 2,
      (pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 i a).im = 0 ∧
      0 ≤ (pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 i a).re := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | i
    · intro a; fin_cases a <;> simp [geometricBaseVecFin2_def]
    · have hsum := summable_pertSeriesCoeff_term 2 geometricPowerSeriesFin2
        geometricBaseVecFin2 ⟨2, geometricWitnessFin2_summable⟩ i
      intro a
      let φ : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
        Complex.reCLM.comp ((EuclideanSpace.proj a).restrictScalars ℝ)
      let ψ : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
        Complex.imCLM.comp ((EuclideanSpace.proj a).restrictScalars ℝ)
      have him : (pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (i + 1) a).im =
          ∑' k : {k : ℕ // 2 ≤ k}, ∑ p ∈ finsetIndexCompositions k.1 i,
            (geometricPowerSeriesFin2 k.1
              (fun m ↦ pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (p m : ℕ))
              a).im := by rw [pertSeriesCoeff_succ]; simpa [ψ] using ψ.map_tsum hsum
      have hre : (pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (i + 1) a).re =
          ∑' k : {k : ℕ // 2 ≤ k}, ∑ p ∈ finsetIndexCompositions k.1 i,
            (geometricPowerSeriesFin2 k.1
              (fun m ↦ pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (p m : ℕ))
              a).re := by rw [pertSeriesCoeff_succ]; simpa [φ] using φ.map_tsum hsum
      have hterm : ∀ k : {k : ℕ // 2 ≤ k}, ∀ p ∈ finsetIndexCompositions k.1 i,
          (geometricPowerSeriesFin2 k.1
            (fun m ↦ pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (p m : ℕ))
            a).im = 0 ∧
          0 ≤ (geometricPowerSeriesFin2 k.1
            (fun m ↦ pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (p m : ℕ))
            a).re := fun k p _ ↦
        geometricWitnessFin2_term_re_nonneg k.2 _ (fun m b ↦ ih _ (p m).isLt b) a
      exact ⟨him ▸ (tsum_congr fun k ↦ Finset.sum_eq_zero fun p hp ↦ (hterm k p hp).1).trans
          tsum_zero,
        hre ▸ tsum_nonneg fun k ↦ Finset.sum_nonneg fun p hp ↦ (hterm k p hp).2⟩

/-- Explicit witness on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) demonstrating nonvanishing
coefficients at orders $1$ and $2$ as well as the explicit $(\delta, C)$ and $O(\varepsilon^{i+1})$
perturbation agreement up to $i = 2$. -/
theorem geometricWitnessFin2_order_two :
    pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 1 ≠ 0 ∧
      pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 2 ≠ 0 ∧
      (∀ i ≤ 2,
        (fun ε : ℝ ↦ pertFixedPointIter 2 geometricPowerSeriesFin2 geometricBaseVecFin2 ε i -
          ∑ j ∈ Finset.range (i + 1), (ε ^ j) •
            pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 j) =O[𝓝 0]
          (fun ε : ℝ ↦ ε ^ (i + 1))) ∧
      (∃ δ > 0, ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ δ →
        (∀ j ≤ 2, ‖pertFixedPointIter 2 geometricPowerSeriesFin2 geometricBaseVecFin2 ε j‖ < 2) ∧
        ‖pertFixedPointIter 2 geometricPowerSeriesFin2 geometricBaseVecFin2 ε 2 -
          ∑ j ∈ Finset.range 3, (ε ^ j) •
            pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 j‖ ≤
          C * |ε| ^ 3) := by
  let φ : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj 0).restrictScalars ℝ)
  have h1_re : 0 < (pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 1 0).re := by
    have hsum := summable_pertSeriesCoeff_term 2 geometricPowerSeriesFin2
      geometricBaseVecFin2 ⟨2, geometricWitnessFin2_summable⟩ 0
    have hre : (pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 1 0).re =
        ∑' k : {k : ℕ // 2 ≤ k}, ∑ p ∈ finsetIndexCompositions k.1 0,
          (geometricPowerSeriesFin2 k.1
            (fun m ↦ pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (p m : ℕ))
            0).re := by rw [pertSeriesCoeff_succ]; simpa [φ] using φ.map_tsum hsum
    have hsum_re : Summable fun k : {k : ℕ // 2 ≤ k} ↦
        ∑ p ∈ finsetIndexCompositions k.1 0,
          (geometricPowerSeriesFin2 k.1
            (fun m ↦ pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (p m : ℕ))
            0).re := by simpa [φ] using φ.summable hsum
    rw [hre]
    refine Summable.tsum_pos hsum_re (fun k ↦ Finset.sum_nonneg fun p _ ↦
      (geometricWitnessFin2_term_re_nonneg k.2 _
        (fun m b ↦ geometricWitnessFin2_coeff_coords_nonneg_im_zero (p m : ℕ) b) 0).2)
      ⟨2, le_rfl⟩ ?_
    refine Finset.sum_pos' (fun p _ ↦ (geometricWitnessFin2_term_re_nonneg le_rfl _
      (fun m b ↦ geometricWitnessFin2_coeff_coords_nonneg_im_zero (p m : ℕ) b) 0).2)
      ⟨fun _ ↦ 0, by simp, ?_⟩
    have hzero : (fun _ : Fin 2 ↦ pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2
        ((0 : Fin 1) : ℕ)) = fun _ ↦ geometricBaseVecFin2 := by
      funext _; simp [pertSeriesCoeff_zero]
    rw [hzero, geometricPowerSeriesFin2_apply_of_le le_rfl]
    simp only [geometricBaseVecFin2_def, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply,
      Fin.isValue, Fin.prod_univ_two, Matrix.cons_val_zero, smul_eq_mul, ↓reduceIte, mul_one]
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [h01, ↓reduceIte, mul_zero, add_zero]
    norm_num
  have h1_ne : pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 1 ≠ 0 := fun h0 ↦ by
    rw [h0] at h1_re; simp at h1_re
  have h2_re : 0 < (pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 2 0).re := by
    have hsum := summable_pertSeriesCoeff_term 2 geometricPowerSeriesFin2
      geometricBaseVecFin2 ⟨2, geometricWitnessFin2_summable⟩ 1
    have hre : (pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 2 0).re =
        ∑' k : {k : ℕ // 2 ≤ k}, ∑ p ∈ finsetIndexCompositions k.1 1,
          (geometricPowerSeriesFin2 k.1
            (fun m ↦ pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (p m : ℕ))
            0).re := by rw [pertSeriesCoeff_succ]; simpa [φ] using φ.map_tsum hsum
    have hsum_re : Summable fun k : {k : ℕ // 2 ≤ k} ↦
        ∑ p ∈ finsetIndexCompositions k.1 1,
          (geometricPowerSeriesFin2 k.1
            (fun m ↦ pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (p m : ℕ))
            0).re := by simpa [φ] using φ.summable hsum
    rw [hre]
    refine Summable.tsum_pos hsum_re (fun k ↦ Finset.sum_nonneg fun p _ ↦
      (geometricWitnessFin2_term_re_nonneg k.2 _
        (fun m b ↦ geometricWitnessFin2_coeff_coords_nonneg_im_zero (p m : ℕ) b) 0).2)
      ⟨2, le_rfl⟩ ?_
    let p₀ : Fin 2 → Fin 2 := ![0, 1]
    have hp₀ : p₀ ∈ finsetIndexCompositions 2 1 := by simp [mem_finsetIndexCompositions, p₀]
    have hterm_pos : 0 < (geometricPowerSeriesFin2 2
        (fun m ↦ pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (p₀ m : ℕ))
        0).re := by
      have hp00 : (p₀ 0 : ℕ) = 0 := by decide
      have hp01 : (p₀ 1 : ℕ) = 1 := by decide
      have hv0 : pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 (p₀ 0 : ℕ) 0 =
          1 / 2 := by
        rw [hp00, pertSeriesCoeff_zero]; simp [geometricBaseVecFin2_def]
      have h1_im : (pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 1 0).im = 0 :=
        (geometricWitnessFin2_coeff_coords_nonneg_im_zero 1 0).1
      rw [geometricPowerSeriesFin2_apply_of_le le_rfl]
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, Fin.isValue, Fin.prod_univ_two,
        smul_eq_mul, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_one]
      have h01 : ¬ ((0 : Fin 2) = 1) := by decide
      simp only [h01, ↓reduceIte, mul_zero, add_zero]
      rw [hv0, hp01]
      have h19 : ((1 / 3 : ℂ) ^ 2) = ((1 / 9 : ℝ) : ℂ) := by norm_num
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [h19, h12, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      positivity
    exact Finset.sum_pos' (fun p _ ↦ (geometricWitnessFin2_term_re_nonneg le_rfl _
      (fun m b ↦ geometricWitnessFin2_coeff_coords_nonneg_im_zero (p m : ℕ) b) 0).2)
      ⟨p₀, hp₀, hterm_pos⟩
  have h2_ne : pertSeriesCoeff 2 geometricPowerSeriesFin2 geometricBaseVecFin2 2 ≠ 0 := fun h0 ↦ by
    rw [h0] at h2_re; simp at h2_re
  obtain ⟨δ, hδ, C, hC, hbound⟩ := pertFixedPointIter_sub_sum_bound 2 geometricPowerSeriesFin2
    geometricBaseVecFin2 geometricWitnessFin2_summable.1 geometricWitnessFin2_summable.2 2
  refine ⟨h1_ne, h2_ne, fun i _ ↦ pertFixedPointIter_sub_sum_isBigO 2 geometricPowerSeriesFin2
    geometricBaseVecFin2 ⟨2, geometricWitnessFin2_summable⟩ i,
    ⟨δ, hδ, C, hC, fun ε hε ↦ ⟨(hbound ε hε).1, (hbound ε hε).2.2⟩⟩⟩

private noncomputable def coupledBilinearFin2Linear :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x :=
    { toFun := fun y ↦ !₂[(1 / 2 : ℂ) * x 0 * y 1, x 0 * y 0 + (1 / 4 : ℂ) * x 1 * y 1]
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext y i; fin_cases i <;> simp <;> ring

/-- Coupled non-symmetric continuous bilinear map $b : \mathbb{C}^2 \times \mathbb{C}^2 \to
\mathbb{C}^2$ given by $b(x, y) = (\tfrac{1}{2} x_0 y_1, x_0 y_0 + \tfrac{1}{4} x_1 y_1)$. -/
noncomputable def coupledBilinearFin2 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous₂ coupledBilinearFin2Linear 2 fun x y ↦ by
    have hx0 := PiLp.norm_apply_le x 0
    have hx1 := PiLp.norm_apply_le x 1
    have hy0 := PiLp.norm_apply_le y 0
    have hy1 := PiLp.norm_apply_le y 1
    have h0 : ‖coupledBilinearFin2Linear x y 0‖ ≤ (1 / 2 : ℝ) * ‖x‖ * ‖y‖ := by
      simp only [coupledBilinearFin2Linear, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, norm_mul]
      have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [h12]; gcongr
    have h1 : ‖coupledBilinearFin2Linear x y 1‖ ≤ (5 / 4 : ℝ) * ‖x‖ * ‖y‖ := by
      simp only [coupledBilinearFin2Linear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one]
      have h14 : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
      calc
        ‖x 0 * y 0 + (1 / 4 : ℂ) * x 1 * y 1‖
          ≤ ‖x 0 * y 0‖ + ‖(1 / 4 : ℂ) * x 1 * y 1‖ := norm_add_le _ _
        _ = ‖x 0‖ * ‖y 0‖ + (1 / 4 : ℝ) * ‖x 1‖ * ‖y 1‖ := by simp only [norm_mul, h14]
        _ ≤ ‖x‖ * ‖y‖ + (1 / 4 : ℝ) * ‖x‖ * ‖y‖ := by gcongr
        _ = (5 / 4 : ℝ) * ‖x‖ * ‖y‖ := by ring
    have hsq : ‖coupledBilinearFin2Linear x y‖ ^ 2 ≤ (2 * ‖x‖ * ‖y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0sq := sq_le_sq' (by linarith [norm_nonneg (coupledBilinearFin2Linear x y 0)]) h0
      have h1sq := sq_le_sq' (by linarith [norm_nonneg (coupledBilinearFin2Linear x y 1)]) h1
      calc
        ‖coupledBilinearFin2Linear x y 0‖ ^ 2 + ‖coupledBilinearFin2Linear x y 1‖ ^ 2
          ≤ ((1 / 2 : ℝ) * ‖x‖ * ‖y‖) ^ 2 + ((5 / 4 : ℝ) * ‖x‖ * ‖y‖) ^ 2 := add_le_add h0sq h1sq
        _ = (29 / 16 : ℝ) * (‖x‖ * ‖y‖) ^ 2 := by ring
        _ ≤ 4 * (‖x‖ * ‖y‖) ^ 2 := by gcongr; norm_num
        _ = (2 * ‖x‖ * ‖y‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Definitional application formula for `Papers.arxiv_2411_13531.coupledBilinearFin2`. -/
@[simp]
theorem coupledBilinearFin2_apply (x y : EuclideanSpace ℂ (Fin 2)) :
    coupledBilinearFin2 x y = !₂[(1 / 2 : ℂ) * x 0 * y 1, x 0 * y 0 + (1 / 4 : ℂ) * x 1 * y 1] := by
  rfl

/-- Nonzero fixed point $(1, 2) \in \mathbb{C}^2$ of
`Papers.arxiv_2411_13531.coupledBilinearFin2`. -/
noncomputable def coupledFixedPointFin2 : EuclideanSpace ℂ (Fin 2) := !₂[(1 : ℂ), (2 : ℂ)]

/-- Definitional formula for `Papers.arxiv_2411_13531.coupledFixedPointFin2`. -/
theorem coupledFixedPointFin2_def :
    coupledFixedPointFin2 = !₂[(1 : ℂ), (2 : ℂ)] := by rfl

/-- Explicit nontrivial witness on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`): the coupled
non-symmetric bilinear map `Papers.arxiv_2411_13531.coupledBilinearFin2` has nonzero fixed point
$(1, 2)$, whose
Jacobian admits eigenvalue $2$ outside the open unit disk and with real part $2 \ge 1$. -/
theorem coupledBilinearFin2_witness :
    coupledBilinearFin2 !₂[(1 : ℂ), (0 : ℂ)] !₂[(0 : ℂ), (1 : ℂ)] ≠
        coupledBilinearFin2 !₂[(0 : ℂ), (1 : ℂ)] !₂[(1 : ℂ), (0 : ℂ)] ∧
      coupledFixedPointFin2 ≠ 0 ∧
      coupledBilinearFin2 coupledFixedPointFin2 coupledFixedPointFin2 = coupledFixedPointFin2 ∧
      Module.End.HasEigenvalue
        (bilinearJacobian coupledBilinearFin2 coupledFixedPointFin2 :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) (2 : ℂ) ∧
      (2 : ℂ) ∈ spectrum ℂ (bilinearJacobian coupledBilinearFin2 coupledFixedPointFin2) ∧
      (2 : ℂ) ∉ Metric.ball (0 : ℂ) 1 ∧
      1 ≤ (2 : ℂ).re := by
  have hfix :
      coupledBilinearFin2 coupledFixedPointFin2 coupledFixedPointFin2 = coupledFixedPointFin2 := by
    ext i
    fin_cases i <;> simp [coupledFixedPointFin2_def]
    norm_num
  have hxbar : coupledFixedPointFin2 ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [coupledFixedPointFin2_def] at h00
  refine ⟨fun hsym ↦ ?_, hxbar, hfix,
    hasEigenvalue_bilinearJacobian_of_fixed coupledBilinearFin2 hfix hxbar,
    mem_spectrum_bilinearJacobian_of_fixed coupledBilinearFin2 hfix hxbar,
    by simp [Metric.mem_ball, dist_zero_right], by norm_num⟩
  have h00 := congr_fun (congr_arg WithLp.ofLp hsym) 0
  simp at h00

/-- Bilinear perturbation recurrence discrepancy witness: at `xbar = y = (1, 2)` and
`ε = 1 / 2`, exact `y' = L y + ε b(y, y)` satisfies `xbar + ε y' = b(xbar + ε y, xbar + ε y)`
but differs strictly from the un-divided expression `ε L y + ε ^ 2 b(y, y)`. -/
theorem bilinear_perturbation_line1039_discrepancy :
    let b := coupledBilinearFin2; let xbar := coupledFixedPointFin2; let ε : ℝ := 1 / 2
    let y' := bilinearJacobian b xbar xbar + ε • b xbar xbar
    xbar + ε • y' = b (xbar + ε • xbar) (xbar + ε • xbar) ∧
      y' ≠ ε • bilinearJacobian b xbar xbar + (ε ^ 2) • b xbar xbar := by
  extract_lets b xbar ε y'
  have hfix : b xbar xbar = xbar := coupledBilinearFin2_witness.2.2.1
  have hL : bilinearJacobian b xbar xbar = (2 : ℂ) • xbar := by
    rw [bilinearJacobian_apply, hfix, two_smul]
  have hy' : y' = (5 / 2 : ℂ) • xbar := by
    simp only [y', ε, hL, hfix, real_smul_eq_complex_smul]; rw [← add_smul]; norm_num
  have hxy : xbar + ε • y' = (9 / 4 : ℂ) • xbar := by
    rw [hy', show ε = (1 / 2 : ℝ) from rfl, real_smul_eq_complex_smul, smul_smul]
    nth_rw 1 [← one_smul ℂ xbar]; rw [← add_smul]; norm_num
  have hb : b (xbar + ε • xbar) (xbar + ε • xbar) = (9 / 4 : ℂ) • xbar := by
    have hs : xbar + ε • xbar = (3 / 2 : ℂ) • xbar := by
      rw [show ε = (1 / 2 : ℝ) from rfl, real_smul_eq_complex_smul]
      nth_rw 1 [← one_smul ℂ xbar]; rw [← add_smul]; norm_num
    rw [hs, map_smul, map_smul, smul_apply, hfix, smul_smul]; norm_num
  refine ⟨hxy.trans hb.symm, fun heq ↦ coupledBilinearFin2_witness.2.1 ?_⟩
  have hrhs : ε • bilinearJacobian b xbar xbar + (ε ^ 2) • b xbar xbar = (5 / 4 : ℂ) • xbar := by
    simp only [ε, hL, hfix, real_smul_eq_complex_smul, smul_smul]; rw [← add_smul]; norm_num
  rw [hy', hrhs] at heq
  exact (smul_eq_zero.mp (by rw [sub_smul, heq, sub_self] :
    ((5 / 2 : ℂ) - (5 / 4 : ℂ)) • xbar = 0)).resolve_left (by norm_num)

end Fin2Witnesses

end Papers.arxiv_2411_13531
