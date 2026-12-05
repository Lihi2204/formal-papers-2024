module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Morfe, Felix Otto, Christian Wagner,
   "The Gaussian free-field as a stream function: continuum version of the scale-by-scale
   homogenization result", arXiv:2404.00709, https://arxiv.org/abs/2404.00709. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00709.ResiduumMomentEstimate

/-!
# Explicit Continuum Gaussian Shell Driver Model and Non-Degeneracy Witness

Constructs an explicit four-mode (`κ = Fin 4`) continuum Gaussian shell white-noise driver
family at coupling $\varepsilon = 1/2 > 0$ on `MultiWienerSpace (Fin 4)`, verifying that every
standing hypothesis in the scale-by-scale homogenization chain (`IsHelmholtzDriver`,
`IsStationaryIsotropicDriver`, `IsShellCovarianceDriver`, and `[dσ ∇dφ] = 0`) is jointly
satisfied by a genuinely non-degenerate, non-commutative Gaussian model:

- Modes $k \in \{0, 1\}$ carry the stream-function white noise $d\psi$ (even under spatial
  inversion $x \mapsto -x$), its Hessian $\nabla^2 d\psi$, the corrector gradient $\nabla d\phi$
  with `[dψ ∇dφ] = -J / (2\tilde\lambda)$ and isotropic covariation
  $[\partial_i d\phi \cdot \partial_j d\phi] = \frac{1}{2\tilde\lambda^2}\delta_{ij}$, and the
  flux-corrector gradient $\nabla d\sigma$ satisfying the Helmholtz identity
  $\tilde\lambda \nabla d\phi + d\psi\,J = J \nabla d\sigma$ (`\label{wr01}`).
- Modes $k \in \{2, 3\}$ carry the odd-parity fields $d\phi$, $\nabla d\psi$,
  $\nabla\partial_i d\phi$, and $d\sigma$ concentrated on the spectral shell $L(s)^2 (-\Delta) = 1$,
  satisfying $\tilde\lambda \Delta d\phi = (J\nabla d\psi)\cdot$ (`\label{wr30}`) and
  $[(-J\nabla d\psi) \cdot d\phi] = \mathrm{tr}(J[d\psi\,\nabla d\phi]) = 1/\tilde\lambda$.

Finally, on `MultiWienerSpace (Fin 4)`, we realize the stream function
$$\psi_s(\omega) = \frac{1}{\sqrt{2}}\bigl(W^{(0)}_s(\omega) + W^{(1)}_s(\omega)\bigr)$$
and verify via `psi_second_and_fourth_moment` that $\mathbb{E}[\psi_s^2] = s$ and
$\mathbb{E}[\psi_s^4] = 3 s^2$.

## Main declarations

* `Papers.«arxiv-2404.00709».witnessDψ`, `Papers.«arxiv-2404.00709».witnessGradDψ`,
  `Papers.«arxiv-2404.00709».witnessHessDψ`, `Papers.«arxiv-2404.00709».witnessDφ`,
  `Papers.«arxiv-2404.00709».witnessLapDφ`, `Papers.«arxiv-2404.00709».witnessGradDφ`,
  `Papers.«arxiv-2404.00709».witnessLapGradDφ`, `Papers.«arxiv-2404.00709».witnessGradPartialDφ`,
  `Papers.«arxiv-2404.00709».witnessDσ`, `Papers.«arxiv-2404.00709».witnessGradDσ`.
* `Papers.«arxiv-2404.00709».witness_isHelmholtzDriver`,
  `Papers.«arxiv-2404.00709».witness_isStationaryIsotropicDriver`,
  `Papers.«arxiv-2404.00709».witness_isShellCovarianceDriver`,
  `Papers.«arxiv-2404.00709».witness_covRate_dσ_gradDφ`.
* `Papers.«arxiv-2404.00709».witnessPsi`, `Papers.«arxiv-2404.00709».witnessPsi_moments`,
  `Papers.«arxiv-2404.00709».erratum_adda04_discrepancy`.

## Source correspondence

* `7009527.tex`: Section 2 (`\label{wr01}`, `\label{wr24}`,
  `\label{wr30}`, `\label{wr31}`, `\label{wr13}`, `\label{cw14}`) and Section 3 (`\label{wr18}`,
  `\label{wr26}`, `\label{wr32}`, `\label{wr35}`, `\label{wr18b}`, `\label{wr18c}`,
  `\label{adda04}`, `\label{fosw02}`).

## Notes

* Display equation `\label{adda04}` (`7009527.tex`, line 858) prints `+ \varepsilon^2 \E|\phi|^2 ds`
  instead of `+ \varepsilon^2 \E|\tilde\phi|^2 ds` (line 911); `erratum_adda04_discrepancy`
  isolates the exact discrepancy $\int_s^t \varepsilon^2 \mathbb{E}|\tilde\phi_v|^2\,dv$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2404_00709

section GaussianShellWitness

/-- Elementary $2 \times 2$ matrix unit $E_{r,c}$ scaled by `val`. -/
def matE (r c : ℕ) (val : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = r ∧ j.val = c then val else 0

/-- Entrywise evaluation of `matE`. -/
@[simp]
theorem matE_apply (r c : ℕ) (val : ℝ) (i j : Fin 2) :
    matE r c val i j = if i.val = r ∧ j.val = c then val else 0 := rfl

private lemma frobNormSq_matE (r c : ℕ) (val : ℝ) (hr : r < 2) (hc : c < 2) :
    frobNormSq (matE r c val) = val ^ 2 := by
  simp only [frobNormSq_apply, matE_apply]
  interval_cases r <;> interval_cases c <;> simp

private lemma trace_matE (r c : ℕ) (val : ℝ) (hr : r < 2) (hc : c < 2) :
    Matrix.trace (matE r c val) = if r = c then val else 0 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, matE_apply]
  interval_cases r <;> interval_cases c <;> simp

/-- Four-mode stream-function white-noise coefficient $d\psi_k(s)$ (`κ = Fin 4`). -/
def witnessDψ (k : Fin 4) (_s : ℝ≥0) : ℝ :=
  if k.val = 0 ∨ k.val = 1 then 1 / Real.sqrt 2 else 0

/-- Four-mode gradient stream-function white-noise coefficient $(\nabla d\psi)_{i,k}(s)$. -/
def witnessGradDψ (i : Fin 2) (k : Fin 4) (s : ℝ≥0) : ℝ :=
  if k.val = 2 ∧ i.val = 1 then 1 / (Real.sqrt 2 * scaleL (s : ℝ))
  else if k.val = 3 ∧ i.val = 0 then -(1 / (Real.sqrt 2 * scaleL (s : ℝ)))
  else 0

/-- Four-mode Hessian stream-function white-noise coefficient $(\nabla^2 d\psi)_k(s)$. -/
def witnessHessDψ (k : Fin 4) (s : ℝ≥0) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k.val = 0 then matE 1 1 (-(1 / (Real.sqrt 2 * (scaleL (s : ℝ)) ^ 2)))
  else if k.val = 1 then matE 0 0 (-(1 / (Real.sqrt 2 * (scaleL (s : ℝ)) ^ 2)))
  else 0

/-- Four-mode corrector gradient $(\nabla d\phi)_k(s)$ at $\varepsilon = 1/2$. -/
def witnessGradDφ (k : Fin 4) (s : ℝ≥0) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k.val = 0 then matE 1 0 (-(1 / (Real.sqrt 2 * effDiffProxy (1 / 2) (s : ℝ))))
  else if k.val = 1 then matE 0 1 (1 / (Real.sqrt 2 * effDiffProxy (1 / 2) (s : ℝ)))
  else 0

/-- Four-mode Laplacian corrector gradient
$(\Delta\nabla d\phi)_k(s) = -L(s)^{-2}(\nabla d\phi)_k(s)$. -/
def witnessLapGradDφ (k : Fin 4) (s : ℝ≥0) : Matrix (Fin 2) (Fin 2) ℝ :=
  -((scaleL (s : ℝ)) ^ 2)⁻¹ • witnessGradDφ k s

/-- Four-mode flux-corrector gradient $(\nabla d\sigma)_k(s)$. -/
def witnessGradDσ (k : Fin 4) (_s : ℝ≥0) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k.val = 0 then matE 1 1 (1 / Real.sqrt 2)
  else if k.val = 1 then matE 0 0 (1 / Real.sqrt 2)
  else 0

/-- Four-mode corrector white-noise coefficient $d\phi_{i,k}(s)$ at $\varepsilon = 1/2$. -/
def witnessDφ (i : Fin 2) (k : Fin 4) (s : ℝ≥0) : ℝ :=
  if (k.val = 2 ∧ i.val = 0) ∨ (k.val = 3 ∧ i.val = 1) then
    scaleL (s : ℝ) / (Real.sqrt 2 * effDiffProxy (1 / 2) (s : ℝ))
  else 0

/-- Four-mode Laplacian corrector white-noise coefficient $(\Delta d\phi)_{i,k}(s)$. -/
def witnessLapDφ (i : Fin 2) (k : Fin 4) (s : ℝ≥0) : ℝ :=
  -((scaleL (s : ℝ)) ^ 2)⁻¹ * witnessDφ i k s

/-- Four-mode directional-derivative corrector gradient $(\nabla\partial_i d\phi)_k(s)$. -/
def witnessGradPartialDφ (i : Fin 2) (k : Fin 4) (s : ℝ≥0) : Matrix (Fin 2) (Fin 2) ℝ :=
  if (k.val = 2 ∧ i.val = 0) ∨ (k.val = 3 ∧ i.val = 1) then
    matE 0 0 (1 / (Real.sqrt 2 * scaleL (s : ℝ) * effDiffProxy (1 / 2) (s : ℝ)))
  else 0

/-- Four-mode flux-corrector white-noise coefficient $d\sigma_{i,k}(s)$. -/
def witnessDσ (i : Fin 2) (k : Fin 4) (s : ℝ≥0) : ℝ :=
  if (k.val = 2 ∧ i.val = 0) ∨ (k.val = 3 ∧ i.val = 1) then
    scaleL (s : ℝ) / Real.sqrt 2
  else 0

/-- The four-mode driver family satisfies `IsHelmholtzDriver` at $\varepsilon = 1/2$. -/
theorem witness_isHelmholtzDriver :
    IsHelmholtzDriver (1 / 2) witnessDψ witnessHessDψ witnessGradDφ
      witnessLapGradDφ witnessGradDσ := by
  intro k s
  have hL_ne : Real.exp (s : ℝ) ≠ 0 := Real.exp_ne_zero (s : ℝ)
  have hlam1 : √(1 + (s : ℝ) * (1 / 4)) ≠ 0 := by positivity
  have hlam2 : √(1 + (2 ^ 2)⁻¹ * (s : ℝ)) ≠ 0 := by positivity
  have hsq2 : √2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      first
      | (simp [witnessDψ, witnessGradDφ, witnessGradDσ, Matrix.mul_apply, Fin.sum_univ_two]; done)
      | { suffices -(effDiffProxy (1 / 2) (s : ℝ) *
              (1 / (√2 * effDiffProxy (1 / 2) (s : ℝ)))) + 1 / √2 = 0 by
            simpa [witnessDψ, witnessGradDφ, witnessGradDσ, Matrix.mul_apply, Fin.sum_univ_two]
          simp only [effDiffProxy_apply, one_div, inv_pow]
          field_simp [hlam1, hsq2]
          ring }
      | { suffices effDiffProxy (1 / 2) (s : ℝ) *
              (1 / (√2 * effDiffProxy (1 / 2) (s : ℝ))) - 1 / √2 = 0 by
            simpa [witnessDψ, witnessGradDφ, witnessGradDσ, Matrix.mul_apply, Fin.sum_univ_two,
              sub_eq_add_neg]
          simp only [effDiffProxy_apply, one_div, inv_pow]
          field_simp [hlam1, hsq2]
          ring }
  · ext a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      first
      | (simp [witnessLapGradDφ, witnessGradDφ, witnessHessDψ, Matrix.mul_apply,
          Fin.sum_univ_two]; done)
      | { suffices effDiffProxy (1 / 2) (s : ℝ) *
              (((scaleL (s : ℝ)) ^ 2)⁻¹ * (1 / (√2 * effDiffProxy (1 / 2) (s : ℝ)))) =
              ((scaleL (s : ℝ)) ^ 2)⁻¹ * (1 / √2) by
            simpa [witnessLapGradDφ, witnessGradDφ, witnessHessDψ, Matrix.mul_apply,
              Fin.sum_univ_two]
          simp only [effDiffProxy_apply, scaleL_apply, one_div, inv_pow]
          have h : √(1 + (2 ^ 2)⁻¹ * (s : ℝ)) * (√(1 + (2 ^ 2)⁻¹ * (s : ℝ)))⁻¹ = 1 :=
            mul_inv_cancel₀ hlam2
          linear_combination ((Real.exp (s : ℝ) ^ 2)⁻¹ * (√2)⁻¹) * h }
  · ext a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [witnessHessDψ, Matrix.transpose_apply]
  · fin_cases k <;>
      simp [witnessHessDψ, witnessDψ, trace_matE]
  · simp [witnessLapGradDφ]

/-- The four-mode driver family satisfies `IsStationaryIsotropicDriver` at $\varepsilon = 1/2$. -/
theorem witness_isStationaryIsotropicDriver :
    IsStationaryIsotropicDriver witnessDψ witnessGradDψ witnessDφ witnessGradDφ
      witnessGradPartialDφ witnessDσ := by
  intro s
  have hsq2 : √2 ≠ 0 := by positivity
  have hsq2_sq : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [covRate_apply, Fin.sum_univ_four, witnessDψ]
    field_simp [hsq2]
    linarith [hsq2_sq]
  · intro i a b
    simp [covRate_apply, Fin.sum_univ_four, witnessDψ, witnessGradPartialDφ]
  · intro i m j
    simp [covRate_apply, Fin.sum_univ_four, witnessDφ, witnessGradDφ]
  · intro i a b c d
    simp [covRate_apply, Fin.sum_univ_four, witnessGradDφ, witnessGradPartialDφ]
  · intro i a b c d
    simp [covRate_apply, Fin.sum_univ_four, witnessGradDφ, witnessGradDψ,
      Matrix.vecMulVec, Matrix.mulVec, dotProduct]
  · intro j
    simp [covRate_apply, Fin.sum_univ_four, witnessDψ, witnessDσ]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, covRate_apply,
        witnessDψ, witnessGradDφ]

/-- The four-mode driver family satisfies `IsShellCovarianceDriver` at $\varepsilon = 1/2$. -/
theorem witness_isShellCovarianceDriver :
    IsShellCovarianceDriver (1 / 2) witnessDψ witnessGradDψ witnessDφ witnessLapDφ
      witnessGradDφ witnessGradPartialDφ witnessDσ witnessGradDσ := by
  intro s
  have hL_ne : Real.exp (s : ℝ) ≠ 0 := Real.exp_ne_zero (s : ℝ)
  have hlam : √(1 + (2 ^ 2)⁻¹ * (s : ℝ)) ≠ 0 := by positivity
  have hsq2 : √2 ≠ 0 := by positivity
  have hsq2_sq : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · suffices h : (1 / (√2 * effDiffProxy (1 / 2) (s : ℝ))) ^ 2 +
        (1 / (√2 * effDiffProxy (1 / 2) (s : ℝ))) ^ 2 =
        (scaleL (s : ℝ) / (√2 * effDiffProxy (1 / 2) (s : ℝ))) *
          (((scaleL (s : ℝ)) ^ 2)⁻¹ * (scaleL (s : ℝ) / (√2 * effDiffProxy (1 / 2) (s : ℝ)))) +
        (scaleL (s : ℝ) / (√2 * effDiffProxy (1 / 2) (s : ℝ))) *
          (((scaleL (s : ℝ)) ^ 2)⁻¹ * (scaleL (s : ℝ) / (√2 * effDiffProxy (1 / 2) (s : ℝ)))) by
      simpa [Fin.sum_univ_four, Fin.sum_univ_two, witnessGradDφ, witnessDφ, witnessLapDφ,
        frobNormSq_matE] using h
    simp only [scaleL_apply, effDiffProxy_apply, one_div, inv_pow]
    rw [sq (Real.exp (s : ℝ))]
    field_simp [hL_ne, hlam, hsq2]
  · intro k i
    fin_cases k <;> fin_cases i <;>
      first
      | (simp [witnessLapDφ, witnessDφ, witnessGradDψ, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]; done)
      | { suffices h : effDiffProxy (1 / 2) (s : ℝ) *
              (((scaleL (s : ℝ)) ^ 2)⁻¹ * (scaleL (s : ℝ) / (√2 * effDiffProxy (1 / 2) (s : ℝ)))) =
              1 / (√2 * scaleL (s : ℝ)) by
            simpa [witnessLapDφ, witnessDφ, witnessGradDψ, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two] using h
          simp only [scaleL_apply, effDiffProxy_apply, one_div, inv_pow]
          rw [sq (Real.exp (s : ℝ))]
          field_simp [hL_ne, hlam, hsq2] }
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, witnessDφ, witnessGradDψ, witnessDψ,
      witnessGradDφ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      covRate_apply]
    field_simp [hL_ne, hlam, hsq2]
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, covRate_apply, witnessGradDψ, witnessDψ]
    field_simp [hL_ne, hsq2]
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, witnessGradPartialDφ, witnessGradDφ]
    field_simp [hL_ne, hlam, hsq2]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (simp [Fin.sum_univ_four, Fin.sum_univ_two, witnessGradDφ]; done)
      | { suffices (1 / (√2 * effDiffProxy (1 / 2) (s : ℝ))) *
              (1 / (√2 * effDiffProxy (1 / 2) (s : ℝ))) =
              (1 / 2) * ((1 / (√2 * effDiffProxy (1 / 2) (s : ℝ))) ^ 2 +
                (1 / (√2 * effDiffProxy (1 / 2) (s : ℝ))) ^ 2) by
            simpa [Fin.sum_univ_four, Fin.sum_univ_two, witnessGradDφ, frobNormSq_matE]
          simp only [effDiffProxy_apply, one_div, inv_pow]
          field_simp [hlam, hsq2]
          ring }
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, covRate_apply, witnessDφ, witnessGradDφ]
    field_simp [hL_ne, hlam, hsq2]
  · simp [Fin.sum_univ_four, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      witnessGradDφ, witnessGradDσ]
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, covRate_apply, witnessDσ, witnessGradDσ]
    field_simp [hL_ne, hsq2]
    exact hsq2_sq.symm

/-- Point-reflection parity orthogonality `[dσ_i (∇dφ)_{mj}] = 0` for the four-mode witness. -/
theorem witness_covRate_dσ_gradDφ (v : ℝ≥0) (i m j : Fin 2) :
    covRate (witnessDσ i) (fun k u ↦ witnessGradDφ k u m j) v = 0 := by
  simp [covRate_apply, Fin.sum_univ_four, witnessDσ, witnessGradDφ]

/-- Concrete Gaussian stream function $\psi_s(\omega) = \frac{1}{\sqrt{2}}(W^{(0)}_s + W^{(1)}_s)$
on the four-dimensional canonical Wiener space `MultiWienerSpace (Fin 4)`. -/
def witnessPsi (s : ℝ≥0) (ω : MultiWienerSpace (Fin 4)) : ℝ :=
  (1 / Real.sqrt 2) * (multiWienerCoord 0 s ω + multiWienerCoord 1 s ω)

/-- `witnessPsi` is a localized multi-Brownian Itô process with zero drift and diffusion
`k ↦ witnessDψ k s`. -/
theorem witnessPsi_isMultiLocalItoProcess :
    IsMultiLocalItoProcess witnessPsi (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k s _ ↦ witnessDψ k s) := by
  have hsum := ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 4) 0).add
    (IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 4) 1)).smul (1 / Real.sqrt 2)
  refine hsum.congr_ae hsum.isStronglyPredictable_X stronglyMeasurable_const
    (fun _ ↦ stronglyMeasurable_const)
    (.of_forall fun _ _ ↦ rfl)
    (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; norm_num)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by dsimp only [Pi.add_apply]; norm_num)
    (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by fin_cases k <;> simp [witnessDψ])

private lemma witnessPsi_memLp_pow (p : ℝ≥0) (s : ℝ≥0) :
    MemLp (witnessPsi s) p (multiWienerMeasure (Fin 4)) := by
  have h0 : MemLp (multiWienerCoord (κ := Fin 4) 0 s) p (multiWienerMeasure (Fin 4)) := by
    simpa only [multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 4) 0 (zero_le : (0 : ℝ≥0) ≤ s) p
  have h1 : MemLp (multiWienerCoord (κ := Fin 4) 1 s) p (multiWienerMeasure (Fin 4)) := by
    simpa only [multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 4) 1 (zero_le : (0 : ℝ≥0) ≤ s) p
  exact (h0.add h1).const_mul (1 / Real.sqrt 2)

/-- Non-degeneracy of the concrete Gaussian stream function on `MultiWienerSpace (Fin 4)`:
$\mathbb{E}[\psi_s^2] = s$ and $\mathbb{E}[\psi_s^4] = 3 s^2$ for all $s \ge 0$. -/
theorem witnessPsi_moments (s : ℝ≥0) :
    (∫ ω, (witnessPsi s ω) ^ 2 ∂multiWienerMeasure (Fin 4)) = (s : ℝ) ∧
    (∫ ω, (witnessPsi s ω) ^ 4 ∂multiWienerMeasure (Fin 4)) = 3 * (s : ℝ) ^ 2 := by
  let P := multiWienerMeasure (Fin 4)
  let ℱ := multiWienerFiltration (Fin 4)
  let hW := fun k : Fin 4 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 4) k
  have hW_cont : ∀ k : Fin 4, ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hdψ_norm : ∀ u : ℝ≥0, covRate witnessDψ witnessDψ u = 1 := fun u ↦
    (witness_isStationaryIsotropicDriver u).1
  have hψ_ito : IsMultiItoProcess ℱ (multiWienerCoord (κ := Fin 4)) P hW
      witnessPsi (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k u _ ↦ witnessDψ k u) := by
    refine isMultiLocalItoProcess_to_isMultiItoProcess witnessPsi_isMultiLocalItoProcess
      stronglyMeasurable_const (memLp_const _) (fun u ↦ witnessPsi_memLp_pow 2 u)
      ((brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩)
      fun k ↦ (brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const (witnessDψ k 0)⟩
  have hψ_pred : IsStronglyPredictable ℱ witnessPsi := hψ_ito.isStronglyPredictable_X
  have hψ1_bi : BrownianIntegrable ℱ P witnessPsi := hψ_ito.brownianIntegrable hW_cont
  have hψdψ_bi (k : Fin 4) :
      BrownianIntegrable ℱ P (fun u ω ↦ 2 * witnessPsi u ω * witnessDψ k u) := by
    refine ⟨(hψ_pred.const_mul 2).mul_const (witnessDψ k 0), fun T ↦ ?_⟩
    have hdom := (hψ1_bi.const_mul (2 * |witnessDψ k 0|)).memLp T
    refine hdom.mono
      ((((hψ_pred.const_mul 2).mul_const (witnessDψ k 0)).mono
        (Filtration.predictable_le_prod _)).aestronglyMeasurable) ?_
    filter_upwards with ⟨u, ω⟩
    dsimp only [Function.uncurry_apply_pair]
    have hd_eq : witnessDψ k u = witnessDψ k 0 := by fin_cases k <;> rfl
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hd_eq,
      Real.norm_eq_abs (2 * |witnessDψ k 0| * _), abs_mul, abs_mul,
      abs_of_pos two_pos, abs_abs]
    ring_nf
    exact le_rfl
  have hψ2_loc := isMultiLocalItoProcess_sq witnessPsi_isMultiLocalItoProcess
  have hdrift2_eq : (fun u (ω : MultiWienerSpace (Fin 4)) ↦
      2 * witnessPsi u ω * 0 + ∑ k : Fin 4, (witnessDψ k u) ^ 2) = fun _ _ ↦ (1 : ℝ) := by
    ext u ω
    have hn := hdψ_norm u
    simp only [covRate_apply, ← sq] at hn
    linarith
  have hψ2_lp (u : ℝ≥0) : MemLp (fun ω ↦ (witnessPsi u ω) ^ 2) 2 P := by
    have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
      change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
      norm_cast; norm_num⟩
    have hmul := @MemLp.mul _ _ _ _ _ _ _ _ _ _ (witnessPsi_memLp_pow 4 u)
      (witnessPsi_memLp_pow 4 u) h442
    convert hmul using 1
    ext ω; dsimp only [Pi.mul_apply]; ring
  have hψ2_ito : IsMultiItoProcess ℱ (multiWienerCoord (κ := Fin 4)) P hW
      (fun u ω ↦ (witnessPsi u ω) ^ 2) (fun _ ↦ 0 ^ 2)
      (fun u ω ↦ 2 * witnessPsi u ω * 0 + ∑ k : Fin 4, (witnessDψ k u) ^ 2)
      (fun k u ω ↦ 2 * witnessPsi u ω * witnessDψ k u) := by
    refine isMultiLocalItoProcess_to_isMultiItoProcess hψ2_loc
      stronglyMeasurable_const (memLp_const _) hψ2_lp ?_ hψdψ_bi
    refine ⟨hψ2_loc.isStronglyPredictable_drift, fun T ↦ ?_⟩
    have h1 := ((brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const (1 : ℝ)⟩).memLp T
    convert h1 using 1
    ext ⟨u, ω⟩
    exact congrFun (congrFun hdrift2_eq u) ω
  have hψ2_bi : BrownianIntegrable ℱ P (fun u ω ↦ (witnessPsi u ω) ^ 2) :=
    hψ2_ito.brownianIntegrable hW_cont
  have hψ3_loc := isMultiLocalItoProcess_mul witnessPsi_isMultiLocalItoProcess hψ2_loc
  have hψ3_ito : IsMultiItoProcess ℱ (multiWienerCoord (κ := Fin 4)) P hW
      (fun u ω ↦ witnessPsi u ω * (witnessPsi u ω) ^ 2) (fun _ ↦ 0 * 0 ^ 2)
      (fun u ω ↦ witnessPsi u ω *
          (2 * witnessPsi u ω * 0 + ∑ k : Fin 4, (witnessDψ k u) ^ 2) +
        (witnessPsi u ω) ^ 2 * 0 +
        ∑ k : Fin 4, witnessDψ k u * (2 * witnessPsi u ω * witnessDψ k u))
      (fun k u ω ↦ witnessPsi u ω * (2 * witnessPsi u ω * witnessDψ k u) +
        (witnessPsi u ω) ^ 2 * witnessDψ k u) := by
    refine isMultiLocalItoProcess_to_isMultiItoProcess hψ3_loc
      stronglyMeasurable_const (memLp_const _) ?_ ?_ ?_
    · intro u
      have h663 : ENNReal.HolderTriple 6 6 3 := ⟨by
        change ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((3 : ℝ≥0) : ℝ≥0∞)⁻¹
        norm_cast; norm_num⟩
      have h632 : ENNReal.HolderTriple 6 3 2 := ⟨by
        change ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
        norm_cast; norm_num⟩
      have h2_6 : MemLp (fun ω ↦ witnessPsi u ω * witnessPsi u ω) 3 P :=
        @MemLp.mul _ _ _ _ _ _ _ _ _ _ (witnessPsi_memLp_pow 6 u)
          (witnessPsi_memLp_pow 6 u) h663
      have h3_2 := @MemLp.mul _ _ _ _ _ _ _ _ _ _ (witnessPsi_memLp_pow 6 u) h2_6 h632
      convert h3_2 using 1
      ext ω; dsimp only [Pi.mul_apply]; ring
    · refine ⟨hψ3_loc.isStronglyPredictable_drift, fun T ↦ ?_⟩
      have h3 := (hψ1_bi.const_mul 3).memLp T
      convert h3 using 1
      ext ⟨u, ω⟩
      dsimp only [Function.uncurry_apply_pair]
      have hn := hdψ_norm u
      simp only [covRate_apply, ← sq] at hn
      have hsum3 : ∑ k : Fin 4, witnessDψ k u * (2 * witnessPsi u ω * witnessDψ k u) =
          2 * witnessPsi u ω * ∑ k : Fin 4, (witnessDψ k u) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum3, hn]
      ring
    · intro k
      refine ⟨(hψ3_loc.locallyBrownianIntegrable_diff k).isStronglyPredictable, fun T ↦ ?_⟩
      have hdom := ((hψ2_bi.const_mul (3 * |witnessDψ k 0|)).memLp T)
      refine hdom.mono
        (((hψ3_loc.locallyBrownianIntegrable_diff k).isStronglyPredictable.mono
          (Filtration.predictable_le_prod _)).aestronglyMeasurable) ?_
      filter_upwards with ⟨u, ω⟩
      dsimp only [Function.uncurry_apply_pair]
      have hd_eq : witnessDψ k u = witnessDψ k 0 := by fin_cases k <;> rfl
      rw [Real.norm_eq_abs, hd_eq,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _))]
      have habs3 :
          |witnessPsi u ω * (2 * witnessPsi u ω * witnessDψ k 0) +
            (witnessPsi u ω) ^ 2 * witnessDψ k 0| =
          3 * |witnessDψ k 0| * (witnessPsi u ω) ^ 2 := by
        calc |witnessPsi u ω * (2 * witnessPsi u ω * witnessDψ k 0) +
              (witnessPsi u ω) ^ 2 * witnessDψ k 0|
            = |3 * witnessDψ k 0 * (witnessPsi u ω) ^ 2| := by ring_nf
          _ = |3 * witnessDψ k 0| * |(witnessPsi u ω) ^ 2| := abs_mul _ _
          _ = 3 * |witnessDψ k 0| * (witnessPsi u ω) ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sq]
      rw [habs3]
  have hψ3_bi : BrownianIntegrable ℱ P (fun u ω ↦ witnessPsi u ω * (witnessPsi u ω) ^ 2) :=
    hψ3_ito.brownianIntegrable hW_cont
  have hψ3dψ_bi (k : Fin 4) :
      BrownianIntegrable ℱ P
        (fun u ω ↦ 2 * (witnessPsi u ω) ^ 2 * (2 * witnessPsi u ω * witnessDψ k u)) := by
    refine ⟨((hψ_pred.pow 2).const_mul 2).mul
      ((hψ_pred.const_mul 2).mul_const (witnessDψ k 0)), fun T ↦ ?_⟩
    have hdom := (hψ3_bi.const_mul (4 * |witnessDψ k 0|)).memLp T
    refine hdom.mono
      (((((hψ_pred.pow 2).const_mul 2).mul
        ((hψ_pred.const_mul 2).mul_const (witnessDψ k 0))).mono
        (Filtration.predictable_le_prod _)).aestronglyMeasurable) ?_
    filter_upwards with ⟨u, ω⟩
    dsimp only [Function.uncurry_apply_pair]
    have hd_eq : witnessDψ k u = witnessDψ k 0 := by fin_cases k <;> rfl
    have habs_rew :
        |2 * (witnessPsi u ω) ^ 2 * (2 * witnessPsi u ω * witnessDψ k 0)| =
        4 * |witnessDψ k 0| * |witnessPsi u ω * (witnessPsi u ω) ^ 2| := by
      calc |2 * (witnessPsi u ω) ^ 2 * (2 * witnessPsi u ω * witnessDψ k 0)|
          = |4 * witnessDψ k 0 * (witnessPsi u ω * (witnessPsi u ω) ^ 2)| := by ring_nf
        _ = |4 * witnessDψ k 0| * |witnessPsi u ω * (witnessPsi u ω) ^ 2| := abs_mul _ _
        _ = 4 * |witnessDψ k 0| * |witnessPsi u ω * (witnessPsi u ω) ^ 2| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [Real.norm_eq_abs, hd_eq, habs_rew,
      Real.norm_eq_abs (4 * |witnessDψ k 0| * _), abs_mul (4 * |witnessDψ k 0|),
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg _))]
  have hψ4_lp (u : ℝ≥0) : MemLp (fun ω ↦ (witnessPsi u ω) ^ 4) 2 P := by
    have h884 : ENNReal.HolderTriple 8 8 4 := ⟨by
      change ((8 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((8 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((4 : ℝ≥0) : ℝ≥0∞)⁻¹
      norm_cast; norm_num⟩
    have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
      change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
      norm_cast; norm_num⟩
    have h2_8 : MemLp (fun ω ↦ witnessPsi u ω * witnessPsi u ω) 4 P :=
      @MemLp.mul _ _ _ _ _ _ _ _ _ _ (witnessPsi_memLp_pow 8 u)
        (witnessPsi_memLp_pow 8 u) h884
    have h4_2 := @MemLp.mul _ _ _ _ _ _ _ _ _ _ h2_8 h2_8 h442
    convert h4_2 using 1
    ext ω; dsimp only [Pi.mul_apply]; ring
  exact psi_second_and_fourth_moment witnessPsi_isMultiLocalItoProcess hdψ_norm
    hψ2_lp hψ4_lp hψ2_bi hψdψ_bi hψ3dψ_bi s

/-- **Exact discrepancy identity for display equation `\label{adda04}` (`7009527.tex`, line 858)**:
after cancellation of the cross-terms
$\pm \varepsilon^2 \mathbb{E}[\tilde\sigma \cdot J\tilde\phi]/\tilde\lambda$,
the difference between $\mathbb{E}|\tilde\sigma_t|^2 - \mathbb{E}|\tilde\sigma_s|^2$ and the
$\phi = 0$ version of `\label{adda04}` equals
$\int_s^t \varepsilon^2 \mathbb{E}|\tilde\phi_v|^2\,dv$ (confirming that `\label{adda04}` requires
$\tilde\phi$ as in line 911 rather than an un-tilded field $\phi$). -/
theorem erratum_adda04_discrepancy {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (hpar_dσ : ∀ (v : ℝ≥0) (i m j : Fin 2), covRate (dσ i) (fun k u ↦ gradDφ k u m j) v = 0)
    {φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    (hσ : IsProxyFluxCorrectorSDE ε dψ gradDφ dσ φTil σTil)
    (hφ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (φTil s ω)) 2 (multiWienerMeasure κ))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hσ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (σTil s ω)) 2 (multiWienerMeasure κ))
    (hσ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (σTil s ω)))
    (hσ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * σTil s ω j *
          (ε * (dσ j k s + ∑ i : Fin 2, σTil s ω i * gradDφ k s i j +
            dψ k s * φTil s ω j))))
    {s t : ℝ≥0} (hst : s ≤ t)
    (hint₁ : IntegrableOn (fun v : ℝ≥0 ↦
      ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) *
        (∫ ω, vecNormSq (σTil v ω) ∂multiWienerMeasure κ) +
      ε ^ 2 * (scaleL (v : ℝ)) ^ 2) (Ioc s t) nnvolume)
    (hint₂ : IntegrableOn (fun v : ℝ≥0 ↦
      ε ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂multiWienerMeasure κ)) (Ioc s t) nnvolume) :
    ((∫ ω, vecNormSq (σTil t ω) ∂multiWienerMeasure κ) -
      (∫ ω, vecNormSq (σTil s ω) ∂multiWienerMeasure κ)) -
    (∫ v in Ioc s t,
      (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) *
          (∫ ω, vecNormSq (σTil v ω) ∂multiWienerMeasure κ) +
        ε ^ 2 * (scaleL (v : ℝ)) ^ 2) ∂nnvolume) =
    ∫ v in Ioc s t,
      ε ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂multiWienerMeasure κ) ∂nnvolume := by
  rw [proxyFluxCorrector_secondMoment_eq hH hIso hSh hpar_dσ hσ hφ2_lp hφ2_bi hσ2_lp hσ2_bi
    hσ_diff_bi hst, integral_add hint₁ hint₂]
  ring

end GaussianShellWitness

end Papers.arxiv_2404_00709
