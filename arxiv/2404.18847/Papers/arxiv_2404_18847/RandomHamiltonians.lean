module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v4), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2404_18847.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_18847.WelchBound

/-!
# Random-Eigenvalue Hamiltonians and Average Approximate Cyclic 2-Designs

This module formalizes Section 3.2 (Theorem 26, Eq. (24)) and Appendix F (Eqs. (F1)–(F8)) of
Gonzalez Avella, Czartowski, Goyeneche, and Życzkowski, *"Cyclic measurements and simplified
quantum state tomography"* (`arXiv:2404.18847v4`), under standard Lean axioms:

1. **Random-phase unitary ensemble and normalized $[0, 2\pi)^d$ Lebesgue average**:
   `randomPhaseUnitary`, `randomPhaseUnitary_mem_unitaryGroup`, `randomPhaseUnitary_pow`,
   `phaseCube`, `phaseAvg`, `randomPhaseDesignEps`, and `printedRandomPhaseDesignEps`.
2. **Exact 1D and $d$-dimensional product Lebesgue phase integrals**:
   `setIntegral_Ico_two_pi_exp_int` and `phaseAvg_exp_int_sum` proved via
   `MeasureTheory.Measure.restrict_pi_pi` and `MeasureTheory.integral_fintype_prod_eq_prod`.
3. **Average frame potential and error scaling** (Theorem 26, Eq. (F6)):
   `avgRandomPhaseFramePotential_two` and `avgRandomPhaseFramePotential_two_eq_welch`, proving
   $\langle F_2 \rangle = \binom{d+1}{2}^{-1} + \frac{d-1}{d(d+1)(k+1)} =
   (1 + \langle\varepsilon\rangle) W(d, 2)$ with
   $\langle\varepsilon\rangle = \frac{d-1}{2(k+1)}$.
4. **Source erratum counterexample for printed Eq. (24)**:
   `qubitSimplexTwoDesignBasis` (a genuine $2 \times 2$ unitary eigenbasis whose decoherence
   forms a simplex $2$-design in $\Delta_2$) and
   `avgRandomPhaseFramePotential_two_ne_printed_eps_two_zero` disproving the printed formula
   $\langle\varepsilon\rangle = \frac{2(d-1)}{k+1}$ at $d = 2, k = 0$.

## Main declarations

In `Papers.arxiv_2404_18847`: `randomPhaseUnitary`, `randomPhaseUnitary_mem_unitaryGroup`,
`randomPhaseUnitary_pow`, `phaseCube`, `phaseAvg`, `randomPhaseDesignEps`,
`printedRandomPhaseDesignEps`, `setIntegral_Ico_two_pi_exp_int`, `phaseAvg_exp_int_sum`,
`avgRandomPhaseFramePotential_two`, `avgRandomPhaseFramePotential_two_eq_welch`,
`qubitSimplexTwoDesignBasis`, `qubitSimplexTwoDesignBasis_mem_unitaryGroup`,
`qubitSimplexTwoDesignBasis_decohere_isSimplexDesign_two`,
`avgRandomPhaseFramePotential_two_ne_printed_eps_two_zero`.

## Source correspondence

- `Paper.tex` (`arXiv:2404.18847v4`), Section 3.2 (`\label{res2}`,
  Theorem 26, Eq. (24)) and Appendix F (`\label{app:randH_anyD_proof}`, Eqs. (F1)–(F8)).

## Formalization Notes

- **Theorem 26 (`Paper.tex:938` and `1721`, Eq. (24))**: Appendix F correctly derives the average
  frame potential $\langle F_2 \rangle = \frac{1}{\binom{d+1}{2}} + \frac{d-1}{d(d+1)(k+1)}$ in
  Eq. (F6). Comparing with Definition 24 (`framePotential 2 = (1 + ε) * welchBound d 2`, where
  `welchBound d 2 = 2 / (d * (d + 1))`) gives
  $\langle\varepsilon\rangle = \frac{d-1}{2(k+1)}$ (`randomPhaseDesignEps d k`), whereas Eq. (24)
  and `Paper.tex:1721` print $\langle\varepsilon\rangle = \frac{2(d-1)}{k+1}$
  (`printedRandomPhaseDesignEps d k`), off by a factor of $4$. At $d = 2, k = 0$ with
  `qubitSimplexTwoDesignBasis`, $\langle F_2 \rangle = 1/2 = (1 + 1/2) \cdot (1/3)$, whereas
  $(1 + \frac{2(2-1)}{0+1}) \cdot \frac{1}{3} = 1 \ne \frac{1}{2}$
  (`avgRandomPhaseFramePotential_two_ne_printed_eps_two_zero`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2404_18847

private lemma mul_star_self_c (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### 1. Random-Phase Unitary Ensemble and Phase Cube Average -/

section EnsembleAndMeasure

/-- The unitary $U(\mu) = V \mathrm{diag}(e^{i\mu_1}, \dots, e^{i\mu_d}) V^\dagger$
obtained from eigenbasis $V$ and eigenphases $\mu : \mathrm{Fin}\,d \to \mathbb{R}$. -/
noncomputable def randomPhaseUnitary {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (μ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  V * Matrix.diagonal (fun α ↦ Complex.exp (Complex.I * (μ α : ℂ))) * Vᴴ

/-- Definitional unfolding of `randomPhaseUnitary`. -/
lemma randomPhaseUnitary_def {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℝ) :
    randomPhaseUnitary V μ =
      V * Matrix.diagonal (fun α ↦ Complex.exp (Complex.I * (μ α : ℂ))) * Vᴴ := by rfl

/-- When $V \in \mathcal{U}(d)$, `randomPhaseUnitary V μ` belongs to $\mathcal{U}(d)$ for every
phase vector $\mu : \mathrm{Fin}\,d \to \mathbb{R}$. -/
theorem randomPhaseUnitary_mem_unitaryGroup {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (μ : Fin d → ℝ) :
    randomPhaseUnitary V μ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun α ↦ Complex.exp (Complex.I * (μ α : ℂ)))
  have hD : D ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext α β
    simp only [D, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [Complex.conj_I, Complex.conj_ofReal]
    · rfl
  have hVh : Vᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hV
  rw [randomPhaseUnitary_def]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hV hD) hVh

/-- Powers of `randomPhaseUnitary V μ` satisfy
$U(\mu)^n = V \mathrm{diag}(e^{i n \mu_\alpha}) V^\dagger$ for every $n \in \mathbb{N}$. -/
theorem randomPhaseUnitary_pow {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (μ : Fin d → ℝ) (n : ℕ) :
    randomPhaseUnitary V μ ^ n =
      V * Matrix.diagonal (fun α ↦ Complex.exp (Complex.I * ((n : ℂ) * (μ α : ℂ)))) * Vᴴ := by
  have hVV : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hV
  have hVV' : V * Vᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hV
  induction n with
  | zero => simp [Matrix.diagonal_one, hVV']
  | succ n ih =>
    rw [pow_succ, ih, randomPhaseUnitary_def]
    calc (V * Matrix.diagonal (fun α ↦ Complex.exp (Complex.I * ((n : ℂ) * (μ α : ℂ)))) * Vᴴ) *
          (V * Matrix.diagonal (fun α ↦ Complex.exp (Complex.I * (μ α : ℂ))) * Vᴴ)
        = V * (Matrix.diagonal (fun α ↦ Complex.exp (Complex.I * ((n : ℂ) * (μ α : ℂ)))) *
            (Vᴴ * V) * Matrix.diagonal (fun α ↦ Complex.exp (Complex.I * (μ α : ℂ)))) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun α ↦ Complex.exp (Complex.I * ((n : ℂ) * (μ α : ℂ)))) *
            Matrix.diagonal (fun α ↦ Complex.exp (Complex.I * (μ α : ℂ)))) * Vᴴ := by
          rw [hVV, Matrix.mul_one]
      _ = V * Matrix.diagonal
            (fun α ↦ Complex.exp (Complex.I * (((n + 1 : ℕ) : ℂ) * (μ α : ℂ)))) * Vᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext α β
          simp only [Matrix.diagonal_apply]
          split_ifs with h
          · rw [← Complex.exp_add]; congr 1; push_cast; ring
          · rfl

/-- The $d$-dimensional phase cube $[0, 2\pi)^d \subseteq (\mathrm{Fin}\,d \to \mathbb{R})$. -/
noncomputable def phaseCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) (2 * Real.pi))

/-- Definitional unfolding of `phaseCube`. -/
lemma phaseCube_def (d : ℕ) :
    phaseCube d = Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) (2 * Real.pi)) := by rfl

@[simp, grind =] lemma mem_phaseCube_iff (d : ℕ) (μ : Fin d → ℝ) :
    μ ∈ phaseCube d ↔ ∀ α : Fin d, μ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  simp [phaseCube_def]

/-- Normalized uniform Lebesgue expectation over $[0, 2\pi)^d$:
$\langle f \rangle = \frac{1}{(2\pi)^d} \int_{[0, 2\pi)^d} f(\mu)\,d\mu$. -/
noncomputable def phaseAvg {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * ∫ μ in phaseCube d, f μ

/-- Definitional unfolding of `phaseAvg`. -/
lemma phaseAvg_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    phaseAvg f = ((2 * Real.pi) ^ d)⁻¹ * ∫ μ in phaseCube d, f μ := by rfl

/-- True average approximation error $\langle\varepsilon\rangle = \frac{d - 1}{2(k + 1)}$
matching Eq. (F6) and Definition 24 of `arXiv:2404.18847v4`. -/
noncomputable def randomPhaseDesignEps (d k : ℕ) : ℝ :=
  ((d : ℝ) - 1) / (2 * ((k : ℝ) + 1))

/-- Definitional unfolding of `randomPhaseDesignEps`. -/
lemma randomPhaseDesignEps_def (d k : ℕ) :
    randomPhaseDesignEps d k = ((d : ℝ) - 1) / (2 * ((k : ℝ) + 1)) := by rfl

/-- Printed average approximation error $\langle\varepsilon\rangle = \frac{2(d - 1)}{k + 1}$ from
Eq. (24) and `Paper.tex:1721` of `arXiv:2404.18847v4`. -/
noncomputable def printedRandomPhaseDesignEps (d k : ℕ) : ℝ :=
  2 * ((d : ℝ) - 1) / ((k : ℝ) + 1)

/-- Definitional unfolding of `printedRandomPhaseDesignEps`. -/
lemma printedRandomPhaseDesignEps_def (d k : ℕ) :
    printedRandomPhaseDesignEps d k = 2 * ((d : ℝ) - 1) / ((k : ℝ) + 1) := by rfl

end EnsembleAndMeasure

/-! ### 2. Exact 1D and Product Lebesgue Phase Integrals -/

section PhaseIntegrals

/-- Exact 1D Lebesgue Fourier integral over $[0, 2\pi)$:
$\int_{[0, 2\pi)} e^{i m \theta}\,d\theta = 2\pi \delta_{m, 0}$ for all $m \in \mathbb{Z}$. -/
theorem setIntegral_Ico_two_pi_exp_int (m : ℤ) :
    (∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast; rfl
  · simp only [hm, ↓reduceIte]
    let c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun θ ↦ c⁻¹ * Complex.exp (c * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul c)
      have hF : HasDerivAt F (c⁻¹ * (Complex.exp (c * (θ : ℂ)) * c)) θ :=
        hlin.cexp.const_mul c⁻¹
      refine hF.congr_deriv ?_
      rw [← mul_assoc, mul_comm c⁻¹ _, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      simp [c, mul_assoc]
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : c * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    dsimp only [F]; rw [h2pi, h0, sub_self]

/-- Exact $d$-dimensional product Lebesgue phase average of
$e^{i \sum_{\alpha} c_\alpha \mu_\alpha}$ over $[0, 2\pi)^d$: equals $1$ if $c = 0$ and $0$
otherwise. -/
theorem phaseAvg_exp_int_sum {d : ℕ} (c : Fin d → ℤ) :
    ((2 * Real.pi) ^ d : ℂ)⁻¹ *
      (∫ μ in phaseCube d, Complex.exp (Complex.I * ∑ α : Fin d, (c α : ℂ) * (μ α : ℂ))) =
      if (∀ α : Fin d, c α = 0) then 1 else 0 := by
  let S : Set ℝ := Set.Ico (0 : ℝ) (2 * Real.pi)
  let ν : Fin d → Measure ℝ := fun _ ↦ volume.restrict S
  have hrest : (volume.restrict (phaseCube d) : Measure (Fin d → ℝ)) = Measure.pi ν := by
    rw [phaseCube_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  have hexp_prod : (fun μ : Fin d → ℝ ↦
      Complex.exp (Complex.I * ∑ α : Fin d, (c α : ℂ) * (μ α : ℂ))) =
      fun μ : Fin d → ℝ ↦ ∏ α : Fin d, Complex.exp (Complex.I * ((c α : ℂ) * (μ α : ℂ))) := by
    ext μ; rw [Finset.mul_sum, Complex.exp_sum]
  rw [hrest, hexp_prod, MeasureTheory.integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun (α : Fin d) (θ : ℝ) ↦ Complex.exp (Complex.I * ((c α : ℂ) * (θ : ℂ))))]
  have h1d : ∀ α : Fin d,
      (∫ θ : ℝ, Complex.exp (Complex.I * ((c α : ℂ) * (θ : ℂ))) ∂ν α) =
        if c α = 0 then (2 * Real.pi : ℂ) else 0 := fun α ↦
    setIntegral_Ico_two_pi_exp_int (c α)
  simp_rw [h1d]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  by_cases hc0 : ∀ α : Fin d, c α = 0
  · have hite : (if ∀ α : Fin d, c α = 0 then (1 : ℂ) else 0) = 1 := ite_eq_left_iff.mpr (by tauto)
    have hprod1 : (∏ α : Fin d, if c α = 0 then (2 * Real.pi : ℂ) else 0) =
        (2 * Real.pi : ℂ) ^ d := by
      simp [hc0]
    rw [hite, hprod1]
    exact inv_mul_cancel₀ (pow_ne_zero d h2pi_ne)
  · have hite : (if ∀ α : Fin d, c α = 0 then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr (fun h ↦ absurd h hc0)
    rw [hite]
    push Not at hc0
    obtain ⟨α₀, hα₀⟩ := hc0
    have hprod0 : (∏ α : Fin d, if c α = 0 then (2 * Real.pi : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ α₀) (by simp [hα₀])
    rw [hprod0, mul_zero]

private lemma integrableOn_phaseCube_exp {d : ℕ} (c : Fin d → ℤ) :
    IntegrableOn
      (fun μ : Fin d → ℝ ↦ Complex.exp (Complex.I * ∑ α : Fin d, (c α : ℂ) * (μ α : ℂ)))
      (phaseCube d) volume := by
  have hsub : phaseCube d ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self
  have hcomp : IsCompact (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous
      (fun μ : Fin d → ℝ ↦ Complex.exp (Complex.I * ∑ α : Fin d, (c α : ℂ) * (μ α : ℂ))) := by
    fun_prop
  exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set hsub

end PhaseIntegrals

/-! ### 3. Theorem 26 & Appendix F: Exact Average Frame Potential (Eq. (F6)) -/

section Theorem26AndAppendixF

private lemma sub_single_eq_zero_iff {d : ℕ} (α ν α' ν' : Fin d) :
    (∀ γ : Fin d,
      ((Pi.single α (1 : ℤ) : Fin d → ℤ) + (Pi.single ν (1 : ℤ) : Fin d → ℤ) -
        (Pi.single α' (1 : ℤ) : Fin d → ℤ) - (Pi.single ν' (1 : ℤ) : Fin d → ℤ)) γ = 0) ↔
      (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') := by
  have hsingle : ∀ x y : Fin d,
      (∀ γ : Fin d, (Pi.single x (1 : ℤ) : Fin d → ℤ) γ = (Pi.single y (1 : ℤ) : Fin d → ℤ) γ) →
      x = y := by
    intro x y h; have hx := h x; by_contra hne; simp [hne] at hx
  constructor
  · intro h
    have hα := h α; simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same] at hα
    by_cases hαα' : α = α'
    · subst hαα'; left; refine ⟨rfl, hsingle ν ν' fun γ ↦ ?_⟩
      have hγ := h γ; simp only [Pi.sub_apply, Pi.add_apply] at hγ; omega
    · by_cases hαν' : α = ν'
      · subst hαν'; right; refine ⟨rfl, hsingle ν α' fun γ ↦ ?_⟩
        have hγ := h γ; simp only [Pi.sub_apply, Pi.add_apply] at hγ; omega
      · exfalso; rw [Pi.single_eq_of_ne hαα', Pi.single_eq_of_ne hαν'] at hα
        by_cases hαν : α = ν
        · subst hαν; rw [Pi.single_eq_same] at hα; omega
        · rw [Pi.single_eq_of_ne hαν] at hα; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) γ <;> simp only [Pi.sub_apply, Pi.add_apply] <;> omega

private lemma decohereState_conjTranspose_matColState {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (β α : Fin d) :
    decohereState (stdBasisVec d) (matColState Vᴴ β) α = ‖V β α‖ ^ 2 := by
  rw [decohereState_apply, PiLp.inner_apply, Finset.sum_eq_single α]
  · simp [stdBasisVec_apply, matColState_apply, Matrix.conjTranspose_apply]
  · intro γ _ hγα; simp [stdBasisVec_apply, hγα]
  · intro hmem; exact absurd (Finset.mem_univ α) hmem

private lemma inner_randomPhaseUnitary_pow {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (μ : Fin d → ℝ) (n n' : ℕ) (β β' : Fin d) :
    ⟪matColState (randomPhaseUnitary V μ ^ n) β,
      matColState (randomPhaseUnitary V μ ^ n') β'⟫_ℂ =
      ∑ α : Fin d, V β α *
        Complex.exp (Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ α : ℂ))) *
        star (V β' α) := by
  have hVV : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hV
  let D : ℤ → Matrix (Fin d) (Fin d) ℂ := fun m ↦
    Matrix.diagonal fun α ↦ Complex.exp (Complex.I * ((m : ℂ) * (μ α : ℂ)))
  have hD_prod : (D (n : ℤ))ᴴ * D (n' : ℤ) = D ((n' : ℤ) - (n : ℤ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext α β; simp only [D, Matrix.diagonal_apply]
    split_ifs with h
    · simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Int.cast_natCast, map_natCast, Complex.conj_ofReal]
      push_cast; ring
    · rfl
  have hprod : (randomPhaseUnitary V μ ^ n)ᴴ * randomPhaseUnitary V μ ^ n' =
      V * D ((n' : ℤ) - (n : ℤ)) * Vᴴ := by
    rw [randomPhaseUnitary_pow hV μ n, randomPhaseUnitary_pow hV μ n', Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (V * ((D (n : ℤ))ᴴ * Vᴴ)) * (V * D (n' : ℤ) * Vᴴ)
        = V * (((D (n : ℤ))ᴴ * (Vᴴ * V)) * D (n' : ℤ)) * Vᴴ := by
            simp only [D, Int.cast_natCast, Matrix.mul_assoc]
      _ = V * D ((n' : ℤ) - (n : ℤ)) * Vᴴ := by rw [hVV, Matrix.mul_one, hD_prod]
  rw [inner_matColState, hprod, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.mul_apply]
  simp only [D, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma simplexMonomialExpectation_two_distinct {d : ℕ} (hd : 2 ≤ d)
    {α₁ α₂ : Fin d} (hne : α₁ ≠ α₂) :
    simplexMonomialExpectation d (Pi.single α₁ 1 + Pi.single α₂ 1) =
      1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
  rw [simplexMonomialExpectation_def]
  have hsum : (∑ α : Fin d, (Pi.single α₁ 1 + Pi.single α₂ 1 : Fin d → ℕ) α) = 2 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
  have hprod : (∏ α : Fin d,
      (Nat.factorial ((Pi.single α₁ 1 + Pi.single α₂ 1 : Fin d → ℕ) α) : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun α _ ↦ ?_
    by_cases h1 : α = α₁ <;> by_cases h2 : α = α₂ <;> simp_all
  have hsub2 : d - 1 + 1 = d := by omega
  have hfac : Nat.factorial (d + 1) = (d + 1) * (d * Nat.factorial (d - 1)) := by
    rw [Nat.factorial_succ]; congr 1; conv_lhs => rw [← hsub2]; rw [Nat.factorial_succ, hsub2]
  rw [hprod, mul_one, hsum, show d - 1 + 2 = d + 1 by omega, hfac]; push_cast
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hfac_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1))
  field_simp [hd_ne, hd1_ne, hfac_ne]

private lemma prod_pow_single {d : ℕ} (x : Fin d → ℝ) (α₀ : Fin d) (m : ℕ) :
    (∏ α : Fin d, x α ^ (Pi.single α₀ m : Fin d → ℕ) α) = x α₀ ^ m := by
  rw [Finset.prod_eq_single α₀]
  · rw [Pi.single_eq_same]
  · intro α _ hα; simp [Pi.single_eq_of_ne hα]
  · intro hmem; exact absurd (Finset.mem_univ α₀) hmem

private lemma prod_pow_single_add_single {d : ℕ} (x : Fin d → ℝ) {α₁ α₂ : Fin d}
    (hne : α₁ ≠ α₂) :
    (∏ α : Fin d, x α ^ (Pi.single α₁ 1 + Pi.single α₂ 1 : Fin d → ℕ) α) = x α₁ * x α₂ := by
  let s1 := (Finset.univ : Finset (Fin d)).erase α₁
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α₁),
    ← Finset.mul_prod_erase s1 _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ α₂⟩)]
  have hrest : (∏ α ∈ s1.erase α₂, x α ^ (Pi.single α₁ 1 + Pi.single α₂ 1 : Fin d → ℕ) α) = 1 :=
    Finset.prod_eq_one fun α hα ↦ by
      have h2 : α ≠ α₂ := (Finset.mem_erase.mp hα).1
      have h1 : α ≠ α₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  rw [hrest, mul_one]; simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]

private lemma sum_trivial_T_eq {d : ℕ} (hd : 1 ≤ d) {V : Matrix (Fin d) (Fin d) ℂ}
    (hSimp : IsSimplexDesign d 2 Finset.univ
      (fun β ↦ decohereState (stdBasisVec d) (matColState Vᴴ β))) :
    let T : Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → ℂ :=
      fun β β' α ν α' ν' ↦
        (V β α * star (V β' α)) * (V β ν * star (V β' ν)) *
          (star (V β α') * V β' α') * (star (V β ν') * V β' ν')
    (∑ β : Fin d, ∑ β' : Fin d, ∑ α : Fin d, ∑ ν : Fin d, ∑ α' : Fin d, ∑ ν' : Fin d,
      (if (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') then (1 : ℂ) else 0) *
        T β β' α ν α' ν') = 2 * (d : ℂ) / ((d : ℂ) + 1) := by
  intro T
  let p : Fin d → Fin d → ℝ := fun β ↦ decohereState (stdBasisVec d) (matColState Vᴴ β)
  have hp_norm : ∀ β α : Fin d, ((p β α : ℝ) : ℂ) = V β α * star (V β α) := fun β α ↦ by
    change ((decohereState (stdBasisVec d) (matColState Vᴴ β) α : ℝ) : ℂ) = _
    rw [decohereState_conjTranspose_matColState, ← mul_star_self_c]
  have hmon := (isSimplexDesign_iff_monomials d 2 Finset.univ p).mp hSimp
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hd1_neC : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have hsum_sq : ∀ α : Fin d, (∑ β : Fin d, ((p β α : ℝ) : ℂ) ^ 2) =
      ((2 / ((d : ℝ) + 1) : ℝ) : ℂ) := fun α ↦ by
    have h2 := hmon.2.2 (Pi.single α 2) (by simp)
    rw [simplexMonomialExpectation_single_two α] at h2
    simp only [Finset.card_univ, Fintype.card_fin, prod_pow_single] at h2
    have hreal : (∑ β : Fin d, p β α ^ 2) = 2 / ((d : ℝ) + 1) := by
      have hmul := congrArg ((d : ℝ) * ·) h2; field_simp [hd_ne, hd1_ne] at hmul ⊢; linarith
    exact_mod_cast hreal
  have hsum_cross : ∀ α ν : Fin d, α ≠ ν →
      (∑ β : Fin d, ((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ)) =
        ((1 / ((d : ℝ) + 1) : ℝ) : ℂ) := fun α ν hαν ↦ by
    have h2 := hmon.2.2 (Pi.single α 1 + Pi.single ν 1) (by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte]; omega)
    have hd2 : 2 ≤ d := by
      have hlt : 1 < d := by
        simpa using Finset.one_lt_card.mpr ⟨α, Finset.mem_univ α, ν, Finset.mem_univ ν, hαν⟩
      omega
    rw [simplexMonomialExpectation_two_distinct hd2 hαν] at h2
    simp only [Finset.card_univ, Fintype.card_fin, prod_pow_single_add_single _ hαν] at h2
    have hreal : (∑ β : Fin d, p β α * p β ν) = 1 / ((d : ℝ) + 1) := by
      have hmul := congrArg ((d : ℝ) * ·) h2; field_simp [hd_ne, hd1_ne] at hmul ⊢; linarith
    exact_mod_cast hreal
  have hinner_pair : ∀ β β' α ν : Fin d,
      (∑ α' : Fin d, ∑ ν' : Fin d,
        (if (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') then (1 : ℂ) else 0) * T β β' α ν α' ν') =
      if α = ν then T β β' α ν α α else T β β' α ν α ν + T β β' α ν ν α := fun β β' α ν ↦ by
    by_cases hαν : α = ν
    · subst hαν; simp only [↓reduceIte]
      rw [Finset.sum_eq_single α]
      · rw [Finset.sum_eq_single α]
        · simp
        · intro ν' _ hν'α; simp [hν'α.symm]
        · intro h; exact absurd (Finset.mem_univ α) h
      · intro α' _ hα'α; exact Finset.sum_eq_zero fun ν' _ ↦ by simp [hα'α.symm]
      · intro h; exact absurd (Finset.mem_univ α) h
    · simp only [hαν, ↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α),
        ← Finset.add_sum_erase (Finset.univ.erase α) _
          (Finset.mem_erase.mpr ⟨Ne.symm hαν, Finset.mem_univ ν⟩)]
      have hα_sum : (∑ ν' : Fin d,
          (if (α = α ∧ ν = ν') ∨ (α = ν' ∧ ν = α) then (1 : ℂ) else 0) * T β β' α ν α ν') =
          T β β' α ν α ν := by
        rw [Finset.sum_eq_single ν]
        · simp
        · intro ν' _ hν'ν; simp [hν'ν.symm, Ne.symm hαν]
        · intro h; exact absurd (Finset.mem_univ ν) h
      have hν_sum : (∑ ν' : Fin d,
          (if (α = ν ∧ ν = ν') ∨ (α = ν' ∧ ν = ν) then (1 : ℂ) else 0) * T β β' α ν ν ν') =
          T β β' α ν ν α := by
        rw [Finset.sum_eq_single α]
        · simp
        · intro ν' _ hν'α; simp [hαν, hν'α.symm]
        · intro h; exact absurd (Finset.mem_univ α) h
      have hrest_sum : (∑ α' ∈ (Finset.univ.erase α).erase ν, ∑ ν' : Fin d,
          (if (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') then (1 : ℂ) else 0) *
            T β β' α ν α' ν') = 0 := by
        refine Finset.sum_eq_zero fun α' hα' ↦ Finset.sum_eq_zero fun ν' _ ↦ ?_
        have hα'ν := (Finset.mem_erase.mp hα').1
        have hα'α := (Finset.mem_erase.mp (Finset.mem_erase.mp hα').2).1
        simp [hα'α.symm, hα'ν.symm]
      rw [hα_sum, hν_sum, hrest_sum, add_zero]
  simp_rw [hinner_pair]
  have hreord : (∑ β : Fin d, ∑ β' : Fin d, ∑ α : Fin d, ∑ ν : Fin d,
        if α = ν then T β β' α ν α α else T β β' α ν α ν + T β β' α ν ν α) =
      ∑ α : Fin d, ∑ ν : Fin d, ∑ β : Fin d, ∑ β' : Fin d,
        if α = ν then T β β' α ν α α else T β β' α ν α ν + T β β' α ν ν α := by
    let e : (((Fin d × Fin d) × Fin d) × Fin d) ≃ (((Fin d × Fin d) × Fin d) × Fin d) :=
      { toFun := fun x ↦ (((x.1.2, x.2), x.1.1.1), x.1.1.2)
        invFun := fun y ↦ (((y.1.2, y.2), y.1.1.1), y.1.1.2)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    iterate 6 rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hreord]
  have hβ_sum : ∀ α ν : Fin d,
      (∑ β : Fin d, ∑ β' : Fin d,
        if α = ν then T β β' α ν α α else T β β' α ν α ν + T β β' α ν ν α) =
      if α = ν then ((4 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)
      else ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ) := fun α ν ↦ by
    by_cases hαν : α = ν
    · subst hαν; simp only [↓reduceIte]
      have hT : ∀ β β' : Fin d, T β β' α α α α =
          ((p β α : ℝ) : ℂ) ^ 2 * ((p β' α : ℝ) : ℂ) ^ 2 := fun β β' ↦ by
        rw [hp_norm β α, hp_norm β' α]; dsimp only [T]; ring
      simp_rw [hT, ← Finset.mul_sum, ← Finset.sum_mul, hsum_sq α]
      push_cast; field_simp [hd1_neC]; norm_num
    · simp only [hαν, ↓reduceIte]
      have hT : ∀ β β' : Fin d, T β β' α ν α ν + T β β' α ν ν α =
          2 * (((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ)) *
            (((p β' α : ℝ) : ℂ) * ((p β' ν : ℝ) : ℂ)) := fun β β' ↦ by
        rw [show T β β' α ν α ν = (((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ)) *
            (((p β' α : ℝ) : ℂ) * ((p β' ν : ℝ) : ℂ)) by
              rw [hp_norm β α, hp_norm β ν, hp_norm β' α, hp_norm β' ν]; dsimp only [T]; ring,
          show T β β' α ν ν α = (((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ)) *
            (((p β' α : ℝ) : ℂ) * ((p β' ν : ℝ) : ℂ)) by
              rw [hp_norm β α, hp_norm β ν, hp_norm β' α, hp_norm β' ν]; dsimp only [T]; ring]; ring
      have hfact : ∀ β : Fin d, (∑ β' : Fin d, 2 * (((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ)) *
            (((p β' α : ℝ) : ℂ) * ((p β' ν : ℝ) : ℂ))) =
          (2 * (((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ))) *
            (∑ β' : Fin d, ((p β' α : ℝ) : ℂ) * ((p β' ν : ℝ) : ℂ)) :=
        fun β ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hT, hfact, ← Finset.sum_mul, hsum_cross α ν hαν, ← Finset.mul_sum,
        hsum_cross α ν hαν]
      push_cast; field_simp [hd1_neC]
  simp_rw [hβ_sum]
  have hα_inner : ∀ α : Fin d, (∑ ν : Fin d,
      if α = ν then ((4 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)
      else ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)) = ((2 / ((d : ℝ) + 1) : ℝ) : ℂ) := fun α ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]; simp only [↓reduceIte]
    have hcongr : ∀ ν ∈ Finset.univ.erase α,
        (if α = ν then ((4 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)
        else ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)) =
        ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ) := fun ν hν ↦
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hν))
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
    push_cast; field_simp [hd1_neC]; ring
  simp_rw [hα_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

private lemma choose_add_one_two_real (d : ℕ) :
    (Nat.choose (d + 1) 2 : ℝ) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  have hdvd : 2 ∣ (d + 1) * d := by
    rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨(d + 1) * m, by rw [hm]; ring⟩
    · exact ⟨(m + 1) * d, by rw [hm]; ring⟩
  have hmul : 2 * Nat.choose (d + 1) 2 = (d + 1) * d := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' hdvd
  have hr : (2 : ℝ) * (Nat.choose (d + 1) 2 : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast (by linarith : 2 * Nat.choose (d + 1) 2 = d * (d + 1))
  linarith

/-- **Theorem 26 / Appendix F (Eq. (F6))**: for $d \ge 1$, any unitary eigenbasis
$V \in \mathcal{U}(d)$ whose decoherence in the computational basis forms a simplex $2$-design in
$\Delta_d$, and any $k \in \mathbb{N}$, the normalized $[0, 2\pi)^d$ phase average of the order-$2$
frame potential of `cyclicMeasurementVectors d k (randomPhaseUnitary V μ)` equals
$\frac{1}{\binom{d+1}{2}} + \frac{d-1}{d(d+1)(k+1)}$. -/
theorem avgRandomPhaseFramePotential_two {d k : ℕ} (hd : 1 ≤ d)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSimp : IsSimplexDesign d 2 Finset.univ
      (fun β ↦ decohereState (stdBasisVec d) (matColState Vᴴ β))) :
    phaseAvg (fun μ ↦ framePotential 2 Finset.univ
        (cyclicMeasurementVectors d k (randomPhaseUnitary V μ))) =
      1 / (Nat.choose (d + 1) 2 : ℝ) +
        ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) + 1) * ((k : ℝ) + 1)) := by
  let f : (Fin d → ℝ) → ℝ := fun μ ↦
    framePotential 2 Finset.univ (cyclicMeasurementVectors d k (randomPhaseUnitary V μ))
  let T : Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → ℂ :=
    fun β β' α ν α' ν' ↦
      (V β α * star (V β' α)) * (V β ν * star (V β' ν)) *
        (star (V β α') * V β' α') * (star (V β ν') * V β' ν')
  let c : Fin (k + 1) → Fin (k + 1) → Fin d → Fin d → Fin d → Fin d → Fin d → ℤ :=
    fun n n' α ν α' ν' γ ↦
      ((n' : ℤ) - (n : ℤ)) *
        ((Pi.single α (1 : ℤ) : Fin d → ℤ) γ + (Pi.single ν (1 : ℤ) : Fin d → ℤ) γ -
          (Pi.single α' (1 : ℤ) : Fin d → ℤ) γ - (Pi.single ν' (1 : ℤ) : Fin d → ℤ) γ)
  let PIdx := Fin (k + 1) × Fin (k + 1) × Fin d × Fin d × Fin d × Fin d × Fin d × Fin d
  let term : PIdx → (Fin d → ℝ) → ℂ := fun ⟨n, n', β, β', α, ν, α', ν'⟩ μ ↦
    T β β' α ν α' ν' *
      Complex.exp (Complex.I * ∑ γ : Fin d, (c n n' α ν α' ν' γ : ℂ) * (μ γ : ℂ))
  have hpoint : ∀ μ : Fin d → ℝ, (f μ : ℂ) =
      (((k + 1 : ℂ) * (d : ℂ)) ^ 2)⁻¹ * ∑ p : PIdx, term p μ := fun μ ↦ by
    dsimp only [f]
    rw [framePotential_def, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_sum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Complex.ofReal_sum]
    have h4 : ∀ n n' : Fin (k + 1), ∀ β β' : Fin d,
        ((‖⟪cyclicMeasurementVectors d k (randomPhaseUnitary V μ) (n, β),
          cyclicMeasurementVectors d k (randomPhaseUnitary V μ) (n', β')⟫_ℂ‖ ^
            (2 * 2) : ℝ) : ℂ) =
        ∑ α : Fin d, ∑ ν : Fin d, ∑ α' : Fin d, ∑ ν' : Fin d,
          term ⟨n, n', β, β', α, ν, α', ν'⟩ μ := fun n n' β β' ↦ by
      rw [show ∀ r : ℝ, ((r ^ (2 * 2) : ℝ) : ℂ) = ((r ^ 2 : ℝ) : ℂ) ^ 2 from
        fun r ↦ by push_cast; ring, ← mul_star_self_c, cyclicMeasurementVectors_apply,
        cyclicMeasurementVectors_apply, inner_randomPhaseUnitary_pow hV μ (n : ℕ) (n' : ℕ) β β',
        star_sum]
      let g : Fin d → ℂ := fun α ↦ V β α *
        Complex.exp (Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ α : ℂ))) * star (V β' α)
      have h1 : (∑ α : Fin d, g α) * (∑ α' : Fin d, star (g α')) =
          ∑ α : Fin d, ∑ α' : Fin d, g α * star (g α') := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ Finset.mul_sum _ _ _
      rw [sq, h1, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν' _ ↦ ?_
      have hconj : ∀ γ : Fin d,
          (starRingEnd ℂ) (Complex.exp (Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) *
            (μ γ : ℂ)))) =
          Complex.exp (-(Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ γ : ℂ)))) := fun γ ↦ by
        rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
      have hs : ∀ δ : Fin d,
          (∑ γ : Fin d, ((Pi.single δ (1 : ℤ) : Fin d → ℤ) γ : ℂ) * (μ γ : ℂ)) = (μ δ : ℂ) := by
        intro δ; rw [Finset.sum_eq_single δ] <;> simp_all [eq_comm]
      have hlin : (∑ γ : Fin d, (c n n' α ν α' ν' γ : ℂ) * (μ γ : ℂ)) =
          (((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ α + μ ν - μ α' - μ ν') := by
        calc (∑ γ : Fin d, (c n n' α ν α' ν' γ : ℂ) * (μ γ : ℂ))
            = (((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) *
              (∑ γ : Fin d, (((Pi.single α (1 : ℤ) : Fin d → ℤ) γ : ℂ) * (μ γ : ℂ) +
                ((Pi.single ν (1 : ℤ) : Fin d → ℤ) γ : ℂ) * (μ γ : ℂ) -
                ((Pi.single α' (1 : ℤ) : Fin d → ℤ) γ : ℂ) * (μ γ : ℂ) -
                ((Pi.single ν' (1 : ℤ) : Fin d → ℤ) γ : ℂ) * (μ γ : ℂ))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
              dsimp [c]; push_cast; ring
          _ = (((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ α + μ ν - μ α' - μ ν') := by
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                hs α, hs ν, hs α', hs ν']
      have hsum_c : (Complex.I * ∑ γ : Fin d, (c n n' α ν α' ν' γ : ℂ) * (μ γ : ℂ)) =
          Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ α : ℂ)) +
          Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ ν : ℂ)) -
          Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ α' : ℂ)) -
          Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ ν' : ℂ)) := by rw [hlin]; ring
      dsimp only [term, T, g]
      simp only [star_mul', Complex.star_def, hconj α', hconj ν', RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      have hexp :
          Complex.exp (Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ α : ℂ))) *
          Complex.exp (-(Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ α' : ℂ)))) *
          (Complex.exp (Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ ν : ℂ))) *
          Complex.exp (-(Complex.I * ((((n' : ℤ) - (n : ℤ) : ℤ) : ℂ) * (μ ν' : ℂ))))) =
          Complex.exp (Complex.I * ∑ γ : Fin d, (c n n' α ν α' ν' γ : ℂ) * (μ γ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hsum_c]; congr 1; ring
      rw [← hexp]; simp only [← Complex.star_def]; ring
    simp_rw [h4]
    have hprod_sum : (∑ x : Fin (k + 1), ∑ x_1 : Fin d, ∑ x_2 : Fin (k + 1), ∑ x_3 : Fin d,
          ∑ α : Fin d, ∑ ν : Fin d, ∑ α' : Fin d, ∑ ν' : Fin d,
            term ⟨x, x_2, x_1, x_3, α, ν, α', ν'⟩ μ) = ∑ p : PIdx, term p μ := by
      let e : (((((((Fin (k + 1) × Fin d) × Fin (k + 1)) × Fin d) × Fin d) × Fin d) ×
          Fin d) × Fin d) ≃ PIdx :=
        { toFun := fun x ↦ (x.1.1.1.1.1.1.1, x.1.1.1.1.1.2, x.1.1.1.1.1.1.2, x.1.1.1.1.2,
            x.1.1.1.2, x.1.1.2, x.1.2, x.2)
          invFun := fun y ↦ (((((((y.1, y.2.2.1), y.2.1), y.2.2.2.1), y.2.2.2.2.1),
            y.2.2.2.2.2.1), y.2.2.2.2.2.2.1), y.2.2.2.2.2.2.2)
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      iterate 7 rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [hprod_sum, one_div]; congr 1; congr 1; congr 1; push_cast; rfl
  have hterm_int : ∀ p, IntegrableOn (term p) (phaseCube d) volume := by
    rintro ⟨n, n', β, β', α, ν, α', ν'⟩
    exact (integrableOn_phaseCube_exp (c n n' α ν α' ν')).const_mul (T β β' α ν α' ν')
  have havg_C : ((phaseAvg f : ℝ) : ℂ) =
      (((k + 1 : ℂ) * (d : ℂ)) ^ 2)⁻¹ *
        ∑ p : PIdx, ((2 * Real.pi) ^ d : ℂ)⁻¹ * ∫ μ in phaseCube d, term p μ := by
    have hf_eq : (fun μ ↦ (f μ : ℂ)) = fun μ ↦ (((k + 1 : ℂ) * (d : ℂ)) ^ 2)⁻¹ *
        ∑ p : PIdx, term p μ := funext hpoint
    have hint_sum : IntegrableOn
        (fun μ ↦ (((k + 1 : ℂ) * (d : ℂ)) ^ 2)⁻¹ * ∑ p : PIdx, term p μ)
        (phaseCube d) volume :=
      (integrable_finsetSum Finset.univ (fun p _ ↦ hterm_int p)).const_mul _
    rw [← hf_eq] at hint_sum
    have hf_real : ((∫ μ in phaseCube d, f μ : ℝ) : ℂ) = ∫ μ in phaseCube d, (f μ : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm (Complex.reCLM.integrable_comp hint_sum)).symm
    rw [phaseAvg_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_ofNat, hf_real, hf_eq, integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ (fun p _ ↦ hterm_int p)]
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hterm_avg : ∀ p : PIdx, ((2 * Real.pi) ^ d : ℂ)⁻¹ * ∫ μ in phaseCube d, term p μ =
      let ⟨n, n', β, β', α, ν, α', ν'⟩ := p
      if n = n' then T β β' α ν α' ν'
      else if (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') then T β β' α ν α' ν' else 0 := by
    rintro ⟨n, n', β, β', α, ν, α', ν'⟩
    change ((2 * Real.pi) ^ d : ℂ)⁻¹ * ∫ μ in phaseCube d, T β β' α ν α' ν' *
        Complex.exp (Complex.I * ∑ γ : Fin d, (c n n' α ν α' ν' γ : ℂ) * (μ γ : ℂ)) = _
    rw [integral_const_mul, mul_left_comm, phaseAvg_exp_int_sum (c n n' α ν α' ν')]
    by_cases hnn' : n = n'
    · subst hnn'; have hc0 : ∀ γ : Fin d, c n n α ν α' ν' γ = 0 := fun γ ↦ by simp [c]
      simp [hc0]
    · have hnz : (n' : ℤ) - (n : ℤ) ≠ 0 := fun h0 ↦ hnn' (Fin.ext (by omega))
      have hc_iff : (∀ γ : Fin d, c n n' α ν α' ν' γ = 0) ↔
          (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') := by
        have hsub := sub_single_eq_zero_iff α ν α' ν'
        simp only [Pi.sub_apply, Pi.add_apply] at hsub; rw [← hsub]
        refine forall_congr' fun γ ↦ ?_; dsimp only [c]
        exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hnz, fun h ↦ by rw [h, mul_zero]⟩
      by_cases htriv : (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α')
      · simp [hnn', htriv, hc_iff.mpr htriv]
      · have hnc : ¬ ∀ γ : Fin d, c n n' α ν α' ν' γ = 0 := fun h ↦ htriv (hc_iff.mp h)
        simp [hnn', htriv, hnc]
  have hdiag_sum : (∑ β : Fin d, ∑ β' : Fin d, ∑ α : Fin d, ∑ ν : Fin d,
      ∑ α' : Fin d, ∑ ν' : Fin d, T β β' α ν α' ν') = (d : ℂ) := by
    have hproj : ∀ β β' : Fin d, (∑ α : Fin d, V β α * star (V β' α)) =
        if β = β' then 1 else 0 := fun β β' ↦ by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M β β')
        (Matrix.mem_unitaryGroup_iff.mp hV)
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] using h
    have hproj' : ∀ β β' : Fin d, (∑ α' : Fin d, star (V β α') * V β' α') =
        if β = β' then 1 else 0 := fun β β' ↦ by
      rw [Finset.sum_congr rfl fun α' _ ↦ mul_comm _ _, hproj β' β]; simp [eq_comm]
    have hinner : ∀ β β' : Fin d,
        (∑ α : Fin d, ∑ ν : Fin d, ∑ α' : Fin d, ∑ ν' : Fin d, T β β' α ν α' ν') =
          if β = β' then 1 else 0 := fun β β' ↦ by
      have h2 : (∑ α' : Fin d, star (V β α') * V β' α') *
            (∑ ν' : Fin d, star (V β ν') * V β' ν') =
          ∑ α' : Fin d, ∑ ν' : Fin d, (star (V β α') * V β' α') *
            (star (V β ν') * V β' ν') := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have h12 : (∑ α : Fin d, V β α * star (V β' α)) * (∑ ν : Fin d, V β ν * star (V β' ν)) =
          ∑ α : Fin d, ∑ ν : Fin d, (V β α * star (V β' α)) * (V β ν * star (V β' ν)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have hfact : (∑ α : Fin d, ∑ ν : Fin d, ∑ α' : Fin d, ∑ ν' : Fin d, T β β' α ν α' ν') =
          (∑ α : Fin d, V β α * star (V β' α)) * (∑ ν : Fin d, V β ν * star (V β' ν)) *
          ((∑ α' : Fin d, star (V β α') * V β' α') *
            (∑ ν' : Fin d, star (V β ν') * V β' ν')) := by
        rw [h12, h2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ν _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α' _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν' _ ↦ by dsimp [T]; ring
      rw [hfact, hproj β β', hproj' β β']; split_ifs <;> norm_num
    simp_rw [hinner]; simp
  have htriv_sum := sum_trivial_T_eq hd hSimp; dsimp only at htriv_sum
  have hsplit_sum :
      (∑ p : PIdx, let ⟨n, n', β, β', α, ν, α', ν'⟩ := p
        if n = n' then T β β' α ν α' ν'
        else if (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') then T β β' α ν α' ν' else 0) =
      ((k : ℂ) + 1) * (d : ℂ) + ((k : ℂ) * ((k : ℂ) + 1)) * (2 * (d : ℂ) / ((d : ℂ) + 1)) := by
    have hprod8 :
        (∑ p : PIdx, let ⟨n, n', β, β', α, ν, α', ν'⟩ := p
          if n = n' then T β β' α ν α' ν'
          else if (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') then T β β' α ν α' ν' else 0) =
        ∑ n : Fin (k + 1), ∑ n' : Fin (k + 1), ∑ β : Fin d, ∑ β' : Fin d,
          ∑ α : Fin d, ∑ ν : Fin d, ∑ α' : Fin d, ∑ ν' : Fin d,
            if n = n' then T β β' α ν α' ν'
            else if (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') then T β β' α ν α' ν' else 0 := by
      iterate 6 (rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ ↦ ?_)
      rw [Fintype.sum_prod_type]
    rw [hprod8]
    have hpair_sum : ∀ n n' : Fin (k + 1),
        (∑ β : Fin d, ∑ β' : Fin d, ∑ α : Fin d, ∑ ν : Fin d, ∑ α' : Fin d, ∑ ν' : Fin d,
          if n = n' then T β β' α ν α' ν'
          else if (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') then T β β' α ν α' ν' else 0) =
        if n = n' then (d : ℂ) else 2 * (d : ℂ) / ((d : ℂ) + 1) := fun n n' ↦ by
      by_cases hnn' : n = n'
      · simp [hnn', hdiag_sum]
      · simp only [hnn', ↓reduceIte]; rw [← htriv_sum]
        iterate 6 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
        split_ifs with h <;> [simp only [one_mul]; simp only [zero_mul]]; dsimp only [T]
    simp_rw [hpair_sum]
    have hrow : ∀ n : Fin (k + 1), (∑ n' : Fin (k + 1),
        if n = n' then (d : ℂ) else 2 * (d : ℂ) / ((d : ℂ) + 1)) =
        (d : ℂ) + (k : ℂ) * (2 * (d : ℂ) / ((d : ℂ) + 1)) := fun n ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]; simp only [↓reduceIte]
      have hcongr : ∀ n' ∈ Finset.univ.erase n,
          (if n = n' then (d : ℂ) else 2 * (d : ℂ) / ((d : ℂ) + 1)) =
          2 * (d : ℂ) / ((d : ℂ) + 1) := fun n' hn' ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hn'))
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, nsmul_eq_mul]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hd_neC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_neC : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have hk1_neC : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  refine Complex.ofReal_injective ?_
  change ((phaseAvg f : ℝ) : ℂ) = _
  rw [havg_C]; simp_rw [hterm_avg]; rw [hsplit_sum]; push_cast
  rw [show (Nat.choose (d + 1) 2 : ℂ) = (d : ℂ) * ((d : ℂ) + 1) / 2 by
    have hr := choose_add_one_two_real d
    exact_mod_cast (show (Nat.choose (d + 1) 2 : ℝ) * 2 = (d : ℝ) * ((d : ℝ) + 1) by linarith) |>
      fun h ↦ eq_div_of_mul_eq (by norm_num) (by exact_mod_cast h)]
  field_simp [hd_neC, hd1_neC, hk1_neC]; ring

/-- **Theorem 26 (Welch-bound form)**:
$\langle F_2 \rangle = (1 + \langle\varepsilon\rangle)\,W(d, 2)$ with
$\langle\varepsilon\rangle = \frac{d - 1}{2(k + 1)}$ (`randomPhaseDesignEps d k`). -/
theorem avgRandomPhaseFramePotential_two_eq_welch {d k : ℕ} (hd : 1 ≤ d)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSimp : IsSimplexDesign d 2 Finset.univ
      (fun β ↦ decohereState (stdBasisVec d) (matColState Vᴴ β))) :
    phaseAvg (fun μ ↦ framePotential 2 Finset.univ
        (cyclicMeasurementVectors d k (randomPhaseUnitary V μ))) =
      (1 + randomPhaseDesignEps d k) * welchBound d 2 := by
  rw [avgRandomPhaseFramePotential_two hd hV hSimp, randomPhaseDesignEps_def, welchBound_def,
    show d + 2 - 1 = d + 1 by omega, choose_add_one_two_real]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd_ne, hd1_ne, hk1_ne]

end Theorem26AndAppendixF

/-! ### 4. Source Erratum Counterexample for Printed Eq. (24) -/

section ErratumCounterexample

/-- Explicit $2 \times 2$ real unitary matrix whose columns decohere in the computational basis to
the $2$-point simplex $2$-design $\bigl(\frac{3 \pm \sqrt{3}}{6}, \frac{3 \mp \sqrt{3}}{6}\bigr)$
in $\Delta_2$. -/
noncomputable def qubitSimplexTwoDesignBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  let p : ℝ := (3 + Real.sqrt 3) / 6
  let q : ℝ := (3 - Real.sqrt 3) / 6
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (Real.sqrt p : ℂ) else -(Real.sqrt q : ℂ))
    else (if j = 0 then (Real.sqrt q : ℂ) else (Real.sqrt p : ℂ))

/-- Definitional unfolding of `qubitSimplexTwoDesignBasis`. -/
lemma qubitSimplexTwoDesignBasis_def :
    qubitSimplexTwoDesignBasis =
      let p : ℝ := (3 + Real.sqrt 3) / 6
      let q : ℝ := (3 - Real.sqrt 3) / 6
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (Real.sqrt p : ℂ) else -(Real.sqrt q : ℂ))
        else (if j = 0 then (Real.sqrt q : ℂ) else (Real.sqrt p : ℂ)) := by rfl

private lemma qubitSimplexTwoDesign_probs_nonneg :
    0 ≤ (3 + Real.sqrt 3) / 6 ∧ 0 ≤ (3 - Real.sqrt 3) / 6 := by
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsq : Real.sqrt 3 ≤ 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
  constructor <;> linarith

/-- `qubitSimplexTwoDesignBasis` belongs to the $2 \times 2$ unitary group $\mathcal{U}(2)$. -/
theorem qubitSimplexTwoDesignBasis_mem_unitaryGroup :
    qubitSimplexTwoDesignBasis ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  obtain ⟨hp, hq⟩ := qubitSimplexTwoDesign_probs_nonneg
  have hsum : ((Real.sqrt ((3 + Real.sqrt 3) / 6) : ℂ) ^ 2) +
      ((Real.sqrt ((3 - Real.sqrt 3) / 6) : ℂ) ^ 2) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
    push_cast; ring
  rw [Matrix.mem_unitaryGroup_iff']; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [qubitSimplexTwoDesignBasis_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte, Complex.star_def,
      Complex.conj_ofReal, map_neg] <;>
    [linear_combination hsum; ring; ring; linear_combination hsum]

/-- Decohering the columns of `qubitSimplexTwoDesignBasisᴴ` in the computational basis yields an
exact $2$-point simplex $2$-design in $\Delta_2$. -/
theorem qubitSimplexTwoDesignBasis_decohere_isSimplexDesign_two :
    IsSimplexDesign 2 2 Finset.univ
      (fun β ↦ decohereState (stdBasisVec 2) (matColState qubitSimplexTwoDesignBasisᴴ β)) := by
  obtain ⟨hp, hq⟩ := qubitSimplexTwoDesign_probs_nonneg
  let p : ℝ := (3 + Real.sqrt 3) / 6; let q : ℝ := (3 - Real.sqrt 3) / 6
  have hval : ∀ β α : Fin 2,
      decohereState (stdBasisVec 2) (matColState qubitSimplexTwoDesignBasisᴴ β) α =
        if α = β then p else q := fun β α ↦ by
    rw [decohereState_conjTranspose_matColState]
    fin_cases β <;> fin_cases α <;>
      simp only [qubitSimplexTwoDesignBasis_def, Matrix.of_apply, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte, Complex.norm_real, norm_neg,
        Real.norm_eq_abs, p, q] <;>
      [rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp];
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq];
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq];
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]]
  have hpq : p + q = 1 := by dsimp [p, q]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : p ^ 2 + q ^ 2 = 2 / 3 := by dsimp [p, q]; linear_combination (1 / 18 : ℝ) * hsq3
  have hpq_prod : 2 * p * q = 1 / 3 := by dsimp [p, q]; linear_combination -(1 / 18 : ℝ) * hsq3
  rw [isSimplexDesign_iff_monomials]
  refine ⟨Finset.univ_nonempty, fun β _ ↦ decohereState_isProbDist (stdBasisVec_orthonormal 2) ?_,
      fun κ hκ ↦ ?_⟩
  · have hcol := (unitary_col_orthonormal
      (Unitary.star_mem qubitSimplexTwoDesignBasis_mem_unitaryGroup)).1 β
    simpa [Matrix.star_eq_conjTranspose] using hcol
  · have hk_sum : κ 0 + κ 1 ≤ 2 := by simpa [Fin.sum_univ_two] using hκ
    have hcases : (κ 0 = 0 ∧ κ 1 = 0) ∨ (κ 0 = 1 ∧ κ 1 = 0) ∨ (κ 0 = 0 ∧ κ 1 = 1) ∨
        (κ 0 = 2 ∧ κ 1 = 0) ∨ (κ 0 = 0 ∧ κ 1 = 2) ∨ (κ 0 = 1 ∧ κ 1 = 1) := by omega
    have hsingle : ∀ (i : Fin 2) (m : ℕ) (hm : m = 1 ∨ m = 2) (hκeq : κ = Pi.single i m),
        (1 / (Finset.univ (α := Fin 2)).card : ℝ) * ∑ β : Fin 2, ∏ α : Fin 2,
          decohereState (stdBasisVec 2) (matColState qubitSimplexTwoDesignBasisᴴ β) α ^ κ α =
          simplexMonomialExpectation 2 κ := by
      intro i m hm hκeq; subst hκeq
      rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, prod_pow_single, prod_pow_single,
        hval, hval]
      rcases hm with rfl | rfl
      · rw [simplexMonomialExpectation_single_one]; fin_cases i <;> (norm_num; linarith [hpq])
      · rw [simplexMonomialExpectation_single_two]; fin_cases i <;> (norm_num; linarith [hsq2])
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hk0 : κ = 0 := funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩); subst hk0
      simp [simplexMonomialExpectation_def]
    · exact hsingle 0 1 (Or.inl rfl) (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    · exact hsingle 1 1 (Or.inl rfl) (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    · exact hsingle 0 2 (Or.inr rfl) (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    · exact hsingle 1 2 (Or.inr rfl) (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    · have hk11 : κ = Pi.single 0 1 + Pi.single 1 1 :=
        funext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩)
      subst hk11
      rw [simplexMonomialExpectation_two_distinct (by omega) (by decide), Finset.card_univ,
        Fintype.card_fin, Fin.sum_univ_two, prod_pow_single_add_single _ (by decide),
        prod_pow_single_add_single _ (by decide)]
      simp only [hval, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
      norm_num; linarith [hpq_prod]

/-- **Erratum counterexample for printed Eq. (24) (`Paper.tex:938` and `1721`)**: at $d = 2, k = 0$,
for the genuine simplex-$2$-design eigenbasis `qubitSimplexTwoDesignBasis` $\in \mathcal{U}(2)$, the
exact normalized $[0, 2\pi)^2$ phase-averaged frame potential is $\frac{1}{2}$, matching
`(1 + randomPhaseDesignEps 2 0) * welchBound 2 2` with $\langle\varepsilon\rangle = \frac{1}{2}$,
whereas the printed formula `printedRandomPhaseDesignEps 2 0` gives $\langle\varepsilon\rangle = 2$
and `(1 + printedRandomPhaseDesignEps 2 0) * welchBound 2 2 = 1 ≠ 1 / 2`. -/
theorem avgRandomPhaseFramePotential_two_ne_printed_eps_two_zero :
    let avg : ℝ := phaseAvg (fun μ ↦ framePotential 2 Finset.univ
      (cyclicMeasurementVectors 2 0 (randomPhaseUnitary qubitSimplexTwoDesignBasis μ)))
    avg = 1 / 2 ∧
      avg = (1 + randomPhaseDesignEps 2 0) * welchBound 2 2 ∧
      avg ≠ (1 + printedRandomPhaseDesignEps 2 0) * welchBound 2 2 ∧
      randomPhaseDesignEps 2 0 ≠ printedRandomPhaseDesignEps 2 0 := by
  have hF := avgRandomPhaseFramePotential_two (d := 2) (k := 0) (by omega)
    qubitSimplexTwoDesignBasis_mem_unitaryGroup
    qubitSimplexTwoDesignBasis_decohere_isSimplexDesign_two
  have hW := avgRandomPhaseFramePotential_two_eq_welch (d := 2) (k := 0) (by omega)
    qubitSimplexTwoDesignBasis_mem_unitaryGroup
    qubitSimplexTwoDesignBasis_decohere_isSimplexDesign_two
  have h12 : (1 : ℝ) / (Nat.choose (2 + 1) 2 : ℝ) +
      (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1)) =
      1 / 2 := by norm_num
  have hval : phaseAvg (fun μ ↦ framePotential 2 Finset.univ
      (cyclicMeasurementVectors 2 0 (randomPhaseUnitary qubitSimplexTwoDesignBasis μ))) =
      1 / 2 := hF.trans h12
  refine ⟨hval, hW, ?_, ?_⟩
  · rw [hval, printedRandomPhaseDesignEps_def, welchBound_def]; norm_num
  · rw [randomPhaseDesignEps_def, printedRandomPhaseDesignEps_def]; norm_num

end ErratumCounterexample

end Papers.arxiv_2404_18847
