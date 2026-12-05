module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v1), https://arxiv.org/abs/2411.09535v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09535.Defs
public import Papers.arxiv_2411_09535.ModelAndMarkov
public import Papers.arxiv_2411_09535.ReactiveAndMem1Appendix
public import Papers.arxiv_2411_09535.Z2SymmetryDynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2411_09535.ActionPlayerSymmetries

/-!
# Anti-Symmetric Memory-1 Adaptive Dynamics and Invariants (Eqs. (4.11)–(4.12), Lemma 4.8)

This module formalizes Section 4.2.2 (`main.tex:1465-1515`) of `arXiv:2411.09535v1` under standard
Lean axioms:

* **Eqs. (4.11)–(4.12)**: explicit rational formula
  `mem1AntisymmFormula` with denominator `mem1AntisymmDenom` and equivalence
  `antisymmAdaptiveField_one_eq_explicit`.
* **Lemma 4.8**: conserved quantities $G_1, G_2, G_3$,
  orthogonality of their gradients to $\dot{\mathbf{p}}_a$, Euclidean norm bound along
  trajectories, $\dot{p}_{CC}^a < 0$ for $f_2 < f_3$ on $C_1 = (0, 1)^4$, and finite-time exit
  from $C_1$ for arbitrary $f_2 < f_3$ and for Prisoner's Dilemma games.
-/

public section

namespace Papers.arxiv_2411_09535

open Matrix BigOperators

/-! ### Eqs. (4.11)–(4.12): Explicit Memory-1 Anti-Symmetric Vector Field (`main.tex:1473-1488`) -/

/-- Denominator $A$ in Eq. (4.12) (`main.tex:1485-1488`). -/
def mem1AntisymmDenom (p : StrategySpace 1) : ℝ :=
  2 * (p.ofLp 1 - p.ofLp 2 - 1) * mem1DenomQuad p

theorem mem1AntisymmDenom_def (p : StrategySpace 1) :
    mem1AntisymmDenom p = 2 * (p.ofLp 1 - p.ofLp 2 - 1) * mem1DenomQuad p := by rfl

/-- Explicit rational formula of Eqs. (4.11)–(4.12) (`\label{eq:antisym part}`,
`main.tex:1473-1488`) for the anti-symmetric memory-1 vector field $\dot{\mathbf{p}}_a$. -/
noncomputable def mem1AntisymmFormula (f p : StrategySpace 1) : StrategySpace 1 :=
  let A := mem1AntisymmDenom p
  let d := f.ofLp 1 - f.ofLp 2
  let pCC := p.ofLp 0; let pCD := p.ofLp 1; let pDC := p.ofLp 2; let pDD := p.ofLp 3
  toStrategy
    ![pDD * d * (-pDD * (pCD + pDC) + 2 * pCD * pDC + pDD) / A,
      -(pCC - 1) * pDD * d * (pCC - pDD + 1) / A,
      -(pCC - 1) * pDD * d * (pCC - pDD + 1) / A,
      (pCC - 1) * d * (pCC * (pCD + pDC - 1) - 2 * pCD * pDC + pCD + pDC - 1) / A]

theorem mem1AntisymmFormula_def (f p : StrategySpace 1) :
    mem1AntisymmFormula f p =
      toStrategy
        ![p.ofLp 3 * (f.ofLp 1 - f.ofLp 2) *
            (-p.ofLp 3 * (p.ofLp 1 + p.ofLp 2) + 2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 3) /
            mem1AntisymmDenom p,
          -(p.ofLp 0 - 1) * p.ofLp 3 * (f.ofLp 1 - f.ofLp 2) * (p.ofLp 0 - p.ofLp 3 + 1) /
            mem1AntisymmDenom p,
          -(p.ofLp 0 - 1) * p.ofLp 3 * (f.ofLp 1 - f.ofLp 2) * (p.ofLp 0 - p.ofLp 3 + 1) /
            mem1AntisymmDenom p,
          (p.ofLp 0 - 1) * (f.ofLp 1 - f.ofLp 2) *
            (p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 2 * p.ofLp 1 * p.ofLp 2 +
              p.ofLp 1 + p.ofLp 2 - 1) / mem1AntisymmDenom p] := by rfl

private theorem mem1AntisymmFormula_zero (f p : StrategySpace 1) :
    (mem1AntisymmFormula f p).ofLp 0 =
      p.ofLp 3 * (f.ofLp 1 - f.ofLp 2) *
        (-p.ofLp 3 * (p.ofLp 1 + p.ofLp 2) + 2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 3) /
        mem1AntisymmDenom p := by
  rw [mem1AntisymmFormula_def, toStrategy_apply]; rfl

private theorem mem1AntisymmFormula_one (f p : StrategySpace 1) :
    (mem1AntisymmFormula f p).ofLp 1 =
      -(p.ofLp 0 - 1) * p.ofLp 3 * (f.ofLp 1 - f.ofLp 2) * (p.ofLp 0 - p.ofLp 3 + 1) /
        mem1AntisymmDenom p := by
  rw [mem1AntisymmFormula_def, toStrategy_apply]; rfl

private theorem mem1AntisymmFormula_two (f p : StrategySpace 1) :
    (mem1AntisymmFormula f p).ofLp 2 =
      -(p.ofLp 0 - 1) * p.ofLp 3 * (f.ofLp 1 - f.ofLp 2) * (p.ofLp 0 - p.ofLp 3 + 1) /
        mem1AntisymmDenom p := by
  rw [mem1AntisymmFormula_def, toStrategy_apply]; rfl

private theorem mem1AntisymmFormula_three (f p : StrategySpace 1) :
    (mem1AntisymmFormula f p).ofLp 3 =
      (p.ofLp 0 - 1) * (f.ofLp 1 - f.ofLp 2) *
        (p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 2 * p.ofLp 1 * p.ofLp 2 +
          p.ofLp 1 + p.ofLp 2 - 1) / mem1AntisymmDenom p := by
  rw [mem1AntisymmFormula_def, toStrategy_apply]; rfl

/-- **Eqs. (4.11)–(4.12) (`\label{eq:antisym part}`, `main.tex:1473-1488`)**: explicit rational
representation of `antisymmAdaptiveField 1 f p` whenever the Press–Dyson denominator is nonzero. -/
theorem antisymmAdaptiveField_one_eq_explicit (f : StrategySpace 1) {p : StrategySpace 1}
    (hdet : pressDysonDet 1 (onesVec 1) p p ≠ 0) :
    antisymmAdaptiveField 1 f p = mem1AntisymmFormula f p := by
  have hfac := pressDysonDet_one_onesVec_diag_eq p
  have hf1 : p.ofLp 1 - p.ofLp 2 - 1 ≠ 0 := fun hz ↦ hdet (by rw [hfac, hz]; ring)
  have hf2 : mem1DenomQuad p ≠ 0 := fun hz ↦ hdet (by rw [hfac, hz, mul_zero])
  rw [antisymmAdaptiveField_def]
  have heq : (fun x ↦ antisymmPayoffDet 1 f x p) =
      fun x ↦ payoffDet 1 ((1 / 2 : ℝ) • (f - matVec (playerSwapMatrix 1) f)) x p := by
    ext x; exact antisymmPayoffDet_eq_payoffDet 1 f x p
  rw [heq, ← adaptiveField_def, adaptiveField_one_eq_appendix _ hdet]
  have hf_sub : ∀ j : Fin 4, ((1 / 2 : ℝ) • (f - matVec (playerSwapMatrix 1) f)).ofLp j =
      (f.ofLp j - f.ofLp (dualState 1 j)) / 2 := fun j ↦ by
    rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, matVec_apply,
      playerSwapMatrix_mulVec_apply]
    ring
  have hd0 : dualState 1 0 = 0 := by rw [dualState_one_apply]; rfl
  have hd1 : dualState 1 1 = 2 := by rw [dualState_one_apply]; rfl
  have hd2 : dualState 1 2 = 1 := by rw [dualState_one_apply]; rfl
  have hd3 : dualState 1 3 = 3 := by rw [dualState_one_apply]; rfl
  ext i
  rcases i with ⟨i, hi⟩
  interval_cases i
  · change (mem1AppendixField _ p).ofLp 0 = (mem1AntisymmFormula f p).ofLp 0
    rw [mem1AppendixField_def, toStrategy_apply, mem1AntisymmFormula_zero,
      mem1AppendixDenom_def, mem1AntisymmDenom_def]
    field_simp [hf1, hf2]
    rw [mem1AppendixNum_zero, mem1DenomQuad_def]
    dsimp only; rw [hf_sub 0, hf_sub 1, hf_sub 2, hf_sub 3, hd0, hd1, hd2, hd3]
    ring
  · change (mem1AppendixField _ p).ofLp 1 = (mem1AntisymmFormula f p).ofLp 1
    rw [mem1AppendixField_def, toStrategy_apply, mem1AntisymmFormula_one,
      mem1AppendixDenom_def, mem1AntisymmDenom_def]
    field_simp [hf1, hf2]
    rw [mem1AppendixNum_one, mem1DenomQuad_def]
    dsimp only; rw [hf_sub 0, hf_sub 1, hf_sub 2, hf_sub 3, hd0, hd1, hd2, hd3]
    ring
  · change (mem1AppendixField _ p).ofLp 2 = (mem1AntisymmFormula f p).ofLp 2
    rw [mem1AppendixField_def, toStrategy_apply, mem1AntisymmFormula_two,
      mem1AppendixDenom_def, mem1AntisymmDenom_def]
    field_simp [hf1, hf2]
    rw [mem1AppendixNum_two, mem1DenomQuad_def]
    dsimp only; rw [hf_sub 0, hf_sub 1, hf_sub 2, hf_sub 3, hd0, hd1, hd2, hd3]
    ring
  · change (mem1AppendixField _ p).ofLp 3 = (mem1AntisymmFormula f p).ofLp 3
    rw [mem1AppendixField_def, toStrategy_apply, mem1AntisymmFormula_three,
      mem1AppendixDenom_def, mem1AntisymmDenom_def]
    field_simp [hf1, hf2]
    rw [mem1AppendixNum_three, mem1DenomQuad_def]
    dsimp only; rw [hf_sub 0, hf_sub 1, hf_sub 2, hf_sub 3, hd0, hd1, hd2, hd3]
    ring

/-! ### Lemma 4.8: Invariants, Norm Bound, and Finite-Time Exit (`main.tex:1492-1515`) -/

/-- Conserved quantity $G_1(\mathbf{p}) = p_{CD} - p_{DC}$ (`main.tex:1496`). -/
def mem1Inv1 (p : StrategySpace 1) : ℝ :=
  p.ofLp 1 - p.ofLp 2

theorem mem1Inv1_def (p : StrategySpace 1) : mem1Inv1 p = p.ofLp 1 - p.ofLp 2 := by rfl

/-- Conserved quantity $G_2(\mathbf{p}) = \frac{1}{3}(-p_{CC}^3 + 3 p_{CC} - 3 p_{CD} p_{DC}^2 +
p_{DC}^3 - p_{DD}^3)$ (`main.tex:1497`). -/
noncomputable def mem1Inv2 (p : StrategySpace 1) : ℝ :=
  (1 / 3 : ℝ) * (-p.ofLp 0 ^ 3 + 3 * p.ofLp 0 - 3 * p.ofLp 1 * p.ofLp 2 ^ 2 +
    p.ofLp 2 ^ 3 - p.ofLp 3 ^ 3)

theorem mem1Inv2_def (p : StrategySpace 1) :
    mem1Inv2 p = (1 / 3 : ℝ) * (-p.ofLp 0 ^ 3 + 3 * p.ofLp 0 - 3 * p.ofLp 1 * p.ofLp 2 ^ 2 +
      p.ofLp 2 ^ 3 - p.ofLp 3 ^ 3) := by rfl

/-- Conserved quantity $G_3(\mathbf{p}) = (1 - p_{CC})^2 + p_{CD}^2 + (1 - p_{DC})^2 + p_{DD}^2$
(`main.tex:1498`). -/
def mem1Inv3 (p : StrategySpace 1) : ℝ :=
  (1 - p.ofLp 0) ^ 2 + p.ofLp 1 ^ 2 + (1 - p.ofLp 2) ^ 2 + p.ofLp 3 ^ 2

theorem mem1Inv3_def (p : StrategySpace 1) :
    mem1Inv3 p = (1 - p.ofLp 0) ^ 2 + p.ofLp 1 ^ 2 + (1 - p.ofLp 2) ^ 2 + p.ofLp 3 ^ 2 := by rfl

/-- $G_3(\mathbf{p}) = \|\mathbf{p} - \mathrm{TFT}\|^2$ (`main.tex:1514`). -/
theorem mem1Inv3_eq_norm_sub_tft_sq (p : StrategySpace 1) :
    mem1Inv3 p = ‖p - tftStrategy 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four, mem1Inv3_def, tftStrategy_apply]; ring

private theorem differentiable_mem1Invs :
    Differentiable ℝ mem1Inv1 ∧ Differentiable ℝ mem1Inv2 ∧ Differentiable ℝ mem1Inv3 := by
  have hd : ∀ k : Fin 4, Differentiable ℝ (fun x : StrategySpace 1 ↦ x.ofLp k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable
  have hp0 := hd 0; have hp1 := hd 1; have hp2 := hd 2; have hp3 := hd 3
  refine ⟨?_, ?_, ?_⟩
  · have h1 : mem1Inv1 = fun p : StrategySpace 1 ↦ p.ofLp 1 - p.ofLp 2 := funext mem1Inv1_def
    rw [h1]; fun_prop
  · have h2 : mem1Inv2 = fun p : StrategySpace 1 ↦ (1 / 3 : ℝ) *
        (-p.ofLp 0 ^ 3 + 3 * p.ofLp 0 - 3 * p.ofLp 1 * p.ofLp 2 ^ 2 + p.ofLp 2 ^ 3 -
          p.ofLp 3 ^ 3) := funext mem1Inv2_def
    rw [h2]; fun_prop
  · have h3 : mem1Inv3 = fun p : StrategySpace 1 ↦
        (1 - p.ofLp 0) ^ 2 + p.ofLp 1 ^ 2 + (1 - p.ofLp 2) ^ 2 + p.ofLp 3 ^ 2 :=
      funext mem1Inv3_def
    rw [h3]; fun_prop

private theorem gradients_mem1Invs (p : StrategySpace 1) :
    gradient mem1Inv1 p = toStrategy ![0, 1, -1, 0] ∧
      gradient mem1Inv2 p = toStrategy ![1 - p.ofLp 0 ^ 2, -p.ofLp 2 ^ 2,
        -2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 2 ^ 2, -p.ofLp 3 ^ 2] ∧
      gradient mem1Inv3 p = toStrategy
        ![-2 * (1 - p.ofLp 0), 2 * p.ofLp 1, -2 * (1 - p.ofLp 2), 2 * p.ofLp 3] := by
  obtain ⟨hd1, hd2, hd3⟩ := differentiable_mem1Invs
  refine ⟨?_, ?_, ?_⟩
  · ext i; rcases i with ⟨i, hi⟩; interval_cases i
    · refine gradient_apply_of_hasDerivAt_update (hd1 p) 0 ?_
      convert hasDerivAt_const (p.ofLp 0) (p.ofLp 1 - p.ofLp 2) using 1
      · ext t; simp [mem1Inv1_def]
      · simp
    · refine gradient_apply_of_hasDerivAt_update (hd1 p) 1 ?_
      convert hasDerivAt_poly3 0 0 1 (-p.ofLp 2) (p.ofLp 1) using 1
      · ext t; simp [mem1Inv1_def]; ring
      · simp
    · refine gradient_apply_of_hasDerivAt_update (hd1 p) 2 ?_
      convert hasDerivAt_poly3 0 0 (-1) (p.ofLp 1) (p.ofLp 2) using 1
      · ext t; simp [mem1Inv1_def]; ring
      · simp
    · refine gradient_apply_of_hasDerivAt_update (hd1 p) 3 ?_
      convert hasDerivAt_const (p.ofLp 3) (p.ofLp 1 - p.ofLp 2) using 1
      · ext t; simp [mem1Inv1_def]
      · simp
  · ext i; rcases i with ⟨i, hi⟩; interval_cases i
    · refine gradient_apply_of_hasDerivAt_update (hd2 p) 0 ?_
      convert hasDerivAt_poly3 (-1 / 3) 0 1
        ((-3 * p.ofLp 1 * p.ofLp 2 ^ 2 + p.ofLp 2 ^ 3 - p.ofLp 3 ^ 3) / 3) (p.ofLp 0) using 1
      · ext t; simp [mem1Inv2_def]; ring
      · simp; ring
    · refine gradient_apply_of_hasDerivAt_update (hd2 p) 1 ?_
      convert hasDerivAt_poly3 0 0 (-p.ofLp 2 ^ 2)
        ((-p.ofLp 0 ^ 3 + 3 * p.ofLp 0 + p.ofLp 2 ^ 3 - p.ofLp 3 ^ 3) / 3) (p.ofLp 1) using 1
      · ext t; simp [mem1Inv2_def]; ring
      · simp
    · refine gradient_apply_of_hasDerivAt_update (hd2 p) 2 ?_
      convert hasDerivAt_poly3 (1 / 3) (-p.ofLp 1) 0
        ((-p.ofLp 0 ^ 3 + 3 * p.ofLp 0 - p.ofLp 3 ^ 3) / 3) (p.ofLp 2) using 1
      · ext t; simp [mem1Inv2_def]; ring
      · simp; ring
    · refine gradient_apply_of_hasDerivAt_update (hd2 p) 3 ?_
      convert hasDerivAt_poly3 (-1 / 3) 0 0
        ((-p.ofLp 0 ^ 3 + 3 * p.ofLp 0 - 3 * p.ofLp 1 * p.ofLp 2 ^ 2 + p.ofLp 2 ^ 3) / 3)
        (p.ofLp 3) using 1
      · ext t; simp [mem1Inv2_def]; ring
      · simp; ring
  · ext i; rcases i with ⟨i, hi⟩; interval_cases i
    · refine gradient_apply_of_hasDerivAt_update (hd3 p) 0 ?_
      convert hasDerivAt_poly3 0 1 (-2) (1 + p.ofLp 1 ^ 2 + (1 - p.ofLp 2) ^ 2 + p.ofLp 3 ^ 2)
        (p.ofLp 0) using 1
      · ext t; simp [mem1Inv3_def]; ring
      · simp; ring
    · refine gradient_apply_of_hasDerivAt_update (hd3 p) 1 ?_
      convert hasDerivAt_poly3 0 1 0 ((1 - p.ofLp 0) ^ 2 + (1 - p.ofLp 2) ^ 2 + p.ofLp 3 ^ 2)
        (p.ofLp 1) using 1
      · ext t; simp [mem1Inv3_def]; ring
      · simp
    · refine gradient_apply_of_hasDerivAt_update (hd3 p) 2 ?_
      convert hasDerivAt_poly3 0 1 (-2) ((1 - p.ofLp 0) ^ 2 + p.ofLp 1 ^ 2 + 1 + p.ofLp 3 ^ 2)
        (p.ofLp 2) using 1
      · ext t; simp [mem1Inv3_def]; ring
      · simp; ring
    · refine gradient_apply_of_hasDerivAt_update (hd3 p) 3 ?_
      convert hasDerivAt_poly3 0 1 0 ((1 - p.ofLp 0) ^ 2 + p.ofLp 1 ^ 2 + (1 - p.ofLp 2) ^ 2)
        (p.ofLp 3) using 1
      · ext t; simp [mem1Inv3_def]; ring
      · simp

private theorem const_along_trajectory_of_orth {G : StrategySpace 1 → ℝ}
    (hG : Differentiable ℝ G) {F : StrategySpace 1 → StrategySpace 1} {I : Set ℝ}
    (hI : Convex ℝ I) {γ : ℝ → StrategySpace 1} (hγ : IsTrajectoryOn F I γ)
    (horth : ∀ t ∈ I, inner ℝ (gradient G (γ t)) (F (γ t)) = 0)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) : G (γ t₁) = G (γ t₀) := by
  rw [isTrajectoryOn_iff] at hγ
  have hd : ∀ t ∈ I, HasDerivAt (fun s ↦ G (γ s)) 0 t := fun t ht ↦ by
    have hfg := hasGradientAt_iff_hasFDerivAt.mp (hG (γ t)).hasGradientAt
    have hcomp := hfg.comp_hasDerivAt t (hγ t ht)
    rw [InnerProductSpace.toDual_apply_apply, horth t ht] at hcomp; exact hcomp
  have hseg : ∀ a b, a ∈ I → b ∈ I → a ≤ b → G (γ b) = G (γ a) := fun a b ha hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ G (γ s)) (fun _ ↦ 0) hlt
        (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hd t (hsub ⟨ht.1.le, ht.2.le⟩))
      have h0 : (G (γ b) - G (γ a)) / (b - a) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      rcases h0 with h | h
      · exact sub_eq_zero.mp h
      · linarith
  rcases le_total t₀ t₁ with h | h
  · exact hseg t₀ t₁ ht₀ ht₁ h
  · exact (hseg t₁ t₀ ht₁ ht₀ h).symm

/-- **Lemma 4.8(1) (gradient orthogonality,
`main.tex:1494-1499, 1506`)**: $\langle \nabla G_k, \dot{\mathbf{p}}_a \rangle = 0$ for
$k = 1, 2, 3$ at every non-singular point $\mathbf{p}$. -/
theorem inner_gradient_mem1Inv_antisymmField (f : StrategySpace 1) {p : StrategySpace 1}
    (hdet : pressDysonDet 1 (onesVec 1) p p ≠ 0) :
    inner ℝ (gradient mem1Inv1 p) (antisymmAdaptiveField 1 f p) = 0 ∧
      inner ℝ (gradient mem1Inv2 p) (antisymmAdaptiveField 1 f p) = 0 ∧
      inner ℝ (gradient mem1Inv3 p) (antisymmAdaptiveField 1 f p) = 0 := by
  have hA : mem1AntisymmDenom p ≠ 0 := by
    rw [mem1AntisymmDenom_def]; intro h; apply hdet
    rw [pressDysonDet_one_onesVec_diag_eq]; linear_combination -(1 / 2 : ℝ) * h
  obtain ⟨hg1, hg2, hg3⟩ := gradients_mem1Invs p
  let g1 : StrategySpace 1 := toStrategy ![0, 1, -1, 0]
  have h10 : g1.ofLp 0 = 0 := by rw [toStrategy_apply]; rfl
  have h11 : g1.ofLp 1 = 1 := by rw [toStrategy_apply]; rfl
  have h12 : g1.ofLp 2 = -1 := by rw [toStrategy_apply]; rfl
  have h13 : g1.ofLp 3 = 0 := by rw [toStrategy_apply]; rfl
  let g2 : StrategySpace 1 := toStrategy ![1 - p.ofLp 0 ^ 2, -p.ofLp 2 ^ 2,
    -2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 2 ^ 2, -p.ofLp 3 ^ 2]
  have h20 : g2.ofLp 0 = 1 - p.ofLp 0 ^ 2 := by rw [toStrategy_apply]; rfl
  have h21 : g2.ofLp 1 = -p.ofLp 2 ^ 2 := by rw [toStrategy_apply]; rfl
  have h22 : g2.ofLp 2 = -2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 2 ^ 2 := by rw [toStrategy_apply]; rfl
  have h23 : g2.ofLp 3 = -p.ofLp 3 ^ 2 := by rw [toStrategy_apply]; rfl
  let g3 : StrategySpace 1 := toStrategy
    ![-2 * (1 - p.ofLp 0), 2 * p.ofLp 1, -2 * (1 - p.ofLp 2), 2 * p.ofLp 3]
  have h30 : g3.ofLp 0 = -2 * (1 - p.ofLp 0) := by rw [toStrategy_apply]; rfl
  have h31 : g3.ofLp 1 = 2 * p.ofLp 1 := by rw [toStrategy_apply]; rfl
  have h32 : g3.ofLp 2 = -2 * (1 - p.ofLp 2) := by rw [toStrategy_apply]; rfl
  have h33 : g3.ofLp 3 = 2 * p.ofLp 3 := by rw [toStrategy_apply]; rfl
  rw [antisymmAdaptiveField_one_eq_explicit f hdet, hg1, hg2, hg3]
  change inner ℝ g1 (mem1AntisymmFormula f p) = 0 ∧
    inner ℝ g2 (mem1AntisymmFormula f p) = 0 ∧ inner ℝ g3 (mem1AntisymmFormula f p) = 0
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change ∑ x : Fin 4, _ = 0
    rw [Fin.sum_univ_four]
    simp only [star_trivial]
    rw [h10, h11, h12, h13, mem1AntisymmFormula_zero, mem1AntisymmFormula_one,
      mem1AntisymmFormula_two, mem1AntisymmFormula_three]
    field_simp [hA]; ring
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change ∑ x : Fin 4, _ = 0
    rw [Fin.sum_univ_four]
    simp only [star_trivial]
    rw [h20, h21, h22, h23, mem1AntisymmFormula_zero, mem1AntisymmFormula_one,
      mem1AntisymmFormula_two, mem1AntisymmFormula_three]
    field_simp [hA]; ring
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change ∑ x : Fin 4, _ = 0
    rw [Fin.sum_univ_four]
    simp only [star_trivial]
    rw [h30, h31, h32, h33, mem1AntisymmFormula_zero, mem1AntisymmFormula_one,
      mem1AntisymmFormula_two, mem1AntisymmFormula_three]
    field_simp [hA]; ring

/-- **Lemma 4.8(1) (constancy along trajectories, `main.tex:1494-1499`)**: $G_1, G_2, G_3$ are
conserved along every trajectory of `antisymmAdaptiveField 1 f` on any convex interval $I$ in
$C_1 = (0, 1)^4$. -/
theorem mem1Inv_const_along_antisymm_trajectory (f : StrategySpace 1) {I : Set ℝ}
    (hI : Convex ℝ I) {γ : ℝ → StrategySpace 1}
    (hγ : IsTrajectoryOn (antisymmAdaptiveField 1 f) I γ)
    (hc : ∀ t ∈ I, γ t ∈ openStrategyCube 1) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    mem1Inv1 (γ t) = mem1Inv1 (γ t₀) ∧
      mem1Inv2 (γ t) = mem1Inv2 (γ t₀) ∧
      mem1Inv3 (γ t) = mem1Inv3 (γ t₀) := by
  obtain ⟨hd1, hd2, hd3⟩ := differentiable_mem1Invs
  have horth := fun s hs ↦ inner_gradient_mem1Inv_antisymmField f
    (pressDysonDet_onesVec_ne_zero (by decide) (hc s hs) (hc s hs))
  exact ⟨const_along_trajectory_of_orth hd1 hI hγ (fun s hs ↦ (horth s hs).1) ht₀ ht,
    const_along_trajectory_of_orth hd2 hI hγ (fun s hs ↦ (horth s hs).2.1) ht₀ ht,
    const_along_trajectory_of_orth hd3 hI hγ (fun s hs ↦ (horth s hs).2.2) ht₀ ht⟩

/-- **Lemma 4.8(2) (`main.tex:1501, 1508`)**: every trajectory of `antisymmAdaptiveField 1 f` in
$C_1 = (0, 1)^4$ on a convex interval $I$ lies on a sphere around $\mathrm{TFT}$ and satisfies a
uniform Euclidean norm bound. -/
theorem norm_le_along_antisymm_trajectory (f : StrategySpace 1) {I : Set ℝ} (hI : Convex ℝ I)
    {γ : ℝ → StrategySpace 1} (hγ : IsTrajectoryOn (antisymmAdaptiveField 1 f) I γ)
    (hc : ∀ t ∈ I, γ t ∈ openStrategyCube 1) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    ‖γ t - tftStrategy 1‖ = ‖γ t₀ - tftStrategy 1‖ ∧
      ‖γ t‖ ≤ ‖tftStrategy 1‖ + ‖γ t₀ - tftStrategy 1‖ := by
  have h3 := (mem1Inv_const_along_antisymm_trajectory f hI hγ hc ht₀ ht).2.2
  rw [mem1Inv3_eq_norm_sub_tft_sq, mem1Inv3_eq_norm_sub_tft_sq] at h3
  have heq : ‖γ t - tftStrategy 1‖ = ‖γ t₀ - tftStrategy 1‖ := by
    nlinarith [norm_nonneg (γ t - tftStrategy 1), norm_nonneg (γ t₀ - tftStrategy 1)]
  refine ⟨heq, ?_⟩
  calc ‖γ t‖ = ‖tftStrategy 1 + (γ t - tftStrategy 1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖tftStrategy 1‖ + ‖γ t - tftStrategy 1‖ := norm_add_le _ _
    _ = ‖tftStrategy 1‖ + ‖γ t₀ - tftStrategy 1‖ := by rw [heq]

/-- **Lemma 4.8(3a) (`main.tex:1508`)**: whenever $f_2 < f_3$, $\dot{p}_{CC}^a(\mathbf{p}) < 0$
for every $\mathbf{p} \in C_1 = (0, 1)^4$. -/
theorem antisymmAdaptiveField_one_cc_lt_zero {f : StrategySpace 1} (hf : f.ofLp 1 < f.ofLp 2)
    {p : StrategySpace 1} (hp : p ∈ openStrategyCube 1) :
    (antisymmAdaptiveField 1 f p).ofLp 0 < 0 := by
  have hdet_lt := pressDysonDet_onesVec_lt_zero (by decide) hp hp
  rw [antisymmAdaptiveField_one_eq_explicit f hdet_lt.ne, mem1AntisymmFormula_def,
    toStrategy_apply, Matrix.cons_val_zero]
  have hA_pos : 0 < mem1AntisymmDenom p := by
    have h := pressDysonDet_one_onesVec_diag_eq p; rw [mem1AntisymmDenom_def]; linarith
  rw [mem_openStrategyCube_iff] at hp
  obtain ⟨h1a, h1b⟩ := hp 1; obtain ⟨h2a, h2b⟩ := hp 2; obtain ⟨h3a, h3b⟩ := hp 3
  have hpos_fac : 0 < -p.ofLp 3 * (p.ofLp 1 + p.ofLp 2) + 2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 3 := by
    have hid : -p.ofLp 3 * (p.ofLp 1 + p.ofLp 2) + 2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 3 =
        p.ofLp 3 * (1 - p.ofLp 1) * (1 - p.ofLp 2) + p.ofLp 3 * p.ofLp 1 * p.ofLp 2 +
          2 * (1 - p.ofLp 3) * p.ofLp 1 * p.ofLp 2 := by ring
    rw [hid]
    have : 0 < 1 - p.ofLp 1 := by linarith
    have : 0 < 1 - p.ofLp 2 := by linarith
    have : 0 < 1 - p.ofLp 3 := by linarith
    positivity
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h3a (by linarith)) hpos_fac) hA_pos

/-- **Lemma 4.8(3b) (`main.tex:1502, 1508`)**: whenever $f_2 < f_3$, no trajectory of
`antisymmAdaptiveField 1 f` remains inside $C_1 = (0, 1)^4$ for all $t \ge 0$. -/
theorem not_forall_mem_openStrategyCube_antisymm_trajectory {f : StrategySpace 1}
    (hf : f.ofLp 1 < f.ofLp 2) (γ : ℝ → StrategySpace 1)
    (hγ : IsTrajectoryOn (antisymmAdaptiveField 1 f) (Set.Ici 0) γ) :
    ¬ ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ openStrategyCube 1 := by
  intro hall
  have h0_mem := mem_openStrategyCube_iff.mp (hall 0 (Set.mem_Ici.mpr le_rfl))
  let δ₀ := 1 - (γ 0).ofLp 0
  let c₁ := (γ 0).ofLp 1 - (γ 0).ofLp 2
  have hδ₀ : 0 < δ₀ := by linarith [(h0_mem 0).2]
  have hc₁_sq : 0 < 1 - c₁ ^ 2 := by
    have habs : |c₁| < 1 := abs_lt.mpr
      ⟨by linarith [(h0_mem 1).1, (h0_mem 2).2], by linarith [(h0_mem 1).2, (h0_mem 2).1]⟩
    rw [← sq_lt_one_iff_abs_lt_one] at habs
    linarith
  let η := δ₀ ^ 2 * (f.ofLp 2 - f.ofLp 1) * (1 - c₁ ^ 2) / 64
  have hη : 0 < η := by
    have hdf : 0 < f.ofLp 2 - f.ofLp 1 := by linarith
    positivity
  have hp0_le : ∀ t : ℝ, 0 ≤ t → (γ t).ofLp 0 ≤ (γ 0).ofLp 0 := fun t ht ↦ by
    have hd : ∀ s ∈ Set.Icc 0 t,
        HasDerivAt (fun u ↦ (γ u).ofLp 0) ((antisymmAdaptiveField 1 f (γ s)).ofLp 0) s :=
      fun s hs ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt s
        ((isTrajectoryOn_iff.mp hγ) s hs.1)
    linarith [sub_le_mul_of_hasDerivAt_le ht hd fun s hs ↦
      (antisymmAdaptiveField_one_cc_lt_zero hf (hall s hs.1.le)).le]
  have hdp3_le : ∀ t : ℝ, 0 ≤ t → (antisymmAdaptiveField 1 f (γ t)).ofLp 3 ≤ -η := fun t ht ↦ by
    let p := γ t
    have hp := hall t ht
    have hdet_lt := pressDysonDet_onesVec_lt_zero (by decide) hp hp
    have hA_pos : 0 < mem1AntisymmDenom p := by
      have h := pressDysonDet_one_onesVec_diag_eq p; rw [mem1AntisymmDenom_def]; linarith
    rw [mem_openStrategyCube_iff] at hp
    obtain ⟨h0a, h0b⟩ := hp 0; obtain ⟨h1a, h1b⟩ := hp 1
    obtain ⟨h2a, h2b⟩ := hp 2; obtain ⟨h3a, h3b⟩ := hp 3
    have hA_le : mem1AntisymmDenom p ≤ 32 := by
      have hquad : -mem1DenomQuad p ≤ 8 := by
        have ht1 : (2 * p.ofLp 0 - p.ofLp 1 - p.ofLp 2 - 1) * p.ofLp 3 ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (p.ofLp 3),
            mul_nonneg (by linarith : 0 ≤ p.ofLp 3) (by linarith : 0 ≤ 1 - p.ofLp 3)]
        have ht2 : 2 * (1 + p.ofLp 1 * p.ofLp 2 - p.ofLp 0 ^ 2) * p.ofLp 3 ≤ 4 := by
          nlinarith [sq_nonneg (p.ofLp 0),
            mul_nonneg (by linarith : 0 ≤ 1 - p.ofLp 1) (by linarith : 0 ≤ 1 - p.ofLp 2)]
        have ht3 : (p.ofLp 0 - 1) * (-2 * p.ofLp 2 * p.ofLp 1 + p.ofLp 1 + p.ofLp 2 +
            p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 1) ≤ 3 := by
          have hid : (p.ofLp 0 - 1) * (-2 * p.ofLp 2 * p.ofLp 1 + p.ofLp 1 + p.ofLp 2 +
              p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 1) =
              (1 - p.ofLp 0) * ((1 + p.ofLp 0) * (1 - p.ofLp 1) * (1 - p.ofLp 2) +
                (1 - p.ofLp 0) * p.ofLp 1 * p.ofLp 2) := by ring
          rw [hid]
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - p.ofLp 1) (by linarith : 0 ≤ 1 - p.ofLp 2),
            mul_nonneg h1a.le h2a.le]
        rw [mem1DenomQuad_def]; linarith
      rw [mem1AntisymmDenom_def]; nlinarith
    have hc1_eq : p.ofLp 1 - p.ofLp 2 = c₁ :=
      (mem1Inv_const_along_antisymm_trajectory f (convex_Ici 0) hγ hall
        (Set.mem_Ici.mpr le_rfl) ht).1
    have h1mp0 : δ₀ ≤ 1 - p.ofLp 0 := by have := hp0_le t ht; dsimp [p, δ₀]; linarith
    have hH : δ₀ * (1 - c₁ ^ 2) / 2 ≤
        -(p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 2 * p.ofLp 1 * p.ofLp 2 +
          p.ofLp 1 + p.ofLp 2 - 1) := by
      have hid1 : -(p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 2 * p.ofLp 1 * p.ofLp 2 +
          p.ofLp 1 + p.ofLp 2 - 1) = (1 + p.ofLp 0) * (1 - p.ofLp 1) * (1 - p.ofLp 2) +
            (1 - p.ofLp 0) * p.ofLp 1 * p.ofLp 2 := by ring
      have hid2 : (1 - p.ofLp 1) * (1 - p.ofLp 2) + p.ofLp 1 * p.ofLp 2 =
          (1 - (p.ofLp 1 - p.ofLp 2) ^ 2 + (p.ofLp 1 + p.ofLp 2 - 1) ^ 2) / 2 := by ring
      have hnonneg : 0 ≤ (1 - p.ofLp 1) * (1 - p.ofLp 2) := mul_nonneg (by linarith) (by linarith)
      rw [hid1]
      calc δ₀ * (1 - c₁ ^ 2) / 2
        _ ≤ δ₀ * ((1 - (p.ofLp 1 - p.ofLp 2) ^ 2 + (p.ofLp 1 + p.ofLp 2 - 1) ^ 2) / 2) := by
            rw [hc1_eq]; nlinarith [sq_nonneg (p.ofLp 1 + p.ofLp 2 - 1)]
        _ = δ₀ * ((1 - p.ofLp 1) * (1 - p.ofLp 2) + p.ofLp 1 * p.ofLp 2) := by rw [← hid2]
        _ ≤ (1 - p.ofLp 0) * ((1 - p.ofLp 1) * (1 - p.ofLp 2) + p.ofLp 1 * p.ofLp 2) :=
            mul_le_mul_of_nonneg_right h1mp0 (by nlinarith [mul_nonneg h1a.le h2a.le])
        _ ≤ (1 + p.ofLp 0) * (1 - p.ofLp 1) * (1 - p.ofLp 2) +
              (1 - p.ofLp 0) * p.ofLp 1 * p.ofLp 2 := by nlinarith
    rw [show γ t = p from rfl, antisymmAdaptiveField_one_eq_explicit f hdet_lt.ne,
      mem1AntisymmFormula_def, toStrategy_apply]
    simp only [Matrix.cons_val]; rw [div_le_iff₀ hA_pos]
    have hdf : 0 < f.ofLp 2 - f.ofLp 1 := by linarith
    have hnum_le : (p.ofLp 0 - 1) * (f.ofLp 1 - f.ofLp 2) *
        (p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 2 * p.ofLp 1 * p.ofLp 2 +
          p.ofLp 1 + p.ofLp 2 - 1) ≤ -(δ₀ ^ 2 * (f.ofLp 2 - f.ofLp 1) * (1 - c₁ ^ 2) / 2) := by
      have hrew : (p.ofLp 0 - 1) * (f.ofLp 1 - f.ofLp 2) *
          (p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 2 * p.ofLp 1 * p.ofLp 2 +
            p.ofLp 1 + p.ofLp 2 - 1) =
          -((1 - p.ofLp 0) * (f.ofLp 2 - f.ofLp 1) *
            (-(p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 2 * p.ofLp 1 * p.ofLp 2 +
              p.ofLp 1 + p.ofLp 2 - 1))) := by ring
      rw [hrew, neg_le_neg_iff]
      calc δ₀ ^ 2 * (f.ofLp 2 - f.ofLp 1) * (1 - c₁ ^ 2) / 2
        _ = (δ₀ * (f.ofLp 2 - f.ofLp 1)) * (δ₀ * (1 - c₁ ^ 2) / 2) := by ring
        _ ≤ ((1 - p.ofLp 0) * (f.ofLp 2 - f.ofLp 1)) *
              (-(p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 2 * p.ofLp 1 * p.ofLp 2 +
                p.ofLp 1 + p.ofLp 2 - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1mp0 hdf.le) hH (by positivity)
              (mul_nonneg (by linarith) hdf.le)
    calc _ ≤ -(δ₀ ^ 2 * (f.ofLp 2 - f.ofLp 1) * (1 - c₁ ^ 2) / 2) := hnum_le
      _ = -η * 32 := by dsimp [η]; ring
      _ ≤ -η * mem1AntisymmDenom p := by nlinarith
  let T := 1 / η
  have hT : 0 ≤ T := by positivity
  have hsub := sub_le_mul_of_hasDerivAt_le hT (fun s hs ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt s
      ((isTrajectoryOn_iff.mp hγ) s hs.1)) fun s hs ↦ hdp3_le s hs.1.le
  simp only [Function.comp_apply, EuclideanSpace.coe_proj] at hsub
  rw [sub_zero, show -η * T = -1 from by dsimp [T]; field_simp [hη.ne']] at hsub
  linarith [((mem_openStrategyCube_iff.mp (hall T hT)) 3).1, (h0_mem 3).2]

/-- **Lemma 4.8(3) for Prisoner's Dilemma games (`main.tex:1502`)**: for any
`IsPrisonersDilemma U`, no trajectory of `antisymmAdaptiveField 1 (payoffVec 1 U)` stays in
$C_1 = (0, 1)^4$ for all $t \ge 0$. -/
theorem not_forall_mem_openStrategyCube_antisymm_pd {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : IsPrisonersDilemma U) (γ : ℝ → StrategySpace 1)
    (hγ : IsTrajectoryOn (antisymmAdaptiveField 1 (payoffVec 1 U)) (Set.Ici 0) γ) :
    ¬ ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ openStrategyCube 1 := by
  refine not_forall_mem_openStrategyCube_antisymm_trajectory ?_ γ hγ
  have hpd := isPrisonersDilemma_iff.mp hU
  have hrp1 : roundPair 1 1 0 = 1 := by ext; simp
  have hrp2 : roundPair 1 2 0 = 2 := by ext; simp
  simp only [payoffVec_apply, Fin.sum_univ_one, hrp1, hrp2, stageRoundPayoff_one,
    stageRoundPayoff_two, Nat.cast_one, div_one, one_mul]
  linarith

end Papers.arxiv_2411_09535
