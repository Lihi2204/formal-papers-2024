module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Liuhong Chen, "Stochastic
   variance reduced gradient method for linear ill-posed inverse problems", arXiv:2403.12460
   (v1), https://arxiv.org/abs/2403.12460, DOI: https://doi.org/10.1088/1361-6420/add04b.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12460.Algorithms

/-!
# Quantitative Data Stability and Admissible Step-Size Rules for SVRG

Stability analysis and explicit step-size admissibility formulas for the two-step-size stochastic
variance reduced gradient method on general real Hilbert spaces, formalizing Section 2 of Qinian Jin
and Liuhong Chen, *"Stochastic variance reduced gradient method for linear ill-posed inverse
problems"* (`main.tex`, `arXiv:2403.12460v1`) under standard Lean
axioms.

## Main declarations

- **One-step deterministic and averaged stochastic norm-square estimates**:
  `norm_sub_smul_svrgFullGrad_sub_sq_le`, `avg_norm_sub_smul_svrgStochGrad_sub_sq_le`.
- **Qualitative pathwise and mean-square data continuity**: `continuous_svrgOuter_data`,
  `tendsto_svrgOuter_data`, `tendsto_expect_norm_svrgOuter_sub_sq`.
- **Quantitative stability constant and expectation bounds**: `svrgStabilityConst`,
  `svrgStabilityConst_def`, `svrgStabilityConst_pos`, `svrgStabilityConst_nonneg`,
  `condExp_norm_svrgOuter_sub_sq_succ_le`, `expect_norm_svrgOuter_sub_sq_le`.
- **Canonical step-size choices**: `svrgStepSizeOuter`, `svrgStepSizeOuter_def`,
  `svrgStepSizeInner`, `svrgStepSizeInner_def`, `svrgStepSizeOuter_pos`, `svrgStepSizeInner_pos`,
  `one_sub_svrgStepSizeInner_mul_maxSqOpNorm_pos`, `two_mul_svrgStepSizeOuter_sub_pos`,
  `svrgStepSize_spec`, `svrgStepSize_one_spec`.

## Source correspondence

- Section 1 (lines 273–280): large constant step-size specialization at $\alpha = 1$.
- Section 2 (`\label{sect2}`, lines 287–289): pathwise and mean-square continuity of $x_n^\delta$
  with respect to the data vector as $\delta \to 0$.
- Section 2: quantitative stability estimate
  $\mathbb{E}[\|x_n^\delta - x_n\|^2] \le C_0 n \delta^2$.
- Section 2: explicit step-size formulas
  $\gamma_0, \gamma_1$ satisfying the step-size inequalities for $0 < \alpha < 2$ and
  $0 < \beta < 1$ when $A \ne 0$ and $m \ge 1$.

## Formalization Notes

1. **Component norm parameter (`\label{L}`, equation `(1.6)`, line 279)**: step-size inequalities
   and variance bounds require `maxSqOpNorm A` ($\max_i \|A_i\|^2$) rather than the printed
   $\max_i \|A_i\|$.
2. **Epoch filtration index (Section 1, line 267)**: conditional expectations at epoch $n$ use
   `epochFiltration N m n` ($\mathcal{F}_{n, 0}$).
3. **Printed exponent of $\gamma_1$ in $C_0$ (`\label{SVRG:lem6}`, line 303 vs. line 426)**: the
   displayed statement of Lemma 2.1 prints $\frac{m \gamma_1^2}{2 N (1 - \gamma_1 L)}$, whereas the
   proof (lines 390, 395, 400, 405, 413, 426) derives and requires the linear numerator
   $\frac{m \gamma_1}{2 N (1 - \gamma_1 L)}$; `svrgStabilityConst` formalizes the repaired formula,
   and the printed $\gamma_1^2$ formula is refuted in `Counterexamples.lean`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_12460

section OneStepEstimates

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

/-- Norm-square expansion bound for a single full-gradient step
$x_{\mathrm{snap}} - s_0 A^*(A x_{\mathrm{snap}} - b)$ relative to an arbitrary reference vector
$x_{\mathrm{ref}}$. -/
theorem norm_sub_smul_svrgFullGrad_sub_sq_le (A : ∀ i : Fin N, X →L[ℝ] Y i) (b : PiLp 2 Y)
    (s₀ : ℝ) (xSnap xRef : X) :
    ‖xSnap - s₀ • svrgFullGrad A b xSnap - xRef‖ ^ 2 ≤
      ‖xSnap - xRef‖ ^ 2 -
        2 * s₀ * ⟪piLp2 A (xSnap - xRef), piLp2 A xSnap - b⟫_ℝ +
        s₀ ^ 2 * ‖piLp2 A‖ ^ 2 * ‖piLp2 A xSnap - b‖ ^ 2 := by
  have hrew : xSnap - s₀ • svrgFullGrad A b xSnap - xRef =
      (xSnap - xRef) - s₀ • svrgFullGrad A b xSnap := by abel
  rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    svrgFullGrad_def, ContinuousLinearMap.adjoint_inner_right]
  have hadj : ‖(piLp2 A).adjoint (piLp2 A xSnap - b)‖ ^ 2 ≤
      ‖piLp2 A‖ ^ 2 * ‖piLp2 A xSnap - b‖ ^ 2 := by
    have h1 := (piLp2 A).adjoint.le_opNorm (piLp2 A xSnap - b)
    rw [LinearIsometryEquiv.norm_map] at h1
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
  have hmul : s₀ ^ 2 * ‖(piLp2 A).adjoint (piLp2 A xSnap - b)‖ ^ 2 ≤
      s₀ ^ 2 * (‖piLp2 A‖ ^ 2 * ‖piLp2 A xSnap - b‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hadj (sq_nonneg s₀)
  linarith

/-- Uniformly averaged norm-square bound for a single variance-reduced stochastic gradient step
$x_{\mathrm{cur}} - s \cdot g_i$ over $i \in \mathrm{Fin}\,N$ relative to an arbitrary reference
vector $x_{\mathrm{ref}}$. -/
theorem avg_norm_sub_smul_svrgStochGrad_sub_sq_le [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i)
    (b : PiLp 2 Y) (s : ℝ) (xSnap xCur xRef : X) :
    (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖xCur - s • svrgStochGrad A b xSnap xCur i - xRef‖ ^ 2 ≤
      ‖xCur - xRef‖ ^ 2 -
        2 * s / (N : ℝ) * ⟪piLp2 A (xCur - xRef), piLp2 A xCur - b⟫_ℝ +
        2 * s ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A xCur - b‖ ^ 2 +
        2 * s ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A xSnap - b‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hexp (i : Fin N) :
      ‖xCur - s • svrgStochGrad A b xSnap xCur i - xRef‖ ^ 2 =
        ‖xCur - xRef‖ ^ 2 +
          (-(2 * s * ⟪xCur - xRef, svrgStochGrad A b xSnap xCur i⟫_ℝ) +
            s ^ 2 * ‖svrgStochGrad A b xSnap xCur i‖ ^ 2) := by
    have hrew : xCur - s • svrgStochGrad A b xSnap xCur i - xRef =
        (xCur - xRef) - s • svrgStochGrad A b xSnap xCur i := by abel
    rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← inner_sum, sum_svrgStochGrad, svrgFullGrad_def, ContinuousLinearMap.adjoint_inner_right]
  have hvar := mul_le_mul_of_nonneg_left (avg_norm_sq_svrgStochGrad_le A b xSnap xCur)
    (sq_nonneg s)
  have hident :
      (N : ℝ)⁻¹ * ((N : ℝ) * ‖xCur - xRef‖ ^ 2 +
        (-(2 * s * ⟪piLp2 A (xCur - xRef), piLp2 A xCur - b⟫_ℝ) +
          s ^ 2 * ∑ i : Fin N, ‖svrgStochGrad A b xSnap xCur i‖ ^ 2)) =
        ‖xCur - xRef‖ ^ 2 -
          2 * s / (N : ℝ) * ⟪piLp2 A (xCur - xRef), piLp2 A xCur - b⟫_ℝ +
          s ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖svrgStochGrad A b xSnap xCur i‖ ^ 2) := by
    field_simp [hN]; ring
  have hvar' :
      s ^ 2 * (2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A xCur - b‖ ^ 2 +
        2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A xSnap - b‖ ^ 2) =
      2 * s ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A xCur - b‖ ^ 2 +
        2 * s ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A xSnap - b‖ ^ 2 := by ring
  rw [hident]
  rw [hvar'] at hvar
  linarith

end OneStepEstimates

section QualitativeStability

section BoundDefs

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

private noncomputable def innerLipFactor (A : ∀ i : Fin N, X →L[ℝ] Y i) (γ₁ : ℝ) : ℝ :=
  1 + |γ₁| * ‖piLp2 A‖ ^ 2

private noncomputable def innerDataOffset (A : ∀ i : Fin N, X →L[ℝ] Y i) (γ₁ : ℝ) : ℝ :=
  |γ₁| * (1 + (N : ℝ)⁻¹) * ‖piLp2 A‖ ^ 2

private noncomputable def innerIterBound (A : ∀ i : Fin N, X →L[ℝ] Y i) (γ₀ γ₁ prev : ℝ) :
    ℕ → ℝ
  | 0 => (1 + |γ₀| * ‖piLp2 A‖ ^ 2) * prev + |γ₀| * ‖piLp2 A‖
  | k + 1 => innerLipFactor A γ₁ * innerIterBound A γ₀ γ₁ prev k +
      innerDataOffset A γ₁ * prev + |γ₁| * (N : ℝ)⁻¹ * ‖piLp2 A‖

private noncomputable def epochDataBound (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ) (γ₀ γ₁ : ℝ) :
    ℕ → ℝ
  | 0 => 0
  | n + 1 => innerIterBound A γ₀ γ₁ (epochDataBound A m γ₀ γ₁ n) m

private lemma innerIterBound_nonneg (A : ∀ i : Fin N, X →L[ℝ] Y i) (γ₀ γ₁ : ℝ) {prev : ℝ}
    (hprev : 0 ≤ prev) : ∀ k : ℕ, 0 ≤ innerIterBound A γ₀ γ₁ prev k
  | 0 => by dsimp only [innerIterBound]; positivity
  | k + 1 => by
    have ih := innerIterBound_nonneg A γ₀ γ₁ hprev k
    dsimp only [innerIterBound, innerLipFactor, innerDataOffset]
    positivity

private lemma epochDataBound_nonneg (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ) (γ₀ γ₁ : ℝ) :
    ∀ n : ℕ, 0 ≤ epochDataBound A m γ₀ γ₁ n
  | 0 => le_rfl
  | n + 1 => innerIterBound_nonneg A γ₀ γ₁ (epochDataBound_nonneg A m γ₀ γ₁ n) m

end BoundDefs

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

private lemma opNorm_comp_le (A : ∀ i : Fin N, X →L[ℝ] Y i) (i : Fin N) (x : X) :
    ‖(A i).adjoint (A i x)‖ ≤ ‖piLp2 A‖ ^ 2 * ‖x‖ := by
  have hAi : ‖A i‖ ≤ ‖piLp2 A‖ := by
    refine (A i).opNorm_le_bound (norm_nonneg _) fun z ↦ ?_
    have hsq : ‖A i z‖ ^ 2 ≤ ‖piLp2 A z‖ ^ 2 := by
      rw [norm_sq_piLp2_apply]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖A j z‖) (Finset.mem_univ i)
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2.trans ((piLp2 A).le_opNorm z)
  calc
    ‖(A i).adjoint (A i x)‖ ≤ ‖(A i).adjoint‖ * ‖A i x‖ := (A i).adjoint.le_opNorm (A i x)
    _ = ‖A i‖ * ‖A i x‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖A i‖ * (‖A i‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((A i).le_opNorm x) (norm_nonneg _)
    _ = ‖A i‖ ^ 2 * ‖x‖ := by ring
    _ ≤ ‖piLp2 A‖ ^ 2 * ‖x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hAi 2) (norm_nonneg _)

private lemma norm_svrgFullGrad_le (A : ∀ i : Fin N, X →L[ℝ] Y i) (u : PiLp 2 Y) (x : X) :
    ‖svrgFullGrad A u x‖ ≤ ‖piLp2 A‖ ^ 2 * ‖x‖ + ‖piLp2 A‖ * ‖u‖ := by
  rw [svrgFullGrad_def]
  calc
    ‖(piLp2 A).adjoint (piLp2 A x - u)‖
      ≤ ‖(piLp2 A).adjoint‖ * ‖piLp2 A x - u‖ := (piLp2 A).adjoint.le_opNorm _
    _ = ‖piLp2 A‖ * ‖piLp2 A x - u‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖piLp2 A‖ * (‖piLp2 A x‖ + ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖piLp2 A‖ * (‖piLp2 A‖ * ‖x‖ + ‖u‖) := by gcongr; exact (piLp2 A).le_opNorm x
    _ = ‖piLp2 A‖ ^ 2 * ‖x‖ + ‖piLp2 A‖ * ‖u‖ := by ring

private lemma norm_svrgOuter_zero_init_le (A : ∀ i : Fin N, X →L[ℝ] Y i) (u : PiLp 2 Y) (m : ℕ)
    (γ₀ γ₁ : ℝ) (ω : SamplePath N) :
    ∀ n : ℕ, ‖svrgOuter A u m γ₀ γ₁ 0 n ω‖ ≤ epochDataBound A m γ₀ γ₁ n * ‖u‖
  | 0 => by simp [epochDataBound]
  | n + 1 => by
    have ih := norm_svrgOuter_zero_init_le A u m γ₀ γ₁ ω n
    rw [svrgOuter_succ]
    dsimp only [epochDataBound]
    suffices ∀ k : ℕ, ‖svrgInner A u m γ₀ γ₁ 0 n k ω‖ ≤
        innerIterBound A γ₀ γ₁ (epochDataBound A m γ₀ γ₁ n) k * ‖u‖ from this m
    intro k
    induction k with
    | zero =>
      rw [svrgInner_zero]
      calc
        ‖svrgOuter A u m γ₀ γ₁ 0 n ω - γ₀ • svrgFullGrad A u (svrgOuter A u m γ₀ γ₁ 0 n ω)‖
          ≤ ‖svrgOuter A u m γ₀ γ₁ 0 n ω‖ +
              |γ₀| * ‖svrgFullGrad A u (svrgOuter A u m γ₀ γ₁ 0 n ω)‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖svrgOuter A u m γ₀ γ₁ 0 n ω‖ +
              |γ₀| * (‖piLp2 A‖ ^ 2 * ‖svrgOuter A u m γ₀ γ₁ 0 n ω‖ + ‖piLp2 A‖ * ‖u‖) := by
            gcongr; exact norm_svrgFullGrad_le A u _
        _ = (1 + |γ₀| * ‖piLp2 A‖ ^ 2) * ‖svrgOuter A u m γ₀ γ₁ 0 n ω‖ +
              |γ₀| * ‖piLp2 A‖ * ‖u‖ := by ring
        _ ≤ (1 + |γ₀| * ‖piLp2 A‖ ^ 2) * (epochDataBound A m γ₀ γ₁ n * ‖u‖) +
              |γ₀| * ‖piLp2 A‖ * ‖u‖ := by gcongr
        _ = innerIterBound A γ₀ γ₁ (epochDataBound A m γ₀ γ₁ n) 0 * ‖u‖ := by
            dsimp only [innerIterBound]; ring
    | succ k ihk =>
      rw [svrgInner_succ]
      let xs := svrgOuter A u m γ₀ γ₁ 0 n ω
      let xk := svrgInner A u m γ₀ γ₁ 0 n k ω
      have hstoch : ‖svrgStochGrad A u xs xk (ω (n, k))‖ ≤
          ‖piLp2 A‖ ^ 2 * ‖xk‖ +
            (‖piLp2 A‖ ^ 2 + (N : ℝ)⁻¹ * ‖piLp2 A‖ ^ 2) * ‖xs‖ +
            (N : ℝ)⁻¹ * ‖piLp2 A‖ * ‖u‖ := by
        rw [svrgStochGrad_def]
        have hcomp : ‖(A (ω (n, k))).adjoint (A (ω (n, k)) (xk - xs))‖ ≤
            ‖piLp2 A‖ ^ 2 * (‖xk‖ + ‖xs‖) :=
          (opNorm_comp_le A (ω (n, k)) (xk - xs)).trans
            (mul_le_mul_of_nonneg_left (norm_sub_le xk xs) (sq_nonneg _))
        have hfull : ‖(N : ℝ)⁻¹ • svrgFullGrad A u xs‖ ≤
            (N : ℝ)⁻¹ * (‖piLp2 A‖ ^ 2 * ‖xs‖ + ‖piLp2 A‖ * ‖u‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_svrgFullGrad_le A u xs) (by positivity)
        have hsum := (norm_add_le _ _).trans (add_le_add hcomp hfull)
        linarith
      have hstep : ‖xk - γ₁ • svrgStochGrad A u xs xk (ω (n, k))‖ ≤
          innerLipFactor A γ₁ * ‖xk‖ + innerDataOffset A γ₁ * ‖xs‖ +
            |γ₁| * (N : ℝ)⁻¹ * ‖piLp2 A‖ * ‖u‖ := by
        calc
          ‖xk - γ₁ • svrgStochGrad A u xs xk (ω (n, k))‖
            ≤ ‖xk‖ + |γ₁| * ‖svrgStochGrad A u xs xk (ω (n, k))‖ := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖xk‖ + |γ₁| * (‖piLp2 A‖ ^ 2 * ‖xk‖ +
                (‖piLp2 A‖ ^ 2 + (N : ℝ)⁻¹ * ‖piLp2 A‖ ^ 2) * ‖xs‖ +
                (N : ℝ)⁻¹ * ‖piLp2 A‖ * ‖u‖) := by gcongr
          _ = innerLipFactor A γ₁ * ‖xk‖ + innerDataOffset A γ₁ * ‖xs‖ +
                |γ₁| * (N : ℝ)⁻¹ * ‖piLp2 A‖ * ‖u‖ := by
              dsimp only [innerLipFactor, innerDataOffset]; ring
      calc
        ‖xk - γ₁ • svrgStochGrad A u xs xk (ω (n, k))‖
          ≤ innerLipFactor A γ₁ *
              (innerIterBound A γ₀ γ₁ (epochDataBound A m γ₀ γ₁ n) k * ‖u‖) +
              innerDataOffset A γ₁ * (epochDataBound A m γ₀ γ₁ n * ‖u‖) +
              |γ₁| * (N : ℝ)⁻¹ * ‖piLp2 A‖ * ‖u‖ := by
            refine hstep.trans ?_
            have h1 : 0 ≤ innerLipFactor A γ₁ := by dsimp only [innerLipFactor]; positivity
            have h2 : 0 ≤ innerDataOffset A γ₁ := by dsimp only [innerDataOffset]; positivity
            gcongr
        _ = innerIterBound A γ₀ γ₁ (epochDataBound A m γ₀ γ₁ n) (k + 1) * ‖u‖ := by
            dsimp only [innerIterBound]; ring

/-- Pathwise continuity of `svrgOuter A y m γ₀ γ₁ x₀ n ω` with respect to the data vector `y`
along any fixed sample path `ω`. -/
theorem continuous_svrgOuter_data (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ) (γ₀ γ₁ : ℝ) (x₀ : X)
    (n : ℕ) (ω : SamplePath N) :
    Continuous (fun y : PiLp 2 Y ↦ svrgOuter A y m γ₀ γ₁ x₀ n ω) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let C := epochDataBound A m γ₀ γ₁ n
  have hC : 0 ≤ C := epochDataBound_nonneg A m γ₀ γ₁ n
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun {y'} hy' ↦ ?_⟩
  rw [dist_eq_norm, svrgOuter_sub_svrgOuter, sub_self]
  calc
    ‖svrgOuter A (y' - y) m γ₀ γ₁ 0 n ω‖ ≤ C * ‖y' - y‖ :=
      norm_svrgOuter_zero_init_le A (y' - y) m γ₀ γ₁ ω n
    _ ≤ (C + 1) * ‖y' - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := by
      rw [← dist_eq_norm]
      exact mul_lt_mul_of_pos_left hy' (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Pathwise convergence `svrgOuter A y' m γ₀ γ₁ x₀ n ω → svrgOuter A y m γ₀ γ₁ x₀ n ω` as
`y' → y` along any fixed sample path `ω`. -/
theorem tendsto_svrgOuter_data (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) (n : ℕ) (ω : SamplePath N) :
    Filter.Tendsto (fun y' : PiLp 2 Y ↦ svrgOuter A y' m γ₀ γ₁ x₀ n ω) (nhds y)
      (nhds (svrgOuter A y m γ₀ γ₁ x₀ n ω)) :=
  (continuous_svrgOuter_data A m γ₀ γ₁ x₀ n ω).tendsto y

/-- Mean-square convergence $\mathbb{E}[\|x_n(y') - x_n(y)\|^2] \to 0$ as $y' \to y$ for any fixed
epoch $n \ge 0$. -/
theorem tendsto_expect_norm_svrgOuter_sub_sq [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i)
    (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ) (x₀ : X) (n : ℕ) :
    Filter.Tendsto
      (fun y' : PiLp 2 Y ↦ ∫ ω,
        ‖svrgOuter A y' m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2 ∂sampleMeasure N)
      (nhds y) (nhds 0) := by
  let C := epochDataBound A m γ₀ γ₁ n
  have hC : 0 ≤ C := epochDataBound_nonneg A m γ₀ γ₁ n
  have hzero : Filter.Tendsto (fun y' : PiLp 2 Y ↦ C ^ 2 * ‖y' - y‖ ^ 2) (nhds y) (nhds 0) := by
    have hcont : Continuous (fun y' : PiLp 2 Y ↦ C ^ 2 * ‖y' - y‖ ^ 2) := by fun_prop
    simpa using hcont.tendsto y
  refine squeeze_zero (fun y' ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun y' ↦ ?_) hzero
  have hint : Integrable
      (fun ω ↦ ‖svrgOuter A y' m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2)
      (sampleMeasure N) :=
    DependsOnFinset.integrable
      (((dependsOnFinset_svrgOuter A y' m γ₀ γ₁ x₀ n).comp₂
        (dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n) (· - ·)).comp fun z ↦ ‖z‖ ^ 2)
  calc
    ∫ ω, ‖svrgOuter A y' m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2 ∂sampleMeasure N
      ≤ ∫ _ω, C ^ 2 * ‖y' - y‖ ^ 2 ∂sampleMeasure N := by
        refine integral_mono hint (integrable_const _) fun ω ↦ ?_
        rw [svrgOuter_sub_svrgOuter, sub_self]
        have hb := norm_svrgOuter_zero_init_le A (y' - y) m γ₀ γ₁ ω n
        exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (mul_pow _ _ 2)
    _ = C ^ 2 * ‖y' - y‖ ^ 2 := by simp

end QualitativeStability

section StabilityConst

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Data-stability constant
$C_0 = \frac{\gamma_0^2}{2\gamma_0 - \gamma_0^2 \|A\|^2 - 2 m \gamma_1^2 L / N} +
\frac{m \gamma_1}{2 N (1 - \gamma_1 L)}$ with $L = \max_i \|A_i\|^2$. -/
noncomputable def svrgStabilityConst [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ)
    (γ₀ γ₁ : ℝ) : ℝ :=
  γ₀ ^ 2 / (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 - 2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) +
    (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A))

theorem svrgStabilityConst_def [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ) (γ₀ γ₁ : ℝ) :
    svrgStabilityConst A m γ₀ γ₁ =
      γ₀ ^ 2 /
          (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 - 2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) +
        (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) := by rfl

/-- `svrgStabilityConst A m γ₀ γ₁` is strictly positive whenever `γ₀ > 0`, `γ₁ ≥ 0`, and the
step-size denominators are strictly positive. -/
theorem svrgStabilityConst_pos [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i} {m : ℕ} {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁) (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) :
    0 < svrgStabilityConst A m γ₀ γ₁ := by
  rw [svrgStabilityConst_def]
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 : 0 < γ₀ ^ 2 /
      (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 - 2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) :=
    div_pos (sq_pos_of_pos hγ₀) hL₀
  have h2 : 0 ≤ (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg m) hγ₁) (by positivity)
  linarith

/-- `svrgStabilityConst A m γ₀ γ₁` is nonnegative when `γ₁ ≥ 0` and the step-size denominators are
strictly positive. -/
theorem svrgStabilityConst_nonneg [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i} {m : ℕ} {γ₀ γ₁ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) :
    0 ≤ svrgStabilityConst A m γ₀ γ₁ := by
  rw [svrgStabilityConst_def]
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  exact add_nonneg (div_nonneg (sq_nonneg γ₀) hL₀.le)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg m) hγ₁) (by positivity))

end StabilityConst

section QuantitativeStability

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

private lemma young_linear_le_sq {a c δ r : ℝ} (ha : 0 < a) :
    2 * c * δ * r ≤ a * r ^ 2 + c ^ 2 / a * δ ^ 2 := by
  have hsq : 0 ≤ a ^ 2 * (r - c / a * δ) ^ 2 := by positivity
  have hexp : a * (a * r ^ 2 + c ^ 2 / a * δ ^ 2 - 2 * c * δ * r) =
      a ^ 2 * (r - c / a * δ) ^ 2 := by
    field_simp [ha.ne']
    ring
  nlinarith

private lemma inner_stability_step_ae [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i} {b : PiLp 2 Y}
    {m : ℕ} {δ γ₀ γ₁ : ℝ} (hb : ‖b‖ ≤ δ) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A) (n k : ℕ) :
    (sampleMeasure N)[fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n (k + 1) ω‖ ^ 2 | epochFiltration N m n]
      ≤ᵐ[sampleMeasure N]
      (sampleMeasure N)[fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n k ω‖ ^ 2 | epochFiltration N m n] +
        fun ω ↦ γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
          2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
            ‖piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω) - b‖ ^ 2 := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let u : SamplePath N → X × X :=
    fun ω ↦ (svrgOuter A b m γ₀ γ₁ 0 n ω, svrgInner A b m γ₀ γ₁ 0 n k ω)
  have hu : DependsOnFinset (pastPairs m n k) u :=
    ((dependsOnFinset_svrgOuter A b m γ₀ γ₁ 0 n).mono
      (fun p hp ↦ by simp only [mem_pastPairs] at hp ⊢; omega)).prodMk
      (dependsOnFinset_svrgInner A b m γ₀ γ₁ 0 n k)
  let ψ : X × X → Fin N → ℝ := fun p i ↦ ‖p.2 - γ₁ • svrgStochGrad A b p.1 p.2 i‖ ^ 2
  have hstep_eq : (fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n (k + 1) ω‖ ^ 2) =
      fun ω ↦ ψ (u ω) (ω (n, k)) := by
    ext ω; simp [ψ, u]
  have hcond := DependsOnFinset.condExp_stepFiltration_coord hu ψ
  rw [← hstep_eq] at hcond
  have hpnt (ω : SamplePath N) :
      (N : ℝ)⁻¹ • ∑ i : Fin N, ψ (u ω) i ≤
        ‖svrgInner A b m γ₀ γ₁ 0 n k ω‖ ^ 2 +
          (γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
            2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
              ‖piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω) - b‖ ^ 2) := by
    rw [smul_eq_mul]
    dsimp only [ψ, u]
    have havg := avg_norm_sub_smul_svrgStochGrad_sub_sq_le A b γ₁
      (svrgOuter A b m γ₀ γ₁ 0 n ω) (svrgInner A b m γ₀ γ₁ 0 n k ω) 0
    simp only [sub_zero] at havg
    let rk := piLp2 A (svrgInner A b m γ₀ γ₁ 0 n k ω) - b
    have hinner : -⟪piLp2 A (svrgInner A b m γ₀ γ₁ 0 n k ω), rk⟫_ℝ ≤
        -‖rk‖ ^ 2 + δ * ‖rk‖ := by
      have hdecomp : piLp2 A (svrgInner A b m γ₀ γ₁ 0 n k ω) = rk + b := by
        dsimp only [rk]; abel
      rw [hdecomp, inner_add_left, real_inner_self_eq_norm_sq]
      have hcs : -⟪b, rk⟫_ℝ ≤ ‖b‖ * ‖rk‖ :=
        (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm b rk))
      have hδ : ‖b‖ * ‖rk‖ ≤ δ * ‖rk‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg rk)
      linarith
    have hmul_inner :
        -(2 * γ₁ / (N : ℝ) * ⟪piLp2 A (svrgInner A b m γ₀ γ₁ 0 n k ω), rk⟫_ℝ) ≤
          -(2 * γ₁ / (N : ℝ)) * ‖rk‖ ^ 2 + 2 * (γ₁ / (N : ℝ)) * δ * ‖rk‖ := by
      have hpos : 0 ≤ 2 * γ₁ / (N : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hinner hpos
      have h1L : 2 * γ₁ / (N : ℝ) * -⟪piLp2 A (svrgInner A b m γ₀ γ₁ 0 n k ω), rk⟫_ℝ =
          -(2 * γ₁ / (N : ℝ) * ⟪piLp2 A (svrgInner A b m γ₀ γ₁ 0 n k ω), rk⟫_ℝ) := by ring
      have h1R : 2 * γ₁ / (N : ℝ) * (-‖rk‖ ^ 2 + δ * ‖rk‖) =
          -(2 * γ₁ / (N : ℝ)) * ‖rk‖ ^ 2 + 2 * (γ₁ / (N : ℝ)) * δ * ‖rk‖ := by ring
      linarith
    have hyoung : 2 * (γ₁ / (N : ℝ)) * δ * ‖rk‖ ≤
        (2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) * ‖rk‖ ^ 2 +
          (γ₁ / (N : ℝ)) ^ 2 / (2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) * δ ^ 2 :=
      young_linear_le_sq (by positivity)
    have hsimp_young :
        (γ₁ / (N : ℝ)) ^ 2 / (2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) * δ ^ 2 =
          γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) := by
      field_simp [hN.ne', hγ₁.ne', hL₁.ne']
    have hring_cancel :
        -(2 * γ₁ / (N : ℝ)) * ‖rk‖ ^ 2 +
          (2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) * ‖rk‖ ^ 2 +
          2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖rk‖ ^ 2 = 0 := by ring
    rw [hsimp_young] at hyoung
    dsimp only [rk] at hmul_inner hyoung hring_cancel
    linarith
  have hstep_le :
      (sampleMeasure N)[fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n (k + 1) ω‖ ^ 2 |
        stepFiltration N m n k] ≤ᵐ[sampleMeasure N]
      fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n k ω‖ ^ 2 +
        (γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
          2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
            ‖piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω) - b‖ ^ 2) :=
    hcond.trans_le (Filter.Eventually.of_forall hpnt)
  have hint_lhs : Integrable
      ((sampleMeasure N)[fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n (k + 1) ω‖ ^ 2 |
        stepFiltration N m n k]) (sampleMeasure N) := integrable_condExp
  let rhs_k : SamplePath N → ℝ := fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n k ω‖ ^ 2
  let rhs_snap : SamplePath N → ℝ := fun ω ↦
    γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
      2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω) - b‖ ^ 2
  have hdep_k : DependsOnFinset (pastPairs m n k) rhs_k :=
    (dependsOnFinset_svrgInner A b m γ₀ γ₁ 0 n k).comp fun x ↦ ‖x‖ ^ 2
  have hdep_snap : DependsOnFinset (pastPairs m n 0) rhs_snap :=
    (dependsOnFinset_svrgOuter A b m γ₀ γ₁ 0 n).comp fun x ↦
      γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
        2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A x - b‖ ^ 2
  have htower := condExp_condExp_of_le (f := fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n (k + 1) ω‖ ^ 2)
    (μ := sampleMeasure N) (epochFiltration_le_stepFiltration N m n k)
    (stepFiltration_le N m n k)
  have hmono := condExp_mono (m := epochFiltration N m n) hint_lhs
    ((DependsOnFinset.integrable hdep_k).add (DependsOnFinset.integrable hdep_snap)) hstep_le
  have hadd := condExp_add (DependsOnFinset.integrable hdep_k)
    (DependsOnFinset.integrable hdep_snap) (epochFiltration N m n)
  have hfix := DependsOnFinset.condExp_epochFiltration_eq hdep_snap
  exact htower.symm.trans_le (hmono.trans_eq (hadd.trans (by rw [hfix])))

/-- Epoch-conditional quantitative data-stability bound
$\mathbb{E}[\|x_{n+1}^\delta - x_{n+1}\|^2 \mid \mathcal{F}_n] \le \|x_n^\delta - x_n\|^2 +
C_0 \delta^2$. -/
theorem condExp_norm_svrgOuter_sub_sq_succ_le [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {m : ℕ} {δ γ₀ γ₁ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) (hγ₀ : 0 < γ₀)
    (hγ₁ : 0 < γ₁) (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (x₀ : X) (n : ℕ) :
    (sampleMeasure N)[fun ω ↦
        ‖svrgOuter A yδ m γ₀ γ₁ x₀ (n + 1) ω - svrgOuter A y m γ₀ γ₁ x₀ (n + 1) ω‖ ^ 2 |
        epochFiltration N m n] ≤ᵐ[sampleMeasure N]
      fun ω ↦ ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2 +
        svrgStabilityConst A m γ₀ γ₁ * δ ^ 2 := by
  let b := yδ - y
  have hb : ‖b‖ ≤ δ := hyδ
  have hrew_succ : (fun ω ↦
      ‖svrgOuter A yδ m γ₀ γ₁ x₀ (n + 1) ω - svrgOuter A y m γ₀ γ₁ x₀ (n + 1) ω‖ ^ 2) =
      fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n m ω‖ ^ 2 := by
    ext ω; rw [svrgOuter_sub_svrgOuter, sub_self, svrgOuter_succ]
  have hrew_cur (ω : SamplePath N) :
      ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2 =
        ‖svrgOuter A b m γ₀ γ₁ 0 n ω‖ ^ 2 := by
    rw [svrgOuter_sub_svrgOuter, sub_self]
  rw [hrew_succ]
  simp_rw [hrew_cur]
  have htele : ∀ k : ℕ,
      (sampleMeasure N)[fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n k ω‖ ^ 2 | epochFiltration N m n]
        ≤ᵐ[sampleMeasure N]
        fun ω ↦ ‖svrgInner A b m γ₀ γ₁ 0 n 0 ω‖ ^ 2 +
          (k : ℝ) * (γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
            2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
              ‖piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω) - b‖ ^ 2) := by
    intro k
    induction k with
    | zero =>
      have hfix := DependsOnFinset.condExp_epochFiltration_eq
        ((dependsOnFinset_svrgInner A b m γ₀ γ₁ 0 n 0).comp fun x ↦ ‖x‖ ^ 2)
      rw [hfix]
      exact Filter.Eventually.of_forall fun ω ↦ by simp
    | succ k ih =>
      refine (inner_stability_step_ae hb hγ₁ hL₁ n k).trans ?_
      filter_upwards [ih] with ω hω
      push_cast [Nat.cast_add, Nat.cast_one]
      dsimp only [Pi.add_apply] at hω ⊢
      linarith
  refine (htele m).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [svrgInner_zero]
  have houter := norm_sub_smul_svrgFullGrad_sub_sq_le A b γ₀ (svrgOuter A b m γ₀ γ₁ 0 n ω) 0
  simp only [sub_zero] at houter
  let rn := piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω) - b
  have hinner : -⟪piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω), rn⟫_ℝ ≤ -‖rn‖ ^ 2 + δ * ‖rn‖ := by
    have hdecomp : piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω) = rn + b := by
      dsimp only [rn]; abel
    rw [hdecomp, inner_add_left, real_inner_self_eq_norm_sq]
    have hcs : -⟪b, rn⟫_ℝ ≤ ‖b‖ * ‖rn‖ :=
      (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm b rn))
    have hδ : ‖b‖ * ‖rn‖ ≤ δ * ‖rn‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg rn)
    linarith
  have hmul_outer : -(2 * γ₀ * ⟪piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω), rn⟫_ℝ) ≤
      -(2 * γ₀) * ‖rn‖ ^ 2 + 2 * γ₀ * δ * ‖rn‖ := by
    have h1 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * γ₀)
    linarith
  have hyoung := young_linear_le_sq (c := γ₀) (δ := δ) (r := ‖rn‖) hL₀
  have hring_outer :
      -(2 * γ₀) * ‖rn‖ ^ 2 + γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 * ‖rn‖ ^ 2 +
        (2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) * ‖rn‖ ^ 2 +
        (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
          2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) * ‖rn‖ ^ 2 = 0 := by ring
  have hring_const :
      γ₀ ^ 2 /
          (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
            2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) * δ ^ 2 +
        (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) * δ ^ 2 =
        (γ₀ ^ 2 /
            (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
              2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) +
          (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A))) * δ ^ 2 := by ring
  rw [svrgStabilityConst_def]
  dsimp only [rn] at hmul_outer hyoung hring_outer
  have halg : (m : ℝ) *
      (γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
        2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
          ‖piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω) - b‖ ^ 2) =
      (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) * δ ^ 2 +
        (2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) *
          ‖piLp2 A (svrgOuter A b m γ₀ γ₁ 0 n ω) - b‖ ^ 2 := by ring
  rw [halg]
  linarith

/-- Quantitative data-stability estimate
$\mathbb{E}[\|x_n^\delta - x_n\|^2] \le C_0 n \delta^2$ for all epochs $n \ge 0$ under noisy data
satisfying $\|y^\delta - y\| \le \delta$. -/
theorem expect_norm_svrgOuter_sub_sq_le [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {m : ℕ} {δ γ₀ γ₁ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) (hγ₀ : 0 < γ₀)
    (hγ₁ : 0 < γ₁) (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (x₀ : X) (n : ℕ) :
    ∫ ω, ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2 ∂sampleMeasure N ≤
      svrgStabilityConst A m γ₀ γ₁ * (n : ℝ) * δ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcond := condExp_norm_svrgOuter_sub_sq_succ_le hyδ hγ₀ hγ₁ hL₁ hL₀ x₀ n
    have hint_n : Integrable
        (fun ω ↦ ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2)
        (sampleMeasure N) :=
      DependsOnFinset.integrable
        (((dependsOnFinset_svrgOuter A yδ m γ₀ γ₁ x₀ n).comp₂
          (dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n) (· - ·)).comp fun z ↦ ‖z‖ ^ 2)
    have hint_rhs : Integrable
        (fun ω ↦ ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2 +
          svrgStabilityConst A m γ₀ γ₁ * δ ^ 2) (sampleMeasure N) :=
      hint_n.add (integrable_const _)
    calc
      ∫ ω, ‖svrgOuter A yδ m γ₀ γ₁ x₀ (n + 1) ω -
          svrgOuter A y m γ₀ γ₁ x₀ (n + 1) ω‖ ^ 2 ∂sampleMeasure N
        = ∫ ω, (sampleMeasure N)[fun ω' ↦
            ‖svrgOuter A yδ m γ₀ γ₁ x₀ (n + 1) ω' -
              svrgOuter A y m γ₀ γ₁ x₀ (n + 1) ω'‖ ^ 2 |
            epochFiltration N m n] ω ∂sampleMeasure N :=
          (integral_condExp (epochFiltration_le N m n)).symm
      _ ≤ ∫ ω, (‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2 +
            svrgStabilityConst A m γ₀ γ₁ * δ ^ 2) ∂sampleMeasure N :=
          integral_mono_ae integrable_condExp hint_rhs hcond
      _ = (∫ ω, ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2
            ∂sampleMeasure N) + svrgStabilityConst A m γ₀ γ₁ * δ ^ 2 := by
          rw [integral_add hint_n (integrable_const _), integral_const]
          simp
      _ ≤ svrgStabilityConst A m γ₀ γ₁ * (n : ℝ) * δ ^ 2 +
            svrgStabilityConst A m γ₀ γ₁ * δ ^ 2 := by linarith
      _ = svrgStabilityConst A m γ₀ γ₁ * ((n + 1 : ℕ) : ℝ) * δ ^ 2 := by push_cast; ring

end QuantitativeStability

section StepSizeChoices

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Canonical outer step-size formula $\gamma_0 = \alpha / \|A\|^2$. -/
noncomputable def svrgStepSizeOuter (A : ∀ i : Fin N, X →L[ℝ] Y i) (α : ℝ) : ℝ :=
  α / ‖piLp2 A‖ ^ 2

theorem svrgStepSizeOuter_def (A : ∀ i : Fin N, X →L[ℝ] Y i) (α : ℝ) :
    svrgStepSizeOuter A α = α / ‖piLp2 A‖ ^ 2 := by rfl

/-- Canonical inner step-size formula
$\gamma_1 = \beta \min\{1 / L, \|A\|^{-1} \sqrt{(2 - \alpha) \alpha N / (2 m L)}\}$ with
$L = \max_i \|A_i\|^2$. -/
noncomputable def svrgStepSizeInner [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ)
    (α β : ℝ) : ℝ :=
  β * min (1 / maxSqOpNorm A)
    ((1 / ‖piLp2 A‖) * Real.sqrt ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A)))

theorem svrgStepSizeInner_def [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ) (α β : ℝ) :
    svrgStepSizeInner A m α β =
      β * min (1 / maxSqOpNorm A)
        ((1 / ‖piLp2 A‖) *
          Real.sqrt ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A))) := by rfl

/-- Strict positivity of `svrgStepSizeOuter A α` when `piLp2 A ≠ 0` and `0 < α`. -/
theorem svrgStepSizeOuter_pos {A : ∀ i : Fin N, X →L[ℝ] Y i} {α : ℝ}
    (hA : piLp2 A ≠ 0) (hα₀ : 0 < α) :
    0 < svrgStepSizeOuter A α := by
  rw [svrgStepSizeOuter_def]
  exact div_pos hα₀ (sq_pos_of_pos (norm_pos_iff.mpr hA))

/-- Strict positivity of `svrgStepSizeInner A m α β` when `piLp2 A ≠ 0`, `0 < m`, `0 < α < 2`,
and `0 < β`. -/
theorem svrgStepSizeInner_pos [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i} {m : ℕ} {α β : ℝ}
    (hA : piLp2 A ≠ 0) (hm : 0 < m) (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) :
    0 < svrgStepSizeInner A m α β := by
  rw [svrgStepSizeInner_def]
  have hApos : 0 < ‖piLp2 A‖ := norm_pos_iff.mpr hA
  have hLpos : 0 < maxSqOpNorm A := (maxSqOpNorm_pos_iff A).mpr hA
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2α : 0 < 2 - α := by linarith
  have hrad : 0 < (2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A) := by positivity
  exact mul_pos hβ₀ (lt_min (div_pos one_pos hLpos)
    (mul_pos (div_pos one_pos hApos) (Real.sqrt_pos.mpr hrad)))

/-- First step-size inequality $1 - \gamma_1 L > 0$ for `svrgStepSizeInner A m α β`. -/
theorem one_sub_svrgStepSizeInner_mul_maxSqOpNorm_pos [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {m : ℕ} {α β : ℝ} (hA : piLp2 A ≠ 0) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 < 1 - svrgStepSizeInner A m α β * maxSqOpNorm A := by
  rw [svrgStepSizeInner_def]
  have hLpos : 0 < maxSqOpNorm A := (maxSqOpNorm_pos_iff A).mpr hA
  have hmin : min (1 / maxSqOpNorm A)
      ((1 / ‖piLp2 A‖) *
        Real.sqrt ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A))) ≤
      1 / maxSqOpNorm A := min_le_left _ _
  have hle : β * min (1 / maxSqOpNorm A)
        ((1 / ‖piLp2 A‖) *
          Real.sqrt ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A))) *
        maxSqOpNorm A ≤ β := by
    calc
      β * min (1 / maxSqOpNorm A)
          ((1 / ‖piLp2 A‖) *
            Real.sqrt ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A))) *
          maxSqOpNorm A
        ≤ β * (1 / maxSqOpNorm A) * maxSqOpNorm A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hβ₀.le) hLpos.le
      _ = β := by field_simp [hLpos.ne']
  linarith

/-- Second step-size inequality
$2 \gamma_0 - \gamma_0^2 \|A\|^2 - 2 m \gamma_1^2 L / N > 0$ for `svrgStepSizeOuter A α` and
`svrgStepSizeInner A m α β`. -/
theorem two_mul_svrgStepSizeOuter_sub_pos [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {m : ℕ} {α β : ℝ} (hA : piLp2 A ≠ 0) (hm : 0 < m)
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 < 2 * svrgStepSizeOuter A α - svrgStepSizeOuter A α ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * svrgStepSizeInner A m α β ^ 2 * maxSqOpNorm A / (N : ℝ) := by
  have hApos : 0 < ‖piLp2 A‖ := norm_pos_iff.mpr hA
  have hLpos : 0 < maxSqOpNorm A := (maxSqOpNorm_pos_iff A).mpr hA
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2α : 0 < 2 - α := by linarith
  have hγ₁_pos : 0 < svrgStepSizeInner A m α β := svrgStepSizeInner_pos hA hm hα₀ hα₂ hβ₀
  have hγ₁_le : svrgStepSizeInner A m α β ≤
      β * ((1 / ‖piLp2 A‖) *
        Real.sqrt ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A))) := by
    rw [svrgStepSizeInner_def]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hβ₀.le
  have hrad_nn : 0 ≤ (2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A) := by positivity
  have hγ₁_sq : svrgStepSizeInner A m α β ^ 2 ≤
      β ^ 2 * (1 / ‖piLp2 A‖ ^ 2) *
        ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A)) := by
    calc
      svrgStepSizeInner A m α β ^ 2
        ≤ (β * ((1 / ‖piLp2 A‖) *
            Real.sqrt ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A)))) ^ 2 :=
          pow_le_pow_left₀ hγ₁_pos.le hγ₁_le 2
      _ = β ^ 2 * (1 / ‖piLp2 A‖) ^ 2 *
            Real.sqrt ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A)) ^ 2 := by ring
      _ = β ^ 2 * (1 / ‖piLp2 A‖ ^ 2) *
            ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A)) := by
          rw [Real.sq_sqrt hrad_nn, one_div_pow]
  have hterm_le :
      2 * (m : ℝ) * svrgStepSizeInner A m α β ^ 2 * maxSqOpNorm A / (N : ℝ) ≤
        β ^ 2 * ((2 - α) * α / ‖piLp2 A‖ ^ 2) := by
    calc
      2 * (m : ℝ) * svrgStepSizeInner A m α β ^ 2 * maxSqOpNorm A / (N : ℝ)
        ≤ 2 * (m : ℝ) * (β ^ 2 * (1 / ‖piLp2 A‖ ^ 2) *
            ((2 - α) * α * (N : ℝ) / (2 * (m : ℝ) * maxSqOpNorm A))) *
          maxSqOpNorm A / (N : ℝ) := by gcongr
      _ = β ^ 2 * ((2 - α) * α / ‖piLp2 A‖ ^ 2) := by
          field_simp [hApos.ne', hLpos.ne', hNpos.ne', hmpos.ne']
  have houter_eq :
      2 * svrgStepSizeOuter A α - svrgStepSizeOuter A α ^ 2 * ‖piLp2 A‖ ^ 2 =
        (2 - α) * α / ‖piLp2 A‖ ^ 2 := by
    rw [svrgStepSizeOuter_def]
    field_simp [hApos.ne']
  rw [houter_eq]
  have hβsq : β ^ 2 < 1 := by nlinarith
  have hbase_pos : 0 < (2 - α) * α / ‖piLp2 A‖ ^ 2 := by positivity
  nlinarith

/-- Admissibility of `(svrgStepSizeOuter A α, svrgStepSizeInner A m α β)` for any `piLp2 A ≠ 0`,
`0 < m`, `0 < α < 2`, and `0 < β < 1`. -/
theorem svrgStepSize_spec [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i} {m : ℕ} {α β : ℝ}
    (hA : piLp2 A ≠ 0) (hm : 0 < m) (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 < svrgStepSizeOuter A α ∧
      0 < svrgStepSizeInner A m α β ∧
      0 < 1 - svrgStepSizeInner A m α β * maxSqOpNorm A ∧
      0 < 2 * svrgStepSizeOuter A α - svrgStepSizeOuter A α ^ 2 * ‖piLp2 A‖ ^ 2 -
        2 * (m : ℝ) * svrgStepSizeInner A m α β ^ 2 * maxSqOpNorm A / (N : ℝ) :=
  ⟨svrgStepSizeOuter_pos hA hα₀, svrgStepSizeInner_pos hA hm hα₀ hα₂ hβ₀,
    one_sub_svrgStepSizeInner_mul_maxSqOpNorm_pos hA hβ₀ hβ₁,
    two_mul_svrgStepSizeOuter_sub_pos hA hm hα₀ hα₂ hβ₀ hβ₁⟩

/-- Specialization of `svrgStepSize_spec` to $\alpha = 1$, yielding
$\gamma_0 = 1 / \|A\|^2$ and $\gamma_1 = \beta \min\{1 / L, \|A\|^{-1} \sqrt{N / (2 m L)}\}$ for
$0 < \beta < 1$. -/
theorem svrgStepSize_one_spec [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i} {m : ℕ} {β : ℝ}
    (hA : piLp2 A ≠ 0) (hm : 0 < m) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 < svrgStepSizeOuter A 1 ∧
      0 < svrgStepSizeInner A m 1 β ∧
      0 < 1 - svrgStepSizeInner A m 1 β * maxSqOpNorm A ∧
      0 < 2 * svrgStepSizeOuter A 1 - svrgStepSizeOuter A 1 ^ 2 * ‖piLp2 A‖ ^ 2 -
        2 * (m : ℝ) * svrgStepSizeInner A m 1 β ^ 2 * maxSqOpNorm A / (N : ℝ) :=
  svrgStepSize_spec hA hm zero_lt_one one_lt_two hβ₀ hβ₁

end StepSizeChoices

end Papers.arxiv_2403_12460
