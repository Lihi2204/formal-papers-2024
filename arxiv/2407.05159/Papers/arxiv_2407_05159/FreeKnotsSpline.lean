
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna De Magistris, Valentina De Simone,
   Elvira Romano, Gerardo Toraldo, "Roughness regularization for functional data analysis with
   free knots spline estimation", arXiv:2407.05159, https://arxiv.org/abs/2407.05159, DOI:
   https://doi.org/10.1007/s11222-024-10474-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Papers.arxiv_2407_05159.RoughnessPenalty

/-!
# Free Knots Spline Estimation, Jupp Transformation, Proposition 1, and Gradual Node Addition

This module formalizes Section 3 ("Free knots spline") of De Magistris, De Simone, Romano, and
Toraldo, *Roughness regularization for functional data analysis with free knots spline estimation*
(`arXiv:2407.05159v1`):

1. **Constrained ascending knots and the Jupp transformation (Section 3, p. 4)**:
   strictly ascending interior knot sequences $\boldsymbol{\tau} \in \mathbb{R}^p$ with
   $a = \tau_0 < \tau_1 < \dots < \tau_p < \tau_{p+1} = b$ (`IsStrictlyAscendingKnots`,
   `extendedKnot`, `knotSpacing`), the Jupp transformation $\mathbf{k} = J(\boldsymbol{\tau})$
   defined componentwise by $k_i = \log\frac{\tau_{i+1} - \tau_i}{\tau_i - \tau_{i-1}}$
   (`juppTransform`), its explicit closed-form inverse $J^{-1} : \mathbb{R}^p \to \mathbb{R}^p$
   (`juppInverse`), and the one-to-one equivalence `juppEquiv` between constrained ascending knot
   vectors in $(a, b)^p$ and unconstrained coordinates $\mathbf{k} \in \mathbb{R}^p$.
2. **Free-knot B-spline space of dimension $n_{\mathcal{B}} = p + r$ (Section 3, pp. 4–5)**:
   clamped free-knot sequences `clampedFreeKnotSeq` for spline order $r = d + 1$ and $p$ interior
   knots, free-knot B-spline basis functions `freeKnotBSplineBasis` parameterized by unconstrained
   Jupp coordinates $\mathbf{k} \in \mathbb{R}^p$ via `BSpline.clampedBasis`, partition of unity on
   $[a, b]$, and the parameterized evaluation matrix $\boldsymbol{\Phi}(\mathbf{k})$
   (`freeKnotEvalMatrix`).
3. **Joint optimization problem (Equation 10), coefficient matrix $\mathbf{H}(\mathbf{k})$, and
   Proposition 1 (Section 3, p. 5)**:
   joint objective `freeKnotJointObjective` (Equation 10), reduction to the classic unpenalized
   free-knot spline problem at $\lambda_1 = \lambda_2 = 0$ (Footnote 1), extremal eigenvalues
   `minEigenvalue` ($\sigma_{\min}$) and `maxEigenvalue` ($\sigma_{\max}$) and spectrum
   `eigenvalueSpectrum` ($\sigma(\mathbf{H})$) via `Matrix.IsHermitian.eigenvaluesInc`, the
   two-matrix Weyl inequality chain
   $\sigma_{\min}(\mathbf{A}) + \sigma_{\min}(\mathbf{B}) \le
   \sigma_{\min}(\mathbf{A} + \mathbf{B}) \le \sigma_{\max}(\mathbf{A} + \mathbf{B}) \le
   \sigma_{\max}(\mathbf{A}) + \sigma_{\max}(\mathbf{B})$,
   and **Proposition 1** (`proposition_one_posDef_and_spectrum_subset`): under full row rank of
   $\boldsymbol{\Phi}(\mathbf{k})$, positive semidefinite $\mathbf{R}_1, \mathbf{R}_2$, and
   $\lambda_1, \lambda_2 \ge 0$, $\mathbf{H}(\mathbf{k})$ is symmetric positive definite and
   $\sigma(\mathbf{H}(\mathbf{k})) \subseteq [\sigma^-, \sigma^+]$.
4. **Alternating minimization, reduced knot objective $f_j(\mathbf{k})$ (Equations 11–12), and the
   Gradual Node Addition Algorithm (Section 3, pp. 5–6)**:
   closed-form coefficient update $\hat{\mathbf{C}}(\mathbf{k}) = \mathbf{H}(\mathbf{k})^{-1}
   \boldsymbol{\Phi}(\mathbf{k})\mathbf{Y}$, variable-projection functional
   $f_j(\mathbf{k}) = \|\mathbf{Y} - \boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}}
   \mathbf{H}(\mathbf{k})^{-1}\boldsymbol{\Phi}(\mathbf{k})\mathbf{Y}\|_2^2$ (Equations 11–12),
   sorted knot insertion $\hat{\boldsymbol{\tau}}_{j-1} \cup \{s\}$ (`insertKnot`), Jupp candidate
   set $J_j$, grid minimizer $\tilde{\mathbf{k}}_j$, local refinement step $\hat{\mathbf{k}}_j$,
   and inverse Jupp knot recovery $\hat{\boldsymbol{\tau}}_j = J^{-1}(\hat{\mathbf{k}}_j)$.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2407_05159

/-! ### Section 3.1: Constrained Ascending Knots and the Jupp Bijection -/

section JuppTransformation

variable {p : ℕ}

/-- A knot vector $\boldsymbol{\tau} \in \mathbb{R}^p$ is strictly ascending on $(a, b)$ when
$a < \tau_1 < \tau_2 < \dots < \tau_p < b$ (Section 3, line 256). -/
def IsStrictlyAscendingKnots (a b : ℝ) (τ : Fin p → ℝ) : Prop :=
  (∀ i : Fin p, a < τ i ∧ τ i < b) ∧ StrictMono τ

/-- Extended knot vector $\tilde{\tau}_0, \tilde{\tau}_1, \dots, \tilde{\tau}_{p+1}$ with boundary
knots $\tilde{\tau}_0 = a$, interior knots $\tilde{\tau}_{i+1} = \tau_i$ for
$i \in \mathrm{Fin}\, p$, and $\tilde{\tau}_{p+1} = b$ (Section 3, line 262). -/
def extendedKnot (a b : ℝ) (τ : Fin p → ℝ) (m : Fin (p + 2)) : ℝ :=
  if m.val = 0 then a
  else if h : m.val - 1 < p then τ ⟨m.val - 1, h⟩
  else b

theorem extendedKnot_zero (a b : ℝ) (τ : Fin p → ℝ) {h : 0 < p + 2} :
    extendedKnot a b τ ⟨0, h⟩ = a := by
  simp [extendedKnot]

@[simp]
theorem extendedKnot_succ_castSucc (a b : ℝ) (τ : Fin p → ℝ) (i : Fin p) :
    extendedKnot a b τ ⟨i.val + 1, by omega⟩ = τ i := by
  simp [extendedKnot]

@[simp]
theorem extendedKnot_last (a b : ℝ) (τ : Fin p → ℝ) :
    extendedKnot a b τ ⟨p + 1, by omega⟩ = b := by
  simp [extendedKnot]

/-- Knot spacing $\Delta_m(\boldsymbol{\tau}) = \tilde{\tau}_{m+1} - \tilde{\tau}_m$ for
$m \in \{0, \dots, p\}$. -/
def knotSpacing (a b : ℝ) (τ : Fin p → ℝ) (m : Fin (p + 1)) : ℝ :=
  extendedKnot a b τ m.succ - extendedKnot a b τ m.castSucc

theorem knotSpacing_def (a b : ℝ) (τ : Fin p → ℝ) (m : Fin (p + 1)) :
    knotSpacing a b τ m = extendedKnot a b τ m.succ - extendedKnot a b τ m.castSucc := rfl

/-- If $a < b$ and $\boldsymbol{\tau}$ is strictly ascending on $(a, b)$, then the extended knot
sequence $\tilde{\tau}_0 < \tilde{\tau}_1 < \dots < \tilde{\tau}_{p+1}$ is strictly monotone. -/
theorem strictMono_extendedKnot {a b : ℝ} (hab : a < b) {τ : Fin p → ℝ}
    (hτ : IsStrictlyAscendingKnots a b τ) :
    StrictMono (extendedKnot a b τ) := by
  intro i j hij
  have hij_val : i.val < j.val := hij
  by_cases hi0 : i.val = 0
  · have hi_eq : extendedKnot a b τ i = a := by
      simp [extendedKnot, hi0]
    rw [hi_eq]
    by_cases hj_last : j.val - 1 < p
    · have hj_ne : j.val ≠ 0 := by omega
      have hj_eq : extendedKnot a b τ j = τ ⟨j.val - 1, hj_last⟩ := by
        simp [extendedKnot, hj_ne, hj_last]
      rw [hj_eq]
      exact (hτ.1 ⟨j.val - 1, hj_last⟩).1
    · have hj_ne : j.val ≠ 0 := by omega
      have hj_eq : extendedKnot a b τ j = b := by
        simp [extendedKnot, hj_ne, hj_last]
      rw [hj_eq]
      exact hab
  · have hi_lt : i.val - 1 < p := by omega
    have hi_eq : extendedKnot a b τ i = τ ⟨i.val - 1, hi_lt⟩ := by
      simp [extendedKnot, hi0, hi_lt]
    rw [hi_eq]
    by_cases hj_lt : j.val - 1 < p
    · have hj_ne : j.val ≠ 0 := by omega
      have hj_eq : extendedKnot a b τ j = τ ⟨j.val - 1, hj_lt⟩ := by
        simp [extendedKnot, hj_ne, hj_lt]
      rw [hj_eq]
      exact hτ.2 (show (⟨i.val - 1, hi_lt⟩ : Fin p) < ⟨j.val - 1, hj_lt⟩ by
        simp only [Fin.lt_def]
        omega)
    · have hj_ne : j.val ≠ 0 := by omega
      have hj_eq : extendedKnot a b τ j = b := by
        simp [extendedKnot, hj_ne, hj_lt]
      rw [hj_eq]
      exact (hτ.1 ⟨i.val - 1, hi_lt⟩).2

/-- Every knot spacing $\tilde{\tau}_{m+1} - \tilde{\tau}_m$ is strictly positive when $a < b$ and
$\boldsymbol{\tau}$ is strictly ascending on $(a, b)$. -/
theorem knotSpacing_pos {a b : ℝ} (hab : a < b) {τ : Fin p → ℝ}
    (hτ : IsStrictlyAscendingKnots a b τ) (m : Fin (p + 1)) :
    0 < knotSpacing a b τ m := by
  rw [knotSpacing_def, sub_pos]
  exact strictMono_extendedKnot hab hτ Fin.castSucc_lt_succ

/-- Partial telescoping sum of knot spacings:
$\sum_{r < m} (\tilde{\tau}_{r+1} - \tilde{\tau}_r) = \tilde{\tau}_m - a$. -/
theorem sum_knotSpacing_lt (a b : ℝ) (τ : Fin p → ℝ) (m : Fin (p + 2)) :
    (∑ r : Fin (p + 1) with r.val < m.val, knotSpacing a b τ r) =
      extendedKnot a b τ m - a := by
  rcases m with ⟨m, hm⟩
  induction m with
  | zero =>
    have hemp : ({r : Fin (p + 1) | r.val < 0} : Finset (Fin (p + 1))) = ∅ := by
      ext r
      simp
    rw [hemp, Finset.sum_empty, extendedKnot_zero, sub_self]
  | succ m ih =>
    have hm_lt : m < p + 1 := by omega
    have hsplit : ({r : Fin (p + 1) | r.val < m + 1} : Finset (Fin (p + 1))) =
        insert ⟨m, hm_lt⟩ ({r : Fin (p + 1) | r.val < m} : Finset (Fin (p + 1))) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m, hm_lt⟩ : Fin (p + 1)) ∉
        ({r : Fin (p + 1) | r.val < m} : Finset (Fin (p + 1))) := by
      simp
    rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
    dsimp [knotSpacing, Fin.succ, Fin.castSucc]
    ring

/-- Full telescoping sum of knot spacings:
$\sum_{m=0}^p (\tilde{\tau}_{m+1} - \tilde{\tau}_m) = b - a$. -/
theorem sum_knotSpacing_univ (a b : ℝ) (τ : Fin p → ℝ) :
    (∑ m : Fin (p + 1), knotSpacing a b τ m) = b - a := by
  have huniv : (Finset.univ : Finset (Fin (p + 1))) =
      ({r : Fin (p + 1) | r.val < p + 1} : Finset (Fin (p + 1))) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    exact r.isLt
  rw [huniv]
  simpa [extendedKnot_last] using sum_knotSpacing_lt a b τ ⟨p + 1, by omega⟩

/-- The **Jupp transformation** $\mathbf{k} = J(\boldsymbol{\tau}) \in \mathbb{R}^p$
(Section 3, line 260, citing Jupp 1978):
$k_i = \log \frac{\tau_{i+1} - \tau_i}{\tau_i - \tau_{i-1}}$ for $i = 1, \dots, p$,
with $\tau_0 = a$ and $\tau_{p+1} = b$. -/
noncomputable def juppTransform (a b : ℝ) (τ : Fin p → ℝ) (i : Fin p) : ℝ :=
  Real.log (knotSpacing a b τ i.succ / knotSpacing a b τ i.castSucc)

theorem juppTransform_def (a b : ℝ) (τ : Fin p → ℝ) (i : Fin p) :
    juppTransform a b τ i =
      Real.log (knotSpacing a b τ i.succ / knotSpacing a b τ i.castSucc) := rfl

/-- Unnormalized spacing weight $w_m(\mathbf{k}) = \exp\left(\sum_{j < m} k_j\right) > 0$ for the
inverse Jupp transformation at interval index $m \in \{0, \dots, p\}$. -/
noncomputable def juppWeight (k : Fin p → ℝ) (m : Fin (p + 1)) : ℝ :=
  Real.exp (∑ j : Fin p with j.val < m.val, k j)

theorem juppWeight_zero (k : Fin p → ℝ) {h : 0 < p + 1} :
    juppWeight k ⟨0, h⟩ = 1 := by
  simp [juppWeight]

theorem juppWeight_pos (k : Fin p → ℝ) (m : Fin (p + 1)) :
    0 < juppWeight k m :=
  Real.exp_pos _

/-- Adjacent weight ratio recurrence: $w_{i+1}(\mathbf{k}) = w_i(\mathbf{k}) \exp(k_i)$. -/
theorem juppWeight_succ (k : Fin p → ℝ) (i : Fin p) :
    juppWeight k i.succ = juppWeight k i.castSucc * Real.exp (k i) := by
  unfold juppWeight
  have hsplit : ({j : Fin p | j.val < (i.succ).val} : Finset (Fin p)) =
      insert i ({j : Fin p | j.val < (i.castSucc).val} : Finset (Fin p)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    omega
  have hnot : i ∉ ({j : Fin p | j.val < (i.castSucc).val} : Finset (Fin p)) := by
    simp
  rw [hsplit, Finset.sum_insert hnot, add_comm, Real.exp_add]

/-- Total Jupp normalizing weight $W(\mathbf{k}) = \sum_{m=0}^p w_m(\mathbf{k}) > 0$. -/
noncomputable def juppWeightSum (k : Fin p → ℝ) : ℝ :=
  ∑ m : Fin (p + 1), juppWeight k m

theorem juppWeightSum_def (k : Fin p → ℝ) :
    juppWeightSum k = ∑ m : Fin (p + 1), juppWeight k m := rfl

theorem juppWeightSum_pos (k : Fin p → ℝ) :
    0 < juppWeightSum k :=
  Finset.sum_pos (fun m _ ↦ juppWeight_pos k m) Finset.univ_nonempty

/-- The **inverse Jupp transformation** $J^{-1} : \mathbb{R}^p \to \mathbb{R}^p$ mapping an
unconstrained coordinate vector $\mathbf{k} \in \mathbb{R}^p$ to the interior knot sequence
$\boldsymbol{\tau} = J^{-1}(\mathbf{k})$ in $(a, b)^p$ (Section 3, lines 262 & 340):
$\tau_i = a + (b - a) \frac{\sum_{m \le i} w_m(\mathbf{k})}{\sum_{m=0}^p w_m(\mathbf{k})}$. -/
noncomputable def juppInverse (a b : ℝ) (k : Fin p → ℝ) (i : Fin p) : ℝ :=
  a + (b - a) * (∑ m : Fin (p + 1) with m.val ≤ i.val, juppWeight k m) / juppWeightSum k

theorem juppInverse_def (a b : ℝ) (k : Fin p → ℝ) (i : Fin p) :
    juppInverse a b k i =
      a + (b - a) * (∑ m : Fin (p + 1) with m.val ≤ i.val, juppWeight k m) / juppWeightSum k :=
  rfl

/-- Uniform formula for the extended knots of $\boldsymbol{\tau} = J^{-1}(\mathbf{k})$ at every
index $m \in \{0, \dots, p + 1\}$. -/
theorem extendedKnot_juppInverse (a b : ℝ) (k : Fin p → ℝ) (m : Fin (p + 2)) :
    extendedKnot a b (juppInverse a b k) m =
      a + (b - a) * (∑ r : Fin (p + 1) with r.val < m.val, juppWeight k r) / juppWeightSum k := by
  by_cases hm0 : m.val = 0
  · simp [extendedKnot, hm0]
  · by_cases hmp : m.val - 1 < p
    · have hset : ({r : Fin (p + 1) | r.val < m.val} : Finset (Fin (p + 1))) =
          ({r : Fin (p + 1) | r.val ≤ m.val - 1} : Finset (Fin (p + 1))) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      simp [extendedKnot, hm0, hmp, juppInverse_def, hset]
    · have hm_eq : m.val = p + 1 := by omega
      have huniv : ({r : Fin (p + 1) | r.val < m.val} : Finset (Fin (p + 1))) = Finset.univ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm_eq, iff_true]
        exact r.isLt
      have hW : juppWeightSum k ≠ 0 := (juppWeightSum_pos k).ne'
      have hleft : extendedKnot a b (juppInverse a b k) m = b := by
        simp [extendedKnot, hm0, hmp]
      rw [hleft, huniv, ← juppWeightSum_def, mul_div_cancel_right₀ _ hW]
      ring

/-- Exact spacing identity for the inverse Jupp transformation:
$\Delta_m(J^{-1}(\mathbf{k})) = (b - a) \frac{w_m(\mathbf{k})}{W(\mathbf{k})}$. -/
theorem knotSpacing_juppInverse (a b : ℝ) (k : Fin p → ℝ) (m : Fin (p + 1)) :
    knotSpacing a b (juppInverse a b k) m =
      (b - a) * juppWeight k m / juppWeightSum k := by
  rw [knotSpacing_def, extendedKnot_juppInverse, extendedKnot_juppInverse]
  have hsplit : ({r : Fin (p + 1) | r.val < (m.succ).val} : Finset (Fin (p + 1))) =
      insert m ({r : Fin (p + 1) | r.val < (m.castSucc).val} : Finset (Fin (p + 1))) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    omega
  have hnot : m ∉ ({r : Fin (p + 1) | r.val < (m.castSucc).val} : Finset (Fin (p + 1))) := by
    simp
  rw [hsplit, Finset.sum_insert hnot]
  ring

/-- For $a < b$, the inverse Jupp transformation maps every unconstrained vector
$\mathbf{k} \in \mathbb{R}^p$ to a strictly ascending knot sequence in $(a, b)^p$. -/
theorem juppInverse_isStrictlyAscendingKnots {a b : ℝ} (hab : a < b) (k : Fin p → ℝ) :
    IsStrictlyAscendingKnots a b (juppInverse a b k) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hspacing : ∀ m : Fin (p + 1), 0 < knotSpacing a b (juppInverse a b k) m := fun m ↦ by
    rw [knotSpacing_juppInverse]
    exact div_pos (mul_pos hba (juppWeight_pos k m)) (juppWeightSum_pos k)
  have hmono_ext : StrictMono (extendedKnot a b (juppInverse a b k)) := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    have hsub : ({r : Fin (p + 1) | r.val < i.val} : Finset (Fin (p + 1))) ⊂
        ({r : Fin (p + 1) | r.val < j.val} : Finset (Fin (p + 1))) := by
      refine Finset.ssubset_iff_of_subset (fun r hr ↦ ?_) |>.mpr
        ⟨⟨i.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        omega
      · simp [hij_val]
      · simp
    have hlt_sum : (∑ r : Fin (p + 1) with r.val < i.val,
        knotSpacing a b (juppInverse a b k) r) <
        ∑ r : Fin (p + 1) with r.val < j.val,
          knotSpacing a b (juppInverse a b k) r :=
      Finset.sum_lt_sum_of_subset hsub.subset (Finset.exists_of_ssubset hsub).choose_spec.1
        (Finset.exists_of_ssubset hsub).choose_spec.2
        (hspacing _) (fun r _ _ ↦ (hspacing r).le)
    rw [sum_knotSpacing_lt, sum_knotSpacing_lt] at hlt_sum
    linarith
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · have hlt := hmono_ext (show (⟨0, by omega⟩ : Fin (p + 2)) < ⟨i.val + 1, by omega⟩ by
      simp [Fin.lt_def])
    simpa only [extendedKnot_zero, extendedKnot_succ_castSucc] using hlt
  · have hlt := hmono_ext (show (⟨i.val + 1, by omega⟩ : Fin (p + 2)) < ⟨p + 1, by omega⟩ by
      simp [Fin.lt_def])
    simpa only [extendedKnot_succ_castSucc, extendedKnot_last] using hlt
  · have hlt := hmono_ext (show (⟨i.val + 1, by omega⟩ : Fin (p + 2)) < ⟨j.val + 1, by omega⟩ by
      simp only [Fin.lt_def]
      exact Nat.add_lt_add_right hij 1)
    simpa only [extendedKnot_succ_castSucc] using hlt

/-- **Right inverse property of the Jupp transformation**: for $a < b$ and every unconstrained
$\mathbf{k} \in \mathbb{R}^p$, $J(J^{-1}(\mathbf{k})) = \mathbf{k}$. -/
@[simp]
theorem juppTransform_juppInverse {a b : ℝ} (hab : a < b) (k : Fin p → ℝ) :
    juppTransform a b (juppInverse a b k) = k := by
  ext i
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hW : juppWeightSum k ≠ 0 := (juppWeightSum_pos k).ne'
  have hw : juppWeight k i.castSucc ≠ 0 := (juppWeight_pos k i.castSucc).ne'
  rw [juppTransform_def, knotSpacing_juppInverse, knotSpacing_juppInverse, juppWeight_succ]
  have hdiv : ((b - a) * (juppWeight k i.castSucc * Real.exp (k i)) / juppWeightSum k) /
      ((b - a) * juppWeight k i.castSucc / juppWeightSum k) = Real.exp (k i) := by
    field_simp [hba, hW, hw]
  rw [hdiv, Real.log_exp]

/-- Under $a < b$ and `IsStrictlyAscendingKnots a b τ`, the $m$-th Jupp weight of
$J(\boldsymbol{\tau})$ equals the spacing ratio
$\frac{\Delta_m(\boldsymbol{\tau})}{\Delta_0(\boldsymbol{\tau})}$. -/
theorem juppWeight_juppTransform {a b : ℝ} (hab : a < b) {τ : Fin p → ℝ}
    (hτ : IsStrictlyAscendingKnots a b τ) (m : Fin (p + 1)) :
    juppWeight (juppTransform a b τ) m =
      knotSpacing a b τ m / knotSpacing a b τ ⟨0, Nat.zero_lt_succ p⟩ := by
  rcases m with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : (knotSpacing a b τ ⟨0, Nat.zero_lt_succ p⟩) ≠ 0 :=
      (knotSpacing_pos hab hτ ⟨0, Nat.zero_lt_succ p⟩).ne'
    simpa only [juppWeight_zero] using (div_self h0).symm
  | succ m ih =>
    have hm_p : m < p := by omega
    have hstep := juppWeight_succ (juppTransform a b τ) ⟨m, hm_p⟩
    have hcast : (⟨m, hm_p⟩ : Fin p).castSucc = ⟨m, by omega⟩ := rfl
    have hsucc : (⟨m, hm_p⟩ : Fin p).succ = ⟨m + 1, hm⟩ := rfl
    rw [hsucc, hcast] at hstep
    rw [hstep, ih (by omega), juppTransform_def, hsucc, hcast,
      Real.exp_log (div_pos (knotSpacing_pos hab hτ ⟨m + 1, hm⟩)
        (knotSpacing_pos hab hτ ⟨m, by omega⟩))]
    have hpos : knotSpacing a b τ ⟨m, by omega⟩ ≠ 0 :=
      (knotSpacing_pos hab hτ ⟨m, by omega⟩).ne'
    have h0 : knotSpacing a b τ ⟨0, Nat.zero_lt_succ p⟩ ≠ 0 :=
      (knotSpacing_pos hab hτ ⟨0, Nat.zero_lt_succ p⟩).ne'
    field_simp [hpos, h0]

/-- **Left inverse property of the Jupp transformation**: for $a < b$ and any strictly ascending
knot vector $\boldsymbol{\tau} \in (a, b)^p$, $J^{-1}(J(\boldsymbol{\tau})) = \boldsymbol{\tau}$. -/
@[simp]
theorem juppInverse_juppTransform {a b : ℝ} (hab : a < b) {τ : Fin p → ℝ}
    (hτ : IsStrictlyAscendingKnots a b τ) :
    juppInverse a b (juppTransform a b τ) = τ := by
  ext i
  have h0 : knotSpacing a b τ ⟨0, Nat.zero_lt_succ p⟩ ≠ 0 :=
    (knotSpacing_pos hab hτ ⟨0, Nat.zero_lt_succ p⟩).ne'
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hW : juppWeightSum (juppTransform a b τ) =
      (b - a) / knotSpacing a b τ ⟨0, Nat.zero_lt_succ p⟩ := by
    unfold juppWeightSum
    simp_rw [juppWeight_juppTransform hab hτ, ← Finset.sum_div, sum_knotSpacing_univ]
  have hnum : (∑ m : Fin (p + 1) with m.val ≤ i.val, juppWeight (juppTransform a b τ) m) =
      (τ i - a) / knotSpacing a b τ ⟨0, Nat.zero_lt_succ p⟩ := by
    have hset : ({m : Fin (p + 1) | m.val ≤ i.val} : Finset (Fin (p + 1))) =
        ({m : Fin (p + 1) | m.val < i.val + 1} : Finset (Fin (p + 1))) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hset]
    simp_rw [juppWeight_juppTransform hab hτ, ← Finset.sum_div]
    have hlt := sum_knotSpacing_lt a b τ ⟨i.val + 1, by omega⟩
    simpa only [extendedKnot_succ_castSucc] using
      congrArg (fun x ↦ x / knotSpacing a b τ ⟨0, Nat.zero_lt_succ p⟩) hlt
  rw [juppInverse_def, hW, hnum]
  field_simp [h0, hba]
  ring

/-- **Jupp's one-to-one bijection** (`Equiv`) between constrained strictly ascending knot vectors
$\boldsymbol{\tau} \in (a, b)^p$ and unconstrained real vectors $\mathbf{k} \in \mathbb{R}^p$
(Section 3, line 262). -/
noncomputable def juppEquiv {a b : ℝ} (hab : a < b) (p : ℕ) :
    {τ : Fin p → ℝ // IsStrictlyAscendingKnots a b τ} ≃ (Fin p → ℝ) where
  toFun τ := juppTransform a b τ.1
  invFun k := ⟨juppInverse a b k, juppInverse_isStrictlyAscendingKnots hab k⟩
  left_inv τ := Subtype.ext (juppInverse_juppTransform hab τ.2)
  right_inv k := juppTransform_juppInverse hab k

@[simp]
theorem juppEquiv_apply {a b : ℝ} (hab : a < b)
    (τ : {τ : Fin p → ℝ // IsStrictlyAscendingKnots a b τ}) :
    juppEquiv hab p τ = juppTransform a b τ.1 := rfl

@[simp]
theorem juppEquiv_symm_apply {a b : ℝ} (hab : a < b) (k : Fin p → ℝ) :
    ((juppEquiv hab p).symm k).1 = juppInverse a b k := rfl

end JuppTransformation

/-! ### Section 3.2: Clamped Free-Knot B-Spline Basis of Dimension $n_{\mathcal{B}} = p + r$ -/

section FreeKnotBSplineBasis

variable {p h : ℕ}

/-- Clamped knot sequence on $[a, b]$ for B-splines of degree $d$ (order $r = d + 1$) with $p$
interior knots $\boldsymbol{\tau} \in \mathbb{R}^p$: repeats $a$ for indices $j \le d$, places the
$p$ interior knots $\tau_0, \dots, \tau_{p-1}$ at indices $d + 1 \le j \le d + p$, and repeats $b$
for indices $j \ge d + p + 1$. -/
def clampedFreeKnotSeq (d : ℕ) (a b : ℝ) (τ : Fin p → ℝ) (j : ℕ) : ℝ :=
  if j ≤ d then a
  else if h : j - (d + 1) < p then τ ⟨j - (d + 1), h⟩
  else b

@[simp]
theorem clampedFreeKnotSeq_of_le (d : ℕ) (a b : ℝ) (τ : Fin p → ℝ) {j : ℕ} (hj : j ≤ d) :
    clampedFreeKnotSeq d a b τ j = a := by
  simp [clampedFreeKnotSeq, hj]

@[simp]
theorem clampedFreeKnotSeq_of_ge (d : ℕ) (a b : ℝ) (τ : Fin p → ℝ) {j : ℕ}
    (hj : p + d + 1 ≤ j) :
    clampedFreeKnotSeq d a b τ j = b := by
  have h1 : ¬ (j ≤ d) := by omega
  have h2 : ¬ (j - (d + 1) < p) := by omega
  simp [clampedFreeKnotSeq, h1, h2]

/-- If $a < b$ and $\boldsymbol{\tau}$ is strictly ascending on $(a, b)$, then the clamped knot
sequence `clampedFreeKnotSeq d a b τ` is monotone nondecreasing. -/
theorem monotone_clampedFreeKnotSeq (d : ℕ) {a b : ℝ} (hab : a < b) {τ : Fin p → ℝ}
    (hτ : IsStrictlyAscendingKnots a b τ) :
    Monotone (clampedFreeKnotSeq d a b τ) := by
  intro i j hij
  by_cases hi1 : i ≤ d
  · rw [clampedFreeKnotSeq_of_le d a b τ hi1]
    by_cases hj1 : j ≤ d
    · rw [clampedFreeKnotSeq_of_le d a b τ hj1]
    · by_cases hj2 : j - (d + 1) < p
      · simp only [clampedFreeKnotSeq, hj1, hj2, ↓reduceDIte, ↓reduceIte]
        exact (hτ.1 ⟨j - (d + 1), hj2⟩).1.le
      · simp only [clampedFreeKnotSeq, hj1, hj2, ↓reduceDIte, ↓reduceIte]
        exact hab.le
  · by_cases hi2 : i - (d + 1) < p
    · have hj1 : ¬ (j ≤ d) := by omega
      simp only [clampedFreeKnotSeq, hi1, hi2, hj1, ↓reduceDIte, ↓reduceIte]
      by_cases hj2 : j - (d + 1) < p
      · simp only [hj2, ↓reduceDIte]
        rcases eq_or_lt_of_le (show i - (d + 1) ≤ j - (d + 1) by omega) with heq | hlt
        · have hfin : (⟨i - (d + 1), hi2⟩ : Fin p) = ⟨j - (d + 1), hj2⟩ := Fin.ext heq
          rw [hfin]
        · exact (hτ.2 hlt).le
      · simp only [hj2, ↓reduceDIte]
        exact (hτ.1 ⟨i - (d + 1), hi2⟩).2.le
    · have hj_ge : p + d + 1 ≤ j := by omega
      have hi_ge : p + d + 1 ≤ i := by omega
      rw [clampedFreeKnotSeq_of_ge d a b τ hi_ge, clampedFreeKnotSeq_of_ge d a b τ hj_ge]

/-- Free-knot B-spline basis function $\phi_m(t, \mathbf{k})$ of degree $d$ (order $r = d + 1$,
spline space dimension $n_{\mathcal{B}} = p + (d + 1) = p + r$; Section 3, lines 263–267)
corresponding to unconstrained Jupp knot coordinates $\mathbf{k} \in \mathbb{R}^p$. -/
noncomputable def freeKnotBSplineBasis (d : ℕ) (a b : ℝ) (k : Fin p → ℝ)
    (m : Fin (p + d + 1)) (t : ℝ) : ℝ :=
  BSpline.clampedBasis (clampedFreeKnotSeq d a b (juppInverse a b k)) d (p + d) m.val t

/-- Partition of unity for the $n_{\mathcal{B}} = p + d + 1$ free-knot B-spline basis functions on
$[a, b]$ for every unconstrained Jupp knot vector $\mathbf{k} \in \mathbb{R}^p$. -/
theorem sum_freeKnotBSplineBasis_eq_one (d : ℕ) {a b : ℝ} (hab : a < b)
    (k : Fin p → ℝ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∑ m : Fin (p + d + 1), freeKnotBSplineBasis d a b k m t = 1 := by
  have hτ := juppInverse_isStrictlyAscendingKnots hab k
  have hmono := monotone_clampedFreeKnotSeq d hab hτ
  have hleft : clampedFreeKnotSeq d a b (juppInverse a b k) d = a :=
    clampedFreeKnotSeq_of_le d a b _ le_rfl
  have hright : clampedFreeKnotSeq d a b (juppInverse a b k) (p + d + 1) = b :=
    clampedFreeKnotSeq_of_ge d a b _ le_rfl
  have hlt : clampedFreeKnotSeq d a b (juppInverse a b k) d <
      clampedFreeKnotSeq d a b (juppInverse a b k) (p + d + 1) := by
    rwa [hleft, hright]
  have ht' : t ∈ Set.Icc (clampedFreeKnotSeq d a b (juppInverse a b k) d)
      (clampedFreeKnotSeq d a b (juppInverse a b k) (p + d + 1)) := by
    rwa [hleft, hright]
  exact BSpline.sum_clampedBasis_fin_eq_one hmono (Nat.le_add_left d p) hlt ht'

/-- Parameterized B-spline evaluation matrix
$\boldsymbol{\Phi}(\mathbf{k}) \in \mathbb{R}^{(p + d + 1) \times h}$ at observation points
$t_1, \dots, t_h$ (Section 3, line 266). -/
noncomputable def freeKnotEvalMatrix (d : ℕ) (a b : ℝ) (t : Fin h → ℝ) (k : Fin p → ℝ) :
    Matrix (Fin (p + d + 1)) (Fin h) ℝ :=
  basisEvalMatrix (freeKnotBSplineBasis d a b k) t

end FreeKnotBSplineBasis

/-! ### Section 3.3: Joint Problem (Equation 10), $\mathbf{H}(\mathbf{k})$, and Proposition 1 -/

section PropositionOne

variable {p n_B h n : ℕ}

/-- Joint free-knot double-penalized least-squares objective (Equation 10, `\label{P1}`):
$\|\mathbf{Y} - \boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}} \mathbf{C}\|_2^2 +
  \lambda_1 \mathrm{tr}(\mathbf{C}^{\mathsf{T}} \mathbf{R}_1(\mathbf{k}) \mathbf{C}) +
  \lambda_2 \mathrm{tr}(\mathbf{C}^{\mathsf{T}} \mathbf{R}_2(\mathbf{k}) \mathbf{C})$. -/
def freeKnotJointObjective (Φ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ)
    (R₁ R₂ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ) (k : Fin p → ℝ) : ℝ :=
  doublePenalizedObjective (Φ k) Y (R₁ k) (R₂ k) lam₁ lam₂ C

/-- Footnote 1 (Section 3, p. 5): for $\lambda_1 = \lambda_2 = 0$, Equation (10) reduces to the
classic unpenalized free-knot spline problem. -/
@[simp]
theorem freeKnotJointObjective_zero_penalties
    (Φ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ)
    (R₁ R₂ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (C : Matrix (Fin n_B) (Fin n) ℝ) (k : Fin p → ℝ) :
    freeKnotJointObjective Φ Y R₁ R₂ 0 0 C k = leastSquaresObjective (Φ k) Y C :=
  doublePenalizedObjective_zero_penalties (Φ k) Y (R₁ k) (R₂ k) C

/-- Parameterized normal-equation coefficient matrix (Section 3, line 280):
$\mathbf{H}(\mathbf{k}) = \boldsymbol{\Phi}(\mathbf{k})\boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1(\mathbf{k}) + \lambda_2 \mathbf{R}_2(\mathbf{k})$. -/
def freeKnotSystemMatrix (Φ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (k : Fin p → ℝ) : Matrix (Fin n_B) (Fin n_B) ℝ :=
  doublePenalizedSystemMatrix (Φ k) (R₁ k) (R₂ k) lam₁ lam₂

theorem freeKnotSystemMatrix_def (Φ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (k : Fin p → ℝ) :
    freeKnotSystemMatrix Φ R₁ R₂ lam₁ lam₂ k =
      (Φ k) * (Φ k)ᵀ + lam₁ • R₁ k + lam₂ • R₂ k := rfl

/-- Smallest eigenvalue $\sigma_{\min}(\mathbf{A})$ of a symmetric matrix
$\mathbf{A} \in \mathbb{R}^{n_{\mathcal{B}} \times n_{\mathcal{B}}}$ (`0 < n_B`), defined as the
first ascending eigenvalue `hA.eigenvaluesInc ⟨0, _⟩`. -/
noncomputable def minEigenvalue [NeZero n_B] {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  hA.eigenvaluesInc ⟨0, by simp [NeZero.pos n_B]⟩

theorem minEigenvalue_def [NeZero n_B] {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) :
    minEigenvalue hA = hA.eigenvaluesInc ⟨0, by simp [NeZero.pos n_B]⟩ := rfl

/-- Largest eigenvalue $\sigma_{\max}(\mathbf{A})$ of a symmetric matrix
$\mathbf{A} \in \mathbb{R}^{n_{\mathcal{B}} \times n_{\mathcal{B}}}$ (`0 < n_B`), defined as the
last ascending eigenvalue `hA.eigenvaluesInc ⟨n_B - 1, _⟩`. -/
noncomputable def maxEigenvalue [NeZero n_B] {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  hA.eigenvaluesInc ⟨Fintype.card (Fin n_B) - 1,
    Nat.sub_lt (by simp [NeZero.pos n_B]) zero_lt_one⟩

theorem maxEigenvalue_def [NeZero n_B] {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) :
    maxEigenvalue hA =
      hA.eigenvaluesInc ⟨Fintype.card (Fin n_B) - 1,
        Nat.sub_lt (by simp [NeZero.pos n_B]) zero_lt_one⟩ := rfl

/-- Spectrum $\sigma(\mathbf{A}) \subseteq \mathbb{R}$ (set of eigenvalues) of a symmetric matrix
$\mathbf{A} \in \mathbb{R}^{n_{\mathcal{B}} \times n_{\mathcal{B}}}$. -/
noncomputable def eigenvalueSpectrum {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) : Set ℝ :=
  Set.range hA.eigenvaluesInc

theorem minEigenvalue_le_eigenvaluesInc [NeZero n_B] {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin n_B))) :
    minEigenvalue hA ≤ hA.eigenvaluesInc i :=
  hA.eigenvaluesInc_mono (Fin.zero_le i)

theorem eigenvaluesInc_le_maxEigenvalue [NeZero n_B] {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin n_B))) :
    hA.eigenvaluesInc i ≤ maxEigenvalue hA :=
  hA.eigenvaluesInc_mono (by
    simp only [Fin.le_def]
    have hi := i.isLt
    omega)

theorem minEigenvalue_le_maxEigenvalue [NeZero n_B] {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) :
    minEigenvalue hA ≤ maxEigenvalue hA :=
  minEigenvalue_le_eigenvaluesInc hA _

/-- Every eigenvalue of a symmetric matrix $\mathbf{A}$ lies in
$[\sigma_{\min}(\mathbf{A}), \sigma_{\max}(\mathbf{A})]$. -/
theorem eigenvalueSpectrum_subset_Icc [NeZero n_B] {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) :
    eigenvalueSpectrum hA ⊆ Set.Icc (minEigenvalue hA) (maxEigenvalue hA) := by
  rintro x ⟨i, rfl⟩
  exact ⟨minEigenvalue_le_eigenvaluesInc hA i, eigenvaluesInc_le_maxEigenvalue hA i⟩

/-- For $c \ge 0$, $\sigma_{\min}(c \mathbf{A}) = c\, \sigma_{\min}(\mathbf{A})$. -/
theorem minEigenvalue_smul_of_nonneg [NeZero n_B] {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hC : (c • A).IsHermitian) :
    minEigenvalue hC = c * minEigenvalue hA :=
  hA.eigenvaluesInc_smul_real_of_nonneg hc hC _

/-- For $c \ge 0$, $\sigma_{\max}(c \mathbf{A}) = c\, \sigma_{\max}(\mathbf{A})$. -/
theorem maxEigenvalue_smul_of_nonneg [NeZero n_B] {A : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hC : (c • A).IsHermitian) :
    maxEigenvalue hC = c * maxEigenvalue hA :=
  hA.eigenvaluesInc_smul_real_of_nonneg hc hC _

/-- **Two-matrix Weyl eigenvalue inequality chain** used in the proof of Proposition 1
(Section 3, lines 288–293): for real symmetric matrices $\mathbf{A}$ and $\mathbf{B}$,
$\sigma_{\min}(\mathbf{A}) + \sigma_{\min}(\mathbf{B}) \le
  \sigma_{\min}(\mathbf{A} + \mathbf{B}) \le \sigma_{\max}(\mathbf{A} + \mathbf{B}) \le
  \sigma_{\max}(\mathbf{A}) + \sigma_{\max}(\mathbf{B})$. -/
theorem weyl_min_max_add_chain [NeZero n_B] {A B : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A + B).IsHermitian) :
    minEigenvalue hA + minEigenvalue hB ≤ minEigenvalue hAB ∧
      minEigenvalue hAB ≤ maxEigenvalue hAB ∧
      maxEigenvalue hAB ≤ maxEigenvalue hA + maxEigenvalue hB :=
  ⟨hA.add_eigenvaluesInc_zero_le hB hAB (by simp [NeZero.pos n_B]),
    minEigenvalue_le_maxEigenvalue hAB,
    hA.eigenvaluesInc_last_add_le hB hAB (by simp [NeZero.pos n_B])⟩

/-- Lower spectral bound $\sigma^-$ of Proposition 1 (Section 3, line 285):
$\sigma^- = \sigma_{\min}(\boldsymbol{\Phi}(\mathbf{k})\boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}}) +
  \lambda_1 \sigma_{\min}(\mathbf{R}_1) + \lambda_2 \sigma_{\min}(\mathbf{R}_2)$. -/
noncomputable def sigmaMinus [NeZero n_B] (Φk : Matrix (Fin n_B) (Fin h) ℝ)
    {R₁k R₂k : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁k.IsHermitian) (hR₂ : R₂k.IsHermitian) (lam₁ lam₂ : ℝ) : ℝ :=
  minEigenvalue (isHermitian_mul_transpose Φk) +
    lam₁ * minEigenvalue hR₁ + lam₂ * minEigenvalue hR₂

/-- Upper spectral bound $\sigma^+$ of Proposition 1 (Section 3, line 286):
$\sigma^+ = \sigma_{\max}(\boldsymbol{\Phi}(\mathbf{k})\boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}}) +
  \lambda_1 \sigma_{\max}(\mathbf{R}_1) + \lambda_2 \sigma_{\max}(\mathbf{R}_2)$. -/
noncomputable def sigmaPlus [NeZero n_B] (Φk : Matrix (Fin n_B) (Fin h) ℝ)
    {R₁k R₂k : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁k.IsHermitian) (hR₂ : R₂k.IsHermitian) (lam₁ lam₂ : ℝ) : ℝ :=
  maxEigenvalue (isHermitian_mul_transpose Φk) +
    lam₁ * maxEigenvalue hR₁ + lam₂ * maxEigenvalue hR₂

/-- Extreme eigenvalue bounds of Proposition 1:
$\sigma^- \le \sigma_{\min}(\mathbf{H}(\mathbf{k})) \le
  \sigma_{\max}(\mathbf{H}(\mathbf{k})) \le \sigma^+$. -/
theorem sigmaMinus_le_min_and_max_le_sigmaPlus [NeZero n_B]
    (Φk : Matrix (Fin n_B) (Fin h) ℝ)
    {R₁k R₂k : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁k.IsHermitian) (hR₂ : R₂k.IsHermitian)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    sigmaMinus Φk hR₁ hR₂ lam₁ lam₂ ≤
        minEigenvalue (doublePenalizedSystemMatrix_isHermitian Φk hR₁ hR₂ lam₁ lam₂) ∧
      maxEigenvalue (doublePenalizedSystemMatrix_isHermitian Φk hR₁ hR₂ lam₁ lam₂) ≤
        sigmaPlus Φk hR₁ hR₂ lam₁ lam₂ := by
  let hΦ := isHermitian_mul_transpose Φk
  let h1 := hR₁.smul (IsSelfAdjoint.all lam₁)
  let h2 := hR₂.smul (IsSelfAdjoint.all lam₂)
  let hΦ1 := hΦ.add h1
  let hΦ12 := hΦ1.add h2
  let hH := doublePenalizedSystemMatrix_isHermitian Φk hR₁ hR₂ lam₁ lam₂
  have hc1 := weyl_min_max_add_chain hΦ h1 hΦ1
  have hc2 := weyl_min_max_add_chain hΦ1 h2 hΦ12
  have hmin1 := minEigenvalue_smul_of_nonneg hR₁ hlam₁ h1
  have hmin2 := minEigenvalue_smul_of_nonneg hR₂ hlam₂ h2
  have hmax1 := maxEigenvalue_smul_of_nonneg hR₁ hlam₁ h1
  have hmax2 := maxEigenvalue_smul_of_nonneg hR₂ hlam₂ h2
  have hcongr_min : minEigenvalue hΦ12 = minEigenvalue hH := by
    rw [minEigenvalue_def, minEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_congr
        (doublePenalizedSystemMatrix_def Φk R₁k R₂k lam₁ lam₂).symm hΦ12 hH]
  have hcongr_max : maxEigenvalue hΦ12 = maxEigenvalue hH := by
    rw [maxEigenvalue_def, maxEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_congr
        (doublePenalizedSystemMatrix_def Φk R₁k R₂k lam₁ lam₂).symm hΦ12 hH]
  unfold sigmaMinus sigmaPlus
  exact ⟨by linarith [hc1.1, hc2.1, hmin1, hmin2, hcongr_min],
    by linarith [hc1.2.2, hc2.2.2, hmax1, hmax2, hcongr_max]⟩

/-- **Proposition 1** (Section 3, pp. 5–6):
If $\boldsymbol{\Phi}(\mathbf{k})$ has full row rank (`Function.Injective (Φ k)ᵀ.mulVec`),
$\mathbf{R}_1(\mathbf{k})$ and $\mathbf{R}_2(\mathbf{k})$ are positive semidefinite, and
$\lambda_1, \lambda_2 \ge 0$, then:
1. the coefficient matrix $\mathbf{H}(\mathbf{k}) = \boldsymbol{\Phi}(\mathbf{k})
   \boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}} + \lambda_1 \mathbf{R}_1(\mathbf{k}) +
   \lambda_2 \mathbf{R}_2(\mathbf{k})$ is symmetric positive definite (`PosDef`);
2. its eigenvalue spectrum $\sigma(\mathbf{H}(\mathbf{k}))$ satisfies
   $\sigma(\mathbf{H}(\mathbf{k})) \subseteq [\sigma^-, \sigma^+]$. -/
theorem proposition_one_posDef_and_spectrum_subset [NeZero n_B]
    (Φ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (k : Fin p → ℝ)
    (hΦ : Function.Injective (Φ k)ᵀ.mulVec)
    (hR₁ : (R₁ k).PosSemidef) (hR₂ : (R₂ k).PosSemidef) :
    (freeKnotSystemMatrix Φ R₁ R₂ lam₁ lam₂ k).PosDef ∧
      eigenvalueSpectrum
        (doublePenalizedSystemMatrix_isHermitian (Φ k) hR₁.isHermitian hR₂.isHermitian
          lam₁ lam₂) ⊆
        Set.Icc (sigmaMinus (Φ k) hR₁.isHermitian hR₂.isHermitian lam₁ lam₂)
          (sigmaPlus (Φ k) hR₁.isHermitian hR₂.isHermitian lam₁ lam₂) := by
  refine ⟨doublePenalizedSystemMatrix_posDef hΦ hR₁ hR₂ hlam₁ hlam₂, ?_⟩
  have hbounds := sigmaMinus_le_min_and_max_le_sigmaPlus (Φ k) hR₁.isHermitian hR₂.isHermitian
    hlam₁ hlam₂
  intro x hx
  have hIcc := eigenvalueSpectrum_subset_Icc
    (doublePenalizedSystemMatrix_isHermitian (Φ k) hR₁.isHermitian hR₂.isHermitian lam₁ lam₂) hx
  exact ⟨hbounds.1.trans hIcc.1, hIcc.2.trans hbounds.2⟩

/-- Strict positivity of the lower spectral bound $\sigma^- > 0$ under the hypotheses of
Proposition 1. -/
theorem sigmaMinus_pos [NeZero n_B]
    {Φk : Matrix (Fin n_B) (Fin h) ℝ} (hΦ : Function.Injective Φkᵀ.mulVec)
    {R₁k R₂k : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁k.PosSemidef) (hR₂ : R₂k.PosSemidef)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    0 < sigmaMinus Φk hR₁.isHermitian hR₂.isHermitian lam₁ lam₂ := by
  unfold sigmaMinus minEigenvalue
  have hPD : (Φk * Φkᵀ).PosDef := (posDef_mul_transpose_iff_injective Φk).mpr hΦ
  let idx : Fin (Fintype.card (Fin n_B)) := ⟨0, by simp [NeZero.pos n_B]⟩
  have h0_pos : 0 < (isHermitian_mul_transpose Φk).eigenvaluesInc idx := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using
      hPD.eigenvalues_pos
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n_B))) idx.rev)
  have h1_nonneg : 0 ≤ hR₁.isHermitian.eigenvaluesInc idx :=
    hR₁.eigenvaluesInc_nonneg _
  have h2_nonneg : 0 ≤ hR₂.isHermitian.eigenvaluesInc idx :=
    hR₂.eigenvaluesInc_nonneg _
  linarith [mul_nonneg hlam₁ h1_nonneg, mul_nonneg hlam₂ h2_nonneg]

end PropositionOne

/-! ### Section 3.4: Alternating Minimization, Reduced Objective $f_j(\mathbf{k})$
(Equations 11–12), and the Gradual Node Addition Algorithm -/

section AlternatingMinimizationAndGradualNodeAddition

variable {p j n_B h n : ℕ}

/-- Closed-form coefficient update $\hat{\mathbf{C}}(\mathbf{k}) = \mathbf{H}(\mathbf{k})^{-1}
\boldsymbol{\Phi}(\mathbf{k})\mathbf{Y}$ fixing the knot vector $\mathbf{k}$ in the alternating
minimization scheme (Section 3, line 301). -/
noncomputable def freeKnotCoeffMap (Φ : (Fin j → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ)
    (R₁ R₂ : (Fin j → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (k : Fin j → ℝ) : Matrix (Fin n_B) (Fin n) ℝ :=
  (freeKnotSystemMatrix Φ R₁ R₂ lam₁ lam₂ k)⁻¹ * Φ k * Y

theorem freeKnotCoeffMap_eq_doublePenalizedEstimator
    (Φ : (Fin j → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ)
    (R₁ R₂ : (Fin j → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (k : Fin j → ℝ) :
    freeKnotCoeffMap Φ Y R₁ R₂ lam₁ lam₂ k =
      doublePenalizedEstimator (Φ k) Y (R₁ k) (R₂ k) lam₁ lam₂ := rfl

/-- Reduced nonlinear knot-selection objective functional $f_j : \mathbb{R}^j \to \mathbb{R}$
(Equations 11–12, `\label{P2}` and `\label{P3}`):
$f_j(\mathbf{k}) = \|\mathbf{Y} - \boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}}
  \mathbf{H}(\mathbf{k})^{-1}\boldsymbol{\Phi}(\mathbf{k})\mathbf{Y}\|_2^2$. -/
noncomputable def reducedKnotObjective (Φ : (Fin j → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ)
    (R₁ R₂ : (Fin j → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (k : Fin j → ℝ) : ℝ :=
  matrixSqNorm
    (Y - (Φ k)ᵀ * (freeKnotSystemMatrix Φ R₁ R₂ lam₁ lam₂ k)⁻¹ * (Φ k) * Y)

/-- $f_j(\mathbf{k})$ equals the squared data-fitting residual at the optimal coefficient matrix
$\hat{\mathbf{C}}(\mathbf{k}) =
  \mathbf{H}(\mathbf{k})^{-1}\boldsymbol{\Phi}(\mathbf{k})\mathbf{Y}$. -/
theorem reducedKnotObjective_eq_leastSquaresObjective
    (Φ : (Fin j → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ)
    (R₁ R₂ : (Fin j → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (k : Fin j → ℝ) :
    reducedKnotObjective Φ Y R₁ R₂ lam₁ lam₂ k =
      leastSquaresObjective (Φ k) Y (freeKnotCoeffMap Φ Y R₁ R₂ lam₁ lam₂ k) := by
  simp [reducedKnotObjective, leastSquaresObjective_def, freeKnotCoeffMap, Matrix.mul_assoc]

theorem reducedKnotObjective_nonneg
    (Φ : (Fin j → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ)
    (R₁ R₂ : (Fin j → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (k : Fin j → ℝ) :
    0 ≤ reducedKnotObjective Φ Y R₁ R₂ lam₁ lam₂ k :=
  matrixSqNorm_nonneg _

/-- Number of existing knots in $\boldsymbol{\tau} \in \mathbb{R}^j$ strictly less than $s$. -/
noncomputable def countKnotsLt (τ : Fin j → ℝ) (s : ℝ) : ℕ :=
  ({m : Fin j | τ m < s} : Finset (Fin j)).card

theorem countKnotsLt_le (τ : Fin j → ℝ) (s : ℝ) : countKnotsLt τ s ≤ j := by
  unfold countKnotsLt
  simpa only [Fintype.card_fin] using Finset.card_le_univ ({m : Fin j | τ m < s} : Finset (Fin j))

/-- Sorted knot insertion $\hat{\boldsymbol{\tau}}_{j} \cup \{s\} \in \mathbb{R}^{j+1}$ used in the
forward addition step of the Gradual Node Addition Algorithm (Section 3, lines 351–353):
places all existing knots strictly less than $s$ first, then $s$, then the remaining knots. -/
noncomputable def insertKnot (τ : Fin j → ℝ) (s : ℝ) (i : Fin (j + 1)) : ℝ :=
  if hlt : i.val < countKnotsLt τ s then
    τ ⟨i.val, lt_of_lt_of_le hlt (countKnotsLt_le τ s)⟩
  else if heq : i.val = countKnotsLt τ s then s
  else
    τ ⟨i.val - 1, by
      have hi := i.isLt
      have hgt : countKnotsLt τ s < i.val := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      omega⟩

/-- For $j = 0$ (initialization step, lines 335–336), inserting a single candidate node $s$ yields
the singleton knot vector $\{s\} : \mathrm{Fin}\, 1 \to \mathbb{R}$. -/
@[simp]
theorem insertKnot_zero (τ : Fin 0 → ℝ) (s : ℝ) (i : Fin 1) :
    insertKnot τ s i = s := by
  have hc : countKnotsLt τ s = 0 := Nat.eq_zero_of_le_zero (countKnotsLt_le τ s)
  simp [insertKnot, hc]

/-- On the initialization step $p = 1$, a single candidate node $s \in (a, b)$ produces a strictly
ascending 1-knot vector $\{s\}$ with Jupp coordinate
$J(\{s\})_0 = \log \frac{b - s}{s - a}$. -/
theorem juppTransform_singleton {a b s : ℝ} :
    juppTransform a b (fun _ : Fin 1 ↦ s) 0 = Real.log ((b - s) / (s - a)) := by
  rfl

theorem isStrictlyAscendingKnots_singleton {a b s : ℝ} (has : a < s) (hsb : s < b) :
    IsStrictlyAscendingKnots a b (fun _ : Fin 1 ↦ s) :=
  ⟨fun _ ↦ ⟨has, hsb⟩, Subsingleton.strictMono _⟩

/-- Forward addition Jupp candidate set
$J_{j+1} = \{J(\hat{\boldsymbol{\tau}}_j \cup \{s_1\}), \dots,
  J(\hat{\boldsymbol{\tau}}_j \cup \{s_N\})\}$
over a finite candidate grid $F_{j+1} = [s_1, \dots, s_N] \subset (a, b)$
(Section 3, lines 336 & 351–353). -/
noncomputable def gradualNodeCandidates (a b : ℝ) (τ : Fin j → ℝ)
    (grid : List ℝ) : List (Fin (j + 1) → ℝ) :=
  grid.map fun s ↦ juppTransform a b (insertKnot τ s)

/-- State produced at stage $i$ of the Gradual Node Addition Algorithm (Section 3, lines 333–373):
the grid starter $\tilde{\mathbf{k}}_i$, the locally refined unconstrained vector
$\hat{\mathbf{k}}_i$, and the recovered ascending knot vector
$\hat{\boldsymbol{\tau}}_i = J^{-1}(\hat{\mathbf{k}}_i)$. -/
structure GradualNodeStage (a b : ℝ) (i : ℕ) where
  /-- Initial grid minimizer $\tilde{\mathbf{k}}_i \in J_i$. -/
  gridInit : Fin i → ℝ
  /-- Locally refined unconstrained knot vector $\hat{\mathbf{k}}_i$ (Gauss–Newton step). -/
  refinedJupp : Fin i → ℝ
  /-- Recovered constrained knot vector $\hat{\boldsymbol{\tau}}_i = J^{-1}(\hat{\mathbf{k}}_i)$. -/
  recoveredKnots : Fin i → ℝ
  /-- Exact inverse Jupp relation $\hat{\boldsymbol{\tau}}_i = J^{-1}(\hat{\mathbf{k}}_i)$
  (lines 340 & 369). -/
  recovered_eq : recoveredKnots = juppInverse a b refinedJupp

/-- Execute one stage of the Gradual Node Addition Algorithm given grid starter
$\tilde{\mathbf{k}}_i$ and a local Gauss–Newton refinement operator `localRefine`. -/
noncomputable def runGradualNodeStage (a b : ℝ) {i : ℕ}
    (gridInit : Fin i → ℝ) (localRefine : (Fin i → ℝ) → (Fin i → ℝ)) :
    GradualNodeStage a b i where
  gridInit := gridInit
  refinedJupp := localRefine gridInit
  recoveredKnots := juppInverse a b (localRefine gridInit)
  recovered_eq := rfl

/-- At every stage $i$ of the Gradual Node Addition Algorithm on $a < b$, the recovered knot vector
$\hat{\boldsymbol{\tau}}_i = J^{-1}(\hat{\mathbf{k}}_i)$ is guaranteed to be strictly ascending in
$(a, b)^i$, and if the local refinement step does not increase $f_i$, then
$f_i(\hat{\mathbf{k}}_i) \le f_i(\tilde{\mathbf{k}}_i)$. -/
theorem runGradualNodeStage_ascending_and_objective_le {a b : ℝ} (hab : a < b) {i : ℕ}
    (f : (Fin i → ℝ) → ℝ) (gridInit : Fin i → ℝ)
    (localRefine : (Fin i → ℝ) → (Fin i → ℝ))
    (hdescent : f (localRefine gridInit) ≤ f gridInit) :
    IsStrictlyAscendingKnots a b (runGradualNodeStage a b gridInit localRefine).recoveredKnots ∧
      f (runGradualNodeStage a b gridInit localRefine).refinedJupp ≤
        f (runGradualNodeStage a b gridInit localRefine).gridInit :=
  ⟨juppInverse_isStrictlyAscendingKnots hab (localRefine gridInit), hdescent⟩

end AlternatingMinimizationAndGradualNodeAddition

end Papers.arxiv_2407_05159
