module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Silvio Barandun, Erik Orvehed
   Hiltunen, Richard V. Craster, Habib Ammari, "A two-scale effective model for defect-induced
   localization transitions in non-Hermitian systems", arXiv:2403.12546 (v1),
   https://arxiv.org/abs/2403.12546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2403_12546.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Compactness.Compact

/-!
# Exact Defect Eigenstates and Two-Scale Localization Transition

Exact defect eigenvalues and generalized eigenvectors for the infinite-lattice Hatano-Nelson
Hamiltonian with an $\epsilon$-perturbed critical defect
$V_n = v \pm (2\sinh\gamma + \alpha\epsilon)\delta_{n,0}$, the localization transition criterion,
the uniform $O(\epsilon)$ two-scale profile approximation, the repaired $O(\epsilon^3)$ eigenvalue
expansion, and verification of the $O(\epsilon^2)$ coefficient discrepancy in `arXiv:2403.12546v1`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_12546.exactDecayRate`: Exact spatial decay parameter
  $\kappa = \mathrm{arsinh}(\sinh\gamma + \alpha\epsilon/2)$.
- `Papers.arxiv_2403_12546.exactDefectEigenvaluePlus` / `exactDefectEigenvalueMinus`:
  Exact defect eigenvalues $E^\pm = v \pm 2\cosh\kappa$.
- `Papers.arxiv_2403_12546.exactDefectEigenvectorPlus` / `exactDefectEigenvectorMinus`:
  Closed-form defect modes $\psi^\pm_n = U^\pm(n)\exp(-(\kappa - \gamma)|n|)$.
- `Papers.arxiv_2403_12546.exactDefectEigenvectorPlus_tendsto_zero_iff` /
  `exactDefectEigenvectorMinus_tendsto_zero_iff`: $\psi^\pm_n \to 0$ as $|n|\to\infty$ iff
  $\alpha\epsilon > 0$.
- `Papers.arxiv_2403_12546.exactDefectEigenvaluePlus_mem_skinRegion_iff` /
  `exactDefectEigenvalueMinus_mem_skinRegion_iff`: $E^\pm \in \mathbb{W}$ iff
  $-4\sinh\gamma < \alpha\epsilon < 0$.
- `Papers.arxiv_2403_12546.exactDefectEigenvectorPlus_asymptotic_uniform` /
  `exactDefectEigenvectorMinus_asymptotic_uniform`: Uniform $O(\epsilon)$ profile bound.
- `Papers.arxiv_2403_12546.exactDefectEigenvaluePlus_asymptotic_expansion` /
  `exactDefectEigenvalueMinus_asymptotic_expansion` &
  `Papers.arxiv_2403_12546.erratum_second_order_eigenvalue_discrepancy`: Repaired
  $O(\epsilon^3)$ eigenvalue expansion with $E^{(2)} = \pm(4\cosh^3\gamma)^{-1}$ and $O(\epsilon^2)$
  erratum check (`combined_for_arXiv.tex:179-186, 365-396, 466-484`).
-/

namespace Papers.arxiv_2403_12546

public section

private lemma exp_zpow (x : ℝ) (n : ℤ) : (Real.exp x) ^ n = Real.exp (x * (n : ℝ)) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ (Real.exp_ne_zero x), ih, Int.cast_add, Int.cast_one, mul_add, mul_one,
      Real.exp_add]
  | pred k ih =>
    rw [zpow_sub_one₀ (Real.exp_ne_zero x), ih, ← Real.exp_neg, ← Real.exp_add]
    congr 1; push_cast; ring

private lemma abs_modifiedStandingModePlus_le {γ : ℝ} (hγ : 0 < γ) (n : ℤ) :
    |modifiedStandingModePlus γ n| ≤ 1 := by
  by_cases hn : n ≤ 0
  · rw [modifiedStandingModePlus_of_nonpos γ hn, abs_one]
  · have hpos : 0 < n := lt_of_not_ge hn
    have hnr : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hpos
    rw [modifiedStandingModePlus_of_pos γ hpos, exp_zpow, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hnr

private lemma modifiedStandingModeMinus_eq (γ : ℝ) (n : ℤ) :
    modifiedStandingModeMinus γ n = (-1 : ℝ) ^ n * modifiedStandingModePlus γ n := by
  by_cases hn : n ≤ 0
  · rw [modifiedStandingModeMinus_of_nonpos γ hn, modifiedStandingModePlus_of_nonpos γ hn, mul_one]
  · have hpos : 0 < n := lt_of_not_ge hn
    rw [modifiedStandingModeMinus_of_pos γ hpos, modifiedStandingModePlus_of_pos γ hpos,
      neg_eq_neg_one_mul, mul_zpow]

/-! ### Exact Closed-Form Defect Eigenvalues and Eigenvectors -/

/-- Exact spatial decay parameter $\kappa(\gamma, \alpha, \epsilon) =
\mathrm{arsinh}(\sinh\gamma + \alpha\epsilon / 2)$. -/
noncomputable def exactDecayRate (γ α ε : ℝ) : ℝ :=
  Real.arsinh (Real.sinh γ + α * ε / 2)

theorem exactDecayRate_def :
    exactDecayRate = fun γ α ε ↦ Real.arsinh (Real.sinh γ + α * ε / 2) := by
  unfold exactDecayRate; rfl

@[simp] theorem exactDecayRate_apply (γ α ε : ℝ) :
    exactDecayRate γ α ε = Real.arsinh (Real.sinh γ + α * ε / 2) := by
  unfold exactDecayRate; rfl

/-- Hyperbolic sine identity $\sinh\kappa = \sinh\gamma + \alpha\epsilon/2$. -/
theorem sinh_exactDecayRate (γ α ε : ℝ) :
    Real.sinh (exactDecayRate γ α ε) = Real.sinh γ + α * ε / 2 := by
  rw [exactDecayRate_apply, Real.sinh_arsinh]

/-- Doubled hyperbolic sine identity $2\sinh\kappa = 2\sinh\gamma + \alpha\epsilon$. -/
theorem two_mul_sinh_exactDecayRate (γ α ε : ℝ) :
    2 * Real.sinh (exactDecayRate γ α ε) = 2 * Real.sinh γ + α * ε := by
  rw [sinh_exactDecayRate]; ring

private lemma two_mul_cosh_exactDecayRate (γ α ε : ℝ) :
    2 * Real.cosh (exactDecayRate γ α ε) = Real.sqrt (4 + (2 * Real.sinh γ + α * ε) ^ 2) := by
  rw [exactDecayRate_apply, Real.cosh_arsinh, ← sq_eq_sq₀ (by positivity) (by positivity),
    mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring

/-- Exact defect eigenvalue $E^+ = v + 2\cosh(\kappa(\gamma, \alpha, \epsilon))$. -/
noncomputable def exactDefectEigenvaluePlus (v γ α ε : ℝ) : ℝ :=
  v + 2 * Real.cosh (exactDecayRate γ α ε)

theorem exactDefectEigenvaluePlus_def :
    exactDefectEigenvaluePlus = fun v γ α ε ↦ v + 2 * Real.cosh (exactDecayRate γ α ε) := by
  unfold exactDefectEigenvaluePlus; rfl

@[simp] theorem exactDefectEigenvaluePlus_apply (v γ α ε : ℝ) :
    exactDefectEigenvaluePlus v γ α ε = v + 2 * Real.cosh (exactDecayRate γ α ε) := by
  unfold exactDefectEigenvaluePlus; rfl

/-- Exact defect eigenvalue $E^- = v - 2\cosh(\kappa(\gamma, \alpha, \epsilon))$. -/
noncomputable def exactDefectEigenvalueMinus (v γ α ε : ℝ) : ℝ :=
  v - 2 * Real.cosh (exactDecayRate γ α ε)

theorem exactDefectEigenvalueMinus_def :
    exactDefectEigenvalueMinus = fun v γ α ε ↦ v - 2 * Real.cosh (exactDecayRate γ α ε) := by
  unfold exactDefectEigenvalueMinus; rfl

@[simp] theorem exactDefectEigenvalueMinus_apply (v γ α ε : ℝ) :
    exactDefectEigenvalueMinus v γ α ε = v - 2 * Real.cosh (exactDecayRate γ α ε) := by
  unfold exactDefectEigenvalueMinus; rfl

/-- Radical identity $E^+ = v + \sqrt{4 + (2\sinh\gamma + \alpha\epsilon)^2}$. -/
theorem exactDefectEigenvaluePlus_eq_sqrt (v γ α ε : ℝ) :
    exactDefectEigenvaluePlus v γ α ε = v + Real.sqrt (4 + (2 * Real.sinh γ + α * ε) ^ 2) := by
  rw [exactDefectEigenvaluePlus_apply, two_mul_cosh_exactDecayRate]

/-- Radical identity $E^- = v - \sqrt{4 + (2\sinh\gamma + \alpha\epsilon)^2}$. -/
theorem exactDefectEigenvalueMinus_eq_sqrt (v γ α ε : ℝ) :
    exactDefectEigenvalueMinus v γ α ε = v - Real.sqrt (4 + (2 * Real.sinh γ + α * ε) ^ 2) := by
  rw [exactDefectEigenvalueMinus_apply, two_mul_cosh_exactDecayRate]

/-- Exact generalized eigenvector $\psi^+_n = U^+(n)\exp(-(\kappa - \gamma)|n|)$. -/
noncomputable def exactDefectEigenvectorPlus (γ α ε : ℝ) (n : ℤ) : ℝ :=
  modifiedStandingModePlus γ n * Real.exp (-(exactDecayRate γ α ε - γ) * |(n : ℝ)|)

theorem exactDefectEigenvectorPlus_def :
    exactDefectEigenvectorPlus = fun γ α ε n ↦
      modifiedStandingModePlus γ n * Real.exp (-(exactDecayRate γ α ε - γ) * |(n : ℝ)|) := by
  unfold exactDefectEigenvectorPlus; rfl

@[simp] theorem exactDefectEigenvectorPlus_apply (γ α ε : ℝ) (n : ℤ) :
    exactDefectEigenvectorPlus γ α ε n =
      modifiedStandingModePlus γ n * Real.exp (-(exactDecayRate γ α ε - γ) * |(n : ℝ)|) := by
  unfold exactDefectEigenvectorPlus; rfl

/-- Exact generalized eigenvector $\psi^-_n = U^-(n)\exp(-(\kappa - \gamma)|n|)$. -/
noncomputable def exactDefectEigenvectorMinus (γ α ε : ℝ) (n : ℤ) : ℝ :=
  modifiedStandingModeMinus γ n * Real.exp (-(exactDecayRate γ α ε - γ) * |(n : ℝ)|)

theorem exactDefectEigenvectorMinus_def :
    exactDefectEigenvectorMinus = fun γ α ε n ↦
      modifiedStandingModeMinus γ n * Real.exp (-(exactDecayRate γ α ε - γ) * |(n : ℝ)|) := by
  unfold exactDefectEigenvectorMinus; rfl

@[simp] theorem exactDefectEigenvectorMinus_apply (γ α ε : ℝ) (n : ℤ) :
    exactDefectEigenvectorMinus γ α ε n =
      modifiedStandingModeMinus γ n * Real.exp (-(exactDecayRate γ α ε - γ) * |(n : ℝ)|) := by
  unfold exactDefectEigenvectorMinus; rfl

/-- On $n \le 0$, $\psi^+_n = \exp((\kappa - \gamma)n)$. -/
theorem exactDefectEigenvectorPlus_of_nonpos (γ α ε : ℝ) {n : ℤ} (hn : n ≤ 0) :
    exactDefectEigenvectorPlus γ α ε n = Real.exp ((exactDecayRate γ α ε - γ) * (n : ℝ)) := by
  rw [exactDefectEigenvectorPlus_apply, modifiedStandingModePlus_of_nonpos γ hn, one_mul,
    abs_of_nonpos (Int.cast_nonpos.mpr hn)]; congr 1; ring

/-- On $n \ge 0$, $\psi^+_n = \exp(-(\kappa + \gamma)n)$. -/
theorem exactDefectEigenvectorPlus_of_nonneg (γ α ε : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    exactDefectEigenvectorPlus γ α ε n = Real.exp (-(exactDecayRate γ α ε + γ) * (n : ℝ)) := by
  have hnr : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [exactDefectEigenvectorPlus_apply, modifiedStandingModePlus_of_nonneg γ hn, abs_of_nonneg hnr,
    exp_zpow, ← Real.exp_add]; congr 1; ring

/-- Alternating sign relation $\psi^-_n = (-1)^n \psi^+_n$ for all $n \in \mathbb{Z}$. -/
theorem exactDefectEigenvectorMinus_eq_neg_one_zpow_mul (γ α ε : ℝ) (n : ℤ) :
    exactDefectEigenvectorMinus γ α ε n = (-1 : ℝ) ^ n * exactDefectEigenvectorPlus γ α ε n := by
  rw [exactDefectEigenvectorMinus_apply, exactDefectEigenvectorPlus_apply,
    modifiedStandingModeMinus_eq]; ring

/-! ### Exact Infinite-Lattice Eigenvalue Equations -/

/-- Exact infinite-lattice eigenvalue equation $H^{(+)}\psi^+ = E^+\psi^+$ on $\mathbb{Z}$. -/
theorem hatanoNelsonOp_exactDefectEigenvectorPlus (v γ α ε : ℝ) (n : ℤ) :
    hatanoNelsonOp (perturbedDefectPotential 1 v γ α ε) γ (exactDefectEigenvectorPlus γ α ε) n =
      exactDefectEigenvaluePlus v γ α ε * exactDefectEigenvectorPlus γ α ε n := by
  set κ := exactDecayRate γ α ε
  have hcosh := two_mul_cosh κ; have hsinh := two_mul_sinh κ
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · rw [hatanoNelsonOp_apply, perturbedDefectPotential_of_ne 1 v γ α ε (ne_of_lt hneg),
      exactDefectEigenvectorPlus_of_nonpos γ α ε (le_of_lt hneg),
      exactDefectEigenvectorPlus_of_nonpos γ α ε (by omega : n - 1 ≤ 0),
      exactDefectEigenvectorPlus_of_nonpos γ α ε (by omega : n + 1 ≤ 0),
      exactDefectEigenvaluePlus_apply]
    push_cast
    rw [show Real.exp (-γ) * Real.exp ((κ - γ) * ((n : ℝ) - 1)) =
        Real.exp (-κ) * Real.exp ((κ - γ) * (n : ℝ)) by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring,
      show Real.exp γ * Real.exp ((κ - γ) * ((n : ℝ) + 1)) =
        Real.exp κ * Real.exp ((κ - γ) * (n : ℝ)) by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring, hcosh]; ring
  · rw [hatanoNelsonOp_apply, perturbedDefectPotential_zero, one_mul,
      ← two_mul_sinh_exactDecayRate γ α ε]
    simp only [zero_sub, zero_add]
    rw [exactDefectEigenvectorPlus_of_nonpos γ α ε (le_refl 0),
      exactDefectEigenvectorPlus_of_nonpos γ α ε (by omega : (-1 : ℤ) ≤ 0),
      exactDefectEigenvectorPlus_of_nonneg γ α ε (by omega : (0 : ℤ) ≤ 1),
      exactDefectEigenvaluePlus_apply]
    push_cast
    rw [show Real.exp ((κ - γ) * 0) = 1 by simp,
      show Real.exp (-γ) * Real.exp ((κ - γ) * (-1)) = Real.exp (-κ) by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.exp γ * Real.exp (-(κ + γ) * 1) = Real.exp (-κ) by
        rw [← Real.exp_add]; congr 1; ring, hsinh, hcosh]; ring
  · rw [hatanoNelsonOp_apply, perturbedDefectPotential_of_ne 1 v γ α ε (ne_of_gt hpos),
      exactDefectEigenvectorPlus_of_nonneg γ α ε (le_of_lt hpos),
      exactDefectEigenvectorPlus_of_nonneg γ α ε (by omega : 0 ≤ n - 1),
      exactDefectEigenvectorPlus_of_nonneg γ α ε (by omega : 0 ≤ n + 1),
      exactDefectEigenvaluePlus_apply]
    push_cast
    rw [show Real.exp (-γ) * Real.exp (-(κ + γ) * ((n : ℝ) - 1)) =
        Real.exp κ * Real.exp (-(κ + γ) * (n : ℝ)) by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring,
      show Real.exp γ * Real.exp (-(κ + γ) * ((n : ℝ) + 1)) =
        Real.exp (-κ) * Real.exp (-(κ + γ) * (n : ℝ)) by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring, hcosh]; ring

/-- Exact infinite-lattice eigenvalue equation $H^{(-)}\psi^- = E^-\psi^-$ on $\mathbb{Z}$. -/
theorem hatanoNelsonOp_exactDefectEigenvectorMinus (v γ α ε : ℝ) (n : ℤ) :
    hatanoNelsonOp (perturbedDefectPotential (-1) v γ α ε) γ (exactDefectEigenvectorMinus γ α ε) n =
      exactDefectEigenvalueMinus v γ α ε * exactDefectEigenvectorMinus γ α ε n := by
  have hplus := hatanoNelsonOp_exactDefectEigenvectorPlus v γ α ε n
  simp only [hatanoNelsonOp_apply, exactDefectEigenvaluePlus_apply] at hplus
  have hpow_m1 : (-1 : ℝ) ^ (n - 1) = -((-1 : ℝ) ^ n) := by
    conv_rhs => rw [show n = (n - 1) + 1 by ring, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  have hpow_p1 : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
    rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  have hpot : perturbedDefectPotential (-1) v γ α ε n =
      2 * v - perturbedDefectPotential 1 v γ α ε n := by
    by_cases hn : n = 0
    · subst hn; simp only [perturbedDefectPotential_zero]; ring
    · simp only [perturbedDefectPotential_of_ne _ v γ α ε hn]; ring
  rw [hatanoNelsonOp_apply, exactDefectEigenvalueMinus_apply,
    exactDefectEigenvectorMinus_eq_neg_one_zpow_mul,
    exactDefectEigenvectorMinus_eq_neg_one_zpow_mul,
    exactDefectEigenvectorMinus_eq_neg_one_zpow_mul, hpow_m1, hpow_p1, hpot]
  linear_combination -((-1 : ℝ) ^ n) * hplus

/-! ### Localization Transition Criterion -/

/-- The spatial decay rate exceeds $\gamma$ if and only if $\alpha\epsilon > 0$. -/
theorem exactDecayRate_gt_gamma_iff {γ α ε : ℝ} :
    γ < exactDecayRate γ α ε ↔ 0 < α * ε := by
  rw [exactDecayRate_apply, ← Real.sinh_lt_sinh, Real.sinh_arsinh]
  constructor <;> intro h <;> linarith

/-- Bulk localization criterion for $\psi^+$: $\psi^+_n \to 0$ as $|n| \to \infty$ iff
$\alpha\epsilon > 0$. -/
theorem exactDefectEigenvectorPlus_tendsto_zero_iff {γ α ε : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (exactDefectEigenvectorPlus γ α ε) (Filter.cocompact ℤ) (nhds 0) ↔
      0 < α * ε := by
  rw [← exactDecayRate_gt_gamma_iff (γ := γ), Filter.cocompact_eq_cofinite ℤ]
  constructor
  · intro htend; by_contra hle; push Not at hle
    have hinj : Function.Injective (fun k : ℕ ↦ -(k : ℤ)) := fun a b hab ↦ by
      simp only [neg_inj, Nat.cast_inj] at hab; exact hab
    have hcof : Filter.Tendsto (fun k : ℕ ↦ -(k : ℤ)) Filter.atTop Filter.cofinite :=
      hinj.tendsto_cofinite.comp (Nat.cofinite_eq_atTop ▸ Filter.tendsto_id)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend.comp hcof) 1 zero_lt_one
    have hN' := hN N (le_refl N); dsimp only [Function.comp_apply] at hN'
    rw [Real.dist_eq, sub_zero,
      exactDefectEigenvectorPlus_of_nonpos γ α ε (by omega : -(N : ℤ) ≤ 0),
      abs_of_pos (Real.exp_pos _)] at hN'
    have hexp_ge : 1 ≤ Real.exp ((exactDecayRate γ α ε - γ) * ((-(N : ℤ) : ℤ) : ℝ)) := by
      rw [Real.one_le_exp_iff]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith
  · intro hgt
    set c := exactDecayRate γ α ε - γ
    have hc : 0 < c := sub_pos.mpr hgt
    rw [Metric.tendsto_nhds]; intro δ hδ
    have ht : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-c * (k : ℝ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht δ hδ
    have hexpN : Real.exp (-c * (N : ℝ)) < δ := by
      simpa [Real.dist_eq, abs_of_pos (Real.exp_pos _)] using hN N (le_refl N)
    rw [Filter.eventually_cofinite]
    refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hn
    simp only [Set.mem_Icc]; by_contra hout
    have habs : (N : ℝ) ≤ |(n : ℝ)| := by
      rw [not_and_or, not_le, not_le] at hout
      rcases hout with hlt | hgt'
      · have : (n : ℝ) ≤ -(N : ℝ) := by exact_mod_cast (by omega : n ≤ -(N : ℤ))
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) N])]; linarith
      · have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hgt'
        rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])]; exact this
    have hle1 : |exactDefectEigenvectorPlus γ α ε n| ≤ Real.exp (-c * |(n : ℝ)|) := by
      rw [exactDefectEigenvectorPlus_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_modifiedStandingModePlus_le hγ n)
    have hle2 : Real.exp (-c * |(n : ℝ)|) ≤ Real.exp (-c * (N : ℝ)) := by
      rw [Real.exp_le_exp]; nlinarith
    linarith

/-- Bulk localization criterion for $\psi^-$: $\psi^-_n \to 0$ as $|n| \to \infty$ iff
$\alpha\epsilon > 0$. -/
theorem exactDefectEigenvectorMinus_tendsto_zero_iff {γ α ε : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (exactDefectEigenvectorMinus γ α ε) (Filter.cocompact ℤ) (nhds 0) ↔
      0 < α * ε := by
  rw [← exactDefectEigenvectorPlus_tendsto_zero_iff hγ, Metric.tendsto_nhds, Metric.tendsto_nhds]
  refine forall₂_congr fun δ _ ↦ ?_
  have heq : ∀ n : ℤ, dist (exactDefectEigenvectorMinus γ α ε n) 0 =
      dist (exactDefectEigenvectorPlus γ α ε n) 0 := fun n ↦ by
    simp only [Real.dist_eq, sub_zero, exactDefectEigenvectorMinus_eq_neg_one_zpow_mul, abs_mul,
      abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  simp only [heq]

/-- Exact spectral inclusion criterion for $E^+$: $(E^+ : \mathbb{C}) \in \mathbb{W}$ iff
$-4\sinh\gamma < \alpha\epsilon < 0$. -/
theorem exactDefectEigenvaluePlus_mem_skinRegion_iff {v γ α ε : ℝ} (hγ : 0 < γ) :
    (exactDefectEigenvaluePlus v γ α ε : ℂ) ∈ skinRegion v γ ↔
      -(4 * Real.sinh γ) < α * ε ∧ α * ε < 0 := by
  rw [mem_skinRegion_iff, exactDefectEigenvaluePlus_apply, Complex.ofReal_re, Complex.ofReal_im]
  simp only [add_sub_cancel_left, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  set κ := exactDecayRate γ α ε
  have hcosh_pos := Real.cosh_pos γ; have hcoshκ_pos := Real.cosh_pos κ
  rw [show (2 * Real.cosh κ) / (2 * Real.cosh γ) = Real.cosh κ / Real.cosh γ by
      field_simp [hcosh_pos.ne'],
    div_pow, div_lt_one (sq_pos_of_pos hcosh_pos),
    sq_lt_sq₀ hcoshκ_pos.le hcosh_pos.le, ← sq_lt_sq₀ hcoshκ_pos.le hcosh_pos.le,
    Real.cosh_sq', Real.cosh_sq', add_lt_add_iff_left, sinh_exactDecayRate]
  constructor
  · intro hsq
    have hprod : (α * ε / 2) * (2 * Real.sinh γ + α * ε / 2) < 0 := by nlinarith
    rcases mul_neg_iff.mp hprod with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exfalso; have := Real.sinh_pos_iff.mpr hγ; linarith
    · constructor <;> linarith
  · rintro ⟨hlow, hhigh⟩; nlinarith

/-- Local spectral escape criterion for $E^+$ when $-4\sinh\gamma < \alpha\epsilon$. -/
theorem exactDefectEigenvaluePlus_mem_skinRegion_iff_of_gt {v γ α ε : ℝ} (hγ : 0 < γ)
    (hlow : -(4 * Real.sinh γ) < α * ε) :
    (exactDefectEigenvaluePlus v γ α ε : ℂ) ∈ skinRegion v γ ↔ α * ε < 0 := by
  rw [exactDefectEigenvaluePlus_mem_skinRegion_iff hγ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlow, h⟩⟩

/-- Exact spectral inclusion criterion for $E^-$: $(E^- : \mathbb{C}) \in \mathbb{W}$ iff
$-4\sinh\gamma < \alpha\epsilon < 0$. -/
theorem exactDefectEigenvalueMinus_mem_skinRegion_iff {v γ α ε : ℝ} (hγ : 0 < γ) :
    (exactDefectEigenvalueMinus v γ α ε : ℂ) ∈ skinRegion v γ ↔
      -(4 * Real.sinh γ) < α * ε ∧ α * ε < 0 := by
  rw [← exactDefectEigenvaluePlus_mem_skinRegion_iff (v := v) hγ, mem_skinRegion_iff,
    mem_skinRegion_iff, exactDefectEigenvalueMinus_apply, exactDefectEigenvaluePlus_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, sub_sub_cancel_left, add_sub_cancel_left]
  ring_nf

/-- Local spectral escape criterion for $E^-$ when $-4\sinh\gamma < \alpha\epsilon$. -/
theorem exactDefectEigenvalueMinus_mem_skinRegion_iff_of_gt {v γ α ε : ℝ} (hγ : 0 < γ)
    (hlow : -(4 * Real.sinh γ) < α * ε) :
    (exactDefectEigenvalueMinus v γ α ε : ℂ) ∈ skinRegion v γ ↔ α * ε < 0 := by
  rw [exactDefectEigenvalueMinus_mem_skinRegion_iff hγ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlow, h⟩⟩

/-! ### Uniform $O(\epsilon)$ Two-Scale Eigenvector Profile Approximation -/

private lemma decayRate_linear_approx {γ : ℝ} (hγ : 0 < γ) :
    ∃ c0 c1 : ℝ, 0 < c0 ∧ 0 < c1 ∧ c0 ≤ 1 / (2 * Real.cosh γ) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        c0 * ε ≤ exactDecayRate γ 1 ε - γ ∧
        |exactDecayRate γ 1 ε - γ - ε / (2 * Real.cosh γ)| ≤ c1 * ε ^ 2 := by
  set M := Real.sqrt (1 + (Real.sinh γ + 1 / 2) ^ 2)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hsinh_pos : 0 < Real.sinh γ := Real.sinh_pos_iff.mpr hγ
  have hcosh_sqrt : Real.cosh γ = Real.sqrt (1 + Real.sinh γ ^ 2) := by
    rw [← Real.cosh_arsinh (Real.sinh γ), Real.arsinh_sinh]
  have hcosh_le_M : Real.cosh γ ≤ M := by rw [hcosh_sqrt]; exact Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨1 / (2 * M), (2 * Real.sinh γ + 1 / 2) / 8, by positivity, by positivity,
    one_div_le_one_div_of_le (by positivity) (by linarith), fun ε hε0 hε1 ↦ ?_⟩
  have hab : Real.sinh γ < Real.sinh γ + 1 * ε / 2 := by linarith
  obtain ⟨t, ⟨ht1, ht2⟩, hslope⟩ := exists_hasDerivAt_eq_slope Real.arsinh
    (fun x ↦ (Real.sqrt (1 + x ^ 2))⁻¹) hab Real.continuous_arsinh.continuousOn
    (fun x _ ↦ Real.hasDerivAt_arsinh x)
  rw [Real.arsinh_sinh] at hslope
  have hdiff : exactDecayRate γ 1 ε - γ = (ε / 2) * (Real.sqrt (1 + t ^ 2))⁻¹ := by
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
    rw [exactDecayRate_apply]; linarith
  have ht_pos : 0 < t := lt_trans hsinh_pos ht1
  have ht_upper : t ≤ Real.sinh γ + 1 / 2 := by linarith
  have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ M := Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + t ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hcosh_ge1 : 1 ≤ Real.cosh γ := Real.one_le_cosh γ
  refine ⟨?_, ?_⟩
  · rw [hdiff]
    calc 1 / (2 * M) * ε = (ε / 2) * M⁻¹ := by ring
      _ ≤ (ε / 2) * (Real.sqrt (1 + t ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsqrt_le) (by linarith)
  · rw [hdiff, show (ε / 2) * (Real.sqrt (1 + t ^ 2))⁻¹ - ε / (2 * Real.cosh γ) =
        (ε / 2) * ((Real.sqrt (1 + t ^ 2))⁻¹ - (Real.cosh γ)⁻¹) by ring,
      abs_mul, abs_of_pos (by linarith : 0 < ε / 2)]
    set A := Real.sqrt (1 + t ^ 2); set B := Real.cosh γ
    have hAB : A⁻¹ - B⁻¹ = (B ^ 2 - A ^ 2) / (A * B * (B + A)) := by
      have hsum : B + A ≠ 0 := by linarith
      field_simp [(by positivity : A ≠ 0), (by positivity : B ≠ 0), hsum]; ring
    have hsq_diff : B ^ 2 - A ^ 2 = Real.sinh γ ^ 2 - t ^ 2 := by
      have hA2 : A ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      have hB2 : B ^ 2 = 1 + Real.sinh γ ^ 2 := by rw [hcosh_sqrt, Real.sq_sqrt (by positivity)]
      linarith
    have hdenom : 2 ≤ A * B * (B + A) := by nlinarith
    have habs_inv : |A⁻¹ - B⁻¹| ≤ ((ε / 2) * (2 * Real.sinh γ + 1 / 2)) / 2 := by
      rw [hAB, abs_div, abs_of_pos (by positivity : 0 < A * B * (B + A)), hsq_diff,
        abs_of_nonpos (by nlinarith)]
      have hnum : t ^ 2 - Real.sinh γ ^ 2 ≤ (ε / 2) * (2 * Real.sinh γ + 1 / 2) := by
        rw [show t ^ 2 - Real.sinh γ ^ 2 = (t - Real.sinh γ) * (t + Real.sinh γ) by ring]
        nlinarith
      calc -(Real.sinh γ ^ 2 - t ^ 2) / (A * B * (B + A))
          = (t ^ 2 - Real.sinh γ ^ 2) / (A * B * (B + A)) := by ring
        _ ≤ (t ^ 2 - Real.sinh γ ^ 2) / 2 :=
            div_le_div_of_nonneg_left (by nlinarith) (by norm_num) hdenom
        _ ≤ ((ε / 2) * (2 * Real.sinh γ + 1 / 2)) / 2 :=
            div_le_div_of_nonneg_right hnum (by norm_num)
    calc (ε / 2) * |A⁻¹ - B⁻¹|
        ≤ (ε / 2) * (((ε / 2) * (2 * Real.sinh γ + 1 / 2)) / 2) :=
          mul_le_mul_of_nonneg_left habs_inv (by linarith)
      _ = (2 * Real.sinh γ + 1 / 2) / 8 * ε ^ 2 := by ring

private lemma abs_exp_neg_sub_exp_neg_le {a b m : ℝ} (ha : m ≤ a) (hb : m ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (-m) * |a - b| := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  · have hdiff : Differentiable ℝ (fun s : ℝ ↦ Real.exp (-s)) := fun s ↦
      ((hasDerivAt_neg s).exp).differentiableAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.exp (-s))
      (fun s ↦ Real.exp (-s) * (-1)) (min_lt_max.mpr hne)
      hdiff.continuous.continuousOn (fun s _ ↦ (hasDerivAt_neg s).exp)
    have hmc : m ≤ c := le_trans (le_min ha hb) hc.1.le
    have hderiv_bound : |Real.exp (-c) * (-1)| ≤ Real.exp (-m) := by
      rw [abs_mul, abs_neg, abs_one, mul_one, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      linarith
    have hsub : Real.exp (-a) - Real.exp (-b) = (Real.exp (-c) * (-1)) * (a - b) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le,
          eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; linarith
      · rw [min_eq_right hgt.le, max_eq_left hgt.le,
          eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope; linarith
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right hderiv_bound (abs_nonneg _)

/-- Uniform $O(\epsilon)$ two-scale profile approximation for $\psi^+$: there exists $C > 0$
such that for all $0 < \epsilon \le 1$ and $n \in \mathbb{Z}$,
$\lvert\psi^+_n - U^+(n)f(\epsilon n)\rvert \le C\epsilon$. -/
theorem exactDefectEigenvectorPlus_asymptotic_uniform {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℤ,
      |exactDefectEigenvectorPlus γ 1 ε n -
        modifiedStandingModePlus γ n * effectiveEnvelope γ 1 (ε * n)| ≤ C * ε := by
  obtain ⟨c0, c1, hc0, hc1, hc0_le, happrox⟩ := decayRate_linear_approx hγ
  refine ⟨c1 / c0, div_pos hc1 hc0, fun ε hε0 hε1 n ↦ ?_⟩
  obtain ⟨hlow, herr⟩ := happrox ε hε0 hε1
  have habs_env : effectiveEnvelope γ 1 (ε * (n : ℝ)) =
      Real.exp (-(ε / (2 * Real.cosh γ)) * |(n : ℝ)|) := by
    rw [effectiveEnvelope_apply, abs_mul, abs_of_pos hε0]; congr 1; ring
  rw [exactDefectEigenvectorPlus_apply, habs_env, ← mul_sub, abs_mul]
  set x := |(n : ℝ)|; have hx : 0 ≤ x := abs_nonneg _
  have ha : c0 * ε * x ≤ (exactDecayRate γ 1 ε - γ) * x := mul_le_mul_of_nonneg_right hlow hx
  have hb0 : c0 * ε ≤ ε / (2 * Real.cosh γ) := by
    calc c0 * ε ≤ (1 / (2 * Real.cosh γ)) * ε := mul_le_mul_of_nonneg_right hc0_le hε0.le
      _ = ε / (2 * Real.cosh γ) := by ring
  have hb : c0 * ε * x ≤ (ε / (2 * Real.cosh γ)) * x := mul_le_mul_of_nonneg_right hb0 hx
  have hexp_diff :
      |Real.exp (-(exactDecayRate γ 1 ε - γ) * x) - Real.exp (-(ε / (2 * Real.cosh γ)) * x)| ≤
        Real.exp (-(c0 * ε * x)) *
          |(exactDecayRate γ 1 ε - γ) * x - (ε / (2 * Real.cosh γ)) * x| := by
    simpa only [neg_mul] using abs_exp_neg_sub_exp_neg_le ha hb
  have hdiff_eq : |(exactDecayRate γ 1 ε - γ) * x - (ε / (2 * Real.cosh γ)) * x| =
      |exactDecayRate γ 1 ε - γ - ε / (2 * Real.cosh γ)| * x := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hx]
  have hu_exp : (c0 * ε * x) * Real.exp (-(c0 * ε * x)) ≤ 1 := by
    set u := c0 * ε * x
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
    linarith [Real.add_one_le_exp u]
  calc |modifiedStandingModePlus γ n| *
        |Real.exp (-(exactDecayRate γ 1 ε - γ) * x) - Real.exp (-(ε / (2 * Real.cosh γ)) * x)|
      ≤ 1 * (Real.exp (-(c0 * ε * x)) *
          |(exactDecayRate γ 1 ε - γ) * x - (ε / (2 * Real.cosh γ)) * x|) :=
        mul_le_mul (abs_modifiedStandingModePlus_le hγ n) hexp_diff (abs_nonneg _) zero_le_one
    _ = Real.exp (-(c0 * ε * x)) * (|exactDecayRate γ 1 ε - γ - ε / (2 * Real.cosh γ)| * x) := by
        rw [one_mul, hdiff_eq]
    _ ≤ Real.exp (-(c0 * ε * x)) * (c1 * ε ^ 2 * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right herr hx) (Real.exp_pos _).le
    _ = (c1 / c0) * ε * ((c0 * ε * x) * Real.exp (-(c0 * ε * x))) := by field_simp [hc0.ne']
    _ ≤ (c1 / c0) * ε * 1 := mul_le_mul_of_nonneg_left hu_exp (by positivity)
    _ = (c1 / c0) * ε := mul_one _

/-- Uniform $O(\epsilon)$ two-scale profile approximation for $\psi^-$: there exists $C > 0$
such that for all $0 < \epsilon \le 1$ and $n \in \mathbb{Z}$,
$\lvert\psi^-_n - U^-(n)f(\epsilon n)\rvert \le C\epsilon$. -/
theorem exactDefectEigenvectorMinus_asymptotic_uniform {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℤ,
      |exactDefectEigenvectorMinus γ 1 ε n -
        modifiedStandingModeMinus γ n * effectiveEnvelope γ 1 (ε * n)| ≤ C * ε := by
  obtain ⟨C, hC, hplus⟩ := exactDefectEigenvectorPlus_asymptotic_uniform hγ
  refine ⟨C, hC, fun ε hε0 hε1 n ↦ ?_⟩
  rw [show exactDefectEigenvectorMinus γ 1 ε n -
      modifiedStandingModeMinus γ n * effectiveEnvelope γ 1 (ε * n) =
      (-1 : ℝ) ^ n * (exactDefectEigenvectorPlus γ 1 ε n -
        modifiedStandingModePlus γ n * effectiveEnvelope γ 1 (ε * n)) by
      rw [exactDefectEigenvectorMinus_eq_neg_one_zpow_mul, modifiedStandingModeMinus_eq]; ring,
    abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  exact hplus ε hε0 hε1 n

private lemma decayRate_signed_linear_approx {γ α : ℝ} (hγ : 0 < γ) (hα : α ^ 2 = 1) :
    ∃ c2 > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |exactDecayRate γ α ε - γ| ≤ ε / 2 ∧
      |exactDecayRate γ α ε - γ - α * ε / (2 * Real.cosh γ)| ≤ c2 * ε ^ 2 := by
  have habs_α : |α| = 1 := by
    have h1 : |α| ^ 2 = 1 := by rw [sq_abs, hα]
    nlinarith [abs_nonneg α]
  have hα_ne : α ≠ 0 := by intro h0; rw [h0] at hα; norm_num at hα
  have hcosh_sqrt : Real.cosh γ = Real.sqrt (1 + Real.sinh γ ^ 2) := by
    rw [← Real.cosh_arsinh (Real.sinh γ), Real.arsinh_sinh]
  have hcosh_ge1 : 1 ≤ Real.cosh γ := Real.one_le_cosh γ
  refine ⟨(|Real.sinh γ| + 1 / 4) / 4, by positivity, fun ε hε0 hε1 ↦ ?_⟩
  have hne : Real.sinh γ ≠ Real.sinh γ + α * ε / 2 := by
    intro heq
    have hmul : α * ε = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hα_ne h1
    · linarith
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope Real.arsinh
    (fun x ↦ (Real.sqrt (1 + x ^ 2))⁻¹) (min_lt_max.mpr hne)
    Real.continuous_arsinh.continuousOn (fun x _ ↦ Real.hasDerivAt_arsinh x)
  have hdiff : exactDecayRate γ α ε - γ = (α * ε / 2) * (Real.sqrt (1 + t ^ 2))⁻¹ := by
    rw [exactDecayRate_apply]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le, Real.arsinh_sinh,
        eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      linarith
    · rw [min_eq_right hgt.le, max_eq_left hgt.le, Real.arsinh_sinh,
        eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope
      linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + t ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have ht_dist : |t - Real.sinh γ| ≤ ε / 2 := by
    have habs_end : |(Real.sinh γ + α * ε / 2) - Real.sinh γ| = ε / 2 := by
      have heq : (Real.sinh γ + α * ε / 2) - Real.sinh γ = α * (ε / 2) := by ring
      rw [heq, abs_mul, habs_α, one_mul, abs_of_pos (by linarith : 0 < ε / 2)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at ht
      rw [abs_of_nonneg (by linarith [ht.1]), ← habs_end,
        abs_of_nonneg (by linarith [ht.1, ht.2])]
      linarith [ht.2]
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at ht
      rw [abs_of_nonpos (by linarith [ht.2]), ← habs_end,
        abs_of_nonpos (by linarith [ht.1, ht.2])]
      linarith [ht.1]
  refine ⟨?_, ?_⟩
  · rw [hdiff, abs_mul, abs_div, abs_mul, habs_α, one_mul, abs_of_pos hε0,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < Real.sqrt (1 + t ^ 2)))]
    exact mul_le_of_le_one_right (by linarith) (inv_le_one_of_one_le₀ hsqrt_ge1)
  · rw [hdiff, show (α * ε / 2) * (Real.sqrt (1 + t ^ 2))⁻¹ - α * ε / (2 * Real.cosh γ) =
        (α * ε / 2) * ((Real.sqrt (1 + t ^ 2))⁻¹ - (Real.cosh γ)⁻¹) by ring,
      abs_mul, abs_div, abs_mul, habs_α, one_mul, abs_of_pos hε0,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    set A := Real.sqrt (1 + t ^ 2); set B := Real.cosh γ
    have hAB : A⁻¹ - B⁻¹ = (B ^ 2 - A ^ 2) / (A * B * (B + A)) := by
      have hsum : B + A ≠ 0 := by linarith
      field_simp [(by positivity : A ≠ 0), (by positivity : B ≠ 0), hsum]; ring
    have hsq_diff : B ^ 2 - A ^ 2 = Real.sinh γ ^ 2 - t ^ 2 := by
      have hA2 : A ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      have hB2 : B ^ 2 = 1 + Real.sinh γ ^ 2 := by rw [hcosh_sqrt, Real.sq_sqrt (by positivity)]
      linarith
    have hdenom : 2 ≤ A * B * (B + A) := by nlinarith
    have hsum_t : |t + Real.sinh γ| ≤ 2 * |Real.sinh γ| + 1 / 2 := by
      have htri : |t + Real.sinh γ| ≤ |t - Real.sinh γ| + |2 * Real.sinh γ| := by
        simpa [sub_eq_add_neg, two_mul] using abs_add_le (t - Real.sinh γ) (2 * Real.sinh γ)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have habs_inv : |A⁻¹ - B⁻¹| ≤ ((ε / 2) * (2 * |Real.sinh γ| + 1 / 2)) / 2 := by
      rw [hAB, abs_div, abs_of_pos (by positivity : 0 < A * B * (B + A)), hsq_diff,
        show Real.sinh γ ^ 2 - t ^ 2 = -(t - Real.sinh γ) * (t + Real.sinh γ) by ring,
        abs_mul, abs_neg]
      have hnum : |t - Real.sinh γ| * |t + Real.sinh γ| ≤
          (ε / 2) * (2 * |Real.sinh γ| + 1 / 2) :=
        mul_le_mul ht_dist hsum_t (abs_nonneg _) (by linarith)
      calc |t - Real.sinh γ| * |t + Real.sinh γ| / (A * B * (B + A))
          ≤ |t - Real.sinh γ| * |t + Real.sinh γ| / 2 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hdenom
        _ ≤ ((ε / 2) * (2 * |Real.sinh γ| + 1 / 2)) / 2 :=
            div_le_div_of_nonneg_right hnum (by norm_num)
    calc ε / 2 * |A⁻¹ - B⁻¹|
        ≤ (ε / 2) * (((ε / 2) * (2 * |Real.sinh γ| + 1 / 2)) / 2) :=
          mul_le_mul_of_nonneg_left habs_inv (by linarith)
      _ = (|Real.sinh γ| + 1 / 4) / 4 * ε ^ 2 := by ring

/-- Local macroscopic-window $O(\epsilon)$ two-scale profile approximation for $\psi^+$ holding
for both $\alpha = 1$ (decaying, bulk-localized) and $\alpha = -1$ (growing, skin-localized) on
every window $|\epsilon n| \le R$. -/
theorem exactDefectEigenvectorPlus_asymptotic_window {γ α R : ℝ} (hγ : 0 < γ)
    (hα : α ^ 2 = 1) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℤ, ε * |(n : ℝ)| ≤ R →
      |exactDefectEigenvectorPlus γ α ε n -
        modifiedStandingModePlus γ n * effectiveEnvelope γ α (ε * n)| ≤ C * ε := by
  obtain ⟨c2, hc2, happrox⟩ := decayRate_signed_linear_approx hγ hα
  have habs_α : |α| = 1 := by
    have h1 : |α| ^ 2 = 1 := by rw [sq_abs, hα]
    nlinarith [abs_nonneg α]
  have hcosh_ge1 : 1 ≤ Real.cosh γ := Real.one_le_cosh γ
  refine ⟨Real.exp (R / 2) * c2 * R + 1, by positivity, fun ε hε0 hε1 n hwin ↦ ?_⟩
  obtain ⟨hkap, herr⟩ := happrox ε hε0 hε1
  have habs_env : effectiveEnvelope γ α (ε * (n : ℝ)) =
      Real.exp (-(α * ε / (2 * Real.cosh γ)) * |(n : ℝ)|) := by
    rw [effectiveEnvelope_apply, abs_mul, abs_of_pos hε0]; congr 1; ring
  rw [exactDefectEigenvectorPlus_apply, habs_env, ← mul_sub, abs_mul]
  set x := |(n : ℝ)|; have hx : 0 ≤ x := abs_nonneg _
  set a := (exactDecayRate γ α ε - γ) * x
  set b := (α * ε / (2 * Real.cosh γ)) * x
  have ha_ge : -(R / 2) ≤ a := by
    have habs_a : |a| ≤ R / 2 := by
      rw [abs_mul, abs_of_nonneg hx]
      calc |exactDecayRate γ α ε - γ| * x ≤ (ε / 2) * x :=
            mul_le_mul_of_nonneg_right hkap hx
        _ = (ε * x) / 2 := by ring
        _ ≤ R / 2 := by linarith
    exact (abs_le.mp habs_a).1
  have hb_ge : -(R / 2) ≤ b := by
    have habs_b : |b| ≤ R / 2 := by
      rw [abs_mul, abs_of_nonneg hx, abs_div, abs_mul, habs_α, one_mul, abs_of_pos hε0,
        abs_of_pos (by linarith : 0 < 2 * Real.cosh γ)]
      have hdiv : ε / (2 * Real.cosh γ) ≤ ε / 2 :=
        div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith)
      calc (ε / (2 * Real.cosh γ)) * x ≤ (ε / 2) * x := mul_le_mul_of_nonneg_right hdiv hx
        _ = (ε * x) / 2 := by ring
        _ ≤ R / 2 := by linarith
    exact (abs_le.mp habs_b).1
  have hexp_diff : |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (R / 2) * |a - b| := by
    simpa only [neg_neg] using abs_exp_neg_sub_exp_neg_le ha_ge hb_ge
  have hdiff_eq : |a - b| = |exactDecayRate γ α ε - γ - α * ε / (2 * Real.cosh γ)| * x := by
    dsimp only [a, b]; rw [← sub_mul, abs_mul, abs_of_nonneg hx]
  have hneg_a : -a = -(exactDecayRate γ α ε - γ) * x := by dsimp only [a]; ring
  have hneg_b : -b = -(α * ε / (2 * Real.cosh γ)) * x := by dsimp only [b]; ring
  rw [← hneg_a, ← hneg_b]
  calc |modifiedStandingModePlus γ n| * |Real.exp (-a) - Real.exp (-b)|
      ≤ 1 * (Real.exp (R / 2) * |a - b|) :=
        mul_le_mul (abs_modifiedStandingModePlus_le hγ n) hexp_diff (abs_nonneg _) zero_le_one
    _ = Real.exp (R / 2) * (|exactDecayRate γ α ε - γ - α * ε / (2 * Real.cosh γ)| * x) := by
        rw [one_mul, hdiff_eq]
    _ ≤ Real.exp (R / 2) * (c2 * ε ^ 2 * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right herr hx) (Real.exp_pos _).le
    _ = Real.exp (R / 2) * c2 * (ε * x) * ε := by ring
    _ ≤ Real.exp (R / 2) * c2 * R * ε := by
        have h1 : Real.exp (R / 2) * c2 * (ε * x) ≤ Real.exp (R / 2) * c2 * R :=
          mul_le_mul_of_nonneg_left hwin (by positivity)
        exact mul_le_mul_of_nonneg_right h1 hε0.le
    _ ≤ (Real.exp (R / 2) * c2 * R + 1) * ε := by linarith

/-- Local macroscopic-window $O(\epsilon)$ two-scale profile approximation for $\psi^-$ holding
for both $\alpha = 1$ (decaying, bulk-localized) and $\alpha = -1$ (growing, skin-localized) on
every window $|\epsilon n| \le R$. -/
theorem exactDefectEigenvectorMinus_asymptotic_window {γ α R : ℝ} (hγ : 0 < γ)
    (hα : α ^ 2 = 1) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℤ, ε * |(n : ℝ)| ≤ R →
      |exactDefectEigenvectorMinus γ α ε n -
        modifiedStandingModeMinus γ n * effectiveEnvelope γ α (ε * n)| ≤ C * ε := by
  obtain ⟨C, hC, hplus⟩ := exactDefectEigenvectorPlus_asymptotic_window hγ hα hR
  refine ⟨C, hC, fun ε hε0 hε1 n hwin ↦ ?_⟩
  rw [show exactDefectEigenvectorMinus γ α ε n -
      modifiedStandingModeMinus γ n * effectiveEnvelope γ α (ε * n) =
      (-1 : ℝ) ^ n * (exactDefectEigenvectorPlus γ α ε n -
        modifiedStandingModePlus γ n * effectiveEnvelope γ α (ε * n)) by
      rw [exactDefectEigenvectorMinus_eq_neg_one_zpow_mul, modifiedStandingModeMinus_eq]; ring,
    abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  exact hplus ε hε0 hε1 n hwin

/-! ### Repaired $O(\epsilon^3)$ Eigenvalue Expansion and $O(\epsilon^2)$ Erratum -/

private lemma sqrt_defect_taylor_bound {γ α : ℝ} (hα : α ^ 2 = 1) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 →
      |Real.sqrt (4 + (2 * Real.sinh γ + α * ε) ^ 2) -
        (2 * Real.cosh γ + ε * α * Real.tanh γ + ε ^ 2 * (1 / (4 * Real.cosh γ ^ 3)))| ≤
        C * |ε| ^ 3 := by
  have hc_pos := Real.cosh_pos γ; have hc_ge1 := Real.one_le_cosh γ
  set C := (|Real.tanh γ| / (2 * Real.cosh γ ^ 3) + 1 / (16 * Real.cosh γ ^ 6)) / 3
  refine ⟨C, by positivity, fun ε hε ↦ ?_⟩
  set S := Real.sqrt (4 + (2 * Real.sinh γ + α * ε) ^ 2)
  set P := 2 * Real.cosh γ + ε * α * Real.tanh γ + ε ^ 2 * (1 / (4 * Real.cosh γ ^ 3))
  have hS_ge2 : 2 ≤ S :=
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ S := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (2 * Real.sinh γ + α * ε)])
  have habs_α : |α| = 1 := by
    have h1 : |α| ^ 2 = 1 := by rw [sq_abs, hα]
    nlinarith [abs_nonneg α]
  have habs_tanh : |Real.tanh γ| ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
    exact (abs_lt.mpr ⟨by linarith [Real.sinh_lt_cosh (-γ), Real.sinh_neg γ, Real.cosh_neg γ],
      Real.sinh_lt_cosh γ⟩).le
  have hP_ge1 : 1 ≤ P := by
    have hlin : |ε * α * Real.tanh γ| ≤ 1 := by
      rw [abs_mul, abs_mul, habs_α, mul_one]; nlinarith [abs_nonneg ε, abs_nonneg (Real.tanh γ)]
    have hquad : 0 ≤ ε ^ 2 * (1 / (4 * Real.cosh γ ^ 3)) := by positivity
    linarith [(abs_le.mp hlin).1]
  have hSP_ge3 : 3 ≤ S + P := by linarith
  have hpoly_id : S ^ 2 - P ^ 2 =
      -(ε ^ 3 * (α * Real.tanh γ / (2 * Real.cosh γ ^ 3))) -
        ε ^ 4 * (1 / (16 * Real.cosh γ ^ 6)) := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 4 + (2 * Real.sinh γ + α * ε) ^ 2)]
    dsimp only [P]; rw [Real.tanh_eq_sinh_div_cosh]
    have hch2 : Real.cosh γ ^ 2 = 1 + Real.sinh γ ^ 2 := Real.cosh_sq' γ
    have hch6 : Real.cosh γ ^ 6 = (1 + Real.sinh γ ^ 2) ^ 3 := by
      calc Real.cosh γ ^ 6 = (Real.cosh γ ^ 2) ^ 3 := by ring
        _ = (1 + Real.sinh γ ^ 2) ^ 3 := by rw [hch2]
    field_simp [hc_pos.ne']; rw [hch6, hch2]; ring_nf; rw [hα]; ring
  have hSP_diff : |S - P| = |S ^ 2 - P ^ 2| / (S + P) := by
    rw [← show (S - P) * (S + P) = S ^ 2 - P ^ 2 by ring, abs_mul,
      abs_of_pos (by linarith : 0 < S + P), mul_div_cancel_right₀ _ (by linarith : S + P ≠ 0)]
  have hnum_bound : |S ^ 2 - P ^ 2| ≤
      (|Real.tanh γ| / (2 * Real.cosh γ ^ 3) + 1 / (16 * Real.cosh γ ^ 6)) * |ε| ^ 3 := by
    rw [hpoly_id]
    have h1 : |-(ε ^ 3 * (α * Real.tanh γ / (2 * Real.cosh γ ^ 3)))| =
        (|Real.tanh γ| / (2 * Real.cosh γ ^ 3)) * |ε| ^ 3 := by
      rw [abs_neg, abs_mul, abs_pow, abs_div, abs_mul, habs_α, one_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.cosh γ ^ 3)]; ring
    have h2 : |ε ^ 4 * (1 / (16 * Real.cosh γ ^ 6))| ≤
        (1 / (16 * Real.cosh γ ^ 6)) * |ε| ^ 3 := by
      rw [abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 1 / (16 * Real.cosh γ ^ 6))]
      have hpow4 : |ε| ^ 4 ≤ |ε| ^ 3 := by
        rw [show |ε| ^ 4 = |ε| ^ 3 * |ε| by ring]; nlinarith [pow_nonneg (abs_nonneg ε) 3]
      calc |ε| ^ 4 * (1 / (16 * Real.cosh γ ^ 6))
          ≤ |ε| ^ 3 * (1 / (16 * Real.cosh γ ^ 6)) :=
            mul_le_mul_of_nonneg_right hpow4 (by positivity)
        _ = (1 / (16 * Real.cosh γ ^ 6)) * |ε| ^ 3 := mul_comm _ _
    linarith [abs_sub (-(ε ^ 3 * (α * Real.tanh γ / (2 * Real.cosh γ ^ 3))))
      (ε ^ 4 * (1 / (16 * Real.cosh γ ^ 6)))]
  rw [hSP_diff]
  calc |S ^ 2 - P ^ 2| / (S + P)
      ≤ |S ^ 2 - P ^ 2| / 3 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hSP_ge3
    _ ≤ ((|Real.tanh γ| / (2 * Real.cosh γ ^ 3) + 1 / (16 * Real.cosh γ ^ 6)) * |ε| ^ 3) / 3 :=
        div_le_div_of_nonneg_right hnum_bound (by norm_num)
    _ = C * |ε| ^ 3 := by ring

/-- Rigorous $O(\epsilon^3)$ asymptotic expansion of $E^+$ for $\alpha^2 = 1$. -/
theorem exactDefectEigenvaluePlus_asymptotic_expansion {v γ α : ℝ} (hα : α ^ 2 = 1) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 →
      |exactDefectEigenvaluePlus v γ α ε -
        (v + 2 * Real.cosh γ + ε * α * Real.tanh γ + ε ^ 2 * (1 / (4 * Real.cosh γ ^ 3)))| ≤
        C * |ε| ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := sqrt_defect_taylor_bound (γ := γ) hα
  refine ⟨C, hC, fun ε hε ↦ ?_⟩
  rw [exactDefectEigenvaluePlus_eq_sqrt]; convert hbound ε hε using 2; ring

/-- Rigorous $O(\epsilon^3)$ asymptotic expansion of $E^-$ for $\alpha^2 = 1$. -/
theorem exactDefectEigenvalueMinus_asymptotic_expansion {v γ α : ℝ} (hα : α ^ 2 = 1) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 →
      |exactDefectEigenvalueMinus v γ α ε -
        (v - 2 * Real.cosh γ - ε * α * Real.tanh γ - ε ^ 2 * (1 / (4 * Real.cosh γ ^ 3)))| ≤
        C * |ε| ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := sqrt_defect_taylor_bound (γ := γ) hα
  refine ⟨C, hC, fun ε hε ↦ ?_⟩
  rw [exactDefectEigenvalueMinus_eq_sqrt,
    show v - Real.sqrt (4 + (2 * Real.sinh γ + α * ε) ^ 2) -
        (v - 2 * Real.cosh γ - ε * α * Real.tanh γ - ε ^ 2 * (1 / (4 * Real.cosh γ ^ 3))) =
        -(Real.sqrt (4 + (2 * Real.sinh γ + α * ε) ^ 2) -
          (2 * Real.cosh γ + ε * α * Real.tanh γ + ε ^ 2 * (1 / (4 * Real.cosh γ ^ 3)))) by
      ring, abs_neg]
  exact hbound ε hε

/-- Quantitative verification of the $O(\epsilon^2)$ eigenvalue coefficient discrepancy in
`arXiv:2403.12546v1` for $\gamma > 0$ and $\alpha^2 = 1$. -/
theorem erratum_second_order_eigenvalue_discrepancy {v γ α : ℝ} (hγ : 0 < γ) (hα : α ^ 2 = 1) :
    1 / (4 * Real.cosh γ ^ 3) ≠ 1 / (4 * Real.cosh γ) ∧
      Filter.Tendsto
        (fun ε ↦
          (exactDefectEigenvaluePlus v γ α ε -
            (v + 2 * Real.cosh γ + ε * α * Real.tanh γ + ε ^ 2 * (1 / (4 * Real.cosh γ)))) /
            ε ^ 2)
        (nhdsWithin 0 {0}ᶜ)
        (nhds (-((Real.tanh γ) ^ 2 / (4 * Real.cosh γ)))) := by
  have hc_pos := Real.cosh_pos γ; have hc_gt1 := Real.one_lt_cosh.mpr hγ.ne'
  refine ⟨?_, ?_⟩
  · intro heq; rw [div_eq_div_iff (by positivity) (by positivity)] at heq
    nlinarith [sq_pos_of_pos hc_pos]
  · obtain ⟨C, hC, hexp⟩ := exactDefectEigenvaluePlus_asymptotic_expansion (v := v) (γ := γ) hα
    have hcoeff : 1 / (4 * Real.cosh γ ^ 3) - 1 / (4 * Real.cosh γ) =
        -((Real.tanh γ) ^ 2 / (4 * Real.cosh γ)) := by
      have hid := one_sub_tanh_sq γ; field_simp [hc_pos.ne'] at hid ⊢; linarith
    have hcont : Continuous (fun ε : ℝ ↦ C * |ε|) := continuous_const.mul continuous_abs
    have hlim0 : Filter.Tendsto (fun ε : ℝ ↦ C * |ε|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Metric.tendsto_nhds] at hlim0 ⊢; intro δ hδ
    have hev1 : ∀ᶠ ε : ℝ in nhdsWithin 0 {0}ᶜ, |ε| ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)] with ε hε
      have hb := Metric.mem_ball.mp hε; rw [Real.dist_eq, sub_zero] at hb; exact hb.le
    filter_upwards [hev1, eventually_mem_nhdsWithin, hlim0 δ hδ] with ε hε1 hε0 hCε
    have hε_ne : ε ≠ 0 := hε0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ C * |ε|)] at hCε
    have hsplit : (exactDefectEigenvaluePlus v γ α ε -
          (v + 2 * Real.cosh γ + ε * α * Real.tanh γ + ε ^ 2 * (1 / (4 * Real.cosh γ)))) /
          ε ^ 2 - (-((Real.tanh γ) ^ 2 / (4 * Real.cosh γ))) =
          (exactDefectEigenvaluePlus v γ α ε -
            (v + 2 * Real.cosh γ + ε * α * Real.tanh γ +
              ε ^ 2 * (1 / (4 * Real.cosh γ ^ 3)))) / ε ^ 2 := by
      rw [← hcoeff]; field_simp [hε_ne]; ring
    rw [Real.dist_eq, hsplit, abs_div, abs_pow, div_lt_iff₀ (sq_pos_of_pos (abs_pos.mpr hε_ne))]
    have hb := hexp ε hε1; have hcube : C * |ε| ^ 3 = (C * |ε|) * |ε| ^ 2 := by ring
    linarith [mul_lt_mul_of_pos_right hCε (sq_pos_of_pos (abs_pos.mpr hε_ne))]

end

end Papers.arxiv_2403_12546
