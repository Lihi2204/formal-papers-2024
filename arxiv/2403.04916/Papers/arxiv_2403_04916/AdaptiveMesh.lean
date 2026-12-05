module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "Numerical solution of FDE-IVPs by using Fractional HBVMs: the fhbvm code",
   arXiv:2403.04916 (v1), https://arxiv.org/abs/2403.04916, DOI:
   https://doi.org/10.1007/s11075-024-01884-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04916.PiecewiseVolterra

/-!
# Adaptive Graded Time Meshes and Doubled-Mesh Error Estimation

Formalizes Sections 3.1 and 3.3 of L. Brugnano, G. Gurioli, and F. Iavernaro,
*Numerical solution of FDE-IVPs by using Fractional HBVMs: the `fhbvm` code*
(`arXiv:2403.04916v1`, `fhbvm_code1.tex`):

1. **Error norm & adaptive mesh selection (Section 3.1)**:
   mixed relative-absolute $L^\infty$ error norm, two-subinterval test graded
   mesh, initial graded step / ratio guess / step count formulas
   (`\label{h1ell}`–`\label{N}`), Remark 4 bounds, and Remark 5 uniform
   fallback.
2. **Fixed-point iteration & Theorem 1 (Section 3.1)**:
   fixed-point iteration map `meshRatioPsi`, total-time equation equivalence, monotonicity,
   asymptotic derivative vanishing, strict concavity, unique fixed
   point `meshRatioFixedPoint`, global monotone convergence
   `tendsto_meshRatioIter_meshRatioFixedPoint`, and adaptive parameter
   specialization `adaptiveGradedMesh_exists_and_converges`.
3. **Doubled-mesh error estimation (Section 3.3)**:
   exact doubled-mesh step and node alignment for both uniform and graded meshes.

## Main declarations

- `uniformCandidateStep`, `twoStepTestMesh_steps`, `twoStepTestMesh_totalTime`,
  `mixedRelErrorNorm`, `mixedRelErrorNorm_le_iff`, `mixedRelErrorNorm_eq_zero_iff`,
  `initialGradedStep`, `initialRatioGuess`, `gradedStepCount`,
  `initialRatioGuess_compatibility`, `gradedStepCount_bounds`.
- `meshRatioPsi`, `meshRatioIter`, `gradedTotalTime_eq_iff_meshRatioPsi_eq`,
  `one_lt_deriv_meshRatioPsi_one`, `existsUnique_fixedPoint_meshRatioPsi`, `meshRatioFixedPoint`,
  `tendsto_meshRatioIter_meshRatioFixedPoint`, `adaptiveGradedMesh_exists_and_converges`,
  `uniformFallback_totalTime`.
- `doubledGradedRatio`, `doubledGradedStep`, `uniformMesh_node_double`,
  `gradedMesh_node_double`, `gradedMesh_totalTime_double`.

## Source correspondence

* `fhbvm_code1.tex`:
  - Section 3.1 (`\label{graduni}`, `\label{hmax}`–`\label{iter}`, Remarks 4–5).
  - Section 3.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_04916

open Filter Set
open scoped Topology

/-! ### 1. Adaptive Mesh Selection, Mixed Error Norm, and Theorem 1 -/

section AdaptiveMesh

/-- Initial uniform candidate step size $h = T / M$. -/
noncomputable def uniformCandidateStep (T : ℝ) (M : ℕ) : ℝ := T / (M : ℝ)

/-- Definitional unfolding of `uniformCandidateStep`. -/
lemma uniformCandidateStep_def (T : ℝ) (M : ℕ) :
    uniformCandidateStep T M = T / (M : ℝ) := rfl

/-- Positivity of `uniformCandidateStep T M` when $0 < T$ and $0 < M$. -/
theorem uniformCandidateStep_pos {T : ℝ} {M : ℕ} (hT : 0 < T) (hM : 0 < M) :
    0 < uniformCandidateStep T M := div_pos hT (Nat.cast_pos.mpr hM)

/-- The 2-subinterval test graded mesh on $[0, h]$ with $r = 3$ and initial step $h / 4$ has step
sizes $h / 4$ and $3h / 4$. -/
theorem twoStepTestMesh_steps {h : ℝ} (hh : 0 < h) :
    let M := gradedMesh (h / 4) 3 2 (by linarith) (by norm_num)
    M.step 0 = h / 4 ∧ M.step 1 = 3 * h / 4 := by
  refine ⟨?_, ?_⟩
  · simp [gradedMesh_step]
  · simp only [gradedMesh_step, Fin.val_one, pow_one]; ring

/-- The 2-subinterval test graded mesh on $[0, h]$ with $r = 3$ and initial step $h / 4$ has total
time $h$. -/
theorem twoStepTestMesh_totalTime {h : ℝ} (hh : 0 < h) :
    (gradedMesh (h / 4) 3 2 (by linarith) (by norm_num)).totalTime = h := by
  rw [gradedMesh_totalTime_of_ne_one (by linarith) (by norm_num) (by norm_num)]
  ring

/-- Componentwise mixed relative-absolute $L^\infty$ error norm
$\|(y_1 - y_2)./(1 + |y_2|)\|_\infty$. Returns `0` when $m = 0$. -/
noncomputable def mixedRelErrorNorm {m : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ↑(Finset.univ.sup fun j : Fin m ↦ ‖y₁ j - y₂ j‖₊ / (1 + ‖y₂ j‖₊))

/-- Definitional unfolding of `mixedRelErrorNorm`. -/
lemma mixedRelErrorNorm_def {m : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    mixedRelErrorNorm y₁ y₂ =
      ↑(Finset.univ.sup fun j : Fin m ↦ ‖y₁ j - y₂ j‖₊ / (1 + ‖y₂ j‖₊)) := rfl

/-- Nonnegativity of `mixedRelErrorNorm`. -/
theorem mixedRelErrorNorm_nonneg {m : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ mixedRelErrorNorm y₁ y₂ :=
  NNReal.coe_nonneg _

/-- `mixedRelErrorNorm` vanishes at $m = 0$. -/
@[simp, grind =] theorem mixedRelErrorNorm_zero_dim (y₁ y₂ : EuclideanSpace ℝ (Fin 0)) :
    mixedRelErrorNorm y₁ y₂ = 0 := by
  simp [mixedRelErrorNorm_def]

/-- `mixedRelErrorNorm y₁ y₂ ≤ tol` iff every componentwise mixed error satisfies
$|y_{1,j} - y_{2,j}| / (1 + |y_{2,j}|) \le \mathrm{tol}$ (for $0 \le \mathrm{tol}$). -/
theorem mixedRelErrorNorm_le_iff {m : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m)) {tol : ℝ}
    (htol : 0 ≤ tol) :
    mixedRelErrorNorm y₁ y₂ ≤ tol ↔
      ∀ j : Fin m, |y₁ j - y₂ j| / (1 + |y₂ j|) ≤ tol := by
  let t : NNReal := ⟨tol, htol⟩
  have ht : (t : ℝ) = tol := rfl
  rw [mixedRelErrorNorm_def, ← ht, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left, ← NNReal.coe_le_coe, NNReal.coe_div,
    NNReal.coe_add, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs, ht]

/-- Upper bound for each componentwise mixed error in terms of `mixedRelErrorNorm`. -/
theorem component_le_mixedRelErrorNorm {m : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    |y₁ j - y₂ j| / (1 + |y₂ j|) ≤ mixedRelErrorNorm y₁ y₂ :=
  (mixedRelErrorNorm_le_iff y₁ y₂ (mixedRelErrorNorm_nonneg y₁ y₂)).mp le_rfl j

/-- Lower bound for `mixedRelErrorNorm`: `c ≤ mixedRelErrorNorm y₁ y₂` iff `c ≤ 0` or some
component error is at least `c`. -/
theorem le_mixedRelErrorNorm_iff {m : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m)) {c : ℝ} :
    c ≤ mixedRelErrorNorm y₁ y₂ ↔
      c ≤ 0 ∨ ∃ j : Fin m, c ≤ |y₁ j - y₂ j| / (1 + |y₂ j|) := by
  constructor
  · intro hc
    by_cases hm : m = 0
    · subst hm; left; simpa using hc
    · right
      have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
      let g : Fin m → NNReal := fun j ↦ ‖y₁ j - y₂ j‖₊ / (1 + ‖y₂ j‖₊)
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne g
      refine ⟨j, ?_⟩
      have hcoe : (g j : ℝ) = |y₁ j - y₂ j| / (1 + |y₂ j|) := by
        simp [g, coe_nnNorm, Real.norm_eq_abs]
      rw [← hcoe, ← hj]
      exact hc
  · rintro (hc | ⟨j, hj⟩)
    · exact hc.trans (mixedRelErrorNorm_nonneg y₁ y₂)
    · exact hj.trans (component_le_mixedRelErrorNorm y₁ y₂ j)

/-- `mixedRelErrorNorm y₁ y₂ = 0` iff `y₁ = y₂`. -/
@[simp, grind =] theorem mixedRelErrorNorm_eq_zero_iff {m : ℕ}
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : mixedRelErrorNorm y₁ y₂ = 0 ↔ y₁ = y₂ := by
  constructor
  · intro h
    have hall := (mixedRelErrorNorm_le_iff y₁ y₂ le_rfl).mp h.le
    ext j
    have hden : 0 < 1 + |y₂ j| := by positivity
    have hzero : |y₁ j - y₂ j| / (1 + |y₂ j|) = 0 :=
      le_antisymm (hall j) (div_nonneg (abs_nonneg _) hden.le)
    rw [div_eq_zero_iff] at hzero
    rcases hzero with habs | hzero_den
    · exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    · linarith
  · rintro rfl
    exact le_antisymm ((mixedRelErrorNorm_le_iff y₁ y₁ le_rfl).mpr fun j ↦ by simp)
      (mixedRelErrorNorm_nonneg y₁ y₁)

/-- Adaptive initial graded step $h_1 = 4^{1 - \ell} (T / M)$. -/
noncomputable def initialGradedStep (T : ℝ) (M ℓ : ℕ) : ℝ :=
  (4 : ℝ) ^ (1 - (ℓ : ℤ)) * (T / (M : ℝ))

/-- Definitional unfolding of `initialGradedStep`. -/
lemma initialGradedStep_def (T : ℝ) (M ℓ : ℕ) :
    initialGradedStep T M ℓ = (4 : ℝ) ^ (1 - (ℓ : ℤ)) * (T / (M : ℝ)) := rfl

/-- Positivity of `initialGradedStep T M ℓ` when $0 < T$ and $0 < M$. -/
theorem initialGradedStep_pos {T : ℝ} {M ℓ : ℕ} (hT : 0 < T) (hM : 0 < M) :
    0 < initialGradedStep T M ℓ :=
  mul_pos (zpow_pos (by norm_num) _) (div_pos hT (Nat.cast_pos.mpr hM))

/-- Initial guess for the grading ratio $r_0 = (M - 4^{1 - \ell}) / (M - 1)$. -/
noncomputable def initialRatioGuess (M ℓ : ℕ) : ℝ :=
  ((M : ℝ) - (4 : ℝ) ^ (1 - (ℓ : ℤ))) / ((M : ℝ) - 1)

/-- Definitional unfolding of `initialRatioGuess`. -/
lemma initialRatioGuess_def (M ℓ : ℕ) :
    initialRatioGuess M ℓ = ((M : ℝ) - (4 : ℝ) ^ (1 - (ℓ : ℤ))) / ((M : ℝ) - 1) := rfl

/-- Selected graded step count $N = \lceil 1 + \log_{r_0}(4^{\ell - 1}) \rceil_+$. -/
noncomputable def gradedStepCount (M ℓ : ℕ) : ℕ :=
  ⌈1 + Real.log ((4 : ℝ) ^ (ℓ - 1)) / Real.log (initialRatioGuess M ℓ)⌉₊

/-- Definitional unfolding of `gradedStepCount`. -/
lemma gradedStepCount_def (M ℓ : ℕ) :
    gradedStepCount M ℓ =
      ⌈1 + Real.log ((4 : ℝ) ^ (ℓ - 1)) / Real.log (initialRatioGuess M ℓ)⌉₊ := rfl

/-- Strict inequality $1 < r_0$ for `initialRatioGuess M ℓ` when $1 < M$ and $1 < \ell$. -/
theorem one_lt_initialRatioGuess {M ℓ : ℕ} (hM : 1 < M) (hℓ : 1 < ℓ) :
    1 < initialRatioGuess M ℓ := by
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (1 : ℝ) < M := Nat.one_lt_cast.mpr hM
    linarith
  have hpow_lt : (4 : ℝ) ^ (1 - (ℓ : ℤ)) < 1 := by
    have hexp : 1 - (ℓ : ℤ) < 0 := by omega
    have h1 : (1 : ℝ) < (4 : ℝ) ^ (-(1 - (ℓ : ℤ))) :=
      one_lt_zpow₀ (by norm_num) (Int.neg_pos.mpr hexp)
    rw [zpow_neg] at h1
    have hinv := inv_lt_one_of_one_lt₀ h1
    rwa [inv_inv] at hinv
  rw [initialRatioGuess_def, one_lt_div hM1]
  linarith

/-- Compatibility of the unrounded ratio and step-count pair `(r, ν)` with the total-time
equation and final-step matching `4^(1 - ℓ) * r^(ν - 1) = 1`. -/
theorem initialRatioGuess_compatibility {M ℓ : ℕ} {r ν : ℝ} (hM : 1 < M) (hℓ : 1 < ℓ) :
    ((4 : ℝ) ^ (1 - (ℓ : ℤ)) * (r ^ ν - 1) / (r - 1) = (M : ℝ) ∧
        (4 : ℝ) ^ (1 - (ℓ : ℤ)) * r ^ (ν - 1) = 1) ∧ 1 < r ↔
      r = initialRatioGuess M ℓ ∧ ν = 1 + Real.log ((4 : ℝ) ^ (ℓ - 1)) / Real.log r := by
  have hM1 : (M : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < M := Nat.one_lt_cast.mpr hM
    linarith
  have hK_eq : ((4 : ℝ) ^ (1 - (ℓ : ℤ)))⁻¹ = (4 : ℝ) ^ (ℓ - 1) := by
    have hsub : (1 : ℤ) - (ℓ : ℤ) = -((ℓ - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_neg, inv_inv, zpow_natCast]
  have hK_pos : 0 < (4 : ℝ) ^ (1 - (ℓ : ℤ)) := zpow_pos (by norm_num) _
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (ℓ - 1) := pow_pos (by norm_num) _
  have hmul_inv : (4 : ℝ) ^ (1 - (ℓ : ℤ)) * (4 : ℝ) ^ (ℓ - 1) = 1 := by
    rw [← hK_eq, mul_inv_cancel₀ hK_pos.ne']
  constructor
  · rintro ⟨⟨hT, hlast⟩, hr1⟩
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hr_sub_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hlogr_ne : Real.log r ≠ 0 := (Real.log_pos hr1).ne'
    have hrpow_eq : r ^ (ν - 1) = (4 : ℝ) ^ (ℓ - 1) := by
      have h1 : r ^ (ν - 1) = ((4 : ℝ) ^ (1 - (ℓ : ℤ)))⁻¹ :=
        eq_inv_of_mul_eq_one_right (mul_comm ((4 : ℝ) ^ (1 - (ℓ : ℤ))) (r ^ (ν - 1)) ▸ hlast)
      rwa [hK_eq] at h1
    have hrpow_nu : r ^ ν = r * (4 : ℝ) ^ (ℓ - 1) := by
      rw [show r ^ ν = r ^ ((ν - 1) + 1) by ring_nf, Real.rpow_add hr0, Real.rpow_one,
        hrpow_eq, mul_comm]
    have hr_eq : r = initialRatioGuess M ℓ := by
      have hT' : (4 : ℝ) ^ (1 - (ℓ : ℤ)) * (r * (4 : ℝ) ^ (ℓ - 1) - 1) =
          (M : ℝ) * (r - 1) := by
        rw [← hrpow_nu]; exact (div_eq_iff hr_sub_ne).mp hT
      have hT'' : r - (4 : ℝ) ^ (1 - (ℓ : ℤ)) = (M : ℝ) * (r - 1) := by
        calc r - (4 : ℝ) ^ (1 - (ℓ : ℤ))
            = r * ((4 : ℝ) ^ (1 - (ℓ : ℤ)) * (4 : ℝ) ^ (ℓ - 1)) -
                (4 : ℝ) ^ (1 - (ℓ : ℤ)) := by rw [hmul_inv, mul_one]
          _ = (4 : ℝ) ^ (1 - (ℓ : ℤ)) * (r * (4 : ℝ) ^ (ℓ - 1) - 1) := by ring
          _ = (M : ℝ) * (r - 1) := hT'
      rw [initialRatioGuess_def]
      exact eq_div_of_mul_eq hM1 (by linarith)
    have hnu_eq : ν = 1 + Real.log ((4 : ℝ) ^ (ℓ - 1)) / Real.log r := by
      have hlog : Real.log (r ^ (ν - 1)) = Real.log ((4 : ℝ) ^ (ℓ - 1)) :=
        congrArg Real.log hrpow_eq
      rw [Real.log_rpow hr0] at hlog
      linarith [(eq_div_iff hlogr_ne).mpr hlog]
    exact ⟨hr_eq, hnu_eq⟩
  · rintro ⟨rfl, rfl⟩
    have hr1 : 1 < initialRatioGuess M ℓ := one_lt_initialRatioGuess hM hℓ
    have hr0 : 0 < initialRatioGuess M ℓ := zero_lt_one.trans hr1
    have hlogr_pos : 0 < Real.log (initialRatioGuess M ℓ) := Real.log_pos hr1
    have hr_sub_ne : initialRatioGuess M ℓ - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hrpow_eq : (initialRatioGuess M ℓ) ^
        (Real.log ((4 : ℝ) ^ (ℓ - 1)) / Real.log (initialRatioGuess M ℓ)) =
        (4 : ℝ) ^ (ℓ - 1) := by
      rw [Real.rpow_def_of_pos hr0, mul_div_cancel₀ _ hlogr_pos.ne', Real.exp_log h4pos]
    have hlast : (4 : ℝ) ^ (1 - (ℓ : ℤ)) *
        (initialRatioGuess M ℓ) ^
          (1 + Real.log ((4 : ℝ) ^ (ℓ - 1)) / Real.log (initialRatioGuess M ℓ) - 1) = 1 := by
      rw [add_sub_cancel_left, hrpow_eq, hmul_inv]
    have hrpow_nu :
        (initialRatioGuess M ℓ) ^
          (1 + Real.log ((4 : ℝ) ^ (ℓ - 1)) / Real.log (initialRatioGuess M ℓ)) =
        initialRatioGuess M ℓ * (4 : ℝ) ^ (ℓ - 1) := by
      rw [Real.rpow_add hr0, Real.rpow_one, hrpow_eq]
    have hT : (4 : ℝ) ^ (1 - (ℓ : ℤ)) *
        ((initialRatioGuess M ℓ) ^
            (1 + Real.log ((4 : ℝ) ^ (ℓ - 1)) / Real.log (initialRatioGuess M ℓ)) - 1) /
          (initialRatioGuess M ℓ - 1) = (M : ℝ) := by
      rw [hrpow_nu, div_eq_iff hr_sub_ne]
      have hlhs : (4 : ℝ) ^ (1 - (ℓ : ℤ)) * (initialRatioGuess M ℓ * (4 : ℝ) ^ (ℓ - 1) - 1) =
          initialRatioGuess M ℓ - (4 : ℝ) ^ (1 - (ℓ : ℤ)) := by
        calc (4 : ℝ) ^ (1 - (ℓ : ℤ)) * (initialRatioGuess M ℓ * (4 : ℝ) ^ (ℓ - 1) - 1)
            = initialRatioGuess M ℓ * ((4 : ℝ) ^ (1 - (ℓ : ℤ)) * (4 : ℝ) ^ (ℓ - 1)) -
                (4 : ℝ) ^ (1 - (ℓ : ℤ)) := by ring
          _ = initialRatioGuess M ℓ - (4 : ℝ) ^ (1 - (ℓ : ℤ)) := by rw [hmul_inv, mul_one]
      have hr0_eq : initialRatioGuess M ℓ * ((M : ℝ) - 1) =
          (M : ℝ) - (4 : ℝ) ^ (1 - (ℓ : ℤ)) := by
        rw [initialRatioGuess_def, div_mul_cancel₀ _ hM1]
      linarith
    exact ⟨⟨hT, hlast⟩, hr1⟩

/-- For $M > 1$ and $\ell > 1$, the adaptive graded step count
$N = \lceil 1 + \log_{r_0}(4^{\ell - 1}) \rceil_+$ satisfies $2 \le N < 4^{\ell - 1} M$. -/
theorem gradedStepCount_bounds {M ℓ : ℕ} (hM : 1 < M) (hℓ : 1 < ℓ) :
    2 ≤ gradedStepCount M ℓ ∧ gradedStepCount M ℓ < 4 ^ (ℓ - 1) * M := by
  let K : ℝ := (4 : ℝ) ^ (ℓ - 1)
  have hK4 : (4 : ℝ) ≤ K := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ (ℓ - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK_pos : 0 < K := by linarith
  have hM2 : (2 : ℝ) ≤ M := Nat.cast_le.mpr hM
  have hr1 : 1 < initialRatioGuess M ℓ := one_lt_initialRatioGuess hM hℓ
  have hlogr_pos : 0 < Real.log (initialRatioGuess M ℓ) := Real.log_pos hr1
  have hlogK_pos : 0 < Real.log K := Real.log_pos (by linarith)
  have hlower : 2 ≤ gradedStepCount M ℓ := by
    rw [gradedStepCount_def]
    exact Nat.lt_ceil.mpr (by simp only [Nat.cast_one]; linarith [div_pos hlogK_pos hlogr_pos])
  have hK_inv : (4 : ℝ) ^ (1 - (ℓ : ℤ)) = K⁻¹ := by
    have hsub : (1 : ℤ) - (ℓ : ℤ) = -((ℓ - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_neg, zpow_natCast]
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hKM1_pos : (0 : ℝ) < K * (M : ℝ) - 1 := by nlinarith
  have hr_eq_inv : (initialRatioGuess M ℓ)⁻¹ =
      (K * ((M : ℝ) - 1)) / (K * (M : ℝ) - 1) := by
    rw [initialRatioGuess_def, hK_inv]
    field_simp [hM1_pos.ne', hK_pos.ne', hKM1_pos.ne']
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hr1))
  rw [Real.log_inv] at hlog_inv
  have hlog_lower : (K - 1) / (K * (M : ℝ) - 1) ≤ Real.log (initialRatioGuess M ℓ) := by
    have h2 : 1 - (initialRatioGuess M ℓ)⁻¹ = (K - 1) / (K * (M : ℝ) - 1) := by
      rw [hr_eq_inv]
      field_simp [hKM1_pos.ne']
      ring
    linarith
  have hlogK_le : Real.log K ≤ K / 2 := by
    have hlogK2 := Real.log_le_sub_one_of_pos (show 0 < K / 2 by linarith)
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h2 : Real.log K = Real.log (K / 2) + Real.log 2 := by
      rw [Real.log_div hK_pos.ne' (by norm_num)]; ring
    linarith
  have hKM2_pos : 0 < K * (M : ℝ) - 2 := by nlinarith
  have hmul_lower : K / 2 < (K * (M : ℝ) - 2) * Real.log (initialRatioGuess M ℓ) := by
    have h1 : (K * (M : ℝ) - 2) * ((K - 1) / (K * (M : ℝ) - 1)) ≤
        (K * (M : ℝ) - 2) * Real.log (initialRatioGuess M ℓ) :=
      mul_le_mul_of_nonneg_left hlog_lower hKM2_pos.le
    have hratio : (6 / 7 : ℝ) ≤ (K * (M : ℝ) - 2) / (K * (M : ℝ) - 1) := by
      have hKM8 : (8 : ℝ) ≤ K * (M : ℝ) := by nlinarith
      rw [le_div_iff₀ hKM1_pos]
      linarith
    have hstep1 : (6 / 7 : ℝ) * (K - 1) ≤
        (K * (M : ℝ) - 2) * ((K - 1) / (K * (M : ℝ) - 1)) := by
      rw [mul_div_assoc', ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hratio (by linarith)
    linarith
  have hdiv : Real.log K / Real.log (initialRatioGuess M ℓ) < K * (M : ℝ) - 2 :=
    (div_lt_iff₀ hlogr_pos).mpr (hlogK_le.trans_lt hmul_lower)
  have hupper_real : (gradedStepCount M ℓ : ℝ) < K * (M : ℝ) := by
    have h0 : 0 ≤ 1 + Real.log K / Real.log (initialRatioGuess M ℓ) :=
      add_nonneg zero_le_one (div_nonneg hlogK_pos.le hlogr_pos.le)
    have hceil := Nat.ceil_lt_add_one h0
    rw [gradedStepCount_def]
    change (⌈1 + Real.log K / Real.log (initialRatioGuess M ℓ)⌉₊ : ℝ) < K * (M : ℝ)
    linarith
  have hupper : gradedStepCount M ℓ < 4 ^ (ℓ - 1) * M := by
    have hcast : ((gradedStepCount M ℓ : ℝ)) < ((4 ^ (ℓ - 1) * M : ℕ) : ℝ) := by
      simpa [K] using hupper_real
    exact Nat.cast_lt.mp hcast
  exact ⟨hlower, hupper⟩

/-- Fixed-point iteration map $\psi(r) = (1 + (r - 1) \beta)^{1 / N}$. -/
noncomputable def meshRatioPsi (N : ℕ) (β r : ℝ) : ℝ :=
  (1 + (r - 1) * β) ^ ((N : ℝ)⁻¹)

/-- Definitional unfolding of `meshRatioPsi`. -/
lemma meshRatioPsi_def (N : ℕ) (β r : ℝ) :
    meshRatioPsi N β r = (1 + (r - 1) * β) ^ ((N : ℝ)⁻¹) := rfl

/-- Fixed-point iterates $r_i = \psi^{[i]}(r_0)$. -/
noncomputable def meshRatioIter (N : ℕ) (β r₀ : ℝ) (i : ℕ) : ℝ :=
  (meshRatioPsi N β)^[i] r₀

/-- Definitional unfolding of `meshRatioIter`. -/
lemma meshRatioIter_def (N : ℕ) (β r₀ : ℝ) (i : ℕ) :
    meshRatioIter N β r₀ i = (meshRatioPsi N β)^[i] r₀ := rfl

/-- Zero-th iterate `meshRatioIter N β r₀ 0 = r₀`. -/
@[simp, grind =] theorem meshRatioIter_zero (N : ℕ) (β r₀ : ℝ) :
    meshRatioIter N β r₀ 0 = r₀ := rfl

/-- Step recurrence `meshRatioIter N β r₀ (i + 1) = meshRatioPsi N β (meshRatioIter N β r₀ i)`. -/
@[simp, grind =] theorem meshRatioIter_succ (N : ℕ) (β r₀ : ℝ) (i : ℕ) :
    meshRatioIter N β r₀ (i + 1) = meshRatioPsi N β (meshRatioIter N β r₀ i) :=
  Function.iterate_succ_apply' (meshRatioPsi N β) i r₀

/-- Equivalence between the graded total-time equation and the fixed-point
equation `meshRatioPsi N (T / h₁) r = r` for $0 < h_1$, $0 < T$, $1 \le N$,
and $1 < r$. -/
theorem gradedTotalTime_eq_iff_meshRatioPsi_eq {h₁ T r : ℝ} {N : ℕ}
    (hh₁ : 0 < h₁) (hT : 0 < T) (hN : 1 ≤ N) (hr : 1 < r) :
    h₁ * (r ^ N - 1) / (r - 1) = T ↔ meshRatioPsi N (T / h₁) r = r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_pos : 0 < T / h₁ := div_pos hT hh₁
  have hbase_pos : 0 < 1 + (r - 1) * (T / h₁) := by positivity
  constructor
  · intro h
    have hrN : r ^ N = 1 + (r - 1) * (T / h₁) := by
      have h1 : h₁ * (r ^ N - 1) = T * (r - 1) := (div_eq_iff hr_sub.ne').mp h
      calc r ^ N = 1 + (r ^ N - 1) := by ring
        _ = 1 + (r - 1) * (T / h₁) := by
          congr 1; field_simp [hh₁.ne']; linarith
    rw [meshRatioPsi_def, ← hrN, ← Real.rpow_natCast r N,
      ← Real.rpow_mul hr0.le, mul_inv_cancel₀ hN0, Real.rpow_one]
  · intro h
    have hpow : (meshRatioPsi N (T / h₁) r) ^ N = r ^ N := congrArg (· ^ N) h
    have hlhs : (meshRatioPsi N (T / h₁) r) ^ N = 1 + (r - 1) * (T / h₁) := by
      rw [meshRatioPsi_def, ← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le,
        inv_mul_cancel₀ hN0, Real.rpow_one]
    rw [hlhs] at hpow
    rw [div_eq_iff hr_sub.ne']
    have hmul : h₁ * (r ^ N - 1) = h₁ * ((1 + (r - 1) * (T / h₁)) - 1) := by rw [← hpow]
    rw [hmul]
    field_simp [hh₁.ne']
    ring

/-- Boundary value $\psi(1) = 1$. -/
@[simp, grind =] theorem meshRatioPsi_one (N : ℕ) (β : ℝ) :
    meshRatioPsi N β 1 = 1 := by
  simp [meshRatioPsi_def]

private lemma hasDerivAt_linear_rpow {β r : ℝ} :
    HasDerivAt (fun x : ℝ ↦ 1 + (x - 1) * β) β r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) * β) (1 * β) r :=
    ((hasDerivAt_id' r).sub_const 1).mul_const β
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + (x - 1) * β) (0 + 1 * β) r :=
    (hasDerivAt_const r (1 : ℝ)).add h1
  exact h2.congr_deriv (by ring)

/-- `HasDerivAt` formula for `meshRatioPsi N β` wherever $1 + (r - 1)\beta > 0$. -/
theorem hasDerivAt_meshRatioPsi {N : ℕ} {β r : ℝ} (hr_pos : 0 < 1 + (r - 1) * β) :
    HasDerivAt (meshRatioPsi N β)
      ((β / (N : ℝ)) * (1 + (r - 1) * β) ^ ((N : ℝ)⁻¹ - 1)) r := by
  have hrpow : HasDerivAt (fun x : ℝ ↦ (1 + (x - 1) * β) ^ ((N : ℝ)⁻¹))
      (β * (N : ℝ)⁻¹ * (1 + (r - 1) * β) ^ ((N : ℝ)⁻¹ - 1)) r :=
    (hasDerivAt_linear_rpow (β := β) (r := r)).rpow_const (Or.inl hr_pos.ne')
  refine hrpow.congr_deriv ?_
  rw [div_eq_mul_inv]

/-- Derivative formula for `meshRatioPsi N β` wherever $1 + (r - 1)\beta > 0$. -/
theorem deriv_meshRatioPsi_eq {N : ℕ} {β r : ℝ} (hr_pos : 0 < 1 + (r - 1) * β) :
    deriv (meshRatioPsi N β) r = (β / (N : ℝ)) * (1 + (r - 1) * β) ^ ((N : ℝ)⁻¹ - 1) :=
  (hasDerivAt_meshRatioPsi hr_pos).deriv

/-- Strict positivity $\psi'(r) > 0$ for $r \ge 1$ when $1 \le N$ and $0 < \beta$. -/
theorem deriv_meshRatioPsi_pos {N : ℕ} (hN : 1 ≤ N) {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) :
    0 < deriv (meshRatioPsi N β) r := by
  have hbase : 0 < 1 + (r - 1) * β := by nlinarith
  rw [deriv_meshRatioPsi_eq hbase]
  exact mul_pos (div_pos hβ (Nat.cast_pos.mpr hN)) (Real.rpow_pos_of_pos hbase _)

/-- Derivative at $r = 1$: $\psi'(1) = \beta / N$. -/
theorem deriv_meshRatioPsi_one (N : ℕ) (β : ℝ) :
    deriv (meshRatioPsi N β) 1 = β / (N : ℝ) := by
  rw [deriv_meshRatioPsi_eq (by norm_num)]
  simp

/-- Initial slope condition $\psi'(1) > 1$ when $1 \le N$ and $N < \beta$. -/
theorem one_lt_deriv_meshRatioPsi_one {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    1 < deriv (meshRatioPsi N β) 1 := by
  rw [deriv_meshRatioPsi_one N β, one_lt_div (Nat.cast_pos.mpr hN)]
  exact hβ

private lemma continuousOn_meshRatioPsi {N : ℕ} {β : ℝ} (hβ : 0 < β) {s : Set ℝ}
    (hs : s ⊆ Ici 1) : ContinuousOn (meshRatioPsi N β) s :=
  ContinuousOn.rpow_const
    (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
    fun r hr ↦ Or.inl (by have h1 : 1 ≤ r := hs hr; positivity)

/-- Strict monotonicity of `meshRatioPsi N β` on $[1, \infty)$ for $1 \le N$ and $0 < \beta$. -/
theorem strictMonoOn_meshRatioPsi {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (meshRatioPsi N β) (Ici 1) :=
  strictMonoOn_of_deriv_pos (convex_Ici 1) (continuousOn_meshRatioPsi hβ Subset.rfl) fun r hr ↦
    deriv_meshRatioPsi_pos hN hβ (by rwa [interior_Ici] at hr : 1 < r).le

/-- Asymptotic vanishing $\lim_{r \to +\infty} \psi'(r) = 0$ when $2 \le N$ and $0 < \beta$. -/
theorem tendsto_deriv_meshRatioPsi_atTop {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    Tendsto (deriv (meshRatioPsi N β)) atTop (𝓝 0) := by
  have hev : deriv (meshRatioPsi N β) =ᶠ[atTop]
      fun r : ℝ ↦ (β / (N : ℝ)) * (1 + (r - 1) * β) ^ (-((1 : ℝ) - (N : ℝ)⁻¹)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [deriv_meshRatioPsi_eq (by nlinarith),
      show (N : ℝ)⁻¹ - 1 = -(1 - (N : ℝ)⁻¹) by ring]
  rw [tendsto_congr' hev]
  have hpos_exp : 0 < 1 - (N : ℝ)⁻¹ := by
    have : (N : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (Nat.cast_le.mpr hN)
    linarith
  have hsub : Tendsto (fun r : ℝ ↦ r - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hlin : Tendsto (fun r : ℝ ↦ 1 + (r - 1) * β) atTop atTop :=
    tendsto_const_nhds.add_atTop (hsub.atTop_mul_const hβ)
  have hrpow : Tendsto (fun r : ℝ ↦ (1 + (r - 1) * β) ^ (-(1 - (N : ℝ)⁻¹))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hpos_exp).comp hlin
  simpa using (tendsto_const_nhds (x := β / (N : ℝ))).mul hrpow

/-- Second derivative formula and strict concavity $\psi''(r) < 0$ for $r \ge 1$ when $2 \le N$
and $0 < \beta$. -/
theorem iteratedDeriv_two_meshRatioPsi_neg {N : ℕ} (hN : 2 ≤ N) {β r : ℝ} (hβ : 0 < β)
    (hr : 1 ≤ r) : iteratedDeriv 2 (meshRatioPsi N β) r < 0 := by
  have hbase : 0 < 1 + (r - 1) * β := by nlinarith
  have hev : deriv (meshRatioPsi N β) =ᶠ[𝓝 r]
      fun x : ℝ ↦ (β / (N : ℝ)) * (1 + (x - 1) * β) ^ ((N : ℝ)⁻¹ - 1) := by
    have hlt : 1 - β⁻¹ < r := by
      have : 0 < (r - (1 - β⁻¹)) * β := by
        calc (r - (1 - β⁻¹)) * β = 1 + (r - 1) * β := by field_simp [hβ.ne']; ring
          _ > 0 := hbase
      exact sub_pos.mp (pos_of_mul_pos_left this hβ.le)
    filter_upwards [Ioi_mem_nhds hlt] with x hx
    have hx_pos : 0 < 1 + (x - 1) * β := by
      calc 1 + (x - 1) * β = (x - (1 - β⁻¹)) * β := by field_simp [hβ.ne']; ring
        _ > 0 := mul_pos (sub_pos.mpr (mem_Ioi.mp hx)) hβ
    exact deriv_meshRatioPsi_eq hx_pos
  have hd : HasDerivAt (fun x : ℝ ↦ (β / (N : ℝ)) * (1 + (x - 1) * β) ^ ((N : ℝ)⁻¹ - 1))
      ((β / (N : ℝ)) * (β * ((N : ℝ)⁻¹ - 1) * (1 + (r - 1) * β) ^ ((N : ℝ)⁻¹ - 2))) r := by
    have hrpow := (hasDerivAt_linear_rpow (β := β) (r := r)).rpow_const
      (p := (N : ℝ)⁻¹ - 1) (Or.inl hbase.ne')
    refine (hrpow.const_mul (β / (N : ℝ))).congr_deriv ?_
    ring_nf
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv]
  have hNinv_lt : (N : ℝ)⁻¹ - 1 < 0 := by
    have : (N : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (Nat.cast_le.mpr hN)
    linarith
  have hcoeff_pos : 0 < β / (N : ℝ) := div_pos hβ (Nat.cast_pos.mpr (by omega))
  have hrpow_pos : 0 < (1 + (r - 1) * β) ^ ((N : ℝ)⁻¹ - 2) := Real.rpow_pos_of_pos hbase _
  nlinarith [mul_neg_of_pos_of_neg (mul_pos hβ hrpow_pos) hNinv_lt]

/-- Strict concavity of `meshRatioPsi N β` on $[1, \infty)$: for $2 \le N$ and $0 < \beta$,
$\psi'$ is strictly antitone on $[1, \infty)$. -/
theorem strictAntiOn_deriv_meshRatioPsi {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (deriv (meshRatioPsi N β)) (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ fun r hr ↦ ?_
  · have hcongr : EqOn (deriv (meshRatioPsi N β))
        (fun x : ℝ ↦ (β / (N : ℝ)) * (1 + (x - 1) * β) ^ ((N : ℝ)⁻¹ - 1)) (Ici 1) :=
      fun x hx ↦ deriv_meshRatioPsi_eq (by nlinarith [mem_Ici.mp hx])
    refine ContinuousOn.congr (continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
      fun x hx ↦ Or.inl (by
        have h1 : 1 ≤ x := hx
        exact (by nlinarith : 0 < 1 + (x - 1) * β).ne'))) hcongr
  · have hr' : 1 < r := by rwa [interior_Ici] at hr
    have hneg := iteratedDeriv_two_meshRatioPsi_neg hN hβ hr'.le
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at hneg

private lemma meshRatioPsi_sub_id_strictAntiOn_of_nonpos {N : ℕ} (hN : 2 ≤ N) {β : ℝ}
    (hβ : 0 < β) {a : ℝ} (ha : 1 ≤ a) (hderiv_a : deriv (meshRatioPsi N β) a ≤ 1) :
    StrictAntiOn (fun r ↦ meshRatioPsi N β r - r) (Ici a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici a)
    ((continuousOn_meshRatioPsi hβ (Ici_subset_Ici.mpr ha)).sub continuousOn_id) fun r hr ↦ ?_
  have har : a < r := by rwa [interior_Ici] at hr
  have hbase : 0 < 1 + (r - 1) * β := by nlinarith
  have hd_psi : HasDerivAt (meshRatioPsi N β)
      ((β / (N : ℝ)) * (1 + (r - 1) * β) ^ ((N : ℝ)⁻¹ - 1)) r :=
    hasDerivAt_meshRatioPsi hbase
  have hd : deriv (fun x ↦ meshRatioPsi N β x - x) r = deriv (meshRatioPsi N β) r - 1 := by
    rw [hd_psi.deriv]
    exact (hd_psi.sub (hasDerivAt_id' r)).deriv
  rw [hd]
  have hlt := strictAntiOn_deriv_meshRatioPsi hN hβ
    (mem_Ici.mpr ha) (mem_Ici.mpr (ha.trans har.le)) har
  linarith

/-- **Existence and uniqueness of the graded mesh ratio fixed point**:
for $N \ge 2$ and $\beta > N$, there exists a unique $\bar r > 1$ with $\psi(\bar r) = \bar r$. -/
theorem existsUnique_fixedPoint_meshRatioPsi {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    ∃! r_bar : ℝ, 1 < r_bar ∧ meshRatioPsi N β r_bar = r_bar := by
  have hβ_pos : 0 < β := lt_trans (Nat.cast_pos.mpr (by omega)) hβ
  have hd1 : 1 < deriv (meshRatioPsi N β) 1 := one_lt_deriv_meshRatioPsi_one (by omega) hβ
  have htend := tendsto_deriv_meshRatioPsi_atTop hN hβ_pos
  obtain ⟨R₀, hR₀⟩ :=
    (htend.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  let R := max R₀ 2
  have hR_gt : 1 < R := lt_max_of_lt_right (by norm_num)
  have hdR_lt : deriv (meshRatioPsi N β) R < 1 / 2 := hR₀ R (le_max_left R₀ 2)
  have hcont_g : ContinuousOn (fun r ↦ meshRatioPsi N β r - r) (Ici 1) :=
    (continuousOn_meshRatioPsi hβ_pos Subset.rfl).sub continuousOn_id
  have hdiff_psi : ∀ r ∈ Ici (1 : ℝ), DifferentiableAt ℝ (meshRatioPsi N β) r := fun r hr ↦
    (hasDerivAt_meshRatioPsi (by nlinarith [mem_Ici.mp hr])).differentiableAt
  have hanti_d := strictAntiOn_deriv_meshRatioPsi hN hβ_pos
  have hcont_d : ContinuousOn (deriv (meshRatioPsi N β)) (Icc 1 R) :=
    ContinuousOn.congr (continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
      fun x hx ↦ Or.inl (by
        have h1 : 1 ≤ x := hx.1
        exact (by nlinarith : 0 < 1 + (x - 1) * β).ne')))
      fun x hx ↦ deriv_meshRatioPsi_eq (by nlinarith [hx.1])
  obtain ⟨r_crit, hr_crit_mem, hr_crit_eq⟩ :=
    intermediate_value_Icc' hR_gt.le hcont_d ⟨by linarith [hdR_lt], hd1.le⟩
  have hr_crit_gt1 : 1 < r_crit := by
    by_contra hle
    have h1 : r_crit = 1 := le_antisymm (not_lt.mp hle) hr_crit_mem.1
    rw [h1] at hr_crit_eq
    linarith
  have hg_pos_on : ∀ r ∈ Ioc 1 r_crit, 0 < meshRatioPsi N β r - r := by
    intro r hr
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun x ↦ meshRatioPsi N β x - x)
      hr.1 (hcont_g.mono Icc_subset_Ici_self)
      (fun x hx ↦ ((hdiff_psi x (mem_Ici.mpr hx.1.le)).sub
        (differentiableAt_id : DifferentiableAt ℝ id x)).differentiableWithinAt)
    have hξ_deriv : deriv (fun x ↦ meshRatioPsi N β x - x) ξ = deriv (meshRatioPsi N β) ξ - 1 :=
      ((hdiff_psi ξ (mem_Ici.mpr hξ_mem.1.le)).hasDerivAt.sub (hasDerivAt_id' ξ)).deriv
    have hdξ_gt : 1 < deriv (meshRatioPsi N β) ξ := by
      rw [← hr_crit_eq]
      exact hanti_d (mem_Ici.mpr hξ_mem.1.le) (mem_Ici.mpr hr_crit_mem.1)
        (hξ_mem.2.trans_le hr.2)
    have hslope : 0 < (meshRatioPsi N β r - r - (meshRatioPsi N β 1 - 1)) / (r - 1) := by
      rw [← hξ_eq, hξ_deriv]; linarith
    simpa [meshRatioPsi_one] using (div_pos_iff_of_pos_right (sub_pos.mpr hr.1)).mp hslope
  have hcrit_pos : 0 < meshRatioPsi N β r_crit - r_crit :=
    hg_pos_on r_crit ⟨hr_crit_gt1, le_rfl⟩
  let M₀ := max R r_crit
  let gM₀ := meshRatioPsi N β M₀ - M₀
  let M_hi := M₀ + 2 * (max gM₀ 0 + 1)
  have hM₀_ge1 : 1 ≤ M₀ := le_trans hr_crit_mem.1 (le_max_right R r_crit)
  have hM_hi_gt : M₀ < M_hi := by dsimp [M_hi]; linarith [le_max_right gM₀ 0]
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_deriv_eq_slope (fun x ↦ meshRatioPsi N β x - x)
    hM_hi_gt (hcont_g.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hM₀_ge1)))
    (fun x hx ↦ ((hdiff_psi x (mem_Ici.mpr (hM₀_ge1.trans hx.1.le))).sub
      (differentiableAt_id : DifferentiableAt ℝ id x)).differentiableWithinAt)
  have hη_deriv : deriv (fun x ↦ meshRatioPsi N β x - x) η = deriv (meshRatioPsi N β) η - 1 :=
    ((hdiff_psi η (mem_Ici.mpr (hM₀_ge1.trans hη_mem.1.le))).hasDerivAt.sub
      (hasDerivAt_id' η)).deriv
  have hdη_lt : deriv (meshRatioPsi N β) η < 1 / 2 :=
    hR₀ η ((le_max_left R₀ 2).trans ((le_max_left R r_crit).trans hη_mem.1.le))
  have hgM_hi_neg : meshRatioPsi N β M_hi - M_hi < 0 := by
    have hslope_lt : (meshRatioPsi N β M_hi - M_hi - gM₀) / (M_hi - M₀) < -(1 / 2) := by
      rw [← hη_eq, hη_deriv]; linarith
    have hdiff_lt := (div_lt_iff₀ (sub_pos.mpr hM_hi_gt)).mp hslope_lt
    have hval : -(1 / 2) * (M_hi - M₀) = -(max gM₀ 0 + 1) := by dsimp [M_hi]; ring
    linarith [le_max_left gM₀ 0]
  have hr_crit_le_Mhi : r_crit ≤ M_hi := (le_max_right R r_crit).trans hM_hi_gt.le
  obtain ⟨r_bar, hr_bar_mem, hr_bar_zero⟩ := intermediate_value_Icc' hr_crit_le_Mhi
    (hcont_g.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr_crit_mem.1)))
    ⟨hgM_hi_neg.le, hcrit_pos.le⟩
  have hr_bar_gt_crit : r_crit < r_bar := by
    rcases eq_or_lt_of_le hr_bar_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨r_bar, ⟨hr_crit_gt1.trans hr_bar_gt_crit, sub_eq_zero.mp hr_bar_zero⟩,
    fun r' ⟨hr'1, hr'fp⟩ ↦ ?_⟩
  rcases lt_trichotomy r' r_bar with hlt | rfl | hgt
  · exfalso
    rcases le_or_gt r' r_crit with hr'_le | hr'_gt
    · linarith [hg_pos_on r' ⟨hr'1, hr'_le⟩]
    · have hanti_g := meshRatioPsi_sub_id_strictAntiOn_of_nonpos hN hβ_pos hr_crit_mem.1
        hr_crit_eq.le
      linarith [hanti_g (mem_Ici.mpr hr'_gt.le) (mem_Ici.mpr hr_bar_gt_crit.le) hlt]
  · rfl
  · exfalso
    have hanti_g := meshRatioPsi_sub_id_strictAntiOn_of_nonpos hN hβ_pos hr_crit_mem.1
      hr_crit_eq.le
    linarith [hanti_g (mem_Ici.mpr hr_bar_gt_crit.le)
      (mem_Ici.mpr (hr_bar_gt_crit.le.trans hgt.le)) hgt]

/-- The unique fixed point $\bar r > 1$ of `meshRatioPsi N β` for $N \ge 2$ and $\beta > N$. -/
noncomputable def meshRatioFixedPoint (N : ℕ) (β : ℝ) (hN : 2 ≤ N) (hβ : (N : ℝ) < β) : ℝ :=
  (existsUnique_fixedPoint_meshRatioPsi hN hβ).exists.choose

/-- Specification of `meshRatioFixedPoint`: $1 < \bar r$ and $\psi(\bar r) = \bar r$. -/
theorem meshRatioFixedPoint_spec (N : ℕ) (β : ℝ) (hN : 2 ≤ N) (hβ : (N : ℝ) < β) :
    1 < meshRatioFixedPoint N β hN hβ ∧
      meshRatioPsi N β (meshRatioFixedPoint N β hN hβ) =
        meshRatioFixedPoint N β hN hβ :=
  (existsUnique_fixedPoint_meshRatioPsi hN hβ).exists.choose_spec

/-- Uniqueness of `meshRatioFixedPoint`: any $r > 1$ satisfying $\psi(r) = r$ equals
`meshRatioFixedPoint N β hN hβ`. -/
theorem eq_meshRatioFixedPoint {N : ℕ} {β r : ℝ} (hN : 2 ≤ N) (hβ : (N : ℝ) < β)
    (hr1 : 1 < r) (hfp : meshRatioPsi N β r = r) :
    r = meshRatioFixedPoint N β hN hβ :=
  (existsUnique_fixedPoint_meshRatioPsi hN hβ).unique ⟨hr1, hfp⟩
    (meshRatioFixedPoint_spec N β hN hβ)

/-- Strict contraction derivative bound $\psi'(\bar r) < 1$ at the unique fixed point. -/
theorem deriv_meshRatioPsi_fixedPoint_lt_one {N : ℕ} {β : ℝ} (hN : 2 ≤ N) (hβ : (N : ℝ) < β) :
    deriv (meshRatioPsi N β) (meshRatioFixedPoint N β hN hβ) < 1 := by
  have hβ_pos : 0 < β := lt_trans (Nat.cast_pos.mpr (by omega)) hβ
  obtain ⟨hr1, hfp⟩ := meshRatioFixedPoint_spec N β hN hβ
  let r_bar := meshRatioFixedPoint N β hN hβ
  have hdiff_g : DifferentiableOn ℝ (fun r ↦ meshRatioPsi N β r - r) (Ioo 1 r_bar) := fun r hr ↦
    ((hasDerivAt_meshRatioPsi (by nlinarith [hr.1])).differentiableAt.sub
      (differentiableAt_id : DifferentiableAt ℝ id r)).differentiableWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun r ↦ meshRatioPsi N β r - r) hr1
    ((continuousOn_meshRatioPsi hβ_pos Icc_subset_Ici_self).sub continuousOn_id) hdiff_g
  have hξ_deriv : deriv (fun r ↦ meshRatioPsi N β r - r) ξ = deriv (meshRatioPsi N β) ξ - 1 := by
    have hd_psi : HasDerivAt (meshRatioPsi N β)
        ((β / (N : ℝ)) * (1 + (ξ - 1) * β) ^ ((N : ℝ)⁻¹ - 1)) ξ :=
      hasDerivAt_meshRatioPsi (by nlinarith [hξ_mem.1])
    rw [hd_psi.deriv]
    exact (hd_psi.sub (hasDerivAt_id' ξ)).deriv
  have hslope_zero :
      (meshRatioPsi N β r_bar - r_bar - (meshRatioPsi N β 1 - 1)) / (r_bar - 1) = 0 := by
    simp [r_bar, hfp, meshRatioPsi_one]
  rw [hslope_zero] at hξ_eq
  have hdξ : deriv (meshRatioPsi N β) ξ = 1 := by linarith
  have hlt := strictAntiOn_deriv_meshRatioPsi hN hβ_pos
    (mem_Ici.mpr hξ_mem.1.le) (mem_Ici.mpr hr1.le) hξ_mem.2
  linarith

/-- Sign of $\psi(r) - r$ on $(1, \bar r)$: $r < \psi(r)$ whenever $1 < r < \bar r$. -/
theorem lt_meshRatioPsi_of_mem_Ioo {N : ℕ} {β r : ℝ} (hN : 2 ≤ N) (hβ : (N : ℝ) < β)
    (hr : r ∈ Ioo 1 (meshRatioFixedPoint N β hN hβ)) : r < meshRatioPsi N β r := by
  have hβ_pos : 0 < β := lt_trans (Nat.cast_pos.mpr (by omega)) hβ
  obtain ⟨hrbar1, hfp⟩ := meshRatioFixedPoint_spec N β hN hβ
  let r_bar := meshRatioFixedPoint N β hN hβ
  have hdiff_g : ∀ x ∈ Ioo 1 r_bar,
      HasDerivAt (fun t ↦ meshRatioPsi N β t - t) (deriv (meshRatioPsi N β) x - 1) x := by
    intro x hx
    have hd_psi : HasDerivAt (meshRatioPsi N β)
        ((β / (N : ℝ)) * (1 + (x - 1) * β) ^ ((N : ℝ)⁻¹ - 1)) x :=
      hasDerivAt_meshRatioPsi (by nlinarith [hx.1])
    rw [hd_psi.deriv]
    exact hd_psi.sub (hasDerivAt_id' x)
  have hcont_g : ContinuousOn (fun t ↦ meshRatioPsi N β t - t) (Icc 1 r_bar) :=
    (continuousOn_meshRatioPsi hβ_pos Icc_subset_Ici_self).sub continuousOn_id
  by_contra hle
  rcases eq_or_lt_of_le (sub_nonpos.mpr (not_lt.mp hle)) with hg0 | hg_neg
  · exact hr.2.ne (eq_meshRatioFixedPoint hN hβ hr.1 (sub_eq_zero.mp hg0))
  · obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_deriv_eq_slope (fun t ↦ meshRatioPsi N β t - t)
      hr.1 (hcont_g.mono (Icc_subset_Icc_right hr.2.le))
      (fun x hx ↦ (hdiff_g x ⟨hx.1, hx.2.trans hr.2⟩).differentiableAt.differentiableWithinAt)
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_deriv_eq_slope (fun t ↦ meshRatioPsi N β t - t)
      hr.2 (hcont_g.mono (Icc_subset_Icc_left hr.1.le))
      (fun x hx ↦ (hdiff_g x ⟨hr.1.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt)
    have hξ₁_deriv : deriv (fun t ↦ meshRatioPsi N β t - t) ξ₁ < 0 := by
      rw [hξ₁_eq]
      exact div_neg_of_neg_of_pos (by simpa [meshRatioPsi_one] using hg_neg) (sub_pos.mpr hr.1)
    have hξ₂_deriv : 0 < deriv (fun t ↦ meshRatioPsi N β t - t) ξ₂ := by
      rw [hξ₂_eq]
      refine div_pos ?_ (sub_pos.mpr hr.2)
      have hsub_eq : (meshRatioPsi N β r_bar - r_bar) - (meshRatioPsi N β r - r) =
          -(meshRatioPsi N β r - r) := by
        dsimp only [r_bar]; rw [hfp, sub_self, zero_sub]
      rw [hsub_eq]
      linarith
    have hd₁_lt : deriv (meshRatioPsi N β) ξ₁ < 1 := by
      rw [(hdiff_g ξ₁ ⟨hξ₁_mem.1, hξ₁_mem.2.trans hr.2⟩).deriv] at hξ₁_deriv; linarith
    have hd₂_gt : 1 < deriv (meshRatioPsi N β) ξ₂ := by
      rw [(hdiff_g ξ₂ ⟨hr.1.trans hξ₂_mem.1, hξ₂_mem.2⟩).deriv] at hξ₂_deriv; linarith
    have hanti_lt := strictAntiOn_deriv_meshRatioPsi hN hβ_pos
      (mem_Ici.mpr hξ₁_mem.1.le) (mem_Ici.mpr (hr.1.le.trans hξ₂_mem.1.le))
      (hξ₁_mem.2.trans hξ₂_mem.1)
    linarith

/-- Sign of $\psi(r) - r$ on $(\bar r, \infty)$: $\psi(r) < r$ whenever $\bar r < r$. -/
theorem meshRatioPsi_lt_of_mem_Ioi {N : ℕ} {β r : ℝ} (hN : 2 ≤ N) (hβ : (N : ℝ) < β)
    (hr : r ∈ Ioi (meshRatioFixedPoint N β hN hβ)) : meshRatioPsi N β r < r := by
  have hβ_pos : 0 < β := lt_trans (Nat.cast_pos.mpr (by omega)) hβ
  obtain ⟨hrbar1, hfp⟩ := meshRatioFixedPoint_spec N β hN hβ
  have hanti_g := meshRatioPsi_sub_id_strictAntiOn_of_nonpos hN hβ_pos hrbar1.le
    (deriv_meshRatioPsi_fixedPoint_lt_one hN hβ).le
  have hlt := hanti_g (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr
  linarith

/-- Invariance of $(1, \bar r)$ under `meshRatioPsi N β`. -/
theorem meshRatioPsi_mem_Ioo {N : ℕ} {β r : ℝ} (hN : 2 ≤ N) (hβ : (N : ℝ) < β)
    (hr : r ∈ Ioo 1 (meshRatioFixedPoint N β hN hβ)) :
    meshRatioPsi N β r ∈ Ioo 1 (meshRatioFixedPoint N β hN hβ) := by
  have hmono := strictMonoOn_meshRatioPsi (by omega : 1 ≤ N)
    (lt_trans (Nat.cast_pos.mpr (by omega)) hβ)
  obtain ⟨hrbar1, hfp⟩ := meshRatioFixedPoint_spec N β hN hβ
  refine ⟨?_, ?_⟩
  · rw [← meshRatioPsi_one N β]
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.1.le) hr.1
  · rw [← hfp]
    exact hmono (mem_Ici.mpr hr.1.le) (mem_Ici.mpr hrbar1.le) hr.2

/-- Invariance of $(\bar r, \infty)$ under `meshRatioPsi N β`. -/
theorem meshRatioPsi_mem_Ioi {N : ℕ} {β r : ℝ} (hN : 2 ≤ N) (hβ : (N : ℝ) < β)
    (hr : r ∈ Ioi (meshRatioFixedPoint N β hN hβ)) :
    meshRatioPsi N β r ∈ Ioi (meshRatioFixedPoint N β hN hβ) := by
  have hmono := strictMonoOn_meshRatioPsi (by omega : 1 ≤ N)
    (lt_trans (Nat.cast_pos.mpr (by omega)) hβ)
  obtain ⟨hrbar1, hfp⟩ := meshRatioFixedPoint_spec N β hN hβ
  change meshRatioFixedPoint N β hN hβ < meshRatioPsi N β r
  rw [← hfp]
  exact hmono (mem_Ici.mpr hrbar1.le) (mem_Ici.mpr (hrbar1.le.trans hr.le)) hr

/-- For $1 < r_0 \le \bar r$, the iterates `meshRatioIter N β r₀` stay in $(1, \bar r]$ and are
monotone increasing. -/
theorem monotone_meshRatioIter_of_le {N : ℕ} {β r₀ : ℝ} (hN : 2 ≤ N) (hβ : (N : ℝ) < β)
    (hr0 : 1 < r₀) (hle : r₀ ≤ meshRatioFixedPoint N β hN hβ) :
    Monotone (meshRatioIter N β r₀) ∧
      ∀ i, meshRatioIter N β r₀ i ∈ Ioc 1 (meshRatioFixedPoint N β hN hβ) := by
  have hmem : ∀ i, meshRatioIter N β r₀ i ∈ Ioc 1 (meshRatioFixedPoint N β hN hβ) := by
    intro i
    induction i with
    | zero => exact ⟨hr0, hle⟩
    | succ i ih =>
      rw [meshRatioIter_succ]
      rcases eq_or_lt_of_le ih.2 with heq | hlt
      · rw [heq, (meshRatioFixedPoint_spec N β hN hβ).2]
        exact ⟨(meshRatioFixedPoint_spec N β hN hβ).1, le_rfl⟩
      · have h := meshRatioPsi_mem_Ioo hN hβ ⟨ih.1, hlt⟩
        exact ⟨h.1, h.2.le⟩
  refine ⟨monotone_nat_of_le_succ fun i ↦ ?_, hmem⟩
  rw [meshRatioIter_succ]
  rcases eq_or_lt_of_le (hmem i).2 with heq | hlt
  · rw [heq, (meshRatioFixedPoint_spec N β hN hβ).2]
  · exact (lt_meshRatioPsi_of_mem_Ioo hN hβ ⟨(hmem i).1, hlt⟩).le

/-- For $\bar r \le r_0$, the iterates `meshRatioIter N β r₀` stay in $[\bar r, \infty)$ and are
antitone decreasing. -/
theorem antitone_meshRatioIter_of_ge {N : ℕ} {β r₀ : ℝ} (hN : 2 ≤ N) (hβ : (N : ℝ) < β)
    (hge : meshRatioFixedPoint N β hN hβ ≤ r₀) :
    Antitone (meshRatioIter N β r₀) ∧
      ∀ i, meshRatioFixedPoint N β hN hβ ≤ meshRatioIter N β r₀ i := by
  have hmem : ∀ i, meshRatioFixedPoint N β hN hβ ≤ meshRatioIter N β r₀ i := by
    intro i
    induction i with
    | zero => exact hge
    | succ i ih =>
      rw [meshRatioIter_succ]
      rcases eq_or_lt_of_le ih with heq | hlt
      · rw [← heq, (meshRatioFixedPoint_spec N β hN hβ).2]
      · exact (meshRatioPsi_mem_Ioi hN hβ hlt).le
  refine ⟨antitone_nat_of_succ_le fun i ↦ ?_, hmem⟩
  rw [meshRatioIter_succ]
  rcases eq_or_lt_of_le (hmem i) with heq | hlt
  · rw [← heq, (meshRatioFixedPoint_spec N β hN hβ).2]
  · exact (meshRatioPsi_lt_of_mem_Ioi hN hβ hlt).le

private lemma tendsto_meshRatioIter_eq_fixedPoint {N : ℕ} {β r₀ L : ℝ} (hN : 2 ≤ N)
    (hβ : (N : ℝ) < β) (hL_gt1 : 1 < L)
    (htend : Tendsto (meshRatioIter N β r₀) atTop (𝓝 L)) :
    L = meshRatioFixedPoint N β hN hβ := by
  have hβ_pos : 0 < β := lt_trans (Nat.cast_pos.mpr (by omega)) hβ
  have htend_shift : Tendsto (fun i ↦ meshRatioIter N β r₀ (i + 1)) atTop (𝓝 L) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have htend_psi : Tendsto (fun i ↦ meshRatioPsi N β (meshRatioIter N β r₀ i)) atTop
      (𝓝 (meshRatioPsi N β L)) :=
    ((hasDerivAt_meshRatioPsi (by nlinarith)).continuousAt.tendsto).comp htend
  simp_rw [← meshRatioIter_succ] at htend_psi
  exact eq_meshRatioFixedPoint hN hβ hL_gt1 (tendsto_nhds_unique htend_psi htend_shift)

/-- For $N \ge 2$, $\beta > N$, and any initial guess
$r_0 > 1$, the fixed-point iteration $r_{i+1} = \psi(r_i)$ converges globally to
$\bar r = \mathrm{meshRatioFixedPoint}(N, \beta)$. -/
theorem tendsto_meshRatioIter_meshRatioFixedPoint {N : ℕ} {β r₀ : ℝ} (hN : 2 ≤ N)
    (hβ : (N : ℝ) < β) (hr0 : 1 < r₀) :
    Tendsto (meshRatioIter N β r₀) atTop (𝓝 (meshRatioFixedPoint N β hN hβ)) := by
  rcases le_or_gt r₀ (meshRatioFixedPoint N β hN hβ) with hle | hgt
  · obtain ⟨hmono, hmem⟩ := monotone_meshRatioIter_of_le hN hβ hr0 hle
    have hbdd : BddAbove (range (meshRatioIter N β r₀)) :=
      ⟨meshRatioFixedPoint N β hN hβ, forall_mem_range.mpr fun i ↦ (hmem i).2⟩
    have htend := tendsto_atTop_ciSup hmono hbdd
    have hL_gt1 : 1 < ⨆ i, meshRatioIter N β r₀ i := lt_of_lt_of_le hr0 (le_ciSup hbdd 0)
    rwa [← tendsto_meshRatioIter_eq_fixedPoint hN hβ hL_gt1 htend]
  · obtain ⟨hanti, hmem⟩ := antitone_meshRatioIter_of_ge hN hβ hgt.le
    have hbdd : BddBelow (range (meshRatioIter N β r₀)) :=
      ⟨meshRatioFixedPoint N β hN hβ, forall_mem_range.mpr hmem⟩
    have htend := tendsto_atTop_ciInf hanti hbdd
    have hL_gt1 : 1 < ⨅ i, meshRatioIter N β r₀ i :=
      lt_of_lt_of_le (meshRatioFixedPoint_spec N β hN hβ).1 (le_ciInf hmem)
    rwa [← tendsto_meshRatioIter_eq_fixedPoint hN hβ hL_gt1 htend]

/-- Adaptive graded-mesh ratio convergence: for $T > 0$, $M > 1$, and $\ell > 1$, with
$h_1 = \mathrm{initialGradedStep}\, T\, M\, \ell$ and $N = \mathrm{gradedStepCount}\, M\, \ell$,
the adaptive step-count bound guarantees $2 \le N < T / h_1$, so the fixed-point iteration from
$r_0 = \mathrm{initialRatioGuess}\, M\, \ell$ converges globally to the unique ratio $\bar r > 1$
whose graded mesh satisfies `totalTime = T`. -/
theorem adaptiveGradedMesh_exists_and_converges {T : ℝ} {M ℓ : ℕ}
    (hT : 0 < T) (hM : 1 < M) (hℓ : 1 < ℓ) :
    let h₁ := initialGradedStep T M ℓ
    let N := gradedStepCount M ℓ
    let β := T / h₁
    2 ≤ N ∧ (N : ℝ) < β ∧
      ∃ r_bar : ℝ, ∃ hr1 : 1 < r_bar,
        Tendsto (meshRatioIter N β (initialRatioGuess M ℓ)) atTop (𝓝 r_bar) ∧
        (gradedMesh h₁ r_bar N (initialGradedStep_pos hT (by omega))
          (zero_lt_one.trans hr1)).totalTime = T := by
  dsimp only
  have hh₁_pos : 0 < initialGradedStep T M ℓ := initialGradedStep_pos hT (by omega)
  obtain ⟨hN2, hN_lt⟩ := gradedStepCount_bounds hM hℓ
  have hβ_eq : T / initialGradedStep T M ℓ = (4 : ℝ) ^ (ℓ - 1) * (M : ℝ) := by
    rw [initialGradedStep_def]
    have hsub : (1 : ℤ) - (ℓ : ℤ) = -((ℓ - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_neg, zpow_natCast]
    have h4 : (4 : ℝ) ^ (ℓ - 1) ≠ 0 := (pow_pos (by norm_num) _).ne'
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h4, hM0]
  have hN_lt_β : (gradedStepCount M ℓ : ℝ) < T / initialGradedStep T M ℓ := by
    rw [hβ_eq]; exact_mod_cast hN_lt
  let r_bar := meshRatioFixedPoint (gradedStepCount M ℓ)
    (T / initialGradedStep T M ℓ) hN2 hN_lt_β
  obtain ⟨hr1, hfp⟩ := meshRatioFixedPoint_spec (gradedStepCount M ℓ)
    (T / initialGradedStep T M ℓ) hN2 hN_lt_β
  have hconv := tendsto_meshRatioIter_meshRatioFixedPoint hN2 hN_lt_β
    (one_lt_initialRatioGuess hM hℓ)
  have htot : (gradedMesh (initialGradedStep T M ℓ) r_bar (gradedStepCount M ℓ)
      hh₁_pos (zero_lt_one.trans hr1)).totalTime = T := by
    rw [gradedMesh_totalTime_of_ne_one hh₁_pos (zero_lt_one.trans hr1) hr1.ne']
    exact (gradedTotalTime_eq_iff_meshRatioPsi_eq hh₁_pos hT (by omega) hr1).mpr hfp
  exact ⟨hN2, hN_lt_β, r_bar, hr1, hconv, htot⟩

/-- When $\ell = 2$ falls back to a uniform mesh with $h_1 = (T / M) / 4$ and
$N = 4 M$, the resulting uniform mesh has total time $T$. -/
theorem uniformFallback_totalTime {T : ℝ} {M : ℕ} (hT : 0 < T) (hM : 0 < M) :
    (uniformMesh T (4 * M) hT (by omega)).totalTime = T ∧
      (uniformMesh T (4 * M) hT (by omega)).step ⟨0, by omega⟩ =
        uniformCandidateStep T M / 4 := by
  refine ⟨uniformMesh_totalTime hT (by omega), ?_⟩
  rw [uniformMesh_step, uniformCandidateStep_def, Nat.cast_mul, Nat.cast_ofNat]
  ring

end AdaptiveMesh

/-! ### 2. Doubled-Mesh Error Estimation -/

section DoubledMesh

/-- Uniform doubled-mesh node alignment: for a uniform mesh on $[0, T]$
with $N > 0$, node $2n$ of the $2N$-step uniform mesh equals node $n$ of the $N$-step uniform
mesh. -/
theorem uniformMesh_node_double {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (n : Fin (N + 1)) :
    (uniformMesh T (2 * N) hT (by omega)).node ⟨2 * n.1, by omega⟩ =
      (uniformMesh T N hT hN).node n := by
  rw [uniformMesh_node, uniformMesh_node]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp [hN0]

/-- Doubled-mesh grading ratio $\hat r = \sqrt{r}$. -/
noncomputable def doubledGradedRatio (r : ℝ) : ℝ := Real.sqrt r

/-- Definitional unfolding of `doubledGradedRatio`. -/
lemma doubledGradedRatio_def (r : ℝ) : doubledGradedRatio r = Real.sqrt r := rfl

/-- Doubled-mesh initial step size $\hat h_1 = h_1 (\sqrt{r} - 1) / (r - 1)$. -/
noncomputable def doubledGradedStep (h₁ r : ℝ) : ℝ :=
  h₁ * (Real.sqrt r - 1) / (r - 1)

/-- Definitional unfolding of `doubledGradedStep`. -/
lemma doubledGradedStep_def (h₁ r : ℝ) :
    doubledGradedStep h₁ r = h₁ * (Real.sqrt r - 1) / (r - 1) := rfl

/-- Strict inequality $1 < \hat r$ for `doubledGradedRatio r` when $1 < r$. -/
theorem one_lt_doubledGradedRatio {r : ℝ} (hr : 1 < r) : 1 < doubledGradedRatio r := by
  rw [doubledGradedRatio_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one hr

/-- Positivity $0 < \hat h_1$ for `doubledGradedStep h₁ r` when $0 < h_1$ and $1 < r$. -/
theorem doubledGradedStep_pos {h₁ r : ℝ} (hh₁ : 0 < h₁) (hr : 1 < r) :
    0 < doubledGradedStep h₁ r := by
  rw [doubledGradedStep_def]
  exact div_pos (mul_pos hh₁ (sub_pos.mpr (one_lt_doubledGradedRatio hr))) (sub_pos.mpr hr)

/-- Total time preservation for the doubled graded mesh:
$\hat h_1 \frac{\hat r^{2N} - 1}{\hat r - 1} = h_1 \frac{r^N - 1}{r - 1}$. -/
theorem doubledGradedMesh_totalTime_formula {h₁ r : ℝ} (N : ℕ) (hr : 1 < r) :
    doubledGradedStep h₁ r * (doubledGradedRatio r ^ (2 * N) - 1) /
        (doubledGradedRatio r - 1) =
      h₁ * (r ^ N - 1) / (r - 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hsqrt_ne : Real.sqrt r - 1 ≠ 0 := (sub_pos.mpr (one_lt_doubledGradedRatio hr)).ne'
  have hr_ne : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
  have hpow : (Real.sqrt r) ^ (2 * N) = r ^ N := by rw [pow_mul, Real.sq_sqrt hr_pos.le]
  rw [doubledGradedStep_def, doubledGradedRatio_def, hpow]
  field_simp [hsqrt_ne, hr_ne]

/-- Exact node alignment for the doubled graded mesh: for $h_1 > 0$, $r > 1$,
and any $n \in \{0, \dots, N\}$, node $2n$ of the doubled graded mesh equals node $n$ of the
original graded mesh. -/
theorem gradedMesh_node_double {h₁ r : ℝ} {N : ℕ} (hh₁ : 0 < h₁) (hr : 1 < r)
    (n : Fin (N + 1)) :
    (gradedMesh (doubledGradedStep h₁ r) (doubledGradedRatio r) (2 * N)
        (doubledGradedStep_pos hh₁ hr) (zero_lt_one.trans (one_lt_doubledGradedRatio hr))).node
        ⟨2 * n.1, by omega⟩ =
      (gradedMesh h₁ r N hh₁ (zero_lt_one.trans hr)).node n := by
  have hr_hat_gt : 1 < doubledGradedRatio r := one_lt_doubledGradedRatio hr
  rw [gradedMesh_node_of_ne_one (doubledGradedStep_pos hh₁ hr)
      (zero_lt_one.trans hr_hat_gt) hr_hat_gt.ne',
    gradedMesh_node_of_ne_one hh₁ (zero_lt_one.trans hr) hr.ne']
  exact doubledGradedMesh_totalTime_formula n.1 hr

/-- Total time equality between the doubled graded mesh and the original graded mesh. -/
theorem gradedMesh_totalTime_double {h₁ r : ℝ} (N : ℕ) (hh₁ : 0 < h₁) (hr : 1 < r) :
    (gradedMesh (doubledGradedStep h₁ r) (doubledGradedRatio r) (2 * N)
        (doubledGradedStep_pos hh₁ hr)
        (zero_lt_one.trans (one_lt_doubledGradedRatio hr))).totalTime =
      (gradedMesh h₁ r N hh₁ (zero_lt_one.trans hr)).totalTime := by
  rw [← TimeMesh.node_last_eq_totalTime, ← TimeMesh.node_last_eq_totalTime]
  have hlast : (Fin.last (2 * N) : Fin (2 * N + 1)) = ⟨2 * (Fin.last N).1, by omega⟩ := by
    ext; simp
  rw [hlast]
  exact gradedMesh_node_double hh₁ hr (Fin.last N)

end DoubledMesh

end Papers.arxiv_2403_04916
