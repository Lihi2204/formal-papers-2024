module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v3 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08535.SegregatedSupport

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Monotone.Union

/-!
# Explicit Right-Front Formulas and Piecewise-Linear Pressure Profile

Explicit closed-form interface pressures, widths, positions, and piecewise-linear right-front
pressure profile `rightPressure` on `[0, ∞)` under standard Lean axioms.

## Main declarations

- `tailMassSum`, `totalRightWeightedMass`, `interfacePressure`, `waveSpeed_eq_sq_div`,
  `interfacePressure_zero_strictMonoOn`.
- `interfaceGap`, `interfaceGap_last_eq_sqrt`, `interfacePos`, `interfacePos_strictMono`,
  `interfacePos_pos`.
- `rightPressure`, `rightPressure_on_Icc`, `rightPressure_eq_zero_of_ge`,
  `strictAntiOn_rightPressure`, `rightPressure_pos_of_lt`, `hasDerivAt_rightPressure_on_Ioo`,
  `hasDerivWithinAt_rightPressure_right`, `hasDerivWithinAt_rightPressure_left`,
  `continuousOn_rightPressure`, `integral_rightPressure_on_seg`.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v3`):
- Section 3: `\label{e.Pon0rFB22a}`,
  `\label{eqnew1}`–`\label{eqnew7}`, `\label{eq:revrev1}`–`\label{eq:revrev3}`
  (Steps 1, 5, 6, and 7 of `\label{th:theo1}`), and Section 4.3 wave-speed inversion formula.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2412_08535

/-! ### Explicit right-front formulas (interface pressures and positions) -/

/-- Tail weighted mass sum `∑_{j > i} (ω j / μ j) * M j` of phenotypes ahead of interface `i`. -/
noncomputable def tailMassSum {I : ℕ} (ω μ M : Fin I → ℝ) (i : Fin I) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ i < j), (ω j / μ j) * M j

theorem tailMassSum_def {I : ℕ} (ω μ M : Fin I → ℝ) (i : Fin I) :
    tailMassSum ω μ M i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ i < j), (ω j / μ j) * M j := by rfl

/-- Total weighted mass `∑_{j ≥ 1} (ω j / μ j) * M j` on `[0, ∞)`. -/
noncomputable def totalRightWeightedMass {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ) : ℝ :=
  tailMassSum ω μ M ⟨0, by omega⟩

theorem totalRightWeightedMass_def {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ) :
    totalRightWeightedMass hI ω μ M = tailMassSum ω μ M ⟨0, by omega⟩ := by rfl

@[simp] theorem tailMassSum_last {I : ℕ} (hI : 0 < I) (ω μ M : Fin I → ℝ) :
    tailMassSum ω μ M ⟨I - 1, by omega⟩ = 0 :=
  Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_filter.mp hj).2
    (not_lt.mpr (show j.val ≤ I - 1 by omega))

/-- One-step peel identity for `tailMassSum` at an interior interface `i.val + 1 < I`. -/
theorem tailMassSum_step {I : ℕ} (ω μ M : Fin I → ℝ) (i : Fin I) (hi : i.val + 1 < I) :
    tailMassSum ω μ M i =
      (ω ⟨i.val + 1, hi⟩ / μ ⟨i.val + 1, hi⟩) * M ⟨i.val + 1, hi⟩ +
        tailMassSum ω μ M ⟨i.val + 1, hi⟩ := by
  let i' : Fin I := ⟨i.val + 1, hi⟩
  have hfilt : Finset.univ.filter (fun j : Fin I ↦ i < j) =
      insert i' (Finset.univ.filter (fun j : Fin I ↦ i' < j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, i']; omega
  rw [tailMassSum_def, tailMassSum_def, hfilt, Finset.sum_insert (by simp)]

/-- Nonnegativity of `tailMassSum` when `ω, μ, M > 0` on positive indices. -/
theorem tailMassSum_nonneg {I : ℕ} {ω μ M : Fin I → ℝ}
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) (i : Fin I) : 0 ≤ tailMassSum ω μ M i := by
  rw [tailMassSum_def]; refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjpos : 0 < j.val := by have : i.val < j.val := (Finset.mem_filter.mp hj).2; omega
  exact mul_nonneg (div_nonneg (hω j hjpos).le (hμ j hjpos).le) (hM j hjpos).le

/-- Strict positivity of `tailMassSum` at every interior interface `i.val + 1 < I`. -/
theorem tailMassSum_pos {I : ℕ} {ω μ M : Fin I → ℝ}
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) {i : Fin I} (hi : i.val + 1 < I) :
    0 < tailMassSum ω μ M i := by
  rw [tailMassSum_step ω μ M i hi]
  have hjpos : 0 < (⟨i.val + 1, hi⟩ : Fin I).val := by simp
  linarith [mul_pos (div_pos (hω _ hjpos) (hμ _ hjpos)) (hM _ hjpos),
    tailMassSum_nonneg hω hμ hM ⟨i.val + 1, hi⟩]

/-- Strict positivity of `totalRightWeightedMass` when `2 ≤ I` and `ω, μ, M > 0` on `0 < j.val`. -/
theorem totalRightWeightedMass_pos {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ}
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) : 0 < totalRightWeightedMass hI ω μ M :=
  tailMassSum_pos hω hμ hM (show (⟨0, by omega⟩ : Fin I).val + 1 < I by dsimp; omega)

private lemma tailMassSum_strictAnti {I : ℕ} {ω μ M : Fin I → ℝ}
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) : StrictAnti (tailMassSum ω μ M) := fun a b hab ↦ by
  have hsub : Finset.univ.filter (fun j : Fin I ↦ b < j) ⊆
      Finset.univ.filter (fun j : Fin I ↦ a < j) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hab.trans hj
  have hb : 0 < b.val := by have : a.val < b.val := hab; omega
  rw [tailMassSum_def, tailMassSum_def]
  refine Finset.sum_lt_sum_of_subset hsub (i := b) (by simp [hab]) (by simp)
    (mul_pos (div_pos (hω b hb) (hμ b hb)) (hM b hb)) fun j hj _ ↦ ?_
  have hjpos : 0 < j.val := by have : a.val < j.val := (Finset.mem_filter.mp hj).2; omega
  exact mul_nonneg (div_nonneg (hω j hjpos).le (hμ j hjpos).le) (hM j hjpos).le

/-- Explicit interface pressure value `√(2 c ∑_{j > i} (ω_j / μ_j) M_j)` at interface `i`. -/
noncomputable def interfacePressure {I : ℕ} (ω μ M : Fin I → ℝ) (c : ℝ) (i : Fin I) : ℝ :=
  Real.sqrt (2 * c * tailMassSum ω μ M i)

theorem interfacePressure_def {I : ℕ} (ω μ M : Fin I → ℝ) (c : ℝ) (i : Fin I) :
    interfacePressure ω μ M c i = Real.sqrt (2 * c * tailMassSum ω μ M i) := by rfl

@[simp] theorem interfacePressure_last {I : ℕ} (hI : 0 < I) (ω μ M : Fin I → ℝ) (c : ℝ) :
    interfacePressure ω μ M c ⟨I - 1, by omega⟩ = 0 := by
  simp [interfacePressure_def, tailMassSum_last hI]

/-- Strict positivity of `interfacePressure` at every interior interface `i.val + 1 < I`. -/
theorem interfacePressure_pos {I : ℕ} {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) {i : Fin I} (hi : i.val + 1 < I) :
    0 < interfacePressure ω μ M c i := by
  rw [interfacePressure_def]
  exact Real.sqrt_pos.mpr (mul_pos (by positivity) (tailMassSum_pos hω hμ hM hi))

/-- Adjacent interface pressure-squared difference identity. -/
theorem interfacePressure_sq_sub {I : ℕ} {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) (i : Fin I) (hi : i.val + 1 < I) :
    (interfacePressure ω μ M c i) ^ 2 - (interfacePressure ω μ M c ⟨i.val + 1, hi⟩) ^ 2 =
      2 * c * ((ω ⟨i.val + 1, hi⟩ / μ ⟨i.val + 1, hi⟩) * M ⟨i.val + 1, hi⟩) := by
  rw [interfacePressure_def, interfacePressure_def,
    Real.sq_sqrt (mul_nonneg (by positivity) (tailMassSum_nonneg hω hμ hM i)),
    Real.sq_sqrt (mul_nonneg (by positivity) (tailMassSum_nonneg hω hμ hM ⟨i.val + 1, hi⟩)),
    tailMassSum_step ω μ M i hi]; ring

/-- `interfacePressure` is strictly decreasing in `i` when `0 < c` and `ω, μ, M > 0` on `j > 0`. -/
theorem interfacePressure_strictAnti {I : ℕ} {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) : StrictAnti (interfacePressure ω μ M c) := by
  intro a b hab; rw [interfacePressure_def, interfacePressure_def]
  exact Real.sqrt_lt_sqrt (mul_nonneg (by positivity) (tailMassSum_nonneg hω hμ hM b))
    (mul_lt_mul_of_pos_left (tailMassSum_strictAnti hω hμ hM hab) (by positivity))

/-- Pressure at the origin `z 0 = 0` in terms of `totalRightWeightedMass`. -/
theorem interfacePressure_zero {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ) (c : ℝ) :
    interfacePressure ω μ M c ⟨0, by omega⟩ =
      Real.sqrt (2 * c * totalRightWeightedMass hI ω μ M) := by rfl

/-- Algebraic inversion of the origin pressure formula recovering the wave speed `c`. -/
theorem waveSpeed_eq_sq_div {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) :
    c = (interfacePressure ω μ M c ⟨0, by omega⟩) ^ 2 / (2 * totalRightWeightedMass hI ω μ M) := by
  have hW : 0 < totalRightWeightedMass hI ω μ M := totalRightWeightedMass_pos hI hω hμ hM
  rw [interfacePressure_zero hI, Real.sq_sqrt (mul_nonneg (by positivity) hW.le)]
  field_simp [hW.ne']

/-- `c ↦ interfacePressure ω μ M c ⟨0, _⟩` is strictly increasing on `[0, ∞)`. -/
theorem interfacePressure_zero_strictMonoOn {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ}
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) :
    StrictMonoOn (fun c ↦ interfacePressure ω μ M c ⟨0, by omega⟩) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ _ hlt
  have hW : 0 < totalRightWeightedMass hI ω μ M := totalRightWeightedMass_pos hI hω hμ hM
  have hc₁' : 0 ≤ c₁ := hc₁
  dsimp only; rw [interfacePressure_zero hI, interfacePressure_zero hI]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Width `z_j - z_{j-1}` of the region occupied by phenotype `j` (`0` for `j = 0`). -/
noncomputable def interfaceGap {I : ℕ} (ω μ M : Fin I → ℝ) (c : ℝ) (j : Fin I) : ℝ :=
  if h : 0 < j.val then
    (μ j / c) * (interfacePressure ω μ M c ⟨j.val - 1, by omega⟩ - interfacePressure ω μ M c j)
  else 0

theorem interfaceGap_def {I : ℕ} (ω μ M : Fin I → ℝ) (c : ℝ) (j : Fin I) :
    interfaceGap ω μ M c j =
      if h : 0 < j.val then
        (μ j / c) * (interfacePressure ω μ M c ⟨j.val - 1, by omega⟩ - interfacePressure ω μ M c j)
      else 0 := by rfl

@[simp] theorem interfaceGap_zero {I : ℕ} (hI : 0 < I) (ω μ M : Fin I → ℝ) (c : ℝ) :
    interfaceGap ω μ M c ⟨0, hI⟩ = 0 := by simp [interfaceGap_def]

/-- Explicit formula for `interfaceGap` at every positive index `0 < j.val`. -/
theorem interfaceGap_pos_eq {I : ℕ} (ω μ M : Fin I → ℝ) (c : ℝ) {j : Fin I} (hj : 0 < j.val) :
    interfaceGap ω μ M c j = (μ j / c) *
      (interfacePressure ω μ M c ⟨j.val - 1, by omega⟩ - interfacePressure ω μ M c j) := by
  simp [interfaceGap_def, hj]

/-- Strict positivity of `interfaceGap` for `0 < j.val` when `0 < c` and `ω, μ, M > 0`. -/
theorem interfaceGap_pos {I : ℕ} {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k) {j : Fin I} (hj : 0 < j.val) :
    0 < interfaceGap ω μ M c j := by
  rw [interfaceGap_pos_eq ω μ M c hj]
  have hlt : (⟨j.val - 1, by omega⟩ : Fin I) < j := by change j.val - 1 < j.val; omega
  exact mul_pos (div_pos (hμ j hj) hc) (sub_pos.mpr (interfacePressure_strictAnti hc hω hμ hM hlt))

/-- Closed form for the leading-edge gap `z_{I-1} - z_{I-2}` as a single square root. -/
theorem interfaceGap_last_eq_sqrt {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k) :
    interfaceGap ω μ M c ⟨I - 1, by omega⟩ =
      Real.sqrt (2 * ω ⟨I - 1, by omega⟩ * μ ⟨I - 1, by omega⟩ * M ⟨I - 1, by omega⟩ / c) := by
  set last : Fin I := ⟨I - 1, by omega⟩
  have hlast_pos : 0 < last.val := by simp [last]; omega
  rw [interfaceGap_pos_eq ω μ M c hlast_pos, interfacePressure_last (by omega : 0 < I), sub_zero]
  have hstep : tailMassSum ω μ M ⟨last.val - 1, by omega⟩ = (ω last / μ last) * M last := by
    have h1 := tailMassSum_step ω μ M ⟨last.val - 1, by omega⟩ (by simp [last]; omega)
    have heq : (⟨(⟨last.val - 1, by omega⟩ : Fin I).val + 1, by simp [last]; omega⟩ : Fin I) =
        last := by ext; simp [last]; omega
    rwa [heq, tailMassSum_last (by omega : 0 < I), add_zero] at h1
  have hωlast : 0 < ω last := hω last hlast_pos
  have hμlast : 0 < μ last := hμ last hlast_pos
  have hMlast : 0 < M last := hM last hlast_pos
  rw [interfacePressure_def, hstep]
  refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hc.ne', hμlast.ne']

/-- Explicit interface position `z_i = ∑_{j ≤ i} interfaceGap j` on the right front. -/
noncomputable def interfacePos {I : ℕ} (ω μ M : Fin I → ℝ) (c : ℝ) (i : Fin I) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ j ≤ i), interfaceGap ω μ M c j

theorem interfacePos_def {I : ℕ} (ω μ M : Fin I → ℝ) (c : ℝ) (i : Fin I) :
    interfacePos ω μ M c i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ j ≤ i), interfaceGap ω μ M c j := by rfl

@[simp] theorem interfacePos_zero {I : ℕ} (hI : 0 < I) (ω μ M : Fin I → ℝ) (c : ℝ) :
    interfacePos ω μ M c ⟨0, hI⟩ = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    have hle : j.val ≤ 0 := Fin.le_def.mp (Finset.mem_filter.mp hj).2
    have h0 : j = ⟨0, hI⟩ := Fin.ext (Nat.le_zero.mp hle)
    rw [h0, interfaceGap_zero]

/-- Recursive interface position step `z (i + 1) = z i + interfaceGap (i + 1)`. -/
theorem interfacePos_succ {I : ℕ} (ω μ M : Fin I → ℝ) (c : ℝ) (i : Fin I) (hi : i.val + 1 < I) :
    interfacePos ω μ M c ⟨i.val + 1, hi⟩ =
      interfacePos ω μ M c i + interfaceGap ω μ M c ⟨i.val + 1, hi⟩ := by
  let i' : Fin I := ⟨i.val + 1, hi⟩
  have hfilt : Finset.univ.filter (fun j : Fin I ↦ j ≤ i') =
      insert i' (Finset.univ.filter (fun j : Fin I ↦ j ≤ i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff, i']; omega
  have hnotmem : i' ∉ Finset.univ.filter (fun j : Fin I ↦ j ≤ i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, i']; omega
  rw [interfacePos_def, interfacePos_def, hfilt, Finset.sum_insert hnotmem, add_comm]

/-- Adjacent difference `interfacePos j - interfacePos (j - 1) = interfaceGap j` for `j > 0`. -/
theorem interfacePos_sub_prev {I : ℕ} (ω μ M : Fin I → ℝ) (c : ℝ)
    {j : Fin I} (hj : 0 < j.val) :
    interfacePos ω μ M c j - interfacePos ω μ M c ⟨j.val - 1, by omega⟩ =
      interfaceGap ω μ M c j := by
  have hlt : (⟨j.val - 1, by omega⟩ : Fin I).val + 1 < I := by dsimp; omega
  have hsucc := interfacePos_succ ω μ M c ⟨j.val - 1, by omega⟩ hlt
  rw [show (⟨(⟨j.val - 1, by omega⟩ : Fin I).val + 1, hlt⟩ : Fin I) = j by ext; dsimp; omega]
    at hsucc
  linarith

/-- Interface positions `interfacePos ω μ M c` are strictly increasing when `0 < c` and
`ω, μ, M > 0` on `0 < k.val`. -/
theorem interfacePos_strictMono {I : ℕ} {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k) : StrictMono (interfacePos ω μ M c) := fun a b hab ↦ by
  have hsub : Finset.univ.filter (fun j : Fin I ↦ j ≤ a) ⊆
      Finset.univ.filter (fun j : Fin I ↦ j ≤ b) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hab.le
  rw [interfacePos_def, interfacePos_def]
  refine Finset.sum_lt_sum_of_subset hsub (i := b) (by simp) (by simp [not_le.mpr hab])
    (interfaceGap_pos hc hω hμ hM (by have : a.val < b.val := hab; omega)) fun j _ _ ↦ ?_
  by_cases hj : 0 < j.val
  · exact (interfaceGap_pos hc hω hμ hM hj).le
  · have h0 : j = ⟨0, lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩ :=
      Fin.ext (Nat.eq_zero_of_not_pos hj)
    rw [h0, interfaceGap_zero]

/-- Strict positivity of `interfacePos` at every positive index `0 < i.val`. -/
theorem interfacePos_pos {I : ℕ} {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k) {i : Fin I} (hi : 0 < i.val) :
    0 < interfacePos ω μ M c i := by
  have hlt := interfacePos_strictMono hc hω hμ hM (show (⟨0, by omega⟩ : Fin I) < i from hi)
  rwa [interfacePos_zero (by omega : 0 < I)] at hlt

/-! ### Piecewise-linear right-front pressure profile -/

/-- Explicit piecewise-linear right-front pressure profile on `ℝ`. -/
noncomputable def rightPressure {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ) (c : ℝ) (ζ : ℝ) : ℝ :=
  if ζ ≤ 0 then interfacePressure ω μ M c ⟨0, by omega⟩
  else ∑ i ∈ Finset.univ.filter (fun i : Fin I ↦ 0 < i.val),
    if interfacePos ω μ M c ⟨i.val - 1, by omega⟩ < ζ ∧ ζ ≤ interfacePos ω μ M c i then
      interfacePressure ω μ M c i + (c / μ i) * (interfacePos ω μ M c i - ζ)
    else 0

theorem rightPressure_def {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ) (c : ℝ) (ζ : ℝ) :
    rightPressure hI ω μ M c ζ =
      if ζ ≤ 0 then interfacePressure ω μ M c ⟨0, by omega⟩
      else ∑ i ∈ Finset.univ.filter (fun i : Fin I ↦ 0 < i.val),
        if interfacePos ω μ M c ⟨i.val - 1, by omega⟩ < ζ ∧ ζ ≤ interfacePos ω μ M c i then
          interfacePressure ω μ M c i + (c / μ i) * (interfacePos ω μ M c i - ζ)
        else 0 := by rfl

/-- For `ζ ≤ 0`, `rightPressure` takes the constant origin value `interfacePressure ... 0`. -/
theorem rightPressure_of_le_zero {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ) (c : ℝ)
    {ζ : ℝ} (hζ : ζ ≤ 0) :
    rightPressure hI ω μ M c ζ = interfacePressure ω μ M c ⟨0, by omega⟩ := by
  simp [rightPressure_def, hζ]

/-- On `(z_{i-1}, z_i]` (`0 < i.val`), `rightPressure` equals the `i`-th affine branch. -/
theorem rightPressure_on_Ioc {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k) {i : Fin I} (hi : 0 < i.val) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ioc (interfacePos ω μ M c ⟨i.val - 1, by omega⟩) (interfacePos ω μ M c i)) :
    rightPressure hI ω μ M c ζ =
      interfacePressure ω μ M c i + (c / μ i) * (interfacePos ω μ M c i - ζ) := by
  have hmono := interfacePos_strictMono hc hω hμ hM
  have hprev_nonneg : 0 ≤ interfacePos ω μ M c ⟨i.val - 1, by omega⟩ := by
    simpa [interfacePos_zero (by omega : 0 < I)] using
      hmono.monotone (show (⟨0, by omega⟩ : Fin I) ≤ ⟨i.val - 1, by omega⟩ by
        change 0 ≤ i.val - 1; omega)
  rw [rightPressure_def, ite_eq_right (by linarith [hζ.1] : ¬ ζ ≤ 0), Finset.sum_eq_single i]
  · simp [hζ.1, hζ.2]
  · intro j hj hji
    have hdisj := Set.disjoint_left.mp (pairwise_disjoint_segHalfOpenInterval hmono hji)
    exact ite_eq_right fun hmem ↦ hdisj
      (segHalfOpenInterval_pos _ (Finset.mem_filter.mp hj).2 ▸ hmem)
      (segHalfOpenInterval_pos _ hi ▸ hζ)
  · exact fun hni ↦ (hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim

/-- Evaluation of `rightPressure` at every interface position `interfacePos i`. -/
theorem rightPressure_at_interfacePos {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k) (i : Fin I) :
    rightPressure hI ω μ M c (interfacePos ω μ M c i) = interfacePressure ω μ M c i := by
  by_cases hi : 0 < i.val
  · have hlt : (⟨i.val - 1, by omega⟩ : Fin I) < i := by change i.val - 1 < i.val; omega
    rw [rightPressure_on_Ioc hI hc hω hμ hM hi ⟨interfacePos_strictMono hc hω hμ hM hlt, le_rfl⟩,
      sub_self, mul_zero, add_zero]
  · have hzero : i = ⟨0, by omega⟩ := by ext; dsimp; omega
    rw [hzero, interfacePos_zero (by omega : 0 < I), rightPressure_of_le_zero hI _ _ _ _ le_rfl]

/-- On every closed segment `[z_{i-1}, z_i]` (`0 < i.val`), `rightPressure` equals the `i`-th
affine branch. -/
theorem rightPressure_on_Icc {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k) {i : Fin I} (hi : 0 < i.val) {ζ : ℝ}
    (hζ : ζ ∈ Set.Icc (interfacePos ω μ M c ⟨i.val - 1, by omega⟩) (interfacePos ω μ M c i)) :
    rightPressure hI ω μ M c ζ =
      interfacePressure ω μ M c i + (c / μ i) * (interfacePos ω μ M c i - ζ) := by
  rcases eq_or_lt_of_le hζ.1 with hleft | hgt
  · rw [← hleft, rightPressure_at_interfacePos hI hc hω hμ hM ⟨i.val - 1, by omega⟩,
      interfacePos_sub_prev ω μ M c hi, interfaceGap_pos_eq ω μ M c hi]
    have hμi : μ i ≠ 0 := (hμ i hi).ne'; field_simp [hc.ne', hμi]; ring
  · exact rightPressure_on_Ioc hI hc hω hμ hM hi ⟨hgt, hζ.2⟩

/-- `rightPressure` vanishes identically on `[interfacePos (I - 1), ∞)`. -/
theorem rightPressure_eq_zero_of_ge {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k)
    {ζ : ℝ} (hζ : interfacePos ω μ M c ⟨I - 1, by omega⟩ ≤ ζ) :
    rightPressure hI ω μ M c ζ = 0 := by
  rcases eq_or_lt_of_le hζ with heq | hgt
  · rw [← heq, rightPressure_at_interfacePos hI hc hω hμ hM ⟨I - 1, by omega⟩,
      interfacePressure_last (by omega : 0 < I)]
  · have hlast_pos : 0 < interfacePos ω μ M c ⟨I - 1, by omega⟩ :=
      interfacePos_pos hc hω hμ hM (by simp; omega)
    rw [rightPressure_def, ite_eq_right (by linarith : ¬ ζ ≤ 0)]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hcond ↦ ?_
    linarith [hcond.2, (interfacePos_strictMono hc hω hμ hM).monotone
      (show i ≤ ⟨I - 1, by omega⟩ by change i.val ≤ I - 1; omega)]

/-- `rightPressure` is strictly decreasing on `[0, interfacePos (I - 1)]`. -/
theorem strictAntiOn_rightPressure {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k) :
    StrictAntiOn (rightPressure hI ω μ M c)
      (Set.Icc 0 (interfacePos ω μ M c ⟨I - 1, by omega⟩)) := by
  set z := interfacePos ω μ M c
  have hmono := interfacePos_strictMono hc hω hμ hM
  suffices hstep : ∀ k : ℕ, (hk : k < I) →
      StrictAntiOn (rightPressure hI ω μ M c) (Set.Icc 0 (z ⟨k, hk⟩)) from hstep (I - 1) (by omega)
  intro k; induction k with
  | zero =>
    intro hk a ha b hb hab
    have hz0 : z ⟨0, hk⟩ = 0 := interfacePos_zero (by omega : 0 < I) ω μ M c
    linarith [ha.1, ha.2, hb.1, hb.2]
  | succ m ih =>
    intro hm; have hm' : m < I := by omega
    have hzm_nn : 0 ≤ z ⟨m, hm'⟩ := by
      simpa [z, interfacePos_zero (by omega : 0 < I)] using
        hmono.monotone (show (⟨0, by omega⟩ : Fin I) ≤ ⟨m, hm'⟩ by change 0 ≤ m; omega)
    have hlt_m : z ⟨m, hm'⟩ < z ⟨m + 1, hm⟩ := hmono (by change m < m + 1; omega)
    have hseg : StrictAntiOn (rightPressure hI ω μ M c) (Set.Icc (z ⟨m, hm'⟩) (z ⟨m + 1, hm⟩)) := by
      intro a ha b hb hab
      have hpos : 0 < (⟨m + 1, hm⟩ : Fin I).val := by simp
      have ha' : a ∈ Set.Icc (z ⟨(⟨m + 1, hm⟩ : Fin I).val - 1, by omega⟩) (z ⟨m + 1, hm⟩) := by
        simpa [z] using ha
      have hb' : b ∈ Set.Icc (z ⟨(⟨m + 1, hm⟩ : Fin I).val - 1, by omega⟩) (z ⟨m + 1, hm⟩) := by
        simpa [z] using hb
      rw [rightPressure_on_Icc hI hc hω hμ hM hpos ha',
        rightPressure_on_Icc hI hc hω hμ hM hpos hb']
      nlinarith [div_pos hc (hμ ⟨m + 1, hm⟩ hpos)]
    rw [← Set.Icc_union_Icc_eq_Icc hzm_nn hlt_m.le]
    exact StrictAntiOn.union (ih hm') hseg ⟨⟨hzm_nn, le_rfl⟩, fun _ hx ↦ hx.2⟩
      ⟨⟨le_rfl, hlt_m.le⟩, fun _ hx ↦ hx.1⟩

/-- `rightPressure` is strictly positive strictly to the left of `interfacePos (I - 1)`. -/
theorem rightPressure_pos_of_lt {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k)
    {ζ : ℝ} (hζ : ζ < interfacePos ω μ M c ⟨I - 1, by omega⟩) :
    0 < rightPressure hI ω μ M c ζ := by
  rcases le_or_gt ζ 0 with hle | hgt
  · rw [rightPressure_of_le_zero hI ω μ M c hle]
    exact interfacePressure_pos hc hω hμ hM (show (⟨0, by omega⟩ : Fin I).val + 1 < I by
      dsimp; omega)
  · have hlast_nn := (interfacePos_pos hc hω hμ hM (i := ⟨I - 1, by omega⟩) (by simp; omega)).le
    have hlt := strictAntiOn_rightPressure hI hc hω hμ hM ⟨hgt.le, hζ.le⟩ ⟨hlast_nn, le_rfl⟩ hζ
    rwa [rightPressure_at_interfacePos hI hc hω hμ hM ⟨I - 1, by omega⟩,
      interfacePressure_last (by omega : 0 < I)] at hlt

private lemma hasDerivAt_affine_branch (p_b c μi b ζ : ℝ) :
    HasDerivAt (fun y ↦ p_b + (c / μi) * (b - y)) (-c / μi) ζ := by
  have h1 : HasDerivAt (fun y ↦ b - y) (0 - 1) ζ := (hasDerivAt_const ζ b).sub (hasDerivAt_id' ζ)
  exact ((hasDerivAt_const ζ p_b).add (h1.const_mul (c / μi))).congr_deriv (by ring)

/-- On every open segment `(z_{i-1}, z_i)` (`0 < i.val`), `rightPressure` has derivative
`-c / μ i`. -/
theorem hasDerivAt_rightPressure_on_Ioo {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ}
    (hc : 0 < c) (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k)
    (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k) (hM : ∀ k : Fin I, 0 < k.val → 0 < M k)
    {i : Fin I} (hi : 0 < i.val) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ioo (interfacePos ω μ M c ⟨i.val - 1, by omega⟩) (interfacePos ω μ M c i)) :
    HasDerivAt (rightPressure hI ω μ M c) (-c / μ i) ζ :=
  (hasDerivAt_affine_branch (interfacePressure ω μ M c i) c (μ i)
    (interfacePos ω μ M c i) ζ).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hζ) fun _ hy ↦
      rightPressure_on_Icc hI hc hω hμ hM hi (Set.Ioo_subset_Icc_self hy))

/-- Right one-sided derivative of `rightPressure` at `z i` (`i.val + 1 < I`) is `-c / μ (i + 1)`. -/
theorem hasDerivWithinAt_rightPressure_right {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ}
    (hc : 0 < c) (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k)
    (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k) (hM : ∀ k : Fin I, 0 < k.val → 0 < M k)
    {i : Fin I} (hi : i.val + 1 < I) :
    HasDerivWithinAt (rightPressure hI ω μ M c) (-c / μ ⟨i.val + 1, hi⟩)
      (Set.Ici (interfacePos ω μ M c i)) (interfacePos ω μ M c i) := by
  set i' : Fin I := ⟨i.val + 1, hi⟩
  have hlt : interfacePos ω μ M c i < interfacePos ω μ M c i' :=
    interfacePos_strictMono hc hω hμ hM (by change i.val < i.val + 1; omega)
  have hprev : (⟨i'.val - 1, by omega⟩ : Fin I) = i := by ext; simp [i']
  have hval : rightPressure hI ω μ M c (interfacePos ω μ M c i) =
      interfacePressure ω μ M c i' + (c / μ i') * (interfacePos ω μ M c i' -
        interfacePos ω μ M c i) := rightPressure_on_Icc hI hc hω hμ hM (i := i')
    (by simp [i']) (by rw [hprev]; exact ⟨le_rfl, hlt.le⟩)
  exact (hasDerivAt_affine_branch (interfacePressure ω μ M c i') c (μ i')
    (interfacePos ω μ M c i') (interfacePos ω μ M c i)).hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhdsGE hlt) fun _ hy ↦
      rightPressure_on_Icc hI hc hω hμ hM (by simp [i']) (hprev ▸ hy)) hval

/-- Left one-sided derivative of `rightPressure` at `z i` (`0 < i.val`) equals `-c / μ i`. -/
theorem hasDerivWithinAt_rightPressure_left {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ}
    (hc : 0 < c) (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k)
    (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k) (hM : ∀ k : Fin I, 0 < k.val → 0 < M k)
    {i : Fin I} (hi : 0 < i.val) :
    HasDerivWithinAt (rightPressure hI ω μ M c) (-c / μ i)
      (Set.Iic (interfacePos ω μ M c i)) (interfacePos ω μ M c i) := by
  have hlt : interfacePos ω μ M c ⟨i.val - 1, by omega⟩ < interfacePos ω μ M c i :=
    interfacePos_strictMono hc hω hμ hM (by change i.val - 1 < i.val; omega)
  exact (hasDerivAt_affine_branch (interfacePressure ω μ M c i) c (μ i)
    (interfacePos ω μ M c i) (interfacePos ω μ M c i)).hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhdsLE hlt) fun _ hy ↦
      rightPressure_on_Icc hI hc hω hμ hM hi hy)
    (by rw [rightPressure_at_interfacePos hI hc hω hμ hM i, sub_self, mul_zero, add_zero])

/-- Right limit of `deriv rightPressure` at `interfacePos i` (`i.val + 1 < I`). -/
theorem tendsto_deriv_rightPressure_right {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ}
    (hc : 0 < c) (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k)
    (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k) (hM : ∀ k : Fin I, 0 < k.val → 0 < M k)
    {i : Fin I} (hi : i.val + 1 < I) :
    Tendsto (deriv (rightPressure hI ω μ M c)) (𝓝[>] (interfacePos ω μ M c i))
      (𝓝 (-c / μ ⟨i.val + 1, hi⟩)) := by
  set i' : Fin I := ⟨i.val + 1, hi⟩
  have hlt : interfacePos ω μ M c i < interfacePos ω μ M c i' :=
    interfacePos_strictMono hc hω hμ hM (by change i.val < i.val + 1; omega)
  have hprev : (⟨i'.val - 1, by omega⟩ : Fin I) = i := by ext; simp [i']
  exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt) fun _ hy ↦
    (hasDerivAt_rightPressure_on_Ioo hI hc hω hμ hM (i := i') (by simp [i'])
      (hprev ▸ hy)).deriv.symm)

/-- Left limit of `deriv rightPressure` at `interfacePos i` (`0 < i.val`). -/
theorem tendsto_deriv_rightPressure_left {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ}
    (hc : 0 < c) (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k)
    (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k) (hM : ∀ k : Fin I, 0 < k.val → 0 < M k)
    {i : Fin I} (hi : 0 < i.val) :
    Tendsto (deriv (rightPressure hI ω μ M c)) (𝓝[<] (interfacePos ω μ M c i))
      (𝓝 (-c / μ i)) := by
  have hlt : interfacePos ω μ M c ⟨i.val - 1, by omega⟩ < interfacePos ω μ M c i :=
    interfacePos_strictMono hc hω hμ hM (by change i.val - 1 < i.val; omega)
  exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) fun _ hy ↦
    (hasDerivAt_rightPressure_on_Ioo hI hc hω hμ hM hi hy).deriv.symm)

/-- Every `ζ ∈ (0, z (I - 1)]` lies in a unique half-open segment `(z (i - 1), z i]` (`i > 0`). -/
theorem exists_mem_Ioc_of_pos_le {I : ℕ} (hI : 2 ≤ I) {z : Fin I → ℝ}
    (hz0 : z ⟨0, by omega⟩ = 0) (hz : StrictMono z) {ζ : ℝ}
    (hζ0 : 0 < ζ) (hζ_last : ζ ≤ z ⟨I - 1, by omega⟩) :
    ∃ (i : Fin I) (hi : 0 < i.val), ζ ∈ Set.Ioc (z ⟨i.val - 1, by omega⟩) (z i) := by
  have hmem : ζ ∈ ⋃ i : Fin I, segHalfOpenInterval z i := by
    rw [iUnion_segHalfOpenInterval (by omega : 0 < I) hz]; exact hζ_last
  rcases Set.mem_iUnion.mp hmem with ⟨i, hi_mem⟩
  have hi_pos : 0 < i.val := by
    by_contra h0; have hi0 : i = ⟨0, by omega⟩ := by ext; dsimp; omega
    rw [hi0, segHalfOpenInterval_zero (by omega : 0 < I), hz0] at hi_mem
    linarith [Set.mem_Iic.mp hi_mem]
  exact ⟨i, hi_pos, segHalfOpenInterval_pos z hi_pos ▸ hi_mem⟩

/-- `rightPressure` is continuous on `[0, ∞)`. -/
theorem continuousOn_rightPressure {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ} (hc : 0 < c)
    (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k) (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k)
    (hM : ∀ k : Fin I, 0 < k.val → 0 < M k) :
    ContinuousOn (rightPressure hI ω μ M c) (Set.Ici 0) := by
  rw [ContinuousOn]; intro ζ hζ
  set z := interfacePos ω μ M c
  have hmono := interfacePos_strictMono hc hω hμ hM
  have hz0 : z ⟨0, by omega⟩ = 0 := interfacePos_zero (by omega : 0 < I) ω μ M c
  rcases eq_or_lt_of_le hζ with rfl | hgt0
  · rw [← hz0]; exact (hasDerivWithinAt_rightPressure_right hI hc hω hμ hM
      (i := ⟨0, by omega⟩) (by dsimp; omega)).continuousWithinAt
  · refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy ζ (z ⟨I - 1, by omega⟩) with hlt_last | heq_last | hgt_last
    · obtain ⟨i, hi_pos, hi_mem⟩ := exists_mem_Ioc_of_pos_le hI hz0 hmono hgt0 hlt_last.le
      rcases eq_or_lt_of_le hi_mem.2 with heq_zi | hlt_zi
      · rw [heq_zi]
        have hz_lt : z i < z ⟨I - 1, by omega⟩ := heq_zi ▸ hlt_last
        have hi_lt : i.val + 1 < I := by
          have : i < ⟨I - 1, by omega⟩ := hmono.lt_iff_lt.mp hz_lt
          change i.val < I - 1 at this; omega
        exact continuousAt_iff_continuous_left_right.mpr
          ⟨(hasDerivWithinAt_rightPressure_left hI hc hω hμ hM hi_pos).continuousWithinAt,
           (hasDerivWithinAt_rightPressure_right hI hc hω hμ hM hi_lt).continuousWithinAt⟩
      · exact (hasDerivAt_rightPressure_on_Ioo hI hc hω hμ hM hi_pos
          ⟨hi_mem.1, hlt_zi⟩).continuousAt
    · rw [heq_last]; refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
      · exact (hasDerivWithinAt_rightPressure_left hI hc hω hμ hM
          (i := ⟨I - 1, by omega⟩) (by simp; omega)).continuousWithinAt
      · exact (continuousWithinAt_const (b := (0 : ℝ))).congr
          (fun y hy ↦ rightPressure_eq_zero_of_ge hI hc hω hμ hM hy)
          (rightPressure_eq_zero_of_ge hI hc hω hμ hM le_rfl)
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt_last) fun y hy ↦
          (rightPressure_eq_zero_of_ge hI hc hω hμ hM hy.le).symm)

private lemma integral_affine_branch (a b p_b s : ℝ) :
    ∫ ζ in a..b, (p_b + s * (b - ζ)) = p_b * (b - a) + s * ((b - a) ^ 2 / 2) := by
  have hderiv : ∀ ζ ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ p_b * y - s * ((b - y) * (b - y) / 2)) (p_b + s * (b - ζ)) ζ :=
    fun ζ _ ↦ by
      have hsub : HasDerivAt (fun y ↦ b - y) (0 - 1) ζ :=
        (hasDerivAt_const ζ b).sub (hasDerivAt_id' ζ)
      exact (((hasDerivAt_id' ζ).const_mul p_b).sub
        (((hsub.mul hsub).div_const 2).const_mul s)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun ζ ↦ p_b + s * (b - ζ)).intervalIntegrable a b)]; ring

/-- Mass identity for `rightPressure`: on every `[z_{i-1}, z_i]` (`0 < i.val`), the pressure
integral equals `ω i * M i`. -/
theorem integral_rightPressure_on_seg {I : ℕ} (hI : 2 ≤ I) {ω μ M : Fin I → ℝ} {c : ℝ}
    (hc : 0 < c) (hω : ∀ k : Fin I, 0 < k.val → 0 < ω k)
    (hμ : ∀ k : Fin I, 0 < k.val → 0 < μ k) (hM : ∀ k : Fin I, 0 < k.val → 0 < M k)
    {i : Fin I} (hi : 0 < i.val) :
    ∫ ζ in interfacePos ω μ M c ⟨i.val - 1, by omega⟩..interfacePos ω μ M c i,
      rightPressure hI ω μ M c ζ = ω i * M i := by
  set a := interfacePos ω μ M c ⟨i.val - 1, by omega⟩
  set b := interfacePos ω μ M c i
  set p_prev := interfacePressure ω μ M c ⟨i.val - 1, by omega⟩
  set p_cur := interfacePressure ω μ M c i
  have hab : a ≤ b := (interfacePos_strictMono hc hω hμ hM).monotone
    (by change i.val - 1 ≤ i.val; omega)
  have hcongr : ∫ ζ in a..b, rightPressure hI ω μ M c ζ =
      ∫ ζ in a..b, (p_cur + (c / μ i) * (b - ζ)) :=
    intervalIntegral.integral_congr fun ζ hζ ↦
      rightPressure_on_Icc hI hc hω hμ hM hi (Set.uIcc_of_le hab ▸ hζ)
  rw [hcongr, integral_affine_branch]
  have hgap : b - a = (μ i / c) * (p_prev - p_cur) := by
    rw [interfacePos_sub_prev ω μ M c hi, interfaceGap_pos_eq ω μ M c hi]
  have hlt_prev : (⟨i.val - 1, by omega⟩ : Fin I).val + 1 < I := by dsimp; omega
  have hsq := interfacePressure_sq_sub hc.le hω hμ hM ⟨i.val - 1, by omega⟩ hlt_prev
  have heq : (⟨(⟨i.val - 1, by omega⟩ : Fin I).val + 1, hlt_prev⟩ : Fin I) = i := by
    ext; dsimp; omega
  rw [heq] at hsq; have hμi : μ i ≠ 0 := (hμ i hi).ne'; rw [hgap]
  have halg : p_cur * ((μ i / c) * (p_prev - p_cur)) +
      c / μ i * (((μ i / c) * (p_prev - p_cur)) ^ 2 / 2) =
      (μ i / (2 * c)) * (p_prev ^ 2 - p_cur ^ 2) := by field_simp [hc.ne', hμi]; ring
  rw [halg, hsq]; field_simp [hc.ne', hμi]


end Papers.arxiv_2412_08535
