module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chávez, Lenin Quiñones Huatangari,
   "Vector valued piecewise continuous almost automorphic functions and some consequences",
   arXiv:2406.08088, https://arxiv.org/abs/2406.08088, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08088.ZAlmostAutomorphic
public import PaperLib.Analysis.FunctionalSpaces.AlmostAutomorphic

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Extensions of Discrete Almost Automorphic Sequences and Compact Almost Automorphic Examples

This module formalizes Section 4.1 and Section 4.2 of Chávez and Quiñones Huatangari (2025,
`arXiv:2406.08088`) under standard Lean axioms:

1. **Piecewise linear extension (`linearExtension`) and Theorem `lastth`**:
   Every discrete almost automorphic sequence `S : ℤ → E` extends via piecewise linear
   interpolation `linearExtension S` to a compact almost automorphic function
   `isCompactAlmostAutomorphic_linearExtension` (`exists_compactAlmostAutomorphic_restrict_int`),
   proved via `isCompactAlmostAutomorphic_iff_isZAlmostAutomorphic_and_uniformContinuous`.
2. **Discontinuous floor extension**:
   Every discrete almost automorphic sequence `S : ℤ → E` also admits a bounded `ℤ`-almost
   automorphic step extension `exists_boundedZAA_restrict_int`.
3. **Compact almost automorphic functions that are not Bochner almost periodic (Section 4.2)**:
   Both the piecewise linear extension (`not_isBochnerAlmostPeriodic_linearExtension`) and the
   midpoint-modulated piecewise linear extension `midpointExtension x f`
   (`isCompactAlmostAutomorphic_midpointExtension`,
   `not_isBochnerAlmostPeriodic_midpointExtension`) are compact almost automorphic without being
   Bochner almost periodic whenever `x` is discrete almost automorphic but not discrete almost
   periodic, instantiated unconditionally via
   `exists_isDiscreteAlmostAutomorphic_not_isDiscreteAlmostPeriodic`.
-/

public section

open Filter Set Topology AlmostAutomorphic

namespace Papers.arxiv_2406_08088

/-! ### Piecewise Linear Extension and Discontinuous Extension (Section 4.1) -/

section SequenceExtensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Piecewise linear extension `f(t) = S(k) + (t - k) • (S(k + 1) - S(k))` for `k ≤ t < k + 1`
of a sequence `S : ℤ → E`. -/
noncomputable def linearExtension (S : ℤ → E) (t : ℝ) : E :=
  S ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (S (⌊t⌋ + 1) - S ⌊t⌋)

/-- Definitional unfolding of `linearExtension`. -/
theorem linearExtension_def (S : ℤ → E) (t : ℝ) :
    linearExtension S t = S ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (S (⌊t⌋ + 1) - S ⌊t⌋) := by rfl

/-- At every integer `k : ℤ`, `linearExtension S k` agrees with `S k`. -/
@[simp]
theorem linearExtension_int (S : ℤ → E) (k : ℤ) : linearExtension S k = S k := by
  simp [linearExtension_def]

/-- Formula for `linearExtension S t` on `[k, k + 1)`. -/
theorem linearExtension_eq_of_mem_Ico (S : ℤ → E) (k : ℤ) {t : ℝ}
    (ht : t ∈ Ico (k : ℝ) ((k : ℝ) + 1)) :
    linearExtension S t = S k + (t - (k : ℝ)) • (S (k + 1) - S k) := by
  have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨ht.1, ht.2⟩
  rw [linearExtension_def, hfl]

/-- Formula for `linearExtension S t` on `[k, k + 1]`, including the right endpoint `k + 1`. -/
theorem linearExtension_eq_of_mem_Icc (S : ℤ → E) (k : ℤ) {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    linearExtension S t = S k + (t - (k : ℝ)) • (S (k + 1) - S k) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact linearExtension_eq_of_mem_Ico S k ⟨ht.1, hlt⟩
  · have h1 : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [h1, linearExtension_int, ← h1]
    simp

/-- Shifting `linearExtension S` by an integer `m : ℤ` shifts the underlying sequence by `m`. -/
theorem linearExtension_add_int (S : ℤ → E) (t : ℝ) (m : ℤ) :
    linearExtension S (t + (m : ℝ)) = linearExtension (fun k : ℤ ↦ S (k + m)) t := by
  rw [linearExtension_def, linearExtension_def, Int.floor_add_intCast]
  push_cast
  have hsub : t + (m : ℝ) - ((⌊t⌋ : ℝ) + (m : ℝ)) = t - (⌊t⌋ : ℝ) := by ring
  have hidx : ⌊t⌋ + m + 1 = ⌊t⌋ + 1 + m := add_right_comm ⌊t⌋ m 1
  rw [hsub, hidx]

/-- Shifting `linearExtension S` backward by an integer `m : ℤ` shifts `S` by `-m`. -/
theorem linearExtension_sub_int (S : ℤ → E) (t : ℝ) (m : ℤ) :
    linearExtension S (t - (m : ℝ)) = linearExtension (fun k : ℤ ↦ S (k - m)) t := by
  have heq : t - (m : ℝ) = t + ((-m : ℤ) : ℝ) := by push_cast; ring
  rw [heq, linearExtension_add_int]
  simp [sub_eq_add_neg]

/-- `linearExtension S` is continuous on every closed unit interval `[k, k + 1]`. -/
theorem continuousOn_linearExtension_Icc (S : ℤ → E) (k : ℤ) :
    ContinuousOn (linearExtension S) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
  refine (((continuous_const (y := S k)).add
    ((continuous_id.sub (continuous_const (y := (k : ℝ)))).smul
      (continuous_const (y := S (k + 1) - S k)))).continuousOn).congr ?_
  intro t ht
  exact linearExtension_eq_of_mem_Icc S k ht

/-- `linearExtension S` is continuous on `ℝ` for every sequence `S : ℤ → E`. -/
theorem continuous_linearExtension (S : ℤ → E) : Continuous (linearExtension S) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let k : ℤ := ⌊t⌋
  have hunion : ContinuousOn (linearExtension S)
      (Icc (((k - 1 : ℤ) : ℝ)) (((k - 1 : ℤ) : ℝ) + 1) ∪ Icc (k : ℝ) ((k : ℝ) + 1)) :=
    (continuousOn_linearExtension_Icc S (k - 1)).union_of_isClosed
      (continuousOn_linearExtension_Icc S k) isClosed_Icc isClosed_Icc
  have hsub : Ioo (((k - 1 : ℤ) : ℝ)) ((k : ℝ) + 1) ⊆
      Icc (((k - 1 : ℤ) : ℝ)) (((k - 1 : ℤ) : ℝ) + 1) ∪ Icc (k : ℝ) ((k : ℝ) + 1) := by
    intro u hu
    rcases le_total u (k : ℝ) with hle | hge
    · exact Or.inl ⟨hu.1.le, by push_cast; linarith⟩
    · exact Or.inr ⟨hge, hu.2.le⟩
  have hmem : t ∈ Ioo (((k - 1 : ℤ) : ℝ)) ((k : ℝ) + 1) :=
    ⟨by push_cast; linarith [Int.floor_le t], Int.lt_floor_add_one t⟩
  exact (hunion.mono hsub).continuousAt (Ioo_mem_nhds hmem.1 hmem.2)

/-- `linearExtension S` belongs to `PC_ℤ(ℝ; E)` for every sequence `S : ℤ → E`. -/
theorem isPiecewiseContinuousZ_linearExtension (S : ℤ → E) :
    IsPiecewiseContinuousZ (linearExtension S) :=
  isPiecewiseContinuousZ_of_continuous (continuous_linearExtension S)

/-- If `S : ℤ → E` is discrete almost automorphic, then `linearExtension S` is `ℤ`-almost
automorphic (first claim in the proof of Theorem `lastth`). -/
theorem isZAlmostAutomorphic_linearExtension {S : ℤ → E} (hS : IsDiscreteAlmostAutomorphic S) :
    IsZAlmostAutomorphic (linearExtension S) := by
  rw [isZAlmostAutomorphic_iff]
  refine ⟨isPiecewiseContinuousZ_linearExtension S, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, Stilde, hlim⟩ := (isDiscreteAlmostAutomorphic_iff.mp hS) s'
  refine ⟨φ, hφ, linearExtension Stilde, fun t ↦ ⟨?_, ?_⟩⟩
  · have h1 : Tendsto (fun n ↦ S (⌊t⌋ + s' (φ n))) atTop (𝓝 (Stilde ⌊t⌋)) := (hlim ⌊t⌋).1
    have h2 : Tendsto (fun n ↦ S (⌊t⌋ + 1 + s' (φ n))) atTop (𝓝 (Stilde (⌊t⌋ + 1))) :=
      (hlim (⌊t⌋ + 1)).1
    have hcomb : Tendsto (fun n ↦ S (⌊t⌋ + s' (φ n)) +
        (t - (⌊t⌋ : ℝ)) • (S (⌊t⌋ + 1 + s' (φ n)) - S (⌊t⌋ + s' (φ n)))) atTop
        (𝓝 (Stilde ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (Stilde (⌊t⌋ + 1) - Stilde ⌊t⌋))) :=
      h1.add (tendsto_const_nhds.smul (h2.sub h1))
    have heq1 : (fun n ↦ linearExtension S (t + (s' (φ n) : ℝ))) =
        (fun n ↦ S (⌊t⌋ + s' (φ n)) +
          (t - (⌊t⌋ : ℝ)) • (S (⌊t⌋ + 1 + s' (φ n)) - S (⌊t⌋ + s' (φ n)))) := by
      funext n
      rw [linearExtension_add_int, linearExtension_def]
    have heq2 : linearExtension Stilde t =
        Stilde ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (Stilde (⌊t⌋ + 1) - Stilde ⌊t⌋) :=
      linearExtension_def Stilde t
    rw [heq1, heq2]
    exact hcomb
  · have h1 : Tendsto (fun n ↦ Stilde (⌊t⌋ - s' (φ n))) atTop (𝓝 (S ⌊t⌋)) := (hlim ⌊t⌋).2
    have h2 : Tendsto (fun n ↦ Stilde (⌊t⌋ + 1 - s' (φ n))) atTop (𝓝 (S (⌊t⌋ + 1))) :=
      (hlim (⌊t⌋ + 1)).2
    have hcomb : Tendsto (fun n ↦ Stilde (⌊t⌋ - s' (φ n)) +
        (t - (⌊t⌋ : ℝ)) • (Stilde (⌊t⌋ + 1 - s' (φ n)) - Stilde (⌊t⌋ - s' (φ n)))) atTop
        (𝓝 (S ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (S (⌊t⌋ + 1) - S ⌊t⌋))) :=
      h1.add (tendsto_const_nhds.smul (h2.sub h1))
    have heq1 : (fun n ↦ linearExtension Stilde (t - (s' (φ n) : ℝ))) =
        (fun n ↦ Stilde (⌊t⌋ - s' (φ n)) +
          (t - (⌊t⌋ : ℝ)) • (Stilde (⌊t⌋ + 1 - s' (φ n)) - Stilde (⌊t⌋ - s' (φ n)))) := by
      funext n
      rw [linearExtension_sub_int, linearExtension_def]
    have heq2 : linearExtension S t = S ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (S (⌊t⌋ + 1) - S ⌊t⌋) :=
      linearExtension_def S t
    rw [heq1, heq2]
    exact hcomb

/-- If `S : ℤ → E` is discrete almost automorphic, then `linearExtension S` is uniformly
continuous on `ℝ` (second claim in the proof of Theorem `lastth`). -/
theorem uniformContinuous_linearExtension {S : ℤ → E} (hS : IsDiscreteAlmostAutomorphic S) :
    UniformContinuous (linearExtension S) := by
  obtain ⟨M, hM_pos, hM⟩ := hS.exists_norm_le
  have h4M : 0 < 4 * M := by positivity
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨min (1 / 2) (ε / (4 * M)), lt_min (by norm_num) (div_pos hε h4M), fun t₁ t₂ hdist ↦ ?_⟩
  have haux : ∀ a b : ℝ, a ≤ b → b - a < min (1 / 2) (ε / (4 * M)) →
      ‖linearExtension S a - linearExtension S b‖ < ε := by
    intro a b hab hba
    have hhalf : b - a < 1 / 2 := hba.trans_le (min_le_left _ _)
    have heps : b - a < ε / (4 * M) := hba.trans_le (min_le_right _ _)
    let k : ℤ := ⌊a⌋
    have ha_ge : (k : ℝ) ≤ a := Int.floor_le a
    have ha_lt : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
    rcases lt_or_ge b ((k : ℝ) + 1) with hlt1 | hge1
    · have ha_eq : linearExtension S a = S k + (a - (k : ℝ)) • (S (k + 1) - S k) :=
        linearExtension_eq_of_mem_Ico S k ⟨ha_ge, ha_lt⟩
      have hb_eq : linearExtension S b = S k + (b - (k : ℝ)) • (S (k + 1) - S k) :=
        linearExtension_eq_of_mem_Ico S k ⟨ha_ge.trans hab, hlt1⟩
      have hdiff : linearExtension S a - linearExtension S b = (a - b) • (S (k + 1) - S k) := by
        rw [ha_eq, hb_eq]
        module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      have hstep : ‖S (k + 1) - S k‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM (k + 1), hM k])
      calc (b - a) * ‖S (k + 1) - S k‖ ≤ (b - a) * (2 * M) :=
            mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr hab)
        _ < (ε / (4 * M)) * (2 * M) := mul_lt_mul_of_pos_right heps (by positivity)
        _ = ε / 2 := by field_simp [hM_pos.ne']; ring
        _ < ε := half_lt_self hε
    · have hb_lt2 : b < ((k + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
      have ha_eq : linearExtension S a = S k + (a - (k : ℝ)) • (S (k + 1) - S k) :=
        linearExtension_eq_of_mem_Ico S k ⟨ha_ge, ha_lt⟩
      have hb_eq : linearExtension S b =
          S (k + 1) + (b - ((k + 1 : ℤ) : ℝ)) • (S (k + 1 + 1) - S (k + 1)) :=
        linearExtension_eq_of_mem_Ico S (k + 1) ⟨by push_cast; exact hge1, hb_lt2⟩
      have hdiff : linearExtension S a - linearExtension S b =
          (a - ((k + 1 : ℤ) : ℝ)) • (S (k + 1) - S k) -
            (b - ((k + 1 : ℤ) : ℝ)) • (S (k + 1 + 1) - S (k + 1)) := by
        have hsc : b - ((k + 1 : ℤ) : ℝ) = b - (k : ℝ) - 1 := by push_cast; ring
        have hsc' : a - ((k + 1 : ℤ) : ℝ) = a - (k : ℝ) - 1 := by push_cast; ring
        rw [ha_eq, hb_eq, hsc, hsc']
        module
      have h1 : ‖S (k + 1) - S k‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM (k + 1), hM k])
      have h2 : ‖S (k + 1 + 1) - S (k + 1)‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM (k + 1 + 1), hM (k + 1)])
      have ha_le1' : a ≤ ((k + 1 : ℤ) : ℝ) := by push_cast; exact ha_lt.le
      have hb_ge1' : ((k + 1 : ℤ) : ℝ) ≤ b := by push_cast; exact hge1
      rw [hdiff]
      calc ‖(a - ((k + 1 : ℤ) : ℝ)) • (S (k + 1) - S k) -
              (b - ((k + 1 : ℤ) : ℝ)) • (S (k + 1 + 1) - S (k + 1))‖
          ≤ ‖(a - ((k + 1 : ℤ) : ℝ)) • (S (k + 1) - S k)‖ +
              ‖(b - ((k + 1 : ℤ) : ℝ)) • (S (k + 1 + 1) - S (k + 1))‖ := norm_sub_le _ _
        _ = (((k + 1 : ℤ) : ℝ) - a) * ‖S (k + 1) - S k‖ +
              (b - ((k + 1 : ℤ) : ℝ)) * ‖S (k + 1 + 1) - S (k + 1)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr ha_le1'), abs_of_nonneg (sub_nonneg.mpr hb_ge1')]
        _ ≤ (((k + 1 : ℤ) : ℝ) - a) * (2 * M) + (b - ((k + 1 : ℤ) : ℝ)) * (2 * M) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha_le1'))
              (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hb_ge1'))
        _ = (b - a) * (2 * M) := by ring
        _ < (ε / (4 * M)) * (2 * M) := mul_lt_mul_of_pos_right heps (by positivity)
        _ = ε / 2 := by field_simp [hM_pos.ne']; ring
        _ < ε := half_lt_self hε
  rw [dist_eq_norm] at hdist ⊢
  rcases le_total t₁ t₂ with hle | hge
  · refine haux t₁ t₂ hle ?_
    rwa [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
  · rw [norm_sub_rev]
    refine haux t₂ t₁ hge ?_
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hge)] at hdist

/-- **Theorem `lastth`**: If `S : ℤ → E` is discrete almost automorphic, then its piecewise
linear extension `linearExtension S` is compact almost automorphic. -/
theorem isCompactAlmostAutomorphic_linearExtension {S : ℤ → E}
    (hS : IsDiscreteAlmostAutomorphic S) :
    IsCompactAlmostAutomorphic (linearExtension S) :=
  isCompactAlmostAutomorphic_iff_isZAlmostAutomorphic_and_uniformContinuous.mpr
    ⟨isZAlmostAutomorphic_linearExtension hS, uniformContinuous_linearExtension hS⟩

/-- **Extension theorem for almost automorphic sequences (Theorem `lastth`)**: Every discrete
almost automorphic sequence `S : ℤ → E` extends to a compact almost automorphic function
`f : ℝ → E` with `f|_ℤ = S`. -/
theorem exists_compactAlmostAutomorphic_restrict_int {S : ℤ → E}
    (hS : IsDiscreteAlmostAutomorphic S) :
    ∃ f : ℝ → E, IsCompactAlmostAutomorphic f ∧ ∀ k : ℤ, f k = S k :=
  ⟨linearExtension S, isCompactAlmostAutomorphic_linearExtension hS, linearExtension_int S⟩

end SequenceExtensions

section DiscontinuousExtension

/-- **Discontinuous extension theorem (Section 4.1)**: Every discrete almost automorphic sequence
`S : ℤ → E` extends to a bounded `ℤ`-almost automorphic function `f : ℝ → E` with `f|_ℤ = S`. -/
theorem exists_boundedZAA_restrict_int {E : Type*} [NormedAddCommGroup E] {S : ℤ → E}
    (hS : IsDiscreteAlmostAutomorphic S) :
    ∃ f : ℝ → E, IsBoundedZAlmostAutomorphic f ∧ ∀ k : ℤ, f k = S k :=
  ⟨fun t : ℝ ↦ S ⌊t⌋, isBoundedZAlmostAutomorphic_comp_floor_of_discrete hS,
    fun k ↦ by simp⟩

end DiscontinuousExtension

/-! ### Compact Almost Automorphic Functions Which Are Not Almost Periodic (Section 4.2) -/

section NonAlmostPeriodicExamples

/-- **Example 1 (Section 4.2)**: If `S : ℤ → E` is discrete almost automorphic but not discrete
almost periodic, then `linearExtension S` is compact almost automorphic and not Bochner almost
periodic. -/
theorem not_isBochnerAlmostPeriodic_linearExtension {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : ℤ → E} (hS : IsDiscreteAlmostAutomorphic S)
    (hnot : ¬ IsDiscreteAlmostPeriodic S) :
    IsCompactAlmostAutomorphic (linearExtension S) ∧
      ¬ IsBochnerAlmostPeriodic (linearExtension S) :=
  ⟨isCompactAlmostAutomorphic_linearExtension hS,
    fun hap ↦ hnot (by simpa only [linearExtension_int] using hap.restrict_int)⟩

/-- Midpoint-modulated piecewise linear extension `F(t)` of a sequence `x : ℤ → ℝ` and a function
`f : ℝ → ℝ` on each unit interval `[n, n + 1)`:
- `F(t) = x(n) + 2(t - n)(f(n + 1/2) - x(n))` for `t ∈ [n, n + 1/2)`,
- `F(t) = f(n + 1/2) + 2(t - n - 1/2)(x(n + 1) - f(n + 1/2))` for `t ∈ [n + 1/2, n + 1)`. -/
noncomputable def midpointExtension (x : ℤ → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < (⌊t⌋ : ℝ) + 1 / 2 then
    x ⌊t⌋ + 2 * (t - (⌊t⌋ : ℝ)) * (f ((⌊t⌋ : ℝ) + 1 / 2) - x ⌊t⌋)
  else
    f ((⌊t⌋ : ℝ) + 1 / 2) +
      2 * (t - (⌊t⌋ : ℝ) - 1 / 2) * (x (⌊t⌋ + 1) - f ((⌊t⌋ : ℝ) + 1 / 2))

/-- Definitional unfolding of `midpointExtension`. -/
theorem midpointExtension_def (x : ℤ → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    midpointExtension x f t =
      if t < (⌊t⌋ : ℝ) + 1 / 2 then
        x ⌊t⌋ + 2 * (t - (⌊t⌋ : ℝ)) * (f ((⌊t⌋ : ℝ) + 1 / 2) - x ⌊t⌋)
      else
        f ((⌊t⌋ : ℝ) + 1 / 2) +
          2 * (t - (⌊t⌋ : ℝ) - 1 / 2) * (x (⌊t⌋ + 1) - f ((⌊t⌋ : ℝ) + 1 / 2)) := by rfl

/-- At every integer `n : ℤ`, `midpointExtension x f n` agrees with `x n`. -/
@[simp]
theorem midpointExtension_int (x : ℤ → ℝ) (f : ℝ → ℝ) (n : ℤ) :
    midpointExtension x f n = x n := by
  rw [midpointExtension_def, Int.floor_intCast]
  split_ifs with hlt
  · ring
  · exfalso; linarith

/-- Formula for `midpointExtension x f t` on the closed left half-interval `[n, n + 1/2]`. -/
theorem midpointExtension_eq_left (x : ℤ → ℝ) (f : ℝ → ℝ) (n : ℤ) {t : ℝ}
    (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2)) :
    midpointExtension x f t = x n + 2 * (t - (n : ℝ)) * (f ((n : ℝ) + 1 / 2) - x n) := by
  have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨ht.1, by linarith [ht.2]⟩
  rw [midpointExtension_def, hfl]
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd le_rfl (not_le.mpr h))]
    ring

/-- Formula for `midpointExtension x f t` on the closed right half-interval `[n + 1/2, n + 1]`. -/
theorem midpointExtension_eq_right (x : ℤ → ℝ) (f : ℝ → ℝ) (n : ℤ) {t : ℝ}
    (ht : t ∈ Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 1)) :
    midpointExtension x f t =
      f ((n : ℝ) + 1 / 2) + 2 * (t - (n : ℝ) - 1 / 2) * (x (n + 1) - f ((n : ℝ) + 1 / 2)) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], hlt⟩
    rw [midpointExtension_def, hfl, ite_eq_right_iff.mpr (fun h ↦ absurd ht.1 (not_le.mpr h))]
  · have h1 : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [h1, midpointExtension_int, ← h1]
    ring

/-- Shifting `midpointExtension x f` by an integer `m : ℤ` shifts both `x` and `f` by `m`. -/
theorem midpointExtension_add_int (x : ℤ → ℝ) (f : ℝ → ℝ) (t : ℝ) (m : ℤ) :
    midpointExtension x f (t + (m : ℝ)) =
      midpointExtension (fun k : ℤ ↦ x (k + m)) (fun u : ℝ ↦ f (u + (m : ℝ))) t := by
  rw [midpointExtension_def, midpointExtension_def, Int.floor_add_intCast]
  push_cast
  have hcond : (t + (m : ℝ) < (⌊t⌋ : ℝ) + (m : ℝ) + 1 / 2) ↔ (t < (⌊t⌋ : ℝ) + 1 / 2) := by
    constructor <;> intro h <;> linarith
  have hmid : (⌊t⌋ : ℝ) + (m : ℝ) + 1 / 2 = (⌊t⌋ : ℝ) + 1 / 2 + (m : ℝ) := by ring
  have hsub1 : t + (m : ℝ) - ((⌊t⌋ : ℝ) + (m : ℝ)) = t - (⌊t⌋ : ℝ) := by ring
  have hsub2 : t + (m : ℝ) - ((⌊t⌋ : ℝ) + (m : ℝ)) - 1 / 2 = t - (⌊t⌋ : ℝ) - 1 / 2 := by ring
  have hidx : ⌊t⌋ + m + 1 = ⌊t⌋ + 1 + m := add_right_comm ⌊t⌋ m 1
  by_cases h : t < (⌊t⌋ : ℝ) + 1 / 2
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond.mpr h) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), hmid, hsub1]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd (hcond.mp hy) h),
      ite_eq_right_iff.mpr (fun hy ↦ absurd hy h), hmid, hsub2, hidx]

/-- Shifting `midpointExtension x f` backward by an integer `m : ℤ` shifts `x` and `f` by `-m`. -/
theorem midpointExtension_sub_int (x : ℤ → ℝ) (f : ℝ → ℝ) (t : ℝ) (m : ℤ) :
    midpointExtension x f (t - (m : ℝ)) =
      midpointExtension (fun k : ℤ ↦ x (k - m)) (fun u : ℝ ↦ f (u - (m : ℝ))) t := by
  have heq : t - (m : ℝ) = t + ((-m : ℤ) : ℝ) := by push_cast; ring
  rw [heq, midpointExtension_add_int]
  simp [sub_eq_add_neg]

/-- `midpointExtension x f` is continuous on every closed unit interval `[n, n + 1]`. -/
theorem continuousOn_midpointExtension_Icc (x : ℤ → ℝ) (f : ℝ → ℝ) (n : ℤ) :
    ContinuousOn (midpointExtension x f) (Icc (n : ℝ) ((n : ℝ) + 1)) := by
  have hleft : ContinuousOn (midpointExtension x f) (Icc (n : ℝ) ((n : ℝ) + 1 / 2)) :=
    ((continuous_const.add
      ((continuous_const.mul (continuous_id.sub continuous_const)).mul
        continuous_const)).continuousOn).congr fun t ht ↦ midpointExtension_eq_left x f n ht
  have hright : ContinuousOn (midpointExtension x f) (Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 1)) :=
    ((continuous_const.add
      ((continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)).mul
        continuous_const)).continuousOn).congr fun t ht ↦ midpointExtension_eq_right x f n ht
  have hunion : Icc (n : ℝ) ((n : ℝ) + 1 / 2) ∪ Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 1) =
      Icc (n : ℝ) ((n : ℝ) + 1) :=
    Icc_union_Icc_eq_Icc (by linarith) (by linarith)
  rw [← hunion]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

/-- `midpointExtension x f` is continuous on `ℝ`. -/
theorem continuous_midpointExtension (x : ℤ → ℝ) (f : ℝ → ℝ) :
    Continuous (midpointExtension x f) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let n : ℤ := ⌊t⌋
  have hunion : ContinuousOn (midpointExtension x f)
      (Icc (((n - 1 : ℤ) : ℝ)) (((n - 1 : ℤ) : ℝ) + 1) ∪ Icc (n : ℝ) ((n : ℝ) + 1)) :=
    (continuousOn_midpointExtension_Icc x f (n - 1)).union_of_isClosed
      (continuousOn_midpointExtension_Icc x f n) isClosed_Icc isClosed_Icc
  have hsub : Ioo (((n - 1 : ℤ) : ℝ)) ((n : ℝ) + 1) ⊆
      Icc (((n - 1 : ℤ) : ℝ)) (((n - 1 : ℤ) : ℝ) + 1) ∪ Icc (n : ℝ) ((n : ℝ) + 1) := by
    intro u hu
    rcases le_total u (n : ℝ) with hle | hge
    · exact Or.inl ⟨hu.1.le, by push_cast; linarith⟩
    · exact Or.inr ⟨hge, hu.2.le⟩
  have hmem : t ∈ Ioo (((n - 1 : ℤ) : ℝ)) ((n : ℝ) + 1) :=
    ⟨by push_cast; linarith [Int.floor_le t], Int.lt_floor_add_one t⟩
  exact (hunion.mono hsub).continuousAt (Ioo_mem_nhds hmem.1 hmem.2)

/-- `midpointExtension x f` belongs to `PC_ℤ(ℝ; ℝ)`. -/
theorem isPiecewiseContinuousZ_midpointExtension (x : ℤ → ℝ) (f : ℝ → ℝ) :
    IsPiecewiseContinuousZ (midpointExtension x f) :=
  isPiecewiseContinuousZ_of_continuous (continuous_midpointExtension x f)

/-- If `x : ℤ → ℝ` is discrete almost automorphic and `f : ℝ → ℝ` is almost automorphic, then
`midpointExtension x f` is `ℤ`-almost automorphic. -/
theorem isZAlmostAutomorphic_midpointExtension {x : ℤ → ℝ} {f : ℝ → ℝ}
    (hx : IsDiscreteAlmostAutomorphic x) (hf : IsAlmostAutomorphic f) :
    IsZAlmostAutomorphic (midpointExtension x f) := by
  rw [isZAlmostAutomorphic_iff]
  refine ⟨isPiecewiseContinuousZ_midpointExtension x f, fun s' ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, xtilde, hx_lim⟩ := (isDiscreteAlmostAutomorphic_iff.mp hx) s'
  obtain ⟨φ₂, hφ₂, ftilde, hf_lim⟩ :=
    (isAlmostAutomorphic_iff.mp hf).2 (fun n ↦ (s' (φ₁ n) : ℝ))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  refine ⟨φ, hφ₁.comp hφ₂, midpointExtension xtilde ftilde, fun t ↦ ⟨?_, ?_⟩⟩
  · have hxn : Tendsto (fun n ↦ x (⌊t⌋ + s' (φ n))) atTop (𝓝 (xtilde ⌊t⌋)) :=
      (hx_lim ⌊t⌋).1.comp hφ₂.tendsto_atTop
    have hxn1 : Tendsto (fun n ↦ x (⌊t⌋ + 1 + s' (φ n))) atTop (𝓝 (xtilde (⌊t⌋ + 1))) :=
      (hx_lim (⌊t⌋ + 1)).1.comp hφ₂.tendsto_atTop
    have hfmid : Tendsto (fun n ↦ f ((⌊t⌋ : ℝ) + 1 / 2 + (s' (φ n) : ℝ))) atTop
        (𝓝 (ftilde ((⌊t⌋ : ℝ) + 1 / 2))) :=
      (hf_lim ((⌊t⌋ : ℝ) + 1 / 2)).1
    by_cases h : t < (⌊t⌋ : ℝ) + 1 / 2
    · have hcomb : Tendsto (fun n ↦ x (⌊t⌋ + s' (φ n)) +
          2 * (t - (⌊t⌋ : ℝ)) * (f ((⌊t⌋ : ℝ) + 1 / 2 + (s' (φ n) : ℝ)) - x (⌊t⌋ + s' (φ n))))
          atTop (𝓝 (xtilde ⌊t⌋ + 2 * (t - (⌊t⌋ : ℝ)) *
            (ftilde ((⌊t⌋ : ℝ) + 1 / 2) - xtilde ⌊t⌋))) :=
        hxn.add (tendsto_const_nhds.mul (hfmid.sub hxn))
      have heq1 : (fun n ↦ midpointExtension x f (t + (s' (φ n) : ℝ))) =
          (fun n ↦ x (⌊t⌋ + s' (φ n)) +
            2 * (t - (⌊t⌋ : ℝ)) *
              (f ((⌊t⌋ : ℝ) + 1 / 2 + (s' (φ n) : ℝ)) - x (⌊t⌋ + s' (φ n)))) := by
        funext n
        rw [midpointExtension_add_int, midpointExtension_def,
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      have heq2 : midpointExtension xtilde ftilde t =
          xtilde ⌊t⌋ + 2 * (t - (⌊t⌋ : ℝ)) * (ftilde ((⌊t⌋ : ℝ) + 1 / 2) - xtilde ⌊t⌋) := by
        rw [midpointExtension_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      rw [heq1, heq2]
      exact hcomb
    · have hcomb : Tendsto (fun n ↦ f ((⌊t⌋ : ℝ) + 1 / 2 + (s' (φ n) : ℝ)) +
          2 * (t - (⌊t⌋ : ℝ) - 1 / 2) *
            (x (⌊t⌋ + 1 + s' (φ n)) - f ((⌊t⌋ : ℝ) + 1 / 2 + (s' (φ n) : ℝ))))
          atTop (𝓝 (ftilde ((⌊t⌋ : ℝ) + 1 / 2) +
            2 * (t - (⌊t⌋ : ℝ) - 1 / 2) * (xtilde (⌊t⌋ + 1) - ftilde ((⌊t⌋ : ℝ) + 1 / 2)))) :=
        hfmid.add (tendsto_const_nhds.mul (hxn1.sub hfmid))
      have heq1 : (fun n ↦ midpointExtension x f (t + (s' (φ n) : ℝ))) =
          (fun n ↦ f ((⌊t⌋ : ℝ) + 1 / 2 + (s' (φ n) : ℝ)) +
            2 * (t - (⌊t⌋ : ℝ) - 1 / 2) *
              (x (⌊t⌋ + 1 + s' (φ n)) - f ((⌊t⌋ : ℝ) + 1 / 2 + (s' (φ n) : ℝ)))) := by
        funext n
        rw [midpointExtension_add_int, midpointExtension_def,
          ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
      have heq2 : midpointExtension xtilde ftilde t =
          ftilde ((⌊t⌋ : ℝ) + 1 / 2) +
            2 * (t - (⌊t⌋ : ℝ) - 1 / 2) * (xtilde (⌊t⌋ + 1) - ftilde ((⌊t⌋ : ℝ) + 1 / 2)) := by
        rw [midpointExtension_def, ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
      rw [heq1, heq2]
      exact hcomb
  · have hxn : Tendsto (fun n ↦ xtilde (⌊t⌋ - s' (φ n))) atTop (𝓝 (x ⌊t⌋)) :=
      (hx_lim ⌊t⌋).2.comp hφ₂.tendsto_atTop
    have hxn1 : Tendsto (fun n ↦ xtilde (⌊t⌋ + 1 - s' (φ n))) atTop (𝓝 (x (⌊t⌋ + 1))) :=
      (hx_lim (⌊t⌋ + 1)).2.comp hφ₂.tendsto_atTop
    have hfmid : Tendsto (fun n ↦ ftilde ((⌊t⌋ : ℝ) + 1 / 2 - (s' (φ n) : ℝ))) atTop
        (𝓝 (f ((⌊t⌋ : ℝ) + 1 / 2))) :=
      (hf_lim ((⌊t⌋ : ℝ) + 1 / 2)).2
    by_cases h : t < (⌊t⌋ : ℝ) + 1 / 2
    · have hcomb : Tendsto (fun n ↦ xtilde (⌊t⌋ - s' (φ n)) +
          2 * (t - (⌊t⌋ : ℝ)) *
            (ftilde ((⌊t⌋ : ℝ) + 1 / 2 - (s' (φ n) : ℝ)) - xtilde (⌊t⌋ - s' (φ n))))
          atTop (𝓝 (x ⌊t⌋ + 2 * (t - (⌊t⌋ : ℝ)) * (f ((⌊t⌋ : ℝ) + 1 / 2) - x ⌊t⌋))) :=
        hxn.add (tendsto_const_nhds.mul (hfmid.sub hxn))
      have heq1 : (fun n ↦ midpointExtension xtilde ftilde (t - (s' (φ n) : ℝ))) =
          (fun n ↦ xtilde (⌊t⌋ - s' (φ n)) +
            2 * (t - (⌊t⌋ : ℝ)) *
              (ftilde ((⌊t⌋ : ℝ) + 1 / 2 - (s' (φ n) : ℝ)) - xtilde (⌊t⌋ - s' (φ n)))) := by
        funext n
        rw [midpointExtension_sub_int, midpointExtension_def,
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      have heq2 : midpointExtension x f t =
          x ⌊t⌋ + 2 * (t - (⌊t⌋ : ℝ)) * (f ((⌊t⌋ : ℝ) + 1 / 2) - x ⌊t⌋) := by
        rw [midpointExtension_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      rw [heq1, heq2]
      exact hcomb
    · have hcomb : Tendsto (fun n ↦ ftilde ((⌊t⌋ : ℝ) + 1 / 2 - (s' (φ n) : ℝ)) +
          2 * (t - (⌊t⌋ : ℝ) - 1 / 2) *
            (xtilde (⌊t⌋ + 1 - s' (φ n)) - ftilde ((⌊t⌋ : ℝ) + 1 / 2 - (s' (φ n) : ℝ))))
          atTop (𝓝 (f ((⌊t⌋ : ℝ) + 1 / 2) +
            2 * (t - (⌊t⌋ : ℝ) - 1 / 2) * (x (⌊t⌋ + 1) - f ((⌊t⌋ : ℝ) + 1 / 2)))) :=
        hfmid.add (tendsto_const_nhds.mul (hxn1.sub hfmid))
      have heq1 : (fun n ↦ midpointExtension xtilde ftilde (t - (s' (φ n) : ℝ))) =
          (fun n ↦ ftilde ((⌊t⌋ : ℝ) + 1 / 2 - (s' (φ n) : ℝ)) +
            2 * (t - (⌊t⌋ : ℝ) - 1 / 2) *
              (xtilde (⌊t⌋ + 1 - s' (φ n)) - ftilde ((⌊t⌋ : ℝ) + 1 / 2 - (s' (φ n) : ℝ)))) := by
        funext n
        rw [midpointExtension_sub_int, midpointExtension_def,
          ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
      have heq2 : midpointExtension x f t =
          f ((⌊t⌋ : ℝ) + 1 / 2) +
            2 * (t - (⌊t⌋ : ℝ) - 1 / 2) * (x (⌊t⌋ + 1) - f ((⌊t⌋ : ℝ) + 1 / 2)) := by
        rw [midpointExtension_def, ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
      rw [heq1, heq2]
      exact hcomb

/-- If `x : ℤ → ℝ` is discrete almost automorphic and `f : ℝ → ℝ` is almost automorphic, then
`midpointExtension x f` is bounded `ℤ`-almost automorphic. -/
theorem isBoundedZAlmostAutomorphic_midpointExtension {x : ℤ → ℝ} {f : ℝ → ℝ}
    (hx : IsDiscreteAlmostAutomorphic x) (hf : IsAlmostAutomorphic f) :
    IsBoundedZAlmostAutomorphic (midpointExtension x f) := by
  obtain ⟨Mx, hMx_pos, hMx⟩ := hx.exists_norm_le
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  let M : ℝ := max Mx (max Mf 1)
  have hM_pos : 0 < M := lt_of_lt_of_le hMx_pos (le_max_left _ _)
  refine isBoundedZAlmostAutomorphic_iff.mpr
    ⟨isZAlmostAutomorphic_midpointExtension hx hf, isBounded_iff_forall_norm_le.mpr ⟨3 * M, ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  rw [Real.norm_eq_abs, midpointExtension_def]
  have hx1 : |x ⌊t⌋| ≤ M := by
    have h0 : |x ⌊t⌋| ≤ Mx := by simpa [Real.norm_eq_abs] using hMx ⌊t⌋
    exact h0.trans (le_max_left _ _)
  have hx2 : |x (⌊t⌋ + 1)| ≤ M := by
    have h0 : |x (⌊t⌋ + 1)| ≤ Mx := by simpa [Real.norm_eq_abs] using hMx (⌊t⌋ + 1)
    exact h0.trans (le_max_left _ _)
  have hf1 : |f ((⌊t⌋ : ℝ) + 1 / 2)| ≤ M := by
    have h0 : |f ((⌊t⌋ : ℝ) + 1 / 2)| ≤ Mf := by
      simpa [Real.norm_eq_abs] using hMf _ ⟨(⌊t⌋ : ℝ) + 1 / 2, rfl⟩
    exact h0.trans ((le_max_left _ _).trans (le_max_right _ _))
  split_ifs with hlt
  · have ht0 : 0 ≤ t - (⌊t⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le t)
    have ht1 : t - (⌊t⌋ : ℝ) ≤ 1 / 2 := by linarith
    calc |x ⌊t⌋ + 2 * (t - (⌊t⌋ : ℝ)) * (f ((⌊t⌋ : ℝ) + 1 / 2) - x ⌊t⌋)|
        ≤ |x ⌊t⌋| + |2 * (t - (⌊t⌋ : ℝ)) * (f ((⌊t⌋ : ℝ) + 1 / 2) - x ⌊t⌋)| := abs_add_le _ _
      _ = |x ⌊t⌋| + 2 * (t - (⌊t⌋ : ℝ)) * |f ((⌊t⌋ : ℝ) + 1 / 2) - x ⌊t⌋| := by
          rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg ht0]
      _ ≤ M + 2 * (1 / 2) * (M + M) := by
          gcongr
          exact (abs_sub _ _).trans (by linarith)
      _ = 3 * M := by ring
  · have ht0 : 0 ≤ t - (⌊t⌋ : ℝ) - 1 / 2 := by linarith
    have ht1 : t - (⌊t⌋ : ℝ) - 1 / 2 ≤ 1 / 2 := by linarith [Int.lt_floor_add_one t]
    calc |f ((⌊t⌋ : ℝ) + 1 / 2) +
            2 * (t - (⌊t⌋ : ℝ) - 1 / 2) * (x (⌊t⌋ + 1) - f ((⌊t⌋ : ℝ) + 1 / 2))|
        ≤ |f ((⌊t⌋ : ℝ) + 1 / 2)| +
            |2 * (t - (⌊t⌋ : ℝ) - 1 / 2) * (x (⌊t⌋ + 1) - f ((⌊t⌋ : ℝ) + 1 / 2))| := abs_add_le _ _
      _ = |f ((⌊t⌋ : ℝ) + 1 / 2)| +
            2 * (t - (⌊t⌋ : ℝ) - 1 / 2) * |x (⌊t⌋ + 1) - f ((⌊t⌋ : ℝ) + 1 / 2)| := by
          rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg ht0]
      _ ≤ M + 2 * (1 / 2) * (M + M) := by
          gcongr
          exact (abs_sub _ _).trans (by linarith)
      _ = 3 * M := by ring

private lemma midpointExtension_lipschitz_on_Icc {x : ℤ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hx : ∀ n : ℤ, |x n| ≤ M) (hf : ∀ t : ℝ, |f t| ≤ M) (n : ℤ)
    {a b : ℝ} (ha : a ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hb : b ∈ Icc (n : ℝ) ((n : ℝ) + 1))
    (hab : a ≤ b) :
    |midpointExtension x f a - midpointExtension x f b| ≤ 4 * M * (b - a) := by
  have hL : ∀ u v : ℝ, u ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2) → v ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2) →
      u ≤ v → |midpointExtension x f u - midpointExtension x f v| ≤ 4 * M * (v - u) := by
    intro u v hu hv huv
    rw [midpointExtension_eq_left x f n hu, midpointExtension_eq_left x f n hv]
    have hdiff : x n + 2 * (u - (n : ℝ)) * (f ((n : ℝ) + 1 / 2) - x n) -
        (x n + 2 * (v - (n : ℝ)) * (f ((n : ℝ) + 1 / 2) - x n)) =
        2 * (u - v) * (f ((n : ℝ) + 1 / 2) - x n) := by ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    have hbd : |f ((n : ℝ) + 1 / 2) - x n| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hf ((n : ℝ) + 1 / 2), hx n])
    calc 2 * (v - u) * |f ((n : ℝ) + 1 / 2) - x n|
        ≤ 2 * (v - u) * (2 * M) := by gcongr
      _ = 4 * M * (v - u) := by ring
  have hR : ∀ u v : ℝ, u ∈ Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 1) →
      v ∈ Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 1) → u ≤ v →
      |midpointExtension x f u - midpointExtension x f v| ≤ 4 * M * (v - u) := by
    intro u v hu hv huv
    rw [midpointExtension_eq_right x f n hu, midpointExtension_eq_right x f n hv]
    have hdiff : f ((n : ℝ) + 1 / 2) +
        2 * (u - (n : ℝ) - 1 / 2) * (x (n + 1) - f ((n : ℝ) + 1 / 2)) -
        (f ((n : ℝ) + 1 / 2) +
          2 * (v - (n : ℝ) - 1 / 2) * (x (n + 1) - f ((n : ℝ) + 1 / 2))) =
        2 * (u - v) * (x (n + 1) - f ((n : ℝ) + 1 / 2)) := by ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    have hbd : |x (n + 1) - f ((n : ℝ) + 1 / 2)| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hx (n + 1), hf ((n : ℝ) + 1 / 2)])
    calc 2 * (v - u) * |x (n + 1) - f ((n : ℝ) + 1 / 2)|
        ≤ 2 * (v - u) * (2 * M) := by gcongr
      _ = 4 * M * (v - u) := by ring
  rcases le_total b ((n : ℝ) + 1 / 2) with hb_le | hb_ge
  · exact hL a b ⟨ha.1, hab.trans hb_le⟩ ⟨hb.1, hb_le⟩ hab
  · rcases le_total ((n : ℝ) + 1 / 2) a with ha_ge | ha_le
    · exact hR a b ⟨ha_ge, ha.2⟩ ⟨hb_ge, hb.2⟩ hab
    · have hm1 : (n : ℝ) + 1 / 2 ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2) := ⟨by linarith, le_rfl⟩
      have hm2 : (n : ℝ) + 1 / 2 ∈ Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 1) := ⟨le_rfl, by linarith⟩
      calc |midpointExtension x f a - midpointExtension x f b|
          ≤ |midpointExtension x f a - midpointExtension x f ((n : ℝ) + 1 / 2)| +
              |midpointExtension x f ((n : ℝ) + 1 / 2) - midpointExtension x f b| :=
            abs_sub_le _ _ _
        _ ≤ 4 * M * ((n : ℝ) + 1 / 2 - a) + 4 * M * (b - ((n : ℝ) + 1 / 2)) :=
            add_le_add (hL a _ ⟨ha.1, ha_le⟩ hm1 ha_le) (hR _ b hm2 ⟨hb_ge, hb.2⟩ hb_ge)
        _ = 4 * M * (b - a) := by ring

/-- If `x : ℤ → ℝ` is discrete almost automorphic and `f : ℝ → ℝ` is almost automorphic, then
`midpointExtension x f` is uniformly continuous on `ℝ` (Example 2 in Section 4.2). -/
theorem uniformContinuous_midpointExtension {x : ℤ → ℝ} {f : ℝ → ℝ}
    (hx : IsDiscreteAlmostAutomorphic x) (hf : IsAlmostAutomorphic f) :
    UniformContinuous (midpointExtension x f) := by
  obtain ⟨Mx, hMx_pos, hMx⟩ := hx.exists_norm_le
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  let M : ℝ := max Mx (max Mf 1)
  have hM_pos : 0 < M := lt_of_lt_of_le hMx_pos (le_max_left _ _)
  have hx' : ∀ n : ℤ, |x n| ≤ M := fun n ↦ by
    have h0 : |x n| ≤ Mx := by simpa [Real.norm_eq_abs] using hMx n
    exact h0.trans (le_max_left _ _)
  have hf' : ∀ t : ℝ, |f t| ≤ M := fun t ↦ by
    have h0 : |f t| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf _ ⟨t, rfl⟩
    exact h0.trans ((le_max_left _ _).trans (le_max_right _ _))
  have h4M : 0 < 4 * M := by positivity
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨min (1 / 2) (ε / (4 * M)), lt_min (by norm_num) (div_pos hε h4M), fun t₁ t₂ hdist ↦ ?_⟩
  have haux : ∀ a b : ℝ, a ≤ b → b - a < min (1 / 2) (ε / (4 * M)) →
      |midpointExtension x f a - midpointExtension x f b| < ε := by
    intro a b hab hba
    have hhalf : b - a < 1 / 2 := hba.trans_le (min_le_left _ _)
    have heps : b - a < ε / (4 * M) := hba.trans_le (min_le_right _ _)
    let n : ℤ := ⌊a⌋
    have ha_ge : (n : ℝ) ≤ a := Int.floor_le a
    have ha_lt : a < (n : ℝ) + 1 := Int.lt_floor_add_one a
    rcases le_total b ((n : ℝ) + 1) with hb_le | hb_ge
    · calc |midpointExtension x f a - midpointExtension x f b|
          ≤ 4 * M * (b - a) :=
            midpointExtension_lipschitz_on_Icc hx' hf' n ⟨ha_ge, ha_lt.le⟩
              ⟨ha_ge.trans hab, hb_le⟩ hab
        _ < 4 * M * (ε / (4 * M)) := mul_lt_mul_of_pos_left heps h4M
        _ = ε := mul_div_cancel₀ ε h4M.ne'
    · let c : ℝ := (n : ℝ) + 1
      have hc1 : c ∈ Icc (n : ℝ) ((n : ℝ) + 1) := ⟨by linarith, le_rfl⟩
      have hc2 : c ∈ Icc (((n + 1 : ℤ) : ℝ)) (((n + 1 : ℤ) : ℝ) + 1) :=
        ⟨by push_cast; rfl, by push_cast; linarith⟩
      have hb2 : b ∈ Icc (((n + 1 : ℤ) : ℝ)) (((n + 1 : ℤ) : ℝ) + 1) :=
        ⟨by push_cast; exact hb_ge, by push_cast; linarith⟩
      calc |midpointExtension x f a - midpointExtension x f b|
          ≤ |midpointExtension x f a - midpointExtension x f c| +
              |midpointExtension x f c - midpointExtension x f b| := abs_sub_le _ _ _
        _ ≤ 4 * M * (c - a) + 4 * M * (b - c) :=
            add_le_add
              (midpointExtension_lipschitz_on_Icc hx' hf' n ⟨ha_ge, ha_lt.le⟩ hc1 ha_lt.le)
              (midpointExtension_lipschitz_on_Icc hx' hf' (n + 1) hc2 hb2 hb_ge)
        _ = 4 * M * (b - a) := by ring
        _ < 4 * M * (ε / (4 * M)) := mul_lt_mul_of_pos_left heps h4M
        _ = ε := mul_div_cancel₀ ε h4M.ne'
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total t₁ t₂ with hle | hge
  · refine haux t₁ t₂ hle ?_
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
  · rw [abs_sub_comm]
    refine haux t₂ t₁ hge ?_
    rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at hdist

/-- **Example 2 (Section 4.2)**: If `x : ℤ → ℝ` is discrete almost automorphic and `f : ℝ → ℝ` is
almost automorphic, then `midpointExtension x f` is compact almost automorphic. -/
theorem isCompactAlmostAutomorphic_midpointExtension {x : ℤ → ℝ} {f : ℝ → ℝ}
    (hx : IsDiscreteAlmostAutomorphic x) (hf : IsAlmostAutomorphic f) :
    IsCompactAlmostAutomorphic (midpointExtension x f) :=
  isCompactAlmostAutomorphic_iff_isZAlmostAutomorphic_and_uniformContinuous.mpr
    ⟨isZAlmostAutomorphic_midpointExtension hx hf, uniformContinuous_midpointExtension hx hf⟩

/-- **Example 2 (Section 4.2, non-almost-periodicity)**: If `x : ℤ → ℝ` is not discrete almost
periodic, then `midpointExtension x f` is not Bochner almost periodic for any `f : ℝ → ℝ`. -/
theorem not_isBochnerAlmostPeriodic_midpointExtension {x : ℤ → ℝ} (f : ℝ → ℝ)
    (hnot : ¬ IsDiscreteAlmostPeriodic x) :
    ¬ IsBochnerAlmostPeriodic (midpointExtension x f) :=
  fun hap ↦ hnot (by simpa only [midpointExtension_int] using hap.restrict_int)

/-! ### Concrete Non-Vacuous Witness of `AA(ℤ, ℝ) \ AP(ℤ, ℝ)` -/

private noncomputable def unitFrac (y : ℝ) : ℝ :=
  y - (⌊y⌋ : ℝ)

private lemma unitFrac_nonneg (y : ℝ) : 0 ≤ unitFrac y :=
  sub_nonneg.mpr (Int.floor_le y)

private lemma unitFrac_lt_one (y : ℝ) : unitFrac y < 1 :=
  sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)

private lemma unitFrac_add_int (y : ℝ) (m : ℤ) : unitFrac (y + (m : ℝ)) = unitFrac y := by
  have heq : y + (m : ℝ) = y + (m : ℤ) := rfl
  rw [unitFrac, unitFrac, Int.floor_add_intCast]
  push_cast
  ring

private lemma unitFrac_sub_int (y : ℝ) (m : ℤ) : unitFrac (y - (m : ℝ)) = unitFrac y := by
  have heq : y - (m : ℝ) = y + ((-m : ℤ) : ℝ) := by push_cast; ring
  rw [heq, unitFrac_add_int]

private lemma unitFrac_add_right (a b : ℝ) : unitFrac (a + b) = unitFrac (a + unitFrac b) := by
  have heq : a + b = (a + unitFrac b) + (⌊b⌋ : ℝ) := by rw [unitFrac]; ring
  rw [heq, unitFrac_add_int]

private lemma unitFrac_sub_right (a b : ℝ) : unitFrac (a - b) = unitFrac (a - unitFrac b) := by
  have heq : a - b = (a - unitFrac b) - (⌊b⌋ : ℝ) := by rw [unitFrac]; ring
  rw [heq, unitFrac_sub_int]

private lemma unitFrac_eq_of_mem_Ico {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : unitFrac y = y := by
  have hfl : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hy0, hy1⟩
  rw [unitFrac, hfl]
  simp

private noncomputable def circleArcIndicator (u : ℝ) : ℝ :=
  if 1 / 4 ≤ unitFrac u ∧ unitFrac u < 3 / 4 then 1 else 0

private lemma circleArcIndicator_add_int (u : ℝ) (m : ℤ) :
    circleArcIndicator (u + (m : ℝ)) = circleArcIndicator u := by
  simp [circleArcIndicator, unitFrac_add_int]

private lemma circleArcIndicator_eq_one_iff (u : ℝ) :
    circleArcIndicator u = 1 ↔ 1 / 4 ≤ unitFrac u ∧ unitFrac u < 3 / 4 := by
  simp [circleArcIndicator]

private lemma circleArcIndicator_eq_zero_iff (u : ℝ) :
    circleArcIndicator u = 0 ↔ ¬ (1 / 4 ≤ unitFrac u ∧ unitFrac u < 3 / 4) := by
  simp [circleArcIndicator]

private lemma circleArcIndicator_eventually_eq {w : ℝ}
    (h14 : unitFrac w ≠ 1 / 4) (h34 : unitFrac w ≠ 3 / 4) :
    ∀ᶠ z in 𝓝 w, circleArcIndicator z = circleArcIndicator w := by
  have hw0 : 0 ≤ unitFrac w := unitFrac_nonneg w
  have hw1 : unitFrac w < 1 := unitFrac_lt_one w
  have hw_eq : w = (⌊w⌋ : ℝ) + unitFrac w := by rw [unitFrac]; ring
  rcases eq_or_lt_of_le hw0 with hw_zero | hw_pos
  · refine Eventually.mono (Ioo_mem_nhds (by linarith : w - 1 / 4 < w)
      (by linarith : w < w + 1 / 4)) fun z hz ↦ ?_
    have hw_val : circleArcIndicator w = 0 :=
      (circleArcIndicator_eq_zero_iff w).mpr (fun ⟨h1, _⟩ ↦ by linarith)
    rw [hw_val]
    rcases lt_or_ge z (⌊w⌋ : ℝ) with hlt | hge
    · have hfl : ⌊z⌋ = ⌊w⌋ - 1 :=
        Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [hw_eq, hw_zero, hz.1],
           by push_cast; linarith [hw_eq, hw_zero, hlt]⟩
      have hfz : 3 / 4 < unitFrac z := by
        rw [unitFrac, hfl]
        push_cast
        linarith [hw_eq, hw_zero, hz.1]
      exact (circleArcIndicator_eq_zero_iff z).mpr (fun ⟨_, h2⟩ ↦ by linarith)
    · have hfl : ⌊z⌋ = ⌊w⌋ := Int.floor_eq_iff.mpr ⟨hge, by linarith [hw_eq, hw_zero, hz.2]⟩
      have hfz : unitFrac z < 1 / 4 := by
        rw [unitFrac, hfl]
        linarith [hw_eq, hw_zero, hz.2]
      exact (circleArcIndicator_eq_zero_iff z).mpr (fun ⟨h1, _⟩ ↦ by linarith)
  · rcases lt_or_gt_of_ne h14 with h_lt14 | h_gt14
    · have hδ : 0 < min (unitFrac w) (1 / 4 - unitFrac w) := lt_min hw_pos (sub_pos.mpr h_lt14)
      have hδ1 : min (unitFrac w) (1 / 4 - unitFrac w) ≤ unitFrac w := min_le_left _ _
      have hδ2 : min (unitFrac w) (1 / 4 - unitFrac w) ≤ 1 / 4 - unitFrac w := min_le_right _ _
      refine Eventually.mono (Ioo_mem_nhds (sub_lt_self w hδ) (lt_add_of_pos_right w hδ))
        fun z hz ↦ ?_
      have hfl : ⌊z⌋ = ⌊w⌋ := Int.floor_eq_iff.mpr
        ⟨by linarith [hw_eq, hz.1], by linarith [hw_eq, hz.2]⟩
      have hfz : unitFrac z < 1 / 4 := by
        rw [unitFrac, hfl]
        linarith [hw_eq, hz.2]
      have hw_val : circleArcIndicator w = 0 :=
        (circleArcIndicator_eq_zero_iff w).mpr (fun ⟨h1, _⟩ ↦ by linarith)
      rw [hw_val, circleArcIndicator_eq_zero_iff]
      exact fun ⟨h1, _⟩ ↦ by linarith
    · rcases lt_or_gt_of_ne h34 with h_lt34 | h_gt34
      · have hδ : 0 < min (unitFrac w - 1 / 4) (3 / 4 - unitFrac w) :=
          lt_min (sub_pos.mpr h_gt14) (sub_pos.mpr h_lt34)
        have hδ1 : min (unitFrac w - 1 / 4) (3 / 4 - unitFrac w) ≤ unitFrac w - 1 / 4 :=
          min_le_left _ _
        have hδ2 : min (unitFrac w - 1 / 4) (3 / 4 - unitFrac w) ≤ 3 / 4 - unitFrac w :=
          min_le_right _ _
        refine Eventually.mono (Ioo_mem_nhds (sub_lt_self w hδ) (lt_add_of_pos_right w hδ))
          fun z hz ↦ ?_
        have hfl : ⌊z⌋ = ⌊w⌋ := Int.floor_eq_iff.mpr
          ⟨by linarith [hw_eq, hz.1], by linarith [hw_eq, hz.2]⟩
        have hfz1 : 1 / 4 ≤ unitFrac z := by
          rw [unitFrac, hfl]
          linarith [hw_eq, hz.1]
        have hfz2 : unitFrac z < 3 / 4 := by
          rw [unitFrac, hfl]
          linarith [hw_eq, hz.2]
        have hw_val : circleArcIndicator w = 1 :=
          (circleArcIndicator_eq_one_iff w).mpr ⟨h_gt14.le, h_lt34⟩
        rw [hw_val, circleArcIndicator_eq_one_iff]
        exact ⟨hfz1, hfz2⟩
      · have hδ : 0 < min (unitFrac w - 3 / 4) (1 - unitFrac w) :=
          lt_min (sub_pos.mpr h_gt34) (sub_pos.mpr hw1)
        have hδ1 : min (unitFrac w - 3 / 4) (1 - unitFrac w) ≤ unitFrac w - 3 / 4 :=
          min_le_left _ _
        have hδ2 : min (unitFrac w - 3 / 4) (1 - unitFrac w) ≤ 1 - unitFrac w :=
          min_le_right _ _
        refine Eventually.mono (Ioo_mem_nhds (sub_lt_self w hδ) (lt_add_of_pos_right w hδ))
          fun z hz ↦ ?_
        have hfl : ⌊z⌋ = ⌊w⌋ := Int.floor_eq_iff.mpr
          ⟨by linarith [hw_eq, hz.1], by linarith [hw_eq, hz.2]⟩
        have hfz : 3 / 4 ≤ unitFrac z := by
          rw [unitFrac, hfl]
          linarith [hw_eq, hz.1]
        have hw_val : circleArcIndicator w = 0 :=
          (circleArcIndicator_eq_zero_iff w).mpr (fun ⟨_, h2⟩ ↦ by linarith)
        rw [hw_val, circleArcIndicator_eq_zero_iff]
        exact fun ⟨_, h2⟩ ↦ by linarith

private noncomputable def irrationalArcSeq (n : ℤ) : ℝ :=
  circleArcIndicator ((n : ℝ) * Real.sqrt 2)

private lemma irrationalArcSeq_not_quarter (k : ℤ) :
    unitFrac ((k : ℝ) * Real.sqrt 2) ≠ 1 / 4 ∧ unitFrac ((k : ℝ) * Real.sqrt 2) ≠ 3 / 4 := by
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  constructor <;> intro h
  · have hq : (4 * k : ℤ) * Real.sqrt 2 = ((4 * ⌊(k : ℝ) * Real.sqrt 2⌋ + 1 : ℤ) : ℝ) := by
      rw [unitFrac] at h
      push_cast
      linarith
    have hk0 : (4 * k : ℤ) ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_mul] at hq
      norm_cast at hq
      omega
    exact hirr.ne_rat (((4 * ⌊(k : ℝ) * Real.sqrt 2⌋ + 1 : ℤ) : ℚ) / ((4 * k : ℤ) : ℚ)) (by
      push_cast
      rw [eq_div_iff]
      · push_cast at hq
        linarith
      · exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (by omega)))
  · have hq : (4 * k : ℤ) * Real.sqrt 2 = ((4 * ⌊(k : ℝ) * Real.sqrt 2⌋ + 3 : ℤ) : ℝ) := by
      rw [unitFrac] at h
      push_cast
      linarith
    have hk0 : (4 * k : ℤ) ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_mul] at hq
      norm_cast at hq
      omega
    exact hirr.ne_rat (((4 * ⌊(k : ℝ) * Real.sqrt 2⌋ + 3 : ℤ) : ℚ) / ((4 * k : ℤ) : ℚ)) (by
      push_cast
      rw [eq_div_iff]
      · push_cast at hq
        linarith
      · exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (by omega)))

private lemma exists_strictMono_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, φ n ∈ S := by
  have hgt : ∀ M : ℕ, ∃ n, n ∈ S ∧ M < n := Set.infinite_iff_exists_gt.mp hS
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hgt 0)) (fun _ p ↦ Classical.choose (hgt p))
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hgt (φ n))).2, fun n ↦ ?_⟩
  cases n with
  | zero => exact (Classical.choose_spec (hgt 0)).1
  | succ k => exact (Classical.choose_spec (hgt (φ k))).1

private lemma exists_injective_subseq_of_finite_fibers {s : ℕ → ℤ}
    (hfin : ∀ c : ℤ, ({n : ℕ | s n = c} : Set ℕ).Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (s ∘ φ) := by
  have hstep : ∀ M : ℕ, ∃ m, M < m ∧ ∀ j ≤ M, s j ≠ s m := fun M ↦ by
    have hunion : (⋃ j ∈ Finset.range (M + 1), ({n : ℕ | s n = s j} : Set ℕ)).Finite :=
      (Finset.finite_toSet _).biUnion fun j _ ↦ hfin (s j)
    obtain ⟨N, hN⟩ := hunion.bddAbove
    refine ⟨max M N + 1, by omega, fun j hj heq ↦ ?_⟩
    have hmem : max M N + 1 ∈ ⋃ i ∈ Finset.range (M + 1), ({n : ℕ | s n = s i} : Set ℕ) :=
      mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), heq.symm⟩
    have hle := hN hmem
    omega
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ p ↦ Classical.choose (hstep p))
  have hφ : StrictMono φ :=
    strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hstep (φ n))).1
  refine ⟨φ, hφ, fun i j hij ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hk : φ i ≤ φ (i + k) := hφ.monotone (by omega)
    exact (Classical.choose_spec (hstep (φ (i + k)))).2 (φ i) hk hij
  · rfl
  · exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hk : φ j ≤ φ (j + k) := hφ.monotone (by omega)
    exact (Classical.choose_spec (hstep (φ (j + k)))).2 (φ j) hk hij.symm

private lemma isDiscreteAlmostAutomorphic_irrationalArcSeq :
    IsDiscreteAlmostAutomorphic irrationalArcSeq := by
  rw [isDiscreteAlmostAutomorphic_iff]
  intro s'
  by_cases hconst : ∃ c : ℤ, ({n : ℕ | s' n = c} : Set ℕ).Infinite
  · obtain ⟨c, hc⟩ := hconst
    obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_of_infinite hc
    refine ⟨φ, hφ, fun k : ℤ ↦ irrationalArcSeq (k + c), fun k ↦ ?_⟩
    have h1 : ∀ n : ℕ, irrationalArcSeq (k + s' (φ n)) = irrationalArcSeq (k + c) := fun n ↦ by
      have hn : s' (φ n) = c := hmem n
      rw [hn]
    have h2 : ∀ n : ℕ, irrationalArcSeq (k - s' (φ n) + c) = irrationalArcSeq k := fun n ↦ by
      have hn : s' (φ n) = c := hmem n
      rw [hn, sub_add_cancel]
    exact ⟨tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (h1 n).symm),
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (h2 n).symm)⟩
  · push Not at hconst
    obtain ⟨φ₁, hφ₁, hinj₁⟩ := exists_injective_subseq_of_finite_fibers hconst
    have hmem_Icc : ∀ n : ℕ, unitFrac ((s' (φ₁ n) : ℝ) * Real.sqrt 2) ∈ Icc (0 : ℝ) 1 := fun n ↦
      ⟨unitFrac_nonneg _, (unitFrac_lt_one _).le⟩
    obtain ⟨u₀, _, φ₂, hφ₂, hu₀⟩ := isCompact_Icc.isSeqCompact hmem_Icc
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂
    have hψ : StrictMono ψ := hφ₁.comp hφ₂
    have hinjψ : Function.Injective (s' ∘ ψ) := hinj₁.comp hφ₂.injective
    let B : Set ℤ := {k : ℤ | unitFrac ((k : ℝ) * Real.sqrt 2 + u₀) = 1 / 4 ∨
      unitFrac ((k : ℝ) * Real.sqrt 2 + u₀) = 3 / 4}
    have hB_subsingleton : B.Subsingleton := by
      intro k₁ hk₁ k₂ hk₂
      have h4 : ∀ k ∈ B, ∃ m : ℤ, 4 * ((k : ℝ) * Real.sqrt 2 + u₀) = (m : ℝ) := fun k hk ↦ by
        rcases hk with h14 | h34
        · refine ⟨4 * ⌊(k : ℝ) * Real.sqrt 2 + u₀⌋ + 1, ?_⟩
          rw [unitFrac] at h14
          push_cast
          linarith
        · refine ⟨4 * ⌊(k : ℝ) * Real.sqrt 2 + u₀⌋ + 3, ?_⟩
          rw [unitFrac] at h34
          push_cast
          linarith
      obtain ⟨m₁, hm₁⟩ := h4 k₁ hk₁
      obtain ⟨m₂, hm₂⟩ := h4 k₂ hk₂
      by_contra hne
      have hd : (4 * (k₁ - k₂) : ℤ) * Real.sqrt 2 = ((m₁ - m₂ : ℤ) : ℝ) := by
        push_cast
        linarith
      exact irrational_sqrt_two.ne_rat (((m₁ - m₂ : ℤ) : ℚ) / ((4 * (k₁ - k₂) : ℤ) : ℚ)) (by
        push_cast
        rw [eq_div_iff]
        · push_cast at hd
          linarith
        · exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Int.cast_injective.ne hne)))
    have hex_sub : ∃ φ₃ : ℕ → ℕ, StrictMono φ₃ ∧ ∃ v₀ : ℝ, ∀ k ∈ B,
        ∀ n : ℕ, irrationalArcSeq (k + s' (ψ (φ₃ n))) = v₀ := by
      rcases B.eq_empty_or_nonempty with hB_empty | ⟨k₀, hk₀⟩
      · refine ⟨id, strictMono_id, 0, fun k hk ↦ by simp [hB_empty] at hk⟩
      · by_cases hinf1 : ({n : ℕ | irrationalArcSeq (k₀ + s' (ψ n)) = 1} : Set ℕ).Infinite
        · obtain ⟨φ₃, hφ₃, hmem⟩ := exists_strictMono_of_infinite hinf1
          refine ⟨φ₃, hφ₃, 1, fun k hk n ↦ ?_⟩
          have heq : k = k₀ := hB_subsingleton hk hk₀
          rw [heq]
          exact hmem n
        · have hinf0 : ({n : ℕ | irrationalArcSeq (k₀ + s' (ψ n)) = 0} : Set ℕ).Infinite := by
            obtain ⟨N, hN⟩ := (Set.not_infinite.mp hinf1).bddAbove
            refine Set.infinite_iff_exists_gt.mpr fun M ↦ ⟨max M N + 1, ?_, by omega⟩
            change irrationalArcSeq (k₀ + s' (ψ (max M N + 1))) = 0
            simp only [irrationalArcSeq, circleArcIndicator]
            split_ifs with hc
            · exfalso
              have hmem :
                  max M N + 1 ∈ ({n : ℕ | irrationalArcSeq (k₀ + s' (ψ n)) = 1} : Set ℕ) := by
                change irrationalArcSeq (k₀ + s' (ψ (max M N + 1))) = 1
                simp only [irrationalArcSeq, circleArcIndicator]
                exact ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)
              have := hN hmem
              omega
            · rfl
          obtain ⟨φ₃, hφ₃, hmem⟩ := exists_strictMono_of_infinite hinf0
          refine ⟨φ₃, hφ₃, 0, fun k hk n ↦ ?_⟩
          have heq : k = k₀ := hB_subsingleton hk hk₀
          rw [heq]
          exact hmem n
    obtain ⟨φ₃, hφ₃, v₀, hv₀⟩ := hex_sub
    let φ : ℕ → ℕ := ψ ∘ φ₃
    have hφ : StrictMono φ := hψ.comp hφ₃
    have hinjφ : Function.Injective (s' ∘ φ) := hinjψ.comp hφ₃.injective
    have hu_lim : Tendsto (fun n ↦ unitFrac ((s' (φ n) : ℝ) * Real.sqrt 2)) atTop (𝓝 u₀) :=
      hu₀.comp hφ₃.tendsto_atTop
    classical
    let xtilde : ℤ → ℝ := fun k ↦
      if k ∈ B then v₀ else circleArcIndicator ((k : ℝ) * Real.sqrt 2 + u₀)
    refine ⟨φ, hφ, xtilde, fun k ↦ ⟨?_, ?_⟩⟩
    · by_cases hkB : k ∈ B
      · have hxt : xtilde k = v₀ := by simp [xtilde, hkB]
        rw [hxt]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hv₀ k hkB n).symm)
      · have hxt : xtilde k = circleArcIndicator ((k : ℝ) * Real.sqrt 2 + u₀) := by
          simp [xtilde, hkB]
        rw [hxt]
        have hnot14 : unitFrac ((k : ℝ) * Real.sqrt 2 + u₀) ≠ 1 / 4 := fun h ↦ hkB (Or.inl h)
        have hnot34 : unitFrac ((k : ℝ) * Real.sqrt 2 + u₀) ≠ 3 / 4 := fun h ↦ hkB (Or.inr h)
        have hloc := circleArcIndicator_eventually_eq hnot14 hnot34
        have htend : Tendsto (fun n ↦ (k : ℝ) * Real.sqrt 2 +
            unitFrac ((s' (φ n) : ℝ) * Real.sqrt 2)) atTop (𝓝 ((k : ℝ) * Real.sqrt 2 + u₀)) :=
          tendsto_const_nhds.add hu_lim
        refine tendsto_const_nhds.congr' ((htend.eventually hloc).mono fun n hn ↦ ?_)
        dsimp only
        rw [← hn, irrationalArcSeq]
        push_cast
        rw [add_mul]
        have h1 : unitFrac ((k : ℝ) * Real.sqrt 2 + (s' (φ n) : ℝ) * Real.sqrt 2) =
            unitFrac ((k : ℝ) * Real.sqrt 2 + unitFrac ((s' (φ n) : ℝ) * Real.sqrt 2)) :=
          unitFrac_add_right _ _
        simp only [circleArcIndicator, h1]
    · have hev_not_B : ∀ᶠ n in atTop, k - s' (φ n) ∉ B := by
        rcases B.eq_empty_or_nonempty with hB_empty | ⟨k₀, hk₀⟩
        · exact Eventually.of_forall fun _ ↦ by simp [hB_empty]
        · by_cases hex : ∃ n₀ : ℕ, s' (φ n₀) = k - k₀
          · obtain ⟨n₀, hn₀⟩ := hex
            refine eventually_atTop.mpr ⟨n₀ + 1, fun n hn hkB ↦ ?_⟩
            have heq : k - s' (φ n) = k₀ := hB_subsingleton hkB hk₀
            have hs_eq : s' (φ n) = s' (φ n₀) := by omega
            have := hinjφ hs_eq
            omega
          · push Not at hex
            refine Eventually.of_forall fun n hkB ↦ ?_
            have heq : k - s' (φ n) = k₀ := hB_subsingleton hkB hk₀
            exact hex n (by omega)
      have hq := irrationalArcSeq_not_quarter k
      have hloc := circleArcIndicator_eventually_eq hq.1 hq.2
      have htend : Tendsto (fun n ↦ (k : ℝ) * Real.sqrt 2 +
          (u₀ - unitFrac ((s' (φ n) : ℝ) * Real.sqrt 2))) atTop (𝓝 ((k : ℝ) * Real.sqrt 2)) := by
        simpa using (tendsto_const_nhds (x := (k : ℝ) * Real.sqrt 2)).add
          ((tendsto_const_nhds (x := u₀)).sub hu_lim)
      refine tendsto_const_nhds.congr'
        ((hev_not_B.and (htend.eventually hloc)).mono fun n ⟨hnotB, hn⟩ ↦ ?_)
      dsimp only
      have hxt : xtilde (k - s' (φ n)) =
          circleArcIndicator (((k - s' (φ n) : ℤ) : ℝ) * Real.sqrt 2 + u₀) := by
        simp [xtilde, hnotB]
      rw [hxt, irrationalArcSeq, ← hn]
      push_cast
      have harg : ((k : ℝ) - (s' (φ n) : ℝ)) * Real.sqrt 2 + u₀ =
          ((k : ℝ) * Real.sqrt 2 + (u₀ - unitFrac ((s' (φ n) : ℝ) * Real.sqrt 2))) -
            (⌊(s' (φ n) : ℝ) * Real.sqrt 2⌋ : ℝ) := by
        rw [unitFrac]
        ring
      rw [harg]
      simp only [circleArcIndicator, unitFrac_sub_int]

private lemma exists_unitFrac_sqrt_two_mem_Ioo {t₀ r : ℝ} (hr : 0 < r)
    (ht0 : 0 ≤ t₀ - r) (ht1 : t₀ + r ≤ 1) :
    ∃ k : ℤ, unitFrac ((k : ℝ) * Real.sqrt 2) ∈ Ioo (t₀ - r) (t₀ + r) := by
  have hdense : DenseRange (fun k : ℤ ↦ k • ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
  let U : Set (AddCircle (1 : ℝ)) :=
    ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (t₀ - r) (t₀ + r)
  have hU_open : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hU_ne : U.Nonempty :=
    ⟨((t₀ : ℝ) : AddCircle (1 : ℝ)), ⟨t₀, ⟨by linarith, by linarith⟩, rfl⟩⟩
  obtain ⟨k, y, hy, hky⟩ := hdense.exists_mem_open hU_open hU_ne
  have hcoe : (((k : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
    simpa [zsmul_eq_mul] using hky.symm
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hcoe)
  rw [zsmul_eq_mul, mul_one] at hm
  have heq : (k : ℝ) * Real.sqrt 2 = y + (m : ℝ) := by linarith
  refine ⟨k, ?_⟩
  rw [heq, unitFrac_add_int, unitFrac_eq_of_mem_Ico (ht0.trans hy.1.le) (hy.2.trans_le ht1)]
  exact hy

private lemma not_isDiscreteAlmostPeriodic_irrationalArcSeq :
    ¬ IsDiscreteAlmostPeriodic irrationalArcSeq := by
  intro hap
  rw [isDiscreteAlmostPeriodic_iff] at hap
  obtain ⟨φ, hφ, xtilde, hunif⟩ := hap (fun n : ℕ ↦ (n : ℤ))
  obtain ⟨N, hN⟩ :=
    (Metric.tendstoUniformly_iff.mp hunif (1 / 2) (by norm_num)).exists_forall_of_atTop
  let m₁ : ℤ := (φ N : ℤ)
  let m₂ : ℤ := (φ (N + 1) : ℤ)
  have hm_ne : m₁ ≠ m₂ := by
    have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
    omega
  have heq_all : ∀ k : ℤ, irrationalArcSeq (k + m₁) = irrationalArcSeq (k + m₂) := fun k ↦ by
    have h1 := hN N le_rfl k
    have h2 := hN (N + 1) (Nat.le_succ N) k
    rw [Real.dist_eq] at h1 h2
    have hdiff : |irrationalArcSeq (k + m₁) - irrationalArcSeq (k + m₂)| < 1 := by
      calc |irrationalArcSeq (k + m₁) - irrationalArcSeq (k + m₂)|
          ≤ |xtilde k - irrationalArcSeq (k + m₁)| + |xtilde k - irrationalArcSeq (k + m₂)| := by
            rw [abs_sub_comm (xtilde k) (irrationalArcSeq (k + m₁))]
            exact abs_sub_le _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := add_halves 1
    simp only [irrationalArcSeq, circleArcIndicator] at hdiff ⊢
    split_ifs at hdiff ⊢ <;> norm_num at hdiff <;> rfl
  let δ : ℝ := unitFrac (((m₂ - m₁ : ℤ) : ℝ) * Real.sqrt 2)
  have hδ_pos : 0 < δ := by
    refine lt_of_le_of_ne (unitFrac_nonneg _) fun h0 ↦ ?_
    have hfl : ((m₂ - m₁ : ℤ) : ℝ) * Real.sqrt 2 = (⌊((m₂ - m₁ : ℤ) : ℝ) * Real.sqrt 2⌋ : ℝ) := by
      simp only [δ, unitFrac] at h0
      linarith
    have hne0 : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hm_ne.symm
    exact irrational_sqrt_two.ne_rat
      (((⌊((m₂ - m₁ : ℤ) : ℝ) * Real.sqrt 2⌋ : ℤ) : ℚ) / ((m₂ - m₁ : ℤ) : ℚ)) (by
        push_cast
        rw [eq_div_iff]
        · push_cast at hfl
          linarith
        · exact_mod_cast hne0)
  have hδ_lt1 : δ < 1 := unitFrac_lt_one _
  have hshift : ∀ j : ℤ, irrationalArcSeq ((j - m₁) + m₂) =
      circleArcIndicator (unitFrac ((j : ℝ) * Real.sqrt 2) + δ) := fun j ↦ by
    have heq : (((j - m₁ + m₂ : ℤ) : ℝ) * Real.sqrt 2) =
        (j : ℝ) * Real.sqrt 2 + ((m₂ - m₁ : ℤ) : ℝ) * Real.sqrt 2 := by
      push_cast
      ring
    have h1 := unitFrac_add_right ((j : ℝ) * Real.sqrt 2) (((m₂ - m₁ : ℤ) : ℝ) * Real.sqrt 2)
    have h2 : unitFrac (((j : ℝ) * Real.sqrt 2) + δ) =
        unitFrac (unitFrac ((j : ℝ) * Real.sqrt 2) + δ) := by
      rw [add_comm, unitFrac_add_right, add_comm]
    simp only [irrationalArcSeq, circleArcIndicator, δ, heq, h1, h2]
  rcases le_or_gt δ (1 / 2) with hle | hgt
  · obtain ⟨j, hj⟩ := exists_unitFrac_sqrt_two_mem_Ioo (t₀ := 1 / 4 - δ / 4) (r := δ / 8)
      (by positivity) (by linarith) (by linarith)
    set u : ℝ := unitFrac ((j : ℝ) * Real.sqrt 2)
    have h1 : irrationalArcSeq ((j - m₁) + m₁) = 0 := by
      have hsub : j - m₁ + m₁ = j := sub_add_cancel j m₁
      rw [hsub]
      exact (circleArcIndicator_eq_zero_iff _).mpr (fun ⟨h1, _⟩ ↦ by linarith [hj.2])
    have h2 : irrationalArcSeq ((j - m₁) + m₂) = 1 := by
      rw [hshift j]
      have hfu : unitFrac (u + δ) = u + δ :=
        unitFrac_eq_of_mem_Ico (by linarith [hj.1]) (by linarith [hj.2])
      exact (circleArcIndicator_eq_one_iff _).mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have heq := heq_all (j - m₁)
    linarith
  · obtain ⟨j, hj⟩ := exists_unitFrac_sqrt_two_mem_Ioo
      (t₀ := 1 / 2 - δ / 4) (r := (1 - δ) / 8)
      (by linarith) (by linarith) (by linarith)
    set u : ℝ := unitFrac ((j : ℝ) * Real.sqrt 2)
    have h1 : irrationalArcSeq ((j - m₁) + m₁) = 1 := by
      have hsub : j - m₁ + m₁ = j := sub_add_cancel j m₁
      rw [hsub]
      exact (circleArcIndicator_eq_one_iff _).mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have h2 : irrationalArcSeq ((j - m₁) + m₂) = 0 := by
      rw [hshift j]
      refine (circleArcIndicator_eq_zero_iff _).mpr ?_
      rcases lt_or_ge (u + δ) 1 with hlt1 | hge1
      · have hfu : unitFrac (u + δ) = u + δ :=
          unitFrac_eq_of_mem_Ico (by linarith [hj.1]) hlt1
        exact fun ⟨_, h2⟩ ↦ by linarith [hj.1]
      · have hu_ge : 0 ≤ u + δ - 1 := sub_nonneg.mpr hge1
        have hu_lt : u + δ - 1 < 1 := by linarith [hj.2]
        have hfu : unitFrac (u + δ) = u + δ - 1 := by
          have heq1 : u + δ = (u + δ - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
          rw [heq1, unitFrac_add_int, unitFrac_eq_of_mem_Ico hu_ge hu_lt]
          ring
        exact fun ⟨h1, _⟩ ↦ by linarith [hj.2]
    have heq := heq_all (j - m₁)
    linarith

/-- **Concrete non-vacuous witness**: There exists a discrete almost automorphic sequence
`x : ℤ → ℝ` that is not discrete almost periodic, instantiating both examples in Section 4.2. -/
theorem exists_isDiscreteAlmostAutomorphic_not_isDiscreteAlmostPeriodic :
    ∃ x : ℤ → ℝ, IsDiscreteAlmostAutomorphic x ∧ ¬ IsDiscreteAlmostPeriodic x :=
  ⟨irrationalArcSeq, isDiscreteAlmostAutomorphic_irrationalArcSeq,
    not_isDiscreteAlmostPeriodic_irrationalArcSeq⟩

end NonAlmostPeriodicExamples

end Papers.arxiv_2406_08088
