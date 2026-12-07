module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.DiagramQuotients
public import Papers.arxiv_2404_07881.Prelims

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Asymptotic Fourier Properties of Vector and Scalar Diagrams

Formalizes the non-asymptotic Fourier-analytic properties of vector and scalar diagrams under the
Wigner matrix ensemble (`app-fourier.tex`, `app-scalars.tex`) of Jones and Pesenti, *"Fourier
Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`).

## Main results

- `wigner_integral_prod_sym2Entry`, `wigner_integral_multiset_eq_prod`: entrywise independence
  and factorization of multiset edge products over unordered pairs `Sym2 (Fin n)`.
- `wigner_integral_multiset_eq_zero_of_lone_edge`, `wigner_integral_proper_multiset_mul`:
  vanishing and exact evaluation of multiset expectations under `IsWignerMatrix`.
- `vectorDiagram_orthogonal_same_index`, `fourierDiagram_orthogonal`: repaired
  `lem:orthogonality` for matching indices $i = j$.
- `exists_proper_vectorDiagrams_ne_integral_mul_ne_zero`: compiling counterexample showing that
  `lem:orthogonality` as stated for arbitrary $i \neq j$ fails at $n = 3$ (giving $2/9 \neq 0$).
- `vectorDiagram_integral_eq_zero`, `vectorDiagram_second_moment`,
  `descFactorial_div_pow_tendsto_one`: `lem:variance` (exact and $1 + o(1)$ asymptotic).
- `diagramLinearComb_integral_mul_tree`, `diagramLinearComb_integral_eq_singleton_coeff`:
  `lem:constant`.
- `scalarDiagram_orthogonal`, `scalarDiagram_integral_eq_zero`, `scalarDiagram_second_moment`:
  scalar analogs (`app-scalars.tex:8-20`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped BigOperators Topology

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Wigner Entry Independence, Moments, and Factorization -/

/-- Canonical bijection between unordered pairs `Sym2 (Fin n)` and upper-triangular pairs
`{ p : Fin n × Fin n // p.1 ≤ p.2 }`. -/
@[expose] def sym2EquivUpper (n : ℕ) :
    Sym2 (Fin n) ≃ { p : Fin n × Fin n // p.1 ≤ p.2 } where
  toFun := Sym2.lift ⟨fun i j ↦
    if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩,
    fun i j ↦ by
      by_cases h1 : i ≤ j
      · by_cases h2 : j ≤ i
        · have hij : i = j := le_antisymm h1 h2
          subst hij; simp
        · simp [dite_eq_left h1, dite_eq_right h2]
      · have h2 : j ≤ i := le_of_not_ge h1
        simp [dite_eq_right h1, dite_eq_left h2]⟩
  invFun p := s(p.1.1, p.1.2)
  left_inv e := by
    induction e using Sym2.ind with
    | _ i j =>
      dsimp only [Sym2.lift_mk]
      by_cases h : i ≤ j
      · simp [dite_eq_left h]
      · simp [dite_eq_right h, Sym2.eq_swap]
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, h⟩
    dsimp only [Sym2.lift_mk]
    simp [dite_eq_left h]

@[simp]
theorem sym2EquivUpper_mk (n : ℕ) (i j : Fin n) :
    sym2EquivUpper n s(i, j) =
      if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩ := rfl

theorem sym2Entry_eq_upper {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i) (e : Sym2 (Fin n)) :
    sym2Entry A e = A (sym2EquivUpper n e).1.1 (sym2EquivUpper n e).1.2 := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [sym2Entry_eq_of_symm hA, sym2EquivUpper_mk]
    by_cases h : i ≤ j
    · simp [dite_eq_left h]
    · simp [dite_eq_right h, hA i j]

theorem sym2EquivUpper_isDiag_iff {n : ℕ} (e : Sym2 (Fin n)) :
    e.IsDiag ↔ (sym2EquivUpper n e).1.1 = (sym2EquivUpper n e).1.2 := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [Sym2.mk_isDiag_iff, sym2EquivUpper_mk]
    by_cases h : i ≤ j
    · simp [dite_eq_left h]
    · simp [dite_eq_right h, eq_comm]

theorem wigner_sym2Entry_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (e : Sym2 (Fin n)) :
    Measurable (fun ω ↦ sym2Entry (A ω) e) := by
  have heq : (fun ω ↦ sym2Entry (A ω) e) =
      fun ω ↦ A ω (sym2EquivUpper n e).1.1 (sym2EquivUpper n e).1.2 :=
    funext fun ω ↦ sym2Entry_eq_upper (hA.2.2.2.2.2.1 ω) e
  rw [heq]
  exact hA.2.2.2.2.2.2.1 _ _

theorem wigner_iIndepFun_sym2Entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) :
    iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ sym2Entry (A ω) e) P := by
  have hind := hA.2.2.2.2.2.2.2.1.precomp (sym2EquivUpper n).injective
  have heq : (fun (e : Sym2 (Fin n)) ω ↦ sym2Entry (A ω) e) =
      (fun (e : Sym2 (Fin n)) ω ↦ A ω (sym2EquivUpper n e).1.1 (sym2EquivUpper n e).1.2) := by
    funext e ω
    exact sym2Entry_eq_upper (hA.2.2.2.2.2.1 ω) e
  rwa [heq]

theorem wigner_sym2Entry_map_scaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (e : Sym2 (Fin n)) :
    Measure.map (fun ω ↦ Real.sqrt (n : ℝ) * sym2Entry (A ω) e) P =
      if e.IsDiag then μ₀ else μ := by
  have heq : (fun ω ↦ Real.sqrt (n : ℝ) * sym2Entry (A ω) e) =
      fun ω ↦ Real.sqrt (n : ℝ) * A ω (sym2EquivUpper n e).1.1 (sym2EquivUpper n e).1.2 := by
    funext ω; rw [sym2Entry_eq_upper (hA.2.2.2.2.2.1 ω) e]
  rw [heq]
  by_cases hd : e.IsDiag
  · rw [ite_eq_left hd]
    have hdiag : (sym2EquivUpper n e).1.1 = (sym2EquivUpper n e).1.2 :=
      (sym2EquivUpper_isDiag_iff e).mp hd
    rw [← hdiag]
    exact hA.2.2.2.2.2.2.2.2.1 _
  · rw [ite_eq_right hd]
    have hne : (sym2EquivUpper n e).1.1 ≠ (sym2EquivUpper n e).1.2 :=
      mt (sym2EquivUpper_isDiag_iff e).mpr hd
    have hlt : (sym2EquivUpper n e).1.1 < (sym2EquivUpper n e).1.2 :=
      lt_of_le_of_ne (sym2EquivUpper n e).2 hne
    exact hA.2.2.2.2.2.2.2.2.2 _ _ hlt

theorem wigner_sym2Entry_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (e : Sym2 (Fin n)) :
    Measure.map (fun ω ↦ sym2Entry (A ω) e) P =
      (if e.IsDiag then μ₀ else μ).map (fun x : ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * x) := by
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [← wigner_sym2Entry_map_scaled hA e, Measure.map_map (by fun_prop)
    ((wigner_sym2Entry_measurable hA e).const_mul _)]
  congr 1
  funext ω
  simp [inv_mul_cancel_left₀ hsq]

theorem wigner_sym2Entry_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (e : Sym2 (Fin n)) (k : ℕ) :
    Integrable (fun ω ↦ |sym2Entry (A ω) e| ^ k) P := by
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hsub : IsSubgaussianDist (if e.IsDiag then μ₀ else μ) := by
    split_ifs <;> [exact hA.2.2.1; exact hA.2.1]
  obtain ⟨_, _, _, hq⟩ := hsub
  have hint_x : Integrable (fun x : ℝ ↦ |x| ^ k) (if e.IsDiag then μ₀ else μ) := (hq k).1
  rw [← wigner_sym2Entry_map_scaled hA e] at hint_x
  have hint_scaled : Integrable (fun ω ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k) P :=
    (integrable_map_measure hint_x.aestronglyMeasurable
      ((wigner_sym2Entry_measurable hA e).const_mul _).aemeasurable).mp hint_x
  have hconst : Integrable (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹ ^ k) *
      |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k) P := hint_scaled.const_mul _
  refine hconst.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)), mul_pow, ← mul_assoc,
    ← mul_pow, inv_mul_cancel₀ hsq, one_pow, one_mul]

theorem wigner_sym2Entry_integrable_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (e : Sym2 (Fin n)) (k : ℕ) :
    Integrable (fun ω ↦ sym2Entry (A ω) e ^ k) P := by
  refine (wigner_sym2Entry_integrable_abs_pow hn hA e k).mono'
    ((wigner_sym2Entry_measurable hA e).pow_const k).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]

theorem wigner_sym2Entry_integrable_poly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (e : Sym2 (Fin n)) (k₁ k₂ : ℕ) :
    Integrable (fun ω ↦ sym2Entry (A ω) e ^ k₁ * (sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹) ^ k₂) P := by
  have : IsProbabilityMeasure P := hA.1
  have hdom : Integrable (fun ω ↦ (1 + (n : ℝ)⁻¹) ^ k₂ *
      (|sym2Entry (A ω) e| ^ k₁ + |sym2Entry (A ω) e| ^ (k₁ + 2 * k₂))) P :=
    ((wigner_sym2Entry_integrable_abs_pow hn hA e k₁).add
      (wigner_sym2Entry_integrable_abs_pow hn hA e (k₁ + 2 * k₂))).const_mul _
  refine hdom.mono'
    (((wigner_sym2Entry_measurable hA e).pow_const k₁).mul
      ((((wigner_sym2Entry_measurable hA e).pow_const 2).sub_const _).pow_const k₂)
    ).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  set x := sym2Entry (A ω) e
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have h1 : |x ^ 2 - (n : ℝ)⁻¹| ≤ |x| ^ 2 + (n : ℝ)⁻¹ := by
    calc |x ^ 2 - (n : ℝ)⁻¹| ≤ |x ^ 2| + |(n : ℝ)⁻¹| := abs_sub _ _
      _ = |x| ^ 2 + (n : ℝ)⁻¹ := by
        have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
        rw [abs_pow, abs_of_nonneg hinv]
  have h2 : |x| ^ 2 + (n : ℝ)⁻¹ ≤ (1 + (n : ℝ)⁻¹) * max 1 (|x| ^ 2) := by
    rcases le_total 1 (|x| ^ 2) with h | h
    · rw [max_eq_right h]; nlinarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity]
    · rw [max_eq_left h]; nlinarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity]
  have h3 : |x ^ 2 - (n : ℝ)⁻¹| ^ k₂ ≤ (1 + (n : ℝ)⁻¹) ^ k₂ * max 1 (|x| ^ 2) ^ k₂ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) k₂
  have h4 : max 1 (|x| ^ 2) ^ k₂ ≤ 1 + |x| ^ (2 * k₂) := by
    rcases le_total 1 (|x| ^ 2) with h | h
    · rw [max_eq_right h, ← pow_mul]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg x) (2 * k₂)]
  calc |x| ^ k₁ * |x ^ 2 - (n : ℝ)⁻¹| ^ k₂
      ≤ |x| ^ k₁ * ((1 + (n : ℝ)⁻¹) ^ k₂ * (1 + |x| ^ (2 * k₂))) := by
        gcongr; exact h3.trans (by gcongr)
    _ = (1 + (n : ℝ)⁻¹) ^ k₂ * (|x| ^ k₁ + |x| ^ (k₁ + 2 * k₂)) := by
        rw [pow_add]; ring

theorem wigner_sym2Entry_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    ∫ ω, sym2Entry (A ω) e ∂P = 0 := by
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hmap := wigner_sym2Entry_map_scaled hA e
  rw [ite_eq_right he] at hmap
  have h1 : ∫ ω, Real.sqrt (n : ℝ) * sym2Entry (A ω) e ∂P = ∫ x, x ∂μ := by
    rw [← hmap]
    exact (integral_map ((wigner_sym2Entry_measurable hA e).const_mul _).aemeasurable
      (aestronglyMeasurable_id (μ := Measure.map (fun ω ↦ Real.sqrt (n : ℝ) *
        sym2Entry (A ω) e) P))).symm
  rw [integral_const_mul, hA.2.2.2.1] at h1
  exact (mul_eq_zero.mp h1).resolve_left hsq

theorem wigner_sym2Entry_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    ∫ ω, sym2Entry (A ω) e ^ 2 ∂P = (n : ℝ)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmap := wigner_sym2Entry_map_scaled hA e
  rw [ite_eq_right he] at hmap
  have h1 : ∫ ω, (Real.sqrt (n : ℝ) * sym2Entry (A ω) e) ^ 2 ∂P = ∫ x, x ^ 2 ∂μ := by
    rw [← hmap, integral_map ((wigner_sym2Entry_measurable hA e).const_mul _).aemeasurable
      (by fun_prop)]
  have h2 : (fun ω ↦ (Real.sqrt (n : ℝ) * sym2Entry (A ω) e) ^ 2) =
      fun ω ↦ (n : ℝ) * sym2Entry (A ω) e ^ 2 := by
    funext ω; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [h2, integral_const_mul, hA.2.2.2.2.1] at h1
  exact eq_inv_of_mul_eq_one_right h1

theorem wigner_sym2Entry_integral_sq_sub_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    ∫ ω, (sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹) ∂P = 0 := by
  have : IsProbabilityMeasure P := hA.1
  rw [integral_sub (wigner_sym2Entry_integrable_pow hn hA e 2) (integrable_const _),
    wigner_sym2Entry_integral_sq hn hA he, integral_const, probReal_univ, one_smul, sub_self]

theorem wigner_sym2Entry_integral_abs_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (e : Sym2 (Fin n)) (k : ℕ) :
    ∫ ω, |sym2Entry (A ω) e| ^ k ∂P =
      ((Real.sqrt (n : ℝ))⁻¹) ^ k * ∫ x, |x| ^ k ∂(if e.IsDiag then μ₀ else μ) := by
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [← wigner_sym2Entry_map_scaled hA e,
    integral_map ((wigner_sym2Entry_measurable hA e).const_mul _).aemeasurable (by fun_prop),
    ← integral_const_mul]
  congr 1; funext ω
  rw [abs_mul, abs_of_pos hsq, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hsq.ne',
    one_pow, one_mul]

/-- Entrywise independence factorization for any product of measurable functions of matrix entries
indexed by unordered pairs `Sym2 (Fin n)`. -/
theorem wigner_integral_prod_sym2Entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (g : Sym2 (Fin n) → ℝ → ℝ)
    (hg : ∀ e, Measurable (g e)) :
    ∫ ω, ∏ e : Sym2 (Fin n), g e (sym2Entry (A ω) e) ∂P =
      ∏ e : Sym2 (Fin n), ∫ ω, g e (sym2Entry (A ω) e) ∂P :=
  (wigner_iIndepFun_sym2Entry hA).integral_fun_prod_comp
    (fun e ↦ (wigner_sym2Entry_measurable hA e).aemeasurable)
    (fun e ↦ (hg e).aestronglyMeasurable)

/-- Product of independent integrable entry functions is integrable under `IsWignerMatrix`. -/
theorem wigner_integrable_prod_sym2Entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (g : Sym2 (Fin n) → ℝ → ℝ)
    (hg : ∀ e, Measurable (g e))
    (hint : ∀ e, Integrable (fun ω ↦ g e (sym2Entry (A ω) e)) P) :
    Integrable (fun ω ↦ ∏ e : Sym2 (Fin n), g e (sym2Entry (A ω) e)) P := by
  have : IsProbabilityMeasure P := hA.1
  have hX := wigner_iIndepFun_sym2Entry hA
  have mX : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ sym2Entry (A ω) e) P :=
    fun e ↦ (wigner_sym2Entry_measurable hA e).aemeasurable
  have hmap := hX.map_fun_eq_pi_map mX
  have hint_map : ∀ e : Sym2 (Fin n), Integrable (g e) (P.map (fun ω ↦ sym2Entry (A ω) e)) :=
    fun e ↦ (integrable_map_measure (hg e).aestronglyMeasurable (mX e)).mpr (hint e)
  have hpi : Integrable (fun x : Sym2 (Fin n) → ℝ ↦ ∏ e : Sym2 (Fin n), g e (x e))
      (Measure.pi fun e ↦ P.map (fun ω ↦ sym2Entry (A ω) e)) :=
    Integrable.fintype_prod hint_map
  rw [← hmap] at hpi
  exact (integrable_map_measure hpi.aestronglyMeasurable
    (measurable_pi_iff.mpr fun e ↦ wigner_sym2Entry_measurable hA e).aemeasurable).mp hpi

/-- Rewrite a multiset product over `Sym2 (Fin n)` as a `Fintype` product indexed by edge counts. -/
theorem multiset_prod_eq_fintype_prod {α : Type*} [Fintype α] [DecidableEq α]
    (m : Multiset α) (f : α → ℝ) :
    (m.map f).prod = ∏ a : α, f a ^ m.count a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ f x ^ (a ::ₘ s).count x) (Finset.mem_univ a)]
    rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ f x ^ s.count x) (Finset.mem_univ a)]
    rw [Multiset.count_cons_self, pow_succ', mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]

/-- Factorization of a multiset edge-product expectation under `IsWignerMatrix`. -/
theorem wigner_integral_multiset_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (m₁ m₂ : Multiset (Sym2 (Fin n))) :
    ∫ ω, (m₁.map (sym2Entry (A ω))).prod *
        (m₂.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod ∂P =
      ∏ e : Sym2 (Fin n), ∫ ω, sym2Entry (A ω) e ^ m₁.count e *
        (sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹) ^ m₂.count e ∂P := by
  have heq : (fun ω ↦ (m₁.map (sym2Entry (A ω))).prod *
      (m₂.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod) =
      fun ω ↦ ∏ e : Sym2 (Fin n), sym2Entry (A ω) e ^ m₁.count e *
        (sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹) ^ m₂.count e := by
    funext ω
    rw [multiset_prod_eq_fintype_prod, multiset_prod_eq_fintype_prod, ← Finset.prod_mul_distrib]
  rw [heq]
  exact wigner_integral_prod_sym2Entry hA
    (fun e x ↦ x ^ m₁.count e * (x ^ 2 - (n : ℝ)⁻¹) ^ m₂.count e)
    (fun e ↦ by fun_prop)

/-- Integrability of any multiset edge-product under `IsWignerMatrix`. -/
theorem wigner_integrable_multiset_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (m₁ m₂ : Multiset (Sym2 (Fin n))) :
    Integrable (fun ω ↦ (m₁.map (sym2Entry (A ω))).prod *
      (m₂.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod) P := by
  have heq : (fun ω ↦ (m₁.map (sym2Entry (A ω))).prod *
      (m₂.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod) =
      fun ω ↦ ∏ e : Sym2 (Fin n), sym2Entry (A ω) e ^ m₁.count e *
        (sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹) ^ m₂.count e := by
    funext ω
    rw [multiset_prod_eq_fintype_prod, multiset_prod_eq_fintype_prod, ← Finset.prod_mul_distrib]
  rw [heq]
  exact wigner_integrable_prod_sym2Entry hA
    (fun e x ↦ x ^ m₁.count e * (x ^ 2 - (n : ℝ)⁻¹) ^ m₂.count e)
    (fun e ↦ by fun_prop)
    (fun e ↦ wigner_sym2Entry_integrable_poly hn hA e (m₁.count e) (m₂.count e))

/-- **Vanishing criterion**: if some off-diagonal edge occurs with total multiplicity 1 (either
once in `m₁` and 0 times in `m₂`, or 0 times in `m₁` and once in `m₂`), then the expectation of
the multiset edge-product is zero. -/
theorem wigner_integral_multiset_eq_zero_of_lone_edge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (m₁ m₂ : Multiset (Sym2 (Fin n)))
    (hlone : ∃ e : Sym2 (Fin n), ¬ e.IsDiag ∧
      ((m₁.count e = 1 ∧ m₂.count e = 0) ∨ (m₁.count e = 0 ∧ m₂.count e = 1))) :
    ∫ ω, (m₁.map (sym2Entry (A ω))).prod *
      (m₂.map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod ∂P = 0 := by
  rw [wigner_integral_multiset_eq_prod hA]
  obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hlone
  · refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    simp [h1, h2, wigner_sym2Entry_integral_eq_zero hn hA he]
  · refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    simp [h1, h2, wigner_sym2Entry_integral_sq_sub_inv hn hA he]

/-- **Proper multiset orthogonality and second moment**: for `Nodup` multisets `m₁, m₂` of
off-diagonal edges, the expectation of their product is `n^(-|m₁|)` if `m₁ = m₂` and `0`
otherwise. -/
theorem wigner_integral_proper_multiset_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {m₁ m₂ : Multiset (Sym2 (Fin n))}
    (hnd₁ : m₁.Nodup) (hnd₂ : m₂.Nodup)
    (hdiag₁ : ∀ e ∈ m₁, ¬ e.IsDiag) (hdiag₂ : ∀ e ∈ m₂, ¬ e.IsDiag) :
    ∫ ω, (m₁.map (sym2Entry (A ω))).prod * (m₂.map (sym2Entry (A ω))).prod ∂P =
      if m₁ = m₂ then ((n : ℝ)⁻¹) ^ m₁.card else 0 := by
  have : IsProbabilityMeasure P := hA.1
  have hmerge : (fun ω ↦ (m₁.map (sym2Entry (A ω))).prod * (m₂.map (sym2Entry (A ω))).prod) =
      fun ω ↦ ((m₁ + m₂).map (sym2Entry (A ω))).prod *
        ((0 : Multiset (Sym2 (Fin n))).map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod := by
    funext ω; simp [Multiset.map_add, Multiset.prod_add]
  rw [hmerge]
  by_cases hEq : m₁ = m₂
  · subst hEq
    rw [ite_eq_left rfl, wigner_integral_multiset_eq_prod hA]
    have hprod : (∏ e : Sym2 (Fin n),
        ∫ ω, sym2Entry (A ω) e ^ (m₁ + m₁).count e *
          (sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹) ^ (0 : Multiset (Sym2 (Fin n))).count e ∂P) =
        ∏ e ∈ m₁.toFinset, (n : ℝ)⁻¹ := by
      rw [← Finset.prod_subset (Finset.subset_univ m₁.toFinset)]
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        have hmem : e ∈ m₁ := Multiset.mem_toFinset.mp he
        have hc : m₁.count e = 1 :=
          le_antisymm (Multiset.nodup_iff_count_le_one.mp hnd₁ e) (Multiset.count_pos.mpr hmem)
        simp only [Multiset.count_add, Multiset.count_zero, pow_zero, mul_one, hc]
        exact wigner_sym2Entry_integral_sq hn hA (hdiag₁ e hmem)
      · intro e _ hnot
        have hnot' : e ∉ m₁ := fun h ↦ hnot (Multiset.mem_toFinset.mpr h)
        have hc : m₁.count e = 0 := Multiset.count_eq_zero.mpr hnot'
        simp [Multiset.count_add, hc]
    rw [hprod, Finset.prod_const, Multiset.toFinset_card_of_nodup hnd₁]
  · rw [ite_eq_right hEq]
    have hex : ∃ e : Sym2 (Fin n), (e ∈ m₁ ∧ e ∉ m₂) ∨ (e ∈ m₂ ∧ e ∉ m₁) := by
      by_contra hall
      push Not at hall
      apply hEq
      rw [Multiset.ext]
      intro e
      have h1 := Multiset.nodup_iff_count_le_one.mp hnd₁ e
      have h2 := Multiset.nodup_iff_count_le_one.mp hnd₂ e
      by_cases hm₁ : e ∈ m₁
      · have hm₂ : e ∈ m₂ := hall e |>.1 hm₁
        have c1 := Multiset.count_pos.mpr hm₁
        have c2 := Multiset.count_pos.mpr hm₂
        omega
      · have hm₂ : e ∉ m₂ := fun h ↦ hm₁ ((hall e).2 h)
        rw [Multiset.count_eq_zero.mpr hm₁, Multiset.count_eq_zero.mpr hm₂]
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ := hex
    · refine wigner_integral_multiset_eq_zero_of_lone_edge hn hA (m₁ + m₂) 0
        ⟨e, hdiag₁ e h1, Or.inl ?_⟩
      have c1 : m₁.count e = 1 :=
        le_antisymm (Multiset.nodup_iff_count_le_one.mp hnd₁ e) (Multiset.count_pos.mpr h1)
      have c2 : m₂.count e = 0 := Multiset.count_eq_zero.mpr h2
      simp [Multiset.count_add, c1, c2]
    · refine wigner_integral_multiset_eq_zero_of_lone_edge hn hA (m₁ + m₂) 0
        ⟨e, hdiag₂ e h2, Or.inl ?_⟩
      have c1 : m₁.count e = 0 := Multiset.count_eq_zero.mpr h1
      have c2 : m₂.count e = 1 :=
        le_antisymm (Multiset.nodup_iff_count_le_one.mp hnd₂ e) (Multiset.count_pos.mpr h2)
      simp [Multiset.count_add, c1, c2]

theorem wigner_evalVector_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (α : VectorDiagram) (i : Fin n) :
    Integrable (fun ω ↦ α.evalVector (A ω) i) P := by
  simp only [VectorDiagram.evalVector_eq]
  refine integrable_finsetSum _ fun φ _ ↦ ?_
  have h := wigner_integrable_multiset_prod hn hA
    (α.edges1.map (Sym2.map φ)) (α.edges2.map (Sym2.map φ))
  simpa only [Multiset.map_map, Function.comp_apply] using h

theorem wigner_evalVector_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (α β : VectorDiagram) (i j : Fin n) :
    Integrable (fun ω ↦ α.evalVector (A ω) i * β.evalVector (A ω) j) P := by
  simp only [VectorDiagram.evalVector_eq]
  have hrew : (fun ω ↦
      (∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry (A ω) (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) *
      (∑ ψ ∈ Finset.univ.filter (fun ψ : Fin (β.numNonRoot + 1) ↪ Fin n ↦ ψ 0 = j),
        (β.edges1.map (fun e ↦ sym2Entry (A ω) (e.map ψ))).prod *
        (β.edges2.map (fun e ↦ sym2Entry (A ω) (e.map ψ) ^ 2 - (n : ℝ)⁻¹)).prod)) =
      fun ω ↦ ∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin (β.numNonRoot + 1) ↪ Fin n ↦ ψ 0 = j),
          ((α.edges1.map (Sym2.map φ) + β.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod *
          ((α.edges2.map (Sym2.map φ) + β.edges2.map (Sym2.map ψ)).map
            (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod := by
    funext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Function.comp_apply]
    ring
  rw [hrew]
  exact integrable_finsetSum _ fun φ _ ↦ integrable_finsetSum _ fun ψ _ ↦
    wigner_integrable_multiset_prod hn hA _ _

theorem wigner_evalScalar_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (α : ScalarDiagram) :
    Integrable (fun ω ↦ α.evalScalar (A ω)) P := by
  simp only [ScalarDiagram.evalScalar_eq]
  refine integrable_finsetSum _ fun φ _ ↦ ?_
  have h := wigner_integrable_multiset_prod hn hA
    (α.edges1.map (Sym2.map φ)) (α.edges2.map (Sym2.map φ))
  simpa only [Multiset.map_map, Function.comp_apply] using h

theorem wigner_evalScalar_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (α β : ScalarDiagram) :
    Integrable (fun ω ↦ α.evalScalar (A ω) * β.evalScalar (A ω)) P := by
  simp only [ScalarDiagram.evalScalar_eq]
  have hrew : (fun ω ↦
      (∑ φ : Fin α.numVerts ↪ Fin n,
        (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry (A ω) (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) *
      (∑ ψ : Fin β.numVerts ↪ Fin n,
        (β.edges1.map (fun e ↦ sym2Entry (A ω) (e.map ψ))).prod *
        (β.edges2.map (fun e ↦ sym2Entry (A ω) (e.map ψ) ^ 2 - (n : ℝ)⁻¹)).prod)) =
      fun ω ↦ ∑ φ : Fin α.numVerts ↪ Fin n, ∑ ψ : Fin β.numVerts ↪ Fin n,
        ((α.edges1.map (Sym2.map φ) + β.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod *
        ((α.edges2.map (Sym2.map φ) + β.edges2.map (Sym2.map ψ)).map
          (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod := by
    funext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Function.comp_apply]
    ring
  rw [hrew]
  exact integrable_finsetSum _ fun φ _ ↦ integrable_finsetSum _ fun ψ _ ↦
    wigner_integrable_multiset_prod hn hA _ _

/-! ### Section 2: Orthogonality, Variance, and Constant Extraction -/

/-- If two proper vector diagrams admit root-matching embeddings with identical mapped edge
multisets, then they are isomorphic (`VectorDiagram.Iso α β`), and the isomorphism is uniquely
determined by `φ₁` and `φ₂`. -/
def vectorDiagramIsoOfEdgeMapEq {α β : VectorDiagram} {n : ℕ} {i : Fin n}
    (hα : α.IsProper) (hβ : β.IsProper)
    (φ₁ : Fin (α.numNonRoot + 1) ↪ Fin n) (φ₂ : Fin (β.numNonRoot + 1) ↪ Fin n)
    (hφ₁ : φ₁ 0 = i) (hφ₂ : φ₂ 0 = i)
    (hedge : α.edges1.map (Sym2.map φ₁) = β.edges1.map (Sym2.map φ₂)) :
    α.Iso β :=
  have himg_fwd : ∀ u : Fin (α.numNonRoot + 1), ∃ v : Fin (β.numNonRoot + 1), φ₂ v = φ₁ u := by
    intro u
    by_cases hu : u = 0
    · exact ⟨0, by rw [hu, hφ₁, hφ₂]⟩
    · obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u hu
      have he1 : e ∈ α.edges1 := by simpa [VectorDiagram.allEdges_eq, hα.1] using he
      have hmem' : e.map φ₁ ∈ β.edges1.map (Sym2.map φ₂) := by
        rw [← hedge]; exact Multiset.mem_map_of_mem _ he1
      obtain ⟨e', _, heq'⟩ := Multiset.mem_map.mp hmem'
      have hfu : φ₁ u ∈ e'.map φ₂ := by rw [heq']; exact sym2_mem_map_of_mem hmem
      obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hfu
      exact ⟨v, hv⟩
  have himg_bwd : ∀ v : Fin (β.numNonRoot + 1), ∃ u : Fin (α.numNonRoot + 1), φ₁ u = φ₂ v := by
    intro v
    by_cases hv : v = 0
    · exact ⟨0, by rw [hv, hφ₁, hφ₂]⟩
    · obtain ⟨e, he, hmem⟩ := β.no_isolated_nonroot v hv
      have he1 : e ∈ β.edges1 := by simpa [VectorDiagram.allEdges_eq, hβ.1] using he
      have hmem' : e.map φ₂ ∈ α.edges1.map (Sym2.map φ₁) := by
        rw [hedge]; exact Multiset.mem_map_of_mem _ he1
      obtain ⟨e', _, heq'⟩ := Multiset.mem_map.mp hmem'
      have hfv : φ₂ v ∈ e'.map φ₁ := by rw [heq']; exact sym2_mem_map_of_mem hmem
      obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp hfv
      exact ⟨u, hu⟩
  let toFun : Fin (α.numNonRoot + 1) → Fin (β.numNonRoot + 1) :=
    fun u ↦ Classical.choose (himg_fwd u)
  let invFun : Fin (β.numNonRoot + 1) → Fin (α.numNonRoot + 1) :=
    fun v ↦ Classical.choose (himg_bwd v)
  have hto : ∀ u, φ₂ (toFun u) = φ₁ u := fun u ↦ Classical.choose_spec (himg_fwd u)
  have hinv : ∀ v, φ₁ (invFun v) = φ₂ v := fun v ↦ Classical.choose_spec (himg_bwd v)
  { toEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun u ↦ φ₁.injective (by rw [hinv, hto])
        right_inv := fun v ↦ φ₂.injective (by rw [hto, hinv]) }
    map_root := φ₂.injective (by simp only [Equiv.coe_fn_mk]; rw [hto, hφ₁, hφ₂])
    map_edges1 := by
      apply Multiset.map_injective (Sym2.map.injective φ₂.injective)
      rw [Multiset.map_map, ← hedge]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ a b => simp only [Function.comp_apply, Sym2.map_mk, Equiv.coe_fn_mk, hto]
    map_edges2 := by simp [hα.1, hβ.1] }

theorem vectorDiagramIsoOfEdgeMapEq_apply {α β : VectorDiagram} {n : ℕ} {i : Fin n}
    (hα : α.IsProper) (hβ : β.IsProper)
    (φ₁ : Fin (α.numNonRoot + 1) ↪ Fin n) (φ₂ : Fin (β.numNonRoot + 1) ↪ Fin n)
    (hφ₁ : φ₁ 0 = i) (hφ₂ : φ₂ 0 = i)
    (hedge : α.edges1.map (Sym2.map φ₁) = β.edges1.map (Sym2.map φ₂))
    (u : Fin (α.numNonRoot + 1)) :
    φ₂ ((vectorDiagramIsoOfEdgeMapEq hα hβ φ₁ φ₂ hφ₁ hφ₂ hedge).toEquiv u) = φ₁ u := by
  dsimp only [vectorDiagramIsoOfEdgeMapEq, Equiv.coe_fn_mk]
  exact Classical.choose_spec (p := fun v ↦ φ₂ v = φ₁ u) _

theorem vectorDiagramIsoOfEdgeMapEq_symm_apply {α β : VectorDiagram} {n : ℕ} {i : Fin n}
    (hα : α.IsProper) (hβ : β.IsProper)
    (φ₁ : Fin (α.numNonRoot + 1) ↪ Fin n) (φ₂ : Fin (β.numNonRoot + 1) ↪ Fin n)
    (hφ₁ : φ₁ 0 = i) (hφ₂ : φ₂ 0 = i)
    (hedge : α.edges1.map (Sym2.map φ₁) = β.edges1.map (Sym2.map φ₂))
    (v : Fin (β.numNonRoot + 1)) :
    φ₁ ((vectorDiagramIsoOfEdgeMapEq hα hβ φ₁ φ₂ hφ₁ hφ₂ hedge).toEquiv.symm v) = φ₂ v := by
  dsimp only [vectorDiagramIsoOfEdgeMapEq, Equiv.coe_fn_symm_mk]
  exact Classical.choose_spec (p := fun u ↦ φ₁ u = φ₂ v) _

private lemma wigner_integral_mapped_proper_edges_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ μ₀ : Measure ℝ} {n m₁ m₂ : ℕ} (hn : 0 < n)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerMatrix P μ μ₀ n A)
    {E₁ : Multiset (Sym2 (Fin m₁))} {E₂ : Multiset (Sym2 (Fin m₂))}
    (hnd₁ : E₁.Nodup) (hd₁ : ∀ e ∈ E₁, ¬ e.IsDiag)
    (hnd₂ : E₂.Nodup) (hd₂ : ∀ e ∈ E₂, ¬ e.IsDiag)
    (φ : Fin m₁ ↪ Fin n) (ψ : Fin m₂ ↪ Fin n) :
    ∫ ω, ((E₁.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
         ((E₂.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod ∂P =
      if E₁.map (Sym2.map φ) = E₂.map (Sym2.map ψ) then
        ((n : ℝ)⁻¹) ^ (E₁.map (Sym2.map φ)).card
      else 0 := by
  have hnd₁' : (E₁.map (Sym2.map φ)).Nodup :=
    (multiset_nodup_map_iff (Sym2.map.injective φ.injective) _).mpr hnd₁
  have hnd₂' : (E₂.map (Sym2.map ψ)).Nodup :=
    (multiset_nodup_map_iff (Sym2.map.injective ψ.injective) _).mpr hnd₂
  have hd₁' : ∀ e ∈ E₁.map (Sym2.map φ), ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
    exact mt (sym2_isDiag_map_iff φ.injective).mp (hd₁ e₀ he₀)
  have hd₂' : ∀ e ∈ E₂.map (Sym2.map ψ), ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
    exact mt (sym2_isDiag_map_iff ψ.injective).mp (hd₂ e₀ he₀)
  exact wigner_integral_proper_multiset_mul hn hA hnd₁' hnd₂' hd₁' hd₂'

/-- **Orthogonality of proper vector diagrams (repaired for $i = j$)** (`app-fourier.tex`,
Lemma `lem:orthogonality`): for any two non-isomorphic proper diagrams
$\alpha, \beta \in \mathcal{A}$ and any index $i \in [n]$,
$\mathbb{E}[Z_{\alpha, i} Z_{\beta, i}] = 0$.
(See `exists_proper_vectorDiagrams_ne_integral_mul_ne_zero` for why the hypothesis $i = j$ is
necessary.) -/
theorem vectorDiagram_orthogonal_same_index {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α β : VectorDiagram}
    (hα : α.IsProper) (hβ : β.IsProper) (hne : ¬ Nonempty (α.Iso β)) (i : Fin n) :
    ∫ ω, α.evalVector (A ω) i * β.evalVector (A ω) i ∂P = 0 := by
  simp only [VectorDiagram.evalVector_eq]
  simp only [hα.1, hβ.1, Multiset.map_zero, Multiset.prod_zero, mul_one]
  have hsum : (fun ω ↦
      (∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod) *
      (∑ ψ ∈ Finset.univ.filter (fun ψ : Fin (β.numNonRoot + 1) ↪ Fin n ↦ ψ 0 = i),
        (β.edges1.map (fun e ↦ sym2Entry (A ω) (e.map ψ))).prod)) =
      fun ω ↦ ∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin (β.numNonRoot + 1) ↪ Fin n ↦ ψ 0 = i),
          ((α.edges1.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
          ((β.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod := by
    funext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
    simp only [Multiset.map_map, Function.comp_apply]
  rw [hsum, integral_finsetSum]
  · refine Finset.sum_eq_zero fun φ hφ ↦ ?_
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
      have hφ0 : φ 0 = i := (Finset.mem_filter.mp hφ).2
      have hψ0 : ψ 0 = i := (Finset.mem_filter.mp hψ).2
      rw [wigner_integral_mapped_proper_edges_mul hn hA hα.2.1 hα.2.2 hβ.2.1 hβ.2.2 φ ψ,
        ite_eq_right]
      intro hedge
      exact hne ⟨vectorDiagramIsoOfEdgeMapEq hα hβ φ ψ hφ0 hψ0 hedge⟩
    · intro ψ _
      have hint := wigner_integrable_multiset_prod hn hA
        (α.edges1.map (Sym2.map φ) + β.edges1.map (Sym2.map ψ)) 0
      simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_zero, Multiset.prod_zero,
        mul_one] using hint
  · intro φ _
    refine integrable_finsetSum _ fun ψ _ ↦ ?_
    have hint := wigner_integrable_multiset_prod hn hA
      (α.edges1.map (Sym2.map φ) + β.edges1.map (Sym2.map ψ)) 0
    simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_zero, Multiset.prod_zero,
      mul_one] using hint

/-- **Counterexample to `lem:orthogonality` for $i \neq j$** (`app-fourier.tex:11-22`):
at $n = 3$, let $\alpha$ be the leaf-rooted 2-path (`0 - 1 - 2`) and $\beta$ be the center-rooted
2-path (`1 - 0 - 2`). Both are proper rooted trees, $\alpha \not\cong \beta$ (root degrees $1$ vs
$2$), yet for every $3 \times 3$ Wigner matrix $A$,
$\mathbb{E}[Z_{\alpha, 0}(A) Z_{\beta, 1}(A)] = 2/9 \neq 0$. -/
theorem exists_proper_vectorDiagrams_ne_integral_mul_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : Ω → Matrix (Fin 3) (Fin 3) ℝ} (hA : IsWignerMatrix P μ μ₀ 3 A) :
    ∃ (α β : VectorDiagram) (i j : Fin 3),
      α.IsProper ∧ β.IsProper ∧ ¬ Nonempty (α.Iso β) ∧
      ∫ ω, α.evalVector (A ω) i * β.evalVector (A ω) j ∂P ≠ 0 := by
  let α : VectorDiagram :=
    { numNonRoot := 2
      edges1 := {s((0 : Fin 3), 1), s(1, 2)}
      edges2 := 0
      no_isolated_nonroot := by
        intro v hv
        fin_cases v
        · exact absurd rfl hv
        · exact ⟨s(0, 1), by simp, by simp⟩
        · exact ⟨s(1, 2), by simp, by simp⟩ }
  let β : VectorDiagram :=
    { numNonRoot := 2
      edges1 := {s((0 : Fin 3), 1), s(0, 2)}
      edges2 := 0
      no_isolated_nonroot := by
        intro v hv
        fin_cases v
        · exact absurd rfl hv
        · exact ⟨s(0, 1), by simp, by simp⟩
        · exact ⟨s(0, 2), by simp, by simp⟩ }
  have hα : α.IsProper := by
    refine ⟨rfl, ?_, ?_⟩
    · simp [α, Multiset.nodup_cons]
    · intro e he
      have he' : e = s(0, 1) ∨ e = s(1, 2) := by simpa [α] using he
      rcases he' with rfl | rfl <;> decide
  have hβ : β.IsProper := by
    refine ⟨rfl, ?_, ?_⟩
    · simp [β, Multiset.nodup_cons]
    · intro e he
      have he' : e = s(0, 1) ∨ e = s(0, 2) := by simpa [β] using he
      rcases he' with rfl | rfl <;> decide
  have hne : ¬ Nonempty (α.Iso β) := by
    rintro ⟨f⟩
    have hdeg := (f.toSimpleGraphIso.degree_eq 0).symm
    change α.underlyingGraph.degree 0 = β.underlyingGraph.degree (f.toEquiv 0) at hdeg
    rw [f.map_root] at hdeg
    have hαdeg : α.underlyingGraph.degree 0 = 1 := by decide
    have hβdeg : β.underlyingGraph.degree 0 = 2 := by decide
    omega
  refine ⟨α, β, (0 : Fin 3), (1 : Fin 3), hα, hβ, hne, ?_⟩
  have hpos : (0 : ℝ) < ∫ ω, α.evalVector (A ω) 0 * β.evalVector (A ω) 1 ∂P := by
    simp only [VectorDiagram.evalVector_eq]
    simp only [hα.1, hβ.1, Multiset.map_zero, Multiset.prod_zero, mul_one]
    have hsum : (fun ω ↦
        (∑ φ ∈ Finset.univ.filter (fun φ : Fin 3 ↪ Fin 3 ↦ φ 0 = 0),
          (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod) *
        (∑ ψ ∈ Finset.univ.filter (fun ψ : Fin 3 ↪ Fin 3 ↦ ψ 0 = 1),
          (β.edges1.map (fun e ↦ sym2Entry (A ω) (e.map ψ))).prod)) =
        fun ω ↦ ∑ φ ∈ Finset.univ.filter (fun φ : Fin 3 ↪ Fin 3 ↦ φ 0 = 0),
          ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin 3 ↪ Fin 3 ↦ ψ 0 = 1),
            ((α.edges1.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
            ((β.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod := by
      funext ω
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
      simp only [Multiset.map_map]; rfl
    rw [hsum, integral_finsetSum]
    · have hinner : ∀ φ ∈ Finset.univ.filter (fun φ : Fin 3 ↪ Fin 3 ↦ φ 0 = 0),
          ∫ ω, ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin 3 ↪ Fin 3 ↦ ψ 0 = 1),
            ((α.edges1.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
            ((β.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod ∂P =
          ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin 3 ↪ Fin 3 ↦ ψ 0 = 1),
            if α.edges1.map (Sym2.map φ) = β.edges1.map (Sym2.map ψ) then ((3 : ℝ)⁻¹) ^ 2
            else 0 := by
        intro φ _
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun ψ _ ↦ ?_
          have hcard : (α.edges1.map (Sym2.map φ)).card = 2 := by simp [α]
          simpa [hcard] using wigner_integral_mapped_proper_edges_mul (by omega) hA
            hα.2.1 hα.2.2 hβ.2.1 hβ.2.2 φ ψ
        · intro ψ _
          have hint := wigner_integrable_multiset_prod (by omega) hA
            (α.edges1.map (Sym2.map φ) + β.edges1.map (Sym2.map ψ)) 0
          simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_zero, Multiset.prod_zero,
            mul_one] using hint
      rw [Finset.sum_congr rfl hinner]
      let φ₀ : Fin 3 ↪ Fin 3 := Function.Embedding.refl (Fin 3)
      let ψ₀ : Fin 3 ↪ Fin 3 := (Equiv.swap (0 : Fin 3) 1).toEmbedding
      have hφ₀ : φ₀ ∈ Finset.univ.filter (fun φ : Fin 3 ↪ Fin 3 ↦ φ 0 = 0) := by
        simp [φ₀]
      have hψ₀ : ψ₀ ∈ Finset.univ.filter (fun ψ : Fin 3 ↪ Fin 3 ↦ ψ 0 = 1) := by
        simp [ψ₀]
      have hswap2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      have hmatch : α.edges1.map (Sym2.map φ₀) = β.edges1.map (Sym2.map ψ₀) := by
        simp [α, β, φ₀, ψ₀, Sym2.eq_swap, hswap2]
      have hge1 : ((3 : ℝ)⁻¹) ^ 2 ≤
          ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin 3 ↪ Fin 3 ↦ ψ 0 = 1),
            if α.edges1.map (Sym2.map φ₀) = β.edges1.map (Sym2.map ψ) then ((3 : ℝ)⁻¹) ^ 2
            else 0 := by
        have hle := Finset.single_le_sum (f := fun ψ : Fin 3 ↪ Fin 3 ↦
            if α.edges1.map (Sym2.map φ₀) = β.edges1.map (Sym2.map ψ) then ((3 : ℝ)⁻¹) ^ 2 else 0)
          (fun ψ _ ↦ by split_ifs <;> positivity) hψ₀
        simpa [hmatch] using hle
      have hge2 : (∑ ψ ∈ Finset.univ.filter (fun ψ : Fin 3 ↪ Fin 3 ↦ ψ 0 = 1),
            if α.edges1.map (Sym2.map φ₀) = β.edges1.map (Sym2.map ψ) then ((3 : ℝ)⁻¹) ^ 2
            else 0) ≤
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin 3 ↪ Fin 3 ↦ φ 0 = 0),
            ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin 3 ↪ Fin 3 ↦ ψ 0 = 1),
              if α.edges1.map (Sym2.map φ) = β.edges1.map (Sym2.map ψ) then ((3 : ℝ)⁻¹) ^ 2
              else 0 :=
        Finset.single_le_sum
          (f := fun φ : Fin 3 ↪ Fin 3 ↦
            ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin 3 ↪ Fin 3 ↦ ψ 0 = 1),
              if α.edges1.map (Sym2.map φ) = β.edges1.map (Sym2.map ψ) then ((3 : ℝ)⁻¹) ^ 2 else 0)
          (fun φ _ ↦ Finset.sum_nonneg fun ψ _ ↦ by split_ifs <;> positivity) hφ₀
      exact lt_of_lt_of_le (by norm_num) (hge1.trans hge2)
    · intro φ _
      refine integrable_finsetSum _ fun ψ _ ↦ ?_
      have hint := wigner_integrable_multiset_prod (by omega) hA
        (α.edges1.map (Sym2.map φ) + β.edges1.map (Sym2.map ψ)) 0
      simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_zero, Multiset.prod_zero,
        mul_one] using hint
  exact hpos.ne'

/-- **Mean zero for proper non-singleton vector diagrams** (`lem:variance`, part 1). -/
theorem vectorDiagram_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α : VectorDiagram}
    (hα : α.IsProper) (hne : α.numNonRoot ≠ 0) (i : Fin n) :
    ∫ ω, α.evalVector (A ω) i ∂P = 0 := by
  have hsing : VectorDiagram.singleton.IsProper := by
    refine ⟨rfl, Multiset.nodup_zero, fun _ h ↦ False.elim (Multiset.notMem_zero _ h)⟩
  have hnoiso : ¬ Nonempty (α.Iso VectorDiagram.singleton) := by
    rintro ⟨f⟩
    exact hne f.numNonRoot_eq
  have h := vectorDiagram_orthogonal_same_index hn hA hα hsing hnoiso i
  simpa only [VectorDiagram.evalVector_singleton, mul_one] using h

/-- The number of injective embeddings `φ : Fin (k + 1) ↪ Fin n` fixing `φ 0 = i` equals the
falling factorial `(n - 1).descFactorial k`. -/
theorem card_rootFixing_embeddings (n k : ℕ) (i : Fin n) :
    (Finset.univ.filter (fun φ : Fin (k + 1) ↪ Fin n ↦ φ 0 = i)).card =
      (n - 1).descFactorial k := by
  let S : Type := { x : Fin n // x ≠ i }
  have hcardS : Fintype.card S = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let mkEmb (ψ : Fin k ↪ S) : Fin (k + 1) ↪ Fin n :=
    ⟨Fin.cases i (fun u ↦ (ψ u).1), by
      intro a b hab
      revert hab
      refine Fin.cases ?_ (fun u ↦ ?_) a
      · refine Fin.cases (fun _ ↦ rfl) (fun v hv ↦ ?_) b
        dsimp only at hv
        rw [Fin.cases_zero, Fin.cases_succ] at hv
        exact absurd hv.symm (ψ v).2
      · refine Fin.cases (fun hu ↦ ?_) (fun v huv ↦ ?_) b
        · dsimp only at hu
          rw [Fin.cases_zero, Fin.cases_succ] at hu
          exact absurd hu (ψ u).2
        · dsimp only at huv
          rw [Fin.cases_succ, Fin.cases_succ] at huv
          exact congrArg Fin.succ (ψ.injective (Subtype.ext huv))⟩
  have heq : Fintype.card { φ : Fin (k + 1) ↪ Fin n // φ 0 = i } =
      Fintype.card (Fin k ↪ S) := by
    refine Fintype.card_congr
      { toFun := fun ⟨φ, hφ⟩ ↦
          ⟨fun u ↦ ⟨φ u.succ, fun h ↦ Fin.succ_ne_zero u (φ.injective (h.trans hφ.symm))⟩,
           fun u₁ u₂ h ↦ Fin.succ_inj.mp (φ.injective (congrArg Subtype.val h))⟩
        invFun := fun ψ ↦ ⟨mkEmb ψ, rfl⟩
        left_inv := fun ⟨φ, hφ⟩ ↦ by
          apply Subtype.ext; apply Function.Embedding.ext; intro x
          refine Fin.cases ?_ (fun u ↦ ?_) x
          · exact hφ.symm
          · rfl
        right_inv := fun ψ ↦ by
          apply Function.Embedding.ext; intro u; apply Subtype.ext
          rfl }
  rw [← Fintype.card_subtype, heq, Fintype.card_embedding_eq, Fintype.card_fin, hcardS]

/-- **Exact second moment of a proper vector diagram** (`app-fourier.tex`, Lemma `lem:variance`):
$$\mathbb{E}[Z_{\alpha, i}^2] = |\mathrm{Aut}(\alpha)| \cdot
\frac{(n-1)\cdots(n-|V(\alpha)|+1)}{n^{|E(\alpha)|}}\,.$$ -/
theorem vectorDiagram_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α : VectorDiagram} (hα : α.IsProper) (i : Fin n) :
    ∫ ω, α.evalVector (A ω) i ^ 2 ∂P =
      (α.autCard : ℝ) * (((n - 1).descFactorial α.numNonRoot : ℕ) : ℝ) /
        (n : ℝ) ^ α.edgeWeight := by
  have hsq_eq : (fun ω ↦ α.evalVector (A ω) i ^ 2) =
      fun ω ↦ α.evalVector (A ω) i * α.evalVector (A ω) i := funext fun _ ↦ sq _
  rw [hsq_eq]
  simp only [VectorDiagram.evalVector_eq]
  simp only [hα.1, Multiset.map_zero, Multiset.prod_zero, mul_one]
  set F := Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i)
  have hsum : (fun ω ↦
      (∑ φ ∈ F, (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod) *
      (∑ ψ ∈ F, (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map ψ))).prod)) =
      fun ω ↦ ∑ φ ∈ F, ∑ ψ ∈ F,
        ((α.edges1.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
        ((α.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod := by
    funext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
    simp only [Multiset.map_map, Function.comp_apply]
  rw [hsum, integral_finsetSum]
  · have hinner : ∀ φ ∈ F,
        ∫ ω, ∑ ψ ∈ F,
          ((α.edges1.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
          ((α.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod ∂P =
        (α.autCard : ℝ) * ((n : ℝ)⁻¹) ^ α.edges1.card := by
      intro φ hφ
      have hφ0 : φ 0 = i := (Finset.mem_filter.mp hφ).2
      rw [integral_finsetSum]
      · have hterm : ∀ ψ ∈ F,
            ∫ ω, ((α.edges1.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
              ((α.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod ∂P =
            if α.edges1.map (Sym2.map φ) = α.edges1.map (Sym2.map ψ) then
              ((n : ℝ)⁻¹) ^ α.edges1.card
            else 0 := by
          intro ψ _
          have hnd₁ : (α.edges1.map (Sym2.map φ)).Nodup :=
            (multiset_nodup_map_iff (Sym2.map.injective φ.injective) _).mpr hα.2.1
          have hnd₂ : (α.edges1.map (Sym2.map ψ)).Nodup :=
            (multiset_nodup_map_iff (Sym2.map.injective ψ.injective) _).mpr hα.2.1
          have hd₁ : ∀ e ∈ α.edges1.map (Sym2.map φ), ¬ e.IsDiag := by
            intro e he
            obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
            exact mt (sym2_isDiag_map_iff φ.injective).mp (hα.2.2 e₀ he₀)
          have hd₂ : ∀ e ∈ α.edges1.map (Sym2.map ψ), ¬ e.IsDiag := by
            intro e he
            obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
            exact mt (sym2_isDiag_map_iff ψ.injective).mp (hα.2.2 e₀ he₀)
          simpa [Multiset.card_map] using
            wigner_integral_proper_multiset_mul hn hA hnd₁ hnd₂ hd₁ hd₂
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        congr 1
        norm_cast
        have hbij : (F.filter (fun (ψ : Fin (α.numNonRoot + 1) ↪ Fin n) ↦
            α.edges1.map (Sym2.map φ) = α.edges1.map (Sym2.map ψ))).card = α.autCard := by
          simp only [VectorDiagram.autCard_eq]
          rw [← Finset.card_univ]
          refine Finset.card_nbij'
            (fun (ψ : Fin (α.numNonRoot + 1) ↪ Fin n) ↦
              if h : ψ ∈ F ∧ α.edges1.map (Sym2.map φ) = α.edges1.map (Sym2.map ψ) then
                vectorDiagramIsoOfEdgeMapEq hα hα φ ψ hφ0 (Finset.mem_filter.mp h.1).2 h.2
              else VectorDiagram.Iso.refl α)
            (fun (f : α.Aut) ↦ f.toEquiv.symm.toEmbedding.trans φ)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun f _ ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter]
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
                have h0 : f.toEquiv.symm 0 = 0 := f.toEquiv.symm_apply_eq.mpr f.map_root.symm
                rw [h0, hφ0]
              · conv_rhs => rw [← f.map_edges1]
                rw [Multiset.map_map]
                refine Multiset.map_congr rfl fun e _ ↦ ?_
                induction e using Sym2.ind with | _ a b => simp)
            (fun ψ hψ ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter] at hψ
              dsimp only
              rw [dite_eq_left hψ]
              ext u
              exact congrArg Fin.val (vectorDiagramIsoOfEdgeMapEq_symm_apply hα hα φ ψ hφ0
                (Finset.mem_filter.mp hψ.1).2 hψ.2 u))
            (fun f _ ↦ by
              have hcond : f.toEquiv.symm.toEmbedding.trans φ ∈ F ∧
                  α.edges1.map (Sym2.map φ) =
                    α.edges1.map (Sym2.map (f.toEquiv.symm.toEmbedding.trans φ)) := by
                refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
                  have h0 : f.toEquiv.symm 0 = 0 := f.toEquiv.symm_apply_eq.mpr f.map_root.symm
                  rw [h0, hφ0]
                · conv_rhs => rw [← f.map_edges1]
                  rw [Multiset.map_map]
                  refine Multiset.map_congr rfl fun e _ ↦ ?_
                  induction e using Sym2.ind with | _ a b => simp
              dsimp only
              rw [dite_eq_left hcond]
              apply VectorDiagram.Iso.ext; ext u
              have hto := vectorDiagramIsoOfEdgeMapEq_apply hα hα φ
                (f.toEquiv.symm.toEmbedding.trans φ) hφ0
                (Finset.mem_filter.mp hcond.1).2 hcond.2 u
              simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hto
              exact congrArg Fin.val (f.toEquiv.symm.injective
                (φ.injective hto |>.trans (f.toEquiv.symm_apply_apply u).symm)))
        exact hbij
      · intro ψ _
        have hint := wigner_integrable_multiset_prod hn hA
          (α.edges1.map (Sym2.map φ) + α.edges1.map (Sym2.map ψ)) 0
        simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_zero, Multiset.prod_zero,
          mul_one] using hint
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
      card_rootFixing_embeddings n α.numNonRoot i]
    have hwt : α.edgeWeight = α.edges1.card := by simp [VectorDiagram.edgeWeight_eq, hα.1]
    rw [hwt, inv_pow, div_eq_mul_inv]
    ring
  · intro φ _
    refine integrable_finsetSum _ fun ψ _ ↦ ?_
    have hint := wigner_integrable_multiset_prod hn hA
      (α.edges1.map (Sym2.map φ) + α.edges1.map (Sym2.map ψ)) 0
    simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_zero, Multiset.prod_zero,
      mul_one] using hint

/-- Lower and upper bounds on the falling factorial ratio
$(n-1)(n-2)\cdots(n-k) / n^k \in [1 - k(k+1)/(2n), 1]$ for $k \le n$. -/
theorem descFactorial_div_pow_bounds (n k : ℕ) (hn : 0 < n) :
    1 - ((k * (k + 1) : ℕ) : ℝ) / (2 * (n : ℝ)) ≤
      (((n - 1).descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k ∧
      (((n - 1).descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k ≤ 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((n - 1).descFactorial (k + 1) : ℝ) / (n : ℝ) ^ (k + 1) =
        (((n - 1).descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k *
          (((n - 1 - k : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      ring
    rw [hstep]
    have hfac_le : ((n - 1 - k : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnR]
      exact_mod_cast (show n - 1 - k ≤ n by omega)
    have hfac_nn : 0 ≤ ((n - 1 - k : ℕ) : ℝ) / (n : ℝ) := by positivity
    constructor
    · by_cases hlt : k + 1 ≤ n
      · have hfac_eq : ((n - 1 - k : ℕ) : ℝ) / (n : ℝ) = 1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
          have hsub : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - ((k + 1 : ℕ) : ℝ) := by
            have : n - 1 - k + (k + 1) = n := by omega
            have h' : ((n - 1 - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
            linarith
          rw [hsub, sub_div, div_self hnR.ne']
        have hfac_nn' : 0 ≤ 1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [← hfac_eq]; exact hfac_nn
        rw [hfac_eq]
        have hmul := mul_le_mul_of_nonneg_right ih.1 hfac_nn'
        have htri : 1 - (((k + 1) * (k + 2) : ℕ) : ℝ) / (2 * (n : ℝ)) ≤
            (1 - ((k * (k + 1) : ℕ) : ℝ) / (2 * (n : ℝ))) * (1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          have hprod_nn : 0 ≤ ((k * (k + 1) : ℕ) : ℝ) / (2 * (n : ℝ)) *
              (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by positivity
          have hid : (1 - ((k * (k + 1) : ℕ) : ℝ) / (2 * (n : ℝ))) *
                (1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ)) =
              1 - (((k + 1) * (k + 2) : ℕ) : ℝ) / (2 * (n : ℝ)) +
                ((k * (k + 1) : ℕ) : ℝ) / (2 * (n : ℝ)) * (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
            push_cast; field_simp; ring
          linarith
        exact htri.trans hmul
      · have hge : (n : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n < k + 1)
        have hneg : 1 - (((k + 1) * (k + 2) : ℕ) : ℝ) / (2 * (n : ℝ)) ≤ 0 := by
          rw [sub_nonpos, one_le_div (by positivity)]
          have : 2 * n ≤ (k + 1) * (k + 2) := by
            have hk1 : n ≤ k + 1 := by omega
            have hk2 : 2 ≤ k + 2 := by omega
            nlinarith
          exact_mod_cast this
        exact hneg.trans (by positivity)
    · exact (mul_le_mul_of_nonneg_right ih.2 hfac_nn).trans (by linarith)

/-- **Asymptotic ratio in `lem:variance`**: whenever $k(n)^2 / n \to 0$ (i.e. $|V(\alpha)| =
o(\sqrt{n})$), $(n-1)\cdots(n-k(n)) / n^{k(n)} \to 1$. -/
theorem descFactorial_div_pow_tendsto_one (k : ℕ → ℕ)
    (hk : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ 2) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (((n - 1).descFactorial (k n) : ℕ) : ℝ) / (n : ℝ) ^ (k n))
      atTop (𝓝 1) := by
  have hk_lin : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ ((k n : ℝ) ^ 2) / (n : ℝ)) ?_ hk
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos (k n) with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (k n : ℝ) := Nat.one_le_cast.mpr hpos
      have hsq : (k n : ℝ) ≤ (k n : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg n)
  have hlow : Tendsto (fun n : ℕ ↦ 1 - ((k n * (k n + 1) : ℕ) : ℝ) / (2 * (n : ℝ)))
      atTop (𝓝 1) := by
    have hrew : (fun n : ℕ ↦ 1 - ((k n * (k n + 1) : ℕ) : ℝ) / (2 * (n : ℝ))) =
        fun n ↦ 1 - (1 / 2) * (((k n : ℝ) ^ 2) / (n : ℝ) + (k n : ℝ) / (n : ℝ)) := by
      funext n; push_cast; ring
    rw [hrew]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hk.add hk_lin))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (descFactorial_div_pow_bounds n (k n) (by omega)).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (descFactorial_div_pow_bounds n (k n) (by omega)).2

/-- Lifted orthogonality on unlabeled `FourierDiagram`s (`lem:orthogonality`, repaired $i = j$). -/
theorem fourierDiagram_orthogonal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α β : FourierDiagram}
    (hα : α.IsProper) (hβ : β.IsProper) (hne : α ≠ β) (i : Fin n) :
    ∫ ω, α.evalVector (A ω) i * β.evalVector (A ω) i ∂P = 0 := by
  induction α using Quotient.ind with
  | _ a =>
    induction β using Quotient.ind with
    | _ b =>
      refine vectorDiagram_orthogonal_same_index hn hA hα hβ ?_ i
      intro hiso
      exact hne (Quotient.sound hiso)

/-- Lifted mean zero on unlabeled proper non-singleton `FourierDiagram`s (`lem:variance`). -/
theorem fourierDiagram_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α : FourierDiagram}
    (hα : α.IsProper) (hne : α ≠ FourierDiagram.singleton) (i : Fin n) :
    ∫ ω, α.evalVector (A ω) i ∂P = 0 := by
  induction α using Quotient.ind with
  | _ a =>
    refine vectorDiagram_integral_eq_zero hn hA hα ?_ i
    intro h0
    apply hne
    refine Quotient.sound ⟨{
      toEquiv := finCongr (by rw [h0]; rfl)
      map_root := Fin.ext rfl
      map_edges1 := by
        have hEmpty : a.edges1 = 0 := by
          by_contra hne'
          obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne'
          induction e using Sym2.ind with
          | _ u v =>
            have hu : u = 0 := Fin.ext (by have := u.isLt; omega)
            have hv : v = 0 := Fin.ext (by have := v.isLt; omega)
            exact hα.2.2 s(u, v) he (by rw [hu, hv]; exact Sym2.mk_isDiag_iff.mpr rfl)
        simp [hEmpty, VectorDiagram.singleton_edges1]
      map_edges2 := by simp [hα.1, VectorDiagram.singleton_edges2] }⟩

/-- Lifted second moment on unlabeled proper `FourierDiagram`s (`lem:variance`). -/
theorem fourierDiagram_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α : FourierDiagram} (hα : α.IsProper) (i : Fin n) :
    ∫ ω, α.evalVector (A ω) i ^ 2 ∂P =
      (α.autCard : ℝ) * (((n - 1).descFactorial α.numNonRoot : ℕ) : ℝ) /
        (n : ℝ) ^ α.edgeWeight := by
  induction α using Quotient.ind with
  | _ a => exact vectorDiagram_second_moment hn hA hα i

/-- **Projection onto a proper diagram / tree** (`app-fourier.tex`, Corollary `lem:constant`,
part 1): for any finite linear combination $x = \sum_{\alpha \in S} c_\alpha Z_\alpha$ of proper
diagrams and any proper $\tau \in S$,
$\mathbb{E}[x_i Z_{\tau, i}] = c_\tau \mathbb{E}[Z_{\tau, i}^2]$. -/
theorem diagramLinearComb_integral_mul_proper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) [DecidableEq FourierDiagram]
    (S : Finset FourierDiagram)
    (hS : ∀ α ∈ S, α.IsProper) (c : FourierDiagram → ℝ) (τ : FourierDiagram) (hτ : τ.IsProper)
    (i : Fin n) :
    ∫ ω, (∑ α ∈ S, c α * α.evalVector (A ω) i) * τ.evalVector (A ω) i ∂P =
      (if τ ∈ S then c τ else 0) * ∫ ω, τ.evalVector (A ω) i ^ 2 ∂P := by
  have hsum : (fun ω ↦ (∑ α ∈ S, c α * α.evalVector (A ω) i) * τ.evalVector (A ω) i) =
      fun ω ↦ ∑ α ∈ S, c α * (α.evalVector (A ω) i * τ.evalVector (A ω) i) := by
    funext ω; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, integral_finsetSum]
  · have hterm : ∀ α ∈ S,
        ∫ ω, c α * (α.evalVector (A ω) i * τ.evalVector (A ω) i) ∂P =
        if α = τ then c τ * ∫ ω, τ.evalVector (A ω) i ^ 2 ∂P else 0 := by
      intro α hα
      rw [integral_const_mul]
      by_cases hEq : α = τ
      · subst hEq; simp [sq]
      · rw [ite_eq_right hEq, fourierDiagram_orthogonal hn hA (hS α hα) hτ hEq i, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : τ ∈ S
    · rw [ite_eq_left hmem, Finset.sum_ite_eq' S τ, ite_eq_left hmem]
    · rw [ite_eq_right hmem, Finset.sum_ite_eq' S τ, ite_eq_right hmem, zero_mul]
  · intro α _
    induction α using Quotient.ind with
    | _ a =>
      induction τ using Quotient.ind with
      | _ t =>
        exact (wigner_evalVector_mul_integrable hn hA a t i i).const_mul _

/-- **Expectation extracts the singleton coefficient** (`app-fourier.tex`, Corollary `lem:constant`,
part 2): for $x = \sum_{\alpha \in S} c_\alpha Z_\alpha$ over proper diagrams,
$\mathbb{E}[x_i] = c_{\rootpic}$. -/
theorem diagramLinearComb_integral_eq_singleton_coeff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) [DecidableEq FourierDiagram]
    (S : Finset FourierDiagram)
    (hS : ∀ α ∈ S, α.IsProper) (c : FourierDiagram → ℝ) (i : Fin n) :
    ∫ ω, ∑ α ∈ S, c α * α.evalVector (A ω) i ∂P =
      if FourierDiagram.singleton ∈ S then c FourierDiagram.singleton else 0 := by
  have : IsProbabilityMeasure P := hA.1
  have hsing : FourierDiagram.singleton.IsProper := by
    refine ⟨rfl, Multiset.nodup_zero, fun _ h ↦ False.elim (Multiset.notMem_zero _ h)⟩
  have h := diagramLinearComb_integral_mul_proper hn hA S hS c FourierDiagram.singleton hsing i
  have h1 : ∀ ω, FourierDiagram.singleton.evalVector (A ω) i = 1 :=
    fun ω ↦ VectorDiagram.evalVector_singleton (A ω) i
  simp only [h1, mul_one, one_pow, integral_const, probReal_univ, one_smul] at h
  exact h

/-! ### Section 3: Scalar Diagram Orthogonality and Second Moment (`app-scalars.tex:8-20`) -/

/-- If two proper scalar diagrams admit embeddings with identical mapped edge multisets, then they
are isomorphic (`ScalarDiagram.Iso α β`). -/
def scalarDiagramIsoOfEdgeMapEq {α β : ScalarDiagram} {n : ℕ}
    (hα : α.IsProper) (hβ : β.IsProper)
    (φ₁ : Fin α.numVerts ↪ Fin n) (φ₂ : Fin β.numVerts ↪ Fin n)
    (hedge : α.edges1.map (Sym2.map φ₁) = β.edges1.map (Sym2.map φ₂)) :
    α.Iso β :=
  have himg_fwd : ∀ u : Fin α.numVerts, ∃ v : Fin β.numVerts, φ₂ v = φ₁ u := by
    intro u
    obtain ⟨e, he, hmem⟩ := α.no_isolated u
    have he1 : e ∈ α.edges1 := by simpa [ScalarDiagram.allEdges_eq, hα.1] using he
    have hmem' : e.map φ₁ ∈ β.edges1.map (Sym2.map φ₂) := by
      rw [← hedge]; exact Multiset.mem_map_of_mem _ he1
    obtain ⟨e', _, heq'⟩ := Multiset.mem_map.mp hmem'
    have hfu : φ₁ u ∈ e'.map φ₂ := by rw [heq']; exact sym2_mem_map_of_mem hmem
    obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hfu
    exact ⟨v, hv⟩
  have himg_bwd : ∀ v : Fin β.numVerts, ∃ u : Fin α.numVerts, φ₁ u = φ₂ v := by
    intro v
    obtain ⟨e, he, hmem⟩ := β.no_isolated v
    have he1 : e ∈ β.edges1 := by simpa [ScalarDiagram.allEdges_eq, hβ.1] using he
    have hmem' : e.map φ₂ ∈ α.edges1.map (Sym2.map φ₁) := by
      rw [hedge]; exact Multiset.mem_map_of_mem _ he1
    obtain ⟨e', _, heq'⟩ := Multiset.mem_map.mp hmem'
    have hfv : φ₂ v ∈ e'.map φ₁ := by rw [heq']; exact sym2_mem_map_of_mem hmem
    obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp hfv
    exact ⟨u, hu⟩
  let toFun : Fin α.numVerts → Fin β.numVerts := fun u ↦ Classical.choose (himg_fwd u)
  let invFun : Fin β.numVerts → Fin α.numVerts := fun v ↦ Classical.choose (himg_bwd v)
  have hto : ∀ u, φ₂ (toFun u) = φ₁ u := fun u ↦ Classical.choose_spec (himg_fwd u)
  have hinv : ∀ v, φ₁ (invFun v) = φ₂ v := fun v ↦ Classical.choose_spec (himg_bwd v)
  { toEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun u ↦ φ₁.injective (by rw [hinv, hto])
        right_inv := fun v ↦ φ₂.injective (by rw [hto, hinv]) }
    map_edges1 := by
      apply Multiset.map_injective (Sym2.map.injective φ₂.injective)
      rw [Multiset.map_map, ← hedge]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ a b => simp only [Function.comp_apply, Sym2.map_mk, Equiv.coe_fn_mk, hto]
    map_edges2 := by simp [hα.1, hβ.1] }

theorem scalarDiagramIsoOfEdgeMapEq_apply {α β : ScalarDiagram} {n : ℕ}
    (hα : α.IsProper) (hβ : β.IsProper)
    (φ₁ : Fin α.numVerts ↪ Fin n) (φ₂ : Fin β.numVerts ↪ Fin n)
    (hedge : α.edges1.map (Sym2.map φ₁) = β.edges1.map (Sym2.map φ₂))
    (u : Fin α.numVerts) :
    φ₂ ((scalarDiagramIsoOfEdgeMapEq hα hβ φ₁ φ₂ hedge).toEquiv u) = φ₁ u := by
  dsimp only [scalarDiagramIsoOfEdgeMapEq, Equiv.coe_fn_mk]
  exact Classical.choose_spec (p := fun v ↦ φ₂ v = φ₁ u) _

theorem scalarDiagramIsoOfEdgeMapEq_symm_apply {α β : ScalarDiagram} {n : ℕ}
    (hα : α.IsProper) (hβ : β.IsProper)
    (φ₁ : Fin α.numVerts ↪ Fin n) (φ₂ : Fin β.numVerts ↪ Fin n)
    (hedge : α.edges1.map (Sym2.map φ₁) = β.edges1.map (Sym2.map φ₂))
    (v : Fin β.numVerts) :
    φ₁ ((scalarDiagramIsoOfEdgeMapEq hα hβ φ₁ φ₂ hedge).toEquiv.symm v) = φ₂ v := by
  dsimp only [scalarDiagramIsoOfEdgeMapEq, Equiv.coe_fn_symm_mk]
  exact Classical.choose_spec (p := fun u ↦ φ₁ u = φ₂ v) _

/-- **Orthogonality of proper scalar diagrams** (`app-scalars.tex:8-20`): for any non-isomorphic
proper scalar diagrams $\alpha, \beta \in \mathcal{A}_{\mathrm{scalar}}$,
$\mathbb{E}[Z_\alpha Z_\beta] = 0$. -/
theorem scalarDiagram_orthogonal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α β : ScalarDiagram}
    (hα : α.IsProper) (hβ : β.IsProper) (hne : ¬ Nonempty (α.Iso β)) :
    ∫ ω, α.evalScalar (A ω) * β.evalScalar (A ω) ∂P = 0 := by
  simp only [ScalarDiagram.evalScalar_eq]
  simp only [hα.1, hβ.1, Multiset.map_zero, Multiset.prod_zero, mul_one]
  have hsum : (fun ω ↦
      (∑ φ : Fin α.numVerts ↪ Fin n, (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod) *
      (∑ ψ : Fin β.numVerts ↪ Fin n, (β.edges1.map (fun e ↦ sym2Entry (A ω) (e.map ψ))).prod)) =
      fun ω ↦ ∑ φ : Fin α.numVerts ↪ Fin n, ∑ ψ : Fin β.numVerts ↪ Fin n,
        ((α.edges1.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
        ((β.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod := by
    funext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
    simp only [Multiset.map_map, Function.comp_apply]
  rw [hsum, integral_finsetSum]
  · refine Finset.sum_eq_zero fun φ _ ↦ ?_
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun ψ _ ↦ ?_
      rw [wigner_integral_mapped_proper_edges_mul hn hA hα.2.1 hα.2.2 hβ.2.1 hβ.2.2 φ ψ,
        ite_eq_right]
      intro hedge
      exact hne ⟨scalarDiagramIsoOfEdgeMapEq hα hβ φ ψ hedge⟩
    · intro ψ _
      have hint := wigner_integrable_multiset_prod hn hA
        (α.edges1.map (Sym2.map φ) + β.edges1.map (Sym2.map ψ)) 0
      simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_zero, Multiset.prod_zero,
        mul_one] using hint
  · intro φ _
    refine integrable_finsetSum _ fun ψ _ ↦ ?_
    have hint := wigner_integrable_multiset_prod hn hA
      (α.edges1.map (Sym2.map φ) + β.edges1.map (Sym2.map ψ)) 0
    simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_zero, Multiset.prod_zero,
      mul_one] using hint

/-- **Mean zero for proper non-empty scalar diagrams** (`app-scalars.tex:12`). -/
theorem scalarDiagram_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α : ScalarDiagram}
    (hα : α.IsProper) (hne : α.numVerts ≠ 0) :
    ∫ ω, α.evalScalar (A ω) ∂P = 0 := by
  have hemp : ScalarDiagram.empty.IsProper :=
    ⟨rfl, Multiset.nodup_zero, fun _ h ↦ False.elim (Multiset.notMem_zero _ h)⟩
  have hnoiso : ¬ Nonempty (α.Iso ScalarDiagram.empty) := by
    rintro ⟨f⟩; exact hne f.numVerts_eq
  have h := scalarDiagram_orthogonal hn hA hα hemp hnoiso
  simpa only [ScalarDiagram.evalScalar_empty, mul_one] using h

/-- **Exact second moment of a proper scalar diagram** (`app-scalars.tex:13-18`):
$$\mathbb{E}[Z_\alpha^2] = |\mathrm{Aut}(\alpha)| \cdot
\frac{n(n-1)\cdots(n-|V(\alpha)|+1)}{n^{|E(\alpha)|}}\,.$$ -/
theorem scalarDiagram_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α : ScalarDiagram} (hα : α.IsProper) :
    ∫ ω, α.evalScalar (A ω) ^ 2 ∂P =
      (α.autCard : ℝ) * ((n.descFactorial α.numVerts : ℕ) : ℝ) / (n : ℝ) ^ α.edgeWeight := by
  have hsq_eq : (fun ω ↦ α.evalScalar (A ω) ^ 2) =
      fun ω ↦ α.evalScalar (A ω) * α.evalScalar (A ω) := funext fun _ ↦ sq _
  rw [hsq_eq]
  simp only [ScalarDiagram.evalScalar_eq]
  simp only [hα.1, Multiset.map_zero, Multiset.prod_zero, mul_one]
  have hsum : (fun ω ↦
      (∑ φ : Fin α.numVerts ↪ Fin n, (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod) *
      (∑ ψ : Fin α.numVerts ↪ Fin n, (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map ψ))).prod)) =
      fun ω ↦ ∑ φ : Fin α.numVerts ↪ Fin n, ∑ ψ : Fin α.numVerts ↪ Fin n,
        ((α.edges1.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
        ((α.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod := by
    funext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
    simp only [Multiset.map_map, Function.comp_apply]
  rw [hsum, integral_finsetSum]
  · have hinner : ∀ φ : Fin α.numVerts ↪ Fin n,
        ∫ ω, ∑ ψ : Fin α.numVerts ↪ Fin n,
          ((α.edges1.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
          ((α.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod ∂P =
        (α.autCard : ℝ) * ((n : ℝ)⁻¹) ^ α.edges1.card := by
      intro φ
      rw [integral_finsetSum]
      · have hterm : ∀ ψ : Fin α.numVerts ↪ Fin n,
            ∫ ω, ((α.edges1.map (Sym2.map φ)).map (sym2Entry (A ω))).prod *
              ((α.edges1.map (Sym2.map ψ)).map (sym2Entry (A ω))).prod ∂P =
            if α.edges1.map (Sym2.map φ) = α.edges1.map (Sym2.map ψ) then
              ((n : ℝ)⁻¹) ^ α.edges1.card
            else 0 := by
          intro ψ
          have hnd₁ : (α.edges1.map (Sym2.map φ)).Nodup :=
            (multiset_nodup_map_iff (Sym2.map.injective φ.injective) _).mpr hα.2.1
          have hnd₂ : (α.edges1.map (Sym2.map ψ)).Nodup :=
            (multiset_nodup_map_iff (Sym2.map.injective ψ.injective) _).mpr hα.2.1
          have hd₁ : ∀ e ∈ α.edges1.map (Sym2.map φ), ¬ e.IsDiag := by
            intro e he
            obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
            exact mt (sym2_isDiag_map_iff φ.injective).mp (hα.2.2 e₀ he₀)
          have hd₂ : ∀ e ∈ α.edges1.map (Sym2.map ψ), ¬ e.IsDiag := by
            intro e he
            obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
            exact mt (sym2_isDiag_map_iff ψ.injective).mp (hα.2.2 e₀ he₀)
          simpa [Multiset.card_map] using
            wigner_integral_proper_multiset_mul hn hA hnd₁ hnd₂ hd₁ hd₂
        rw [Finset.sum_congr rfl fun ψ _ ↦ hterm ψ, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 1
        norm_cast
        simp only [ScalarDiagram.autCard_eq]
        rw [← Finset.card_univ]
        refine Finset.card_nbij'
          (fun ψ ↦ if h : α.edges1.map (Sym2.map φ) = α.edges1.map (Sym2.map ψ) then
            scalarDiagramIsoOfEdgeMapEq hα hα φ ψ h
          else ScalarDiagram.Iso.refl α)
          (fun f ↦ f.toEquiv.symm.toEmbedding.trans φ)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun f _ ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            conv_rhs => rw [← f.map_edges1]
            rw [Multiset.map_map]
            refine Multiset.map_congr rfl fun e _ ↦ ?_
            induction e using Sym2.ind with | _ a b => simp)
          (fun ψ hψ ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
            dsimp only
            rw [dite_eq_left hψ]
            ext u
            exact congrArg Fin.val (scalarDiagramIsoOfEdgeMapEq_symm_apply hα hα φ ψ hψ u))
          (fun f _ ↦ by
            have hcond : α.edges1.map (Sym2.map φ) =
                α.edges1.map (Sym2.map (f.toEquiv.symm.toEmbedding.trans φ)) := by
              conv_rhs => rw [← f.map_edges1]
              rw [Multiset.map_map]
              refine Multiset.map_congr rfl fun e _ ↦ ?_
              induction e using Sym2.ind with | _ a b => simp
            dsimp only
            rw [dite_eq_left hcond]
            apply ScalarDiagram.Iso.ext; ext u
            have hto := scalarDiagramIsoOfEdgeMapEq_apply hα hα φ
              (f.toEquiv.symm.toEmbedding.trans φ) hcond u
            simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hto
            exact congrArg Fin.val (f.toEquiv.symm.injective
              (φ.injective hto |>.trans (f.toEquiv.symm_apply_apply u).symm)))
      · intro ψ _
        have hint := wigner_integrable_multiset_prod hn hA
          (α.edges1.map (Sym2.map φ) + α.edges1.map (Sym2.map ψ)) 0
        simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_zero, Multiset.prod_zero,
          mul_one] using hint
    rw [Finset.sum_congr rfl fun φ _ ↦ hinner φ, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have hwt : α.edgeWeight = α.edges1.card := by simp [ScalarDiagram.edgeWeight_eq, hα.1]
    rw [hwt, inv_pow, div_eq_mul_inv]
    ring
  · intro φ _
    refine integrable_finsetSum _ fun ψ _ ↦ ?_
    have hint := wigner_integrable_multiset_prod hn hA
      (α.edges1.map (Sym2.map φ) + α.edges1.map (Sym2.map ψ)) 0
    simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_zero, Multiset.prod_zero,
      mul_one] using hint

/-- Lifted orthogonality on unlabeled `ScalarFourierDiagram`s (`app-scalars.tex:11`). -/
theorem scalarFourierDiagram_orthogonal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α β : ScalarFourierDiagram}
    (hα : α.IsProper) (hβ : β.IsProper) (hne : α ≠ β) :
    ∫ ω, α.evalScalar (A ω) * β.evalScalar (A ω) ∂P = 0 := by
  induction α using Quotient.ind with
  | _ a =>
    induction β using Quotient.ind with
    | _ b =>
      refine scalarDiagram_orthogonal hn hA hα hβ ?_
      intro hiso; exact hne (Quotient.sound hiso)

/-- Lifted second moment on unlabeled `ScalarFourierDiagram`s (`app-scalars.tex:13-18`). -/
theorem scalarFourierDiagram_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) {α : ScalarFourierDiagram} (hα : α.IsProper) :
    ∫ ω, α.evalScalar (A ω) ^ 2 ∂P =
      (α.autCard : ℝ) * ((n.descFactorial α.numVerts : ℕ) : ℝ) / (n : ℝ) ^ α.edgeWeight := by
  induction α using Quotient.ind with
  | _ a => exact scalarDiagram_second_moment hn hA hα

end Papers.arxiv_2404_07881
