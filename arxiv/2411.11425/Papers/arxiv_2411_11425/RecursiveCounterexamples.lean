module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Papers.arxiv_2411_11425.RecursiveCharacterization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexamples to the Literal Theorem 4.5 Characterization

Formalization of two explicit counterexamples showing why both repairs in
`Papers.arxiv_2411_11425.exists_isTwoSidedMarkov_and_symmetric_iff` are strictly necessary for
Theorem 4.5 (`\label{thm:characterization_two-sided_symmetric}`, `main.tex`, lines 897–1024) of
Frank Redig and Berend van Tol, *"Non-equilibrium steady states with a spatial Markov structure"*
(`arXiv:2411.11425v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_11425.nonExtendableOneSite`: a symmetric, full-support `IsOneSiteDensity`
  exhibiting the quantifier-order gap in `main.tex:907`—for every subinterval `(z₁, z₂)` and every
  pair `a, b ∈ (z₁, z₂)` (`a ≠ b`), there exists a local continuous symmetric positive kernel `g`
  generating `nonExtendableOneSite a b`
  (`forall_local_continuous_symmetric_kernel_nonExtendableOneSite`), yet no two-sided Markov
  family extends `nonExtendableOneSite` (`not_exists_isTwoSidedMarkov_nonExtendableOneSite`).
* `Papers.arxiv_2411_11425.singularPairKernel`, `Papers.arxiv_2411_11425.singularPairOneSite`:
  a single global jointly measurable, symmetric, strictly positive kernel generating a symmetric,
  full-support `IsOneSiteDensity` (`isOneSiteDensity_singularPairOneSite`) that fails two-site
  simplex integrability (`not_integrableOn_simplexKernelProd_two_singularPairKernel`) and hence
  admits no two-sided Markov extension (`not_exists_isTwoSidedMarkov_singularPairOneSite`).

## Source correspondence & notes

* Section 4, Theorem 4.5 (`\label{thm:characterization_two-sided_symmetric}`, `arXiv:2411.11425v1`,
  `main.tex`, lines 897–1024): `Papers.arxiv_2411_11425.nonExtendableOneSite`,
  `Papers.arxiv_2411_11425.forall_local_continuous_symmetric_kernel_nonExtendableOneSite`,
  `Papers.arxiv_2411_11425.not_exists_isTwoSidedMarkov_nonExtendableOneSite`,
  `Papers.arxiv_2411_11425.singularPairKernel`,
  `Papers.arxiv_2411_11425.singularPairOneSite`,
  `Papers.arxiv_2411_11425.not_integrableOn_simplexKernelProd_two_singularPairKernel`,
  `Papers.arxiv_2411_11425.not_exists_isTwoSidedMarkov_singularPairOneSite`.
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory
open scoped ENNReal

/-! ### Part 1: Quantifier-order counterexample (`nonExtendableOneSite`) -/

/-- One-site density illustrating the quantifier-order gap in Theorem 4.5 (`main.tex:907`):
on `Set.uIoo a b`, it is proportional to `1 + |b - a| * (x - min a b) * (max a b - x)`. -/
noncomputable def nonExtendableOneSite (a b x : ℝ) : ℝ :=
  (Set.uIoo a b).indicator (fun t ↦
    (|b - a| + |b - a| ^ 4 / 6)⁻¹ * (1 + |b - a| * (t - min a b) * (max a b - t))) x

theorem nonExtendableOneSite_def (a b x : ℝ) :
    nonExtendableOneSite a b x = (Set.uIoo a b).indicator (fun t ↦
      (|b - a| + |b - a| ^ 4 / 6)⁻¹ * (1 + |b - a| * (t - min a b) * (max a b - t))) x := by
  rfl

/-- Evaluation of `nonExtendableOneSite a b x` for `x ∈ Set.uIoo a b`. -/
theorem nonExtendableOneSite_of_mem {a b x : ℝ} (hx : x ∈ Set.uIoo a b) :
    nonExtendableOneSite a b x =
      (|b - a| + |b - a| ^ 4 / 6)⁻¹ * (1 + |b - a| * (x - min a b) * (max a b - x)) := by
  rw [nonExtendableOneSite_def, Set.indicator_of_mem hx]

/-- Vanishing of `nonExtendableOneSite a b x` outside `Set.uIoo a b`. -/
@[simp]
theorem nonExtendableOneSite_of_notMem {a b x : ℝ} (hx : x ∉ Set.uIoo a b) :
    nonExtendableOneSite a b x = 0 := by
  rw [nonExtendableOneSite_def, Set.indicator_of_notMem hx]

/-- Boundary-reversal symmetry of `nonExtendableOneSite`. -/
theorem nonExtendableOneSite_symm (a b x : ℝ) :
    nonExtendableOneSite a b x = nonExtendableOneSite b a x := by
  simp only [nonExtendableOneSite_def, Set.uIoo_comm a b, abs_sub_comm b a, min_comm a b,
    max_comm a b]

private lemma max_sub_min_eq_abs' (a b : ℝ) : max a b - min a b = |b - a| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring

private lemma uIoo_mul_eq_abs_mul_abs {a b x : ℝ} (hab : a ≠ b) (hx : x ∈ Set.uIoo a b) :
    (x - min a b) * (max a b - x) = |b - x| * |x - a| := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [Set.uIoo_of_lt h] at hx
    rw [min_eq_left h.le, max_eq_right h.le, abs_of_pos (sub_pos.mpr hx.2),
      abs_of_pos (sub_pos.mpr hx.1)]; ring
  · rw [Set.uIoo_of_gt h] at hx
    rw [min_eq_right h.le, max_eq_left h.le, abs_of_neg (sub_neg.mpr hx.1),
      abs_of_neg (sub_neg.mpr hx.2)]; ring

private lemma setIntegral_uIoo_nonExtendable_poly {a b : ℝ} (hab : a ≠ b) :
    ∫ x in Set.uIoo a b, (1 + |b - a| * (x - min a b) * (max a b - x)) =
      |b - a| + |b - a| ^ 4 / 6 := by
  have hcont : Continuous fun x : ℝ ↦ |b - a| * (x - min a b) * (max a b - x) := by fun_prop
  have hvol_lt : volume (Set.uIoo a b) < ⊤ := by
    rw [Set.uIoo, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.uIoo a b) volume :=
    integrableOn_const hvol_lt.ne
  have hint2 : IntegrableOn (fun x : ℝ ↦ |b - a| * (x - min a b) * (max a b - x))
      (Set.uIoo a b) volume :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hconst : ∫ _ in Set.uIoo a b, (1 : ℝ) = |b - a| := by
    simp only [Set.uIoo, setIntegral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max),
      max_sub_min_eq_abs']
  have hms : MeasurableSet (Set.uIoo a b) := measurableSet_Ioo
  have hpoly : ∫ x in Set.uIoo a b, |b - a| * (x - min a b) * (max a b - x) = |b - a| ^ 4 / 6 := by
    have hcongr : Set.EqOn (fun x ↦ |b - a| * (x - min a b) * (max a b - x))
        (fun x ↦ |b - a| * (|b - x| ^ ((2 : ℝ) - 1) * |x - a| ^ ((2 : ℝ) - 1))) (Set.uIoo a b) :=
      fun x hx ↦ by
        simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_assoc]
        exact congrArg (|b - a| * ·) (uIoo_mul_eq_abs_mul_abs hab hx)
    rw [setIntegral_congr_fun hms hcongr, integral_const_mul,
      setIntegral_uIoo_abs_sub_rpow_mul_abs_sub_rpow (by norm_num) (by norm_num) hab,
      show (2 : ℝ) + 2 - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      show ((1 : ℕ) : ℝ) + 1 + (((1 : ℕ) : ℝ) + 1) = ((3 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]; ring
  rw [integral_add hint1 hint2, hconst, hpoly]

/-- Exact support `Set.uIoo a b` for `nonExtendableOneSite a b` when `a, b > 0` are distinct. -/
theorem support_nonExtendableOneSite {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) (hab : a ≠ b) :
    Function.support (nonExtendableOneSite a b) = Set.uIoo a b := by
  ext x; rw [Function.mem_support]; by_cases hx : x ∈ Set.uIoo a b
  · rw [nonExtendableOneSite_of_mem hx]
    have hL : 0 < |b - a| := abs_sub_pos.mpr hab.symm
    have hx1 : 0 < x - min a b := sub_pos.mpr hx.1
    have hx2 : 0 < max a b - x := sub_pos.mpr hx.2
    exact iff_of_true (mul_pos (inv_pos.mpr (by positivity)) (by positivity)).ne' hx
  · simp [hx]

/-- `nonExtendableOneSite` is a valid `IsOneSiteDensity` kernel. -/
theorem isOneSiteDensity_nonExtendableOneSite : IsOneSiteDensity nonExtendableOneSite := by
  rw [isOneSiteDensity_iff]; refine ⟨?_, fun {a b} _ _ hab ↦ ⟨?_, fun _ hx ↦ ?_, ?_, ?_⟩⟩
  · have heq : (fun p : ℝ × ℝ × ℝ ↦ nonExtendableOneSite p.1 p.2.1 p.2.2) =
        {p : ℝ × ℝ × ℝ | p.2.2 ∈ Set.uIoo p.1 p.2.1}.indicator (fun p ↦
          (|p.2.1 - p.1| + |p.2.1 - p.1| ^ 4 / 6)⁻¹ *
            (1 + |p.2.1 - p.1| * (p.2.2 - min p.1 p.2.1) * (max p.1 p.2.1 - p.2.2))) := by
      ext p; by_cases hp : p.2.2 ∈ Set.uIoo p.1 p.2.1
      · have hp' : p ∈ {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.uIoo q.1 q.2.1} := hp
        rw [nonExtendableOneSite_of_mem hp, Set.indicator_of_mem hp']
      · have hp' : p ∉ {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.uIoo q.1 q.2.1} := hp
        rw [nonExtendableOneSite_of_notMem hp, Set.indicator_of_notMem hp']
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∈ Set.uIoo p.1 p.2.1} :=
      (isOpen_lt (continuous_fst.min continuous_snd.fst) continuous_snd.snd).inter
        (isOpen_lt continuous_snd.snd (continuous_fst.max continuous_snd.fst))
    have hZ : Measurable (fun p : ℝ × ℝ × ℝ ↦ (|p.2.1 - p.1| + |p.2.1 - p.1| ^ 4 / 6)⁻¹) :=
      ((continuous_snd.fst.sub continuous_fst).abs.measurable.add
        (((continuous_snd.fst.sub continuous_fst).abs.measurable.pow_const 4).div_const 6)).inv
    have hP : Measurable (fun p : ℝ × ℝ × ℝ ↦
        1 + |p.2.1 - p.1| * (p.2.2 - min p.1 p.2.1) * (max p.1 p.2.1 - p.2.2)) := by
      fun_prop
    rw [heq]; exact (hZ.mul hP).indicator hopen.measurableSet
  · intro x; by_cases hx : x ∈ Set.uIoo a b
    · rw [nonExtendableOneSite_of_mem hx]
      have hx1 : 0 ≤ x - min a b := sub_nonneg.mpr hx.1.le
      have hx2 : 0 ≤ max a b - x := sub_nonneg.mpr hx.2.le
      positivity
    · rw [nonExtendableOneSite_of_notMem hx]
  · exact nonExtendableOneSite_of_notMem hx
  · have hcont : Continuous (fun t : ℝ ↦
        (|b - a| + |b - a| ^ 4 / 6)⁻¹ * (1 + |b - a| * (t - min a b) * (max a b - t))) := by
      fun_prop
    rw [show nonExtendableOneSite a b = (Set.uIoo a b).indicator (fun t ↦
        (|b - a| + |b - a| ^ 4 / 6)⁻¹ * (1 + |b - a| * (t - min a b) * (max a b - t))) from rfl]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      ((hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
  · have hms : MeasurableSet (Set.uIoo a b) := measurableSet_Ioo
    rw [show nonExtendableOneSite a b = (Set.uIoo a b).indicator (fun t ↦
        (|b - a| + |b - a| ^ 4 / 6)⁻¹ * (1 + |b - a| * (t - min a b) * (max a b - t))) from rfl,
      integral_indicator hms, integral_const_mul, setIntegral_uIoo_nonExtendable_poly hab]
    have hL : 0 < |b - a| := abs_sub_pos.mpr hab.symm
    exact inv_mul_cancel₀ (by positivity)

private def nonExtendableLocalKernel (a b u v : ℝ) : ℝ :=
  1 + |b - a| * max 0 ((min u v - min a b) * (max a b - min u v))

private lemma nonExtendableLocalKernel_mul_eq {a b y : ℝ} (hy : y ∈ Set.uIoo a b) :
    nonExtendableLocalKernel a b b y * nonExtendableLocalKernel a b y a =
      1 + |b - a| * (y - min a b) * (max a b - y) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [Set.uIoo_of_lt h] at hy
    have hm1 : min b y = y := min_eq_right hy.2.le
    have hm2 : min y a = a := min_eq_right hy.1.le
    have hp : 0 ≤ (y - a) * (b - y) := mul_nonneg (sub_pos.mpr hy.1).le (sub_pos.mpr hy.2).le
    dsimp only [nonExtendableLocalKernel]
    rw [min_eq_left h.le, max_eq_right h.le, hm1, hm2, max_eq_right hp, sub_self, zero_mul,
      max_self]
    ring
  · simp at hy
  · rw [Set.uIoo_of_gt h] at hy
    have hm1 : min b y = b := min_eq_left hy.1.le
    have hm2 : min y a = y := min_eq_left hy.2.le
    have hp : 0 ≤ (y - b) * (a - y) := mul_nonneg (sub_pos.mpr hy.1).le (sub_pos.mpr hy.2).le
    dsimp only [nonExtendableLocalKernel]
    rw [min_eq_right h.le, max_eq_left h.le, hm1, hm2, sub_self, zero_mul, max_self,
      max_eq_right hp]
    ring

/-- For every subinterval `(z₁, z₂)` and every distinct pair `a, b ∈ (z₁, z₂)`, there exists a
locally chosen continuous, symmetric, strictly positive kernel `g` generating
`nonExtendableOneSite a b`. -/
theorem forall_local_continuous_symmetric_kernel_nonExtendableOneSite :
    ∀ {z₁ z₂ : ℝ}, 0 < z₁ → z₁ < z₂ → ∀ {a b : ℝ},
      a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b →
      ∃ g : ℝ → ℝ → ℝ,
        Continuous (Function.uncurry g) ∧
        (∀ u v, g u v = g v u) ∧
        (∀ u v, 0 < g u v) ∧
        ∀ x, nonExtendableOneSite a b x = (Set.uIoo a b).indicator
          (fun y ↦ (∫ t in Set.uIoo a b, g b t * g t a)⁻¹ * g b y * g y a) x := by
  intro z₁ z₂ _ _ a b _ _ hab
  refine ⟨nonExtendableLocalKernel a b, ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun x ↦ ?_⟩
  · change Continuous fun p : ℝ × ℝ ↦
      1 + |b - a| * max 0 ((min p.1 p.2 - min a b) * (max a b - min p.1 p.2))
    fun_prop
  · dsimp only [nonExtendableLocalKernel]; rw [min_comm u v]
  · dsimp only [nonExtendableLocalKernel]
    have h1 : 0 ≤ |b - a| := abs_nonneg _
    have h2 : 0 ≤ max 0 ((min u v - min a b) * (max a b - min u v)) := le_max_left _ _
    linarith [mul_nonneg h1 h2]
  · have hms : MeasurableSet (Set.uIoo a b) := measurableSet_Ioo
    have hint_eq : ∫ t in Set.uIoo a b,
        nonExtendableLocalKernel a b b t * nonExtendableLocalKernel a b t a =
        |b - a| + |b - a| ^ 4 / 6 := by
      rw [setIntegral_congr_fun hms fun y hy ↦ nonExtendableLocalKernel_mul_eq hy,
        setIntegral_uIoo_nonExtendable_poly hab]
    by_cases hx : x ∈ Set.uIoo a b
    · rw [nonExtendableOneSite_of_mem hx, Set.indicator_of_mem hx, hint_eq,
        mul_assoc (_⁻¹), nonExtendableLocalKernel_mul_eq hx]
    · rw [nonExtendableOneSite_of_notMem hx, Set.indicator_of_notMem hx]

/-- Even with `Measurable` and all-order `orderedSimplex` integrability included,
`nonExtendableOneSite` satisfies the quantifier-swapped local generating condition on every
subinterval `(z₁, z₂)` and every distinct pair `a, b ∈ (z₁, z₂)`. -/
theorem forall_local_integrable_symmetric_kernel_nonExtendableOneSite :
    ∀ {z₁ z₂ : ℝ}, 0 < z₁ → z₁ < z₂ → ∀ {a b : ℝ},
      a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b →
      ∃ g : ℝ → ℝ → ℝ,
        Measurable (Function.uncurry g) ∧
        (∀ u v, g u v = g v u) ∧
        (∀ u v, 0 < g u v) ∧
        (∀ n, 1 ≤ n → ∀ {u v : ℝ}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → u ≠ v →
          IntegrableOn (simplexKernelProd g n u v) (orderedSimplex n u v) volume) ∧
        ∀ x, nonExtendableOneSite a b x = (Set.uIoo a b).indicator
          (fun y ↦ (∫ t in Set.uIoo a b, g b t * g t a)⁻¹ * g b y * g y a) x := by
  intro z₁ z₂ hz₁ hz a b ha hb hab
  obtain ⟨g, hg_cont, hg_sym, hg_pos, hg_fac⟩ :=
    forall_local_continuous_symmetric_kernel_nonExtendableOneSite hz₁ hz ha hb hab
  refine ⟨g, hg_cont.measurable, hg_sym, hg_pos, fun n _ u v hu hv _ ↦ ?_, hg_fac⟩
  exact continuousOn_pos_integrableOn_simplexKernelProd hg_cont.measurable
    hg_cont.continuousOn n (lt_trans hz₁ hu.1) (lt_trans hz₁ hv.1)

/-- No two-sided spatial Markov family `Λ` has `nonExtendableOneSite` as its single-site density:
the cross-ratio at `(a₁, a₂, b₁, b₂, x, y) = (1, 2, 5, 7, 3, 4)` rules out a single generating
kernel `g` on `(1 / 2, 8)`. -/
theorem not_exists_isTwoSidedMarkov_nonExtendableOneSite :
    ¬ ∃ Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ,
      IsTwoSidedMarkov Λ ∧
        ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ x,
          Λ 1 a b (fun _ ↦ x) = nonExtendableOneSite a b x :=
  by
  rintro ⟨Λ, hM, hΛ1⟩
  have hSym : IsSymmetricFamily Λ := hM.isSymmetricFamily_of_one fun {a b} ha hb hab x _ ↦ by
    rw [hΛ1 ha hb hab x, nonExtendableOneSite_symm, hΛ1 hb ha hab.symm x]
  obtain ⟨g, _, _, _, _, hg1⟩ :=
    (exists_isTwoSidedMarkov_and_symmetric_iff isOneSiteDensity_nonExtendableOneSite).mp
      ⟨Λ, hM, hSym, hΛ1⟩ (z₁ := 1 / 2) (z₂ := 8) (by norm_num) (by norm_num)
  let Z : ℝ → ℝ → ℝ := fun a b ↦ (|b - a| + |b - a| ^ 4 / 6)⁻¹
  let P : ℝ → ℝ → ℝ → ℝ := fun a b t ↦ 1 + |b - a| * (t - min a b) * (max a b - t)
  let F : ℝ → ℝ → ℝ := fun a b ↦ (∫ t in Set.uIoo a b, g b t * g t a)⁻¹
  have hrel : ∀ {a b t : ℝ}, a ∈ Set.Ioo (1 / 2 : ℝ) 8 → b ∈ Set.Ioo (1 / 2 : ℝ) 8 →
      a < b → t ∈ Set.Ioo a b → Z a b * P a b t = F a b * g b t * g t a := by
    intro a b t ha hb hab ht
    have ht_u : t ∈ Set.uIoo a b := by rw [Set.uIoo_of_lt hab]; exact ht
    have h := hg1 ha hb hab.ne t
    rw [nonExtendableOneSite_of_mem ht_u, Set.indicator_of_mem ht_u] at h
    exact h
  have e153 := hrel (by norm_num) (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) ∈ Set.Ioo 1 5)
  have e154 := hrel (by norm_num) (by norm_num) (by norm_num) (by norm_num : (4 : ℝ) ∈ Set.Ioo 1 5)
  have e273 := hrel (by norm_num) (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) ∈ Set.Ioo 2 7)
  have e274 := hrel (by norm_num) (by norm_num) (by norm_num) (by norm_num : (4 : ℝ) ∈ Set.Ioo 2 7)
  have e173 := hrel (by norm_num) (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) ∈ Set.Ioo 1 7)
  have e174 := hrel (by norm_num) (by norm_num) (by norm_num) (by norm_num : (4 : ℝ) ∈ Set.Ioo 1 7)
  have e253 := hrel (by norm_num) (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) ∈ Set.Ioo 2 5)
  have e254 := hrel (by norm_num) (by norm_num) (by norm_num) (by norm_num : (4 : ℝ) ∈ Set.Ioo 2 5)
  have hprod : (Z 1 5 * P 1 5 3) * (Z 2 7 * P 2 7 3) * (Z 1 7 * P 1 7 4) * (Z 2 5 * P 2 5 4) =
      (Z 1 5 * P 1 5 4) * (Z 2 7 * P 2 7 4) * (Z 1 7 * P 1 7 3) * (Z 2 5 * P 2 5 3) := by
    rw [e153, e273, e174, e254, e154, e274, e173, e253]; ring
  have hZ_ne : Z 1 5 * Z 2 7 * Z 1 7 * Z 2 5 ≠ 0 := by dsimp [Z]; norm_num
  have hP_eq : P 1 5 3 * P 2 7 3 * P 1 7 4 * P 2 5 4 =
      P 1 5 4 * P 2 7 4 * P 1 7 3 * P 2 5 3 := by
    apply mul_left_cancel₀ hZ_ne; linear_combination hprod
  dsimp [P] at hP_eq; norm_num at hP_eq

/-! ### Part 2: Higher-order non-integrability counterexample (`singularPairKernel`) -/

/-- Global symmetric strictly positive generating kernel with a logarithmic-type singularity at
`(1, 1)` along the diagonal, yielding a finite `1`-site integral for every `a ≠ b` while failing
`2`-simplex integrability on `orderedSimplex 2 (1 / 2) 2`. -/
noncomputable def singularPairKernel (u v : ℝ) : ℝ :=
  if u = 1 ∨ v = 1 then 1 else (|u - 1| + |v - 1|) ^ (-2 : ℝ)

theorem singularPairKernel_def (u v : ℝ) :
    singularPairKernel u v = if u = 1 ∨ v = 1 then 1 else (|u - 1| + |v - 1|) ^ (-2 : ℝ) := by
  rfl

/-- Joint measurability of `singularPairKernel` on `ℝ × ℝ`. -/
theorem measurable_singularPairKernel : Measurable (Function.uncurry singularPairKernel) := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 = 1 ∨ p.2 = 1} :=
    ((measurableSet_singleton 1).preimage measurable_fst).union
      ((measurableSet_singleton 1).preimage measurable_snd)
  have hpow : Measurable (fun p : ℝ × ℝ ↦ (|p.1 - 1| + |p.2 - 1|) ^ (-2 : ℝ)) :=
    ((continuous_fst.sub continuous_const).abs.add
      (continuous_snd.sub continuous_const).abs).measurable.pow_const (-2 : ℝ)
  exact Measurable.ite hset measurable_const hpow

/-- Symmetry of `singularPairKernel`. -/
theorem singularPairKernel_symm (u v : ℝ) : singularPairKernel u v = singularPairKernel v u := by
  simp only [singularPairKernel_def, or_comm, add_comm]

/-- Strict positivity of `singularPairKernel`. -/
theorem singularPairKernel_pos (u v : ℝ) : 0 < singularPairKernel u v := by
  rw [singularPairKernel_def]; split_ifs with h
  · exact zero_lt_one
  · push Not at h
    exact Real.rpow_pos_of_pos (add_pos (abs_sub_pos.mpr h.1) (abs_sub_pos.mpr h.2)) (-2 : ℝ)

private lemma singularPairKernel_le (b y : ℝ) :
    singularPairKernel b y ≤ max 1 (|b - 1| ^ (-2 : ℝ)) := by
  rw [singularPairKernel_def]; split_ifs with h
  · exact le_max_left _ _
  · push Not at h
    have hb : 0 < |b - 1| := abs_sub_pos.mpr h.1
    have hle : |b - 1| ≤ |b - 1| + |y - 1| := le_add_of_nonneg_right (abs_nonneg _)
    have hrpow : (|b - 1| + |y - 1|) ^ (-2 : ℝ) ≤ |b - 1| ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by linarith [abs_nonneg (y - 1)]), Real.rpow_neg hb.le]
      refine inv_anti₀ (by positivity) ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      exact pow_le_pow_left₀ hb.le hle 2
    exact hrpow.trans (le_max_right _ _)

/-- For every distinct pair `a ≠ b`, the `1`-site normalizing integrand
`y ↦ singularPairKernel b y * singularPairKernel y a` is integrable on `Set.uIoo a b`. -/
theorem integrableOn_singularPairKernel_one {a b : ℝ} (_hab : a ≠ b) :
    IntegrableOn (fun y ↦ singularPairKernel b y * singularPairKernel y a)
      (Set.uIoo a b) volume := by
  let Mb : ℝ := max 1 (|b - 1| ^ (-2 : ℝ))
  let Ma : ℝ := max 1 (|a - 1| ^ (-2 : ℝ))
  have hmeas : Measurable (fun y ↦ singularPairKernel b y * singularPairKernel y a) :=
    (measurable_singularPairKernel.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_singularPairKernel.comp (measurable_id.prodMk measurable_const))
  have hvol : volume (Set.uIoo a b) < ⊤ := by
    rw [Set.uIoo, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hvol hmeas.aestronglyMeasurable (Mb * Ma) ?_
  filter_upwards with y
  have hpos := mul_pos (singularPairKernel_pos b y) (singularPairKernel_pos y a)
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  have h1 : singularPairKernel b y ≤ Mb := singularPairKernel_le b y
  have h2 : singularPairKernel y a ≤ Ma := by
    rw [singularPairKernel_symm]; exact singularPairKernel_le a y
  exact mul_le_mul h1 h2 (singularPairKernel_pos y a).le (by positivity)

/-- One-site density generated by `singularPairKernel` via single-site normalization on
`Set.uIoo a b`. -/
noncomputable def singularPairOneSite (a b x : ℝ) : ℝ :=
  (Set.uIoo a b).indicator (fun t ↦
    (∫ y in Set.uIoo a b, singularPairKernel b y * singularPairKernel y a)⁻¹ *
      singularPairKernel b t * singularPairKernel t a) x

theorem singularPairOneSite_def (a b x : ℝ) :
    singularPairOneSite a b x = (Set.uIoo a b).indicator (fun t ↦
      (∫ y in Set.uIoo a b, singularPairKernel b y * singularPairKernel y a)⁻¹ *
        singularPairKernel b t * singularPairKernel t a) x := by
  rfl

/-- Evaluation of `singularPairOneSite a b x` for `x ∈ Set.uIoo a b`. -/
theorem singularPairOneSite_of_mem {a b x : ℝ} (hx : x ∈ Set.uIoo a b) :
    singularPairOneSite a b x =
      (∫ y in Set.uIoo a b, singularPairKernel b y * singularPairKernel y a)⁻¹ *
        singularPairKernel b x * singularPairKernel x a := by
  rw [singularPairOneSite_def, Set.indicator_of_mem hx]

/-- Vanishing of `singularPairOneSite a b x` outside `Set.uIoo a b`. -/
@[simp]
theorem singularPairOneSite_of_notMem {a b x : ℝ} (hx : x ∉ Set.uIoo a b) :
    singularPairOneSite a b x = 0 := by
  rw [singularPairOneSite_def, Set.indicator_of_notMem hx]

/-- Boundary-reversal symmetry of `singularPairOneSite`. -/
theorem singularPairOneSite_symm (a b x : ℝ) :
    singularPairOneSite a b x = singularPairOneSite b a x := by
  have hms : MeasurableSet (Set.uIoo b a) := measurableSet_Ioo
  have hint : (∫ y in Set.uIoo a b, singularPairKernel b y * singularPairKernel y a) =
      ∫ y in Set.uIoo b a, singularPairKernel a y * singularPairKernel y b := by
    rw [Set.uIoo_comm a b]
    refine setIntegral_congr_fun hms fun y _ ↦ ?_
    rw [mul_comm, singularPairKernel_symm y a, singularPairKernel_symm b y]
  rw [singularPairOneSite_def, singularPairOneSite_def, hint, Set.uIoo_comm a b]
  by_cases hx : x ∈ Set.uIoo b a
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_assoc, mul_assoc,
      mul_comm (singularPairKernel b x), singularPairKernel_symm b x, singularPairKernel_symm x a]
  · simp [Set.indicator_of_notMem hx]

private lemma integral_singularPairKernel_one_pos {a b : ℝ} (hab : a ≠ b) :
    0 < ∫ y in Set.uIoo a b, singularPairKernel b y * singularPairKernel y a := by
  have hms : MeasurableSet (Set.uIoo a b) := measurableSet_Ioo
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hms fun y _ ↦
      (mul_pos (singularPairKernel_pos b y) (singularPairKernel_pos y a)).le)
    (integrableOn_singularPairKernel_one hab)]
  have hsupp : Function.support (fun y ↦ singularPairKernel b y * singularPairKernel y a) ∩
      Set.uIoo a b = Set.uIoo a b := by
    ext y
    simp [(singularPairKernel_pos b y).ne', (singularPairKernel_pos y a).ne']
  rw [hsupp, Set.uIoo, Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
  exact min_lt_max.mpr hab

/-- Exact support `Set.uIoo a b` for `singularPairOneSite a b` when `a, b > 0` are distinct. -/
theorem support_singularPairOneSite {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) (hab : a ≠ b) :
    Function.support (singularPairOneSite a b) = Set.uIoo a b := by
  ext x; rw [Function.mem_support]; by_cases hx : x ∈ Set.uIoo a b
  · rw [singularPairOneSite_of_mem hx]
    have hint := integral_singularPairKernel_one_pos hab
    exact iff_of_true (mul_pos (mul_pos (inv_pos.mpr hint) (singularPairKernel_pos b x))
      (singularPairKernel_pos x a)).ne' hx
  · simp [hx]

/-- `singularPairOneSite` is a valid `IsOneSiteDensity` kernel. -/
theorem isOneSiteDensity_singularPairOneSite : IsOneSiteDensity singularPairOneSite := by
  rw [isOneSiteDensity_iff]; refine ⟨?_, fun {a b} _ _ hab ↦ ⟨?_, fun _ hx ↦ ?_, ?_, ?_⟩⟩
  · have hm_prod : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        (Set.uIoo q.1.1 q.1.2).indicator
          (fun y ↦ singularPairKernel q.1.2 y * singularPairKernel y q.1.1) q.2) := by
      have hind : (fun q : (ℝ × ℝ) × ℝ ↦ (Set.uIoo q.1.1 q.1.2).indicator
            (fun y ↦ singularPairKernel q.1.2 y * singularPairKernel y q.1.1) q.2) =
          {q : (ℝ × ℝ) × ℝ | q.2 ∈ Set.uIoo q.1.1 q.1.2}.indicator
            (fun q ↦ singularPairKernel q.1.2 q.2 * singularPairKernel q.2 q.1.1) := by
        ext q; by_cases hq : q.2 ∈ Set.uIoo q.1.1 q.1.2
        · have hq' : q ∈ {q : (ℝ × ℝ) × ℝ | q.2 ∈ Set.uIoo q.1.1 q.1.2} := hq
          rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq']
        · have hq' : q ∉ {q : (ℝ × ℝ) × ℝ | q.2 ∈ Set.uIoo q.1.1 q.1.2} := hq
          rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
      have hopen : IsOpen {q : (ℝ × ℝ) × ℝ | q.2 ∈ Set.uIoo q.1.1 q.1.2} :=
        (isOpen_lt (continuous_fst.fst.min continuous_fst.snd) continuous_snd).inter
          (isOpen_lt continuous_snd (continuous_fst.fst.max continuous_fst.snd))
      have hm_in : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
          singularPairKernel q.1.2 q.2 * singularPairKernel q.2 q.1.1) :=
        (measurable_singularPairKernel.comp (measurable_fst.snd.prodMk measurable_snd)).mul
          (measurable_singularPairKernel.comp (measurable_snd.prodMk measurable_fst.fst))
      rw [hind]; exact hm_in.indicator hopen.measurableSet
    have hm_int : Measurable (fun p : ℝ × ℝ ↦
        ∫ y in Set.uIoo p.1 p.2, singularPairKernel p.2 y * singularPairKernel y p.1) := by
      have heq_int : (fun p : ℝ × ℝ ↦ ∫ y : ℝ, (Set.uIoo p.1 p.2).indicator
            (fun y ↦ singularPairKernel p.2 y * singularPairKernel y p.1) y) =
          fun p : ℝ × ℝ ↦ ∫ y in Set.uIoo p.1 p.2,
            singularPairKernel p.2 y * singularPairKernel y p.1 := by
        ext p; exact integral_indicator measurableSet_Ioo
      exact heq_int ▸ hm_prod.stronglyMeasurable.integral_prod_right'.measurable
    have heq : (fun p : ℝ × ℝ × ℝ ↦ singularPairOneSite p.1 p.2.1 p.2.2) =
        {p : ℝ × ℝ × ℝ | p.2.2 ∈ Set.uIoo p.1 p.2.1}.indicator (fun p ↦
          (∫ y in Set.uIoo p.1 p.2.1, singularPairKernel p.2.1 y * singularPairKernel y p.1)⁻¹ *
            singularPairKernel p.2.1 p.2.2 * singularPairKernel p.2.2 p.1) := by
      ext p; by_cases hp : p.2.2 ∈ Set.uIoo p.1 p.2.1
      · have hp' : p ∈ {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.uIoo q.1 q.2.1} := hp
        rw [singularPairOneSite_of_mem hp, Set.indicator_of_mem hp']
      · have hp' : p ∉ {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.uIoo q.1 q.2.1} := hp
        rw [singularPairOneSite_of_notMem hp, Set.indicator_of_notMem hp']
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∈ Set.uIoo p.1 p.2.1} :=
      (isOpen_lt (continuous_fst.min continuous_snd.fst) continuous_snd.snd).inter
        (isOpen_lt continuous_snd.snd (continuous_fst.max continuous_snd.fst))
    have hm_in : Measurable (fun p : ℝ × ℝ × ℝ ↦
        (∫ y in Set.uIoo p.1 p.2.1, singularPairKernel p.2.1 y * singularPairKernel y p.1)⁻¹ *
          singularPairKernel p.2.1 p.2.2 * singularPairKernel p.2.2 p.1) :=
      (((hm_int.comp (measurable_fst.prodMk measurable_snd.fst)).inv).mul
        (measurable_singularPairKernel.comp (measurable_snd.fst.prodMk measurable_snd.snd))).mul
        (measurable_singularPairKernel.comp (measurable_snd.snd.prodMk measurable_fst))
    rw [heq]; exact hm_in.indicator hopen.measurableSet
  · intro x; by_cases hx : x ∈ Set.uIoo a b
    · rw [singularPairOneSite_of_mem hx]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (integral_singularPairKernel_one_pos hab).le)
        (singularPairKernel_pos b x).le) (singularPairKernel_pos x a).le
    · rw [singularPairOneSite_of_notMem hx]
  · exact singularPairOneSite_of_notMem hx
  · have hfun : singularPairOneSite a b = (Set.uIoo a b).indicator (fun t ↦
        (∫ y in Set.uIoo a b, singularPairKernel b y * singularPairKernel y a)⁻¹ *
          (singularPairKernel b t * singularPairKernel t a)) := by
      ext x; by_cases hx : x ∈ Set.uIoo a b
      · rw [singularPairOneSite_of_mem hx, Set.indicator_of_mem hx, mul_assoc]
      · rw [singularPairOneSite_of_notMem hx, Set.indicator_of_notMem hx]
    rw [hfun]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      ((integrableOn_singularPairKernel_one hab).const_mul _)
  · have hms : MeasurableSet (Set.uIoo a b) := measurableSet_Ioo
    have hfun : singularPairOneSite a b = (Set.uIoo a b).indicator (fun t ↦
        (∫ y in Set.uIoo a b, singularPairKernel b y * singularPairKernel y a)⁻¹ *
          (singularPairKernel b t * singularPairKernel t a)) := by
      ext x; by_cases hx : x ∈ Set.uIoo a b
      · rw [singularPairOneSite_of_mem hx, Set.indicator_of_mem hx, mul_assoc]
      · rw [singularPairOneSite_of_notMem hx, Set.indicator_of_notMem hx]
    rw [hfun, integral_indicator hms, integral_const_mul,
      inv_mul_cancel₀ (integral_singularPairKernel_one_pos hab).ne']

private lemma simplexKernelProd_two_eq (g : ℝ → ℝ → ℝ) (a b : ℝ) (θ : Fin 2 → ℝ) :
    simplexKernelProd g 2 a b θ = g a (θ 0) * g (θ 0) (θ 1) * g (θ 1) b := by
  rw [simplexKernelProd_def, Fin.prod_univ_three]
  rw [show (0 : Fin 3).castSucc = 0 from rfl,
    show (0 : Fin 3).succ = (0 : Fin 2).castSucc.succ from rfl,
    show (1 : Fin 3).castSucc = (0 : Fin 2).castSucc.succ from rfl,
    show (1 : Fin 3).succ = (1 : Fin 2).castSucc.succ from rfl,
    show (2 : Fin 3).castSucc = (1 : Fin 2).castSucc.succ from rfl,
    show (2 : Fin 3).succ = Fin.last 3 from rfl,
    boundaryCoord_zero, boundaryCoord_succ_castSucc, boundaryCoord_succ_castSucc,
    boundaryCoord_last, mul_assoc]

private noncomputable def dyadicTri (m : ℕ) : Set (Fin 2 → ℝ) :=
  {θ | 1 + (1 / 2 : ℝ) ^ (m + 2) < θ 0 ∧ θ 0 < θ 1 ∧ θ 1 < 1 + (1 / 2 : ℝ) ^ (m + 1)}

private noncomputable def dyadicRect (m : ℕ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun i : Fin 2 ↦
    if i = 0 then Set.Ioo (1 + (1 / 2 : ℝ) ^ (m + 2)) (1 + 3 * (1 / 2 : ℝ) ^ (m + 3))
    else Set.Ioo (1 + 3 * (1 / 2 : ℝ) ^ (m + 3)) (1 + (1 / 2 : ℝ) ^ (m + 1))

private lemma measurableSet_dyadicTri (m : ℕ) : MeasurableSet (dyadicTri m) := by
  have hc (i : Fin 2) : Continuous (fun θ : Fin 2 → ℝ ↦ θ i) := continuous_apply i
  dsimp only [dyadicTri]
  exact ((isOpen_lt continuous_const (hc 0)).inter
    ((isOpen_lt (hc 0) (hc 1)).inter (isOpen_lt (hc 1) continuous_const))).measurableSet

private lemma dyadicRect_subset_dyadicTri (m : ℕ) : dyadicRect m ⊆ dyadicTri m := by
  intro θ hθ
  have h0 := hθ 0 trivial; have h1 := hθ 1 trivial
  simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), Set.mem_Ioo] at h0 h1
  exact ⟨h0.1, h0.2.trans h1.1, h1.2⟩

private lemma dyadicTri_subset_orderedSimplex (m : ℕ) :
    dyadicTri m ⊆ orderedSimplex 2 (1 / 2) 2 := by
  intro θ ⟨h0, h01, h1⟩
  rw [mem_orderedSimplex_of_lt (by norm_num : (1 / 2 : ℝ) < 2)]
  have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpow2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hi0 : i = 0
    · subst hi0; exact ⟨by linarith, by linarith⟩
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1; exact ⟨by linarith, by linarith⟩
  · have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 1 := Fin.ext (by omega)
    subst hi hj; exact h01

private lemma pairwise_disjoint_dyadicTri :
    Pairwise fun m₁ m₂ ↦ Disjoint (dyadicTri m₁) (dyadicTri m₂) := by
  intro m₁ m₂ hne; rw [Set.disjoint_iff]; intro θ ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (1 / 2 : ℝ) ^ (m₂ + 1) ≤ (1 / 2 : ℝ) ^ (m₁ + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [h1.1, h1.2.1, h2.2.2]
  · have hle : (1 / 2 : ℝ) ^ (m₁ + 1) ≤ (1 / 2 : ℝ) ^ (m₂ + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [h2.1, h2.2.1, h1.2.2]

private lemma volume_dyadicRect (m : ℕ) :
    volume (dyadicRect m) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * m + 6)) := by
  rw [dyadicRect, volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), Real.volume_Ioo]
  have hw1 : (1 + 3 * (1 / 2 : ℝ) ^ (m + 3)) - (1 + (1 / 2 : ℝ) ^ (m + 2)) =
      (1 / 2 : ℝ) ^ (m + 3) := by
    rw [show (1 / 2 : ℝ) ^ (m + 2) = 2 * (1 / 2 : ℝ) ^ (m + 3) by
      rw [show m + 3 = (m + 2) + 1 by omega, pow_succ']; ring]
    ring
  have hw2 : (1 + (1 / 2 : ℝ) ^ (m + 1)) - (1 + 3 * (1 / 2 : ℝ) ^ (m + 3)) =
      (1 / 2 : ℝ) ^ (m + 3) := by
    rw [show (1 / 2 : ℝ) ^ (m + 1) = 4 * (1 / 2 : ℝ) ^ (m + 3) by
      rw [show m + 3 = (m + 1) + 2 by omega, pow_add]; norm_num; ring]
    ring
  rw [hw1, hw2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [← pow_add, show (m + 3) + (m + 3) = 2 * m + 6 by omega]

private lemma singularPairKernel_two_lower_on_dyadicTri (m : ℕ) {θ : Fin 2 → ℝ}
    (hθ : θ ∈ dyadicTri m) :
    (2 : ℝ) ^ (2 * m) / 4 ≤ simplexKernelProd singularPairKernel 2 (1 / 2) 2 θ := by
  rcases hθ with ⟨h0, h01, h1⟩
  have hpow2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
  have hpow1 : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hθ0_gt : 1 < θ 0 := by linarith
  have hθ1_gt : 1 < θ 1 := hθ0_gt.trans h01
  have rpow_inv_sq_le : ∀ {x y : ℝ}, 0 < x → x ≤ y → (y ^ 2)⁻¹ ≤ x ^ (-2 : ℝ) := by
    intro x y hx hxy
    rw [Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hx 2) (pow_le_pow_left₀ hx.le hxy 2)
  have hf1 : 1 ≤ singularPairKernel (1 / 2) (θ 0) := by
    have hnot : ¬ ((1 / 2 : ℝ) = 1 ∨ θ 0 = 1) := by push Not; exact ⟨by norm_num, hθ0_gt.ne'⟩
    rw [singularPairKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hsum_pos : 0 < |(1 / 2 : ℝ) - 1| + |θ 0 - 1| := by positivity
    have hsum_le : |(1 / 2 : ℝ) - 1| + |θ 0 - 1| ≤ 1 := by
      rw [abs_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0), abs_of_pos (sub_pos.mpr hθ0_gt)]
      linarith
    simpa using rpow_inv_sq_le hsum_pos hsum_le
  have hf2 : (2 : ℝ) ^ (2 * m) ≤ singularPairKernel (θ 0) (θ 1) := by
    have hnot : ¬ (θ 0 = 1 ∨ θ 1 = 1) := by push Not; exact ⟨hθ0_gt.ne', hθ1_gt.ne'⟩
    rw [singularPairKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hsum_pos : 0 < |θ 0 - 1| + |θ 1 - 1| := by positivity
    have hsum_le : |θ 0 - 1| + |θ 1 - 1| ≤ (1 / 2 : ℝ) ^ m := by
      rw [abs_of_pos (sub_pos.mpr hθ0_gt), abs_of_pos (sub_pos.mpr hθ1_gt),
        show (1 / 2 : ℝ) ^ m = 2 * (1 / 2 : ℝ) ^ (m + 1) by rw [pow_succ']; ring]
      linarith
    have hpow_eq : (((1 / 2 : ℝ) ^ m) ^ 2)⁻¹ = (2 : ℝ) ^ (2 * m) := by
      rw [← inv_pow, one_div, ← inv_pow, inv_inv, ← pow_mul, mul_comm m 2]
    exact hpow_eq ▸ rpow_inv_sq_le hsum_pos hsum_le
  have hf3 : (1 / 4 : ℝ) ≤ singularPairKernel (θ 1) 2 := by
    have hnot : ¬ (θ 1 = 1 ∨ (2 : ℝ) = 1) := by push Not; exact ⟨hθ1_gt.ne', by norm_num⟩
    rw [singularPairKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hsum_pos : 0 < |θ 1 - 1| + |(2 : ℝ) - 1| := by positivity
    have hsum_le : |θ 1 - 1| + |(2 : ℝ) - 1| ≤ 2 := by
      rw [abs_of_pos (sub_pos.mpr hθ1_gt), abs_of_pos (by norm_num : (0 : ℝ) < 2 - 1)]; linarith
    simpa [show ((2 : ℝ) ^ 2)⁻¹ = (1 / 4 : ℝ) by norm_num] using rpow_inv_sq_le hsum_pos hsum_le
  rw [simplexKernelProd_two_eq]
  have h12 : (2 : ℝ) ^ (2 * m) ≤
      singularPairKernel (1 / 2) (θ 0) * singularPairKernel (θ 0) (θ 1) := by
    simpa only [one_mul] using mul_le_mul hf1 hf2 (by positivity) (singularPairKernel_pos _ _).le
  have h123 : (2 : ℝ) ^ (2 * m) * (1 / 4) ≤
      (singularPairKernel (1 / 2) (θ 0) * singularPairKernel (θ 0) (θ 1)) *
        singularPairKernel (θ 1) 2 :=
    mul_le_mul h12 hf3 (by positivity) (mul_nonneg (singularPairKernel_pos _ _).le
      (singularPairKernel_pos _ _).le)
  linarith

/-- Non-integrability of `simplexKernelProd singularPairKernel 2 (1 / 2) 2` on
`orderedSimplex 2 (1 / 2) 2` (`Theorem 4.5` higher-order integrability counterexample). -/
theorem not_integrableOn_simplexKernelProd_two_singularPairKernel :
    ¬ IntegrableOn (simplexKernelProd singularPairKernel 2 (1 / 2) 2)
      (orderedSimplex 2 (1 / 2) 2) volume := by
  intro hint
  have hfin : ∫⁻ θ in orderedSimplex 2 (1 / 2) 2,
      ENNReal.ofReal (simplexKernelProd singularPairKernel 2 (1 / 2) 2 θ) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun θ ↦ by
      rw [simplexKernelProd_def]
      exact Finset.prod_nonneg fun _ _ ↦ (singularPairKernel_pos _ _).le)).mp hint.2
  have h_le_union : (∑' m : ℕ, ∫⁻ θ in dyadicTri m,
      ENNReal.ofReal (simplexKernelProd singularPairKernel 2 (1 / 2) 2 θ)) ≤
      ∫⁻ θ in orderedSimplex 2 (1 / 2) 2,
        ENNReal.ofReal (simplexKernelProd singularPairKernel 2 (1 / 2) 2 θ) := by
    rw [← lintegral_iUnion measurableSet_dyadicTri pairwise_disjoint_dyadicTri]
    exact lintegral_mono'
      (Measure.restrict_mono (Set.iUnion_subset dyadicTri_subset_orderedSimplex) le_rfl) le_rfl
  have hterm : ∀ m : ℕ, ENNReal.ofReal (1 / 256) ≤
      ∫⁻ θ in dyadicTri m,
        ENNReal.ofReal (simplexKernelProd singularPairKernel 2 (1 / 2) 2 θ) := by
    intro m
    have hconst : (2 : ℝ) ^ (2 * m) / 4 * (1 / 2 : ℝ) ^ (2 * m + 6) = 1 / 256 := by
      rw [pow_add, one_div, inv_pow]
      have hne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      field_simp [hne]; norm_num
    have hvol : ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * m + 6)) ≤ volume (dyadicTri m) :=
      volume_dyadicRect m ▸ measure_mono (dyadicRect_subset_dyadicTri m)
    have hmul : ENNReal.ofReal (1 / 256) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * m) / 4) * volume (dyadicTri m) := by
      rw [← hconst, ENNReal.ofReal_mul (by positivity)]
      gcongr
    have hset : ENNReal.ofReal ((2 : ℝ) ^ (2 * m) / 4) * volume (dyadicTri m) ≤
        ∫⁻ θ in dyadicTri m,
          ENNReal.ofReal (simplexKernelProd singularPairKernel 2 (1 / 2) 2 θ) := by
      rw [← setLIntegral_const (dyadicTri m) (ENNReal.ofReal ((2 : ℝ) ^ (2 * m) / 4))]
      exact setLIntegral_mono' (measurableSet_dyadicTri m) fun θ hθ ↦
        ENNReal.ofReal_le_ofReal (singularPairKernel_two_lower_on_dyadicTri m hθ)
    exact hmul.trans hset
  have htop : ⊤ ≤ ∫⁻ θ in orderedSimplex 2 (1 / 2) 2,
      ENNReal.ofReal (simplexKernelProd singularPairKernel 2 (1 / 2) 2 θ) := by
    have hsum : (∑' _ : ℕ, ENNReal.ofReal (1 / 256)) ≤
        ∑' m : ℕ, ∫⁻ θ in dyadicTri m,
          ENNReal.ofReal (simplexKernelProd singularPairKernel 2 (1 / 2) 2 θ) :=
      tsum_le_tsum hterm
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hsum
    exact hsum.trans h_le_union
  exact (lt_of_lt_of_le hfin htop).false

/-- No two-sided spatial Markov family `Λ` has `singularPairOneSite` as its single-site density:
by gauge proportionality (`simplexKernelProd_eq_const_mul_of_factor_eq_on_Ioo`) on `(1 / 4, 3)`, any
generating kernel `g` for `singularPairOneSite` would make `simplexKernelProd g 2 (1 / 2) 2`
proportional to `simplexKernelProd singularPairKernel 2 (1 / 2) 2`, contradicting
`not_integrableOn_simplexKernelProd_two_singularPairKernel`. -/
theorem not_exists_isTwoSidedMarkov_singularPairOneSite :
    ¬ ∃ Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ,
      IsTwoSidedMarkov Λ ∧
        ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ x, Λ 1 a b (fun _ ↦ x) = singularPairOneSite a b x :=
  by
  rintro ⟨Λ, hM, hΛ1⟩
  have hSym : IsSymmetricFamily Λ := hM.isSymmetricFamily_of_one fun {a b} ha hb hab x _ ↦ by
    rw [hΛ1 ha hb hab x, singularPairOneSite_symm, hΛ1 hb ha hab.symm x]
  obtain ⟨g, _, hg_sym, hg_pos, hg_int, hg_one⟩ :=
    (exists_isTwoSidedMarkov_and_symmetric_iff isOneSiteDensity_singularPairOneSite).mp
      ⟨Λ, hM, hSym, hΛ1⟩ (z₁ := 1 / 4) (z₂ := 3) (by norm_num) (by norm_num)
  let f₁ : ℝ → ℝ → ℝ := fun a b ↦
    (∫ y in Set.uIoo a b, singularPairKernel b y * singularPairKernel y a)⁻¹
  let f₂ : ℝ → ℝ → ℝ := fun a b ↦ (∫ t in Set.uIoo a b, g b t * g t a)⁻¹
  have hf₁ : ∀ {a b : ℝ}, a ∈ Set.Ioo (1 / 4 : ℝ) 3 → b ∈ Set.Ioo (1 / 4 : ℝ) 3 →
      a ≠ b → 0 < f₁ a b := fun _ _ hab ↦
    inv_pos.mpr (integral_singularPairKernel_one_pos hab)
  have hf₂ : ∀ {a b : ℝ}, a ∈ Set.Ioo (1 / 4 : ℝ) 3 → b ∈ Set.Ioo (1 / 4 : ℝ) 3 →
      a ≠ b → 0 < f₂ a b := fun {a b} ha hb hab ↦ by
    have hpart_pos : 0 < simplexPartition g 1 a b :=
      simplexPartition_pos (fun _ _ ↦ hg_pos _ _) Set.Subset.rfl ha hb hab
        (hg_int 1 le_rfl ha hb hab)
    have hrec := recFactorF_eq_inv_simplexPartition_on_Ioo (S := Set.Ioo (1 / 4 : ℝ) 3)
      (fun _ _ ↦ hg_sym _ _) Set.Subset.rfl hg_int 1 ha hb hab
    rw [recFactorF_one] at hrec
    change f₂ a b = (simplexPartition g 1 a b)⁻¹ at hrec
    rw [hrec]; exact inv_pos.mpr hpart_pos
  have heq : ∀ {a b : ℝ}, a ∈ Set.Ioo (1 / 4 : ℝ) 3 → b ∈ Set.Ioo (1 / 4 : ℝ) 3 → a ≠ b →
      ∀ x ∈ Set.uIoo a b,
        f₁ a b * singularPairKernel b x * singularPairKernel x a = f₂ a b * g b x * g x a := by
    intro a b ha hb hab x hx
    have h := hg_one ha hb hab x
    rw [singularPairOneSite_of_mem hx, Set.indicator_of_mem hx] at h
    exact h
  obtain ⟨C, hC_pos, hC⟩ := simplexKernelProd_eq_const_mul_of_factor_eq_on_Ioo
    (by norm_num : (1 / 4 : ℝ) < 3) (fun _ _ ↦ singularPairKernel_symm _ _)
    (fun _ _ ↦ hg_sym _ _) (fun _ _ ↦ singularPairKernel_pos _ _) (fun _ _ ↦ hg_pos _ _)
    hf₁ hf₂ heq 2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (1 / 4 : ℝ) 3)
    (by norm_num : (2 : ℝ) ∈ Set.Ioo (1 / 4 : ℝ) 3) (by norm_num : (1 / 2 : ℝ) ≠ 2)
  have hg2 : IntegrableOn (simplexKernelProd g 2 (1 / 2) 2) (orderedSimplex 2 (1 / 2) 2) volume :=
    hg_int 2 (by omega) (by norm_num) (by norm_num) (by norm_num)
  have hint_sing : IntegrableOn (simplexKernelProd singularPairKernel 2 (1 / 2) 2)
      (orderedSimplex 2 (1 / 2) 2) volume :=
    IntegrableOn.congr_fun (hg2.const_mul C⁻¹)
      (fun θ hθ ↦ by rw [hC θ hθ, inv_mul_cancel_left₀ hC_pos.ne'])
      (measurableSet_orderedSimplex 2 (1 / 2) 2)
  exact not_integrableOn_simplexKernelProd_two_singularPairKernel hint_sing

end Papers.arxiv_2411_11425

end
