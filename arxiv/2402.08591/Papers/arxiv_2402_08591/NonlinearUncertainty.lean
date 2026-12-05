module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Nonlinear Maccone-Pati
   Uncertainty Principle", arXiv:2402.08591, https://arxiv.org/abs/2402.08591. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.WeakParallelogram
public import PaperLib.Analysis.LipschitzFree.LipZero
public import PaperLib.MeasureTheory.Function.Lp.Clarkson
public import Mathlib.Analysis.Normed.Module.Dual
public import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Nonlinear Maccone–Pati Uncertainty Principles

This module formalizes Section 2 of K. Mahesh Krishna, *Nonlinear Maccone-Pati Uncertainty
Principle* (`arXiv:2402.08591v1`, `MACCONE-PATI.tex`), deriving nonlinear generalizations of the
first Maccone–Pati uncertainty principle for arbitrary (not necessarily linear or Lipschitz) maps
`A : M → X` and `B : N → X` defined on subsets `M, N : Set X` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Nonlinear uncertainty `Papers.arxiv_2402_08591.mapUncertainty`**:
   `Δ_x(A, a) := ‖A x - a • x‖` for `x : M` and `a : ℂ`.
2. **Lebesgue `Lᵖ` spaces (`1 < p < ∞`)**: all five regimes of Theorem 2.2 via
   Clarkson's inequalities (`MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le` and
   `PaperLib.MeasureTheory.Function.Lp.Clarkson`), together with the repaired pointed-Lipschitz
   corollaries (`LipZeroMap`, Corollary 2.3).
3. **Lower `p`-weak parallelogram spaces (`p`-`LWP(C)`)**: Theorem 2.6 and repaired Corollary 2.7
   using `BanachSpace.IsLowerWeakParallelogram`
   (`PaperLib.Analysis.BanachLocalTheory.WeakParallelogram`), plus specialization to
   `ℓᵖ(ℕ, ℂ)` (`1 < p < 2`) via the Bynum–Drew inequality
   (`lp.isLowerWeakParallelogram_two_sub_one`).
4. **Rademacher Type-`p` Banach spaces (`1 ≤ p ≤ 2`)**: Theorem 2.8 and repaired Corollary 2.9
   using `BanachSpace.HasRademacherTypeP` and `BanachSpace.rademacherTypePConst`.
5. **Arbitrary complex normed/Banach spaces (`p = 1`)**: Theorem 2.10 and Corollary 2.11 (which
   holds verbatim under `a + b = 1`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2402_08591

section MapUncertainty

/-- The nonlinear uncertainty (deviation) `Δ_x(A, a) := ‖A x - a • x‖` of a map `A : M → X`
defined on a subset `M : Set X` of a complex seminormed space `X`, evaluated at `x : M` relative to
a scalar `a : ℂ`. -/
@[expose] noncomputable def mapUncertainty {X : Type*} [SeminormedAddCommGroup X] [Module ℂ X]
    {M : Set X} (A : M → X) (x : M) (a : ℂ) : ℝ :=
  ‖A x - a • (x : X)‖

/-- Equational unfolding of `mapUncertainty`. -/
theorem mapUncertainty_def {X : Type*} [SeminormedAddCommGroup X] [Module ℂ X]
    {M : Set X} (A : M → X) (x : M) (a : ℂ) :
    mapUncertainty A x a = ‖A x - a • (x : X)‖ :=
  rfl

/-- Evaluation formula for `mapUncertainty`. -/
@[simp]
theorem mapUncertainty_apply {X : Type*} [SeminormedAddCommGroup X] [Module ℂ X]
    {M : Set X} (A : M → X) (x : M) (a : ℂ) :
    mapUncertainty A x a = ‖A x - a • (x : X)‖ :=
  rfl

/-- `mapUncertainty` is always nonnegative. -/
theorem mapUncertainty_nonneg {X : Type*} [SeminormedAddCommGroup X] [Module ℂ X]
    {M : Set X} (A : M → X) (x : M) (a : ℂ) :
    0 ≤ mapUncertainty A x a :=
  norm_nonneg _

end MapUncertainty

section FunctionalReductions

private lemma sub_add_sub_eq_add_sub {X : Type*} [AddCommGroup X] [Module ℂ X]
    (y z x : X) (a b : ℂ) :
    (y - a • x) + (z - b • x) = (y + z) - (a + b) • x := by
  rw [add_smul]
  abel

private lemma sub_sub_sub_eq_sub_sub {X : Type*} [AddCommGroup X] [Module ℂ X]
    (y z x : X) (a b : ℂ) :
    (y - a • x) - (z - b • x) = (y - z) - (a - b) • x := by
  rw [sub_smul]
  abel

private lemma norm_dual_add_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (y z x : X) (a b : ℂ) (φ : StrongDual ℂ X) (hφ_norm : ‖φ‖ ≤ 1) (hφ_x : φ x = 0) :
    ‖φ (y + z)‖ ≤ ‖(y - a • x) + (z - b • x)‖ := by
  have hval : φ ((y - a • x) + (z - b • x)) = φ (y + z) := by
    rw [sub_add_sub_eq_add_sub y z x a b, map_sub, map_smul, hφ_x, smul_zero, sub_zero]
  rw [← hval]
  exact (φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ_norm)

private lemma norm_dual_sub_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (y z x : X) (a b : ℂ) (φ : StrongDual ℂ X) (hφ_norm : ‖φ‖ ≤ 1) (hφ_x : φ x = 0) :
    ‖φ (y - z)‖ ≤ ‖(y - a • x) - (z - b • x)‖ := by
  have hval : φ ((y - a • x) - (z - b • x)) = φ (y - z) := by
    rw [sub_sub_sub_eq_sub_sub y z x a b, map_sub, map_smul, hφ_x, smul_zero, sub_zero]
  rw [← hval]
  exact (φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ_norm)

private lemma norm_lipZero_add_le_of_add_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (y z x : X) {a b : ℂ} (hab : a + b = 1)
    (φ : LipZeroMap X 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) (hφ_x : φ x = 0) :
    ‖φ (y + z)‖ ≤ ‖(y - a • x) + (z - b • x)‖ := by
  have hdiff : (y - a • x) + (z - b • x) = (y + z) - x := by
    rw [sub_add_sub_eq_add_sub, hab, one_smul]
  calc ‖φ (y + z)‖
      = ‖φ (y + z) - φ x‖ := by rw [hφ_x, sub_zero]
    _ ≤ ‖φ‖ * dist (y + z) x := φ.norm_sub_apply_le (y + z) x
    _ ≤ 1 * dist (y + z) x := mul_le_mul_of_nonneg_right hφ_norm dist_nonneg
    _ = ‖(y - a • x) + (z - b • x)‖ := by rw [one_mul, dist_eq_norm, hdiff]

private lemma norm_lipZero_add_le_of_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (y z x : X) (φ : LipZeroMap X 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) :
    ‖φ (y + z)‖ ≤ ‖(y - (0 : ℂ) • x) + (z - (0 : ℂ) • x)‖ := by
  have hdiff : (y - (0 : ℂ) • x) + (z - (0 : ℂ) • x) = y + z := by simp
  calc ‖φ (y + z)‖
      ≤ ‖φ‖ * dist (y + z) 0 := φ.norm_apply_le (y + z)
    _ ≤ 1 * dist (y + z) 0 := mul_le_mul_of_nonneg_right hφ_norm dist_nonneg
    _ = ‖(y - (0 : ℂ) • x) + (z - (0 : ℂ) • x)‖ := by
          rw [one_mul, dist_zero_right, hdiff]

private lemma norm_lipZero_sub_le_of_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (y z x : X) {a b : ℂ} (heq : a = b)
    (φ : LipZeroMap X 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) :
    ‖φ (y - z)‖ ≤ ‖(y - a • x) - (z - b • x)‖ := by
  have hdiff : (y - a • x) - (z - b • x) = y - z := by
    rw [sub_sub_sub_eq_sub_sub, heq, sub_self, zero_smul, sub_zero]
  calc ‖φ (y - z)‖
      ≤ ‖φ‖ * dist (y - z) 0 := φ.norm_apply_le (y - z)
    _ ≤ 1 * dist (y - z) 0 := mul_le_mul_of_nonneg_right hφ_norm dist_nonneg
    _ = ‖(y - a • x) - (z - b • x)‖ := by
          rw [one_mul, dist_zero_right, hdiff]

end FunctionalReductions

section LebesgueSpaceUncertainty

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

private lemma lp_ge_two_uncertainty_of_dom {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p)
    {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N) (a b : ℂ)
    {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂)
    (hdom₁ : r₁ ≤ ‖(A ⟨f, hfM⟩ - a • f) + (B ⟨f, hfN⟩ - b • f)‖)
    (hdom₂ : r₂ ≤ ‖(A ⟨f, hfM⟩ - a • f) - (B ⟨f, hfN⟩ - b • f)‖) :
    (1 / 2 ^ (p - 1)) * (r₁ ^ p + r₂ ^ p) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ p + mapUncertainty B ⟨f, hfN⟩ b ^ p := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp2_enn : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hofReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  set u := A ⟨f, hfM⟩ - a • f
  set v := B ⟨f, hfN⟩ - b • f
  have hclark := MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le
    hp2_enn ENNReal.ofReal_ne_top u v
  rw [hofReal] at hclark
  have h2pow_pos : (0 : ℝ) < 2 ^ (p - 1) := Real.rpow_pos_of_pos zero_lt_two _
  have h1 : r₁ ^ p ≤ ‖u + v‖ ^ p := Real.rpow_le_rpow hr₁0 hdom₁ hp0.le
  have h2 : r₂ ^ p ≤ ‖u - v‖ ^ p := Real.rpow_le_rpow hr₂0 hdom₂ hp0.le
  calc (1 / 2 ^ (p - 1)) * (r₁ ^ p + r₂ ^ p)
      ≤ (1 / 2 ^ (p - 1)) * (‖u + v‖ ^ p + ‖u - v‖ ^ p) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (one_div_nonneg.2 h2pow_pos.le)
    _ ≤ (1 / 2 ^ (p - 1)) * (2 ^ (p - 1) * (‖u‖ ^ p + ‖v‖ ^ p)) :=
        mul_le_mul_of_nonneg_left hclark (one_div_nonneg.2 h2pow_pos.le)
    _ = mapUncertainty A ⟨f, hfM⟩ a ^ p + mapUncertainty B ⟨f, hfN⟩ b ^ p := by
        simp only [mapUncertainty_apply, u, v]
        field_simp [h2pow_pos.ne']

private lemma lp_le_two_uncertainty_of_dom {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N) (a b : ℂ)
    {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂)
    (hdom₁ : r₁ ≤ ‖(A ⟨f, hfM⟩ - a • f) + (B ⟨f, hfN⟩ - b • f)‖)
    (hdom₂ : r₂ ≤ ‖(A ⟨f, hfM⟩ - a • f) - (B ⟨f, hfN⟩ - b • f)‖) :
    (1 / 2 : ℝ) * (r₁ ^ p + r₂ ^ p) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ p + mapUncertainty B ⟨f, hfN⟩ b ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set u := A ⟨f, hfM⟩ - a • f
  set v := B ⟨f, hfN⟩ - b • f
  have h1 : r₁ ^ p ≤ ‖u + v‖ ^ p := Real.rpow_le_rpow hr₁0 hdom₁ hp0.le
  have h2 : r₂ ^ p ≤ ‖u - v‖ ^ p := Real.rpow_le_rpow hr₂0 hdom₂ hp0.le
  calc (1 / 2 : ℝ) * (r₁ ^ p + r₂ ^ p)
      ≤ (1 / 2 : ℝ) * (‖u + v‖ ^ p + ‖u - v‖ ^ p) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
    _ ≤ ‖u‖ ^ p + ‖v‖ ^ p :=
        MeasureTheory.Lp.half_norm_add_rpow_add_norm_sub_rpow_le hp1 hp2 u v

/-- **Nonlinear Maccone–Pati Uncertainty Principle on `Lᵖ(μ)` (`2 ≤ p < ∞`)**
(`MACCONE-PATI.tex`, Theorem `\ref{NMP}`(i)): for any maps `A : M → Lᵖ(μ)` and `B : N → Lᵖ(μ)`,
`f ∈ M ∩ N`, `a, b ∈ ℂ`, and `φ ∈ (Lᵖ(μ))*` with `‖φ‖ ≤ 1` and `φ f = 0`,
`(1 / 2^(p - 1)) (‖φ((A + B)f)‖^p + ‖φ((A - B)f)‖^p) ≤ Δ_f(A, a)^p + Δ_f(B, b)^p`. -/
theorem nonlinear_maccone_pati_lp_ge_two (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p)
    {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N) (a b : ℂ)
    (φ : StrongDual ℂ (Lp ℂ (ENNReal.ofReal p) μ)) (hφ_norm : ‖φ‖ ≤ 1) (hφ_f : φ f = 0) :
    (1 / 2 ^ (p - 1)) *
      (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ p + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ p + mapUncertainty B ⟨f, hfN⟩ b ^ p :=
  lp_ge_two_uncertainty_of_dom hp A B hfM hfN a b (norm_nonneg _) (norm_nonneg _)
    (norm_dual_add_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f)
    (norm_dual_sub_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f)

/-- **Nonlinear Maccone–Pati Uncertainty Principle on `Lᵖ(μ)` (`1 < p ≤ 2`)**
(`MACCONE-PATI.tex`, Theorem `\ref{NMP}`(ii)): for any maps `A : M → Lᵖ(μ)` and `B : N → Lᵖ(μ)`,
`f ∈ M ∩ N`, `a, b ∈ ℂ`, and `φ ∈ (Lᵖ(μ))*` with `‖φ‖ ≤ 1` and `φ f = 0`,
`(1 / 2) (‖φ((A + B)f)‖^p + ‖φ((A - B)f)‖^p) ≤ Δ_f(A, a)^p + Δ_f(B, b)^p`. -/
theorem nonlinear_maccone_pati_lp_le_two (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2)
    {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N) (a b : ℂ)
    (φ : StrongDual ℂ (Lp ℂ (ENNReal.ofReal p) μ)) (hφ_norm : ‖φ‖ ≤ 1) (hφ_f : φ f = 0) :
    (1 / 2 : ℝ) *
      (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ p + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ p + mapUncertainty B ⟨f, hfN⟩ b ^ p :=
  lp_le_two_uncertainty_of_dom hp1 hp2 A B hfM hfN a b (norm_nonneg _) (norm_nonneg _)
    (norm_dual_add_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f)
    (norm_dual_sub_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f)

/-- **Nonlinear Maccone–Pati Uncertainty Principle on `Lᵖ(μ)` (`2 ≤ p < ∞`, conjugate form)**
(`MACCONE-PATI.tex`, Theorem `\ref{NMP}`(iii)): for Hölder conjugates `p⁻¹ + q⁻¹ = 1` with
`2 ≤ p`,
`((1 / 2) (‖φ((A + B)f)‖^p + ‖φ((A - B)f)‖^p))^(1 / (p - 1)) ≤ Δ_f(A, a)^q + Δ_f(B, b)^q`. -/
theorem nonlinear_maccone_pati_lp_conj_ge_two (p : ℝ) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N) (a b : ℂ)
    (φ : StrongDual ℂ (Lp ℂ (ENNReal.ofReal p) μ)) (hφ_norm : ‖φ‖ ≤ 1) (hφ_f : φ f = 0) :
    ((1 / 2 : ℝ) *
      (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ p + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ p)) ^ (1 / (p - 1)) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ q + mapUncertainty B ⟨f, hfN⟩ b ^ q := by
  have hp0 : 0 < p := hpq.pos
  have hp1_pos : 0 < p - 1 := hpq.sub_one_pos
  set u := A ⟨f, hfM⟩ - a • f
  set v := B ⟨f, hfN⟩ - b • f
  have hclark := MeasureTheory.Lp.rpow_half_norm_add_rpow_add_norm_sub_rpow_le hp hpq u v
  have hadd : ‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ p ≤ ‖u + v‖ ^ p :=
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_dual_add_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f) hp0.le
  have hsub : ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ p ≤ ‖u - v‖ ^ p :=
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_dual_sub_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f) hp0.le
  have hinner : (1 / 2 : ℝ) *
      (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ p + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ p) ≤
      (1 / 2 : ℝ) * (‖u + v‖ ^ p + ‖u - v‖ ^ p) :=
    mul_le_mul_of_nonneg_left (add_le_add hadd hsub) (by norm_num)
  calc ((1 / 2 : ℝ) *
        (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ p + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ p)) ^ (1 / (p - 1))
      ≤ ((1 / 2 : ℝ) * (‖u + v‖ ^ p + ‖u - v‖ ^ p)) ^ (1 / (p - 1)) :=
        Real.rpow_le_rpow
          (mul_nonneg (by norm_num)
            (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p)))
          hinner (one_div_nonneg.2 hp1_pos.le)
    _ ≤ ‖u‖ ^ q + ‖v‖ ^ q := hclark

/-- **Nonlinear Maccone–Pati Uncertainty Principle on `Lᵖ(μ)` (`1 < p ≤ 2`, conjugate form)**
(`MACCONE-PATI.tex`, Theorem `\ref{NMP}`(iv)): for Hölder conjugates `p⁻¹ + q⁻¹ = 1` with
`1 < p ≤ 2`,
`((1 / 2) (‖φ((A + B)f)‖^q + ‖φ((A - B)f)‖^q))^(1 / (q - 1)) ≤ Δ_f(A, a)^p + Δ_f(B, b)^p`. -/
theorem nonlinear_maccone_pati_lp_conj_le_two (p : ℝ) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N) (a b : ℂ)
    (φ : StrongDual ℂ (Lp ℂ (ENNReal.ofReal p) μ)) (hφ_norm : ‖φ‖ ≤ 1) (hφ_f : φ f = 0) :
    ((1 / 2 : ℝ) *
      (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ q + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ q)) ^ (1 / (q - 1)) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ p + mapUncertainty B ⟨f, hfN⟩ b ^ p := by
  have hq0 : 0 < q := hpq.symm.pos
  have hq1_pos : 0 < q - 1 := hpq.symm.sub_one_pos
  set u := A ⟨f, hfM⟩ - a • f
  set v := B ⟨f, hfN⟩ - b • f
  have hclark := MeasureTheory.Lp.rpow_half_norm_add_rpow_add_norm_sub_rpow_le_of_le_two
    hp1 hp2 hpq u v
  have hadd : ‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ q ≤ ‖u + v‖ ^ q :=
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_dual_add_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f) hq0.le
  have hsub : ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ q ≤ ‖u - v‖ ^ q :=
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_dual_sub_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f) hq0.le
  have hinner : (1 / 2 : ℝ) *
      (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ q + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ q) ≤
      (1 / 2 : ℝ) * (‖u + v‖ ^ q + ‖u - v‖ ^ q) :=
    mul_le_mul_of_nonneg_left (add_le_add hadd hsub) (by norm_num)
  calc ((1 / 2 : ℝ) *
        (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ q + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ q)) ^ (1 / (q - 1))
      ≤ ((1 / 2 : ℝ) * (‖u + v‖ ^ q + ‖u - v‖ ^ q)) ^ (1 / (q - 1)) :=
        Real.rpow_le_rpow
          (mul_nonneg (by norm_num)
            (add_nonneg (Real.rpow_nonneg (norm_nonneg _) q) (Real.rpow_nonneg (norm_nonneg _) q)))
          hinner (one_div_nonneg.2 hq1_pos.le)
    _ ≤ ‖u‖ ^ p + ‖v‖ ^ p := hclark

/-- **Nonlinear Maccone–Pati Uncertainty Principle on `Lᵖ(μ)` (subcritical `(r, s)` regime)**
(`MACCONE-PATI.tex`, Theorem `\ref{NMP}`(v)): for `1 < p < ∞` with Hölder conjugate `q`, and
`1 < r ≤ min p q` with Hölder conjugate `s`, all three `(r, s)` uncertainty bounds hold for
every `φ ∈ (Lᵖ(μ))*` with `‖φ‖ ≤ 1` and `φ f = 0`. -/
theorem nonlinear_maccone_pati_lp_subcritical (p : ℝ) {q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hpq : p.HolderConjugate q)
    (hr1 : 1 < r) (hr : r ≤ min p q) (hrs : r.HolderConjugate s)
    {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N) (a b : ℂ)
    (φ : StrongDual ℂ (Lp ℂ (ENNReal.ofReal p) μ)) (hφ_norm : ‖φ‖ ≤ 1) (hφ_f : φ f = 0) :
    ((1 / 2 : ℝ) *
        (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ s + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ s)) ^
        (1 / (s - 1)) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ r + mapUncertainty B ⟨f, hfN⟩ b ^ r ∧
    (1 / 2 ^ (s - 1)) *
        (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ s + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ s) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ s + mapUncertainty B ⟨f, hfN⟩ b ^ s ∧
    (1 / 2 : ℝ) *
        (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ r + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ r) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ r + mapUncertainty B ⟨f, hfN⟩ b ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hs0 : 0 < s := hrs.symm.pos
  have hs1_pos : 0 < s - 1 := hrs.symm.sub_one_pos
  set u := A ⟨f, hfM⟩ - a • f
  set v := B ⟨f, hfN⟩ - b • f
  have hadd_s : ‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ s ≤ ‖u + v‖ ^ s :=
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_dual_add_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f) hs0.le
  have hsub_s : ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ s ≤ ‖u - v‖ ^ s :=
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_dual_sub_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f) hs0.le
  have hadd_r : ‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ r ≤ ‖u + v‖ ^ r :=
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_dual_add_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f) hr0.le
  have hsub_r : ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ r ≤ ‖u - v‖ ^ r :=
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_dual_sub_le (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f a b φ hφ_norm hφ_f) hr0.le
  refine ⟨?_, ?_, ?_⟩
  · have hinner : (1 / 2 : ℝ) *
        (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ s + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ s) ≤
        (1 / 2 : ℝ) * (‖u + v‖ ^ s + ‖u - v‖ ^ s) :=
      mul_le_mul_of_nonneg_left (add_le_add hadd_s hsub_s) (by norm_num)
    calc ((1 / 2 : ℝ) *
          (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ s + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ s)) ^
          (1 / (s - 1))
        ≤ ((1 / 2 : ℝ) * (‖u + v‖ ^ s + ‖u - v‖ ^ s)) ^ (1 / (s - 1)) :=
          Real.rpow_le_rpow
            (mul_nonneg (by norm_num)
              (add_nonneg (Real.rpow_nonneg (norm_nonneg _) s)
                (Real.rpow_nonneg (norm_nonneg _) s)))
            hinner (one_div_nonneg.2 hs1_pos.le)
      _ ≤ ‖u‖ ^ r + ‖v‖ ^ r :=
          MeasureTheory.Lp.clarkson_subcritical_rpow_le hp1 hpq hr1 hr hrs u v
  · have h2pow_nonneg : (0 : ℝ) ≤ 1 / 2 ^ (s - 1) :=
      one_div_nonneg.2 (Real.rpow_nonneg zero_le_two _)
    calc (1 / 2 ^ (s - 1)) *
          (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ s + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ s)
        ≤ (1 / 2 ^ (s - 1)) * (‖u + v‖ ^ s + ‖u - v‖ ^ s) :=
          mul_le_mul_of_nonneg_left (add_le_add hadd_s hsub_s) h2pow_nonneg
      _ ≤ ‖u‖ ^ s + ‖v‖ ^ s :=
          MeasureTheory.Lp.clarkson_supercritical_rpow_le hp1 hpq hr1 hr hrs u v
  · calc (1 / 2 : ℝ) *
          (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ r + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ r)
        ≤ (1 / 2 : ℝ) * (‖u + v‖ ^ r + ‖u - v‖ ^ r) :=
          mul_le_mul_of_nonneg_left (add_le_add hadd_r hsub_r) (by norm_num)
      _ ≤ ‖u‖ ^ r + ‖v‖ ^ r :=
          MeasureTheory.Lp.clarkson_subcritical_half_le hp1 hpq hr1 hr hrs u v

/-- **Pointed Lipschitz Nonlinear Maccone–Pati Corollary on `Lᵖ(μ)` (`2 ≤ p < ∞`, repaired)**
(`MACCONE-PATI.tex`, Corollary 2.3(i)): under `a + b = 1` together with the repaired equality
hypothesis `a = b` (i.e. `a = b = 1 / 2`; see `Papers/arxiv_2402_08591/Errata.lean` for a
counterexample when `a ≠ b`), for every `φ : LipZeroMap (Lp ℂ (ENNReal.ofReal p) μ) 0 ℂ` with
`‖φ‖ ≤ 1` and `φ f = 0`,
`(1 / 2^(p - 1)) (‖φ((A + B)f)‖^p + ‖φ((A - B)f)‖^p) ≤ Δ_f(A, a)^p + Δ_f(B, b)^p`. -/
theorem nonlinear_maccone_pati_lp_lipZero_ge_two (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 2 ≤ p) {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N)
    {a b : ℂ} (hab : a + b = 1) (heq : a = b)
    (φ : LipZeroMap (Lp ℂ (ENNReal.ofReal p) μ) 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) (hφ_f : φ f = 0) :
    (1 / 2 ^ (p - 1)) *
      (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ p + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ p + mapUncertainty B ⟨f, hfN⟩ b ^ p :=
  lp_ge_two_uncertainty_of_dom hp A B hfM hfN a b (norm_nonneg _) (norm_nonneg _)
    (norm_lipZero_add_le_of_add_eq_one (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f hab φ hφ_norm hφ_f)
    (norm_lipZero_sub_le_of_eq (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f heq φ hφ_norm)

/-- **Pointed Lipschitz Nonlinear Maccone–Pati Corollary on `Lᵖ(μ)` (`1 < p ≤ 2`, repaired)**
(`MACCONE-PATI.tex`, Corollary 2.3(ii)): under `a + b = 1` together with the repaired equality
hypothesis `a = b`, for every `φ : LipZeroMap (Lp ℂ (ENNReal.ofReal p) μ) 0 ℂ` with `‖φ‖ ≤ 1`
and `φ f = 0`,
`(1 / 2) (‖φ((A + B)f)‖^p + ‖φ((A - B)f)‖^p) ≤ Δ_f(A, a)^p + Δ_f(B, b)^p`. -/
theorem nonlinear_maccone_pati_lp_lipZero_le_two (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N)
    {a b : ℂ} (hab : a + b = 1) (heq : a = b)
    (φ : LipZeroMap (Lp ℂ (ENNReal.ofReal p) μ) 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) (hφ_f : φ f = 0) :
    (1 / 2 : ℝ) *
      (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ p + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨f, hfM⟩ a ^ p + mapUncertainty B ⟨f, hfN⟩ b ^ p :=
  lp_le_two_uncertainty_of_dom hp1 hp2 A B hfM hfN a b (norm_nonneg _) (norm_nonneg _)
    (norm_lipZero_add_le_of_add_eq_one (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f hab φ hφ_norm hφ_f)
    (norm_lipZero_sub_le_of_eq (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f heq φ hφ_norm)

/-- **Zero-shift Pointed Lipschitz Nonlinear Maccone–Pati Corollary on `Lᵖ(μ)` (`2 ≤ p < ∞`)**:
variant of Corollary 2.3(i) with `a = 0` and `b = 0`. -/
theorem nonlinear_maccone_pati_lp_lipZero_ge_two_zero (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 2 ≤ p) {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N)
    (φ : LipZeroMap (Lp ℂ (ENNReal.ofReal p) μ) 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) :
    (1 / 2 ^ (p - 1)) *
      (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ p + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨f, hfM⟩ 0 ^ p + mapUncertainty B ⟨f, hfN⟩ 0 ^ p :=
  lp_ge_two_uncertainty_of_dom hp A B hfM hfN 0 0 (norm_nonneg _) (norm_nonneg _)
    (norm_lipZero_add_le_of_zero (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f φ hφ_norm)
    (norm_lipZero_sub_le_of_eq (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f rfl φ hφ_norm)

/-- **Zero-shift Pointed Lipschitz Nonlinear Maccone–Pati Corollary on `Lᵖ(μ)` (`1 < p ≤ 2`)**:
variant of Corollary 2.3(ii) with `a = 0` and `b = 0`. -/
theorem nonlinear_maccone_pati_lp_lipZero_le_two_zero (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) {M N : Set (Lp ℂ (ENNReal.ofReal p) μ)}
    (A : M → Lp ℂ (ENNReal.ofReal p) μ) (B : N → Lp ℂ (ENNReal.ofReal p) μ)
    {f : Lp ℂ (ENNReal.ofReal p) μ} (hfM : f ∈ M) (hfN : f ∈ N)
    (φ : LipZeroMap (Lp ℂ (ENNReal.ofReal p) μ) 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) :
    (1 / 2 : ℝ) *
      (‖φ (A ⟨f, hfM⟩ + B ⟨f, hfN⟩)‖ ^ p + ‖φ (A ⟨f, hfM⟩ - B ⟨f, hfN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨f, hfM⟩ 0 ^ p + mapUncertainty B ⟨f, hfN⟩ 0 ^ p :=
  lp_le_two_uncertainty_of_dom hp1 hp2 A B hfM hfN 0 0 (norm_nonneg _) (norm_nonneg _)
    (norm_lipZero_add_le_of_zero (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f φ hφ_norm)
    (norm_lipZero_sub_le_of_eq (A ⟨f, hfM⟩) (B ⟨f, hfN⟩) f rfl φ hφ_norm)

end LebesgueSpaceUncertainty

section WeakParallelogramUncertainty

private lemma lwp_uncertainty_of_dom {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p C : ℝ} (hlwp : BanachSpace.IsLowerWeakParallelogram X p C)
    {M N : Set X} (A : M → X) (B : N → X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (a b : ℂ)
    {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂)
    (hdom₁ : r₁ ≤ ‖(A ⟨x, hxM⟩ - a • x) + (B ⟨x, hxN⟩ - b • x)‖)
    (hdom₂ : r₂ ≤ ‖(A ⟨x, hxM⟩ - a • x) - (B ⟨x, hxN⟩ - b • x)‖) :
    (1 / 2 ^ (p - 1)) * (r₁ ^ p + C * r₂ ^ p) ≤
      mapUncertainty A ⟨x, hxM⟩ a ^ p + mapUncertainty B ⟨x, hxN⟩ b ^ p := by
  obtain ⟨hC, hp1, hineq⟩ := BanachSpace.isLowerWeakParallelogram_iff.mp hlwp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2pow_pos : (0 : ℝ) < 2 ^ (p - 1) := Real.rpow_pos_of_pos zero_lt_two _
  set u := A ⟨x, hxM⟩ - a • x
  set v := B ⟨x, hxN⟩ - b • x
  have h1 : r₁ ^ p ≤ ‖u + v‖ ^ p := Real.rpow_le_rpow hr₁0 hdom₁ hp0.le
  have h2 : r₂ ^ p ≤ ‖u - v‖ ^ p := Real.rpow_le_rpow hr₂0 hdom₂ hp0.le
  calc (1 / 2 ^ (p - 1)) * (r₁ ^ p + C * r₂ ^ p)
      ≤ (1 / 2 ^ (p - 1)) * (‖u + v‖ ^ p + C * ‖u - v‖ ^ p) :=
        mul_le_mul_of_nonneg_left
          (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hC.le))
          (one_div_nonneg.2 h2pow_pos.le)
    _ ≤ (1 / 2 ^ (p - 1)) * (2 ^ (p - 1) * (‖u‖ ^ p + ‖v‖ ^ p)) :=
        mul_le_mul_of_nonneg_left (hineq u v) (one_div_nonneg.2 h2pow_pos.le)
    _ = mapUncertainty A ⟨x, hxM⟩ a ^ p + mapUncertainty B ⟨x, hxN⟩ b ^ p := by
        simp only [mapUncertainty_apply, u, v]
        field_simp [h2pow_pos.ne']

/-- **Nonlinear Maccone–Pati Uncertainty Principle on `p`-`LWP(C)` Spaces**
(`MACCONE-PATI.tex`, Theorem 2.6): if `X` satisfies the lower `p`-weak parallelogram law with
constant `C > 0` (`BanachSpace.IsLowerWeakParallelogram X p C`), then for all `A : M → X`,
`B : N → X`, `x ∈ M ∩ N`, `a, b ∈ ℂ`, and `φ ∈ X*` with `‖φ‖ ≤ 1` and `φ x = 0`,
`(1 / 2^(p - 1)) (‖φ((A + B)x)‖^p + C ‖φ((A - B)x)‖^p) ≤ Δ_x(A, a)^p + Δ_x(B, b)^p`. -/
theorem nonlinear_maccone_pati_lwp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p C : ℝ} (hlwp : BanachSpace.IsLowerWeakParallelogram X p C)
    {M N : Set X} (A : M → X) (B : N → X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (a b : ℂ)
    (φ : StrongDual ℂ X) (hφ_norm : ‖φ‖ ≤ 1) (hφ_x : φ x = 0) :
    (1 / 2 ^ (p - 1)) *
      (‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ^ p + C * ‖φ (A ⟨x, hxM⟩ - B ⟨x, hxN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨x, hxM⟩ a ^ p + mapUncertainty B ⟨x, hxN⟩ b ^ p :=
  lwp_uncertainty_of_dom hlwp A B hxM hxN a b (norm_nonneg _) (norm_nonneg _)
    (norm_dual_add_le (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x a b φ hφ_norm hφ_x)
    (norm_dual_sub_le (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x a b φ hφ_norm hφ_x)

/-- **Pointed Lipschitz Nonlinear Maccone–Pati Corollary on `p`-`LWP(C)` Spaces (repaired)**
(`MACCONE-PATI.tex`, Corollary 2.7): under `a + b = 1` together with the repaired equality
hypothesis `a = b`, for every `φ : LipZeroMap X 0 ℂ` with `‖φ‖ ≤ 1` and `φ x = 0`,
`(1 / 2^(p - 1)) (‖φ((A + B)x)‖^p + C ‖φ((A - B)x)‖^p) ≤ Δ_x(A, a)^p + Δ_x(B, b)^p`. -/
theorem nonlinear_maccone_pati_lwp_lipZero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p C : ℝ} (hlwp : BanachSpace.IsLowerWeakParallelogram X p C)
    {M N : Set X} (A : M → X) (B : N → X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) {a b : ℂ} (hab : a + b = 1) (heq : a = b)
    (φ : LipZeroMap X 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) (hφ_x : φ x = 0) :
    (1 / 2 ^ (p - 1)) *
      (‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ^ p + C * ‖φ (A ⟨x, hxM⟩ - B ⟨x, hxN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨x, hxM⟩ a ^ p + mapUncertainty B ⟨x, hxN⟩ b ^ p :=
  lwp_uncertainty_of_dom hlwp A B hxM hxN a b (norm_nonneg _) (norm_nonneg _)
    (norm_lipZero_add_le_of_add_eq_one (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x hab φ hφ_norm hφ_x)
    (norm_lipZero_sub_le_of_eq (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x heq φ hφ_norm)

/-- **Zero-shift Pointed Lipschitz Nonlinear Maccone–Pati Corollary on `p`-`LWP(C)` Spaces**:
variant of Corollary 2.7 with `a = 0` and `b = 0`. -/
theorem nonlinear_maccone_pati_lwp_lipZero_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {p C : ℝ} (hlwp : BanachSpace.IsLowerWeakParallelogram X p C)
    {M N : Set X} (A : M → X) (B : N → X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N)
    (φ : LipZeroMap X 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) :
    (1 / 2 ^ (p - 1)) *
      (‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ^ p + C * ‖φ (A ⟨x, hxM⟩ - B ⟨x, hxN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨x, hxM⟩ 0 ^ p + mapUncertainty B ⟨x, hxN⟩ 0 ^ p :=
  lwp_uncertainty_of_dom hlwp A B hxM hxN 0 0 (norm_nonneg _) (norm_nonneg _)
    (norm_lipZero_add_le_of_zero (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x φ hφ_norm)
    (norm_lipZero_sub_le_of_eq (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x rfl φ hφ_norm)

/-- **Bynum–Drew Nonlinear Uncertainty Specialization to `ℓᵖ(ι, ℂ)` (`1 < p < 2`)**:
combining Theorem 2.6 with the Bynum–Drew `2`-`LWP(p - 1)` law
(`lp.isLowerWeakParallelogram_two_sub_one`) yields
`(1 / 2) (‖φ((A + B)x)‖^2 + (p - 1) ‖φ((A - B)x)‖^2) ≤ Δ_x(A, a)^2 + Δ_x(B, b)^2`. -/
theorem nonlinear_maccone_pati_lp_seq_bynum_drew {ι : Type*} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hp2 : p < 2)
    {M N : Set (lp (fun _ : ι ↦ ℂ) (ENNReal.ofReal p))}
    (A : M → lp (fun _ : ι ↦ ℂ) (ENNReal.ofReal p))
    (B : N → lp (fun _ : ι ↦ ℂ) (ENNReal.ofReal p))
    {x : lp (fun _ : ι ↦ ℂ) (ENNReal.ofReal p)} (hxM : x ∈ M) (hxN : x ∈ N) (a b : ℂ)
    (φ : StrongDual ℂ (lp (fun _ : ι ↦ ℂ) (ENNReal.ofReal p)))
    (hφ_norm : ‖φ‖ ≤ 1) (hφ_x : φ x = 0) :
    (1 / 2 : ℝ) *
      (‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ^ 2 + (p - 1) * ‖φ (A ⟨x, hxM⟩ - B ⟨x, hxN⟩)‖ ^ 2) ≤
      mapUncertainty A ⟨x, hxM⟩ a ^ 2 + mapUncertainty B ⟨x, hxN⟩ b ^ 2 := by
  have h := nonlinear_maccone_pati_lwp
    (lp.isLowerWeakParallelogram_two_sub_one ι ℂ hp1 hp2) A B hxM hxN a b φ hφ_norm hφ_x
  simpa only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h

end WeakParallelogramUncertainty

section RademacherTypeUncertainty

private lemma type_uncertainty_of_dom {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {p : ℝ} (hp1 : 1 ≤ p)
    (htype : ∃ C, BanachSpace.HasRademacherTypeP X p C)
    {M N : Set X} (A : M → X) (B : N → X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (a b : ℂ)
    {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂)
    (hdom₁ : r₁ ≤ ‖(A ⟨x, hxM⟩ - a • x) + (B ⟨x, hxN⟩ - b • x)‖)
    (hdom₂ : r₂ ≤ ‖(A ⟨x, hxM⟩ - a • x) - (B ⟨x, hxN⟩ - b • x)‖) :
    (1 / (2 * BanachSpace.rademacherTypePConst X p ^ p)) * (r₁ ^ p + r₂ ^ p) ≤
      mapUncertainty A ⟨x, hxM⟩ a ^ p + mapUncertainty B ⟨x, hxN⟩ b ^ p := by
  obtain ⟨C, hC⟩ := htype
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hTp1 : 1 ≤ BanachSpace.rademacherTypePConst X p :=
    BanachSpace.one_le_rademacherTypePConst hp0 hC
  have hTp_pos : 0 < BanachSpace.rademacherTypePConst X p := zero_lt_one.trans_le hTp1
  have hden_pos : 0 < 2 * BanachSpace.rademacherTypePConst X p ^ p :=
    mul_pos zero_lt_two (Real.rpow_pos_of_pos hTp_pos p)
  set u := A ⟨x, hxM⟩ - a • x
  set v := B ⟨x, hxN⟩ - b • x
  have hrad := BanachSpace.rpow_add_rpow_le_two_mul_rademacherTypePConst_rpow hp0 hC u v
  have h1 : r₁ ^ p ≤ ‖u + v‖ ^ p := Real.rpow_le_rpow hr₁0 hdom₁ hp0.le
  have h2 : r₂ ^ p ≤ ‖u - v‖ ^ p := Real.rpow_le_rpow hr₂0 hdom₂ hp0.le
  calc (1 / (2 * BanachSpace.rademacherTypePConst X p ^ p)) * (r₁ ^ p + r₂ ^ p)
      ≤ (1 / (2 * BanachSpace.rademacherTypePConst X p ^ p)) * (‖u + v‖ ^ p + ‖u - v‖ ^ p) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (one_div_nonneg.2 hden_pos.le)
    _ ≤ (1 / (2 * BanachSpace.rademacherTypePConst X p ^ p)) *
          (2 * BanachSpace.rademacherTypePConst X p ^ p * (‖u‖ ^ p + ‖v‖ ^ p)) :=
        mul_le_mul_of_nonneg_left hrad (one_div_nonneg.2 hden_pos.le)
    _ = mapUncertainty A ⟨x, hxM⟩ a ^ p + mapUncertainty B ⟨x, hxN⟩ b ^ p := by
        simp only [mapUncertainty_apply, u, v]
        field_simp [hden_pos.ne']

/-- **Nonlinear Maccone–Pati Uncertainty Principle on Rademacher Type-`p` Spaces**
(`MACCONE-PATI.tex`, Theorem 2.8): if a nontrivial complex normed space `X` has Rademacher
`p`-type (`1 ≤ p ≤ 2`, `∃ C, BanachSpace.HasRademacherTypeP X p C`) with optimal constant
`T_p(X) = BanachSpace.rademacherTypePConst X p`, then for all `A : M → X`, `B : N → X`,
`x ∈ M ∩ N`, `a, b ∈ ℂ`, and `φ ∈ X*` with `‖φ‖ ≤ 1` and `φ x = 0`,
`(1 / (2 T_p(X)^p)) (‖φ((A + B)x)‖^p + ‖φ((A - B)x)‖^p) ≤ Δ_x(A, a)^p + Δ_x(B, b)^p`. -/
theorem nonlinear_maccone_pati_type {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (htype : ∃ C, BanachSpace.HasRademacherTypeP X p C)
    {M N : Set X} (A : M → X) (B : N → X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (a b : ℂ)
    (φ : StrongDual ℂ X) (hφ_norm : ‖φ‖ ≤ 1) (hφ_x : φ x = 0) :
    (1 / (2 * BanachSpace.rademacherTypePConst X p ^ p)) *
      (‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ^ p + ‖φ (A ⟨x, hxM⟩ - B ⟨x, hxN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨x, hxM⟩ a ^ p + mapUncertainty B ⟨x, hxN⟩ b ^ p := by
  have _ := hp2
  exact type_uncertainty_of_dom hp1 htype A B hxM hxN a b (norm_nonneg _) (norm_nonneg _)
    (norm_dual_add_le (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x a b φ hφ_norm hφ_x)
    (norm_dual_sub_le (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x a b φ hφ_norm hφ_x)

/-- **Pointed Lipschitz Nonlinear Maccone–Pati Corollary on Rademacher Type-`p` Spaces (repaired)**
(`MACCONE-PATI.tex`, Corollary 2.9): under `a + b = 1` together with the repaired equality
hypothesis `a = b`, for every `φ : LipZeroMap X 0 ℂ` with `‖φ‖ ≤ 1` and `φ x = 0`,
`(1 / (2 T_p(X)^p)) (‖φ((A + B)x)‖^p + ‖φ((A - B)x)‖^p) ≤ Δ_x(A, a)^p + Δ_x(B, b)^p`. -/
theorem nonlinear_maccone_pati_type_lipZero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (htype : ∃ C, BanachSpace.HasRademacherTypeP X p C)
    {M N : Set X} (A : M → X) (B : N → X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) {a b : ℂ} (hab : a + b = 1) (heq : a = b)
    (φ : LipZeroMap X 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) (hφ_x : φ x = 0) :
    (1 / (2 * BanachSpace.rademacherTypePConst X p ^ p)) *
      (‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ^ p + ‖φ (A ⟨x, hxM⟩ - B ⟨x, hxN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨x, hxM⟩ a ^ p + mapUncertainty B ⟨x, hxN⟩ b ^ p := by
  have _ := hp2
  exact type_uncertainty_of_dom hp1 htype A B hxM hxN a b (norm_nonneg _) (norm_nonneg _)
    (norm_lipZero_add_le_of_add_eq_one (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x hab φ hφ_norm hφ_x)
    (norm_lipZero_sub_le_of_eq (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x heq φ hφ_norm)

/-- **Zero-shift Pointed Lipschitz Nonlinear Maccone–Pati Corollary on Rademacher Type-`p` Spaces**:
variant of Corollary 2.9 with `a = 0` and `b = 0`. -/
theorem nonlinear_maccone_pati_type_lipZero_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (htype : ∃ C, BanachSpace.HasRademacherTypeP X p C)
    {M N : Set X} (A : M → X) (B : N → X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N)
    (φ : LipZeroMap X 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) :
    (1 / (2 * BanachSpace.rademacherTypePConst X p ^ p)) *
      (‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ^ p + ‖φ (A ⟨x, hxM⟩ - B ⟨x, hxN⟩)‖ ^ p) ≤
      mapUncertainty A ⟨x, hxM⟩ 0 ^ p + mapUncertainty B ⟨x, hxN⟩ 0 ^ p := by
  have _ := hp2
  exact type_uncertainty_of_dom hp1 htype A B hxM hxN 0 0 (norm_nonneg _) (norm_nonneg _)
    (norm_lipZero_add_le_of_zero (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x φ hφ_norm)
    (norm_lipZero_sub_le_of_eq (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x rfl φ hφ_norm)

end RademacherTypeUncertainty

section ArbitraryBanachUncertainty

/-- **First-Order Nonlinear Maccone–Pati Uncertainty Principle on Arbitrary Banach Spaces**
(`MACCONE-PATI.tex`, Theorem 2.10): for any complex normed space `X`, `A : M → X`, `B : N → X`,
`x ∈ M ∩ N`, `a, b ∈ ℂ`, and `φ ∈ X*` with `‖φ‖ ≤ 1` and `φ x = 0`,
`‖φ((A + B)x)‖ ≤ Δ_x(A, a) + Δ_x(B, b)`. -/
theorem nonlinear_maccone_pati_banach {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M N : Set X} (A : M → X) (B : N → X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (a b : ℂ)
    (φ : StrongDual ℂ X) (hφ_norm : ‖φ‖ ≤ 1) (hφ_x : φ x = 0) :
    ‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ≤
      mapUncertainty A ⟨x, hxM⟩ a + mapUncertainty B ⟨x, hxN⟩ b := by
  set u := A ⟨x, hxM⟩ - a • x
  set v := B ⟨x, hxN⟩ - b • x
  calc ‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖
      ≤ ‖u + v‖ := norm_dual_add_le (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x a b φ hφ_norm hφ_x
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ = mapUncertainty A ⟨x, hxM⟩ a + mapUncertainty B ⟨x, hxN⟩ b := rfl

/-- **Pointed Lipschitz First-Order Nonlinear Maccone–Pati Corollary**
(`MACCONE-PATI.tex`, Corollary 2.11): holds verbatim under `a + b = 1` for every
`φ : LipZeroMap X 0 ℂ` with `‖φ‖ ≤ 1` and `φ x = 0`, because the right-hand side involves only
`φ((A + B)x)` and `(a + b) x = x`. -/
theorem nonlinear_maccone_pati_banach_lipZero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {M N : Set X} (A : M → X) (B : N → X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) {a b : ℂ} (hab : a + b = 1)
    (φ : LipZeroMap X 0 ℂ) (hφ_norm : ‖φ‖ ≤ 1) (hφ_x : φ x = 0) :
    ‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ≤
      mapUncertainty A ⟨x, hxM⟩ a + mapUncertainty B ⟨x, hxN⟩ b := by
  set u := A ⟨x, hxM⟩ - a • x
  set v := B ⟨x, hxN⟩ - b • x
  calc ‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖
      ≤ ‖u + v‖ :=
        norm_lipZero_add_le_of_add_eq_one (A ⟨x, hxM⟩) (B ⟨x, hxN⟩) x hab φ hφ_norm hφ_x
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ = mapUncertainty A ⟨x, hxM⟩ a + mapUncertainty B ⟨x, hxN⟩ b := rfl

end ArbitraryBanachUncertainty

section IntendedDomainWitnesses

/-- **Intended-domain non-vacuity witness on `ℓ^(3/2)(ℕ, ℂ)`**: on the infinite-dimensional
non-Hilbert sequence space `X = lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2))`, there exist
subsets `M, N`, nonlinear maps `A : M → X` and `B : N → X`, a point `x ∈ M ∩ N`, scalars `a, b`,
and a nonzero continuous linear functional `φ ∈ X*` with `‖φ‖ ≤ 1` and `φ x = 0` such that
`X` is `2`-`LWP(1/2)` and the Bynum–Drew nonlinear uncertainty inequality is strictly non-trivial
(`0 < LHS ≤ RHS`). -/
theorem nonlinear_maccone_pati_seq_lwp_witness :
    let _ : Fact (1 ≤ ENNReal.ofReal (3 / 2 : ℝ)) := ⟨ENNReal.one_le_ofReal.2 (by norm_num)⟩
    ∃ (M N : Set (lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ))))
      (A : M → lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ)))
      (B : N → lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ)))
      (x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ)))
      (hxM : x ∈ M) (hxN : x ∈ N) (a b : ℂ)
      (φ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ)))),
      BanachSpace.IsLowerWeakParallelogram
        (lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ))) 2 (3 / 2 - 1) ∧
      ‖φ‖ ≤ 1 ∧ φ x = 0 ∧
      0 < (1 / 2 : ℝ) *
        (‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ^ 2 +
          (3 / 2 - 1) * ‖φ (A ⟨x, hxM⟩ - B ⟨x, hxN⟩)‖ ^ 2) ∧
      (1 / 2 : ℝ) *
        (‖φ (A ⟨x, hxM⟩ + B ⟨x, hxN⟩)‖ ^ 2 +
          (3 / 2 - 1) * ‖φ (A ⟨x, hxM⟩ - B ⟨x, hxN⟩)‖ ^ 2) ≤
        mapUncertainty A ⟨x, hxM⟩ a ^ 2 + mapUncertainty B ⟨x, hxN⟩ b ^ 2 := by
  let _ : Fact (1 ≤ ENNReal.ofReal (3 / 2 : ℝ)) := ⟨ENNReal.one_le_ofReal.2 (by norm_num)⟩
  let M : Set (lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ))) := Set.univ
  let N : Set (lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ))) := Set.univ
  let e₀ : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ)) :=
    lp.single (ENNReal.ofReal (3 / 2 : ℝ)) 0 (1 : ℂ)
  let e₁ : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ)) :=
    lp.single (ENNReal.ofReal (3 / 2 : ℝ)) 1 (1 : ℂ)
  let φ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ))) :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ z 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      (fun z ↦ by
        rw [one_mul]
        exact lp.norm_apply_le_norm (by simp) z 1)
  have hφ_norm : ‖φ‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hφ_e₀ : φ e₀ = 0 := by
    change e₀ 1 = 0
    simp [e₀, lp.single_apply]
  have hφ_e₁ : φ e₁ = 1 := by
    change e₁ 1 = 1
    simp [e₁, lp.single_apply]
  let A : M → lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ)) := fun _ ↦ e₁
  let B : N → lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (3 / 2 : ℝ)) := fun _ ↦ e₁
  refine ⟨M, N, A, B, e₀, Set.mem_univ e₀, Set.mem_univ e₀, 0, 0, φ,
    lp.isLowerWeakParallelogram_two_sub_one ℕ ℂ (by norm_num) (by norm_num),
    hφ_norm, hφ_e₀, ?_, ?_⟩
  · have hsum : φ (A ⟨e₀, Set.mem_univ e₀⟩ + B ⟨e₀, Set.mem_univ e₀⟩) = 2 := by
      change φ (e₁ + e₁) = 2
      rw [map_add, hφ_e₁]
      norm_num
    rw [hsum]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    positivity
  · exact nonlinear_maccone_pati_lp_seq_bynum_drew (3 / 2 : ℝ) (by norm_num) (by norm_num)
      A B (Set.mem_univ e₀) (Set.mem_univ e₀) 0 0 φ hφ_norm hφ_e₀

end IntendedDomainWitnesses

end Papers.arxiv_2402_08591
