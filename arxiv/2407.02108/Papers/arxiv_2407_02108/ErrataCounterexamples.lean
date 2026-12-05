module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02108.MomentEquations
public import Papers.arxiv_2407_02108.TempSolverAndNewton

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases

/-!
# Formal Counterexamples for Source Discrepancies #1-#10

Formal counterexamples under standard Lean axioms for items `#1`-`#10` of Olivier Pironneau,
*"Numerical Simulation of Polarized Light and Temperature with a Refractive Interface"*
(`arXiv:2407.02108`, `NotesVRRTE3.tex`).
-/

public section

namespace Papers.arxiv_2407_02108
noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology Interval

/-! ### 1. Literal Source Formulas for Errata #1 and #4 -/

/-- Literal Section 5 `\I(y)` (`NotesVRRTE3.tex:462`) with the spurious factor
$\eta(n_z/n_y)$. -/
def paperCharIntensity {V : Type*} [SMul ℝ V] (n : ℝ → ℝ) (I : ℝ → ℝ → V) (z μ y : ℝ) : V :=
  charSnellCos n z μ y • charIntensity n I z μ y

/-- Definitional unfolding of `paperCharIntensity`. -/
theorem paperCharIntensity_def {V : Type*} [SMul ℝ V] :
    (paperCharIntensity : (ℝ → ℝ) → (ℝ → ℝ → V) → ℝ → ℝ → ℝ → V) =
      fun n I z μ y ↦ charSnellCos n z μ y • charIntensity n I z μ y := (rfl)

/-- Evaluation formula for `paperCharIntensity`. -/
@[simp, grind =] theorem paperCharIntensity_apply {V : Type*} [SMul ℝ V] (n : ℝ → ℝ)
    (I : ℝ → ℝ → V) (z μ y : ℝ) :
    paperCharIntensity n I z μ y = charSnellCos n z μ y • charIntensity n I z μ y := (rfl)

/-- Literal Section 7.1 moment kernel `\eqref{ZZ}` (`NotesVRRTE3.tex:729-746`) using exponent
`i : ℤ` and nested `paperEtaPM`. -/
def paperMomentKernel (Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (nMinus nPlus : ℝ)
    (κ : ℝ → ℝ) (Y _Z : ℝ) (k : ℕ) (i : ℤ) (z z' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if Y < z then if Y < z' then ∫ μ in (0 : ℝ)..1, μ ^ k *
      Real.exp (-∫ y in Y..z, κ y / μ) * Real.exp (-∫ y in Y..z', κ y / μ) * μ ^ i * Xpm μ r c
  else if z' < Y then ∫ μ in (0 : ℝ)..1, let η := snellCos (nPlus / nMinus) μ
    let ηp := paperEtaPM (nPlus / nMinus) (nPlus / nMinus) μ
    μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) * (Real.exp (-∫ y in z'..Y, κ y / ηp) * ηp ^ i *
      Ypm μ r c - Real.exp (-∫ y in z'..Y, κ y / η) * η ^ i * (1 : Matrix _ _ ℝ) r c)
  else 0 else if z < Y then if z' < Y then ∫ μ in (0 : ℝ)..1, μ ^ k *
      Real.exp (-∫ y in z..Y, κ y / μ) * Real.exp (-∫ y in z'..Y, κ y / μ) * μ ^ i * Xmp μ r c
  else if Y < z' then ∫ μ in (0 : ℝ)..1, let η := snellCos (nMinus / nPlus) μ
    let ηm := paperEtaPM (nMinus / nPlus) (nMinus / nPlus) μ
    μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) * (Real.exp (-∫ y in Y..z', κ y / ηm) * ηm ^ i *
      Ymp μ r c - Real.exp (-∫ y in Y..z', κ y / η) * η ^ i * (1 : Matrix _ _ ℝ) r c)
  else 0 else 0

/-- Definitional unfolding of `paperMomentKernel`. -/
theorem paperMomentKernel_def : paperMomentKernel = fun Xpm Ypm Xmp Ymp nMinus nPlus κ Y _Z k i
    z z' ↦ Matrix.of fun r c ↦ if Y < z then if Y < z' then ∫ μ in (0 : ℝ)..1, μ ^ k *
        Real.exp (-∫ y in Y..z, κ y / μ) * Real.exp (-∫ y in Y..z', κ y / μ) * μ ^ i * Xpm μ r c
    else if z' < Y then ∫ μ in (0 : ℝ)..1, let η := snellCos (nPlus / nMinus) μ
      let ηp := paperEtaPM (nPlus / nMinus) (nPlus / nMinus) μ
      μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) * (Real.exp (-∫ y in z'..Y, κ y / ηp) * ηp ^ i *
        Ypm μ r c - Real.exp (-∫ y in z'..Y, κ y / η) * η ^ i * (1 : Matrix _ _ ℝ) r c)
    else 0 else if z < Y then if z' < Y then ∫ μ in (0 : ℝ)..1, μ ^ k *
        Real.exp (-∫ y in z..Y, κ y / μ) * Real.exp (-∫ y in z'..Y, κ y / μ) * μ ^ i * Xmp μ r c
    else if Y < z' then ∫ μ in (0 : ℝ)..1, let η := snellCos (nMinus / nPlus) μ
      let ηm := paperEtaPM (nMinus / nPlus) (nMinus / nPlus) μ
      μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) * (Real.exp (-∫ y in Y..z', κ y / ηm) * ηm ^ i *
        Ymp μ r c - Real.exp (-∫ y in Y..z', κ y / η) * η ^ i * (1 : Matrix _ _ ℝ) r c)
    else 0 else 0 := (rfl)

/-- Entrywise evaluation formula for `paperMomentKernel`. -/
@[simp, grind =] theorem paperMomentKernel_apply
    (Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (Y _Z : ℝ) (k : ℕ) (i : ℤ) (z z' : ℝ) (r c : Fin 2) :
    paperMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y _Z k i z z' r c = if Y < z then
      if Y < z' then ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
        Real.exp (-∫ y in Y..z', κ y / μ) * μ ^ i * Xpm μ r c
      else if z' < Y then ∫ μ in (0 : ℝ)..1, let η := snellCos (nPlus / nMinus) μ
        let ηp := paperEtaPM (nPlus / nMinus) (nPlus / nMinus) μ
        μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) * (Real.exp (-∫ y in z'..Y, κ y / ηp) * ηp ^ i *
          Ypm μ r c - Real.exp (-∫ y in z'..Y, κ y / η) * η ^ i * (1 : Matrix _ _ ℝ) r c)
      else 0 else if z < Y then if z' < Y then ∫ μ in (0 : ℝ)..1, μ ^ k *
          Real.exp (-∫ y in z..Y, κ y / μ) * Real.exp (-∫ y in z'..Y, κ y / μ) * μ ^ i * Xmp μ r c
      else if Y < z' then ∫ μ in (0 : ℝ)..1, let η := snellCos (nMinus / nPlus) μ
        let ηm := paperEtaPM (nMinus / nPlus) (nMinus / nPlus) μ
        μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) * (Real.exp (-∫ y in Y..z', κ y / ηm) * ηm ^ i *
          Ymp μ r c - Real.exp (-∫ y in Y..z', κ y / η) * η ^ i * (1 : Matrix _ _ ℝ) r c)
      else 0 else 0 := (rfl)

/-! ### 2. Private Helpers -/

private lemma eval_fin2 {f : ℝ → Fin 2 → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (i : Fin 2) : (∫ x in a..b, f x) i = ∫ x in a..b, f x i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).intervalIntegral_comp_comm
    hf).symm

private lemma ii_fin2 {f : ℝ → Fin 2 → ℝ} {a b : ℝ} : IntervalIntegrable f volume a b ↔
    ∀ i : Fin 2, IntervalIntegrable (fun x ↦ f x i) volume a b := by
  simp only [intervalIntegrable_iff]; exact integrable_pi_iff

private lemma int_pow (a b : ℝ) (k : ℕ) :
    ∫ x in a..b, x ^ k = (b ^ (k + 1) - a ^ (k + 1)) / (k + 1) := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / (k + 1)) (x ^ k) x :=
    fun x _ ↦ ((hasDerivAt_pow (k + 1) x).div_const _).congr_deriv (by push_cast; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow k).intervalIntegrable a b)]
  ring

private lemma int_ge_Icc {f : ℝ → ℝ} {a b c d eps : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hf : IntervalIntegrable f volume a b) (hnn : ∀ x ∈ Set.Ioc a b, 0 ≤ f x)
    (hlb : ∀ x ∈ Set.Icc c d, eps ≤ f x) : eps * (d - c) ≤ ∫ x in a..b, f x := by
  have hab := hac.trans (hcd.trans hdb)
  have m {p q : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) := hf.mono_set
    (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab]; exact hp)
      (by rw [Set.uIcc_of_le hab]; exact hq))
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩; have hc : c ∈ Set.Icc a b := ⟨hac, hcd.trans hdb⟩
  have hd : d ∈ Set.Icc a b := ⟨hac.trans hcd, hdb⟩; have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have h1 : 0 ≤ ∫ x in a..c, f x := by
    rw [intervalIntegral.integral_of_le hac]; exact MeasureTheory.integral_nonneg_of_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hnn x ⟨hx.1, hx.2.trans hc.2⟩)
  have h2 : eps * (d - c) ≤ ∫ x in c..d, f x := by
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hcd intervalIntegrable_const (m hc hd) hlb
  have h3 : 0 ≤ ∫ x in d..b, f x := by
    rw [intervalIntegral.integral_of_le hdb]; exact MeasureTheory.integral_nonneg_of_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hnn x ⟨hd.1.trans_lt hx.1, hx.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals ((m ha hc).trans (m hc hd)) (m hd hb),
    ← intervalIntegral.integral_add_adjacent_intervals (m ha hc) (m hc hd)]
  linarith

private lemma int_pos_of_Icc {f : ℝ → ℝ} {a b c d eps : ℝ} (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) (heps : 0 < eps) (hf : IntervalIntegrable f volume a b)
    (hnn : ∀ x ∈ Set.Ioc a b, 0 ≤ f x) (hlb : ∀ x ∈ Set.Icc c d, eps ≤ f x) :
    0 < ∫ x in a..b, f x :=
  lt_of_lt_of_le (mul_pos heps (sub_pos.mpr hcd)) (int_ge_Icc hac hcd.le hdb hf hnn hlb)

private lemma aesm_Ioc_ii {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hb : ∀ x ∈ Set.Ioc a b, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  have hio := Measure.integrableOn_of_bounded (μ := volume.restrict (Set.Ioc a b)) (s := Set.univ)
    (by simp [Real.volume_Ioc]) hm (M := C) (by
      rw [Measure.restrict_univ]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simpa [Real.norm_eq_abs] using hb x hx)
  rw [IntegrableOn, Measure.restrict_univ] at hio
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hio

private lemma ii_exp_le {e1 e2 g : ℝ → ℝ} {C : ℝ} (he1 : Measurable e1)
    (hb1 : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, e1 μ ≤ 0) (he2 : Measurable e2)
    (hb2 : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, e2 μ ≤ 0)
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 1)))
    (hgb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |g μ| ≤ C) :
    IntervalIntegrable (fun μ ↦ Real.exp (e1 μ) * Real.exp (e2 μ) * g μ) volume 0 1 :=
  aesm_Ioc_ii zero_le_one (C := C) (((Real.continuous_exp.measurable.comp he1).mul
    (Real.continuous_exp.measurable.comp he2)).aestronglyMeasurable.mul hg) fun μ hμ ↦ by
    have h1 := Real.exp_le_one_iff.mpr (hb1 μ hμ)
    have h2 := Real.exp_le_one_iff.mpr (hb2 μ hμ)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc Real.exp (e1 μ) * Real.exp (e2 μ) * |g μ| ≤ 1 * 1 * C := by gcongr; exact hgb μ hμ
      _ = C := by ring

private lemma ii_exp_half {e2 g : ℝ → ℝ} {C : ℝ} (he2 : Measurable e2)
    (hb2 : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, e2 μ ≤ 0)
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 1)))
    (hgb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |g μ| ≤ C) :
    IntervalIntegrable (fun μ ↦ Real.exp (-1 / (2 * μ)) * Real.exp (e2 μ) * g μ) volume 0 1 :=
  ii_exp_le (by fun_prop) (fun μ hμ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num)
    (by linarith [hμ.1])) he2 hb2 hg hgb

private lemma exp_neg_le_div {c d μ : ℝ} (hμ : 0 < μ) (h : c ≤ d * μ) :
    Real.exp (-d) ≤ Real.exp (-c / μ) :=
  Real.exp_le_exp.mpr (by rw [neg_div, neg_le_neg_iff, div_le_iff₀ hμ]; exact h)

private lemma snell_half_cont : Continuous (snellCos (1 / 2)) := by
  rw [show snellCos (1 / 2) = fun μ ↦ Real.sqrt (1 - (1 / 2) ^ 2 * (1 - μ ^ 2)) from
    funext (snellCos_apply _)]; fun_prop

private lemma one_lt_rt3 : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
private lemma rt13_lt_four : Real.sqrt 13 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma snell_half_bds {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    Real.sqrt 3 / 2 ≤ snellCos (1 / 2) μ ∧ 1 / 2 < snellCos (1 / 2) μ ∧ snellCos (1 / 2) μ ≤ 1 ∧
      (μ < 1 → snellCos (1 / 2) μ < 1) ∧ (μ ≤ 1 / 2 → snellCos (1 / 2) μ ≤ Real.sqrt 13 / 4) := by
  rw [snellCos_apply]
  have h3 : Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h13 : Real.sqrt (13 / 16 : ℝ) = Real.sqrt 13 / 4 := by
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlb : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - (1 / 2) ^ 2 * (1 - μ ^ 2)) :=
    h3 ▸ Real.sqrt_le_sqrt (by nlinarith [sq_nonneg μ])
  exact ⟨hlb, by linarith [hlb, one_lt_rt3], Real.sqrt_le_one.mpr (by nlinarith),
    fun _ ↦ (Real.sqrt_lt' one_pos).mpr (by nlinarith),
    fun _ ↦ h13 ▸ Real.sqrt_le_sqrt
      (show (1 - (1 / 2 : ℝ) ^ 2 * (1 - μ ^ 2)) ≤ 13 / 16 by nlinarith)⟩

private lemma halfMoment_const (a b : ℝ) :
    halfMoment (fun _ : ℝ ↦ ![a, b]) 0 = ![a, b] ∧
      halfMoment (fun _ : ℝ ↦ ![a, b]) 2 = ![a / 3, b / 3] := by
  have hi (k : ℕ) : IntervalIntegrable (fun μ : ℝ ↦ μ ^ k • (![a, b] : Fin 2 → ℝ)) volume (-1) 1 :=
    ((continuous_pow k).smul continuous_const).intervalIntegrable (-1) 1
  refine ⟨?_, ?_⟩ <;> ext i <;>
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul, eval_fin2 (hi _) i]
  · fin_cases i <;> simp [intervalIntegral.integral_const] <;> ring
  · fin_cases i <;> simp [intervalIntegral.integral_mul_const, int_pow] <;> ring

/-! ### 3. Errata #1–#5 -/

/-- Erratum #1 (`NotesVRRTE3.tex:462`): the literal characteristic intensity
`\I(y) = \eta(n_z/n_y) \vI(y, \mathrm{sign}(\mu)\eta(n_z/n_y))` introduces a spurious factor
`charSnellCos n z μ 0 = 1/2` on the boundary term. -/
theorem erratum_01_charIntensity_extra_eta :
    let κ : ℝ → ℝ := fun _ ↦ 1; let n : ℝ → ℝ := fun _ ↦ 1
    let I0 : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]; let S : ℝ → ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
    pcBranchForward κ I0 S 0 (1 / 2) (1 / 2) 0 = Real.exp (-1) ∧
      (attenuation κ n (1 / 2) (1 / 2) 0 (1 / 2) •
        paperCharIntensity n (fun _ ↦ I0) (1 / 2) (1 / 2) 0) 0 = (1 / 2 : ℝ) * Real.exp (-1) ∧
      charSnellCos n (1 / 2) (1 / 2) 0 * pcBranchForward κ I0 S 0 (1 / 2) (1 / 2) 0 =
        (1 / 2 : ℝ) * Real.exp (-1) ∧ (1 / 2 : ℝ) * Real.exp (-1) ≠ Real.exp (-1) := by
  have hcs (y : ℝ) : charSnellCos (fun _ ↦ 1) (1 / 2) (1 / 2) y = 1 / 2 := by
    rw [charSnellCos_apply, div_one, snellCos_one (by norm_num)]
  have hpbf : pcBranchForward (fun _ ↦ 1) (fun _ ↦ ![1, 0]) (fun _ _ ↦ 0) 0 (1 / 2) (1 / 2) 0 =
      Real.exp (-1) := by simp [pcBranchForward_apply]
  refine ⟨hpbf, ?_, by rw [hcs, hpbf], by linarith [Real.exp_pos (-1)]⟩
  rw [paperCharIntensity_apply, charIntensity_apply, hcs]; simp [attenuation_apply]; ring

/-- Erratum #2 (`NotesVRRTE3.tex:207, 419`): along `n(y) = 1 + y/4`, the literal divergence-form
PDE `\eqref{vrte}` requires the integrating factor `(n z / n z')^2` from
`char_pde_divForm_solve_forward`; omitting it in `\eqref{gensolpm}` yields a strictly smaller
value at `z = 1, μ = 4/5`. -/
theorem erratum_02_vrte_divForm_extra_factor :
    let n : ℝ → ℝ := fun y ↦ 1 + y / 4; let n' : ℝ → ℝ := fun _ ↦ 1 / 4
    let κ : ℝ → ℝ := fun _ ↦ 1; let I : ℝ → ℝ → Fin 2 → ℝ := fun y _ ↦ ((1 + y / 4) ^ 2) • ![1, 0]
    let S : ℝ → ℝ → Fin 2 → ℝ := fun y _ ↦ ((1 + y / 4) ^ 2) • ![1, 0]
    let Iz : ℝ → Fin 2 → ℝ := fun y ↦ (2 * (1 + y / 4) * (1 / 4)) • ![1, 0]
    let Iμ : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let gensolPaper : Fin 2 → ℝ :=
      Real.exp (-∫ y in (0 : ℝ)..1, κ y / charAngle n 1 (4 / 5) y) •
          I 0 (charAngle n 1 (4 / 5) 0) +
        ∫ z' in (0 : ℝ)..1, Real.exp (-∫ y in z'..1, κ y / charAngle n 1 (4 / 5) y) •
          ((charAngle n 1 (4 / 5) z')⁻¹ • S z' (charAngle n 1 (4 / 5) z'))
    (∀ y ∈ Set.Ioo (0 : ℝ) 1, let ωy := charAngle n 1 (4 / 5) y
      ωy • Iz y + (n' y / n y) • ((1 - ωy ^ 2) • Iμ y - (2 * ωy) • I y ωy) +
        κ y • I y ωy = S y ωy) ∧
      I 1 (4 / 5) 0 = (5 / 4 : ℝ) ^ 2 ∧ gensolPaper 0 < (5 / 4 : ℝ) ^ 2 := by
  intro n n' κ I S Iz Iμ gensolPaper; let ω := charAngle n 1 (4 / 5)
  have hn_ne : ∀ y ∈ Set.Icc (0 : ℝ) 1, n y ≠ 0 := fun y hy ↦ by dsimp [n]; linarith [hy.1]
  have hrad : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - (n 1 / n y) ^ 2 * (1 - (4 / 5 : ℝ) ^ 2) :=
    fun y hy ↦ by
      have h0 : 0 ≤ n 1 / n y := div_nonneg (by norm_num [n]) (by dsimp [n]; linarith [hy.1])
      have h1 : n 1 / n y ≤ 5 / 4 := (div_le_iff₀ (by dsimp [n]; linarith [hy.1])).mpr
        (by dsimp [n]; linarith [hy.1])
      nlinarith [sq_nonneg (n 1 / n y)]
  have hn_c : ContinuousOn n (Set.Icc 0 1) := by dsimp [n]; fun_prop
  have hω_e (y : ℝ) : ω y = Real.sqrt (1 - (n 1 / n y) ^ 2 * (1 - (4 / 5 : ℝ) ^ 2)) := by
    rw [show ω y = charAngle n 1 (4 / 5) y from rfl, charAngle_of_nonneg (by norm_num),
      charSnellCos_apply, snellCos_apply]
  have hω_c : ContinuousOn ω (Set.Icc 0 1) := (ContinuousOn.sqrt (continuousOn_const.sub
    (((continuousOn_const.div hn_c hn_ne).pow 2).mul_const _))).congr fun y _ ↦ hω_e y
  have hω_p : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < ω y := fun y hy ↦ hω_e y ▸ Real.sqrt_pos.mpr (hrad y hy)
  have hI_fd : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasFDerivAt (Function.uncurry I)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Iz y) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Iμ y)) (y, ω y) := fun y _ ↦ by
    have hg : HasDerivAt (fun t : ℝ ↦ (1 + t / 4) ^ 2) (2 * (1 + y / 4) * (1 / 4)) y :=
      ((((hasDerivAt_id' y).div_const 4).const_add 1).pow 2).congr_deriv (by simp)
    refine ((hg.hasFDerivAt.comp (y, ω y) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).smul_const
      (![1, 0] : Fin 2 → ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    ext i; fin_cases i <;> simp [Iz, Iμ]
  have hpde : ∀ y ∈ Set.Ioo (0 : ℝ) 1, let ωy := ω y; ωy • Iz y + (n' y / n y) •
      ((1 - ωy ^ 2) • Iμ y - (2 * ωy) • I y ωy) + κ y • I y ωy = S y ωy := fun y hy ↦ by
    dsimp only; have h4 : 4 + y ≠ 0 := by linarith [hy.1]
    ext i; fin_cases i <;> (dsimp [I, S, Iz, Iμ, n, n', κ]; simp)
    field_simp [h4]; ring
  have hsol := congr_fun (char_pde_divForm_solve_forward (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 4 / 5) hrad hn_ne hn_c
    (fun y _ ↦ ((hasDerivAt_id y).div_const 4).const_add 1)
    (continuousOn_const : ContinuousOn κ (Set.Icc 0 1)) (by dsimp [S]; fun_prop)
    (by dsimp [I]; fun_prop) hI_fd hpde) 0
  have hκω : IntervalIntegrable (fun y ↦ κ y / ω y) volume 0 1 :=
    (continuousOn_const.div hω_c fun y hy ↦ (hω_p y hy).ne').intervalIntegrable_of_Icc (by norm_num)
  have hΦ : ContinuousOn (fun z' ↦ ∫ y in z'..1, κ y / ω y) (Set.Icc 0 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hκω
      (by rw [Set.uIcc_of_le zero_le_one]; exact Set.right_mem_Icc.mpr zero_le_one)
    rw [Set.uIcc_of_le zero_le_one] at h1
    exact h1.neg.congr fun z' _ ↦ intervalIntegral.integral_symm 1 z'
  have hv (s : ℝ → ℝ) (hs : ContinuousOn s (Set.Icc 0 1)) : IntervalIntegrable (fun z' ↦
      (s z' * Real.exp (-∫ y in z'..1, κ y / ω y)) • ((ω z')⁻¹ • S z' (ω z'))) volume 0 1 :=
    ((hs.mul (Real.continuous_exp.comp_continuousOn hΦ.neg)).smul ((hω_c.inv₀ fun y hy ↦
      (hω_p y hy).ne').smul (by dsimp [S]; fun_prop))).intervalIntegrable_of_Icc (by norm_num)
  have hvP := hv (fun _ ↦ 1) continuousOn_const
  have hvT := hv (fun z' ↦ (n 1 / n z') ^ 2) ((continuousOn_const.div hn_c hn_ne).pow 2)
  have hint_le : (∫ z' in (0 : ℝ)..1, Real.exp (-∫ y in z'..1, κ y / ω y) *
      ((ω z')⁻¹ * S z' (ω z') 0)) ≤ ∫ z' in (0 : ℝ)..1, (n 1 / n z') ^ 2 *
        Real.exp (-∫ y in z'..1, κ y / ω y) * ((ω z')⁻¹ * S z' (ω z') 0) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((ii_fin2.mp hvP 0).congr_ae (ae_of_all _ fun _ ↦ by simp))
      ((ii_fin2.mp hvT 0).congr_ae (ae_of_all _ fun _ ↦ by simp [mul_assoc])) fun z' hz' ↦ ?_
    have h1le : 1 ≤ n 1 / n z' :=
      (one_le_div (by dsimp [n]; linarith [hz'.1])).mpr (by dsimp [n]; linarith [hz'.2])
    have hrest : 0 ≤ Real.exp (-∫ y in z'..1, κ y / ω y) * ((ω z')⁻¹ * S z' (ω z') 0) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (inv_nonneg.mpr (hω_p z' hz').le)
        (by dsimp [S]; positivity))
    nlinarith [show 1 ≤ (n 1 / n z') ^ 2 by nlinarith]
  have hI10 : I 1 (4 / 5) 0 = (5 / 4 : ℝ) ^ 2 := by norm_num [I]
  refine ⟨hpde, hI10, ?_⟩
  rw [← hI10, hsol]; simp only [gensolPaper, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hvP0 := eval_fin2 hvP 0; have hvT0 := eval_fin2 hvT 0
  simp only [one_mul, Pi.smul_apply, smul_eq_mul] at hvP0 hvT0
  rw [hvP0, hvT0, show I 0 (ω 0) 0 = 1 by norm_num [I], mul_one, mul_one]
  have hr : (1 : ℝ) < (n 1 / n 0) ^ 2 := by norm_num [n]
  nlinarith [Real.exp_pos (-∫ y in (0 : ℝ)..1, κ y / ω y)]

/-- Erratum #3 (`NotesVRRTE3.tex:623, 734, 742, 785, 804`): `paperEtaPM (1/2) (1/2) (1/2)`
nests `snellCos` inside itself, yielding `√61/8 ≠ √13/4 = snellCos (1/2) (1/2)`. -/
theorem erratum_03_paperEtaPM_nested_snellCos :
    paperEtaPM (1 / 2) (1 / 2) (1 / 2) = Real.sqrt 61 / 8 ∧
      snellCos (1 / 2) (1 / 2) = Real.sqrt 13 / 4 ∧
      paperEtaPM (1 / 2) (1 / 2) (1 / 2) ≠ snellCos (1 / 2) (1 / 2) := by
  have hsc : snellCos (1 / 2) (1 / 2) = Real.sqrt 13 / 4 := by
    rw [snellCos_apply, show (1 : ℝ) - (1 / 2) ^ 2 * (1 - (1 / 2) ^ 2) = 13 / 16 by norm_num,
      Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpm : paperEtaPM (1 / 2) (1 / 2) (1 / 2) = Real.sqrt 61 / 8 := by
    rw [paperEtaPM_apply, hsc,
      show (1 : ℝ) - (1 / 2) ^ 2 * (1 - (Real.sqrt 13 / 4) ^ 2) = 61 / 64 by
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]; norm_num,
      Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hpm, hsc, fun heq ↦ ?_⟩
  have hsq := congr_arg (· ^ 2) (hpm ▸ hsc ▸ heq)
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 61),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)] at hsq; norm_num at hsq


private lemma fresnel2_ii (p : ℤ) {z' : ℝ} (hz' : 1 ≤ z') (hp : p = -1 ∨ p = 0) :
    IntervalIntegrable (fun μ : ℝ ↦ Real.exp (-1 / (2 * μ)) * Real.exp (-(z' - 1) / μ) *
      (μ ^ p * fresnelXDiag 2 μ 0 0)) volume 0 1 ∧
    ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |Real.exp (-1 / (2 * μ)) * Real.exp (-(z' - 1) / μ) *
      (μ ^ p * fresnelXDiag 2 μ 0 0)| ≤ 2 := by
  have hb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |Real.exp (-1 / (2 * μ)) * Real.exp (-(z' - 1) / μ) *
      (μ ^ p * fresnelXDiag 2 μ 0 0)| ≤ 2 := fun μ hμ ↦ by
    have hbX := fresnelXDiag_abs_le_one (by norm_num : (0 : ℝ) < 2) hμ 0 0
    have he2 : Real.exp (-(z' - 1) / μ) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hz')) hμ.1.le)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (zpow_nonneg hμ.1.le p)]
    rcases hp with rfl | rfl
    · have he : 1 / (2 * μ) ≤ Real.exp (1 / (2 * μ)) := by
        linarith [Real.add_one_le_exp (1 / (2 * μ))]
      have hrec : Real.exp (-1 / (2 * μ)) * μ⁻¹ ≤ 2 := by
        rw [show (-1 : ℝ) / (2 * μ) = -(1 / (2 * μ)) by ring, Real.exp_neg]
        refine (mul_le_mul_of_nonneg_right
          (inv_anti₀ (div_pos one_pos (by linarith [hμ.1])) he)
          (inv_nonneg.mpr hμ.1.le)).trans_eq ?_
        field_simp [hμ.1.ne']
      calc Real.exp (-1 / (2 * μ)) * Real.exp (-(z' - 1) / μ) *
            (μ ^ (-1 : ℤ) * |fresnelXDiag 2 μ 0 0|)
          = (Real.exp (-1 / (2 * μ)) * μ⁻¹) *
              (Real.exp (-(z' - 1) / μ) * |fresnelXDiag 2 μ 0 0|) := by
              rw [_root_.zpow_neg_one]; ring
        _ ≤ 2 * (1 * 1) := by gcongr
        _ = 2 := by ring
    · have he1 : Real.exp (-1 / (2 * μ)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [hμ.1]))
      rw [zpow_zero, one_mul]
      calc Real.exp (-1 / (2 * μ)) * Real.exp (-(z' - 1) / μ) * |fresnelXDiag 2 μ 0 0|
          ≤ 1 * 1 * 1 := by gcongr
        _ ≤ 2 := by norm_num
  have hm : Measurable (fun μ : ℝ ↦ Real.exp (-1 / (2 * μ)) * Real.exp (-(z' - 1) / μ) *
      (μ ^ p * fresnelXDiag 2 μ 0 0)) :=
    (((Real.continuous_exp.measurable.comp (measurable_const.div
      (measurable_const.mul measurable_id))).mul (Real.continuous_exp.measurable.comp
        (measurable_const.div measurable_id))).mul
      ((measurable_id.pow_const p).mul (measurable_fresnelXDiag 2 0 0)))
  exact ⟨aesm_Ioc_ii zero_le_one (C := 2) hm.aestronglyMeasurable hb, hb⟩

private lemma fresnel2_eval {z' : ℝ} (hz' : 1 < z') :
    (fresnelMomentKernel (fresnelXDiag (2 / 1)) (fresnelYDiag (2 / 1))
      (fresnelXDiag (1 / 2)) (fresnelYDiag (1 / 2)) 1 2 (fun _ ↦ 1) 1 2 0 (-1) (3 / 2) z' *ᵥ
        ![(1 : ℝ), 0]) 0 = ∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) *
          Real.exp (-(z' - 1) / μ) * (μ ^ (-1 : ℤ) * fresnelXDiag 2 μ 0 0) ∧
    (paperMomentKernel (fresnelXDiag (2 / 1)) (fresnelYDiag (2 / 1))
      (fresnelXDiag (1 / 2)) (fresnelYDiag (1 / 2)) 1 2 (fun _ ↦ 1) 1 2 0 0 (3 / 2) z' *ᵥ
        ![(1 : ℝ), 0]) 0 = ∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) *
          Real.exp (-(z' - 1) / μ) * (μ ^ (0 : ℤ) * fresnelXDiag 2 μ 0 0) := by
  have hd : fresnelMomentKernel (fresnelXDiag (2 / 1)) (fresnelYDiag (2 / 1))
      (fresnelXDiag (1 / 2)) (fresnelYDiag (1 / 2)) 1 2 (fun _ ↦ 1) 1 2 0 (-1) (3 / 2) z' 0 1 = 0 :=
    fresnelMomentKernel_diag_off_diag (fun _ _ _ h ↦ fresnelXDiag_off_diag h)
      (fun _ _ _ h ↦ fresnelYDiag_off_diag h) (fun _ _ _ h ↦ fresnelXDiag_off_diag h)
      (fun _ _ _ h ↦ fresnelYDiag_off_diag h) 1 2 _ 1 2 0 (-1) (3 / 2) z' (by decide)
  constructor <;>
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    first | rw [fresnelMomentKernel_apply] | rw [paperMomentKernel_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hz' h)]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun μ _ ↦ ?_
    simp only [pow_zero, one_mul, div_one, intervalIntegral.integral_const, smul_eq_mul]
    rw [show (3 / 2 - 1 : ℝ) * (1 / μ) = 1 / (2 * μ) by ring,
      show (z' - 1) * (1 / μ) = (z' - 1) / μ by ring, neg_div, neg_div]; ring

/-- Erratum #4 (`NotesVRRTE3.tex:723, 729-746`): `\eqref{ZZ}` omits `-1` in the exponent `η^{i-1}`
(evaluating `i = 0` instead of `p = -1` for `S_0`), strictly underestimating the Fresnel kernel
contribution. -/
theorem erratum_04_paperMomentKernel_exponent_and_eta :
    let Xpm := fresnelXDiag (2 / 1); let Ypm := fresnelYDiag (2 / 1)
    let Xmp := fresnelXDiag (1 / 2); let Ymp := fresnelYDiag (1 / 2)
    let κ : ℝ → ℝ := fun _ ↦ 1; let n := pcRefractiveIndex 1 2 1
    let I0 : ℝ → Fin 2 → ℝ := fun _ ↦ 0; let IZ : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let S0 : ℝ → Fin 2 → ℝ := fun z' ↦ if z' ≤ 1 then 0 else ![1, 0]
    let S2 : ℝ → Fin 2 → ℝ := fun _ ↦ 0; let S := fun z' μ' ↦ S0 z' + (μ' ^ 2) • S2 z'
    let I := gensolCombined κ n I0 IZ S (fresnelJumpIlIr 1 2 κ I0 IZ S 1 2) 1 2 (3 / 2)
    let Idirect := gensolDirect κ n I0 IZ S 2 (3 / 2)
    halfMoment I 0 0 - halfMoment Idirect 0 0 = (1 / 2 : ℝ) * ∫ z' in (0 : ℝ)..2,
        (fresnelMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 (-1) (3 / 2) z' *ᵥ S0 z') 0 ∧
      (1 / 2 : ℝ) * ∫ z' in (0 : ℝ)..2,
          (paperMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 0 (3 / 2) z' *ᵥ S0 z') 0 <
        (1 / 2 : ℝ) * ∫ z' in (0 : ℝ)..2,
          (fresnelMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 (-1) (3 / 2) z' *ᵥ S0 z') 0 := by
  intro Xpm Ypm Xmp Ymp κ n I0 IZ S0 S2 S I Idirect
  have hS0m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 2)) :=
    fun j ↦ ((measurable_const (a := (![1, 0] : Fin 2 → ℝ) j)).indicator
      (measurableSet_Ioi (a := (1 : ℝ)))).aestronglyMeasurable.congr (ae_of_all _ fun z' ↦ by
        by_cases hz' : z' ≤ 1 <;> simp [S0, hz', lt_of_not_ge])
  have hS_b : ∀ z' ∈ Set.Ioc (0 : ℝ) 2, ∀ j, |S0 z' j| ≤ 1 ∧ |S2 z' j| ≤ 1 :=
    fun z' _ j ↦ by dsimp [S0, S2]; split_ifs <;> fin_cases j <;> norm_num
  have hn_pc : (∀ y, y < 1 → n y = 1) ∧ (∀ y, 1 < y → n y = 2) :=
    ⟨fun _ hy ↦ pcRefractiveIndex_lt hy, fun _ hy ↦ pcRefractiveIndex_gt hy⟩
  have hz_mem : (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2 := Or.inr ⟨by norm_num, by norm_num⟩
  have hcomb := halfMoment_gensolCombined_ilIr_eq (CB := 0) (CS := 1) zero_lt_one one_lt_two
    hz_mem zero_lt_one zero_lt_two hn_pc Even.zero zero_lt_one (fun _ _ ↦ le_rfl)
    intervalIntegrable_const (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun _ _ _ ↦ by simp [I0]) (fun _ _ _ ↦ by simp [IZ]) (fun _ _ _ ↦ rfl) hS0m
    (fun _ ↦ aestronglyMeasurable_const) hS_b (k := 0) (κ := κ) (n := n) (I0 := I0) (IZ := IZ)
    (S0 := S0) (S2 := S2) (S := S) 0
  have hsys := gensolDirect_moment_system (CB := 0) (CS := 1) zero_lt_one one_lt_two hz_mem
    zero_lt_one zero_lt_two hn_pc Even.zero zero_lt_one (fun _ _ ↦ le_rfl) intervalIntegrable_const
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun _ _ _ ↦ by simp [I0])
    (fun _ _ _ ↦ by simp [IZ]) (fun _ _ _ ↦ rfl) hS0m (fun _ ↦ aestronglyMeasurable_const)
    hS_b (k := 0) (κ := κ) (n := n) (I0 := I0) (IZ := IZ) (S0 := S0) (S2 := S2) (S := S)
  have hd0 : directBoundaryMoment κ n I0 IZ 2 0 (3 / 2) 0 = 0 := by
    simp [directBoundaryMoment_apply, I0, IZ]
  have hα0 : fresnelBoundaryMoment Xpm Ypm Xmp Ymp 1 2 κ I0 IZ 1 2 0 (3 / 2) 0 = 0 := by
    simp [fresnelBoundaryMoment_apply, I0, IZ]
  let F : ℤ → ℝ → ℝ → ℝ := fun p z' μ ↦
    Real.exp (-1 / (2 * μ)) * Real.exp (-(z' - 1) / μ) * (μ ^ p * fresnelXDiag 2 μ 0 0)
  have hint_piece (p : ℤ) (hp : p = -1 ∨ p = 0) (K : ℝ → ℝ) (hK0 : ∀ z' ≤ 1, K z' = 0)
      (hK1 : ∀ z' > 1, K z' = ∫ μ in (0 : ℝ)..1, F p z' μ) : IntervalIntegrable K volume 0 2 := by
    have hF_c : ContinuousOn (fun z' ↦ ∫ μ in (0 : ℝ)..1, F p z' μ) (Set.Icc 1 2) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ (2 : ℝ))
        (fun z' hz' ↦ (fresnel2_ii p hz'.1 hp).1.1.aestronglyMeasurable)
        (fun z' hz' ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ ↦
          by rw [Real.norm_eq_abs]; exact (fresnel2_ii p hz'.1 hp).2 μ hμ)
        ((intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (2 : ℝ)) volume 0 1).1)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun μ _ ↦
          (by fun_prop : Continuous fun z' : ℝ ↦ Real.exp (-1 / (2 * μ)) *
            Real.exp (-(z' - 1) / μ) * (μ ^ p * fresnelXDiag 2 μ 0 0)).continuousOn)
    exact ((IntervalIntegrable.zero :
        IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1).congr_uIoo fun z' hz' ↦ by
          rw [Set.uIoo_of_le zero_le_one] at hz'; exact (hK0 z' hz'.2.le).symm).trans
      ((hF_c.intervalIntegrable_of_Icc (by norm_num)).congr_uIoo fun z' hz' ↦ by
        rw [Set.uIoo_of_le (by norm_num)] at hz'; exact (hK1 z' hz'.1).symm)
  have hi_true := hint_piece (-1) (Or.inl rfl)
    (fun z' ↦ (fresnelMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 (-1) (3 / 2) z' *ᵥ S0 z') 0)
    (fun z' hz ↦ by simp [S0, hz]) fun z' hz ↦ by
      rw [show S0 z' = ![1, 0] from ite_eq_right_iff.mpr fun h ↦ absurd h hz.not_ge]
      exact (fresnel2_eval hz).1
  have hi_paper := hint_piece 0 (Or.inr rfl)
    (fun z' ↦ (paperMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 0 (3 / 2) z' *ᵥ S0 z') 0)
    (fun z' hz ↦ by simp [S0, hz]) fun z' hz ↦ by
      rw [show S0 z' = ![1, 0] from ite_eq_right_iff.mpr fun h ↦ absurd h hz.not_ge]
      exact (fresnel2_eval hz).2
  have hdir0 : IntervalIntegrable (fun z' ↦ directKernel κ n 0 (-1) (3 / 2) z' * S0 z' 0)
      volume 0 2 := (ii_fin2.mp hsys.2.1 0).congr_ae (ae_of_all _ fun z' ↦ by simp [S2])
  constructor
  · have hdir : halfMoment Idirect 0 0 =
        (1 / 2 : ℝ) * ∫ z' in (0 : ℝ)..2, directKernel κ n 0 (-1) (3 / 2) z' * S0 z' 0 := by
      rw [halfMoment_apply, hsys.2.2.1]; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hd0,
        zero_add, eval_fin2 hsys.2.1 0]
      exact congr_arg ((1 / 2 : ℝ) * ·) (intervalIntegral.integral_congr fun z' _ ↦ by simp [S2])
    have hd01 (z' : ℝ) :
        fresnelMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 (-1) (3 / 2) z' 0 1 = 0 :=
      fresnelMomentKernel_diag_off_diag (fun _ _ _ h ↦ fresnelXDiag_off_diag h)
        (fun _ _ _ h ↦ fresnelYDiag_off_diag h) (fun _ _ _ h ↦ fresnelXDiag_off_diag h)
        (fun _ _ _ h ↦ fresnelYDiag_off_diag h) 1 2 κ 1 2 0 (-1) (3 / 2) z' (by decide)
    dsimp only [Xpm, Ypm, Xmp, Ymp, κ, n] at hα0
    rw [hd0, hα0, add_zero, mul_zero, zero_add] at hcomb
    rw [hcomb, hdir, ← mul_sub]; congr 1
    rw [sub_eq_iff_eq_add, ← intervalIntegral.integral_add hi_true hdir0]
    refine intervalIntegral.integral_congr fun z' _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd01 z', zero_mul, add_zero, S2, S0,
      Xpm, Ypm, Xmp, Ymp, κ, n]
    by_cases hz' : z' ≤ 1
    · simp only [hz', ↓reduceIte, Pi.zero_apply, mul_zero, add_zero]
    · simp only [hz', ↓reduceIte, Matrix.cons_val_zero, Pi.zero_apply, mul_one, mul_zero,
        add_zero]
      exact add_comm _ _
  · refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    rw [← sub_pos, ← intervalIntegral.integral_sub hi_true hi_paper]
    let D : ℝ → ℝ → ℝ := fun z' μ ↦ Real.exp (-1 / (2 * μ)) * Real.exp (-(z' - 1) / μ) *
      ((μ⁻¹ - 1) * fresnelXDiag 2 μ 0 0)
    have hFD (z' μ : ℝ) : F (-1) z' μ - F 0 z' μ = D z' μ := by
      dsimp [F, D]; rw [_root_.zpow_neg_one, zpow_zero]; ring
    have hdiff (z' : ℝ) (hz1 : 1 < z') :
        (fresnelMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 (-1) (3 / 2) z' *ᵥ S0 z') 0 -
          (paperMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 0 (3 / 2) z' *ᵥ S0 z') 0 =
        ∫ μ in (0 : ℝ)..1, D z' μ := by
      rw [show S0 z' = ![1, 0] from ite_eq_right_iff.mpr fun h ↦ absurd h hz1.not_ge,
        (fresnel2_eval hz1).1, (fresnel2_eval hz1).2, ← intervalIntegral.integral_sub
          (fresnel2_ii (-1) hz1.le (Or.inl rfl)).1 (fresnel2_ii 0 hz1.le (Or.inr rfl)).1]
      exact intervalIntegral.integral_congr fun μ _ ↦ hFD z' μ
    have hnn_in (z' μ : ℝ) (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ D z' μ := mul_nonneg (mul_nonneg
      (Real.exp_pos _).le (Real.exp_pos _).le) (mul_nonneg (sub_nonneg.mpr
        ((one_le_inv₀ hμ.1).mpr hμ.2)) (fresnelXDiag_entry_nonneg (by norm_num) hμ.1 hμ.2 0 0))
    refine int_pos_of_Icc (a := 0) (b := 2) (c := 3 / 2) (d := 2) (by norm_num) (by norm_num)
      le_rfl (by positivity : 0 < Real.exp (-2) * Real.exp (-4) * (1 / 4)) (hi_true.sub hi_paper)
      (fun z' _ ↦ by
        by_cases hz1 : z' ≤ 1
        · simp [S0, hz1]
        · rw [hdiff z' (lt_of_not_ge hz1), intervalIntegral.integral_of_le zero_le_one]
          exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc (hnn_in z')))
      fun z' hz' ↦ ?_
    rw [hdiff z' (by linarith [hz'.1]), show Real.exp (-2) * Real.exp (-4) * (1 / 4) =
      (Real.exp (-2) * Real.exp (-4)) * (1 / 2 - 1 / 4) by ring]
    refine int_ge_Icc (a := 0) (b := 1) (c := 1 / 4) (d := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (((fresnel2_ii (-1) (by linarith [hz'.1]) (Or.inl rfl)).1.sub
        (fresnel2_ii 0 (by linarith [hz'.1]) (Or.inr rfl)).1).congr_ae
        (ae_of_all _ fun μ ↦ hFD z' μ)) (hnn_in z') fun μ hμ ↦ ?_
    have hμpos : 0 < μ := by linarith [hμ.1]
    have hcrit : μ < criticalCos 2 := by
      rw [criticalCos_apply]; exact (Real.lt_sqrt hμpos.le).mpr (by nlinarith [hμ.1, hμ.2])
    have hX1 : fresnelXDiag 2 μ 0 0 = 1 := by
      rw [(fresnelDiag_of_totalReflection (by norm_num : (1 : ℝ) < 2) hcrit).1]; simp
    have h1 := exp_neg_le_div (c := 1) (d := 2) (μ := 2 * μ) (by linarith) (by linarith [hμ.1])
    have h2 := exp_neg_le_div (c := z' - 1) (d := 4) (μ := μ) hμpos (by nlinarith [hμ.1, hz'.2])
    have hinv : 1 ≤ μ⁻¹ - 1 := by
      have : 2 ≤ μ⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hμpos).mpr (by linarith [hμ.2])
      linarith
    dsimp [D]; rw [hX1, mul_one, show (-1 : ℝ) / (2 * μ) = -(1 : ℝ) / (2 * μ) by ring]
    simpa using mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le) hinv
      zero_le_one (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-- Erratum #5 (`NotesVRRTE3.tex:778`): for unpolarized blackbody boundary light entering from
above (`nMinus = 2, nPlus = 1`), the Fresnel boundary moment vector `\boldsymbol{\alpha}^0(z)`
has strictly negative (nonzero) polarization component `Q`. -/
theorem erratum_05_boundary_polarization_nonzero :
    let κ : ℝ → ℝ := fun _ ↦ 1; let I0 : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let IZ : ℝ → Fin 2 → ℝ := fun μ ↦ ![-μ, 0]
    let Xpm := fresnelX2 (1 / 2); let Ypm := fresnelY2 (1 / 2)
    let Xmp := fresnelX2 2; let Ymp := fresnelY2 2
    (∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      fresnelX2 (1 / 2) μ 1 0 = fresnelReflA (1 / 2) μ - fresnelReflB (1 / 2) μ ∧
        fresnelX2 (1 / 2) μ 1 0 < 0) ∧
      fresnelBoundaryMoment Xpm Ypm Xmp Ymp 2 1 κ I0 IZ 1 2 0 (3 / 2) 1 < 0 ∧
      fresnelBoundaryMoment Xpm Ypm Xmp Ymp 2 1 κ I0 IZ 1 2 0 (3 / 2) 1 ≠ 0 := by
  intro κ I0 IZ Xpm Ypm Xmp Ymp
  have hdiff : ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      fresnelX2 (1 / 2) μ 1 0 = fresnelReflA (1 / 2) μ - fresnelReflB (1 / 2) μ ∧
        fresnelReflA (1 / 2) μ - fresnelReflB (1 / 2) μ =
          -(9 / 16 : ℝ) * μ * snellCos (1 / 2) μ * (1 - μ ^ 2) /
            ((μ + 1 / 2 * snellCos (1 / 2) μ) ^ 2 * (1 / 2 * μ + snellCos (1 / 2) μ) ^ 2) := by
    intro μ hμ; let η := snellCos (1 / 2) μ
    have heq : fresnelX2 (1 / 2) μ 1 0 = fresnelReflA (1 / 2) μ - fresnelReflB (1 / 2) μ := by
      rw [fresnelX2_apply, fresnelX_of_le_one (by norm_num)]; simp
    have hA : (μ + 1 / 2 * η) ^ 2 ≠ 0 := pow_ne_zero 2 (fresnelDenomA_pos (by norm_num) hμ.1).ne'
    have hB : (1 / 2 * μ + η) ^ 2 ≠ 0 := pow_ne_zero 2 (fresnelDenomB_pos (by norm_num) hμ.1).ne'
    have hη2 : η ^ 2 = 1 - (1 / 2 : ℝ) ^ 2 * (1 - μ ^ 2) := by
      dsimp [η]; rw [snellCos_apply, Real.sq_sqrt (by nlinarith [hμ.1, hμ.2])]
    refine ⟨heq, ?_⟩; rw [fresnelReflA_apply, fresnelReflB_apply, div_pow, div_pow,
      ← mul_div_assoc, ← mul_div_assoc, div_sub_div _ _ hA hB]
    congr 1; linear_combination -(3 / 4 : ℝ) * μ * η * hη2
  have hneg_pt : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, fresnelX2 (1 / 2) μ 1 0 < 0 := fun μ hμ ↦ by
    obtain ⟨heq, hform⟩ := hdiff μ hμ; have hη := (snell_half_bds hμ.1.le hμ.2.le).2.1
    rw [heq, hform, neg_mul, neg_mul, neg_mul, neg_div, neg_lt_zero]
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hμ.1) (by linarith))
      (by nlinarith [hμ.1, hμ.2])) (mul_pos (pow_pos (fresnelDenomA_pos (by norm_num) hμ.1) 2)
        (pow_pos (fresnelDenomB_pos (by norm_num) hμ.1) 2))
  have hbd_eq := fresnelBoundaryMoment_unpolarized_eq (Xpm := Xpm) (Ypm := Ypm) (Xmp := Xmp)
    (Ymp := Ymp) (I0 := I0) (IZ := IZ) (nMinus := 2) (nPlus := 1) (cE := 0) (cS := 1) (BE := 1)
    (BS := 1) (CM := 1) 0 (3 / 2) zero_lt_one one_lt_two (Or.inr ⟨by norm_num, by norm_num⟩)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ (measurable_fresnelX2 _ _ _).aestronglyMeasurable)
    (fun _ _ ↦ (measurable_fresnelY2 _ _ _).aestronglyMeasurable)
    (fun _ _ ↦ (measurable_fresnelX2 _ _ _).aestronglyMeasurable)
    (fun _ _ ↦ (measurable_fresnelY2 _ _ _).aestronglyMeasurable)
    (fun _ hμ ↦ fresnelX2_abs_le_one (by norm_num) hμ)
    (fun _ hμ ↦ fresnelY2_abs_le_one (by norm_num) hμ)
    (fun _ hμ ↦ fresnelX2_abs_le_one (by norm_num) hμ)
    (fun _ hμ ↦ fresnelY2_abs_le_one (by norm_num) hμ)
    (fun μ _ ↦ by ext i; fin_cases i <;> simp [I0])
    (fun μ _ ↦ by ext i; fin_cases i <;> simp [IZ])
  have hbd1 : fresnelBoundaryMoment Xpm Ypm Xmp Ymp 2 1 κ I0 IZ 1 2 0 (3 / 2) 1 =
      ∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) * Real.exp (-1 / μ) * (μ * Xpm μ 1 0) := by
    rw [congr_fun hbd_eq 1]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one,
      alphaPolEK_apply, alphaPolSK_apply, show (1 : ℝ) < 3 / 2 by norm_num, ↓reduceIte, zero_mul,
      zero_add, one_mul, mul_one, pow_zero, intervalIntegral.integral_const, smul_eq_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun μ _ ↦ ?_
    rw [show (3 / 2 - 1 : ℝ) * (1 / μ) = 1 / (2 * μ) by ring,
      show (2 - 1 : ℝ) * (1 / μ) = 1 / μ by ring, neg_div, neg_div]; ring
  let g : ℝ → ℝ := fun μ ↦ Real.exp (-1 / (2 * μ)) * Real.exp (-1 / μ) * (-μ * Xpm μ 1 0)
  have hg_int : IntervalIntegrable g volume 0 1 := ii_exp_half (by fun_prop)
    (fun μ hμ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num) hμ.1.le)
    (measurable_id.neg.mul (measurable_fresnelX2 (1 / 2) 1 0)).aestronglyMeasurable fun μ hμ ↦ by
      rw [abs_mul, abs_neg, abs_of_pos hμ.1]
      exact (mul_le_mul hμ.2 (fresnelX2_abs_le_one (by norm_num : (0 : ℝ) < 1 / 2) hμ 1 0)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heps : 0 < Real.exp (-2) * Real.exp (-4) * (1 / 4) *
      ((9 / 16 : ℝ) * (1 / 4) * (Real.sqrt 3 / 2) * (3 / 4) / (5 / 4) ^ 2) := by positivity
  have hg_pos : 0 < ∫ μ in (0 : ℝ)..1, g μ := by
    refine int_pos_of_Icc (a := 0) (b := 1) (c := 1 / 4) (d := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) heps hg_int (fun μ hμ ↦ ?_) fun μ hμ ↦ ?_
    · have hμ0 : 0 < μ := hμ.1
      rcases eq_or_lt_of_le hμ.2 with rfl | hμ1
      · have hf1 : fresnelX2 (1 / 2) 1 1 0 = 0 := by
          rw [fresnelX2_apply, fresnelX_of_le_one (by norm_num)]
          simp [fresnelReflA_apply, fresnelReflB_apply]; norm_num
        dsimp [g, Xpm]; rw [hf1]; simp
      · rw [show g μ = Real.exp (-1 / (2 * μ)) * Real.exp (-1 / μ) * μ * (-Xpm μ 1 0) by
            dsimp [g]; ring]
        exact mul_nonneg (by positivity) (neg_nonneg.mpr (hneg_pt μ ⟨hμ0, hμ1⟩).le)
    · have hμ0 : 0 < μ := by linarith [hμ.1]
      have hμoo : μ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hμ0, by linarith [hμ.2]⟩
      obtain ⟨heq, hform⟩ := hdiff μ hμoo; have hη := snell_half_bds hμ0.le hμoo.2.le
      have he1 := exp_neg_le_div (c := 1) (d := 2) (μ := 2 * μ) (by linarith) (by linarith [hμ.1])
      have he2 := exp_neg_le_div (c := 1) (d := 4) (μ := μ) hμ0 (by linarith [hμ.1])
      have hden_pos : 0 < (μ + 1 / 2 * snellCos (1 / 2) μ) ^ 2 *
          (1 / 2 * μ + snellCos (1 / 2) μ) ^ 2 := mul_pos
        (pow_pos (fresnelDenomA_pos (by norm_num) hμ0) 2)
        (pow_pos (fresnelDenomB_pos (by norm_num) hμ0) 2)
      have hnum_ge : (9 / 16 : ℝ) * (1 / 4) * (Real.sqrt 3 / 2) * (3 / 4) ≤
          (9 / 16 : ℝ) * μ * snellCos (1 / 2) μ * (1 - μ ^ 2) := by
        have : (9 / 16 : ℝ) * (1 / 4) * (Real.sqrt 3 / 2) ≤ (9 / 16 : ℝ) * μ * snellCos (1 / 2) μ :=
          by nlinarith [hμ.1, hη.1]
        nlinarith [show (3 / 4 : ℝ) ≤ 1 - μ ^ 2 by nlinarith [hμ.1, hμ.2] ]
      have hX_ge : (9 / 16 : ℝ) * (1 / 4) * (Real.sqrt 3 / 2) * (3 / 4) / (5 / 4) ^ 2 ≤
          -fresnelX2 (1 / 2) μ 1 0 := by
        rw [heq, hform, neg_mul, neg_mul, neg_mul, neg_div, neg_neg, le_div_iff₀ hden_pos]
        have hden_le : (μ + 1 / 2 * snellCos (1 / 2) μ) ^ 2 *
            (1 / 2 * μ + snellCos (1 / 2) μ) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
          have : (μ + 1 / 2 * snellCos (1 / 2) μ) ^ 2 ≤ 1 := by
            nlinarith [hμ.1, hμ.2, hη.2.1, hη.2.2.1]
          have : (1 / 2 * μ + snellCos (1 / 2) μ) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
            nlinarith [hμ.1, hμ.2, hη.2.1, hη.2.2.1]
          nlinarith [sq_nonneg (μ + 1 / 2 * snellCos (1 / 2) μ)]
        nlinarith [show (9 / 16 : ℝ) * (1 / 4) * (Real.sqrt 3 / 2) * (3 / 4) / (5 / 4) ^ 2 *
          (5 / 4 : ℝ) ^ 2 = (9 / 16 : ℝ) * (1 / 4) * (Real.sqrt 3 / 2) * (3 / 4) by ring,
          mul_le_mul_of_nonneg_left hden_le (by positivity : 0 ≤ (9 / 16 : ℝ) *
            (1 / 4) * (Real.sqrt 3 / 2) * (3 / 4) / (5 / 4) ^ 2)]
      rw [show g μ = (Real.exp (-1 / (2 * μ)) * Real.exp (-1 / μ) * μ) * (-fresnelX2 (1 / 2) μ 1 0)
        by dsimp [g, Xpm]; ring, show (-1 : ℝ) / (2 * μ) = -(1 : ℝ) / (2 * μ) by ring]
      exact mul_le_mul (mul_le_mul (mul_le_mul he1 he2 (Real.exp_pos _).le (Real.exp_pos _).le)
        hμ.1 (by norm_num) (by positivity)) hX_ge (by positivity) (by positivity)
  have hlt0 : fresnelBoundaryMoment Xpm Ypm Xmp Ymp 2 1 κ I0 IZ 1 2 0 (3 / 2) 1 < 0 := by
    rw [hbd1, show (∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) * Real.exp (-1 / μ) *
      (μ * Xpm μ 1 0)) = -∫ μ in (0 : ℝ)..1, g μ by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun μ _ ↦ by
        dsimp [g]; ring]; linarith
  exact ⟨fun μ hμ ↦ ⟨(hdiff μ hμ).1, hneg_pt μ hμ⟩, hlt0, hlt0.ne⟩

/-! ### 4. Errata #6–#10 (Moments, Source Splits, and Temperature Equation) -/

/-- Erratum #6 (`NotesVRRTE3.tex:851-853`): literal `S_2^0 = H/3, S_2^2 = -H` has the wrong sign
and fails at `μ = 0` when `H > 0`. -/
theorem erratum_06_iqSourceSplit_sign_mismatch :
    let κ : ℝ := 1; let a_s : ℝ := 1 / 2; let β : ℝ := 1; let tildeB : ℝ := 0
    let IQ : ℝ → Fin 2 → ℝ := fun μ ↦ ![μ ^ 2, 0]
    let H := (9 * β * scatteringCoeff κ a_s / 8) *
      (halfMoment IQ 2 0 - halfMoment IQ 0 0 / 3 - halfMoment IQ 0 1 + halfMoment IQ 2 1)
    0 < H ∧ (H / 3) + (0 : ℝ) ^ 2 * (-H) = H / 3 ∧
      iqSource κ a_s β tildeB (fun μ ↦ IQ μ 0) (fun μ ↦ IQ μ 1) 0 1 = -H ∧
      (H / 3) + (0 : ℝ) ^ 2 * (-H) ≠
        iqSource κ a_s β tildeB (fun μ ↦ IQ μ 0) (fun μ ↦ IQ μ 1) 0 1 := by
  intro κ a_s β tildeB IQ H
  have hIQ : IntervalIntegrable IQ volume (-1) 1 := ii_fin2.mpr fun i ↦ by
    fin_cases i; exacts [(continuous_pow 2).intervalIntegrable (-1) 1, intervalIntegrable_const]
  have hJ0 : halfMoment IQ 0 0 = 1 / 3 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul]
    simp only [pow_zero, one_smul]
    rw [eval_fin2 hIQ 0]; simp [IQ, int_pow]; norm_num
  have hJ2 : halfMoment IQ 2 0 = 1 / 5 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
      eval_fin2 (hIQ.continuousOn_smul (continuous_pow 2).continuousOn) 0]
    rw [show (fun μ : ℝ ↦ (μ ^ 2 • IQ μ) 0) = fun μ : ℝ ↦ μ ^ 4 from
      funext fun _ ↦ by simp [IQ]; ring, int_pow]; norm_num
  have hK0 : halfMoment IQ 0 1 = 0 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul]
    simp only [pow_zero, one_smul]
    rw [eval_fin2 hIQ 1]; simp [IQ]
  have hK2 : halfMoment IQ 2 1 = 0 := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
      eval_fin2 (hIQ.continuousOn_smul (continuous_pow 2).continuousOn) 1]; simp [IQ]
  have heq1 := (congr_fun (iqSourceSplit_eq_iqSource κ a_s β tildeB hIQ 0) 1).symm
  simp only [iqSourceSplit_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_pow two_ne_zero, zero_mul, add_zero] at heq1
  rw [hJ0, hJ2, hK0, hK2, scatteringCoeff_apply] at heq1
  have hH_val : H = 1 / 20 := by dsimp [H]; rw [hJ0, hJ2, hK0, hK2, scatteringCoeff_apply]; norm_num
  refine ⟨by rw [hH_val]; norm_num, by ring, ?_, ?_⟩ <;> (rw [heq1, hH_val]; norm_num)

private lemma eta_half_gap {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    Real.exp (-1 / (2 * paperEtaPM (1 / 2) (1 / 2) μ)) <
        Real.exp (-1 / (2 * snellCos (1 / 2) μ)) * (snellCos (1 / 2) μ)⁻¹ ∧
      (μ ≤ 1 / 2 → Real.exp (-1 / 2) * ((1 - Real.sqrt 13 / 4) * (Real.sqrt 3 - 1) / 2) ≤
        Real.exp (-1 / (2 * snellCos (1 / 2) μ)) * (snellCos (1 / 2) μ)⁻¹ -
          Real.exp (-1 / (2 * paperEtaPM (1 / 2) (1 / 2) μ))) := by
  let η := snellCos (1 / 2) μ; let ηmp := paperEtaPM (1 / 2) (1 / 2) μ
  have hb := snell_half_bds hμ0.le hμ1.le
  have hη_lt : η < 1 := hb.2.2.2.1 hμ1; have hη_pos : 0 < η := by linarith [hb.2.1]
  have hηmp_lt : ηmp < 1 := by
    dsimp [ηmp]; rw [paperEtaPM_apply]; exact (Real.sqrt_lt' one_pos).mpr (by nlinarith)
  have hηmp_pos : 0 < ηmp := by
    dsimp [ηmp]; rw [paperEtaPM_apply]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hexp_mp : Real.exp (-1 / (2 * ηmp)) < Real.exp (-1 / 2) := by
    refine Real.exp_lt_exp.mpr ?_
    rw [show (-1 : ℝ) / (2 * ηmp) = -(1 / (2 * ηmp)) by ring,
      show (-1 : ℝ) / 2 = -(1 / 2) by ring, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  set u : ℝ := (1 - η) / (2 * η)
  have hsplit : Real.exp (-1 / (2 * η)) = Real.exp (-1 / 2) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp [u]; field_simp [hη_pos.ne']; ring
  have hid : (1 - u) * η⁻¹ - 1 = ((1 - η) * (2 * η - 1)) / (2 * η ^ 2) := by
    dsimp [u]; field_simp [hη_pos.ne']; ring
  have hq : (1 - η) * (2 * η - 1) / 2 ≤ (1 - u) * η⁻¹ - 1 := by
    rw [hid]
    exact div_le_div_of_nonneg_left (mul_nonneg (sub_pos.mpr hη_lt).le (by linarith [hb.2.1]))
      (mul_pos two_pos (pow_pos hη_pos 2)) (by nlinarith [hη_lt, hb.2.1])
  have heu := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)] : 1 - u ≤
    Real.exp (-u)) (inv_nonneg.mpr hη_pos.le)
  have hlb_eta : Real.exp (-1 / 2) * ((1 - η) * (2 * η - 1) / 2) ≤
      Real.exp (-1 / (2 * η)) * η⁻¹ - Real.exp (-1 / 2) := by
    rw [hsplit]; nlinarith [Real.exp_pos (-1 / 2)]
  have hgap_pos : 0 < Real.exp (-1 / 2) * ((1 - η) * (2 * η - 1) / 2) :=
    mul_pos (Real.exp_pos _) (div_pos (mul_pos (sub_pos.mpr hη_lt) (by linarith [hb.2.1]))
      (by norm_num))
  refine ⟨by linarith, fun hle ↦ ?_⟩
  have hprod : (1 - Real.sqrt 13 / 4) * (Real.sqrt 3 - 1) / 2 ≤ (1 - η) * (2 * η - 1) / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul (by linarith [hb.2.2.2.2 hle]) (by linarith [hb.1])
      (by linarith [one_lt_rt3]) (by linarith [hb.2.2.2.2 hle])) (by norm_num)
  nlinarith [Real.exp_pos (-1 / 2)]

private lemma psi_half_threeHalf {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    psiKernel (fun _ ↦ 1) (pcRefractiveIndex 1 2 1) (1 / 2) μ (3 / 2) =
      Real.exp (-1 / (2 * μ)) * Real.exp (-1 / (2 * snellCos (1 / 2) μ)) := by
  let κ : ℝ → ℝ := fun _ ↦ 1; let n := pcRefractiveIndex 1 2 1
  rw [psiKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (1 / 2 : ℝ) < 3 / 2) h), attenuation_apply]
  have c1 : ∀ y ∈ Set.Ioo (1 / 2 : ℝ) 1, κ y / charSnellCos n (1 / 2) μ y = 1 / μ := fun y hy ↦ by
    have hny : n y = n (1 / 2) := by
      dsimp [n]; rw [pcRefractiveIndex_lt hy.2, pcRefractiveIndex_lt (by norm_num)]
    rw [charSnellCos_eq_abs_of_eq hny
      (by dsimp [n]; rw [pcRefractiveIndex_lt (by norm_num)]; norm_num), abs_of_pos hμ.1]
  have c2 : ∀ y ∈ Set.Ioo (1 : ℝ) (3 / 2), κ y / charSnellCos n (1 / 2) μ y =
      1 / snellCos (1 / 2) μ := fun y hy ↦ by
    dsimp [κ, n]; rw [charSnellCos_apply, pcRefractiveIndex_lt (by norm_num),
      pcRefractiveIndex_gt hy.1]
  have i1 :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ 1 / μ) volume (1 / 2) 1).congr_uIoo
      fun y hy ↦ (c1 y (by rwa [Set.uIoo_of_le (by norm_num)] at hy)).symm
  have i2 := (intervalIntegrable_const :
    IntervalIntegrable (fun _ ↦ 1 / snellCos (1 / 2) μ) volume 1 (3 / 2)).congr_uIoo
    fun y hy ↦ (c2 y (by rwa [Set.uIoo_of_le (by norm_num)] at hy)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) c1,
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2) c2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, ← Real.exp_add]; congr 1; ring

private lemma kernel_half_threeHalf_sum {p : ℤ} (hp : p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2) :
    directKernel (fun _ ↦ 1) (pcRefractiveIndex 1 2 1) 0 p (1 / 2) (3 / 2) +
      fresnelMomentKernel (fresnelXDiag (2 / 1)) (fresnelYDiag (2 / 1)) (fresnelXDiag (1 / 2))
        (fresnelYDiag (1 / 2)) 1 2 (fun _ ↦ 1) 1 2 0 p (1 / 2) (3 / 2) 0 0 =
      ∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) * Real.exp (-1 / (2 * snellCos (1 / 2) μ)) *
        (snellCos (1 / 2) μ ^ p * fresnelYDiag (1 / 2) μ 0 0) ∧
    IntervalIntegrable (fun μ ↦ Real.exp (-1 / (2 * μ)) *
      Real.exp (-1 / (2 * snellCos (1 / 2) μ)) *
      (snellCos (1 / 2) μ ^ p * fresnelYDiag (1 / 2) μ 0 0)) volume 0 1 := by
  have hηp_bd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |snellCos (1 / 2) μ ^ p| ≤ 2 := fun μ hμ ↦ by
    have h := snell_half_bds hμ.1.le hμ.2; rw [abs_of_pos (zpow_pos (by linarith [h.2.1]) p)]
    rcases hp with rfl | rfl | rfl | rfl
    · rw [_root_.zpow_neg_one]; exact (inv_le_comm₀ (by linarith [h.2.1]) (by norm_num)).mpr
        (by linarith [h.2.1])
    · norm_num
    · rw [zpow_one]; linarith [h.2.2.1]
    · rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]; nlinarith [h.2.2.1]
  have mk_ii (g : ℝ → ℝ) (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 1)))
      (hb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |g μ| ≤ 2) :
      IntervalIntegrable (fun μ ↦ Real.exp (-1 / (2 * μ)) *
        Real.exp (-1 / (2 * snellCos (1 / 2) μ)) * g μ) volume 0 1 :=
    ii_exp_half (e2 := fun μ ↦ -1 / (2 * snellCos (1 / 2) μ))
      (measurable_const.div (measurable_const.mul snell_half_cont.measurable))
      (fun μ hμ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (by linarith [(snell_half_bds hμ.1.le hμ.2).2.1])) hg hb
  have hd_int := mk_ii (fun μ ↦ snellCos (1 / 2) μ ^ p)
    (snell_half_cont.measurable.pow_const p).aestronglyMeasurable hηp_bd
  have hy_int := mk_ii (fun μ ↦ snellCos (1 / 2) μ ^ p * (fresnelYDiag (1 / 2) μ 0 0 - 1))
    ((snell_half_cont.measurable.pow_const p).mul ((measurable_fresnelYDiag (1 / 2) 0 0).sub
      measurable_const)).aestronglyMeasurable fun μ hμ ↦ by
    have h0 := fresnelYDiag_entry_nonneg (by norm_num : (0 : ℝ) < 1 / 2) hμ.1 hμ.2 0 0
    have h1 := fresnelYDiag_entry_le_one (by norm_num : (0 : ℝ) < 1 / 2) hμ.1 hμ.2 0 0
    have hb1 : |fresnelYDiag (1 / 2) μ 0 0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul]
    exact (mul_le_mul (hηp_bd μ hμ) hb1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hdk : directKernel (fun _ ↦ 1) (pcRefractiveIndex 1 2 1) 0 p (1 / 2) (3 / 2) =
      ∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) * Real.exp (-1 / (2 * snellCos (1 / 2) μ)) *
        snellCos (1 / 2) μ ^ p := by
    rw [directKernel_apply]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun μ hμ ↦ ?_
    have hcs : charSnellCos (pcRefractiveIndex 1 2 1) (1 / 2) μ (3 / 2) = snellCos (1 / 2) μ := by
      rw [charSnellCos_apply, pcRefractiveIndex_lt (by norm_num),
        pcRefractiveIndex_gt (by norm_num)]
    have hpos : 0 < snellCos (1 / 2) μ := by linarith [(snell_half_bds hμ.1.le hμ.2.le).2.1]
    rw [psi_half_threeHalf hμ, hcs, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), pow_zero, one_mul]
  have hzk : fresnelMomentKernel (fresnelXDiag (2 / 1)) (fresnelYDiag (2 / 1))
      (fresnelXDiag (1 / 2)) (fresnelYDiag (1 / 2)) 1 2 (fun _ ↦ 1) 1 2 0 p (1 / 2) (3 / 2) 0 0 =
      ∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) * Real.exp (-1 / (2 * snellCos (1 / 2) μ)) *
        (snellCos (1 / 2) μ ^ p * (fresnelYDiag (1 / 2) μ 0 0 - 1)) := by
    simp only [fresnelMomentKernel_apply, show ¬ (1 : ℝ) < 1 / 2 by norm_num,
      show (1 / 2 : ℝ) < 1 by norm_num, show ¬ (3 / 2 : ℝ) < 1 by norm_num,
      show (1 : ℝ) < 3 / 2 by norm_num, ↓reduceIte]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun μ hμ ↦ ?_
    have hpos : 0 < snellCos (1 / 2) μ := by linarith [(snell_half_bds hμ.1.le hμ.2.le).2.1]
    simp only [pow_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul, hpos, ↓reduceIte,
      Matrix.sub_apply, Matrix.one_apply]
    rw [show (1 - 1 / 2 : ℝ) * (1 / μ) = 1 / (2 * μ) by ring,
      show (3 / 2 - 1 : ℝ) * (1 / snellCos (1 / 2) μ) = 1 / (2 * snellCos (1 / 2) μ) by ring,
      neg_div, neg_div]; ring
  refine ⟨?_, (hd_int.add hy_int).congr_ae (ae_of_all _ fun _ ↦ by ring)⟩
  rw [hdk, hzk, ← intervalIntegral.integral_add hd_int hy_int]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma fresnel_half_diff_pos {D : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hD_int : IntervalIntegrable (fun μ ↦ Real.exp (-1 / (2 * μ)) * D μ *
      fresnelYDiag (1 / 2) μ 0 0) volume 0 1)
    (hD_nn : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ D μ)
    (hD_lb : ∀ μ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), δ ≤ D μ) :
    0 < ∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) * D μ * fresnelYDiag (1 / 2) μ 0 0 := by
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine int_pos_of_Icc (a := 0) (b := 1) (c := 1 / 4) (d := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
    (mul_pos (mul_pos (Real.exp_pos (-2)) hδ) (div_pos hrt3 (by norm_num : (0 : ℝ) < 4)))
    hD_int (fun μ hμ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (hD_nn μ hμ))
      (fresnelYDiag_entry_nonneg (by norm_num : (0 : ℝ) < 1 / 2) hμ.1 hμ.2 0 0)) fun μ hμ ↦ ?_
  have hμpos : 0 < μ := by linarith [hμ.1]
  have he1 := exp_neg_le_div (c := 1) (d := 2) (μ := 2 * μ) (by linarith) (by linarith [hμ.1])
  have hη := snell_half_bds hμpos.le (by linarith [hμ.2])
  have hY_ge : Real.sqrt 3 / 4 ≤ fresnelYDiag (1 / 2) μ 0 0 := by
    rw [(fresnelYDiag_of_transmission (Or.inl (by norm_num : (1 / 2 : ℝ) ≤ 1))).1,
      fresnelTransA_apply]
    have hden_pos : 0 < (μ + 1 / 2 * snellCos (1 / 2) μ) ^ 2 :=
      pow_pos (fresnelDenomA_pos (by norm_num) hμpos) 2
    have hnum_ge : Real.sqrt 3 / 4 ≤ 2 * (2 * (1 / 2) * μ * snellCos (1 / 2) μ) := by
      nlinarith [hμ.1, hη.1]
    have hden1 : (μ + 1 / 2 * snellCos (1 / 2) μ) ^ 2 ≤ 1 := by
      nlinarith [hμ.1, hμ.2, hη.1, hη.2.2.1]
    rw [show 2 * (2 * (1 / 2) * μ * snellCos (1 / 2) μ / (μ + 1 / 2 * snellCos (1 / 2) μ) ^ 2) =
      2 * (2 * (1 / 2) * μ * snellCos (1 / 2) μ) / (μ + 1 / 2 * snellCos (1 / 2) μ) ^ 2 by ring,
      le_div_iff₀ hden_pos]; nlinarith [hnum_ge, hden1, hrt3]
  rw [show (-1 : ℝ) / (2 * μ) = -(1 : ℝ) / (2 * μ) by ring]
  exact mul_le_mul (mul_le_mul he1 (hD_lb μ hμ) hδ.le (Real.exp_pos _).le) hY_ge
    (div_nonneg hrt3.le (by norm_num))
    (mul_nonneg (Real.exp_pos _).le (le_trans hδ.le (hD_lb μ hμ)))

/-- Erratum #7 (`NotesVRRTE3.tex:866-887, 929-945`): `\eqref{J0}` and `\eqref{JKp}` omit the
direct boundary term, omit `η⁻¹` on `S_1^0`, and use `η^2` instead of `η^1` on `S_1^2`. -/
theorem erratum_07_moment_eqs_J0_JKp_omissions :
    (let κ : ℝ → ℝ := fun _ ↦ 1; let n := pcRefractiveIndex 1 1 1
     let I0 : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]; let IZ : ℝ → Fin 2 → ℝ := fun _ ↦ 0
     let S : ℝ → ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
     let Xpm := fresnelXDiag (1 / 1); let Ypm := fresnelYDiag (1 / 1)
     let Xmp := fresnelXDiag (1 / 1); let Ymp := fresnelYDiag (1 / 1)
     let I := gensolCombined κ n I0 IZ S (fresnelJumpIlIr 1 1 κ I0 IZ S 1 2) 1 2 (3 / 2)
     fresnelBoundaryMoment Xpm Ypm Xmp Ymp 1 1 κ I0 IZ 1 2 0 (3 / 2) = 0 ∧
       0 < halfMoment I 0 0 ∧ halfMoment I 0 0 ≠ 0) ∧
    (let κ : ℝ → ℝ := fun _ ↦ 1; let n := pcRefractiveIndex 1 2 1
     let Xpm := fresnelXDiag (2 / 1); let Ypm := fresnelYDiag (2 / 1)
     let Xmp := fresnelXDiag (1 / 2); let Ymp := fresnelYDiag (1 / 2)
     let Zk' := fresnelMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0
     directKernel κ n 0 0 (1 / 2) (3 / 2) + Zk' 0 (1 / 2) (3 / 2) 0 0 <
       directKernel κ n 0 (-1) (1 / 2) (3 / 2) + Zk' (-1) (1 / 2) (3 / 2) 0 0 ∧
     directKernel κ n 0 0 (1 / 2) (3 / 2) +
         paperMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 0 (1 / 2) (3 / 2) 0 0 <
       directKernel κ n 0 (-1) (1 / 2) (3 / 2) + Zk' (-1) (1 / 2) (3 / 2) 0 0 ∧
     directKernel κ n 0 2 (1 / 2) (3 / 2) + Zk' 2 (1 / 2) (3 / 2) 0 0 <
       directKernel κ n 0 1 (1 / 2) (3 / 2) + Zk' 1 (1 / 2) (3 / 2) 0 0) := by
  refine ⟨?_, ?_⟩
  · intro κ n I0 IZ S Xpm Ypm Xmp Ymp I
    have hfbd : fresnelBoundaryMoment Xpm Ypm Xmp Ymp 1 1 κ I0 IZ 1 2 0 (3 / 2) = 0 := by
      rw [fresnelBoundaryMoment_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h),
        ← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1) (E := Fin 2 → ℝ)]
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun μ hμ ↦ ?_
      have hy : fresnelYDiag 1 μ = 1 := by
        ext i j; rw [fresnelYDiag_apply, fresnelY2_one hμ.1 hμ.2.le]
        fin_cases i <;> fin_cases j <;> simp
      simp [Ypm, hy, IZ]
    have hcomb := halfMoment_gensolCombined_ilIr_eq (Y := 1) (Z := 2) (κ₀ := 1) (CB := 1) (CS := 0)
      (nMinus := 1) (nPlus := 1) (k := 0) (z := 3 / 2) zero_lt_one one_lt_two
      (Or.inr ⟨by norm_num, by norm_num⟩) zero_lt_one zero_lt_one
      ⟨fun _ hy ↦ pcRefractiveIndex_lt hy, fun _ hy ↦ pcRefractiveIndex_gt hy⟩ Even.zero
      zero_lt_one (fun _ _ ↦ le_rfl) intervalIntegrable_const (fun _ ↦ measurable_const)
      (fun _ ↦ measurable_const) (fun _ _ i ↦ by fin_cases i <;> norm_num [I0])
      (fun _ _ _ ↦ by norm_num [IZ]) (fun _ _ _ ↦ by simp [S]) (fun _ ↦ aestronglyMeasurable_const)
      (fun _ ↦ aestronglyMeasurable_const) (fun _ _ _ ↦ by norm_num)
      (κ := κ) (n := n) (I0 := I0) (IZ := IZ) (S0 := fun _ ↦ 0) (S2 := fun _ ↦ 0) (S := S) 0
    have hcs (μ : ℝ) (hμ : 0 < μ) :
        attenuation κ n (3 / 2) μ 0 (3 / 2) = Real.exp (-3 / (2 * μ)) := by
      rw [attenuation_apply]
      have h (y : ℝ) : κ y / charSnellCos n (3 / 2) μ y = 1 / μ := by
        rw [charSnellCos_eq_abs_of_eq (by simp [n]) (by simp [n]), abs_of_pos hμ]
      rw [intervalIntegral.integral_congr fun y _ ↦ h y, intervalIntegral.integral_const]
      congr 1; ring
    have hev (μ : ℝ) : (μ ^ 0 • (attenuation κ n (3 / 2) μ 0 (3 / 2) •
        I0 (charAngle n (3 / 2) μ 0) + attenuation κ n (3 / 2) μ (3 / 2) 2 •
        IZ (charAngle n (3 / 2) (-μ) 2))) 0 = attenuation κ n (3 / 2) μ 0 (3 / 2) := by
      simp [I0, IZ]
    have hi : IntervalIntegrable (fun μ ↦ μ ^ 0 • (attenuation κ n (3 / 2) μ 0 (3 / 2) •
        I0 (charAngle n (3 / 2) μ 0) + attenuation κ n (3 / 2) μ (3 / 2) 2 •
        IZ (charAngle n (3 / 2) (-μ) 2))) volume 0 1 := ii_fin2.mpr fun i ↦ by
      fin_cases i
      · refine (ii_exp_le (e1 := fun μ ↦ -3 / (2 * μ)) (e2 := fun _ ↦ 0) (g := fun _ ↦ 1)
          (C := 1) (by fun_prop) (fun μ hμ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num)
            (by linarith [hμ.1])) measurable_const (fun _ _ ↦ le_rfl) aestronglyMeasurable_const
          (fun _ _ ↦ by norm_num)).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with μ hμ
        rw [Set.uIoc_of_le zero_le_one] at hμ
        rw [show (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 from rfl, hev, hcs μ hμ.1, mul_one,
          Real.exp_zero, mul_one]
      · exact (IntervalIntegrable.zero :
          IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1).congr_ae
            (ae_of_all _ fun _ ↦ by simp [I0, IZ])
    have hd_pos : 0 < directBoundaryMoment κ n I0 IZ 2 0 (3 / 2) 0 := by
      rw [directBoundaryMoment_apply, eval_fin2 hi 0]
      exact int_pos_of_Icc (a := 0) (b := 1) (c := 1 / 2) (d := 1) (by norm_num) (by norm_num)
        le_rfl (Real.exp_pos (-3)) ((ii_fin2.mp hi) 0)
        (fun μ _ ↦ by rw [hev]; exact (attenuation_pos ..).le) fun μ hμ ↦ by
          rw [hev, hcs μ (by linarith [hμ.1]), show (-3 : ℝ) / (2 * μ) = -(3 : ℝ) / (2 * μ) by ring]
          exact exp_neg_le_div (c := 3) (d := 3) (μ := 2 * μ) (by linarith [hμ.1])
            (by linarith [hμ.1])
    have hi0 : halfMoment I 0 0 = (1 / 2 : ℝ) * directBoundaryMoment κ n I0 IZ 2 0 (3 / 2) 0 := by
      dsimp only [Xpm, Ypm, Xmp, Ymp] at hfbd; rw [hcomb, congr_fun hfbd 0]; simp
    exact ⟨hfbd, by rw [hi0]; positivity, by rw [hi0]; positivity⟩
  · intro κ n Xpm Ypm Xmp Ymp Zk'
    have hm1 := kernel_half_threeHalf_sum (p := -1) (Or.inl rfl)
    have hstep (p : ℤ) (hp : p = -1 ∨ p = 1) :
        directKernel κ n 0 (p + 1) (1 / 2) (3 / 2) + Zk' (p + 1) (1 / 2) (3 / 2) 0 0 <
          directKernel κ n 0 p (1 / 2) (3 / 2) + Zk' p (1 / 2) (3 / 2) 0 0 := by
      obtain ⟨hs1, hi1⟩ :=
        kernel_half_threeHalf_sum (p := p) (by rcases hp with rfl | rfl <;> simp)
      obtain ⟨hs2, hi2⟩ :=
        kernel_half_threeHalf_sum (p := p + 1) (by rcases hp with rfl | rfl <;> simp)
      rw [← sub_pos]; dsimp only [Zk', κ, n] at hs1 hs2 hi1 hi2 ⊢
      rw [hs1, hs2, ← intervalIntegral.integral_sub hi1 hi2]
      have hc : (fun μ ↦ Real.exp (-1 / (2 * μ)) * Real.exp (-1 / (2 * snellCos (1 / 2) μ)) *
          (snellCos (1 / 2) μ ^ p * fresnelYDiag (1 / 2) μ 0 0) - Real.exp (-1 / (2 * μ)) *
          Real.exp (-1 / (2 * snellCos (1 / 2) μ)) * (snellCos (1 / 2) μ ^ (p + 1) *
            fresnelYDiag (1 / 2) μ 0 0)) =
          fun μ ↦ Real.exp (-1 / (2 * μ)) * (Real.exp (-1 / (2 * snellCos (1 / 2) μ)) *
            (snellCos (1 / 2) μ ^ p * (1 - snellCos (1 / 2) μ))) * fresnelYDiag (1 / 2) μ 0 0 := by
        ext μ; have h0 : snellCos (1 / 2) μ ≠ 0 := by
          rw [snellCos_apply]; exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg μ])).ne'
        rcases hp with rfl | rfl
        · rw [_root_.zpow_neg_one, show (-1 + 1 : ℤ) = 0 by norm_num, zpow_zero]; field_simp [h0]
        · rw [show (1 + 1 : ℤ) = (2 : ℕ) by norm_num, zpow_one, zpow_natCast]; ring
      rw [hc]
      have hrt13 : Real.sqrt 13 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      refine fresnel_half_diff_pos (δ := Real.exp (-1) * (1 / 2 * (1 - Real.sqrt 13 / 4)))
        (mul_pos (Real.exp_pos _) (mul_pos (by norm_num) (by linarith))) (hc ▸ hi1.sub hi2)
        (fun μ hμ ↦ by
          have hη := snell_half_bds hμ.1.le hμ.2
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (zpow_nonneg (by linarith [hη.2.1]) p)
            (by linarith [hη.2.2.1]))) fun μ hμ ↦ by
          have hη := snell_half_bds (μ := μ) (by linarith [hμ.1]) (by linarith [hμ.2])
          have he2 := exp_neg_le_div (c := 1) (d := 1) (μ := 2 * snellCos (1 / 2) μ)
            (by linarith [hη.2.1]) (by linarith [hη.2.1])
          have hpn : 1 / 2 ≤ snellCos (1 / 2) μ ^ p := by
            have hη0 : 0 < snellCos (1 / 2) μ := by linarith [hη.2.1]
            rcases hp with rfl | rfl
            · rw [_root_.zpow_neg_one, ← one_div]
              exact (le_div_iff₀ hη0).mpr (by linarith [hη.2.2.1])
            · rw [zpow_one]; exact hη.2.1.le
          rw [show (-1 : ℝ) / (2 * snellCos (1 / 2) μ) =
            -(1 : ℝ) / (2 * snellCos (1 / 2) μ) by ring]
          exact mul_le_mul he2 (mul_le_mul hpn (by linarith [hη.2.2.2.2 hμ.2]) (by linarith [hrt13])
            (zpow_nonneg (by linarith [hη.2.1]) p)) (mul_nonneg (by norm_num) (by linarith [hrt13]))
            (Real.exp_pos _).le
    refine ⟨hstep (-1) (Or.inl rfl), ?_, hstep 1 (Or.inr rfl)⟩
    have hηmpc : Continuous (paperEtaPM (1 / 2) (1 / 2)) := by
      rw [show paperEtaPM (1 / 2) (1 / 2) = fun μ ↦
          Real.sqrt (1 - (1 / 2) ^ 2 * (1 - snellCos (1 / 2) μ ^ 2)) from
        funext (paperEtaPM_apply _ _)]
      exact Continuous.sqrt (continuous_const.sub (continuous_const.mul
        (continuous_const.sub (snell_half_cont.pow 2))))
    have hηmp_lb : ∀ μ ∈ Set.Icc (0 : ℝ) 1, 1 / 2 < paperEtaPM (1 / 2) (1 / 2) μ := fun μ hμ ↦ by
      rw [paperEtaPM_apply]; refine (Real.lt_sqrt (by norm_num)).mpr ?_
      have := (snell_half_bds hμ.1 hμ.2).1
      have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [(snell_half_bds hμ.1 hμ.2).2.2.1]
    have hymp_int : IntervalIntegrable (fun μ ↦ Real.exp (-1 / (2 * μ)) *
        Real.exp (-1 / (2 * paperEtaPM (1 / 2) (1 / 2) μ)) * fresnelYDiag (1 / 2) μ 0 0)
        volume 0 1 := ii_exp_le (e1 := fun μ ↦ -1 / (2 * μ))
      (e2 := fun μ ↦ -1 / (2 * paperEtaPM (1 / 2) (1 / 2) μ)) (C := 1) (by fun_prop)
      (fun μ hμ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [hμ.1]))
      (measurable_const.div (measurable_const.mul hηmpc.measurable))
      (fun μ hμ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (by linarith [hηmp_lb μ ⟨hμ.1.le, hμ.2⟩]))
      (measurable_fresnelYDiag (1 / 2) 0 0).aestronglyMeasurable
      (fun μ hμ ↦ fresnelYDiag_abs_le_one (by norm_num : (0 : ℝ) < 1 / 2) hμ 0 0)
    have hd_int0 : IntervalIntegrable (fun μ ↦ Real.exp (-1 / (2 * μ)) *
        Real.exp (-1 / (2 * snellCos (1 / 2) μ)) * 1) volume 0 1 := ii_exp_le
      (e1 := fun μ ↦ -1 / (2 * μ)) (e2 := fun μ ↦ -1 / (2 * snellCos (1 / 2) μ)) (C := 1)
      (by fun_prop) (fun μ hμ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [hμ.1]))
      (measurable_const.div (measurable_const.mul snell_half_cont.measurable))
      (fun μ hμ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (by linarith [(snell_half_bds hμ.1.le hμ.2).2.1]))
      aestronglyMeasurable_const (fun _ _ ↦ by norm_num)
    have hdk0 : directKernel κ n 0 0 (1 / 2) (3 / 2) = ∫ μ in (0 : ℝ)..1,
        Real.exp (-1 / (2 * μ)) * Real.exp (-1 / (2 * snellCos (1 / 2) μ)) * 1 := by
      rw [directKernel_apply]
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun μ hμ ↦ ?_
      have hcs : charSnellCos n (1 / 2) μ (3 / 2) = snellCos (1 / 2) μ := by
        dsimp [n]; rw [charSnellCos_apply, pcRefractiveIndex_lt (by norm_num),
          pcRefractiveIndex_gt (by norm_num)]
      have hpos : 0 < snellCos (1 / 2) μ := by linarith [(snell_half_bds hμ.1.le hμ.2.le).2.1]
      rw [psi_half_threeHalf hμ, hcs, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]; simp
    have hpm0 : paperMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 0 (1 / 2) (3 / 2) 0 0 =
        (∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) * Real.exp (-1 / (2 *
          paperEtaPM (1 / 2) (1 / 2) μ)) * fresnelYDiag (1 / 2) μ 0 0) -
        ∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) *
          Real.exp (-1 / (2 * snellCos (1 / 2) μ)) * 1 := by
      rw [← intervalIntegral.integral_sub hymp_int hd_int0]
      simp only [paperMomentKernel_apply, show ¬ (1 : ℝ) < 1 / 2 by norm_num,
        show (1 / 2 : ℝ) < 1 by norm_num, show ¬ (3 / 2 : ℝ) < 1 by norm_num,
        show (1 : ℝ) < 3 / 2 by norm_num, ↓reduceIte]
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun μ _ ↦ ?_
      simp only [pow_zero, one_mul, zpow_zero, mul_one, κ, intervalIntegral.integral_const,
        smul_eq_mul, Matrix.one_apply, ↓reduceIte, Ymp]
      rw [show (1 - 1 / 2 : ℝ) * (1 / μ) = 1 / (2 * μ) by ring,
        show (3 / 2 - 1 : ℝ) * (1 / paperEtaPM (1 / 2) (1 / 2) μ) =
          1 / (2 * paperEtaPM (1 / 2) (1 / 2) μ) by ring,
        show (3 / 2 - 1 : ℝ) * (1 / snellCos (1 / 2) μ) = 1 / (2 * snellCos (1 / 2) μ) by ring,
        neg_div, neg_div, neg_div]; ring
    rw [← sub_pos, show directKernel κ n 0 0 (1 / 2) (3 / 2) +
        paperMomentKernel Xpm Ypm Xmp Ymp 1 2 κ 1 2 0 0 (1 / 2) (3 / 2) 0 0 =
      ∫ μ in (0 : ℝ)..1, Real.exp (-1 / (2 * μ)) *
        Real.exp (-1 / (2 * paperEtaPM (1 / 2) (1 / 2) μ)) * fresnelYDiag (1 / 2) μ 0 0 by
      rw [hdk0, hpm0]; ring]
    dsimp only [κ, n, Xpm, Ypm, Xmp, Ymp, Zk'] at hm1 ⊢
    rw [hm1.1, ← intervalIntegral.integral_sub hm1.2 hymp_int]
    have hc : (fun μ ↦ Real.exp (-1 / (2 * μ)) * Real.exp (-1 / (2 * snellCos (1 / 2) μ)) *
        (snellCos (1 / 2) μ ^ (-1 : ℤ) * fresnelYDiag (1 / 2) μ 0 0) - Real.exp (-1 / (2 * μ)) *
        Real.exp (-1 / (2 * paperEtaPM (1 / 2) (1 / 2) μ)) * fresnelYDiag (1 / 2) μ 0 0) =
        fun μ ↦ Real.exp (-1 / (2 * μ)) * (Real.exp (-1 / (2 * snellCos (1 / 2) μ)) *
          (snellCos (1 / 2) μ)⁻¹ - Real.exp (-1 / (2 * paperEtaPM (1 / 2) (1 / 2) μ))) *
          fresnelYDiag (1 / 2) μ 0 0 := by ext μ; rw [_root_.zpow_neg_one]; ring
    rw [hc]
    have hrt3 : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hrt13 : Real.sqrt 13 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    refine fresnel_half_diff_pos (δ := Real.exp (-1 / 2) * ((1 - Real.sqrt 13 / 4) *
        (Real.sqrt 3 - 1) / 2))
      (mul_pos (Real.exp_pos _) (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)))
      (hc ▸ hm1.2.sub hymp_int)
      (fun μ hμ ↦ by
        rcases eq_or_lt_of_le hμ.2 with rfl | hμ1
        · simp [paperEtaPM_apply]
        · exact (sub_pos.mpr (eta_half_gap hμ.1 hμ1).1).le)
      fun μ hμ ↦ (eta_half_gap (by linarith [hμ.1]) (by linarith [hμ.2])).2 hμ.2

/-- Erratum #8 (`NotesVRRTE3.tex:902-925`): `\eqref{lllreq2}` and `\eqref{sourcep}` drop a factor
of `2` when replacing `\int_{-1}^1 \mu'^k I_l` by `J'_k` (`3/8` vs `3/4` and `1/4` vs `1/2`). -/
theorem erratum_08_lllreq2_sourcep_half_factor :
    (let f : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
     let J0' := halfMoment f 0 0; let J2' := halfMoment f 2 0; let K0' := halfMoment f 0 1
     let ks := scatteringCoeff 1 (1 / 2); let ka := absorptionCoeff 1 (1 / 2)
     let paperS10 := (3 * 1 * ks / 8) * (2 * J0' - 2 * J2') +
       ((1 - 1) * ks / 4) * (J0' + K0') + (ka / 2) * 0
     ilIrSource 1 (1 / 2) 1 0 (fun μ ↦ f μ 0) (fun μ ↦ f μ 1) 0 0 = 1 / 2 ∧
       paperS10 = 1 / 4 ∧ paperS10 ≠
         ilIrSource 1 (1 / 2) 1 0 (fun μ ↦ f μ 0) (fun μ ↦ f μ 1) 0 0) ∧
    (let f : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 1]
     let J0' := halfMoment f 0 0; let J2' := halfMoment f 2 0; let K0' := halfMoment f 0 1
     let ks := scatteringCoeff 1 (1 / 2); let ka := absorptionCoeff 1 (1 / 2)
     let paperS10 := (3 * 0 * ks / 8) * (2 * J0' - 2 * J2') +
       ((1 - 0) * ks / 4) * (J0' + K0') + (ka / 2) * 0
     ilIrSource 1 (1 / 2) 0 0 (fun μ ↦ f μ 0) (fun μ ↦ f μ 1) 0 0 = 1 / 2 ∧
       paperS10 = 1 / 4 ∧ paperS10 ≠
         ilIrSource 1 (1 / 2) 0 0 (fun μ ↦ f μ 0) (fun μ ↦ f μ 1) 0 0) := by
  have hpart (β b : ℝ) (h : β = 1 ∧ b = 0 ∨ β = 0 ∧ b = 1) :
      let f : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, b]
      let J0' := halfMoment f 0 0; let J2' := halfMoment f 2 0; let K0' := halfMoment f 0 1
      let ks := scatteringCoeff 1 (1 / 2); let ka := absorptionCoeff 1 (1 / 2)
      let p := (3 * β * ks / 8) * (2 * J0' - 2 * J2') +
        ((1 - β) * ks / 4) * (J0' + K0') + (ka / 2) * 0
      ilIrSource 1 (1 / 2) β 0 (fun μ ↦ f μ 0) (fun μ ↦ f μ 1) 0 0 = 1 / 2 ∧
        p = 1 / 4 ∧ p ≠ ilIrSource 1 (1 / 2) β 0 (fun μ ↦ f μ 0) (fun μ ↦ f μ 1) 0 0 := by
    intro f J0' J2' K0' ks ka p
    have hm := halfMoment_const 1 b
    have hs := (congr_fun (ilIrSourceSplit_eq_ilIrSource 1 (1 / 2) β 0 (IlIr := f)
      intervalIntegrable_const 0) 0).symm
    simp only [f, hm.1, hm.2, ilIrSourceSplit_apply, scatteringCoeff_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow two_ne_zero,
      zero_mul, add_zero] at hs
    have hs_eq : ilIrSource 1 (1 / 2) β 0 (fun μ ↦ f μ 0) (fun μ ↦ f μ 1) 0 0 = 1 / 2 := by
      dsimp [f]; rw [hs]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    have hp : p = 1 / 4 := by
      dsimp [p, J0', J2', K0', ks, f]; rw [hm.1, hm.2, scatteringCoeff_apply]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    exact ⟨hs_eq, hp, by rw [hs_eq, hp]; norm_num⟩
  exact ⟨hpart 1 0 (Or.inl ⟨rfl, rfl⟩), hpart 0 1 (Or.inr ⟨rfl, rfl⟩)⟩

/-- Erratum #9 (`NotesVRRTE3.tex:954, 920`): `3J'_0 - 2J'_2` lacks the `1/2` factor in L954
(`7/3 ≠ 14/3`), and L920's `S'_1^2` coefficient `3J'_2 - 2J'_0 + K'_0` can be strictly negative
even while `ilIrSource ≥ 0` everywhere on `[-1, 1]`. -/
theorem erratum_09_three_J0_factor_and_S12_sign :
    (let f : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
     3 * halfMoment f 0 0 - 2 * halfMoment f 2 0 = 7 / 3 ∧
       (∫ μ' in (-1 : ℝ)..1, (3 - 2 * μ' ^ 2) * f μ' 0) = 14 / 3 ∧
       3 * halfMoment f 0 0 - 2 * halfMoment f 2 0 ≠
         ∫ μ' in (-1 : ℝ)..1, (3 - 2 * μ' ^ 2) * f μ' 0) ∧
    (let f : ℝ → Fin 2 → ℝ := fun μ ↦ ![if |μ| ≤ 1 / 4 then 1 else 0, 0]
     3 * halfMoment f 2 0 - 2 * halfMoment f 0 0 + halfMoment f 0 1 < 0 ∧
       ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i : Fin 2,
         0 ≤ ilIrSource 1 (1 / 2) 1 0 (fun μ' ↦ f μ' 0) (fun μ' ↦ f μ' 1) μ i) := by
  constructor
  · intro f; have hm := halfMoment_const 1 0
    have hint : ∫ μ' in (-1 : ℝ)..1, (3 - 2 * μ' ^ 2) * f μ' 0 = 14 / 3 := by
      simp only [f, Matrix.cons_val_zero, mul_one]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable (-1) 1 |>.const_mul 2),
        intervalIntegral.integral_const_mul, int_pow, intervalIntegral.integral_const]; norm_num
    rw [hint]; dsimp [f]; rw [hm.1, hm.2]; norm_num
  · intro f; let g : ℝ → ℝ := fun μ ↦ if |μ| ≤ 1 / 4 then 1 else 0
    have hg_int (k : ℕ) : IntervalIntegrable (fun μ ↦ μ ^ k * g μ) volume (-1) 1 ∧
        ∫ μ in (-1 : ℝ)..1, μ ^ k * g μ = ∫ μ in (-1 / 4 : ℝ)..(1 / 4), μ ^ k := by
      have hz (a b : ℝ) (h : ∀ μ ∈ Set.Ioo a b, ¬ |μ| ≤ 1 / 4) : ∀ μ ∈ Set.Ioo a b,
          (0 : ℝ) = μ ^ k * g μ := fun μ hμ ↦ by
        dsimp [g]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm (h μ hμ), mul_zero]
      have c1 := hz (-1) (-1 / 4) fun μ hμ hm ↦ by linarith [(abs_le.mp hm).1, hμ.2]
      have c3 := hz (1 / 4) 1 fun μ hμ hm ↦ by linarith [(abs_le.mp hm).2, hμ.1]
      have c2 : ∀ μ ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), μ ^ k = μ ^ k * g μ := fun μ hμ ↦ by
        dsimp [g]; rw [ite_eq_left_iff.mpr fun hm ↦ absurd (abs_le.mpr ⟨by linarith [hμ.1],
          by linarith [hμ.2]⟩) hm, mul_one]
      have h1 := (IntervalIntegrable.zero :
        IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume (-1) (-1 / 4)).congr_uIoo
        (by rw [Set.uIoo_of_le (by norm_num)]; exact c1)
      have h2 := ((continuous_pow k).intervalIntegrable (-1 / 4) (1 / 4) (μ := volume)).congr_uIoo
        (by rw [Set.uIoo_of_le (by norm_num)]; exact c2)
      have h3 := (IntervalIntegrable.zero :
        IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume (1 / 4) 1).congr_uIoo
        (by rw [Set.uIoo_of_le (by norm_num)]; exact c3)
      refine ⟨(h1.trans h2).trans h3, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        ← intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 4) c1,
        ← intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4) c2,
        ← intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1) c3]; simp
    have hf_int (k : ℕ) : IntervalIntegrable (fun μ ↦ μ ^ k • f μ) volume (-1) 1 := ii_fin2.mpr
      fun i ↦ by fin_cases i; exacts [by simpa [f, g, smul_eq_mul] using (hg_int k).1, by simp [f] ]
    have hmom (k : ℕ) :
        halfMoment f k 0 = (1 / 2 : ℝ) * ∫ μ in (-1 / 4 : ℝ)..(1 / 4), μ ^ k := by
      rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul, eval_fin2 (hf_int k) 0,
        show (fun μ ↦ (μ ^ k • f μ) 0) = fun μ ↦ μ ^ k * g μ from funext fun μ ↦ by simp [f, g],
        (hg_int k).2]
    have h01 : halfMoment f 0 1 = 0 := by
      rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul, eval_fin2 (hf_int 0) 1]; simp [f]
    refine ⟨by rw [hmom 0, hmom 2, int_pow, int_pow, h01]; norm_num, fun μ hμ i ↦
      ilIrSource_nonneg zero_le_one (by norm_num) (by norm_num) le_rfl
        (fun μ' _ ↦ by dsimp [f]; split_ifs <;> norm_num) (fun _ _ ↦ le_rfl) hμ i⟩

/-- Erratum #10 (`NotesVRRTE3.tex:981`): `\eqref{getT}` writes `B_\nu(T)` instead of
`\tilde{B}_\nu(T) = B_\nu(T)/n^2`, yielding `T = 1` instead of `solveTempEqIoi κ_a (4 * rhs) > 1`
when `n = 2`. -/
theorem erratum_10_getT_missing_n_sq :
    let n : ℝ := 2; let κ_a : ℝ → ℝ := fun _ ↦ 1; let rhs : ℝ := planckEmissionIoi κ_a 1
    (∃! T : ℝ, 0 ≤ T ∧ planckEmissionIoi κ_a T = rhs) ∧ solveTempEqIoi κ_a rhs = 1 ∧
      (∃! T : ℝ, 0 ≤ T ∧ planckEmissionIoi κ_a T / n ^ 2 = rhs) ∧
      planckEmissionIoi κ_a (solveTempEqIoi κ_a (4 * rhs)) / n ^ 2 = rhs ∧
      1 < solveTempEqIoi κ_a (4 * rhs) ∧ solveTempEqIoi κ_a (4 * rhs) ≠ 1 := by
  intro n κ_a rhs
  have hκ_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν := fun _ _ ↦ zero_le_one
  have hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}) := by
    rw [show {ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν} = Set.Ioi (0 : ℝ) from by ext ν; simp [κ_a],
      Real.volume_Ioi]; exact ENNReal.zero_lt_top
  have h_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi (0 : ℝ)) := fun T _ ↦
    integrableOn_mul_rescaledPlanck_Ioi_of_bound (C := 1) aestronglyMeasurable_const
      (ae_of_all _ fun _ ↦ by change |(1 : ℝ)| ≤ 1; norm_num) T
  have hrhs_pos : 0 < rhs := by
    simpa [rhs, planckEmissionIoi_zero] using
      strictMonoOn_planckEmissionIoi hκ_nn hκ_pos h_int le_rfl zero_le_one zero_lt_one
  have hu2 : ∃! T : ℝ, 0 ≤ T ∧ planckEmissionIoi κ_a T / n ^ 2 = rhs :=
    (existsUnique_tempEqIoi hκ_nn hκ_pos h_int (by linarith : 0 ≤ 4 * rhs)).imp fun T hT ↦
      ⟨⟨hT.1.1, by rw [hT.1.2]; norm_num [n]⟩,
        fun y hy ↦ hT.2 y ⟨hy.1, by linarith [hy.2, show n ^ 2 = 4 by norm_num [n] ]⟩⟩
  have hspec4 := solveTempEqIoi_spec hκ_nn hκ_pos h_int (by linarith : 0 ≤ 4 * rhs)
  have hgt1 : 1 < solveTempEqIoi κ_a (4 * rhs) := by
    by_contra! hle
    have := (strictMonoOn_planckEmissionIoi hκ_nn hκ_pos h_int).monotoneOn hspec4.1 zero_le_one hle
    linarith [hspec4.2]
  exact ⟨existsUnique_tempEqIoi hκ_nn hκ_pos h_int hrhs_pos.le,
    (solveTempEqIoi_eq_iff hκ_nn hκ_pos h_int hrhs_pos.le zero_le_one).mpr rfl,
    hu2, by rw [hspec4.2]; norm_num [n], hgt1, hgt1.ne'⟩

end
end Papers.arxiv_2407_02108
