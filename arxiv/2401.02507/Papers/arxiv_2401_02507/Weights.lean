module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Growth-Function Weights and Weighted Forelli–Rudin Estimates

Formalization of growth functions, upper- and lower-type classes $\mathscr{U}$ and $\mathscr{L}$,
weights $\mathcal{T}_\Phi^{\vec{\varepsilon}}$ (`weightOmega`) and $\omega_0$ (`weightOmega0`),
dyadic and multiplicative scaling bounds, and weighted Forelli–Rudin estimates.

## Main declarations

* `IsGrowthFunction`, `IsUpperType`, `IsLowerType`,
  `InClassU`, `InClassL`, `IsAdmissibleGrowth`,
  `IsGrowthFunction.map_zero`, `IsGrowthFunction.tendsto_atTop`,
  `IsAdmissibleGrowth.pos`, `IsAdmissibleGrowth.exists_upper_bound`,
  `IsAdmissibleGrowth.exists_lower_power_bound`: growth functions and bounds.
* `inClassL_max_zero`, `inClassU_max_zero`,
  `inClassU_rpow_two`, `inClassL_rpow_half`,
  `not_inClassL_log_one_add_max`, `not_inClassU_log_one_add_max`:
  admissibility witnesses.
* `weightOmega`, `weightOmega0`,
  `weightOmega_two_zpow_mul_le`, `weightOmega_le_two_zpow_mul`,
  `weightOmega_div_le`, `weightOmega_mul_le`,
  `weightOmega_inv_mul_le_inv`, `weightOmega_inv_mul_le_full`,
  `weightOmega_inv_mul_le`, `weightOmega_le_weightOmega0`,
  `weightOmega_le_one_add_posLog`, `weightOmega0_le_weightOmega`,
  `max_log_zero_le_weightOmega`, `max_log_inv_zero_le_weightOmega`:
  weights and scaling inequalities.
* `integrableOn_rpow_Ioo`, `integral_rpow_Ioo`,
  `integrableOn_weightOmega_neg_rpow_mul_rpow_Ioo`,
  `integral_weightOmega_neg_rpow_mul_rpow_Ioo_equiv`,
  `integrableOn_weightOmega_rpow_mul_rpow_Ioo`,
  `integral_weightOmega_rpow_mul_rpow_Ioo_equiv`,
  `integrableOn_rpow_div_add_rpow_Ioi`,
  `integral_rpow_div_add_rpow_Ioi`,
  `exists_pos_integral_rpow_div_add_rpow_Ioi`,
  `integrableOn_weightOmega_neg_rpow_forelliRudin_Ioi`,
  `integral_weightOmega_neg_rpow_forelliRudin_Ioi_equiv`,
  `integrableOn_weightOmega_rpow_forelliRudin_Ioi`,
  `integral_weightOmega_rpow_forelliRudin_Ioi_equiv`:
  weighted interval and Forelli–Rudin estimates.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 1 (`ll. 133–160`): `IsGrowthFunction`, `IsUpperType`,
  `IsLowerType`, `InClassU`, `InClassL`,
  `IsAdmissibleGrowth`, `weightOmega`.
* Section 2.1 (`ll. 230–314`): `\label{lem:omegainterval1}`, `\label{lem:FR2}`.
* Section 4.1 (`ll. 485–493`): `weightOmega0`, `weightOmega_div_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Filter MeasureTheory Real Set Topology

/-! ### Growth functions and admissibility classes -/

section GrowthFunctions

/-- A growth function $\Phi \colon \mathbb{R}_+ \to \mathbb{R}_+$ is nonnegative, continuous,
nondecreasing, and onto $[0, \infty)$. -/
def IsGrowthFunction (Φ : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 ≤ Φ t) ∧ ContinuousOn Φ (Set.Ici 0) ∧
    MonotoneOn Φ (Set.Ici 0) ∧ Set.SurjOn Φ (Set.Ici 0) (Set.Ici 0)
theorem isGrowthFunction_def (Φ : ℝ → ℝ) :
    IsGrowthFunction Φ = ((∀ t, 0 ≤ t → 0 ≤ Φ t) ∧ ContinuousOn Φ (Set.Ici 0) ∧
      MonotoneOn Φ (Set.Ici 0) ∧ Set.SurjOn Φ (Set.Ici 0) (Set.Ici 0)) := rfl
@[simp, grind =]
theorem isGrowthFunction_iff (Φ : ℝ → ℝ) :
    IsGrowthFunction Φ ↔ (∀ t, 0 ≤ t → 0 ≤ Φ t) ∧ ContinuousOn Φ (Set.Ici 0) ∧
      MonotoneOn Φ (Set.Ici 0) ∧ Set.SurjOn Φ (Set.Ici 0) (Set.Ici 0) := Iff.rfl
/-- Nonnegativity on $[0, \infty)$ for a growth function. -/
theorem IsGrowthFunction.nonneg {Φ : ℝ → ℝ} (h : IsGrowthFunction Φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Φ t := h.1 t ht
/-- Continuity on $[0, \infty)$ for a growth function. -/
theorem IsGrowthFunction.continuousOn {Φ : ℝ → ℝ} (h : IsGrowthFunction Φ) :
    ContinuousOn Φ (Set.Ici 0) := h.2.1
/-- Monotonicity on $[0, \infty)$ for a growth function. -/
theorem IsGrowthFunction.monotoneOn {Φ : ℝ → ℝ} (h : IsGrowthFunction Φ) :
    MonotoneOn Φ (Set.Ici 0) := h.2.2.1
/-- Surjectivity of $[0, \infty)$ onto $[0, \infty)$ for a growth function. -/
theorem IsGrowthFunction.surjOn {Φ : ℝ → ℝ} (h : IsGrowthFunction Φ) :
    Set.SurjOn Φ (Set.Ici 0) (Set.Ici 0) := h.2.2.2
/-- Every growth function vanishes at `0`. -/
theorem IsGrowthFunction.map_zero {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) : Φ 0 = 0 := by
  obtain ⟨t, ht, hft⟩ := hΦ.surjOn (Set.mem_Ici.mpr le_rfl)
  exact le_antisymm ((hΦ.monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht).trans_eq hft)
    (hΦ.nonneg le_rfl)
/-- Every growth function tends to `+∞` as `t → +∞`. -/
theorem IsGrowthFunction.tendsto_atTop {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) :
    Tendsto Φ atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨t₀, ht₀, hft₀⟩ := hΦ.surjOn (show max b 0 ∈ Set.Ici (0 : ℝ) from le_max_right b 0)
  exact ⟨t₀, fun t ht ↦
    (le_max_left b 0).trans (hft₀.symm.trans_le (hΦ.monotoneOn ht₀ (ht₀.trans ht) ht))⟩

/-- A growth function `Φ` has upper type `p > 0` if
`∃ C > 0, ∀ s > 0, ∀ t ≥ 1, Φ (s * t) ≤ C * t ^ p * Φ s`. -/
def IsUpperType (Φ : ℝ → ℝ) (p : ℝ) : Prop :=
  IsGrowthFunction Φ ∧ 0 < p ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → ∀ t, 1 ≤ t → Φ (s * t) ≤ C * t ^ p * Φ s
theorem isUpperType_def (Φ : ℝ → ℝ) (p : ℝ) :
    IsUpperType Φ p = (IsGrowthFunction Φ ∧ 0 < p ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → ∀ t, 1 ≤ t → Φ (s * t) ≤ C * t ^ p * Φ s) := rfl
@[simp, grind =]
theorem isUpperType_iff (Φ : ℝ → ℝ) (p : ℝ) :
    IsUpperType Φ p ↔ IsGrowthFunction Φ ∧ 0 < p ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → ∀ t, 1 ≤ t → Φ (s * t) ≤ C * t ^ p * Φ s := Iff.rfl
/-- Underlying growth-function property of an upper-type function. -/
theorem IsUpperType.isGrowthFunction {Φ : ℝ → ℝ} {p : ℝ} (h : IsUpperType Φ p) :
    IsGrowthFunction Φ := h.1

/-- A growth function `Φ` has lower type `p > 0` if
`∃ C > 0, ∀ s > 0, ∀ t ∈ (0, 1], Φ (s * t) ≤ C * t ^ p * Φ s`. -/
def IsLowerType (Φ : ℝ → ℝ) (p : ℝ) : Prop :=
  IsGrowthFunction Φ ∧ 0 < p ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → ∀ t, 0 < t → t ≤ 1 → Φ (s * t) ≤ C * t ^ p * Φ s
theorem isLowerType_def (Φ : ℝ → ℝ) (p : ℝ) :
    IsLowerType Φ p = (IsGrowthFunction Φ ∧ 0 < p ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → ∀ t, 0 < t → t ≤ 1 → Φ (s * t) ≤ C * t ^ p * Φ s) := rfl
@[simp, grind =]
theorem isLowerType_iff (Φ : ℝ → ℝ) (p : ℝ) :
    IsLowerType Φ p ↔ IsGrowthFunction Φ ∧ 0 < p ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → ∀ t, 0 < t → t ≤ 1 → Φ (s * t) ≤ C * t ^ p * Φ s := Iff.rfl
/-- Underlying growth-function property of a lower-type function. -/
theorem IsLowerType.isGrowthFunction {Φ : ℝ → ℝ} {p : ℝ} (h : IsLowerType Φ p) :
    IsGrowthFunction Φ := h.1

/-- Class $\mathscr{U}$: growth functions of upper type $p \ge 1$ with $t \mapsto \Phi(t)/t$
nondecreasing on $(0, \infty)$. -/
def InClassU (Φ : ℝ → ℝ) : Prop :=
  ∃ p : ℝ, 1 ≤ p ∧ IsUpperType Φ p ∧ MonotoneOn (fun t ↦ Φ t / t) (Set.Ioi 0)
theorem inClassU_def (Φ : ℝ → ℝ) : InClassU Φ =
    (∃ p : ℝ, 1 ≤ p ∧ IsUpperType Φ p ∧ MonotoneOn (fun t ↦ Φ t / t) (Set.Ioi 0)) := rfl
@[simp, grind =]
theorem inClassU_iff (Φ : ℝ → ℝ) : InClassU Φ ↔
    ∃ p : ℝ, 1 ≤ p ∧ IsUpperType Φ p ∧ MonotoneOn (fun t ↦ Φ t / t) (Set.Ioi 0) := Iff.rfl
/-- Underlying growth-function property for class $\mathscr{U}$. -/
theorem InClassU.isGrowthFunction {Φ : ℝ → ℝ} (h : InClassU Φ) : IsGrowthFunction Φ :=
  let ⟨_, _, hup, _⟩ := h; hup.1

/-- Class $\mathscr{L}$: growth functions of lower type $p \in (0, 1]$ with $t \mapsto \Phi(t)/t$
nonincreasing on $(0, \infty)$. -/
def InClassL (Φ : ℝ → ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ IsLowerType Φ p ∧ AntitoneOn (fun t ↦ Φ t / t) (Set.Ioi 0)
theorem inClassL_def (Φ : ℝ → ℝ) : InClassL Φ =
    (∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ IsLowerType Φ p ∧ AntitoneOn (fun t ↦ Φ t / t) (Set.Ioi 0)) := rfl
@[simp, grind =]
theorem inClassL_iff (Φ : ℝ → ℝ) : InClassL Φ ↔
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ IsLowerType Φ p ∧ AntitoneOn (fun t ↦ Φ t / t) (Set.Ioi 0) := Iff.rfl
/-- Underlying growth-function property for class $\mathscr{L}$. -/
theorem InClassL.isGrowthFunction {Φ : ℝ → ℝ} (h : InClassL Φ) : IsGrowthFunction Φ :=
  let ⟨_, _, _, hlow, _⟩ := h; hlow.1

/-- Admissible growth functions $\mathscr{L} \cup \mathscr{U}$. -/
def IsAdmissibleGrowth (Φ : ℝ → ℝ) : Prop := InClassL Φ ∨ InClassU Φ

theorem isAdmissibleGrowth_def (Φ : ℝ → ℝ) :
    IsAdmissibleGrowth Φ = (InClassL Φ ∨ InClassU Φ) := rfl
@[simp, grind =]
theorem isAdmissibleGrowth_iff (Φ : ℝ → ℝ) :
    IsAdmissibleGrowth Φ ↔ InClassL Φ ∨ InClassU Φ := Iff.rfl

/-- Underlying growth-function property of an admissible growth function. -/
theorem IsAdmissibleGrowth.isGrowthFunction {Φ : ℝ → ℝ} (h : IsAdmissibleGrowth Φ) :
    IsGrowthFunction Φ := h.elim InClassL.isGrowthFunction InClassU.isGrowthFunction
/-- An admissible growth function vanishes at `0`. -/
theorem IsAdmissibleGrowth.map_zero {Φ : ℝ → ℝ} (h : IsAdmissibleGrowth Φ) : Φ 0 = 0 :=
  h.isGrowthFunction.map_zero
/-- An admissible growth function tends to `+∞` at `+∞`. -/
theorem IsAdmissibleGrowth.tendsto_atTop {Φ : ℝ → ℝ} (h : IsAdmissibleGrowth Φ) :
    Tendsto Φ atTop atTop := h.isGrowthFunction.tendsto_atTop

/-- Strict positivity on $(0, \infty)$ for upper-type growth functions. -/
theorem IsUpperType.pos {Φ : ℝ → ℝ} {p : ℝ} (hΦ : IsUpperType Φ p) {s : ℝ} (hs : 0 < s) :
    0 < Φ s := by
  obtain ⟨hG, _, C, hC, hbound⟩ := hΦ
  obtain ⟨y, hy0, hy1⟩ := hG.surjOn (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from zero_le_one)
  have hz1 : 1 ≤ Φ (max s y) := hy1.symm.trans_le
    (hG.monotoneOn hy0 (hs.le.trans (le_max_left s y)) (le_max_right s y))
  have hle : 1 ≤ C * (max s y / s) ^ p * Φ s := hz1.trans
    ((by rw [mul_div_cancel₀ _ hs.ne'] : Φ (max s y) = Φ (s * (max s y / s))) ▸
      hbound s hs (max s y / s) ((one_le_div hs).mpr (le_max_left s y)))
  have hpos := mul_pos hC (rpow_pos_of_pos (div_pos (hs.trans_le (le_max_left s y)) hs) p)
  exact lt_of_not_ge fun hle0 ↦
    not_lt_of_ge (hle.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le hle0)) zero_lt_one

/-- Strict positivity on $(0, \infty)$ for class $\mathscr{L}$ growth functions. -/
theorem InClassL.pos {Φ : ℝ → ℝ} (hΦ : InClassL Φ) {s : ℝ} (hs : 0 < s) : 0 < Φ s := by
  obtain ⟨_, _, _, hlow, hanti⟩ := hΦ; have hG := hlow.isGrowthFunction
  obtain ⟨x, hx0, hx1⟩ := hG.surjOn (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from zero_le_one)
  have hxpos : 0 < x := lt_of_le_of_ne hx0 fun h ↦ by
    have h0 := hG.map_zero; rw [← h, h0] at hx1; exact zero_ne_one hx1
  rcases le_or_gt x s with hxs | hsx
  · exact zero_lt_one.trans_le (hx1.symm.trans_le (hG.monotoneOn hx0 hs.le hxs))
  · have hdiv := hanti hs hxpos hsx.le; dsimp only at hdiv; rw [hx1] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv hs.le; rw [mul_div_cancel₀ _ hs.ne'] at hmul
    exact (div_pos hs hxpos).trans_le (by simpa [div_eq_mul_inv] using hmul)

/-- Strict positivity on $(0, \infty)$ for admissible growth functions. -/
theorem IsAdmissibleGrowth.pos {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {s : ℝ} (hs : 0 < s) :
    0 < Φ s := hΦ.elim (fun hL ↦ hL.pos hs) (fun ⟨_, _, hup, _⟩ ↦ hup.pos hs)

/-- Unified upper multiplicative power bound: `∃ C ≥ 1, ∃ p₀ ≥ 1, ∀ s > 0, ∀ t ≥ 1,
Φ (s * t) ≤ C * t ^ p₀ * Φ s`. -/
theorem IsAdmissibleGrowth.exists_upper_bound {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p₀ : ℝ, 1 ≤ p₀ ∧
      ∀ s, 0 < s → ∀ t, 1 ≤ t → Φ (s * t) ≤ C * t ^ p₀ * Φ s := by
  have hG := hΦ.isGrowthFunction
  rcases hΦ with ⟨_, _, _, _, hanti⟩ | ⟨p, hp1, ⟨_, _, C, _, hbound⟩, _⟩
  · refine ⟨1, le_rfl, 1, le_rfl, fun s hs t ht ↦ ?_⟩
    have hst : 0 < s * t := mul_pos hs (zero_lt_one.trans_le ht)
    have hmul := mul_le_mul_of_nonneg_right (hanti hs hst (le_mul_of_one_le_right hs.le ht)) hst.le
    rw [div_mul_cancel₀ _ hst.ne'] at hmul
    exact hmul.trans_eq (by rw [rpow_one, one_mul, div_mul_eq_mul_div, mul_comm (Φ s) (s * t),
      mul_assoc, mul_div_cancel_left₀ _ hs.ne', mul_comm])
  · exact ⟨max C 1, le_max_right C 1, p, hp1, fun s hs t ht ↦ (hbound s hs t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1)
        (rpow_nonneg (zero_le_one.trans ht) p)) (hG.nonneg hs.le))⟩

/-- Unified polynomial lower bound at infinity: `∃ c > 0, ∃ a > 0, ∀ t ≥ 1, c * t ^ a ≤ Φ t`. -/
theorem IsAdmissibleGrowth.exists_lower_power_bound {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ t, 1 ≤ t → c * t ^ a ≤ Φ t := by
  have hΦ1 : 0 < Φ 1 := hΦ.pos zero_lt_one
  rcases hΦ with ⟨p, hp0, _, ⟨_, _, C, hC, hbound⟩, _⟩ | ⟨_, _, _, hmono⟩
  · refine ⟨Φ 1 / C, div_pos hΦ1 hC, p, hp0, fun t ht ↦ ?_⟩
    have htpos : 0 < t := zero_lt_one.trans_le ht
    have h1 := hbound t htpos t⁻¹ (inv_pos.mpr htpos) (inv_le_one_of_one_le₀ ht)
    rw [mul_inv_cancel₀ htpos.ne', inv_rpow htpos.le] at h1
    have htp : 0 < t ^ p := rpow_pos_of_pos htpos p
    have hmul := mul_le_mul_of_nonneg_right h1 (div_pos htp hC).le
    have hrhs : C * (t ^ p)⁻¹ * Φ t * (t ^ p / C) = Φ t := by field_simp [hC.ne', htp.ne']
    rwa [show Φ 1 * (t ^ p / C) = Φ 1 / C * t ^ p by ring, hrhs] at hmul
  · refine ⟨Φ 1, hΦ1, 1, zero_lt_one, fun t ht ↦ ?_⟩
    have htpos : 0 < t := zero_lt_one.trans_le ht
    have hdiv := hmono zero_lt_one htpos ht; dsimp only at hdiv; rw [div_one] at hdiv
    have hmul := mul_le_mul_of_nonneg_right hdiv htpos.le
    rw [div_mul_cancel₀ _ htpos.ne'] at hmul; simpa [rpow_one] using hmul

end GrowthFunctions

/-! ### Growth-function witnesses -/

section Witnesses

private lemma isGrowthFunction_rpow_max_zero {q : ℝ} (hq : 0 < q) :
    IsGrowthFunction (fun t : ℝ ↦ (max t 0) ^ q) := by
  refine ⟨fun t _ ↦ rpow_nonneg (le_max_right t 0) q,
    (continuous_id.max continuous_const).continuousOn.rpow_const fun _ _ ↦ Or.inr hq.le,
    fun _ _ _ _ hxy ↦ rpow_le_rpow (le_max_right _ 0) (max_le_max_right 0 hxy) hq.le,
    fun y hy ↦ ⟨y ^ q⁻¹, rpow_nonneg hy q⁻¹, ?_⟩⟩
  dsimp only; rw [max_eq_left (rpow_nonneg hy q⁻¹), ← rpow_mul hy, inv_mul_cancel₀ hq.ne', rpow_one]

private lemma isGrowthFunction_max_zero : IsGrowthFunction (fun t : ℝ ↦ max t 0) := by
  simpa [rpow_one] using isGrowthFunction_rpow_max_zero zero_lt_one

/-- The function `t ↦ max t 0` belongs to class $\mathscr{L}$. -/
theorem inClassL_max_zero : InClassL (fun t : ℝ ↦ max t 0) :=
  ⟨1, zero_lt_one, le_rfl, ⟨isGrowthFunction_max_zero, zero_lt_one, 1, zero_lt_one,
    fun s hs t ht _ ↦ by dsimp only; rw [max_eq_left (mul_pos hs ht).le, max_eq_left hs.le,
      rpow_one, one_mul, mul_comm s t]⟩, fun x hx y hy _ ↦ by
    dsimp only; rw [max_eq_left hx.le, div_self hx.ne', max_eq_left hy.le, div_self hy.ne']⟩

/-- The function `t ↦ max t 0` belongs to class $\mathscr{U}$. -/
theorem inClassU_max_zero : InClassU (fun t : ℝ ↦ max t 0) :=
  ⟨1, le_rfl, ⟨isGrowthFunction_max_zero, zero_lt_one, 1, zero_lt_one,
    fun s hs t ht ↦ by dsimp only; rw [max_eq_left (mul_pos hs (zero_lt_one.trans_le ht)).le,
      max_eq_left hs.le, rpow_one, one_mul, mul_comm s t]⟩, fun x hx y hy _ ↦ by
    dsimp only; rw [max_eq_left hx.le, div_self hx.ne', max_eq_left hy.le, div_self hy.ne']⟩

/-- The function `t ↦ max t 0` is an admissible growth function. -/
theorem isAdmissibleGrowth_max_zero : IsAdmissibleGrowth (fun t : ℝ ↦ max t 0) :=
  Or.inl inClassL_max_zero

/-- The function `t ↦ (max t 0) ^ (2 : ℝ)` belongs to class $\mathscr{U}$. -/
theorem inClassU_rpow_two : InClassU (fun t : ℝ ↦ (max t 0) ^ (2 : ℝ)) :=
  ⟨2, by norm_num, ⟨isGrowthFunction_rpow_max_zero (by norm_num), by norm_num, 1, zero_lt_one,
    fun s hs t ht ↦ by dsimp only; rw [max_eq_left (mul_pos hs (zero_lt_one.trans_le ht)).le,
      max_eq_left hs.le, mul_rpow hs.le (zero_le_one.trans ht), one_mul, mul_comm]⟩,
    fun x hx y hy hxy ↦ by
      dsimp only; rw [max_eq_left hx.le, max_eq_left hy.le, show (2 : ℝ) = (2 : ℕ) by norm_num,
        rpow_natCast, rpow_natCast, sq, sq, mul_div_cancel_right₀ _ hx.ne',
        mul_div_cancel_right₀ _ hy.ne']; exact hxy⟩

/-- The function `t ↦ (max t 0) ^ (1 / 2 : ℝ)` belongs to class $\mathscr{L}$. -/
theorem inClassL_rpow_half : InClassL (fun t : ℝ ↦ (max t 0) ^ (1 / 2 : ℝ)) := by
  refine ⟨1 / 2, by norm_num, by norm_num, ⟨isGrowthFunction_rpow_max_zero (by norm_num),
    by norm_num, 1, zero_lt_one, fun s hs t ht _ ↦ by dsimp only; rw [max_eq_left
      (mul_pos hs ht).le, max_eq_left hs.le, mul_rpow hs.le ht.le, one_mul, mul_comm]⟩,
    fun x hx y hy hxy ↦ ?_⟩
  dsimp only
  have hdiv : ∀ {u : ℝ}, 0 < u → (max u 0) ^ (1 / 2 : ℝ) / u = u ^ (-1 / 2 : ℝ) := fun hu ↦ by
    rw [max_eq_left hu.le, div_eq_mul_inv, ← rpow_neg_one _, ← rpow_add hu]; norm_num
  rw [hdiv hx, hdiv hy]; exact rpow_le_rpow_of_nonpos hx hxy (by norm_num)

/-- The function `t ↦ Real.log (1 + max t 0)` is a growth function. -/
theorem isGrowthFunction_log_one_add_max :
    IsGrowthFunction (fun t : ℝ ↦ Real.log (1 + max t 0)) := by
  refine ⟨fun t _ ↦ Real.log_nonneg (by linarith [le_max_right t 0]),
    (continuous_const.add (continuous_id.max continuous_const)).continuousOn.log
      fun x _ ↦ by simp only [Pi.add_apply, id_eq]; linarith [le_max_right x 0],
    fun x _ y _ hxy ↦ Real.log_le_log (by linarith [le_max_right x 0])
      (by linarith [max_le_max_right (0 : ℝ) hxy]), fun y hy ↦ ?_⟩
  have hexp : 0 ≤ Real.exp y - 1 := sub_nonneg.mpr (Real.one_le_exp hy)
  exact ⟨Real.exp y - 1, hexp, by dsimp only; rw [max_eq_left hexp, add_sub_cancel, Real.log_exp]⟩

/-- The growth function `t ↦ Real.log (1 + max t 0)` does not belong to class $\mathscr{L}$. -/
theorem not_inClassL_log_one_add_max : ¬ InClassL (fun t : ℝ ↦ Real.log (1 + max t 0)) := by
  intro hL
  obtain ⟨c, hc, a, ha, hbound⟩ := IsAdmissibleGrowth.exists_lower_power_bound (Or.inl hL)
  have hpow : Tendsto (fun t : ℝ ↦ Real.log 2 * t ^ (-a)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.log 2)).mul (tendsto_rpow_neg_atTop ha)
  have hlim : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t ^ a) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hpow.add (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero)
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
        div_nonneg (Real.log_nonneg (by linarith)) (rpow_nonneg (zero_le_one.trans ht) a))
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have h1 := Real.log_le_log (by linarith) (show 1 + t ≤ 2 * t by linarith)
    rw [Real.log_mul two_ne_zero ht0.ne'] at h1
    exact (div_le_div_of_nonneg_right h1 (rpow_nonneg ht0.le a)).trans_eq
      (by rw [add_div, rpow_neg ht0.le, div_eq_mul_inv])
  have hge : ∀ᶠ t in atTop, c ≤ Real.log (1 + t) / t ^ a :=
    (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
      have hb := hbound t ht; rw [max_eq_left (zero_le_one.trans ht)] at hb
      exact (le_div_iff₀ (rpow_pos_of_pos (zero_lt_one.trans_le ht) a)).mpr (by linarith)
  exact absurd (ge_of_tendsto hlim hge) hc.not_ge

/-- The growth function `t ↦ Real.log (1 + max t 0)` does not belong to class $\mathscr{U}$. -/
theorem not_inClassU_log_one_add_max : ¬ InClassU (fun t : ℝ ↦ Real.log (1 + max t 0)) := by
  intro ⟨_, _, _, hmono⟩
  have hle := hmono zero_lt_one (by norm_num) (by norm_num : (1 : ℝ) ≤ 4)
  norm_num at hle
  have hlt : Real.log 5 < 4 * Real.log 2 := by
    rw [← Real.log_rpow zero_lt_two]; exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- The growth function `t ↦ Real.log (1 + max t 0)` is not admissible. -/
theorem not_isAdmissibleGrowth_log_one_add_max :
    ¬ IsAdmissibleGrowth (fun t : ℝ ↦ Real.log (1 + max t 0)) :=
  fun h ↦ h.elim not_inClassL_log_one_add_max not_inClassU_log_one_add_max

end Witnesses

/-! ### Logarithmic-growth weights and scaling bounds -/

section Weights

/-- The logarithmic-growth weight
$\mathcal{T}_\Phi^{\vec{\varepsilon}}(t) =
1 + \varepsilon_1 \ln_+(\Phi(1/t)) + \varepsilon_2 \ln_+(\Phi(t))$. -/
def weightOmega (Φ : ℝ → ℝ) (ε : Bool × Bool) (t : ℝ) : ℝ :=
  1 + (if ε.1 then max (Real.log (Φ t⁻¹)) 0 else 0) + (if ε.2 then max (Real.log (Φ t)) 0 else 0)

theorem weightOmega_def (Φ : ℝ → ℝ) (ε : Bool × Bool) (t : ℝ) :
    weightOmega Φ ε t = 1 + (if ε.1 then max (Real.log (Φ t⁻¹)) 0 else 0) +
      (if ε.2 then max (Real.log (Φ t)) 0 else 0) := rfl
@[simp, grind =]
theorem weightOmega_apply (Φ : ℝ → ℝ) (ε : Bool × Bool) (t : ℝ) :
    weightOmega Φ ε t = 1 + (if ε.1 then max (Real.log (Φ t⁻¹)) 0 else 0) +
      (if ε.2 then max (Real.log (Φ t)) 0 else 0) := rfl

/-- The canonical logarithmic weight
$\omega_0^{\vec{\varepsilon}}(y) = 1 + \varepsilon_1 \ln_+(1/y) + \varepsilon_2 \ln_+(y)$. -/
def weightOmega0 (ε : Bool × Bool) (y : ℝ) : ℝ :=
  1 + (if ε.1 then max (Real.log y⁻¹) 0 else 0) + (if ε.2 then max (Real.log y) 0 else 0)
theorem weightOmega0_def (ε : Bool × Bool) (y : ℝ) :
    weightOmega0 ε y = 1 + (if ε.1 then max (Real.log y⁻¹) 0 else 0) +
      (if ε.2 then max (Real.log y) 0 else 0) := rfl
@[simp, grind =]
theorem weightOmega0_apply (ε : Bool × Bool) (y : ℝ) :
    weightOmega0 ε y = 1 + (if ε.1 then max (Real.log y⁻¹) 0 else 0) +
      (if ε.2 then max (Real.log y) 0 else 0) := rfl

/-- On $[0, \infty)$, `weightOmega0 ε` agrees with `weightOmega (fun t ↦ max t 0) ε`. -/
theorem weightOmega0_eq_weightOmega (ε : Bool × Bool) {y : ℝ} (hy : 0 ≤ y) :
    weightOmega0 ε y = weightOmega (fun t ↦ max t 0) ε y := by
  simp [weightOmega0_apply, weightOmega_apply, max_eq_left hy, max_eq_left (inv_nonneg.mpr hy)]

/-- Inversion swaps the boolean flags in `weightOmega0`. -/
theorem weightOmega0_inv (ε : Bool × Bool) (y : ℝ) :
    weightOmega0 ε y⁻¹ = weightOmega0 (ε.2, ε.1) y := by
  simp only [weightOmega0_apply, inv_inv]; ring

/-- Every weight `weightOmega Φ ε t` is at least `1`. -/
theorem one_le_weightOmega (Φ : ℝ → ℝ) (ε : Bool × Bool) (t : ℝ) :
    1 ≤ weightOmega Φ ε t := by
  rcases ε with ⟨_ | _, _ | _⟩ <;> simp only [weightOmega_apply, Bool.false_eq_true, ↓reduceIte,
    add_zero] <;> linarith [le_max_right (Real.log (Φ t⁻¹)) 0, le_max_right (Real.log (Φ t)) 0]
/-- Every weight `weightOmega Φ ε t` is strictly positive. -/
theorem weightOmega_pos (Φ : ℝ → ℝ) (ε : Bool × Bool) (t : ℝ) :
    0 < weightOmega Φ ε t := zero_lt_one.trans_le (one_le_weightOmega Φ ε t)

/-- Every auxiliary weight `weightOmega0 ε y` is at least `1`. -/
theorem one_le_weightOmega0 (ε : Bool × Bool) (y : ℝ) : 1 ≤ weightOmega0 ε y := by
  rcases ε with ⟨_ | _, _ | _⟩ <;> simp only [weightOmega0_apply, Bool.false_eq_true, ↓reduceIte,
    add_zero] <;> linarith [le_max_right (Real.log y⁻¹) 0, le_max_right (Real.log y) 0]

/-- Every auxiliary weight `weightOmega0 ε y` is strictly positive. -/
theorem weightOmega0_pos (ε : Bool × Bool) (y : ℝ) : 0 < weightOmega0 ε y :=
  zero_lt_one.trans_le (one_le_weightOmega0 ε y)

private lemma continuousOn_max_log_Ici :
    ContinuousOn (fun y : ℝ ↦ max (Real.log y) 0) (Set.Ici 0) := by
  intro y hy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hypos
  · have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] 0 := by
      rw [← Set.Ici_inter_Iio]; exact inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds zero_lt_one)
    refine ContinuousWithinAt.congr_of_eventuallyEq (continuousWithinAt_const (b := (0 : ℝ)))
      (eventually_of_mem hmem fun z hz ↦ ?_) (by simp)
    rcases eq_or_lt_of_le hz.1 with rfl | hzpos <;>
      [simp; exact max_eq_right (Real.log_nonpos hzpos.le hz.2.le)]
  · exact ((continuous_id.max (continuous_const (y := (0 : ℝ)))).continuousAt.comp
      (Real.continuousAt_log hypos.ne')).continuousWithinAt

/-- The weight `weightOmega Φ ε` is continuous on `(0, ∞)` whenever `Φ` is a growth function. -/
theorem continuousOn_weightOmega {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) :
    ContinuousOn (weightOmega Φ ε) (Set.Ioi 0) := by
  have hc1 : ContinuousOn (fun t : ℝ ↦ max (Real.log (Φ t)) 0) (Set.Ioi 0) :=
    continuousOn_max_log_Ici.comp (hΦ.continuousOn.mono Set.Ioi_subset_Ici_self)
      fun t ht ↦ hΦ.nonneg (Set.mem_Ioi.mp ht).le
  have hc2 : ContinuousOn (fun t : ℝ ↦ max (Real.log (Φ t⁻¹)) 0) (Set.Ioi 0) :=
    hc1.comp (continuousOn_inv₀.mono fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')
      fun _ ht ↦ inv_pos.mpr (Set.mem_Ioi.mp ht)
  rw [show weightOmega Φ ε = fun t ↦ 1 + (if ε.1 then max (Real.log (Φ t⁻¹)) 0 else 0) +
      (if ε.2 then max (Real.log (Φ t)) 0 else 0) from funext (weightOmega_apply Φ ε)]
  refine (continuousOn_const.add ?_).add ?_
  · cases ε.1 <;> [exact continuousOn_const; exact hc2]
  · cases ε.2 <;> [exact continuousOn_const; exact hc1]

/-- The auxiliary weight `weightOmega0 ε` is continuous on `(0, ∞)`. -/
theorem continuousOn_weightOmega0 (ε : Bool × Bool) : ContinuousOn (weightOmega0 ε) (Set.Ioi 0) :=
  (continuousOn_weightOmega isGrowthFunction_max_zero ε).congr
    fun _ hy ↦ weightOmega0_eq_weightOmega ε (Set.mem_Ioi.mp hy).le

/-- `weightOmega Φ ε` is a.e. strongly measurable on `(0, ∞)` for any measure `μ`. -/
theorem aestronglyMeasurable_weightOmega {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (μ : Measure ℝ) :
    AEStronglyMeasurable (weightOmega Φ ε) (μ.restrict (Set.Ioi 0)) :=
  (continuousOn_weightOmega hΦ ε).aestronglyMeasurable measurableSet_Ioi

/-- The restriction of `weightOmega Φ ε` to `(0, ∞)` is measurable. -/
theorem measurable_domRestrict_weightOmega {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) :
    Measurable ((Set.Ioi (0 : ℝ)).domRestrict (weightOmega Φ ε)) :=
  (continuousOn_iff_continuous_domRestrict.mp (continuousOn_weightOmega hΦ ε)).measurable

/-- The indicator of `weightOmega Φ ε` on `(0, ∞)` is measurable on `ℝ`. -/
theorem measurable_indicator_weightOmega {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) :
    Measurable ((Set.Ioi (0 : ℝ)).indicator (weightOmega Φ ε)) := by
  rw [show (Set.Ioi (0 : ℝ)).indicator (weightOmega Φ ε) =
      Set.piecewise (Set.Ioi 0) (weightOmega Φ ε) 0 from by
    ext t; simp [Set.indicator, Set.piecewise]]
  exact (continuousOn_weightOmega hΦ ε).measurable_piecewise continuous_zero.continuousOn
    measurableSet_Ioi

/-- The auxiliary weight `weightOmega0 ε` is globally measurable on `ℝ`. -/
theorem measurable_weightOmega0 (ε : Bool × Bool) : Measurable (weightOmega0 ε) := by
  rw [show weightOmega0 ε = fun y ↦ 1 + (if ε.1 then max (Real.log y⁻¹) 0 else 0) +
      (if ε.2 then max (Real.log y) 0 else 0) from funext (weightOmega0_apply ε)]
  refine (measurable_const.add ?_).add ?_
  · cases ε.1 <;>
      [exact measurable_const; exact (Real.measurable_log.comp measurable_inv).max measurable_const]
  · cases ε.2 <;> [exact measurable_const; exact Real.measurable_log.max measurable_const]

private lemma weightOmega_bound_of_parts {Φ : ℝ → ℝ} (ε : Bool × Bool) {t u K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h1 : max (Real.log (Φ t⁻¹)) 0 ≤ K₁ + max (Real.log (Φ u⁻¹)) 0)
    (h2 : max (Real.log (Φ t)) 0 ≤ K₂ + max (Real.log (Φ u)) 0) :
    weightOmega Φ ε t ≤ weightOmega Φ ε u + K₁ + K₂ := by
  rcases ε with ⟨_ | _, _ | _⟩ <;>
    simp only [weightOmega_apply, Bool.false_eq_true, ↓reduceIte, add_zero] <;> linarith

private lemma weightOmega_le_sum_of_bounds {Φ : ℝ → ℝ} (ε : Bool × Bool) {y a b : ℝ}
    (h1 : max (Real.log (Φ y⁻¹)) 0 ≤ max (Real.log (Φ a⁻¹)) 0)
    (h2 : max (Real.log (Φ y)) 0 ≤ max (Real.log (Φ b)) 0) :
    weightOmega Φ ε y ≤ weightOmega Φ ε a + weightOmega Φ ε b := by
  have ha := le_max_right (Real.log (Φ a)) 0
  have hb := le_max_right (Real.log (Φ b⁻¹)) 0
  rcases ε with ⟨_ | _, _ | _⟩ <;>
    simp only [weightOmega_apply, Bool.false_eq_true, ↓reduceIte, add_zero] <;> linarith

private lemma max_log_comp_mul_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {C₀ p₀ : ℝ} (hC₀ : 1 ≤ C₀) (hp₀ : 1 ≤ p₀)
    (hup : ∀ s, 0 < s → ∀ t, 1 ≤ t → Φ (s * t) ≤ C₀ * t ^ p₀ * Φ s)
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    max (Real.log (Φ (s * u))) 0 ≤
      Real.log C₀ + p₀ * max (Real.log u) 0 + max (Real.log (Φ s)) 0 := by
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  rcases le_or_gt u 1 with hu1 | hu1
  · have hlog := max_le_max_right 0 (Real.log_le_log (hΦ.pos (mul_pos hs hu))
      (hΦ.isGrowthFunction.monotoneOn (mul_pos hs hu).le hs.le (mul_le_of_le_one_right hs.le hu1)))
    linarith [Real.log_nonneg hC₀, mul_nonneg (zero_le_one.trans hp₀) (le_max_right (Real.log u) 0)]
  · have hKu : 0 < C₀ * u ^ p₀ := mul_pos hC₀pos (rpow_pos_of_pos hu p₀)
    have hlog_le : Real.log (Φ (s * u)) ≤
        Real.log C₀ + p₀ * Real.log u + max (Real.log (Φ s)) 0 := by
      calc Real.log (Φ (s * u)) ≤ Real.log (C₀ * u ^ p₀ * Φ s) :=
            Real.log_le_log (hΦ.pos (mul_pos hs hu)) (hup s hs u hu1.le)
        _ = Real.log C₀ + p₀ * Real.log u + Real.log (Φ s) := by
            rw [Real.log_mul hKu.ne' (hΦ.pos hs).ne',
              Real.log_mul hC₀pos.ne' (rpow_pos_of_pos hu p₀).ne', Real.log_rpow hu p₀]
        _ ≤ Real.log C₀ + p₀ * Real.log u + max (Real.log (Φ s)) 0 := by
            gcongr; exact le_max_left _ _
    rw [max_eq_left (Real.log_nonneg hu1.le)]
    exact max_le hlog_le (by positivity [Real.log_nonneg hC₀, Real.log_nonneg hu1.le])

private lemma weightOmega_mul_bound_aux {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {C₀ p₀ : ℝ} (hC₀ : 1 ≤ C₀) (hp₀ : 1 ≤ p₀)
    (hup : ∀ s, 0 < s → ∀ t, 1 ≤ t → Φ (s * t) ≤ C₀ * t ^ p₀ * Φ s)
    (ε : Bool × Bool) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    weightOmega Φ ε (u * v) ≤
      (1 + 2 * Real.log C₀ + p₀) * weightOmega0 ε u * weightOmega Φ ε v := by
  have h1 : max (Real.log (Φ (u * v)⁻¹)) 0 ≤
      Real.log C₀ + p₀ * max (Real.log u⁻¹) 0 + max (Real.log (Φ v⁻¹)) 0 := by
    rw [mul_inv, mul_comm u⁻¹ v⁻¹]
    exact max_log_comp_mul_le hΦ hC₀ hp₀ hup (inv_pos.mpr hv) (inv_pos.mpr hu)
  have h2 : max (Real.log (Φ (u * v))) 0 ≤
      Real.log C₀ + p₀ * max (Real.log u) 0 + max (Real.log (Φ v)) 0 := by
    rw [mul_comm u v]; exact max_log_comp_mul_le hΦ hC₀ hp₀ hup hv hu
  have hlogC₀ : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have hm1 := le_max_right (Real.log u⁻¹) 0; have hm2 := le_max_right (Real.log u) 0
  have hm3 := le_max_right (Real.log (Φ v⁻¹)) 0; have hm4 := le_max_right (Real.log (Φ v)) 0
  rcases ε with ⟨_ | _, _ | _⟩ <;>
    simp only [weightOmega_apply, weightOmega0_apply, ↓reduceIte, Bool.false_eq_true, add_zero]
  · nlinarith
  · nlinarith [mul_nonneg hm2 hm4]
  · nlinarith [mul_nonneg hm1 hm3]
  · nlinarith [mul_nonneg (add_nonneg hm1 hm2) (add_nonneg hm3 hm4)]

/-- Dyadic forward scaling bound: `ω(2^j * t) ≤ C * (|j| + 1) * ω(t)` for `j : ℤ` and `t > 0`. -/
theorem weightOmega_two_zpow_mul_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool) (j : ℤ) (t : ℝ), 0 < t →
      weightOmega Φ ε ((2 : ℝ) ^ j * t) ≤ C * ((|j| : ℝ) + 1) * weightOmega Φ ε t := by
  obtain ⟨C₀, hC₀, p₀, hp₀, hup⟩ := hΦ.exists_upper_bound
  have hlogC₀ : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have hlog2 : 0 ≤ p₀ * Real.log 2 :=
    mul_nonneg (zero_le_one.trans hp₀) (Real.log_nonneg one_le_two)
  let C : ℝ := 1 + Real.log C₀ + p₀ * Real.log 2
  refine ⟨C, by positivity, fun ε j t ht ↦ ?_⟩
  have hadd : weightOmega Φ ε ((2 : ℝ) ^ j * t) ≤
      weightOmega Φ ε t + Real.log C₀ + |(j : ℝ)| * (p₀ * Real.log 2) := by
    have hjpos : 0 < (2 : ℝ) ^ j := zpow_pos zero_lt_two j
    have hmono : ∀ {u v : ℝ}, 0 < u → u ≤ v →
        max (Real.log (Φ u)) 0 ≤ 0 + max (Real.log (Φ v)) 0 := fun hu huv ↦ by
      rw [zero_add]
      exact max_le_max_right 0 (Real.log_le_log (hΦ.pos hu) (hΦ.isGrowthFunction.monotoneOn hu.le
        (hu.le.trans huv) huv))
    rcases le_or_gt 0 j with hj | hj
    · have hle : ((2 : ℝ) ^ j * t)⁻¹ ≤ t⁻¹ := by
        rw [mul_inv, mul_comm]
        exact mul_le_of_le_one_right (inv_pos.mpr ht).le
          (inv_le_one_of_one_le₀ (one_le_zpow₀ one_le_two hj))
      have hfwd : max (Real.log (Φ ((2 : ℝ) ^ j * t))) 0 ≤
          (Real.log C₀ + |(j : ℝ)| * (p₀ * Real.log 2)) + max (Real.log (Φ t)) 0 := by
        rw [mul_comm ((2 : ℝ) ^ j) t]
        refine (max_log_comp_mul_le hΦ hC₀ hp₀ hup ht hjpos).trans_eq ?_
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Int.cast_nonneg hj
        rw [Real.log_zpow, max_eq_left (mul_nonneg hj0 (Real.log_nonneg one_le_two)),
          abs_of_nonneg hj0]; ring
      exact (weightOmega_bound_of_parts ε le_rfl (by positivity)
        (hmono (inv_pos.mpr (mul_pos hjpos ht)) hle) hfwd).trans_eq (by ring)
    · have hinv : max (Real.log (Φ ((2 : ℝ) ^ j * t)⁻¹)) 0 ≤
          (Real.log C₀ + |(j : ℝ)| * (p₀ * Real.log 2)) + max (Real.log (Φ t⁻¹)) 0 := by
        rw [mul_inv, mul_comm ((2 : ℝ) ^ j)⁻¹ t⁻¹, ← zpow_neg]
        refine (max_log_comp_mul_le hΦ hC₀ hp₀ hup (inv_pos.mpr ht)
          (zpow_pos zero_lt_two (-j))).trans_eq ?_
        have hjneg : (0 : ℝ) ≤ -(j : ℝ) := neg_nonneg.mpr (Int.cast_nonpos.mpr hj.le)
        rw [Real.log_zpow, Int.cast_neg, max_eq_left (mul_nonneg hjneg
          (Real.log_nonneg one_le_two)), abs_of_neg (Int.cast_lt_zero.mpr hj)]; ring
      exact (weightOmega_bound_of_parts ε (by positivity) le_rfl hinv
        (hmono (mul_pos hjpos ht) (mul_le_of_le_one_left ht.le
          (zpow_le_one_of_nonpos₀ one_le_two hj.le)))).trans_eq (by ring)
  have htail := le_mul_of_one_le_right
    (show 0 ≤ Real.log C₀ + |(j : ℝ)| * (p₀ * Real.log 2) by positivity) (one_le_weightOmega Φ ε t)
  have hcoeff : 1 + Real.log C₀ + |(j : ℝ)| * (p₀ * Real.log 2) ≤ C * (|(j : ℝ)| + 1) := by
    dsimp [C]; nlinarith [abs_nonneg (j : ℝ)]
  exact (by linarith : weightOmega Φ ε ((2 : ℝ) ^ j * t) ≤
    (1 + Real.log C₀ + |(j : ℝ)| * (p₀ * Real.log 2)) * weightOmega Φ ε t).trans
    (mul_le_mul_of_nonneg_right hcoeff (weightOmega_pos Φ ε t).le)

/-- Dyadic reverse scaling bound: `ω(t) ≤ C * (|j| + 1) * ω(2^j * t)` for `j : ℤ` and `t > 0`. -/
theorem weightOmega_le_two_zpow_mul {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool) (j : ℤ) (t : ℝ), 0 < t →
      weightOmega Φ ε t ≤ C * ((|j| : ℝ) + 1) * weightOmega Φ ε ((2 : ℝ) ^ j * t) := by
  obtain ⟨C, hC, hbound⟩ := weightOmega_two_zpow_mul_le hΦ
  refine ⟨C, hC, fun ε j t ht ↦ ?_⟩
  have h := hbound ε (-j) ((2 : ℝ) ^ j * t) (mul_pos (zpow_pos zero_lt_two j) ht)
  rw [← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul,
    Int.cast_neg, abs_neg] at h; exact h

/-- Multiplicative scaling lower bound:
`ω(v) ≤ C * ω₀(y) * ω(y⁻¹ * v)` for all `y > 0` and `v > 0`. -/
theorem weightOmega_div_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool) (y v : ℝ), 0 < y → 0 < v →
      weightOmega Φ ε v ≤ C * weightOmega0 ε y * weightOmega Φ ε (y⁻¹ * v) := by
  obtain ⟨C₀, hC₀, p₀, hp₀, hup⟩ := hΦ.exists_upper_bound
  refine ⟨1 + 2 * Real.log C₀ + p₀, by positivity [Real.log_nonneg hC₀], fun ε y v hy hv ↦ ?_⟩
  have h := weightOmega_mul_bound_aux hΦ hC₀ hp₀ hup ε hy (mul_pos (inv_pos.mpr hy) hv)
  rwa [← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul] at h

/-- Multiplicative forward scaling bound: `ω(y * v) ≤ C * ω₀(y) * ω(v)` for `y > 0, v > 0`. -/
theorem weightOmega_mul_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool) (y v : ℝ), 0 < y → 0 < v →
      weightOmega Φ ε (y * v) ≤ C * weightOmega0 ε y * weightOmega Φ ε v := by
  obtain ⟨C₀, hC₀, p₀, hp₀, hup⟩ := hΦ.exists_upper_bound
  exact ⟨1 + 2 * Real.log C₀ + p₀, by positivity [Real.log_nonneg hC₀],
    fun ε y v hy hv ↦ weightOmega_mul_bound_aux hΦ hC₀ hp₀ hup ε hy hv⟩

/-- Inverse-dilation scaling bound: `ω(y⁻¹ * v) ≤ C * ω₀(y⁻¹) * ω(v)` for `y > 0, v > 0`. -/
theorem weightOmega_inv_mul_le_inv {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool) (y v : ℝ), 0 < y → 0 < v →
      weightOmega Φ ε (y⁻¹ * v) ≤ C * weightOmega0 ε y⁻¹ * weightOmega Φ ε v :=
  let ⟨C, hC, hmul⟩ := weightOmega_mul_le hΦ
  ⟨C, hC, fun ε y v hy hv ↦ hmul ε y⁻¹ v (inv_pos.mpr hy) hv⟩

/-- Inverse-dilation scaling bound against the full auxiliary weight `(true, true)`. -/
theorem weightOmega_inv_mul_le_full {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool) (y v : ℝ), 0 < y → 0 < v →
      weightOmega Φ ε (y⁻¹ * v) ≤ C * weightOmega0 (true, true) y * weightOmega Φ ε v := by
  obtain ⟨C, hC, hinv⟩ := weightOmega_inv_mul_le_inv hΦ
  refine ⟨C, hC, fun ε y v hy hv ↦ (hinv ε y v hy hv).trans ?_⟩
  have hle : weightOmega0 ε y⁻¹ ≤ weightOmega0 (true, true) y := by
    rw [weightOmega0_inv, weightOmega0_apply, weightOmega0_apply]
    rcases ε with ⟨_ | _, _ | _⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;>
      linarith [le_max_right (Real.log y⁻¹) 0, le_max_right (Real.log y) 0]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC.le) (weightOmega_pos Φ ε v).le

/-- Symmetric inverse-dilation scaling bound when `ε.1 = ε.2`:
`ω(y⁻¹ * v) ≤ C * ω₀(y) * ω(v)` for `y > 0` and `v > 0`. -/
theorem weightOmega_inv_mul_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool), ε.1 = ε.2 → ∀ (y v : ℝ), 0 < y → 0 < v →
      weightOmega Φ ε (y⁻¹ * v) ≤ C * weightOmega0 ε y * weightOmega Φ ε v := by
  obtain ⟨C, hC, hinv⟩ := weightOmega_inv_mul_le_inv hΦ
  refine ⟨C, hC, fun ε hε y v hy hv ↦ ?_⟩
  have heq : weightOmega0 ε y⁻¹ = weightOmega0 ε y := by
    rw [weightOmega0_inv]; congr 1; ext <;> simp [hε]
  exact heq ▸ hinv ε y v hy hv

/-- Counterexample showing `weightOmega_inv_mul_le` fails when `ε = (true, false)`. -/
theorem not_weightOmega_inv_mul_le_true_false :
    ¬ ∃ C : ℝ, ∀ (y v : ℝ), 0 < y → 0 < v →
      weightOmega (fun t ↦ max t 0) (true, false) (y⁻¹ * v) ≤
        C * weightOmega0 (true, false) y * weightOmega (fun t ↦ max t 0) (true, false) v := by
  rintro ⟨C, hC⟩
  let y : ℝ := Real.exp (max C 0 + 1)
  have hy : 1 ≤ y := Real.one_le_exp (by linarith [le_max_right C 0])
  have h := hC y 1 (zero_lt_one.trans_le hy) zero_lt_one
  have hw0 : weightOmega0 (true, false) y = 1 := by
    simp [weightOmega0_apply, Real.log_inv, max_eq_right (neg_nonpos.mpr (Real.log_nonneg hy))]
  have hw1 : weightOmega (fun t ↦ max t 0) (true, false) 1 = 1 := by simp [weightOmega_apply]
  have hwy : weightOmega (fun t ↦ max t 0) (true, false) (y⁻¹ * 1) = 1 + (max C 0 + 1) := by
    simp [weightOmega_apply, y, max_eq_left (Real.exp_pos _).le, Real.log_exp]
    linarith [le_max_right C 0]
  rw [hw0, hw1, hwy, mul_one, mul_one] at h; linarith [le_max_left C 0]

/-- Upper comparison: `ω(t) ≤ C * ω₀(t)` uniformly for `ε : Bool × Bool` and `t > 0`. -/
theorem weightOmega_le_weightOmega0 {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool) (t : ℝ), 0 < t →
      weightOmega Φ ε t ≤ C * weightOmega0 ε t := by
  obtain ⟨C, hC, hmul⟩ := weightOmega_mul_le hΦ
  refine ⟨C * weightOmega Φ (true, true) 1, mul_pos hC (weightOmega_pos _ _ _), fun ε t ht ↦ ?_⟩
  have h := hmul ε t 1 ht zero_lt_one; rw [mul_one] at h
  have h1 : weightOmega Φ ε 1 ≤ weightOmega Φ (true, true) 1 := by
    simp only [weightOmega_apply]
    rcases ε with ⟨_ | _, _ | _⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;>
      linarith [le_max_right (Real.log (Φ 1⁻¹)) 0, le_max_right (Real.log (Φ 1)) 0]
  calc weightOmega Φ ε t ≤ C * weightOmega0 ε t * weightOmega Φ ε 1 := h
    _ ≤ C * weightOmega0 ε t * weightOmega Φ (true, true) 1 :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le (weightOmega0_pos ε t).le)
    _ = C * weightOmega Φ (true, true) 1 * weightOmega0 ε t := by ring

/-- Upper logarithmic bound: `ω(t) ≤ C * (1 + max (log t⁻¹) 0 + max (log t) 0)` for `t > 0`. -/
theorem weightOmega_le_one_add_posLog {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool) (t : ℝ), 0 < t →
      weightOmega Φ ε t ≤ C * (1 + max (Real.log t⁻¹) 0 + max (Real.log t) 0) := by
  obtain ⟨C, hC, hbound⟩ := weightOmega_le_weightOmega0 hΦ
  refine ⟨C, hC, fun ε t ht ↦ (hbound ε t ht).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  rw [weightOmega0_apply]
  rcases ε with ⟨_ | _, _ | _⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;>
    linarith [le_max_right (Real.log t⁻¹) 0, le_max_right (Real.log t) 0]

/-- Lower comparison: `ω₀(t) ≤ C * ω(t)` uniformly for `ε : Bool × Bool` and `t > 0`. -/
theorem weightOmega0_le_weightOmega {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool) (t : ℝ), 0 < t →
      weightOmega0 ε t ≤ C * weightOmega Φ ε t := by
  obtain ⟨c, hc, a, ha, hlow⟩ := hΦ.exists_lower_power_bound
  let K : ℝ := (1 + max (-Real.log c) 0) / a
  have hKpos : 0 < K := div_pos (by positivity [le_max_right (-Real.log c) 0]) ha
  have hstep : ∀ {u : ℝ}, 0 < u → max (Real.log u) 0 ≤ K * (1 + max (Real.log (Φ u)) 0) := by
    intro u hu; rcases le_or_gt u 1 with hu1 | hu1
    · rw [max_eq_right (Real.log_nonpos hu.le hu1)]
      exact mul_nonneg hKpos.le (by linarith [le_max_right (Real.log (Φ u)) 0])
    · have hl := Real.log_le_log (mul_pos hc (rpow_pos_of_pos hu a)) (hlow u hu1.le)
      rw [Real.log_mul hc.ne' (rpow_pos_of_pos hu a).ne', Real.log_rpow hu a] at hl
      have hnum : max (Real.log u) 0 * a ≤ max (Real.log (Φ u)) 0 + max (-Real.log c) 0 := by
        rw [max_eq_left (Real.log_nonneg hu1.le)]
        exact (show Real.log u * a ≤ Real.log (Φ u) + (-Real.log c) by linarith).trans
          (add_le_add (le_max_left _ _) (le_max_left _ _))
      have hprod : max (Real.log (Φ u)) 0 + max (-Real.log c) 0 ≤
          (1 + max (-Real.log c) 0) * (1 + max (Real.log (Φ u)) 0) := by
        nlinarith [le_max_right (Real.log (Φ u)) 0, le_max_right (-Real.log c) 0]
      exact ((le_div_iff₀ ha).mpr hnum).trans ((div_le_div_of_nonneg_right hprod ha.le).trans_eq
        (by dsimp [K]; ring))
  have hbool : ∀ (b : Bool) {u : ℝ}, 0 < u →
      (if b then max (Real.log u) 0 else 0) ≤ K * (1 + if b then max (Real.log (Φ u)) 0 else 0) :=
    fun b {u} hu ↦ by cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact mul_nonneg hKpos.le (by norm_num)
    | true => simpa using hstep hu
  refine ⟨1 + 2 * K, by positivity, fun ε t ht ↦ ?_⟩
  have h1 := hbool ε.1 (inv_pos.mpr ht); have h2 := hbool ε.2 ht
  rcases ε with ⟨_ | _, _ | _⟩ <;>
    simp only [weightOmega0_apply, weightOmega_apply, ↓reduceIte, Bool.false_eq_true,
      add_zero] at h1 h2 ⊢ <;>
    nlinarith [hKpos, le_max_right (Real.log (Φ t⁻¹)) 0, le_max_right (Real.log (Φ t)) 0]

/-- Lower logarithmic bound for `t ≥ 1` when `ε.2 = true`: `max (Real.log t) 0 ≤ C * ω(t)`. -/
theorem max_log_zero_le_weightOmega {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool), ε.2 = true → ∀ (t : ℝ), 1 ≤ t →
      max (Real.log t) 0 ≤ C * weightOmega Φ ε t := by
  obtain ⟨C, hC, hbound⟩ := weightOmega0_le_weightOmega hΦ
  refine ⟨C, hC, fun ε hε t ht ↦ le_trans ?_ (hbound ε t (zero_lt_one.trans_le ht))⟩
  rw [weightOmega0_apply, hε]
  rcases ε with ⟨_ | _, _⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;>
    linarith [le_max_right (Real.log t⁻¹) 0, le_max_right (Real.log t) 0]

/-- Lower logarithmic bound for `0 < t ≤ 1` when `ε.1 = true`:
`max (Real.log t⁻¹) 0 ≤ C * ω(t)`. -/
theorem max_log_inv_zero_le_weightOmega {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Bool × Bool), ε.1 = true → ∀ (t : ℝ), 0 < t → t ≤ 1 →
      max (Real.log t⁻¹) 0 ≤ C * weightOmega Φ ε t := by
  obtain ⟨C, hC, hbound⟩ := weightOmega0_le_weightOmega hΦ
  refine ⟨C, hC, fun ε hε t ht _ ↦ le_trans ?_ (hbound ε t ht)⟩
  rw [weightOmega0_apply, hε]
  rcases ε with ⟨_, _ | _⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;>
    linarith [le_max_right (Real.log t⁻¹) 0, le_max_right (Real.log t) 0]

end Weights

/-! ### Weighted interval and Forelli–Rudin integral estimates -/

section WeightedIntegrals

private lemma integral_rpow_Ioc {β : ℝ} (hβ : -1 < β) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in Set.Ioc a b, y ^ β = (b ^ (1 + β) - a ^ (1 + β)) / (1 + β) := by
  rw [← intervalIntegral.integral_of_le hab, _root_.integral_rpow (Or.inl hβ), add_comm β 1]

/-- Integrability of `y ↦ y ^ β` on `(0, t)` for `β > -1` and `t > 0`. -/
theorem integrableOn_rpow_Ioo {β : ℝ} (hβ : -1 < β) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ ↦ y ^ β) (Set.Ioo 0 t) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr hβ

/-- Exact evaluation of `∫ y in (0, t), y ^ β` for `β > -1` and `t > 0` (`k = 0` case). -/
theorem integral_rpow_Ioo {β : ℝ} (hβ : -1 < β) {t : ℝ} (ht : 0 < t) :
    ∫ y in Set.Ioo 0 t, y ^ β = t ^ (1 + β) / (1 + β) := by
  rw [← integral_Ioc_eq_integral_Ioo, integral_rpow_Ioc hβ ht.le,
    Real.zero_rpow (by linarith), sub_zero]

private def dyadicDown (t : ℝ) (n : ℕ) : Set ℝ :=
  Set.Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ)) * t) ((2 : ℝ) ^ (-(n : ℤ)) * t)

private lemma dyadicDown_subset_Ioc {t : ℝ} (ht : 0 < t) (n : ℕ) :
    dyadicDown t n ⊆ Set.Ioc 0 t := fun _ hy ↦
  ⟨(mul_pos (zpow_pos zero_lt_two _) ht).trans hy.1,
    hy.2.trans (mul_le_of_le_one_left ht.le (zpow_le_one_of_nonpos₀ one_le_two (by omega)))⟩

private lemma dyadicDown_subset_Ioi {t : ℝ} (ht : 0 < t) (n : ℕ) :
    dyadicDown t n ⊆ Set.Ioi 0 := (dyadicDown_subset_Ioc ht n).trans Set.Ioc_subset_Ioi_self

private lemma pairwise_disjoint_dyadicDown {t : ℝ} (ht : 0 < t) :
    Pairwise (fun m n ↦ Disjoint (dyadicDown t m) (dyadicDown t n)) := by
  intro m n hmn; rw [Set.disjoint_left]; intro x hxm hxn
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hlt
  · linarith [hxm.1, hxn.2, mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : -(n : ℤ) ≤ -(m + 1 : ℤ))) ht.le]
  · linarith [hxm.2, hxn.1, mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : -(m : ℤ) ≤ -(n + 1 : ℤ))) ht.le]

private lemma iUnion_dyadicDown {t : ℝ} (ht : 0 < t) : (⋃ n : ℕ, dyadicDown t n) = Set.Ioc 0 t := by
  ext x
  refine ⟨fun hx ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hx; dyadicDown_subset_Ioc ht n hn, fun hx ↦ ?_⟩
  have htend : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const t
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m * t < x := ((tendsto_order.mp htend).2 x hx.1).exists
  classical
  have hm_spec := Nat.find_spec hex
  have hm_pos : Nat.find hex ≠ 0 := fun h0 ↦ by
    rw [h0, pow_zero, one_mul] at hm_spec; exact hm_spec.not_ge hx.2
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos; rw [Nat.succ_eq_add_one] at hn
  have h1 : (2 : ℝ) ^ (-(n + 1 : ℤ)) = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [← Int.natCast_succ, zpow_neg, zpow_natCast, ← inv_pow, one_div]
  have h0 : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
  exact Set.mem_iUnion.mpr ⟨n, h1 ▸ hn ▸ hm_spec, h0 ▸ le_of_not_gt (Nat.find_min hex (by omega))⟩

private lemma integral_rpow_dyadicDown {β : ℝ} (hβ : -1 < β) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∫ y in dyadicDown t n, y ^ β =
      ((1 - (2 : ℝ) ^ (-(1 + β))) / (1 + β)) * t ^ (1 + β) * ((2 : ℝ) ^ (-(1 + β))) ^ n := by
  have hle : (2 : ℝ) ^ (-(n + 1 : ℤ)) * t ≤ (2 : ℝ) ^ (-(n : ℤ)) * t :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) ht.le
  rw [dyadicDown, integral_rpow_Ioc hβ hle]
  have hpow : ∀ m : ℕ, ((2 : ℝ) ^ (-(m : ℤ))) ^ (1 + β) = ((2 : ℝ) ^ (-(1 + β))) ^ m := fun m ↦ by
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm (m : ℝ) (1 + β), Real.rpow_mul (by norm_num), Real.rpow_natCast,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  rw [Real.mul_rpow (zpow_pos zero_lt_two _).le ht.le,
    Real.mul_rpow (zpow_pos zero_lt_two _).le ht.le, hpow n, ← Nat.cast_add_one n, hpow (n + 1),
    pow_succ]; ring

private lemma rpow_le_mul_rpow_abs {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 1 ≤ K)
    (hab : a ≤ K * b) (hba : b ≤ K * a) (s : ℝ) :
    K ^ (-|s|) * b ^ s ≤ a ^ s ∧ a ^ s ≤ K ^ |s| * b ^ s := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    refine ⟨?_, (Real.rpow_le_rpow ha.le hab hs).trans_eq (Real.mul_rpow hKpos.le hb.le)⟩
    have h1 := (Real.rpow_le_rpow hb.le hba hs).trans_eq (Real.mul_rpow hKpos.le ha.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hKpos (-s)).le
    rwa [← mul_assoc, ← Real.rpow_add hKpos, neg_add_cancel, Real.rpow_zero, one_mul] at h2
  · rw [abs_of_neg hs]; refine ⟨?_, ?_⟩
    · rw [neg_neg, ← Real.mul_rpow hKpos.le hb.le]; exact Real.rpow_le_rpow_of_nonpos ha hab hs.le
    · have h1 : K ^ s * a ^ s ≤ b ^ s := by
        rw [← Real.mul_rpow hKpos.le ha.le]; exact Real.rpow_le_rpow_of_nonpos hb hba hs.le
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hKpos (-s)).le
      rwa [← mul_assoc, ← Real.rpow_add hKpos, neg_add_cancel, Real.rpow_zero, one_mul] at h2

private lemma summable_add_const_rpow_mul_geom {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : 1 ≤ c) (p : ℝ) : Summable (fun n : ℕ ↦ ((n : ℝ) + c) ^ p * r ^ n) := by
  let m : ℕ := Nat.ceil (max p 0)
  have hm : p ≤ (m : ℝ) := (le_max_left p 0).trans (Nat.le_ceil _)
  have hgeom := summable_pow_mul_geometric_of_norm_lt_one m (by rwa [Real.norm_of_nonneg hr0])
  have hdom : Summable (fun n : ℕ ↦ (c + 1) ^ m * (((n + 1 : ℕ) : ℝ) ^ m * r ^ n)) := by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · exact (summable_nat_add_iff 1).mp (by simp [summable_zero])
    · exact (((summable_nat_add_iff 1).mpr hgeom).mul_left ((c + 1) ^ m / r)).congr fun n ↦ by
        rw [pow_succ]; field_simp [hrpos.ne']
  refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have h1 : ((n : ℝ) + c) ^ p ≤ ((n : ℝ) + c) ^ m := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hm
  have h3 : ((n : ℝ) + c) ^ m ≤ (c + 1) ^ m * ((n + 1 : ℕ) : ℝ) ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by push_cast; nlinarith [hc]) m
  calc ((n : ℝ) + c) ^ p * r ^ n ≤ ((n : ℝ) + c) ^ m * r ^ n := by gcongr
    _ ≤ (c + 1) ^ m * ((n + 1 : ℕ) : ℝ) ^ m * r ^ n := by gcongr
    _ = (c + 1) ^ m * (((n + 1 : ℕ) : ℝ) ^ m * r ^ n) := by ring

private lemma weightOmega_dyadicDown_bounds {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (ε : Bool × Bool) {t y : ℝ}, 0 < t → ∀ n : ℕ, y ∈ dyadicDown t n →
      weightOmega Φ ε y ≤ C₁ * ((n : ℝ) + 1) * weightOmega Φ ε t ∧
      weightOmega Φ ε t ≤ C₁ * ((n : ℝ) + 1) * weightOmega Φ ε y := by
  obtain ⟨C, _, hscale⟩ := weightOmega_two_zpow_mul_le hΦ
  refine ⟨2 * C + 1, by linarith, fun ε t y ht n hy ↦ ?_⟩
  have hG := hΦ.isGrowthFunction; have hypos := dyadicDown_subset_Ioi ht n hy
  have hyt := (dyadicDown_subset_Ioc ht n hy).2
  let a : ℝ := (2 : ℝ) ^ (-(n + 1 : ℤ)) * t
  have hapos : 0 < a := mul_pos (zpow_pos zero_lt_two _) ht
  have hstep' : ∀ (k : ℤ) {z : ℝ}, 0 < z → |(k : ℝ)| = (n : ℝ) + 1 →
      weightOmega Φ ε ((2 : ℝ) ^ k * z) ≤ 2 * C * ((n : ℝ) + 1) * weightOmega Φ ε z :=
    fun k {z} hz hk ↦ (hscale ε k z hz).trans (by
      rw [hk]; have h1 : (n : ℝ) + 1 + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
      exact (by gcongr; exact (weightOmega_pos Φ ε z).le :
        C * ((n : ℝ) + 1 + 1) * weightOmega Φ ε z ≤
          C * (2 * ((n : ℝ) + 1)) * weightOmega Φ ε z).trans_eq (by ring))
  have hwa := hstep' (-(n + 1 : ℤ)) ht
    (by push_cast; rw [abs_of_neg (by linarith : -((n : ℝ) + 1) < 0), neg_neg])
  have hw2ny := hstep' (n + 1 : ℤ) hypos
    (by push_cast; rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)])
  have hwy_le := weightOmega_le_sum_of_bounds ε
    (max_le_max_right 0 (Real.log_le_log (hΦ.pos (inv_pos.mpr hypos))
      (hG.monotoneOn (inv_pos.mpr hypos).le (inv_pos.mpr hapos).le (inv_anti₀ hapos hy.1.le))))
    (max_le_max_right 0 (Real.log_le_log (hΦ.pos hypos) (hG.monotoneOn hypos.le ht.le hyt)))
  have hle_ty : t ≤ (2 : ℝ) ^ (n + 1 : ℤ) * y :=
    (show (2 : ℝ) ^ (n + 1 : ℤ) * a = t by
      rw [← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]) ▸
      mul_le_mul_of_nonneg_left hy.1.le (zpow_pos zero_lt_two _).le
  have hwt_le := weightOmega_le_sum_of_bounds ε
    (max_le_max_right 0 (Real.log_le_log (hΦ.pos (inv_pos.mpr ht))
      (hG.monotoneOn (inv_pos.mpr ht).le (inv_pos.mpr hypos).le (inv_anti₀ hypos hyt))))
    (max_le_max_right 0 (Real.log_le_log (hΦ.pos ht)
      (hG.monotoneOn ht.le (mul_pos (zpow_pos zero_lt_two _) hypos).le hle_ty)))
  have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by linarith [le_mul_of_one_le_left (weightOmega_pos Φ ε t).le hn1],
    by linarith [le_mul_of_one_le_left (weightOmega_pos Φ ε y).le hn1]⟩

private lemma continuousOn_weightOmega_rpow_mul_rpow {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (s β : ℝ) :
    ContinuousOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ s * y ^ β) (Set.Ioi 0) :=
  ((continuousOn_weightOmega hΦ ε).rpow_const (p := s) fun _ _ ↦
    Or.inl (weightOmega_pos Φ ε _).ne').mul
    (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (Set.mem_Ioi.mp hy).ne')

private lemma integral_weightOmega_rpow_mul_rpow_Ioo_data {Φ : ℝ → ℝ}
    (hΦ : IsAdmissibleGrowth Φ) {β : ℝ} (hβ : -1 < β) (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ (ε : Bool × Bool) (t : ℝ), 0 < t →
      IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ s * y ^ β) (Set.Ioo 0 t) ∧
      c₁ * ((weightOmega Φ ε t) ^ s * t ^ (1 + β)) ≤
        ∫ y in Set.Ioo 0 t, (weightOmega Φ ε y) ^ s * y ^ β ∧
      ∫ y in Set.Ioo 0 t, (weightOmega Φ ε y) ^ s * y ^ β ≤
        c₂ * ((weightOmega Φ ε t) ^ s * t ^ (1 + β)) := by
  obtain ⟨C₁, hC₁, hdyad⟩ := weightOmega_dyadicDown_bounds hΦ
  let r : ℝ := (2 : ℝ) ^ (-(1 + β))
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos zero_lt_two _).le
  have hr1 : r < 1 := by
    rw [← Real.rpow_zero 2]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  let c₀ : ℝ := (1 - r) / (1 + β)
  have hc₀ : 0 < c₀ := div_pos (sub_pos.mpr hr1) (by linarith)
  let S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ |s| * r ^ n
  have hsum := summable_add_const_rpow_mul_geom hr0 hr1 le_rfl |s|
  let c₁ : ℝ := C₁ ^ (-|s|) * c₀; let c₂ : ℝ := C₁ ^ |s| * c₀ * S
  have hc₁ : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hC₁) _) hc₀
  have hmain : ∀ (ε : Bool × Bool) (t : ℝ), 0 < t →
      IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ s * y ^ β) (Set.Ioo 0 t) ∧
      c₁ * ((weightOmega Φ ε t) ^ s * t ^ (1 + β)) ≤
        ∫ y in Set.Ioo 0 t, (weightOmega Φ ε y) ^ s * y ^ β ∧
      ∫ y in Set.Ioo 0 t, (weightOmega Φ ε y) ^ s * y ^ β ≤
        c₂ * ((weightOmega Φ ε t) ^ s * t ^ (1 + β)) := by
    intro ε t ht; let f : ℝ → ℝ := fun y ↦ (weightOmega Φ ε y) ^ s * y ^ β
    have hf_nn : ∀ y ∈ Set.Ioc 0 t, 0 ≤ f y := fun y hy ↦
      mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le s) (Real.rpow_nonneg hy.1.le β)
    have hf_piece : ∀ n : ℕ, IntegrableOn f (dyadicDown t n) := fun n ↦ by
      have ha : 0 < (2 : ℝ) ^ (-(n + 1 : ℤ)) * t := mul_pos (zpow_pos zero_lt_two _) ht
      exact ((continuousOn_weightOmega_rpow_mul_rpow hΦ.isGrowthFunction ε s β).mono
        fun _ (hx : _ ∈ Set.Icc _ _) ↦ ha.trans_le hx.1).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
    have hpiece_up : ∀ n : ℕ, ∫ y in dyadicDown t n, f y ≤ C₁ ^ |s| * c₀ *
        ((weightOmega Φ ε t) ^ s * t ^ (1 + β)) * (((n : ℝ) + 1) ^ |s| * r ^ n) := fun n ↦ by
      have hrpow := ((integrableOn_rpow_Ioo hβ ht).congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set
        (dyadicDown_subset_Ioc ht n)
      have hK : 1 ≤ C₁ * ((n : ℝ) + 1) := by
        have : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      have hup_pt : ∀ y ∈ dyadicDown t n, f y ≤
          (C₁ ^ |s| * ((n : ℝ) + 1) ^ |s| * (weightOmega Φ ε t) ^ s) * y ^ β := fun y hy ↦ by
        obtain ⟨h1, h2⟩ := hdyad ε ht n hy
        have hpow := (rpow_le_mul_rpow_abs (weightOmega_pos Φ ε y) (weightOmega_pos Φ ε t)
          hK h1 h2 s).2
        rw [Real.mul_rpow (by linarith) (by positivity)] at hpow
        exact mul_le_mul_of_nonneg_right hpow
          (Real.rpow_nonneg (dyadicDown_subset_Ioi ht n hy).le β)
      have hint := setIntegral_mono_on (hf_piece n) (hrpow.const_mul _) measurableSet_Ioc hup_pt
      rw [integral_const_mul, integral_rpow_dyadicDown hβ ht n] at hint
      exact hint.trans_eq (by ring)
    let M : ℝ := C₁ ^ |s| * c₀ * ((weightOmega Φ ε t) ^ s * t ^ (1 + β))
    have hM0 : 0 ≤ M := by
      have := Real.rpow_nonneg (weightOmega_pos Φ ε t).le s
      have := Real.rpow_nonneg ht.le (1 + β); positivity
    have hnorm_sum : Summable (fun n : ℕ ↦ ∫ y in dyadicDown t n, ‖f y‖) :=
      (hsum.mul_left M).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ by
        have hc : ∫ y in dyadicDown t n, ‖f y‖ = ∫ y in dyadicDown t n, f y :=
          setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
            Real.norm_of_nonneg (hf_nn y (dyadicDown_subset_Ioc ht n hy))
        exact hc ▸ (hpiece_up n).trans_eq (by ring)
    have hf_ioc : IntegrableOn f (Set.Ioc 0 t) := by
      rw [← iUnion_dyadicDown ht]
      exact integrableOn_iUnion_of_summable_integral_norm hf_piece hnorm_sum
    refine ⟨hf_ioc.congr_set_ae Ioo_ae_eq_Ioc, ?_, ?_⟩
    · have hrpow0 := ((integrableOn_rpow_Ioo hβ ht).congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set
        (dyadicDown_subset_Ioc ht 0)
      have hlo_pt : ∀ y ∈ dyadicDown t 0,
          (C₁ ^ (-|s|) * (weightOmega Φ ε t) ^ s) * y ^ β ≤ f y := fun y hy ↦ by
        obtain ⟨h1, h2⟩ := hdyad ε ht 0 hy; simp only [Nat.cast_zero, zero_add, mul_one] at h1 h2
        exact mul_le_mul_of_nonneg_right ((rpow_le_mul_rpow_abs (weightOmega_pos Φ ε y)
          (weightOmega_pos Φ ε t) hC₁ h1 h2 s).1)
          (Real.rpow_nonneg (dyadicDown_subset_Ioi ht 0 hy).le β)
      have hint0 := setIntegral_mono_on (hrpow0.const_mul _) (hf_piece 0) measurableSet_Ioc hlo_pt
      rw [integral_const_mul, integral_rpow_dyadicDown hβ ht 0, pow_zero, mul_one] at hint0
      have hmono := setIntegral_mono_set hf_ioc
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hf_nn))
        (ae_of_all _ (dyadicDown_subset_Ioc ht 0))
      rw [← integral_Ioc_eq_integral_Ioo]
      exact (hint0.trans hmono).trans_eq' (by dsimp [c₁, c₀]; ring)
    · have hf_iUnion : IntegrableOn f (⋃ n : ℕ, dyadicDown t n) := by rwa [iUnion_dyadicDown ht]
      have hf_sum : Summable (fun n : ℕ ↦ ∫ y in dyadicDown t n, f y) :=
        hnorm_sum.congr fun n ↦ setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
          Real.norm_of_nonneg (hf_nn y (dyadicDown_subset_Ioc ht n hy))
      have htsum_eq : ∫ y in Set.Ioo 0 t, f y = ∑' n : ℕ, ∫ y in dyadicDown t n, f y := by
        rw [← integral_Ioc_eq_integral_Ioo, ← iUnion_dyadicDown ht]
        exact integral_iUnion (fun _ ↦ measurableSet_Ioc)
          (pairwise_disjoint_dyadicDown ht) hf_iUnion
      have htsum_le := hf_sum.tsum_le_tsum hpiece_up (hsum.mul_left M)
      rw [tsum_mul_left] at htsum_le; exact htsum_eq ▸ htsum_le.trans_eq (by dsimp [M, c₂]; ring)
  have hM1 : 0 < (weightOmega Φ (true, true) 1) ^ s * (1 : ℝ) ^ (1 + β) :=
    mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ _ _) s) (Real.rpow_pos_of_pos zero_lt_one _)
  exact ⟨c₁, c₂, hc₁, le_of_mul_le_mul_right ((hmain (true, true) 1 zero_lt_one).2.1.trans
    (hmain (true, true) 1 zero_lt_one).2.2) hM1, hmain⟩

/-- Integrability of `(weightOmega Φ ε y) ^ s * y ^ β` on `(0, t)` for any `s : ℝ` and
`β > -1`. -/
theorem integrableOn_weightOmega_rpow_mul_rpow_Ioo {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {β : ℝ} (hβ : -1 < β) (ε : Bool × Bool) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ s * y ^ β) (Set.Ioo 0 t) :=
  let ⟨_, _, _, _, h⟩ := integral_weightOmega_rpow_mul_rpow_Ioo_data hΦ hβ s; (h ε t ht).1

/-- Weighted interval measure estimate for arbitrary `s : ℝ`:
`∫ y in (0, t), ω(y) ^ s * y ^ β ≃ ω(t) ^ s * t ^ (1 + β)` uniformly in `t > 0`. -/
theorem integral_weightOmega_rpow_mul_rpow_Ioo_equiv {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {β : ℝ} (hβ : -1 < β) (ε : Bool × Bool) (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ t : ℝ, 0 < t →
      c₁ * ((weightOmega Φ ε t) ^ s * t ^ (1 + β)) ≤
        ∫ y in Set.Ioo 0 t, (weightOmega Φ ε y) ^ s * y ^ β ∧
      ∫ y in Set.Ioo 0 t, (weightOmega Φ ε y) ^ s * y ^ β ≤
        c₂ * ((weightOmega Φ ε t) ^ s * t ^ (1 + β)) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, h⟩ := integral_weightOmega_rpow_mul_rpow_Ioo_data hΦ hβ s
  exact ⟨c₁, c₂, hc₁, hc₁₂, fun t ht ↦ (h ε t ht).2⟩

/-- Integrability of `(weightOmega Φ ε y) ^ (-k) * y ^ β` on `(0, t)` for any `k : ℝ` and
`β > -1`. -/
theorem integrableOn_weightOmega_neg_rpow_mul_rpow_Ioo {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {β : ℝ} (hβ : -1 < β) (ε : Bool × Bool) (k : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ (-k) * y ^ β) (Set.Ioo 0 t) :=
  integrableOn_weightOmega_rpow_mul_rpow_Ioo hΦ hβ ε (-k) ht

/-- Weighted interval measure estimate for negative exponents `k : ℝ`:
`∫ y in (0, t), ω(y) ^ (-k) * y ^ β ≃ ω(t) ^ (-k) * t ^ (1 + β)` uniformly in `t > 0`. -/
theorem integral_weightOmega_neg_rpow_mul_rpow_Ioo_equiv {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {β : ℝ} (hβ : -1 < β) (ε : Bool × Bool) (k : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ t : ℝ, 0 < t →
      c₁ * ((weightOmega Φ ε t) ^ (-k) * t ^ (1 + β)) ≤
        ∫ y in Set.Ioo 0 t, (weightOmega Φ ε y) ^ (-k) * y ^ β ∧
      ∫ y in Set.Ioo 0 t, (weightOmega Φ ε y) ^ (-k) * y ^ β ≤
        c₂ * ((weightOmega Φ ε t) ^ (-k) * t ^ (1 + β)) :=
  integral_weightOmega_rpow_mul_rpow_Ioo_equiv hΦ hβ ε (-k)

private lemma forelliRudin_mul_left_eq {α β x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    (x * u) ^ β / (x + x * u) ^ (1 + α + β) =
      x ^ (-1 - α) * (u ^ β / (1 + u) ^ (1 + α + β)) := by
  have h1u : 0 < 1 + u := by linarith
  rw [show x + x * u = x * (1 + u) by ring, Real.mul_rpow hx.le hu.le,
    Real.mul_rpow hx.le h1u.le, mul_div_mul_comm, ← Real.rpow_sub hx]; ring_nf

private lemma integrableOn_rpow_div_add_rpow_Ioi_one {α β : ℝ} (hα : 0 < α) (hβ : -1 < β) :
    IntegrableOn (fun u : ℝ ↦ u ^ β / (1 + u) ^ (1 + α + β)) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun u ↦ u ^ β / (1 + u) ^ (1 + α + β)
  have hcont : ContinuousOn f (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun u hu ↦ Or.inl (Set.mem_Ioi.mp hu).ne').div
      ((continuousOn_const.add continuousOn_id).rpow_const
        fun u hu ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ioi.mp hu]))
      fun u hu ↦ (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp hu]) _).ne'
  have h_left : IntegrableOn f (Set.Ioc 0 1) :=
    ((integrableOn_rpow_Ioo hβ zero_lt_one).congr_set_ae Ioo_ae_eq_Ioc.symm).mono'
      (hcont.mono Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu.1.le β)
          (Real.rpow_nonneg (by linarith [hu.1]) _))]
        exact div_le_self (Real.rpow_nonneg hu.1.le β)
          (Real.one_le_rpow (by linarith [hu.1]) (by linarith))))
  have h_right : IntegrableOn f (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α < -1) zero_lt_one).mono'
      (hcont.mono (Set.Ioi_subset_Ioi zero_le_one) |>.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u (hu : 1 < u) ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) β)
          (Real.rpow_nonneg (by linarith) _))]
        have hden : u ^ (1 + α + β) ≤ (1 + u) ^ (1 + α + β) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        calc u ^ β / (1 + u) ^ (1 + α + β) ≤ u ^ β / u ^ (1 + α + β) := by gcongr
          _ = u ^ (-1 - α) := by rw [← Real.rpow_sub (by linarith)]; ring_nf))
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h_left.union h_right

/-- Integrability of `y ↦ y ^ β / (x + y) ^ (1 + α + β)` on `(0, ∞)` (`k = 0` case). -/
theorem integrableOn_rpow_div_add_rpow_Ioi {α β : ℝ} (hα : 0 < α) (hβ : -1 < β)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ y ^ β / (x + y) ^ (1 + α + β)) (Set.Ioi 0) := by
  have h1 := (integrableOn_rpow_div_add_rpow_Ioi_one hα hβ).const_mul (x ^ (-1 - α))
  nth_rw 1 [← mul_zero x]
  rw [← integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ ↦ y ^ β / (x + y) ^ (1 + α + β)) 0 hx]
  exact IntegrableOn.congr_fun h1 (fun _ hu ↦ (forelliRudin_mul_left_eq hx hu).symm)
    measurableSet_Ioi

/-- Positivity of the normalized `k = 0` Forelli–Rudin constant on `(0, ∞)`. -/
theorem integral_rpow_div_add_rpow_Ioi_pos {α β : ℝ} (hα : 0 < α) (hβ : -1 < β) :
    0 < ∫ u : ℝ in Set.Ioi 0, u ^ β / (1 + u) ^ (1 + α + β) := by
  have hint := integrableOn_rpow_div_add_rpow_Ioi_one hα hβ
  let c : ℝ := min ((1 / 2 : ℝ) ^ β) 1 / (2 : ℝ) ^ (1 + α + β)
  have hc : 0 < c := div_pos (lt_min (Real.rpow_pos_of_pos (by norm_num) β) zero_lt_one)
    (Real.rpow_pos_of_pos zero_lt_two _)
  have hsub : Set.Ioc (1 / 2 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ hu ↦ lt_trans (by norm_num) hu.1
  have hge : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) 1, c ≤ u ^ β / (1 + u) ^ (1 + α + β) := fun u hu ↦ by
    have hu0 : 0 < u := lt_trans (by norm_num) hu.1
    have hnum : min ((1 / 2 : ℝ) ^ β) 1 ≤ u ^ β := by
      rcases le_or_gt 0 β with hβ0 | hβ0
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hu.1.le hβ0)
      · exact (min_le_right _ _).trans
          ((Real.one_rpow β).symm.trans_le (Real.rpow_le_rpow_of_nonpos hu0 hu.2 hβ0.le))
    have hden : (1 + u) ^ (1 + α + β) ≤ (2 : ℝ) ^ (1 + α + β) :=
      Real.rpow_le_rpow (by linarith) (by linarith [hu.2]) (by linarith)
    calc c = min ((1 / 2 : ℝ) ^ β) 1 / (2 : ℝ) ^ (1 + α + β) := rfl
      _ ≤ u ^ β / (2 : ℝ) ^ (1 + α + β) := by gcongr
      _ ≤ u ^ β / (1 + u) ^ (1 + α + β) := by gcongr
  have hconst := setIntegral_ge_of_const_le_real measurableSet_Ioc
    (by simp [Real.volume_Ioc]) hge (hint.mono_set hsub)
  rw [show volume.real (Set.Ioc (1 / 2 : ℝ) 1) = 1 / 2 by
    rw [Real.volume_real_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]; norm_num] at hconst
  have hnonneg : ∀ᵐ (u : ℝ) ∂volume.restrict (Set.Ioi 0), 0 ≤ u ^ β / (1 + u) ^ (1 + α + β) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu ↦
      div_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le β)
        (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _))
  exact lt_of_lt_of_le (by positivity)
    (hconst.trans (setIntegral_mono_set hint hnonneg (ae_of_all _ hsub)))

/-- Scaling identity for the `k = 0` Forelli–Rudin kernel integral for any `x > 0`. -/
theorem integral_rpow_div_add_rpow_Ioi (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ y : ℝ in Set.Ioi 0, y ^ β / (x + y) ^ (1 + α + β) =
      (∫ u : ℝ in Set.Ioi 0, u ^ β / (1 + u) ^ (1 + α + β)) * x ^ (-α) := by
  have hsub := integral_comp_mul_left_Ioi (fun y : ℝ ↦ y ^ β / (x + y) ^ (1 + α + β)) 0 hx
  rw [mul_zero, smul_eq_mul] at hsub
  have heq : (∫ u : ℝ in Set.Ioi 0, (x * u) ^ β / (x + x * u) ^ (1 + α + β)) =
      x ^ (-1 - α) * ∫ u : ℝ in Set.Ioi 0, u ^ β / (1 + u) ^ (1 + α + β) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦ forelliRudin_mul_left_eq hx hu
  have hscale : ∫ y : ℝ in Set.Ioi 0, y ^ β / (x + y) ^ (1 + α + β) =
      x * ∫ u : ℝ in Set.Ioi 0, (x * u) ^ β / (x + x * u) ^ (1 + α + β) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  have hx1 : x * x ^ (-1 - α) = x ^ (-α) := by
    nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; ring_nf
  rw [hscale, heq, ← mul_assoc, hx1, mul_comm]

/-- Uniform constant form of the `k = 0` Forelli–Rudin integral identity (`α > 0`, `β > -1`). -/
theorem exists_pos_integral_rpow_div_add_rpow_Ioi {α β : ℝ} (hα : 0 < α) (hβ : -1 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ∫ y : ℝ in Set.Ioi 0, y ^ β / (x + y) ^ (1 + α + β) = C * x ^ (-α) :=
  ⟨∫ u : ℝ in Set.Ioi 0, u ^ β / (1 + u) ^ (1 + α + β),
    integral_rpow_div_add_rpow_Ioi_pos hα hβ, fun _ hx ↦ integral_rpow_div_add_rpow_Ioi α β hx⟩

private def dyadicUp (x : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ioc ((2 : ℝ) ^ j * x) ((2 : ℝ) ^ (j + 1) * x)

private lemma dyadicUp_subset_Ioc {x : ℝ} (hx : 0 < x) (j : ℕ) :
    dyadicUp x j ⊆ Set.Ioc 0 ((2 : ℝ) ^ (j + 1) * x) := fun _ hy ↦
  ⟨(mul_pos (pow_pos zero_lt_two j) hx).trans hy.1, hy.2⟩

private lemma dyadicUp_subset_Ioi {x : ℝ} (hx : 0 < x) (j : ℕ) :
    dyadicUp x j ⊆ Set.Ioi 0 := (dyadicUp_subset_Ioc hx j).trans Set.Ioc_subset_Ioi_self

private lemma disjoint_Ioc_iUnion_dyadicUp {x : ℝ} (hx : 0 < x) :
    Disjoint (Set.Ioc 0 x) (⋃ j : ℕ, dyadicUp x j) := by
  rw [Set.disjoint_left]; intro y hy1 hy2; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy2
  linarith [hy1.2, hj.1,
    le_mul_of_one_le_left hx.le (one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := j))]

private lemma pairwise_disjoint_dyadicUp {x : ℝ} (hx : 0 < x) :
    Pairwise (fun i j ↦ Disjoint (dyadicUp x i) (dyadicUp x j)) := by
  intro i j hij; rw [Set.disjoint_left]; intro y hyi hyj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (Nat.succ_le_of_lt hlt)) hx.le
    rw [Nat.succ_eq_add_one] at this; linarith [hyi.2, hyj.1]
  · have := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (Nat.succ_le_of_lt hlt)) hx.le
    rw [Nat.succ_eq_add_one] at this; linarith [hyi.1, hyj.2]

private lemma iUnion_dyadicUp_union_Ioc {x : ℝ} (hx : 0 < x) :
    Set.Ioc 0 x ∪ (⋃ j : ℕ, dyadicUp x j) = Set.Ioi 0 := by
  ext y; refine ⟨fun hy ↦ hy.elim (fun h ↦ h.1) fun h ↦
      let ⟨j, hj⟩ := Set.mem_iUnion.mp h; dyadicUp_subset_Ioi hx j hj, fun hy ↦ ?_⟩
  rcases le_or_gt y x with hyx | hxy
  · exact Or.inl ⟨hy, hyx⟩
  · refine Or.inr ?_
    have hex : ∃ m : ℕ, y ≤ (2 : ℝ) ^ m * x := ((tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hx)) y).exists
    classical
    have hm_spec := Nat.find_spec hex
    have hm_pos : Nat.find hex ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero, one_mul] at hm_spec; exact hxy.not_ge hm_spec
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos; rw [Nat.succ_eq_add_one] at hj
    exact Set.mem_iUnion.mpr ⟨j, lt_of_not_ge (Nat.find_min hex (by omega)), hj ▸ hm_spec⟩

private lemma fr_piece_bound {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    {α β x a b c₂ : ℝ} (hα : 0 < α) (hβ : -1 < β) (hx : 0 < x) (ha : 0 < a)
    (ε : Bool × Bool) (s : ℝ) {S : Set ℝ} (hmS : MeasurableSet S)
    (hS_ioc : S ⊆ Set.Ioc 0 b) (hS_den : ∀ y ∈ S, a ≤ x + y)
    (hbase_int : IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ s * y ^ β) (Set.Ioc 0 b))
    (hbase_bd : ∫ y in Set.Ioc 0 b, (weightOmega Φ ε y) ^ s * y ^ β ≤
      c₂ * ((weightOmega Φ ε b) ^ s * b ^ (1 + β))) :
    IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β)) S ∧
      ∫ y in S, (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β) ≤
        a ^ (-(1 + α + β)) * (c₂ * ((weightOmega Φ ε b) ^ s * b ^ (1 + β))) := by
  let g : ℝ → ℝ := fun y ↦ (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β)
  have hS_ioi : S ⊆ Set.Ioi 0 := fun y hy ↦ (hS_ioc hy).1
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (continuousOn_weightOmega_rpow_mul_rpow hΦ ε s β).div
      ((continuousOn_const.add continuousOn_id).rpow_const
        fun y hy ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ioi.mp hy]))
      fun y hy ↦ (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp hy]) _).ne'
  have hg_pt : ∀ y ∈ S, g y ≤ a ^ (-(1 + α + β)) * ((weightOmega Φ ε y) ^ s * y ^ β) :=
    fun y hy ↦ by
    have hden : a ^ (1 + α + β) ≤ (x + y) ^ (1 + α + β) :=
      Real.rpow_le_rpow ha.le (hS_den y hy) (by linarith)
    dsimp only [g]
    calc (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β) ≤
          (weightOmega Φ ε y) ^ s * y ^ β / a ^ (1 + α + β) := by
          gcongr
          exact mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le s)
            (Real.rpow_nonneg (Set.mem_Ioi.mp (hS_ioi hy)).le β)
      _ = a ^ (-(1 + α + β)) * ((weightOmega Φ ε y) ^ s * y ^ β) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg ha.le, mul_comm]
  have hg_int : IntegrableOn g S :=
    ((hbase_int.mono_set hS_ioc).const_mul (a ^ (-(1 + α + β)))).mono'
      ((hg_cont.mono hS_ioi).aestronglyMeasurable hmS) ((ae_restrict_iff' hmS).mpr
      (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg
          (weightOmega_pos Φ ε y).le s) (Real.rpow_nonneg (Set.mem_Ioi.mp (hS_ioi hy)).le β))
          (Real.rpow_nonneg (ha.le.trans (hS_den y hy)) _))]
        exact hg_pt y hy))
  have hmono := setIntegral_mono_on hg_int ((hbase_int.mono_set hS_ioc).const_mul _) hmS hg_pt
  rw [integral_const_mul] at hmono
  have hnn_int : ∀ᵐ y ∂volume.restrict (Set.Ioc 0 b), 0 ≤ (weightOmega Φ ε y) ^ s * y ^ β :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy ↦
      mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le s) (Real.rpow_nonneg hy.1.le β))
  exact ⟨hg_int, hmono.trans (mul_le_mul_of_nonneg_left
    ((setIntegral_mono_set hbase_int hnn_int (ae_of_all _ hS_ioc)).trans hbase_bd)
    (Real.rpow_nonneg ha.le _))⟩

private lemma weightOmega_rpow_two_pow_succ_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (ε : Bool × Bool) (j : ℕ) {x : ℝ}, 0 < x → ∀ s : ℝ,
      (weightOmega Φ ε ((2 : ℝ) ^ (j + 1) * x)) ^ s ≤
        K ^ |s| * ((j : ℝ) + 2) ^ |s| * (weightOmega Φ ε x) ^ s := by
  obtain ⟨C_sc, _, hfwd⟩ := weightOmega_two_zpow_mul_le hΦ
  refine ⟨max C_sc 1, le_max_right C_sc 1, fun ε j x hx s ↦ ?_⟩
  have h2j1 : (2 : ℝ) ^ (j + 1) * x = (2 : ℝ) ^ ((j + 1 : ℤ)) * x := by norm_cast
  have habs : |((j + 1 : ℤ) : ℝ)| + 1 = (j : ℝ) + 2 := by
    push_cast; rw [abs_of_nonneg (by positivity)]; ring
  have hf1 : weightOmega Φ ε ((2 : ℝ) ^ (j + 1) * x) ≤
      max C_sc 1 * ((j : ℝ) + 2) * weightOmega Φ ε x := by
    rw [h2j1]; have hsc := hfwd ε (j + 1 : ℤ) x hx; rw [habs] at hsc
    exact hsc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_sc 1) (by positivity)) (weightOmega_pos Φ ε x).le)
  have hf2 : weightOmega Φ ε x ≤
      max C_sc 1 * ((j : ℝ) + 2) * weightOmega Φ ε ((2 : ℝ) ^ (j + 1) * x) := by
    have hsc := hfwd ε (-(j + 1 : ℤ)) ((2 : ℝ) ^ (j + 1) * x)
      (mul_pos (pow_pos zero_lt_two (j + 1)) hx)
    rw [h2j1, ← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul,
      Int.cast_neg, abs_neg, habs] at hsc
    exact hsc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_sc 1) (by positivity)) (weightOmega_pos Φ ε _).le)
  have hKpos : 1 ≤ max C_sc 1 * ((j : ℝ) + 2) := by
    have : 2 ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [le_max_right C_sc 1]
  have hr := (rpow_le_mul_rpow_abs (weightOmega_pos Φ ε _) (weightOmega_pos Φ ε x)
    hKpos hf1 hf2 s).2
  rwa [Real.mul_rpow (by linarith [le_max_right C_sc 1]) (by positivity)] at hr

private lemma integral_weightOmega_rpow_forelliRudin_Ioi_data {Φ : ℝ → ℝ}
    (hΦ : IsAdmissibleGrowth Φ) {α β : ℝ} (hα : 0 < α) (hβ : -1 < β) (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ (ε : Bool × Bool) (x : ℝ), 0 < x →
      IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β))
        (Set.Ioi 0) ∧
      c₁ * ((weightOmega Φ ε x) ^ s * x ^ (-α)) ≤
        ∫ y in Set.Ioi 0, (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β) ∧
      ∫ y in Set.Ioi 0, (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β) ≤
        c₂ * ((weightOmega Φ ε x) ^ s * x ^ (-α)) := by
  obtain ⟨c₁_int, c₂_int, hc₁_int, hc₁₂_int, h_int⟩ :=
    integral_weightOmega_rpow_mul_rpow_Ioo_data hΦ hβ s
  have hc₂0 : 0 ≤ c₂_int := hc₁_int.le.trans hc₁₂_int
  obtain ⟨C₁, hC₁, hdyad⟩ := weightOmega_dyadicDown_bounds hΦ
  obtain ⟨K, _, h2pow⟩ := weightOmega_rpow_two_pow_succ_le hΦ
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hr1 : r < 1 := by
    rw [← Real.rpow_zero 2]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  let S : ℝ := ∑' j : ℕ, ((j : ℝ) + 2) ^ |s| * r ^ j
  have hsum := summable_add_const_rpow_mul_geom (Real.rpow_pos_of_pos zero_lt_two (-α)).le
    hr1 (by norm_num : (1 : ℝ) ≤ 2) |s|
  let c₀ : ℝ := (1 - (2 : ℝ) ^ (-(1 + β))) / (1 + β)
  have hc₀ : 0 < c₀ := div_pos (sub_pos.mpr (by
    rw [← Real.rpow_zero 2]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)))
    (by linarith)
  let c₁_raw : ℝ := (2 : ℝ) ^ (-(1 + α + β)) * C₁ ^ (-|s|) * c₀
  let c₂ : ℝ := c₂_int + c₂_int * (2 : ℝ) ^ (1 + β) * K ^ |s| * S
  have hc₁_raw : 0 < c₁_raw := by
    have := Real.rpow_pos_of_pos zero_lt_two (-(1 + α + β))
    have := Real.rpow_pos_of_pos (zero_lt_one.trans_le hC₁) (-|s|); positivity
  have hmain : ∀ (ε : Bool × Bool) (x : ℝ), 0 < x →
      IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β))
        (Set.Ioi 0) ∧
      c₁_raw * ((weightOmega Φ ε x) ^ s * x ^ (-α)) ≤
        ∫ y in Set.Ioi 0, (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β) ∧
      ∫ y in Set.Ioi 0, (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β) ≤
        c₂ * ((weightOmega Φ ε x) ^ s * x ^ (-α)) := by
    intro ε x hx
    let g : ℝ → ℝ := fun y ↦ (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β)
    have hg_nn : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ g y := fun y hy ↦
      div_nonneg (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le s)
        (Real.rpow_nonneg (Set.mem_Ioi.mp hy).le β))
        (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hy]) _)
    have hbase_ioc : ∀ {t : ℝ}, 0 < t →
        IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ s * y ^ β) (Set.Ioc 0 t) ∧
        ∫ y in Set.Ioc 0 t, (weightOmega Φ ε y) ^ s * y ^ β ≤
          c₂_int * ((weightOmega Φ ε t) ^ s * t ^ (1 + β)) := fun {t} ht ↦
      ⟨(h_int ε t ht).1.congr_set_ae Ioo_ae_eq_Ioc.symm,
        by rw [integral_Ioc_eq_integral_Ioo]; exact (h_int ε t ht).2.2⟩
    have hpowx : x ^ (-(1 + α + β)) * x ^ (1 + β) = x ^ (-α) := by
      rw [← Real.rpow_add hx]; ring_nf
    have hleft := fr_piece_bound hΦ.isGrowthFunction hα hβ hx hx ε s measurableSet_Ioc
      (Set.Subset.refl _) (fun y hy ↦ by linarith [hy.1]) (hbase_ioc hx).1 (hbase_ioc hx).2
    have h_left_bd : ∫ y in Set.Ioc 0 x, g y ≤ c₂_int * ((weightOmega Φ ε x) ^ s * x ^ (-α)) :=
      hleft.2.trans_eq (by
        rw [show x ^ (-(1 + α + β)) * (c₂_int * ((weightOmega Φ ε x) ^ s * x ^ (1 + β))) =
          c₂_int * ((weightOmega Φ ε x) ^ s * (x ^ (-(1 + α + β)) * x ^ (1 + β))) by ring,
          hpowx])
    have hup : ∀ j : ℕ, IntegrableOn g (dyadicUp x j) ∧
        ∫ y in dyadicUp x j, g y ≤ c₂_int * (2 : ℝ) ^ (1 + β) * K ^ |s| *
          ((weightOmega Φ ε x) ^ s * x ^ (-α)) * (((j : ℝ) + 2) ^ |s| * r ^ j) := fun j ↦ by
      have hjx : 0 < (2 : ℝ) ^ j * x := mul_pos (pow_pos zero_lt_two j) hx
      have hpc := fr_piece_bound hΦ.isGrowthFunction hα hβ hx hjx ε s measurableSet_Ioc
        (dyadicUp_subset_Ioc hx j) (fun y hy ↦ by linarith [hy.1])
        (hbase_ioc (mul_pos (pow_pos zero_lt_two (j + 1)) hx)).1
        (hbase_ioc (mul_pos (pow_pos zero_lt_two (j + 1)) hx)).2
      have hrpow_w := h2pow ε j hx s
      have h2j : ((2 : ℝ) ^ j) ^ (-(1 + α + β)) * ((2 : ℝ) ^ j) ^ (1 + β) = r ^ j := by
        rw [← Real.rpow_add (pow_pos zero_lt_two j), show -(1 + α + β) + (1 + β) = -α by ring,
          ← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two, mul_comm,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hpow_alg : ((2 : ℝ) ^ j * x) ^ (-(1 + α + β)) * ((2 : ℝ) ^ (j + 1) * x) ^ (1 + β) =
          (2 : ℝ) ^ (1 + β) * r ^ j * x ^ (-α) := by
        rw [Real.mul_rpow (pow_pos zero_lt_two j).le hx.le,
          Real.mul_rpow (pow_pos zero_lt_two (j + 1)).le hx.le, pow_succ',
          Real.mul_rpow zero_le_two (pow_pos zero_lt_two j).le]
        rw [show ((2 : ℝ) ^ j) ^ (-(1 + α + β)) * x ^ (-(1 + α + β)) *
          ((2 : ℝ) ^ (1 + β) * ((2 : ℝ) ^ j) ^ (1 + β) * x ^ (1 + β)) =
          (2 : ℝ) ^ (1 + β) * (((2 : ℝ) ^ j) ^ (-(1 + α + β)) * ((2 : ℝ) ^ j) ^ (1 + β)) *
          (x ^ (-(1 + α + β)) * x ^ (1 + β)) by ring, h2j, hpowx]
      refine ⟨hpc.1, ?_⟩
      calc ∫ y in dyadicUp x j, g y ≤ c₂_int * (weightOmega Φ ε ((2 : ℝ) ^ (j + 1) * x)) ^ s *
            (((2 : ℝ) ^ j * x) ^ (-(1 + α + β)) * ((2 : ℝ) ^ (j + 1) * x) ^ (1 + β)) :=
          hpc.2.trans_eq (by ring)
        _ ≤ c₂_int * (K ^ |s| * ((j : ℝ) + 2) ^ |s| * (weightOmega Φ ε x) ^ s) *
              ((2 : ℝ) ^ (1 + β) * r ^ j * x ^ (-α)) := by
          rw [hpow_alg]; have hp1 : 0 ≤ (2 : ℝ) ^ (1 + β) * r ^ j * x ^ (-α) := by positivity
          gcongr
        _ = _ := by ring
    let M_up : ℝ := c₂_int * (2 : ℝ) ^ (1 + β) * K ^ |s| * ((weightOmega Φ ε x) ^ s * x ^ (-α))
    have hM0 : 0 ≤ M_up := by
      have := Real.rpow_nonneg (weightOmega_pos Φ ε x).le s
      have := Real.rpow_nonneg hx.le (-α); positivity
    have h_up_norm : Summable (fun j : ℕ ↦ ∫ y in dyadicUp x j, ‖g y‖) :=
      (hsum.mul_left M_up).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        fun j ↦ by
          have hc : ∫ y in dyadicUp x j, ‖g y‖ = ∫ y in dyadicUp x j, g y :=
            setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
              Real.norm_of_nonneg (hg_nn y (dyadicUp_subset_Ioi hx j hy))
          exact hc ▸ (hup j).2.trans_eq (by ring)
    have h_up_int := integrableOn_iUnion_of_summable_integral_norm (fun j ↦ (hup j).1) h_up_norm
    have hg_int : IntegrableOn g (Set.Ioi 0) := by
      rw [← iUnion_dyadicUp_union_Ioc hx]; exact hleft.1.union h_up_int
    refine ⟨hg_int, ?_, ?_⟩
    · have hsub0 := dyadicDown_subset_Ioi hx 0
      have hlo_pt : ∀ y ∈ dyadicDown x 0,
          ((2 * x) ^ (-(1 + α + β)) * C₁ ^ (-|s|) * (weightOmega Φ ε x) ^ s) * y ^ β ≤ g y := by
        intro y hy; have hy0 : 0 < y := hsub0 hy
        have hden : (x + y) ^ (1 + α + β) ≤ (2 * x) ^ (1 + α + β) :=
          Real.rpow_le_rpow (by linarith) (by linarith [(dyadicDown_subset_Ioc hx 0 hy).2])
            (by linarith)
        obtain ⟨h1, h2⟩ := hdyad ε hx 0 hy; simp only [Nat.cast_zero, zero_add, mul_one] at h1 h2
        have hpow := (rpow_le_mul_rpow_abs (weightOmega_pos Φ ε y) (weightOmega_pos Φ ε x)
          hC₁ h1 h2 s).1
        calc ((2 * x) ^ (-(1 + α + β)) * C₁ ^ (-|s|) * (weightOmega Φ ε x) ^ s) * y ^ β =
              (2 * x) ^ (-(1 + α + β)) * (C₁ ^ (-|s|) * (weightOmega Φ ε x) ^ s * y ^ β) := by ring
          _ ≤ (weightOmega Φ ε y) ^ s * y ^ β / (2 * x) ^ (1 + α + β) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith),
              mul_comm ((weightOmega Φ ε y) ^ s * _)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow
              (Real.rpow_nonneg hy0.le β)) (Real.rpow_nonneg (by linarith) _)
          _ ≤ g y := by
            dsimp only [g]; gcongr
            exact mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le s)
              (Real.rpow_nonneg hy0.le β)
      have hrpow_d0 := ((integrableOn_rpow_Ioo hβ hx).congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set
        (dyadicDown_subset_Ioc hx 0)
      have hint_d0 := setIntegral_mono_on (hrpow_d0.const_mul _) (hg_int.mono_set hsub0)
        measurableSet_Ioc hlo_pt
      have hd0_int : ∫ y in dyadicDown x 0, y ^ β = c₀ * x ^ (1 + β) := by
        simpa [c₀] using integral_rpow_dyadicDown hβ hx 0
      rw [integral_const_mul, hd0_int, Real.mul_rpow zero_le_two hx.le] at hint_d0
      calc c₁_raw * ((weightOmega Φ ε x) ^ s * x ^ (-α)) =
            ((2 : ℝ) ^ (-(1 + α + β)) * x ^ (-(1 + α + β)) * C₁ ^ (-|s|) *
              (weightOmega Φ ε x) ^ s) * (c₀ * x ^ (1 + β)) := by
              rw [← hpowx]; dsimp [c₁_raw]; ring
        _ ≤ ∫ y in dyadicDown x 0, g y := hint_d0
        _ ≤ ∫ y in Set.Ioi 0, g y := setIntegral_mono_set hg_int
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hg_nn))
          (ae_of_all _ hsub0)
    · have h_up_sum : Summable (fun j : ℕ ↦ ∫ y in dyadicUp x j, g y) :=
        h_up_norm.congr fun j ↦ setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
          Real.norm_of_nonneg (hg_nn y (dyadicUp_subset_Ioi hx j hy))
      have h_up_le := h_up_sum.tsum_le_tsum (fun j ↦ (hup j).2) (hsum.mul_left M_up)
      rw [tsum_mul_left] at h_up_le
      have htsum : ∫ y in ⋃ j : ℕ, dyadicUp x j, g y = ∑' j : ℕ, ∫ y in dyadicUp x j, g y :=
        integral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_dyadicUp hx) h_up_int
      rw [← iUnion_dyadicUp_union_Ioc hx, setIntegral_union (disjoint_Ioc_iUnion_dyadicUp hx)
        (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc) hleft.1 h_up_int, htsum]
      exact (add_le_add h_left_bd h_up_le).trans_eq (by dsimp [M_up, c₂]; ring)
  exact ⟨c₁_raw, c₂, hc₁_raw, le_of_mul_le_mul_right ((hmain (true, true) 1 zero_lt_one).2.1.trans
    (hmain (true, true) 1 zero_lt_one).2.2) (mul_pos (Real.rpow_pos_of_pos
      (weightOmega_pos Φ _ _) s) (Real.rpow_pos_of_pos zero_lt_one _)), hmain⟩

/-- Integrability of `(weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β)` on `(0, ∞)` for
any `s : ℝ`, `α > 0`, `β > -1`, and `x > 0`. -/
theorem integrableOn_weightOmega_rpow_forelliRudin_Ioi {Φ : ℝ → ℝ}
    (hΦ : IsAdmissibleGrowth Φ) {α β : ℝ} (hα : 0 < α) (hβ : -1 < β)
    (ε : Bool × Bool) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β))
      (Set.Ioi 0) :=
  let ⟨_, _, _, _, h⟩ := integral_weightOmega_rpow_forelliRudin_Ioi_data hΦ hα hβ s; (h ε x hx).1

/-- Weighted Forelli–Rudin estimate for arbitrary `s : ℝ`, `α > 0`, `β > -1`:
`∫ y in (0, ∞), ω(y) ^ s * y ^ β / (x + y) ^ (1 + α + β) ≃ ω(x) ^ s * x ^ (-α)`. -/
theorem integral_weightOmega_rpow_forelliRudin_Ioi_equiv {Φ : ℝ → ℝ}
    (hΦ : IsAdmissibleGrowth Φ) {α β : ℝ} (hα : 0 < α) (hβ : -1 < β)
    (ε : Bool × Bool) (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : ℝ, 0 < x →
      c₁ * ((weightOmega Φ ε x) ^ s * x ^ (-α)) ≤
        ∫ y in Set.Ioi 0, (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β) ∧
      ∫ y in Set.Ioi 0, (weightOmega Φ ε y) ^ s * y ^ β / (x + y) ^ (1 + α + β) ≤
        c₂ * ((weightOmega Φ ε x) ^ s * x ^ (-α)) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, h⟩ := integral_weightOmega_rpow_forelliRudin_Ioi_data hΦ hα hβ s
  exact ⟨c₁, c₂, hc₁, hc₁₂, fun x hx ↦ (h ε x hx).2⟩

/-- Integrability of `(weightOmega Φ ε y) ^ (-k) * y ^ β / (x + y) ^ (1 + α + β)` on `(0, ∞)`
for any `k : ℝ`, `α > 0`, `β > -1`, and `x > 0`. -/
theorem integrableOn_weightOmega_neg_rpow_forelliRudin_Ioi {Φ : ℝ → ℝ}
    (hΦ : IsAdmissibleGrowth Φ) {α β : ℝ} (hα : 0 < α) (hβ : -1 < β)
    (ε : Bool × Bool) (k : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ (-k) * y ^ β / (x + y) ^ (1 + α + β))
      (Set.Ioi 0) := integrableOn_weightOmega_rpow_forelliRudin_Ioi hΦ hα hβ ε (-k) hx

/-- Weighted Forelli–Rudin estimate for negative exponents `k : ℝ`, `α > 0`, `β > -1`:
`∫ y in (0, ∞), ω(y) ^ (-k) * y ^ β / (x + y) ^ (1 + α + β) ≃ ω(x) ^ (-k) * x ^ (-α)`. -/
theorem integral_weightOmega_neg_rpow_forelliRudin_Ioi_equiv {Φ : ℝ → ℝ}
    (hΦ : IsAdmissibleGrowth Φ) {α β : ℝ} (hα : 0 < α) (hβ : -1 < β)
    (ε : Bool × Bool) (k : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : ℝ, 0 < x →
      c₁ * ((weightOmega Φ ε x) ^ (-k) * x ^ (-α)) ≤
        ∫ y in Set.Ioi 0, (weightOmega Φ ε y) ^ (-k) * y ^ β / (x + y) ^ (1 + α + β) ∧
      ∫ y in Set.Ioi 0, (weightOmega Φ ε y) ^ (-k) * y ^ β / (x + y) ^ (1 + α + β) ≤
        c₂ * ((weightOmega Φ ε x) ^ (-k) * x ^ (-α)) :=
  integral_weightOmega_rpow_forelliRudin_Ioi_equiv hΦ hα hβ ε (-k)

end WeightedIntegrals
end
end Papers.arxiv_2401_02507
