module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2410.00530/README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_00530.SeriesSolution
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.SetTheory.Cardinal.Aleph
import TauCeti.Topology.MetricSpace.Length.Lipschitz

/-!
# Local-Slope Eikonal Equation: Existence, Regularity, and Uniqueness

Formalizes the local-slope Eikonal equation in Section 6.1 of Lê and Tapia-García
(`arXiv:2410.00530v1`) under standard Lean axioms: existence and local-Lipschitz regularity of the
curve-integral value function on length spaces, a discontinuous lower semicontinuous counterexample
on `Set.Icc (0 : ℝ) 1`, and uniqueness of continuous nonnegative solutions (Theorem 6.1).

## Main declarations
- `IsLocalEikonalSolution`, `AdmissibleLipCurve`, `localEikonalValue`,
  `locallyLipschitz_localEikonalValue`, `isLocalEikonalSolution_localEikonalValue`.
- `exists_discontinuous_isLocalEikonalSolution_Icc`,
  `eq_localEikonalValue_of_continuous_isLocalEikonalSolution`,
  `existsUnique_continuous_isLocalEikonalSolution_compact`.

## Source correspondence
Formalizes `main.tex` (`arXiv:2410.00530v1`), Section 6.1
(`\label{subsec: local-global}`, lines 1557–1583): Equations `\label{eqn: Ls}` and
`\label{eq: solution local}`, and Theorem 6.1 (`\label{thm: solution eikonal}`). -/

public section
open Filter Set Topology intervalIntegral
open scoped ENNReal NNReal
namespace Papers.arxiv_2410_00530
section LocalEikonalDefs
variable {X : Type*} [MetricSpace X]
/-- Pointwise solution of `descendingSlope V x = ENNReal.ofReal (ℓ x)` vanishing on
`{x | ℓ x = 0}`. -/
def IsLocalEikonalSolution (ℓ V : X → ℝ) : Prop :=
  (∀ x, TauCeti.descendingSlope (fun y ↦ (V y : EReal)) x = ENNReal.ofReal (ℓ x)) ∧
    (∀ x, ℓ x = 0 → V x = 0)
theorem isLocalEikonalSolution_def (ℓ V : X → ℝ) : IsLocalEikonalSolution ℓ V =
    ((∀ x, TauCeti.descendingSlope (fun y ↦ (V y : EReal)) x = ENNReal.ofReal (ℓ x)) ∧
      (∀ x, ℓ x = 0 → V x = 0)) := by rfl
@[simp, grind =] theorem isLocalEikonalSolution_iff {ℓ V : X → ℝ} : IsLocalEikonalSolution ℓ V ↔
    (∀ x, TauCeti.descendingSlope (fun y ↦ (V y : EReal)) x = ENNReal.ofReal (ℓ x)) ∧
      (∀ x, ℓ x = 0 → V x = 0) := Iff.rfl
/-- An admissible `1`-Lipschitz curve starting at `x` and landing on `{y | ℓ y = 0}` at `p.1`. -/
def AdmissibleLipCurve (ℓ : X → ℝ) (x : X) (p : ℝ × (ℝ → X)) : Prop :=
  0 ≤ p.1 ∧ LipschitzOnWith 1 p.2 (Icc 0 p.1) ∧ p.2 0 = x ∧ ℓ (p.2 p.1) = 0
theorem admissibleLipCurve_def (ℓ : X → ℝ) (x : X) (p : ℝ × (ℝ → X)) : AdmissibleLipCurve ℓ x p =
    (0 ≤ p.1 ∧ LipschitzOnWith 1 p.2 (Icc 0 p.1) ∧ p.2 0 = x ∧ ℓ (p.2 p.1) = 0) := by rfl
@[simp, grind =] theorem admissibleLipCurve_iff {ℓ : X → ℝ} {x : X} {p : ℝ × (ℝ → X)} :
    AdmissibleLipCurve ℓ x p ↔
      0 ≤ p.1 ∧ LipschitzOnWith 1 p.2 (Icc 0 p.1) ∧ p.2 0 = x ∧ ℓ (p.2 p.1) = 0 := Iff.rfl
/-- Curve-integral value function `inf {∫ t in 0..T, ℓ (γ t)}` over admissible `1`-Lipschitz
curves starting at `x` and landing on `{y | ℓ y = 0}`. -/
noncomputable def localEikonalValue (ℓ : X → ℝ) (x : X) : ℝ :=
  sInf ((fun p : ℝ × (ℝ → X) ↦ ∫ t in (0 : ℝ)..p.1, ℓ (p.2 t)) '' {p | AdmissibleLipCurve ℓ x p})
theorem localEikonalValue_def (ℓ : X → ℝ) (x : X) : localEikonalValue ℓ x = sInf
    ((fun p : ℝ × (ℝ → X) ↦ ∫ t in (0 : ℝ)..p.1, ℓ (p.2 t)) '' {p | AdmissibleLipCurve ℓ x p}) :=
  by rfl
end LocalEikonalDefs

section CurveHelpers
private noncomputable def concatCurve {X : Type*} (T₁ : ℝ) (γ₁ γ₂ : ℝ → X) (t : ℝ) : X :=
  if t ≤ T₁ then γ₁ t else γ₂ (t - T₁)
private lemma concatCurve_zero {X : Type*} {T₁ : ℝ} {γ₁ γ₂ : ℝ → X} (hT₁ : 0 ≤ T₁) :
    concatCurve T₁ γ₁ γ₂ 0 = γ₁ 0 := by simp [concatCurve, hT₁]
private lemma concatCurve_end {X : Type*} {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → X} (hT₂ : 0 ≤ T₂)
    (hjoin : γ₁ T₁ = γ₂ 0) : concatCurve T₁ γ₁ γ₂ (T₁ + T₂) = γ₂ T₂ := by
  rcases eq_or_lt_of_le hT₂ with rfl | hpos
  · simp [concatCurve, hjoin]
  · simp [concatCurve, hpos.not_ge]
private lemma csInf_mem_Icc_of_continuousOn {T c : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T))
    {E : Set ℝ} (hE_sub : E ⊆ Icc 0 T) (hE_ne : E.Nonempty) (hE_ge : ∀ t ∈ E, c ≤ g t) :
    sInf E ∈ Icc 0 T ∧ c ≤ g (sInf E) := by
  have ⟨t₀, ht₀⟩ := hE_ne; have hbdd : BddBelow E := ⟨0, fun t ht ↦ (hE_sub ht).1⟩
  have hmem : sInf E ∈ Icc 0 T :=
    ⟨le_csInf hE_ne fun t ht ↦ (hE_sub ht).1, (csInf_le hbdd ht₀).trans (hE_sub ht₀).2⟩
  obtain ⟨u, huE, hu_lim⟩ := mem_closure_iff_seq_limit.1 (csInf_mem_closure hE_ne hbdd)
  exact ⟨hmem, ge_of_tendsto ((hg (sInf E) hmem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
      (Eventually.of_forall fun k ↦ hE_sub (huE k))))
    (Eventually.of_forall fun k ↦ hE_ge (u k) (huE k))⟩
variable {X : Type*} [MetricSpace X]
private lemma lipschitzOnWith_concatCurve {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → X} (hT₁ : 0 ≤ T₁)
    (hT₂ : 0 ≤ T₂) (h₁ : LipschitzOnWith 1 γ₁ (Icc 0 T₁))
    (h₂ : LipschitzOnWith 1 γ₂ (Icc 0 T₂)) (hjoin : γ₁ T₁ = γ₂ 0) :
    LipschitzOnWith 1 (concatCurve T₁ γ₁ γ₂) (Icc 0 (T₁ + T₂)) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
  rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
  by_cases ht₁ : t ≤ T₁
  · have hs₁ := hst.trans ht₁
    simpa [concatCurve, hs₁, ht₁, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hst)] using
      h₁.dist_le_mul s ⟨hs.1, hs₁⟩ t ⟨ht.1, ht₁⟩
  · push Not at ht₁; by_cases hs₁ : s ≤ T₁
    · have hd₁ := h₁.dist_le_mul s ⟨hs.1, hs₁⟩ T₁ ⟨hT₁, le_rfl⟩
      have hd₂ := h₂.dist_le_mul 0 ⟨le_rfl, hT₂⟩ (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs₁), neg_sub] at hd₁
      rw [NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (by linarith)] at hd₂
      simp only [concatCurve, hs₁, ↓reduceIte, ht₁.not_ge]
      have htri := dist_triangle (γ₁ s) (γ₁ T₁) (γ₂ (t - T₁)); rw [hjoin] at hd₁ htri; linarith
    · push Not at hs₁
      simpa [concatCurve, hs₁.not_ge, ht₁.not_ge, Real.dist_eq, sub_sub_sub_cancel_right,
        abs_of_nonpos (sub_nonpos.2 hst)] using h₂.dist_le_mul (s - T₁)
          ⟨by linarith, by linarith [hs.2]⟩ (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
private lemma integral_concatCurve {ℓ : X → ℝ} (hℓ : Continuous ℓ) {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → X}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (h₁ : LipschitzOnWith 1 γ₁ (Icc 0 T₁))
    (h₂ : LipschitzOnWith 1 γ₂ (Icc 0 T₂)) (hjoin : γ₁ T₁ = γ₂ 0) :
    (∫ t in (0 : ℝ)..(T₁ + T₂), ℓ (concatCurve T₁ γ₁ γ₂ t)) =
      (∫ t in (0 : ℝ)..T₁, ℓ (γ₁ t)) + ∫ t in (0 : ℝ)..T₂, ℓ (γ₂ t) := by
  have hLip := lipschitzOnWith_concatCurve hT₁ hT₂ h₁ h₂ hjoin
  have h012 := add_nonneg hT₁ hT₂; have h112 : T₁ ≤ T₁ + T₂ := le_add_of_nonneg_right hT₂
  have hint_all : IntervalIntegrable (fun t ↦ ℓ (concatCurve T₁ γ₁ γ₂ t)) MeasureTheory.volume 0
      (T₁ + T₂) := (hℓ.comp_continuousOn hLip.continuousOn).intervalIntegrable_of_Icc h012
  have hint₁ := hint_all.mono_set (by
    rw [uIcc_of_le hT₁, uIcc_of_le h012]; exact Icc_subset_Icc_right h112)
  have hint₂ := hint_all.mono_set (by
    rw [uIcc_of_le h112, uIcc_of_le h012]; exact Icc_subset_Icc_left hT₁)
  rw [← integral_add_adjacent_intervals hint₁ hint₂]
  have heq₁ : (∫ t in (0 : ℝ)..T₁, ℓ (concatCurve T₁ γ₁ γ₂ t)) = ∫ t in (0 : ℝ)..T₁, ℓ (γ₁ t) :=
    integral_congr fun t ht ↦ by rw [uIcc_of_le hT₁] at ht; simp [concatCurve, ht.2]
  have hcongr : (∫ t in T₁..(T₁ + T₂), ℓ (concatCurve T₁ γ₁ γ₂ t)) =
      ∫ t in T₁..(T₁ + T₂), ℓ (γ₂ (t - T₁)) := integral_congr fun t ht ↦ by
    rw [uIcc_of_le h112] at ht; rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · simp [concatCurve, hjoin]
    · simp [concatCurve, hgt.not_ge]
  rw [heq₁, hcongr, integral_comp_sub_right (fun u ↦ ℓ (γ₂ u)) T₁, sub_self, add_sub_cancel_left]
private lemma exists_unitSpeed_curve_of_dist_lt [TauCeti.IsLengthSpace X] {x y : X} {r : ℝ}
    (hr : dist x y < r) :
    ∃ γ₀ : ℝ → X, 0 < r ∧ LipschitzOnWith 1 γ₀ (Icc 0 r) ∧ γ₀ 0 = x ∧ γ₀ r = y := by
  have hr_pos : 0 < r := dist_nonneg.trans_lt hr
  obtain ⟨f, hf0, hf1, hLip⟩ := TauCeti.IsLengthSpace.exists_lipschitz_path hr
  let γ₀ : ℝ → X := fun t ↦ f (projIcc 0 1 zero_le_one (t / r))
  refine ⟨γ₀, hr_pos, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_, by simp [γ₀, hf0], ?_⟩
  · have hsI : s / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hr_pos.le, (div_le_one hr_pos).2 hs.2⟩
    have htI : t / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hr_pos.le, (div_le_one hr_pos).2 ht.2⟩
    have hd := hLip.dist_le_mul (projIcc 0 1 zero_le_one (s / r)) (projIcc 0 1 zero_le_one (t / r))
    rw [Real.coe_toNNReal r hr_pos.le] at hd
    have hdt : dist (projIcc 0 1 zero_le_one (s / r)) (projIcc 0 1 zero_le_one (t / r)) =
        |s - t| / r := by
      change |(projIcc 0 1 zero_le_one (s / r) : ℝ) - (projIcc 0 1 zero_le_one (t / r) : ℝ)| = _
      rw [projIcc_of_mem zero_le_one hsI, projIcc_of_mem zero_le_one htI, ← sub_div, abs_div,
        abs_of_pos hr_pos]
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact hd.trans_eq (by rw [hdt, mul_div_cancel₀ _ hr_pos.ne'])
  · simp [γ₀, hf1, show projIcc 0 1 zero_le_one (r / r) = (1 : Icc (0 : ℝ) 1) from
      Subtype.ext (by simp [div_self hr_pos.ne'])]
end CurveHelpers

section LocalExistence
variable {X : Type*} [MetricSpace X]
/-- On a length space with `{z | ℓ z = 0}` nonempty, every `x : X` admits an admissible curve. -/
theorem admissibleLipCurve_nonempty [TauCeti.IsLengthSpace X] {ℓ : X → ℝ}
    (hzero : ∃ z, ℓ z = 0) (x : X) : {p | AdmissibleLipCurve ℓ x p}.Nonempty := by
  obtain ⟨z, hz⟩ := hzero
  obtain ⟨γ₀, _, hLip, h0, hr⟩ := exists_unitSpeed_curve_of_dist_lt (lt_add_one (dist x z))
  exact ⟨(dist x z + 1, γ₀), by positivity, hLip, h0, by dsimp; rw [hr]; exact hz⟩
private lemma bddBelow_image_admissibleLipCurve {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) (x : X) :
    BddBelow ((fun p : ℝ × (ℝ → X) ↦ ∫ t in (0 : ℝ)..p.1, ℓ (p.2 t)) ''
      {p | AdmissibleLipCurve ℓ x p}) :=
  ⟨0, fun _ ⟨p, hp, hval⟩ ↦ hval ▸ integral_nonneg hp.1 fun t _ ↦ hℓ (p.2 t)⟩
/-- Every admissible `1`-Lipschitz curve upper-bounds `localEikonalValue ℓ x`. -/
theorem localEikonalValue_le_integral {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) {x : X}
    {p : ℝ × (ℝ → X)} (hp : AdmissibleLipCurve ℓ x p) :
    localEikonalValue ℓ x ≤ ∫ t in (0 : ℝ)..p.1, ℓ (p.2 t) :=
  csInf_le (bddBelow_image_admissibleLipCurve hℓ x) ⟨p, hp, rfl⟩
/-- `localEikonalValue ℓ` is nonnegative everywhere when `0 ≤ ℓ`. -/
theorem localEikonalValue_nonneg [TauCeti.IsLengthSpace X] {ℓ : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) (x : X) : 0 ≤ localEikonalValue ℓ x :=
  le_csInf ((admissibleLipCurve_nonempty hzero x).image _) fun _ ⟨p, hp, hval⟩ ↦
    hval ▸ integral_nonneg hp.1 fun t _ ↦ hℓ (p.2 t)
/-- `localEikonalValue ℓ` vanishes at every zero of `ℓ`. -/
theorem localEikonalValue_eq_zero_of_eq_zero {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) {x : X}
    (hx : ℓ x = 0) : localEikonalValue ℓ x = 0 := by
  have hadm : AdmissibleLipCurve ℓ x (0, fun _ ↦ x) :=
    ⟨le_rfl, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp, rfl, hx⟩
  exact le_antisymm ((localEikonalValue_le_integral hℓ hadm).trans_eq (by simp))
    (le_csInf ⟨0, (0, fun _ ↦ x), hadm, by simp⟩ fun _ ⟨p, hp, hval⟩ ↦
      hval ▸ integral_nonneg hp.1 fun t _ ↦ hℓ (p.2 t))
/-- Dynamic programming concatenation bound along any `1`-Lipschitz segment from `x` to `y`. -/
theorem localEikonalValue_le_integral_add [TauCeti.IsLengthSpace X] {ℓ : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) {x y : X} {T₁ : ℝ}
    {γ₀ : ℝ → X} (hT₁ : 0 ≤ T₁) (hγ₀ : LipschitzOnWith 1 γ₀ (Icc 0 T₁)) (hγ₀0 : γ₀ 0 = x)
    (hγ₀T : γ₀ T₁ = y) :
    localEikonalValue ℓ x ≤ (∫ t in (0 : ℝ)..T₁, ℓ (γ₀ t)) + localEikonalValue ℓ y := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨p, hp, rfl⟩, hp_lt⟩ := (csInf_lt_iff (bddBelow_image_admissibleLipCurve hℓ y)
    ((admissibleLipCurve_nonempty hzero y).image _)).1
    (lt_add_of_pos_right (localEikonalValue ℓ y) hε)
  have hjoin : γ₀ T₁ = p.2 0 := hγ₀T.trans hp.2.2.1.symm
  have hadm : AdmissibleLipCurve ℓ x (T₁ + p.1, concatCurve T₁ γ₀ p.2) :=
    ⟨add_nonneg hT₁ hp.1, lipschitzOnWith_concatCurve hT₁ hp.1 hγ₀ hp.2.1 hjoin,
      by dsimp; exact (concatCurve_zero hT₁).trans hγ₀0,
      by dsimp; rw [concatCurve_end hp.1 hjoin]; exact hp.2.2.2⟩
  linarith [localEikonalValue_le_integral hℓ hadm,
    integral_concatCurve hℓ_cont hT₁ hp.1 hγ₀ hp.2.1 hjoin]
private lemma localEikonalValue_sub_le_of_ball [TauCeti.IsLengthSpace X] {ℓ : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) {x y : X} {r M : ℝ}
    (hy : dist x y < r) (hM : ∀ w ∈ Metric.ball x r, ℓ w ≤ M) :
    localEikonalValue ℓ x - localEikonalValue ℓ y ≤ M * dist x y := by
  have hM0 : 0 ≤ M := (hℓ x).trans (hM x (Metric.mem_ball_self (dist_nonneg.trans_lt hy)))
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r' := min ((dist x y + r) / 2) (dist x y + ε / (M + 1))
  have hgt : dist x y < r' := lt_min (by linarith) (lt_add_of_pos_right _ (by positivity))
  have hlt_r : r' < r := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨γ₀, hr'_pos, hLip, h0, hr'⟩ := exists_unitSpeed_curve_of_dist_lt hgt
  have hint_f : IntervalIntegrable (fun t ↦ ℓ (γ₀ t)) MeasureTheory.volume 0 r' :=
    (hℓ_cont.comp_continuousOn hLip.continuousOn).intervalIntegrable_of_Icc hr'_pos.le
  have hint_le : (∫ t in (0 : ℝ)..r', ℓ (γ₀ t)) ≤ M * r' :=
    (integral_mono_on hr'_pos.le hint_f intervalIntegrable_const fun t ht ↦ by
      have hd := hLip.dist_le_mul 0 ⟨le_rfl, hr'_pos.le⟩ t ht
      rw [h0, NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1,
        dist_comm] at hd
      exact hM (γ₀ t) (Metric.mem_ball.2 (hd.trans_lt (ht.2.trans_lt hlt_r)))).trans_eq
      (by rw [integral_const, sub_zero, smul_eq_mul, mul_comm])
  have hle := mul_le_mul_of_nonneg_left (min_le_right ((dist x y + r) / 2)
    (dist x y + ε / (M + 1))) hM0
  have hlt_ε : M * (ε / (M + 1)) < ε := by
    rw [← mul_div_assoc]; exact (div_lt_iff₀ (by linarith)).2 (by nlinarith)
  linarith [localEikonalValue_le_integral_add hℓ_cont hℓ hzero hr'_pos.le hLip h0 hr']
/-- `localEikonalValue ℓ` is locally Lipschitz on any length space when `ℓ` is continuous. -/
theorem locallyLipschitz_localEikonalValue [TauCeti.IsLengthSpace X] {ℓ : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) :
    LocallyLipschitz (localEikonalValue ℓ) := fun x ↦ by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1
    ((hℓ_cont.tendsto x).eventually (gt_mem_nhds (lt_add_one (ℓ x))))
  let K : ℝ≥0 := ⟨ℓ x + 1, add_nonneg (hℓ x) zero_le_one⟩
  refine ⟨K, Metric.ball x (r / 3), Metric.ball_mem_nhds x (by positivity),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hsub (u v : X) (hu : u ∈ Metric.ball x (r / 3)) (hv : v ∈ Metric.ball x (r / 3)) :
      localEikonalValue ℓ u - localEikonalValue ℓ v ≤ (K : ℝ) * dist u v := by
    have huv : dist u v < 2 * r / 3 := by
      rw [Metric.mem_ball] at hu hv; linarith [dist_triangle_right u v x]
    exact localEikonalValue_sub_le_of_ball hℓ_cont hℓ hzero huv fun w hw ↦ le_of_lt (hball
      (Metric.mem_ball.2 (by rw [Metric.mem_ball] at hu hw; linarith [dist_triangle w u x])))
  rw [Real.dist_eq, abs_le]
  exact ⟨by have := hsub z y hz hy; rw [dist_comm] at this; linarith, hsub y z hy hz⟩
/-- `localEikonalValue ℓ` is continuous on any length space when `ℓ` is continuous and `0 ≤ ℓ`. -/
theorem continuous_localEikonalValue [TauCeti.IsLengthSpace X] {ℓ : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) :
    Continuous (localEikonalValue ℓ) :=
  (locallyLipschitz_localEikonalValue hℓ_cont hℓ hzero).continuous
private lemma integral_split_admissible {ℓ : X → ℝ} (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    {x : X} {p : ℝ × (ℝ → X)} (hp : AdmissibleLipCurve ℓ x p) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 p.1) :
    (∫ t in (0 : ℝ)..t₀, ℓ (p.2 t)) + localEikonalValue ℓ (p.2 t₀) ≤
      ∫ t in (0 : ℝ)..p.1, ℓ (p.2 t) := by
  have hint : IntervalIntegrable (fun t ↦ ℓ (p.2 t)) MeasureTheory.volume 0 p.1 :=
    (hℓ_cont.comp_continuousOn hp.2.1.continuousOn).intervalIntegrable_of_Icc hp.1
  have hint₁ := hint.mono_set (by
    rw [uIcc_of_le ht₀.1, uIcc_of_le hp.1]; exact Icc_subset_Icc_right ht₀.2)
  have hint₂ := hint.mono_set (by
    rw [uIcc_of_le ht₀.2, uIcc_of_le hp.1]; exact Icc_subset_Icc_left ht₀.1)
  have hadm₂ : AdmissibleLipCurve ℓ (p.2 t₀) (p.1 - t₀, fun s ↦ p.2 (s + t₀)) := by
    refine ⟨sub_nonneg.2 ht₀.2, LipschitzOnWith.of_dist_le_mul fun s hs u hu ↦ ?_,
      by simp, by dsimp; rw [sub_add_cancel]; exact hp.2.2.2⟩
    simpa [Real.dist_eq] using hp.2.1.dist_le_mul (s + t₀) ⟨by linarith [hs.1, ht₀.1],
      by linarith [hs.2]⟩ (u + t₀) ⟨by linarith [hu.1, ht₀.1], by linarith [hu.2]⟩
  have hshift : (∫ s in (0 : ℝ)..(p.1 - t₀), ℓ (p.2 (s + t₀))) = ∫ t in t₀..p.1, ℓ (p.2 t) := by
    simpa [sub_add_cancel] using integral_comp_add_right (fun t ↦ ℓ (p.2 t)) t₀ (a := 0)
      (b := p.1 - t₀)
  rw [← integral_add_adjacent_intervals hint₁ hint₂]
  exact add_le_add le_rfl ((localEikonalValue_le_integral hℓ hadm₂).trans_eq hshift)
/-- On any length space with continuous nonnegative `ℓ` and `{z | ℓ z = 0}` nonempty,
`localEikonalValue ℓ` solves `IsLocalEikonalSolution ℓ`. -/
theorem isLocalEikonalSolution_localEikonalValue [TauCeti.IsLengthSpace X] {ℓ : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) :
    IsLocalEikonalSolution ℓ (localEikonalValue ℓ) := by
  set V := localEikonalValue ℓ
  refine ⟨fun x ↦ le_antisymm ?_ ?_, fun x hx ↦ localEikonalValue_eq_zero_of_eq_zero hℓ hx⟩
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 ((hℓ_cont.tendsto x).eventually
      (gt_mem_nhds (lt_add_of_pos_right (ℓ x) (NNReal.coe_pos.2 hε))))
    refine (TauCeti.descendingSlope_le_of_eventually_le
      (C := ENNReal.ofReal (ℓ x + ε)) ?_).trans_eq
      (by rw [ENNReal.ofReal_add (hℓ x) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal])
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr_pos)] with y hy
    rw [Metric.mem_ball, dist_comm] at hy
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
      ← ENNReal.ofReal_mul (add_nonneg (hℓ x) ε.coe_nonneg)]
    exact ENNReal.ofReal_le_ofReal
      (localEikonalValue_sub_le_of_ball hℓ_cont hℓ hzero hy fun w hw ↦ le_of_lt (hball hw))
  · rcases eq_or_lt_of_le (hℓ x) with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero]; exact bot_le
    · refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
      rcases eq_or_ne q 0 with rfl | hq0
      · exact bot_le
      · have hq_top : q ≠ ⊤ := (hq.trans_le ENNReal.ofReal_lt_top.le).ne
        set a := q.toReal; have ha_pos : 0 < a := ENNReal.toReal_pos hq0 hq_top
        have ha_lt : a < ℓ x := (ENNReal.ofReal_lt_ofReal_iff hpos).1
          (by rwa [ENNReal.ofReal_toReal hq_top])
        obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1
          ((hℓ_cont.tendsto x).eventually (lt_mem_nhds ha_lt))
        let δ : ℕ → ℝ := fun n ↦ min (r / 2) (1 / ((n : ℝ) + 1))
        have hδ_pos (n : ℕ) : 0 < δ n := lt_min (half_pos hr_pos) (by positivity)
        have hδ_lt_r (n : ℕ) : δ n < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
        have hstep (n : ℕ) : ∃ y : X, dist x y = δ n ∧ (a - δ n) * δ n ≤ V x - V y := by
          obtain ⟨_, ⟨p, hp, rfl⟩, hp_lt⟩ := (csInf_lt_iff (bddBelow_image_admissibleLipCurve hℓ x)
            ((admissibleLipCurve_nonempty hzero x).image _)).1
            (lt_add_of_pos_right (V x) (sq_pos_of_pos (hδ_pos n)))
          let E : Set ℝ := {t ∈ Icc 0 p.1 | δ n ≤ dist x (p.2 t)}
          have hT_mem : p.1 ∈ E := ⟨⟨hp.1, le_rfl⟩, by
            by_contra! hlt
            have ha_end : a < ℓ (p.2 p.1) :=
              hball (Metric.mem_ball.2 (by rw [dist_comm]; exact hlt.trans (hδ_lt_r n)))
            linarith [hp.2.2.2]⟩
          have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
          have hdist_c : ContinuousOn (fun t ↦ dist x (p.2 t)) (Icc 0 p.1) :=
            ((continuous_const (y := x)).dist continuous_id).comp_continuousOn hp.2.1.continuousOn
          obtain ⟨htn_Icc, htn_ge⟩ := csInf_mem_Icc_of_continuousOn hdist_c (E := E)
            (fun _ ht ↦ ht.1) ⟨p.1, hT_mem⟩ (fun _ ht ↦ ht.2)
          set tn := sInf E
          change tn ∈ Icc 0 p.1 at htn_Icc; change δ n ≤ dist x (p.2 tn) at htn_ge
          have htn_pos : 0 < tn := lt_of_le_of_ne htn_Icc.1 fun h0 ↦ by
            rw [← h0, hp.2.2.1, dist_self] at htn_ge; linarith [hδ_pos n]
          have htn_eq : dist x (p.2 tn) = δ n := by
            refine le_antisymm ?_ htn_ge; by_contra! hgt
            let s := max 0 (tn - (dist x (p.2 tn) - δ n) / 2)
            have hs_Icc : s ∈ Icc 0 p.1 := ⟨le_max_left _ _, max_le hp.1 (by linarith [htn_Icc.2])⟩
            have hs_lt : s < tn := max_lt htn_pos (by linarith)
            have hd := hp.2.1.dist_le_mul s hs_Icc tn htn_Icc
            rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs_lt.le),
              neg_sub] at hd
            exact (not_lt_of_ge (csInf_le hE_bdd ⟨hs_Icc, by
              linarith [dist_triangle x (p.2 s) (p.2 tn),
                le_max_right 0 (tn - (dist x (p.2 tn) - δ n) / 2)]⟩)) hs_lt
          have hδ_le_tn : δ n ≤ tn := by
            have hd := hp.2.1.dist_le_mul 0 ⟨le_rfl, hp.1⟩ tn htn_Icc
            simpa [hp.2.2.1, Real.dist_eq, abs_of_nonneg htn_Icc.1, htn_eq] using hd
          have hℓ_ge : ∀ t ∈ Icc 0 tn, a ≤ ℓ (p.2 t) := fun t ht ↦ by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact le_of_lt (hball (by rw [Metric.mem_ball, dist_comm, htn_eq]; exact hδ_lt_r n))
            · have hlt_δ : dist x (p.2 t) < δ n := not_le.1 fun hge ↦
                (not_lt_of_ge (csInf_le hE_bdd ⟨⟨ht.1, hlt.le.trans htn_Icc.2⟩, hge⟩)) hlt
              exact le_of_lt
                (hball (by rw [Metric.mem_ball, dist_comm]; exact hlt_δ.trans (hδ_lt_r n)))
          have hint_f : IntervalIntegrable (fun t ↦ ℓ (p.2 t)) MeasureTheory.volume 0 tn :=
            (hℓ_cont.comp_continuousOn (hp.2.1.continuousOn.mono
              (Icc_subset_Icc_right htn_Icc.2))).intervalIntegrable_of_Icc htn_Icc.1
          have hint_ge : a * δ n ≤ ∫ t in (0 : ℝ)..tn, ℓ (p.2 t) :=
            (by nlinarith : a * δ n ≤ tn * a).trans
              ((by rw [integral_const, sub_zero, smul_eq_mul] : tn * a = ∫ _ in (0 : ℝ)..tn, a) ▸
                integral_mono_on htn_Icc.1 intervalIntegrable_const hint_f hℓ_ge)
          have hdp := (add_le_add hint_ge le_rfl).trans
            (integral_split_admissible hℓ_cont hℓ hp htn_Icc)
          exact ⟨p.2 tn, htn_eq, by dsimp at hp_lt; nlinarith⟩
        choose y hy_dist hy_sub using hstep
        have hδ_lim : Tendsto δ atTop (𝓝 0) := squeeze_zero (fun n ↦ (hδ_pos n).le)
          (fun n ↦ min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
        have hy_lim : Tendsto y atTop (𝓝[≠] x) := tendsto_nhdsWithin_iff.2
          ⟨tendsto_iff_dist_tendsto_zero.2 (hδ_lim.congr fun n ↦ by rw [dist_comm, hy_dist n]),
            Eventually.of_forall fun n heq ↦ (hδ_pos n).ne' (by rw [← hy_dist n, heq, dist_self])⟩
        have hf_lim : Tendsto (fun n ↦ ENNReal.ofReal (a - δ n)) atTop (𝓝 q) := by
          rw [← ENNReal.ofReal_toReal hq_top]
          exact (ENNReal.continuous_ofReal.tendsto a).comp
            (by simpa using (tendsto_const_nhds (x := a)).sub hδ_lim)
        refine TauCeti.le_descendingSlope_of_tendsto hy_lim hf_lim
          (Eventually.of_forall fun n ↦ ?_)
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, hy_dist n]
        exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (hδ_pos n)).ne')
          (Or.inl ENNReal.ofReal_ne_top)).2
          (ENNReal.ofReal_mul' (hδ_pos n).le ▸ ENNReal.ofReal_le_ofReal (hy_sub n))
end LocalExistence

section DiscontinuousCounterexample
private lemma isGeodesicSpace_Icc_zero_one : TauCeti.IsGeodesicSpace (Icc (0 : ℝ) 1) := by
  refine ⟨fun x y ↦ ⟨fun t ↦ projIcc 0 1 zero_le_one (AffineMap.lineMap x.1 y.1 t),
    by simp [projIcc_of_mem zero_le_one x.2], by simp [projIcc_of_mem zero_le_one y.2],
    fun s hs t ht ↦ ?_⟩⟩
  have hmem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap x.1 y.1 r ∈ Icc (0 : ℝ) 1 := by
    rw [AffineMap.lineMap_apply_ring']
    exact ⟨by nlinarith [x.2.1, y.2.1, hr.1, hr.2], by nlinarith [x.2.2, y.2.2, hr.1, hr.2]⟩
  change |(projIcc 0 1 zero_le_one (AffineMap.lineMap x.1 y.1 s) : ℝ) -
      (projIcc 0 1 zero_le_one (AffineMap.lineMap x.1 y.1 t) : ℝ)| = |s - t| * |x.1 - y.1|
  rw [projIcc_of_mem zero_le_one (hmem hs), projIcc_of_mem zero_le_one (hmem ht),
    ← Real.dist_eq, dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq]
private lemma quad_sub_le_mul_dist (x y : Icc (0 : ℝ) 1) :
    x.1 ^ 2 / 2 - y.1 ^ 2 / 2 ≤ x.1 * dist x y := by
  change x.1 ^ 2 / 2 - y.1 ^ 2 / 2 ≤ x.1 * |x.1 - y.1|
  rcases le_total y.1 x.1 with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
    have hsq : x.1 ^ 2 / 2 - y.1 ^ 2 / 2 = ((x.1 + y.1) / 2) * (x.1 - y.1) := by ring
    nlinarith [x.2.1, y.2.1]
  · nlinarith [mul_nonneg x.2.1 (abs_nonneg (x.1 - y.1)), x.2.1, y.2.1]
private lemma le_descendingSlope_quad_of_left_approx {W : Icc (0 : ℝ) 1 → ℝ}
    {x : Icc (0 : ℝ) 1} {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ x.1)
    (heq : ∀ y : Icc (0 : ℝ) 1, x.1 - η < y.1 → y.1 ≤ x.1 →
      W x - W y = x.1 ^ 2 / 2 - y.1 ^ 2 / 2) :
    ENNReal.ofReal x.1 ≤ TauCeti.descendingSlope (fun y ↦ (W y : EReal)) x := by
  let g := projIcc (0 : ℝ) 1 zero_le_one; have hg_cont : Continuous g := continuous_projIcc
  have hg_lim : Tendsto g (𝓝[<] x.1) (𝓝[≠] x) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [g, projIcc_of_mem zero_le_one x.2] using
        (hg_cont.tendsto x.1).mono_left nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x.1 hη_pos)] with t ht hgt
         have hval := congrArg Subtype.val hgt
         rw [congrArg Subtype.val (projIcc_of_mem zero_le_one
           ⟨by linarith [ht.1], ht.2.le.trans x.2.2⟩)] at hval
         exact ht.2.ne hval⟩
  have hlin : Continuous fun t : ℝ ↦ ENNReal.ofReal ((x.1 + t) / 2) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hf_lim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((x.1 + t) / 2)) (𝓝[<] x.1)
      (𝓝 (ENNReal.ofReal x.1)) := by
    simpa [add_halves] using (hlin.tendsto x.1).mono_left nhdsWithin_le_nhds
  refine TauCeti.le_descendingSlope_of_tendsto hg_lim hf_lim ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x.1 hη_pos)] with t ht
  have hgt_val : (g t).1 = t := congrArg Subtype.val
    (projIcc_of_mem zero_le_one ⟨by linarith [ht.1], ht.2.le.trans x.2.2⟩)
  have hd_pos : 0 < x.1 - t := sub_pos.2 ht.2
  have hdist : dist x (g t) = x.1 - t := by
    change |x.1 - (g t).1| = _; rw [hgt_val, abs_of_pos hd_pos]
  have hdiff : W x - W (g t) = ((x.1 + t) / 2) * (x.1 - t) := by
    rw [heq (g t) (by rw [hgt_val]; exact ht.1) (by rw [hgt_val]; exact ht.2.le), hgt_val]; ring
  rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, hdist, hdiff,
    ENNReal.ofReal_mul' hd_pos.le,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hd_pos).ne' ENNReal.ofReal_ne_top]
/-- On the compact geodesic space `Icc (0 : ℝ) 1` with `ℓ(x) = x`, there exists a nonnegative lower
semicontinuous solution `W` of `IsLocalEikonalSolution ℓ W` distinct from `x ↦ x ^ 2 / 2`. -/
theorem exists_discontinuous_isLocalEikonalSolution_Icc :
    TauCeti.IsGeodesicSpace (Icc (0 : ℝ) 1) ∧
      ∃ W : Icc (0 : ℝ) 1 → ℝ, LowerSemicontinuous W ∧ (∀ x, 0 ≤ W x) ∧
        IsLocalEikonalSolution (fun x : Icc (0 : ℝ) 1 ↦ x.1) W ∧
        IsLocalEikonalSolution (fun x : Icc (0 : ℝ) 1 ↦ x.1)
          (fun x : Icc (0 : ℝ) 1 ↦ x.1 ^ 2 / 2) ∧
        W ≠ (fun x : Icc (0 : ℝ) 1 ↦ x.1 ^ 2 / 2) := by
  let U : Set (Icc (0 : ℝ) 1) := {x | (1 / 2 : ℝ) < x.1}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_subtype_val
  let Wc (c : ℝ) (x : Icc (0 : ℝ) 1) : ℝ := x.1 ^ 2 / 2 + U.indicator (fun _ ↦ c) x
  have hsol (c : ℝ) (hc : 0 ≤ c) : IsLocalEikonalSolution (fun x ↦ x.1) (Wc c) := by
    refine ⟨fun x ↦ le_antisymm ?_ ?_, fun x hx ↦ ?_⟩
    · by_cases hx : (1 / 2 : ℝ) < x.1
      · refine TauCeti.descendingSlope_le_of_eventually_le ?_
        filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hx)] with y hy
        have hdiff : Wc c x - Wc c y = x.1 ^ 2 / 2 - y.1 ^ 2 / 2 := by
          simp [Wc, indicator_of_mem (show x ∈ U from hx), indicator_of_mem hy]
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, hdiff, edist_dist,
          ← ENNReal.ofReal_mul x.2.1]
        exact ENNReal.ofReal_le_ofReal (quad_sub_le_mul_dist x y)
      · refine TauCeti.descendingSlope_le_of_eventually_le (Eventually.of_forall fun y ↦ ?_)
        have hWx : Wc c x = x.1 ^ 2 / 2 := by simp [Wc, indicator_of_notMem (show x ∉ U from hx)]
        have hWy : y.1 ^ 2 / 2 ≤ Wc c y :=
          le_add_of_nonneg_right (indicator_nonneg (s := U) (fun _ _ ↦ hc) y)
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_mul x.2.1]
        exact ENNReal.ofReal_le_ofReal (by linarith [quad_sub_le_mul_dist x y])
    · rcases eq_or_lt_of_le x.2.1 with h0 | hpos
      · dsimp; rw [← h0, ENNReal.ofReal_zero]; exact bot_le
      · by_cases hx : (1 / 2 : ℝ) < x.1
        · exact le_descendingSlope_quad_of_left_approx (sub_pos.2 hx) (by linarith) fun y hy _ ↦ by
            simp [Wc, indicator_of_mem (show x ∈ U from hx),
              indicator_of_mem (show y ∈ U by change (1 / 2 : ℝ) < y.1; linarith)]
        · exact le_descendingSlope_quad_of_left_approx hpos le_rfl fun y _ hyx ↦ by
            simp [Wc, indicator_of_notMem (show x ∉ U from hx),
              indicator_of_notMem (fun h : y ∈ U ↦ hx (lt_of_lt_of_le h hyx))]
    · simp [Wc, hx, indicator_of_notMem (by simp [U, hx] : x ∉ U)]
  refine ⟨isGeodesicSpace_Icc_zero_one, Wc 1,
    ((continuous_subtype_val.pow 2).div_const 2).lowerSemicontinuous.add
      (hU_open.lowerSemicontinuous_indicator zero_le_one),
    fun x ↦ add_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) x),
    hsol 1 zero_le_one, by simpa [Wc] using hsol 0 le_rfl, fun heq ↦ ?_⟩
  have h1 : Wc 1 ⟨1, zero_le_one, le_rfl⟩ = (1 : ℝ) ^ 2 / 2 :=
    congrFun heq ⟨1, zero_le_one, le_rfl⟩
  have hmem : (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) ∈ U := by
    change (1 / 2 : ℝ) < 1; norm_num
  have hval : Wc 1 ⟨1, zero_le_one, le_rfl⟩ = (1 : ℝ) ^ 2 / 2 + 1 := by
    change (1 : ℝ) ^ 2 / 2 + U.indicator (fun _ ↦ (1 : ℝ)) ⟨1, zero_le_one, le_rfl⟩ = _
    rw [indicator_of_mem hmem]
  linarith
end DiscontinuousCounterexample

section LocalUniqueness
variable {X : Type*} [MetricSpace X]
private lemma not_strictMono_ordinal_real (f : Ordinal.{0} → ℝ) : ¬ StrictMono f := fun hf ↦ by
  choose q hq₁ hq₂ using fun s : Iio (Ordinal.omega 1 : Ordinal.{0}) ↦
    exists_rat_btwn (hf (Order.lt_succ s.1))
  have hq_inj : Function.Injective q := fun s t hst ↦ by
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have := show (q s : ℝ) = q t by rw [hst]
      linarith [hf.monotone (Order.succ_le_of_lt hlt), hq₂ s, hq₁ t]
    · rfl
    · have := show (q s : ℝ) = q t by rw [hst]
      linarith [hf.monotone (Order.succ_le_of_lt hgt), hq₂ t, hq₁ s]
  have hle : Cardinal.aleph.{0} 1 ≤ Cardinal.aleph0.{0} := by
    simpa using Cardinal.mk_le_aleph0_iff.2 (Ordinal.ToType.mk.toEquiv.countable_iff.1
      hq_inj.countable)
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hle

/-- Curve-integration subsolution bound along any admissible `1`-Lipschitz curve from `x`. -/
theorem le_integral_of_continuous_descendingSlope_le {ℓ W : X → ℝ} (hℓ_cont : Continuous ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) (hW_cont : Continuous W)
    (hW_slope : ∀ x, TauCeti.descendingSlope (fun y ↦ (W y : EReal)) x ≤ ENNReal.ofReal (ℓ x))
    (hW_zero : ∀ x, ℓ x = 0 → W x ≤ 0) {x : X} {p : ℝ × (ℝ → X)} (hp : AdmissibleLipCurve ℓ x p) :
    W x ≤ ∫ t in (0 : ℝ)..p.1, ℓ (p.2 t) := by
  set T := p.1; set γ := p.2; have hT : 0 ≤ T := hp.1; let f : ℝ → ℝ := fun u ↦ ℓ (γ (T - u))
  have hγ_rev : ContinuousOn (fun u ↦ γ (T - u)) (Icc 0 T) := hp.2.1.continuousOn.comp
    (ContinuousOn.sub continuousOn_const continuousOn_id) fun u hu ↦
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hf_cont : ContinuousOn f (Icc 0 T) := hℓ_cont.comp_continuousOn hγ_rev
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  by_cases hT0 : T = 0
  · have hx0 : W x ≤ 0 := by rw [← hp.2.2.1]; exact hW_zero (γ 0) (hT0 ▸ hp.2.2.2)
    rw [hT0]; simp; linarith
  · have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    let η : ℝ := ε / (2 * T); have hη_pos : 0 < η := div_pos hε (by positivity)
    have hint_all : IntervalIntegrable (fun u ↦ f u + η) MeasureTheory.volume 0 T :=
      (hf_cont.add continuousOn_const).intervalIntegrable_of_Icc hT
    let H : ℝ → ℝ := fun t ↦ W (γ (T - t)) - ∫ u in (0 : ℝ)..t, (f u + η)
    have hH_cont : ContinuousOn H (Icc 0 T) := (hW_cont.comp_continuousOn hγ_rev).sub
      (by rw [← uIcc_of_le hT]; exact continuousOn_primitive_interval' hint_all left_mem_uIcc)
    let Mset : Set ℝ := {t ∈ Icc 0 T | IsMaxOn H (Icc 0 T) t}
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hH_cont
    have hM_bdd : BddBelow Mset := ⟨0, fun t ht ↦ ht.1.1⟩; set tStar := sInf Mset
    have htStar_Icc : tStar ∈ Icc 0 T := (csInf_mem_Icc_of_continuousOn hH_cont (E := Mset)
      (fun _ ht ↦ ht.1) ⟨t₀, ht₀_mem, ht₀_max⟩ fun _ ht ↦ ht.2 ht₀_mem).1
    have htStar_max : IsMaxOn H (Icc 0 T) tStar := fun r hr ↦
      (csInf_mem_Icc_of_continuousOn hH_cont (E := Mset) (fun _ ht ↦ ht.1) ⟨t₀, ht₀_mem, ht₀_max⟩
        fun _ ht ↦ ht.2 hr).2
    have htStar_zero : tStar = 0 := by
      refine le_antisymm ?_ htStar_Icc.1; by_contra! ht_pos
      obtain ⟨δ₀, hδ₀_pos, hball_f⟩ := Metric.mem_nhdsWithin_iff.1 ((hf_cont tStar
        htStar_Icc).eventually (lt_mem_nhds (sub_lt_self (f tStar) (half_pos hη_pos))))
      let xStar := γ (T - tStar)
      have hineq : ∀ᶠ s in 𝓝[<] tStar, γ (T - s) ≠ xStar ∧
          (f tStar + η / 2) * (tStar - s) < W xStar - W (γ (T - s)) ∧
          dist xStar (γ (T - s)) ≤ tStar - s := by
        filter_upwards [Ioo_mem_nhdsLT (max_lt ht_pos (sub_lt_self tStar hδ₀_pos))] with s hs
        have hs_Icc : s ∈ Icc 0 T := ⟨(le_max_left _ _).trans hs.1.le, hs.2.le.trans htStar_Icc.2⟩
        have hs_lt_H : H s < H tStar := lt_of_le_of_ne (htStar_max hs_Icc) fun heq ↦
          (not_lt_of_ge (csInf_le hM_bdd ⟨hs_Icc, fun r hr ↦ (htStar_max hr).trans_eq heq.symm⟩))
            hs.2
        have hint₁ := hint_all.mono_set (by
          rw [uIcc_of_le hs_Icc.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs_Icc.2)
        have hint₂ := hint_all.mono_set (by
          rw [uIcc_of_le hs.2.le, uIcc_of_le hT]; exact Icc_subset_Icc hs_Icc.1 htStar_Icc.2)
        have hH_diff : ∫ u in s..tStar, (f u + η) < W xStar - W (γ (T - s)) := by
          dsimp [H, xStar] at hs_lt_H ⊢; linarith [integral_add_adjacent_intervals hint₁ hint₂]
        have hint_ge : (f tStar + η / 2) * (tStar - s) ≤ ∫ u in s..tStar, (f u + η) := by
          refine (by rw [integral_const, smul_eq_mul, mul_comm] :
            (f tStar + η / 2) * (tStar - s) = ∫ _ in s..tStar, (f tStar + η / 2)).trans_le
            (integral_mono_on hs.2.le intervalIntegrable_const hint₂ fun u hu ↦ ?_)
          have hfu : f tStar - η / 2 < f u := hball_f ⟨Metric.mem_ball.2 (by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu.2), neg_sub]
            linarith [hu.1, (le_max_right 0 (tStar - δ₀)).trans_lt hs.1]),
            Icc_subset_Icc hs_Icc.1 htStar_Icc.2 hu⟩
          linarith
        have hW_lt := hint_ge.trans_lt hH_diff
        have hne : γ (T - s) ≠ xStar := fun heq ↦ by
          have := mul_pos (show 0 < f tStar + η / 2 by linarith [hℓ xStar]) (sub_pos.2 hs.2)
          rw [heq, sub_self] at hW_lt; linarith
        have hd := hp.2.1.dist_le_mul (T - tStar)
          ⟨by linarith [htStar_Icc.2], by linarith [htStar_Icc.1]⟩
          (T - s) ⟨by linarith [hs_Icc.2], by linarith [hs_Icc.1]⟩
        rw [NNReal.coe_one, one_mul, Real.dist_eq, show (T - tStar) - (T - s) = -(tStar - s) by
          ring, abs_neg, abs_of_pos (sub_pos.2 hs.2)] at hd
        exact ⟨hne, hW_lt, hd⟩
      have hsub_c : Continuous fun s : ℝ ↦ tStar - s := by fun_prop
      have h0_lim : Tendsto (fun s : ℝ ↦ tStar - s) (𝓝[<] tStar) (𝓝 0) := by
        simpa using (hsub_c.tendsto tStar).mono_left nhdsWithin_le_nhds
      have hy_lim : Tendsto (fun s ↦ γ (T - s)) (𝓝[<] tStar) (𝓝[≠] xStar) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2
          (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
            (hineq.mono fun _ hs ↦ by rw [dist_comm]; exact hs.2.2) h0_lim),
          hineq.mono fun _ hs ↦ hs.1⟩
      have hsl_ge : ENNReal.ofReal (f tStar + η / 2) ≤
          TauCeti.descendingSlope (fun y ↦ (W y : EReal)) xStar := by
        refine TauCeti.le_descendingSlope_of_tendsto hy_lim tendsto_const_nhds ?_
        filter_upwards [hineq] with s ⟨hne, hW_lt, hd_le⟩
        have hd_pos : 0 < dist xStar (γ (T - s)) := dist_pos.2 hne.symm
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist]
        exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hd_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).2 (ENNReal.ofReal_mul' hd_pos.le ▸
            ENNReal.ofReal_le_ofReal
              ((mul_le_mul_of_nonneg_left hd_le (by linarith [hℓ xStar])).trans hW_lt.le))
      have hreal := (ENNReal.ofReal_le_ofReal_iff (hℓ xStar)).1 (hsl_ge.trans (hW_slope xStar))
      dsimp [f, xStar] at hreal; linarith
    have hHT_le : H T ≤ H 0 := htStar_zero ▸ htStar_max ⟨hT, le_rfl⟩
    have hH0 : H 0 ≤ 0 := by simpa [H] using hW_zero (γ T) hp.2.2.2
    have hγ0 : γ 0 = x := hp.2.2.1
    have hHT_eq : H T = W x - ((∫ t in (0 : ℝ)..T, ℓ (γ t)) + T * η) := by
      dsimp [H]; rw [sub_self, hγ0, integral_add (hf_cont.intervalIntegrable_of_Icc hT)
        intervalIntegrable_const, integral_comp_sub_left (fun t ↦ ℓ (γ t)) T, sub_self, sub_zero,
        integral_const, sub_zero, smul_eq_mul]
    have hTη : T * η = ε / 2 := by dsimp [η]; field_simp [hT_pos.ne']
    linarith
/-- Subsolution bound `W ≤ localEikonalValue ℓ` for continuous `W` with `s[W] ≤ ℓ`. -/
theorem le_localEikonalValue_of_continuous_descendingSlope_le [TauCeti.IsLengthSpace X]
    {ℓ W : X → ℝ} (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0)
    (hW_cont : Continuous W)
    (hW_slope : ∀ x, TauCeti.descendingSlope (fun y ↦ (W y : EReal)) x ≤ ENNReal.ofReal (ℓ x))
    (hW_zero : ∀ x, ℓ x = 0 → W x ≤ 0) (x : X) : W x ≤ localEikonalValue ℓ x :=
  le_csInf ((admissibleLipCurve_nonempty hzero x).image _) fun _ ⟨_, hp, hval⟩ ↦
    hval ▸ le_integral_of_continuous_descendingSlope_le hℓ_cont hℓ hW_cont hW_slope hW_zero hp
private lemma exists_local_eikonal_succ_step [TauCeti.IsLengthSpace X] {ℓ W : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0)
    (hW_sol : IsLocalEikonalSolution ℓ W) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {z : X} (hmz : 0 < localEikonalValue ℓ z - ((1 + η) / (1 - η)) * W z) :
    ∃ y : X, localEikonalValue ℓ z - ((1 + η) / (1 - η)) * W z <
        localEikonalValue ℓ y - ((1 + η) / (1 - η)) * W y ∧
      (1 - η) * ℓ z * dist z y ≤ W z - W y := by
  have h1mη : 0 < 1 - η := sub_pos.2 hη1
  have hℓz_pos : 0 < ℓ z := lt_of_le_of_ne (hℓ z) fun h0 ↦ by
    rw [localEikonalValue_eq_zero_of_eq_zero hℓ h0.symm, hW_sol.2 z h0.symm] at hmz
    norm_num at hmz
  set V := localEikonalValue ℓ; set C := (1 + η) / (1 - η)
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 ((hℓ_cont.tendsto z).eventually (Ioo_mem_nhds
    (show (1 - η) * ℓ z < ℓ z by nlinarith) (show ℓ z < (1 + η) * ℓ z by nlinarith)))
  obtain ⟨y, hy_ball, _, hW_drop⟩ :
      ∃ y ∈ Metric.ball z r, y ≠ z ∧ (1 - η) * ℓ z * dist z y < W z - W y := by
    by_contra! hall
    have hsl_le : TauCeti.descendingSlope (fun y ↦ (W y : EReal)) z ≤
        ENNReal.ofReal ((1 - η) * ℓ z) := by
      refine TauCeti.descendingSlope_le_of_eventually_le ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr_pos), self_mem_nhdsWithin]
        with y hy hyz
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
        ← ENNReal.ofReal_mul (mul_nonneg h1mη.le hℓz_pos.le)]
      exact ENNReal.ofReal_le_ofReal (hall y hy hyz)
    rw [hW_sol.1 z] at hsl_le
    nlinarith [(ENNReal.ofReal_le_ofReal_iff (mul_nonneg h1mη.le hℓz_pos.le)).1 hsl_le]
  have hV_sub := localEikonalValue_sub_le_of_ball hℓ_cont hℓ hzero
    (by rwa [Metric.mem_ball, dist_comm] at hy_ball) fun w hw ↦ (hball hw).2.le
  have hmul := mul_lt_mul_of_pos_left hW_drop (div_pos (by linarith) h1mη : 0 < C)
  have heq : C * ((1 - η) * ℓ z * dist z y) = (1 + η) * ℓ z * dist z y := by
    dsimp [C]; field_simp [h1mη.ne']
  exact ⟨y, by linarith, hW_drop.le⟩

/-- General uniqueness theorem for continuous nonnegative solutions of `IsLocalEikonalSolution ℓ`
on complete length spaces under zero-set coercivity. -/
theorem eq_localEikonalValue_of_continuous_isLocalEikonalSolution
    [CompleteSpace X] [TauCeti.IsLengthSpace X] {ℓ W : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0)
    (hW_cont : Continuous W) (hW_nonneg : ∀ x, 0 ≤ W x) (hW_sol : IsLocalEikonalSolution ℓ W)
    (hcoerc : ∀ z : ℕ → X, Tendsto (ℓ ∘ z) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z₀, ℓ z₀ = 0 ∧ Tendsto (z ∘ φ) atTop (𝓝 z₀)) :
    W = localEikonalValue ℓ := by
  classical
  set V := localEikonalValue ℓ; have hV_cont := continuous_localEikonalValue hℓ_cont hℓ hzero
  funext x₀_arg; refine le_antisymm
    (le_localEikonalValue_of_continuous_descendingSlope_le hℓ_cont hℓ hzero hW_cont
      (fun x ↦ (hW_sol.1 x).le) (fun x hx ↦ (hW_sol.2 x hx).le) x₀_arg) ?_
  by_contra! hlt_at
  obtain ⟨η, hη0, hη1, hx₀⟩ :
      ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ((1 + η) / (1 - η)) * W x₀_arg < V x₀_arg := by
    have hcont_at : ContinuousAt (fun η : ℝ ↦ ((1 + η) / (1 - η)) * W x₀_arg) 0 := by
      refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ (by norm_num))
        continuousAt_const <;> fun_prop
    have hev1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ((1 + η) / (1 - η)) * W x₀_arg < V x₀_arg :=
      nhdsWithin_le_nhds (hcont_at.eventually (gt_mem_nhds (by simpa using hlt_at)))
    obtain ⟨η, h1, h2⟩ := (hev1.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact ⟨η, h2.1, h2.2, h1⟩
  have hη_lt1 : η < 1 := by linarith
  have h1mη : 0 < 1 - η := by linarith
  let m : X → ℝ := fun z ↦ V z - ((1 + η) / (1 - η)) * W z
  have hm_cont : Continuous m := hV_cont.sub (continuous_const.mul hW_cont)
  let m₀ : ℝ := m x₀_arg; have hm₀ : 0 < m₀ := sub_pos.2 hx₀
  let succStep : X → X := fun z ↦ if hz : 0 < m z then
    (exists_local_eikonal_succ_step hℓ_cont hℓ hzero hW_sol hη0 hη_lt1 hz).choose else x₀_arg
  let limStep : ∀ α : Ordinal.{0}, Order.IsSuccLimit α → (∀ κ < α, X) → X := fun α _ rec ↦
    if hc : CauchySeq (fun s : {κ : Ordinal.{0} // κ < α} ↦ rec s.1 s.2) then
      (cauchySeq_tendsto_of_complete hc).choose else x₀_arg
  let x : Ordinal.{0} → X := fun α ↦
    SuccOrder.limitRecOn α (fun _ _ ↦ x₀_arg) (fun _ _ z ↦ succStep z) limStep
  have hx_zero : x 0 = x₀_arg := SuccOrder.limitRecOn_isMin _ _ _ isMin_bot
  have hx_succ (ξ : Ordinal.{0}) : x (Order.succ ξ) = succStep (x ξ) :=
    SuccOrder.limitRecOn_succ _ _ _ ξ
  have hx_lim (α : Ordinal.{0}) (hα : Order.IsSuccLimit α) :
      x α = limStep α hα (fun κ _ ↦ x κ) := SuccOrder.limitRecOn_of_isSuccLimit _ _ _ hα
  have hm0_eq : m (x 0) = m₀ := congrArg m hx_zero
  let Inv : Ordinal.{0} → Prop := fun α ↦
    (∀ κ ξ, κ < ξ → ξ ≤ α → m (x κ) < m (x ξ)) ∧
    (∀ κ ξ, κ ≤ ξ → ξ ≤ α → ∀ c : ℝ, 0 ≤ c → (∀ μ, κ ≤ μ → μ < ξ → c ≤ ℓ (x μ)) →
      (1 - η) * c * dist (x κ) (x ξ) ≤ W (x κ) - W (x ξ))
  have hInv : ∀ α : Ordinal.{0}, Inv α := fun α ↦ by
    refine SuccOrder.limitRecOn α ?_ ?_ ?_
    · intro a ha; rcases ha.eq_bot with rfl
      refine ⟨fun _ _ hlt hξ ↦ absurd (hlt.trans_le hξ) (not_lt_of_ge bot_le),
        fun _ _ hle hξ _ _ _ ↦ ?_⟩
      rw [le_bot_iff.1 hξ, le_bot_iff.1 (hle.trans hξ)]; simp
    · intro β _ ⟨ih2, ih3⟩
      have hmβ : 0 < m (x β) := by
        rcases eq_or_lt_of_le (zero_le : 0 ≤ β) with rfl | hpos
        exacts [hm0_eq.symm ▸ hm₀, hm₀.trans (hm0_eq ▸ ih2 0 β hpos le_rfl)]
      have hsucc_eq : x (Order.succ β) =
          (exists_local_eikonal_succ_step hℓ_cont hℓ hzero hW_sol hη0 hη_lt1 hmβ).choose := by
        rw [hx_succ β]; exact dite_eq_left hmβ
      obtain ⟨hstep_m, hstep_d⟩ := hsucc_eq ▸
        (exists_local_eikonal_succ_step hℓ_cont hℓ hzero hW_sol hη0 hη_lt1 hmβ).choose_spec
      refine ⟨fun κ ξ hlt hξ ↦ ?_, fun κ ξ hle hξ c hc hμ_ge ↦ ?_⟩
      · rcases eq_or_lt_of_le hξ with rfl | hξ_lt
        · rcases eq_or_lt_of_le (Order.lt_succ_iff.1 hlt) with rfl | hκ_lt
          exacts [hstep_m, (ih2 κ β hκ_lt le_rfl).trans hstep_m]
        · exact ih2 κ ξ hlt (Order.lt_succ_iff.1 hξ_lt)
      · rcases eq_or_lt_of_le hξ with rfl | hξ_lt
        · rcases eq_or_lt_of_le hle with rfl | hκ_lt
          · simp
          · have hκβ : κ ≤ β := Order.lt_succ_iff.1 hκ_lt
            have hd₁ := ih3 κ β hκβ le_rfl c hc
              fun μ hμ₁ hμ₂ ↦ hμ_ge μ hμ₁ (hμ₂.trans (Order.lt_succ β))
            have hd₂ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hμ_ge β hκβ (Order.lt_succ β)) h1mη.le) dist_nonneg).trans hstep_d
            linarith [mul_le_mul_of_nonneg_left (dist_triangle (x κ) (x β) (x (Order.succ β)))
              (mul_nonneg h1mη.le hc)]
        · exact ih3 κ ξ hle (Order.lt_succ_iff.1 hξ_lt) c hc hμ_ge
    · intro γ hγ ih
      have hγ_pos : 0 < γ :=
        lt_of_le_of_ne (zero_le : 0 ≤ γ) fun h0 ↦ hγ.not_isMin (h0 ▸ isMin_bot)
      let S := {κ : Ordinal.{0} // κ < γ}; have : Nonempty S := ⟨⟨0, hγ_pos⟩⟩
      have h_sub_m {κ ξ : Ordinal.{0}} (hlt : κ < ξ) (hξ : ξ < γ) := (ih ξ hξ).1 κ ξ hlt le_rfl
      have h_sub_d {κ ξ : Ordinal.{0}} (hle : κ ≤ ξ) (hξ : ξ < γ) {c : ℝ} (hc : 0 ≤ c)
          (hμ_ge : ∀ μ, κ ≤ μ → μ < ξ → c ≤ ℓ (x μ)) := (ih ξ hξ).2 κ ξ hle le_rfl c hc hμ_ge
      obtain ⟨δ, hδ_pos, hδ_ge⟩ : ∃ δ > 0, ∀ μ < γ, δ ≤ ℓ (x μ) := by
        by_contra! hno
        choose μ hμ_lt hμ_val using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
        obtain ⟨φ, _, z₀, hz₀, hz_lim⟩ := hcoerc (fun n ↦ x (μ n))
          (squeeze_zero (fun n ↦ hℓ (x (μ n))) (fun n ↦ (hμ_val n).le)
            tendsto_one_div_add_atTop_nhds_zero_nat)
        have hm_z₀ : m z₀ = 0 := by
          simp [m, V, localEikonalValue_eq_zero_of_eq_zero hℓ hz₀, hW_sol.2 z₀ hz₀]
        have hm_lim : Tendsto (fun k ↦ m (x (μ (φ k)))) atTop (𝓝 0) :=
          hm_z₀ ▸ (hm_cont.tendsto z₀).comp hz_lim
        have hm_ge (k : ℕ) : m₀ ≤ m (x (μ (φ k))) := by
          rcases eq_or_lt_of_le (zero_le : 0 ≤ μ (φ k)) with h0 | hpos
          · rw [← h0, hm0_eq]
          · exact (hm0_eq ▸ h_sub_m hpos (hμ_lt (φ k))).le
        linarith [ge_of_tendsto' hm_lim hm_ge]
      let wSeq : S → ℝ := fun s ↦ W (x s.1)
      have hw_anti : Antitone wSeq := fun s t hst ↦ by
        have := h_sub_d hst t.2 le_rfl fun _ _ _ ↦ hℓ _; dsimp [wSeq]; linarith
      have hw_cauchy :=
        (tendsto_atTop_ciInf hw_anti ⟨0, fun _ ⟨s, hs⟩ ↦ hs ▸ hW_nonneg (x s.1)⟩).cauchySeq
      have hc_pos : 0 < (1 - η) * δ := mul_pos h1mη hδ_pos
      have hx_cauchy : CauchySeq (fun s : S ↦ x s.1) := Metric.cauchySeq_iff.2 fun ε' hε' ↦ by
        obtain ⟨N, hN⟩ :=
          Metric.cauchySeq_iff.1 hw_cauchy (((1 - η) * δ) * ε') (mul_pos hc_pos hε')
        refine ⟨N, fun s hs t ht ↦ lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ (hN s hs t ht))
          hc_pos.le⟩
        rw [Real.dist_eq]; rcases le_total s t with hst | hts
        · exact (h_sub_d hst t.2 hδ_pos.le fun μ _ hμt ↦ hδ_ge μ (hμt.trans t.2)).trans
            (le_abs_self (wSeq s - wSeq t))
        · rw [dist_comm]; exact (h_sub_d hts s.2 hδ_pos.le fun μ _ hμs ↦
            hδ_ge μ (hμs.trans s.2)).trans (by linarith [neg_le_abs (wSeq s - wSeq t)])
      have hxγ_eq : x γ = (cauchySeq_tendsto_of_complete hx_cauchy).choose := by
        rw [hx_lim γ hγ]; exact dite_eq_left hx_cauchy
      have hx_tendsto : Tendsto (fun s : S ↦ x s.1) atTop (𝓝 (x γ)) :=
        hxγ_eq ▸ (cauchySeq_tendsto_of_complete hx_cauchy).choose_spec
      have hlim_m {κ : Ordinal.{0}} (hκ : κ < γ) : m (x κ) < m (x γ) := by
        have hsucc_lt : Order.succ κ < γ := hγ.succ_lt hκ
        exact (h_sub_m (Order.lt_succ κ) hsucc_lt).trans_le
          (ge_of_tendsto ((hm_cont.tendsto (x γ)).comp hx_tendsto)
            (eventually_atTop.2 ⟨⟨Order.succ κ, hsucc_lt⟩, fun t ht ↦ by
              rcases eq_or_lt_of_le ht with rfl | hlt; exacts [le_rfl, (h_sub_m hlt t.2).le]⟩))
      have hlim_d {κ : Ordinal.{0}} (hκ : κ < γ) {c : ℝ} (hc : 0 ≤ c)
          (hμ_ge : ∀ μ, κ ≤ μ → μ < γ → c ≤ ℓ (x μ)) :
          (1 - η) * c * dist (x κ) (x γ) ≤ W (x κ) - W (x γ) :=
        le_of_tendsto_of_tendsto
          ((((continuous_const (y := x κ)).dist continuous_id).tendsto (x γ) |>.comp
            hx_tendsto).const_mul _)
          (tendsto_const_nhds.sub ((hW_cont.tendsto (x γ)).comp hx_tendsto))
          (eventually_atTop.2 ⟨⟨κ, hκ⟩, fun t ht ↦
            h_sub_d ht t.2 hc fun μ hμ₁ hμ₂ ↦ hμ_ge μ hμ₁ (hμ₂.trans t.2)⟩)
      refine ⟨fun κ ξ hlt hξ ↦ ?_, fun κ ξ hle hξ c hc hμ_ge ↦ ?_⟩
      · rcases eq_or_lt_of_le hξ with rfl | hξ_lt; exacts [hlim_m hlt, h_sub_m hlt hξ_lt]
      · rcases eq_or_lt_of_le hξ with rfl | hξ_lt
        · rcases eq_or_lt_of_le hle with rfl | hlt; exacts [by simp, hlim_d hlt hc hμ_ge]
        · exact h_sub_d hle hξ_lt hc hμ_ge
  exact not_strictMono_ordinal_real (fun α ↦ m (x α)) fun α β hlt ↦ (hInv β).1 α β hlt le_rfl
/-- On a compact length space with continuous nonnegative `ℓ` and `{z | ℓ z = 0}` nonempty,
`localEikonalValue ℓ` is the unique continuous solution of `IsLocalEikonalSolution ℓ`. -/
theorem existsUnique_continuous_isLocalEikonalSolution_compact
    [CompactSpace X] [TauCeti.IsLengthSpace X] {ℓ : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) :
    ∃! W : X → ℝ, Continuous W ∧ IsLocalEikonalSolution ℓ W := by
  refine ⟨localEikonalValue ℓ, ⟨continuous_localEikonalValue hℓ_cont hℓ hzero,
    isLocalEikonalSolution_localEikonalValue hℓ_cont hℓ hzero⟩, fun W ⟨hW_cont, hW_sol⟩ ↦ ?_⟩
  have : Nonempty X := ⟨hzero.choose⟩
  obtain ⟨xMin, _, hxMin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hW_cont.continuousOn
  have hℓ_min : ℓ xMin = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 ((hW_sol.1 xMin).symm.trans
    (IsLocalMin.descendingSlope_eq_zero (Eventually.of_forall fun y ↦
      EReal.coe_le_coe_iff.2 (hxMin (mem_univ y)))))) (hℓ xMin)
  exact eq_localEikonalValue_of_continuous_isLocalEikonalSolution hℓ_cont hℓ hzero hW_cont
    (fun x ↦ hW_sol.2 xMin hℓ_min ▸ hxMin (mem_univ x)) hW_sol fun z hz ↦ by
      obtain ⟨w, _, φ, hφ, hw⟩ := isCompact_univ.tendsto_subseq fun n ↦ mem_univ (z n)
      exact ⟨φ, hφ, w, tendsto_nhds_unique ((hℓ_cont.tendsto w).comp hw)
        (hz.comp hφ.tendsto_atTop), hw⟩
end LocalUniqueness
end Papers.arxiv_2410_00530
