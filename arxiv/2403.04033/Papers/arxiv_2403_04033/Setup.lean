module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.Defs
public import PaperLib.Probability.Decision.OnlineRegret.SequentialRademacher
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.Martingale.Concentration
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Problem Setup, Link-Loss Regression Reduction, and Non-Constructive Oracle Existence

This module formalizes the setup results and Appendix A proofs for Karthik Sridharan and Seung Won
Wilson Yoo, *"Online Learning with Unknown Constraints"* (`arXiv:2403.04033v1`), proved under
standard Lean axioms:

1. Strongly convex link potentials on `[-1, 1]`, the bridge from `StrongConvexOn` and
   `HasDerivWithinAt`, concrete quadratic and logistic witnesses, and the associated link losses.
2. High-probability reduction from cumulative link-loss regret to cumulative squared prediction
   error against `fStar` via exponential supermartingale concentration (`freedmanProcess`).
3. Non-constructive existence of causal constrained-set online learning oracles achieving regret
   at most twice the sequential Rademacher complexity on compact Hausdorff Borel action spaces and
   on finite action spaces.
4. Action-context characterizations of `ε`-dependence and the strict-threshold eluder dimension,
   together with a joint non-vacuous witness on `Fin 2`.

## Main declarations

- `Papers.arxiv_2403_04033.IsStronglyConvexLink`,
  `Papers.arxiv_2403_04033.isStronglyConvexLink_of_strongConvexOn`,
  `Papers.arxiv_2403_04033.strongConvexOn_quadratic`,
  `Papers.arxiv_2403_04033.isStronglyConvexLink_quadratic`,
  `Papers.arxiv_2403_04033.strongConvexOn_logistic`,
  `Papers.arxiv_2403_04033.isStronglyConvexLink_logistic`,
  `Papers.arxiv_2403_04033.logisticLink_mem_Icc`: strongly convex link potentials on `[-1, 1]`,
  derivative bridge, and quadratic/logistic witnesses.
- `Papers.arxiv_2403_04033.generalLinkLoss`, `Papers.arxiv_2403_04033.linkLoss`,
  `Papers.arxiv_2403_04033.SatisfiesGeneralLinkRegretOracle`,
  `Papers.arxiv_2403_04033.SatisfiesLinkRegretOracle`: link losses and cumulative link-loss
  regret oracle predicates.
- `Papers.arxiv_2403_04033.satisfiesOnlineRegressionOracle_of_generalLinkRegret`,
  `Papers.arxiv_2403_04033.satisfiesOnlineRegressionOracle_of_linkRegret`: high-probability
  conversion of link-loss regret into squared-error bounds against `fStar`.
- `Papers.arxiv_2403_04033.causalActionDist`,
  `Papers.arxiv_2403_04033.exists_onlineLearningOracle_le_two_mul_sequentialRademacher`,
  `Papers.arxiv_2403_04033.exists_onlineLearningOracle_fintype_le_two_mul_sequentialRademacher`:
  causal online learning strategies achieving twice the sequential Rademacher complexity.
- `Papers.arxiv_2403_04033.isEpsDependent_actionContext_iff`,
  `Papers.arxiv_2403_04033.eluderDim_actionContext_eq_strict`,
  `Papers.arxiv_2403_04033.exists_nontrivial_setup_witness_fin2`: action-context eluder
  dimension characterizations and concrete joint witness on `Fin 2`.

## Source correspondence

- `sec_setup.tex` (`\label{sec:setup}`, Section 3, signal examples at line 51, Proposition
  `\label{prop:su:nonconstructive_existence}`, and eluder dimension definition at lines 87-92).
- `sec_appendix.tex` (Appendix A, strongly convex link and loss definitions at lines 3-15,
  Assumption `\label{as:ap:oraclesqregretversion}`, Lemma `\label{lem:ap:regrettosquareloss}`, and
  restated proof of `\label{prop:su:nonconstructive_existence}` at lines 34-58).

## Formalization Notes

None. (In `sec_appendix.tex` line 6 there is a trailing typographic `s`, and in line 19
`\tilde{\ell}(\hat{z}_t - z_t)` is a typographic shorthand for the two-argument loss
`\tilde{\ell}(\hat{z}_t, z_t)` introduced immediately above in line 13.)
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory

/-! ### Strongly Convex Link Potentials and Link Losses -/

/-- A potential `Φ : ℝ → ℝ` with link derivative `φ : ℝ → ℝ` is `lam`-strongly convex on `[-1, 1]`
when `lam / 2 * (z' - z) ^ 2 ≤ Φ z' - Φ z + φ z * (z - z')` for all `z, z' ∈ Set.Icc (-1 : ℝ) 1`.
-/
def IsStronglyConvexLink (Φ φ : ℝ → ℝ) (lam : ℝ) : Prop :=
  ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
    lam / 2 * (z' - z) ^ 2 ≤ Φ z' - Φ z + φ z * (z - z')

/-- Definitional expansion of `IsStronglyConvexLink`. -/
theorem isStronglyConvexLink_def (Φ φ : ℝ → ℝ) (lam : ℝ) :
    IsStronglyConvexLink Φ φ lam =
      (∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
        lam / 2 * (z' - z) ^ 2 ≤ Φ z' - Φ z + φ z * (z - z')) := by rfl

/-- Characterization of `IsStronglyConvexLink`. -/
@[simp]
theorem isStronglyConvexLink_iff {Φ φ : ℝ → ℝ} {lam : ℝ} :
    IsStronglyConvexLink Φ φ lam ↔
      ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
        lam / 2 * (z' - z) ^ 2 ≤ Φ z' - Φ z + φ z * (z - z') := by rfl

/-- If `Φ` is a `lam`-strongly convex link potential with `0 ≤ lam`, its link function `φ` is
monotone on `Set.Icc (-1 : ℝ) 1`. -/
theorem IsStronglyConvexLink.monotoneOn {Φ φ : ℝ → ℝ} {lam : ℝ}
    (h : IsStronglyConvexLink Φ φ lam) (hlam : 0 ≤ lam) :
    MonotoneOn φ (Set.Icc (-1 : ℝ) 1) := by
  intro z hz z' hz' hzz'
  rcases eq_or_lt_of_le hzz' with rfl | hlt
  · exact le_rfl
  · have h1 := h z hz z' hz'
    have h2 := h z' hz' z hz
    have hsum : lam * (z' - z) ^ 2 ≤ (φ z' - φ z) * (z' - z) := by linarith
    have hnn : 0 ≤ (φ z' - φ z) * (z' - z) :=
      (mul_nonneg hlam (sq_nonneg (z' - z))).trans hsum
    have hpos : 0 < z' - z := sub_pos.mpr hlt
    have hsub : 0 ≤ φ z' - φ z := nonneg_of_mul_nonneg_left hnn hpos
    linarith

/-- Any function `Φ : ℝ → ℝ` that is `StrongConvexOn` `Set.Icc (-1 : ℝ) 1` with modulus `lam` and
admits within-interval derivative `φ z` at every `z ∈ Set.Icc (-1 : ℝ) 1` satisfies
`IsStronglyConvexLink Φ φ lam`. -/
theorem isStronglyConvexLink_of_strongConvexOn {Φ φ : ℝ → ℝ} {lam : ℝ}
    (hΦ : StrongConvexOn (Set.Icc (-1 : ℝ) 1) lam Φ)
    (hφ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt Φ (φ z) (Set.Icc (-1 : ℝ) 1) z) :
    IsStronglyConvexLink Φ φ lam := by
  rw [isStronglyConvexLink_def]
  have hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun x ↦ Φ x - lam / 2 * x ^ 2) := by
    have hc := strongConvexOn_iff_convex.mp hΦ
    convert hc using 2 with x
    rw [Real.norm_eq_abs, sq_abs]
  intro z hz z' hz'
  have hderiv : HasDerivWithinAt (fun x ↦ Φ x - lam / 2 * x ^ 2) (φ z - lam * z)
      (Set.Icc (-1 : ℝ) 1) z := by
    have hsq : HasDerivWithinAt (fun x : ℝ ↦ lam / 2 * x ^ 2) (lam * z)
        (Set.Icc (-1 : ℝ) 1) z := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
      have hp' : HasDerivAt (fun x : ℝ ↦ lam / 2 * x ^ 2) (lam / 2 * ((2 : ℕ) * z ^ (2 - 1))) z :=
        hp.const_mul (lam / 2)
      convert hp'.hasDerivWithinAt using 1
      ring
    exact (hφ z hz).sub hsq
  rcases lt_trichotomy z z' with hlt | rfl | hgt
  · have hsl := hconv.le_slope_of_hasDerivWithinAt hz hz' hlt hderiv
    rw [slope_def_field] at hsl
    have hpos : 0 < z' - z := sub_pos.mpr hlt
    have hmul : (φ z - lam * z) * (z' - z) ≤
        (Φ z' - lam / 2 * z' ^ 2) - (Φ z - lam / 2 * z ^ 2) :=
      (le_div_iff₀ hpos).mp hsl
    linarith
  · norm_num
  · have hsl := hconv.slope_le_of_hasDerivWithinAt hz' hz hgt hderiv
    rw [slope_def_field] at hsl
    have hpos : 0 < z - z' := sub_pos.mpr hgt
    have hmul : (Φ z - lam / 2 * z ^ 2) - (Φ z' - lam / 2 * z' ^ 2) ≤
        (φ z - lam * z) * (z - z') :=
      (div_le_iff₀ hpos).mp hsl
    linarith

/-- The quadratic potential `z ↦ z ^ 2 / 2` is `1`-strongly convex on `Set.Icc (-1 : ℝ) 1`. -/
theorem strongConvexOn_quadratic :
    StrongConvexOn (Set.Icc (-1 : ℝ) 1) 1 (fun z : ℝ ↦ z ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : ℝ ↦ x ^ 2 / 2 - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  exact convexOn_const 0 (convex_Icc (-1) 1)

/-- The quadratic potential `z ↦ z ^ 2 / 2` with identity link `id` is `1`-strongly convex on
`[-1, 1]`. -/
theorem isStronglyConvexLink_quadratic :
    IsStronglyConvexLink (fun z : ℝ ↦ z ^ 2 / 2) id 1 := by
  refine isStronglyConvexLink_of_strongConvexOn strongConvexOn_quadratic fun z _ ↦ ?_
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (((2 : ℕ) * z ^ (2 - 1)) / 2) z :=
    (hasDerivAt_pow 2 z).div_const 2
  convert hp.hasDerivWithinAt using 1
  simp

private lemma logisticModulus_pos : 0 < Real.exp 1 / (1 + Real.exp 1) ^ 2 := by
  positivity

/-- The logistic link `z ↦ exp z / (1 + exp z)` takes values in `Set.Icc (0 : ℝ) 1` everywhere. -/
theorem logisticLink_mem_Icc (z : ℝ) :
    Real.exp z / (1 + Real.exp z) ∈ Set.Icc (0 : ℝ) 1 := by
  have hexp : 0 < Real.exp z := Real.exp_pos z
  have hden : 0 < 1 + Real.exp z := by linarith
  refine ⟨div_nonneg hexp.le hden.le, (div_le_one hden).mpr (by linarith)⟩

private lemma hasDerivAt_logisticPotential (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp x))
      (Real.exp z / (1 + Real.exp z)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp z) z := by
    simpa using (Real.hasDerivAt_exp z).const_add 1
  have hne : 1 + Real.exp z ≠ 0 := ne_of_gt (by linarith [Real.exp_pos z])
  exact h1.log hne

private lemma hasDerivAt_logisticLink (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp x / (1 + Real.exp x))
      (Real.exp z / (1 + Real.exp z) ^ 2) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp z) z := by
    simpa using (Real.hasDerivAt_exp z).const_add 1
  have hne : 1 + Real.exp z ≠ 0 := ne_of_gt (by linarith [Real.exp_pos z])
  convert (Real.hasDerivAt_exp z).div h1 hne using 1
  ring

/-- The logistic potential `z ↦ log (1 + exp z)` is `StrongConvexOn` `Set.Icc (-1 : ℝ) 1` with
modulus `exp 1 / (1 + Real.exp 1) ^ 2`. -/
theorem strongConvexOn_logistic :
    StrongConvexOn (Set.Icc (-1 : ℝ) 1) (Real.exp 1 / (1 + Real.exp 1) ^ 2)
      (fun z : ℝ ↦ Real.log (1 + Real.exp z)) := by
  let lam : ℝ := Real.exp 1 / (1 + Real.exp 1) ^ 2
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : ℝ ↦ Real.log (1 + Real.exp x) - lam / 2 * ‖x‖ ^ 2) =
      fun x : ℝ ↦ Real.log (1 + Real.exp x) - lam / 2 * x ^ 2 := by
    ext x
    rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (1 + Real.exp x) - lam / 2 * x ^ 2)
      (Set.Icc (-1 : ℝ) 1) := by
    refine Continuous.continuousOn ?_
    refine (Continuous.log (continuous_const.add Real.continuous_exp) ?_).sub
      (continuous_const.mul (continuous_pow 2))
    intro x
    change 1 + Real.exp x ≠ 0
    exact ne_of_gt (by linarith [Real.exp_pos x])
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (-1) 1) hcont
    (f' := fun x ↦ Real.exp x / (1 + Real.exp x) - lam * x)
    (f'' := fun x ↦ Real.exp x / (1 + Real.exp x) ^ 2 - lam) ?_ ?_ ?_
  · intro x _
    have hsq : HasDerivAt (fun y : ℝ ↦ lam / 2 * y ^ 2) (lam * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (lam / 2)) using 1
      ring
    exact ((hasDerivAt_logisticPotential x).sub hsq).hasDerivWithinAt
  · intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ lam * y) lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    exact ((hasDerivAt_logisticLink x).sub hlin).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hle1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.2.le
    have hge1 : 1 ≤ Real.exp x * Real.exp 1 := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (x + 1) := Real.exp_le_exp.mpr (by linarith [hx.1])
        _ = Real.exp x * Real.exp 1 := Real.exp_add x 1
    have hnum : 0 ≤ Real.exp x * (1 + Real.exp 1) ^ 2 - Real.exp 1 * (1 + Real.exp x) ^ 2 := by
      have hfac : Real.exp x * (1 + Real.exp 1) ^ 2 - Real.exp 1 * (1 + Real.exp x) ^ 2 =
          (Real.exp 1 - Real.exp x) * (Real.exp x * Real.exp 1 - 1) := by ring
      rw [hfac]
      exact mul_nonneg (sub_nonneg.mpr hle1) (sub_nonneg.mpr hge1)
    have hdenx : 0 < (1 + Real.exp x) ^ 2 := by positivity
    have hden1 : 0 < (1 + Real.exp 1) ^ 2 := by positivity
    have hdiv : lam ≤ Real.exp x / (1 + Real.exp x) ^ 2 := by
      dsimp only [lam]
      rw [div_le_div_iff₀ hden1 hdenx]
      linarith
    linarith

/-- The logistic potential `z ↦ log (1 + exp z)` with sigmoid link `z ↦ exp z / (1 + exp z)`
satisfies `IsStronglyConvexLink` on `[-1, 1]` with modulus `exp 1 / (1 + exp 1) ^ 2`. -/
theorem isStronglyConvexLink_logistic :
    IsStronglyConvexLink (fun z : ℝ ↦ Real.log (1 + Real.exp z))
      (fun z : ℝ ↦ Real.exp z / (1 + Real.exp z))
      (Real.exp 1 / (1 + Real.exp 1) ^ 2) :=
  isStronglyConvexLink_of_strongConvexOn strongConvexOn_logistic
    fun z _ ↦ (hasDerivAt_logisticPotential z).hasDerivWithinAt

/-- General link loss `Φ z - z * w` pairing prediction `z` with signal outcome `w`. -/
def generalLinkLoss (Φ : ℝ → ℝ) (z w : ℝ) : ℝ :=
  Φ z - z * w

/-- Definitional expansion of `generalLinkLoss`. -/
theorem generalLinkLoss_def (Φ : ℝ → ℝ) :
    generalLinkLoss Φ = fun z w ↦ Φ z - z * w := by rfl

/-- Evaluation of `generalLinkLoss`. -/
@[simp]
theorem generalLinkLoss_apply (Φ : ℝ → ℝ) (z w : ℝ) :
    generalLinkLoss Φ z w = Φ z - z * w := by rfl

/-- Rescaled `[-1, 1]`-label link loss `Φ z - z * (y + 1) / 2` associated with a strongly convex
link potential `Φ`. -/
noncomputable def linkLoss (Φ : ℝ → ℝ) (z y : ℝ) : ℝ :=
  Φ z - z * (y + 1) / 2

/-- Definitional expansion of `linkLoss`. -/
theorem linkLoss_def (Φ : ℝ → ℝ) :
    linkLoss Φ = fun z y ↦ Φ z - z * (y + 1) / 2 := by rfl

/-- Evaluation of `linkLoss`. -/
@[simp]
theorem linkLoss_apply (Φ : ℝ → ℝ) (z y : ℝ) :
    linkLoss Φ z y = Φ z - z * (y + 1) / 2 := by rfl

/-- `linkLoss Φ z y` coincides with `generalLinkLoss Φ z ((y + 1) / 2)`. -/
theorem linkLoss_eq_generalLinkLoss (Φ : ℝ → ℝ) (z y : ℝ) :
    linkLoss Φ z y = generalLinkLoss Φ z ((y + 1) / 2) := by
  simp [mul_div_assoc]

/-- Cumulative general-link-loss regret oracle guarantee over function class `G`. -/
def SatisfiesGeneralLinkRegretOracle {Ω A X : Type*} (Φ : ℝ → ℝ) (G : Set (A × X → ℝ))
    (T : ℕ) (a : ℕ → Ω → A) (x : ℕ → Ω → X) (zHat w : ℕ → Ω → ℝ) (regPhi : ℝ) : Prop :=
  ∀ ω, (∑ t ∈ Finset.range T, generalLinkLoss Φ (zHat t ω) (w t ω)) -
    sInf ((fun f : A × X → ℝ ↦
      ∑ t ∈ Finset.range T, generalLinkLoss Φ (f (a t ω, x t ω)) (w t ω)) '' G) ≤ regPhi

/-- Definitional expansion of `SatisfiesGeneralLinkRegretOracle`. -/
theorem satisfiesGeneralLinkRegretOracle_def {Ω A X : Type*} (Φ : ℝ → ℝ) (G : Set (A × X → ℝ))
    (T : ℕ) (a : ℕ → Ω → A) (x : ℕ → Ω → X) (zHat w : ℕ → Ω → ℝ) (regPhi : ℝ) :
    SatisfiesGeneralLinkRegretOracle Φ G T a x zHat w regPhi =
      (∀ ω, (∑ t ∈ Finset.range T, generalLinkLoss Φ (zHat t ω) (w t ω)) -
        sInf ((fun f : A × X → ℝ ↦
          ∑ t ∈ Finset.range T, generalLinkLoss Φ (f (a t ω, x t ω)) (w t ω)) '' G) ≤ regPhi) := by
  rfl

/-- Characterization of `SatisfiesGeneralLinkRegretOracle`. -/
@[simp]
theorem satisfiesGeneralLinkRegretOracle_iff {Ω A X : Type*} {Φ : ℝ → ℝ} {G : Set (A × X → ℝ)}
    {T : ℕ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat w : ℕ → Ω → ℝ} {regPhi : ℝ} :
    SatisfiesGeneralLinkRegretOracle Φ G T a x zHat w regPhi ↔
      ∀ ω, (∑ t ∈ Finset.range T, generalLinkLoss Φ (zHat t ω) (w t ω)) -
        sInf ((fun f : A × X → ℝ ↦
          ∑ t ∈ Finset.range T, generalLinkLoss Φ (f (a t ω, x t ω)) (w t ω)) '' G) ≤ regPhi := by
  rfl

/-- Cumulative `linkLoss` regret oracle guarantee over function class `G`. -/
def SatisfiesLinkRegretOracle {Ω A X : Type*} (Φ : ℝ → ℝ) (G : Set (A × X → ℝ))
    (T : ℕ) (a : ℕ → Ω → A) (x : ℕ → Ω → X) (zHat zObs : ℕ → Ω → ℝ) (regPhi : ℝ) : Prop :=
  ∀ ω, (∑ t ∈ Finset.range T, linkLoss Φ (zHat t ω) (zObs t ω)) -
    sInf ((fun f : A × X → ℝ ↦
      ∑ t ∈ Finset.range T, linkLoss Φ (f (a t ω, x t ω)) (zObs t ω)) '' G) ≤ regPhi

/-- Definitional expansion of `SatisfiesLinkRegretOracle`. -/
theorem satisfiesLinkRegretOracle_def {Ω A X : Type*} (Φ : ℝ → ℝ) (G : Set (A × X → ℝ))
    (T : ℕ) (a : ℕ → Ω → A) (x : ℕ → Ω → X) (zHat zObs : ℕ → Ω → ℝ) (regPhi : ℝ) :
    SatisfiesLinkRegretOracle Φ G T a x zHat zObs regPhi =
      (∀ ω, (∑ t ∈ Finset.range T, linkLoss Φ (zHat t ω) (zObs t ω)) -
        sInf ((fun f : A × X → ℝ ↦
          ∑ t ∈ Finset.range T, linkLoss Φ (f (a t ω, x t ω)) (zObs t ω)) '' G) ≤ regPhi) := by
  rfl

/-- Characterization of `SatisfiesLinkRegretOracle`. -/
@[simp]
theorem satisfiesLinkRegretOracle_iff {Ω A X : Type*} {Φ : ℝ → ℝ} {G : Set (A × X → ℝ)}
    {T : ℕ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat zObs : ℕ → Ω → ℝ} {regPhi : ℝ} :
    SatisfiesLinkRegretOracle Φ G T a x zHat zObs regPhi ↔
      ∀ ω, (∑ t ∈ Finset.range T, linkLoss Φ (zHat t ω) (zObs t ω)) -
        sInf ((fun f : A × X → ℝ ↦
          ∑ t ∈ Finset.range T, linkLoss Φ (f (a t ω, x t ω)) (zObs t ω)) '' G) ≤ regPhi := by
  rfl

/-- `SatisfiesLinkRegretOracle` for `zObs` is equivalent to `SatisfiesGeneralLinkRegretOracle` for
the rescaled outcome `(zObs + 1) / 2`. -/
theorem satisfiesLinkRegretOracle_iff_generalLinkLoss {Ω A X : Type*} {Φ : ℝ → ℝ}
    {G : Set (A × X → ℝ)} {T : ℕ} {a : ℕ → Ω → A} {x : ℕ → Ω → X}
    {zHat zObs : ℕ → Ω → ℝ} {regPhi : ℝ} :
    SatisfiesLinkRegretOracle Φ G T a x zHat zObs regPhi ↔
      SatisfiesGeneralLinkRegretOracle Φ G T a x zHat
        (fun t ω ↦ (zObs t ω + 1) / 2) regPhi := by
  simp only [satisfiesLinkRegretOracle_iff, satisfiesGeneralLinkRegretOracle_iff,
    linkLoss_eq_generalLinkLoss]

/-! ### High-Probability Conversion from Link Regret to Squared Prediction Error -/

private lemma measurable_comp_link_of_mem_Icc {Ω : Type*} {m : MeasurableSpace Ω}
    {Φ φ : ℝ → ℝ} {lam : ℝ} (hlink : IsStronglyConvexLink Φ φ lam) (hlam : 0 ≤ lam)
    {g : Ω → ℝ} (hg_meas : Measurable[m] g) (hg_bdd : ∀ ω, g ω ∈ Set.Icc (-1 : ℝ) 1) :
    Measurable[m] (fun ω ↦ φ (g ω)) := by
  let clamp : ℝ → ℝ := fun u ↦ max (-1) (min 1 u)
  have hclamp_mono : Monotone clamp :=
    fun u v huv ↦ max_le_max_left (-1) (min_le_min_left 1 huv)
  have hclamp_mem : ∀ u, clamp u ∈ Set.Icc (-1 : ℝ) 1 :=
    fun u ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left 1 u)⟩
  have hφ_mono : Monotone (fun u ↦ φ (clamp u)) :=
    fun u v huv ↦ (hlink.monotoneOn hlam) (hclamp_mem u) (hclamp_mem v) (hclamp_mono huv)
  have heq : (fun ω ↦ φ (g ω)) = (fun u ↦ φ (clamp u)) ∘ g := by
    ext ω
    have hb := hg_bdd ω
    dsimp only [Function.comp_apply, clamp]
    rw [min_eq_right hb.2, max_eq_right hb.1]
  rw [heq]
  exact hφ_mono.measurable.comp hg_meas

private lemma bddBelow_generalLinkLoss_sum {Ω A X : Type*} {Φ φ : ℝ → ℝ} {lam : ℝ}
    {G : Set (A × X → ℝ)} (hlink : IsStronglyConvexLink Φ φ lam) (hlam : 0 ≤ lam)
    (hG_bdd : ∀ f ∈ G, ∀ p, f p ∈ Set.Icc (-1 : ℝ) 1)
    (T : ℕ) (a : ℕ → Ω → A) (x : ℕ → Ω → X) (w : ℕ → Ω → ℝ) (ω : Ω) :
    BddBelow ((fun f : A × X → ℝ ↦
      ∑ t ∈ Finset.range T, generalLinkLoss Φ (f (a t ω, x t ω)) (w t ω)) '' G) := by
  refine ⟨∑ t ∈ Finset.range T, (Φ 0 - |φ 0| - |w t ω|), ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hz : f (a t ω, x t ω) ∈ Set.Icc (-1 : ℝ) 1 := hG_bdd f hf (a t ω, x t ω)
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsc := hlink 0 h0 (f (a t ω, x t ω)) hz
  have hnn : 0 ≤ lam / 2 * (f (a t ω, x t ω) - 0) ^ 2 :=
    mul_nonneg (div_nonneg hlam (by norm_num)) (sq_nonneg _)
  have habs_z : |f (a t ω, x t ω)| ≤ 1 := abs_le.mpr hz
  have hφ_lb : -|φ 0| ≤ φ 0 * f (a t ω, x t ω) := by
    have hmul : |φ 0 * f (a t ω, x t ω)| ≤ |φ 0| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) habs_z
    exact (abs_le.mp hmul).1
  have hw_ub : f (a t ω, x t ω) * w t ω ≤ |w t ω| := by
    have hmul : |f (a t ω, x t ω) * w t ω| ≤ |w t ω| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) habs_z
    exact (abs_le.mp hmul).2
  simp only [generalLinkLoss_apply]
  linarith

private lemma bregman_sum_le_martingale_sum {Ω A X : Type*} {Φ φ : ℝ → ℝ} {lam : ℝ}
    {G : Set (A × X → ℝ)} {fStar : A × X → ℝ} {T : ℕ} {regPhi : ℝ}
    {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat w : ℕ → Ω → ℝ}
    (hlink : IsStronglyConvexLink Φ φ lam) (hlam : 0 ≤ lam) (hfStar : fStar ∈ G)
    (hG_bdd : ∀ f ∈ G, ∀ p, f p ∈ Set.Icc (-1 : ℝ) 1)
    (hzHat_bdd : ∀ t < T, ∀ ω, zHat t ω ∈ Set.Icc (-1 : ℝ) 1)
    (horacle : SatisfiesGeneralLinkRegretOracle Φ G T a x zHat w regPhi) (ω : Ω) :
    lam / 2 * (∑ t ∈ Finset.range T, (zHat t ω - fStar (a t ω, x t ω)) ^ 2) - regPhi ≤
      ∑ t ∈ Finset.range T,
        (zHat t ω - fStar (a t ω, x t ω)) * (w t ω - φ (fStar (a t ω, x t ω))) := by
  have hinf_le : sInf ((fun f : A × X → ℝ ↦
      ∑ t ∈ Finset.range T, generalLinkLoss Φ (f (a t ω, x t ω)) (w t ω)) '' G) ≤
      ∑ t ∈ Finset.range T, generalLinkLoss Φ (fStar (a t ω, x t ω)) (w t ω) :=
    csInf_le (bddBelow_generalLinkLoss_sum hlink hlam hG_bdd T a x w ω) ⟨fStar, hfStar, rfl⟩
  have hreg : ∑ t ∈ Finset.range T,
      (generalLinkLoss Φ (zHat t ω) (w t ω) -
        generalLinkLoss Φ (fStar (a t ω, x t ω)) (w t ω)) ≤ regPhi := by
    rw [Finset.sum_sub_distrib]
    linarith [horacle ω]
  have hpw : ∀ t ∈ Finset.range T,
      lam / 2 * (zHat t ω - fStar (a t ω, x t ω)) ^ 2 ≤
        (generalLinkLoss Φ (zHat t ω) (w t ω) -
          generalLinkLoss Φ (fStar (a t ω, x t ω)) (w t ω)) +
          (zHat t ω - fStar (a t ω, x t ω)) * (w t ω - φ (fStar (a t ω, x t ω))) := by
    intro t ht
    have hlt : t < T := Finset.mem_range.mp ht
    have hsc := hlink (fStar (a t ω, x t ω)) (hG_bdd fStar hfStar _)
      (zHat t ω) (hzHat_bdd t hlt ω)
    simp only [generalLinkLoss_apply]
    linarith
  have hsum := Finset.sum_le_sum hpw
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  linarith

private lemma freedman_tilt_properties {lam : ℝ} (hlam : 0 < lam) :
    let θ := lam / (4 + 6 * lam)
    0 < θ ∧ θ * 4 < 3 ∧ freedmanCumulant 4 θ ≤ lam / 4 * θ := by
  intro θ
  have hden : 0 < 4 + 6 * lam := by positivity
  have hθ : 0 < θ := div_pos hlam hden
  have hθ4 : θ * 4 < 3 := by
    dsimp only [θ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    linarith
  refine ⟨hθ, hθ4, ?_⟩
  rw [freedmanCumulant_def]
  have hden2 : 0 < 2 * (1 - θ * 4 / 3) := by linarith
  rw [div_le_iff₀ hden2]
  have hdiff : lam / 4 * θ * (2 * (1 - θ * 4 / 3)) - θ ^ 2 =
      lam ^ 2 * (3 + 7 * lam) / (3 * (4 + 6 * lam) ^ 2) := by
    dsimp only [θ]
    field_simp [hden.ne']
    ring
  have hnn : 0 ≤ lam ^ 2 * (3 + 7 * lam) / (3 * (4 + 6 * lam) ^ 2) := by positivity
  linarith

private lemma log_inv_lt_log_four_mul_log {T : ℕ} {δ : ℝ} (hT : 3 ≤ T)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.log (δ⁻¹) ∧ Real.log (δ⁻¹) < Real.log (4 * δ⁻¹ * Real.log T) := by
  have hinv_gt : 1 < δ⁻¹ := one_lt_inv_iff₀.mpr ⟨hδ.1, hδ.2⟩
  have hlog_pos : 0 < Real.log (δ⁻¹) := Real.log_pos hinv_gt
  have hT_real : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog3 : 1 - (3 : ℝ)⁻¹ ≤ Real.log 3 := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hlogT : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT_real
  have h4logT : 1 < 4 * Real.log T := by linarith
  have hδinv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ.1
  have hmul_lt : δ⁻¹ < 4 * δ⁻¹ * Real.log T := by nlinarith
  exact ⟨hlog_pos, Real.log_lt_log hδinv_pos hmul_lt⟩

private def linkSignalMartingale {Ω : Type*} (T : ℕ) (Δ w μSig : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ℝ :=
  ∑ k ∈ Finset.range n, if k < T then Δ k ω * (w k ω - μSig k ω) else 0

private lemma supermartingale_linkSignalMartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {T : ℕ} {Bφ : ℝ} (hBφ : 0 ≤ Bφ)
    {Δ w μSig : ℕ → Ω → ℝ}
    (hΔ_meas : ∀ t < T, Measurable[ℱ t] (Δ t))
    (hμ_meas : ∀ t < T, Measurable[ℱ t] (μSig t))
    (hw_meas : ∀ t < T, Measurable[ℱ (t + 1)] (w t))
    (hΔ_abs : ∀ t < T, ∀ ω, |Δ t ω| ≤ 2)
    (hμ_abs : ∀ t ω, |μSig t ω| ≤ Bφ)
    (hw_bdd : ∀ t < T, ∀ ω, w t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hcond : ∀ t < T, P[w t | ℱ t] =ᵐ[P] μSig t) :
    let M := linkSignalMartingale T Δ w μSig
    Supermartingale M ℱ P ∧ M 0 =ᵐ[P] 0 ∧ (∀ n, MemLp (M n) 2 P) ∧
      (∀ k, ∀ᵐ ω ∂P, M (k + 1) ω - M k ω ≤ 4) := by
  intro M
  let D : ℕ → Ω → ℝ := fun t ω ↦ if t < T then Δ t ω * (w t ω - μSig t ω) else 0
  have hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k) := fun k ↦ by
    by_cases hk : k < T
    · have hm : Measurable[ℱ (k + 1)] (D k) := by
        have heq : D k = fun ω ↦ Δ k ω * (w k ω - μSig k ω) := by ext ω; simp [D, hk]
        rw [heq]
        exact ((hΔ_meas k hk).mono (ℱ.mono (Nat.le_succ k)) le_rfl).mul
          ((hw_meas k hk).sub ((hμ_meas k hk).mono (ℱ.mono (Nat.le_succ k)) le_rfl))
      exact hm.stronglyMeasurable
    · have heq : D k = 0 := by ext ω; simp [D, hk]
      rw [heq]
      exact stronglyMeasurable_zero
  have hD_bdd : ∀ k ω, ‖D k ω‖ ≤ 2 * (1 + Bφ) := fun k ω ↦ by
    rw [Real.norm_eq_abs]
    by_cases hk : k < T
    · simp only [D, hk, ↓reduceIte, abs_mul]
      have hw1 : |w k ω| ≤ 1 := abs_le.mpr (hw_bdd k hk ω)
      have hsub : |w k ω - μSig k ω| ≤ 1 + Bφ :=
        (abs_sub _ _).trans (add_le_add hw1 (hμ_abs k ω))
      exact mul_le_mul (hΔ_abs k hk ω) hsub (abs_nonneg _) (by positivity)
    · simp only [D, hk, ↓reduceIte, abs_zero]
      positivity
  have hadp : StronglyAdapted ℱ M := fun n ↦ by
    induction n with
    | zero =>
      have heq : M 0 = 0 := by ext ω; simp [M, linkSignalMartingale]
      rw [heq]; exact stronglyMeasurable_zero
    | succ k ih =>
      have heq : M (k + 1) = M k + D k := by
        ext ω; simp [M, linkSignalMartingale, D, Finset.sum_range_succ]
      rw [heq]
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).add (hD_meas k)
  have hL2 : ∀ n, MemLp (M n) 2 P := fun n ↦ by
    refine MemLp.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable
      (n * (2 * (1 + Bφ))) (Filter.Eventually.of_forall fun ω ↦ ?_)
    calc ‖M n ω‖ = ‖∑ k ∈ Finset.range n, D k ω‖ := rfl
      _ ≤ ∑ k ∈ Finset.range n, ‖D k ω‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, (2 * (1 + Bφ)) := Finset.sum_le_sum fun k _ ↦ hD_bdd k ω
      _ = n * (2 * (1 + Bφ)) := by simp
  have hintM : ∀ n, Integrable (M n) P := fun n ↦ (hL2 n).integrable (by norm_num)
  have hintD : ∀ k, Integrable (D k) P := fun k ↦
    Integrable.of_bound ((hD_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (2 * (1 + Bφ)) (Filter.Eventually.of_forall (hD_bdd k))
  have hM : Supermartingale M ℱ P := by
    refine supermartingale_nat hadp hintM fun k ↦ ?_
    have hstep : M (k + 1) = M k + D k := by
      ext ω; simp [M, linkSignalMartingale, D, Finset.sum_range_succ]
    rw [hstep]
    have hadd := condExp_add (hintM k) (hintD k) (ℱ k)
    have hMk : P[M k | ℱ k] = M k :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hintM k)
    have hDk_zero : P[D k | ℱ k] =ᵐ[P] 0 := by
      by_cases hk : k < T
      · have hw_int : Integrable (w k) P :=
          Integrable.of_bound ((hw_meas k hk).mono (ℱ.le (k + 1)) le_rfl).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs]; exact abs_le.mpr (hw_bdd k hk ω))
        have hμ_int : Integrable (μSig k) P :=
          Integrable.of_bound ((hμ_meas k hk).mono (ℱ.le k) le_rfl).aestronglyMeasurable Bφ
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs]; exact hμ_abs k ω)
        have hD_eq : D k = Δ k * (w k - μSig k) := by ext ω; simp [D, hk]
        rw [hD_eq]
        have hpull : P[Δ k * (w k - μSig k) | ℱ k] =ᵐ[P] Δ k * P[w k - μSig k | ℱ k] :=
          condExp_mul_of_stronglyMeasurable_left (hΔ_meas k hk).stronglyMeasurable
            (hD_eq ▸ hintD k) (hw_int.sub hμ_int)
        have hsub := condExp_sub hw_int hμ_int (ℱ k)
        have hμ_ce : P[μSig k | ℱ k] = μSig k :=
          condExp_of_stronglyMeasurable (ℱ.le k) (hμ_meas k hk).stronglyMeasurable hμ_int
        filter_upwards [hpull, hsub, hcond k hk] with ω hp hs hc
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply] at hp hs ⊢
        rw [hp, hs, hμ_ce, hc, sub_self, mul_zero]
      · have hD_eq : D k = 0 := by ext ω; simp [D, hk]
        rw [hD_eq, condExp_zero]
    filter_upwards [hadd, hDk_zero] with ω ha hd
    simp only [Pi.add_apply, Pi.zero_apply] at ha hd ⊢
    linarith [congrFun hMk ω]
  have hM0 : M 0 =ᵐ[P] 0 := Filter.Eventually.of_forall fun ω ↦ by simp [M, linkSignalMartingale]
  have hb : ∀ k, ∀ᵐ ω ∂P, M (k + 1) ω - M k ω ≤ 4 := fun k ↦ by
    have hdiff : ∀ ω, M (k + 1) ω - M k ω = D k ω := fun ω ↦ by
      simp [M, linkSignalMartingale, D, Finset.sum_range_succ]
    by_cases hk : k < T
    · have hw_int : Integrable (w k) P :=
        Integrable.of_bound ((hw_meas k hk).mono (ℱ.le (k + 1)) le_rfl).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact abs_le.mpr (hw_bdd k hk ω))
      have hlo : P[fun _ : Ω ↦ (-1 : ℝ) | ℱ k] ≤ᵐ[P] P[w k | ℱ k] :=
        condExp_mono (integrable_const (-1)) hw_int
          (Filter.Eventually.of_forall fun ω ↦ (hw_bdd k hk ω).1)
      have hhi : P[w k | ℱ k] ≤ᵐ[P] P[fun _ : Ω ↦ (1 : ℝ) | ℱ k] :=
        condExp_mono hw_int (integrable_const 1)
          (Filter.Eventually.of_forall fun ω ↦ (hw_bdd k hk ω).2)
      rw [condExp_const (μ := P) (ℱ.le k) (-1 : ℝ)] at hlo
      rw [condExp_const (μ := P) (ℱ.le k) (1 : ℝ)] at hhi
      filter_upwards [hlo, hhi, hcond k hk] with ω h1 h2 hc
      rw [hdiff ω]
      simp only [D, hk, ↓reduceIte]
      have hμ_in : -1 ≤ μSig k ω ∧ μSig k ω ≤ 1 := ⟨by linarith, by linarith⟩
      have hw_in := hw_bdd k hk ω
      have hsub_abs : |w k ω - μSig k ω| ≤ 2 :=
        abs_le.mpr ⟨by linarith [hw_in.1, hμ_in.2], by linarith [hw_in.2, hμ_in.1]⟩
      have hprod : |Δ k ω * (w k ω - μSig k ω)| ≤ 4 := by
        rw [abs_mul]
        calc |Δ k ω| * |w k ω - μSig k ω| ≤ 2 * 2 :=
              mul_le_mul (hΔ_abs k hk ω) hsub_abs (abs_nonneg _) (by norm_num)
          _ = 4 := by norm_num
      exact (le_abs_self _).trans hprod
    · exact Filter.Eventually.of_forall fun ω ↦ by simp [hdiff ω, D, hk]
  exact ⟨hM, hM0, hL2, hb⟩

private lemma predictableQuadVariation_linkSignalMartingale_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {T : ℕ} {Bφ : ℝ} (hBφ : 0 ≤ Bφ)
    {Δ w μSig : ℕ → Ω → ℝ}
    (hΔ_meas : ∀ t < T, Measurable[ℱ t] (Δ t))
    (hμ_meas : ∀ t < T, Measurable[ℱ t] (μSig t))
    (hw_meas : ∀ t < T, Measurable[ℱ (t + 1)] (w t))
    (hΔ_abs : ∀ t < T, ∀ ω, |Δ t ω| ≤ 2)
    (hμ_abs : ∀ t ω, |μSig t ω| ≤ Bφ)
    (hw_bdd : ∀ t < T, ∀ ω, w t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hcond : ∀ t < T, P[w t | ℱ t] =ᵐ[P] μSig t) :
    ∀ᵐ ω ∂P, predictableQuadVariation (linkSignalMartingale T Δ w μSig) ℱ P T ω ≤
      ∑ t ∈ Finset.range T, Δ t ω ^ 2 := by
  let M := linkSignalMartingale T Δ w μSig
  have hqv_step : ∀ k < T,
      P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ Δ k ω ^ 2 := by
    intro k hk
    have hnorm_eq : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) =
        fun ω' ↦ Δ k ω' ^ 2 * (w k ω' - μSig k ω') ^ 2 := by
      ext ω'
      simp only [M, linkSignalMartingale, Finset.sum_range_succ, add_sub_cancel_left, hk,
        ↓reduceIte, Real.norm_eq_abs, sq_abs]
      ring
    rw [hnorm_eq]
    have hw_int : Integrable (w k) P :=
      Integrable.of_bound ((hw_meas k hk).mono (ℱ.le (k + 1)) le_rfl).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_le.mpr (hw_bdd k hk ω))
    have hsub2_bdd : ∀ ω', ‖(w k ω' - μSig k ω') ^ 2‖ ≤ (1 + Bφ) ^ 2 := fun ω' ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hw1 : |w k ω'| ≤ 1 := abs_le.mpr (hw_bdd k hk ω')
      have hsub : |w k ω' - μSig k ω'| ≤ 1 + Bφ :=
        (abs_sub _ _).trans (add_le_add hw1 (hμ_abs k ω'))
      nlinarith [sq_abs (w k ω' - μSig k ω'), abs_nonneg (w k ω' - μSig k ω')]
    have hsub2_meas : Measurable (fun ω' ↦ (w k ω' - μSig k ω') ^ 2) :=
      (((hw_meas k hk).mono (ℱ.le (k + 1)) le_rfl).sub
        ((hμ_meas k hk).mono (ℱ.le k) le_rfl)).pow_const 2
    have hsub2_int : Integrable (fun ω' ↦ (w k ω' - μSig k ω') ^ 2) P :=
      Integrable.of_bound hsub2_meas.aestronglyMeasurable ((1 + Bφ) ^ 2)
        (Filter.Eventually.of_forall hsub2_bdd)
    have hprod_int : Integrable (fun ω' ↦ Δ k ω' ^ 2 * (w k ω' - μSig k ω') ^ 2) P := by
      have hm : Measurable (fun ω' ↦ Δ k ω' ^ 2 * (w k ω' - μSig k ω') ^ 2) :=
        (((hΔ_meas k hk).mono (ℱ.le k) le_rfl).pow_const 2).mul hsub2_meas
      refine Integrable.of_bound hm.aestronglyMeasurable (4 * (1 + Bφ) ^ 2)
        (Filter.Eventually.of_forall fun ω' ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hΔ2 : Δ k ω' ^ 2 ≤ 4 := by
        nlinarith [sq_abs (Δ k ω'), hΔ_abs k hk ω', abs_nonneg (Δ k ω')]
      have hs2 := hsub2_bdd ω'
      rw [Real.norm_of_nonneg (sq_nonneg _)] at hs2
      exact mul_le_mul hΔ2 hs2 (sq_nonneg _) (by norm_num)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (f := fun ω' ↦ Δ k ω' ^ 2) (g := fun ω' ↦ (w k ω' - μSig k ω') ^ 2)
      ((hΔ_meas k hk).pow_const 2).stronglyMeasurable hprod_int hsub2_int
    let f1 : Ω → ℝ := fun _ ↦ 1
    let f2 : Ω → ℝ := fun ω' ↦ (-2 * μSig k ω') * w k ω'
    let f3 : Ω → ℝ := fun ω' ↦ μSig k ω' ^ 2
    let U : Ω → ℝ := (f1 + f2) + f3
    have hμw_int : Integrable f2 P := by
      have hm : Measurable f2 :=
        ((measurable_const.mul ((hμ_meas k hk).mono (ℱ.le k) le_rfl)).mul
          ((hw_meas k hk).mono (ℱ.le (k + 1)) le_rfl))
      refine Integrable.of_bound hm.aestronglyMeasurable (2 * Bφ)
        (Filter.Eventually.of_forall fun ω' ↦ ?_)
      dsimp only [f2]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hw1 : |w k ω'| ≤ 1 := abs_le.mpr (hw_bdd k hk ω')
      calc 2 * |μSig k ω'| * |w k ω'| ≤ 2 * Bφ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hμ_abs k ω') (by norm_num)) hw1
              (abs_nonneg _) (by positivity)
        _ = 2 * Bφ := mul_one _
    have hμ2_int : Integrable f3 P := by
      refine Integrable.of_bound
        (((hμ_meas k hk).mono (ℱ.le k) le_rfl).pow_const 2).aestronglyMeasurable (Bφ ^ 2)
        (Filter.Eventually.of_forall fun ω' ↦ ?_)
      dsimp only [f3]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs (μSig k ω'), hμ_abs k ω', abs_nonneg (μSig k ω')]
    have hU_int : Integrable U P := ((integrable_const 1).add hμw_int).add hμ2_int
    have hpw_U : (fun ω' ↦ (w k ω' - μSig k ω') ^ 2) ≤ᵐ[P] U :=
      Filter.Eventually.of_forall fun ω' ↦ by
        have hw1 : |w k ω'| ≤ 1 := abs_le.mpr (hw_bdd k hk ω')
        have hw2 : w k ω' ^ 2 ≤ 1 := by nlinarith [sq_abs (w k ω'), abs_nonneg (w k ω')]
        simp only [U, f1, f2, f3, Pi.add_apply]
        nlinarith
    have hce_mono : P[fun ω' ↦ (w k ω' - μSig k ω') ^ 2 | ℱ k] ≤ᵐ[P] P[U | ℱ k] :=
      condExp_mono hsub2_int hU_int hpw_U
    have hce_U1 := condExp_add ((integrable_const 1).add hμw_int) hμ2_int (ℱ k)
    have hce_U2 := condExp_add (integrable_const (1 : ℝ)) hμw_int (ℱ k)
    have hce_c1 : P[f1 | ℱ k] = f1 := condExp_const (ℱ.le k) 1
    have hce_μ2 : P[f3 | ℱ k] = f3 :=
      condExp_of_stronglyMeasurable (ℱ.le k)
        ((hμ_meas k hk).pow_const 2).stronglyMeasurable hμ2_int
    have hce_pull2 := condExp_mul_of_stronglyMeasurable_left
      (f := fun ω' ↦ -2 * μSig k ω') (g := w k)
      (measurable_const.mul (hμ_meas k hk)).stronglyMeasurable hμw_int hw_int
    filter_upwards [hpull, hce_mono, hce_U1, hce_U2, hce_pull2, hcond k hk] with
      ω hp hm1 hu1 hu2 hp2 hc
    have hU_val : P[U | ℱ k] ω = 1 - μSig k ω ^ 2 := by
      have ha1 : P[U | ℱ k] ω = P[f1 + f2 | ℱ k] ω + P[f3 | ℱ k] ω := hu1
      have ha2 : P[f1 + f2 | ℱ k] ω = P[f1 | ℱ k] ω + P[f2 | ℱ k] ω := hu2
      rw [ha1, ha2, hce_c1, hce_μ2]
      change 1 + P[(fun ω' ↦ -2 * μSig k ω') * w k | ℱ k] ω + μSig k ω ^ 2 = 1 - μSig k ω ^ 2
      simp only [Pi.mul_apply] at hp2
      rw [hp2, hc]
      ring
    simp only [Pi.mul_apply] at hp
    change P[(fun ω' ↦ Δ k ω' ^ 2) * fun ω' ↦ (w k ω' - μSig k ω') ^ 2 | ℱ k] ω ≤ Δ k ω ^ 2
    rw [hp]
    have hvar_le : P[fun ω' ↦ (w k ω' - μSig k ω') ^ 2 | ℱ k] ω ≤ 1 := by
      linarith [hm1, hU_val, sq_nonneg (μSig k ω)]
    nlinarith [sq_nonneg (Δ k ω)]
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range T,
      P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ Δ k ω ^ 2 := by
    rw [Filter.eventually_all_finset]
    intro k hk
    exact hqv_step k (Finset.mem_range.mp hk)
  filter_upwards [hall] with ω hω
  rw [predictableQuadVariation_def]
  exact Finset.sum_le_sum hω

/-- **High-probability conversion from general-link regret to squared error against `fStar`**:
if `Φ` is `lam`-strongly convex on `[-1, 1]` with link `φ`, `fStar ∈ G` with `G` valued in
`[-1, 1]`, the signal `w t` is valued in `[-1, 1]` with conditional expectation
`φ (fStar (a t ω, x t ω))` given `ℱ t`, and `zHat` satisfies `SatisfiesGeneralLinkRegretOracle`
with bound `regPhi`, then for every `T ≥ 3` and `δ ∈ (0, 1)`, `zHat` satisfies
`SatisfiesOnlineRegressionOracle` with bound
`(4 / lam) * regPhi + (16 + 24 * lam) / lam ^ 2 * log (4 * δ⁻¹ * log T)`. -/
theorem satisfiesOnlineRegressionOracle_of_generalLinkRegret
    {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Φ φ : ℝ → ℝ} {lam : ℝ} {G : Set (A × X → ℝ)} {fStar : A × X → ℝ}
    {T : ℕ} {δ regPhi : ℝ}
    {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat w : ℕ → Ω → ℝ}
    (hlam : 0 < lam) (hlink : IsStronglyConvexLink Φ φ lam)
    (hfStar : fStar ∈ G) (hG_bdd : ∀ f ∈ G, ∀ p, f p ∈ Set.Icc (-1 : ℝ) 1)
    (hzStar_meas : ∀ t < T, Measurable[ℱ t] (fun ω ↦ fStar (a t ω, x t ω)))
    (hzHat_meas : ∀ t < T, Measurable[ℱ t] (zHat t))
    (hw_meas : ∀ t < T, Measurable[ℱ (t + 1)] (w t))
    (hzHat_bdd : ∀ t < T, ∀ ω, zHat t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hw_bdd : ∀ t < T, ∀ ω, w t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hcond : ∀ t < T, P[w t | ℱ t] =ᵐ[P] fun ω ↦ φ (fStar (a t ω, x t ω)))
    (horacle : SatisfiesGeneralLinkRegretOracle Φ G T a x zHat w regPhi)
    (hT : 3 ≤ T) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    SatisfiesOnlineRegressionOracle P fStar T δ a x zHat
      (4 / lam * regPhi + (16 + 24 * lam) / lam ^ 2 * Real.log (4 * δ⁻¹ * Real.log T)) := by
  let zStar : ℕ → Ω → ℝ := fun t ω ↦ fStar (a t ω, x t ω)
  let Δ : ℕ → Ω → ℝ := fun t ω ↦ zHat t ω - zStar t ω
  let μSig : ℕ → Ω → ℝ := fun t ω ↦ φ (zStar t ω)
  let M : ℕ → Ω → ℝ := linkSignalMartingale T Δ w μSig
  have hzStar_bdd : ∀ t ω, zStar t ω ∈ Set.Icc (-1 : ℝ) 1 :=
    fun t ω ↦ hG_bdd fStar hfStar (a t ω, x t ω)
  have hμ_meas : ∀ t < T, Measurable[ℱ t] (μSig t) := fun t ht ↦
    measurable_comp_link_of_mem_Icc hlink hlam.le (hzStar_meas t ht) (hzStar_bdd t)
  have hΔ_meas : ∀ t < T, Measurable[ℱ t] (Δ t) := fun t ht ↦
    (hzHat_meas t ht).sub (hzStar_meas t ht)
  have hΔ_abs : ∀ t < T, ∀ ω, |Δ t ω| ≤ 2 := fun t ht ω ↦ by
    have h1 := hzHat_bdd t ht ω
    have h2 := hzStar_bdd t ω
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  let Bφ : ℝ := max |φ (-1)| |φ 1|
  have hBφ_nn : 0 ≤ Bφ := (abs_nonneg _).trans (le_max_left _ _)
  have hμ_abs : ∀ t ω, |μSig t ω| ≤ Bφ := fun t ω ↦ by
    have hm := hlink.monotoneOn hlam.le
    have hlow : φ (-1) ≤ μSig t ω :=
      hm ⟨le_rfl, by norm_num⟩ (hzStar_bdd t ω) (hzStar_bdd t ω).1
    have hhigh : μSig t ω ≤ φ 1 :=
      hm (hzStar_bdd t ω) ⟨by norm_num, le_rfl⟩ (hzStar_bdd t ω).2
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_abs_le (φ (-1)), le_max_left |φ (-1)| |φ 1|]
    · linarith [le_abs_self (φ 1), le_max_right |φ (-1)| |φ 1|]
  obtain ⟨hM, hM0, hL2, hb⟩ := supermartingale_linkSignalMartingale P ℱ hBφ_nn hΔ_meas hμ_meas
    hw_meas hΔ_abs hμ_abs hw_bdd hcond
  have hqv_le := predictableQuadVariation_linkSignalMartingale_le P ℱ hBφ_nn hΔ_meas hμ_meas
    hw_meas hΔ_abs hμ_abs hw_bdd hcond
  let θ : ℝ := lam / (4 + 6 * lam)
  obtain ⟨hθ, hθ4, hψ⟩ := freedman_tilt_properties hlam
  obtain ⟨_hlog_pos, hlog_lt⟩ := log_inv_lt_log_four_mul_log hT hδ
  let C : ℝ := 4 / lam * regPhi + (16 + 24 * lam) / lam ^ 2 * Real.log (4 * δ⁻¹ * Real.log T)
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, Δ t ω ^ 2
  let E : Set Ω := {ω | S ω ≤ C}
  have hS_meas : Measurable S := by
    refine Finset.measurable_sum (Finset.range T) fun t ht ↦ ?_
    exact ((hΔ_meas t (Finset.mem_range.mp ht)).mono (ℱ.le t) le_rfl).pow_const 2
  have hE_meas : MeasurableSet E := measurableSet_le hS_meas measurable_const
  let Z : Ω → ℝ := freedmanProcess M ℱ P 4 θ T
  have hZ_sm : Supermartingale (freedmanProcess M ℱ P 4 θ) ℱ P :=
    hM.freedmanProcess hM0 hL2 (by norm_num) hb hθ.le hθ4
  have hZ_int : Integrable Z P := hZ_sm.integrable T
  have hZ_meas : Measurable Z := ((hZ_sm.stronglyMeasurable T).mono (ℱ.le T)).measurable
  let B : Set Ω := {ω | δ⁻¹ ≤ Z ω}
  have hB_meas : MeasurableSet B := measurableSet_le measurable_const hZ_meas
  have hPB : P.real B ≤ δ := by
    have hind_le : B.indicator (fun _ : Ω ↦ δ⁻¹) ≤ Z := fun ω ↦ by
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω]; exact hω
      · rw [Set.indicator_of_notMem hω]; exact freedmanProcess_nonneg M ℱ P 4 θ T ω
    have hind_int : Integrable (B.indicator (fun _ : Ω ↦ δ⁻¹)) P :=
      (integrable_const δ⁻¹).indicator hB_meas
    have hint_le : ∫ ω, B.indicator (fun _ : Ω ↦ δ⁻¹) ω ∂P ≤ 1 :=
      (integral_mono hind_int hZ_int hind_le).trans
        (hM.integral_freedmanProcess_le_one hM0 hL2 (by norm_num) hb hθ.le hθ4 T)
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul] at hint_le
    have hpos : 0 < δ := hδ.1
    calc P.real B = (P.real B * δ⁻¹) * δ := by field_simp [hpos.ne']
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hint_le hpos.le
      _ = δ := one_mul δ
  let Vok : Set Ω := {ω | predictableQuadVariation M ℱ P T ω ≤ S ω}
  have hVok_null : P Vokᶜ = 0 := ae_iff.mp hqv_le
  have hsub_B : Eᶜ ∩ Vok ⊆ B := by
    intro ω ⟨hωE, hωV⟩
    have hgt : C < S ω := not_le.mp hωE
    have hbreg : lam / 2 * S ω - regPhi ≤ M T ω := by
      have hb1 := bregman_sum_le_martingale_sum hlink hlam.le hfStar hG_bdd hzHat_bdd horacle ω
      have hMT : M T ω = ∑ t ∈ Finset.range T, Δ t ω * (w t ω - μSig t ω) := by
        dsimp only [M, linkSignalMartingale]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        simp [Finset.mem_range.mp ht]
      rw [hMT]
      exact hb1
    have hS_nn : 0 ≤ S ω := Finset.sum_nonneg fun t _ ↦ sq_nonneg _
    have hψ_nn : 0 ≤ freedmanCumulant 4 θ := freedmanCumulant_nonneg hθ4
    have hcomp_le : freedmanCumulant 4 θ * predictableQuadVariation M ℱ P T ω ≤
        lam / 4 * θ * S ω :=
      (mul_le_mul_of_nonneg_left hωV hψ_nn).trans (mul_le_mul_of_nonneg_right hψ hS_nn)
    have hexp_lb : lam * θ / 4 * S ω - θ * regPhi ≤
        θ * M T ω - freedmanCumulant 4 θ * predictableQuadVariation M ℱ P T ω := by
      have h1 : θ * (lam / 2 * S ω - regPhi) ≤ θ * M T ω :=
        mul_le_mul_of_nonneg_left hbreg hθ.le
      linarith
    have hC_eq : lam * θ / 4 * C - θ * regPhi = Real.log (4 * δ⁻¹ * Real.log T) := by
      dsimp only [C, θ]
      have hden : (4 + 6 * lam) ≠ 0 := by positivity
      field_simp [hlam.ne', hden]
      ring
    have hcoef_pos : 0 < lam * θ / 4 := by positivity
    have hstrict : Real.log (δ⁻¹) <
        θ * M T ω - freedmanCumulant 4 θ * predictableQuadVariation M ℱ P T ω := by
      have hgt2 : lam * θ / 4 * C - θ * regPhi < lam * θ / 4 * S ω - θ * regPhi := by
        nlinarith
      linarith
    change δ⁻¹ ≤ freedmanProcess M ℱ P 4 θ T ω
    rw [freedmanProcess_def, ← Real.exp_log (inv_pos.mpr hδ.1)]
    exact Real.exp_le_exp.mpr hstrict.le
  have hEc_le_B : P Eᶜ ≤ P B := by
    calc P Eᶜ ≤ P (Eᶜ ∩ Vok ∪ Vokᶜ) := measure_mono fun ω hω ↦ by
          by_cases hv : ω ∈ Vok
          · exact Or.inl ⟨hω, hv⟩
          · exact Or.inr hv
      _ ≤ P (Eᶜ ∩ Vok) + P Vokᶜ := measure_union_le _ _
      _ = P (Eᶜ ∩ Vok) := by rw [hVok_null, add_zero]
      _ ≤ P B := measure_mono hsub_B
  have hEc_real : P.real Eᶜ ≤ P.real B :=
    ENNReal.toReal_mono (measure_ne_top P B) hEc_le_B
  have hcompl_sum : P.real E + P.real Eᶜ = 1 := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top P E)
      (measure_ne_top P Eᶜ), measure_add_measure_compl hE_meas, measure_univ, ENNReal.toReal_one]
  rw [satisfiesOnlineRegressionOracle_iff]
  change 1 - δ ≤ P.real E
  linarith

/-- **High-probability conversion from `linkLoss` regret to squared error against `fStar`**: when
observations `zObs t ω ∈ [-1, 1]` satisfy `P[(zObs t + 1) / 2 | ℱ t] =ᵐ[P] φ (fStar (a t, x t))`
and `zHat` satisfies `SatisfiesLinkRegretOracle` with bound `regPhi`, then for every `T ≥ 3` and
`δ ∈ (0, 1)`, `zHat` satisfies `SatisfiesOnlineRegressionOracle` with bound
`(4 / lam) * regPhi + (16 + 24 * lam) / lam ^ 2 * log (4 * δ⁻¹ * log T)`. -/
theorem satisfiesOnlineRegressionOracle_of_linkRegret
    {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Φ φ : ℝ → ℝ} {lam : ℝ} {G : Set (A × X → ℝ)} {fStar : A × X → ℝ}
    {T : ℕ} {δ regPhi : ℝ}
    {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat zObs : ℕ → Ω → ℝ}
    (hlam : 0 < lam) (hlink : IsStronglyConvexLink Φ φ lam)
    (hfStar : fStar ∈ G) (hG_bdd : ∀ f ∈ G, ∀ p, f p ∈ Set.Icc (-1 : ℝ) 1)
    (hzStar_meas : ∀ t < T, Measurable[ℱ t] (fun ω ↦ fStar (a t ω, x t ω)))
    (hzHat_meas : ∀ t < T, Measurable[ℱ t] (zHat t))
    (hzObs_meas : ∀ t < T, Measurable[ℱ (t + 1)] (zObs t))
    (hzHat_bdd : ∀ t < T, ∀ ω, zHat t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hzObs_bdd : ∀ t < T, ∀ ω, zObs t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hcond : ∀ t < T, P[fun ω ↦ (zObs t ω + 1) / 2 | ℱ t] =ᵐ[P]
      fun ω ↦ φ (fStar (a t ω, x t ω)))
    (horacle : SatisfiesLinkRegretOracle Φ G T a x zHat zObs regPhi)
    (hT : 3 ≤ T) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    SatisfiesOnlineRegressionOracle P fStar T δ a x zHat
      (4 / lam * regPhi + (16 + 24 * lam) / lam ^ 2 * Real.log (4 * δ⁻¹ * Real.log T)) := by
  refine satisfiesOnlineRegressionOracle_of_generalLinkRegret P ℱ hlam hlink hfStar hG_bdd
    hzStar_meas hzHat_meas (w := fun t ω ↦ (zObs t ω + 1) / 2) ?_ hzHat_bdd ?_ hcond
    (satisfiesLinkRegretOracle_iff_generalLinkLoss.mp horacle) hT hδ
  · intro t ht
    exact ((hzObs_meas t ht).add measurable_const).div_const 2
  · intro t ht ω
    have hz := hzObs_bdd t ht ω
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-! ### Non-Constructive Existence of Constrained-Set Online Learning Oracles -/

/-- Executes a causal online action-distribution strategy `alg` along sample-path sequences
`(A_seq, x, y)`, feeding at round `t` only the strict past `Fin t → X × Set A × Y` together with
the current context `x t ω` and constraint set `A_seq t ω`. -/
def causalActionDist {Ω A X Y : Type*} [MeasurableSpace A]
    (alg : ∀ t : ℕ, (Fin t → X × Set A × Y) → X → Set A → Measure A)
    (A_seq : ℕ → Ω → Set A) (x : ℕ → Ω → X) (y : ℕ → Ω → Y) (t : ℕ) (ω : Ω) : Measure A :=
  alg t (fun s ↦ (x s.1 ω, A_seq s.1 ω, y s.1 ω)) (x t ω) (A_seq t ω)

/-- Definitional expansion of `causalActionDist`. -/
theorem causalActionDist_def {Ω A X Y : Type*} [MeasurableSpace A]
    (alg : ∀ t : ℕ, (Fin t → X × Set A × Y) → X → Set A → Measure A)
    (A_seq : ℕ → Ω → Set A) (x : ℕ → Ω → X) (y : ℕ → Ω → Y) :
    causalActionDist alg A_seq x y =
      fun t ω ↦ alg t (fun s ↦ (x s.1 ω, A_seq s.1 ω, y s.1 ω)) (x t ω) (A_seq t ω) := by
  rfl

/-- Evaluation of `causalActionDist`. -/
@[simp]
theorem causalActionDist_apply {Ω A X Y : Type*} [MeasurableSpace A]
    (alg : ∀ t : ℕ, (Fin t → X × Set A × Y) → X → Set A → Measure A)
    (A_seq : ℕ → Ω → Set A) (x : ℕ → Ω → X) (y : ℕ → Ω → Y) (t : ℕ) (ω : Ω) :
    causalActionDist alg A_seq x y t ω =
      alg t (fun s ↦ (x s.1 ω, A_seq s.1 ω, y s.1 ω)) (x t ω) (A_seq t ω) := by
  rfl

private lemma sInf_fin_eq_sInf_range {A X Y : Type*} (ℓ : A → X → Y → ℝ) (T : ℕ)
    (A_seq : ℕ → Set A) (x : ℕ → X) (y : ℕ → Y) :
    sInf {r : ℝ | ∃ a ∈ ⋂ t : Fin T, A_seq t.1, r = ∑ t : Fin T, ℓ a (x t.1) (y t.1)} =
      sInf ((fun a ↦ ∑ t ∈ Finset.range T, ℓ a (x t) (y t)) ''
        (⋂ t ∈ Finset.range T, A_seq t)) := by
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_iInter, Finset.mem_range]
  refine ⟨fun ⟨a, ha, hr⟩ ↦ ⟨a, fun t ht ↦ ha ⟨t, ht⟩, ?_⟩,
    fun ⟨a, ha, hr⟩ ↦ ⟨a, fun t ↦ ha t.1 t.2, ?_⟩⟩
  · rw [hr, Fin.sum_univ_eq_sum_range (fun t ↦ ℓ a (x t) (y t)) T]
  · rw [← hr, Fin.sum_univ_eq_sum_range (fun t ↦ ℓ a (x t) (y t)) T]

/-- **Non-constructive existence of a constrained-set online learning oracle on compact Hausdorff
Borel spaces**: for any uniformly bounded loss `ℓ` continuous in its action argument, there exists
a causal strategy `alg` outputting regular probability measures supported on each closed nonempty
action set such that for every sequence `(A_seq, x, y)` of closed sets with nonempty intersection
over `0 ≤ t < T` and every `δ ∈ (0, 1)`, `causalActionDist alg A_seq x y` satisfies
`SatisfiesOnlineLearningOracle` with bound `2 * sequentialRademacherComplexity ℓ T`. -/
theorem exists_onlineLearningOracle_le_two_mul_sequentialRademacher
    {Ω A X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace A] [CompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] [Nonempty X] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hℓ_bdd : ∀ a x y, |ℓ a x y| ≤ B)
    (hℓ_cont : ∀ x y, Continuous fun a ↦ ℓ a x y)
    (T : ℕ) :
    ∃ alg : ∀ t : ℕ, (Fin t → X × Set A × Y) → X → Set A → Measure A,
      (∀ t < T, ∀ h x₀ S, IsClosed S → S.Nonempty → IsSupportedProbMeasure (alg t h x₀ S) S) ∧
      ∀ (A_seq : ℕ → Ω → Set A) (x : ℕ → Ω → X) (y : ℕ → Ω → Y) {δ : ℝ},
        (∀ t < T, ∀ ω, IsClosed (A_seq t ω)) →
        (∀ ω, (⋂ t ∈ Finset.range T, A_seq t ω).Nonempty) →
        δ ∈ Set.Ioo (0 : ℝ) 1 →
        SatisfiesOnlineLearningOracle P ℓ T δ A_seq x y (causalActionDist alg A_seq x y)
          (2 * ProbabilityTheory.sequentialRademacherComplexity ℓ T) := by
  classical
  obtain ⟨p₀, hp₀_supp, hp₀_reg⟩ :=
    ProbabilityTheory.exists_causal_radon_strategy_regret_le_two_mul_sequentialRademacher
      hℓ_bdd hℓ_cont T
  let alg : ∀ t : ℕ, (Fin t → X × Set A × Y) → X → Set A → Measure A :=
    fun t h x₀ S ↦
      if ht : t < T then p₀ ⟨t, ht⟩ h x₀ S else Measure.dirac (Classical.arbitrary A)
  refine ⟨alg, fun t ht h x₀ S hcl hne ↦ ?_, fun A_seq x y {δ} hAcl hAinter hδ ↦ ?_⟩
  · dsimp only [alg]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hs := hp₀_supp ⟨t, ht⟩ h x₀ S hcl hne
    exact isSupportedProbMeasure_iff.mpr ⟨hs.1, hs.2.2⟩
  · rw [satisfiesOnlineLearningOracle_iff]
    refine ⟨fun t ht ω ↦ ?_, ?_⟩
    · obtain ⟨a₀, ha₀⟩ := hAinter ω
      have hne : (A_seq t ω).Nonempty :=
        ⟨a₀, Set.mem_iInter₂.mp ha₀ t (Finset.mem_range.mpr ht)⟩
      rw [causalActionDist_apply]
      dsimp only [alg]
      rw [dite_eq_left_of_eq_true (eq_true ht)]
      have hs := hp₀_supp ⟨t, ht⟩ (fun s ↦ (x s.1 ω, A_seq s.1 ω, y s.1 ω))
        (x t ω) (A_seq t ω) (hAcl t ht ω) hne
      exact isSupportedProbMeasure_iff.mpr ⟨hs.1, hs.2.2⟩
    · have huniv : {ω : Ω |
          (∑ t ∈ Finset.range T, ∫ a, ℓ a (x t ω) (y t ω) ∂causalActionDist alg A_seq x y t ω) -
            sInf ((fun a ↦ ∑ t ∈ Finset.range T, ℓ a (x t ω) (y t ω)) ''
              (⋂ t ∈ Finset.range T, A_seq t ω)) ≤
          2 * ProbabilityTheory.sequentialRademacherComplexity ℓ T} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hinter_fin : (⋂ t : Fin T, A_seq t.1 ω).Nonempty := by
          obtain ⟨a₀, ha₀⟩ := hAinter ω
          exact ⟨a₀, Set.mem_iInter.mpr fun t ↦
            Set.mem_iInter₂.mp ha₀ t.1 (Finset.mem_range.mpr t.2)⟩
        have hreg := hp₀_reg (fun t ↦ x t.1 ω) (fun t ↦ A_seq t.1 ω) (fun t ↦ y t.1 ω)
          (fun t ↦ hAcl t.1 t.2 ω) hinter_fin
        have hsum_eq : (∑ t ∈ Finset.range T,
            ∫ a, ℓ a (x t ω) (y t ω) ∂causalActionDist alg A_seq x y t ω) =
            ∑ t : Fin T, ∫ a, ℓ a (x t.1 ω) (y t.1 ω) ∂
              p₀ t (fun s ↦ (x s.1 ω, A_seq s.1 ω, y s.1 ω)) (x t.1 ω) (A_seq t.1 ω) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [causalActionDist_apply]
          dsimp only [alg]
          rw [dite_eq_left_of_eq_true (eq_true t.2)]
        rw [hsum_eq, ← sInf_fin_eq_sInf_range (fun a x' y' ↦ ℓ a x' y') T
          (fun t ↦ A_seq t ω) (fun t ↦ x t ω) (fun t ↦ y t ω)]
        exact hreg
      rw [huniv, probReal_univ]
      linarith [hδ.1]

/-- **Non-constructive existence of a constrained-set online learning oracle on finite action
spaces**: for any finite nonempty action space `A` with measurable singletons and any uniformly
bounded loss `ℓ`, there exists a causal strategy `alg` supported on each nonempty action set such
that for every sequence `(A_seq, x, y)` with nonempty intersection over `0 ≤ t < T` and every
`δ ∈ (0, 1)`, `causalActionDist alg A_seq x y` satisfies `SatisfiesOnlineLearningOracle` with bound
`2 * sequentialRademacherComplexity ℓ T`. -/
theorem exists_onlineLearningOracle_fintype_le_two_mul_sequentialRademacher
    {Ω A X Y : Type*} [MeasurableSpace Ω]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Nonempty X] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ℓ : A → X → Y → ℝ} {B : ℝ}
    (hℓ_bdd : ∀ a x y, |ℓ a x y| ≤ B)
    (T : ℕ) :
    ∃ alg : ∀ t : ℕ, (Fin t → X × Set A × Y) → X → Set A → Measure A,
      (∀ t < T, ∀ h x₀ S, S.Nonempty → IsSupportedProbMeasure (alg t h x₀ S) S) ∧
      ∀ (A_seq : ℕ → Ω → Set A) (x : ℕ → Ω → X) (y : ℕ → Ω → Y) {δ : ℝ},
        (∀ ω, (⋂ t ∈ Finset.range T, A_seq t ω).Nonempty) →
        δ ∈ Set.Ioo (0 : ℝ) 1 →
        SatisfiesOnlineLearningOracle P ℓ T δ A_seq x y (causalActionDist alg A_seq x y)
          (2 * ProbabilityTheory.sequentialRademacherComplexity ℓ T) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨p₀, hp₀_supp, hp₀_reg⟩ :=
    ProbabilityTheory.exists_causal_pmf_strategy_regret_le_two_mul_sequentialRademacher hℓ_bdd T
  let alg : ∀ t : ℕ, (Fin t → X × Set A × Y) → X → Set A → Measure A :=
    fun t h x₀ S ↦
      if ht : t < T then (p₀ ⟨t, ht⟩ h x₀ S).toMeasure else Measure.dirac (Classical.arbitrary A)
  refine ⟨alg, fun t ht h x₀ S hne ↦ ?_, fun A_seq x y {δ} hAinter hδ ↦ ?_⟩
  · dsimp only [alg]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact isSupportedProbMeasure_toMeasure (p₀ ⟨t, ht⟩ h x₀ S) (hp₀_supp ⟨t, ht⟩ h x₀ S hne)
  · rw [satisfiesOnlineLearningOracle_iff]
    refine ⟨fun t ht ω ↦ ?_, ?_⟩
    · obtain ⟨a₀, ha₀⟩ := hAinter ω
      have hne : (A_seq t ω).Nonempty :=
        ⟨a₀, Set.mem_iInter₂.mp ha₀ t (Finset.mem_range.mpr ht)⟩
      rw [causalActionDist_apply]
      dsimp only [alg]
      rw [dite_eq_left_of_eq_true (eq_true ht)]
      exact isSupportedProbMeasure_toMeasure _ (hp₀_supp ⟨t, ht⟩ _ (x t ω) (A_seq t ω) hne)
    · have huniv : {ω : Ω |
          (∑ t ∈ Finset.range T, ∫ a, ℓ a (x t ω) (y t ω) ∂causalActionDist alg A_seq x y t ω) -
            sInf ((fun a ↦ ∑ t ∈ Finset.range T, ℓ a (x t ω) (y t ω)) ''
              (⋂ t ∈ Finset.range T, A_seq t ω)) ≤
          2 * ProbabilityTheory.sequentialRademacherComplexity ℓ T} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hinter_fin : (⋂ t : Fin T, A_seq t.1 ω).Nonempty := by
          obtain ⟨a₀, ha₀⟩ := hAinter ω
          exact ⟨a₀, Set.mem_iInter.mpr fun t ↦
            Set.mem_iInter₂.mp ha₀ t.1 (Finset.mem_range.mpr t.2)⟩
        have hreg := hp₀_reg (fun t ↦ x t.1 ω) (fun t ↦ A_seq t.1 ω) (fun t ↦ y t.1 ω) hinter_fin
        have hsum_eq : (∑ t ∈ Finset.range T,
            ∫ a, ℓ a (x t ω) (y t ω) ∂causalActionDist alg A_seq x y t ω) =
            ∑ t : Fin T, ∑ a : A,
              (p₀ t (fun s ↦ (x s.1 ω, A_seq s.1 ω, y s.1 ω)) (x t.1 ω) (A_seq t.1 ω) a).toReal *
                ℓ a (x t.1 ω) (y t.1 ω) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [causalActionDist_apply]
          dsimp only [alg]
          rw [dite_eq_left_of_eq_true (eq_true t.2), PMF.integral_eq_sum]
          simp only [smul_eq_mul]
        rw [hsum_eq, ← sInf_fin_eq_sInf_range (fun a x' y' ↦ ℓ a x' y') T
          (fun t ↦ A_seq t ω) (fun t ↦ x t ω) (fun t ↦ y t ω)]
        exact hreg
      rw [huniv, probReal_univ]
      linarith [hδ.1]

/-! ### Action-Context Eluder Dimension Characterizations and Non-Vacuous Joint Witness -/

/-- Action-context characterization of `ProbabilityTheory.IsEpsDependent`: an action-context pair
`(a, x) ∈ A × X` is `ε`-dependent on `(aSeq i, xSeq i)_{i : Fin t}` with respect to
`F : Set (A × X → ℝ)` if and only if every `f, f' ∈ F` with empirical root-sum-of-squares
difference at most `ε` satisfies `f (a, x) - f' (a, x) ≤ ε`. -/
theorem isEpsDependent_actionContext_iff {A X : Type*} (F : Set (A × X → ℝ)) (ε : ℝ)
    (a : A) (x : X) {t : ℕ} (aSeq : Fin t → A) (xSeq : Fin t → X) :
    ProbabilityTheory.IsEpsDependent F ε (a, x) (List.ofFn fun i : Fin t ↦ (aSeq i, xSeq i)) ↔
      ∀ f ∈ F, ∀ f' ∈ F,
        Real.sqrt (∑ i : Fin t, (f (aSeq i, xSeq i) - f' (aSeq i, xSeq i)) ^ 2) ≤ ε →
          f (a, x) - f' (a, x) ≤ ε := by
  rw [ProbabilityTheory.isEpsDependent_def]
  simp [List.sum_ofFn]

/-- Action-context strict-threshold characterization of `ProbabilityTheory.eluderDim`: the eluder
dimension `eluderDim F ε` equals the supremum length `m` of action-context sequences `(aSeq, xSeq)`
that are `ε'`-independent with respect to `F` at some strict threshold `ε' > ε`. -/
theorem eluderDim_actionContext_eq_strict {A X : Type*} (F : Set (A × X → ℝ)) (ε : ℝ) :
    ProbabilityTheory.eluderDim F ε =
      ⨆ (m : ℕ)
        (_ : ∃ ε' > ε, ∃ (aSeq : Fin m → A) (xSeq : Fin m → X),
          ProbabilityTheory.IsEpsIndependentSeq F ε' (fun i ↦ (aSeq i, xSeq i))),
        (m : ℕ∞) := by
  rw [ProbabilityTheory.eluderDim_eq_strict]
  congr 1 with m
  have heq : (∃ ε' > ε, ∃ seq : Fin m → A × X, ProbabilityTheory.IsEpsIndependentSeq F ε' seq) ↔
      (∃ ε' > ε, ∃ (aSeq : Fin m → A) (xSeq : Fin m → X),
        ProbabilityTheory.IsEpsIndependentSeq F ε' (fun i ↦ (aSeq i, xSeq i))) := by
    refine exists_congr fun ε' ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun ⟨seq, hseq⟩ ↦ ⟨fun i ↦ (seq i).1, fun i ↦ (seq i).2, hseq⟩,
      fun ⟨aSeq, xSeq, hseq⟩ ↦ ⟨fun i ↦ (aSeq i, xSeq i), hseq⟩⟩
  simp_rw [heq]

/-- Concrete non-vacuous joint witness on `Fin 2`: constructs a two-element function class
`G : Set (Fin 2 × Fin 2 → ℝ)` with positive eluder dimension, a fair-coin probability space on
`Bool` with a genuinely random `±1` logistic observation process, and a non-constant `[0, 1]`-valued
loss on `Fin 2` simultaneously instantiating both the logistic `linkLoss` regression reduction
(`satisfiesOnlineRegressionOracle_of_linkRegret`) and the causal online learning oracle existence
theorem (`exists_onlineLearningOracle_fintype_le_two_mul_sequentialRademacher`) at `T = 3` and
`δ = 1 / 2`. -/
theorem exists_nontrivial_setup_witness_fin2 :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (G : Set (Fin 2 × Fin 2 → ℝ)) (fStar : Fin 2 × Fin 2 → ℝ)
      (a : ℕ → Bool → Fin 2) (x : ℕ → Bool → Fin 2) (y : ℕ → Bool → Fin 2)
      (A_seq : ℕ → Bool → Set (Fin 2)) (zHat zObs : ℕ → Bool → ℝ)
      (ℓ : Fin 2 → Fin 2 → Fin 2 → ℝ) (regPhi : ℝ)
      (alg : ∀ t : ℕ, (Fin t → Fin 2 × Set (Fin 2) × Fin 2) → Fin 2 → Set (Fin 2) →
        Measure (Fin 2)),
      IsProbabilityMeasure P ∧
      G.Nontrivial ∧
      0 < ProbabilityTheory.eluderDim G (1 / 4) ∧
      zObs 0 true ≠ zObs 0 false ∧
      (∀ t < 3, P[fun ω ↦ (zObs t ω + 1) / 2 | ℱ t] =ᵐ[P]
        fun ω ↦ Real.exp (fStar (a t ω, x t ω)) / (1 + Real.exp (fStar (a t ω, x t ω)))) ∧
      SatisfiesLinkRegretOracle (fun z ↦ Real.log (1 + Real.exp z)) G 3 a x zHat zObs regPhi ∧
      SatisfiesOnlineRegressionOracle P fStar 3 (1 / 2) a x zHat
        (4 / (Real.exp 1 / (1 + Real.exp 1) ^ 2) * regPhi +
          (16 + 24 * (Real.exp 1 / (1 + Real.exp 1) ^ 2)) /
            (Real.exp 1 / (1 + Real.exp 1) ^ 2) ^ 2 *
            Real.log (4 * (1 / 2 : ℝ)⁻¹ * Real.log (3 : ℕ))) ∧
      SatisfiesOnlineLearningOracle P ℓ 3 (1 / 2) A_seq x y (causalActionDist alg A_seq x y)
        (2 * ProbabilityTheory.sequentialRademacherComplexity ℓ 3) := by
  have hcoin_sum : ∑ _b : Bool, ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let pCoin : PMF Bool := PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) hcoin_sum
  let P : Measure Bool := pCoin.toMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only
        split_ifs with hi hj
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun n ↦ by
        split_ifs
        · exact bot_le
        · exact le_rfl }
  let g₀ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then -1 / 2 else 0
  let fStar : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
  let G : Set (Fin 2 × Fin 2 → ℝ) := {g₀, fStar}
  let a : ℕ → Bool → Fin 2 := fun _ _ ↦ 0
  let x : ℕ → Bool → Fin 2 := fun _ _ ↦ 0
  let y : ℕ → Bool → Fin 2 := fun t _ ↦ if t = 0 then 1 else 0
  let A_seq : ℕ → Bool → Set (Fin 2) := fun t _ ↦ if t = 0 then Set.univ else {0}
  let zHat : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let zObs : ℕ → Bool → ℝ := fun t ω ↦ if t = 0 then (if ω then 1 else -1) else 0
  let ℓ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun act _ out ↦ if act = out then 0 else 1
  let Φ : ℝ → ℝ := fun z ↦ Real.log (1 + Real.exp z)
  let φ : ℝ → ℝ := fun z ↦ Real.exp z / (1 + Real.exp z)
  let regPhi : ℝ := 3 * (Real.log 2 + 1)
  have hℓ_bdd : ∀ act ctx out, |ℓ act ctx out| ≤ (1 : ℝ) := fun act _ out ↦ by
    dsimp only [ℓ]; split_ifs <;> norm_num
  obtain ⟨alg, _, halg_ol⟩ :=
    exists_onlineLearningOracle_fintype_le_two_mul_sequentialRademacher P hℓ_bdd 3
  have hG_bdd : ∀ f ∈ G, ∀ p, f p ∈ Set.Icc (-1 : ℝ) 1 := by
    intro f hf p
    rcases hf with rfl | rfl
    · dsimp only [g₀]; split_ifs <;> constructor <;> norm_num
    · dsimp only [fStar]; constructor <;> norm_num
  have horacle : SatisfiesLinkRegretOracle Φ G 3 a x zHat zObs regPhi := by
    rw [satisfiesLinkRegretOracle_iff]
    intro ω
    have hsum_zHat : ∑ t ∈ Finset.range 3, linkLoss Φ (zHat t ω) (zObs t ω) =
        3 * Real.log 2 := by
      simp [zHat, Φ]
      norm_num
    have hinf_ge : -3 ≤ sInf ((fun f : Fin 2 × Fin 2 → ℝ ↦
        ∑ t ∈ Finset.range 3, linkLoss Φ (f (a t ω, x t ω)) (zObs t ω)) '' G) := by
      refine le_csInf ⟨_, fStar, Or.inr rfl, rfl⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      have hterm : ∀ t ∈ Finset.range 3,
          (-1 : ℝ) ≤ linkLoss Φ (f (a t ω, x t ω)) (zObs t ω) := by
        intro t _
        have hfp := hG_bdd f hf (a t ω, x t ω)
        have hzo : zObs t ω ∈ Set.Icc (-1 : ℝ) 1 := by
          dsimp only [zObs]; split_ifs <;> constructor <;> norm_num
        have hΦ_nn : 0 ≤ Φ (f (a t ω, x t ω)) :=
          Real.log_nonneg (by linarith [Real.exp_pos (f (a t ω, x t ω))])
        simp only [linkLoss_apply]
        nlinarith [hfp.1, hfp.2, hzo.1, hzo.2]
      calc (-3 : ℝ) = ∑ _t ∈ Finset.range 3, (-1 : ℝ) := by norm_num
        _ ≤ ∑ t ∈ Finset.range 3, linkLoss Φ (f (a t ω, x t ω)) (zObs t ω) :=
            Finset.sum_le_sum hterm
    dsimp only [regPhi]
    linarith
  have hcond : ∀ t < 3, P[fun ω ↦ (zObs t ω + 1) / 2 | ℱ t] =ᵐ[P]
      fun ω ↦ φ (fStar (a t ω, x t ω)) := by
    intro t _
    have hφ0 : ∀ ω, φ (fStar (a t ω, x t ω)) = 1 / 2 := fun ω ↦ by
      simp [φ, fStar]
      norm_num
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hbot : ℱ 0 = ⊥ := rfl
      rw [hbot, condExp_bot]
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only
      rw [hφ0 ω]
      dsimp only [P]
      rw [PMF.integral_eq_sum]
      simp [pCoin, PMF.ofFintype_apply, zObs]
    · have hne : t ≠ 0 := htpos.ne'
      have hconst : (fun ω : Bool ↦ (zObs t ω + 1) / 2) = fun _ ↦ (1 / 2 : ℝ) := by
        ext ω; simp [zObs, hne]
      rw [hconst, condExp_const (ℱ.le t)]
      exact Filter.Eventually.of_forall fun ω ↦ (hφ0 ω).symm
  refine ⟨P, ℱ, G, fStar, a, x, y, A_seq, zHat, zObs, ℓ, regPhi, alg, inferInstance, ?_, ?_, ?_,
    hcond, horacle, ?_, ?_⟩
  · refine ⟨g₀, Or.inl rfl, fStar, Or.inr rfl, ?_⟩
    intro heq
    have hval := congrFun heq (0, 0)
    simp [g₀, fStar] at hval
  · have hseq : ProbabilityTheory.IsEpsIndependentSeq G (1 / 4)
        (fun _ : Fin 1 ↦ ((0, 0) : Fin 2 × Fin 2)) := by
      rw [ProbabilityTheory.isEpsIndependentSeq_def]
      intro i
      rw [ProbabilityTheory.isEpsIndependent_iff_exists]
      refine ⟨fStar, Or.inr rfl, g₀, Or.inl rfl, ?_, ?_⟩
      · have hnil : List.ofFn (fun j : Fin i.1 ↦ ((0, 0) : Fin 2 × Fin 2)) = [] := by
          rw [List.ofFn_eq_nil_iff]
          omega
        rw [hnil]
        norm_num
      · simp [fStar, g₀]
        norm_num
    have hle := ProbabilityTheory.le_eluderDim_of_isEpsIndependentSeq
      (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4) hseq
    exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hle
  · norm_num [zObs]
  · refine satisfiesOnlineRegressionOracle_of_linkRegret P ℱ logisticModulus_pos
      isStronglyConvexLink_logistic (Or.inr rfl) hG_bdd ?_ ?_ ?_ ?_ ?_ hcond horacle (by norm_num)
      ⟨by norm_num, by norm_num⟩
    · intro t _; exact measurable_const
    · intro t _; exact measurable_const
    · intro t _
      have htop : ℱ (t + 1) = ⊤ := by change (if t + 1 = 0 then ⊥ else ⊤) = ⊤; simp
      rw [htop]
      exact measurable_of_finite (zObs (t + 1))
    · intro t _ _; dsimp only [zHat]; constructor <;> norm_num
    · intro t _ ω; dsimp only [zObs]; split_ifs <;> constructor <;> norm_num
  · refine halg_ol A_seq x y ?_ ⟨by norm_num, by norm_num⟩
    intro ω
    refine ⟨0, Set.mem_iInter₂.mpr fun t _ ↦ ?_⟩
    dsimp only [A_seq]
    split_ifs <;> simp

end Papers.arxiv_2403_04033
