module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eilyan Bitar, "Distributionally Robust
   Regret Minimization", arXiv:2412.15406, https://arxiv.org/abs/2412.15406v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15406.Defs
public import Papers.arxiv_2412_15406.StrongDuality

/-!
# Worst-Case Conditional Value-at-Risk of Regret Minimization

Formalization of Section 3 ("Worst-Case Conditional Value-at-Risk of Regret Minimization",
Eqs. 16--21, Theorem 3 `\label{thm:CVaR}`, and Remark 3) of Eilyan Bitar,
*Distributionally Robust Regret Minimization* (`arXiv:2412.15406v1`), proved 100% under standard
Lean axioms:

1. **CVaR of regret properties (Section 3, Eqs. 16--17)**:
   - Integrability of excess regret `w ↦ max (regret X x (e w) - τ) 0` and lower boundedness of the
     Rockafellar--Uryasev objective (`integrable_posPart_regret_sub`,
     `bddBelow_range_cvarObj_of_integrable`, `integral_le_cvar_of_integrable`).
   - Coincidence at confidence level `α = 0` (`cvar_zero_eq_integral_of_nonneg`,
     `cvar_zero_regret_eq_integral`): $\mathrm{CVaR}_0^P(R(x, e(w))) = \mathbb{E}_P[R(x, e(w))]$.
   - Convexity in the decision variable `x` (`convexOn_regret_left`, `convexOn_cvar_regret`,
     `convexOn_worstCaseCvarRegret`).
2. **Fenchel conjugate identity for excess regret (`dualInner_posPart_regret_eq`)**:
   explicit evaluation of `dualInner (fun z ↦ max (regret X x (e z) - τ) 0) lam w`, finite and
   equal to `max (regret X x (e w) - τ) 0` iff `supDualNormDist e X x ≤ lam`.
3. **Worst-case CVaR of regret (`worstCaseCvarRegret_eq`, Theorem 3 `thm:CVaR`,
   Eq. 18 `eq:worst_case_CVaR`)**:
   for `r ≥ 0`, nonempty compact `X`, `P₀ ∈ ℳ(W)`, `α ∈ [0, 1)`, and `x ∈ X`,
   $$\sup_{P \in \mathcal{P}} \mathrm{CVaR}_\alpha^P(R(x, e(w))) =
     \mathrm{CVaR}_\alpha^{P_0}(R(x, e(w))) + \frac{r}{1 - \alpha} \sup_{v \in \mathcal{X}}
     \|x - v\|_*.$$
4. **Problem reformulation (`eq:CVaR_problem_reform`) and Remark 3 (`α = 0`)**:
   equality of infima (`sInf_worstCaseCvarRegret_eq_sInf_cvarReducedObj`), equivalence of
   minimizers (`isMinOn_worstCaseCvarRegret_iff_isMinOn_cvarReducedObj`), reduction at `α = 0`
   (`cvarReducedObj_zero_eq`, `worstCaseCvarRegret_zero_eq`), and a concrete non-vacuity witness
   on `ℝ` (`worstCaseCvarRegret_witness_oneDim`).

## Main declarations

- `Papers.arxiv_2412_15406.integrable_posPart_regret_sub`,
  `Papers.arxiv_2412_15406.cvar_zero_regret_eq_integral`,
  `Papers.arxiv_2412_15406.convexOn_cvar_regret`,
  `Papers.arxiv_2412_15406.convexOn_worstCaseCvarRegret`.
- `Papers.arxiv_2412_15406.dualInner_posPart_regret_eq`.
- `Papers.arxiv_2412_15406.worstCaseCvarRegret`,
  `Papers.arxiv_2412_15406.cvarReducedObj`,
  `Papers.arxiv_2412_15406.worstCaseCvarRegret_eq`.
- `Papers.arxiv_2412_15406.sInf_worstCaseCvarRegret_eq_sInf_cvarReducedObj`,
  `Papers.arxiv_2412_15406.isMinOn_worstCaseCvarRegret_iff_isMinOn_cvarReducedObj`,
  `Papers.arxiv_2412_15406.cvarReducedObj_zero_eq`,
  `Papers.arxiv_2412_15406.worstCaseCvarRegret_zero_eq`,
  `Papers.arxiv_2412_15406.worstCaseCvarRegret_witness_oneDim`.

## Source correspondence

- `formulation.tex` (Section 3, Eqs. 16--17): `integrable_posPart_regret_sub`,
  `cvar_zero_regret_eq_integral`, `convexOn_cvar_regret`, `convexOn_worstCaseCvarRegret`.
- `formulation.tex` (Section 3, Theorem 3 `thm:CVaR`, Eq. 18 `eq:worst_case_CVaR`):
  `dualInner_posPart_regret_eq`, `worstCaseCvarRegret`, `worstCaseCvarRegret_eq`.
- `formulation.tex` (Section 3, Eq. 21 `eq:CVaR_problem_reform` and Remark 3):
  `cvarReducedObj`, `sInf_worstCaseCvarRegret_eq_sInf_cvarReducedObj`,
  `isMinOn_worstCaseCvarRegret_iff_isMinOn_cvarReducedObj`, `cvarReducedObj_zero_eq`,
  `worstCaseCvarRegret_zero_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_15406

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Properties of CVaR of Regret -/

section CVaRProperties

variable {n : ℕ} {W : Type*}

/-- Integrability of the excess loss `w ↦ max (Z w - τ) 0` for any `P`-integrable `Z` on a
finite measure space. -/
theorem integrable_posPart_sub [MeasurableSpace W] {P : Measure W} [IsFiniteMeasure P]
    {Z : W → ℝ} (hZ : Integrable Z P) (τ : ℝ) :
    Integrable (fun w : W ↦ max (Z w - τ) 0) P :=
  (hZ.sub (integrable_const τ)).pos_part

/-- Integrability of the excess regret `w ↦ max (regret X x (e w) - τ) 0` under any probability
measure `P` with finite first moment. -/
theorem integrable_posPart_regret_sub [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [OpensMeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (x : Fin n → ℝ) (τ : ℝ) {P : Measure W} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 1 P) :
    Integrable (fun w : W ↦ max (regret X x (e w) - τ) 0) P :=
  integrable_posPart_sub (integrable_regret e hX_ne hX_comp x hP) τ

/-- On a probability space, `∫ w, Z w ∂P ≤ τ + (1 - α)⁻¹ * ∫ w, max (Z w - τ) 0 ∂P` for every
`τ : ℝ` whenever `Z` is `P`-integrable and `α ∈ [0, 1)`. -/
theorem integral_le_cvarObj [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Z : W → ℝ} (hZ : Integrable Z P) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (τ : ℝ) :
    ∫ w, Z w ∂P ≤ τ + (1 - α)⁻¹ * ∫ w, max (Z w - τ) 0 ∂P := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have h1α_le : 1 - α ≤ 1 := sub_le_self 1 hα.1
  have hinv_ge : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1α_pos).mpr h1α_le
  have hmax_int : Integrable (fun w : W ↦ max (Z w - τ) 0) P := integrable_posPart_sub hZ τ
  have hmax_nonneg : 0 ≤ ∫ w, max (Z w - τ) 0 ∂P :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have hsub_le : ∫ w, (Z w - τ) ∂P ≤ ∫ w, max (Z w - τ) 0 ∂P :=
    integral_mono (hZ.sub (integrable_const τ)) hmax_int fun _ ↦ le_max_left _ _
  have hsub_eq : ∫ w, (Z w - τ) ∂P = (∫ w, Z w ∂P) - τ := by
    rw [integral_sub hZ (integrable_const τ), integral_const, probReal_univ, one_smul]
  have hmul : ∫ w, max (Z w - τ) 0 ∂P ≤ (1 - α)⁻¹ * ∫ w, max (Z w - τ) 0 ∂P := by
    nlinarith
  linarith

/-- Lower boundedness of the Rockafellar--Uryasev variational objective for any `P`-integrable
`Z` and `α ∈ [0, 1)`. -/
theorem bddBelow_range_cvarObj [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Z : W → ℝ} (hZ : Integrable Z P) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    BddBelow (Set.range fun τ : ℝ ↦ τ + (1 - α)⁻¹ * ∫ w, max (Z w - τ) 0 ∂P) :=
  ⟨∫ w, Z w ∂P, by rintro _ ⟨τ, rfl⟩; exact integral_le_cvarObj hZ hα τ⟩

/-- Mean lower bound `∫ w, Z w ∂P ≤ cvar P α Z` for any `P`-integrable `Z` and `α ∈ [0, 1)`. -/
theorem integral_le_cvar [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Z : W → ℝ} (hZ : Integrable Z P) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∫ w, Z w ∂P ≤ cvar P α Z := by
  rw [cvar_def]
  exact le_ciInf fun τ ↦ integral_le_cvarObj hZ hα τ

/-- At confidence level `α = 0`, `cvar P 0 Z` equals the expectation `∫ w, Z w ∂P` for any
nonnegative `P`-integrable `Z`. -/
theorem cvar_zero_eq_integral_of_nonneg [MeasurableSpace W] {P : Measure W}
    [IsProbabilityMeasure P] {Z : W → ℝ} (hZ : Integrable Z P) (hZ_nonneg : ∀ w, 0 ≤ Z w) :
    cvar P 0 Z = ∫ w, Z w ∂P := by
  refine le_antisymm ?_ (integral_le_cvar hZ ⟨le_rfl, zero_lt_one⟩)
  rw [cvar_def]
  have h0 : (0 : ℝ) + (1 - (0 : ℝ))⁻¹ * ∫ w, max (Z w - 0) 0 ∂P = ∫ w, Z w ∂P := by
    simp only [sub_zero, inv_one, one_mul, zero_add]
    congr 1
    ext w
    exact max_eq_left (hZ_nonneg w)
  exact (ciInf_le (bddBelow_range_cvarObj hZ ⟨le_rfl, zero_lt_one⟩) 0).trans_eq h0

/-- Coincidence of `cvar P 0` with expected regret at confidence level `α = 0`
(`formulation.tex`, Section 3, line 202). -/
theorem cvar_zero_regret_eq_integral [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [OpensMeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P : Measure W} (hP : P ∈ FiniteFirstMomentMeasures (W := W))
    {x : Fin n → ℝ} (hx : x ∈ X) :
    cvar P 0 (fun w ↦ regret X x (e w)) = ∫ w, regret X x (e w) ∂P := by
  rcases hP with ⟨hprob, hmom⟩
  exact cvar_zero_eq_integral_of_nonneg (integrable_regret e hX_ne hX_comp x hmom)
    fun w ↦ regret_nonneg hX_comp hx (e w)

/-- Convexity (in fact affinity) of `x ↦ regret X x w` on `Set.univ` (`formulation.tex`,
Section 3, line 197). -/
theorem convexOn_regret_left (X : Set (Fin n → ℝ)) (w : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ regret X x w) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [regret_def, dotProduct_add, dotProduct_smul, smul_eq_mul]
  set c := sInf ((fun y : Fin n → ℝ ↦ dotProduct w y) '' X)
  have heq : a * dotProduct w x₁ + b * dotProduct w x₂ - c =
      a * (dotProduct w x₁ - c) + b * (dotProduct w x₂ - c) := by
    calc a * dotProduct w x₁ + b * dotProduct w x₂ - c
        = a * dotProduct w x₁ + b * dotProduct w x₂ - (a + b) * c := by rw [hab, one_mul]
      _ = a * (dotProduct w x₁ - c) + b * (dotProduct w x₂ - c) := by ring
  exact heq.le

/-- Convexity of `x ↦ cvar P α (fun w ↦ regret X x (e w))` on any convex compact nonempty set `X`
for `α ∈ [0, 1)` (`formulation.tex`, Section 3, line 197). -/
theorem convexOn_cvar_regret [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [OpensMeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {P : Measure W} (hP : P ∈ FiniteFirstMomentMeasures (W := W))
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ConvexOn ℝ X (fun x : Fin n → ℝ ↦ cvar P α (fun w ↦ regret X x (e w))) := by
  rcases hP with ⟨hprob, hmom⟩
  refine ⟨hX_conv, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have h1α_nonneg : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
  set x := a • x₁ + b • x₂
  have hreg_le : ∀ w : W, regret X x (e w) ≤ a * regret X x₁ (e w) + b * regret X x₂ (e w) :=
    fun w ↦ (convexOn_regret_left X (e w)).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  have hstep : ∀ τ₁ τ₂ : ℝ,
      cvar P α (fun w ↦ regret X x (e w)) ≤
        a * (τ₁ + (1 - α)⁻¹ * ∫ w, max (regret X x₁ (e w) - τ₁) 0 ∂P) +
          b * (τ₂ + (1 - α)⁻¹ * ∫ w, max (regret X x₂ (e w) - τ₂) 0 ∂P) := by
    intro τ₁ τ₂
    set τ := a * τ₁ + b * τ₂
    have hpt : ∀ w : W,
        max (regret X x (e w) - τ) 0 ≤
          a * max (regret X x₁ (e w) - τ₁) 0 + b * max (regret X x₂ (e w) - τ₂) 0 := by
      intro w
      refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _)))
      have hsub :
          regret X x (e w) - τ ≤
            a * (regret X x₁ (e w) - τ₁) + b * (regret X x₂ (e w) - τ₂) := by
        have h := hreg_le w
        dsimp only [τ]
        linarith
      exact hsub.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    have hint1 := integrable_posPart_regret_sub e hX_ne hX_comp x₁ τ₁ hmom
    have hint2 := integrable_posPart_regret_sub e hX_ne hX_comp x₂ τ₂ hmom
    have hint := integrable_posPart_regret_sub e hX_ne hX_comp x τ hmom
    have hint_le : ∫ w, max (regret X x (e w) - τ) 0 ∂P ≤
        a * (∫ w, max (regret X x₁ (e w) - τ₁) 0 ∂P) +
          b * (∫ w, max (regret X x₂ (e w) - τ₂) 0 ∂P) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint1.const_mul a) (hint2.const_mul b)]
      exact integral_mono hint ((hint1.const_mul a).add (hint2.const_mul b)) hpt
    rw [cvar_def]
    refine (ciInf_le (bddBelow_range_cvarObj (integrable_regret e hX_ne hX_comp x hmom) hα)
      τ).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hint_le h1α_nonneg
    dsimp only [τ]
    linarith
  have h1 : ∀ τ₂ : ℝ,
      cvar P α (fun w ↦ regret X x (e w)) ≤
        a * cvar P α (fun w ↦ regret X x₁ (e w)) +
          b * (τ₂ + (1 - α)⁻¹ * ∫ w, max (regret X x₂ (e w) - τ₂) 0 ∂P) := by
    intro τ₂
    rcases ha.eq_or_lt with rfl | ha_pos
    · simpa using hstep 0 τ₂
    · rw [← sub_le_iff_le_add, ← div_le_iff₀' ha_pos, cvar_def]
      refine le_ciInf fun τ₁ ↦ ?_
      rw [div_le_iff₀' ha_pos, sub_le_iff_le_add]
      exact hstep τ₁ τ₂
  rcases hb.eq_or_lt with rfl | hb_pos
  · simpa using h1 0
  · simp only [smul_eq_mul]
    rw [add_comm, ← sub_le_iff_le_add, ← div_le_iff₀' hb_pos, cvar_def]
    refine le_ciInf fun τ₂ ↦ ?_
    rw [div_le_iff₀' hb_pos, sub_le_iff_le_add, add_comm]
    exact h1 τ₂

end CVaRProperties

/-! ### 2. Fenchel Conjugate Identity for Excess Regret -/

section DualInnerExcessRegret

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Evaluation of the Lagrangian dual inner supremum `dualInner` applied to the excess regret
`z ↦ max (regret X x (e z) - τ) 0` (`formulation.tex`, Section 3, proof of `thm:CVaR`). -/
theorem dualInner_posPart_regret_eq (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (x : Fin n → ℝ) (τ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (w : W) :
    dualInner (fun z : W ↦ max (regret X x (e z) - τ) 0) lam w =
      if supDualNormDist e X x ≤ lam then
        ((max (regret X x (e w) - τ) 0 : ℝ) : EReal)
      else ⊤ := by
  split_ifs with hle
  · refine le_antisymm ?_
      (coe_le_dualInner (fun z : W ↦ max (regret X x (e z) - τ) 0) lam w)
    rw [dualInner_def]
    refine iSup_le fun z ↦ EReal.coe_le_coe_iff.mpr ?_
    have hlip := (lipschitzWith_regret e hX_ne hX_comp x).dist_le_mul z w
    rw [Real.dist_eq, dist_eq_norm] at hlip
    have hreg_diff : regret X x (e z) - regret X x (e w) ≤ lam * ‖z - w‖ := by
      have h1 : regret X x (e z) - regret X x (e w) ≤ supDualNormDist e X x * ‖z - w‖ :=
        (le_abs_self _).trans hlip
      exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    have hnorm_nonneg : 0 ≤ lam * ‖z - w‖ := mul_nonneg hlam (norm_nonneg _)
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · have hsub : regret X x (e z) - τ ≤ (regret X x (e w) - τ) + lam * ‖z - w‖ := by linarith
      exact hsub.trans (add_le_add_left (le_max_left _ _) _)
    · exact add_nonneg (le_max_right _ _) hnorm_nonneg
  · push Not at hle
    obtain ⟨vStar, hvStar_mem, hvStar_eq⟩ :=
      exists_mem_dualNorm_eq_supDualNormDist e hX_ne hX_comp x
    obtain ⟨u₀, hu₀_norm, hu₀_dot⟩ := exists_norm_le_one_dotProduct_eq e (x - vStar)
    rw [hvStar_eq] at hu₀_dot
    have hgap : 0 < supDualNormDist e X x - lam := sub_pos.mpr hle
    rw [dualInner_def, eq_top_iff, top_le_iff, iSup_eq_top]
    intro b hb
    induction b using EReal.rec with
    | bot =>
      refine ⟨w, ?_⟩
      simp only [sub_self, norm_zero, mul_zero]
      exact EReal.bot_lt_coe _
    | coe r =>
      set c₀ := dotProduct (e w) (x - vStar) - τ
      let t : ℝ := max 0 ((r + 1 - c₀) / (supDualNormDist e X x - lam))
      have ht_nonneg : 0 ≤ t := le_max_left 0 _
      refine ⟨w + t • u₀, EReal.coe_lt_coe_iff.mpr ?_⟩
      have hreg_ge : dotProduct (e w) (x - vStar) + t * supDualNormDist e X x ≤
          regret X x (e (w + t • u₀)) := by
        rw [regret_eq_sSup hX_ne hX_comp]
        have hcont : Continuous (fun y : Fin n → ℝ ↦ dotProduct (e (w + t • u₀)) (x - y)) := by
          change Continuous (fun y : Fin n → ℝ ↦
            ∑ i : Fin n, e (w + t • u₀) i * (x i - y i))
          fun_prop
        have hmem := le_csSup (hX_comp.image hcont).bddAbove ⟨vStar, hvStar_mem, rfl⟩
        dsimp only at hmem
        have hlin : dotProduct (e (w + t • u₀)) (x - vStar) =
            dotProduct (e w) (x - vStar) + t * supDualNormDist e X x := by
          rw [map_add, map_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hu₀_dot]
        exact hlin.ge.trans hmem
      have hnorm_le : ‖(w + t • u₀) - w‖ ≤ t := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nonneg]
        exact (mul_le_mul_of_nonneg_left hu₀_norm ht_nonneg).trans_eq (mul_one t)
      have hlam_le : lam * ‖(w + t • u₀) - w‖ ≤ lam * t :=
        mul_le_mul_of_nonneg_left hnorm_le hlam
      have hgt : r < c₀ + t * (supDualNormDist e X x - lam) := by
        have hge : (r + 1 - c₀) / (supDualNormDist e X x - lam) ≤ t := le_max_right 0 _
        have hmul := mul_le_mul_of_nonneg_right hge hgap.le
        rw [div_mul_cancel₀ _ hgap.ne'] at hmul
        linarith
      have hmax_ge : regret X x (e (w + t • u₀)) - τ ≤ max (regret X x (e (w + t • u₀)) - τ) 0 :=
        le_max_left _ _
      dsimp only [c₀] at hgt
      linarith
    | top => exact absurd hb (lt_irrefl _)

end DualInnerExcessRegret

/-! ### 3. Theorem 3: Worst-Case CVaR of Regret (`thm:CVaR`) -/

section WorstCaseCVaRTheorem

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Worst-case Conditional Value-at-Risk of ex-post regret over the type-1 Wasserstein ambiguity
ball `wassersteinBall P₀ r` (`formulation.tex`, Section 3, Eq. 17 `eq:WCVAR_min` and
Eq. 18 `eq:worst_case_CVaR`). -/
@[expose] noncomputable def worstCaseCvarRegret [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    (P₀ : Measure W) (r α : ℝ) (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  sSup ((fun P ↦ cvar P α (fun w ↦ regret X x (e w))) '' wassersteinBall P₀ r)

/-- Unapplied definitional unfolding of `worstCaseCvarRegret`. -/
theorem worstCaseCvarRegret_def [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    (P₀ : Measure W) (r α : ℝ) (X : Set (Fin n → ℝ)) :
    worstCaseCvarRegret e P₀ r α X = fun x ↦
      sSup ((fun P ↦ cvar P α (fun w ↦ regret X x (e w))) '' wassersteinBall P₀ r) :=
  rfl

/-- Pointwise evaluation of `worstCaseCvarRegret`. -/
@[simp, grind =]
theorem worstCaseCvarRegret_apply [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    (P₀ : Measure W) (r α : ℝ) (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    worstCaseCvarRegret e P₀ r α X x =
      sSup ((fun P ↦ cvar P α (fun w ↦ regret X x (e w))) '' wassersteinBall P₀ r) :=
  rfl

/-- The reduced nominal-CVaR-plus-regularizer objective
`CVaR_α^{P₀}(R(x, e(w))) + (r / (1 - α)) * sup_{v ∈ X} ‖x - v‖_*`
(`formulation.tex`, Section 3, Eq. 21 `eq:CVaR_problem_reform`). -/
@[expose] noncomputable def cvarReducedObj [MeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (P₀ : Measure W) (r α : ℝ) (X : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  cvar P₀ α (fun w ↦ regret X x (e w)) + (r / (1 - α)) * supDualNormDist e X x

/-- Unapplied definitional unfolding of `cvarReducedObj`. -/
theorem cvarReducedObj_def [MeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (P₀ : Measure W) (r α : ℝ) (X : Set (Fin n → ℝ)) :
    cvarReducedObj e P₀ r α X = fun x ↦
      cvar P₀ α (fun w ↦ regret X x (e w)) + (r / (1 - α)) * supDualNormDist e X x :=
  rfl

/-- Pointwise evaluation of `cvarReducedObj`. -/
@[simp, grind =]
theorem cvarReducedObj_apply [MeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (P₀ : Measure W) (r α : ℝ) (X : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    cvarReducedObj e P₀ r α X x =
      cvar P₀ α (fun w ↦ regret X x (e w)) + (r / (1 - α)) * supDualNormDist e X x :=
  rfl

section UpperAndLowerBounds

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

private lemma cvar_regret_le_cvarReducedObj (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (x : Fin n → ℝ)
    {P : Measure W} (hP : P ∈ wassersteinBall P₀ r) :
    cvar P α (fun w ↦ regret X x (e w)) ≤ cvarReducedObj e P₀ r α X x := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [wassersteinBall_zero_eq_singleton P₀ hP₀, mem_singleton_iff] at hP
    subst hP
    simp [cvarReducedObj_apply]
  · rcases hP₀ with ⟨hP₀_prob, hP₀_mom⟩
    rcases mem_wassersteinBall_iff.mp hP with ⟨hP_prob, hP_mom, _⟩
    set L := supDualNormDist e X x
    have hL_nonneg : 0 ≤ L := supDualNormDist_nonneg e hX_ne hX_comp x
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
    have hstep : ∀ τ : ℝ,
        cvar P α (fun w ↦ regret X x (e w)) ≤
          τ + (1 - α)⁻¹ * ∫ w, max (regret X x (e w) - τ) 0 ∂P₀ +
            (r / (1 - α)) * L := by
      intro τ
      set f : W → ℝ := fun w ↦ max (regret X x (e w) - τ) 0
      have hf_cont : Continuous f :=
        ((lipschitzWith_regret e hX_ne hX_comp x).continuous.sub continuous_const).max
          continuous_const
      have hf_intP : Integrable f P := integrable_posPart_regret_sub e hX_ne hX_comp x τ hP_mom
      have hf_intP₀ : Integrable f P₀ := integrable_posPart_regret_sub e hX_ne hX_comp x τ hP₀_mom
      have hsd := strong_duality (mem_finiteFirstMomentMeasures_iff.mpr ⟨hP₀_prob, hP₀_mom⟩)
        hr_pos hf_cont.measurable hf_intP₀
      have hle : supDualNormDist e X x ≤ L := le_rfl
      have hfin : ∀ w : W, dualInner f L w < ⊤ := fun w ↦ by
        rw [dualInner_posPart_regret_eq e hX_ne hX_comp x τ hL_nonneg w,
          ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        exact EReal.coe_lt_top _
      have htoReal : (fun w : W ↦ (dualInner f L w).toReal) = f := by
        ext w
        rw [dualInner_posPart_regret_eq e hX_ne hX_comp x τ hL_nonneg w,
          ite_eq_left_iff.mpr fun h ↦ absurd hle h, EReal.toReal_coe]
      have hint_dual : Integrable (fun w : W ↦ (dualInner f L w).toReal) P₀ := by
        rw [htoReal]
        exact hf_intP₀
      have hdual_val : wassersteinDualValue P₀ r f L =
          ((L * r + ∫ w, f w ∂P₀ : ℝ) : EReal) := by
        rw [wassersteinDualValue_eq_coe_add_integral r L hfin hint_dual, htoReal]
      have hexp_le : ∫ w, f w ∂P ≤ L * r + ∫ w, f w ∂P₀ := by
        rw [← EReal.coe_le_coe_iff, ← hdual_val, ← erealExpectation_eq_coe_integral hf_intP]
        calc erealExpectation P f
            ≤ ⨆ Q ∈ wassersteinBall P₀ r, erealExpectation Q f := le_iSup₂_of_le P hP le_rfl
          _ = ⨅ (lam : ℝ) (_ : 0 ≤ lam), wassersteinDualValue P₀ r f lam := hsd
          _ ≤ wassersteinDualValue P₀ r f L := iInf₂_le_of_le L hL_nonneg le_rfl
      rw [cvar_def]
      refine (ciInf_le (bddBelow_range_cvarObj (integrable_regret e hX_ne hX_comp x hP_mom) hα)
        τ).trans ?_
      have hmul := mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr h1α_pos.le)
      have hdiv : (1 - α)⁻¹ * (L * r) = (r / (1 - α)) * L := by ring
      linarith
    rw [cvarReducedObj_apply, ← sub_le_iff_le_add, cvar_def]
    refine le_ciInf fun τ ↦ ?_
    rw [sub_le_iff_le_add]
    exact hstep τ

private noncomputable def perturbedMeasure (P₀ : Measure W) (ε : ℝ) (w₀ : W) : Measure W :=
  ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Measure.dirac w₀

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W] in
private lemma isProbabilityMeasure_perturbedMeasure {P₀ : Measure W} [IsProbabilityMeasure P₀]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (w₀ : W) :
    IsProbabilityMeasure (perturbedMeasure P₀ ε w₀) := by
  refine ⟨?_⟩
  simp only [perturbedMeasure, add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel,
    ENNReal.ofReal_one]

private lemma perturbedMeasure_mem_wassersteinBall {P₀ : Measure W} [IsProbabilityMeasure P₀]
    (hP₀_mom : TauCeti.HasFiniteMoment 1 P₀) {r : ℝ}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε_mom : ε * ∫ w, ‖w‖ ∂P₀ < r) {u₀ : W} (hu₀ : ‖u₀‖ ≤ 1) :
    perturbedMeasure P₀ ε (((r - ε * ∫ w, ‖w‖ ∂P₀) / ε) • u₀) ∈ wassersteinBall P₀ r := by
  have : IsProbabilityMeasure (perturbedMeasure P₀ ε (((r - ε * ∫ w, ‖w‖ ∂P₀) / ε) • u₀)) :=
    isProbabilityMeasure_perturbedMeasure hε0.le hε1.le _
  set M₀ := ∫ w, ‖w‖ ∂P₀
  set t := (r - ε * M₀) / ε
  set w₀ := t • u₀
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hε_mom) hε0
  have hnorm_int : Integrable (fun w : W ↦ ‖w‖) P₀ := (hP₀_mom.memLp_id.integrable le_rfl).norm
  have hdist_le : TauCeti.wassersteinEDist 1 (perturbedMeasure P₀ ε w₀) P₀ ≤ ENNReal.ofReal r := by
    set σ := ENNReal.ofReal (1 - ε) • P₀
    set τ := ENNReal.ofReal ε • P₀
    have hP₀_split : P₀ = σ + τ := by
      dsimp only [σ, τ]
      rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hε1.le) hε0.le, sub_add_cancel,
        ENNReal.ofReal_one, one_smul]
    have hτ_univ : τ univ = ENNReal.ofReal ε := by
      simp [τ, measure_univ]
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1]
    have h1 := TauCeti.wassersteinEDist_add_smul_dirac_le measurable_edist 1 σ τ w₀
    rw [hτ_univ, ← hP₀_split] at h1
    refine h1.trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_edist_left.aestronglyMeasurable),
      lintegral_smul_measure]
    have hlint_le : (∫⁻ w, ‖edist w w₀‖ₑ ∂P₀) ≤ ENNReal.ofReal (M₀ + t) := by
      have hint_sum : Integrable (fun w : W ↦ ‖w‖ + t) P₀ := hnorm_int.add (integrable_const t)
      have h_int_eq : ∫ w, (‖w‖ + t) ∂P₀ = M₀ + t := by
        rw [integral_add hnorm_int (integrable_const t), integral_const, probReal_univ, one_smul]
      rw [← h_int_eq, ofReal_integral_eq_lintegral_ofReal hint_sum
        (ae_of_all P₀ fun w ↦ add_nonneg (norm_nonneg w) ht_pos.le)]
      refine lintegral_mono fun w ↦ ?_
      simp only [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖w - w₀‖ ≤ ‖w‖ + ‖w₀‖ := norm_sub_le w w₀
        _ = ‖w‖ + t * ‖u₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ ‖w‖ + t * 1 := add_le_add_right (mul_le_mul_of_nonneg_left hu₀ ht_pos.le) _
        _ = ‖w‖ + t := by ring
    calc ENNReal.ofReal ε * ∫⁻ w, ‖edist w w₀‖ₑ ∂P₀
        ≤ ENNReal.ofReal ε * ENNReal.ofReal (M₀ + t) :=
          mul_le_mul_of_nonneg_left hlint_le zero_le
      _ = ENNReal.ofReal (ε * (M₀ + t)) := (ENNReal.ofReal_mul hε0.le).symm
      _ = ENNReal.ofReal r := by
          congr 1
          dsimp only [t]
          rw [mul_add, mul_div_cancel₀ _ hε0.ne', add_sub_cancel]
  have hmom_pe : TauCeti.HasFiniteMoment 1 (perturbedMeasure P₀ ε w₀) := by
    rw [TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hP₀_mom, TauCeti.wassersteinEDist_comm measurable_edist 1]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist_le
  exact mem_wassersteinBall_iff.mpr ⟨inferInstance, hmom_pe, hdist_le⟩

private lemma cvarReducedObj_le_worstCaseCvarRegret (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (x : Fin n → ℝ) :
    cvarReducedObj e P₀ r α X x ≤ worstCaseCvarRegret e P₀ r α X x := by
  have hP₀_mem : P₀ ∈ wassersteinBall P₀ r := self_mem_wassersteinBall hP₀ r
  have hbdd_above :
      BddAbove ((fun P ↦ cvar P α (fun w ↦ regret X x (e w))) '' wassersteinBall P₀ r) :=
    ⟨cvarReducedObj e P₀ r α X x, by
      rintro _ ⟨P, hP, rfl⟩; exact cvar_regret_le_cvarReducedObj e hX_ne hX_comp hP₀ hr hα x hP⟩
  set L := supDualNormDist e X x
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [cvarReducedObj_apply, zero_div, zero_mul, add_zero, worstCaseCvarRegret_apply]
    exact le_csSup hbdd_above ⟨P₀, hP₀_mem, rfl⟩
  rcases (supDualNormDist_nonneg e hX_ne hX_comp x).eq_or_lt with hL0 | hL_pos
  · rw [cvarReducedObj_apply, ← hL0, mul_zero, add_zero, worstCaseCvarRegret_apply]
    exact le_csSup hbdd_above ⟨P₀, hP₀_mem, rfl⟩
  rcases hP₀ with ⟨hP₀_prob, hP₀_mom⟩
  obtain ⟨vStar, hvStar_mem, hvStar_eq⟩ :=
    exists_mem_dualNorm_eq_supDualNormDist e hX_ne hX_comp x
  obtain ⟨u₀, hu₀_norm, hu₀_dot⟩ := exists_norm_le_one_dotProduct_eq e (x - vStar)
  rw [hvStar_eq] at hu₀_dot
  set C₀ := cvar P₀ α (fun w ↦ regret X x (e w))
  set M₀ := ∫ w, ‖w‖ ∂P₀
  have hM₀_nonneg : 0 ≤ M₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hα_div_nonneg : 0 ≤ α / (1 - α) := div_nonneg hα.1 h1α_pos.le
  refine le_of_forall_lt fun B hB ↦ ?_
  set M := max (cvarReducedObj e P₀ r α X x) 0
  set K := max (|C₀| + (M₀ / (1 - α)) * L + (α / (1 - α)) * M) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set δ := cvarReducedObj e P₀ r α X x - B
  have hδ_pos : 0 < δ := sub_pos.mpr hB
  set ε := min (1 / 2) (min (r / (2 * (M₀ + 1))) (δ / (2 * K)))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · exact div_pos hr_pos (by linarith)
    · exact div_pos hδ_pos (by linarith)
  have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_mom : ε * M₀ < r := by
    have h1 : ε ≤ r / (2 * (M₀ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε * (2 * (M₀ + 1)) ≤ r := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  have hε_K : ε * K ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε * (2 * K) ≤ δ := (le_div_iff₀ (by linarith)).mp h1
    linarith
  set t := (r - ε * M₀) / ε
  set w₀ := t • u₀
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hε_mom) hε_pos
  have hPε_mem : perturbedMeasure P₀ ε w₀ ∈ wassersteinBall P₀ r :=
    perturbedMeasure_mem_wassersteinBall hP₀_mom hε_pos hε_lt_one hε_mom hu₀_norm
  have hreg_w₀ : t * L ≤ regret X x (e w₀) := by
    rw [regret_eq_sSup hX_ne hX_comp]
    have hcont : Continuous (fun y : Fin n → ℝ ↦ dotProduct (e w₀) (x - y)) := by
      change Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, e w₀ i * (x i - y i))
      fun_prop
    have hmem := le_csSup (hX_comp.image hcont).bddAbove ⟨vStar, hvStar_mem, rfl⟩
    dsimp only at hmem
    have hlin : dotProduct (e w₀) (x - vStar) = t * L := by
      dsimp only [w₀]
      rw [map_smul, smul_dotProduct, smul_eq_mul, hu₀_dot]
    exact hlin.ge.trans hmem
  have hB_lt_sub : B < cvarReducedObj e P₀ r α X x - ε * K := by
    dsimp only [δ] at hε_K hδ_pos
    linarith
  have hsub_le_cvar :
      cvarReducedObj e P₀ r α X x - ε * K ≤
        cvar (perturbedMeasure P₀ ε w₀) α (fun w ↦ regret X x (e w)) := by
    rw [cvar_def]
    refine le_ciInf fun τ ↦ ?_
    set g : W → ℝ := fun w ↦ max (regret X x (e w) - τ) 0
    have hg_nonneg : ∀ w : W, 0 ≤ g w := fun _ ↦ le_max_right _ _
    have hg_intP₀ : Integrable g P₀ := integrable_posPart_regret_sub e hX_ne hX_comp x τ hP₀_mom
    have hg_intDirac : Integrable g (Measure.dirac w₀) := integrable_dirac (f := g) (by simp)
    have hint_Pε : ∫ w, g w ∂(perturbedMeasure P₀ ε w₀) =
        (1 - ε) * ∫ w, g w ∂P₀ + ε * g w₀ := by
      dsimp only [perturbedMeasure]
      rw [integral_add_measure (hg_intP₀.smul_measure ENNReal.ofReal_ne_top)
        (hg_intDirac.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hε_lt_one.le), ENNReal.toReal_ofReal hε_pos.le,
        smul_eq_mul, smul_eq_mul]
    by_cases hτ : M ≤ τ
    · have hpos_term : 0 ≤ (1 - α)⁻¹ * ∫ w, g w ∂(perturbedMeasure P₀ ε w₀) :=
        mul_nonneg (inv_nonneg.mpr h1α_pos.le) (integral_nonneg hg_nonneg)
      have hred_le_M : cvarReducedObj e P₀ r α X x ≤ M := le_max_left _ 0
      have hεK_nonneg : 0 ≤ ε * K := mul_nonneg hε_pos.le hK_pos.le
      linarith
    · push Not at hτ
      have hC₀_le : C₀ ≤ τ + (1 - α)⁻¹ * ∫ w, g w ∂P₀ := by
        dsimp only [C₀]
        rw [cvar_def]
        exact ciInf_le (bddBelow_range_cvarObj (integrable_regret e hX_ne hX_comp x hP₀_mom) hα) τ
      have hinv_split : (1 - α)⁻¹ = 1 + α / (1 - α) := by
        field_simp [h1α_pos.ne']
        ring
      have hg_w₀_ge1 : regret X x (e w₀) - τ ≤ g w₀ := le_max_left _ _
      have hg_w₀_ge2 : t * L - M ≤ g w₀ := by linarith
      have htail_w₀ : (1 - α)⁻¹ * t * L - (α / (1 - α)) * M ≤ τ + (1 - α)⁻¹ * g w₀ := by
        rw [hinv_split]
        have h1 : (α / (1 - α)) * (t * L - M) ≤ (α / (1 - α)) * g w₀ :=
          mul_le_mul_of_nonneg_left hg_w₀_ge2 hα_div_nonneg
        nlinarith
      have hobj_ge :
          (1 - ε) * C₀ + ε * ((1 - α)⁻¹ * t * L - (α / (1 - α)) * M) ≤
            τ + (1 - α)⁻¹ * ∫ w, g w ∂(perturbedMeasure P₀ ε w₀) := by
        rw [hint_Pε]
        have h1 : (1 - ε) * C₀ ≤ (1 - ε) * (τ + (1 - α)⁻¹ * ∫ w, g w ∂P₀) :=
          mul_le_mul_of_nonneg_left hC₀_le (sub_nonneg.mpr hε_lt_one.le)
        have h2 : ε * ((1 - α)⁻¹ * t * L - (α / (1 - α)) * M) ≤ ε * (τ + (1 - α)⁻¹ * g w₀) :=
          mul_le_mul_of_nonneg_left htail_w₀ hε_pos.le
        nlinarith
      have htL_eq : ε * ((1 - α)⁻¹ * t * L) = (r / (1 - α)) * L - ε * ((M₀ / (1 - α)) * L) := by
        dsimp only [t]
        have hcancel : ε * ((r - ε * M₀) / ε) = r - ε * M₀ := mul_div_cancel₀ _ hε_pos.ne'
        calc ε * ((1 - α)⁻¹ * ((r - ε * M₀) / ε) * L)
            = (1 - α)⁻¹ * (ε * ((r - ε * M₀) / ε)) * L := by ring
          _ = (1 - α)⁻¹ * (r - ε * M₀) * L := by rw [hcancel]
          _ = (r / (1 - α)) * L - ε * ((M₀ / (1 - α)) * L) := by ring
      have hdiff_bound :
          cvarReducedObj e P₀ r α X x - ε * K ≤
            (1 - ε) * C₀ + ε * ((1 - α)⁻¹ * t * L - (α / (1 - α)) * M) := by
        rw [cvarReducedObj_apply]
        dsimp only [C₀] at *
        have hK_ge : |C₀| + (M₀ / (1 - α)) * L + (α / (1 - α)) * M ≤ K := le_max_left _ _
        have hC₀_le_abs : C₀ ≤ |C₀| := le_abs_self C₀
        have hεK_ge : ε * (C₀ + (M₀ / (1 - α)) * L + (α / (1 - α)) * M) ≤ ε * K :=
          mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        have hlin :
            (1 - ε) * C₀ + ε * ((1 - α)⁻¹ * t * L - (α / (1 - α)) * M) =
              C₀ + (r / (1 - α)) * L - ε * (C₀ + (M₀ / (1 - α)) * L + (α / (1 - α)) * M) := by
          calc (1 - ε) * C₀ + ε * ((1 - α)⁻¹ * t * L - (α / (1 - α)) * M)
              = (1 - ε) * C₀ + ε * ((1 - α)⁻¹ * t * L) - ε * ((α / (1 - α)) * M) := by ring
            _ = (1 - ε) * C₀ + ((r / (1 - α)) * L - ε * ((M₀ / (1 - α)) * L)) -
                  ε * ((α / (1 - α)) * M) := by rw [htL_eq]
            _ = C₀ + (r / (1 - α)) * L -
                  ε * (C₀ + (M₀ / (1 - α)) * L + (α / (1 - α)) * M) := by ring
        linarith
      exact hdiff_bound.trans hobj_ge
  rw [worstCaseCvarRegret_apply]
  exact lt_of_lt_of_le hB_lt_sub (hsub_le_cvar.trans (le_csSup hbdd_above ⟨_, hPε_mem, rfl⟩))

/-- **Worst-Case CVaR of Regret** (`formulation.tex`, Section 3, Theorem 3 `thm:CVaR`,
Eq. 18 `eq:worst_case_CVaR`): for `r ≥ 0`, nonempty compact `X`, `P₀ ∈ ℳ(W)`, `α ∈ [0, 1)`, and
`x ∈ X`, `sup_{P ∈ 𝒫} CVaR_α^P(R(x, e(w)))` equals
`CVaR_α^{P₀}(R(x, e(w))) + (r / (1 - α)) * sup_{v ∈ X} ‖x - v‖_*`. -/
theorem worstCaseCvarRegret_eq (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {x : Fin n → ℝ} (_hx : x ∈ X) :
    worstCaseCvarRegret e P₀ r α X x =
      cvar P₀ α (fun w ↦ regret X x (e w)) + (r / (1 - α)) * supDualNormDist e X x := by
  refine le_antisymm ?_ (cvarReducedObj_le_worstCaseCvarRegret e hX_ne hX_comp hP₀ hr hα x)
  rw [worstCaseCvarRegret_apply]
  refine csSup_le
    ⟨cvar P₀ α (fun w ↦ regret X x (e w)), ⟨P₀, self_mem_wassersteinBall hP₀ r, rfl⟩⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  exact cvar_regret_le_cvarReducedObj e hX_ne hX_comp hP₀ hr hα x hP

/-- Convexity of the worst-case CVaR of regret `x ↦ worstCaseCvarRegret e P₀ r α X x` on any
convex compact nonempty set `X` (`formulation.tex`, Section 3, line 197). -/
theorem convexOn_worstCaseCvarRegret (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ConvexOn ℝ X (worstCaseCvarRegret e P₀ r α X) := by
  have hconv_cvar := convexOn_cvar_regret e hX_ne hX_comp hX_conv hP₀ hα
  have hconv_sup : ConvexOn ℝ X (supDualNormDist e X) := by
    refine ⟨hX_conv, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    rw [supDualNormDist_def, supDualNormDist_def, supDualNormDist_def]
    refine csSup_le (hX_ne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    have hbdd (z : Fin n → ℝ) : BddAbove ((fun u : Fin n → ℝ ↦ dualNorm e (z - u)) '' X) :=
      (hX_comp.image ((continuous_dualNorm e).comp (continuous_const.sub continuous_id))).bddAbove
    have hsplit : a • x₁ + b • x₂ - v = a • (x₁ - v) + b • (x₂ - v) := by
      calc a • x₁ + b • x₂ - v
          = a • x₁ + b • x₂ - (a + b) • v := by rw [hab, one_smul]
        _ = a • (x₁ - v) + b • (x₂ - v) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    rw [hsplit]
    calc dualNorm e (a • (x₁ - v) + b • (x₂ - v))
        ≤ dualNorm e (a • (x₁ - v)) + dualNorm e (b • (x₂ - v)) := dualNorm_add_le e _ _
      _ = a * dualNorm e (x₁ - v) + b * dualNorm e (x₂ - v) := by
          rw [dualNorm_smul_of_nonneg e ha, dualNorm_smul_of_nonneg e hb]
      _ ≤ a * sSup ((fun u : Fin n → ℝ ↦ dualNorm e (x₁ - u)) '' X) +
            b * sSup ((fun u : Fin n → ℝ ↦ dualNorm e (x₂ - u)) '' X) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_csSup (hbdd x₁) ⟨v, hv, rfl⟩) ha)
            (mul_le_mul_of_nonneg_left (le_csSup (hbdd x₂) ⟨v, hv, rfl⟩) hb)
  have hcoeff : 0 ≤ r / (1 - α) := div_nonneg hr (sub_pos.mpr hα.2).le
  have hconv_red : ConvexOn ℝ X (cvarReducedObj e P₀ r α X) := by
    have heq : cvarReducedObj e P₀ r α X =
        fun x ↦ cvar P₀ α (fun w ↦ regret X x (e w)) + (r / (1 - α)) • supDualNormDist e X x := by
      ext x
      simp [cvarReducedObj_apply, smul_eq_mul]
    rw [heq]
    exact hconv_cvar.add (hconv_sup.smul hcoeff)
  refine ⟨hX_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hmem : a • x₁ + b • x₂ ∈ X := hX_conv hx₁ hx₂ ha hb hab
  rw [worstCaseCvarRegret_eq e hX_ne hX_comp hP₀ hr hα hmem,
    worstCaseCvarRegret_eq e hX_ne hX_comp hP₀ hr hα hx₁,
    worstCaseCvarRegret_eq e hX_ne hX_comp hP₀ hr hα hx₂]
  exact hconv_red.2 hx₁ hx₂ ha hb hab

end UpperAndLowerBounds

end WorstCaseCVaRTheorem

/-! ### 4. Problem Reformulation (`eq:CVaR_problem_reform`) and Remark 3 (`α = 0`) -/

section ProblemReformulation

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Pointwise identity `worstCaseCvarRegret e P₀ r α X x = cvarReducedObj e P₀ r α X x` for
`x ∈ X` (`formulation.tex`, Section 3, Theorem 3 `thm:CVaR`). -/
theorem worstCaseCvarRegret_eq_cvarReducedObj (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {x : Fin n → ℝ} (hx : x ∈ X) :
    worstCaseCvarRegret e P₀ r α X x = cvarReducedObj e P₀ r α X x :=
  worstCaseCvarRegret_eq e hX_ne hX_comp hP₀ hr hα hx

/-- Equality of optimal values between the minimax worst-case CVaR of regret problem
`eq:WCVAR_min` and its regularized nominal CVaR reformulation `eq:CVaR_problem_reform`
(`formulation.tex`, Section 3, Eq. 21). -/
theorem sInf_worstCaseCvarRegret_eq_sInf_cvarReducedObj (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    sInf (worstCaseCvarRegret e P₀ r α X '' X) = sInf (cvarReducedObj e P₀ r α X '' X) := by
  have heq : Set.EqOn (worstCaseCvarRegret e P₀ r α X) (cvarReducedObj e P₀ r α X) X :=
    fun _ hx ↦ worstCaseCvarRegret_eq_cvarReducedObj e hX_ne hX_comp hP₀ hr hα hx
  rw [heq.image_eq]

/-- Equivalence of global minimizers over `X` between `worstCaseCvarRegret` and `cvarReducedObj`
(`formulation.tex`, Section 3, Eq. 21 `eq:CVaR_problem_reform`). -/
theorem isMinOn_worstCaseCvarRegret_iff_isMinOn_cvarReducedObj (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {x : Fin n → ℝ} (hx : x ∈ X) :
    IsMinOn (worstCaseCvarRegret e P₀ r α X) X x ↔ IsMinOn (cvarReducedObj e P₀ r α X) X x := by
  have heq : Set.EqOn (worstCaseCvarRegret e P₀ r α X) (cvarReducedObj e P₀ r α X) X :=
    fun _ hy ↦ worstCaseCvarRegret_eq_cvarReducedObj e hX_ne hX_comp hP₀ hr hα hy
  exact ⟨fun h y hy ↦ (heq hx).ge.trans ((h hy).trans (heq hy).le),
    fun h y hy ↦ (heq hx).le.trans ((h hy).trans (heq hy).ge)⟩

/-- Remark 3 specialization at `α = 0` (`formulation.tex`, Section 3, Remark 3, line 235):
`cvarReducedObj e P₀ r 0 X x` equals `(∫ w, regret X x (e w) ∂P₀) + r * supDualNormDist e X x`
for `x ∈ X`. -/
theorem cvarReducedObj_zero_eq (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    (r : ℝ) {x : Fin n → ℝ} (hx : x ∈ X) :
    cvarReducedObj e P₀ r 0 X x =
      (∫ w, regret X x (e w) ∂P₀) + r * supDualNormDist e X x := by
  rw [cvarReducedObj_apply, cvar_zero_regret_eq_integral e hX_ne hX_comp hP₀ hx, sub_zero, div_one]

/-- Specialization of Theorem 3 at `α = 0` (`formulation.tex`, Section 3, line 203): worst-case
CVaR of regret at `α = 0` equals `(∫ w, regret X x (e w) ∂P₀) + r * supDualNormDist e X x`. -/
theorem worstCaseCvarRegret_zero_eq (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) {x : Fin n → ℝ} (hx : x ∈ X) :
    worstCaseCvarRegret e P₀ r 0 X x =
      (∫ w, regret X x (e w) ∂P₀) + r * supDualNormDist e X x := by
  rw [worstCaseCvarRegret_eq_cvarReducedObj e hX_ne hX_comp hP₀ hr ⟨le_rfl, zero_lt_one⟩ hx,
    cvarReducedObj_zero_eq e hX_ne hX_comp hP₀ r hx]

end ProblemReformulation

/-! ### 5. Concrete Non-Vacuity Witness on `ℝ` (`n = 1`) -/

section NonVacuityWitness

/-- Concrete one-dimensional non-vacuity witness on `ℝ` (`n = 1`): for `X = Set.Icc 0 2`,
nominal distribution `P₀ = Measure.dirac 0`, radius `r = 1`, confidence level `α = 1 / 2`, and
decision `x = 1`, both the worst-case CVaR of regret and the reduced objective equal `2`. -/
theorem worstCaseCvarRegret_witness_oneDim :
    let e : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
    let X : Set (Fin 1 → ℝ) :=
      Set.Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (2 : ℝ))
    let x : Fin 1 → ℝ := fun _ : Fin 1 ↦ (1 : ℝ)
    worstCaseCvarRegret e (Measure.dirac (0 : ℝ)) 1 (1 / 2) X x = 2 ∧
      cvarReducedObj e (Measure.dirac (0 : ℝ)) 1 (1 / 2) X x = 2 := by
  intro e X x
  have hX_ne : X.Nonempty := ⟨x, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hX_comp : IsCompact X := isCompact_Icc
  have hx_mem : x ∈ X := ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hP₀ : (Measure.dirac (0 : ℝ)) ∈ FiniteFirstMomentMeasures (W := ℝ) :=
    mem_finiteFirstMomentMeasures_iff.mpr ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 1 0⟩
  have hα : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hreg0 : regret X x (e (0 : ℝ)) = 0 := by
    have h0 := abs_regret_le e hX_ne hX_comp x (0 : ℝ)
    simp only [norm_zero, mul_zero, abs_nonpos_iff] at h0
    exact h0
  have hcvar0 : cvar (Measure.dirac (0 : ℝ)) (1 / 2) (fun w : ℝ ↦ regret X x (e w)) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [cvar_def]
      have hint0 : ∫ w : ℝ, max (regret X x (e w) - 0) 0 ∂(Measure.dirac (0 : ℝ)) = 0 := by
        rw [integral_dirac, hreg0]
        simp
      have hobj0 : (0 : ℝ) + (1 - (1 / 2 : ℝ))⁻¹ *
          ∫ w : ℝ, max (regret X x (e w) - 0) 0 ∂(Measure.dirac (0 : ℝ)) = 0 := by
        rw [hint0]
        ring
      exact (ciInf_le (bddBelow_range_cvarObj
        (integrable_regret e hX_ne hX_comp x (TauCeti.hasFiniteMoment_dirac 1 0)) hα) 0).trans_eq
        hobj0
    · have hint_le := integral_le_cvar
        (integrable_regret e hX_ne hX_comp x (TauCeti.hasFiniteMoment_dirac 1 0)) hα
      have hint_eq : ∫ w : ℝ, regret X x (e w) ∂(Measure.dirac (0 : ℝ)) = 0 := by
        rw [integral_dirac, hreg0]
      linarith
  have hsup1 : supDualNormDist e X x = 1 := by
    rw [supDualNormDist_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hX_ne.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [dualNorm_def]
      refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      dsimp only
      have hw1 : |w| ≤ 1 := by simpa [Metric.mem_closedBall, Real.norm_eq_abs] using hw
      have hv0 : 0 ≤ v 0 := hv.1 0
      have hv2 : v 0 ≤ 2 := hv.2 0
      have hdiff1 : |1 - v 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hdot : dotProduct (e w) (x - v) = w * (1 - v 0) := by
        simp [e, x, dotProduct]
      rw [hdot]
      calc w * (1 - v 0) ≤ |w * (1 - v 0)| := le_abs_self _
        _ = |w| * |1 - v 0| := abs_mul w (1 - v 0)
        _ ≤ 1 * 1 := mul_le_mul hw1 hdiff1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · have hv0_mem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ X :=
        ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
      have hbdd_X : BddAbove ((fun v : Fin 1 → ℝ ↦ dualNorm e (x - v)) '' X) :=
        (hX_comp.image ((continuous_dualNorm e).comp (continuous_const.sub continuous_id))).bddAbove
      have hbdd_ball :
          BddAbove ((fun w : ℝ ↦ dotProduct (e w) (x - fun _ : Fin 1 ↦ (0 : ℝ))) ''
            Metric.closedBall (0 : ℝ) 1) :=
        ((isCompact_closedBall (0 : ℝ) 1).image (by
          have : (fun w : ℝ ↦ dotProduct (e w) (x - fun _ : Fin 1 ↦ (0 : ℝ))) = fun w ↦ w := by
            ext w
            simp [e, x, dotProduct]
          rw [this]
          exact continuous_id)).bddAbove
      have hdual1 : (1 : ℝ) ≤ dualNorm e (x - fun _ : Fin 1 ↦ (0 : ℝ)) := by
        rw [dualNorm_def]
        refine le_trans ?_ (le_csSup hbdd_ball ⟨1, by simp [Metric.mem_closedBall], rfl⟩)
        simp [e, x, dotProduct]
      exact hdual1.trans (le_csSup hbdd_X ⟨_, hv0_mem, rfl⟩)
  have hred : cvarReducedObj e (Measure.dirac (0 : ℝ)) 1 (1 / 2) X x = 2 := by
    rw [cvarReducedObj_apply, hcvar0, hsup1]
    norm_num
  have hwc : worstCaseCvarRegret e (Measure.dirac (0 : ℝ)) 1 (1 / 2) X x = 2 := by
    rw [worstCaseCvarRegret_eq_cvarReducedObj e hX_ne hX_comp hP₀ zero_le_one hα hx_mem, hred]
  exact ⟨hwc, hred⟩

end NonVacuityWitness

end Papers.arxiv_2412_15406
