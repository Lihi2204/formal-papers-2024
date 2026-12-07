module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v2),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.CurrentLimits
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent

/-!
# Ideal-Ratchet Current Limits `(26)`, Joint Maximum Current, and Drift Speed Asymptotics

This module completes Section IV (`Sec:Current`, `main.tex` lines `431`–`454`) of
`arXiv:2405.10698v2`:
1. Strict monotonicity of $u \mapsto u \coth u$ on $(0, \infty)$, ensuring non-vanishing and
   sign determination of the ideal-ratchet denominator `idealRatchetDenom`.
2. Ideal-ratchet limits $\delta \to 0^+$ and $\delta \to 1^-$ (`eq:CurrentIdealRatchet`,
   Eq. `(26)`), including equivalence of Forms 1 and 2 and the limit of $p_D$.
3. Joint limit $(\kappa, \delta) \to (\infty, 0^+)$ yielding $\tilde{J} \to 1/2$ (`main.tex:439`).
4. Drift speed $\langle \tilde{v} \rangle = \tilde{J}\ell$ asymptotics (`main.tex:441–446`):
   $\langle \tilde{v} \rangle \to \ell / 2$ as $(\kappa, \delta) \to (\infty, 0^+)$ vs. decay to
   $0$ as $\ell \to 0^+$ and $\ell \to \infty$ at finite $(\kappa, \delta)$.

## Source correspondence

* Section IV (`Sec:Current`), Eqs. `eq:CurrentIdealRatchet`, `eq:ParticleAverageSpeed`, and text
  lines `431`–`454` of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Ideal-ratchet limit `δ → 0+` and `δ → 1-` (`Eq. (26)`) -/

/-- Positivity of the derivative of $u \mapsto u \coth u$ on $(0, \infty)$:
$\coth u - u / \sinh^2 u > 0$. -/
theorem coth_sub_div_sinh_sq_pos {u : ℝ} (hu : 0 < u) :
    0 < Real.coth u - u / Real.sinh u ^ 2 := by
  have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  let g : ℝ → ℝ := fun x ↦ Real.sinh x - x
  have hg_pos : 0 < g (2 * u) := by
    have hcont : Continuous g := by dsimp only [g]; continuity
    have hmono : StrictMonoOn g (Set.Icc 0 (2 * u)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (2 * u)) hcont.continuousOn ?_
      intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt g (Real.cosh x - 1) x := (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [Real.one_lt_cosh.mpr hx.1.ne']
    have h0 : g 0 < g (2 * u) :=
      hmono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
        (by linarith)
    dsimp only [g] at h0
    rwa [Real.sinh_zero, sub_zero] at h0
  have hid : Real.coth u - u / Real.sinh u ^ 2 = g (2 * u) / (2 * Real.sinh u ^ 2) := by
    dsimp only [g]
    rw [Real.coth_def, Real.sinh_two_mul]
    field_simp [hsh.ne']
  rw [hid]
  exact div_pos hg_pos (by positivity)

/-- Strict monotonicity of $u \mapsto u \coth u$ on $(0, \infty)$ (reusable via `Real.mulCoth`). -/
theorem strictMonoOn_mulCoth : StrictMonoOn Real.mulCoth (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) Real.continuous_mulCoth.continuousOn ?_
  intro u hu
  rw [interior_Ioi] at hu
  have hu0 : 0 < u := hu
  have hdc : HasDerivAt Real.coth (-1 / Real.sinh u ^ 2) u := Real.hasDerivAt_coth hu0.ne'
  have hdm : HasDerivAt (fun t ↦ t * Real.coth t)
      (1 * Real.coth u + u * (-1 / Real.sinh u ^ 2)) u := (hasDerivAt_id u).mul hdc
  have hdm' : HasDerivAt Real.mulCoth (1 * Real.coth u + u * (-1 / Real.sinh u ^ 2)) u :=
    HasDerivAt.congr_of_eventuallyEq hdm
      (Eventually.mono (isOpen_Ioi.mem_nhds hu) fun t ht ↦ Real.mulCoth_of_ne_zero (ne_of_gt ht))
  rw [hdm'.deriv, show 1 * Real.coth u + u * (-1 / Real.sinh u ^ 2) =
      Real.coth u - u / Real.sinh u ^ 2 by ring]
  exact coth_sub_div_sinh_sq_pos hu0

theorem mulCoth_half_strictMono :
    StrictMonoOn (fun u : ℝ ↦ u * Real.coth (u / 2)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have h1 : a * Real.coth (a / 2) = 2 * Real.mulCoth (a / 2) := by
    rw [Real.mulCoth_of_ne_zero (half_pos ha0).ne']; ring
  have h2 : b * Real.coth (b / 2) = 2 * Real.mulCoth (b / 2) := by
    rw [Real.mulCoth_of_ne_zero (half_pos hb0).ne']; ring
  dsimp only
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_mulCoth (half_pos ha0) (half_pos hb0) (div_lt_div_of_pos_right hab two_pos))
    two_pos

/-- Exact ideal-ratchet denominator appearing in Form 2 of Eqs. `(26)`, `(30)`. -/
noncomputable def idealRatchetDenom (ℓ κ : ℝ) : ℝ :=
  2 * κ ^ 2 * (Real.exp κ - 1) * (Real.exp ℓ - 1) +
    κ * ℓ ^ 2 * (Real.exp κ + 1) * (Real.exp ℓ - 1) -
    ℓ ^ 2 * (Real.exp κ - 1) * (ℓ - 2 + Real.exp ℓ * (ℓ + 2))

theorem idealRatchetDenom_def (ℓ κ : ℝ) :
    idealRatchetDenom ℓ κ =
      2 * κ ^ 2 * (Real.exp κ - 1) * (Real.exp ℓ - 1) +
        κ * ℓ ^ 2 * (Real.exp κ + 1) * (Real.exp ℓ - 1) -
        ℓ ^ 2 * (Real.exp κ - 1) * (ℓ - 2 + Real.exp ℓ * (ℓ + 2)) := by rfl

private lemma coth_half_eq_exp_quot {u : ℝ} (hu : 0 < u) :
    Real.coth (u / 2) = (Real.exp u + 1) / (Real.exp u - 1) := by
  have heu : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
  have hsu : Real.sinh (u / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hu)).ne'
  have hex_ne : Real.exp (u / 2) ≠ 0 := Real.exp_ne_zero _
  have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.coth_def]
  refine (div_eq_div_iff hsu heu).mpr ?_
  rw [Real.cosh_eq, Real.sinh_eq]
  apply mul_right_cancel₀ hex_ne
  calc ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2) * (Real.exp u - 1) * Real.exp (u / 2)
      = ((Real.exp u + 1) / 2) * (Real.exp u - 1) := by
        linear_combination ((Real.exp u - 1) / 2) * (hsq + hinv)
    _ = ((Real.exp u - 1) / 2) * (Real.exp u + 1) := by ring
    _ = (Real.exp u + 1) * ((Real.exp (u / 2) - Real.exp (-(u / 2))) / 2) *
          Real.exp (u / 2) := by
        linear_combination -((Real.exp u + 1) / 2) * (hsq - hinv)

theorem idealRatchetDenom_eq_coth {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    idealRatchetDenom ℓ κ =
      (Real.exp κ - 1) * (Real.exp ℓ - 1) *
        (2 * (κ ^ 2 - ℓ ^ 2) + ℓ ^ 2 * (κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2))) := by
  have heκ : Real.exp κ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)).ne'
  have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
  rw [idealRatchetDenom_def, coth_half_eq_exp_quot hκ, coth_half_eq_exp_quot hℓ]
  field_simp [heκ, heℓ]
  ring

theorem idealRatchetDenom_pos_of_lt {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ < κ) :
    0 < idealRatchetDenom ℓ κ := by
  have hκ : 0 < κ := hℓ.trans hlt
  rw [idealRatchetDenom_eq_coth hℓ hκ]
  have heκ : 0 < Real.exp κ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)
  have heℓ : 0 < Real.exp ℓ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)
  have hc : ℓ * Real.coth (ℓ / 2) < κ * Real.coth (κ / 2) := mulCoth_half_strictMono hℓ hκ hlt
  have h1 : 0 < κ ^ 2 - ℓ ^ 2 := by nlinarith
  exact mul_pos (mul_pos heκ heℓ)
    (add_pos (by positivity) (mul_pos (sq_pos_of_pos hℓ) (by linarith)))

theorem idealRatchetDenom_neg_of_lt {ℓ κ : ℝ} (hκ : 0 < κ) (hlt : κ < ℓ) :
    idealRatchetDenom ℓ κ < 0 := by
  have hℓ : 0 < ℓ := hκ.trans hlt
  rw [idealRatchetDenom_eq_coth hℓ hκ]
  have heκ : 0 < Real.exp κ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)
  have heℓ : 0 < Real.exp ℓ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)
  have hc : κ * Real.coth (κ / 2) < ℓ * Real.coth (ℓ / 2) := mulCoth_half_strictMono hκ hℓ hlt
  have h1 : κ ^ 2 - ℓ ^ 2 < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg (mul_pos heκ heℓ)
    (add_neg (by linarith) (mul_neg_of_pos_of_neg (sq_pos_of_pos hℓ) (by linarith)))

theorem idealRatchetDenom_ne_zero {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hne : κ ≠ ℓ) :
    idealRatchetDenom ℓ κ ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (idealRatchetDenom_neg_of_lt hκ hlt).ne
  · exact (idealRatchetDenom_pos_of_lt hℓ hgt).ne'

/-- Ideal-ratchet limit $\delta \to 0^+$ of the diffusion-phase probability $p_D$ (comparing Forms 1
and 2 of Eqs. `(26)`, `(30)`), smoothly extended across the removable singularity $\kappa = \ell$.
-/
noncomputable def idealRatchetNormDiffProb (ℓ κ : ℝ) : ℝ :=
  if κ = ℓ then
    4 * ℓ / (4 * ℓ + ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2))
  else 2 * (κ ^ 2 - ℓ ^ 2) * (Real.exp κ - 1) * (Real.exp ℓ - 1) / idealRatchetDenom ℓ κ

theorem idealRatchetNormDiffProb_def (ℓ κ : ℝ) :
    idealRatchetNormDiffProb ℓ κ =
      if κ = ℓ then
        4 * ℓ / (4 * ℓ + ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2))
      else 2 * (κ ^ 2 - ℓ ^ 2) * (Real.exp κ - 1) * (Real.exp ℓ - 1) / idealRatchetDenom ℓ κ := by
  rfl

theorem idealRatchetNormDiffProb_of_ne {ℓ κ : ℝ} (hne : κ ≠ ℓ) :
    idealRatchetNormDiffProb ℓ κ =
      2 * (κ ^ 2 - ℓ ^ 2) * (Real.exp κ - 1) * (Real.exp ℓ - 1) / idealRatchetDenom ℓ κ :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)

theorem idealRatchetNormDiffProb_diag (ℓ : ℝ) :
    idealRatchetNormDiffProb ℓ ℓ =
      4 * ℓ / (4 * ℓ + ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2)) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

theorem idealRatchetNormDiffProb_pos {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    0 < idealRatchetNormDiffProb ℓ κ := by
  by_cases hne : κ = ℓ
  · subst hne
    rw [idealRatchetNormDiffProb_diag]
    have hf := coth_sub_div_sinh_sq_pos (half_pos hℓ)
    positivity
  · rw [idealRatchetNormDiffProb_of_ne hne]
    have heκ : 0 < Real.exp κ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)
    have heℓ : 0 < Real.exp ℓ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hkl : κ ^ 2 - ℓ ^ 2 < 0 := by nlinarith
      have hnum : 2 * (κ ^ 2 - ℓ ^ 2) * (Real.exp κ - 1) * (Real.exp ℓ - 1) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hkl) heκ) heℓ
      exact div_pos_of_neg_of_neg hnum (idealRatchetDenom_neg_of_lt hκ hlt)
    · have hkl : 0 < κ ^ 2 - ℓ ^ 2 := by nlinarith
      have hnum : 0 < 2 * (κ ^ 2 - ℓ ^ 2) * (Real.exp κ - 1) * (Real.exp ℓ - 1) :=
        mul_pos (mul_pos (mul_pos two_pos hkl) heκ) heℓ
      exact div_pos hnum (idealRatchetDenom_pos_of_lt hℓ hgt)

/-- Ideal-ratchet current $\lim_{\delta \to 0^+} \tilde{J}(\ell, \kappa, \delta)$ in Form 2 of
`eq:CurrentIdealRatchet` (Eq. `(26)`), smoothly extended across $\kappa = \ell$. -/
noncomputable def idealRatchetCurrent (ℓ κ : ℝ) : ℝ :=
  if κ = ℓ then
    ℓ * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2) /
      (4 * ℓ + ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2))
  else
    (κ ^ 2 * (Real.exp ℓ - 1) * (Real.exp κ + 1) -
        κ * ℓ * (Real.exp ℓ + 1) * (Real.exp κ - 1)) /
      idealRatchetDenom ℓ κ

theorem idealRatchetCurrent_def (ℓ κ : ℝ) :
    idealRatchetCurrent ℓ κ =
      if κ = ℓ then
        ℓ * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2) /
          (4 * ℓ + ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2))
      else
        (κ ^ 2 * (Real.exp ℓ - 1) * (Real.exp κ + 1) -
            κ * ℓ * (Real.exp ℓ + 1) * (Real.exp κ - 1)) /
          idealRatchetDenom ℓ κ := by rfl

theorem idealRatchetCurrent_of_ne {ℓ κ : ℝ} (hne : κ ≠ ℓ) :
    idealRatchetCurrent ℓ κ =
      (κ ^ 2 * (Real.exp ℓ - 1) * (Real.exp κ + 1) -
          κ * ℓ * (Real.exp ℓ + 1) * (Real.exp κ - 1)) /
        idealRatchetDenom ℓ κ :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)

theorem idealRatchetCurrent_diag (ℓ : ℝ) :
    idealRatchetCurrent ℓ ℓ =
      ℓ * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2) /
        (4 * ℓ + ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2)) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

/-- Equivalence of Form 1 and Form 2 of `eq:CurrentIdealRatchet` (Eq. `(26)`). -/
theorem idealRatchetCurrent_eq_form1 {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hne : κ ≠ ℓ) :
    idealRatchetCurrent ℓ κ =
      (idealRatchetNormDiffProb ℓ κ / 2) *
        ((κ ^ 2 * (Real.exp ℓ - 1) * (Real.exp κ + 1) -
            κ * ℓ * (Real.exp ℓ + 1) * (Real.exp κ - 1)) /
          ((κ ^ 2 - ℓ ^ 2) * (Real.exp κ - 1) * (Real.exp ℓ - 1))) := by
  have heκ : Real.exp κ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)).ne'
  have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
  have hkl : κ ^ 2 - ℓ ^ 2 ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp (by linear_combination h : (κ - ℓ) * (κ + ℓ) = 0) with h1 | h2
    · exact hne (sub_eq_zero.mp h1)
    · linarith
  have hden := idealRatchetDenom_ne_zero hℓ hκ hne
  rw [idealRatchetCurrent_of_ne hne, idealRatchetNormDiffProb_of_ne hne]
  field_simp [heκ, heℓ, hkl, hden]

/-- Strict positivity of the ideal-ratchet current $\tilde{J}_{\mathrm{ideal}}(\ell, \kappa) > 0$
for all $\ell, \kappa > 0$ (`main.tex:434`). -/
theorem idealRatchetCurrent_pos {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    0 < idealRatchetCurrent ℓ κ := by
  by_cases hne : κ = ℓ
  · subst hne
    rw [idealRatchetCurrent_diag]
    have hw := coth_sub_div_sinh_sq_pos (half_pos hℓ)
    positivity
  · have heκ : 0 < Real.exp κ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)
    have heℓ : 0 < Real.exp ℓ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)
    have hnum :
        κ ^ 2 * (Real.exp ℓ - 1) * (Real.exp κ + 1) -
            κ * ℓ * (Real.exp ℓ + 1) * (Real.exp κ - 1) =
          κ * (Real.exp κ - 1) * (Real.exp ℓ - 1) *
            (κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2)) := by
      rw [coth_half_eq_exp_quot hℓ, coth_half_eq_exp_quot hκ]
      field_simp [heκ.ne', heℓ.ne']
    rw [idealRatchetCurrent_of_ne hne, hnum]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc : κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2) < 0 :=
        sub_neg.mpr (mulCoth_half_strictMono hκ hℓ hlt)
      have htop : κ * (Real.exp κ - 1) * (Real.exp ℓ - 1) *
          (κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (mul_pos hκ heκ) heℓ) hc
      exact div_pos_of_neg_of_neg htop (idealRatchetDenom_neg_of_lt hκ hlt)
    · have hc : 0 < κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2) :=
        sub_pos.mpr (mulCoth_half_strictMono hℓ hκ hgt)
      have htop : 0 < κ * (Real.exp κ - 1) * (Real.exp ℓ - 1) *
          (κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2)) :=
        mul_pos (mul_pos (mul_pos hκ heκ) heℓ) hc
      exact div_pos htop (idealRatchetDenom_pos_of_lt hℓ hgt)

private lemma tendsto_exp_mul_sub_one_div (ℓ : ℝ) :
    Tendsto (fun δ : ℝ ↦ (Real.exp (δ * ℓ) - 1) / δ) (𝓝[>] 0) (𝓝 ℓ) := by
  have hd : HasDerivAt (fun δ : ℝ ↦ Real.exp (δ * ℓ)) ℓ 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ℓ).exp)
  have hs := hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ h ↦ (Set.mem_Ioi.mp h).ne')
  simpa [sub_zero, zero_mul, Real.exp_zero, inv_mul_eq_div] using hs

private lemma dB_diag_eq {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (2 * ℓ + Real.exp (-ℓ) - Real.exp ℓ) / (4 * (Real.exp ℓ - 1) * (1 - Real.exp (-ℓ))) =
      -(Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2) / 4 := by
  set E := Real.exp (ℓ / 2)
  have hE : E ≠ 0 := Real.exp_ne_zero _
  have hE1 : E - E⁻¹ ≠ 0 := by
    intro h
    have hsq : E * E = 1 := by
      have : E = E⁻¹ := sub_eq_zero.mp h
      calc E * E = E⁻¹ * E := by rw [← this]
        _ = 1 := inv_mul_cancel₀ hE
    have heℓ : Real.exp ℓ = 1 := by
      rwa [show ℓ = ℓ / 2 + ℓ / 2 by ring, Real.exp_add]
    exact hℓ.ne' ((Real.exp_eq_one_iff ℓ).mp heℓ)
  have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
  have h1mel : 1 - Real.exp (-ℓ) ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-ℓ)).mp (neg_ne_zero.mpr hℓ.ne')))
  have hex : Real.exp ℓ = E * E := by rw [show ℓ = ℓ / 2 + ℓ / 2 by ring, Real.exp_add]
  have hsh : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hℓ)).ne'
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_neg, hex] at *
  change (2 * ℓ + (E * E)⁻¹ - E * E) / (4 * (E * E - 1) * (1 - (E * E)⁻¹)) =
    -((E + E⁻¹) / 2 / ((E - E⁻¹) / 2) - ℓ / 2 / ((E - E⁻¹) / 2) ^ 2) / 4
  field_simp [hE, hE1, heℓ, h1mel]
  ring

private lemma tendsto_lambda1Minus_delta_zero (ℓ κ : ℝ) :
    Tendsto (fun δ : ℝ ↦ lambda1Minus ℓ κ δ) (𝓝[>] 0) (𝓝 κ) := by
  have h : Continuous fun δ : ℝ ↦ κ - δ * ℓ := by continuity
  simpa [lambda1Minus_def] using (h.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_lambda1Plus_delta_zero (ℓ κ : ℝ) :
    Tendsto (fun δ : ℝ ↦ lambda1Plus ℓ κ δ) (𝓝[>] 0) (𝓝 κ) := by
  have h : Continuous fun δ : ℝ ↦ κ + δ * ℓ := by continuity
  simpa [lambda1Plus_def] using (h.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_lambda2Minus_delta_zero (ℓ κ : ℝ) :
    Tendsto (fun δ : ℝ ↦ lambda2Minus ℓ κ δ) (𝓝[>] 0) (𝓝 (κ - ℓ)) := by
  have h : Continuous fun δ : ℝ ↦ κ - (1 - δ) * ℓ := by continuity
  simpa [lambda2Minus_def] using (h.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_lambda2Plus_delta_zero (ℓ κ : ℝ) :
    Tendsto (fun δ : ℝ ↦ lambda2Plus ℓ κ δ) (𝓝[>] 0) (𝓝 (κ + ℓ)) := by
  have h : Continuous fun δ : ℝ ↦ κ + (1 - δ) * ℓ := by continuity
  simpa [lambda2Plus_def] using (h.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_rp1_prefactor_delta_zero (ℓ : ℝ) :
    Tendsto (fun δ : ℝ ↦ (1 / 2 : ℝ) * (δ * ℓ / (Real.exp ℓ - 1))) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    ((hid.mul tendsto_const_nhds).div_const (Real.exp ℓ - 1))

private lemma tendsto_rp2_prefactor_delta_zero (ℓ : ℝ) :
    Tendsto (fun δ : ℝ ↦ (1 - δ) * ℓ / (Real.exp ℓ - 1)) (𝓝[>] 0)
      (𝓝 (ℓ / (Real.exp ℓ - 1))) := by
  have h : Continuous fun δ : ℝ ↦ (1 - δ) * ℓ / (Real.exp ℓ - 1) := by continuity
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_resetParticular1Gen_zero_zero (ℓ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun δ : ℝ ↦ resetParticular1Gen 1 ℓ κ δ 0) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rp1_prefactor_delta_zero ℓ).mul
    (((tendsto_const_nhds (x := Real.exp (ℓ - 0))).div
      (tendsto_lambda1Minus_delta_zero ℓ κ) hκ).sub
      ((tendsto_const_nhds (x := Real.exp 0)).div (tendsto_lambda1Plus_delta_zero ℓ κ) hκ))
  simpa [resetParticular1Gen_def] using h

private lemma tendsto_resetParticular1Gen_apex_zero (ℓ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun δ : ℝ ↦ resetParticular1Gen 1 ℓ κ δ (δ * ℓ)) (𝓝[>] 0) (𝓝 0) := by
  have he1 : Tendsto (fun δ : ℝ ↦ Real.exp (ℓ - δ * ℓ)) (𝓝[>] 0) (𝓝 (Real.exp ℓ)) := by
    have h : Continuous fun δ : ℝ ↦ Real.exp (ℓ - δ * ℓ) := by continuity
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have he2 : Tendsto (fun δ : ℝ ↦ Real.exp (δ * ℓ)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun δ : ℝ ↦ Real.exp (δ * ℓ) := by continuity
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (tendsto_rp1_prefactor_delta_zero ℓ).mul
    ((he1.div (tendsto_lambda1Minus_delta_zero ℓ κ) hκ).sub
      (he2.div (tendsto_lambda1Plus_delta_zero ℓ κ) hκ))
  simpa [resetParticular1Gen_def] using h

private lemma tendsto_resetParticular2Gen_length_zero
    (ℓ κ : ℝ) (hkm : κ - ℓ ≠ 0) (hkp : κ + ℓ ≠ 0) :
    Tendsto (fun δ : ℝ ↦ resetParticular2Gen 1 ℓ κ δ ℓ) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) * (Real.exp ℓ / (κ - ℓ) - 1 / (κ + ℓ)))) := by
  have h := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_rp2_prefactor_delta_zero ℓ)).mul
    (((tendsto_const_nhds (x := Real.exp ℓ)).div (tendsto_lambda2Minus_delta_zero ℓ κ) hkm).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_lambda2Plus_delta_zero ℓ κ) hkp))
  simpa [resetParticular2Gen_def] using h

private lemma tendsto_resetParticular2Gen_apex_zero
    (ℓ κ : ℝ) (hkm : κ - ℓ ≠ 0) (hkp : κ + ℓ ≠ 0) :
    Tendsto (fun δ : ℝ ↦ resetParticular2Gen 1 ℓ κ δ (δ * ℓ)) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) * (1 / (κ - ℓ) - Real.exp ℓ / (κ + ℓ)))) := by
  have he1 : Tendsto (fun δ : ℝ ↦ Real.exp (δ * ℓ)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun δ : ℝ ↦ Real.exp (δ * ℓ) := by continuity
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have he2 : Tendsto (fun δ : ℝ ↦ Real.exp (ℓ - δ * ℓ)) (𝓝[>] 0) (𝓝 (Real.exp ℓ)) := by
    have h : Continuous fun δ : ℝ ↦ Real.exp (ℓ - δ * ℓ) := by continuity
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_rp2_prefactor_delta_zero ℓ)).mul
    ((he1.div (tendsto_lambda2Minus_delta_zero ℓ κ) hkm).sub
      (he2.div (tendsto_lambda2Plus_delta_zero ℓ κ) hkp))
  simpa [resetParticular2Gen_def] using h

private lemma tendsto_rp1Int_delta_zero (ℓ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun δ : ℝ ↦
      (1 / 2 : ℝ) * (δ * ℓ / (Real.exp ℓ - 1)) *
        ((Real.exp ℓ - Real.exp ((1 - δ) * ℓ)) / lambda1Minus ℓ κ δ -
          (Real.exp (δ * ℓ) - 1) / lambda1Plus ℓ κ δ)) (𝓝[>] 0) (𝓝 0) := by
  have he1 : Tendsto (fun δ : ℝ ↦ Real.exp ℓ - Real.exp ((1 - δ) * ℓ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun δ : ℝ ↦ Real.exp ℓ - Real.exp ((1 - δ) * ℓ) := by continuity
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have he2 : Tendsto (fun δ : ℝ ↦ Real.exp (δ * ℓ) - 1) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun δ : ℝ ↦ Real.exp (δ * ℓ) - 1 := by continuity
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using (tendsto_rp1_prefactor_delta_zero ℓ).mul
    ((he1.div (tendsto_lambda1Minus_delta_zero ℓ κ) hκ).sub
      (he2.div (tendsto_lambda1Plus_delta_zero ℓ κ) hκ))

private lemma tendsto_resetDeltaB_delta_zero_of_ne {ℓ κ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hne : κ ≠ ℓ) :
    Tendsto (fun δ : ℝ ↦ resetDeltaB 1 ℓ κ δ) (𝓝[>] 0)
      (𝓝 ((-(Real.exp (-κ) *
        ((1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) * (Real.exp ℓ / (κ - ℓ) - 1 / (κ + ℓ)))) +
        ((1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) * (1 / (κ - ℓ) - Real.exp ℓ / (κ + ℓ)))) /
        (1 - Real.exp (-κ)))) := by
  have hkm : κ - ℓ ≠ 0 := sub_ne_zero.mpr hne
  have hkp : κ + ℓ ≠ 0 := by positivity
  have h1m_lim := tendsto_lambda1Minus_delta_zero ℓ κ
  have h2m_lim := tendsto_lambda2Minus_delta_zero ℓ κ
  have hrp10 := tendsto_resetParticular1Gen_zero_zero ℓ hκ.ne'
  have hrp1a := tendsto_resetParticular1Gen_apex_zero ℓ hκ.ne'
  have hrp2L := tendsto_resetParticular2Gen_length_zero ℓ κ hkm hkp
  have hrp2a := tendsto_resetParticular2Gen_apex_zero ℓ κ hkm hkp
  have haux : Tendsto (fun δ : ℝ ↦
      (Real.exp (-κ) * (resetParticular1Gen 1 ℓ κ δ 0 - resetParticular2Gen 1 ℓ κ δ ℓ) -
        (resetParticular1Gen 1 ℓ κ δ (δ * ℓ) - resetParticular2Gen 1 ℓ κ δ (δ * ℓ))) /
        (1 - Real.exp (-κ))) (𝓝[>] 0)
      (𝓝 ((-(Real.exp (-κ) *
        ((1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) * (Real.exp ℓ / (κ - ℓ) - 1 / (κ + ℓ)))) +
        ((1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) * (1 / (κ - ℓ) - Real.exp ℓ / (κ + ℓ)))) /
        (1 - Real.exp (-κ)))) := by
    have hn := ((tendsto_const_nhds (x := Real.exp (-κ))).mul (hrp10.sub hrp2L)).sub
      (hrp1a.sub hrp2a)
    simpa using hn.div_const (1 - Real.exp (-κ))
  refine haux.congr' ?_
  filter_upwards [h1m_lim.eventually_ne hκ.ne', h2m_lim.eventually_ne hkm] with δ h1m h2m
  rw [resetDeltaB_def, resetParticular1_eq_gen h1m, resetParticular1_eq_gen h1m,
    resetParticular2_eq_gen h2m, resetParticular2_eq_gen h2m]

private lemma tendsto_resetDeltaB_delta_zero_diag {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun δ ↦ resetDeltaB 1 ℓ ℓ δ) (𝓝[>] 0)
      (𝓝 ((2 * ℓ + Real.exp (-ℓ) - Real.exp ℓ) /
        (4 * (Real.exp ℓ - 1) * (1 - Real.exp (-ℓ))))) := by
  have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
  have h1mel : 1 - Real.exp (-ℓ) ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-ℓ)).mp (neg_ne_zero.mpr hℓ.ne')))
  have hrp10 := tendsto_resetParticular1Gen_zero_zero ℓ hℓ.ne'
  have hrp1a := tendsto_resetParticular1Gen_apex_zero ℓ hℓ.ne'
  have hrp2_comb : Tendsto (fun δ : ℝ ↦
      ((1 - δ) / (2 * (Real.exp ℓ - 1))) * ((Real.exp (δ * ℓ) - 1) / δ) +
        ((1 - δ) / (2 * (Real.exp ℓ - 1) * (2 - δ))) *
          (Real.exp (-ℓ) - Real.exp (ℓ - δ * ℓ)))
      (𝓝[>] 0)
      (𝓝 (ℓ / (2 * (Real.exp ℓ - 1)) +
        (Real.exp (-ℓ) - Real.exp ℓ) / (4 * (Real.exp ℓ - 1)))) := by
    have h1d : Tendsto (fun δ : ℝ ↦ (1 - δ) / (2 * (Real.exp ℓ - 1))) (𝓝[>] 0)
        (𝓝 (1 / (2 * (Real.exp ℓ - 1)))) := by
      have h : Continuous fun δ : ℝ ↦ (1 - δ) / (2 * (Real.exp ℓ - 1)) := by continuity
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2d : Tendsto (fun δ : ℝ ↦ (1 - δ) / (2 * (Real.exp ℓ - 1) * (2 - δ))) (𝓝[>] 0)
        (𝓝 (1 / (4 * (Real.exp ℓ - 1)))) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ (1 - δ) / (2 * (Real.exp ℓ - 1) * (2 - δ))) 0 :=
        continuousAt_const.sub continuousAt_id |>.div
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by positivity)
      simpa [show (2 : ℝ) * (Real.exp ℓ - 1) * 2 = 4 * (Real.exp ℓ - 1) by ring] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have he_diff : Tendsto (fun δ : ℝ ↦ Real.exp (-ℓ) - Real.exp (ℓ - δ * ℓ)) (𝓝[>] 0)
        (𝓝 (Real.exp (-ℓ) - Real.exp ℓ)) := by
      have h : Continuous fun δ : ℝ ↦ Real.exp (-ℓ) - Real.exp (ℓ - δ * ℓ) := by continuity
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := h1d.mul (tendsto_exp_mul_sub_one_div ℓ)
    have h2 := h2d.mul he_diff
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.add h2
  have hnum_lim : Tendsto (fun δ : ℝ ↦
      Real.exp (-ℓ) * resetParticular1Gen 1 ℓ ℓ δ 0 - resetParticular1Gen 1 ℓ ℓ δ (δ * ℓ) +
        (((1 - δ) / (2 * (Real.exp ℓ - 1))) * ((Real.exp (δ * ℓ) - 1) / δ) +
          ((1 - δ) / (2 * (Real.exp ℓ - 1) * (2 - δ))) *
            (Real.exp (-ℓ) - Real.exp (ℓ - δ * ℓ))))
      (𝓝[>] 0)
      (𝓝 (ℓ / (2 * (Real.exp ℓ - 1)) +
        (Real.exp (-ℓ) - Real.exp ℓ) / (4 * (Real.exp ℓ - 1)))) := by
    have h1 := (tendsto_const_nhds (x := Real.exp (-ℓ))).mul hrp10 |>.sub hrp1a
    simpa using h1.add hrp2_comb
  have hfull := hnum_lim.div_const (1 - Real.exp (-ℓ))
  have htarget : (ℓ / (2 * (Real.exp ℓ - 1)) +
      (Real.exp (-ℓ) - Real.exp ℓ) / (4 * (Real.exp ℓ - 1))) / (1 - Real.exp (-ℓ)) =
      (2 * ℓ + Real.exp (-ℓ) - Real.exp ℓ) / (4 * (Real.exp ℓ - 1) * (1 - Real.exp (-ℓ))) := by
    field_simp [heℓ, h1mel]; ring
  rw [htarget] at hfull
  refine hfull.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with δ hδ0 hδ1
  have hδ0' : 0 < δ := hδ0
  have hδ1' : δ < 1 := hδ1
  have h1m : lambda1Minus ℓ ℓ δ ≠ 0 := by
    rw [lambda1Minus_def, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]
    exact (mul_pos (sub_pos.mpr hδ1') hℓ).ne'
  have h2m : lambda2Minus ℓ ℓ δ ≠ 0 := by
    rw [lambda2Minus_def]; exact (by nlinarith : ℓ - (1 - δ) * ℓ ≠ 0)
  have h2md : 2 - δ ≠ 0 := by linarith
  rw [resetDeltaB_def, resetParticular1_eq_gen h1m, resetParticular1_eq_gen h1m,
    resetParticular2_eq_gen h2m, resetParticular2_eq_gen h2m,
    resetParticular2Gen_def, resetParticular2Gen_def, lambda2Minus_def, lambda2Plus_def, sub_self,
    Real.exp_zero]
  have hl2m : ℓ - (1 - δ) * ℓ = δ * ℓ := by ring
  have hl2p : ℓ + (1 - δ) * ℓ = (2 - δ) * ℓ := by ring
  rw [hl2m, hl2p]
  have hstep : Real.exp (-ℓ) * ((1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
        (Real.exp ℓ / (δ * ℓ) - 1 / ((2 - δ) * ℓ))) -
      (1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
        (Real.exp (δ * ℓ) / (δ * ℓ) - Real.exp (ℓ - δ * ℓ) / ((2 - δ) * ℓ)) =
      -(((1 - δ) / (2 * (Real.exp ℓ - 1))) * ((Real.exp (δ * ℓ) - 1) / δ) +
        ((1 - δ) / (2 * (Real.exp ℓ - 1) * (2 - δ))) *
          (Real.exp (-ℓ) - Real.exp (ℓ - δ * ℓ))) := by
    rw [Real.exp_neg]
    field_simp [hℓ.ne', hδ0'.ne', h2md, heℓ, (Real.exp_pos ℓ).ne']
    ring
  have hnum_eq : Real.exp (-ℓ) * (resetParticular1Gen 1 ℓ ℓ δ 0 -
        ((1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
          (Real.exp ℓ / (δ * ℓ) - 1 / ((2 - δ) * ℓ)))) -
      (resetParticular1Gen 1 ℓ ℓ δ (δ * ℓ) -
        ((1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
          (Real.exp (δ * ℓ) / (δ * ℓ) - Real.exp (ℓ - δ * ℓ) / ((2 - δ) * ℓ)))) =
      Real.exp (-ℓ) * resetParticular1Gen 1 ℓ ℓ δ 0 - resetParticular1Gen 1 ℓ ℓ δ (δ * ℓ) +
        (((1 - δ) / (2 * (Real.exp ℓ - 1))) * ((Real.exp (δ * ℓ) - 1) / δ) +
          ((1 - δ) / (2 * (Real.exp ℓ - 1) * (2 - δ))) *
            (Real.exp (-ℓ) - Real.exp (ℓ - δ * ℓ))) := by
    calc _ = Real.exp (-ℓ) * resetParticular1Gen 1 ℓ ℓ δ 0 -
          resetParticular1Gen 1 ℓ ℓ δ (δ * ℓ) -
          (Real.exp (-ℓ) * ((1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
            (Real.exp ℓ / (δ * ℓ) - 1 / ((2 - δ) * ℓ))) -
          (1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
            (Real.exp (δ * ℓ) / (δ * ℓ) - Real.exp (ℓ - δ * ℓ) / ((2 - δ) * ℓ))) := by ring
      _ = _ := by rw [hstep]; ring
  rw [hnum_eq]

private lemma tendsto_normDiffProb_delta_zero_diag {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun δ ↦ normDiffProb ℓ ℓ δ) (𝓝[>] 0) (𝓝 (idealRatchetNormDiffProb ℓ ℓ)) := by
  have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
  have h1mel : 1 - Real.exp (-ℓ) ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-ℓ)).mp (neg_ne_zero.mpr hℓ.ne')))
  let dB₀ : ℝ :=
    (2 * ℓ + Real.exp (-ℓ) - Real.exp ℓ) / (4 * (Real.exp ℓ - 1) * (1 - Real.exp (-ℓ)))
  have hdB_lim : Tendsto (fun δ ↦ resetDeltaB 1 ℓ ℓ δ) (𝓝[>] 0) (𝓝 dB₀) :=
    tendsto_resetDeltaB_delta_zero_diag hℓ
  have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hrp10 := tendsto_resetParticular1Gen_zero_zero ℓ hℓ.ne'
  have hrp1Int_lim := tendsto_rp1Int_delta_zero ℓ hℓ.ne'
  have hr1_lim : Tendsto (fun δ : ℝ ↦ resetProb1 1 ℓ ℓ δ) (𝓝[>] 0) (𝓝 0) := by
    have hB1 : Tendsto (fun δ : ℝ ↦ resetConstB1 1 ℓ ℓ δ) (𝓝[>] 0) (𝓝 0) := by
      simpa [resetConstB1_def] using hid.mul hdB_lim
    have hA1 : Tendsto (fun δ : ℝ ↦ resetConstA1 1 ℓ ℓ δ) (𝓝[>] 0) (𝓝 0) := by
      have hlim_aux : Tendsto (fun δ ↦ -resetParticular1Gen 1 ℓ ℓ δ 0 - resetConstB1 1 ℓ ℓ δ)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hrp10.neg.sub hB1
      refine hlim_aux.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with δ hδ1
      have hδ1' : δ < 1 := hδ1
      have h1m : lambda1Minus ℓ ℓ δ ≠ 0 := by
        rw [lambda1Minus_def, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]
        exact (mul_pos (sub_pos.mpr hδ1') hℓ).ne'
      rw [resetConstA1_def, resetParticular1_eq_gen h1m]
    have hlim_aux : Tendsto (fun δ : ℝ ↦
        (1 / 2 : ℝ) * (δ * ℓ / (Real.exp ℓ - 1)) *
            ((Real.exp ℓ - Real.exp ((1 - δ) * ℓ)) / lambda1Minus ℓ ℓ δ -
              (Real.exp (δ * ℓ) - 1) / lambda1Plus ℓ ℓ δ) +
          resetConstA1 1 ℓ ℓ δ * (δ * ℓ / ℓ) * (1 - Real.exp (-ℓ)) +
          resetConstB1 1 ℓ ℓ δ * (δ * ℓ)) (𝓝[>] 0) (𝓝 0) := by
      have hmid : Tendsto (fun δ : ℝ ↦ resetConstA1 1 ℓ ℓ δ * (δ * ℓ / ℓ) * (1 - Real.exp (-ℓ)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hA1.mul ((hid.mul tendsto_const_nhds).div_const ℓ)).mul tendsto_const_nhds
      have hright : Tendsto (fun δ : ℝ ↦ resetConstB1 1 ℓ ℓ δ * (δ * ℓ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hB1.mul (hid.mul tendsto_const_nhds)
      simpa using (hrp1Int_lim.add hmid).add hright
    refine hlim_aux.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with δ hδ0 hδ1
    have hδ0' : 0 < δ := hδ0
    have hδ1' : δ < 1 := hδ1
    have h1m : lambda1Minus ℓ ℓ δ ≠ 0 := by
      rw [lambda1Minus_def, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]
      exact (mul_pos (sub_pos.mpr hδ1') hℓ).ne'
    rw [resetProb1_eq hℓ.ne' hℓ.ne' hδ0'.ne', resetParticular1Integral_def,
      ite_eq_right_iff.mpr (fun heq ↦ False.elim (h1m heq))]
  have hB2 : Tendsto (fun δ : ℝ ↦ resetConstB2 1 ℓ ℓ δ) (𝓝[>] 0) (𝓝 (-dB₀)) := by
    have h1d : Tendsto (fun δ : ℝ ↦ -(1 - δ)) (𝓝[>] 0) (𝓝 (-1)) := by
      have h : Continuous fun δ : ℝ ↦ -(1 - δ) := by continuity
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [resetConstB2_def] using h1d.mul hdB_lim
  let r₀ : ℝ :=
    1 / 2 - ℓ / (2 * (Real.exp ℓ - 1)) - 1 / 4 + (1 - Real.exp (-ℓ)) / (4 * (Real.exp ℓ - 1)) +
      (1 - Real.exp (-ℓ)) * dB₀ - dB₀ * ℓ
  have hr2_lim : Tendsto (fun δ : ℝ ↦ resetProb2 1 ℓ ℓ δ) (𝓝[>] 0) (𝓝 r₀) := by
    have ht1 : Tendsto (fun δ : ℝ ↦ (1 - δ) / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have h : Continuous fun δ : ℝ ↦ (1 - δ) / 2 := by continuity
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun δ : ℝ ↦
        (1 / 2 : ℝ) * ((1 - δ) / (Real.exp ℓ - 1)) * ((Real.exp (δ * ℓ) - 1) / δ))
        (𝓝[>] 0) (𝓝 (ℓ / (2 * (Real.exp ℓ - 1)))) := by
      have hc : Tendsto (fun δ : ℝ ↦ (1 / 2 : ℝ) * ((1 - δ) / (Real.exp ℓ - 1))) (𝓝[>] 0)
          (𝓝 (1 / (2 * (Real.exp ℓ - 1)))) := by
        have h : Continuous fun δ : ℝ ↦ (1 / 2 : ℝ) * ((1 - δ) / (Real.exp ℓ - 1)) := by
          continuity
        simpa [mul_comm, div_eq_mul_inv] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        hc.mul (tendsto_exp_mul_sub_one_div ℓ)
    have ht3 : Tendsto (fun δ : ℝ ↦
        (1 / 2 : ℝ) * ((1 - δ) / (Real.exp ℓ - 1)) *
          ((Real.exp ((1 - δ) * ℓ) - 1) / (2 - δ))) (𝓝[>] 0) (𝓝 (1 / 4)) := by
      have hc : ContinuousAt (fun δ : ℝ ↦
          (1 / 2 : ℝ) * ((1 - δ) / (Real.exp ℓ - 1)) *
            ((Real.exp ((1 - δ) * ℓ) - 1) / (2 - δ))) 0 :=
        ((continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div_const _)).mul
          ((((continuousAt_const.sub continuousAt_id).mul_const _).rexp.sub continuousAt_const).div
            (continuousAt_const.sub continuousAt_id) (by norm_num)))
      have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      have hv : (1 / 2 : ℝ) * ((1 - 0) / (Real.exp ℓ - 1)) *
          ((Real.exp ((1 - 0) * ℓ) - 1) / (2 - 0)) = 1 / 4 := by
        rw [sub_zero, one_mul]; field_simp [heℓ]; norm_num
      rwa [hv] at hlim
    have ht4 : Tendsto (fun δ : ℝ ↦
        (1 - δ) ^ 2 * (1 - Real.exp (-ℓ)) / (2 * (2 - δ) * (Real.exp ℓ - 1)))
        (𝓝[>] 0) (𝓝 ((1 - Real.exp (-ℓ)) / (4 * (Real.exp ℓ - 1)))) := by
      have hc : ContinuousAt (fun δ : ℝ ↦
          (1 - δ) ^ 2 * (1 - Real.exp (-ℓ)) / (2 * (2 - δ) * (Real.exp ℓ - 1))) 0 :=
        (((continuousAt_const.sub continuousAt_id).pow 2).mul continuousAt_const).div
          ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul continuousAt_const)
          (by positivity)
      simpa [show (2 : ℝ) * 2 * (Real.exp ℓ - 1) = 4 * (Real.exp ℓ - 1) by ring] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have ht5 : Tendsto (fun δ : ℝ ↦ (1 - δ) * (1 - Real.exp (-ℓ)) * resetConstB2 1 ℓ ℓ δ)
        (𝓝[>] 0) (𝓝 (-((1 - Real.exp (-ℓ)) * dB₀))) := by
      have hc : Tendsto (fun δ : ℝ ↦ (1 - δ) * (1 - Real.exp (-ℓ))) (𝓝[>] 0)
          (𝓝 (1 - Real.exp (-ℓ))) := by
        have h : Continuous fun δ : ℝ ↦ (1 - δ) * (1 - Real.exp (-ℓ)) := by continuity
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      have h := hc.mul hB2
      simpa [mul_neg] using h
    have ht6 : Tendsto (fun δ : ℝ ↦ resetConstB2 1 ℓ ℓ δ * ((1 - δ) * ℓ))
        (𝓝[>] 0) (𝓝 (-(dB₀ * ℓ))) := by
      have hc : Tendsto (fun δ : ℝ ↦ (1 - δ) * ℓ) (𝓝[>] 0) (𝓝 ℓ) := by
        have h : Continuous fun δ : ℝ ↦ (1 - δ) * ℓ := by continuity
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [neg_mul] using hB2.mul hc
    have hcomb := ((((ht1.sub ht2).sub ht3).add ht4).sub ht5).add ht6
    have hr0_eq : 1 / 2 - ℓ / (2 * (Real.exp ℓ - 1)) - 1 / 4 +
        (1 - Real.exp (-ℓ)) / (4 * (Real.exp ℓ - 1)) - -((1 - Real.exp (-ℓ)) * dB₀) + -(dB₀ * ℓ) =
        r₀ := by dsimp [r₀]; ring
    rw [hr0_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with δ hδ0 hδ1
    have hδ0' : 0 < δ := hδ0
    have hδ1' : δ < 1 := hδ1
    have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1').ne'
    have h2m : lambda2Minus ℓ ℓ δ ≠ 0 := by
      rw [lambda2Minus_def]; exact (by nlinarith : ℓ - (1 - δ) * ℓ ≠ 0)
    have h2md : 2 - δ ≠ 0 := by linarith
    have he_a : Real.exp (-ℓ / (1 - δ)) * Real.exp (ℓ / (1 - δ)) = 1 := by
      rw [← Real.exp_add, show -ℓ / (1 - δ) + ℓ / (1 - δ) = 0 by ring, Real.exp_zero]
    have he_b : Real.exp (-ℓ / (1 - δ)) * Real.exp (δ * ℓ / (1 - δ)) = Real.exp (-ℓ) := by
      rw [← Real.exp_add]; congr 1; field_simp [h1δ]; ring
    rw [resetProb2_eq hℓ.ne' hℓ.ne' h1δ, resetParticular2Integral_def,
      ite_eq_right_iff.mpr (fun heq ↦ False.elim (h2m heq)),
      resetConstA2_def, resetParticular2_eq_gen h2m, resetParticular2Gen_def,
      lambda2Minus_def, lambda2Plus_def, sub_self, Real.exp_zero]
    have hl2m : ℓ - (1 - δ) * ℓ = δ * ℓ := by ring
    have hl2p : ℓ + (1 - δ) * ℓ = (2 - δ) * ℓ := by ring
    rw [hl2m, hl2p]
    have hlin : (Real.exp (-ℓ / (1 - δ)) * (-((1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
          (Real.exp ℓ / (δ * ℓ) - 1 / ((2 - δ) * ℓ))) - resetConstB2 1 ℓ ℓ δ)) *
        ((1 - δ) * ℓ / ℓ) * (Real.exp (ℓ / (1 - δ)) - Real.exp (δ * ℓ / (1 - δ))) =
        (1 - δ) * (1 - Real.exp (-ℓ)) * (-((1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
          (Real.exp ℓ / (δ * ℓ) - 1 / ((2 - δ) * ℓ))) - resetConstB2 1 ℓ ℓ δ) := by
      have hr : Real.exp (-ℓ / (1 - δ)) *
          (Real.exp (ℓ / (1 - δ)) - Real.exp (δ * ℓ / (1 - δ))) = 1 - Real.exp (-ℓ) := by
        linear_combination he_a - he_b
      rw [mul_div_cancel_right₀ (1 - δ) hℓ.ne']
      linear_combination (1 - δ) * (-((1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
        (Real.exp ℓ / (δ * ℓ) - 1 / ((2 - δ) * ℓ))) - resetConstB2 1 ℓ ℓ δ) * hr
    rw [hlin, Real.exp_neg]
    field_simp [hℓ.ne', hδ0'.ne', h2md, heℓ, (Real.exp_pos ℓ).ne']
    ring
  have h1r0 : 1 + r₀ =
      (4 * ℓ + ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2)) / (4 * ℓ) := by
    have hr0_simp : r₀ = -dB₀ * ℓ := by
      have hpart : 1 / 2 - ℓ / (2 * (Real.exp ℓ - 1)) - 1 / 4 +
          (1 - Real.exp (-ℓ)) / (4 * (Real.exp ℓ - 1)) + (1 - Real.exp (-ℓ)) * dB₀ = 0 := by
        dsimp only [dB₀]
        field_simp [heℓ, h1mel]
        ring
      dsimp only [r₀]
      linarith
    rw [hr0_simp, show dB₀ = -(Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2) / 4 from
      dB_diag_eq hℓ]
    field_simp [hℓ.ne']
  have hf := coth_sub_div_sinh_sq_pos (half_pos hℓ)
  have hden_ne : 1 + r₀ ≠ 0 := by rw [h1r0]; positivity
  have hr_lim : Tendsto (fun δ : ℝ ↦ 1 + (resetProb1 1 ℓ ℓ δ + resetProb2 1 ℓ ℓ δ))
      (𝓝[>] 0) (𝓝 (1 + r₀)) := by
    simpa only [zero_add] using tendsto_const_nhds.add (hr1_lim.add hr2_lim)
  have hp_tend : Tendsto (fun δ : ℝ ↦ normDiffProb ℓ ℓ δ) (𝓝[>] 0) (𝓝 (1 / (1 + r₀))) := by
    simpa only [normDiffProb_def, resetProb_def, one_div] using hr_lim.inv₀ hden_ne
  have heq_target : 1 / (1 + r₀) = idealRatchetNormDiffProb ℓ ℓ := by
    rw [h1r0, one_div_div, idealRatchetNormDiffProb_diag]
  rwa [heq_target] at hp_tend

private lemma tendsto_normNetCurrent_delta_zero_diag {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun δ ↦ normNetCurrent ℓ ℓ δ) (𝓝[>] 0) (𝓝 (idealRatchetCurrent ℓ ℓ)) := by
  let dB₀ : ℝ :=
    (2 * ℓ + Real.exp (-ℓ) - Real.exp ℓ) / (4 * (Real.exp ℓ - 1) * (1 - Real.exp (-ℓ)))
  have hp := tendsto_normDiffProb_delta_zero_diag hℓ
  have hdB := tendsto_resetDeltaB_delta_zero_diag hℓ
  have hcur : Tendsto (fun δ : ℝ ↦ normNetCurrent ℓ ℓ δ) (𝓝[>] 0)
      (𝓝 (-(ℓ / ℓ) * (idealRatchetNormDiffProb ℓ ℓ * dB₀))) := by
    have hprod := (tendsto_const_nhds (x := -(ℓ / ℓ))).mul (hp.mul hdB)
    refine hprod.congr fun δ ↦ ?_
    have hmul := resetDeltaB_mul_left (normDiffProb ℓ ℓ δ) 1 ℓ ℓ δ
    rw [mul_one] at hmul
    rw [normNetCurrent_def, hmul]
  have heq : -(ℓ / ℓ) * (idealRatchetNormDiffProb ℓ ℓ * dB₀) = idealRatchetCurrent ℓ ℓ := by
    rw [idealRatchetNormDiffProb_diag, idealRatchetCurrent_diag,
      show dB₀ = -(Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2) / 4 from dB_diag_eq hℓ,
      div_self hℓ.ne']
    ring
  rwa [heq] at hcur

/-- Ideal-ratchet limit $\delta \to 0^+$ of $p_D(\ell, \kappa, \delta)$ (`main.tex:434, 503`). -/
theorem tendsto_normDiffProb_delta_zero {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    Tendsto (fun δ ↦ normDiffProb ℓ κ δ) (𝓝[>] 0) (𝓝 (idealRatchetNormDiffProb ℓ κ)) := by
  by_cases hne : κ = ℓ
  · subst hne; exact tendsto_normDiffProb_delta_zero_diag hℓ
  have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
  have heκ1 : Real.exp κ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)).ne'
  have h1mek : 1 - Real.exp (-κ) ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-κ)).mp (neg_ne_zero.mpr hκ.ne')))
  have hkm : κ - ℓ ≠ 0 := sub_ne_zero.mpr hne
  have hkp : κ + ℓ ≠ 0 := by positivity
  have hkl : κ ^ 2 - ℓ ^ 2 ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp (by linear_combination h : (κ - ℓ) * (κ + ℓ) = 0) with h1 | h2
    · exact hne (sub_eq_zero.mp h1)
    · linarith
  have hden := idealRatchetDenom_ne_zero hℓ hκ hne
  let L₁ : ℝ := (1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) * (Real.exp ℓ / (κ - ℓ) - 1 / (κ + ℓ))
  let L₂ : ℝ := (1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) * (1 / (κ - ℓ) - Real.exp ℓ / (κ + ℓ))
  let dB₀ : ℝ := (-(Real.exp (-κ) * L₁) + L₂) / (1 - Real.exp (-κ))
  let rp2Int₀ : ℝ :=
    (1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) *
      ((Real.exp ℓ - 1) / (κ - ℓ) - (Real.exp ℓ - 1) / (κ + ℓ))
  let r₀ : ℝ := rp2Int₀ + Real.exp (-κ) * (-L₁ + dB₀) * (ℓ / κ) * (Real.exp κ - 1) - dB₀ * ℓ
  have hid_nhds : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1m_lim := tendsto_lambda1Minus_delta_zero ℓ κ
  have h2m_lim := tendsto_lambda2Minus_delta_zero ℓ κ
  have h2p_lim := tendsto_lambda2Plus_delta_zero ℓ κ
  have hrp10_lim := tendsto_resetParticular1Gen_zero_zero ℓ hκ.ne'
  have hrp2L_lim : Tendsto (fun δ : ℝ ↦ resetParticular2Gen 1 ℓ κ δ ℓ) (𝓝[>] 0) (𝓝 L₁) :=
    tendsto_resetParticular2Gen_length_zero ℓ κ hkm hkp
  have hdB_lim : Tendsto (fun δ : ℝ ↦ resetDeltaB 1 ℓ κ δ) (𝓝[>] 0) (𝓝 dB₀) :=
    tendsto_resetDeltaB_delta_zero_of_ne hℓ hκ hne
  have hrp1Int_lim := tendsto_rp1Int_delta_zero ℓ hκ.ne'
  have hrp2Int_lim : Tendsto (fun δ : ℝ ↦
      (1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
        ((Real.exp ℓ - Real.exp (δ * ℓ)) / lambda2Minus ℓ κ δ -
          (Real.exp ((1 - δ) * ℓ) - 1) / lambda2Plus ℓ κ δ)) (𝓝[>] 0) (𝓝 rp2Int₀) := by
    have he1 : Tendsto (fun δ : ℝ ↦ Real.exp ℓ - Real.exp (δ * ℓ)) (𝓝[>] 0)
        (𝓝 (Real.exp ℓ - 1)) := by
      have h : Continuous fun δ : ℝ ↦ Real.exp ℓ - Real.exp (δ * ℓ) := by continuity
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have he2 : Tendsto (fun δ : ℝ ↦ Real.exp ((1 - δ) * ℓ) - 1) (𝓝[>] 0)
        (𝓝 (Real.exp ℓ - 1)) := by
      have h : Continuous fun δ : ℝ ↦ Real.exp ((1 - δ) * ℓ) - 1 := by continuity
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_rp2_prefactor_delta_zero ℓ)).mul
      ((he1.div h2m_lim hkm).sub (he2.div h2p_lim hkp))
    simpa [rp2Int₀] using h
  have hr1_lim : Tendsto (fun δ : ℝ ↦ resetProb1 1 ℓ κ δ) (𝓝[>] 0) (𝓝 0) := by
    have hB1 : Tendsto (fun δ : ℝ ↦ resetConstB1 1 ℓ κ δ) (𝓝[>] 0) (𝓝 0) := by
      simpa [resetConstB1_def] using hid_nhds.mul hdB_lim
    have hA1 : Tendsto (fun δ : ℝ ↦ resetConstA1 1 ℓ κ δ) (𝓝[>] 0) (𝓝 0) := by
      have hlim_aux : Tendsto (fun δ ↦ -resetParticular1Gen 1 ℓ κ δ 0 - resetConstB1 1 ℓ κ δ)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hrp10_lim.neg.sub hB1
      refine hlim_aux.congr' ?_
      filter_upwards [h1m_lim.eventually_ne hκ.ne'] with δ h1m
      rw [resetConstA1_def, resetParticular1_eq_gen h1m]
    have hlim_aux : Tendsto (fun δ : ℝ ↦
        (1 / 2 : ℝ) * (δ * ℓ / (Real.exp ℓ - 1)) *
            ((Real.exp ℓ - Real.exp ((1 - δ) * ℓ)) / lambda1Minus ℓ κ δ -
              (Real.exp (δ * ℓ) - 1) / lambda1Plus ℓ κ δ) +
          resetConstA1 1 ℓ κ δ * (δ * ℓ / κ) * (1 - Real.exp (-κ)) +
          resetConstB1 1 ℓ κ δ * (δ * ℓ)) (𝓝[>] 0) (𝓝 0) := by
      have hmid : Tendsto (fun δ : ℝ ↦ resetConstA1 1 ℓ κ δ * (δ * ℓ / κ) * (1 - Real.exp (-κ)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hA1.mul ((hid_nhds.mul tendsto_const_nhds).div_const κ)).mul tendsto_const_nhds
      have hright : Tendsto (fun δ : ℝ ↦ resetConstB1 1 ℓ κ δ * (δ * ℓ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hB1.mul (hid_nhds.mul tendsto_const_nhds)
      simpa using (hrp1Int_lim.add hmid).add hright
    refine hlim_aux.congr' ?_
    filter_upwards [self_mem_nhdsWithin, h1m_lim.eventually_ne hκ.ne'] with δ hδ0' h1m
    rw [resetProb1_eq hℓ.ne' hκ.ne' (ne_of_gt hδ0'), resetParticular1Integral_def,
      ite_eq_right_iff.mpr (fun heq ↦ False.elim (h1m heq))]
  have hr2_lim : Tendsto (fun δ : ℝ ↦ resetProb2 1 ℓ κ δ) (𝓝[>] 0) (𝓝 r₀) := by
    have hB2 : Tendsto (fun δ : ℝ ↦ resetConstB2 1 ℓ κ δ) (𝓝[>] 0) (𝓝 (-dB₀)) := by
      have h1d : Tendsto (fun δ : ℝ ↦ -(1 - δ)) (𝓝[>] 0) (𝓝 (-1)) := by
        have h : Continuous fun δ : ℝ ↦ -(1 - δ) := by continuity
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [resetConstB2_def] using h1d.mul hdB_lim
    have hA2 : Tendsto (fun δ : ℝ ↦ resetConstA2 1 ℓ κ δ)
        (𝓝[>] 0) (𝓝 (Real.exp (-κ) * (-L₁ + dB₀))) := by
      have he_k : Tendsto (fun δ : ℝ ↦ Real.exp (-κ / (1 - δ))) (𝓝[>] 0) (𝓝 (Real.exp (-κ))) := by
        have hc : ContinuousAt (fun δ : ℝ ↦ Real.exp (-κ / (1 - δ))) 0 :=
          ContinuousAt.rexp (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
            (by norm_num))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have haux : Tendsto (fun δ : ℝ ↦
          Real.exp (-κ / (1 - δ)) * (-resetParticular2Gen 1 ℓ κ δ ℓ - resetConstB2 1 ℓ κ δ))
          (𝓝[>] 0) (𝓝 (Real.exp (-κ) * (-L₁ + dB₀))) := by
        simpa [sub_neg_eq_add] using he_k.mul (hrp2L_lim.neg.sub hB2)
      refine haux.congr' ?_
      filter_upwards [h2m_lim.eventually_ne hkm] with δ h2m
      rw [resetConstA2_def, resetParticular2_eq_gen h2m]
    have hlim_aux : Tendsto (fun δ : ℝ ↦
        (1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
            ((Real.exp ℓ - Real.exp (δ * ℓ)) / lambda2Minus ℓ κ δ -
              (Real.exp ((1 - δ) * ℓ) - 1) / lambda2Plus ℓ κ δ) +
          resetConstA2 1 ℓ κ δ * ((1 - δ) * ℓ / κ) *
            (Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ))) +
          resetConstB2 1 ℓ κ δ * ((1 - δ) * ℓ)) (𝓝[>] 0) (𝓝 r₀) := by
      have h1d : Tendsto (fun δ : ℝ ↦ (1 - δ) * ℓ / κ) (𝓝[>] 0) (𝓝 (ℓ / κ)) := by
        have h : Continuous fun δ : ℝ ↦ (1 - δ) * ℓ / κ := by continuity
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      have h1dℓ : Tendsto (fun δ : ℝ ↦ (1 - δ) * ℓ) (𝓝[>] 0) (𝓝 ℓ) := by
        have h : Continuous fun δ : ℝ ↦ (1 - δ) * ℓ := by continuity
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      have he_diff : Tendsto (fun δ : ℝ ↦
          Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ))) (𝓝[>] 0) (𝓝 (Real.exp κ - 1)) := by
        have hc : ContinuousAt (fun δ : ℝ ↦
            Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ))) 0 :=
          (ContinuousAt.rexp (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
            (by norm_num))).sub
            (ContinuousAt.rexp ((continuousAt_id.mul continuousAt_const).div
              (continuousAt_const.sub continuousAt_id) (by norm_num)))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hcomb := (hrp2Int_lim.add ((hA2.mul h1d).mul he_diff)).add (hB2.mul h1dℓ)
      simpa only [r₀, sub_eq_add_neg, neg_mul] using hcomb
    refine hlim_aux.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      h2m_lim.eventually_ne hkm] with δ hδ1' h2m
    rw [resetProb2_eq hℓ.ne' hκ.ne' (sub_pos.mpr hδ1').ne', resetParticular2Integral_def,
      ite_eq_right_iff.mpr (fun heq ↦ False.elim (h2m heq))]
  have h1r0 : 1 + r₀ =
      idealRatchetDenom ℓ κ / (2 * (κ ^ 2 - ℓ ^ 2) * (Real.exp κ - 1) * (Real.exp ℓ - 1)) := by
    have hekk : Real.exp (-κ) * Real.exp κ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hek_sub : 1 - Real.exp (-κ) = (Real.exp κ - 1) * Real.exp (-κ) := by
      rw [sub_mul, one_mul]; linarith
    dsimp only [r₀, rp2Int₀, dB₀, L₁, L₂]
    rw [idealRatchetDenom_def, hek_sub, Real.exp_neg]
    have heκ_ne : Real.exp κ ≠ 0 := Real.exp_ne_zero κ
    field_simp [hℓ.ne', hκ.ne', heℓ, heκ1, heκ_ne, h1mek, hkl, hkm, hkp]
    ring
  have hr_lim : Tendsto (fun δ : ℝ ↦ 1 + (resetProb1 1 ℓ κ δ + resetProb2 1 ℓ κ δ))
      (𝓝[>] 0) (𝓝 (1 + r₀)) := by
    simpa only [zero_add] using tendsto_const_nhds.add (hr1_lim.add hr2_lim)
  have hprod_ne : 2 * (κ ^ 2 - ℓ ^ 2) * (Real.exp κ - 1) * (Real.exp ℓ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hkl) heκ1) heℓ
  have hden_ne : 1 + r₀ ≠ 0 := by rw [h1r0]; exact div_ne_zero hden hprod_ne
  have hp_tend : Tendsto (fun δ : ℝ ↦ normDiffProb ℓ κ δ) (𝓝[>] 0) (𝓝 (1 / (1 + r₀))) := by
    simpa only [normDiffProb_def, resetProb_def, one_div] using hr_lim.inv₀ hden_ne
  have heq_target : 1 / (1 + r₀) = idealRatchetNormDiffProb ℓ κ := by
    rw [h1r0, one_div_div, idealRatchetNormDiffProb_of_ne hne]
  rwa [heq_target] at hp_tend

/-- Ideal-ratchet limit $\delta \to 0^+$ of $\tilde{J}(\ell, \kappa, \delta)$
(`eq:CurrentIdealRatchet`, Eq. `(26)`). -/
theorem tendsto_normNetCurrent_delta_zero {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    Tendsto (fun δ ↦ normNetCurrent ℓ κ δ) (𝓝[>] 0) (𝓝 (idealRatchetCurrent ℓ κ)) := by
  by_cases hne : κ = ℓ
  · subst hne; exact tendsto_normNetCurrent_delta_zero_diag hℓ
  have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
  have heκ1 : Real.exp κ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)).ne'
  have heκ_ne : Real.exp κ ≠ 0 := Real.exp_ne_zero κ
  have h1mek : 1 - Real.exp (-κ) ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-κ)).mp (neg_ne_zero.mpr hκ.ne')))
  have hkm : κ - ℓ ≠ 0 := sub_ne_zero.mpr hne
  have hkp : κ + ℓ ≠ 0 := by positivity
  have hkl : κ ^ 2 - ℓ ^ 2 ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp (by linear_combination h : (κ - ℓ) * (κ + ℓ) = 0) with h1 | h2
    · exact hne (sub_eq_zero.mp h1)
    · linarith
  let L₁ : ℝ := (1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) * (Real.exp ℓ / (κ - ℓ) - 1 / (κ + ℓ))
  let L₂ : ℝ := (1 / 2 : ℝ) * (ℓ / (Real.exp ℓ - 1)) * (1 / (κ - ℓ) - Real.exp ℓ / (κ + ℓ))
  let dB₀ : ℝ := (-(Real.exp (-κ) * L₁) + L₂) / (1 - Real.exp (-κ))
  have hdB_lim : Tendsto (fun δ : ℝ ↦ resetDeltaB 1 ℓ κ δ) (𝓝[>] 0) (𝓝 dB₀) :=
    tendsto_resetDeltaB_delta_zero_of_ne hℓ hκ hne
  have hp := tendsto_normDiffProb_delta_zero hℓ hκ
  have hcur : Tendsto (fun δ : ℝ ↦ normNetCurrent ℓ κ δ) (𝓝[>] 0)
      (𝓝 (-(κ / ℓ) * (idealRatchetNormDiffProb ℓ κ * dB₀))) := by
    have hprod := (tendsto_const_nhds (x := -(κ / ℓ))).mul (hp.mul hdB_lim)
    refine hprod.congr fun δ ↦ ?_
    have hmul := resetDeltaB_mul_left (normDiffProb ℓ κ δ) 1 ℓ κ δ
    rw [mul_one] at hmul
    rw [normNetCurrent_def, hmul]
  have heq : -(κ / ℓ) * (idealRatchetNormDiffProb ℓ κ * dB₀) = idealRatchetCurrent ℓ κ := by
    rw [idealRatchetCurrent_eq_form1 hℓ hκ hne, idealRatchetNormDiffProb_of_ne hne]
    dsimp only [dB₀, L₁, L₂]
    have hek_sub : 1 - Real.exp (-κ) = (Real.exp κ - 1) * Real.exp (-κ) := by
      rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hek_sub, Real.exp_neg]
    field_simp [hℓ.ne', hκ.ne', heℓ, heκ1, heκ_ne, hkm, hkp, hkl]
    ring
  rwa [heq] at hcur

/-- Opposite ideal-ratchet limit $\lim_{\delta \to 1^-} \tilde{J}(\ell, \kappa, \delta) =
-\tilde{J}_{\mathrm{ideal}}(\ell, \kappa)$ (`main.tex:437`). -/
theorem tendsto_normNetCurrent_delta_one {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    Tendsto (fun δ ↦ normNetCurrent ℓ κ δ) (𝓝[<] 1) (𝓝 (-idealRatchetCurrent ℓ κ)) := by
  have hmap : Tendsto (fun δ : ℝ ↦ 1 - δ) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Continuous fun δ : ℝ ↦ 1 - δ := by continuity
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact sub_pos.mpr hδ
  have hlim := ((tendsto_normNetCurrent_delta_zero hℓ hκ).comp hmap).neg
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with δ hδ0 hδ1
  dsimp only [Function.comp_apply]
  rw [normNetCurrent_reflect hℓ.ne' (ne_of_gt hδ0) (sub_pos.mpr hδ1).ne', neg_neg]

/-! ### Joint limit `(κ, δ) → (∞, 0+)` (`main.tex:439`) and drift speed `(27)` -/

/-- Joint maximum-current limit (`main.tex:439`):
$\lim_{(\kappa, \delta) \to (\infty, 0^+)} \tilde{J}(\ell, \kappa, \delta) = 1 / 2$. -/
theorem tendsto_normNetCurrent_atTop_nhdsGT {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun p : ℝ × ℝ ↦ normNetCurrent ℓ p.1 p.2) (atTop ×ˢ 𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hS : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  have hinst : Tendsto (fun δ : ℝ ↦ instResetCurrentLimit ℓ δ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ instResetCurrentLimit ℓ δ) 0 := by
      rw [funext (instResetCurrentLimit_def ℓ)]
      exact (Real.continuous_sinh.comp
        ((continuous_const.sub (continuous_const.mul continuous_id)).mul
          continuous_const |>.div_const _)).continuousAt.div_const _
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hval : instResetCurrentLimit ℓ 0 = 1 / 2 := by
      rw [instResetCurrentLimit_def, mul_zero, sub_zero, one_mul]
      field_simp [hS.ne']
    rwa [hval] at h0
  have herr_lim : Tendsto (fun κ : ℝ ↦
      24 * ℓ ^ 2 / κ +
        (2 * Real.exp (-κ) + 2 * ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2))))
      atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := 24 * ℓ ^ 2)).div_atTop tendsto_id).add
      (((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2).add
        ((tendsto_const_nhds (x := 2 * ℓ * Real.cosh (ℓ / 2))).div_atTop
          (tendsto_id.atTop_mul_const hS)))
    simpa using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_atTop] at herr_lim
  obtain ⟨K, hK⟩ := herr_lim (ε / 2) (half_pos hε)
  rw [Metric.tendsto_nhdsWithin_nhds] at hinst
  obtain ⟨r, hr_pos, hr⟩ := hinst (ε / 2) (half_pos hε)
  rw [Filter.Eventually, Filter.mem_prod_iff]
  refine ⟨Set.Ici (max K 1), Filter.mem_atTop _, Set.Ioo 0 (min r 1),
    Ioo_mem_nhdsGT (lt_min hr_pos zero_lt_one), fun p hp ↦ ?_⟩
  have hκK : K ≤ p.1 := (le_max_left K 1).trans hp.1
  have hκ1 : 1 ≤ p.1 := (le_max_right K 1).trans hp.1
  have hδ0 : 0 < p.2 := hp.2.1
  have hδ1 : p.2 < 1 := lt_of_lt_of_le hp.2.2 (min_le_right _ _)
  have hδr : dist p.2 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_lt_of_le hp.2.2 (min_le_left _ _)
  have hb1 := normNetCurrent_sub_instReset_bound hℓ hκ1 hδ0 hδ1
  have hb2 := hK p.1 hκK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity :
    0 ≤ 24 * ℓ ^ 2 / p.1 +
      (2 * Real.exp (-p.1) + 2 * ℓ * Real.cosh (ℓ / 2) / (p.1 * Real.sinh (ℓ / 2))))] at hb2
  have hb3 := hr hδ0 hδr
  rw [Real.dist_eq] at hb3
  change dist (normNetCurrent ℓ p.1 p.2) (1 / 2) < ε
  rw [Real.dist_eq]
  calc |normNetCurrent ℓ p.1 p.2 - 1 / 2|
      ≤ |normNetCurrent ℓ p.1 p.2 - instResetCurrentLimit ℓ p.2| +
          |instResetCurrentLimit ℓ p.2 - 1 / 2| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hb1 hb2) hb3
    _ = ε := add_halves ε

/-- Joint drift-speed limit (`main.tex:446`):
$\lim_{(\kappa, \delta) \to (\infty, 0^+)} \langle \tilde{v} \rangle(\ell, \kappa, \delta) =
\ell / 2$, diverging linearly as $\ell \to \infty$. -/
theorem tendsto_dimlessMeanSpeed_atTop_nhdsGT {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun p : ℝ × ℝ ↦ dimlessMeanSpeed ℓ p.1 p.2) (atTop ×ˢ 𝓝[>] 0) (𝓝 (ℓ / 2)) := by
  have h := (tendsto_normNetCurrent_atTop_nhdsGT hℓ).mul_const ℓ
  rw [show (1 / 2 : ℝ) * ℓ = ℓ / 2 by ring] at h
  simpa [dimlessMeanSpeed_def] using h

/-- Short-interval vanishing of the drift speed (`main.tex:441`): for fixed finite $\kappa > 0$
and $\delta \in (0, 1)$, $\lim_{\ell \to 0^+} \langle \tilde{v} \rangle(\ell, \kappa, \delta) = 0$.
-/
theorem tendsto_dimlessMeanSpeed_length_zero {κ δ : ℝ}
    (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun ℓ ↦ dimlessMeanSpeed ℓ κ δ) (𝓝[>] 0) (𝓝 0) := by
  have hlin : Tendsto (fun ℓ : ℝ ↦ (1 / 2 : ℝ) * ℓ) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun ℓ : ℝ ↦ (1 / 2 : ℝ) * ℓ := by continuity
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlin ?_ ?_)
  · filter_upwards with ℓ; exact norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    rw [Real.norm_eq_abs, dimlessMeanSpeed_def, abs_mul, abs_of_pos hℓ]
    exact mul_le_mul_of_nonneg_right (abs_normNetCurrent_lt_half hℓ hκ hδ0 hδ1).2.le hℓ.le

/-- Large-interval decay of the drift speed (`main.tex:441`): for fixed finite $\kappa > 0$
and $\delta \in (0, 1)$, $\lim_{\ell \to \infty} \langle \tilde{v} \rangle(\ell, \kappa, \delta) =
0$. -/
theorem tendsto_dimlessMeanSpeed_length_atTop {κ δ : ℝ}
    (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun ℓ ↦ dimlessMeanSpeed ℓ κ δ) atTop (𝓝 0) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let C : ℝ := κ * (1 / (1 - δ) + 1 / δ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hinv : Tendsto (fun ℓ : ℝ ↦ C / ℓ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hinv ?_ ?_)
  · filter_upwards with ℓ; exact norm_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
    have hp1_mem : normResetProb1 ℓ κ δ ∈ Set.Ioo (0 : ℝ) 1 := by
      have hp := (normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1).1
      have hrp1 : 0 < normResetProb1 ℓ κ δ := by
        rw [normResetProb1_def]; exact resetProb1_pos hp hℓ hκ hδ0 hδ1
      have hrp2 : 0 < normResetProb2 ℓ κ δ := by
        rw [normResetProb2_def]; exact resetProb2_pos hp hℓ hκ hδ0 hδ1
      have htot := (normResetProb_mem_Ioo hℓ hκ hδ0 hδ1).2
      rw [normResetProb_def, resetProb_def, ← normResetProb1_def, ← normResetProb2_def] at htot
      exact ⟨hrp1, by linarith⟩
    have hp2_mem : normResetProb2 ℓ κ δ ∈ Set.Ioo (0 : ℝ) 1 := by
      have hp := (normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1).1
      have hrp1 : 0 < normResetProb1 ℓ κ δ := by
        rw [normResetProb1_def]; exact resetProb1_pos hp hℓ hκ hδ0 hδ1
      have hrp2 : 0 < normResetProb2 ℓ κ δ := by
        rw [normResetProb2_def]; exact resetProb2_pos hp hℓ hκ hδ0 hδ1
      have htot := (normResetProb_mem_Ioo hℓ hκ hδ0 hδ1).2
      rw [normResetProb_def, resetProb_def, ← normResetProb1_def, ← normResetProb2_def] at htot
      exact ⟨hrp2, by linarith⟩
    have hid : dimlessMeanSpeed ℓ κ δ =
        (κ / ℓ) * (normResetProb2 ℓ κ δ / (1 - δ) - normResetProb1 ℓ κ δ / δ) := by
      rw [dimlessMeanSpeed_def, normNetCurrent_eq_prob_diff hℓ hκ hδ0 hδ1]
      field_simp [hℓ.ne']
    rw [Real.norm_eq_abs, hid, abs_mul, abs_of_pos (div_pos hκ hℓ)]
    have habs : |normResetProb2 ℓ κ δ / (1 - δ) - normResetProb1 ℓ κ δ / δ| ≤
        1 / (1 - δ) + 1 / δ := by
      calc |normResetProb2 ℓ κ δ / (1 - δ) - normResetProb1 ℓ κ δ / δ|
          ≤ |normResetProb2 ℓ κ δ / (1 - δ)| + |normResetProb1 ℓ κ δ / δ| := abs_sub _ _
        _ = normResetProb2 ℓ κ δ / (1 - δ) + normResetProb1 ℓ κ δ / δ := by
            rw [abs_of_pos (div_pos hp2_mem.1 h1δ), abs_of_pos (div_pos hp1_mem.1 hδ0)]
        _ ≤ 1 / (1 - δ) + 1 / δ :=
            add_le_add (div_le_div_of_nonneg_right hp2_mem.2.le h1δ.le)
              (div_le_div_of_nonneg_right hp1_mem.2.le hδ0.le)
    calc (κ / ℓ) * |normResetProb2 ℓ κ δ / (1 - δ) - normResetProb1 ℓ κ δ / δ|
        ≤ (κ / ℓ) * (1 / (1 - δ) + 1 / δ) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = C / ℓ := by dsimp [C]; ring

/-- Non-monotonicity of the drift speed $\langle \tilde{v} \rangle(\ell, \kappa, \delta)$ in $\ell$
at any fixed finite $\kappa > 0$ and asymmetric $\delta \in (0, 1) \setminus \{1/2\}$: the speed
vanishes as $\ell \to 0^+$ and as $\ell \to \infty$, while remaining strictly nonzero on
$(0, \infty)$ (`main.tex:441`). -/
theorem dimlessMeanSpeed_nonmonotone_length {κ δ : ℝ}
    (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hne : δ ≠ 1 / 2) :
    (∀ ℓ, 0 < ℓ → dimlessMeanSpeed ℓ κ δ ≠ 0) ∧
      Tendsto (fun ℓ ↦ dimlessMeanSpeed ℓ κ δ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ℓ ↦ dimlessMeanSpeed ℓ κ δ) atTop (𝓝 0) := by
  refine ⟨fun ℓ hℓ ↦ ?_, tendsto_dimlessMeanSpeed_length_zero hκ hδ0 hδ1,
    tendsto_dimlessMeanSpeed_length_atTop hκ hδ0 hδ1⟩
  rw [dimlessMeanSpeed_def]
  exact mul_ne_zero (mt (normNetCurrent_eq_zero_iff hℓ hκ hδ0 hδ1).mp hne) hℓ.ne'

end

end Papers.arxiv_2405_10698
