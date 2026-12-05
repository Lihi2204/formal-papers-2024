module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Hesoun, Petr Stehlík, "Heterogeneous
   carrying capacities and global extinction in metapopulations", arXiv:2412.17461,
   https://arxiv.org/abs/2412.17461. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17461.Model

/-!
# Global Extinction in Heterogeneous Two-Patch Metapopulations

Formalization of the a priori equilibrium localization, nonexistence of nontrivial equilibria,
positive box invariance, global forward well-posedness, local linearization stability, coercive
gradient-potential LaSalle convergence, and main global extinction theorem from Section 1 and
Section 3 of Jakub Hesoun and Petr Stehlík, *Heterogeneous carrying capacities and global
extinction in metapopulations* (`arXiv:2412.17461v1`).

## Main declarations

* **A priori equilibrium regions**: `Papers.arxiv_2412_17461.omegaHat1`,
  `Papers.arxiv_2412_17461.omegaHat2`, `Papers.arxiv_2412_17461.omegaHat3`,
  `Papers.arxiv_2412_17461.omega1`, `Papers.arxiv_2412_17461.omega2`, together with `_def` and
  `mem_*_iff` API lemmas.
* **Equilibrium localization and nonexistence**:
  `Papers.arxiv_2412_17461.stationary_mem_omegaHat_of_ne_zero`,
  `Papers.arxiv_2412_17461.stationary_mem_omega_of_ne_zero`,
  `Papers.arxiv_2412_17461.no_stationary_mem_omega1`,
  `Papers.arxiv_2412_17461.no_stationary_mem_omega2`,
  `Papers.arxiv_2412_17461.lemma_omega2_x2_sign_note`,
  `Papers.arxiv_2412_17461.eq_zero_of_balancedTwoPatchField_eq_zero`.
* **Positive invariance, global solutions, and local stability**:
  `Papers.arxiv_2412_17461.isPositivelyInvariant_twoPatchField_nonnegBox`,
  `Papers.arxiv_2412_17461.isPositivelyInvariant_twoPatchField_symmBox`,
  `Papers.arxiv_2412_17461.existsUnique_globalForwardODESol_twoPatchField`,
  `Papers.arxiv_2412_17461.isLocallyAsymptoticallyStable_twoPatchField_zero`.
* **Gradient potential and global extinction**: `Papers.arxiv_2412_17461.metapopPotential`,
  `Papers.arxiv_2412_17461.hasFDerivAt_metapopPotential`,
  `Papers.arxiv_2412_17461.isBounded_sublevel_metapopPotential`,
  `Papers.arxiv_2412_17461.global_extinction_main`,
  `Papers.arxiv_2412_17461.exists_global_extinction_witness`.

## Source correspondence

- `paper.tex` (`arXiv:2412.17461v1`):
  - Eq. (6), Lemma 4: `Papers.arxiv_2412_17461.omegaHat1`, `Papers.arxiv_2412_17461.omegaHat2`,
    `Papers.arxiv_2412_17461.omegaHat3`,
    `Papers.arxiv_2412_17461.stationary_mem_omegaHat_of_ne_zero`.
  - Eq. (8), Lemma 5: `Papers.arxiv_2412_17461.omega1`, `Papers.arxiv_2412_17461.omega2`,
    `Papers.arxiv_2412_17461.stationary_mem_omega_of_ne_zero`.
  - Lemma 6: `Papers.arxiv_2412_17461.no_stationary_mem_omega1`.
  - Lemma 7: `Papers.arxiv_2412_17461.no_stationary_mem_omega2`,
    `Papers.arxiv_2412_17461.lemma_omega2_x2_sign_note`.
  - Corollary 8: `Papers.arxiv_2412_17461.eq_zero_of_balancedTwoPatchField_eq_zero`.
  - Theorem 1: `Papers.arxiv_2412_17461.isPositivelyInvariant_twoPatchField_nonnegBox`,
    `Papers.arxiv_2412_17461.isPositivelyInvariant_twoPatchField_symmBox`,
    `Papers.arxiv_2412_17461.existsUnique_globalForwardODESol_twoPatchField`,
    `Papers.arxiv_2412_17461.isLocallyAsymptoticallyStable_twoPatchField_zero`,
    `Papers.arxiv_2412_17461.metapopPotential`,
    `Papers.arxiv_2412_17461.hasFDerivAt_metapopPotential`,
    `Papers.arxiv_2412_17461.isBounded_sublevel_metapopPotential`,
    `Papers.arxiv_2412_17461.global_extinction_main`,
    `Papers.arxiv_2412_17461.exists_global_extinction_witness`.
-/

@[expose] public section

open Filter Metric Set Topology ODE

namespace Papers.arxiv_2412_17461

/-! ### 1. A Priori Equilibrium Regions -/

section AprioriRegions

/-- First coarse a priori equilibrium region `\widehat{\Omega}_1` for `γ ∈ (0, 1 / 2)`. -/
noncomputable def omegaHat1 (γ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo 0 γ ∧ p.2 ∈ Ioo (1 / 2) 1 ∧ p.1 / γ < p.2}

theorem omegaHat1_def (γ : ℝ) :
    omegaHat1 γ = {p : ℝ × ℝ | p.1 ∈ Ioo 0 γ ∧ p.2 ∈ Ioo (1 / 2) 1 ∧ p.1 / γ < p.2} := rfl

@[simp, grind =]
theorem mem_omegaHat1_iff {γ : ℝ} {p : ℝ × ℝ} :
    p ∈ omegaHat1 γ ↔ (0 < p.1 ∧ p.1 < γ) ∧ (1 / 2 < p.2 ∧ p.2 < 1) ∧ p.1 / γ < p.2 := by
  simp [omegaHat1]

/-- Second coarse a priori equilibrium region `\widehat{\Omega}_2` for `γ ∈ (0, 1 / 2)`. -/
noncomputable def omegaHat2 (γ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo (1 / 2) 1 ∧ p.2 ∈ Ioo 1 (p.1 / γ)}

theorem omegaHat2_def (γ : ℝ) :
    omegaHat2 γ = {p : ℝ × ℝ | p.1 ∈ Ioo (1 / 2) 1 ∧ p.2 ∈ Ioo 1 (p.1 / γ)} := rfl

@[simp, grind =]
theorem mem_omegaHat2_iff {γ : ℝ} {p : ℝ × ℝ} :
    p ∈ omegaHat2 γ ↔ (1 / 2 < p.1 ∧ p.1 < 1) ∧ 1 < p.2 ∧ p.2 < p.1 / γ := by
  simp [omegaHat2]

/-- Third coarse a priori equilibrium region `\widehat{\Omega}_3` for `γ ∈ (0, 1 / 2)`. -/
noncomputable def omegaHat3 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo (1 / 2) 1 ∧ p.2 ∈ Ioo 0 (1 / 2)}

theorem omegaHat3_def :
    omegaHat3 = {p : ℝ × ℝ | p.1 ∈ Ioo (1 / 2) 1 ∧ p.2 ∈ Ioo 0 (1 / 2)} := rfl

@[simp, grind =]
theorem mem_omegaHat3_iff {p : ℝ × ℝ} :
    p ∈ omegaHat3 ↔ (1 / 2 < p.1 ∧ p.1 < 1) ∧ 0 < p.2 ∧ p.2 < 1 / 2 := by
  simp [omegaHat3]

/-- First refined a priori equilibrium region `\Omega_1` for `α, β ∈ (0, 4)`,
`γ ∈ (0, 1 / 2)`. -/
noncomputable def omega1 (γ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo (γ / 2) γ ∧ p.2 ∈ Ioo (p.1 / γ) 1}

theorem omega1_def (γ : ℝ) :
    omega1 γ = {p : ℝ × ℝ | p.1 ∈ Ioo (γ / 2) γ ∧ p.2 ∈ Ioo (p.1 / γ) 1} := rfl

@[simp, grind =]
theorem mem_omega1_iff {γ : ℝ} {p : ℝ × ℝ} :
    p ∈ omega1 γ ↔ (γ / 2 < p.1 ∧ p.1 < γ) ∧ p.1 / γ < p.2 ∧ p.2 < 1 := by
  simp [omega1]

/-- Second refined a priori equilibrium region `\Omega_2` for `α, β ∈ (0, 4)`,
`γ ∈ (0, 1 / 2)`. -/
noncomputable def omega2 (γ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo (1 / 2) 1 ∧ p.2 ∈ Ioo (1 / (2 * γ)) (p.1 / γ)}

theorem omega2_def (γ : ℝ) :
    omega2 γ = {p : ℝ × ℝ | p.1 ∈ Ioo (1 / 2) 1 ∧ p.2 ∈ Ioo (1 / (2 * γ)) (p.1 / γ)} := rfl

@[simp, grind =]
theorem mem_omega2_iff {γ : ℝ} {p : ℝ × ℝ} :
    p ∈ omega2 γ ↔ (1 / 2 < p.1 ∧ p.1 < 1) ∧ 1 / (2 * γ) < p.2 ∧ p.2 < p.1 / γ := by
  simp [omega2]

end AprioriRegions

/-! ### 2. Equilibrium Localization and Nonexistence -/

section EquilibriumNonexistence

private lemma balancedCubic_eq_zero_cases {s : ℝ} (hs : balancedCubic s = 0) :
    s = 0 ∨ s = 1 / 2 ∨ s = 1 := by
  rw [balancedCubic_apply, mul_eq_zero, mul_eq_zero] at hs
  rcases hs with (rfl | hs₁) | hs₂
  · left; rfl
  · right; right; linarith
  · right; left; linarith

private lemma balancedCubic_pos_cases {s : ℝ} (hs : 0 < balancedCubic s) :
    s < 0 ∨ (1 / 2 < s ∧ s < 1) := by
  by_contra hnot
  push Not at hnot
  rcases le_or_gt s (1 / 2) with hs_le | hs_gt
  · exact absurd hs (not_lt.mpr (balancedCubic_nonpos_of_Icc_zero_one_half hnot.1 hs_le))
  · exact absurd hs (not_lt.mpr (balancedCubic_nonpos_of_one_le (hnot.2 hs_gt)))

private lemma balancedCubic_neg_cases {s : ℝ} (hs : balancedCubic s < 0) :
    (0 < s ∧ s < 1 / 2) ∨ 1 < s := by
  by_contra hnot
  push Not at hnot
  rcases le_or_gt s 0 with hs_le | hs_gt
  · exact absurd hs (not_lt.mpr (balancedCubic_nonneg_of_nonpos hs_le))
  · rcases lt_or_ge s (1 / 2) with hs_lt | hs_ge
    · exact absurd hs_lt (not_lt.mpr (hnot.1 hs_gt))
    · exact absurd hs (not_lt.mpr (balancedCubic_nonneg_of_Icc_one_half_one hs_ge hnot.2))

private lemma balancedTwoPatchField_eq_zero_relations {α β γ : ℝ} {p : ℝ × ℝ}
    (hγ₀ : 0 < γ) (hp : balancedTwoPatchField α β γ p = 0) :
    γ * p.2 - p.1 = -α * balancedCubic p.1 ∧
      γ * p.2 - p.1 = β * γ * balancedCubic p.2 := by
  have hp₁ := congrArg Prod.fst hp
  have hp₂ := congrArg Prod.snd hp
  simp only [balancedTwoPatchField_apply, Prod.fst_zero, Prod.snd_zero] at hp₁ hp₂
  refine ⟨by linarith, ?_⟩
  have hmul := congrArg (γ * ·) hp₂
  simp only [mul_zero] at hmul
  rw [show γ * ((1 / γ) * p.1 - p.2 + β * balancedCubic p.2) =
      p.1 - γ * p.2 + β * γ * balancedCubic p.2 by
    field_simp [hγ₀.ne']] at hmul
  linarith

/-- For `α, β > 0` and `γ ∈ (0, 1 / 2)`, every nontrivial stationary solution of
`ODE.balancedTwoPatchField α β γ` lies in
`ODE.omegaHat1 γ ∪ ODE.omegaHat2 γ ∪ ODE.omegaHat3`. -/
theorem stationary_mem_omegaHat_of_ne_zero {α β γ : ℝ} {p : ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hp₀ : p ≠ 0) (hp : balancedTwoPatchField α β γ p = 0) :
    p ∈ omegaHat1 γ ∪ omegaHat2 γ ∪ omegaHat3 := by
  obtain ⟨hrel₁, hrel₂⟩ := balancedTwoPatchField_eq_zero_relations hγ₀ hp
  rcases lt_trichotomy (balancedCubic p.1) 0 with hfx | hfx | hfx
  · have hdiff : 0 < γ * p.2 - p.1 := by nlinarith
    have hfy : 0 < balancedCubic p.2 := by nlinarith [mul_pos hβ hγ₀]
    have hy_cases := balancedCubic_pos_cases hfy
    have hy_Ioo : 1 / 2 < p.2 ∧ p.2 < 1 := by
      rcases hy_cases with hy_neg | hy_pos
      · have hx_neg : p.1 < 0 := by nlinarith
        exact absurd hfx (not_lt.mpr (balancedCubic_pos_of_lt_zero hx_neg).le)
      · exact hy_pos
    have hx_lt_γ : p.1 < γ := by nlinarith [hy_Ioo.2]
    have hx_pos : 0 < p.1 := by
      rcases balancedCubic_neg_cases hfx with hx_Ioo | hx_gt1
      · exact hx_Ioo.1
      · linarith
    left; left
    exact mem_omegaHat1_iff.mpr ⟨⟨hx_pos, hx_lt_γ⟩, hy_Ioo, (div_lt_iff₀ hγ₀).mpr (by linarith)⟩
  · have hdiff : γ * p.2 - p.1 = 0 := by rw [hfx, mul_zero] at hrel₁; exact hrel₁
    have hfy : balancedCubic p.2 = 0 := by
      have hmul : β * γ * balancedCubic p.2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_pos hβ hγ₀).ne'
    rcases balancedCubic_eq_zero_cases hfy with hy0 | hy_half | hy1
    · rw [hy0, mul_zero, zero_sub, neg_eq_zero] at hdiff
      exfalso; apply hp₀; exact Prod.ext hdiff hy0
    · rw [hy_half] at hdiff
      have hx : p.1 = γ / 2 := by linarith
      have hx_cases := balancedCubic_eq_zero_cases hfx
      exfalso; rcases hx_cases with h0 | hhalf | h1 <;> linarith
    · rw [hy1, mul_one] at hdiff
      have hx : p.1 = γ := by linarith
      have hx_cases := balancedCubic_eq_zero_cases hfx
      exfalso; rcases hx_cases with h0 | hhalf | h1 <;> linarith
  · have hdiff : γ * p.2 - p.1 < 0 := by nlinarith
    have hfy : balancedCubic p.2 < 0 := by nlinarith [mul_pos hβ hγ₀]
    have hx_Ioo : 1 / 2 < p.1 ∧ p.1 < 1 := by
      rcases balancedCubic_pos_cases hfx with hx_neg | hx_pos
      · have hy_neg : p.2 < 0 := by nlinarith [mul_pos hγ₀ (show 0 < -p.2 by
          by_contra hnot; push Not at hnot; nlinarith)]
        exact absurd hfy (not_lt.mpr (balancedCubic_pos_of_lt_zero hy_neg).le)
      · exact hx_pos
    rcases balancedCubic_neg_cases hfy with hy_Ioo | hy_gt1
    · right
      exact mem_omegaHat3_iff.mpr ⟨hx_Ioo, hy_Ioo⟩
    · left; right
      exact mem_omegaHat2_iff.mpr ⟨hx_Ioo, hy_gt1, (lt_div_iff₀ hγ₀).mpr (by linarith)⟩

/-- For `α, β ∈ (0, 4)` and `γ ∈ (0, 1 / 2)`, every nontrivial stationary solution of
`ODE.balancedTwoPatchField α β γ` lies in `ODE.omega1 γ ∪ ODE.omega2 γ`. -/
theorem stationary_mem_omega_of_ne_zero {α β γ : ℝ} {p : ℝ × ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 4) (hβ₀ : 0 < β) (hβ₁ : β < 4)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) (hp₀ : p ≠ 0)
    (hp : balancedTwoPatchField α β γ p = 0) :
    p ∈ omega1 γ ∪ omega2 γ := by
  obtain ⟨hrel₁, hrel₂⟩ := balancedTwoPatchField_eq_zero_relations hγ₀ hp
  have hhat := stationary_mem_omegaHat_of_ne_zero hα₀ hβ₀ hγ₀ hγ₁ hp₀ hp
  have hhalf_y : 1 / 2 < p.1 → 1 / 2 < γ * p.2 := fun hx ↦ by
    have hα_lt : α * balancedCubic p.1 < α * ((1 / 4) * (p.1 - 1 / 2)) :=
      mul_lt_mul_of_pos_left (balancedCubic_lt_quarter_sub hx) hα₀
    have h14 : 0 < (1 - α / 4) * (p.1 - 1 / 2) := mul_pos (by linarith) (by linarith)
    linarith
  rcases hhat with (h1 | h2) | h3
  · rw [mem_omegaHat1_iff] at h1
    have hp1 : γ / 2 < p.1 := by
      have hβ_lt : β * balancedCubic p.2 < β * ((1 / 4) * (p.2 - 1 / 2)) :=
        mul_lt_mul_of_pos_left (balancedCubic_lt_quarter_sub h1.2.1.1) hβ₀
      have h14 : 0 < (1 - β / 4) * (p.2 - 1 / 2) := mul_pos (by linarith) (by linarith [h1.2.1.1])
      nlinarith
    exact Or.inl (mem_omega1_iff.mpr ⟨⟨hp1, h1.1.2⟩, h1.2.2, h1.2.1.2⟩)
  · rw [mem_omegaHat2_iff] at h2
    have hy_gt : 1 / (2 * γ) < p.2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith [hhalf_y h2.1.1]
    exact Or.inr (mem_omega2_iff.mpr ⟨h2.1, hy_gt, h2.2.2⟩)
  · rw [mem_omegaHat3_iff] at h3
    exfalso; nlinarith [hhalf_y h3.1.1, h3.2.2]

private lemma neg_balancedCubic_convex_comb_gt {a b θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (ha₀ : 0 < a) (hb : b < 1 / 2) (hab : a < b) :
    (1 - θ) * (-balancedCubic a) + θ * (-balancedCubic b) <
      -balancedCubic ((1 - θ) * a + θ * b) := by
  have hid : -balancedCubic ((1 - θ) * a + θ * b) -
      ((1 - θ) * (-balancedCubic a) + θ * (-balancedCubic b)) =
      θ * (1 - θ) * (b - a) ^ 2 * (3 / 2 - (2 - θ) * a - (1 + θ) * b) := by
    simp only [balancedCubic_apply]; ring
  have hrem : 0 < 3 / 2 - (2 - θ) * a - (1 + θ) * b := by
    have h2θ : 0 < 2 - θ := by linarith
    have h1θ : 0 < 1 + θ := by linarith
    nlinarith
  have hpos : 0 < θ * (1 - θ) * (b - a) ^ 2 * (3 / 2 - (2 - θ) * a - (1 + θ) * b) :=
    mul_pos (mul_pos (mul_pos hθ₀ (by linarith)) (sq_pos_of_pos (by linarith))) hrem
  linarith

/-- Nonexistence of stationary points of `ODE.balancedTwoPatchField α β γ` in `ODE.omega1 γ`
for `α, β > 0` and `γ ∈ (0, 1 / 2)` satisfying the lower ratio condition. -/
theorem no_stationary_mem_omega1 {α β γ : ℝ} {p : ℝ × ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hcond : β * max (2 * Real.sqrt 3 / (9 * (1 - γ) * (2 - γ)))
      (Real.sqrt 3 / (18 * (1 - 2 * γ) * (1 - γ))) < α)
    (hp_mem : p ∈ omega1 γ) :
    balancedTwoPatchField α β γ p ≠ 0 := by
  intro hp
  rw [mem_omega1_iff] at hp_mem
  obtain ⟨⟨hx_lo, hx_hi⟩, hy_lo, hy_hi⟩ := hp_mem
  obtain ⟨hrel₁, hrel₂⟩ := balancedTwoPatchField_eq_zero_relations hγ₀ hp
  have hx_pos : 0 < p.1 := by linarith
  have hy_nonneg : 0 ≤ p.2 := le_trans (div_pos hx_pos hγ₀).le hy_lo.le
  have hfy_bd : balancedCubic p.2 ≤ Real.sqrt 3 / 36 :=
    balancedCubic_le_sqrt_three_div_36 ⟨hy_nonneg, hy_hi.le⟩
  have hupper : β * γ * (Real.sqrt 3 / 36) ≥ γ * p.2 - p.1 := by
    calc γ * p.2 - p.1 = β * γ * balancedCubic p.2 := hrel₂
      _ ≤ β * γ * (Real.sqrt 3 / 36) :=
        mul_le_mul_of_nonneg_left hfy_bd (mul_pos hβ₀ hγ₀).le
  have h1γ : 0 < 1 - γ := by linarith
  have h2γ : 0 < 2 - γ := by linarith
  have h12γ : 0 < 1 - 2 * γ := by linarith
  have hend₁ : β * γ * (Real.sqrt 3 / 36) < α * (-balancedCubic (γ / 2)) := by
    have hcond₁ := (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ₀.le).trans_lt hcond
    have heq₁ : -balancedCubic (γ / 2) = γ * (1 - γ) * (2 - γ) / 8 := by
      rw [balancedCubic_apply]; ring
    have hmul := mul_lt_mul_of_pos_right hcond₁ (show 0 < γ * (1 - γ) * (2 - γ) / 8 by positivity)
    have hsimp : β * (2 * Real.sqrt 3 / (9 * (1 - γ) * (2 - γ))) *
        (γ * (1 - γ) * (2 - γ) / 8) = β * γ * (Real.sqrt 3 / 36) := by
      field_simp [h1γ.ne', h2γ.ne']; ring
    rw [heq₁]; linarith
  have hend₂ : β * γ * (Real.sqrt 3 / 36) < α * (-balancedCubic γ) := by
    have hcond₂ := (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ₀.le).trans_lt hcond
    have heq₂ : -balancedCubic γ = γ * (1 - 2 * γ) * (1 - γ) / 2 := by
      rw [balancedCubic_apply]; ring
    have hpos₂ : 0 < γ * (1 - 2 * γ) * (1 - γ) / 2 := by positivity
    have hmul := mul_lt_mul_of_pos_right hcond₂ hpos₂
    have hsimp : β * (Real.sqrt 3 / (18 * (1 - 2 * γ) * (1 - γ))) *
        (γ * (1 - 2 * γ) * (1 - γ) / 2) = β * γ * (Real.sqrt 3 / 36) := by
      field_simp [h12γ.ne', h1γ.ne']; ring
    rw [heq₂]; linarith
  let θ : ℝ := 2 * p.1 / γ - 1
  have hθ₀ : 0 < θ := by dsimp [θ]; rw [sub_pos, lt_div_iff₀ hγ₀]; linarith
  have hθ₁ : θ < 1 := by dsimp [θ]; rw [sub_lt_iff_lt_add, div_lt_iff₀ hγ₀]; linarith
  have hx_eq : (1 - θ) * (γ / 2) + θ * γ = p.1 := by dsimp [θ]; field_simp [hγ₀.ne']; ring
  have hcomb : β * γ * (Real.sqrt 3 / 36) <
      α * ((1 - θ) * (-balancedCubic (γ / 2)) + θ * (-balancedCubic γ)) := by
    calc β * γ * (Real.sqrt 3 / 36)
        = (1 - θ) * (β * γ * (Real.sqrt 3 / 36)) + θ * (β * γ * (Real.sqrt 3 / 36)) := by ring
      _ < (1 - θ) * (α * (-balancedCubic (γ / 2))) + θ * (α * (-balancedCubic γ)) :=
        add_lt_add (mul_lt_mul_of_pos_left hend₁ (by linarith))
          (mul_lt_mul_of_pos_left hend₂ hθ₀)
      _ = α * ((1 - θ) * (-balancedCubic (γ / 2)) + θ * (-balancedCubic γ)) := by ring
  have hconc : (1 - θ) * (-balancedCubic (γ / 2)) + θ * (-balancedCubic γ) <
      -balancedCubic p.1 := by
    rw [← hx_eq]
    exact neg_balancedCubic_convex_comb_gt hθ₀ hθ₁ (half_pos hγ₀) hγ₁ (half_lt_self hγ₀)
  have hlower : β * γ * (Real.sqrt 3 / 36) < γ * p.2 - p.1 := by
    linarith [mul_lt_mul_of_pos_left hconc hα₀]
  linarith

/-- Nonexistence of stationary points of `ODE.balancedTwoPatchField α β γ` in `ODE.omega2 γ`
for `α, β > 0` and `γ ∈ (0, 1 / 2)` satisfying the upper ratio condition. -/
theorem no_stationary_mem_omega2 {α β γ : ℝ} {p : ℝ × ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hcond : α < 9 * (1 - 2 * γ) * (1 - γ) / (2 * Real.sqrt 3 * γ ^ 2) * β)
    (hp_mem : p ∈ omega2 γ) :
    balancedTwoPatchField α β γ p ≠ 0 := by
  intro hp
  rw [mem_omega2_iff] at hp_mem
  obtain ⟨⟨hx_lo, hx_hi⟩, hy_lo, hy_hi⟩ := hp_mem
  obtain ⟨hrel₁, hrel₂⟩ := balancedTwoPatchField_eq_zero_relations hγ₀ hp
  have hfx_bd : balancedCubic p.1 ≤ Real.sqrt 3 / 36 :=
    balancedCubic_le_sqrt_three_div_36 ⟨by linarith, hx_hi.le⟩
  have hupper : p.1 - γ * p.2 ≤ α * (Real.sqrt 3 / 36) := by
    calc p.1 - γ * p.2 = α * balancedCubic p.1 := by linarith
      _ ≤ α * (Real.sqrt 3 / 36) := mul_le_mul_of_nonneg_left hfx_bd hα₀.le
  let y₀ : ℝ := 1 / (2 * γ)
  have hy₀_gt1 : 1 < y₀ := by dsimp [y₀]; rw [one_lt_div (by positivity)]; linarith
  have hmono_cub : y₀ * (y₀ - 1) * (y₀ - 1 / 2) < p.2 * (p.2 - 1) * (p.2 - 1 / 2) := by
    have h1 : y₀ * (y₀ - 1) < p.2 * (p.2 - 1) :=
      mul_lt_mul' hy_lo.le (by linarith) (by linarith) (by linarith)
    exact mul_lt_mul' h1.le (by linarith) (by linarith) (mul_pos (by linarith) (by linarith))
  have hy₀_eval : β * γ * (y₀ * (y₀ - 1) * (y₀ - 1 / 2)) =
      β * (1 - 2 * γ) * (1 - γ) / (8 * γ ^ 2) := by
    dsimp [y₀]; field_simp [hγ₀.ne']; ring
  have hlower : β * (1 - 2 * γ) * (1 - γ) / (8 * γ ^ 2) < p.1 - γ * p.2 := by
    rw [← hy₀_eval]
    calc β * γ * (y₀ * (y₀ - 1) * (y₀ - 1 / 2))
        < β * γ * (p.2 * (p.2 - 1) * (p.2 - 1 / 2)) :=
          mul_lt_mul_of_pos_left hmono_cub (mul_pos hβ₀ hγ₀)
      _ = -(β * γ * balancedCubic p.2) := by rw [balancedCubic_apply]; ring
      _ = p.1 - γ * p.2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcmp : α * (Real.sqrt 3 / 36) < β * (1 - 2 * γ) * (1 - γ) / (8 * γ ^ 2) := by
    have hmul := mul_lt_mul_of_pos_right hcond (div_pos hsqrt_pos (by norm_num : (0 : ℝ) < 36))
    have heq : 9 * (1 - 2 * γ) * (1 - γ) / (2 * Real.sqrt 3 * γ ^ 2) * β *
        (Real.sqrt 3 / 36) = β * (1 - 2 * γ) * (1 - γ) / (8 * γ ^ 2) := by
      field_simp [hsqrt_pos.ne', hγ₀.ne']; ring
    linarith
  linarith

/-- Formalization note on the `x_2` expression in the proof of the second-region exclusion:
for `0 < β` and `0 < γ < 1 / 2`, the displayed `+` expression
`1 / 2 + (1 / 2) * β * (1 - 1 / (2 * γ)) * (1 / (2 * γ) - 1 / 2)` is strictly less than `1 / 2`,
whereas `ODE.nuY β γ (1 / (2 * γ))` equals `1 / 2 + β * (1 - 2 * γ) * (1 - γ) / (8 * γ ^ 2)` and
strictly exceeds `1 / 2 + α * √3 / 36` under
`α < 9 * (1 - 2 * γ) * (1 - γ) / (2 * √3 * γ ^ 2) * β`. -/
theorem lemma_omega2_x2_sign_note {α β γ : ℝ} (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hcond : α < 9 * (1 - 2 * γ) * (1 - γ) / (2 * Real.sqrt 3 * γ ^ 2) * β) :
    1 / 2 + (1 / 2) * β * (1 - 1 / (2 * γ)) * (1 / (2 * γ) - 1 / 2) < 1 / 2 ∧
      nuY β γ (1 / (2 * γ)) = 1 / 2 + β * (1 - 2 * γ) * (1 - γ) / (8 * γ ^ 2) ∧
      1 / 2 + α * Real.sqrt 3 / 36 < nuY β γ (1 / (2 * γ)) := by
  have hy₀ : 1 < 1 / (2 * γ) := by rw [one_lt_div (by positivity)]; linarith
  have hneg : 1 / 2 + (1 / 2) * β * (1 - 1 / (2 * γ)) * (1 / (2 * γ) - 1 / 2) < 1 / 2 := by
    have hprod : (1 / 2) * β * (1 - 1 / (2 * γ)) * (1 / (2 * γ) - 1 / 2) < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hβ) (by linarith)) (by linarith)
    linarith
  have heval : nuY β γ (1 / (2 * γ)) = 1 / 2 + β * (1 - 2 * γ) * (1 - γ) / (8 * γ ^ 2) := by
    rw [nuY_apply, balancedCubic_apply]
    field_simp [hγ₀.ne']; ring
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcmp : 1 / 2 + α * Real.sqrt 3 / 36 < nuY β γ (1 / (2 * γ)) := by
    rw [heval]
    have hmul := mul_lt_mul_of_pos_right hcond (div_pos hsqrt_pos (by norm_num : (0 : ℝ) < 36))
    have heq : 9 * (1 - 2 * γ) * (1 - γ) / (2 * Real.sqrt 3 * γ ^ 2) * β *
        (Real.sqrt 3 / 36) = β * (1 - 2 * γ) * (1 - γ) / (8 * γ ^ 2) := by
      field_simp [hsqrt_pos.ne', hγ₀.ne']; ring
    linarith
  exact ⟨hneg, heval, hcmp⟩

/-- Under `α, β ∈ (0, 4)`, `γ ∈ (0, 1 / 2)`, and the two-sided ratio bounds on `α / β`, the
origin `(0, 0)` is the unique stationary solution of `ODE.balancedTwoPatchField α β γ` on
`ℝ × ℝ`. -/
theorem eq_zero_of_balancedTwoPatchField_eq_zero {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 4) (hβ₀ : 0 < β) (hβ₁ : β < 4)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hlo : max (2 * Real.sqrt 3 / (9 * (1 - γ) * (2 - γ)))
      (Real.sqrt 3 / (18 * (1 - 2 * γ) * (1 - γ))) < α / β)
    (hhi : α / β < 9 * (1 - 2 * γ) * (1 - γ) / (2 * Real.sqrt 3 * γ ^ 2)) :
    ∀ p : ℝ × ℝ, balancedTwoPatchField α β γ p = 0 ↔ p = 0 := by
  intro p
  refine ⟨fun hp ↦ ?_, ?_⟩
  · by_contra hp₀
    have hcond₁ : β * max (2 * Real.sqrt 3 / (9 * (1 - γ) * (2 - γ)))
        (Real.sqrt 3 / (18 * (1 - 2 * γ) * (1 - γ))) < α := by
      rw [mul_comm]; exact (lt_div_iff₀ hβ₀).mp hlo
    have hcond₂ : α < 9 * (1 - 2 * γ) * (1 - γ) / (2 * Real.sqrt 3 * γ ^ 2) * β :=
      (div_lt_iff₀ hβ₀).mp hhi
    rcases stationary_mem_omega_of_ne_zero hα₀ hα₁ hβ₀ hβ₁ hγ₀ hγ₁ hp₀ hp with hp₁ | hp₂
    · exact no_stationary_mem_omega1 hα₀ hβ₀ hγ₀ hγ₁ hcond₁ hp₁ hp
    · exact no_stationary_mem_omega2 hα₀ hβ₀ hγ₀ hγ₁ hcond₂ hp₂ hp
  · rintro rfl; exact balancedTwoPatchField_zero α β γ

end EquilibriumNonexistence

/-! ### 3. Box Invariance, Global Well-Posedness, Stability, and Main Theorem -/

section GlobalExtinction

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq hev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := (le_total h 0).elim
      (fun h0 ↦ by rw [min_eq_left h0])
      (fun h0 ↦ by rw [min_eq_right h0, abs_zero]; exact abs_nonneg h)
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
        ≤ |h|⁻¹ * (|h| * |h|) := by gcongr
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  have hmin_neg : ∀ s : ℝ, min (-s) 0 = -max s 0 := fun s ↦ by
    rcases le_total s 0 with h | h
    · rw [min_eq_right (neg_nonneg.mpr h), max_eq_right h, neg_zero]
    · rw [min_eq_left (neg_nonpos.mpr h), max_eq_left h]
  have heq : (fun s : ℝ ↦ (max s 0) ^ 2) = fun s : ℝ ↦ (min (-s) 0) ^ 2 := by
    ext s; rw [hmin_neg s, neg_sq]
  rw [heq]
  have hc := (hasDerivAt_sq_min_zero (-r)).comp r (hasDerivAt_neg r)
  refine hc.congr_deriv ?_
  rw [hmin_neg r]; ring

private lemma monotone_mul_sub_nonneg {m : ℝ → ℝ} (hm : Monotone m) (a b : ℝ) :
    0 ≤ (m a - m b) * (a - b) := by
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm hab)) (sub_nonpos.mpr hab)
  · exact mul_nonneg (sub_nonneg.mpr (hm hba)) (sub_nonneg.mpr hba)

private lemma eq_zero_of_sq_add_sq_nonpos {T : ℝ} {g₁ g₂ E' : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Icc 0 T)) (hg₂ : ContinuousOn g₂ (Icc 0 T))
    (hderiv : ∀ t ∈ interior (Icc 0 T),
      HasDerivWithinAt (fun s ↦ g₁ s ^ 2 + g₂ s ^ 2) (E' t) (interior (Icc 0 T)) t)
    (hnonpos : ∀ t ∈ interior (Icc 0 T), E' t ≤ 0)
    (h01 : g₁ 0 = 0) (h02 : g₂ 0 = 0) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, g₁ t = 0 ∧ g₂ t = 0 := by
  let E : ℝ → ℝ := fun s ↦ g₁ s ^ 2 + g₂ s ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := (hg₁.pow 2).add (hg₂.pow 2)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hE_cont hderiv hnonpos
  have hE0 : E 0 = 0 := by dsimp [E]; rw [h01, h02]; norm_num
  intro t ht
  have hEt_le : E t ≤ 0 := hE0 ▸ hanti ⟨le_rfl, hT⟩ ht ht.1
  exact ⟨sq_eq_zero_iff.mp (by dsimp [E] at hEt_le; nlinarith [sq_nonneg (g₂ t)]),
    sq_eq_zero_iff.mp (by dsimp [E] at hEt_le; nlinarith [sq_nonneg (g₁ t)])⟩

private lemma twoPatchField_ge_neg_of_isLocalForwardODESol
    {D lam₁ lam₂ k₁ k₂ k₀ T : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hD : 0 < D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₀ : 0 ≤ k₀)
    (hx : IsLocalForwardODESol (twoPatchField D lam₁ lam₂ k₁ k₂) univ x₀ T x)
    (hx₀₁ : -k₀ ≤ x₀.1) (hx₀₂ : -k₀ ≤ x₀.2) :
    ∀ t ∈ Icc 0 T, -k₀ ≤ (x t).1 ∧ -k₀ ≤ (x t).2 := by
  let g₁ : ℝ → ℝ := fun t ↦ min ((x t).1 + k₀) 0
  let g₂ : ℝ → ℝ := fun t ↦ min ((x t).2 + k₀) 0
  let E' : ℝ → ℝ := fun t ↦
    2 * (g₁ t * (twoPatchField D lam₁ lam₂ k₁ k₂ (x t)).1 +
      g₂ t * (twoPatchField D lam₁ lam₂ k₁ k₂ (x t)).2)
  have hg₁ : ContinuousOn g₁ (Icc 0 T) := by
    have h1 := continuous_fst.comp_continuousOn hx.continuousOn; dsimp [g₁]; fun_prop
  have hg₂ : ContinuousOn g₂ (Icc 0 T) := by
    have h2 := continuous_snd.comp_continuousOn hx.continuousOn; dsimp [g₂]; fun_prop
  have hzero := eq_zero_of_sq_add_sq_nonpos (g₁ := g₁) (g₂ := g₂) (E' := E') hg₁ hg₂
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have hxt := hx.hasDerivAt ht
      have hd1 := (hasDerivAt_sq_min_zero ((x t).1 + k₀)).comp t
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).add_const k₀)
      have hd2 := (hasDerivAt_sq_min_zero ((x t).2 + k₀)).comp t
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).add_const k₀)
      exact ((hd1.add hd2).congr_deriv (by dsimp [E', g₁, g₂]; ring)).hasDerivWithinAt)
    (fun t _ ↦ by
      have hm := monotone_mul_sub_nonneg (m := fun s : ℝ ↦ min s 0)
        (monotone_id.min monotone_const) ((x t).1 + k₀) ((x t).2 + k₀)
      have hreac : ∀ (lam k u : ℝ), 0 < lam → 0 < k →
          min (u + k₀) 0 * (lam * u * (1 - u / k) * (u / k - 1 / 2)) ≤ 0 := fun lam k u hl hk ↦ by
        rcases le_or_gt (u + k₀) 0 with hu | hu
        · rw [min_eq_left hu]
          rcases lt_or_eq_of_le (by linarith : u ≤ 0) with hun | rfl
          · have h1 : 0 < 1 - u / k := by nlinarith [div_neg_of_neg_of_pos hun hk]
            have h2 : u / k - 1 / 2 < 0 := by linarith [div_neg_of_neg_of_pos hun hk]
            exact mul_nonpos_of_nonpos_of_nonneg hu
              (mul_pos_of_neg_of_neg
                (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hl hun) h1) h2).le
          · simp
        · rw [min_eq_right hu.le, zero_mul]
      have h1 := hreac lam₁ k₁ (x t).1 hlam₁ hk₁
      have h2 := hreac lam₂ k₂ (x t).2 hlam₂ hk₂
      change 2 * (g₁ t * (twoPatchField D lam₁ lam₂ k₁ k₂ (x t)).1 +
        g₂ t * (twoPatchField D lam₁ lam₂ k₁ k₂ (x t)).2) ≤ 0
      rw [twoPatchField_apply]; dsimp [g₁, g₂]; nlinarith)
    (min_eq_right (by rw [hx.apply_zero]; linarith))
    (min_eq_right (by rw [hx.apply_zero]; linarith)) hx.nonneg
  intro t ht
  have h1 : 0 ≤ (x t).1 + k₀ := by rw [← min_eq_right_iff]; exact (hzero t ht).1
  have h2 : 0 ≤ (x t).2 + k₀ := by rw [← min_eq_right_iff]; exact (hzero t ht).2
  exact ⟨by linarith, by linarith⟩

private lemma twoPatchField_le_of_isLocalForwardODESol
    {D lam₁ lam₂ k₁ k₂ k T : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hD : 0 < D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hk₂ : 0 < k₂) (hk₂₁ : k₂ ≤ k₁) (hk₁k : k₁ ≤ k)
    (hx : IsLocalForwardODESol (twoPatchField D lam₁ lam₂ k₁ k₂) univ x₀ T x)
    (hx₀₁ : x₀.1 ≤ k) (hx₀₂ : x₀.2 ≤ k) :
    ∀ t ∈ Icc 0 T, (x t).1 ≤ k ∧ (x t).2 ≤ k := by
  let g₁ : ℝ → ℝ := fun t ↦ max ((x t).1 - k) 0
  let g₂ : ℝ → ℝ := fun t ↦ max ((x t).2 - k) 0
  let E' : ℝ → ℝ := fun t ↦
    2 * (g₁ t * (twoPatchField D lam₁ lam₂ k₁ k₂ (x t)).1 +
      g₂ t * (twoPatchField D lam₁ lam₂ k₁ k₂ (x t)).2)
  have hg₁ : ContinuousOn g₁ (Icc 0 T) := by
    have h1 := continuous_fst.comp_continuousOn hx.continuousOn; dsimp [g₁]; fun_prop
  have hg₂ : ContinuousOn g₂ (Icc 0 T) := by
    have h2 := continuous_snd.comp_continuousOn hx.continuousOn; dsimp [g₂]; fun_prop
  have hzero := eq_zero_of_sq_add_sq_nonpos (g₁ := g₁) (g₂ := g₂) (E' := E') hg₁ hg₂
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have hxt := hx.hasDerivAt ht
      have hd1 := (hasDerivAt_sq_max_zero ((x t).1 - k)).comp t
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).sub_const k)
      have hd2 := (hasDerivAt_sq_max_zero ((x t).2 - k)).comp t
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).sub_const k)
      exact ((hd1.add hd2).congr_deriv (by dsimp [E', g₁, g₂]; ring)).hasDerivWithinAt)
    (fun t _ ↦ by
      have hm := monotone_mul_sub_nonneg (m := fun s : ℝ ↦ max s 0)
        (monotone_id.max monotone_const) ((x t).1 - k) ((x t).2 - k)
      have hreac : ∀ (lam ki u : ℝ), 0 < lam → 0 < ki → ki ≤ k →
          max (u - k) 0 * (lam * u * (1 - u / ki) * (u / ki - 1 / 2)) ≤ 0 :=
        fun lam ki u hl hki hkik ↦ by
          rcases le_or_gt (u - k) 0 with hu | hu
          · rw [max_eq_right hu, zero_mul]
          · rw [max_eq_left hu.le]
            have hki_u : ki < u := by linarith
            have h1 : 1 - u / ki < 0 := sub_neg.mpr ((one_lt_div hki).mpr hki_u)
            have h2 : 0 < u / ki - 1 / 2 := by linarith [(one_lt_div hki).mpr hki_u]
            exact mul_nonpos_of_nonneg_of_nonpos hu.le
              (mul_neg_of_neg_of_pos
                (mul_neg_of_pos_of_neg (mul_pos hl (hki.trans hki_u)) h1) h2).le
      have h1 := hreac lam₁ k₁ (x t).1 hlam₁ (hk₂.trans_le hk₂₁) hk₁k
      have h2 := hreac lam₂ k₂ (x t).2 hlam₂ hk₂ (hk₂₁.trans hk₁k)
      change 2 * (g₁ t * (twoPatchField D lam₁ lam₂ k₁ k₂ (x t)).1 +
        g₂ t * (twoPatchField D lam₁ lam₂ k₁ k₂ (x t)).2) ≤ 0
      rw [twoPatchField_apply]; dsimp [g₁, g₂]; nlinarith)
    (max_eq_right (by rw [hx.apply_zero]; linarith))
    (max_eq_right (by rw [hx.apply_zero]; linarith)) hx.nonneg
  intro t ht
  have h1 : (x t).1 - k ≤ 0 := by rw [← max_eq_right_iff]; exact (hzero t ht).1
  have h2 : (x t).2 - k ≤ 0 := by rw [← max_eq_right_iff]; exact (hzero t ht).2
  exact ⟨by linarith, by linarith⟩

/-- For `D, lam₁, lam₂, k₂ > 0` and `k₂ ≤ k₁ ≤ k`, the nonnegative square `[0, k] × [0, k]` is
positively invariant under `ODE.twoPatchField D lam₁ lam₂ k₁ k₂`. -/
theorem isPositivelyInvariant_twoPatchField_nonnegBox
    {D lam₁ lam₂ k₁ k₂ k : ℝ} (hD : 0 < D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hk₂ : 0 < k₂) (hk₂₁ : k₂ ≤ k₁) (hk₁k : k₁ ≤ k) :
    IsPositivelyInvariant (twoPatchField D lam₁ lam₂ k₁ k₂) (Icc 0 k ×ˢ Icc 0 k) := by
  intro x hx hx₀ t ht
  have hloc := hx.restrict_Icc ht
  have hk₁ : 0 < k₁ := hk₂.trans_le hk₂₁
  have hge := twoPatchField_ge_neg_of_isLocalForwardODESol hD hlam₁ hlam₂ hk₁ hk₂ le_rfl hloc
    (by simpa using hx₀.1.1) (by simpa using hx₀.2.1) t ⟨ht, le_rfl⟩
  have hle := twoPatchField_le_of_isLocalForwardODESol hD hlam₁ hlam₂ hk₂ hk₂₁ hk₁k hloc
    hx₀.1.2 hx₀.2.2 t ⟨ht, le_rfl⟩
  exact ⟨⟨by linarith [hge.1], hle.1⟩, ⟨by linarith [hge.2], hle.2⟩⟩

/-- For `D, lam₁, lam₂, k₂ > 0` and `k₂ ≤ k₁ ≤ k`, the symmetric square `[-k, k] × [-k, k]` is
positively invariant under `ODE.twoPatchField D lam₁ lam₂ k₁ k₂`. -/
theorem isPositivelyInvariant_twoPatchField_symmBox
    {D lam₁ lam₂ k₁ k₂ k : ℝ} (hD : 0 < D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hk₂ : 0 < k₂) (hk₂₁ : k₂ ≤ k₁) (hk₁k : k₁ ≤ k) :
    IsPositivelyInvariant (twoPatchField D lam₁ lam₂ k₁ k₂) (Icc (-k) k ×ˢ Icc (-k) k) := by
  intro x hx hx₀ t ht
  have hloc := hx.restrict_Icc ht
  have hk₁ : 0 < k₁ := hk₂.trans_le hk₂₁
  have hk : 0 ≤ k := hk₁.le.trans hk₁k
  have hge := twoPatchField_ge_neg_of_isLocalForwardODESol hD hlam₁ hlam₂ hk₁ hk₂ hk hloc
    hx₀.1.1 hx₀.2.1 t ⟨ht, le_rfl⟩
  have hle := twoPatchField_le_of_isLocalForwardODESol hD hlam₁ hlam₂ hk₂ hk₂₁ hk₁k hloc
    hx₀.1.2 hx₀.2.2 t ⟨ht, le_rfl⟩
  exact ⟨⟨hge.1, hle.1⟩, ⟨hge.2, hle.2⟩⟩

/-- Global forward existence, uniqueness on `[0, ∞)`, and nonnegativity preservation for
`ODE.twoPatchField D lam₁ lam₂ k₁ k₂` from any initial state `p₀ : ℝ × ℝ`. -/
theorem existsUnique_globalForwardODESol_twoPatchField
    {D lam₁ lam₂ k₁ k₂ : ℝ} (hD : 0 < D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hk₂ : 0 < k₂) (hk₂₁ : k₂ ≤ k₁) (p₀ : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol (twoPatchField D lam₁ lam₂ k₁ k₂) univ p₀ x ∧
      (∀ y : ℝ → ℝ × ℝ, IsGlobalForwardODESol (twoPatchField D lam₁ lam₂ k₁ k₂) univ p₀ y →
        EqOn y x (Ici 0)) ∧
      (0 ≤ p₀.1 → 0 ≤ p₀.2 → ∀ t ≥ 0, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2) := by
  let k : ℝ := max k₁ ‖p₀‖
  have hk₁ : 0 < k₁ := hk₂.trans_le hk₂₁
  have hk₁k : k₁ ≤ k := le_max_left _ _
  have hp₀_mem : p₀ ∈ Icc (-k) k ×ˢ Icc (-k) k :=
    ⟨abs_le.mp ((le_max_left _ _).trans (le_max_right k₁ ‖p₀‖)),
      abs_le.mp ((le_max_right _ _).trans (le_max_right k₁ ‖p₀‖))⟩
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → ℝ × ℝ,
      IsLocalForwardODESol (twoPatchField D lam₁ lam₂ k₁ k₂) univ p₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ Icc (-k) k ×ˢ Icc (-k) k := fun T _ x hx t ht ↦ by
    have hge := twoPatchField_ge_neg_of_isLocalForwardODESol hD hlam₁ hlam₂ hk₁ hk₂
      (hk₁.le.trans hk₁k) hx hp₀_mem.1.1 hp₀_mem.2.1 t ht
    have hle := twoPatchField_le_of_isLocalForwardODESol hD hlam₁ hlam₂ hk₂ hk₂₁ hk₁k hx
      hp₀_mem.1.2 hp₀_mem.2.2 t ht
    exact ⟨⟨hge.1, hle.1⟩, ⟨hge.2, hle.2⟩⟩
  obtain ⟨x, hx, _, huniq⟩ := existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_twoPatchField D lam₁ lam₂ k₁ k₂) (isCompact_Icc.prod isCompact_Icc)
    (subset_univ _) hp₀_mem htrap
  refine ⟨x, hx, huniq, fun hp₀₁ hp₀₂ t ht ↦ ?_⟩
  have hmem := isPositivelyInvariant_twoPatchField_nonnegBox hD hlam₁ hlam₂ hk₂ hk₂₁ hk₁k
    x (by rwa [hx.apply_zero]) (by rw [hx.apply_zero]; exact ⟨⟨hp₀₁, hp₀_mem.1.2⟩,
      ⟨hp₀₂, hp₀_mem.2.2⟩⟩) t ht
  exact ⟨hmem.1.1, hmem.2.1⟩

/-- For `D, lam₁, lam₂, k₁, k₂ > 0`, the origin `(0, 0)` is a locally asymptotically stable
equilibrium of `ODE.twoPatchField D lam₁ lam₂ k₁ k₂`. -/
theorem isLocallyAsymptoticallyStable_twoPatchField_zero
    {D lam₁ lam₂ k₁ k₂ : ℝ} (hD : 0 < D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    IsLocallyAsymptoticallyStable (twoPatchField D lam₁ lam₂ k₁ k₂) 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -D - lam₁ / 2 else D)
    else (if j = 0 then D else -D - lam₂ / 2)
  have htr : M.trace < 0 := by
    simp only [M, Matrix.trace_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith
  have hdet : 0 < M.det := by
    simp only [M, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    have heq : (-D - lam₁ / 2) * (-D - lam₂ / 2) - D * D =
        D * (lam₁ + lam₂) / 2 + lam₁ * lam₂ / 4 := by ring
    rw [heq]; positivity
  exact isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (twoPatchField_zero D lam₁ lam₂ k₁ k₂)
    (hasFDerivAt_twoPatchField_zero D lam₁ lam₂ hk₁.ne' hk₂.ne') htr hdet

/-- Coercive gradient potential for `-ODE.twoPatchField D lam₁ lam₂ k₁ k₂`. -/
noncomputable def metapopPotential (D lam₁ lam₂ k₁ k₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (D / 2) * (p.1 - p.2) ^ 2 + (lam₁ / (4 * k₁ ^ 2)) * p.1 ^ 2 * (p.1 - k₁) ^ 2 +
    (lam₂ / (4 * k₂ ^ 2)) * p.2 ^ 2 * (p.2 - k₂) ^ 2

theorem metapopPotential_def (D lam₁ lam₂ k₁ k₂ : ℝ) :
    metapopPotential D lam₁ lam₂ k₁ k₂ = fun p : ℝ × ℝ ↦
      (D / 2) * (p.1 - p.2) ^ 2 + (lam₁ / (4 * k₁ ^ 2)) * p.1 ^ 2 * (p.1 - k₁) ^ 2 +
        (lam₂ / (4 * k₂ ^ 2)) * p.2 ^ 2 * (p.2 - k₂) ^ 2 := rfl

@[simp, grind =]
theorem metapopPotential_apply (D lam₁ lam₂ k₁ k₂ : ℝ) (p : ℝ × ℝ) :
    metapopPotential D lam₁ lam₂ k₁ k₂ p =
      (D / 2) * (p.1 - p.2) ^ 2 + (lam₁ / (4 * k₁ ^ 2)) * p.1 ^ 2 * (p.1 - k₁) ^ 2 +
        (lam₂ / (4 * k₂ ^ 2)) * p.2 ^ 2 * (p.2 - k₂) ^ 2 := rfl

private lemma hasDerivAt_quarticWell (lam k u : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (lam / (4 * k ^ 2)) * t ^ 2 * (t - k) ^ 2)
      (-(lam * u * (1 - u / k) * (u / k - 1 / 2))) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (lam / (4 * k ^ 2)) * t ^ 2)
      ((lam / (4 * k ^ 2)) * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul (lam / (4 * k ^ 2))
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - k) ^ 2) (2 * (u - k)) u := by
    have hs := (hasDerivAt_id' u).sub_const k
    simpa only [sq] using (hs.fun_mul hs).congr_deriv (by ring)
  refine (h1.fun_mul h2).congr_deriv ?_
  field_simp [hk]; ring

/-- Whenever `k₁ ≠ 0` and `k₂ ≠ 0`, `ODE.metapopPotential D lam₁ lam₂ k₁ k₂` is Fréchet
differentiable everywhere with gradient `-ODE.twoPatchField D lam₁ lam₂ k₁ k₂`. -/
theorem hasFDerivAt_metapopPotential (D lam₁ lam₂ : ℝ) {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (p : ℝ × ℝ) :
    HasFDerivAt (metapopPotential D lam₁ lam₂ k₁ k₂)
      ((-(twoPatchField D lam₁ lam₂ k₁ k₂ p).1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(twoPatchField D lam₁ lam₂ k₁ k₂ p).2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rw [metapopPotential_def]
  have hd_diff : HasFDerivAt (fun q : ℝ × ℝ ↦ (D / 2) * (q.1 - q.2) ^ 2)
      ((D * (p.1 - p.2)) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have hsub : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 - q.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_sub
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hpow := ((hasDerivAt_pow 2 (p.1 - p.2)).const_mul (D / 2)).comp_hasFDerivAt p hsub
    refine hpow.congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
    simp only [smul_apply, sub_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hd_x₁ := (hasDerivAt_quarticWell lam₁ k₁ p.1 hk₁).comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hd_x₂ := (hasDerivAt_quarticWell lam₂ k₂ p.2 hk₂).comp_hasFDerivAt p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  refine ((hd_diff.fun_add hd_x₁).fun_add hd_x₂).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, twoPatchField_apply]; ring

/-- Every sublevel set `{p | ODE.metapopPotential D lam₁ lam₂ k₁ k₂ p ≤ c}` is bounded in `ℝ × ℝ`
whenever `0 ≤ D`, `0 < lam₁`, `0 < lam₂`, `k₁ ≠ 0`, and `k₂ ≠ 0`. -/
theorem isBounded_sublevel_metapopPotential {D lam₁ lam₂ k₁ k₂ : ℝ}
    (hD : 0 ≤ D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (c : ℝ) :
    Bornology.IsBounded {p : ℝ × ℝ | metapopPotential D lam₁ lam₂ k₁ k₂ p ≤ c} := by
  have hcomp_bd : ∀ (lam k u : ℝ), 0 < lam → k ≠ 0 →
      (lam / (4 * k ^ 2)) * u ^ 2 * (u - k) ^ 2 ≤ c →
      |u| ≤ |k| + (4 * k ^ 2 / lam) * max c 0 + 1 := fun lam k u hl hk hle ↦ by
    let M : ℝ := (4 * k ^ 2 / lam) * max c 0
    have hM : 0 ≤ M := by positivity
    have hku : u ^ 2 * (u - k) ^ 2 ≤ M := by
      have hk4 : 0 < 4 * k ^ 2 / lam := div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hk)) hl
      calc u ^ 2 * (u - k) ^ 2
          = (4 * k ^ 2 / lam) * ((lam / (4 * k ^ 2)) * u ^ 2 * (u - k) ^ 2) := by
              field_simp [hl.ne', hk]
        _ ≤ (4 * k ^ 2 / lam) * max c 0 :=
            mul_le_mul_of_nonneg_left (hle.trans (le_max_left c 0)) hk4.le
    by_contra hgt; push Not at hgt
    have h1 : 1 ≤ |u| := by linarith [abs_nonneg k]
    have h2 : M + 1 ≤ |u - k| := by
      have htri : |u| ≤ |u - k| + |k| := by simpa using abs_add_le (u - k) k
      linarith
    have hsq1 : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
    have hsq2 : (M + 1) ^ 2 ≤ (u - k) ^ 2 := by
      rw [← sq_abs (u - k)]; exact sq_le_sq' (by linarith) h2
    have hprod : (M + 1) ^ 2 ≤ u ^ 2 * (u - k) ^ 2 := by nlinarith [sq_nonneg (u - k)]
    nlinarith [sq_nonneg M]
  let R : ℝ := max (|k₁| + (4 * k₁ ^ 2 / lam₁) * max c 0 + 1)
    (|k₂| + (4 * k₂ ^ 2 / lam₂) * max c 0 + 1)
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun p hp ↦ ?_⟩
  rw [mem_ofPred_eq, metapopPotential_apply] at hp
  have ht0 : 0 ≤ (D / 2) * (p.1 - p.2) ^ 2 := by positivity
  have ht1 : 0 ≤ (lam₁ / (4 * k₁ ^ 2)) * p.1 ^ 2 * (p.1 - k₁) ^ 2 := by positivity
  have ht2 : 0 ≤ (lam₂ / (4 * k₂ ^ 2)) * p.2 ^ 2 * (p.2 - k₂) ^ 2 := by positivity
  exact max_le ((hcomp_bd lam₁ k₁ p.1 hlam₁ hk₁ (by linarith)).trans (le_max_left _ _))
    ((hcomp_bd lam₂ k₂ p.2 hlam₂ hk₂ (by linarith)).trans (le_max_right _ _))

/-- **Main global extinction theorem**: under `max lam₁ lam₂ < 4 * D`, `2 * k₂ < k₁`, and the
two-sided capacity-weighted reaction ratio bounds on `lam₁ / lam₂`, `(0, 0)` is the unique
stationary point of `ODE.twoPatchField D lam₁ lam₂ k₁ k₂`, is globally asymptotically stable in
both `Set.univ` and the nonnegative quadrant `{p | 0 ≤ p.1 ∧ 0 ≤ p.2}`, and every global forward
solution starting anywhere in `ℝ × ℝ` converges to `0` as `t → +∞`. -/
theorem global_extinction_main
    {D lam₁ lam₂ k₁ k₂ : ℝ} (hD : 0 < D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hk₂ : 0 < k₂) (hdiff : max lam₁ lam₂ < 4 * D) (hcap : 2 * k₂ < k₁)
    (hratio_lo : max (2 * Real.sqrt 3 * k₁ ^ 2 / (9 * (k₁ - k₂) * (2 * k₁ - k₂)))
        (Real.sqrt 3 * k₁ ^ 2 / (18 * (k₁ - 2 * k₂) * (k₁ - k₂))) < lam₁ / lam₂)
    (hratio_hi : lam₁ / lam₂ < 9 * (k₁ - 2 * k₂) * (k₁ - k₂) / (2 * Real.sqrt 3 * k₂ ^ 2)) :
    (∀ p : ℝ × ℝ, twoPatchField D lam₁ lam₂ k₁ k₂ p = 0 ↔ p = 0) ∧
      IsGloballyAsymptoticallyStableIn (twoPatchField D lam₁ lam₂ k₁ k₂) univ 0 ∧
      IsGloballyAsymptoticallyStableIn (twoPatchField D lam₁ lam₂ k₁ k₂)
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} 0 ∧
      (∀ p₀ : ℝ × ℝ, ∃ x : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (twoPatchField D lam₁ lam₂ k₁ k₂) univ p₀ x ∧
        Tendsto x atTop (𝓝 0)) := by
  have hk₁ : 0 < k₁ := by linarith
  have hk₂₁ : k₂ ≤ k₁ := by linarith
  let α : ℝ := lam₁ / D; let β : ℝ := lam₂ / D; let γ : ℝ := k₂ / k₁
  have hα₀ : 0 < α := div_pos hlam₁ hD
  have hα₁ : α < 4 := (div_lt_iff₀ hD).mpr (by linarith [le_max_left lam₁ lam₂])
  have hβ₀ : 0 < β := div_pos hlam₂ hD
  have hβ₁ : β < 4 := (div_lt_iff₀ hD).mpr (by linarith [le_max_right lam₁ lam₂])
  have hγ₀ : 0 < γ := div_pos hk₂ hk₁
  have hγ₁ : γ < 1 / 2 := by dsimp [γ]; rw [div_lt_div_iff₀ hk₁ (by norm_num)]; linarith
  have heqαβ : α / β = lam₁ / lam₂ := by dsimp [α, β]; field_simp [hD.ne']
  have hlo : max (2 * Real.sqrt 3 / (9 * (1 - γ) * (2 - γ)))
      (Real.sqrt 3 / (18 * (1 - 2 * γ) * (1 - γ))) < α / β := by
    have heq₁ : 2 * Real.sqrt 3 / (9 * (1 - γ) * (2 - γ)) =
        2 * Real.sqrt 3 * k₁ ^ 2 / (9 * (k₁ - k₂) * (2 * k₁ - k₂)) := by
      dsimp [γ]; field_simp [hk₁.ne', (by linarith : k₁ - k₂ ≠ 0), (by linarith : 2 * k₁ - k₂ ≠ 0)]
    have heq₂ : Real.sqrt 3 / (18 * (1 - 2 * γ) * (1 - γ)) =
        Real.sqrt 3 * k₁ ^ 2 / (18 * (k₁ - 2 * k₂) * (k₁ - k₂)) := by
      dsimp [γ]; field_simp [hk₁.ne', (by linarith : k₁ - 2 * k₂ ≠ 0), (by linarith : k₁ - k₂ ≠ 0)]
    rw [heq₁, heq₂, heqαβ]; exact hratio_lo
  have hhi : α / β < 9 * (1 - 2 * γ) * (1 - γ) / (2 * Real.sqrt 3 * γ ^ 2) := by
    have heq₃ : 9 * (1 - 2 * γ) * (1 - γ) / (2 * Real.sqrt 3 * γ ^ 2) =
        9 * (k₁ - 2 * k₂) * (k₁ - k₂) / (2 * Real.sqrt 3 * k₂ ^ 2) := by
      dsimp [γ]; field_simp [hk₁.ne', hk₂.ne']
    rw [heq₃, heqαβ]; exact hratio_hi
  have hbal := eq_zero_of_balancedTwoPatchField_eq_zero hα₀ hα₁ hβ₀ hβ₁ hγ₀ hγ₁ hlo hhi
  have huniq_eq : ∀ p : ℝ × ℝ, twoPatchField D lam₁ lam₂ k₁ k₂ p = 0 ↔ p = 0 := fun p ↦ by
    rw [twoPatchField_eq_zero_iff_balancedTwoPatchField hD.ne' hk₁.ne' hk₂.ne', hbal]
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, hk₁.ne', hk₂.ne',
      or_false]
  let f := twoPatchField D lam₁ lam₂ k₁ k₂
  let V := metapopPotential D lam₁ lam₂ k₁ k₂
  let W : ℝ × ℝ → ℝ := fun p ↦ (f p).1 ^ 2 + (f p).2 ^ 2
  have hf_cont : Continuous f := (contDiff_twoPatchField (n := 1) D lam₁ lam₂ k₁ k₂).continuous
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun p ↦
    (hasFDerivAt_metapopPotential D lam₁ lam₂ hk₁.ne' hk₂.ne' p).continuousAt
  have hW_cont : Continuous W :=
    ((continuous_fst.comp hf_cont).pow 2).add ((continuous_snd.comp hf_cont).pow 2)
  have hconv : ∀ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol f univ (x 0) x →
      Tendsto x atTop (𝓝 0) := fun x hx ↦ by
    let y : ℝ → ℝ × ℝ := fun t ↦ x (t + 1)
    have hy_deriv : ∀ t ≥ 0, HasDerivAt y (f (y t)) t := fun t ht ↦ by
      have hc := (hx.hasDerivAt (by linarith : 0 < t + 1)).scomp t ((hasDerivAt_id' t).add_const 1)
      simpa only [Function.comp_def, one_smul, id_eq, y] using hc
    have hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ y) (-W (y t)) (Ici t) t := fun t ht ↦ by
      have hd := (hasFDerivAt_metapopPotential D lam₁ lam₂ hk₁.ne' hk₂.ne' (y t)).comp_hasDerivAt
        t (hy_deriv t ht)
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, W]; ring
    have hinv : ∀ z : ℝ → ℝ × ℝ, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
        (∀ t ≥ 0, z t ∈ {q : ℝ × ℝ | V q ≤ V (y 0) ∧ W q = 0}) →
        ∀ t ≥ 0, z t = 0 := fun z _ hz_in t ht ↦ by
      have hWt : W (z t) = 0 := (hz_in t ht).2
      dsimp [W] at hWt
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hWt
      exact (huniq_eq (z t)).mp (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
    have hy_lim : Tendsto y atTop (𝓝 0) := tendsto_of_lasalle_of_isBounded hf_cont hy_deriv hV_cont
      (isBounded_sublevel_metapopPotential hD.le hlam₁ hlam₂ hk₁.ne' hk₂.ne' (V (y 0)))
      hW_cont (fun q ↦ by dsimp [W]; positivity) hVd (fun _ _ ↦ le_rfl) hinv
    refine (hy_lim.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).congr' ?_
    filter_upwards with t; simp [y]
  have hstab : IsLyapunovStable f 0 :=
    (isLocallyAsymptoticallyStable_twoPatchField_zero hD hlam₁ hlam₂ hk₁ hk₂).isLyapunovStable
  refine ⟨huniq_eq, ⟨mem_univ 0, hstab, fun x hx _ ↦ hconv x hx⟩,
    ⟨⟨le_rfl, le_rfl⟩, hstab, fun x hx _ ↦ hconv x hx⟩, fun p₀ ↦ ?_⟩
  obtain ⟨x, hx, _, _⟩ := existsUnique_globalForwardODESol_twoPatchField hD hlam₁ hlam₂ hk₂ hk₂₁ p₀
  exact ⟨x, hx, hconv x (by rwa [hx.apply_zero])⟩

/-- Intended-domain witness for `ODE.global_extinction_main` at `D = 1`, `lam₁ = 1`, `lam₂ = 1`,
`k₁ = 1`, `k₂ = 1 / 3`. -/
theorem exists_global_extinction_witness :
    (∀ p : ℝ × ℝ, twoPatchField 1 1 1 1 (1 / 3) p = 0 ↔ p = 0) ∧
      IsGloballyAsymptoticallyStableIn (twoPatchField 1 1 1 1 (1 / 3)) univ 0 ∧
      IsGloballyAsymptoticallyStableIn (twoPatchField 1 1 1 1 (1 / 3))
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} 0 ∧
      (∀ p₀ : ℝ × ℝ, ∃ x : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (twoPatchField 1 1 1 1 (1 / 3)) univ p₀ x ∧
        Tendsto x atTop (𝓝 0)) := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hlo : max (2 * Real.sqrt 3 * (1 : ℝ) ^ 2 / (9 * (1 - 1 / 3) * (2 * 1 - 1 / 3)))
      (Real.sqrt 3 * (1 : ℝ) ^ 2 / (18 * (1 - 2 * (1 / 3)) * (1 - 1 / 3))) < 1 / 1 := by
    rw [max_lt_iff]; exact ⟨by linarith, by linarith⟩
  have hhi : (1 : ℝ) / 1 <
      9 * (1 - 2 * (1 / 3)) * (1 - 1 / 3) / (2 * Real.sqrt 3 * (1 / 3) ^ 2) := by
    have heq : 9 * (1 - 2 * (1 / 3 : ℝ)) * (1 - 1 / 3) / (2 * Real.sqrt 3 * (1 / 3) ^ 2) =
        9 / Real.sqrt 3 := by field_simp [hsqrt_pos.ne']; ring
    rw [heq, div_one, lt_div_iff₀ hsqrt_pos]; linarith
  exact global_extinction_main (D := 1) (lam₁ := 1) (lam₂ := 1) (k₁ := 1) (k₂ := 1 / 3)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) hlo hhi

end GlobalExtinction

end Papers.arxiv_2412_17461
