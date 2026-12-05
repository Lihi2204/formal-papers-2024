module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.StrongConvexQuad

/-!
# Global Accelerated Convergence of `AOR-HB` for General Strongly Convex Objectives (Theorem 1.1)

Formalization of the general strongly convex `L`-smooth convergence analysis from Appendix C and
Theorem 1.1 (`thm:convergence rate of AOR-HB`) of Jingrong Wei and Long Chen, *Accelerated
Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
Generalization* (`arXiv:2406.09772`, staged revision `arXiv:2406.09772v2`, Sections 1–2 and
Appendix C), on arbitrary real inner product and Hilbert spaces under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Bregman & modified Lyapunov functionals**: `agdModifiedLyapunov`, `agdLyapunovBregman`,
  `bregmanModifiedLyapunov`, `agdLyapunovBregman_eq_agdLyapunov`,
  `bregmanModifiedLyapunov_eq_agdModifiedLyapunov`.
- **Cross-term bounds & telescoping identities (Appendix C)**:
  `abs_mul_inner_sub_grad_le_agdLyapunovBregman`, `agdLyapunovBregman_cross_bounds`,
  `agdModifiedLyapunov_bounds`, `bregmanModifiedLyapunov_bounds`, `agdLyapunov_sub_eq_bregman`,
  `agdLyapunovBregman_sub_eq`, `agdModifiedLyapunov_diff_eq`,
  `aorhb_modified_lyapunov_one_step_decay`, `aorhb_modified_lyapunov_decay`.
- **Theorem 1.1 (`thm:convergence rate of AOR-HB`)**:
  `thm_convergence_rate_of_aorhb_with_step`, `thm_convergence_rate_of_aorhb`,
  `thm_convergence_rate_of_aorhb_hilbert`, `thm_convergence_rate_of_aorhb_threeTerm`,
  `thm_convergence_rate_of_aorhb_threeTerm_of_init_eq`.
- **Non-vacuity witnesses**: `exists_nontrivial_agdFlow_witness`,
  `exists_nontrivial_aorhb_convergence_witness`.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772`, `arXiv:2406.09772v2`):

- Appendix C (`eq: AGD Lyapunov`, `eq: AGD discrete Lyapunov 2`, `lem:cross Breg`, `eq:EalphaA1`,
  `eq:correctionIEappendix`, `eq:EalphaAbridgeappendix`, `eq: decay of E quadratic appendix`,
  lines 1266–1388): `agdModifiedLyapunov`, `agdLyapunovBregman`,
  `agdLyapunovBregman_cross_bounds`, `agdModifiedLyapunov_bounds`, `agdModifiedLyapunov_diff_eq`,
  `aorhb_modified_lyapunov_one_step_decay`.
- Section 1, Theorem 1.1 (Eq. (8), lines 184–192):
  `thm_convergence_rate_of_aorhb_with_step`, `thm_convergence_rate_of_aorhb`,
  `thm_convergence_rate_of_aorhb_hilbert`, `thm_convergence_rate_of_aorhb_threeTerm`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2406_09772

/-! ### Private Loewner and geometric decay helpers -/

private lemma loewner_abs_bound_gen {μ L α a b c : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα : 0 ≤ α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcs : c ^ 2 ≤ a * (L * b)) :
    |2 * α * c| ≤ (α / Real.sqrt (μ / L)) * (a + μ * b) := by
  let s := Real.sqrt (L / μ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hL hμ)
  have hinv : s = 1 / Real.sqrt (μ / L) := by
    dsimp [s]; rw [Real.sqrt_div hL.le, Real.sqrt_div hμ.le, one_div_div]
  have hL_eq : L = s ^ 2 * μ := by rw [Real.sq_sqrt (div_pos hL hμ).le, div_mul_cancel₀ _ hμ.ne']
  have hprod : (2 * |c|) ^ 2 ≤ (s * (a + μ * b)) ^ 2 := by
    calc (2 * |c|) ^ 2 = 4 * c ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      _ ≤ 4 * (a * (L * b)) := by linarith
      _ = 4 * ((s * a) * (s * (μ * b))) := by rw [hL_eq]; ring
      _ ≤ (s * a + s * (μ * b)) ^ 2 := by nlinarith [sq_nonneg (s * a - s * (μ * b))]
      _ = (s * (a + μ * b)) ^ 2 := by ring
  have habs : 2 * |c| ≤ (1 / Real.sqrt (μ / L)) * (a + μ * b) := by
    rw [← hinv]; exact (sq_le_sq₀ (by positivity) (by positivity)).mp hprod
  have hmul := mul_le_mul_of_nonneg_left habs hα
  rw [show |2 * α * c| = α * (2 * |c|) by
    rw [show 2 * α * c = α * (2 * c) by ring, abs_mul, abs_of_nonneg hα, abs_mul,
      abs_of_nonneg zero_le_two]]
  linarith [show α * ((1 / Real.sqrt (μ / L)) * (a + μ * b)) =
    (α / Real.sqrt (μ / L)) * (a + μ * b) by ring]

private lemma norm_sq_sub_eq_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    ‖u‖ ^ 2 - ‖v‖ ^ 2 = 2 * ⟪u, u - v⟫_ℝ - ‖u - v‖ ^ 2 := by
  have hid : ‖v‖ ^ 2 = ‖u - (u - v)‖ ^ 2 := by rw [sub_sub_cancel]
  rw [hid, norm_sub_sq_real u (u - v)]; ring

private lemma inner_cross_diff_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g₁ g₀ v₁ v₀ : E) :
    ⟪g₁, v₁⟫_ℝ - ⟪g₀, v₀⟫_ℝ = ⟪g₁, v₁ - v₀⟫_ℝ + ⟪v₁, g₁ - g₀⟫_ℝ - ⟪v₁ - v₀, g₁ - g₀⟫_ℝ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_comm v₁ g₁, real_inner_comm v₀ g₁,
    real_inner_comm v₀ g₀]
  ring

private lemma geom_decay_of_step_gen {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m : ℕ, u (m + 1) - u m ≤ -c * u (m + 1)) (k : ℕ) :
    u k ≤ (1 / (1 + c)) ^ k * u 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < 1 + c := by positivity
    have hstep : u (m + 1) ≤ (1 / (1 + c)) * u m := by
      calc u (m + 1) = (1 / (1 + c)) * ((1 + c) * u (m + 1)) := by field_simp
        _ ≤ (1 / (1 + c)) * u m := mul_le_mul_of_nonneg_left (by linarith [h m]) (by positivity)
    rw [pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-! ### General strongly convex Appendix C proof and Theorem 1.1 -/

section GeneralConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Modified Lyapunov energy `ℰ^α(x, y) = ℰ(x, y) + α * ⟪gradf x - gradf xStar, y - xStar⟫_ℝ`. -/
def agdModifiedLyapunov (μ α : ℝ) (f : E → ℝ) (gradf : E → E) (xStar x y : E) : ℝ :=
  agdLyapunov μ f xStar x y + α * ⟪gradf x - gradf xStar, y - xStar⟫_ℝ

/-- Defining formula for `agdModifiedLyapunov`. -/
theorem agdModifiedLyapunov_def (μ α : ℝ) (f : E → ℝ) (gradf : E → E) (xStar x y : E) :
    agdModifiedLyapunov μ α f gradf xStar x y =
      agdLyapunov μ f xStar x y + α * ⟪gradf x - gradf xStar, y - xStar⟫_ℝ := rfl

/-- At `(xStar, xStar)`, `agdModifiedLyapunov` vanishes. -/
@[simp, grind =] theorem agdModifiedLyapunov_self (μ α : ℝ) (f : E → ℝ) (gradf : E → E)
    (xStar : E) :
    agdModifiedLyapunov μ α f gradf xStar xStar xStar = 0 := by
  simp [agdModifiedLyapunov_def]

/-- Bregman Lyapunov divergence `D_ℰ((x₀, y₀), (x₁, y₁)) = D_f(x₀, x₁) + (μ / 2) * ‖y₀ - y₁‖ ^ 2`.
-/
def agdLyapunovBregman (μ : ℝ) (f : E → ℝ) (x₀ y₀ x₁ y₁ : E) : ℝ :=
  bregmanDivergence f x₀ x₁ + (μ / 2) * ‖y₀ - y₁‖ ^ 2

/-- Defining formula for `agdLyapunovBregman`. -/
theorem agdLyapunovBregman_def (μ : ℝ) (f : E → ℝ) (x₀ y₀ x₁ y₁ : E) :
    agdLyapunovBregman μ f x₀ y₀ x₁ y₁ = bregmanDivergence f x₀ x₁ + (μ / 2) * ‖y₀ - y₁‖ ^ 2 :=
  rfl

/-- Diagonal vanishing of `agdLyapunovBregman`. -/
@[simp, grind =] theorem agdLyapunovBregman_self (μ : ℝ) (f : E → ℝ) (x y : E) :
    agdLyapunovBregman μ f x y x y = 0 := by simp [agdLyapunovBregman_def]

/-- Bregman-form modified Lyapunov energy
`D_f(x, x*) + (μ / 2) * ‖y - x*‖ ^ 2 + α * ⟪gradf x - gradf x*, y - x*⟫_ℝ` (valid even when
`gradf x* ≠ 0`, as in composite optimization). -/
def bregmanModifiedLyapunov (μ α : ℝ) (f : E → ℝ) (gradf : E → E) (xStar x y : E) : ℝ :=
  agdLyapunovBregman μ f x y xStar xStar + α * ⟪gradf x - gradf xStar, y - xStar⟫_ℝ

/-- Defining formula for `bregmanModifiedLyapunov`. -/
theorem bregmanModifiedLyapunov_def (μ α : ℝ) (f : E → ℝ) (gradf : E → E) (xStar x y : E) :
    bregmanModifiedLyapunov μ α f gradf xStar x y =
      agdLyapunovBregman μ f x y xStar xStar + α * ⟪gradf x - gradf xStar, y - xStar⟫_ℝ := rfl

/-- At `(xStar, xStar)`, `bregmanModifiedLyapunov` vanishes. -/
@[simp, grind =] theorem bregmanModifiedLyapunov_self (μ α : ℝ) (f : E → ℝ) (gradf : E → E)
    (xStar : E) :
    bregmanModifiedLyapunov μ α f gradf xStar xStar xStar = 0 := by
  simp [bregmanModifiedLyapunov_def]

/-- Anchoring `(x₁, y₁) = (xStar, xStar)` recovers `agdLyapunov` when `gradf xStar = 0`. -/
theorem agdLyapunovBregman_eq_agdLyapunov (μ : ℝ) {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar) (hg0 : gradf xStar = 0) (x y : E) :
    agdLyapunovBregman μ f x y xStar xStar = agdLyapunov μ f xStar x y := by
  rw [agdLyapunovBregman_def, agdLyapunov_eq_bregmanDivergence_add μ hxStar hg0 x y]

/-- When `gradf xStar = 0`, `bregmanModifiedLyapunov` coincides with `agdModifiedLyapunov`. -/
theorem bregmanModifiedLyapunov_eq_agdModifiedLyapunov (μ α : ℝ) {f : E → ℝ} {gradf : E → E}
    {xStar : E} (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar) (hg0 : gradf xStar = 0)
    (x y : E) :
    bregmanModifiedLyapunov μ α f gradf xStar x y =
      agdModifiedLyapunov μ α f gradf xStar x y := by
  rw [bregmanModifiedLyapunov_def, agdModifiedLyapunov_def,
    agdLyapunovBregman_eq_agdLyapunov μ hxStar hg0 x y]

/-- Nonnegativity of `agdLyapunovBregman` for `0 ≤ μ` and `μ`-strongly convex `f`. -/
theorem agdLyapunovBregman_nonneg {μ : ℝ} (hμ : 0 ≤ μ) {f : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) {x₁ : E} (hx₁ : HasFDerivAt f (innerSL ℝ (gradf x₁)) x₁)
    (x₀ y₀ y₁ : E) : 0 ≤ agdLyapunovBregman μ f x₀ y₀ x₁ y₁ := by
  rw [agdLyapunovBregman_def]
  have hb := half_mul_norm_sub_sq_le_bregmanDivergence hf hx₁ x₀
  have hnn : 0 ≤ (μ / 2) * ‖x₁ - x₀‖ ^ 2 := by positivity
  have hy : 0 ≤ (μ / 2) * ‖y₀ - y₁‖ ^ 2 := by positivity
  linarith

/-- Cross-term Cauchy–Schwarz and Bregman divergence upper bound. -/
theorem abs_mul_inner_sub_grad_le_agdLyapunovBregman {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα : 0 ≤ α) {f : E → ℝ} {gradf : E → E} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (x₀ y₀ x₁ y₁ : E) :
    |α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ| ≤
      (α / Real.sqrt (μ / L)) * agdLyapunovBregman μ f x₀ y₀ x₁ y₁ := by
  have hbreg_nn : 0 ≤ bregmanDivergence f x₀ x₁ :=
    (by positivity : 0 ≤ (μ / 2) * ‖x₁ - x₀‖ ^ 2).trans
      (half_mul_norm_sub_sq_le_bregmanDivergence hf (hsmooth.hasFDerivAt x₁) x₀)
  have hgb := div_two_mul_norm_grad_sub_sq_le_bregmanDivergence hL
    (hf.convexOn (fun _ ↦ by positivity)) hsmooth x₁ x₀
  rw [norm_sub_rev (gradf x₁) (gradf x₀)] at hgb
  have hcs : ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ ^ 2 ≤
      (2 * bregmanDivergence f x₀ x₁) * (L * ‖y₀ - y₁‖ ^ 2) := by
    have hcs0 := abs_real_inner_le_norm (y₁ - y₀) (gradf x₁ - gradf x₀)
    rw [norm_sub_rev y₁ y₀, norm_sub_rev (gradf x₁) (gradf x₀)] at hcs0
    have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hcs0
    rw [sq_abs, mul_pow] at h1
    have h2 : ‖gradf x₀ - gradf x₁‖ ^ 2 ≤ L * (2 * bregmanDivergence f x₀ x₁) := by
      have hm := mul_le_mul_of_nonneg_left hgb (by positivity : 0 ≤ 2 * L)
      have hid : 2 * L * (1 / (2 * L) * ‖gradf x₀ - gradf x₁‖ ^ 2) = ‖gradf x₀ - gradf x₁‖ ^ 2 := by
        field_simp
      linarith
    nlinarith [sq_nonneg ‖y₀ - y₁‖]
  have hbd := loewner_abs_bound_gen hμ hL hα (mul_nonneg zero_le_two hbreg_nn) (sq_nonneg _) hcs
  have h2a : |2 * α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ| =
      2 * |α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ| := by
    rw [show 2 * α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ =
      2 * (α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ) by ring, abs_mul, abs_of_nonneg zero_le_two]
  rw [agdLyapunovBregman_def]; linarith

/-- Two-sided Bregman cross-term bounds: for `0 < μ`, `0 < L`, and `0 ≤ α`,
`(1 - α / √ρ) * D_ℰ ≤ D_ℰ ± α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ ≤ (1 + α / √ρ) * D_ℰ`. -/
theorem agdLyapunovBregman_cross_bounds {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα : 0 ≤ α)
    {f : E → ℝ} {gradf : E → E} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (x₀ y₀ x₁ y₁ : E) :
    (1 - α / Real.sqrt (μ / L)) * agdLyapunovBregman μ f x₀ y₀ x₁ y₁ ≤
        agdLyapunovBregman μ f x₀ y₀ x₁ y₁ + α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ ∧
      agdLyapunovBregman μ f x₀ y₀ x₁ y₁ + α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ ≤
        (1 + α / Real.sqrt (μ / L)) * agdLyapunovBregman μ f x₀ y₀ x₁ y₁ ∧
      (1 - α / Real.sqrt (μ / L)) * agdLyapunovBregman μ f x₀ y₀ x₁ y₁ ≤
        agdLyapunovBregman μ f x₀ y₀ x₁ y₁ - α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ ∧
      agdLyapunovBregman μ f x₀ y₀ x₁ y₁ - α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ ≤
        (1 + α / Real.sqrt (μ / L)) * agdLyapunovBregman μ f x₀ y₀ x₁ y₁ := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp
    (abs_mul_inner_sub_grad_le_agdLyapunovBregman hμ hL hα hf hsmooth x₀ y₀ x₁ y₁)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Two-sided equivalence bounds for `bregmanModifiedLyapunov`, valid for arbitrary `xStar`
(even when `gradf xStar ≠ 0`):
`0 ≤ (1 - α / √ρ) * D_ℰ((x, y), (x*, x*)) ≤ ℰ^α(x, y) ≤ 2 * D_ℰ((x, y), (x*, x*))`. -/
theorem bregmanModifiedLyapunov_bounds {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα0 : 0 ≤ α)
    (hα : α ≤ Real.sqrt (μ / L)) {f : E → ℝ} {gradf : E → E} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (xStar x y : E) :
    0 ≤ (1 - α / Real.sqrt (μ / L)) * agdLyapunovBregman μ f x y xStar xStar ∧
      (1 - α / Real.sqrt (μ / L)) * agdLyapunovBregman μ f x y xStar xStar ≤
        bregmanModifiedLyapunov μ α f gradf xStar x y ∧
      bregmanModifiedLyapunov μ α f gradf xStar x y ≤
        2 * agdLyapunovBregman μ f x y xStar xStar := by
  have hcb := agdLyapunovBregman_cross_bounds hμ hL hα0 hf hsmooth x y xStar xStar
  have hcross : ⟪xStar - y, gradf xStar - gradf x⟫_ℝ =
      ⟪gradf x - gradf xStar, y - xStar⟫_ℝ := by
    rw [show xStar - y = -(y - xStar) by abel,
      show gradf xStar - gradf x = -(gradf x - gradf xStar) by abel,
      inner_neg_neg, real_inner_comm]
  rw [hcross] at hcb
  have hsr : 0 < Real.sqrt (μ / L) := Real.sqrt_pos.mpr (div_pos hμ hL)
  have h1 : 0 ≤ 1 - α / Real.sqrt (μ / L) := sub_nonneg.mpr ((div_le_one hsr).mpr hα)
  have h2 : 1 + α / Real.sqrt (μ / L) ≤ 2 := by linarith [(div_le_one hsr).mpr hα]
  have hEnn : 0 ≤ agdLyapunovBregman μ f x y xStar xStar :=
    agdLyapunovBregman_nonneg hμ.le hf (hsmooth.hasFDerivAt xStar) x y xStar
  rw [bregmanModifiedLyapunov_def]
  exact ⟨mul_nonneg h1 hEnn, by linarith [hcb.1],
    by nlinarith [hcb.2.1, mul_le_mul_of_nonneg_right h2 hEnn]⟩

/-- Two-sided equivalence bounds between `agdLyapunov` and `agdModifiedLyapunov`:
`0 ≤ (1 - α / √ρ) * ℰ(x, y) ≤ ℰ^α(x, y) ≤ 2 * ℰ(x, y)` for `0 ≤ α ≤ √ρ`. -/
theorem agdModifiedLyapunov_bounds {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα0 : 0 ≤ α)
    (hα : α ≤ Real.sqrt (μ / L)) {f : E → ℝ} {gradf : E → E} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {xStar : E} (hmin : IsMinOn f univ xStar)
    (x y : E) :
    0 ≤ (1 - α / Real.sqrt (μ / L)) * agdLyapunov μ f xStar x y ∧
      (1 - α / Real.sqrt (μ / L)) * agdLyapunov μ f xStar x y ≤
        agdModifiedLyapunov μ α f gradf xStar x y ∧
      agdModifiedLyapunov μ α f gradf xStar x y ≤ 2 * agdLyapunov μ f xStar x y := by
  have hg0 : gradf xStar = 0 := grad_eq_zero_of_isMinOn (hsmooth.hasFDerivAt xStar) hmin
  have hbd := bregmanModifiedLyapunov_bounds hμ hL hα0 hα hf hsmooth xStar x y
  rwa [agdLyapunovBregman_eq_agdLyapunov μ (hsmooth.hasFDerivAt xStar) hg0 x y,
    bregmanModifiedLyapunov_eq_agdModifiedLyapunov μ α (hsmooth.hasFDerivAt xStar) hg0 x y]
      at hbd

/-- General Bregman difference identity for `agdLyapunovBregman` anchored at arbitrary `xStar`
(without requiring `gradf xStar = 0`). -/
theorem agdLyapunovBregman_sub_eq {μ : ℝ} {f : E → ℝ} {gradf : E → E} (xStar : E)
    {x₀ y₀ x₁ y₁ : E} (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    (hx₁ : HasFDerivAt f (innerSL ℝ (gradf x₁)) x₁) :
    agdLyapunovBregman μ f x₁ y₁ xStar xStar - agdLyapunovBregman μ f x₀ y₀ xStar xStar =
      ⟪gradf x₁ - gradf xStar, x₁ - x₀⟫_ℝ + μ * ⟪y₁ - xStar, y₁ - y₀⟫_ℝ -
        agdLyapunovBregman μ f x₀ y₀ x₁ y₁ := by
  have hb : bregmanDivergence f x₁ xStar - bregmanDivergence f x₀ xStar =
      ⟪gradf x₁ - gradf xStar, x₁ - x₀⟫_ℝ - bregmanDivergence f x₀ x₁ := by
    have hxy : ⟪gradf xStar, x₁ - xStar⟫_ℝ - ⟪gradf xStar, x₀ - xStar⟫_ℝ =
        ⟪gradf xStar, x₁ - x₀⟫_ℝ := by
      rw [← inner_sub_right, show (x₁ - xStar) - (x₀ - xStar) = x₁ - x₀ by abel]
    have hxy2 : ⟪gradf x₁, x₀ - x₁⟫_ℝ = -⟪gradf x₁, x₁ - x₀⟫_ℝ := by
      rw [show x₀ - x₁ = -(x₁ - x₀) by abel, inner_neg_right]
    rw [bregmanDivergence_eq_sub_inner hxStar x₁, bregmanDivergence_eq_sub_inner hxStar x₀,
      bregmanDivergence_eq_sub_inner hx₁ x₀, inner_sub_left]
    linarith
  have hy : (μ / 2) * (‖y₁ - xStar‖ ^ 2 - ‖y₀ - xStar‖ ^ 2) =
      μ * ⟪y₁ - xStar, y₁ - y₀⟫_ℝ - (μ / 2) * ‖y₀ - y₁‖ ^ 2 := by
    have hnsq := congrArg ((μ / 2) * ·) (norm_sq_sub_eq_gen (y₁ - xStar) (y₀ - xStar))
    rw [show (y₁ - xStar) - (y₀ - xStar) = y₁ - y₀ by abel, norm_sub_rev y₁ y₀] at hnsq
    linarith
  rw [agdLyapunovBregman_def, agdLyapunovBregman_def, agdLyapunovBregman_def]; linarith

/-- Bregman difference identity for `agdLyapunov`: `ℰ(x₁, y₁) - ℰ(x₀, y₀) =
⟪gradf x₁, x₁ - x₀⟫_ℝ + μ * ⟪y₁ - xStar, y₁ - y₀⟫_ℝ - D_ℰ((x₀, y₀), (x₁, y₁))`. -/
theorem agdLyapunov_sub_eq_bregman {μ : ℝ} {f : E → ℝ} {gradf : E → E} (xStar : E)
    {x₀ y₀ x₁ y₁ : E} (hx₁ : HasFDerivAt f (innerSL ℝ (gradf x₁)) x₁) :
    agdLyapunov μ f xStar x₁ y₁ - agdLyapunov μ f xStar x₀ y₀ =
      ⟪gradf x₁, x₁ - x₀⟫_ℝ + μ * ⟪y₁ - xStar, y₁ - y₀⟫_ℝ -
        agdLyapunovBregman μ f x₀ y₀ x₁ y₁ := by
  have hb : bregmanDivergence f x₀ x₁ = f x₀ - f x₁ + ⟪gradf x₁, x₁ - x₀⟫_ℝ := by
    rw [bregmanDivergence_eq_sub_inner hx₁ x₀, show x₀ - x₁ = -(x₁ - x₀) by abel, inner_neg_right]
    ring
  have hy : (μ / 2) * (‖y₁ - xStar‖ ^ 2 - ‖y₀ - xStar‖ ^ 2) =
      μ * ⟪y₁ - xStar, y₁ - y₀⟫_ℝ - (μ / 2) * ‖y₀ - y₁‖ ^ 2 := by
    have hnsq := congrArg ((μ / 2) * ·) (norm_sq_sub_eq_gen (y₁ - xStar) (y₀ - xStar))
    rw [show (y₁ - xStar) - (y₀ - xStar) = y₁ - y₀ by abel, norm_sub_rev y₁ y₀] at hnsq
    linarith
  rw [agdLyapunov_def, agdLyapunov_def, agdLyapunovBregman_def]; linarith

/-- Exact one-step telescoping bridge identity for `agdModifiedLyapunov`. -/
theorem agdModifiedLyapunov_diff_eq {μ α : ℝ} (hμ : μ ≠ 0) (hα : α ≠ 0) {f : E → ℝ}
    {gradf : E → E} {xStar : E} (hg0 : gradf xStar = 0)
    {x y : ℕ → E} {k : ℕ} (hx₁ : HasFDerivAt f (innerSL ℝ (gradf (x (k + 1)))) (x (k + 1)))
    (hk : IsAORHBTwoVarStep μ α gradf x y k) :
    agdModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) -
        agdModifiedLyapunov μ α f gradf xStar (x k) (y k) =
      α * ⟪agdLyapunovGrad μ gradf xStar (x (k + 1)) (y (k + 1)),
          agdFlowField μ gradf (WithLp.toLp 2 (x (k + 1), y (k + 1)))⟫_ℝ -
        agdLyapunovBregman μ f (x k) (y k) (x (k + 1)) (y (k + 1)) -
        α * ⟪y (k + 1) - y k, gradf (x (k + 1)) - gradf (x k)⟫_ℝ := by
  have hsub := agdLyapunov_sub_eq_bregman (μ := μ) xStar hx₁ (x₀ := x k) (y₀ := y k)
    (y₁ := y (k + 1))
  obtain ⟨hx_ie, hy_ie⟩ := aorhb_correctionIE_general hα hk
  have h1 : ⟪gradf (x (k + 1)), x (k + 1) - x k⟫_ℝ =
      α * ⟪gradf (x (k + 1)), y (k + 1) - x (k + 1)⟫_ℝ -
        α * ⟪gradf (x (k + 1)), y (k + 1) - y k⟫_ℝ := by
    rw [hx_ie, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have h2 : μ * ⟪y (k + 1) - xStar, y (k + 1) - y k⟫_ℝ =
      α * ⟪μ • (y (k + 1) - xStar), x (k + 1) - y (k + 1) - μ⁻¹ • gradf (x (k + 1))⟫_ℝ -
        α * ⟪y (k + 1) - xStar, gradf (x (k + 1)) - gradf (x k)⟫_ℝ := by
    rw [hy_ie, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, mul_sub, mul_left_comm μ α,
      mul_left_comm μ α, mul_inv_cancel_left₀ hμ]
  have hcross := inner_cross_diff_id (gradf (x (k + 1))) (gradf (x k))
    (y (k + 1) - xStar) (y k - xStar)
  rw [show (y (k + 1) - xStar) - (y k - xStar) = y (k + 1) - y k by abel] at hcross
  have hdot : ⟪agdLyapunovGrad μ gradf xStar (x (k + 1)) (y (k + 1)),
      agdFlowField μ gradf (WithLp.toLp 2 (x (k + 1), y (k + 1)))⟫_ℝ =
      ⟪gradf (x (k + 1)), y (k + 1) - x (k + 1)⟫_ℝ +
        ⟪μ • (y (k + 1) - xStar), x (k + 1) - y (k + 1) - μ⁻¹ • gradf (x (k + 1))⟫_ℝ := by
    rw [WithLp.prod_inner_apply, agdLyapunovGrad_def, agdFlowField_def]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hαcross := congrArg (α * ·) hcross
  rw [agdModifiedLyapunov_def, agdModifiedLyapunov_def, hg0, sub_zero, sub_zero, hdot]
  linear_combination hsub + h1 + h2 + hαcross

/-- One-step geometric decay inequality for `agdModifiedLyapunov`. -/
theorem aorhb_modified_lyapunov_one_step_decay {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 < α) (hα : α ≤ Real.sqrt (μ / L)) {f : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : E} (hmin : IsMinOn f univ xStar)
    {x y : ℕ → E} {k : ℕ} (hk : IsAORHBTwoVarStep μ α gradf x y k) :
    agdModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) -
        agdModifiedLyapunov μ α f gradf xStar (x k) (y k) ≤
      -α * agdLyapunov μ f xStar (x (k + 1)) (y (k + 1)) ∧
    agdModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) -
        agdModifiedLyapunov μ α f gradf xStar (x k) (y k) ≤
      -(α / 2) * agdModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) := by
  have hg0 : gradf xStar = 0 := grad_eq_zero_of_isMinOn (hsmooth.hasFDerivAt xStar) hmin
  have hcross := (agdLyapunovBregman_cross_bounds hμ hL hα0.le hf hsmooth
    (x k) (y k) (x (k + 1)) (y (k + 1))).1
  have h1 : 0 ≤ 1 - α / Real.sqrt (μ / L) :=
    sub_nonneg.mpr ((div_le_one (Real.sqrt_pos.mpr (div_pos hμ hL))).mpr hα)
  have hbreg_nn := agdLyapunovBregman_nonneg hμ.le hf (hsmooth.hasFDerivAt (x (k + 1)))
    (x k) (y k) (y (k + 1))
  have hslya := agdFlow_strong_lyapunov hμ.ne' hf xStar
    (hsmooth.hasFDerivAt (x (k + 1))) (y (k + 1))
  have hpos_diff : 0 ≤ (μ / 2) * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by positivity
  have hbd := (agdModifiedLyapunov_bounds hμ hL hα0.le hα hf hsmooth hmin
    (x (k + 1)) (y (k + 1))).2.2
  have hr : 0 ≤ agdLyapunovBregman μ f (x k) (y k) (x (k + 1)) (y (k + 1)) +
      α * ⟪y (k + 1) - y k, gradf (x (k + 1)) - gradf (x k)⟫_ℝ :=
    (mul_nonneg h1 hbreg_nn).trans hcross
  have hbridge : agdModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) -
      agdModifiedLyapunov μ α f gradf xStar (x k) (y k) =
      α * ⟪agdLyapunovGrad μ gradf xStar (x (k + 1)) (y (k + 1)),
          agdFlowField μ gradf (WithLp.toLp 2 (x (k + 1), y (k + 1)))⟫_ℝ -
        (agdLyapunovBregman μ f (x k) (y k) (x (k + 1)) (y (k + 1)) +
          α * ⟪y (k + 1) - y k, gradf (x (k + 1)) - gradf (x k)⟫_ℝ) := by
    rw [agdModifiedLyapunov_diff_eq hμ.ne' hα0.ne' hg0 (hsmooth.hasFDerivAt (x (k + 1))) hk]
    ring
  have hs : ⟪agdLyapunovGrad μ gradf xStar (x (k + 1)) (y (k + 1)),
      agdFlowField μ gradf (WithLp.toLp 2 (x (k + 1), y (k + 1)))⟫_ℝ ≤
      -agdLyapunov μ f xStar (x (k + 1)) (y (k + 1)) := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Global geometric decay of `agdModifiedLyapunov` and `agdLyapunov` for general `0 < α ≤ √ρ`.
-/
theorem aorhb_modified_lyapunov_decay {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 < α) (hα : α ≤ Real.sqrt (μ / L)) {f : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : E} (hmin : IsMinOn f univ xStar)
    {x y : ℕ → E} (hsteps : ∀ j : ℕ, IsAORHBTwoVarStep μ α gradf x y j) (k : ℕ) :
    agdModifiedLyapunov μ α f gradf xStar (x k) (y k) ≤
        (1 / (1 + α / 2)) ^ k * agdModifiedLyapunov μ α f gradf xStar (x 0) (y 0) ∧
      agdLyapunov μ f xStar (x (k + 1)) (y (k + 1)) ≤
        α⁻¹ * (1 / (1 + α / 2)) ^ k * agdModifiedLyapunov μ α f gradf xStar (x 0) (y 0) := by
  have hdec := fun m ↦ aorhb_modified_lyapunov_one_step_decay hμ hL hα0 hα hf hsmooth hmin
    (hsteps m)
  have hrate := geom_decay_of_step_gen (u := fun m ↦ agdModifiedLyapunov μ α f gradf xStar (x m)
    (y m)) (by positivity : 0 ≤ α / 2) fun m ↦ (hdec m).2
  refine ⟨hrate k, ?_⟩
  have h1 := (hdec k).1
  have hbd := agdModifiedLyapunov_bounds hμ hL hα0.le hα hf hsmooth hmin (x (k + 1)) (y (k + 1))
  have hnn : 0 ≤ agdModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) :=
    hbd.1.trans hbd.2.1
  calc agdLyapunov μ f xStar (x (k + 1)) (y (k + 1))
      = α⁻¹ * (α * agdLyapunov μ f xStar (x (k + 1)) (y (k + 1))) := by field_simp
    _ ≤ α⁻¹ * agdModifiedLyapunov μ α f gradf xStar (x k) (y k) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hα0.le)
    _ ≤ α⁻¹ * ((1 / (1 + α / 2)) ^ k * agdModifiedLyapunov μ α f gradf xStar (x 0) (y 0)) :=
          mul_le_mul_of_nonneg_left (hrate k) (inv_nonneg.mpr hα0.le)
    _ = α⁻¹ * (1 / (1 + α / 2)) ^ k * agdModifiedLyapunov μ α f gradf xStar (x 0) (y 0) := by ring

/-- Parameterized global linear convergence rate of `AOR-HB` for any step size
`0 < α ≤ √(μ / L)` on an arbitrary real inner product space `E`. -/
theorem thm_convergence_rate_of_aorhb_with_step {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 < α) (hα : α ≤ Real.sqrt (μ / L)) {f : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : E} (hmin : IsMinOn f univ xStar)
    {x y : ℕ → E} (hsteps : ∀ j : ℕ, IsAORHBTwoVarStep μ α gradf x y j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = α⁻¹ * agdModifiedLyapunov μ α f gradf xStar (x 0) (y 0) ∧
      ∀ k : ℕ, f (x (k + 1)) - f xStar + (μ / 2) * ‖y (k + 1) - xStar‖ ^ 2 ≤
        C₀ * (1 / (1 + α / 2)) ^ k := by
  have hbd0 := agdModifiedLyapunov_bounds hμ hL hα0.le hα hf hsmooth hmin (x 0) (y 0)
  have hC0 : 0 ≤ α⁻¹ * agdModifiedLyapunov μ α f gradf xStar (x 0) (y 0) :=
    mul_nonneg (inv_nonneg.mpr hα0.le) (hbd0.1.trans hbd0.2.1)
  refine ⟨α⁻¹ * agdModifiedLyapunov μ α f gradf xStar (x 0) (y 0), hC0, rfl, fun k ↦ ?_⟩
  have hdec := (aorhb_modified_lyapunov_decay hμ hL hα0 hα hf hsmooth hmin hsteps k).2
  rw [agdLyapunov_def] at hdec; linarith

/-- Global accelerated linear convergence rate of `AOR-HB` with step size `α = √(μ / L)` on an
arbitrary real inner product space `E` given a global minimizer `xStar`. -/
theorem thm_convergence_rate_of_aorhb {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : E → ℝ} {gradf : E → E} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {xStar : E} (hmin : IsMinOn f univ xStar)
    {x y : ℕ → E} (hsteps : ∀ j : ℕ, IsAORHBTwoVarStep μ (Real.sqrt (μ / L)) gradf x y j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = (Real.sqrt (μ / L))⁻¹ *
        agdModifiedLyapunov μ (Real.sqrt (μ / L)) f gradf xStar (x 0) (y 0) ∧
      ∀ k : ℕ, f (x (k + 1)) - f xStar + (μ / 2) * ‖y (k + 1) - xStar‖ ^ 2 ≤
        C₀ * (1 / (1 + (1 / 2) * Real.sqrt (μ / L))) ^ k := by
  have hα0 : 0 < Real.sqrt (μ / L) := Real.sqrt_pos.mpr (div_pos hμ hL)
  simpa only [show Real.sqrt (μ / L) / 2 = (1 / 2) * Real.sqrt (μ / L) by ring] using
    thm_convergence_rate_of_aorhb_with_step hμ hL hα0 le_rfl hf hsmooth hmin hsteps

/-- Global Hilbert-space convergence of `AOR-HB`: existence and uniqueness of the minimizer
`xStar` together with accelerated linear convergence of `f (x (k + 1)) - f xStar`. -/
theorem thm_convergence_rate_of_aorhb_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : H → ℝ} {gradf : H → H} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {x y : ℕ → H} (hsteps : ∀ j : ℕ, IsAORHBTwoVarStep μ (Real.sqrt (μ / L)) gradf x y j) :
    ∃! xStar : H, IsMinOn f univ xStar ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = (Real.sqrt (μ / L))⁻¹ *
        agdModifiedLyapunov μ (Real.sqrt (μ / L)) f gradf xStar (x 0) (y 0) ∧
      ∀ k : ℕ, f (x (k + 1)) - f xStar + (μ / 2) * ‖y (k + 1) - xStar‖ ^ 2 ≤
        C₀ * (1 / (1 + (1 / 2) * Real.sqrt (μ / L))) ^ k := by
  obtain ⟨xStar, ⟨_, hmin, _⟩, huniq⟩ :=
    existsUnique_grad_eq_zero_of_strongConvexOn hμ hf hsmooth.hasFDerivAt
  refine ⟨xStar, ⟨hmin, thm_convergence_rate_of_aorhb hμ hL hf hsmooth hmin hsteps⟩, ?_⟩
  rintro z ⟨hz_min, _⟩
  exact huniq z ⟨grad_eq_zero_of_isMinOn (hsmooth.hasFDerivAt z) hz_min, hz_min,
    fun w ↦ bregmanDivergence_eq_sub_of_isMinOn (hsmooth.hasFDerivAt z) hz_min w⟩

/-- Global accelerated linear convergence of three-term `AOR-HB` (`IsAORHBThreeTermStep`) with
companion sequence `aorhbCompanionY`. -/
theorem thm_convergence_rate_of_aorhb_threeTerm {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : E → ℝ} {gradf : E → E} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {xStar : E} (hmin : IsMinOn f univ xStar)
    {x : ℕ → E} (hrec : ∀ k : ℕ, IsAORHBThreeTermStep μ L gradf x (k + 1)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = (Real.sqrt (μ / L))⁻¹ * agdModifiedLyapunov μ (Real.sqrt (μ / L)) f gradf xStar
        (x 0) (aorhbCompanionY (Real.sqrt (μ / L)) x 0) ∧
      ∀ k : ℕ, f (x (k + 1)) - f xStar +
          (μ / 2) * ‖aorhbCompanionY (Real.sqrt (μ / L)) x (k + 1) - xStar‖ ^ 2 ≤
        C₀ * (1 / (1 + (1 / 2) * Real.sqrt (μ / L))) ^ k :=
  thm_convergence_rate_of_aorhb hμ hL hf hsmooth hmin
    (fun k ↦ isAORHBThreeTermStep_implies_twoVar hμ hL (hrec k))

/-- Global accelerated linear convergence of three-term `AOR-HB` initialized with `x 1 = x 0`,
simplifying `C₀` to `(√(μ / L))⁻¹ * agdModifiedLyapunov μ (√(μ / L)) f gradf xStar (x 0) (x 0)`. -/
theorem thm_convergence_rate_of_aorhb_threeTerm_of_init_eq {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : E → ℝ} {gradf : E → E} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {xStar : E} (hmin : IsMinOn f univ xStar)
    {x : ℕ → E} (hx01 : x 1 = x 0)
    (hrec : ∀ k : ℕ, IsAORHBThreeTermStep μ L gradf x (k + 1)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = (Real.sqrt (μ / L))⁻¹ *
        agdModifiedLyapunov μ (Real.sqrt (μ / L)) f gradf xStar (x 0) (x 0) ∧
      ∀ k : ℕ, f (x (k + 1)) - f xStar +
          (μ / 2) * ‖aorhbCompanionY (Real.sqrt (μ / L)) x (k + 1) - xStar‖ ^ 2 ≤
        C₀ * (1 / (1 + (1 / 2) * Real.sqrt (μ / L))) ^ k := by
  have hy0 : aorhbCompanionY (Real.sqrt (μ / L)) x 0 = x 0 := by
    simp [aorhbCompanionY_def, hx01]
  simpa only [hy0] using thm_convergence_rate_of_aorhb_threeTerm hμ hL hf hsmooth hmin hrec

end GeneralConvergence

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

private lemma quadId_props :
    let A := ContinuousLinearMap.id ℝ ℝ
    StrongConvexOn univ 1 (quadObj A 0 0) ∧
      (∀ z : ℝ, HasFDerivAt (quadObj A 0 0) (innerSL ℝ (quadGrad A 0 z)) z) ∧
      TauCeti.HasLipschitzGrad 4 (quadObj A 0 0) (quadGrad A 0) ∧
      IsMinOn (quadObj A 0 0) univ 0 := by
  let A := ContinuousLinearMap.id ℝ ℝ
  have hA : (A : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun a b ↦ by simp [A]
  have hsc : StrongConvexOn univ 1 (quadObj A 0 0) :=
    strongConvexOn_quadObj hA (fun v ↦ by simp [A]) 0 0
  have hfg := hasFDerivAt_quadObj hA 0 0
  have hsmooth : TauCeti.HasLipschitzGrad 4 (quadObj A 0 0) (quadGrad A 0) :=
    TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, hfg, fun a b ↦ by
      simp only [quadGrad_def, A, ContinuousLinearMap.id_apply, sub_zero]
      linarith [norm_nonneg (a - b)]⟩
  have hmin : IsMinOn (quadObj A 0 0) univ 0 := fun z _ ↦ by
    change (1 / 2 : ℝ) * ⟪A 0, 0⟫_ℝ - ⟪(0 : ℝ), 0⟫_ℝ + 0 ≤
      (1 / 2 : ℝ) * ⟪A z, z⟫_ℝ - ⟪(0 : ℝ), z⟫_ℝ + 0
    simp only [A, ContinuousLinearMap.id_apply, map_zero, inner_zero_left, mul_zero, sub_zero,
      add_zero, real_inner_self_eq_norm_sq]
    positivity
  exact ⟨hsc, hfg, hsmooth, hmin⟩

/-- Nontrivial continuous-time witness for `IsAGDFlow` and `agdFlow_exp_decay` on `ℝ`. -/
theorem exists_nontrivial_agdFlow_witness :
    ∃ (μ : ℝ) (f : ℝ → ℝ) (gradf : ℝ → ℝ) (xStar : ℝ) (x y : ℝ → ℝ),
      0 < μ ∧ StrongConvexOn univ μ f ∧ (∀ z : ℝ, HasFDerivAt f (innerSL ℝ (gradf z)) z) ∧
      IsMinOn f univ xStar ∧ x 0 ≠ xStar ∧ IsAGDFlow μ gradf x y ∧
      ∀ t ≥ (0 : ℝ), agdLyapunov μ f xStar (x t) (y t) ≤
        Real.exp (-t) * agdLyapunov μ f xStar (x 0) (y 0) := by
  obtain ⟨hsc, hfg, _, hmin⟩ := quadId_props
  have hflow : IsAGDFlow 1 (quadGrad (.id ℝ ℝ) 0) (fun t ↦ Real.exp (-t)) (fun _ ↦ 0) := fun t ↦
    ⟨((hasDerivAt_neg t).exp).congr_deriv (by ring),
      (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [quadGrad_def])⟩
  exact ⟨1, quadObj (.id ℝ ℝ) 0 0, quadGrad (.id ℝ ℝ) 0, 0, fun t ↦ Real.exp (-t), fun _ ↦ 0,
    zero_lt_one, hsc, hfg, hmin, by norm_num, hflow, agdFlow_exp_decay zero_lt_one hsc hfg 0 hflow⟩

/-- Nontrivial discrete `AOR-HB` convergence witness on `ℝ` with `μ = 1`, `L = 4`, `α = 1 / 2`. -/
theorem exists_nontrivial_aorhb_convergence_witness :
    ∃ (μ L : ℝ) (f : ℝ → ℝ) (gradf : ℝ → ℝ) (xStar : ℝ) (x y : ℕ → ℝ),
      0 < μ ∧ 0 < L ∧ StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f gradf ∧
      IsMinOn f univ xStar ∧ x 0 ≠ xStar ∧
      (∀ k : ℕ, IsAORHBTwoVarStep μ (Real.sqrt (μ / L)) gradf x y k) ∧
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ k : ℕ, f (x (k + 1)) - f xStar + (μ / 2) * ‖y (k + 1) - xStar‖ ^ 2 ≤
          C₀ * (1 / (1 + (1 / 2) * Real.sqrt (μ / L))) ^ k := by
  obtain ⟨hsc, _, hsmooth, hmin⟩ := quadId_props
  have hnum : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let seq := aorhbTwoVarSeq 1 (Real.sqrt (1 / 4)) (quadGrad (.id ℝ ℝ) 0) 1 0
  have hsteps : ∀ k : ℕ, IsAORHBTwoVarStep 1 (Real.sqrt (1 / 4)) (quadGrad (.id ℝ ℝ) 0)
      (fun j ↦ (seq j).1) (fun j ↦ (seq j).2) k :=
    aorhbTwoVarSeq_isAORHBTwoVarStep (by rw [hnum]; norm_num) (by rw [hnum]; norm_num) _ 1 0
  obtain ⟨C₀, _, hc, hrate⟩ := thm_convergence_rate_of_aorhb zero_lt_one (by norm_num : (0 : ℝ) < 4)
    hsc hsmooth hmin hsteps
  have hk : 0 < C₀ := by
    simp only [seq, aorhbTwoVarSeq_zero] at hc
    rw [hc, hnum]
    norm_num [agdModifiedLyapunov_def, agdLyapunov_def, quadObj_def, quadGrad_def]
  exact ⟨1, 4, quadObj (.id ℝ ℝ) 0 0, quadGrad (.id ℝ ℝ) 0, 0, fun j ↦ (seq j).1,
    fun j ↦ (seq j).2, zero_lt_one, by norm_num, hsc, hsmooth, hmin, by simp [seq],
    hsteps, C₀, hk, hrate⟩

end Witnesses

end Papers.arxiv_2406_09772
