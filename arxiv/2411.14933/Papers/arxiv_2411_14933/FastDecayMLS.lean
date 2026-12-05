module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano De Marchi, Giacomo Cappellazzo,
   "Fast-Decaying Polynomial Reproduction", arXiv:2411.14933, https://arxiv.org/abs/2411.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14933.MovingLeastSquares

/-!
# Fast-Decaying Polynomial Reproduction for Moving Least Squares and Matérn Profiles

This module formalizes the fast-decaying polynomial reproduction theorems for moving least squares
(MLS) schemes, Matérn fast-decay profiles, and local-to-fast-decay inclusions from Section 4
(`\label{section_ex_c_infinity_fast}`, Theorem `\label{thm_pr_fast_decay_exp}`) of Giacomo
Cappellazzo and Stefano De Marchi, *Fast-Decaying Polynomial Reproduction* (`arXiv:2411.14933`):

1. **Fast-decaying polynomial reproduction for MLS**: the unified quadratic energy comparison
   against compactly supported local polynomial reproduction weights, explicit fast-decaying
   polynomial reproduction for Gaussian MLS (`exists_fastDecay_gaussianMLS`), exponential-linear
   MLS (`exists_fastDecay_expLinearMLS`), and general $\varphi$-weighted MLS
   (`exists_fastDecay_profileMLS`) on quasi-uniform node sets in compact interior-cone domains.
2. **Matérn fast-decay profiles & local-to-fast-decay embedding**: verification of
   `IsFastDecayProfile` for Matérn-$C^0$, Matérn-$C^2$, and Matérn-$C^4$ radial profiles, and
   exponential decay bounds for compactly supported local polynomial reproduction schemes under
   quasi-uniformity.

## Main declarations

* `exp_neg_sq_le_exp_one_mul_exp_neg`, `mlsBasis_sq_le_of_localPolyReproduction`,
  `exists_fastDecay_gaussianMLS`, `exists_fastDecay_expLinearMLS`,
  `exists_fastDecay_profileMLS`: explicit fast-decay bounds for Gaussian, exponential-linear, and
  $\varphi$-weighted MLS.
* `isFastDecayProfile_maternC0Profile`, `isFastDecayProfile_maternC2Profile`,
  `maternC4Profile`, `isFastDecayProfile_maternC4Profile`,
  `abs_le_exp_of_localPolyReproduction_of_isQuasiUniform`: Matérn fast-decay profiles and
  local-to-fast-decay embedding on quasi-uniform node sets.

## Source correspondence

`template.tex` (Section 4):
* Theorem:
  `mlsBasis_sq_le_of_localPolyReproduction`, `exp_neg_sq_le_exp_one_mul_exp_neg`,
  `exists_fastDecay_gaussianMLS`.
* Equations,
  Matérn Table 1, and local-to-fast-decay bound:
  `exists_fastDecay_expLinearMLS`, `exists_fastDecay_profileMLS`,
  `isFastDecayProfile_maternC0Profile`, `isFastDecayProfile_maternC2Profile`,
  `maternC4Profile`, `isFastDecayProfile_maternC4Profile`,
  `abs_le_exp_of_localPolyReproduction_of_isQuasiUniform`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14933

open Set Filter RadialBasis
open scoped InnerProductSpace Topology

/-! ### 1. Fast-Decaying Polynomial Reproduction for Moving Least Squares -/

/-- Elementary Gaussian-to-exponential envelope: $\exp(-t^2) \le e \cdot \exp(-t)$ for all
$t \in \mathbb{R}$. -/
theorem exp_neg_sq_le_exp_one_mul_exp_neg (t : ℝ) :
    Real.exp (-t ^ 2) ≤ Real.exp 1 * Real.exp (-t) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- Unified quadratic energy comparison for MLS basis functions: if there exist reproducing
weights `u_tilde` at `x` with $\sum_{x_i \in X} |u_{\mathrm{tilde}}(x_i)| \le C_1$ supported inside
`‖x - x_i‖ ≤ R_supp` where `w x x_i ≥ w_min > 0`, then
$(a_j^*(x))^2 \le (C_1^2 / w_{\min}) \, w(x, x_j)$ for every $x_j \in X$. -/
theorem mlsBasis_sq_le_of_localPolyReproduction {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ x_i ∈ X, 0 < w x x_i)
    (huni : IsPolyUnisolventOn d m (Subtype.val : X → EuclideanSpace ℝ (Fin d)))
    {u_tilde : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ R_supp w_min : ℝ}
    (hw_min : 0 < w_min)
    (hrepro : ∀ p ∈ euclideanPolySubspace d m, ∑ x_i ∈ X, p x_i * u_tilde x_i = p x)
    (hl1 : ∑ x_i ∈ X, |u_tilde x_i| ≤ C₁)
    (hsupp : ∀ x_i ∈ X, R_supp < ‖x - x_i‖ → u_tilde x_i = 0)
    (hw_lo : ∀ x_i ∈ X, ‖x - x_i‖ ≤ R_supp → w_min ≤ w x x_i)
    {x_j : EuclideanSpace ℝ (Fin d)} (hx_j : x_j ∈ X) :
    (mlsBasis d m w X x_j x) ^ 2 ≤ (C₁ ^ 2 / w_min) * w x x_j := by
  have hmin := sum_sq_div_weight_mlsBasis_le hw huni hrepro
  have hterm_le : ∀ x_i ∈ X, (u_tilde x_i) ^ 2 / w x x_i ≤ (u_tilde x_i) ^ 2 / w_min := by
    intro x_i hx_i
    by_cases hdist : ‖x - x_i‖ ≤ R_supp
    · exact div_le_div_of_nonneg_left (sq_nonneg _) hw_min (hw_lo x_i hx_i hdist)
    · rw [hsupp x_i hx_i (not_le.mp hdist)]
      simp
  have hsq_sum_le : ∑ x_i ∈ X, (u_tilde x_i) ^ 2 ≤ C₁ ^ 2 := by
    calc ∑ x_i ∈ X, (u_tilde x_i) ^ 2
        = ∑ x_i ∈ X, |u_tilde x_i| ^ 2 := Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
      _ ≤ (∑ x_i ∈ X, |u_tilde x_i|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      _ ≤ C₁ ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hl1 2
  have henergy :
      ∑ x_i ∈ X, (mlsBasis d m w X x_i x) ^ 2 / w x x_i ≤ C₁ ^ 2 / w_min := by
    calc ∑ x_i ∈ X, (mlsBasis d m w X x_i x) ^ 2 / w x x_i
        ≤ ∑ x_i ∈ X, (u_tilde x_i) ^ 2 / w x x_i := hmin
      _ ≤ ∑ x_i ∈ X, (u_tilde x_i) ^ 2 / w_min := Finset.sum_le_sum hterm_le
      _ = (∑ x_i ∈ X, (u_tilde x_i) ^ 2) / w_min := (Finset.sum_div _ _ _).symm
      _ ≤ C₁ ^ 2 / w_min := div_le_div_of_nonneg_right hsq_sum_le hw_min.le
  have hsingle :
      (mlsBasis d m w X x_j x) ^ 2 / w x x_j ≤ C₁ ^ 2 / w_min :=
    (Finset.single_le_sum (f := fun x_i ↦ (mlsBasis d m w X x_i x) ^ 2 / w x x_i)
      (fun x_i hx_i ↦ div_nonneg (sq_nonneg _) (hw x_i hx_i).le) hx_j).trans henergy
  exact (div_le_iff₀ (hw x_j hx_j)).mp hsingle

private lemma isPolyUnisolventOn_of_compact_interiorCone_fillDistance_le {d m : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω) {r ϑ : ℝ}
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω) :
    ∃ h₀ > 0, ∃ C₂ > 0,
      ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
        X.Nonempty → (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
        Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
        IsPolyUnisolventOn d m (Subtype.val : X → EuclideanSpace ℝ (Fin d)) ∧
          ∀ x ∈ Ω, ∃ u_tilde : EuclideanSpace ℝ (Fin d) → ℝ,
            (∀ p ∈ euclideanPolySubspace d m, ∑ x_j ∈ X, p x_j * u_tilde x_j = p x) ∧
            (∑ x_j ∈ X, |u_tilde x_j| ≤ 2) ∧
            (∀ x_j ∈ X,
              C₂ * Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω < ‖x - x_j‖ →
                u_tilde x_j = 0) := by
  obtain ⟨h₀, hh₀_pos, -, C₂, hC₂_pos, hlpr⟩ :=
    exists_localPolyReproduction_compact_interiorCone_lt_radius hΩ_comp hΩ_cone m
  refine ⟨h₀, hh₀_pos, C₂, hC₂_pos, fun X hX hX_sub hh_le ↦ ?_⟩
  refine ⟨isPolyUnisolventOn_coe_of_reproducing hΩ_cone hX hX_sub fun x hx ↦ ?_,
    hlpr X hX hX_sub hh_le⟩
  obtain ⟨u_tilde, hrep, -, -⟩ := hlpr X hX hX_sub hh_le x hx
  exact ⟨u_tilde, hrep⟩

/-- **Gaussian MLS fast-decaying polynomial reproduction**: on a compact interior-cone domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with stationary Gaussian scaling parameter `δ`, there
exist explicit constants `C > 0`, `h₀ > 0`, and a fast-decay profile `φ` (depending only on
`Ω, m, ν, γ, c_γ, c_qu`) such that for every `c_qu`-quasi-uniform finite node set `X ⊆ Ω` with
`h_{X,Ω} ≤ h₀`, `mlsBasis d m (gaussianWeight ν δ)` reproduces `euclideanPolySubspace d m` on `Ω`
and satisfies $|a_j^*(x)| \le C \varphi(\|x - x_j\|_2 / q_X)$ for all $x \in \Omega$ and
$x_j \in X$. -/
theorem exists_fastDecay_gaussianMLS {d m : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω) {r ϑ : ℝ}
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω)
    {ν γ c_γ c_qu : ℝ} (hν : 0 < ν) (hc_qu : 0 < c_qu) :
    ∃ (C h₀ : ℝ) (φ : ℝ → ℝ),
      0 < C ∧ 0 < h₀ ∧ IsFastDecayProfile φ ∧
      ∀ {X : Finset (EuclideanSpace ℝ (Fin d))} {δ : ℝ},
        X.Nonempty → (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
        IsQuasiUniform c_qu (X : Set (EuclideanSpace ℝ (Fin d))) Ω →
        Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
        IsStationaryScaling γ c_γ (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) δ →
        (∀ p ∈ euclideanPolySubspace d m, ∀ x ∈ Ω,
          ∑ x_j ∈ X, p x_j * mlsBasis d m (gaussianWeight ν δ) X x_j x = p x) ∧
        (∀ x ∈ Ω, ∀ x_j ∈ X,
          |mlsBasis d m (gaussianWeight ν δ) X x_j x| ≤
            C * φ (‖x - x_j‖ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨h₀, hh₀_pos, C₂, hC₂_pos, hlpr⟩ :=
    isPolyUnisolventOn_of_compact_interiorCone_fillDistance_le (m := m) hΩ_comp hΩ_cone
  let C : ℝ :=
    Real.exp 1 * Real.sqrt ((2 : ℝ) ^ 2 / Real.exp (-ν * (C₂ / (γ * c_γ)) ^ 2))
  let α : ℝ := Real.sqrt (ν / 2) / (c_γ * c_qu)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-α * t)
  by_cases hpar : 0 < γ ∧ 1 < c_γ
  · obtain ⟨hγ_pos, hc_γ_gt⟩ := hpar
    have hc_γ_pos : 0 < c_γ := zero_lt_one.trans hc_γ_gt
    have hC_pos : 0 < C := by
      dsimp [C]
      exact mul_pos (Real.exp_pos 1) (Real.sqrt_pos.mpr (div_pos (by positivity) (Real.exp_pos _)))
    have hα_pos : 0 < α := by
      dsimp [α]
      exact div_pos (Real.sqrt_pos.mpr (half_pos hν)) (mul_pos hc_γ_pos hc_qu)
    refine ⟨C, h₀, φ, hC_pos, hh₀_pos, isFastDecayProfile_exp_neg hα_pos, ?_⟩
    intro X δ hX hX_sub hqu hh_le hscale
    obtain ⟨huni, hpt⟩ := hlpr X hX hX_sub hh_le
    refine ⟨fun p hp x hx ↦ sum_mul_mlsBasis_eq
      (posDef_mlsGramMatrix (fun x_i _ ↦ gaussianWeight_pos ν δ x x_i) huni) p hp, ?_⟩
    obtain ⟨-, hq_pos⟩ :=
      nontrivial_and_separationRadius_pos_of_isQuasiUniform hΩ_cone hΩ_comp.isBounded hX hX_sub hqu
    obtain ⟨hδ_lo, hδ_hi⟩ := hscale.separationRadius_bounds hqu
    have hδ_pos : 0 < δ :=
      (mul_pos (mul_pos hγ_pos hc_γ_pos) hq_pos).trans_le hδ_lo
    set q := Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))
    set h := Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω
    have hδ_lo_h : γ * c_γ * h ≤ δ := (isStationaryScaling_iff.mp hscale).2.2.1
    intro x hx x_j hx_j
    obtain ⟨u_tilde, hrep, hl1, hsupp⟩ := hpt x hx
    let w_min : ℝ := Real.exp (-ν * (C₂ / (γ * c_γ)) ^ 2)
    have hw_lo : ∀ x_i ∈ X, ‖x - x_i‖ ≤ C₂ * h → w_min ≤ gaussianWeight ν δ x x_i := by
      intro x_i _ hdist
      rw [gaussianWeight_def]
      refine Real.exp_le_exp.mpr ?_
      have hdiv_le : ‖x - x_i‖ / δ ≤ C₂ / (γ * c_γ) := by
        rw [div_le_div_iff₀ hδ_pos (mul_pos hγ_pos hc_γ_pos)]
        calc ‖x - x_i‖ * (γ * c_γ)
            ≤ (C₂ * h) * (γ * c_γ) :=
              mul_le_mul_of_nonneg_right hdist (mul_pos hγ_pos hc_γ_pos).le
          _ = C₂ * (γ * c_γ * h) := by ring
          _ ≤ C₂ * δ := mul_le_mul_of_nonneg_left hδ_lo_h hC₂_pos.le
      have hsq : (‖x - x_i‖ / δ) ^ 2 ≤ (C₂ / (γ * c_γ)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hδ_pos.le) hdiv_le 2
      nlinarith
    have hsq_bound := mlsBasis_sq_le_of_localPolyReproduction
      (fun x_i _ ↦ gaussianWeight_pos ν δ x x_i) huni (Real.exp_pos _)
      hrep hl1 hsupp hw_lo hx_j
    have habs_le :
        |mlsBasis d m (gaussianWeight ν δ) X x_j x| ≤
          Real.sqrt ((2 : ℝ) ^ 2 / w_min) * Real.exp (-(ν / 2) * (‖x - x_j‖ / δ) ^ 2) := by
      have hsqrt := Real.sqrt_le_sqrt hsq_bound
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (div_nonneg (by positivity) (Real.exp_pos _).le),
        gaussianWeight_def] at hsqrt
      have hexp_sqrt :
          Real.sqrt (Real.exp (-ν * (‖x - x_j‖ / δ) ^ 2)) =
            Real.exp (-(ν / 2) * (‖x - x_j‖ / δ) ^ 2) := by
        rw [← Real.exp_half]
        congr 1
        ring
      rwa [hexp_sqrt] at hsqrt
    have harg_ge :
        α * (‖x - x_j‖ / q) ≤ Real.sqrt (ν / 2) * (‖x - x_j‖ / δ) := by
      have hratio : ‖x - x_j‖ / (c_γ * c_qu * q) ≤ ‖x - x_j‖ / δ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hδ_hi
      calc α * (‖x - x_j‖ / q)
          = Real.sqrt (ν / 2) * (‖x - x_j‖ / (c_γ * c_qu * q)) := by
            dsimp [α]; ring
        _ ≤ Real.sqrt (ν / 2) * (‖x - x_j‖ / δ) :=
            mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg _)
    have hgauss_le_exp :
        Real.exp (-(ν / 2) * (‖x - x_j‖ / δ) ^ 2) ≤ Real.exp 1 * φ (‖x - x_j‖ / q) := by
      have hsq_eq : -(ν / 2) * (‖x - x_j‖ / δ) ^ 2 =
          -(Real.sqrt (ν / 2) * (‖x - x_j‖ / δ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (half_pos hν).le]
        ring
      rw [hsq_eq]
      refine (exp_neg_sq_le_exp_one_mul_exp_neg _).trans ?_
      dsimp [φ]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos 1).le
      linarith
    calc |mlsBasis d m (gaussianWeight ν δ) X x_j x|
        ≤ Real.sqrt ((2 : ℝ) ^ 2 / w_min) * Real.exp (-(ν / 2) * (‖x - x_j‖ / δ) ^ 2) := habs_le
      _ ≤ Real.sqrt ((2 : ℝ) ^ 2 / w_min) * (Real.exp 1 * φ (‖x - x_j‖ / q)) :=
          mul_le_mul_of_nonneg_left hgauss_le_exp (Real.sqrt_nonneg _)
      _ = C * φ (‖x - x_j‖ / q) := by dsimp [C, w_min]; ring
  · refine ⟨1, h₀, fun t ↦ Real.exp (-t), zero_lt_one, hh₀_pos,
      by simpa using isFastDecayProfile_exp_neg zero_lt_one, ?_⟩
    intro X δ _ _ _ _ hscale
    obtain ⟨⟨hγ_pos, -⟩, hc_γ_gt, -, -⟩ := isStationaryScaling_iff.mp hscale
    exact False.elim (hpar ⟨hγ_pos, hc_γ_gt⟩)

/-- **Exponential-linear MLS fast-decaying polynomial reproduction**: with weight
$w(x, y) = \exp(-\nu \|x - y\|_2 / \delta)$ ($\nu > 0$) and stationary scaling
$\gamma c_\gamma h_{X,\Omega} \le \delta \le c_\gamma h_{X,\Omega}$, the MLS basis provides
fast-decaying polynomial reproduction with explicit constants
$C = \sqrt{4 / \exp(-\nu C_2 / (\gamma c_\gamma))}$ and
$\varphi(t) = \exp(-\frac{\nu}{2 c_\gamma c_{\mathrm{qu}}} t)$. -/
theorem exists_fastDecay_expLinearMLS {d m : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω) {r ϑ : ℝ}
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω)
    {ν γ c_γ c_qu : ℝ} (hν : 0 < ν) (hc_qu : 0 < c_qu) :
    ∃ (C h₀ : ℝ) (φ : ℝ → ℝ),
      0 < C ∧ 0 < h₀ ∧ IsFastDecayProfile φ ∧
      ∀ {X : Finset (EuclideanSpace ℝ (Fin d))} {δ : ℝ},
        X.Nonempty → (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
        IsQuasiUniform c_qu (X : Set (EuclideanSpace ℝ (Fin d))) Ω →
        Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
        IsStationaryScaling γ c_γ (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) δ →
        (∀ p ∈ euclideanPolySubspace d m, ∀ x ∈ Ω,
          ∑ x_j ∈ X, p x_j *
            mlsBasis d m (fun a b ↦ Real.exp (-ν * (‖a - b‖ / δ))) X x_j x = p x) ∧
        (∀ x ∈ Ω, ∀ x_j ∈ X,
          |mlsBasis d m (fun a b ↦ Real.exp (-ν * (‖a - b‖ / δ))) X x_j x| ≤
            C * φ (‖x - x_j‖ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨h₀, hh₀_pos, C₂, hC₂_pos, hlpr⟩ :=
    isPolyUnisolventOn_of_compact_interiorCone_fillDistance_le (m := m) hΩ_comp hΩ_cone
  by_cases hpar : 0 < γ ∧ 1 < c_γ
  · obtain ⟨hγ_pos, hc_γ_gt⟩ := hpar
    have hc_γ_pos : 0 < c_γ := zero_lt_one.trans hc_γ_gt
    let C : ℝ := Real.sqrt ((2 : ℝ) ^ 2 / Real.exp (-ν * (C₂ / (γ * c_γ))))
    let α : ℝ := ν / (2 * c_γ * c_qu)
    let φ : ℝ → ℝ := fun t ↦ Real.exp (-α * t)
    have hC_pos : 0 < C := Real.sqrt_pos.mpr (div_pos (by positivity) (Real.exp_pos _))
    have hα_pos : 0 < α := div_pos hν (by positivity)
    refine ⟨C, h₀, φ, hC_pos, hh₀_pos, isFastDecayProfile_exp_neg hα_pos, ?_⟩
    intro X δ hX hX_sub hqu hh_le hscale
    let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun a b ↦ Real.exp (-ν * (‖a - b‖ / δ))
    have hw_pos : ∀ a b, 0 < w a b := fun _ _ ↦ Real.exp_pos _
    obtain ⟨huni, hpt⟩ := hlpr X hX hX_sub hh_le
    refine ⟨fun p hp x hx ↦ sum_mul_mlsBasis_eq
      (posDef_mlsGramMatrix (fun x_i _ ↦ hw_pos x x_i) huni) p hp, ?_⟩
    obtain ⟨-, hq_pos⟩ :=
      nontrivial_and_separationRadius_pos_of_isQuasiUniform hΩ_cone hΩ_comp.isBounded hX hX_sub hqu
    obtain ⟨hδ_lo, hδ_hi⟩ := hscale.separationRadius_bounds hqu
    have hδ_pos : 0 < δ := (mul_pos (mul_pos hγ_pos hc_γ_pos) hq_pos).trans_le hδ_lo
    set q := Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))
    set h := Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω
    have hδ_lo_h : γ * c_γ * h ≤ δ := (isStationaryScaling_iff.mp hscale).2.2.1
    intro x hx x_j hx_j
    obtain ⟨u_tilde, hrep, hl1, hsupp⟩ := hpt x hx
    let w_min : ℝ := Real.exp (-ν * (C₂ / (γ * c_γ)))
    have hw_lo : ∀ x_i ∈ X, ‖x - x_i‖ ≤ C₂ * h → w_min ≤ w x x_i := by
      intro x_i _ hdist
      dsimp [w_min, w]
      refine Real.exp_le_exp.mpr ?_
      have hdiv_le : ‖x - x_i‖ / δ ≤ C₂ / (γ * c_γ) := by
        rw [div_le_div_iff₀ hδ_pos (mul_pos hγ_pos hc_γ_pos)]
        calc ‖x - x_i‖ * (γ * c_γ)
            ≤ (C₂ * h) * (γ * c_γ) :=
              mul_le_mul_of_nonneg_right hdist (mul_pos hγ_pos hc_γ_pos).le
          _ = C₂ * (γ * c_γ * h) := by ring
          _ ≤ C₂ * δ := mul_le_mul_of_nonneg_left hδ_lo_h hC₂_pos.le
      nlinarith
    have hsq_bound := mlsBasis_sq_le_of_localPolyReproduction
      (fun x_i _ ↦ hw_pos x x_i) huni (Real.exp_pos _)
      hrep hl1 hsupp hw_lo hx_j
    have hsqrt := Real.sqrt_le_sqrt hsq_bound
    rw [Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (div_nonneg (by positivity) (Real.exp_pos _).le)] at hsqrt
    have hsqrt_w : Real.sqrt (w x x_j) ≤ φ (‖x - x_j‖ / q) := by
      dsimp [w, φ, α]
      rw [← Real.exp_half]
      refine Real.exp_le_exp.mpr ?_
      have hratio : ‖x - x_j‖ / (c_γ * c_qu * q) ≤ ‖x - x_j‖ / δ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hδ_hi
      have hmul := mul_le_mul_of_nonneg_left hratio (half_pos hν).le
      linarith [show (1 / 2 : ℝ) * (-ν * (‖x - x_j‖ / δ)) = -(ν / 2 * (‖x - x_j‖ / δ)) by ring,
        show -(ν / (2 * c_γ * c_qu) * (‖x - x_j‖ / q)) =
          -(ν / 2 * (‖x - x_j‖ / (c_γ * c_qu * q))) by ring]
    exact hsqrt.trans (mul_le_mul_of_nonneg_left hsqrt_w hC_pos.le)
  · refine ⟨1, h₀, fun t ↦ Real.exp (-t), zero_lt_one, hh₀_pos,
      by simpa using isFastDecayProfile_exp_neg zero_lt_one, ?_⟩
    intro X δ _ _ _ _ hscale
    obtain ⟨⟨hγ_pos, -⟩, hc_γ_gt, -, -⟩ := isStationaryScaling_iff.mp hscale
    exact False.elim (hpar ⟨hγ_pos, hc_γ_gt⟩)

/-- **General $\varphi$-weighted MLS fast-decaying polynomial reproduction**: for any fast-decay
profile `φ` (`IsFastDecayProfile φ`), MLS with weight $w(x, y) = \varphi(\|x - y\|_2 / q_X)$
provides fast-decaying polynomial reproduction with respect to the square-root profile
$\widetilde{\varphi}(t) = \sqrt{\varphi(t)}$ and explicit constant
$C = \sqrt{4 / \varphi(C_2 c_{\mathrm{qu}})}$. -/
theorem exists_fastDecay_profileMLS {d m : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω) {r ϑ : ℝ}
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω)
    {φ : ℝ → ℝ} (hφ : IsFastDecayProfile φ) {c_qu : ℝ} (hc_qu : 0 < c_qu) :
    ∃ (C h₀ : ℝ) (φ_tilde : ℝ → ℝ),
      0 < C ∧ 0 < h₀ ∧ IsFastDecayProfile φ_tilde ∧
      ∀ {X : Finset (EuclideanSpace ℝ (Fin d))},
        X.Nonempty → (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
        IsQuasiUniform c_qu (X : Set (EuclideanSpace ℝ (Fin d))) Ω →
        Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
        let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
          fun a b ↦ φ (‖a - b‖ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))
        (∀ p ∈ euclideanPolySubspace d m, ∀ x ∈ Ω,
          ∑ x_j ∈ X, p x_j * mlsBasis d m w X x_j x = p x) ∧
        (∀ x ∈ Ω, ∀ x_j ∈ X,
          |mlsBasis d m w X x_j x| ≤
            C * φ_tilde
              (‖x - x_j‖ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨h₀, hh₀_pos, C₂, hC₂_pos, hlpr⟩ :=
    isPolyUnisolventOn_of_compact_interiorCone_fillDistance_le (m := m) hΩ_comp hΩ_cone
  obtain ⟨hφ_pos, hφ_anti, -⟩ := isFastDecayProfile_iff.mp hφ
  let C : ℝ := Real.sqrt ((2 : ℝ) ^ 2 / φ (C₂ * c_qu))
  let φ_tilde : ℝ → ℝ := fun t ↦ Real.sqrt (φ t)
  have hC_pos : 0 < C :=
    Real.sqrt_pos.mpr (div_pos (by positivity) (hφ_pos _ (mul_pos hC₂_pos hc_qu).le))
  refine ⟨C, h₀, φ_tilde, hC_pos, hh₀_pos, hφ.sqrt, ?_⟩
  intro X hX hX_sub hqu hh_le
  set q := Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))
  set h := Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun a b ↦ φ (‖a - b‖ / q)
  obtain ⟨-, hq_pos⟩ :=
    nontrivial_and_separationRadius_pos_of_isQuasiUniform hΩ_cone hΩ_comp.isBounded hX hX_sub hqu
  have hh_le_qu : h ≤ c_qu * q := (isQuasiUniform_iff.mp hqu).2.2
  have hw_pos : ∀ a b, 0 < w a b := fun a b ↦
    hφ_pos _ (div_nonneg (norm_nonneg _) hq_pos.le)
  obtain ⟨huni, hpt⟩ := hlpr X hX hX_sub hh_le
  refine ⟨fun p hp x hx ↦ sum_mul_mlsBasis_eq
    (posDef_mlsGramMatrix (fun x_i _ ↦ hw_pos x x_i) huni) p hp, ?_⟩
  intro x hx x_j hx_j
  obtain ⟨u_tilde, hrep, hl1, hsupp⟩ := hpt x hx
  have hw_lo : ∀ x_i ∈ X, ‖x - x_i‖ ≤ C₂ * h → φ (C₂ * c_qu) ≤ w x x_i := by
    intro x_i _ hdist
    have hdiv_le : ‖x - x_i‖ / q ≤ C₂ * c_qu := by
      rw [div_le_iff₀ hq_pos]
      calc ‖x - x_i‖ ≤ C₂ * h := hdist
        _ ≤ C₂ * (c_qu * q) := mul_le_mul_of_nonneg_left hh_le_qu hC₂_pos.le
        _ = C₂ * c_qu * q := by ring
    exact hφ_anti (div_nonneg (norm_nonneg _) hq_pos.le)
      (mul_pos hC₂_pos hc_qu).le hdiv_le
  have hsq_bound := mlsBasis_sq_le_of_localPolyReproduction
    (fun x_i _ ↦ hw_pos x x_i) huni
    (hφ_pos _ (mul_pos hC₂_pos hc_qu).le) hrep hl1 hsupp hw_lo hx_j
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rwa [Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (div_nonneg (by positivity) (hφ_pos _ (mul_pos hC₂_pos hc_qu).le).le)] at hsqrt

/-! ### 2. Matérn Fast-Decay Profiles and Local-to-Fast-Decay Inclusion -/

/-- Every Matérn-$C^0$ radial profile `maternC0Profile c` (`0 < c`) is a fast-decay profile. -/
theorem isFastDecayProfile_maternC0Profile {c : ℝ} (hc : 0 < c) :
    IsFastDecayProfile (maternC0Profile c) := by
  have heq : maternC0Profile c = fun r ↦ Real.exp (-c * r) := by
    ext r
    rw [maternC0Profile_def, neg_mul]
  rw [heq]
  exact isFastDecayProfile_exp_neg hc

/-- Every Matérn-$C^2$ radial profile `maternC2Profile c` (`0 < c`) is a fast-decay profile. -/
theorem isFastDecayProfile_maternC2Profile {c : ℝ} (hc : 0 < c) :
    IsFastDecayProfile (maternC2Profile c) := by
  rw [isFastDecayProfile_iff]
  refine ⟨fun x hx ↦ ?_, ?_,
    Real.exp (-c), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc), ?_⟩
  · have hx0 : 0 ≤ x := hx
    rw [maternC2Profile_def]
    exact mul_pos (by positivity) (Real.exp_pos _)
  · intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    rw [maternC2Profile_def, maternC2Profile_def]
    have hdiff :
        (1 + c * x) * Real.exp (-(c * x)) - (1 + c * y) * Real.exp (-(c * y)) =
          Real.exp (-(c * y)) * ((1 + c * x) * Real.exp (c * (y - x)) - (1 + c * y)) := by
      have hexp : Real.exp (-(c * x)) = Real.exp (-(c * y)) * Real.exp (c * (y - x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    have hexp_ge : 1 + c * (y - x) ≤ Real.exp (c * (y - x)) := by
      linarith [Real.add_one_le_exp (c * (y - x))]
    have hnonneg : 0 ≤ (1 + c * x) * Real.exp (c * (y - x)) - (1 + c * y) := by
      nlinarith [mul_nonneg hc.le hx0, mul_nonneg hc.le (sub_nonneg.mpr hxy)]
    have := mul_nonneg (Real.exp_pos (-(c * y))).le hnonneg
    linarith
  · have hfun :
        (fun n : ℕ ↦ maternC2Profile c ((n : ℝ) + 1) / maternC2Profile c (n : ℝ)) =
          fun n : ℕ ↦ ((1 + c * ((n : ℝ) + 1)) / (1 + c * (n : ℝ))) * Real.exp (-c) := by
      ext n
      rw [maternC2Profile_def, maternC2Profile_def]
      have hexp : Real.exp (-(c * ((n : ℝ) + 1))) / Real.exp (-(c * (n : ℝ))) = Real.exp (-c) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [mul_div_mul_comm, hexp]
    have hrat :
        Tendsto (fun n : ℕ ↦ (1 + c * ((n : ℝ) + 1)) / (1 + c * (n : ℝ))) atTop (𝓝 1) := by
      have heq :
          (fun n : ℕ ↦ (1 + c * ((n : ℝ) + 1)) / (1 + c * (n : ℝ))) =
            fun n : ℕ ↦ 1 + c / (1 + c * (n : ℝ)) := by
        ext n
        have hpos : 0 < 1 + c * (n : ℝ) := by positivity
        field_simp
        ring
      rw [heq]
      have htend0 : Tendsto (fun n : ℕ ↦ c / (1 + c * (n : ℝ))) atTop (𝓝 0) := by
        have hinf : Tendsto (fun n : ℕ ↦ 1 + c * (n : ℝ)) atTop atTop :=
          tendsto_atTop_add_const_left atTop 1
            (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
        exact tendsto_const_nhds.div_atTop hinf
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add htend0
    rw [hfun]
    simpa using hrat.mul (tendsto_const_nhds (x := Real.exp (-c)))

/-- Matérn-$C^4$ ($\nu = 5/2$) radial profile $\varphi(r) = (3 + 3r + r^2) e^{-r}$
corresponding to $\beta = \frac{d + 5}{2}$. -/
noncomputable def maternC4Profile (r : ℝ) : ℝ :=
  (3 + 3 * r + r ^ 2) * Real.exp (-r)

/-- Definitional unfolding of `maternC4Profile`. -/
theorem maternC4Profile_def (r : ℝ) :
    maternC4Profile r = (3 + 3 * r + r ^ 2) * Real.exp (-r) := rfl

/-- `maternC4Profile` is a fast-decay profile (`IsFastDecayProfile`). -/
theorem isFastDecayProfile_maternC4Profile : IsFastDecayProfile maternC4Profile := by
  rw [isFastDecayProfile_iff]
  refine ⟨fun x hx ↦ ?_, ?_,
    Real.exp (-1), Real.exp_lt_one_iff.mpr (by norm_num), ?_⟩
  · have hx0 : 0 ≤ x := hx
    rw [maternC4Profile_def]
    exact mul_pos (by positivity) (Real.exp_pos _)
  · intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hdiff :
        maternC4Profile x - maternC4Profile y =
          Real.exp (-y) * ((3 + 3 * x + x ^ 2) * Real.exp (y - x) -
            (3 + 3 * y + y ^ 2)) := by
      dsimp [maternC4Profile]
      have hexp : Real.exp (-x) = Real.exp (-y) * Real.exp (y - x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    set δ := y - x
    have hδ : 0 ≤ δ := sub_nonneg.mpr hxy
    have hy_eq : y = x + δ := by dsimp [δ]; ring
    have hexp_ge : 1 + δ + δ ^ 2 / 2 ≤ Real.exp δ := by
      simpa [Finset.sum_range_succ] using Real.sum_le_exp_of_nonneg hδ 3
    have hnonneg :
        0 ≤ (3 + 3 * x + x ^ 2) * Real.exp δ - (3 + 3 * (x + δ) + (x + δ) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_ge
        (by positivity : 0 ≤ 3 + 3 * x + x ^ 2)
      have hpoly :
          (3 + 3 * x + x ^ 2) * (1 + δ + δ ^ 2 / 2) -
            (3 + 3 * (x + δ) + (x + δ) ^ 2) =
          x * δ + (3 / 2 : ℝ) * x * δ ^ 2 + x ^ 2 * δ + (1 / 2 : ℝ) * x ^ 2 * δ ^ 2 +
            (1 / 2 : ℝ) * δ ^ 2 := by ring
      have hpos_poly :
          0 ≤ x * δ + (3 / 2 : ℝ) * x * δ ^ 2 + x ^ 2 * δ + (1 / 2 : ℝ) * x ^ 2 * δ ^ 2 +
            (1 / 2 : ℝ) * δ ^ 2 := by positivity
      linarith
    have := mul_nonneg (Real.exp_pos (-y)).le (hy_eq ▸ hnonneg)
    linarith
  · have hfun :
        (fun n : ℕ ↦ maternC4Profile ((n : ℝ) + 1) / maternC4Profile (n : ℝ)) =
          fun n : ℕ ↦
            ((3 + 3 * ((n : ℝ) + 1) + ((n : ℝ) + 1) ^ 2) /
              (3 + 3 * (n : ℝ) + (n : ℝ) ^ 2)) * Real.exp (-1) := by
      ext n
      dsimp [maternC4Profile]
      have hexp : Real.exp (-((n : ℝ) + 1)) / Real.exp (-(n : ℝ)) = Real.exp (-1) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [mul_div_mul_comm, hexp]
    have hrat :
        Tendsto (fun n : ℕ ↦
          (3 + 3 * ((n : ℝ) + 1) + ((n : ℝ) + 1) ^ 2) /
            (3 + 3 * (n : ℝ) + (n : ℝ) ^ 2)) atTop (𝓝 1) := by
      have heq :
          (fun n : ℕ ↦
            (3 + 3 * ((n : ℝ) + 1) + ((n : ℝ) + 1) ^ 2) /
              (3 + 3 * (n : ℝ) + (n : ℝ) ^ 2)) =
            fun n : ℕ ↦ 1 + (2 * (n : ℝ) + 4) / (3 + 3 * (n : ℝ) + (n : ℝ) ^ 2) := by
        ext n
        have hpos : 0 < 3 + 3 * (n : ℝ) + (n : ℝ) ^ 2 := by positivity
        field_simp
        ring
      rw [heq]
      have htend0 :
          Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 4) / (3 + 3 * (n : ℝ) + (n : ℝ) ^ 2))
            atTop (𝓝 0) := by
        refine squeeze_zero (fun n ↦ by positivity)
          (fun n ↦ ?_ : ∀ n : ℕ,
            (2 * (n : ℝ) + 4) / (3 + 3 * (n : ℝ) + (n : ℝ) ^ 2) ≤ 4 / ((n : ℝ) + 1)) ?_
        · have hpos1 : 0 < 3 + 3 * (n : ℝ) + (n : ℝ) ^ 2 := by positivity
          have hpos2 : 0 < (n : ℝ) + 1 := by positivity
          rw [div_le_div_iff₀ hpos1 hpos2]
          nlinarith [sq_nonneg (n : ℝ)]
        · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (4 : ℝ))).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add htend0
    rw [hfun]
    simpa using hrat.mul (tendsto_const_nhds (x := Real.exp (-1)))

/-- **Local polynomial reproduction implies exponential fast decay under quasi-uniformity**:
any compactly supported local polynomial reproduction scheme with constants `(h₀, C₁, C₂)` satisfies
$|u_i^X(x)| \le \widetilde{K}
\exp\!\left(-\frac{1}{c_{\mathrm{qu}}} \frac{\|x - x_i\|_2}{q_X}\right)$
on `c_qu`-quasi-uniform node sets whenever $C_1 e^{C_2} \le \widetilde{K}$. -/
theorem abs_le_exp_of_localPolyReproduction_of_isQuasiUniform {d : ℕ}
    {u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {C₁ C₂ c_qu K_tilde : ℝ}
    (hq : 0 < Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))
    (hqu : IsQuasiUniform c_qu (X : Set (EuclideanSpace ℝ (Fin d))) Ω)
    (hK : C₁ * Real.exp C₂ ≤ K_tilde)
    (x x_i : EuclideanSpace ℝ (Fin d))
    (hl1 : |u X x_i x| ≤ C₁)
    (hsupp : C₂ * Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω < ‖x - x_i‖ →
      u X x_i x = 0) :
    |u X x_i x| ≤
      K_tilde *
        Real.exp (-(1 / c_qu) *
          (‖x - x_i‖ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨hc_qu, -, hh_le_qu⟩ := isQuasiUniform_iff.mp hqu
  set q := Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))
  set h := Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω
  by_cases hdist : ‖x - x_i‖ ≤ C₂ * h
  · have hexp_ge : Real.exp (-C₂) ≤ Real.exp (-(1 / c_qu) * (‖x - x_i‖ / q)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : ‖x - x_i‖ / q ≤ C₂ * c_qu := by
        rw [div_le_iff₀ hq]
        calc ‖x - x_i‖ ≤ C₂ * h := hdist
          _ ≤ C₂ * (c_qu * q) :=
              mul_le_mul_of_nonneg_left hh_le_qu
                ((le_trans (norm_nonneg _) hdist).eq_or_lt.elim
                  (fun h0 ↦ by
                    rcases mul_eq_zero.mp h0.symm with rfl | hh0
                    · exact le_rfl
                    · have hh_pos : 0 < h :=
                        lt_of_lt_of_le hq ((isQuasiUniform_iff.mp hqu).2.1)
                      exact False.elim (hh_pos.ne' hh0))
                  (fun hpos ↦ (pos_of_mul_pos_left hpos (Metric.fillDistance_nonneg _ _)).le))
          _ = C₂ * c_qu * q := by ring
      have hdiv_cqu : (1 / c_qu) * (‖x - x_i‖ / q) ≤ C₂ := by
        rw [one_div, inv_mul_le_iff₀ hc_qu]
        linarith [mul_comm C₂ c_qu]
      linarith
    have hK_nonneg : 0 ≤ K_tilde :=
      (mul_nonneg ((abs_nonneg _).trans hl1) (Real.exp_pos C₂).le).trans hK
    have hC₁_le : C₁ ≤ K_tilde * Real.exp (-C₂) := by
      calc C₁ = (C₁ * Real.exp C₂) * Real.exp (-C₂) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ K_tilde * Real.exp (-C₂) :=
            mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    calc |u X x_i x| ≤ C₁ := hl1
      _ ≤ K_tilde * Real.exp (-C₂) := hC₁_le
      _ ≤ K_tilde * Real.exp (-(1 / c_qu) * (‖x - x_i‖ / q)) :=
          mul_le_mul_of_nonneg_left hexp_ge hK_nonneg
  · rw [hsupp (not_le.mp hdist), abs_zero]
    have hK_nonneg : 0 ≤ K_tilde :=
      (mul_nonneg ((abs_nonneg _).trans hl1) (Real.exp_pos C₂).le).trans hK
    exact mul_nonneg hK_nonneg (Real.exp_pos _).le

end Papers.arxiv_2411_14933
