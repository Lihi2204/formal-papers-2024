module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nozomi Nakatsuyama, Masatomo Takahashi, "Bertrand types of regular curves and Bertrand framed
curves in the Euclidean 3-space", arXiv:2403.19138 (v2), https://arxiv.org/abs/2403.19138v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2403_19138.FramedBertrandTypes
public import Papers.arxiv_2403_19138.FramedBertrandTypesNu

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Positive Witnesses and Counterexample for Bertrand Framed Curve Curvatures

Non-vacuity witnesses for the Bertrand framed curve classifications and mate curvature formulas
in Section 4 of Nakatsuyama and Takahashi, *Bertrand types of regular curves and Bertrand framed
curves in the Euclidean 3-space* (`arXiv:2403.19138v2`), together with an explicit framed curve
pair refuting the printed sign of $\overline{\alpha}(t)$ in `\label{mu-nu1_curvature}`, proved
on canonical Euclidean 3-space and interval framed-curve carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_mu_mu_framedLine`
- `Papers.arxiv_2403_19138.exists_mu_mu_mates_curvatures_witness`
- `Papers.arxiv_2403_19138.exists_mu_nu1_mates_refuting_printed_alpha_sign`
- `Papers.arxiv_2403_19138.exists_nu1_mu_mates_curvatures_witness`
- `Papers.arxiv_2403_19138.exists_nu2_nu1_mates_curvatures_witness`
- `Papers.arxiv_2403_19138.exists_nu2_mu_mates_curvatures_witness`

## Source correspondence

Corresponds to Section 4 (`main.tex`) of `arXiv:2403.19138v2`:
- `\label{mu-mu}`: `isFramedBertrandTypeOn_mu_mu_framedLine`
- `\label{mu-mu_curvature}`: `exists_mu_mu_mates_curvatures_witness`
- `\label{mu-nu1_curvature}`: `exists_mu_nu1_mates_refuting_printed_alpha_sign`
- `\label{nu1-mu_curvature}`: `exists_nu1_mu_mates_curvatures_witness`
- `\label{nu2-nu1_curvature}`: `exists_nu2_nu1_mates_curvatures_witness`
- `\label{nu2-mu_curvature}`: `exists_nu2_mu_mates_curvatures_witness`

## Formalization Notes

- **Statement discrepancy in `\label{mu-nu1_curvature}` (`arXiv:2403.19138v2`, `main.tex` line
  1455)**: For $(\mu, \overline{\nu}_1)$-mates written as
  $\overline{\gamma}(t) = \gamma(t) - A(t)\mu(t)$ with $A'(t) = \alpha(t)$ and
  $\overline{\nu}_2(t) = \cos\theta(t)\nu_1(t) - \sin\theta(t)\nu_2(t)$, the printed speed
  invariant formula $\overline{\alpha}(t) = -A(t)(m(t)\sin\theta(t) + n(t)\cos\theta(t))$
  retains an extra minus sign from substituting $\lambda(t) = -A(t)$ into
  $\overline{\alpha}(t) = -\lambda(t)(m(t)\sin\theta(t) + n(t)\cos\theta(t))$. The corrected
  identity is proved in `framedBertrandTypeMate_mu_nu1_curvatures`, and
  `exists_mu_nu1_mates_refuting_printed_alpha_sign` exhibits a concrete framed curve pair on
  `Set.univ` satisfying all hypotheses where the printed expression evaluates to $-1$ while
  $\overline{\alpha}(1) = 1$.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_19138

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff Interval RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Calculus and Frame Helpers -/

private lemma isRightHandedFrame3_rot1 {t n b : ℝ³} (h : IsRightHandedFrame3 t n b) :
    IsRightHandedFrame3 n b t :=
  (isRightHandedFrame3_iff _ _ _).mpr ⟨h.norm_n, h.norm_b, h.inner_n_b, h.cross3_n_b.symm⟩

private lemma isRightHandedFrame3_rot2 {t n b : ℝ³} (h : IsRightHandedFrame3 t n b) :
    IsRightHandedFrame3 b t n :=
  (isRightHandedFrame3_iff _ _ _).mpr ⟨h.norm_b, h.norm_t, h.inner_b_t, h.cross3_b_t.symm⟩

private lemma hasDerivWithinAt_base_add_smul_mu {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γbar : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) {lam : ℝ → ℝ} {dlam t : ℝ}
    (ht : t ∈ I) (hlam : HasDerivWithinAt lam dlam I t)
    (hEq : ∀ s ∈ I, γbar s = γ s + lam s • framedMu ν₁ ν₂ s) :
    HasDerivWithinAt γbar
      ((framedAlpha γ ν₁ ν₂ I t + dlam) • framedMu ν₁ ν₂ t -
        (lam t * framedM ν₁ ν₂ I t) • ν₁ t - (lam t * framedN ν₁ ν₂ I t) • ν₂ t) I t := by
  have hd := (hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ ht).add
    (hlam.smul (hasDerivWithinAt_framedMu hγ hI ht))
  refine (hd.congr hEq (hEq t ht)).congr_deriv ?_
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma hasDerivWithinAt_base_add_smul_nu1 {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γbar : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) {lam : ℝ → ℝ} {dlam t : ℝ}
    (ht : t ∈ I) (hlam : HasDerivWithinAt lam dlam I t)
    (hEq : ∀ s ∈ I, γbar s = γ s + lam s • ν₁ s) :
    HasDerivWithinAt γbar
      ((framedAlpha γ ν₁ ν₂ I t + lam t * framedM ν₁ ν₂ I t) • framedMu ν₁ ν₂ t +
        dlam • ν₁ t + (lam t * framedEll ν₁ ν₂ I t) • ν₂ t) I t := by
  have hd := (hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ ht).add
    (hlam.smul (hasDerivWithinAt_framedNu1 hγ hI ht))
  refine (hd.congr hEq (hEq t ht)).congr_deriv ?_
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma hasDerivWithinAt_base_add_smul_nu2 {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γbar : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) {lam : ℝ → ℝ} {dlam t : ℝ}
    (ht : t ∈ I) (hlam : HasDerivWithinAt lam dlam I t)
    (hEq : ∀ s ∈ I, γbar s = γ s + lam s • ν₂ s) :
    HasDerivWithinAt γbar
      ((framedAlpha γ ν₁ ν₂ I t + lam t * framedN ν₁ ν₂ I t) • framedMu ν₁ ν₂ t -
        (lam t * framedEll ν₁ ν₂ I t) • ν₁ t + dlam • ν₂ t) I t := by
  have hd := (hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ ht).add
    (hlam.smul (hasDerivWithinAt_framedNu2 hγ hI ht))
  refine (hd.congr hEq (hEq t ht)).congr_deriv ?_
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma inner_vec3_local (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]

private lemma hasDerivAt_vec3_local {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]

private lemma denseNonzeroOn_univ_id : DenseNonzeroOn univ (id : ℝ → ℝ) := by
  rw [denseNonzeroOn_iff]; intro t _
  by_cases ht0 : t = 0
  · subst ht0; rw [mem_closure_iff]; intro U hU h0U
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    refine ⟨r / 2, hball ?_, mem_univ _, by dsimp only [id]; linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith
  · exact subset_closure ⟨mem_univ t, ht0⟩

private lemma sphericalCircle_self_props :
    let γ : ℝ → ℝ³ := fun t ↦ toLp 2 ![Real.cos t, 0, Real.sin t]
    let ν : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 1, 0]
    IsFramedCurveOn univ γ γ ν ∧
      (∀ t : ℝ, framedEll γ ν univ t = 0) ∧
      (∀ t : ℝ, framedM γ ν univ t = 1) ∧
      (∀ t : ℝ, framedN γ ν univ t = 0) ∧
      (∀ t : ℝ, framedAlpha γ γ ν univ t = 1) := by
  intro γ ν
  have hγ_cd : ContDiff ℝ ∞ γ := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;> [exact Real.contDiff_cos; exact contDiff_const; exact Real.contDiff_sin]
  have hdγ : ∀ t : ℝ, derivWithin γ univ t = toLp 2 ![-Real.sin t, 0, Real.cos t] := fun t ↦ by
    rw [derivWithin_univ]
    exact (hasDerivAt_vec3_local (Real.hasDerivAt_cos t) (hasDerivAt_const t 0)
      (Real.hasDerivAt_sin t)).deriv
  have hs : IsSphericalLegendreOn univ γ ν := by
    refine ⟨hγ_cd.contDiffOn, contDiffOn_const, fun t _ ↦ ⟨?_, ?_, by rw [inner_vec3_local]; ring⟩,
      fun t _ ↦ by rw [hdγ t, inner_vec3_local]; ring⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq, inner_vec3_local]
      linear_combination Real.cos_sq_add_sin_sq t
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq, inner_vec3_local]; norm_num
  have hfc := hs.isFramedCurveOn_self isNontrivialInterval_univ
  have hμ : ∀ t : ℝ, framedMu γ ν t = toLp 2 ![-Real.sin t, 0, Real.cos t] := fun t ↦ by
    ext i; fin_cases i <;>
      simp [framedMu_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two, γ, ν]
  refine ⟨hfc, fun t ↦ (framed_self_of_isSphericalLegendreOn hs (mem_univ t)).2.1, fun t ↦ ?_,
    fun t ↦ framedN_const_right γ _ univ t, fun t ↦ ?_⟩
  · rw [framedM_def, hdγ t, hμ t, inner_vec3_local]; linear_combination Real.sin_sq_add_cos_sq t
  · rw [framedAlpha_def, hdγ t, hμ t, inner_vec3_local]
    linear_combination Real.sin_sq_add_cos_sq t

/-! ### 1. `(μ, μ̄)`-Bertrand Framed Curve Witnesses -/

/-- Positive `(μ, μ̄)` witness: the vertical line `γ(t) = (0, 0, t)` with constant normal frame
`ν₁(t) = (1, 0, 0), ν₂(t) = (0, 1, 0)` is a `(μ, μ̄)`-Bertrand framed curve on `ℝ`. -/
theorem isFramedBertrandTypeOn_mu_mu_framedLine :
    let γ : ℝ → ℝ³ := fun t ↦ toLp 2 ![0, 0, t]
    let ν₁ : ℝ → ℝ³ := fun _ ↦ toLp 2 ![1, 0, 0]
    let ν₂ : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 1, 0]
    IsFramedCurveOn univ γ ν₁ ν₂ ∧ IsFramedBertrandTypeOn univ .mu .mu γ ν₁ ν₂ := by
  intro γ ν₁ ν₂
  have hγ_cd : ContDiffOn ℝ ∞ γ univ := by
    refine contDiffOn_euclidean.mpr fun i ↦ ?_
    fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_const; exact contDiffOn_id]
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (toLp 2 ![0, 0, 1]) t := fun t ↦ by
    rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
      hasFDerivWithinAt_euclidean]
    intro i
    have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
        ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![0, 0, 1] : ℝ³) =
        ContinuousLinearMap.toSpanSingleton ℝ ((![0, 0, 1] : Fin 3 → ℝ) i) := by ext; simp
    rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
    fin_cases i <;> [exact hasDerivAt_const t 0; exact hasDerivAt_const t 0; exact hasDerivAt_id' t]
  have hfc : IsFramedCurveOn univ γ ν₁ ν₂ := by
    refine ⟨hγ_cd, contDiffOn_const, contDiffOn_const, fun t _ ↦ ⟨?_, ?_, ?_⟩, fun t _ ↦ ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm, ofLp_toLp, Matrix.vec3_dotProduct]
      norm_num [ν₁]
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm, ofLp_toLp, Matrix.vec3_dotProduct]
      norm_num [ν₂]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        ofLp_toLp, ofLp_toLp, Matrix.vec3_dotProduct]
      norm_num [ν₁, ν₂]
    · rw [derivWithin_univ, (hγ_d t).deriv]
      constructor <;>
        (rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
          ofLp_toLp, ofLp_toLp, Matrix.vec3_dotProduct]; norm_num [ν₁, ν₂])
  refine ⟨hfc, (isFramedBertrandTypeOn_mu_mu_iff isNontrivialInterval_univ hfc).mpr fun t _ ↦ ?_⟩
  exact ⟨framedM_const_left _ _ _ _, framedN_const_right _ _ _ _⟩

/-- Positive `(μ, μ̄)` curvature witness: the vertical framed line `γ(t) = (0, 0, t)`,
`ν₁(t) = (1, 0, 0)`, `ν₂(t) = (0, 1, 0)` with `λ = 1` and `θ = id` satisfies all joint
hypotheses of `framedBertrandTypeMate_mu_mu_curvatures` on `Set.univ`. -/
theorem exists_mu_mu_mates_curvatures_witness :
    let γ : ℝ → ℝ³ := fun t ↦ toLp 2 ![0, 0, t]
    let ν₁ : ℝ → ℝ³ := fun _ ↦ toLp 2 ![1, 0, 0]
    let ν₂ : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 1, 0]
    let lam : ℝ → ℝ := fun _ ↦ 1
    let θ : ℝ → ℝ := id
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + lam t • framedMu ν₁ ν₂ t
    let ν₁bar : ℝ → ℝ³ := fun t ↦ Real.cos (θ t) • ν₁ t - Real.sin (θ t) • ν₂ t
    let ν₂bar : ℝ → ℝ³ := fun t ↦ Real.sin (θ t) • ν₁ t + Real.cos (θ t) • ν₂ t
    AreFramedBertrandTypeMatesOn univ .mu .mu γ ν₁ ν₂ γbar ν₁bar ν₂bar ∧
      ContDiffOn ℝ ∞ lam univ ∧ ContDiffOn ℝ ∞ θ univ ∧
      (∀ t ∈ (univ : Set ℝ), γbar t = γ t + lam t • framedMu ν₁ ν₂ t) ∧
      (∀ t ∈ (univ : Set ℝ), ν₁bar t = Real.cos (θ t) • ν₁ t - Real.sin (θ t) • ν₂ t) ∧
      (∀ t ∈ (univ : Set ℝ), ν₂bar t = Real.sin (θ t) • ν₁ t + Real.cos (θ t) • ν₂ t) := by
  intro γ ν₁ ν₂ lam θ γbar ν₁bar ν₂bar
  have hfc := isFramedBertrandTypeOn_mu_mu_framedLine.1
  have hθ_cd : ContDiffOn ℝ ∞ θ univ := contDiffOn_id
  have hrot := isFramedCurveOn_rotated hfc hθ_cd
  have hγbar_cd : ContDiffOn ℝ ∞ γbar univ := by
    simpa only [γbar, lam, one_smul] using hfc.contDiffOn_base.add (contDiffOn_framedMu hfc)
  have hν₁bar_eq : ν₁bar = rotatedNu1 θ ν₁ ν₂ := funext fun t ↦ (rotatedNu1_def θ ν₁ ν₂ t).symm
  have hν₂bar_eq : ν₂bar = rotatedNu2 θ ν₁ ν₂ := funext fun t ↦ (rotatedNu2_def θ ν₁ ν₂ t).symm
  have hγbar_fc : IsFramedCurveOn univ γbar ν₁bar ν₂bar := by
    refine ⟨hγbar_cd, hν₁bar_eq ▸ hrot.contDiffOn_nu1, hν₂bar_eq ▸ hrot.contDiffOn_nu2,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hν₁bar_eq, hν₂bar_eq]
      exact ⟨hrot.norm_nu1 ht, hrot.norm_nu2 ht, hrot.inner_nu1_nu2 ht⟩
    · have hf := isRightHandedFrame3_framed hfc ht
      have hd := (hasDerivWithinAt_base_add_smul_mu isNontrivialInterval_univ hfc ht
        (hasDerivWithinAt_const t univ (1 : ℝ)) (fun _ _ ↦ rfl)).derivWithin
        (isNontrivialInterval_univ.uniqueDiffOn t ht)
      change derivWithin γbar univ t = _ at hd
      rw [hd, framedM_const_left _ _ _ _, framedN_const_right _ _ _ _,
        hν₁bar_eq, hν₂bar_eq, rotatedNu1_def, rotatedNu2_def]
      dsimp only [ν₁, ν₂]
      simp only [mul_zero, zero_smul, sub_zero, inner_sub_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hf.inner_b_t, hf.inner_b_n, add_zero,
        and_self]
  refine ⟨⟨hfc, hγbar_fc, lam, contDiffOn_const,
    (DenseNonzeroOn.const_iff isNontrivialInterval_univ.nonempty 1).mpr one_ne_zero,
    fun _ _ ↦ rfl, fun t _ ↦ ?_⟩, contDiffOn_const, hθ_cd,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  simp only [framedAxisVec_mu, hν₁bar_eq, hν₂bar_eq, framedMu_rotated]

/-! ### 2. `(μ, ν̄₁)`-Mate Curvature Sign Counterexample -/

/-- Concrete `(μ, ν̄₁)`-mates on `Set.univ` satisfying all hypotheses of the `(μ, ν̄₁)`-mate
curvature formula (`γ̄ = γ - A • μ`, `A' = α`, `DenseNonzeroOn univ A`, and smooth rotation `θ`)
for which `ᾱ(1) = 1 ≠ -1`, refuting the extra minus sign in the printed formula for `ᾱ`. -/
theorem exists_mu_nu1_mates_refuting_printed_alpha_sign :
    ∃ (γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³) (A θ : ℝ → ℝ),
      AreFramedBertrandTypeMatesOn univ .mu .nu1 γ ν₁ ν₂ γbar ν₁bar ν₂bar ∧
      ContDiffOn ℝ ∞ A univ ∧ DenseNonzeroOn univ A ∧
      (∀ t ∈ (univ : Set ℝ), HasDerivWithinAt A (framedAlpha γ ν₁ ν₂ univ t) univ t) ∧
      ContDiffOn ℝ ∞ θ univ ∧
      (∀ t ∈ (univ : Set ℝ), γbar t = γ t - A t • framedMu ν₁ ν₂ t) ∧
      (∀ t ∈ (univ : Set ℝ), ν₂bar t = Real.cos (θ t) • ν₁ t - Real.sin (θ t) • ν₂ t) ∧
      (∀ t ∈ (univ : Set ℝ),
        framedMu ν₁bar ν₂bar t = Real.sin (θ t) • ν₁ t + Real.cos (θ t) • ν₂ t) ∧
      framedAlpha γbar ν₁bar ν₂bar univ 1 ≠
        -A 1 * (framedM ν₁ ν₂ univ 1 * Real.sin (θ 1) +
          framedN ν₁ ν₂ univ 1 * Real.cos (θ 1)) := by
  let γ : ℝ → ℝ³ := fun t ↦ toLp 2 ![Real.cos t, 0, Real.sin t]
  let ν₂ : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 1, 0]
  have hγ_cd : ContDiff ℝ ∞ γ := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;> [exact Real.contDiff_cos; exact contDiff_const; exact Real.contDiff_sin]
  have hdγ : ∀ t : ℝ, derivWithin γ univ t = toLp 2 ![-Real.sin t, 0, Real.cos t] := fun t ↦ by
    rw [derivWithin_univ]
    exact (hasDerivAt_vec3_local (Real.hasDerivAt_cos t) (hasDerivAt_const t 0)
      (Real.hasDerivAt_sin t)).deriv
  have hs : IsSphericalLegendreOn univ γ ν₂ := by
    refine ⟨hγ_cd.contDiffOn, contDiffOn_const, fun t _ ↦ ⟨?_, ?_, by rw [inner_vec3_local]; ring⟩,
      fun t _ ↦ by rw [hdγ t, inner_vec3_local]; ring⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq, inner_vec3_local]
      linear_combination Real.cos_sq_add_sin_sq t
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq, inner_vec3_local]; norm_num
  have hfc : IsFramedCurveOn univ γ γ ν₂ := hs.isFramedCurveOn_self isNontrivialInterval_univ
  have hμ : ∀ t : ℝ, framedMu γ ν₂ t = toLp 2 ![-Real.sin t, 0, Real.cos t] := fun t ↦ by
    ext i; fin_cases i <;>
      simp [framedMu_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two, γ, ν₂]
  have hm1 : ∀ t : ℝ, framedM γ ν₂ univ t = 1 := fun t ↦ by
    rw [framedM_def, hdγ t, hμ t, inner_vec3_local]; linear_combination Real.sin_sq_add_cos_sq t
  have hn0 : ∀ t : ℝ, framedN γ ν₂ univ t = 0 := fun t ↦ framedN_const_right γ _ univ t
  have hα1 : ∀ t : ℝ, framedAlpha γ γ ν₂ univ t = 1 := fun t ↦ by
    rw [framedAlpha_def, hdγ t, hμ t, inner_vec3_local]
    linear_combination Real.sin_sq_add_cos_sq t
  let A : ℝ → ℝ := id
  let θ : ℝ → ℝ := fun _ ↦ Real.pi / 2
  let γbar : ℝ → ℝ³ := fun t ↦ γ t + (-A) t • framedMu γ ν₂ t
  let ν₁bar : ℝ → ℝ³ := framedMu γ ν₂
  let ν₂bar : ℝ → ℝ³ := rotatedNu1 θ γ ν₂
  have hθ_cd : ContDiffOn ℝ ∞ θ univ := contDiffOn_const
  have hA_deriv : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt A (framedAlpha γ γ ν₂ univ t) univ t :=
    fun t _ ↦ by rw [hα1 t]; exact (hasDerivAt_id' t).hasDerivWithinAt
  have hrot := isFramedCurveOn_rotated hfc hθ_cd
  have hγbar_fc : IsFramedCurveOn univ γbar ν₁bar ν₂bar := by
    refine ⟨hfc.contDiffOn_base.add (contDiffOn_id.neg.smul (contDiffOn_framedMu hfc)),
      contDiffOn_framedMu hfc, hrot.contDiffOn_nu1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hf := isRightHandedFrame3_framed hfc ht
      have hrf := isRightHandedFrame3_framed hrot ht
      refine ⟨hf.norm_b, hrf.norm_t, ?_⟩
      dsimp only [ν₁bar, ν₂bar]; rw [← framedMu_rotated θ γ ν₂ t]; exact hrf.inner_b_t
    · have hf := isRightHandedFrame3_framed hfc ht
      have hd := (hasDerivWithinAt_base_add_smul_mu isNontrivialInterval_univ hfc ht
        (hA_deriv t ht).neg (fun _ _ ↦ rfl)).derivWithin
        (isNontrivialInterval_univ.uniqueDiffOn t ht)
      change derivWithin γbar univ t = _ at hd
      rw [hd, add_neg_cancel, zero_smul, hm1 t, hn0 t]
      refine ⟨by dsimp only [ν₁bar]; simp only [mul_zero, zero_smul, sub_zero, zero_sub,
        inner_neg_left, real_inner_smul_left, hf.inner_t_b, neg_zero], ?_⟩
      dsimp only [ν₂bar]; rw [rotatedNu1_def, show θ t = Real.pi / 2 from rfl,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [zero_smul, one_smul, zero_sub, mul_zero, sub_zero, inner_neg_left,
        inner_neg_right, real_inner_smul_left, hf.inner_t_n, neg_zero]
  have hmates : AreFramedBertrandTypeMatesOn univ .mu .nu1 γ γ ν₂ γbar ν₁bar ν₂bar :=
    ⟨hfc, hγbar_fc, -A, contDiffOn_id.neg, denseNonzeroOn_univ_id.neg, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl⟩
  have hγbar_sub : ∀ t ∈ (univ : Set ℝ), γbar t = γ t - A t • framedMu γ ν₂ t := fun t _ ↦ by
    dsimp only [γbar]; rw [Pi.neg_apply, neg_smul, sub_eq_add_neg]
  have hν₂bar_eq : ∀ t ∈ (univ : Set ℝ),
      ν₂bar t = Real.cos (θ t) • γ t - Real.sin (θ t) • ν₂ t :=
    fun t _ ↦ rotatedNu1_def θ γ ν₂ t
  have hμbar_eq : ∀ t ∈ (univ : Set ℝ),
      framedMu ν₁bar ν₂bar t = Real.sin (θ t) • γ t + Real.cos (θ t) • ν₂ t := fun t ht ↦ by
    have hf := isRightHandedFrame3_framed hfc ht; dsimp only [ν₁bar, ν₂bar]
    rw [framedMu_def, rotatedNu1_def, cross3_sub_right, cross3_smul_right, cross3_smul_right,
      hf.cross3_b_t, hf.cross3_b_n, smul_neg, sub_neg_eq_add, add_comm]
  have hcurv := framedBertrandTypeMate_mu_nu1_curvatures isNontrivialInterval_univ hmates
    hA_deriv hθ_cd hγbar_sub hν₂bar_eq (mem_univ (1 : ℝ))
  refine ⟨γ, γ, ν₂, γbar, ν₁bar, ν₂bar, A, θ, hmates, contDiffOn_id, denseNonzeroOn_univ_id,
    hA_deriv, hθ_cd, hγbar_sub, hν₂bar_eq, hμbar_eq, ?_⟩
  rw [hcurv.2.2.2.2, hm1 1, hn0 1, show A 1 = 1 from rfl, show θ 1 = Real.pi / 2 from rfl,
    Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num

/-! ### 3. Normal-Axis Mate Curvature Witnesses -/

/-- Positive `(ν₁, μ̄)` curvature witness: on the spherical Legendre unit circle
`γ(t) = (cos t, 0, sin t)` with `ν(t) = (0, 1, 0)` (framed as `(γ, γ, ν)`), taking `λ = -1` and
`θ = id` satisfies all joint hypotheses of `framedBertrandTypeMate_nu1_mu_curvatures` on
`Set.univ`. -/
theorem exists_nu1_mu_mates_curvatures_witness :
    let γ : ℝ → ℝ³ := fun t ↦ toLp 2 ![Real.cos t, 0, Real.sin t]
    let ν₁ : ℝ → ℝ³ := γ
    let ν₂ : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 1, 0]
    let lam : ℝ → ℝ := fun _ ↦ -1
    let θ : ℝ → ℝ := id
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + lam t • ν₁ t
    let ν₁bar : ℝ → ℝ³ := fun t ↦ Real.cos (θ t) • ν₂ t - Real.sin (θ t) • framedMu ν₁ ν₂ t
    let ν₂bar : ℝ → ℝ³ := fun t ↦ Real.sin (θ t) • ν₂ t + Real.cos (θ t) • framedMu ν₁ ν₂ t
    AreFramedBertrandTypeMatesOn univ .nu1 .mu γ ν₁ ν₂ γbar ν₁bar ν₂bar ∧
      ContDiffOn ℝ ∞ lam univ ∧ ContDiffOn ℝ ∞ θ univ ∧
      (∀ t ∈ (univ : Set ℝ), γbar t = γ t + lam t • ν₁ t) ∧
      (∀ t ∈ (univ : Set ℝ),
        ν₁bar t = Real.cos (θ t) • ν₂ t - Real.sin (θ t) • framedMu ν₁ ν₂ t) ∧
      (∀ t ∈ (univ : Set ℝ),
        ν₂bar t = Real.sin (θ t) • ν₂ t + Real.cos (θ t) • framedMu ν₁ ν₂ t) := by
  intro γ ν₁ ν₂ lam θ γbar ν₁bar ν₂bar
  obtain ⟨hfc, hℓ, hm, _, hα⟩ := sphericalCircle_self_props
  have hθ_cd : ContDiffOn ℝ ∞ θ univ := contDiffOn_id
  have hν₁bar_eq : ν₁bar = rotatedNu1 θ ν₂ (framedMu ν₁ ν₂) :=
    funext fun t ↦ (rotatedNu1_def θ ν₂ (framedMu ν₁ ν₂) t).symm
  have hν₂bar_eq : ν₂bar = rotatedNu2 θ ν₂ (framedMu ν₁ ν₂) :=
    funext fun t ↦ (rotatedNu2_def θ ν₂ (framedMu ν₁ ν₂) t).symm
  have hcos := Real.contDiff_cos.comp_contDiffOn hθ_cd
  have hsin := Real.contDiff_sin.comp_contDiffOn hθ_cd
  have hγbar_fc : IsFramedCurveOn univ γbar ν₁bar ν₂bar := by
    refine ⟨hfc.contDiffOn_base.add ((contDiffOn_const (c := (-1 : ℝ))).smul hfc.contDiffOn_nu1),
      (hcos.smul hfc.contDiffOn_nu2).sub (hsin.smul (contDiffOn_framedMu hfc)),
      (hsin.smul hfc.contDiffOn_nu2).add (hcos.smul (contDiffOn_framedMu hfc)),
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hf := isRightHandedFrame3_framed hfc ht
      have hr := isRightHandedFrame3_rot1 hf
      refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_,
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_, ?_⟩
      · rw [one_pow, ← real_inner_self_eq_norm_sq]; dsimp only [ν₁bar, ν₁, ν₂, γ]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hr.inner_t_t, hr.inner_n_n, hr.inner_t_n, hr.inner_n_t]
        linear_combination Real.cos_sq_add_sin_sq (θ t)
      · rw [one_pow, ← real_inner_self_eq_norm_sq]; dsimp only [ν₂bar, ν₁, ν₂, γ]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hr.inner_t_t, hr.inner_n_n, hr.inner_t_n, hr.inner_n_t]
        linear_combination Real.sin_sq_add_cos_sq (θ t)
      · dsimp only [ν₁bar, ν₂bar, ν₁, ν₂, γ]
        simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hr.inner_t_t, hr.inner_n_n, hr.inner_t_n, hr.inner_n_t]; ring
    · have hd := (hasDerivWithinAt_base_add_smul_nu1 isNontrivialInterval_univ hfc ht
        (hasDerivWithinAt_const t univ (-1 : ℝ)) (fun _ _ ↦ rfl)).derivWithin
        (isNontrivialInterval_univ.uniqueDiffOn t ht)
      change derivWithin γbar univ t = _ at hd
      rw [hd, hα t, hm t, hℓ t]
      dsimp only [lam]
      simp only [neg_mul, one_mul, add_neg_cancel, zero_smul, mul_zero, add_zero,
        hν₁bar_eq, hν₂bar_eq, rotatedNu1_def, rotatedNu2_def, inner_sub_right, inner_add_right,
        inner_zero_left, sub_self, and_self]
  refine ⟨⟨hfc, hγbar_fc, lam, contDiffOn_const,
    (DenseNonzeroOn.const_iff isNontrivialInterval_univ.nonempty (-1)).mpr (by norm_num),
    fun _ _ ↦ rfl, fun t ht ↦ ?_⟩, contDiffOn_const, hθ_cd,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  simp only [framedAxisVec_nu1, framedAxisVec_mu, hν₁bar_eq, hν₂bar_eq, framedMu_rotated]
  exact (isRightHandedFrame3_framed hfc ht).cross3_n_b.symm

/-- Positive `(ν₂, ν̄₁)` curvature witness: on the spherical Legendre unit circle
`γ(t) = (cos t, 0, sin t)` with `ν(t) = (0, 1, 0)` (framed as `(γ, γ, ν)`), taking `λ = 1` and
`θ(t) = π / 2` satisfies all joint hypotheses of `framedBertrandTypeMate_nu2_nu1_curvatures` on
`Set.univ`. -/
theorem exists_nu2_nu1_mates_curvatures_witness :
    let γ : ℝ → ℝ³ := fun t ↦ toLp 2 ![Real.cos t, 0, Real.sin t]
    let ν₁ : ℝ → ℝ³ := γ
    let ν₂ : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 1, 0]
    let lam : ℝ := 1
    let θ : ℝ → ℝ := fun _ ↦ Real.pi / 2
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + lam • ν₂ t
    let ν₁bar : ℝ → ℝ³ := ν₂
    let ν₂bar : ℝ → ℝ³ := fun t ↦ Real.cos (θ t) • framedMu ν₁ ν₂ t - Real.sin (θ t) • ν₁ t
    AreFramedBertrandTypeMatesOn univ .nu2 .nu1 γ ν₁ ν₂ γbar ν₁bar ν₂bar ∧
      ContDiffOn ℝ ∞ θ univ ∧
      (∀ t ∈ (univ : Set ℝ), γbar t = γ t + lam • ν₂ t) ∧
      (∀ t ∈ (univ : Set ℝ),
        ν₂bar t = Real.cos (θ t) • framedMu ν₁ ν₂ t - Real.sin (θ t) • ν₁ t) := by
  intro γ ν₁ ν₂ lam θ γbar ν₁bar ν₂bar
  obtain ⟨hfc, hℓ, _, hn, _⟩ := sphericalCircle_self_props
  have hθ_cd : ContDiffOn ℝ ∞ θ univ := contDiffOn_const
  have hcos := Real.contDiff_cos.comp_contDiffOn hθ_cd
  have hsin := Real.contDiff_sin.comp_contDiffOn hθ_cd
  have hγbar_fc : IsFramedCurveOn univ γbar ν₁bar ν₂bar := by
    refine ⟨hfc.contDiffOn_base.add ((contDiffOn_const (c := lam)).smul hfc.contDiffOn_nu2),
      hfc.contDiffOn_nu2,
      (hcos.smul (contDiffOn_framedMu hfc)).sub (hsin.smul hfc.contDiffOn_nu1),
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hf := isRightHandedFrame3_framed hfc ht
      refine ⟨hf.norm_n, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_, ?_⟩
      · rw [one_pow, ← real_inner_self_eq_norm_sq]; dsimp only [ν₂bar, ν₁, ν₂, γ]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hf.inner_b_b, hf.inner_t_t, hf.inner_b_t, hf.inner_t_b]
        linear_combination Real.cos_sq_add_sin_sq (θ t)
      · dsimp only [ν₁bar, ν₂bar, ν₁, ν₂, γ]
        simp only [inner_sub_right, real_inner_smul_right, hf.inner_n_b, hf.inner_n_t,
          mul_zero, sub_self]
    · have hf := isRightHandedFrame3_framed hfc ht
      have hd := (hasDerivWithinAt_base_add_smul_nu2 isNontrivialInterval_univ hfc ht
        (hasDerivWithinAt_const t univ lam) (fun _ _ ↦ rfl)).derivWithin
        (isNontrivialInterval_univ.uniqueDiffOn t ht)
      change derivWithin γbar univ t = _ at hd
      rw [hd, hℓ t, hn t]
      refine ⟨by dsimp only [ν₁bar, ν₁, ν₂, γ]; simp [real_inner_smul_left, hf.inner_b_n], ?_⟩
      dsimp only [ν₂bar, θ, ν₁, ν₂, γ]
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [real_inner_smul_left, hf.inner_b_t]
  exact ⟨⟨hfc, hγbar_fc, fun _ ↦ lam, contDiffOn_const,
    (DenseNonzeroOn.const_iff isNontrivialInterval_univ.nonempty lam).mpr one_ne_zero,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, hθ_cd, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Positive `(ν₂, μ̄)` curvature witness: on the spherical Legendre unit circle
`γ(t) = (cos t, 0, sin t)` with `ν(t) = (0, 1, 0)` (swapped frame `(γ, ν, γ)`), taking `λ = -1`
and `θ = id` satisfies all joint hypotheses of `framedBertrandTypeMate_nu2_mu_curvatures` on
`Set.univ`. -/
theorem exists_nu2_mu_mates_curvatures_witness :
    let γ : ℝ → ℝ³ := fun t ↦ toLp 2 ![Real.cos t, 0, Real.sin t]
    let ν₁ : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 1, 0]
    let ν₂ : ℝ → ℝ³ := γ
    let lam : ℝ → ℝ := fun _ ↦ -1
    let θ : ℝ → ℝ := id
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + lam t • ν₂ t
    let ν₁bar : ℝ → ℝ³ := fun t ↦ Real.cos (θ t) • framedMu ν₁ ν₂ t - Real.sin (θ t) • ν₁ t
    let ν₂bar : ℝ → ℝ³ := fun t ↦ Real.sin (θ t) • framedMu ν₁ ν₂ t + Real.cos (θ t) • ν₁ t
    AreFramedBertrandTypeMatesOn univ .nu2 .mu γ ν₁ ν₂ γbar ν₁bar ν₂bar ∧
      ContDiffOn ℝ ∞ lam univ ∧ ContDiffOn ℝ ∞ θ univ ∧
      (∀ t ∈ (univ : Set ℝ), γbar t = γ t + lam t • ν₂ t) ∧
      (∀ t ∈ (univ : Set ℝ),
        ν₁bar t = Real.cos (θ t) • framedMu ν₁ ν₂ t - Real.sin (θ t) • ν₁ t) ∧
      (∀ t ∈ (univ : Set ℝ),
        ν₂bar t = Real.sin (θ t) • framedMu ν₁ ν₂ t + Real.cos (θ t) • ν₁ t) := by
  intro γ ν₁ ν₂ lam θ γbar ν₁bar ν₂bar
  obtain ⟨hfc_self, hℓ_self, hm_self, hn_self, hα_self⟩ := sphericalCircle_self_props
  have hfc := isFramedCurveOn_swap hfc_self
  have hθ_cd : ContDiffOn ℝ ∞ θ univ := contDiffOn_id
  have hν₁bar_eq : ν₁bar = rotatedNu1 θ (framedMu ν₁ ν₂) ν₁ :=
    funext fun t ↦ (rotatedNu1_def θ (framedMu ν₁ ν₂) ν₁ t).symm
  have hν₂bar_eq : ν₂bar = rotatedNu2 θ (framedMu ν₁ ν₂) ν₁ :=
    funext fun t ↦ (rotatedNu2_def θ (framedMu ν₁ ν₂) ν₁ t).symm
  have hcos := Real.contDiff_cos.comp_contDiffOn hθ_cd
  have hsin := Real.contDiff_sin.comp_contDiffOn hθ_cd
  have hγbar_fc : IsFramedCurveOn univ γbar ν₁bar ν₂bar := by
    refine ⟨hfc.contDiffOn_base.add ((contDiffOn_const (c := (-1 : ℝ))).smul hfc.contDiffOn_nu2),
      (hcos.smul (contDiffOn_framedMu hfc)).sub (hsin.smul hfc.contDiffOn_nu1),
      (hsin.smul (contDiffOn_framedMu hfc)).add (hcos.smul hfc.contDiffOn_nu1),
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hf := isRightHandedFrame3_framed hfc ht
      have hr := isRightHandedFrame3_rot2 hf
      refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_,
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_, ?_⟩
      · rw [one_pow, ← real_inner_self_eq_norm_sq]; dsimp only [ν₁bar, ν₁, ν₂, γ]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hr.inner_t_t, hr.inner_n_n, hr.inner_t_n, hr.inner_n_t]
        linear_combination Real.cos_sq_add_sin_sq (θ t)
      · rw [one_pow, ← real_inner_self_eq_norm_sq]; dsimp only [ν₂bar, ν₁, ν₂, γ]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hr.inner_t_t, hr.inner_n_n, hr.inner_t_n, hr.inner_n_t]
        linear_combination Real.sin_sq_add_cos_sq (θ t)
      · dsimp only [ν₁bar, ν₂bar, ν₁, ν₂, γ]
        simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hr.inner_t_t, hr.inner_n_n, hr.inner_t_n, hr.inner_n_t]; ring
    · have hd := (hasDerivWithinAt_base_add_smul_nu2 isNontrivialInterval_univ hfc ht
        (hasDerivWithinAt_const t univ (-1 : ℝ)) (fun _ _ ↦ rfl)).derivWithin
        (isNontrivialInterval_univ.uniqueDiffOn t ht)
      change derivWithin γbar univ t = _ at hd
      have hℓ : framedEll ν₁ ν₂ univ t = 0 := by
        rw [framedEll_swap hfc_self isNontrivialInterval_univ ht, hℓ_self t, neg_zero]
      have hn : framedN ν₁ ν₂ univ t = -1 := by
        rw [framedN_swap ν₂ ν₁ univ t, hm_self t]
      have hα : framedAlpha γ ν₁ ν₂ univ t = -1 := by
        rw [framedAlpha_swap γ ν₂ ν₁ univ t, hα_self t]
      rw [hd, hα, hn, hℓ]
      dsimp only [lam]
      simp only [neg_mul, one_mul, add_neg_cancel, zero_smul, mul_zero, add_zero,
        hν₁bar_eq, hν₂bar_eq, rotatedNu1_def, rotatedNu2_def, inner_sub_right, inner_add_right,
        inner_zero_left, sub_self, and_self]
  refine ⟨⟨hfc, hγbar_fc, lam, contDiffOn_const,
    (DenseNonzeroOn.const_iff isNontrivialInterval_univ.nonempty (-1)).mpr (by norm_num),
    fun _ _ ↦ rfl, fun t ht ↦ ?_⟩, contDiffOn_const, hθ_cd,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  simp only [framedAxisVec_nu2, framedAxisVec_mu, hν₁bar_eq, hν₂bar_eq, framedMu_rotated]
  exact (isRightHandedFrame3_framed hfc ht).cross3_b_t.symm

end Papers.arxiv_2403_19138
