module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Liu, "Complex fractal trainability
   boundary can arise from trivial non-convexity", arXiv:2406.13971 (v1),
   https://arxiv.org/abs/2406.13971v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13971.Dynamics

/-!
# Renormalization Transformations and Roughness Invariants

Coordinate-rescaling conjugacy for gradient descent and renormalization flows for perturbed
quadratic objectives in Yizhou Liu, *Complex fractal trainability boundary can arise from trivial
non-convexity* (`arXiv:2406.13971v1`).

## Main declarations

- `Papers.arxiv_2406_13971.renormLoss`: rescaled objective `f̃(x̃) = f(b • x̃) / ζ`.
- `Papers.arxiv_2406_13971.gradient_renormLoss`, `gdStep_renormLoss`, `gdIter_renormLoss`:
  gradient scaling law `∇ f̃(x) = (b / ζ) • ∇ f(b • x)` and trajectory conjugacy
  `x̃^(k) = b⁻¹ • x^(k)` under `s̃ = s * ζ / b ^ 2`.
- `Papers.arxiv_2406_13971.gdStep_renormLoss_sq`, `gdIter_renormLoss_sq`,
  `isBoundedTraj_renormLoss_sq_iff`, `boundarySegmentCount_renormLoss_sq`: quadratic-form
  normalization `ζ = b ^ 2` preserving the learning rate `s̃ = s`, trajectory boundedness, and
  boundary segment counts `|B_N|`.
- `Papers.arxiv_2406_13971.renormLoss_additiveLoss`, `additiveRoughness_renorm`,
  `additiveRoughness_eq_iff_exists_renorm`: additive renormalization flow
  `(ε, λ) ↦ (ε / b ^ 2, λ / b)` and orbit characterization by `θ₊ = ε / λ²`.
- `Papers.arxiv_2406_13971.renormLoss_multiplicativeLoss`, `multiplicativeRoughness_renorm`,
  `multiplicativeRoughness_eq_iff_exists_renorm`: multiplicative renormalization flow
  `(ε, λ) ↦ (ε, λ / b)` and orbit characterization by `θ_× = ε`.
- `Papers.arxiv_2406_13971.renormLoss_twoCosineAdditiveLoss`, `renormLoss_additiveLossNd`,
  `renormLoss_multiplicativeLossNd`: renormalization identities for two-cosine and
  `d`-dimensional objectives.

## Source correspondence

- Equations (5)–(8) (`main.tex:96-126`): `renormLoss`, `gradient_renormLoss`, `gdStep_renormLoss`,
  `gdIter_renormLoss`, `additiveRoughness_renorm`, `multiplicativeRoughness_renorm`.
- Equations (9)–(11) (`main.tex:130-145`): `renormLoss_twoCosineAdditiveLoss`,
  `renormLoss_additiveLossNd`, `renormLoss_multiplicativeLossNd`.
- Equations (13)–(16) (`main.tex:180-196`): `gdStep_renormLoss_sq`, `renormLoss_additiveLoss`,
  `renormLoss_multiplicativeLoss`, `boundarySegmentCount_additiveLoss_renorm`,
  `boundarySegmentCount_multiplicativeLoss_renorm`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2406_13971

public section

section GeneralRenormalization

/-- Rescaled objective `f̃(x̃) = f(b • x̃) / ζ` under coordinate scaling `x̃ = b⁻¹ • x`
and loss normalization factor `ζ` (`main.tex:96, 184`). -/
@[expose]
noncomputable def renormLoss {E : Type*} [SMul ℝ E] (f : E → ℝ) (b ζ : ℝ) (x : E) : ℝ :=
  f (b • x) / ζ

@[simp]
theorem renormLoss_apply {E : Type*} [SMul ℝ E] (f : E → ℝ) (b ζ : ℝ) (x : E) :
    renormLoss f b ζ x = f (b • x) / ζ :=
  rfl

theorem renormLoss_def {E : Type*} [SMul ℝ E] (f : E → ℝ) (b ζ : ℝ) :
    renormLoss f b ζ = fun x ↦ f (b • x) / ζ :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient scaling law: `∇ f̃(x) = (b / ζ) • ∇ f(b • x)`. -/
theorem gradient_renormLoss {f : E → ℝ} {b ζ : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (b • x)) :
    gradient (renormLoss f b ζ) x = (b / ζ) • gradient f (b • x) := by
  have hscale : HasFDerivAt (fun y : E ↦ b • y) (b • ContinuousLinearMap.id ℝ E) x :=
    (b • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : E ↦ f (b • y))
      ((InnerProductSpace.toDual ℝ E (gradient f (b • x))).comp
        (b • ContinuousLinearMap.id ℝ E)) x :=
    hf.hasGradientAt.hasFDerivAt.comp x hscale
  have hdiv : HasFDerivAt (fun y : E ↦ ζ⁻¹ * f (b • y))
      (ζ⁻¹ • ((InnerProductSpace.toDual ℝ E (gradient f (b • x))).comp
        (b • ContinuousLinearMap.id ℝ E))) x :=
    hcomp.const_mul ζ⁻¹
  have hdual : (ζ⁻¹ • ((InnerProductSpace.toDual ℝ E (gradient f (b • x))).comp
      (b • ContinuousLinearMap.id ℝ E))) =
      InnerProductSpace.toDual ℝ E ((b / ζ) • gradient f (b • x)) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_right, real_inner_smul_left,
      smul_eq_mul]
    ring
  rw [hdual] at hdiv
  have hfn : (fun y : E ↦ ζ⁻¹ * f (b • y)) = renormLoss f b ζ := by
    ext y
    rw [renormLoss_apply, div_eq_inv_mul]
  rw [hfn] at hdiv
  exact (hasGradientAt_iff_hasFDerivAt.mpr hdiv).gradient

/-- One-step gradient descent conjugacy under rescaling `x̃ = b⁻¹ • x` and
`s̃ = s * ζ / b ^ 2` (`main.tex:98, 186-188`). -/
theorem gdStep_renormLoss {f : E → ℝ} (hf : Differentiable ℝ f) {b ζ : ℝ}
    (hb : b ≠ 0) (hζ : ζ ≠ 0) (s : ℝ) (x : E) :
    gdStep (renormLoss f b ζ) (s * ζ / b ^ 2) (b⁻¹ • x) = b⁻¹ • gdStep f s x := by
  have hbx : b • (b⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
  rw [gdStep_apply, gdStep_apply, gradient_renormLoss (hf (b • (b⁻¹ • x))), hbx,
    smul_smul, smul_sub, smul_smul]
  congr 1; congr 1
  field_simp [hb, hζ]

/-- `k`-step gradient descent trajectory conjugacy `x̃^(k) = b⁻¹ • x^(k)` under rescaling. -/
theorem gdIter_renormLoss {f : E → ℝ} (hf : Differentiable ℝ f) {b ζ : ℝ}
    (hb : b ≠ 0) (hζ : ζ ≠ 0) (s : ℝ) (x₀ : E) (k : ℕ) :
    gdIter (renormLoss f b ζ) (s * ζ / b ^ 2) (b⁻¹ • x₀) k = b⁻¹ • gdIter f s x₀ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [gdIter_succ, gdIter_succ, ih, gdStep_renormLoss hf hb hζ]

/-- Rescaled objective evaluated along the rescaled gradient descent trajectory. -/
theorem renormLoss_gdIter {f : E → ℝ} (hf : Differentiable ℝ f) {b ζ : ℝ}
    (hb : b ≠ 0) (hζ : ζ ≠ 0) (s : ℝ) (x₀ : E) (k : ℕ) :
    renormLoss f b ζ (gdIter (renormLoss f b ζ) (s * ζ / b ^ 2) (b⁻¹ • x₀) k) =
      f (gdIter f s x₀ k) / ζ := by
  rw [gdIter_renormLoss hf hb hζ, renormLoss_apply, smul_smul, mul_inv_cancel₀ hb, one_smul]

/-- Under quadratic-form normalization `ζ = b ^ 2`, the rescaled learning rate `s̃ = s`
is invariant (`main.tex:100, 193`). -/
theorem gdStep_renormLoss_sq {f : E → ℝ} (hf : Differentiable ℝ f) {b : ℝ}
    (hb : b ≠ 0) (s : ℝ) (x : E) :
    gdStep (renormLoss f b (b ^ 2)) s (b⁻¹ • x) = b⁻¹ • gdStep f s x := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hs : s * b ^ 2 / b ^ 2 = s := mul_div_cancel_right₀ s hb2
  simpa [hs] using gdStep_renormLoss hf hb hb2 s x

/-- Trajectory conjugacy `x̃^(k) = b⁻¹ • x^(k)` at the same learning rate `s` when `ζ = b ^ 2`. -/
theorem gdIter_renormLoss_sq {f : E → ℝ} (hf : Differentiable ℝ f) {b : ℝ}
    (hb : b ≠ 0) (s : ℝ) (x₀ : E) (k : ℕ) :
    gdIter (renormLoss f b (b ^ 2)) s (b⁻¹ • x₀) k = b⁻¹ • gdIter f s x₀ k := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hs : s * b ^ 2 / b ^ 2 = s := mul_div_cancel_right₀ s hb2
  simpa [hs] using gdIter_renormLoss hf hb hb2 s x₀ k

private theorem isBoundedTraj_iff_of_smul {f₁ f₂ : E → ℝ} {s₁ s₂ : ℝ} {x₁ x₂ : E} {c : ℝ}
    (hc : c ≠ 0) (hconj : ∀ k : ℕ, gdIter f₁ s₁ x₁ k = c • gdIter f₂ s₂ x₂ k) :
    IsBoundedTraj f₁ s₁ x₁ ↔ IsBoundedTraj f₂ s₂ x₂ := by
  rw [isBoundedTraj_iff_exists_norm_le, isBoundedTraj_iff_exists_norm_le]
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M / ‖c‖, fun k ↦ ?_⟩
    rw [le_div_iff₀' hcnorm]
    simpa [hconj k, norm_smul] using hM k
  · rintro ⟨M, hM⟩
    refine ⟨‖c‖ * M, fun k ↦ ?_⟩
    rw [hconj k, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg c)

/-- Trajectory boundedness is invariant under quadratic-form rescaling `ζ = b ^ 2`
(`main.tex:100, 196`). -/
theorem isBoundedTraj_renormLoss_sq_iff {f : E → ℝ} (hf : Differentiable ℝ f) {b : ℝ}
    (hb : b ≠ 0) (s : ℝ) (x₀ : E) :
    IsBoundedTraj (renormLoss f b (b ^ 2)) s (b⁻¹ • x₀) ↔ IsBoundedTraj f s x₀ :=
  isBoundedTraj_iff_of_smul (inv_ne_zero hb) (gdIter_renormLoss_sq hf hb s x₀)

/-- Coarse-grained boundary segment count `|B_N|` is invariant under quadratic-form
rescaling `ζ = b ^ 2` (`main.tex:100, 196`). -/
theorem boundarySegmentCount_renormLoss_sq {f : E → ℝ} (hf : Differentiable ℝ f) {b : ℝ}
    (hb : b ≠ 0) (x₀ : E) (sMin sMax : ℝ) (N : ℕ) :
    boundarySegmentCount (fun s ↦ ¬IsBoundedTraj (renormLoss f b (b ^ 2)) s (b⁻¹ • x₀))
        sMin sMax N =
      boundarySegmentCount (fun s ↦ ¬IsBoundedTraj f s x₀) sMin sMax N :=
  boundarySegmentCount_congr
    (fun s ↦ not_congr (isBoundedTraj_renormLoss_sq_iff hf hb s x₀)) sMin sMax N

end GeneralRenormalization

section AdditiveRenormalization

/-- Rescaling of the 1D additive cosine-perturbed loss (`main.tex:104, 194`):
`renormLoss (additiveLoss ε lam) b (b ^ 2) x = additiveLoss (ε / b ^ 2) (lam / b) x`. -/
theorem renormLoss_additiveLoss {ε lam b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    renormLoss (additiveLoss ε lam) b (b ^ 2) x = additiveLoss (ε / b ^ 2) (lam / b) x := by
  have harg : 2 * Real.pi * (b * x) / lam = 2 * Real.pi * x / (lam / b) := by
    rw [div_div_eq_mul_div]; ring
  rw [renormLoss_apply, additiveLoss_apply, additiveLoss_apply, smul_eq_mul, harg,
    add_div, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hb), div_mul_eq_mul_div]

/-- Gradient descent trajectory conjugacy for 1D additive cosine-perturbed loss. -/
theorem gdIter_additiveLoss_renorm {ε lam b s x₀ : ℝ} (hb : b ≠ 0) (k : ℕ) :
    gdIter (additiveLoss (ε / b ^ 2) (lam / b)) s (x₀ / b) k =
      gdIter (additiveLoss ε lam) s x₀ k / b := by
  have hfn : renormLoss (additiveLoss ε lam) b (b ^ 2) = additiveLoss (ε / b ^ 2) (lam / b) :=
    funext (renormLoss_additiveLoss hb)
  rw [← hfn, div_eq_inv_mul, ← smul_eq_mul,
    gdIter_renormLoss_sq (differentiable_additiveLoss ε lam) hb s x₀ k,
    smul_eq_mul, inv_mul_eq_div]

/-- Trajectory boundedness invariance under additive perturbation renormalization. -/
theorem isBoundedTraj_additiveLoss_renorm {ε lam b s x₀ : ℝ} (hb : b ≠ 0) :
    IsBoundedTraj (additiveLoss (ε / b ^ 2) (lam / b)) s (x₀ / b) ↔
      IsBoundedTraj (additiveLoss ε lam) s x₀ := by
  refine isBoundedTraj_iff_of_smul (inv_ne_zero hb) fun k ↦ ?_
  rw [gdIter_additiveLoss_renorm hb k, smul_eq_mul, inv_mul_eq_div]

/-- Boundary segment count invariance under additive perturbation renormalization
(`main.tex:100, 196`). -/
theorem boundarySegmentCount_additiveLoss_renorm {ε lam b x₀ sMin sMax : ℝ}
    (hb : b ≠ 0) (N : ℕ) :
    boundarySegmentCount
        (fun s ↦ ¬IsBoundedTraj (additiveLoss (ε / b ^ 2) (lam / b)) s (x₀ / b))
        sMin sMax N =
      boundarySegmentCount (fun s ↦ ¬IsBoundedTraj (additiveLoss ε lam) s x₀) sMin sMax N :=
  boundarySegmentCount_congr
    (fun _ ↦ not_congr (isBoundedTraj_additiveLoss_renorm hb)) sMin sMax N

/-- Invariance of additive roughness `θ₊ = ε / λ²` along the renormalization flow
`(ε, λ) ↦ (ε / b ^ 2, λ / b)` (`main.tex:106-110`). -/
theorem additiveRoughness_renorm {ε lam b : ℝ} (hb : b ≠ 0) :
    additiveRoughness (ε / b ^ 2) (lam / b) = additiveRoughness ε lam := by
  rw [additiveRoughness_apply, additiveRoughness_apply, div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hb)]

/-- Any two parameter pairs `(ε₁, λ₁)` and `(ε₂, λ₂)` with `λ₁ ≠ 0`, `λ₂ ≠ 0`, and equal
additive roughness `θ₊` lie on the same renormalization orbit (`main.tex:106-110`). -/
theorem exists_renorm_of_additiveRoughness_eq {ε₁ lam₁ ε₂ lam₂ : ℝ}
    (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (hθ : additiveRoughness ε₁ lam₁ = additiveRoughness ε₂ lam₂) :
    ∃ b : ℝ, b ≠ 0 ∧ ε₂ = ε₁ / b ^ 2 ∧ lam₂ = lam₁ / b := by
  refine ⟨lam₁ / lam₂, div_ne_zero hlam₁ hlam₂, ?_, ?_⟩
  · rw [additiveRoughness_apply, additiveRoughness_apply] at hθ
    have hε₂ : ε₂ = ε₁ / lam₁ ^ 2 * lam₂ ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 hlam₂)).mp hθ.symm
    rw [hε₂, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]
  · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hlam₁]

/-- Positive-scale orbit witness `0 < b` when `0 < λ₁`, `0 < λ₂`, and `θ₊` agrees. -/
theorem exists_pos_renorm_of_additiveRoughness_eq {ε₁ lam₁ ε₂ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hθ : additiveRoughness ε₁ lam₁ = additiveRoughness ε₂ lam₂) :
    ∃ b : ℝ, 0 < b ∧ ε₂ = ε₁ / b ^ 2 ∧ lam₂ = lam₁ / b := by
  refine ⟨lam₁ / lam₂, div_pos hlam₁ hlam₂, ?_, ?_⟩
  · rw [additiveRoughness_apply, additiveRoughness_apply] at hθ
    have hε₂ : ε₂ = ε₁ / lam₁ ^ 2 * lam₂ ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 hlam₂.ne')).mp hθ.symm
    rw [hε₂, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]
  · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hlam₁.ne']

/-- Orbit completeness for additive roughness: two nondegenerate parameter pairs have equal
`θ₊ = ε / λ²` if and only if they are related by an additive renormalization step. -/
theorem additiveRoughness_eq_iff_exists_renorm {ε₁ lam₁ ε₂ lam₂ : ℝ}
    (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) :
    additiveRoughness ε₁ lam₁ = additiveRoughness ε₂ lam₂ ↔
      ∃ b : ℝ, b ≠ 0 ∧ ε₂ = ε₁ / b ^ 2 ∧ lam₂ = lam₁ / b := by
  constructor
  · exact exists_renorm_of_additiveRoughness_eq hlam₁ hlam₂
  · rintro ⟨b, hb, rfl, rfl⟩
    exact (additiveRoughness_renorm hb).symm

end AdditiveRenormalization

section MultiplicativeRenormalization

/-- Rescaling of the 1D multiplicative cosine-perturbed loss (`main.tex:120-123, 195`):
`renormLoss (multiplicativeLoss ε lam) b (b ^ 2) x = multiplicativeLoss ε (lam / b) x`. -/
theorem renormLoss_multiplicativeLoss {ε lam b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    renormLoss (multiplicativeLoss ε lam) b (b ^ 2) x = multiplicativeLoss ε (lam / b) x := by
  have harg : 2 * Real.pi * (b * x) / lam = 2 * Real.pi * x / (lam / b) := by
    rw [div_div_eq_mul_div]; ring
  rw [renormLoss_apply, multiplicativeLoss_apply, multiplicativeLoss_apply, smul_eq_mul, harg,
    mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hb)]

/-- Gradient descent trajectory conjugacy for 1D multiplicative cosine-perturbed loss. -/
theorem gdIter_multiplicativeLoss_renorm {ε lam b s x₀ : ℝ} (hb : b ≠ 0) (k : ℕ) :
    gdIter (multiplicativeLoss ε (lam / b)) s (x₀ / b) k =
      gdIter (multiplicativeLoss ε lam) s x₀ k / b := by
  have hfn : renormLoss (multiplicativeLoss ε lam) b (b ^ 2) = multiplicativeLoss ε (lam / b) :=
    funext (renormLoss_multiplicativeLoss hb)
  rw [← hfn, div_eq_inv_mul, ← smul_eq_mul,
    gdIter_renormLoss_sq (differentiable_multiplicativeLoss ε lam) hb s x₀ k,
    smul_eq_mul, inv_mul_eq_div]

/-- Trajectory boundedness invariance under multiplicative perturbation renormalization. -/
theorem isBoundedTraj_multiplicativeLoss_renorm {ε lam b s x₀ : ℝ} (hb : b ≠ 0) :
    IsBoundedTraj (multiplicativeLoss ε (lam / b)) s (x₀ / b) ↔
      IsBoundedTraj (multiplicativeLoss ε lam) s x₀ := by
  refine isBoundedTraj_iff_of_smul (inv_ne_zero hb) fun k ↦ ?_
  rw [gdIter_multiplicativeLoss_renorm hb k, smul_eq_mul, inv_mul_eq_div]

/-- Boundary segment count invariance under multiplicative perturbation renormalization
(`main.tex:120-123, 196`). -/
theorem boundarySegmentCount_multiplicativeLoss_renorm {ε lam b x₀ sMin sMax : ℝ}
    (hb : b ≠ 0) (N : ℕ) :
    boundarySegmentCount
        (fun s ↦ ¬IsBoundedTraj (multiplicativeLoss ε (lam / b)) s (x₀ / b))
        sMin sMax N =
      boundarySegmentCount
        (fun s ↦ ¬IsBoundedTraj (multiplicativeLoss ε lam) s x₀) sMin sMax N :=
  boundarySegmentCount_congr
    (fun _ ↦ not_congr (isBoundedTraj_multiplicativeLoss_renorm hb)) sMin sMax N

/-- Invariance of multiplicative roughness `θ_× = ε` along any renormalization step
`(ε, λ) ↦ (ε', λ')` with `ε' = ε` (`main.tex:120-123`). -/
theorem multiplicativeRoughness_renorm {ε ε' : ℝ} (hε : ε' = ε) :
    multiplicativeRoughness ε' = multiplicativeRoughness ε := by
  rw [hε]

/-- Any two parameter pairs `(ε₁, λ₁)` and `(ε₂, λ₂)` with `λ₁ ≠ 0`, `λ₂ ≠ 0`, and equal
multiplicative roughness `θ_× = ε` lie on the same renormalization orbit (`main.tex:120-123`). -/
theorem exists_renorm_of_multiplicativeRoughness_eq {ε₁ lam₁ ε₂ lam₂ : ℝ}
    (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (hθ : multiplicativeRoughness ε₁ = multiplicativeRoughness ε₂) :
    ∃ b : ℝ, b ≠ 0 ∧ ε₂ = ε₁ ∧ lam₂ = lam₁ / b := by
  refine ⟨lam₁ / lam₂, div_ne_zero hlam₁ hlam₂, ?_, ?_⟩
  · simpa [multiplicativeRoughness_apply] using hθ.symm
  · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hlam₁]

/-- Positive-scale orbit witness `0 < b` when `0 < λ₁`, `0 < λ₂`, and `θ_×` agrees. -/
theorem exists_pos_renorm_of_multiplicativeRoughness_eq {ε₁ lam₁ ε₂ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hθ : multiplicativeRoughness ε₁ = multiplicativeRoughness ε₂) :
    ∃ b : ℝ, 0 < b ∧ ε₂ = ε₁ ∧ lam₂ = lam₁ / b := by
  refine ⟨lam₁ / lam₂, div_pos hlam₁ hlam₂, ?_, ?_⟩
  · simpa [multiplicativeRoughness_apply] using hθ.symm
  · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hlam₁.ne']

/-- Orbit completeness for multiplicative roughness: two nondegenerate parameter pairs have
equal `θ_× = ε` if and only if they are related by a multiplicative renormalization step. -/
theorem multiplicativeRoughness_eq_iff_exists_renorm {ε₁ lam₁ ε₂ lam₂ : ℝ}
    (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) :
    multiplicativeRoughness ε₁ = multiplicativeRoughness ε₂ ↔
      ∃ b : ℝ, b ≠ 0 ∧ ε₂ = ε₁ ∧ lam₂ = lam₁ / b := by
  constructor
  · exact exists_renorm_of_multiplicativeRoughness_eq hlam₁ hlam₂
  · rintro ⟨_, _, rfl, _⟩
    rfl

end MultiplicativeRenormalization

section MultiScaleAndHighDimRenormalization

/-- Rescaling of the two-frequency additive cosine-perturbed loss (`main.tex:130-132`). -/
theorem renormLoss_twoCosineAdditiveLoss {ε₁ lam₁ ε₂ lam₂ b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    renormLoss (twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂) b (b ^ 2) x =
      twoCosineAdditiveLoss (ε₁ / b ^ 2) (lam₁ / b) (ε₂ / b ^ 2) (lam₂ / b) x := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have harg₁ : 2 * Real.pi * (b * x) / lam₁ = 2 * Real.pi * x / (lam₁ / b) := by
    rw [div_div_eq_mul_div]; ring
  have harg₂ : 2 * Real.pi * (b * x) / lam₂ = 2 * Real.pi * x / (lam₂ / b) := by
    rw [div_div_eq_mul_div]; ring
  rw [renormLoss_apply, twoCosineAdditiveLoss_apply, twoCosineAdditiveLoss_apply, smul_eq_mul,
    harg₁, harg₂, add_div, add_div, mul_pow, mul_div_cancel_left₀ _ hb2,
    div_mul_eq_mul_div, div_mul_eq_mul_div]

/-- Trajectory conjugacy for two-frequency additive cosine-perturbed loss. -/
theorem gdIter_twoCosineAdditiveLoss_renorm {ε₁ lam₁ ε₂ lam₂ b s x₀ : ℝ}
    (hb : b ≠ 0) (k : ℕ) :
    gdIter (twoCosineAdditiveLoss (ε₁ / b ^ 2) (lam₁ / b) (ε₂ / b ^ 2) (lam₂ / b))
        s (x₀ / b) k =
      gdIter (twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂) s x₀ k / b := by
  have hfn : renormLoss (twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂) b (b ^ 2) =
      twoCosineAdditiveLoss (ε₁ / b ^ 2) (lam₁ / b) (ε₂ / b ^ 2) (lam₂ / b) :=
    funext (renormLoss_twoCosineAdditiveLoss hb)
  rw [← hfn, div_eq_inv_mul, ← smul_eq_mul,
    gdIter_renormLoss_sq (differentiable_twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂) hb s x₀ k,
    smul_eq_mul, inv_mul_eq_div]

/-- Trajectory boundedness invariance under two-frequency additive renormalization
(`main.tex:130-132`). -/
theorem isBoundedTraj_twoCosineAdditiveLoss_renorm {ε₁ lam₁ ε₂ lam₂ b s x₀ : ℝ}
    (hb : b ≠ 0) :
    IsBoundedTraj (twoCosineAdditiveLoss (ε₁ / b ^ 2) (lam₁ / b) (ε₂ / b ^ 2) (lam₂ / b))
        s (x₀ / b) ↔
      IsBoundedTraj (twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂) s x₀ := by
  refine isBoundedTraj_iff_of_smul (inv_ne_zero hb) fun k ↦ ?_
  rw [gdIter_twoCosineAdditiveLoss_renorm hb k, smul_eq_mul, inv_mul_eq_div]

/-- Rescaling of the `d`-dimensional additive cosine-perturbed loss (`main.tex:139`). -/
theorem renormLoss_additiveLossNd {d : ℕ} {ε lam b : ℝ} (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    renormLoss (additiveLossNd ε lam) b (b ^ 2) x = additiveLossNd (ε / b ^ 2) (lam / b) x := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hsq : (∑ i : Fin d, (b • x) i ^ 2) = b ^ 2 * ∑ i : Fin d, x i ^ 2 := by
    simp_rw [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hcos : (∑ i : Fin d, Real.cos (2 * Real.pi * (b • x) i / lam)) =
      ∑ i : Fin d, Real.cos (2 * Real.pi * x i / (lam / b)) := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg Real.cos ?_
    rw [PiLp.smul_apply, smul_eq_mul, div_div_eq_mul_div]; ring
  rw [renormLoss_apply, additiveLossNd_apply, additiveLossNd_apply, hsq, hcos, add_div,
    mul_div_cancel_left₀ _ hb2, div_mul_eq_mul_div]

/-- Trajectory conjugacy for `d`-dimensional additive cosine-perturbed loss. -/
theorem gdIter_additiveLossNd_renorm {d : ℕ} {ε lam b s : ℝ} (hb : b ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    gdIter (additiveLossNd (d := d) (ε / b ^ 2) (lam / b)) s (b⁻¹ • x₀) k =
      b⁻¹ • gdIter (additiveLossNd (d := d) ε lam) s x₀ k := by
  have hfn : renormLoss (additiveLossNd (d := d) ε lam) b (b ^ 2) =
      additiveLossNd (d := d) (ε / b ^ 2) (lam / b) :=
    funext (renormLoss_additiveLossNd (d := d) hb)
  rw [← hfn, gdIter_renormLoss_sq (differentiable_additiveLossNd d ε lam) hb s x₀ k]

/-- Trajectory boundedness invariance under `d`-dimensional additive renormalization
(`main.tex:139`). -/
theorem isBoundedTraj_additiveLossNd_renorm {d : ℕ} {ε lam b s : ℝ} (hb : b ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsBoundedTraj (additiveLossNd (ε / b ^ 2) (lam / b)) s (b⁻¹ • x₀) ↔
      IsBoundedTraj (additiveLossNd ε lam) s x₀ :=
  isBoundedTraj_iff_of_smul (inv_ne_zero hb) (gdIter_additiveLossNd_renorm hb x₀)

/-- Rescaling of the `d`-dimensional multiplicative cosine-perturbed loss (`main.tex:143`). -/
theorem renormLoss_multiplicativeLossNd {d : ℕ} {ε lam b : ℝ} (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    renormLoss (multiplicativeLossNd ε lam) b (b ^ 2) x = multiplicativeLossNd ε (lam / b) x := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hsq : (∑ i : Fin d, (b • x) i ^ 2) = b ^ 2 * ∑ i : Fin d, x i ^ 2 := by
    simp_rw [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hcos : (∑ i : Fin d, Real.cos (2 * Real.pi * (b • x) i / lam)) =
      ∑ i : Fin d, Real.cos (2 * Real.pi * x i / (lam / b)) := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg Real.cos ?_
    rw [PiLp.smul_apply, smul_eq_mul, div_div_eq_mul_div]; ring
  rw [renormLoss_apply, multiplicativeLossNd_apply, multiplicativeLossNd_apply, hsq, hcos,
    mul_left_comm, mul_div_cancel_left₀ _ hb2]

/-- Trajectory conjugacy for `d`-dimensional multiplicative cosine-perturbed loss. -/
theorem gdIter_multiplicativeLossNd_renorm {d : ℕ} {ε lam b s : ℝ} (hb : b ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    gdIter (multiplicativeLossNd (d := d) ε (lam / b)) s (b⁻¹ • x₀) k =
      b⁻¹ • gdIter (multiplicativeLossNd (d := d) ε lam) s x₀ k := by
  have hfn : renormLoss (multiplicativeLossNd (d := d) ε lam) b (b ^ 2) =
      multiplicativeLossNd (d := d) ε (lam / b) :=
    funext (renormLoss_multiplicativeLossNd (d := d) hb)
  rw [← hfn, gdIter_renormLoss_sq (differentiable_multiplicativeLossNd d ε lam) hb s x₀ k]

/-- Trajectory boundedness invariance under `d`-dimensional multiplicative renormalization
(`main.tex:143`). -/
theorem isBoundedTraj_multiplicativeLossNd_renorm {d : ℕ} {ε lam b s : ℝ} (hb : b ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsBoundedTraj (multiplicativeLossNd ε (lam / b)) s (b⁻¹ • x₀) ↔
      IsBoundedTraj (multiplicativeLossNd ε lam) s x₀ :=
  isBoundedTraj_iff_of_smul (inv_ne_zero hb) (gdIter_multiplicativeLossNd_renorm hb x₀)

end MultiScaleAndHighDimRenormalization

end

end Papers.arxiv_2406_13971
