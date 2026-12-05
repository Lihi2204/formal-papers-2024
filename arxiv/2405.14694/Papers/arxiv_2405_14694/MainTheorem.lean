module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee A. Joshi, Vinayak M. Sholapurkar,
   "Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak
   spaces", arXiv:2405.14694v1, https://arxiv.org/abs/2405.14694v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14694.DeBrangesRovnyakHyperexpansive
public import Papers.arxiv_2405_14694.DirichletShift

/-!
# Equality of Weighted Dirichlet Spaces $D(\mu)$ and de Branges–Rovnyak Spaces $\mathcal{H}(b)$

Formalizes the main theorem of Joshi and Sholapurkar (`arXiv:2405.14694`, Theorem 1.3 / Section 4,
`\label{t1}`), Examples 4.1 and 4.2 (lines 496–506), and Corollary 1.2 (`\label{c1}`,
Chevrot–Guillot–Ransford boundary characterization), together with compiling counterexamples
documenting the compiled-source discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2405.14694».SameHilbertSubspaceOfHardy`: equality $D(\mu) = \mathcal{H}(b)$ as
  Hilbert subspaces of $H^2(\mathbb{T})$ with equality of norms.
* `Papers.«arxiv-2405.14694».dirichletIsoDeBrangesRovnyak`: canonical unitary isomorphism
  $D(\mu) \simeq_{li} \mathcal{H}(b)$ intertwining $M_z$ and $S|_{\mathcal{H}(b)}$.
* `Papers.«arxiv-2405.14694».dirichletASq`,
  `Papers.«arxiv-2405.14694».dirichletB`: explicit formulas for $|A_\lambda|^2$ and $B_\lambda$.
* `Papers.«arxiv-2405.14694».sameHilbertSubspaceOfHardy_iff`: Theorem 1.3 (`\label{t1}`),
  characterizing $D(\mu) = \mathcal{H}(b)$ with equality of norms for finite positive Borel
  measures $\mu$ supported on $\overline{\mathbb{D}}$.
* `Papers.«arxiv-2405.14694».example_delta_zero`,
  `Papers.«arxiv-2405.14694».example_delta_half`: Examples 4.1 and 4.2 for $\mu = \delta_0$ and
  $\mu = \delta_{1/2}$.
* `Papers.«arxiv-2405.14694».sameHilbertSubspaceOfHardy_circle_iff`: Corollary 1.2 (`\label{c1}`),
  deducing the boundary-measure characterization on $\mathbb{T}$ from Theorem 1.3.

## Source correspondence

* `CH_operators_and_deBR_spaces.tex` (Section 1 & Section 4,
  Theorem 1.3, `\label{t1}`, lines 194–200 and 441–494):
  - `SameHilbertSubspaceOfHardy`, `dirichletIsoDeBrangesRovnyak`, `dirichletASq`, `dirichletB`,
    `sameHilbertSubspaceOfHardy_iff`.
* `CH_operators_and_deBR_spaces.tex` (Section 4, Examples 4.1 and
  4.2, lines 496–506):
  - `example_delta_zero`, `example_delta_half`.
* `CH_operators_and_deBR_spaces.tex` (Section 1 & Section 4,
  Corollary 1.2, `\label{c1}`, lines 189–191 and 511–528):
  - `sameHilbertSubspaceOfHardy_circle_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_14694

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma one_sub_mul_ne_zero_of_norm_lt_one {β z : ℂ} (hβ : ‖β‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - β * z ≠ 0 := by
  intro h0
  have h1 : ‖β * z‖ = 1 := by rw [← sub_eq_zero.mp h0]; exact norm_one
  rw [norm_mul] at h1
  nlinarith [norm_nonneg β, norm_nonneg z]

section SubspaceEquality

/-- Equality `D(μ) = ℋ(b)` with equality of norms as Hilbert subspaces of `TauCeti.HardySpace`. -/
@[expose] def SameHilbertSubspaceOfHardy (μ : MeasureTheory.Measure ℂ)
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) : Prop :=
  (∀ f : TauCeti.HardySpace,
    IsInDirichletSpace μ f ↔ f ∈ LinearMap.range (defectSqrtOp b).toLinearMap) ∧
  ∀ (f : TauCeti.HardySpace) (hfD : IsInDirichletSpace μ f)
    (hfb : f ∈ LinearMap.range (defectSqrtOp b).toLinearMap),
    ‖(⟨f, hfD⟩ : DirichletMeasureSpace μ hμ)‖ =
      ‖(⟨f, hfb⟩ : DeBrangesRovnyakSpace b hb)‖

/-- Definitional unfolding of `SameHilbertSubspaceOfHardy`. -/
theorem sameHilbertSubspaceOfHardy_def (μ : MeasureTheory.Measure ℂ)
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    SameHilbertSubspaceOfHardy μ hμ b hb =
      ((∀ f : TauCeti.HardySpace,
        IsInDirichletSpace μ f ↔ f ∈ LinearMap.range (defectSqrtOp b).toLinearMap) ∧
      ∀ (f : TauCeti.HardySpace) (hfD : IsInDirichletSpace μ f)
        (hfb : f ∈ LinearMap.range (defectSqrtOp b).toLinearMap),
        ‖(⟨f, hfD⟩ : DirichletMeasureSpace μ hμ)‖ =
          ‖(⟨f, hfb⟩ : DeBrangesRovnyakSpace b hb)‖) := rfl

/-- Equality of norms on `D(μ)` and `ℋ(b)` implies equality of complex inner products by
polarization. -/
theorem inner_eq_of_sameHilbertSubspaceOfHardy {μ : MeasureTheory.Measure ℂ}
    {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    (hsame : SameHilbertSubspaceOfHardy μ hμ b hb)
    (f g : DirichletMeasureSpace μ hμ) :
    ⟪f, g⟫_ℂ =
      ⟪(⟨f.1, (hsame.1 f.1).mp f.2⟩ : DeBrangesRovnyakSpace b hb),
        (⟨g.1, (hsame.1 g.1).mp g.2⟩ : DeBrangesRovnyakSpace b hb)⟫_ℂ := by
  let fb : DeBrangesRovnyakSpace b hb := ⟨f.1, (hsame.1 f.1).mp f.2⟩
  let gb : DeBrangesRovnyakSpace b hb := ⟨g.1, (hsame.1 g.1).mp g.2⟩
  have hnorm (u : DirichletMeasureSpace μ hμ) :
      ‖u‖ = ‖(⟨u.1, (hsame.1 u.1).mp u.2⟩ : DeBrangesRovnyakSpace b hb)‖ :=
    hsame.2 u.1 u.2 ((hsame.1 u.1).mp u.2)
  have hadd : (⟨(f + g).1, (hsame.1 (f + g).1).mp (f + g).2⟩ : DeBrangesRovnyakSpace b hb) =
      fb + gb := DeBrangesRovnyakSpace.ext rfl
  have hsub : (⟨(f - g).1, (hsame.1 (f - g).1).mp (f - g).2⟩ : DeBrangesRovnyakSpace b hb) =
      fb - gb := DeBrangesRovnyakSpace.ext rfl
  have hIadd : (⟨(f + Complex.I • g).1, (hsame.1 (f + Complex.I • g).1).mp
      (f + Complex.I • g).2⟩ : DeBrangesRovnyakSpace b hb) = fb + Complex.I • gb :=
    DeBrangesRovnyakSpace.ext rfl
  have hIsub : (⟨(f - Complex.I • g).1, (hsame.1 (f - Complex.I • g).1).mp
      (f - Complex.I • g).2⟩ : DeBrangesRovnyakSpace b hb) = fb - Complex.I • gb :=
    DeBrangesRovnyakSpace.ext rfl
  rw [inner_eq_sum_norm_sq_div_four f g, inner_eq_sum_norm_sq_div_four fb gb]
  simp only [RCLike.I_to_complex]
  rw [hnorm (f + g), hadd, hnorm (f - g), hsub,
    hnorm (f + Complex.I • g), hIadd, hnorm (f - Complex.I • g), hIsub]

/-- Canonical unitary isomorphism `D(μ) ≃ₗᵢ[ℂ] ℋ(b)` induced by `SameHilbertSubspaceOfHardy`. -/
@[expose] def dirichletIsoDeBrangesRovnyak {μ : MeasureTheory.Measure ℂ}
    {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    (hsame : SameHilbertSubspaceOfHardy μ hμ b hb) :
    DirichletMeasureSpace μ hμ ≃ₗᵢ[ℂ] DeBrangesRovnyakSpace b hb where
  toFun f := ⟨f.1, (hsame.1 f.1).mp f.2⟩
  invFun g := ⟨g.1, (hsame.1 g.1).mpr g.2⟩
  left_inv _ := DirichletMeasureSpace.ext rfl
  right_inv _ := DeBrangesRovnyakSpace.ext rfl
  map_add' _ _ := DeBrangesRovnyakSpace.ext rfl
  map_smul' _ _ := DeBrangesRovnyakSpace.ext rfl
  norm_map' f := (hsame.2 f.1 f.2 ((hsame.1 f.1).mp f.2)).symm

@[simp]
theorem coe_dirichletIsoDeBrangesRovnyak_apply {μ : MeasureTheory.Measure ℂ}
    {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    (hsame : SameHilbertSubspaceOfHardy μ hμ b hb) (f : DirichletMeasureSpace μ hμ) :
    (dirichletIsoDeBrangesRovnyak hsame f : TauCeti.HardySpace) =
      (f : TauCeti.HardySpace) := rfl

@[simp]
theorem coe_dirichletIsoDeBrangesRovnyak_symm_apply {μ : MeasureTheory.Measure ℂ}
    {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    (hsame : SameHilbertSubspaceOfHardy μ hμ b hb) (g : DeBrangesRovnyakSpace b hb) :
    ((dirichletIsoDeBrangesRovnyak hsame).symm g : TauCeti.HardySpace) =
      (g : TauCeti.HardySpace) := rfl

private lemma dirichletIsoDeBrangesRovnyak_intertwines_shift {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    (hne : IsNonExtremeSymbol b) (hsame : SameHilbertSubspaceOfHardy μ hμ b hb)
    (f : DirichletMeasureSpace μ hμ) :
    dirichletIsoDeBrangesRovnyak hsame (dirichletShift hμ f) =
      deBrangesRovnyakShift b hb hne (dirichletIsoDeBrangesRovnyak hsame f) :=
  DeBrangesRovnyakSpace.ext
    ((coe_dirichletShift_apply hμ f).trans
      (coe_deBrangesRovnyakShift_apply b hb hne (dirichletIsoDeBrangesRovnyak hsame f)).symm)

private lemma isCompletelyHyperexpansive_deBrangesRovnyakShift_of_sameHilbertSubspace
    {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    (hne : IsNonExtremeSymbol b) (hsame : SameHilbertSubspaceOfHardy μ hμ b hb) :
    IsCompletelyHyperexpansive (deBrangesRovnyakShift b hb hne) := by
  let U := dirichletIsoDeBrangesRovnyak hsame
  have hpow (i : ℕ) (g : DeBrangesRovnyakSpace b hb) :
      ((deBrangesRovnyakShift b hb hne ^ i) g : H2) =
        ((dirichletShift hμ ^ i) (U.symm g) : H2) := by
    induction i with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change (deBrangesRovnyakShift b hb hne ((deBrangesRovnyakShift b hb hne ^ k) g) : H2) =
        (dirichletShift hμ ((dirichletShift hμ ^ k) (U.symm g)) : H2)
      rw [coe_deBrangesRovnyakShift_apply, coe_dirichletShift_apply, ih]
  have hnorm_pow (i : ℕ) (g : DeBrangesRovnyakSpace b hb) :
      ‖(deBrangesRovnyakShift b hb hne ^ i) g‖ =
        ‖(dirichletShift hμ ^ i) (U.symm g)‖ := by
    have heq : (deBrangesRovnyakShift b hb hne ^ i) g =
        U ((dirichletShift hμ ^ i) (U.symm g)) :=
      DeBrangesRovnyakSpace.ext (hpow i g)
    rw [heq, U.norm_map]
  intro n hn g
  have hche := isCompletelyHyperexpansive_dirichletShift hμ n hn (U.symm g)
  rw [re_inner_hyperexpansiveForm_self] at hche
  rw [re_inner_hyperexpansiveForm_self]
  simp_rw [hnorm_pow]
  exact hche

private lemma range_defectOperator_deBrangesRovnyakShift_eq_map
    {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    (hne : IsNonExtremeSymbol b) (hsame : SameHilbertSubspaceOfHardy μ hμ b hb) :
    LinearMap.range (defectOperator (deBrangesRovnyakShift b hb hne)).toLinearMap =
      (LinearMap.range (defectOperator (dirichletShift hμ)).toLinearMap).map
        (dirichletIsoDeBrangesRovnyak hsame).toLinearEquiv.toLinearMap := by
  let U := dirichletIsoDeBrangesRovnyak hsame
  let M := dirichletShift hμ
  let T := deBrangesRovnyakShift b hb hne
  have hadj (f : DirichletMeasureSpace μ hμ) :
      U (ContinuousLinearMap.adjoint M f) = ContinuousLinearMap.adjoint T (U f) := by
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← U.apply_symm_apply y,
      U.inner_map_map, ContinuousLinearMap.adjoint_inner_right,
      ← U.inner_map_map (M (U.symm y)) f]
    exact congrArg (fun z ↦ ⟪z, U f⟫_ℂ)
      (dirichletIsoDeBrangesRovnyak_intertwines_shift hne hsame (U.symm y))
  have hdef (f : DirichletMeasureSpace μ hμ) :
      U (defectOperator M f) = defectOperator T (U f) := by
    rw [defectOperator_def, defectOperator_def, sub_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      map_sub, ← dirichletIsoDeBrangesRovnyak_intertwines_shift hne hsame, hadj]
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_map]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨defectOperator M (U.symm g), ⟨U.symm g, rfl⟩, ?_⟩
    change U (defectOperator M (U.symm g)) = defectOperator T g
    rw [hdef, U.apply_symm_apply]
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨U f, (hdef f).symm⟩

private lemma finrank_range_defectOperator_eq_of_sameHilbertSubspace
    {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    (hne : IsNonExtremeSymbol b) (hsame : SameHilbertSubspaceOfHardy μ hμ b hb) :
    Module.finrank ℂ
        (LinearMap.range (defectOperator (dirichletShift hμ)).toLinearMap) =
      Module.finrank ℂ
        (LinearMap.range (defectOperator (deBrangesRovnyakShift b hb hne)).toLinearMap) := by
  rw [range_defectOperator_deBrangesRovnyakShift_eq_map hne hsame]
  exact (LinearEquiv.finrank_map_eq (dirichletIsoDeBrangesRovnyak hsame).toLinearEquiv _).symm

end SubspaceEquality

section MainTheoremParameters

/-- The squared modulus `|A_λ|^2` in Theorem 1.3 (`\label{t1}`) for `α ≠ 0` and
`λ ∈ Metric.closedBall (0 : ℂ) 1` (with repaired `λ = 0` value `‖α‖^2 / (1 + ‖α‖^2)`). -/
@[expose] def dirichletASq (α lam : ℂ) : ℝ :=
  if lam = 0 then
    ‖α‖ ^ 2 / (1 + ‖α‖ ^ 2)
  else
    (‖α‖ ^ 2 / (2 * ‖lam‖ ^ 2)) *
      ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) -
        Real.sqrt ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) ^ 2 - 4 * ‖lam‖ ^ 2))

/-- Definitional unfolding of `dirichletASq`. -/
theorem dirichletASq_def (α lam : ℂ) :
    dirichletASq α lam =
      if lam = 0 then
        ‖α‖ ^ 2 / (1 + ‖α‖ ^ 2)
      else
        (‖α‖ ^ 2 / (2 * ‖lam‖ ^ 2)) *
          ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) -
            Real.sqrt ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) ^ 2 - 4 * ‖lam‖ ^ 2)) := rfl

/-- The denominator parameter `B_λ = (|A_λ|^2 / |α|^2) * \overline{λ}` in Theorem 1.3. -/
@[expose] def dirichletB (α lam : ℂ) : ℂ :=
  ((dirichletASq α lam / ‖α‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ lam

/-- Definitional unfolding of `dirichletB`. -/
theorem dirichletB_def (α lam : ℂ) :
    dirichletB α lam = ((dirichletASq α lam / ‖α‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ lam := rfl

/-- Helper rational-quadratic root ratio `|A_λ|^2 / |α|^2` for `α ≠ 0` and
`λ ∈ Metric.closedBall (0 : ℂ) 1`. -/
@[expose] def dirichletRatio (α lam : ℂ) : ℝ :=
  2 / ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) +
    Real.sqrt ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) ^ 2 - 4 * ‖lam‖ ^ 2))

/-- Definitional unfolding of `dirichletRatio`. -/
theorem dirichletRatio_def (α lam : ℂ) :
    dirichletRatio α lam =
      2 / ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) +
        Real.sqrt ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) ^ 2 - 4 * ‖lam‖ ^ 2)) := rfl

/-- Positivity of the discriminant `(1 + |α|^2 + |λ|^2)^2 - 4 |λ|^2` for `α ≠ 0` and `|λ| ≤ 1`. -/
theorem dirichletDisc_pos {α lam : ℂ} (hα : α ≠ 0)
    (hlam : lam ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < (1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) ^ 2 - 4 * ‖lam‖ ^ 2 := by
  have hlam1 : ‖lam‖ ≤ 1 := mem_closedBall_zero_iff.mp hlam
  have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  have hlam_sq : ‖lam‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg lam]
  have hid : (1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) ^ 2 - 4 * ‖lam‖ ^ 2 =
      (1 - ‖lam‖ ^ 2) ^ 2 + 2 * ‖α‖ ^ 2 * (1 + ‖lam‖ ^ 2) + ‖α‖ ^ 4 := by ring
  rw [hid]
  positivity

/-- Positivity of `dirichletRatio α lam` for `α ≠ 0` and `lam ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem dirichletRatio_pos {α lam : ℂ} (hα : α ≠ 0)
    (hlam : lam ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < dirichletRatio α lam := by
  dsimp only [dirichletRatio]
  have hD := dirichletDisc_pos hα hlam
  positivity [Real.sqrt_nonneg ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) ^ 2 - 4 * ‖lam‖ ^ 2)]

/-- Factorization `dirichletASq α lam = ‖α‖^2 * dirichletRatio α lam`. -/
theorem dirichletASq_eq_mul_dirichletRatio {α lam : ℂ} (hα : α ≠ 0)
    (hlam : lam ∈ Metric.closedBall (0 : ℂ) 1) :
    dirichletASq α lam = ‖α‖ ^ 2 * dirichletRatio α lam := by
  unfold dirichletASq dirichletRatio
  split_ifs with h0
  · subst h0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_zero, sub_zero]
    rw [Real.sqrt_sq (by positivity)]
    have hpos : 0 < 1 + ‖α‖ ^ 2 := by positivity
    field_simp [hpos.ne']
    ring
  · set S : ℝ := 1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2
    set D : ℝ := S ^ 2 - 4 * ‖lam‖ ^ 2
    have hD : 0 < D := dirichletDisc_pos hα hlam
    have hlam_ne : ‖lam‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hsum_pos : 0 < S + Real.sqrt D := by positivity [Real.sqrt_nonneg D]
    have hconj : (S - Real.sqrt D) * (S + Real.sqrt D) = 4 * ‖lam‖ ^ 2 := by
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
      dsimp [D] at hsq
      nlinarith
    field_simp [hlam_ne, hsum_pos.ne']
    nlinarith

/-- Factorization `dirichletB α lam = dirichletRatio α lam * \overline{λ}`. -/
theorem dirichletB_eq_dirichletRatio_mul {α lam : ℂ} (hα : α ≠ 0)
    (hlam : lam ∈ Metric.closedBall (0 : ℂ) 1) :
    dirichletB α lam = (dirichletRatio α lam : ℂ) * starRingEnd ℂ lam := by
  unfold dirichletB
  rw [dirichletASq_eq_mul_dirichletRatio hα hlam]
  have hα_ne : ‖α‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hα)).ne'
  rw [mul_div_cancel_left₀ _ hα_ne]

/-- Positivity of `dirichletASq α lam` for `α ≠ 0` and `lam ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem dirichletASq_pos {α lam : ℂ} (hα : α ≠ 0)
    (hlam : lam ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < dirichletASq α lam := by
  rw [dirichletASq_eq_mul_dirichletRatio hα hlam]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hα)) (dirichletRatio_pos hα hlam)

/-- Strict contractivity `‖dirichletB α lam‖ < 1` for `α ≠ 0` and
`lam ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem norm_dirichletB_lt_one {α lam : ℂ} (hα : α ≠ 0)
    (hlam : lam ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖dirichletB α lam‖ < 1 := by
  rw [dirichletB_eq_dirichletRatio_mul hα hlam, norm_mul,
    Complex.norm_of_nonneg (dirichletRatio_pos hα hlam).le, Complex.norm_conj]
  dsimp only [dirichletRatio]
  have hlam1 : ‖lam‖ ≤ 1 := mem_closedBall_zero_iff.mp hlam
  have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  have hD : 0 < (1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) ^ 2 - 4 * ‖lam‖ ^ 2 := dirichletDisc_pos hα hlam
  have hsqrt_pos : 0 < Real.sqrt ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) ^ 2 - 4 * ‖lam‖ ^ 2) :=
    Real.sqrt_pos.mpr hD
  have hden_pos : 0 < (1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) +
      Real.sqrt ((1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) ^ 2 - 4 * ‖lam‖ ^ 2) := by positivity
  rw [div_mul_eq_mul_div, div_lt_one hden_pos]
  nlinarith [sq_nonneg (1 - ‖lam‖)]

/-- Quadratic equation satisfied by `dirichletRatio α lam`. -/
theorem dirichletRatio_quad {α lam : ℂ} (hα : α ≠ 0)
    (hlam : lam ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖lam‖ ^ 2 * (dirichletRatio α lam) ^ 2 -
      (1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) * dirichletRatio α lam + 1 = 0 := by
  dsimp only [dirichletRatio]
  set S : ℝ := 1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2
  set D : ℝ := S ^ 2 - 4 * ‖lam‖ ^ 2
  have hD : 0 < D := dirichletDisc_pos hα hlam
  have hsum_pos : 0 < S + Real.sqrt D := by positivity [Real.sqrt_nonneg D]
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  dsimp [D] at hsq
  field_simp [hsum_pos.ne']
  nlinarith

end MainTheoremParameters

section Theorem1_3_Proof

/-- Zero-measure base case of Theorem 1.3: `D(0) = ℋ(b)` with equality of norms iff `b = 0`. -/
theorem sameHilbertSubspaceOfHardy_zero_iff (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    SameHilbertSubspaceOfHardy (0 : MeasureTheory.Measure ℂ) (by simp) b hb ↔ b = 0 := by
  constructor
  · intro hsame
    apply Subtype.ext
    apply TauCeti.eq_of_eqOn_diskFunction_toeplitz b.property (zero_mem HInfty)
    intro w hw
    let kw := TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩
    have hkw_D : IsInDirichletSpace (0 : MeasureTheory.Measure ℂ) kw :=
      ⟨by simp, integrable_zero_measure⟩
    have hkw_norm :
        ‖(⟨kw, hkw_D⟩ : DirichletMeasureSpace (0 : MeasureTheory.Measure ℂ) (by simp))‖ =
          ‖kw‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_dirichletMeasureSpace_sq]; simp
    have hkw_b : kw ∈ LinearMap.range (defectSqrtOp b).toLinearMap := (hsame.1 kw).mp hkw_D
    have hnorm_eq := hsame.2 kw hkw_D hkw_b
    rw [hkw_norm] at hnorm_eq
    have hrep : ⟪deBrangesRovnyakKernel b hb ⟨w, hw⟩,
        (⟨kw, hkw_b⟩ : DeBrangesRovnyakSpace b hb)⟫_ℂ = kw.diskFunction w :=
      inner_deBrangesRovnyakKernel b hb ⟨w, hw⟩ ⟨kw, hkw_b⟩
    have hcs : ‖kw‖ ^ 4 ≤ ‖deBrangesRovnyakKernel b hb ⟨w, hw⟩‖ ^ 2 * ‖kw‖ ^ 2 := by
      have h1 : ‖kw‖ ^ 2 = ‖kw.diskFunction w‖ := by
        rw [← TauCeti.HardySpace.inner_reproducingKernel ⟨w, hw⟩ kw,
          inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
      have h2 : ‖kw.diskFunction w‖ ≤ ‖deBrangesRovnyakKernel b hb ⟨w, hw⟩‖ * ‖kw‖ := by
        rw [← hrep]
        exact (norm_inner_le_norm _ _).trans_eq (by rw [← hnorm_eq])
      have h3 : ‖kw‖ ^ 4 = (‖kw‖ ^ 2) ^ 2 := by ring
      have h4 : (‖deBrangesRovnyakKernel b hb ⟨w, hw⟩‖ * ‖kw‖) ^ 2 =
          ‖deBrangesRovnyakKernel b hb ⟨w, hw⟩‖ ^ 2 * ‖kw‖ ^ 2 := by ring
      rw [h3, ← h4]
      exact pow_le_pow_left₀ (sq_nonneg _) (h1.trans_le h2) 2
    rw [norm_deBrangesRovnyakKernel_sq b hb ⟨w, hw⟩] at hcs
    have hkw_sq : ‖kw‖ ^ 2 = (1 - ‖w‖ ^ 2)⁻¹ :=
      TauCeti.HardySpace.norm_reproducingKernel_sq ⟨w, hw⟩
    have hkw_pos : 0 < ‖kw‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (TauCeti.HardySpace.reproducingKernel_ne_zero ⟨w, hw⟩))
    have h1le : ‖kw‖ ^ 2 ≤ (1 - ‖symbolDiskFun b w‖ ^ 2) * ‖kw‖ ^ 2 := by
      change ‖kw‖ ^ 4 ≤ (1 - ‖symbolDiskFun b w‖ ^ 2) / (1 - ‖w‖ ^ 2) * ‖kw‖ ^ 2 at hcs
      rw [div_eq_mul_inv, ← hkw_sq] at hcs
      nlinarith [sq_nonneg (‖kw‖ ^ 2)]
    have hb0 : ‖symbolDiskFun b w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖symbolDiskFun b w‖]
    change symbolDiskFun b w =
      (TauCeti.toeplitz ((0 : HInfty) : _) (TauCeti.hardyBasis 0)).diskFunction w
    rw [Subalgebra.coe_zero, map_zero, zero_apply, TauCeti.HardySpace.diskFunction_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb0)
  · rintro rfl
    have h0 : defectContractionOp (0 : HInfty) = 1 := by
      rw [defectContractionOp_def]; simp; rfl
    have hsq : defectSqrtOp (0 : HInfty) = ContinuousLinearMap.id ℂ H2 := by
      rw [defectSqrtOp_def, h0, CFC.sqrt_one]; rfl
    refine ⟨fun f ↦ ⟨fun _ ↦ ⟨f, by simp [hsq]⟩, fun _ ↦
      ⟨by simp, integrable_zero_measure⟩⟩,
      fun f hfD hfb ↦ ?_⟩
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_dirichletMeasureSpace_sq, integral_zero_measure, add_zero]
    have hker : LinearMap.ker (defectSqrtOp (0 : HInfty)).toLinearMap = ⊥ := by
      rw [hsq]; exact LinearMap.ker_id
    have horth : f ∈ (LinearMap.ker (defectSqrtOp (0 : HInfty)).toLinearMap)ᗮ := by
      rw [hker]
      intro u hu
      simp only [Submodule.mem_bot] at hu
      rw [hu, inner_zero_left]
    have h1 : (⟨f, hfb⟩ : DeBrangesRovnyakSpace 0 hb) = ⟨defectSqrtOp 0 f, ⟨f, rfl⟩⟩ :=
      DeBrangesRovnyakSpace.ext (by simp [hsq])
    have hre := congrArg RCLike.re (inner_defectSqrtOp_eq 0 hb horth horth)
    simpa only [← h1, inner_self_eq_norm_sq] using hre.symm

private lemma norm_sq_dirichletReproducingKernel_dirac {α lam : ℂ}
    (hlam : lam ∈ Metric.closedBall (0 : ℂ) 1)
    {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (hmeas : μ = ENNReal.ofReal (‖α‖ ^ 2) • Measure.dirac lam)
    (w : Metric.ball (0 : ℂ) 1) :
    ‖dirichletReproducingKernel hμ w‖ ^ 2 =
      ‖TauCeti.HardySpace.reproducingKernel w‖ ^ 2 +
        ‖α‖ ^ 2 * (‖(w : ℂ)‖ ^ 2 / ‖1 - starRingEnd ℂ lam * (w : ℂ)‖ ^ 2) *
          ‖TauCeti.HardySpace.reproducingKernel w‖ ^ 2 := by
  rw [norm_dirichletMeasureSpace_sq hμ (dirichletReproducingKernel hμ w),
    coe_dirichletReproducingKernel,
    hmeas, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul, dirichletQuotient_reproducingKernel w hlam, norm_smul, norm_div,
    Complex.norm_conj, mul_pow, div_pow]
  have hconj : ‖1 - starRingEnd ℂ (w : ℂ) * lam‖ = ‖1 - starRingEnd ℂ lam * (w : ℂ)‖ := by
    rw [← Complex.norm_conj (1 - starRingEnd ℂ (w : ℂ) * lam), map_sub, map_one, map_mul,
      starRingEnd_self_apply, mul_comm]
  rw [hconj]
  ring

private lemma dense_span_dirichletReproducingKernel_dirac {α lam : ℂ} (hα : α ≠ 0)
    (hlam : lam ∈ Metric.closedBall (0 : ℂ) 1)
    {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (hmeas : μ = ENNReal.ofReal (‖α‖ ^ 2) • Measure.dirac lam) :
    (Submodule.span ℂ
      (Set.range fun w : Metric.ball (0 : ℂ) 1 ↦
        dirichletReproducingKernel hμ w)).topologicalClosure = ⊤ := by
  let KD : Submodule ℂ (DirichletMeasureSpace μ hμ) :=
    Submodule.span ℂ (Set.range fun w : Metric.ball (0 : ℂ) 1 ↦ dirichletReproducingKernel hμ w)
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hf_orth : f ∈ KDᗮ := by
    change f ∈ KD.topologicalClosureᗮ at hf; rwa [← Submodule.orthogonal_closure]
  have hfw (w : Metric.ball (0 : ℂ) 1) :
      ⟪dirichletReproducingKernel hμ w, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal KD f).mp hf_orth _ (Submodule.subset_span ⟨w, rfl⟩)
  have hμ_ne : μ {lam} ≠ 0 := by
    rw [hmeas, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _),
      smul_eq_mul, mul_one]
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hα))).ne'
  have hloc : HasLocalDirichlet lam f.1 := by
    by_contra hnot
    exact hμ_ne (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp f.2.1))
  let cf : ℂ := dirichletEval lam f.1
  let gf : H2 := dirichletQuotient lam f.1
  have hdecomp : f.1 = cf • TauCeti.hardyBasis 0 +
      (TauCeti.hardyShift - lam • ContinuousLinearMap.id ℂ H2) gf :=
    dirichletEval_spec hloc
  have hdisk_rel : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - starRingEnd ℂ lam * w) * f.1.diskFunction w +
        ((‖α‖ ^ 2 : ℝ) : ℂ) * w * gf.diskFunction w = 0 := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hlam1 : ‖lam‖ ≤ 1 := mem_closedBall_zero_iff.mp hlam
    have h1lw : 1 - starRingEnd ℂ lam * w ≠ 0 := by
      intro h0
      have h1 : ‖starRingEnd ℂ lam * w‖ = 1 := by rw [← sub_eq_zero.mp h0]; exact norm_one
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [norm_nonneg lam, norm_nonneg w]
    have h0 := hfw ⟨w, hw⟩
    rw [inner_dirichletMeasureSpace_eq hμ, coe_dirichletReproducingKernel] at h0
    have hint :
        (∫ ζ : ℂ,
          ⟪dirichletQuotient ζ (TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩),
            dirichletQuotient ζ f.1⟫_ℂ ∂μ) =
        ((‖α‖ ^ 2 : ℝ) : ℂ) *
          ((w / (1 - w * starRingEnd ℂ lam)) * gf.diskFunction w) := by
      have aux (u : H2) :
          (∫ ζ : ℂ,
            ⟪dirichletQuotient ζ (TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩),
              dirichletQuotient ζ u⟫_ℂ ∂μ) =
          ((‖α‖ ^ 2 : ℝ) : ℂ) *
            ((w / (1 - w * starRingEnd ℂ lam)) * (dirichletQuotient lam u).diskFunction w) := by
        clear f hf hf_orth hfw hloc cf gf hdecomp h0
        rw [hmeas, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _),
          Complex.real_smul, dirichletQuotient_reproducingKernel ⟨w, hw⟩ hlam, inner_smul_left,
          TauCeti.HardySpace.inner_reproducingKernel]
        simp only [map_div₀, starRingEnd_self_apply, map_sub, map_one, map_mul]
      exact aux f.1
    rw [TauCeti.HardySpace.inner_reproducingKernel, hint] at h0
    change f.1.diskFunction w +
      ((‖α‖ ^ 2 : ℝ) : ℂ) * ((w / (1 - w * starRingEnd ℂ lam)) * gf.diskFunction w) = 0 at h0
    rw [mul_comm w (starRingEnd ℂ lam)] at h0
    have hmul := congrArg ((1 - starRingEnd ℂ lam * w) * ·) h0
    rw [mul_zero, mul_add, mul_left_comm (1 - starRingEnd ℂ lam * w) ((‖α‖ ^ 2 : ℝ) : ℂ),
      ← mul_assoc (1 - starRingEnd ℂ lam * w) (w / _),
      mul_div_cancel₀ _ h1lw] at hmul
    linear_combination hmul
  let Ψ : H2 :=
    f.1 - starRingEnd ℂ lam • TauCeti.hardyShift f.1 + ((‖α‖ ^ 2 : ℝ) : ℂ) • TauCeti.hardyShift gf
  have hΨ0 : Ψ = 0 := by
    refine (TauCeti.HardySpace.eqOn_diskFunction_zero_iff Ψ).mp fun w hw ↦ ?_
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    change (f.1 - starRingEnd ℂ lam • TauCeti.hardyShift f.1 +
      ((‖α‖ ^ 2 : ℝ) : ℂ) • TauCeti.hardyShift gf).diskFunction w = 0
    rw [sub_eq_add_neg,
      TauCeti.HardySpace.diskFunction_add _ _ hw1,
      TauCeti.HardySpace.diskFunction_add _ _ hw1,
      TauCeti.HardySpace.diskFunction_neg,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.diskFunction_hardyShift f.1 hw1, TauCeti.diskFunction_hardyShift gf hw1]
    have hr := hdisk_rel w hw
    linear_combination hr
  have hf0 : TauCeti.hardyBasis.repr f.1 0 = 0 := by
    have h := congrArg (fun x : H2 ↦ TauCeti.hardyBasis.repr x 0) hΨ0
    have hneg : (0 : ℤ) - 1 < 0 := by norm_num
    dsimp only [Ψ] at h
    rw [map_add, map_sub, map_smul, map_smul, map_zero, lp.coeFn_add, lp.coeFn_sub,
      lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_zero, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, smul_eq_mul,
      TauCeti.hardyBasis_repr, TauCeti.hardyBasis_repr, TauCeti.hardyBasis_repr,
      TauCeti.coe_hardyShift_apply, TauCeti.coe_hardyShift_apply,
      TauCeti.fourierCoeff_fourierLp_smul, TauCeti.fourierCoeff_fourierLp_smul,
      Nat.cast_zero,
      TauCeti.HardySpace.fourierCoeff_eq_zero f.1 hneg,
      TauCeti.HardySpace.fourierCoeff_eq_zero gf hneg] at h
    rw [← Nat.cast_zero (R := ℤ), ← TauCeti.hardyBasis_repr] at h
    simpa only [mul_zero, sub_zero, add_zero] using h
  have hae_Ψ : ∀ᵐ t ∂μT, (1 - starRingEnd ℂ lam * toC t) * (f.1 : L2T) t +
      ((‖α‖ ^ 2 : ℝ) : ℂ) * toC t * (gf : L2T) t = 0 := by
    have h0 := congrArg (fun x : H2 ↦ (x : L2T)) hΨ0
    dsimp only [Ψ] at h0
    rw [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul,
      Submodule.coe_zero, TauCeti.coe_hardyShift_apply, TauCeti.coe_hardyShift_apply] at h0
    filter_upwards
      [Lp.coeFn_add ((f.1 : L2T) - starRingEnd ℂ lam • (fourierLp (T := 1) ∞ 1 • (f.1 : L2T)))
        (((‖α‖ ^ 2 : ℝ) : ℂ) • (fourierLp (T := 1) ∞ 1 • (gf : L2T))),
      Lp.coeFn_sub (f.1 : L2T) (starRingEnd ℂ lam • (fourierLp (T := 1) ∞ 1 • (f.1 : L2T))),
      Lp.coeFn_smul (starRingEnd ℂ lam) (fourierLp (T := 1) ∞ 1 • (f.1 : L2T)),
      Lp.coeFn_smul ((‖α‖ ^ 2 : ℝ) : ℂ) (fourierLp (T := 1) ∞ 1 • (gf : L2T)),
      Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1) (f.1 : L2T),
      Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1) (gf : L2T),
      coeFn_fourierLp (T := 1) ∞ (1 : ℤ),
      Lp.coeFn_zero ℂ 2 μT] with t hadd hsub hsm1 hsm2 hmul1 hmul2 hf1 hz0
    have ht := congrFun (congrArg (fun u : L2T ↦ (u : UnitAddCircle → ℂ)) h0) t
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply,
      ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
      hmul1, hmul2, hf1, hz0, Pi.zero_apply] at ht
    simp only [smul_eq_mul, fourier_apply, one_zsmul] at ht
    change (f.1 : L2T) t - starRingEnd ℂ lam * (toC t * (f.1 : L2T) t) +
      ((‖α‖ ^ 2 : ℝ) : ℂ) * (toC t * (gf : L2T) t) = 0 at ht
    linear_combination ht
  have hae_dec : ∀ᵐ t ∂μT, (f.1 : L2T) t = cf + (toC t - lam) * (gf : L2T) t := by
    have h0 := congrArg (fun x : H2 ↦ (x : L2T)) hdecomp
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, TauCeti.coe_hardyShift_apply,
      ← Lp.multiplicationOperator_apply] at h0
    filter_upwards [Lp.coeFn_add (cf • (TauCeti.hardyBasis 0 : L2T))
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) (gf : L2T) - lam • (gf : L2T)),
      Lp.coeFn_smul cf (TauCeti.hardyBasis 0 : L2T),
      Lp.coeFn_sub (Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) (gf : L2T))
        (lam • (gf : L2T)),
      Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1) (gf : L2T),
      Lp.coeFn_smul lam (gf : L2T),
      coeFn_fourierLp (T := 1) ∞ (1 : ℤ),
      coeFn_fourierLp (T := 1) 2 (0 : ℤ)] with t hadd hsm1 hsub hmul1 hsm2 hf1 hf0_t
    have ht := congrFun (congrArg (fun u : L2T ↦ (u : UnitAddCircle → ℂ)) h0) t
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsub, Pi.sub_apply,
      hmul1, hsm2, Pi.smul_apply, hf1, TauCeti.coe_hardyBasis, coe_fourierBasis,
      Nat.cast_zero, hf0_t, fourier_zero] at ht
    simp only [smul_eq_mul, mul_one, fourier_apply, one_zsmul] at ht
    change (f.1 : L2T) t = cf + (toC t * (gf : L2T) t - lam * (gf : L2T) t) at ht
    linear_combination ht
  have hae_f_alg : ∀ᵐ t ∂μT,
      ((‖toC t - lam‖ ^ 2 + ‖α‖ ^ 2 : ℝ) : ℂ) * (f.1 : L2T) t =
        cf * ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hae_Ψ, hae_dec] with t h1 h2
    have hz_mul : star (toC t) * toC t = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Circle.norm_coe]; norm_num
    have hnorm_sq : ((‖toC t - lam‖ ^ 2 : ℝ) : ℂ) =
        (star (toC t) - star lam) * (toC t - lam) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sub]
      simp only [Complex.star_def]
    have hid1 : (star (toC t) - star lam) * (f.1 : L2T) t +
        ((‖α‖ ^ 2 : ℝ) : ℂ) * (gf : L2T) t = 0 := by
      calc (starRingEnd ℂ (toC t) - starRingEnd ℂ lam) * (f.1 : L2T) t +
              ((‖α‖ ^ 2 : ℝ) : ℂ) * (gf : L2T) t
          = starRingEnd ℂ (toC t) * ((1 - starRingEnd ℂ lam * toC t) * (f.1 : L2T) t +
              ((‖α‖ ^ 2 : ℝ) : ℂ) * toC t * (gf : L2T) t) +
            (starRingEnd ℂ lam * (f.1 : L2T) t - ((‖α‖ ^ 2 : ℝ) : ℂ) * (gf : L2T) t) *
              (star (toC t) * toC t - 1) := by
            rw [Complex.star_def]; ring
        _ = 0 := by rw [h1, mul_zero, hz_mul, sub_self, mul_zero, add_zero]
    have hid2 : (star (toC t) - star lam) * (cf + (toC t - lam) * (gf : L2T) t) +
        ((‖α‖ ^ 2 : ℝ) : ℂ) * (gf : L2T) t = 0 := by
      rwa [h2] at hid1
    have hid3 : ((‖toC t - lam‖ ^ 2 + ‖α‖ ^ 2 : ℝ) : ℂ) * (gf : L2T) t =
        -cf * (star (toC t) - star lam) := by
      rw [Complex.ofReal_add, hnorm_sq]; linear_combination hid2
    have hid4 : ((‖toC t - lam‖ ^ 2 + ‖α‖ ^ 2 : ℝ) : ℂ) * (f.1 : L2T) t =
        ((‖toC t - lam‖ ^ 2 + ‖α‖ ^ 2 : ℝ) : ℂ) * cf +
          (toC t - lam) * (((‖toC t - lam‖ ^ 2 + ‖α‖ ^ 2 : ℝ) : ℂ) * (gf : L2T) t) := by
      rw [h2]; ring
    rw [hid4, hid3, Complex.ofReal_add, hnorm_sq]; ring
  have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  let w_fn : UnitAddCircle → ℝ := fun t ↦ ‖α‖ ^ 2 / (‖toC t - lam‖ ^ 2 + ‖α‖ ^ 2)
  have hw_cont : Continuous w_fn := by
    dsimp only [w_fn]
    refine continuous_const.div ?_ fun t ↦ by positivity
    exact (((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub
      continuous_const).norm.pow 2).add continuous_const
  have hw_pos : ∀ t : UnitAddCircle, 0 < w_fn t := fun t ↦ by
    dsimp only [w_fn]; positivity
  have hw_int_pos : 0 < ∫ t : UnitAddCircle, w_fn t ∂μT := by
    have hsupp : Function.support w_fn = Set.univ := Set.eq_univ_of_forall fun t ↦ (hw_pos t).ne'
    refine (integral_pos_iff_support_of_nonneg (fun t ↦ (hw_pos t).le)
      (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
    rw [hsupp]; simp
  have hf_ae_w : (f.1 : L2T) =ᵐ[μT] fun t ↦ cf * (w_fn t : ℂ) := by
    filter_upwards [hae_f_alg] with t ht
    have hden_ne : ((‖toC t - lam‖ ^ 2 + ‖α‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    dsimp only [w_fn]
    rw [Complex.ofReal_div, mul_div]
    refine (eq_div_iff hden_ne).mpr ?_
    linear_combination ht
  have hint_f : ∫ t : UnitAddCircle, (f.1 : L2T) t ∂μT = 0 := by
    have h0 : ⟪(TauCeti.hardyBasis 0 : L2T), (f.1 : L2T)⟫_ℂ = 0 := by
      change ⟪TauCeti.hardyBasis 0, f.val⟫_ℂ = 0
      rw [← HilbertBasis.repr_apply_apply]
      exact hf0
    rw [TauCeti.coe_hardyBasis, Nat.cast_zero, L2.inner_def, coe_fourierBasis] at h0
    have hcongr : (fun t : UnitAddCircle ↦
        ⟪(fourierLp (T := 1) 2 (0 : ℤ)) t, (f.1 : L2T) t⟫_ℂ) =ᵐ[μT]
        fun t ↦ (f.1 : L2T) t := by
      filter_upwards [coeFn_fourierLp (T := 1) 2 (0 : ℤ)] with t ht
      rw [ht, fourier_zero, RCLike.inner_apply, map_one, mul_one]
    rwa [integral_congr_ae hcongr] at h0
  rw [integral_congr_ae hf_ae_w, integral_const_mul, mul_eq_zero] at hint_f
  have hint_w_ne : (∫ t : UnitAddCircle, (w_fn t : ℂ) ∂μT) ≠ 0 := by
    intro hzero
    have hint_int : Integrable (fun t : UnitAddCircle ↦ (w_fn t : ℂ)) μT :=
      (Complex.continuous_ofReal.comp hw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_int
    have hre := (congrArg Complex.reCLM hzero).symm.trans hcomm.symm
    rw [map_zero] at hre
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    linarith
  have hcf0 : cf = 0 := hint_f.resolve_right hint_w_ne
  apply DirichletMeasureSpace.ext; apply Subtype.ext; apply Lp.ext
  filter_upwards [hf_ae_w, Lp.coeFn_zero ℂ 2 μT] with t ht hz0
  change (f.1 : L2T) t = ((0 : L2T) : UnitAddCircle → ℂ) t
  rw [ht, hcf0, zero_mul, hz0, Pi.zero_apply]

/-- Sufficiency direction of Theorem 1.3 (`\label{t1}`) for a nonzero point-mass measure
`μ = ‖α‖^2 δ_λ` (`α ≠ 0`, `λ ∈ Metric.closedBall (0 : ℂ) 1`) and rational symbol
`b(w) = A w / (1 - B_λ w)` with `‖A‖^2 = dirichletASq α λ`. -/
theorem sameHilbertSubspaceOfHardy_of_pointMass_params
    {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    {b : TauCeti.hardyMultiplierAlgebra}
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    {α lam A : ℂ} (hα : α ≠ 0) (hlam : lam ∈ Metric.closedBall (0 : ℂ) 1)
    (hmeas : μ = ENNReal.ofReal (‖α‖ ^ 2) • Measure.dirac lam)
    (hA : ‖A‖ ^ 2 = dirichletASq α lam)
    (hb_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      symbolDiskFun b w = rationalDiskFun 0 A (dirichletB α lam) w) :
    SameHilbertSubspaceOfHardy μ hμ b hb := by
  let lamB : ℂ := dirichletB α lam
  have hB_lt : ‖lamB‖ < 1 := norm_dirichletB_lt_one hα hlam
  let r : ℝ := dirichletRatio α lam
  have hr_pos : 0 < r := dirichletRatio_pos hα hlam
  have hAsq : ‖A‖ ^ 2 = ‖α‖ ^ 2 * r := hA.trans (dirichletASq_eq_mul_dirichletRatio hα hlam)
  have hBeq : lamB = (r : ℂ) * starRingEnd ℂ lam := dirichletB_eq_dirichletRatio_mul hα hlam
  have hquad : ‖lam‖ ^ 2 * r ^ 2 - (1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) * r + 1 = 0 :=
    dirichletRatio_quad hα hlam
  let ρ : ℝ := Real.sqrt r
  let σ : ℂ := (ρ : ℂ) * starRingEnd ℂ lam
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hr_pos
  have hρ_sq : ρ ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hσ_le : ‖σ‖ ≤ ρ := by
    dsimp only [σ]
    rw [norm_mul, Complex.norm_of_nonneg hρ_pos.le, Complex.norm_conj]
    nlinarith [mem_closedBall_zero_iff.mp hlam]
  let a : HInfty := rationalMultiplier (ρ : ℂ) (-σ) lamB hB_lt
  have ha_mate : IsPythagoreanMate b a := by
    refine ⟨isOuterHardy_rationalMultiplier hρ_pos hσ_le hB_lt, ?_, ?_, ?_⟩
    · rw [symbolDiskFun_rationalMultiplier _ _ _ hB_lt (Metric.mem_ball_self zero_lt_one),
        rationalDiskFun_def]
      simp [hρ_pos]
    · rw [symbolDiskFun_rationalMultiplier _ _ _ hB_lt (Metric.mem_ball_self zero_lt_one),
        rationalDiskFun_def]
      simp
    · have hb_rat : b = rationalMultiplier 0 A lamB hB_lt :=
        Subtype.ext (TauCeti.eq_of_eqOn_diskFunction_toeplitz b.property
          (rationalMultiplier 0 A lamB hB_lt).property fun w hw ↦ by
            rw [← symbolDiskFun_def, hb_eq w hw,
              ← symbolDiskFun_rationalMultiplier 0 A lamB hB_lt hw]; rfl)
      rw [hb_rat]
      filter_upwards [ae_rationalMultiplier (ρ : ℂ) (-σ) lamB hB_lt,
        ae_rationalMultiplier 0 A lamB hB_lt] with t hat hbt
      rw [hat, hbt, rationalDiskFun_def, rationalDiskFun_def, norm_div, norm_div,
        div_pow, div_pow, ← add_div]
      have hden_ne : ‖1 - lamB * toC t‖ ≠ 0 :=
        (norm_pos_iff.mpr (one_sub_mul_ne_zero_of_norm_lt_one hB_lt (by simp [toC]))).ne'
      have hz_mul : toC t * star (toC t) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num
      have hnum_a : ‖(ρ : ℂ) + -σ * toC t‖ ^ 2 =
          r * (1 + ‖lam‖ ^ 2 - 2 * (starRingEnd ℂ lam * toC t).re) := by
        have hfac : (ρ : ℂ) + -σ * toC t = (ρ : ℂ) * (1 - starRingEnd ℂ lam * toC t) := by
          dsimp only [σ]; ring
        rw [hfac, norm_mul, Complex.norm_of_nonneg hρ_pos.le, mul_pow, hρ_sq]
        congr 1
        have hexp : ((‖1 - starRingEnd ℂ lam * toC t‖ ^ 2 : ℝ) : ℂ) =
            ((1 + ‖lam‖ ^ 2 : ℝ) : ℂ) -
              (starRingEnd ℂ lam * toC t + star (starRingEnd ℂ lam * toC t)) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
            map_sub, map_one, map_mul, sub_mul, one_mul, mul_sub, mul_one,
            mul_assoc (starRingEnd ℂ (starRingEnd ℂ lam)),
            mul_left_comm (starRingEnd ℂ (toC t)),
            ← mul_assoc (starRingEnd ℂ (starRingEnd ℂ lam)),
            starRingEnd_self_apply, Complex.conj_mul', Circle.norm_coe,
            Complex.ofReal_one, one_pow, mul_one, ← Complex.star_def, star_mul, star_star,
            Complex.star_def, Complex.mul_conj']
          push_cast; ring
        have hre := congrArg Complex.re hexp
        simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.star_def,
          Complex.conj_re] at hre
        linarith
      have hnum_b : ‖0 + A * toC t‖ ^ 2 = ‖α‖ ^ 2 * r := by
        rw [zero_add, norm_mul, Circle.norm_coe, mul_one, hAsq]
      have hden_sq : ‖1 - lamB * toC t‖ ^ 2 =
          1 + ‖lam‖ ^ 2 * r ^ 2 - 2 * r * (starRingEnd ℂ lam * toC t).re := by
        have hexp : ((‖1 - lamB * toC t‖ ^ 2 : ℝ) : ℂ) =
            ((1 + ‖lam‖ ^ 2 * r ^ 2 : ℝ) : ℂ) - (lamB * toC t + star (lamB * toC t)) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
            map_sub, map_one, map_mul, sub_mul, one_mul, mul_sub, mul_one,
            mul_assoc (starRingEnd ℂ lamB),
            mul_left_comm (starRingEnd ℂ (toC t)),
            ← mul_assoc (starRingEnd ℂ lamB),
            Complex.conj_mul', mul_comm (starRingEnd ℂ (toC t)) (toC t),
            ← Complex.star_def, hz_mul, mul_one, star_mul, hBeq,
            norm_mul, Complex.norm_of_nonneg hr_pos.le, Complex.norm_conj]
          push_cast; ring
        have hre := congrArg Complex.re hexp
        simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.star_def,
          Complex.conj_re] at hre
        have hlamB_re : (lamB * toC t).re = r * (starRingEnd ℂ lam * toC t).re := by
          rw [hBeq, mul_assoc, Complex.re_ofReal_mul]
        linarith
      have hden_sq_ne : 1 + ‖lam‖ ^ 2 * r ^ 2 - 2 * r * (starRingEnd ℂ lam * toC t).re ≠ 0 :=
        hden_sq ▸ pow_ne_zero 2 hden_ne
      rw [hnum_a, hnum_b, hden_sq, div_eq_one_iff_eq hden_sq_ne]
      linarith
  have haw_ne (w : Metric.ball (0 : ℂ) 1) : symbolDiskFun a w ≠ 0 := by
    rw [symbolDiskFun_rationalMultiplier _ _ _ hB_lt w.property, rationalDiskFun_def,
      div_ne_zero_iff]
    refine ⟨?_, one_sub_mul_ne_zero_of_norm_lt_one hB_lt (mem_ball_zero_iff.mp w.property).le⟩
    intro h0
    have h1 : ‖(ρ : ℂ)‖ = ‖-σ * (w : ℂ)‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    rw [Complex.norm_of_nonneg hρ_pos.le, norm_mul, norm_neg] at h1
    have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
    nlinarith [norm_nonneg σ, norm_nonneg (w : ℂ)]
  have hkw_mem_b (w : Metric.ball (0 : ℂ) 1) :
      TauCeti.HardySpace.reproducingKernel w ∈ LinearMap.range (defectSqrtOp b).toLinearMap := by
    rw [mem_deBrangesRovnyakSpace_iff_exists_mate hb ha_mate]
    let c_w : ℂ := starRingEnd ℂ (symbolDiskFun b w) / starRingEnd ℂ (symbolDiskFun a w)
    have ha_star_ne : starRingEnd ℂ (symbolDiskFun a w) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr (haw_ne w)
    have hmate_w : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _))
          (TauCeti.HardySpace.reproducingKernel w) =
        ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _))
          (c_w • TauCeti.HardySpace.reproducingKernel w) := by
      rw [TauCeti.adjoint_toeplitz_reproducingKernel b.property w, map_smul,
        TauCeti.adjoint_toeplitz_reproducingKernel a.property w, smul_smul,
        ← symbolDiskFun_def, ← symbolDiskFun_def]
      dsimp only [c_w]
      rw [div_mul_cancel₀ _ ha_star_ne]
    exact ⟨c_w • TauCeti.HardySpace.reproducingKernel w, hmate_w, fun _ hg ↦
      adjoint_toeplitz_injective_of_isOuterHardy ha_mate.1 (hg.symm.trans hmate_w)⟩
  have hkw_norm_eq (w : Metric.ball (0 : ℂ) 1) :
      ‖dirichletReproducingKernel hμ w‖ ^ 2 =
        ‖(⟨TauCeti.HardySpace.reproducingKernel w, hkw_mem_b w⟩ :
          DeBrangesRovnyakSpace b hb)‖ ^ 2 := by
    rw [norm_sq_dirichletReproducingKernel_dirac hlam hμ hmeas w]
    let kw_b : DeBrangesRovnyakSpace b hb :=
      ⟨TauCeti.HardySpace.reproducingKernel w, hkw_mem_b w⟩
    let c_w : ℂ := starRingEnd ℂ (symbolDiskFun b w) / starRingEnd ℂ (symbolDiskFun a w)
    have ha_star_ne : starRingEnd ℂ (symbolDiskFun a w) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr (haw_ne w)
    have hmate_w : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (kw_b : H2) =
        ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _))
          (c_w • TauCeti.HardySpace.reproducingKernel w) := by
      rw [TauCeti.adjoint_toeplitz_reproducingKernel b.property w, map_smul,
        TauCeti.adjoint_toeplitz_reproducingKernel a.property w, smul_smul,
        ← symbolDiskFun_def, ← symbolDiskFun_def]
      dsimp only [c_w]
      rw [div_mul_cancel₀ _ ha_star_ne]
    have hinner := congrArg RCLike.re
      (inner_deBrangesRovnyakSpace_eq_add_mate hb ha_mate kw_b kw_b hmate_w hmate_w)
    simp only [RCLike.re_to_complex, inner_self_eq_norm_sq, inner_smul_left, inner_smul_right,
      ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, map_add,
      Complex.re_ofReal_mul] at hinner
    have hkw_re :
        (⟪TauCeti.HardySpace.reproducingKernel w,
          TauCeti.HardySpace.reproducingKernel w⟫_ℂ).re =
          ‖TauCeti.HardySpace.reproducingKernel w‖ ^ 2 := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        RCLike.ofReal_re]
    rw [hinner, hkw_re]
    congr 1
    have hc_sq : ‖c_w‖ ^ 2 =
        ‖α‖ ^ 2 * (‖(w : ℂ)‖ ^ 2 / ‖1 - starRingEnd ℂ lam * (w : ℂ)‖ ^ 2) := by
      dsimp only [c_w]
      rw [norm_div, Complex.norm_conj, Complex.norm_conj, div_pow,
        hb_eq w w.property, symbolDiskFun_rationalMultiplier _ _ _ hB_lt w.property,
        rationalDiskFun_def, rationalDiskFun_def, norm_div, norm_div]
      have hden_w : ‖1 - lamB * (w : ℂ)‖ ≠ 0 :=
        (norm_pos_iff.mpr
          (one_sub_mul_ne_zero_of_norm_lt_one hB_lt (mem_ball_zero_iff.mp w.property).le)).ne'
      have h1mw : ‖1 - starRingEnd ℂ lam * (w : ℂ)‖ ≠ 0 := by
        intro h0
        have h1 : ‖starRingEnd ℂ lam * (w : ℂ)‖ = 1 := by
          rw [← sub_eq_zero.mp (norm_eq_zero.mp h0)]; exact norm_one
        rw [norm_mul, Complex.norm_conj] at h1
        have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
        have hlam1 : ‖lam‖ ≤ 1 := mem_closedBall_zero_iff.mp hlam
        nlinarith [norm_nonneg lam, norm_nonneg (w : ℂ)]
      have hnum1 : ‖0 + A * (w : ℂ)‖ ^ 2 = ‖α‖ ^ 2 * r * ‖(w : ℂ)‖ ^ 2 := by
        rw [zero_add, norm_mul, mul_pow, hAsq]
      have hnum2 : ‖(ρ : ℂ) + -σ * (w : ℂ)‖ ^ 2 = r * ‖1 - starRingEnd ℂ lam * (w : ℂ)‖ ^ 2 := by
        have hfac : (ρ : ℂ) + -σ * (w : ℂ) = (ρ : ℂ) * (1 - starRingEnd ℂ lam * (w : ℂ)) := by
          dsimp only [σ]; ring
        rw [hfac, norm_mul, Complex.norm_of_nonneg hρ_pos.le, mul_pow, hρ_sq]
      rw [div_pow, div_pow, hnum1, hnum2]
      dsimp only [lamB] at hden_w ⊢
      field_simp [hden_w, h1mw, hr_pos.ne']
    rw [hc_sq]
  let KD : Submodule ℂ (DirichletMeasureSpace μ hμ) :=
    Submodule.span ℂ (Set.range fun w : Metric.ball (0 : ℂ) 1 ↦ dirichletReproducingKernel hμ w)
  have hKD_dense : DenseRange (KD.subtype : KD → DirichletMeasureSpace μ hμ) :=
    denseRange_subtype_val.mpr (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (dense_span_dirichletReproducingKernel_dirac hα hlam hμ hmeas))
  have hKD_mem (x : KD) : (x.1 : H2) ∈ LinearMap.range (defectSqrtOp b).toLinearMap := by
    obtain ⟨x_val, hx⟩ := x
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨w, rfl⟩ := hy
      exact hkw_mem_b w
    | zero => exact (LinearMap.range (defectSqrtOp b).toLinearMap).zero_mem
    | add _ _ _ _ ih1 ih2 => exact (LinearMap.range (defectSqrtOp b).toLinearMap).add_mem ih1 ih2
    | smul c _ _ ih => exact (LinearMap.range (defectSqrtOp b).toLinearMap).smul_mem c ih
  let φ₀ : KD →ₗ[ℂ] DeBrangesRovnyakSpace b hb :=
    { toFun := fun x ↦ ⟨(x.1 : H2), hKD_mem x⟩
      map_add' := fun _ _ ↦ DeBrangesRovnyakSpace.ext rfl
      map_smul' := fun _ _ ↦ DeBrangesRovnyakSpace.ext rfl }
  have hφ₀_iso : ∀ x : KD, ‖φ₀ x‖ = ‖x‖ := by
    have hcw_eq (w : Metric.ball (0 : ℂ) 1) :
        starRingEnd ℂ (symbolDiskFun b w) / starRingEnd ℂ (symbolDiskFun a w) =
          starRingEnd ℂ (A / (ρ : ℂ)) *
            (starRingEnd ℂ (w : ℂ) / (1 - lam * starRingEnd ℂ (w : ℂ))) := by
      have hden_w : 1 - lamB * (w : ℂ) ≠ 0 :=
        one_sub_mul_ne_zero_of_norm_lt_one hB_lt (mem_ball_zero_iff.mp w.property).le
      have hden_w' : 1 - (w : ℂ) * dirichletB α lam ≠ 0 := by
        dsimp only [lamB] at hden_w; rwa [mul_comm]
      have h1mw : 1 - starRingEnd ℂ lam * (w : ℂ) ≠ 0 := by
        intro h0
        have h1 : ‖starRingEnd ℂ lam * (w : ℂ)‖ = 1 := by
          rw [← sub_eq_zero.mp h0]; exact norm_one
        rw [norm_mul, Complex.norm_conj] at h1
        have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
        have hlam1 : ‖lam‖ ≤ 1 := mem_closedBall_zero_iff.mp hlam
        nlinarith [norm_nonneg lam, norm_nonneg (w : ℂ)]
      have h1mw' : 1 - (w : ℂ) * starRingEnd ℂ lam ≠ 0 := by rwa [mul_comm]
      have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
      have hdiv : symbolDiskFun b w / symbolDiskFun a w =
          (A / (ρ : ℂ)) * ((w : ℂ) / (1 - starRingEnd ℂ lam * (w : ℂ))) := by
        rw [hb_eq w w.property, symbolDiskFun_rationalMultiplier _ _ _ hB_lt w.property,
          rationalDiskFun_def, rationalDiskFun_def]
        have hfac : (ρ : ℂ) + -σ * (w : ℂ) = (ρ : ℂ) * (1 - starRingEnd ℂ lam * (w : ℂ)) := by
          dsimp only [σ]; ring
        rw [zero_add, hfac]
        field_simp [hden_w, hden_w', h1mw, h1mw', hρ_ne]
        ring
      rw [← map_div₀ (starRingEnd ℂ), hdiv, map_mul (starRingEnd ℂ),
        map_div₀ (starRingEnd ℂ)]
      congr 2
      rw [map_div₀, map_sub, map_one, map_mul, starRingEnd_self_apply]
    have hker_inner (u v : Metric.ball (0 : ℂ) 1) :
        ⟪dirichletReproducingKernel hμ u, dirichletReproducingKernel hμ v⟫_ℂ =
          ⟪(⟨TauCeti.HardySpace.reproducingKernel u, hkw_mem_b u⟩ : DeBrangesRovnyakSpace b hb),
            (⟨TauCeti.HardySpace.reproducingKernel v, hkw_mem_b v⟩ :
              DeBrangesRovnyakSpace b hb)⟫_ℂ := by
      let bu : DeBrangesRovnyakSpace b hb :=
        ⟨TauCeti.HardySpace.reproducingKernel u, hkw_mem_b u⟩
      let bv : DeBrangesRovnyakSpace b hb :=
        ⟨TauCeti.HardySpace.reproducingKernel v, hkw_mem_b v⟩
      let c_u : ℂ := starRingEnd ℂ (symbolDiskFun b u) / starRingEnd ℂ (symbolDiskFun a u)
      let c_v : ℂ := starRingEnd ℂ (symbolDiskFun b v) / starRingEnd ℂ (symbolDiskFun a v)
      have hmate_u : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (bu : H2) =
          ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _))
            (c_u • TauCeti.HardySpace.reproducingKernel u) := by
        rw [TauCeti.adjoint_toeplitz_reproducingKernel b.property u, map_smul,
          TauCeti.adjoint_toeplitz_reproducingKernel a.property u, smul_smul,
          ← symbolDiskFun_def, ← symbolDiskFun_def]
        dsimp only [c_u]
        rw [div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr (haw_ne u))]
      have hmate_v : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (bv : H2) =
          ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _))
            (c_v • TauCeti.HardySpace.reproducingKernel v) := by
        rw [TauCeti.adjoint_toeplitz_reproducingKernel b.property v, map_smul,
          TauCeti.adjoint_toeplitz_reproducingKernel a.property v, smul_smul,
          ← symbolDiskFun_def, ← symbolDiskFun_def]
        dsimp only [c_v]
        rw [div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr (haw_ne v))]
      rw [inner_dirichletMeasureSpace_eq hμ, coe_dirichletReproducingKernel,
        coe_dirichletReproducingKernel, hmeas, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul,
        dirichletQuotient_reproducingKernel u hlam, dirichletQuotient_reproducingKernel v hlam,
        inner_smul_left, inner_smul_right,
        inner_deBrangesRovnyakSpace_eq_add_mate hb ha_mate bu bv hmate_u hmate_v,
        inner_smul_left, inner_smul_right]
      congr 1
      have hAρ : (A / (ρ : ℂ)) * starRingEnd ℂ (A / (ρ : ℂ)) =
          ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', norm_div, Complex.norm_of_nonneg hρ_pos.le,
          ← Complex.ofReal_pow, div_pow, hAsq, hρ_sq, mul_div_cancel_right₀ _ hr_pos.ne']
      dsimp only [c_u, c_v]
      rw [hcw_eq u, hcw_eq v]
      simp only [map_div₀, map_sub, map_one, map_mul, starRingEnd_self_apply]
      simp only [div_eq_mul_inv, map_mul, map_inv₀] at hAρ ⊢
      rw [← hAρ]
      ring
    have hleft_ker (w : Metric.ball (0 : ℂ) 1) (y : KD) :
        ⟪φ₀ ⟨dirichletReproducingKernel hμ w, Submodule.subset_span ⟨w, rfl⟩⟩, φ₀ y⟫_ℂ =
          ⟪dirichletReproducingKernel hμ w, y.1⟫_ℂ := by
      obtain ⟨yv, hy⟩ := y
      induction hy using Submodule.span_induction with
      | mem _ hmem => obtain ⟨u, rfl⟩ := hmem; exact (hker_inner w u).symm
      | zero =>
        change ⟪_, φ₀ (0 : KD)⟫_ℂ = ⟪_, (0 : KD).1⟫_ℂ; simp
      | add z1 z2 hz1 hz2 ih1 ih2 =>
        change ⟪_, φ₀ ((⟨z1, hz1⟩ : KD) + ⟨z2, hz2⟩)⟫_ℂ =
          ⟪_, ((⟨z1, hz1⟩ : KD) + ⟨z2, hz2⟩).1⟫_ℂ
        rw [map_add, inner_add_right, Submodule.coe_add, inner_add_right, ih1, ih2]
      | smul c z hz ih =>
        change ⟪_, φ₀ (c • (⟨z, hz⟩ : KD))⟫_ℂ = ⟪_, (c • (⟨z, hz⟩ : KD)).1⟫_ℂ
        rw [map_smul, inner_smul_right, Submodule.coe_smul, inner_smul_right, ih]
    have hφ₀_inner (x y : KD) : ⟪φ₀ x, φ₀ y⟫_ℂ = ⟪x.1, y.1⟫_ℂ := by
      obtain ⟨xv, hx⟩ := x
      induction hx using Submodule.span_induction with
      | mem _ hmem => obtain ⟨w, rfl⟩ := hmem; exact hleft_ker w y
      | zero =>
        change ⟪φ₀ (0 : KD), _⟫_ℂ = ⟪(0 : KD).1, _⟫_ℂ; simp
      | add z1 z2 hz1 hz2 ih1 ih2 =>
        change ⟪φ₀ ((⟨z1, hz1⟩ : KD) + ⟨z2, hz2⟩), _⟫_ℂ =
          ⟪((⟨z1, hz1⟩ : KD) + ⟨z2, hz2⟩).1, _⟫_ℂ
        rw [map_add, inner_add_left, Submodule.coe_add, inner_add_left, ih1, ih2]
      | smul c z hz ih =>
        change ⟪φ₀ (c • (⟨z, hz⟩ : KD)), _⟫_ℂ = ⟪(c • (⟨z, hz⟩ : KD)).1, _⟫_ℂ
        rw [map_smul, inner_smul_left, Submodule.coe_smul, inner_smul_left, ih]
    intro x
    have hre := congrArg RCLike.re (hφ₀_inner x x)
    simp only [RCLike.re_to_complex, inner_self_eq_norm_sq_to_K] at hre
    change ((‖φ₀ x‖ : ℂ) ^ 2).re = ((‖(x : DirichletMeasureSpace μ hμ)‖ : ℂ) ^ 2).re at hre
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre
  have hφ₀_iso' (x : KD) : ‖φ₀ x‖ = ‖KD.subtype x‖ := hφ₀_iso x
  let U : DirichletMeasureSpace μ hμ →ₗᵢ[ℂ] DeBrangesRovnyakSpace b hb :=
    φ₀.extendOfIsometry hKD_dense hφ₀_iso'
  have hU_coe (f : DirichletMeasureSpace μ hμ) : (U f : H2) = (f : H2) := by
    have hcoe_b : Continuous (fun y : DeBrangesRovnyakSpace b hb ↦ (y : H2)) :=
      ((defectSqrtOp b).continuous.comp
        (continuous_subtype_val.comp (deBrangesRovnyakIsometry b hb).continuous)).congr
        fun y ↦ defectSqrtOp_deBrangesRovnyakIsometry b hb y
    have hcoe_D : Continuous (fun f : DirichletMeasureSpace μ hμ ↦ (f : H2)) :=
      (dirichletCoeHardy hμ).continuous.congr fun f ↦ dirichletCoeHardy_apply hμ f
    refine hKD_dense.induction ?_ (isClosed_eq (hcoe_b.comp U.continuous) hcoe_D) f
    rintro _ ⟨x, rfl⟩
    change (U (KD.subtype x) : H2) = (x.1 : H2)
    dsimp only [U]; rw [LinearMap.extendOfIsometry_eq]; rfl
  have hne : IsNonExtremeSymbol b := ⟨a, ha_mate⟩
  have hU_range : U.range = ⊤ := by
    have hclosed : IsClosed (U.range : Set (DeBrangesRovnyakSpace b hb)) :=
      ((completeSpace_iff_isComplete_range U.isometry.isUniformInducing).mp inferInstance).isClosed
    have hsub : Submodule.span ℂ (Set.range fun n : ℕ ↦
        (⟨TauCeti.hardyBasis n, hardyBasis_mem_deBrangesRovnyakSpace b hb hne n⟩ :
          DeBrangesRovnyakSpace b hb)) ≤ U.range := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      refine ⟨dirichletMonomial hμ n, DeBrangesRovnyakSpace.ext ?_⟩
      change (U (dirichletMonomial hμ n) : H2) = TauCeti.hardyBasis n
      rw [hU_coe, coe_dirichletMonomial]
    rw [eq_top_iff, ← dense_span_hardyBasis_deBrangesRovnyakSpace b hb hne]
    exact Submodule.topologicalClosure_minimal _ hsub hclosed
  refine ⟨fun f ↦ ⟨fun hfD ↦ ?_, fun hfb ↦ ?_⟩, fun f hfD hfb ↦ ?_⟩
  · have heq : (U ⟨f, hfD⟩ : H2) = f := hU_coe ⟨f, hfD⟩
    rw [← heq]; exact (U ⟨f, hfD⟩).2
  · have hmem : (⟨f, hfb⟩ : DeBrangesRovnyakSpace b hb) ∈ U.range := by
      rw [hU_range]; exact Submodule.mem_top
    obtain ⟨g, hg⟩ := hmem
    have hfg : (g : H2) = f :=
      (hU_coe g).symm.trans (congrArg (fun x : DeBrangesRovnyakSpace b hb ↦ (x : H2)) hg)
    rw [← hfg]; exact g.2
  · have heq : U ⟨f, hfD⟩ = ⟨f, hfb⟩ := DeBrangesRovnyakSpace.ext (hU_coe ⟨f, hfD⟩)
    rw [← heq, U.norm_map]

private lemma sameHilbertSubspaceOfHardy_imp
    {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    (hne : IsNonExtremeSymbol b)
    (hsame : SameHilbertSubspaceOfHardy μ hμ b hb) :
    (μ = 0 ∧ b = 0) ∨
      ∃ (α lam A : ℂ),
        α ≠ 0 ∧ lam ∈ Metric.closedBall (0 : ℂ) 1 ∧
        μ = ENNReal.ofReal (‖α‖ ^ 2) • Measure.dirac lam ∧
        ‖A‖ ^ 2 = dirichletASq α lam ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1,
          symbolDiskFun b w = rationalDiskFun 0 A (dirichletB α lam) w := by
  by_cases hμ0 : μ = 0
  · subst hμ0; exact Or.inl ⟨rfl, (sameHilbertSubspaceOfHardy_zero_iff b hb).mp hsame⟩
  · right
    have hche := isCompletelyHyperexpansive_deBrangesRovnyakShift_of_sameHilbertSubspace hne hsame
    obtain ⟨c, γ, β, hβ, heq⟩ :=
      (isCompletelyHyperexpansive_deBrangesRovnyakShift_iff b hb hne).mp hche
    obtain ⟨ρ, σ, hρ, hσ, hsum, hprod, ha_mate⟩ :=
      exists_rational_pythagoreanMate_params hb hne hβ heq
    have hsb_ne :
        (⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
          hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb
            (pythagoreanMate_spec b hne)⟩ : DeBrangesRovnyakSpace b hb) ≠ 0 := by
      intro hsb0
      have hrangeT0 :
          LinearMap.range (defectOperator (deBrangesRovnyakShift b hb hne)).toLinearMap = ⊥ := by
        rw [eq_bot_iff]; rintro _ ⟨y, rfl⟩
        rw [Submodule.mem_bot, ContinuousLinearMap.coe_coe,
          defectOperator_deBrangesRovnyakShift_apply, hsb0, smul_zero]
      have hT0 :
          Module.finrank ℂ
            (LinearMap.range
              (defectOperator (deBrangesRovnyakShift b hb hne)).toLinearMap) = 0 := by
        rw [hrangeT0, finrank_bot]
      have hM0 :
          Module.finrank ℂ
            (LinearMap.range (defectOperator (dirichletShift hμ)).toLinearMap) = 0 :=
        (finrank_range_defectOperator_eq_of_sameHilbertSubspace hne hsame).trans hT0
      have hrangeM0 :
          LinearMap.range (defectOperator (dirichletShift hμ)).toLinearMap = ⊥ := by
        ext f; simp only [Submodule.mem_bot]
        refine ⟨?_, fun h ↦ h ▸ zero_mem _⟩
        rintro ⟨g, rfl⟩
        have hy : (dirichletIsoDeBrangesRovnyak hsame) (defectOperator (dirichletShift hμ) g) ∈
            LinearMap.range (defectOperator (deBrangesRovnyakShift b hb hne)).toLinearMap := by
          rw [range_defectOperator_deBrangesRovnyakShift_eq_map hne hsame]
          exact ⟨_, ⟨g, rfl⟩, rfl⟩
        rw [hrangeT0, Submodule.mem_bot] at hy
        exact (dirichletIsoDeBrangesRovnyak hsame).injective (hy.trans (map_zero _).symm)
      have hfinM0 :
          FiniteDimensional ℂ
            (LinearMap.range (defectOperator (dirichletShift hμ)).toLinearMap) := by
        rw [hrangeM0]; infer_instance
      obtain ⟨ζ0, c0, _, _, _, hmeas0⟩ :=
        (finrank_range_defectOperator_dirichletShift_iff hμ 0).mp ⟨hfinM0, hM0⟩
      exact hμ0 (by simpa using hmeas0)
    have hrank1 :
        Module.finrank ℂ
          (LinearMap.range (defectOperator (dirichletShift hμ)).toLinearMap) = 1 := by
      rw [finrank_range_defectOperator_eq_of_sameHilbertSubspace hne hsame,
        finrank_range_defectOperator_deBrangesRovnyakShift b hb hne hsb_ne]
    obtain ⟨ζ, c_wt, _, hζ, hc_wt, hmeas_sum⟩ :=
      (finrank_range_defectOperator_dirichletShift_iff hμ 1).mp
        ⟨Module.finite_of_finrank_pos (hrank1 ▸ Nat.zero_lt_one), hrank1⟩
    let lam : ℂ := ζ 0
    have hlam : lam ∈ Metric.closedBall (0 : ℂ) 1 := hζ 0
    have hc0_pos : 0 < c_wt 0 := hc_wt 0
    let α : ℂ := ((Real.sqrt (c_wt 0) : ℝ) : ℂ)
    have hα : α ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc0_pos).ne'
    have hα_sq : ‖α‖ ^ 2 = c_wt 0 := by
      dsimp only [α]; rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc0_pos.le]
    have hmeas : μ = ENNReal.ofReal (‖α‖ ^ 2) • Measure.dirac lam := by
      rw [hmeas_sum, Finset.univ_unique, Finset.sum_singleton, hα_sq]; simp [lam]
    have haw_ne (w : Metric.ball (0 : ℂ) 1) : symbolDiskFun (pythagoreanMate b hne) w ≠ 0 := by
      have ha_eq : pythagoreanMate b hne = rationalMultiplier (ρ : ℂ) (-σ) β hβ :=
        (eq_pythagoreanMate ha_mate).symm
      rw [ha_eq, symbolDiskFun_rationalMultiplier _ _ _ hβ w.property, rationalDiskFun_def,
        div_ne_zero_iff]
      refine ⟨?_, one_sub_mul_ne_zero_of_norm_lt_one hβ (mem_ball_zero_iff.mp w.property).le⟩
      intro h0
      have h1 : ‖(ρ : ℂ)‖ = ‖-σ * (w : ℂ)‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
      rw [Complex.norm_of_nonneg hρ.le, norm_mul, norm_neg] at h1
      have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
      nlinarith [norm_nonneg σ, norm_nonneg (w : ℂ)]
    have hratio_w (w : Metric.ball (0 : ℂ) 1) :
        ‖symbolDiskFun b w‖ ^ 2 / ‖symbolDiskFun (pythagoreanMate b hne) w‖ ^ 2 =
          ‖α‖ ^ 2 * (‖(w : ℂ)‖ ^ 2 / ‖1 - starRingEnd ℂ lam * (w : ℂ)‖ ^ 2) := by
      let kwD := dirichletReproducingKernel hμ w
      let kw := TauCeti.HardySpace.reproducingKernel w
      have hkw_b : kw ∈ LinearMap.range (defectSqrtOp b).toLinearMap := (hsame.1 kw).mp kwD.2
      have hnorm_eq := hsame.2 kw kwD.2 hkw_b
      have hsq_eq : ‖kwD‖ ^ 2 = ‖(⟨kw, hkw_b⟩ : DeBrangesRovnyakSpace b hb)‖ ^ 2 :=
        congrArg (· ^ 2) hnorm_eq
      let a := pythagoreanMate b hne
      let c_w : ℂ := starRingEnd ℂ (symbolDiskFun b w) / starRingEnd ℂ (symbolDiskFun a w)
      have ha_star_ne : starRingEnd ℂ (symbolDiskFun a w) ≠ 0 :=
        (map_ne_zero (starRingEnd ℂ)).mpr (haw_ne w)
      have hmate_w : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) kw =
          ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) (c_w • kw) := by
        rw [TauCeti.adjoint_toeplitz_reproducingKernel b.property w, map_smul,
          TauCeti.adjoint_toeplitz_reproducingKernel a.property w, smul_smul,
          ← symbolDiskFun_def, ← symbolDiskFun_def]
        dsimp only [c_w]; rw [div_mul_cancel₀ _ ha_star_ne]
      have hinner := congrArg RCLike.re
        (inner_deBrangesRovnyakSpace_eq_add_mate hb (pythagoreanMate_spec b hne)
          ⟨kw, hkw_b⟩ ⟨kw, hkw_b⟩ hmate_w hmate_w)
      simp only [RCLike.re_to_complex, inner_self_eq_norm_sq, inner_smul_left, inner_smul_right,
        ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, map_add,
        Complex.re_ofReal_mul] at hinner
      have hkw_re : (⟪kw, kw⟫_ℂ).re = ‖kw‖ ^ 2 := by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
          RCLike.ofReal_re]
      rw [norm_sq_dirichletReproducingKernel_dirac hlam hμ hmeas w, hinner, hkw_re] at hsq_eq
      have hkw_pos : 0 < ‖kw‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (TauCeti.HardySpace.reproducingKernel_ne_zero w))
      have hcw_eq : ‖c_w‖ ^ 2 =
          ‖α‖ ^ 2 * (‖(w : ℂ)‖ ^ 2 / ‖1 - starRingEnd ℂ lam * (w : ℂ)‖ ^ 2) := by
        nlinarith only [hsq_eq, hkw_pos]
      dsimp only [c_w] at hcw_eq
      rw [norm_div, Complex.norm_conj, Complex.norm_conj, div_pow] at hcw_eq
      exact hcw_eq
    have hc0 : c = 0 := by
      have h0 := hratio_w ⟨0, Metric.mem_ball_self zero_lt_one⟩
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, mul_zero, div_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero] at h0
      have hb0 : symbolDiskFun b 0 = 0 :=
        h0.resolve_right (haw_ne ⟨0, Metric.mem_ball_self zero_lt_one⟩)
      have hrat0 := (heq 0 (Metric.mem_ball_self zero_lt_one)).symm.trans hb0
      rw [rationalDiskFun_def] at hrat0; simpa using hrat0
    have ha_eq : pythagoreanMate b hne = rationalMultiplier (ρ : ℂ) (-σ) β hβ :=
      (eq_pythagoreanMate ha_mate).symm
    have hpoly_w (w : Metric.ball (0 : ℂ) 1) (hw0 : (w : ℂ) ≠ 0) :
        ‖γ‖ ^ 2 * ‖1 - starRingEnd ℂ lam * (w : ℂ)‖ ^ 2 =
          ‖α‖ ^ 2 * ‖(ρ : ℂ) - σ * (w : ℂ)‖ ^ 2 := by
      have hr := hratio_w w
      rw [heq w w.property, ha_eq, symbolDiskFun_rationalMultiplier _ _ _ hβ w.property,
        rationalDiskFun_def, rationalDiskFun_def, hc0, zero_add] at hr
      have hden_b : 1 - β * (w : ℂ) ≠ 0 :=
        one_sub_mul_ne_zero_of_norm_lt_one hβ (mem_ball_zero_iff.mp w.property).le
      have h1mw : 1 - starRingEnd ℂ lam * (w : ℂ) ≠ 0 := by
        intro h0
        have h1 : ‖starRingEnd ℂ lam * (w : ℂ)‖ = 1 := by
          rw [← sub_eq_zero.mp h0]; exact norm_one
        rw [norm_mul, Complex.norm_conj] at h1
        have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
        have hlam1 : ‖lam‖ ≤ 1 := mem_closedBall_zero_iff.mp hlam
        nlinarith [norm_nonneg lam, norm_nonneg (w : ℂ)]
      have hfac : (ρ : ℂ) + -σ * (w : ℂ) = (ρ : ℂ) - σ * (w : ℂ) := by ring
      have ha_num : (ρ : ℂ) - σ * (w : ℂ) ≠ 0 := by
        intro h0
        have h1 : ‖(ρ : ℂ)‖ = ‖σ * (w : ℂ)‖ := by rw [sub_eq_zero.mp h0]
        rw [Complex.norm_of_nonneg hρ.le, norm_mul] at h1
        have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
        nlinarith [norm_nonneg σ, norm_nonneg (w : ℂ)]
      rw [hfac, norm_div, norm_div, div_pow, div_pow,
        div_div_div_cancel_right₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_b)),
        norm_mul, mul_pow] at hr
      have hw_sq : ‖(w : ℂ)‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw0)).ne'
      have ha_sq : ‖(ρ : ℂ) - σ * (w : ℂ)‖ ^ 2 ≠ 0 :=
        (sq_pos_of_pos (norm_pos_iff.mpr ha_num)).ne'
      have h1mw_sq : ‖1 - starRingEnd ℂ lam * (w : ℂ)‖ ^ 2 ≠ 0 :=
        (sq_pos_of_pos (norm_pos_iff.mpr h1mw)).ne'
      rw [← mul_div_assoc (‖α‖ ^ 2), div_eq_div_iff ha_sq h1mw_sq] at hr
      have hcancel : ‖γ‖ ^ 2 * ‖1 - starRingEnd ℂ lam * (w : ℂ)‖ ^ 2 * ‖(w : ℂ)‖ ^ 2 =
          ‖α‖ ^ 2 * ‖(ρ : ℂ) - σ * (w : ℂ)‖ ^ 2 * ‖(w : ℂ)‖ ^ 2 := by
        linarith only [hr]
      exact mul_right_cancel₀ hw_sq hcancel
    have hexp_1 (z : ℂ) :
        ‖1 - starRingEnd ℂ lam * z‖ ^ 2 =
          1 + ‖lam‖ ^ 2 * ‖z‖ ^ 2 - 2 * (starRingEnd ℂ lam * z).re := by
      have hexp : ((‖1 - starRingEnd ℂ lam * z‖ ^ 2 : ℝ) : ℂ) =
          ((1 + ‖lam‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) -
            (starRingEnd ℂ lam * z + star (starRingEnd ℂ lam * z)) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          map_sub, map_one, map_mul, starRingEnd_self_apply]
        have h1 : (1 - lam * starRingEnd ℂ z) * (1 - starRingEnd ℂ lam * z) =
            1 - (starRingEnd ℂ lam * z + lam * starRingEnd ℂ z) +
              (lam * starRingEnd ℂ lam) * (z * starRingEnd ℂ z) := by ring
        rw [h1, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, Complex.star_def, map_mul, starRingEnd_self_apply]
        push_cast; ring
      have hre := congrArg Complex.re hexp
      simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.star_def,
        Complex.conj_re] at hre
      linarith
    have hexp_2 (z : ℂ) :
        ‖(ρ : ℂ) - σ * z‖ ^ 2 =
          ρ ^ 2 + ‖σ‖ ^ 2 * ‖z‖ ^ 2 - 2 * ρ * (σ * z).re := by
      have hexp : ((‖(ρ : ℂ) - σ * z‖ ^ 2 : ℝ) : ℂ) =
          ((ρ ^ 2 + ‖σ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) -
            ((ρ : ℂ) * (σ * z) + star ((ρ : ℂ) * (σ * z))) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          map_sub, Complex.conj_ofReal, map_mul]
        have h1 : ((ρ : ℂ) - starRingEnd ℂ σ * starRingEnd ℂ z) * ((ρ : ℂ) - σ * z) =
            (ρ : ℂ) ^ 2 - ((ρ : ℂ) * (σ * z) + (ρ : ℂ) * (starRingEnd ℂ σ * starRingEnd ℂ z)) +
              (σ * starRingEnd ℂ σ) * (z * starRingEnd ℂ z) := by ring
        rw [h1, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, Complex.star_def, map_mul, Complex.conj_ofReal, map_mul]
        push_cast; ring
      have hre := congrArg Complex.re hexp
      simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.star_def,
        Complex.conj_re, Complex.re_ofReal_mul] at hre
      linarith
    have hp_half : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hm_half : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hp_ihalf : (Complex.I / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
    have hm_ihalf : (-Complex.I / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_neg, Complex.norm_I]; norm_num
    have he1 := hpoly_w ⟨1 / 2, hp_half⟩ (by norm_num)
    have he2 := hpoly_w ⟨-1 / 2, hm_half⟩ (by norm_num)
    have he3 := hpoly_w ⟨Complex.I / 2, hp_ihalf⟩ (by simp [Complex.I_ne_zero])
    have he4 := hpoly_w ⟨-Complex.I / 2, hm_ihalf⟩ (by simp [Complex.I_ne_zero])
    rw [hexp_1, hexp_2] at he1 he2 he3 he4
    have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hnorm_mhalf : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hnorm_ihalf : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
      rw [norm_div, Complex.norm_I]; norm_num
    have hnorm_mihalf : ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 := by
      rw [norm_div, norm_neg, Complex.norm_I]; norm_num
    rw [hnorm_half] at he1; rw [hnorm_mhalf] at he2
    rw [hnorm_ihalf] at he3; rw [hnorm_mihalf] at he4
    have hre_half (z : ℂ) :
        (z * (1 / 2 : ℂ)).re = z.re / 2 ∧ (z * (-1 / 2 : ℂ)).re = -z.re / 2 :=
      ⟨by simp [div_eq_mul_inv], by simp [div_eq_mul_inv]⟩
    have him_half (z : ℂ) :
        (z * (Complex.I / 2 : ℂ)).re = -z.im / 2 ∧ (z * (-Complex.I / 2 : ℂ)).re = z.im / 2 :=
      ⟨by simp [div_eq_mul_inv], by simp [div_eq_mul_inv]⟩
    rw [(hre_half _).1, (hre_half _).1] at he1
    rw [(hre_half _).2, (hre_half _).2] at he2
    rw [(him_half _).1, (him_half _).1] at he3
    rw [(him_half _).2, (him_half _).2] at he4
    have hre_eq : ‖γ‖ ^ 2 * (starRingEnd ℂ lam).re = ‖α‖ ^ 2 * ρ * σ.re := by linarith
    have him_eq : ‖γ‖ ^ 2 * (starRingEnd ℂ lam).im = ‖α‖ ^ 2 * ρ * σ.im := by linarith
    have hvec_eq : ((‖γ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ lam =
        ((‖α‖ ^ 2 * ρ : ℝ) : ℂ) * σ := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        linarith [hre_eq]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        linarith [him_eq]
    have hnorm_vec := congrArg norm hvec_eq
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sq_nonneg _),
      Complex.norm_of_nonneg (mul_nonneg (sq_nonneg _) hρ.le), Complex.norm_conj] at hnorm_vec
    have hsq_vec : ‖γ‖ ^ 4 * ‖lam‖ ^ 2 = (‖α‖ ^ 2 * ρ) ^ 2 * ‖σ‖ ^ 2 := by
      calc ‖γ‖ ^ 4 * ‖lam‖ ^ 2 = (‖γ‖ ^ 2 * ‖lam‖) ^ 2 := by ring
        _ = (‖α‖ ^ 2 * ρ * ‖σ‖) ^ 2 := by rw [hnorm_vec]
        _ = (‖α‖ ^ 2 * ρ) ^ 2 * ‖σ‖ ^ 2 := by ring
    have hsum_half : ‖γ‖ ^ 2 * (1 + ‖lam‖ ^ 2 * (1 / 2) ^ 2) =
        ‖α‖ ^ 2 * (ρ ^ 2 + ‖σ‖ ^ 2 * (1 / 2) ^ 2) := by linarith
    have hγ_pos : 0 < ‖γ‖ ^ 2 := by
      by_contra hle
      have hγ0 : ‖γ‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
      rw [hγ0, zero_mul] at hsum_half
      have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
      have hpos1 : 0 < ‖α‖ ^ 2 * (ρ ^ 2 + ‖σ‖ ^ 2 * (1 / 2) ^ 2) :=
        mul_pos hα_pos (by positivity [sq_pos_of_pos hρ])
      linarith
    have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
    have hγ_sq_eq : ‖γ‖ ^ 2 = ‖α‖ ^ 2 * ρ ^ 2 := by
      set X : ℝ := ‖γ‖ ^ 2
      set Y : ℝ := ‖α‖ ^ 2 * ρ ^ 2
      set Z : ℝ := ‖α‖ ^ 2 * ‖σ‖ ^ 2
      set W : ℝ := ‖γ‖ ^ 2 * ‖lam‖ ^ 2
      have hXW : X * W = Y * Z := by
        dsimp only [X, Y, Z, W]
        calc ‖γ‖ ^ 2 * (‖γ‖ ^ 2 * ‖lam‖ ^ 2) = ‖γ‖ ^ 4 * ‖lam‖ ^ 2 := by ring
          _ = (‖α‖ ^ 2 * ρ) ^ 2 * ‖σ‖ ^ 2 := hsq_vec
          _ = (‖α‖ ^ 2 * ρ ^ 2) * (‖α‖ ^ 2 * ‖σ‖ ^ 2) := by ring
      have hrel : 4 * X - Z = 4 * Y - W := by
        dsimp only [X, Y, Z, W] at *; linarith only [hsum_half]
      have hfac0 : (X - Y) * (4 * X - Z) = 0 := by
        calc (X - Y) * (4 * X - Z)
            = X * (4 * X - Z) - Y * (4 * X - Z) := by ring
          _ = X * (4 * Y - W) - Y * (4 * X - Z) := by rw [hrel]
          _ = Y * Z - X * W := by ring
          _ = 0 := sub_eq_zero.mpr hXW.symm
      rcases mul_eq_zero.mp hfac0 with hXY | hXZ
      · exact sub_eq_zero.mp hXY
      · exfalso
        have hY_pos : 0 < Y := mul_pos hα_pos (sq_pos_of_pos hρ)
        have hlam_sq_le : ‖lam‖ ^ 2 ≤ 1 := by
          have h1 : ‖lam‖ ≤ 1 := mem_closedBall_zero_iff.mp hlam
          nlinarith only [h1, norm_nonneg lam]
        have hW_le_X : W ≤ X := by
          dsimp only [W, X]; nlinarith only [hlam_sq_le, sq_nonneg ‖γ‖]
        have hZ_le_Y : Z ≤ Y := by
          dsimp only [Z, Y]
          have hσ_sq : ‖σ‖ ^ 2 ≤ ρ ^ 2 := by nlinarith only [hσ, norm_nonneg σ]
          nlinarith only [hσ_sq, sq_nonneg ‖α‖]
        have hW_eq : W = 4 * Y := by linarith only [hrel, hXZ]
        linarith only [hY_pos, hW_le_X, hZ_le_Y, hXZ, hW_eq]
    have hσ_eq : σ = (ρ : ℂ) * starRingEnd ℂ lam := by
      have h1 : ((‖α‖ ^ 2 * ρ : ℝ) : ℂ) * ((ρ : ℂ) * starRingEnd ℂ lam) =
          ((‖α‖ ^ 2 * ρ : ℝ) : ℂ) * σ := by
        calc ((‖α‖ ^ 2 * ρ : ℝ) : ℂ) * ((ρ : ℂ) * starRingEnd ℂ lam)
            = ((‖α‖ ^ 2 * ρ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ lam := by push_cast; ring
          _ = ((‖γ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ lam := by rw [hγ_sq_eq]
          _ = ((‖α‖ ^ 2 * ρ : ℝ) : ℂ) * σ := hvec_eq
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos hα_pos hρ).ne') h1.symm
    have hβ_eq : β = ((ρ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ lam := by
      have hp0 : (ρ : ℂ) * σ = β := by simpa [hc0] using hprod
      rw [← hp0, hσ_eq]; push_cast; ring
    have hσ_sq : ‖σ‖ ^ 2 = ρ ^ 2 * ‖lam‖ ^ 2 := by
      rw [hσ_eq, norm_mul, Complex.norm_of_nonneg hρ.le, Complex.norm_conj, mul_pow]
    have hβ_sq : ‖β‖ ^ 2 = (ρ ^ 2) ^ 2 * ‖lam‖ ^ 2 := by
      rw [hβ_eq, norm_mul, Complex.norm_of_nonneg (sq_nonneg ρ), Complex.norm_conj, mul_pow]
    rw [hc0, norm_zero, zero_pow (by norm_num), sub_zero,
      hσ_sq, hβ_sq, hγ_sq_eq] at hsum
    have hquad_r : ‖lam‖ ^ 2 * (ρ ^ 2) ^ 2 - (1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2) * ρ ^ 2 + 1 = 0 := by
      linarith only [hsum]
    have hr_eq : ρ ^ 2 = dirichletRatio α lam := by
      by_cases hlam0 : lam = 0
      · rw [hlam0] at hquad_r ⊢
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, add_zero, zero_sub] at hquad_r
        unfold dirichletRatio
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, mul_zero, sub_zero]
        rw [Real.sqrt_sq (by positivity)]
        have hpos1 : 0 < 1 + ‖α‖ ^ 2 := by positivity
        field_simp [hpos1.ne']
        linarith only [hquad_r, hpos1]
      · set S : ℝ := 1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2
        set D : ℝ := S ^ 2 - 4 * ‖lam‖ ^ 2
        have hD : 0 < D := dirichletDisc_pos hα hlam
        have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
        have hlam_pos : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlam0)
        have hfac : (2 * ‖lam‖ ^ 2 * ρ ^ 2 - (S - Real.sqrt D)) *
            (2 * ‖lam‖ ^ 2 * ρ ^ 2 - (S + Real.sqrt D)) = 0 := by
          have h1 : (2 * ‖lam‖ ^ 2 * ρ ^ 2 - S) ^ 2 - Real.sqrt D ^ 2 =
              4 * ‖lam‖ ^ 2 * (‖lam‖ ^ 2 * (ρ ^ 2) ^ 2 - S * ρ ^ 2 + 1) := by
            rw [hsqD]; dsimp [D]; ring
          have h2 : (2 * ‖lam‖ ^ 2 * ρ ^ 2 - (S - Real.sqrt D)) *
              (2 * ‖lam‖ ^ 2 * ρ ^ 2 - (S + Real.sqrt D)) =
              (2 * ‖lam‖ ^ 2 * ρ ^ 2 - S) ^ 2 - Real.sqrt D ^ 2 := by ring
          rw [h2, h1, hquad_r, mul_zero]
        rcases mul_eq_zero.mp hfac with hminus | hplus
        · have hsum_pos : 0 < S + Real.sqrt D := by positivity [Real.sqrt_nonneg D]
          have hconj : (S - Real.sqrt D) * (S + Real.sqrt D) = 4 * ‖lam‖ ^ 2 := by
            dsimp [D] at hsqD; nlinarith only [hsqD]
          unfold dirichletRatio
          change ρ ^ 2 = 2 / (S + Real.sqrt D)
          field_simp [hlam_pos.ne', hsum_pos.ne']
          nlinarith only [hminus, hconj, hlam_pos, hsum_pos]
        · exfalso
          have hβ_lt1 : ρ ^ 2 * ‖lam‖ < 1 := by
            have hb_norm : ‖β‖ = ρ ^ 2 * ‖lam‖ := by
              rw [hβ_eq, norm_mul, Complex.norm_of_nonneg (sq_nonneg ρ), Complex.norm_conj]
            linarith only [hβ, hb_norm]
          have hlam1 : ‖lam‖ ≤ 1 := mem_closedBall_zero_iff.mp hlam
          have hlam_nonneg : 0 ≤ ‖lam‖ := norm_nonneg lam
          have hlam_sq_le1 : ‖lam‖ ^ 2 ≤ 1 := by nlinarith only [hlam1, hlam_nonneg]
          have h1mlam : 0 ≤ 1 - ‖lam‖ ^ 2 := sub_nonneg.mpr hlam_sq_le1
          have hD_gt : (1 - ‖lam‖ ^ 2) ^ 2 < D := by
            have hid : D = (1 - ‖lam‖ ^ 2) ^ 2 + 2 * ‖α‖ ^ 2 * (1 + ‖lam‖ ^ 2) + ‖α‖ ^ 4 := by
              dsimp [D, S]; ring
            have hpos2 : 0 < 2 * ‖α‖ ^ 2 * (1 + ‖lam‖ ^ 2) + ‖α‖ ^ 4 := by positivity
            linarith only [hid, hpos2]
          have hsqrt_gt : 1 - ‖lam‖ ^ 2 < Real.sqrt D := by
            rw [← Real.sqrt_sq h1mlam]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt
          have h_lhs_lt : ‖lam‖ ^ 2 * ρ ^ 2 < 1 := by
            have h1 : ‖lam‖ ^ 2 * ρ ^ 2 = (ρ ^ 2 * ‖lam‖) * ‖lam‖ := by ring
            have h2 : (ρ ^ 2 * ‖lam‖) * ‖lam‖ < 1 * ‖lam‖ :=
              mul_lt_mul_of_pos_right hβ_lt1 (norm_pos_iff.mpr hlam0)
            rw [one_mul] at h2
            linarith only [h1, h2, hlam1]
          have hS_val : S = 1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2 := rfl
          linarith only [hplus, hsqrt_gt, h_lhs_lt, hS_val, hα_pos]
    refine ⟨α, lam, γ, hα, hlam, hmeas, ?_, fun w hw ↦ ?_⟩
    · rw [hγ_sq_eq, hr_eq, ← dirichletASq_eq_mul_dirichletRatio hα hlam]
    · have hB_eq : β = dirichletB α lam := by
        rw [hβ_eq, hr_eq, dirichletB_eq_dirichletRatio_mul hα hlam]
      rw [heq w hw, hc0, hB_eq]

/-- **Theorem 1.3 (`\label{t1}`)**: Let `μ` be a finite, positive, Borel measure supported on
`Metric.closedBall (0 : ℂ) 1` and let `b ∈ H^∞(𝕋)` be non-extreme with `‖b‖_∞ ≤ 1`. Then
`D(μ) = ℋ(b)` with equality of norms if and only if either `μ = 0` and `b = 0`, or there exist
`α ∈ ℂ \ {0}`, `λ ∈ Metric.closedBall (0 : ℂ) 1`, and `A ∈ ℂ` such that
`μ = ENNReal.ofReal ‖α‖^2 • Measure.dirac λ`, `‖A‖^2 = dirichletASq α λ`, and
`b(w) = A * w / (1 - dirichletB α λ * w)` for all `w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem sameHilbertSubspaceOfHardy_iff
    {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) :
    SameHilbertSubspaceOfHardy μ hμ b hb ↔
      (μ = 0 ∧ b = 0) ∨
        ∃ (α lam A : ℂ),
          α ≠ 0 ∧
          lam ∈ Metric.closedBall (0 : ℂ) 1 ∧
          μ = ENNReal.ofReal (‖α‖ ^ 2) • Measure.dirac lam ∧
          ‖A‖ ^ 2 = dirichletASq α lam ∧
          ∀ w ∈ Metric.ball (0 : ℂ) 1,
            symbolDiskFun b w = rationalDiskFun 0 A (dirichletB α lam) w := by
  constructor
  · exact sameHilbertSubspaceOfHardy_imp hne
  · rintro (⟨rfl, rfl⟩ | ⟨α, lam, A, hα, hlam, hmeas, hA, hb_eq⟩)
    · exact (sameHilbertSubspaceOfHardy_zero_iff 0 hb).mpr rfl
    · exact sameHilbertSubspaceOfHardy_of_pointMass_params hμ hb hα hlam hmeas hA hb_eq

end Theorem1_3_Proof

end Papers.arxiv_2405_14694
