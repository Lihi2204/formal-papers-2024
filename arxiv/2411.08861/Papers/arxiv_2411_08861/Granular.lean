module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Drago Plecko, "Interaction Testing in
   Variation Analysis", arXiv:2411.08861 (v1), https://arxiv.org/abs/2411.08861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Papers.arxiv_2411_08861.Defs

/-!
# More Granular Interactions, Total TV Decomposition, and Population Granularity

Formalizes Section 4 (Definitions 12--13, Theorem 2, Proposition 3, Practical Implications, and
Section 4.1 Population Granularity), Appendix A (Theorem 2 proof), Appendix B (Figs. 4--6 decision
trees), and Appendix C (Markovian admissibility proofs for Proposition 3) of Drago Plečko,
*Interaction Testing in Variation Analysis* (`arXiv:2411.08861v1`), under standard Lean axioms.

## Main declarations

* **Def. 12 & Appendix B**: `FWIndepZ`, `FYIndepW`, `NoFYXZInteraction`, `FYXAdditive`,
  `FWAdditive`, `FYLinearWNoZW`, `FYLinearWNoXZW`, `StrDESEZero`, `StrIESEZero`, `StrDEIESEZero`,
  `evalDESETree`, `evalIESETree`, `evalDEIESETree`, and `*_eq_false_iff_str*Zero`.
* **Def. 13, Thm. 2 & Prop. 3**: `xDESE`, `xIESE`, `xDEIESE`, `*_eq_sum_unitPosterior`,
  `xDESE_add_xIESE_add_xDEIESE_eq_xTESE`, `tv_eq_seven_term_granular`, `*_eq_zero_of_str*Zero`.
* **Practical & Sec. 4.1**: `cde`, `cdeZW`, `zDE`, `unitDEIE`, `zxDEIE`, `zDEIE`, `xzwDEIE`,
  `xDEIE_eq_sum_zxDEIE_mul_condProb`, `zDEIE_eq_zero_of_strDEIEZero`.
-/

@[expose] public section
namespace Papers.arxiv_2411_08861
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace StandardFairnessModel

variable {Ω ZVal XVal WVal UZ UX UW UY : Type*}
  (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY)

/-! ### Section 4, Definition 12: Granular Structural Interaction Criteria -/

/-- Confounder `Z` is not an argument of `f_W`. -/
def FWIndepZ : Prop := ∃ gW : XVal → UW → WVal, ∀ x z uW, M.fW x z uW = gW x uW
theorem fWIndepZ_def : M.FWIndepZ = (∃ gW : XVal → UW → WVal, ∀ x z uW, M.fW x z uW = gW x uW) :=
  rfl
/-- Mediator `W` is not an argument of `f_Y`. -/
def FYIndepW : Prop := ∃ gY : XVal → ZVal → UY → ℝ, ∀ x z w uY, M.fY x z w uY = gY x z uY
theorem fYIndepW_def :
    M.FYIndepW = (∃ gY : XVal → ZVal → UY → ℝ, ∀ x z w uY, M.fY x z w uY = gY x z uY) := rfl
/-- Additive separability of `f_Y` between `X` and `Z` at fixed `(W, U_Y)` (Eq. (37)). -/
def NoFYXZInteraction : Prop :=
  ∃ (f1 : XVal → WVal → UY → ℝ) (f2 : ZVal → WVal → UY → ℝ),
    ∀ x z w uY, M.fY x z w uY = f1 x w uY + f2 z w uY
theorem noFYXZInteraction_def : M.NoFYXZInteraction =
    (∃ (f1 : XVal → WVal → UY → ℝ) (f2 : ZVal → WVal → UY → ℝ),
      ∀ x z w uY, M.fY x z w uY = f1 x w uY + f2 z w uY) := rfl
/-- Additive separability of `X` from `(Z, W)` in `f_Y` (Eq. (38)). -/
def FYXAdditive : Prop :=
  ∃ (f1 : XVal → UY → ℝ) (f2 : ZVal → WVal → UY → ℝ),
    ∀ x z w uY, M.fY x z w uY = f1 x uY + f2 z w uY
theorem fYXAdditive_def : M.FYXAdditive =
    (∃ (f1 : XVal → UY → ℝ) (f2 : ZVal → WVal → UY → ℝ),
      ∀ x z w uY, M.fY x z w uY = f1 x uY + f2 z w uY) := rfl
/-- Additive separability of `f_W` between `X` and `Z` (Eqs. (39), (41); Eq. (41) prints $U_y$ for
$U_w$, cf. Appendix C Eq. `\ref{eq:fw-xz-expand}`). -/
def FWAdditive [AddCommGroup WVal] : Prop :=
  ∃ (g1 : XVal → UW → WVal) (g2 : ZVal → UW → WVal), ∀ x z uW, M.fW x z uW = g1 x uW + g2 z uW
theorem fWAdditive_def [AddCommGroup WVal] : M.FWAdditive =
    (∃ (g1 : XVal → UW → WVal) (g2 : ZVal → UW → WVal),
      ∀ x z uW, M.fW x z uW = g1 x uW + g2 z uW) := rfl
/-- Linear dependence of `f_Y` on `W` without `(Z, W)` interaction (Eq. (40)). -/
def FYLinearWNoZW [AddCommGroup WVal] [Module ℝ WVal] : Prop :=
  ∃ (f1 : XVal → ZVal → UY → ℝ) (L : XVal → UY → (WVal →ₗ[ℝ] ℝ)),
    ∀ x z w uY, M.fY x z w uY = f1 x z uY + L x uY w
theorem fYLinearWNoZW_def [AddCommGroup WVal] [Module ℝ WVal] : M.FYLinearWNoZW =
    (∃ (f1 : XVal → ZVal → UY → ℝ) (L : XVal → UY → (WVal →ₗ[ℝ] ℝ)),
      ∀ x z w uY, M.fY x z w uY = f1 x z uY + L x uY w) := rfl
/-- Linear dependence of `(X, W)` in `f_Y` on `W` without `(X, Z, W)` interaction (Eq. (42)). -/
def FYLinearWNoXZW [AddCommGroup WVal] [Module ℝ WVal] : Prop :=
  ∃ (f1 : XVal → ZVal → UY → ℝ) (L : XVal → UY → (WVal →ₗ[ℝ] ℝ)) (f3 : ZVal → WVal → UY → ℝ),
    ∀ x z w uY, M.fY x z w uY = f1 x z uY + L x uY w + f3 z w uY
theorem fYLinearWNoXZW_def [AddCommGroup WVal] [Module ℝ WVal] : M.FYLinearWNoXZW =
    (∃ (f1 : XVal → ZVal → UY → ℝ) (L : XVal → UY → (WVal →ₗ[ℝ] ℝ)) (f3 : ZVal → WVal → UY → ℝ),
      ∀ x z w uY, M.fY x z w uY = f1 x z uY + L x uY w + f3 z w uY) := rfl
/-- **Definition 12**: `Str-DE-SE = 0`. -/
def StrDESEZero : Prop := M.FXIndepZ ∨ (M.FWIndepZ ∧ M.NoFYXZInteraction) ∨ M.FYXAdditive
theorem strDESEZero_def :
    M.StrDESEZero = (M.FXIndepZ ∨ (M.FWIndepZ ∧ M.NoFYXZInteraction) ∨ M.FYXAdditive) := rfl
/-- **Definition 12**: `Str-IE-SE = 0`. -/
def StrIESEZero [AddCommGroup WVal] [Module ℝ WVal] : Prop :=
  M.FXIndepZ ∨ M.FWIndepX ∨ (M.FWAdditive ∧ M.FYLinearWNoZW) ∨ M.FYIndepW
theorem strIESEZero_def [AddCommGroup WVal] [Module ℝ WVal] : M.StrIESEZero =
    (M.FXIndepZ ∨ M.FWIndepX ∨ (M.FWAdditive ∧ M.FYLinearWNoZW) ∨ M.FYIndepW) := rfl
/-- **Definition 12**: `Str-DE-IE-SE = 0`. -/
def StrDEIESEZero [AddCommGroup WVal] [Module ℝ WVal] : Prop :=
  M.FXIndepZ ∨ M.FWIndepX ∨ (M.FWAdditive ∧ M.FYLinearWNoXZW) ∨ M.NoFXWInteraction
theorem strDEIESEZero_def [AddCommGroup WVal] [Module ℝ WVal] : M.StrDEIESEZero =
    (M.FXIndepZ ∨ M.FWIndepX ∨ (M.FWAdditive ∧ M.FYLinearWNoXZW) ∨ M.NoFXWInteraction) := rfl
/-- Right multiplication by `c` as an `ℝ`-linear map `ℝ →ₗ[ℝ] ℝ`. -/
private def mulRightLinear (c : ℝ) : ℝ →ₗ[ℝ] ℝ :=
  ⟨⟨fun w ↦ w * c, fun a b ↦ add_mul a b c⟩, fun _ _ ↦ by simp [smul_eq_mul, mul_assoc]⟩
/-- Scalar-mediator specialization (`WVal = ℝ`) of `FYLinearWNoZW` matching Eq. (40). -/
theorem fyLinearWNoZW_real_iff {M : StandardFairnessModel Ω ZVal XVal ℝ UZ UX UW UY} :
    M.FYLinearWNoZW ↔ ∃ (f1 : XVal → ZVal → UY → ℝ) (f2 : XVal → UY → ℝ),
      ∀ x z w uY, M.fY x z w uY = f1 x z uY + w * f2 x uY := by
  refine ⟨fun ⟨f1, L, hf⟩ ↦ ⟨f1, fun x uY ↦ L x uY 1, fun x z w uY ↦ ?_⟩,
    fun ⟨f1, f2, hf⟩ ↦ ⟨f1, fun x uY ↦ mulRightLinear (f2 x uY), hf⟩⟩
  rw [hf, show L x uY w = w * L x uY 1 by simpa [smul_eq_mul] using (L x uY).map_smul w (1 : ℝ)]
/-- Scalar-mediator specialization (`WVal = ℝ`) of `FYLinearWNoXZW` matching Eq. (42). -/
theorem fyLinearWNoXZW_real_iff {M : StandardFairnessModel Ω ZVal XVal ℝ UZ UX UW UY} :
    M.FYLinearWNoXZW ↔
      ∃ (f1 : XVal → ZVal → UY → ℝ) (f2 : XVal → UY → ℝ) (f3 : ZVal → ℝ → UY → ℝ),
        ∀ x z w uY, M.fY x z w uY = f1 x z uY + w * f2 x uY + f3 z w uY := by
  refine ⟨fun ⟨f1, L, f3, hf⟩ ↦ ⟨f1, fun x uY ↦ L x uY 1, f3, fun x z w uY ↦ ?_⟩,
    fun ⟨f1, f2, f3, hf⟩ ↦ ⟨f1, fun x uY ↦ mulRightLinear (f2 x uY), f3, hf⟩⟩
  rw [hf, show L x uY w = w * L x uY 1 by simpa [smul_eq_mul] using (L x uY).map_smul w (1 : ℝ)]
theorem noFYXZInteraction_of_fYXAdditive {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    (h : M.FYXAdditive) : M.NoFYXZInteraction :=
  let ⟨f1, f2, hf⟩ := h; ⟨fun x _ uY ↦ f1 x uY, f2, hf⟩
theorem noFXWInteraction_of_fYIndepW {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    (h : M.FYIndepW) : M.NoFXWInteraction :=
  let ⟨gY, hg⟩ := h; ⟨gY, fun _ _ _ ↦ 0, fun x z w uY ↦ by simp [hg]⟩
theorem fYLinearWNoZW_of_fYIndepW {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    [AddCommGroup WVal] [Module ℝ WVal] (h : M.FYIndepW) : M.FYLinearWNoZW :=
  let ⟨gY, hg⟩ := h; ⟨gY, fun _ _ ↦ 0, fun x z w uY ↦ by simp [hg]⟩
theorem fYLinearWNoXZW_of_noFXWInteraction {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    [AddCommGroup WVal] [Module ℝ WVal] (h : M.NoFXWInteraction) : M.FYLinearWNoXZW :=
  let ⟨f1, f2, hf⟩ := h; ⟨f1, fun _ _ ↦ 0, f2, fun x z w uY ↦ by simp [hf]⟩
theorem strDEIESEZero_of_fYIndepW {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    [AddCommGroup WVal] [Module ℝ WVal] (h : M.FYIndepW) : M.StrDEIESEZero :=
  Or.inr (Or.inr (Or.inr (noFXWInteraction_of_fYIndepW h)))
/-- Cross-difference characterization of `NoFYXZInteraction` on nonempty `(XVal, ZVal)`. -/
theorem noFYXZInteraction_iff_crossDiff_eq_zero [Nonempty XVal] [Nonempty ZVal] :
    M.NoFYXZInteraction ↔ ∀ x0 x1 z0 z1 w uY,
      M.fY x1 z1 w uY - M.fY x0 z1 w uY = M.fY x1 z0 w uY - M.fY x0 z0 w uY := by
  refine ⟨fun ⟨f1, f2, hf⟩ _ _ _ _ _ _ ↦ by simp only [hf]; ring, fun h ↦ ?_⟩
  obtain ⟨x0⟩ := ‹Nonempty XVal›; obtain ⟨z0⟩ := ‹Nonempty ZVal›
  exact ⟨fun x w uY ↦ M.fY x z0 w uY, fun z w uY ↦ M.fY x0 z w uY - M.fY x0 z0 w uY,
    fun x z w uY ↦ by dsimp only; linarith [h x0 x z0 z w uY]⟩
/-- Cross-difference characterization of `FWAdditive` on nonempty `(XVal, ZVal)`. -/
theorem fWAdditive_iff_crossDiff_eq_zero [AddCommGroup WVal] [Nonempty XVal] [Nonempty ZVal] :
    M.FWAdditive ↔ ∀ x0 x1 z0 z1 uW,
      M.fW x1 z1 uW - M.fW x0 z1 uW = M.fW x1 z0 uW - M.fW x0 z0 uW := by
  refine ⟨fun ⟨g1, g2, hg⟩ _ _ _ _ _ ↦ by simp only [hg]; abel, fun h ↦ ?_⟩
  obtain ⟨x0⟩ := ‹Nonempty XVal›; obtain ⟨z0⟩ := ‹Nonempty ZVal›
  refine ⟨fun x uW ↦ M.fW x z0 uW, fun z uW ↦ M.fW x0 z uW - M.fW x0 z0 uW, fun x z uW ↦ ?_⟩
  dsimp only; calc M.fW x z uW = (M.fW x z uW - M.fW x0 z uW) + M.fW x0 z uW := by abel
    _ = (M.fW x z0 uW - M.fW x0 z0 uW) + M.fW x0 z uW := by rw [h x0 x z0 z uW]
    _ = M.fW x z0 uW + (M.fW x0 z uW - M.fW x0 z0 uW) := by abel
/-- Cross-difference characterization of `FYXAdditive` on nonempty `(XVal, ZVal, WVal)`. -/
theorem fYXAdditive_iff_crossDiff_eq_zero [Nonempty XVal] [Nonempty ZVal] [Nonempty WVal] :
    M.FYXAdditive ↔ ∀ x0 x1 z0 z1 w0 w1 uY,
      M.fY x1 z1 w1 uY - M.fY x0 z1 w1 uY = M.fY x1 z0 w0 uY - M.fY x0 z0 w0 uY := by
  refine ⟨fun ⟨f1, f2, hf⟩ _ _ _ _ _ _ _ ↦ by simp only [hf]; ring, fun h ↦ ?_⟩
  obtain ⟨x0⟩ := ‹Nonempty XVal›; obtain ⟨z0⟩ := ‹Nonempty ZVal›; obtain ⟨w0⟩ := ‹Nonempty WVal›
  exact ⟨fun x uY ↦ M.fY x z0 w0 uY, fun z w uY ↦ M.fY x0 z w uY - M.fY x0 z0 w0 uY,
    fun x z w uY ↦ by dsimp only; linarith [h x0 x z0 z w0 w uY]⟩
/-! ### Appendix B: Structural Decision Trees (Figs. 4--6) -/
/-- Absence of a `(Z, W)` interaction term $f_y(Z, W, U_y)$ in `f_Y` (Fig. 5). -/
def NoFYZWInteraction : Prop :=
  ∃ (f1 : XVal → ZVal → UY → ℝ) (f2 : XVal → WVal → UY → ℝ),
    ∀ x z w uY, M.fY x z w uY = f1 x z uY + f2 x w uY
theorem noFYZWInteraction_def : M.NoFYZWInteraction =
    (∃ (f1 : XVal → ZVal → UY → ℝ) (f2 : XVal → WVal → UY → ℝ),
      ∀ x z w uY, M.fY x z w uY = f1 x z uY + f2 x w uY) := rfl
/-- Affine-linear dependence of `f_Y` on `W` at each `(X, Z, U_Y)` (Fig. 5). -/
def FYAffineLinearW [AddCommGroup WVal] [Module ℝ WVal] : Prop :=
  ∃ (f0 : XVal → ZVal → UY → ℝ) (L : XVal → ZVal → UY → (WVal →ₗ[ℝ] ℝ)),
    ∀ x z w uY, M.fY x z w uY = f0 x z uY + L x z uY w
theorem fYAffineLinearW_def [AddCommGroup WVal] [Module ℝ WVal] : M.FYAffineLinearW =
    (∃ (f0 : XVal → ZVal → UY → ℝ) (L : XVal → ZVal → UY → (WVal →ₗ[ℝ] ℝ)),
      ∀ x z w uY, M.fY x z w uY = f0 x z uY + L x z uY w) := rfl
/-- Absence of a three-way `(X, Z, W)` interaction term $f_y(X, Z, W, U_y)$ in `f_Y` (Fig. 6). -/
def NoFYXZWInteraction : Prop :=
  ∃ (f1 : XVal → ZVal → UY → ℝ) (f2 : XVal → WVal → UY → ℝ) (f3 : ZVal → WVal → UY → ℝ),
    ∀ x z w uY, M.fY x z w uY = f1 x z uY + f2 x w uY + f3 z w uY
theorem noFYXZWInteraction_def : M.NoFYXZWInteraction =
    (∃ (f1 : XVal → ZVal → UY → ℝ) (f2 : XVal → WVal → UY → ℝ) (f3 : ZVal → WVal → UY → ℝ),
      ∀ x z w uY, M.fY x z w uY = f1 x z uY + f2 x w uY + f3 z w uY) := rfl
/-- Linearity in `W` of the `(X, W)` cross-difference of `f_Y` (Fig. 6). -/
def FYXWLinearInW [AddCommGroup WVal] [Module ℝ WVal] : Prop :=
  ∃ Λ : XVal → XVal → ZVal → UY → (WVal →ₗ[ℝ] ℝ),
    ∀ x0 x1 z w uY, M.strDEIEDiff x0 x1 z 0 w uY = Λ x0 x1 z uY w
theorem fYXWLinearInW_def [AddCommGroup WVal] [Module ℝ WVal] : M.FYXWLinearInW =
    (∃ Λ : XVal → XVal → ZVal → UY → (WVal →ₗ[ℝ] ℝ),
      ∀ x0 x1 z w uY, M.strDEIEDiff x0 x1 z 0 w uY = Λ x0 x1 z uY w) := rfl
theorem noFYZWInteraction_and_fYAffineLinearW_iff [AddCommGroup WVal] [Module ℝ WVal] :
    M.NoFYZWInteraction ∧ M.FYAffineLinearW ↔ M.FYLinearWNoZW := by
  refine ⟨fun ⟨⟨h1, h2, hzw⟩, ⟨g0, L, hlin⟩⟩ ↦ ?_,
    fun ⟨f1, L, hf⟩ ↦ ⟨⟨f1, fun x w uY ↦ L x uY w, hf⟩, ⟨f1, fun x _ uY ↦ L x uY, hf⟩⟩⟩
  by_cases hZ : Nonempty ZVal
  · obtain ⟨z0⟩ := hZ; refine ⟨g0, fun x uY ↦ L x z0 uY, fun x z w uY ↦ ?_⟩
    have h0z : M.fY x z 0 uY = g0 x z uY := by simpa using hlin x z 0 uY
    have h0z0 : M.fY x z0 0 uY = g0 x z0 uY := by simpa using hlin x z0 0 uY
    linarith [hlin x z w uY, hlin x z0 w uY, h0z, h0z0,
      hzw x z w uY, hzw x z 0 uY, hzw x z0 w uY, hzw x z0 0 uY]
  · exact ⟨fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun _ z _ _ ↦ (not_nonempty_iff.mp hZ).elim z⟩

theorem noFYXZWInteraction_and_fYXWLinearInW_iff [AddCommGroup WVal] [Module ℝ WVal] :
    M.NoFYXZWInteraction ∧ M.FYXWLinearInW ↔ M.FYLinearWNoXZW := by
  refine ⟨fun ⟨⟨h1, h2, h3, hxzw⟩, ⟨Λ, hlin⟩⟩ ↦ ?_, fun ⟨f1, L, f3, hf⟩ ↦
    ⟨⟨f1, fun x w uY ↦ L x uY w, f3, hf⟩, ⟨fun x0 x1 _ uY ↦ L x1 uY - L x0 uY, fun _ _ _ _ _ ↦ by
      simp only [strDEIEDiff_def, hf, map_zero, LinearMap.sub_apply]; ring⟩⟩⟩
  by_cases hX : Nonempty XVal
  · obtain ⟨x0⟩ := hX; by_cases hZ : Nonempty ZVal
    · obtain ⟨z0⟩ := hZ
      refine ⟨fun x z uY ↦ h1 x z uY + (h2 x 0 uY - h2 x0 0 uY), fun x uY ↦ Λ x0 x z0 uY,
        fun z w uY ↦ h3 z w uY + h2 x0 w uY, fun x z w uY ↦ ?_⟩
      dsimp only; have hΛ := hlin x0 x z0 w uY
      rw [strDEIEDiff_def, hxzw x z0 w uY, hxzw x0 z0 w uY, hxzw x z0 0 uY, hxzw x0 z0 0 uY] at hΛ
      linarith [hxzw x z w uY, hΛ]
    · exact ⟨0, 0, 0, fun _ z _ _ ↦ (not_nonempty_iff.mp hZ).elim z⟩
  · exact ⟨0, 0, 0, fun x _ _ _ ↦ (not_nonempty_iff.mp hX).elim x⟩

/-- **Appendix B, Figure 4**: `DE-SE` decision-tree evaluator. -/
noncomputable def evalDESETree : Bool := by
  classical exact if ¬ M.FXIndepZ then
    if ¬ M.FWIndepZ then decide (¬ M.FYXAdditive) else decide (¬ M.NoFYXZInteraction) else false
/-- **Appendix B, Figure 5**: `IE-SE` decision-tree evaluator. -/
noncomputable def evalIESETree [AddCommGroup WVal] [Module ℝ WVal] : Bool := by
  classical exact if ¬ M.FXIndepZ then
    if ¬ M.FWIndepX then
      if ¬ M.FWAdditive then decide (¬ M.FYIndepW)
      else if ¬ M.NoFYZWInteraction then true else decide (¬ M.FYAffineLinearW)
    else false else false
/-- **Appendix B, Figure 6**: `DE-IE-SE` decision-tree evaluator.
Figure 6 (`A2StrDecisionTrees.tex` l. 137) tests $f_y(X, W, U_y)$ (`¬ NoFXWInteraction`) under
non-additive `f_W`, matching Definition 12(iv) and generalizing Appendix C's `W → Y` leaf. -/
noncomputable def evalDEIESETree [AddCommGroup WVal] [Module ℝ WVal] : Bool := by
  classical exact if ¬ M.FXIndepZ then
    if ¬ M.FWIndepX then
      if ¬ M.FWAdditive then decide (¬ M.NoFXWInteraction)
      else if ¬ M.NoFYXZWInteraction then true else decide (¬ M.FYXWLinearInW)
    else false else false

private theorem tree4_eq_false_iff {pXZ pWX pWAdd pL1 pL2 pLin pR : Prop}
    [Decidable (¬ pXZ)] [Decidable (¬ pWX)] [Decidable (¬ pWAdd)]
    [Decidable (¬ pL1)] [Decidable (¬ pL2)] [Decidable (¬ pR)]
    (hL : pL1 ∧ pL2 ↔ pLin) (hR : pR → pLin) :
    (if ¬ pXZ then if ¬ pWX then
       if ¬ pWAdd then decide (¬ pR) else if ¬ pL1 then true else decide (¬ pL2)
     else false else false) = false ↔ pXZ ∨ pWX ∨ (pWAdd ∧ pLin) ∨ pR := by
  by_cases hXZ : pXZ; · simp [hXZ]
  by_cases hWX : pWX; · simp [hXZ, hWX]
  by_cases hWAdd : pWAdd
  · by_cases h1 : pL1
    · simp only [hXZ, not_false_eq_true, ↓reduceIte, hWX, hWAdd, not_true_eq_false, h1,
        decide_eq_false_iff_not, not_not, true_and, false_or]
      exact ⟨fun h2 ↦ Or.inl (hL.mp ⟨h1, h2⟩), fun h ↦ (hL.mpr (h.elim id hR)).2⟩
    · simp only [hXZ, not_false_eq_true, ↓reduceIte, hWX, hWAdd, not_true_eq_false, h1,
        Bool.true_eq_false, true_and, false_or, false_iff, not_or]
      exact ⟨fun hl ↦ h1 (hL.mpr hl).1, fun hr ↦ h1 (hL.mpr (hR hr)).1⟩
  · simp [hXZ, hWX, hWAdd]

/-- Figure 4 returns `\ding{56}` (`false`) if and only if `StrDESEZero` holds. -/
theorem evalDESETree_eq_false_iff_strDESEZero : M.evalDESETree = false ↔ M.StrDESEZero := by
  unfold evalDESETree StrDESEZero; by_cases hXZ : M.FXIndepZ; · simp [hXZ]
  by_cases hWZ : M.FWIndepZ
  · simp only [hXZ, not_false_eq_true, ↓reduceIte, hWZ, not_true_eq_false,
      decide_eq_false_iff_not, not_not, true_and, false_or]
    exact ⟨Or.inl, fun h ↦ h.elim id noFYXZInteraction_of_fYXAdditive⟩
  · simp [hXZ, hWZ]
/-- Figure 5 returns `\ding{56}` (`false`) if and only if `StrIESEZero` holds. -/
theorem evalIESETree_eq_false_iff_strIESEZero [AddCommGroup WVal] [Module ℝ WVal] :
    M.evalIESETree = false ↔ M.StrIESEZero := by
  classical
  unfold evalIESETree StrIESEZero
  exact tree4_eq_false_iff (pXZ := M.FXIndepZ) (pWX := M.FWIndepX) (pWAdd := M.FWAdditive)
    M.noFYZWInteraction_and_fYAffineLinearW_iff fYLinearWNoZW_of_fYIndepW
/-- Figure 6 returns `\ding{56}` (`false`) if and only if `StrDEIESEZero` holds. -/
theorem evalDEIESETree_eq_false_iff_strDEIESEZero [AddCommGroup WVal] [Module ℝ WVal] :
    M.evalDEIESETree = false ↔ M.StrDEIESEZero := by
  classical
  unfold evalDEIESETree StrDEIESEZero
  exact tree4_eq_false_iff (pXZ := M.FXIndepZ) (pWX := M.FWIndepX) (pWAdd := M.FWAdditive)
    M.noFYXZWInteraction_and_fYXWLinearInW_iff fYLinearWNoXZW_of_noFXWInteraction
theorem evalDEIESETree_eq_false_imp_strDEIESEZero [AddCommGroup WVal] [Module ℝ WVal]
    (h : M.evalDEIESETree = false) : M.StrDEIESEZero :=
  M.evalDEIESETree_eq_false_iff_strDEIESEZero.mp h

/-! ### Section 4, Definition 13, SBEs, and Theorem 2 -/

/-- Second-order causal-spurious contrast wrapper for `x-DE-SE`. -/
def xDESEContrast (x0 x1 : XVal) : SecondOrderSpuriousContrast Ω :=
  ⟨M.poY x0, M.poYNested x1 x0, M.eventX x0, M.eventX x1⟩
theorem xDESEContrast_def (x0 x1 : XVal) :
    M.xDESEContrast x0 x1 = ⟨M.poY x0, M.poYNested x1 x0, M.eventX x0, M.eventX x1⟩ := rfl
/-- Second-order causal-spurious contrast wrapper for `x-IE-SE`. -/
def xIESEContrast (x0 x1 : XVal) : SecondOrderSpuriousContrast Ω :=
  ⟨M.poY x0, M.poYNested x0 x1, M.eventX x0, M.eventX x1⟩
theorem xIESEContrast_def (x0 x1 : XVal) :
    M.xIESEContrast x0 x1 = ⟨M.poY x0, M.poYNested x0 x1, M.eventX x0, M.eventX x1⟩ := rfl
/-- Third-order causal-causal-spurious contrast wrapper for `x-DE-IE-SE`. -/
def xDEIESEContrast (x0 x1 : XVal) : ThirdOrderCausalSpuriousContrast Ω :=
  ⟨M.poYNested x0 x0, M.poYNested x1 x0, M.poYNested x0 x1, M.poYNested x1 x1,
    M.eventX x0, M.eventX x1⟩
theorem xDEIESEContrast_def (x0 x1 : XVal) : M.xDEIESEContrast x0 x1 =
    ⟨M.poYNested x0 x0, M.poYNested x1 x0, M.poYNested x0 x1, M.poYNested x1 x1,
      M.eventX x0, M.eventX x1⟩ := rfl

section GranularMeasures
variable [MeasurableSpace Ω]

/-- **Definition 13**: `x-DE-SE`. -/
noncomputable def xDESE (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  (M.poExp μ x1 x0 x1 - M.poExp μ x0 x0 x1) - (M.poExp μ x1 x0 x0 - M.poExp μ x0 x0 x0)
theorem xDESE_def (μ : Measure Ω) (x0 x1 : XVal) : M.xDESE μ x0 x1 =
    (M.poExp μ x1 x0 x1 - M.poExp μ x0 x0 x1) - (M.poExp μ x1 x0 x0 - M.poExp μ x0 x0 x0) := rfl
/-- **Definition 13**: `x-IE-SE`. -/
noncomputable def xIESE (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  (M.poExp μ x0 x1 x1 - M.poExp μ x0 x0 x1) - (M.poExp μ x0 x1 x0 - M.poExp μ x0 x0 x0)
theorem xIESE_def (μ : Measure Ω) (x0 x1 : XVal) : M.xIESE μ x0 x1 =
    (M.poExp μ x0 x1 x1 - M.poExp μ x0 x0 x1) - (M.poExp μ x0 x1 x0 - M.poExp μ x0 x0 x0) := rfl
/-- **Definition 13**: `x-DE-IE-SE`. -/
noncomputable def xDEIESE (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  ((M.poExp μ x1 x1 x1 - M.poExp μ x0 x1 x1) - (M.poExp μ x1 x0 x1 - M.poExp μ x0 x0 x1)) -
    ((M.poExp μ x1 x1 x0 - M.poExp μ x0 x1 x0) - (M.poExp μ x1 x0 x0 - M.poExp μ x0 x0 x0))
theorem xDEIESE_def (μ : Measure Ω) (x0 x1 : XVal) : M.xDEIESE μ x0 x1 =
    ((M.poExp μ x1 x1 x1 - M.poExp μ x0 x1 x1) - (M.poExp μ x1 x0 x1 - M.poExp μ x0 x0 x1)) -
      ((M.poExp μ x1 x1 x0 - M.poExp μ x0 x1 x0) - (M.poExp μ x1 x0 x0 - M.poExp μ x0 x0 x0)) := rfl

theorem xDESE_eq_xDE_sub (μ : Measure Ω) (x0 x1 : XVal) :
    M.xDESE μ x0 x1 = M.xDE μ x0 x1 x1 - M.xDE μ x0 x1 x0 := rfl
theorem xIESE_eq_xIE_sub (μ : Measure Ω) (x0 x1 : XVal) :
    M.xIESE μ x0 x1 = M.xIE μ x0 x1 x1 - M.xIE μ x0 x1 x0 := rfl
theorem xDEIESE_eq_xDEIE_sub (μ : Measure Ω) (x0 x1 : XVal) :
    M.xDEIESE μ x0 x1 = M.xDEIE μ x0 x1 x1 - M.xDEIE μ x0 x1 x0 := rfl
theorem xDESE_eq_contrast_eval (μ : Measure Ω) (x0 x1 : XVal) :
    M.xDESE μ x0 x1 = (M.xDESEContrast x0 x1).toSecondOrderContrast.eval μ := rfl
theorem xIESE_eq_contrast_eval (μ : Measure Ω) (x0 x1 : XVal) :
    M.xIESE μ x0 x1 = (M.xIESEContrast x0 x1).toSecondOrderContrast.eval μ := rfl
theorem xDEIESE_eq_contrast_eval (μ : Measure Ω) (x0 x1 : XVal) :
    M.xDEIESE μ x0 x1 = (M.xDEIESEContrast x0 x1).toThirdOrderContrast.eval μ := rfl
/-- Structural basis expansion of `x-DE-SE` (`4Granular.tex` line 115). -/
theorem xDESE_eq_sum_unitPosterior [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (x0 x1 : XVal) :
    M.xDESE μ x0 x1 = ∑ u : Ω, (M.poYNested x1 x0 u - M.poY x0 u) *
      (unitPosterior μ (M.eventX x1) u - unitPosterior μ (M.eventX x0) u) :=
  (M.xDESEContrast x0 x1).eval_eq_sum_unitPosterior μ
/-- Structural basis expansion of `x-IE-SE` (`4Granular.tex` line 119). -/
theorem xIESE_eq_sum_unitPosterior [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (x0 x1 : XVal) :
    M.xIESE μ x0 x1 = ∑ u : Ω, (M.poYNested x0 x1 u - M.poY x0 u) *
      (unitPosterior μ (M.eventX x1) u - unitPosterior μ (M.eventX x0) u) :=
  (M.xIESEContrast x0 x1).eval_eq_sum_unitPosterior μ
/-- Structural basis expansion of `x-DE-IE-SE` (`4Granular.tex` lines 123--124). -/
theorem xDEIESE_eq_sum_unitPosterior [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (x0 x1 : XVal) :
    M.xDEIESE μ x0 x1 = ∑ u : Ω, ((M.poYNested x1 x1 u - M.poYNested x0 x1 u) -
        (M.poYNested x1 x0 u - M.poYNested x0 x0 u)) *
      (unitPosterior μ (M.eventX x1) u - unitPosterior μ (M.eventX x0) u) :=
  (M.xDEIESEContrast x0 x1).eval_eq_sum_unitPosterior μ
/-- Cancellation of intermediate terms $T_1, \dots, T_4$ (`A1TheoremProofs.tex` lines 25--34). -/
theorem xDESE_add_xIESE_add_xDEIESE_eq_xTESE (μ : Measure Ω) (x0 x1 : XVal) :
    M.xDESE μ x0 x1 + M.xIESE μ x0 x1 + M.xDEIESE μ x0 x1 = M.xTESE μ x0 x1 := by
  rw [M.xTESE_def, M.xDESE_def, M.xIESE_def, M.xDEIESE_def]; ring
/-- **Theorem 2**: seven-term additive decomposition of `tv`. -/
theorem tv_eq_seven_term_granular (μ : Measure Ω) (x0 x1 : XVal) :
    M.tv μ x0 x1 = M.xDE μ x0 x1 x0 + M.xIE μ x0 x1 x0 + M.xSE μ x0 x1 +
      M.xDEIE μ x0 x1 x0 + M.xDESE μ x0 x1 + M.xIESE μ x0 x1 + M.xDEIESE μ x0 x1 := by
  rw [M.tv_eq_poExp_sub, M.xDE_def, M.xIE_def, M.xSE_def, M.xDEIE_def,
    M.xDESE_def, M.xIESE_def, M.xDEIESE_def]; ring
end GranularMeasures

/-! ### Section 4, Proposition 3 & Appendix C: Structural Admissibility on Markovian Spaces -/

section Admissibility
private theorem nonempty_of_measure_ne_zero' [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
    (hE : μ E ≠ 0) : E.Nonempty := by
  by_contra h; exact hE (by rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty])

section MeasurableHelpers
variable {M} [mΩ : MeasurableSpace Ω] [MeasurableSpace ZVal] [MeasurableSpace XVal]
  [MeasurableSpace WVal] [MeasurableSpace UZ] [MeasurableSpace UX]
  [MeasurableSpace UW] [MeasurableSpace UY] {μ : Measure Ω}

private theorem measurable_poYNested_biSup (hM : M.IsMarkovian μ) {T : Set (Fin 4)}
    (h0 : 0 ∈ T) (h2 : 2 ∈ T) (h3 : 3 ∈ T) (x_y x_w : XVal) :
    Measurable[⨆ i ∈ T, M.exogMeasurableSpace i] (M.poYNested x_y x_w) := by
  have hfW := hM.measurable_fW; have hfY := hM.measurable_fY; have hZ := hM.measurable_obsZ_biSup h0
  have huW := hM.measurable_uW_biSup h2; have huY := hM.measurable_uY_biSup h3
  let : MeasurableSpace Ω := ⨆ i ∈ T, M.exogMeasurableSpace i
  exact hfY.comp (measurable_const.prodMk (hZ.prodMk
    ((hfW.comp (measurable_const.prodMk (hZ.prodMk huW))).prodMk huY)))
private theorem measurable_fY_fW_diff (hM : M.IsMarkovian μ) (a b c d : XVal) (z₀ : ZVal) :
    Measurable[⨆ i ∈ ({2, 3} : Set (Fin 4)), M.exogMeasurableSpace i]
      (fun ω ↦ M.fY a z₀ (M.fW b z₀ (M.uW ω)) (M.uY ω) -
        M.fY c z₀ (M.fW d z₀ (M.uW ω)) (M.uY ω)) := by
  have hfW := hM.measurable_fW; have hfY := hM.measurable_fY
  have huW := hM.measurable_uW_biSup (S := {2, 3}) (by simp)
  have huY := hM.measurable_uY_biSup (S := {2, 3}) (by simp)
  let : MeasurableSpace Ω := ⨆ i ∈ ({2, 3} : Set (Fin 4)), M.exogMeasurableSpace i
  have hg (x y : XVal) : Measurable (fun ω ↦ M.fY x z₀ (M.fW y z₀ (M.uW ω)) (M.uY ω)) :=
    hfY.comp (measurable_const.prodMk (measurable_const.prodMk
      ((hfW.comp (measurable_const.prodMk (measurable_const.prodMk huW))).prodMk huY)))
  exact (hg a b).sub (hg c d)
private theorem measurable_fY_uY_diff (hM : M.IsMarkovian μ) {T : Set (Fin 4)}
    (h3 : 3 ∈ T) (a b : XVal) (z₀ : ZVal) (w₀ : WVal) :
    Measurable[⨆ i ∈ T, M.exogMeasurableSpace i]
      (fun ω ↦ M.fY a z₀ w₀ (M.uY ω) - M.fY b z₀ w₀ (M.uY ω)) := by
  have hfY := hM.measurable_fY; have huY := hM.measurable_uY_biSup h3
  let : MeasurableSpace Ω := ⨆ i ∈ T, M.exogMeasurableSpace i
  have hg (x : XVal) : Measurable (fun ω ↦ M.fY x z₀ w₀ (M.uY ω)) :=
    hfY.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk huY)))
  exact (hg a).sub (hg b)
end MeasurableHelpers

section EventXAdmissibility
variable {M} [mΩ : MeasurableSpace Ω] [MeasurableSpace ZVal] [MeasurableSpace XVal]
  [MeasurableSingletonClass XVal] [MeasurableSpace WVal] [MeasurableSpace UZ] [MeasurableSpace UX]
  [MeasurableSpace UW] [MeasurableSpace UY] {μ : Measure Ω}

private theorem measurableSet_eventX (hM : M.IsMarkovian μ) (x : XVal) :
    MeasurableSet (M.eventX x) := hM.measurable_obsX (measurableSet_singleton x)
private theorem condExpEvent_eventX_eq_of_indep [IsFiniteMeasure μ] (hM : M.IsMarkovian μ)
    {S T : Set (Fin 4)} (hST : Disjoint S T)
    (hX : Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.obsX)
    {x0 x1 : XVal} (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    {Y : Ω → ℝ} (hY : Measurable[⨆ i ∈ T, M.exogMeasurableSpace i] Y) :
    condExpEvent μ Y (M.eventX x1) = condExpEvent μ Y (M.eventX x0) := by
  have hind := hM.indep_biSup_disjoint hST
  have hE (x : XVal) : MeasurableSet[⨆ i ∈ S, M.exogMeasurableSpace i] (M.eventX x) := by
    have hs : MeasurableSet ({x} : Set XVal) := measurableSet_singleton x
    let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i; exact hX hs
  rw [condExpEvent_eq_integral_of_indep (hM.biSup_le _) (hM.biSup_le _) hind (hE x1) hx1 hY,
    condExpEvent_eq_integral_of_indep (hM.biSup_le _) (hM.biSup_le _) hind (hE x0) hx0 hY]
private theorem poExp_diff_eq_zero_of_biSup [IsFiniteMeasure μ] (hM : M.IsMarkovian μ)
    {x0 x1 a b c d : XVal} (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hab : Integrable (M.poYNested a b) μ) (hcd : Integrable (M.poYNested c d) μ) {Y' : Ω → ℝ}
    (hY' : Measurable[⨆ i ∈ ({2, 3} : Set (Fin 4)), M.exogMeasurableSpace i] Y')
    (heq : ∀ ω, M.poYNested a b ω - M.poYNested c d ω = Y' ω) :
    (M.poExp μ a b x1 - M.poExp μ c d x1) - (M.poExp μ a b x0 - M.poExp μ c d x0) = 0 := by
  rw [poExp_def, poExp_def, poExp_def, poExp_def,
    ← condExpEvent_sub_of_integrableOn (measurableSet_eventX hM x1)
      hab.integrableOn hcd.integrableOn,
    ← condExpEvent_sub_of_integrableOn (measurableSet_eventX hM x0)
      hab.integrableOn hcd.integrableOn,
    condExpEvent_eventX_eq_of_indep hM (S := {0, 1}) (T := {2, 3}) (by simp)
      (hM.measurable_obsX_biSup (by simp) (by simp)) hx0 hx1 (funext heq ▸ hY'), sub_self]
private theorem poExp_eq_of_fXIndepZ [IsFiniteMeasure μ] (hM : M.IsMarkovian μ)
    (hXZ : M.FXIndepZ) {x0 x1 : XVal} (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (x_y x_w : XVal) : M.poExp μ x_y x_w x1 = M.poExp μ x_y x_w x0 := by
  obtain ⟨ω₀, _⟩ := nonempty_of_measure_ne_zero' hx0; obtain ⟨gX, hgX⟩ := hXZ
  have hobsX : M.obsX = fun ω ↦ M.fX (M.obsZ ω₀) (M.uX ω) := by ext ω; simp [obsX_apply, hgX]
  have hX : Measurable[⨆ i ∈ ({1} : Set (Fin 4)), M.exogMeasurableSpace i] M.obsX := by
    have hfX := hM.measurable_fX; have huX := hM.measurable_uX_biSup (S := {1}) (by simp)
    let : MeasurableSpace Ω := ⨆ i ∈ ({1} : Set (Fin 4)), M.exogMeasurableSpace i
    rw [hobsX]; exact hfX.comp (measurable_const.prodMk huX)
  exact condExpEvent_eventX_eq_of_indep hM (S := {1}) (T := {0, 2, 3}) (by simp) hX hx0 hx1
    (measurable_poYNested_biSup hM (by simp) (by simp) (by simp) x_y x_w)

/-- **Proposition 3(a)**: `StrDESEZero → xDESE = 0`. -/
theorem xDESE_eq_zero_of_strDESEZero [IsProbabilityMeasure μ] (hM : M.IsMarkovian μ)
    {x0 x1 : XVal} (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hint10 : Integrable (M.poYNested x1 x0) μ) (hint00 : Integrable (M.poYNested x0 x0) μ)
    (hStr : M.StrDESEZero) : M.xDESE μ x0 x1 = 0 := by
  obtain ⟨ω₀, _⟩ := nonempty_of_measure_ne_zero' hx0
  rcases hStr with hXZ | ⟨⟨gW, hgW⟩, ⟨f1, f2, hfY⟩⟩ | ⟨f1, f2, hfY⟩
  · simp only [xDESE, poExp_eq_of_fXIndepZ hM hXZ hx0 hx1]; ring
  · exact poExp_diff_eq_zero_of_biSup hM hx0 hx1 hint10 hint00
      (measurable_fY_fW_diff hM x1 x0 x0 x0 (M.obsZ ω₀)) fun ω ↦ by
        simp only [poYNested_apply, show M.poW x0 ω = M.fW x0 (M.obsZ ω₀) (M.uW ω) by
          simp [poW_apply, hgW], hfY]; ring
  · exact poExp_diff_eq_zero_of_biSup hM hx0 hx1 hint10 hint00
      (measurable_fY_uY_diff hM (by simp) x1 x0 (M.obsZ ω₀) (M.obsW ω₀)) fun ω ↦ by
        simp only [poYNested_apply, hfY]; ring
/-- **Proposition 3(b)**: `StrIESEZero → xIESE = 0`. -/
theorem xIESE_eq_zero_of_strIESEZero [AddCommGroup WVal] [Module ℝ WVal] [IsProbabilityMeasure μ]
    (hM : M.IsMarkovian μ) {x0 x1 : XVal} (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hint01 : Integrable (M.poYNested x0 x1) μ) (hint00 : Integrable (M.poYNested x0 x0) μ)
    (hStr : M.StrIESEZero) : M.xIESE μ x0 x1 = 0 := by
  obtain ⟨ω₀, _⟩ := nonempty_of_measure_ne_zero' hx0
  rcases hStr with hXZ | ⟨gW, hgW⟩ | ⟨⟨g1, g2, hgW⟩, ⟨f1, L, hfY⟩⟩ | ⟨gY, hgY⟩
  · simp only [xIESE, poExp_eq_of_fXIndepZ hM hXZ hx0 hx1]; ring
  · have hpo : M.poYNested x0 x1 = M.poYNested x0 x0 := by
      ext ω; rw [poYNested_apply, poYNested_apply, poW_apply, poW_apply, hgW, hgW]
    rw [xIESE, poExp_def, poExp_def, poExp_def, poExp_def, hpo]; ring
  · let z₀ := M.obsZ ω₀
    exact poExp_diff_eq_zero_of_biSup hM hx0 hx1 hint01 hint00
      (measurable_fY_fW_diff hM x0 x1 x0 x0 z₀) fun ω ↦ by
        have hw : M.poW x1 ω - M.poW x0 ω = M.fW x1 z₀ (M.uW ω) - M.fW x0 z₀ (M.uW ω) := by
          simp only [poW_apply, hgW]; abel
        have hL : L x0 (M.uY ω) (M.poW x1 ω) - L x0 (M.uY ω) (M.poW x0 ω) =
            L x0 (M.uY ω) (M.fW x1 z₀ (M.uW ω)) - L x0 (M.uY ω) (M.fW x0 z₀ (M.uW ω)) := by
          rw [← map_sub, hw, map_sub]
        simp only [poYNested_apply, hfY]; linarith [hL]
  · have hpo : M.poYNested x0 x1 = M.poYNested x0 x0 := by
      ext ω; rw [poYNested_apply, poYNested_apply, hgY, hgY]
    rw [xIESE, poExp_def, poExp_def, poExp_def, poExp_def, hpo]; ring
/-- **Proposition 3(c)**: `StrDEIESEZero` implies
`xDEIESE = 0`. -/
theorem xDEIESE_eq_zero_of_strDEIESEZero [AddCommGroup WVal] [Module ℝ WVal]
    [IsProbabilityMeasure μ] (hM : M.IsMarkovian μ) {x0 x1 : XVal}
    (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hint11 : Integrable (M.poYNested x1 x1) μ) (hint01 : Integrable (M.poYNested x0 x1) μ)
    (hint10 : Integrable (M.poYNested x1 x0) μ) (hint00 : Integrable (M.poYNested x0 x0) μ)
    (hStr : M.StrDEIESEZero) : M.xDEIESE μ x0 x1 = 0 := by
  obtain ⟨ω₀, _⟩ := nonempty_of_measure_ne_zero' hx0
  have hcombine (x : XVal) :
      (M.poExp μ x1 x1 x - M.poExp μ x0 x1 x) - (M.poExp μ x1 x0 x - M.poExp μ x0 x0 x) =
        condExpEvent μ (fun ω ↦ (M.poYNested x1 x1 ω - M.poYNested x0 x1 ω) -
          (M.poYNested x1 x0 ω - M.poYNested x0 x0 ω)) (M.eventX x) := by
    have hEx := measurableSet_eventX hM x
    rw [poExp_def, poExp_def, poExp_def, poExp_def,
      ← condExpEvent_sub_of_integrableOn hEx hint11.integrableOn hint01.integrableOn,
      ← condExpEvent_sub_of_integrableOn hEx hint10.integrableOn hint00.integrableOn]
    exact (condExpEvent_sub_of_integrableOn hEx (hint11.integrableOn.sub hint01.integrableOn)
      (hint10.integrableOn.sub hint00.integrableOn)).symm
  rcases hStr with hXZ | ⟨gW, hgW⟩ | ⟨⟨g1, g2, hgW⟩, ⟨f1, L, f3, hfY⟩⟩ | ⟨f1, f2, hfY⟩
  · simp only [xDEIESE, poExp_eq_of_fXIndepZ hM hXZ hx0 hx1]; ring
  · have hpo (a : XVal) : M.poYNested a x1 = M.poYNested a x0 := by
      ext ω; rw [poYNested_apply, poYNested_apply, poW_apply, poW_apply, hgW, hgW]
    rw [xDEIESE]; simp_rw [poExp_def, hpo]; ring
  · let z₀ := M.obsZ ω₀
    have hdiff : (fun ω ↦ (M.poYNested x1 x1 ω - M.poYNested x0 x1 ω) -
          (M.poYNested x1 x0 ω - M.poYNested x0 x0 ω)) =
        fun ω ↦ (M.fY x1 z₀ (M.fW x1 z₀ (M.uW ω)) (M.uY ω) -
            M.fY x0 z₀ (M.fW x1 z₀ (M.uW ω)) (M.uY ω)) -
          (M.fY x1 z₀ (M.fW x0 z₀ (M.uW ω)) (M.uY ω) -
            M.fY x0 z₀ (M.fW x0 z₀ (M.uW ω)) (M.uY ω)) := by
      ext ω
      have hw : M.poW x1 ω - M.poW x0 ω = M.fW x1 z₀ (M.uW ω) - M.fW x0 z₀ (M.uW ω) := by
        simp only [poW_apply, hgW]; abel
      have hL (a : XVal) : L a (M.uY ω) (M.poW x1 ω) - L a (M.uY ω) (M.poW x0 ω) =
          L a (M.uY ω) (M.fW x1 z₀ (M.uW ω)) - L a (M.uY ω) (M.fW x0 z₀ (M.uW ω)) := by
        rw [← map_sub, hw, map_sub]
      simp only [poYNested_apply, hfY]; linarith [hL x1, hL x0]
    have hmeas : Measurable[⨆ i ∈ ({2, 3} : Set (Fin 4)), M.exogMeasurableSpace i]
        (fun ω ↦ (M.poYNested x1 x1 ω - M.poYNested x0 x1 ω) -
          (M.poYNested x1 x0 ω - M.poYNested x0 x0 ω)) := by
      have hm1 := measurable_fY_fW_diff hM x1 x1 x0 x1 z₀
      have hm0 := measurable_fY_fW_diff hM x1 x0 x0 x0 z₀
      let : MeasurableSpace Ω := ⨆ i ∈ ({2, 3} : Set (Fin 4)), M.exogMeasurableSpace i
      rw [hdiff]; exact hm1.sub hm0
    rw [xDEIESE, hcombine x1, hcombine x0,
      condExpEvent_eventX_eq_of_indep hM (S := {0, 1}) (T := {2, 3}) (by simp)
        (hM.measurable_obsX_biSup (by simp) (by simp)) hx0 hx1 hmeas, sub_self]
  · have hzero : (fun ω ↦ (M.poYNested x1 x1 ω - M.poYNested x0 x1 ω) -
        (M.poYNested x1 x0 ω - M.poYNested x0 x0 ω)) = fun _ ↦ 0 := by
      ext ω; simp only [poYNested_apply, hfY]; ring
    rw [xDEIESE, hcombine x1, hcombine x0, hzero, condExpEvent_zero, condExpEvent_zero, sub_self]
end EventXAdmissibility
end Admissibility
/-! ### Section 4 Practical Implications & Section 4.1 Population Granularity -/
/-- Unit-level direct-indirect interaction contrast, using the sign
convention `(Y_{x_1} - Y_{x_0, W_{x_1}}) - (Y_{x_1, W_{x_0}} - Y_{x_0})` of `xDEIE` / `strDEIEDiff`
(Section 4.1 Eqs. (54)--(65) write its negation). -/
def unitDEIE (x0 x1 : XVal) (ω : Ω) : ℝ :=
  (M.poY x1 ω - M.poYNested x0 x1 ω) - (M.poYNested x1 x0 ω - M.poY x0 ω)
theorem unitDEIE_def (x0 x1 : XVal) (ω : Ω) : M.unitDEIE x0 x1 ω =
    (M.poY x1 ω - M.poYNested x0 x1 ω) - (M.poYNested x1 x0 ω - M.poY x0 ω) := rfl
theorem unitDEIE_eq_strDEIEDiff (x0 x1 : XVal) (ω : Ω) :
    M.unitDEIE x0 x1 ω = M.strDEIEDiff x0 x1 (M.obsZ ω) (M.poW x0 ω) (M.poW x1 ω) (M.uY ω) := rfl
theorem unitDEIE_eq_zero_of_strDEIEZero (x0 x1 : XVal) (h : M.StrDEIEZero) (ω : Ω) :
    M.unitDEIE x0 x1 ω = 0 := by
  rcases h with ⟨f1, f2, hfY⟩ | ⟨gW, hgW⟩ <;>
    simp only [unitDEIE_def, poY_apply, poYNested_apply, poW_apply, *] <;> ring
section PracticalAndPopulation
variable [MeasurableSpace Ω]
/-- Controlled direct effect $\mathrm{CDE}_{x_0, x_1}(y_w)$ (`4Granular.tex` line 150). -/
noncomputable def cde (μ : Measure Ω) (x0 x1 : XVal) (w : WVal) : ℝ :=
  condExpEvent μ (M.poYXW x1 w) Set.univ - condExpEvent μ (M.poYXW x0 w) Set.univ
theorem cde_def (μ : Measure Ω) (x0 x1 : XVal) (w : WVal) : M.cde μ x0 x1 w =
    condExpEvent μ (M.poYXW x1 w) Set.univ - condExpEvent μ (M.poYXW x0 w) Set.univ := rfl
/-- Jointly controlled direct effect $\mathrm{CDE}_{x_0, x_1}(y_{w, z})$ (`4Granular.tex` 154). -/
noncomputable def cdeZW (μ : Measure Ω) (x0 x1 : XVal) (z : ZVal) (w : WVal) : ℝ :=
  condExpEvent μ (M.poYXZW x1 z w) Set.univ - condExpEvent μ (M.poYXZW x0 z w) Set.univ
theorem cdeZW_def (μ : Measure Ω) (x0 x1 : XVal) (z : ZVal) (w : WVal) : M.cdeZW μ x0 x1 z w =
    condExpEvent μ (M.poYXZW x1 z w) Set.univ - condExpEvent μ (M.poYXZW x0 z w) Set.univ := rfl
/-- Stratum-specific direct effect $z\text{-DE}_{x_0, x_1}(y \mid z)$ (`4Granular.tex` line 158). -/
noncomputable def zDE (μ : Measure Ω) (x0 x1 : XVal) (z : ZVal) : ℝ :=
  condExpEvent μ (M.poYNested x1 x0) (M.eventZ z) - condExpEvent μ (M.poY x0) (M.eventZ z)
theorem zDE_def (μ : Measure Ω) (x0 x1 : XVal) (z : ZVal) : M.zDE μ x0 x1 z =
    condExpEvent μ (M.poYNested x1 x0) (M.eventZ z) - condExpEvent μ (M.poY x0) (M.eventZ z) := rfl
/-- `(x, z)`-stratum direct-indirect interaction (`4Granular.tex` line 192). -/
noncomputable def zxDEIE (μ : Measure Ω) (x0 x1 x : XVal) (z : ZVal) : ℝ :=
  condExpEvent μ (M.unitDEIE x0 x1) (M.eventXZ x z)
theorem zxDEIE_def (μ : Measure Ω) (x0 x1 x : XVal) (z : ZVal) :
    M.zxDEIE μ x0 x1 x z = condExpEvent μ (M.unitDEIE x0 x1) (M.eventXZ x z) := rfl
/-- `z`-specific direct-indirect interaction (`4Granular.tex` lines 200, 203). -/
noncomputable def zDEIE (μ : Measure Ω) (x0 x1 : XVal) (z : ZVal) : ℝ :=
  condExpEvent μ (M.unitDEIE x0 x1) (M.eventZ z)
theorem zDEIE_def (μ : Measure Ω) (x0 x1 : XVal) (z : ZVal) :
    M.zDEIE μ x0 x1 z = condExpEvent μ (M.unitDEIE x0 x1) (M.eventZ z) := rfl
/-- `(x, z, w)`-specific direct-indirect interaction. -/
noncomputable def xzwDEIE (μ : Measure Ω) (x0 x1 x : XVal) (z : ZVal) (w : WVal) : ℝ :=
  condExpEvent μ (M.unitDEIE x0 x1) (M.eventXZW x z w)
theorem xzwDEIE_def (μ : Measure Ω) (x0 x1 x : XVal) (z : ZVal) (w : WVal) :
    M.xzwDEIE μ x0 x1 x z w = condExpEvent μ (M.unitDEIE x0 x1) (M.eventXZW x z w) := rfl

/-- Under `NoFXWInteraction`, `cde` does not vary with `w`. -/
theorem cde_eq_of_noFXWInteraction {μ : Measure Ω} {x0 x1 : XVal} {w0 w1 : WVal}
    (hXW : M.NoFXWInteraction) (h1w1 : Integrable (M.poYXW x1 w1) μ)
    (h0w1 : Integrable (M.poYXW x0 w1) μ) (h1w0 : Integrable (M.poYXW x1 w0) μ)
    (h0w0 : Integrable (M.poYXW x0 w0) μ) : M.cde μ x0 x1 w1 = M.cde μ x0 x1 w0 := by
  obtain ⟨f1, f2, hfY⟩ := hXW
  rw [cde_def, cde_def,
    ← condExpEvent_sub_of_integrableOn MeasurableSet.univ h1w1.integrableOn h0w1.integrableOn,
    ← condExpEvent_sub_of_integrableOn MeasurableSet.univ h1w0.integrableOn h0w0.integrableOn]
  exact condExpEvent_congr fun ω _ ↦ by simp only [poYXW_apply, hfY]; ring
/-- Under `FYXAdditive`, `cdeZW` is invariant across all `(z, w)` levels. -/
theorem cdeZW_eq_of_fYXAdditive {μ : Measure Ω} {x0 x1 : XVal} {z0 z1 : ZVal} {w0 w1 : WVal}
    (hAdd : M.FYXAdditive) (h1 : Integrable (M.poYXZW x1 z1 w1) μ)
    (h0 : Integrable (M.poYXZW x0 z1 w1) μ) (h1' : Integrable (M.poYXZW x1 z0 w0) μ)
    (h0' : Integrable (M.poYXZW x0 z0 w0) μ) : M.cdeZW μ x0 x1 z1 w1 = M.cdeZW μ x0 x1 z0 w0 := by
  obtain ⟨f1, f2, hfY⟩ := hAdd
  rw [cdeZW_def, cdeZW_def,
    ← condExpEvent_sub_of_integrableOn MeasurableSet.univ h1.integrableOn h0.integrableOn,
    ← condExpEvent_sub_of_integrableOn MeasurableSet.univ h1'.integrableOn h0'.integrableOn]
  exact condExpEvent_congr fun ω _ ↦ by simp only [poYXZW_apply, hfY]; ring
/-- If $f_Y(x_1, z, w, u_Y) - f_Y(x_0, z, w, u_Y)$ is independent of `w`, then `xDEIE = 0`. -/
theorem xDEIE_eq_zero_of_fY_diff_indep_w {μ : Measure Ω} {x0 x1 x : XVal}
    (hEx : MeasurableSet (M.eventX x)) (h11 : IntegrableOn (M.poYNested x1 x1) (M.eventX x) μ)
    (h01 : IntegrableOn (M.poYNested x0 x1) (M.eventX x) μ)
    (h10 : IntegrableOn (M.poYNested x1 x0) (M.eventX x) μ)
    (h00 : IntegrableOn (M.poYNested x0 x0) (M.eventX x) μ)
    (hw : ∀ z w0 w1 uY, M.fY x1 z w1 uY - M.fY x0 z w1 uY = M.fY x1 z w0 uY - M.fY x0 z w0 uY) :
    M.xDEIE μ x0 x1 x = 0 := by
  rw [xDEIE_def, poExp_def, poExp_def, poExp_def, poExp_def,
    ← condExpEvent_sub_of_integrableOn hEx h11 h01, ← condExpEvent_sub_of_integrableOn hEx h10 h00]
  exact sub_eq_zero.mpr (condExpEvent_congr fun ω _ ↦
    hw (M.obsZ ω) (M.poW x0 ω) (M.poW x1 ω) (M.uY ω))
/-- Rejecting $H_0^{\text{DE-IE}}$ (`xDEIE ≠ 0`) certifies heterogeneity across `w` (145--151). -/
theorem exists_fY_diff_ne_of_xDEIE_ne_zero {μ : Measure Ω} {x0 x1 x : XVal}
    (hEx : MeasurableSet (M.eventX x)) (h11 : IntegrableOn (M.poYNested x1 x1) (M.eventX x) μ)
    (h01 : IntegrableOn (M.poYNested x0 x1) (M.eventX x) μ)
    (h10 : IntegrableOn (M.poYNested x1 x0) (M.eventX x) μ)
    (h00 : IntegrableOn (M.poYNested x0 x0) (M.eventX x) μ) (hne : M.xDEIE μ x0 x1 x ≠ 0) :
    ∃ z w0 w1 uY, M.fY x1 z w1 uY - M.fY x0 z w1 uY ≠ M.fY x1 z w0 uY - M.fY x0 z w0 uY := by
  by_contra! h; exact hne (M.xDEIE_eq_zero_of_fY_diff_indep_w hEx h11 h01 h10 h00 h)
/-- Rejecting $H_0^{\text{DE-SE}}$ (`xDESE ≠ 0`) certifies `¬ FYXAdditive` and `(z, w)`
heterogeneity of $f_Y(x_1, z, w, u_Y) - f_Y(x_0, z, w, u_Y)$ (`4Granular.tex` lines 152--156). -/
theorem exists_fY_diff_zw_ne_of_xDESE_ne_zero [MeasurableSpace ZVal] [MeasurableSpace XVal]
    [MeasurableSingletonClass XVal] [MeasurableSpace WVal] [MeasurableSpace UZ] [MeasurableSpace UX]
    [MeasurableSpace UW] [MeasurableSpace UY] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : M.IsMarkovian μ) {x0 x1 : XVal} (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hint10 : Integrable (M.poYNested x1 x0) μ) (hint00 : Integrable (M.poYNested x0 x0) μ)
    (hne : M.xDESE μ x0 x1 ≠ 0) : ¬ M.FYXAdditive ∧ ∃ z0 z1 w0 w1 uY,
      M.fY x1 z1 w1 uY - M.fY x0 z1 w1 uY ≠ M.fY x1 z0 w0 uY - M.fY x0 z0 w0 uY := by
  refine ⟨fun hAdd ↦ hne (xDESE_eq_zero_of_strDESEZero hM hx0 hx1 hint10 hint00
    (Or.inr (Or.inr hAdd))), ?_⟩
  by_contra! hconst; obtain ⟨ω₀, _⟩ := nonempty_of_measure_ne_zero' hx0
  exact hne (poExp_diff_eq_zero_of_biSup hM hx0 hx1 hint10 hint00
    (measurable_fY_uY_diff hM (by simp) x1 x0 (M.obsZ ω₀) (M.obsW ω₀)) fun ω ↦
      hconst (M.obsZ ω₀) (M.obsZ ω) (M.obsW ω₀) (M.poW x0 ω) (M.uY ω))
/-- Under `FYXAdditive` on a Markovian space, `zDE` is invariant across confounder strata `z`. -/
theorem zDE_eq_of_fYXAdditive [MeasurableSpace ZVal] [MeasurableSingletonClass ZVal]
    [MeasurableSpace XVal] [MeasurableSpace WVal] [MeasurableSpace UZ] [MeasurableSpace UX]
    [MeasurableSpace UW] [MeasurableSpace UY] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : M.IsMarkovian μ) {x0 x1 : XVal} {z0 z1 : ZVal} (hz0 : μ (M.eventZ z0) ≠ 0)
    (hz1 : μ (M.eventZ z1) ≠ 0) (hint10 : Integrable (M.poYNested x1 x0) μ)
    (hint00 : Integrable (M.poY x0) μ) (hAdd : M.FYXAdditive) :
    M.zDE μ x0 x1 z1 = M.zDE μ x0 x1 z0 := by
  obtain ⟨ω₀, _⟩ := nonempty_of_measure_ne_zero' hz0; obtain ⟨f1, f2, hfY⟩ := hAdd
  have hEZ (z : ZVal) : MeasurableSet (M.eventZ z) := hM.measurable_obsZ (measurableSet_singleton z)
  have hEZ_biSup (z : ZVal) :
      MeasurableSet[⨆ i ∈ ({0} : Set (Fin 4)), M.exogMeasurableSpace i] (M.eventZ z) := by
    have hZ := hM.measurable_obsZ_biSup (S := {0}) (by simp)
    have hs : MeasurableSet ({z} : Set ZVal) := measurableSet_singleton z
    let : MeasurableSpace Ω := ⨆ i ∈ ({0} : Set (Fin 4)), M.exogMeasurableSpace i; exact hZ hs
  have hdiff : (fun ω ↦ M.poYNested x1 x0 ω - M.poY x0 ω) =
      fun ω ↦ M.fY x1 z0 (M.obsW ω₀) (M.uY ω) - M.fY x0 z0 (M.obsW ω₀) (M.uY ω) := by
    ext ω; simp only [poYNested_apply, poY_apply, hfY]; ring
  have hmeas : Measurable[⨆ i ∈ ({3} : Set (Fin 4)), M.exogMeasurableSpace i]
      (fun ω ↦ M.poYNested x1 x0 ω - M.poY x0 ω) :=
    hdiff.symm ▸ measurable_fY_uY_diff hM (T := {3}) (by simp) x1 x0 z0 (M.obsW ω₀)
  have hind := hM.indep_biSup_disjoint (S := {0}) (T := {3}) (by simp)
  rw [zDE_def, zDE_def,
    ← condExpEvent_sub_of_integrableOn (hEZ z1) hint10.integrableOn hint00.integrableOn,
    ← condExpEvent_sub_of_integrableOn (hEZ z0) hint10.integrableOn hint00.integrableOn,
    condExpEvent_eq_integral_of_indep (hM.biSup_le _) (hM.biSup_le _) hind
      (hEZ_biSup z1) hz1 hmeas,
    condExpEvent_eq_integral_of_indep (hM.biSup_le _) (hM.biSup_le _) hind
      (hEZ_biSup z0) hz0 hmeas]
/-- Structural admissibility of $H_0^{z\text{-DE-IE}} : z\text{-DE-IE}_{x_0, x_1}(y \mid z) = 0$. -/
theorem zDEIE_eq_zero_of_strDEIEZero (μ : Measure Ω) (x0 x1 : XVal) (z : ZVal)
    (hStr : M.StrDEIEZero) : M.zDEIE μ x0 x1 z = 0 := by
  rw [zDEIE_def, funext (M.unitDEIE_eq_zero_of_strDEIEZero x0 x1 hStr), condExpEvent_zero]
/-- Conditional expectation representation of `xDEIE` via `unitDEIE` (`4Granular.tex` line 191). -/
theorem xDEIE_eq_condExpEvent_unitDEIE (μ : Measure Ω) (x0 x1 x : XVal)
    (hEx : MeasurableSet (M.eventX x))
    (h11 : IntegrableOn (M.poY x1) (M.eventX x) μ)
    (h01 : IntegrableOn (M.poYNested x0 x1) (M.eventX x) μ)
    (h10 : IntegrableOn (M.poYNested x1 x0) (M.eventX x) μ)
    (h00 : IntegrableOn (M.poY x0) (M.eventX x) μ) :
    M.xDEIE μ x0 x1 x = condExpEvent μ (M.unitDEIE x0 x1) (M.eventX x) := by
  rw [M.xDEIE_def, M.poExp_def, M.poExp_def, M.poExp_def, M.poExp_def, M.poYNested_self,
    M.poYNested_self, ← condExpEvent_sub_of_integrableOn hEx h11 h01,
    ← condExpEvent_sub_of_integrableOn hEx h10 h00]
  exact (condExpEvent_sub_of_integrableOn hEx (h11.sub h01) (h10.sub h00)).symm
/-- Stratum-mixture expansion of `xDEIE` across `z : ZVal` (`4Granular.tex` lines 192--193). -/
theorem xDEIE_eq_sum_zxDEIE_mul_condProb [MeasurableSpace ZVal] [Fintype ZVal]
    [MeasurableSingletonClass ZVal] (μ : Measure Ω) [IsFiniteMeasure μ] (x0 x1 x : XVal)
    (hZ : Measurable M.obsZ) (hEx : MeasurableSet (M.eventX x))
    (h11 : IntegrableOn (M.poY x1) (M.eventX x) μ)
    (h01 : IntegrableOn (M.poYNested x0 x1) (M.eventX x) μ)
    (h10 : IntegrableOn (M.poYNested x1 x0) (M.eventX x) μ)
    (h00 : IntegrableOn (M.poY x0) (M.eventX x) μ) :
    M.xDEIE μ x0 x1 x =
      ∑ z : ZVal, M.zxDEIE μ x0 x1 x z * condProb μ (M.eventZ z) (M.eventX x) := by
  have hInt : IntegrableOn (M.unitDEIE x0 x1) (M.eventX x) μ := (h11.sub h01).sub (h10.sub h00)
  rw [M.xDEIE_eq_condExpEvent_unitDEIE μ x0 x1 x hEx h11 h01 h10 h00,
    condExpEvent_eq_sum_mul_condProb hZ hEx hInt]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [show M.eventX x ∩ {ω | M.obsZ ω = z} = M.eventXZ x z from rfl, ← M.zxDEIE_def,
      ← M.eventZ_def]
end PracticalAndPopulation
end StandardFairnessModel
end Papers.arxiv_2411_08861
