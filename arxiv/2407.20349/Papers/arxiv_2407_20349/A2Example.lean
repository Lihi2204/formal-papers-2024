module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20349.LegendreWDVV
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexTrilogarithm
import PaperLib.Analysis.SpecialFunctions.CothPotential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Introductory $A_2$ Rational Solution and Its Legendre Transform

Formalization of the introductory $A_2$ example (`\eqref{eqn.intro.eg1}`–`\eqref{eqn.intro.eg}`)
from Section 1 of Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`):
the $A_2$ rational prepotential `a2Potential`, constant metric `a2Metric`, WDVV verification on
`a2Domain`, the repaired Legendre transform `a2LegendrePotential`, and exact Legendre-transform
inhabitation (after quadratic gauge shift) via `isLegendreTransformOn_a2_gauge`.

## Main declarations

* `Papers.arxiv_2407_20349.a2Potential`, `Papers.arxiv_2407_20349.a2Metric`,
  `Papers.arxiv_2407_20349.a2Domain`, `Papers.arxiv_2407_20349.a2_witness_mem_a2Domain`,
  `Papers.arxiv_2407_20349.a2Metric_eq_sum_mul_thirdDerivMatrix`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_a2Potential`
* `Papers.arxiv_2407_20349.a2LegendrePotential`, `Papers.arxiv_2407_20349.a2Transform`,
  `Papers.arxiv_2407_20349.isLegendreTransformModQuadOn_a2`,
  `Papers.arxiv_2407_20349.isLegendreTransformOn_a2_gauge`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_a2LegendrePotential`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_a2LegendrePotential_image`

## Source correspondence

Corresponds to `main.tex` Section 1,
`\eqref{eqn.intro.eg1}`–`\eqref{eqn.intro.eg}` (lines 134–150).

## Formalization notes

In `main.tex` (`\eqref{eqn.intro.eg}`), $(\hat{x}^1)^2\hat{x}^2$ has
a printed plus sign; $S_1$ applied to `\eqref{eqn.intro.eg1}` yields $-(\hat{x}^1)^2\hat{x}^2$, used
in `a2LegendrePotential`.
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set TauCeti
open scoped ContDiff Topology

section A2Example

/-- The $A_2$ rational WDVV prepotential (`\eqref{eqn.intro.eg1}`). -/
noncomputable def a2Potential (x : Fin 2 → ℂ) : ℂ :=
  x 0 ^ 2 * Complex.log (x 0) + x 1 ^ 2 * Complex.log (x 1) +
    (x 0 - x 1) ^ 2 * Complex.log (x 0 - x 1)

/-- Definitional unfolding of `a2Potential`. -/
theorem a2Potential_def (x : Fin 2 → ℂ) :
    a2Potential x = x 0 ^ 2 * Complex.log (x 0) + x 1 ^ 2 * Complex.log (x 1) +
      (x 0 - x 1) ^ 2 * Complex.log (x 0 - x 1) := by
  rfl

/-- The constant $A_2$ metric $\eta = \begin{pmatrix} 4 & -2 \\ -2 & 4 \end{pmatrix}$. -/
def a2Metric : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 4 else -2

/-- Definitional unfolding of `a2Metric`. -/
theorem a2Metric_def : a2Metric = Matrix.of fun i j ↦ if i = j then (4 : ℂ) else -2 := by
  rfl

/-- Entry evaluation of `a2Metric`. -/
@[simp, grind =]
theorem a2Metric_apply (i j : Fin 2) : a2Metric i j = if i = j then 4 else -2 := by
  rw [a2Metric_def, Matrix.of_apply]

/-- Determinant of `a2Metric`: $\det \eta = 12$. -/
theorem a2Metric_det : a2Metric.det = 12 := by
  rw [a2Metric_def, Matrix.det_fin_two]; norm_num

/-- Non-degeneracy of `a2Metric`: `IsUnit a2Metric.det`. -/
theorem isUnit_a2Metric_det : IsUnit a2Metric.det := by
  rw [a2Metric_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Open domain for the $A_2$ rational prepotential and its Legendre transform $S_1$. -/
def a2Domain : Set (Fin 2 → ℂ) :=
  {x | 0 < (x 0).re ∧ 0 < (x 1).re ∧ 0 < (x 0 - x 1).re ∧ ‖x 0 - x 1‖ < ‖x 0‖}

/-- Membership characterization of `a2Domain`. -/
theorem a2Domain_def (x : Fin 2 → ℂ) :
    x ∈ a2Domain ↔
      0 < (x 0).re ∧ 0 < (x 1).re ∧ 0 < (x 0 - x 1).re ∧ ‖x 0 - x 1‖ < ‖x 0‖ := by
  rfl

/-- `a2Domain` is open in `Fin 2 → ℂ`. -/
theorem isOpen_a2Domain : IsOpen a2Domain := by
  rw [show a2Domain = {x | 0 < (x 0).re ∧ 0 < (x 1).re ∧ 0 < (x 0 - x 1).re ∧
      ‖x 0 - x 1‖ < ‖x 0‖} from Set.ext a2Domain_def]
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0))).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 1))).inter
      ((isOpen_lt continuous_const (Complex.continuous_re.comp
        ((continuous_apply 0).sub (continuous_apply 1)))).inter
        (isOpen_lt ((continuous_apply 0).sub (continuous_apply 1)).norm
          (continuous_apply 0).norm)))

/-- Nonemptiness witness `![2, 1] ∈ a2Domain`. -/
theorem a2_witness_mem_a2Domain : ![2, 1] ∈ a2Domain := by
  rw [a2Domain_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private noncomputable def a2L0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
private noncomputable def a2L1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1
private noncomputable def a2L01 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) - (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)

private lemma a2Potential_eq_sum :
    a2Potential =
      fun x ↦ sqMulLog (a2L0 x + 0) + sqMulLog (a2L1 x + 0) + sqMulLog (a2L01 x + 0) := by
  funext x; simp [a2Potential_def, sqMulLog_def, a2L0, a2L1, a2L01]

private lemma a2Domain_slit {x : Fin 2 → ℂ} (hx : x ∈ a2Domain) :
    x 0 ∈ Complex.slitPlane ∧ x 1 ∈ Complex.slitPlane ∧ x 0 - x 1 ∈ Complex.slitPlane := by
  rw [a2Domain_def] at hx; exact ⟨Or.inl hx.1, Or.inl hx.2.1, Or.inl hx.2.2.1⟩

private lemma a2_comp_contDiffAt {x : Fin 2 → ℂ} (hx : x ∈ a2Domain) (m : ℕ∞ω) :
    ContDiffAt ℂ m (fun y ↦ sqMulLog (a2L0 y + 0)) x ∧
      ContDiffAt ℂ m (fun y ↦ sqMulLog (a2L1 y + 0)) x ∧
      ContDiffAt ℂ m (fun y ↦ sqMulLog (a2L01 y + 0)) x := by
  obtain ⟨hs0, hs1, hs01⟩ := a2Domain_slit hx
  exact ⟨contDiffAt_comp_linear a2L0 0 (contDiffAt_sqMulLog (by simpa [a2L0] using hs0)),
    contDiffAt_comp_linear a2L1 0 (contDiffAt_sqMulLog (by simpa [a2L1] using hs1)),
    contDiffAt_comp_linear a2L01 0 (contDiffAt_sqMulLog (by simpa [a2L01] using hs01))⟩

/-- `a2Potential` is $C^m$ (for any $m$) on `a2Domain`. -/
theorem contDiffOn_a2Potential {m : ℕ∞ω} : ContDiffOn ℂ m a2Potential a2Domain := fun x hx ↦ by
  obtain ⟨h0, h1, h01⟩ := a2_comp_contDiffAt hx m
  rw [a2Potential_eq_sum]; exact ((h0.add h1).add h01).contDiffWithinAt

private lemma a2Potential_secondPartial_eq {x : Fin 2 → ℂ} (hx : x ∈ a2Domain) (r s : Fin 2) :
    secondPartial r s a2Potential x =
      a2L0 (Pi.single r 1) * a2L0 (Pi.single s 1) * (2 * Complex.log (x 0) + 3) +
        a2L1 (Pi.single r 1) * a2L1 (Pi.single s 1) * (2 * Complex.log (x 1) + 3) +
        a2L01 (Pi.single r 1) * a2L01 (Pi.single s 1) * (2 * Complex.log (x 0 - x 1) + 3) := by
  obtain ⟨hs0, hs1, hs01⟩ := a2Domain_slit hx; obtain ⟨hc0, hc1, hc01⟩ := a2_comp_contDiffAt hx 2
  have h0e : a2L0 x + 0 = x 0 := by simp [a2L0]
  have h1e : a2L1 x + 0 = x 1 := by simp [a2L1]
  have h01e : a2L01 x + 0 = x 0 - x 1 := by simp [a2L01]
  rw [a2Potential_eq_sum, secondPartial_add (hc0.add hc1) hc01, secondPartial_add hc0 hc1,
    secondPartial_comp_linear a2L0 0 (contDiffAt_sqMulLog (h0e ▸ hs0)),
    secondPartial_comp_linear a2L1 0 (contDiffAt_sqMulLog (h1e ▸ hs1)),
    secondPartial_comp_linear a2L01 0 (contDiffAt_sqMulLog (h01e ▸ hs01)),
    h0e, h1e, h01e, (hasDerivAt_sqMulLog_deriv hs0).deriv, (hasDerivAt_sqMulLog_deriv hs1).deriv,
    (hasDerivAt_sqMulLog_deriv hs01).deriv]

private lemma a2Potential_thirdPartial_eq {x : Fin 2 → ℂ} (hx : x ∈ a2Domain) (k r s : Fin 2) :
    thirdPartial k r s a2Potential x =
      a2L0 (Pi.single k 1) * a2L0 (Pi.single r 1) * a2L0 (Pi.single s 1) * (2 / x 0) +
        a2L1 (Pi.single k 1) * a2L1 (Pi.single r 1) * a2L1 (Pi.single s 1) * (2 / x 1) +
        a2L01 (Pi.single k 1) * a2L01 (Pi.single r 1) * a2L01 (Pi.single s 1) *
          (2 / (x 0 - x 1)) := by
  obtain ⟨hs0, hs1, hs01⟩ := a2Domain_slit hx; obtain ⟨hc0, hc1, hc01⟩ := a2_comp_contDiffAt hx 3
  have h0e : a2L0 x + 0 = x 0 := by simp [a2L0]
  have h1e : a2L1 x + 0 = x 1 := by simp [a2L1]
  have h01e : a2L01 x + 0 = x 0 - x 1 := by simp [a2L01]
  rw [a2Potential_eq_sum, thirdPartial_add (hc0.add hc1) hc01, thirdPartial_add hc0 hc1,
    thirdPartial_comp_linear a2L0 0 (contDiffAt_sqMulLog (h0e ▸ hs0)),
    thirdPartial_comp_linear a2L1 0 (contDiffAt_sqMulLog (h1e ▸ hs1)),
    thirdPartial_comp_linear a2L01 0 (contDiffAt_sqMulLog (h01e ▸ hs01)),
    h0e, h1e, h01e, iteratedDeriv_three_sqMulLog hs0, iteratedDeriv_three_sqMulLog hs1,
    iteratedDeriv_three_sqMulLog hs01]

/-- The $A_2$ metric identity: $\eta = x_0 F_0(x) + x_1 F_1(x)$ on `a2Domain`. -/
theorem a2Metric_eq_sum_mul_thirdDerivMatrix {x : Fin 2 → ℂ} (hx : x ∈ a2Domain) :
    a2Metric = x 0 • thirdDerivMatrix a2Potential 0 x + x 1 • thirdDerivMatrix a2Potential 1 x := by
  obtain ⟨hs0, hs1, hs01⟩ := a2Domain_slit hx; ext r s
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, thirdDerivMatrix_apply,
    a2Potential_thirdPartial_eq hx]
  fin_cases r <;> fin_cases s <;> simp [a2L0, a2L1, a2L01] <;>
    field_simp [Complex.slitPlane_ne_zero hs0, Complex.slitPlane_ne_zero hs1,
      Complex.slitPlane_ne_zero hs01] <;> ring

/-- The $A_2$ rational prepotential `a2Potential` satisfies the WDVV equations on
`a2Domain` with respect to `a2Metric`. -/
theorem satisfiesWDVVOn_a2Potential : SatisfiesWDVVOn a2Potential a2Metric a2Domain := by
  rw [satisfiesWDVVOn_def]; intro x hx; rw [satisfiesWDVVAt_def]
  refine ⟨isUnit_a2Metric_det, fun i j ↦ ?_⟩
  have h1 : x 1 ≠ 0 := Complex.slitPlane_ne_zero (a2Domain_slit hx).2.1
  have hη : x 1 • thirdDerivMatrix a2Potential 1 x =
      a2Metric - x 0 • thirdDerivMatrix a2Potential 0 x := by
    rw [a2Metric_eq_sum_mul_thirdDerivMatrix hx]; abel
  have h01 : thirdDerivMatrix a2Potential 0 x * a2Metric⁻¹ * thirdDerivMatrix a2Potential 1 x =
      thirdDerivMatrix a2Potential 1 x * a2Metric⁻¹ * thirdDerivMatrix a2Potential 0 x := by
    have hmul : x 1 • (thirdDerivMatrix a2Potential 0 x * a2Metric⁻¹ *
          thirdDerivMatrix a2Potential 1 x) =
        x 1 • (thirdDerivMatrix a2Potential 1 x * a2Metric⁻¹ *
          thirdDerivMatrix a2Potential 0 x) := by
      calc x 1 • (thirdDerivMatrix a2Potential 0 x * a2Metric⁻¹ * thirdDerivMatrix a2Potential 1 x)
          = thirdDerivMatrix a2Potential 0 x * a2Metric⁻¹ *
              (a2Metric - x 0 • thirdDerivMatrix a2Potential 0 x) := by rw [← mul_smul_comm, hη]
        _ = thirdDerivMatrix a2Potential 0 x - x 0 • (thirdDerivMatrix a2Potential 0 x *
              a2Metric⁻¹ * thirdDerivMatrix a2Potential 0 x) := by
            rw [Matrix.mul_sub, Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ isUnit_a2Metric_det, Matrix.mul_one, mul_smul_comm]
        _ = (a2Metric - x 0 • thirdDerivMatrix a2Potential 0 x) * a2Metric⁻¹ *
              thirdDerivMatrix a2Potential 0 x := by
            rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_nonsing_inv _ isUnit_a2Metric_det,
              Matrix.one_mul, smul_mul_assoc, smul_mul_assoc]
        _ = x 1 • (thirdDerivMatrix a2Potential 1 x * a2Metric⁻¹ *
              thirdDerivMatrix a2Potential 0 x) := by rw [← hη, smul_mul_assoc, smul_mul_assoc]
    simpa [smul_smul, inv_mul_cancel₀ h1] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (x 1)⁻¹ • M) hmul
  fin_cases i <;> fin_cases j <;> first | rfl | exact h01 | exact h01.symm

/-- The repaired $A_2$ Legendre-transformed prepotential (`\eqref{eqn.intro.eg}`). -/
noncomputable def a2LegendrePotential (hx : Fin 2 → ℂ) : ℂ :=
  (2 / 3 : ℂ) * hx 0 ^ 3 - hx 0 ^ 2 * hx 1 + 2 * hx 0 * hx 1 ^ 2 - (1 / 3 : ℂ) * hx 1 ^ 3 -
    (2 / 9 : ℂ) * TauCeti.Polylog.polylog 3 (Complex.exp (-3 * hx 1))

/-- Definitional unfolding of `a2LegendrePotential`. -/
theorem a2LegendrePotential_def (hx : Fin 2 → ℂ) :
    a2LegendrePotential hx =
      (2 / 3 : ℂ) * hx 0 ^ 3 - hx 0 ^ 2 * hx 1 + 2 * hx 0 * hx 1 ^ 2 - (1 / 3 : ℂ) * hx 1 ^ 3 -
        (2 / 9 : ℂ) * TauCeti.Polylog.polylog 3 (Complex.exp (-3 * hx 1)) := by
  rfl

/-- Contravariant coordinates of the Legendre transformation $S_1$ for `a2Potential`. -/
noncomputable def a2Transform (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(2 * Complex.log (x 0) + Complex.log (x 0 - x 1)) / 3,
    (Complex.log (x 0) - Complex.log (x 0 - x 1)) / 3]

/-- Definitional unfolding of `a2Transform`. -/
theorem a2Transform_def (x : Fin 2 → ℂ) :
    a2Transform x = ![(2 * Complex.log (x 0) + Complex.log (x 0 - x 1)) / 3,
      (Complex.log (x 0) - Complex.log (x 0 - x 1)) / 3] := by
  rfl

private noncomputable def a2PolyPart (hx : Fin 2 → ℂ) : ℂ :=
  (2 / 3 : ℂ) * hx 0 ^ 3 - hx 0 ^ 2 * hx 1 + 2 * hx 0 * hx 1 ^ 2 - (1 / 3 : ℂ) * hx 1 ^ 3

private noncomputable def a2PolylogUni (w : ℂ) : ℂ :=
  -(2 / 9 : ℂ) * TauCeti.Polylog.polylog 3 (Complex.exp (-3 * w))

private lemma a2LegendrePotential_eq :
    a2LegendrePotential = fun hx ↦ a2PolyPart hx + a2PolylogUni (a2L1 hx + 0) := by
  funext hx; simp [a2LegendrePotential_def, a2PolyPart, a2PolylogUni, a2L1]; ring

private lemma contDiffAt_a2PolyPart {hx : Fin 2 → ℂ} {m : ℕ∞ω} : ContDiffAt ℂ m a2PolyPart hx := by
  have h0 : ContDiffAt ℂ m (fun y : Fin 2 → ℂ ↦ y 0) hx := contDiffAt_apply ℂ _ 0 hx
  have h1 : ContDiffAt ℂ m (fun y : Fin 2 → ℂ ↦ y 1) hx := contDiffAt_apply ℂ _ 1 hx
  rw [show a2PolyPart = fun y : Fin 2 → ℂ ↦ (2 / 3 : ℂ) * y 0 ^ 3 - y 0 ^ 2 * y 1 +
      (2 : ℂ) * (y 0 * y 1 ^ 2) - (1 / 3 : ℂ) * y 1 ^ 3 from funext fun _ ↦ by
    simp [a2PolyPart, mul_assoc]]
  exact (((contDiffAt_const.mul (h0.pow 3)).sub ((h0.pow 2).mul h1)).add
    (contDiffAt_const.mul (h0.mul (h1.pow 2)))).sub (contDiffAt_const.mul (h1.pow 3))

private lemma contDiffAt_a2PolylogUni {w : ℂ} (hw : 1 - Complex.exp (-3 * w) ∈ Complex.slitPlane)
    {m : ℕ∞ω} : ContDiffAt ℂ m a2PolylogUni w := by
  rw [show a2PolylogUni = fun z ↦
      -(1 / 2 : ℂ) * z ^ 3 + (8 / 9 : ℂ) * Complex.cothPotential (3 / 2 * z) from
    funext fun z ↦ by rw [a2PolylogUni, Complex.cothPotential_def,
      show -2 * (3 / 2 * z) = -3 * z by ring]; ring]
  have hw' : 1 - Complex.exp (-2 * (3 / 2 * w)) ∈ Complex.slitPlane := by
    simpa [show -2 * (3 / 2 * w) = -3 * w by ring] using hw
  exact (contDiffAt_const.mul (contDiffAt_id.pow 3)).add
    (contDiffAt_const.mul ((Complex.contDiffAt_cothPotential hw').comp w
      (contDiffAt_const.mul contDiffAt_id)))

private lemma hasDerivAt_a2PolylogUni {w : ℂ}
    (hw : 1 - Complex.exp (-3 * w) ∈ Complex.slitPlane) :
    HasDerivAt a2PolylogUni ((2 / 3 : ℂ) * TauCeti.Polylog.polylog 2 (Complex.exp (-3 * w))) w :=
  (((TauCeti.Polylog.hasDerivAt_polylog_three_exp hw).comp w
    (by simpa using (hasDerivAt_id w).const_mul (-3 : ℂ) :
      HasDerivAt (fun z : ℂ ↦ -3 * z) (-3) w)).const_mul (-(2 / 9 : ℂ))).congr_deriv (by ring)

private lemma hasDerivAt_a2PolylogUni_deriv {w : ℂ}
    (hw : 1 - Complex.exp (-3 * w) ∈ Complex.slitPlane) :
    HasDerivAt (deriv a2PolylogUni) (2 * Complex.log (1 - Complex.exp (-3 * w))) w := by
  have hopen : IsOpen {z : ℂ | 1 - Complex.exp (-3 * z) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_const.sub (Complex.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hev : deriv a2PolylogUni =ᶠ[𝓝 w]
      fun z ↦ (2 / 3 : ℂ) * TauCeti.Polylog.polylog 2 (Complex.exp (-3 * z)) :=
    Filter.Eventually.mono (hopen.mem_nhds hw) fun _ hz ↦ (hasDerivAt_a2PolylogUni hz).deriv
  exact ((((TauCeti.Polylog.hasDerivAt_polylog_two_exp hw).comp w
    (by simpa using (hasDerivAt_id w).const_mul (-3 : ℂ) :
      HasDerivAt (fun z : ℂ ↦ -3 * z) (-3) w)).const_mul
    (2 / 3 : ℂ)).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma a2PolyPart_firstPartial (s : Fin 2) (hx : Fin 2 → ℂ) :
    partialDeriv s a2PolyPart hx = if s = 0 then 2 * hx 0 ^ 2 - 2 * hx 0 * hx 1 + 2 * hx 1 ^ 2
      else -hx 0 ^ 2 + 4 * hx 0 * hx 1 - hx 1 ^ 2 := by
  let p : Fin 2 → (Fin 2 → ℂ) →L[ℂ] ℂ := fun k ↦ ContinuousLinearMap.proj k
  have h0 := (p 0).hasFDerivAt (x := hx); have h1 := (p 1).hasFDerivAt (x := hx)
  have hfd : HasFDerivAt a2PolyPart ((2 * hx 0 ^ 2 - 2 * hx 0 * hx 1 + 2 * hx 1 ^ 2) • p 0 +
      (-hx 0 ^ 2 + 4 * hx 0 * hx 1 - hx 1 ^ 2) • p 1) hx :=
    (((((h0.pow 3).const_mul (2 / 3 : ℂ)).sub ((h0.pow 2).mul h1)).add
      ((h0.mul (h1.pow 2)).const_mul (2 : ℂ))).sub
      ((h1.pow 3).const_mul (1 / 3 : ℂ)) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [p, a2PolyPart]; ring)).congr_fderiv
      (by ext v; simp [p]; ring)
  rw [hasFDerivAt_partialDeriv_eq hfd]; fin_cases s <;> simp [p]

private lemma a2PolyPart_secondPartial (r s : Fin 2) (hx : Fin 2 → ℂ) :
    secondPartial r s a2PolyPart hx =
      if r = s then 4 * hx 0 - 2 * hx 1 else -2 * hx 0 + 4 * hx 1 := by
  let p : Fin 2 → (Fin 2 → ℂ) →L[ℂ] ℂ := fun k ↦ ContinuousLinearMap.proj k
  have h0 := (p 0).hasFDerivAt (x := hx); have h1 := (p 1).hasFDerivAt (x := hx)
  rw [secondPartial_def, funext (a2PolyPart_firstPartial s)]
  fin_cases s <;> simp only [Fin.ext_iff, Fin.val_zero, one_ne_zero, ↓reduceIte]
  · have hf : HasFDerivAt (fun y : Fin 2 → ℂ ↦ 2 * y 0 ^ 2 - 2 * y 0 * y 1 + 2 * y 1 ^ 2)
        ((4 * hx 0 - 2 * hx 1) • p 0 + (-2 * hx 0 + 4 * hx 1) • p 1) hx :=
      (((((h0.pow 2).const_mul (2 : ℂ)).sub ((h0.const_mul (2 : ℂ)).mul h1)).add
        ((h1.pow 2).const_mul (2 : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [p])).congr_fderiv (by ext v; simp [p]; ring)
    rw [hasFDerivAt_partialDeriv_eq hf]; fin_cases r <;> simp [p]
  · have hf : HasFDerivAt (fun y : Fin 2 → ℂ ↦ -y 0 ^ 2 + 4 * y 0 * y 1 - y 1 ^ 2)
        ((-2 * hx 0 + 4 * hx 1) • p 0 + (4 * hx 0 - 2 * hx 1) • p 1) hx :=
      (((((h0.pow 2).neg).add ((h0.const_mul (4 : ℂ)).mul h1)).sub (h1.pow 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [p])).congr_fderiv (by ext v; simp [p]; ring)
    rw [hasFDerivAt_partialDeriv_eq hf]; fin_cases r <;> simp [p]

private lemma a2LegendrePotential_secondPartial_eq {hx : Fin 2 → ℂ}
    (hhx : 1 - Complex.exp (-3 * hx 1) ∈ Complex.slitPlane) (r s : Fin 2) :
    secondPartial r s a2LegendrePotential hx = (if r = s then 4 * hx 0 - 2 * hx 1 +
      (if r = 1 then 2 * Complex.log (1 - Complex.exp (-3 * hx 1)) else 0)
      else -2 * hx 0 + 4 * hx 1) := by
  have h1e : a2L1 hx + 0 = hx 1 := by simp [a2L1]
  rw [a2LegendrePotential_eq, secondPartial_add contDiffAt_a2PolyPart
      (contDiffAt_comp_linear a2L1 0 (contDiffAt_a2PolylogUni (h1e ▸ hhx))),
    a2PolyPart_secondPartial,
    secondPartial_comp_linear a2L1 0 (contDiffAt_a2PolylogUni (h1e ▸ hhx)),
    h1e, (hasDerivAt_a2PolylogUni_deriv hhx).deriv]
  fin_cases r <;> fin_cases s <;> simp [a2L1]

/-- Smoothness and WDVV verification for `a2LegendrePotential` on the full slit domain
$\{\hat{x} \mid 1 - e^{-3\hat{x}_1} \in \mathbb{C} \setminus (-\infty, 0]\}$. -/
theorem satisfiesWDVVOn_a2LegendrePotential :
    SatisfiesWDVVOn a2LegendrePotential a2Metric
      {hx : Fin 2 → ℂ | 1 - Complex.exp (-3 * hx 1) ∈ Complex.slitPlane} := by
  rw [satisfiesWDVVOn_def]; intro hx hhx; rw [satisfiesWDVVAt_def]
  refine ⟨isUnit_a2Metric_det, fun i j ↦ ?_⟩
  have hF0 : thirdDerivMatrix a2LegendrePotential 0 hx = a2Metric := by
    ext r s; have h1e : a2L1 hx + 0 = hx 1 := by simp [a2L1]
    rw [thirdDerivMatrix_apply, a2LegendrePotential_eq, thirdPartial_add contDiffAt_a2PolyPart
        (contDiffAt_comp_linear a2L1 0 (contDiffAt_a2PolylogUni (h1e ▸ hhx))),
      thirdPartial_comp_linear a2L1 0 (contDiffAt_a2PolylogUni (h1e ▸ hhx)),
      show a2L1 (Pi.single 0 1) = 0 by simp [a2L1], zero_mul, zero_mul, zero_mul, add_zero,
      thirdPartial_def, funext (a2PolyPart_secondPartial r s)]
    let p : Fin 2 → (Fin 2 → ℂ) →L[ℂ] ℂ := fun k ↦ ContinuousLinearMap.proj k
    have h0 := (p 0).hasFDerivAt (x := hx); have h1 := (p 1).hasFDerivAt (x := hx)
    by_cases hrs : r = s
    · simp only [hrs, ↓reduceIte]
      have hf : HasFDerivAt (fun y : Fin 2 → ℂ ↦ 4 * y 0 - 2 * y 1)
          ((4 : ℂ) • p 0 - (2 : ℂ) • p 1) hx :=
        ((h0.const_mul (4 : ℂ)).sub (h1.const_mul (2 : ℂ))).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [p])
      rw [hasFDerivAt_partialDeriv_eq hf]; fin_cases r <;> fin_cases s <;> simp_all [p]
    · simp only [hrs, ↓reduceIte]
      have hf : HasFDerivAt (fun y : Fin 2 → ℂ ↦ -2 * y 0 + 4 * y 1)
          ((-2 : ℂ) • p 0 + (4 : ℂ) • p 1) hx :=
        ((h0.const_mul (-2 : ℂ)).add (h1.const_mul (4 : ℂ))).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [p])
      rw [hasFDerivAt_partialDeriv_eq hf]; fin_cases r <;> fin_cases s <;> simp_all [p]
  have h01 : thirdDerivMatrix a2LegendrePotential 0 hx * a2Metric⁻¹ *
        thirdDerivMatrix a2LegendrePotential 1 hx = thirdDerivMatrix a2LegendrePotential 1 hx *
          a2Metric⁻¹ * thirdDerivMatrix a2LegendrePotential 0 hx := by
    rw [hF0, Matrix.mul_nonsing_inv _ isUnit_a2Metric_det, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ isUnit_a2Metric_det, Matrix.mul_one]
  fin_cases i <;> fin_cases j <;> first | rfl | exact h01 | exact h01.symm

private lemma a2Transform_exp_eq {x : Fin 2 → ℂ} (hx : x ∈ a2Domain) :
    1 - Complex.exp (-3 * a2Transform x 1) = x 1 / x 0 := by
  obtain ⟨hs0, -, hs01⟩ := a2Domain_slit hx; have hx0 := Complex.slitPlane_ne_zero hs0
  rw [show -3 * a2Transform x 1 = Complex.log (x 0 - x 1) - Complex.log (x 0) by
    simp [a2Transform_def]; ring, Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero hs01),
    Complex.exp_log hx0]
  field_simp [hx0]; ring

private lemma a2Transform_mem_tgt {x : Fin 2 → ℂ} (hx : x ∈ a2Domain) :
    1 - Complex.exp (-3 * a2Transform x 1) ∈ Complex.slitPlane := by
  rw [a2Transform_exp_eq hx]; have hx0 := Complex.slitPlane_ne_zero (a2Domain_slit hx).1
  have hnorm_lt : ‖(x 0 - x 1) / x 0‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hx0)]; exact (a2Domain_def x).mp hx |>.2.2.2
  left; rw [show x 1 / x 0 = 1 - (x 0 - x 1) / x 0 by field_simp [hx0]; ring,
    Complex.sub_re, Complex.one_re]; linarith [(Complex.re_le_norm _).trans_lt hnorm_lt]

private lemma a2_log_div_eq {x : Fin 2 → ℂ} (hx : x ∈ a2Domain) :
    Complex.log (x 1 / x 0) = Complex.log (x 1) - Complex.log (x 0) := by
  obtain ⟨hs0, hs1, -⟩ := a2Domain_slit hx
  have ha0 : |(x 0).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ((a2Domain_def x).mp hx).1)
  have ha1 : |(x 1).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ((a2Domain_def x).mp hx).2.1)
  have him : (Complex.log (x 1) - Complex.log (x 0)).im = (x 1).arg - (x 0).arg := by
    simp [Complex.log_im]
  rw [← show Complex.exp (Complex.log (x 1) - Complex.log (x 0)) = x 1 / x 0 by
    rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero hs1),
      Complex.exp_log (Complex.slitPlane_ne_zero hs0)]]
  exact Complex.log_exp (by rw [him]; linarith [(abs_lt.mp ha0).2, (abs_lt.mp ha1).1])
    (by rw [him]; linarith [(abs_lt.mp ha0).1, (abs_lt.mp ha1).2])

private lemma a2_coord_rel {x : Fin 2 → ℂ} (hx : x ∈ a2Domain) (α : Fin 2) :
    (a2Metric *ᵥ a2Transform x) α =
      secondPartial α 0 a2Potential x + (if α = 0 then (-6 : ℂ) else 3) := by
  fin_cases α <;> simp only [Matrix.mulVec, dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.sum_univ_two, a2Transform_def, a2Potential_secondPartial_eq hx,
    a2L0, a2L1, a2L01, LinearMap.proj_apply, LinearMap.sub_apply, Pi.single_apply] <;>
    simp only [a2Metric_apply, Fin.reduceEq, ↓reduceIte] <;> norm_num <;> ring

private lemma a2_second_rel {x : Fin 2 → ℂ} (hx : x ∈ a2Domain) (α β : Fin 2) :
    secondPartial α β a2LegendrePotential (a2Transform x) =
      secondPartial α β a2Potential x + (if α = β then (-6 : ℂ) else 3) := by
  rw [a2LegendrePotential_secondPartial_eq (a2Transform_mem_tgt hx),
    a2Potential_secondPartial_eq hx, a2Transform_exp_eq hx, a2_log_div_eq hx]
  fin_cases α <;> fin_cases β <;> simp [a2Transform_def, a2L0, a2L1, a2L01] <;> ring

/-- The $A_2$ rational prepotential `a2Potential` is Legendre-transformed (modulo quadratic
shifts) by `a2Transform` in direction `0` ($S_1$) to `a2LegendrePotential` on `a2Domain`. -/
theorem isLegendreTransformModQuadOn_a2 :
    IsLegendreTransformModQuadOn 0 a2Metric a2Potential a2LegendrePotential a2Transform
      a2Domain {hx : Fin 2 → ℂ | 1 - Complex.exp (-3 * hx 1) ∈ Complex.slitPlane} := by
  let V : Set (Fin 2 → ℂ) := {hx : Fin 2 → ℂ | 1 - Complex.exp (-3 * hx 1) ∈ Complex.slitPlane}
  have hV_open : IsOpen V := Complex.isOpen_slitPlane.preimage
    (continuous_const.sub (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_apply 1))))
  have hFhat : ContDiffOn ℂ 3 a2LegendrePotential V := fun hx hhx ↦ by
    have h1e : a2L1 hx + 0 = hx 1 := by simp [a2L1]
    rw [a2LegendrePotential_eq]
    exact (contDiffAt_a2PolyPart.add (contDiffAt_comp_linear a2L1 0
      (contDiffAt_a2PolylogUni (h1e ▸ hhx)))).contDiffWithinAt
  let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let P1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  have hT_fderiv : ∀ x ∈ a2Domain, HasFDerivAt a2Transform (ContinuousLinearMap.pi
      ![(1 / (3 : ℂ)) • ((2 / x 0) • P0 + (1 / (x 0 - x 1)) • (P0 - P1)),
        (1 / (3 : ℂ)) • ((1 / x 0) • P0 - (1 / (x 0 - x 1)) • (P0 - P1))]) x := fun x hx ↦ by
    obtain ⟨hs0, -, hs01⟩ := a2Domain_slit hx
    have hlog0 := ((Complex.hasStrictDerivAt_log hs0).hasDerivAt).comp_hasFDerivAt x
      (P0.hasFDerivAt (x := x))
    have hlog01 := ((Complex.hasStrictDerivAt_log hs01).hasDerivAt).comp_hasFDerivAt x
      ((P0.hasFDerivAt (x := x)).sub (P1.hasFDerivAt (x := x)))
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · have h := ((hlog0.const_mul (2 : ℂ)).add hlog01).const_mul (1 / 3 : ℂ)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [P0, P1, a2Transform_def]; ring)).congr_fderiv
        (by ext v; simp [P0, P1, div_eq_inv_mul]; ring)
    · have h := (hlog0.sub hlog01).const_mul (1 / 3 : ℂ)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [P0, P1, a2Transform_def]; ring)).congr_fderiv
        (by ext v; simp [P0, P1, div_eq_inv_mul])
  rw [isLegendreTransformModQuadOn_def]
  refine ⟨isOpen_a2Domain, hV_open, contDiffOn_a2Potential, hFhat, isUnit_a2Metric_det,
    fun x hx ↦ a2Transform_mem_tgt hx,
    fun x hx ↦ (hT_fderiv x hx).differentiableAt.differentiableWithinAt,
    fun x hx ↦ ?_, ![-6, 3], Matrix.of fun i j ↦ if i = j then (-6 : ℂ) else 3,
    fun x hx α ↦ ?_, fun x hx α β ↦ ?_⟩
  · obtain ⟨hs0, -, hs01⟩ := a2Domain_slit hx
    have hx0 := Complex.slitPlane_ne_zero hs0; have hx01 := Complex.slitPlane_ne_zero hs01
    rw [(hT_fderiv x hx).fderiv, Matrix.det_fin_two]
    simp only [P0, P1, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply,
      add_apply, sub_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
    norm_num
    rw [show (1 / 3 * (2 / x 0 + (x 0 - x 1)⁻¹) * (1 / 3 * (x 0 - x 1)⁻¹) +
        1 / 3 * (x 0 - x 1)⁻¹ * (1 / 3 * ((x 0)⁻¹ - (x 0 - x 1)⁻¹))) =
        1 / (3 * x 0 * (x 0 - x 1)) by field_simp [hx0, hx01]; ring]
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx0) hx01)
  · rw [a2_coord_rel hx α]; fin_cases α <;> rfl
  · rw [a2_second_rel hx α β]; simp

/-- Exact Legendre-transform witness on `a2Domain` after adding the gauge quadratic polynomial
to `a2Potential`. -/
theorem isLegendreTransformOn_a2_gauge :
    IsLegendreTransformOn 0 a2Metric
      (fun x ↦ a2Potential x +
        quadPoly 0 0 (Matrix.of fun i j ↦ if i = j then (-3 : ℂ) else (3 / 2 : ℂ)) x)
      a2LegendrePotential a2Transform a2Domain
      {hx : Fin 2 → ℂ | 1 - Complex.exp (-3 * hx 1) ∈ Complex.slitPlane} := by
  let q2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then (-3 : ℂ) else 3 / 2
  have hQ : ContDiffOn ℂ 3 (quadPoly (n := 2) 0 0 q2) a2Domain :=
    (contDiff_quadPoly 0 0 q2).contDiffOn
  have heq : ∀ x ∈ a2Domain, ∀ α β : Fin 2,
      secondPartial α β (fun y ↦ a2Potential y + quadPoly 0 0 q2 y) x =
        secondPartial α β a2Potential x + (if α = β then (-6 : ℂ) else 3) := by
    intro x hx α β
    rw [secondPartial_add (contDiffOn_a2Potential.contDiffAt (isOpen_a2Domain.mem_nhds hx))
      (contDiff_quadPoly 0 0 q2).contDiffAt, secondPartial_quadPoly]
    fin_cases α <;> fin_cases β <;> simp [q2] <;> norm_num
  rcases (isLegendreTransformModQuadOn_def _ _ _ _ _ _ _).mp isLegendreTransformModQuadOn_a2 with
    ⟨hU, hV, hF, hFhat, hη, hmaps, hT, hJ, -⟩
  rw [isLegendreTransformOn_def]
  exact ⟨hU, hV, hF.add hQ, hFhat, hη, hmaps, hT, hJ,
    fun x hx α ↦ by rw [heq x hx α 0, a2_coord_rel hx α],
    fun x hx α β ↦ by rw [heq x hx α β, a2_second_rel hx α β]⟩

/-- The image `a2Transform '' a2Domain` satisfies WDVV for `a2LegendrePotential` directly by
Legendre-transform invariance (`satisfiesWDVVOn_of_isLegendreTransformModQuadOn`). -/
theorem satisfiesWDVVOn_a2LegendrePotential_image :
    SatisfiesWDVVOn a2LegendrePotential a2Metric (a2Transform '' a2Domain) :=
  satisfiesWDVVOn_of_isLegendreTransformModQuadOn isLegendreTransformModQuadOn_a2
    (Set.surjOn_image a2Transform a2Domain) satisfiesWDVVOn_a2Potential

end A2Example

end Papers.arxiv_2407_20349
