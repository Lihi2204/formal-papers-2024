module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert W. Scholtens, Marcello Seri, Holger
   Waalkens, Rien van de Weygaert, "Fundamental Cosmic Anisotropy and its Ramifications I:
   Killing vector fields and constructing their metric", arXiv:2408.04938 (v4),
   https://arxiv.org/abs/2408.04938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Bianchi.Defs
public import Papers.arxiv_2408_04938.BianchiFramesBase

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Table 1 Invariant Frames: Bianchi Types VII_h, VIII, and IX (Section 2, Part 2)

Formalization of the Table 1 invariant frame formulas, commutator proofs,
normalization identities, and Frobenius PDE integrability for Bianchi types `VII_h` (`h^2 < 4`,
with adjusted `X_3`, `ξ_2(q) = 1`, `ξ_3(p) = -q`, and `ξ_3(r) = 1`), `VIII`, and `IX` (with
adjusted `ξ_3(r) = cos p / cos q` on the domain `cos q ≠ 0`) in Section 2 of Scholtens, Seri,
Waalkens, and van de Weygaert, *Fundamental Cosmic Anisotropy and its Ramifications I: Killing
vector fields and constructing their metric* (`arXiv:2408.04938v4`).

## Main declarations

* **Bianchi VII_h (`h^2 < 4`, adjusted)**: `bianchiVIIDelta`, `bianchiVIIMatrix`,
  `bianchiVIIMatrix_det`, `isUnit_bianchiVIIMatrix_det`, `structConst_eq_bianchiVII_iff`,
  `commute_bianchiVII`, `table2BianchiVIIInvariantFrame`,
  `table2BianchiVIIInvariantFrame_normalized`, `table2BianchiVIIInvariantFrame_structConst`,
  `bianchiVII_pde_integrability`.
* **Bianchi VIII**: `bianchiVIIIMatrix`, `bianchiVIIIMatrix_det`, `isUnit_bianchiVIIIMatrix_det`,
  `structConst_eq_bianchiVIII_iff`, `commute_bianchiVIII`, `table2BianchiVIIIInvariantFrame`,
  `table2BianchiVIIIInvariantFrame_normalized`, `table2BianchiVIIIInvariantFrame_structConst`,
  `bianchiVIII_pde_integrability`.
* **Bianchi IX (adjusted `ξ_3(r) = cos p / cos q`)**: `bianchiIXMatrix`, `bianchiIXMatrix_det`,
  `isUnit_bianchiIXMatrix_det`, `structConst_eq_bianchiIX_iff`, `commute_bianchiIX`,
  `table2BianchiIXInvariantFrame`, `table2BianchiIXInvariantFrame_normalized`,
  `table2BianchiIXInvariantFrame_structConst`, `bianchiIX_pde_integrability`.

## Source correspondence

* `results.tex`:
  * Section 2 Table 1 (`\label{tab:forms}`, lines 52--54): Bianchi types `VII_h`, `VIII`, and `IX`.

## Formalization Notes

* In `results.tex:52` (Table 1, Bianchi `VII_h`), the printed
  `X_3 = q ξ_1 - (p + q) ξ_2 + ξ_3` is adjusted to `q ξ_1 - (p + h q) ξ_2 + ξ_3`, and the
  printed PDEs `ξ_3(p) = q`, `ξ_2(q) = -1`, `ξ_3(r) = -Δ^2 (h^2/4 + Δ^2)^{-1}` are adjusted to
  `ξ_3(p) = -q`, `ξ_2(q) = 1`, `ξ_3(r) = 1`.
* In `results.tex:54` (Table 1, Bianchi `IX`), the printed PDE
  `ξ_3(r) = -cos(p) / cos(q)` is adjusted to `ξ_3(r) = cos(p) / cos(q)` on the regular locus
  `cos(q) ≠ 0`. Universal disproofs and concrete 3D realizations appear in `BianchiFrames.lean`.
-/

public section

noncomputable section

open LieAlgebra Manifold Module TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2408_04938

private lemma structConst_eq_table2_of_triples_part2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M]
    (P : PreKLA I M) (T : BianchiTable2Type)
    (h01 : ∃ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = ∑ c, T.structConst 0 1 c • P.ξ c x)
    (h02 : ∃ x, mlieBracket I (P.ξ 0) (P.ξ 2) x = ∑ c, T.structConst 0 2 c • P.ξ c x)
    (h12 : ∃ x, mlieBracket I (P.ξ 1) (P.ξ 2) x = ∑ c, T.structConst 1 2 c • P.ξ c x) :
    P.structConst = T.structConst := by
  have extract {a b : Fin 3} (hx : ∃ x, mlieBracket I (P.ξ a) (P.ξ b) x =
      ∑ c, T.structConst a b c • P.ξ c x) (c : Fin 3) :
      P.structConst a b c = T.structConst a b c := by
    obtain ⟨x, hx⟩ := hx
    have hbr := (P.bracket_eq a b x).symm.trans hx
    have hrepr := congrArg (fun v ↦ (P.frameAt x).repr v c) hbr
    simp_rw [map_sum, map_smul, ← P.frameAt_apply x, Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one] at hrepr
    simpa [Finset.sum_apply', Finsupp.single_apply] using hrepr
  have h01' := extract h01
  have h02' := extract h02
  have h12' := extract h12
  funext a b c
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => rw [structConst_self P, T.structConst_self]
  | 0, 1 => exact h01' c
  | 0, 2 => exact h02' c
  | 1, 2 => exact h12' c
  | 1, 0 => rw [structConst_antisymm P 1 0 c, h01' c, T.structConst_antisymm 0 1 c]
  | 2, 0 => rw [structConst_antisymm P 2 0 c, h02' c, T.structConst_antisymm 0 2 c]
  | 2, 1 => rw [structConst_antisymm P 2 1 c, h12' c, T.structConst_antisymm 1 2 c]

private lemma hasFDerivAt_triple_sin_p (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.sin t.1)
      (tripleLinear (Real.cos p₀) 0 0) (p₀, q₀, r₀) :=
  ((Real.hasDerivAt_sin p₀).comp_hasFDerivAt (p₀, q₀, r₀)
    (hasFDerivAt_triple_p p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
      simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_cos_p (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.cos t.1)
      (tripleLinear (-Real.sin p₀) 0 0) (p₀, q₀, r₀) :=
  ((Real.hasDerivAt_cos p₀).comp_hasFDerivAt (p₀, q₀, r₀)
    (hasFDerivAt_triple_p p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
      simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_sin_q (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.sin t.2.1)
      (tripleLinear 0 (Real.cos q₀) 0) (p₀, q₀, r₀) :=
  ((Real.hasDerivAt_sin q₀).comp_hasFDerivAt (p₀, q₀, r₀)
    (hasFDerivAt_triple_q p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
      simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_cos_q (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.cos t.2.1)
      (tripleLinear 0 (-Real.sin q₀) 0) (p₀, q₀, r₀) :=
  ((Real.hasDerivAt_cos q₀).comp_hasFDerivAt (p₀, q₀, r₀)
    (hasFDerivAt_triple_q p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
      simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_sin_r (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.sin t.2.2)
      (tripleLinear 0 0 (Real.cos r₀)) (p₀, q₀, r₀) :=
  ((Real.hasDerivAt_sin r₀).comp_hasFDerivAt (p₀, q₀, r₀)
    (hasFDerivAt_triple_r p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
      simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_cos_r (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.cos t.2.2)
      (tripleLinear 0 0 (-Real.sin r₀)) (p₀, q₀, r₀) :=
  ((Real.hasDerivAt_cos r₀).comp_hasFDerivAt (p₀, q₀, r₀)
    (hasFDerivAt_triple_r p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
      simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_sinh_q (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.sinh t.2.1)
      (tripleLinear 0 (Real.cosh q₀) 0) (p₀, q₀, r₀) :=
  ((Real.hasDerivAt_sinh q₀).comp_hasFDerivAt (p₀, q₀, r₀)
    (hasFDerivAt_triple_q p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
      simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_cosh_q (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.cosh t.2.1)
      (tripleLinear 0 (Real.sinh q₀) 0) (p₀, q₀, r₀) :=
  ((Real.hasDerivAt_cosh q₀).comp_hasFDerivAt (p₀, q₀, r₀)
    (hasFDerivAt_triple_q p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
      simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_sinh_r (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.sinh t.2.2)
      (tripleLinear 0 0 (Real.cosh r₀)) (p₀, q₀, r₀) :=
  ((Real.hasDerivAt_sinh r₀).comp_hasFDerivAt (p₀, q₀, r₀)
    (hasFDerivAt_triple_r p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
      simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_cosh_r (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.cosh t.2.2)
      (tripleLinear 0 0 (Real.sinh r₀)) (p₀, q₀, r₀) :=
  ((Real.hasDerivAt_cosh r₀).comp_hasFDerivAt (p₀, q₀, r₀)
    (hasFDerivAt_triple_r p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
      simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_mul {f g : ℝ × ℝ × ℝ → ℝ}
    {dfp dfq dfr dgp dgq dgr p₀ q₀ r₀ : ℝ}
    (hf : HasFDerivAt f (tripleLinear dfp dfq dfr) (p₀, q₀, r₀))
    (hg : HasFDerivAt g (tripleLinear dgp dgq dgr) (p₀, q₀, r₀)) :
    HasFDerivAt (fun t ↦ f t * g t)
      (tripleLinear (dfp * g (p₀, q₀, r₀) + f (p₀, q₀, r₀) * dgp)
        (dfq * g (p₀, q₀, r₀) + f (p₀, q₀, r₀) * dgq)
        (dfr * g (p₀, q₀, r₀) + f (p₀, q₀, r₀) * dgr)) (p₀, q₀, r₀) :=
  (hf.mul hg).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
    simp only [tripleLinear_apply, add_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_add {f g : ℝ × ℝ × ℝ → ℝ}
    {dfp dfq dfr dgp dgq dgr p₀ q₀ r₀ : ℝ}
    (hf : HasFDerivAt f (tripleLinear dfp dfq dfr) (p₀, q₀, r₀))
    (hg : HasFDerivAt g (tripleLinear dgp dgq dgr) (p₀, q₀, r₀)) :
    HasFDerivAt (fun t ↦ f t + g t)
      (tripleLinear (dfp + dgp) (dfq + dgq) (dfr + dgr)) (p₀, q₀, r₀) :=
  (hf.add hg).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
    simp only [tripleLinear_apply, add_apply]; ring)

private lemma hasFDerivAt_triple_sub {f g : ℝ × ℝ × ℝ → ℝ}
    {dfp dfq dfr dgp dgq dgr p₀ q₀ r₀ : ℝ}
    (hf : HasFDerivAt f (tripleLinear dfp dfq dfr) (p₀, q₀, r₀))
    (hg : HasFDerivAt g (tripleLinear dgp dgq dgr) (p₀, q₀, r₀)) :
    HasFDerivAt (fun t ↦ f t - g t)
      (tripleLinear (dfp - dgp) (dfq - dgq) (dfr - dgr)) (p₀, q₀, r₀) :=
  (hf.sub hg).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
    simp only [tripleLinear_apply, sub_apply]; ring)

private lemma hasFDerivAt_triple_neg {f : ℝ × ℝ × ℝ → ℝ}
    {dfp dfq dfr p₀ q₀ r₀ : ℝ}
    (hf : HasFDerivAt f (tripleLinear dfp dfq dfr) (p₀, q₀, r₀)) :
    HasFDerivAt (fun t ↦ -f t) (tripleLinear (-dfp) (-dfq) (-dfr)) (p₀, q₀, r₀) :=
  hf.neg.congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
    simp only [tripleLinear_apply, neg_apply]; ring)

/-! ### 7. Bianchi Type VII_h (`h^2 < 4`, Repaired) -/

section BianchiVII

private lemma bianchiVII_structConst_val (h : ℝ) (hh : h ^ 2 < 4) (a b c : Fin 3) :
    (BianchiTable2Type.VII h hh).structConst a b c =
      ![![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![-1, h, 0]],
        ![![0, -1, 0], ![1, -h, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Auxiliary parameter `Δ := (1 / 2) * √(4 - h^2)` for Bianchi `VII_h` (`results.tex:52`). -/
def bianchiVIIDelta (h : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sqrt (4 - h ^ 2)

theorem bianchiVIIDelta_def (h : ℝ) :
    bianchiVIIDelta h = (1 / 2 : ℝ) * Real.sqrt (4 - h ^ 2) := by rfl

theorem bianchiVIIDelta_pos {h : ℝ} (hh : h ^ 2 < 4) : 0 < bianchiVIIDelta h := by
  rw [bianchiVIIDelta_def]; positivity

theorem bianchiVIIDelta_ne_zero {h : ℝ} (hh : h ^ 2 < 4) : bianchiVIIDelta h ≠ 0 :=
  (bianchiVIIDelta_pos hh).ne'

theorem bianchiVIIDelta_sq {h : ℝ} (hh : h ^ 2 < 4) :
    bianchiVIIDelta h ^ 2 = 1 - h ^ 2 / 4 := by
  rw [bianchiVIIDelta_def, mul_pow, Real.sq_sqrt (by linarith)]
  ring

theorem bianchiVIIDelta_norm_sq {h : ℝ} (hh : h ^ 2 < 4) :
    h ^ 2 / 4 + bianchiVIIDelta h ^ 2 = 1 := by
  linarith [bianchiVIIDelta_sq hh]

/-- Repaired Table 1 coefficient matrix for Bianchi `VII_h` (`results.tex:52`):
`X_3 = q ξ_1 - (p + h q) ξ_2 + ξ_3` (0-indexed), repairing the printed `-(p + q)` coefficient. -/
def bianchiVIIMatrix (h p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Δ := bianchiVIIDelta h
  let e := Real.exp (h * r / 2)
  !![e * (Real.cos (Δ * r) - h / (2 * Δ) * Real.sin (Δ * r)), e / Δ * Real.sin (Δ * r), 0;
     -(e / Δ * Real.sin (Δ * r)), e * (Real.cos (Δ * r) + h / (2 * Δ) * Real.sin (Δ * r)), 0;
     q, -(p + h * q), 1]

theorem bianchiVIIMatrix_def (h : ℝ) :
    bianchiVIIMatrix h = fun p q r : ℝ ↦
      let Δ := bianchiVIIDelta h
      let e := Real.exp (h * r / 2)
      !![e * (Real.cos (Δ * r) - h / (2 * Δ) * Real.sin (Δ * r)), e / Δ * Real.sin (Δ * r), 0;
         -(e / Δ * Real.sin (Δ * r)), e * (Real.cos (Δ * r) + h / (2 * Δ) * Real.sin (Δ * r)), 0;
         q, -(p + h * q), 1] := by rfl

@[simp, grind =] theorem bianchiVIIMatrix_apply (h p q r : ℝ) (i b : Fin 3) :
    bianchiVIIMatrix h p q r i b =
      let Δ := bianchiVIIDelta h
      let e := Real.exp (h * r / 2)
      ![![e * (Real.cos (Δ * r) - h / (2 * Δ) * Real.sin (Δ * r)), e / Δ * Real.sin (Δ * r), 0],
        ![-(e / Δ * Real.sin (Δ * r)), e * (Real.cos (Δ * r) + h / (2 * Δ) * Real.sin (Δ * r)), 0],
        ![q, -(p + h * q), 1]] i b := by rfl

theorem bianchiVIIMatrix_zero (h : ℝ) : bianchiVIIMatrix h 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bianchiVIIMatrix_det {h : ℝ} (hh : h ^ 2 < 4) (p q r : ℝ) :
    (bianchiVIIMatrix h p q r).det = Real.exp (h * r) := by
  have hΔ : bianchiVIIDelta h ≠ 0 := bianchiVIIDelta_ne_zero hh
  have hΔ2 : bianchiVIIDelta h ^ 2 = 1 - h ^ 2 / 4 := bianchiVIIDelta_sq hh
  have hsc : Real.cos (bianchiVIIDelta h * r) ^ 2 + Real.sin (bianchiVIIDelta h * r) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hexp : Real.exp (h * r / 2) * Real.exp (h * r / 2) = Real.exp (h * r) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdet : (bianchiVIIMatrix h p q r).det =
      (Real.exp (h * r / 2) * Real.exp (h * r / 2)) *
        (Real.cos (bianchiVIIDelta h * r) ^ 2 +
          ((1 - h ^ 2 / 4) / bianchiVIIDelta h ^ 2) *
            Real.sin (bianchiVIIDelta h * r) ^ 2) := by
    rw [bianchiVIIMatrix, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hΔ]
    ring
  rw [hdet, hexp, ← hΔ2, div_self (pow_ne_zero 2 hΔ), one_mul, hsc, mul_one]

theorem isUnit_bianchiVIIMatrix_det {h : ℝ} (hh : h ^ 2 < 4) (p q r : ℝ) :
    IsUnit (bianchiVIIMatrix h p q r).det := by
  rw [bianchiVIIMatrix_det hh]; exact (Real.exp_pos _).ne'.isUnit

theorem contDiff_bianchiVIIMatrix (h : ℝ) (i b : Fin 3) :
    ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ bianchiVIIMatrix h t.1 t.2.1 t.2.2 i b) := by
  have he : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.exp (h * t.2.2 / 2)) :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_coordR).div_const 2)
  have hc : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.cos (bianchiVIIDelta h * t.2.2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_coordR)
  have hs : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.sin (bianchiVIIDelta h * t.2.2)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_coordR)
  fin_cases i <;> fin_cases b <;> dsimp [bianchiVIIMatrix]
  · exact he.mul (hc.sub (contDiff_const.mul hs))
  · exact (he.div_const _).mul hs
  · exact contDiff_const
  · exact ((he.div_const _).mul hs).neg
  · exact he.mul (hc.add (contDiff_const.mul hs))
  · exact contDiff_const
  · exact contDiff_coordQ
  · exact (contDiff_coordP.add (contDiff_const.mul contDiff_coordQ)).neg
  · exact contDiff_const

private def bianchiVIIMp : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; 0, -1, 0]

private def bianchiVIIMq (h : ℝ) : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; 1, -h, 0]

private def bianchiVIIMr (h : ℝ) : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun p q r ↦
    let M := bianchiVIIMatrix h p q r
    !![-M 0 1, M 0 0 + h * M 0 1, 0; -M 1 1, M 1 0 + h * M 1 1, 0; 0, 0, 0]

private lemma hasFDerivAt_triple_exp_half_r (h p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.exp (h * t.2.2 / 2))
      (tripleLinear 0 0 (h / 2 * Real.exp (h * r₀ / 2))) (p₀, q₀, r₀) := by
  have hr : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ h * t.2.2 / 2)
      (tripleLinear 0 0 (h / 2)) (p₀, q₀, r₀) := by
    rw [show (fun t : ℝ × ℝ × ℝ ↦ h * t.2.2 / 2) = fun t ↦ (h / 2) * t.2.2 from
      funext fun _ ↦ by ring]
    exact (hasFDerivAt_triple_mul (hasFDerivAt_triple_const (h / 2) p₀ q₀ r₀)
      (hasFDerivAt_triple_r p₀ q₀ r₀)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  have hexp := (Real.hasDerivAt_exp (h * r₀ / 2)).comp_hasFDerivAt (p₀, q₀, r₀) hr
  exact hexp.congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
    simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_cos_delta_r (Δ p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.cos (Δ * t.2.2))
      (tripleLinear 0 0 (-Δ * Real.sin (Δ * r₀))) (p₀, q₀, r₀) := by
  have hr : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Δ * t.2.2) (tripleLinear 0 0 Δ) (p₀, q₀, r₀) :=
    (hasFDerivAt_triple_mul (hasFDerivAt_triple_const Δ p₀ q₀ r₀)
      (hasFDerivAt_triple_r p₀ q₀ r₀)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  have hcos := (Real.hasDerivAt_cos (Δ * r₀)).comp_hasFDerivAt (p₀, q₀, r₀) hr
  exact hcos.congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
    simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_triple_sin_delta_r (Δ p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.sin (Δ * t.2.2))
      (tripleLinear 0 0 (Δ * Real.cos (Δ * r₀))) (p₀, q₀, r₀) := by
  have hr : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Δ * t.2.2) (tripleLinear 0 0 Δ) (p₀, q₀, r₀) :=
    (hasFDerivAt_triple_mul (hasFDerivAt_triple_const Δ p₀ q₀ r₀)
      (hasFDerivAt_triple_r p₀ q₀ r₀)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  have hsin := (Real.hasDerivAt_sin (Δ * r₀)).comp_hasFDerivAt (p₀, q₀, r₀) hr
  exact hsin.congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
    simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_bianchiVIIMatrix {h : ℝ} (hh : h ^ 2 < 4)
    (i b : Fin 3) (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ bianchiVIIMatrix h t.1 t.2.1 t.2.2 i b)
      (tripleLinear (bianchiVIIMp p₀ q₀ r₀ i b) (bianchiVIIMq h p₀ q₀ r₀ i b)
        (bianchiVIIMr h p₀ q₀ r₀ i b)) (p₀, q₀, r₀) := by
  have hΔ : bianchiVIIDelta h ≠ 0 := bianchiVIIDelta_ne_zero hh
  have hΔ2 : bianchiVIIDelta h ^ 2 = 1 - h ^ 2 / 4 := bianchiVIIDelta_sq hh
  have he := hasFDerivAt_triple_exp_half_r h p₀ q₀ r₀
  have hc := hasFDerivAt_triple_cos_delta_r (bianchiVIIDelta h) p₀ q₀ r₀
  have hs := hasFDerivAt_triple_sin_delta_r (bianchiVIIDelta h) p₀ q₀ r₀
  have hhs := hasFDerivAt_triple_mul
    (hasFDerivAt_triple_const (h / (2 * bianchiVIIDelta h)) p₀ q₀ r₀) hs
  have hed : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.exp (h * t.2.2 / 2) / bianchiVIIDelta h)
      (tripleLinear 0 0 (h / 2 * Real.exp (h * r₀ / 2) / bianchiVIIDelta h)) (p₀, q₀, r₀) := by
    rw [show (fun t : ℝ × ℝ × ℝ ↦ Real.exp (h * t.2.2 / 2) / bianchiVIIDelta h) =
        fun t ↦ Real.exp (h * t.2.2 / 2) * (bianchiVIIDelta h)⁻¹ from funext fun _ ↦ by ring]
    exact (hasFDerivAt_triple_mul he
      (hasFDerivAt_triple_const (bianchiVIIDelta h)⁻¹ p₀ q₀ r₀)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  have h01 := hasFDerivAt_triple_mul hed hs
  have h00_r :
      (h / 2 * Real.exp (h * r₀ / 2)) *
          (Real.cos (bianchiVIIDelta h * r₀) -
            h / (2 * bianchiVIIDelta h) * Real.sin (bianchiVIIDelta h * r₀)) +
        Real.exp (h * r₀ / 2) *
          (-bianchiVIIDelta h * Real.sin (bianchiVIIDelta h * r₀) -
            h / (2 * bianchiVIIDelta h) * (bianchiVIIDelta h * Real.cos (bianchiVIIDelta h * r₀))) =
        -(Real.exp (h * r₀ / 2) / bianchiVIIDelta h * Real.sin (bianchiVIIDelta h * r₀)) := by
    field_simp [hΔ]
    ring_nf; rw [hΔ2]; ring
  have h11_r :
      (h / 2 * Real.exp (h * r₀ / 2)) *
          (Real.cos (bianchiVIIDelta h * r₀) +
            h / (2 * bianchiVIIDelta h) * Real.sin (bianchiVIIDelta h * r₀)) +
        Real.exp (h * r₀ / 2) *
          (-bianchiVIIDelta h * Real.sin (bianchiVIIDelta h * r₀) +
            h / (2 * bianchiVIIDelta h) * (bianchiVIIDelta h * Real.cos (bianchiVIIDelta h * r₀))) =
        -(Real.exp (h * r₀ / 2) / bianchiVIIDelta h * Real.sin (bianchiVIIDelta h * r₀)) +
          h * (Real.exp (h * r₀ / 2) *
            (Real.cos (bianchiVIIDelta h * r₀) +
              h / (2 * bianchiVIIDelta h) * Real.sin (bianchiVIIDelta h * r₀))) := by
    field_simp [hΔ]
    ring_nf; rw [hΔ2]; ring
  fin_cases i <;> fin_cases b <;>
    dsimp [bianchiVIIMatrix, bianchiVIIMp, bianchiVIIMq, bianchiVIIMr]
  · refine (hasFDerivAt_triple_mul he (hasFDerivAt_triple_sub hc hhs)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dp, dq, dr⟩ ↦ ?_)
    simp only [tripleLinear_apply, zero_mul, zero_add, add_zero]
    linear_combination dr * h00_r
  · refine h01.congr_fderiv (ContinuousLinearMap.ext fun ⟨dp, dq, dr⟩ ↦ ?_)
    simp only [tripleLinear_apply, zero_mul, zero_add, add_zero]
    have h01_r :
        h / 2 * Real.exp (h * r₀ / 2) / bianchiVIIDelta h *
            Real.sin (bianchiVIIDelta h * r₀) +
          Real.exp (h * r₀ / 2) / bianchiVIIDelta h *
            (bianchiVIIDelta h * Real.cos (bianchiVIIDelta h * r₀)) =
        Real.exp (h * r₀ / 2) * (Real.cos (bianchiVIIDelta h * r₀) -
            h / (2 * bianchiVIIDelta h) * Real.sin (bianchiVIIDelta h * r₀)) +
          h * (Real.exp (h * r₀ / 2) / bianchiVIIDelta h *
            Real.sin (bianchiVIIDelta h * r₀)) := by
      field_simp [hΔ]; ring
    linear_combination dr * h01_r
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · refine (hasFDerivAt_triple_neg h01).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dp, dq, dr⟩ ↦ ?_)
    simp only [tripleLinear_apply, zero_mul, zero_add, add_zero]
    have h10_r :
        -(h / 2 * Real.exp (h * r₀ / 2) / bianchiVIIDelta h *
            Real.sin (bianchiVIIDelta h * r₀) +
          Real.exp (h * r₀ / 2) / bianchiVIIDelta h *
            (bianchiVIIDelta h * Real.cos (bianchiVIIDelta h * r₀))) =
        -(Real.exp (h * r₀ / 2) * (Real.cos (bianchiVIIDelta h * r₀) +
          h / (2 * bianchiVIIDelta h) * Real.sin (bianchiVIIDelta h * r₀))) := by
      field_simp [hΔ]; ring
    linear_combination dr * h10_r
  · refine (hasFDerivAt_triple_mul he (hasFDerivAt_triple_add hc hhs)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dp, dq, dr⟩ ↦ ?_)
    simp only [tripleLinear_apply, zero_mul, zero_add, add_zero]
    linear_combination dr * h11_r
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_q p₀ q₀ r₀
  · refine (hasFDerivAt_triple_neg (hasFDerivAt_triple_add (hasFDerivAt_triple_p p₀ q₀ r₀)
      (hasFDerivAt_triple_mul (hasFDerivAt_triple_const h p₀ q₀ r₀)
        (hasFDerivAt_triple_q p₀ q₀ r₀)))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
        simp only [tripleLinear_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue]
        ring)
  · exact hasFDerivAt_triple_const 1 p₀ q₀ r₀

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem structConst_eq_bianchiVII_iff [Nonempty M] (P : PreKLA I M) {h : ℝ} (hh : h ^ 2 < 4) :
    P.structConst = (BianchiTable2Type.VII h hh).structConst ↔
      ∀ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = 0 ∧
        mlieBracket I (P.ξ 0) (P.ξ 2) x = P.ξ 1 x ∧
        mlieBracket I (P.ξ 1) (P.ξ 2) x = -P.ξ 0 x + h • P.ξ 1 x := by
  constructor
  · intro hc x
    simp [P.bracket_eq, hc, bianchiVII_structConst_val, Fin.sum_univ_three, neg_smul]
  · intro hc
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := hc x₀
    refine structConst_eq_table2_of_triples_part2 P (.VII h hh)
      ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ <;>
      simp [hx, bianchiVII_structConst_val, Fin.sum_univ_three, neg_smul]

/-- Repaired Table 1 commutator verification for Bianchi `VII_h` (`results.tex:52`, with
`X_3 = q ξ_1 - (p + h q) ξ_2 + ξ_3`, `ξ_3(p) = -q`, `ξ_2(q) = 1`, `ξ_3(r) = 1`):
`[ξ_a, X_i] = 0`. -/
theorem commute_bianchiVII [FiniteDimensional ℝ E] (P : PreKLA I M) {h : ℝ} (hh : h ^ 2 < 4)
    (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, -q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, p x + h * q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (a i : Fin 3) (x : M) :
    mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr (bianchiVIIMatrix h) (contDiff_bianchiVIIMatrix h) i) x =
      0 := by
  refine commute_table2Section_of_pde P p q r hp hq hr (bianchiVIIMatrix h)
    bianchiVIIMp (bianchiVIIMq h) (bianchiVIIMr h) (contDiff_bianchiVIIMatrix h)
    (hasFDerivAt_bianchiVIIMatrix hh)
    (fun a _ q₀ _ ↦ ![1, 0, -q₀] a) (fun a p₀ q₀ _ ↦ ![0, 1, p₀ + h * q₀] a)
    (fun a _ _ _ ↦ ![0, 0, 1] a) hp_pde hq_pde hr_pde ?_ a i x
  intro p₀ q₀ r₀ a i b
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    simp [hC, bianchiVII_structConst_val, Fin.sum_univ_three,
      bianchiVIIMp, bianchiVIIMq, bianchiVIIMr] <;> ring

/-- Repaired Table 1 invariant frame for Bianchi `VII_h` (`results.tex:52`). -/
def table2BianchiVIIInvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M) {h : ℝ}
    (hh : h ^ 2 < 4) (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, -q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, p x + h * q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) : InvariantFrame P :=
  table2InvariantFrame P p q r hp hq hr (bianchiVIIMatrix h) bianchiVIIMp (bianchiVIIMq h)
    (bianchiVIIMr h) (contDiff_bianchiVIIMatrix h) (isUnit_bianchiVIIMatrix_det hh)
    (hasFDerivAt_bianchiVIIMatrix hh)
    (fun a _ q₀ _ ↦ ![1, 0, -q₀] a) (fun a p₀ q₀ _ ↦ ![0, 1, p₀ + h * q₀] a)
    (fun a _ _ _ ↦ ![0, 0, 1] a) hp_pde hq_pde hr_pde
    fun p₀ q₀ r₀ a i b ↦ by
      fin_cases a <;> fin_cases i <;> fin_cases b <;>
        simp [hC, bianchiVII_structConst_val, Fin.sum_univ_three,
          bianchiVIIMp, bianchiVIIMq, bianchiVIIMr] <;> ring

@[simp, grind =] theorem table2BianchiVIIInvariantFrame_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    {h : ℝ} (hh : h ^ 2 < 4) (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, -q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, p x + h * q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (i : Fin 3) :
    (table2BianchiVIIInvariantFrame P hh hC p q r hp hq hr hp_pde hq_pde hr_pde).X i =
      table2Section P p q r hp hq hr (bianchiVIIMatrix h) (contDiff_bianchiVIIMatrix h) i :=
  table2InvariantFrame_X ..

theorem table2BianchiVIIInvariantFrame_normalized [FiniteDimensional ℝ E] (P : PreKLA I M)
    {h : ℝ} (hh : h ^ 2 < 4) (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, -q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, p x + h * q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i : Fin 3) :
    (table2BianchiVIIInvariantFrame P hh hC p q r hp hq hr hp_pde hq_pde hr_pde).X i x₀ =
      P.ξ i x₀ := by
  rw [table2BianchiVIIInvariantFrame_X]
  exact table2Section_normalized P p q r hp hq hr (bianchiVIIMatrix h)
    (contDiff_bianchiVIIMatrix h) (bianchiVIIMatrix_zero h) hp0 hq0 hr0 i

theorem table2BianchiVIIInvariantFrame_structConst [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) {h : ℝ} (hh : h ^ 2 < 4)
    (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, -q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, p x + h * q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i j : Fin 3) (x : M) :
    mlieBracket I
      ((table2BianchiVIIInvariantFrame P hh hC p q r hp hq hr hp_pde hq_pde hr_pde).X i)
      ((table2BianchiVIIInvariantFrame P hh hC p q r hp hq hr hp_pde hq_pde hr_pde).X j) x =
      ∑ k : Fin 3, (-(BianchiTable2Type.VII h hh).structConst i j k) •
        (table2BianchiVIIInvariantFrame P hh hC p q r
          hp hq hr hp_pde hq_pde hr_pde).X k x := by
  simpa [hC] using invariantFrame_structConst P
    (table2BianchiVIIInvariantFrame P hh hC p q r hp hq hr hp_pde hq_pde hr_pde) x₀
    (table2BianchiVIIInvariantFrame_normalized P hh hC p q r hp hq hr
      hp_pde hq_pde hr_pde hp0 hq0 hr0) i j x

/-- Frobenius PDE integrability for the repaired Bianchi `VII_h` PDE system. -/
theorem bianchiVII_pde_integrability (P : PreKLA I M) {h : ℝ} (hh : h ^ 2 < 4)
    (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, -q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, p x + h * q x] a)
    (a b : Fin 3) (x : M) :
    (∑ c : Fin 3, P.structConst a b c * ![1, 0, -q x] c =
      mvfderiv I (fun y ↦ ![1, 0, -q y] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![1, 0, -q y] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![0, 1, p x + h * q x] c =
      mvfderiv I (fun y ↦ ![0, 1, p y + h * q y] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![0, 1, p y + h * q y] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![(0 : ℝ), 0, 1] c =
      mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, (1 : ℝ)] b) x (P.ξ a x) -
        mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, (1 : ℝ)] a) x (P.ξ b x)) := by
  have hnq (k : Fin 3) :
      mvfderiv I (fun y ↦ -q y) x (P.ξ k x) = -![0, 1, p x + h * q x] k := by
    have hcomp := mvfderiv_triple_comp (F := fun _ v _ ↦ -v)
      (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      (hr.mdifferentiableAt (by simp)) (hasFDerivAt_triple_neg_q (p x) (q x) (r x)) (P.ξ k x)
    rw [hq_pde k x] at hcomp
    linarith
  have hphq (k : Fin 3) : mvfderiv I (fun y ↦ p y + h * q y) x (P.ξ k x) =
      ![1, 0, -q x] k + h * ![0, 1, p x + h * q x] k := by
    have hF : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ t.1 + h * t.2.1)
        (tripleLinear 1 h 0) (p x, q x, r x) :=
      (hasFDerivAt_triple_add (hasFDerivAt_triple_p (p x) (q x) (r x))
        (hasFDerivAt_triple_mul (hasFDerivAt_triple_const h (p x) (q x) (r x))
          (hasFDerivAt_triple_q (p x) (q x) (r x)))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ u + h * v)
      (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      (hr.mdifferentiableAt (by simp)) hF (P.ξ k x)
    rw [hp_pde k x, hq_pde k x] at hcomp
    linarith
  refine ⟨?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiVII_structConst_val, Fin.sum_univ_three, mvfderiv_const, hnq]
  · fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiVII_structConst_val, Fin.sum_univ_three, mvfderiv_const, hphq]
  · rw [mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_zero]
    fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiVII_structConst_val, Fin.sum_univ_three]

end BianchiVII

/-! ### 8. Bianchi Type VIII -/

section BianchiVIII

private lemma bianchiVIII_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.VIII.structConst a b c =
      ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
        ![![0, 0, -1], ![0, 0, 0], ![-1, 0, 0]],
        ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Table 1 coefficient matrix for Bianchi `VIII` (`results.tex:53`). -/
def bianchiVIIIMatrix (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cosh q * Real.cosh r,
     Real.cosh r * Real.sin p * Real.sinh q - Real.cos p * Real.sinh r,
     Real.cos p * Real.cosh r * Real.sinh q + Real.sin p * Real.sinh r;
     -(Real.cosh q * Real.sinh r),
     Real.cos p * Real.cosh r - Real.sin p * Real.sinh q * Real.sinh r,
     -(Real.cosh r * Real.sin p + Real.cos p * Real.sinh q * Real.sinh r);
     Real.sinh q,
     Real.cosh q * Real.sin p,
     Real.cos p * Real.cosh q]

theorem bianchiVIIIMatrix_def :
    bianchiVIIIMatrix = fun p q r : ℝ ↦
      !![Real.cosh q * Real.cosh r,
         Real.cosh r * Real.sin p * Real.sinh q - Real.cos p * Real.sinh r,
         Real.cos p * Real.cosh r * Real.sinh q + Real.sin p * Real.sinh r;
         -(Real.cosh q * Real.sinh r),
         Real.cos p * Real.cosh r - Real.sin p * Real.sinh q * Real.sinh r,
         -(Real.cosh r * Real.sin p + Real.cos p * Real.sinh q * Real.sinh r);
         Real.sinh q,
         Real.cosh q * Real.sin p,
         Real.cos p * Real.cosh q] := by rfl

@[simp, grind =] theorem bianchiVIIIMatrix_apply (p q r : ℝ) (i b : Fin 3) :
    bianchiVIIIMatrix p q r i b =
      ![![Real.cosh q * Real.cosh r,
          Real.cosh r * Real.sin p * Real.sinh q - Real.cos p * Real.sinh r,
          Real.cos p * Real.cosh r * Real.sinh q + Real.sin p * Real.sinh r],
        ![-(Real.cosh q * Real.sinh r),
          Real.cos p * Real.cosh r - Real.sin p * Real.sinh q * Real.sinh r,
          -(Real.cosh r * Real.sin p + Real.cos p * Real.sinh q * Real.sinh r)],
        ![Real.sinh q,
          Real.cosh q * Real.sin p,
          Real.cos p * Real.cosh q]] i b := by rfl

theorem bianchiVIIIMatrix_zero : bianchiVIIIMatrix 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma bianchiVIIIMatrix_eq_mul (p q r : ℝ) :
    bianchiVIIIMatrix p q r =
      !![Real.cosh r, -Real.sinh r, 0; -Real.sinh r, Real.cosh r, 0; 0, 0, 1] *
      !![Real.cosh q, 0, Real.sinh q; 0, 1, 0; Real.sinh q, 0, Real.cosh q] *
      !![1, 0, 0; 0, Real.cos p, -Real.sin p; 0, Real.sin p, Real.cos p] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem bianchiVIIIMatrix_det (p q r : ℝ) : (bianchiVIIIMatrix p q r).det = 1 := by
  rw [bianchiVIIIMatrix_eq_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hA : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  have hB : Real.cosh q ^ 2 - Real.sinh q ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq q
  have hC : Real.cos p ^ 2 + Real.sin p ^ 2 = 1 := Real.cos_sq_add_sin_sq p
  linear_combination (Real.cosh q ^ 2 - Real.sinh q ^ 2) * (Real.cos p ^ 2 + Real.sin p ^ 2) * hA +
    (Real.cos p ^ 2 + Real.sin p ^ 2) * hB + hC

theorem isUnit_bianchiVIIIMatrix_det (p q r : ℝ) : IsUnit (bianchiVIIIMatrix p q r).det := by
  rw [bianchiVIIIMatrix_det]; exact isUnit_one

theorem contDiff_bianchiVIIIMatrix (i b : Fin 3) :
    ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ bianchiVIIIMatrix t.1 t.2.1 t.2.2 i b) := by
  have hsp : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.sin t.1) :=
    Real.contDiff_sin.comp contDiff_coordP
  have hcp : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.cos t.1) :=
    Real.contDiff_cos.comp contDiff_coordP
  have hsq : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.sinh t.2.1) :=
    Real.contDiff_sinh.comp contDiff_coordQ
  have hcq : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.cosh t.2.1) :=
    Real.contDiff_cosh.comp contDiff_coordQ
  have hsr : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.sinh t.2.2) :=
    Real.contDiff_sinh.comp contDiff_coordR
  have hcr : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.cosh t.2.2) :=
    Real.contDiff_cosh.comp contDiff_coordR
  fin_cases i <;> fin_cases b <;> dsimp [bianchiVIIIMatrix]
  · exact hcq.mul hcr
  · exact ((hcr.mul hsp).mul hsq).sub (hcp.mul hsr)
  · exact ((hcp.mul hcr).mul hsq).add (hsp.mul hsr)
  · exact (hcq.mul hsr).neg
  · exact (hcp.mul hcr).sub ((hsp.mul hsq).mul hsr)
  · exact ((hcr.mul hsp).add ((hcp.mul hsq).mul hsr)).neg
  · exact hsq
  · exact hcq.mul hsp
  · exact hcp.mul hcq

private def bianchiVIIIMp : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun p q r ↦
    !![0,
       Real.cosh r * Real.cos p * Real.sinh q + Real.sin p * Real.sinh r,
       -Real.sin p * Real.cosh r * Real.sinh q + Real.cos p * Real.sinh r;
       0,
       -Real.sin p * Real.cosh r - Real.cos p * Real.sinh q * Real.sinh r,
       -(Real.cosh r * Real.cos p - Real.sin p * Real.sinh q * Real.sinh r);
       0,
       Real.cosh q * Real.cos p,
       -Real.sin p * Real.cosh q]

private def bianchiVIIIMq : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun p q r ↦
    !![Real.sinh q * Real.cosh r,
       Real.cosh r * Real.sin p * Real.cosh q,
       Real.cos p * Real.cosh r * Real.cosh q;
       -(Real.sinh q * Real.sinh r),
       -(Real.sin p * Real.cosh q * Real.sinh r),
       -(Real.cos p * Real.cosh q * Real.sinh r);
       Real.cosh q,
       Real.sinh q * Real.sin p,
       Real.cos p * Real.sinh q]

private def bianchiVIIIMr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun p q r ↦
    !![Real.cosh q * Real.sinh r,
       Real.sinh r * Real.sin p * Real.sinh q - Real.cos p * Real.cosh r,
       Real.cos p * Real.sinh r * Real.sinh q + Real.sin p * Real.cosh r;
       -(Real.cosh q * Real.cosh r),
       Real.cos p * Real.sinh r - Real.sin p * Real.sinh q * Real.cosh r,
       -(Real.sinh r * Real.sin p + Real.cos p * Real.sinh q * Real.cosh r);
       0, 0, 0]

private lemma hasFDerivAt_bianchiVIIIMatrix (i b : Fin 3) (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ bianchiVIIIMatrix t.1 t.2.1 t.2.2 i b)
      (tripleLinear (bianchiVIIIMp p₀ q₀ r₀ i b) (bianchiVIIIMq p₀ q₀ r₀ i b)
        (bianchiVIIIMr p₀ q₀ r₀ i b)) (p₀, q₀, r₀) := by
  have hsp := hasFDerivAt_triple_sin_p p₀ q₀ r₀
  have hcp := hasFDerivAt_triple_cos_p p₀ q₀ r₀
  have hsq := hasFDerivAt_triple_sinh_q p₀ q₀ r₀
  have hcq := hasFDerivAt_triple_cosh_q p₀ q₀ r₀
  have hsr := hasFDerivAt_triple_sinh_r p₀ q₀ r₀
  have hcr := hasFDerivAt_triple_cosh_r p₀ q₀ r₀
  fin_cases i <;> fin_cases b <;>
    dsimp [bianchiVIIIMatrix, bianchiVIIIMp, bianchiVIIIMq, bianchiVIIIMr]
  · exact (hasFDerivAt_triple_mul hcq hcr).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_sub (hasFDerivAt_triple_mul (hasFDerivAt_triple_mul hcr hsp) hsq)
      (hasFDerivAt_triple_mul hcp hsr)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_add (hasFDerivAt_triple_mul (hasFDerivAt_triple_mul hcp hcr) hsq)
      (hasFDerivAt_triple_mul hsp hsr)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_neg (hasFDerivAt_triple_mul hcq hsr)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_sub (hasFDerivAt_triple_mul hcp hcr)
      (hasFDerivAt_triple_mul (hasFDerivAt_triple_mul hsp hsq) hsr)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_neg (hasFDerivAt_triple_add (hasFDerivAt_triple_mul hcr hsp)
      (hasFDerivAt_triple_mul (hasFDerivAt_triple_mul hcp hsq) hsr))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact hsq
  · exact (hasFDerivAt_triple_mul hcq hsp).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
        simp only [tripleLinear_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue]; ring)
  · exact (hasFDerivAt_triple_mul hcp hcq).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
        simp only [tripleLinear_apply, Matrix.cons_val, Fin.isValue]; ring)

private lemma bianchiVIII_alg (p₀ q₀ r₀ : ℝ) (a i b : Fin 3) :
    bianchiVIIIMp p₀ q₀ r₀ i b *
        ![1, -Real.tanh q₀ * Real.sin p₀, -Real.tanh q₀ * Real.cos p₀] a +
      bianchiVIIIMq p₀ q₀ r₀ i b * ![0, Real.cos p₀, -Real.sin p₀] a +
      bianchiVIIIMr p₀ q₀ r₀ i b *
        ![0, Real.sin p₀ / Real.cosh q₀, Real.cos p₀ / Real.cosh q₀] a =
      -∑ c : Fin 3,
        BianchiTable2Type.VIII.structConst a c b * bianchiVIIIMatrix p₀ q₀ r₀ i c := by
  have hcq : Real.cosh q₀ ≠ 0 := (Real.cosh_pos q₀).ne'
  have hsc : Real.cos p₀ ^ 2 = 1 - Real.sin p₀ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq p₀]
  have hch : Real.cosh q₀ ^ 2 = 1 + Real.sinh q₀ ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq q₀]
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    simp only [bianchiVIII_structConst_val, Fin.sum_univ_three, bianchiVIIIMp, bianchiVIIIMq,
      bianchiVIIIMr, bianchiVIIIMatrix_apply, Real.tanh_eq_sinh_div_cosh, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue] <;>
    field_simp [hcq] <;> ring_nf <;> simp only [hsc, hch] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem structConst_eq_bianchiVIII_iff [Nonempty M] (P : PreKLA I M) :
    P.structConst = BianchiTable2Type.VIII.structConst ↔
      ∀ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = P.ξ 2 x ∧
        mlieBracket I (P.ξ 0) (P.ξ 2) x = -P.ξ 1 x ∧
        mlieBracket I (P.ξ 1) (P.ξ 2) x = -P.ξ 0 x := by
  constructor
  · intro hc x; simp [P.bracket_eq, hc, bianchiVIII_structConst_val, Fin.sum_univ_three]
  · intro hc
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := hc x₀
    refine structConst_eq_table2_of_triples_part2 P .VIII ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ <;>
      simp [hx, bianchiVIII_structConst_val, Fin.sum_univ_three]

/-- Table 1 commutator verification for Bianchi `VIII` (`results.tex:53`): `[ξ_a, X_i] = 0`. -/
theorem commute_bianchiVIII [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.VIII.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, -Real.tanh (q x) * Real.sin (p x),
        -Real.tanh (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cosh (q x), Real.cos (p x) / Real.cosh (q x)] a)
    (a i : Fin 3) (x : M) :
    mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr bianchiVIIIMatrix contDiff_bianchiVIIIMatrix i) x = 0 := by
  refine commute_table2Section_of_pde P p q r hp hq hr bianchiVIIIMatrix
    bianchiVIIIMp bianchiVIIIMq bianchiVIIIMr contDiff_bianchiVIIIMatrix
    hasFDerivAt_bianchiVIIIMatrix
    (fun a p₀ q₀ _ ↦ ![1, -Real.tanh q₀ * Real.sin p₀, -Real.tanh q₀ * Real.cos p₀] a)
    (fun a p₀ _ _ ↦ ![0, Real.cos p₀, -Real.sin p₀] a)
    (fun a p₀ q₀ _ ↦ ![0, Real.sin p₀ / Real.cosh q₀, Real.cos p₀ / Real.cosh q₀] a)
    hp_pde hq_pde hr_pde ?_ a i x
  intro p₀ q₀ r₀ a i b
  simpa [hC] using bianchiVIII_alg p₀ q₀ r₀ a i b

/-- Table 1 invariant frame for Bianchi `VIII` (`results.tex:53`). -/
def table2BianchiVIIIInvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.VIII.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, -Real.tanh (q x) * Real.sin (p x),
        -Real.tanh (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cosh (q x), Real.cos (p x) / Real.cosh (q x)] a) :
    InvariantFrame P :=
  table2InvariantFrame P p q r hp hq hr bianchiVIIIMatrix bianchiVIIIMp bianchiVIIIMq
    bianchiVIIIMr contDiff_bianchiVIIIMatrix isUnit_bianchiVIIIMatrix_det
    hasFDerivAt_bianchiVIIIMatrix
    (fun a p₀ q₀ _ ↦ ![1, -Real.tanh q₀ * Real.sin p₀, -Real.tanh q₀ * Real.cos p₀] a)
    (fun a p₀ _ _ ↦ ![0, Real.cos p₀, -Real.sin p₀] a)
    (fun a p₀ q₀ _ ↦ ![0, Real.sin p₀ / Real.cosh q₀, Real.cos p₀ / Real.cosh q₀] a)
    hp_pde hq_pde hr_pde fun p₀ q₀ r₀ a i b ↦ by
      simpa [hC] using bianchiVIII_alg p₀ q₀ r₀ a i b

@[simp, grind =] theorem table2BianchiVIIIInvariantFrame_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.VIII.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, -Real.tanh (q x) * Real.sin (p x),
        -Real.tanh (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cosh (q x), Real.cos (p x) / Real.cosh (q x)] a) (i : Fin 3) :
    (table2BianchiVIIIInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X i =
      table2Section P p q r hp hq hr bianchiVIIIMatrix contDiff_bianchiVIIIMatrix i :=
  table2InvariantFrame_X ..

theorem table2BianchiVIIIInvariantFrame_normalized [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.VIII.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, -Real.tanh (q x) * Real.sin (p x),
        -Real.tanh (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cosh (q x), Real.cos (p x) / Real.cosh (q x)] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i : Fin 3) :
    (table2BianchiVIIIInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X i x₀ =
      P.ξ i x₀ := by
  rw [table2BianchiVIIIInvariantFrame_X]
  exact table2Section_normalized P p q r hp hq hr bianchiVIIIMatrix
    contDiff_bianchiVIIIMatrix bianchiVIIIMatrix_zero hp0 hq0 hr0 i

theorem table2BianchiVIIIInvariantFrame_structConst [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) (hC : P.structConst = BianchiTable2Type.VIII.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, -Real.tanh (q x) * Real.sin (p x),
        -Real.tanh (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cosh (q x), Real.cos (p x) / Real.cosh (q x)] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i j : Fin 3) (x : M) :
    mlieBracket I
      ((table2BianchiVIIIInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X i)
      ((table2BianchiVIIIInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X j) x =
      ∑ k : Fin 3, (-BianchiTable2Type.VIII.structConst i j k) •
        (table2BianchiVIIIInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X k x := by
  simpa [hC] using invariantFrame_structConst P
    (table2BianchiVIIIInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde) x₀
    (table2BianchiVIIIInvariantFrame_normalized P hC p q r hp hq hr
      hp_pde hq_pde hr_pde hp0 hq0 hr0) i j x

/-- Frobenius PDE integrability for Bianchi `VIII` (`results.tex:53`). -/
theorem bianchiVIII_pde_integrability (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.VIII.structConst)
    (p q : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, -Real.tanh (q x) * Real.sin (p x),
        -Real.tanh (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (a b : Fin 3) (x : M) :
    (∑ c : Fin 3, P.structConst a b c *
        ![1, -Real.tanh (q x) * Real.sin (p x), -Real.tanh (q x) * Real.cos (p x)] c =
      mvfderiv I (fun y ↦ ![1, -Real.tanh (q y) * Real.sin (p y),
          -Real.tanh (q y) * Real.cos (p y)] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![1, -Real.tanh (q y) * Real.sin (p y),
          -Real.tanh (q y) * Real.cos (p y)] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![0, Real.cos (p x), -Real.sin (p x)] c =
      mvfderiv I (fun y ↦ ![0, Real.cos (p y), -Real.sin (p y)] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![0, Real.cos (p y), -Real.sin (p y)] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c *
        ![0, Real.sin (p x) / Real.cosh (q x), Real.cos (p x) / Real.cosh (q x)] c =
      mvfderiv I (fun y ↦ ![0, Real.sin (p y) / Real.cosh (q y),
          Real.cos (p y) / Real.cosh (q y)] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![0, Real.sin (p y) / Real.cosh (q y),
          Real.cos (p y) / Real.cosh (q y)] a) x (P.ξ b x)) := by
  have hp_md : MDiffAt p x := hp.mdifferentiableAt (by simp)
  have hq_md : MDiffAt q x := hq.mdifferentiableAt (by simp)
  have h0_md : MDiffAt (fun _ : M ↦ (0 : ℝ)) x := mdifferentiableAt_const
  have hsp : ∀ k : Fin 3, mvfderiv I (fun y ↦ Real.sin (p y)) x (P.ξ k x) =
      Real.cos (p x) * ![1, -Real.tanh (q x) * Real.sin (p x),
        -Real.tanh (q x) * Real.cos (p x)] k := by
    intro k
    have hcomp := mvfderiv_triple_comp (F := fun u _ _ ↦ Real.sin u) hp_md hq_md h0_md
      (hasFDerivAt_triple_sin_p (p x) (q x) 0) (P.ξ k x)
    rw [hp_pde k x] at hcomp; linarith
  have hcp : ∀ k : Fin 3, mvfderiv I (fun y ↦ Real.cos (p y)) x (P.ξ k x) =
      -Real.sin (p x) * ![1, -Real.tanh (q x) * Real.sin (p x),
        -Real.tanh (q x) * Real.cos (p x)] k := by
    intro k
    have hcomp := mvfderiv_triple_comp (F := fun u _ _ ↦ Real.cos u) hp_md hq_md h0_md
      (hasFDerivAt_triple_cos_p (p x) (q x) 0) (P.ξ k x)
    rw [hp_pde k x] at hcomp; linarith
  have hncp : ∀ k : Fin 3, mvfderiv I (fun y ↦ -Real.sin (p y)) x (P.ξ k x) =
      -Real.cos (p x) * ![1, -Real.tanh (q x) * Real.sin (p x),
        -Real.tanh (q x) * Real.cos (p x)] k := by
    intro k
    have hcomp := mvfderiv_triple_comp (F := fun u _ _ ↦ -Real.sin u) hp_md hq_md h0_md
      (hasFDerivAt_triple_neg (hasFDerivAt_triple_sin_p (p x) (q x) 0)) (P.ξ k x)
    rw [hp_pde k x] at hcomp; linarith
  have hth : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.tanh t.2.1)
      (tripleLinear 0 (1 / Real.cosh (q x) ^ 2) 0) (p x, q x, 0) :=
    ((Real.hasDerivAt_tanh (q x)).comp_hasFDerivAt (p x, q x, 0)
      (hasFDerivAt_triple_q (p x) (q x) 0)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
        simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)
  have hts : ∀ k : Fin 3, mvfderiv I (fun y ↦ -Real.tanh (q y) * Real.sin (p y)) x (P.ξ k x) =
      (-Real.tanh (q x) * Real.cos (p x)) *
          ![1, -Real.tanh (q x) * Real.sin (p x), -Real.tanh (q x) * Real.cos (p x)] k +
        (-(1 / Real.cosh (q x) ^ 2) * Real.sin (p x)) *
          ![0, Real.cos (p x), -Real.sin (p x)] k := by
    intro k
    have hF := hasFDerivAt_triple_neg (hasFDerivAt_triple_mul hth
      (hasFDerivAt_triple_sin_p (p x) (q x) 0))
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ -(Real.tanh v * Real.sin u))
      hp_md hq_md h0_md hF (P.ξ k x)
    have heq : (fun y ↦ -Real.tanh (q y) * Real.sin (p y)) =
        fun y ↦ -(Real.tanh (q y) * Real.sin (p y)) := by funext y; ring
    rw [heq, hcomp, hp_pde k x, hq_pde k x]; ring
  have htc : ∀ k : Fin 3, mvfderiv I (fun y ↦ -Real.tanh (q y) * Real.cos (p y)) x (P.ξ k x) =
      (Real.tanh (q x) * Real.sin (p x)) *
          ![1, -Real.tanh (q x) * Real.sin (p x), -Real.tanh (q x) * Real.cos (p x)] k +
        (-(1 / Real.cosh (q x) ^ 2) * Real.cos (p x)) *
          ![0, Real.cos (p x), -Real.sin (p x)] k := by
    intro k
    have hF := hasFDerivAt_triple_neg (hasFDerivAt_triple_mul hth
      (hasFDerivAt_triple_cos_p (p x) (q x) 0))
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ -(Real.tanh v * Real.cos u))
      hp_md hq_md h0_md hF (P.ξ k x)
    have heq : (fun y ↦ -Real.tanh (q y) * Real.cos (p y)) =
        fun y ↦ -(Real.tanh (q y) * Real.cos (p y)) := by funext y; ring
    rw [heq, hcomp, hp_pde k x, hq_pde k x]; ring
  have hinv_ch : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ (Real.cosh t.2.1)⁻¹)
      (tripleLinear 0 (-Real.sinh (q x) / Real.cosh (q x) ^ 2) 0) (p x, q x, 0) :=
    (((Real.hasDerivAt_cosh (q x)).inv (Real.cosh_pos (q x)).ne').comp_hasFDerivAt (p x, q x, 0)
      (hasFDerivAt_triple_q (p x) (q x) 0)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
        simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)
  have hsc_ch : ∀ k : Fin 3, mvfderiv I (fun y ↦ Real.sin (p y) / Real.cosh (q y)) x (P.ξ k x) =
      (Real.cos (p x) / Real.cosh (q x)) *
          ![1, -Real.tanh (q x) * Real.sin (p x), -Real.tanh (q x) * Real.cos (p x)] k +
        (-Real.sin (p x) * Real.sinh (q x) / Real.cosh (q x) ^ 2) *
          ![0, Real.cos (p x), -Real.sin (p x)] k := by
    intro k
    have hF := hasFDerivAt_triple_mul (hasFDerivAt_triple_sin_p (p x) (q x) 0) hinv_ch
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ Real.sin u * (Real.cosh v)⁻¹)
      hp_md hq_md h0_md hF (P.ξ k x)
    simp_rw [div_eq_mul_inv] at hcomp ⊢
    rw [hcomp, hp_pde k x, hq_pde k x]; ring
  have hcc_ch : ∀ k : Fin 3, mvfderiv I (fun y ↦ Real.cos (p y) / Real.cosh (q y)) x (P.ξ k x) =
      (-Real.sin (p x) / Real.cosh (q x)) *
          ![1, -Real.tanh (q x) * Real.sin (p x), -Real.tanh (q x) * Real.cos (p x)] k +
        (-Real.cos (p x) * Real.sinh (q x) / Real.cosh (q x) ^ 2) *
          ![0, Real.cos (p x), -Real.sin (p x)] k := by
    intro k
    have hF := hasFDerivAt_triple_mul (hasFDerivAt_triple_cos_p (p x) (q x) 0) hinv_ch
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ Real.cos u * (Real.cosh v)⁻¹)
      hp_md hq_md h0_md hF (P.ξ k x)
    simp_rw [div_eq_mul_inv] at hcomp ⊢
    rw [hcomp, hp_pde k x, hq_pde k x]; ring
  have hcq : Real.cosh (q x) ≠ 0 := (Real.cosh_pos (q x)).ne'
  have hsc : Real.cos (p x) ^ 2 = 1 - Real.sin (p x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (p x)]
  have hch : Real.cosh (q x) ^ 2 = 1 + Real.sinh (q x) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (q x)]
  refine ⟨?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp only [hC, bianchiVIII_structConst_val, Fin.sum_univ_three, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mvfderiv_const, zero_apply, hts, htc, sub_self] <;>
      simp_rw [Real.tanh_eq_sinh_div_cosh] <;>
      field_simp [hcq] <;> ring_nf <;> simp only [hsc, hch] <;> ring
  · fin_cases a <;> fin_cases b <;>
      simp only [hC, bianchiVIII_structConst_val, Fin.sum_univ_three, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mvfderiv_const, zero_apply, hcp, hncp, sub_self] <;>
      (try simp_rw [Real.tanh_eq_sinh_div_cosh]) <;>
      field_simp [hcq] <;> ring
  · fin_cases a <;> fin_cases b <;>
      simp only [hC, bianchiVIII_structConst_val, Fin.sum_univ_three, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mvfderiv_const, zero_apply, hsc_ch, hcc_ch, sub_self] <;>
      (try simp_rw [Real.tanh_eq_sinh_div_cosh]) <;>
      field_simp [hcq] <;> ring

end BianchiVIII

/-! ### 9. Bianchi Type IX (Repaired `ξ_3(r) = cos p / cos q` on `cos q ≠ 0`) -/

section BianchiIX

private lemma bianchiIX_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.IX.structConst a b c =
      ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
        ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Table 1 coefficient matrix for Bianchi `IX` (`results.tex:54`). -/
def bianchiIXMatrix (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos q * Real.cos r,
     Real.cos r * Real.sin p * Real.sin q - Real.cos p * Real.sin r,
     Real.cos p * Real.cos r * Real.sin q + Real.sin p * Real.sin r;
     Real.cos q * Real.sin r,
     Real.cos p * Real.cos r + Real.sin p * Real.sin q * Real.sin r,
     Real.cos p * Real.sin q * Real.sin r - Real.cos r * Real.sin p;
     -Real.sin q,
     Real.cos q * Real.sin p,
     Real.cos q * Real.cos p]

theorem bianchiIXMatrix_def :
    bianchiIXMatrix = fun p q r : ℝ ↦
      !![Real.cos q * Real.cos r,
         Real.cos r * Real.sin p * Real.sin q - Real.cos p * Real.sin r,
         Real.cos p * Real.cos r * Real.sin q + Real.sin p * Real.sin r;
         Real.cos q * Real.sin r,
         Real.cos p * Real.cos r + Real.sin p * Real.sin q * Real.sin r,
         Real.cos p * Real.sin q * Real.sin r - Real.cos r * Real.sin p;
         -Real.sin q,
         Real.cos q * Real.sin p,
         Real.cos q * Real.cos p] := by rfl

@[simp, grind =] theorem bianchiIXMatrix_apply (p q r : ℝ) (i b : Fin 3) :
    bianchiIXMatrix p q r i b =
      ![![Real.cos q * Real.cos r,
          Real.cos r * Real.sin p * Real.sin q - Real.cos p * Real.sin r,
          Real.cos p * Real.cos r * Real.sin q + Real.sin p * Real.sin r],
        ![Real.cos q * Real.sin r,
          Real.cos p * Real.cos r + Real.sin p * Real.sin q * Real.sin r,
          Real.cos p * Real.sin q * Real.sin r - Real.cos r * Real.sin p],
        ![-Real.sin q,
          Real.cos q * Real.sin p,
          Real.cos q * Real.cos p]] i b := by rfl

theorem bianchiIXMatrix_zero : bianchiIXMatrix 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma bianchiIXMatrix_eq_mul (p q r : ℝ) :
    bianchiIXMatrix p q r =
      !![Real.cos r, -Real.sin r, 0; Real.sin r, Real.cos r, 0; 0, 0, 1] *
      !![Real.cos q, 0, Real.sin q; 0, 1, 0; -Real.sin q, 0, Real.cos q] *
      !![1, 0, 0; 0, Real.cos p, -Real.sin p; 0, Real.sin p, Real.cos p] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem bianchiIXMatrix_det (p q r : ℝ) : (bianchiIXMatrix p q r).det = 1 := by
  rw [bianchiIXMatrix_eq_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hA : Real.cos r ^ 2 + Real.sin r ^ 2 = 1 := Real.cos_sq_add_sin_sq r
  have hB : Real.cos q ^ 2 + Real.sin q ^ 2 = 1 := Real.cos_sq_add_sin_sq q
  have hC : Real.cos p ^ 2 + Real.sin p ^ 2 = 1 := Real.cos_sq_add_sin_sq p
  linear_combination (Real.cos q ^ 2 + Real.sin q ^ 2) * (Real.cos p ^ 2 + Real.sin p ^ 2) * hA +
    (Real.cos p ^ 2 + Real.sin p ^ 2) * hB + hC

theorem isUnit_bianchiIXMatrix_det (p q r : ℝ) : IsUnit (bianchiIXMatrix p q r).det := by
  rw [bianchiIXMatrix_det]; exact isUnit_one

theorem contDiff_bianchiIXMatrix (i b : Fin 3) :
    ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ bianchiIXMatrix t.1 t.2.1 t.2.2 i b) := by
  have hsp : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.sin t.1) :=
    Real.contDiff_sin.comp contDiff_coordP
  have hcp : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.cos t.1) :=
    Real.contDiff_cos.comp contDiff_coordP
  have hsq : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.sin t.2.1) :=
    Real.contDiff_sin.comp contDiff_coordQ
  have hcq : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.cos t.2.1) :=
    Real.contDiff_cos.comp contDiff_coordQ
  have hsr : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.sin t.2.2) :=
    Real.contDiff_sin.comp contDiff_coordR
  have hcr : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ Real.cos t.2.2) :=
    Real.contDiff_cos.comp contDiff_coordR
  fin_cases i <;> fin_cases b <;> dsimp [bianchiIXMatrix]
  · exact hcq.mul hcr
  · exact ((hcr.mul hsp).mul hsq).sub (hcp.mul hsr)
  · exact ((hcp.mul hcr).mul hsq).add (hsp.mul hsr)
  · exact hcq.mul hsr
  · exact (hcp.mul hcr).add ((hsp.mul hsq).mul hsr)
  · exact ((hcp.mul hsq).mul hsr).sub (hcr.mul hsp)
  · exact hsq.neg
  · exact hcq.mul hsp
  · exact hcq.mul hcp

private def bianchiIXMp : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun p q r ↦
    !![0,
       Real.cos r * Real.cos p * Real.sin q + Real.sin p * Real.sin r,
       -Real.sin p * Real.cos r * Real.sin q + Real.cos p * Real.sin r;
       0,
       -Real.sin p * Real.cos r + Real.cos p * Real.sin q * Real.sin r,
       -Real.sin p * Real.sin q * Real.sin r - Real.cos r * Real.cos p;
       0,
       Real.cos q * Real.cos p,
       -Real.cos q * Real.sin p]

private def bianchiIXMq : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun p q r ↦
    !![-Real.sin q * Real.cos r,
       Real.cos r * Real.sin p * Real.cos q,
       Real.cos p * Real.cos r * Real.cos q;
       -Real.sin q * Real.sin r,
       Real.sin p * Real.cos q * Real.sin r,
       Real.cos p * Real.cos q * Real.sin r;
       -Real.cos q,
       -Real.sin q * Real.sin p,
       -Real.sin q * Real.cos p]

private def bianchiIXMr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun p q r ↦
    !![-Real.cos q * Real.sin r,
       -Real.sin r * Real.sin p * Real.sin q - Real.cos p * Real.cos r,
       -Real.cos p * Real.sin r * Real.sin q + Real.sin p * Real.cos r;
       Real.cos q * Real.cos r,
       -Real.cos p * Real.sin r + Real.sin p * Real.sin q * Real.cos r,
       Real.cos p * Real.sin q * Real.cos r + Real.sin r * Real.sin p;
       0, 0, 0]

private lemma hasFDerivAt_bianchiIXMatrix (i b : Fin 3) (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ bianchiIXMatrix t.1 t.2.1 t.2.2 i b)
      (tripleLinear (bianchiIXMp p₀ q₀ r₀ i b) (bianchiIXMq p₀ q₀ r₀ i b)
        (bianchiIXMr p₀ q₀ r₀ i b)) (p₀, q₀, r₀) := by
  have hsp := hasFDerivAt_triple_sin_p p₀ q₀ r₀
  have hcp := hasFDerivAt_triple_cos_p p₀ q₀ r₀
  have hsq := hasFDerivAt_triple_sin_q p₀ q₀ r₀
  have hcq := hasFDerivAt_triple_cos_q p₀ q₀ r₀
  have hsr := hasFDerivAt_triple_sin_r p₀ q₀ r₀
  have hcr := hasFDerivAt_triple_cos_r p₀ q₀ r₀
  fin_cases i <;> fin_cases b <;>
    dsimp [bianchiIXMatrix, bianchiIXMp, bianchiIXMq, bianchiIXMr]
  · exact (hasFDerivAt_triple_mul hcq hcr).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_sub (hasFDerivAt_triple_mul (hasFDerivAt_triple_mul hcr hsp) hsq)
      (hasFDerivAt_triple_mul hcp hsr)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_add (hasFDerivAt_triple_mul (hasFDerivAt_triple_mul hcp hcr) hsq)
      (hasFDerivAt_triple_mul hsp hsr)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_mul hcq hsr).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_add (hasFDerivAt_triple_mul hcp hcr)
      (hasFDerivAt_triple_mul (hasFDerivAt_triple_mul hsp hsq) hsr)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_sub (hasFDerivAt_triple_mul (hasFDerivAt_triple_mul hcp hsq) hsr)
      (hasFDerivAt_triple_mul hcr hsp)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp only [tripleLinear_apply]; ring)
  · exact (hasFDerivAt_triple_neg hsq).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
        simp only [tripleLinear_apply, Matrix.cons_val_zero]; ring)
  · exact (hasFDerivAt_triple_mul hcq hsp).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
        simp only [tripleLinear_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue]; ring)
  · exact (hasFDerivAt_triple_mul hcq hcp).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
        simp only [tripleLinear_apply, Matrix.cons_val, Fin.isValue]; ring)

private lemma bianchiIX_alg {p₀ q₀ r₀ : ℝ} (hq_cos : Real.cos q₀ ≠ 0) (a i b : Fin 3) :
    bianchiIXMp p₀ q₀ r₀ i b *
        ![1, Real.tan q₀ * Real.sin p₀, Real.tan q₀ * Real.cos p₀] a +
      bianchiIXMq p₀ q₀ r₀ i b * ![0, Real.cos p₀, -Real.sin p₀] a +
      bianchiIXMr p₀ q₀ r₀ i b *
        ![0, Real.sin p₀ / Real.cos q₀, Real.cos p₀ / Real.cos q₀] a =
      -∑ c : Fin 3,
        BianchiTable2Type.IX.structConst a c b * bianchiIXMatrix p₀ q₀ r₀ i c := by
  have hsc : Real.sin p₀ ^ 2 = 1 - Real.cos p₀ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq p₀]
  have hqc : Real.cos q₀ ^ 2 = 1 - Real.sin q₀ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq q₀]
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    simp only [bianchiIX_structConst_val, Fin.sum_univ_three, bianchiIXMp, bianchiIXMq,
      bianchiIXMr, bianchiIXMatrix_apply, Real.tan_eq_sin_div_cos, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue] <;>
    field_simp [hq_cos] <;> ring_nf <;> simp only [hsc, hqc] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem structConst_eq_bianchiIX_iff [Nonempty M] (P : PreKLA I M) :
    P.structConst = BianchiTable2Type.IX.structConst ↔
      ∀ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = P.ξ 2 x ∧
        mlieBracket I (P.ξ 0) (P.ξ 2) x = -P.ξ 1 x ∧
        mlieBracket I (P.ξ 1) (P.ξ 2) x = P.ξ 0 x := by
  constructor
  · intro hc x; simp [P.bracket_eq, hc, bianchiIX_structConst_val, Fin.sum_univ_three]
  · intro hc
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := hc x₀
    refine structConst_eq_table2_of_triples_part2 P .IX ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ <;>
      simp [hx, bianchiIX_structConst_val, Fin.sum_univ_three]

/-- Repaired Table 1 commutator verification for Bianchi `IX` (`results.tex:54`, with
`ξ_3(r) = cos(p) / cos(q)` on the domain `∀ x, cos(q x) ≠ 0`): `[ξ_a, X_i] = 0`. -/
theorem commute_bianchiIX [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IX.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (hq_cos : ∀ x, Real.cos (q x) ≠ 0)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, Real.tan (q x) * Real.sin (p x),
        Real.tan (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cos (q x), Real.cos (p x) / Real.cos (q x)] a)
    (a i : Fin 3) (x : M) :
    mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr bianchiIXMatrix contDiff_bianchiIXMatrix i) x = 0 := by
  refine ((commute_table2Section_iff P p q r hp hq hr bianchiIXMatrix
    bianchiIXMp bianchiIXMq bianchiIXMr contDiff_bianchiIXMatrix
    hasFDerivAt_bianchiIXMatrix a i).mpr fun b y ↦ ?_) x
  rw [hp_pde a y, hq_pde a y, hr_pde a y, hC]
  exact bianchiIX_alg (hq_cos y) a i b

/-- Repaired Table 1 invariant frame for Bianchi `IX` (`results.tex:54`, with
`ξ_3(r) = cos(p) / cos(q)` on `∀ x, cos(q x) ≠ 0`). -/
def table2BianchiIXInvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IX.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (hq_cos : ∀ x, Real.cos (q x) ≠ 0)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, Real.tan (q x) * Real.sin (p x),
        Real.tan (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cos (q x), Real.cos (p x) / Real.cos (q x)] a) :
    InvariantFrame P :=
  table2InvariantFrameAlg P p q r hp hq hr bianchiIXMatrix bianchiIXMp bianchiIXMq bianchiIXMr
    contDiff_bianchiIXMatrix isUnit_bianchiIXMatrix_det hasFDerivAt_bianchiIXMatrix
    fun a i b y ↦ by
      rw [hp_pde a y, hq_pde a y, hr_pde a y, hC]
      exact bianchiIX_alg (hq_cos y) a i b

@[simp, grind =] theorem table2BianchiIXInvariantFrame_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IX.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (hq_cos : ∀ x, Real.cos (q x) ≠ 0)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, Real.tan (q x) * Real.sin (p x),
        Real.tan (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cos (q x), Real.cos (p x) / Real.cos (q x)] a) (i : Fin 3) :
    (table2BianchiIXInvariantFrame P hC p q r hp hq hr hq_cos hp_pde hq_pde hr_pde).X i =
      table2Section P p q r hp hq hr bianchiIXMatrix contDiff_bianchiIXMatrix i :=
  table2InvariantFrameAlg_X ..

theorem table2BianchiIXInvariantFrame_normalized [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IX.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (hq_cos : ∀ x, Real.cos (q x) ≠ 0)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, Real.tan (q x) * Real.sin (p x),
        Real.tan (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cos (q x), Real.cos (p x) / Real.cos (q x)] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i : Fin 3) :
    (table2BianchiIXInvariantFrame P hC p q r hp hq hr hq_cos hp_pde hq_pde hr_pde).X i x₀ =
      P.ξ i x₀ := by
  rw [table2BianchiIXInvariantFrame_X]
  exact table2Section_normalized P p q r hp hq hr bianchiIXMatrix
    contDiff_bianchiIXMatrix bianchiIXMatrix_zero hp0 hq0 hr0 i

theorem table2BianchiIXInvariantFrame_structConst [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) (hC : P.structConst = BianchiTable2Type.IX.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (hq_cos : ∀ x, Real.cos (q x) ≠ 0)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, Real.tan (q x) * Real.sin (p x),
        Real.tan (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cos (q x), Real.cos (p x) / Real.cos (q x)] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i j : Fin 3) (x : M) :
    mlieBracket I
      ((table2BianchiIXInvariantFrame P hC p q r hp hq hr hq_cos hp_pde hq_pde hr_pde).X i)
      ((table2BianchiIXInvariantFrame P hC p q r hp hq hr hq_cos hp_pde hq_pde hr_pde).X j) x =
      ∑ k : Fin 3, (-BianchiTable2Type.IX.structConst i j k) •
        (table2BianchiIXInvariantFrame P hC p q r hp hq hr hq_cos
          hp_pde hq_pde hr_pde).X k x := by
  simpa [hC] using invariantFrame_structConst P
    (table2BianchiIXInvariantFrame P hC p q r hp hq hr hq_cos hp_pde hq_pde hr_pde) x₀
    (table2BianchiIXInvariantFrame_normalized P hC p q r hp hq hr hq_cos
      hp_pde hq_pde hr_pde hp0 hq0 hr0) i j x

/-- Frobenius PDE integrability for the repaired Bianchi `IX` PDE system on `cos(q) ≠ 0`. -/
theorem bianchiIX_pde_integrability (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IX.structConst)
    (p q : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hq_cos : ∀ x, Real.cos (q x) ≠ 0)
    (hp_pde : ∀ a x,
      mvfderiv I p x (P.ξ a x) = ![1, Real.tan (q x) * Real.sin (p x),
        Real.tan (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (a b : Fin 3) (x : M) :
    (∑ c : Fin 3, P.structConst a b c *
        ![1, Real.tan (q x) * Real.sin (p x), Real.tan (q x) * Real.cos (p x)] c =
      mvfderiv I (fun y ↦ ![1, Real.tan (q y) * Real.sin (p y),
          Real.tan (q y) * Real.cos (p y)] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![1, Real.tan (q y) * Real.sin (p y),
          Real.tan (q y) * Real.cos (p y)] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![0, Real.cos (p x), -Real.sin (p x)] c =
      mvfderiv I (fun y ↦ ![0, Real.cos (p y), -Real.sin (p y)] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![0, Real.cos (p y), -Real.sin (p y)] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c *
        ![0, Real.sin (p x) / Real.cos (q x), Real.cos (p x) / Real.cos (q x)] c =
      mvfderiv I (fun y ↦ ![0, Real.sin (p y) / Real.cos (q y),
          Real.cos (p y) / Real.cos (q y)] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![0, Real.sin (p y) / Real.cos (q y),
          Real.cos (p y) / Real.cos (q y)] a) x (P.ξ b x)) := by
  have hp_md : MDiffAt p x := hp.mdifferentiableAt (by simp)
  have hq_md : MDiffAt q x := hq.mdifferentiableAt (by simp)
  have h0_md : MDiffAt (fun _ : M ↦ (0 : ℝ)) x := mdifferentiableAt_const
  have hsp : ∀ k : Fin 3, mvfderiv I (fun y ↦ Real.sin (p y)) x (P.ξ k x) =
      Real.cos (p x) * ![1, Real.tan (q x) * Real.sin (p x),
        Real.tan (q x) * Real.cos (p x)] k := by
    intro k
    have hcomp := mvfderiv_triple_comp (F := fun u _ _ ↦ Real.sin u) hp_md hq_md h0_md
      (hasFDerivAt_triple_sin_p (p x) (q x) 0) (P.ξ k x)
    rw [hp_pde k x] at hcomp; linarith
  have hcp : ∀ k : Fin 3, mvfderiv I (fun y ↦ Real.cos (p y)) x (P.ξ k x) =
      -Real.sin (p x) * ![1, Real.tan (q x) * Real.sin (p x),
        Real.tan (q x) * Real.cos (p x)] k := by
    intro k
    have hcomp := mvfderiv_triple_comp (F := fun u _ _ ↦ Real.cos u) hp_md hq_md h0_md
      (hasFDerivAt_triple_cos_p (p x) (q x) 0) (P.ξ k x)
    rw [hp_pde k x] at hcomp; linarith
  have hncp : ∀ k : Fin 3, mvfderiv I (fun y ↦ -Real.sin (p y)) x (P.ξ k x) =
      -Real.cos (p x) * ![1, Real.tan (q x) * Real.sin (p x),
        Real.tan (q x) * Real.cos (p x)] k := by
    intro k
    have hcomp := mvfderiv_triple_comp (F := fun u _ _ ↦ -Real.sin u) hp_md hq_md h0_md
      (hasFDerivAt_triple_neg (hasFDerivAt_triple_sin_p (p x) (q x) 0)) (P.ξ k x)
    rw [hp_pde k x] at hcomp; linarith
  have htan : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.tan t.2.1)
      (tripleLinear 0 (1 / Real.cos (q x) ^ 2) 0) (p x, q x, 0) :=
    ((Real.hasDerivAt_tan (hq_cos x)).comp_hasFDerivAt (p x, q x, 0)
      (hasFDerivAt_triple_q (p x) (q x) 0)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
        simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)
  have hts : ∀ k : Fin 3, mvfderiv I (fun y ↦ Real.tan (q y) * Real.sin (p y)) x (P.ξ k x) =
      (Real.tan (q x) * Real.cos (p x)) *
          ![1, Real.tan (q x) * Real.sin (p x), Real.tan (q x) * Real.cos (p x)] k +
        ((1 / Real.cos (q x) ^ 2) * Real.sin (p x)) *
          ![0, Real.cos (p x), -Real.sin (p x)] k := by
    intro k
    have hF := hasFDerivAt_triple_mul htan (hasFDerivAt_triple_sin_p (p x) (q x) 0)
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ Real.tan v * Real.sin u)
      hp_md hq_md h0_md hF (P.ξ k x)
    rw [hcomp, hp_pde k x, hq_pde k x]; ring
  have htc : ∀ k : Fin 3, mvfderiv I (fun y ↦ Real.tan (q y) * Real.cos (p y)) x (P.ξ k x) =
      (-Real.tan (q x) * Real.sin (p x)) *
          ![1, Real.tan (q x) * Real.sin (p x), Real.tan (q x) * Real.cos (p x)] k +
        ((1 / Real.cos (q x) ^ 2) * Real.cos (p x)) *
          ![0, Real.cos (p x), -Real.sin (p x)] k := by
    intro k
    have hF := hasFDerivAt_triple_mul htan (hasFDerivAt_triple_cos_p (p x) (q x) 0)
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ Real.tan v * Real.cos u)
      hp_md hq_md h0_md hF (P.ξ k x)
    rw [hcomp, hp_pde k x, hq_pde k x]; ring
  have hinv_c : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ (Real.cos t.2.1)⁻¹)
      (tripleLinear 0 (Real.sin (q x) / Real.cos (q x) ^ 2) 0) (p x, q x, 0) :=
    (((Real.hasDerivAt_cos (q x)).inv (hq_cos x)).comp_hasFDerivAt (p x, q x, 0)
      (hasFDerivAt_triple_q (p x) (q x) 0)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by
        simp only [tripleLinear_apply, smul_apply, smul_eq_mul]; ring)
  have hsc_c : ∀ k : Fin 3, mvfderiv I (fun y ↦ Real.sin (p y) / Real.cos (q y)) x (P.ξ k x) =
      (Real.cos (p x) / Real.cos (q x)) *
          ![1, Real.tan (q x) * Real.sin (p x), Real.tan (q x) * Real.cos (p x)] k +
        (Real.sin (p x) * Real.sin (q x) / Real.cos (q x) ^ 2) *
          ![0, Real.cos (p x), -Real.sin (p x)] k := by
    intro k
    have hF := hasFDerivAt_triple_mul (hasFDerivAt_triple_sin_p (p x) (q x) 0) hinv_c
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ Real.sin u * (Real.cos v)⁻¹)
      hp_md hq_md h0_md hF (P.ξ k x)
    simp_rw [div_eq_mul_inv] at hcomp ⊢
    rw [hcomp, hp_pde k x, hq_pde k x]; ring
  have hcc_c : ∀ k : Fin 3, mvfderiv I (fun y ↦ Real.cos (p y) / Real.cos (q y)) x (P.ξ k x) =
      (-Real.sin (p x) / Real.cos (q x)) *
          ![1, Real.tan (q x) * Real.sin (p x), Real.tan (q x) * Real.cos (p x)] k +
        (Real.cos (p x) * Real.sin (q x) / Real.cos (q x) ^ 2) *
          ![0, Real.cos (p x), -Real.sin (p x)] k := by
    intro k
    have hF := hasFDerivAt_triple_mul (hasFDerivAt_triple_cos_p (p x) (q x) 0) hinv_c
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ Real.cos u * (Real.cos v)⁻¹)
      hp_md hq_md h0_md hF (P.ξ k x)
    simp_rw [div_eq_mul_inv] at hcomp ⊢
    rw [hcomp, hp_pde k x, hq_pde k x]; ring
  have hcq : Real.cos (q x) ≠ 0 := hq_cos x
  have hsc : Real.sin (p x) ^ 2 = 1 - Real.cos (p x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (p x)]
  have hqc : Real.cos (q x) ^ 2 = 1 - Real.sin (q x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (q x)]
  refine ⟨?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp only [hC, bianchiIX_structConst_val, Fin.sum_univ_three, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mvfderiv_const, zero_apply, hts, htc, sub_self] <;>
      simp_rw [Real.tan_eq_sin_div_cos] <;>
      field_simp [hcq] <;> ring_nf <;> simp only [hsc, hqc] <;> ring
  · fin_cases a <;> fin_cases b <;>
      simp only [hC, bianchiIX_structConst_val, Fin.sum_univ_three, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mvfderiv_const, zero_apply, hcp, hncp, sub_self] <;>
      (try simp_rw [Real.tan_eq_sin_div_cos]) <;>
      field_simp [hcq] <;> ring
  · fin_cases a <;> fin_cases b <;>
      simp only [hC, bianchiIX_structConst_val, Fin.sum_univ_three, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mvfderiv_const, zero_apply, hsc_c, hcc_c, sub_self] <;>
      (try simp_rw [Real.tan_eq_sin_div_cos]) <;>
      field_simp [hcq] <;> ring

end BianchiIX

end Papers.arxiv_2408_04938

end
