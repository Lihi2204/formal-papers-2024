module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Babu, Christos Masouros,
   Constantinos B. Papadias, Yonina C. Eldar, "Precoding for Multi-Cell ISAC: from Coordinated
   Beamforming to Coordinated Multipoint and Bi-Static Sensing", arXiv:2402.18387 (v1),
   https://arxiv.org/abs/2402.18387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2402_18387.BlockLevelPrecoding
public import Papers.arxiv_2402_18387.FisherInformation
public import Papers.arxiv_2402_18387.SystemModel

import Mathlib.Tactic.FinCases

/-!
# Source Discrepancy Counterexamples (`arXiv:2402.18387v1`)

This module provides explicit, self-contained counterexamples on genuine mathematical carriers
satisfying all standing and local assumptions of Nithin Babu, Christos Masouros, Constantinos B.
Papadias, and Yonina C. Eldar, *"Precoding for Multi-Cell ISAC: from Coordinated Beamforming to
Coordinated Multipoint and Bi-Static Sensing"* (`arXiv:2402.18387v1`), corresponding to every
item documented in `README.md` under `## Formalization Notes`.

## Main declarations

- **Erratum 1 (Proposition 1, Eqs. (8)–(9), missing conjugates on `α_{mm}`)**:
  `Papers.arxiv_2402_18387.erratum_prop1_cbfF11_ne`,
  `Papers.arxiv_2402_18387.erratum_prop1_cbfF12_ne`.
- **Erratum 2 (Proposition 2, Eqs. (14)–(15), missing conjugates, swapped receive-steering
  vectors `a`/`ȧ`, and repeated summation index `n`)**:
  `Papers.arxiv_2402_18387.erratum_prop2_compF11_ne`,
  `Papers.arxiv_2402_18387.erratum_prop2_compF11_realAlpha_ne`,
  `Papers.arxiv_2402_18387.erratum_prop2_compF12_ne`.
- **Erratum 3 (Proposition 3, Eq. (22) worst-case SINR numerator, un-repaired `(P1.A)` vs.
  `(P1)` feasibility for `δ > 0`, & CoMP Eq. (40) `Q_k = h_k h_kᴴ` vs `h_k* h_kᵀ`)**:
  `Papers.arxiv_2402_18387.erratum_prop3_cbfMin_ne`,
  `Papers.arxiv_2402_18387.erratum_prop3_p1a_one_rx_impossible`,
  `Papers.arxiv_2402_18387.erratum_prop3_p1a_sinr_ne`,
  `Papers.arxiv_2402_18387.erratum_prop3_compQk_ne`.
- **Erratum 4 (CoMP BLP Eqs. (38d), (43a) `K` vs `J * K` power sum index & CoMP SLP Eqs.
  (60)–(61) `δ` vs `√J * δ` CSI uncertainty radius)**:
  `Papers.arxiv_2402_18387.erratum_compBlp_power_index_ne`,
  `Papers.arxiv_2402_18387.erratum_compSlp_radius_ne`.
- **Erratum 5 (CBF-BLP `(P1.B)` Eq. (37b) sensing vs. communication noise variance & CoMP-BLP
  `(P2.B)` Eq. (44c) `γ` vs. `γ*` threshold)**:
  `Papers.arxiv_2402_18387.erratum_p1b_noise_variance_ne`,
  `Papers.arxiv_2402_18387.erratum_p2b_gamma_star_ne`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

namespace Papers.arxiv_2402_18387

/-! ### Erratum 1: Proposition 1, Eqs. (8)–(9) — Missing Conjugates on `α_{mm}` -/

/-- Counterexample showing that replacing `‖α‖²` by `α²` in the CBF angle-angle Fisher
information formula fails for non-real complex target reflection coefficients `α`. -/
theorem erratum_prop1_cbfF11_ne :
    let Cinv : Matrix (Fin 1) (Fin 1) ℂ := 1
    let α : ℂ := Complex.I
    let a : Fin 1 → ℂ := fun _ ↦ 1
    let adot : Fin 1 → ℂ := fun _ ↦ 1
    let v : Fin 1 → ℂ := fun _ ↦ 1
    let vdot : Fin 1 → ℂ := fun _ ↦ 0
    let X : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let R : Matrix (Fin 1) (Fin 1) ℂ := ((1 : ℂ) / 2) • (X * Xᴴ)
    let dmuTheta := cbfDmuTheta α a adot v vdot X
    Cinv.PosDef ∧ α ≠ 0 ∧ ((1 : ℂ) / (2 : ℕ)) • (X * Xᴴ) = R ∧
      slepianBangsEntry Cinv dmuTheta dmuTheta = 2 ∧
      (2 : ℂ) * α ^ 2 *
        (conjQuadForm adot Cinv adot * conjQuadForm v (entryConj R) v +
         conjQuadForm adot Cinv a * conjQuadForm v (entryConj R) vdot +
         conjQuadForm a Cinv adot * conjQuadForm vdot (entryConj R) v +
         conjQuadForm a Cinv a * conjQuadForm vdot (entryConj R) vdot) = -2 ∧
      slepianBangsEntry Cinv dmuTheta dmuTheta ≠
        (2 : ℂ) * α ^ 2 *
          (conjQuadForm adot Cinv adot * conjQuadForm v (entryConj R) v +
           conjQuadForm adot Cinv a * conjQuadForm v (entryConj R) vdot +
           conjQuadForm a Cinv adot * conjQuadForm vdot (entryConj R) v +
           conjQuadForm a Cinv a * conjQuadForm vdot (entryConj R) vdot) := by
  intro Cinv α a adot v vdot X R dmuTheta
  have hPos : Cinv.PosDef := Matrix.PosDef.one
  have hα : α ≠ 0 := Complex.I_ne_zero
  have hR : ((1 : ℂ) / (2 : ℕ)) • (X * Xᴴ) = R := by
    norm_num [R]
  have hL : ((2 : ℕ) : ℂ) ≠ 0 := by norm_num
  have hR1 : R 0 0 = 1 := by
    simp [R, X, Matrix.mul_apply]
  have htrue : slepianBangsEntry Cinv dmuTheta dmuTheta = 2 := by
    rw [cbfF11_eq Cinv α a adot v vdot X R hL hR]
    simp [Cinv, α, a, adot, v, vdot, conjQuadForm_eq_sum, entryConj_apply, hR1]
  have hpaper :
      (2 : ℂ) * α ^ 2 *
        (conjQuadForm adot Cinv adot * conjQuadForm v (entryConj R) v +
         conjQuadForm adot Cinv a * conjQuadForm v (entryConj R) vdot +
         conjQuadForm a Cinv adot * conjQuadForm vdot (entryConj R) v +
         conjQuadForm a Cinv a * conjQuadForm vdot (entryConj R) vdot) = -2 := by
    simp [Cinv, α, a, adot, v, vdot, conjQuadForm_eq_sum, entryConj_apply, hR1]
  refine ⟨hPos, hα, hR, htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  norm_num

/-- Counterexample showing that replacing `conj α` by `α` in the CBF angle-amplitude Fisher
information formula fails for non-real complex target reflection coefficients `α`. -/
theorem erratum_prop1_cbfF12_ne :
    let Cinv : Matrix (Fin 1) (Fin 1) ℂ := 1
    let α : ℂ := Complex.I
    let a : Fin 1 → ℂ := fun _ ↦ 1
    let adot : Fin 1 → ℂ := fun _ ↦ 1
    let v : Fin 1 → ℂ := fun _ ↦ 1
    let vdot : Fin 1 → ℂ := fun _ ↦ 0
    let X : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let R : Matrix (Fin 1) (Fin 1) ℂ := ((1 : ℂ) / 2) • (X * Xᴴ)
    let dmuTheta := cbfDmuTheta α a adot v vdot X
    let dmuAlphaR := cbfDmuAlphaR a v X
    Cinv.PosDef ∧ α ≠ 0 ∧ ((1 : ℂ) / (2 : ℕ)) • (X * Xᴴ) = R ∧
      slepianBangsEntry Cinv dmuTheta dmuAlphaR = -2 * Complex.I ∧
      (2 : ℂ) * α *
        (conjQuadForm adot Cinv a * conjQuadForm v (entryConj R) v +
         conjQuadForm a Cinv a * conjQuadForm vdot (entryConj R) v) = 2 * Complex.I ∧
      slepianBangsEntry Cinv dmuTheta dmuAlphaR ≠
        (2 : ℂ) * α *
          (conjQuadForm adot Cinv a * conjQuadForm v (entryConj R) v +
           conjQuadForm a Cinv a * conjQuadForm vdot (entryConj R) v) := by
  intro Cinv α a adot v vdot X R dmuTheta dmuAlphaR
  have hPos : Cinv.PosDef := Matrix.PosDef.one
  have hα : α ≠ 0 := Complex.I_ne_zero
  have hR : ((1 : ℂ) / (2 : ℕ)) • (X * Xᴴ) = R := by
    norm_num [R]
  have hL : ((2 : ℕ) : ℂ) ≠ 0 := by norm_num
  have hR1 : R 0 0 = 1 := by
    simp [R, X, Matrix.mul_apply]
  have htrue : slepianBangsEntry Cinv dmuTheta dmuAlphaR = -2 * Complex.I := by
    rw [cbfF12_eq Cinv α a adot v vdot X R hL hR]
    simp [Cinv, α, a, adot, v, vdot, conjQuadForm_eq_sum, entryConj_apply, hR1]
  have hpaper :
      (2 : ℂ) * α *
        (conjQuadForm adot Cinv a * conjQuadForm v (entryConj R) v +
         conjQuadForm a Cinv a * conjQuadForm vdot (entryConj R) v) = 2 * Complex.I := by
    simp [Cinv, α, a, adot, v, vdot, conjQuadForm_eq_sum, entryConj_apply, hR1]
  refine ⟨hPos, hα, hR, htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  intro h
  have him := congrArg Complex.im h
  simp at him
  norm_num at him

/-! ### Erratum 2: Proposition 2, Eqs. (14)–(15) — Conjugates, Swapped a/ȧ, and Double Sum -/

/-- Counterexample showing that the CoMP angle-angle Fisher information formula in Eq. (14)
differs from the true Slepian–Bangs entry both in its literal repeated-index transcription and in
its un-conjugated `(n, n')` double-sum reading. -/
theorem erratum_prop2_compF11_ne :
    let m : Fin 3 := 0
    let Cinv : Matrix (Fin 1) (Fin 1) ℂ := 1
    let α : Fin 3 → ℂ := ![Complex.I, 1, 2]
    let a : Fin 1 → ℂ := fun _ ↦ 1
    let adot : Fin 1 → ℂ := fun _ ↦ 1
    let v : Fin 3 → Fin 1 → ℂ := fun _ _ ↦ 1
    let vdotm : Fin 1 → ℂ := fun _ ↦ 0
    let X : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let R : Matrix (Fin 3) (Fin 3) ℂ := ((1 : ℂ) / 2) • (X * Xᴴ)
    let D := fun n ↦ blockSelect 3 1 n
    let vp := fun n ↦ zeroPadVec 3 1 n (v n)
    let vpdotm := zeroPadVec 3 1 m vdotm
    let Rc := entryConj R
    let dmuTheta := compDmuTheta m α a adot v vdotm X
    let paperLiteral :=
      (2 : ℂ) * (α m) ^ 2 *
        conjQuadForm adot Cinv adot * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
      (2 : ℂ) * (α m) ^ 2 *
        conjQuadForm adot Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) vpdotm +
      (2 : ℂ) * (α m) ^ 2 *
        conjQuadForm a Cinv adot * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
      (2 : ℂ) * (α m) ^ 2 *
        conjQuadForm a Cinv a * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) vpdotm +
      (2 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)) +
      (2 : ℂ) * α m * conjQuadForm a Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) vpdotm) +
      (2 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp m) (D m * Rc * (D n)ᴴ) (vp n)) +
      (2 : ℂ) * α m * conjQuadForm adot Cinv a *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm vpdotm (D m * Rc * (D n)ᴴ) (vp n)) +
      (2 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ _n ∈ Finset.univ.erase m, ∑ n ∈ Finset.univ.erase m,
          α n * conjQuadForm (vp n) (D n * Rc * (D n)ᴴ) (vp n))
    let paperUnconjDouble :=
      (2 : ℂ) * (α m) ^ 2 *
        conjQuadForm adot Cinv adot * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
      (2 : ℂ) * (α m) ^ 2 *
        conjQuadForm adot Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) vpdotm +
      (2 : ℂ) * (α m) ^ 2 *
        conjQuadForm a Cinv adot * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
      (2 : ℂ) * (α m) ^ 2 *
        conjQuadForm a Cinv a * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) vpdotm +
      (2 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)) +
      (2 : ℂ) * α m * conjQuadForm a Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) vpdotm) +
      (2 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp m) (D m * Rc * (D n)ᴴ) (vp n)) +
      (2 : ℂ) * α m * conjQuadForm adot Cinv a *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm vpdotm (D m * Rc * (D n)ᴴ) (vp n)) +
      (2 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, ∑ n' ∈ Finset.univ.erase m,
          α n * α n' * conjQuadForm (vp n) (D n * Rc * (D n')ᴴ) (vp n'))
    Cinv.PosDef ∧ ((1 : ℂ) / (2 : ℕ)) • (X * Xᴴ) = R ∧
      slepianBangsEntry Cinv dmuTheta dmuTheta = 20 ∧
      paperLiteral = -2 + 24 * Complex.I ∧
      paperUnconjDouble = -2 + 30 * Complex.I ∧
      slepianBangsEntry Cinv dmuTheta dmuTheta ≠ paperLiteral ∧
      slepianBangsEntry Cinv dmuTheta dmuTheta ≠ paperUnconjDouble := by
  intro m Cinv α a adot v vdotm X R D vp vpdotm Rc dmuTheta paperLiteral paperUnconjDouble
  have hPos : Cinv.PosDef := Matrix.PosDef.one
  have hR : ((1 : ℂ) / (2 : ℕ)) • (X * Xᴴ) = R := by
    norm_num [R]
  have hL : ((2 : ℕ) : ℂ) ≠ 0 := by norm_num
  have hRc : ∀ i j : Fin 3, Rc i j = 1 := by
    intro i j
    simp [Rc, entryConj_apply, R, X, Matrix.mul_apply]
  have hvp_quad : ∀ n₁ n₂ : Fin 3,
      conjQuadForm (zeroPadVec 3 1 n₁ (v n₁))
          (blockSelect 3 1 n₁ * entryConj R * (blockSelect 3 1 n₂)ᴴ)
          (zeroPadVec 3 1 n₂ (v n₂)) = 1 := by
    intro n₁ n₂
    rw [conjQuadForm_eq_sum]
    simp only [blockSelect_conjTranspose, Matrix.mul_apply, blockSelect_apply,
      zeroPadVec_def, show ∀ i j : Fin 3, entryConj R i j = 1 from hRc]
    fin_cases n₁ <;> fin_cases n₂ <;>
      simp [v, Fin.divNat]
  have hvpdot_left : ∀ n : Fin 3,
      conjQuadForm (zeroPadVec 3 1 0 vdotm)
          (blockSelect 3 1 0 * entryConj R * (blockSelect 3 1 n)ᴴ)
          (zeroPadVec 3 1 n (v n)) = 0 := by
    intro n
    simp [conjQuadForm_eq_sum, vdotm, zeroPadVec_def]
  have hvpdot_right : ∀ n : Fin 3,
      conjQuadForm (zeroPadVec 3 1 n (v n))
          (blockSelect 3 1 n * entryConj R * (blockSelect 3 1 0)ᴴ)
          (zeroPadVec 3 1 0 vdotm) = 0 := by
    intro n
    simp [conjQuadForm_eq_sum, vdotm, zeroPadVec_def]
  have hvpdot_dot :
      conjQuadForm (zeroPadVec 3 1 0 vdotm)
          (blockSelect 3 1 0 * entryConj R * (blockSelect 3 1 0)ᴴ)
          (zeroPadVec 3 1 0 vdotm) = 0 := by
    simp [conjQuadForm_eq_sum, vdotm, zeroPadVec_def]
  have haa : conjQuadForm adot Cinv adot = 1 ∧ conjQuadForm adot Cinv a = 1 ∧
      conjQuadForm a Cinv adot = 1 ∧ conjQuadForm a Cinv a = 1 := by
    simp [Cinv, a, adot, conjQuadForm_eq_sum]
  have herase : Finset.univ.erase m = ({1, 2} : Finset (Fin 3)) := by
    ext x
    fin_cases x <;> simp [m]
  have hα0 : α 0 = Complex.I := rfl
  have hα1 : α 1 = 1 := rfl
  have hα2 : α 2 = 2 := rfl
  have htrue : slepianBangsEntry Cinv dmuTheta dmuTheta = 20 := by
    rw [compF11_eq m Cinv α a adot v vdotm X R hL hR]
    simp only [herase, Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
      Fin.reduceEq, not_false_eq_true]
    dsimp only [m]
    simp only [hvp_quad, hvpdot_left, hvpdot_right, hvpdot_dot, haa.1, haa.2.1,
      haa.2.2.1, haa.2.2.2, hα0, hα1, hα2, Complex.normSq_I, star_one]
    norm_num
  have hlit : paperLiteral = -2 + 24 * Complex.I := by
    simp only [paperLiteral, m, D, vp, vpdotm, Rc, herase, Finset.sum_insert,
      Finset.sum_singleton, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      hvp_quad, hvpdot_left, hvpdot_right, hvpdot_dot, haa.1, haa.2.1, haa.2.2.1, haa.2.2.2,
      hα0, hα1, hα2]
    ring_nf; rw [Complex.I_sq]; ring
  have hunconj : paperUnconjDouble = -2 + 30 * Complex.I := by
    simp only [paperUnconjDouble, m, D, vp, vpdotm, Rc, herase, Finset.sum_insert,
      Finset.sum_singleton, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      hvp_quad, hvpdot_left, hvpdot_right, hvpdot_dot, haa.1, haa.2.1, haa.2.2.1, haa.2.2.2,
      hα0, hα1, hα2]
    ring_nf; rw [Complex.I_sq]; ring
  refine ⟨hPos, hR, htrue, hlit, hunconj, ?_, ?_⟩
  · rw [htrue, hlit]
    intro h
    have him := congrArg Complex.im h
    simp at him
  · rw [htrue, hunconj]
    intro h
    have him := congrArg Complex.im h
    simp at him

/-- Counterexample with purely real reflection coefficients `α = ![1, 1, 2]` and non-proportional
steering vectors `v 1 ≠ v 2` showing that the swapped receive-steering vectors `a`/`ȧ` and
double-sum index/factor errors in Eq. (14) produce a discrepancy even when all `α` parameters
are real. -/
theorem erratum_prop2_compF11_realAlpha_ne :
    let m : Fin 3 := 0
    let Cinv : Matrix (Fin 1) (Fin 1) ℂ := 1
    let α : Fin 3 → ℂ := ![1, 1, 2]
    let a : Fin 1 → ℂ := fun _ ↦ 1
    let adot : Fin 1 → ℂ := fun _ ↦ Complex.I
    let v : Fin 3 → Fin 2 → ℂ := ![ ![1, 0], ![1, 0], ![0, 1] ]
    let vdotm : Fin 2 → ℂ := ![0, 1]
    let X : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.of fun r c ↦ if r = 1 ∧ c = 0 then 1 else if r = 2 ∧ c = 0 then Complex.I else 0
    let R : Matrix (Fin 6) (Fin 6) ℂ := ((1 : ℂ) / 6) • (X * Xᴴ)
    let D := fun n ↦ blockSelect 3 2 n
    let vp := fun n ↦ zeroPadVec 3 2 n (v n)
    let vpdotm := zeroPadVec 3 2 m vdotm
    let Rc := entryConj R
    let dmuTheta := compDmuTheta m α a adot v vdotm X
    let paperLiteral :=
      (6 : ℂ) * (α m) ^ 2 *
        conjQuadForm adot Cinv adot * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
      (6 : ℂ) * (α m) ^ 2 *
        conjQuadForm adot Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) vpdotm +
      (6 : ℂ) * (α m) ^ 2 *
        conjQuadForm a Cinv adot * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
      (6 : ℂ) * (α m) ^ 2 *
        conjQuadForm a Cinv a * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) vpdotm +
      (6 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)) +
      (6 : ℂ) * α m * conjQuadForm a Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) vpdotm) +
      (6 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp m) (D m * Rc * (D n)ᴴ) (vp n)) +
      (6 : ℂ) * α m * conjQuadForm adot Cinv a *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm vpdotm (D m * Rc * (D n)ᴴ) (vp n)) +
      (6 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ _n ∈ Finset.univ.erase m, ∑ n ∈ Finset.univ.erase m,
          α n * conjQuadForm (vp n) (D n * Rc * (D n)ᴴ) (vp n))
    let paperDisambig :=
      (6 : ℂ) * (α m) ^ 2 *
        conjQuadForm adot Cinv adot * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
      (6 : ℂ) * (α m) ^ 2 *
        conjQuadForm adot Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) vpdotm +
      (6 : ℂ) * (α m) ^ 2 *
        conjQuadForm a Cinv adot * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
      (6 : ℂ) * (α m) ^ 2 *
        conjQuadForm a Cinv a * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) vpdotm +
      (6 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)) +
      (6 : ℂ) * α m * conjQuadForm a Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) vpdotm) +
      (6 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp m) (D m * Rc * (D n)ᴴ) (vp n)) +
      (6 : ℂ) * α m * conjQuadForm adot Cinv a *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm vpdotm (D m * Rc * (D n)ᴴ) (vp n)) +
      (6 : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, ∑ n' ∈ Finset.univ.erase m,
          α n * α n' * conjQuadForm (vp n) (D n * Rc * (D n')ᴴ) (vp n'))
    Cinv.PosDef ∧ (∀ n, (α n).im = 0) ∧ v 1 ≠ v 2 ∧
      ((1 : ℂ) / (6 : ℕ)) • (X * Xᴴ) = R ∧
      slepianBangsEntry Cinv dmuTheta dmuTheta = 0 ∧
      paperLiteral = 5 ∧
      paperDisambig = 4 ∧
      slepianBangsEntry Cinv dmuTheta dmuTheta ≠ paperLiteral ∧
      slepianBangsEntry Cinv dmuTheta dmuTheta ≠ paperDisambig := by
  intro m Cinv α a adot v vdotm X R D vp vpdotm Rc dmuTheta paperLiteral paperDisambig
  have hPos : Cinv.PosDef := Matrix.PosDef.one
  have hα_real : ∀ n, (α n).im = 0 := by
    intro n
    fin_cases n <;> simp [α]
  have hv_ne : v 1 ≠ v 2 := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
  have hR : ((1 : ℂ) / (6 : ℕ)) • (X * Xᴴ) = R := by
    norm_num [R]
  have hL : ((6 : ℕ) : ℂ) ≠ 0 := by norm_num
  have hRc_entry : ∀ i j : Fin 6,
      entryConj R i j = if i = 1 ∧ j = 1 then (1 : ℂ) / 6 else
        if i = 1 ∧ j = 2 then Complex.I / 6 else
        if i = 2 ∧ j = 1 then -Complex.I / 6 else
        if i = 2 ∧ j = 2 then (1 : ℂ) / 6 else 0 := by
    intro i j
    have hmul : (X * Xᴴ) i j = X i 0 * star (X j 0) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single 0 (fun c _ hc ↦ ?_) (fun h ↦ absurd (Finset.mem_univ 0) h)
      simp [X, hc]
    simp only [entryConj_apply, R, Matrix.smul_apply, smul_eq_mul, hmul]
    simp only [X]
    by_cases hi1 : i = 1 <;> by_cases hi2 : i = 2 <;>
      by_cases hj1 : j = 1 <;> by_cases hj2 : j = 2 <;>
      simp [hi1, hi2, hj1, hj2] <;> ring
  have hsum_12 : ∀ f : Fin (3 * 2) → ℂ, f 0 = 0 → f 3 = 0 → f 4 = 0 → f 5 = 0 →
      (∑ i : Fin (3 * 2), f i) = f 1 + f 2 := by
    intro f h0 h3 h4 h5
    rw [Fin.sum_univ_six, h0, h3, h4, h5]
    ring
  have hdiv1 : (1 : Fin (3 * 2)).divNat = 0 := by decide
  have hdiv2 : (2 : Fin (3 * 2)).divNat = 1 := by decide
  have hmod1 : (1 : Fin (3 * 2)).modNat = 1 := by decide
  have hmod2 : (2 : Fin (3 * 2)).modNat = 0 := by decide
  have hquad_eval : ∀ (u₁ u₂ : Fin (3 * 2) → ℂ) (n₁ n₂ : Fin 3),
      conjQuadForm u₁ (blockSelect 3 2 n₁ * entryConj R * (blockSelect 3 2 n₂)ᴴ) u₂ =
        (if (0 : Fin 3) = n₁ then star (u₁ 1) else 0) *
          ((if (0 : Fin 3) = n₂ then (1 / 6 : ℂ) * u₂ 1 else 0) +
           (if (1 : Fin 3) = n₂ then (Complex.I / 6) * u₂ 2 else 0)) +
        (if (1 : Fin 3) = n₁ then star (u₁ 2) else 0) *
          ((if (0 : Fin 3) = n₂ then (-Complex.I / 6) * u₂ 1 else 0) +
           (if (1 : Fin 3) = n₂ then (1 / 6 : ℂ) * u₂ 2 else 0)) := by
    intro u₁ u₂ n₁ n₂
    have hD2 : (blockSelect 3 2 n₂)ᴴ = blockSelect 3 2 n₂ := blockSelect_conjTranspose 3 2 n₂
    have hmat : ∀ i j : Fin (3 * 2),
        (blockSelect 3 2 n₁ * entryConj R * blockSelect 3 2 n₂) i j =
          (if i.divNat = n₁ then 1 else 0) * entryConj R i j *
            (if j.divNat = n₂ then 1 else 0) := by
      intro i j
      simp [Matrix.mul_apply, blockSelect_apply]
    rw [conjQuadForm_eq_sum, hD2]
    simp_rw [hmat]
    have houter :
        (∑ i : Fin (3 * 2), ∑ j : Fin (3 * 2),
          star (u₁ i) *
            ((if i.divNat = n₁ then 1 else 0) * entryConj R i j *
              (if j.divNat = n₂ then 1 else 0)) * u₂ j) =
        (∑ j : Fin (3 * 2),
          star (u₁ 1) *
            ((if (1 : Fin (3 * 2)).divNat = n₁ then 1 else 0) * entryConj R 1 j *
              (if j.divNat = n₂ then 1 else 0)) * u₂ j) +
        (∑ j : Fin (3 * 2),
          star (u₁ 2) *
            ((if (2 : Fin (3 * 2)).divNat = n₁ then 1 else 0) * entryConj R 2 j *
              (if j.divNat = n₂ then 1 else 0)) * u₂ j) := by
      refine hsum_12 _ ?_ ?_ ?_ ?_ <;>
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [hRc_entry, Fin.isValue, Fin.reduceEq, false_and, ↓reduceIte,
            mul_zero, zero_mul]
    have hRc0 : ∀ r j : Fin (3 * 2), (j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 5) → entryConj R r j = 0 := by
      intro r j hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp [entryConj_apply, R, X, Matrix.mul_apply]
    have hcol0 : ∀ (c : ℂ) (r j : Fin (3 * 2)), (j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 5) →
        c * ((if r.divNat = n₁ then 1 else 0) * entryConj R r j *
          (if j.divNat = n₂ then 1 else 0)) * u₂ j = 0 := by
      intro c r j hj
      rw [hRc0 r j hj]
      simp
    have hinner1 :
        (∑ j : Fin (3 * 2),
          star (u₁ 1) *
            ((if (1 : Fin (3 * 2)).divNat = n₁ then 1 else 0) * entryConj R 1 j *
              (if j.divNat = n₂ then 1 else 0)) * u₂ j) =
        (if (0 : Fin 3) = n₁ then star (u₁ 1) else 0) *
          ((if (0 : Fin 3) = n₂ then (1 / 6 : ℂ) * u₂ 1 else 0) +
           (if (1 : Fin 3) = n₂ then (Complex.I / 6) * u₂ 2 else 0)) := by
      rw [hsum_12 _ (hcol0 _ 1 0 (.inl rfl)) (hcol0 _ 1 3 (.inr (.inl rfl)))
        (hcol0 _ 1 4 (.inr (.inr (.inl rfl)))) (hcol0 _ 1 5 (.inr (.inr (.inr rfl))))]
      simp only [hRc_entry, hdiv1, hdiv2, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte,
        and_false]
      split_ifs <;> ring
    have hinner2 :
        (∑ j : Fin (3 * 2),
          star (u₁ 2) *
            ((if (2 : Fin (3 * 2)).divNat = n₁ then 1 else 0) * entryConj R 2 j *
              (if j.divNat = n₂ then 1 else 0)) * u₂ j) =
        (if (1 : Fin 3) = n₁ then star (u₁ 2) else 0) *
          ((if (0 : Fin 3) = n₂ then (-Complex.I / 6) * u₂ 1 else 0) +
           (if (1 : Fin 3) = n₂ then (1 / 6 : ℂ) * u₂ 2 else 0)) := by
      rw [hsum_12 _ (hcol0 _ 2 0 (.inl rfl)) (hcol0 _ 2 3 (.inr (.inl rfl)))
        (hcol0 _ 2 4 (.inr (.inr (.inl rfl)))) (hcol0 _ 2 5 (.inr (.inr (.inr rfl))))]
      simp only [hRc_entry, hdiv1, hdiv2, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte,
        and_false, false_and]
      split_ifs <;> ring
    rw [houter, hinner1, hinner2]
  have hquad_zeroPad : ∀ (k₁ k₂ n₁ n₂ : Fin 3) (w₁ w₂ : Fin 2 → ℂ),
      conjQuadForm (zeroPadVec 3 2 k₁ w₁)
          (blockSelect 3 2 n₁ * entryConj R * (blockSelect 3 2 n₂)ᴴ)
          (zeroPadVec 3 2 k₂ w₂) =
        (if (0 : Fin 3) = n₁ then
          star (if (1 : Fin (3 * 2)).divNat = k₁ then w₁ (1 : Fin (3 * 2)).modNat else 0)
        else 0) *
          ((if (0 : Fin 3) = n₂ then
            (1 / 6 : ℂ) *
              (if (1 : Fin (3 * 2)).divNat = k₂ then w₂ (1 : Fin (3 * 2)).modNat else 0)
          else 0) +
           (if (1 : Fin 3) = n₂ then
            (Complex.I / 6) *
              (if (2 : Fin (3 * 2)).divNat = k₂ then w₂ (2 : Fin (3 * 2)).modNat else 0)
          else 0)) +
        (if (1 : Fin 3) = n₁ then
          star (if (2 : Fin (3 * 2)).divNat = k₁ then w₁ (2 : Fin (3 * 2)).modNat else 0)
        else 0) *
          ((if (0 : Fin 3) = n₂ then
            (-Complex.I / 6) *
              (if (1 : Fin (3 * 2)).divNat = k₂ then w₂ (1 : Fin (3 * 2)).modNat else 0)
          else 0) +
           (if (1 : Fin 3) = n₂ then
            (1 / 6 : ℂ) *
              (if (2 : Fin (3 * 2)).divNat = k₂ then w₂ (2 : Fin (3 * 2)).modNat else 0)
          else 0)) := by
    intro k₁ k₂ n₁ n₂ w₁ w₂
    rw [hquad_eval]
    simp only [zeroPadVec_def]
  have haa : conjQuadForm adot Cinv adot = 1 ∧ conjQuadForm adot Cinv a = -Complex.I ∧
      conjQuadForm a Cinv adot = Complex.I ∧ conjQuadForm a Cinv a = 1 := by
    simp [Cinv, a, adot, conjQuadForm_eq_sum]
  have herase : Finset.univ.erase m = ({1, 2} : Finset (Fin 3)) := by
    ext x
    fin_cases x <;> simp [m]
  have htrue : slepianBangsEntry Cinv dmuTheta dmuTheta = 0 := by
    rw [compF11_eq m Cinv α a adot v vdotm X R hL hR]
    simp only [m, herase, Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
      Fin.reduceEq, not_false_eq_true, hquad_zeroPad, hdiv1, hdiv2, hmod1, hmod2, haa.1, haa.2.1,
      haa.2.2.1, haa.2.2.2, ↓reduceIte, α, v, vdotm, Complex.normSq, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_one, star_zero]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hlit : paperLiteral = 5 := by
    simp only [paperLiteral, m, D, vp, vpdotm, Rc, herase, Finset.sum_insert,
      Finset.sum_singleton, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, hquad_zeroPad,
      hdiv1, hdiv2, hmod1, hmod2, haa.1, haa.2.1, haa.2.2.1, haa.2.2.2, ↓reduceIte, α, v, vdotm,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hdis : paperDisambig = 4 := by
    simp only [paperDisambig, m, D, vp, vpdotm, Rc, herase, Finset.sum_insert,
      Finset.sum_singleton, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, hquad_zeroPad,
      hdiv1, hdiv2, hmod1, hmod2, haa.1, haa.2.1, haa.2.2.1, haa.2.2.2, ↓reduceIte, α, v, vdotm,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero]
    ring_nf; rw [Complex.I_sq]; norm_num
  refine ⟨hPos, hα_real, hv_ne, hR, htrue, hlit, hdis, ?_, ?_⟩
  · rw [htrue, hlit]
    norm_num
  · rw [htrue, hdis]
    norm_num

/-- Counterexample showing that omitting complex conjugates on `α_{mm}` and `α_{nm}` in the
CoMP angle-amplitude Fisher information formula fails for complex reflection gains. -/
theorem erratum_prop2_compF12_ne :
    let m : Fin 3 := 0
    let Cinv : Matrix (Fin 1) (Fin 1) ℂ := 1
    let α : Fin 3 → ℂ := ![Complex.I, 1, 2]
    let a : Fin 1 → ℂ := fun _ ↦ 1
    let adot : Fin 1 → ℂ := fun _ ↦ 1
    let v : Fin 3 → Fin 1 → ℂ := fun _ _ ↦ 1
    let vdotm : Fin 1 → ℂ := fun _ ↦ 0
    let X : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let R : Matrix (Fin 3) (Fin 3) ℂ := ((1 : ℂ) / 2) • (X * Xᴴ)
    let D := fun n ↦ blockSelect 3 1 n
    let vp := fun n ↦ zeroPadVec 3 1 n (v n)
    let vpdotm := zeroPadVec 3 1 m vdotm
    let Rc := entryConj R
    let dmuTheta := compDmuTheta m α a adot v vdotm X
    let dmuAlphaR := compDmuAlphaR m a (v m) X
    let paperEq15 :=
      (2 : ℂ) * α m * conjQuadForm adot Cinv a *
        conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
      (2 : ℂ) * α m * conjQuadForm a Cinv a *
        conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
      (2 : ℂ) * conjQuadForm adot Cinv a *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m))
    Cinv.PosDef ∧ ((1 : ℂ) / (2 : ℕ)) • (X * Xᴴ) = R ∧
      slepianBangsEntry Cinv dmuTheta dmuAlphaR = 6 - 2 * Complex.I ∧
      paperEq15 = 6 + 2 * Complex.I ∧
      slepianBangsEntry Cinv dmuTheta dmuAlphaR ≠ paperEq15 := by
  intro m Cinv α a adot v vdotm X R D vp vpdotm Rc dmuTheta dmuAlphaR paperEq15
  have hPos : Cinv.PosDef := Matrix.PosDef.one
  have hR : ((1 : ℂ) / (2 : ℕ)) • (X * Xᴴ) = R := by
    norm_num [R]
  have hL : ((2 : ℕ) : ℂ) ≠ 0 := by norm_num
  have hRc : ∀ i j : Fin 3, Rc i j = 1 := by
    intro i j
    simp [Rc, entryConj_apply, R, X, Matrix.mul_apply]
  have hvp_quad : ∀ n₁ n₂ : Fin 3,
      conjQuadForm (vp n₁) (D n₁ * Rc * (D n₂)ᴴ) (vp n₂) = 1 := by
    intro n₁ n₂
    rw [conjQuadForm_eq_sum]
    simp only [D, vp, blockSelect_conjTranspose, Matrix.mul_apply, blockSelect_apply,
      zeroPadVec_def, hRc]
    fin_cases n₁ <;> fin_cases n₂ <;>
      simp [v, Fin.divNat]
  have hvpdot_left : conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) = 0 := by
    simp [conjQuadForm_eq_sum, vpdotm, vdotm, zeroPadVec_def]
  have haa : conjQuadForm adot Cinv a = 1 ∧ conjQuadForm a Cinv a = 1 := by
    simp [Cinv, a, adot, conjQuadForm_eq_sum]
  have herase : Finset.univ.erase m = ({1, 2} : Finset (Fin 3)) := by
    ext x
    fin_cases x <;> simp [m]
  have htrue : slepianBangsEntry Cinv dmuTheta dmuAlphaR = 6 - 2 * Complex.I := by
    rw [compF12_eq m Cinv α a adot v vdotm X R hL hR]
    simp only [m, D, vp, vpdotm, Rc, hvp_quad, hvpdot_left, haa.1, haa.2, herase,
      Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, Fin.reduceEq,
      not_false_eq_true]
    norm_num [α]; ring
  have hpaper : paperEq15 = 6 + 2 * Complex.I := by
    simp only [paperEq15, m, D, vp, vpdotm, Rc, hvp_quad, hvpdot_left, haa.1, haa.2, herase,
      Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, Fin.reduceEq,
      not_false_eq_true]
    norm_num [α]; ring
  refine ⟨hPos, hR, htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  intro h
  have him := congrArg Complex.im h
  simp at him
  norm_num at him

/-! ### Erratum 3: Proposition 3, Eq. (22) & CoMP Eq. (39a) / Line 388 `Q_k` Definition -/

/-- Counterexample showing that the minimum of `|(h + e)ᵀ w|²` over the spherical CSI ball
`‖e‖² ≤ δ²` is strictly smaller than the nominal quadratic value `Re(tr((h* hᵀ)(w wᴴ)))`. -/
theorem erratum_prop3_cbfMin_ne :
    let h : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let δ : ℝ := 1 / 2
    let e : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 0]
    0 < δ ∧ e ∈ cbfCsiBall 2 δ ∧
      ‖vecTransposeMul (h + e) w‖ ^ 2 <
        Complex.re ((vecMulVec (star h.ofLp) h.ofLp * vecMulVec w.ofLp (star w.ofLp)).trace) := by
  intro h w δ e
  have hδ : 0 < δ := by norm_num [δ]
  have he : e ∈ cbfCsiBall 2 δ := by
    rw [mem_cbfCsiBall_iff, EuclideanSpace.norm_sq_eq]
    simp [e, δ, Fin.sum_univ_two]
  have hpert : ‖vecTransposeMul (h + e) w‖ ^ 2 = 1 / 4 := by
    rw [vecTransposeMul_def]
    simp [h, e, w, Fin.sum_univ_two]
    norm_num
  have hnom :
      Complex.re
        ((vecMulVec (star h.ofLp) h.ofLp * vecMulVec w.ofLp (star w.ofLp)).trace) = 1 := by
    rw [← normSq_vecTransposeMul_eq_trace, vecTransposeMul_def]
    simp [h, w, Fin.sum_univ_two]
  refine ⟨hδ, he, ?_⟩
  rw [hpert, hnom]
  norm_num

private lemma schurLmi4_quad_form (F : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3) (t : ℝ)
    (c : Fin 3 → ℝ) (y : ℝ) :
    let x : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim c (fun _ ↦ y)
    star x ⬝ᵥ (schurLmi4 F l t *ᵥ x) =
      (∑ i : Fin 3, ∑ j : Fin 3, c i * F i j * c j) + 2 * c l * y + t * y ^ 2 := by
  intro x
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
    schurLmi4_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, x,
    Sum.elim_inl, Sum.elim_inr, star_trivial]
  have h1 : (∑ i : Fin 3, c i * ((∑ j : Fin 3, F i j * c j) +
      (if i = l then (1 : ℝ) else 0) * y)) =
      (∑ i : Fin 3, ∑ j : Fin 3, c i * F i j * c j) + c l * y := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · rw [Finset.sum_eq_single l]
      · simp
      · intro i _ hi; simp [hi]
      · simp
  have h2 : y * ((∑ j : Fin 3, (if j = l then (1 : ℝ) else 0) * c j) + t * y) =
      c l * y + t * y ^ 2 := by
    rw [Finset.sum_eq_single l]
    · simp; ring
    · intro j _ hj; simp [hj]
    · simp
  linarith

private lemma schurLmi4_not_psd_of_zero_quad {F : Matrix (Fin 3) (Fin 3) ℝ} {l : Fin 3} {t : ℝ}
    {c : Fin 3 → ℝ} (hc_quad : (∑ i : Fin 3, ∑ j : Fin 3, c i * F i j * c j) ≤ 0)
    (hcl : c l ≠ 0) :
    ¬ (schurLmi4 F l t).PosSemidef := by
  intro hpsd
  let scale : ℝ := (t + 1) / (2 * c l)
  let x : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim (fun i ↦ scale * c i) (fun _ ↦ -1)
  have hnonneg : 0 ≤ star x ⬝ᵥ (schurLmi4 F l t *ᵥ x) := hpsd.dotProduct_mulVec_nonneg x
  rw [schurLmi4_quad_form] at hnonneg
  have hq : (∑ i : Fin 3, ∑ j : Fin 3, (scale * c i) * F i j * (scale * c j)) =
      scale ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, c i * F i j * c j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlin : 2 * (scale * c l) * (-1 : ℝ) + t * (-1 : ℝ) ^ 2 = -1 := by
    dsimp only [scale]
    field_simp [hcl]
    ring
  rw [hq, add_assoc, hlin] at hnonneg
  have hle : scale ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, c i * F i j * c j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg scale) hc_quad
  linarith

/-- Impossibility of single-receive-antenna (`Nrx = 1`), single-cell (`J = 1`), single-user
(`K = 1`), single-snapshot (`L = 1`) rank-one `(P1.A)` feasibility: a rank-one transmit covariance
with `Nrx = 1, L = 1` produces `1 × 1` complex echo derivatives spanning at most a `2`-dimensional
real subspace, so the `3 × 3` Slepian–Bangs Fisher information matrix `Fm` has rank at most `2`
and cannot satisfy `(schurLmi4 Fm l (t l)).PosSemidef` for all `l : Fin 3`. -/
theorem erratum_prop3_p1a_one_rx_impossible
    (ch : CbfChannel 1 1 2) (σRSq : ℝ) (α : Fin 1 → Fin 1 → ℂ)
    (a adot : Fin 1 → Fin 1 → ℂ) (v vdot : Fin 1 → Fin 1 → Fin 2 → ℂ)
    (m : Fin 1) (Wother : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
    (δ P_leak P_t Iintra Iinter : ℝ) (w : Fin 1 → EuclideanSpace ℂ (Fin 2))
    (t : Fin 3 → ℝ) (γ : ℝ) :
    ¬ CbfP1ARankOneFeasible 1 1 1 2 1 ch σRSq α a adot v vdot m Wother
        δ P_leak P_t Iintra Iinter w t γ := by
  obtain rfl : m = 0 := Fin.eq_zero m
  intro hfeas
  have hSchur := (CbfP1ARankOneFeasible_def 1 1 1 2 1 ch σRSq α a adot v vdot 0 Wother
    δ P_leak P_t Iintra Iinter w t γ).mp hfeas |>.1
  dsimp only at hSchur
  let R : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec (w 0).ofLp (star (w 0).ofLp)
  have hR_sum : (∑ k : Fin 1, vecMulVec (w k).ofLp (star (w k).ofLp)) = R := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  let Cinv : Matrix (Fin 1) (Fin 1) ℂ :=
    (cbfNoiseCov 1 σRSq (fun n m' ↦ targetResponse (α n m') (a m') (v n m'))
      (fun n ↦ ∑ k, Wother n k) 0)⁻¹
  let Fm := cbfFimOfCov 1 Cinv (α 0 0) (a 0) (adot 0) (v 0 0) (vdot 0 0) R
  have hSchur' : ∀ l : Fin 3, (schurLmi4 Fm l (t l)).PosSemidef := by
    intro l
    have hl := hSchur l
    rw [cbfCellFim_def, hR_sum] at hl
    exact hl
  have hCinv_eq : Cinv = ((σRSq : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    dsimp only [Cinv]
    rw [cbfNoiseCov_one_cell, compNoiseCov_def]
    by_cases hσ : (σRSq : ℂ) = 0
    · simp [hσ]
    · apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i; fin_cases j
      simp [hσ]
  let c : ℝ := σRSq⁻¹
  have hc_eq : (σRSq : ℂ)⁻¹ = (c : ℂ) := by simp [c]
  have hCinv_quad : ∀ u₁ u₂ : Fin 1 → ℂ,
      conjQuadForm u₁ Cinv u₂ = (c : ℂ) * (star (u₁ 0) * u₂ 0) := by
    intro u₁ u₂
    rw [hCinv_eq, hc_eq, conjQuadForm_eq_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
    ring
  let s₁ : ℂ := star (v 0 0 0) * star ((w 0) 0) + star (v 0 0 1) * star ((w 0) 1)
  let s₂ : ℂ := star (vdot 0 0 0) * star ((w 0) 0) + star (vdot 0 0 1) * star ((w 0) 1)
  have hR_quad : ∀ x y : Fin 2 → ℂ,
      conjQuadForm x (entryConj R) y =
        (star (x 0) * star ((w 0) 0) + star (x 1) * star ((w 0) 1)) *
          ((w 0) 0 * y 0 + (w 0) 1 * y 1) := by
    intro x y
    rw [conjQuadForm_eq_sum]
    simp only [Fin.sum_univ_two, entryConj_apply, R, vecMulVec_apply, Pi.star_apply, star_mul,
      star_star]
    ring
  have hs11 : conjQuadForm (v 0 0) (entryConj R) (v 0 0) = s₁ * star s₁ := by
    rw [hR_quad]; simp [s₁, mul_comm]
  have hs12 : conjQuadForm (v 0 0) (entryConj R) (vdot 0 0) = s₁ * star s₂ := by
    rw [hR_quad]; simp [s₁, s₂, mul_comm]
  have hs21 : conjQuadForm (vdot 0 0) (entryConj R) (v 0 0) = s₂ * star s₁ := by
    rw [hR_quad]; simp [s₁, s₂, mul_comm]
  have hs22 : conjQuadForm (vdot 0 0) (entryConj R) (vdot 0 0) = s₂ * star s₂ := by
    rw [hR_quad]; simp [s₂, mul_comm]
  let z₁ : ℂ := α 0 0 * (adot 0 0 * star s₁ + a 0 0 * star s₂)
  let z₂ : ℂ := a 0 0 * star s₁
  have hF11 :
      (1 : ℂ) * (Complex.normSq (α 0 0) : ℂ) *
        (conjQuadForm (adot 0) Cinv (adot 0) * conjQuadForm (v 0 0) (entryConj R) (v 0 0) +
         conjQuadForm (adot 0) Cinv (a 0) * conjQuadForm (v 0 0) (entryConj R) (vdot 0 0) +
         conjQuadForm (a 0) Cinv (adot 0) * conjQuadForm (vdot 0 0) (entryConj R) (v 0 0) +
         conjQuadForm (a 0) Cinv (a 0) * conjQuadForm (vdot 0 0) (entryConj R) (vdot 0 0)) =
      (c : ℂ) * (star z₁ * z₁) := by
    rw [hCinv_quad, hCinv_quad, hCinv_quad, hCinv_quad, hs11, hs12, hs21, hs22]
    have hα : (Complex.normSq (α 0 0) : ℂ) = star (α 0 0) * α 0 0 :=
      Complex.ext (by simp [Complex.normSq, mul_comm]) (by simp [Complex.normSq]; ring)
    rw [hα]
    dsimp only [z₁]
    simp only [star_mul, star_add, star_star]
    ring
  have hF12 :
      (1 : ℂ) * star (α 0 0) *
        (conjQuadForm (adot 0) Cinv (a 0) * conjQuadForm (v 0 0) (entryConj R) (v 0 0) +
         conjQuadForm (a 0) Cinv (a 0) * conjQuadForm (vdot 0 0) (entryConj R) (v 0 0)) =
      (c : ℂ) * (star z₁ * z₂) := by
    rw [hCinv_quad, hCinv_quad, hs11, hs21]
    dsimp only [z₁, z₂]
    simp only [star_mul, star_add, star_star]
    ring
  have hF22 :
      (1 : ℂ) * (conjQuadForm (a 0) Cinv (a 0) * conjQuadForm (v 0 0) (entryConj R) (v 0 0)) =
      (c : ℂ) * (star z₂ * z₂) := by
    rw [hCinv_quad, hs11]
    dsimp only [z₂]
    simp only [star_mul, star_star]
    ring
  have hFm_eq : Fm = slepianBangsFim ((c : ℂ) * (star z₁ * z₁))
      ((c : ℂ) * (star z₁ * z₂)) ((c : ℂ) * (star z₂ * z₂)) := by
    dsimp only [Fm]
    rw [cbfFimOfCov_def]
    dsimp only
    rw [Nat.cast_one, hF11, hF12, hF22]
  have hquad_eval : ∀ u : Fin 3 → ℝ,
      (∑ i : Fin 3, ∑ j : Fin 3, u i * Fm i j * u j) =
        2 * c * ((u 0 * z₁.re + u 1 * z₂.re - u 2 * z₂.im) ^ 2 +
          (u 0 * z₁.im + u 1 * z₂.im + u 2 * z₂.re) ^ 2) := by
    intro u
    rw [hFm_eq, Fin.sum_univ_three]
    simp [Fin.sum_univ_three]
    ring
  by_cases hc_nonpos : c ≤ 0
  · have hq : (∑ i : Fin 3, ∑ j : Fin 3,
        (![0, 1, 0] : Fin 3 → ℝ) i * Fm i j * (![0, 1, 0] : Fin 3 → ℝ) j) ≤ 0 := by
      rw [hquad_eval]
      have hsq : 0 ≤ ((![0, 1, 0] : Fin 3 → ℝ) 0 * z₁.re +
          (![0, 1, 0] : Fin 3 → ℝ) 1 * z₂.re - (![0, 1, 0] : Fin 3 → ℝ) 2 * z₂.im) ^ 2 +
          ((![0, 1, 0] : Fin 3 → ℝ) 0 * z₁.im +
          (![0, 1, 0] : Fin 3 → ℝ) 1 * z₂.im + (![0, 1, 0] : Fin 3 → ℝ) 2 * z₂.re) ^ 2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hc_nonpos)
        hsq
    exact schurLmi4_not_psd_of_zero_quad hq (by norm_num) (hSchur' 1)
  · push Not at hc_nonpos
    by_cases hz2 : z₂.re ^ 2 + z₂.im ^ 2 = 0
    · have hz2_re : z₂.re = 0 := by nlinarith [sq_nonneg z₂.re, sq_nonneg z₂.im]
      have hz2_im : z₂.im = 0 := by nlinarith [sq_nonneg z₂.re, sq_nonneg z₂.im]
      have hq : (∑ i : Fin 3, ∑ j : Fin 3,
          (![0, 1, 0] : Fin 3 → ℝ) i * Fm i j * (![0, 1, 0] : Fin 3 → ℝ) j) ≤ 0 := by
        rw [hquad_eval]
        simp [hz2_re, hz2_im]
      exact schurLmi4_not_psd_of_zero_quad hq (by norm_num) (hSchur' 1)
    · let d : ℝ := z₂.re ^ 2 + z₂.im ^ 2
      let u : Fin 3 → ℝ :=
        ![1, -(z₁.re * z₂.re + z₁.im * z₂.im) / d, (z₁.re * z₂.im - z₁.im * z₂.re) / d]
      have hu0 : u 0 = 1 := rfl
      have hu1 : u 1 = -(z₁.re * z₂.re + z₁.im * z₂.im) / d := rfl
      have hu2 : u 2 = (z₁.re * z₂.im - z₁.im * z₂.re) / d := rfl
      have hq : (∑ i : Fin 3, ∑ j : Fin 3, u i * Fm i j * u j) ≤ 0 := by
        rw [hquad_eval]
        have hz1 : u 0 * z₁.re + u 1 * z₂.re - u 2 * z₂.im = 0 := by
          rw [hu0, hu1, hu2]
          dsimp only [d]
          field_simp [hz2]
          ring
        have hz2' : u 0 * z₁.im + u 1 * z₂.im + u 2 * z₂.re = 0 := by
          rw [hu0, hu1, hu2]
          dsimp only [d]
          field_simp [hz2]
          ring
        rw [hz1, hz2']
        norm_num
      exact schurLmi4_not_psd_of_zero_quad hq (by norm_num [u]) (hSchur' 0)

/-- Counterexample showing that un-repaired `(P1.A)` rank-one feasibility (`CbfP1ARankOneFeasible`,
using the nominal desired-signal power `‖hᵀ w‖²` of Eq. (35)) fails joint `(P1)` feasibility
(`CbfP1Feasible`, violating Eq. (19c) worst-case SINR over `cbfCsiBall`) when `δ > 0`. -/
theorem erratum_prop3_p1a_sinr_ne :
    let ch : CbfChannel 1 1 2 := ⟨fun _ _ _ ↦ WithLp.toLp 2 ![1, 0], 1⟩
    let bf : CbfBeamformer 1 1 2 := ⟨fun _ _ ↦ WithLp.toLp 2 ![1, 0]⟩
    let α : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let a : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
    let adot : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![0, 1]
    let v : Fin 1 → Fin 1 → Fin 2 → ℂ := fun _ _ ↦ ![1, 0]
    let vdot : Fin 1 → Fin 1 → Fin 2 → ℂ := fun _ _ ↦ ![0, 1]
    let σRSq : ℝ := 1
    let δ : ℝ := 1 / 2
    let P_leak : ℝ := 10
    let P_t : ℝ := 10
    let Iintra : ℝ := 0
    let Iinter : ℝ := 0
    let t : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 1
    let γ : ℝ := 1
    0 < δ ∧
      CbfP1ARankOneFeasible 1 1 2 2 1 ch σRSq α a adot v vdot 0
        (cbfUserCov bf) δ P_leak P_t Iintra Iinter (bf.w 0) (t 0) γ ∧
      ¬ CbfP1Feasible 1 1 2 2 1 ch σRSq α a adot v vdot δ P_leak P_t bf t γ := by
  intro ch bf α a adot v vdot σRSq δ P_leak P_t Iintra Iinter t γ
  have hδ : 0 < δ := by norm_num [δ]
  let R : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec (bf.w 0 0).ofLp (star (bf.w 0 0).ofLp)
  have hR_sum : (∑ k : Fin 1, vecMulVec (bf.w 0 k).ofLp (star (bf.w 0 k).ofLp)) = R := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hR_entry : ∀ i j : Fin 2, R i j = if i = 0 ∧ j = 0 then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [R, bf]
  have hFim_eq :
      cbfCellFim 1 2 2 1 σRSq α a adot v vdot 0
        (fun n ↦ ∑ k, cbfUserCov bf n k) R = Matrix.diagonal ![2, 2, 2] := by
    rw [cbfCellFim_def, cbfNoiseCov_one_cell, compNoiseCov_def]
    have h1 : ((σRSq : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = 1 := by
      simp [σRSq]
    rw [h1, cbfFimOfCov_def]
    dsimp only
    have haa1 : conjQuadForm (adot 0) (1 : Matrix (Fin 2) (Fin 2) ℂ) (adot 0) = 1 := by
      simp [conjQuadForm_eq_sum, adot, Fin.sum_univ_two]
    have haa2 : conjQuadForm (adot 0) (1 : Matrix (Fin 2) (Fin 2) ℂ) (a 0) = 0 := by
      simp [conjQuadForm_eq_sum, adot, a, Fin.sum_univ_two]
    have haa3 : conjQuadForm (a 0) (1 : Matrix (Fin 2) (Fin 2) ℂ) (adot 0) = 0 := by
      simp [conjQuadForm_eq_sum, adot, a, Fin.sum_univ_two]
    have haa4 : conjQuadForm (a 0) (1 : Matrix (Fin 2) (Fin 2) ℂ) (a 0) = 1 := by
      simp [conjQuadForm_eq_sum, a, Fin.sum_univ_two]
    have hvv1 : conjQuadForm (v 0 0) (entryConj R) (v 0 0) = 1 := by
      simp [conjQuadForm_eq_sum, entryConj_apply, hR_entry, v, Fin.sum_univ_two]
    have hvv2 : conjQuadForm (v 0 0) (entryConj R) (vdot 0 0) = 0 := by
      simp [conjQuadForm_eq_sum, entryConj_apply, hR_entry, v, vdot, Fin.sum_univ_two]
    have hvv3 : conjQuadForm (vdot 0 0) (entryConj R) (v 0 0) = 0 := by
      simp [conjQuadForm_eq_sum, entryConj_apply, hR_entry, v, vdot, Fin.sum_univ_two]
    have hvv4 : conjQuadForm (vdot 0 0) (entryConj R) (vdot 0 0) = 0 := by
      simp [conjQuadForm_eq_sum, entryConj_apply, hR_entry, vdot, Fin.sum_univ_two]
    rw [haa1, haa2, haa3, haa4, hvv1, hvv2, hvv3, hvv4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [α]
  have hSchur : ∀ l : Fin 3,
      (schurLmi4 (cbfCellFim 1 2 2 1 σRSq α a adot v vdot 0
        (fun n ↦ ∑ k, cbfUserCov bf n k) R) l (t 0 l)).PosSemidef := by
    intro l
    rw [hFim_eq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [schurLmi4_def]
    · simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_three,
        Fin.sum_univ_one, schurLmi4_def, t]
      fin_cases l <;> simp <;>
        nlinarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)),
          sq_nonneg (x (Sum.inl 2)),
          sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
          sq_nonneg (x (Sum.inl 1) + x (Sum.inr 0)),
          sq_nonneg (x (Sum.inl 2) + x (Sum.inr 0))]
  have hP1A : CbfP1ARankOneFeasible 1 1 2 2 1 ch σRSq α a adot v vdot 0
      (cbfUserCov bf) δ P_leak P_t Iintra Iinter (bf.w 0) (t 0) γ := by
    rw [CbfP1ARankOneFeasible_def]
    dsimp only
    rw [hR_sum]
    refine ⟨hSchur, fun n ↦ ?_, ?_, fun k ↦ ?_, fun n hnm ↦ ?_, fun k ↦ ?_⟩
    · obtain rfl : n = 0 := Fin.eq_zero n
      rw [cbfInterCellLeakage_def]
      have hdot : v 0 0 ⬝ᵥ (R *ᵥ star (v 0 0)) = 1 := by
        simp [dotProduct, Matrix.mulVec, hR_entry, v, Fin.sum_univ_two]
      rw [hdot]
      norm_num [P_leak]
    · rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        EuclideanSpace.norm_sq_eq]
      simp [bf, Fin.sum_univ_two]
      norm_num [P_t]
    · have hem : Finset.univ.erase k = ∅ := by
        ext x
        simp [Fin.eq_zero x, Fin.eq_zero k]
      rw [hem, Finset.sum_empty]
    · exact absurd (Fin.eq_zero n) hnm
    · obtain rfl : k = 0 := Fin.eq_zero k
      have hnom : ‖vecTransposeMul (ch.h 0 0 0) (bf.w 0 0)‖ ^ 2 = 1 := by
        rw [vecTransposeMul_def]
        simp [ch, bf, Fin.sum_univ_two]
      rw [hnom]
      norm_num [γ, Iintra, Iinter, ch]
  have hnotP1 : ¬ CbfP1Feasible 1 1 2 2 1 ch σRSq α a adot v vdot δ P_leak P_t bf t γ := by
    intro hP1
    let e : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 0]
    have he_ball : e ∈ cbfCsiBall 2 δ := by
      rw [mem_cbfCsiBall_iff, EuclideanSpace.norm_sq_eq]
      simp [e, δ, Fin.sum_univ_two]
    have hsinr_le := hP1.2.2.1 0 0 e he_ball
    have hsinr_eq : cbfSinr ch bf 0 0 e = 1 / 4 := by
      have hem : Finset.univ.erase (0 : Fin 1) = ∅ := by
        ext x
        simp [Fin.eq_zero x]
      have hnum : ‖vecTransposeMul (ch.h 0 0 0 + e) (bf.w 0 0)‖ ^ 2 = 1 / 4 := by
        rw [vecTransposeMul_def]
        simp [ch, e, bf, Fin.sum_univ_two]
        norm_num
      rw [cbfSinr_def, cbfIntraInterf_def, cbfInterInterf_one_cell, hem, Finset.sum_empty,
        hnum]
      norm_num [ch]
    rw [hsinr_eq] at hsinr_le
    norm_num [γ] at hsinr_le
  exact ⟨hδ, hP1A, hnotP1⟩

/-- Counterexample showing that defining `Q_k = h_k h_kᴴ` rather than `h_k* h_kᵀ` fails to
reproduce `|h_kᵀ w_k|²` (`0 ≠ 4`). -/
theorem erratum_prop3_compQk_ne :
    let h : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
    ‖vecTransposeMul h w‖ ^ 2 = 0 ∧
      Complex.re ((vecMulVec h.ofLp (star h.ofLp) * vecMulVec w.ofLp (star w.ofLp)).trace) = 4 ∧
      ‖vecTransposeMul h w‖ ^ 2 ≠
        Complex.re ((vecMulVec h.ofLp (star h.ofLp) * vecMulVec w.ofLp (star w.ofLp)).trace) := by
  intro h w
  have hlhs : ‖vecTransposeMul h w‖ ^ 2 = 0 := by
    rw [vecTransposeMul_def]
    simp [h, w, Fin.sum_univ_two, Complex.I_mul_I]
  have hrhs :
      Complex.re ((vecMulVec h.ofLp (star h.ofLp) * vecMulVec w.ofLp (star w.ofLp)).trace) = 4 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
      Fin.sum_univ_two]
    simp [h, w]
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-! ### Erratum 4: CoMP BLP Power Sum Index (`K` vs `J * K`) and CoMP SLP Radius (`δ` vs `√J * δ`)
-/

/-- Counterexample showing that summing per-BS transmit power only over `k : Fin K` instead of all
`k : Fin (J * K)` omits transmit power allocated to users in other cells (`0 ≠ 1`). -/
theorem erratum_compBlp_power_index_ne :
    let bf : CompBeamformer 2 1 1 := ⟨![0, WithLp.toLp 2 ![1, 1]]⟩
    (∑ k : Fin 1,
      Complex.re
        ((blockSelect 2 1 0 * compUserCov bf ⟨k.1, by omega⟩ * (blockSelect 2 1 0)ᴴ).trace)) = 0 ∧
    (∑ k : Fin (2 * 1),
      Complex.re
        ((blockSelect 2 1 0 * compUserCov bf k * (blockSelect 2 1 0)ᴴ).trace)) = 1 ∧
    (∑ k : Fin 1,
      Complex.re
        ((blockSelect 2 1 0 * compUserCov bf ⟨k.1, by omega⟩ * (blockSelect 2 1 0)ᴴ).trace)) ≠
    (∑ k : Fin (2 * 1),
      Complex.re
        ((blockSelect 2 1 0 * compUserCov bf k * (blockSelect 2 1 0)ᴴ).trace)) := by
  intro bf
  have hterm0 :
      Complex.re ((blockSelect 2 1 0 * compUserCov bf 0 * (blockSelect 2 1 0)ᴴ).trace) = 0 := by
    simp [compUserCov_def, bf]
  have hterm1 :
      Complex.re ((blockSelect 2 1 0 * compUserCov bf 1 * (blockSelect 2 1 0)ᴴ).trace) = 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockSelect_conjTranspose,
      blockSelect_apply, compUserCov_def, vecMulVec_apply, Pi.star_apply]
    simp [bf, Fin.divNat]
  have hlhs :
      (∑ k : Fin 1,
        Complex.re
          ((blockSelect 2 1 0 * compUserCov bf ⟨k.1, by omega⟩ *
            (blockSelect 2 1 0)ᴴ).trace)) = 0 := by
    rw [Fin.sum_univ_one]
    exact hterm0
  have hrhs :
      (∑ k : Fin (2 * 1),
        Complex.re
          ((blockSelect 2 1 0 * compUserCov bf k * (blockSelect 2 1 0)ᴴ).trace)) = 1 := by
    rw [Fin.sum_univ_two]
    rw [hterm0, hterm1, zero_add]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample showing that a CoMP CSI error vector `e ∈ compCsiBall J Ntx δ` (`‖e‖² ≤ J δ²`)
can exceed the single-cell radius `δ` (`‖e‖ > δ`), invalidating `δ`-scaled robustness bounds. -/
theorem erratum_compSlp_radius_ne :
    let δ : ℝ := 1 / 2
    let e : EuclideanSpace ℂ (Fin (2 * 1)) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    0 < δ ∧ ‖e‖ ^ 2 = 1 / 2 ∧ (2 : ℝ) * δ ^ 2 = 1 / 2 ∧
      e ∈ compCsiBall 2 1 δ ∧ δ < ‖e‖ := by
  intro δ e
  have hδ : 0 < δ := by norm_num [δ]
  have hnormSq : ‖e‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e, Fin.sum_univ_two]
    norm_num
  have hradSq : (2 : ℝ) * δ ^ 2 = 1 / 2 := by
    norm_num [δ]
  have he : e ∈ compCsiBall 2 1 δ := by
    rw [mem_compCsiBall_iff, hnormSq]
    norm_num [δ]
  have hgt : δ < ‖e‖ := by
    have hsq : δ ^ 2 < ‖e‖ ^ 2 := by
      rw [hnormSq]
      norm_num [δ]
    nlinarith [norm_nonneg e]
  exact ⟨hδ, hnormSq, hradSq, he, hgt⟩

/-! ### Erratum 5: Subproblem `(P1.B)` Noise Variance (Eq. (37b)) and `(P2.B)` Threshold (Eq. (44c))
-/

/-- Counterexample showing that using the radar noise variance `σ_R²` instead of the communication
noise variance `σ_C²` in `(P1.B)` Eq. (37b) allows the constraint to hold while violating the
target communication SINR `γ* ≤ cbfSinr`. -/
theorem erratum_p1b_noise_variance_ne :
    let ch : CbfChannel 1 1 1 := ⟨fun _ _ _ ↦ WithLp.toLp 2 ![1], 2⟩
    let bf : CbfBeamformer 1 1 1 := ⟨fun _ _ ↦ WithLp.toLp 2 ![1]⟩
    let Q := vecMulVec (star (ch.h 0 0 0).ofLp) (ch.h 0 0 0).ofLp
    let W := cbfUserCov bf 0 0
    let σRSq : ℝ := 1 / 2
    let γStar : ℝ := 1
    let Iintra : ℝ := 0
    let Iinter : ℝ := 0
    0 < σRSq ∧ 0 < ch.sigmaCSq ∧ 0 < γStar ∧ W.PosSemidef ∧
      γStar * σRSq ≤ Complex.re ((Q * W).trace) - γStar * (Iintra + Iinter) ∧
      Complex.re ((Q * W).trace) - γStar * (Iintra + Iinter) < γStar * ch.sigmaCSq ∧
      cbfSinr ch bf 0 0 0 < γStar := by
  intro ch bf Q W σRSq γStar Iintra Iinter
  have hQ : Complex.re ((Q * W).trace) = 1 := by
    dsimp only [Q, W]
    rw [cbfUserCov_def, ← normSq_vecTransposeMul_eq_trace, vecTransposeMul_def]
    simp [ch, bf]
  have hsinr : cbfSinr ch bf 0 0 0 = 1 / 2 := by
    simp [cbfSinr_def, ch, bf, vecTransposeMul_def, cbfIntraInterf_def]
  refine ⟨by norm_num [σRSq], by norm_num [ch], by norm_num [γStar],
    cbfUserCov_posSemidef bf 0 0, ?_, ?_, ?_⟩
  · rw [hQ]; norm_num [σRSq, γStar, Iintra, Iinter]
  · rw [hQ]; norm_num [ch, γStar, Iintra, Iinter]
  · rw [hsinr]; norm_num [γStar]

/-- Counterexample showing that using the un-starred `γ` instead of `γ*` on the right-hand side
of `(P2.B)` Eq. (44c) allows the constraint to hold while violating `γ* ≤ compSinr`. -/
theorem erratum_p2b_gamma_star_ne :
    let ch : CompChannel 1 1 1 := ⟨fun _ ↦ WithLp.toLp 2 ![1], 2⟩
    let bf : CompBeamformer 1 1 1 := ⟨fun _ ↦ WithLp.toLp 2 ![1]⟩
    let Q := vecMulVec (star (ch.h 0).ofLp) (ch.h 0).ofLp
    let W := compUserCov bf 0
    let γ : ℝ := 1 / 4
    let γStar : ℝ := 1
    let Icomp : ℝ := 0
    0 < ch.sigmaCSq ∧ 0 < γ ∧ γ < γStar ∧ W.PosSemidef ∧
      γ * ch.sigmaCSq ≤ Complex.re ((Q * W).trace) - γStar * Icomp ∧
      Complex.re ((Q * W).trace) - γStar * Icomp < γStar * ch.sigmaCSq ∧
      compSinr ch bf 0 0 < γStar := by
  intro ch bf Q W γ γStar Icomp
  have hQ : Complex.re ((Q * W).trace) = 1 := by
    dsimp only [Q, W]
    rw [compUserCov_def, ← normSq_vecTransposeMul_eq_trace, vecTransposeMul_def]
    simp [ch, bf]
  have hsinr : compSinr ch bf 0 0 = 1 / 2 := by
    simp [compSinr_def, ch, bf, vecTransposeMul_def]
  refine ⟨by norm_num [ch], by norm_num [γ], by norm_num [γ, γStar],
    compUserCov_posSemidef bf 0, ?_, ?_, ?_⟩
  · rw [hQ]; norm_num [ch, γ, γStar, Icomp]
  · rw [hQ]; norm_num [ch, γStar, Icomp]
  · rw [hsinr]; norm_num [γStar]

end Papers.arxiv_2402_18387
