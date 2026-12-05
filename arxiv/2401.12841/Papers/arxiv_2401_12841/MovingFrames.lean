module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metin Gürses, Asli Pekcan, "Moving null
   curves and integrability", arXiv:2401.12841 (v1), https://arxiv.org/abs/2401.12841v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.NullFrenet
public import PaperLib.Analysis.PDE.ZeroCurvature

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving Null Frames and Zero-Curvature Integrability (Sections 2–3)

Formalization of Sections 2 and 3 (lines 63–166) of Gürses and Pekcan, *Moving null curves
and integrability* (`arXiv:2401.12841v1`), under standard Lean axioms.

## Main declarations (all in `namespace Papers.arxiv_2401_12841`)

- `isNullCurveAt_of_isAntiDiagFrame`, `antiDiag_skew_iff_mul_antiDiag_skew`,
  `antiDiag_skew_iff_antiDiag_mul_skew`, `nullFrenetMat_mul_antiDiagMatrix`,
  `hasDerivAt_nullFrenet_row_zero`, `hasDerivAt_nullFrenet_row_one`,
  `hasDerivAt_nullFrenet_row_mid`, `hasDerivAt_nullFrenet_row_last`,
  `erratum_sec2_last_frenet_sign`, `erratum_sec2_nullHelix_counterexample`,
  `movingFrame_skew_and_zeroCurvature`, `darbouxFrame3`, `darbouxLambda3`,
  `hasDerivAt_darbouxFrame3_frenet_iff`, `movingTimeMat`, `movingTimeMat_metric_compat`,
  `antiDiag3_skew_iff_exists_movingTimeMat`, `hasDerivAt_darbouxFrame3_movingTime_iff`,
  `isZeroCurvatureAt_darboux3_iff`, `erratum_sec3_f_integrability_misprint`,
  `exists_movingDarboux3_isZeroCurvature_nonconst`

## Source correspondence

- `Nullcurves-January23-2024.tex`, Sec. 2 (lines 63–116): eqs. (69)–(85), (90)–(104), (109)–(114).
- `Nullcurves-January23-2024.tex`, Sec. 3 (lines 118–166): eqs. (122)–(147), (151)–(153),
  line 155.

## Formalization Notes

- **Erratum #1 (Sec. 2, eq. (104))**: The paper writes `d b_n / ds = τ_{N-2} n` (`+` sign) instead
  of `-(τ (N - 3) • e 1)` (cf. eq. (141) for `N = 3`). Refuted for any `τ (N - 3) ≠ 0` in
  `erratum_sec2_last_frenet_sign` and on the `N = 3` null helix in
  `erratum_sec2_nullHelix_counterexample`.
- **Erratum #2 (Sec. 3, line 155)**: The paper writes `f = D⁻¹(κ h - τ f)` in place of
  `f = D⁻¹(κ h - τ g)` from eq. (153). Refuted in `erratum_sec3_f_integrability_misprint`.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2401_12841

/-! ### 1. General-`N` Null Curves, Skew-Symmetry, and Serret–Frenet Equations (Section 2) -/

section GeneralNullFrenet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A curve `γ` whose tangent `γ'(s)` equals `e s 0` in an `N`-dim anti-diagonal frame (`N ≥ 2`)
is null at `s`. -/
theorem isNullCurveAt_of_isAntiDiagFrame {N : ℕ} (hN : 2 ≤ N)
    {B : V →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ → V} {e : ℝ → Fin N → V} {s : ℝ}
    (hγ : HasDerivAt γ (e s ⟨0, by omega⟩) s)
    (he : PseudoEuclidean.IsAntiDiagFrame B (e s)) :
    PseudoEuclidean.IsNullCurveAt B γ s := by
  refine PseudoEuclidean.IsNullCurveAt.of_hasDerivAt hγ ?_
  rw [he.apply, PseudoEuclidean.antiDiagMatrix_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)

/-- Equivalence between `Λ * g + g * Λᵀ = 0` (eq. (83)) and antisymmetry of `Λ * g` (line 85). -/
theorem antiDiag_skew_iff_mul_antiDiag_skew {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) :
    Λ * PseudoEuclidean.antiDiagMatrix N ℝ + PseudoEuclidean.antiDiagMatrix N ℝ * Λᵀ = 0 ↔
      (Λ * PseudoEuclidean.antiDiagMatrix N ℝ)ᵀ = -(Λ * PseudoEuclidean.antiDiagMatrix N ℝ) := by
  refine ⟨PseudoEuclidean.transpose_mul_antiDiagMatrix_of_skew, fun h ↦ ?_⟩
  rw [Matrix.transpose_mul, PseudoEuclidean.transpose_antiDiagMatrix] at h
  rw [h, add_neg_cancel]

/-- Equivalence between `M * g + g * Mᵀ = 0` and antisymmetry of `g * M` (line 112). -/
theorem antiDiag_skew_iff_antiDiag_mul_skew {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    M * PseudoEuclidean.antiDiagMatrix N ℝ + PseudoEuclidean.antiDiagMatrix N ℝ * Mᵀ = 0 ↔
      (PseudoEuclidean.antiDiagMatrix N ℝ * M)ᵀ = -(PseudoEuclidean.antiDiagMatrix N ℝ * M) := by
  refine ⟨PseudoEuclidean.transpose_antiDiagMatrix_mul_of_skew, fun h ↦ ?_⟩
  rw [Matrix.transpose_mul, PseudoEuclidean.transpose_antiDiagMatrix] at h
  have hconj := congr_arg (fun X ↦ PseudoEuclidean.antiDiagMatrix N ℝ * X *
    PseudoEuclidean.antiDiagMatrix N ℝ) (show PseudoEuclidean.antiDiagMatrix N ℝ * M +
      Mᵀ * PseudoEuclidean.antiDiagMatrix N ℝ = 0 by rw [h, add_neg_cancel])
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc,
    PseudoEuclidean.antiDiagMatrix_mul_self, Matrix.mul_one] at hconj
  rwa [← Matrix.mul_assoc (PseudoEuclidean.antiDiagMatrix N ℝ),
    PseudoEuclidean.antiDiagMatrix_mul_self, Matrix.one_mul] at hconj

/-- Product `nullFrenetMat κ τ * antiDiagMatrix N ℝ = nullFrenetSkewMat κ τ` (eq. (90)). -/
theorem nullFrenetMat_mul_antiDiagMatrix {N : ℕ} (κ : ℝ) (τ : ℕ → ℝ) :
    PseudoEuclidean.nullFrenetMat (N := N) κ τ * PseudoEuclidean.antiDiagMatrix N ℝ =
      PseudoEuclidean.nullFrenetSkewMat κ τ := by
  rw [PseudoEuclidean.nullFrenetMat_def, Matrix.mul_assoc,
    PseudoEuclidean.antiDiagMatrix_mul_self, Matrix.mul_one]

/-- First Serret–Frenet equation (eq. (100)): `e₀' = κ • e_{N - 2}`. -/
theorem hasDerivAt_nullFrenet_row_zero {N : ℕ} (hN : 2 ≤ N) {e : ℝ → Fin N → V}
    {κ : ℝ} {τ : ℕ → ℝ} {s : ℝ} :
    HasDerivAt (fun r ↦ e r ⟨0, by omega⟩)
      (∑ b : Fin N, PseudoEuclidean.nullFrenetMat κ τ ⟨0, by omega⟩ b • e s b) s ↔
      HasDerivAt (fun r ↦ e r ⟨0, by omega⟩) (κ • e s ⟨N - 2, by omega⟩) s := by
  rw [PseudoEuclidean.nullFrenetMat_row_zero hN]

/-- Second Serret–Frenet equation (eq. (101)): `e₁' = τ 0 • e_{N - 3} - κ • e_{N - 1}`. -/
theorem hasDerivAt_nullFrenet_row_one {N : ℕ} (hN : 3 ≤ N) {e : ℝ → Fin N → V}
    {κ : ℝ} {τ : ℕ → ℝ} {s : ℝ} :
    HasDerivAt (fun r ↦ e r ⟨1, by omega⟩)
      (∑ b : Fin N, PseudoEuclidean.nullFrenetMat κ τ ⟨1, by omega⟩ b • e s b) s ↔
      HasDerivAt (fun r ↦ e r ⟨1, by omega⟩)
        (τ 0 • e s ⟨N - 3, by omega⟩ - κ • e s ⟨N - 1, by omega⟩) s := by
  rw [PseudoEuclidean.nullFrenetMat_row_one hN]

/-- Interior Serret–Frenet equation (eqs. (102)–(103), `2 ≤ a`, `a + 2 ≤ N`):
`e_a' = τ (a - 1) • e_{N - a - 2} - τ (a - 2) • e_{N - a}`. -/
theorem hasDerivAt_nullFrenet_row_mid {N a : ℕ} (ha2 : 2 ≤ a) (haN : a + 2 ≤ N)
    {e : ℝ → Fin N → V} {κ : ℝ} {τ : ℕ → ℝ} {s : ℝ} :
    HasDerivAt (fun r ↦ e r ⟨a, by omega⟩)
      (∑ b : Fin N, PseudoEuclidean.nullFrenetMat κ τ ⟨a, by omega⟩ b • e s b) s ↔
      HasDerivAt (fun r ↦ e r ⟨a, by omega⟩)
        (τ (a - 1) • e s ⟨N - a - 2, by omega⟩ - τ (a - 2) • e s ⟨N - a, by omega⟩) s := by
  rw [PseudoEuclidean.nullFrenetMat_row_mid ha2 haN]

/-- Corrected last Serret–Frenet equation (eq. (104)): `e_{N - 1}' = -(τ (N - 3) • e₁)`. -/
theorem hasDerivAt_nullFrenet_row_last {N : ℕ} (hN : 3 ≤ N) {e : ℝ → Fin N → V}
    {κ : ℝ} {τ : ℕ → ℝ} {s : ℝ} :
    HasDerivAt (fun r ↦ e r ⟨N - 1, by omega⟩)
      (∑ b : Fin N, PseudoEuclidean.nullFrenetMat κ τ ⟨N - 1, by omega⟩ b • e s b) s ↔
      HasDerivAt (fun r ↦ e r ⟨N - 1, by omega⟩) (-(τ (N - 3) • e s ⟨1, by omega⟩)) s := by
  rw [PseudoEuclidean.nullFrenetMat_row_last hN]

/-- **Erratum #1 (Section 2, eq. (104))**: Any anti-diagonal frame `e` near `s` (`N ≥ 3`)
satisfying the preceding Serret–Frenet row `N - 2` cannot satisfy `e_{N - 1}' = +(τ (N - 3) • e₁)`
whenever `τ (N - 3) ≠ 0`. -/
theorem erratum_sec2_last_frenet_sign {N : ℕ} (hN : 3 ≤ N)
    {B : V →L[ℝ] V →L[ℝ] ℝ} {e : ℝ → Fin N → V} {κ : ℝ} {τ : ℕ → ℝ} {s : ℝ}
    (hframe : ∀ᶠ r in 𝓝 s, PseudoEuclidean.IsAntiDiagFrame B (e r))
    (hprev : HasDerivAt (fun r ↦ e r ⟨N - 2, by omega⟩)
      (∑ b : Fin N, PseudoEuclidean.nullFrenetMat κ τ ⟨N - 2, by omega⟩ b • e s b) s)
    (hτ : τ (N - 3) ≠ 0) :
    ¬ HasDerivAt (fun r ↦ e r ⟨N - 1, by omega⟩) (τ (N - 3) • e s ⟨1, by omega⟩) s := by
  intro hpos
  have hs := hframe.self_of_nhds
  have hconst : HasDerivAt (fun r ↦ B (e r ⟨N - 1, by omega⟩) (e r ⟨N - 2, by omega⟩)) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [hframe] with r hr; rw [hr.apply, PseudoEuclidean.antiDiagMatrix_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)
  have hzero := (PseudoEuclidean.hasDerivAt_contBilin B hpos hprev).unique hconst
  have hleft : B (τ (N - 3) • e s ⟨1, by omega⟩) (e s ⟨N - 2, by omega⟩) = τ (N - 3) := by
    rw [map_smul, smul_apply, smul_eq_mul, hs.apply, PseudoEuclidean.antiDiagMatrix_apply]
    split_ifs with hsum <;> [exact mul_one _; exact absurd (by dsimp; omega) hsum]
  have hright : B (e s ⟨N - 1, by omega⟩) (∑ b : Fin N,
      PseudoEuclidean.nullFrenetMat κ τ ⟨N - 2, by omega⟩ b • e s b) = τ (N - 3) := by
    rcases eq_or_lt_of_le hN with rfl | hN4
    · rw [PseudoEuclidean.nullFrenetMat_row_one (le_refl 3), map_sub, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, hs.apply, hs.apply, PseudoEuclidean.antiDiagMatrix_apply,
        PseudoEuclidean.antiDiagMatrix_apply]
      norm_num
    · rw [PseudoEuclidean.nullFrenetMat_row_mid (by omega) (by omega), map_sub, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, hs.apply, hs.apply,
        PseudoEuclidean.antiDiagMatrix_apply, PseudoEuclidean.antiDiagMatrix_apply]
      split_ifs with h1 h2
      · exfalso; dsimp at h2; omega
      · rw [show N - 2 - 1 = N - 3 by omega]; ring
      all_goals (exfalso; dsimp at h1; omega)
  rw [hleft, hright] at hzero; exact hτ (by linarith)

/-- Concrete `N = 3` null-helix instantiation of Erratum #1 via
`PseudoEuclidean.exists_nullHelix_antiDiagFrame_frenet`. -/
theorem erratum_sec2_nullHelix_counterexample :
    ∃ (γ : ℝ → Fin 3 → ℝ) (e : ℝ → Fin 3 → Fin 3 → ℝ),
      (∀ s, PseudoEuclidean.IsNullCurveAt (PseudoEuclidean.antiDiagContBilin 3) γ s) ∧
      (∀ s, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3) (e s)) ∧
      (∀ s, Matrix.det (e s) = 1) ∧
      (∀ s, HasDerivAt (fun r ↦ e r ⟨2, by omega⟩) (-((-1 / 2 : ℝ) • e s ⟨1, by omega⟩)) s) ∧
      (∀ s, ¬ HasDerivAt (fun r ↦ e r ⟨2, by omega⟩) ((-1 / 2 : ℝ) • e s ⟨1, by omega⟩) s) := by
  rcases PseudoEuclidean.exists_nullHelix_antiDiagFrame_frenet with ⟨γ, e, hn, hf, hd, hdrv⟩
  exact ⟨γ, e, hn, hf, hd,
    fun s ↦ (hasDerivAt_nullFrenet_row_last (le_refl 3)).mp (hdrv s ⟨2, by omega⟩),
    fun s ↦ erratum_sec2_last_frenet_sign (le_refl 3) (Filter.Eventually.of_forall hf)
      (hdrv s ⟨1, by omega⟩) (by norm_num)⟩

/-- General-`N` moving-frame compatibility (eqs. (109)–(114)): `C^2` evolution of an anti-diagonal
frame along `(s, t)` with `Λ` and `M` forces metric skew-symmetry of `Λ` and `M` (including
`(g * M)ᵀ = -(g * M)`) and `∂_t Λ - ∂_s M = M * Λ - Λ * M`. -/
theorem movingFrame_skew_and_zeroCurvature {N : ℕ}
    {B : V →L[ℝ] V →L[ℝ] ℝ} {e : ℝ → ℝ → Fin N → V}
    {Λ M : ℝ → ℝ → Matrix (Fin N) (Fin N) ℝ} {s t : ℝ}
    (he : ContDiffAt ℝ 2 (Function.uncurry e) (s, t))
    (hframe : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), PseudoEuclidean.IsAntiDiagFrame B (e p.1 p.2))
    (hes : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), ∀ a : Fin N,
      HasDerivAt (fun y ↦ e y p.2 a) (∑ b : Fin N, Λ p.1 p.2 a b • e p.1 p.2 b) p.1)
    (het : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), ∀ a : Fin N,
      HasDerivAt (fun r ↦ e p.1 r a) (∑ b : Fin N, M p.1 p.2 a b • e p.1 p.2 b) p.2) :
    (Λ s t * PseudoEuclidean.antiDiagMatrix N ℝ +
      PseudoEuclidean.antiDiagMatrix N ℝ * (Λ s t)ᵀ = 0) ∧
    ((PseudoEuclidean.antiDiagMatrix N ℝ * M s t)ᵀ =
      -(PseudoEuclidean.antiDiagMatrix N ℝ * M s t)) ∧
    Matrix.IsZeroCurvatureAt Λ M s t ∧
    Matrix.entrywiseDeriv (fun r ↦ Λ s r) t - Matrix.entrywiseDeriv (fun y ↦ M y t) s =
      M s t * Λ s t - Λ s t * M s t := by
  have hΛ_skew := PseudoEuclidean.antiDiagFrame_deriv_skew
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hframe) hes.self_of_nhds
  have hM_skew := PseudoEuclidean.antiDiagFrame_deriv_skew
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hframe) het.self_of_nhds
  have hzc := PseudoEuclidean.isZeroCurvatureAt_of_antiDiagFrame he hframe hes het
  exact ⟨hΛ_skew, PseudoEuclidean.transpose_antiDiagMatrix_mul_of_skew hM_skew, hzc,
    ((PseudoEuclidean.isZeroCurvatureAt_iff_entrywiseDeriv_sub Λ M s t).mp hzc).2.2⟩

end GeneralNullFrenet

/-! ### 2. Three-Dimensional Darboux Frame and Integrability (Section 3) -/

section DarbouxThree

/-- Three-dimensional Darboux frame `(t, n, b)` packaged as `![t, n, b] : Fin 3 → V`. -/
def darbouxFrame3 {V : Type*} (t n b : V) : Fin 3 → V := ![t, n, b]

/-- Definitional unfolding of `darbouxFrame3`. -/
theorem darbouxFrame3_def {V : Type*} (t n b : V) : darbouxFrame3 t n b = ![t, n, b] := by rfl

/-- Zero-th vector (`t`) of `darbouxFrame3 t n b`. -/
@[simp, grind =] theorem darbouxFrame3_apply_zero {V : Type*} (t n b : V) :
    darbouxFrame3 t n b 0 = t := by rfl
/-- First vector (`n`) of `darbouxFrame3 t n b`. -/
@[simp, grind =] theorem darbouxFrame3_apply_one {V : Type*} (t n b : V) :
    darbouxFrame3 t n b 1 = n := by rfl
/-- Second vector (`b`) of `darbouxFrame3 t n b`. -/
@[simp, grind =] theorem darbouxFrame3_apply_two {V : Type*} (t n b : V) :
    darbouxFrame3 t n b 2 = b := by rfl

/-- Componentwise expansion of `IsAntiDiagFrame B (darbouxFrame3 t n b)` for symmetric `B`
(eqs. (122)–(126)). -/
theorem isAntiDiagFrame_darbouxFrame3_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u) (t n b : V) :
    PseudoEuclidean.IsAntiDiagFrame B (darbouxFrame3 t n b) ↔
      B t t = 0 ∧ B t n = 0 ∧ B t b = 1 ∧ B n n = 1 ∧ B n b = 0 ∧ B b b = 0 := by
  constructor
  · intro hf
    have h (i j : Fin 3) := hf.apply i j
    simp only [PseudoEuclidean.antiDiagMatrix_three, Matrix.of_apply] at h
    exact ⟨h 0 0, h 0 1, h 0 2, h 1 1, h 1 2, h 2 2⟩
  · rintro ⟨htt, htn, htb, hnn, hnb, hbb⟩
    rw [PseudoEuclidean.isAntiDiagFrame_iff]; intro i j; rw [PseudoEuclidean.antiDiagMatrix_three]
    fin_cases i <;> fin_cases j <;> simp [htt, htn, htb, hnn, hnb, hbb, hB n t, hB b t, hB b n]

/-- Three-dimensional Darboux Serret–Frenet matrix
`![![0, κ, 0], ![τ, 0, -κ], ![0, -τ, 0]]` (eq. (130)). -/
def darbouxLambda3 (κ τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  PseudoEuclidean.nullFrenetMat (N := 3) κ (fun _ ↦ τ)

/-- Definitional unfolding of `darbouxLambda3`. -/
theorem darbouxLambda3_def (κ τ : ℝ) :
    darbouxLambda3 κ τ = PseudoEuclidean.nullFrenetMat (N := 3) κ (fun _ ↦ τ) := by rfl

/-- Explicit `3 × 3` matrix form of `darbouxLambda3 κ τ` (eq. (130)). -/
theorem darbouxLambda3_eq_matrix (κ τ : ℝ) :
    darbouxLambda3 κ τ = Matrix.of ![![0, κ, 0], ![τ, 0, -κ], ![0, -τ, 0]] :=
  PseudoEuclidean.nullFrenetMat_three κ (fun _ ↦ τ)

/-- `(0, 0)` entry of `darbouxLambda3 κ τ`. -/
@[simp, grind =] theorem darbouxLambda3_zero_zero (κ τ : ℝ) :
    darbouxLambda3 κ τ 0 0 = 0 := by rw [darbouxLambda3_eq_matrix]; simp
/-- `(0, 1)` entry of `darbouxLambda3 κ τ`. -/
@[simp, grind =] theorem darbouxLambda3_zero_one (κ τ : ℝ) :
    darbouxLambda3 κ τ 0 1 = κ := by rw [darbouxLambda3_eq_matrix]; simp
/-- `(0, 2)` entry of `darbouxLambda3 κ τ`. -/
@[simp, grind =] theorem darbouxLambda3_zero_two (κ τ : ℝ) :
    darbouxLambda3 κ τ 0 2 = 0 := by rw [darbouxLambda3_eq_matrix]; simp
/-- `(1, 0)` entry of `darbouxLambda3 κ τ`. -/
@[simp, grind =] theorem darbouxLambda3_one_zero (κ τ : ℝ) :
    darbouxLambda3 κ τ 1 0 = τ := by rw [darbouxLambda3_eq_matrix]; simp
/-- `(1, 1)` entry of `darbouxLambda3 κ τ`. -/
@[simp, grind =] theorem darbouxLambda3_one_one (κ τ : ℝ) :
    darbouxLambda3 κ τ 1 1 = 0 := by rw [darbouxLambda3_eq_matrix]; simp
/-- `(1, 2)` entry of `darbouxLambda3 κ τ`. -/
@[simp, grind =] theorem darbouxLambda3_one_two (κ τ : ℝ) :
    darbouxLambda3 κ τ 1 2 = -κ := by rw [darbouxLambda3_eq_matrix]; simp
/-- `(2, 0)` entry of `darbouxLambda3 κ τ`. -/
@[simp, grind =] theorem darbouxLambda3_two_zero (κ τ : ℝ) :
    darbouxLambda3 κ τ 2 0 = 0 := by rw [darbouxLambda3_eq_matrix]; simp
/-- `(2, 1)` entry of `darbouxLambda3 κ τ`. -/
@[simp, grind =] theorem darbouxLambda3_two_one (κ τ : ℝ) :
    darbouxLambda3 κ τ 2 1 = -τ := by rw [darbouxLambda3_eq_matrix]; simp
/-- `(2, 2)` entry of `darbouxLambda3 κ τ`. -/
@[simp, grind =] theorem darbouxLambda3_two_two (κ τ : ℝ) :
    darbouxLambda3 κ τ 2 2 = 0 := by rw [darbouxLambda3_eq_matrix]; simp

/-- Explicit 3-vector Serret–Frenet equations (139)–(141):
`t_s = κ • n`, `n_s = τ • t - κ • b`, `b_s = -(τ • n)`. -/
theorem hasDerivAt_darbouxFrame3_frenet_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {t n b : ℝ → V} {κ τ s : ℝ} :
    (∀ a : Fin 3, HasDerivAt (fun r ↦ darbouxFrame3 (t r) (n r) (b r) a)
      (∑ c : Fin 3, darbouxLambda3 κ τ a c • darbouxFrame3 (t s) (n s) (b s) c) s) ↔
      HasDerivAt t (κ • n s) s ∧
      HasDerivAt n (τ • t s - κ • b s) s ∧
      HasDerivAt b (-(τ • n s)) s := by
  have hr (a : Fin 3) : ∑ c : Fin 3, darbouxLambda3 κ τ a c • darbouxFrame3 (t s) (n s) (b s) c =
      ![κ • n s, τ • t s - κ • b s, -(τ • n s)] a := by
    fin_cases a <;> simp [Fin.sum_univ_three, sub_eq_add_neg]
  simp only [hr]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨ht, hn, hb⟩ a ↦ by fin_cases a <;> assumption⟩

/-- Time-evolution matrix `M = ![![f, g, 0], ![h, 0, -g], ![0, -h, -f]]` for 3D Darboux moving
frames (eqs. (145)–(147)). -/
def movingTimeMat (f g h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![f, g, 0], ![h, 0, -g], ![0, -h, -f]]

/-- Definitional unfolding of `movingTimeMat`. -/
theorem movingTimeMat_def (f g h : ℝ) :
    movingTimeMat f g h = Matrix.of ![![f, g, 0], ![h, 0, -g], ![0, -h, -f]] := by rfl

/-- `(0, 0)` entry of `movingTimeMat f g h`. -/
@[simp, grind =] theorem movingTimeMat_zero_zero (f g h : ℝ) :
    movingTimeMat f g h 0 0 = f := by rfl
/-- `(0, 1)` entry of `movingTimeMat f g h`. -/
@[simp, grind =] theorem movingTimeMat_zero_one (f g h : ℝ) :
    movingTimeMat f g h 0 1 = g := by rfl
/-- `(0, 2)` entry of `movingTimeMat f g h`. -/
@[simp, grind =] theorem movingTimeMat_zero_two (f g h : ℝ) :
    movingTimeMat f g h 0 2 = 0 := by rfl
/-- `(1, 0)` entry of `movingTimeMat f g h`. -/
@[simp, grind =] theorem movingTimeMat_one_zero (f g h : ℝ) :
    movingTimeMat f g h 1 0 = h := by rfl
/-- `(1, 1)` entry of `movingTimeMat f g h`. -/
@[simp, grind =] theorem movingTimeMat_one_one (f g h : ℝ) :
    movingTimeMat f g h 1 1 = 0 := by rfl
/-- `(1, 2)` entry of `movingTimeMat f g h`. -/
@[simp, grind =] theorem movingTimeMat_one_two (f g h : ℝ) :
    movingTimeMat f g h 1 2 = -g := by rfl
/-- `(2, 0)` entry of `movingTimeMat f g h`. -/
@[simp, grind =] theorem movingTimeMat_two_zero (f g h : ℝ) :
    movingTimeMat f g h 2 0 = 0 := by rfl
/-- `(2, 1)` entry of `movingTimeMat f g h`. -/
@[simp, grind =] theorem movingTimeMat_two_one (f g h : ℝ) :
    movingTimeMat f g h 2 1 = -h := by rfl
/-- `(2, 2)` entry of `movingTimeMat f g h`. -/
@[simp, grind =] theorem movingTimeMat_two_two (f g h : ℝ) :
    movingTimeMat f g h 2 2 = -f := by rfl

/-- Injectivity of `movingTimeMat`: parameters `(f, g, h)` are uniquely determined. -/
theorem movingTimeMat_inj {f g h f' g' h' : ℝ} :
    movingTimeMat f g h = movingTimeMat f' g' h' ↔ f = f' ∧ g = g' ∧ h = h' :=
  ⟨fun hM ↦ ⟨by simpa using congrFun (congrFun hM 0) 0,
      by simpa using congrFun (congrFun hM 0) 1,
      by simpa using congrFun (congrFun hM 1) 0⟩, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩

/-- Metric compatibility `M * g₃ + g₃ * Mᵀ = 0` for `movingTimeMat f g h`. -/
theorem movingTimeMat_metric_compat (f g h : ℝ) :
    movingTimeMat f g h * PseudoEuclidean.antiDiagMatrix 3 ℝ +
      PseudoEuclidean.antiDiagMatrix 3 ℝ * (movingTimeMat f g h)ᵀ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Canonical uniqueness characterization: `M` is `g₃`-skew-symmetric iff
`M = movingTimeMat (M 0 0) (M 0 1) (M 1 0)`. -/
theorem antiDiag3_skew_iff_eq_movingTimeMat (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M * PseudoEuclidean.antiDiagMatrix 3 ℝ + PseudoEuclidean.antiDiagMatrix 3 ℝ * Mᵀ = 0 ↔
      M = movingTimeMat (M 0 0) (M 0 1) (M 1 0) := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ hM ▸ movingTimeMat_metric_compat _ _ _⟩
  have entry (i j : Fin 3) : (M * PseudoEuclidean.antiDiagMatrix 3 ℝ +
      PseudoEuclidean.antiDiagMatrix 3 ℝ * Mᵀ) i j = 0 := by rw [hM, Matrix.zero_apply]
  have h00 := entry 0 0; have h01 := entry 0 1; have h02 := entry 0 2
  have h11 := entry 1 1; have h12 := entry 1 2; have h22 := entry 2 2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    PseudoEuclidean.antiDiagMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    at h00 h01 h02 h11 h12 h22
  norm_num at h00 h01 h02 h11 h12 h22
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Characterization of `3 × 3` anti-diagonal skew-symmetry: `M * g₃ + g₃ * Mᵀ = 0` holds iff
`∃ f g h, M = movingTimeMat f g h` (with unique `f = M 0 0`, `g = M 0 1`, `h = M 1 0`). -/
theorem antiDiag3_skew_iff_exists_movingTimeMat (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M * PseudoEuclidean.antiDiagMatrix 3 ℝ + PseudoEuclidean.antiDiagMatrix 3 ℝ * Mᵀ = 0 ↔
      ∃ f g h : ℝ, M = movingTimeMat f g h :=
  ⟨fun hM ↦ ⟨M 0 0, M 0 1, M 1 0, (antiDiag3_skew_iff_eq_movingTimeMat M).mp hM⟩,
   fun ⟨f, g, h, hM⟩ ↦ hM ▸ movingTimeMat_metric_compat f g h⟩

/-- Explicit 3-vector `t`-evolution equations (145)–(147):
`t_t = f • t + g • n`, `n_t = h • t - g • b`, `b_t = -(h • n) - f • b`. -/
theorem hasDerivAt_darbouxFrame3_movingTime_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {t n b : ℝ → V} {f g h r : ℝ} :
    (∀ a : Fin 3, HasDerivAt (fun u ↦ darbouxFrame3 (t u) (n u) (b u) a)
      (∑ c : Fin 3, movingTimeMat f g h a c • darbouxFrame3 (t r) (n r) (b r) c) r) ↔
      HasDerivAt t (f • t r + g • n r) r ∧
      HasDerivAt n (h • t r - g • b r) r ∧
      HasDerivAt b (-(h • n r) - f • b r) r := by
  have hr (a : Fin 3) : ∑ c : Fin 3, movingTimeMat f g h a c • darbouxFrame3 (t r) (n r) (b r) c =
      ![f • t r + g • n r, h • t r - g • b r, -(h • n r) - f • b r] a := by
    fin_cases a <;> simp [Fin.sum_univ_three, sub_eq_add_neg]
  simp only [hr]
  exact ⟨fun hm ↦ ⟨hm 0, hm 1, hm 2⟩, fun ⟨ht, hn, hb⟩ a ↦ by fin_cases a <;> assumption⟩

/-- **3D Darboux zero-curvature equivalence (eqs. (151)–(153))**: under differentiability of
`κ(s, ·), τ(s, ·), f(·, t), g(·, t), h(·, t)`, `Matrix.IsZeroCurvatureAt` for
`(darbouxLambda3, movingTimeMat)` holds iff `κ_t = g_s + κ f`, `τ_t = h_s - τ f`, and
`f_s = κ h - τ g`. -/
theorem isZeroCurvatureAt_darboux3_iff {κ τ f g h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hκ : DifferentiableAt ℝ (fun r ↦ κ s r) t)
    (hτ : DifferentiableAt ℝ (fun r ↦ τ s r) t)
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) s)
    (hg : DifferentiableAt ℝ (fun y ↦ g y t) s)
    (hh : DifferentiableAt ℝ (fun y ↦ h y t) s) :
    Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t ↔
      deriv (fun r ↦ κ s r) t = deriv (fun y ↦ g y t) s + κ s t * f s t ∧
      deriv (fun r ↦ τ s r) t = deriv (fun y ↦ h y t) s - τ s t * f s t ∧
      deriv (fun y ↦ f y t) s = κ s t * h s t - τ s t * g s t := by
  have hΛ_diff (i j : Fin 3) :
      DifferentiableAt ℝ (fun r ↦ darbouxLambda3 (κ s r) (τ s r) i j) t := by
    fin_cases i <;> fin_cases j <;> simp [hκ, hτ]
  have hM_diff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ movingTimeMat (f y t) (g y t) (h y t) i j) s := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hf, hg, hh]
  rw [PseudoEuclidean.isZeroCurvatureAt_iff_entrywiseDeriv_sub]
  simp only [hΛ_diff, hM_diff, forall_const, true_and]
  refine ⟨fun heq ↦ ?_, fun ⟨hk, ht, hf_eq⟩ ↦ ?_⟩
  · have h00 := congrFun (congrFun heq 0) 0; have h01 := congrFun (congrFun heq 0) 1
    have h10 := congrFun (congrFun heq 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h00 h01 h10
    exact ⟨by linarith, by linarith, by linarith⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

/-- **Erratum #2 (Section 3, line 155)**: With `κ = 1, τ = 1, f = 0, g = 1, h = 1`, the
zero-curvature equations (151)–(153) hold (so `f_s = κ h - τ g`), whereas the misprinted formula
`f_s = κ h - τ f` of line 155 fails (`0 ≠ 1`). -/
theorem erratum_sec3_f_integrability_misprint (s t : ℝ) :
    let κ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let τ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t ∧
      deriv (fun y ↦ f y t) s = κ s t * h s t - τ s t * g s t ∧
      deriv (fun y ↦ f y t) s ≠ κ s t * h s t - τ s t * f s t := by
  intro κ τ f g h
  refine ⟨?_, by simp [κ, τ, f, g, h], by simp [κ, τ, f, h]⟩
  rw [isZeroCurvatureAt_darboux3_iff (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)]
  simp [κ, τ, f, g, h]

/-- Non-vacuity witness for Sections 2–3: an explicit smooth `(s, t)`-dependent moving null
curve `x(s, t)` and positively oriented Darboux frame `darbouxFrame3 tVec nVec bVec` in `M_3`
with non-constant `κ, τ, f, g, h` solving (139)–(141), (145)–(147), and
`Matrix.IsZeroCurvatureAt` / (151)–(153) simultaneously at every `(s, t) ∈ ℝ²`. -/
theorem exists_movingDarboux3_isZeroCurvature_nonconst :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (κ τ f g h : ℝ → ℝ → ℝ),
      (∀ s t, HasDerivAt (fun y ↦ x y t) (tVec s t) s) ∧
      (∀ s t, PseudoEuclidean.IsNullCurveAt (PseudoEuclidean.antiDiagContBilin 3)
        (fun y ↦ x y t) s) ∧
      (∀ s t, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
        (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t))) ∧
      (∀ s t, Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1) ∧
      (∀ s t, HasDerivAt (fun y ↦ tVec y t) (κ s t • nVec s t) s ∧
        HasDerivAt (fun y ↦ nVec y t) (τ s t • tVec s t - κ s t • bVec s t) s ∧
        HasDerivAt (fun y ↦ bVec y t) (-(τ s t • nVec s t)) s) ∧
      (∀ s t, HasDerivAt (fun r ↦ tVec s r) (f s t • tVec s t + g s t • nVec s t) t ∧
        HasDerivAt (fun r ↦ nVec s r) (h s t • tVec s t - g s t • bVec s t) t ∧
        HasDerivAt (fun r ↦ bVec s r) (-(h s t • nVec s t) - f s t • bVec s t) t) ∧
      (∀ s t, Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
        (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t) ∧
      (κ 0 0 ≠ κ 1 0 ∧ κ 1 0 ≠ κ 1 1) ∧ (τ 0 0 ≠ τ 1 0 ∧ τ 0 0 ≠ τ 0 1) ∧
      (f 0 1 ≠ f 1 1 ∧ f 0 0 ≠ f 0 1 ∧ deriv (fun y ↦ f y 1) 0 ≠ 0) ∧
      (g 0 0 ≠ g 1 0 ∧ g 1 0 ≠ g 1 1) ∧ (h 0 0 ≠ h 1 0 ∧ h 0 0 ≠ h 0 1) := by
  let w : ℝ → ℝ := fun r ↦ r ^ 2 + 1
  let lp : ℝ → ℝ → ℝ := fun y r ↦ Real.exp (y * w r)
  let x : ℝ → ℝ → Fin 3 → ℝ := fun y r ↦ ![lp y r / w r, lp y r / w r * (y + r - 1 / w r),
    lp y r / w r * (-(y + r) ^ 2 / 2 + (y + r) / w r - 1 / w r ^ 2)]
  let tVec : ℝ → ℝ → Fin 3 → ℝ := fun y r ↦
    ![lp y r, lp y r * (y + r), lp y r * (-(y + r) ^ 2 / 2)]
  let nVec : ℝ → ℝ → Fin 3 → ℝ := fun y r ↦
    ![w r, 1 + w r * (y + r), -(y + r) - w r * (y + r) ^ 2 / 2]
  let bVec : ℝ → ℝ → Fin 3 → ℝ := fun y r ↦
    ![(lp y r)⁻¹ * (-(w r ^ 2 / 2)), (lp y r)⁻¹ * (-w r - w r ^ 2 / 2 * (y + r)),
      (lp y r)⁻¹ * (1 + w r * (y + r) + w r ^ 2 / 4 * (y + r) ^ 2)]
  let κ : ℝ → ℝ → ℝ := lp
  let τ : ℝ → ℝ → ℝ := fun y r ↦ -(w r ^ 2 / 2) * (lp y r)⁻¹
  let f : ℝ → ℝ → ℝ := fun y r ↦ 2 * y * r - w r
  let g : ℝ → ℝ → ℝ := lp
  let h : ℝ → ℝ → ℝ := fun y r ↦ (2 * r - w r ^ 2 / 2) * (lp y r)⁻¹
  have hw_ne : ∀ r, w r ≠ 0 := fun r ↦ by dsimp [w]; positivity
  have hlp_ne : ∀ y r, lp y r ≠ 0 := fun y r ↦ Real.exp_ne_zero _
  have hlp_s : ∀ y r, HasDerivAt (fun z ↦ lp z r) (w r * lp y r) y := fun y r ↦ by
    simpa [lp, mul_comm] using ((hasDerivAt_id y).mul_const (w r)).exp
  have hwt (r : ℝ) : HasDerivAt w (2 * r) r := by simpa [w] using (hasDerivAt_pow 2 r).add_const 1
  have hlp_t : ∀ y r, HasDerivAt (fun q ↦ lp y q) (2 * y * r * lp y r) r := fun y r ↦ by
    simpa [lp, mul_comm, mul_assoc, mul_left_comm] using ((hwt r).const_mul y).exp
  have hli_s : ∀ y r, HasDerivAt (fun z ↦ (lp z r)⁻¹) (-(w r * (lp y r)⁻¹)) y := fun y r ↦
    ((hlp_s y r).inv (hlp_ne y r)).congr_deriv (by have := hlp_ne y r; field_simp)
  have hli_t : ∀ y r, HasDerivAt (fun q ↦ (lp y q)⁻¹) (-(2 * y * r * (lp y r)⁻¹)) r :=
    fun y r ↦ ((hlp_t y r).inv (hlp_ne y r)).congr_deriv (by have := hlp_ne y r; field_simp)
  have hs_lin (s t : ℝ) : HasDerivAt (· + t) 1 s := by simpa using (hasDerivAt_id s).add_const t
  have ht_lin (s t : ℝ) : HasDerivAt (s + ·) 1 t := by simpa using (hasDerivAt_id t).const_add s
  have hx_deriv : ∀ s t, HasDerivAt (fun y ↦ x y t) (tVec s t) s := fun s t ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact ((hlp_s s t).div_const (w t)).congr_deriv (by dsimp [tVec]; field_simp [hw_ne t])
    · exact (((hlp_s s t).div_const (w t)).fun_mul ((hs_lin s t).sub_const
        (1 / w t))).congr_deriv (by dsimp [tVec]; field_simp [hw_ne t]; ring)
    · exact (((hlp_s s t).div_const (w t)).fun_mul (((((hs_lin s t).fun_pow 2).fun_neg.div_const
        2).fun_add ((hs_lin s t).div_const (w t))).sub_const (1 / w t ^ 2))).congr_deriv
        (by dsimp [tVec]; field_simp [hw_ne t]; ring)
  refine ⟨x, tVec, nVec, bVec, κ, τ, f, g, h, hx_deriv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t; refine PseudoEuclidean.IsNullCurveAt.of_hasDerivAt (hx_deriv s t) ?_
    rw [← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three]
    dsimp [tVec]; ring
  · intro s t; rw [PseudoEuclidean.isAntiDiagFrame_iff]; intro i j
    rw [← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three,
      PseudoEuclidean.antiDiagMatrix_three]
    have hne := hlp_ne s t
    fin_cases i <;> fin_cases j <;> simp [tVec, nVec, bVec] <;> field_simp [hne] <;> ring
  · intro s t; rw [Matrix.det_fin_three (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t))]
    have hne := hlp_ne s t; simp [tVec, nVec, bVec]; field_simp [hne]; ring
  · intro s t; have hne := hlp_ne s t
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_,
      hasDerivAt_pi.mpr fun i ↦ ?_⟩ <;> fin_cases i
    · exact (hlp_s s t).congr_deriv (by dsimp [κ, tVec, nVec]; ring)
    · exact ((hlp_s s t).fun_mul (hs_lin s t)).congr_deriv (by dsimp [κ, tVec, nVec]; ring)
    · exact ((hlp_s s t).fun_mul (((hs_lin s t).fun_pow 2).fun_neg.div_const 2)).congr_deriv
        (by dsimp [κ, tVec, nVec]; ring)
    · exact (hasDerivAt_const s (w t)).congr_deriv
        (by dsimp [κ, τ, tVec, bVec]; field_simp [hne]; ring)
    · exact (((hs_lin s t).const_mul (w t)).const_add 1).congr_deriv
        (by dsimp [κ, τ, tVec, bVec]; field_simp [hne]; ring)
    · exact ((hs_lin s t).fun_neg.fun_sub ((((hs_lin s t).fun_pow 2).const_mul
        (w t)).div_const 2)).congr_deriv (by dsimp [κ, τ, tVec, bVec]; field_simp [hne]; ring)
    · exact ((hli_s s t).mul_const (-(w t ^ 2 / 2))).congr_deriv (by dsimp [τ, nVec]; ring)
    · exact ((hli_s s t).fun_mul ((hasDerivAt_const s (-w t)).fun_sub
        ((hs_lin s t).const_mul (w t ^ 2 / 2)))).congr_deriv (by dsimp [τ, nVec]; ring)
    · exact ((hli_s s t).fun_mul (((hasDerivAt_const s (1 : ℝ)).fun_add
        ((hs_lin s t).const_mul (w t))).fun_add
        (((hs_lin s t).fun_pow 2).const_mul (w t ^ 2 / 4)))).congr_deriv
        (by dsimp [τ, nVec]; ring)
  · intro s t; have hne := hlp_ne s t
    have hw2 : HasDerivAt (fun q ↦ w q ^ 2 / 2) (2 * t * w t) t :=
      (((hwt t).fun_pow 2).div_const 2).congr_deriv (by ring)
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_,
      hasDerivAt_pi.mpr fun i ↦ ?_⟩ <;> fin_cases i
    · exact (hlp_t s t).congr_deriv (by dsimp [f, g, tVec, nVec]; ring)
    · exact ((hlp_t s t).fun_mul (ht_lin s t)).congr_deriv (by dsimp [f, g, tVec, nVec]; ring)
    · exact ((hlp_t s t).fun_mul (((ht_lin s t).fun_pow 2).fun_neg.div_const 2)).congr_deriv
        (by dsimp [f, g, tVec, nVec]; ring)
    · exact (hwt t).congr_deriv (by dsimp [g, h, tVec, bVec]; field_simp [hne]; ring)
    · exact (((hwt t).fun_mul (ht_lin s t)).const_add 1).congr_deriv
        (by dsimp [g, h, tVec, bVec]; field_simp [hne]; ring)
    · exact ((ht_lin s t).fun_neg.fun_sub (((hwt t).fun_mul
        ((ht_lin s t).fun_pow 2)).div_const 2)).congr_deriv
        (by dsimp [g, h, tVec, bVec]; field_simp [hne]; ring)
    · exact ((hli_t s t).fun_mul hw2.fun_neg).congr_deriv (by dsimp [f, h, nVec, bVec]; ring)
    · exact ((hli_t s t).fun_mul ((hwt t).fun_neg.fun_sub
        (hw2.fun_mul (ht_lin s t)))).congr_deriv (by dsimp [f, h, nVec, bVec]; ring)
    · exact ((hli_t s t).fun_mul (((hasDerivAt_const t (1 : ℝ)).fun_add
        ((hwt t).fun_mul (ht_lin s t))).fun_add
        ((((hwt t).fun_pow 2).div_const 4).fun_mul ((ht_lin s t).fun_pow 2)))).congr_deriv
        (by dsimp [f, h, nVec, bVec]; ring)
  · intro s t; have hne := hlp_ne s t
    have hτt : HasDerivAt (fun q ↦ τ s q)
        ((-(2 * t * w t) + w t ^ 2 * s * t) * (lp s t)⁻¹) t :=
      (((((hwt t).fun_pow 2).div_const 2).fun_neg).fun_mul (hli_t s t)).congr_deriv (by ring)
    have hfs : HasDerivAt (fun y ↦ f y t) (2 * t) s := by
      simpa [f] using (((hasDerivAt_id s).const_mul 2).mul_const t).sub_const (w t)
    have hhs : HasDerivAt (fun y ↦ h y t) ((2 * t - w t ^ 2 / 2) * -(w t * (lp s t)⁻¹)) s :=
      (hli_s s t).const_mul (2 * t - w t ^ 2 / 2)
    rw [isZeroCurvatureAt_darboux3_iff (hlp_t s t).differentiableAt hτt.differentiableAt
      hfs.differentiableAt (hlp_s s t).differentiableAt hhs.differentiableAt,
      (hlp_t s t).deriv, hτt.deriv, hfs.deriv, (hlp_s s t).deriv, hhs.deriv]
    refine ⟨by dsimp [κ, f]; ring, by dsimp [τ, f]; ring, ?_⟩
    dsimp [κ, τ, g, h]; field_simp [hne]; ring
  · have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    refine ⟨⟨by simp [κ, lp, w]; linarith, by simp [κ, lp, w]⟩,
      ⟨by simp [τ, lp, w], by simp [τ, lp, w]; norm_num⟩,
      ⟨by simp [f, w]; norm_num, by simp [f, w], ?_⟩,
      ⟨by simp [g, lp, w]; linarith, by simp [g, lp, w]⟩,
      ⟨by simp [h, lp, w], by simp [h, lp, w]; norm_num⟩⟩
    have hfd : HasDerivAt (fun y ↦ f y 1) 2 0 := by
      simpa [f] using (((hasDerivAt_id 0).const_mul 2).mul_const (1 : ℝ)).sub_const (w 1)
    rw [hfd.deriv]; norm_num

end DarbouxThree

end Papers.arxiv_2401_12841
