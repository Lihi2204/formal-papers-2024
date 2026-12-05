module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Martinić Bilać, Stjepan Meljanac,
   Salvatore Mignemi, "Generalized Triply Special Relativity models and their classical limit",
   arXiv:2407.10616 (v1), https://arxiv.org/abs/2407.10616v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10616.PhaseSpacePoisson
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Papers.arxiv_2407_10616.MasterPDEs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Perturbative Series and Exact `f = 1` Solutions of the Classical TSR Master PDEs

Formalization of the perturbative and nonlinear solutions of the generalized TSR master PDEs in
`main.tex` (`arXiv:2407.10616v1`), Section 4 (lines 479--566),
under standard Lean axioms:

1. Second-order vanishing predicates (`IsOrderGe2AtZero`, `IsOrderGe3AtZero`) and pertinent-order
   satisfaction (`IsPertinentOrderTSR`) of `\eqref{e-1}`--`\eqref{e-7}` for `φ₁ = φ₂ = 1`.
2. 6-parameter second-order self-dual polynomial family (`selfDualF`, `selfDualG`,
   `selfDualFTilde`, `selfDualGTilde`), completeness (`selfDual_quadPoly_iff`), uniqueness
   (`selfDual_params_unique`), specialization `a = b = t = r = w = 0, s = 1`, and commuting
   match (`meljanacCommuting_eq_ansatz`).
3. Exact `f = 1` solution `g = (z - √(1 - 2v - z²)) / 2` (`exactF1G`,
   `exactF1G_satisfies_tsrPde1`, `exactF1G_ansatzX_poisson`), second-order Taylor match (`g2F1`),
   and equivalence with the 8-equation system `\eqref{c-1}`--`\eqref{c-8}` (`f1_expansion_pde_iff`,
   `f1_special_solution`).

## Formalization Notes

1. In lines 495 & 503 of `main.tex`, the `u v` coefficient of `g` and `g̃` is printed as `+6 a b`
   instead of `+3 a b` (`selfDualGPaper_fails_pde7`).
2. In `\eqref{c-7}`--`\eqref{c-8}` (line 556), constant terms `∓1/2` are omitted, shifting the
   special solution `(a₅, a₆, a₉)` from `(1/2, 3/2, -1)` to `(1, 2, -2)`
   (`f1_paper_solution_fails_pde5_pde7`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10616

open scoped ContDiff Topology

/-! ### Partial-Derivative Calculus on `(u, v, z)` and Taylor Order Predicates -/

private def lin3 (a b c : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
  b • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
  c • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
private lemma lin3_apply (a b c : ℝ) (ξ : ℝ × ℝ × ℝ) :
    lin3 a b c ξ = a * ξ.1 + b * ξ.2.1 + c * ξ.2.2 := by simp [lin3, smul_eq_mul]
private lemma lin3_zero : (lin3 0 0 0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) = 0 :=
  DFunLike.ext _ _ fun _ ↦ by simp [lin3_apply]
private lemma hasFDerivAt_lin3 {F : ℝ × ℝ × ℝ → ℝ} {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {q}
    (hF : HasFDerivAt F L q) {a b c : ℝ} (hL : ∀ ξ, L ξ = a * ξ.1 + b * ξ.2.1 + c * ξ.2.2) :
    HasFDerivAt F (lin3 a b c) q :=
  (show L = lin3 a b c from DFunLike.ext _ _ fun ξ ↦ (hL ξ).trans (lin3_apply a b c ξ).symm) ▸ hF
private lemma hd_diff {F : ℝ × ℝ × ℝ → ℝ} {q} (hF : DifferentiableAt ℝ F q) :
    HasFDerivAt F (lin3 (du F q) (dv F q) (dz F q)) q :=
  hasFDerivAt_lin3 hF.hasFDerivAt fun ξ ↦ by
    have hξ : ξ = ξ.1 • (1, 0, 0) + ξ.2.1 • (0, 1, 0) + ξ.2.2 • (0, 0, 1) := by ext <;> simp
    conv_lhs => rw [hξ, map_add, map_add, map_smul, map_smul, map_smul]
    rw [du_def, dv_def, dz_def]; simp [smul_eq_mul]; ring
private lemma du_of_lin3 {F : ℝ × ℝ × ℝ → ℝ} {a b c : ℝ} {q} (h : HasFDerivAt F (lin3 a b c) q) :
    du F q = a := by rw [du_def, h.fderiv, lin3_apply]; ring
private lemma dv_of_lin3 {F : ℝ × ℝ × ℝ → ℝ} {a b c : ℝ} {q} (h : HasFDerivAt F (lin3 a b c) q) :
    dv F q = b := by rw [dv_def, h.fderiv, lin3_apply]; ring
private lemma dz_of_lin3 {F : ℝ × ℝ × ℝ → ℝ} {a b c : ℝ} {q} (h : HasFDerivAt F (lin3 a b c) q) :
    dz F q = c := by rw [dz_def, h.fderiv, lin3_apply]; ring
private lemma d_const (c : ℝ) (q) : HasFDerivAt (fun _ : ℝ × ℝ × ℝ ↦ c) (lin3 0 0 0) q :=
  lin3_zero ▸ hasFDerivAt_const c q
private lemma d_u (q) : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1) (lin3 1 0 0) q :=
  hasFDerivAt_lin3 hasFDerivAt_fst fun _ ↦ by simp
private lemma d_v (q) : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (lin3 0 1 0) q :=
  hasFDerivAt_lin3 (hasFDerivAt_fst.comp q hasFDerivAt_snd) fun _ ↦ by simp
private lemma d_z (q) : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (lin3 0 0 1) q :=
  hasFDerivAt_lin3 (hasFDerivAt_snd.comp q hasFDerivAt_snd) fun _ ↦ by simp
private lemma d_add {F G : ℝ × ℝ × ℝ → ℝ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} {q}
    (hF : HasFDerivAt F (lin3 a₁ b₁ c₁) q) (hG : HasFDerivAt G (lin3 a₂ b₂ c₂) q) :
    HasFDerivAt (fun p ↦ F p + G p) (lin3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂)) q :=
  hasFDerivAt_lin3 (hF.add hG) fun _ ↦ by simp [lin3_apply]; ring
private lemma d_sub {F G : ℝ × ℝ × ℝ → ℝ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} {q}
    (hF : HasFDerivAt F (lin3 a₁ b₁ c₁) q) (hG : HasFDerivAt G (lin3 a₂ b₂ c₂) q) :
    HasFDerivAt (fun p ↦ F p - G p) (lin3 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂)) q :=
  hasFDerivAt_lin3 (hF.sub hG) fun _ ↦ by simp [lin3_apply]; ring
private lemma d_cmul (k : ℝ) {F : ℝ × ℝ × ℝ → ℝ} {a b c : ℝ} {q}
    (hF : HasFDerivAt F (lin3 a b c) q) :
    HasFDerivAt (fun p ↦ k * F p) (lin3 (k * a) (k * b) (k * c)) q :=
  hasFDerivAt_lin3 (hF.const_mul k) fun _ ↦ by simp [lin3_apply]; ring
private lemma d_mul {F G : ℝ × ℝ × ℝ → ℝ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} {q}
    (hF : HasFDerivAt F (lin3 a₁ b₁ c₁) q) (hG : HasFDerivAt G (lin3 a₂ b₂ c₂) q) :
    HasFDerivAt (fun p ↦ F p * G p) (lin3 (a₁ * G q + F q * a₂)
      (b₁ * G q + F q * b₂) (c₁ * G q + F q * c₂)) q :=
  hasFDerivAt_lin3 (hF.mul hG) fun _ ↦ by simp [lin3_apply, smul_eq_mul]; ring
private lemma d_sq {F : ℝ × ℝ × ℝ → ℝ} {a b c : ℝ} {q} (hF : HasFDerivAt F (lin3 a b c) q) :
    HasFDerivAt (fun p ↦ F p ^ 2) (lin3 (2 * F q * a) (2 * F q * b) (2 * F q * c)) q :=
  hasFDerivAt_lin3 ((funext fun p ↦ sq (F p)) ▸ d_mul hF hF) fun _ ↦ by simp [lin3_apply]; ring
private lemma d_sqrt {F : ℝ × ℝ × ℝ → ℝ} {a b c : ℝ} {q} (hF : HasFDerivAt F (lin3 a b c) q)
    (hpos : 0 < F q) : HasFDerivAt (fun p ↦ Real.sqrt (F p)) (lin3 (a / (2 * Real.sqrt (F q)))
      (b / (2 * Real.sqrt (F q))) (c / (2 * Real.sqrt (F q)))) q :=
  hasFDerivAt_lin3 ((Real.hasDerivAt_sqrt hpos.ne').hasFDerivAt.comp q hF) fun _ ↦ by
    simp [lin3_apply]; ring
private lemma hasFDerivAt_zero_iff_partials {R : ℝ × ℝ × ℝ → ℝ} (hR : DifferentiableAt ℝ R 0) :
    HasFDerivAt R (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 ↔ du R 0 = 0 ∧ dv R 0 = 0 ∧ dz R 0 = 0 := by
  refine ⟨fun h ↦ by rw [du_def, dv_def, dz_def, h.fderiv]; simp, fun h ↦ ?_⟩
  have h1 := (hd_diff hR).fderiv
  exact lin3_zero ▸ hasFDerivAt_lin3 hR.hasFDerivAt fun ξ ↦ by simp [h1, lin3_apply, h]
private lemma d_congr3 {F G : ℝ × ℝ × ℝ → ℝ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} {q}
    (hF : HasFDerivAt F (lin3 a₁ b₁ c₁) q) (hFG : ∀ p, G p = F p) (ha : a₂ = a₁) (hb : b₂ = b₁)
    (hc : c₂ = c₁) : HasFDerivAt G (lin3 a₂ b₂ c₂) q := by rw [funext hFG, ha, hb, hc]; exact hF
private lemma contDiff_dir {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ ⊤ F) (v : ℝ × ℝ × ℝ) :
    ContDiff ℝ ⊤ (fun q ↦ fderiv ℝ F q v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hF.fderiv_right le_top)
private lemma tsrPde1LHS_eq (f g q) : tsrPde1LHS f g q =
    -2 * f q * du f q - 2 * g q * dv g q + invBracket0 f g q + f q * dz g q + g q * dz f q := rfl
private lemma tsrPde1_iff (f g q) : tsrPde1 f g q ↔ tsrPde1LHS f g q = 1 := Iff.rfl
private lemma tsrPde2LHS_eq (fT gT q) : tsrPde2LHS fT gT q = -2 * fT q * dv fT q -
    2 * gT q * du gT q - invBracket0 fT gT q + fT q * dz gT q + gT q * dz fT q := rfl
private lemma tsrPde5LHS_eq (f g fT gT q) : tsrPde5LHS f g fT gT q = 2 * f q * du fT q -
    2 * gT q * du g q - invBracket0 fT g q + fT q * dz g q - g q * dz fT q := rfl
private lemma tsrPde4LHS_eq (f g fT gT q) : tsrPde4LHS f g fT gT q = 2 * fT q * dv f q -
    2 * g q * dv gT q + invBracket0 f gT q + f q * dz gT q - gT q * dz f q := rfl
private lemma tsrPde6LHS_eq (f g fT gT q) : tsrPde6LHS f g fT gT q = -2 * gT q * du f q -
    2 * g q * dv fT q + invBracket0 f fT q + f q * dz fT q + fT q * dz f q := rfl
private lemma tsrPde7LHS_eq (f g fT gT q) : tsrPde7LHS f g fT gT q = 2 * f q * du gT q +
    2 * fT q * dv g q + invBracket0 g gT q - g q * dz gT q - gT q * dz g q := rfl

/-- General degree-`≤ 2` polynomial in `(u, v, z)` with 10 real coefficients. -/
def quadPoly (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  c₀ + cu * q.1 + cv * q.2.1 + cz * q.2.2 + cuu * q.1 ^ 2 + cvv * q.2.1 ^ 2 +
    czz * q.2.2 ^ 2 + cuv * q.1 * q.2.1 + cuz * q.1 * q.2.2 + cvz * q.2.1 * q.2.2
/-- Definitional unfolding of `quadPoly`. -/
theorem quadPoly_def (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) (q : ℝ × ℝ × ℝ) :
    quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz q =
      c₀ + cu * q.1 + cv * q.2.1 + cz * q.2.2 + cuu * q.1 ^ 2 + cvv * q.2.1 ^ 2 +
        czz * q.2.2 ^ 2 + cuv * q.1 * q.2.1 + cuz * q.1 * q.2.2 + cvz * q.2.1 * q.2.2 := by rfl
private lemma hasFDerivAt_quadPoly (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz)
      (lin3 (cu + 2 * cuu * q.1 + cuv * q.2.1 + cuz * q.2.2)
        (cv + 2 * cvv * q.2.1 + cuv * q.1 + cvz * q.2.2)
        (cz + 2 * czz * q.2.2 + cuz * q.1 + cvz * q.2.1)) q :=
  let hu := d_u q; let hv := d_v q; let hz := d_z q
  d_congr3 (d_add (d_add (d_add (d_add (d_add (d_add (d_add (d_add (d_add (d_const c₀ q)
    (d_cmul cu hu)) (d_cmul cv hv)) (d_cmul cz hz)) (d_cmul cuu (d_sq hu)))
    (d_cmul cvv (d_sq hv))) (d_cmul czz (d_sq hz))) (d_mul (d_cmul cuv hu) hv))
    (d_mul (d_cmul cuz hu) hz)) (d_mul (d_cmul cvz hv) hz))
    (quadPoly_def c₀ cu cv cz cuu cvv czz cuv cuz cvz) (by ring) (by ring) (by ring)
/-- Every `quadPoly` is smooth (`C^∞`) on `ℝ × ℝ × ℝ`. -/
theorem contDiff_quadPoly (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) :
    ContDiff ℝ ⊤ (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) :=
  let hu := contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
  let hv := (contDiff_fst (𝕜 := ℝ) (E := ℝ)).comp contDiff_snd
  let hz := (contDiff_snd (𝕜 := ℝ) (E := ℝ)).comp contDiff_snd
  (((((((((contDiff_const.add (contDiff_const.mul hu)).add (contDiff_const.mul hv)).add
    (contDiff_const.mul hz)).add (contDiff_const.mul (hu.pow 2))).add
    (contDiff_const.mul (hv.pow 2))).add (contDiff_const.mul (hz.pow 2))).add
    ((contDiff_const.mul hu).mul hv)).add ((contDiff_const.mul hu).mul hz)).add
    ((contDiff_const.mul hv).mul hz))
/-- Partial derivative `du` of `quadPoly`. -/
@[simp] theorem du_quadPoly (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) (q : ℝ × ℝ × ℝ) :
    du (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) q =
      cu + 2 * cuu * q.1 + cuv * q.2.1 + cuz * q.2.2 := du_of_lin3 (hasFDerivAt_quadPoly ..)
/-- Partial derivative `dv` of `quadPoly`. -/
@[simp] theorem dv_quadPoly (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) (q : ℝ × ℝ × ℝ) :
    dv (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) q =
      cv + 2 * cvv * q.2.1 + cuv * q.1 + cvz * q.2.2 := dv_of_lin3 (hasFDerivAt_quadPoly ..)
/-- Partial derivative `dz` of `quadPoly`. -/
@[simp] theorem dz_quadPoly (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) (q : ℝ × ℝ × ℝ) :
    dz (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) q =
      cz + 2 * czz * q.2.2 + cuz * q.1 + cvz * q.2.1 := dz_of_lin3 (hasFDerivAt_quadPoly ..)
/-- Predicate stating that `R : ℝ × ℝ × ℝ → ℝ` vanishes through first order at `0`. -/
def IsOrderGe2AtZero (R : ℝ × ℝ × ℝ → ℝ) : Prop :=
  R 0 = 0 ∧ HasFDerivAt R (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0
/-- Definitional unfolding of `IsOrderGe2AtZero`. -/
theorem isOrderGe2AtZero_def (R : ℝ × ℝ × ℝ → ℝ) :
    IsOrderGe2AtZero R ↔ R 0 = 0 ∧ HasFDerivAt R (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 := Iff.rfl
/-- Partial-derivative characterization of `IsOrderGe2AtZero` for `R` differentiable at `0`. -/
theorem isOrderGe2AtZero_iff_partials {R : ℝ × ℝ × ℝ → ℝ} (hR : DifferentiableAt ℝ R 0) :
    IsOrderGe2AtZero R ↔ R 0 = 0 ∧ du R 0 = 0 ∧ dv R 0 = 0 ∧ dz R 0 = 0 := by
  rw [isOrderGe2AtZero_def, hasFDerivAt_zero_iff_partials hR]
/-- Predicate stating `R : ℝ × ℝ × ℝ → ℝ` is differentiable near `0` and vanishes to order ≥ 3. -/
def IsOrderGe3AtZero (R : ℝ × ℝ × ℝ → ℝ) : Prop :=
  (∀ᶠ q in 𝓝 0, DifferentiableAt ℝ R q) ∧ R 0 = 0 ∧
    HasFDerivAt R (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 ∧ HasFDerivAt (du R) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 ∧
    HasFDerivAt (dv R) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 ∧
    HasFDerivAt (dz R) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0
/-- Definitional unfolding of `IsOrderGe3AtZero`. -/
theorem isOrderGe3AtZero_def (R : ℝ × ℝ × ℝ → ℝ) :
    IsOrderGe3AtZero R ↔ (∀ᶠ q in 𝓝 0, DifferentiableAt ℝ R q) ∧ R 0 = 0 ∧
      HasFDerivAt R (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 ∧
      HasFDerivAt (du R) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 ∧
      HasFDerivAt (dv R) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 ∧
      HasFDerivAt (dz R) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 := Iff.rfl
/-- Partial-derivative characterization of `IsOrderGe3AtZero` at `0`. -/
theorem isOrderGe3AtZero_iff_partials {R : ℝ × ℝ × ℝ → ℝ}
    (hNear : ∀ᶠ q in 𝓝 0, DifferentiableAt ℝ R q) (hdu : DifferentiableAt ℝ (du R) 0)
    (hdv : DifferentiableAt ℝ (dv R) 0) (hdz : DifferentiableAt ℝ (dz R) 0) :
    IsOrderGe3AtZero R ↔ R 0 = 0 ∧ du R 0 = 0 ∧ dv R 0 = 0 ∧ dz R 0 = 0 ∧
      du (du R) 0 = 0 ∧ dv (du R) 0 = 0 ∧ dz (du R) 0 = 0 ∧ du (dv R) 0 = 0 ∧
      dv (dv R) 0 = 0 ∧ dz (dv R) 0 = 0 ∧ du (dz R) 0 = 0 ∧ dv (dz R) 0 = 0 ∧
      dz (dz R) 0 = 0 := by
  rw [isOrderGe3AtZero_def, hasFDerivAt_zero_iff_partials hNear.self_of_nhds,
    hasFDerivAt_zero_iff_partials hdu, hasFDerivAt_zero_iff_partials hdv,
    hasFDerivAt_zero_iff_partials hdz]; tauto
/-- `quadPoly` vanishes through first order at `0` iff its constant and linear parts vanish. -/
theorem isOrderGe2AtZero_quadPoly_iff (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) :
    IsOrderGe2AtZero (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) ↔
      c₀ = 0 ∧ cu = 0 ∧ cv = 0 ∧ cz = 0 := by
  rw [isOrderGe2AtZero_iff_partials (hasFDerivAt_quadPoly ..).differentiableAt]
  simp [quadPoly_def]
/-- A quadratic polynomial vanishes through second order at `0` iff all 10 coefficients vanish. -/
theorem isOrderGe3AtZero_quadPoly_iff (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) :
    IsOrderGe3AtZero (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) ↔
      c₀ = 0 ∧ cu = 0 ∧ cv = 0 ∧ cz = 0 ∧ cuu = 0 ∧ cvv = 0 ∧ czz = 0 ∧
        cuv = 0 ∧ cuz = 0 ∧ cvz = 0 := by
  have h1 : du (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) =
      quadPoly cu (2 * cuu) cuv cuz 0 0 0 0 0 0 := by ext q; simp [quadPoly_def]
  have h2 : dv (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) =
      quadPoly cv cuv (2 * cvv) cvz 0 0 0 0 0 0 := by ext q; simp [quadPoly_def]; ring
  have h3 : dz (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) =
      quadPoly cz cuz cvz (2 * czz) 0 0 0 0 0 0 := by ext q; simp [quadPoly_def]; ring
  rw [isOrderGe3AtZero_iff_partials (Filter.Eventually.of_forall fun _ ↦
      (hasFDerivAt_quadPoly ..).differentiableAt)
    (h1 ▸ (hasFDerivAt_quadPoly ..).differentiableAt)
    (h2 ▸ (hasFDerivAt_quadPoly ..).differentiableAt)
    (h3 ▸ (hasFDerivAt_quadPoly ..).differentiableAt), h1, h2, h3]
  simp only [du_quadPoly, dv_quadPoly, dz_quadPoly, quadPoly_def, Prod.fst_zero, Prod.snd_zero,
    mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact ⟨fun ⟨h0, hu, hv, hz, h2uu, huv, huz, _, h2vv, hvz, _, _, h2zz⟩ ↦
    ⟨h0, hu, hv, hz, by linarith, by linarith, by linarith, huv, huz, hvz⟩,
    fun ⟨h0, hu, hv, hz, huu, hvv, hzz, huv, huz, hvz⟩ ↦ by simp [*]⟩

/-! ### Self-Dual Second-Order Polynomial Solutions for `φ₁ = φ₂ = 1` -/

/-- Pertinent-order satisfaction of the seven master PDEs (`\eqref{e-1}`--`\eqref{e-7}`) at `0`
for `φ₁ = φ₂ = 1`: PDEs 1, 2, 4, 5, 6, 7 vanish through linear order (`IsOrderGe2AtZero`), and
`f f̃ - g g̃ = 1` vanishes through quadratic order (`IsOrderGe3AtZero`). -/
def IsPertinentOrderTSR (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) : Prop :=
  IsOrderGe2AtZero (fun q ↦ tsrPde1LHS f g q - 1) ∧
  IsOrderGe2AtZero (fun q ↦ tsrPde2LHS fTilde gTilde q - 1) ∧
  IsOrderGe3AtZero (fun q ↦ tsrPde3LHS f g fTilde gTilde q - 1) ∧
  IsOrderGe2AtZero (fun q ↦ tsrPde4LHS f g fTilde gTilde q - (f q + gTilde q) ^ 2) ∧
  IsOrderGe2AtZero (fun q ↦ tsrPde5LHS f g fTilde gTilde q - (fTilde q + g q) ^ 2) ∧
  IsOrderGe2AtZero (fun q ↦ tsrPde6LHS f g fTilde gTilde q -
    ((f q + gTilde q) * (fTilde q + g q) - 1)) ∧
  IsOrderGe2AtZero (fun q ↦ tsrPde7LHS f g fTilde gTilde q -
    ((f q + gTilde q) * (fTilde q + g q) + 1))
/-- Definitional unfolding of `IsPertinentOrderTSR`. -/
theorem isPertinentOrderTSR_def (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) :
    IsPertinentOrderTSR f g fTilde gTilde ↔
      IsOrderGe2AtZero (fun q ↦ tsrPde1LHS f g q - 1) ∧
      IsOrderGe2AtZero (fun q ↦ tsrPde2LHS fTilde gTilde q - 1) ∧
      IsOrderGe3AtZero (fun q ↦ tsrPde3LHS f g fTilde gTilde q - 1) ∧
      IsOrderGe2AtZero (fun q ↦ tsrPde4LHS f g fTilde gTilde q - (f q + gTilde q) ^ 2) ∧
      IsOrderGe2AtZero (fun q ↦ tsrPde5LHS f g fTilde gTilde q - (fTilde q + g q) ^ 2) ∧
      IsOrderGe2AtZero (fun q ↦ tsrPde6LHS f g fTilde gTilde q -
        ((f q + gTilde q) * (fTilde q + g q) - 1)) ∧
      IsOrderGe2AtZero (fun q ↦ tsrPde7LHS f g fTilde gTilde q -
        ((f q + gTilde q) * (fTilde q + g q) + 1)) := Iff.rfl
private structure Jet1 where (v0 vu vv vz : ℝ)
private abbrev jAdd (a b : Jet1) : Jet1 := ⟨a.v0 + b.v0, a.vu + b.vu, a.vv + b.vv, a.vz + b.vz⟩
private abbrev jSub (a b : Jet1) : Jet1 := ⟨a.v0 - b.v0, a.vu - b.vu, a.vv - b.vv, a.vz - b.vz⟩
private abbrev jMul (a b : Jet1) : Jet1 :=
  ⟨a.v0 * b.v0, a.vu * b.v0 + a.v0 * b.vu, a.vv * b.v0 + a.v0 * b.vv, a.vz * b.v0 + a.v0 * b.vz⟩
private abbrev jInvB0 (a b : Jet1) : Jet1 := ⟨0, 2 * (a.vz * b.vu - a.vu * b.vz),
  2 * (a.vv * b.vz - a.vz * b.vv), 4 * (a.vv * b.vu - a.vu * b.vv)⟩
private abbrev jOrder2 (j : Jet1) : Prop := j.v0 = 0 ∧ j.vu = 0 ∧ j.vv = 0 ∧ j.vz = 0
private def HasJet1 (F : ℝ × ℝ × ℝ → ℝ) (j : Jet1) : Prop :=
  ContDiff ℝ ⊤ F ∧ F 0 = j.v0 ∧ HasFDerivAt F (lin3 j.vu j.vv j.vz) 0
private lemma hj_c (k : ℝ) : HasJet1 (fun _ ↦ k) ⟨k, 0, 0, 0⟩ :=
  ⟨contDiff_const, rfl, d_const k 0⟩
private lemma hj_add {F G : ℝ × ℝ × ℝ → ℝ} {a b : Jet1} (hF : HasJet1 F a) (hG : HasJet1 G b) :
    HasJet1 (fun q ↦ F q + G q) (jAdd a b) :=
  ⟨hF.1.add hG.1, by simp [hF.2.1, hG.2.1], d_add hF.2.2 hG.2.2⟩
private lemma hj_sub {F G : ℝ × ℝ × ℝ → ℝ} {a b : Jet1} (hF : HasJet1 F a) (hG : HasJet1 G b) :
    HasJet1 (fun q ↦ F q - G q) (jSub a b) :=
  ⟨hF.1.sub hG.1, by simp [hF.2.1, hG.2.1], d_sub hF.2.2 hG.2.2⟩
private lemma hj_mul {F G : ℝ × ℝ × ℝ → ℝ} {a b : Jet1} (hF : HasJet1 F a) (hG : HasJet1 G b) :
    HasJet1 (fun q ↦ F q * G q) (jMul a b) := ⟨hF.1.mul hG.1, by simp [hF.2.1, hG.2.1],
  by have h := d_mul hF.2.2 hG.2.2; rwa [hF.2.1, hG.2.1] at h⟩
private lemma hj_invB0 {F G : ℝ × ℝ × ℝ → ℝ} {a b : Jet1} (hF : HasJet1 F a) (hG : HasJet1 G b) :
    HasJet1 (invBracket0 F G) (jInvB0 a b) := by
  let d2 (u₁ u₂ : ℝ × ℝ × ℝ) := ((contDiff_dir hF.1 u₁).mul (contDiff_dir hG.1 u₂)).sub
    ((contDiff_dir hF.1 u₂).mul (contDiff_dir hG.1 u₁))
  have dA := d2 (0,1,0) (1,0,0); have dB := d2 (0,1,0) (0,0,1); have dC := d2 (0,0,1) (1,0,0)
  have hc : ContDiff ℝ ⊤ (invBracket0 F G) := by
    have hEq : invBracket0 F G = fun q : ℝ × ℝ × ℝ ↦
        4 * (Prod.snd ∘ Prod.snd) q * ((fderiv ℝ F q) (0, 1, 0) * (fderiv ℝ G q) (1, 0, 0) -
          (fderiv ℝ F q) (1, 0, 0) * (fderiv ℝ G q) (0, 1, 0)) +
        (2 * (Prod.fst ∘ Prod.snd) q * ((fderiv ℝ F q) (0, 1, 0) * (fderiv ℝ G q) (0, 0, 1) -
          (fderiv ℝ F q) (0, 0, 1) * (fderiv ℝ G q) (0, 1, 0)) +
        2 * q.1 * ((fderiv ℝ F q) (0, 0, 1) * (fderiv ℝ G q) (1, 0, 0) -
          (fderiv ℝ F q) (1, 0, 0) * (fderiv ℝ G q) (0, 0, 1))) := by
      ext q; simp_rw [invBracket0_def, du_def, dv_def, dz_def]; dsimp; ring
    rw [hEq]
    exact (((contDiff_const (c := (4 : ℝ))).mul (contDiff_snd.comp contDiff_snd)).mul dA).add
      ((((contDiff_const (c := (2 : ℝ))).mul (contDiff_fst.comp contDiff_snd)).mul dB).add
        (((contDiff_const (c := (2 : ℝ))).mul contDiff_fst).mul dC))
  have hFu := hF.2.2.fderiv; have hGu := hG.2.2.fderiv
  exact ⟨hc, by simp [invBracket0_def], d_congr3 (d_add
    (d_mul (d_cmul 4 (d_z 0)) (hd_diff (dA.differentiable (by simp) 0)))
    (d_add (d_mul (d_cmul 2 (d_v 0)) (hd_diff (dB.differentiable (by simp) 0)))
      (d_mul (d_cmul 2 (d_u 0)) (hd_diff (dC.differentiable (by simp) 0)))))
    (fun q ↦ by simp_rw [invBracket0_def, du_def, dv_def, dz_def]; ring)
    (by simp [hFu, hGu, lin3_apply]) (by simp [hFu, hGu, lin3_apply])
    (by simp [hFu, hGu, lin3_apply])⟩
private lemma hj_order2 {R : ℝ × ℝ × ℝ → ℝ} {j : Jet1} (hR : HasJet1 R j) :
    IsOrderGe2AtZero R ↔ jOrder2 j := by
  rw [isOrderGe2AtZero_iff_partials hR.2.2.differentiableAt, hR.2.1, du_of_lin3 hR.2.2,
    dv_of_lin3 hR.2.2, dz_of_lin3 hR.2.2]
private abbrev Jet2 := Jet1 × Jet1 × Jet1 × Jet1
private abbrev qJet2 (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) : Jet2 :=
  (⟨c₀, cu, cv, cz⟩, ⟨cu, 2 * cuu, cuv, cuz⟩, ⟨cv, cuv, 2 * cvv, cvz⟩, ⟨cz, cuz, cvz, 2 * czz⟩)
private abbrev HasJet2 (F : ℝ × ℝ × ℝ → ℝ) (J : Jet2) : Prop :=
  HasJet1 F J.1 ∧ HasJet1 (du F) J.2.1 ∧ HasJet1 (dv F) J.2.2.1 ∧ HasJet1 (dz F) J.2.2.2
private lemma hj2_quadPoly (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) :
    HasJet2 (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz)
      (qJet2 c₀ cu cv cz cuu cvv czz cuv cuz cvz) :=
  have hj1 (a₀ au av az auu avv azz auv auz avz) :
      HasJet1 (quadPoly a₀ au av az auu avv azz auv auz avz) ⟨a₀, au, av, az⟩ :=
    ⟨contDiff_quadPoly .., by simp [quadPoly_def],
      d_congr3 (hasFDerivAt_quadPoly ..) (fun _ ↦ rfl) (by simp) (by simp) (by simp)⟩
  ⟨hj1 .., (by ext q; simp [quadPoly_def] : du (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) =
      quadPoly cu (2 * cuu) cuv cuz 0 0 0 0 0 0).symm ▸ hj1 ..,
    (by ext q; simp [quadPoly_def]; ring : dv (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) =
      quadPoly cv cuv (2 * cvv) cvz 0 0 0 0 0 0).symm ▸ hj1 ..,
    (by ext q; simp [quadPoly_def]; ring : dz (quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz) =
      quadPoly cz cuz cvz (2 * czz) 0 0 0 0 0 0).symm ▸ hj1 ..⟩
private abbrev jP1 (jf jg : Jet2) := jSub (jAdd (jAdd (jAdd (jSub (jMul (jMul ⟨-2,0,0,0⟩ jf.1)
  jf.2.1) (jMul (jMul ⟨2,0,0,0⟩ jg.1) jg.2.2.1)) (jInvB0 jf.1 jg.1)) (jMul jf.1 jg.2.2.2))
  (jMul jg.1 jf.2.2.2)) ⟨1,0,0,0⟩
private abbrev jP2 (jfT jgT : Jet2) := jSub (jAdd (jAdd (jSub (jSub (jMul (jMul ⟨-2,0,0,0⟩ jfT.1)
  jfT.2.2.1) (jMul (jMul ⟨2,0,0,0⟩ jgT.1) jgT.2.1)) (jInvB0 jfT.1 jgT.1))
  (jMul jfT.1 jgT.2.2.2)) (jMul jgT.1 jfT.2.2.2)) ⟨1,0,0,0⟩
private abbrev jP4 (jf jg jfT jgT : Jet2) := jSub (jSub (jAdd (jAdd (jSub
  (jMul (jMul ⟨2,0,0,0⟩ jfT.1) jf.2.2.1) (jMul (jMul ⟨2,0,0,0⟩ jg.1) jgT.2.2.1))
  (jInvB0 jf.1 jgT.1)) (jMul jf.1 jgT.2.2.2)) (jMul jgT.1 jf.2.2.2))
  (jMul (jAdd jf.1 jgT.1) (jAdd jf.1 jgT.1))
private abbrev jP5 (jf jg jfT jgT : Jet2) := jSub (jSub (jAdd (jSub (jSub
  (jMul (jMul ⟨2,0,0,0⟩ jf.1) jfT.2.1) (jMul (jMul ⟨2,0,0,0⟩ jgT.1) jg.2.1))
  (jInvB0 jfT.1 jg.1)) (jMul jfT.1 jg.2.2.2)) (jMul jg.1 jfT.2.2.2))
  (jMul (jAdd jfT.1 jg.1) (jAdd jfT.1 jg.1))
private abbrev jP6 (jf jg jfT jgT : Jet2) := jSub (jAdd (jAdd (jAdd (jSub
  (jMul (jMul ⟨-2,0,0,0⟩ jgT.1) jf.2.1) (jMul (jMul ⟨2,0,0,0⟩ jg.1) jfT.2.2.1))
  (jInvB0 jf.1 jfT.1)) (jMul jf.1 jfT.2.2.2)) (jMul jfT.1 jf.2.2.2))
  (jSub (jMul (jAdd jf.1 jgT.1) (jAdd jfT.1 jg.1)) ⟨1,0,0,0⟩)
private abbrev jP7 (jf jg jfT jgT : Jet2) := jSub (jSub (jSub (jAdd (jAdd
  (jMul (jMul ⟨2,0,0,0⟩ jf.1) jgT.2.1) (jMul (jMul ⟨2,0,0,0⟩ jfT.1) jg.2.2.1))
  (jInvB0 jg.1 jgT.1)) (jMul jg.1 jgT.2.2.2)) (jMul jgT.1 jg.2.2.2))
  (jAdd (jMul (jAdd jf.1 jgT.1) (jAdd jfT.1 jg.1)) ⟨1,0,0,0⟩)
private lemma hj_congr {F G : ℝ × ℝ × ℝ → ℝ} {j : Jet1} (hFG : ∀ q, F q = G q)
    (hG : HasJet1 G j) : HasJet1 F j := (funext hFG).symm ▸ hG
private lemma hj_pde1 {f g : ℝ × ℝ × ℝ → ℝ} {jf jg : Jet2} (hf : HasJet2 f jf)
    (hg : HasJet2 g jg) : HasJet1 (fun q ↦ tsrPde1LHS f g q - 1) (jP1 jf jg) :=
  hj_congr (fun q ↦ by rw [tsrPde1LHS_eq]) (hj_sub (hj_add (hj_add (hj_add (hj_sub
    (hj_mul (hj_mul (hj_c (-2)) hf.1) hf.2.1) (hj_mul (hj_mul (hj_c 2) hg.1) hg.2.2.1))
    (hj_invB0 hf.1 hg.1)) (hj_mul hf.1 hg.2.2.2)) (hj_mul hg.1 hf.2.2.2)) (hj_c 1))
private lemma hj_pde5 {f g fT gT : ℝ × ℝ × ℝ → ℝ} {jf jg jfT jgT : Jet2} (hf : HasJet2 f jf)
    (hg : HasJet2 g jg) (hfT : HasJet2 fT jfT) (hgT : HasJet2 gT jgT) :
    HasJet1 (fun q ↦ tsrPde5LHS f g fT gT q - (fT q + g q) ^ 2) (jP5 jf jg jfT jgT) :=
  hj_congr (fun q ↦ by rw [tsrPde5LHS_eq, sq]) (hj_sub (hj_sub (hj_add (hj_sub (hj_sub
    (hj_mul (hj_mul (hj_c 2) hf.1) hfT.2.1) (hj_mul (hj_mul (hj_c 2) hgT.1) hg.2.1))
    (hj_invB0 hfT.1 hg.1)) (hj_mul hfT.1 hg.2.2.2)) (hj_mul hg.1 hfT.2.2.2))
    (hj_mul (hj_add hfT.1 hg.1) (hj_add hfT.1 hg.1)))
private lemma hj_pde7 {f g fT gT : ℝ × ℝ × ℝ → ℝ} {jf jg jfT jgT : Jet2} (hf : HasJet2 f jf)
    (hg : HasJet2 g jg) (hfT : HasJet2 fT jfT) (hgT : HasJet2 gT jgT) : HasJet1 (fun q ↦
      tsrPde7LHS f g fT gT q - ((f q + gT q) * (fT q + g q) + 1)) (jP7 jf jg jfT jgT) :=
  hj_congr (fun q ↦ by rw [tsrPde7LHS_eq]) (hj_sub (hj_sub (hj_sub (hj_add (hj_add
    (hj_mul (hj_mul (hj_c 2) hf.1) hgT.2.1) (hj_mul (hj_mul (hj_c 2) hfT.1) hg.2.2.1))
    (hj_invB0 hg.1 hgT.1)) (hj_mul hg.1 hgT.2.2.2)) (hj_mul hgT.1 hg.2.2.2))
    (hj_add (hj_mul (hj_add hf.1 hgT.1) (hj_add hfT.1 hg.1)) (hj_c 1)))
private lemma pertinent124567 {f g fT gT : ℝ × ℝ × ℝ → ℝ} {jf jg jfT jgT : Jet2}
    (hf : HasJet2 f jf) (hg : HasJet2 g jg) (hfT : HasJet2 fT jfT) (hgT : HasJet2 gT jgT)
    (h3 : IsOrderGe3AtZero (fun q ↦ tsrPde3LHS f g fT gT q - 1)) :
    IsPertinentOrderTSR f g fT gT ↔ jOrder2 (jP1 jf jg) ∧ jOrder2 (jP2 jfT jgT) ∧
      jOrder2 (jP4 jf jg jfT jgT) ∧ jOrder2 (jP5 jf jg jfT jgT) ∧
      jOrder2 (jP6 jf jg jfT jgT) ∧ jOrder2 (jP7 jf jg jfT jgT) := by
  have h2 : HasJet1 (fun q ↦ tsrPde2LHS fT gT q - 1) (jP2 jfT jgT) :=
    hj_congr (fun q ↦ by rw [tsrPde2LHS_eq]) (hj_sub (hj_add (hj_add (hj_sub (hj_sub
      (hj_mul (hj_mul (hj_c (-2)) hfT.1) hfT.2.2.1) (hj_mul (hj_mul (hj_c 2) hgT.1) hgT.2.1))
      (hj_invB0 hfT.1 hgT.1)) (hj_mul hfT.1 hgT.2.2.2)) (hj_mul hgT.1 hfT.2.2.2)) (hj_c 1))
  have h4 : HasJet1 (fun q ↦ tsrPde4LHS f g fT gT q - (f q + gT q) ^ 2) (jP4 jf jg jfT jgT) :=
    hj_congr (fun q ↦ by rw [tsrPde4LHS_eq, sq]) (hj_sub (hj_sub (hj_add (hj_add (hj_sub
      (hj_mul (hj_mul (hj_c 2) hfT.1) hf.2.2.1) (hj_mul (hj_mul (hj_c 2) hg.1) hgT.2.2.1))
      (hj_invB0 hf.1 hgT.1)) (hj_mul hf.1 hgT.2.2.2)) (hj_mul hgT.1 hf.2.2.2))
      (hj_mul (hj_add hf.1 hgT.1) (hj_add hf.1 hgT.1)))
  have h6 : HasJet1 (fun q ↦ tsrPde6LHS f g fT gT q - ((f q + gT q) * (fT q + g q) - 1))
      (jP6 jf jg jfT jgT) := hj_congr (fun q ↦ by rw [tsrPde6LHS_eq]) (hj_sub (hj_add (hj_add
    (hj_add (hj_sub (hj_mul (hj_mul (hj_c (-2)) hgT.1) hf.2.1)
      (hj_mul (hj_mul (hj_c 2) hg.1) hfT.2.2.1)) (hj_invB0 hf.1 hfT.1)) (hj_mul hf.1 hfT.2.2.2))
    (hj_mul hfT.1 hf.2.2.2)) (hj_sub (hj_mul (hj_add hf.1 hgT.1) (hj_add hfT.1 hg.1)) (hj_c 1)))
  rw [isPertinentOrderTSR_def, hj_order2 (hj_pde1 hf hg), hj_order2 h2, hj_order2 h4,
    hj_order2 (hj_pde5 hf hg hfT hgT), hj_order2 h6, hj_order2 (hj_pde7 hf hg hfT hgT)]
  exact ⟨fun ⟨a, b, _, d, e, f, g⟩ ↦ ⟨a, b, d, e, f, g⟩,
    fun ⟨a, b, d, e, f, g⟩ ↦ ⟨a, b, h3, d, e, f, g⟩⟩
private lemma order3_add_sub {F G : ℝ × ℝ × ℝ → ℝ} (s : ℝ) (hF : IsOrderGe3AtZero F)
    (hG : IsOrderGe3AtZero G) : IsOrderGe3AtZero (fun q ↦ F q + s * G q) := by
  rcases hF with ⟨nF, vF, dF, duF, dvF, dzF⟩; rcases hG with ⟨nG, vG, dG, duG, dvG, dzG⟩
  have heq := nF.and nG
  have hadd {cF cG : ℝ × ℝ × ℝ → ℝ} (hcF : HasFDerivAt cF (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0)
      (hcG : HasFDerivAt cG (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0) :
      HasFDerivAt (fun q ↦ cF q + s * cG q) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    simpa [smul_zero, add_zero] using hcF.fun_add (hcG.const_mul s)
  have hd u {cF cG : ℝ × ℝ × ℝ → ℝ} (hcF : HasFDerivAt cF (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0)
      (hcG : HasFDerivAt cG (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0) (h : ∀ q, DifferentiableAt ℝ F q →
        DifferentiableAt ℝ G q → fderiv ℝ (fun p ↦ F p + s * G p) q u = cF q + s * cG q) :
      HasFDerivAt (fun q ↦ fderiv ℝ (fun p ↦ F p + s * G p) q u) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 :=
    (hadd hcF hcG).congr_of_eventuallyEq (heq.mono fun q ⟨h1, h2⟩ ↦ h q h1 h2)
  refine ⟨heq.mono fun _ ⟨h1, h2⟩ ↦ h1.add (h2.const_mul s), by simp [vF, vG], hadd dF dG,
    hd (1,0,0) duF duG fun q h1 h2 ↦ by
      rw [← du_def, du_of_lin3 (d_add (hd_diff h1) (d_cmul s (hd_diff h2)))],
    hd (0,1,0) dvF dvG fun q h1 h2 ↦ by
      rw [← dv_def, dv_of_lin3 (d_add (hd_diff h1) (d_cmul s (hd_diff h2)))],
    hd (0,0,1) dzF dzG fun q h1 h2 ↦ by
      rw [← dz_def, dz_of_lin3 (d_add (hd_diff h1) (d_cmul s (hd_diff h2)))]⟩
private lemma order3_mul_ge2 {A B : ℝ × ℝ × ℝ → ℝ} (nA : ContDiff ℝ ⊤ A) (nB : ContDiff ℝ ⊤ B)
    (hA : A 0 = 0) (hB : IsOrderGe2AtZero B) : IsOrderGe3AtZero (fun q ↦ A q * B q) := by
  have hdA q := nA.differentiable (by simp) q; have hdB q := nB.differentiable (by simp) q
  have hdir (v : ℝ × ℝ × ℝ) :
      HasFDerivAt (fun q ↦ fderiv ℝ (fun p ↦ A p * B p) q v) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    rw [show (fun q ↦ fderiv ℝ (fun p ↦ A p * B p) q v) =
        fun q ↦ fderiv ℝ A q v * B q + A q * fderiv ℝ B q v from funext fun q ↦ by
      rw [fderiv_fun_mul (hdA q) (hdB q), add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul]; ring]
    have hB' : fderiv ℝ B 0 v = 0 := by rw [hB.2.fderiv]; rfl
    simpa [hA, hB.1, hB'] using
      (((contDiff_dir nA v).differentiable (by simp) 0).hasFDerivAt.fun_mul hB.2).fun_add
        ((hdA 0).hasFDerivAt.fun_mul ((contDiff_dir nB v).differentiable (by simp) 0).hasFDerivAt)
  exact ⟨Filter.Eventually.of_forall fun q ↦ (nA.mul nB).differentiable (by simp) q, by simp [hA],
    by simpa [hA, hB.1] using (hdA 0).hasFDerivAt.fun_mul hB.2,
    hdir (1, 0, 0), hdir (0, 1, 0), hdir (0, 0, 1)⟩
private lemma order3_quadPoly_mul {a₀ au av az auu avv azz auv auz avz
    b₀ bu bv bz buu bvv bzz buv buz bvz : ℝ} :
    IsOrderGe3AtZero (fun q ↦ quadPoly a₀ au av az auu avv azz auv auz avz q *
      quadPoly b₀ bu bv bz buu bvv bzz buv buz bvz q -
      quadPoly (a₀ * b₀) (au * b₀ + a₀ * bu) (av * b₀ + a₀ * bv) (az * b₀ + a₀ * bz)
        (auu * b₀ + au * bu + a₀ * buu) (avv * b₀ + av * bv + a₀ * bvv)
        (azz * b₀ + az * bz + a₀ * bzz) (auv * b₀ + au * bv + av * bu + a₀ * buv)
        (auz * b₀ + au * bz + az * bu + a₀ * buz)
        (avz * b₀ + av * bz + az * bv + a₀ * bvz) q) := by
  let A := quadPoly 0 au av az 0 0 0 0 0 0; let A₂ := quadPoly 0 0 0 0 auu avv azz auv auz avz
  let B := quadPoly 0 bu bv bz 0 0 0 0 0 0; let B₂ := quadPoly 0 0 0 0 buu bvv bzz buv buz bvz
  rw [show (fun q ↦ quadPoly a₀ au av az auu avv azz auv auz avz q *
        quadPoly b₀ bu bv bz buu bvv bzz buv buz bvz q - _) =
      fun q ↦ (A q * B₂ q + 1 * (B q * A₂ q)) + 1 * (A₂ q * B₂ q) from
    funext fun q ↦ by simp only [A, A₂, B, B₂, quadPoly_def]; ring]
  exact order3_add_sub 1 (order3_add_sub 1
    (order3_mul_ge2 (contDiff_quadPoly ..) (contDiff_quadPoly ..) (by simp [A, quadPoly_def])
      ((isOrderGe2AtZero_quadPoly_iff ..).mpr ⟨rfl, rfl, rfl, rfl⟩))
    (order3_mul_ge2 (contDiff_quadPoly ..) (contDiff_quadPoly ..) (by simp [B, quadPoly_def])
      ((isOrderGe2AtZero_quadPoly_iff ..).mpr ⟨rfl, rfl, rfl, rfl⟩)))
    (order3_mul_ge2 (contDiff_quadPoly ..) (contDiff_quadPoly ..) (by simp [A₂, quadPoly_def])
      ((isOrderGe2AtZero_quadPoly_iff ..).mpr ⟨rfl, rfl, rfl, rfl⟩))
private lemma order3_quadPoly_mul_of_eq {a₀ au av az auu avv azz auv auz avz b₀ bu bv bz buu bvv
    bzz buv buz bvz c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ} {F G P : ℝ × ℝ × ℝ → ℝ}
    (hEq : (fun q ↦ F q * G q - P q) = fun q ↦ quadPoly a₀ au av az auu avv azz auv auz avz q *
      quadPoly b₀ bu bv bz buu bvv bzz buv buz bvz q -
      quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz q)
    (hc₀ : c₀ = a₀ * b₀) (hcu : cu = au * b₀ + a₀ * bu) (hcv : cv = av * b₀ + a₀ * bv)
    (hcz : cz = az * b₀ + a₀ * bz) (hcuu : cuu = auu * b₀ + au * bu + a₀ * buu)
    (hcvv : cvv = avv * b₀ + av * bv + a₀ * bvv) (hczz : czz = azz * b₀ + az * bz + a₀ * bzz)
    (hcuv : cuv = auv * b₀ + au * bv + av * bu + a₀ * buv)
    (hcuz : cuz = auz * b₀ + au * bz + az * bu + a₀ * buz)
    (hcvz : cvz = avz * b₀ + av * bz + az * bv + a₀ * bvz) :
    IsOrderGe3AtZero (fun q ↦ F q * G q - P q) := by
  subst hc₀ hcu hcv hcz hcuu hcvv hczz hcuv hcuz hcvz; rw [hEq]; exact order3_quadPoly_mul
private lemma quadPoly_swap_uv (c₀ cu cv cz cuu cvv czz cuv cuz cvz : ℝ) :
    (fun q : ℝ × ℝ × ℝ ↦ quadPoly c₀ cu cv cz cuu cvv czz cuv cuz cvz (q.2.1, q.1, q.2.2)) =
      quadPoly c₀ cv cu cz cvv cuu czz cuv cvz cuz :=
  funext fun q ↦ by simp only [quadPoly_def]; ring
/-- Self-dual quadratic polynomial `f(u, v, z)` for `φ₁ = φ₂ = 1` (lines 491--492). -/
def selfDualF (a b s t : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  quadPoly 1 a (-a) 0 t (a ^ 2 + b / 2 - t) ((1 + 2 * a) ^ 2 / 2)
    (1 / 8 + b ^ 2 / 2 - a ^ 2) (s - 2 * a - 2 * a * b - 1 / 2) (4 * a * b + 3 * a + b + 1 - s)
/-- Explicit polynomial formula for `selfDualF`. -/
theorem selfDualF_def (a b s t : ℝ) (q : ℝ × ℝ × ℝ) :
    selfDualF a b s t q = 1 + a * q.1 - a * q.2.1 + t * q.1 ^ 2 +
      (a ^ 2 + b / 2 - t) * q.2.1 ^ 2 + (1 + 2 * a) ^ 2 / 2 * q.2.2 ^ 2 +
      (1 / 8 + b ^ 2 / 2 - a ^ 2) * q.1 * q.2.1 + (s - 2 * a - 2 * a * b - 1 / 2) * q.1 * q.2.2 +
      (4 * a * b + 3 * a + b + 1 - s) * q.2.1 * q.2.2 := by rw [selfDualF, quadPoly_def]; ring
/-- Repaired self-dual quadratic `g(u, v, z)` for `φ₁ = φ₂ = 1` (`+ 3 a b` in `uv`). -/
def selfDualG (a b r s t w : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  quadPoly 0 b (1 / 2) (1 + 2 * a) w r s (-a / 2 + 2 * b + 3 * a * b - 2 * r)
    (a + b + 4 * a ^ 2 + 4 * t) (3 / 4 + b ^ 2 + 2 * a ^ 2 + 3 * a)
/-- Explicit polynomial formula for `selfDualG`. -/
theorem selfDualG_def (a b r s t w : ℝ) (q : ℝ × ℝ × ℝ) :
    selfDualG a b r s t w q = b * q.1 + (1 / 2) * q.2.1 + (1 + 2 * a) * q.2.2 + w * q.1 ^ 2 +
      r * q.2.1 ^ 2 + s * q.2.2 ^ 2 + (-a / 2 + 2 * b + 3 * a * b - 2 * r) * q.1 * q.2.1 +
      (a + b + 4 * a ^ 2 + 4 * t) * q.1 * q.2.2 +
      (3 / 4 + b ^ 2 + 2 * a ^ 2 + 3 * a) * q.2.1 * q.2.2 := by rw [selfDualG, quadPoly_def]; ring
/-- Self-dual quadratic polynomial `f̃(u, v, z) = f(v, u, z)` (lines 499--500). -/
def selfDualFTilde (a b s t : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  quadPoly 1 (-a) a 0 (a ^ 2 + b / 2 - t) t ((1 + 2 * a) ^ 2 / 2)
    (1 / 8 + b ^ 2 / 2 - a ^ 2) (4 * a * b + 3 * a + b + 1 - s) (s - 2 * a - 2 * a * b - 1 / 2)
/-- Explicit polynomial formula for `selfDualFTilde`. -/
theorem selfDualFTilde_def (a b s t : ℝ) (q : ℝ × ℝ × ℝ) :
    selfDualFTilde a b s t q = 1 - a * q.1 + a * q.2.1 + (a ^ 2 + b / 2 - t) * q.1 ^ 2 +
      t * q.2.1 ^ 2 + (1 + 2 * a) ^ 2 / 2 * q.2.2 ^ 2 +
      (1 / 8 + b ^ 2 / 2 - a ^ 2) * q.1 * q.2.1 + (4 * a * b + 3 * a + b + 1 - s) * q.1 * q.2.2 +
      (s - 2 * a - 2 * a * b - 1 / 2) * q.2.1 * q.2.2 := by
  rw [selfDualFTilde, quadPoly_def]; ring
/-- Repaired self-dual quadratic `g̃(u, v, z) = g(v, u, z)` (`+ 3 a b` in `uv`). -/
def selfDualGTilde (a b r s t w : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  quadPoly 0 (1 / 2) b (1 + 2 * a) r w s (-a / 2 + 2 * b + 3 * a * b - 2 * r)
    (3 / 4 + b ^ 2 + 2 * a ^ 2 + 3 * a) (a + b + 4 * a ^ 2 + 4 * t)
/-- Explicit polynomial formula for `selfDualGTilde`. -/
theorem selfDualGTilde_def (a b r s t w : ℝ) (q : ℝ × ℝ × ℝ) :
    selfDualGTilde a b r s t w q = (1 / 2) * q.1 + b * q.2.1 + (1 + 2 * a) * q.2.2 +
      r * q.1 ^ 2 + w * q.2.1 ^ 2 + s * q.2.2 ^ 2 +
      (-a / 2 + 2 * b + 3 * a * b - 2 * r) * q.1 * q.2.1 +
      (3 / 4 + b ^ 2 + 2 * a ^ 2 + 3 * a) * q.1 * q.2.2 +
      (a + b + 4 * a ^ 2 + 4 * t) * q.2.1 * q.2.2 := by rw [selfDualGTilde, quadPoly_def]; ring
/-- Source preprint version of `g` with printed `+ 6 * a * b` in `uv` (line 495). -/
def selfDualGPaper (a b r s t w : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  quadPoly 0 b (1 / 2) (1 + 2 * a) w r s (-a / 2 + 2 * b + 6 * a * b - 2 * r)
    (a + b + 4 * a ^ 2 + 4 * t) (3 / 4 + b ^ 2 + 2 * a ^ 2 + 3 * a)
/-- Definitional unfolding of `selfDualGPaper`. -/
theorem selfDualGPaper_def (a b r s t w : ℝ) : selfDualGPaper a b r s t w =
    quadPoly 0 b (1 / 2) (1 + 2 * a) w r s (-a / 2 + 2 * b + 6 * a * b - 2 * r)
      (a + b + 4 * a ^ 2 + 4 * t) (3 / 4 + b ^ 2 + 2 * a ^ 2 + 3 * a) := by rfl
/-- Source preprint version of `g̃` with printed `+ 6 * a * b` in `uv` (line 503). -/
def selfDualGTildePaper (a b r s t w : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  quadPoly 0 (1 / 2) b (1 + 2 * a) r w s (-a / 2 + 2 * b + 6 * a * b - 2 * r)
    (3 / 4 + b ^ 2 + 2 * a ^ 2 + 3 * a) (a + b + 4 * a ^ 2 + 4 * t)
/-- Definitional unfolding of `selfDualGTildePaper`. -/
theorem selfDualGTildePaper_def (a b r s t w : ℝ) : selfDualGTildePaper a b r s t w =
    quadPoly 0 (1 / 2) b (1 + 2 * a) r w s (-a / 2 + 2 * b + 6 * a * b - 2 * r)
      (3 / 4 + b ^ 2 + 2 * a ^ 2 + 3 * a) (a + b + 4 * a ^ 2 + 4 * t) := by rfl
/-- Exact `u ↔ v` self-duality of `(selfDualF, selfDualG, selfDualFTilde, selfDualGTilde)`. -/
theorem selfDual_swap_uv (a b r s t w u v z : ℝ) :
    selfDualFTilde a b s t (u, v, z) = selfDualF a b s t (v, u, z) ∧
    selfDualGTilde a b r s t w (u, v, z) = selfDualG a b r s t w (v, u, z) :=
  ⟨congrFun (quadPoly_swap_uv ..).symm (u, v, z), congrFun (quadPoly_swap_uv ..).symm (u, v, z)⟩
/-- Every member of the 6-parameter self-dual quadratic family satisfies `IsPertinentOrderTSR`. -/
theorem selfDual_satisfies_pertinent_pdes (a b r s t w : ℝ) :
    IsPertinentOrderTSR (selfDualF a b s t) (selfDualG a b r s t w)
      (selfDualFTilde a b s t) (selfDualGTilde a b r s t w) := by
  have h3 : IsOrderGe3AtZero (fun q ↦ tsrPde3LHS (selfDualF a b s t) (selfDualG a b r s t w)
      (selfDualFTilde a b s t) (selfDualGTilde a b r s t w) q - 1) := by
    let pF := quadPoly 1 0 0 0 (b / 2) (b / 2) ((1 + 2 * a) ^ 2) (b ^ 2 + 1 / 4)
      ((b + 1 / 2) * (1 + 2 * a)) ((b + 1 / 2) * (1 + 2 * a))
    let pG := quadPoly 0 0 0 0 (b / 2) (b / 2) ((1 + 2 * a) ^ 2) (b ^ 2 + 1 / 4)
      ((b + 1 / 2) * (1 + 2 * a)) ((b + 1 / 2) * (1 + 2 * a))
    rw [show (fun q ↦ tsrPde3LHS (selfDualF a b s t) (selfDualG a b r s t w)
          (selfDualFTilde a b s t) (selfDualGTilde a b r s t w) q - 1) =
        fun q ↦ (selfDualF a b s t q * selfDualFTilde a b s t q - pF q) +
          (-1) * (selfDualG a b r s t w q * selfDualGTilde a b r s t w q - pG q) from
      funext fun q ↦ by change _ * _ - _ * _ - 1 = _; simp only [pF, pG, selfDualF_def,
        selfDualG_def, selfDualFTilde_def, selfDualGTilde_def, quadPoly_def]; ring]
    exact order3_add_sub (-1) (by apply order3_quadPoly_mul_of_eq rfl; all_goals ring)
      (by apply order3_quadPoly_mul_of_eq rfl; all_goals ring)
  dsimp only [selfDualF, selfDualG, selfDualFTilde, selfDualGTilde] at h3 ⊢
  rw [pertinent124567 (hj2_quadPoly ..) (hj2_quadPoly ..) (hj2_quadPoly ..) (hj2_quadPoly ..) h3]
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩
/-- **Completeness of the 6-parameter self-dual quadratic family**: a quadratic self-dual pair
with `f(0) = 1, g(0) = 0` satisfies `IsPertinentOrderTSR` iff it equals
`(selfDualF a b s t, selfDualG a b r s t w)`. -/
theorem selfDual_quadPoly_iff (cu cv cz cuu cvv czz cuv cuz cvz
    du_ dv_ dz_ duu dvv dzz duv duz dvz : ℝ) :
    let f := quadPoly 1 cu cv cz cuu cvv czz cuv cuz cvz
    let g := quadPoly 0 du_ dv_ dz_ duu dvv dzz duv duz dvz
    IsPertinentOrderTSR f g (fun q ↦ f (q.2.1, q.1, q.2.2)) (fun q ↦ g (q.2.1, q.1, q.2.2)) ↔
      ∃ a b r s t w : ℝ, f = selfDualF a b s t ∧ g = selfDualG a b r s t w := by
  intro f g; constructor
  · intro h; rw [show (fun q : ℝ × ℝ × ℝ ↦ f (q.2.1, q.1, q.2.2)) = _ from quadPoly_swap_uv ..,
      show (fun q : ℝ × ℝ × ℝ ↦ g (q.2.1, q.1, q.2.2)) = _ from quadPoly_swap_uv ..] at h
    have h3 := ((isPertinentOrderTSR_def ..).mp h).2.2.1
    rw [pertinent124567 (hj2_quadPoly ..) (hj2_quadPoly ..) (hj2_quadPoly ..) (hj2_quadPoly ..)
      h3] at h
    rcases h with ⟨⟨r1_0, r1_u, _, r1_z⟩, _, ⟨r4_0, _, _, r4_z⟩, _, ⟨r6_0, _, _, _⟩,
      ⟨_, r7_u, _, r7_z⟩⟩
    have hcv : cv = -cu := by linarith
    have hcz : cz = 0 := by linarith
    have hdz : dz_ = 1 + 2 * cu := by linarith
    have hdv : dv_ = 1 / 2 := by linarith
    subst hcv hcz hdz hdv
    let Cuu := cuu - cu ^ 2 + cvv; let Czz := 2 * czz - (1 + 2 * cu) ^ 2
    let Cuv := 2 * cuv + 2 * cu ^ 2; let Cg := (du_ + 1 / 2) * (1 + 2 * cu)
    have hP3 : IsOrderGe3AtZero (quadPoly 0 0 0 0 (Cuu - du_ / 2) (Cuu - du_ / 2) Czz
        (Cuv - du_ ^ 2 - 1 / 4) (cuz + cvz - Cg) (cvz + cuz - Cg)) := by
      let fT := quadPoly 1 (-cu) cu 0 cvv cuu czz cuv cvz cuz
      let gT := quadPoly 0 (1 / 2) du_ (1 + 2 * cu) dvv duu dzz duv dvz duz
      rw [show quadPoly 0 0 0 0 (Cuu - du_ / 2) (Cuu - du_ / 2) Czz (Cuv - du_ ^ 2 - 1 / 4)
            (cuz + cvz - Cg) (cvz + cuz - Cg) = fun q ↦
          (g q * gT q - quadPoly 0 0 0 0 (du_ / 2) (du_ / 2) ((1 + 2 * cu) ^ 2)
            (du_ ^ 2 + 1 / 4) Cg Cg q) + 1 * (tsrPde3LHS f g fT gT q - 1) +
            (-1) * (f q * fT q - quadPoly 1 0 0 0 Cuu Cuu (2 * czz) Cuv (cuz + cvz)
              (cvz + cuz) q) from funext fun q ↦ by
        change _ = _ + 1 * (f q * fT q - g q * gT q - 1) + _
        simp only [f, g, fT, gT, quadPoly_def, Cuu, Czz, Cuv, Cg]; ring]
      exact order3_add_sub (-1) (order3_add_sub 1
        (by apply order3_quadPoly_mul_of_eq rfl; all_goals ring) h3)
        (by apply order3_quadPoly_mul_of_eq rfl; all_goals ring)
    rcases (isOrderGe3AtZero_quadPoly_iff ..).mp hP3 with
      ⟨_, _, _, _, r3_uu, _, r3_zz, r3_uv, _, _⟩
    refine ⟨cu, du_, dvv, dzz, cuu, duu, funext fun q ↦ ?_, funext fun q ↦ ?_⟩
    · dsimp only [f]; rw [quadPoly_def, selfDualF_def,
        show cvv = cu ^ 2 + du_ / 2 - cuu by dsimp [Cuu] at r3_uu; linear_combination r3_uu,
        show czz = (1 + 2 * cu) ^ 2 / 2 by dsimp [Czz] at r3_zz; linear_combination r3_zz / 2,
        show cuv = 1 / 8 + du_ ^ 2 / 2 - cu ^ 2 by
          dsimp [Cuv] at r3_uv; linear_combination r3_uv / 2,
        show cuz = dzz - 2 * cu - 2 * cu * du_ - 1 / 2 by linear_combination -r1_z / 2,
        show cvz = 4 * cu * du_ + 3 * cu + du_ + 1 - dzz by linear_combination r4_z / 2]; ring
    · dsimp only [g]; rw [quadPoly_def, selfDualG_def,
        show duv = -cu / 2 + 2 * du_ + 3 * cu * du_ - 2 * dvv by linear_combination r7_u / 2,
        show duz = cu + du_ + 4 * cu ^ 2 + 4 * cuu by linear_combination r1_u,
        show dvz = 3 / 4 + du_ ^ 2 + 2 * cu ^ 2 + 3 * cu by linear_combination r7_z / 4]; ring
  · rintro ⟨a, b, r, s, t, w, hf, hg⟩; rw [hf, hg,
      show (fun q : ℝ × ℝ × ℝ ↦ selfDualF a b s t (q.2.1, q.1, q.2.2)) = selfDualFTilde a b s t
        from funext fun ⟨u, v, z⟩ ↦ (selfDual_swap_uv a b r s t w u v z).1.symm,
      show (fun q : ℝ × ℝ × ℝ ↦ selfDualG a b r s t w (q.2.1, q.1, q.2.2)) =
        selfDualGTilde a b r s t w from funext fun ⟨u, v, z⟩ ↦
        (selfDual_swap_uv a b r s t w u v z).2.symm]; exact selfDual_satisfies_pertinent_pdes ..
/-- Parameter injectivity (uniqueness) of `(selfDualF a b s t, selfDualG a b r s t w)`. -/
theorem selfDual_params_unique (a₁ b₁ r₁ s₁ t₁ w₁ a₂ b₂ r₂ s₂ t₂ w₂ : ℝ) :
    (selfDualF a₁ b₁ s₁ t₁ = selfDualF a₂ b₂ s₂ t₂ ∧
      selfDualG a₁ b₁ r₁ s₁ t₁ w₁ = selfDualG a₂ b₂ r₂ s₂ t₂ w₂) ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = r₂ ∧ s₁ = s₂ ∧ t₁ = t₂ ∧ w₁ = w₂ := by
  refine ⟨fun ⟨hf, hg⟩ ↦ ?_, by rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩
  have ha := congrArg (fun F ↦ du F 0) hf; have hb := congrArg (fun G ↦ du G 0) hg
  simp only [selfDualF, selfDualG, du_quadPoly] at ha hb
  have ha' : a₁ = a₂ := by simpa using ha
  have hb' : b₁ = b₂ := by simpa using hb
  subst ha' hb'
  have ht := congrFun hf (1, 0, 0); have hw := congrFun hg (1, 0, 0)
  have hr := congrFun hg (0, 1, 0); have hs := congrFun hg (0, 0, 1)
  simp only [selfDualF_def, selfDualG_def] at ht hw hr hs
  exact ⟨rfl, rfl, by linarith, by linarith, by linarith, by linarith⟩
/-- **Erratum refutation (`selfDualGPaper`)**: with the preprint's `+ 6 a b` in `uv`, the `∂/∂u`
residual of `\eqref{e-7}` at `0` equals `6 a b`, failing `IsPertinentOrderTSR` at `a = b = 1`. -/
theorem selfDualGPaper_fails_pde7 (a b r s t w : ℝ) :
    du (fun q ↦ tsrPde7LHS (selfDualF a b s t) (selfDualGPaper a b r s t w)
        (selfDualFTilde a b s t) (selfDualGTildePaper a b r s t w) q -
      ((selfDualF a b s t q + selfDualGTildePaper a b r s t w q) *
        (selfDualFTilde a b s t q + selfDualGPaper a b r s t w q) + 1)) 0 = 6 * a * b ∧
    ¬ IsPertinentOrderTSR (selfDualF 1 1 s t) (selfDualGPaper 1 1 r s t w)
        (selfDualFTilde 1 1 s t) (selfDualGTildePaper 1 1 r s t w) := by
  have hj (a' b' : ℝ) := hj_pde7 (f := selfDualF a' b' s t) (g := selfDualGPaper a' b' r s t w)
    (fT := selfDualFTilde a' b' s t) (gT := selfDualGTildePaper a' b' r s t w)
    (hj2_quadPoly ..) (hj2_quadPoly ..) (hj2_quadPoly ..) (hj2_quadPoly ..)
  have hdu (a' b' : ℝ) : du (fun q ↦ tsrPde7LHS (selfDualF a' b' s t)
      (selfDualGPaper a' b' r s t w) (selfDualFTilde a' b' s t)
      (selfDualGTildePaper a' b' r s t w) q -
        ((selfDualF a' b' s t q + selfDualGTildePaper a' b' r s t w q) *
          (selfDualFTilde a' b' s t q + selfDualGPaper a' b' r s t w q) + 1)) 0 = 6 * a' * b' :=
    (du_of_lin3 (hj a' b').2.2).trans (by ring)
  refine ⟨hdu a b, fun h ↦ ?_⟩
  have h0 := ((isOrderGe2AtZero_iff_partials (hj 1 1).2.2.differentiableAt).mp
    ((isPertinentOrderTSR_def ..).mp h).2.2.2.2.2.2).2.1; rw [hdu 1 1] at h0; norm_num at h0
/-- Specialization of `(selfDualF, selfDualG, selfDualFTilde, selfDualGTilde)` at
`a = b = t = r = w = 0, s = 1` (lines 508--512). -/
theorem selfDual_special_case (q : ℝ × ℝ × ℝ) :
    selfDualF 0 0 1 0 q = 1 + q.1 * q.2.1 / 8 + q.2.2 ^ 2 / 2 + q.1 * q.2.2 / 2 ∧
    selfDualG 0 0 0 1 0 0 q = q.2.2 + q.2.1 / 2 + q.2.2 ^ 2 + 3 * q.2.1 * q.2.2 / 4 ∧
    selfDualFTilde 0 0 1 0 q = 1 + q.1 * q.2.1 / 8 + q.2.2 ^ 2 / 2 + q.2.1 * q.2.2 / 2 ∧
    selfDualGTilde 0 0 0 1 0 0 q = q.2.2 + q.1 / 2 + q.2.2 ^ 2 + 3 * q.1 * q.2.2 / 4 := by
  rw [selfDualF_def, selfDualG_def, selfDualFTilde_def, selfDualGTilde_def]
  exact ⟨by ring, by ring, by ring, by ring⟩
/-- Nonlinear part (before `+ h.c.`) of the Meljanac realization for `x̂_μ` (lines 515--516). -/
def meljanacNonlinearX (α β : ℝ) (μ : Fin 4) (w : PhaseSpace) : ℝ :=
  let x2 := minkowskiNormSq w.1; let p2 := minkowskiNormSq w.2; let xp := minkowskiDot w.1 w.2
  β ^ 2 / 2 * w.2 μ * xp + α * β / 4 * w.2 μ * x2 + α ^ 2 * β ^ 2 / 16 * w.1 μ * x2 * p2 +
    α ^ 2 * β ^ 2 / 4 * w.1 μ * xp ^ 2 + α * β ^ 3 / 4 * w.1 μ * xp * p2 +
    α * β ^ 3 / 2 * w.2 μ * xp ^ 2 + 3 * α ^ 2 * β ^ 2 / 8 * w.2 μ * x2 * xp
/-- Definitional unfolding of `meljanacNonlinearX`. -/
theorem meljanacNonlinearX_def (α β : ℝ) (μ : Fin 4) (w : PhaseSpace) :
    meljanacNonlinearX α β μ w =
      β ^ 2 / 2 * w.2 μ * minkowskiDot w.1 w.2 + α * β / 4 * w.2 μ * minkowskiNormSq w.1 +
        α ^ 2 * β ^ 2 / 16 * w.1 μ * minkowskiNormSq w.1 * minkowskiNormSq w.2 +
        α ^ 2 * β ^ 2 / 4 * w.1 μ * minkowskiDot w.1 w.2 ^ 2 +
        α * β ^ 3 / 4 * w.1 μ * minkowskiDot w.1 w.2 * minkowskiNormSq w.2 +
        α * β ^ 3 / 2 * w.2 μ * minkowskiDot w.1 w.2 ^ 2 +
        3 * α ^ 2 * β ^ 2 / 8 * w.2 μ * minkowskiNormSq w.1 * minkowskiDot w.1 w.2 := by rfl
/-- Nonlinear part (before `+ h.c.`) of the Meljanac realization for `p̂_μ` (lines 519--520). -/
def meljanacNonlinearP (α β : ℝ) (μ : Fin 4) (w : PhaseSpace) : ℝ :=
  let x2 := minkowskiNormSq w.1; let p2 := minkowskiNormSq w.2; let xp := minkowskiDot w.1 w.2
  α ^ 2 / 2 * w.1 μ * xp + α * β / 4 * w.1 μ * p2 + α ^ 2 * β ^ 2 / 16 * w.2 μ * p2 * x2 +
    α ^ 2 * β ^ 2 / 4 * w.2 μ * xp ^ 2 + α ^ 3 * β / 4 * w.2 μ * xp * x2 +
    α ^ 3 * β / 2 * w.1 μ * xp ^ 2 + 3 * α ^ 2 * β ^ 2 / 8 * w.1 μ * p2 * xp
/-- Definitional unfolding of `meljanacNonlinearP`. -/
theorem meljanacNonlinearP_def (α β : ℝ) (μ : Fin 4) (w : PhaseSpace) :
    meljanacNonlinearP α β μ w =
      α ^ 2 / 2 * w.1 μ * minkowskiDot w.1 w.2 + α * β / 4 * w.1 μ * minkowskiNormSq w.2 +
        α ^ 2 * β ^ 2 / 16 * w.2 μ * minkowskiNormSq w.2 * minkowskiNormSq w.1 +
        α ^ 2 * β ^ 2 / 4 * w.2 μ * minkowskiDot w.1 w.2 ^ 2 +
        α ^ 3 * β / 4 * w.2 μ * minkowskiDot w.1 w.2 * minkowskiNormSq w.1 +
        α ^ 3 * β / 2 * w.1 μ * minkowskiDot w.1 w.2 ^ 2 +
        3 * α ^ 2 * β ^ 2 / 8 * w.1 μ * minkowskiNormSq w.2 * minkowskiDot w.1 w.2 := by rfl
/-- Match between commuting (`+ h.c. = 2 * ·`) Meljanac expressions and `(ansatzX, ansatzP)`. -/
theorem meljanacCommuting_eq_ansatz {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (μ : Fin 4)
    (w : PhaseSpace) : w.1 μ + 2 * meljanacNonlinearX α β μ w =
      ansatzX α β (selfDualF 0 0 1 0) (selfDualG 0 0 0 1 0 0) μ w ∧
    w.2 μ + 2 * meljanacNonlinearP α β μ w =
      ansatzP α β (selfDualFTilde 0 0 1 0) (selfDualGTilde 0 0 0 1 0 0) μ w := by
  rcases selfDual_special_case (phaseInvMap α β w) with ⟨hf, hg, hfT, hgT⟩
  rw [ansatzX_def, ansatzP_def, hf, hg, hfT, hgT, meljanacNonlinearX_def, meljanacNonlinearP_def,
    phaseInvMap_def, phaseU_def, phaseV_def, phaseZ_def]
  exact ⟨by field_simp; ring, by field_simp; ring⟩

/-! ### Exact `f = 1` Solution and Second-Order Expansion (`\label{c-1}`--`\label{c-8}`) -/

/-- Reduction of the first master PDE (`\eqref{e-1}`) at `f = 1` to `-2 g ∂g/∂v + ∂g/∂z = 1`
(line 545). -/
theorem tsrPde1_const_one (g : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    tsrPde1 (fun _ ↦ 1) g q ↔ -2 * g q * dv g q + dz g q = 1 := by
  have h1 := d_const 1 q; change (-2 * (1 : ℝ) * du (fun _ ↦ (1 : ℝ)) q - 2 * g q * dv g q +
      invBracket0 (fun _ ↦ 1) g q + 1 * dz g q + g q * dz (fun _ ↦ 1) q = 1) ↔ _
  rw [invBracket0_def, du_of_lin3 h1, dv_of_lin3 h1, dz_of_lin3 h1]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Open domain `{q | 1 - 2 v - z² > 0}` of the exact `f = 1` square-root solution (line 547). -/
def exactF1Domain : Set (ℝ × ℝ × ℝ) := {q | 0 < 1 - 2 * q.2.1 - q.2.2 ^ 2}
/-- Definitional unfolding of `exactF1Domain`. -/
theorem exactF1Domain_def : exactF1Domain = {q | 0 < 1 - 2 * q.2.1 - q.2.2 ^ 2} := by rfl
/-- Exact smooth `f = 1` solution `g(u, v, z) = (z - √(1 - 2 v - z²)) / 2` of `\eqref{e-1}`
(line 547). -/
def exactF1G (q : ℝ × ℝ × ℝ) : ℝ := (1 / 2) * (q.2.2 - Real.sqrt (1 - 2 * q.2.1 - q.2.2 ^ 2))
/-- Definitional unfolding of `exactF1G`. -/
theorem exactF1G_def (q : ℝ × ℝ × ℝ) :
    exactF1G q = (1 / 2) * (q.2.2 - Real.sqrt (1 - 2 * q.2.1 - q.2.2 ^ 2)) := by rfl
/-- `exactF1Domain` is an open subset of `ℝ × ℝ × ℝ`. -/
theorem isOpen_exactF1Domain : IsOpen exactF1Domain := isOpen_lt continuous_const <|
  (continuous_const.sub (continuous_const.mul (continuous_fst.comp continuous_snd))).sub
    ((continuous_snd.comp continuous_snd).pow 2)
/-- The origin `(0, 0, 0)` belongs to `exactF1Domain`. -/
theorem zero_mem_exactF1Domain : (0 : ℝ × ℝ × ℝ) ∈ exactF1Domain := by
  rw [exactF1Domain_def]; simp
/-- `exactF1G` is smooth (`C^∞`) on `exactF1Domain`. -/
theorem contDiffOn_exactF1G : ContDiffOn ℝ ⊤ exactF1G exactF1Domain :=
  let hv := ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp contDiff_snd).contDiffOn
    (s := exactF1Domain)
  let hz := ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp contDiff_snd).contDiffOn
    (s := exactF1Domain)
  let hΔ := ((contDiffOn_const (c := (1 : ℝ))).sub ((contDiffOn_const (c := (2 : ℝ))).mul hv)).sub
    (hz.pow 2)
  (contDiffOn_const (c := (1 / 2 : ℝ))).mul (hz.sub (hΔ.sqrt fun _ hq ↦ ne_of_gt hq))
private lemma hasFDerivAt_exactF1G {q : ℝ × ℝ × ℝ} (hq : q ∈ exactF1Domain) :
    let s := Real.sqrt (1 - 2 * q.2.1 - q.2.2 ^ 2)
    HasFDerivAt exactF1G (lin3 0 (1 / (2 * s)) ((1 + q.2.2 / s) / 2)) q := by
  intro s; have hs : s ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hΔ : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ 1 - 2 * p.2.1 - p.2.2 ^ 2)
      (lin3 0 (-2) (-2 * q.2.2)) q := d_congr3 (d_sub (d_sub (d_const 1 q) (d_cmul 2 (d_v q)))
    (d_sq (d_z q))) (fun _ ↦ rfl) (by ring) (by ring) (by ring)
  exact d_congr3 (d_cmul (1 / 2 : ℝ) (d_sub (d_z q) (d_sqrt hΔ hq))) exactF1G_def (by ring)
    (by dsimp [s]; field_simp [hs]; ring) (by dsimp [s]; field_simp [hs]; ring)
/-- Exact satisfaction of `tsrPde1 (fun _ ↦ 1) exactF1G q` on `exactF1Domain` (line 547). -/
theorem exactF1G_satisfies_tsrPde1 {q : ℝ × ℝ × ℝ} (hq : q ∈ exactF1Domain) :
    tsrPde1 (fun _ ↦ 1) exactF1G q := by
  have hd := hasFDerivAt_exactF1G hq
  have hs : Real.sqrt (1 - 2 * q.2.1 - q.2.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  rw [tsrPde1_const_one, dv_of_lin3 hd, dz_of_lin3 hd, exactF1G_def]; field_simp [hs]; ring
/-- Pointwise Poisson bracket realization: `(ansatzX α β 1 exactF1G)` satisfies
`{x̂_μ, x̂_ν} = β² M_{μν}` on `{w | phaseInvMap α β w ∈ exactF1Domain}` (`α ≠ 0`). -/
theorem exactF1G_ansatzX_poisson {α β : ℝ} (hα : α ≠ 0) {w : PhaseSpace}
    (hw : phaseInvMap α β w ∈ exactF1Domain) (μ ν : Fin 4) :
    pointwisePoisson (ansatzX α β (fun _ ↦ 1) exactF1G μ)
      (ansatzX α β (fun _ ↦ 1) exactF1G ν) w = β ^ 2 * lorentzTensor w.1 w.2 μ ν := by
  have hf : DifferentiableAt ℝ (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) (phaseInvMap α β w) :=
    differentiableAt_const 1
  have hg : DifferentiableAt ℝ exactF1G (phaseInvMap α β w) :=
    (hasFDerivAt_exactF1G hw).differentiableAt
  rw [pointwisePoisson_ansatzX_ansatzX hα hf hg]
  have hp : tsrPde1LHS (fun _ ↦ 1) exactF1G (phaseInvMap α β w) = 1 :=
    exactF1G_satisfies_tsrPde1 hw
  rw [hp, mul_one]
/-- Second-order Taylor polynomial `g₂(u, v, z) = -1/2 + (v + z)/2 + (v² + z²)/4` of `exactF1G`
at `0` (line 549). -/
def g2F1 : ℝ × ℝ × ℝ → ℝ := quadPoly (-1 / 2) 0 (1 / 2) (1 / 2) 0 (1 / 4) (1 / 4) 0 0 0
/-- Explicit polynomial formula for `g2F1`. -/
theorem g2F1_def (q : ℝ × ℝ × ℝ) :
    g2F1 q = -1 / 2 + (1 / 2) * (q.2.1 + q.2.2) + (1 / 4) * (q.2.1 ^ 2 + q.2.2 ^ 2) := by
  rw [g2F1, quadPoly_def]; ring
/-- `exactF1G` agrees with `g2F1` through second order at `(0, 0, 0)` (line 549). -/
theorem exactF1G_sub_g2F1_order3 : IsOrderGe3AtZero (fun q ↦ exactF1G q - g2F1 q) := by
  let S (q : ℝ × ℝ × ℝ) := Real.sqrt (1 - 2 * q.2.1 - q.2.2 ^ 2)
  have hS0 : S 0 = 1 := by simp [S]
  have hnhds := isOpen_exactF1Domain.mem_nhds zero_mem_exactF1Domain
  have hR {q} (hq : q ∈ exactF1Domain) := d_sub (hasFDerivAt_exactF1G hq)
    (hasFDerivAt_quadPoly (-1 / 2) 0 (1 / 2) (1 / 2) 0 (1 / 4) (1 / 4) 0 0 0 q)
  have hΔ : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ 1 - 2 * p.2.1 - p.2.2 ^ 2) (lin3 0 (-2) 0) 0 :=
    d_congr3 (d_sub (d_sub (d_const 1 0) (d_cmul 2 (d_v 0))) (d_sq (d_z 0)))
      (fun _ ↦ rfl) (by ring) (by ring) (by simp)
  have hdS0 : HasFDerivAt S (lin3 0 (-1) 0) 0 := d_congr3 (d_sqrt hΔ zero_mem_exactF1Domain)
    (fun _ ↦ rfl) (by simp) (by change _ = -2 / (2 * S 0); rw [hS0]; norm_num) (by simp)
  have hdInv : HasFDerivAt (fun p ↦ (S p)⁻¹) (lin3 0 1 0) 0 := hasFDerivAt_lin3
    (((hasDerivAt_id (S 0)).inv (by rw [hS0]; exact one_ne_zero)).hasFDerivAt.comp 0 hdS0)
    fun _ ↦ by simp [lin3_apply, hS0]
  refine ⟨Filter.eventually_of_mem hnhds fun _ hq ↦ (hR hq).differentiableAt,
    by simp [exactF1G_def, g2F1_def]; ring,
    lin3_zero ▸ d_congr3 (hR zero_mem_exactF1Domain) (fun _ ↦ rfl) (by simp)
      (by change 0 = 1 / (2 * S 0) - _; rw [hS0]; norm_num)
      (by change 0 = (1 + 0 / S 0) / 2 - _; rw [hS0]; norm_num),
    (hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds
      fun q hq ↦ by dsimp only [g2F1]; rw [du_of_lin3 (hR hq)]; ring),
    (lin3_zero ▸ d_congr3 (d_sub (d_cmul (1 / 2 : ℝ) hdInv)
      (d_add (d_const (1 / 2 : ℝ) 0) (d_cmul (1 / 2 : ℝ) (d_v 0)))) (fun _ ↦ rfl)
      (by ring) (by ring) (by ring)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds fun q hq ↦ by
        dsimp only [g2F1]; rw [dv_of_lin3 (hR hq)]; change 1 / (2 * S q) - _ = _
        rw [div_eq_mul_inv]; ring),
    (lin3_zero ▸ d_congr3 (d_sub (d_cmul (1 / 2 : ℝ) (d_add (d_const 1 0)
      (d_mul (d_z 0) hdInv))) (d_add (d_const (1 / 2 : ℝ) 0) (d_cmul (1 / 2 : ℝ) (d_z 0))))
      (fun _ ↦ rfl) (by simp) (by simp) (by rw [hS0]; norm_num)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds fun q hq ↦ by
        dsimp only [g2F1]; rw [dz_of_lin3 (hR hq)]; change (1 + q.2.2 / S q) / 2 - _ = _
        rw [div_eq_mul_inv]; ring)⟩
/-- General quadratic polynomial `g̃(u, v, z)` with `a : Fin 10 → ℝ` (line 549). -/
def f1GTilde (a : Fin 10 → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  quadPoly (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9)
/-- Definitional unfolding of `f1GTilde`. -/
theorem f1GTilde_def (a : Fin 10 → ℝ) :
    f1GTilde a = quadPoly (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) := by rfl
/-- Associated `f̃ = 1 + g₂ g̃` satisfying `\eqref{e-3}` identically for `f = 1` (line 550). -/
def f1FTilde (a : Fin 10 → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := 1 + g2F1 q * f1GTilde a q
/-- Definitional unfolding of `f1FTilde`. -/
theorem f1FTilde_def (a : Fin 10 → ℝ) (q : ℝ × ℝ × ℝ) :
    f1FTilde a q = 1 + g2F1 q * f1GTilde a q := by rfl
/-- Repaired 8-equation system (`\label{c-1}`--`\label{c-8}`, with `∓1/2` in Eqs. 7--8). -/
def IsF1CoeffSystem (a : Fin 10 → ℝ) : Prop :=
  a 2 + a 3 = (1 + a 0) ^ 2 ∧ a 7 + a 8 = 2 * a 1 + 2 * a 0 * a 1 ∧
  a 9 + 2 * a 5 - a 2 = 2 * a 2 + 2 * a 0 * a 2 ∧
  a 9 + 2 * a 6 - a 2 = 2 * a 3 + 2 * a 0 * a 3 ∧
  2 * a 1 + a 3 + a 2 / 2 = 1 + 2 * a 0 ∧ 4 * a 4 + a 8 / 2 = -a 0 * a 1 ∧
  2 * a 7 - 2 * a 2 + a 3 / 2 + a 9 / 2 = -1 / 2 + a 0 - a 0 * a 2 + a 0 ^ 2 / 2 ∧
  2 * a 8 + 2 * a 1 - 3 * a 3 / 2 + a 6 = 1 / 2 + a 0 - a 0 * a 3 + a 0 ^ 2 / 2
/-- Definitional unfolding of `IsF1CoeffSystem`. -/
theorem isF1CoeffSystem_def (a : Fin 10 → ℝ) : IsF1CoeffSystem a ↔
    a 2 + a 3 = (1 + a 0) ^ 2 ∧ a 7 + a 8 = 2 * a 1 + 2 * a 0 * a 1 ∧
    a 9 + 2 * a 5 - a 2 = 2 * a 2 + 2 * a 0 * a 2 ∧
    a 9 + 2 * a 6 - a 2 = 2 * a 3 + 2 * a 0 * a 3 ∧
    2 * a 1 + a 3 + a 2 / 2 = 1 + 2 * a 0 ∧ 4 * a 4 + a 8 / 2 = -a 0 * a 1 ∧
    2 * a 7 - 2 * a 2 + a 3 / 2 + a 9 / 2 = -1 / 2 + a 0 - a 0 * a 2 + a 0 ^ 2 / 2 ∧
    2 * a 8 + 2 * a 1 - 3 * a 3 / 2 + a 6 = 1 / 2 + a 0 - a 0 * a 3 + a 0 ^ 2 / 2 := Iff.rfl
/-- Printed 8-equation system (`\label{c-1}`--`\label{c-8}`) omitting `∓1/2` in Eqs. 7--8. -/
def IsF1CoeffSystemPaper (a : Fin 10 → ℝ) : Prop :=
  a 2 + a 3 = (1 + a 0) ^ 2 ∧ a 7 + a 8 = 2 * a 1 + 2 * a 0 * a 1 ∧
  a 9 + 2 * a 5 - a 2 = 2 * a 2 + 2 * a 0 * a 2 ∧
  a 9 + 2 * a 6 - a 2 = 2 * a 3 + 2 * a 0 * a 3 ∧
  2 * a 1 + a 3 + a 2 / 2 = 1 + 2 * a 0 ∧ 4 * a 4 + a 8 / 2 = -a 0 * a 1 ∧
  2 * a 7 - 2 * a 2 + a 3 / 2 + a 9 / 2 = a 0 - a 0 * a 2 + a 0 ^ 2 / 2 ∧
  2 * a 8 + 2 * a 1 - 3 * a 3 / 2 + a 6 = a 0 - a 0 * a 3 + a 0 ^ 2 / 2
/-- Definitional unfolding of `IsF1CoeffSystemPaper`. -/
theorem isF1CoeffSystemPaper_def (a : Fin 10 → ℝ) : IsF1CoeffSystemPaper a ↔
    a 2 + a 3 = (1 + a 0) ^ 2 ∧ a 7 + a 8 = 2 * a 1 + 2 * a 0 * a 1 ∧
    a 9 + 2 * a 5 - a 2 = 2 * a 2 + 2 * a 0 * a 2 ∧
    a 9 + 2 * a 6 - a 2 = 2 * a 3 + 2 * a 0 * a 3 ∧
    2 * a 1 + a 3 + a 2 / 2 = 1 + 2 * a 0 ∧ 4 * a 4 + a 8 / 2 = -a 0 * a 1 ∧
    2 * a 7 - 2 * a 2 + a 3 / 2 + a 9 / 2 = a 0 - a 0 * a 2 + a 0 ^ 2 / 2 ∧
    2 * a 8 + 2 * a 1 - 3 * a 3 / 2 + a 6 = a 0 - a 0 * a 3 + a 0 ^ 2 / 2 := Iff.rfl
private lemma hj2_f1FTilde (a : Fin 10 → ℝ) :
    let jb := qJet2 (-1 / 2) 0 (1 / 2) (1 / 2) 0 (1 / 4) (1 / 4) 0 0 0
    let ja := qJet2 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9)
    HasJet2 (f1FTilde a)
      (jAdd ⟨1, 0, 0, 0⟩ (jMul jb.1 ja.1), jAdd (jMul jb.2.1 ja.1) (jMul jb.1 ja.2.1),
        jAdd (jMul jb.2.2.1 ja.1) (jMul jb.1 ja.2.2.1),
        jAdd (jMul jb.2.2.2 ja.1) (jMul jb.1 ja.2.2.2)) := by
  have hg2 := hj2_quadPoly (-1 / 2) 0 (1 / 2) (1 / 2) 0 (1 / 4) (1 / 4) 0 0 0
  have hga := hj2_quadPoly (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9)
  have hf q : HasFDerivAt (f1FTilde a)
      (lin3 (du g2F1 q * f1GTilde a q + g2F1 q * du (f1GTilde a) q)
        (dv g2F1 q * f1GTilde a q + g2F1 q * dv (f1GTilde a) q)
        (dz g2F1 q * f1GTilde a q + g2F1 q * dz (f1GTilde a) q)) q :=
    d_congr3 (d_add (d_const 1 q) (d_mul (hd_diff (hg2.1.1.differentiable (by simp) q))
      (hd_diff (hga.1.1.differentiable (by simp) q)))) (fun p ↦ (f1FTilde_def a p).symm)
      (by simp [g2F1, f1GTilde]) (by simp [g2F1, f1GTilde]) (by simp [g2F1, f1GTilde])
  refine ⟨hj_add (hj_c 1) (hj_mul hg2.1 hga.1),
    (funext fun q ↦ du_of_lin3 (hf q) : du (f1FTilde a) = _).symm ▸
      hj_add (hj_mul hg2.2.1 hga.1) (hj_mul hg2.1 hga.2.1),
    (funext fun q ↦ dv_of_lin3 (hf q) : dv (f1FTilde a) = _).symm ▸
      hj_add (hj_mul hg2.2.2.1 hga.1) (hj_mul hg2.1 hga.2.2.1),
    (funext fun q ↦ dz_of_lin3 (hf q) : dz (f1FTilde a) = _).symm ▸
      hj_add (hj_mul hg2.2.2.2 hga.1) (hj_mul hg2.1 hga.2.2.2)⟩
/-- **Exact Equivalence for `\eqref{c-1}`--`\label{c-8}`**: `(1, g₂, 1 + g₂ g̃, g̃)` satisfies
all seven master PDEs through pertinent order iff `IsF1CoeffSystem a` holds. -/
theorem f1_expansion_pde_iff (a : Fin 10 → ℝ) :
    IsPertinentOrderTSR (fun _ ↦ 1) g2F1 (f1FTilde a) (f1GTilde a) ↔ IsF1CoeffSystem a := by
  have h1 : HasJet2 (fun _ ↦ (1 : ℝ)) (qJet2 1 0 0 0 0 0 0 0 0 0) :=
    (funext fun q ↦ by simp [quadPoly_def] :
      (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) = quadPoly 1 0 0 0 0 0 0 0 0 0).symm ▸ hj2_quadPoly ..
  have h3 : IsOrderGe3AtZero
      (fun q ↦ tsrPde3LHS (fun _ ↦ 1) g2F1 (f1FTilde a) (f1GTilde a) q - 1) := by
    rw [show (fun q ↦ tsrPde3LHS (fun _ ↦ 1) g2F1 (f1FTilde a) (f1GTilde a) q - 1) =
        quadPoly 0 0 0 0 0 0 0 0 0 0 from funext fun q ↦ by
      change 1 * f1FTilde a q - g2F1 q * f1GTilde a q - 1 = _
      rw [f1FTilde_def, quadPoly_def]; ring]
    exact (isOrderGe3AtZero_quadPoly_iff ..).mpr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [g2F1, f1GTilde] at h1 h3 ⊢
  rw [pertinent124567 h1 (hj2_quadPoly ..) (hj2_f1FTilde a) (hj2_quadPoly ..) h3,
    isF1CoeffSystem_def]
  constructor
  · rintro ⟨_, _, ⟨p4_0, p4_u, p4_v, p4_z⟩, ⟨p5_0, _, _, _⟩, _, ⟨_, p7_u, p7_v, p7_z⟩⟩
    exact ⟨by linear_combination p4_0, by linear_combination p4_u, by linear_combination p4_v,
      by linear_combination p4_z, by linear_combination p4_0 / 2 - 2 * p5_0,
      by linear_combination p7_u, by linear_combination p7_v, by linear_combination p7_z⟩
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, _⟩
    have ha2 : a 2 = 2 * a 0 ^ 2 + 4 * a 1 := by linear_combination 2 * e1 - 2 * e5
    have ha3 : a 3 = -a 0 ^ 2 + 2 * a 0 - 4 * a 1 + 1 := by linear_combination -e1 + 2 * e5
    have ha7 : a 7 = 2 * a 0 * a 1 + 2 * a 1 - a 8 := by linear_combination e2
    have ha4 : a 4 = -a 0 * a 1 / 4 - a 8 / 8 := by linear_combination e6 / 4
    simp only [ha2, ha3, ha7] at e3 e4 e7
    have ha9 : a 9 = -4 * a 0 ^ 3 + 10 * a 0 ^ 2 - 16 * a 0 * a 1 + 12 * a 1 + 4 * a 8 - 2 := by
      linear_combination 2 * e7
    have ha5 : a 5 = 4 * a 0 ^ 3 - 2 * a 0 ^ 2 + 12 * a 0 * a 1 - 2 * a 8 + 1 := by
      linear_combination e3 / 2 - e7
    have ha6 : a 6 = a 0 ^ 3 - 3 * a 0 ^ 2 + 4 * a 0 * a 1 + 3 * a 0 - 8 * a 1 - 2 * a 8 + 2 := by
      linear_combination e4 / 2 - e7
    simp only [ha2, ha3, ha7, ha4, ha9, ha5, ha6]
    refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
      ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
      ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩
/-- Repaired solution at `a₀ = a₁ = a₈ = 0`: `a = ![0, 0, 0, 1, 0, 1, 2, 0, 0, -2]`
(lines 558--565). -/
theorem f1_special_solution (a : Fin 10 → ℝ) :
    let aSol : Fin 10 → ℝ := ![0, 0, 0, 1, 0, 1, 2, 0, 0, -2]
    ((IsF1CoeffSystem a ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 8 = 0) ↔ a = aSol) ∧
    (∀ q, f1GTilde aSol q = q.2.2 + q.2.1 ^ 2 + 2 * q.2.2 ^ 2 - 2 * q.2.1 * q.2.2) ∧
    IsOrderGe3AtZero (fun q ↦ f1FTilde aSol q -
      (1 - q.2.2 / 2 - q.2.1 ^ 2 / 2 - q.2.2 ^ 2 / 2 + 3 * q.2.1 * q.2.2 / 2)) := by
  intro aSol; refine ⟨⟨?_, ?_⟩, fun q ↦ by simp [f1GTilde_def, quadPoly_def, aSol]; ring, ?_⟩
  · rintro ⟨hSys, h0, h1, h8⟩
    rcases (isF1CoeffSystem_def a).mp hSys with ⟨e1, e2, e3, e4, e5, e6, e7, _⟩
    simp only [h0, h1, h8] at e1 e2 e3 e4 e5 e6 e7
    ext i; fin_cases i <;> dsimp only [aSol] <;> norm_num <;> linarith
  · rintro rfl; refine ⟨?_, rfl, rfl, rfl⟩; rw [isF1CoeffSystem_def]; simp [aSol]; norm_num
  · rw [show (fun q : ℝ × ℝ × ℝ ↦ f1FTilde aSol q -
          (1 - q.2.2 / 2 - q.2.1 ^ 2 / 2 - q.2.2 ^ 2 / 2 + 3 * q.2.1 * q.2.2 / 2)) =
        fun q ↦ g2F1 q * f1GTilde aSol q -
          quadPoly 0 0 0 (-1 / 2) 0 (-1 / 2) (-1 / 2) 0 0 (3 / 2) q from
      funext fun q ↦ by simp only [f1FTilde_def, quadPoly_def]; ring]
    apply order3_quadPoly_mul_of_eq rfl
    all_goals first | (simp [aSol]; done) | (simp [aSol]; norm_num)
/-- **Erratum refutation (`f1_paper_solution_fails_pde5_pde7`)**: the preprint's `aP`
(lines 558--564) satisfies `IsF1CoeffSystemPaper`, yet fails `tsrPde5` and `tsrPde7`. -/
theorem f1_paper_solution_fails_pde5_pde7 :
    let aP : Fin 10 → ℝ := ![0, 0, 0, 1, 0, 1 / 2, 3 / 2, 0, 0, -1]
    IsF1CoeffSystemPaper aP ∧
    dv (fun q ↦ tsrPde5LHS (fun _ ↦ 1) g2F1 (f1FTilde aP) (f1GTilde aP) q -
      (f1FTilde aP q + g2F1 q) ^ 2) 0 = -1 / 4 ∧
    dv (fun q ↦ tsrPde7LHS (fun _ ↦ 1) g2F1 (f1FTilde aP) (f1GTilde aP) q -
      ((1 + f1GTilde aP q) * (f1FTilde aP q + g2F1 q) + 1)) 0 = 1 / 2 ∧
    ¬ IsPertinentOrderTSR (fun _ ↦ 1) g2F1 (f1FTilde aP) (f1GTilde aP) := by
  intro aP
  have h1 : HasJet2 (fun _ ↦ (1 : ℝ)) (qJet2 1 0 0 0 0 0 0 0 0 0) :=
    (funext fun q ↦ by simp [quadPoly_def] :
      (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) = quadPoly 1 0 0 0 0 0 0 0 0 0).symm ▸ hj2_quadPoly ..
  have h5 := hj_pde5 (f := fun _ ↦ 1) (g := g2F1) (fT := f1FTilde aP) (gT := f1GTilde aP)
    h1 (hj2_quadPoly ..) (hj2_f1FTilde aP) (hj2_quadPoly ..)
  have h7 := hj_pde7 (f := fun _ ↦ 1) (g := g2F1) (fT := f1FTilde aP) (gT := f1GTilde aP)
    h1 (hj2_quadPoly ..) (hj2_f1FTilde aP) (hj2_quadPoly ..)
  have hv5 : dv (fun q ↦ tsrPde5LHS (fun _ ↦ 1) g2F1 (f1FTilde aP) (f1GTilde aP) q -
      (f1FTilde aP q + g2F1 q) ^ 2) 0 = -1 / 4 :=
    (dv_of_lin3 h5.2.2).trans (by simp [aP]; norm_num)
  refine ⟨by rw [isF1CoeffSystemPaper_def]; simp [aP]; norm_num, hv5,
    (dv_of_lin3 h7.2.2).trans (by simp [aP]; norm_num), fun h ↦ ?_⟩
  have hv5_0 := ((isOrderGe2AtZero_iff_partials h5.2.2.differentiableAt).mp
    ((isPertinentOrderTSR_def ..).mp h).2.2.2.2.1).2.2.1; rw [hv5] at hv5_0; norm_num at hv5_0

end Papers.arxiv_2407_10616

end
