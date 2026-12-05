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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2407_10616.MasterPDEs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classical Phase-Space Realizations and Canonical Rotations for Generalized TSR

Formalization of the exact classical realization families in
`main.tex` (`arXiv:2407.10616v1`), Section 4 (lines 414--476 and
526--541), under standard Lean axioms:

1. Primary, dual, original TSR (`φ₁ = φ₂ = 1`), and Maggiore
   (`φ₁(u) = √(1 - u), φ₂ = 0`) classical solutions of `IsTSRPdeAt`.
2. Canonical phase-space rotation `phaseRot α β ε`, symplectomorphism / Poisson
   morphism property, and both PDE (`rotAnsatz_isTSRPdeAt`) and Poisson-algebra
   (`phaseRotPullback_isTSRPoissonAlgebra`) solution-generating theorems.
3. Classical two-parameter interpolating realization family (`classicalInterpX`, `classicalInterpP`,
   `classicalInterp_isTSRPoissonAlgebra`), recovering primary (`a = 0, ε = 0`), dual
   (`a = 1, ε = π/2`), and symmetric (`a = 1/2, ε = π/4`) specializations.

## Formalization Notes

In `main.tex` (`arXiv:2407.10616v1`), Section 4 (lines 326, 366,
428--476, and 526--541), dual and rotated realizations evaluate `φ₁, φ₂` on the intrinsic invariant
`tsrAnsatzInv` (`v = α² x²` for `\eqref{1.1}` and `β² p̄²` for the rotated family) rather than `u`
(`maggioreDual_fails_literal_u`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10616

open scoped ContDiff Topology

/-! ### Partial-Derivative Calculus Helpers on `(u, v, z)` -/

private def lin3 (a b c : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
  b • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
  c • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
private lemma lin3_apply (a b c : ℝ) (ξ : ℝ × ℝ × ℝ) :
    lin3 a b c ξ = a * ξ.1 + b * ξ.2.1 + c * ξ.2.2 := by simp [lin3, smul_eq_mul]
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
  (show (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) = lin3 0 0 0 from
    DFunLike.ext _ _ fun _ ↦ by simp [lin3_apply]) ▸ hasFDerivAt_const c q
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
private lemma d_comp_u {φ : ℝ → ℝ} (q : ℝ × ℝ × ℝ) (hφ : DifferentiableAt ℝ φ q.1) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ φ p.1) (lin3 (deriv φ q.1) 0 0) q :=
  hasFDerivAt_lin3 (hφ.hasDerivAt.hasFDerivAt.comp q (d_u q)) fun _ ↦ by simp [lin3_apply]; ring
private lemma d_comp_v {φ : ℝ → ℝ} (q : ℝ × ℝ × ℝ) (hφ : DifferentiableAt ℝ φ q.2.1) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ φ p.2.1) (lin3 0 (deriv φ q.2.1) 0) q :=
  hasFDerivAt_lin3 (hφ.hasDerivAt.hasFDerivAt.comp q (d_v q)) fun _ ↦ by simp [lin3_apply]; ring
private lemma d_neg {F : ℝ × ℝ × ℝ → ℝ} {a b c : ℝ} {q} (hF : HasFDerivAt F (lin3 a b c) q) :
    HasFDerivAt (fun p ↦ -F p) (lin3 (-a) (-b) (-c)) q :=
  hasFDerivAt_lin3 hF.neg fun _ ↦ by simp [lin3_apply]; ring

/-! ### Primary, Dual, Original TSR, and Maggiore Classical Realizations -/

/-- Primary classical realization coefficient `f(u, v, z) = φ₁(u)` (`\label{1}`, line 420). -/
def primaryF (φ₁ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := φ₁ q.1
/-- Definitional unfolding of `primaryF`. -/
theorem primaryF_def (φ₁ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : primaryF φ₁ q = φ₁ q.1 := by rfl
/-- Shifted primary coefficient `g_a(u, v, z) = z φ₂(u) + a` (`a = 0` gives line 420). -/
def primaryShiftG (φ₂ : ℝ → ℝ) (a : ℝ) (q : ℝ × ℝ × ℝ) : ℝ := q.2.2 * φ₂ q.1 + a
/-- Definitional unfolding of `primaryShiftG`. -/
theorem primaryShiftG_def (φ₂ : ℝ → ℝ) (a : ℝ) (q : ℝ × ℝ × ℝ) :
    primaryShiftG φ₂ a q = q.2.2 * φ₂ q.1 + a := by rfl
/-- Primary classical realization coefficient `g(u, v, z) = z φ₂(u)` (line 420). -/
def primaryG (φ₂ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := q.2.2 * φ₂ q.1
/-- Definitional unfolding of `primaryG`. -/
theorem primaryG_def (φ₂ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : primaryG φ₂ q = q.2.2 * φ₂ q.1 := by rfl
/-- Shifted primary coefficient `f̃_a(u, v, z) = 1 - a - z φ₂(u)` (`a = 0` gives line 424). -/
def primaryShiftFTilde (φ₂ : ℝ → ℝ) (a : ℝ) (q : ℝ × ℝ × ℝ) : ℝ := 1 - a - q.2.2 * φ₂ q.1
/-- Definitional unfolding of `primaryShiftFTilde`. -/
theorem primaryShiftFTilde_def (φ₂ : ℝ → ℝ) (a : ℝ) (q : ℝ × ℝ × ℝ) :
    primaryShiftFTilde φ₂ a q = 1 - a - q.2.2 * φ₂ q.1 := by rfl
/-- Primary classical realization coefficient `f̃(u, v, z) = 1 - z φ₂(u)` (line 424). -/
def primaryFTilde (φ₂ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := 1 - q.2.2 * φ₂ q.1
/-- Definitional unfolding of `primaryFTilde`. -/
theorem primaryFTilde_def (φ₂ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    primaryFTilde φ₂ q = 1 - q.2.2 * φ₂ q.1 := by rfl
/-- Primary classical realization coefficient `g̃(u, v, z) = -φ₁(u)` (line 424). -/
def primaryGTilde (φ₁ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := -φ₁ q.1
/-- Definitional unfolding of `primaryGTilde`. -/
theorem primaryGTilde_def (φ₁ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : primaryGTilde φ₁ q = -φ₁ q.1 := by rfl
/-- In `\label{1}`, `ansatzX = x φ₁(u) + β² p (x·p) φ₂(u)` and `ansatzP = p - (α/β) x̂`. -/
theorem ansatz_primary_eq {α : ℝ} (hα : α ≠ 0) {β : ℝ} (hβ : β ≠ 0) (φ₁ φ₂ : ℝ → ℝ) (μ : Fin 4)
    (w : PhaseSpace) : ansatzX α β (primaryF φ₁) (primaryG φ₂) μ w =
      w.1 μ * φ₁ (phaseU β w) + β ^ 2 * w.2 μ * minkowskiDot w.1 w.2 * φ₂ (phaseU β w) ∧
    ansatzP α β (primaryFTilde φ₂) (primaryGTilde φ₁) μ w =
      w.2 μ - (α / β) * ansatzX α β (primaryF φ₁) (primaryG φ₂) μ w := by
  rw [ansatzX_def, ansatzP_def, primaryF_def, primaryG_def, primaryFTilde_def, primaryGTilde_def,
    phaseInvMap_def, phaseZ_def]; exact ⟨by field_simp, by field_simp; ring⟩
/-- For every shift `a : ℝ`, the shifted primary realization has `tsrAnsatzInv = u`. -/
@[simp] theorem tsrAnsatzInv_primaryShift (φ₁ φ₂ : ℝ → ℝ) (a u v z : ℝ) :
    tsrAnsatzInv (primaryF φ₁) (primaryShiftG φ₂ a) (primaryShiftFTilde φ₂ a)
      (primaryGTilde φ₁) (u, v, z) = u := by
  rw [tsrAnsatzInv_def, primaryF_def, primaryShiftG_def, primaryShiftFTilde_def,
    primaryGTilde_def]; ring
/-- The primary classical realization has intrinsic invariant `tsrAnsatzInv = u`. -/
@[simp] theorem tsrAnsatzInv_primary (φ₁ φ₂ : ℝ → ℝ) (u v z : ℝ) :
    tsrAnsatzInv (primaryF φ₁) (primaryG φ₂) (primaryFTilde φ₂) (primaryGTilde φ₁) (u, v, z) =
      u := by
  rw [tsrAnsatzInv_def, primaryF_def, primaryG_def, primaryFTilde_def, primaryGTilde_def]; ring
private lemma invBracket0_lin3 {F G : ℝ × ℝ × ℝ → ℝ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} {q}
    (hF : HasFDerivAt F (lin3 a₁ b₁ c₁) q) (hG : HasFDerivAt G (lin3 a₂ b₂ c₂) q) :
    invBracket0 F G q = 4 * q.2.2 * (b₁ * a₂ - a₁ * b₂) + 2 * q.2.1 * (b₁ * c₂ - c₁ * b₂) +
      2 * q.1 * (c₁ * a₂ - a₁ * c₂) := by
  rw [invBracket0_def, du_of_lin3 hF, dv_of_lin3 hF, dz_of_lin3 hF, du_of_lin3 hG, dv_of_lin3 hG,
    dz_of_lin3 hG]
private lemma tsrPde1LHS_eq (f g q) : tsrPde1LHS f g q =
    -2 * f q * du f q - 2 * g q * dv g q + invBracket0 f g q + f q * dz g q + g q * dz f q := rfl
private lemma tsrPde1_iff (f g q) : tsrPde1 f g q ↔ tsrPde1LHS f g q = 1 := Iff.rfl
private lemma tsrPde2LHS_eq (fT gT q) : tsrPde2LHS fT gT q = -2 * fT q * dv fT q -
    2 * gT q * du gT q - invBracket0 fT gT q + fT q * dz gT q + gT q * dz fT q := rfl
private lemma tsrPde2_iff (fT gT q) : tsrPde2 fT gT q ↔ tsrPde2LHS fT gT q = 1 := Iff.rfl
private lemma tsrPde3LHS_eq (f g fT gT q) :
    tsrPde3LHS f g fT gT q = f q * fT q - g q * gT q := rfl
private lemma tsrPde3_iff (f g fT gT φ₁ q) :
    tsrPde3 f g fT gT φ₁ q ↔ tsrPde3LHS f g fT gT q = φ₁ := Iff.rfl
private lemma tsrPde4LHS_eq (f g fT gT q) : tsrPde4LHS f g fT gT q = 2 * fT q * dv f q -
    2 * g q * dv gT q + invBracket0 f gT q + f q * dz gT q - gT q * dz f q := rfl
private lemma tsrPde4_iff (f g fT gT φ₂ q) :
    tsrPde4 f g fT gT φ₂ q ↔ tsrPde4LHS f g fT gT q = (f q + gT q) ^ 2 * φ₂ := Iff.rfl
private lemma tsrPde5LHS_eq (f g fT gT q) : tsrPde5LHS f g fT gT q = 2 * f q * du fT q -
    2 * gT q * du g q - invBracket0 fT g q + fT q * dz g q - g q * dz fT q := rfl
private lemma tsrPde5_iff (f g fT gT φ₂ q) :
    tsrPde5 f g fT gT φ₂ q ↔ tsrPde5LHS f g fT gT q = (fT q + g q) ^ 2 * φ₂ := Iff.rfl
private lemma tsrPde6LHS_eq (f g fT gT q) : tsrPde6LHS f g fT gT q = -2 * gT q * du f q -
    2 * g q * dv fT q + invBracket0 f fT q + f q * dz fT q + fT q * dz f q := rfl
private lemma tsrPde6_iff (f g fT gT φ₂ q) : tsrPde6 f g fT gT φ₂ q ↔
    tsrPde6LHS f g fT gT q = (f q + gT q) * (fT q + g q) * φ₂ - 1 := Iff.rfl
private lemma tsrPde7LHS_eq (f g fT gT q) : tsrPde7LHS f g fT gT q = 2 * f q * du gT q +
    2 * fT q * dv g q + invBracket0 g gT q - g q * dz gT q - gT q * dz g q := rfl
private lemma tsrPde7_iff (f g fT gT φ₂ q) : tsrPde7 f g fT gT φ₂ q ↔
    tsrPde7LHS f g fT gT q = (f q + gT q) * (fT q + g q) * φ₂ + 1 := Iff.rfl
private lemma pde_lin3_close {f g fT gT : ℝ × ℝ × ℝ → ℝ} {φ₁Val φ₂Val : ℝ} {q : ℝ × ℝ × ℝ}
    {af bf cf ag bg cg afT bfT cfT agT bgT cgT : ℝ}
    (hf : HasFDerivAt f (lin3 af bf cf) q) (hg : HasFDerivAt g (lin3 ag bg cg) q)
    (hfT : HasFDerivAt fT (lin3 afT bfT cfT) q) (hgT : HasFDerivAt gT (lin3 agT bgT cgT) q)
    (h1 : -2 * f q * af - 2 * g q * bg + invBracket0 f g q + f q * cg + g q * cf = 1)
    (h2 : -2 * fT q * bfT - 2 * gT q * agT - invBracket0 fT gT q + fT q * cgT + gT q * cfT = 1)
    (h3 : f q * fT q - g q * gT q = φ₁Val)
    (h4 : 2 * fT q * bf - 2 * g q * bgT + invBracket0 f gT q + f q * cgT -
      gT q * cf = (f q + gT q) ^ 2 * φ₂Val)
    (h5 : 2 * f q * afT - 2 * gT q * ag - invBracket0 fT g q + fT q * cg -
      g q * cfT = (fT q + g q) ^ 2 * φ₂Val)
    (h6 : -2 * gT q * af - 2 * g q * bfT + invBracket0 f fT q + f q * cfT +
      fT q * cf = (f q + gT q) * (fT q + g q) * φ₂Val - 1)
    (h7 : 2 * f q * agT + 2 * fT q * bg + invBracket0 g gT q - g q * cgT -
      gT q * cg = (f q + gT q) * (fT q + g q) * φ₂Val + 1) :
    IsTSRPdeAt f g fT gT φ₁Val φ₂Val q := by
  rw [isTSRPdeAt_def, tsrPde1_iff, tsrPde2_iff, tsrPde3_iff, tsrPde4_iff, tsrPde5_iff,
    tsrPde6_iff, tsrPde7_iff, tsrPde1LHS_eq, tsrPde2LHS_eq, tsrPde3LHS_eq, tsrPde4LHS_eq,
    tsrPde5LHS_eq, tsrPde6LHS_eq, tsrPde7LHS_eq, du_of_lin3 hf, dv_of_lin3 hf, dz_of_lin3 hf,
    du_of_lin3 hg, dv_of_lin3 hg, dz_of_lin3 hg, du_of_lin3 hfT, dv_of_lin3 hfT,
    dz_of_lin3 hfT, du_of_lin3 hgT, dv_of_lin3 hgT, dz_of_lin3 hgT]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
/-- The shifted primary realization satisfies `IsTSRPdeAt` for any `a : ℝ`. -/
theorem primaryShift_isTSRPdeAt {φ₁ φ₂ : ℝ → ℝ} {u : ℝ}
    (hφ₁ : DifferentiableAt ℝ φ₁ u) (hφ₂ : DifferentiableAt ℝ φ₂ u)
    (hJ : 1 + 2 * φ₁ u * deriv φ₁ u = (φ₁ u - 2 * u * deriv φ₁ u) * φ₂ u) (a v z : ℝ) :
    IsTSRPdeAt (primaryF φ₁) (primaryShiftG φ₂ a) (primaryShiftFTilde φ₂ a)
      (primaryGTilde φ₁) (φ₁ u) (φ₂ u) (u, v, z) := by
  let q : ℝ × ℝ × ℝ := (u, v, z); have hu₁ := d_comp_u q hφ₁; have hu₂ := d_comp_u q hφ₂
  have hf := (funext (primaryF_def φ₁)).symm ▸ hu₁
  have hg := (funext (primaryShiftG_def φ₂ a)).symm ▸ d_add (d_mul (d_z q) hu₂) (d_const a q)
  have hfT := (funext (primaryShiftFTilde_def φ₂ a)).symm ▸
    d_sub (d_const (1 - a) q) (d_mul (d_z q) hu₂)
  have hgT := (funext (primaryGTilde_def φ₁)).symm ▸ d_neg hu₁
  refine pde_lin3_close hf hg hfT hgT ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [invBracket0_lin3 hf hg, invBracket0_lin3 hfT hgT, invBracket0_lin3 hf hgT,
      invBracket0_lin3 hfT hg, invBracket0_lin3 hf hfT, invBracket0_lin3 hg hgT,
      primaryF_def, primaryShiftG_def, primaryShiftFTilde_def, primaryGTilde_def, q]
  exacts [by linear_combination -hJ, by linear_combination -hJ, by ring, by ring, by ring,
    by linear_combination hJ, by linear_combination -hJ]
/-- Primary classical realization theorem (`\label{1}`, lines 415--425). -/
theorem primary_isTSRPdeAt {φ₁ φ₂ : ℝ → ℝ} {u : ℝ}
    (hφ₁ : DifferentiableAt ℝ φ₁ u) (hφ₂ : DifferentiableAt ℝ φ₂ u)
    (hJ : 1 + 2 * φ₁ u * deriv φ₁ u = (φ₁ u - 2 * u * deriv φ₁ u) * φ₂ u) (v z : ℝ) :
    IsTSRPdeAt (primaryF φ₁) (primaryG φ₂) (primaryFTilde φ₂) (primaryGTilde φ₁)
      (φ₁ u) (φ₂ u) (u, v, z) := by
  rw [show primaryG φ₂ = primaryShiftG φ₂ 0 from funext fun _ ↦ (add_zero _).symm,
    show primaryFTilde φ₂ = primaryShiftFTilde φ₂ 0 from
      funext fun p ↦ by simp [primaryFTilde_def, primaryShiftFTilde_def]]
  exact primaryShift_isTSRPdeAt hφ₁ hφ₂ hJ 0 v z
/-- Dual classical realization coefficient `f(u, v, z) = 1 - z φ₂(v)`. -/
def dualF (φ₂ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := 1 - q.2.2 * φ₂ q.2.1
/-- Definitional unfolding of `dualF`. -/
theorem dualF_def (φ₂ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : dualF φ₂ q = 1 - q.2.2 * φ₂ q.2.1 := by rfl
/-- Dual classical realization coefficient `g(u, v, z) = -φ₁(v)` (line 437). -/
def dualG (φ₁ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := -φ₁ q.2.1
/-- Definitional unfolding of `dualG`. -/
theorem dualG_def (φ₁ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : dualG φ₁ q = -φ₁ q.2.1 := by rfl
/-- Dual classical realization coefficient `f̃(u, v, z) = φ₁(v)` (line 433). -/
def dualFTilde (φ₁ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := φ₁ q.2.1
/-- Definitional unfolding of `dualFTilde`. -/
theorem dualFTilde_def (φ₁ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : dualFTilde φ₁ q = φ₁ q.2.1 := by rfl
/-- Dual classical realization coefficient `g̃(u, v, z) = z φ₂(v)` (line 433). -/
def dualGTilde (φ₂ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := q.2.2 * φ₂ q.2.1
/-- Definitional unfolding of `dualGTilde`. -/
theorem dualGTilde_def (φ₂ : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : dualGTilde φ₂ q = q.2.2 * φ₂ q.2.1 := by rfl
/-- In `\label{1.1}`, `ansatzP = p φ₁(v) + α² x (x·p) φ₂(v)` and `ansatzX = x - (β/α) p̂`. -/
theorem ansatz_dual_eq {α : ℝ} (hα : α ≠ 0) {β : ℝ} (hβ : β ≠ 0) (φ₁ φ₂ : ℝ → ℝ) (μ : Fin 4)
    (w : PhaseSpace) : ansatzP α β (dualFTilde φ₁) (dualGTilde φ₂) μ w =
      w.2 μ * φ₁ (phaseV α w) + α ^ 2 * w.1 μ * minkowskiDot w.1 w.2 * φ₂ (phaseV α w) ∧
    ansatzX α β (dualF φ₂) (dualG φ₁) μ w =
      w.1 μ - (β / α) * ansatzP α β (dualFTilde φ₁) (dualGTilde φ₂) μ w := by
  rw [ansatzX_def, ansatzP_def, dualF_def, dualG_def, dualFTilde_def, dualGTilde_def,
    phaseInvMap_def, phaseZ_def]; exact ⟨by field_simp, by field_simp; ring⟩
/-- The dual classical realization has intrinsic invariant `tsrAnsatzInv = v`. -/
@[simp] theorem tsrAnsatzInv_dual (φ₁ φ₂ : ℝ → ℝ) (u v z : ℝ) :
    tsrAnsatzInv (dualF φ₂) (dualG φ₁) (dualFTilde φ₁) (dualGTilde φ₂) (u, v, z) = v := by
  rw [tsrAnsatzInv_def, dualF_def, dualG_def, dualFTilde_def, dualGTilde_def]; ring
/-- Dual realization theorem (`\label{1.1}`, lines 428--438) with values `(φ₁ v, φ₂ v)`. -/
theorem dual_isTSRPdeAt {φ₁ φ₂ : ℝ → ℝ} {v : ℝ}
    (hφ₁ : DifferentiableAt ℝ φ₁ v) (hφ₂ : DifferentiableAt ℝ φ₂ v)
    (hJ : 1 + 2 * φ₁ v * deriv φ₁ v = (φ₁ v - 2 * v * deriv φ₁ v) * φ₂ v) (u z : ℝ) :
    IsTSRPdeAt (dualF φ₂) (dualG φ₁) (dualFTilde φ₁) (dualGTilde φ₂) (φ₁ v) (φ₂ v) (u, v, z) := by
  let q : ℝ × ℝ × ℝ := (u, v, z); have hv₁ := d_comp_v q hφ₁; have hv₂ := d_comp_v q hφ₂
  have hf := (funext (dualF_def φ₂)).symm ▸ d_sub (d_const 1 q) (d_mul (d_z q) hv₂)
  have hg := (funext (dualG_def φ₁)).symm ▸ d_neg hv₁
  have hfT := (funext (dualFTilde_def φ₁)).symm ▸ hv₁
  have hgT := (funext (dualGTilde_def φ₂)).symm ▸ d_mul (d_z q) hv₂
  refine pde_lin3_close hf hg hfT hgT ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [invBracket0_lin3 hf hg, invBracket0_lin3 hfT hgT, invBracket0_lin3 hf hgT,
      invBracket0_lin3 hfT hg, invBracket0_lin3 hf hfT, invBracket0_lin3 hg hgT,
      dualF_def, dualG_def, dualFTilde_def, dualGTilde_def, q]
  exacts [by linear_combination -hJ, by linear_combination -hJ, by ring, by ring, by ring,
    by linear_combination hJ, by linear_combination -hJ]
/-- Original TSR primary realization (`φ₁ = 1, φ₂ = 1`, lines 441--448). -/
theorem origPrimary_isTSRPdeAt (q : ℝ × ℝ × ℝ) :
    IsTSRPdeAt (fun _ ↦ 1) (fun p ↦ p.2.2) (fun p ↦ 1 - p.2.2) (fun _ ↦ -1) 1 1 q := by
  have h := primary_isTSRPdeAt (φ₁ := fun _ ↦ 1) (φ₂ := fun _ ↦ 1) (u := q.1)
    (differentiableAt_const 1) (differentiableAt_const 1) (by simp) q.2.1 q.2.2
  rwa [show primaryG (fun _ ↦ (1 : ℝ)) = fun p ↦ p.2.2 from funext fun _ ↦ mul_one _,
    show primaryFTilde (fun _ ↦ (1 : ℝ)) = fun p ↦ 1 - p.2.2 from
      funext fun p ↦ by rw [primaryFTilde_def, mul_one]] at h
/-- Original TSR dual realization (`φ₁ = 1, φ₂ = 1`, lines 450--458). -/
theorem origDual_isTSRPdeAt (q : ℝ × ℝ × ℝ) :
    IsTSRPdeAt (fun p ↦ 1 - p.2.2) (fun _ ↦ -1) (fun _ ↦ 1) (fun p ↦ p.2.2) 1 1 q := by
  have h := dual_isTSRPdeAt (φ₁ := fun _ ↦ 1) (φ₂ := fun _ ↦ 1) (v := q.2.1)
    (differentiableAt_const 1) (differentiableAt_const 1) (by simp) q.1 q.2.2
  rwa [show dualF (fun _ ↦ (1 : ℝ)) = fun p ↦ 1 - p.2.2 from
      funext fun p ↦ by rw [dualF_def, mul_one],
    show dualGTilde (fun _ ↦ (1 : ℝ)) = fun p ↦ p.2.2 from funext fun _ ↦ mul_one _] at h
private lemma maggiore_jacobi {ξ : ℝ} (hξ : ξ < 1) :
    DifferentiableAt ℝ (fun x ↦ Real.sqrt (1 - x)) ξ ∧
      1 + 2 * Real.sqrt (1 - ξ) * deriv (fun x ↦ Real.sqrt (1 - x)) ξ =
        (Real.sqrt (1 - ξ) - 2 * ξ * deriv (fun x ↦ Real.sqrt (1 - x)) ξ) * 0 := by
  have hd : HasDerivAt (fun x ↦ Real.sqrt (1 - x)) (-1 / (2 * Real.sqrt (1 - ξ))) ξ :=
    (show (1 : ℝ) / (2 * Real.sqrt (1 - ξ)) * (0 - 1) = -1 / (2 * Real.sqrt (1 - ξ)) by ring) ▸
      ((Real.hasDerivAt_sqrt (sub_pos.mpr hξ).ne').comp ξ
        ((hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_id ξ)))
  have hs : Real.sqrt (1 - ξ) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hξ)).ne'
  exact ⟨hd.differentiableAt, by rw [hd.deriv]; field_simp [hs]; ring⟩
/-- Maggiore primary classical realization (`φ₁(u) = √(1 - u), φ₂ = 0`, lines 461--468). -/
theorem maggiorePrimary_isTSRPdeAt {u : ℝ} (hu : u < 1) (v z : ℝ) :
    IsTSRPdeAt (fun q ↦ Real.sqrt (1 - q.1)) (fun _ ↦ 0) (fun _ ↦ 1)
      (fun q ↦ -Real.sqrt (1 - q.1)) (Real.sqrt (1 - u)) 0 (u, v, z) := by
  have h := primary_isTSRPdeAt (φ₁ := fun x ↦ Real.sqrt (1 - x)) (φ₂ := fun _ ↦ 0) (u := u)
    (maggiore_jacobi hu).1 (differentiableAt_const 0) (maggiore_jacobi hu).2 v z
  rwa [show primaryG (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ mul_zero _,
    show primaryFTilde (fun _ ↦ (0 : ℝ)) = fun _ ↦ 1 from
      funext fun p ↦ by rw [primaryFTilde_def, mul_zero, sub_zero]] at h
/-- Maggiore dual classical realization (`φ₁(v) = √(1 - v), φ₂ = 0`, lines 469--476). -/
theorem maggioreDual_isTSRPdeAt {v : ℝ} (hv : v < 1) (u z : ℝ) :
    IsTSRPdeAt (fun _ ↦ 1) (fun q ↦ -Real.sqrt (1 - q.2.1))
      (fun q ↦ Real.sqrt (1 - q.2.1)) (fun _ ↦ 0) (Real.sqrt (1 - v)) 0 (u, v, z) := by
  have h := dual_isTSRPdeAt (φ₁ := fun x ↦ Real.sqrt (1 - x)) (φ₂ := fun _ ↦ 0) (v := v)
    (maggiore_jacobi hv).1 (differentiableAt_const 0) (maggiore_jacobi hv).2 u z
  rwa [show dualF (fun _ ↦ (0 : ℝ)) = fun _ ↦ 1 from
      funext fun p ↦ by rw [dualF_def, mul_zero, sub_zero],
    show dualGTilde (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ mul_zero _] at h
private lemma phaseInvMap_maggioreWitness :
    phaseInvMap 1 1 (![0, Real.sqrt 3 / 2, 0, 0], 0) = (0, 3 / 4, 0) := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [phaseInvMap_def, phaseU_def, phaseV_def, phaseZ_def, minkowskiNormSq_zero,
    minkowskiDot_zero_right, minkowskiNormSq_def, minkowskiDot_def, Fin.sum_univ_four]
  refine Prod.ext (by norm_num) (Prod.ext ?_ (by norm_num))
  simp [minkowskiSign_zero, minkowskiSign_one, minkowskiSign_two, minkowskiSign_three]
  linear_combination (1 / 4) * hsq
/-- Counterexample on the Maggiore dual realization (lines 469--476): `tsrPde3LHS` equals
`√(1 - v) = 1 / 2` rather than `√(1 - u) = 1` at `w = (![0, √3 / 2, 0, 0], 0)`. -/
theorem maggioreDual_fails_literal_u : ∃ w : PhaseSpace, phaseInvMap 1 1 w = (0, 3 / 4, 0) ∧
      tsrPde3LHS (fun _ ↦ 1) (fun q ↦ -Real.sqrt (1 - q.2.1))
        (fun q ↦ Real.sqrt (1 - q.2.1)) (fun _ ↦ 0) (phaseInvMap 1 1 w) = 1 / 2 ∧
      ¬ tsrPde3 (fun _ ↦ 1) (fun q ↦ -Real.sqrt (1 - q.2.1))
        (fun q ↦ Real.sqrt (1 - q.2.1)) (fun _ ↦ 0)
        (Real.sqrt (1 - (phaseInvMap 1 1 w).1)) (phaseInvMap 1 1 w) := by
  have h4 : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by norm_num
  refine ⟨(![0, Real.sqrt 3 / 2, 0, 0], 0), phaseInvMap_maggioreWitness, ?_, ?_⟩
  · rw [tsrPde3LHS_eq, phaseInvMap_maggioreWitness, one_mul, mul_zero, sub_zero, h4,
      Real.sqrt_sq (by norm_num)]
  · change ¬ tsrPde3LHS _ _ _ _ _ = _
    rw [tsrPde3LHS_eq, phaseInvMap_maggioreWitness, one_mul, mul_zero, sub_zero, sub_zero,
      Real.sqrt_one, h4, Real.sqrt_sq (by norm_num)]; norm_num

/-! ### Canonical Phase-Space Rotation, Solution-Generating Symmetry, and Interpolating Family -/
/-- Canonical phase-space rotation `(x, p) ↦ (x̄, p̄)` (`\label{1.2}`, line 538). -/
def phaseRot (α β ε : ℝ) (w : PhaseSpace) : PhaseSpace :=
  (fun μ ↦ Real.cos ε * w.1 μ - (β / α) * Real.sin ε * w.2 μ,
    fun μ ↦ Real.cos ε * w.2 μ + (α / β) * Real.sin ε * w.1 μ)
/-- Definitional unfolding of `phaseRot`. -/
theorem phaseRot_def (α β ε : ℝ) (w : PhaseSpace) : phaseRot α β ε w =
    (fun μ ↦ Real.cos ε * w.1 μ - (β / α) * Real.sin ε * w.2 μ,
      fun μ ↦ Real.cos ε * w.2 μ + (α / β) * Real.sin ε * w.1 μ) := by rfl
/-- Zero-angle identity `phaseRot α β 0 w = w`. -/
@[simp] theorem phaseRot_zero (α β : ℝ) (w : PhaseSpace) : phaseRot α β 0 w = w := by
  rw [phaseRot_def]; exact Prod.ext (funext fun μ ↦ by simp) (funext fun μ ↦ by simp)
/-- Inversion `phaseRot α β (-ε) (phaseRot α β ε w) = w` for `α ≠ 0, β ≠ 0`. -/
theorem phaseRot_neg_comp {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ε : ℝ) (w : PhaseSpace) :
    phaseRot α β (-ε) (phaseRot α β ε w) = w := by
  have hc := Real.cos_sq_add_sin_sq ε; rw [phaseRot_def, phaseRot_def]
  refine Prod.ext (funext fun μ ↦ ?_) (funext fun μ ↦ ?_) <;>
    simp only [Real.cos_neg, Real.sin_neg] <;> field_simp
  · linear_combination α * w.1 μ * hc
  · linear_combination β * w.2 μ * hc
private def phaseRotCLM (α β ε : ℝ) : PhaseSpace →L[ℝ] PhaseSpace :=
  (Real.cos ε • ContinuousLinearMap.fst ℝ Spacetime Spacetime -
    (β / α * Real.sin ε) • ContinuousLinearMap.snd ℝ Spacetime Spacetime).prod
    (Real.cos ε • ContinuousLinearMap.snd ℝ Spacetime Spacetime +
      (α / β * Real.sin ε) • ContinuousLinearMap.fst ℝ Spacetime Spacetime)
private lemma coe_phaseRotCLM (α β ε : ℝ) :
    (phaseRotCLM α β ε : PhaseSpace → PhaseSpace) = phaseRot α β ε :=
  funext fun _ ↦ Prod.ext (funext fun _ ↦ by simp [phaseRot_def, phaseRotCLM, mul_assoc])
    (funext fun _ ↦ by simp [phaseRot_def, phaseRotCLM, mul_assoc])
/-- Smoothness (`C^∞`) of `phaseRot α β ε`. -/
theorem contDiff_phaseRot (α β ε : ℝ) : ContDiff ℝ ⊤ (phaseRot α β ε) :=
  coe_phaseRotCLM α β ε ▸ (phaseRotCLM α β ε).contDiff
private lemma fderiv_comp_phaseRot {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ε : ℝ)
    (F : PhaseSpace → ℝ) (w : PhaseSpace) : fderiv ℝ (F ∘ phaseRot α β ε) w =
      (fderiv ℝ F (phaseRot α β ε w)).comp (phaseRotCLM α β ε) := by
  have hrot u : HasFDerivAt (phaseRot α β ε) (phaseRotCLM α β ε) u :=
    coe_phaseRotCLM α β ε ▸ (phaseRotCLM α β ε).hasFDerivAt
  have hinv u : HasFDerivAt (phaseRot α β (-ε)) (phaseRotCLM α β (-ε)) u :=
    coe_phaseRotCLM α β (-ε) ▸ (phaseRotCLM α β (-ε)).hasFDerivAt
  by_cases hF : DifferentiableAt ℝ F (phaseRot α β ε w)
  · exact (hF.hasFDerivAt.comp w (hrot w)).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (F ∘ phaseRot α β ε) w := fun hc ↦ hF <| by
      have heq : (F ∘ phaseRot α β ε) ∘ phaseRot α β (-ε) = F :=
        funext fun y ↦ congrArg F (by simpa using phaseRot_neg_comp hα hβ (-ε) y)
      rw [← heq]; exact ((show DifferentiableAt ℝ (F ∘ phaseRot α β ε) _ by
        simpa [phaseRot_neg_comp hα hβ ε w] using hc).hasFDerivAt.comp _
        (hinv _)).differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hF,
      ContinuousLinearMap.zero_comp]
/-- Invariance of the classical Lorentz tensor `M_{μν}` under `phaseRot`. -/
theorem lorentzTensor_phaseRot {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ε : ℝ) (w : PhaseSpace) :
    lorentzTensor (phaseRot α β ε w).1 (phaseRot α β ε w).2 = lorentzTensor w.1 w.2 := by
  have hc := Real.cos_sq_add_sin_sq ε; ext μ ν
  rw [lorentzTensor_def, lorentzTensor_def, phaseRot_def]; dsimp only; field_simp
  linear_combination α * β * (w.1 μ * w.2 ν - w.1 ν * w.2 μ) * hc
/-- `phaseRot α β ε` is a canonical symplectomorphism / Poisson morphism on `PhaseSpace`. -/
theorem pointwisePoisson_comp_phaseRot {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ε : ℝ)
    (F G : PhaseSpace → ℝ) (w : PhaseSpace) : pointwisePoisson (F ∘ phaseRot α β ε)
      (G ∘ phaseRot α β ε) w = pointwisePoisson F G (phaseRot α β ε w) := by
  have hc := Real.cos_sq_add_sin_sq ε
  have heX μ : phaseRotCLM α β ε (Pi.single μ 1, 0) =
      Real.cos ε • ((Pi.single μ 1, 0) : PhaseSpace) +
        (α / β * Real.sin ε) • ((0, Pi.single μ 1) : PhaseSpace) := by ext <;> simp [phaseRotCLM]
  have heP μ : phaseRotCLM α β ε (0, Pi.single μ 1) =
      -(β / α * Real.sin ε) • ((Pi.single μ 1, 0) : PhaseSpace) +
        Real.cos ε • ((0, Pi.single μ 1) : PhaseSpace) := by ext <;> simp [phaseRotCLM]
  rw [pointwisePoisson_def, pointwisePoisson_def]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [partialX_def, partialP_def, fderiv_comp_phaseRot hα hβ ε,
    ContinuousLinearMap.comp_apply, heX μ, heP μ, map_add, map_smul, smul_eq_mul]; field_simp
  linear_combination α * β * minkowskiSign μ * (fderiv ℝ F (phaseRot α β ε w) (Pi.single μ 1, 0) *
    fderiv ℝ G (phaseRot α β ε w) (0, Pi.single μ 1) - fderiv ℝ F (phaseRot α β ε w)
      (0, Pi.single μ 1) * fderiv ℝ G (phaseRot α β ε w) (Pi.single μ 1, 0)) * hc
private lemma smoothPhaseFun_ext_of_mem {Ω : Set PhaseSpace} {F G : SmoothPhaseFun Ω}
    (h : ∀ w ∈ Ω, F w = G w) : F = G := by
  ext w; by_cases hw : w ∈ Ω
  · exact h w hw
  · rw [F.eq_zero_of_not_mem hw, G.eq_zero_of_not_mem hw]
private lemma canonicalPoissonBracket_eq_of_mem {Ω : Set PhaseSpace} (hΩ : IsOpen Ω)
    {F G H : SmoothPhaseFun Ω} {f g : PhaseSpace → ℝ}
    (hf : ∀ w ∈ Ω, F w = f w) (hg : ∀ w ∈ Ω, G w = g w)
    (hfg : ∀ w ∈ Ω, pointwisePoisson f g w = H w) : canonicalPoissonBracket Ω hΩ F G = H :=
  smoothPhaseFun_ext_of_mem fun w hw ↦ by
    rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw, ← hfg w hw]
    simp_rw [pointwisePoisson_def, partialX_def, partialP_def,
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) hf).fderiv_eq,
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) hg).fderiv_eq]
/-- Induced linear transformation on `(u, v, z)` under `phaseRot`. -/
def rotInvMap (ε : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 * Real.cos ε ^ 2 + q.2.1 * Real.sin ε ^ 2 + 2 * q.2.2 * Real.sin ε * Real.cos ε,
    q.2.1 * Real.cos ε ^ 2 + q.1 * Real.sin ε ^ 2 - 2 * q.2.2 * Real.sin ε * Real.cos ε,
    q.2.2 * (Real.cos ε ^ 2 - Real.sin ε ^ 2) + (q.2.1 - q.1) * Real.sin ε * Real.cos ε)
/-- Definitional unfolding of `rotInvMap`. -/
theorem rotInvMap_def (ε : ℝ) (q : ℝ × ℝ × ℝ) : rotInvMap ε q =
    (q.1 * Real.cos ε ^ 2 + q.2.1 * Real.sin ε ^ 2 + 2 * q.2.2 * Real.sin ε * Real.cos ε,
      q.2.1 * Real.cos ε ^ 2 + q.1 * Real.sin ε ^ 2 - 2 * q.2.2 * Real.sin ε * Real.cos ε,
      q.2.2 * (Real.cos ε ^ 2 - Real.sin ε ^ 2) + (q.2.1 - q.1) * Real.sin ε * Real.cos ε) := by
  rfl
/-- Exact equivariance `phaseInvMap α β (phaseRot α β ε w) = rotInvMap ε (phaseInvMap α β w)`. -/
theorem phaseInvMap_phaseRot {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ε : ℝ) (w : PhaseSpace) :
    phaseInvMap α β (phaseRot α β ε w) = rotInvMap ε (phaseInvMap α β w) := by
  have hx : (phaseRot α β ε w).1 = Real.cos ε • w.1 - (β / α * Real.sin ε) • w.2 :=
    funext fun μ ↦ by simp [phaseRot_def]
  have hp : (phaseRot α β ε w).2 = Real.cos ε • w.2 + (α / β * Real.sin ε) • w.1 :=
    funext fun μ ↦ by simp [phaseRot_def]
  simp only [phaseInvMap_def, rotInvMap_def, phaseU_def, phaseV_def, phaseZ_def, hx, hp,
    minkowskiNormSq_add, minkowskiNormSq_sub, minkowskiNormSq_smul, minkowskiDot_sub_left,
    minkowskiDot_add_right, minkowskiDot_smul_left, minkowskiDot_smul_right,
    minkowskiDot_symm w.2 w.1, ← minkowskiNormSq_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (field_simp; ring)
/-- Rotated ansatz coefficient `f_ε(q) = cos ε f(q̄) + sin ε g(q̄)` (line 541). -/
def rotAnsatzF (ε : ℝ) (f g : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  Real.cos ε * f (rotInvMap ε q) + Real.sin ε * g (rotInvMap ε q)
/-- Rotated ansatz coefficient `g_ε(q) = cos ε g(q̄) - sin ε f(q̄)` (line 541). -/
def rotAnsatzG (ε : ℝ) (f g : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  Real.cos ε * g (rotInvMap ε q) - Real.sin ε * f (rotInvMap ε q)
/-- Rotated ansatz coefficient `f̃_ε(q) = cos ε f̃(q̄) - sin ε g̃(q̄)` (line 541). -/
def rotAnsatzFTilde (ε : ℝ) (fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  Real.cos ε * fTilde (rotInvMap ε q) - Real.sin ε * gTilde (rotInvMap ε q)
/-- Rotated ansatz coefficient `g̃_ε(q) = cos ε g̃(q̄) + sin ε f̃(q̄)` (line 541). -/
def rotAnsatzGTilde (ε : ℝ) (fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  Real.cos ε * gTilde (rotInvMap ε q) + Real.sin ε * fTilde (rotInvMap ε q)
/-- Definitional unfolding of `rotAnsatzF`, `rotAnsatzG`, `rotAnsatzFTilde`, `rotAnsatzGTilde`. -/
theorem rotAnsatz_defs (ε : ℝ) (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    rotAnsatzF ε f g q = Real.cos ε * f (rotInvMap ε q) + Real.sin ε * g (rotInvMap ε q) ∧
    rotAnsatzG ε f g q = Real.cos ε * g (rotInvMap ε q) - Real.sin ε * f (rotInvMap ε q) ∧
    rotAnsatzFTilde ε fTilde gTilde q =
      Real.cos ε * fTilde (rotInvMap ε q) - Real.sin ε * gTilde (rotInvMap ε q) ∧
    rotAnsatzGTilde ε fTilde gTilde q =
      Real.cos ε * gTilde (rotInvMap ε q) + Real.sin ε * fTilde (rotInvMap ε q) := by
  exact ⟨rfl, rfl, rfl, rfl⟩
/-- Substituting `(x, p) ↦ phaseRot α β ε (x, p)` in `ansatzX`, `ansatzP` gives `rotAnsatz*`. -/
theorem ansatz_phaseRot_eq {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ε : ℝ)
    (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) :
    ansatzX α β f g μ (phaseRot α β ε w) =
      ansatzX α β (rotAnsatzF ε f g) (rotAnsatzG ε f g) μ w ∧
    ansatzP α β fTilde gTilde μ (phaseRot α β ε w) =
      ansatzP α β (rotAnsatzFTilde ε fTilde gTilde) (rotAnsatzGTilde ε fTilde gTilde) μ w := by
  rcases rotAnsatz_defs ε f g fTilde gTilde (phaseInvMap α β w) with ⟨hF, hG, hFT, hGT⟩
  rw [ansatzX_def, ansatzX_def, ansatzP_def, ansatzP_def, phaseInvMap_phaseRot hα hβ,
    hF, hG, hFT, hGT, phaseRot_def]; dsimp only; exact ⟨by field_simp; ring, by field_simp; ring⟩
/-- Intrinsic invariant preservation under `rotAnsatz*`. -/
@[simp] theorem tsrAnsatzInv_rotAnsatz (ε : ℝ) (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ) : tsrAnsatzInv (rotAnsatzF ε f g) (rotAnsatzG ε f g)
      (rotAnsatzFTilde ε fTilde gTilde) (rotAnsatzGTilde ε fTilde gTilde) q =
      tsrAnsatzInv f g fTilde gTilde (rotInvMap ε q) := by
  rcases rotAnsatz_defs ε f g fTilde gTilde q with ⟨hF, hG, hFT, hGT⟩
  rw [tsrAnsatzInv_def, tsrAnsatzInv_def, hF, hG, hFT, hGT, rotInvMap_def]; ring
private lemma hasFDerivAt_comp_rotInvMap (ε : ℝ) {F : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (rotInvMap ε q)) :
    let c := Real.cos ε; let s := Real.sin ε; let qb := rotInvMap ε q
    HasFDerivAt (fun p ↦ F (rotInvMap ε p))
      (lin3 (c ^ 2 * du F qb + s ^ 2 * dv F qb - s * c * dz F qb)
        (s ^ 2 * du F qb + c ^ 2 * dv F qb + s * c * dz F qb)
        (2 * s * c * du F qb - 2 * s * c * dv F qb + (c ^ 2 - s ^ 2) * dz F qb)) q := by
  intro c s qb
  let R : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := (lin3 (c ^ 2) (s ^ 2) (2 * s * c)).prod
    ((lin3 (s ^ 2) (c ^ 2) (-2 * s * c)).prod (lin3 (-s * c) (s * c) (c ^ 2 - s ^ 2)))
  have hR : HasFDerivAt (rotInvMap ε) R q := (show rotInvMap ε = R from funext fun p ↦ by
    rw [rotInvMap_def]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [R, lin3_apply, c, s] <;> ring) ▸ R.hasFDerivAt
  exact hasFDerivAt_lin3 ((hd_diff hF).comp q hR) fun ξ ↦ by
    simp only [ContinuousLinearMap.comp_apply, R, ContinuousLinearMap.prod_apply, lin3_apply]
    ring
private lemma rot_b0 (ε c₁ s₁ c₂ s₂ : ℝ) {F₁ F₂ G₁ G₂ : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (dF₁ : DifferentiableAt ℝ F₁ (rotInvMap ε q)) (dF₂ : DifferentiableAt ℝ F₂ (rotInvMap ε q))
    (dG₁ : DifferentiableAt ℝ G₁ (rotInvMap ε q)) (dG₂ : DifferentiableAt ℝ G₂ (rotInvMap ε q)) :
    invBracket0 (fun p ↦ c₁ * F₁ (rotInvMap ε p) + s₁ * F₂ (rotInvMap ε p))
      (fun p ↦ c₂ * G₁ (rotInvMap ε p) + s₂ * G₂ (rotInvMap ε p)) q =
      c₁ * c₂ * invBracket0 F₁ G₁ (rotInvMap ε q) + c₁ * s₂ * invBracket0 F₁ G₂ (rotInvMap ε q) +
        s₁ * c₂ * invBracket0 F₂ G₁ (rotInvMap ε q) +
        s₁ * s₂ * invBracket0 F₂ G₂ (rotInvMap ε q) := by
  have m {F G : ℝ × ℝ × ℝ → ℝ} (dF : DifferentiableAt ℝ F (rotInvMap ε q))
      (dG : DifferentiableAt ℝ G (rotInvMap ε q)) : invBracket0 (fun p ↦ F (rotInvMap ε p))
        (fun p ↦ G (rotInvMap ε p)) q = invBracket0 F G (rotInvMap ε q) := by
    have dFc := hasFDerivAt_comp_rotInvMap ε dF; have dGc := hasFDerivAt_comp_rotInvMap ε dG
    rw [invBracket0_def, du_of_lin3 dFc, dv_of_lin3 dFc, dz_of_lin3 dFc, du_of_lin3 dGc,
      dv_of_lin3 dGc, dz_of_lin3 dGc, invBracket0_def]
    set qb := rotInvMap ε q; set c := Real.cos ε; set s := Real.sin ε
    have hc2 : c ^ 2 = 1 - s ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq ε)
    have hc3 : c ^ 3 = c * (1 - s ^ 2) := by rw [pow_succ, hc2]; ring
    have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by rw [← hc2]; ring
    rw [show qb.1 = q.1 * c ^ 2 + q.2.1 * s ^ 2 + 2 * q.2.2 * s * c from rfl,
      show qb.2.1 = q.2.1 * c ^ 2 + q.1 * s ^ 2 - 2 * q.2.2 * s * c from rfl,
      show qb.2.2 = q.2.2 * (c ^ 2 - s ^ 2) + (q.2.1 - q.1) * s * c from rfl]
    apply sub_eq_zero.mp; ring_nf; simp only [hc2, hc3, hc4]; ring
  have h1 := hasFDerivAt_comp_rotInvMap ε dF₁; have h2 := hasFDerivAt_comp_rotInvMap ε dF₂
  have h3 := hasFDerivAt_comp_rotInvMap ε dG₁; have h4 := hasFDerivAt_comp_rotInvMap ε dG₂
  rw [invBracket0_lin3 (d_add (d_cmul c₁ h1) (d_cmul s₁ h2))
      (d_add (d_cmul c₂ h3) (d_cmul s₂ h4)), ← m dF₁ dG₁, ← m dF₁ dG₂, ← m dF₂ dG₁, ← m dF₂ dG₂,
    invBracket0_lin3 h1 h3, invBracket0_lin3 h1 h4, invBracket0_lin3 h2 h3,
    invBracket0_lin3 h2 h4]; ring
/-- **Solution-Generating Theorem (line 541, PDE form)**: rotating any solution `(f, g, f̃, g̃)`
of `IsTSRPdeAt` at `rotInvMap ε q` yields a solution `(rotAnsatz*)` at `q`. -/
theorem rotAnsatz_isTSRPdeAt (ε : ℝ) {f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ}
    {φ₁Val φ₂Val : ℝ} {q : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (rotInvMap ε q)) (hg : DifferentiableAt ℝ g (rotInvMap ε q))
    (hfT : DifferentiableAt ℝ fTilde (rotInvMap ε q))
    (hgT : DifferentiableAt ℝ gTilde (rotInvMap ε q))
    (hPDE : IsTSRPdeAt f g fTilde gTilde φ₁Val φ₂Val (rotInvMap ε q)) :
    IsTSRPdeAt (rotAnsatzF ε f g) (rotAnsatzG ε f g)
      (rotAnsatzFTilde ε fTilde gTilde) (rotAnsatzGTilde ε fTilde gTilde) φ₁Val φ₂Val q := by
  have hcs := Real.cos_sq_add_sin_sq ε
  have hc2 : Real.cos ε ^ 2 = 1 - Real.sin ε ^ 2 := eq_sub_of_add_eq hcs
  have hc3 : Real.cos ε ^ 3 = Real.cos ε * (1 - Real.sin ε ^ 2) := by
    linear_combination Real.cos ε * hc2
  have hc4 : Real.cos ε ^ 4 = (1 - Real.sin ε ^ 2) ^ 2 := by
    linear_combination (Real.cos ε ^ 2 + 1 - Real.sin ε ^ 2) * hc2
  set c := Real.cos ε; set s := Real.sin ε; set qb := rotInvMap ε q
  have rF : rotAnsatzF ε f g = fun p ↦ c * f (rotInvMap ε p) + s * g (rotInvMap ε p) := rfl
  have rG : rotAnsatzG ε f g = fun p ↦ c * g (rotInvMap ε p) + (-s) * f (rotInvMap ε p) :=
    funext fun _ ↦ by simp [rotAnsatzG]; ring
  have rFT : rotAnsatzFTilde ε fTilde gTilde =
      fun p ↦ c * fTilde (rotInvMap ε p) + (-s) * gTilde (rotInvMap ε p) :=
    funext fun _ ↦ by simp [rotAnsatzFTilde]; ring
  have rGT : rotAnsatzGTilde ε fTilde gTilde =
      fun p ↦ c * gTilde (rotInvMap ε p) + s * fTilde (rotInvMap ε p) := rfl
  have hdf := hasFDerivAt_comp_rotInvMap ε hf; have hdg := hasFDerivAt_comp_rotInvMap ε hg
  have hdfT := hasFDerivAt_comp_rotInvMap ε hfT; have hdgT := hasFDerivAt_comp_rotInvMap ε hgT
  have hdFe := rF.symm ▸ d_add (d_cmul c hdf) (d_cmul s hdg)
  have hdGe := rG.symm ▸ d_add (d_cmul c hdg) (d_cmul (-s) hdf)
  have hdFTe := rFT.symm ▸ d_add (d_cmul c hdfT) (d_cmul (-s) hdgT)
  have hdGTe := rGT.symm ▸ d_add (d_cmul c hdgT) (d_cmul s hdfT)
  rcases (isTSRPdeAt_def ..).mp hPDE with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [tsrPde1_iff, tsrPde1LHS_eq] at h1; rw [tsrPde2_iff, tsrPde2LHS_eq] at h2
  rw [tsrPde3_iff, tsrPde3LHS_eq] at h3; rw [tsrPde4_iff, tsrPde4LHS_eq] at h4
  rw [tsrPde5_iff, tsrPde5LHS_eq] at h5; rw [tsrPde6_iff, tsrPde6LHS_eq] at h6
  rw [tsrPde7_iff, tsrPde7LHS_eq] at h7
  have hself (F : ℝ × ℝ × ℝ → ℝ) : invBracket0 F F qb = 0 := by rw [invBracket0_def]; ring
  have hskew {p : ℝ × ℝ × ℝ} (F G : ℝ × ℝ × ℝ → ℝ) :
      invBracket0 F G p = -invBracket0 G F p := by rw [invBracket0_def, invBracket0_def]; ring
  have b1 : invBracket0 (rotAnsatzF ε f g) (rotAnsatzG ε f g) q = invBracket0 f g qb := by
    rw [rF, rG, rot_b0 ε c s c (-s) hf hg hg hf, hself f, hself g, hskew g f]
    linear_combination invBracket0 f g qb * hcs
  have b2 : invBracket0 (rotAnsatzFTilde ε fTilde gTilde) (rotAnsatzGTilde ε fTilde gTilde) q =
      invBracket0 fTilde gTilde qb := by
    rw [rFT, rGT, rot_b0 ε c (-s) c s hfT hgT hgT hfT, hself fTilde, hself gTilde,
      hskew gTilde fTilde]; linear_combination invBracket0 fTilde gTilde qb * hcs
  have b4 : invBracket0 (rotAnsatzF ε f g) (rotAnsatzGTilde ε fTilde gTilde) q =
      c ^ 2 * invBracket0 f gTilde qb + c * s * invBracket0 f fTilde qb +
        s * c * invBracket0 g gTilde qb + s ^ 2 * invBracket0 g fTilde qb := by
    rw [rF, rGT, rot_b0 ε c s c s hf hg hgT hfT]; ring
  have b5 : invBracket0 (rotAnsatzFTilde ε fTilde gTilde) (rotAnsatzG ε f g) q =
      c ^ 2 * invBracket0 fTilde g qb - s ^ 2 * invBracket0 f gTilde qb +
        c * s * (invBracket0 f fTilde qb + invBracket0 g gTilde qb) := by
    rw [rFT, rG, rot_b0 ε c (-s) c (-s) hfT hgT hg hf, hskew gTilde f, hskew fTilde f,
      hskew gTilde g]; ring
  have b6 : invBracket0 (rotAnsatzF ε f g) (rotAnsatzFTilde ε fTilde gTilde) q =
      c ^ 2 * invBracket0 f fTilde qb - s ^ 2 * invBracket0 g gTilde qb -
        c * s * (invBracket0 f gTilde qb + invBracket0 fTilde g qb) := by
    rw [rF, rFT, rot_b0 ε c s c (-s) hf hg hfT hgT, hskew g fTilde]; ring
  have b7 : invBracket0 (rotAnsatzG ε f g) (rotAnsatzGTilde ε fTilde gTilde) q =
      c ^ 2 * invBracket0 g gTilde qb - s ^ 2 * invBracket0 f fTilde qb -
        c * s * (invBracket0 fTilde g qb + invBracket0 f gTilde qb) := by
    rw [rG, rGT, rot_b0 ε c (-s) c s hg hf hgT hfT, hskew g fTilde]; ring
  refine pde_lin3_close hdFe hdGe hdFTe hdGTe ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    rcases rotAnsatz_defs ε f g fTilde gTilde q with ⟨hFe, hGe, hFTe, hGTe⟩ <;>
    simp only [hFe, hGe, hFTe, hGTe, b1, b2, b4, b5, b6, b7, hskew g fTilde] <;>
    dsimp only [c, s, qb] at * <;> apply sub_eq_zero.mp <;> ring_nf
  · simp only [hc2, hc4]; linear_combination h1
  · simp only [hc2, hc4]; linear_combination h2
  · simp only [hc2]; linear_combination h3
  · simp only [hc2, hc3, hc4]; linear_combination (1 - Real.sin ε ^ 2) * h4 +
      Real.sin ε ^ 2 * h5 + Real.cos ε * Real.sin ε * (h6 + h7)
  · simp only [hc2, hc3, hc4]; linear_combination Real.sin ε ^ 2 * h4 +
      (1 - Real.sin ε ^ 2) * h5 - Real.cos ε * Real.sin ε * (h6 + h7)
  · simp only [hc2, hc3, hc4]; linear_combination (1 - Real.sin ε ^ 2) * h6 -
      Real.sin ε ^ 2 * h7 - Real.cos ε * Real.sin ε * (h4 - h5)
  · simp only [hc2, hc3, hc4]; linear_combination -Real.sin ε ^ 2 * h6 +
      (1 - Real.sin ε ^ 2) * h7 - Real.cos ε * Real.sin ε * (h4 - h5)
/-- Pullback of a `SmoothPhaseFun Ω'` element along `phaseRot α β ε`. -/
def phaseRotPullback {Ω Ω' : Set PhaseSpace} (α β ε : ℝ)
    (hMaps : Set.MapsTo (phaseRot α β ε) Ω Ω') (F : SmoothPhaseFun Ω') : SmoothPhaseFun Ω :=
  SmoothPhaseFun.ofContDiffOn (fun w ↦ F (phaseRot α β ε w))
    (F.contDiffOn.comp (contDiff_phaseRot α β ε).contDiffOn hMaps)
/-- Definitional unfolding of `phaseRotPullback`. -/
theorem phaseRotPullback_def {Ω Ω' : Set PhaseSpace} (α β ε : ℝ)
    (hMaps : Set.MapsTo (phaseRot α β ε) Ω Ω') (F : SmoothPhaseFun Ω') :
    phaseRotPullback α β ε hMaps F = SmoothPhaseFun.ofContDiffOn (fun w ↦ F (phaseRot α β ε w))
      (F.contDiffOn.comp (contDiff_phaseRot α β ε).contDiffOn hMaps) := by rfl
private lemma phaseRotPullback_ofContDiffOn {Ω Ω' : Set PhaseSpace} (α β ε : ℝ)
    (hMaps : Set.MapsTo (phaseRot α β ε) Ω Ω') (F : PhaseSpace → ℝ) (hF : ContDiffOn ℝ ⊤ F Ω') :
    phaseRotPullback α β ε hMaps (SmoothPhaseFun.ofContDiffOn F hF) =
      SmoothPhaseFun.ofContDiffOn (fun w ↦ F (phaseRot α β ε w))
        (hF.comp (contDiff_phaseRot α β ε).contDiffOn hMaps) :=
  smoothPhaseFun_ext_of_mem fun _ hw ↦ by
    rw [phaseRotPullback_def, SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw,
      SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw,
      SmoothPhaseFun.ofContDiffOn_apply_of_mem _ (hMaps hw)]
/-- **Solution-Generating Theorem (Poisson-algebra form, line 541)**: pulling back a smooth
TSR Poisson realization along `phaseRot α β ε` yields a smooth TSR Poisson realization on `Ω`. -/
theorem phaseRotPullback_isTSRPoissonAlgebra {Ω Ω' : Set PhaseSpace} (hΩ : IsOpen Ω)
    (hΩ' : IsOpen Ω') {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ε : ℝ)
    (hMaps : Set.MapsTo (phaseRot α β ε) Ω Ω') {xHat pHat : Fin 4 → SmoothPhaseFun Ω'}
    {Φ₁ Φ₂ : SmoothPhaseFun Ω'} (hTSR : IsTSRPoissonAlgebra (canonicalPoissonBracket Ω' hΩ') α β
      xHat pHat (lorentzPhaseGen Ω') Φ₁ Φ₂) :
    IsTSRPoissonAlgebra (canonicalPoissonBracket Ω hΩ) α β
      (fun μ ↦ phaseRotPullback α β ε hMaps (xHat μ))
      (fun μ ↦ phaseRotPullback α β ε hMaps (pHat μ)) (lorentzPhaseGen Ω)
      (phaseRotPullback α β ε hMaps Φ₁) (phaseRotPullback α β ε hMaps Φ₂) := by
  have hPB (F G : SmoothPhaseFun Ω') : canonicalPoissonBracket Ω hΩ
      (phaseRotPullback α β ε hMaps F) (phaseRotPullback α β ε hMaps G) =
      phaseRotPullback α β ε hMaps (canonicalPoissonBracket Ω' hΩ' F G) :=
    canonicalPoissonBracket_eq_of_mem hΩ (f := F ∘ phaseRot α β ε) (g := G ∘ phaseRot α β ε)
      (fun _ hy ↦ SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hy)
      (fun _ hy ↦ SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hy) fun w hw ↦ by
        rw [phaseRotPullback_def, SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw,
          canonicalPoissonBracket_apply_of_mem Ω' hΩ' _ _ (hMaps hw),
          pointwisePoisson_comp_phaseRot hα hβ ε F G w]
  have hM μ ν : phaseRotPullback α β ε hMaps (lorentzPhaseGen Ω' μ ν) = lorentzPhaseGen Ω μ ν :=
    smoothPhaseFun_ext_of_mem fun w hw ↦ by
      rw [phaseRotPullback_def, SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw,
        lorentzPhaseGen_apply_of_mem μ ν (hMaps hw), lorentzPhaseGen_apply_of_mem μ ν hw,
        lorentzTensor_phaseRot hα hβ ε w]
  rcases (isTSRPoissonAlgebra_def ..).mp hTSR with ⟨_, hMx, hMp, hxx, hpp, hxp⟩
  rw [isTSRPoissonAlgebra_def]
  refine ⟨canonicalPoissonBracket_lorentzPhaseGen Ω hΩ, fun μ ν ρ ↦ ?_, fun μ ν ρ ↦ ?_,
    fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ν ↦ ?_⟩ <;> [rw [← hM μ ν, hPB, hMx];
    rw [← hM μ ν, hPB, hMp]; rw [hPB, hxx, ← hM μ ν]; rw [hPB, hpp, ← hM μ ν];
    rw [hPB, hxp, ← hM μ ν]] <;> exact smoothPhaseFun_ext_of_mem fun w hw ↦ by
      simp [phaseRotPullback_def, SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw]
/-- Classical interpolating deformed position `x̂_μ` (lines 527--529). -/
def classicalInterpX (α β : ℝ) (φ₁ φ₂ : ℝ → ℝ) (a ε : ℝ) (μ : Fin 4) (w : PhaseSpace) : ℝ :=
  let wB := phaseRot α β ε w
  wB.1 μ * φ₁ (phaseU β wB) + β ^ 2 * wB.2 μ * minkowskiDot wB.1 wB.2 * φ₂ (phaseU β wB) +
    (β / α) * a * wB.2 μ
/-- Definitional unfolding of `classicalInterpX`. -/
theorem classicalInterpX_def (α β : ℝ) (φ₁ φ₂ : ℝ → ℝ) (a ε : ℝ) (μ : Fin 4) (w : PhaseSpace) :
    classicalInterpX α β φ₁ φ₂ a ε μ w =
      (phaseRot α β ε w).1 μ * φ₁ (phaseU β (phaseRot α β ε w)) +
        β ^ 2 * (phaseRot α β ε w).2 μ * minkowskiDot (phaseRot α β ε w).1 (phaseRot α β ε w).2 *
          φ₂ (phaseU β (phaseRot α β ε w)) + (β / α) * a * (phaseRot α β ε w).2 μ := by rfl
/-- Classical interpolating deformed momentum `p̂_μ` (lines 532--534). -/
def classicalInterpP (α β : ℝ) (φ₁ φ₂ : ℝ → ℝ) (a ε : ℝ) (μ : Fin 4) (w : PhaseSpace) : ℝ :=
  let wB := phaseRot α β ε w; (1 - a) * wB.2 μ - (α / β) * (wB.1 μ * φ₁ (phaseU β wB) +
    β ^ 2 * wB.2 μ * minkowskiDot wB.1 wB.2 * φ₂ (phaseU β wB))
/-- Definitional unfolding of `classicalInterpP`. -/
theorem classicalInterpP_def (α β : ℝ) (φ₁ φ₂ : ℝ → ℝ) (a ε : ℝ) (μ : Fin 4) (w : PhaseSpace) :
    classicalInterpP α β φ₁ φ₂ a ε μ w = (1 - a) * (phaseRot α β ε w).2 μ -
      (α / β) * ((phaseRot α β ε w).1 μ * φ₁ (phaseU β (phaseRot α β ε w)) +
        β ^ 2 * (phaseRot α β ε w).2 μ * minkowskiDot (phaseRot α β ε w).1 (phaseRot α β ε w).2 *
          φ₂ (phaseU β (phaseRot α β ε w))) := by rfl
/-- Identification of `(classicalInterpX, classicalInterpP)` with the rotated shifted-primary
ansatz, whose intrinsic invariant is `β² p̄² = phaseU β (phaseRot α β ε w)`. -/
theorem classicalInterp_eq_rotAnsatz {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (φ₁ φ₂ : ℝ → ℝ) (a ε : ℝ) (μ : Fin 4) (w : PhaseSpace) :
    classicalInterpX α β φ₁ φ₂ a ε μ w =
      ansatzX α β (rotAnsatzF ε (primaryF φ₁) (primaryShiftG φ₂ a))
        (rotAnsatzG ε (primaryF φ₁) (primaryShiftG φ₂ a)) μ w ∧
    classicalInterpP α β φ₁ φ₂ a ε μ w =
      ansatzP α β (rotAnsatzFTilde ε (primaryShiftFTilde φ₂ a) (primaryGTilde φ₁))
        (rotAnsatzGTilde ε (primaryShiftFTilde φ₂ a) (primaryGTilde φ₁)) μ w ∧
    tsrAnsatzInv (rotAnsatzF ε (primaryF φ₁) (primaryShiftG φ₂ a))
        (rotAnsatzG ε (primaryF φ₁) (primaryShiftG φ₂ a))
        (rotAnsatzFTilde ε (primaryShiftFTilde φ₂ a) (primaryGTilde φ₁))
        (rotAnsatzGTilde ε (primaryShiftFTilde φ₂ a) (primaryGTilde φ₁)) (phaseInvMap α β w) =
      phaseU β (phaseRot α β ε w) := by
  rcases ansatz_phaseRot_eq hα hβ ε (primaryF φ₁) (primaryShiftG φ₂ a)
    (primaryShiftFTilde φ₂ a) (primaryGTilde φ₁) μ w with ⟨hX, hP⟩
  refine ⟨?_, ?_, ?_⟩ <;> [rw [← hX, classicalInterpX_def, ansatzX_def, primaryF_def,
      primaryShiftG_def, phaseInvMap_def, phaseZ_def];
    rw [← hP, classicalInterpP_def, ansatzP_def, primaryShiftFTilde_def, primaryGTilde_def,
      phaseInvMap_def, phaseZ_def];
    rw [tsrAnsatzInv_rotAnsatz, ← phaseInvMap_phaseRot hα hβ, phaseInvMap_def,
      tsrAnsatzInv_primaryShift]] <;> (field_simp; ring)
/-- Specialization at `(a = 0, ε = 0)` of `(classicalInterpX, classicalInterpP)` to `\eqref{1}`.
-/
theorem classicalInterp_zero_zero {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (φ₁ φ₂ : ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) :
    classicalInterpX α β φ₁ φ₂ 0 0 μ w = ansatzX α β (primaryF φ₁) (primaryG φ₂) μ w ∧
    classicalInterpP α β φ₁ φ₂ 0 0 μ w =
      ansatzP α β (primaryFTilde φ₂) (primaryGTilde φ₁) μ w := by
  rw [classicalInterpX_def, classicalInterpP_def, phaseRot_zero, ansatzX_def, ansatzP_def,
    primaryF_def, primaryG_def, primaryFTilde_def, primaryGTilde_def, phaseInvMap_def, phaseZ_def]
  exact ⟨by field_simp; ring, by field_simp; ring⟩
/-- Specialization at `(a = 1, ε = π / 2)` of `(classicalInterpX, classicalInterpP)` to
`\eqref{1.1}`. -/
theorem classicalInterp_one_pi_div_two {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (φ₁ φ₂ : ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) :
    classicalInterpX α β φ₁ φ₂ 1 (Real.pi / 2) μ w = ansatzX α β (dualF φ₂) (dualG φ₁) μ w ∧
    classicalInterpP α β φ₁ φ₂ 1 (Real.pi / 2) μ w =
      ansatzP α β (dualFTilde φ₁) (dualGTilde φ₂) μ w := by
  have hpBar : phaseU β (phaseRot α β (Real.pi / 2) w) = phaseV α w := by
    have h := congrArg Prod.fst (phaseInvMap_phaseRot hα hβ (Real.pi / 2) w)
    rw [phaseInvMap_def, phaseInvMap_def, rotInvMap_def] at h
    simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using h
  have hzBar : minkowskiDot (phaseRot α β (Real.pi / 2) w).1 (phaseRot α β (Real.pi / 2) w).2 =
      -minkowskiDot w.1 w.2 := by
    have h := congrArg (fun p ↦ p.2.2) (phaseInvMap_phaseRot hα hβ (Real.pi / 2) w)
    rw [phaseInvMap_def, phaseInvMap_def, rotInvMap_def, phaseZ_def, phaseZ_def,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at h
    exact mul_left_cancel₀ (mul_ne_zero hα hβ) (by linear_combination h)
  rw [classicalInterpX_def, classicalInterpP_def, hpBar, hzBar, ansatzX_def, ansatzP_def,
    dualF_def, dualG_def, dualFTilde_def, dualGTilde_def, phaseInvMap_def, phaseZ_def,
    phaseRot_def]; simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]
  exact ⟨by field_simp; ring, by field_simp; ring⟩
/-- Symmetric dimensionless interchange `(x, p) ↦ ((β/α) p, (α/β) x)` at `(a = 1/2, ε = π/4)`
maps `α x̂` to `β p̂` in the classical interpolating family. -/
theorem classicalInterp_symm_dimensionless {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (φ₁ φ₂ : ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) :
    let w' : PhaseSpace := (fun ν ↦ (β / α) * w.2 ν, fun ν ↦ (α / β) * w.1 ν)
    α * classicalInterpX α β φ₁ φ₂ (1 / 2) (Real.pi / 4) μ w' =
      β * classicalInterpP α β φ₁ φ₂ (1 / 2) (Real.pi / 4) μ w := by
  intro w'
  have hsc : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hxBar : (phaseRot α β (Real.pi / 4) w').1 = fun ν ↦ -(phaseRot α β (Real.pi / 4) w).1 ν :=
    funext fun ν ↦ by simp only [w', phaseRot_def, hsc]; field_simp; ring
  have hpBar : (phaseRot α β (Real.pi / 4) w').2 = (phaseRot α β (Real.pi / 4) w).2 :=
    funext fun ν ↦ by simp only [w', phaseRot_def, hsc]; field_simp; ring
  have huBar : phaseU β (phaseRot α β (Real.pi / 4) w') = phaseU β (phaseRot α β (Real.pi / 4) w) :=
    by rw [phaseU_def, phaseU_def, hpBar]
  have hdot : minkowskiDot (phaseRot α β (Real.pi / 4) w').1 (phaseRot α β (Real.pi / 4) w').2 =
      -minkowskiDot (phaseRot α β (Real.pi / 4) w).1 (phaseRot α β (Real.pi / 4) w).2 := by
    rw [hxBar, hpBar, ← Pi.neg_def, minkowskiDot_neg_left]
  rw [classicalInterpX_def, classicalInterpP_def, huBar, hdot, hxBar, hpBar]
  dsimp only; field_simp; ring
/-- Smoothness (`C^∞`) of `(classicalInterpX, classicalInterpP)` on `Ω`. -/
theorem contDiffOn_classicalInterp {Ω : Set PhaseSpace} {I : Set ℝ} (α β : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContDiffOn ℝ ⊤ φ₁ I) (hφ₂ : ContDiffOn ℝ ⊤ φ₂ I) (a ε : ℝ)
    (hMaps : Set.MapsTo (fun w ↦ phaseU β (phaseRot α β ε w)) Ω I) (μ : Fin 4) :
    ContDiffOn ℝ ⊤ (classicalInterpX α β φ₁ φ₂ a ε μ) Ω ∧
    ContDiffOn ℝ ⊤ (classicalInterpP α β φ₁ φ₂ a ε μ) Ω :=
  let hrot := (contDiff_phaseRot α β ε).contDiffOn (s := Ω)
  let hx : ContDiffOn ℝ ⊤ (fun w : PhaseSpace ↦ (phaseRot α β ε w).1 μ) Ω :=
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
      (ContinuousLinearMap.fst ℝ Spacetime Spacetime)).contDiff.comp_contDiffOn hrot
  let hp : ContDiffOn ℝ ⊤ (fun w : PhaseSpace ↦ (phaseRot α β ε w).2 μ) Ω :=
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
      (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).contDiff.comp_contDiffOn hrot
  let hCore := (hx.mul (hφ₁.comp ((contDiff_phaseU β).comp_contDiffOn hrot) hMaps)).add
    ((((contDiffOn_const (c := β ^ 2)).mul hp).mul
      (contDiff_minkowskiDot.comp_contDiffOn hrot)).mul
      (hφ₂.comp ((contDiff_phaseU β).comp_contDiffOn hrot) hMaps))
  ⟨hCore.add ((contDiffOn_const (c := β / α * a)).mul hp),
    ((contDiffOn_const (c := 1 - a)).mul hp).sub ((contDiffOn_const (c := α / β)).mul hCore)⟩
/-- Smooth phase-space element `x̂_μ` of the classical interpolating family on `Ω`. -/
def classicalInterpXFun (Ω : Set PhaseSpace) {I : Set ℝ} (α β : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContDiffOn ℝ ⊤ φ₁ I) (hφ₂ : ContDiffOn ℝ ⊤ φ₂ I) (a ε : ℝ)
    (hMaps : Set.MapsTo (fun w ↦ phaseU β (phaseRot α β ε w)) Ω I) (μ : Fin 4) :
    SmoothPhaseFun Ω := SmoothPhaseFun.ofContDiffOn (classicalInterpX α β φ₁ φ₂ a ε μ)
    (contDiffOn_classicalInterp α β hφ₁ hφ₂ a ε hMaps μ).1
/-- Pointwise evaluation of `classicalInterpXFun` inside `Ω`. -/
theorem classicalInterpXFun_apply_of_mem {Ω : Set PhaseSpace} {I : Set ℝ} (α β : ℝ)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiffOn ℝ ⊤ φ₁ I) (hφ₂ : ContDiffOn ℝ ⊤ φ₂ I) (a ε : ℝ)
    (hMaps : Set.MapsTo (fun w ↦ phaseU β (phaseRot α β ε w)) Ω I) (μ : Fin 4)
    {w : PhaseSpace} (hw : w ∈ Ω) :
    classicalInterpXFun Ω α β hφ₁ hφ₂ a ε hMaps μ w = classicalInterpX α β φ₁ φ₂ a ε μ w :=
  SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw
/-- Smooth phase-space element `p̂_μ` of the classical interpolating family on `Ω`. -/
def classicalInterpPFun (Ω : Set PhaseSpace) {I : Set ℝ} (α β : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContDiffOn ℝ ⊤ φ₁ I) (hφ₂ : ContDiffOn ℝ ⊤ φ₂ I) (a ε : ℝ)
    (hMaps : Set.MapsTo (fun w ↦ phaseU β (phaseRot α β ε w)) Ω I) (μ : Fin 4) :
    SmoothPhaseFun Ω := SmoothPhaseFun.ofContDiffOn (classicalInterpP α β φ₁ φ₂ a ε μ)
    (contDiffOn_classicalInterp α β hφ₁ hφ₂ a ε hMaps μ).2
/-- Pointwise evaluation of `classicalInterpPFun` inside `Ω`. -/
theorem classicalInterpPFun_apply_of_mem {Ω : Set PhaseSpace} {I : Set ℝ} (α β : ℝ)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiffOn ℝ ⊤ φ₁ I) (hφ₂ : ContDiffOn ℝ ⊤ φ₂ I) (a ε : ℝ)
    (hMaps : Set.MapsTo (fun w ↦ phaseU β (phaseRot α β ε w)) Ω I) (μ : Fin 4)
    {w : PhaseSpace} (hw : w ∈ Ω) :
    classicalInterpPFun Ω α β hφ₁ hφ₂ a ε hMaps μ w = classicalInterpP α β φ₁ φ₂ a ε μ w :=
  SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw
/-- **Classical Interpolating Family Theorem (lines 527--539)**: on an open domain `Ω` mapped
into `I` by `β² p̄²`, `(classicalInterpXFun, classicalInterpPFun)` satisfies `IsTSRPoissonAlgebra`
with structure functions `φᵢ(β² p̄²)`. -/
theorem classicalInterp_isTSRPoissonAlgebra {Ω : Set PhaseSpace} (hΩ : IsOpen Ω)
    {I : Set ℝ} (hI : IsOpen I) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiffOn ℝ ⊤ φ₁ I) (hφ₂ : ContDiffOn ℝ ⊤ φ₂ I)
    (hJ : ∀ u ∈ I, 1 + 2 * φ₁ u * deriv φ₁ u = (φ₁ u - 2 * u * deriv φ₁ u) * φ₂ u)
    (a ε : ℝ) (hMaps : Set.MapsTo (fun w ↦ phaseU β (phaseRot α β ε w)) Ω I) :
    IsTSRPoissonAlgebra (canonicalPoissonBracket Ω hΩ) α β
      (classicalInterpXFun Ω α β hφ₁ hφ₂ a ε hMaps)
      (classicalInterpPFun Ω α β hφ₁ hφ₂ a ε hMaps) (lorentzPhaseGen Ω)
      (SmoothPhaseFun.ofContDiffOn (fun w ↦ φ₁ (phaseU β (phaseRot α β ε w)))
        (hφ₁.comp ((contDiff_phaseU β).comp_contDiffOn
          (contDiff_phaseRot α β ε).contDiffOn) hMaps))
      (SmoothPhaseFun.ofContDiffOn (fun w ↦ φ₂ (phaseU β (phaseRot α β ε w)))
        (hφ₂.comp ((contDiff_phaseU β).comp_contDiffOn
          (contDiff_phaseRot α β ε).contDiffOn) hMaps)) := by
  let Ω' : Set PhaseSpace := phaseU β ⁻¹' I
  have hΩ' : IsOpen Ω' := hI.preimage (contDiff_phaseU β).continuous
  let U₃ : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ I}; have hU₃ : IsOpen U₃ := hI.preimage continuous_fst
  have hMaps' : Set.MapsTo (phaseRot α β ε) Ω Ω' := fun _ hw ↦ hMaps hw
  have hMapsU : ∀ w ∈ Ω', phaseInvMap α β w ∈ U₃ := fun w hw ↦ by simpa [U₃, phaseInvMap_def]
  have hf : ContDiffOn ℝ ⊤ (primaryF φ₁) U₃ := hφ₁.comp contDiff_fst.contDiffOn fun _ hq ↦ hq
  have hg : ContDiffOn ℝ ⊤ (primaryShiftG φ₂ a) U₃ :=
    ((contDiff_snd.comp contDiff_snd).contDiffOn.mul
      (hφ₂.comp contDiff_fst.contDiffOn fun _ hq ↦ hq)).add contDiffOn_const
  have hfT : ContDiffOn ℝ ⊤ (primaryShiftFTilde φ₂ a) U₃ := contDiffOn_const.sub
    ((contDiff_snd.comp contDiff_snd).contDiffOn.mul
      (hφ₂.comp contDiff_fst.contDiffOn fun _ hq ↦ hq))
  have hgT : ContDiffOn ℝ ⊤ (primaryGTilde φ₁) U₃ := hf.neg
  have hAlg := ansatz_isTSRPoissonAlgebra_comp_phaseU hΩ' hU₃ hα hβ hMapsU hf hg hfT hgT
    (fun _ hw ↦ hw) hφ₁ hφ₂ fun w hw ↦ by
      have d1 := (hφ₁.differentiableOn (by simp) _ hw).differentiableAt (hI.mem_nhds hw)
      have d2 := (hφ₂.differentiableOn (by simp) _ hw).differentiableAt (hI.mem_nhds hw)
      simpa [phaseInvMap_def] using primaryShift_isTSRPdeAt d1 d2 (hJ _ hw) a _ _
  have hPull := phaseRotPullback_isTSRPoissonAlgebra hΩ hΩ' hα hβ ε hMaps' hAlg
  have hX : (fun μ ↦ phaseRotPullback α β ε hMaps' (ansatzXFun Ω' α β hMapsU hf hg μ)) =
      classicalInterpXFun Ω α β hφ₁ hφ₂ a ε hMaps := funext fun μ ↦
    smoothPhaseFun_ext_of_mem fun w hw ↦ by
      rw [phaseRotPullback_def, SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw,
        ansatzXFun_apply_of_mem hMapsU hf hg μ (hMaps' hw), classicalInterpXFun_apply_of_mem
        _ _ hφ₁ hφ₂ a ε hMaps μ hw, classicalInterpX_def, ansatzX_def, primaryF_def,
        primaryShiftG_def, phaseInvMap_def, phaseZ_def]; field_simp; ring
  have hP : (fun μ ↦ phaseRotPullback α β ε hMaps' (ansatzPFun Ω' α β hMapsU hfT hgT μ)) =
      classicalInterpPFun Ω α β hφ₁ hφ₂ a ε hMaps := funext fun μ ↦
    smoothPhaseFun_ext_of_mem fun w hw ↦ by
      rw [phaseRotPullback_def, SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw,
        ansatzPFun_apply_of_mem hMapsU hfT hgT μ (hMaps' hw), classicalInterpPFun_apply_of_mem
        _ _ hφ₁ hφ₂ a ε hMaps μ hw, classicalInterpP_def, ansatzP_def, primaryShiftFTilde_def,
        primaryGTilde_def, phaseInvMap_def, phaseZ_def]; field_simp; ring
  rwa [hX, hP, phaseRotPullback_ofContDiffOn, phaseRotPullback_ofContDiffOn] at hPull

end Papers.arxiv_2407_10616

end
