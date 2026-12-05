module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22683.QuadraticGrowth
public import Papers.arxiv_2410_22683.ProximalPoint
public import PaperLib.Optimization.Convex.FenchelRockafellar

/-!
# Primal Augmented Lagrangian Method Foundations and PPM Bridge

This module formalizes the primal Augmented Lagrangian Method (ALM) definitions, Moreau-envelope
identification, and PPM–ALM bridge from Sections 4.1–4.2 and Appendix E.1
(`eq:dual-function-review`, `eq:aug-function-review`, `eq:alm-update-conic-primal-both`,
`eq:stopping-alm-conic-1`, `eq:stopping-alm-conic-2`, `prop:PPM-ALM-review`,
`eq:augmented-dual-function`, and `prop:Moreau-envelope`, `main-SDP.tex`) of Liao–Ding–Zheng
(`arXiv:2410.22683v1`):

1. **Repaired primal ALM formulation (`main-SDP.tex:416-456`)**: `primalLagrangian` (`L_0`,
   repairing printed `+⟪Z, X⟫` to `-⟪Z, X⟫`), `primalDualFun` (`g_0`), `primalALMNegDualObj`
   (`-g_0 + δ_{F × S^n_+}`), `primalAugLagrangian` (`L_r`), `primalAugDualFun` (`g_r`),
   `primalALMNextDual`, `SatisfiesPrimalALMUpdates`, `SatisfiesPrimalALMStoppingA` (`A'`), and
   `SatisfiesPrimalALMStoppingB` (`B'`).
2. **Moreau envelope and PPM–ALM bridge (`prop:Moreau-envelope`, `prop:PPM-ALM-review`)**:
   `primalAugLagrangian_moreau_identity`, `primalAugDualFun_eq_iSup_dual` (via
   `TauCeti.fenchelPrimalVal_eq_fenchelDualVal`), `primalAugDualFun_eq_moreauEnvelope`, primal
   attainment under `HasDualSlater` (`exists_isMinOn_primalAugLagrangian_of_hasDualSlater`), and
   `primalALM_ppm_bridge`.
3. **Stopping-criterion reductions**: `satisfiesPPMStoppingA_of_primalALM` and
   `satisfiesPPMStoppingB_of_primalALM`.
4. **Source discrepancies**: Section 4.1 (`main-SDP.tex:422`) prints `+⟪Z, X⟫` instead of `-⟪Z, X⟫`;
   `prop:Moreau-envelope` (`main-SDP.tex:1382`) writes `min_X L_r(X, w)` instead of
   `inf_X L_r(X, w)` (counterexample witnesses live in `ALMPrimal.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2410_22683

open Filter Matrix Metric Set Topology
open ProperCone (psdCone)
open scoped BigOperators InnerProductSpace NNReal

/-! ### Private Helpers -/

section Helpers

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) :
    ∃ r : ℝ, z = r := ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma eq_top_of_forall_coe_lt {a : EReal} (h : ∀ M : ℝ, (M : EReal) < a) : a = ⊤ := by
  by_contra hne; rcases eq_or_ne a ⊥ with rfl | hbot
  · exact absurd (h 0) (not_lt_of_ge bot_le)
  · obtain ⟨r, rfl⟩ := eq_coe_of_ne_top_ne_bot hne hbot; exact absurd (h r) (lt_irrefl _)

private lemma eq_bot_of_forall_lt_coe {a : EReal} (h : ∀ M : ℝ, a < (M : EReal)) : a = ⊥ := by
  by_contra hne; rcases eq_or_ne a ⊤ with rfl | htop
  · exact absurd (h 0) (not_lt_of_ge le_top)
  · obtain ⟨r, rfl⟩ := eq_coe_of_ne_top_ne_bot htop hne; exact absurd (h r) (lt_irrefl _)

private lemma neg_iInf_ereal {ι : Sort*} (u : ι → EReal) : -(⨅ i, u i) = ⨆ i, (-u i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.neg_le_neg_iff.2 (iInf_le u i))
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact le_iInf fun i ↦ EReal.neg_le_neg_iff.1 (by rw [neg_neg]; exact le_iSup (fun j ↦ -u j) i)

private lemma norm_sq_diff_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w d : E) : ‖w + d‖ ^ 2 - ‖w‖ ^ 2 + ‖u - w‖ ^ 2 - ‖u - (w + d)‖ ^ 2 = 2 * inner ℝ u d := by
  rw [norm_add_sq_real w d, show u - (w + d) = (u - w) - d by abel,
    norm_sub_sq_real (u - w) d, inner_sub_left]; ring

private lemma norm_sq_convex_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x₁ x₂ : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x₁ + b • x₂‖ ^ 2 ≤ a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 := by
  have hdiff : a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - ‖a • x₁ + b • x₂‖ ^ 2 = a * b * ‖x₁ - x₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    conv_lhs => rw [← mul_one (a * ‖x₁‖ ^ 2), ← mul_one (b * ‖x₂‖ ^ 2), ← hab]
    ring
  linarith [show (0 : ℝ) ≤ a * b * ‖x₁ - x₂‖ ^ 2 by positivity]

private lemma norm_sq_proj_properCone_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ProperCone ℝ E) {x₁ x₂ : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖K.proj (a • x₁ + b • x₂)‖ ^ 2 ≤ a * ‖K.proj x₁‖ ^ 2 + b * ‖K.proj x₂‖ ^ 2 := by
  let x := a • x₁ + b • x₂; let y := a • K.polar.proj x₁ + b • K.polar.proj x₂
  have hy : y ∈ K.polar := K.polar.convex (K.polar.proj_mem x₁) (K.polar.proj_mem x₂) ha hb hab
  have hxy : x - y = a • K.proj x₁ + b • K.proj x₂ := by
    have h1 := (eq_sub_iff_add_eq.mpr (K.add_polar_proj_eq_self x₁)).symm
    have h2 := (eq_sub_iff_add_eq.mpr (K.add_polar_proj_eq_self x₂)).symm
    dsimp only [x, y]; rw [← h1, ← h2]; module
  have hle : ‖K.proj x‖ ≤ ‖x - y‖ := by
    rw [eq_sub_iff_add_eq.mpr (K.add_polar_proj_eq_self x), K.polar.norm_sub_proj_eq_iInf x]
    exact ciInf_le (f := fun w : ↥(K.polar : Set E) ↦ ‖x - w.1‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨y, hy⟩
  exact ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by rw [hxy])).trans
    (norm_sq_convex_comb ha hb hab)

private lemma sq_norm_sub_ge_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) : ‖v‖ ^ 2 / 2 - ‖u‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  have h := sq_nonneg ‖(2 : ℝ) • u - v‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg zero_le_two, real_inner_smul_left] at h
  rw [norm_sub_sq_real]; linarith

end Helpers

/-! ### Primal ALM Definitions (`main-SDP.tex:416-456`, Repaired) -/

section PrimalALMDefinitions

section BasicDefs

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Repaired ordinary Lagrangian `L_0(X, y, Z) = ⟪C, X⟫ + ⟪y, b - A X⟫ - ⟪Z, X⟫` for `(P)`
(`main-SDP.tex:422`, repairing the printed sign `+⟪Z, X⟫`). -/
noncomputable def primalLagrangian (A : SymmFrobenius n →L[ℝ] F) (b : F)
    (C X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) : ℝ :=
  inner ℝ C X + inner ℝ w.fst (b - A X) - inner ℝ w.snd X

/-- Defining formula for `primalLagrangian`. -/
theorem primalLagrangian_def (A : SymmFrobenius n →L[ℝ] F) (b : F) (C X : SymmFrobenius n)
    (w : WithLp 2 (F × SymmFrobenius n)) :
    primalLagrangian A b C X w = inner ℝ C X + inner ℝ w.fst (b - A X) - inner ℝ w.snd X := rfl

/-- Ordinary Lagrangian dual function `g_0(y, Z) = ⨅ X, L_0(X, y, Z)` (`eq:dual-function-review`).
-/
noncomputable def primalDualFun (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (w : WithLp 2 (F × SymmFrobenius n)) : EReal :=
  ⨅ X : SymmFrobenius n, (primalLagrangian A b C X w : EReal)

/-- Defining formula for `primalDualFun`. -/
theorem primalDualFun_def (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (w : WithLp 2 (F × SymmFrobenius n)) :
    primalDualFun A b C w = ⨅ X, (primalLagrangian A b C X w : EReal) := rfl

/-- Primal augmented Lagrangian `L_r(X, y, Z)` (`eq:aug-function-review`):
`⟪C, X⟫ + (1 / (2r)) * (‖y + r(b - A X)‖^2 + ‖Π_{S^n_+}(Z - r X)‖^2 - ‖y‖^2 - ‖Z‖^2)`. -/
noncomputable def primalAugLagrangian (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (r : ℝ≥0) (X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) : ℝ :=
  inner ℝ C X + (1 / (2 * (r : ℝ))) * (‖w.fst + (r : ℝ) • (b - A X)‖ ^ 2 +
    ‖(psdCone n).proj (w.snd - (r : ℝ) • X)‖ ^ 2 - ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2)

/-- Defining formula for `primalAugLagrangian`. -/
theorem primalAugLagrangian_def (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (r : ℝ≥0) (X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) :
    primalAugLagrangian A b C r X w = inner ℝ C X + (1 / (2 * (r : ℝ))) *
      (‖w.fst + (r : ℝ) • (b - A X)‖ ^ 2 +
        ‖(psdCone n).proj (w.snd - (r : ℝ) • X)‖ ^ 2 - ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2) := rfl

/-- Augmented dual function `g_r(w) = ⨅ X, L_r(X, w)` (`eq:augmented-dual-function`). -/
noncomputable def primalAugDualFun (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (r : ℝ≥0) (w : WithLp 2 (F × SymmFrobenius n)) : EReal :=
  ⨅ X : SymmFrobenius n, (primalAugLagrangian A b C r X w : EReal)

/-- Defining formula for `primalAugDualFun`. -/
theorem primalAugDualFun_def (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (r : ℝ≥0) (w : WithLp 2 (F × SymmFrobenius n)) :
    primalAugDualFun A b C r w = ⨅ X, (primalAugLagrangian A b C r X w : EReal) := rfl

/-- Every primal matrix `X` upper-bounds `primalAugDualFun`. -/
theorem primalAugDualFun_le (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (r : ℝ≥0) (X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) :
    primalAugDualFun A b C r w ≤ (primalAugLagrangian A b C r X w : EReal) :=
  iInf_le (fun Y ↦ (primalAugLagrangian A b C r Y w : EReal)) X

/-- Dual update operator `(y + r(b - A X), Π_{S^n_+}(Z - r X))` for the primal ALM
(`eq:alm-update-conic-primal-b`, `eq:alm-update-primal-conic-c`). -/
noncomputable def primalALMNextDual (A : SymmFrobenius n →L[ℝ] F) (b : F) (r : ℝ≥0)
    (X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) :
    WithLp 2 (F × SymmFrobenius n) :=
  WithLp.toLp 2 (w.fst + (r : ℝ) • (b - A X), (psdCone n).proj (w.snd - (r : ℝ) • X))

/-- Defining formula for `primalALMNextDual`. -/
theorem primalALMNextDual_def (A : SymmFrobenius n →L[ℝ] F) (b : F) (r : ℝ≥0)
    (X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) :
    primalALMNextDual A b r X w = WithLp.toLp 2
      (w.fst + (r : ℝ) • (b - A X), (psdCone n).proj (w.snd - (r : ℝ) • X)) := rfl

/-- First component of `primalALMNextDual`. -/
@[simp] theorem primalALMNextDual_fst (A : SymmFrobenius n →L[ℝ] F) (b : F) (r : ℝ≥0)
    (X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) :
    (primalALMNextDual A b r X w).fst = w.fst + (r : ℝ) • (b - A X) := rfl

/-- Second component of `primalALMNextDual`. -/
@[simp] theorem primalALMNextDual_snd (A : SymmFrobenius n →L[ℝ] F) (b : F) (r : ℝ≥0)
    (X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) :
    (primalALMNextDual A b r X w).snd = (psdCone n).proj (w.snd - (r : ℝ) • X) := rfl

/-- Compact norm-squared formula `L_r(X, w) = ⟪C, X⟫ + (‖w^+‖^2 - ‖w‖^2) / (2r)`. -/
theorem primalAugLagrangian_eq_add_norm_sq (A : SymmFrobenius n →L[ℝ] F) (b : F)
    (C : SymmFrobenius n) (r : ℝ≥0) (X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) :
    primalAugLagrangian A b C r X w =
      inner ℝ C X + (‖primalALMNextDual A b r X w‖ ^ 2 - ‖w‖ ^ 2) / (2 * (r : ℝ)) := by
  rw [primalAugLagrangian_def, WithLp.prod_norm_sq_eq_of_L2 (x := primalALMNextDual A b r X w),
    WithLp.prod_norm_sq_eq_of_L2 (x := w), primalALMNextDual_fst, primalALMNextDual_snd]; ring

/-- Dual update sequence relation (`eq:alm-update-conic-primal-b/c`) for primal ALM. -/
def SatisfiesPrimalALMUpdates (A : SymmFrobenius n →L[ℝ] F) (b : F) (r : ℕ → ℝ≥0)
    (X : ℕ → SymmFrobenius n) (w : ℕ → WithLp 2 (F × SymmFrobenius n)) : Prop :=
  ∀ k, w (k + 1) = primalALMNextDual A b (r k) (X (k + 1)) (w k)

/-- Unfolding identity for `SatisfiesPrimalALMUpdates`. -/
theorem satisfiesPrimalALMUpdates_def (A : SymmFrobenius n →L[ℝ] F) (b : F) (r : ℕ → ℝ≥0)
    (X : ℕ → SymmFrobenius n) (w : ℕ → WithLp 2 (F × SymmFrobenius n)) :
    SatisfiesPrimalALMUpdates A b r X w =
      (∀ k, w (k + 1) = primalALMNextDual A b (r k) (X (k + 1)) (w k)) := rfl

/-- Characterization of `SatisfiesPrimalALMUpdates`. -/
@[simp] theorem satisfiesPrimalALMUpdates_iff {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {r : ℕ → ℝ≥0} {X : ℕ → SymmFrobenius n} {w : ℕ → WithLp 2 (F × SymmFrobenius n)} :
    SatisfiesPrimalALMUpdates A b r X w ↔
      ∀ k, w (k + 1) = primalALMNextDual A b (r k) (X (k + 1)) (w k) := Iff.rfl

/-- Absolute subproblem stopping criterion (`eq:stopping-alm-conic-1`, `(A')`). -/
def SatisfiesPrimalALMStoppingA (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (r : ℕ → ℝ≥0) (X : ℕ → SymmFrobenius n) (w : ℕ → WithLp 2 (F × SymmFrobenius n))
    (ε : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ ε k) ∧ Summable ε ∧ ∀ k, (primalAugLagrangian A b C (r k) (X (k + 1)) (w k) : EReal) ≤
    primalAugDualFun A b C (r k) (w k) + ((ε k ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)

/-- Unfolding identity for `SatisfiesPrimalALMStoppingA`. -/
theorem satisfiesPrimalALMStoppingA_def (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (r : ℕ → ℝ≥0) (X : ℕ → SymmFrobenius n) (w : ℕ → WithLp 2 (F × SymmFrobenius n))
    (ε : ℕ → ℝ) : SatisfiesPrimalALMStoppingA A b C r X w ε = ((∀ k, 0 ≤ ε k) ∧ Summable ε ∧ ∀ k,
      (primalAugLagrangian A b C (r k) (X (k + 1)) (w k) : EReal) ≤
        primalAugDualFun A b C (r k) (w k) + ((ε k ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)) := rfl

/-- Characterization of `SatisfiesPrimalALMStoppingA`. -/
@[simp] theorem satisfiesPrimalALMStoppingA_iff {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} {r : ℕ → ℝ≥0} {X : ℕ → SymmFrobenius n}
    {w : ℕ → WithLp 2 (F × SymmFrobenius n)} {ε : ℕ → ℝ} :
    SatisfiesPrimalALMStoppingA A b C r X w ε ↔ ((∀ k, 0 ≤ ε k) ∧ Summable ε ∧ ∀ k,
      (primalAugLagrangian A b C (r k) (X (k + 1)) (w k) : EReal) ≤
        primalAugDualFun A b C (r k) (w k) + ((ε k ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)) := Iff.rfl

/-- Relative subproblem stopping criterion (`eq:stopping-alm-conic-2`, `(B')`). -/
def SatisfiesPrimalALMStoppingB (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (r : ℕ → ℝ≥0) (X : ℕ → SymmFrobenius n) (w : ℕ → WithLp 2 (F × SymmFrobenius n))
    (δ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ δ k) ∧ Summable δ ∧ ∀ k, (primalAugLagrangian A b C (r k) (X (k + 1)) (w k) : EReal) ≤
    primalAugDualFun A b C (r k) (w k) +
      ((δ k ^ 2 * ‖w (k + 1) - w k‖ ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)

/-- Unfolding identity for `SatisfiesPrimalALMStoppingB`. -/
theorem satisfiesPrimalALMStoppingB_def (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (r : ℕ → ℝ≥0) (X : ℕ → SymmFrobenius n) (w : ℕ → WithLp 2 (F × SymmFrobenius n))
    (δ : ℕ → ℝ) : SatisfiesPrimalALMStoppingB A b C r X w δ = ((∀ k, 0 ≤ δ k) ∧ Summable δ ∧ ∀ k,
      (primalAugLagrangian A b C (r k) (X (k + 1)) (w k) : EReal) ≤
        primalAugDualFun A b C (r k) (w k) +
          ((δ k ^ 2 * ‖w (k + 1) - w k‖ ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)) := rfl

/-- Characterization of `SatisfiesPrimalALMStoppingB`. -/
@[simp] theorem satisfiesPrimalALMStoppingB_iff {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} {r : ℕ → ℝ≥0} {X : ℕ → SymmFrobenius n}
    {w : ℕ → WithLp 2 (F × SymmFrobenius n)} {δ : ℕ → ℝ} :
    SatisfiesPrimalALMStoppingB A b C r X w δ ↔ ((∀ k, 0 ≤ δ k) ∧ Summable δ ∧ ∀ k,
      (primalAugLagrangian A b C (r k) (X (k + 1)) (w k) : EReal) ≤
        primalAugDualFun A b C (r k) (w k) +
          ((δ k ^ 2 * ‖w (k + 1) - w k‖ ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)) := Iff.rfl

end BasicDefs

section DualFunAndNegObj

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Adjoint expansion `L_0(X, w) = ⟪b, w.1⟫ + ⟪C - A*(w.1) - w.2, X⟫`. -/
theorem primalLagrangian_eq_add_inner (A : SymmFrobenius n →L[ℝ] F) (b : F)
    (C X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) :
    primalLagrangian A b C X w = inner ℝ b w.fst + inner ℝ (C - A.adjoint w.fst - w.snd) X := by
  rw [primalLagrangian_def, inner_sub_right, real_inner_comm w.fst b,
    inner_sub_left, inner_sub_left, A.adjoint_inner_left]; ring

/-- When `A*(w.1) + w.2 = C`, `g_0(w) = ⟪b, w.1⟫`. -/
@[simp] theorem primalDualFun_of_eq {A : SymmFrobenius n →L[ℝ] F} {b : F} {C : SymmFrobenius n}
    {w : WithLp 2 (F × SymmFrobenius n)} (heq : A.adjoint w.fst + w.snd = C) :
    primalDualFun A b C w = (inner ℝ b w.fst : EReal) := by
  simp only [primalDualFun_def, primalLagrangian_eq_add_inner,
    show C - A.adjoint w.fst - w.snd = 0 by rw [← heq]; abel, inner_zero_left, add_zero, iInf_const]

/-- When `A*(w.1) + w.2 ≠ C`, `g_0(w) = ⊥`. -/
@[simp] theorem primalDualFun_of_ne {A : SymmFrobenius n →L[ℝ] F} {b : F} {C : SymmFrobenius n}
    {w : WithLp 2 (F × SymmFrobenius n)} (hne : A.adjoint w.fst + w.snd ≠ C) :
    primalDualFun A b C w = ⊥ := by
  refine eq_bot_of_forall_lt_coe fun M ↦ ?_
  let R := C - A.adjoint w.fst - w.snd
  have hR : 0 < ‖R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ hne
    (sub_eq_zero.1 (by dsimp only [R] at h0; rw [← sub_sub]; exact h0)).symm)
  have hval : primalLagrangian A b C (-((inner ℝ b w.fst - M + 1) / ‖R‖ ^ 2) • R) w = M - 1 := by
    rw [primalLagrangian_eq_add_inner, show C - A.adjoint w.fst - w.snd = R from rfl,
      real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul, div_mul_cancel₀ _ hR.ne']; ring
  exact ((iInf_le (fun X ↦ (primalLagrangian A b C X w : EReal)) _).trans_eq
    (by rw [hval])).trans_lt (EReal.coe_lt_coe_iff.2 (sub_one_lt M))

/-- Exact negative Lagrangian dual objective `-g_0(y, Z)` restricted to `F × S^n_+`. -/
noncomputable def primalALMNegDualObj (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (w : WithLp 2 (F × SymmFrobenius n)) : EReal :=
  @ite EReal (w.snd ∈ psdCone n ∧ A.adjoint w.fst + w.snd = C)
    (Classical.propDecidable _) (inner ℝ (-b) w.fst : EReal) ⊤

/-- Defining formula for `primalALMNegDualObj`. -/
theorem primalALMNegDualObj_def (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (w : WithLp 2 (F × SymmFrobenius n)) :
    primalALMNegDualObj A b C w = @ite EReal (w.snd ∈ psdCone n ∧ A.adjoint w.fst + w.snd = C)
      (Classical.propDecidable _) (inner ℝ (-b) w.fst : EReal) ⊤ := rfl

/-- On dual feasible points, `primalALMNegDualObj` evaluates to `⟪-b, w.1⟫`. -/
@[simp] theorem primalALMNegDualObj_of_mem {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} {w : WithLp 2 (F × SymmFrobenius n)}
    (hw : w.snd ∈ psdCone n ∧ A.adjoint w.fst + w.snd = C) :
    primalALMNegDualObj A b C w = (inner ℝ (-b) w.fst : EReal) := by
  rw [primalALMNegDualObj_def, ite_eq_left hw]

/-- Outside the dual feasible set, `primalALMNegDualObj` evaluates to `⊤`. -/
theorem primalALMNegDualObj_of_notMem {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} {w : WithLp 2 (F × SymmFrobenius n)}
    (hw : ¬ (w.snd ∈ psdCone n ∧ A.adjoint w.fst + w.snd = C)) :
    primalALMNegDualObj A b C w = ⊤ := by rw [primalALMNegDualObj_def, ite_eq_right hw]

/-- For `w.2 ∈ S^n_+`, `primalALMNegDualObj` coincides with `-primalDualFun`. -/
theorem primalALMNegDualObj_eq_neg_primalDualFun_of_mem {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} {w : WithLp 2 (F × SymmFrobenius n)} (hwZ : w.snd ∈ psdCone n) :
    primalALMNegDualObj A b C w = -primalDualFun A b C w := by
  by_cases heq : A.adjoint w.fst + w.snd = C
  · rw [primalALMNegDualObj_of_mem ⟨hwZ, heq⟩, primalDualFun_of_eq heq, inner_neg_left,
      EReal.coe_neg]
  · rw [primalALMNegDualObj_of_notMem (fun h ↦ heq h.2), primalDualFun_of_ne heq, EReal.neg_bot]

/-- Whenever the dual feasible set is nonempty, `primalALMNegDualObj` is proper. -/
theorem isProper_primalALMNegDualObj {A : SymmFrobenius n →L[ℝ] F} {b : F} {C : SymmFrobenius n}
    (hD_feas : ((psdCone n).dualFeasible A C).Nonempty) :
    TauCeti.IsProper (primalALMNegDualObj A b C) := by
  obtain ⟨y₀, hy₀⟩ := hD_feas
  rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff] at hy₀
  refine TauCeti.isProper_iff.2 ⟨fun w ↦ ?_, WithLp.toLp 2 (y₀, C - A.adjoint y₀),
    by rw [primalALMNegDualObj_of_mem ⟨hy₀, add_sub_cancel _ _⟩]; exact EReal.coe_ne_top _⟩
  by_cases hw : w.snd ∈ psdCone n ∧ A.adjoint w.fst + w.snd = C
  · rw [primalALMNegDualObj_of_mem hw]; exact EReal.coe_ne_bot _
  · rw [primalALMNegDualObj_of_notMem hw]; exact (by simp : (⊤ : EReal) ≠ ⊥)

/-- `primalALMNegDualObj` has a convex real epigraph. -/
theorem convex_epigraph_primalALMNegDualObj (A : SymmFrobenius n →L[ℝ] F) (b : F)
    (C : SymmFrobenius n) : Convex ℝ {p : WithLp 2 (F × SymmFrobenius n) × ℝ |
      primalALMNegDualObj A b C p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b' ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have ext {p : WithLp 2 (F × SymmFrobenius n) × ℝ} (hp : primalALMNegDualObj A b C p.1 ≤ p.2) :
      (p.1.snd ∈ psdCone n ∧ A.adjoint p.1.fst + p.1.snd = C) ∧ inner ℝ (-b) p.1.fst ≤ p.2 := by
    by_cases h : p.1.snd ∈ psdCone n ∧ A.adjoint p.1.fst + p.1.snd = C
    · rw [primalALMNegDualObj_of_mem h, EReal.coe_le_coe_iff] at hp; exact ⟨h, hp⟩
    · rw [primalALMNegDualObj_of_notMem h, top_le_iff] at hp; exact absurd hp (EReal.coe_ne_top _)
  obtain ⟨⟨hp₁Z, hp₁Eq⟩, hp₁Val⟩ := ext hp₁; obtain ⟨⟨hp₂Z, hp₂Eq⟩, hp₂Val⟩ := ext hp₂
  have hEq : A.adjoint (a • p₁.1 + b' • p₂.1).fst + (a • p₁.1 + b' • p₂.1).snd = C := by
    simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd, map_add, map_smul]
    calc a • A.adjoint p₁.1.fst + b' • A.adjoint p₂.1.fst + (a • p₁.1.snd + b' • p₂.1.snd)
        = a • (A.adjoint p₁.1.fst + p₁.1.snd) + b' • (A.adjoint p₂.1.fst + p₂.1.snd) := by module
      _ = C := by rw [hp₁Eq, hp₂Eq, ← add_smul, hab, one_smul]
  rw [primalALMNegDualObj_of_mem ⟨(psdCone n).convex hp₁Z hp₂Z ha hb hab, hEq⟩,
    EReal.coe_le_coe_iff, WithLp.add_fst, WithLp.smul_fst, WithLp.smul_fst, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left hp₁Val ha, mul_le_mul_of_nonneg_left hp₂Val hb]

/-- `primalALMNegDualObj` is lower semicontinuous. -/
theorem lowerSemicontinuous_primalALMNegDualObj (A : SymmFrobenius n →L[ℝ] F) (b : F)
    (C : SymmFrobenius n) : LowerSemicontinuous (primalALMNegDualObj A b C) := by
  let fstL := WithLp.fstL 2 ℝ F (SymmFrobenius n)
  let sndL := WithLp.sndL 2 ℝ F (SymmFrobenius n)
  let S : Set (WithLp 2 (F × SymmFrobenius n)) :=
    {w | w.snd ∈ psdCone n ∧ A.adjoint w.fst + w.snd = C}
  have hS : IsClosed S := ((psdCone n).isClosed.preimage sndL.continuous).inter
    (isClosed_eq ((A.adjoint.continuous.comp fstL.continuous).add sndL.continuous) continuous_const)
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · simp [isClosed_univ]
  · have hpre : primalALMNegDualObj A b C ⁻¹' Set.Iic a = S ∩
        ((fun w : WithLp 2 (F × SymmFrobenius n) ↦
          (inner ℝ (-b) w.fst : EReal)) ⁻¹' Set.Iic a) := by
      ext w; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
      by_cases hw : w ∈ S
      · simp only [primalALMNegDualObj_of_mem hw, hw, true_and]
      · simp only [primalALMNegDualObj_of_notMem hw, top_le_iff, ha_top, hw, false_and]
    rw [hpre]; exact hS.inter (isClosed_Iic.preimage
      (continuous_coe_real_ereal.comp (continuous_const.inner fstL.continuous)))

/-- Whenever `(ProperCone.psdCone n).dualFeasible A C` is nonempty, global minimizers of
`primalALMNegDualObj` coincide with `dualSolSet A b C`. -/
theorem isMinOn_primalALMNegDualObj_iff_mem_dualSolSet {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} (hD_feas : ((psdCone n).dualFeasible A C).Nonempty)
    {w : WithLp 2 (F × SymmFrobenius n)} :
    IsMinOn (primalALMNegDualObj A b C) Set.univ w ↔ w ∈ dualSolSet A b C := by
  rw [isMinOn_univ_iff, mem_dualSolSet_iff, ProperCone.isDualOptimal_iff,
    ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff]
  constructor
  · intro hmin
    have hw : w.snd ∈ psdCone n ∧ A.adjoint w.fst + w.snd = C := by
      by_contra hnot; obtain ⟨y₀, hy₀⟩ := hD_feas
      rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff] at hy₀
      have hle := hmin (WithLp.toLp 2 (y₀, C - A.adjoint y₀))
      rw [primalALMNegDualObj_of_notMem hnot,
        primalALMNegDualObj_of_mem ⟨hy₀, add_sub_cancel _ _⟩, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    refine ⟨⟨by rw [sub_eq_of_eq_add' hw.2.symm]; exact hw.1, fun y' hy' ↦ ?_⟩, hw.2⟩
    have hy'_psd := ProperCone.mem_psdCone_iff.mpr (ProperCone.mem_dualFeasible_psdCone_iff.mp hy')
    have hle := hmin (WithLp.toLp 2 (y', C - A.adjoint y'))
    rwa [primalALMNegDualObj_of_mem hw, primalALMNegDualObj_of_mem ⟨hy'_psd, add_sub_cancel _ _⟩,
      EReal.coe_le_coe_iff, inner_neg_left, inner_neg_left, neg_le_neg_iff] at hle
  · rintro ⟨⟨hfeas, hmax⟩, heq⟩ w'
    rw [primalALMNegDualObj_of_mem ⟨by rwa [sub_eq_of_eq_add' heq.symm] at hfeas, heq⟩]
    by_cases hw' : w'.snd ∈ psdCone n ∧ A.adjoint w'.fst + w'.snd = C
    · rw [primalALMNegDualObj_of_mem hw', EReal.coe_le_coe_iff, inner_neg_left, inner_neg_left,
        neg_le_neg_iff]
      exact hmax w'.fst (ProperCone.mem_dualFeasible_psdCone_iff.2 (ProperCone.mem_psdCone_iff.1
        (by rw [sub_eq_of_eq_add' hw'.2.symm]; exact hw'.1)))
    · rw [primalALMNegDualObj_of_notMem hw']; exact le_top

/-- Set-equality form `{w | IsMinOn (primalALMNegDualObj A b C) Set.univ w} = dualSolSet A b C`.
-/
theorem argMin_primalALMNegDualObj_eq_dualSolSet {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} (hD_feas : ((psdCone n).dualFeasible A C).Nonempty) :
    {w : WithLp 2 (F × SymmFrobenius n) | IsMinOn (primalALMNegDualObj A b C) Set.univ w} =
      dualSolSet A b C := by ext w; exact isMinOn_primalALMNegDualObj_iff_mem_dualSolSet hD_feas

end DualFunAndNegObj

end PrimalALMDefinitions

/-! ### Moreau Envelope and PPM–ALM Bridge (`prop:Moreau-envelope`, `prop:PPM-ALM-review`) -/

section MoreauEnvelopeAndPPMBridge

section AlgebraicAndFenchel

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Exact Moreau cone-decomposition identity**: for every `X`, `w`, `r > 0`, and dual feasible
`u` (`u.2 ∈ S^n_+` and `A*(u.1) + u.2 = C`), `L_r(X, w) + ‖u - w‖^2 / (2r) - ⟪b, u.1⟫` equals
`‖u - w^+‖^2 / (2r) - (1/r) ⟪u.2, Π_{(S^n_+)°}(w.2 - r X)⟫ ≥ ‖u - w^+‖^2 / (2r)`. -/
theorem primalAugLagrangian_moreau_identity (A : SymmFrobenius n →L[ℝ] F) (b : F)
    (C : SymmFrobenius n) {r : ℝ≥0} (hr : 0 < r) (X : SymmFrobenius n)
    (w u : WithLp 2 (F × SymmFrobenius n))
    (huZ : u.snd ∈ psdCone n) (huEq : A.adjoint u.fst + u.snd = C) :
    let wPlus := primalALMNextDual A b r X w
    let zPol := (psdCone n).polar.proj (w.snd - (r : ℝ) • X)
    primalAugLagrangian A b C r X w + ‖u - w‖ ^ 2 / (2 * (r : ℝ)) - inner ℝ b u.fst =
        ‖u - wPlus‖ ^ 2 / (2 * (r : ℝ)) - (1 / (r : ℝ)) * inner ℝ u.snd zPol ∧
      ‖u - wPlus‖ ^ 2 / (2 * (r : ℝ)) ≤
        primalAugLagrangian A b C r X w + ‖u - w‖ ^ 2 / (2 * (r : ℝ)) - inner ℝ b u.fst := by
  intro wPlus zPol; have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have hy := norm_sq_diff_add u.fst w.fst ((r : ℝ) • (b - A X))
  change ‖wPlus.fst‖ ^ 2 - ‖w.fst‖ ^ 2 + ‖u.fst - w.fst‖ ^ 2 - ‖u.fst - wPlus.fst‖ ^ 2 = _ at hy
  rw [real_inner_smul_right, inner_sub_right, real_inner_comm b u.fst] at hy
  have hZ := norm_sq_diff_add u.snd wPlus.snd ((r : ℝ) • X + zPol)
  have hw_snd : wPlus.snd + ((r : ℝ) • X + zPol) = w.snd := by
    have hs : wPlus.snd + zPol = w.snd - (r : ℝ) • X := (psdCone n).add_polar_proj_eq_self _
    rw [add_left_comm, hs]; abel
  rw [hw_snd, inner_add_right, real_inner_smul_right] at hZ
  have hCX : inner ℝ C X = inner ℝ u.fst (A X) + inner ℝ u.snd X := by
    rw [← huEq, inner_add_left, A.adjoint_inner_left]
  have heq : primalAugLagrangian A b C r X w + ‖u - w‖ ^ 2 / (2 * (r : ℝ)) - inner ℝ b u.fst =
      ‖u - wPlus‖ ^ 2 / (2 * (r : ℝ)) - (1 / (r : ℝ)) * inner ℝ u.snd zPol := by
    rw [primalAugLagrangian_eq_add_norm_sq, WithLp.prod_norm_sq_eq_of_L2 (x := u - w),
      WithLp.prod_norm_sq_eq_of_L2 (x := u - wPlus), WithLp.prod_norm_sq_eq_of_L2 (x := wPlus),
      WithLp.prod_norm_sq_eq_of_L2 (x := w), hCX, ← sub_eq_zero]
    exact (mul_eq_zero.1 (show 2 * (r : ℝ) * (inner ℝ u.fst (A X) + inner ℝ u.snd X +
      ((‖wPlus.fst‖ ^ 2 + ‖wPlus.snd‖ ^ 2) - (‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2)) / (2 * (r : ℝ)) +
      (‖u.fst - w.fst‖ ^ 2 + ‖u.snd - w.snd‖ ^ 2) / (2 * (r : ℝ)) - inner ℝ b u.fst -
      ((‖u.fst - wPlus.fst‖ ^ 2 + ‖u.snd - wPlus.snd‖ ^ 2) / (2 * (r : ℝ)) -
        (1 / (r : ℝ)) * inner ℝ u.snd zPol)) = 0 by field_simp; linarith)).resolve_left
      (by positivity)
  have hpol : (1 / (r : ℝ)) * inner ℝ u.snd zPol ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (one_div_nonneg.2 hr_pos.le) (ProperCone.mem_polar_iff.mp ((psdCone n).polar.proj_mem _) _ huZ)
  exact ⟨heq, by linarith⟩

private noncomputable def negDualAugMap (A : SymmFrobenius n →L[ℝ] F) :
    SymmFrobenius n →L[ℝ] WithLp 2 (F × SymmFrobenius n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 (-A X, -X)
      map_add' := fun X Y ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [map_add] <;> abel
      map_smul' := fun a X ↦ by
        apply WithLp.ofLp_injective 2; ext <;> simp [map_smul, smul_neg] }

private noncomputable def augPenaltyReal (b : F) (r : ℝ≥0)
    (w v : WithLp 2 (F × SymmFrobenius n)) : ℝ :=
  (1 / (2 * (r : ℝ))) * (‖w.fst + (r : ℝ) • b + (r : ℝ) • v.fst‖ ^ 2 +
    ‖(psdCone n).proj (w.snd + (r : ℝ) • v.snd)‖ ^ 2 - ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2)

omit [CompleteSpace F] in
private lemma convex_epigraph_primalAugPenalty (b : F) {r : ℝ≥0} (hr : 0 < r)
    (w : WithLp 2 (F × SymmFrobenius n)) : Convex ℝ {q : WithLp 2 (F × SymmFrobenius n) × ℝ |
      (augPenaltyReal b r w q.1 : EReal) ≤ q.2} := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  intro q₁ hq₁ q₂ hq₂ a b' ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
  let x₁ := w.fst + (r : ℝ) • b + (r : ℝ) • q₁.1.fst
  let x₂ := w.fst + (r : ℝ) • b + (r : ℝ) • q₂.1.fst
  have hcomb_fst :
      w.fst + (r : ℝ) • b + (r : ℝ) • (a • q₁.1 + b' • q₂.1).fst = a • x₁ + b' • x₂ := by
    have hw := (add_smul a b' (w.fst + (r : ℝ) • b)).symm.trans (by rw [hab, one_smul])
    simp only [WithLp.add_fst, WithLp.smul_fst, x₁, x₂]
    conv_lhs => rw [← hw]
    module
  have hcomb_snd : w.snd + (r : ℝ) • (a • q₁.1 + b' • q₂.1).snd =
      a • (w.snd + (r : ℝ) • q₁.1.snd) + b' • (w.snd + (r : ℝ) • q₂.1.snd) := by
    have hw := (add_smul a b' w.snd).symm.trans (by rw [hab, one_smul])
    simp only [WithLp.add_snd, WithLp.smul_snd]
    conv_lhs => rw [← hw]
    module
  have hnorm_fst := norm_sq_convex_comb ha hb hab (x₁ := x₁) (x₂ := x₂)
  have hnorm_snd := norm_sq_proj_properCone_convex (psdCone n) ha hb hab
    (x₁ := w.snd + (r : ℝ) • q₁.1.snd) (x₂ := w.snd + (r : ℝ) • q₂.1.snd)
  have hw1 : ‖w.fst‖ ^ 2 = a * ‖w.fst‖ ^ 2 + b' * ‖w.fst‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  have hw2 : ‖w.snd‖ ^ 2 = a * ‖w.snd‖ ^ 2 + b' * ‖w.snd‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  have hnum : ‖a • x₁ + b' • x₂‖ ^ 2 + ‖(psdCone n).proj
        (a • (w.snd + (r : ℝ) • q₁.1.snd) + b' • (w.snd + (r : ℝ) • q₂.1.snd))‖ ^ 2 -
        ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2 ≤
      a * (‖x₁‖ ^ 2 + ‖(psdCone n).proj (w.snd + (r : ℝ) • q₁.1.snd)‖ ^ 2 -
        ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2) +
      b' * (‖x₂‖ ^ 2 + ‖(psdCone n).proj (w.snd + (r : ℝ) • q₂.1.snd)‖ ^ 2 -
        ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2) := by linarith
  have hψ : augPenaltyReal b r w (a • q₁.1 + b' • q₂.1) ≤
      a * augPenaltyReal b r w q₁.1 + b' * augPenaltyReal b r w q₂.1 := by
    dsimp only [augPenaltyReal]; rw [hcomb_fst, hcomb_snd]
    exact (mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_left hq₁ ha, mul_le_mul_of_nonneg_left hq₂ hb]

private lemma fenchelConj_linear_dual_apply (A : SymmFrobenius n →L[ℝ] F)
    (u : WithLp 2 (F × SymmFrobenius n)) (X : SymmFrobenius n) :
    (-(InnerProductSpace.toDual ℝ (WithLp 2 (F × SymmFrobenius n)) u).comp (negDualAugMap A)) X =
      inner ℝ (A.adjoint u.fst + u.snd) X := by
  change -(InnerProductSpace.toDual ℝ _ u (WithLp.toLp 2 (-A X, -X))) = _
  rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  change -(inner ℝ u.fst (-A X) + inner ℝ u.snd (-X)) = _
  rw [inner_neg_right, inner_neg_right, ← A.adjoint_inner_left, inner_add_left]; ring

private lemma fenchelConj_linear_dual_of_eq (A : SymmFrobenius n →L[ℝ] F) (C : SymmFrobenius n)
    {u : WithLp 2 (F × SymmFrobenius n)} (heq : A.adjoint u.fst + u.snd = C) :
    let Φ : SymmFrobenius n → EReal := fun X ↦ (inner ℝ C X : EReal)
    let yStar := InnerProductSpace.toDual ℝ (WithLp 2 (F × SymmFrobenius n)) u
    TauCeti.fenchelConjugate TauCeti.strongDualPairing Φ (-yStar.comp (negDualAugMap A)) = 0 := by
  intro Φ yStar
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun X ↦ ?_)
    ((TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing Φ 0
      (-yStar.comp (negDualAugMap A))).trans_eq' (by simp [Φ]))
  rw [TauCeti.strongDualPairing_apply, fenchelConj_linear_dual_apply, heq]; norm_num [Φ]

private lemma fenchelConj_linear_dual_of_ne (A : SymmFrobenius n →L[ℝ] F) (C : SymmFrobenius n)
    {u : WithLp 2 (F × SymmFrobenius n)} (hne : A.adjoint u.fst + u.snd ≠ C) :
    let Φ : SymmFrobenius n → EReal := fun X ↦ (inner ℝ C X : EReal)
    let yStar := InnerProductSpace.toDual ℝ (WithLp 2 (F × SymmFrobenius n)) u
    TauCeti.fenchelConjugate TauCeti.strongDualPairing Φ (-yStar.comp (negDualAugMap A)) = ⊤ := by
  intro Φ yStar; refine eq_top_of_forall_coe_lt fun M ↦ ?_
  let D := A.adjoint u.fst + u.snd - C
  have hD : 0 < ‖D‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ hne (sub_eq_zero.1 h0))
  have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing Φ
    (((M + 1) / ‖D‖ ^ 2) • D) (-yStar.comp (negDualAugMap A))
  rw [TauCeti.strongDualPairing_apply, fenchelConj_linear_dual_apply] at hsub
  have hval : inner ℝ (A.adjoint u.fst + u.snd) (((M + 1) / ‖D‖ ^ 2) • D) -
      inner ℝ C (((M + 1) / ‖D‖ ^ 2) • D) = M + 1 := by
    rw [← inner_sub_left, show A.adjoint u.fst + u.snd - C = D from rfl,
      real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hD.ne']
  simp only [Φ, ← EReal.coe_sub] at hsub; rw [hval] at hsub
  exact (EReal.coe_lt_coe_iff.2 (lt_add_one M)).trans_le hsub

private lemma fenchelConj_augPenalty_of_mem (b : F) {r : ℝ≥0} (hr : 0 < r)
    (w : WithLp 2 (F × SymmFrobenius n)) {u : WithLp 2 (F × SymmFrobenius n)}
    (huZ : u.snd ∈ psdCone n) :
    let Ψ : WithLp 2 (F × SymmFrobenius n) → EReal := fun v ↦ (augPenaltyReal b r w v : EReal)
    let yStar := InnerProductSpace.toDual ℝ (WithLp 2 (F × SymmFrobenius n)) u
    TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ yStar =
      ((-inner ℝ b u.fst + ‖u - w‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal) := by
  intro Ψ yStar; have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun v ↦ ?_) ?_
  · simp only [TauCeti.strongDualPairing_apply, Ψ, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    dsimp only [yStar]; rw [InnerProductSpace.toDual_apply_apply]
    let p := (psdCone n).proj (w.snd + (r : ℝ) • v.snd)
    let q := (psdCone n).polar.proj (w.snd + (r : ℝ) • v.snd)
    let d₁ : F := (r : ℝ) • b + (r : ℝ) • v.fst
    have hpq : w.snd + ((r : ℝ) • v.snd - q) = p := by
      have hs := ((psdCone n).add_polar_proj_eq_self (w.snd + (r : ℝ) • v.snd)).symm
      change w.snd + (r : ℝ) • v.snd = p + q at hs; rw [← add_sub_assoc, hs]; abel
    have hpol : inner ℝ u.snd q ≤ 0 :=
      ProperCone.mem_polar_iff.mp ((psdCone n).polar.proj_mem _) u.snd huZ
    have hfst_id := norm_sq_diff_add u.fst w.fst d₁
    rw [show inner ℝ u.fst d₁ = (r : ℝ) * inner ℝ b u.fst + (r : ℝ) * inner ℝ u.fst v.fst by
      dsimp only [d₁]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm u.fst b]] at hfst_id
    have hsnd_id := norm_sq_diff_add u.snd w.snd ((r : ℝ) • v.snd - q)
    rw [hpq, inner_sub_right, real_inner_smul_right] at hsnd_id
    have huv :
        inner ℝ u v = inner ℝ u.fst v.fst + inner ℝ u.snd v.snd := WithLp.prod_inner_apply u v
    have huw : ‖u - w‖ ^ 2 = ‖u.fst - w.fst‖ ^ 2 + ‖u.snd - w.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (x := u - w)
    have hmul : 2 * (r : ℝ) * ((-inner ℝ b u.fst + ‖u - w‖ ^ 2 / (2 * (r : ℝ))) -
          (inner ℝ u v - augPenaltyReal b r w v)) =
        ‖u.fst - (w.fst + d₁)‖ ^ 2 + ‖u.snd - p‖ ^ 2 - 2 * inner ℝ u.snd q := by
      rw [huw, huv]; dsimp only [augPenaltyReal]
      rw [show w.fst + (r : ℝ) • b + (r : ℝ) • v.fst = w.fst + d₁ by dsimp only [d₁]; abel]
      change 2 * (r : ℝ) * ((-inner ℝ b u.fst + (‖u.fst - w.fst‖ ^ 2 + ‖u.snd - w.snd‖ ^ 2) /
        (2 * (r : ℝ))) - (inner ℝ u.fst v.fst + inner ℝ u.snd v.snd - (1 / (2 * (r : ℝ))) *
        (‖w.fst + d₁‖ ^ 2 + ‖p‖ ^ 2 - ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2))) = _; field_simp; linarith
    have hnn : 0 ≤ 2 * (r : ℝ) * ((-inner ℝ b u.fst + ‖u - w‖ ^ 2 / (2 * (r : ℝ))) -
        (inner ℝ u v - augPenaltyReal b r w v)) := by
      rw [hmul]; linarith [sq_nonneg ‖u.fst - (w.fst + d₁)‖, sq_nonneg ‖u.snd - p‖]
    linarith [nonneg_of_mul_nonneg_right hnn (by positivity)]
  · let vStar : WithLp 2 (F × SymmFrobenius n) := WithLp.toLp 2
      ((r : ℝ)⁻¹ • (u.fst - w.fst - (r : ℝ) • b), (r : ℝ)⁻¹ • (u.snd - w.snd))
    refine (TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing Ψ vStar yStar).trans_eq' ?_
    simp only [TauCeti.strongDualPairing_apply, Ψ, augPenaltyReal, ← EReal.coe_sub,
      EReal.coe_eq_coe_iff]
    dsimp only [yStar]; rw [InnerProductSpace.toDual_apply_apply]
    have hf : w.fst + (r : ℝ) • b + (r : ℝ) • vStar.fst = u.fst := by
      change w.fst + (r : ℝ) • b + (r : ℝ) • ((r : ℝ)⁻¹ • (u.fst - w.fst - (r : ℝ) • b)) = _
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]; abel
    have hs : w.snd + (r : ℝ) • vStar.snd = u.snd := by
      change w.snd + (r : ℝ) • ((r : ℝ)⁻¹ • (u.snd - w.snd)) = u.snd
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]; abel
    rw [hf, hs, ProperCone.proj_of_mem huZ, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
    change inner ℝ u.fst ((r : ℝ)⁻¹ • (u.fst - w.fst - (r : ℝ) • b)) +
        inner ℝ u.snd ((r : ℝ)⁻¹ • (u.snd - w.snd)) -
        1 / (2 * (r : ℝ)) * (‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 - ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2) =
      -inner ℝ b u.fst + (‖u.fst - w.fst‖ ^ 2 + ‖u.snd - w.snd‖ ^ 2) / (2 * (r : ℝ))
    rw [real_inner_smul_right, real_inner_smul_right, inner_sub_right, inner_sub_right,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_sub_sq_real u.fst w.fst, norm_sub_sq_real u.snd w.snd,
      real_inner_comm u.fst b]; field_simp; ring

private lemma fenchelConj_augPenalty_of_notMem (b : F) {r : ℝ≥0} (hr : 0 < r)
    (w : WithLp 2 (F × SymmFrobenius n)) {u : WithLp 2 (F × SymmFrobenius n)}
    (huZ : u.snd ∉ psdCone n) :
    let Ψ : WithLp 2 (F × SymmFrobenius n) → EReal := fun v ↦ (augPenaltyReal b r w v : EReal)
    let yStar := InnerProductSpace.toDual ℝ (WithLp 2 (F × SymmFrobenius n)) u
    TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ yStar = ⊤ := by
  intro Ψ yStar; refine eq_top_of_forall_coe_lt fun M ↦ ?_
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr; let q₀ := (psdCone n).polar.proj u.snd
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ huZ (by
    have hsum := (psdCone n).add_polar_proj_eq_self u.snd; change _ + q₀ = u.snd at hsum
    rw [h0, add_zero] at hsum; exact hsum ▸ (psdCone n).proj_mem u.snd)
  have hq₀_pos : 0 < ‖q₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hq₀_ne)
  have hinner_q₀ : inner ℝ u.snd q₀ = ‖q₀‖ ^ 2 := by
    conv_lhs => rw [← (psdCone n).add_polar_proj_eq_self u.snd]
    rw [inner_add_left, (psdCone n).inner_proj_polar_proj u.snd,
      real_inner_self_eq_norm_sq, zero_add]
  let c₀ : ℝ := (1 / (2 * (r : ℝ))) * (‖w.fst + (r : ℝ) • b‖ ^ 2 - ‖w.fst‖ ^ 2)
  let t : ℝ := max 0 ((M + 1 + c₀) / ‖q₀‖ ^ 2)
  have ht_ge : M + 1 + c₀ ≤ t * ‖q₀‖ ^ 2 := (div_le_iff₀ hq₀_pos).1 (le_max_right _ _)
  have hproj_le : ‖(psdCone n).proj (w.snd + (r : ℝ) • (t • q₀))‖ ≤ ‖w.snd‖ := by
    have hpol : ((r : ℝ) * t) • q₀ ∈ (psdCone n).polar := (psdCone n).polar.smul_mem
      ((psdCone n).polar.proj_mem u.snd) (mul_nonneg hr_pos.le (le_max_left (0 : ℝ) _))
    have hlip := (psdCone n).lipschitzWith_one_proj.dist_le_mul
      (w.snd + ((r : ℝ) * t) • q₀) (((r : ℝ) * t) • q₀)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ProperCone.proj_eq_zero_iff.2 hpol,
      sub_zero, add_sub_cancel_right] at hlip; rwa [smul_smul]
  have hψ_le : augPenaltyReal b r w (WithLp.toLp 2 (0, t • q₀)) ≤ c₀ := by
    dsimp only [augPenaltyReal, c₀]
    have hsq : ‖(psdCone n).proj (w.snd + (r : ℝ) • (t • q₀))‖ ^ 2 - ‖w.snd‖ ^ 2 ≤ 0 :=
      sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) hproj_le 2)
    change 1 / (2 * (r : ℝ)) * (‖w.fst + (r : ℝ) • b + (r : ℝ) • (0 : F)‖ ^ 2 +
      ‖(psdCone n).proj (w.snd + (r : ℝ) • (t • q₀))‖ ^ 2 - ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2) ≤ _
    rw [smul_zero, add_zero]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing Ψ
    (WithLp.toLp 2 (0, t • q₀)) yStar
  simp only [TauCeti.strongDualPairing_apply, Ψ, ← EReal.coe_sub] at hsub
  dsimp only [yStar] at hsub; rw [InnerProductSpace.toDual_apply_apply] at hsub
  have hinner_v : inner ℝ u (WithLp.toLp 2 ((0 : F), t • q₀)) = t * ‖q₀‖ ^ 2 := by
    rw [WithLp.prod_inner_apply]; change inner ℝ u.fst 0 + inner ℝ u.snd (t • q₀) = _
    rw [inner_zero_right, zero_add, real_inner_smul_right, hinner_q₀]
  exact (EReal.coe_lt_coe_iff.2 (by rw [hinner_v]; linarith)).trans_le hsub

/-- Fenchel–Rockafellar dual representation of the augmented dual function
`primalAugDualFun A b C r w = ⨆ u, -(primalALMNegDualObj A b C u + ‖u - w‖^2 / (2r))`. -/
theorem primalAugDualFun_eq_iSup_dual (A : SymmFrobenius n →L[ℝ] F) (b : F)
    (C : SymmFrobenius n) {r : ℝ≥0} (hr : 0 < r) (w : WithLp 2 (F × SymmFrobenius n)) :
    primalAugDualFun A b C r w = ⨆ u : WithLp 2 (F × SymmFrobenius n),
      -(primalALMNegDualObj A b C u + ((‖u - w‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal)) := by
  classical
  let Φ : SymmFrobenius n → EReal := fun X ↦ (inner ℝ C X : EReal)
  let Ψ : WithLp 2 (F × SymmFrobenius n) → EReal := fun v ↦ (augPenaltyReal b r w v : EReal)
  let fstL := WithLp.fstL 2 ℝ F (SymmFrobenius n)
  let sndL := WithLp.sndL 2 ℝ F (SymmFrobenius n)
  let T := negDualAugMap A
  have hΦ_conv : Convex ℝ {p : SymmFrobenius n × ℝ | Φ p.1 ≤ p.2} := fun p₁ hp₁ p₂ hp₂ a b' ha
      hb hab ↦ by
    simp only [Set.mem_ofPred_eq, Φ, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.fst_add,
      Prod.smul_snd, Prod.snd_add, smul_eq_mul, inner_add_right, real_inner_smul_right] at hp₁ hp₂ ⊢
    nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]
  have hψ_cont : Continuous (augPenaltyReal b r w) :=
    continuous_const.mul ((((continuous_const.add (fstL.continuous.const_smul (r : ℝ))).norm.pow
      2).add (((ProperCone.continuous_proj _).comp (continuous_const.add
      (sndL.continuous.const_smul (r : ℝ)))).norm.pow 2)).sub continuous_const |>.sub
      continuous_const)
  have hq : TauCeti.HasFenchelQualification Φ Ψ T := TauCeti.hasFenchelQualification_iff.2
    ⟨fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ EReal.coe_ne_bot _, 0,
      augPenaltyReal b r w ⁻¹' Set.Iio (augPenaltyReal b r w (T 0) + 1),
      augPenaltyReal b r w (T 0) + 1,
      hψ_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _)),
      EReal.coe_ne_top _, fun _ hv ↦ EReal.coe_le_coe_iff.2 (le_of_lt hv)⟩
  have hstrong := TauCeti.fenchelPrimalVal_eq_fenchelDualVal hΦ_conv
    (convex_epigraph_primalAugPenalty b hr w) hq
  have hprimal : TauCeti.fenchelPrimalVal Φ Ψ T = primalAugDualFun A b C r w := by
    rw [TauCeti.fenchelPrimalVal_def, primalAugDualFun_def]; congr 1; ext X
    change (inner ℝ C X : EReal) + (augPenaltyReal b r w (WithLp.toLp 2 (-A X, -X)) : EReal) = _
    rw [← EReal.coe_add, primalAugLagrangian_def]; congr 2; dsimp only [augPenaltyReal]
    rw [show (WithLp.toLp 2 (-A X, -X)).fst = -A X from rfl,
      show (WithLp.toLp 2 (-A X, -X)).snd = -X from rfl,
      show w.fst + (r : ℝ) • b + (r : ℝ) • -A X = w.fst + (r : ℝ) • (b - A X) by module,
      show w.snd + (r : ℝ) • -X = w.snd - (r : ℝ) • X by module]
  have hterm (u : WithLp 2 (F × SymmFrobenius n)) :
      let yStar := InnerProductSpace.toDual ℝ (WithLp 2 (F × SymmFrobenius n)) u;
      -(TauCeti.fenchelConjugate TauCeti.strongDualPairing Φ (-yStar.comp T) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ yStar) =
        -(primalALMNegDualObj A b C u + ((‖u - w‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal)) := by
    intro yStar; by_cases hFeas : u.snd ∈ psdCone n ∧ A.adjoint u.fst + u.snd = C
    · rw [fenchelConj_linear_dual_of_eq A C hFeas.2, fenchelConj_augPenalty_of_mem b hr w hFeas.1,
        zero_add, primalALMNegDualObj_of_mem hFeas]; simp only [inner_neg_left, ← EReal.coe_add]
    · rw [primalALMNegDualObj_of_notMem hFeas, EReal.top_add_coe, EReal.neg_top]
      by_cases hZ : u.snd ∈ psdCone n
      · rw [fenchelConj_linear_dual_of_ne A C (fun heq ↦ hFeas ⟨hZ, heq⟩),
          fenchelConj_augPenalty_of_mem b hr w hZ, EReal.top_add_coe, EReal.neg_top]
      · rw [fenchelConj_augPenalty_of_notMem b hr w hZ, EReal.add_top_of_ne_bot
          (TauCeti.fenchelConjugate_ne_bot (B := TauCeti.strongDualPairing) (f := Φ)
            (x := (0 : SymmFrobenius n)) (EReal.coe_ne_top _) _), EReal.neg_top]
  have hdual : TauCeti.fenchelDualVal Φ Ψ T = ⨆ u : WithLp 2 (F × SymmFrobenius n),
      -(primalALMNegDualObj A b C u + ((‖u - w‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal)) := by
    rw [TauCeti.fenchelDualVal_def]
    refine le_antisymm (iSup_le fun yStar ↦ ?_) (iSup_le fun u ↦ ?_)
    · set u := (InnerProductSpace.toDual ℝ (WithLp 2 (F × SymmFrobenius n))).symm yStar
      rw [show yStar = InnerProductSpace.toDual ℝ _ u from
        ((InnerProductSpace.toDual ℝ _).apply_symm_apply yStar).symm, hterm u]
      exact le_iSup (fun v ↦
        -(primalALMNegDualObj A b C v + ((‖v - w‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal))) u
    · rw [← hterm u]; exact le_iSup (fun yStar : StrongDual ℝ (WithLp 2 (F × SymmFrobenius n)) ↦
        -(TauCeti.fenchelConjugate TauCeti.strongDualPairing Φ (-yStar.comp T) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ yStar))
        (InnerProductSpace.toDual ℝ (WithLp 2 (F × SymmFrobenius n)) u)
  rw [← hprimal, ← hdual, hstrong]

/-- **Moreau-envelope identification (`prop:Moreau-envelope`, Rockafellar Thm 3.2)**:
when `(ProperCone.psdCone n).dualFeasible A C` is nonempty and `r > 0`,
`g_r(w) = -moreauEnvelope (primalALMNegDualObj A b C) r w`, attained on the dual side at
`u★ = prox_{r, -g_0}(w)`. -/
theorem primalAugDualFun_eq_moreauEnvelope (A : SymmFrobenius n →L[ℝ] F) (b : F)
    (C : SymmFrobenius n) (hD_feas : ((psdCone n).dualFeasible A C).Nonempty)
    {r : ℝ≥0} (hr : 0 < r) (w : WithLp 2 (F × SymmFrobenius n)) :
    let uStar := TauCeti.proximalMap (primalALMNegDualObj A b C) r w
    primalAugDualFun A b C r w =
        -((TauCeti.moreauEnvelope (primalALMNegDualObj A b C) r w : ℝ) : EReal) ∧
      uStar.snd ∈ psdCone n ∧ A.adjoint uStar.fst + uStar.snd = C ∧
      primalAugDualFun A b C r w =
        primalDualFun A b C uStar - ((‖uStar - w‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal) := by
  intro uStar
  have hφ := isProper_primalALMNegDualObj (b := b) hD_feas
  have hconv := convex_epigraph_primalALMNegDualObj A b C
  have hlsc := lowerSemicontinuous_primalALMNegDualObj A b C
  have henv : primalAugDualFun A b C r w =
      -((TauCeti.moreauEnvelope (primalALMNegDualObj A b C) r w : ℝ) : EReal) := by
    rw [primalAugDualFun_eq_iSup_dual A b C hr w,
      TauCeti.coe_moreauEnvelope_eq_moreauYosida hφ hconv hlsc hr w, TauCeti.moreauYosida_eq_iInf]
    simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hr]
    rw [neg_iInf_ereal]; congr 1; ext u; rw [dist_comm, dist_eq_norm]
  have hu : uStar.snd ∈ psdCone n ∧ A.adjoint uStar.fst + uStar.snd = C := by
    by_contra hnot
    exact TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hr w (primalALMNegDualObj_of_notMem hnot)
  refine ⟨henv, hu.1, hu.2, ?_⟩
  rw [henv, TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hr w,
    primalALMNegDualObj_of_mem hu, EReal.toReal_coe, primalDualFun_of_eq hu.2, inner_neg_left,
    ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff, norm_sub_rev uStar w]; ring

/-- **Primal attainment under dual Slater's condition**: if
`(ProperCone.psdCone n).HasDualSlater A C` and `r > 0`, then `X ↦ L_r(X, w)` attains its global
minimum on `Matrix.SymmFrobenius n`. -/
theorem exists_isMinOn_primalAugLagrangian_of_hasDualSlater {A : SymmFrobenius n →L[ℝ] F} (b : F)
    {C : SymmFrobenius n} (hD_sl : (psdCone n).HasDualSlater A C) {r : ℝ≥0} (hr : 0 < r)
    (w : WithLp 2 (F × SymmFrobenius n)) : ∃ X_min : SymmFrobenius n,
      IsMinOn (fun X ↦ primalAugLagrangian A b C r X w) Set.univ X_min ∧
        primalAugDualFun A b C r w = (primalAugLagrangian A b C r X_min w : EReal) := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  obtain ⟨ybar, hybar⟩ := hD_sl; rw [ProperCone.innerDual_psdCone] at hybar
  let Sbar := C - A.adjoint ybar
  obtain ⟨δ, hδ, hδ_bound⟩ := ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos
    fun _ hY hY0 ↦ ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hybar hY hY0
  rw [ProperCone.innerDual_psdCone] at hδ_bound
  let K₀ : ℝ := (‖w.fst + (r : ℝ) • b‖ ^ 2 + 2 * ‖w.snd‖ ^ 2 + ‖w.fst‖ ^ 2) / (2 * (r : ℝ)) +
    ‖ybar‖ ^ 2 / (r : ℝ) + 2 * ‖Sbar‖ ^ 2 / (r : ℝ)
  have hcoercive (X : SymmFrobenius n) : δ * ‖(psdCone n).proj X‖ +
      ((r : ℝ) / 8) * ‖(psdCone n).polar.proj X‖ ^ 2 - K₀ ≤ primalAugLagrangian A b C r X w := by
    let Xpos := (psdCone n).proj X; let Xneg := (psdCone n).polar.proj X
    have hX_split : X = Xpos + Xneg := ((psdCone n).add_polar_proj_eq_self X).symm
    have hX_orth : inner ℝ Xneg Xpos = 0 := by
      rw [real_inner_comm]; exact (psdCone n).inner_proj_polar_proj X
    have hSX : inner ℝ Sbar X = inner ℝ Sbar Xpos + inner ℝ Sbar Xneg := by
      conv_lhs => rw [hX_split, inner_add_right]
    have hC_split : inner ℝ C X = inner ℝ Sbar Xpos + inner ℝ Sbar Xneg + inner ℝ ybar (A X) := by
      rw [show C = Sbar + A.adjoint ybar by simp [Sbar], inner_add_left, A.adjoint_inner_left, hSX]
    have h1 := hδ_bound Xpos ((psdCone n).proj_mem X)
    have h2 : -(‖Sbar‖ * ‖Xneg‖) ≤ inner ℝ Sbar Xneg := by
      linarith [(abs_le.1 (abs_real_inner_le_norm Sbar Xneg)).1]
    have h3 : -(‖ybar‖ * ‖A X‖) ≤ inner ℝ ybar (A X) := by
      linarith [(abs_le.1 (abs_real_inner_le_norm ybar (A X))).1]
    have hfst_lb : ((r : ℝ) ^ 2 / 2) * ‖A X‖ ^ 2 - ‖w.fst + (r : ℝ) • b‖ ^ 2 ≤
        ‖w.fst + (r : ℝ) • (b - A X)‖ ^ 2 := by
      have hsq := sq_norm_sub_ge_half_norm_sq_sub (w.fst + (r : ℝ) • b) ((r : ℝ) • A X)
      rw [show w.fst + (r : ℝ) • b - (r : ℝ) • A X = w.fst + (r : ℝ) • (b - A X) by module,
        norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow] at hsq; linarith
    have hsnd_lb : ((r : ℝ) ^ 2 / 2) * ‖Xneg‖ ^ 2 - ‖w.snd‖ ^ 2 ≤
        ‖(psdCone n).proj (w.snd - (r : ℝ) • X)‖ ^ 2 := by
      let Zplus := (psdCone n).proj (w.snd - (r : ℝ) • X)
      rcases le_or_gt ((r : ℝ) * ‖Xneg‖) ‖w.snd‖ with hle | hlt
      · exact (by nlinarith [pow_le_pow_left₀ (by positivity) hle 2] :
          ((r : ℝ) ^ 2 / 2) * ‖Xneg‖ ^ 2 - ‖w.snd‖ ^ 2 ≤ 0).trans (sq_nonneg _)
      · have hXneg_pos : 0 < ‖Xneg‖ := by nlinarith [norm_nonneg w.snd]
        have hinner_le := ProperCone.mem_polar_iff.mp ((psdCone n).sub_proj_mem_polar
          (w.snd - (r : ℝ) • X)) (-Xneg) (ProperCone.mem_polar_psdCone_iff.mp
          ((psdCone n).polar.proj_mem X))
        have hlhs : inner ℝ (-Xneg) (w.snd - (r : ℝ) • X) =
            -inner ℝ Xneg w.snd + (r : ℝ) * ‖Xneg‖ ^ 2 := by
          rw [inner_sub_right, inner_neg_left, inner_neg_left, real_inner_smul_right]
          conv_lhs => rw [hX_split, inner_add_right, hX_orth, zero_add, real_inner_self_eq_norm_sq]
          ring
        have hcs_w := (abs_le.1 (abs_real_inner_le_norm Xneg w.snd)).2
        have hcs_z : inner ℝ (-Xneg) Zplus ≤ ‖Xneg‖ * ‖Zplus‖ := by
          simpa only [norm_neg] using (abs_le.1 (abs_real_inner_le_norm (-Xneg) Zplus)).2
        rw [inner_sub_right, hlhs] at hinner_le
        have hlin : (r : ℝ) * ‖Xneg‖ - ‖w.snd‖ ≤ ‖Zplus‖ :=
          le_of_mul_le_mul_left (by nlinarith) hXneg_pos
        nlinarith [pow_le_pow_left₀ (by linarith) hlin 2,
          sq_nonneg ((r : ℝ) * ‖Xneg‖ - 2 * ‖w.snd‖)]
    have hA_sq : 0 ≤ ((r : ℝ) / 4) * ‖A X‖ ^ 2 - ‖ybar‖ * ‖A X‖ + ‖ybar‖ ^ 2 / (r : ℝ) := by
      nlinarith [sq_nonneg (‖A X‖ - 2 * ‖ybar‖ / (r : ℝ)),
        show (r : ℝ) / 4 * (‖A X‖ - 2 * ‖ybar‖ / (r : ℝ)) ^ 2 =
          ((r : ℝ) / 4) * ‖A X‖ ^ 2 - ‖ybar‖ * ‖A X‖ + ‖ybar‖ ^ 2 / (r : ℝ) by field_simp; ring]
    have hXneg_sq :
        0 ≤ ((r : ℝ) / 8) * ‖Xneg‖ ^ 2 - ‖Sbar‖ * ‖Xneg‖ + 2 * ‖Sbar‖ ^ 2 / (r : ℝ) := by
      nlinarith [sq_nonneg (‖Xneg‖ - 4 * ‖Sbar‖ / (r : ℝ)),
        show (r : ℝ) / 8 * (‖Xneg‖ - 4 * ‖Sbar‖ / (r : ℝ)) ^ 2 = ((r : ℝ) / 8) * ‖Xneg‖ ^ 2 -
          ‖Sbar‖ * ‖Xneg‖ + 2 * ‖Sbar‖ ^ 2 / (r : ℝ) by field_simp; ring]
    have hpen_num : ((r : ℝ) ^ 2 / 2) * ‖A X‖ ^ 2 - ‖w.fst + (r : ℝ) • b‖ ^ 2 +
          (((r : ℝ) ^ 2 / 2) * ‖Xneg‖ ^ 2 - ‖w.snd‖ ^ 2) - ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2 ≤
        ‖w.fst + (r : ℝ) • (b - A X)‖ ^ 2 +
          ‖(psdCone n).proj (w.snd - (r : ℝ) • X)‖ ^ 2 - ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2 := by linarith
    have hpen_lb : ((r : ℝ) / 4) * ‖A X‖ ^ 2 + ((r : ℝ) / 4) * ‖Xneg‖ ^ 2 -
          (‖w.fst + (r : ℝ) • b‖ ^ 2 + 2 * ‖w.snd‖ ^ 2 + ‖w.fst‖ ^ 2) / (2 * (r : ℝ)) ≤
        (1 / (2 * (r : ℝ))) * (‖w.fst + (r : ℝ) • (b - A X)‖ ^ 2 +
          ‖(psdCone n).proj (w.snd - (r : ℝ) • X)‖ ^ 2 - ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2) :=
      (le_of_eq (by field_simp; ring)).trans (mul_le_mul_of_nonneg_left hpen_num (by positivity))
    rw [primalAugLagrangian_def]; dsimp only [K₀]; linarith
  let c₀ := primalAugLagrangian A b C r 0 w; let c₁ := max 0 (c₀ + K₀ + 1)
  let R := max (c₁ / δ) (Real.sqrt (8 * c₁ / (r : ℝ))) * 2 + 1; have hR_pos : 0 < R := by positivity
  have hL_cont : Continuous fun X ↦ primalAugLagrangian A b C r X w :=
    (continuous_const.inner continuous_id).add (continuous_const.mul
      ((((continuous_const.add ((continuous_const.sub A.continuous).const_smul (r : ℝ))).norm.pow
        2).add (((ProperCone.continuous_proj _).comp (continuous_const.sub
        (continuous_id.const_smul (r : ℝ)))).norm.pow 2)).sub continuous_const |>.sub
        continuous_const))
  obtain ⟨X_min, _, hX_ball⟩ := (isCompact_closedBall (0 : SymmFrobenius n) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hL_cont.continuousOn
  have hX_min : IsMinOn (fun X ↦ primalAugLagrangian A b C r X w) Set.univ X_min := by
    rw [isMinOn_univ_iff]; intro X; by_cases hX : X ∈ Metric.closedBall (0 : SymmFrobenius n) R
    · exact hX_ball hX
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hX
      have hnorm_sum : ‖X‖ ≤ ‖(psdCone n).proj X‖ + ‖(psdCone n).polar.proj X‖ :=
        ((congrArg norm ((psdCone n).add_polar_proj_eq_self X)).symm.le).trans (norm_add_le _ _)
      have h0_le : primalAugLagrangian A b C r X_min w ≤ c₀ :=
        hX_ball (Metric.mem_closedBall_self hR_pos.le)
      have hc₀_lt : c₀ < primalAugLagrangian A b C r X w := by
        have hc := hcoercive X; have hc₁ : c₀ + K₀ + 1 ≤ c₁ := le_max_right 0 _
        rcases le_or_gt (R / 2) ‖(psdCone n).proj X‖ with hpos | hneg
        · have hR_ge : c₁ / δ ≤ R / 2 := by
            dsimp only [R]; linarith [le_max_left (c₁ / δ) (Real.sqrt (8 * c₁ / (r : ℝ)))]
          have h1 : c₁ ≤ δ * ‖(psdCone n).proj X‖ := (mul_div_cancel₀ _ hδ.ne').symm.le.trans
            (mul_le_mul_of_nonneg_left (hR_ge.trans hpos) hδ.le)
          linarith [(by positivity : 0 ≤ (r : ℝ) / 8 * ‖(psdCone n).polar.proj X‖ ^ 2)]
        · have hR_ge : Real.sqrt (8 * c₁ / (r : ℝ)) ≤ R / 2 := by
            dsimp only [R]; linarith [le_max_right (c₁ / δ) (Real.sqrt (8 * c₁ / (r : ℝ)))]
          have hsq : 8 * c₁ / (r : ℝ) ≤ ‖(psdCone n).polar.proj X‖ ^ 2 := by
            simpa only [Real.sq_sqrt (by positivity : 0 ≤ 8 * c₁ / (r : ℝ))] using
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (hR_ge.trans (by linarith :
                R / 2 ≤ ‖(psdCone n).polar.proj X‖)) 2
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (r : ℝ) / 8)
          have heq : (r : ℝ) / 8 * (8 * c₁ / (r : ℝ)) = c₁ := by field_simp
          linarith [mul_nonneg hδ.le (norm_nonneg ((psdCone n).proj X))]
      exact h0_le.trans hc₀_lt.le
  refine ⟨X_min, hX_min, le_antisymm (primalAugDualFun_le A b C r X_min w) ?_⟩
  rw [primalAugDualFun_def]; exact le_iInf fun X ↦ EReal.coe_le_coe_iff.2 (hX_min (Set.mem_univ X))

/-- **PPM–ALM bridge (`prop:PPM-ALM-review`, Rockafellar Prop 6)**:
when `(ProperCone.psdCone n).dualFeasible A C` is nonempty and `r > 0`,
`‖w^+ - prox_{r, -g_0}(w)‖^2 / (2r) ≤ L_r(X, w) - g_r(w)`. -/
theorem primalALM_ppm_bridge (A : SymmFrobenius n →L[ℝ] F) (b : F) (C : SymmFrobenius n)
    (hD_feas : ((psdCone n).dualFeasible A C).Nonempty) {r : ℝ≥0} (hr : 0 < r)
    (X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) :
    ((‖primalALMNextDual A b r X w - TauCeti.proximalMap (primalALMNegDualObj A b C) r w‖ ^ 2 /
        (2 * (r : ℝ)) : ℝ) : EReal) ≤
      (primalAugLagrangian A b C r X w : EReal) - primalAugDualFun A b C r w := by
  let p := TauCeti.proximalMap (primalALMNegDualObj A b C) r w
  obtain ⟨henv, hpZ, hpEq, _⟩ := primalAugDualFun_eq_moreauEnvelope A b C hD_feas hr w
  have hmoreau := (primalAugLagrangian_moreau_identity A b C hr X w p hpZ hpEq).2
  have henv_att := TauCeti.moreauEnvelope_eq_toReal_add_div
    (isProper_primalALMNegDualObj (b := b) hD_feas) (convex_epigraph_primalALMNegDualObj A b C)
    (lowerSemicontinuous_primalALMNegDualObj A b C) hr w
  rw [primalALMNegDualObj_of_mem ⟨hpZ, hpEq⟩, EReal.toReal_coe, inner_neg_left,
    norm_sub_rev w p] at henv_att
  rw [henv, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff, norm_sub_rev _ p]; linarith

end AlgebraicAndFenchel

end MoreauEnvelopeAndPPMBridge

/-! ### Reduction from Primal ALM Stopping Criteria to Inexact PPM -/

section PPMReduction

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Upper and lower real bounds on `L_r(X, w) - g_r(w).toReal` under a real gap `η`. -/
theorem primalALM_augGap_bounds {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} (hD_feas : ((psdCone n).dualFeasible A C).Nonempty) {r : ℝ≥0}
    (hr : 0 < r) (X : SymmFrobenius n) (w : WithLp 2 (F × SymmFrobenius n)) {η : ℝ}
    (hgap : (primalAugLagrangian A b C r X w : EReal) ≤ primalAugDualFun A b C r w + (η : EReal)) :
    0 ≤ primalAugLagrangian A b C r X w - (primalAugDualFun A b C r w).toReal ∧
      primalAugLagrangian A b C r X w - (primalAugDualFun A b C r w).toReal ≤ η := by
  obtain ⟨henv, _, _, _⟩ := primalAugDualFun_eq_moreauEnvelope A b C hD_feas hr w
  have hle := primalAugDualFun_le A b C r X w
  rw [henv, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hle
  rw [henv, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hgap
  rw [henv, ← EReal.coe_neg, EReal.toReal_coe]; exact ⟨by linarith, by linarith⟩

private lemma norm_sub_proximalMap_le_of_primalALM_gap {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} (hD_feas : ((psdCone n).dualFeasible A C).Nonempty)
    {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {X : ℕ → SymmFrobenius n}
    {w : ℕ → WithLp 2 (F × SymmFrobenius n)} (hupd : SatisfiesPrimalALMUpdates A b r X w)
    {k : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hgap : (primalAugLagrangian A b C (r k) (X (k + 1)) (w k) : EReal) ≤
      primalAugDualFun A b C (r k) (w k) + ((η ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)) :
    ‖w (k + 1) - TauCeti.proximalMap (primalALMNegDualObj A b C) (r k) (w k)‖ ≤ η := by
  have hbridge := primalALM_ppm_bridge A b C hD_feas (hr k) (X (k + 1)) (w k)
  rw [← hupd k] at hbridge
  obtain ⟨henv, _, _, _⟩ := primalAugDualFun_eq_moreauEnvelope A b C hD_feas (hr k) (w k)
  rw [henv, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hbridge
  have hgap_le := (primalALM_augGap_bounds hD_feas (hr k) (X (k + 1)) (w k) hgap).2
  rw [henv, ← EReal.coe_neg, EReal.toReal_coe] at hgap_le
  have h2r : (0 : ℝ) < 2 * (r k : ℝ) := mul_pos two_pos (NNReal.coe_pos.2 (hr k))
  have hsq : ‖w (k + 1) - TauCeti.proximalMap (primalALMNegDualObj A b C) (r k) (w k)‖ ^ 2 ≤
      η ^ 2 := (div_le_div_iff_of_pos_right h2r).1 (by linarith)
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg η]) hη).2

/-- Stopping criterion `(A')` implies `SatisfiesPPMStoppingA` on `primalALMNegDualObj`. -/
theorem satisfiesPPMStoppingA_of_primalALM {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} (hD_feas : ((psdCone n).dualFeasible A C).Nonempty)
    {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {X : ℕ → SymmFrobenius n}
    {w : ℕ → WithLp 2 (F × SymmFrobenius n)} {ε : ℕ → ℝ}
    (hupd : SatisfiesPrimalALMUpdates A b r X w)
    (hA : SatisfiesPrimalALMStoppingA A b C r X w ε) :
    SatisfiesPPMStoppingA (primalALMNegDualObj A b C) r w ε :=
  ⟨hA.1, hA.2.1, fun k ↦ norm_sub_proximalMap_le_of_primalALM_gap hD_feas hr hupd (hA.1 k)
    (hA.2.2 k)⟩

/-- Stopping criterion `(B')` implies `SatisfiesPPMStoppingB` on `primalALMNegDualObj`. -/
theorem satisfiesPPMStoppingB_of_primalALM {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} (hD_feas : ((psdCone n).dualFeasible A C).Nonempty)
    {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {X : ℕ → SymmFrobenius n}
    {w : ℕ → WithLp 2 (F × SymmFrobenius n)} {δ : ℕ → ℝ}
    (hupd : SatisfiesPrimalALMUpdates A b r X w)
    (hB : SatisfiesPrimalALMStoppingB A b C r X w δ) :
    SatisfiesPPMStoppingB (primalALMNegDualObj A b C) r w δ :=
  ⟨hB.1, hB.2.1, fun k ↦ norm_sub_proximalMap_le_of_primalALM_gap hD_feas hr hupd
    (mul_nonneg (hB.1 k) (norm_nonneg _)) (by simpa only [mul_pow] using hB.2.2 k)⟩

end PPMReduction

end Papers.arxiv_2410_22683
