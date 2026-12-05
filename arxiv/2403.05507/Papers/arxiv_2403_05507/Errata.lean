/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "The Michaelis--Menten reaction at low
substrate concentrations: Pseudo-first-order kinetics and conditions for timescale separation",
arXiv:2403.05507 (2024-03-08), https://arxiv.org/abs/2403.05507. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_05507.Comparison

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Monotone

/-!
# Counterexamples for Source Statement Discrepancies

Formal counterexamples on genuine canonical carriers verifying all standing and local hypotheses of
the paper for the three source statement discrepancies in `sm_5.tex`
(`arXiv:2403.05507`, 2024-03-08):

1. **Proposition 1 (lines 196–203)**: omitting the requirement that the comparison trajectory
   `G(t, z)` remain in `D` makes both bullets false (`erratum1_prop1_upper_counterexample` and
   `erratum1_prop1_lower_counterexample`).
2. **Lemma 2 (`\label{snore}`, lines 342–365)**: the first displayed formula (lines 350–355) has
   the opposite sign at `t = 0` (`![-s₀, 0]` instead of `![s₀, 0]`), so for all `α, β, γ > 0`
   with `γ > β` and `s₀ ≠ 0` it agrees neither with the initial condition, nor with the second
   display, nor with the IVP solution (`erratum2_lemma2_first_display_counterexample`).
3. **Remark 3 (line 518)**: the inequality `s₀ / K_S < s₀ / K_M` is reversed for every tuple of
   positive rate constants (`erratum3_remark3_reversed_ineq`).

## Main declarations

- `Papers.arxiv_2403_05507.erratum1_prop1_upper_counterexample`
- `Papers.arxiv_2403_05507.erratum1_prop1_lower_counterexample`
- `Papers.arxiv_2403_05507.placeholderSolFirstDisplayUnrepaired`
- `Papers.arxiv_2403_05507.erratum2_lemma2_first_display_counterexample`
- `Papers.arxiv_2403_05507.erratum3_remark3_reversed_ineq`

## Source correspondence

- Source: `sm_5.tex` (`arXiv:2403.05507`, 2024-03-08).
- Proposition 1 (lines 196–203), Lemma `\ref{snore}` (lines 350–355), Remark 3 (line 518).
- Full documentation in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2403_05507

open ODE

/-! ### 1. Proposition 1: Omitted Invariance of the Comparison Trajectory in `D` -/

section Prop1Errata

private lemma zero_field_posInvariant (D : Set (Fin 2 → ℝ)) {T : ℝ}
    {w₀ : Fin 2 → ℝ} (hw₀ : w₀ ∈ D) {w : ℝ → (Fin 2 → ℝ)}
    (hw : IsLocalForwardODESol (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) univ w₀ T w) :
    ∀ t ∈ Icc 0 T, w t ∈ D := by
  intro t ht
  have hconst : ∀ i : Fin 2, w t i = w₀ i := fun i ↦ by
    have hcont : ContinuousOn (fun r ↦ w r i) (Icc 0 T) :=
      (continuous_apply i).comp_continuousOn hw.continuousOn
    have hderiv : ∀ r ∈ Ioo 0 T, HasDerivAt (fun s ↦ w s i) 0 r := fun r hr ↦ by
      have hd := hasDerivAt_pi.mp (hw.hasDerivAt hr) i
      simpa using hd
    have hmono : MonotoneOn (fun r ↦ w r i) (Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hcont
        (fun r hr ↦ by
          rw [interior_Icc] at hr; exact (hderiv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by rw [interior_Icc] at hr; rw [(hderiv r hr).deriv])
    have hanti : AntitoneOn (fun r ↦ w r i) (Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
        (fun r hr ↦ by
          rw [interior_Icc] at hr; exact (hderiv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by rw [interior_Icc] at hr; rw [(hderiv r hr).deriv])
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hw.nonneg⟩
    have h1 := hmono h0_mem ht ht.1
    have h2 := hanti h0_mem ht ht.1
    rw [← hw.apply_zero]
    exact le_antisymm h2 h1
  have hw_eq : w t = w₀ := funext hconst
  rw [hw_eq]; exact hw₀

/-- **Erratum 1 (Proposition 1, bullet 1 counterexample)**: on `D = [0, 1]² ⊆ ℝ²`, `f = 0` is
smooth and cooperative on convex positively invariant `D`, `g(x₀, x₁) = (1 - x₁, 1)` is smooth and
satisfies `f ≤ g` on `D`, and `y₀ = z₀ = (0, 1) ∈ D`, yet the global flows satisfy
`G(1, z₀)₀ = -1/2 < 0 = F(1, y₀)₀`. -/
theorem erratum1_prop1_upper_counterexample :
    let D : Set (Fin 2 → ℝ) := {v | ∀ i, 0 ≤ v i ∧ v i ≤ 1}
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ ![1 - v 1, 1]
    let y₀ : Fin 2 → ℝ := ![0, 1]
    let z₀ : Fin 2 → ℝ := ![0, 1]
    let F : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![0, 1]
    let G : ℝ → (Fin 2 → ℝ) := fun t ↦ ![-(t ^ 2 / 2), 1 + t]
    IsOpen (univ : Set (Fin 2 → ℝ)) ∧ D ⊆ univ ∧ Convex ℝ D ∧
      (∀ T : ℝ, ∀ w₀ ∈ D, ∀ w : ℝ → (Fin 2 → ℝ),
        IsLocalForwardODESol f univ w₀ T w → ∀ t ∈ Icc 0 T, w t ∈ D) ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) f ∧ IsCooperativeOn f D ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) g ∧ (∀ x ∈ D, f x ≤ g x) ∧
      y₀ ∈ D ∧ z₀ ∈ D ∧ y₀ ≤ z₀ ∧
      IsGlobalForwardODESol f univ y₀ F ∧ IsGlobalForwardODESol g univ z₀ G ∧
      G 1 0 < F 1 0 ∧ ¬ F 1 ≤ G 1 := by
  intro D f g y₀ z₀ F G
  have hD_conv : Convex ℝ D := fun u hu v hv a b ha hb hab i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hu i).1, (hv i).1], by nlinarith [(hu i).2, (hv i).2]⟩
  have hf_c : ContDiff ℝ (⊤ : WithTop ℕ∞) f := contDiff_const
  have hg_c : ContDiff ℝ (⊤ : WithTop ℕ∞) g := by
    rw [contDiff_pi]; intro i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change ContDiff ℝ (⊤ : WithTop ℕ∞) fun v : Fin 2 → ℝ ↦ 1 - v 1; fun_prop
    · change ContDiff ℝ (⊤ : WithTop ℕ∞) fun _ : Fin 2 → ℝ ↦ (1 : ℝ); fun_prop
  have hF_sol : IsGlobalForwardODESol f univ y₀ F := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    exact (hasDerivAt_const t y₀).hasDerivWithinAt
  have hG_sol : IsGlobalForwardODESol g univ z₀ G := by
    refine ⟨by simp [G, z₀], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hd : HasDerivAt G (g (G t)) t := by
      rw [hasDerivAt_pi]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · change HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (1 - (1 + t)) t
        exact (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
      · change HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t
        simpa using (hasDerivAt_id' t).const_add 1
    exact hd.hasDerivWithinAt
  have hf_coop : IsCooperativeOn f D := fun z _ ↦
    ⟨differentiableAt_const _, fun i v _ _ ↦ by
      have hfd : HasFDerivAt f (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) z := hasFDerivAt_const _ _
      rw [hfd.fderiv]; simp⟩
  have hfg : ∀ x ∈ D, f x ≤ g x := fun x hx ↦ by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change 0 ≤ 1 - x 1; linarith [(hx 1).2]
    · change (0 : ℝ) ≤ 1; exact zero_le_one
  refine ⟨isOpen_univ, subset_univ _, hD_conv, fun _ w₀ hw₀ _ hw ↦ zero_field_posInvariant D hw₀ hw,
    hf_c, hf_coop, hg_c, hfg, ?_, ?_, le_rfl, hF_sol, hG_sol, ?_, ?_⟩
  · intro i; revert i; refine Fin.forall_fin_two.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  · intro i; revert i; refine Fin.forall_fin_two.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  · change -(1 ^ 2 / 2 : ℝ) < 0; norm_num
  · intro hle; have h0 := hle 0; norm_num [F, G] at h0

/-- **Erratum 1 (Proposition 1, bullet 2 counterexample)**: on `D = [0, 1]² ⊆ ℝ²`, `f = 0` is
smooth and cooperative on convex positively invariant `D`, `g(x₀, x₁) = (-x₁, -1)` is smooth and
satisfies `g ≤ f` on `D`, and `z₀ = y₀ = (0, 0) ∈ D`, yet the global flows satisfy
`F(1, y₀)₀ = 0 < 1/2 = G(1, z₀)₀`. -/
theorem erratum1_prop1_lower_counterexample :
    let D : Set (Fin 2 → ℝ) := {v | ∀ i, 0 ≤ v i ∧ v i ≤ 1}
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ ![-v 1, -1]
    let y₀ : Fin 2 → ℝ := ![0, 0]
    let z₀ : Fin 2 → ℝ := ![0, 0]
    let F : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![0, 0]
    let G : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t ^ 2 / 2, -t]
    IsOpen (univ : Set (Fin 2 → ℝ)) ∧ D ⊆ univ ∧ Convex ℝ D ∧
      (∀ T : ℝ, ∀ w₀ ∈ D, ∀ w : ℝ → (Fin 2 → ℝ),
        IsLocalForwardODESol f univ w₀ T w → ∀ t ∈ Icc 0 T, w t ∈ D) ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) f ∧ IsCooperativeOn f D ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) g ∧ (∀ x ∈ D, g x ≤ f x) ∧
      y₀ ∈ D ∧ z₀ ∈ D ∧ z₀ ≤ y₀ ∧
      IsGlobalForwardODESol f univ y₀ F ∧ IsGlobalForwardODESol g univ z₀ G ∧
      F 1 0 < G 1 0 ∧ ¬ G 1 ≤ F 1 := by
  intro D f g y₀ z₀ F G
  have hD_conv : Convex ℝ D := fun u hu v hv a b ha hb hab i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hu i).1, (hv i).1], by nlinarith [(hu i).2, (hv i).2]⟩
  have hf_c : ContDiff ℝ (⊤ : WithTop ℕ∞) f := contDiff_const
  have hg_c : ContDiff ℝ (⊤ : WithTop ℕ∞) g := by
    rw [contDiff_pi]; intro i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change ContDiff ℝ (⊤ : WithTop ℕ∞) fun v : Fin 2 → ℝ ↦ -v 1; fun_prop
    · change ContDiff ℝ (⊤ : WithTop ℕ∞) fun _ : Fin 2 → ℝ ↦ (-1 : ℝ); fun_prop
  have hF_sol : IsGlobalForwardODESol f univ y₀ F := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    exact (hasDerivAt_const t y₀).hasDerivWithinAt
  have hG_sol : IsGlobalForwardODESol g univ z₀ G := by
    refine ⟨by simp [G, z₀], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hd : HasDerivAt G (g (G t)) t := by
      rw [hasDerivAt_pi]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · change HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (-(-t)) t
        exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      · change HasDerivAt (fun s : ℝ ↦ -s) (-1) t
        exact (hasDerivAt_id' t).neg
    exact hd.hasDerivWithinAt
  have hf_coop : IsCooperativeOn f D := fun z _ ↦
    ⟨differentiableAt_const _, fun i v _ _ ↦ by
      have hfd : HasFDerivAt f (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) z := hasFDerivAt_const _ _
      rw [hfd.fderiv]; simp⟩
  have hgf : ∀ x ∈ D, g x ≤ f x := fun x hx ↦ by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change -x 1 ≤ 0; linarith [(hx 1).1]
    · change (-1 : ℝ) ≤ 0; linarith
  refine ⟨isOpen_univ, subset_univ _, hD_conv, fun _ w₀ hw₀ _ hw ↦ zero_field_posInvariant D hw₀ hw,
    hf_c, hf_coop, hg_c, hgf, ?_, ?_, le_rfl, hF_sol, hG_sol, ?_, ?_⟩
  · intro i; revert i; refine Fin.forall_fin_two.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  · intro i; revert i; refine Fin.forall_fin_two.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  · change (0 : ℝ) < 1 ^ 2 / 2; norm_num
  · intro hle; have h0 := hle 0; norm_num [F, G] at h0

end Prop1Errata

/-! ### 2. Lemma 2: Opposite Sign in the First Display -/

section Lemma2Erratum

/-- Literal (unrepaired) first displayed expression from Lemma `\ref{snore}` (`sm_5.tex` lines
350–355), with the positive prefactor `+s₀ / (2 * β * √Δ)`. -/
def placeholderSolFirstDisplayUnrepaired (α β γ s₀ t : ℝ) : Fin 2 → ℝ :=
  let d := Real.sqrt (placeholderDisc α β γ)
  let e₁ := Real.exp (placeholderEigvalPlus α β γ * t)
  let e₂ := Real.exp (placeholderEigvalMinus α β γ * t)
  (s₀ / (2 * β * d)) •
    ((α - γ - d) • (e₁ • placeholderEigvecPlus α β γ) +
     (-α + γ - d) • (e₂ • placeholderEigvecMinus α β γ))

/-- **Erratum 2 (Lemma `\ref{snore}` first display)**: for every positive parameter tuple
`α, β, γ > 0` with `γ > β` and every `s₀ ≠ 0`, the literal first displayed expression evaluates at
`t = 0` to `![-s₀, 0] ≠ ![s₀, 0]`, refuting equality with the initial condition, the second
display, and `matrixMulVecSol`; witnessed concretely at `(α, β, γ, s₀) = (1, 1, 2, 1)`. -/
theorem erratum2_lemma2_first_display_counterexample :
    (∀ {α β γ s₀ : ℝ}, 0 < α → 0 < β → β < γ → s₀ ≠ 0 →
      placeholderSolFirstDisplayUnrepaired α β γ s₀ 0 = ![-s₀, 0] ∧
      placeholderSolFirstDisplayUnrepaired α β γ s₀ 0 ≠ ![s₀, 0] ∧
      placeholderSolFirstDisplayUnrepaired α β γ s₀ 0 ≠ placeholderSol α β γ s₀ 0 ∧
      placeholderSolFirstDisplayUnrepaired α β γ s₀ 0 ≠
        matrixMulVecSol (placeholderMatrix α β γ) ![s₀, 0] 0) ∧
    (placeholderSolFirstDisplayUnrepaired 1 1 2 1 0 0 = -1 ∧
      placeholderSol 1 1 2 1 0 0 = 1) := by
  have huniv : ∀ {α β γ s₀ : ℝ}, 0 < α → 0 < β → β < γ → s₀ ≠ 0 →
      placeholderSolFirstDisplayUnrepaired α β γ s₀ 0 = ![-s₀, 0] ∧
      placeholderSolFirstDisplayUnrepaired α β γ s₀ 0 ≠ ![s₀, 0] ∧
      placeholderSolFirstDisplayUnrepaired α β γ s₀ 0 ≠ placeholderSol α β γ s₀ 0 ∧
      placeholderSolFirstDisplayUnrepaired α β γ s₀ 0 ≠
        matrixMulVecSol (placeholderMatrix α β γ) ![s₀, 0] 0 := by
    intro α β γ s₀ hα hβ _ hs₀
    have hΔ : 0 < placeholderDisc α β γ := placeholderDisc_pos hα hβ γ
    have hd : Real.sqrt (placeholderDisc α β γ) ≠ 0 := Real.sqrt_ne_zero'.mpr hΔ
    have heval : placeholderSolFirstDisplayUnrepaired α β γ s₀ 0 = ![-s₀, 0] := by
      ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp only [placeholderSolFirstDisplayUnrepaired, placeholderEigvecPlus_def,
          placeholderEigvecMinus_def, mul_zero, Real.exp_zero, one_smul, Pi.smul_apply,
          Pi.add_apply, Matrix.cons_val_zero, smul_eq_mul]
        field_simp [hβ.ne', hd]
        ring
      · simp only [placeholderSolFirstDisplayUnrepaired, placeholderEigvecPlus_def,
          placeholderEigvecMinus_def, mul_zero, Real.exp_zero, one_smul, Pi.smul_apply,
          Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
        field_simp [hβ.ne', hd]
        ring
    have hne : (![-s₀, 0] : Fin 2 → ℝ) ≠ ![s₀, 0] := fun h ↦ by
      have h0 : -s₀ = s₀ := congrFun h 0
      exact hs₀ (by linarith)
    refine ⟨heval, ?_, ?_, ?_⟩
    · rw [heval]; exact hne
    · rw [heval, placeholderSol_zero hΔ s₀]; exact hne
    · rw [heval, matrixMulVecSol_zero]; exact hne
  refine ⟨huniv, ?_⟩
  have h1 := huniv (α := 1) (β := 1) (γ := 2) (s₀ := 1) one_pos one_pos one_lt_two one_ne_zero
  have hΔ1 : 0 < placeholderDisc (1 : ℝ) 1 2 := placeholderDisc_pos one_pos one_pos 2
  refine ⟨?_, ?_⟩
  · simpa using congrFun h1.1 0
  · simpa using congrFun (placeholderSol_zero hΔ1 1) 0

end Lemma2Erratum

/-! ### 3. Remark 3: Reversed Inequality `s₀ / K_S < s₀ / K_M` -/

section Remark3Erratum

/-- **Erratum 3 (Remark 3, line 518)**: for every positive parameter tuple `(k₁, km₁, k₂, s₀) > 0`,
we have `0 < K_S < K_M`, so `s₀ / K_M < s₀ / K_S`, strictly reversing the paper's stated
inequality `s₀ / K_S < s₀ / K_M`; witnessed concretely at `(1, 1, 1, 1)`. -/
theorem erratum3_remark3_reversed_ineq :
    (∀ {k₁ km₁ k₂ s₀ : ℝ}, 0 < k₁ → 0 < km₁ → 0 < k₂ → 0 < s₀ →
      s₀ / michaelisConst k₁ km₁ k₂ < s₀ / dissociationConst k₁ km₁ ∧
      ¬ (s₀ / dissociationConst k₁ km₁ < s₀ / michaelisConst k₁ km₁ k₂)) ∧
    (let KS := dissociationConst 1 1
     let KM := michaelisConst 1 1 1
     1 / KM < 1 / KS ∧ ¬ (1 / KS < 1 / KM)) := by
  have huniv : ∀ {k₁ km₁ k₂ s₀ : ℝ}, 0 < k₁ → 0 < km₁ → 0 < k₂ → 0 < s₀ →
      s₀ / michaelisConst k₁ km₁ k₂ < s₀ / dissociationConst k₁ km₁ ∧
      ¬ (s₀ / dissociationConst k₁ km₁ < s₀ / michaelisConst k₁ km₁ k₂) := by
    intro k₁ km₁ k₂ s₀ hk₁ hkm₁ hk₂ hs₀
    have hKS_pos : 0 < dissociationConst k₁ km₁ := dissociationConst_pos hk₁ hkm₁
    have hlt : dissociationConst k₁ km₁ < michaelisConst k₁ km₁ k₂ :=
      dissociationConst_lt_michaelisConst hk₁ hk₂
    have hrev : s₀ / michaelisConst k₁ km₁ k₂ < s₀ / dissociationConst k₁ km₁ :=
      div_lt_div_of_pos_left hs₀ hKS_pos hlt
    exact ⟨hrev, not_lt.mpr hrev.le⟩
  exact ⟨huniv, huniv one_pos one_pos one_pos one_pos⟩

end Remark3Erratum

end Papers.arxiv_2403_05507

end
