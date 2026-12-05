module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Heinlein, Sankaranarayanan
   Subramanian, Sergio Lucia, "Robust Model Predictive Control Exploiting Monotonicity
   Properties", arXiv:2408.17348 (v1), https://arxiv.org/abs/2408.17348, DOI:
   https://doi.org/10.1109/TAC.2025.3558137. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17348.RecursiveFeasibility
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coupled Feedback Policies (Corollary 1) and Nonlinear CSTR Cascade Case Study

Formalizes Section IV-B (general feedback policies with coupled state-input constraints,
Assumption 5, and Corollary 1) and Section V (the nonlinear, non-monotone `n_R`-reactor CSTR
cascade benchmark) of Heinlein, Subramanian, and Lucia (`arXiv:2408.17348v1`), together with a
sharpness counterexample demonstrating why Corollary 1 requires the terminal coupled-constraint
inequality `∀ s, d_g xRCISMax (vRCIS s) xRCISMin ≤ 0`.

## Main declarations

1. **Coupled constraint decompositions (Assumption 5)**:
   `Papers.arxiv_2408_17348.apply_le_of_isCoupledConstraintDecomp`,
   `Papers.arxiv_2408_17348.exists_isCoupledConstraintDecomp`,
   `Papers.arxiv_2408_17348.affineCoupledConstraintDecomp`, and
   `Papers.arxiv_2408_17348.isCoupledConstraintDecomp_affine`.
2. **Closed-loop recursive feasibility under coupled feedback (Corollary 1) & sharpness witness**:
   `Papers.arxiv_2408_17348.coupledFeedbackMPC_step_feasible`,
   `Papers.arxiv_2408_17348.coupledFeedbackMPC_closedLoop_invariant`, and
   `Papers.arxiv_2408_17348.exists_uncoupledTerminal_coupledFeedbackMPC_infeasible_witness`.
3. **Nonlinear, non-monotone CSTR cascade case study (Section V)**:
   `Papers.arxiv_2408_17348.CSTRParams`, `Papers.arxiv_2408_17348.cstrRate1`,
   `Papers.arxiv_2408_17348.cstrRate2`, `Papers.arxiv_2408_17348.cstrCascadeRHS`,
   `Papers.arxiv_2408_17348.cstrStageCost`, `Papers.arxiv_2408_17348.cstrTerminalCost`,
   `Papers.arxiv_2408_17348.cstrStateInBox`, `Papers.arxiv_2408_17348.cstrFeedConstraints`,
   `Papers.arxiv_2408_17348.cstrCascadeRHS_continuousOn`, and
   `Papers.arxiv_2408_17348.cstrCascadeRHS_not_monotone`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.17348v1`):
- Section IV-B (`\label{ass:constraint_function}`, lines 1221–1245): Section 1 and Section 2 below.
- Section V (`\label{sec:Case}`, Table I, lines 1254–1425): Section 3 below.

## Formalization Notes

In Corollary 1 (lines 1237–1245 of `arXiv:2408.17348v1`), the paper omits the terminal
coupled-constraint bound `d_g(x_{RCIS}^+, v_{RCIS}^s, x_{RCIS}^-) ≤ 0` when shifting the horizon;
`exists_uncoupledTerminal_coupledFeedbackMPC_infeasible_witness` constructs an explicit 1D linear
counterexample where `k = 0` is uniquely solved with `v_0^* = 1/2` while `x_1 = 1` is infeasible.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_17348

open Dynamics Matrix

/-! ### 1. Coupled State-Input Constraint Decompositions (Section IV-B, Assumption 5) -/

section CoupledConstraintDecomp

/-- Over-approximation bound for a coupled state-input constraint `g x (κ x v)` over a
hyperrectangle `Set.Icc xL xU` via a coupled decomposition function `d_g`. -/
theorem apply_le_of_isCoupledConstraintDecomp {n_x n_u n_v n_g : ℕ}
    {g : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_g → ℝ)}
    {κ : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_u → ℝ)}
    {d_g : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_x → ℝ) → (Fin n_g → ℝ)}
    (hdg : IsCoupledConstraintDecomp g κ d_g) {xL xU x : Fin n_x → ℝ}
    (hx : x ∈ Set.Icc xL xU) (v : Fin n_v → ℝ) :
    g x (κ x v) ≤ d_g xU v xL := by
  rw [isCoupledConstraintDecomp_iff] at hdg
  rcases hdg with ⟨_, hdiag, hmono, hanti⟩
  calc g x (κ x v) = d_g x v x := hdiag x v
    _ ≤ d_g xU v x := hmono x xU x hx.2 v
    _ ≤ d_g xU v xL := hanti xU xL x hx.1 v

/-- **Assumption 5 existence (Section IV-B, line 1236)**: any continuous closed-loop constraint
map `(x, v) ↦ g x (κ x v)` admits a continuous coupled decomposition function `d_g` constructed
via `Dynamics.tightDecompFun`. -/
theorem exists_isCoupledConstraintDecomp {n_x n_u n_v n_g : ℕ}
    {g : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_g → ℝ)}
    {κ : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_u → ℝ)}
    (hgκ : Continuous (fun q : (Fin n_x → ℝ) × (Fin n_v → ℝ) ↦ g q.1 (κ q.1 q.2))) :
    IsCoupledConstraintDecomp g κ
      (fun x₁ v x₂ ↦
        tightDecompFun (fun x v (_ : Fin 0 → ℝ) ↦ g x (κ x v)) x₁ 0 v x₂ 0) := by
  let f_cl : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin 0 → ℝ) → (Fin n_g → ℝ) :=
    fun x v _ ↦ g x (κ x v)
  have hf_cl : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_v → ℝ) × (Fin 0 → ℝ) ↦ f_cl q.1 q.2.1 q.2.2) :=
    hgκ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hd : IsDecompositionFun f_cl (tightDecompFun f_cl) Set.univ Set.univ Set.univ :=
    isDecompositionFun_tightDecompFun hf_cl Set.univ Set.univ Set.univ
  rw [isCoupledConstraintDecomp_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (continuous_tightDecompFun hf_cl).comp
      (continuous_fst.prodMk
        (continuous_const.prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_snd.comp continuous_snd).prodMk continuous_const))))
  · intro x v
    exact hd.diag (Set.mem_univ v) (Set.mem_univ x) (Set.mem_univ 0)
  · intro x₁ x₁' x₂ hx v
    exact hd.mono_left (Set.mem_univ x₁) (Set.mem_univ x₁') (Set.mem_univ x₂) hx
      (Set.mem_univ 0) (Set.mem_univ 0) (Set.mem_univ 0) le_rfl (Set.mem_univ v)
  · intro x₁ x₂ x₂' hx v
    exact hd.anti_right (Set.mem_univ x₁) (Set.mem_univ x₂) (Set.mem_univ x₂') hx
      (Set.mem_univ 0) (Set.mem_univ 0) (Set.mem_univ 0) le_rfl (Set.mem_univ v)

/-- Positive/negative matrix-splitting coupled decomposition function for polytopic constraints
`g x u = Cx *ᵥ x + Cu *ᵥ u - q` under affine feedback `κ x v = K *ᵥ x + v` (Section IV-B,
line 1236). -/
def affineCoupledConstraintDecomp {n_x n_u n_g : ℕ}
    (Cx : Matrix (Fin n_g) (Fin n_x) ℝ) (Cu : Matrix (Fin n_g) (Fin n_u) ℝ)
    (q : Fin n_g → ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (x₁ : Fin n_x → ℝ) (v : Fin n_u → ℝ) (x₂ : Fin n_x → ℝ) : Fin n_g → ℝ :=
  posPartMat (Cx + Cu * K) *ᵥ x₁ + negPartMat (Cx + Cu * K) *ᵥ x₂ + Cu *ᵥ v - q

/-- Definitional unfolding of `affineCoupledConstraintDecomp`. -/
theorem affineCoupledConstraintDecomp_def {n_x n_u n_g : ℕ}
    (Cx : Matrix (Fin n_g) (Fin n_x) ℝ) (Cu : Matrix (Fin n_g) (Fin n_u) ℝ)
    (q : Fin n_g → ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ) :
    affineCoupledConstraintDecomp Cx Cu q K =
      fun x₁ v x₂ ↦
        posPartMat (Cx + Cu * K) *ᵥ x₁ + negPartMat (Cx + Cu * K) *ᵥ x₂ + Cu *ᵥ v - q := by rfl

/-- Evaluation formula for `affineCoupledConstraintDecomp`. -/
@[simp, grind =] lemma affineCoupledConstraintDecomp_apply {n_x n_u n_g : ℕ}
    (Cx : Matrix (Fin n_g) (Fin n_x) ℝ) (Cu : Matrix (Fin n_g) (Fin n_u) ℝ)
    (q : Fin n_g → ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (x₁ : Fin n_x → ℝ) (v : Fin n_u → ℝ) (x₂ : Fin n_x → ℝ) :
    affineCoupledConstraintDecomp Cx Cu q K x₁ v x₂ =
      posPartMat (Cx + Cu * K) *ᵥ x₁ + negPartMat (Cx + Cu * K) *ᵥ x₂ + Cu *ᵥ v - q := by rfl

/-- For polytopic constraints `g x u = Cx *ᵥ x + Cu *ᵥ u - q` and affine feedback
`κ x v = K *ᵥ x + v`, `affineCoupledConstraintDecomp Cx Cu q K` is a valid coupled constraint
decomposition function (Section IV-B, line 1236). -/
theorem isCoupledConstraintDecomp_affine {n_x n_u n_g : ℕ}
    (Cx : Matrix (Fin n_g) (Fin n_x) ℝ) (Cu : Matrix (Fin n_g) (Fin n_u) ℝ)
    (q : Fin n_g → ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ) :
    IsCoupledConstraintDecomp
      (fun x u ↦ Cx *ᵥ x + Cu *ᵥ u - q)
      (fun x v ↦ K *ᵥ x + v)
      (affineCoupledConstraintDecomp Cx Cu q K) := by
  let Ccl : Matrix (Fin n_g) (Fin n_x) ℝ := Cx + Cu * K
  have hd := isDecompositionFun_linearDecompFun Ccl Cu
    (0 : Matrix (Fin n_g) (Fin 0) ℝ) Set.univ Set.univ Set.univ
  rw [isCoupledConstraintDecomp_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · let embed : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_x → ℝ) →
        (Fin n_x → ℝ) × (Fin 0 → ℝ) × (Fin n_u → ℝ) × (Fin n_x → ℝ) × (Fin 0 → ℝ) :=
      fun r ↦ (r.1, 0, r.2.1, r.2.2, 0)
    have hembed : Continuous embed :=
      continuous_fst.prodMk
        ((continuous_const (y := (0 : Fin 0 → ℝ))).prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_snd.comp continuous_snd).prodMk
              (continuous_const (y := (0 : Fin 0 → ℝ))))))
    have hd_cont : Continuous
        (fun q : (Fin n_x → ℝ) × (Fin 0 → ℝ) × (Fin n_u → ℝ) × (Fin n_x → ℝ) × (Fin 0 → ℝ) ↦
          linearDecompFun Ccl Cu 0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
      continuousOn_univ.mp (by simpa only [Set.univ_prod_univ] using hd.continuousOn)
    convert (hd_cont.comp hembed).sub (continuous_const (y := q)) using 1
    ext r i
    simp [affineCoupledConstraintDecomp, linearDecompFun_apply, embed, Ccl]
  · intro x v
    have hsplit : (posPartMat Ccl + negPartMat Ccl) *ᵥ x = Ccl *ᵥ x := by
      rw [posPartMat_add_negPartMat]
    calc Cx *ᵥ x + Cu *ᵥ (K *ᵥ x + v) - q
        = Cx *ᵥ x + (Cu *ᵥ (K *ᵥ x) + Cu *ᵥ v) - q := by rw [mulVec_add]
      _ = Cx *ᵥ x + ((Cu * K) *ᵥ x + Cu *ᵥ v) - q := by rw [mulVec_mulVec]
      _ = (Cx + Cu * K) *ᵥ x + Cu *ᵥ v - q := by rw [add_mulVec]; abel
      _ = (posPartMat Ccl + negPartMat Ccl) *ᵥ x + Cu *ᵥ v - q := by rw [hsplit]
      _ = posPartMat Ccl *ᵥ x + negPartMat Ccl *ᵥ x + Cu *ᵥ v - q := by rw [add_mulVec]
  · intro x₁ x₁' x₂ hx v
    have hle := hd.mono_left (Set.mem_univ x₁) (Set.mem_univ x₁') (Set.mem_univ x₂) hx
      (Set.mem_univ 0) (Set.mem_univ 0) (Set.mem_univ 0) le_rfl (Set.mem_univ v)
    intro i
    have hi := hle i
    simp only [linearDecompFun_apply, Pi.add_apply, Pi.sub_apply,
      affineCoupledConstraintDecomp_apply, Ccl] at hi ⊢
    linarith
  · intro x₁ x₂ x₂' hx v
    have hle := hd.anti_right (Set.mem_univ x₁) (Set.mem_univ x₂) (Set.mem_univ x₂') hx
      (Set.mem_univ 0) (Set.mem_univ 0) (Set.mem_univ 0) le_rfl (Set.mem_univ v)
    intro i
    have hi := hle i
    simp only [linearDecompFun_apply, Pi.add_apply, Pi.sub_apply,
      affineCoupledConstraintDecomp_apply, Ccl] at hi ⊢
    linarith

end CoupledConstraintDecomp

/-! ### 2. Corollary 1 (Section IV-B) and Sharpness Counterexample -/

section CoupledFeedbackMPC

private lemma closedLoopState_comp_eq {n_x n_u n_v n_p : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (κ : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_u → ℝ))
    (π_v : (Fin n_x → ℝ) → (Fin n_v → ℝ)) (p : ℕ → Fin n_p → ℝ) (x₀ : Fin n_x → ℝ) (k : ℕ) :
    closedLoopState f (fun x ↦ κ x (π_v x)) p x₀ k =
      closedLoopState (fun x v pk ↦ f x (κ x v) pk) π_v p x₀ k := by
  induction k with
  | zero => simp only [closedLoopState_zero]
  | succ k ih => simp only [closedLoopState_succ, ih]

private def coupledShiftBoxes {n_x μ_s : ℕ} (m : ℕ) (xNext : Fin n_x → ℝ)
    (xSeq : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ)) (termSeq : Fin μ_s → (Fin n_x → ℝ)) :
    Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ) :=
  fun k ↦ if k.val = 0 then fun _ ↦ xNext
    else if hkm : k.val < m + 1 then xSeq ⟨k.val + 1, by omega⟩ else termSeq

private theorem coupledShiftBoxes_zero {n_x μ_s : ℕ} (m : ℕ) (xNext : Fin n_x → ℝ)
    (xSeq : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ)) (termSeq : Fin μ_s → (Fin n_x → ℝ)) :
    coupledShiftBoxes m xNext xSeq termSeq 0 = fun _ ↦ xNext := rfl

private theorem coupledShiftBoxes_of_lt {n_x μ_s : ℕ} (m : ℕ) (xNext : Fin n_x → ℝ)
    (xSeq : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ)) (termSeq : Fin μ_s → (Fin n_x → ℝ))
    (k : Fin (m + 3)) (hk0 : k.val ≠ 0) (hkm : k.val < m + 1) :
    coupledShiftBoxes m xNext xSeq termSeq k = xSeq ⟨k.val + 1, by omega⟩ := by
  simp only [coupledShiftBoxes, hk0, ↓reduceIte, hkm, ↓reduceDIte]

private theorem coupledShiftBoxes_of_ge {n_x μ_s : ℕ} (m : ℕ) (xNext : Fin n_x → ℝ)
    (xSeq : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ)) (termSeq : Fin μ_s → (Fin n_x → ℝ))
    (k : Fin (m + 3)) (hk0 : k.val ≠ 0) (hkm : ¬ k.val < m + 1) :
    coupledShiftBoxes m xNext xSeq termSeq k = termSeq := by
  simp only [coupledShiftBoxes, hk0, ↓reduceIte, hkm, ↓reduceDIte]

private def coupledShiftCtrls {n_v μ_s : ℕ} (m : ℕ) (vFirst : Fin n_v → ℝ)
    (vSeq : Fin (m + 2) → Fin μ_s → (Fin n_v → ℝ)) (termCtrl : Fin μ_s → (Fin n_v → ℝ)) :
    Fin (m + 2) → Fin μ_s → (Fin n_v → ℝ) :=
  fun k ↦ if k.val = 0 then fun _ ↦ vFirst
    else if hkm : k.val < m + 1 then vSeq ⟨k.val + 1, by omega⟩ else termCtrl

private theorem coupledShiftCtrls_zero {n_v μ_s : ℕ} (m : ℕ) (vFirst : Fin n_v → ℝ)
    (vSeq : Fin (m + 2) → Fin μ_s → (Fin n_v → ℝ)) (termCtrl : Fin μ_s → (Fin n_v → ℝ)) :
    coupledShiftCtrls m vFirst vSeq termCtrl 0 = fun _ ↦ vFirst := rfl

private theorem coupledShiftCtrls_of_lt {n_v μ_s : ℕ} (m : ℕ) (vFirst : Fin n_v → ℝ)
    (vSeq : Fin (m + 2) → Fin μ_s → (Fin n_v → ℝ)) (termCtrl : Fin μ_s → (Fin n_v → ℝ))
    (k : Fin (m + 2)) (hk0 : k.val ≠ 0) (hkm : k.val < m + 1) :
    coupledShiftCtrls m vFirst vSeq termCtrl k = vSeq ⟨k.val + 1, by omega⟩ := by
  simp only [coupledShiftCtrls, hk0, ↓reduceIte, hkm, ↓reduceDIte]

private theorem coupledShiftCtrls_of_ge {n_v μ_s : ℕ} (m : ℕ) (vFirst : Fin n_v → ℝ)
    (vSeq : Fin (m + 2) → Fin μ_s → (Fin n_v → ℝ)) (termCtrl : Fin μ_s → (Fin n_v → ℝ))
    (k : Fin (m + 2)) (hk0 : k.val ≠ 0) (hkm : ¬ k.val < m + 1) :
    coupledShiftCtrls m vFirst vSeq termCtrl k = termCtrl := by
  simp only [coupledShiftCtrls, hk0, ↓reduceIte, hkm, ↓reduceDIte]

/-- **Corollary 1 (one-step recursive feasibility and coupled constraint satisfaction, Section
IV-B)**: under Assumptions 4 and 5 and the terminal coupled-constraint condition
`IsCoupledFeedbackTerminalSet`, applying `u_0 = κ(x, v_0^{1*})` satisfies `g(x, u_0) ≤ 0` and
preserves feasibility of the coupled-constraint feedback MPC problem for all `p ∈ [pMin, pMax]`. -/
theorem coupledFeedbackMPC_step_feasible {n_x n_u n_v n_p μ_s n_h n_g N : ℕ}
    [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {κ : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_u → ℝ)}
    {g : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_g → ℝ)}
    {d_fκ : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_v → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d_g : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_x → ℝ) → (Fin n_g → ℝ)}
    {pMin pMax : Fin n_p → ℝ} {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)} {vRCIS : Fin μ_s → (Fin n_v → ℝ)}
    (hfκ : IsDecompositionFun (fun x v p ↦ f x (κ x v) p) d_fκ
      Set.univ Set.univ (Set.Icc pMin pMax))
    (hdg : IsCoupledConstraintDecomp g κ d_g) (hh : IsBoxPartitionConstraint h)
    (hRCIS : IsCoupledFeedbackTerminalSet d_fκ d_g pMin pMax xRCISMin xRCISMax
      h xRCISMinus xRCISPlus vRCIS)
    {x : Fin n_x → ℝ} {xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)}
    {v : Fin N → Fin μ_s → (Fin n_v → ℝ)}
    (hfeas : IsCoupledFeedbackMPCFeasible d_fκ d_g pMin pMax xRCISMin xRCISMax
      h x xMinus xPlus v) :
    g x (κ x (v 0 (sFirst μ_s))) ≤ 0 ∧
      ∀ p ∈ Set.Icc pMin pMax,
        ∃ (xMinus' xPlus' : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
          (v' : Fin N → Fin μ_s → (Fin n_v → ℝ)),
          IsCoupledFeedbackMPCFeasible d_fκ d_g pMin pMax xRCISMin xRCISMax
            h (f x (κ x (v 0 (sFirst μ_s))) p) xMinus' xPlus' v' := by
  rw [isCoupledFeedbackMPCFeasible_iff] at hfeas
  rw [isCoupledFeedbackTerminalSet_iff] at hRCIS
  rcases hfeas with ⟨hx0m, hx0p, hub, hlb, hdg_feas, hterm, hv0, hpart⟩
  rcases hRCIS with ⟨hxrcis_m, hxrcis_p, hpart_rcis, hdg_rcis, hlb_rcis, hub_rcis⟩
  have hdg_prop := hdg
  rw [isCoupledConstraintDecomp_iff] at hdg_prop
  rcases hdg_prop with ⟨_, hdg_diag, hdg_mono, hdg_anti⟩
  have hg0 : g x (κ x (v 0 (sFirst μ_s))) ≤ 0 := by
    have h0 := hdg_feas 0 (sFirst μ_s)
    rw [Fin.castSucc_zero, hx0p (sLast μ_s), hx0m (sFirst μ_s), ← hdg_diag] at h0
    exact h0
  refine ⟨hg0, fun p hp ↦ ?_⟩
  have hRCIS_on : IsMixedMonotoneTerminalSetOn d_fκ Set.univ Set.univ pMin pMax
      xRCISMin xRCISMax h xRCISMinus xRCISPlus vRCIS := by
    rw [isMixedMonotoneTerminalSetOn_iff]
    exact ⟨hxrcis_m, hxrcis_p, Set.subset_univ _, hpart_rcis, fun _ ↦ Set.mem_univ _,
      hlb_rcis, hub_rcis⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rcases k with _ | m
  · have hfeas_on : IsMixedMonotoneMPCFeasibleOn (N := 1) d_fκ Set.univ Set.univ pMin pMax
        xRCISMin xRCISMax h x xMinus xPlus v := by
      rw [isMixedMonotoneMPCFeasibleOn_iff]
      exact ⟨hx0m, hx0p, hub, hlb, fun _ ↦ Set.subset_univ _, fun _ _ ↦ Set.mem_univ _,
        hterm, hv0, hpart⟩
    obtain ⟨_, _, h1⟩ := step_feasible_on_one hfκ hh hRCIS_on hfeas_on
    obtain ⟨_, sStar, hsStar, hnext_on⟩ := h1 p hp
    rw [isMixedMonotoneMPCFeasibleOn_iff] at hnext_on
    rcases hnext_on with ⟨hx0m', hx0p', hub', hlb', _, _, hterm', hv0', hpart'⟩
    refine ⟨![fun _ ↦ f x (κ x (v 0 (sFirst μ_s))) p, xRCISMinus],
      ![fun _ ↦ f x (κ x (v 0 (sFirst μ_s))) p, xRCISPlus],
      ![fun _ ↦ vRCIS sStar], ?_⟩
    rw [isCoupledFeedbackMPCFeasible_iff]
    refine ⟨hx0m', hx0p', hub', hlb', fun j s ↦ ?_, hterm', hv0', hpart'⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    set xNext := f x (κ x (v 0 (sFirst μ_s))) p
    have hxNext_rcis : xNext ∈ Set.Icc xRCISMin xRCISMax := by
      have hout := hh.subbox_subset_outer hpart_rcis sStar hsStar
      rwa [← hxrcis_m, ← hxrcis_p] at hout
    change d_g xNext (vRCIS sStar) xNext ≤ 0
    exact ((hdg_mono xNext xRCISMax xNext hxNext_rcis.2 (vRCIS sStar)).trans
      (hdg_anti xRCISMax xRCISMin xNext hxNext_rcis.1 (vRCIS sStar))).trans (hdg_rcis sStar)
  · have hfeas_on : IsMixedMonotoneMPCFeasibleOn (N := m + 2) d_fκ Set.univ Set.univ pMin pMax
        xRCISMin xRCISMax h x xMinus xPlus v := by
      rw [isMixedMonotoneMPCFeasibleOn_iff]
      exact ⟨hx0m, hx0p, hub, hlb, fun _ ↦ Set.subset_univ _, fun _ _ ↦ Set.mem_univ _,
        hterm, hv0, hpart⟩
    obtain ⟨_, _, h2⟩ := step_feasible_on_add_two hfκ hh hRCIS_on hfeas_on
    obtain ⟨_, sStar, hsStar, hterm_min, hterm_max, _⟩ := h2 p hp
    set xNext := f x (κ x (v 0 (sFirst μ_s))) p
    have hbnds : d_fκ (xMinus (1 : Fin (m + 2)).castSucc sStar) pMin (v 1 sStar)
          (xPlus (1 : Fin (m + 2)).castSucc sStar) pMax ≤
        d_fκ xNext pMin (v 1 sStar) xNext pMax ∧
        d_fκ xNext pMax (v 1 sStar) xNext pMin ≤
        d_fκ (xPlus (1 : Fin (m + 2)).castSucc sStar) pMax (v 1 sStar)
          (xMinus (1 : Fin (m + 2)).castSucc sStar) pMin := by
      have hp_le : pMin ≤ pMax := hp.1.trans hp.2
      have hpL := Set.left_mem_Icc.mpr hp_le
      have hpU := Set.right_mem_Icc.mpr hp_le
      exact ⟨(hfκ.mono_left (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hsStar.1
          hpL hpL hpU le_rfl (Set.mem_univ _)).trans
          (hfκ.anti_right (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hsStar.2
            hpL hpU hpU le_rfl (Set.mem_univ _)),
        (hfκ.mono_left (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hsStar.2
          hpU hpU hpL le_rfl (Set.mem_univ _)).trans
          (hfκ.anti_right (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hsStar.1
            hpU hpL hpL le_rfl (Set.mem_univ _))⟩
    refine ⟨coupledShiftBoxes m xNext xMinus xRCISMinus, coupledShiftBoxes m xNext xPlus xRCISPlus,
      coupledShiftCtrls m (v 1 sStar) v vRCIS, ?_⟩
    rw [isCoupledFeedbackMPCFeasible_iff]
    refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun j s ↦ ?_, fun j s ↦ ?_, fun j s ↦ ?_,
      ?_, fun _ ↦ rfl, fun j ↦ ?_⟩
    · by_cases hj0 : j.val = 0
      · obtain rfl : j = 0 := Fin.ext hj0
        rw [Fin.castSucc_zero, coupledShiftBoxes_zero, coupledShiftBoxes_zero,
          coupledShiftCtrls_zero]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have h2' : (1 : Fin 2).succ = Fin.last 2 := by ext; simp
          rw [coupledShiftBoxes_of_ge 0 _ _ _ (0 : Fin 2).succ (by simp) (by simp)]
          exact (hbnds.2.trans (h2' ▸ hub 1 sStar)).trans hterm_max
        · rw [coupledShiftBoxes_of_lt m _ _ _ (0 : Fin (m + 2)).succ (by simp) (by simp; omega)]
          exact hbnds.2.trans (hub 1 sStar)
      · by_cases hjm : j.val ≤ m
        · let j' : Fin (m + 2) := ⟨j.val + 1, by omega⟩
          rw [coupledShiftBoxes_of_lt m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftBoxes_of_lt m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftCtrls_of_lt m _ _ _ j hj0 (by omega)]
          by_cases hlt : j.val < m
          · rw [coupledShiftBoxes_of_lt m _ _ _ j.succ (by simp) (by simp; omega)]
            exact hub j' s
          · have hjeq : j.val = m := by omega
            have hjcs : (⟨j.castSucc.val + 1, by simp only [Fin.val_castSucc]; omega⟩ :
                Fin (m + 3)) = (Fin.last (m + 1)).castSucc :=
              Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last, hjeq])
            have hveq : (⟨j.val + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
              Fin.ext (by simp only [Fin.val_last, hjeq])
            rw [coupledShiftBoxes_of_ge m _ _ _ j.succ (by simp) (by simp; omega), hjcs, hveq]
            exact (hub (Fin.last (m + 1)) s).trans hterm_max
        · rw [coupledShiftBoxes_of_ge m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftBoxes_of_ge m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftBoxes_of_ge m _ _ _ j.succ (by simp) (by simp; omega),
            coupledShiftCtrls_of_ge m _ _ _ j hj0 (by omega), ← hxrcis_p]
          exact (hub_rcis s).2
    · by_cases hj0 : j.val = 0
      · obtain rfl : j = 0 := Fin.ext hj0
        rw [Fin.castSucc_zero, coupledShiftBoxes_zero, coupledShiftBoxes_zero,
          coupledShiftCtrls_zero]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have h2' : (1 : Fin 2).succ = Fin.last 2 := by ext; simp
          rw [coupledShiftBoxes_of_ge 0 _ _ _ (0 : Fin 2).succ (by simp) (by simp)]
          exact hterm_min.trans ((h2' ▸ hlb 1 sStar).trans hbnds.1)
        · rw [coupledShiftBoxes_of_lt m _ _ _ (0 : Fin (m + 2)).succ (by simp) (by simp; omega)]
          exact (hlb 1 sStar).trans hbnds.1
      · by_cases hjm : j.val ≤ m
        · let j' : Fin (m + 2) := ⟨j.val + 1, by omega⟩
          rw [coupledShiftBoxes_of_lt m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftBoxes_of_lt m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftCtrls_of_lt m _ _ _ j hj0 (by omega)]
          by_cases hlt : j.val < m
          · rw [coupledShiftBoxes_of_lt m _ _ _ j.succ (by simp) (by simp; omega)]
            exact hlb j' s
          · have hjeq : j.val = m := by omega
            have hjcs : (⟨j.castSucc.val + 1, by simp only [Fin.val_castSucc]; omega⟩ :
                Fin (m + 3)) = (Fin.last (m + 1)).castSucc :=
              Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last, hjeq])
            have hveq : (⟨j.val + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
              Fin.ext (by simp only [Fin.val_last, hjeq])
            rw [coupledShiftBoxes_of_ge m _ _ _ j.succ (by simp) (by simp; omega), hjcs, hveq]
            exact hterm_min.trans (hlb (Fin.last (m + 1)) s)
        · rw [coupledShiftBoxes_of_ge m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftBoxes_of_ge m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftBoxes_of_ge m _ _ _ j.succ (by simp) (by simp; omega),
            coupledShiftCtrls_of_ge m _ _ _ j hj0 (by omega), ← hxrcis_m]
          exact (hlb_rcis s).1
    · by_cases hj0 : j.val = 0
      · obtain rfl : j = 0 := Fin.ext hj0
        rw [Fin.castSucc_zero, coupledShiftBoxes_zero, coupledShiftBoxes_zero,
          coupledShiftCtrls_zero]
        have hout := hh.subbox_subset_outer (hpart 1) sStar hsStar
        change xNext ∈ Set.Icc (xMinus (1 : Fin (m + 2)).castSucc (sFirst μ_s))
          (xPlus (1 : Fin (m + 2)).castSucc (sLast μ_s)) at hout
        exact ((hdg_mono xNext _ xNext hout.2 (v 1 sStar)).trans
          (hdg_anti _ _ xNext hout.1 (v 1 sStar))).trans (hdg_feas 1 sStar)
      · by_cases hjm : j.val ≤ m
        · let j' : Fin (m + 2) := ⟨j.val + 1, by omega⟩
          rw [coupledShiftBoxes_of_lt m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftBoxes_of_lt m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftCtrls_of_lt m _ _ _ j hj0 (by omega)]
          exact hdg_feas j' s
        · rw [coupledShiftBoxes_of_ge m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftBoxes_of_ge m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftCtrls_of_ge m _ _ _ j hj0 (by omega), ← hxrcis_m, ← hxrcis_p]
          exact hdg_rcis s
    · rw [coupledShiftBoxes_of_ge m _ _ _ (Fin.last (m + 2)) (by simp) (by simp),
        coupledShiftBoxes_of_ge m _ _ _ (Fin.last (m + 2)) (by simp) (by simp),
        ← hxrcis_m, ← hxrcis_p]
    · by_cases hj0 : j.val = 0
      · obtain rfl : j = 0 := Fin.ext hj0
        rw [Fin.castSucc_zero, coupledShiftBoxes_zero, coupledShiftBoxes_zero]
        exact hh.const_feasible xNext
      · by_cases hjm : j.val ≤ m
        · let j' : Fin (m + 2) := ⟨j.val + 1, by omega⟩
          rw [coupledShiftBoxes_of_lt m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftBoxes_of_lt m _ _ _ j.castSucc hj0 (by simp; omega)]
          exact hpart j'
        · rw [coupledShiftBoxes_of_ge m _ _ _ j.castSucc hj0 (by simp; omega),
            coupledShiftBoxes_of_ge m _ _ _ j.castSucc hj0 (by simp; omega)]
          exact hpart_rcis

/-- **Corollary 1 (`\label{ass:constraint_function}`, lines 1237–1245)**: closed-loop
coupled state-input constraint satisfaction `g(x_k, κ(x_k, π_v(x_k))) ≤ 0` and recursive
feasibility for all `k ≥ 0`. -/
theorem coupledFeedbackMPC_closedLoop_invariant {n_x n_u n_v n_p μ_s n_h n_g N : ℕ}
    [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {κ : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_u → ℝ)}
    {g : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_g → ℝ)}
    {d_fκ : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_v → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d_g : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_x → ℝ) → (Fin n_g → ℝ)}
    {pMin pMax : Fin n_p → ℝ} {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)} {vRCIS : Fin μ_s → (Fin n_v → ℝ)}
    (hfκ : IsDecompositionFun (fun x v p ↦ f x (κ x v) p) d_fκ
      Set.univ Set.univ (Set.Icc pMin pMax))
    (hdg : IsCoupledConstraintDecomp g κ d_g) (hh : IsBoxPartitionConstraint h)
    (hRCIS : IsCoupledFeedbackTerminalSet d_fκ d_g pMin pMax xRCISMin xRCISMax
      h xRCISMinus xRCISPlus vRCIS)
    {π_v : (Fin n_x → ℝ) → (Fin n_v → ℝ)}
    (hπ : ∀ x, (∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (v : Fin N → Fin μ_s → (Fin n_v → ℝ)),
        IsCoupledFeedbackMPCFeasible d_fκ d_g pMin pMax xRCISMin xRCISMax h x xMinus xPlus v) →
      ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (v : Fin N → Fin μ_s → (Fin n_v → ℝ)),
        IsCoupledFeedbackMPCFeasible d_fκ d_g pMin pMax xRCISMin xRCISMax h x xMinus xPlus v ∧
        π_v x = v 0 (sFirst μ_s))
    {x₀ : Fin n_x → ℝ}
    (hx₀ : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (v : Fin N → Fin μ_s → (Fin n_v → ℝ)),
      IsCoupledFeedbackMPCFeasible d_fκ d_g pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus v)
    {p : ℕ → Fin n_p → ℝ} (hp : ∀ k, p k ∈ Set.Icc pMin pMax) (k : ℕ) :
    g (closedLoopState f (fun x ↦ κ x (π_v x)) p x₀ k)
        (κ (closedLoopState f (fun x ↦ κ x (π_v x)) p x₀ k)
          (π_v (closedLoopState f (fun x ↦ κ x (π_v x)) p x₀ k))) ≤ 0 ∧
      ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (v : Fin N → Fin μ_s → (Fin n_v → ℝ)),
        IsCoupledFeedbackMPCFeasible d_fκ d_g pMin pMax xRCISMin xRCISMax
          h (closedLoopState f (fun x ↦ κ x (π_v x)) p x₀ k) xMinus xPlus v := by
  have hinv := closedLoop_invariant_of_step
    (f := fun x v pk ↦ f x (κ x v) pk)
    (𝕏 := Set.univ) (𝕌 := Set.univ)
    (IsCoupledFeedbackMPCFeasible d_fκ d_g pMin pMax xRCISMin xRCISMax h)
    (fun _ _ _ _ hf ↦ ⟨Set.mem_univ _, Set.mem_univ _, fun pk hpk ↦
      ⟨Set.mem_univ _, (coupledFeedbackMPC_step_feasible hfκ hdg hh hRCIS hf).2 pk hpk⟩⟩)
    hπ hx₀ hp k
  rw [closedLoopState_comp_eq]
  obtain ⟨xm, xp, v, hf, hpi⟩ := hπ _ hinv.2.2
  have hg := (coupledFeedbackMPC_step_feasible hfκ hdg hh hRCIS hf).1
  rw [← hpi] at hg
  exact ⟨hg, hinv.2.2⟩

/-- **Sharpness counterexample for Corollary 1**: for the 1D linear system `f(x, u, p) = 2x + u + p`
with feedback `κ(x, v) = -2x + v`, `𝕏 = 𝕏_f = [-2, 2]`, `𝕌 = [-1, 1]`, `ℙ = [-1/2, 1/2]`, `N = 2`,
and `v_{RCIS} = 0`, the uncoupled terminal set `[-2, 2]` is invariant under `d_{f_κ}` (`[-1/2, 1/2]
⊆ [-2, 2]`) yet violates `d_g(x_{RCIS}^+, v_{RCIS}, x_{RCIS}^-) ≤ 0`. At `x_0 = 1/2`, the MPC
problem is uniquely minimized at `v_0^* = 1/2` (under `(v_0 - 1/2)^2`), and for `p_0 = 1/2 ∈ ℙ`
the successor state `x_1 = 1` admits **no** feasible solution. -/
theorem exists_uncoupledTerminal_coupledFeedbackMPC_infeasible_witness :
    ∃ (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (κ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 4 → ℝ))
      (d_fκ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) →
        (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (d_g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 4 → ℝ))
      (h : (Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ)) → (Fin 1 → ℝ))
      (xRCISMinus xRCISPlus : Fin 1 → (Fin 1 → ℝ)) (vRCIS : Fin 1 → (Fin 1 → ℝ))
      (xMinus xPlus : Fin 3 → Fin 1 → (Fin 1 → ℝ)) (v : Fin 2 → Fin 1 → (Fin 1 → ℝ)),
      IsDecompositionFun (fun x w p ↦ f x (κ x w) p) d_fκ
        Set.univ Set.univ (Set.Icc (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2)) ∧
      IsCoupledConstraintDecomp g κ d_g ∧
      IsBoxPartitionConstraint h ∧
      (∀ s, d_fκ (xRCISMinus s) (fun _ ↦ -1 / 2) (vRCIS s) (xRCISPlus s) (fun _ ↦ 1 / 2) ∈
        Set.Icc (fun _ ↦ -2) (fun _ ↦ 2)) ∧
      (∀ s, d_fκ (xRCISPlus s) (fun _ ↦ 1 / 2) (vRCIS s) (xRCISMinus s) (fun _ ↦ -1 / 2) ∈
        Set.Icc (fun _ ↦ -2) (fun _ ↦ 2)) ∧
      (¬ ∀ s, d_g (fun _ ↦ 2) (vRCIS s) (fun _ ↦ -2) ≤ 0) ∧
      IsCoupledFeedbackMPCFeasible (N := 2) d_fκ d_g
        (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ -2) (fun _ ↦ 2)
        h (fun _ ↦ 1 / 2) xMinus xPlus v ∧
      v 0 (sFirst 1) = (fun _ ↦ 1 / 2) ∧
      (∀ xMinus' xPlus' v',
        IsCoupledFeedbackMPCFeasible (N := 2) d_fκ d_g
          (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ -2) (fun _ ↦ 2)
          h (fun _ ↦ 1 / 2) xMinus' xPlus' v' →
        (v 0 (sFirst 1) 0 - 1 / 2) ^ 2 ≤ (v' 0 (sFirst 1) 0 - 1 / 2) ^ 2) ∧
      f (fun _ ↦ 1 / 2) (κ (fun _ ↦ 1 / 2) (v 0 (sFirst 1))) (fun _ ↦ 1 / 2) = (fun _ ↦ 1) ∧
      ¬ ∃ (xMinus' : Fin 3 → Fin 1 → (Fin 1 → ℝ))
          (xPlus' : Fin 3 → Fin 1 → (Fin 1 → ℝ))
          (v' : Fin 2 → Fin 1 → (Fin 1 → ℝ)),
        IsCoupledFeedbackMPCFeasible (N := 2) d_fκ d_g
          (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ -2) (fun _ ↦ 2)
          h (fun _ ↦ 1) xMinus' xPlus' v' := by
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun x u p ↦ (2 : ℝ) • x + u + p
  let κ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun x v ↦ (-2 : ℝ) • x + v
  let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 4 → ℝ) :=
    fun x u ↦ ![x 0 - 2, -2 - x 0, u 0 - 1, -1 - u 0]
  let d_fκ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) →
      (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun _ p₁ v _ _ ↦ v + p₁
  let d_g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 4 → ℝ) :=
    fun x₁ v x₂ ↦ ![x₁ 0 - 2, -2 - x₂ 0, -2 * x₂ 0 + v 0 - 1, 2 * x₁ 0 - v 0 - 1]
  let h : (Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ)) → (Fin 1 → ℝ) :=
    fun boxes ↦ (boxes (sFirst 1)).1 - (boxes (sLast 1)).2
  let xRCISMinus : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ -2
  let xRCISPlus : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 2
  let vRCIS : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let xMinus : Fin 3 → Fin 1 → (Fin 1 → ℝ) := ![![1 / 2], ![0], ![-1 / 2]]
  let xPlus : Fin 3 → Fin 1 → (Fin 1 → ℝ) := ![![1 / 2], ![1], ![3 / 2]]
  let v : Fin 2 → Fin 1 → (Fin 1 → ℝ) := ![![1 / 2], ![1]]
  refine ⟨f, κ, g, d_fκ, d_g, h, xRCISMinus, xRCISPlus, vRCIS, xMinus, xPlus, v,
    ?_, ?_, isBoxPartitionConstraint_fin1, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [isDecompositionFun_iff]
    refine ⟨?_, fun w _ x _ p _ ↦ ?_,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ i ↦ by dsimp [d_fκ]; linarith [hp i],
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩
    · have hcont : Continuous
          (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
            q.2.2.1 + q.2.1) :=
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).add
          (continuous_fst.comp continuous_snd)
      exact hcont.continuousOn
    · ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [f, κ, d_fκ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [isCoupledConstraintDecomp_iff]
    have hx1 : Continuous
        (fun a : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ a.1 0) :=
      (continuous_apply 0).comp continuous_fst
    have hv0 : Continuous
        (fun a : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ a.2.1 0) :=
      (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
    have hx2 : Continuous
        (fun a : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ a.2.2 0) :=
      (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
    refine ⟨?_, fun x w ↦ ?_, fun x₁ x₁' x₂ hx w i ↦ ?_, fun x₁ x₂ x₂' hx w i ↦ ?_⟩
    · refine continuous_pi fun i ↦ ?_
      rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> [skip; skip; skip; skip; omega] <;> dsimp [d_g]
      · exact hx1.sub continuous_const
      · exact continuous_const.sub hx2
      · exact ((continuous_const.mul hx2).add hv0).sub continuous_const
      · exact ((continuous_const.mul hx1).sub hv0).sub continuous_const
    · ext i; rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> [skip; skip; skip; skip; omega]
      · dsimp [g, κ, d_g]
      · dsimp [g, κ, d_g]
      · dsimp [g, κ, d_g]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · dsimp [g, κ, d_g]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · have hx0 := hx 0
      rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> [skip; skip; skip; skip; omega] <;>
        (dsimp [d_g]; linarith)
    · have hx0 := hx 0
      rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> [skip; skip; skip; skip; omega] <;>
        (dsimp [d_g]; linarith)
  · intro s; obtain rfl : s = 0 := Subsingleton.elim s 0
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      (obtain rfl : i = 0 := Subsingleton.elim i 0;
       simp only [d_fκ, vRCIS, Pi.add_apply]; norm_num)
  · intro s; obtain rfl : s = 0 := Subsingleton.elim s 0
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      (obtain rfl : i = 0 := Subsingleton.elim i 0;
       simp only [d_fκ, vRCIS, Pi.add_apply]; norm_num)
  · intro hall
    have h2 := hall 0 2
    simp only [d_g, vRCIS, Matrix.cons_val, Pi.zero_apply] at h2
    norm_num at h2
  · rw [isCoupledFeedbackMPCFeasible_iff]
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun k s ↦ ?_, fun k s ↦ ?_, fun k s ↦ ?_,
      ?_, fun s ↦ ?_, fun k ↦ ?_⟩
    · obtain rfl : s = 0 := Subsingleton.elim s 0; rfl
    · obtain rfl : s = 0 := Subsingleton.elim s 0; rfl
    · obtain rfl : s = 0 := Subsingleton.elim s 0
      rcases k with ⟨_ | _ | _, hk⟩ <;> [skip; skip; omega] <;>
        (intro i; obtain rfl : i = 0 := Subsingleton.elim i 0;
         dsimp [d_fκ, xPlus, v, sLast_def]; norm_num)
    · obtain rfl : s = 0 := Subsingleton.elim s 0
      rcases k with ⟨_ | _ | _, hk⟩ <;> [skip; skip; omega] <;>
        (intro i; obtain rfl : i = 0 := Subsingleton.elim i 0;
         dsimp [d_fκ, xMinus, v, sFirst_def]; norm_num)
    · obtain rfl : s = 0 := Subsingleton.elim s 0
      rcases k with ⟨_ | _ | _, hk⟩ <;> [skip; skip; omega] <;>
        (intro i; rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> [skip; skip; skip; skip; omega] <;>
         (dsimp [d_g, xMinus, xPlus, v, sFirst_def, sLast_def]; norm_num))
    · refine Set.Icc_subset_Icc (fun i ↦ ?_) (fun i ↦ ?_) <;>
        (obtain rfl : i = 0 := Subsingleton.elim i 0;
         dsimp [xMinus, xPlus, sFirst_def, sLast_def]; norm_num)
    · obtain rfl : s = 0 := Subsingleton.elim s 0; rfl
    · rcases k with ⟨_ | _ | _, hk⟩ <;> [skip; skip; omega] <;>
        (intro i; obtain rfl : i = 0 := Subsingleton.elim i 0;
         dsimp [h, xMinus, xPlus, sFirst_def, sLast_def]; norm_num)
  · intro _ _ _ _
    have h0 : v 0 (sFirst 1) 0 - 1 / 2 = 0 := by
      simp [v, sFirst_def]
    rw [h0, zero_pow (by norm_num)]
    exact sq_nonneg _
  · ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [f, κ, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sFirst_def,
      Matrix.cons_val_zero]
    norm_num
  · rintro ⟨xMinus', xPlus', v', hfeas'⟩
    rw [isCoupledFeedbackMPCFeasible_iff] at hfeas'
    rcases hfeas' with ⟨hx0m', hx0p', hub', hlb', hdg', hterm', _, hpart'⟩
    have hm0 : xMinus' 0 0 0 = 1 := congrFun (hx0m' 0) 0
    have hp0 : xPlus' 0 0 0 = 1 := congrFun (hx0p' 0) 0
    have hg0_2 : -2 * xMinus' 0 0 0 + v' 0 0 0 - 1 ≤ 0 := by
      simpa [d_g, sFirst_def, sLast_def] using hdg' 0 0 2
    have hg0_3 : 2 * xPlus' 0 0 0 - v' 0 0 0 - 1 ≤ 0 := by
      simpa [d_g, sFirst_def, sLast_def] using hdg' 0 0 3
    have hub0 : v' 0 0 0 + 1 / 2 ≤ xPlus' 1 0 0 := by
      simpa [d_fκ, sLast_def] using hub' 0 0 0
    have hlb0 : xMinus' 1 0 0 ≤ v' 0 0 0 + -1 / 2 := by
      simpa [d_fκ, sFirst_def] using hlb' 0 0 0
    have hg1_2 : -2 * xMinus' 1 0 0 + v' 1 0 0 - 1 ≤ 0 := by
      simpa [d_g, sFirst_def, sLast_def] using hdg' 1 0 2
    have hg1_3 : 2 * xPlus' 1 0 0 - v' 1 0 0 - 1 ≤ 0 := by
      simpa [d_g, sFirst_def, sLast_def] using hdg' 1 0 3
    have hub1 : v' 1 0 0 + 1 / 2 ≤ xPlus' 2 0 0 := by
      simpa [d_fκ, sLast_def] using hub' 1 0 0
    have hlb1 : xMinus' 2 0 0 ≤ v' 1 0 0 + -1 / 2 := by
      simpa [d_fκ, sFirst_def] using hlb' 1 0 0
    have hle1 : xMinus' 1 0 0 ≤ xPlus' 1 0 0 := by
      have hp1 := hpart' 1 0
      simp only [h, Pi.sub_apply, sFirst_def, sLast_def, Pi.zero_apply] at hp1
      linarith
    have hle2 : xMinus' 2 0 ≤ xPlus' 2 0 := by
      intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
      linarith
    have hp2_le : xPlus' 2 0 0 ≤ 2 := by
      have hmem := hterm' (Set.right_mem_Icc.mpr hle2)
      simpa [sLast_def] using hmem.2 0
    linarith

end CoupledFeedbackMPC

/-! ### 3. Section V Nonlinear, Non-Monotone CSTR Cascade -/

section CSTRCascade

/-- Physical and kinetic parameters for the `n_R`-reactor continuous stirred tank reactor (CSTR)
cascade case study (Section V, lines 1269–1338, Table I). -/
structure CSTRParams where
  /-- Number of continuous stirred tank reactors `n_R` in series (`n_R ∈ {1, 3, 5}` in Table I). -/
  n_R : ℕ
  /-- Constant volumetric flow rate `\dot{V}_{out}` through the cascade. -/
  V_dot : ℝ
  /-- Total reactor cascade volume `V_R` (`V_i = V_R / n_R` per tank). -/
  V_R : ℝ
  /-- Fluid mass density `ρ`. -/
  ρ : ℝ
  /-- Specific heat capacity `c_p`. -/
  c_p : ℝ
  /-- Jacket heat-transfer product `kA`. -/
  kA : ℝ
  /-- Universal gas constant `R_{gas}`. -/
  R_gas : ℝ
  /-- Inlet temperature `T_{R,0}` entering the first tank (`60 °C` in Section V). -/
  T_R0 : ℝ
  /-- Nominal main-reaction pre-exponential factors `k_{1,i}` (`A + B → R`). -/
  k₁ : Fin n_R → ℝ
  /-- Nominal side-reaction pre-exponential factors `k_{2,i}` (`2A → S`). -/
  k₂ : Fin n_R → ℝ
  /-- Main-reaction activation energies `E_{A1,i}`. -/
  E_A1 : Fin n_R → ℝ
  /-- Side-reaction activation energies `E_{A2,i}`. -/
  E_A2 : Fin n_R → ℝ
  /-- Nominal main-reaction enthalpies `ΔH_{R1,i}`. -/
  ΔH_R1 : Fin n_R → ℝ
  /-- Nominal side-reaction enthalpies `ΔH_{R2,i}`. -/
  ΔH_R2 : Fin n_R → ℝ

/-- Arrhenius reaction rate `r_{1,i} = k_{1,i} exp(-E_{A1,i} / (R_{gas}(T_{R,i} + 273.15)))
c_{A,i} c_{B,i}` for the primary reaction `A + B → R` (Section V, line 1269). -/
noncomputable def cstrRate1 (k₁ E_A1 R_gas c_A c_B T_R : ℝ) : ℝ :=
  k₁ * Real.exp (-E_A1 / (R_gas * (T_R + 273.15))) * c_A * c_B

/-- Definitional unfolding of `cstrRate1`. -/
theorem cstrRate1_def :
    cstrRate1 = fun k₁ E_A1 R_gas c_A c_B T_R ↦
      k₁ * Real.exp (-E_A1 / (R_gas * (T_R + 273.15))) * c_A * c_B := by rfl

/-- Evaluation formula for `cstrRate1`. -/
@[simp, grind =] lemma cstrRate1_apply (k₁ E_A1 R_gas c_A c_B T_R : ℝ) :
    cstrRate1 k₁ E_A1 R_gas c_A c_B T_R =
      k₁ * Real.exp (-E_A1 / (R_gas * (T_R + 273.15))) * c_A * c_B := by rfl

/-- Arrhenius reaction rate `r_{2,i} = k_{2,i} exp(-E_{A2,i} / (R_{gas}(T_{R,i} + 273.15)))
c_{A,i}^2` for the second-order side reaction `2A → S` (Section V, line 1269). -/
noncomputable def cstrRate2 (k₂ E_A2 R_gas c_A T_R : ℝ) : ℝ :=
  k₂ * Real.exp (-E_A2 / (R_gas * (T_R + 273.15))) * c_A ^ 2

/-- Definitional unfolding of `cstrRate2`. -/
theorem cstrRate2_def :
    cstrRate2 = fun k₂ E_A2 R_gas c_A T_R ↦
      k₂ * Real.exp (-E_A2 / (R_gas * (T_R + 273.15))) * c_A ^ 2 := by rfl

/-- Evaluation formula for `cstrRate2`. -/
@[simp, grind =] lemma cstrRate2_apply (k₂ E_A2 R_gas c_A T_R : ℝ) :
    cstrRate2 k₂ E_A2 R_gas c_A T_R =
      k₂ * Real.exp (-E_A2 / (R_gas * (T_R + 273.15))) * c_A ^ 2 := by rfl

/-- Nominal parameter vector `p_{nom} ∈ ℝ^{4 n_R}` packing `(k_{1,i}, k_{2,i}, ΔH_{R1,i},
ΔH_{R2,i})` for each tank `i : Fin params.n_R`. -/
def CSTRParams.nominalParam (params : CSTRParams) : Fin (4 * params.n_R) → ℝ :=
  fun j ↦
    let i : Fin params.n_R := ⟨j.val / 4, Nat.div_lt_of_lt_mul j.isLt⟩
    match j.val % 4 with
    | 0 => params.k₁ i
    | 1 => params.k₂ i
    | 2 => params.ΔH_R1 i
    | _ => params.ΔH_R2 i

/-- Evaluation formula for `CSTRParams.nominalParam`. -/
@[simp, grind =] lemma CSTRParams.nominalParam_apply (params : CSTRParams)
    (j : Fin (4 * params.n_R)) :
    params.nominalParam j =
      let i : Fin params.n_R := ⟨j.val / 4, Nat.div_lt_of_lt_mul j.isLt⟩
      match j.val % 4 with
      | 0 => params.k₁ i
      | 1 => params.k₂ i
      | 2 => params.ΔH_R1 i
      | _ => params.ΔH_R2 i := by rfl

/-- Continuous-time 5-state-per-reactor ODE vector field (`n_x = 5 n_R`, `n_u = 3 n_R`,
`n_p = 4 n_R`) for the `n_R`-tank CSTR cascade with zero inlet concentrations
`c_{A/B/R/S,0} = 0` and inlet temperature `T_{R,0} = params.T_R0` (Section V, lines
1286–1299). -/
noncomputable def cstrCascadeRHS (params : CSTRParams)
    (x : Fin (5 * params.n_R) → ℝ) (u : Fin (3 * params.n_R) → ℝ)
    (p : Fin (4 * params.n_R) → ℝ) (idx : Fin (5 * params.n_R)) : ℝ :=
  let i : Fin params.n_R := ⟨idx.val / 5, Nat.div_lt_of_lt_mul idx.isLt⟩
  let V_i : ℝ := params.V_R / (params.n_R : ℝ)
  let c_A : ℝ := x ⟨5 * i.val, by omega⟩
  let c_B : ℝ := x ⟨5 * i.val + 1, by omega⟩
  let c_R : ℝ := x ⟨5 * i.val + 2, by omega⟩
  let c_S : ℝ := x ⟨5 * i.val + 3, by omega⟩
  let T_R : ℝ := x ⟨5 * i.val + 4, by omega⟩
  let u_A : ℝ := u ⟨3 * i.val, by omega⟩
  let u_B : ℝ := u ⟨3 * i.val + 1, by omega⟩
  let T_J : ℝ := u ⟨3 * i.val + 2, by omega⟩
  let k_1 : ℝ := p ⟨4 * i.val, by omega⟩
  let k_2 : ℝ := p ⟨4 * i.val + 1, by omega⟩
  let dH_1 : ℝ := p ⟨4 * i.val + 2, by omega⟩
  let dH_2 : ℝ := p ⟨4 * i.val + 3, by omega⟩
  let r_1 : ℝ := cstrRate1 k_1 (params.E_A1 i) params.R_gas c_A c_B T_R
  let r_2 : ℝ := cstrRate2 k_2 (params.E_A2 i) params.R_gas c_A T_R
  let c_A_prev : ℝ := if i.val = 0 then 0 else x ⟨5 * (i.val - 1), by omega⟩
  let c_B_prev : ℝ := if i.val = 0 then 0 else x ⟨5 * (i.val - 1) + 1, by omega⟩
  let c_R_prev : ℝ := if i.val = 0 then 0 else x ⟨5 * (i.val - 1) + 2, by omega⟩
  let c_S_prev : ℝ := if i.val = 0 then 0 else x ⟨5 * (i.val - 1) + 3, by omega⟩
  let T_R_prev : ℝ := if i.val = 0 then params.T_R0 else x ⟨5 * (i.val - 1) + 4, by omega⟩
  match idx.val % 5 with
  | 0 => params.V_dot / V_i * (c_A_prev - c_A) - r_1 - 2 * r_2 + u_A / V_i
  | 1 => params.V_dot / V_i * (c_B_prev - c_B) - r_1 + u_B / V_i
  | 2 => params.V_dot / V_i * (c_R_prev - c_R) + r_1
  | 3 => params.V_dot / V_i * (c_S_prev - c_S) + r_2
  | _ => params.V_dot / V_i * (T_R_prev - T_R) -
      r_1 * dH_1 / (params.ρ * params.c_p) -
      r_2 * dH_2 / (params.ρ * params.c_p) +
      params.kA / (params.ρ * params.c_p * V_i) * (T_J - T_R)

/-- Evaluation formula for `cstrCascadeRHS`. -/
@[simp, grind =] lemma cstrCascadeRHS_apply (params : CSTRParams)
    (x : Fin (5 * params.n_R) → ℝ) (u : Fin (3 * params.n_R) → ℝ)
    (p : Fin (4 * params.n_R) → ℝ) (idx : Fin (5 * params.n_R)) :
    cstrCascadeRHS params x u p idx =
      let i : Fin params.n_R := ⟨idx.val / 5, Nat.div_lt_of_lt_mul idx.isLt⟩
      let V_i : ℝ := params.V_R / (params.n_R : ℝ)
      let c_A : ℝ := x ⟨5 * i.val, by omega⟩
      let c_B : ℝ := x ⟨5 * i.val + 1, by omega⟩
      let c_R : ℝ := x ⟨5 * i.val + 2, by omega⟩
      let c_S : ℝ := x ⟨5 * i.val + 3, by omega⟩
      let T_R : ℝ := x ⟨5 * i.val + 4, by omega⟩
      let u_A : ℝ := u ⟨3 * i.val, by omega⟩
      let u_B : ℝ := u ⟨3 * i.val + 1, by omega⟩
      let T_J : ℝ := u ⟨3 * i.val + 2, by omega⟩
      let k_1 : ℝ := p ⟨4 * i.val, by omega⟩
      let k_2 : ℝ := p ⟨4 * i.val + 1, by omega⟩
      let dH_1 : ℝ := p ⟨4 * i.val + 2, by omega⟩
      let dH_2 : ℝ := p ⟨4 * i.val + 3, by omega⟩
      let r_1 : ℝ := cstrRate1 k_1 (params.E_A1 i) params.R_gas c_A c_B T_R
      let r_2 : ℝ := cstrRate2 k_2 (params.E_A2 i) params.R_gas c_A T_R
      let c_A_prev : ℝ := if i.val = 0 then 0 else x ⟨5 * (i.val - 1), by omega⟩
      let c_B_prev : ℝ := if i.val = 0 then 0 else x ⟨5 * (i.val - 1) + 1, by omega⟩
      let c_R_prev : ℝ := if i.val = 0 then 0 else x ⟨5 * (i.val - 1) + 2, by omega⟩
      let c_S_prev : ℝ := if i.val = 0 then 0 else x ⟨5 * (i.val - 1) + 3, by omega⟩
      let T_R_prev : ℝ :=
        if i.val = 0 then params.T_R0 else x ⟨5 * (i.val - 1) + 4, by omega⟩
      match idx.val % 5 with
      | 0 => params.V_dot / V_i * (c_A_prev - c_A) - r_1 - 2 * r_2 + u_A / V_i
      | 1 => params.V_dot / V_i * (c_B_prev - c_B) - r_1 + u_B / V_i
      | 2 => params.V_dot / V_i * (c_R_prev - c_R) + r_1
      | 3 => params.V_dot / V_i * (c_S_prev - c_S) + r_2
      | _ => params.V_dot / V_i * (T_R_prev - T_R) -
          r_1 * dH_1 / (params.ρ * params.c_p) -
          r_2 * dH_2 / (params.ρ * params.c_p) +
          params.kA / (params.ρ * params.c_p * V_i) * (T_J - T_R) := by rfl

/-- Quadratic CSTR stage cost `ℓ(x_k, u_k, u_{k-1})` (Section V, eq. (9)). -/
def cstrStageCost (n_R : ℕ)
    (Q : Matrix (Fin (5 * n_R)) (Fin (5 * n_R)) ℝ)
    (R R_d : Matrix (Fin (3 * n_R)) (Fin (3 * n_R)) ℝ)
    (x_set : Fin (5 * n_R) → ℝ) (u_set : Fin (3 * n_R) → ℝ)
    (x : Fin (5 * n_R) → ℝ) (u u_prev : Fin (3 * n_R) → ℝ) : ℝ :=
  dotProduct (x - x_set) (Q *ᵥ (x - x_set)) +
    dotProduct (u - u_set) (R *ᵥ (u - u_set)) +
    dotProduct (u - u_prev) (R_d *ᵥ (u - u_prev)) +
    ((∑ i : Fin n_R, u ⟨3 * i.val, by omega⟩) - 1.5) ^ 2 +
    ((∑ i : Fin n_R, u ⟨3 * i.val + 1, by omega⟩) - 1.5) ^ 2

/-- Evaluation formula for `cstrStageCost`. -/
@[simp, grind =] lemma cstrStageCost_apply (n_R : ℕ)
    (Q : Matrix (Fin (5 * n_R)) (Fin (5 * n_R)) ℝ)
    (R R_d : Matrix (Fin (3 * n_R)) (Fin (3 * n_R)) ℝ)
    (x_set : Fin (5 * n_R) → ℝ) (u_set : Fin (3 * n_R) → ℝ)
    (x : Fin (5 * n_R) → ℝ) (u u_prev : Fin (3 * n_R) → ℝ) :
    cstrStageCost n_R Q R R_d x_set u_set x u u_prev =
      dotProduct (x - x_set) (Q *ᵥ (x - x_set)) +
        dotProduct (u - u_set) (R *ᵥ (u - u_set)) +
        dotProduct (u - u_prev) (R_d *ᵥ (u - u_prev)) +
        ((∑ i : Fin n_R, u ⟨3 * i.val, by omega⟩) - 1.5) ^ 2 +
        ((∑ i : Fin n_R, u ⟨3 * i.val + 1, by omega⟩) - 1.5) ^ 2 := by rfl

/-- CSTR terminal cost equal to `10` times the state-offset quadratic cost (Section V,
line 1366). -/
def cstrTerminalCost (n_R : ℕ)
    (Q : Matrix (Fin (5 * n_R)) (Fin (5 * n_R)) ℝ)
    (x_set : Fin (5 * n_R) → ℝ) (x : Fin (5 * n_R) → ℝ) : ℝ :=
  10 * dotProduct (x - x_set) (Q *ᵥ (x - x_set))

/-- Evaluation formula for `cstrTerminalCost`. -/
@[simp, grind =] lemma cstrTerminalCost_apply (n_R : ℕ)
    (Q : Matrix (Fin (5 * n_R)) (Fin (5 * n_R)) ℝ)
    (x_set : Fin (5 * n_R) → ℝ) (x : Fin (5 * n_R) → ℝ) :
    cstrTerminalCost n_R Q x_set x = 10 * dotProduct (x - x_set) (Q *ᵥ (x - x_set)) := by rfl

/-- State box constraints `c_{S,i} ≤ 0.12` and `20 ≤ T_{R,i} ≤ 80` for each reactor `i`
(Section V, lines 1337 and 1343). -/
def cstrStateInBox (n_R : ℕ) (x : Fin (5 * n_R) → ℝ) : Prop :=
  ∀ i : Fin n_R,
    x ⟨5 * i.val + 3, by omega⟩ ≤ 0.12 ∧
    20 ≤ x ⟨5 * i.val + 4, by omega⟩ ∧
    x ⟨5 * i.val + 4, by omega⟩ ≤ 80

/-- Characterization of `cstrStateInBox`. -/
@[simp, grind =] theorem cstrStateInBox_iff (n_R : ℕ) (x : Fin (5 * n_R) → ℝ) :
    cstrStateInBox n_R x ↔
      ∀ i : Fin n_R,
        x ⟨5 * i.val + 3, by omega⟩ ≤ 0.12 ∧
        20 ≤ x ⟨5 * i.val + 4, by omega⟩ ∧
        x ⟨5 * i.val + 4, by omega⟩ ≤ 80 := Iff.rfl

/-- Total educt feed constraints `∑ i, u_{A,i} ≤ 1.5` and `∑ i, u_{B,i} ≤ 1.5` (Section V,
line 1343). -/
def cstrFeedConstraints (n_R : ℕ) (u : Fin (3 * n_R) → ℝ) : Prop :=
  (∑ i : Fin n_R, u ⟨3 * i.val, by omega⟩) ≤ 1.5 ∧
    (∑ i : Fin n_R, u ⟨3 * i.val + 1, by omega⟩) ≤ 1.5

/-- Characterization of `cstrFeedConstraints`. -/
@[simp, grind =] theorem cstrFeedConstraints_iff (n_R : ℕ) (u : Fin (3 * n_R) → ℝ) :
    cstrFeedConstraints n_R u ↔
      (∑ i : Fin n_R, u ⟨3 * i.val, by omega⟩) ≤ 1.5 ∧
        (∑ i : Fin n_R, u ⟨3 * i.val + 1, by omega⟩) ≤ 1.5 := Iff.rfl

private lemma continuousOn_cstrRate1 {n_R : ℕ} {R_gas : ℝ} (hR : R_gas ≠ 0)
    (E_A1 : ℝ) (i : Fin n_R) (j_k : Fin (4 * n_R))
    (j_A j_B j_T : Fin (5 * n_R)) (hjT : j_T = ⟨5 * i.val + 4, by omega⟩) :
    ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦
        cstrRate1 (q.2.2 j_k) E_A1 R_gas (q.1 j_A) (q.1 j_B) (q.1 j_T))
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) := by
  have hk : ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦ q.2.2 j_k)
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) :=
    ((continuous_apply j_k).comp (continuous_snd.comp continuous_snd)).continuousOn
  have hcA : ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦ q.1 j_A)
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) :=
    ((continuous_apply j_A).comp continuous_fst).continuousOn
  have hcB : ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦ q.1 j_B)
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) :=
    ((continuous_apply j_B).comp continuous_fst).continuousOn
  have hT : ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦
        R_gas * (q.1 j_T + 273.15))
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) :=
    (continuous_const.mul
      (((continuous_apply j_T).comp continuous_fst).add continuous_const)).continuousOn
  have hden : ∀ q ∈
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ :
        Set ((Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ))),
      R_gas * (q.1 j_T + 273.15) ≠ 0 := by
    intro q hq
    rw [hjT]
    exact mul_ne_zero hR (hq.1 i)
  have hexp : ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦
        Real.exp (-E_A1 / (R_gas * (q.1 j_T + 273.15))))
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.div hT hden)
  exact ((hk.mul hexp).mul hcA).mul hcB

private lemma continuousOn_cstrRate2 {n_R : ℕ} {R_gas : ℝ} (hR : R_gas ≠ 0)
    (E_A2 : ℝ) (i : Fin n_R) (j_k : Fin (4 * n_R))
    (j_A j_T : Fin (5 * n_R)) (hjT : j_T = ⟨5 * i.val + 4, by omega⟩) :
    ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦
        cstrRate2 (q.2.2 j_k) E_A2 R_gas (q.1 j_A) (q.1 j_T))
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) := by
  have hk : ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦ q.2.2 j_k)
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) :=
    ((continuous_apply j_k).comp (continuous_snd.comp continuous_snd)).continuousOn
  have hcA : ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦ (q.1 j_A) ^ 2)
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) :=
    (((continuous_apply j_A).comp continuous_fst).pow 2).continuousOn
  have hT : ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦
        R_gas * (q.1 j_T + 273.15))
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) :=
    (continuous_const.mul
      (((continuous_apply j_T).comp continuous_fst).add continuous_const)).continuousOn
  have hden : ∀ q ∈
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ :
        Set ((Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ))),
      R_gas * (q.1 j_T + 273.15) ≠ 0 := by
    intro q hq
    rw [hjT]
    exact mul_ne_zero hR (hq.1 i)
  have hexp : ContinuousOn
      (fun q : (Fin (5 * n_R) → ℝ) × (Fin (3 * n_R) → ℝ) × (Fin (4 * n_R) → ℝ) ↦
        Real.exp (-E_A2 / (R_gas * (q.1 j_T + 273.15))))
      ({x | ∀ r : Fin n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ Set.univ ×ˢ Set.univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.div hT hden)
  exact (hk.mul hexp).mul hcA

/-- Continuity of `cstrCascadeRHS` on the physical temperature domain where `T_{R,i} + 273.15 ≠ 0`
for every reactor `i` (Section V, lines 1269–1298, 1369). -/
theorem cstrCascadeRHS_continuousOn (params : CSTRParams) (hR : params.R_gas ≠ 0) :
    ContinuousOn
      (fun q : (Fin (5 * params.n_R) → ℝ) × (Fin (3 * params.n_R) → ℝ) ×
          (Fin (4 * params.n_R) → ℝ) ↦
        cstrCascadeRHS params q.1 q.2.1 q.2.2)
      ({x | ∀ i : Fin params.n_R, x ⟨5 * i.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ
        Set.univ ×ˢ Set.univ) := by
  rw [continuousOn_pi]
  intro idx
  let i : Fin params.n_R := ⟨idx.val / 5, Nat.div_lt_of_lt_mul idx.isLt⟩
  have hr1 := continuousOn_cstrRate1 hR (params.E_A1 i) i
    ⟨4 * i.val, by omega⟩ ⟨5 * i.val, by omega⟩ ⟨5 * i.val + 1, by omega⟩
    ⟨5 * i.val + 4, by omega⟩ rfl
  have hr2 := continuousOn_cstrRate2 hR (params.E_A2 i) i
    ⟨4 * i.val + 1, by omega⟩ ⟨5 * i.val, by omega⟩
    ⟨5 * i.val + 4, by omega⟩ rfl
  have hstate : ∀ j : Fin (5 * params.n_R), ContinuousOn
      (fun q : (Fin (5 * params.n_R) → ℝ) × (Fin (3 * params.n_R) → ℝ) ×
          (Fin (4 * params.n_R) → ℝ) ↦ q.1 j)
      ({x | ∀ r : Fin params.n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ
        Set.univ ×ˢ Set.univ) := fun j ↦
    ((continuous_apply j).comp continuous_fst).continuousOn
  have hctrl : ∀ j : Fin (3 * params.n_R), ContinuousOn
      (fun q : (Fin (5 * params.n_R) → ℝ) × (Fin (3 * params.n_R) → ℝ) ×
          (Fin (4 * params.n_R) → ℝ) ↦ q.2.1 j)
      ({x | ∀ r : Fin params.n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ
        Set.univ ×ˢ Set.univ) := fun j ↦
    ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).continuousOn
  have hparam : ∀ j : Fin (4 * params.n_R), ContinuousOn
      (fun q : (Fin (5 * params.n_R) → ℝ) × (Fin (3 * params.n_R) → ℝ) ×
          (Fin (4 * params.n_R) → ℝ) ↦ q.2.2 j)
      ({x | ∀ r : Fin params.n_R, x ⟨5 * r.val + 4, by omega⟩ + 273.15 ≠ 0} ×ˢ
        Set.univ ×ˢ Set.univ) := fun j ↦
    ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).continuousOn
  dsimp only [cstrCascadeRHS]
  split <;> split_ifs
  · exact (((continuousOn_const.mul (continuousOn_const.sub (hstate _))).sub hr1).sub
      (continuousOn_const.mul hr2)).add ((hctrl _).div_const _)
  · exact (((continuousOn_const.mul ((hstate _).sub (hstate _))).sub hr1).sub
      (continuousOn_const.mul hr2)).add ((hctrl _).div_const _)
  · exact ((continuousOn_const.mul (continuousOn_const.sub (hstate _))).sub hr1).add
      ((hctrl _).div_const _)
  · exact ((continuousOn_const.mul ((hstate _).sub (hstate _))).sub hr1).add
      ((hctrl _).div_const _)
  · exact (continuousOn_const.mul (continuousOn_const.sub (hstate _))).add hr1
  · exact (continuousOn_const.mul ((hstate _).sub (hstate _))).add hr1
  · exact (continuousOn_const.mul (continuousOn_const.sub (hstate _))).add hr2
  · exact (continuousOn_const.mul ((hstate _).sub (hstate _))).add hr2
  · exact (((continuousOn_const.mul (continuousOn_const.sub (hstate _))).sub
      ((hr1.mul (hparam _)).div_const _)).sub
      ((hr2.mul (hparam _)).div_const _)).add
      (continuousOn_const.mul ((hctrl _).sub (hstate _)))
  · exact (((continuousOn_const.mul ((hstate _).sub (hstate _))).sub
      ((hr1.mul (hparam _)).div_const _)).sub
      ((hr2.mul (hparam _)).div_const _)).add
      (continuousOn_const.mul ((hctrl _).sub (hstate _)))

/-- **Non-monotonicity of the CSTR cascade (Section V, line 1367)**: for any cascade with
`1 ≤ params.n_R` and `0 < params.k₁ ⟨0, _⟩`, `cstrCascadeRHS params` is **neither
state-monotone nor parameter-monotone** (both on the physical temperature domain and globally). -/
theorem cstrCascadeRHS_not_monotone (params : CSTRParams)
    (hn : 0 < params.n_R) (hk₁ : 0 < params.k₁ ⟨0, hn⟩) :
    ¬ IsStateMonotoneOn (cstrCascadeRHS params)
        {x | ∀ i : Fin params.n_R, x ⟨5 * i.val + 4, by omega⟩ + 273.15 ≠ 0}
        Set.univ Set.univ ∧
      ¬ IsParamMonotoneOn (cstrCascadeRHS params)
        {x | ∀ i : Fin params.n_R, x ⟨5 * i.val + 4, by omega⟩ + 273.15 ≠ 0}
        Set.univ Set.univ := by
  have h5 : 0 < 5 * params.n_R := by omega
  have h4 : 0 < 4 * params.n_R := by omega
  let idx0 : Fin (5 * params.n_R) := ⟨0, h5⟩
  let idx1 : Fin (5 * params.n_R) := ⟨1, by omega⟩
  let x₁ : Fin (5 * params.n_R) → ℝ := Function.update 0 idx0 1
  let x₂ : Fin (5 * params.n_R) → ℝ := Function.update x₁ idx1 1
  have hx₁_dom : x₁ ∈ {x | ∀ i : Fin params.n_R, x ⟨5 * i.val + 4, by omega⟩ + 273.15 ≠ 0} := by
    intro i
    have hne : (⟨5 * i.val + 4, by omega⟩ : Fin (5 * params.n_R)) ≠ idx0 := by
      intro heq; have := congrArg Fin.val heq; simp [idx0] at this
    simp only [x₁, Function.update_of_ne hne, Pi.zero_apply, zero_add]
    norm_num
  have hx₂_dom : x₂ ∈ {x | ∀ i : Fin params.n_R, x ⟨5 * i.val + 4, by omega⟩ + 273.15 ≠ 0} := by
    intro i
    have hne1 : (⟨5 * i.val + 4, by omega⟩ : Fin (5 * params.n_R)) ≠ idx1 := by
      intro heq; have := congrArg Fin.val heq; simp [idx1] at this
    have hne0 : (⟨5 * i.val + 4, by omega⟩ : Fin (5 * params.n_R)) ≠ idx0 := by
      intro heq; have := congrArg Fin.val heq; simp [idx0] at this
    simp only [x₂, x₁, Function.update_of_ne hne1, Function.update_of_ne hne0,
      Pi.zero_apply, zero_add]
    norm_num
  have hx₁_cA : x₁ ⟨0, h5⟩ = 1 := by simp [x₁, idx0]
  have hx₁_cB : x₁ ⟨1, by omega⟩ = 0 := by
    have hne : (⟨1, by omega⟩ : Fin (5 * params.n_R)) ≠ idx0 := by
      intro heq; have := congrArg Fin.val heq; simp [idx0] at this
    simp [x₁, Function.update_of_ne hne]
  have hx₁_TR : x₁ ⟨4, by omega⟩ = 0 := by
    have hne : (⟨4, by omega⟩ : Fin (5 * params.n_R)) ≠ idx0 := by
      intro heq; have := congrArg Fin.val heq; simp [idx0] at this
    simp [x₁, Function.update_of_ne hne]
  have hx₂_cA : x₂ ⟨0, h5⟩ = 1 := by
    have hne : (⟨0, h5⟩ : Fin (5 * params.n_R)) ≠ idx1 := by
      intro heq; have := congrArg Fin.val heq; simp [idx1] at this
    simp [x₂, Function.update_of_ne hne, hx₁_cA]
  have hx₂_cB : x₂ ⟨1, by omega⟩ = 1 := by simp [x₂, idx1]
  have hx₂_TR : x₂ ⟨4, by omega⟩ = 0 := by
    have hne : (⟨4, by omega⟩ : Fin (5 * params.n_R)) ≠ idx1 := by
      intro heq; have := congrArg Fin.val heq; simp [idx1] at this
    simp [x₂, Function.update_of_ne hne, hx₁_TR]
  have hp0 : params.nominalParam ⟨0, h4⟩ = params.k₁ ⟨0, hn⟩ := by
    simp [CSTRParams.nominalParam]
  refine ⟨?_, ?_⟩
  · intro hmono
    rw [isStateMonotoneOn_iff] at hmono
    have hxle : x₁ ≤ x₂ := by
      intro j
      by_cases hj : j = idx1
      · subst hj; simp only [x₂, Function.update_self]; rw [hx₁_cB]; norm_num
      · simp [x₂, Function.update_of_ne hj]
    have hle := hmono x₁ hx₁_dom x₂ hx₂_dom hxle 0 (Set.mem_univ _)
      params.nominalParam (Set.mem_univ _) idx0
    simp only [cstrCascadeRHS_apply, idx0, Nat.zero_div, Nat.zero_mod,
      hx₁_cA, hx₁_cB, hx₁_TR, hx₂_cA, hx₂_cB, hx₂_TR, hp0, cstrRate1_apply, cstrRate2_apply,
      Pi.zero_apply, mul_zero, sub_zero, mul_one, zero_add] at hle
    have hexp : 0 < (params.k₁ ⟨0, hn⟩) *
        Real.exp (-params.E_A1 ⟨0, hn⟩ / (params.R_gas * 273.15)) :=
      mul_pos hk₁ (Real.exp_pos _)
    linarith
  · intro hmono
    rw [isParamMonotoneOn_iff] at hmono
    let pidx0 : Fin (4 * params.n_R) := ⟨0, h4⟩
    let p₂ : Fin (4 * params.n_R) → ℝ :=
      Function.update params.nominalParam pidx0 (params.k₁ ⟨0, hn⟩ + 1)
    have hple : params.nominalParam ≤ p₂ := by
      intro j
      by_cases hj : j = pidx0
      · subst hj; simp only [p₂, Function.update_self]; rw [hp0]; linarith
      · simp [p₂, Function.update_of_ne hj]
    have hp₂_0 : p₂ ⟨0, h4⟩ = params.k₁ ⟨0, hn⟩ + 1 := by simp [p₂, pidx0]
    have hp₂_1 : p₂ ⟨1, by omega⟩ = params.nominalParam ⟨1, by omega⟩ := by
      have hne : (⟨1, by omega⟩ : Fin (4 * params.n_R)) ≠ pidx0 := by
        intro heq; have := congrArg Fin.val heq; simp [pidx0] at this
      simp [p₂, Function.update_of_ne hne]
    have hle := hmono params.nominalParam (Set.mem_univ _) p₂ (Set.mem_univ _) hple
      x₂ hx₂_dom 0 (Set.mem_univ _) idx0
    simp only [cstrCascadeRHS_apply, idx0, Nat.zero_div, Nat.zero_mod,
      hx₂_cA, hx₂_cB, hx₂_TR, hp0, hp₂_0, hp₂_1, cstrRate1_apply, cstrRate2_apply,
      Pi.zero_apply, mul_one, zero_add] at hle
    have hexp : 0 < Real.exp (-params.E_A1 ⟨0, hn⟩ / (params.R_gas * 273.15)) :=
      Real.exp_pos _
    linarith

end CSTRCascade

end Papers.arxiv_2408_17348
