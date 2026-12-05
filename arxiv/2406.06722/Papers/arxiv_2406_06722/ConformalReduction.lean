module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.ConformalEuler

/-!
# Moving-Frame Reduction of the Conformal Euler System (Appendix A)

This module formalizes the moving-frame transformation (`system-appendix`, eqs. 1238–1243), the
velocity-potential decomposition $\xi = c T_h^{-1} \eta + \zeta$ (`decomposition`,
`system-eta-zeta`, eqs. 1254–1265), the reduction to the nonlocal scalar evolution equation
(`full-single-eq`, eqs. 1269–1275), and the recovery of `SatisfiesNonlocalModel` when
$\zeta \equiv 0$ and $h'(t) \equiv 0$ (`single-eq`) from Appendix A of Spencer Locke and Dmitry
E. Pelinovsky, *On smooth and peaked traveling waves in a local model for shallow water waves*
(`arXiv:2406.06722`).

## Main declarations

* `Papers.arxiv_2406_06722.SatisfiesMovingConformalSystem`: conformal Euler system in the
  moving frame (`system-appendix`).
* `Papers.arxiv_2406_06722.SatisfiesEtaZetaSystemAt`,
  `Papers.arxiv_2406_06722.SatisfiesEtaZetaSystem`: decomposed system (`system-eta-zeta`)
  under $\xi = c T_h^{-1} \eta + \zeta$, pointwise at $t$ and globally.
* `Papers.arxiv_2406_06722.SatisfiesFullSingleEqAt`,
  `Papers.arxiv_2406_06722.SatisfiesFullSingleEq`: single scalar equation (`full-single-eq`)
  with the repaired depth-derivative term $+(c h'(t))(\partial_h T_h^{-1})\eta$.
* `Papers.arxiv_2406_06722.movingFrame_chainRule_iff`: equivalence between moving-frame chain
  rule substitutions in (`time-Bab-eq`) and (`system-appendix`).
* `Papers.arxiv_2406_06722.etaZetaSystem_of_movingConformal`: derivation of (`system-eta-zeta`)
  from (`system-appendix`).
* `Papers.arxiv_2406_06722.fullSingleEqAt_of_etaZetaSystemAt`,
  `Papers.arxiv_2406_06722.fullSingleEq_of_etaZetaSystem`: reduction from (`system-eta-zeta`)
  to (`full-single-eq`).
* `Papers.arxiv_2406_06722.nonlocalModel_of_fullSingleEq`: recovery of `SatisfiesNonlocalModel`
  from (`full-single-eq`) when $\zeta \equiv 0$ and $h(t) \equiv h_0 \ne 0$.

## Source correspondence

* `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`, Appendix A).

## Formalization Notes

In `ToyModelBabenkoFin.tex` (`\label{full-single-eq}`, line 1271), substituting
$x_t = h'(t)(\partial_h T_h^{-1})\eta + T_h^{-1}\eta_t$ into the $+c x_t$ term of
`(\ref{system-eta-zeta})` (line 1260) yields $+(c h'(t))(\partial_h T_h^{-1})\eta$, whereas line
1271 omits the speed factor $c$ and prints $+h'(t)(\partial_h T_h^{-1})\eta$.
`SatisfiesFullSingleEqAt`, `SatisfiesFullSingleEq`, and `fullSingleEq_of_etaZetaSystem` formalize
the repaired coefficient `(c * h') • opDhThInv (h t) η₁`; see
`Papers/arxiv_2406_06722/Errata.lean` (`exists_full_single_eq_literal_counterexample`) and
`README.md#formalization-notes` Section 2 for a compiling counterexample to the literal line
1271 formula.
-/

public section

noncomputable section

open Complex Filter Real TauCeti Topology

namespace Papers.arxiv_2406_06722

local instance instFactTwoPiPosConfRed : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Moving-frame conformal Euler system (`system-appendix`, eqs. 1238–1243) in the reference
frame moving with wave speed $c$. -/
def SatisfiesMovingConformalSystem (h : ℝ → ℝ) (c : ℝ) (ξ η : ℝ → CircleSobolev 2 ℂ) : Prop :=
  ∀ t : ℝ, h t ≠ 0 ∧ IsRealValued (ξ t) ∧ IsRealValued (η t) ∧
    ∃ (h' : ℝ) (ξt ηt : CircleSobolev 1 ℂ),
      HasDerivAt h h' t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ξ s)) ξt t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
      let xu := conformalXu (h t) (η t)
      let xt := conformalXt (h t) h' (η t) ηt
      let ξu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t)
      let ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
      let η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
      conformalMul ηt xu - conformalMul ηu xt + opTh (h t) ξu - c • ηu = 0 ∧
      conformalMul ξt xu - conformalMul ξu xt + conformalMul η₁ xu - c • ξu +
        opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu) = 0

/-- Pointwise decomposed moving-frame system (`system-eta-zeta`, eqs. 1258–1265) at time $t$
under $\xi = c T_h^{-1} \eta + \zeta$ (`decomposition`, eq. 1254). -/
def SatisfiesEtaZetaSystemAt (h : ℝ → ℝ) (c : ℝ) (η ζ : ℝ → CircleSobolev 2 ℂ) (t : ℝ) : Prop :=
  h t ≠ 0 ∧ IsRealValued (η t) ∧ IsRealValued (ζ t) ∧
    ∃ (h' : ℝ) (ηt ζt : CircleSobolev 1 ℂ),
      HasDerivAt h h' t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ζ s)) ζt t ∧
      let xu := conformalXu (h t) (η t)
      let xt := conformalXt (h t) h' (η t) ηt
      let ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
      let ζu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ t)
      let η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
      conformalMul ηt xu - conformalMul ηu xt + opTh (h t) ζu = 0 ∧
      conformalMul ζt xu - conformalMul ζu xt + conformalMul η₁ xu - c • ζu + c • xt -
        c ^ 2 • opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) +
        opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt + conformalMul η₁ ηu +
          c • conformalMul ηu xt -
          c • conformalMul ηt (opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t))) = 0

/-- Definitional characterization of `SatisfiesEtaZetaSystemAt`. -/
theorem satisfiesEtaZetaSystemAt_iff (h : ℝ → ℝ) (c : ℝ) (η ζ : ℝ → CircleSobolev 2 ℂ) (t : ℝ) :
    SatisfiesEtaZetaSystemAt h c η ζ t ↔
      h t ≠ 0 ∧ IsRealValued (η t) ∧ IsRealValued (ζ t) ∧
        ∃ (h' : ℝ) (ηt ζt : CircleSobolev 1 ℂ),
          HasDerivAt h h' t ∧
          HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
          HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ζ s)) ζt t ∧
          let xu := conformalXu (h t) (η t)
          let xt := conformalXt (h t) h' (η t) ηt
          let ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
          let ζu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ t)
          let η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
          conformalMul ηt xu - conformalMul ηu xt + opTh (h t) ζu = 0 ∧
          conformalMul ζt xu - conformalMul ζu xt + conformalMul η₁ xu - c • ζu + c • xt -
            c ^ 2 • opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) +
            opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt + conformalMul η₁ ηu +
              c • conformalMul ηu xt -
              c • conformalMul ηt (opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t))) = 0 :=
  Iff.rfl

/-- Decomposed moving-frame system (`system-eta-zeta`, eqs. 1258–1265) under
$\xi = c T_h^{-1} \eta + \zeta$ (`decomposition`, eq. 1254). -/
def SatisfiesEtaZetaSystem (h : ℝ → ℝ) (c : ℝ) (η ζ : ℝ → CircleSobolev 2 ℂ) : Prop :=
  ∀ t : ℝ, SatisfiesEtaZetaSystemAt h c η ζ t

/-- Definitional characterization of `SatisfiesEtaZetaSystem`. -/
theorem satisfiesEtaZetaSystem_iff (h : ℝ → ℝ) (c : ℝ) (η ζ : ℝ → CircleSobolev 2 ℂ) :
    SatisfiesEtaZetaSystem h c η ζ ↔ ∀ t : ℝ, SatisfiesEtaZetaSystemAt h c η ζ t := Iff.rfl

/-- Pointwise nonlocal scalar evolution equation (`full-single-eq`, eqs. 1269–1274) at time $t$
with the repaired depth-derivative coefficient $(c h'(t))(\partial_h T_h^{-1})\eta$. -/
def SatisfiesFullSingleEqAt (h : ℝ → ℝ) (c : ℝ) (η ζ : ℝ → CircleSobolev 2 ℂ) (t : ℝ) : Prop :=
  h t ≠ 0 ∧ IsRealValued (η t) ∧ IsRealValued (ζ t) ∧
    ∃ (h' : ℝ) (ηt ζt : CircleSobolev 1 ℂ),
      HasDerivAt h h' t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ζ s)) ζt t ∧
      let xu := conformalXu (h t) (η t)
      let xt := conformalXt (h t) h' (η t) ηt
      let ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
      let ζu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ t)
      let η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
      conformalMul ζt xu - conformalMul ζu xt +
        opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt) +
        (c * h') • opDhThInv (h t) η₁ + (2 * c) • opThInv (h t) ηt -
        c ^ 2 • opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) +
        conformalMul η₁ xu + (1 / 2 : ℝ) •
          opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)) = 0

/-- Definitional characterization of `SatisfiesFullSingleEqAt`. -/
theorem satisfiesFullSingleEqAt_iff (h : ℝ → ℝ) (c : ℝ) (η ζ : ℝ → CircleSobolev 2 ℂ) (t : ℝ) :
    SatisfiesFullSingleEqAt h c η ζ t ↔
      h t ≠ 0 ∧ IsRealValued (η t) ∧ IsRealValued (ζ t) ∧
        ∃ (h' : ℝ) (ηt ζt : CircleSobolev 1 ℂ),
          HasDerivAt h h' t ∧
          HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
          HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ζ s)) ζt t ∧
          let xu := conformalXu (h t) (η t)
          let xt := conformalXt (h t) h' (η t) ηt
          let ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
          let ζu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ t)
          let η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
          conformalMul ζt xu - conformalMul ζu xt +
            opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt) +
            (c * h') • opDhThInv (h t) η₁ + (2 * c) • opThInv (h t) ηt -
            c ^ 2 • opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) +
            conformalMul η₁ xu + (1 / 2 : ℝ) •
              opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2)
                (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)) = 0 :=
  Iff.rfl

/-- Nonlocal scalar evolution equation (`full-single-eq`, eqs. 1269–1274) for all $t \in \mathbb{R}$
with the repaired depth-derivative coefficient $(c h'(t))(\partial_h T_h^{-1})\eta$. -/
def SatisfiesFullSingleEq (h : ℝ → ℝ) (c : ℝ) (η ζ : ℝ → CircleSobolev 2 ℂ) : Prop :=
  ∀ t : ℝ, SatisfiesFullSingleEqAt h c η ζ t

/-- Definitional characterization of `SatisfiesFullSingleEq`. -/
theorem satisfiesFullSingleEq_iff (h : ℝ → ℝ) (c : ℝ) (η ζ : ℝ → CircleSobolev 2 ℂ) :
    SatisfiesFullSingleEq h c η ζ ↔ ∀ t : ℝ, SatisfiesFullSingleEqAt h c η ζ t := Iff.rfl

private lemma conformalXt_moving_shift (h h' c : ℝ) (η : CircleSobolev 2 ℂ)
    (ηt : CircleSobolev 1 ℂ) :
    let ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η
    conformalXt h h' η (ηt - c • ηu) =
      conformalXt h h' η ηt + c • CircleSobolev.single 0 1 - c • conformalXu h η := by
  intro ηu
  rw [conformalXt_def, conformalXt_def, conformalXu_def]
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
  have hop : opThInv h ηu = opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    have h1 := congrArg (fun x : CircleSobolev 1 ℂ ↦ x.coeff n)
      (opKh_eq_opThInv_comp_derivative h (by norm_num : (1 : ℝ) + 1 ≤ 2) η)
    exact h1.symm
  rw [hop, smul_add]
  abel

/-- Equivalence between the moving-frame chain rule substitutions (`appendix`, eqs. 1246–1250)
$\xi_t \mapsto \xi_t - c\xi_u$, $\eta_t \mapsto \eta_t - c\eta_u$, $x_t \mapsto x_t + c - c x_u$
in (`time-Bab-eq`) and the moving-frame equations (`system-appendix`, eqs. 1240–1241). -/
theorem movingFrame_chainRule_iff (h h' c : ℝ) (ξ η : CircleSobolev 2 ℂ)
    (ξt ηt : CircleSobolev 1 ℂ) :
    let xu := conformalXu h η
    let xt := conformalXt h h' η ηt
    let xt_shift := conformalXt h h' η (ηt - c •
      CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η)
    let ξu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) ξ
    let ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η
    let η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η
    (conformalMul (ηt - c • ηu) xu - conformalMul ηu xt_shift + opTh h ξu = 0 ∧
      conformalMul (ξt - c • ξu) xu - conformalMul ξu xt_shift + conformalMul η₁ xu +
        opThInv h (conformalMul (ξt - c • ξu) ηu - conformalMul ξu (ηt - c • ηu) +
          conformalMul η₁ ηu) = 0) ↔
    (conformalMul ηt xu - conformalMul ηu xt + opTh h ξu - c • ηu = 0 ∧
      conformalMul ξt xu - conformalMul ξu xt + conformalMul η₁ xu - c • ξu +
        opThInv h (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu) = 0) := by
  intro xu xt xt_shift ξu ηu η₁
  have hxt_eq : xt_shift = xt + c • CircleSobolev.single 0 1 - c • xu :=
    conformalXt_moving_shift h h' c η ηt
  have hcm_sub_left : ∀ x y z : CircleSobolev 1 ℂ,
      conformalMul (x - y) z = conformalMul x z - conformalMul y z := fun x y z ↦ by
    rw [conformalMul_def, conformalMul_def, conformalMul_def]; simp only [map_sub, sub_apply]
  have hcm_add_right : ∀ x y z : CircleSobolev 1 ℂ,
      conformalMul x (y + z) = conformalMul x y + conformalMul x z := fun x y z ↦
    map_add _ _ _
  have hcm_sub_right : ∀ x y z : CircleSobolev 1 ℂ,
      conformalMul x (y - z) = conformalMul x y - conformalMul x z := fun x y z ↦
    map_sub _ _ _
  have hcm_smul_left : ∀ (r : ℝ) (x z : CircleSobolev 1 ℂ),
      conformalMul (r • x) z = r • conformalMul x z := fun r x z ↦ by
    rw [conformalMul_def, conformalMul_def, ContinuousLinearMap.map_smul_of_tower]
    rfl
  have hcm_smul_right : ∀ (r : ℝ) (x z : CircleSobolev 1 ℂ),
      conformalMul x (r • z) = r • conformalMul x z := fun r x z ↦
    ContinuousLinearMap.map_smul_of_tower _ r z
  have h1_id : conformalMul (ηt - c • ηu) xu - conformalMul ηu xt_shift + opTh h ξu =
      conformalMul ηt xu - conformalMul ηu xt + opTh h ξu - c • ηu := by
    rw [hxt_eq, hcm_sub_left, hcm_smul_left, hcm_sub_right, hcm_add_right,
      hcm_smul_right, hcm_smul_right, conformalMul_single_zero, conformalMul_comm ηu xu]
    abel
  have h2_id : conformalMul (ξt - c • ξu) xu - conformalMul ξu xt_shift + conformalMul η₁ xu +
        opThInv h (conformalMul (ξt - c • ξu) ηu - conformalMul ξu (ηt - c • ηu) +
          conformalMul η₁ ηu) =
      conformalMul ξt xu - conformalMul ξu xt + conformalMul η₁ xu - c • ξu +
        opThInv h (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu) := by
    have hinner : conformalMul (ξt - c • ξu) ηu - conformalMul ξu (ηt - c • ηu) +
          conformalMul η₁ ηu =
        conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu := by
      rw [hcm_sub_left, hcm_smul_left, hcm_sub_right, hcm_smul_right, conformalMul_comm ξu ηu]
      abel
    rw [hinner, hxt_eq, hcm_sub_left, hcm_smul_left, hcm_sub_right, hcm_add_right,
      hcm_smul_right, hcm_smul_right, conformalMul_single_zero, conformalMul_comm ξu xu]
    abel
  rw [h1_id, h2_id]

private lemma opTh_opThInv_deriv {s t : ℝ} (hst : s + 1 ≤ t) {h : ℝ} (hh : h ≠ 0)
    (a : CircleSobolev t ℂ) :
    opTh h (CircleSobolev.derivative (2 * π) hst (opThInv h a)) =
      CircleSobolev.derivative (2 * π) hst a := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  have h1 := congrArg (fun x : CircleSobolev s ℂ ↦ x.coeff n)
    (opTh_opThInv hh (CircleSobolev.derivative (2 * π) hst a))
  simp only [coeff_opTh, coeff_opThInv, CircleSobolev.coeff_derivative, smul_eq_mul,
    coeff_projZeroMean] at h1 ⊢
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simpa [hn, mul_assoc, mul_left_comm] using h1

/-- Substitution $\xi = c T_h^{-1} \eta + \zeta$ (`decomposition`, eq. 1254) transforms
(`system-appendix`, eqs. 1240–1241) into (`system-eta-zeta`, eqs. 1259–1261). -/
theorem etaZetaSystem_of_movingConformal {h : ℝ → ℝ} {c : ℝ} {η ζ : ℝ → CircleSobolev 2 ℂ}
    (hh_pos : ∀ t, h t ≠ 0) (hηr : ∀ t, IsRealValued (η t)) (hζr : ∀ t, IsRealValued (ζ t))
    (hmov : SatisfiesMovingConformalSystem h c
      (fun t ↦ c • opThInv (h t) (η t) + ζ t) η) :
    SatisfiesEtaZetaSystem h c η ζ := by
  intro t
  refine ⟨hh_pos t, hηr t, hζr t, ?_⟩
  obtain ⟨hh, _, _, h', ξt, ηt, hdh, hdξ, hdη, he1, he2⟩ := hmov t
  have hd_op : HasDerivAt
      (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (opThInv (h s) (η s)))
      (h' • opDhThInv (h t) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)) +
        opThInv (h t) ηt) t := by
    have hfn : (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (opThInv (h s) (η s))) =
        fun s ↦ opThInv (h s) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) := by
      ext s n; simp [CircleSobolev.coeff_inclusion, coeff_opThInv]
    rw [hfn]
    exact hasDerivAt_opThInv hdh hh hdη
  have hdζ : HasDerivAt
      (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ζ s))
      (ξt - c • conformalXt (h t) h' (η t) ηt) t := by
    have hfn : (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ζ s)) =
        fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (c • opThInv (h s) (η s) + ζ s) -
          c • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (opThInv (h s) (η s)) := by
      ext s n; simp [CircleSobolev.coeff_inclusion]
    rw [hfn]
    exact hdξ.sub (hd_op.const_smul c)
  set ζt := ξt - c • conformalXt (h t) h' (η t) ηt
  have hξt_eq : ξt = c • conformalXt (h t) h' (η t) ηt + ζt := by simp [ζt]
  refine ⟨h', ηt, ζt, hdh, hdη, hdζ, ?_, ?_⟩
  · set xu := conformalXu (h t) (η t)
    set xt := conformalXt (h t) h' (η t) ηt
    set ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
    set ζu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ t)
    have hξu : CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (c • opThInv (h t) (η t) + ζ t) =
        c • opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) + ζu := by
      rw [map_add, ContinuousLinearMap.map_smul_of_tower, derivative_opThInv]
    have hth_kh : opTh (h t) (opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) = ηu := by
      have h1 := opTh_opThInv_deriv (by norm_num : (1 : ℝ) + 1 ≤ 2) hh (η t)
      rw [← derivative_opThInv (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)]
      exact h1
    rw [hξu, map_add, ContinuousLinearMap.map_smul_of_tower, hth_kh] at he1
    convert he1 using 1; abel
  · set xu := conformalXu (h t) (η t)
    set xt := conformalXt (h t) h' (η t) ηt
    set ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
    set ζu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ t)
    set η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
    set kh := opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
    have hξu : CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (c • opThInv (h t) (η t) + ζ t) = c • kh + ζu := by
      rw [map_add, ContinuousLinearMap.map_smul_of_tower, derivative_opThInv]
    rw [hξt_eq, hξu] at he2
    have hcm_add_left : ∀ x y z : CircleSobolev 1 ℂ,
        conformalMul (x + y) z = conformalMul x z + conformalMul y z := fun x y z ↦ by
      rw [conformalMul_def, conformalMul_def, conformalMul_def]; simp only [map_add, add_apply]
    have hcm_smul_left : ∀ (r : ℝ) (x z : CircleSobolev 1 ℂ),
        conformalMul (r • x) z = r • conformalMul x z := fun r x z ↦ by
      rw [conformalMul_def, conformalMul_def, ContinuousLinearMap.map_smul_of_tower]; rfl
    have hxu_split : conformalMul xt xu = xt + conformalMul xt kh := by
      change conformalMul xt (CircleSobolev.single 0 1 + kh) = xt + conformalMul xt kh
      rw [show conformalMul xt (CircleSobolev.single 0 1 + kh) =
        conformalMul xt (CircleSobolev.single 0 1) + conformalMul xt kh from map_add _ _ _,
        conformalMul_single_zero]
    have hmul_1 : conformalMul (c • xt + ζt) xu - conformalMul (c • kh + ζu) xt -
          c • (c • kh + ζu) =
        conformalMul ζt xu - conformalMul ζu xt - c • ζu + c • xt - c ^ 2 • kh := by
      rw [hcm_add_left, hcm_add_left, hcm_smul_left, hcm_smul_left, hxu_split,
        conformalMul_comm xt kh, smul_add, smul_add, smul_smul, ← pow_two]
      abel
    have hmul_2 : conformalMul (c • xt + ζt) ηu - conformalMul (c • kh + ζu) ηt +
          conformalMul η₁ ηu =
        conformalMul ζt ηu - conformalMul ζu ηt + conformalMul η₁ ηu +
          c • conformalMul ηu xt - c • conformalMul ηt kh := by
      rw [hcm_add_left, hcm_add_left, hcm_smul_left, hcm_smul_left,
        conformalMul_comm xt ηu, conformalMul_comm kh ηt]
      abel
    calc conformalMul ζt xu - conformalMul ζu xt + conformalMul η₁ xu - c • ζu + c • xt -
          c ^ 2 • kh +
          opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt + conformalMul η₁ ηu +
            c • conformalMul ηu xt - c • conformalMul ηt kh)
        = (conformalMul (c • xt + ζt) xu - conformalMul (c • kh + ζu) xt + conformalMul η₁ xu -
            c • (c • kh + ζu)) +
            opThInv (h t) (conformalMul (c • xt + ζt) ηu - conformalMul (c • kh + ζu) ηt +
              conformalMul η₁ ηu) := by
          rw [hmul_2]
          congr 1
          calc conformalMul ζt xu - conformalMul ζu xt + conformalMul η₁ xu - c • ζu + c • xt -
                c ^ 2 • kh
              = (conformalMul ζt xu - conformalMul ζu xt - c • ζu + c • xt - c ^ 2 • kh) +
                  conformalMul η₁ xu := by abel
            _ = (conformalMul (c • xt + ζt) xu - conformalMul (c • kh + ζu) xt -
                  c • (c • kh + ζu)) + conformalMul η₁ xu := by rw [← hmul_1]
            _ = conformalMul (c • xt + ζt) xu - conformalMul (c • kh + ζu) xt +
                  conformalMul η₁ xu - c • (c • kh + ζu) := by abel
      _ = 0 := he2

private lemma conformalMul_η₁_ηu_eq_deriv_sq (η : CircleSobolev 2 ℂ) :
    conformalMul (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η)
      (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η) =
      (1 / 2 : ℝ) • CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η η) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  have hder := congrArg (fun x : CircleSobolev 1 ℂ ↦ x.coeff n)
    (derivative_sobolevMul (ht := (by norm_num : (1 / 2 : ℝ) < 1))
      (h := (by norm_num : (1 : ℝ) + 1 ≤ 2)) η η)
  have hcomm := congrArg (fun x : CircleSobolev 1 ℂ ↦ x.coeff n)
    (sobolevMul_comm (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η))
  simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul]
  simp only [CircleSobolev.coeff_add, Pi.add_apply] at hder
  rw [hcomm] at hder
  have hsame : (conformalMul (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η)
        (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η)).coeff n =
      ((sobolevMul (by norm_num : (1 / 2 : ℝ) < 1))
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η)
        (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η)).coeff n := by
    rw [conformalMul_def, coeff_sobolevMul_apply]
  have htwo : ((CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2))
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η η)).coeff n =
      (2 : ℂ) * (conformalMul (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η)
        (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η)).coeff n := by
    rw [hder, hsame]; ring
  rw [htwo]
  push_cast; ring

/-- Pointwise reduction from (`system-eta-zeta`, eqs. 1258–1265) at time $t$ to the single
nonlocal scalar equation (`full-single-eq`, eqs. 1269–1274), with exact
$(c h'(t))(\partial_h T_h^{-1})\eta$ coefficient from expanding
$c x_t = c(h'(t)(\partial_h T_h^{-1})\eta + T_h^{-1}\eta_t)$. -/
theorem fullSingleEqAt_of_etaZetaSystemAt {h : ℝ → ℝ} {c : ℝ} {η ζ : ℝ → CircleSobolev 2 ℂ}
    {t : ℝ} (hsys : SatisfiesEtaZetaSystemAt h c η ζ t) :
    SatisfiesFullSingleEqAt h c η ζ t := by
  obtain ⟨hh, hηr, hζr, h', ηt, ζt, hdh, hdη, hdζ, he1, he2⟩ := hsys
  refine ⟨hh, hηr, hζr, h', ηt, ζt, hdh, hdη, hdζ, ?_⟩
  set xu := conformalXu (h t) (η t)
  set xt := conformalXt (h t) h' (η t) ηt
  set ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
  set ζu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ t)
  set η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
  set kh := opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
  have hζu_eq : -c • ζu = c • opThInv (h t) (conformalMul ηt xu - conformalMul ηu xt) := by
    have h0 := congrArg (opThInv (h t)) he1
    rw [map_add, map_zero, opThInv_opTh hh] at h0
    have hpz : projZeroMean ζu = ζu := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      rw [coeff_projZeroMean]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [ζu]
      · simp [hn]
    rw [hpz] at h0
    have hneg : ζu = -opThInv (h t) (conformalMul ηt xu - conformalMul ηu xt) :=
      eq_neg_of_add_eq_zero_right h0
    rw [hneg, smul_neg, neg_smul, neg_neg]
  have hsplit_op : opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt + conformalMul η₁ ηu +
      c • conformalMul ηu xt - c • conformalMul ηt kh) =
      opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt) +
      opThInv (h t) (conformalMul η₁ ηu) +
      c • opThInv (h t) (conformalMul ηu xt) - c • opThInv (h t) (conformalMul ηt kh) := by
    simp only [map_add, map_sub, ContinuousLinearMap.map_smul_of_tower]
  have hkh_sq : opThInv (h t) (conformalMul η₁ ηu) = (1 / 2 : ℝ) •
      opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)) := by
    rw [conformalMul_η₁_ηu_eq_deriv_sq, ContinuousLinearMap.map_smul_of_tower,
      ← opKh_eq_opThInv_comp_derivative]
  have hcancel_c : c • opThInv (h t) (conformalMul ηt xu - conformalMul ηu xt) + c • xt +
      c • opThInv (h t) (conformalMul ηu xt) - c • opThInv (h t) (conformalMul ηt kh) =
      (c * h') • opDhThInv (h t) η₁ + (2 * c) • opThInv (h t) ηt := by
    have hxu_eq : xu = CircleSobolev.single 0 1 + kh := rfl
    have hm_split : conformalMul ηt xu = ηt + conformalMul ηt kh := by
      rw [hxu_eq, show conformalMul ηt (CircleSobolev.single 0 1 + kh) =
        conformalMul ηt (CircleSobolev.single 0 1) + conformalMul ηt kh from map_add _ _ _,
        conformalMul_single_zero]
    rw [hm_split, map_sub, map_add]
    have hxt_def : xt = h' • opDhThInv (h t) η₁ + opThInv (h t) ηt := rfl
    rw [smul_sub, smul_add]
    calc c • opThInv (h t) ηt + c • opThInv (h t) (conformalMul ηt kh) -
          c • opThInv (h t) (conformalMul ηu xt) + c • xt +
          c • opThInv (h t) (conformalMul ηu xt) - c • opThInv (h t) (conformalMul ηt kh)
        = c • opThInv (h t) ηt + c • (h' • opDhThInv (h t) η₁ + opThInv (h t) ηt) := by
          rw [hxt_def]; abel
      _ = (c * h') • opDhThInv (h t) η₁ + (2 * c) • opThInv (h t) ηt := by
          rw [smul_add, smul_smul,
            show (2 * c) • opThInv (h t) ηt =
              c • opThInv (h t) ηt + c • opThInv (h t) ηt by rw [← add_smul, two_mul]]
          abel
  rw [hsplit_op, hkh_sq] at he2
  rw [sub_eq_add_neg _ (c • ζu), add_assoc _ (-(c • ζu)) (c • xt),
    show -(c • ζu) = -c • ζu by rw [neg_smul], hζu_eq] at he2
  have hstep :
      (conformalMul ζt xu - conformalMul ζu xt +
        opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt) +
        (c * h') • opDhThInv (h t) η₁ + (2 * c) • opThInv (h t) ηt -
        c ^ 2 • kh + conformalMul η₁ xu + (1 / 2 : ℝ) •
          opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t))) =
      (conformalMul ζt xu - conformalMul ζu xt + conformalMul η₁ xu +
          (c • opThInv (h t) (conformalMul ηt xu - conformalMul ηu xt) + c • xt) -
          c ^ 2 • kh +
        (opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt) + (1 / 2 : ℝ) •
          opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)) +
          c • opThInv (h t) (conformalMul ηu xt) - c • opThInv (h t) (conformalMul ηt kh))) := by
    calc _ = (conformalMul ζt xu - conformalMul ζu xt +
            opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt) -
            c ^ 2 • kh + conformalMul η₁ xu + (1 / 2 : ℝ) •
              opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2)
                (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t))) +
          ((c * h') • opDhThInv (h t) η₁ + (2 * c) • opThInv (h t) ηt) := by abel
      _ = _ + (c • opThInv (h t) (conformalMul ηt xu - conformalMul ηu xt) + c • xt +
            c • opThInv (h t) (conformalMul ηu xt) -
            c • opThInv (h t) (conformalMul ηt kh)) := by rw [← hcancel_c]
      _ = _ := by abel
  exact hstep.trans he2

/-- Reduction from (`system-eta-zeta`, eqs. 1258–1265) to the single nonlocal scalar equation
(`full-single-eq`, eqs. 1269–1274), with exact $(c h'(t))(\partial_h T_h^{-1})\eta$ term from
expanding $c x_t = c(h'(t)(\partial_h T_h^{-1})\eta + T_h^{-1}\eta_t)$. -/
theorem fullSingleEq_of_etaZetaSystem {h : ℝ → ℝ} {c : ℝ} {η ζ : ℝ → CircleSobolev 2 ℂ}
    (hsys : SatisfiesEtaZetaSystem h c η ζ) :
    SatisfiesFullSingleEq h c η ζ :=
  fun t ↦ fullSingleEqAt_of_etaZetaSystemAt (hsys t)

/-- Setting $\zeta \equiv 0$ and constant depth $h(t) \equiv h_0 \ne 0$ ($h'(t) \equiv 0$) in
(`full-single-eq`), while ignoring the constraint (`add-constraints-last`) and the first equation
of (`system-eta-zeta`), recovers the nonlocal Babenko evolution model
`SatisfiesNonlocalModel h₀ c η` (`single-eq`, line 1276). -/
theorem nonlocalModel_of_fullSingleEq {h₀ c : ℝ} {η : ℝ → CircleSobolev 2 ℂ}
    (hfull : SatisfiesFullSingleEq (fun _ ↦ h₀) c η (fun _ ↦ 0)) :
    SatisfiesNonlocalModel h₀ c η := by
  rw [satisfiesNonlocalModel_iff]
  intro t
  obtain ⟨_, _, _, h', ηt, ζt, hdh, hdη, hdζ, heq⟩ := hfull t
  have hh' : h' = 0 := (hasDerivAt_const t h₀).unique hdh |>.symm
  have hζt : ζt = 0 := by
    have h0 : HasDerivAt (fun _ : ℝ ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (0 : CircleSobolev 2 ℂ)) 0 t := by
      simpa using hasDerivAt_const t (0 : CircleSobolev 1 ℂ)
    exact hdζ.unique h0
  rw [hh', hζt] at heq
  simp only [conformalMul_zero_left, map_zero, sub_zero, zero_add, mul_zero, zero_smul,
    add_zero] at heq
  refine ⟨ηt, hdη, ?_⟩
  have hrhs_eq : nonlocalOpRHS h₀ c (η t) =
      c ^ 2 • opKh h₀ (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) -
        conformalMul (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
          (conformalXu h₀ (η t)) -
        (1 / 2 : ℝ) • opKh h₀ (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)) := by
    rw [nonlocalOpRHS_def, conformalXu_def, conformalMul_def, map_add]
    have h1 : sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
        (CircleSobolev.single 0 1) =
        CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t) :=
      conformalMul_single_zero _
    rw [h1]
    abel
  rw [hrhs_eq]
  calc (2 * c) • opThInv h₀ ηt
      = ((2 * c) • opThInv h₀ ηt -
          c ^ 2 • opKh h₀ (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) +
          conformalMul (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
            (conformalXu h₀ (η t)) +
          (1 / 2 : ℝ) • opKh h₀ (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t))) +
        (c ^ 2 • opKh h₀ (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) -
          conformalMul (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
            (conformalXu h₀ (η t)) -
          (1 / 2 : ℝ) • opKh h₀ (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t))) := by abel
    _ = 0 + _ := by rw [heq]
    _ = _ := zero_add _

end Papers.arxiv_2406_06722
