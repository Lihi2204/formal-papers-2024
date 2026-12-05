module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Firmino, Laurentiu Leustean,
   "Quantitative asymptotic regularity of the VAM iteration with error terms for m-accretive
   operators in Banach spaces", arXiv:2402.17947, https://arxiv.org/abs/2402.17947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Accretive
public import Papers.arxiv_2402_17947.QuantitativeLemmas

import Mathlib.Analysis.Convex.Basic

/-!
# Resolvent Lemmas, Iteration Definitions, and Quantitative Bounds for VAMe

This module formalizes under standard Lean axioms the Section 2 resolvent identities, the
viscosity approximation method with error terms (VAMe), VAM (global and on closed convex subsets
$C \subseteq X$), and Halpern-type proximal point algorithm (HPPA) iterations, together with the
Section 4 inductive, one-step, and uniform-$K$ quantitative estimates for Paulo Firmino and
Lauren\c{t}iu Leu\c{s}tean, *Quantitative asymptotic regularity of the VAM iteration with error
terms for $m$-accretive operators in Banach spaces* (`arXiv:2402.17947`).

All bounds in this module work in an arbitrary real normed vector space `X` without requiring
completeness, so they apply both to general normed spaces and directly to the Banach-space theorems
in Section 5.

## Main declarations

- **Section 2 resolvent lemmas**:
  `accretive_resolvent_combo_mem_and_eq`, `accretive_norm_resolvent_sub_le`,
  `mAccretive_resolvent_combo_eq`, `mAccretive_norm_resolvent_sub_le`.
- **Iteration definitions and specialization identities**:
  `vameIter`, `vameIter_def`, `vameIter_zero`, `vameIter_succ`, `vamIter`, `vamIter_def`,
  `vamIter_zero`, `vamIter_succ`, `vamIter_eq_vameIter_zero`, `hppaIter`, `hppaIter_def`,
  `hppaIter_zero`, `hppaIter_succ`, `hppaIter_eq_vameIter_const`, `exactHppaIter`,
  `exactHppaIter_def`, `exactHppaIter_zero`, `exactHppaIter_succ`,
  `exactHppaIter_eq_vamIter_const`, `exactHppaIter_eq_hppaIter_zero`, `resolvent_mem_of_subset`,
  `vamSubsetStep_mem`, `vamSubsetIter`, `vamSubsetIter_zero`, `coe_vamSubsetIter_zero`,
  `coe_vamSubsetIter_succ`, `zero_mem_of_mem_zeroSet`.
- **Bound sequence $K_{z,n}$**:
  `vameBoundSeq`, `vameBoundSeq_def`, `vameBoundSeq_zero`, `vameBoundSeq_succ`,
  `vameBoundSeq_mono`, `vameBoundSeq_nonneg`, `vameBoundSeq_zero_error`.
- **Lemma 4.1 and unconditional one-step bounds**:
  `norm_vameIter_sub_zero_le`, `norm_apply_vameIter_sub_zero_le`,
  `norm_vameIter_and_apply_sub_zero_le`, `norm_vameIter_succ_sub_le`,
  `norm_resolvent_vameIter_sub_zero_le`, `norm_resolvent_vameIter_sub_self_le`,
  `norm_resolvent_vameIter_sub_apply_le`, `norm_resolvent_vameIter_sub_self_and_apply_le`,
  `one_sub_mul_alpha_mul_norm_vameIter_sub_zero_le`, `norm_resolvent_vameIter_sub_succ_le`.
- **Proposition 4.2 and residual bounds**:
  `vameStepResidual`, `vameStepResidual_def`, `vameStepResidual_apply`,
  `vameStepResidualStar`, `vameStepResidualStar_def`, `vameStepResidualStar_apply`,
  `norm_resolvent_succ_sub_resolvent_vameIter_le`,
  `norm_resolvent_succ_sub_resolvent_vameIter_star_le`,
  `norm_vameIter_add_two_sub_add_one_le`, `norm_vameIter_add_two_sub_add_one_star_le`.
- **Uniform-$K$, Lemma 4.3(i), and subset-$C$ VAM analogues**:
  uniform-$K$ specializations (`_of_vameBoundSeq_le` and `_simple`), Lemma 4.3(i)
  (`vameBoundSeq_le_of_isH3Error` and `_of_isH3Error` variants), `(H1e_n)` specialization
  (`vameBoundSeq_le_of_isH1Error`), and subset-$C$ accretive VAM Section 4 bounds
  (`vamSubsetIter_bound_le_of_le`, `norm_vamSubsetIter_sub_zero_le`,
  `norm_vamSubsetIter_succ_sub_le`, `norm_resolvent_vamSubsetIter_sub_zero_le`,
  `norm_resolvent_vamSubsetIter_sub_self_le`, `norm_resolvent_vamSubsetIter_sub_apply_le`,
  `norm_vamSubsetIter_add_two_sub_add_one_le`,
  `norm_vamSubsetIter_add_two_sub_add_one_star_le`).

## Source correspondence

- Section 2, Lemma 2.1(i) (`\label{J-eq}`, `main.tex`, lines 163--166):
  `accretive_resolvent_combo_mem_and_eq`.
- Section 2, Lemma 2.1(ii) (`\label{J-ineq}`, `main.tex`, lines 167--170):
  `accretive_norm_resolvent_sub_le`.
- Section 2, $m$-accretive specializations (`main.tex`, lines 184--185):
  `mAccretive_resolvent_combo_eq`, `mAccretive_norm_resolvent_sub_le`.
- Section 1 & Subsection 5.1, VAM (`\eqref{def-VAM}`, `main.tex`, lines 92--100, 668--672,
  717--723): `vamIter`, `vamIter_eq_vameIter_zero`, `resolvent_mem_of_subset`,
  `vamSubsetStep_mem`, `vamSubsetIter`, `zero_mem_of_mem_zeroSet`, and subset-$C$ analogues.
- Section 5.2, HPPA (`main.tex`, lines 730--744):
  `hppaIter`, `exactHppaIter`, `hppaIter_eq_vameIter_const`, `exactHppaIter_eq_vamIter_const`,
  `exactHppaIter_eq_hppaIter_zero`.
- Section 4, VAMe and $K_{z,n}$ (`\eqref{def-VAMe}`, `\eqref{def-Kzn}`, `main.tex`, lines 294--304):
  `vameIter`, `vameBoundSeq`.
- Section 4, Lemma 4.1 (`\label{xn-bound-as-reg}`, `main.tex`, lines 306--337):
  `norm_vameIter_sub_zero_le`, `norm_apply_vameIter_sub_zero_le`,
  `norm_vameIter_and_apply_sub_zero_le`, `norm_vameIter_succ_sub_le`,
  `norm_resolvent_vameIter_sub_zero_le`, `norm_resolvent_vameIter_sub_self_le`,
  `norm_resolvent_vameIter_sub_apply_le`, `norm_resolvent_vameIter_sub_self_and_apply_le`.
- Section 4, Proposition 4.2 (`\label{useful-ineq-Mzn}`, `\label{useful-ineq-Mstarzn}`,
  `\label{main-ineq-VAMe-lambdaone}`, `\label{main-ineq-VAMe-lambdastarone}`, `main.tex`,
  lines 342--397): `vameStepResidual`, `vameStepResidualStar`,
  `norm_resolvent_succ_sub_resolvent_vameIter_le`,
  `norm_resolvent_succ_sub_resolvent_vameIter_star_le`,
  `norm_vameIter_add_two_sub_add_one_le`, `norm_vameIter_add_two_sub_add_one_star_le`.
- Section 4.1, Lemma 4.3(i) (`\label{hthreeen-Kz}`, `main.tex`, lines 423--429):
  `vameBoundSeq_le_of_isH3Error`, `vameBoundSeq_le_of_isH1Error`, and uniform-$K$ / $K_z$ bounds.
-/

@[expose] public section

open Finset MonotoneOperator Set

namespace Papers.arxiv_2402_17947

/-! ### 1. Section 2 Resolvent Lemmas -/

section ResolventLemmas

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Combined resolvent identity for an accretive operator $A$: for $\lambda, \gamma > 0$ and
$x \in \mathrm{ran}(\mathrm{Id} + \lambda A)$,
$(\gamma/\lambda)x + (1 - \gamma/\lambda) J^A_\lambda x \in \mathrm{ran}(\mathrm{Id} + \gamma A)$
and $J^A_\lambda x = J^A_\gamma((\gamma/\lambda)x + (1 - \gamma/\lambda) J^A_\lambda x)$. -/
theorem accretive_resolvent_combo_mem_and_eq {A : X → Set X} (hA : IsAccretive A)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul lam A))) :
    (γ / lam) • x + (1 - γ / lam) • resolvent A lam x ∈
        operatorRange (opAdd (ofFun id) (opSmul γ A)) ∧
      resolvent A lam x =
        resolvent A γ ((γ / lam) • x + (1 - γ / lam) • resolvent A lam x) :=
  ⟨combo_mem_operatorRange_of_mem_operatorRange hlam.ne' γ hx,
    hA.resolvent_eq_resolvent_combo hlam hγ hx⟩

/-- Stepsize perturbation inequality for an accretive operator $A$: for $\lambda, \gamma > 0$ and
$x \in \mathrm{ran}(\mathrm{Id} + \lambda A) \cap \mathrm{ran}(\mathrm{Id} + \gamma A)$,
$\|J^A_\gamma x - J^A_\lambda x\| \le |1 - \gamma/\lambda|\,\|J^A_\lambda x - x\|$. -/
theorem accretive_norm_resolvent_sub_le {A : X → Set X} (hA : IsAccretive A)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) {x : X}
    (hx_lam : x ∈ operatorRange (opAdd (ofFun id) (opSmul lam A)))
    (hx_gam : x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    ‖resolvent A γ x - resolvent A lam x‖ ≤ |1 - γ / lam| * ‖resolvent A lam x - x‖ :=
  hA.norm_resolvent_sub_resolvent_le hlam hγ hx_lam hx_gam

/-- Global resolvent identity for an $m$-accretive operator $A$: for $\lambda, \gamma > 0$ and
every $x \in X$,
$J^A_\lambda x = J^A_\gamma((\gamma/\lambda)x + (1 - \gamma/\lambda) J^A_\lambda x)$. -/
theorem mAccretive_resolvent_combo_eq {A : X → Set X} (hA : IsMAccretive A)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (x : X) :
    resolvent A lam x =
      resolvent A γ ((γ / lam) • x + (1 - γ / lam) • resolvent A lam x) :=
  hA.resolvent_eq_resolvent_combo hlam hγ x

/-- Global stepsize perturbation inequality for an $m$-accretive operator $A$: for
$\lambda, \gamma > 0$ and every $x \in X$,
$\|J^A_\gamma x - J^A_\lambda x\| \le |1 - \gamma/\lambda|\,\|J^A_\lambda x - x\|$. -/
theorem mAccretive_norm_resolvent_sub_le {A : X → Set X} (hA : IsMAccretive A)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (x : X) :
    ‖resolvent A γ x - resolvent A lam x‖ ≤ |1 - γ / lam| * ‖resolvent A lam x - x‖ :=
  hA.norm_resolvent_sub_resolvent_le hlam hγ x

end ResolventLemmas

/-! ### 2. Iteration Definitions: VAMe, VAM, Subset-`C` VAM, and HPPA -/

section Iterations

section Ambient

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The viscosity approximation method with error terms (VAMe):
$x_0 = x$ and $x_{n+1} = \alpha_n f(x_n) + (1 - \alpha_n) J^A_{\lambda_n} x_n + e_n$. -/
noncomputable def vameIter (A : X → Set X) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X)
    (x : X) : ℕ → X
  | 0 => x
  | n + 1 =>
      αSeq n • f (vameIter A f αSeq lamSeq eSeq x n) +
        (1 - αSeq n) • resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n) + eSeq n

/-- Stepwise definitional equation for `vameIter`. -/
theorem vameIter_def (A : X → Set X) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X)
    (x : X) :
    ∀ n : ℕ,
      vameIter A f αSeq lamSeq eSeq x n =
        match n with
        | 0 => x
        | m + 1 =>
            αSeq m • f (vameIter A f αSeq lamSeq eSeq x m) +
              (1 - αSeq m) • resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x m) + eSeq m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial term of `vameIter`. -/
@[simp, grind =]
theorem vameIter_zero (A : X → Set X) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X)
    (x : X) :
    vameIter A f αSeq lamSeq eSeq x 0 = x :=
  rfl

/-- Successor step of `vameIter`. -/
@[simp, grind =]
theorem vameIter_succ (A : X → Set X) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X)
    (x : X) (n : ℕ) :
    vameIter A f αSeq lamSeq eSeq x (n + 1) =
      αSeq n • f (vameIter A f αSeq lamSeq eSeq x n) +
        (1 - αSeq n) • resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n) + eSeq n :=
  rfl

/-- The exact viscosity approximation method (VAM) without error terms:
$x_0 = x$ and $x_{n+1} = \alpha_n f(x_n) + (1 - \alpha_n) J^A_{\lambda_n} x_n$. -/
noncomputable def vamIter (A : X → Set X) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (x : X) : ℕ → X
  | 0 => x
  | n + 1 =>
      αSeq n • f (vamIter A f αSeq lamSeq x n) +
        (1 - αSeq n) • resolvent A (lamSeq n) (vamIter A f αSeq lamSeq x n)

/-- Stepwise definitional equation for `vamIter`. -/
theorem vamIter_def (A : X → Set X) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (x : X) :
    ∀ n : ℕ,
      vamIter A f αSeq lamSeq x n =
        match n with
        | 0 => x
        | m + 1 =>
            αSeq m • f (vamIter A f αSeq lamSeq x m) +
              (1 - αSeq m) • resolvent A (lamSeq m) (vamIter A f αSeq lamSeq x m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial term of `vamIter`. -/
@[simp, grind =]
theorem vamIter_zero (A : X → Set X) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (x : X) :
    vamIter A f αSeq lamSeq x 0 = x :=
  rfl

/-- Successor step of `vamIter`. -/
@[simp, grind =]
theorem vamIter_succ (A : X → Set X) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (x : X) (n : ℕ) :
    vamIter A f αSeq lamSeq x (n + 1) =
      αSeq n • f (vamIter A f αSeq lamSeq x n) +
        (1 - αSeq n) • resolvent A (lamSeq n) (vamIter A f αSeq lamSeq x n) :=
  rfl

/-- `vamIter` coincides with `vameIter` with zero error sequence. -/
theorem vamIter_eq_vameIter_zero (A : X → Set X) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (x : X) :
    vamIter A f αSeq lamSeq x = vameIter A f αSeq lamSeq 0 x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [vamIter_succ, vameIter_succ, ih, Pi.zero_apply, add_zero]

/-- The inexact Halpern-type proximal point algorithm (HPPA):
$x_0 = x$ and $x_{n+1} = \alpha_n u + (1 - \alpha_n) J^A_{\lambda_n} x_n + e_n$. -/
noncomputable def hppaIter (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X)
    (x : X) : ℕ → X
  | 0 => x
  | n + 1 =>
      αSeq n • u + (1 - αSeq n) • resolvent A (lamSeq n) (hppaIter A u αSeq lamSeq eSeq x n) +
        eSeq n

/-- Stepwise definitional equation for `hppaIter`. -/
theorem hppaIter_def (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X) (x : X) :
    ∀ n : ℕ,
      hppaIter A u αSeq lamSeq eSeq x n =
        match n with
        | 0 => x
        | m + 1 =>
            αSeq m • u +
              (1 - αSeq m) • resolvent A (lamSeq m) (hppaIter A u αSeq lamSeq eSeq x m) + eSeq m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial term of `hppaIter`. -/
@[simp, grind =]
theorem hppaIter_zero (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X) (x : X) :
    hppaIter A u αSeq lamSeq eSeq x 0 = x :=
  rfl

/-- Successor step of `hppaIter`. -/
@[simp, grind =]
theorem hppaIter_succ (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X) (x : X)
    (n : ℕ) :
    hppaIter A u αSeq lamSeq eSeq x (n + 1) =
      αSeq n • u + (1 - αSeq n) • resolvent A (lamSeq n) (hppaIter A u αSeq lamSeq eSeq x n) +
        eSeq n :=
  rfl

/-- `hppaIter` equals `vameIter` applied to the constant contraction `fun _ ↦ u`. -/
theorem hppaIter_eq_vameIter_const (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ)
    (eSeq : ℕ → X) (x : X) :
    hppaIter A u αSeq lamSeq eSeq x = vameIter A (fun _ ↦ u) αSeq lamSeq eSeq x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [hppaIter_succ, vameIter_succ, ih]

/-- The exact Halpern-type proximal point algorithm (HPPA) without errors:
$x_0 = x$ and $x_{n+1} = \alpha_n u + (1 - \alpha_n) J^A_{\lambda_n} x_n$. -/
noncomputable def exactHppaIter (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ) (x : X) : ℕ → X
  | 0 => x
  | n + 1 =>
      αSeq n • u + (1 - αSeq n) • resolvent A (lamSeq n) (exactHppaIter A u αSeq lamSeq x n)

/-- Stepwise definitional equation for `exactHppaIter`. -/
theorem exactHppaIter_def (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ) (x : X) :
    ∀ n : ℕ,
      exactHppaIter A u αSeq lamSeq x n =
        match n with
        | 0 => x
        | m + 1 =>
            αSeq m • u +
              (1 - αSeq m) • resolvent A (lamSeq m) (exactHppaIter A u αSeq lamSeq x m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial term of `exactHppaIter`. -/
@[simp, grind =]
theorem exactHppaIter_zero (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ) (x : X) :
    exactHppaIter A u αSeq lamSeq x 0 = x :=
  rfl

/-- Successor step of `exactHppaIter`. -/
@[simp, grind =]
theorem exactHppaIter_succ (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ) (x : X) (n : ℕ) :
    exactHppaIter A u αSeq lamSeq x (n + 1) =
      αSeq n • u + (1 - αSeq n) • resolvent A (lamSeq n) (exactHppaIter A u αSeq lamSeq x n) :=
  rfl

/-- `exactHppaIter` equals `vamIter` applied to the constant map `fun _ ↦ u`. -/
theorem exactHppaIter_eq_vamIter_const (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ) (x : X) :
    exactHppaIter A u αSeq lamSeq x = vamIter A (fun _ ↦ u) αSeq lamSeq x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [exactHppaIter_succ, vamIter_succ, ih]

/-- `exactHppaIter` equals `hppaIter` with zero error sequence. -/
theorem exactHppaIter_eq_hppaIter_zero (A : X → Set X) (u : X) (αSeq lamSeq : ℕ → ℝ) (x : X) :
    exactHppaIter A u αSeq lamSeq x = hppaIter A u αSeq lamSeq 0 x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [exactHppaIter_succ, hppaIter_succ, ih, Pi.zero_apply, add_zero]

end Ambient

section SubsetVAM

/-- Under $\overline{\mathrm{dom} A} \subseteq C$, every zero $z \in \mathrm{zer} A$ belongs to
$C$. -/
theorem zero_mem_of_mem_zeroSet {X : Type*} [Zero X] [TopologicalSpace X] {A : X → Set X}
    {C : Set X} (hdom : closure (effectiveDomain A) ⊆ C) {z : X} (hz : z ∈ zeroSet A) : z ∈ C :=
  hdom (subset_closure ⟨0, mem_zeroSet_iff.mp hz⟩)

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- Under $\overline{\mathrm{dom} A} \subseteq C \subseteq \mathrm{ran}(\mathrm{Id} + \gamma A)$,
the resolvent $J^A_\gamma y$ of every $y \in C$ belongs to $C$. -/
theorem resolvent_mem_of_subset {A : X → Set X} {C : Set X}
    (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {γ : ℝ} (hγ : 0 < γ) {y : X} (hy : y ∈ C) :
    resolvent A γ y ∈ C :=
  hdom (subset_closure (resolvent_mem_effectiveDomain_of_mem_operatorRange (hran hγ hy)))

/-- Convexity and domain-range preservation ensure one VAM step maps points of $C$ back into
$C$. -/
theorem vamSubsetStep_mem {A : X → Set X} {C : Set X} (hC_conv : Convex ℝ C)
    (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    (f : C → C) {t γ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ) (y : C) :
    t • (f y : X) + (1 - t) • resolvent A γ (y : X) ∈ C :=
  hC_conv (f y).2 (resolvent_mem_of_subset hdom hran hγ y.2) ht.1 (sub_nonneg.mpr ht.2)
    (add_sub_cancel t 1)

/-- The subset-$C$ VAM iteration $x_0 = x \in C$,
$x_{n+1} = \alpha_n f(x_n) + (1 - \alpha_n) J^A_{\lambda_n} x_n \in C$ for an accretive
operator $A$ satisfying $\overline{\mathrm{dom} A} \subseteq C \subseteq
\mathrm{ran}(\mathrm{Id} + \gamma A)$. -/
noncomputable def vamSubsetIter (A : X → Set X) (C : Set X) (hC_conv : Convex ℝ C)
    (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    (f : C → C) (αSeq lamSeq : ℕ → ℝ) (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) (x : C) : ℕ → C
  | 0 => x
  | n + 1 =>
      let prev := vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n
      ⟨αSeq n • (f prev : X) + (1 - αSeq n) • resolvent A (lamSeq n) (prev : X),
        vamSubsetStep_mem hC_conv hdom hran f (hαSeq n) (hlam n) prev⟩

/-- Initial subtype term of `vamSubsetIter`. -/
@[simp]
theorem vamSubsetIter_zero (A : X → Set X) (C : Set X) (hC_conv : Convex ℝ C)
    (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    (f : C → C) (αSeq lamSeq : ℕ → ℝ) (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) (x : C) :
    vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x 0 = x :=
  rfl

/-- Ambient value of `vamSubsetIter` at index `0`. -/
@[simp]
theorem coe_vamSubsetIter_zero (A : X → Set X) (C : Set X) (hC_conv : Convex ℝ C)
    (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    (f : C → C) (αSeq lamSeq : ℕ → ℝ) (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) (x : C) :
    (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x 0 : X) = x :=
  rfl

/-- Ambient recurrence step of `vamSubsetIter` at index `n + 1`. -/
@[simp]
theorem coe_vamSubsetIter_succ (A : X → Set X) (C : Set X) (hC_conv : Convex ℝ C)
    (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    (f : C → C) (αSeq lamSeq : ℕ → ℝ) (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) (x : C) (n : ℕ) :
    (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) =
      αSeq n • (f (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n) : X) +
        (1 - αSeq n) •
          resolvent A (lamSeq n)
            (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X) :=
  rfl

end SubsetVAM

end Iterations

/-! ### 3. Bound Sequence `K_{z,n}` (`vameBoundSeq`) -/

section BoundSeq

variable {X : Type*} [SeminormedAddCommGroup X]

/-- The inductive bound sequence $K_{z,n}$:
$K_{z,0} = \max\{\|x - z\|, \|f(z) - z\| / (1 - \alpha)\}$ and
$K_{z,n} = K_{z,0} + \sum_{i=0}^{n-1} \|e_i\|$. -/
noncomputable def vameBoundSeq (α : ℝ) (f : X → X) (eSeq : ℕ → X) (x z : X) (n : ℕ) : ℝ :=
  max ‖x - z‖ (‖f z - z‖ / (1 - α)) + ∑ i ∈ Finset.range n, ‖eSeq i‖

/-- Definitional unfolding of `vameBoundSeq`. -/
theorem vameBoundSeq_def (α : ℝ) (f : X → X) (eSeq : ℕ → X) (x z : X) (n : ℕ) :
    vameBoundSeq α f eSeq x z n =
      max ‖x - z‖ (‖f z - z‖ / (1 - α)) + ∑ i ∈ Finset.range n, ‖eSeq i‖ :=
  rfl

/-- Initial value `K_{z,0}` of `vameBoundSeq`. -/
@[simp, grind =]
theorem vameBoundSeq_zero (α : ℝ) (f : X → X) (eSeq : ℕ → X) (x z : X) :
    vameBoundSeq α f eSeq x z 0 = max ‖x - z‖ (‖f z - z‖ / (1 - α)) := by
  simp [vameBoundSeq]

/-- Recursive increment `K_{z,n+1} = K_{z,n} + ‖e_n‖`. -/
@[simp, grind =]
theorem vameBoundSeq_succ (α : ℝ) (f : X → X) (eSeq : ℕ → X) (x z : X) (n : ℕ) :
    vameBoundSeq α f eSeq x z (n + 1) = vameBoundSeq α f eSeq x z n + ‖eSeq n‖ := by
  simp only [vameBoundSeq, Finset.sum_range_succ, add_assoc]

/-- Monotonicity of `vameBoundSeq` in `n`. -/
theorem vameBoundSeq_mono (α : ℝ) (f : X → X) (eSeq : ℕ → X) (x z : X) :
    Monotone (vameBoundSeq α f eSeq x z) := fun _ _ hmn ↦ by
  simp only [vameBoundSeq]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    fun _ _ _ ↦ norm_nonneg _) _

/-- Nonnegativity of `vameBoundSeq` for all `α ∈ [0, 1)`. -/
theorem vameBoundSeq_nonneg (α : ℝ) (f : X → X) (eSeq : ℕ → X) (x z : X) (n : ℕ) :
    0 ≤ vameBoundSeq α f eSeq x z n :=
  add_nonneg ((norm_nonneg (x - z)).trans (le_max_left _ _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- When the error sequence vanishes identically, `vameBoundSeq` is constant and equals
`max ‖x - z‖ (‖f z - z‖ / (1 - α))`. -/
theorem vameBoundSeq_zero_error (α : ℝ) (f : X → X) (x z : X) (n : ℕ) :
    vameBoundSeq α f (0 : ℕ → X) x z n = max ‖x - z‖ (‖f z - z‖ / (1 - α)) := by
  simp [vameBoundSeq]

end BoundSeq

/-! ### 4. Inductive Iterate Bounds and Unconditional One-Step Estimates -/

section Lemma41

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Simultaneous inductive bound for VAMe iterates and contraction values: for every
$n \in \mathbb{N}$ and $z \in \mathrm{zer} A$, $\|x_n - z\| \le K_{z,n}$ and
$\|f(x_n) - z\| \le K_{z,n}$. -/
theorem norm_vameIter_and_apply_sub_zero_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A) :
    ∀ n : ℕ,
      ‖vameIter A f αSeq lamSeq eSeq x n - z‖ ≤ vameBoundSeq α f eSeq x z n ∧
        ‖f (vameIter A f αSeq lamSeq eSeq x n) - z‖ ≤ vameBoundSeq α f eSeq x z n := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hstep_f : ∀ K : ℝ, ‖f z - z‖ / (1 - α) ≤ K → ∀ y : X, ‖y - z‖ ≤ K → ‖f y - z‖ ≤ K := by
    intro K hK y hy
    have hf1 : ‖f y - z‖ ≤ ‖f y - f z‖ + ‖f z - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hf2 : ‖f y - f z‖ ≤ α * K := (hf y z).trans (mul_le_mul_of_nonneg_left hy hα.1)
    have hf3 : ‖f z - z‖ ≤ K * (1 - α) := (div_le_iff₀ h1α_pos).mp hK
    linarith
  intro n
  induction n with
  | zero =>
      have hx0 : ‖vameIter A f αSeq lamSeq eSeq x 0 - z‖ ≤ vameBoundSeq α f eSeq x z 0 := by
        simp [vameIter_zero, vameBoundSeq_zero]
      have hfz : ‖f z - z‖ / (1 - α) ≤ vameBoundSeq α f eSeq x z 0 := by simp [vameBoundSeq_zero]
      exact ⟨hx0, hstep_f _ hfz _ hx0⟩
  | succ n ih =>
      set xn := vameIter A f αSeq lamSeq eSeq x n
      set Jn := resolvent A (lamSeq n) xn
      have hJz : resolvent A (lamSeq n) z = z :=
        hA.isAccretive.resolvent_eq_self_of_mem_zeroSet (hlam n) hz
      have hJle : ‖Jn - z‖ ≤ ‖xn - z‖ := by
        simpa [Jn, hJz] using hA.norm_resolvent_sub_le (hlam n) xn z
      have hdecomp : vameIter A f αSeq lamSeq eSeq x (n + 1) - z =
          αSeq n • (f xn - z) + (1 - αSeq n) • (Jn - z) + eSeq n := by
        rw [vameIter_succ]; simp only [smul_sub, sub_smul, one_smul]; abel
      have hα0 : 0 ≤ αSeq n := (hαSeq n).1
      have h1α0 : 0 ≤ 1 - αSeq n := sub_nonneg.mpr (hαSeq n).2
      have hxn1 : ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - z‖ ≤
          vameBoundSeq α f eSeq x z (n + 1) := by
        have htri1 := norm_add_le (αSeq n • (f xn - z) + (1 - αSeq n) • (Jn - z)) (eSeq n)
        have htri2 := norm_add_le (αSeq n • (f xn - z)) ((1 - αSeq n) • (Jn - z))
        have hn1 : ‖αSeq n • (f xn - z)‖ = αSeq n * ‖f xn - z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hα0]
        have hn2 : ‖(1 - αSeq n) • (Jn - z)‖ = (1 - αSeq n) * ‖Jn - z‖ := by
          rw [norm_smul, Real.norm_of_nonneg h1α0]
        have hmul1 := mul_le_mul_of_nonneg_left ih.2 hα0
        have hmul2 := mul_le_mul_of_nonneg_left (hJle.trans ih.1) h1α0
        rw [hdecomp]
        rw [vameBoundSeq_succ]
        linarith
      have hfz : ‖f z - z‖ / (1 - α) ≤ vameBoundSeq α f eSeq x z (n + 1) :=
        (by simp [vameBoundSeq_zero] : ‖f z - z‖ / (1 - α) ≤ vameBoundSeq α f eSeq x z 0).trans
          (vameBoundSeq_mono α f eSeq x z (Nat.zero_le (n + 1)))
      exact ⟨hxn1, hstep_f _ hfz _ hxn1⟩

/-- Distance bound from the $n$-th VAMe iterate to a zero $z \in \mathrm{zer} A$:
$\|x_n - z\| \le K_{z,n}$. -/
theorem norm_vameIter_sub_zero_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x n - z‖ ≤ vameBoundSeq α f eSeq x z n :=
  (norm_vameIter_and_apply_sub_zero_le hA hα hf hαSeq hlam eSeq x hz n).1

/-- Distance bound from $f(x_n)$ to a zero $z \in \mathrm{zer} A$:
$\|f(x_n) - z\| \le K_{z,n}$. -/
theorem norm_apply_vameIter_sub_zero_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (n : ℕ) :
    ‖f (vameIter A f αSeq lamSeq eSeq x n) - z‖ ≤ vameBoundSeq α f eSeq x z n :=
  (norm_vameIter_and_apply_sub_zero_le hA hα hf hαSeq hlam eSeq x hz n).2

/-- Consecutive VAMe iterate step bound: $\|x_{n+1} - x_n\| \le 2 K_{z,n+1}$. -/
theorem norm_vameIter_succ_sub_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ ≤
      2 * vameBoundSeq α f eSeq x z (n + 1) := by
  have h1 := norm_vameIter_sub_zero_le hA hα hf hαSeq hlam eSeq x hz (n + 1)
  have h0 := (norm_vameIter_sub_zero_le hA hα hf hαSeq hlam eSeq x hz n).trans
    (vameBoundSeq_mono α f eSeq x z (Nat.le_succ n))
  have htri : ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ ≤
      ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - z‖ +
        ‖vameIter A f αSeq lamSeq eSeq x n - z‖ := by
    rw [norm_sub_rev (vameIter A f αSeq lamSeq eSeq x n) z]
    exact norm_sub_le_norm_sub_add_norm_sub _ z _
  linarith

/-- Distance bound from $J^A_{\lambda_m} x_n$ to a zero $z \in \mathrm{zer} A$:
$\|J^A_{\lambda_m} x_n - z\| \le K_{z,n}$ for all $m, n \in \mathbb{N}$. -/
theorem norm_resolvent_vameIter_sub_zero_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (m n : ℕ) :
    ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) - z‖ ≤
      vameBoundSeq α f eSeq x z n := by
  have hJz : resolvent A (lamSeq m) z = z :=
    hA.isAccretive.resolvent_eq_self_of_mem_zeroSet (hlam m) hz
  calc
    ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) - z‖
        = ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
            resolvent A (lamSeq m) z‖ := by rw [hJz]
    _ ≤ ‖vameIter A f αSeq lamSeq eSeq x n - z‖ := hA.norm_resolvent_sub_le (hlam m) _ z
    _ ≤ vameBoundSeq α f eSeq x z n := norm_vameIter_sub_zero_le hA hα hf hαSeq hlam eSeq x hz n

/-- Resolvent displacement bound along VAMe iterates:
$\|J^A_{\lambda_m} x_n - x_n\| \le 2 K_{z,n}$. -/
theorem norm_resolvent_vameIter_sub_self_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (m n : ℕ) :
    ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
        vameIter A f αSeq lamSeq eSeq x n‖ ≤
      2 * vameBoundSeq α f eSeq x z n := by
  have htri : ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
      vameIter A f αSeq lamSeq eSeq x n‖ ≤
      ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) - z‖ +
        ‖vameIter A f αSeq lamSeq eSeq x n - z‖ := by
    rw [norm_sub_rev (vameIter A f αSeq lamSeq eSeq x n) z]
    exact norm_sub_le_norm_sub_add_norm_sub _ z _
  linarith [norm_resolvent_vameIter_sub_zero_le hA hα hf hαSeq hlam eSeq x hz m n,
    norm_vameIter_sub_zero_le hA hα hf hαSeq hlam eSeq x hz n]

/-- Resolvent-to-contraction bound along VAMe iterates:
$\|J^A_{\lambda_m} x_n - f(x_n)\| \le 2 K_{z,n}$. -/
theorem norm_resolvent_vameIter_sub_apply_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (m n : ℕ) :
    ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
        f (vameIter A f αSeq lamSeq eSeq x n)‖ ≤
      2 * vameBoundSeq α f eSeq x z n := by
  have htri : ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
      f (vameIter A f αSeq lamSeq eSeq x n)‖ ≤
      ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) - z‖ +
        ‖f (vameIter A f αSeq lamSeq eSeq x n) - z‖ := by
    rw [norm_sub_rev (f (vameIter A f αSeq lamSeq eSeq x n)) z]
    exact norm_sub_le_norm_sub_add_norm_sub _ z _
  linarith [norm_resolvent_vameIter_sub_zero_le hA hα hf hαSeq hlam eSeq x hz m n,
    norm_apply_vameIter_sub_zero_le hA hα hf hαSeq hlam eSeq x hz n]

/-- Combined resolvent displacement and resolvent-to-contraction bounds:
$\|J^A_{\lambda_m} x_n - x_n\| \le 2 K_{z,n}$ and
$\|J^A_{\lambda_m} x_n - f(x_n)\| \le 2 K_{z,n}$. -/
theorem norm_resolvent_vameIter_sub_self_and_apply_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (m n : ℕ) :
    ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
          vameIter A f αSeq lamSeq eSeq x n‖ ≤ 2 * vameBoundSeq α f eSeq x z n ∧
      ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
          f (vameIter A f αSeq lamSeq eSeq x n)‖ ≤ 2 * vameBoundSeq α f eSeq x z n :=
  ⟨norm_resolvent_vameIter_sub_self_le hA hα hf hαSeq hlam eSeq x hz m n,
    norm_resolvent_vameIter_sub_apply_le hA hα hf hαSeq hlam eSeq x hz m n⟩

/-- Unconditional one-step estimate (without any summability hypothesis on `(e_n)`):
$(1 - \alpha)\alpha_n \|x_n - z\| \le \|x_{n+1} - x_n\| + \alpha_n \|f(z) - z\| + \|e_n\|$. -/
theorem one_sub_mul_alpha_mul_norm_vameIter_sub_zero_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (n : ℕ) :
    (1 - α) * αSeq n * ‖vameIter A f αSeq lamSeq eSeq x n - z‖ ≤
      ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
        αSeq n * ‖f z - z‖ + ‖eSeq n‖ := by
  set xn := vameIter A f αSeq lamSeq eSeq x n
  set Jn := resolvent A (lamSeq n) xn
  have hJz : resolvent A (lamSeq n) z = z :=
    hA.isAccretive.resolvent_eq_self_of_mem_zeroSet (hlam n) hz
  have hJle : ‖Jn - z‖ ≤ ‖xn - z‖ := by
    simpa [Jn, hJz] using hA.norm_resolvent_sub_le (hlam n) xn z
  have hdecomp : vameIter A f αSeq lamSeq eSeq x (n + 1) - z =
      αSeq n • (f xn - z) + (1 - αSeq n) • (Jn - z) + eSeq n := by
    rw [vameIter_succ]; simp only [smul_sub, sub_smul, one_smul]; abel
  have hαn0 : 0 ≤ αSeq n := (hαSeq n).1
  have h1αn0 : 0 ≤ 1 - αSeq n := sub_nonneg.mpr (hαSeq n).2
  have hfxz : ‖f xn - z‖ ≤ α * ‖xn - z‖ + ‖f z - z‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (f xn) (f z) z, hf xn z]
  have htri1 := norm_add_le (αSeq n • (f xn - z) + (1 - αSeq n) • (Jn - z)) (eSeq n)
  have htri2 := norm_add_le (αSeq n • (f xn - z)) ((1 - αSeq n) • (Jn - z))
  have hn1 : ‖αSeq n • (f xn - z)‖ = αSeq n * ‖f xn - z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hαn0]
  have hn2 : ‖(1 - αSeq n) • (Jn - z)‖ = (1 - αSeq n) * ‖Jn - z‖ := by
    rw [norm_smul, Real.norm_of_nonneg h1αn0]
  have hmul1 := mul_le_mul_of_nonneg_left hfxz hαn0
  have hmul2 := mul_le_mul_of_nonneg_left hJle h1αn0
  have htri3 : ‖xn - z‖ ≤ ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - xn‖ +
      ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - z‖ := by
    rw [norm_sub_rev (vameIter A f αSeq lamSeq eSeq x (n + 1)) xn]
    exact norm_sub_le_norm_sub_add_norm_sub xn _ z
  rw [← hdecomp] at htri1
  linarith

/-- Unconditional one-step resolvent-to-next-iterate bound (holding without summable error norms):
$\|J^A_{\lambda_n} x_n - x_{n+1}\| \le \alpha_n \|J^A_{\lambda_n} x_n - f(x_n)\| + \|e_n\|$. -/
theorem norm_resolvent_vameIter_sub_succ_le (A : X → Set X) (f : X → X)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1) (eSeq : ℕ → X) (x : X)
    (n : ℕ) :
    ‖resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n) -
        vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
      αSeq n * ‖resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n) -
        f (vameIter A f αSeq lamSeq eSeq x n)‖ + ‖eSeq n‖ := by
  set xn := vameIter A f αSeq lamSeq eSeq x n
  set Jn := resolvent A (lamSeq n) xn
  have heq : Jn - vameIter A f αSeq lamSeq eSeq x (n + 1) = αSeq n • (Jn - f xn) + (-eSeq n) := by
    rw [vameIter_succ]; simp only [smul_sub, sub_smul, one_smul]; abel
  calc
    ‖Jn - vameIter A f αSeq lamSeq eSeq x (n + 1)‖
        = ‖αSeq n • (Jn - f xn) + (-eSeq n)‖ := by rw [heq]
    _ ≤ ‖αSeq n • (Jn - f xn)‖ + ‖-eSeq n‖ := norm_add_le _ _
    _ = αSeq n * ‖Jn - f xn‖ + ‖eSeq n‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hαSeq n).1, norm_neg]

end Lemma41

/-! ### 5. Two-Step Perturbation Bounds and Residual Terms `M_{z,n}`, `M^*_{z,n}` -/

section Proposition42

section Residuals

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Two-step residual $M_{z,n} = 2 K_{z,n} (|\alpha_{n+1} - \alpha_n| +
(1 - \alpha_{n+1}) |1 - \lambda_{n+1} / \lambda_n|)$. -/
noncomputable def vameStepResidual (α : ℝ) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X)
    (x z : X) (n : ℕ) : ℝ :=
  2 * vameBoundSeq α f eSeq x z n *
    (|αSeq (n + 1) - αSeq n| + (1 - αSeq (n + 1)) * |1 - lamSeq (n + 1) / lamSeq n|)

/-- Definitional unfolding of `vameStepResidual`. -/
theorem vameStepResidual_def (α : ℝ) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X)
    (x z : X) (n : ℕ) :
    vameStepResidual α f αSeq lamSeq eSeq x z n =
      2 * vameBoundSeq α f eSeq x z n *
        (|αSeq (n + 1) - αSeq n| + (1 - αSeq (n + 1)) * |1 - lamSeq (n + 1) / lamSeq n|) :=
  rfl

@[simp, grind =]
theorem vameStepResidual_apply (α : ℝ) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X)
    (x z : X) (n : ℕ) :
    vameStepResidual α f αSeq lamSeq eSeq x z n =
      2 * vameBoundSeq α f eSeq x z n *
        (|αSeq (n + 1) - αSeq n| + (1 - αSeq (n + 1)) * |1 - lamSeq (n + 1) / lamSeq n|) :=
  rfl

/-- Dual two-step residual $M^*_{z,n} = 2 K_{z,n} (|\alpha_{n+1} - \alpha_n| +
(1 - \alpha_{n+1}) |1 - \lambda_n / \lambda_{n+1}|)$. -/
noncomputable def vameStepResidualStar (α : ℝ) (f : X → X) (αSeq lamSeq : ℕ → ℝ)
    (eSeq : ℕ → X) (x z : X) (n : ℕ) : ℝ :=
  2 * vameBoundSeq α f eSeq x z n *
    (|αSeq (n + 1) - αSeq n| + (1 - αSeq (n + 1)) * |1 - lamSeq n / lamSeq (n + 1)|)

/-- Definitional unfolding of `vameStepResidualStar`. -/
theorem vameStepResidualStar_def (α : ℝ) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X)
    (x z : X) (n : ℕ) :
    vameStepResidualStar α f αSeq lamSeq eSeq x z n =
      2 * vameBoundSeq α f eSeq x z n *
        (|αSeq (n + 1) - αSeq n| + (1 - αSeq (n + 1)) * |1 - lamSeq n / lamSeq (n + 1)|) :=
  rfl

@[simp, grind =]
theorem vameStepResidualStar_apply (α : ℝ) (f : X → X) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → X)
    (x z : X) (n : ℕ) :
    vameStepResidualStar α f αSeq lamSeq eSeq x z n =
      2 * vameBoundSeq α f eSeq x z n *
        (|αSeq (n + 1) - αSeq n| + (1 - αSeq (n + 1)) * |1 - lamSeq n / lamSeq (n + 1)|) :=
  rfl

end Residuals

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Consecutive-stepsize resolvent perturbation bound along VAMe iterates:
$\|J^A_{\lambda_{n+1}} x_n - J^A_{\lambda_n} x_n\| \le
2 K_{z,n} |1 - \lambda_{n+1} / \lambda_n|$. -/
theorem norm_resolvent_succ_sub_resolvent_vameIter_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (n : ℕ) :
    ‖resolvent A (lamSeq (n + 1)) (vameIter A f αSeq lamSeq eSeq x n) -
        resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n)‖ ≤
      2 * vameBoundSeq α f eSeq x z n * |1 - lamSeq (n + 1) / lamSeq n| := by
  have h1 := hA.norm_resolvent_sub_resolvent_le (hlam n) (hlam (n + 1))
    (vameIter A f αSeq lamSeq eSeq x n)
  have h2 := norm_resolvent_vameIter_sub_self_le hA hα hf hαSeq hlam eSeq x hz n n
  calc
    ‖resolvent A (lamSeq (n + 1)) (vameIter A f αSeq lamSeq eSeq x n) -
        resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n)‖
        ≤ |1 - lamSeq (n + 1) / lamSeq n| *
            ‖resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n) -
              vameIter A f αSeq lamSeq eSeq x n‖ := h1
    _ ≤ |1 - lamSeq (n + 1) / lamSeq n| * (2 * vameBoundSeq α f eSeq x z n) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = 2 * vameBoundSeq α f eSeq x z n * |1 - lamSeq (n + 1) / lamSeq n| := mul_comm _ _

/-- Dual consecutive-stepsize resolvent perturbation bound along VAMe iterates:
$\|J^A_{\lambda_{n+1}} x_n - J^A_{\lambda_n} x_n\| \le
2 K_{z,n} |1 - \lambda_n / \lambda_{n+1}|$. -/
theorem norm_resolvent_succ_sub_resolvent_vameIter_star_le {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (n : ℕ) :
    ‖resolvent A (lamSeq (n + 1)) (vameIter A f αSeq lamSeq eSeq x n) -
        resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n)‖ ≤
      2 * vameBoundSeq α f eSeq x z n * |1 - lamSeq n / lamSeq (n + 1)| := by
  have h1 := hA.norm_resolvent_sub_resolvent_le (hlam (n + 1)) (hlam n)
    (vameIter A f αSeq lamSeq eSeq x n)
  rw [norm_sub_rev] at h1
  have h2 := norm_resolvent_vameIter_sub_self_le hA hα hf hαSeq hlam eSeq x hz (n + 1) n
  calc
    ‖resolvent A (lamSeq (n + 1)) (vameIter A f αSeq lamSeq eSeq x n) -
        resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n)‖
        ≤ |1 - lamSeq n / lamSeq (n + 1)| *
            ‖resolvent A (lamSeq (n + 1)) (vameIter A f αSeq lamSeq eSeq x n) -
              vameIter A f αSeq lamSeq eSeq x n‖ := h1
    _ ≤ |1 - lamSeq n / lamSeq (n + 1)| * (2 * vameBoundSeq α f eSeq x z n) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = 2 * vameBoundSeq α f eSeq x z n * |1 - lamSeq n / lamSeq (n + 1)| := mul_comm _ _

private lemma norm_vameIter_add_two_sub_add_one_core {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
        (1 - αSeq (n + 1)) *
          ‖resolvent A (lamSeq (n + 1)) (vameIter A f αSeq lamSeq eSeq x n) -
            resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n)‖ +
        2 * vameBoundSeq α f eSeq x z n * |αSeq (n + 1) - αSeq n| + ‖eSeq (n + 1) - eSeq n‖ := by
  set xn := vameIter A f αSeq lamSeq eSeq x n
  set xn1 := vameIter A f αSeq lamSeq eSeq x (n + 1)
  set Jn := resolvent A (lamSeq n) xn
  set Jn1 := resolvent A (lamSeq (n + 1)) xn1
  set J10 := resolvent A (lamSeq (n + 1)) xn
  have hdecomp : vameIter A f αSeq lamSeq eSeq x (n + 2) - xn1 =
      αSeq (n + 1) • (f xn1 - f xn) + (1 - αSeq (n + 1)) • (Jn1 - Jn) +
        (αSeq (n + 1) - αSeq n) • (f xn - Jn) + (eSeq (n + 1) - eSeq n) := by
    have hsucc : vameIter A f αSeq lamSeq eSeq x (n + 2) =
        αSeq (n + 1) • f xn1 + (1 - αSeq (n + 1)) • Jn1 + eSeq (n + 1) := by
      change vameIter A f αSeq lamSeq eSeq x ((n + 1) + 1) = _; rw [vameIter_succ]
    have hpred : xn1 = αSeq n • f xn + (1 - αSeq n) • Jn + eSeq n := vameIter_succ _ _ _ _ _ _ _
    rw [hsucc, hpred]; simp only [smul_sub, sub_smul, one_smul]; abel
  have hα10 : 0 ≤ αSeq (n + 1) := (hαSeq (n + 1)).1
  have h1α10 : 0 ≤ 1 - αSeq (n + 1) := sub_nonneg.mpr (hαSeq (n + 1)).2
  have hJtri : ‖Jn1 - Jn‖ ≤ ‖xn1 - xn‖ + ‖J10 - Jn‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub Jn1 J10 Jn,
      hA.norm_resolvent_sub_le (hlam (n + 1)) xn1 xn]
  have hfJn : ‖f xn - Jn‖ ≤ 2 * vameBoundSeq α f eSeq x z n := by
    rw [norm_sub_rev]
    exact norm_resolvent_vameIter_sub_apply_le hA hα hf hαSeq hlam eSeq x hz n n
  have htri : ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - xn1‖ ≤
      ‖αSeq (n + 1) • (f xn1 - f xn)‖ + ‖(1 - αSeq (n + 1)) • (Jn1 - Jn)‖ +
        ‖(αSeq (n + 1) - αSeq n) • (f xn - Jn)‖ + ‖eSeq (n + 1) - eSeq n‖ := by
    rw [hdecomp]
    linarith [norm_add_le (αSeq (n + 1) • (f xn1 - f xn) + (1 - αSeq (n + 1)) • (Jn1 - Jn) +
        (αSeq (n + 1) - αSeq n) • (f xn - Jn)) (eSeq (n + 1) - eSeq n),
      norm_add_le (αSeq (n + 1) • (f xn1 - f xn) + (1 - αSeq (n + 1)) • (Jn1 - Jn))
        ((αSeq (n + 1) - αSeq n) • (f xn - Jn)),
      norm_add_le (αSeq (n + 1) • (f xn1 - f xn)) ((1 - αSeq (n + 1)) • (Jn1 - Jn))]
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hα10, Real.norm_of_nonneg h1α10,
    Real.norm_eq_abs] at htri
  linarith [mul_le_mul_of_nonneg_left (hf xn1 xn) hα10,
    mul_le_mul_of_nonneg_left hJtri h1α10,
    mul_le_mul_of_nonneg_left hfJn (abs_nonneg (αSeq (n + 1) - αSeq n))]

/-- Two-step contraction inequality for VAMe iterates with residual $M_{z,n}$:
$\|x_{n+2} - x_{n+1}\| \le (1 - (1 - \alpha)\alpha_{n+1})\|x_{n+1} - x_n\| +
M_{z,n} + \|e_{n+1} - e_n\|$. -/
theorem norm_vameIter_add_two_sub_add_one_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
        vameStepResidual α f αSeq lamSeq eSeq x z n + ‖eSeq (n + 1) - eSeq n‖ := by
  have hcore := norm_vameIter_add_two_sub_add_one_core hA hα hf hαSeq hlam eSeq x hz n
  have hJ := norm_resolvent_succ_sub_resolvent_vameIter_le hA hα hf hαSeq hlam eSeq x hz n
  have hJmul := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr (hαSeq (n + 1)).2)
  rw [vameStepResidual_apply]
  linarith

/-- Dual two-step contraction inequality for VAMe iterates with residual $M^*_{z,n}$:
$\|x_{n+2} - x_{n+1}\| \le (1 - (1 - \alpha)\alpha_{n+1})\|x_{n+1} - x_n\| +
M^*_{z,n} + \|e_{n+1} - e_n\|$. -/
theorem norm_vameIter_add_two_sub_add_one_star_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
        vameStepResidualStar α f αSeq lamSeq eSeq x z n + ‖eSeq (n + 1) - eSeq n‖ := by
  have hcore := norm_vameIter_add_two_sub_add_one_core hA hα hf hαSeq hlam eSeq x hz n
  have hJ := norm_resolvent_succ_sub_resolvent_vameIter_star_le hA hα hf hαSeq hlam eSeq x hz n
  have hJmul := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr (hαSeq (n + 1)).2)
  rw [vameStepResidualStar_apply]
  linarith

end Proposition42

/-! ### 6. Uniform-`K` Bounds and Summable-Error Specializations -/

section UniformAndH3Error

section UniformK

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform-$K$ iterate and contraction bounds $\|x_n - z\| \le K$ and $\|f(x_n) - z\| \le K$
whenever `∀ n, vameBoundSeq α f eSeq x z n ≤ K`. -/
theorem norm_vameIter_and_apply_sub_zero_le_of_vameBoundSeq_le {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : ∀ n, vameBoundSeq α f eSeq x z n ≤ K) (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x n - z‖ ≤ K ∧
      ‖f (vameIter A f αSeq lamSeq eSeq x n) - z‖ ≤ K :=
  let h := norm_vameIter_and_apply_sub_zero_le hA hα hf hαSeq hlam eSeq x hz n
  ⟨h.1.trans (hK n), h.2.trans (hK n)⟩

/-- Uniform-$K$ consecutive iterate bound $\|x_{n+1} - x_n\| \le 2 K$. -/
theorem norm_vameIter_succ_sub_le_of_vameBoundSeq_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : ∀ n, vameBoundSeq α f eSeq x z n ≤ K) (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ ≤ 2 * K :=
  (norm_vameIter_succ_sub_le hA hα hf hαSeq hlam eSeq x hz n).trans
    (mul_le_mul_of_nonneg_left (hK (n + 1)) (by norm_num))

/-- Uniform-$K$ resolvent-to-zero bound $\|J^A_{\lambda_m} x_n - z\| \le K$. -/
theorem norm_resolvent_vameIter_sub_zero_le_of_vameBoundSeq_le {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : ∀ n, vameBoundSeq α f eSeq x z n ≤ K) (m n : ℕ) :
    ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) - z‖ ≤ K :=
  (norm_resolvent_vameIter_sub_zero_le hA hα hf hαSeq hlam eSeq x hz m n).trans (hK n)

/-- Uniform-$K$ bounds $\|J^A_{\lambda_m} x_n - x_n\| \le 2 K$ and
$\|J^A_{\lambda_m} x_n - f(x_n)\| \le 2 K$. -/
theorem norm_resolvent_vameIter_sub_self_and_apply_le_of_vameBoundSeq_le {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : ∀ n, vameBoundSeq α f eSeq x z n ≤ K) (m n : ℕ) :
    ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
          vameIter A f αSeq lamSeq eSeq x n‖ ≤ 2 * K ∧
      ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
          f (vameIter A f αSeq lamSeq eSeq x n)‖ ≤ 2 * K :=
  let h := norm_resolvent_vameIter_sub_self_and_apply_le hA hα hf hαSeq hlam eSeq x hz m n
  ⟨h.1.trans (mul_le_mul_of_nonneg_left (hK n) (by norm_num)),
    h.2.trans (mul_le_mul_of_nonneg_left (hK n) (by norm_num))⟩

/-- Uniform-$K$ two-step contraction inequality with stepsize ratio $\lambda_{n+1}/\lambda_n$. -/
theorem norm_vameIter_add_two_sub_add_one_le_of_vameBoundSeq_le {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : ∀ n, vameBoundSeq α f eSeq x z n ≤ K) (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
        2 * K * (|αSeq (n + 1) - αSeq n| +
          (1 - αSeq (n + 1)) * |1 - lamSeq (n + 1) / lamSeq n|) +
        ‖eSeq (n + 1) - eSeq n‖ := by
  have hmain := norm_vameIter_add_two_sub_add_one_le hA hα hf hαSeq hlam eSeq x hz n
  have hnonneg :
      0 ≤ |αSeq (n + 1) - αSeq n| + (1 - αSeq (n + 1)) * |1 - lamSeq (n + 1) / lamSeq n| :=
    add_nonneg (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr (hαSeq (n + 1)).2) (abs_nonneg _))
  have hM := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hK n) (by norm_num : (0 : ℝ) ≤ 2)) hnonneg
  rw [vameStepResidual_apply] at hmain
  linarith

/-- Simplified uniform-$K$ two-step inequality using $1 - \alpha_{n+1} \le 1$. -/
theorem norm_vameIter_add_two_sub_add_one_le_of_vameBoundSeq_le_simple {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : ∀ n, vameBoundSeq α f eSeq x z n ≤ K) (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
        (2 * K * (|αSeq (n + 1) - αSeq n| + |1 - lamSeq (n + 1) / lamSeq n|) +
          ‖eSeq (n + 1) - eSeq n‖) := by
  have h := norm_vameIter_add_two_sub_add_one_le_of_vameBoundSeq_le hA hα hf hαSeq hlam eSeq x hz
    hK n
  have hK0 : 0 ≤ K := (vameBoundSeq_nonneg α f eSeq x z 0).trans (hK 0)
  have h1α : (1 - αSeq (n + 1)) * |1 - lamSeq (n + 1) / lamSeq n| ≤
      |1 - lamSeq (n + 1) / lamSeq n| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (by linarith [(hαSeq (n + 1)).1] : 1 - αSeq (n + 1) ≤ 1) (abs_nonneg _)
  have hM := mul_le_mul_of_nonneg_left (add_le_add_right h1α |αSeq (n + 1) - αSeq n|)
    (by linarith : 0 ≤ 2 * K)
  linarith

/-- Uniform-$K$ dual two-step contraction inequality with ratio $\lambda_n/\lambda_{n+1}$. -/
theorem norm_vameIter_add_two_sub_add_one_star_le_of_vameBoundSeq_le {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : ∀ n, vameBoundSeq α f eSeq x z n ≤ K) (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
        2 * K * (|αSeq (n + 1) - αSeq n| +
          (1 - αSeq (n + 1)) * |1 - lamSeq n / lamSeq (n + 1)|) +
        ‖eSeq (n + 1) - eSeq n‖ := by
  have hmain := norm_vameIter_add_two_sub_add_one_star_le hA hα hf hαSeq hlam eSeq x hz n
  have hnonneg :
      0 ≤ |αSeq (n + 1) - αSeq n| + (1 - αSeq (n + 1)) * |1 - lamSeq n / lamSeq (n + 1)| :=
    add_nonneg (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr (hαSeq (n + 1)).2) (abs_nonneg _))
  have hM := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hK n) (by norm_num : (0 : ℝ) ≤ 2)) hnonneg
  rw [vameStepResidualStar_apply] at hmain
  linarith

/-- Simplified uniform-$K$ dual two-step inequality using $1 - \alpha_{n+1} \le 1$. -/
theorem norm_vameIter_add_two_sub_add_one_star_le_of_vameBoundSeq_le_simple {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (eSeq : ℕ → X) (x : X) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : ∀ n, vameBoundSeq α f eSeq x z n ≤ K) (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
        (2 * K * (|αSeq (n + 1) - αSeq n| + |1 - lamSeq n / lamSeq (n + 1)|) +
          ‖eSeq (n + 1) - eSeq n‖) := by
  have h := norm_vameIter_add_two_sub_add_one_star_le_of_vameBoundSeq_le hA hα hf hαSeq hlam
    eSeq x hz hK n
  have hK0 : 0 ≤ K := (vameBoundSeq_nonneg α f eSeq x z 0).trans (hK 0)
  have h1α : (1 - αSeq (n + 1)) * |1 - lamSeq n / lamSeq (n + 1)| ≤
      |1 - lamSeq n / lamSeq (n + 1)| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (by linarith [(hαSeq (n + 1)).1] : 1 - αSeq (n + 1) ≤ 1) (abs_nonneg _)
  have hM := mul_le_mul_of_nonneg_left (add_le_add_right h1α |αSeq (n + 1) - αSeq n|)
    (by linarith : 0 ≤ 2 * K)
  linarith

end UniformK

section Lemma43Seminormed

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Under `IsH3Error eSeq E` and `max ‖x - z‖ (‖f z - z‖ / (1 - α)) + E ≤ Kz`, every bound term
satisfies `vameBoundSeq α f eSeq x z n ≤ (Kz : ℝ)`. -/
theorem vameBoundSeq_le_of_isH3Error {α : ℝ} {f : X → X} {eSeq : ℕ → X} {E Kz : ℕ}
    (hE : IsH3Error eSeq E) {x z : X}
    (hKz_ge : max ‖x - z‖ (‖f z - z‖ / (1 - α)) + (E : ℝ) ≤ (Kz : ℝ)) (n : ℕ) :
    vameBoundSeq α f eSeq x z n ≤ (Kz : ℝ) := by
  rw [vameBoundSeq_def]
  have hsum : ∑ i ∈ Finset.range n, ‖eSeq i‖ ≤ (E : ℝ) :=
    (isH3Error_iff_sum_range_le.mp hE).2 n
  linarith

/-- Under `IsH1Error eSeq θ₁` and `max ‖x - z‖ (‖f z - z‖ / (1 - α)) + ⌈∑_{i=0}^{θ₁ 0} ‖e_i‖⌉ +
1 ≤ Kz`, every bound term satisfies `vameBoundSeq α f eSeq x z n ≤ (Kz : ℝ)`. -/
theorem vameBoundSeq_le_of_isH1Error {α : ℝ} {f : X → X} {eSeq : ℕ → X} {θ₁ : ℕ → ℕ}
    (hθ₁ : IsH1Error eSeq θ₁) {Kz : ℕ} {x z : X}
    (hKz_ge :
      max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
          (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ))
    (n : ℕ) :
    vameBoundSeq α f eSeq x z n ≤ (Kz : ℝ) := by
  refine vameBoundSeq_le_of_isH3Error hθ₁.isH3Error ?_ n
  rw [Nat.cast_add, Nat.cast_one]
  linarith

end Lemma43Seminormed

section Lemma43NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Iterate and contraction bounds `‖x_n - z‖ ≤ Kz` and `‖f(x_n) - z‖ ≤ Kz` under `IsH3Error`. -/
theorem norm_vameIter_and_apply_sub_zero_le_of_isH3Error {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) {eSeq : ℕ → X} {E Kz : ℕ} (hE : IsH3Error eSeq E)
    (x : X) {z : X} (hz : z ∈ zeroSet A)
    (hKz_ge : max ‖x - z‖ (‖f z - z‖ / (1 - α)) + (E : ℝ) ≤ (Kz : ℝ)) (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x n - z‖ ≤ (Kz : ℝ) ∧
      ‖f (vameIter A f αSeq lamSeq eSeq x n) - z‖ ≤ (Kz : ℝ) :=
  norm_vameIter_and_apply_sub_zero_le_of_vameBoundSeq_le hA hα hf hαSeq hlam eSeq x hz
    (vameBoundSeq_le_of_isH3Error hE hKz_ge) n

/-- Consecutive iterate bound `‖x_{n+1} - x_n‖ ≤ 2 Kz` under `IsH3Error`. -/
theorem norm_vameIter_succ_sub_le_of_isH3Error {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) {eSeq : ℕ → X} {E Kz : ℕ} (hE : IsH3Error eSeq E)
    (x : X) {z : X} (hz : z ∈ zeroSet A)
    (hKz_ge : max ‖x - z‖ (‖f z - z‖ / (1 - α)) + (E : ℝ) ≤ (Kz : ℝ)) (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ ≤
      2 * (Kz : ℝ) :=
  norm_vameIter_succ_sub_le_of_vameBoundSeq_le hA hα hf hαSeq hlam eSeq x hz
    (vameBoundSeq_le_of_isH3Error hE hKz_ge) n

/-- Resolvent-to-zero bound `‖J^A_{\lambda_m} x_n - z‖ ≤ Kz` under `IsH3Error`. -/
theorem norm_resolvent_vameIter_sub_zero_le_of_isH3Error {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) {eSeq : ℕ → X} {E Kz : ℕ} (hE : IsH3Error eSeq E)
    (x : X) {z : X} (hz : z ∈ zeroSet A)
    (hKz_ge : max ‖x - z‖ (‖f z - z‖ / (1 - α)) + (E : ℝ) ≤ (Kz : ℝ)) (m n : ℕ) :
    ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) - z‖ ≤ (Kz : ℝ) :=
  norm_resolvent_vameIter_sub_zero_le_of_vameBoundSeq_le hA hα hf hαSeq hlam eSeq x hz
    (vameBoundSeq_le_of_isH3Error hE hKz_ge) m n

/-- Resolvent displacement bounds `‖J^A_{\lambda_m} x_n - x_n‖ ≤ 2 Kz` and
`‖J^A_{\lambda_m} x_n - f(x_n)‖ ≤ 2 Kz` under `IsH3Error`. -/
theorem norm_resolvent_vameIter_sub_self_and_apply_le_of_isH3Error {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) {eSeq : ℕ → X} {E Kz : ℕ} (hE : IsH3Error eSeq E)
    (x : X) {z : X} (hz : z ∈ zeroSet A)
    (hKz_ge : max ‖x - z‖ (‖f z - z‖ / (1 - α)) + (E : ℝ) ≤ (Kz : ℝ)) (m n : ℕ) :
    ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
          vameIter A f αSeq lamSeq eSeq x n‖ ≤ 2 * (Kz : ℝ) ∧
      ‖resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n) -
          f (vameIter A f αSeq lamSeq eSeq x n)‖ ≤ 2 * (Kz : ℝ) :=
  norm_resolvent_vameIter_sub_self_and_apply_le_of_vameBoundSeq_le hA hα hf hαSeq hlam eSeq x hz
    (vameBoundSeq_le_of_isH3Error hE hKz_ge) m n

/-- Two-step contraction inequality with ratio $\lambda_{n+1}/\lambda_n$ under `IsH3Error`. -/
theorem norm_vameIter_add_two_sub_add_one_le_of_isH3Error {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) {eSeq : ℕ → X} {E Kz : ℕ} (hE : IsH3Error eSeq E)
    (x : X) {z : X} (hz : z ∈ zeroSet A)
    (hKz_ge : max ‖x - z‖ (‖f z - z‖ / (1 - α)) + (E : ℝ) ≤ (Kz : ℝ)) (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
        2 * (Kz : ℝ) * (|αSeq (n + 1) - αSeq n| +
          (1 - αSeq (n + 1)) * |1 - lamSeq (n + 1) / lamSeq n|) +
        ‖eSeq (n + 1) - eSeq n‖ :=
  norm_vameIter_add_two_sub_add_one_le_of_vameBoundSeq_le hA hα hf hαSeq hlam eSeq x hz
    (vameBoundSeq_le_of_isH3Error hE hKz_ge) n

/-- Dual two-step contraction inequality with ratio $\lambda_n/\lambda_{n+1}$ under `IsH3Error`. -/
theorem norm_vameIter_add_two_sub_add_one_star_le_of_isH3Error {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) {eSeq : ℕ → X} {E Kz : ℕ} (hE : IsH3Error eSeq E)
    (x : X) {z : X} (hz : z ∈ zeroSet A)
    (hKz_ge : max ‖x - z‖ (‖f z - z‖ / (1 - α)) + (E : ℝ) ≤ (Kz : ℝ)) (n : ℕ) :
    ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
        2 * (Kz : ℝ) * (|αSeq (n + 1) - αSeq n| +
          (1 - αSeq (n + 1)) * |1 - lamSeq n / lamSeq (n + 1)|) +
        ‖eSeq (n + 1) - eSeq n‖ :=
  norm_vameIter_add_two_sub_add_one_star_le_of_vameBoundSeq_le hA hα hf hαSeq hlam eSeq x hz
    (vameBoundSeq_le_of_isH3Error hE hKz_ge) n

end Lemma43NormedSpace

end UniformAndH3Error

/-! ### 7. Subset-`C` Accretive VAM Counterparts -/

section SubsetVAMBounds

section Core

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Simultaneous iterate and contraction bounds for subset-`C` accretive VAM: for accretive $A$
with $\overline{\mathrm{dom} A} \subseteq C \subseteq \mathrm{ran}(\mathrm{Id} + \gamma A)$,
$\alpha$-contraction $f : C \to C$, $z \in \mathrm{zer} A$, and
$\max\{\|x - z\|, \|f(z) - z\| / (1 - \alpha)\} \le K$, every iterate satisfies
$\|x_n - z\| \le K$ and $\|f(x_n) - z\| \le K$. -/
theorem vamSubsetIter_bound_le_of_le {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (x : C) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ K) :
    ∀ n : ℕ,
      ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X) - z‖ ≤ K ∧
        ‖(f (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n) : X) - z‖ ≤ K := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  set zC : C := ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩
  have hfz' : ‖(f zC : X) - z‖ ≤ K * (1 - α) :=
    (div_le_iff₀ h1α_pos).mp ((le_max_right _ _).trans hK)
  have hstep_f : ∀ y : C, ‖(y : X) - z‖ ≤ K → ‖(f y : X) - z‖ ≤ K := fun y hy ↦ by
    linarith [norm_sub_le_norm_sub_add_norm_sub (f y : X) (f zC : X) z,
      (hf y zC).trans (mul_le_mul_of_nonneg_left hy hα.1)]
  intro n
  induction n with
  | zero =>
      have hx0 :
          ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x 0 : X) - z‖ ≤ K := by
        simpa [coe_vamSubsetIter_zero] using (le_max_left _ _).trans hK
      exact ⟨hx0, hstep_f _ hx0⟩
  | succ n ih =>
      set xnC := vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n
      set Jn := resolvent A (lamSeq n) (xnC : X)
      have hJz : resolvent A (lamSeq n) z = z := hA.resolvent_eq_self_of_mem_zeroSet (hlam n) hz
      have hJle : ‖Jn - z‖ ≤ ‖(xnC : X) - z‖ := by
        simpa [Jn, hJz] using hA.norm_resolvent_sub_le (hlam n) (hran (hlam n) xnC.2)
          (mem_operatorRange_id_add_opSmul_of_mem_zeroSet (lamSeq n) hz)
      have hdecomp :
          (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) - z =
            αSeq n • ((f xnC : X) - z) + (1 - αSeq n) • (Jn - z) := by
        rw [coe_vamSubsetIter_succ]; simp only [smul_sub, sub_smul, one_smul]; abel
      have hα0 : 0 ≤ αSeq n := (hαSeq n).1
      have h1α0 : 0 ≤ 1 - αSeq n := sub_nonneg.mpr (hαSeq n).2
      have htri := norm_add_le (αSeq n • ((f xnC : X) - z)) ((1 - αSeq n) • (Jn - z))
      have hn1 : ‖αSeq n • ((f xnC : X) - z)‖ = αSeq n * ‖(f xnC : X) - z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hα0]
      have hn2 : ‖(1 - αSeq n) • (Jn - z)‖ = (1 - αSeq n) * ‖Jn - z‖ := by
        rw [norm_smul, Real.norm_of_nonneg h1α0]
      have hmul1 := mul_le_mul_of_nonneg_left ih.2 hα0
      have hmul2 := mul_le_mul_of_nonneg_left (hJle.trans ih.1) h1α0
      have hxn1 :
          ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) - z‖ ≤
            K := by
        rw [hdecomp]; linarith
      exact ⟨hxn1, hstep_f _ hxn1⟩

/-- Subset-`C` accretive VAM iterate-to-zero bound `‖(x_n : X) - z‖ ≤ K`. -/
theorem norm_vamSubsetIter_sub_zero_le {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (x : C) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ K) (n : ℕ) :
    ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X) - z‖ ≤ K :=
  (vamSubsetIter_bound_le_of_le hA hC_conv hdom hran hα hf hαSeq hlam x hz hK n).1

/-- Subset-`C` accretive VAM consecutive step bound `‖(x_{n+1} : X) - (x_n : X)‖ ≤ 2 K`. -/
theorem norm_vamSubsetIter_succ_sub_le {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (x : C) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ K) (n : ℕ) :
    ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) -
        (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)‖ ≤ 2 * K := by
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) z
    (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)
  rw [norm_sub_rev z] at htri
  linarith [norm_vamSubsetIter_sub_zero_le hA hC_conv hdom hran hα hf hαSeq hlam x hz hK (n + 1),
    norm_vamSubsetIter_sub_zero_le hA hC_conv hdom hran hα hf hαSeq hlam x hz hK n]

/-- Subset-`C` accretive VAM resolvent-to-zero bound `‖J^A_{\lambda_m} x_n - z‖ ≤ K`. -/
theorem norm_resolvent_vamSubsetIter_sub_zero_le {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (x : C) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ K) (m n : ℕ) :
    ‖resolvent A (lamSeq m)
        (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X) - z‖ ≤ K := by
  set xnC := vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n
  have hJz : resolvent A (lamSeq m) z = z := hA.resolvent_eq_self_of_mem_zeroSet (hlam m) hz
  have hle : ‖resolvent A (lamSeq m) (xnC : X) - z‖ ≤ ‖(xnC : X) - z‖ := by
    simpa [hJz] using hA.norm_resolvent_sub_le (hlam m) (hran (hlam m) xnC.2)
      (mem_operatorRange_id_add_opSmul_of_mem_zeroSet (lamSeq m) hz)
  exact hle.trans (norm_vamSubsetIter_sub_zero_le hA hC_conv hdom hran hα hf hαSeq hlam x hz hK n)

/-- Subset-`C` accretive VAM resolvent displacement bound `‖J^A_{\lambda_m} x_n - x_n‖ ≤ 2 K`. -/
theorem norm_resolvent_vamSubsetIter_sub_self_le {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (x : C) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ K) (m n : ℕ) :
    ‖resolvent A (lamSeq m)
          (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X) -
        (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)‖ ≤ 2 * K := by
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (resolvent A (lamSeq m)
      (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)) z
    (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)
  rw [norm_sub_rev z] at htri
  linarith [norm_resolvent_vamSubsetIter_sub_zero_le hA hC_conv hdom hran hα hf hαSeq hlam x hz
      hK m n,
    norm_vamSubsetIter_sub_zero_le hA hC_conv hdom hran hα hf hαSeq hlam x hz hK n]

/-- Subset-`C` accretive VAM resolvent-to-contraction bound
`‖J^A_{\lambda_m} x_n - f(x_n)‖ ≤ 2 K`. -/
theorem norm_resolvent_vamSubsetIter_sub_apply_le {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (x : C) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ K) (m n : ℕ) :
    ‖resolvent A (lamSeq m)
          (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X) -
        (f (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n) : X)‖ ≤
      2 * K := by
  have hfz := (vamSubsetIter_bound_le_of_le hA hC_conv hdom hran hα hf hαSeq hlam x hz hK n).2
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (resolvent A (lamSeq m)
      (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)) z
    (f (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n) : X)
  rw [norm_sub_rev z] at htri
  linarith [norm_resolvent_vamSubsetIter_sub_zero_le hA hC_conv hdom hran hα hf hαSeq hlam x hz
    hK m n]

private lemma norm_vamSubsetIter_add_two_sub_add_one_core {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (x : C) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ K) (n : ℕ) :
    ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 2) : X) -
        (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) -
            (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)‖ +
        (1 - αSeq (n + 1)) *
          ‖resolvent A (lamSeq (n + 1))
              (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X) -
            resolvent A (lamSeq n)
              (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)‖ +
        2 * K * |αSeq (n + 1) - αSeq n| := by
  set xnC := vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n
  set xn1C := vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1)
  set Jn := resolvent A (lamSeq n) (xnC : X)
  set Jn1 := resolvent A (lamSeq (n + 1)) (xn1C : X)
  set J10 := resolvent A (lamSeq (n + 1)) (xnC : X)
  have hdecomp : (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 2) : X) -
      (xn1C : X) =
        αSeq (n + 1) • ((f xn1C : X) - (f xnC : X)) + (1 - αSeq (n + 1)) • (Jn1 - Jn) +
          (αSeq (n + 1) - αSeq n) • ((f xnC : X) - Jn) := by
    have hsucc : (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 2) : X) =
        αSeq (n + 1) • (f xn1C : X) + (1 - αSeq (n + 1)) • Jn1 := by
      change (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x ((n + 1) + 1) : X) = _
      rw [coe_vamSubsetIter_succ]
    have hpred : (xn1C : X) = αSeq n • (f xnC : X) + (1 - αSeq n) • Jn :=
      coe_vamSubsetIter_succ _ _ _ _ _ _ _ _ _ _ _ _
    rw [hsucc, hpred]; simp only [smul_sub, sub_smul, one_smul]; abel
  have hα10 : 0 ≤ αSeq (n + 1) := (hαSeq (n + 1)).1
  have h1α10 : 0 ≤ 1 - αSeq (n + 1) := sub_nonneg.mpr (hαSeq (n + 1)).2
  have hJtri : ‖Jn1 - Jn‖ ≤ ‖(xn1C : X) - (xnC : X)‖ + ‖J10 - Jn‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub Jn1 J10 Jn,
      hA.norm_resolvent_sub_le (hlam (n + 1))
        (hran (hlam (n + 1)) xn1C.2) (hran (hlam (n + 1)) xnC.2)]
  have hfJn : ‖(f xnC : X) - Jn‖ ≤ 2 * K := by
    rw [norm_sub_rev]
    exact norm_resolvent_vamSubsetIter_sub_apply_le hA hC_conv hdom hran hα hf hαSeq hlam x hz
      hK n n
  have htri1 := norm_add_le
    (αSeq (n + 1) • ((f xn1C : X) - (f xnC : X)) + (1 - αSeq (n + 1)) • (Jn1 - Jn))
    ((αSeq (n + 1) - αSeq n) • ((f xnC : X) - Jn))
  have htri2 := norm_add_le
    (αSeq (n + 1) • ((f xn1C : X) - (f xnC : X))) ((1 - αSeq (n + 1)) • (Jn1 - Jn))
  have hn1 : ‖αSeq (n + 1) • ((f xn1C : X) - (f xnC : X))‖ =
      αSeq (n + 1) * ‖(f xn1C : X) - (f xnC : X)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hα10]
  have hn2 : ‖(1 - αSeq (n + 1)) • (Jn1 - Jn)‖ = (1 - αSeq (n + 1)) * ‖Jn1 - Jn‖ := by
    rw [norm_smul, Real.norm_of_nonneg h1α10]
  have hn3 : ‖(αSeq (n + 1) - αSeq n) • ((f xnC : X) - Jn)‖ =
      |αSeq (n + 1) - αSeq n| * ‖(f xnC : X) - Jn‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hm1 := mul_le_mul_of_nonneg_left (hf xn1C xnC) hα10
  have hm2 := mul_le_mul_of_nonneg_left hJtri h1α10
  have hm3 := mul_le_mul_of_nonneg_left hfJn (abs_nonneg (αSeq (n + 1) - αSeq n))
  rw [hdecomp]
  linarith

/-- Subset-`C` accretive VAM two-step inequality with stepsize ratio $\lambda_{n+1}/\lambda_n$. -/
theorem norm_vamSubsetIter_add_two_sub_add_one_le {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (x : C) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ K) (n : ℕ) :
    ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 2) : X) -
        (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) -
            (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)‖ +
        2 * K * (|αSeq (n + 1) - αSeq n| +
          (1 - αSeq (n + 1)) * |1 - lamSeq (n + 1) / lamSeq n|) := by
  set xnC := vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n
  have hcore := norm_vamSubsetIter_add_two_sub_add_one_core hA hC_conv hdom hran hα hf hαSeq hlam
    x hz hK n
  have hJ1 : ‖resolvent A (lamSeq (n + 1)) (xnC : X) - resolvent A (lamSeq n) (xnC : X)‖ ≤
      |1 - lamSeq (n + 1) / lamSeq n| * ‖resolvent A (lamSeq n) (xnC : X) - (xnC : X)‖ :=
    hA.norm_resolvent_sub_resolvent_le (hlam n) (hlam (n + 1))
      (hran (hlam n) xnC.2) (hran (hlam (n + 1)) xnC.2)
  have hJ2 := norm_resolvent_vamSubsetIter_sub_self_le hA hC_conv hdom hran hα hf hαSeq hlam x hz
    hK n n
  have hJ : ‖resolvent A (lamSeq (n + 1)) (xnC : X) - resolvent A (lamSeq n) (xnC : X)‖ ≤
      2 * K * |1 - lamSeq (n + 1) / lamSeq n| :=
    hJ1.trans ((mul_le_mul_of_nonneg_left hJ2 (abs_nonneg _)).trans_eq (mul_comm _ _))
  have hJmul := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr (hαSeq (n + 1)).2)
  linarith

/-- Subset-`C` accretive VAM dual two-step inequality with ratio $\lambda_n/\lambda_{n+1}$. -/
theorem norm_vamSubsetIter_add_two_sub_add_one_star_le {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ k, 0 < lamSeq k) (x : C) {z : X} (hz : z ∈ zeroSet A)
    {K : ℝ} (hK : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ K) (n : ℕ) :
    ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 2) : X) -
        (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) -
            (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)‖ +
        2 * K * (|αSeq (n + 1) - αSeq n| +
          (1 - αSeq (n + 1)) * |1 - lamSeq n / lamSeq (n + 1)|) := by
  set xnC := vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n
  have hcore := norm_vamSubsetIter_add_two_sub_add_one_core hA hC_conv hdom hran hα hf hαSeq hlam
    x hz hK n
  have hJ1 : ‖resolvent A (lamSeq (n + 1)) (xnC : X) - resolvent A (lamSeq n) (xnC : X)‖ ≤
      |1 - lamSeq n / lamSeq (n + 1)| *
        ‖resolvent A (lamSeq (n + 1)) (xnC : X) - (xnC : X)‖ := by
    rw [norm_sub_rev]
    exact hA.norm_resolvent_sub_resolvent_le (hlam (n + 1)) (hlam n)
      (hran (hlam (n + 1)) xnC.2) (hran (hlam n) xnC.2)
  have hJ2 := norm_resolvent_vamSubsetIter_sub_self_le hA hC_conv hdom hran hα hf hαSeq hlam x hz
    hK (n + 1) n
  have hJ : ‖resolvent A (lamSeq (n + 1)) (xnC : X) - resolvent A (lamSeq n) (xnC : X)‖ ≤
      2 * K * |1 - lamSeq n / lamSeq (n + 1)| :=
    hJ1.trans ((mul_le_mul_of_nonneg_left hJ2 (abs_nonneg _)).trans_eq (mul_comm _ _))
  have hJmul := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr (hαSeq (n + 1)).2)
  linarith

end Core

end SubsetVAMBounds

end Papers.arxiv_2402_17947
