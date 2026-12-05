module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Moles, "Non-Abelian extensions of
   degree $p^3$ and $p^4$ in characteristic $p>2$", arXiv:2403.02442 (v1),
   https://arxiv.org/abs/2403.02442v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Center
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2403_02442.DegreeP3Presentation

import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.PresentedGroup

/-!
# Degree-$p^4$ Group Presentation $G_{\vec{a}, \vec{b}}$ and Table 1

This module formalizes the four-generator finite $p$-group presentation $G_{\vec{a},\vec{b}}$
and the nine parameter tuples of Table 1 (`IsTable1Param`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_02442.degreeP4Rels`, `Papers.arxiv_2403_02442.DegreeP4Group`:
  four-generator presentation $G_{\vec{a}, \vec{b}}$ with generator unfolding lemmas
  (`DegreeP4Group.σ₁_def`, `DegreeP4Group.σ₂_def`, `DegreeP4Group.σ₃_def`,
  `DegreeP4Group.σ₄_def`).
- `Papers.arxiv_2403_02442.DegreeP4Group.natCard_eq_pow_four_iff`: characterization of when
  $\lvert G_{\vec{a},\vec{b}} \rvert = p^4$ ($a_1 b_3 = 0$).
- `Papers.arxiv_2403_02442.IsTable1Param`: parameter predicate for the nine $G_{\vec{a},\vec{b}}$
  non-abelian groups of order $p^4$.

## Source correspondence

- `GaloisResearchPaper.tex`:
  - Introduction (lines 51--58): $G_{\vec{a},\vec{b}}$, central subgroup $\langle \sigma_4 \rangle$,
    and quotient onto $G_{\vec{a}}$.
  - Table 1 (lines 74--106): parameter rows `(xiv)` through `(viii)` (`IsTable1Param`).
  - Section 3, equation (4) (lines 228--235): defining relations of $G_{\vec{a},\vec{b}}$.

## Formalization Notes

- In equation (4) (lines 53--55, 230--232), the defining relations of $G_{\vec{a},\vec{b}}$ force
  $\sigma_4^{a_1 b_3} = 1$ via $\sigma_1 \sigma_1^p = \sigma_1^p \sigma_1$ (as noted in the proof
  of Theorem 3.1 on line 268). Thus $\lvert G_{\vec{a},\vec{b}} \rvert = p^4$ holds if and only if
  $a_1 b_3 = 0$; when $a_1 b_3 \neq 0$, $\sigma_4 = 1$ and $G_{\vec{a},\vec{b}} \cong G_{\vec{a}}$
  has order $p^3$. All nine parameter rows of Table 1 satisfy $a_1 b_3 = 0$.
-/

public section

namespace Papers.arxiv_2403_02442

/-- Defining relators of $G_{\vec{a},\vec{b}}$ on `FreeGroup (Fin 4)` for
$a_0, a_1, b_0, b_1, b_2, b_3 \in \mathbb{Z}/p\mathbb{Z}$:
$\sigma_1^p = \sigma_3^{a_1} \sigma_4^{b_1}$, $\sigma_2^p = \sigma_4^{b_2}$,
$\sigma_3^p = 1$, $\sigma_4^p = 1$, $\sigma_4 \in Z(G_{\vec{a},\vec{b}})$,
$\sigma_3 \sigma_2 = \sigma_2 \sigma_3$, $\sigma_3 \sigma_1 = \sigma_1 \sigma_3 \sigma_4^{b_3}$,
and $\sigma_2 \sigma_1 = \sigma_1 \sigma_2 \sigma_3^{a_0} \sigma_4^{b_0}$. -/
@[expose] def degreeP4Rels (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) : Set (FreeGroup (Fin 4)) :=
  { (FreeGroup.of 0) ^ p * ((FreeGroup.of 2) ^ a₁.val * (FreeGroup.of 3) ^ b₁.val)⁻¹,
    (FreeGroup.of 1) ^ p * ((FreeGroup.of 3) ^ b₂.val)⁻¹,
    (FreeGroup.of 2) ^ p,
    (FreeGroup.of 3) ^ p,
    FreeGroup.of 3 * FreeGroup.of 0 * (FreeGroup.of 0 * FreeGroup.of 3)⁻¹,
    FreeGroup.of 3 * FreeGroup.of 1 * (FreeGroup.of 1 * FreeGroup.of 3)⁻¹,
    FreeGroup.of 3 * FreeGroup.of 2 * (FreeGroup.of 2 * FreeGroup.of 3)⁻¹,
    FreeGroup.of 2 * FreeGroup.of 1 * (FreeGroup.of 1 * FreeGroup.of 2)⁻¹,
    FreeGroup.of 2 * FreeGroup.of 0 *
      (FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 3) ^ b₃.val)⁻¹,
    FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 2) ^ a₀.val *
        (FreeGroup.of 3) ^ b₀.val)⁻¹ }

/-- Unfolding equation for `degreeP4Rels`. -/
theorem degreeP4Rels_def (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃ =
      { (FreeGroup.of 0) ^ p * ((FreeGroup.of 2) ^ a₁.val * (FreeGroup.of 3) ^ b₁.val)⁻¹,
        (FreeGroup.of 1) ^ p * ((FreeGroup.of 3) ^ b₂.val)⁻¹,
        (FreeGroup.of 2) ^ p,
        (FreeGroup.of 3) ^ p,
        FreeGroup.of 3 * FreeGroup.of 0 * (FreeGroup.of 0 * FreeGroup.of 3)⁻¹,
        FreeGroup.of 3 * FreeGroup.of 1 * (FreeGroup.of 1 * FreeGroup.of 3)⁻¹,
        FreeGroup.of 3 * FreeGroup.of 2 * (FreeGroup.of 2 * FreeGroup.of 3)⁻¹,
        FreeGroup.of 2 * FreeGroup.of 1 * (FreeGroup.of 1 * FreeGroup.of 2)⁻¹,
        FreeGroup.of 2 * FreeGroup.of 0 *
          (FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 3) ^ b₃.val)⁻¹,
        FreeGroup.of 1 * FreeGroup.of 0 *
          (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 2) ^ a₀.val *
            (FreeGroup.of 3) ^ b₀.val)⁻¹ } := rfl

/-- The four-generator presented group $G_{\vec{a},\vec{b}}$ on generators
$\sigma_1, \sigma_2, \sigma_3, \sigma_4$. -/
abbrev DegreeP4Group (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) : Type :=
  PresentedGroup (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃)

namespace DegreeP4Group

/-- First canonical generator $\sigma_1$ of `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃`. -/
@[expose] def σ₁ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ := PresentedGroup.of 0

/-- Second canonical generator $\sigma_2$ of `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃`. -/
@[expose] def σ₂ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ := PresentedGroup.of 1

/-- Third canonical generator $\sigma_3$ of `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃`. -/
@[expose] def σ₃ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ := PresentedGroup.of 2

/-- Fourth canonical generator $\sigma_4$ of `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃`. -/
@[expose] def σ₄ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ := PresentedGroup.of 3

/-- Unfolding equation for `DegreeP4Group.σ₁`. -/
theorem σ₁_def (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ = PresentedGroup.of 0 := rfl

/-- Unfolding equation for `DegreeP4Group.σ₂`. -/
theorem σ₂_def (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ = PresentedGroup.of 1 := rfl

/-- Unfolding equation for `DegreeP4Group.σ₃`. -/
theorem σ₃_def (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ = PresentedGroup.of 2 := rfl

/-- Unfolding equation for `DegreeP4Group.σ₄`. -/
theorem σ₄_def (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ = PresentedGroup.of 3 := rfl

/-- Power relation $\sigma_1^p = \sigma_3^{a_1} \sigma_4^{b_1}$ in `DegreeP4Group`. -/
theorem σ₁_pow_p (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ p =
      (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val := by
  have h : PresentedGroup.mk (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃)
      ((FreeGroup.of 0) ^ p * ((FreeGroup.of 2) ^ a₁.val * (FreeGroup.of 3) ^ b₁.val)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP4Rels_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Power relation $\sigma_2^p = \sigma_4^{b_2}$ in `DegreeP4Group`. -/
theorem σ₂_pow_p (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ p = (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₂.val := by
  have h : PresentedGroup.mk (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃)
      ((FreeGroup.of 1) ^ p * ((FreeGroup.of 3) ^ b₂.val)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP4Rels_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Power relation $\sigma_3^p = 1$ in `DegreeP4Group`. -/
@[simp] theorem σ₃_pow_p (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ p = 1 := by
  have h : PresentedGroup.mk (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃) ((FreeGroup.of 2) ^ p) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP4Rels_def])
  rw [map_pow] at h
  exact h

/-- Power relation $\sigma_4^p = 1$ in `DegreeP4Group`. -/
@[simp] theorem σ₄_pow_p (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ p = 1 := by
  have h : PresentedGroup.mk (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃) ((FreeGroup.of 3) ^ p) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP4Rels_def])
  rw [map_pow] at h
  exact h

/-- Commutation relation $\sigma_4 \sigma_1 = \sigma_1 \sigma_4$ in `DegreeP4Group`. -/
theorem σ₄_mul_σ₁ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ =
      σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ := by
  have h : PresentedGroup.mk (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃)
      (FreeGroup.of 3 * FreeGroup.of 0 * (FreeGroup.of 0 * FreeGroup.of 3)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP4Rels_def])
  simp only [map_mul, map_inv] at h
  exact eq_of_mul_inv_eq_one h

/-- Commutation relation $\sigma_4 \sigma_2 = \sigma_2 \sigma_4$ in `DegreeP4Group`. -/
theorem σ₄_mul_σ₂ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ =
      σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ := by
  have h : PresentedGroup.mk (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃)
      (FreeGroup.of 3 * FreeGroup.of 1 * (FreeGroup.of 1 * FreeGroup.of 3)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP4Rels_def])
  simp only [map_mul, map_inv] at h
  exact eq_of_mul_inv_eq_one h

/-- Commutation relation $\sigma_4 \sigma_3 = \sigma_3 \sigma_4$ in `DegreeP4Group`. -/
theorem σ₄_mul_σ₃ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ =
      σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ := by
  have h : PresentedGroup.mk (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃)
      (FreeGroup.of 3 * FreeGroup.of 2 * (FreeGroup.of 2 * FreeGroup.of 3)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP4Rels_def])
  simp only [map_mul, map_inv] at h
  exact eq_of_mul_inv_eq_one h

/-- Commutation relation $\sigma_3 \sigma_2 = \sigma_2 \sigma_3$ in `DegreeP4Group`. -/
theorem σ₃_mul_σ₂ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ =
      σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ := by
  have h : PresentedGroup.mk (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃)
      (FreeGroup.of 2 * FreeGroup.of 1 * (FreeGroup.of 1 * FreeGroup.of 2)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP4Rels_def])
  simp only [map_mul, map_inv] at h
  exact eq_of_mul_inv_eq_one h

/-- Commutation relation $\sigma_3 \sigma_1 = \sigma_1 \sigma_3 \sigma_4^{b_3}$ in
`DegreeP4Group`. -/
theorem σ₃_mul_σ₁ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ =
      σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val := by
  have h : PresentedGroup.mk (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃)
      (FreeGroup.of 2 * FreeGroup.of 0 *
        (FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 3) ^ b₃.val)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP4Rels_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Commutation relation $\sigma_2 \sigma_1 = \sigma_1 \sigma_2 \sigma_3^{a_0} \sigma_4^{b_0}$ in
`DegreeP4Group`. -/
theorem σ₂_mul_σ₁ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ =
      σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
        (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₀.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₀.val := by
  have h : PresentedGroup.mk (degreeP4Rels p a₀ a₁ b₀ b₁ b₂ b₃)
      (FreeGroup.of 1 * FreeGroup.of 0 *
        (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 2) ^ a₀.val *
          (FreeGroup.of 3) ^ b₀.val)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP4Rels_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- The generator $\sigma_4$ lies in the center of `DegreeP4Group`. -/
theorem σ₄_mem_center (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ ∈ Subgroup.center (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) := by
  rw [Subgroup.mem_center_iff]
  intro g
  let C : Subgroup (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :=
    Subgroup.centralizer {σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}
  have hmem : g ∈ C := by
    refine PresentedGroup.generated_by _ C ?_ g
    intro j
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    fin_cases j
    · exact σ₄_mul_σ₁ p a₀ a₁ b₀ b₁ b₂ b₃
    · exact σ₄_mul_σ₂ p a₀ a₁ b₀ b₁ b₂ b₃
    · exact σ₄_mul_σ₃ p a₀ a₁ b₀ b₁ b₂ b₃
    · rfl
  exact (Subgroup.mem_centralizer_iff.mp hmem (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) rfl).symm

instance instNormalZPowersσ₄ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    (Subgroup.zpowers (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hc : Commute g ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m) :=
    Commute.zpow_right (Subgroup.mem_center_iff.mp (σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃) g) m
  rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  exact Subgroup.zpow_mem_zpowers _ m

/-- Universal homomorphism constructor out of `DegreeP4Group`. -/
@[expose] def liftHom {p : ℕ} {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} {G : Type*} [Group G]
    (g₁ g₂ g₃ g₄ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val * g₄ ^ b₁.val) (h₂ : g₂ ^ p = g₄ ^ b₂.val)
    (h₃ : g₃ ^ p = 1) (h₄ : g₄ ^ p = 1)
    (h₄₁ : g₄ * g₁ = g₁ * g₄) (h₄₂ : g₄ * g₂ = g₂ * g₄) (h₄₃ : g₄ * g₃ = g₃ * g₄)
    (h₃₂ : g₃ * g₂ = g₂ * g₃) (h₃₁ : g₃ * g₁ = g₁ * g₃ * g₄ ^ b₃.val)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val * g₄ ^ b₀.val) :
    DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ →* G :=
  PresentedGroup.toGroup (f := ![g₁, g₂, g₃, g₄]) (by
    intro r hr
    simp only [degreeP4Rels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [h₁]
    · simp [h₂]
    · simp [h₃]
    · simp [h₄]
    · simp [h₄₁]
    · simp [h₄₂]
    · simp [h₄₃]
    · simp [h₃₂]
    · simp [h₃₁]
    · simp [h₂₁])

@[simp, grind =] theorem liftHom_σ₁ {p : ℕ} {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} {G : Type*} [Group G]
    (g₁ g₂ g₃ g₄ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val * g₄ ^ b₁.val) (h₂ : g₂ ^ p = g₄ ^ b₂.val)
    (h₃ : g₃ ^ p = 1) (h₄ : g₄ ^ p = 1)
    (h₄₁ : g₄ * g₁ = g₁ * g₄) (h₄₂ : g₄ * g₂ = g₂ * g₄) (h₄₃ : g₄ * g₃ = g₃ * g₄)
    (h₃₂ : g₃ * g₂ = g₂ * g₃) (h₃₁ : g₃ * g₁ = g₁ * g₃ * g₄ ^ b₃.val)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val * g₄ ^ b₀.val) :
    liftHom g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ h₄₁ h₄₂ h₄₃ h₃₂ h₃₁ h₂₁
      (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) = g₁ :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem liftHom_σ₂ {p : ℕ} {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} {G : Type*} [Group G]
    (g₁ g₂ g₃ g₄ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val * g₄ ^ b₁.val) (h₂ : g₂ ^ p = g₄ ^ b₂.val)
    (h₃ : g₃ ^ p = 1) (h₄ : g₄ ^ p = 1)
    (h₄₁ : g₄ * g₁ = g₁ * g₄) (h₄₂ : g₄ * g₂ = g₂ * g₄) (h₄₃ : g₄ * g₃ = g₃ * g₄)
    (h₃₂ : g₃ * g₂ = g₂ * g₃) (h₃₁ : g₃ * g₁ = g₁ * g₃ * g₄ ^ b₃.val)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val * g₄ ^ b₀.val) :
    liftHom g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ h₄₁ h₄₂ h₄₃ h₃₂ h₃₁ h₂₁
      (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) = g₂ :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem liftHom_σ₃ {p : ℕ} {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} {G : Type*} [Group G]
    (g₁ g₂ g₃ g₄ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val * g₄ ^ b₁.val) (h₂ : g₂ ^ p = g₄ ^ b₂.val)
    (h₃ : g₃ ^ p = 1) (h₄ : g₄ ^ p = 1)
    (h₄₁ : g₄ * g₁ = g₁ * g₄) (h₄₂ : g₄ * g₂ = g₂ * g₄) (h₄₃ : g₄ * g₃ = g₃ * g₄)
    (h₃₂ : g₃ * g₂ = g₂ * g₃) (h₃₁ : g₃ * g₁ = g₁ * g₃ * g₄ ^ b₃.val)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val * g₄ ^ b₀.val) :
    liftHom g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ h₄₁ h₄₂ h₄₃ h₃₂ h₃₁ h₂₁
      (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) = g₃ :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem liftHom_σ₄ {p : ℕ} {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} {G : Type*} [Group G]
    (g₁ g₂ g₃ g₄ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val * g₄ ^ b₁.val) (h₂ : g₂ ^ p = g₄ ^ b₂.val)
    (h₃ : g₃ ^ p = 1) (h₄ : g₄ ^ p = 1)
    (h₄₁ : g₄ * g₁ = g₁ * g₄) (h₄₂ : g₄ * g₂ = g₂ * g₄) (h₄₃ : g₄ * g₃ = g₃ * g₄)
    (h₃₂ : g₃ * g₂ = g₂ * g₃) (h₃₁ : g₃ * g₁ = g₁ * g₃ * g₄ ^ b₃.val)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val * g₄ ^ b₀.val) :
    liftHom g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ h₄₁ h₄₂ h₄₃ h₃₂ h₃₁ h₂₁
      (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) = g₄ :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms from `DegreeP4Group` are equal if they agree on $\sigma_1, \sigma_2,
\sigma_3, \sigma_4$. -/
@[ext] theorem hom_ext {p : ℕ} {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} {G : Type*} [Group G]
    {φ ψ : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ →* G}
    (h₁ : φ (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) = ψ (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃))
    (h₂ : φ (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) = ψ (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃))
    (h₃ : φ (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) = ψ (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃))
    (h₄ : φ (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) = ψ (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)) : φ = ψ := by
  ext x
  fin_cases x
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

/-- The subgroup generated by $\sigma_1, \sigma_2, \sigma_3, \sigma_4$ is the whole group
`DegreeP4Group`. -/
theorem closure_σ₁_σ₂_σ₃_σ₄ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    Subgroup.closure {σ₁ p a₀ a₁ b₀ b₁ b₂ b₃, σ₂ p a₀ a₁ b₀ b₁ b₂ b₃,
      σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, σ₄ p a₀ a₁ b₀ b₁ b₂ b₃} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine PresentedGroup.generated_by _ _ ?_ x
  intro j
  fin_cases j
  · exact Subgroup.subset_closure (by simp [σ₁_def])
  · exact Subgroup.subset_closure (by simp [σ₂_def])
  · exact Subgroup.subset_closure (by simp [σ₃_def])
  · exact Subgroup.subset_closure (by simp [σ₄_def])

private lemma σ₃_pow_mul_σ₁ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) (k : ℕ) :
    (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ =
      σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k *
        (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₃.val) := by
  have hc₄ : ∀ x : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃, ∀ m : ℕ,
      (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m * x = x * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m :=
    fun x m => (Commute.pow_left
      (Subgroup.mem_center_iff.mp (σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃) x).symm m).eq
  induction k with
  | zero => simp
  | succ k ih =>
    calc (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k + 1) * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃
        = (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) := by rw [pow_succ, mul_assoc]
      _ = ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) *
            σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val := by
            rw [σ₃_mul_σ₁]
            simp only [mul_assoc]
      _ = σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₃.val) * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val := by rw [ih]
      _ = σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k + 1) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ ((k + 1) * b₃.val) := by
            rw [pow_succ, Nat.succ_mul, pow_add]
            simp only [mul_assoc, hc₄ (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) (k * b₃.val)]

/-- In `DegreeP4Group`, the associativity identity $\sigma_1 \sigma_1^p = \sigma_1^p \sigma_1$
forces $\sigma_4^{a_1 b_3} = 1$. -/
theorem σ₄_pow_a₁_mul_b₃_eq_one (p : ℕ) [Fact p.Prime] (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (a₁ * b₃).val = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc₄ : ∀ x : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃, ∀ m : ℕ,
      (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m * x = x * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m :=
    fun x m => (Commute.pow_left
      (Subgroup.mem_center_iff.mp (σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃) x).symm m).eq
  have hcomm : σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ p =
      (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ p * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ := by
    rw [← pow_succ', ← pow_succ]
  rw [σ₁_pow_p] at hcomm
  have hrhs : ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val) *
      σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ =
      (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val *
        (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val)) *
      (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (a₁.val * b₃.val) := by
    calc ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val) *
            σ₁ p a₀ a₁ b₀ b₁ b₂ b₃
        = ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val := by
            simp only [mul_assoc, hc₄ (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) b₁.val]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (a₁.val * b₃.val)) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val := by rw [σ₃_pow_mul_σ₁]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val)) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (a₁.val * b₃.val) := by
            simp only [mul_assoc, hc₄ ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val) (a₁.val * b₃.val)]
  rw [hrhs] at hcomm
  have hpow : (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (a₁.val * b₃.val) = 1 :=
    mul_left_cancel (hcomm.symm.trans (mul_one _).symm)
  rw [ZMod.val_mul, pow_mod_eq_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃), hpow]

/-- When $a_1 b_3 \neq 0$ in $\mathbb{Z}/p\mathbb{Z}$, the central generator $\sigma_4$ is
trivial in `DegreeP4Group`. -/
theorem σ₄_eq_one_of_mul_ne_zero {p : ℕ} [Fact p.Prime] {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (hab : a₁ * b₃ ≠ 0) : σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ = 1 := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let c : ZMod p := a₁ * b₃
  have hc_ne : c ≠ 0 := hab
  have hcop : Nat.Coprime c.val p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd => hc_ne (by
      rw [← ZMod.natCast_zmod_val c]
      exact (ZMod.natCast_eq_zero_iff c.val p).mpr hdvd)).symm
  have hunit : IsUnit c := by
    rw [← ZMod.natCast_zmod_val c, ZMod.isUnit_iff_coprime]
    exact hcop
  have hcinv : c * c⁻¹ = 1 := ZMod.mul_inv_of_unit c hunit
  calc σ₄ p a₀ a₁ b₀ b₁ b₂ b₃
      = (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (1 : ZMod p).val := by rw [ZMod.val_one, pow_one]
    _ = (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (c * c⁻¹).val := by rw [hcinv]
    _ = ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ c.val) ^ (c⁻¹).val := by
          rw [ZMod.val_mul, pow_mod_eq_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃), pow_mul]
    _ = 1 := by rw [σ₄_pow_a₁_mul_b₃_eq_one, one_pow]

/-- Canonical projection homomorphism from `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` onto
`DegreeP3Group p a₀ a₁` sending $\sigma_4 \mapsto 1$. -/
@[expose] def toDegreeP3Hom (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ →* DegreeP3Group p a₀ a₁ :=
  liftHom (DegreeP3Group.σ₁ p a₀ a₁) (DegreeP3Group.σ₂ p a₀ a₁) (DegreeP3Group.σ₃ p a₀ a₁) 1
    (by simp [DegreeP3Group.σ₁_pow_p])
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (DegreeP3Group.σ₃_mul_σ₂ p a₀ a₁)
    (by simp [DegreeP3Group.σ₃_mul_σ₁])
    (by simp [DegreeP3Group.σ₂_mul_σ₁])

@[simp, grind =] theorem toDegreeP3Hom_σ₁ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    toDegreeP3Hom p a₀ a₁ b₀ b₁ b₂ b₃ (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) = DegreeP3Group.σ₁ p a₀ a₁ :=
  liftHom_σ₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _

@[simp, grind =] theorem toDegreeP3Hom_σ₂ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    toDegreeP3Hom p a₀ a₁ b₀ b₁ b₂ b₃ (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) = DegreeP3Group.σ₂ p a₀ a₁ :=
  liftHom_σ₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _

@[simp, grind =] theorem toDegreeP3Hom_σ₃ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    toDegreeP3Hom p a₀ a₁ b₀ b₁ b₂ b₃ (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) = DegreeP3Group.σ₃ p a₀ a₁ :=
  liftHom_σ₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _

@[simp, grind =] theorem toDegreeP3Hom_σ₄ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    toDegreeP3Hom p a₀ a₁ b₀ b₁ b₂ b₃ (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) = 1 :=
  liftHom_σ₄ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- When $a_1 b_3 \neq 0$, `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` collapses canonically to
`DegreeP3Group p a₀ a₁`. -/
@[expose] def mulEquivDegreeP3OfMulNeZero {p : ℕ} [Fact p.Prime] {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (hab : a₁ * b₃ ≠ 0) :
    DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ ≃* DegreeP3Group p a₀ a₁ :=
  have h4 : σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ = 1 := σ₄_eq_one_of_mul_ne_zero hab
  let inv : DegreeP3Group p a₀ a₁ →* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ :=
    DegreeP3Group.liftHom
      (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)
      (by simp [σ₁_pow_p, h4])
      (by simp [σ₂_pow_p, h4])
      (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃)
      (by simpa [h4] using σ₃_mul_σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)
      (σ₃_mul_σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)
      (by simpa [h4] using σ₂_mul_σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)
  MonoidHom.toMulEquiv (toDegreeP3Hom p a₀ a₁ b₀ b₁ b₂ b₃) inv
    (by ext <;> simp [inv, h4])
    (by ext <;> simp [inv])

/-- When $a_1 b_3 \neq 0$, `DegreeP4Group` has cardinality $p^3$. -/
theorem natCard_of_mul_ne_zero {p : ℕ} [Fact p.Prime] {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (hab : a₁ * b₃ ≠ 0) :
    Nat.card (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) = p ^ 3 := by
  rw [Nat.card_congr (mulEquivDegreeP3OfMulNeZero hab).toEquiv, DegreeP3Group.natCard]

/-- Canonical isomorphism `(DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) ⧸ Subgroup.zpowers σ₄ ≃*
DegreeP3Group p a₀ a₁`. -/
@[expose] def quotientZPowersσ₄MulEquiv (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ ⧸
      Subgroup.zpowers (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)) ≃* DegreeP3Group p a₀ a₁ := by
  let N := Subgroup.zpowers (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)
  let fwd : (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ ⧸ N) →* DegreeP3Group p a₀ a₁ :=
    QuotientGroup.lift N (toDegreeP3Hom p a₀ a₁ b₀ b₁ b₂ b₃) (by
      intro x hx
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      simp)
  have hmk4 : (QuotientGroup.mk' N) (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  let bwd : DegreeP3Group p a₀ a₁ →* (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ ⧸ N) :=
    DegreeP3Group.liftHom
      (QuotientGroup.mk' N (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃))
      (QuotientGroup.mk' N (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃))
      (QuotientGroup.mk' N (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃))
      (by rw [← map_pow, σ₁_pow_p, map_mul, map_pow, map_pow, hmk4, one_pow, mul_one])
      (by rw [← map_pow, σ₂_pow_p, map_pow, hmk4, one_pow])
      (by rw [← map_pow, σ₃_pow_p, map_one])
      (by rw [← map_mul, σ₃_mul_σ₁, map_mul, map_mul, map_pow, hmk4, one_pow, mul_one])
      (by rw [← map_mul, σ₃_mul_σ₂, map_mul])
      (by rw [← map_mul, σ₂_mul_σ₁, map_mul, map_mul, map_mul, map_pow, map_pow, hmk4, one_pow,
            mul_one])
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · apply QuotientGroup.monoidHom_ext
    apply hom_ext
    · change bwd (fwd (QuotientGroup.mk (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃))) =
        QuotientGroup.mk (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)
      simp [fwd, bwd]
    · change bwd (fwd (QuotientGroup.mk (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃))) =
        QuotientGroup.mk (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)
      simp [fwd, bwd]
    · change bwd (fwd (QuotientGroup.mk (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃))) =
        QuotientGroup.mk (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)
      simp [fwd, bwd]
    · change bwd (fwd (QuotientGroup.mk (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃))) =
        QuotientGroup.mk (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)
      have hfwd4 : fwd (QuotientGroup.mk (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)) = 1 := by
        change toDegreeP3Hom p a₀ a₁ b₀ b₁ b₂ b₃ (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) = 1
        exact toDegreeP3Hom_σ₄ p a₀ a₁ b₀ b₁ b₂ b₃
      rw [hfwd4, map_one]
      exact ((QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)).symm
  · ext <;> simp [fwd, bwd]

@[simp, grind =] theorem quotientZPowersσ₄MulEquiv_mk_σ₁ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    quotientZPowersσ₄MulEquiv p a₀ a₁ b₀ b₁ b₂ b₃
      (QuotientGroup.mk (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) = DegreeP3Group.σ₁ p a₀ a₁ := rfl

@[simp, grind =] theorem quotientZPowersσ₄MulEquiv_mk_σ₂ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    quotientZPowersσ₄MulEquiv p a₀ a₁ b₀ b₁ b₂ b₃
      (QuotientGroup.mk (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) = DegreeP3Group.σ₂ p a₀ a₁ := rfl

@[simp, grind =] theorem quotientZPowersσ₄MulEquiv_mk_σ₃ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    quotientZPowersσ₄MulEquiv p a₀ a₁ b₀ b₁ b₂ b₃
      (QuotientGroup.mk (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) = DegreeP3Group.σ₃ p a₀ a₁ := rfl

@[simp, grind =] theorem quotientZPowersσ₄MulEquiv_mk_σ₄ (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    quotientZPowersσ₄MulEquiv p a₀ a₁ b₀ b₁ b₂ b₃
      (QuotientGroup.mk (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)) = 1 := by
  change toDegreeP3Hom p a₀ a₁ b₀ b₁ b₂ b₃ (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) = 1
  exact toDegreeP3Hom_σ₄ p a₀ a₁ b₀ b₁ b₂ b₃

private lemma σ₃_mul_σ₁_pow (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) (k : ℕ) :
    σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k =
      (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
        (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₃.val) := by
  have hc₄ : ∀ x : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃, ∀ m : ℕ,
      (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m * x = x * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m :=
    fun x m => (Commute.pow_left
      (Subgroup.mem_center_iff.mp (σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃) x).symm m).eq
  induction k with
  | zero => simp
  | succ k ih =>
    calc σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k + 1)
        = (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k) *
            σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ := by rw [pow_succ, mul_assoc]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₃.val) * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ := by rw [ih]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₃.val) := by
            simp only [mul_assoc, hc₄ (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) (k * b₃.val)]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k *
            (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₃.val) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₃.val) := by rw [σ₃_mul_σ₁]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k + 1) * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ ((k + 1) * b₃.val) := by
            rw [pow_succ, Nat.succ_mul, add_comm (k * b₃.val), pow_add]
            simp only [mul_assoc]

private lemma σ₂_mul_σ₁_pow (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) (k : ℕ) :
    σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k =
      (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
        (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * a₀.val) *
        (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₀.val + k.choose 2 * (a₀.val * b₃.val)) := by
  have hc₄ : ∀ x : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃, ∀ n : ℕ,
      (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ n * x = x * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ n :=
    fun x n => (Commute.pow_left
      (Subgroup.mem_center_iff.mp (σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃) x).symm n).eq
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep₃₁ : (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * a₀.val) * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ =
        σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * a₀.val) *
          (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * (a₀.val * b₃.val)) := by
      simpa [mul_assoc] using σ₃_pow_mul_σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ (k * a₀.val)
    have hexp : k * (a₀.val * b₃.val) + b₀.val + (k * b₀.val + k.choose 2 * (a₀.val * b₃.val)) =
        (k + 1) * b₀.val + (k + 1).choose 2 * (a₀.val * b₃.val) := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
      ring
    calc σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k + 1)
        = (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k) *
            σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ := by rw [pow_succ, mul_assoc]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * a₀.val) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₀.val + k.choose 2 * (a₀.val * b₃.val)) *
            σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ := by rw [ih]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
            ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * a₀.val) * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₀.val + k.choose 2 * (a₀.val * b₃.val)) := by
            simp only [mul_assoc, hc₄ (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) _]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k *
            (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * a₀.val) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * (a₀.val * b₃.val)) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₀.val + k.choose 2 * (a₀.val * b₃.val)) := by
            rw [hstep₃₁]
            simp only [mul_assoc]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ k *
            (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₀.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₀.val) *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * a₀.val) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * (a₀.val * b₃.val)) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₀.val + k.choose 2 * (a₀.val * b₃.val)) := by
            rw [σ₂_mul_σ₁]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k + 1) * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
            ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₀.val * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * a₀.val)) *
            ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * (a₀.val * b₃.val)) *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₀.val *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * b₀.val + k.choose 2 * (a₀.val * b₃.val))) := by
            rw [pow_succ]
            simp only [mul_assoc, hc₄ ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * a₀.val)) b₀.val,
              hc₄ ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k * (a₀.val * b₃.val))) b₀.val]
      _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (k + 1) * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ ((k + 1) * a₀.val) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^
              ((k + 1) * b₀.val + (k + 1).choose 2 * (a₀.val * b₃.val)) := by
            rw [← pow_add, add_comm a₀.val (k * a₀.val), ← Nat.succ_mul,
              ← pow_add, ← pow_add, hexp]

/-- Normal-form map sending $(e_1, e_2, e_3, e_4) \in (\mathbb{Z}/p\mathbb{Z})^4$ to
$\sigma_1^{e_1} \sigma_2^{e_2} \sigma_3^{e_3} \sigma_4^{e_4}$ in `DegreeP4Group`. -/
@[expose] def normalFormMap (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p)
    (e : ZMod p × ZMod p × ZMod p × ZMod p) : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ :=
  (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
    (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val

/-- Unfolding equation for `DegreeP4Group.normalFormMap`. -/
theorem normalFormMap_def (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p)
    (e : ZMod p × ZMod p × ZMod p × ZMod p) :
    normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ e =
      (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
        (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := rfl

@[simp] theorem normalFormMap_zero (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (0, 0, 0, 0) = 1 := by
  simp [normalFormMap_def]

private def permL₄ (p : ℕ) : Equiv.Perm (ZMod p × ZMod p × ZMod p × ZMod p) where
  toFun e := (e.1, e.2.1, e.2.2.1, e.2.2.2 + 1)
  invFun e := (e.1, e.2.1, e.2.2.1, e.2.2.2 - 1)
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

private def permL₃ (p : ℕ) (b₃ : ZMod p) : Equiv.Perm (ZMod p × ZMod p × ZMod p × ZMod p) where
  toFun e := (e.1, e.2.1, e.2.2.1 + 1, e.2.2.2 + e.1 * b₃)
  invFun e := (e.1, e.2.1, e.2.2.1 - 1, e.2.2.2 - e.1 * b₃)
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

private def permL₂ (p : ℕ) (a₀ b₀ b₂ b₃ : ZMod p) :
    Equiv.Perm (ZMod p × ZMod p × ZMod p × ZMod p) where
  toFun e :=
    (e.1, e.2.1 + 1, e.2.2.1 + e.1 * a₀,
      e.2.2.2 + e.1 * b₀ + (2 : ZMod p)⁻¹ * e.1 * (e.1 - 1) * a₀ * b₃ +
        if e.2.1 + 1 = 0 then b₂ else 0)
  invFun e :=
    (e.1, e.2.1 - 1, e.2.2.1 - e.1 * a₀,
      e.2.2.2 - e.1 * b₀ - (2 : ZMod p)⁻¹ * e.1 * (e.1 - 1) * a₀ * b₃ -
        if e.2.1 = 0 then b₂ else 0)
  left_inv e := by
    ext
    · simp
    · simp
    · simp
    · dsimp
      by_cases h : e.2.1 + 1 = 0 <;> simp [h] <;> ring
  right_inv e := by
    ext
    · simp
    · simp
    · simp
    · dsimp
      by_cases h : e.2.1 = 0 <;> simp [h] <;> ring

private def permL₁ (p : ℕ) (a₁ b₁ : ZMod p) :
    Equiv.Perm (ZMod p × ZMod p × ZMod p × ZMod p) where
  toFun e :=
    (e.1 + 1, e.2.1,
      e.2.2.1 + if e.1 + 1 = 0 then a₁ else 0,
      e.2.2.2 + if e.1 + 1 = 0 then b₁ else 0)
  invFun e :=
    (e.1 - 1, e.2.1,
      e.2.2.1 - if e.1 = 0 then a₁ else 0,
      e.2.2.2 - if e.1 = 0 then b₁ else 0)
  left_inv e := by
    ext
    · simp
    · simp
    · dsimp; by_cases h : e.1 + 1 = 0 <;> simp [h]
    · dsimp; by_cases h : e.1 + 1 = 0 <;> simp [h]
  right_inv e := by
    ext
    · simp
    · simp
    · dsimp; by_cases h : e.1 = 0 <;> simp [h]
    · dsimp; by_cases h : e.1 = 0 <;> simp [h]

private lemma permL₄_pow_apply (p : ℕ) (k : ℕ) (e : ZMod p × ZMod p × ZMod p × ZMod p) :
    ((permL₄ p) ^ k) e = (e.1, e.2.1, e.2.2.1, e.2.2.2 + k) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    dsimp [permL₄]
    ext <;> simp; ring

private lemma permL₃_pow_apply (p : ℕ) (b₃ : ZMod p) (k : ℕ)
    (e : ZMod p × ZMod p × ZMod p × ZMod p) :
    ((permL₃ p b₃) ^ k) e = (e.1, e.2.1, e.2.2.1 + k, e.2.2.2 + k * (e.1 * b₃)) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    dsimp [permL₃]
    ext <;> simp <;> ring

private lemma permL₂_pow_apply (p : ℕ) (a₀ b₀ b₂ b₃ : ZMod p) (k : ℕ)
    (e : ZMod p × ZMod p × ZMod p × ZMod p) :
    ((permL₂ p a₀ b₀ b₂ b₃) ^ k) e =
      (e.1, e.2.1 + k, e.2.2.1 + k * (e.1 * a₀),
        e.2.2.2 + k * (e.1 * b₀ + (2 : ZMod p)⁻¹ * e.1 * (e.1 - 1) * a₀ * b₃) +
          (Finset.range k).sum
            (fun j : ℕ => if e.2.1 + (j : ZMod p) + 1 = 0 then b₂ else 0)) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    dsimp [permL₂]
    ext
    · simp
    · simp; ring
    · simp; ring
    · simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      ring

private lemma permL₁_pow_apply (p : ℕ) (a₁ b₁ : ZMod p) (k : ℕ)
    (e : ZMod p × ZMod p × ZMod p × ZMod p) :
    ((permL₁ p a₁ b₁) ^ k) e =
      (e.1 + k, e.2.1,
        e.2.2.1 + (Finset.range k).sum
          (fun j : ℕ => if e.1 + (j : ZMod p) + 1 = 0 then a₁ else 0),
        e.2.2.2 + (Finset.range k).sum
          (fun j : ℕ => if e.1 + (j : ZMod p) + 1 = 0 then b₁ else 0)) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    dsimp [permL₁]
    ext
    · simp; ring
    · simp
    · simp only [Finset.sum_range_succ]; rw [add_assoc]
    · simp only [Finset.sum_range_succ]; rw [add_assoc]

private def leftActionHom {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (hab : a₁ * b₃ = 0) :
    DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ →*
      Equiv.Perm (ZMod p × ZMod p × ZMod p × ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have h2cop : Nat.Coprime 2 p := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro hdvd
    exact hp ((Nat.dvd_prime hp_prime).mp hdvd |>.resolve_left (by decide)).symm
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 2 h2cop
  refine liftHom (permL₁ p a₁ b₁) (permL₂ p a₀ b₀ b₂ b₃) (permL₃ p b₃) (permL₄ p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext e : 1
    simp only [Equiv.Perm.mul_apply, permL₁_pow_apply, permL₃_pow_apply, permL₄_pow_apply]
    have hs₁ := zmod_cycle_indicator_sum e.1 a₁ p le_rfl
    have hs₂ := zmod_cycle_indicator_sum e.1 b₁ p le_rfl
    have hhit := zmod_cycle_hit_full e.1
    rw [hs₁, hs₂, ite_eq_left_of_eq_true _ _ (eq_true hhit),
      ite_eq_left_of_eq_true _ _ (eq_true hhit)]
    have ha₁b₃ : a₁ * (e.1 * b₃) = 0 := by
      calc a₁ * (e.1 * b₃) = e.1 * (a₁ * b₃) := by ring
        _ = 0 := by rw [hab, mul_zero]
    ext <;> simp [ha₁b₃]
  · ext e : 1
    simp only [permL₂_pow_apply, permL₄_pow_apply]
    have hs := zmod_cycle_indicator_sum e.2.1 b₂ p le_rfl
    have hhit := zmod_cycle_hit_full e.2.1
    rw [hs, ite_eq_left_of_eq_true _ _ (eq_true hhit)]
    ext <;> simp
  · ext e : 1
    simp only [permL₃_pow_apply]
    ext <;> simp
  · ext e : 1
    simp only [permL₄_pow_apply]
    ext <;> simp
  · ext e : 1
    dsimp [permL₄, permL₁]
    ext <;> simp; ring
  · ext e : 1
    dsimp [permL₄, permL₂]
    ext <;> simp; ring
  · ext e : 1
    dsimp [permL₄, permL₃]
    ext <;> simp; ring
  · ext e : 1
    dsimp [permL₃, permL₂]
    ext <;> simp <;> ring
  · ext e : 1
    simp only [Equiv.Perm.mul_apply, permL₄_pow_apply]
    dsimp [permL₃, permL₁]
    ext
    · simp
    · simp
    · simp; ring
    · simp only [ZMod.natCast_zmod_val]
      ring
  · ext e : 1
    simp only [Equiv.Perm.mul_apply, permL₃_pow_apply, permL₄_pow_apply]
    dsimp [permL₂, permL₁]
    ext
    · simp
    · simp
    · simp; ring
    · simp only [ZMod.natCast_zmod_val]
      by_cases h : e.1 + 1 = 0
      · have he1 : e.1 = -1 := eq_neg_of_add_eq_zero_left h
        rw [ite_eq_left_of_eq_true _ _ (eq_true h), he1]
        have hzero : (-1 : ZMod p) + 1 = 0 := by ring
        rw [ite_eq_left_of_eq_true _ _ (eq_true hzero)]
        calc e.2.2.2 + b₁ + (-1 + 1) * b₀ +
                (2 : ZMod p)⁻¹ * (-1 + 1) * (-1 + 1 - 1) * a₀ * b₃ +
                (if e.2.1 + 1 = 0 then b₂ else 0)
            = (e.2.2.2 + b₀ + a₀ * (-1 * b₃) + -1 * b₀ +
                (2 : ZMod p)⁻¹ * -1 * (-1 - 1) * a₀ * b₃ +
                (if e.2.1 + 1 = 0 then b₂ else 0)) + b₁ -
                ((2 : ZMod p) * (2 : ZMod p)⁻¹ - 1) * a₀ * b₃ := by ring
          _ = (e.2.2.2 + b₀ + a₀ * (-1 * b₃) + -1 * b₀ +
                (2 : ZMod p)⁻¹ * -1 * (-1 - 1) * a₀ * b₃ +
                (if e.2.1 + 1 = 0 then b₂ else 0)) + b₁ := by
                rw [h2inv]; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false h)]
        calc e.2.2.2 + 0 + (e.1 + 1) * b₀ +
                (2 : ZMod p)⁻¹ * (e.1 + 1) * (e.1 + 1 - 1) * a₀ * b₃ +
                (if e.2.1 + 1 = 0 then b₂ else 0)
            = (e.2.2.2 + b₀ + a₀ * (e.1 * b₃) + e.1 * b₀ +
                (2 : ZMod p)⁻¹ * e.1 * (e.1 - 1) * a₀ * b₃ +
                (if e.2.1 + 1 = 0 then b₂ else 0)) + 0 +
                ((2 : ZMod p) * (2 : ZMod p)⁻¹ - 1) * e.1 * a₀ * b₃ := by ring
          _ = (e.2.2.2 + b₀ + a₀ * (e.1 * b₃) + e.1 * b₀ +
                (2 : ZMod p)⁻¹ * e.1 * (e.1 - 1) * a₀ * b₃ +
                (if e.2.1 + 1 = 0 then b₂ else 0)) + 0 := by
                rw [h2inv]; ring

private lemma leftActionHom_normalFormMap_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0)
    (e : ZMod p × ZMod p × ZMod p × ZMod p) :
    leftActionHom hp hab (normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ e) (0, 0, 0, 0) = e := by
  have hp_prime : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  rw [normalFormMap_def, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  simp only [leftActionHom, liftHom_σ₁, liftHom_σ₂, liftHom_σ₃, liftHom_σ₄,
    Equiv.Perm.mul_apply, permL₄_pow_apply, permL₃_pow_apply, permL₂_pow_apply, permL₁_pow_apply]
  have hsum_zero : ∀ (k : ℕ) (hk : k < p) (c : ZMod p),
      (Finset.range k).sum
        (fun j : ℕ => if (0 : ZMod p) + (j : ZMod p) + 1 = 0 then c else 0) = 0 := by
    intro k hk c
    rw [zmod_cycle_indicator_sum 0 c k (le_of_lt hk)]
    split_ifs with hex
    · exfalso
      obtain ⟨j, hjlt, hjeq⟩ := hex
      have hj1 : ((j + 1 : ℕ) : ZMod p) = 0 := by push_cast; simpa using hjeq
      have hdvd : p ∣ j + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hj1
      have hle : p ≤ j + 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    · rfl
  rw [hsum_zero e.2.1.val e.2.1.val_lt b₂, hsum_zero e.1.val e.1.val_lt a₁,
    hsum_zero e.1.val e.1.val_lt b₁]
  ext <;> simp

/-- For an odd prime $p$ and parameters satisfying $a_1 b_3 = 0$, `normalFormMap` is injective. -/
theorem normalFormMap_injective {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) :
    Function.Injective (normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃) := by
  intro e e' h
  calc e = leftActionHom hp hab (normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ e) (0, 0, 0, 0) :=
        (leftActionHom_normalFormMap_zero hp hab e).symm
    _ = leftActionHom hp hab (normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ e') (0, 0, 0, 0) := by rw [h]
    _ = e' := leftActionHom_normalFormMap_zero hp hab e'

/-- For any prime $p$, `normalFormMap` is surjective onto `DegreeP4Group`. -/
theorem normalFormMap_surjective (p : ℕ) [Fact p.Prime] (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    Function.Surjective (normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃) := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Set (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :=
    Set.range (normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃)
  have hc₄ : ∀ x : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃, ∀ n : ℕ,
      (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ n * x = x * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ n :=
    fun x n => (Commute.pow_left
      (Subgroup.mem_center_iff.mp (σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃) x).symm n).eq
  have hc₃₂ : ∀ m n : ℕ,
      (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ n =
        (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ n * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m :=
    fun m n => ((Commute.pow_left (show Commute (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)
      from σ₃_mul_σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) m).pow_right n).eq
  have hmul₄ : ∀ g ∈ S, σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ * g ∈ S := by
    rintro _ ⟨e, rfl⟩
    refine ⟨(e.1, e.2.1, e.2.2.1, e.2.2.2 + 1), ?_⟩
    rw [normalFormMap_def, normalFormMap_def,
      pow_val_add_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃), ZMod.val_one, pow_one]
    calc (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
            ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val * σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)
        = ((σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val) *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ 1 := by simp [mul_assoc]
      _ = σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ *
            ((σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val) := by
            simpa only [pow_one] using (hc₄ _ 1).symm
  have hmul₃ : ∀ g ∈ S, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ * g ∈ S := by
    rintro _ ⟨e, rfl⟩
    refine ⟨(e.1, e.2.1, e.2.2.1 + 1, e.2.2.2 + e.1 * b₃), ?_⟩
    rw [normalFormMap_def, normalFormMap_def,
      pow_val_add_of_pow_eq_one (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃), ZMod.val_one, pow_one,
      add_comm e.2.2.2 (e.1 * b₃), pow_val_add_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃),
      ZMod.val_mul, pow_mod_eq_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃)]
    have hpow₃ : (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ =
        (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ 1 * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val := by
      rw [pow_one, ← pow_succ, ← pow_succ']
    calc (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
            ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) *
            ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * b₃.val) *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val)
        = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val *
            ((σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ 1) *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
            ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * b₃.val) *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val) := by
            rw [hpow₃]
            simp only [mul_assoc]
      _ = ((σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * b₃.val)) *
            (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
            (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := by
            rw [← hc₃₂ 1 e.2.1.val, pow_one]
            simp only [mul_assoc, hc₄ ((σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val) _,
              hc₄ ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val) _]
      _ = σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ *
            ((σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val) := by
            rw [← σ₃_mul_σ₁_pow]
            simp only [mul_assoc]
  have hmul₂ : ∀ g ∈ S, σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * g ∈ S := by
    rintro _ ⟨e, rfl⟩
    let d4 : ZMod p :=
      ((e.1.val * b₀.val + e.1.val.choose 2 * (a₀.val * b₃.val) : ℕ) : ZMod p)
    have hshift : ∀ m : ℕ,
        (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
          ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val) *
            (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val) *
          ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val) =
        (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val) * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m *
          (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
          (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := by
      intro m
      calc (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
              ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val) *
                (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val) *
              ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val)
          = ((σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val)) *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := by
              simp only [mul_assoc]
        _ = (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val) *
              ((σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
                ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m)) *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := by
              rw [← hc₃₂ (e.1.val * a₀.val) e.2.1.val]
              simp only [mul_assoc]
        _ = (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val) * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ m *
              (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := by
              rw [← hc₄ _ m, ← mul_assoc ((σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val), ← hc₄ _ m]
              simp only [mul_assoc]
    by_cases he₂ : e.2.1 + 1 = 0
    · refine ⟨(e.1, 0, e.2.2.1 + e.1 * a₀, e.2.2.2 + d4 + b₂), ?_⟩
      have hpred : e.2.1.val + 1 = p := zmod_val_eq_pred_of_add_one_eq_zero he₂
      have hpow₂ : (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ p =
          σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val := by
        rw [← pow_succ', hpred]
      rw [normalFormMap_def, normalFormMap_def, ZMod.val_zero, pow_zero, mul_one,
        add_comm e.2.2.1 (e.1 * a₀), pow_val_add_of_pow_eq_one (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃),
        ZMod.val_mul, pow_mod_eq_of_pow_eq_one (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃),
        show e.2.2.2 + d4 + b₂ = d4 + (b₂ + e.2.2.2) by ring,
        pow_val_add_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃),
        pow_val_add_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃),
        ZMod.val_natCast, pow_mod_eq_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃)]
      calc (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val *
              ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val) *
                (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val) *
              ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^
                  (e.1.val * b₀.val + e.1.val.choose 2 * (a₀.val * b₃.val)) *
                ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₂.val *
                  (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val))
          = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val *
              (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val) *
              ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val) *
                (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val) *
              ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^
                  (e.1.val * b₀.val + e.1.val.choose 2 * (a₀.val * b₃.val)) *
                (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val) := by
              rw [← hpow₂, σ₂_pow_p]
              simp only [mul_assoc, hc₄ _ b₂.val]
        _ = ((σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val) *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^
                (e.1.val * b₀.val + e.1.val.choose 2 * (a₀.val * b₃.val))) *
              (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := by
              simp only [mul_assoc]
              congr 2
              simpa [mul_assoc] using hshift _
        _ = σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
              ((σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
                (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
                (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val) := by
              rw [← σ₂_mul_σ₁_pow]
              simp only [mul_assoc]
    · refine ⟨(e.1, e.2.1 + 1, e.2.2.1 + e.1 * a₀, e.2.2.2 + d4), ?_⟩
      rw [normalFormMap_def, normalFormMap_def, zmod_val_add_one_eq_of_ne he₂, pow_succ',
        add_comm e.2.2.1 (e.1 * a₀), pow_val_add_of_pow_eq_one (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃),
        ZMod.val_mul, pow_mod_eq_of_pow_eq_one (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃),
        add_comm e.2.2.2 d4, pow_val_add_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃),
        ZMod.val_natCast, pow_mod_eq_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃)]
      calc (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val *
              (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val) *
              ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val) *
                (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val) *
              ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^
                  (e.1.val * b₀.val + e.1.val.choose 2 * (a₀.val * b₃.val)) *
                (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val)
          = ((σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (e.1.val * a₀.val) *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^
                (e.1.val * b₀.val + e.1.val.choose 2 * (a₀.val * b₃.val))) *
              (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := by
              simp only [mul_assoc]
              congr 2
              simpa [mul_assoc] using hshift _
        _ = σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ *
              ((σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
                (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
                (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val) := by
              rw [← σ₂_mul_σ₁_pow]
              simp only [mul_assoc]
  have hmul₁ : ∀ g ∈ S, σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * g ∈ S := by
    rintro _ ⟨e, rfl⟩
    by_cases he₁ : e.1 + 1 = 0
    · refine ⟨(0, e.2.1, e.2.2.1 + a₁, e.2.2.2 + b₁), ?_⟩
      have hpred : e.1.val + 1 = p := zmod_val_eq_pred_of_add_one_eq_zero he₁
      have hpow₁ : (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ p =
          σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ * (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val := by
        rw [← pow_succ', hpred]
      rw [normalFormMap_def, normalFormMap_def, ZMod.val_zero, pow_zero, one_mul,
        add_comm e.2.2.1 a₁, pow_val_add_of_pow_eq_one (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃),
        add_comm e.2.2.2 b₁, pow_val_add_of_pow_eq_one (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃)]
      calc (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
              ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val * (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val) *
              ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val)
          = ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val) *
              (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := by
              rw [← mul_assoc ((σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val), ← hc₃₂ a₁.val e.2.1.val]
              simp only [mul_assoc, hc₄ ((σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val) b₁.val,
                hc₄ ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val) b₁.val]
        _ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ p * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
              (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
              (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := by rw [σ₁_pow_p]
        _ = σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ *
              ((σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
                (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val *
                (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val) := by
              rw [hpow₁]
              simp only [mul_assoc]
    · refine ⟨(e.1 + 1, e.2.1, e.2.2.1, e.2.2.2), ?_⟩
      rw [normalFormMap_def, normalFormMap_def, zmod_val_add_one_eq_of_ne he₁, pow_succ']
      simp only [mul_assoc]
  have hiter : ∀ {u : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃}, (∀ g ∈ S, u * g ∈ S) →
      ∀ (k : ℕ) {g : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃}, g ∈ S → u ^ k * g ∈ S := by
    intro u hu k
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      rw [pow_succ', mul_assoc]
      exact hu _ (ih hg)
  let H : Subgroup (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :=
    { carrier := { x | ∀ g ∈ S, x * g ∈ S ∧ x⁻¹ * g ∈ S }
      one_mem' := fun g hg => ⟨by simpa using hg, by simpa using hg⟩
      mul_mem' := fun {x y} hx hy g hg => by
        refine ⟨?_, ?_⟩
        · rw [mul_assoc]; exact (hx _ (hy g hg).1).1
        · rw [mul_inv_rev, mul_assoc]; exact (hy _ (hx g hg).2).2
      inv_mem' := fun {x} hx g hg => by simpa only [inv_inv, and_comm] using hx g hg }
  have hp2pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hgenH : ∀ j : Fin 4, PresentedGroup.of j ∈ H := by
    intro j
    fin_cases j
    · change σ₁ p a₀ a₁ b₀ b₁ b₂ b₃ ∈ H
      intro g hg
      have hord : (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (p ^ 2) = 1 := by
        have hc : Commute ((σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ a₁.val)
            ((σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ b₁.val) :=
          Commute.pow_right (Subgroup.mem_center_iff.mp (σ₄_mem_center p a₀ a₁ b₀ b₁ b₂ b₃) _) _
        rw [sq, pow_mul, σ₁_pow_p, hc.mul_pow, ← pow_mul, mul_comm a₁.val p, pow_mul,
          σ₃_pow_p, one_pow, ← pow_mul, mul_comm b₁.val p, pow_mul, σ₄_pow_p, one_pow, mul_one]
      have hinv : (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ = (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (p ^ 2 - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hp2pos, hord]
      exact ⟨hmul₁ g hg, hinv ▸ hiter hmul₁ (p ^ 2 - 1) hg⟩
    · change σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ ∈ H
      intro g hg
      have hord : (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (p ^ 2) = 1 := by
        rw [sq, pow_mul, σ₂_pow_p, ← pow_mul, mul_comm b₂.val p, pow_mul, σ₄_pow_p, one_pow]
      have hinv : (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ = (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (p ^ 2 - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hp2pos, hord]
      exact ⟨hmul₂ g hg, hinv ▸ hiter hmul₂ (p ^ 2 - 1) hg⟩
    · change σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ ∈ H
      intro g hg
      have hinv : (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ = (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (p - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hp.pos, σ₃_pow_p]
      exact ⟨hmul₃ g hg, hinv ▸ hiter hmul₃ (p - 1) hg⟩
    · change σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ ∈ H
      intro g hg
      have hinv : (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)⁻¹ = (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ (p - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hp.pos, σ₄_pow_p]
      exact ⟨hmul₄ g hg, hinv ▸ hiter hmul₄ (p - 1) hg⟩
  intro x
  have hxH : x ∈ H := PresentedGroup.generated_by _ H hgenH x
  have h1S : (1 : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) ∈ S :=
    ⟨(0, 0, 0, 0), normalFormMap_zero p a₀ a₁ b₀ b₁ b₂ b₃⟩
  have hxS : x * 1 ∈ S := (hxH 1 h1S).1
  rw [mul_one] at hxS
  exact hxS

/-- Normal-form equivalence $(\mathbb{Z}/p\mathbb{Z})^4 \simeq \text{DegreeP4Group}$ for an odd
prime $p$ and parameters satisfying $a_1 b_3 = 0$. -/
@[expose] noncomputable def normalFormEquiv {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) :
    (ZMod p × ZMod p × ZMod p × ZMod p) ≃ DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ :=
  Equiv.ofBijective (normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃)
    ⟨normalFormMap_injective hp hab, normalFormMap_surjective p a₀ a₁ b₀ b₁ b₂ b₃⟩

@[simp, grind =] theorem normalFormEquiv_apply {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0)
    (e : ZMod p × ZMod p × ZMod p × ZMod p) :
    normalFormEquiv hp hab e =
      (σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.1.val * (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.1.val *
        (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.1.val * (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) ^ e.2.2.2.val := rfl

instance instFinite (p : ℕ) [Fact p.Prime] (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    Finite (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  exact Finite.of_surjective (normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃)
    (normalFormMap_surjective p a₀ a₁ b₀ b₁ b₂ b₃)

/-- For an odd prime $p$ and $a_1 b_3 = 0$, `DegreeP4Group` has cardinality $p^4$. -/
theorem natCard_of_mul_eq_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) :
    Nat.card (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) = p ^ 4 := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  rw [← Nat.card_congr (normalFormEquiv hp hab), Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_zmod]
  ring

/-- For an odd prime $p$, `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` has cardinality $p^4$ if and only
if $a_1 b_3 = 0$. -/
theorem natCard_eq_pow_four_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    Nat.card (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) = p ^ 4 ↔ a₁ * b₃ = 0 := by
  have hp_prime : p.Prime := Fact.out
  constructor
  · intro hcard
    by_contra hab
    rw [natCard_of_mul_ne_zero hab] at hcard
    have hlt : p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
    omega
  · exact natCard_of_mul_eq_zero hp

/-- For an odd prime $p$, `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` is a $p$-group. -/
theorem isPGroup {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    IsPGroup p (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) := by
  by_cases hab : a₁ * b₃ = 0
  · exact IsPGroup.of_card (natCard_of_mul_eq_zero hp hab)
  · exact IsPGroup.of_card (natCard_of_mul_ne_zero hab)

/-- Recognition isomorphism `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ ≃* G` for any group $G$ of order
$p^4$ ($p$ an odd prime) generated by $g_1, g_2, g_3, g_4$ satisfying the $G_{\vec{a},\vec{b}}$
relations. -/
noncomputable def mulEquivOfCardEq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} {G : Type*} [Group G] (g₁ g₂ g₃ g₄ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val * g₄ ^ b₁.val) (h₂ : g₂ ^ p = g₄ ^ b₂.val)
    (h₃ : g₃ ^ p = 1) (h₄ : g₄ ^ p = 1)
    (h₄₁ : g₄ * g₁ = g₁ * g₄) (h₄₂ : g₄ * g₂ = g₂ * g₄) (h₄₃ : g₄ * g₃ = g₃ * g₄)
    (h₃₂ : g₃ * g₂ = g₂ * g₃) (h₃₁ : g₃ * g₁ = g₁ * g₃ * g₄ ^ b₃.val)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val * g₄ ^ b₀.val)
    (hgen : Subgroup.closure {g₁, g₂, g₃, g₄} = ⊤)
    (hcard : Nat.card G = p ^ 4) :
    DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ ≃* G := by
  have hp_prime : p.Prime := Fact.out
  let f := liftHom g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ h₄₁ h₄₂ h₄₃ h₃₂ h₃₁ h₂₁
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨σ₁ p a₀ a₁ b₀ b₁ b₂ b₃, liftHom_σ₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
    · exact ⟨σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, liftHom_σ₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
    · exact ⟨σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, liftHom_σ₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
    · exact ⟨σ₄ p a₀ a₁ b₀ b₁ b₂ b₃, liftHom_σ₄ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  have hab : a₁ * b₃ = 0 := by
    by_contra hne
    have hle : Nat.card G ≤ Nat.card (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :=
      Nat.card_le_card_of_surjective f hsurj
    rw [hcard, natCard_of_mul_ne_zero hne] at hle
    have hlt : p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
    omega
  exact mulEquivOfSurjectiveOfCardEq f hsurj (by rw [natCard_of_mul_eq_zero hp hab, hcard])

end DegreeP4Group

/-- Parameter predicate for the nine $G_{\vec{a},\vec{b}}$ non-abelian group parameter tuples of
order $p^4$, parameterized by a prime $p$ and $\alpha \in \mathbb{Z}/p\mathbb{Z}$. -/
@[expose] def IsTable1Param (p : ℕ) (α : ZMod p) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) : Prop :=
  (a₀, a₁, b₀, b₁, b₂, b₃) = (0, 0, 1, 0, 0, 0) ∨
  (a₀, a₁, b₀, b₁, b₂, b₃) = (0, 0, 1, 1, 0, 0) ∨
  (a₀, a₁, b₀, b₁, b₂, b₃) = (0, 0, 0, 0, 1, 1) ∨
  (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 0, if p = 3 then α else 0, 1) ∨
  (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, 0, 0) ∨
  (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, 0, 1) ∨
  (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, 1, 1) ∨
  (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, α, 1) ∨
  (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 1, 0, 0, 1, 0)

/-- Unfolding equation for `IsTable1Param`. -/
theorem IsTable1Param_def (p : ℕ) (α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃ =
      ((a₀, a₁, b₀, b₁, b₂, b₃) = (0, 0, 1, 0, 0, 0) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (0, 0, 1, 1, 0, 0) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (0, 0, 0, 0, 1, 1) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 0, if p = 3 then α else 0, 1) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, 0, 0) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, 0, 1) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, 1, 1) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, α, 1) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 1, 0, 0, 1, 0)) := rfl

@[simp, grind =] theorem isTable1Param_iff (p : ℕ) (α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃ ↔
      ((a₀, a₁, b₀, b₁, b₂, b₃) = (0, 0, 1, 0, 0, 0) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (0, 0, 1, 1, 0, 0) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (0, 0, 0, 0, 1, 1) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 0, if p = 3 then α else 0, 1) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, 0, 0) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, 0, 1) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, 1, 1) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 0, 0, 1, α, 1) ∨
       (a₀, a₁, b₀, b₁, b₂, b₃) = (1, 1, 0, 0, 1, 0)) := Iff.rfl

/-- Every parameter tuple satisfying `IsTable1Param` satisfies $a_1 b_3 = 0$. -/
theorem IsTable1Param.mul_eq_zero {p : ℕ} {α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (h : IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃) : a₁ * b₃ = 0 := by
  rcases h with h | h | h | h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨_, ⟨rfl, _, _, _, rfl⟩⟩ <;> simp

/-- Every parameter tuple satisfying `IsTable1Param` has $a_0, a_1, b_0, b_1, b_3 \in \{0, 1\}$
and $b_2 \in \{0, 1, \alpha\}$. -/
theorem IsTable1Param.param_values {p : ℕ} {α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p}
    (h : IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃) :
    (a₀ = 0 ∨ a₀ = 1) ∧ (a₁ = 0 ∨ a₁ = 1) ∧ (b₀ = 0 ∨ b₀ = 1) ∧ (b₁ = 0 ∨ b₁ = 1) ∧
      (b₂ = 0 ∨ b₂ = 1 ∨ b₂ = α) ∧ (b₃ = 0 ∨ b₃ = 1) := by
  rcases h with h | h | h | h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp
  · simp
  · simp
  · by_cases hp3 : p = 3 <;> simp [hp3]
  · simp
  · simp
  · simp
  · simp
  · simp

/-- For every odd prime $p$, every parameter tuple satisfying `IsTable1Param` yields a group
`DegreeP4Group` of order $p^4$. -/
theorem IsTable1Param.natCard_degreeP4Group {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (h : IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃) :
    Nat.card (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) = p ^ 4 :=
  DegreeP4Group.natCard_of_mul_eq_zero hp h.mul_eq_zero

/-- For every odd prime $p$, every parameter tuple satisfying `IsTable1Param` yields a
non-abelian group `DegreeP4Group`. -/
theorem IsTable1Param.not_isMulCommutative {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (h : IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃) :
    ¬ IsMulCommutative (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) := by
  have hp_prime : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  have hab : a₁ * b₃ = 0 := h.mul_eq_zero
  intro hcomm
  have hcomm_eq : ∀ x y : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃, x * y = y * x :=
    fun x y => @mul_comm _ ⟨hcomm.is_comm.comm⟩ x y
  have hdisj : a₀ = 1 ∨ b₀ = 1 ∨ b₃ = 1 := by
    rcases h with h | h | h | h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, _, rfl, _, _, rfl⟩ <;> simp
  rcases hdisj with ha₀ | hb₀ | hb₃
  · have h21 := hcomm_eq (DegreeP4Group.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)
      (DegreeP4Group.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)
    have heq : DegreeP4Group.normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (1, 1, a₀, b₀) =
        DegreeP4Group.normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (1, 1, 0, 0) := by
      simp only [DegreeP4Group.normalFormMap_def, ZMod.val_one, ZMod.val_zero, pow_one, pow_zero,
        mul_one]
      rw [← DegreeP4Group.σ₂_mul_σ₁, h21]
    have hinj := DegreeP4Group.normalFormMap_injective hp hab heq
    have ha₀0 : a₀ = 0 := congrArg (fun x => x.2.2.1) hinj
    exact one_ne_zero (ha₀.symm.trans ha₀0)
  · have h21 := hcomm_eq (DegreeP4Group.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)
      (DegreeP4Group.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)
    have heq : DegreeP4Group.normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (1, 1, a₀, b₀) =
        DegreeP4Group.normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (1, 1, 0, 0) := by
      simp only [DegreeP4Group.normalFormMap_def, ZMod.val_one, ZMod.val_zero, pow_one, pow_zero,
        mul_one]
      rw [← DegreeP4Group.σ₂_mul_σ₁, h21]
    have hinj := DegreeP4Group.normalFormMap_injective hp hab heq
    have hb₀0 : b₀ = 0 := congrArg (fun x => x.2.2.2) hinj
    exact one_ne_zero (hb₀.symm.trans hb₀0)
  · have h31 := hcomm_eq (DegreeP4Group.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)
      (DegreeP4Group.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)
    have heq : DegreeP4Group.normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (1, 0, 1, b₃) =
        DegreeP4Group.normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (1, 0, 1, 0) := by
      simp only [DegreeP4Group.normalFormMap_def, ZMod.val_one, ZMod.val_zero, pow_one, pow_zero,
        mul_one]
      rw [← DegreeP4Group.σ₃_mul_σ₁, h31]
    have hinj := DegreeP4Group.normalFormMap_injective hp hab heq
    have hb₃0 : b₃ = 0 := congrArg (fun x => x.2.2.2) hinj
    exact one_ne_zero (hb₃.symm.trans hb₃0)

end Papers.arxiv_2403_02442
