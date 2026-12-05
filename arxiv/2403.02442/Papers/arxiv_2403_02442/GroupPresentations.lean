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
public import Papers.arxiv_2403_02442.DegreeP4Presentation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.PresentedGroup

/-!
# Tenth Non-Abelian Group $H$ of Order $p^4$ and Subgroup Bridges

This module formalizes the tenth non-abelian group $H$ of order $p^4$ (`TenthP4Group`) and its
four-generator presentation (`TenthP4GroupFourGen`), together with the index-$p$ normal subgroup
bridge in `DegreeP4Group` (`DegreeP4Group.normal_closure_σ₂_σ₃_σ₄`,
`DegreeP4Group.degreeP3MulEquivClosureσ₂σ₃σ₄`) used in the Galois descent of degree-$p^4$
extensions, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_02442.tenthP4Rels`, `Papers.arxiv_2403_02442.TenthP4Group`:
  two-generator presentation $H = \langle \sigma_1, \sigma_2 : \sigma_1^{p^3} = \sigma_2^p = 1,
  \sigma_2 \sigma_1 = \sigma_1^{1 + p^2} \sigma_2 \rangle$, with unfolding and relation lemmas
  (`TenthP4Group.σ₁_def`, `TenthP4Group.σ₂_def`, `TenthP4Group.σ₃_def`, `TenthP4Group.σ₄_def`,
  `TenthP4Group.σ₃_pow_p`, `TenthP4Group.σ₂_mul_σ₁_eq_mul_σ₄`, `TenthP4Group.σ₃_mul_σ₁`,
  `TenthP4Group.σ₄_mul_σ₁`, `TenthP4Group.σ₄_mul_σ₃`).
- `Papers.arxiv_2403_02442.tenthP4FourGenRels`,
  `Papers.arxiv_2403_02442.TenthP4GroupFourGen`,
  `Papers.arxiv_2403_02442.tenthP4GroupEquivFourGen`:
  four-generator presentation of $H$ and its canonical isomorphism with `TenthP4Group`.
- `Papers.arxiv_2403_02442.TenthP4Group.normalFormEquiv`,
  `Papers.arxiv_2403_02442.TenthP4Group.natCard`,
  `Papers.arxiv_2403_02442.TenthP4Group.not_isMulCommutative`,
  `Papers.arxiv_2403_02442.TenthP4Group.quotientZPowersσ₄MulEquiv`,
  `Papers.arxiv_2403_02442.TenthP4Group.mulEquivOfCardEq`:
  structure theory, cardinality $p^4$, quotient $H / \langle \sigma_4 \rangle \cong G_{0,1}$, and
  recognition isomorphism for $H$.
- `Papers.arxiv_2403_02442.DegreeP4Group.normal_closure_σ₂_σ₃_σ₄`,
  `Papers.arxiv_2403_02442.DegreeP4Group.degreeP3MulEquivClosureσ₂σ₃σ₄`,
  `Papers.arxiv_2403_02442.DegreeP4Group.natCard_closure_σ₂_σ₃_σ₄`:
  normality and isomorphism $\langle \sigma_2, \sigma_3, \sigma_4 \rangle \cong G_{0, b_2}$ in
  `DegreeP4Group`.

## Source correspondence

- `GaloisResearchPaper.tex`:
  - Introduction (lines 56--58): four-generator presentation of $H$, central series, and quotient
    $H / \langle \sigma_4 \rangle \cong G_{0,1}$.
  - Section 3, proof of Theorem 3.1 (line 247): index-$p$ subgroup
    $\langle \sigma_2, \sigma_3, \sigma_4 \rangle \cong G_{0, b_2}$ inside $G_{\vec{a},\vec{b}}$.
  - Section 3, Theorem 3.3 (lines 346--358): two-generator presentation of $H$ and quotient
    $H / \langle \sigma_4 \rangle \cong C_{p^2} \times C_p \cong G_{0, 1}$.
-/

public section

namespace Papers.arxiv_2403_02442

/-! ### Tenth Non-Abelian Group $H$ of Order $p^4$ -/

/-- Defining relators of the tenth non-abelian group $H$ of order $p^4$ on `FreeGroup (Fin 2)`:
$\sigma_1^{p^3} = 1$, $\sigma_2^p = 1$, and $\sigma_2 \sigma_1 = \sigma_1^{1 + p^2} \sigma_2$. -/
@[expose] def tenthP4Rels (p : ℕ) : Set (FreeGroup (Fin 2)) :=
  { (FreeGroup.of 0) ^ (p ^ 3),
    (FreeGroup.of 1) ^ p,
    FreeGroup.of 1 * FreeGroup.of 0 * ((FreeGroup.of 0) ^ (1 + p ^ 2) * FreeGroup.of 1)⁻¹ }

/-- Unfolding equation for `tenthP4Rels`. -/
theorem tenthP4Rels_def (p : ℕ) :
    tenthP4Rels p =
      { (FreeGroup.of 0) ^ (p ^ 3),
        (FreeGroup.of 1) ^ p,
        FreeGroup.of 1 * FreeGroup.of 0 *
          ((FreeGroup.of 0) ^ (1 + p ^ 2) * FreeGroup.of 1)⁻¹ } := rfl

/-- Two-generator presented group $H$ of order $p^4$ defined by $\sigma_1^{p^3} = 1$,
$\sigma_2^p = 1$, and $\sigma_2 \sigma_1 = \sigma_1^{1 + p^2} \sigma_2$. -/
abbrev TenthP4Group (p : ℕ) : Type := PresentedGroup (tenthP4Rels p)

namespace TenthP4Group

/-- First canonical generator $\sigma_1$ of `TenthP4Group p`. -/
@[expose] def σ₁ (p : ℕ) : TenthP4Group p := PresentedGroup.of 0

/-- Second canonical generator $\sigma_2$ of `TenthP4Group p`. -/
@[expose] def σ₂ (p : ℕ) : TenthP4Group p := PresentedGroup.of 1

/-- Third generator $\sigma_3 := \sigma_1^p$ of `TenthP4Group p`. -/
@[expose] def σ₃ (p : ℕ) : TenthP4Group p := (σ₁ p) ^ p

/-- Fourth central generator $\sigma_4 := \sigma_1^{p^2}$ of `TenthP4Group p`. -/
@[expose] def σ₄ (p : ℕ) : TenthP4Group p := (σ₁ p) ^ (p ^ 2)

/-- Unfolding equation for `TenthP4Group.σ₁`. -/
theorem σ₁_def (p : ℕ) : σ₁ p = PresentedGroup.of 0 := rfl

/-- Unfolding equation for `TenthP4Group.σ₂`. -/
theorem σ₂_def (p : ℕ) : σ₂ p = PresentedGroup.of 1 := rfl

/-- Unfolding equation for `TenthP4Group.σ₃`. -/
theorem σ₃_def (p : ℕ) : σ₃ p = (σ₁ p) ^ p := rfl

/-- Unfolding equation for `TenthP4Group.σ₄`. -/
theorem σ₄_def (p : ℕ) : σ₄ p = (σ₁ p) ^ (p ^ 2) := rfl

/-- Power relation $\sigma_1^{p^3} = 1$ in `TenthP4Group p`. -/
@[simp] theorem σ₁_pow_p_cube (p : ℕ) : (σ₁ p) ^ (p ^ 3) = 1 := by
  have h : PresentedGroup.mk (tenthP4Rels p) ((FreeGroup.of 0) ^ (p ^ 3)) = 1 :=
    PresentedGroup.one_of_mem (by simp [tenthP4Rels_def])
  rw [map_pow] at h
  exact h

/-- Power relation $\sigma_2^p = 1$ in `TenthP4Group p`. -/
@[simp] theorem σ₂_pow_p (p : ℕ) : (σ₂ p) ^ p = 1 := by
  have h : PresentedGroup.mk (tenthP4Rels p) ((FreeGroup.of 1) ^ p) = 1 :=
    PresentedGroup.one_of_mem (by simp [tenthP4Rels_def])
  rw [map_pow] at h
  exact h

/-- Commutation relation $\sigma_2 \sigma_1 = \sigma_1^{1 + p^2} \sigma_2$ in
`TenthP4Group p`. -/
theorem σ₂_mul_σ₁ (p : ℕ) : σ₂ p * σ₁ p = (σ₁ p) ^ (1 + p ^ 2) * σ₂ p := by
  have h : PresentedGroup.mk (tenthP4Rels p)
      (FreeGroup.of 1 * FreeGroup.of 0 *
        ((FreeGroup.of 0) ^ (1 + p ^ 2) * FreeGroup.of 1)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [tenthP4Rels_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Identity $\sigma_3^p = \sigma_4$ in `TenthP4Group p`. -/
theorem σ₃_pow_p (p : ℕ) : (σ₃ p) ^ p = σ₄ p := by
  rw [σ₃_def, σ₄_def, ← pow_mul, ← sq]

/-- Power relation $\sigma_4^p = 1$ in `TenthP4Group p`. -/
@[simp] theorem σ₄_pow_p (p : ℕ) : (σ₄ p) ^ p = 1 := by
  rw [σ₄_def, ← pow_mul, show p ^ 2 * p = p ^ 3 by ring, σ₁_pow_p_cube]

/-- Power relation $\sigma_3^{p^2} = 1$ in `TenthP4Group p`. -/
@[simp] theorem σ₃_pow_p_sq (p : ℕ) : (σ₃ p) ^ (p ^ 2) = 1 := by
  rw [σ₃_def, ← pow_mul, show p * p ^ 2 = p ^ 3 by ring, σ₁_pow_p_cube]

/-- Commutation relation $\sigma_2 \sigma_1 = \sigma_1 \sigma_4 \sigma_2$ in `TenthP4Group p`. -/
theorem σ₂_mul_σ₁_eq_mul_σ₄ (p : ℕ) : σ₂ p * σ₁ p = σ₁ p * σ₄ p * σ₂ p := by
  rw [σ₂_mul_σ₁, pow_add, pow_one, σ₄_def]

/-- Commutation relation $\sigma_3 \sigma_1 = \sigma_1 \sigma_3$ in `TenthP4Group p`. -/
theorem σ₃_mul_σ₁ (p : ℕ) : σ₃ p * σ₁ p = σ₁ p * σ₃ p := by
  rw [σ₃_def, ← pow_succ', ← pow_succ]

/-- Commutation relation $\sigma_4 \sigma_1 = \sigma_1 \sigma_4$ in `TenthP4Group p`. -/
theorem σ₄_mul_σ₁ (p : ℕ) : σ₄ p * σ₁ p = σ₁ p * σ₄ p := by
  rw [σ₄_def, ← pow_succ', ← pow_succ]

/-- Commutation relation $\sigma_4 \sigma_3 = \sigma_3 \sigma_4$ in `TenthP4Group p`. -/
theorem σ₄_mul_σ₃ (p : ℕ) : σ₄ p * σ₃ p = σ₃ p * σ₄ p := by
  rw [σ₄_def, σ₃_def, ← pow_add, ← pow_add, add_comm]

private lemma σ₂_mul_σ₁_pow_mul (p : ℕ) (k : ℕ) :
    σ₂ p * (σ₁ p) ^ k = (σ₁ p) ^ (k * (1 + p ^ 2)) * σ₂ p := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc σ₂ p * (σ₁ p) ^ (k + 1)
        = (σ₂ p * (σ₁ p) ^ k) * σ₁ p := by rw [pow_succ, mul_assoc]
      _ = (σ₁ p) ^ (k * (1 + p ^ 2)) * (σ₂ p * σ₁ p) := by rw [ih, mul_assoc]
      _ = (σ₁ p) ^ (k * (1 + p ^ 2)) * ((σ₁ p) ^ (1 + p ^ 2) * σ₂ p) := by rw [σ₂_mul_σ₁]
      _ = (σ₁ p) ^ ((k + 1) * (1 + p ^ 2)) * σ₂ p := by
            rw [← mul_assoc, ← pow_add, Nat.succ_mul]

/-- Commutation relation $\sigma_3 \sigma_2 = \sigma_2 \sigma_3$ in `TenthP4Group p`. -/
theorem σ₃_mul_σ₂ (p : ℕ) : σ₃ p * σ₂ p = σ₂ p * σ₃ p := by
  symm
  rw [σ₃_def, σ₂_mul_σ₁_pow_mul, show p * (1 + p ^ 2) = p + p ^ 3 by ring, pow_add,
    σ₁_pow_p_cube, mul_one]

/-- Commutation relation $\sigma_4 \sigma_2 = \sigma_2 \sigma_4$ in `TenthP4Group p`. -/
theorem σ₄_mul_σ₂ (p : ℕ) : σ₄ p * σ₂ p = σ₂ p * σ₄ p := by
  rw [← σ₃_pow_p]
  exact ((Commute.pow_left (show Commute (σ₃ p) (σ₂ p) from σ₃_mul_σ₂ p) p)).eq

/-- The generator $\sigma_4 = \sigma_1^{p^2}$ lies in the center of `TenthP4Group p`. -/
theorem σ₄_mem_center (p : ℕ) : σ₄ p ∈ Subgroup.center (TenthP4Group p) := by
  rw [Subgroup.mem_center_iff]
  intro g
  let C : Subgroup (TenthP4Group p) := Subgroup.centralizer {σ₄ p}
  have hmem : g ∈ C := by
    refine PresentedGroup.generated_by _ C ?_ g
    intro j
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    fin_cases j
    · exact σ₄_mul_σ₁ p
    · exact σ₄_mul_σ₂ p
  exact (Subgroup.mem_centralizer_iff.mp hmem (σ₄ p) rfl).symm

instance instNormalZPowersσ₄ (p : ℕ) : (Subgroup.zpowers (σ₄ p)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hc : Commute g ((σ₄ p) ^ m) :=
    Commute.zpow_right (Subgroup.mem_center_iff.mp (σ₄_mem_center p) g) m
  rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  exact Subgroup.zpow_mem_zpowers _ m

/-- Universal homomorphism constructor out of `TenthP4Group p`. -/
@[expose] def liftHom {p : ℕ} {G : Type*} [Group G] (g₁ g₂ : G)
    (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1) (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂) :
    TenthP4Group p →* G :=
  PresentedGroup.toGroup (f := ![g₁, g₂]) (by
    intro r hr
    simp only [tenthP4Rels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simp [h₁]
    · simp [h₂]
    · simp [h₂₁])

@[simp, grind =] theorem liftHom_σ₁ {p : ℕ} {G : Type*} [Group G] (g₁ g₂ : G)
    (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1) (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂) :
    liftHom g₁ g₂ h₁ h₂ h₂₁ (σ₁ p) = g₁ :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem liftHom_σ₂ {p : ℕ} {G : Type*} [Group G] (g₁ g₂ : G)
    (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1) (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂) :
    liftHom g₁ g₂ h₁ h₂ h₂₁ (σ₂ p) = g₂ :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms from `TenthP4Group p` are equal if they agree on $\sigma_1$ and $\sigma_2$. -/
@[ext] theorem hom_ext {p : ℕ} {G : Type*} [Group G] {φ ψ : TenthP4Group p →* G}
    (h₁ : φ (σ₁ p) = ψ (σ₁ p)) (h₂ : φ (σ₂ p) = ψ (σ₂ p)) : φ = ψ := by
  ext x
  fin_cases x
  · exact h₁
  · exact h₂

/-- The subgroup generated by $\sigma_1, \sigma_2$ is the whole group `TenthP4Group p`. -/
theorem closure_σ₁_σ₂ (p : ℕ) : Subgroup.closure {σ₁ p, σ₂ p} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine PresentedGroup.generated_by _ _ ?_ x
  intro j
  fin_cases j
  · exact Subgroup.subset_closure (by simp [σ₁_def])
  · exact Subgroup.subset_closure (by simp [σ₂_def])

/-- Normal-form map sending $(e_1, e_2) \in \mathbb{Z}/p^3\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$
to $\sigma_1^{e_1} \sigma_2^{e_2}$ in `TenthP4Group p`. -/
@[expose] def normalFormMap (p : ℕ) (e : ZMod (p ^ 3) × ZMod p) : TenthP4Group p :=
  (σ₁ p) ^ e.1.val * (σ₂ p) ^ e.2.val

/-- Unfolding equation for `TenthP4Group.normalFormMap`. -/
theorem normalFormMap_def (p : ℕ) (e : ZMod (p ^ 3) × ZMod p) :
    normalFormMap p e = (σ₁ p) ^ e.1.val * (σ₂ p) ^ e.2.val := rfl

@[simp] theorem normalFormMap_zero (p : ℕ) :
    normalFormMap p (0, 0) = 1 := by
  simp [normalFormMap_def]

private lemma zmod_one_add_sq_pow (p : ℕ) (m : ℕ) :
    (1 + (p : ZMod (p ^ 3)) ^ 2) ^ m = 1 + (m : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ 2 := by
  have hp4 : (p : ZMod (p ^ 3)) ^ 4 = 0 := by
    calc (p : ZMod (p ^ 3)) ^ 4 = ((p ^ 3 : ℕ) : ZMod (p ^ 3)) * p := by push_cast; ring
      _ = 0 * p := by rw [ZMod.natCast_self]
      _ = 0 := zero_mul _
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (1 + (p : ZMod (p ^ 3)) ^ 2) m, ih]
    calc (1 + (m : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ 2) * (1 + (p : ZMod (p ^ 3)) ^ 2)
        = 1 + ((m : ZMod (p ^ 3)) + 1) * (p : ZMod (p ^ 3)) ^ 2 +
            (m : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ 4 := by ring
      _ = 1 + ((m + 1 : ℕ) : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ 2 := by
            rw [hp4, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]

private def permL₁ (p : ℕ) : Equiv.Perm (ZMod (p ^ 3) × ZMod p) where
  toFun e := (e.1 + 1, e.2)
  invFun e := (e.1 - 1, e.2)
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

private def permL₂ (p : ℕ) : Equiv.Perm (ZMod (p ^ 3) × ZMod p) where
  toFun e := ((1 + (p : ZMod (p ^ 3)) ^ 2) * e.1, e.2 + 1)
  invFun e := ((1 - (p : ZMod (p ^ 3)) ^ 2) * e.1, e.2 - 1)
  left_inv e := by
    have hp4 : (p : ZMod (p ^ 3)) ^ 4 = 0 := by
      calc (p : ZMod (p ^ 3)) ^ 4 = ((p ^ 3 : ℕ) : ZMod (p ^ 3)) * p := by push_cast; ring
        _ = 0 * p := by rw [ZMod.natCast_self]
        _ = 0 := zero_mul _
    ext
    · calc (1 - (p : ZMod (p ^ 3)) ^ 2) * ((1 + (p : ZMod (p ^ 3)) ^ 2) * e.1)
          = (1 - (p : ZMod (p ^ 3)) ^ 4) * e.1 := by ring
        _ = e.1 := by rw [hp4, sub_zero, one_mul]
    · simp
  right_inv e := by
    have hp4 : (p : ZMod (p ^ 3)) ^ 4 = 0 := by
      calc (p : ZMod (p ^ 3)) ^ 4 = ((p ^ 3 : ℕ) : ZMod (p ^ 3)) * p := by push_cast; ring
        _ = 0 * p := by rw [ZMod.natCast_self]
        _ = 0 := zero_mul _
    ext
    · calc (1 + (p : ZMod (p ^ 3)) ^ 2) * ((1 - (p : ZMod (p ^ 3)) ^ 2) * e.1)
          = (1 - (p : ZMod (p ^ 3)) ^ 4) * e.1 := by ring
        _ = e.1 := by rw [hp4, sub_zero, one_mul]
    · simp

private lemma permL₁_pow_apply (p : ℕ) (k : ℕ) (e : ZMod (p ^ 3) × ZMod p) :
    ((permL₁ p) ^ k) e = (e.1 + k, e.2) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (permL₁ p) k, Equiv.Perm.mul_apply, ih]
    dsimp [permL₁]
    ext <;> simp; ring

private lemma permL₂_pow_apply (p : ℕ) (k : ℕ) (e : ZMod (p ^ 3) × ZMod p) :
    ((permL₂ p) ^ k) e = ((1 + (p : ZMod (p ^ 3)) ^ 2) ^ k * e.1, e.2 + k) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (permL₂ p) k, Equiv.Perm.mul_apply, ih]
    dsimp [permL₂]
    ext
    · change (1 + (p : ZMod (p ^ 3)) ^ 2) * ((1 + (p : ZMod (p ^ 3)) ^ 2) ^ k * e.1) =
          (1 + (p : ZMod (p ^ 3)) ^ 2) ^ (k + 1) * e.1
      rw [← mul_assoc, ← pow_succ']
    · simp; ring

private def leftActionHom (p : ℕ) :
    TenthP4Group p →* Equiv.Perm (ZMod (p ^ 3) × ZMod p) :=
  liftHom (permL₁ p) (permL₂ p)
    (by
      ext e : 1
      rw [permL₁_pow_apply]
      ext
      · change e.1 + ((p ^ 3 : ℕ) : ZMod (p ^ 3)) = e.1
        rw [ZMod.natCast_self, add_zero]
      · rfl)
    (by
      ext e : 1
      rw [permL₂_pow_apply, zmod_one_add_sq_pow]
      have hp3 : ((p : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ 2) = 0 := by
        calc (p : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ 2
            = ((p ^ 3 : ℕ) : ZMod (p ^ 3)) := by push_cast; ring
          _ = 0 := ZMod.natCast_self (p ^ 3)
      ext
      · change (1 + (p : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ 2) * e.1 = e.1
        rw [hp3, add_zero, one_mul]
      · change e.2 + (p : ZMod p) = e.2
        rw [ZMod.natCast_self, add_zero])
    (by
      ext e : 1
      simp only [Equiv.Perm.mul_apply, permL₁_pow_apply]
      dsimp [permL₂]
      have hp4 : (p : ZMod (p ^ 3)) ^ 4 = 0 := by
        calc (p : ZMod (p ^ 3)) ^ 4 = ((p ^ 3 : ℕ) : ZMod (p ^ 3)) * p := by push_cast; ring
          _ = 0 * p := by rw [ZMod.natCast_self]
          _ = 0 := zero_mul _
      ext
      · change (1 + (p : ZMod (p ^ 3)) ^ 2) * (e.1 + 1) =
            ((1 + (p : ZMod (p ^ 3)) ^ 2) * e.1) + ((1 + p ^ 2 : ℕ) : ZMod (p ^ 3))
        push_cast
        ring
      · rfl)

private lemma leftActionHom_normalFormMap_zero (p : ℕ) [Fact p.Prime]
    (e : ZMod (p ^ 3) × ZMod p) :
    leftActionHom p (normalFormMap p e) (0, 0) = e := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Fact (1 < p ^ 3) := ⟨Nat.one_lt_pow (by decide) hp.one_lt⟩
  rw [normalFormMap_def, map_mul, map_pow, map_pow]
  simp only [leftActionHom, liftHom_σ₁, liftHom_σ₂, Equiv.Perm.mul_apply,
    permL₂_pow_apply, permL₁_pow_apply]
  ext <;> simp

/-- For prime $p$, `TenthP4Group.normalFormMap` is injective. -/
theorem normalFormMap_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (normalFormMap p) := by
  intro e e' h
  calc e = leftActionHom p (normalFormMap p e) (0, 0) :=
        (leftActionHom_normalFormMap_zero p e).symm
    _ = leftActionHom p (normalFormMap p e') (0, 0) := by rw [h]
    _ = e' := leftActionHom_normalFormMap_zero p e'

/-- For prime $p$, `TenthP4Group.normalFormMap` is surjective. -/
theorem normalFormMap_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (normalFormMap p) := by
  have hp : p.Prime := Fact.out
  have hp3_pos : 0 < p ^ 3 := pow_pos hp.pos 3
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨hp3_pos.ne'⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Fact (1 < p ^ 3) := ⟨Nat.one_lt_pow (by decide) hp.one_lt⟩
  let S : Set (TenthP4Group p) := Set.range (normalFormMap p)
  have hmul₁ : ∀ g ∈ S, σ₁ p * g ∈ S := by
    rintro _ ⟨e, rfl⟩
    refine ⟨(e.1 + 1, e.2), ?_⟩
    rw [normalFormMap_def, normalFormMap_def, add_comm e.1 1,
      pow_val_add_of_pow_eq_one (σ₁_pow_p_cube p), ZMod.val_one, pow_one, mul_assoc]
  have hmul₂ : ∀ g ∈ S, σ₂ p * g ∈ S := by
    rintro _ ⟨e, rfl⟩
    refine ⟨(((e.1.val * (1 + p ^ 2) : ℕ) : ZMod (p ^ 3)), e.2 + 1), ?_⟩
    rw [normalFormMap_def, normalFormMap_def, ZMod.val_natCast,
      pow_mod_eq_of_pow_eq_one (σ₁_pow_p_cube p),
      pow_val_add_of_pow_eq_one (σ₂_pow_p p), ZMod.val_one, pow_one]
    have hpow₂ : (σ₂ p) ^ e.2.val * σ₂ p = σ₂ p * (σ₂ p) ^ e.2.val := by
      rw [← pow_succ, ← pow_succ']
    calc (σ₁ p) ^ (e.1.val * (1 + p ^ 2)) * ((σ₂ p) ^ e.2.val * σ₂ p)
        = ((σ₁ p) ^ (e.1.val * (1 + p ^ 2)) * σ₂ p) * (σ₂ p) ^ e.2.val := by
            rw [hpow₂, mul_assoc]
      _ = (σ₂ p * (σ₁ p) ^ e.1.val) * (σ₂ p) ^ e.2.val := by rw [← σ₂_mul_σ₁_pow_mul]
      _ = σ₂ p * ((σ₁ p) ^ e.1.val * (σ₂ p) ^ e.2.val) := by rw [mul_assoc]
  have hiter : ∀ {u : TenthP4Group p}, (∀ g ∈ S, u * g ∈ S) →
      ∀ (k : ℕ) {g : TenthP4Group p}, g ∈ S → u ^ k * g ∈ S := by
    intro u hu k
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      rw [pow_succ', mul_assoc]
      exact hu _ (ih hg)
  let H : Subgroup (TenthP4Group p) :=
    { carrier := { x | ∀ g ∈ S, x * g ∈ S ∧ x⁻¹ * g ∈ S }
      one_mem' := fun g hg => ⟨by simpa using hg, by simpa using hg⟩
      mul_mem' := fun {x y} hx hy g hg => by
        refine ⟨?_, ?_⟩
        · rw [mul_assoc]; exact (hx _ (hy g hg).1).1
        · rw [mul_inv_rev, mul_assoc]; exact (hy _ (hx g hg).2).2
      inv_mem' := fun {x} hx g hg => by simpa only [inv_inv, and_comm] using hx g hg }
  have hgenH : ∀ j : Fin 2, PresentedGroup.of j ∈ H := by
    intro j
    fin_cases j
    · change σ₁ p ∈ H
      intro g hg
      have hinv : (σ₁ p)⁻¹ = (σ₁ p) ^ (p ^ 3 - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hp3_pos, σ₁_pow_p_cube]
      exact ⟨hmul₁ g hg, hinv ▸ hiter hmul₁ (p ^ 3 - 1) hg⟩
    · change σ₂ p ∈ H
      intro g hg
      have hinv : (σ₂ p)⁻¹ = (σ₂ p) ^ (p - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hp.pos, σ₂_pow_p]
      exact ⟨hmul₂ g hg, hinv ▸ hiter hmul₂ (p - 1) hg⟩
  intro x
  have hxH : x ∈ H := PresentedGroup.generated_by _ H hgenH x
  have h1S : (1 : TenthP4Group p) ∈ S := ⟨(0, 0), normalFormMap_zero p⟩
  have hxS : x * 1 ∈ S := (hxH 1 h1S).1
  rw [mul_one] at hxS
  exact hxS

/-- Normal-form equivalence $\mathbb{Z}/p^3\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z} \simeq
\text{TenthP4Group } p$ for prime $p$. -/
@[expose] noncomputable def normalFormEquiv (p : ℕ) [Fact p.Prime] :
    (ZMod (p ^ 3) × ZMod p) ≃ TenthP4Group p :=
  Equiv.ofBijective (normalFormMap p) ⟨normalFormMap_injective p, normalFormMap_surjective p⟩

@[simp, grind =] theorem normalFormEquiv_apply (p : ℕ) [Fact p.Prime]
    (e : ZMod (p ^ 3) × ZMod p) :
    normalFormEquiv p e = (σ₁ p) ^ e.1.val * (σ₂ p) ^ e.2.val := rfl

instance instFinite (p : ℕ) [Fact p.Prime] : Finite (TenthP4Group p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨(pow_pos hp.pos 3).ne'⟩
  exact Finite.of_equiv _ (normalFormEquiv p)

/-- For prime $p$, `TenthP4Group p` has cardinality $p^4$. -/
@[simp] theorem natCard (p : ℕ) [Fact p.Prime] : Nat.card (TenthP4Group p) = p ^ 4 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨(pow_pos hp.pos 3).ne'⟩
  rw [← Nat.card_congr (normalFormEquiv p), Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  ring

/-- For prime $p$, `TenthP4Group p` is a $p$-group. -/
theorem isPGroup (p : ℕ) [Fact p.Prime] : IsPGroup p (TenthP4Group p) :=
  IsPGroup.of_card (natCard p)

/-- For prime $p$, `TenthP4Group p` is non-abelian. -/
theorem not_isMulCommutative (p : ℕ) [Fact p.Prime] : ¬ IsMulCommutative (TenthP4Group p) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : 1 + p ^ 2 < p ^ 3 := by nlinarith
  have h1ne : p ^ 3 ≠ 1 := (Nat.one_lt_pow (by decide) hp.one_lt).ne'
  have hp1ne : p ≠ 1 := hp.ne_one
  intro hcomm
  have h21 : σ₂ p * σ₁ p = σ₁ p * σ₂ p := @mul_comm _ ⟨hcomm.is_comm.comm⟩ (σ₂ p) (σ₁ p)
  have heq : normalFormMap p (((1 + p ^ 2 : ℕ) : ZMod (p ^ 3)), 1) = normalFormMap p (1, 1) := by
    rw [normalFormMap_def, normalFormMap_def, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
      ZMod.val_one'' h1ne, ZMod.val_one'' hp1ne, pow_one, pow_one, ← σ₂_mul_σ₁, h21]
  have hinj := congrArg Prod.fst (normalFormMap_injective p heq)
  have hval := congrArg ZMod.val hinj
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_one'' h1ne] at hval
  have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
  omega

/-- For prime $p$, the central generator $\sigma_4 = \sigma_1^{p^2}$ has order $p$ in
`TenthP4Group p`. -/
@[simp] theorem orderOf_σ₄ (p : ℕ) [Fact p.Prime] : orderOf (σ₄ p) = p := by
  have hp : p.Prime := Fact.out
  have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
  have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
  refine orderOf_eq_prime (σ₄_pow_p p) ?_
  intro h1
  have heq : normalFormMap p ((p ^ 2 : ℕ), 0) = normalFormMap p (0, 0) := by
    rw [normalFormMap_def, normalFormMap_def, ZMod.val_zero, pow_zero, mul_one, ZMod.val_zero,
      pow_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← σ₄_def, h1, mul_one]
  have hval := congrArg (fun e => e.1.val) (normalFormMap_injective p heq)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hval
  omega

/-- Canonical projection homomorphism from `TenthP4Group p` onto `DegreeP3Group p 0 1`
sending $\sigma_1 \mapsto \sigma_1$, $\sigma_2 \mapsto \sigma_2$, $\sigma_3 \mapsto \sigma_3$,
and $\sigma_4 \mapsto 1$. -/
@[expose] def toDegreeP3Hom (p : ℕ) [Fact p.Prime] :
    TenthP4Group p →* DegreeP3Group p 0 1 :=
  liftHom (DegreeP3Group.σ₁ p 0 1) (DegreeP3Group.σ₂ p 0 1)
    (by
      have hp : p.Prime := Fact.out
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      rw [show p ^ 3 = p * p ^ 2 by ring, pow_mul, DegreeP3Group.σ₁_pow_p, ZMod.val_one,
        pow_one, sq, pow_mul, DegreeP3Group.σ₃_pow_p, one_pow])
    (DegreeP3Group.σ₂_pow_p p 0 1)
    (by
      have hp : p.Prime := Fact.out
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      have hsq : (DegreeP3Group.σ₁ p 0 1) ^ (p ^ 2) = 1 := by
        rw [sq, pow_mul, DegreeP3Group.σ₁_pow_p, ZMod.val_one, pow_one, DegreeP3Group.σ₃_pow_p]
      rw [DegreeP3Group.σ₂_mul_σ₁, ZMod.val_zero, pow_zero, mul_one,
        pow_add, pow_one, hsq, mul_one])

@[simp, grind =] theorem toDegreeP3Hom_σ₁ (p : ℕ) [Fact p.Prime] :
    toDegreeP3Hom p (σ₁ p) = DegreeP3Group.σ₁ p 0 1 := by
  change liftHom (DegreeP3Group.σ₁ p 0 1) (DegreeP3Group.σ₂ p 0 1) _ _ _ (σ₁ p) = _
  exact liftHom_σ₁ _ _ _ _ _

@[simp, grind =] theorem toDegreeP3Hom_σ₂ (p : ℕ) [Fact p.Prime] :
    toDegreeP3Hom p (σ₂ p) = DegreeP3Group.σ₂ p 0 1 := by
  change liftHom (DegreeP3Group.σ₁ p 0 1) (DegreeP3Group.σ₂ p 0 1) _ _ _ (σ₂ p) = _
  exact liftHom_σ₂ _ _ _ _ _

@[simp, grind =] theorem toDegreeP3Hom_σ₃ (p : ℕ) [Fact p.Prime] :
    toDegreeP3Hom p (σ₃ p) = DegreeP3Group.σ₃ p 0 1 := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  rw [σ₃_def, map_pow, toDegreeP3Hom_σ₁, DegreeP3Group.σ₁_pow_p, ZMod.val_one, pow_one]

@[simp, grind =] theorem toDegreeP3Hom_σ₄ (p : ℕ) [Fact p.Prime] :
    toDegreeP3Hom p (σ₄ p) = 1 := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  rw [σ₄_def, map_pow, toDegreeP3Hom_σ₁, sq, pow_mul,
    DegreeP3Group.σ₁_pow_p, ZMod.val_one, pow_one, DegreeP3Group.σ₃_pow_p]

/-- Canonical quotient isomorphism
`TenthP4Group p ⧸ Subgroup.zpowers (σ₄ p) ≃* DegreeP3Group p 0 1` sending `mk σ₁ ↦ σ₁`,
`mk σ₂ ↦ σ₂`, and `mk σ₃ ↦ σ₃`. -/
@[expose] def quotientZPowersσ₄MulEquiv (p : ℕ) [Fact p.Prime] :
    (TenthP4Group p ⧸ Subgroup.zpowers (σ₄ p)) ≃* DegreeP3Group p 0 1 := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let N := Subgroup.zpowers (σ₄ p)
  let fwd : (TenthP4Group p ⧸ N) →* DegreeP3Group p 0 1 :=
    QuotientGroup.lift N (toDegreeP3Hom p) (by
      intro x hx
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      simp)
  have hmk4 : (QuotientGroup.mk' N) (σ₄ p) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  let bwd : DegreeP3Group p 0 1 →* (TenthP4Group p ⧸ N) :=
    DegreeP3Group.liftHom
      (QuotientGroup.mk' N (σ₁ p))
      (QuotientGroup.mk' N (σ₂ p))
      (QuotientGroup.mk' N (σ₃ p))
      (by rw [← map_pow, ← σ₃_def, ZMod.val_one, pow_one])
      (by rw [← map_pow, σ₂_pow_p, map_one])
      (by rw [← map_pow, σ₃_pow_p, hmk4])
      (by rw [← map_mul, ← map_mul, σ₃_mul_σ₁])
      (by rw [← map_mul, ← map_mul, σ₃_mul_σ₂])
      (by rw [← map_mul, σ₂_mul_σ₁_eq_mul_σ₄, map_mul, map_mul, hmk4, mul_one,
            ZMod.val_zero, pow_zero, mul_one])
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · apply QuotientGroup.monoidHom_ext
    apply hom_ext
    · change bwd (fwd (QuotientGroup.mk (σ₁ p))) = QuotientGroup.mk (σ₁ p)
      simp [fwd, bwd]
    · change bwd (fwd (QuotientGroup.mk (σ₂ p))) = QuotientGroup.mk (σ₂ p)
      simp [fwd, bwd]
  · ext <;> simp [fwd, bwd]

@[simp, grind =] theorem quotientZPowersσ₄MulEquiv_mk_σ₁ (p : ℕ) [Fact p.Prime] :
    quotientZPowersσ₄MulEquiv p (QuotientGroup.mk (σ₁ p)) = DegreeP3Group.σ₁ p 0 1 := rfl

@[simp, grind =] theorem quotientZPowersσ₄MulEquiv_mk_σ₂ (p : ℕ) [Fact p.Prime] :
    quotientZPowersσ₄MulEquiv p (QuotientGroup.mk (σ₂ p)) = DegreeP3Group.σ₂ p 0 1 := rfl

@[simp, grind =] theorem quotientZPowersσ₄MulEquiv_mk_σ₃ (p : ℕ) [Fact p.Prime] :
    quotientZPowersσ₄MulEquiv p (QuotientGroup.mk (σ₃ p)) = DegreeP3Group.σ₃ p 0 1 := by
  change toDegreeP3Hom p (σ₃ p) = DegreeP3Group.σ₃ p 0 1
  exact toDegreeP3Hom_σ₃ p

@[simp, grind =] theorem quotientZPowersσ₄MulEquiv_mk_σ₄ (p : ℕ) [Fact p.Prime] :
    quotientZPowersσ₄MulEquiv p (QuotientGroup.mk (σ₄ p)) = 1 := by
  change toDegreeP3Hom p (σ₄ p) = 1
  exact toDegreeP3Hom_σ₄ p

/-- Recognition isomorphism `TenthP4Group p ≃* G` for any group $G$ of order $p^4$ generated by
$g_1, g_2$ satisfying $g_1^{p^3} = 1$, $g_2^p = 1$, and $g_2 g_1 = g_1^{1 + p^2} g_2$. -/
@[expose] noncomputable def mulEquivOfCardEq {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (g₁ g₂ : G) (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1)
    (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂)
    (hgen : Subgroup.closure {g₁, g₂} = ⊤) (hcard : Nat.card G = p ^ 4) :
    TenthP4Group p ≃* G :=
  let f : TenthP4Group p →* G := liftHom g₁ g₂ h₁ h₂ h₂₁
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨σ₁ p, liftHom_σ₁ _ _ _ _ _⟩
    · exact ⟨σ₂ p, liftHom_σ₂ _ _ _ _ _⟩
  have hfinG : Finite G := Finite.of_surjective f hsurj
  let _ := Fintype.ofFinite (TenthP4Group p)
  let _ := Fintype.ofFinite G
  have hcard' : Fintype.card (TenthP4Group p) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard, hcard]
  MulEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard'⟩)

@[simp, grind =] theorem mulEquivOfCardEq_σ₁ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (g₁ g₂ : G) (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1)
    (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂)
    (hgen : Subgroup.closure {g₁, g₂} = ⊤) (hcard : Nat.card G = p ^ 4) :
    mulEquivOfCardEq g₁ g₂ h₁ h₂ h₂₁ hgen hcard (σ₁ p) = g₁ := by
  change (liftHom (p := p) g₁ g₂ h₁ h₂ h₂₁) (σ₁ p) = g₁
  exact liftHom_σ₁ g₁ g₂ h₁ h₂ h₂₁

@[simp, grind =] theorem mulEquivOfCardEq_σ₂ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (g₁ g₂ : G) (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1)
    (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂)
    (hgen : Subgroup.closure {g₁, g₂} = ⊤) (hcard : Nat.card G = p ^ 4) :
    mulEquivOfCardEq g₁ g₂ h₁ h₂ h₂₁ hgen hcard (σ₂ p) = g₂ := by
  change (liftHom (p := p) g₁ g₂ h₁ h₂ h₂₁) (σ₂ p) = g₂
  exact liftHom_σ₂ g₁ g₂ h₁ h₂ h₂₁

@[simp, grind =] theorem mulEquivOfCardEq_σ₃ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (g₁ g₂ : G) (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1)
    (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂)
    (hgen : Subgroup.closure {g₁, g₂} = ⊤) (hcard : Nat.card G = p ^ 4) :
    mulEquivOfCardEq g₁ g₂ h₁ h₂ h₂₁ hgen hcard (σ₃ p) = g₁ ^ p := by
  rw [σ₃_def, map_pow, mulEquivOfCardEq_σ₁]

@[simp, grind =] theorem mulEquivOfCardEq_σ₄ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (g₁ g₂ : G) (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1)
    (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂)
    (hgen : Subgroup.closure {g₁, g₂} = ⊤) (hcard : Nat.card G = p ^ 4) :
    mulEquivOfCardEq g₁ g₂ h₁ h₂ h₂₁ hgen hcard (σ₄ p) = g₁ ^ (p ^ 2) := by
  rw [σ₄_def, map_pow, mulEquivOfCardEq_σ₁]

end TenthP4Group

/-! ### Four-Generator Presentation of $H$ (`TenthP4GroupFourGen`) -/

/-- Defining relators of the four-generator presentation of $H$: $\sigma_3 = \sigma_1^p$,
$\sigma_4 = \sigma_1^{p^2}$, $\sigma_1^{p^3} = 1$, $\sigma_2^p = 1$, and
$\sigma_2 \sigma_1 = \sigma_1^{1 + p^2} \sigma_2$. -/
@[expose] def tenthP4FourGenRels (p : ℕ) : Set (FreeGroup (Fin 4)) :=
  { FreeGroup.of 2 * ((FreeGroup.of 0) ^ p)⁻¹,
    FreeGroup.of 3 * ((FreeGroup.of 0) ^ (p ^ 2))⁻¹,
    (FreeGroup.of 0) ^ (p ^ 3),
    (FreeGroup.of 1) ^ p,
    FreeGroup.of 1 * FreeGroup.of 0 * ((FreeGroup.of 0) ^ (1 + p ^ 2) * FreeGroup.of 1)⁻¹ }

/-- Unfolding equation for `tenthP4FourGenRels`. -/
theorem tenthP4FourGenRels_def (p : ℕ) :
    tenthP4FourGenRels p =
      { FreeGroup.of 2 * ((FreeGroup.of 0) ^ p)⁻¹,
        FreeGroup.of 3 * ((FreeGroup.of 0) ^ (p ^ 2))⁻¹,
        (FreeGroup.of 0) ^ (p ^ 3),
        (FreeGroup.of 1) ^ p,
        FreeGroup.of 1 * FreeGroup.of 0 *
          ((FreeGroup.of 0) ^ (1 + p ^ 2) * FreeGroup.of 1)⁻¹ } := rfl

/-- Four-generator presented group $H$ of order $p^4$ on $\sigma_1, \sigma_2, \sigma_3,
\sigma_4$. -/
abbrev TenthP4GroupFourGen (p : ℕ) : Type := PresentedGroup (tenthP4FourGenRels p)

namespace TenthP4GroupFourGen

/-- First canonical generator $\sigma_1$ of `TenthP4GroupFourGen p`. -/
@[expose] def σ₁ (p : ℕ) : TenthP4GroupFourGen p := PresentedGroup.of 0

/-- Second canonical generator $\sigma_2$ of `TenthP4GroupFourGen p`. -/
@[expose] def σ₂ (p : ℕ) : TenthP4GroupFourGen p := PresentedGroup.of 1

/-- Third canonical generator $\sigma_3$ of `TenthP4GroupFourGen p`. -/
@[expose] def σ₃ (p : ℕ) : TenthP4GroupFourGen p := PresentedGroup.of 2

/-- Fourth canonical generator $\sigma_4$ of `TenthP4GroupFourGen p`. -/
@[expose] def σ₄ (p : ℕ) : TenthP4GroupFourGen p := PresentedGroup.of 3

/-- Unfolding equation for `TenthP4GroupFourGen.σ₁`. -/
theorem σ₁_def (p : ℕ) : σ₁ p = PresentedGroup.of 0 := rfl

/-- Unfolding equation for `TenthP4GroupFourGen.σ₂`. -/
theorem σ₂_def (p : ℕ) : σ₂ p = PresentedGroup.of 1 := rfl

/-- Unfolding equation for `TenthP4GroupFourGen.σ₃`. -/
theorem σ₃_def (p : ℕ) : σ₃ p = PresentedGroup.of 2 := rfl

/-- Unfolding equation for `TenthP4GroupFourGen.σ₄`. -/
theorem σ₄_def (p : ℕ) : σ₄ p = PresentedGroup.of 3 := rfl

/-- Defining relation $\sigma_3 = \sigma_1^p$ in `TenthP4GroupFourGen p`. -/
theorem σ₃_eq (p : ℕ) : σ₃ p = (σ₁ p) ^ p := by
  have h : PresentedGroup.mk (tenthP4FourGenRels p)
      (FreeGroup.of 2 * ((FreeGroup.of 0) ^ p)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [tenthP4FourGenRels_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $\sigma_4 = \sigma_1^{p^2}$ in `TenthP4GroupFourGen p`. -/
theorem σ₄_eq (p : ℕ) : σ₄ p = (σ₁ p) ^ (p ^ 2) := by
  have h : PresentedGroup.mk (tenthP4FourGenRels p)
      (FreeGroup.of 3 * ((FreeGroup.of 0) ^ (p ^ 2))⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [tenthP4FourGenRels_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Power relation $\sigma_1^{p^3} = 1$ in `TenthP4GroupFourGen p`. -/
@[simp] theorem σ₁_pow_p_cube (p : ℕ) : (σ₁ p) ^ (p ^ 3) = 1 := by
  have h : PresentedGroup.mk (tenthP4FourGenRels p) ((FreeGroup.of 0) ^ (p ^ 3)) = 1 :=
    PresentedGroup.one_of_mem (by simp [tenthP4FourGenRels_def])
  rw [map_pow] at h
  exact h

/-- Power relation $\sigma_2^p = 1$ in `TenthP4GroupFourGen p`. -/
@[simp] theorem σ₂_pow_p (p : ℕ) : (σ₂ p) ^ p = 1 := by
  have h : PresentedGroup.mk (tenthP4FourGenRels p) ((FreeGroup.of 1) ^ p) = 1 :=
    PresentedGroup.one_of_mem (by simp [tenthP4FourGenRels_def])
  rw [map_pow] at h
  exact h

/-- Commutation relation $\sigma_2 \sigma_1 = \sigma_1^{1 + p^2} \sigma_2$ in
`TenthP4GroupFourGen p`. -/
theorem σ₂_mul_σ₁ (p : ℕ) : σ₂ p * σ₁ p = (σ₁ p) ^ (1 + p ^ 2) * σ₂ p := by
  have h : PresentedGroup.mk (tenthP4FourGenRels p)
      (FreeGroup.of 1 * FreeGroup.of 0 *
        ((FreeGroup.of 0) ^ (1 + p ^ 2) * FreeGroup.of 1)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [tenthP4FourGenRels_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Universal homomorphism constructor out of `TenthP4GroupFourGen p`. -/
@[expose] def liftHom {p : ℕ} {G : Type*} [Group G] (g₁ g₂ g₃ g₄ : G)
    (h₃ : g₃ = g₁ ^ p) (h₄ : g₄ = g₁ ^ (p ^ 2))
    (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1) (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂) :
    TenthP4GroupFourGen p →* G :=
  PresentedGroup.toGroup (f := ![g₁, g₂, g₃, g₄]) (by
    intro r hr
    simp only [tenthP4FourGenRels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp [h₃]
    · simp [h₄]
    · simp [h₁]
    · simp [h₂]
    · simp [h₂₁])

@[simp, grind =] theorem liftHom_σ₁ {p : ℕ} {G : Type*} [Group G] (g₁ g₂ g₃ g₄ : G)
    (h₃ : g₃ = g₁ ^ p) (h₄ : g₄ = g₁ ^ (p ^ 2))
    (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1) (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂) :
    liftHom g₁ g₂ g₃ g₄ h₃ h₄ h₁ h₂ h₂₁ (σ₁ p) = g₁ :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem liftHom_σ₂ {p : ℕ} {G : Type*} [Group G] (g₁ g₂ g₃ g₄ : G)
    (h₃ : g₃ = g₁ ^ p) (h₄ : g₄ = g₁ ^ (p ^ 2))
    (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1) (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂) :
    liftHom g₁ g₂ g₃ g₄ h₃ h₄ h₁ h₂ h₂₁ (σ₂ p) = g₂ :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem liftHom_σ₃ {p : ℕ} {G : Type*} [Group G] (g₁ g₂ g₃ g₄ : G)
    (h₃ : g₃ = g₁ ^ p) (h₄ : g₄ = g₁ ^ (p ^ 2))
    (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1) (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂) :
    liftHom g₁ g₂ g₃ g₄ h₃ h₄ h₁ h₂ h₂₁ (σ₃ p) = g₃ :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem liftHom_σ₄ {p : ℕ} {G : Type*} [Group G] (g₁ g₂ g₃ g₄ : G)
    (h₃ : g₃ = g₁ ^ p) (h₄ : g₄ = g₁ ^ (p ^ 2))
    (h₁ : g₁ ^ (p ^ 3) = 1) (h₂ : g₂ ^ p = 1) (h₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂) :
    liftHom g₁ g₂ g₃ g₄ h₃ h₄ h₁ h₂ h₂₁ (σ₄ p) = g₄ :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms from `TenthP4GroupFourGen p` are equal if they agree on
$\sigma_1, \sigma_2, \sigma_3, \sigma_4$. -/
@[ext] theorem hom_ext {p : ℕ} {G : Type*} [Group G] {φ ψ : TenthP4GroupFourGen p →* G}
    (h₁ : φ (σ₁ p) = ψ (σ₁ p)) (h₂ : φ (σ₂ p) = ψ (σ₂ p))
    (h₃ : φ (σ₃ p) = ψ (σ₃ p)) (h₄ : φ (σ₄ p) = ψ (σ₄ p)) : φ = ψ := by
  ext x
  fin_cases x
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

end TenthP4GroupFourGen

/-- Canonical isomorphism `TenthP4Group p ≃* TenthP4GroupFourGen p` identifying the two-generator
and four-generator presentations of $H$. -/
@[expose] def tenthP4GroupEquivFourGen (p : ℕ) : TenthP4Group p ≃* TenthP4GroupFourGen p :=
  MonoidHom.toMulEquiv
    (TenthP4Group.liftHom (TenthP4GroupFourGen.σ₁ p) (TenthP4GroupFourGen.σ₂ p)
      (TenthP4GroupFourGen.σ₁_pow_p_cube p) (TenthP4GroupFourGen.σ₂_pow_p p)
      (TenthP4GroupFourGen.σ₂_mul_σ₁ p))
    (TenthP4GroupFourGen.liftHom (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
      (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p)
      (TenthP4Group.σ₃_def p) (TenthP4Group.σ₄_def p) (TenthP4Group.σ₁_pow_p_cube p)
      (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p))
    (by
      apply TenthP4Group.hom_ext
      · change (TenthP4GroupFourGen.liftHom (p := p) (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
            (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p) (TenthP4Group.σ₃_def p)
            (TenthP4Group.σ₄_def p) (TenthP4Group.σ₁_pow_p_cube p)
            (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p))
            ((TenthP4Group.liftHom (p := p) (TenthP4GroupFourGen.σ₁ p) (TenthP4GroupFourGen.σ₂ p)
              (TenthP4GroupFourGen.σ₁_pow_p_cube p) (TenthP4GroupFourGen.σ₂_pow_p p)
              (TenthP4GroupFourGen.σ₂_mul_σ₁ p)) (TenthP4Group.σ₁ p)) = TenthP4Group.σ₁ p
        rw [TenthP4Group.liftHom_σ₁, TenthP4GroupFourGen.liftHom_σ₁]
      · change (TenthP4GroupFourGen.liftHom (p := p) (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
            (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p) (TenthP4Group.σ₃_def p)
            (TenthP4Group.σ₄_def p) (TenthP4Group.σ₁_pow_p_cube p)
            (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p))
            ((TenthP4Group.liftHom (p := p) (TenthP4GroupFourGen.σ₁ p) (TenthP4GroupFourGen.σ₂ p)
              (TenthP4GroupFourGen.σ₁_pow_p_cube p) (TenthP4GroupFourGen.σ₂_pow_p p)
              (TenthP4GroupFourGen.σ₂_mul_σ₁ p)) (TenthP4Group.σ₂ p)) = TenthP4Group.σ₂ p
        rw [TenthP4Group.liftHom_σ₂, TenthP4GroupFourGen.liftHom_σ₂])
    (by
      apply TenthP4GroupFourGen.hom_ext
      · change (TenthP4Group.liftHom (p := p) (TenthP4GroupFourGen.σ₁ p) (TenthP4GroupFourGen.σ₂ p)
            (TenthP4GroupFourGen.σ₁_pow_p_cube p) (TenthP4GroupFourGen.σ₂_pow_p p)
            (TenthP4GroupFourGen.σ₂_mul_σ₁ p))
            ((TenthP4GroupFourGen.liftHom (p := p) (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
              (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p) (TenthP4Group.σ₃_def p)
              (TenthP4Group.σ₄_def p) (TenthP4Group.σ₁_pow_p_cube p)
              (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p)) (TenthP4GroupFourGen.σ₁ p)) =
          TenthP4GroupFourGen.σ₁ p
        rw [TenthP4GroupFourGen.liftHom_σ₁, TenthP4Group.liftHom_σ₁]
      · change (TenthP4Group.liftHom (p := p) (TenthP4GroupFourGen.σ₁ p) (TenthP4GroupFourGen.σ₂ p)
            (TenthP4GroupFourGen.σ₁_pow_p_cube p) (TenthP4GroupFourGen.σ₂_pow_p p)
            (TenthP4GroupFourGen.σ₂_mul_σ₁ p))
            ((TenthP4GroupFourGen.liftHom (p := p) (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
              (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p) (TenthP4Group.σ₃_def p)
              (TenthP4Group.σ₄_def p) (TenthP4Group.σ₁_pow_p_cube p)
              (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p)) (TenthP4GroupFourGen.σ₂ p)) =
          TenthP4GroupFourGen.σ₂ p
        rw [TenthP4GroupFourGen.liftHom_σ₂, TenthP4Group.liftHom_σ₂]
      · change (TenthP4Group.liftHom (p := p) (TenthP4GroupFourGen.σ₁ p) (TenthP4GroupFourGen.σ₂ p)
            (TenthP4GroupFourGen.σ₁_pow_p_cube p) (TenthP4GroupFourGen.σ₂_pow_p p)
            (TenthP4GroupFourGen.σ₂_mul_σ₁ p))
            ((TenthP4GroupFourGen.liftHom (p := p) (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
              (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p) (TenthP4Group.σ₃_def p)
              (TenthP4Group.σ₄_def p) (TenthP4Group.σ₁_pow_p_cube p)
              (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p)) (TenthP4GroupFourGen.σ₃ p)) =
          TenthP4GroupFourGen.σ₃ p
        rw [TenthP4GroupFourGen.liftHom_σ₃, TenthP4Group.σ₃_def, map_pow, TenthP4Group.liftHom_σ₁,
          TenthP4GroupFourGen.σ₃_eq]
      · change (TenthP4Group.liftHom (p := p) (TenthP4GroupFourGen.σ₁ p) (TenthP4GroupFourGen.σ₂ p)
            (TenthP4GroupFourGen.σ₁_pow_p_cube p) (TenthP4GroupFourGen.σ₂_pow_p p)
            (TenthP4GroupFourGen.σ₂_mul_σ₁ p))
            ((TenthP4GroupFourGen.liftHom (p := p) (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
              (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p) (TenthP4Group.σ₃_def p)
              (TenthP4Group.σ₄_def p) (TenthP4Group.σ₁_pow_p_cube p)
              (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p)) (TenthP4GroupFourGen.σ₄ p)) =
          TenthP4GroupFourGen.σ₄ p
        rw [TenthP4GroupFourGen.liftHom_σ₄, TenthP4Group.σ₄_def, map_pow, TenthP4Group.liftHom_σ₁,
          TenthP4GroupFourGen.σ₄_eq])

@[simp, grind =] theorem tenthP4GroupEquivFourGen_σ₁ (p : ℕ) :
    tenthP4GroupEquivFourGen p (TenthP4Group.σ₁ p) = TenthP4GroupFourGen.σ₁ p := by
  change (TenthP4Group.liftHom (p := p) (TenthP4GroupFourGen.σ₁ p) (TenthP4GroupFourGen.σ₂ p)
      (TenthP4GroupFourGen.σ₁_pow_p_cube p) (TenthP4GroupFourGen.σ₂_pow_p p)
      (TenthP4GroupFourGen.σ₂_mul_σ₁ p)) (TenthP4Group.σ₁ p) = TenthP4GroupFourGen.σ₁ p
  exact TenthP4Group.liftHom_σ₁ _ _ _ _ _

@[simp, grind =] theorem tenthP4GroupEquivFourGen_σ₂ (p : ℕ) :
    tenthP4GroupEquivFourGen p (TenthP4Group.σ₂ p) = TenthP4GroupFourGen.σ₂ p := by
  change (TenthP4Group.liftHom (p := p) (TenthP4GroupFourGen.σ₁ p) (TenthP4GroupFourGen.σ₂ p)
      (TenthP4GroupFourGen.σ₁_pow_p_cube p) (TenthP4GroupFourGen.σ₂_pow_p p)
      (TenthP4GroupFourGen.σ₂_mul_σ₁ p)) (TenthP4Group.σ₂ p) = TenthP4GroupFourGen.σ₂ p
  exact TenthP4Group.liftHom_σ₂ _ _ _ _ _

@[simp, grind =] theorem tenthP4GroupEquivFourGen_σ₃ (p : ℕ) :
    tenthP4GroupEquivFourGen p (TenthP4Group.σ₃ p) = TenthP4GroupFourGen.σ₃ p := by
  rw [TenthP4Group.σ₃_def, map_pow, tenthP4GroupEquivFourGen_σ₁, TenthP4GroupFourGen.σ₃_eq]

@[simp, grind =] theorem tenthP4GroupEquivFourGen_σ₄ (p : ℕ) :
    tenthP4GroupEquivFourGen p (TenthP4Group.σ₄ p) = TenthP4GroupFourGen.σ₄ p := by
  rw [TenthP4Group.σ₄_def, map_pow, tenthP4GroupEquivFourGen_σ₁, TenthP4GroupFourGen.σ₄_eq]

@[simp, grind =] theorem tenthP4GroupEquivFourGen_symm_σ₁ (p : ℕ) :
    (tenthP4GroupEquivFourGen p).symm (TenthP4GroupFourGen.σ₁ p) = TenthP4Group.σ₁ p := by
  change (TenthP4GroupFourGen.liftHom (p := p) (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
      (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p) (TenthP4Group.σ₃_def p) (TenthP4Group.σ₄_def p)
      (TenthP4Group.σ₁_pow_p_cube p) (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p))
      (TenthP4GroupFourGen.σ₁ p) = TenthP4Group.σ₁ p
  exact TenthP4GroupFourGen.liftHom_σ₁ _ _ _ _ _ _ _ _ _

@[simp, grind =] theorem tenthP4GroupEquivFourGen_symm_σ₂ (p : ℕ) :
    (tenthP4GroupEquivFourGen p).symm (TenthP4GroupFourGen.σ₂ p) = TenthP4Group.σ₂ p := by
  change (TenthP4GroupFourGen.liftHom (p := p) (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
      (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p) (TenthP4Group.σ₃_def p) (TenthP4Group.σ₄_def p)
      (TenthP4Group.σ₁_pow_p_cube p) (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p))
      (TenthP4GroupFourGen.σ₂ p) = TenthP4Group.σ₂ p
  exact TenthP4GroupFourGen.liftHom_σ₂ _ _ _ _ _ _ _ _ _

@[simp, grind =] theorem tenthP4GroupEquivFourGen_symm_σ₃ (p : ℕ) :
    (tenthP4GroupEquivFourGen p).symm (TenthP4GroupFourGen.σ₃ p) = TenthP4Group.σ₃ p := by
  change (TenthP4GroupFourGen.liftHom (p := p) (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
      (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p) (TenthP4Group.σ₃_def p) (TenthP4Group.σ₄_def p)
      (TenthP4Group.σ₁_pow_p_cube p) (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p))
      (TenthP4GroupFourGen.σ₃ p) = TenthP4Group.σ₃ p
  exact TenthP4GroupFourGen.liftHom_σ₃ _ _ _ _ _ _ _ _ _

@[simp, grind =] theorem tenthP4GroupEquivFourGen_symm_σ₄ (p : ℕ) :
    (tenthP4GroupEquivFourGen p).symm (TenthP4GroupFourGen.σ₄ p) = TenthP4Group.σ₄ p := by
  change (TenthP4GroupFourGen.liftHom (p := p) (TenthP4Group.σ₁ p) (TenthP4Group.σ₂ p)
      (TenthP4Group.σ₃ p) (TenthP4Group.σ₄ p) (TenthP4Group.σ₃_def p) (TenthP4Group.σ₄_def p)
      (TenthP4Group.σ₁_pow_p_cube p) (TenthP4Group.σ₂_pow_p p) (TenthP4Group.σ₂_mul_σ₁ p))
      (TenthP4GroupFourGen.σ₄ p) = TenthP4Group.σ₄ p
  exact TenthP4GroupFourGen.liftHom_σ₄ _ _ _ _ _ _ _ _ _

/-! ### Index-$p$ Normal Subgroup Bridge in `DegreeP4Group` -/

namespace DegreeP4Group

private def firstCoordHom (p : ℕ) (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ →* Multiplicative (ZMod p) :=
  liftHom (Multiplicative.ofAdd 1) 1 1 1
    (by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero, one_pow, one_pow,
        mul_one])
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)

private lemma closure_σ₂_σ₃_σ₄_eq_ker_firstCoordHom (p : ℕ) [Fact p.Prime]
    (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
      σ₄ p a₀ a₁ b₀ b₁ b₂ b₃} = (firstCoordHom p a₀ a₁ b₀ b₁ b₂ b₃).ker := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp [firstCoordHom, MonoidHom.mem_ker]
  · intro x hx
    rw [MonoidHom.mem_ker] at hx
    obtain ⟨e, rfl⟩ := normalFormMap_surjective p a₀ a₁ b₀ b₁ b₂ b₃ x
    have hfst : firstCoordHom p a₀ a₁ b₀ b₁ b₂ b₃ (normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ e) =
        Multiplicative.ofAdd e.1 := by
      rw [normalFormMap_def, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      simp only [firstCoordHom, liftHom_σ₁, liftHom_σ₂, liftHom_σ₃, liftHom_σ₄,
        one_pow, mul_one]
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hfst] at hx
    have he1 : e.1 = 0 := Multiplicative.ofAdd.injective hx
    rw [normalFormMap_def, he1, ZMod.val_zero, pow_zero, one_mul]
    have hmem₂ : σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ ∈
        Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
          σ₄ p a₀ a₁ b₀ b₁ b₂ b₃} := Subgroup.subset_closure (by simp)
    have hmem₃ : σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ ∈
        Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
          σ₄ p a₀ a₁ b₀ b₁ b₂ b₃} := Subgroup.subset_closure (by simp)
    have hmem₄ : σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ ∈
        Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
          σ₄ p a₀ a₁ b₀ b₁ b₂ b₃} := Subgroup.subset_closure (by simp)
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ hmem₂ _)
      (Subgroup.pow_mem _ hmem₃ _)) (Subgroup.pow_mem _ hmem₄ _)

/-- For prime $p$, the subgroup $\langle \sigma_2, \sigma_3, \sigma_4 \rangle$ is normal in
`DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃`. -/
theorem normal_closure_σ₂_σ₃_σ₄ (p : ℕ) [Fact p.Prime] (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) :
    (Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
      σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}).Normal := by
  rw [closure_σ₂_σ₃_σ₄_eq_ker_firstCoordHom]
  exact MonoidHom.normal_ker _

/-- For an odd prime $p$ and parameters satisfying $a_1 b_3 = 0$, the subgroup
$\langle \sigma_2, \sigma_3, \sigma_4 \rangle \le \text{DegreeP4Group } p\ a_0\ a_1\ b_0\ b_1\
b_2\ b_3$ is canonically isomorphic to `DegreeP3Group p 0 b₂` via
$\sigma_1 \mapsto \sigma_2$, $\sigma_2 \mapsto \sigma_3$, $\sigma_3 \mapsto \sigma_4$. -/
@[expose] noncomputable def degreeP3MulEquivClosureσ₂σ₃σ₄ {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) :
    DegreeP3Group p 0 b₂ ≃*
      Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
        σ₄ p a₀ a₁ b₀ b₁ b₂ b₃} :=
  let K := Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
    σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}
  let g₁ : K := ⟨σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
  let g₂ : K := ⟨σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
  let g₃ : K := ⟨σ₄ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
  let f : DegreeP3Group p 0 b₂ →* K :=
    DegreeP3Group.liftHom g₁ g₂ g₃
      (Subtype.ext (σ₂_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
      (Subtype.ext (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
      (Subtype.ext (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
      (Subtype.ext (σ₄_mul_σ₂ p a₀ a₁ b₀ b₁ b₂ b₃))
      (Subtype.ext (σ₄_mul_σ₃ p a₀ a₁ b₀ b₁ b₂ b₃))
      (Subtype.ext (by simp [g₁, g₂, g₃, σ₃_mul_σ₂]))
  have hbij : Function.Bijective f := by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      rw [MonoidHom.mem_ker] at hx
      obtain ⟨e, rfl⟩ := DegreeP3Group.normalFormMap_surjective p 0 b₂ x
      have hval : (f (DegreeP3Group.normalFormMap p 0 b₂ e) : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) =
          normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (0, e.1, e.2.1, e.2.2) := by
        rw [DegreeP3Group.normalFormMap_def, map_mul, map_mul, map_pow, map_pow, map_pow]
        simp only [f, DegreeP3Group.liftHom_σ₁, DegreeP3Group.liftHom_σ₂,
          DegreeP3Group.liftHom_σ₃, Subgroup.coe_mul, Subgroup.coe_pow]
        rw [normalFormMap_def, ZMod.val_zero, pow_zero, one_mul]
      have h1 : (f (DegreeP3Group.normalFormMap p 0 b₂ e) : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) =
          normalFormMap p a₀ a₁ b₀ b₁ b₂ b₃ (0, 0, 0, 0) := by
        rw [hx, Subgroup.coe_one, normalFormMap_zero]
      rw [hval] at h1
      have hinj := normalFormMap_injective hp hab h1
      have he₁ : e.1 = 0 := congrArg (fun t => t.2.1) hinj
      have he₂ : e.2.1 = 0 := congrArg (fun t => t.2.2.1) hinj
      have he₃ : e.2.2 = 0 := congrArg (fun t => t.2.2.2) hinj
      have he0 : e = (0, 0, 0) := by ext <;> simp [he₁, he₂, he₃]
      rw [he0, DegreeP3Group.normalFormMap_zero, Subgroup.mem_bot]
    · intro ⟨y, hy⟩
      have hsub : K ≤ (MonoidHom.comp K.subtype f).range := by
        rw [Subgroup.closure_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨DegreeP3Group.σ₁ p 0 b₂, by simp [f, g₁]⟩
        · exact ⟨DegreeP3Group.σ₂ p 0 b₂, by simp [f, g₂]⟩
        · exact ⟨DegreeP3Group.σ₃ p 0 b₂, by simp [f, g₃]⟩
      obtain ⟨x, hx⟩ := hsub hy
      exact ⟨x, Subtype.ext hx⟩
  MulEquiv.ofBijective f hbij

private lemma degreeP3MulEquivClosureσ₂σ₃σ₄_apply {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) (x : DegreeP3Group p 0 b₂) :
    ((degreeP3MulEquivClosureσ₂σ₃σ₄ hp hab x :
      Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
        σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}) : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) =
      DegreeP3Group.liftHom (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)
        (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)
        (σ₂_pow_p p a₀ a₁ b₀ b₁ b₂ b₃)
        (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃)
        (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃)
        (σ₄_mul_σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)
        (σ₄_mul_σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)
        (by simp [σ₃_mul_σ₂]) x := by
  let K := Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
    σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}
  let φ : DegreeP3Group p 0 b₂ →* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ :=
    MonoidHom.comp K.subtype (degreeP3MulEquivClosureσ₂σ₃σ₄ hp hab).toMonoidHom
  have heq : φ = DegreeP3Group.liftHom (σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) (σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)
      (σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) (σ₂_pow_p p a₀ a₁ b₀ b₁ b₂ b₃)
      (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃) (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃)
      (σ₄_mul_σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) (σ₄_mul_σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)
      (by simp [σ₃_mul_σ₂]) := by
    apply DegreeP3Group.hom_ext
    · change ((DegreeP3Group.liftHom (p := p) (a₀ := 0) (a₁ := b₂) (G := K)
          ⟨σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
          ⟨σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
          ⟨σ₄ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
          (Subtype.ext (σ₂_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₄_mul_σ₂ p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₄_mul_σ₃ p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (by simp [σ₃_mul_σ₂])) (DegreeP3Group.σ₁ p 0 b₂) : K) :
        DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) = _
      rw [DegreeP3Group.liftHom_σ₁, DegreeP3Group.liftHom_σ₁]
    · change ((DegreeP3Group.liftHom (p := p) (a₀ := 0) (a₁ := b₂) (G := K)
          ⟨σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
          ⟨σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
          ⟨σ₄ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
          (Subtype.ext (σ₂_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₄_mul_σ₂ p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₄_mul_σ₃ p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (by simp [σ₃_mul_σ₂])) (DegreeP3Group.σ₂ p 0 b₂) : K) :
        DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) = _
      rw [DegreeP3Group.liftHom_σ₂, DegreeP3Group.liftHom_σ₂]
    · change ((DegreeP3Group.liftHom (p := p) (a₀ := 0) (a₁ := b₂) (G := K)
          ⟨σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
          ⟨σ₃ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
          ⟨σ₄ p a₀ a₁ b₀ b₁ b₂ b₃, Subgroup.subset_closure (by simp)⟩
          (Subtype.ext (σ₂_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₃_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₄_pow_p p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₄_mul_σ₂ p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (σ₄_mul_σ₃ p a₀ a₁ b₀ b₁ b₂ b₃))
          (Subtype.ext (by simp [σ₃_mul_σ₂])) (DegreeP3Group.σ₃ p 0 b₂) : K) :
        DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) = _
      rw [DegreeP3Group.liftHom_σ₃, DegreeP3Group.liftHom_σ₃]
  exact DFunLike.congr_fun heq x

@[simp, grind =] theorem degreeP3MulEquivClosureσ₂σ₃σ₄_σ₁ {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) :
    ((degreeP3MulEquivClosureσ₂σ₃σ₄ hp hab (DegreeP3Group.σ₁ p 0 b₂) :
      Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
        σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}) : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) =
      σ₂ p a₀ a₁ b₀ b₁ b₂ b₃ := by
  rw [degreeP3MulEquivClosureσ₂σ₃σ₄_apply, DegreeP3Group.liftHom_σ₁]

@[simp, grind =] theorem degreeP3MulEquivClosureσ₂σ₃σ₄_σ₂ {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) :
    ((degreeP3MulEquivClosureσ₂σ₃σ₄ hp hab (DegreeP3Group.σ₂ p 0 b₂) :
      Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
        σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}) : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) =
      σ₃ p a₀ a₁ b₀ b₁ b₂ b₃ := by
  rw [degreeP3MulEquivClosureσ₂σ₃σ₄_apply, DegreeP3Group.liftHom_σ₂]

@[simp, grind =] theorem degreeP3MulEquivClosureσ₂σ₃σ₄_σ₃ {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) :
    ((degreeP3MulEquivClosureσ₂σ₃σ₄ hp hab (DegreeP3Group.σ₃ p 0 b₂) :
      Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
        σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}) : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) =
      σ₄ p a₀ a₁ b₀ b₁ b₂ b₃ := by
  rw [degreeP3MulEquivClosureσ₂σ₃σ₄_apply, DegreeP3Group.liftHom_σ₃]

/-- For an odd prime $p$ and $a_1 b_3 = 0$, the normal subgroup
$\langle \sigma_2, \sigma_3, \sigma_4 \rangle \le \text{DegreeP4Group}$ has cardinality $p^3$. -/
@[simp] theorem natCard_closure_σ₂_σ₃_σ₄ {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) :
    Nat.card (Subgroup.closure {σ₂ p a₀ a₁ b₀ b₁ b₂ b₃, σ₃ p a₀ a₁ b₀ b₁ b₂ b₃,
      σ₄ p a₀ a₁ b₀ b₁ b₂ b₃}) = p ^ 3 := by
  rw [← Nat.card_congr (degreeP3MulEquivClosureσ₂σ₃σ₄ hp hab).toEquiv, DegreeP3Group.natCard]

end DegreeP4Group

end Papers.arxiv_2403_02442
