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
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.PresentedGroup

/-!
# Degree-$p^3$ Group Presentations $G_{\vec{a}}$

This module formalizes the finite $p$-group presentation $G_{\vec{a}}$ of order $p^3$ ($p$ prime,
with non-cyclicity for $p > 2$) under standard Lean axioms, together with shared finite-group
and modular-arithmetic helper lemmas.

## Main declarations

- `Papers.arxiv_2403_02442.degreeP3Rels`, `Papers.arxiv_2403_02442.DegreeP3Group`:
  three-generator presentation $G_{\vec{a}}$ of order $p^3$ with generator unfolding lemmas
  (`DegreeP3Group.σ₁_def`, `DegreeP3Group.σ₂_def`, `DegreeP3Group.σ₃_def`).
- `Papers.arxiv_2403_02442.IsTable2Param`: parameter predicate for the four non-cyclic groups
  of order $p^3$.

## Source correspondence

- `GaloisResearchPaper.tex`:
  - Section 2, equation (1) and Table 2 (lines 113--135): $G_{\vec{a}}$ (`DegreeP3Group`) and
    `IsTable2Param`.
-/

public section

namespace Papers.arxiv_2403_02442

/-! ### Shared Arithmetic & Group Helpers -/

lemma pow_mod_eq_of_pow_eq_one {G : Type*} [Group G] {g : G} {n : ℕ}
    (hg : g ^ n = 1) (k : ℕ) : g ^ (k % n) = g ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, hg, one_pow, one_mul]

lemma pow_val_add_of_pow_eq_one {G : Type*} [Group G] {g : G} {m : ℕ} [NeZero m]
    (hg : g ^ m = 1) (a b : ZMod m) : g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  have hmod : g ^ ((a.val + b.val) % m) = g ^ (a.val + b.val) :=
    pow_mod_eq_of_pow_eq_one hg (a.val + b.val)
  rw [ZMod.val_add, hmod, pow_add]

lemma zmod_val_add_one_eq_of_ne {p : ℕ} [Fact (1 < p)] {e : ZMod p}
    (he : e + 1 ≠ 0) : (e + 1).val = e.val + 1 := by
  have hlt : e.val < p := e.val_lt
  have hne : e.val + 1 ≠ p := by
    intro h
    apply he
    calc e + 1 = (e.val : ZMod p) + 1 := by rw [ZMod.natCast_zmod_val]
      _ = ((e.val + 1 : ℕ) : ZMod p) := by push_cast; rfl
      _ = (p : ZMod p) := by rw [h]
      _ = 0 := ZMod.natCast_self p
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]

lemma zmod_val_eq_pred_of_add_one_eq_zero {p : ℕ} [Fact (1 < p)] {e : ZMod p}
    (he : e + 1 = 0) : e.val + 1 = p := by
  have hlt : e.val < p := e.val_lt
  by_contra hne
  have hval : (e + 1).val = e.val + 1 := by
    rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
  rw [he, ZMod.val_zero] at hval
  omega

/-- Construct a group isomorphism from a surjective homomorphism between finite groups of equal
cardinality. -/
noncomputable def mulEquivOfSurjectiveOfCardEq {G H : Type*} [Group G] [Group H]
    [Finite G] (f : G →* H) (hsurj : Function.Surjective f)
    (hcard : Nat.card G = Nat.card H) : G ≃* H := by
  have : Finite H := Finite.of_surjective f hsurj
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact MulEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩)

lemma zmod_cycle_indicator_sum {p : ℕ} {A : Type*} [AddCommMonoid A]
    (e : ZMod p) (b : A) :
    ∀ k ≤ p, (Finset.range k).sum (fun j : ℕ => if e + (j : ZMod p) + 1 = 0 then b else 0) =
      if ∃ j < k, e + (j : ZMod p) + 1 = 0 then b else 0 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    by_cases hex : ∃ j < k, e + (j : ZMod p) + 1 = 0
    · obtain ⟨j₀, hj₀lt, hj₀eq⟩ := hex
      have hex_true : ∃ j < k, e + (j : ZMod p) + 1 = 0 := ⟨j₀, hj₀lt, hj₀eq⟩
      have hcur : e + (k : ZMod p) + 1 ≠ 0 := by
        intro hkeq
        have hsub : (k : ZMod p) - (j₀ : ZMod p) = 0 := by
          calc (k : ZMod p) - (j₀ : ZMod p)
              = (e + (k : ZMod p) + 1) - (e + (j₀ : ZMod p) + 1) := by ring
            _ = 0 - 0 := by rw [hkeq, hj₀eq]
            _ = 0 := sub_zero 0
        have hcast : ((k - j₀ : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub (by omega), hsub]
        have hdvd : p ∣ k - j₀ := (ZMod.natCast_eq_zero_iff _ _).mp hcast
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hex' : ∃ j < k + 1, e + (j : ZMod p) + 1 = 0 := ⟨j₀, by omega, hj₀eq⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hex_true),
        ite_eq_right_of_eq_false _ _ (eq_false hcur),
        ite_eq_left_of_eq_true _ _ (eq_true hex'), add_zero]
    · by_cases hcur : e + (k : ZMod p) + 1 = 0
      · have hex' : ∃ j < k + 1, e + (j : ZMod p) + 1 = 0 := ⟨k, by omega, hcur⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hex),
          ite_eq_left_of_eq_true _ _ (eq_true hcur),
          ite_eq_left_of_eq_true _ _ (eq_true hex'), zero_add]
      · have hex' : ¬ ∃ j < k + 1, e + (j : ZMod p) + 1 = 0 := by
          rintro ⟨j, hjlt, hjeq⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hlt | rfl
          · exact hex ⟨j, hlt, hjeq⟩
          · exact hcur hjeq
        rw [ite_eq_right_of_eq_false _ _ (eq_false hex),
          ite_eq_right_of_eq_false _ _ (eq_false hcur),
          ite_eq_right_of_eq_false _ _ (eq_false hex'), add_zero]

lemma zmod_cycle_hit_full {p : ℕ} [Fact p.Prime] (e : ZMod p) :
    ∃ j < p, e + (j : ZMod p) + 1 = 0 := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  refine ⟨(-e - 1).val, (-e - 1).val_lt, ?_⟩
  rw [ZMod.natCast_zmod_val]
  ring

lemma dvd_choose_two_of_odd {p : ℕ} (hp : Odd p) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd hp odd_one).two_dvd]
  exact dvd_mul_right p _

lemma mul_pow_of_comm_central {G : Type*} [Group G] {u v w : G}
    (hvu : v * u = u * v * w) (hwc : ∀ x : G, ∀ m : ℕ, w ^ m * x = x * w ^ m) :
    ∀ n : ℕ, (u * v) ^ n = u ^ n * v ^ n * w ^ n.choose 2 := by
  have hvn_u : ∀ k : ℕ, v ^ k * u = u * v ^ k * w ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc v ^ (k + 1) * u = v ^ k * (v * u) := by rw [pow_succ, mul_assoc]
        _ = (v ^ k * u) * v * w := by rw [hvu]; simp only [mul_assoc]
        _ = (u * v ^ k * w ^ k) * v * w := by rw [ih]
        _ = u * v ^ (k + 1) * w ^ (k + 1) := by
              rw [pow_succ, pow_succ]
              simp only [mul_assoc, hwc v k]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc (u * v) ^ (n + 1) = (u * v) ^ n * (u * v) := by rw [pow_succ]
      _ = u ^ n * v ^ n * w ^ n.choose 2 * (u * v) := by rw [ih]
      _ = u ^ n * (v ^ n * u) * v * w ^ n.choose 2 := by
            simp only [mul_assoc, hwc (u * v) (n.choose 2)]
      _ = u ^ n * (u * v ^ n * w ^ n) * v * w ^ n.choose 2 := by rw [hvn_u n]
      _ = (u ^ n * u) * (v ^ n * v) * (w ^ n * w ^ n.choose 2) := by
            simp only [mul_assoc, hwc v n]
      _ = u ^ (n + 1) * v ^ (n + 1) * w ^ (n + 1).choose 2 := by
            rw [← pow_succ, ← pow_succ, ← pow_add,
              Nat.choose_succ_succ' n 1, Nat.choose_one_right]

/-! ### Degree-$p^3$ Group Presentation $G_{\vec{a}}$ -/

/-- Defining relators of $G_{\vec{a}}$ on `FreeGroup (Fin 3)` for
$a_0, a_1 \in \mathbb{Z}/p\mathbb{Z}$: $\sigma_1^p = \sigma_3^{a_1}$, $\sigma_2^p = 1$,
$\sigma_3^p = 1$, $\sigma_3 \sigma_1 = \sigma_1 \sigma_3$,
$\sigma_3 \sigma_2 = \sigma_2 \sigma_3$, and
$\sigma_2 \sigma_1 = \sigma_1 \sigma_2 \sigma_3^{a_0}$. -/
@[expose] def degreeP3Rels (p : ℕ) (a₀ a₁ : ZMod p) : Set (FreeGroup (Fin 3)) :=
  { (FreeGroup.of 0) ^ p * ((FreeGroup.of 2) ^ a₁.val)⁻¹,
    (FreeGroup.of 1) ^ p,
    (FreeGroup.of 2) ^ p,
    FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 0 * FreeGroup.of 2)⁻¹,
    FreeGroup.of 2 * FreeGroup.of 1 * (FreeGroup.of 1 * FreeGroup.of 2)⁻¹,
    FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 2) ^ a₀.val)⁻¹ }

/-- Unfolding equation for `degreeP3Rels`. -/
theorem degreeP3Rels_def (p : ℕ) (a₀ a₁ : ZMod p) :
    degreeP3Rels p a₀ a₁ =
      { (FreeGroup.of 0) ^ p * ((FreeGroup.of 2) ^ a₁.val)⁻¹,
        (FreeGroup.of 1) ^ p,
        (FreeGroup.of 2) ^ p,
        FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 0 * FreeGroup.of 2)⁻¹,
        FreeGroup.of 2 * FreeGroup.of 1 * (FreeGroup.of 1 * FreeGroup.of 2)⁻¹,
        FreeGroup.of 1 * FreeGroup.of 0 *
          (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 2) ^ a₀.val)⁻¹ } := rfl

/-- The presented group $G_{\vec{a}}$ of order $p^3$ on three generators
$\sigma_1, \sigma_2, \sigma_3$. -/
abbrev DegreeP3Group (p : ℕ) (a₀ a₁ : ZMod p) : Type :=
  PresentedGroup (degreeP3Rels p a₀ a₁)

namespace DegreeP3Group

/-- First canonical generator $\sigma_1$ of `DegreeP3Group p a₀ a₁`. -/
@[expose] def σ₁ (p : ℕ) (a₀ a₁ : ZMod p) : DegreeP3Group p a₀ a₁ := PresentedGroup.of 0

/-- Second canonical generator $\sigma_2$ of `DegreeP3Group p a₀ a₁`. -/
@[expose] def σ₂ (p : ℕ) (a₀ a₁ : ZMod p) : DegreeP3Group p a₀ a₁ := PresentedGroup.of 1

/-- Third canonical generator $\sigma_3$ of `DegreeP3Group p a₀ a₁`. -/
@[expose] def σ₃ (p : ℕ) (a₀ a₁ : ZMod p) : DegreeP3Group p a₀ a₁ := PresentedGroup.of 2

/-- Unfolding equation for `DegreeP3Group.σ₁`. -/
theorem σ₁_def (p : ℕ) (a₀ a₁ : ZMod p) : σ₁ p a₀ a₁ = PresentedGroup.of 0 := rfl

/-- Unfolding equation for `DegreeP3Group.σ₂`. -/
theorem σ₂_def (p : ℕ) (a₀ a₁ : ZMod p) : σ₂ p a₀ a₁ = PresentedGroup.of 1 := rfl

/-- Unfolding equation for `DegreeP3Group.σ₃`. -/
theorem σ₃_def (p : ℕ) (a₀ a₁ : ZMod p) : σ₃ p a₀ a₁ = PresentedGroup.of 2 := rfl

/-- Power relation $\sigma_1^p = \sigma_3^{a_1}$ in `DegreeP3Group p a₀ a₁`. -/
theorem σ₁_pow_p (p : ℕ) (a₀ a₁ : ZMod p) :
    (σ₁ p a₀ a₁) ^ p = (σ₃ p a₀ a₁) ^ a₁.val := by
  have h : PresentedGroup.mk (degreeP3Rels p a₀ a₁)
      ((FreeGroup.of 0) ^ p * ((FreeGroup.of 2) ^ a₁.val)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP3Rels_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Power relation $\sigma_2^p = 1$ in `DegreeP3Group p a₀ a₁`. -/
@[simp] theorem σ₂_pow_p (p : ℕ) (a₀ a₁ : ZMod p) : (σ₂ p a₀ a₁) ^ p = 1 := by
  have h : PresentedGroup.mk (degreeP3Rels p a₀ a₁) ((FreeGroup.of 1) ^ p) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP3Rels_def])
  rw [map_pow] at h
  exact h

/-- Power relation $\sigma_3^p = 1$ in `DegreeP3Group p a₀ a₁`. -/
@[simp] theorem σ₃_pow_p (p : ℕ) (a₀ a₁ : ZMod p) : (σ₃ p a₀ a₁) ^ p = 1 := by
  have h : PresentedGroup.mk (degreeP3Rels p a₀ a₁) ((FreeGroup.of 2) ^ p) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP3Rels_def])
  rw [map_pow] at h
  exact h

/-- Commutation relation $\sigma_3 \sigma_1 = \sigma_1 \sigma_3$ in `DegreeP3Group p a₀ a₁`. -/
theorem σ₃_mul_σ₁ (p : ℕ) (a₀ a₁ : ZMod p) :
    σ₃ p a₀ a₁ * σ₁ p a₀ a₁ = σ₁ p a₀ a₁ * σ₃ p a₀ a₁ := by
  have h : PresentedGroup.mk (degreeP3Rels p a₀ a₁)
      (FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 0 * FreeGroup.of 2)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP3Rels_def])
  simp only [map_mul, map_inv] at h
  exact eq_of_mul_inv_eq_one h

/-- Commutation relation $\sigma_3 \sigma_2 = \sigma_2 \sigma_3$ in `DegreeP3Group p a₀ a₁`. -/
theorem σ₃_mul_σ₂ (p : ℕ) (a₀ a₁ : ZMod p) :
    σ₃ p a₀ a₁ * σ₂ p a₀ a₁ = σ₂ p a₀ a₁ * σ₃ p a₀ a₁ := by
  have h : PresentedGroup.mk (degreeP3Rels p a₀ a₁)
      (FreeGroup.of 2 * FreeGroup.of 1 * (FreeGroup.of 1 * FreeGroup.of 2)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP3Rels_def])
  simp only [map_mul, map_inv] at h
  exact eq_of_mul_inv_eq_one h

/-- Commutation relation $\sigma_2 \sigma_1 = \sigma_1 \sigma_2 \sigma_3^{a_0}$ in
`DegreeP3Group p a₀ a₁`. -/
theorem σ₂_mul_σ₁ (p : ℕ) (a₀ a₁ : ZMod p) :
    σ₂ p a₀ a₁ * σ₁ p a₀ a₁ = σ₁ p a₀ a₁ * σ₂ p a₀ a₁ * (σ₃ p a₀ a₁) ^ a₀.val := by
  have h : PresentedGroup.mk (degreeP3Rels p a₀ a₁)
      (FreeGroup.of 1 * FreeGroup.of 0 *
        (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 2) ^ a₀.val)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [degreeP3Rels_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- The generator $\sigma_3$ lies in the center of `DegreeP3Group p a₀ a₁`. -/
theorem σ₃_mem_center (p : ℕ) (a₀ a₁ : ZMod p) :
    σ₃ p a₀ a₁ ∈ Subgroup.center (DegreeP3Group p a₀ a₁) := by
  rw [Subgroup.mem_center_iff]
  intro g
  let C : Subgroup (DegreeP3Group p a₀ a₁) := Subgroup.centralizer {σ₃ p a₀ a₁}
  have hmem : g ∈ C := by
    refine PresentedGroup.generated_by _ C ?_ g
    intro j
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    fin_cases j
    · exact σ₃_mul_σ₁ p a₀ a₁
    · exact σ₃_mul_σ₂ p a₀ a₁
    · rfl
  exact (Subgroup.mem_centralizer_iff.mp hmem (σ₃ p a₀ a₁) rfl).symm

/-- Universal homomorphism constructor out of `DegreeP3Group p a₀ a₁`. -/
@[expose] def liftHom {p : ℕ} {a₀ a₁ : ZMod p} {G : Type*} [Group G] (g₁ g₂ g₃ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val) (h₂ : g₂ ^ p = 1) (h₃ : g₃ ^ p = 1)
    (h₃₁ : g₃ * g₁ = g₁ * g₃) (h₃₂ : g₃ * g₂ = g₂ * g₃)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val) :
    DegreeP3Group p a₀ a₁ →* G :=
  PresentedGroup.toGroup (f := ![g₁, g₂, g₃]) (by
    intro r hr
    simp only [degreeP3Rels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [h₁]
    · simp [h₂]
    · simp [h₃]
    · simp [h₃₁]
    · simp [h₃₂]
    · simp [h₂₁])

@[simp, grind =] theorem liftHom_σ₁ {p : ℕ} {a₀ a₁ : ZMod p} {G : Type*} [Group G] (g₁ g₂ g₃ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val) (h₂ : g₂ ^ p = 1) (h₃ : g₃ ^ p = 1)
    (h₃₁ : g₃ * g₁ = g₁ * g₃) (h₃₂ : g₃ * g₂ = g₂ * g₃)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val) :
    liftHom g₁ g₂ g₃ h₁ h₂ h₃ h₃₁ h₃₂ h₂₁ (σ₁ p a₀ a₁) = g₁ :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem liftHom_σ₂ {p : ℕ} {a₀ a₁ : ZMod p} {G : Type*} [Group G] (g₁ g₂ g₃ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val) (h₂ : g₂ ^ p = 1) (h₃ : g₃ ^ p = 1)
    (h₃₁ : g₃ * g₁ = g₁ * g₃) (h₃₂ : g₃ * g₂ = g₂ * g₃)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val) :
    liftHom g₁ g₂ g₃ h₁ h₂ h₃ h₃₁ h₃₂ h₂₁ (σ₂ p a₀ a₁) = g₂ :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem liftHom_σ₃ {p : ℕ} {a₀ a₁ : ZMod p} {G : Type*} [Group G] (g₁ g₂ g₃ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val) (h₂ : g₂ ^ p = 1) (h₃ : g₃ ^ p = 1)
    (h₃₁ : g₃ * g₁ = g₁ * g₃) (h₃₂ : g₃ * g₂ = g₂ * g₃)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val) :
    liftHom g₁ g₂ g₃ h₁ h₂ h₃ h₃₁ h₃₂ h₂₁ (σ₃ p a₀ a₁) = g₃ :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms from `DegreeP3Group p a₀ a₁` are equal if they agree on $\sigma_1$,
$\sigma_2$, and $\sigma_3$. -/
@[ext] theorem hom_ext {p : ℕ} {a₀ a₁ : ZMod p} {G : Type*} [Group G]
    {φ ψ : DegreeP3Group p a₀ a₁ →* G}
    (h₁ : φ (σ₁ p a₀ a₁) = ψ (σ₁ p a₀ a₁))
    (h₂ : φ (σ₂ p a₀ a₁) = ψ (σ₂ p a₀ a₁))
    (h₃ : φ (σ₃ p a₀ a₁) = ψ (σ₃ p a₀ a₁)) : φ = ψ := by
  ext x
  fin_cases x
  · exact h₁
  · exact h₂
  · exact h₃

/-- The subgroup generated by $\sigma_1, \sigma_2, \sigma_3$ is the whole group
`DegreeP3Group p a₀ a₁`. -/
theorem closure_σ₁_σ₂_σ₃ (p : ℕ) (a₀ a₁ : ZMod p) :
    Subgroup.closure {σ₁ p a₀ a₁, σ₂ p a₀ a₁, σ₃ p a₀ a₁} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine PresentedGroup.generated_by _ _ ?_ x
  intro j
  fin_cases j
  · exact Subgroup.subset_closure (by simp [σ₁_def])
  · exact Subgroup.subset_closure (by simp [σ₂_def])
  · exact Subgroup.subset_closure (by simp [σ₃_def])

private lemma σ₂_mul_σ₁_pow (p : ℕ) (a₀ a₁ : ZMod p) (k : ℕ) :
    σ₂ p a₀ a₁ * (σ₁ p a₀ a₁) ^ k =
      (σ₁ p a₀ a₁) ^ k * σ₂ p a₀ a₁ * (σ₃ p a₀ a₁) ^ (k * a₀.val) := by
  have hc₃ : ∀ x : DegreeP3Group p a₀ a₁, ∀ m : ℕ,
      (σ₃ p a₀ a₁) ^ m * x = x * (σ₃ p a₀ a₁) ^ m :=
    fun x m => (Commute.pow_left (Subgroup.mem_center_iff.mp (σ₃_mem_center p a₀ a₁) x).symm m).eq
  induction k with
  | zero => simp
  | succ k ih =>
    calc σ₂ p a₀ a₁ * (σ₁ p a₀ a₁) ^ (k + 1)
        = (σ₂ p a₀ a₁ * (σ₁ p a₀ a₁) ^ k) * σ₁ p a₀ a₁ := by rw [pow_succ, mul_assoc]
      _ = (σ₁ p a₀ a₁) ^ k * σ₂ p a₀ a₁ * (σ₃ p a₀ a₁) ^ (k * a₀.val) * σ₁ p a₀ a₁ := by rw [ih]
      _ = (σ₁ p a₀ a₁) ^ k * (σ₂ p a₀ a₁ * σ₁ p a₀ a₁) * (σ₃ p a₀ a₁) ^ (k * a₀.val) := by
            simp only [mul_assoc, hc₃ (σ₁ p a₀ a₁) (k * a₀.val)]
      _ = (σ₁ p a₀ a₁) ^ k * (σ₁ p a₀ a₁ * σ₂ p a₀ a₁ * (σ₃ p a₀ a₁) ^ a₀.val) *
            (σ₃ p a₀ a₁) ^ (k * a₀.val) := by rw [σ₂_mul_σ₁]
      _ = (σ₁ p a₀ a₁) ^ (k + 1) * σ₂ p a₀ a₁ * (σ₃ p a₀ a₁) ^ ((k + 1) * a₀.val) := by
            rw [pow_succ, Nat.succ_mul, add_comm (k * a₀.val), pow_add]
            simp only [mul_assoc]

/-- Normal-form map sending $(e_1, e_2, e_3) \in (\mathbb{Z}/p\mathbb{Z})^3$ to
$\sigma_1^{e_1} \sigma_2^{e_2} \sigma_3^{e_3}$ in `DegreeP3Group p a₀ a₁`. -/
@[expose] def normalFormMap (p : ℕ) (a₀ a₁ : ZMod p)
    (e : ZMod p × ZMod p × ZMod p) : DegreeP3Group p a₀ a₁ :=
  (σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁) ^ e.2.1.val * (σ₃ p a₀ a₁) ^ e.2.2.val

/-- Unfolding equation for `DegreeP3Group.normalFormMap`. -/
theorem normalFormMap_def (p : ℕ) (a₀ a₁ : ZMod p) (e : ZMod p × ZMod p × ZMod p) :
    normalFormMap p a₀ a₁ e =
      (σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁) ^ e.2.1.val * (σ₃ p a₀ a₁) ^ e.2.2.val := rfl

@[simp] theorem normalFormMap_zero (p : ℕ) (a₀ a₁ : ZMod p) :
    normalFormMap p a₀ a₁ (0, 0, 0) = 1 := by
  simp [normalFormMap_def]

private def permL₃ (p : ℕ) : Equiv.Perm (ZMod p × ZMod p × ZMod p) where
  toFun e := (e.1, e.2.1, e.2.2 + 1)
  invFun e := (e.1, e.2.1, e.2.2 - 1)
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

private def permL₂ (p : ℕ) (a₀ : ZMod p) : Equiv.Perm (ZMod p × ZMod p × ZMod p) where
  toFun e := (e.1, e.2.1 + 1, e.2.2 + e.1 * a₀)
  invFun e := (e.1, e.2.1 - 1, e.2.2 - e.1 * a₀)
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

private def permL₁ (p : ℕ) (a₁ : ZMod p) : Equiv.Perm (ZMod p × ZMod p × ZMod p) where
  toFun e := (e.1 + 1, e.2.1, e.2.2 + if e.1 + 1 = 0 then a₁ else 0)
  invFun e := (e.1 - 1, e.2.1, e.2.2 - if e.1 = 0 then a₁ else 0)
  left_inv e := by
    ext
    · simp
    · simp
    · dsimp
      by_cases h : e.1 + 1 = 0 <;> simp [h]
  right_inv e := by
    ext
    · simp
    · simp
    · dsimp
      by_cases h : e.1 = 0 <;> simp [h]

private lemma permL₃_pow_apply (p : ℕ) (k : ℕ) (e : ZMod p × ZMod p × ZMod p) :
    ((permL₃ p) ^ k) e = (e.1, e.2.1, e.2.2 + k) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    dsimp [permL₃]
    ext <;> simp; ring

private lemma permL₂_pow_apply (p : ℕ) (a₀ : ZMod p) (k : ℕ) (e : ZMod p × ZMod p × ZMod p) :
    ((permL₂ p a₀) ^ k) e = (e.1, e.2.1 + k, e.2.2 + k * (e.1 * a₀)) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    dsimp [permL₂]
    ext <;> simp <;> ring

private lemma permL₁_pow_apply (p : ℕ) (a₁ : ZMod p) (k : ℕ) (e : ZMod p × ZMod p × ZMod p) :
    ((permL₁ p a₁) ^ k) e =
      (e.1 + k, e.2.1,
        e.2.2 + (Finset.range k).sum
          (fun j : ℕ => if e.1 + (j : ZMod p) + 1 = 0 then a₁ else 0)) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    dsimp [permL₁]
    ext
    · simp; ring
    · simp
    · simp only [Finset.sum_range_succ]
      rw [add_assoc]

private def leftActionHom (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p) :
    DegreeP3Group p a₀ a₁ →* Equiv.Perm (ZMod p × ZMod p × ZMod p) :=
  liftHom (permL₁ p a₁) (permL₂ p a₀) (permL₃ p)
    (by
      ext e : 1
      rw [permL₁_pow_apply, permL₃_pow_apply]
      rw [zmod_cycle_indicator_sum e.1 a₁ p le_rfl]
      have hhit := zmod_cycle_hit_full e.1
      simp only [hhit, ↓reduceIte]
      ext <;> simp)
    (by
      ext e : 1
      rw [permL₂_pow_apply]
      ext <;> simp)
    (by
      ext e : 1
      rw [permL₃_pow_apply]
      ext <;> simp)
    (by
      ext e : 1
      dsimp [permL₃, permL₁]
      ext <;> simp; ring)
    (by
      ext e : 1
      dsimp [permL₃, permL₂]
      ext <;> simp; ring)
    (by
      ext e : 1
      simp only [Equiv.Perm.mul_apply, permL₃_pow_apply]
      dsimp [permL₂, permL₁]
      ext <;> simp; ring)

private lemma leftActionHom_normalFormMap_zero (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p)
    (e : ZMod p × ZMod p × ZMod p) :
    leftActionHom p a₀ a₁ (normalFormMap p a₀ a₁ e) (0, 0, 0) = e := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  rw [normalFormMap_def, map_mul, map_mul, map_pow, map_pow, map_pow]
  simp only [leftActionHom, liftHom_σ₁, liftHom_σ₂, liftHom_σ₃, Equiv.Perm.mul_apply,
    permL₃_pow_apply, permL₂_pow_apply, permL₁_pow_apply]
  have hsum : (Finset.range e.1.val).sum
      (fun j : ℕ => if (0 : ZMod p) + (j : ZMod p) + 1 = 0 then a₁ else 0) = 0 := by
    rw [zmod_cycle_indicator_sum 0 a₁ e.1.val (le_of_lt e.1.val_lt)]
    split_ifs with hex
    · exfalso
      obtain ⟨j, hjlt, hjeq⟩ := hex
      have hj1 : ((j + 1 : ℕ) : ZMod p) = 0 := by push_cast; simpa using hjeq
      have hdvd : p ∣ j + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hj1
      have hle : p ≤ j + 1 := Nat.le_of_dvd (by omega) hdvd
      have hlt : e.1.val < p := e.1.val_lt
      omega
    · rfl
  rw [hsum]
  ext <;> simp

/-- For prime $p$, `normalFormMap p a₀ a₁` is injective. -/
theorem normalFormMap_injective (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p) :
    Function.Injective (normalFormMap p a₀ a₁) := by
  intro e e' h
  calc e = leftActionHom p a₀ a₁ (normalFormMap p a₀ a₁ e) (0, 0, 0) :=
        (leftActionHom_normalFormMap_zero p a₀ a₁ e).symm
    _ = leftActionHom p a₀ a₁ (normalFormMap p a₀ a₁ e') (0, 0, 0) := by rw [h]
    _ = e' := leftActionHom_normalFormMap_zero p a₀ a₁ e'

/-- For prime $p$, `normalFormMap p a₀ a₁` is surjective. -/
theorem normalFormMap_surjective (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p) :
    Function.Surjective (normalFormMap p a₀ a₁) := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Set (DegreeP3Group p a₀ a₁) := Set.range (normalFormMap p a₀ a₁)
  have hc₃ : ∀ x : DegreeP3Group p a₀ a₁, ∀ m : ℕ,
      (σ₃ p a₀ a₁) ^ m * x = x * (σ₃ p a₀ a₁) ^ m :=
    fun x m => (Commute.pow_left (Subgroup.mem_center_iff.mp (σ₃_mem_center p a₀ a₁) x).symm m).eq
  have hmul₃ : ∀ g ∈ S, σ₃ p a₀ a₁ * g ∈ S := by
    rintro _ ⟨e, rfl⟩
    refine ⟨(e.1, e.2.1, e.2.2 + 1), ?_⟩
    rw [normalFormMap_def, normalFormMap_def, pow_val_add_of_pow_eq_one (σ₃_pow_p p a₀ a₁),
      ZMod.val_one, pow_one]
    calc (σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁) ^ e.2.1.val *
            ((σ₃ p a₀ a₁) ^ e.2.2.val * σ₃ p a₀ a₁)
        = ((σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁) ^ e.2.1.val * (σ₃ p a₀ a₁) ^ e.2.2.val) *
            (σ₃ p a₀ a₁) ^ 1 := by simp [mul_assoc]
      _ = σ₃ p a₀ a₁ *
            ((σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁) ^ e.2.1.val * (σ₃ p a₀ a₁) ^ e.2.2.val) := by
            simpa only [pow_one] using
              (hc₃ ((σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁) ^ e.2.1.val *
                (σ₃ p a₀ a₁) ^ e.2.2.val) 1).symm
  have hmul₂ : ∀ g ∈ S, σ₂ p a₀ a₁ * g ∈ S := by
    rintro _ ⟨e, rfl⟩
    refine ⟨(e.1, e.2.1 + 1, e.2.2 + e.1 * a₀), ?_⟩
    rw [normalFormMap_def, normalFormMap_def]
    calc (σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁) ^ (e.2.1 + 1).val *
            (σ₃ p a₀ a₁) ^ (e.2.2 + e.1 * a₀).val
        = (σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁ * (σ₂ p a₀ a₁) ^ e.2.1.val) *
            ((σ₃ p a₀ a₁) ^ (e.1.val * a₀.val) * (σ₃ p a₀ a₁) ^ e.2.2.val) := by
            rw [add_comm e.2.2 (e.1 * a₀), pow_val_add_of_pow_eq_one (σ₂_pow_p p a₀ a₁),
              ZMod.val_one, pow_one, ← pow_succ', pow_succ,
              pow_val_add_of_pow_eq_one (σ₃_pow_p p a₀ a₁), ZMod.val_mul,
              pow_mod_eq_of_pow_eq_one (σ₃_pow_p p a₀ a₁)]
      _ = ((σ₁ p a₀ a₁) ^ e.1.val * σ₂ p a₀ a₁ * (σ₃ p a₀ a₁) ^ (e.1.val * a₀.val)) *
            (σ₂ p a₀ a₁) ^ e.2.1.val * (σ₃ p a₀ a₁) ^ e.2.2.val := by
            simp only [mul_assoc, hc₃ ((σ₂ p a₀ a₁) ^ e.2.1.val) (e.1.val * a₀.val)]
      _ = σ₂ p a₀ a₁ *
            ((σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁) ^ e.2.1.val * (σ₃ p a₀ a₁) ^ e.2.2.val) := by
            rw [← σ₂_mul_σ₁_pow]
            simp only [mul_assoc]
  have hmul₁ : ∀ g ∈ S, σ₁ p a₀ a₁ * g ∈ S := by
    rintro _ ⟨e, rfl⟩
    by_cases he : e.1 + 1 = 0
    · refine ⟨(0, e.2.1, e.2.2 + a₁), ?_⟩
      have hpred : e.1.val + 1 = p := zmod_val_eq_pred_of_add_one_eq_zero he
      rw [normalFormMap_def, normalFormMap_def, ZMod.val_zero, pow_zero, one_mul,
        add_comm e.2.2 a₁, pow_val_add_of_pow_eq_one (σ₃_pow_p p a₀ a₁)]
      have hpow₁ : (σ₁ p a₀ a₁) ^ p = σ₁ p a₀ a₁ * (σ₁ p a₀ a₁) ^ e.1.val := by
        rw [← pow_succ', hpred]
      calc (σ₂ p a₀ a₁) ^ e.2.1.val * ((σ₃ p a₀ a₁) ^ a₁.val * (σ₃ p a₀ a₁) ^ e.2.2.val)
          = (σ₃ p a₀ a₁) ^ a₁.val * (σ₂ p a₀ a₁) ^ e.2.1.val * (σ₃ p a₀ a₁) ^ e.2.2.val := by
              rw [← mul_assoc, hc₃ ((σ₂ p a₀ a₁) ^ e.2.1.val) a₁.val]
        _ = (σ₁ p a₀ a₁) ^ p * (σ₂ p a₀ a₁) ^ e.2.1.val * (σ₃ p a₀ a₁) ^ e.2.2.val := by
              rw [σ₁_pow_p]
        _ = σ₁ p a₀ a₁ *
              ((σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁) ^ e.2.1.val * (σ₃ p a₀ a₁) ^ e.2.2.val) := by
              rw [hpow₁]
              simp only [mul_assoc]
    · refine ⟨(e.1 + 1, e.2.1, e.2.2), ?_⟩
      rw [normalFormMap_def, normalFormMap_def, zmod_val_add_one_eq_of_ne he, pow_succ']
      simp only [mul_assoc]
  have hiter : ∀ {u : DegreeP3Group p a₀ a₁}, (∀ g ∈ S, u * g ∈ S) →
      ∀ (k : ℕ) {g : DegreeP3Group p a₀ a₁}, g ∈ S → u ^ k * g ∈ S := by
    intro u hu k
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      rw [pow_succ', mul_assoc]
      exact hu _ (ih hg)
  let H : Subgroup (DegreeP3Group p a₀ a₁) :=
    { carrier := { x | ∀ g ∈ S, x * g ∈ S ∧ x⁻¹ * g ∈ S }
      one_mem' := fun g hg => ⟨by simpa using hg, by simpa using hg⟩
      mul_mem' := fun {x y} hx hy g hg => by
        refine ⟨?_, ?_⟩
        · rw [mul_assoc]
          exact (hx _ (hy g hg).1).1
        · rw [mul_inv_rev, mul_assoc]
          exact (hy _ (hx g hg).2).2
      inv_mem' := fun {x} hx g hg => by
        simpa only [inv_inv, and_comm] using hx g hg }
  have hgenH : ∀ j : Fin 3, PresentedGroup.of j ∈ H := by
    intro j
    fin_cases j
    · change σ₁ p a₀ a₁ ∈ H
      intro g hg
      have hord : (σ₁ p a₀ a₁) ^ (p ^ 2) = 1 := by
        rw [sq, pow_mul, σ₁_pow_p, ← pow_mul, mul_comm a₁.val p, pow_mul, σ₃_pow_p, one_pow]
      have hp2pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
      have hinv : (σ₁ p a₀ a₁)⁻¹ = (σ₁ p a₀ a₁) ^ (p ^ 2 - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hp2pos, hord]
      exact ⟨hmul₁ g hg, hinv ▸ hiter hmul₁ (p ^ 2 - 1) hg⟩
    · change σ₂ p a₀ a₁ ∈ H
      intro g hg
      have hinv : (σ₂ p a₀ a₁)⁻¹ = (σ₂ p a₀ a₁) ^ (p - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hp.pos, σ₂_pow_p]
      exact ⟨hmul₂ g hg, hinv ▸ hiter hmul₂ (p - 1) hg⟩
    · change σ₃ p a₀ a₁ ∈ H
      intro g hg
      have hinv : (σ₃ p a₀ a₁)⁻¹ = (σ₃ p a₀ a₁) ^ (p - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hp.pos, σ₃_pow_p]
      exact ⟨hmul₃ g hg, hinv ▸ hiter hmul₃ (p - 1) hg⟩
  intro x
  have hxH : x ∈ H := PresentedGroup.generated_by _ H hgenH x
  have h1S : (1 : DegreeP3Group p a₀ a₁) ∈ S := ⟨(0, 0, 0), normalFormMap_zero p a₀ a₁⟩
  have hxS : x * 1 ∈ S := (hxH 1 h1S).1
  rw [mul_one] at hxS
  exact hxS

/-- Normal-form equivalence $(\mathbb{Z}/p\mathbb{Z})^3 \simeq \text{DegreeP3Group } p\ a_0\ a_1$
for prime $p$. -/
@[expose] noncomputable def normalFormEquiv (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p) :
    (ZMod p × ZMod p × ZMod p) ≃ DegreeP3Group p a₀ a₁ :=
  Equiv.ofBijective (normalFormMap p a₀ a₁)
    ⟨normalFormMap_injective p a₀ a₁, normalFormMap_surjective p a₀ a₁⟩

@[simp, grind =] theorem normalFormEquiv_apply (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p)
    (e : ZMod p × ZMod p × ZMod p) :
    normalFormEquiv p a₀ a₁ e =
      (σ₁ p a₀ a₁) ^ e.1.val * (σ₂ p a₀ a₁) ^ e.2.1.val * (σ₃ p a₀ a₁) ^ e.2.2.val := rfl

instance instFinite (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p) :
    Finite (DegreeP3Group p a₀ a₁) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  exact Finite.of_equiv _ (normalFormEquiv p a₀ a₁)

/-- For prime $p$, `DegreeP3Group p a₀ a₁` has cardinality $p^3$. -/
@[simp] theorem natCard (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p) :
    Nat.card (DegreeP3Group p a₀ a₁) = p ^ 3 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← Nat.card_congr (normalFormEquiv p a₀ a₁), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

/-- For prime $p$, `DegreeP3Group p a₀ a₁` is a $p$-group. -/
theorem isPGroup (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p) :
    IsPGroup p (DegreeP3Group p a₀ a₁) :=
  IsPGroup.of_card (natCard p a₀ a₁)

/-- For prime $p$, the central generator $\sigma_3$ has order $p$ in `DegreeP3Group p a₀ a₁`. -/
@[simp] theorem orderOf_σ₃ (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p) :
    orderOf (σ₃ p a₀ a₁) = p := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  refine orderOf_eq_prime (σ₃_pow_p p a₀ a₁) ?_
  intro h1
  have heq : normalFormMap p a₀ a₁ (0, 0, 1) = normalFormMap p a₀ a₁ (0, 0, 0) := by
    simp [normalFormMap_def, h1]
  have h01 : ((0, 0, 1) : ZMod p × ZMod p × ZMod p) = (0, 0, 0) :=
    normalFormMap_injective p a₀ a₁ heq
  exact one_ne_zero (congrArg (fun x => x.2.2) h01)

/-- Recognition isomorphism `DegreeP3Group p a₀ a₁ ≃* G` for any group $G$ of order $p^3$
generated by $g_1, g_2, g_3$ satisfying the $G_{\vec{a}}$ relations. -/
noncomputable def mulEquivOfCardEq {p : ℕ} [Fact p.Prime] {a₀ a₁ : ZMod p}
    {G : Type*} [Group G] (g₁ g₂ g₃ : G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val) (h₂ : g₂ ^ p = 1) (h₃ : g₃ ^ p = 1)
    (h₃₁ : g₃ * g₁ = g₁ * g₃) (h₃₂ : g₃ * g₂ = g₂ * g₃)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val)
    (hgen : Subgroup.closure {g₁, g₂, g₃} = ⊤)
    (hcard : Nat.card G = p ^ 3) :
    DegreeP3Group p a₀ a₁ ≃* G := by
  let f := liftHom g₁ g₂ g₃ h₁ h₂ h₃ h₃₁ h₃₂ h₂₁
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨σ₁ p a₀ a₁, liftHom_σ₁ _ _ _ _ _ _ _ _ _⟩
    · exact ⟨σ₂ p a₀ a₁, liftHom_σ₂ _ _ _ _ _ _ _ _ _⟩
    · exact ⟨σ₃ p a₀ a₁, liftHom_σ₃ _ _ _ _ _ _ _ _ _⟩
  exact mulEquivOfSurjectiveOfCardEq f hsurj (by rw [natCard, hcard])

/-- For every odd prime $p$, every element $g \in \text{DegreeP3Group } p\ a_0\ a_1$ satisfies
$g^{p^2} = 1$. -/
theorem pow_p_sq_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a₀ a₁ : ZMod p)
    (g : DegreeP3Group p a₀ a₁) : g ^ (p ^ 2) = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hodd : Odd p := hp_prime.odd_of_ne_two hp
  obtain ⟨e, rfl⟩ := normalFormMap_surjective p a₀ a₁ g
  rw [normalFormMap_def]
  have hc₃ : ∀ x : DegreeP3Group p a₀ a₁, ∀ m : ℕ,
      (σ₃ p a₀ a₁) ^ m * x = x * (σ₃ p a₀ a₁) ^ m :=
    fun x m => (Commute.pow_left (Subgroup.mem_center_iff.mp (σ₃_mem_center p a₀ a₁) x).symm m).eq
  have hcomm₂₁ : ∀ c d : ℕ,
      (σ₂ p a₀ a₁) ^ c * (σ₁ p a₀ a₁) ^ d =
        (σ₁ p a₀ a₁) ^ d * (σ₂ p a₀ a₁) ^ c * (σ₃ p a₀ a₁) ^ (c * (d * a₀.val)) := by
    intro c d
    induction c with
    | zero => simp
    | succ c ih =>
      calc (σ₂ p a₀ a₁) ^ (c + 1) * (σ₁ p a₀ a₁) ^ d
          = (σ₂ p a₀ a₁) ^ c * (σ₂ p a₀ a₁ * (σ₁ p a₀ a₁) ^ d) := by rw [pow_succ, mul_assoc]
        _ = (σ₂ p a₀ a₁) ^ c * ((σ₁ p a₀ a₁) ^ d * σ₂ p a₀ a₁ * (σ₃ p a₀ a₁) ^ (d * a₀.val)) := by
              rw [σ₂_mul_σ₁_pow]
        _ = ((σ₂ p a₀ a₁) ^ c * (σ₁ p a₀ a₁) ^ d) * σ₂ p a₀ a₁ * (σ₃ p a₀ a₁) ^ (d * a₀.val) := by
              simp only [mul_assoc]
        _ = (σ₁ p a₀ a₁) ^ d * (σ₂ p a₀ a₁) ^ c * (σ₃ p a₀ a₁) ^ (c * (d * a₀.val)) *
              σ₂ p a₀ a₁ * (σ₃ p a₀ a₁) ^ (d * a₀.val) := by rw [ih]
        _ = (σ₁ p a₀ a₁) ^ d * (σ₂ p a₀ a₁) ^ (c + 1) *
              (σ₃ p a₀ a₁) ^ ((c + 1) * (d * a₀.val)) := by
              rw [pow_succ, Nat.succ_mul, pow_add]
              simp only [mul_assoc, hc₃ (σ₂ p a₀ a₁) (c * (d * a₀.val))]
  let u := (σ₁ p a₀ a₁) ^ e.1.val
  let v := (σ₂ p a₀ a₁) ^ e.2.1.val
  let w := (σ₃ p a₀ a₁) ^ (e.2.1.val * (e.1.val * a₀.val))
  have hwc : ∀ x : DegreeP3Group p a₀ a₁, ∀ m : ℕ, w ^ m * x = x * w ^ m := by
    intro x m
    dsimp [w]
    rw [← pow_mul, hc₃]
  have huv_p : (u * v) ^ p = u ^ p := by
    rw [mul_pow_of_comm_central (hcomm₂₁ e.2.1.val e.1.val) hwc p]
    have hv_p : v ^ p = 1 := by
      dsimp [v]
      rw [← pow_mul, mul_comm, pow_mul, σ₂_pow_p, one_pow]
    obtain ⟨q, hq⟩ := dvd_choose_two_of_odd hodd
    have hw_p : w ^ p.choose 2 = 1 := by
      dsimp [w]
      rw [hq, ← pow_mul,
        show e.2.1.val * (e.1.val * a₀.val) * (p * q) =
          p * (e.2.1.val * (e.1.val * a₀.val) * q) by ring,
        pow_mul, σ₃_pow_p, one_pow]
    rw [hv_p, hw_p, mul_one, mul_one]
  have hc_z : Commute (u * v) ((σ₃ p a₀ a₁) ^ e.2.2.val) :=
    Commute.pow_right (show Commute (u * v) (σ₃ p a₀ a₁) from
      Subgroup.mem_center_iff.mp (σ₃_mem_center p a₀ a₁) (u * v)) e.2.2.val
  have hz_p : ((σ₃ p a₀ a₁) ^ e.2.2.val) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, σ₃_pow_p, one_pow]
  have hu_p2 : u ^ (p ^ 2) = 1 := by
    dsimp [u]
    rw [← pow_mul, show e.1.val * p ^ 2 = p * (p * e.1.val) by ring,
      pow_mul, σ₁_pow_p, ← pow_mul,
      show a₁.val * (p * e.1.val) = p * (a₁.val * e.1.val) by ring,
      pow_mul, σ₃_pow_p, one_pow]
  calc (u * v * (σ₃ p a₀ a₁) ^ e.2.2.val) ^ (p ^ 2)
      = ((u * v * (σ₃ p a₀ a₁) ^ e.2.2.val) ^ p) ^ p := by rw [sq, pow_mul]
    _ = ((u * v) ^ p * ((σ₃ p a₀ a₁) ^ e.2.2.val) ^ p) ^ p := by rw [hc_z.mul_pow]
    _ = (u ^ p * 1) ^ p := by rw [huv_p, hz_p]
    _ = u ^ (p ^ 2) := by rw [mul_one, ← pow_mul, ← sq]
    _ = 1 := hu_p2

/-- For every odd prime $p$, `DegreeP3Group p a₀ a₁` is non-cyclic. -/
theorem not_isCyclic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a₀ a₁ : ZMod p) :
    ¬ IsCyclic (DegreeP3Group p a₀ a₁) := by
  have hp_prime : p.Prime := Fact.out
  rintro ⟨g, hg⟩
  have hzpow : Subgroup.zpowers g = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact hg x
  have hcard_z : Nat.card (Subgroup.zpowers g) = p ^ 3 := by
    rw [hzpow, Subgroup.card_top, natCard]
  have hord : orderOf g = p ^ 3 := by
    rwa [Nat.card_zpowers] at hcard_z
  have hdvd : orderOf g ∣ p ^ 2 := orderOf_dvd_of_pow_eq_one (pow_p_sq_eq_one hp a₀ a₁ g)
  rw [hord] at hdvd
  have hle : p ^ 3 ≤ p ^ 2 := Nat.le_of_dvd (pow_pos hp_prime.pos 2) hdvd
  have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
  omega

end DegreeP3Group

/-- Parameter predicate for the four non-cyclic groups of order $p^3$
($a_0, a_1 \in \{0, 1\}$). -/
@[expose] def IsTable2Param (p : ℕ) (a₀ a₁ : ZMod p) : Prop :=
  (a₀ = 0 ∨ a₀ = 1) ∧ (a₁ = 0 ∨ a₁ = 1)

/-- Unfolding equation for `IsTable2Param`. -/
theorem IsTable2Param_def (p : ℕ) (a₀ a₁ : ZMod p) :
    IsTable2Param p a₀ a₁ = ((a₀ = 0 ∨ a₀ = 1) ∧ (a₁ = 0 ∨ a₁ = 1)) := rfl

@[simp, grind =] theorem isTable2Param_iff (p : ℕ) (a₀ a₁ : ZMod p) :
    IsTable2Param p a₀ a₁ ↔ (a₀ = 0 ∨ a₀ = 1) ∧ (a₁ = 0 ∨ a₁ = 1) := Iff.rfl

end Papers.arxiv_2403_02442
