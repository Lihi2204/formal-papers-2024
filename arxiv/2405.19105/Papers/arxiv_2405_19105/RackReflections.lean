module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Albano, Marzia Mazzotta, Paola
   Stefanelli, "Reflections to set-theoretic solutions of the Yang-Baxter equation",
   arXiv:2405.19105, https://arxiv.org/abs/2405.19105, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.034. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19105.LeftNondegenerate
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Tactic.Ring

/-!
# Rack Reflections, Twisted Solutions, and `LMlt` Centralizers

This module formalizes the middle part of Section 2 of Andrea Albano, Marzia Mazzotta, and
Paola Stefanelli, *Reflections to set-theoretic solutions of the Yang-Baxter equation*
(`arXiv:2405.19105`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2405.19105».isReflection_leftShelfSol_rack_iff`,
  `Papers.«arxiv-2405.19105».reflectionSet_leftShelfSol_cyclicRack`: rack reflection
  characterization (`refl_rack_char`), idempotent endomorphisms, quandle constants, and
  `CyclicRack`.
- `Papers.«arxiv-2405.19105».rackTwistSol`,
  `Papers.«arxiv-2405.19105».isNondegenerateYBESolution_rackTwistSol`,
  `Papers.«arxiv-2405.19105».isReflection_rackTwistSol_iff_of_comm`: twisted rack solutions
  (`soluzione_assoc_rack`) with repaired reflection correspondence under `κ ∘ ω = ω ∘ κ`.
- `Papers.«arxiv-2405.19105».mem_bijReflectionSet_iff_mem_centralizer_lmlt`,
  `Papers.«arxiv-2405.19105».mem_reflectionSet_leftShelfSol_leftMul_iff_mem_center`:
  `LMlt` centralizer and center characterizations (`bij_refl:bij_nondeg_sol`, `centraliz`,
  `Lx-commuta`).
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Quandles
open scoped Papers.arxiv_2405_19105

/-! ### Reflections of Racks (`refl_rack_char`, `ex_refl_rack`) -/

section RackReflections

/-- Pointwise characterization of reflections for `leftShelfSol R` (`\label{refl_rack_char}`). -/
theorem isReflection_leftShelfSol_rack_iff_pointwise {R : Type*} [Rack R] (κ : R → R) :
    IsReflection (leftShelfSol R) κ ↔
      (∀ x y : R, κ (x ◃ y) = κ x ◃ κ y) ∧ (∀ x y : R, κ (x ◃ y) = κ (κ x ◃ y)) := by
  have hiff := isReflection_iff_leftDerivedOp_hom_of_bijective
    (isLeftNondegenerateYBESolution_leftShelfSol R) (bijective_leftShelfSol R)
    (isLambdaCentralizing_leftShelfSol R κ)
  simpa only [leftDerivedOp_leftShelfSol] using hiff

/-- Endomorphism characterization of reflections for a left rack (`\label{refl_rack_char}`). -/
theorem isReflection_leftShelfSol_rack_iff {R : Type*} [Rack R] (κ : R → R) :
    IsReflection (leftShelfSol R) κ ↔
      ∃ f : R →◃ R, ⇑f = κ ∧ ∀ x : R, f * leftMul x = f * leftMul (f x) := by
  rw [isReflection_leftShelfSol_rack_iff_pointwise]
  constructor
  · rintro ⟨hmap, h1⟩
    exact ⟨⟨κ, hmap _ _⟩, rfl, fun x ↦ by ext y; exact h1 x y⟩
  · rintro ⟨f, rfl, hmul⟩
    exact ⟨fun x y ↦ f.map_act, fun x y ↦ DFunLike.congr_fun (hmul x) y⟩

/-- Characterization of when `f : R →◃ R` is a reflection for `leftShelfSol R`. -/
theorem isReflection_leftShelfSol_shelfHom_iff {R : Type*} [Rack R] (f : R →◃ R) :
    IsReflection (leftShelfSol R) (f : R → R) ↔
      ∀ x : R, f * leftMul x = f * leftMul (f x) := by
  rw [isReflection_leftShelfSol_rack_iff_pointwise]
  exact ⟨fun ⟨_, h1⟩ x ↦ by ext y; exact h1 x y,
    fun h ↦ ⟨fun _ _ ↦ f.map_act, fun x y ↦ DFunLike.congr_fun (h x) y⟩⟩

/-- A rack endomorphism `f : R →◃ R` is a reflection iff it is a left averaging operator. -/
theorem isReflection_leftShelfSol_shelfHom_iff_isLeftAveragingOp {R : Type*} [Rack R]
    (f : R →◃ R) :
    IsReflection (leftShelfSol R) (f : R → R) ↔ IsLeftAveragingOp (f : R → R) := by
  rw [isReflection_leftShelfSol_shelfHom_iff, isLeftAveragingOp_shelfHom_iff]
  exact ⟨fun h x y ↦ DFunLike.congr_fun (h x) y, fun h x ↦ by ext y; exact h x y⟩

/-- Any idempotent endomorphism of a left rack lies in $\mathcal{K}(R, r_\triangleright)$
(`\label{ex_refl_rack}`, 1). -/
theorem mem_reflectionSet_leftShelfSol_of_idem {R : Type*} [Rack R] (f : R →◃ R)
    (hf : (f : R → R) ∘ f = f) :
    (f : R → R) ∈ reflectionSet (leftShelfSol R) := by
  rw [mem_reflectionSet_iff, isReflection_leftShelfSol_shelfHom_iff]
  intro x
  ext y
  change f (x ◃ y) = f (f x ◃ y)
  have hfx : f (f x) = f x := congrFun hf x
  rw [f.map_act, f.map_act, hfx]

/-- Multiplicative form of `\label{ex_refl_rack}`, 1: if $f^2 = f$ in `R →◃ R`, then
$f \in \mathcal{K}(R, r_\triangleright)$. -/
theorem mem_reflectionSet_leftShelfSol_of_mul_idem {R : Type*} [Rack R] (f : R →◃ R)
    (hf : f * f = f) :
    (f : R → R) ∈ reflectionSet (leftShelfSol R) :=
  mem_reflectionSet_leftShelfSol_of_idem f (funext fun x ↦ DFunLike.congr_fun hf x)

/-- If `Q` is a quandle, every constant map on `Q` lies in $\mathcal{K}(Q, r_\triangleright)$
(`\label{ex_refl_rack}`, 2). -/
theorem mem_reflectionSet_leftShelfSol_const {Q : Type*} [Quandle Q] (c : Q) :
    (fun _ : Q ↦ c) ∈ reflectionSet (leftShelfSol Q) :=
  mem_reflectionSet_leftShelfSol_of_idem ⟨fun _ ↦ c, fun {_ _} ↦ Quandle.fix.symm⟩ rfl

private theorem cyclicRack_innerAut_zpow_apply (n : ℕ) (k : ℤ) (y : ZMod n) :
    ((Rack.innerAut (CyclicRack.ofZMod (0 : ZMod n))) ^ k) (.ofZMod y) =
      .ofZMod (y + (k : ZMod n)) := by
  let σ := Rack.innerAut (CyclicRack.ofZMod (0 : ZMod n))
  induction k using Int.induction_on generalizing y with
  | zero => simp
  | succ i ih =>
    rw [zpow_add, zpow_one, Int.cast_add, Int.cast_one]
    have hmul : (σ ^ (i : ℤ) * σ) (.ofZMod y) = (σ ^ (i : ℤ)) (.ofZMod (y + 1)) := rfl
    rw [hmul, ih (y + 1)]
    congr 1; ring
  | pred i ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    have hmul : (σ ^ (-(i : ℤ)) * σ⁻¹) (.ofZMod y) = (σ ^ (-(i : ℤ))) (.ofZMod (y - 1)) := rfl
    rw [hmul, ih (y - 1)]
    congr 1; push_cast; ring

private theorem zmod_intCast_surjective (n : ℕ) (x : ZMod n) :
    ∃ k : ℤ, (k : ZMod n) = x := by
  cases n with
  | zero => exact ⟨x, rfl⟩
  | succ m => exact ⟨(x.val : ℤ), by simp⟩

/-- Every shelf endomorphism of `CyclicRack n` (for all `n : ℕ`, including `n = 0`) belongs to
`LMlt(CyclicRack n)` (`\label{ex_refl_rack}`, 3). -/
theorem cyclicRack_shelfHom_eq_innerAutSubgroup (n : ℕ)
    (f : CyclicRack n →◃ CyclicRack n) :
    ∃ g : Rack.innerAutSubgroup (CyclicRack n), g.1.toShelfHom = f := by
  let c : ZMod n := (f (.ofZMod 0)).toZMod
  have hcast : ∀ k : ℤ, f (.ofZMod (k : ZMod n)) = .ofZMod ((k : ZMod n) + c) := by
    intro k
    induction k using Int.induction_on with
    | zero => ext; simp [c]
    | succ i ih =>
      have hact : CyclicRack.ofZMod (((i : ℤ) + 1 : ℤ) : ZMod n) =
          .ofZMod (0 : ZMod n) ◃ .ofZMod ((i : ℤ) : ZMod n) := by ext; simp
      rw [hact, f.map_act, ih]; ext; simp; ring
    | pred i ih =>
      have hact : CyclicRack.ofZMod ((-(i : ℤ) - 1 : ℤ) : ZMod n) =
          .ofZMod (0 : ZMod n) ◃⁻¹ .ofZMod ((-(i : ℤ) : ℤ) : ZMod n) := by ext; simp
      rw [hact, f.map_invAct, ih]; ext; simp; ring
  have hall : ∀ y : ZMod n, f (.ofZMod y) = .ofZMod (y + c) := fun y ↦ by
    obtain ⟨k, rfl⟩ := zmod_intCast_surjective n y
    exact hcast k
  obtain ⟨k, hk⟩ := zmod_intCast_surjective n c
  let σ := Rack.innerAut (CyclicRack.ofZMod (0 : ZMod n))
  refine ⟨⟨σ ^ k, Subgroup.zpow_mem (Rack.innerAutSubgroup (CyclicRack n))
    (Rack.innerAut_mem_innerAutSubgroup _) k⟩, ?_⟩
  ext ⟨y⟩
  change ((σ ^ k) (.ofZMod y)).toZMod = (f (.ofZMod y)).toZMod
  rw [cyclicRack_innerAut_zpow_apply, hall, hk]

/-- For every `n : ℕ` (including `n = 0`), the reflection set of `leftShelfSol (CyclicRack n)`
coincides with `LMlt(CyclicRack n)` (`\label{ex_refl_rack}`, 3). -/
theorem reflectionSet_leftShelfSol_cyclicRack (n : ℕ) :
    reflectionSet (leftShelfSol (CyclicRack n)) =
      Set.range (fun g : Rack.innerAutSubgroup (CyclicRack n) ↦
        (g.1 : CyclicRack n → CyclicRack n)) := by
  ext κ
  rw [mem_reflectionSet_iff, isReflection_leftShelfSol_rack_iff]
  constructor
  · rintro ⟨f, rfl, _⟩
    obtain ⟨g, hg⟩ := cyclicRack_shelfHom_eq_innerAutSubgroup n f
    exact ⟨g, by rw [← hg]; rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨g.1.toShelfHom, rfl, fun x ↦ ?_⟩
    ext y
    rfl

end RackReflections

/-! ### Twisted Solutions Associated to Bijective Reflections (`soluzione_assoc_rack`) -/

section RackTwistSolution

/-- Twisted Yang--Baxter map $r_\kappa(x, y) = (\kappa(y), \kappa^{-1}(y \triangleright x))$
associated to a rack $R$ and $\kappa \in \mathcal{K}_{\mathrm{bij}}(R, r_\triangleright)$
(`\label{soluzione_assoc_rack}`). -/
noncomputable def rackTwistSol (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (p : R × R) : R × R :=
  (κ p.2, (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm
    (p.2 ◃ p.1))

lemma rackTwistSol_def (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (p : R × R) :
    rackTwistSol R hκ p =
      (κ p.2, (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm
        (p.2 ◃ p.1)) := rfl

@[simp, grind =] lemma rackTwistSol_apply (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (x y : R) :
    rackTwistSol R hκ (x, y) =
      (κ y, (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm
        (y ◃ x)) := rfl

@[grind =] lemma ybeLeft_rackTwistSol (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (x y : R) :
    ybeLeft (rackTwistSol R hκ) x y = κ y := rfl

@[grind =] lemma ybeRight_rackTwistSol (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (y x : R) :
    ybeRight (rackTwistSol R hκ) y x =
      (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm
        (y ◃ x) := rfl

private lemma bijRefl_apply_symm {R : Type*} [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (x : R) :
    κ ((Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm x) =
      x :=
  (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).apply_symm_apply x

private lemma bijRefl_symm_apply {R : Type*} [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (x : R) :
    (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm (κ x) =
      x :=
  (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm_apply_apply x

private lemma bijRefl_map_act {R : Type*} [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (x y : R) :
    κ (x ◃ y) = κ x ◃ κ y :=
  ((isReflection_leftShelfSol_rack_iff_pointwise κ).mp
    ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).1).1 x y

private lemma bijRefl_act_kappa_left {R : Type*} [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (x y : R) :
    κ x ◃ y = x ◃ y :=
  ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2.1
    (((isReflection_leftShelfSol_rack_iff_pointwise κ).mp
      ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).1).2 x y).symm

private lemma bijRefl_act_symm_left {R : Type*} [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (x y : R) :
    (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm x ◃ y =
      x ◃ y := by
  have h := bijRefl_act_kappa_left hκ
    ((Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm x) y
  rw [bijRefl_apply_symm hκ] at h
  exact h.symm

private lemma bijRefl_symm_act {R : Type*} [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (x y : R) :
    (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm (x ◃ y) =
      x ◃ (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm
        y := by
  apply ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2.1
  rw [bijRefl_apply_symm hκ, bijRefl_map_act hκ, bijRefl_apply_symm hκ,
    bijRefl_act_kappa_left hκ]

/-- The twisted map `rackTwistSol R hκ` is bijective (`\label{soluzione_assoc_rack}`). -/
theorem bijective_rackTwistSol (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) :
    Function.Bijective (rackTwistSol R hκ) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun p ↦ ((Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm
        p.1 ◃⁻¹ κ p.2,
      (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm p.1),
      ?_, ?_⟩
  · intro ⟨x, y⟩
    simp only [rackTwistSol_apply]
    rw [bijRefl_symm_apply hκ, bijRefl_apply_symm hκ, Rack.invAct_act_eq]
  · intro ⟨u, v⟩
    simp only [rackTwistSol_apply]
    rw [bijRefl_apply_symm hκ, Rack.act_invAct_eq, bijRefl_symm_apply hκ]

/-- Left non-degeneracy of `rackTwistSol R hκ`. -/
theorem isLeftNondegenerate_rackTwistSol (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) :
    IsLeftNondegenerate (rackTwistSol R hκ) :=
  fun _ ↦ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2

/-- The twisted map `rackTwistSol R hκ` is a non-degenerate Yang--Baxter solution
(`\label{soluzione_assoc_rack}`). -/
theorem isNondegenerateYBESolution_rackTwistSol (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) :
    IsNondegenerateYBESolution (rackTwistSol R hκ) := by
  refine ⟨(isYBESolution_iff_y1_y2_y3 _).mpr ⟨fun _ _ _ ↦ rfl, fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
    isLeftNondegenerate_rackTwistSol R hκ,
    fun y ↦ (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm
      |>.bijective.comp (Rack.act' y).bijective⟩
  · simp only [ybeLeft_rackTwistSol, ybeRight_rackTwistSol]
    rw [bijRefl_apply_symm hκ, ← bijRefl_map_act hκ, bijRefl_symm_apply hκ]
  · simp only [ybeRight_rackTwistSol, ybeLeft_rackTwistSol]
    rw [bijRefl_act_kappa_left hκ, bijRefl_act_symm_left hκ]
    simp only [bijRefl_symm_act hκ]
    rw [Shelf.self_distrib]

/-- The twisted solution `rackTwistSol R hκ` is equivalent to `leftShelfSol R` iff $\kappa = \id$
(Section 2 remark following `\label{soluzione_assoc_rack}`). -/
theorem nonempty_solEquiv_rackTwistSol_leftShelfSol_iff (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) :
    Nonempty (SolEquiv (rackTwistSol R hκ) (leftShelfSol R)) ↔ κ = id := by
  constructor
  · rintro ⟨φ⟩
    funext y
    have hfst := congrArg Prod.fst (φ.map_pair y y)
    simp only [leftShelfSol_apply, rackTwistSol_apply] at hfst
    exact (φ.injective hfst).symm
  · rintro rfl
    refine ⟨⟨Equiv.refl R, fun x y ↦ Prod.ext rfl ?_⟩⟩
    simp only [leftShelfSol_apply, rackTwistSol_apply]
    exact ((Equiv.ofBijective id
      ((mem_bijReflectionSet_iff (leftShelfSol R) id).mp hκ).2).apply_symm_apply (y ◃ x)).symm

/-- The left derived operation of `rackTwistSol R hκ` coincides with `◃` (Section 2 remark). -/
theorem leftDerivedOp_rackTwistSol (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R))
    (hl : IsLeftNondegenerate (rackTwistSol R hκ)) (x y : R) :
    leftDerivedOp hl x y = x ◃ y := by
  rw [leftDerivedOp_def]
  have hsymm : (ybeLeftEquiv hl y).symm x =
      (Equiv.ofBijective κ ((mem_bijReflectionSet_iff (leftShelfSol R) κ).mp hκ).2).symm x :=
    (ybeLeftEquiv hl y).symm_apply_eq.mpr (bijRefl_apply_symm hκ x).symm
  rw [hsymm, ybeLeft_rackTwistSol, ybeRight_rackTwistSol,
    bijRefl_apply_symm hκ, bijRefl_act_symm_left hκ]

/-- The left derived solution of `rackTwistSol R hκ` equals `leftShelfSol R`. -/
theorem leftDerivedSol_rackTwistSol (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R))
    (hl : IsLeftNondegenerate (rackTwistSol R hκ)) :
    leftDerivedSol hl = leftShelfSol R := by
  funext ⟨x, y⟩
  simp [leftDerivedSol_apply, leftDerivedOp_rackTwistSol R hκ hl]

/-- Explicit Drinfel'd isomorphism formula $\Phi \circ r_\kappa = r_\triangleright \circ \Phi$
with $\Phi(x, y) = (x, \kappa(y))$ (Section 2 remark). -/
theorem drinfeld_iso_rackTwistSol (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) :
    Prod.map id κ ∘ rackTwistSol R hκ = leftShelfSol R ∘ Prod.map id κ := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.map_apply, id_eq, rackTwistSol_apply, leftShelfSol_apply,
    bijRefl_apply_symm hκ, bijRefl_act_kappa_left hκ]

/-- Any map commuting with $\kappa$ is $\lambda$-centralizing for `rackTwistSol R hκ`. -/
theorem isLambdaCentralizing_rackTwistSol_of_comm (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) {ω : R → R} (hcomm : κ ∘ ω = ω ∘ κ) :
    IsLambdaCentralizing (rackTwistSol R hκ) ω :=
  fun _ y ↦ congrFun hcomm y

/-- When `R` is nonempty, `ω` is $\lambda$-centralizing for `rackTwistSol R hκ` iff
`κ ∘ ω = ω ∘ κ`. -/
theorem isLambdaCentralizing_rackTwistSol_iff (R : Type*) [Rack R] [Nonempty R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) (ω : R → R) :
    IsLambdaCentralizing (rackTwistSol R hκ) ω ↔ κ ∘ ω = ω ∘ κ :=
  ⟨fun h ↦ funext fun y ↦ h (Classical.arbitrary R) y,
    fun h ↦ isLambdaCentralizing_rackTwistSol_of_comm R hκ h⟩

/-- Repaired reflection correspondence for `rackTwistSol R hκ` (`\label{soluzione_assoc_rack}`):
when `κ ∘ ω = ω ∘ κ`, `ω` is a reflection for `rackTwistSol R hκ` iff it is a reflection for
`leftShelfSol R`. -/
theorem isReflection_rackTwistSol_iff_of_comm (R : Type*) [Rack R] {κ : R → R}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol R)) {ω : R → R} (hcomm : κ ∘ ω = ω ∘ κ) :
    IsReflection (rackTwistSol R hκ) ω ↔ IsReflection (leftShelfSol R) ω := by
  have hsol : IsLeftNondegenerateYBESolution (rackTwistSol R hκ) :=
    ⟨(isNondegenerateYBESolution_rackTwistSol R hκ).1, isLeftNondegenerate_rackTwistSol R hκ⟩
  rw [isReflection_iff_leftDerivedSol_of_isLambdaCentralizing hsol
    (isLambdaCentralizing_rackTwistSol_of_comm R hκ hcomm),
    leftDerivedSol_rackTwistSol R hκ hsol.2]

end RackTwistSolution

/-! ### Centralizer Characterizations (`bij_refl:bij_nondeg_sol`, `centraliz`, `Lx-commuta`) -/

section CentralizerCharacterizations

/-- Part 1 of `\label{bij_refl:bij_nondeg_sol}`: any $\lambda$-centralizing map lying in
$C_{\End(X, \triangleright_r)}(\LMlt(X, \triangleright_r))$ is a reflection for $(X, r)$. -/
theorem isReflection_of_mem_centralizer_lmlt_leftDerivedRack {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ)
    (hmem : ∃ f : LeftDerivedRack hsol hbij →◃ LeftDerivedRack hsol hbij,
      (∀ x, (f x).val = κ x.val) ∧
      f ∈ Set.centralizer (Set.range fun g : Rack.innerAutSubgroup (LeftDerivedRack hsol hbij) ↦
        g.1.toShelfHom)) :
    IsReflection r κ := by
  obtain ⟨f, hfval, hfcent⟩ := hmem
  rw [mem_centralizer_lmlt_end_iff] at hfcent
  rw [isReflection_iff_leftDerivedOp_hom_of_bijective hsol hbij hcent]
  have hf_map : ∀ a b : X, κ (leftDerivedOp hsol.2 a b) = leftDerivedOp hsol.2 (κ a) (κ b) :=
    fun a b ↦ by
      have h := congrArg LeftDerivedRack.val
        (f.map_act (x := LeftDerivedRack.ofVal a) (y := LeftDerivedRack.ofVal b))
      simpa only [LeftDerivedRack.act_val, hfval] using h
  refine ⟨hf_map, fun x y ↦ ?_⟩
  have hf_comm : ∀ a b : X, κ (leftDerivedOp hsol.2 a b) = leftDerivedOp hsol.2 a (κ b) :=
    fun a b ↦ by
      have h := congrArg LeftDerivedRack.val (DFunLike.congr_fun (hfcent (.ofVal a)) (.ofVal b))
      simpa only [shelfHom_mul_apply, leftMul_apply, LeftDerivedRack.act_val, hfval] using h
  rw [hf_map, hf_comm (κ x) y]

/-- Part 2 of `\label{bij_refl:bij_nondeg_sol}`: every $\lambda$-centralizing injective reflection
for $(X, r)$ lies in $C_{\End(X, \triangleright_r)}(\LMlt(X, \triangleright_r))$. -/
theorem mem_centralizer_lmlt_of_mem_injReflectionSet {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) (hinj : κ ∈ injReflectionSet r) :
    ∃ f : LeftDerivedRack hsol hbij →◃ LeftDerivedRack hsol hbij,
      (∀ x, (f x).val = κ x.val) ∧
      f ∈ Set.centralizer (Set.range fun g : Rack.innerAutSubgroup (LeftDerivedRack hsol hbij) ↦
        g.1.toShelfHom) := by
  have ⟨hmap, h1⟩ := (isReflection_iff_leftDerivedOp_hom_of_bijective hsol hbij hcent).mp hinj.1
  let f : LeftDerivedRack hsol hbij →◃ LeftDerivedRack hsol hbij :=
    ⟨fun x ↦ .ofVal (κ x.val), fun {x y} ↦ LeftDerivedRack.ext (hmap x.val y.val)⟩
  refine ⟨f, fun _ ↦ rfl, (mem_centralizer_lmlt_end_iff f).mpr fun x ↦ ?_⟩
  ext y
  change κ (leftDerivedOp hsol.2 x.val y.val) = leftDerivedOp hsol.2 x.val (κ y.val)
  rw [hinj.2 (h1 x.val (κ y.val))]
  exact hmap x.val y.val

/-- Part 3 of `\label{bij_refl:bij_nondeg_sol}`: a $\lambda$-centralizing map $\kappa$ belongs to
$\mathcal{K}_{\mathrm{bij}}(X, r)$ iff it defines an element of
$C_{\Aut(X, \triangleright_r)}(\LMlt(X, \triangleright_r))$. -/
theorem mem_bijReflectionSet_iff_mem_centralizer_lmlt {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) :
    κ ∈ bijReflectionSet r ↔
      ∃ e : LeftDerivedRack hsol hbij ≃◃ LeftDerivedRack hsol hbij,
        (∀ x, (e x).val = κ x.val) ∧
        e ∈ Set.centralizer
          (Rack.innerAutSubgroup (LeftDerivedRack hsol hbij) :
            Set (LeftDerivedRack hsol hbij ≃◃ LeftDerivedRack hsol hbij)) := by
  constructor
  · intro hκ
    obtain ⟨f, hfval, hfcent⟩ :=
      mem_centralizer_lmlt_of_mem_injReflectionSet hsol hbij hcent ⟨hκ.1, hκ.2.1⟩
    have hfbij : Function.Bijective f := by
      have hfeq : (f : LeftDerivedRack hsol hbij → LeftDerivedRack hsol hbij) =
          (LeftDerivedRack.equiv hsol hbij).symm ∘ κ ∘ LeftDerivedRack.equiv hsol hbij := by
        funext x; exact LeftDerivedRack.ext (hfval x)
      rw [hfeq]
      exact (LeftDerivedRack.equiv hsol hbij).symm.bijective.comp
        (hκ.2.comp (LeftDerivedRack.equiv hsol hbij).bijective)
    let e := ShelfEquiv.ofBijective f hfbij
    refine ⟨e, fun x ↦ hfval x, (mem_centralizer_lmlt_aut_iff e).mpr fun x ↦ ?_⟩
    ext y
    exact congrArg LeftDerivedRack.val
      (DFunLike.congr_fun ((mem_centralizer_lmlt_end_iff f).mp hfcent x) y)
  · rintro ⟨e, heval, hecent⟩
    have hrefl : IsReflection r κ := by
      refine isReflection_of_mem_centralizer_lmlt_leftDerivedRack hsol hbij hcent
        ⟨e.toShelfHom, heval, (mem_centralizer_lmlt_end_iff e.toShelfHom).mpr fun x ↦ ?_⟩
      ext y
      exact congrArg LeftDerivedRack.val
        (DFunLike.congr_fun ((mem_centralizer_lmlt_aut_iff e).mp hecent x) y)
    have hκeq : κ =
        (LeftDerivedRack.equiv hsol hbij) ∘ e ∘ (LeftDerivedRack.equiv hsol hbij).symm := by
      funext x; exact (heval (.ofVal x)).symm
    refine ⟨hrefl, ?_⟩
    rw [hκeq]
    exact (LeftDerivedRack.equiv hsol hbij).bijective.comp
      (e.bijective.comp (LeftDerivedRack.equiv hsol hbij).symm.bijective)

/-- Part 1 of `\label{centraliz}`: every endomorphism in $C_{\End(R, \triangleright)}(\LMlt(R))$
is a reflection for `leftShelfSol R`. -/
theorem mem_reflectionSet_leftShelfSol_of_mem_centralizer_lmlt {R : Type*} [Rack R]
    {f : R →◃ R}
    (hf : f ∈ Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom)) :
    (f : R → R) ∈ reflectionSet (leftShelfSol R) := by
  rw [mem_centralizer_lmlt_end_iff] at hf
  rw [mem_reflectionSet_iff, isReflection_leftShelfSol_shelfHom_iff]
  intro x
  ext y
  change f (x ◃ y) = f (f x ◃ y)
  have hx : f (x ◃ y) = x ◃ f y := DFunLike.congr_fun (hf x) y
  have hfx : f (f x ◃ y) = f x ◃ f y := DFunLike.congr_fun (hf (f x)) y
  rw [hx, hfx, ← f.map_act, hx]

/-- Part 2 of `\label{centraliz}`: every injective reflection for `leftShelfSol R` lies in
$C_{\End(R, \triangleright)}(\LMlt(R))$. -/
theorem mem_centralizer_lmlt_of_mem_injReflectionSet_leftShelfSol {R : Type*} [Rack R]
    {κ : R → R} (hinj : κ ∈ injReflectionSet (leftShelfSol R)) :
    ∃ f : R →◃ R, ⇑f = κ ∧
      f ∈ Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom) := by
  have ⟨hmap, h1⟩ := (isReflection_leftShelfSol_rack_iff_pointwise κ).mp hinj.1
  let f : R →◃ R := ⟨κ, hmap _ _⟩
  refine ⟨f, rfl, (mem_centralizer_lmlt_end_iff f).mpr fun x ↦ ?_⟩
  ext y
  change κ (x ◃ y) = x ◃ κ y
  rw [hinj.2 (h1 x (κ y))]
  exact hmap x y

/-- Part 3 of `\label{centraliz}`: `κ ∈ bijReflectionSet (leftShelfSol R)` iff `κ` comes from
$C_{\Aut(R, \triangleright)}(\LMlt(R))$. -/
theorem mem_bijReflectionSet_leftShelfSol_iff_mem_centralizer_lmlt {R : Type*} [Rack R]
    (κ : R → R) :
    κ ∈ bijReflectionSet (leftShelfSol R) ↔
      ∃ e : R ≃◃ R, ⇑e = κ ∧
        e ∈ Set.centralizer (Rack.innerAutSubgroup R : Set (R ≃◃ R)) := by
  constructor
  · intro hκ
    obtain ⟨f, rfl, hfcent⟩ :=
      mem_centralizer_lmlt_of_mem_injReflectionSet_leftShelfSol ⟨hκ.1, hκ.2.1⟩
    let e := ShelfEquiv.ofBijective f hκ.2
    refine ⟨e, rfl, (mem_centralizer_lmlt_aut_iff e).mpr fun x ↦ ?_⟩
    ext y
    exact DFunLike.congr_fun ((mem_centralizer_lmlt_end_iff f).mp hfcent x) y
  · rintro ⟨e, rfl, hecent⟩
    have hfcent : e.toShelfHom ∈
        Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom) := by
      rw [mem_centralizer_lmlt_end_iff]
      intro x
      ext y
      exact DFunLike.congr_fun ((mem_centralizer_lmlt_aut_iff e).mp hecent x) y
    exact ⟨mem_reflectionSet_leftShelfSol_of_mem_centralizer_lmlt hfcent, e.bijective⟩

/-- Set-inclusion form of `\label{centraliz}` (1):
$C_{\End(R, \triangleright)}(\LMlt(R)) \subseteq \mathcal{K}(R, r_\triangleright)$. -/
theorem centralizer_lmlt_end_subset_reflectionSet_leftShelfSol (R : Type*) [Rack R] :
    DFunLike.coe ''
        Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom) ⊆
      reflectionSet (leftShelfSol R) := by
  rintro _ ⟨f, hf, rfl⟩
  exact mem_reflectionSet_leftShelfSol_of_mem_centralizer_lmlt hf

/-- Set-inclusion form of `\label{centraliz}` (2):
$\mathcal{K}_{\mathrm{inj}}(R, r_\triangleright) \subseteq
C_{\End(R, \triangleright)}(\LMlt(R))$. -/
theorem injReflectionSet_leftShelfSol_subset_centralizer_lmlt_end (R : Type*) [Rack R] :
    injReflectionSet (leftShelfSol R) ⊆
      DFunLike.coe ''
        Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom) := by
  intro κ hκ
  obtain ⟨f, rfl, hf⟩ := mem_centralizer_lmlt_of_mem_injReflectionSet_leftShelfSol hκ
  exact ⟨f, hf, rfl⟩

/-- Set-equality form of `\label{centraliz}` (3):
$C_{\Aut(R, \triangleright)}(\LMlt(R)) = \mathcal{K}_{\mathrm{bij}}(R, r_\triangleright)$. -/
theorem bijReflectionSet_leftShelfSol_eq_centralizer_lmlt_aut (R : Type*) [Rack R] :
    bijReflectionSet (leftShelfSol R) =
      DFunLike.coe '' Set.centralizer (Rack.innerAutSubgroup R : Set (R ≃◃ R)) := by
  ext κ
  exact (mem_bijReflectionSet_leftShelfSol_iff_mem_centralizer_lmlt κ).trans
    ⟨fun ⟨e, h1, h2⟩ ↦ ⟨e, h2, h1⟩, fun ⟨e, h2, h1⟩ ↦ ⟨e, h1, h2⟩⟩

/-- Characterization of when $L_a$ of a rack is a reflection for $r_\triangleright$: iff
$L_a \in Z(\LMlt(R, \triangleright))$ (`\label{Lx-commuta}`). -/
theorem mem_reflectionSet_leftShelfSol_leftMul_iff_mem_center {R : Type*} [Rack R] (a : R) :
    (leftMul a : R → R) ∈ reflectionSet (leftShelfSol R) ↔
      (⟨Rack.innerAut a, Rack.innerAut_mem_innerAutSubgroup a⟩ : Rack.innerAutSubgroup R) ∈
        Subgroup.center (Rack.innerAutSubgroup R) := by
  have hbij_iff :
      (leftMul a : R → R) ∈ reflectionSet (leftShelfSol R) ↔
        (leftMul a : R → R) ∈ bijReflectionSet (leftShelfSol R) :=
    ⟨fun h ↦ ⟨h, (Rack.act' a).bijective⟩, fun h ↦ h.1⟩
  rw [hbij_iff, mem_bijReflectionSet_leftShelfSol_iff_mem_centralizer_lmlt,
    Subgroup.mem_center_iff]
  constructor
  · rintro ⟨e, hefun, hecent⟩ g
    have he_eq : e = Rack.innerAut a := ShelfEquiv.ext fun x ↦ congrFun hefun x
    subst he_eq
    ext x
    exact DFunLike.congr_fun (hecent g.1 g.2) x
  · intro hcenter
    exact ⟨Rack.innerAut a, rfl, fun g hg ↦ congrArg Subtype.val (hcenter ⟨g, hg⟩)⟩

end CentralizerCharacterizations

end Papers.arxiv_2405_19105
