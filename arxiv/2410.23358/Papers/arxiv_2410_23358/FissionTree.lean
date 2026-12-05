module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2410_23358.EulerTransform

/-!
# Untwisted Multiplicity-One Fission Trees, Irregular Types, and Euler-Transform Counting

This module formalizes Sections 1.1 and 2.1–2.3 (`\label{sn: counting}`, lines 123–297 and
516–780) of Philip Boalch, *Counting the fission trees and nonabelian Hodge graphs*
(`arXiv:2410.23358v3`):

1. **Untwisted multiplicity-1 fission trees (`FissionTree`)**: sequences of finite node sets
   $J_1, J_2, \dots$ indexed by height $h \in \mathbb{N}_+$ with surjective parent maps
   $\pi_h \colon J_h \twoheadrightarrow J_{h+1}$ such that $|J_h| = 1$ for all sufficiently large
   $h$, together with leaf count $n = |J_1|$,
   slope $k = \min\{h \in \mathbb{N}_+ \mid |J_h| = 1\} - 1$, generic trees (`IsGeneric`),
   levelwise isomorphisms (`FissionTree.Iso`), and isomorphism classes `FissionTreeClass`.
2. **Irregular types of meromorphic connections**: the fission tree $\mathbb{T}(Q)$ attached to
   an irregular type $Q = \sum_{i=1}^k A_i / z^i$ with diagonal coefficients $A_i$, whose height-$h$
   nodes are the simultaneous eigenspaces of the truncation $\tau_h(Q) = \sum_{i \ge h} A_i / z^i$,
   together with the concrete $4$-leaf slope-$3$ witness from Figure 1.
3. **Counting functions $\phi(k, n)$ and $\Phi(k, n)$**: base cases for $k \in \{0, 1, 2\}$ and
   $n = 1$, plus `Phi_zero` and `FissionTreeSlopeLeGraded` (with Lemma 3, Lemma 4, and the iterated
   Euler transform bridge in `FissionTreeEuler.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

open Combinatorics
open scoped Finset

/-- Auxiliary type carrying a value of `α` when `P` holds and a collapsed point when `¬ P`. -/
inductive TruncNode (P : Prop) (α : Type) : Type where
  /-- Node below the truncation height (`P` holds). -/
  | below (h : P) (a : α) : TruncNode P α
  /-- Collapsed root node at or above the truncation height (`¬ P` holds). -/
  | above (h : ¬ P) : TruncNode P α

instance instFiniteTruncNode (P : Prop) (α : Type) [Finite α] : Finite (TruncNode P α) := by
  by_cases hP : P
  · exact Finite.of_surjective (fun a : α ↦ TruncNode.below hP a) fun x ↦ by
      rcases x with ⟨_, a⟩ | hnot
      · exact ⟨a, rfl⟩
      · exact absurd hP hnot
  · refine Finite.of_surjective (fun _ : PUnit ↦ TruncNode.above hP) fun x ↦ ?_
    rcases x with ⟨hp, _⟩ | _
    · exact absurd hp hP
    · exact ⟨PUnit.unit, rfl⟩

/-! ### Untwisted multiplicity-1 fission trees -/

/-- An **untwisted multiplicity-1 fission tree** $\mathbb{T}$, encoded via its finite sets
$J_1, J_2, \dots$ of nodes at each height $h \in \mathbb{N}_+$ and surjective parent maps
$\pi_h \colon J_h \twoheadrightarrow J_{h+1}$ stabilizing to a single node $|J_h| = 1$ for all
sufficiently large $h$. -/
structure FissionTree where
  /-- Node set $J_h$ at height $h \in \mathbb{N}_+$. -/
  J : ℕ+ → Type
  /-- Finiteness of each height level $J_h$. -/
  finiteJ : ∀ h : ℕ+, Finite (J h)
  /-- Parent map $\pi_h \colon J_h \to J_{h+1}$ taking each height-$h$ node to its parent. -/
  π : ∀ h : ℕ+, J h → J (h + 1)
  /-- Each parent map $\pi_h \colon J_h \twoheadrightarrow J_{h+1}$ is surjective. -/
  surjective_π : ∀ h : ℕ+, Function.Surjective (π h)
  /-- Convergence: $|J_h| = 1$ for all sufficiently large heights $h$. -/
  eventually_card_one : ∃ N : ℕ+, ∀ h : ℕ+, N ≤ h → Nat.card (J h) = 1

attribute [instance] FissionTree.finiteJ

namespace FissionTree

/-- Every height level $J_h$ of a `FissionTree` is nonempty. -/
theorem nonempty_J (T : FissionTree) (h : ℕ+) : Nonempty (T.J h) := by
  obtain ⟨N, hN⟩ := T.eventually_card_one
  by_cases hh : N ≤ h
  · exact (Nat.card_pos_iff.mp (by rw [hN h hh]; omega)).1
  · push Not at hh
    have hh' : (h : ℕ) < (N : ℕ) := hh
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (h : ℕ) + d = (N : ℕ) := ⟨(N : ℕ) - (h : ℕ), by omega⟩
    clear hh hh'
    induction d generalizing h with
    | zero =>
      have heq : h = N := Subtype.ext (by change (h : ℕ) = (N : ℕ); omega)
      subst heq
      exact (Nat.card_pos_iff.mp (by rw [hN h le_rfl]; omega)).1
    | succ d ih =>
      have hd' : ((h + 1 : ℕ+) : ℕ) + d = (N : ℕ) := by
        change (h : ℕ) + 1 + d = (N : ℕ); omega
      obtain ⟨y⟩ := ih (h + 1) hd'
      obtain ⟨x, _⟩ := T.surjective_π h y
      exact ⟨x⟩

/-- Every height level $J_h$ of a `FissionTree` has cardinality at least `1`. -/
theorem one_le_card_J (T : FissionTree) (h : ℕ+) : 1 ≤ Nat.card (T.J h) := by
  have _ := T.nonempty_J h
  exact Nat.card_pos

/-- Level cardinalities are nonincreasing with height: $|J_{h+1}| \le |J_h|$. -/
theorem card_J_succ_le (T : FissionTree) (h : ℕ+) :
    Nat.card (T.J (h + 1)) ≤ Nat.card (T.J h) :=
  Nat.card_le_card_of_surjective (T.π h) (T.surjective_π h)

/-- Level cardinalities are antitone: if $h_1 \le h_2$, then $|J_{h_2}| \le |J_{h_1}|$. -/
theorem card_J_anti (T : FissionTree) {h₁ h₂ : ℕ+} (hle : h₁ ≤ h₂) :
    Nat.card (T.J h₂) ≤ Nat.card (T.J h₁) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (h₁ : ℕ) + d = (h₂ : ℕ) := by
    have hle' : (h₁ : ℕ) ≤ (h₂ : ℕ) := hle
    exact ⟨(h₂ : ℕ) - (h₁ : ℕ), by omega⟩
  clear hle
  induction d generalizing h₂ with
  | zero =>
    have heq : h₁ = h₂ := Subtype.ext (by change (h₁ : ℕ) = (h₂ : ℕ); omega)
    rw [heq]
  | succ d ih =>
    let hm : ℕ+ := ⟨(h₁ : ℕ) + d, by have := h₁.pos; omega⟩
    have hm1 : hm + 1 = h₂ := Subtype.ext (by change (h₁ : ℕ) + d + 1 = (h₂ : ℕ); omega)
    rw [← hm1]
    exact (T.card_J_succ_le hm).trans (ih rfl)

/-- Helper constructing `Unique (T.J h)` from `Nat.card (T.J h) = 1`. -/
@[instance_reducible] private noncomputable def uniqueOfCardEqOne_aux (T : FissionTree) (h : ℕ+)
    (hc : Nat.card (T.J h) = 1) : Unique (T.J h) := by
  let _ : Subsingleton (T.J h) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let _ : Inhabited (T.J h) := ⟨Classical.choice (T.nonempty_J h)⟩
  exact Unique.mk' _

/-- `Subsingleton` instance on `T.J h` when `Nat.card (T.J h) = 1`. -/
theorem subsingleton_of_card_eq_one (T : FissionTree) (h : ℕ+) (hc : Nat.card (T.J h) = 1) :
    Subsingleton (T.J h) :=
  Finite.card_le_one_iff_subsingleton.mp (by omega)

/-- The number of leaves $n = |J_1|$ of an untwisted multiplicity-1 fission tree. -/
noncomputable def numLeaves (T : FissionTree) : ℕ := Nat.card (T.J 1)

/-- Definitional unfolding of `FissionTree.numLeaves`. -/
theorem numLeaves_def (T : FissionTree) : T.numLeaves = Nat.card (T.J 1) := rfl

/-- Every `FissionTree` has at least `1` leaf. -/
theorem one_le_numLeaves (T : FissionTree) : 1 ≤ T.numLeaves := T.one_le_card_J 1

theorem exists_nat_card_one (T : FissionTree) :
    ∃ k : ℕ, ∀ h : ℕ+, k + 1 ≤ (h : ℕ) → Nat.card (T.J h) = 1 := by
  obtain ⟨N, hN⟩ := T.eventually_card_one
  refine ⟨(N : ℕ) - 1, fun h hh ↦ hN h (Subtype.mk_le_mk.mpr ?_)⟩
  have hNpos : 1 ≤ (N : ℕ) := N.pos
  change (N : ℕ) ≤ (h : ℕ)
  omega

/-- The **slope** $k = \min\{i \in \mathbb{N}_+ \mid |J_i| = 1\} - 1$ of a fission tree. -/
noncomputable def slope (T : FissionTree) : ℕ :=
  by classical exact Nat.find T.exists_nat_card_one

/-- Universal characterization of `T.slope ≤ k`: the level at height $k + 1$ has cardinality `1`. -/
theorem slope_le_iff (T : FissionTree) (k : ℕ) :
    T.slope ≤ k ↔ Nat.card (T.J k.succPNat) = 1 := by
  classical
  dsimp only [slope]
  refine ⟨fun hle ↦ Nat.find_spec T.exists_nat_card_one k.succPNat
    (by change Nat.find T.exists_nat_card_one + 1 ≤ k + 1; omega), fun h1 ↦ ?_⟩
  exact Nat.find_min' T.exists_nat_card_one fun h hh ↦ by
    have hle1 : Nat.card (T.J h) ≤ 1 := h1 ▸ T.card_J_anti (Subtype.mk_le_mk.mpr hh)
    have hge1 := T.one_le_card_J h
    omega

/-- Above height `T.slope + 1`, every level has cardinality `1`. -/
theorem card_J_eq_one_of_slope_lt (T : FissionTree) {h : ℕ+} (hh : T.slope < (h : ℕ)) :
    Nat.card (T.J h) = 1 := by
  have h1 := (T.slope_le_iff ((h : ℕ) - 1)).mp (by omega)
  have heq : ((h : ℕ) - 1).succPNat = h := Subtype.ext (by change (h : ℕ) - 1 + 1 = (h : ℕ); omega)
  rwa [heq] at h1

/-- At or below height `T.slope`, every level has cardinality at least `2`. -/
theorem two_le_card_J_of_le_slope (T : FissionTree) {h : ℕ+} (hh : (h : ℕ) ≤ T.slope) :
    2 ≤ Nat.card (T.J h) := by
  by_contra hlt
  have h1 : Nat.card (T.J h) = 1 := by have := T.one_le_card_J h; omega
  have hpos : 1 ≤ (h : ℕ) := h.pos
  have hle : T.slope ≤ (h : ℕ) - 1 := (T.slope_le_iff ((h : ℕ) - 1)).mpr (by
    have heq : ((h : ℕ) - 1).succPNat = h :=
      Subtype.ext (by change (h : ℕ) - 1 + 1 = (h : ℕ); omega)
    rwa [heq])
  omega

/-- Exact characterization of `T.slope = k`. -/
theorem slope_eq_iff (T : FissionTree) (k : ℕ) :
    T.slope = k ↔
      Nat.card (T.J k.succPNat) = 1 ∧
        ∀ h : ℕ+, (h : ℕ) ≤ k → 2 ≤ Nat.card (T.J h) := by
  refine ⟨fun hk ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · subst hk
    exact ⟨(T.slope_le_iff T.slope).mp le_rfl, fun h hh ↦ T.two_le_card_J_of_le_slope hh⟩
  · have hle : T.slope ≤ k := (T.slope_le_iff k).mpr h1
    by_contra hne
    have hge2 := h2 T.slope.succPNat (by change T.slope + 1 ≤ k; omega)
    have heq1 := (T.slope_le_iff T.slope).mp le_rfl
    omega

/-- A fission tree has slope `0` if and only if it has `1` leaf. -/
theorem slope_eq_zero_iff (T : FissionTree) : T.slope = 0 ↔ T.numLeaves = 1 := by
  rw [← Nat.le_zero, slope_le_iff, numLeaves_def]
  rfl

/-- A fission tree is **generic** if it has a unique branching height. -/
def IsGeneric (T : FissionTree) : Prop :=
  ∃! h : ℕ+, ¬ Function.Bijective (T.π h)

/-- Every fission tree of slope `1` is generic (branching solely at height `1`). -/
theorem isGeneric_of_slope_eq_one {T : FissionTree} (hs : T.slope = 1) : T.IsGeneric := by
  refine ⟨1, ?_, fun h hh ↦ ?_⟩
  · intro hbij
    have hcard := Nat.card_congr (Equiv.ofBijective (T.π 1) hbij)
    have h2 : 2 ≤ Nat.card (T.J 1) := T.two_le_card_J_of_le_slope (by change 1 ≤ T.slope; omega)
    have h1 : Nat.card (T.J (1 : ℕ).succPNat) = 1 := (T.slope_le_iff 1).mp (by omega)
    change Nat.card (T.J (1 + 1)) = 1 at h1
    omega
  · by_contra hne
    have hne1 : (h : ℕ) ≠ 1 := Subtype.coe_ne_coe.mpr hne
    have hge2 : 2 ≤ (h : ℕ) := by have := h.pos; omega
    let _ := T.subsingleton_of_card_eq_one h (T.card_J_eq_one_of_slope_lt (by omega))
    let _ := T.subsingleton_of_card_eq_one (h + 1)
      (T.card_J_eq_one_of_slope_lt (by change T.slope < (h : ℕ) + 1; omega))
    exact hh ⟨fun a b _ ↦ Subsingleton.elim a b, T.surjective_π h⟩

/-- Shift a positive natural number `h` upward by `d : ℕ`. -/
def addPNat (h : ℕ+) (d : ℕ) : ℕ+ :=
  ⟨(h : ℕ) + d, by have := h.pos; omega⟩

@[simp] theorem addPNat_zero (h : ℕ+) : addPNat h 0 = h :=
  Subtype.ext (Nat.add_zero _)

@[simp] theorem addPNat_succ (h : ℕ+) (d : ℕ) : addPNat h (d + 1) = addPNat h d + 1 :=
  Subtype.ext (Nat.add_assoc _ d 1)

private theorem le_addPNat (h : ℕ+) (d : ℕ) : h ≤ addPNat h d :=
  Subtype.mk_le_mk.mpr (Nat.le_add_right _ d)

/-- Iterated parent map along `d` steps starting from height `h₁`. -/
def ancestorAddPNat (T : FissionTree) (h₁ : ℕ+) : ∀ d : ℕ, T.J h₁ → T.J (addPNat h₁ d)
  | 0, x => (addPNat_zero h₁) ▸ x
  | d + 1, x => (addPNat_succ h₁ d) ▸ T.π (addPNat h₁ d) (T.ancestorAddPNat h₁ d x)

/-- Iterated ancestor projection from height `h₁` to height `h₂` (`h₁ ≤ h₂`). -/
def ancestor (T : FissionTree) {h₁ h₂ : ℕ+} (hle : h₁ ≤ h₂) : T.J h₁ → T.J h₂ :=
  fun x ↦
    have hd : addPNat h₁ ((h₂ : ℕ) - (h₁ : ℕ)) = h₂ :=
      Subtype.ext (by
        have hle' : (h₁ : ℕ) ≤ (h₂ : ℕ) := hle
        change (h₁ : ℕ) + ((h₂ : ℕ) - (h₁ : ℕ)) = (h₂ : ℕ); omega)
    hd ▸ T.ancestorAddPNat h₁ ((h₂ : ℕ) - (h₁ : ℕ)) x

theorem ancestor_rec_zero (T : FissionTree) (h : ℕ+) (x : T.J h) :
    T.ancestor le_rfl x = x := by
  dsimp only [ancestor]
  have haux : ∀ (d : ℕ) (hd : addPNat h d = h), hd ▸ T.ancestorAddPNat h d x = x := by
    intro d hd
    cases d with
    | zero => rfl
    | succ d =>
      have hne : (h : ℕ) + (d + 1) = (h : ℕ) := Subtype.ext_iff.mp hd
      omega
  exact haux ((h : ℕ) - (h : ℕ)) _

theorem ancestor_step_right (T : FissionTree) {h₁ h₂ : ℕ+} (hle : h₁ ≤ h₂)
    (x : T.J h₁) :
    T.ancestor (hle.trans (Subtype.mk_le_mk.mpr (Nat.le_succ _))) x =
      T.π h₂ (T.ancestor hle x) := by
  dsimp only [ancestor]
  have hd : ((h₂ + 1 : ℕ+) : ℕ) - (h₁ : ℕ) = ((h₂ : ℕ) - (h₁ : ℕ)) + 1 := by
    have hle' : (h₁ : ℕ) ≤ (h₂ : ℕ) := hle
    change (h₂ : ℕ) + 1 - (h₁ : ℕ) = (h₂ : ℕ) - (h₁ : ℕ) + 1; omega
  have haux : ∀ (d1 d0 : ℕ) (heq : d1 = d0 + 1)
      (hd1 : addPNat h₁ d1 = h₂ + 1) (hd0 : addPNat h₁ d0 = h₂),
      hd1 ▸ T.ancestorAddPNat h₁ d1 x = T.π h₂ (hd0 ▸ T.ancestorAddPNat h₁ d0 x) := by
    rintro _ d0 rfl hd1 hd0
    subst hd0
    rfl
  exact haux (((h₂ + 1 : ℕ+) : ℕ) - (h₁ : ℕ)) ((h₂ : ℕ) - (h₁ : ℕ)) hd _ _

private theorem ancestor_step_left_of_eq (T : FissionTree) {h₁ h₂ h₂' : ℕ+}
    (hle : h₁ + 1 ≤ h₂) (hle' : h₁ + 1 ≤ h₂') (heq : h₂ = h₂') (x : T.J h₁)
    (hrec : T.ancestor hle' (T.π h₁ x) =
      T.ancestor ((Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans hle') x) :
    T.ancestor hle (T.π h₁ x) =
      T.ancestor ((Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans hle) x := by
  subst heq
  exact hrec

private theorem ancestor_step_left_addPNat (T : FissionTree) (h₁ : ℕ+) (d : ℕ) (x : T.J h₁) :
    T.ancestor (le_addPNat (h₁ + 1) d) (T.π h₁ x) =
      T.ancestor ((Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans (le_addPNat (h₁ + 1) d)) x := by
  induction d with
  | zero =>
    refine ancestor_step_left_of_eq T _ le_rfl (addPNat_zero _) x ?_
    exact (T.ancestor_rec_zero (h₁ + 1) (T.π h₁ x)).trans
      ((congrArg (T.π h₁) (T.ancestor_rec_zero h₁ x)).symm.trans
        (T.ancestor_step_right le_rfl x).symm)
  | succ d ih =>
    have hle1 : h₁ + 1 ≤ addPNat (h₁ + 1) d + 1 :=
      (le_addPNat (h₁ + 1) d).trans (Subtype.mk_le_mk.mpr (Nat.le_succ _))
    refine ancestor_step_left_of_eq T _ hle1 (addPNat_succ _ d) x ?_
    calc T.ancestor hle1 (T.π h₁ x)
      _ = T.π (addPNat (h₁ + 1) d) (T.ancestor (le_addPNat (h₁ + 1) d) (T.π h₁ x)) :=
          T.ancestor_step_right (le_addPNat (h₁ + 1) d) (T.π h₁ x)
      _ = T.π (addPNat (h₁ + 1) d)
            (T.ancestor ((Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans (le_addPNat (h₁ + 1) d)) x) :=
          congrArg _ ih
      _ = T.ancestor ((Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans hle1) x :=
          (T.ancestor_step_right
            ((Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans (le_addPNat (h₁ + 1) d)) x).symm

theorem ancestor_step_left (T : FissionTree) {h₁ h₂ : ℕ+} (hle : h₁ + 1 ≤ h₂)
    (x : T.J h₁) :
    T.ancestor hle (T.π h₁ x) =
      T.ancestor ((Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans hle) x := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, addPNat (h₁ + 1) d = h₂ :=
    ⟨(h₂ : ℕ) - ((h₁ : ℕ) + 1), Subtype.ext (by
      have hle' : (h₁ : ℕ) + 1 ≤ (h₂ : ℕ) := hle
      change (h₁ : ℕ) + 1 + ((h₂ : ℕ) - ((h₁ : ℕ) + 1)) = (h₂ : ℕ); omega)⟩
  revert hle
  subst hd
  intro _
  exact ancestor_step_left_addPNat T h₁ d x

/-- An **isomorphism** $e \colon \mathbb{T}_1 \xrightarrow{\sim} \mathbb{T}_2$ of fission trees
is a family of bijections $e_h \colon J_h(\mathbb{T}_1) \simeq J_h(\mathbb{T}_2)$ commuting with
all parent maps. -/
structure Iso (T₁ T₂ : FissionTree) where
  /-- Levelwise bijection at each height $h \in \mathbb{N}_+$. -/
  levelEquiv : ∀ h : ℕ+, T₁.J h ≃ T₂.J h
  /-- Commutation with parent maps: $e_{h+1}(\pi_h(x)) = \pi_h(e_h(x))$. -/
  comm : ∀ (h : ℕ+) (x : T₁.J h), levelEquiv (h + 1) (T₁.π h x) = T₂.π h (levelEquiv h x)

/-- Extensionality for fission tree isomorphisms. -/
@[ext] theorem Iso.ext {T₁ T₂ : FissionTree} {e₁ e₂ : T₁.Iso T₂}
    (h : ∀ h x, e₁.levelEquiv h x = e₂.levelEquiv h x) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; funext h'; ext x; exact h h' x

/-- Identity isomorphism of a fission tree. -/
def Iso.refl (T : FissionTree) : T.Iso T where
  levelEquiv _ := Equiv.refl _
  comm _ _ := rfl

/-- Inverse of a fission tree isomorphism. -/
def Iso.symm {T₁ T₂ : FissionTree} (e : T₁.Iso T₂) : T₂.Iso T₁ where
  levelEquiv h := (e.levelEquiv h).symm
  comm h y := by
    apply (e.levelEquiv (h + 1)).injective
    rw [e.comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Composition of fission tree isomorphisms. -/
def Iso.trans {T₁ T₂ T₃ : FissionTree} (e₁ : T₁.Iso T₂) (e₂ : T₂.Iso T₃) : T₁.Iso T₃ where
  levelEquiv h := (e₁.levelEquiv h).trans (e₂.levelEquiv h)
  comm h x := by dsimp; rw [e₁.comm, e₂.comm]

private theorem Iso.ancestor_comm_of_eq {T₁ T₂ : FissionTree} (e : T₁.Iso T₂)
    {h₁ h₂ h₂' : ℕ+} (hle : h₁ ≤ h₂) (hle' : h₁ ≤ h₂') (heq : h₂ = h₂') (x : T₁.J h₁)
    (hrec : e.levelEquiv h₂' (T₁.ancestor hle' x) = T₂.ancestor hle' (e.levelEquiv h₁ x)) :
    e.levelEquiv h₂ (T₁.ancestor hle x) = T₂.ancestor hle (e.levelEquiv h₁ x) := by
  subst heq
  exact hrec

private theorem Iso.ancestor_comm_addPNat {T₁ T₂ : FissionTree} (e : T₁.Iso T₂)
    (h₁ : ℕ+) (d : ℕ) (x : T₁.J h₁) :
    e.levelEquiv (addPNat h₁ d) (T₁.ancestor (le_addPNat h₁ d) x) =
      T₂.ancestor (le_addPNat h₁ d) (e.levelEquiv h₁ x) := by
  induction d generalizing h₁ x with
  | zero =>
    refine e.ancestor_comm_of_eq _ le_rfl (addPNat_zero _) x ?_
    rw [T₁.ancestor_rec_zero, T₂.ancestor_rec_zero]
  | succ d ih =>
    have hshift : addPNat h₁ (d + 1) = addPNat (h₁ + 1) d :=
      Subtype.ext (by change (h₁ : ℕ) + (d + 1) = (h₁ : ℕ) + 1 + d; omega)
    have hh1 : h₁ + 1 ≤ addPNat h₁ (d + 1) := hshift ▸ le_addPNat (h₁ + 1) d
    have hstep1 : T₁.ancestor (le_addPNat h₁ (d + 1)) x = T₁.ancestor hh1 (T₁.π h₁ x) :=
      (T₁.ancestor_step_left hh1 x).symm
    have hstep2 : T₂.ancestor (le_addPNat h₁ (d + 1)) (e.levelEquiv h₁ x) =
        T₂.ancestor hh1 (T₂.π h₁ (e.levelEquiv h₁ x)) :=
      (T₂.ancestor_step_left hh1 (e.levelEquiv h₁ x)).symm
    rw [hstep1, hstep2, ← e.comm]
    refine e.ancestor_comm_of_eq hh1 (le_addPNat (h₁ + 1) d) hshift (T₁.π h₁ x) ?_
    exact ih (h₁ + 1) (T₁.π h₁ x)

/-- Isomorphisms commute with iterated ancestor projections. -/
theorem Iso.ancestor_comm {T₁ T₂ : FissionTree} (e : T₁.Iso T₂) {h₁ h₂ : ℕ+}
    (hle : h₁ ≤ h₂) (x : T₁.J h₁) :
    e.levelEquiv h₂ (T₁.ancestor hle x) = T₂.ancestor hle (e.levelEquiv h₁ x) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, addPNat h₁ d = h₂ :=
    ⟨(h₂ : ℕ) - (h₁ : ℕ), Subtype.ext (by
      have hle' : (h₁ : ℕ) ≤ (h₂ : ℕ) := hle
      change (h₁ : ℕ) + ((h₂ : ℕ) - (h₁ : ℕ)) = (h₂ : ℕ); omega)⟩
  revert hle
  subst hd
  intro _
  exact e.ancestor_comm_addPNat h₁ d x

/-- Isomorphic fission trees have the same number of leaves. -/
theorem Iso.numLeaves_eq {T₁ T₂ : FissionTree} (e : T₁.Iso T₂) :
    T₁.numLeaves = T₂.numLeaves :=
  Nat.card_congr (e.levelEquiv 1)

/-- Isomorphic fission trees have the same slope. -/
theorem Iso.slope_eq {T₁ T₂ : FissionTree} (e : T₁.Iso T₂) :
    T₁.slope = T₂.slope := by
  have hcard : ∀ h : ℕ+, Nat.card (T₁.J h) = Nat.card (T₂.J h) :=
    fun h ↦ Nat.card_congr (e.levelEquiv h)
  apply le_antisymm
  · rw [slope_le_iff, hcard, ← slope_le_iff]
  · rw [slope_le_iff, ← hcard, ← slope_le_iff]

end FissionTree

/-! ### Small `Fin`-indexed skeleton and isomorphism classes `FissionTreeClass` -/

/-- A canonical `Fin`-indexed fission tree representative (`Type 0`), whose level-$h$ carrier is
`Fin (size h)`. Used to form the small quotient `FissionTreeClass` of isomorphism classes. -/
structure CanonicalFissionTree where
  /-- Level sizes $|J_h|$. -/
  size : ℕ+ → ℕ
  /-- Surjective parent maps between `Fin (size h)` and `Fin (size (h + 1))`. -/
  π : ∀ h : ℕ+, Fin (size h) → Fin (size (h + 1))
  /-- Surjectivity of each parent map. -/
  surjective_π : ∀ h : ℕ+, Function.Surjective (π h)
  /-- Stabilization to size `1` for all sufficiently large heights. -/
  eventually_one : ∃ N : ℕ+, ∀ h : ℕ+, N ≤ h → size h = 1

/-- View a `CanonicalFissionTree` as a general `FissionTree`. -/
def CanonicalFissionTree.toFissionTree (C : CanonicalFissionTree) : FissionTree where
  J h := Fin (C.size h)
  finiteJ _ := inferInstance
  π := C.π
  surjective_π := C.surjective_π
  eventually_card_one := by
    obtain ⟨N, hN⟩ := C.eventually_one
    exact ⟨N, fun h hh ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_fin, hN h hh]⟩

/-- Normalize any `FissionTree` to a `CanonicalFissionTree` on `Fin (Nat.card (T.J h))`. -/
noncomputable def FissionTree.toCanonical (T : FissionTree) : CanonicalFissionTree where
  size h := Nat.card (T.J h)
  π h i :=
    let _ := Fintype.ofFinite (T.J h)
    let _ := Fintype.ofFinite (T.J (h + 1))
    let e₁ : T.J h ≃ Fin (Nat.card (T.J h)) :=
      Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
    let e₂ : T.J (h + 1) ≃ Fin (Nat.card (T.J (h + 1))) :=
      Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
    e₂ (T.π h (e₁.symm i))
  surjective_π h := by
    let _ := Fintype.ofFinite (T.J h)
    let _ := Fintype.ofFinite (T.J (h + 1))
    let e₁ : T.J h ≃ Fin (Nat.card (T.J h)) :=
      Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
    let e₂ : T.J (h + 1) ≃ Fin (Nat.card (T.J (h + 1))) :=
      Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
    exact e₂.surjective.comp ((T.surjective_π h).comp e₁.symm.surjective)
  eventually_one := T.eventually_card_one

/-- Every `FissionTree` is canonically isomorphic to `T.toCanonical.toFissionTree`. -/
noncomputable def FissionTree.isoToCanonical (T : FissionTree) :
    T.toCanonical.toFissionTree.Iso T where
  levelEquiv h := by
    let _ := Fintype.ofFinite (T.J h)
    exact (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  comm h i := by
    dsimp only [FissionTree.toCanonical, CanonicalFissionTree.toFissionTree]
    exact Equiv.symm_apply_apply _ _

/-- Isomorphism setoid on canonical fission tree representatives. -/
def canonicalFissionTreeSetoid : Setoid CanonicalFissionTree where
  r C₁ C₂ := Nonempty (C₁.toFissionTree.Iso C₂.toFissionTree)
  iseqv :=
    { refl := fun _ ↦ ⟨FissionTree.Iso.refl _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- The type of **isomorphism classes of untwisted multiplicity-1 fission trees**. -/
def FissionTreeClass : Type := Quotient canonicalFissionTreeSetoid

namespace FissionTreeClass

/-- Map any `FissionTree` to its isomorphism class in `FissionTreeClass`. -/
noncomputable def of (T : FissionTree) : FissionTreeClass :=
  Quotient.mk canonicalFissionTreeSetoid T.toCanonical

/-- Two fission trees have the same image under `FissionTreeClass.of` if and only if they are
isomorphic. -/
theorem of_eq_iff {T₁ T₂ : FissionTree} :
    of T₁ = of T₂ ↔ Nonempty (T₁.Iso T₂) := by
  change Quotient.mk canonicalFissionTreeSetoid T₁.toCanonical =
    Quotient.mk canonicalFissionTreeSetoid T₂.toCanonical ↔ Nonempty (T₁.Iso T₂)
  rw [Quotient.eq]
  change Nonempty (T₁.toCanonical.toFissionTree.Iso T₂.toCanonical.toFissionTree) ↔
    Nonempty (T₁.Iso T₂)
  exact ⟨fun ⟨e⟩ ↦ ⟨T₁.isoToCanonical.symm.trans (e.trans T₂.isoToCanonical)⟩,
    fun ⟨e⟩ ↦ ⟨T₁.isoToCanonical.trans (e.trans T₂.isoToCanonical.symm)⟩⟩

/-- `FissionTreeClass.of` is surjective. -/
theorem surjective_of : Function.Surjective of := by
  intro c
  obtain ⟨C, rfl⟩ := Quotient.exists_rep c
  exact ⟨C.toFissionTree, Quotient.sound ⟨C.toFissionTree.isoToCanonical⟩⟩

/-- Number of leaves of an isomorphism class of fission trees. -/
noncomputable def numLeaves : FissionTreeClass → ℕ :=
  Quotient.lift (fun C ↦ C.toFissionTree.numLeaves) fun _ _ ⟨e⟩ ↦ e.numLeaves_eq

/-- Slope of an isomorphism class of fission trees. -/
noncomputable def slope : FissionTreeClass → ℕ :=
  Quotient.lift (fun C ↦ C.toFissionTree.slope) fun _ _ ⟨e⟩ ↦ e.slope_eq

/-- `numLeaves` of `FissionTreeClass.of T` equals `T.numLeaves`. -/
@[simp] theorem numLeaves_of (T : FissionTree) : (of T).numLeaves = T.numLeaves :=
  T.isoToCanonical.numLeaves_eq

/-- `slope` of `FissionTreeClass.of T` equals `T.slope`. -/
@[simp] theorem slope_of (T : FissionTree) : (of T).slope = T.slope :=
  T.isoToCanonical.slope_eq

end FissionTreeClass

/-! ### Irregular types and their fission trees (§1.1, §2.1) -/

/-- The equivalence relation on `Fin n` identifying indices with equal diagonal entries in the
height-$h$ truncation $\tau_h(Q) = \sum_{i \ge h} A_i / z^i$ of an irregular type
$Q = \sum_{i=1}^k A_i / z^i$. -/
def irregularTruncationSetoid {k n : ℕ} (A : Fin k → Fin n → ℂ) (h : ℕ+) : Setoid (Fin n) where
  r a b := ∀ i : Fin k, (h : ℕ) ≤ i.val + 1 → A i a = A i b
  iseqv :=
    { refl := fun _ _ _ ↦ rfl
      symm := fun hab i hi ↦ (hab i hi).symm
      trans := fun hab hbc i hi ↦ (hab i hi).trans (hbc i hi) }

/-- The **fission tree $\mathbb{T}(Q)$** determined by a diagonal irregular type
$Q = \sum_{i=1}^k A_i / z^i$ on $\mathbb{C}^n$ ($n \ge 1$), whose level-$h$ nodes are the
simultaneous eigenspaces of $\tau_h(Q) = \sum_{i \ge h} A_i / z^i$. -/
def irregularTypeFissionTree {k n : ℕ} [NeZero n] (A : Fin k → Fin n → ℂ) :
    FissionTree where
  J h := Quotient (irregularTruncationSetoid A h)
  finiteJ _ := inferInstance
  π h := Quotient.map' id fun a b hab i hi ↦
    hab i (by change (h : ℕ) + 1 ≤ i.val + 1 at hi; omega)
  surjective_π _ y := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk _ a, rfl⟩
  eventually_card_one := by
    refine ⟨k.succPNat, fun h hh ↦ ?_⟩
    have _ : Subsingleton (Quotient (irregularTruncationSetoid A h)) := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      exact Quotient.sound fun i hi ↦ by
        have hk1 : k + 1 ≤ (h : ℕ) := hh
        have hi_lt : i.val < k := i.isLt
        omega
    have _ : Nonempty (Quotient (irregularTruncationSetoid A h)) :=
      ⟨Quotient.mk _ ⟨0, NeZero.pos n⟩⟩
    exact Nat.card_unique

/-- The concrete Figure 1 irregular type $Q = A/z^3 + B/z^2 + C/z$ on $\mathbb{C}^4$ with
$A = \mathrm{diag}(0,0,1,1)$, $B = \mathrm{diag}(0,0,0,1)$, $C = \mathrm{diag}(1,0,0,0)$
(lines 265–266). -/
def irregularTypeExampleDiag : Fin 3 → Fin 4 → ℂ
  | ⟨0, _⟩ => ![1, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 0, 0, 1]
  | ⟨2, _⟩ => ![0, 0, 1, 1]

/-- The Figure 1 irregular type has `4` leaves (`|J_1| = 4`). -/
theorem numLeaves_irregularTypeExampleDiag :
    (irregularTypeFissionTree irregularTypeExampleDiag).numLeaves = 4 := by
  rw [FissionTree.numLeaves_def]
  have hinj : Function.Injective
      (Quotient.mk (irregularTruncationSetoid irregularTypeExampleDiag 1)) := by
    intro a b hab
    have h := Quotient.exact hab
    have hall : ∀ i : Fin 3, irregularTypeExampleDiag i a = irregularTypeExampleDiag i b :=
      fun i ↦ h i (Nat.le_add_left 1 i.val)
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    fin_cases a <;> fin_cases b <;> simp [irregularTypeExampleDiag] at h0 h1 h2 ⊢
  have e : Fin 4 ≃ (irregularTypeFissionTree irregularTypeExampleDiag).J 1 :=
    Equiv.ofBijective _ ⟨hinj, Quotient.mk_surjective⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The Figure 1 irregular type has slope `3` (`|J_3| = 2`, `|J_4| = 1`). -/
theorem slope_irregularTypeExampleDiag :
    (irregularTypeFissionTree irregularTypeExampleDiag).slope = 3 := by
  rw [FissionTree.slope_eq_iff]
  refine ⟨?_, fun h hh ↦ ?_⟩
  · have _ :
        Subsingleton
          ((irregularTypeFissionTree irregularTypeExampleDiag).J (3 : ℕ).succPNat) := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      exact Quotient.sound fun i hi ↦ by fin_cases i <;> simp at hi
    have _ : Nonempty
        ((irregularTypeFissionTree irregularTypeExampleDiag).J (3 : ℕ).succPNat) :=
      ⟨Quotient.mk _ 0⟩
    exact Nat.card_unique
  · have hne : Quotient.mk (irregularTruncationSetoid irregularTypeExampleDiag h) 0 ≠
        Quotient.mk (irregularTruncationSetoid irregularTypeExampleDiag h) 3 := by
      intro heq
      have h2 := Quotient.exact heq ⟨2, by decide⟩ (by change (h : ℕ) ≤ 3; omega)
      simp [irregularTypeExampleDiag] at h2
    let _ := Fintype.ofFinite ((irregularTypeFissionTree irregularTypeExampleDiag).J h)
    rw [Nat.card_eq_fintype_card]
    exact Finset.one_lt_card.mpr ⟨_, Finset.mem_univ _, _, Finset.mem_univ _, hne⟩

/-! ### Counting functions $\phi(k, n)$ and $\Phi(k, n)$ and base cases -/

/-- $\phi(k, n)$: the number of isomorphism classes of untwisted multiplicity-1 fission trees of
slope $k$ with $n$ leaves. -/
noncomputable def phi (k n : ℕ) : ℕ :=
  Nat.card {c : FissionTreeClass // c.slope = k ∧ c.numLeaves = n}

/-- $\Phi(k, n)$: the number of isomorphism classes of untwisted multiplicity-1 fission trees of
slope $\le k$ with $n$ leaves. -/
noncomputable def Phi (k n : ℕ) : ℕ :=
  Nat.card {c : FissionTreeClass // c.slope ≤ k ∧ c.numLeaves = n}

/-- Definitional unfolding of `phi`. -/
theorem phi_def (k n : ℕ) :
    phi k n = Nat.card {c : FissionTreeClass // c.slope = k ∧ c.numLeaves = n} := rfl

/-- Definitional unfolding of `Phi`. -/
theorem Phi_def (k n : ℕ) :
    Phi k n = Nat.card {c : FissionTreeClass // c.slope ≤ k ∧ c.numLeaves = n} := rfl

/-- At `n = 0`, there are no fission trees (`phi k 0 = 0` and `Phi k 0 = 0`). -/
@[simp] theorem phi_zero_right (k : ℕ) : phi k 0 = 0 := by
  have hemp : IsEmpty {c : FissionTreeClass // c.slope = k ∧ c.numLeaves = 0} := by
    refine ⟨fun ⟨c, _, hn⟩ ↦ ?_⟩
    obtain ⟨T, rfl⟩ := FissionTreeClass.surjective_of c
    rw [FissionTreeClass.numLeaves_of] at hn
    have := T.one_le_numLeaves; omega
  rw [phi_def, Nat.card_of_isEmpty]

/-- At `n = 0`, `Phi k 0 = 0`. -/
@[simp] theorem Phi_zero_right (k : ℕ) : Phi k 0 = 0 := by
  have hemp : IsEmpty {c : FissionTreeClass // c.slope ≤ k ∧ c.numLeaves = 0} := by
    refine ⟨fun ⟨c, _, hn⟩ ↦ ?_⟩
    obtain ⟨T, rfl⟩ := FissionTreeClass.surjective_of c
    rw [FissionTreeClass.numLeaves_of] at hn
    have := T.one_le_numLeaves; omega
  rw [Phi_def, Nat.card_of_isEmpty]

/-- Base case: $\phi(0, 1) = 1$. -/
@[simp] theorem phi_zero_one : phi 0 1 = 1 := by
  let T₀ : FissionTree :=
    { J := fun _ ↦ PUnit
      finiteJ := fun _ ↦ inferInstance
      π := fun _ _ ↦ PUnit.unit
      surjective_π := fun _ _ ↦ ⟨PUnit.unit, rfl⟩
      eventually_card_one := ⟨1, fun _ _ ↦ Nat.card_unique⟩ }
  have huniq : Unique {c : FissionTreeClass // c.slope = 0 ∧ c.numLeaves = 1} :=
    { default := ⟨FissionTreeClass.of T₀, by
        rw [FissionTreeClass.slope_of, FissionTreeClass.numLeaves_of, FissionTree.slope_eq_zero_iff]
        exact ⟨Nat.card_unique, Nat.card_unique⟩⟩
      uniq := by
        rintro ⟨c, _, hn⟩
        obtain ⟨T, rfl⟩ := FissionTreeClass.surjective_of c
        rw [FissionTreeClass.numLeaves_of, FissionTree.numLeaves_def] at hn
        apply Subtype.ext
        rw [FissionTreeClass.of_eq_iff]
        have hcard : ∀ h : ℕ+, Nat.card (T.J h) = 1 := fun h ↦ by
          have h1le : (1 : ℕ+) ≤ h := Subtype.mk_le_mk.mpr h.pos
          have hle := T.card_J_anti h1le
          have hge := T.one_le_card_J h
          omega
        refine ⟨{ levelEquiv := fun h ↦ ?_, comm := fun _ _ ↦ Subsingleton.elim _ _ }⟩
        let _ := T.uniqueOfCardEqOne_aux h (hcard h)
        exact Equiv.ofUnique (T.J h) PUnit }
  rw [phi_def, Nat.card_unique]

/-- Base case: $\phi(k, 1) = 0$ for all $k > 0$. -/
theorem phi_of_ne_one_zero {k : ℕ} (hk : k ≠ 0) : phi k 1 = 0 := by
  have hemp : IsEmpty {c : FissionTreeClass // c.slope = k ∧ c.numLeaves = 1} := by
    refine ⟨fun ⟨c, hs, hn⟩ ↦ ?_⟩
    obtain ⟨T, rfl⟩ := FissionTreeClass.surjective_of c
    rw [FissionTreeClass.slope_of] at hs
    rw [FissionTreeClass.numLeaves_of, ← FissionTree.slope_eq_zero_iff] at hn
    exact hk (hs.symm.trans hn)
  rw [phi_def, Nat.card_of_isEmpty]

/-- Base case: $\phi(0, n) = 0$ for all $n > 1$. -/
theorem phi_zero_of_one_lt {n : ℕ} (hn : 1 < n) : phi 0 n = 0 := by
  have hemp : IsEmpty {c : FissionTreeClass // c.slope = 0 ∧ c.numLeaves = n} := by
    refine ⟨fun ⟨c, hs, hleaves⟩ ↦ ?_⟩
    obtain ⟨T, rfl⟩ := FissionTreeClass.surjective_of c
    rw [FissionTreeClass.slope_of, FissionTree.slope_eq_zero_iff] at hs
    rw [FissionTreeClass.numLeaves_of] at hleaves
    omega
  rw [phi_def, Nat.card_of_isEmpty]

/-- Base case: $\phi(1, n) = 1$ for all $n > 1$. -/
theorem phi_one_of_one_lt {n : ℕ} (hn : 1 < n) : phi 1 n = 1 := by
  let T₁ : FissionTree :=
    { J := fun h ↦ TruncNode (h = 1) (Fin n)
      finiteJ := fun _ ↦ inferInstance
      π := fun h _ ↦ TruncNode.above (Subtype.coe_ne_coe.mp (by
        change (h : ℕ) + 1 ≠ 1; have := h.pos; omega))
      surjective_π := fun h y ↦ by
        rcases y with ⟨h1, _⟩ | hne
        · exfalso
          have h1' : (h : ℕ) + 1 = 1 := Subtype.ext_iff.mp h1
          have := h.pos; omega
        · by_cases hh1 : h = 1
          · exact ⟨TruncNode.below hh1 ⟨0, by omega⟩, rfl⟩
          · exact ⟨TruncNode.above hh1, rfl⟩
      eventually_card_one := ⟨2, fun h hh ↦ by
        have hne : h ≠ 1 := Subtype.coe_ne_coe.mp (by
          change (h : ℕ) ≠ 1; change 2 ≤ (h : ℕ) at hh; omega)
        have huniq : Unique (TruncNode (h = 1) (Fin n)) :=
          { default := TruncNode.above hne
            uniq := fun x ↦ by rcases x with ⟨h1, _⟩ | _ <;> [exact absurd h1 hne; rfl] }
        exact Nat.card_unique⟩ }
  have hT₁_leaves : T₁.numLeaves = n := by
    rw [FissionTree.numLeaves_def]
    have e : Fin n ≃ T₁.J 1 :=
      { toFun := fun i ↦ TruncNode.below rfl i
        invFun := fun x ↦ match x with | .below _ i => i | .above hne => absurd rfl hne
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | hne <;> [rfl; exact absurd rfl hne] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hT₁_slope : T₁.slope = 1 := by
    rw [FissionTree.slope_eq_iff]
    refine ⟨?_, fun h hh ↦ ?_⟩
    · have hne : (1 : ℕ).succPNat ≠ 1 := by decide
      have huniq : Unique (T₁.J (1 : ℕ).succPNat) :=
        { default := TruncNode.above hne
          uniq := fun x ↦ by rcases x with ⟨h1, _⟩ | _ <;> [exact absurd h1 hne; rfl] }
      exact Nat.card_unique
    · have hh1 : h = 1 := Subtype.ext (by change (h : ℕ) = 1; have := h.pos; omega)
      subst hh1; rw [← FissionTree.numLeaves_def, hT₁_leaves]; exact hn
  have huniq : Unique {c : FissionTreeClass // c.slope = 1 ∧ c.numLeaves = n} :=
    { default := ⟨FissionTreeClass.of T₁, by simp [hT₁_slope, hT₁_leaves]⟩
      uniq := by
        rintro ⟨c, hs, hl⟩
        obtain ⟨T, rfl⟩ := FissionTreeClass.surjective_of c
        rw [FissionTreeClass.slope_of] at hs
        rw [FissionTreeClass.numLeaves_of] at hl
        apply Subtype.ext
        rw [FissionTreeClass.of_eq_iff]
        refine ⟨{ levelEquiv := fun h ↦ ?_, comm := fun h x ↦ ?_ }⟩
        · by_cases h1 : h = 1
          · subst h1
            let _ := Fintype.ofFinite (T.J 1)
            have eFin : Fin n ≃ T.J 1 := (Fintype.equivFinOfCardEq
              (by rw [← Nat.card_eq_fintype_card, ← FissionTree.numLeaves_def, hl])).symm
            exact
              { toFun := fun x ↦ TruncNode.below rfl (eFin.symm x)
                invFun := fun y ↦
                  let y' : TruncNode ((1 : ℕ+) = 1) (Fin n) := y
                  match y' with
                  | .below _ i => eFin i
                  | .above hne => absurd rfl hne
                left_inv := fun x ↦ by dsimp only; exact eFin.apply_symm_apply x
                right_inv := fun y ↦ by
                  rcases y with ⟨_, i⟩ | hne
                  · dsimp only; rw [eFin.symm_apply_apply]
                  · exact absurd rfl hne }
          · have hne1 : (h : ℕ) ≠ 1 := Subtype.coe_ne_coe.mpr h1
            let _ := T.uniqueOfCardEqOne_aux h
              (T.card_J_eq_one_of_slope_lt (by have := h.pos; omega))
            have huniq' : Unique (T₁.J h) :=
              { default := TruncNode.above h1
                uniq := fun x ↦ by rcases x with ⟨h', _⟩ | _ <;> [exact absurd h' h1; rfl] }
            exact @Equiv.ofUnique _ _ _ huniq'
        · have hne : h + 1 ≠ 1 := Subtype.coe_ne_coe.mp (by
            change (h : ℕ) + 1 ≠ 1; have := h.pos; omega)
          have hsub1 : Subsingleton (T₁.J (h + 1)) :=
            ⟨fun a b ↦ by
              rcases a with ⟨h1, _⟩ | _ <;> rcases b with ⟨h2, _⟩ | _ <;>
                first | exact absurd h1 hne | exact absurd h2 hne | rfl⟩
          exact Subsingleton.elim _ _ }
  rw [phi_def, Nat.card_unique]

/-- At `k = 0`, $\Phi(0, n) = \phi(0, n)$. -/
theorem Phi_zero (n : ℕ) : Phi 0 n = phi 0 n := by
  rw [Phi_def, phi_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)

/-- Graded family of fission tree classes of slope at most `k`, indexed by leaf count `m : ℕ+`. -/
def FissionTreeSlopeLeGraded (k : ℕ) : ℕ+ → Type :=
  fun m ↦ {c : FissionTreeClass // c.slope ≤ k ∧ c.numLeaves = (m : ℕ)}

end Papers.arxiv_2410_23358
