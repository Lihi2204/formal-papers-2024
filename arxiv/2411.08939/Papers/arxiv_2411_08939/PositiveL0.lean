module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.Defs
public import Papers.arxiv_2411_08939.Symmetry

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Hausdorff

/-!
# Positive Local Generation Results and Higher Power Presentations

This module formalizes the positive `L^0` results for even bicolor Wang tilesets: higher power
presentations `[X]_a` of `ℤ^d`-subshifts and equivalence `X ∈ L^0_d ↔ [X]_a ∈ L^0_d` for positive
period vectors `a ∈ ℤ^d`, `L^0` membership of the complete 8-tile even bicolor tileset via the
vertex-potential factor map `{0, 1}^{ℤ^2} → X_{T_all}`, `L^0` membership of the 6-tile
corners-plus-two-even tileset via a two-step `(4, 5)`-periodic retraction onto a binary SFT, and
`L^0` membership of the 7-tile corners-plus-three-even tileset avoiding `1111` via a
boundary-preserving `4 × 5` bit-grid correction on `[0, 2] × [0, 3]` under standard Lean axioms.

## Main declarations

* `HigherPowerBox`, `higherPowerBlock`, `higherPowerUnblock`, `higherPowerSubshift`,
  `inL0_iff_higherPowerSubshift_inL0`: higher power presentation `[X]_a` and `L^0` equivalence.
* `vertexPotentialMap`, `inL0_evenTiles`, `inL0_maskToTileset_255`: vertex-potential factor map and
  `L^0` membership of `evenTilesFinset`.
* `sec5CornersTwoEven`, `noHorizSplitSubshift`, `not_mem_noHorizSplitSubshift_of_alternating_row`,
  `exists_valid_rectR51_pattern_same_boundary`, `inL0_noHorizSplitSubshift`,
  `inL0_sec5CornersTwoEven`, `inL0_maskToTileset_63`: the 6-tile class avoiding `0101` and `1111`.
* `sec5CornersThreeEven`, `SameOuterTileBoundary`, `exists_valid_rectR52_pattern_avoiding_t1111`,
  `inL0_sec5CornersThreeEven`, `inL0_maskToTileset_127`: the 7-tile class avoiding `1111`.

## Source correspondence

* `arXiv:2411.08939` (`content2.tex`, Section 5, Theorem 5.1, Lemmas 5.2–5.4, and Section 6.8):
  `inL0_iff_higherPowerSubshift_inL0` (Theorem 5.1), `inL0_evenTiles` (Section 6.8),
  `not_mem_noHorizSplitSubshift_of_alternating_row`, `exists_valid_rectR51_pattern_same_boundary`,
  `inL0_sec5CornersTwoEven` (Section 5.1, Lemmas 5.2–5.3),
  `exists_valid_rectR52_pattern_avoiding_t1111`, `inL0_sec5CornersThreeEven` (Section 5.2,
  Lemma 5.4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

private theorem zd2_ext {p q : Zd 2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext k; fin_cases k <;> [exact h0; exact h1]
private theorem vec2_Add (x₁ y₁ x₂ y₂ : ℤ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := (vec2_add x₁ y₁ x₂ y₂).symm
private theorem cont_eval {X ι α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    {f : X → ι → α} (hf : Continuous f) (i : ι) : Continuous (fun x ↦ f x i) :=
  (continuous_apply i).comp hf

/-! ### Higher power presentations `[X]_a` and preservation of `L^0` -/

/-- Fundamental box `[0, a_0) × ⋯ × [0, a_{d-1})` in `ℤ^d` indexing block coordinates of `[X]_a`. -/
@[ext] structure HigherPowerBox {d : ℕ} (a : Zd d) where
  /-- Underlying lattice vector `r ∈ ℤ^d`. -/
  val : Zd d
  /-- Coordinatewise bounds `0 ≤ r_i < a_i`. -/
  prop : ∀ i : Fin d, 0 ≤ val i ∧ val i < a i
  deriving DecidableEq
/-- Discrete topology on `HigherPowerBox a`. -/
instance instTopologicalSpaceHigherPowerBox {d : ℕ} (a : Zd d) :
    TopologicalSpace (HigherPowerBox a) := ⊥
/-- Witness that `HigherPowerBox a` carries the discrete topology. -/
instance instDiscreteTopologyHigherPowerBox {d : ℕ} (a : Zd d) :
    DiscreteTopology (HigherPowerBox a) := ⟨rfl⟩
/-- Finite enumeration of `HigherPowerBox a` via the product of intervals `[0, a_i)`. -/
instance instFintypeHigherPowerBox {d : ℕ} (a : Zd d) : Fintype (HigherPowerBox a) :=
  Fintype.ofEquiv {r : Zd d // r ∈ Fintype.piFinset fun i : Fin d ↦ Finset.Ico (0 : ℤ) (a i)}
    { toFun := fun r ↦ ⟨r.1, fun i ↦ by simpa using Fintype.mem_piFinset.mp r.2 i⟩
      invFun := fun r ↦ ⟨r.1, Fintype.mem_piFinset.mpr fun i ↦ by simpa using r.2 i⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
/-- Origin element `0 ∈ HigherPowerBox a` when all coordinates of `a` are positive. -/
def zeroHigherPowerBox {d : ℕ} (a : Zd d) (ha : ∀ i : Fin d, 0 < a i) : HigherPowerBox a :=
  ⟨0, fun i ↦ ⟨le_rfl, ha i⟩⟩
/-- When all coordinates of `a` are positive, `HigherPowerBox a` is nonempty. -/
theorem HigherPowerBox.nonempty {d : ℕ} {a : Zd d} (ha : ∀ i : Fin d, 0 < a i) :
    Nonempty (HigherPowerBox a) := ⟨zeroHigherPowerBox a ha⟩

private def scaleVec {d : ℕ} (a p : Zd d) : Zd d := fun i ↦ a i * p i
private def scaleHom {d : ℕ} (a : Zd d) : Zd d →+ Zd d where
  toFun := scaleVec a
  map_zero' := by ext i; simp [scaleVec]
  map_add' p q := by ext i; simp [scaleVec, mul_add]
@[simp] private theorem scaleHom_apply {d : ℕ} (a p : Zd d) : scaleHom a p = scaleVec a p := rfl
private def divVec {d : ℕ} (a q : Zd d) : Zd d := fun i ↦ q i / a i
private def modBox {d : ℕ} (a : Zd d) (ha : ∀ i : Fin d, 0 < a i) (q : Zd d) : HigherPowerBox a :=
  ⟨fun i ↦ q i % a i, fun i ↦ ⟨Int.emod_nonneg _ (ha i).ne', Int.emod_lt_of_pos _ (ha i)⟩⟩
private theorem scaleVec_divVec_add_modBox {d : ℕ} {a : Zd d} (ha : ∀ i : Fin d, 0 < a i)
    (q : Zd d) : scaleVec a (divVec a q) + (modBox a ha q).val = q :=
  funext fun i ↦ Int.mul_ediv_add_emod (q i) (a i)
private theorem divVec_scaleVec_add_box {d : ℕ} {a : Zd d} (ha : ∀ i : Fin d, 0 < a i)
    (p : Zd d) (r : HigherPowerBox a) : divVec a (scaleVec a p + r.val) = p := by
  ext i; change (a i * p i + r.val i) / a i = p i
  rw [add_comm (a i * p i) (r.val i), Int.add_mul_ediv_left (r.val i) (p i) (ha i).ne',
    Int.ediv_eq_zero_of_lt (r.prop i).1 (r.prop i).2, zero_add]
private theorem modBox_scaleVec_add_box {d : ℕ} {a : Zd d} (ha : ∀ i : Fin d, 0 < a i)
    (p : Zd d) (r : HigherPowerBox a) : modBox a ha (scaleVec a p + r.val) = r := by
  ext i; change (a i * p i + r.val i) % a i = r.val i
  rw [add_comm (a i * p i) (r.val i), Int.add_mul_emod_self_left (r.val i) (a i) (p i),
    Int.emod_eq_of_lt (r.prop i).1 (r.prop i).2]
private theorem divVec_scaleVec_add {d : ℕ} {a : Zd d} (ha : ∀ i : Fin d, 0 < a i) (g q : Zd d) :
    divVec a (scaleVec a g + q) = g + divVec a q := by
  ext i; change (a i * g i + q i) / a i = g i + q i / a i
  rw [add_comm (a i * g i) (q i), Int.add_mul_ediv_left (q i) (g i) (ha i).ne', add_comm]
private theorem modBox_scaleVec_add {d : ℕ} {a : Zd d} (ha : ∀ i : Fin d, 0 < a i) (g q : Zd d) :
    modBox a ha (scaleVec a g + q) = modBox a ha q := by
  ext i; change (a i * g i + q i) % a i = q i % a i
  rw [add_comm (a i * g i) (q i), Int.add_mul_emod_self_left (q i) (a i) (g i)]

/-- Block presentation map sending `x : ℤ^d → α` to `p ↦ (r ↦ x(a * p + r))`. -/
def higherPowerBlock {d : ℕ} {α : Type*} (a : Zd d) (x : Zd d → α) :
    Zd d → (HigherPowerBox a → α) := fun p r ↦ x ((fun i ↦ a i * p i) + r.val)
/-- Definitional expansion of `higherPowerBlock`. -/
theorem higherPowerBlock_def {d : ℕ} {α : Type*} (a : Zd d) (x : Zd d → α) :
    higherPowerBlock a x = fun p r ↦ x ((fun i ↦ a i * p i) + r.val) := rfl
/-- Coordinatewise evaluation of `higherPowerBlock a x`. -/
@[simp, grind =] theorem higherPowerBlock_apply {d : ℕ} {α : Type*} (a : Zd d) (x : Zd d → α)
    (p : Zd d) (r : HigherPowerBox a) :
    higherPowerBlock a x p r = x ((fun i ↦ a i * p i) + r.val) := rfl
/-- Unblocking map inverse to `higherPowerBlock`, sending `Y` to `q ↦ Y (q / a) (q % a)`. -/
def higherPowerUnblock {d : ℕ} {α : Type*} (a : Zd d) (ha : ∀ i : Fin d, 0 < a i)
    (Y : Zd d → (HigherPowerBox a → α)) : Zd d → α := fun q ↦ Y (fun i ↦ q i / a i)
  ⟨fun i ↦ q i % a i, fun i ↦ ⟨Int.emod_nonneg _ (ha i).ne', Int.emod_lt_of_pos _ (ha i)⟩⟩
/-- Definitional expansion of `higherPowerUnblock`. -/
theorem higherPowerUnblock_def {d : ℕ} {α : Type*} (a : Zd d) (ha : ∀ i : Fin d, 0 < a i)
    (Y : Zd d → (HigherPowerBox a → α)) :
    higherPowerUnblock a ha Y = fun q ↦ Y (fun i ↦ q i / a i)
      ⟨fun i ↦ q i % a i, fun i ↦ ⟨Int.emod_nonneg _ (ha i).ne', Int.emod_lt_of_pos _ (ha i)⟩⟩ :=
  rfl
/-- Pointwise evaluation of `higherPowerUnblock a ha Y` at `q ∈ ℤ^d`. -/
@[simp, grind =] theorem higherPowerUnblock_apply {d : ℕ} {α : Type*} (a : Zd d)
    (ha : ∀ i : Fin d, 0 < a i) (Y : Zd d → (HigherPowerBox a → α)) (q : Zd d) :
    higherPowerUnblock a ha Y q = Y (fun i ↦ q i / a i)
      ⟨fun i ↦ q i % a i, fun i ↦ ⟨Int.emod_nonneg _ (ha i).ne', Int.emod_lt_of_pos _ (ha i)⟩⟩ :=
  rfl
/-- Unblocking `higherPowerBlock a x` recovers `x`. -/
@[simp] theorem higherPowerUnblock_block {d : ℕ} {α : Type*} (a : Zd d) (ha : ∀ i : Fin d, 0 < a i)
    (x : Zd d → α) : higherPowerUnblock a ha (higherPowerBlock a x) = x := by
  ext q; change x (scaleVec a (divVec a q) + (modBox a ha q).val) = x q
  rw [scaleVec_divVec_add_modBox ha q]
/-- Blocking `higherPowerUnblock a ha Y` recovers `Y`. -/
@[simp] theorem higherPowerBlock_unblock {d : ℕ} {α : Type*} (a : Zd d) (ha : ∀ i : Fin d, 0 < a i)
    (Y : Zd d → (HigherPowerBox a → α)) : higherPowerBlock a (higherPowerUnblock a ha Y) = Y := by
  ext p r; change Y (divVec a (scaleVec a p + r.val)) (modBox a ha (scaleVec a p + r.val)) = Y p r
  rw [divVec_scaleVec_add_box ha p r, modBox_scaleVec_add_box ha p r]
/-- Continuity of `higherPowerBlock a`. -/
theorem continuous_higherPowerBlock {d : ℕ} {α : Type*} [TopologicalSpace α] (a : Zd d) :
    Continuous (higherPowerBlock a : (Zd d → α) → (Zd d → HigherPowerBox a → α)) :=
  continuous_pi fun p ↦ continuous_pi fun r ↦ continuous_apply ((fun i ↦ a i * p i) + r.val)
/-- Continuity of `higherPowerUnblock a ha`. -/
theorem continuous_higherPowerUnblock {d : ℕ} {α : Type*} [TopologicalSpace α]
    (a : Zd d) (ha : ∀ i : Fin d, 0 < a i) :
    Continuous (higherPowerUnblock a ha : (Zd d → HigherPowerBox a → α) → (Zd d → α)) :=
  continuous_pi fun q ↦ cont_eval (continuous_apply (fun i ↦ q i / a i))
    (⟨fun i ↦ q i % a i,
      fun i ↦ ⟨Int.emod_nonneg _ (ha i).ne', Int.emod_lt_of_pos _ (ha i)⟩⟩ : HigherPowerBox a)
private theorem higherPowerUnblock_shift {d : ℕ} {α : Type*} (a : Zd d) (ha : ∀ i : Fin d, 0 < a i)
    (g : Zd d) (Y : Zd d → (HigherPowerBox a → α)) :
    higherPowerUnblock a ha (shift g Y) = shift (scaleVec a g) (higherPowerUnblock a ha Y) := by
  ext q; change Y (g + divVec a q) (modBox a ha q) =
    Y (divVec a (scaleVec a g + q)) (modBox a ha (scaleVec a g + q))
  rw [divVec_scaleVec_add ha g q, modBox_scaleVec_add ha g q]
private theorem higherPowerBlock_shift_scale {d : ℕ} {α : Type*} (a g : Zd d) (x : Zd d → α) :
    higherPowerBlock a (shift (scaleVec a g) x) = shift g (higherPowerBlock a x) := by
  ext p r; change x (scaleVec a g + (scaleVec a p + r.val)) = x (scaleVec a (g + p) + r.val)
  congr 1; ext i; simp [scaleVec]; ring

/-- The `a`-higher power presentation `[X]_a` of a `ℤ^d`-subshift `X`. -/
def higherPowerSubshift {d : ℕ} {α : Type*} [TopologicalSpace α]
    (a : Zd d) (ha : ∀ i : Fin d, 0 < a i) (X : Subshift α (Zd d)) :
    Subshift (HigherPowerBox a → α) (Zd d) where
  carrier := {Y | higherPowerUnblock a ha Y ∈ X}
  isClosed := X.isClosed.preimage (continuous_higherPowerUnblock a ha)
  mapsTo g Y hY := by
    change higherPowerUnblock a ha (shift g Y) ∈ X
    rw [higherPowerUnblock_shift a ha g Y]; exact X.mapsTo (scaleVec a g) hY
/-- Membership characterization for `higherPowerSubshift a ha X`. -/
@[simp, grind =] theorem mem_higherPowerSubshift_iff {d : ℕ} {α : Type*} [TopologicalSpace α]
    {a : Zd d} {ha : ∀ i : Fin d, 0 < a i} {X : Subshift α (Zd d)}
    {Y : Zd d → (HigherPowerBox a → α)} :
    Y ∈ higherPowerSubshift a ha X ↔ higherPowerUnblock a ha Y ∈ X := Iff.rfl

private def boxSetoid {d : ℕ} (a : Zd d) (H : AddSubgroup (Zd d)) : Setoid (HigherPowerBox a) where
  r r₁ r₂ := ∃ q : Zd d, r₁.val - r₂.val - scaleVec a q ∈ H
  iseqv :=
    { refl := fun r ↦ ⟨0, by
        rw [show r.val - r.val - scaleVec a 0 = 0 by ext i; simp [scaleVec]]; exact H.zero_mem⟩
      symm := fun {r₁ r₂} ⟨q, hq⟩ ↦ ⟨-q, by
        rw [show r₂.val - r₁.val - scaleVec a (-q) = -(r₁.val - r₂.val - scaleVec a q) by
          ext i; simp [scaleVec]; ring]; exact H.neg_mem hq⟩
      trans := fun {r₁ r₂ r₃} ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ⟨q₁ + q₂, by
        rw [show r₁.val - r₃.val - scaleVec a (q₁ + q₂) =
          (r₁.val - r₂.val - scaleVec a q₁) + (r₂.val - r₃.val - scaleVec a q₂) by
          ext i; simp [scaleVec]; ring]; exact H.add_mem hq₁ hq₂⟩ }
private def BoxQuot {d : ℕ} (a : Zd d) (H : AddSubgroup (Zd d)) : Type := Quotient (boxSetoid a H)
private instance {d : ℕ} (a : Zd d) (H : AddSubgroup (Zd d)) : TopologicalSpace (BoxQuot a H) := ⊥
private instance {d : ℕ} (a : Zd d) (H : AddSubgroup (Zd d)) : DiscreteTopology (BoxQuot a H) :=
  ⟨rfl⟩
private noncomputable instance {d : ℕ} (a : Zd d) (H : AddSubgroup (Zd d)) :
    DecidableEq (BoxQuot a H) := Classical.decEq _
private noncomputable instance {d : ℕ} (a : Zd d) (H : AddSubgroup (Zd d)) :
    Fintype (BoxQuot a H) := by
  classical have : Finite (BoxQuot a H) := Quotient.finite (boxSetoid a H)
  exact Fintype.ofFinite (BoxQuot a H)
private theorem inL0_higherPower_periodic {d : ℕ} (α₀ : Type) [TopologicalSpace α₀]
    [DiscreteTopology α₀] [Fintype α₀] [Nonempty α₀] {a : Zd d} (ha : ∀ i : Fin d, 0 < a i)
    (H : AddSubgroup (Zd d)) : InL0 d (higherPowerSubshift a ha (periodicSubshift α₀ H)) := by
  classical
  let H' : AddSubgroup (Zd d) := H.comap (scaleHom a)
  let cls : HigherPowerBox a → BoxQuot a H := Quotient.mk (boxSetoid a H)
  let rep : BoxQuot a H → HigherPowerBox a := Quotient.out
  have hrel : ∀ r : HigherPowerBox a, ∃ q : Zd d, r.val - (rep (cls r)).val - scaleVec a q ∈ H :=
    fun r ↦ Quotient.exact (Quotient.out_eq (cls r)).symm
  let off : HigherPowerBox a → Zd d := fun r ↦ Classical.choose (hrel r)
  have hoff : ∀ r : HigherPowerBox a, r.val - (rep (cls r)).val - scaleVec a (off r) ∈ H :=
    fun r ↦ Classical.choose_spec (hrel r)
  have hF_mem : ∀ w ∈ periodicSubshift (BoxQuot a H → α₀) H',
      (fun p r ↦ w (p + off r) (cls r)) ∈ higherPowerSubshift a ha (periodicSubshift α₀ H) := by
    intro w hw z h hh; let p₁ := divVec a z; let r₁ := modBox a ha z
    let p₂ := divVec a (z + h); let r₂ := modBox a ha (z + h)
    have hz₁ := scaleVec_divVec_add_modBox ha z; have hz₂ := scaleVec_divVec_add_modBox ha (z + h)
    have hdiff : r₂.val - r₁.val - scaleVec a (p₁ - p₂) = h := by
      ext i; have h₁ := congrFun hz₁ i; have h₂ := congrFun hz₂ i
      change r₂.val i - r₁.val i - a i * (p₁ i - p₂ i) = h i
      dsimp only [scaleVec, Pi.add_apply] at h₁ h₂; linarith
    have hcls : cls r₂ = cls r₁ := Quotient.sound ⟨p₁ - p₂, hdiff.symm ▸ hh⟩
    have hr₂ : r₂.val - (rep (cls r₁)).val - scaleVec a (off r₂) ∈ H := by
      simpa [hcls] using hoff r₂
    have hh' : (p₂ + off r₂) - (p₁ + off r₁) ∈ H' := by
      change scaleVec a ((p₂ + off r₂) - (p₁ + off r₁)) ∈ H
      rw [show scaleVec a ((p₂ + off r₂) - (p₁ + off r₁)) =
          (h - (r₂.val - (rep (cls r₁)).val - scaleVec a (off r₂))) +
            (r₁.val - (rep (cls r₁)).val - scaleVec a (off r₁)) by
        ext i; have hd := congrFun hdiff i
        change a i * ((p₂ i + off r₂ i) - (p₁ i + off r₁ i)) = _
        dsimp only [scaleVec, Pi.sub_apply, Pi.add_apply] at hd ⊢; linarith]
      exact H.add_mem (H.sub_mem hh hr₂) (hoff r₁)
    have hw_eq : w (p₂ + off r₂) = w (p₁ + off r₁) := by
      have hstep := hw (p₁ + off r₁) ((p₂ + off r₂) - (p₁ + off r₁)) hh'
      rwa [show (p₁ + off r₁) + ((p₂ + off r₂) - (p₁ + off r₁)) = p₂ + off r₂ by abel] at hstep
    change w (p₂ + off r₂) (cls r₂) = w (p₁ + off r₁) (cls r₁); rw [hcls, hw_eq]
  let F : periodicSubshift (BoxQuot a H → α₀) H' →
      higherPowerSubshift a ha (periodicSubshift α₀ H) :=
    fun w ↦ ⟨fun p r ↦ w.1 (p + off r) (cls r), hF_mem w.1 w.2⟩
  refine InL0.factor (f := F) (InL0.periodic (BoxQuot a H → α₀) H')
    ⟨⟨Continuous.subtype_mk (continuous_pi fun p ↦ continuous_pi fun r ↦
        cont_eval (cont_eval continuous_subtype_val (p + off r)) (cls r)) _,
      fun g w ↦ Subtype.ext <| funext fun p ↦ funext fun r ↦ ?_⟩, fun Y ↦ ?_⟩
  · change w.1 (g + (p + off r)) (cls r) = w.1 ((g + p) + off r) (cls r); rw [add_assoc]
  · let x : Zd d → α₀ := higherPowerUnblock a ha Y.1; have hx : x ∈ periodicSubshift α₀ H := Y.2
    let w₀ : Zd d → BoxQuot a H → α₀ := fun p c ↦ x (scaleVec a p + (rep c).val)
    have hw₀ : w₀ ∈ periodicSubshift (BoxQuot a H → α₀) H' := fun p h' hh' ↦ funext fun c ↦ by
      change x (scaleVec a (p + h') + (rep c).val) = x (scaleVec a p + (rep c).val)
      rw [show scaleVec a (p + h') + (rep c).val = (scaleVec a p + (rep c).val) + scaleVec a h' by
        ext i; simp [scaleVec]; ring]; exact hx _ (scaleVec a h') hh'
    refine ⟨⟨w₀, hw₀⟩, Subtype.ext <| funext fun p ↦ funext fun r ↦ ?_⟩
    have hY_eq : Y.1 p r = x (scaleVec a p + r.val) :=
      (congrFun (congrFun (higherPowerBlock_unblock a ha Y.1) p) r).symm
    change x (scaleVec a (p + off r) + (rep (cls r)).val) = Y.1 p r
    rw [hY_eq, show scaleVec a p + r.val = (scaleVec a (p + off r) + (rep (cls r)).val) +
      (r.val - (rep (cls r)).val - scaleVec a (off r)) by ext i; simp [scaleVec]; ring,
      hx _ _ (hoff r)]
private theorem inL0_higherPower_forward {d : ℕ} {α : Type}
    [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
    {a : Zd d} (ha : ∀ i : Fin d, 0 < a i) {X : Subshift α (Zd d)} (hX : InL0 d X) :
    InL0 d (higherPowerSubshift a ha X) := by
  induction hX with
  | fullShift A =>
    rw [show higherPowerSubshift a ha (SymbolicDynamics.FullShift.fullShift A (Zd d)) =
        SymbolicDynamics.FullShift.fullShift (HigherPowerBox a → A) (Zd d) by
      ext Y; rw [mem_higherPowerSubshift_iff, ← SetLike.mem_coe, ← SetLike.mem_coe,
        Subshift.coe_fullShift, Subshift.coe_fullShift]; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩]
    exact InL0.fullShift (HigherPowerBox a → A)
  | periodic α₀ H => exact inL0_higherPower_periodic α₀ ha H
  | @countable α₀ _ _ _ X₀ hne hcnt =>
    have himg : (higherPowerSubshift a ha X₀ : Set (Zd d → HigherPowerBox a → α₀)) =
        higherPowerBlock a '' (X₀ : Set (Zd d → α₀)) := by
      ext Y; simp only [SetLike.mem_coe, mem_higherPowerSubshift_iff, mem_image]
      exact ⟨fun hY ↦ ⟨higherPowerUnblock a ha Y, hY, higherPowerBlock_unblock a ha Y⟩,
        fun ⟨x, hx, hYx⟩ ↦ hYx ▸ (higherPowerUnblock_block a ha x).symm ▸ hx⟩
    exact InL0.countable (himg ▸ hne.image _) (himg ▸ hcnt.image _)
  | @prod α₁ α₂ _ _ _ _ _ _ X₁ X₂ _ _ ih₁ ih₂ =>
    let Φ_raw : prodSubshift (higherPowerSubshift a ha X₁) (higherPowerSubshift a ha X₂) →
        Zd d → HigherPowerBox a → α₁ × α₂ := fun z p r ↦ ((z.1 p).1 r, (z.1 p).2 r)
    have hΦ_mem : ∀ z, Φ_raw z ∈ higherPowerSubshift a ha (prodSubshift X₁ X₂) :=
      fun z ↦ ⟨z.2.1, z.2.2⟩
    let Φ : prodSubshift (higherPowerSubshift a ha X₁) (higherPowerSubshift a ha X₂) →
        higherPowerSubshift a ha (prodSubshift X₁ X₂) := fun z ↦ ⟨Φ_raw z, hΦ_mem z⟩
    have hΦ_cont : Continuous Φ := by
      refine Continuous.subtype_mk (continuous_pi fun p ↦ continuous_pi fun r ↦ ?_) hΦ_mem
      exact Continuous.prodMk
        ((continuous_apply r).comp (continuous_fst.comp
          ((continuous_apply p).comp continuous_subtype_val)))
        ((continuous_apply r).comp (continuous_snd.comp
          ((continuous_apply p).comp continuous_subtype_val)))
    exact InL0.factor (f := Φ) (InL0.prod ih₁ ih₂) ⟨⟨hΦ_cont, fun _ _ ↦ Subtype.ext rfl⟩, fun Y ↦
      ⟨⟨fun p ↦ (fun r ↦ (Y.1 p r).1, fun r ↦ (Y.1 p r).2), Y.2.1, Y.2.2⟩,
        Subtype.ext <| funext fun p ↦ funext fun r ↦ Prod.eta (Y.1 p r)⟩⟩
  | @factor _ _ _ _ _ _ _ _ X₁ X₂ f _ hf ih =>
    let f' : higherPowerSubshift a ha X₁ → higherPowerSubshift a ha X₂ :=
      fun Y ↦ ⟨higherPowerBlock a (f ⟨higherPowerUnblock a ha Y.1, Y.2⟩).1, by
        rw [mem_higherPowerSubshift_iff, higherPowerUnblock_block]
        exact (f ⟨higherPowerUnblock a ha Y.1, Y.2⟩).2⟩
    refine InL0.factor (f := f') ih ⟨⟨Continuous.subtype_mk ((continuous_higherPowerBlock a).comp
        (continuous_subtype_val.comp (hf.1.1.comp (Continuous.subtype_mk
          ((continuous_higherPowerUnblock a ha).comp continuous_subtype_val) _)))) _,
      fun g Y ↦ Subtype.ext ?_⟩, fun Z ↦ ?_⟩
    · have hsub : (⟨higherPowerUnblock a ha (((higherPowerSubshift a ha X₁).restrictShift g Y).1),
          ((higherPowerSubshift a ha X₁).restrictShift g Y).2⟩ : X₁) =
          X₁.restrictShift (scaleVec a g) ⟨higherPowerUnblock a ha Y.1, Y.2⟩ :=
        Subtype.ext (higherPowerUnblock_shift a ha g Y.1)
      change higherPowerBlock a (f ⟨higherPowerUnblock a ha
        (((higherPowerSubshift a ha X₁).restrictShift g Y).1), _⟩).1 =
        shift g (higherPowerBlock a (f ⟨higherPowerUnblock a ha Y.1, Y.2⟩).1)
      rw [hsub, hf.1.2 (scaleVec a g) ⟨higherPowerUnblock a ha Y.1, Y.2⟩]
      exact higherPowerBlock_shift_scale a g _
    · obtain ⟨x, hx⟩ := hf.2 ⟨higherPowerUnblock a ha Z.1, Z.2⟩
      let x_blk : higherPowerSubshift a ha X₁ := ⟨higherPowerBlock a x.1, by
        rw [mem_higherPowerSubshift_iff, higherPowerUnblock_block]; exact x.2⟩
      have hx' : (⟨higherPowerUnblock a ha x_blk.1, x_blk.2⟩ : X₁) = x :=
        Subtype.ext (higherPowerUnblock_block a ha x.1)
      refine ⟨x_blk, Subtype.ext ?_⟩
      change higherPowerBlock a (f ⟨higherPowerUnblock a ha x_blk.1, x_blk.2⟩).1 = Z.1
      rw [hx', hx]; exact higherPowerBlock_unblock a ha Z.1
private def inflateSubshift {d : ℕ} {β : Type*} [TopologicalSpace β]
    (a : Zd d) (Y : Subshift β (Zd d)) : Subshift β (Zd d) where
  carrier := {z : Zd d → β | ∀ q₀ : Zd d, (fun p ↦ z (scaleVec a p + q₀)) ∈ Y}
  isClosed := by
    rw [show {z : Zd d → β | ∀ q₀ : Zd d, (fun p ↦ z (scaleVec a p + q₀)) ∈ Y} =
      ⋂ q₀ : Zd d, (fun (z : Zd d → β) (p : Zd d) ↦ z (scaleVec a p + q₀)) ⁻¹'
        (Y : Set (Zd d → β)) by
      ext z; simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage, SetLike.mem_coe]]
    exact isClosed_iInter fun q₀ ↦
      Y.isClosed.preimage (continuous_pi fun p ↦ continuous_apply (scaleVec a p + q₀))
  mapsTo g z hz q₀ := by
    rw [show (fun p ↦ shift g z (scaleVec a p + q₀)) = fun p ↦ z (scaleVec a p + (g + q₀)) by
      ext p; simp only [shift_apply]; congr 1; abel]; exact hz (g + q₀)
@[simp] private theorem mem_inflateSubshift_iff {d : ℕ} {β : Type*} [TopologicalSpace β]
    {a : Zd d} {Y : Subshift β (Zd d)} {z : Zd d → β} :
    z ∈ inflateSubshift a Y ↔ ∀ q₀ : Zd d, (fun p ↦ z (scaleVec a p + q₀)) ∈ Y := Iff.rfl
private theorem mem_inflateSubshift_iff_box {d : ℕ} {β : Type*} [TopologicalSpace β]
    {a : Zd d} (ha : ∀ i : Fin d, 0 < a i) {Y : Subshift β (Zd d)} {z : Zd d → β} :
    z ∈ inflateSubshift a Y ↔ ∀ r : HigherPowerBox a, (fun p ↦ z (scaleVec a p + r.val)) ∈ Y := by
  refine ⟨fun hz r ↦ hz r.val, fun hz q₀ ↦ ?_⟩
  let p₀ := divVec a q₀; let r₀ := modBox a ha q₀; have hq₀ := scaleVec_divVec_add_modBox ha q₀
  rw [show (fun p ↦ z (scaleVec a p + q₀)) = shift p₀ (fun p' ↦ z (scaleVec a p' + r₀.val)) by
    ext p; dsimp only [shift_apply]; rw [← hq₀]; congr 1; ext i; simp [scaleVec]; ring]
  exact Y.mapsTo p₀ (hz r₀)
private theorem inL0_inflateSubshift {d : ℕ} {β : Type}
    [TopologicalSpace β] [DiscreteTopology β] [Fintype β]
    {a : Zd d} (ha : ∀ i : Fin d, 0 < a i) {Y : Subshift β (Zd d)} (hY : InL0 d Y) :
    InL0 d (inflateSubshift a Y) := by
  induction hY with
  | fullShift A =>
    rw [show inflateSubshift a (SymbolicDynamics.FullShift.fullShift A (Zd d)) =
        SymbolicDynamics.FullShift.fullShift A (Zd d) by
      ext z; rw [mem_inflateSubshift_iff, ← SetLike.mem_coe, Subshift.coe_fullShift]
      exact ⟨fun _ ↦ trivial, fun _ _ ↦ by rw [← SetLike.mem_coe, Subshift.coe_fullShift]; trivial⟩]
    exact InL0.fullShift A
  | periodic α₀ H =>
    rw [show inflateSubshift a (periodicSubshift α₀ H) = periodicSubshift α₀ (H.map (scaleHom a)) by
      ext z; simp only [mem_inflateSubshift_iff, mem_periodicSubshift_iff, AddSubgroup.mem_map,
        scaleHom_apply]; refine ⟨fun hz q k ⟨h, hh, hkh⟩ ↦ ?_, fun hz q₀ p h hh ↦ ?_⟩
      · subst hkh; have hstep := hz q 0 h hh
        rwa [show scaleVec a (0 + h) + q = q + scaleVec a h by ext i; simp [scaleVec]; ring,
          show scaleVec a 0 + q = q by ext i; simp [scaleVec]] at hstep
      · have hstep := hz (scaleVec a p + q₀) (scaleVec a h) ⟨h, hh, rfl⟩
        rwa [show scaleVec a (p + h) + q₀ = (scaleVec a p + q₀) + scaleVec a h by
          ext i; simp [scaleVec]; ring]]; exact InL0.periodic α₀ (H.map (scaleHom a))
  | @countable α₀ _ _ _ Y₀ hne hcnt =>
    have hne' : (inflateSubshift a Y₀ : Set (Zd d → α₀)).Nonempty := by
      rcases hne with ⟨y₀, hy₀⟩
      refine ⟨fun q ↦ y₀ (divVec a q), (mem_inflateSubshift_iff_box ha).mpr fun r ↦ ?_⟩
      rwa [show (fun p ↦ y₀ (divVec a (scaleVec a p + r.val))) = y₀ by
        ext p; rw [divVec_scaleVec_add_box ha p r]]
    have : Countable Y₀ := Set.countable_coe_iff.mpr hcnt
    let ψ : inflateSubshift a Y₀ → (HigherPowerBox a → Y₀) :=
      fun z r ↦ ⟨fun p ↦ z.1 (scaleVec a p + r.val), z.2 r.val⟩
    have hψ_inj : Function.Injective ψ := fun z₁ z₂ h ↦ Subtype.ext <| funext fun q ↦ by
      have hpt := congrFun (congrArg Subtype.val (congrFun h (modBox a ha q))) (divVec a q)
      simpa only [ψ, scaleVec_divVec_add_modBox ha q] using hpt
    exact InL0.countable hne' (Set.countable_coe_iff.mp (Function.Injective.countable hψ_inj))
  | @prod _ _ _ _ _ _ _ _ Y₁ Y₂ _ _ ih₁ ih₂ =>
    rw [show inflateSubshift a (prodSubshift Y₁ Y₂) =
      prodSubshift (inflateSubshift a Y₁) (inflateSubshift a Y₂) by ext z; exact forall_and]
    exact InL0.prod ih₁ ih₂
  | @factor α₁ α₂ _ _ _ _ _ _ Y₁ Y₂ f _ hf ih =>
    let F_raw : inflateSubshift a Y₁ → (Zd d → α₂) := fun z q ↦
      (f ⟨fun p ↦ z.1 (scaleVec a p + (modBox a ha q).val), z.2 (modBox a ha q).val⟩).1 (divVec a q)
    have hF_box (z : inflateSubshift a Y₁) (r : HigherPowerBox a) (p : Zd d) :
        F_raw z (scaleVec a p + r.val) =
          (f ⟨fun p' ↦ z.1 (scaleVec a p' + r.val), z.2 r.val⟩).1 p := by
      dsimp only [F_raw]; have hm := modBox_scaleVec_add_box ha p r
      have hsub : (⟨fun p' ↦ z.1 (scaleVec a p' + (modBox a ha (scaleVec a p + r.val)).val),
          z.2 (modBox a ha (scaleVec a p + r.val)).val⟩ : Y₁) =
          ⟨fun p' ↦ z.1 (scaleVec a p' + r.val), z.2 r.val⟩ :=
        Subtype.ext <| funext fun p' ↦ by rw [hm]
      rw [hsub, divVec_scaleVec_add_box ha p r]
    let F : inflateSubshift a Y₁ → inflateSubshift a Y₂ :=
      fun z ↦ ⟨F_raw z, (mem_inflateSubshift_iff_box ha).mpr fun r ↦ by
        rw [funext (hF_box z r)]; exact (f _).2⟩
    refine InL0.factor (f := F) ih ⟨⟨?_, fun g z ↦ Subtype.ext <| funext fun q ↦ ?_⟩, fun z₂ ↦ ?_⟩
    · refine Continuous.subtype_mk (continuous_pi fun q ↦ ?_) _
      let g_sub : inflateSubshift a Y₁ → Y₁ :=
        fun z ↦ ⟨fun p ↦ z.1 (scaleVec a p + (modBox a ha q).val), z.2 (modBox a ha q).val⟩
      have hg_sub : Continuous g_sub := Continuous.subtype_mk (continuous_pi fun p ↦
        cont_eval continuous_subtype_val (scaleVec a p + (modBox a ha q).val)) _
      exact cont_eval (continuous_subtype_val.comp (hf.1.1.comp hg_sub)) (divVec a q)
    · let p₁ := divVec a q; let r₁ := modBox a ha q
      let p₂ := divVec a (g + r₁.val); let r₂ := modBox a ha (g + r₁.val)
      have hq₁ := scaleVec_divVec_add_modBox ha q
      have hgr₁ := scaleVec_divVec_add_modBox ha (g + r₁.val)
      have hgq : g + q = scaleVec a (p₂ + p₁) + r₂.val := by
        ext i; have h₁ := congrFun hq₁ i; have h₂ := congrFun hgr₁ i
        change g i + q i = a i * (p₂ i + p₁ i) + r₂.val i
        dsimp only [scaleVec, Pi.add_apply] at h₁ h₂; linarith
      have hsub : (⟨fun p ↦ ((inflateSubshift a Y₁).restrictShift g z).1 (scaleVec a p + r₁.val),
          ((inflateSubshift a Y₁).restrictShift g z).2 r₁.val⟩ : Y₁) =
          Y₁.restrictShift p₂ ⟨fun p' ↦ z.1 (scaleVec a p' + r₂.val), z.2 r₂.val⟩ := by
        refine Subtype.ext (funext fun p ↦ congrArg z.1 (funext fun i ↦ ?_))
        have h₂ := congrFun hgr₁ i
        change g i + (a i * p i + r₁.val i) = a i * (p₂ i + p i) + r₂.val i
        dsimp only [scaleVec, Pi.add_apply] at h₂; linarith
      change (f ⟨fun p ↦ ((inflateSubshift a Y₁).restrictShift g z).1 (scaleVec a p + r₁.val),
        _⟩).1 p₁ = F_raw z (g + q)
      rw [hsub, hf.1.2 p₂ ⟨fun p' ↦ z.1 (scaleVec a p' + r₂.val), z.2 r₂.val⟩, hgq,
        hF_box z r₂ (p₂ + p₁)]; rfl
    · choose w hw using fun r : HigherPowerBox a ↦
        hf.2 ⟨fun p ↦ z₂.1 (scaleVec a p + r.val), z₂.2 r.val⟩
      let z₁ : Zd d → α₁ := fun q ↦ (w (modBox a ha q)).1 (divVec a q)
      have hz₁_box (r : HigherPowerBox a) : (fun p ↦ z₁ (scaleVec a p + r.val)) = (w r).1 :=
        funext fun p ↦ by
          dsimp only [z₁]; rw [modBox_scaleVec_add_box ha p r, divVec_scaleVec_add_box ha p r]
      have hz₁ : z₁ ∈ inflateSubshift a Y₁ :=
        (mem_inflateSubshift_iff_box ha).mpr fun r ↦ by rw [hz₁_box r]; exact (w r).2
      refine ⟨⟨z₁, hz₁⟩, Subtype.ext <| funext fun q ↦ ?_⟩
      have hsub : (⟨fun p ↦ z₁ (scaleVec a p + (modBox a ha q).val),
          hz₁ (modBox a ha q).val⟩ : Y₁) = w (modBox a ha q) := Subtype.ext (hz₁_box _)
      change (f ⟨fun p ↦ z₁ (scaleVec a p + (modBox a ha q).val), _⟩).1 (divVec a q) = z₂.1 q
      rw [hsub, hw (modBox a ha q)]; exact congrArg z₂.1 (scaleVec_divVec_add_modBox ha q)
private def clockConfig {d : ℕ} (a : Zd d) (ha : ∀ i : Fin d, 0 < a i)
    (q₀ : HigherPowerBox a) : Zd d → HigherPowerBox a := fun q ↦ modBox a ha (q + q₀.val)
private def clockSubshift {d : ℕ} (a : Zd d) (ha : ∀ i : Fin d, 0 < a i) :
    Subshift (HigherPowerBox a) (Zd d) where
  carrier := Set.range (clockConfig a ha)
  isClosed := (Set.finite_range (clockConfig a ha)).isClosed
  mapsTo := by
    rintro g _ ⟨q₀, rfl⟩; refine ⟨modBox a ha (g + q₀.val), funext fun q ↦ ?_⟩
    ext i; change (q i + (g i + q₀.val i) % a i) % a i = ((g i + q i) + q₀.val i) % a i
    rw [Int.add_emod (q i) ((g i + q₀.val i) % a i) (a i), Int.emod_emod_of_dvd _ (dvd_refl _),
      ← Int.add_emod, show q i + (g i + q₀.val i) = (g i + q i) + q₀.val i by ring]
@[simp] private theorem mem_clockSubshift_iff {d : ℕ} {a : Zd d} {ha : ∀ i : Fin d, 0 < a i}
    {c : Zd d → HigherPowerBox a} :
    c ∈ clockSubshift a ha ↔ ∃ q₀ : HigherPowerBox a, clockConfig a ha q₀ = c := Iff.rfl
private theorem inL0_clockSubshift {d : ℕ} {a : Zd d} (ha : ∀ i : Fin d, 0 < a i) :
    InL0 d (clockSubshift a ha) :=
  InL0.countable ⟨clockConfig a ha (zeroHigherPowerBox a ha),
    mem_clockSubshift_iff.mpr ⟨zeroHigherPowerBox a ha, rfl⟩⟩
    (Set.finite_range (clockConfig a ha)).countable

/-- For every `a ∈ ℤ^d` with positive coordinates and every `ℤ^d`-subshift `X` over a finite
discrete alphabet, `X ∈ L^0_d ↔ [X]_a ∈ L^0_d`. -/
theorem inL0_iff_higherPowerSubshift_inL0 {d : ℕ} {α : Type}
    [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
    {a : Zd d} (ha : ∀ i : Fin d, 0 < a i) (X : Subshift α (Zd d)) :
    InL0 d X ↔ InL0 d (higherPowerSubshift a ha X) := by
  refine ⟨inL0_higherPower_forward ha, fun hXa ↦ ?_⟩
  have hprod := InL0.prod (inL0_clockSubshift ha) (inL0_inflateSubshift ha hXa)
  let readoutRaw : (Zd d → HigherPowerBox a × (HigherPowerBox a → α)) → (Zd d → α) :=
    fun w q ↦ (w (q - ((w q).1).val)).2 ((w q).1)
  have hreadout_mem : ∀ w ∈ prodSubshift (clockSubshift a ha)
      (inflateSubshift a (higherPowerSubshift a ha X)), readoutRaw w ∈ X := by
    rintro w ⟨hc_mem, hz⟩; obtain ⟨q₀, hc⟩ := mem_clockSubshift_iff.mp hc_mem
    let c : Zd d → HigherPowerBox a := fun q ↦ (w q).1
    let z : Zd d → (HigherPowerBox a → α) := fun q ↦ (w q).2
    have hc_eq (q : Zd d) : c q = modBox a ha (q + q₀.val) := (congrFun hc q).symm
    let x₀ : Zd d → α := higherPowerUnblock a ha (fun p ↦ z (scaleVec a p + (-q₀.val)))
    have heq : readoutRaw w = shift q₀.val x₀ := funext fun q ↦ by
      change z (q - (c q).val) (c q) =
        z (scaleVec a (divVec a (q₀.val + q)) + (-q₀.val)) (modBox a ha (q₀.val + q))
      rw [add_comm q₀.val q, ← hc_eq q]; congr 1
      have hdiv := scaleVec_divVec_add_modBox ha (q + q₀.val); rw [← hc_eq q] at hdiv
      ext i; have hi := congrFun hdiv i
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
    exact heq ▸ X.mapsTo q₀.val (hz (-q₀.val))
  let readout : prodSubshift (clockSubshift a ha)
      (inflateSubshift a (higherPowerSubshift a ha X)) → X :=
    fun w ↦ ⟨readoutRaw w.1, hreadout_mem w.1 w.2⟩
  refine InL0.factor (f := readout) hprod
    ⟨⟨?_, fun g w ↦ Subtype.ext <| funext fun q ↦ ?_⟩, fun x ↦ ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun q ↦ ?_) _
    let evalPair : (HigherPowerBox a → HigherPowerBox a → α) × HigherPowerBox a → α :=
      fun pair ↦ pair.1 pair.2 pair.2
    exact (continuous_of_discreteTopology (f := evalPair)).comp (Continuous.prodMk
      (continuous_pi fun r ↦ continuous_snd.comp (cont_eval continuous_subtype_val (q - r.val)))
      (continuous_fst.comp (cont_eval continuous_subtype_val q)))
  · change (w.1 (g + (q - ((w.1 (g + q)).1).val))).2 ((w.1 (g + q)).1) =
      (w.1 ((g + q) - ((w.1 (g + q)).1).val)).2 ((w.1 (g + q)).1)
    rw [show g + (q - ((w.1 (g + q)).1).val) = (g + q) - ((w.1 (g + q)).1).val by abel]
  · let c₀ := clockConfig a ha (zeroHigherPowerBox a ha)
    let z₀ : Zd d → HigherPowerBox a → α := fun q ↦ higherPowerBlock a x.1 (divVec a q)
    have hc₀ : c₀ ∈ clockSubshift a ha := mem_clockSubshift_iff.mpr ⟨zeroHigherPowerBox a ha, rfl⟩
    have hz₀ : z₀ ∈ inflateSubshift a (higherPowerSubshift a ha X) :=
      (mem_inflateSubshift_iff_box ha).mpr fun r ↦ by
        rw [show (fun p ↦ z₀ (scaleVec a p + r.val)) = higherPowerBlock a x.1 by
          ext p r'; dsimp only [z₀]; rw [divVec_scaleVec_add_box ha p r],
          mem_higherPowerSubshift_iff, higherPowerUnblock_block]; exact x.2
    refine ⟨⟨fun q ↦ (c₀ q, z₀ q), hc₀, hz₀⟩, Subtype.ext <| funext fun q ↦ ?_⟩
    have hc_apply : c₀ q = modBox a ha q := by simp [clockConfig, c₀, zeroHigherPowerBox]
    have hq_sub : q - (modBox a ha q).val = scaleVec a (divVec a q) + 0 := by
      have hdiv := scaleVec_divVec_add_modBox ha q; ext i; have hi := congrFun hdiv i
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
    have hdiv_eq : divVec a (q - (c₀ q).val) = divVec a q := by
      rw [hc_apply, hq_sub]; exact divVec_scaleVec_add_box ha (divVec a q) (zeroHigherPowerBox a ha)
    change z₀ (q - (c₀ q).val) (c₀ q) = x.1 q; dsimp only [z₀]; rw [hdiv_eq, hc_apply]
    change x.1 (scaleVec a (divVec a q) + (modBox a ha q).val) = x.1 q
    rw [scaleVec_divVec_add_modBox ha q]
private theorem inL0_of_periodic_factor_fullShift {α : Type}
    [TopologicalSpace α] [DiscreteTopology α] [Fintype α] {a : Zd 2} (ha : ∀ i : Fin 2, 0 < a i)
    {X : Subshift α (Zd 2)} (R : (Zd 2 → Bool) → (Zd 2 → α)) (hR_cont : Continuous R)
    (hR_mem : ∀ b, R b ∈ X)
    (hR_shift : ∀ g b, R (shift (scaleVec a g) b) = shift (scaleVec a g) (R b))
    (hR_surj : ∀ x ∈ X, ∃ b, R b = x) : InL0 2 X := by
  rw [inL0_iff_higherPowerSubshift_inL0 ha]
  have hfull := (inL0_iff_higherPowerSubshift_inL0 ha _).mp (InL0.fullShift Bool (d := 2))
  let Φ : higherPowerSubshift a ha (SymbolicDynamics.FullShift.fullShift Bool (Zd 2)) →
      higherPowerSubshift a ha X := fun Y ↦
    ⟨higherPowerBlock a (R (higherPowerUnblock a ha Y.1)), by
      rw [mem_higherPowerSubshift_iff, higherPowerUnblock_block]; exact hR_mem _⟩
  refine InL0.factor (f := Φ) hfull ⟨⟨Continuous.subtype_mk ((continuous_higherPowerBlock a).comp
      (hR_cont.comp ((continuous_higherPowerUnblock a ha).comp continuous_subtype_val))) _,
    fun g Y ↦ Subtype.ext ?_⟩, fun Z ↦ ?_⟩
  · change higherPowerBlock a (R (higherPowerUnblock a ha (shift g Y.1))) =
      shift g (higherPowerBlock a (R (higherPowerUnblock a ha Y.1)))
    rw [higherPowerUnblock_shift a ha g Y.1, hR_shift, higherPowerBlock_shift_scale]
  · obtain ⟨b, hb⟩ := hR_surj _ Z.2
    refine ⟨⟨higherPowerBlock a b, by
      rw [mem_higherPowerSubshift_iff, ← SetLike.mem_coe, Subshift.coe_fullShift]; trivial⟩,
      Subtype.ext ?_⟩
    change higherPowerBlock a (R (higherPowerUnblock a ha (higherPowerBlock a b))) = Z.1
    rw [higherPowerUnblock_block, hb, higherPowerBlock_unblock]

/-! ### Complete even bicolor tileset in `L^0` -/

/-- Vertex-potential sliding-block map `F : {0, 1}^{ℤ^2} → (BicolorTile)^{ℤ^2}`. -/
def vertexPotentialMap (b : Zd 2 → Bool) : Zd 2 → BicolorTile :=
  fun p ↦ ⟨Bool.xor (b p) (b (p + vec2 0 1)), Bool.xor (b (p + vec2 0 1)) (b (p + vec2 1 1)),
    Bool.xor (b (p + vec2 1 0)) (b (p + vec2 1 1)), Bool.xor (b p) (b (p + vec2 1 0))⟩
/-- Definitional expansion of `vertexPotentialMap`. -/
theorem vertexPotentialMap_def (b : Zd 2 → Bool) :
    vertexPotentialMap b = fun p ↦
      ⟨Bool.xor (b p) (b (p + vec2 0 1)), Bool.xor (b (p + vec2 0 1)) (b (p + vec2 1 1)),
       Bool.xor (b (p + vec2 1 0)) (b (p + vec2 1 1)), Bool.xor (b p) (b (p + vec2 1 0))⟩ := rfl
/-- Evaluation of `vertexPotentialMap b` at lattice cell `p`. -/
@[simp, grind =] theorem vertexPotentialMap_apply (b : Zd 2 → Bool) (p : Zd 2) :
    vertexPotentialMap b p =
      ⟨Bool.xor (b p) (b (p + vec2 0 1)), Bool.xor (b (p + vec2 0 1)) (b (p + vec2 1 1)),
       Bool.xor (b (p + vec2 1 0)) (b (p + vec2 1 1)), Bool.xor (b p) (b (p + vec2 1 0))⟩ := rfl
/-- Continuity of `vertexPotentialMap`. -/
theorem continuous_vertexPotentialMap : Continuous vertexPotentialMap := by
  refine continuous_pi fun p ↦ ?_
  let cornerTile : (Bool × Bool) × (Bool × Bool) → BicolorTile :=
    fun q ↦ ⟨Bool.xor q.1.1 q.1.2, Bool.xor q.1.2 q.2.2, Bool.xor q.2.1 q.2.2, Bool.xor q.1.1 q.2.1⟩
  exact (continuous_of_discreteTopology (f := cornerTile)).comp (Continuous.prodMk
    (Continuous.prodMk (continuous_apply p) (continuous_apply (p + vec2 0 1)))
    (Continuous.prodMk (continuous_apply (p + vec2 1 0)) (continuous_apply (p + vec2 1 1))))
/-- Shift-equivariance of `vertexPotentialMap` under `ℤ^2` translations. -/
theorem vertexPotentialMap_shift (g : Zd 2) (b : Zd 2 → Bool) :
    vertexPotentialMap (shift g b) = shift g (vertexPotentialMap b) := by
  ext p <;> simp [vertexPotentialMap, shift_apply, add_assoc]
/-- Every output of `vertexPotentialMap` is a valid Wang tiling over `evenTilesFinset`. -/
theorem vertexPotentialMap_mem_evenTiles (b : Zd 2 → Bool) :
    vertexPotentialMap b ∈ wangSubshift (evenTilesFinset : Set BicolorTile) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [Finset.mem_coe, mem_evenTilesFinset_iff, isEvenTile_iff]; dsimp only [vertexPotentialMap]
    cases b p <;> cases b (p + vec2 0 1) <;> cases b (p + vec2 1 0) <;>
      cases b (p + vec2 1 1) <;> rfl
  · dsimp only [vertexPotentialMap]; rw [show (p + vec2 1 0) + vec2 0 1 = p + vec2 1 1 from
      zd2_ext (by simp) (by simp)]
  · dsimp only [vertexPotentialMap]; rw [show (p + vec2 0 1) + vec2 1 0 = p + vec2 1 1 from
      zd2_ext (by simp) (by simp)]
private def natIntegrate (step : ℤ → Bool) : ℕ → Bool
  | 0 => false | n + 1 => Bool.xor (natIntegrate step n) (step (n : ℤ))
private def negIntegrate (step : ℤ → Bool) : ℕ → Bool
  | 0 => false | n + 1 => Bool.xor (negIntegrate step n) (step (-((n : ℤ) + 1)))
private def intIntegrate (step : ℤ → Bool) (k : ℤ) : Bool :=
  if 0 ≤ k then natIntegrate step k.toNat else negIntegrate step (-k).toNat
private theorem intIntegrate_step (step : ℤ → Bool) (k : ℤ) :
    Bool.xor (intIntegrate step k) (intIntegrate step (k + 1)) = step k := by
  by_cases hk : 0 ≤ k
  · have hk1 : 0 ≤ k + 1 := by omega
    simp only [intIntegrate, hk, hk1, ↓reduceIte, show (k + 1).toNat = k.toNat + 1 by omega,
      natIntegrate, Int.toNat_of_nonneg hk]
    cases natIntegrate step k.toNat <;> cases step k <;> rfl
  · by_cases hk1 : 0 ≤ k + 1
    · obtain rfl : k = -1 := by omega
      change Bool.xor (Bool.xor false (step (-1))) false = step (-1); cases step (-1) <;> rfl
    · let m : ℕ := (-(k + 1)).toNat
      simp only [intIntegrate, hk, hk1, ↓reduceIte, show (-k).toNat = m + 1 by omega,
        negIntegrate, show -((m : ℤ) + 1) = k by omega]
      cases negIntegrate step m <;> cases step k <;> rfl
private theorem even_square_horiz_iff {b00 b01 b10 b11 : Bool} {t : BicolorTile}
    (ht : IsEvenTile t = true) (hL : Bool.xor b00 b01 = t.left) (hR : Bool.xor b10 b11 = t.right) :
    Bool.xor b00 b10 = t.bottom ↔ Bool.xor b01 b11 = t.top := by
  rw [isEvenTile_iff] at ht
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;>
    cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> simp_all

/-- Every valid tiling in `wangSubshift evenTilesFinset` arises via `vertexPotentialMap`. -/
theorem exists_vertexPotentialMap_eq_of_mem_evenTiles {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (evenTilesFinset : Set BicolorTile)) :
    ∃ b : Zd 2 → Bool, vertexPotentialMap b = x := by
  rcases hx with ⟨hxT, hxH, hxV⟩
  let b0 : ℤ → Bool := intIntegrate fun i ↦ (x (vec2 i 0)).bottom
  let b : Zd 2 → Bool := fun p ↦
    Bool.xor (b0 (p 0)) (intIntegrate (fun j ↦ (x (vec2 (p 0) j)).left) (p 1))
  have hV_diff (i j : ℤ) : Bool.xor (b (vec2 i j)) (b (vec2 i (j + 1))) = (x (vec2 i j)).left := by
    simp only [b, vec2_zero_idx, vec2_one_idx,
      ← intIntegrate_step (fun j' ↦ (x (vec2 i j')).left) j]
    generalize intIntegrate (fun j' ↦ (x (vec2 i j')).left) j = u
    generalize intIntegrate (fun j' ↦ (x (vec2 i j')).left) (j + 1) = v
    cases b0 i <;> cases u <;> cases v <;> rfl
  have hH_step (i j : ℤ) :
      Bool.xor (b (vec2 i j)) (b (vec2 (i + 1) j)) = (x (vec2 i j)).bottom ↔
        Bool.xor (b (vec2 i (j + 1))) (b (vec2 (i + 1) (j + 1))) = (x (vec2 i (j + 1))).bottom := by
    have hh := hxH (vec2 i j); rw [vec2_Add, add_zero] at hh
    have hv := hxV (vec2 i j); rw [vec2_Add, add_zero] at hv; rw [← hv]
    exact even_square_horiz_iff (mem_evenTilesFinset_iff.mp (hxT (vec2 i j)))
      (hV_diff i j) ((hV_diff (i + 1) j).trans hh.symm)
  have hH_zero (i : ℤ) : Bool.xor (b (vec2 i 0)) (b (vec2 (i + 1) 0)) = (x (vec2 i 0)).bottom := by
    simp only [b, vec2_zero_idx, vec2_one_idx, intIntegrate, le_refl, ↓reduceIte,
      Int.toNat_zero, natIntegrate, Bool.xor_false]
    exact intIntegrate_step (fun i' ↦ (x (vec2 i' 0)).bottom) i
  have hH_pos (n : ℕ) : ∀ i : ℤ,
      Bool.xor (b (vec2 i (n : ℤ))) (b (vec2 (i + 1) (n : ℤ))) = (x (vec2 i (n : ℤ))).bottom := by
    induction n with | zero => exact hH_zero | succ n ih => exact fun i ↦ (hH_step i n).mp (ih i)
  have hH_neg (n : ℕ) : ∀ i : ℤ, Bool.xor (b (vec2 i (-(n : ℤ)))) (b (vec2 (i + 1) (-(n : ℤ)))) =
      (x (vec2 i (-(n : ℤ)))).bottom := by
    induction n with
    | zero => simpa using hH_zero
    | succ n ih =>
      intro i; have hidx : -(((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) := by omega
      exact (hH_step i (-(((n + 1 : ℕ) : ℤ)))).mpr (hidx ▸ ih i)
  have hH_diff (i j : ℤ) :
      Bool.xor (b (vec2 i j)) (b (vec2 (i + 1) j)) = (x (vec2 i j)).bottom := by
    by_cases hj : 0 ≤ j
    · have h := hH_pos j.toNat i; rwa [Int.toNat_of_nonneg hj] at h
    · have h := hH_neg (-j).toNat i; rwa [show -(((-j).toNat : ℤ)) = j by omega] at h
  refine ⟨b, funext fun p ↦ ?_⟩; rw [← eta_vec2 p]
  have h10 : vec2 (p 0) (p 1) + vec2 1 0 = vec2 (p 0 + 1) (p 1) := by rw [vec2_Add, add_zero]
  have h01 : vec2 (p 0) (p 1) + vec2 0 1 = vec2 (p 0) (p 1 + 1) := by rw [vec2_Add, add_zero]
  have h11 : vec2 (p 0) (p 1) + vec2 1 1 = vec2 (p 0 + 1) (p 1 + 1) := vec2_Add _ _ _ _
  ext <;> simp only [vertexPotentialMap_apply, h01, h10, h11, hV_diff, hH_diff]
  · have hv := hxV (vec2 (p 0) (p 1)); rw [h01] at hv; exact hv.symm
  · have hh := hxH (vec2 (p 0) (p 1)); rw [h10] at hh; exact hh.symm

/-- Factor map from `fullShift Bool (Zd 2)` onto `wangSubshift evenTilesFinset`. -/
theorem vertexPotentialFactorEven :
    (SymbolicDynamics.FullShift.fullShift Bool (Zd 2)).IsFactorMap
      (wangSubshift (evenTilesFinset : Set BicolorTile))
      (fun b ↦ ⟨vertexPotentialMap b.1, vertexPotentialMap_mem_evenTiles b.1⟩) := by
  refine ⟨⟨Continuous.subtype_mk (continuous_vertexPotentialMap.comp continuous_subtype_val) _,
    fun g b ↦ Subtype.ext (vertexPotentialMap_shift g b.1)⟩, fun x ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_vertexPotentialMap_eq_of_mem_evenTiles x.2
  exact ⟨⟨b, by rw [← SetLike.mem_coe, Subshift.coe_fullShift]; trivial⟩, Subtype.ext hb⟩
/-- The complete 8-tile even bicolor Wang subshift belongs to `L^0_2`. -/
theorem inL0_evenTiles : InL0 2 (wangSubshift (evenTilesFinset : Set BicolorTile)) :=
  InL0.factor (InL0.fullShift Bool) vertexPotentialFactorEven
/-- `evenTilesFinset` equals the bitmask tileset `maskToTileset 255`. -/
theorem evenTilesFinset_eq_maskToTileset_255 : evenTilesFinset = maskToTileset 255 := by decide
/-- `wangSubshift (maskToTileset 255)` belongs to `L^0_2`. -/
theorem inL0_maskToTileset_255 : InL0 2 (wangSubshift (maskToTileset 255 : Set BicolorTile)) :=
  evenTilesFinset_eq_maskToTileset_255 ▸ inL0_evenTiles

/-! ### Clamping and periodic block-grid repair helpers -/

private def clampFin (n : ℕ) (u : ℤ) : Fin (n + 1) :=
  if h0 : u ≤ 0 then 0 else if hn : (n : ℤ) ≤ u then Fin.last n else ⟨u.toNat, by omega⟩
private theorem clampFin_of_le_zero {n : ℕ} {u : ℤ} (hu : u ≤ 0) : clampFin n u = 0 := by
  simp [clampFin, hu]
private theorem clampFin_of_ge {n : ℕ} {u : ℤ} (hu : (n : ℤ) ≤ u) :
    clampFin n u = Fin.last n := by
  by_cases h0 : u ≤ 0 <;> [(rw [clampFin_of_le_zero h0]; ext; simp; omega); simp [clampFin, h0, hu]]
private theorem clampFin_eq_step_of_out {n : ℕ} {u : ℤ} (h : u < 0 ∨ (n : ℤ) ≤ u) :
    clampFin n u = clampFin n (u + 1) := by
  rcases h with h | h <;>
    [rw [clampFin_of_le_zero (by omega), clampFin_of_le_zero (by omega)];
     rw [clampFin_of_ge h, clampFin_of_ge (by omega)]]
private theorem clampFin_coe_castSucc {n : ℕ} (i : Fin n) :
    clampFin n (i.1 : ℤ) = i.castSucc := by
  by_cases h0 : (i.1 : ℤ) ≤ 0
  · rw [clampFin_of_le_zero h0]; ext; simp; omega
  · have h0' : i.1 ≠ 0 := by omega
    have hn : ¬ (n : ℤ) ≤ (i.1 : ℤ) := by omega
    ext; simp [clampFin, h0', hn]
private theorem clampFin_coe_succ {n : ℕ} (i : Fin n) : clampFin n ((i.1 : ℤ) + 1) = i.succ := by
  have h0 : ¬ ((i.1 : ℤ) + 1 ≤ 0) := by omega
  by_cases hn : (n : ℤ) ≤ (i.1 : ℤ) + 1 <;>
    [(rw [clampFin_of_ge hn]; ext; simp [Fin.val_succ]; omega);
     (ext; simp [clampFin, h0, hn, Fin.val_succ])]
private theorem eq_vec2_ediv_emod {w h : ℕ} (hw : 0 < (w : ℤ)) (hh : 0 < (h : ℤ)) (p : Zd 2) :
    ∃ (i : Fin w) (j : Fin h),
      p = vec2 ((w : ℤ) * (p 0 / w) + i.1) ((h : ℤ) * (p 1 / h) + j.1) := by
  have hrx := Int.emod_nonneg (p 0) hw.ne'; have hrx2 := Int.emod_lt_of_pos (p 0) hw
  have hry := Int.emod_nonneg (p 1) hh.ne'; have hry2 := Int.emod_lt_of_pos (p 1) hh
  refine ⟨⟨(p 0 % w).toNat, by omega⟩, ⟨(p 1 % h).toNat, by omega⟩, zd2_ext ?_ ?_⟩
  · have := Int.mul_ediv_add_emod (p 0) w; simp [Int.toNat_of_nonneg hrx]; linarith
  · have := Int.mul_ediv_add_emod (p 1) h; simp [Int.toNat_of_nonneg hry]; linarith
private def gridRepairStep (w h : ℕ) (hw : 0 < (w : ℤ)) (hh : 0 < (h : ℤ))
    (loc : (Fin (w + 1) → Fin (h + 1) → Bool) → Fin (w + 1) → Fin (h + 1) → Bool)
    (z : Zd 2 → Bool) (q : Zd 2) : Bool :=
  if q 0 % w = 0 ∨ q 1 % h = 0 then z q else
    have hx : (q 0 % w).toNat < w + 1 := by
      have := Int.emod_nonneg (q 0) hw.ne'; have := Int.emod_lt_of_pos (q 0) hw; omega
    have hy : (q 1 % h).toNat < h + 1 := by
      have := Int.emod_nonneg (q 1) hh.ne'; have := Int.emod_lt_of_pos (q 1) hh; omega
    loc (fun i j ↦ z (vec2 (w * (q 0 / w) + i.1) (h * (q 1 / h) + j.1)))
      ⟨(q 0 % w).toNat, hx⟩ ⟨(q 1 % h).toNat, hy⟩
private theorem continuous_gridRepairStep (w h : ℕ) (hw : 0 < (w : ℤ)) (hh : 0 < (h : ℤ))
    (loc : (Fin (w + 1) → Fin (h + 1) → Bool) → Fin (w + 1) → Fin (h + 1) → Bool) :
    Continuous (gridRepairStep w h hw hh loc) := by
  refine continuous_pi fun q ↦ ?_; dsimp only [gridRepairStep]; split_ifs with hm
  · exact continuous_apply q
  · have hx : (q 0 % w).toNat < w + 1 := by
      have := Int.emod_nonneg (q 0) hw.ne'; have := Int.emod_lt_of_pos (q 0) hw; omega
    have hy : (q 1 % h).toNat < h + 1 := by
      have := Int.emod_nonneg (q 1) hh.ne'; have := Int.emod_lt_of_pos (q 1) hh; omega
    let ev : (Fin (w + 1) → Fin (h + 1) → Bool) → Bool :=
      fun blk ↦ loc blk ⟨(q 0 % w).toNat, hx⟩ ⟨(q 1 % h).toNat, hy⟩
    exact (continuous_of_discreteTopology (f := ev)).comp (continuous_pi fun i ↦
      continuous_pi fun j ↦ continuous_apply (vec2 (w * (q 0 / w) + i.1) (h * (q 1 / h) + j.1)))
private theorem gridRepairStep_block_eval {w h : ℕ} (hw : 0 < (w : ℤ)) (hh : 0 < (h : ℤ))
    {loc : (Fin (w + 1) → Fin (h + 1) → Bool) → Fin (w + 1) → Fin (h + 1) → Bool}
    (hbd : ∀ blk i j, (i = 0 ∨ i = Fin.last w ∨ j = 0 ∨ j = Fin.last h) → loc blk i j = blk i j)
    (z : Zd 2 → Bool) (m n : ℤ) (i : Fin (w + 1)) (j : Fin (h + 1)) :
    gridRepairStep w h hw hh loc z (vec2 (w * m + i.1) (h * n + j.1)) =
      loc (fun i' j' ↦ z (vec2 (w * m + i'.1) (h * n + j'.1))) i j := by
  by_cases hb : i = 0 ∨ i = Fin.last w ∨ j = 0 ∨ j = Fin.last h
  · have hmod : ((w : ℤ) * m + i.1) % w = 0 ∨ ((h : ℤ) * n + j.1) % h = 0 := by
      rcases hb with rfl | rfl | rfl | rfl
      · left; simp [Int.mul_emod_right]
      · left; simp only [Fin.val_last, show (w : ℤ) * m + w = w * (m + 1) by ring,
          Int.mul_emod_right]
      · right; simp [Int.mul_emod_right]
      · right; simp only [Fin.val_last, show (h : ℤ) * n + h = h * (n + 1) by ring,
          Int.mul_emod_right]
    rw [hbd _ i j hb]; simp only [gridRepairStep, vec2_zero_idx, vec2_one_idx, hmod, ↓reduceIte]
  · push Not at hb; rcases hb with ⟨hi0, hiw, hj0, hjh⟩
    have hi_pos : 0 < (i.1 : ℤ) := by have := Fin.val_ne_of_ne hi0; rw [Fin.val_zero] at this; omega
    have hi_lt : (i.1 : ℤ) < w := by
      have := Fin.val_ne_of_ne hiw; have := i.2; rw [Fin.val_last] at *; omega
    have hj_pos : 0 < (j.1 : ℤ) := by have := Fin.val_ne_of_ne hj0; rw [Fin.val_zero] at this; omega
    have hj_lt : (j.1 : ℤ) < h := by
      have := Fin.val_ne_of_ne hjh; have := j.2; rw [Fin.val_last] at *; omega
    have hmx : ((w : ℤ) * m + i.1) % w = i.1 := by
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi_pos.le hi_lt]
    have hmy : ((h : ℤ) * n + j.1) % h = j.1 := by
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hj_pos.le hj_lt]
    have hdx : ((w : ℤ) * m + i.1) / w = m := by
      rw [add_comm, Int.add_mul_ediv_left _ _ hw.ne', Int.ediv_eq_zero_of_lt hi_pos.le hi_lt,
        zero_add]
    have hdy : ((h : ℤ) * n + j.1) / h = n := by
      rw [add_comm, Int.add_mul_ediv_left _ _ hh.ne', Int.ediv_eq_zero_of_lt hj_pos.le hj_lt,
        zero_add]
    have hnot : ¬ (((w : ℤ) * m + i.1) % w = 0 ∨ ((h : ℤ) * n + j.1) % h = 0) := by
      rw [hmx, hmy]; omega
    simp only [gridRepairStep, vec2_zero_idx, vec2_one_idx, hnot, ↓reduceIte, hdx, hdy]
    congr 1 <;> ext <;> [simp [hmx]; simp [hmy]]
private theorem gridRepairStep_shift {w h : ℕ} (hw : 0 < (w : ℤ)) (hh : 0 < (h : ℤ))
    {loc : (Fin (w + 1) → Fin (h + 1) → Bool) → Fin (w + 1) → Fin (h + 1) → Bool}
    (hbd : ∀ blk i j, (i = 0 ∨ i = Fin.last w ∨ j = 0 ∨ j = Fin.last h) → loc blk i j = blk i j)
    (g : Zd 2) (z : Zd 2 → Bool) :
    gridRepairStep w h hw hh loc (shift (scaleVec (vec2 w h) g) z) =
      shift (scaleVec (vec2 w h) g) (gridRepairStep w h hw hh loc z) := by
  ext q; obtain ⟨iq, jq, hq_eq⟩ := eq_vec2_ediv_emod hw hh q
  let m := q 0 / w; let n := q 1 / h
  have hq' : q = vec2 (w * m + iq.castSucc.1) (h * n + jq.castSucc.1) := hq_eq
  have hgq_eq : scaleVec (vec2 w h) g + q =
      vec2 (w * (g 0 + m) + iq.castSucc.1) (h * (g 1 + n) + jq.castSucc.1) := by
    rw [hq']; exact zd2_ext (by simp [scaleVec]; ring) (by simp [scaleVec]; ring)
  rw [shift_apply, hgq_eq, gridRepairStep_block_eval hw hh hbd, hq',
    gridRepairStep_block_eval hw hh hbd]
  congr 1; ext i' j'; simp only [shift_apply]; congr 1
  exact zd2_ext (by simp [scaleVec]; ring) (by simp [scaleVec]; ring)
private theorem gridRepairStep_eq_self {w h : ℕ} (hw : 0 < (w : ℤ)) (hh : 0 < (h : ℤ))
    {loc : (Fin (w + 1) → Fin (h + 1) → Bool) → Fin (w + 1) → Fin (h + 1) → Bool}
    {z : Zd 2 → Bool} (hfix : ∀ m n : ℤ, loc (fun i j ↦ z (vec2 (w * m + i.1) (h * n + j.1))) =
      fun i j ↦ z (vec2 (w * m + i.1) (h * n + j.1))) : gridRepairStep w h hw hh loc z = z := by
  ext q; dsimp only [gridRepairStep]; split_ifs with hm
  · rfl
  · rw [hfix (q 0 / w) (q 1 / h)]; dsimp only
    have hx : (w : ℤ) * (q 0 / w) + ((q 0 % w).toNat : ℤ) = q 0 := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hw.ne')]; exact Int.mul_ediv_add_emod _ _
    have hy : (h : ℤ) * (q 1 / h) + ((q 1 % h).toNat : ℤ) = q 1 := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hh.ne')]; exact Int.mul_ediv_add_emod _ _
    rw [hx, hy, eta_vec2]

/-! ### Corners and 2 even tiles (`sec5CornersTwoEven`) -/

/-- The 6-tile even bicolor tileset consisting of the 4 corner tiles plus `t0000` and `t1010`. -/
def sec5CornersTwoEven : Finset BicolorTile := {t0000, t1100, t0110, t0011, t1001, t1010}
/-- `sec5CornersTwoEven` is obtained from `evenTilesFinset` by removing `t1111` and `t0101`. -/
theorem sec5CornersTwoEven_eq_erase :
    sec5CornersTwoEven = (evenTilesFinset.erase t1111).erase t0101 := by decide
/-- `sec5CornersTwoEven` equals the canonical orbit representative `maskToTileset 63`. -/
theorem sec5CornersTwoEven_eq_maskToTileset_63 : sec5CornersTwoEven = maskToTileset 63 := by decide
/-- Characterization of `sec5CornersTwoEven` inside `evenTilesFinset`. -/
theorem mem_sec5CornersTwoEven_iff {t : BicolorTile} :
    t ∈ sec5CornersTwoEven ↔ t ∈ evenTilesFinset ∧ ¬ (t.top = true ∧ t.bottom = true) := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide
/-- Forbidden `2 × 2` horizontal-split predicate at `p ∈ ℤ^2`. -/
def HasHorizSplitAt (b : Zd 2 → Bool) (p : Zd 2) : Prop :=
  b (p + vec2 0 1) ≠ b (p + vec2 1 1) ∧ b p ≠ b (p + vec2 1 0)
/-- Characterization of `HasHorizSplitAt`. -/
@[simp, grind =] theorem hasHorizSplitAt_iff {b : Zd 2 → Bool} {p : Zd 2} :
    HasHorizSplitAt b p ↔ b (p + vec2 0 1) ≠ b (p + vec2 1 1) ∧ b p ≠ b (p + vec2 1 0) := Iff.rfl
/-- Binary SFT `X ⊆ {0, 1}^{ℤ^2}` forbidding `[a b; c d]` with `a ≠ b` and `c ≠ d`. -/
def noHorizSplitSubshift : Subshift Bool (Zd 2) where
  carrier := {b : Zd 2 → Bool | ∀ p : Zd 2, ¬ HasHorizSplitAt b p}
  isClosed := by
    rw [show {b : Zd 2 → Bool | ∀ p : Zd 2, ¬ HasHorizSplitAt b p} =
      ⋂ p : Zd 2, ({b : Zd 2 → Bool | b (p + vec2 0 1) = b (p + vec2 1 1)} ∪
        {b : Zd 2 → Bool | b p = b (p + vec2 1 0)}) by
      ext b; simp only [Set.mem_ofPred_eq, mem_iInter, mem_union, HasHorizSplitAt, not_and_or,
        not_not]]
    exact isClosed_iInter fun p ↦
      (isClosed_eq (continuous_apply (p + vec2 0 1)) (continuous_apply (p + vec2 1 1))).union
        (isClosed_eq (continuous_apply p) (continuous_apply (p + vec2 1 0)))
  mapsTo g _ hb p := by simpa only [HasHorizSplitAt, shift_apply, add_assoc] using hb (g + p)
/-- Membership characterization for `noHorizSplitSubshift`. -/
@[simp, grind =] theorem mem_noHorizSplitSubshift_iff {b : Zd 2 → Bool} :
    b ∈ noHorizSplitSubshift ↔ ∀ p : Zd 2, ¬ HasHorizSplitAt b p := Iff.rfl
/-- `vertexPotentialMap b ∈ wangSubshift sec5CornersTwoEven` iff `b ∈ noHorizSplitSubshift`. -/
theorem vertexPotentialMap_mem_sec5CornersTwoEven_iff (b : Zd 2 → Bool) :
    vertexPotentialMap b ∈ wangSubshift (sec5CornersTwoEven : Set BicolorTile) ↔
      b ∈ noHorizSplitSubshift := by
  have heven := vertexPotentialMap_mem_evenTiles b
  refine ⟨fun ⟨hbT, _, _⟩ p ⟨htop, hbot⟩ ↦ ?_, fun hb ↦ ⟨fun p ↦ ?_, heven.2.1, heven.2.2⟩⟩
  · refine (mem_sec5CornersTwoEven_iff.mp (Finset.mem_coe.mp (hbT p))).2 ⟨?_, ?_⟩
    · dsimp only [vertexPotentialMap]; cases h₁ : b (p + vec2 0 1) <;>
        cases h₂ : b (p + vec2 1 1) <;> simp_all
    · dsimp only [vertexPotentialMap]; cases h₁ : b p <;> cases h₂ : b (p + vec2 1 0) <;> simp_all
  · rw [Finset.mem_coe, mem_sec5CornersTwoEven_iff]
    refine ⟨Finset.mem_coe.mp (heven.1 p), fun ⟨htop, hbot⟩ ↦ hb p
      ⟨fun heq ↦ by simp [vertexPotentialMap, heq] at htop,
       fun heq ↦ by simp [vertexPotentialMap, heq] at hbot⟩⟩
/-- `vertexPotentialMap` restricts to a factor map from `noHorizSplitSubshift` onto
`wangSubshift sec5CornersTwoEven`. -/
theorem vertexPotentialFactor_sec5CornersTwoEven :
    noHorizSplitSubshift.IsFactorMap (wangSubshift (sec5CornersTwoEven : Set BicolorTile))
      (fun b ↦ ⟨vertexPotentialMap b.1,
        (vertexPotentialMap_mem_sec5CornersTwoEven_iff b.1).mpr b.2⟩) := by
  refine ⟨⟨Continuous.subtype_mk (continuous_vertexPotentialMap.comp continuous_subtype_val) _,
    fun g b ↦ Subtype.ext (vertexPotentialMap_shift g b.1)⟩, fun x ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_vertexPotentialMap_eq_of_mem_evenTiles
    (x.2.mono fun t ht ↦ Finset.mem_coe.mpr (mem_sec5CornersTwoEven_iff.mp ht).1)
  exact ⟨⟨b, (vertexPotentialMap_mem_sec5CornersTwoEven_iff b).mp (hb.symm ▸ x.2)⟩, Subtype.ext hb⟩
/-- Length-5 alternating row predicate `a, !a, a, !a, a` starting at lattice position `p`. -/
def HasAlternatingRow5At (b : Zd 2 → Bool) (p : Zd 2) : Prop :=
  b (p + vec2 1 0) = !b p ∧ b (p + vec2 2 0) = b p ∧
    b (p + vec2 3 0) = !b p ∧ b (p + vec2 4 0) = b p
/-- Any configuration with an alternating length-5 row at `p` and distinct bits at `(0, 1)` and
`(4, 1)` or at `(0, -1)` and `(4, -1)` relative to `p` is invalid in `noHorizSplitSubshift`. -/
theorem not_mem_noHorizSplitSubshift_of_alternating_row {b : Zd 2 → Bool} {p : Zd 2}
    (halt : HasAlternatingRow5At b p)
    (hend : b (p + vec2 0 1) ≠ b (p + vec2 4 1) ∨ b (p + vec2 0 (-1)) ≠ b (p + vec2 4 (-1))) :
    b ∉ noHorizSplitSubshift := by
  intro hb; rcases halt with ⟨h1, h2, h3, h4⟩
  have hstep_row (k : Fin 4) : b (p + vec2 (k.1 : ℤ) 0) ≠ b (p + vec2 ((k.1 : ℤ) + 1) 0) := by
    have hp0 : p + vec2 0 0 = p := by simp
    fin_cases k <;>
      [(change b (p + vec2 0 0) ≠ b (p + vec2 1 0); rw [hp0, h1]; cases b p <;> decide);
       (change b (p + vec2 1 0) ≠ b (p + vec2 2 0); rw [h1, h2]; cases b p <;> decide);
       (change b (p + vec2 2 0) ≠ b (p + vec2 3 0); rw [h2, h3]; cases b p <;> decide);
       (change b (p + vec2 3 0) ≠ b (p + vec2 4 0); rw [h3, h4]; cases b p <;> decide)]
  rcases hend with htop | hbot
  · have hflat : ∀ k : Fin 4, b (p + vec2 (k.1 : ℤ) 1) = b (p + vec2 ((k.1 : ℤ) + 1) 1) := by
      intro k; by_contra hne; refine hb (p + vec2 (k.1 : ℤ) 0) ⟨?_, ?_⟩
      · rwa [add_assoc, vec2_Add, add_zero, zero_add, add_assoc, vec2_Add, zero_add]
      · rw [add_assoc, vec2_Add, add_zero]; exact hstep_row k
    exact htop ((hflat 0).trans ((hflat 1).trans ((hflat 2).trans (hflat 3))))
  · have hflat : ∀ k : Fin 4,
        b (p + vec2 (k.1 : ℤ) (-1)) = b (p + vec2 ((k.1 : ℤ) + 1) (-1)) := by
      intro k; by_contra hne; refine hb (p + vec2 (k.1 : ℤ) (-1)) ⟨?_, ?_⟩
      · rw [show (p + vec2 (k.1 : ℤ) (-1)) + vec2 0 1 = p + vec2 (k.1 : ℤ) 0 by
            rw [add_assoc, vec2_Add]; simp,
          show (p + vec2 (k.1 : ℤ) (-1)) + vec2 1 1 = p + vec2 ((k.1 : ℤ) + 1) 0 by
            rw [add_assoc, vec2_Add]; simp]; exact hstep_row k
      · rwa [add_assoc, vec2_Add, add_zero]
    exact hbot ((hflat 0).trans ((hflat 1).trans ((hflat 2).trans (hflat 3))))

/-- The `5 × 6` vertex rectangle `R = [0, 4] × [0, 5]` in `ℤ^2`. -/
def rectR51 : Finset (Zd 2) :=
  Fintype.piFinset fun i : Fin 2 ↦ if i = 0 then Finset.Icc (0 : ℤ) 4 else Finset.Icc (0 : ℤ) 5
/-- Membership characterization for `rectR51`. -/
@[simp, grind =] theorem mem_rectR51_iff {p : Zd 2} :
    p ∈ rectR51 ↔ (0 ≤ p 0 ∧ p 0 ≤ 4) ∧ (0 ≤ p 1 ∧ p 1 ≤ 5) := by
  simp [rectR51, Fin.forall_fin_two]
/-- Boundary `∂R = ({0, 4} × [0, 5]) ∪ ([0, 4] × {0, 5})` of `rectR51`. -/
def boundaryR51 : Finset (Zd 2) := rectR51.filter fun p ↦ p 0 = 0 ∨ p 0 = 4 ∨ p 1 = 0 ∨ p 1 = 5
/-- Membership characterization for `boundaryR51`. -/
@[simp, grind =] theorem mem_boundaryR51_iff {p : Zd 2} :
    p ∈ boundaryR51 ↔ p ∈ rectR51 ∧ (p 0 = 0 ∨ p 0 = 4 ∨ p 1 = 0 ∨ p 1 = 5) := Finset.mem_filter
/-- Inclusion of `boundaryR51` into `rectR51`. -/
theorem boundaryR51_subset_rectR51 : (boundaryR51 : Set (Zd 2)) ⊆ (rectR51 : Set (Zd 2)) :=
  fun _ hp ↦ (mem_boundaryR51_iff.mp hp).1
/-- Point constructor `(x, y)` in `rectR51` for `0 ≤ x ≤ 4` and `0 ≤ y ≤ 5`. -/
def rectR51Pt (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ 4) (hy : 0 ≤ y ∧ y ≤ 5) : ↥(rectR51 : Set (Zd 2)) :=
  ⟨vec2 x y, Finset.mem_coe.mpr (mem_rectR51_iff.mpr ⟨hx, hy⟩)⟩

private def IsLocallyValid51 (blk : Fin 5 → Fin 6 → Bool) : Prop :=
  ∀ (i : Fin 4) (j : Fin 5),
    ¬ (blk i.castSucc j.succ ≠ blk i.succ j.succ ∧
      blk i.castSucc j.castSucc ≠ blk i.succ j.castSucc)
private instance (blk : Fin 5 → Fin 6 → Bool) : Decidable (IsLocallyValid51 blk) :=
  inferInstanceAs (Decidable (∀ (_ : Fin 4) (_ : Fin 5), _))
private def findFlat5 (r : Fin 5 → Bool) : Fin 4 :=
  if r 0 = r 1 then 0 else if r 1 = r 2 then 1 else if r 2 = r 3 then 2 else 3
private theorem findFlat5_spec {r : Fin 5 → Bool}
    (hnalt : ¬ (r 1 = !r 0 ∧ r 2 = r 0 ∧ r 3 = !r 0 ∧ r 4 = r 0)) :
    r (findFlat5 r).castSucc = r (findFlat5 r).succ := by
  have hex : ∃ k : Fin 4, r k.castSucc = r k.succ := by
    by_contra hall; push Not at hall
    have h01 := hall 0; have h12 := hall 1; have h23 := hall 2; have h34 := hall 3; refine hnalt ?_
    cases h0 : r 0 <;> cases h1 : r 1 <;> cases h2 : r 2 <;> cases h3 : r 3 <;>
      cases h4 : r 4 <;> simp_all
  dsimp only [findFlat5]; split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · rcases hex with ⟨k, hk⟩
    fin_cases k <;> [exact absurd hk h0; exact absurd hk h1; exact absurd hk h2; exact hk]
private def avoidOne (k : Fin 4) : Fin 4 := if k = 0 then 1 else 0
private theorem avoidOne_ne (k : Fin 4) : avoidOne k ≠ k := by fin_cases k <;> decide
private def avoidTwo (a b : Fin 4) : Fin 4 :=
  if (0 : Fin 4) ≠ a ∧ (0 : Fin 4) ≠ b then 0
  else if (1 : Fin 4) ≠ a ∧ (1 : Fin 4) ≠ b then 1 else 2
private theorem avoidTwo_ne (a b : Fin 4) : avoidTwo a b ≠ a ∧ avoidTwo a b ≠ b := by
  fin_cases a <;> fin_cases b <;> decide
private def stepRow5 (s t : Bool) (k : Fin 4) (i : Fin 5) : Bool := if i.1 ≤ k.1 then s else t
private theorem stepRow5_four (s t : Bool) (k : Fin 4) : stepRow5 s t k 4 = t := by
  fin_cases k <;> rfl
private theorem stepRow5_eq_of_ne {s t : Bool} {k i : Fin 4} (hik : i ≠ k) :
    stepRow5 s t k i.castSucc = stepRow5 s t k i.succ := by
  fin_cases k <;> fin_cases i <;> simp_all [stepRow5]
private def buildValid51 (blk : Fin 5 → Fin 6 → Bool) (i : Fin 5) : Fin 6 → Bool
  | ⟨0, _⟩ => blk i 0 | ⟨5, _⟩ => blk i 5
  | ⟨1, _⟩ => stepRow5 (blk 0 1) (blk 4 1) (findFlat5 fun m ↦ blk m 0) i
  | ⟨2, _⟩ => stepRow5 (blk 0 2) (blk 4 2) (avoidOne (findFlat5 fun m ↦ blk m 0)) i
  | ⟨3, _⟩ => stepRow5 (blk 0 3) (blk 4 3)
      (avoidTwo (avoidOne (findFlat5 fun m ↦ blk m 0)) (findFlat5 fun m ↦ blk m 5)) i
  | ⟨4, _⟩ => stepRow5 (blk 0 4) (blk 4 4) (findFlat5 fun m ↦ blk m 5) i
private def repairLocal51 (blk : Fin 5 → Fin 6 → Bool) : Fin 5 → Fin 6 → Bool :=
  if IsLocallyValid51 blk then blk else buildValid51 blk
private theorem repairLocal51_eq_self_of_valid {blk : Fin 5 → Fin 6 → Bool}
    (h : IsLocallyValid51 blk) : repairLocal51 blk = blk := by simp [repairLocal51, h]
private theorem repairLocal51_boundary (blk : Fin 5 → Fin 6 → Bool) (i : Fin 5) (j : Fin 6)
    (hb : i = 0 ∨ i = Fin.last 4 ∨ j = 0 ∨ j = Fin.last 5) : repairLocal51 blk i j = blk i j := by
  dsimp only [repairLocal51]; split_ifs with h
  · rfl
  · rcases hb with rfl | rfl | rfl | rfl <;> [fin_cases j <;> rfl;
      fin_cases j <;> [rfl; exact stepRow5_four _ _ _; exact stepRow5_four _ _ _;
        exact stepRow5_four _ _ _; exact stepRow5_four _ _ _; rfl]; rfl; rfl]
private theorem isLocallyValid51_repairLocal51 {blk : Fin 5 → Fin 6 → Bool}
    (hbot : blk 0 1 ≠ blk 4 1 →
      ¬ (blk 1 0 = !blk 0 0 ∧ blk 2 0 = blk 0 0 ∧ blk 3 0 = !blk 0 0 ∧ blk 4 0 = blk 0 0))
    (htop : blk 0 4 ≠ blk 4 4 →
      ¬ (blk 1 5 = !blk 0 5 ∧ blk 2 5 = blk 0 5 ∧ blk 3 5 = !blk 0 5 ∧ blk 4 5 = blk 0 5)) :
    IsLocallyValid51 (repairLocal51 blk) := by
  dsimp only [repairLocal51]; split_ifs with h
  · exact h
  · intro i j; let k₁ := findFlat5 (fun m ↦ blk m 0); let k₄ := findFlat5 (fun m ↦ blk m 5)
    let k₂ := avoidOne k₁; let k₃ := avoidTwo k₂ k₄; fin_cases j
    · change ¬ (stepRow5 (blk 0 1) (blk 4 1) k₁ i.castSucc ≠
          stepRow5 (blk 0 1) (blk 4 1) k₁ i.succ ∧ blk i.castSucc 0 ≠ blk i.succ 0)
      by_cases hs : blk 0 1 = blk 4 1
      · intro ⟨h1, _⟩; rw [hs] at h1; simp [stepRow5] at h1
      · by_cases hik : i = k₁ <;>
          [(subst hik; exact fun ⟨_, h0⟩ ↦ h0 (findFlat5_spec (r := fun m ↦ blk m 0) (hbot hs)));
           exact fun ⟨h1, _⟩ ↦ h1 (stepRow5_eq_of_ne hik)]
    · change ¬ (stepRow5 (blk 0 2) (blk 4 2) k₂ i.castSucc ≠
          stepRow5 (blk 0 2) (blk 4 2) k₂ i.succ ∧
        stepRow5 (blk 0 1) (blk 4 1) k₁ i.castSucc ≠ stepRow5 (blk 0 1) (blk 4 1) k₁ i.succ)
      by_cases hik : i = k₁ <;>
        [(subst hik; exact fun ⟨h2, _⟩ ↦ h2 (stepRow5_eq_of_ne (Ne.symm (avoidOne_ne k₁))));
         exact fun ⟨_, h1⟩ ↦ h1 (stepRow5_eq_of_ne hik)]
    · change ¬ (stepRow5 (blk 0 3) (blk 4 3) k₃ i.castSucc ≠
          stepRow5 (blk 0 3) (blk 4 3) k₃ i.succ ∧
        stepRow5 (blk 0 2) (blk 4 2) k₂ i.castSucc ≠ stepRow5 (blk 0 2) (blk 4 2) k₂ i.succ)
      by_cases hik : i = k₂ <;>
        [(subst hik; exact fun ⟨h3, _⟩ ↦ h3 (stepRow5_eq_of_ne (Ne.symm (avoidTwo_ne k₂ k₄).1)));
         exact fun ⟨_, h2⟩ ↦ h2 (stepRow5_eq_of_ne hik)]
    · change ¬ (stepRow5 (blk 0 4) (blk 4 4) k₄ i.castSucc ≠
          stepRow5 (blk 0 4) (blk 4 4) k₄ i.succ ∧
        stepRow5 (blk 0 3) (blk 4 3) k₃ i.castSucc ≠ stepRow5 (blk 0 3) (blk 4 3) k₃ i.succ)
      by_cases hik : i = k₄ <;>
        [(subst hik; exact fun ⟨_, h3⟩ ↦ h3 (stepRow5_eq_of_ne (Ne.symm (avoidTwo_ne k₂ k₄).2)));
         exact fun ⟨h4, _⟩ ↦ h4 (stepRow5_eq_of_ne hik)]
    · change ¬ (blk i.castSucc 5 ≠ blk i.succ 5 ∧
        stepRow5 (blk 0 4) (blk 4 4) k₄ i.castSucc ≠ stepRow5 (blk 0 4) (blk 4 4) k₄ i.succ)
      by_cases hs : blk 0 4 = blk 4 4
      · intro ⟨_, h4⟩; rw [hs] at h4; simp [stepRow5] at h4
      · by_cases hik : i = k₄ <;>
          [(subst hik; exact fun ⟨h5, _⟩ ↦ h5 (findFlat5_spec (r := fun m ↦ blk m 5) (htop hs)));
           exact fun ⟨_, h4⟩ ↦ h4 (stepRow5_eq_of_ne hik)]
private def extGrid51 (blk : Fin 5 → Fin 6 → Bool) (p : Zd 2) : Bool :=
  if h : 0 ≤ p 1 ∧ p 1 ≤ 5 then blk (clampFin 4 (p 0)) ⟨(p 1).toNat, by omega⟩ else false
private theorem extGrid51_vec2_of_mem (blk : Fin 5 → Fin 6 → Bool) (u v : ℤ) (hv : 0 ≤ v ∧ v ≤ 5) :
    extGrid51 blk (vec2 u v) = blk (clampFin 4 u) ⟨v.toNat, by omega⟩ := by simp [extGrid51, hv]
private theorem extGrid51_vec2_of_not_mem (blk : Fin 5 → Fin 6 → Bool) (u v : ℤ)
    (hv : ¬ (0 ≤ v ∧ v ≤ 5)) : extGrid51 blk (vec2 u v) = false := by simp [extGrid51, hv]
private theorem extGrid51_mem_noHorizSplit {blk : Fin 5 → Fin 6 → Bool}
    (hval : IsLocallyValid51 blk) : extGrid51 blk ∈ noHorizSplitSubshift := by
  rw [mem_noHorizSplitSubshift_iff]; intro p
  let u := p 0; let v := p 1; have hp00 : p = vec2 u v := (eta_vec2 p).symm
  dsimp only [HasHorizSplitAt]
  rw [show p + vec2 0 1 = vec2 u (v + 1) by rw [hp00, vec2_Add, add_zero],
    show p + vec2 1 1 = vec2 (u + 1) (v + 1) by rw [hp00, vec2_Add],
    show p + vec2 1 0 = vec2 (u + 1) v by rw [hp00, vec2_Add, add_zero], hp00]
  by_cases hv0 : 0 ≤ v ∧ v ≤ 5
  · by_cases hv1 : 0 ≤ v + 1 ∧ v + 1 ≤ 5
    · intro ⟨htop, hbot⟩
      rw [extGrid51_vec2_of_mem _ _ _ hv0, extGrid51_vec2_of_mem _ _ _ hv0] at hbot
      rw [extGrid51_vec2_of_mem _ _ _ hv1, extGrid51_vec2_of_mem _ _ _ hv1] at htop
      by_cases hu : u < 0 ∨ (4 : ℤ) ≤ u
      · rw [clampFin_eq_step_of_out hu] at hbot; exact hbot rfl
      · let i : Fin 4 := ⟨u.toNat, by omega⟩; let j : Fin 5 := ⟨v.toNat, by omega⟩
        have hu_eq : u = (i.1 : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        have hj0 : (⟨v.toNat, by omega⟩ : Fin 6) = j.castSucc := by ext; rfl
        have hj1 : (⟨(v + 1).toNat, by omega⟩ : Fin 6) = j.succ := by ext; simp [j]; omega
        rw [hj0, hu_eq, clampFin_coe_castSucc, clampFin_coe_succ] at hbot
        rw [hj1, hu_eq, clampFin_coe_castSucc, clampFin_coe_succ] at htop
        exact hval i j ⟨htop, hbot⟩
    · intro ⟨htop, _⟩
      rw [extGrid51_vec2_of_not_mem _ _ _ hv1, extGrid51_vec2_of_not_mem _ _ _ hv1] at htop
      exact htop rfl
  · intro ⟨_, hbot⟩
    rw [extGrid51_vec2_of_not_mem _ _ _ hv0, extGrid51_vec2_of_not_mem _ _ _ hv0] at hbot
    exact hbot rfl

/-- Every `R`-pattern `π` on `R = [0, 4] × [0, 5]` without an alternating bottom row paired with
distinct `(0, 1)` and `(4, 1)` bits and without an alternating top row paired with distinct
`(0, 4)` and `(4, 4)` bits coincides on `∂R` with a valid `R`-pattern `π'` of
`noHorizSplitSubshift`. -/
theorem exists_valid_rectR51_pattern_same_boundary
    (π : ↥(rectR51 : Set (Zd 2)) → Bool)
    (hbot : π (rectR51Pt 0 1 (by omega) (by omega)) ≠ π (rectR51Pt 4 1 (by omega) (by omega)) →
      ¬ (π (rectR51Pt 1 0 (by omega) (by omega)) = !π (rectR51Pt 0 0 (by omega) (by omega)) ∧
        π (rectR51Pt 2 0 (by omega) (by omega)) = π (rectR51Pt 0 0 (by omega) (by omega)) ∧
        π (rectR51Pt 3 0 (by omega) (by omega)) = !π (rectR51Pt 0 0 (by omega) (by omega)) ∧
        π (rectR51Pt 4 0 (by omega) (by omega)) = π (rectR51Pt 0 0 (by omega) (by omega))))
    (htop : π (rectR51Pt 0 4 (by omega) (by omega)) ≠ π (rectR51Pt 4 4 (by omega) (by omega)) →
      ¬ (π (rectR51Pt 1 5 (by omega) (by omega)) = !π (rectR51Pt 0 5 (by omega) (by omega)) ∧
        π (rectR51Pt 2 5 (by omega) (by omega)) = π (rectR51Pt 0 5 (by omega) (by omega)) ∧
        π (rectR51Pt 3 5 (by omega) (by omega)) = !π (rectR51Pt 0 5 (by omega) (by omega)) ∧
        π (rectR51Pt 4 5 (by omega) (by omega)) = π (rectR51Pt 0 5 (by omega) (by omega)))) :
    ∃ π' : ↥(rectR51 : Set (Zd 2)) → Bool, IsValidPattern noHorizSplitSubshift π' ∧
      ∀ q : ↥(boundaryR51 : Set (Zd 2)),
        π' ⟨q.1, boundaryR51_subset_rectR51 q.2⟩ = π ⟨q.1, boundaryR51_subset_rectR51 q.2⟩ := by
  let blk : Fin 5 → Fin 6 → Bool := fun i j ↦
    π (rectR51Pt (i.1 : ℤ) (j.1 : ℤ) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  let blk' := repairLocal51 blk; let B := extGrid51 blk'
  refine ⟨fun p ↦ B p.1, ⟨B, extGrid51_mem_noHorizSplit (isLocallyValid51_repairLocal51 hbot htop),
    fun _ ↦ rfl⟩, fun q ↦ ?_⟩
  obtain ⟨hqR, hqB⟩ := mem_boundaryR51_iff.mp (Finset.mem_coe.mp q.2)
  obtain ⟨hx, hy⟩ := mem_rectR51_iff.mp hqR
  let iq : Fin 5 := ⟨(q.1 0).toNat, by omega⟩; let jq : Fin 6 := ⟨(q.1 1).toNat, by omega⟩
  have hclamp : clampFin 4 (q.1 0) = iq := by
    by_cases h0 : q.1 0 ≤ 0
    · rw [clampFin_of_le_zero h0]; ext; simp [iq]; omega
    · by_cases h4 : (4 : ℤ) ≤ q.1 0 <;>
        [(rw [clampFin_of_ge h4]; ext; simp [iq]; omega); (ext; simp [clampFin, h0, h4, iq])]
  have hB_eq : B q.1 = blk' iq jq := by simp [B, extGrid51, hy, hclamp, jq]
  have hb_idx : iq = 0 ∨ iq = Fin.last 4 ∨ jq = 0 ∨ jq = Fin.last 5 := by
    rcases hqB with h | h | h | h <;>
      [exact Or.inl (by ext; simp [iq, h]); exact Or.inr (Or.inl (by ext; simp [iq, h]));
       exact Or.inr (Or.inr (Or.inl (by ext; simp [jq, h])));
       exact Or.inr (Or.inr (Or.inr (by ext; simp [jq, h])))]
  have hpt : rectR51Pt (iq.1 : ℤ) (jq.1 : ℤ) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ =
      ⟨q.1, boundaryR51_subset_rectR51 q.2⟩ :=
    Subtype.ext <| zd2_ext (by simp [rectR51Pt, iq, Int.toNat_of_nonneg hx.1])
      (by simp [rectR51Pt, jq, Int.toNat_of_nonneg hy.1])
  change B q.1 = π ⟨q.1, boundaryR51_subset_rectR51 q.2⟩
  rw [hB_eq]; exact (repairLocal51_boundary blk iq jq hb_idx).trans (congrArg π hpt)

private def badAlt51 (z : Zd 2 → Bool) (p0 : Zd 2) : Bool :=
  (z (p0 + vec2 1 0) == !z p0) && (z (p0 + vec2 2 0) == z p0) &&
  (z (p0 + vec2 3 0) == !z p0) && (z (p0 + vec2 4 0) == z p0) &&
  ((z (p0 + vec2 0 1) != z (p0 + vec2 4 1)) || (z (p0 + vec2 0 (-1)) != z (p0 + vec2 4 (-1))))
private theorem badAlt51_eq_true_iff {z : Zd 2 → Bool} {p0 : Zd 2} :
    badAlt51 z p0 = true ↔ HasAlternatingRow5At z p0 ∧
      (z (p0 + vec2 0 1) ≠ z (p0 + vec2 4 1) ∨ z (p0 + vec2 0 (-1)) ≠ z (p0 + vec2 4 (-1))) := by
  simp only [badAlt51, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    HasAlternatingRow5At]; tauto
private def retractStep1 (z : Zd 2 → Bool) : Zd 2 → Bool := fun q ↦
  if q 1 % 5 = 0 ∧ q 0 % 4 ≠ 0 then
    let p0 := vec2 (4 * (q 0 / 4)) (q 1); if badAlt51 z p0 then z p0 else z q
  else z q
private theorem continuous_retractStep1 : Continuous retractStep1 := by
  refine continuous_pi fun q ↦ ?_; dsimp only [retractStep1]; split_ifs with hmod
  · let p0 := vec2 (4 * (q 0 / 4)) (q 1)
    let pts : Fin 10 → Zd 2 :=
      ![q, p0, p0 + vec2 1 0, p0 + vec2 2 0, p0 + vec2 3 0, p0 + vec2 4 0,
        p0 + vec2 0 1, p0 + vec2 4 1, p0 + vec2 0 (-1), p0 + vec2 4 (-1)]
    let loc : (Fin 10 → Bool) → Bool := fun w ↦
      if (w 2 == !w 1) && (w 3 == w 1) && (w 4 == !w 1) && (w 5 == w 1) &&
          ((w 6 != w 7) || (w 8 != w 9)) then w 1 else w 0
    have hgather : Continuous (fun z : Zd 2 → Bool ↦ fun k : Fin 10 ↦ z (pts k)) :=
      continuous_pi fun k ↦ continuous_apply (pts k)
    exact (continuous_of_discreteTopology (f := loc)).comp hgather
  · exact continuous_apply q
private theorem retractStep1_eq_self_of_mem {z : Zd 2 → Bool} (hz : z ∈ noHorizSplitSubshift) :
    retractStep1 z = z := by
  ext q; dsimp only [retractStep1]; split_ifs with hmod hbad <;>
    [exact absurd hz (not_mem_noHorizSplitSubshift_of_alternating_row
      (badAlt51_eq_true_iff.mp hbad).1 (badAlt51_eq_true_iff.mp hbad).2); rfl; rfl]
private theorem retractStep1_shift45 (g : Zd 2) (z : Zd 2 → Bool) :
    retractStep1 (shift (scaleVec (vec2 4 5) g) z) =
      shift (scaleVec (vec2 4 5) g) (retractStep1 z) := by
  ext q; have h0 : (scaleVec (vec2 4 5) g + q) 0 = 4 * g 0 + q 0 := rfl
  have h1 : (scaleVec (vec2 4 5) g + q) 1 = 5 * g 1 + q 1 := rfl
  have hm0 : (4 * g 0 + q 0) % 4 = q 0 % 4 := by rw [add_comm, Int.add_mul_emod_self_left]
  have hm1 : (5 * g 1 + q 1) % 5 = q 1 % 5 := by rw [add_comm, Int.add_mul_emod_self_left]
  have hd0 : 4 * ((4 * g 0 + q 0) / 4) = 4 * g 0 + 4 * (q 0 / 4) := by
    rw [add_comm (4 * g 0) (q 0), Int.add_mul_ediv_left (q 0) (g 0) (by decide)]; ring
  have hp0 : scaleVec (vec2 4 5) g + vec2 (4 * (q 0 / 4)) (q 1) =
      vec2 (4 * ((4 * g 0 + q 0) / 4)) (5 * g 1 + q 1) :=
    zd2_ext (by simp [scaleVec, hd0]) (by simp [scaleVec])
  have hbad : badAlt51 (shift (scaleVec (vec2 4 5) g) z) (vec2 (4 * (q 0 / 4)) (q 1)) =
      badAlt51 z (vec2 (4 * ((4 * g 0 + q 0) / 4)) (5 * g 1 + q 1)) := by
    simp only [badAlt51, shift_apply, ← add_assoc, hp0]
  dsimp only [retractStep1, shift_apply]; rw [h0, h1, hm0, hm1]
  by_cases hmod : q 1 % 5 = 0 ∧ q 0 % 4 ≠ 0 <;>
    [simp only [hmod, hbad, hp0]; simp only [hmod, ↓reduceIte]]
private theorem retractStep1_no_bad_at_grid (z : Zd 2 → Bool) (m k : ℤ) :
    let z₁ := retractStep1 z; let p0 := vec2 (4 * m) (5 * k)
    ¬ (HasAlternatingRow5At z₁ p0 ∧ (z₁ (p0 + vec2 0 1) ≠ z₁ (p0 + vec2 4 1) ∨
      z₁ (p0 + vec2 0 (-1)) ≠ z₁ (p0 + vec2 4 (-1)))) := by
  intro z₁ p0 ⟨halt₁, hend₁⟩
  have hy_nonmult : ∀ (u v : ℤ), v % 5 ≠ 0 → z₁ (vec2 u v) = z (vec2 u v) :=
    fun u v hv ↦ by simp [z₁, retractStep1, hv]
  have hx_mult : ∀ (c v : ℤ), z₁ (vec2 (4 * c) v) = z (vec2 (4 * c) v) := fun c v ↦ by
    simp [z₁, retractStep1, Int.mul_emod_right 4 c]
  have hend_z : z (p0 + vec2 0 1) ≠ z (p0 + vec2 4 1) ∨
      z (p0 + vec2 0 (-1)) ≠ z (p0 + vec2 4 (-1)) := by
    rw [show p0 + vec2 0 1 = vec2 (4 * m) (5 * k + 1) by rw [vec2_Add, add_zero],
      show p0 + vec2 4 1 = vec2 (4 * m + 4) (5 * k + 1) from vec2_Add _ _ _ _,
      show p0 + vec2 0 (-1) = vec2 (4 * m) (5 * k + (-1)) by rw [vec2_Add, add_zero],
      show p0 + vec2 4 (-1) = vec2 (4 * m + 4) (5 * k + (-1)) from vec2_Add _ _ _ _] at hend₁ ⊢
    rwa [hy_nonmult _ _ (by omega), hy_nonmult _ _ (by omega),
      hy_nonmult _ _ (by omega), hy_nonmult _ _ (by omega)] at hend₁
  by_cases hbad : badAlt51 z p0 = true
  · have hz0 : z₁ p0 = z p0 := hx_mult m (5 * k)
    have hz1 : z₁ (p0 + vec2 1 0) = z p0 := by
      have hm5 : (5 * k) % 5 = 0 := Int.mul_emod_right 5 k
      have hm4 : (4 * m + 1) % 4 ≠ 0 := by omega
      have hd4 : 4 * ((4 * m + 1) / 4) = 4 * m := by omega
      rw [show p0 + vec2 1 0 = vec2 (4 * m + 1) (5 * k) by rw [vec2_Add, add_zero]]
      dsimp only [z₁, retractStep1]; split_ifs with hm hb <;>
        [rw [vec2_zero_idx, vec2_one_idx, hd4];
         (rw [vec2_zero_idx, vec2_one_idx, hd4] at hb; exact absurd hbad hb);
         exact absurd ⟨hm5, hm4⟩ hm]
    have hc := halt₁.1; rw [hz0, hz1] at hc; cases z p0 <;> simp at hc
  · have h_unchanged : ∀ c : ℤ, 0 ≤ c → c ≤ 4 → z₁ (p0 + vec2 c 0) = z (p0 + vec2 c 0) := by
      intro c hc0 hc4; rw [show p0 + vec2 c 0 = vec2 (4 * m + c) (5 * k) by rw [vec2_Add, add_zero]]
      by_cases hc_end : c = 0 ∨ c = 4
      · rcases hc_end with rfl | rfl <;>
          [simpa using hx_mult m (5 * k);
           (rw [show 4 * m + 4 = 4 * (m + 1) by ring]; exact hx_mult (m + 1) (5 * k))]
      · have hd : 4 * ((4 * m + c) / 4) = 4 * m := by omega
        dsimp only [z₁, retractStep1]; split_ifs with hm hb <;>
          [(rw [vec2_zero_idx, vec2_one_idx, hd] at hb; exact absurd hb hbad); rfl; rfl]
    have h0 : z₁ p0 = z p0 := hx_mult m (5 * k); rcases halt₁ with ⟨ha1, ha2, ha3, ha4⟩
    rw [h_unchanged 1 (by omega) (by omega), h0] at ha1
    rw [h_unchanged 2 (by omega) (by omega), h0] at ha2
    rw [h_unchanged 3 (by omega) (by omega), h0] at ha3
    rw [h_unchanged 4 (by omega) (by omega), h0] at ha4
    exact hbad (badAlt51_eq_true_iff.mpr ⟨⟨ha1, ha2, ha3, ha4⟩, hend_z⟩)
private theorem retractStep1_row_clean (z : Zd 2 → Bool) (m n : ℤ) :
    let z₁ := retractStep1 z
    let blk : Fin 5 → Fin 6 → Bool := fun i j ↦ z₁ (vec2 (4 * m + i.1) (5 * n + j.1))
    (blk 0 1 ≠ blk 4 1 →
      ¬ (blk 1 0 = !blk 0 0 ∧ blk 2 0 = blk 0 0 ∧ blk 3 0 = !blk 0 0 ∧ blk 4 0 = blk 0 0)) ∧
    (blk 0 4 ≠ blk 4 4 →
      ¬ (blk 1 5 = !blk 0 5 ∧ blk 2 5 = blk 0 5 ∧ blk 3 5 = !blk 0 5 ∧ blk 4 5 = blk 0 5)) := by
  intro z₁ blk
  have hv_bot (c : ℤ) : vec2 (4 * m) (5 * n) + vec2 c 0 = vec2 (4 * m + c) (5 * n + 0) :=
    vec2_Add _ _ _ _
  have hv_top (c : ℤ) : vec2 (4 * m) (5 * (n + 1)) + vec2 c 0 = vec2 (4 * m + c) (5 * n + 5) :=
    zd2_ext (by simp) (by change 5 * (n + 1) + 0 = 5 * n + 5; ring)
  have hv0_bot : vec2 (4 * m) (5 * n) = vec2 (4 * m + 0) (5 * n + 0) := by simp
  have hv0_top : vec2 (4 * m) (5 * (n + 1)) = vec2 (4 * m + 0) (5 * n + 5) :=
    zd2_ext (by simp) (by change 5 * (n + 1) = 5 * n + 5; ring)
  refine ⟨fun hne01 halt0 ↦ retractStep1_no_bad_at_grid z m n ⟨?_, Or.inl ?_⟩,
    fun hne44 halt5 ↦ retractStep1_no_bad_at_grid z m (n + 1) ⟨?_, Or.inr ?_⟩⟩
  · dsimp only [HasAlternatingRow5At]; rwa [hv_bot 1, hv_bot 2, hv_bot 3, hv_bot 4, hv0_bot]
  · rwa [show vec2 (4 * m) (5 * n) + vec2 0 1 = vec2 (4 * m + 0) (5 * n + 1) from vec2_Add _ _ _ _,
      show vec2 (4 * m) (5 * n) + vec2 4 1 = vec2 (4 * m + 4) (5 * n + 1) from vec2_Add _ _ _ _]
  · dsimp only [HasAlternatingRow5At]; rwa [hv_top 1, hv_top 2, hv_top 3, hv_top 4, hv0_top]
  · rwa [show vec2 (4 * m) (5 * (n + 1)) + vec2 0 (-1) = vec2 (4 * m + 0) (5 * n + 4) from
        zd2_ext (by simp) (by change 5 * (n + 1) + (-1) = 5 * n + 4; ring),
      show vec2 (4 * m) (5 * (n + 1)) + vec2 4 (-1) = vec2 (4 * m + 4) (5 * n + 4) from
        zd2_ext (by simp) (by change 5 * (n + 1) + (-1) = 5 * n + 4; ring)]

private def retractStep2 : (Zd 2 → Bool) → Zd 2 → Bool :=
  gridRepairStep 4 5 (by decide) (by decide) repairLocal51
private theorem retractStep2_eval (z₁ : Zd 2 → Bool) (m n : ℤ) (i : Fin 5) (j : Fin 6) :
    retractStep2 z₁ (vec2 (4 * m + i.1) (5 * n + j.1)) =
      repairLocal51 (fun i' j' ↦ z₁ (vec2 (4 * m + i'.1) (5 * n + j'.1))) i j :=
  gridRepairStep_block_eval (w := 4) (h := 5) (by decide) (by decide) repairLocal51_boundary
    z₁ m n i j
private theorem retractStep2_shift45 (g : Zd 2) (z₁ : Zd 2 → Bool) :
    retractStep2 (shift (scaleVec (vec2 4 5) g) z₁) =
      shift (scaleVec (vec2 4 5) g) (retractStep2 z₁) :=
  gridRepairStep_shift (w := 4) (h := 5) (by decide) (by decide) repairLocal51_boundary g z₁
private def retract51 (z : Zd 2 → Bool) : Zd 2 → Bool := retractStep2 (retractStep1 z)
private theorem hasHorizSplitAt_grid_iff (f : Zd 2 → Bool) (x₀ y₀ : ℤ) (i : Fin 4) (j : Fin 5) :
    HasHorizSplitAt f (vec2 (x₀ + i.castSucc.1) (y₀ + j.castSucc.1)) ↔
      f (vec2 (x₀ + i.castSucc.1) (y₀ + j.succ.1)) ≠ f (vec2 (x₀ + i.succ.1) (y₀ + j.succ.1)) ∧
      f (vec2 (x₀ + i.castSucc.1) (y₀ + j.castSucc.1)) ≠
        f (vec2 (x₀ + i.succ.1) (y₀ + j.castSucc.1)) := by
  dsimp only [HasHorizSplitAt]
  rw [show vec2 (x₀ + i.castSucc.1) (y₀ + j.castSucc.1) + vec2 0 1 =
        vec2 (x₀ + i.castSucc.1) (y₀ + j.succ.1) by
      rw [vec2_Add]; exact zd2_ext (by simp) (by simp [Fin.val_succ]; ring),
    show vec2 (x₀ + i.castSucc.1) (y₀ + j.castSucc.1) + vec2 1 1 =
        vec2 (x₀ + i.succ.1) (y₀ + j.succ.1) by
      rw [vec2_Add]; exact zd2_ext (by simp [Fin.val_succ]; ring) (by simp [Fin.val_succ]; ring),
    show vec2 (x₀ + i.castSucc.1) (y₀ + j.castSucc.1) + vec2 1 0 =
        vec2 (x₀ + i.succ.1) (y₀ + j.castSucc.1) by
      rw [vec2_Add]; exact zd2_ext (by simp [Fin.val_succ]; ring) (by simp)]
private theorem retract51_mem_noHorizSplitSubshift (z : Zd 2 → Bool) :
    retract51 z ∈ noHorizSplitSubshift := by
  rw [mem_noHorizSplitSubshift_iff]; intro p
  obtain ⟨i, j, hp⟩ := eq_vec2_ediv_emod (w := 4) (h := 5) (by decide) (by decide) p
  have hp00 : p = vec2 (4 * (p 0 / 4) + i.castSucc.1) (5 * (p 1 / 5) + j.castSucc.1) := hp
  have hclean := retractStep1_row_clean z (p 0 / 4) (p 1 / 5)
  rw [hp00, hasHorizSplitAt_grid_iff]; dsimp only [retract51]; simp only [retractStep2_eval]
  exact isLocallyValid51_repairLocal51 hclean.1 hclean.2 i j
private theorem retract51_eq_self_of_mem {x : Zd 2 → Bool} (hx : x ∈ noHorizSplitSubshift) :
    retract51 x = x := by
  dsimp only [retract51, retractStep2]; rw [retractStep1_eq_self_of_mem hx]
  exact gridRepairStep_eq_self _ _ fun m n ↦ repairLocal51_eq_self_of_valid fun i j ↦
    (hasHorizSplitAt_grid_iff x (4 * m) (5 * n) i j).not.mp (hx _)
private theorem ha_vec2_4_5 : ∀ i : Fin 2, 0 < vec2 4 5 i := fun i ↦ by fin_cases i <;> decide

/-- The binary SFT `noHorizSplitSubshift` belongs to `L^0_2`. -/
theorem inL0_noHorizSplitSubshift : InL0 2 noHorizSplitSubshift :=
  inL0_of_periodic_factor_fullShift ha_vec2_4_5 retract51
    ((continuous_gridRepairStep 4 5 _ _ repairLocal51).comp continuous_retractStep1)
    retract51_mem_noHorizSplitSubshift
    (fun g b ↦ by dsimp only [retract51]; rw [retractStep1_shift45, retractStep2_shift45])
    (fun x hx ↦ ⟨x, retract51_eq_self_of_mem hx⟩)
/-- The Wang subshift over `sec5CornersTwoEven` belongs to `L^0_2`. -/
theorem inL0_sec5CornersTwoEven : InL0 2 (wangSubshift (sec5CornersTwoEven : Set BicolorTile)) :=
  InL0.factor inL0_noHorizSplitSubshift vertexPotentialFactor_sec5CornersTwoEven
/-- `wangSubshift (maskToTileset 63)` belongs to `L^0_2`. -/
theorem inL0_maskToTileset_63 : InL0 2 (wangSubshift (maskToTileset 63 : Set BicolorTile)) :=
  sec5CornersTwoEven_eq_maskToTileset_63 ▸ inL0_sec5CornersTwoEven

/-! ### Corners and 3 even tiles (`sec5CornersThreeEven`) -/

/-- The 7-tile even bicolor tileset consisting of all even bicolor tiles except `t1111`. -/
def sec5CornersThreeEven : Finset BicolorTile := {t0000, t1100, t0110, t0011, t1001, t1010, t0101}
/-- `sec5CornersThreeEven` equals `evenTilesFinset.erase t1111`. -/
theorem sec5CornersThreeEven_eq_erase :
    sec5CornersThreeEven = evenTilesFinset.erase t1111 := by decide
/-- `sec5CornersThreeEven` equals the canonical orbit representative `maskToTileset 127`. -/
theorem sec5CornersThreeEven_eq_maskToTileset_127 :
    sec5CornersThreeEven = maskToTileset 127 := by decide
/-- Membership in `sec5CornersThreeEven` is equivalent to even parity and avoiding `t1111`. -/
theorem mem_sec5CornersThreeEven_iff {t : BicolorTile} :
    t ∈ sec5CornersThreeEven ↔ t ∈ evenTilesFinset ∧ t ≠ t1111 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide
/-- The `3 × 4` tile rectangle `R = [0, 2] × [0, 3]` in `ℤ^2`. -/
def rectR52 : Finset (Zd 2) :=
  Fintype.piFinset fun i : Fin 2 ↦ if i = 0 then Finset.Icc (0 : ℤ) 2 else Finset.Icc (0 : ℤ) 3
/-- Membership characterization for `rectR52`. -/
@[simp, grind =] theorem mem_rectR52_iff {p : Zd 2} :
    p ∈ rectR52 ↔ (0 ≤ p 0 ∧ p 0 ≤ 2) ∧ (0 ≤ p 1 ∧ p 1 ≤ 3) := by
  simp [rectR52, Fin.forall_fin_two]
/-- Equality of all 14 outer boundary edge colors between two `[0, 2] × [0, 3]` tile patterns. -/
def SameOuterTileBoundary (π π' : ↥(rectR52 : Set (Zd 2)) → BicolorTile) : Prop :=
  (∀ p : ↥(rectR52 : Set (Zd 2)), p.1 0 = 0 → (π p).left = (π' p).left) ∧
  (∀ p : ↥(rectR52 : Set (Zd 2)), p.1 0 = 2 → (π p).right = (π' p).right) ∧
  (∀ p : ↥(rectR52 : Set (Zd 2)), p.1 1 = 0 → (π p).bottom = (π' p).bottom) ∧
  (∀ p : ↥(rectR52 : Set (Zd 2)), p.1 1 = 3 → (π p).top = (π' p).top)

private def gridTileAt (b : Fin 4 → Fin 5 → Bool) (i : Fin 3) (j : Fin 4) : BicolorTile :=
  ⟨Bool.xor (b i.castSucc j.castSucc) (b i.castSucc j.succ),
   Bool.xor (b i.castSucc j.succ) (b i.succ j.succ),
   Bool.xor (b i.succ j.castSucc) (b i.succ j.succ),
   Bool.xor (b i.castSucc j.castSucc) (b i.succ j.castSucc)⟩
private theorem vertexPotentialMap_grid (f : Zd 2 → Bool) (x₀ y₀ : ℤ) (i : Fin 3) (j : Fin 4) :
    vertexPotentialMap f (vec2 (x₀ + i.castSucc.1) (y₀ + j.castSucc.1)) =
      gridTileAt (fun i' j' ↦ f (vec2 (x₀ + i'.1) (y₀ + j'.1))) i j := by
  rw [vertexPotentialMap_apply,
    show vec2 (x₀ + i.castSucc.1) (y₀ + j.castSucc.1) + vec2 0 1 =
        vec2 (x₀ + i.castSucc.1) (y₀ + j.succ.1) by
      rw [vec2_Add]; exact zd2_ext (by simp) (by simp [Fin.val_succ]; ring),
    show vec2 (x₀ + i.castSucc.1) (y₀ + j.castSucc.1) + vec2 1 0 =
        vec2 (x₀ + i.succ.1) (y₀ + j.castSucc.1) by
      rw [vec2_Add]; exact zd2_ext (by simp [Fin.val_succ]; ring) (by simp),
    show vec2 (x₀ + i.castSucc.1) (y₀ + j.castSucc.1) + vec2 1 1 =
        vec2 (x₀ + i.succ.1) (y₀ + j.succ.1) by
      rw [vec2_Add]; exact zd2_ext (by simp [Fin.val_succ]; ring) (by simp [Fin.val_succ]; ring)]
  rfl
private theorem bool_xor_self_false (u : Bool) : Bool.xor u u = false := by cases u <;> rfl
private def correctGrid45 (b : Fin 4 → Fin 5 → Bool) (i : Fin 4) (j : Fin 5) : Bool :=
  match i.1, j.1 with
  | 1, 1 => b 1 0 | 2, 1 => b 3 1 | 1, 2 => b 0 2 | 2, 2 => b 0 2
  | 1, 3 => b 1 4 | 2, 3 => b 3 3 | _, _ => b i j
private theorem gridTileAt_correctGrid45_ne_t1111 (b : Fin 4 → Fin 5 → Bool)
    (i : Fin 3) (j : Fin 4) : gridTileAt (correctGrid45 b) i j ≠ t1111 := by
  change gridTileAt (correctGrid45 b) i j ≠ ⟨true, true, true, true⟩
  fin_cases i <;> fin_cases j <;> simp [gridTileAt, correctGrid45, WangTile.ext_iff]
private theorem gridTileAt_correctGrid45_outer_left (b : Fin 4 → Fin 5 → Bool) (j : Fin 4) :
    (gridTileAt (correctGrid45 b) 0 j).left = (gridTileAt b 0 j).left := by fin_cases j <;> rfl
private theorem gridTileAt_correctGrid45_outer_right (b : Fin 4 → Fin 5 → Bool) (j : Fin 4) :
    (gridTileAt (correctGrid45 b) 2 j).right = (gridTileAt b 2 j).right := by fin_cases j <;> rfl
private theorem gridTileAt_correctGrid45_outer_bottom (b : Fin 4 → Fin 5 → Bool) (i : Fin 3) :
    (gridTileAt (correctGrid45 b) i 0).bottom = (gridTileAt b i 0).bottom := by fin_cases i <;> rfl
private theorem gridTileAt_correctGrid45_outer_top (b : Fin 4 → Fin 5 → Bool) (i : Fin 3) :
    (gridTileAt (correctGrid45 b) i 3).top = (gridTileAt b i 3).top := by fin_cases i <;> rfl

private theorem clampedGrid_mem_sec5CornersThreeEven {b' : Fin 4 → Fin 5 → Bool}
    (hb' : ∀ (i : Fin 3) (j : Fin 4), gridTileAt b' i j ≠ t1111) :
    vertexPotentialMap (fun p ↦ b' (clampFin 3 (p 0)) (clampFin 4 (p 1))) ∈
      wangSubshift (sec5CornersThreeEven : Set BicolorTile) := by
  let B : Zd 2 → Bool := fun p ↦ b' (clampFin 3 (p 0)) (clampFin 4 (p 1))
  have heven := vertexPotentialMap_mem_evenTiles B
  refine ⟨fun p ↦ ?_, heven.2.1, heven.2.2⟩
  rw [Finset.mem_coe, mem_sec5CornersThreeEven_iff]; refine ⟨Finset.mem_coe.mp (heven.1 p), ?_⟩
  let u := p 0; let v := p 1; have hp00 : p = vec2 u v := (eta_vec2 p).symm
  have hp10 : p + vec2 1 0 = vec2 (u + 1) v := by rw [hp00, vec2_Add, add_zero]
  have hp01 : p + vec2 0 1 = vec2 u (v + 1) := by rw [hp00, vec2_Add, add_zero]
  have hp11 : p + vec2 1 1 = vec2 (u + 1) (v + 1) := by rw [hp00, vec2_Add]
  by_cases hu : u < 0 ∨ (3 : ℤ) ≤ u
  · intro h1111; have hbot := congrArg WangTile.bottom h1111
    rw [vertexPotentialMap_apply, hp10, hp00] at hbot
    dsimp only [B, vec2_zero_idx, vec2_one_idx] at hbot
    rw [clampFin_eq_step_of_out hu, bool_xor_self_false] at hbot; exact Bool.false_ne_true hbot
  · by_cases hv : v < 0 ∨ (4 : ℤ) ≤ v
    · intro h1111; have hleft := congrArg WangTile.left h1111
      rw [vertexPotentialMap_apply, hp01, hp00] at hleft
      dsimp only [B, vec2_zero_idx, vec2_one_idx] at hleft
      rw [clampFin_eq_step_of_out hv, bool_xor_self_false] at hleft; exact Bool.false_ne_true hleft
    · let i : Fin 3 := ⟨u.toNat, by omega⟩; let j : Fin 4 := ⟨v.toNat, by omega⟩
      have hu_eq : u = (i.1 : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hv_eq : v = (j.1 : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have htile : vertexPotentialMap B p = gridTileAt b' i j := by
        rw [vertexPotentialMap_apply, hp01, hp10, hp11, hp00]
        ext <;> simp only [B, vec2_zero_idx, vec2_one_idx, hu_eq, hv_eq,
          clampFin_coe_castSucc, clampFin_coe_succ, gridTileAt]
      rw [htile]; exact hb' i j

/-- Every valid `[0, 2] × [0, 3]`-pattern over `evenTilesFinset` has the same outer edge boundary as
a valid `[0, 2] × [0, 3]`-pattern over `sec5CornersThreeEven` avoiding `t1111`. -/
theorem exists_valid_rectR52_pattern_avoiding_t1111
    (π : ↥(rectR52 : Set (Zd 2)) → BicolorTile)
    (hπ : IsValidPattern (wangSubshift (evenTilesFinset : Set BicolorTile)) π) :
    ∃ π' : ↥(rectR52 : Set (Zd 2)) → BicolorTile,
      IsValidPattern (wangSubshift (sec5CornersThreeEven : Set BicolorTile)) π' ∧
      (∀ p : ↥(rectR52 : Set (Zd 2)), π' p ≠ t1111) ∧ SameOuterTileBoundary π π' := by
  rcases hπ with ⟨x, hx, hxπ⟩
  obtain ⟨b_glob, rfl⟩ := exists_vertexPotentialMap_eq_of_mem_evenTiles hx
  let b : Fin 4 → Fin 5 → Bool := fun i j ↦ b_glob (vec2 i.1 j.1)
  have hb_rec (i : Fin 3) (j : Fin 4) :
      vertexPotentialMap b_glob (vec2 i.1 j.1) = gridTileAt b i j := by
    simpa [zero_add, b] using vertexPotentialMap_grid b_glob 0 0 i j
  let b' := correctGrid45 b
  let x' : Zd 2 → BicolorTile := vertexPotentialMap fun p ↦ b' (clampFin 3 (p 0)) (clampFin 4 (p 1))
  have hx' := clampedGrid_mem_sec5CornersThreeEven (gridTileAt_correctGrid45_ne_t1111 b)
  have hx'_R (i : Fin 3) (j : Fin 4) : x' (vec2 i.1 j.1) = gridTileAt b' i j := by
    dsimp only [x']; rw [vertexPotentialMap_apply,
      show vec2 (i.1 : ℤ) (j.1 : ℤ) + vec2 0 1 = vec2 (i.1 : ℤ) ((j.1 : ℤ) + 1) by
        rw [vec2_Add, add_zero],
      show vec2 (i.1 : ℤ) (j.1 : ℤ) + vec2 1 0 = vec2 ((i.1 : ℤ) + 1) (j.1 : ℤ) by
        rw [vec2_Add, add_zero], vec2_Add]
    ext <;> simp only [vec2_zero_idx, vec2_one_idx, clampFin_coe_castSucc, clampFin_coe_succ,
      gridTileAt]
  refine ⟨fun p ↦ x' p.1, ⟨x', hx', fun _ ↦ rfl⟩,
    fun p ↦ (mem_sec5CornersThreeEven_iff.mp (Finset.mem_coe.mp (hx'.1 p.1))).2, ?_⟩
  have hp_coords (p : ↥(rectR52 : Set (Zd 2))) : ∃ (i : Fin 3) (j : Fin 4), p.1 = vec2 i.1 j.1 := by
    obtain ⟨hu, hv⟩ := mem_rectR52_iff.mp (Finset.mem_coe.mp p.2)
    exact ⟨⟨(p.1 0).toNat, by omega⟩, ⟨(p.1 1).toNat, by omega⟩,
      zd2_ext (by simp [Int.toNat_of_nonneg hu.1]) (by simp [Int.toNat_of_nonneg hv.1])⟩
  refine ⟨fun p hp0 ↦ ?_, fun p hp2 ↦ ?_, fun p hp0 ↦ ?_, fun p hp3 ↦ ?_⟩
  · obtain ⟨i, j, hp_eq⟩ := hp_coords p
    obtain rfl : i = 0 := by ext; have := congrFun hp_eq 0; simp at this; omega
    dsimp only; rw [← hxπ p, hp_eq, hb_rec 0 j, hx'_R 0 j, gridTileAt_correctGrid45_outer_left]
  · obtain ⟨i, j, hp_eq⟩ := hp_coords p
    obtain rfl : i = 2 := by ext; have := congrFun hp_eq 0; simp at this; omega
    dsimp only; rw [← hxπ p, hp_eq, hb_rec 2 j, hx'_R 2 j, gridTileAt_correctGrid45_outer_right]
  · obtain ⟨i, j, hp_eq⟩ := hp_coords p
    obtain rfl : j = 0 := by ext; have := congrFun hp_eq 1; simp at this; omega
    dsimp only; rw [← hxπ p, hp_eq, hb_rec i 0, hx'_R i 0, gridTileAt_correctGrid45_outer_bottom]
  · obtain ⟨i, j, hp_eq⟩ := hp_coords p
    obtain rfl : j = 3 := by ext; have := congrFun hp_eq 1; simp at this; omega
    dsimp only; rw [← hxπ p, hp_eq, hb_rec i 3, hx'_R i 3, gridTileAt_correctGrid45_outer_top]
private def IsLocallyValid52 (blk : Fin 4 → Fin 5 → Bool) : Prop :=
  ∀ (i : Fin 3) (j : Fin 4), gridTileAt blk i j ≠ t1111
private instance (blk : Fin 4 → Fin 5 → Bool) : Decidable (IsLocallyValid52 blk) :=
  inferInstanceAs (Decidable (∀ (_ : Fin 3) (_ : Fin 4), _))
private def localRepair45 (blk : Fin 4 → Fin 5 → Bool) : Fin 4 → Fin 5 → Bool :=
  if IsLocallyValid52 blk then blk else correctGrid45 blk
private theorem localRepair45_eq_self {blk : Fin 4 → Fin 5 → Bool} (h : IsLocallyValid52 blk) :
    localRepair45 blk = blk := by simp [localRepair45, h]
private theorem localRepair45_boundary (blk : Fin 4 → Fin 5 → Bool) (i : Fin 4) (j : Fin 5)
    (hb : i = 0 ∨ i = Fin.last 3 ∨ j = 0 ∨ j = Fin.last 4) : localRepair45 blk i j = blk i j := by
  dsimp only [localRepair45]; split_ifs with h <;> [rfl;
    (rcases hb with rfl | rfl | rfl | rfl <;> [rfl; rfl; fin_cases i <;> rfl; fin_cases i <;> rfl])]
private theorem gridTileAt_localRepair45_ne_t1111 (blk : Fin 4 → Fin 5 → Bool)
    (i : Fin 3) (j : Fin 4) : gridTileAt (localRepair45 blk) i j ≠ t1111 := by
  dsimp only [localRepair45]; split_ifs with h <;>
    [exact h i j; exact gridTileAt_correctGrid45_ne_t1111 blk i j]
private def repairBits34 : (Zd 2 → Bool) → Zd 2 → Bool :=
  gridRepairStep 3 4 (by decide) (by decide) localRepair45
private theorem repairBits34_eval (b : Zd 2 → Bool) (m n : ℤ) (i : Fin 4) (j : Fin 5) :
    repairBits34 b (vec2 (3 * m + i.1) (4 * n + j.1)) =
      localRepair45 (fun i' j' ↦ b (vec2 (3 * m + i'.1) (4 * n + j'.1))) i j :=
  gridRepairStep_block_eval (w := 3) (h := 4) (by decide) (by decide) localRepair45_boundary
    b m n i j
private theorem repairBits34_shift34 (g : Zd 2) (b : Zd 2 → Bool) :
    repairBits34 (shift (scaleVec (vec2 3 4) g) b) =
      shift (scaleVec (vec2 3 4) g) (repairBits34 b) :=
  gridRepairStep_shift (w := 3) (h := 4) (by decide) (by decide) localRepair45_boundary g b
private theorem vertexPotentialMap_repairBits34_mem (b : Zd 2 → Bool) :
    vertexPotentialMap (repairBits34 b) ∈
      wangSubshift (sec5CornersThreeEven : Set BicolorTile) := by
  have heven := vertexPotentialMap_mem_evenTiles (repairBits34 b)
  refine ⟨fun p ↦ ?_, heven.2.1, heven.2.2⟩
  rw [Finset.mem_coe, mem_sec5CornersThreeEven_iff]; refine ⟨Finset.mem_coe.mp (heven.1 p), ?_⟩
  obtain ⟨i, j, hp⟩ := eq_vec2_ediv_emod (w := 3) (h := 4) (by decide) (by decide) p
  have hp00 : p = vec2 (3 * (p 0 / 3) + i.castSucc.1) (4 * (p 1 / 4) + j.castSucc.1) := hp
  rw [hp00, vertexPotentialMap_grid,
    show (fun i' j' ↦ repairBits34 b (vec2 (3 * (p 0 / 3) + i'.1) (4 * (p 1 / 4) + j'.1))) =
      localRepair45 (fun i' j' ↦ b (vec2 (3 * (p 0 / 3) + i'.1) (4 * (p 1 / 4) + j'.1))) from
      funext fun i' ↦ funext fun j' ↦ repairBits34_eval b (p 0 / 3) (p 1 / 4) i' j']
  exact gridTileAt_localRepair45_ne_t1111 _ i j
private theorem repairBits34_eq_self_of_mem {b : Zd 2 → Bool}
    (hb : vertexPotentialMap b ∈ wangSubshift (sec5CornersThreeEven : Set BicolorTile)) :
    repairBits34 b = b :=
  gridRepairStep_eq_self _ _ fun m n ↦ localRepair45_eq_self fun i j ↦ by
    have hne := (mem_sec5CornersThreeEven_iff.mp
      (Finset.mem_coe.mp (hb.1 (vec2 (3 * m + i.castSucc.1) (4 * n + j.castSucc.1))))).2
    rwa [vertexPotentialMap_grid] at hne
private theorem ha_vec2_3_4 : ∀ i : Fin 2, 0 < vec2 3 4 i := fun i ↦ by fin_cases i <;> decide

/-- The Wang subshift over `sec5CornersThreeEven` (all even bicolor tiles except `t1111`) belongs
to `L^0_2`. -/
theorem inL0_sec5CornersThreeEven :
    InL0 2 (wangSubshift (sec5CornersThreeEven : Set BicolorTile)) :=
  inL0_of_periodic_factor_fullShift ha_vec2_3_4 (fun b ↦ vertexPotentialMap (repairBits34 b))
    (continuous_vertexPotentialMap.comp (continuous_gridRepairStep 3 4 _ _ localRepair45))
    vertexPotentialMap_repairBits34_mem
    (fun g b ↦ by rw [repairBits34_shift34, vertexPotentialMap_shift])
    (fun x hx ↦ by
      obtain ⟨b, hb⟩ := exists_vertexPotentialMap_eq_of_mem_evenTiles
        (hx.mono fun t ht ↦ Finset.mem_coe.mpr (mem_sec5CornersThreeEven_iff.mp ht).1)
      exact ⟨b, by rw [repairBits34_eq_self_of_mem (hb.symm ▸ hx), hb]⟩)
/-- `wangSubshift (maskToTileset 127)` belongs to `L^0_2`. -/
theorem inL0_maskToTileset_127 : InL0 2 (wangSubshift (maskToTileset 127 : Set BicolorTile)) :=
  sec5CornersThreeEven_eq_maskToTileset_127 ▸ inL0_sec5CornersThreeEven

end Papers.arxiv_2411_08939
