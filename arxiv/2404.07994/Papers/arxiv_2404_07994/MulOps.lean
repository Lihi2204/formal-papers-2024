module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Boczek, Tomasz Józefiak, Marek
   Kaluszka, Andrzej Okolewski, "The Choquet-like operator with respect to an admissible order
   as a tool for aggregating multivalued data", arXiv:2404.07994 (v1),
   https://arxiv.org/abs/2404.07994v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07994.Examples

import Mathlib.Tactic.Linarith

/-!
# Multiplication Operations and Condition `(C1)`

This module formalizes the scalar multiplication axioms from Section 4.1.1 (Definition 4.4 /
`def:4.9`) and Section 4.2.1 (left-distributivity and condition `(C1)`) of Boczek, Józefiak,
Kaluszka, and Okolewski (`arXiv:2404.07994v1`), together with their verification for the concrete
interval-valued (`ivMul`) and vector-valued (`vvMul`) multiplications.

## Main declarations

- `IsMulOp`, `IsOrderCompatMul`, `HasMulCancel`, `IsMulRightDistrib`: Section 4.1.1 and
  Definition 4.4 (`def:4.9`).
- `IsMulLeftDistrib`, `CondC1`: Section 4.2.1 left-distributivity and condition `(C1)`.
- `mul_cancel_sum_two`: cancellation for sums of two `[0, 1]` scalars deduced from `HasMulCancel`,
  `IsMulRightDistrib`, and `IsStrictOrderCompatAdd`.
- Concrete verifications for `ivMul` (with `alphaBetaOrder`) and `vvMul` (with `lexOrderVec`).

## Source correspondence

- `main.tex` (`arXiv:2404.07994v1`):
  - Section 4.1.1 (`sec:Gdis`, `def:4.9`, `tab:2`): `IsMulOp`, `IsOrderCompatMul`,
    `HasMulCancel`, `IsMulRightDistrib`.
  - Section 4.2.1 (`Sec:4.2.1`): `IsMulLeftDistrib`, `CondC1`.
- Source discrepancies: none in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_07994

section AbstractMul

variable {U : Type*}

/-- A multiplication operation `⊙ : ℝ≥0 → K → U` (Section 4.1.1): satisfies `1 ⊙ x = x` for all
`x ∈ K` and `c ⊙ 0_K = 0_K` for all `c ∈ [0, 1]`. -/
def IsMulOp {K : Set U} (zeroK : K) (mul : NNReal → K → U) : Prop :=
  (∀ x : K, mul 1 x = x.1) ∧ ∀ c : unitInterval, mul (unitInterval.toNNReal c) zeroK = zeroK.1

/-- Definitional unfolding of `IsMulOp`. -/
@[simp, grind =]
lemma isMulOp_iff {K : Set U} {zeroK : K} {mul : NNReal → K → U} :
    IsMulOp zeroK mul ↔
      (∀ x : K, mul 1 x = x.1) ∧
        ∀ c : unitInterval, mul (unitInterval.toNNReal c) zeroK = zeroK.1 :=
  Iff.rfl

/-- Compatibility of a partial order `leP` with a multiplication operation `mul`
(Definition 4.4 / `def:4.9`). -/
def IsOrderCompatMul (leP : PartialOrder U) {K : Set U} (mul : NNReal → K → U) : Prop :=
  ∀ (c : unitInterval) (x y : K), leP.le x.1 y.1 →
    leP.le (mul (unitInterval.toNNReal c) x) (mul (unitInterval.toNNReal c) y)

/-- Definitional unfolding of `IsOrderCompatMul`. -/
@[simp, grind =]
lemma isOrderCompatMul_iff {leP : PartialOrder U} {K : Set U} {mul : NNReal → K → U} :
    IsOrderCompatMul leP mul ↔
      ∀ (c : unitInterval) (x y : K), leP.le x.1 y.1 →
        leP.le (mul (unitInterval.toNNReal c) x) (mul (unitInterval.toNNReal c) y) :=
  Iff.rfl

/-- Cancellation law for `mul` at `oneK` over `[0, 1]` (Definition 4.4 / `def:4.9`). -/
def HasMulCancel {K : Set U} (oneK : K) (mul : NNReal → K → U) : Prop :=
  ∀ c₁ c₂ : unitInterval,
    mul (unitInterval.toNNReal c₁) oneK = mul (unitInterval.toNNReal c₂) oneK → c₁ = c₂

/-- Definitional unfolding of `HasMulCancel`. -/
@[simp, grind =]
lemma hasMulCancel_iff {K : Set U} {oneK : K} {mul : NNReal → K → U} :
    HasMulCancel oneK mul ↔
      ∀ c₁ c₂ : unitInterval,
        mul (unitInterval.toNNReal c₁) oneK = mul (unitInterval.toNNReal c₂) oneK → c₁ = c₂ :=
  Iff.rfl

/-- Right-distributivity of `mul` over addition for scalars in `[0, 1]`
(Definition 4.4 / `def:4.9`). -/
def IsMulRightDistrib [AddCommSemigroup U] {K : Set U} (mul : NNReal → K → U) : Prop :=
  ∀ (c₁ c₂ : unitInterval) (x : K),
    mul (unitInterval.toNNReal c₁ + unitInterval.toNNReal c₂) x =
      mul (unitInterval.toNNReal c₁) x + mul (unitInterval.toNNReal c₂) x

/-- Definitional unfolding of `IsMulRightDistrib`. -/
@[simp, grind =]
lemma isMulRightDistrib_iff [AddCommSemigroup U] {K : Set U} {mul : NNReal → K → U} :
    IsMulRightDistrib mul ↔
      ∀ (c₁ c₂ : unitInterval) (x : K),
        mul (unitInterval.toNNReal c₁ + unitInterval.toNNReal c₂) x =
          mul (unitInterval.toNNReal c₁) x + mul (unitInterval.toNNReal c₂) x :=
  Iff.rfl

/-- Left-distributivity of `mul` over addition on `K` (Section 4.2.1). -/
def IsMulLeftDistrib [AddCommSemigroup U] {K : Set U} (mul : NNReal → K → U) : Prop :=
  ∀ (c : unitInterval) (x z : K) (hxz : x.1 + z.1 ∈ K),
    mul (unitInterval.toNNReal c) ⟨x.1 + z.1, hxz⟩ =
      mul (unitInterval.toNNReal c) x + mul (unitInterval.toNNReal c) z

/-- Definitional unfolding of `IsMulLeftDistrib`. -/
@[simp, grind =]
lemma isMulLeftDistrib_iff [AddCommSemigroup U] {K : Set U} {mul : NNReal → K → U} :
    IsMulLeftDistrib mul ↔
      ∀ (c : unitInterval) (x z : K) (hxz : x.1 + z.1 ∈ K),
        mul (unitInterval.toNNReal c) ⟨x.1 + z.1, hxz⟩ =
          mul (unitInterval.toNNReal c) x + mul (unitInterval.toNNReal c) z :=
  Iff.rfl

/-- Condition `(C1)` of Section 4.2.1 relating weighted sums under `leA`. -/
def CondC1 [AddCommSemigroup U] (leA : LinearOrder U) {K : Set U} (mul : NNReal → K → U) : Prop :=
  ∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
    ∀ (u₁ u₂ v₁ v₂ : K),
      leA.le u₁.1 u₂.1 → leA.le v₁.1 v₂.1 →
      u₁.1 + v₂.1 = u₂.1 + v₁.1 → u₁.1 + v₂.1 ∈ K →
      leA.le (mul (unitInterval.toNNReal b₁) u₁ + mul (unitInterval.toNNReal b₂) v₂)
        (mul (unitInterval.toNNReal b₁) u₂ + mul (unitInterval.toNNReal b₂) v₁)

/-- Definitional unfolding of `CondC1`. -/
@[simp, grind =]
lemma condC1_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U}
    {mul : NNReal → K → U} :
    CondC1 leA mul ↔
      ∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
        ∀ (u₁ u₂ v₁ v₂ : K),
          leA.le u₁.1 u₂.1 → leA.le v₁.1 v₂.1 →
          u₁.1 + v₂.1 = u₂.1 + v₁.1 → u₁.1 + v₂.1 ∈ K →
          leA.le (mul (unitInterval.toNNReal b₁) u₁ + mul (unitInterval.toNNReal b₂) v₂)
            (mul (unitInterval.toNNReal b₁) u₂ + mul (unitInterval.toNNReal b₂) v₁) :=
  Iff.rfl

/-- Cancellation on sums of two `[0, 1]` scalars: if `mul` is right-distributive, cancellative on
`[0, 1]`, and `leA` is strictly compatible with addition, then
`(c₁ + c₂) ⊙ oneK = (d₁ + d₂) ⊙ oneK` implies `c₁ + c₂ = d₁ + d₂` in `ℝ`. -/
theorem mul_cancel_sum_two [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U}
    {oneK : K} {mul : NNReal → K → U}
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (hdist : IsMulRightDistrib mul) (hcancel : HasMulCancel oneK mul)
    {c₁ c₂ d₁ d₂ : unitInterval}
    (h : mul (unitInterval.toNNReal c₁ + unitInterval.toNNReal c₂) oneK =
      mul (unitInterval.toNNReal d₁ + unitInterval.toNNReal d₂) oneK) :
    (c₁ : ℝ) + (c₂ : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by
  let u : unitInterval := ⟨((c₁ : ℝ) + (c₂ : ℝ)) / 2, by
    have := c₁.2.1; have := c₁.2.2; have := c₂.2.1; have := c₂.2.2
    exact ⟨by linarith, by linarith⟩⟩
  let v : unitInterval := ⟨((d₁ : ℝ) + (d₂ : ℝ)) / 2, by
    have := d₁.2.1; have := d₁.2.2; have := d₂.2.1; have := d₂.2.2
    exact ⟨by linarith, by linarith⟩⟩
  have hu : unitInterval.toNNReal u + unitInterval.toNNReal u =
      unitInterval.toNNReal c₁ + unitInterval.toNNReal c₂ := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, unitInterval.coe_toNNReal, u]
    ring
  have hv : unitInterval.toNNReal v + unitInterval.toNNReal v =
      unitInterval.toNNReal d₁ + unitInterval.toNNReal d₂ := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, unitInterval.coe_toNNReal, v]
    ring
  have hdouble : mul (unitInterval.toNNReal u) oneK + mul (unitInterval.toNNReal u) oneK =
      mul (unitInterval.toNNReal v) oneK + mul (unitInterval.toNNReal v) oneK := by
    rw [← hdist u u oneK, ← hdist v v oneK, hu, hv, h]
  have hmu : mul (unitInterval.toNNReal u) oneK = mul (unitInterval.toNNReal v) oneK := by
    let _ : LinearOrder U := leA
    have hs := isStrictOrderCompatAdd_iff.mp hstrict
    rcases lt_trichotomy (mul (unitInterval.toNNReal u) oneK)
        (mul (unitInterval.toNNReal v) oneK) with hlt | heq | hgt
    · have h1 := hs (mul (unitInterval.toNNReal u) oneK) hlt
      have h2 := hs (mul (unitInterval.toNNReal v) oneK) hlt
      rw [add_comm (mul (unitInterval.toNNReal u) oneK) (mul (unitInterval.toNNReal v) oneK)] at h2
      exact absurd hdouble (ne_of_lt (lt_trans h1 h2))
    · exact heq
    · have h1 := hs (mul (unitInterval.toNNReal v) oneK) hgt
      have h2 := hs (mul (unitInterval.toNNReal u) oneK) hgt
      rw [add_comm (mul (unitInterval.toNNReal v) oneK) (mul (unitInterval.toNNReal u) oneK)] at h2
      exact absurd hdouble.symm (ne_of_lt (lt_trans h1 h2))
  have huv : u = v := hcancel u v hmu
  have huvR : (u : ℝ) = (v : ℝ) := congrArg Subtype.val huv
  dsimp only [u, v] at huvR
  linarith

end AbstractMul

section ConcreteMul

/-- Interval scalar multiplication `ivMul` is a multiplication operation on `ivUnitK`. -/
theorem isMulOp_ivMul :
    IsMulOp (K := ivUnitK) ⟨ivZero, ivZero_mem_ivUnitK⟩ (fun c x ↦ ivMul c x.1) :=
  ⟨fun x ↦ one_ivMul x.1, fun c ↦ ivMul_ivZero (unitInterval.toNNReal c)⟩

/-- Interval scalar multiplication `ivMul` satisfies cancellation at `ivOne`. -/
theorem hasMulCancel_ivMul :
    HasMulCancel (K := ivUnitK) ⟨ivOne, ivOne_mem_ivUnitK⟩ (fun c x ↦ ivMul c x.1) :=
  fun _ _ h ↦ Subtype.ext (by
    have hnn := ivMul_cancel_one h
    simpa [unitInterval.coe_toNNReal] using congrArg NNReal.toReal hnn)

/-- Interval scalar multiplication `ivMul` is right-distributive over interval addition. -/
theorem isMulRightDistrib_ivMul :
    IsMulRightDistrib (K := ivUnitK) (fun c x ↦ ivMul c x.1) :=
  fun c₁ c₂ x ↦ add_ivMul (unitInterval.toNNReal c₁) (unitInterval.toNNReal c₂) x.1

/-- Interval scalar multiplication `ivMul` is left-distributive over interval addition. -/
theorem isMulLeftDistrib_ivMul :
    IsMulLeftDistrib (K := ivUnitK) (fun c x ↦ ivMul c x.1) :=
  fun c x z _ ↦ ivMul_add (unitInterval.toNNReal c) x.1 z.1

/-- Every `(α, β)`-order is compatible with `ivMul`. -/
theorem isOrderCompatMul_alphaBetaOrder_ivMul (α β : unitInterval) (hαβ : α ≠ β) :
    IsOrderCompatMul (alphaBetaOrder α β hαβ).toPartialOrder (K := ivUnitK)
      (fun c x ↦ ivMul c x.1) :=
  fun c x y hxy ↦ alphaBetaOrder_compat_ivMul α β hαβ (unitInterval.toNNReal c) x.1 y.1 hxy

/-- Condition `(C1)` holds for `alphaBetaOrder` and `ivMul` on `ivUnitK`. -/
theorem condC1_alphaBetaOrder_ivMul (α β : unitInterval) (hαβ : α ≠ β) :
    CondC1 (alphaBetaOrder α β hαβ) (K := ivUnitK) (fun c x ↦ ivMul c x.1) :=
  fun _ _ hb _ _ _ _ hu _ heq _ ↦ alphaBetaOrder_C1 α β hαβ hb hu heq

/-- Vector scalar multiplication `vvMul` is a multiplication operation on `vvUnitK k`. -/
theorem isMulOp_vvMul (k : ℕ) :
    IsMulOp (K := vvUnitK k) ⟨vvZero k, vvZero_mem_vvUnitK k⟩ (fun c x ↦ vvMul c x.1) :=
  ⟨fun x ↦ one_vvMul x.1, fun c ↦ vvMul_vvZero (unitInterval.toNNReal c)⟩

/-- Vector scalar multiplication `vvMul` satisfies cancellation at `vvOne k` when `0 < k`. -/
theorem hasMulCancel_vvMul {k : ℕ} (hk : 0 < k) :
    HasMulCancel (K := vvUnitK k) ⟨vvOne k, vvOne_mem_vvUnitK k⟩ (fun c x ↦ vvMul c x.1) :=
  fun _ _ h ↦ Subtype.ext (by
    have hnn := vvMul_cancel_one hk h
    simpa [unitInterval.coe_toNNReal] using congrArg NNReal.toReal hnn)

/-- Vector scalar multiplication `vvMul` is right-distributive over vector addition. -/
theorem isMulRightDistrib_vvMul (k : ℕ) :
    IsMulRightDistrib (K := vvUnitK k) (fun c x ↦ vvMul c x.1) :=
  fun c₁ c₂ x ↦ add_vvMul (unitInterval.toNNReal c₁) (unitInterval.toNNReal c₂) x.1

/-- Vector scalar multiplication `vvMul` is left-distributive over vector addition. -/
theorem isMulLeftDistrib_vvMul (k : ℕ) :
    IsMulLeftDistrib (K := vvUnitK k) (fun c x ↦ vvMul c x.1) :=
  fun c x z _ ↦ vvMul_add (unitInterval.toNNReal c) x.1 z.1

/-- The lexicographic vector order `lexOrderVec k` is compatible with `vvMul`. -/
theorem isOrderCompatMul_lexOrderVec_vvMul (k : ℕ) :
    IsOrderCompatMul (lexOrderVec k).toPartialOrder (K := vvUnitK k) (fun c x ↦ vvMul c x.1) :=
  fun c x y hxy ↦ lexOrderVec_compat_vvMul k (unitInterval.toNNReal c) x.1 y.1 hxy

end ConcreteMul

end Papers.arxiv_2404_07994
