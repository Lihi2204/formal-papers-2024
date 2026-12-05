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

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Basic.NNReal.Basic
public import Papers.arxiv_2404_07994.Defs

import Mathlib.Order.PiLex
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Settings: Real, Interval-Valued, and Vector-Valued Orders and Operations

Formalizes the three concrete universal sets, bounded subsets, orders, additions, and scalar
multiplications from Boczek, Józefiak, Kaluszka, and Okolewski (`arXiv:2404.07994v1`):

1. **Real (`ℝ≥0`)**: `realUnitK`, cancellation, strict addition-compatibility, order interval.
2. **Interval (`NonemptyInterval ℝ≥0`)**: `intervalPartialOrder`, `ivUnitK`, `ivZero`, `ivOne`,
   `ivMul`, `kAlpha`, `alphaBetaOrder`, compatibility with addition/`ivMul`, and `(C1)`.
3. **Vector (`Fin k → ℝ≥0`)**: `vvUnitK`, `vvZero`, `vvOne`, `vvMul`, and `lexOrderVec` with
   admissibility and compatibility with addition and `vvMul`.

## Source correspondence (`main.tex`, `arXiv:2404.07994v1`)

- Section 2.1 (`ex:1`, `(α, β)`-order), Section 2.2 (`tab:1`), Section 4.1.2 (`tab:2`,
  `rem:4.7a`), and Section 4.2.1 (`(C1)`).
- Source discrepancies: none in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_07994

section RealSetting

/-- The bounded unit subset `[0, 1]` inside `ℝ≥0`. -/
def realUnitK : Set NNReal := Set.Icc 0 1

/-- Definitional equality for `realUnitK`. -/
lemma realUnitK_def : realUnitK = Set.Icc (0 : NNReal) 1 := by rfl

/-- Membership characterization for `realUnitK`. -/
@[simp, grind =] lemma mem_realUnitK_iff {x : NNReal} : x ∈ realUnitK ↔ x ≤ 1 := by
  simp [realUnitK_def]

/-- `realUnitK` is bounded in `ℝ≥0` with least element `0` and greatest element `1`. -/
theorem isBoundedSubset_realUnitK :
    IsBoundedSubset (inferInstance : PartialOrder NNReal) realUnitK 0 1 :=
  isBoundedSubset_iff.mpr ⟨by simp, by simp, fun _ hx ↦ ⟨zero_le, mem_realUnitK_iff.mp hx⟩⟩

/-- Standard addition on `ℝ≥0` satisfies the cancellation law. -/
theorem real_add_cancel : HasAddCancel NNReal :=
  hasAddCancel_iff.mpr fun _ _ _ h ↦ add_right_cancel h

/-- The strict order `<` on `ℝ≥0` is compatible with addition. -/
theorem real_isStrictOrderCompatAdd :
    IsStrictOrderCompatAdd (inferInstance : LinearOrder NNReal).toPartialOrder :=
  isStrictOrderCompatAdd_iff.mpr fun _ _ v h ↦ add_lt_add_left h v

/-- `realUnitK` coincides with the order interval `[0, 1]` in `ℝ≥0`. -/
theorem real_orderInterval :
    ∀ u : NNReal, (inferInstance : LinearOrder NNReal).le 0 u →
      (inferInstance : LinearOrder NNReal).le u 1 → u ∈ realUnitK :=
  fun _ h0 h1 ↦ ⟨h0, h1⟩

end RealSetting

section IntervalSetting

/-- Componentwise interval partial order `x ≤_Int z ↔ x.fst ≤ z.fst ∧ x.snd ≤ z.snd`. -/
@[instance_reducible]
def intervalPartialOrder : PartialOrder (NonemptyInterval NNReal) where
  le x z := x.fst ≤ z.fst ∧ x.snd ≤ z.snd
  lt x z := (x.fst ≤ z.fst ∧ x.snd ≤ z.snd) ∧ ¬ (z.fst ≤ x.fst ∧ z.snd ≤ x.snd)
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  le_antisymm _ _ h₁ h₂ :=
    NonemptyInterval.toProd_injective (Prod.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2))
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Endpoint characterization of `intervalPartialOrder.le`. -/
@[simp] lemma intervalPartialOrder_le_iff {x z : NonemptyInterval NNReal} :
    intervalPartialOrder.le x z ↔ x.fst ≤ z.fst ∧ x.snd ≤ z.snd := by rfl

/-- Endpoint characterization of `intervalPartialOrder.lt`. -/
@[simp] lemma intervalPartialOrder_lt_iff {x z : NonemptyInterval NNReal} :
    intervalPartialOrder.lt x z ↔
      (x.fst ≤ z.fst ∧ x.snd ≤ z.snd) ∧ (x.fst < z.fst ∨ x.snd < z.snd) := by
  rw [intervalPartialOrder.lt_iff_le_not_ge, intervalPartialOrder_le_iff,
    intervalPartialOrder_le_iff]
  exact ⟨fun ⟨hle, hn⟩ ↦ ⟨hle, by by_contra h; push Not at h; exact hn h⟩,
    fun ⟨hle, hl⟩ ↦ ⟨hle, fun ⟨h1, h2⟩ ↦ hl.elim (not_lt_of_ge h1) (not_lt_of_ge h2)⟩⟩

/-- The bounded subset `Int_{[0, 1]}` of closed subintervals of `[0, 1]`. -/
def ivUnitK : Set (NonemptyInterval NNReal) := {x | x.snd ≤ 1}

/-- Definitional equality for `ivUnitK`. -/
lemma ivUnitK_def : ivUnitK = {x : NonemptyInterval NNReal | x.snd ≤ 1} := by rfl

/-- Membership characterization for `ivUnitK`. -/
@[simp, grind =] lemma mem_ivUnitK_iff {x : NonemptyInterval NNReal} :
    x ∈ ivUnitK ↔ x.snd ≤ 1 := by rfl

/-- The lower endpoint of an interval in `ivUnitK` is at most `1`. -/
lemma ivUnitK_fst_le_one {x : NonemptyInterval NNReal} (hx : x ∈ ivUnitK) : x.fst ≤ 1 :=
  le_trans x.fst_le_snd (mem_ivUnitK_iff.mp hx)

/-- The least interval `[0, 0]` of `ivUnitK`. -/
def ivZero : NonemptyInterval NNReal := NonemptyInterval.pure 0

/-- Definitional equality for `ivZero`. -/
lemma ivZero_def : ivZero = NonemptyInterval.pure 0 := by rfl

/-- Lower endpoint of `ivZero`. -/
@[simp, grind =] lemma ivZero_fst : ivZero.fst = 0 := by rfl

/-- Upper endpoint of `ivZero`. -/
@[simp, grind =] lemma ivZero_snd : ivZero.snd = 0 := by rfl

/-- Left additive identity law for `ivZero`. -/
@[simp] lemma ivZero_add (x : NonemptyInterval NNReal) : ivZero + x = x :=
  NonemptyInterval.toProd_injective (Prod.ext (zero_add x.fst) (zero_add x.snd))

/-- Right additive identity law for `ivZero`. -/
@[simp] lemma add_ivZero (x : NonemptyInterval NNReal) : x + ivZero = x :=
  NonemptyInterval.toProd_injective (Prod.ext (add_zero x.fst) (add_zero x.snd))

/-- The greatest interval `[1, 1]` of `ivUnitK`. -/
def ivOne : NonemptyInterval NNReal := NonemptyInterval.pure 1

/-- Definitional equality for `ivOne`. -/
lemma ivOne_def : ivOne = NonemptyInterval.pure 1 := by rfl

/-- Lower endpoint of `ivOne`. -/
@[simp, grind =] lemma ivOne_fst : ivOne.fst = 1 := by rfl

/-- Upper endpoint of `ivOne`. -/
@[simp, grind =] lemma ivOne_snd : ivOne.snd = 1 := by rfl

/-- `ivZero` belongs to `ivUnitK`. -/
lemma ivZero_mem_ivUnitK : ivZero ∈ ivUnitK := by simp

/-- `ivOne` belongs to `ivUnitK`. -/
lemma ivOne_mem_ivUnitK : ivOne ∈ ivUnitK := by simp

/-- `ivUnitK` is bounded w.r.t. `intervalPartialOrder` with endpoints `ivZero` and `ivOne`. -/
theorem isBoundedSubset_ivUnitK :
    IsBoundedSubset intervalPartialOrder ivUnitK ivZero ivOne :=
  isBoundedSubset_iff.mpr ⟨ivZero_mem_ivUnitK, ivOne_mem_ivUnitK, fun _ hx ↦
    ⟨⟨zero_le, zero_le⟩, ⟨ivUnitK_fst_le_one hx, mem_ivUnitK_iff.mp hx⟩⟩⟩

/-- Strict separation `ivZero <_Int ivOne`. -/
theorem intervalPartialOrder_lt_ivZero_ivOne : intervalPartialOrder.lt ivZero ivOne := by simp

/-- Interval addition on `NonemptyInterval ℝ≥0` satisfies the cancellation law. -/
theorem iv_add_cancel : HasAddCancel (NonemptyInterval NNReal) :=
  hasAddCancel_iff.mpr fun _ _ _ h ↦ NonemptyInterval.toProd_injective
    (Prod.ext (add_right_cancel (congrArg (·.fst) h)) (add_right_cancel (congrArg (·.snd) h)))

/-- `intervalPartialOrder` is compatible with componentwise interval addition. -/
theorem intervalPartialOrder_isOrderCompatAdd : IsOrderCompatAdd intervalPartialOrder :=
  isOrderCompatAdd_iff.mpr fun _ _ v h ↦ ⟨add_le_add_left h.1 v.fst, add_le_add_left h.2 v.snd⟩

/-- Upper endpoint of `finSum` on `NonemptyInterval ℝ≥0`. -/
lemma finSum_iv_snd {n : ℕ} (hn : 0 < n) (f : Fin n → NonemptyInterval NNReal) :
    (finSum hn f).snd = ∑ i : Fin n, (f i).snd := by
  rw [finSum_eq_sum]
  exact map_sum (⟨⟨fun x : NonemptyInterval NNReal ↦ x.snd, rfl⟩, fun _ _ ↦ rfl⟩ :
    NonemptyInterval NNReal →+ NNReal) f Finset.univ

/-- Nonnegative scalar multiplication `c ⊙_iv [z^l, z^u] = [c z^l, c z^u]`. -/
def ivMul (c : NNReal) (x : NonemptyInterval NNReal) : NonemptyInterval NNReal :=
  NonemptyInterval.pure c * x

/-- Definitional equality for `ivMul`. -/
lemma ivMul_def (c : NNReal) (x : NonemptyInterval NNReal) :
    ivMul c x = NonemptyInterval.pure c * x := by rfl

/-- Lower endpoint of `ivMul c x`. -/
@[simp, grind =] lemma ivMul_fst (c : NNReal) (x : NonemptyInterval NNReal) :
    (ivMul c x).fst = c * x.fst := by rfl

/-- Upper endpoint of `ivMul c x`. -/
@[simp, grind =] lemma ivMul_snd (c : NNReal) (x : NonemptyInterval NNReal) :
    (ivMul c x).snd = c * x.snd := by rfl

/-- Multiplication by `1` acts as the identity on intervals. -/
@[simp] lemma one_ivMul (x : NonemptyInterval NNReal) : ivMul 1 x = x :=
  NonemptyInterval.toProd_injective (Prod.ext (one_mul x.fst) (one_mul x.snd))

/-- Multiplication by `0` annihilates every interval to `ivZero`. -/
@[simp] lemma zero_ivMul (x : NonemptyInterval NNReal) : ivMul 0 x = ivZero :=
  NonemptyInterval.toProd_injective (Prod.ext (zero_mul x.fst) (zero_mul x.snd))

/-- Multiplication of `ivZero` by any scalar yields `ivZero`. -/
@[simp] lemma ivMul_ivZero (c : NNReal) : ivMul c ivZero = ivZero :=
  NonemptyInterval.toProd_injective (Prod.ext (mul_zero c) (mul_zero c))

/-- Right-distributivity of `ivMul` over interval addition. -/
lemma add_ivMul (c₁ c₂ : NNReal) (x : NonemptyInterval NNReal) :
    ivMul (c₁ + c₂) x = ivMul c₁ x + ivMul c₂ x :=
  NonemptyInterval.toProd_injective (Prod.ext (add_mul c₁ c₂ x.fst) (add_mul c₁ c₂ x.snd))

/-- Left-distributivity of `ivMul` over interval addition. -/
lemma ivMul_add (c : NNReal) (x y : NonemptyInterval NNReal) :
    ivMul c (x + y) = ivMul c x + ivMul c y :=
  NonemptyInterval.toProd_injective (Prod.ext (mul_add c x.fst y.fst) (mul_add c x.snd y.snd))

/-- Cancellation law for `ivMul` on `ivOne`. -/
lemma ivMul_cancel_one {c₁ c₂ : NNReal} (h : ivMul c₁ ivOne = ivMul c₂ ivOne) : c₁ = c₂ := by
  simpa using congrArg (·.fst) h

/-- Scaling an interval in `ivUnitK` by `c ≤ 1` stays in `ivUnitK`. -/
lemma ivMul_mem_ivUnitK {c : NNReal} {x : NonemptyInterval NNReal} (hc : c ≤ 1)
    (hx : x ∈ ivUnitK) : ivMul c x ∈ ivUnitK :=
  mem_ivUnitK_iff.mpr <| by
    rw [ivMul_snd]; exact (mul_le_mul' hc (mem_ivUnitK_iff.mp hx)).trans (le_of_eq (one_mul 1))

/-- Any convex combination of intervals in `ivUnitK` stays in `ivUnitK`. -/
theorem iv_convex_comb_mem_ivUnitK {n : ℕ} (hn : 0 < n) {w : Fin n → NNReal}
    {x : Fin n → NonemptyInterval NNReal} (hw : ∑ i : Fin n, w i = 1)
    (hx : ∀ i, x i ∈ ivUnitK) : finSum hn (fun i ↦ ivMul (w i) (x i)) ∈ ivUnitK := by
  rw [mem_ivUnitK_iff, finSum_iv_snd]
  calc ∑ i : Fin n, (ivMul (w i) (x i)).snd
      ≤ ∑ i : Fin n, w i * 1 :=
        Finset.sum_le_sum fun i _ ↦ by rw [ivMul_snd]; gcongr; exact mem_ivUnitK_iff.mp (hx i)
    _ = 1 := by simpa using hw

/-- Convex combination functional `K_α([x^l, x^u]) = (1 - α) x^l + α x^u` for `α ∈ [0, 1]`. -/
def kAlpha (α : unitInterval) (x : NonemptyInterval NNReal) : ℝ :=
  (1 - (α : ℝ)) * (x.fst : ℝ) + (α : ℝ) * (x.snd : ℝ)

/-- Evaluation formula for `kAlpha`. -/
@[simp, grind =] lemma kAlpha_apply (α : unitInterval) (x : NonemptyInterval NNReal) :
    kAlpha α x = (1 - (α : ℝ)) * (x.fst : ℝ) + (α : ℝ) * (x.snd : ℝ) := by rfl

/-- Additivity of `kAlpha` with respect to interval addition. -/
lemma kAlpha_add (α : unitInterval) (x y : NonemptyInterval NNReal) :
    kAlpha α (x + y) = kAlpha α x + kAlpha α y := by
  simp only [kAlpha_apply, NonemptyInterval.fst_add, NonemptyInterval.snd_add, NNReal.coe_add]
  ring

/-- Positive homogeneity of `kAlpha` with respect to `ivMul`. -/
lemma kAlpha_ivMul (α : unitInterval) (c : NNReal) (x : NonemptyInterval NNReal) :
    kAlpha α (ivMul c x) = (c : ℝ) * kAlpha α x := by
  simp only [kAlpha_apply, ivMul_fst, ivMul_snd, NNReal.coe_mul]; ring

/-- Evaluation of `kAlpha` on a degenerate interval `[a, a]`. -/
lemma kAlpha_pure (α : unitInterval) (a : NNReal) :
    kAlpha α (NonemptyInterval.pure a) = (a : ℝ) := by
  rw [kAlpha_apply]; change (1 - (α : ℝ)) * (a : ℝ) + (α : ℝ) * (a : ℝ) = (a : ℝ); ring

/-- For `x ∈ ivUnitK`, the value `kAlpha α x` lies in `unitInterval`. -/
lemma kAlpha_mem_unitInterval (α : unitInterval) {x : NonemptyInterval NNReal}
    (hx : x ∈ ivUnitK) : kAlpha α x ∈ unitInterval := by
  have := α.2.1; have := α.2.2; have := x.fst.coe_nonneg; have := x.snd.coe_nonneg
  have : (x.fst : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (ivUnitK_fst_le_one hx)
  have : (x.snd : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (mem_ivUnitK_iff.mp hx)
  rw [kAlpha_apply]; exact ⟨by nlinarith, by nlinarith⟩

/-- `kAlpha α` is monotone with respect to `intervalPartialOrder`. -/
lemma kAlpha_mono_of_intervalPartialOrder (α : unitInterval) {x z : NonemptyInterval NNReal}
    (h : intervalPartialOrder.le x z) : kAlpha α x ≤ kAlpha α z := by
  have := α.2.1; have := α.2.2
  have : (x.fst : ℝ) ≤ (z.fst : ℝ) := NNReal.coe_le_coe.mpr h.1
  have : (x.snd : ℝ) ≤ (z.snd : ℝ) := NNReal.coe_le_coe.mpr h.2
  rw [kAlpha_apply, kAlpha_apply]; nlinarith

/-- Two intervals with identical `K_α` and `K_β` values for distinct `α ≠ β` are equal. -/
lemma eq_of_kAlpha_eq_of_ne {α β : unitInterval} (hαβ : α ≠ β) {x z : NonemptyInterval NNReal}
    (hα : kAlpha α x = kAlpha α z) (hβ : kAlpha β x = kAlpha β z) : x = z := by
  have hne : (α : ℝ) - (β : ℝ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hαβ)
  rw [kAlpha_apply, kAlpha_apply] at hα hβ
  have hdiff : ((α : ℝ) - (β : ℝ)) * (((x.snd : ℝ) - (z.snd : ℝ)) -
      ((x.fst : ℝ) - (z.fst : ℝ))) = 0 := by nlinarith
  have heq : (x.snd : ℝ) - (z.snd : ℝ) = (x.fst : ℝ) - (z.fst : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
  have hx2 : (x.snd : ℝ) = (z.snd : ℝ) + ((x.fst : ℝ) - (z.fst : ℝ)) := by linarith
  rw [hx2] at hα
  have hfst : (x.fst : ℝ) = (z.fst : ℝ) := by ring_nf at hα; linarith
  exact NonemptyInterval.toProd_injective
    (Prod.ext (NNReal.coe_injective hfst) (NNReal.coe_injective (by linarith)))

/-- The `(α, β)`-order `≤_(α, β)` on `NonemptyInterval ℝ≥0` for distinct `α, β ∈ [0, 1]`. -/
@[instance_reducible]
noncomputable def alphaBetaOrder (α β : unitInterval) (hαβ : α ≠ β) :
    LinearOrder (NonemptyInterval NNReal) :=
  let le : NonemptyInterval NNReal → NonemptyInterval NNReal → Prop :=
    fun x z ↦ kAlpha α x < kAlpha α z ∨ (kAlpha α x = kAlpha α z ∧ kAlpha β x ≤ kAlpha β z)
  let lt : NonemptyInterval NNReal → NonemptyInterval NNReal → Prop :=
    fun x z ↦ kAlpha α x < kAlpha α z ∨ (kAlpha α x = kAlpha α z ∧ kAlpha β x < kAlpha β z)
  let decLE : DecidableRel le := Classical.decRel le
  { le := le, lt := lt
    min := fun a b ↦ @ite _ (le a b) (decLE a b) a b
    max := fun a b ↦ @ite _ (le a b) (decLE a b) b a
    min_def := fun _ _ ↦ rfl, max_def := fun _ _ ↦ rfl, toDecidableLE := decLE
    le_refl := fun _ ↦ Or.inr ⟨rfl, le_rfl⟩
    le_trans := fun _ _ _ h₁ h₂ ↦ by
      rcases h₁ with h1 | ⟨h1e, h1b⟩ <;> rcases h₂ with h2 | ⟨h2e, h2b⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (h2e ▸ h1)
      · exact Or.inl (h1e.symm ▸ h2)
      · exact Or.inr ⟨h1e.trans h2e, le_trans h1b h2b⟩
    le_antisymm := fun _ _ h₁ h₂ ↦ by
      rcases h₁ with h1 | ⟨h1e, h1b⟩ <;> rcases h₂ with h2 | ⟨h2e, h2b⟩
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact absurd h1 (by linarith)
      · exact absurd h2 (by linarith)
      · exact eq_of_kAlpha_eq_of_ne hαβ h1e (le_antisymm h1b h2b)
    lt_iff_le_not_ge := fun _ _ ↦
      ⟨fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, by rintro (h' | ⟨he', _⟩) <;> linarith⟩)
          (fun ⟨he, hb⟩ ↦ ⟨Or.inr ⟨he, hb.le⟩, by rintro (h' | ⟨_, hb'⟩) <;> linarith⟩),
       fun ⟨h, hn⟩ ↦ h.elim Or.inl fun ⟨he, hb⟩ ↦
         Or.inr ⟨he, lt_of_le_of_ne hb fun heq ↦ hn (Or.inr ⟨he.symm, le_of_eq heq.symm⟩)⟩⟩
    le_total := fun x z ↦
      (lt_trichotomy (kAlpha α x) (kAlpha α z)).elim (fun h ↦ Or.inl (Or.inl h)) fun h ↦
        h.elim (fun he ↦ (le_total (kAlpha β x) (kAlpha β z)).imp (fun hb ↦ Or.inr ⟨he, hb⟩)
          (fun hb ↦ Or.inr ⟨he.symm, hb⟩)) (fun hgt ↦ Or.inr (Or.inl hgt)) }

/-- Characterization of `≤` in `alphaBetaOrder`. -/
@[simp] lemma alphaBetaOrder_le_iff {α β : unitInterval} (hαβ : α ≠ β)
    {x z : NonemptyInterval NNReal} :
    (alphaBetaOrder α β hαβ).le x z ↔
      kAlpha α x < kAlpha α z ∨ (kAlpha α x = kAlpha α z ∧ kAlpha β x ≤ kAlpha β z) := by rfl

/-- Characterization of `<` in `alphaBetaOrder`. -/
@[simp] lemma alphaBetaOrder_lt_iff {α β : unitInterval} (hαβ : α ≠ β)
    {x z : NonemptyInterval NNReal} :
    (alphaBetaOrder α β hαβ).lt x z ↔
      kAlpha α x < kAlpha α z ∨ (kAlpha α x = kAlpha α z ∧ kAlpha β x < kAlpha β z) := by rfl

/-- Every `(α, β)`-order is admissible with respect to `intervalPartialOrder`. -/
theorem isAdmissibleOrder_alphaBetaOrder (α β : unitInterval) (hαβ : α ≠ β) :
    IsAdmissibleOrder intervalPartialOrder (alphaBetaOrder α β hαβ) :=
  isAdmissibleOrder_iff.mpr fun _ _ h ↦ (alphaBetaOrder_le_iff hαβ).mpr <|
    (lt_or_eq_of_le (kAlpha_mono_of_intervalPartialOrder α h)).imp_right
      fun heq ↦ ⟨heq, kAlpha_mono_of_intervalPartialOrder β h⟩

/-- The strict `(α, β)`-order is compatible with interval addition. -/
theorem isStrictOrderCompatAdd_alphaBetaOrder (α β : unitInterval) (hαβ : α ≠ β) :
    IsStrictOrderCompatAdd (alphaBetaOrder α β hαβ).toPartialOrder :=
  isStrictOrderCompatAdd_iff.mpr fun _ _ _ hlt ↦ by
    rw [alphaBetaOrder_lt_iff] at hlt ⊢; rw [kAlpha_add, kAlpha_add, kAlpha_add, kAlpha_add]
    exact hlt.imp (fun h ↦ by linarith) fun ⟨he, hb⟩ ↦ ⟨by linarith, by linarith⟩

/-- The `(α, β)`-order is compatible with nonnegative scalar multiplication `ivMul`. -/
theorem alphaBetaOrder_compat_ivMul (α β : unitInterval) (hαβ : α ≠ β) :
    ∀ (c : NNReal) (x y : NonemptyInterval NNReal),
      (alphaBetaOrder α β hαβ).le x y → (alphaBetaOrder α β hαβ).le (ivMul c x) (ivMul c y) := by
  intro c x y hxy
  rcases eq_or_lt_of_le (zero_le : 0 ≤ c) with rfl | hc
  · rw [zero_ivMul, zero_ivMul]; exact (alphaBetaOrder α β hαβ).le_refl _
  · have hcR : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
    rw [alphaBetaOrder_le_iff] at hxy ⊢
    rw [kAlpha_ivMul, kAlpha_ivMul, kAlpha_ivMul, kAlpha_ivMul]
    exact hxy.imp (fun h ↦ mul_lt_mul_of_pos_left h hcR)
      fun ⟨he, hb⟩ ↦ ⟨by rw [he], mul_le_mul_of_nonneg_left hb hcR.le⟩

/-- Condition `(C1)` for the `(α, β)`-order on `NonemptyInterval ℝ≥0` with weights `b₂ ≤ b₁` in
`unitInterval` (`v₁ ≤ v₂` follows automatically from `u₁ ≤ u₂` and `u₁ + v₂ = u₂ + v₁`). -/
theorem alphaBetaOrder_C1 (α β : unitInterval) (hαβ : α ≠ β) {b₁ b₂ : unitInterval}
    (hb : b₂ ≤ b₁) {u₁ u₂ v₁ v₂ : NonemptyInterval NNReal}
    (hu : (alphaBetaOrder α β hαβ).le u₁ u₂) (heq : u₁ + v₂ = u₂ + v₁) :
    (alphaBetaOrder α β hαβ).le
      (ivMul (unitInterval.toNNReal b₁) u₁ + ivMul (unitInterval.toNNReal b₂) v₂)
      (ivMul (unitInterval.toNNReal b₁) u₂ + ivMul (unitInterval.toNNReal b₂) v₁) := by
  have hbc : unitInterval.toNNReal b₂ ≤ unitInterval.toNNReal b₁ :=
    NNReal.coe_le_coe.mp (Subtype.coe_le_coe.mpr hb)
  rcases eq_or_lt_of_le hbc with hbeq | hlt
  · rw [← hbeq, ← ivMul_add, ← ivMul_add, heq]; exact (alphaBetaOrder α β hαβ).le_refl _
  · have hcR : 0 < (b₁ : ℝ) - (b₂ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
    have hsum : ∀ γ : unitInterval,
        kAlpha γ (ivMul (unitInterval.toNNReal b₁) u₂ + ivMul (unitInterval.toNNReal b₂) v₁) -
        kAlpha γ (ivMul (unitInterval.toNNReal b₁) u₁ + ivMul (unitInterval.toNNReal b₂) v₂) =
          ((b₁ : ℝ) - (b₂ : ℝ)) * (kAlpha γ u₂ - kAlpha γ u₁) := fun γ ↦ by
      have hγ : kAlpha γ u₁ + kAlpha γ v₂ = kAlpha γ u₂ + kAlpha γ v₁ := by
        rw [← kAlpha_add, ← kAlpha_add, heq]
      rw [kAlpha_add, kAlpha_add, kAlpha_ivMul, kAlpha_ivMul, kAlpha_ivMul, kAlpha_ivMul,
        unitInterval.coe_toNNReal, unitInterval.coe_toNNReal]
      have hv1 : kAlpha γ v₁ = kAlpha γ u₁ + kAlpha γ v₂ - kAlpha γ u₂ := by linarith
      rw [hv1]; ring
    have := hsum α; have := hsum β
    rw [alphaBetaOrder_le_iff] at hu ⊢
    exact hu.elim (fun _ ↦ Or.inl (by nlinarith)) fun ⟨_, _⟩ ↦ Or.inr ⟨by nlinarith, by nlinarith⟩

end IntervalSetting

section VectorSetting

/-- The unit cube `[0, 1]^k` inside `Fin k → ℝ≥0`. -/
def vvUnitK (k : ℕ) : Set (Fin k → NNReal) := {x | ∀ i, x i ≤ 1}

/-- Definitional equality for `vvUnitK`. -/
lemma vvUnitK_def (k : ℕ) : vvUnitK k = {x : Fin k → NNReal | ∀ i, x i ≤ 1} := by rfl

/-- Membership characterization for `vvUnitK`. -/
@[simp, grind =] lemma mem_vvUnitK_iff {k : ℕ} {x : Fin k → NNReal} :
    x ∈ vvUnitK k ↔ ∀ i, x i ≤ 1 := by rfl

/-- The least vector `(0, ..., 0)` of `vvUnitK k`. -/
def vvZero (k : ℕ) : Fin k → NNReal := fun _ ↦ 0

/-- Definitional equality for `vvZero`. -/
lemma vvZero_def (k : ℕ) : vvZero k = fun _ ↦ 0 := by rfl

/-- Coordinate evaluation of `vvZero`. -/
@[simp, grind =] lemma vvZero_apply (k : ℕ) (i : Fin k) : vvZero k i = 0 := by rfl

/-- Left additive identity law for `vvZero`. -/
@[simp] lemma vvZero_add (k : ℕ) (x : Fin k → NNReal) : vvZero k + x = x := by ext i; simp

/-- Right additive identity law for `vvZero`. -/
@[simp] lemma add_vvZero (k : ℕ) (x : Fin k → NNReal) : x + vvZero k = x := by ext i; simp

/-- The greatest vector `(1, ..., 1)` of `vvUnitK k`. -/
def vvOne (k : ℕ) : Fin k → NNReal := fun _ ↦ 1

/-- Definitional equality for `vvOne`. -/
lemma vvOne_def (k : ℕ) : vvOne k = fun _ ↦ 1 := by rfl

/-- Coordinate evaluation of `vvOne`. -/
@[simp, grind =] lemma vvOne_apply (k : ℕ) (i : Fin k) : vvOne k i = 1 := by rfl

/-- `vvZero k` belongs to `vvUnitK k`. -/
lemma vvZero_mem_vvUnitK (k : ℕ) : vvZero k ∈ vvUnitK k := by simp

/-- `vvOne k` belongs to `vvUnitK k`. -/
lemma vvOne_mem_vvUnitK (k : ℕ) : vvOne k ∈ vvUnitK k := by simp

/-- `vvUnitK k` is bounded w.r.t. the componentwise order with endpoints `vvZero k`, `vvOne k`. -/
theorem isBoundedSubset_vvUnitK (k : ℕ) :
    IsBoundedSubset (inferInstance : PartialOrder (Fin k → NNReal))
      (vvUnitK k) (vvZero k) (vvOne k) :=
  isBoundedSubset_iff.mpr ⟨vvZero_mem_vvUnitK k, vvOne_mem_vvUnitK k, fun _ hx ↦
    ⟨fun _ ↦ zero_le, mem_vvUnitK_iff.mp hx⟩⟩

/-- Strict separation `vvZero k < vvOne k` in the componentwise order when `0 < k`. -/
theorem vv_lt_zero_one {k : ℕ} (hk : 0 < k) :
    (inferInstance : PartialOrder (Fin k → NNReal)).lt (vvZero k) (vvOne k) :=
  Pi.lt_def.mpr ⟨fun _ ↦ zero_le_one, ⟨⟨0, hk⟩, zero_lt_one⟩⟩

/-- Componentwise addition on `Fin k → ℝ≥0` satisfies the cancellation law. -/
theorem vv_add_cancel (k : ℕ) : HasAddCancel (Fin k → NNReal) :=
  hasAddCancel_iff.mpr fun _ _ _ h ↦ funext fun i ↦ add_right_cancel (congrFun h i)

/-- The componentwise partial order on `Fin k → ℝ≥0` is compatible with vector addition. -/
theorem vv_isOrderCompatAdd (k : ℕ) :
    IsOrderCompatAdd (inferInstance : PartialOrder (Fin k → NNReal)) :=
  isOrderCompatAdd_iff.mpr fun _ _ v h i ↦ add_le_add_left (h i) (v i)

/-- Nonnegative scalar multiplication `c ⊙_vv (z₁, ..., z_k) = (c z₁, ..., c z_k)`. -/
def vvMul {k : ℕ} (c : NNReal) (x : Fin k → NNReal) : Fin k → NNReal := fun i ↦ c * x i

/-- Definitional equality for `vvMul`. -/
lemma vvMul_def {k : ℕ} (c : NNReal) (x : Fin k → NNReal) : vvMul c x = fun i ↦ c * x i := by rfl

/-- Coordinate evaluation of `vvMul c x`. -/
@[simp, grind =] lemma vvMul_apply {k : ℕ} (c : NNReal) (x : Fin k → NNReal) (i : Fin k) :
    vvMul c x i = c * x i := by rfl

/-- Multiplication by `1` acts as the identity on vectors. -/
@[simp] lemma one_vvMul {k : ℕ} (x : Fin k → NNReal) : vvMul 1 x = x := by ext i; simp

/-- Multiplication by `0` annihilates every vector to `vvZero k`. -/
@[simp] lemma zero_vvMul {k : ℕ} (x : Fin k → NNReal) : vvMul 0 x = vvZero k := by ext i; simp

/-- Multiplication of `vvZero k` by any scalar yields `vvZero k`. -/
@[simp] lemma vvMul_vvZero {k : ℕ} (c : NNReal) : vvMul c (vvZero k) = vvZero k := by ext i; simp

/-- Right-distributivity of `vvMul` over vector addition. -/
lemma add_vvMul {k : ℕ} (c₁ c₂ : NNReal) (x : Fin k → NNReal) :
    vvMul (c₁ + c₂) x = vvMul c₁ x + vvMul c₂ x :=
  funext fun i ↦ add_mul c₁ c₂ (x i)

/-- Left-distributivity of `vvMul` over vector addition. -/
lemma vvMul_add {k : ℕ} (c : NNReal) (x y : Fin k → NNReal) :
    vvMul c (x + y) = vvMul c x + vvMul c y :=
  funext fun i ↦ mul_add c (x i) (y i)

/-- Cancellation law for `vvMul` on `vvOne k` when `0 < k`. -/
lemma vvMul_cancel_one {k : ℕ} (hk : 0 < k) {c₁ c₂ : NNReal}
    (h : vvMul c₁ (vvOne k) = vvMul c₂ (vvOne k)) : c₁ = c₂ := by
  simpa using congrFun h ⟨0, hk⟩

/-- Scaling a vector in `vvUnitK k` by `c ≤ 1` stays in `vvUnitK k`. -/
lemma vvMul_mem_vvUnitK {k : ℕ} {c : NNReal} {x : Fin k → NNReal} (hc : c ≤ 1)
    (hx : x ∈ vvUnitK k) : vvMul c x ∈ vvUnitK k :=
  mem_vvUnitK_iff.mpr fun i ↦ by
    rw [vvMul_apply]
    exact (mul_le_mul' hc (mem_vvUnitK_iff.mp hx i)).trans (le_of_eq (one_mul 1))

/-- Any convex combination of vectors in `vvUnitK k` stays in `vvUnitK k`. -/
theorem vv_convex_comb_mem_vvUnitK {k n : ℕ} (hn : 0 < n) {w : Fin n → NNReal}
    {x : Fin n → Fin k → NNReal} (hw : ∑ i : Fin n, w i = 1) (hx : ∀ i, x i ∈ vvUnitK k) :
    finSum hn (fun i ↦ vvMul (w i) (x i)) ∈ vvUnitK k := by
  rw [finSum_eq_sum, mem_vvUnitK_iff]
  intro j; rw [Finset.sum_apply]
  calc ∑ i : Fin n, vvMul (w i) (x i) j
      ≤ ∑ i : Fin n, w i * 1 :=
        Finset.sum_le_sum fun i _ ↦ by rw [vvMul_apply]; gcongr; exact mem_vvUnitK_iff.mp (hx i) j
    _ = 1 := by simpa using hw

private lemma toLex_le_iff {k : ℕ} {x z : Fin k → NNReal} :
    toLex x ≤ toLex z ↔
      x = z ∨ ∃ i : Fin k, (∀ j : Fin k, j < i → x j = z j) ∧ x i < z i := by
  rw [le_iff_eq_or_lt, toLex.injective.eq_iff]; rfl

/-- Lexicographic linear order on `Fin k → ℝ≥0`. -/
@[instance_reducible]
noncomputable def lexOrderVec (k : ℕ) : LinearOrder (Fin k → NNReal) :=
  let le : (Fin k → NNReal) → (Fin k → NNReal) → Prop :=
    fun x z ↦ x = z ∨ ∃ i : Fin k, (∀ j : Fin k, j < i → x j = z j) ∧ x i < z i
  let lt : (Fin k → NNReal) → (Fin k → NNReal) → Prop :=
    fun x z ↦ ∃ i : Fin k, (∀ j : Fin k, j < i → x j = z j) ∧ x i < z i
  let decLE : DecidableRel le := Classical.decRel le
  { le := le, lt := lt
    min := fun a b ↦ @ite _ (le a b) (decLE a b) a b
    max := fun a b ↦ @ite _ (le a b) (decLE a b) b a
    min_def := fun _ _ ↦ rfl, max_def := fun _ _ ↦ rfl, toDecidableLE := decLE
    le_refl := fun _ ↦ Or.inl rfl
    le_trans := fun _ _ _ h₁ h₂ ↦
      toLex_le_iff.mp (le_trans (toLex_le_iff.mpr h₁) (toLex_le_iff.mpr h₂))
    le_antisymm := fun _ _ h₁ h₂ ↦
      toLex.injective (le_antisymm (toLex_le_iff.mpr h₁) (toLex_le_iff.mpr h₂))
    lt_iff_le_not_ge := fun _ _ ↦ by
      dsimp only [le, lt]; rw [← toLex_le_iff, ← toLex_le_iff]
      exact lt_iff_le_not_ge (α := Lex (Fin k → NNReal))
    le_total := fun x z ↦ (le_total (toLex x) (toLex z)).imp toLex_le_iff.mp toLex_le_iff.mp }

/-- Characterization of `≤` in `lexOrderVec k`. -/
@[simp] lemma lexOrderVec_le_iff {k : ℕ} {x z : Fin k → NNReal} :
    (lexOrderVec k).le x z ↔
      x = z ∨ ∃ i : Fin k, (∀ j : Fin k, j < i → x j = z j) ∧ x i < z i := by rfl

/-- Characterization of `<` in `lexOrderVec k`. -/
@[simp] lemma lexOrderVec_lt_iff {k : ℕ} {x z : Fin k → NNReal} :
    (lexOrderVec k).lt x z ↔
      ∃ i : Fin k, (∀ j : Fin k, j < i → x j = z j) ∧ x i < z i := by rfl

/-- `lexOrderVec k` is admissible with respect to the componentwise partial order. -/
theorem isAdmissibleOrder_lexOrderVec (k : ℕ) :
    IsAdmissibleOrder (inferInstance : PartialOrder (Fin k → NNReal)) (lexOrderVec k) :=
  isAdmissibleOrder_iff.mpr fun _ _ h ↦ toLex_le_iff.mp (Pi.toLex_monotone h)

/-- The strict lexicographic order on `Fin k → ℝ≥0` is compatible with vector addition. -/
theorem isStrictOrderCompatAdd_lexOrderVec (k : ℕ) :
    IsStrictOrderCompatAdd (lexOrderVec k).toPartialOrder :=
  isStrictOrderCompatAdd_iff.mpr fun _ _ v hlt ↦ by
    rcases (lexOrderVec_lt_iff).mp hlt with ⟨i, hpre, hi⟩
    exact ⟨i, fun j hj ↦ by simp only [Pi.add_apply, hpre j hj], add_lt_add_left hi (v i)⟩

/-- The lexicographic order on `Fin k → ℝ≥0` is compatible with scalar multiplication `vvMul`. -/
theorem lexOrderVec_compat_vvMul (k : ℕ) :
    ∀ (c : NNReal) (x y : Fin k → NNReal),
      (lexOrderVec k).le x y → (lexOrderVec k).le (vvMul c x) (vvMul c y) := by
  intro c x y hxy
  rcases eq_or_lt_of_le (zero_le : 0 ≤ c) with rfl | hc
  · rw [zero_vvMul, zero_vvMul]; exact (lexOrderVec k).le_refl _
  · rw [lexOrderVec_le_iff] at hxy ⊢
    exact hxy.imp (fun h ↦ by rw [h])
      fun ⟨i, hpre, hlt⟩ ↦ ⟨i, fun j hj ↦ by simp [hpre j hj], mul_lt_mul_of_pos_left hlt hc⟩

end VectorSetting

end Papers.arxiv_2404_07994
