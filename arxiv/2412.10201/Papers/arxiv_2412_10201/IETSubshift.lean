module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.Topological.Expansivity

/-!
# Three-Interval Exchange Subshift, Expansivity, and Rotation Cocycle

This module formalizes the 3-interval exchange transformation `T : [0, 1) → [0, 1)`, its 3-letter
symbolic coding subshift, two-sided expansivity, and the return-time rotation cocycle from
Example 4.2 of `main.tex` (`arXiv:2412.10201v1`).

## Main declarations

- `Papers.arxiv_2412_10201.ietMap`, `ietInvMap`, `ietEquiv`, `ietSymbol`, `ietItinerary`:
  the 3-interval exchange transformation on `[0, 1)`, its inverse, the 3-letter coding, and
  bi-infinite itineraries.
- `Papers.arxiv_2412_10201.ietItinerary_equiv_apply`, `ietItinerary_zpow_apply`:
  commutative diagram intertwining `ietEquiv` with `twoSidedShift (Fin 3)`.
- `Papers.arxiv_2412_10201.ietSubshift`, `ietSubshift_nonempty`, `ietShift`,
  `ietSubshiftMetricSpace`, `isTwoSidedExpansiveWith_ietSubshift`,
  `isTwoSidedExpansive_ietSubshift`:
  the closed shift-invariant itinerary subshift, nonemptiness, restricted shift homeomorphism,
  subtype metric, and two-sided expansivity.
- `Papers.arxiv_2412_10201.ietWeight`, `ietStepSum`, `one_le_ietWeight`, `ietWeight_le_two`,
  `ietStepSum_eq_of_eq_on_abs_le`, `ietStepSum_eq_of_eq_neg`, `ietStepSum_sub_eq_of_eq_ge`,
  `ietStepSum_nat_nonneg`, `ietStepSum_neg_le_neg`, `ietStepSum_add_ge`,
  `ietEquiv_zpow_cocycle`, `irrational_rotation_mem_Ioo`:
  the return-time cocycle and irrational-rotation interval density lemmas.

## Source correspondence

- `main.tex`, Example 4.2 (lines 724–750):
  `ietMap`, `ietEquiv`, `ietSymbol`, `ietItinerary`, `ietItinerary_equiv_apply`, `ietSubshift`,
  `ietSubshift_nonempty`, `isTwoSidedExpansive_ietSubshift`.
-/

public section

namespace Papers.arxiv_2412_10201

noncomputable section

open Filter Function Set Dynamics SymbolicDynamics.FullShift

/-! ### 1. Three-interval exchange transformation and symbolic itinerary -/

section IETDefinitions

/-- The three-interval exchange transformation `T : ℝ → ℝ` on `[0, 1)` exchanging `[0, a)`,
`[a, b)`, and `[b, 1)` into `[1 - a, 1)`, `[1 - b, 1 - a)`, and `[0, 1 - b)`. -/
@[expose] def ietMap (a b x : ℝ) : ℝ :=
  if x < a then x + 1 - a else if x < b then x - a + 1 - b else x - b

/-- Definitional unfolding of `ietMap`. -/
theorem ietMap_def (a b x : ℝ) :
    ietMap a b x = if x < a then x + 1 - a else if x < b then x - a + 1 - b else x - b := rfl

/-- Evaluation of `ietMap` on `x < a`. -/
@[simp, grind =] theorem ietMap_of_lt_left {a b x : ℝ} (h : x < a) :
    ietMap a b x = x + 1 - a := by rw [ietMap_def, ite_eq_left h]

/-- Evaluation of `ietMap` on `a ≤ x < b`. -/
@[simp, grind =] theorem ietMap_of_le_of_lt {a b x : ℝ} (ha : a ≤ x) (hb : x < b) :
    ietMap a b x = x - a + 1 - b := by rw [ietMap_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `ietMap` on `b ≤ x` when `a ≤ b`. -/
@[simp, grind =] theorem ietMap_of_le_right {a b x : ℝ} (ha : a ≤ b) (hb : b ≤ x) :
    ietMap a b x = x - b := by rw [ietMap_def]; split_ifs <;> first | rfl | linarith

/-- The inverse three-interval exchange map on `[0, 1)`. -/
@[expose] def ietInvMap (a b y : ℝ) : ℝ :=
  if y < 1 - b then y + b else if y < 1 - a then y + a + b - 1 else y - 1 + a

/-- Definitional unfolding of `ietInvMap`. -/
theorem ietInvMap_def (a b y : ℝ) : ietInvMap a b y =
    if y < 1 - b then y + b else if y < 1 - a then y + a + b - 1 else y - 1 + a := rfl

/-- Evaluation of `ietInvMap` on `y < 1 - b`. -/
@[simp, grind =] theorem ietInvMap_of_lt_left {a b y : ℝ} (h : y < 1 - b) :
    ietInvMap a b y = y + b := by rw [ietInvMap_def, ite_eq_left h]

/-- Evaluation of `ietInvMap` on `1 - b ≤ y < 1 - a`. -/
@[simp, grind =] theorem ietInvMap_of_le_of_lt {a b y : ℝ} (hb : 1 - b ≤ y) (ha : y < 1 - a) :
    ietInvMap a b y = y + a + b - 1 := by
  rw [ietInvMap_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `ietInvMap` on `1 - a ≤ y` when `a ≤ b`. -/
@[simp, grind =] theorem ietInvMap_of_le_right {a b y : ℝ} (hab : a ≤ b) (ha : 1 - a ≤ y) :
    ietInvMap a b y = y - 1 + a := by rw [ietInvMap_def]; split_ifs <;> first | rfl | linarith

/-- `ietMap a b` maps `Set.Ico 0 1` into `Set.Ico 0 1` when `0 < a < b < 1`. -/
theorem ietMap_mem_Ico {a b x : ℝ} (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) : ietMap a b x ∈ Set.Ico (0 : ℝ) 1 := by
  rcases hx with ⟨_, _⟩; rw [ietMap_def]; split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- `ietInvMap a b` maps `Set.Ico 0 1` into `Set.Ico 0 1` when `0 < a < b < 1`. -/
theorem ietInvMap_mem_Ico {a b y : ℝ} (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) : ietInvMap a b y ∈ Set.Ico (0 : ℝ) 1 := by
  rcases hy with ⟨_, _⟩; rw [ietInvMap_def]; split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- `ietInvMap` is a left inverse to `ietMap` on `Set.Ico 0 1`. -/
theorem ietInvMap_ietMap {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ietInvMap a b (ietMap a b x) = x := by
  rcases hx with ⟨_, _⟩; rw [ietMap_def, ietInvMap_def]; split_ifs <;> linarith

/-- `ietInvMap` is a right inverse to `ietMap` on `Set.Ico 0 1`. -/
theorem ietMap_ietInvMap {a b y : ℝ} (hab : a < b) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ietMap a b (ietInvMap a b y) = y := by
  rcases hy with ⟨_, _⟩; rw [ietInvMap_def, ietMap_def]; split_ifs <;> linarith

/-- The three-interval exchange transformation bundled as `Set.Ico 0 1 ≃ Set.Ico 0 1`. -/
@[expose] def ietEquiv (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Set.Ico (0 : ℝ) 1 ≃ Set.Ico (0 : ℝ) 1 where
  toFun x := ⟨ietMap a b x.1, ietMap_mem_Ico h0a hab hb1 x.2⟩
  invFun y := ⟨ietInvMap a b y.1, ietInvMap_mem_Ico h0a hab hb1 y.2⟩
  left_inv x := Subtype.ext (ietInvMap_ietMap hab x.2)
  right_inv y := Subtype.ext (ietMap_ietInvMap hab y.2)

/-- Definitional unfolding of `ietEquiv`. -/
theorem ietEquiv_def (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    ietEquiv a b h0a hab hb1 =
      { toFun := fun x ↦ ⟨ietMap a b x.1, ietMap_mem_Ico h0a hab hb1 x.2⟩
        invFun := fun y ↦ ⟨ietInvMap a b y.1, ietInvMap_mem_Ico h0a hab hb1 y.2⟩
        left_inv := fun x ↦ Subtype.ext (ietInvMap_ietMap hab x.2)
        right_inv := fun y ↦ Subtype.ext (ietMap_ietInvMap hab y.2) } := rfl

/-- Real-valued coercion of `ietEquiv`. -/
@[simp, grind =] theorem coe_ietEquiv_apply (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (x : Set.Ico (0 : ℝ) 1) :
    ((ietEquiv a b h0a hab hb1 x : Set.Ico (0 : ℝ) 1) : ℝ) = ietMap a b x.1 := rfl

/-- Real-valued coercion of `(ietEquiv ...).symm`. -/
@[simp, grind =] theorem coe_ietEquiv_symm_apply (a b : ℝ) (h0a : 0 < a) (hab : a < b)
    (hb1 : b < 1) (y : Set.Ico (0 : ℝ) 1) :
    (((ietEquiv a b h0a hab hb1).symm y : Set.Ico (0 : ℝ) 1) : ℝ) = ietInvMap a b y.1 := rfl

/-- The 3-letter coding symbol `0`, `1`, `2` according to `[0, a)`, `[a, b)`, `[b, 1)`. -/
@[expose] def ietSymbol (a b x : ℝ) : Fin 3 := if x < a then 0 else if x < b then 1 else 2

/-- Definitional unfolding of `ietSymbol`. -/
theorem ietSymbol_def (a b x : ℝ) :
    ietSymbol a b x = if x < a then 0 else if x < b then 1 else 2 := rfl

/-- `ietSymbol` equals `0` on `x < a`. -/
@[simp, grind =] theorem ietSymbol_of_lt_left {a b x : ℝ} (h : x < a) :
    ietSymbol a b x = 0 := by rw [ietSymbol_def, ite_eq_left h]

/-- `ietSymbol` equals `1` on `a ≤ x < b`. -/
@[simp, grind =] theorem ietSymbol_of_le_of_lt {a b x : ℝ} (ha : a ≤ x) (hb : x < b) :
    ietSymbol a b x = 1 := by
  rw [ietSymbol_def, ite_eq_right (not_lt.mpr ha), ite_eq_left hb]

/-- `ietSymbol` equals `2` on `b ≤ x` when `a ≤ b`. -/
@[simp, grind =] theorem ietSymbol_of_le_right {a b x : ℝ} (ha : a ≤ b) (hb : b ≤ x) :
    ietSymbol a b x = 2 := by
  rw [ietSymbol_def, ite_eq_right (not_lt.mpr (ha.trans hb)), ite_eq_right (not_lt.mpr hb)]

/-- Characterization of `ietSymbol a b x = 0`. -/
@[simp, grind =] theorem ietSymbol_eq_zero_iff {a b x : ℝ} : ietSymbol a b x = 0 ↔ x < a := by
  rw [ietSymbol_def]; split_ifs with h1 h2 <;> simp [h1]

/-- Characterization of `ietSymbol a b x = 1`. -/
@[simp, grind =] theorem ietSymbol_eq_one_iff {a b x : ℝ} :
    ietSymbol a b x = 1 ↔ a ≤ x ∧ x < b := by
  rw [ietSymbol_def]; split_ifs with h1 h2
  · exact iff_of_false (by decide) fun h ↦ h.1.not_gt h1
  · exact iff_of_true rfl ⟨not_lt.mp h1, h2⟩
  · exact iff_of_false (by decide) fun h ↦ h2 h.2

/-- Characterization of `ietSymbol a b x = 2` when `a ≤ b`. -/
theorem ietSymbol_eq_two_iff {a b x : ℝ} (hab : a ≤ b) : ietSymbol a b x = 2 ↔ b ≤ x := by
  rw [ietSymbol_def]; split_ifs with h1 h2
  · exact iff_of_false (by decide) fun h ↦ h1.not_ge (hab.trans h)
  · exact iff_of_false (by decide) fun h ↦ h2.not_ge h
  · exact iff_of_true rfl (not_lt.mp h2)

/-- The bi-infinite symbolic itinerary `(x_k)_{k ∈ ℤ}` of `x ∈ [0, 1)` under `ietEquiv`. -/
@[expose] def ietItinerary (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (x : Set.Ico (0 : ℝ) 1) (k : ℤ) : Fin 3 :=
  ietSymbol a b (((ietEquiv a b h0a hab hb1 ^ k) x : Set.Ico (0 : ℝ) 1) : ℝ)

/-- Definitional unfolding of `ietItinerary`. -/
theorem ietItinerary_def (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    ietItinerary a b h0a hab hb1 =
      fun x k ↦ ietSymbol a b (((ietEquiv a b h0a hab hb1 ^ k) x : Set.Ico (0 : ℝ) 1) : ℝ) := rfl

/-- Coordinatewise evaluation of `ietItinerary`. -/
@[simp, grind =] theorem ietItinerary_apply (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (x : Set.Ico (0 : ℝ) 1) (k : ℤ) : ietItinerary a b h0a hab hb1 x k =
      ietSymbol a b (((ietEquiv a b h0a hab hb1 ^ k) x : Set.Ico (0 : ℝ) 1) : ℝ) := rfl

/-- Value of `ietItinerary` at index `0`. -/
theorem ietItinerary_zero (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (x : Set.Ico (0 : ℝ) 1) : ietItinerary a b h0a hab hb1 x 0 = ietSymbol a b x.1 := by
  simp [ietItinerary_apply]

/-- Commutative diagram intertwining `ietEquiv` with `twoSidedShift (Fin 3)`. -/
@[simp, grind =] theorem ietItinerary_equiv_apply (a b : ℝ) (h0a : 0 < a) (hab : a < b)
    (hb1 : b < 1) (x : Set.Ico (0 : ℝ) 1) :
    ietItinerary a b h0a hab hb1 (ietEquiv a b h0a hab hb1 x) =
      twoSidedShift (Fin 3) (ietItinerary a b h0a hab hb1 x) := by
  funext k; rw [ietItinerary_apply, twoSidedShift_apply, ietItinerary_apply]
  exact congrArg (fun z : Set.Ico (0 : ℝ) 1 ↦ ietSymbol a b z.1)
    (by rw [zpow_add, zpow_one, Equiv.Perm.mul_apply])

/-- Integer-power equivariance of `ietItinerary`. -/
@[simp, grind =] theorem ietItinerary_zpow_apply (a b : ℝ) (h0a : 0 < a) (hab : a < b)
    (hb1 : b < 1) (m : ℤ) (x : Set.Ico (0 : ℝ) 1) :
    ietItinerary a b h0a hab hb1 ((ietEquiv a b h0a hab hb1 ^ m) x) =
      (twoSidedShift (Fin 3) ^ m) (ietItinerary a b h0a hab hb1 x) := by
  funext k; rw [ietItinerary_apply, twoSidedShift_zpow_apply, ietItinerary_apply]
  exact congrArg (fun z : Set.Ico (0 : ℝ) 1 ↦ ietSymbol a b z.1)
    (by rw [zpow_add, Equiv.Perm.mul_apply])

end IETDefinitions

/-! ### 2. The IET subshift, metric, and two-sided expansivity -/

section IETSubshift

/-- Shift invariance of the range of `ietItinerary`. -/
theorem mapsTo_shift_range_ietItinerary (a b : ℝ) (h0a : 0 < a) (hab : a < b)
    (hb1 : b < 1) (g : ℤ) : MapsTo (shift g) (Set.range (ietItinerary a b h0a hab hb1))
      (Set.range (ietItinerary a b h0a hab hb1)) := by
  rintro _ ⟨x, rfl⟩; refine ⟨(ietEquiv a b h0a hab hb1 ^ g) x, ?_⟩
  rw [ietItinerary_zpow_apply]; funext k; rw [twoSidedShift_zpow_apply, shift_apply, add_comm]

/-- The IET subshift `X = closure (Set.range (ietItinerary a b h0a hab hb1))` on `(Fin 3)^ℤ`. -/
@[expose]
def ietSubshift (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) : Subshift (Fin 3) ℤ :=
  Subshift.ofInvariantClosure (Set.range (ietItinerary a b h0a hab hb1))
    (mapsTo_shift_range_ietItinerary a b h0a hab hb1)

/-- Definitional unfolding of `ietSubshift`. -/
theorem ietSubshift_def (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    ietSubshift a b h0a hab hb1 = Subshift.ofInvariantClosure
      (Set.range (ietItinerary a b h0a hab hb1))
      (mapsTo_shift_range_ietItinerary a b h0a hab hb1) := rfl

/-- Membership characterization for `ietSubshift`. -/
@[simp, grind =] theorem mem_ietSubshift_iff {a b : ℝ} {h0a : 0 < a} {hab : a < b} {hb1 : b < 1}
    {p : ℤ → Fin 3} :
    p ∈ ietSubshift a b h0a hab hb1 ↔ p ∈ closure (Set.range (ietItinerary a b h0a hab hb1)) :=
  Iff.rfl

/-- Every itinerary `ietItinerary a b h0a hab hb1 x` belongs to `ietSubshift`. -/
theorem ietItinerary_mem_ietSubshift (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (x : Set.Ico (0 : ℝ) 1) : ietItinerary a b h0a hab hb1 x ∈ ietSubshift a b h0a hab hb1 :=
  subset_closure (mem_range_self x)

/-- The IET subshift is nonempty. -/
theorem ietSubshift_nonempty (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    (ietSubshift a b h0a hab hb1 : Set (ℤ → Fin 3)).Nonempty :=
  ⟨ietItinerary a b h0a hab hb1 ⟨0, le_rfl, h0a.trans (hab.trans hb1)⟩,
    ietItinerary_mem_ietSubshift a b h0a hab hb1 _⟩

/-- Nonemptiness typeclass instance for `ietSubshift`. -/
instance instNonemptyIetSubshift (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Nonempty (ietSubshift a b h0a hab hb1) :=
  ⟨⟨_, (ietSubshift_nonempty a b h0a hab hb1).choose_spec⟩⟩

/-- The unit left-shift homeomorphism `(ietSubshift a b h0a hab hb1).restrictShift 1` on
`ietSubshift`, with inverse `(ietSubshift a b h0a hab hb1).restrictShift (-1)`. -/
@[expose] def ietShift (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    ietSubshift a b h0a hab hb1 ≃ₜ ietSubshift a b h0a hab hb1 where
  toFun := (ietSubshift a b h0a hab hb1).restrictShift 1
  invFun := (ietSubshift a b h0a hab hb1).restrictShift (-1)
  left_inv p := by rw [← Subshift.restrictShift_add, add_neg_cancel, Subshift.restrictShift_zero]
  right_inv p := by rw [← Subshift.restrictShift_add, neg_add_cancel, Subshift.restrictShift_zero]
  continuous_toFun := (ietSubshift a b h0a hab hb1).continuous_restrictShift 1
  continuous_invFun := (ietSubshift a b h0a hab hb1).continuous_restrictShift (-1)

/-- Definitional unfolding of `ietShift`. -/
theorem ietShift_def (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    (ietShift a b h0a hab hb1 : ietSubshift a b h0a hab hb1 → ietSubshift a b h0a hab hb1) =
      (ietSubshift a b h0a hab hb1).restrictShift 1 := rfl

/-- Evaluation of `ietShift` agrees with `Subshift.restrictShift 1`. -/
@[simp, grind =] theorem ietShift_apply (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (p : ietSubshift a b h0a hab hb1) :
    ietShift a b h0a hab hb1 p = (ietSubshift a b h0a hab hb1).restrictShift 1 p := rfl

/-- Evaluation of `(ietShift ...).symm` agrees with `Subshift.restrictShift (-1)`. -/
@[simp, grind =] theorem ietShift_symm_apply (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (p : ietSubshift a b h0a hab hb1) :
    (ietShift a b h0a hab hb1).symm p = (ietSubshift a b h0a hab hb1).restrictShift (-1) p := rfl

/-- Integer powers of `ietShift` equal `Subshift.restrictShift k`. -/
@[simp, grind =] theorem ietShift_zpow_apply (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (k : ℤ) (p : ietSubshift a b h0a hab hb1) :
    (ietShift a b h0a hab hb1 ^ k) p = (ietSubshift a b h0a hab hb1).restrictShift k p := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate]
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, ietShift_apply,
        ← Subshift.restrictShift_add]; congr 1
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate]
    induction (n + 1) with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, ietShift_symm_apply,
        ← Subshift.restrictShift_add]; congr 1; omega

/-- Subtype metric space on `ietSubshift` induced by `twoSidedShiftMetricSpace`. -/
@[expose, instance_reducible]
def ietSubshiftMetricSpace (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    MetricSpace (ietSubshift a b h0a hab hb1) :=
  let _ : MetricSpace (ℤ → Fin 3) := twoSidedShiftMetricSpace (Fin 3)
  Subtype.metricSpace

/-- Definitional unfolding of `ietSubshiftMetricSpace`. -/
theorem ietSubshiftMetricSpace_def (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    ietSubshiftMetricSpace a b h0a hab hb1 =
      @Subtype.metricSpace (ℤ → Fin 3) _ (twoSidedShiftMetricSpace (Fin 3)) := rfl

section IETExpansivity

attribute [local instance] twoSidedShiftMetricSpace ietSubshiftMetricSpace

/-- Distance on `ietSubshift` agrees with `twoSidedShiftMetricSpace (Fin 3)`. -/
@[simp, grind =] theorem ietSubshift_dist_eq {a b : ℝ} {h0a : 0 < a} {hab : a < b} {hb1 : b < 1}
    (p q : ietSubshift a b h0a hab hb1) : dist p q = dist p.1 q.1 := rfl

/-- `ietShift` is two-sided expansive with constant `1 / 2`. -/
theorem isTwoSidedExpansiveWith_ietSubshift (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    IsTwoSidedExpansiveWith (1 / 2) (ietShift a b h0a hab hb1) := by
  refine ⟨by norm_num, fun p q hpq ↦ Subtype.ext ?_⟩
  refine (isTwoSidedExpansiveWith_twoSidedShift (Fin 3)).2 fun n ↦ ?_
  have hn := hpq n
  simp_rw [ietSubshift_dist_eq, ietShift_zpow_apply, Subshift.coe_restrictShift] at hn
  have hshift : ∀ z : ℤ → Fin 3, shift n z = (twoSidedShift (Fin 3) ^ n) z := fun z ↦ by
    funext k; rw [shift_apply, twoSidedShift_zpow_apply, add_comm]
  rwa [hshift p.1, hshift q.1] at hn

/-- `ietShift` is two-sided expansive. -/
theorem isTwoSidedExpansive_ietSubshift (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    IsTwoSidedExpansive (ietShift a b h0a hab hb1) :=
  ⟨1 / 2, isTwoSidedExpansiveWith_ietSubshift a b h0a hab hb1⟩

end IETExpansivity

end IETSubshift

/-! ### 3. Rotation cocycle and elementary irrational rotation density -/

section RotationCocycle

/-- Return-time weight `1` on symbols `0, 2` and `2` on symbol `1`. -/
@[expose] def ietWeight (c : Fin 3) : ℤ := if c = 1 then 2 else 1

/-- Definitional unfolding of `ietWeight`. -/
theorem ietWeight_def (c : Fin 3) : ietWeight c = if c = 1 then 2 else 1 := rfl

/-- `ietWeight` at `0` is `1`. -/
@[simp, grind =] theorem ietWeight_zero : ietWeight 0 = 1 := rfl

/-- `ietWeight` at `1` is `2`. -/
@[simp, grind =] theorem ietWeight_one : ietWeight 1 = 2 := rfl

/-- `ietWeight` at `2` is `1`. -/
@[simp, grind =] theorem ietWeight_two : ietWeight 2 = 1 := rfl

/-- Lower bound `1 ≤ ietWeight c`. -/
theorem one_le_ietWeight (c : Fin 3) : 1 ≤ ietWeight c := by
  rw [ietWeight_def]; split_ifs <;> omega

/-- Upper bound `ietWeight c ≤ 2`. -/
theorem ietWeight_le_two (c : Fin 3) : ietWeight c ≤ 2 := by
  rw [ietWeight_def]; split_ifs <;> omega

/-- Signed cumulative return-time cocycle `σ_p(k)` along a configuration `p : ℤ → Fin 3`. -/
def ietStepSum (p : ℤ → Fin 3) : ℤ → ℤ
  | Int.ofNat n => ∑ i ∈ Finset.range n, ietWeight (p (i : ℤ))
  | Int.negSucc n => -∑ i ∈ Finset.range (n + 1), ietWeight (p (-(i + 1 : ℕ) : ℤ))

/-- Definitional unfolding of `ietStepSum` at `0`. -/
@[simp, grind =] theorem ietStepSum_zero (p : ℤ → Fin 3) : ietStepSum p 0 = 0 := by
  simp [ietStepSum]

/-- One-step increment identity for `ietStepSum` on all integers `k : ℤ`. -/
theorem ietStepSum_add_one (p : ℤ → Fin 3) (k : ℤ) :
    ietStepSum p (k + 1) = ietStepSum p k + ietWeight (p k) := by
  cases k with
  | ofNat n => exact Finset.sum_range_succ (fun i ↦ ietWeight (p (i : ℤ))) n
  | negSucc n =>
    cases n with
    | zero => simp [ietStepSum]
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
      change -∑ i ∈ Finset.range (m + 1), ietWeight (p (-(i + 1 : ℕ) : ℤ)) =
        -∑ i ∈ Finset.range (m + 2), ietWeight (p (-(i + 1 : ℕ) : ℤ)) +
          ietWeight (p (Int.negSucc (m + 1)))
      have hsum : ∑ i ∈ Finset.range (m + 2), ietWeight (p (-(i + 1 : ℕ) : ℤ)) =
          (∑ i ∈ Finset.range (m + 1), ietWeight (p (-(i + 1 : ℕ) : ℤ))) +
            ietWeight (p (-((m + 1 + 1 : ℕ) : ℤ))) :=
        Finset.sum_range_succ (fun i ↦ ietWeight (p (-(i + 1 : ℕ) : ℤ))) (m + 1)
      rw [hsum, show (-((m + 1 + 1 : ℕ) : ℤ)) = Int.negSucc (m + 1) by omega]; ring

private lemma ietStepSum_sub_one (p : ℤ → Fin 3) (k : ℤ) :
    ietStepSum p (k - 1) = ietStepSum p k - ietWeight (p (k - 1)) := by
  have h := ietStepSum_add_one p (k - 1); rw [sub_add_cancel] at h; omega

/-- Agreement of `ietStepSum` when two configurations agree on `|j| ≤ |k|`. -/
theorem ietStepSum_eq_of_eq_on_abs_le {p q : ℤ → Fin 3} {k : ℤ}
    (h : ∀ j : ℤ, j.natAbs ≤ k.natAbs → p j = q j) : ietStepSum p k = ietStepSum q k := by
  cases k with
  | ofNat n =>
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [h (i : ℤ) (by simp; have := Finset.mem_range.mp hi; omega)]
  | negSucc n =>
    change -∑ i ∈ Finset.range (n + 1), ietWeight (p (-(i + 1 : ℕ) : ℤ)) =
      -∑ i ∈ Finset.range (n + 1), ietWeight (q (-(i + 1 : ℕ) : ℤ))
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi; rw [h _ (by change (-(i + 1 : ℕ) : ℤ).natAbs ≤ n + 1; omega)]

/-- Agreement of `ietStepSum` on nonpositive indices when two configurations agree for `j < 0`. -/
theorem ietStepSum_eq_of_eq_neg {p q : ℤ → Fin 3} (h : ∀ j < 0, p j = q j)
    {k : ℤ} (hk : k ≤ 0) : ietStepSum p k = ietStepSum q k := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast] at hk ⊢; obtain rfl : n = 0 := (by omega); simp
  | negSucc n =>
    change -∑ i ∈ Finset.range (n + 1), ietWeight (p (-(i + 1 : ℕ) : ℤ)) =
      -∑ i ∈ Finset.range (n + 1), ietWeight (q (-(i + 1 : ℕ) : ℤ))
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [h _ (by omega)]

/-- Equality of increments `ietStepSum p k - ietStepSum p M` when `p` and `q` agree for `j ≥ M`. -/
theorem ietStepSum_sub_eq_of_eq_ge {p q : ℤ → Fin 3} {M : ℤ}
    (h : ∀ j ≥ M, p j = q j) {k : ℤ} (hk : M ≤ k) :
    ietStepSum p k - ietStepSum p M = ietStepSum q k - ietStepSum q M := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
  rw [show k = M + d by omega]; clear hd; induction d with
  | zero => simp
  | succ d ih =>
    rw [show M + ((d + 1 : ℕ) : ℤ) = M + (d : ℤ) + 1 by omega, ietStepSum_add_one,
      ietStepSum_add_one, h (M + d) (by omega)]; omega

/-- Nonnegativity of `ietStepSum` at natural-number times. -/
theorem ietStepSum_nat_nonneg (p : ℤ → Fin 3) (j : ℕ) : 0 ≤ ietStepSum p (j : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_add, Nat.cast_one, ietStepSum_add_one]; have := one_le_ietWeight (p j); omega

/-- Linear upper bound on `ietStepSum` at negative integer times. -/
theorem ietStepSum_neg_le_neg (p : ℤ → Fin 3) (t : ℕ) :
    ietStepSum p (-(t : ℤ)) ≤ -(t : ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_add, Nat.cast_one, neg_add, ← sub_eq_add_neg, ietStepSum_sub_one]
    have := one_le_ietWeight (p (-(t : ℤ) - 1)); omega

/-- Linear lower bound on `ietStepSum (M + t) - ietStepSum M`. -/
theorem ietStepSum_add_ge (p : ℤ → Fin 3) (M : ℤ) (t : ℕ) :
    ietStepSum p M + (t : ℤ) ≤ ietStepSum p (M + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show M + ((t + 1 : ℕ) : ℤ) = M + (t : ℤ) + 1 by omega, ietStepSum_add_one]
    have := one_le_ietWeight (p (M + t)); omega

private lemma ietEquiv_single_cocycle (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (x : Set.Ico (0 : ℝ) 1) :
    ∃ m : ℤ, ((ietEquiv a b h0a hab hb1 x : Set.Ico (0 : ℝ) 1) : ℝ) - x.1 -
        (ietWeight (ietSymbol a b x.1) : ℝ) * (1 - a) = (m : ℝ) * (1 + b - a) := by
  rw [coe_ietEquiv_apply]; by_cases hxa : x.1 < a
  · exact ⟨0, by rw [ietMap_of_lt_left hxa, ietSymbol_of_lt_left hxa, ietWeight_zero]; ring⟩
  · have hax := not_lt.mp hxa; by_cases hxb : x.1 < b
    · exact ⟨-1, by rw [ietMap_of_le_of_lt hax hxb, ietSymbol_of_le_of_lt hax hxb,
        ietWeight_one]; push_cast; ring⟩
    · exact ⟨-1, by rw [ietMap_of_le_right hab.le (not_lt.mp hxb),
        ietSymbol_of_le_right hab.le (not_lt.mp hxb), ietWeight_two]; push_cast; ring⟩

/-- Exact rotation cocycle identity for `ietEquiv`: for every `x ∈ [0, 1)` and `k : ℤ`,
`(T^k x).1 - x.1 - σ_x(k) * (1 - a)` is an integer multiple of `L = 1 + b - a`. -/
theorem ietEquiv_zpow_cocycle (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (x : Set.Ico (0 : ℝ) 1) (k : ℤ) :
    ∃ m : ℤ, ((ietEquiv a b h0a hab hb1 ^ k) x : ℝ) - x.1 -
        (ietStepSum (ietItinerary a b h0a hab hb1 x) k : ℝ) * (1 - a) =
      (m : ℝ) * (1 + b - a) := by
  let T := ietEquiv a b h0a hab hb1
  have hstep : ∀ k : ℤ, ∃ m : ℤ, ((T ^ (k + 1)) x : ℝ) - ((T ^ k) x : ℝ) -
      (ietWeight (ietItinerary a b h0a hab hb1 x k) : ℝ) * (1 - a) =
      (m : ℝ) * (1 + b - a) := fun k ↦ by
    rw [show (T ^ (k + 1)) x = T ((T ^ k) x) by rw [add_comm, zpow_add, zpow_one,
      Equiv.Perm.mul_apply], ietItinerary_apply]
    exact ietEquiv_single_cocycle a b h0a hab hb1 ((T ^ k) x)
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast]; induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨m₁, hm₁⟩ := ih; obtain ⟨m₂, hm₂⟩ := hstep (n : ℤ)
      exact ⟨m₁ + m₂, by rw [Nat.cast_add, Nat.cast_one, ietStepSum_add_one]; push_cast; linarith⟩
  | negSucc n =>
    have hneg : ∀ m : ℕ, ∃ r : ℤ, ((T ^ (-(m : ℤ))) x : ℝ) - x.1 -
        (ietStepSum (ietItinerary a b h0a hab hb1 x) (-(m : ℤ)) : ℝ) * (1 - a) =
        (r : ℝ) * (1 + b - a) := fun m ↦ by
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨m₁, hm₁⟩ := ih; obtain ⟨m₂, hm₂⟩ := hstep (-(m + 1 : ℕ) : ℤ)
        rw [show (-(m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega] at hm₂; push_cast at hm₂
        refine ⟨m₁ - m₂, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, neg_add, ← sub_eq_add_neg, ietStepSum_sub_one,
          show -(m : ℤ) - 1 = (-(m + 1 : ℕ) : ℤ) by omega]; push_cast; linarith
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl]; exact hneg (n + 1)

private lemma rotation_step_pos {L c d δ : ℝ} (hL : 0 < L) (hδ0 : 0 < δ) (hδ : δ < d - c)
    (x₀ : ℝ) : ∃ (t : ℕ) (r : ℤ), c < x₀ + (t : ℝ) * δ - (r : ℝ) * L ∧
      x₀ + (t : ℝ) * δ - (r : ℝ) * L < d := by
  let r₀ : ℤ := ⌈(x₀ - c) / L⌉; let y₀ : ℝ := x₀ - (r₀ : ℝ) * L
  have hy₀_le : y₀ ≤ c := by linarith [(div_le_iff₀ hL).mp (Int.le_ceil ((x₀ - c) / L))]
  let k : ℤ := ⌊(c - y₀) / δ⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hy₀_le) hδ0.le)
  let t : ℕ := k.toNat + 1
  have ht_eq : (t : ℝ) = (k : ℝ) + 1 := by
    dsimp only [t]; push_cast; rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0]
  have hlow := (le_div_iff₀ hδ0).mp (Int.floor_le ((c - y₀) / δ))
  have hhigh : c - y₀ < (t : ℝ) * δ := ht_eq ▸ (div_lt_iff₀ hδ0).mp (Int.lt_floor_add_one _)
  change (k : ℝ) * δ ≤ c - (x₀ - (r₀ : ℝ) * L) at hlow
  dsimp only [y₀] at hy₀_le hhigh; rw [ht_eq] at hhigh
  refine ⟨t, r₀, by rw [ht_eq]; linarith, by rw [ht_eq]; linarith⟩

/-- Density of irrational circle translations `x₀ + n * α (mod L)` in any open interval `(c, d)`.
-/
theorem irrational_rotation_mem_Ioo {L α c d : ℝ} (hL : 0 < L)
    (hind : ∀ m n : ℤ, (m : ℝ) * α + (n : ℝ) * L = 0 → m = 0 ∧ n = 0)
    (hcd : c < d) (x₀ : ℝ) : ∃ (n : ℕ) (r : ℤ),
      c < x₀ + (n : ℝ) * α - (r : ℝ) * L ∧ x₀ + (n : ℝ) * α - (r : ℝ) * L < d := by
  let K : ℕ := Nat.floor (L / (d - c)) + 1
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hLK_lt : L / (K : ℝ) < d - c := (div_lt_iff₀ hKr).mpr (by
    have h1 : L / (d - c) < (K : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (L / (d - c))
    linarith [(div_lt_iff₀ (sub_pos.mpr hcd)).mp h1])
  let f : Fin (K + 1) → Fin K := fun j ↦
    ⟨Int.toNat ⌊(K : ℝ) * Int.fract ((j.1 : ℝ) * α / L)⌋, by
      have h0 := Int.floor_nonneg.mpr (mul_nonneg hKr.le (Int.fract_nonneg ((j.1 : ℝ) * α / L)))
      have hlt := Int.floor_lt.mpr (by
        calc (K : ℝ) * Int.fract ((j.1 : ℝ) * α / L) < (K : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (Int.fract_lt_one _) hKr
          _ = ((K : ℤ) : ℝ) := by simp)
      omega⟩
  obtain ⟨j₁, j₂, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨i₁, i₂, hi_lt, hieq⟩ : ∃ i₁ i₂ : Fin (K + 1), i₁.1 < i₂.1 ∧ f i₁ = f i₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with h | h
    · exact ⟨j₁, j₂, h, hfeq⟩
    · exact ⟨j₂, j₁, h, hfeq.symm⟩
  let q : ℕ := i₂.1 - i₁.1; let m : ℤ := ⌊(i₂.1 : ℝ) * α / L⌋ - ⌊(i₁.1 : ℝ) * α / L⌋
  let δ : ℝ := (q : ℝ) * α - (m : ℝ) * L
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by have := hind (q : ℤ) (-m) (by push_cast; linarith); omega
  have hbin : ⌊(K : ℝ) * Int.fract ((i₁.1 : ℝ) * α / L)⌋ =
      ⌊(K : ℝ) * Int.fract ((i₂.1 : ℝ) * α / L)⌋ := by
    have hv := congrArg Fin.val hieq; dsimp only [f] at hv
    have h0₁ := Int.floor_nonneg.mpr (mul_nonneg hKr.le (Int.fract_nonneg ((i₁.1 : ℝ) * α / L)))
    have h0₂ := Int.floor_nonneg.mpr (mul_nonneg hKr.le (Int.fract_nonneg ((i₂.1 : ℝ) * α / L)))
    omega
  have hδ_abs : |δ| < d - c := by
    let b : ℤ := ⌊(K : ℝ) * Int.fract ((i₁.1 : ℝ) * α / L)⌋
    have h1 := Int.floor_le ((K : ℝ) * Int.fract ((i₁.1 : ℝ) * α / L))
    have h2 := Int.lt_floor_add_one ((K : ℝ) * Int.fract ((i₁.1 : ℝ) * α / L))
    have h3 : (b : ℝ) ≤ (K : ℝ) * Int.fract ((i₂.1 : ℝ) * α / L) := by
      dsimp only [b]; rw [hbin]; exact Int.floor_le _
    have h4 : (K : ℝ) * Int.fract ((i₂.1 : ℝ) * α / L) < (b : ℝ) + 1 := by
      dsimp only [b]; rw [hbin]; exact Int.lt_floor_add_one _
    have hKdiff : |(K : ℝ) * (Int.fract ((i₂.1 : ℝ) * α / L) -
        Int.fract ((i₁.1 : ℝ) * α / L))| < 1 := by rw [mul_sub, abs_lt]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hKr] at hKdiff
    have hfract := (lt_div_iff₀' hKr).mpr hKdiff
    have hδ_eq : δ / L = Int.fract ((i₂.1 : ℝ) * α / L) - Int.fract ((i₁.1 : ℝ) * α / L) := by
      have hqsub : (q : ℝ) = (i₂.1 : ℝ) - (i₁.1 : ℝ) := Nat.cast_sub hi_lt.le
      simp only [δ, m, Int.fract, hqsub]; push_cast; field_simp [hL.ne']; ring
    rw [← hδ_eq, abs_div, abs_of_pos hL, div_lt_iff₀ hL, one_div_mul_eq_div] at hfract
    exact hfract.trans hLK_lt
  rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
  · obtain ⟨t, r, hr1, hr2⟩ := rotation_step_pos hL (neg_pos.mpr hδ_neg)
      (by rw [abs_of_neg hδ_neg] at hδ_abs; linarith) (x₀ := -x₀) (c := L - d) (d := L - c)
    have hexp : x₀ + ((t * q : ℕ) : ℝ) * α - ((-r - 1 + (t : ℤ) * m : ℤ) : ℝ) * L =
        L - ((-x₀) + (t : ℝ) * (-δ) - (r : ℝ) * L) := by simp only [δ]; push_cast; ring
    exact ⟨t * q, -r - 1 + (t : ℤ) * m, by rw [hexp]; linarith, by rw [hexp]; linarith⟩
  · obtain ⟨t, r, hr1, hr2⟩ := rotation_step_pos hL hδ_pos (by rwa [abs_of_pos hδ_pos] at hδ_abs)
      (x₀ := x₀) (c := c) (d := d)
    have hexp : x₀ + ((t * q : ℕ) : ℝ) * α - ((r + (t : ℤ) * m : ℤ) : ℝ) * L =
        x₀ + (t : ℝ) * δ - (r : ℝ) * L := by simp only [δ]; push_cast; ring
    exact ⟨t * q, r + (t : ℤ) * m, by rw [hexp]; linarith, by rw [hexp]; linarith⟩

end RotationCocycle

end

end Papers.arxiv_2412_10201
