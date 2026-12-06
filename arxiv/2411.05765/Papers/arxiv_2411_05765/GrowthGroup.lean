module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heli Elorreaga, Juan Peña, Gonzalo Robledo,
   "Uniform $h$-dichotomies: noncritical uniformity and expansivity", arXiv:2411.05765,
   https://arxiv.org/abs/2411.05765v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Growth Rates and the Induced Ordered Topological Group `(J, *)`

This module formalizes Section 2 of Elorreaga, Peña, and Robledo (`arXiv:2411.05765`), which
associates to any strictly increasing homeomorphism `h : J ≃ₜ Set.Ioi (0 : ℝ)` (called a
*growth rate*) on an interval `J ⊆ ℝ` an abelian topological group `(J, *, e_*, ·^{*-1})`
together with a compatible total order `≤_*`, group absolute value `|·|_*`, group distance `d_*`,
and integer powers `T^{*k}`.

## Main declarations

- `Papers.arxiv_2411_05765.GrowthRate`: strictly increasing homeomorphism from `J` onto `(0, ∞)`.
- `Papers.arxiv_2411_05765.GrowthRate.mul`, `GrowthRate.one`, `GrowthRate.inv`,
  `GrowthRate.zpow`: the induced binary operation `t * s = h⁻¹(h(t) h(s))`, unit `e_* = h⁻¹(1)`,
  inverse `t^{*-1} = h⁻¹(1 / h(t))`, and integer powers `T^{*k} = h⁻¹(h(T)^k)`.
- `Papers.arxiv_2411_05765.GrowthGroup`: wrapper type equipping `(J, *)` with canonical
  `CommGroup`, `LinearOrder`, `IsOrderedMonoid`, and `IsTopologicalGroup` instances.
- `Papers.arxiv_2411_05765.GrowthRate.starLE`, `GrowthRate.abs`, `GrowthRate.dist`: the
  induced order `≤_*`, absolute value `|·|_*`, and distance `d_*(t, s) = |t * s^{*-1}|_*`.
- `Papers.arxiv_2411_05765.GrowthRate.exists_zpow_partition`: existence of `n : ℕ` such that
  `s * T^{*n} ≤ t < s * T^{*(n+1)}` for `s ≤ t` and `T > e_*`.

## Source correspondence

- Section 2 (`arXiv:2411.05765`, equations `(2.1)`–`(2.11)`):
  - Proposition (`\cite{PV}`): `GrowthRate.continuous_mul`, `GrowthRate.continuous_inv`, and
    `IsTopologicalGroup (GrowthGroup h)`.
  - Lemma (`(J, *, ≤_*)` is totally ordered): `GrowthRate.starLE_iff_le`,
    `GrowthRate.starLE_mul_left`, `GrowthRate.starLE_mul_right`.
  - Equations `(2.4)`–`(2.11)`: `GrowthRate.val_mul`, `GrowthRate.val_inv`,
    `GrowthRate.mul_inv_eq`, `GrowthRate.inv_mul_inv`, `GrowthRate.abs_inv`,
    `GrowthRate.abs_mul_le`, `GrowthRate.dist_le_iff`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2411_05765

/-- A *growth rate* on a subset `J ⊆ ℝ` is a strictly increasing homeomorphism
`h : J ≃ₜ Set.Ioi (0 : ℝ)`. -/
structure GrowthRate (J : Set ℝ) where
  /-- The underlying homeomorphism from `J` onto `(0, ∞)`. -/
  toHomeomorph : J ≃ₜ Set.Ioi (0 : ℝ)
  /-- Strict monotonicity of `h`. -/
  strictMono' : StrictMono toHomeomorph

attribute [nolint defsWithUnderscore] GrowthRate.toHomeomorph

namespace GrowthRate

variable {J : Set ℝ} (h : GrowthRate J)

/-- Evaluate a growth rate `h` as a positive real number. -/
@[expose, nolint defsWithUnderscore] def val (t : J) : ℝ := (h.toHomeomorph t : ℝ)

/-- Every value `h(t)` is strictly positive. -/
lemma pos (t : J) : 0 < h.val t := (h.toHomeomorph t).2

/-- `h.val` is strictly increasing. -/
lemma strictMono_val : StrictMono h.val := fun _ _ hst ↦ h.strictMono' hst

@[simp]
lemma val_le_iff {s t : J} : h.val s ≤ h.val t ↔ s ≤ t :=
  h.strictMono_val.le_iff_le

@[simp]
lemma val_lt_iff {s t : J} : h.val s < h.val t ↔ s < t :=
  h.strictMono_val.lt_iff_lt

@[simp]
lemma val_inj {s t : J} : h.val s = h.val t ↔ s = t :=
  h.strictMono_val.injective.eq_iff

/-- Inverse `h⁻¹(r)` of `h` evaluated at a positive real `r > 0`. -/
@[expose, nolint defsWithUnderscore] def invReal (r : ℝ) (hr : 0 < r) : J :=
  h.toHomeomorph.symm ⟨r, hr⟩

@[simp]
lemma val_invReal {r : ℝ} (hr : 0 < r) : h.val (h.invReal r hr) = r := by
  simp [val, invReal]

@[simp]
lemma invReal_val (t : J) : h.invReal (h.val t) (h.pos t) = t := by
  apply h.val_inj.mp
  simp

lemma invReal_le_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    h.invReal r₁ hr₁ ≤ h.invReal r₂ hr₂ ↔ r₁ ≤ r₂ := by
  rw [← h.val_le_iff, h.val_invReal, h.val_invReal]

lemma invReal_lt_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    h.invReal r₁ hr₁ < h.invReal r₂ hr₂ ↔ r₁ < r₂ := by
  rw [← h.val_lt_iff, h.val_invReal, h.val_invReal]

lemma continuous_val : Continuous h.val :=
  continuous_subtype_val.comp h.toHomeomorph.continuous

lemma continuous_invReal {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) (hpos : ∀ a, 0 < f a) :
    Continuous fun a ↦ h.invReal (f a) (hpos a) :=
  h.toHomeomorph.symm.continuous.comp (hf.subtype_mk hpos)

/-! ### Group operations on `J` -/

/-- The binary operation `t * s := h⁻¹(h(t) h(s))` on `J`. -/
@[expose, nolint defsWithUnderscore] def mul (t s : J) : J :=
  h.invReal (h.val t * h.val s) (mul_pos (h.pos t) (h.pos s))

/-- The group identity `e_* := h⁻¹(1)` on `J`. -/
@[expose, nolint defsWithUnderscore] def one : J := h.invReal 1 zero_lt_one

/-- The group inverse `t^{*-1} := h⁻¹(1 / h(t))` on `J`. -/
@[expose, nolint defsWithUnderscore] noncomputable def inv (t : J) : J :=
  h.invReal (h.val t)⁻¹ (inv_pos.mpr (h.pos t))

/-- Integer powers `t^{*k} := h⁻¹(h(t)^k)` on `J`. -/
@[expose, nolint defsWithUnderscore] noncomputable def zpow (t : J) (k : ℤ) : J :=
  h.invReal (h.val t ^ k) (zpow_pos (h.pos t) k)

@[simp]
lemma val_mul (t s : J) : h.val (h.mul t s) = h.val t * h.val s := by
  simp [mul]

@[simp]
lemma val_one : h.val h.one = 1 := by
  simp [one]

@[simp]
lemma val_inv (t : J) : h.val (h.inv t) = (h.val t)⁻¹ := by
  simp [inv]

@[simp]
lemma val_zpow (t : J) (k : ℤ) : h.val (h.zpow t k) = h.val t ^ k := by
  simp [zpow]

lemma mul_assoc (a b c : J) : h.mul (h.mul a b) c = h.mul a (h.mul b c) := by
  apply h.val_inj.mp
  simp [_root_.mul_assoc]

lemma mul_comm (a b : J) : h.mul a b = h.mul b a := by
  apply h.val_inj.mp
  simp [_root_.mul_comm]

@[simp]
lemma one_mul (a : J) : h.mul h.one a = a := by
  apply h.val_inj.mp
  simp

@[simp]
lemma mul_one (a : J) : h.mul a h.one = a := by
  apply h.val_inj.mp
  simp

@[simp]
lemma inv_mul_cancel (a : J) : h.mul (h.inv a) a = h.one := by
  apply h.val_inj.mp
  simp [inv_mul_cancel₀ (h.pos a).ne']

@[simp]
lemma mul_inv_cancel (a : J) : h.mul a (h.inv a) = h.one := by
  rw [h.mul_comm, h.inv_mul_cancel]

@[simp]
lemma inv_inv (a : J) : h.inv (h.inv a) = a := by
  apply h.val_inj.mp
  simp

@[simp]
lemma inv_one : h.inv h.one = h.one := by
  apply h.val_inj.mp
  simp

lemma mul_inv_eq (t s : J) :
    h.mul t (h.inv s) = h.invReal (h.val t / h.val s) (div_pos (h.pos t) (h.pos s)) := by
  apply h.val_inj.mp
  simp [div_eq_mul_inv]

lemma inv_mul_inv (t s : J) : h.inv (h.mul t (h.inv s)) = h.mul s (h.inv t) := by
  apply h.val_inj.mp
  simp [_root_.mul_comm]

@[simp]
lemma zpow_zero (t : J) : h.zpow t 0 = h.one := by
  apply h.val_inj.mp
  simp

@[simp]
lemma zpow_one (t : J) : h.zpow t 1 = t := by
  apply h.val_inj.mp
  simp

@[simp]
lemma zpow_neg_one (t : J) : h.zpow t (-1) = h.inv t := by
  apply h.val_inj.mp
  simp

lemma zpow_add (t : J) (m n : ℤ) : h.zpow t (m + n) = h.mul (h.zpow t m) (h.zpow t n) := by
  apply h.val_inj.mp
  simp [zpow_add₀ (h.pos t).ne']

lemma zpow_sub (t : J) (m n : ℤ) : h.zpow t (m - n) = h.mul (h.zpow t m) (h.inv (h.zpow t n)) := by
  apply h.val_inj.mp
  simp [zpow_sub₀ (h.pos t).ne', div_eq_mul_inv]

lemma continuous_mul : Continuous fun p : J × J ↦ h.mul p.1 p.2 :=
  h.continuous_invReal
    ((h.continuous_val.comp continuous_fst).mul (h.continuous_val.comp continuous_snd))
    fun p ↦ mul_pos (h.pos p.1) (h.pos p.2)

lemma continuous_inv : Continuous h.inv :=
  h.continuous_invReal (h.continuous_val.inv₀ fun t ↦ (h.pos t).ne')
    fun t ↦ inv_pos.mpr (h.pos t)

/-! ### Induced order `≤_*`, absolute value `|·|_*`, and distance `d_*` -/

/-- The induced order `s ≤_* t ↔ e_* ≤ t * s^{*-1}` on `J`. -/
@[expose, nolint defsWithUnderscore] def starLE (s t : J) : Prop := h.one ≤ h.mul t (h.inv s)

/-- The induced order `≤_*` coincides with the standard order `≤` on `J`. -/
@[simp]
lemma starLE_iff_le {s t : J} : h.starLE s t ↔ s ≤ t := by
  rw [starLE, ← h.val_le_iff, h.val_one, h.val_mul, h.val_inv, ← div_eq_mul_inv,
    one_le_div (h.pos s), h.val_le_iff]

@[simp]
lemma mul_le_mul_left_iff {s t : J} (u : J) : h.mul u t ≤ h.mul u s ↔ t ≤ s := by
  rw [← h.val_le_iff, ← h.val_le_iff, h.val_mul, h.val_mul,
    mul_le_mul_iff_right₀ (h.pos u)]

@[simp]
lemma mul_le_mul_right_iff {s t : J} (u : J) : h.mul t u ≤ h.mul s u ↔ t ≤ s := by
  rw [h.mul_comm t u, h.mul_comm s u, h.mul_le_mul_left_iff]

@[simp]
lemma mul_lt_mul_left_iff {s t : J} (u : J) : h.mul u t < h.mul u s ↔ t < s := by
  rw [← h.val_lt_iff, ← h.val_lt_iff, h.val_mul, h.val_mul,
    mul_lt_mul_iff_right₀ (h.pos u)]

@[simp]
lemma mul_lt_mul_right_iff {s t : J} (u : J) : h.mul t u < h.mul s u ↔ t < s := by
  rw [h.mul_comm t u, h.mul_comm s u, h.mul_lt_mul_left_iff]

@[simp]
lemma inv_le_inv_iff {s t : J} : h.inv s ≤ h.inv t ↔ t ≤ s := by
  rw [← h.val_le_iff, ← h.val_le_iff, h.val_inv, h.val_inv,
    inv_le_inv₀ (h.pos s) (h.pos t)]

@[simp]
lemma inv_lt_inv_iff {s t : J} : h.inv s < h.inv t ↔ t < s := by
  rw [← h.val_lt_iff, ← h.val_lt_iff, h.val_inv, h.val_inv,
    inv_lt_inv₀ (h.pos s) (h.pos t)]

@[simp]
lemma one_le_mul_inv_iff {s t : J} : h.one ≤ h.mul t (h.inv s) ↔ s ≤ t :=
  h.starLE_iff_le

@[simp]
lemma mul_inv_le_one_iff {s t : J} : h.mul t (h.inv s) ≤ h.one ↔ t ≤ s := by
  rw [← h.val_le_iff, h.val_mul, h.val_inv, h.val_one, ← div_eq_mul_inv,
    div_le_one (h.pos s), h.val_le_iff]

/-- The group absolute value `|t|_*` on `J`. -/
@[expose, nolint defsWithUnderscore] noncomputable def abs (t : J) : J :=
  if h.one ≤ t then t else h.inv t

/-- The group distance `d_*(t, s) := |t * s^{*-1}|_*` on `J`. -/
@[expose, nolint defsWithUnderscore] noncomputable def dist (t s : J) : J :=
  h.abs (h.mul t (h.inv s))

lemma one_le_abs (t : J) : h.one ≤ h.abs t := by
  unfold abs
  split_ifs with ht
  · exact ht
  · rw [← h.inv_one, h.inv_le_inv_iff]
    exact le_of_not_ge ht

lemma le_abs_self (t : J) : t ≤ h.abs t := by
  unfold abs
  split_ifs with ht
  · exact le_rfl
  · push Not at ht
    have h1 : h.one ≤ h.inv t := by
      rw [← h.inv_one, h.inv_le_inv_iff]
      exact ht.le
    exact ht.le.trans h1

lemma inv_le_abs_self (t : J) : h.inv t ≤ h.abs t := by
  unfold abs
  split_ifs with ht
  · have h1 : h.inv t ≤ h.one := by
      rw [← h.inv_one, h.inv_le_inv_iff]
      exact ht
    exact h1.trans ht
  · exact le_rfl

@[simp]
lemma abs_inv (t : J) : h.abs (h.inv t) = h.abs t := by
  unfold abs
  by_cases ht : h.one ≤ t
  · have hinv : h.inv t ≤ h.one := by
      rw [← h.inv_one, h.inv_le_inv_iff]
      exact ht
    by_cases heq : h.one = t
    · simp [← heq]
    · have hlt : h.inv t < h.one := lt_of_le_of_ne hinv fun h' ↦ heq (by
        have := congrArg h.inv h'
        simpa using this.symm)
      simp [ht, not_le.mpr hlt]
  · push Not at ht
    have hinv : h.one ≤ h.inv t := by
      rw [← h.inv_one, h.inv_le_inv_iff]
      exact ht.le
    simp [not_le.mpr ht, hinv]

lemma abs_of_one_le {t : J} (ht : h.one ≤ t) : h.abs t = t :=
  ite_eq_left_iff.mpr fun h' ↦ (h' ht).elim

lemma abs_of_le_one {t : J} (ht : t ≤ h.one) : h.abs t = h.inv t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [abs]
  · simp [abs, not_le.mpr hlt]

lemma abs_le_iff {t L : J} : h.abs t ≤ L ↔ h.inv L ≤ t ∧ t ≤ L := by
  constructor
  · intro hL
    have htL : t ≤ L := (h.le_abs_self t).trans hL
    have hinvL : h.inv L ≤ t := by
      have h1 : h.inv t ≤ L := (h.inv_le_abs_self t).trans hL
      simpa using h.inv_le_inv_iff.mpr h1
    exact ⟨hinvL, htL⟩
  · rintro ⟨h1, h2⟩
    unfold abs
    split_ifs
    · exact h2
    · simpa using h.inv_le_inv_iff.mpr h1

/-- Equation `(2.11)`: `|t * s^{*-1}|_* ≤ L ↔ L^{*-1} ≤ t * s^{*-1} ≤ L`. -/
lemma dist_le_iff {t s L : J} :
    h.dist t s ≤ L ↔ h.inv L ≤ h.mul t (h.inv s) ∧ h.mul t (h.inv s) ≤ L :=
  h.abs_le_iff

lemma dist_le_iff_between {t s L : J} :
    h.dist t s ≤ L ↔ h.mul s (h.inv L) ≤ t ∧ t ≤ h.mul s L := by
  rw [h.dist_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := (h.mul_le_mul_left_iff s).mpr h1
      have hrhs : h.mul s (h.mul t (h.inv s)) = t := by
        rw [h.mul_comm t (h.inv s), ← h.mul_assoc, h.mul_inv_cancel, h.one_mul]
      rwa [hrhs] at this
    · have := (h.mul_le_mul_left_iff s).mpr h2
      have hrhs : h.mul s (h.mul t (h.inv s)) = t := by
        rw [h.mul_comm t (h.inv s), ← h.mul_assoc, h.mul_inv_cancel, h.one_mul]
      rwa [hrhs] at this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := (h.mul_le_mul_left_iff (h.inv s)).mpr h1
      have hlhs : h.mul (h.inv s) (h.mul s (h.inv L)) = h.inv L := by
        rw [← h.mul_assoc, h.inv_mul_cancel, h.one_mul]
      have hrhs : h.mul (h.inv s) t = h.mul t (h.inv s) := h.mul_comm _ _
      rwa [hlhs, hrhs] at this
    · have := (h.mul_le_mul_left_iff (h.inv s)).mpr h2
      have hlhs : h.mul (h.inv s) t = h.mul t (h.inv s) := h.mul_comm _ _
      have hrhs : h.mul (h.inv s) (h.mul s L) = L := by
        rw [← h.mul_assoc, h.inv_mul_cancel, h.one_mul]
      rwa [hlhs, hrhs] at this

lemma abs_mul_le (t s : J) : h.abs (h.mul t s) ≤ h.mul (h.abs t) (h.abs s) := by
  rw [h.abs_le_iff]
  have ht1 : h.inv (h.abs t) ≤ t := by
    simpa using h.inv_le_inv_iff.mpr (h.inv_le_abs_self t)
  have ht2 : t ≤ h.abs t := h.le_abs_self t
  have hs1 : h.inv (h.abs s) ≤ s := by
    simpa using h.inv_le_inv_iff.mpr (h.inv_le_abs_self s)
  have hs2 : s ≤ h.abs s := h.le_abs_self s
  have hinv_prod :
      h.inv (h.mul (h.abs t) (h.abs s)) =
        h.mul (h.inv (h.abs t)) (h.inv (h.abs s)) := by
    apply h.val_inj.mp
    simp [_root_.mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hinv_prod]
    exact ((h.mul_le_mul_left_iff (h.inv (h.abs t))).mpr hs1).trans
      ((h.mul_le_mul_right_iff s).mpr ht1)
  · exact ((h.mul_le_mul_right_iff s).mpr ht2).trans
      ((h.mul_le_mul_left_iff (h.abs t)).mpr hs2)

lemma dist_self (t : J) : h.dist t t = h.one := by
  simp [dist, abs]

lemma dist_comm (t s : J) : h.dist t s = h.dist s t := by
  rw [dist, dist, ← h.inv_mul_inv, h.abs_inv]

lemma dist_of_le {s t : J} (hst : s ≤ t) : h.dist t s = h.mul t (h.inv s) :=
  h.abs_of_one_le (h.one_le_mul_inv_iff.mpr hst)

lemma dist_of_ge {s t : J} (hts : t ≤ s) : h.dist t s = h.mul s (h.inv t) := by
  rw [h.dist_comm]
  exact h.dist_of_le hts

/-! ### Asymptotics and dyadic-style integer-power partitions -/

/-- Along the `atTop` filter on `J`, `h(t) → +∞`. -/
lemma tendsto_val_atTop :
    Tendsto h.val atTop atTop := by
  have : Nonempty J := ⟨h.one⟩
  rw [tendsto_atTop]
  intro B
  let r : ℝ := max B 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let t₀ : J := h.invReal r hr
  refine eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩
  calc B ≤ r := le_max_left B 1
    _ = h.val t₀ := (h.val_invReal hr).symm
    _ ≤ h.val t := h.val_le_iff.mpr ht

/-- For `T > e_*` and `s ≤ t` in `J`, there exists a unique `n : ℕ` such that
`s * T^{*n} ≤ t < s * T^{*(n+1)}`. -/
lemma exists_zpow_partition {T s t : J} (hT : h.one < T) (hst : s ≤ t) :
    ∃ n : ℕ, h.mul s (h.zpow T n) ≤ t ∧ t < h.mul s (h.zpow T (n + 1)) := by
  have hT_gt1 : 1 < h.val T := by
    rw [← h.val_one, h.val_lt_iff]
    exact hT
  have hlogT : 0 < Real.log (h.val T) := Real.log_pos hT_gt1
  have hratio_ge1 : 1 ≤ h.val t / h.val s :=
    (one_le_div (h.pos s)).mpr (h.val_le_iff.mpr hst)
  have hlog_nonneg : 0 ≤ Real.log (h.val t / h.val s) := Real.log_nonneg hratio_ge1
  let q : ℝ := Real.log (h.val t / h.val s) / Real.log (h.val T)
  have hq_nonneg : 0 ≤ q := div_nonneg hlog_nonneg hlogT.le
  let n : ℕ := ⌊q⌋₊
  have hn_le : (n : ℝ) ≤ q := Nat.floor_le hq_nonneg
  have hlt_n1 : q < (n : ℝ) + 1 := Nat.lt_floor_add_one q
  refine ⟨n, ?_, ?_⟩
  · rw [← h.val_le_iff, h.val_mul, h.val_zpow, zpow_natCast]
    have h1 : (n : ℝ) * Real.log (h.val T) ≤ Real.log (h.val t / h.val s) :=
      (le_div_iff₀ hlogT).mp hn_le
    have h2 : Real.exp ((n : ℝ) * Real.log (h.val T)) ≤ Real.exp (Real.log (h.val t / h.val s)) :=
      Real.exp_le_exp.mpr h1
    rw [Real.exp_nat_mul, Real.exp_log (h.pos T),
      Real.exp_log (div_pos (h.pos t) (h.pos s))] at h2
    have h3 := (le_div_iff₀ (h.pos s)).mp h2
    rwa [_root_.mul_comm] at h3
  · rw [← h.val_lt_iff, h.val_mul, h.val_zpow]
    have h1 : Real.log (h.val t / h.val s) < ((n : ℝ) + 1) * Real.log (h.val T) :=
      (div_lt_iff₀ hlogT).mp hlt_n1
    have h2 : Real.exp (Real.log (h.val t / h.val s)) <
        Real.exp (((n : ℝ) + 1) * Real.log (h.val T)) :=
      Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (div_pos (h.pos t) (h.pos s)), ← Nat.cast_add_one,
      Real.exp_nat_mul, Real.exp_log (h.pos T), ← zpow_natCast] at h2
    have h3 := (div_lt_iff₀ (h.pos s)).mp h2
    rwa [_root_.mul_comm] at h3

end GrowthRate

/-- Wrapper type equipping `(J, *)` with canonical `CommGroup`, `LinearOrder`,
`IsOrderedMonoid`, and `IsTopologicalGroup` instances. -/
@[ext]
structure GrowthGroup {J : Set ℝ} (h : GrowthRate J) where
  /-- The underlying element of `J`. -/
  val : J

attribute [nolint defsWithUnderscore] GrowthGroup.val

namespace GrowthGroup

variable {J : Set ℝ} {h : GrowthRate J}

@[nolint defsWithUnderscore]
noncomputable instance : CommGroup (GrowthGroup h) where
  mul a b := ⟨h.mul a.val b.val⟩
  mul_assoc a b c := GrowthGroup.ext (h.mul_assoc a.val b.val c.val)
  one := ⟨h.one⟩
  one_mul a := GrowthGroup.ext (h.one_mul a.val)
  mul_one a := GrowthGroup.ext (h.mul_one a.val)
  inv a := ⟨h.inv a.val⟩
  inv_mul_cancel a := GrowthGroup.ext (h.inv_mul_cancel a.val)
  mul_comm a b := GrowthGroup.ext (h.mul_comm a.val b.val)

@[nolint defsWithUnderscore]
noncomputable instance : LinearOrder (GrowthGroup h) :=
  LinearOrder.lift' GrowthGroup.val fun _ _ ↦ GrowthGroup.ext

instance : IsOrderedMonoid (GrowthGroup h) where
  mul_le_mul_left a b hab c := by
    change h.mul a.val c.val ≤ h.mul b.val c.val
    exact (h.mul_le_mul_right_iff c.val).mpr hab

@[nolint defsWithUnderscore]
instance : TopologicalSpace (GrowthGroup h) :=
  TopologicalSpace.induced GrowthGroup.val inferInstance

instance : IsTopologicalGroup (GrowthGroup h) where
  continuous_mul := by
    rw [continuous_induced_rng]
    have hdom : Continuous (GrowthGroup.val (h := h)) := continuous_induced_dom
    exact h.continuous_mul.comp ((hdom.comp continuous_fst).prodMk (hdom.comp continuous_snd))
  continuous_inv := by
    rw [continuous_induced_rng]
    exact h.continuous_inv.comp (continuous_induced_dom (f := GrowthGroup.val (h := h)))

end GrowthGroup

end Papers.arxiv_2411_05765
