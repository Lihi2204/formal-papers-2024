module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# The Moore Interval `[0, n]` and Permutahedron Cube `[0, 1] × ⋯ × [0, n]`

Formalizes the compact real interval `[0, n]` parametrizing cubical Moore paths of integer length
`n` and the product cube `[0, 1] × [0, 2] × ⋯ × [0, n]` from Part I and the Interlude of
Kolomatskaia, *You Wouldn't Permutahedron* (`arXiv:2407.10891`).

## Main declarations

* `MooreInterval`: the compact real interval `[0, n]` (`Set.Icc (0 : ℝ) (n : ℝ)`).
* `MooreInterval.zero`, `MooreInterval.last`, `MooreInterval.rev`: endpoints and time reversal.
* `MooreInterval.leftProj`, `MooreInterval.rightProj`, `MooreInterval.inl`, `MooreInterval.inr`:
  clamping, shifting, and interval embeddings for Moore path concatenation.
* `MooreInterval.toNNReal`, `MooreInterval.clampNNReal`: bridges to `ℝ≥0` for `TauCeti.MoorePath`.
* `MooreInterval.castHomeomorph`: homeomorphism `[0, n] ≃ₜ [0, m]` induced by `n = m`.
* `MooreCube`: the `n`-cube `[0, 1] × [0, 2] × ⋯ × [0, n]`.

## Source correspondence

* Part I (`main.tex`, lines 386, 411) and Interlude (`main.tex`, lines 593–595):
  `MooreInterval`, `MooreCube`, and concatenation interval maps.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

public noncomputable section

open scoped NNReal Topology

/-! ### The Moore interval `[0, n]` -/

/-- The compact real interval `[0, n]` parametrizing cubical Moore paths of integer length `n`. -/
@[expose] def MooreInterval (n : ℕ) : Type :=
  Set.Icc (0 : ℝ) (n : ℝ)

namespace MooreInterval

section Basic

variable {n m : ℕ}

/-- Subspace topology on `[0, n]` inherited from `ℝ`. -/
instance instTopologicalSpace (n : ℕ) : TopologicalSpace (MooreInterval n) :=
  inferInstanceAs (TopologicalSpace (Set.Icc (0 : ℝ) (n : ℝ)))

/-- Linear order on `[0, n]` inherited from `ℝ`. -/
instance instLinearOrder (n : ℕ) : LinearOrder (MooreInterval n) :=
  inferInstanceAs (LinearOrder (Set.Icc (0 : ℝ) (n : ℝ)))

/-- Compactness of `[0, n]`. -/
instance instCompactSpace (n : ℕ) : CompactSpace (MooreInterval n) :=
  inferInstanceAs (CompactSpace (Set.Icc (0 : ℝ) (n : ℝ)))

/-- Hausdorff property of `[0, n]`. -/
instance instT2Space (n : ℕ) : T2Space (MooreInterval n) :=
  inferInstanceAs (T2Space (Set.Icc (0 : ℝ) (n : ℝ)))

/-- Local compactness of `[0, n]`, enabling exponential-law currying for `C(MooreInterval n, X)`. -/
instance instLocallyCompactSpace (n : ℕ) : LocallyCompactSpace (MooreInterval n) :=
  inferInstanceAs (LocallyCompactSpace (Set.Icc (0 : ℝ) (n : ℝ)))

/-- Underlying real value of a point in `MooreInterval n`. -/
@[expose] def toReal (t : MooreInterval n) : ℝ := Subtype.val t

/-- Coercion from `MooreInterval n` to `ℝ`. -/
instance instCoeOut (n : ℕ) : CoeOut (MooreInterval n) ℝ := ⟨toReal⟩

@[ext] theorem ext {s t : MooreInterval n} (h : (s : ℝ) = (t : ℝ)) : s = t := Subtype.ext h

/-- Constructing an element of `MooreInterval n` from a real number in `[0, n]`. -/
def mkReal (x : ℝ) (hx₀ : 0 ≤ x) (hxn : x ≤ (n : ℝ)) : MooreInterval n := ⟨x, ⟨hx₀, hxn⟩⟩

theorem mkReal_def (x : ℝ) (hx₀ : 0 ≤ x) (hxn : x ≤ (n : ℝ)) :
    mkReal x hx₀ hxn = ⟨x, ⟨hx₀, hxn⟩⟩ := by rfl

@[simp, grind =] theorem coe_mkReal (x : ℝ) (hx₀ : 0 ≤ x) (hxn : x ≤ (n : ℝ)) :
    ((mkReal x hx₀ hxn : MooreInterval n) : ℝ) = x := by rfl

/-- Every point of `MooreInterval n` is nonnegative. -/
theorem nonneg (t : MooreInterval n) : (0 : ℝ) ≤ (t : ℝ) := t.2.1

/-- Every point of `MooreInterval n` is bounded above by `n`. -/
theorem le_natCast (t : MooreInterval n) : (t : ℝ) ≤ (n : ℝ) := t.2.2

/-- Every point of `MooreInterval n` lies in `Set.Icc (0 : ℝ) (n : ℝ)`. -/
theorem mem_Icc (t : MooreInterval n) : (t : ℝ) ∈ Set.Icc (0 : ℝ) (n : ℝ) := t.2

@[fun_prop] theorem continuous_coe : Continuous (fun t : MooreInterval n ↦ (t : ℝ)) :=
  continuous_subtype_val

/-- The left endpoint `0` of `MooreInterval n`. -/
def zero (n : ℕ) : MooreInterval n := ⟨0, Set.left_mem_Icc.2 (Nat.cast_nonneg n)⟩

/-- The right endpoint `n` of `MooreInterval n`. -/
def last (n : ℕ) : MooreInterval n := ⟨(n : ℝ), Set.right_mem_Icc.2 (Nat.cast_nonneg n)⟩

/-- Default inhabitant `0` of `MooreInterval n`. -/
instance instInhabited (n : ℕ) : Inhabited (MooreInterval n) := ⟨zero n⟩

theorem zero_def (n : ℕ) : zero n = ⟨0, Set.left_mem_Icc.2 (Nat.cast_nonneg n)⟩ := by rfl

theorem last_def (n : ℕ) : last n = ⟨(n : ℝ), Set.right_mem_Icc.2 (Nat.cast_nonneg n)⟩ := by rfl

@[simp, grind =] theorem coe_zero (n : ℕ) : ((zero n : MooreInterval n) : ℝ) = 0 := by rfl

@[simp, grind =] theorem coe_last (n : ℕ) : ((last n : MooreInterval n) : ℝ) = (n : ℝ) := by rfl

/-- `MooreInterval 0` is a subsingleton `{0}`. -/
instance instSubsingletonZero : Subsingleton (MooreInterval 0) where
  allEq s t := ext <| by
    have hs0 : (s : ℝ) ≤ 0 := by simpa using s.le_natCast
    have ht0 : (t : ℝ) ≤ 0 := by simpa using t.le_natCast
    exact le_antisymm (hs0.trans t.nonneg) (ht0.trans s.nonneg)

/-- Every point of `MooreInterval 0` equals `zero 0`. -/
theorem eq_zero_of_zero (t : MooreInterval 0) : t = zero 0 := Subsingleton.elim t (zero 0)

/-- Time-reversal `t ↦ n - t` on `MooreInterval n`. -/
def rev (t : MooreInterval n) : MooreInterval n :=
  ⟨(n : ℝ) - (t : ℝ), ⟨sub_nonneg.2 t.le_natCast, sub_le_self _ t.nonneg⟩⟩

theorem rev_def (t : MooreInterval n) :
    rev t = ⟨(n : ℝ) - (t : ℝ), ⟨sub_nonneg.2 t.le_natCast, sub_le_self _ t.nonneg⟩⟩ := by rfl

@[simp, grind =] theorem coe_rev (t : MooreInterval n) :
    ((rev t : MooreInterval n) : ℝ) = (n : ℝ) - (t : ℝ) := by rfl

@[simp, grind =] theorem rev_rev (t : MooreInterval n) : rev (rev t) = t := by
  ext; simp

@[simp, grind =] theorem rev_zero (n : ℕ) : rev (zero n) = last n := by
  ext; simp

@[simp, grind =] theorem rev_last (n : ℕ) : rev (last n) = zero n := by
  ext; simp

@[fun_prop] theorem continuous_rev : Continuous (rev : MooreInterval n → MooreInterval n) :=
  (continuous_const.sub continuous_coe).subtype_mk _

/-- Clamping `[0, n + m] → [0, n]` onto the first segment via `min t n`. -/
def leftProj (n m : ℕ) (t : MooreInterval (n + m)) : MooreInterval n :=
  ⟨min (t : ℝ) (n : ℝ), ⟨le_min t.nonneg (Nat.cast_nonneg n), min_le_right _ _⟩⟩

theorem leftProj_def (n m : ℕ) (t : MooreInterval (n + m)) :
    leftProj n m t =
      ⟨min (t : ℝ) (n : ℝ), ⟨le_min t.nonneg (Nat.cast_nonneg n), min_le_right _ _⟩⟩ := by rfl

@[simp, grind =] theorem coe_leftProj (n m : ℕ) (t : MooreInterval (n + m)) :
    ((leftProj n m t : MooreInterval n) : ℝ) = min (t : ℝ) (n : ℝ) := by rfl

@[simp, grind =] theorem leftProj_zero (n m : ℕ) : leftProj n m (zero (n + m)) = zero n := by
  ext; simp

theorem leftProj_of_le {t : MooreInterval (n + m)} (ht : (t : ℝ) ≤ (n : ℝ)) :
    leftProj n m t = mkReal (t : ℝ) t.nonneg ht := ext (by simp [min_eq_left ht])

theorem leftProj_of_ge {t : MooreInterval (n + m)} (ht : (n : ℝ) ≤ (t : ℝ)) :
    leftProj n m t = last n := ext (by simp [min_eq_right ht])

@[fun_prop] theorem continuous_leftProj (n m : ℕ) : Continuous (leftProj n m) :=
  (continuous_coe.min continuous_const).subtype_mk _

/-- Shifting and clamping `[0, n + m] → [0, m]` onto the second segment via `max (t - n) 0`. -/
def rightProj (n m : ℕ) (t : MooreInterval (n + m)) : MooreInterval m :=
  ⟨max ((t : ℝ) - (n : ℝ)) 0, ⟨le_max_right _ _, max_le (by
    have h := t.le_natCast; push_cast at h; linarith) (Nat.cast_nonneg m)⟩⟩

theorem rightProj_def (n m : ℕ) (t : MooreInterval (n + m)) :
    rightProj n m t = ⟨max ((t : ℝ) - (n : ℝ)) 0, ⟨le_max_right _ _, max_le (by
      have h := t.le_natCast; push_cast at h; linarith) (Nat.cast_nonneg m)⟩⟩ := by rfl

@[simp, grind =] theorem coe_rightProj (n m : ℕ) (t : MooreInterval (n + m)) :
    ((rightProj n m t : MooreInterval m) : ℝ) = max ((t : ℝ) - (n : ℝ)) 0 := by rfl

@[simp, grind =] theorem rightProj_last (n m : ℕ) : rightProj n m (last (n + m)) = last m := by
  ext; simp

theorem rightProj_of_le {t : MooreInterval (n + m)} (ht : (t : ℝ) ≤ (n : ℝ)) :
    rightProj n m t = zero m := ext (by simp [max_eq_right (sub_nonpos.2 ht)])

theorem rightProj_of_ge {t : MooreInterval (n + m)} (ht : (n : ℝ) ≤ (t : ℝ)) :
    rightProj n m t = mkReal ((t : ℝ) - (n : ℝ)) (sub_nonneg.2 ht) (by
      have h := t.le_natCast; push_cast at h; linarith) :=
  ext (by simp [max_eq_left (sub_nonneg.2 ht)])

@[fun_prop] theorem continuous_rightProj (n m : ℕ) : Continuous (rightProj n m) :=
  ((continuous_coe.sub continuous_const).max continuous_const).subtype_mk _

/-- Embedding `[0, n]` into `[0, n + m]` as `[0, n]`. -/
def inl (n m : ℕ) (t : MooreInterval n) : MooreInterval (n + m) :=
  ⟨(t : ℝ), ⟨t.nonneg, t.le_natCast.trans (by exact_mod_cast Nat.le_add_right n m)⟩⟩

theorem inl_def (n m : ℕ) (t : MooreInterval n) :
    inl n m t =
      ⟨(t : ℝ), ⟨t.nonneg, t.le_natCast.trans (by exact_mod_cast Nat.le_add_right n m)⟩⟩ := by rfl

@[simp, grind =] theorem coe_inl (n m : ℕ) (t : MooreInterval n) :
    ((inl n m t : MooreInterval (n + m)) : ℝ) = (t : ℝ) := by rfl

@[fun_prop] theorem continuous_inl (n m : ℕ) : Continuous (inl n m) :=
  continuous_coe.subtype_mk _

/-- Embedding `[0, m]` into `[0, n + m]` as `[n, n + m]` via `t ↦ n + t`. -/
def inr (n m : ℕ) (t : MooreInterval m) : MooreInterval (n + m) :=
  ⟨(n : ℝ) + (t : ℝ), ⟨add_nonneg (Nat.cast_nonneg n) t.nonneg, by
    have h := t.le_natCast; push_cast; linarith⟩⟩

theorem inr_def (n m : ℕ) (t : MooreInterval m) :
    inr n m t = ⟨(n : ℝ) + (t : ℝ), ⟨add_nonneg (Nat.cast_nonneg n) t.nonneg, by
      have h := t.le_natCast; push_cast; linarith⟩⟩ := by rfl

@[simp, grind =] theorem coe_inr (n m : ℕ) (t : MooreInterval m) :
    ((inr n m t : MooreInterval (n + m)) : ℝ) = (n : ℝ) + (t : ℝ) := by rfl

@[fun_prop] theorem continuous_inr (n m : ℕ) : Continuous (inr n m) :=
  (continuous_const.add continuous_coe).subtype_mk _

@[simp, grind =] theorem leftProj_inl (n m : ℕ) (t : MooreInterval n) :
    leftProj n m (inl n m t) = t := ext (by simp [min_eq_left t.le_natCast])

@[simp, grind =] theorem rightProj_inr (n m : ℕ) (t : MooreInterval m) :
    rightProj n m (inr n m t) = t := by ext; simp [t.nonneg]

/-- Viewing a time `t ∈ [0, n]` as a nonnegative real `ℝ≥0`. -/
def toNNReal (t : MooreInterval n) : ℝ≥0 := ⟨(t : ℝ), t.nonneg⟩

theorem toNNReal_def (t : MooreInterval n) : toNNReal t = ⟨(t : ℝ), t.nonneg⟩ := by rfl

@[simp, grind =] theorem coe_toNNReal (t : MooreInterval n) :
    ((toNNReal t : ℝ≥0) : ℝ) = (t : ℝ) := by rfl

@[simp, grind =] theorem toNNReal_zero (n : ℕ) : toNNReal (zero n) = 0 := by ext; simp

@[simp, grind =] theorem toNNReal_last (n : ℕ) : toNNReal (last n) = (n : ℝ≥0) := by ext; simp

theorem toNNReal_le_natCast (t : MooreInterval n) : toNNReal t ≤ (n : ℝ≥0) := t.le_natCast

@[fun_prop] theorem continuous_toNNReal : Continuous (toNNReal : MooreInterval n → ℝ≥0) :=
  continuous_coe.subtype_mk _

/-- Clamping a nonnegative real `t : ℝ≥0` into `MooreInterval n` via `min t n`. -/
def clampNNReal (n : ℕ) (t : ℝ≥0) : MooreInterval n :=
  ⟨min (t : ℝ) (n : ℝ), ⟨le_min t.2 (Nat.cast_nonneg n), min_le_right _ _⟩⟩

theorem clampNNReal_def (n : ℕ) (t : ℝ≥0) :
    clampNNReal n t =
      ⟨min (t : ℝ) (n : ℝ), ⟨le_min t.2 (Nat.cast_nonneg n), min_le_right _ _⟩⟩ := by rfl

@[simp, grind =] theorem coe_clampNNReal (n : ℕ) (t : ℝ≥0) :
    ((clampNNReal n t : MooreInterval n) : ℝ) = min (t : ℝ) (n : ℝ) := by rfl

@[simp, grind =] theorem clampNNReal_zero (n : ℕ) : clampNNReal n 0 = zero n := by ext; simp

@[simp, grind =] theorem clampNNReal_of_ge {t : ℝ≥0} (ht : (n : ℝ≥0) ≤ t) :
    clampNNReal n t = last n := ext (by simp [min_eq_right (by exact_mod_cast ht : (n : ℝ) ≤ t)])

@[simp, grind =] theorem clampNNReal_toNNReal (t : MooreInterval n) :
    clampNNReal n (toNNReal t) = t := ext (by simp [min_eq_left t.le_natCast])

@[simp, grind =] theorem toNNReal_clampNNReal (n : ℕ) (t : ℝ≥0) :
    toNNReal (clampNNReal n t) = min t (n : ℝ≥0) := by ext; simp

@[fun_prop] theorem continuous_clampNNReal (n : ℕ) : Continuous (clampNNReal n) :=
  (NNReal.continuous_coe.min continuous_const).subtype_mk _

/-- Homeomorphism between `MooreInterval n` and `MooreInterval m` induced by `n = m`. -/
def castHomeomorph (h : n = m) : MooreInterval n ≃ₜ MooreInterval m where
  toFun t := ⟨(t : ℝ), ⟨t.nonneg, h ▸ t.le_natCast⟩⟩
  invFun t := ⟨(t : ℝ), ⟨t.nonneg, h.symm ▸ t.le_natCast⟩⟩
  left_inv _ := ext rfl
  right_inv _ := ext rfl
  continuous_toFun := continuous_coe.subtype_mk _
  continuous_invFun := continuous_coe.subtype_mk _

@[simp, grind =] theorem coe_castHomeomorph (h : n = m) (t : MooreInterval n) :
    ((castHomeomorph h t : MooreInterval m) : ℝ) = (t : ℝ) := by rfl

@[simp, grind =] theorem castHomeomorph_symm (h : n = m) :
    (castHomeomorph h).symm = castHomeomorph h.symm := by ext; rfl

@[simp, grind =] theorem castHomeomorph_zero (h : n = m) :
    castHomeomorph h (zero n) = zero m := by ext; simp

@[simp, grind =] theorem castHomeomorph_last (h : n = m) :
    castHomeomorph h (last n) = last m := by ext; simp [h]

end Basic

end MooreInterval

/-- The `n`-dimensional permutahedron cube `[0, 1] × [0, 2] × ⋯ × [0, n]` equipped with the
product topology. -/
abbrev MooreCube (n : ℕ) : Type :=
  (i : Fin n) → MooreInterval (i.val + 1)

end

end Papers.arxiv_2407_10891
