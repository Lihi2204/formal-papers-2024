module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import PaperLib.ModelTheory.Saturation.Defs
public import Papers.arxiv_2411_18181.StrictOrderDefs
public import Papers.arxiv_2411_18181.SystemicDefs

import PaperLib.ModelTheory.Saturation.Basic
import all Papers.arxiv_2411_18181.SystemicDefs

/-!
# $m$-Indistinguishability, Finite Boundaries, and $\aleph_0$-Saturation of `ℚ ×ₗ ℤ`

Formalizes the $m$-distance and $m$-indistinguishability machinery on `ℤ` and `ℚ ×ₗ ℤ`, the
back-and-forth equivalence up to quantifier depth via `boundSeq`, the finite boundary theorem
(Lemma 3 `m`), the elementary embedding `(ℤ, <) ↪ₑ (ℚ ×ₗ ℤ, <)`, and the $\aleph_0$-saturation
of `(ℚ ×ₗ ℤ, <)` from Semenov and Soprunov (`arXiv:2411.18181`).

## Main declarations

- `qzDiff`, `qzAbsDiff`: signed vertical difference in `Option ℤ` and extended absolute distance
  in `ℕ∞` on `ℚ ×ₗ ℤ`.
- `intIndist`, `qzIndist`: $m$-indistinguishability of finite tuples on `ℤ` and `ℚ ×ₗ ℤ`, with
  monotonicity, symmetry, and full shift extension (`exists_shift_of_forall_qzIndist`).
- `IsBoundary`, `IsIntBoundary`, `boundSeq`, `formulaDepth`: finite boundary predicates,
  inductive depth bound `boundSeq`, and quantifier depth of bounded formulas.
- `qzIndist_extend_fst_zero`, `qzIndist_extend`, `intIndist_extend`, `realize_iff_of_indist`,
  `realize_boundedFormula_int_qz_iff_of_qzIndist`, `realize_int_iff_of_intIndist`: direct
  one-step back-and-forth extensions and realization invariance.
- `lemma3_m`, `lemma3_m_int`, `intToQZ`, `qz_isLambdaSaturated_aleph0`: every `∅`-definable
  relation has a finite boundary, `intToQZ` is an elementary embedding, and `(ℚ ×ₗ ℤ, <)` is
  $\aleph_0$-saturated.

## Source correspondence

- `main.tex:152-155`: `(ℚ ×ₗ ℤ, <)` as an $\aleph_0$-saturated elementary extension of `(ℤ, <)`.
- `main.tex:322-360`: $m$-distance, $m$-indistinguishability, properties (i)-(ii), and Lemma 3
  `m`.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2411_18181

open FirstOrder FirstOrder.Language Set

universe u v

/-! ### 1. $m$-Distance and $m$-Indistinguishability -/

section Indistinguishability

/-- Signed vertical difference on `ℚ ×ₗ ℤ`, returning `none` (`∞`) when `x` and `y` lie on
different verticals and `some (qzSnd x - qzSnd y)` when they lie on the same vertical. -/
def qzDiff (x y : ℚ ×ₗ ℤ) : Option ℤ :=
  if qzFst x = qzFst y then some (qzSnd x - qzSnd y) else none

/-- Unfolding lemma for `qzDiff`. -/
lemma qzDiff_def (x y : ℚ ×ₗ ℤ) :
    qzDiff x y = if qzFst x = qzFst y then some (qzSnd x - qzSnd y) else none := by
  rw [qzDiff]

/-- Characterization of `qzDiff x y = some d`. -/
@[simp] theorem qzDiff_eq_some_iff {x y : ℚ ×ₗ ℤ} {d : ℤ} :
    qzDiff x y = some d ↔ qzFst x = qzFst y ∧ qzSnd x - qzSnd y = d := by
  rw [qzDiff_def]
  split_ifs with h <;> simp [h]

/-- Characterization of `qzDiff x y = none`. -/
@[simp] theorem qzDiff_eq_none_iff {x y : ℚ ×ₗ ℤ} :
    qzDiff x y = none ↔ qzFst x ≠ qzFst y := by
  rw [qzDiff_def]
  split_ifs with h <;> simp [h]

/-- Self-difference in `qzDiff` is `some 0`. -/
@[simp] theorem qzDiff_self (x : ℚ ×ₗ ℤ) : qzDiff x x = some 0 := by
  simp [qzDiff_eq_some_iff]

/-- Signed difference between two points on vertical `0`. -/
@[simp] theorem qzDiff_qzMk_zero (z₁ z₂ : ℤ) :
    qzDiff (qzMk 0 z₁) (qzMk 0 z₂) = some (z₁ - z₂) := by
  simp [qzDiff_eq_some_iff]

private lemma qzDiff_symm_eq {x y u v : ℚ ×ₗ ℤ} (h : qzDiff x y = qzDiff u v) :
    qzDiff y x = qzDiff v u := by
  cases hx : qzDiff x y with
  | none =>
    rw [hx] at h
    rw [qzDiff_eq_none_iff.mpr (qzDiff_eq_none_iff.mp hx).symm,
      qzDiff_eq_none_iff.mpr (qzDiff_eq_none_iff.mp h.symm).symm]
  | some d =>
    rw [hx] at h
    obtain ⟨hfx, hdx⟩ := qzDiff_eq_some_iff.mp hx
    obtain ⟨hfu, hdu⟩ := qzDiff_eq_some_iff.mp h.symm
    rw [qzDiff_eq_some_iff.mpr ⟨hfx.symm, rfl⟩,
      qzDiff_eq_some_iff.mpr ⟨hfu.symm, show qzSnd v - qzSnd u = qzSnd y - qzSnd x by omega⟩]

/-- Extended absolute vertical distance `|x - y|` on `ℚ ×ₗ ℤ` taking values in `ℕ∞`. -/
def qzAbsDiff (x y : ℚ ×ₗ ℤ) : ℕ∞ :=
  if qzFst x = qzFst y then ↑(Int.natAbs (qzSnd x - qzSnd y)) else ⊤

/-- Unfolding lemma for `qzAbsDiff`. -/
lemma qzAbsDiff_def (x y : ℚ ×ₗ ℤ) :
    qzAbsDiff x y =
      if qzFst x = qzFst y then ↑(Int.natAbs (qzSnd x - qzSnd y)) else ⊤ := by
  rw [qzAbsDiff]

/-- Self-distance in `qzAbsDiff` is `0`. -/
@[simp] theorem qzAbsDiff_self (x : ℚ ×ₗ ℤ) : qzAbsDiff x x = 0 := by
  simp [qzAbsDiff_def]

/-- Symmetry of `qzAbsDiff`. -/
theorem qzAbsDiff_symm (x y : ℚ ×ₗ ℤ) : qzAbsDiff x y = qzAbsDiff y x := by
  rw [qzAbsDiff_def, qzAbsDiff_def]
  split_ifs with h1 h2 h2
  · have h : (qzSnd x - qzSnd y).natAbs = (qzSnd y - qzSnd x).natAbs := by omega
    rw [h]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Characterization of `qzAbsDiff x y ≤ m` for `m : ℕ`. -/
@[simp] theorem qzAbsDiff_le_coe_iff {x y : ℚ ×ₗ ℤ} {m : ℕ} :
    qzAbsDiff x y ≤ m ↔ qzFst x = qzFst y ∧ Int.natAbs (qzSnd x - qzSnd y) ≤ m := by
  rw [qzAbsDiff_def]
  split_ifs with h <;> simp [h]

/-- Characterization of `qzAbsDiff x y = ⊤`. -/
@[simp] theorem qzAbsDiff_eq_top_iff {x y : ℚ ×ₗ ℤ} :
    qzAbsDiff x y = ⊤ ↔ qzFst x ≠ qzFst y := by
  rw [qzAbsDiff_def]
  split_ifs with h <;> simp [h]

/-- Absolute vertical distance between two points on vertical `0`. -/
@[simp] theorem qzAbsDiff_qzMk_zero (z₁ z₂ : ℤ) :
    qzAbsDiff (qzMk 0 z₁) (qzMk 0 z₂) = ↑(Int.natAbs (z₁ - z₂)) := by
  simp [qzAbsDiff_def]

private lemma qzAbsDiff_eq_of_qzDiff_eq {x y u v : ℚ ×ₗ ℤ}
    (h : qzDiff x y = qzDiff u v) : qzAbsDiff x y = qzAbsDiff u v := by
  cases hx : qzDiff x y with
  | none =>
    rw [hx] at h
    rw [qzAbsDiff_eq_top_iff.mpr (qzDiff_eq_none_iff.mp hx),
      qzAbsDiff_eq_top_iff.mpr (qzDiff_eq_none_iff.mp h.symm)]
  | some d =>
    rw [hx] at h
    obtain ⟨hfx, hdx⟩ := qzDiff_eq_some_iff.mp hx
    obtain ⟨hfu, hdu⟩ := qzDiff_eq_some_iff.mp h.symm
    rw [qzAbsDiff_def, ite_eq_left hfx, qzAbsDiff_def, ite_eq_left hfu, hdx, hdu]

/-- $m$-indistinguishability of $n$-tuples on `ℤ`. -/
def intIndist (m : ℕ) {n : ℕ} (a b : Fin n → ℤ) : Prop :=
  ∀ i j : Fin n, (a i < a j ↔ b i < b j) ∧
    ((Int.natAbs (a i - a j) ≤ m ∨ Int.natAbs (b i - b j) ≤ m) → a i - a j = b i - b j)

/-- Unfolding lemma for `intIndist`. -/
lemma intIndist_def (m : ℕ) {n : ℕ} (a b : Fin n → ℤ) :
    intIndist m a b = (∀ i j : Fin n, (a i < a j ↔ b i < b j) ∧
      ((Int.natAbs (a i - a j) ≤ m ∨ Int.natAbs (b i - b j) ≤ m) →
        a i - a j = b i - b j)) := by
  rw [intIndist]

/-- Characterization of `intIndist`. -/
theorem intIndist_iff {m n : ℕ} {a b : Fin n → ℤ} :
    intIndist m a b ↔ ∀ i j : Fin n, (a i < a j ↔ b i < b j) ∧
      ((Int.natAbs (a i - a j) ≤ m ∨ Int.natAbs (b i - b j) ≤ m) →
        a i - a j = b i - b j) := by
  rw [intIndist_def]

/-- Reflexivity of `intIndist`. -/
@[refl] theorem intIndist_refl (m : ℕ) {n : ℕ} (a : Fin n → ℤ) : intIndist m a a :=
  intIndist_iff.mpr fun _ _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

/-- Symmetry of `intIndist`. -/
@[symm] theorem intIndist_symm {m n : ℕ} {a b : Fin n → ℤ} (h : intIndist m a b) :
    intIndist m b a :=
  intIndist_iff.mpr fun i j ↦
    ⟨(intIndist_iff.mp h i j).1.symm, fun hor ↦ ((intIndist_iff.mp h i j).2 hor.symm).symm⟩

/-- Property (i) on `ℤ`: $m$-indistinguishability implies $k$-indistinguishability for $k \le m$.
-/
theorem intIndist_mono {k m n : ℕ} {a b : Fin n → ℤ} (hkm : k ≤ m) (h : intIndist m a b) :
    intIndist k a b :=
  intIndist_iff.mpr fun i j ↦
    ⟨(intIndist_iff.mp h i j).1, fun hor ↦
      (intIndist_iff.mp h i j).2
        (hor.elim (fun ha ↦ Or.inl (ha.trans hkm)) (fun hb ↦ Or.inr (hb.trans hkm)))⟩

/-- $m$-indistinguishability of $n$-tuples on `ℚ ×ₗ ℤ`. -/
def qzIndist (m : ℕ) {n : ℕ} (a b : Fin n → ℚ ×ₗ ℤ) : Prop :=
  ∀ i j : Fin n, (a i < a j ↔ b i < b j) ∧
    ((qzAbsDiff (a i) (a j) ≤ m ∨ qzAbsDiff (b i) (b j) ≤ m) →
      qzDiff (a i) (a j) = qzDiff (b i) (b j))

/-- Unfolding lemma for `qzIndist`. -/
lemma qzIndist_def (m : ℕ) {n : ℕ} (a b : Fin n → ℚ ×ₗ ℤ) :
    qzIndist m a b = (∀ i j : Fin n, (a i < a j ↔ b i < b j) ∧
      ((qzAbsDiff (a i) (a j) ≤ m ∨ qzAbsDiff (b i) (b j) ≤ m) →
        qzDiff (a i) (a j) = qzDiff (b i) (b j))) := by
  rw [qzIndist]

/-- Characterization of `qzIndist`. -/
theorem qzIndist_iff {m n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ} :
    qzIndist m a b ↔ ∀ i j : Fin n, (a i < a j ↔ b i < b j) ∧
      ((qzAbsDiff (a i) (a j) ≤ m ∨ qzAbsDiff (b i) (b j) ≤ m) →
        qzDiff (a i) (a j) = qzDiff (b i) (b j)) := by
  rw [qzIndist_def]

/-- Reflexivity of `qzIndist`. -/
@[refl] theorem qzIndist_refl (m : ℕ) {n : ℕ} (a : Fin n → ℚ ×ₗ ℤ) : qzIndist m a a :=
  qzIndist_iff.mpr fun _ _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

/-- Symmetry of `qzIndist`. -/
@[symm] theorem qzIndist_symm {m n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ} (h : qzIndist m a b) :
    qzIndist m b a :=
  qzIndist_iff.mpr fun i j ↦
    ⟨(qzIndist_iff.mp h i j).1.symm, fun hor ↦ ((qzIndist_iff.mp h i j).2 hor.symm).symm⟩

/-- Property (i) on `ℚ ×ₗ ℤ`: $m$-indistinguishability implies $k$-indistinguishability for
$k \le m$. -/
theorem qzIndist_mono {k m n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ} (hkm : k ≤ m)
    (h : qzIndist m a b) : qzIndist k a b :=
  qzIndist_iff.mpr fun i j ↦
    ⟨(qzIndist_iff.mp h i j).1, fun hor ↦
      (qzIndist_iff.mp h i j).2
        (hor.elim (fun ha ↦ Or.inl (ha.trans (ENat.natCast_le_natCast.mpr hkm)))
          (fun hb ↦ Or.inr (hb.trans (ENat.natCast_le_natCast.mpr hkm))))⟩

/-- Order preservation extracted from `qzIndist`. -/
theorem qzIndist.lt_iff {m n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ} (h : qzIndist m a b) (i j : Fin n) :
    a i < a j ↔ b i < b j := (qzIndist_iff.mp h i j).1

/-- Equality preservation extracted from `qzIndist`. -/
theorem qzIndist.eq_iff {m n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ} (h : qzIndist m a b) (i j : Fin n) :
    a i = a j ↔ b i = b j := by
  have h1 := h.lt_iff i j
  have h2 := h.lt_iff j i
  constructor <;> intro heq
  · exact le_antisymm (not_lt.mp fun hlt ↦ heq.not_gt (h2.mpr hlt))
      (not_lt.mp fun hlt ↦ heq.not_lt (h1.mpr hlt))
  · exact le_antisymm (not_lt.mp fun hlt ↦ heq.not_gt (h2.mp hlt))
      (not_lt.mp fun hlt ↦ heq.not_lt (h1.mp hlt))

/-- Weak order preservation extracted from `qzIndist`. -/
theorem qzIndist.le_iff {m n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ} (h : qzIndist m a b) (i j : Fin n) :
    a i ≤ a j ↔ b i ≤ b j := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h.lt_iff i j, h.eq_iff i j]

/-- Equivalence of `intIndist` on `ℤ` with `qzIndist` along `z ↦ qzMk 0 z`. -/
theorem qzIndist_comp_qzMk_zero_iff {m n : ℕ} {a b : Fin n → ℤ} :
    qzIndist m (fun i ↦ qzMk 0 (a i)) (fun i ↦ qzMk 0 (b i)) ↔ intIndist m a b := by
  simp only [qzIndist_iff, intIndist_iff, qzMk_lt_iff, lt_self_iff_false, true_and, false_or,
    qzAbsDiff_qzMk_zero, qzDiff_qzMk_zero, ENat.natCast_le_natCast, Option.some.injEq]

private def ratRayScaleFun (c u v x : ℚ) : ℚ :=
  if x ≤ c then x else c + (v - c) / (u - c) * (x - c)

private lemma ratRayScaleFun_strictMono {c u v : ℚ} (hcu : c < u) (hcv : c < v) :
    StrictMono (ratRayScaleFun c u v) := by
  have hpos : 0 < (v - c) / (u - c) := div_pos (sub_pos.mpr hcv) (sub_pos.mpr hcu)
  intro x y hxy
  rw [ratRayScaleFun, ratRayScaleFun]
  split_ifs with hx hy hy
  · exact hxy
  · have hmul : 0 < (v - c) / (u - c) * (y - c) :=
      mul_pos hpos (sub_pos.mpr (lt_of_not_ge hy))
    linarith
  · exact absurd (le_trans hxy.le hy) hx
  · linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy c) hpos]

private lemma ratRayScaleFun_inv {c u v x : ℚ} (hcu : c < u) (hcv : c < v) :
    ratRayScaleFun c v u (ratRayScaleFun c u v x) = x := by
  by_cases hx : x ≤ c
  · simp [ratRayScaleFun, hx]
  · have hpos : 0 < (v - c) / (u - c) * (x - c) :=
      mul_pos (div_pos (sub_pos.mpr hcv) (sub_pos.mpr hcu)) (sub_pos.mpr (lt_of_not_ge hx))
    have hgt : ¬ c + (v - c) / (u - c) * (x - c) ≤ c := by linarith
    have huc : u - c ≠ 0 := (sub_pos.mpr hcu).ne'
    have hvc : v - c ≠ 0 := (sub_pos.mpr hcv).ne'
    simp only [ratRayScaleFun, ite_eq_right hx, ite_eq_right hgt]
    field_simp
    ring

private def ratRayScaleIso {c u v : ℚ} (hcu : c < u) (hcv : c < v) : ℚ ≃o ℚ where
  toFun := ratRayScaleFun c u v
  invFun := ratRayScaleFun c v u
  left_inv _ := ratRayScaleFun_inv hcu hcv
  right_inv _ := ratRayScaleFun_inv hcv hcu
  map_rel_iff' := (ratRayScaleFun_strictMono hcu hcv).le_iff_le

private lemma ratRayScaleIso_of_le {c u v x : ℚ} (hcu : c < u) (hcv : c < v) (hxc : x ≤ c) :
    ratRayScaleIso hcu hcv x = x := by
  simp [ratRayScaleIso, ratRayScaleFun, hxc]

private lemma ratRayScaleIso_self {c u v : ℚ} (hcu : c < u) (hcv : c < v) :
    ratRayScaleIso hcu hcv u = v := by
  have huc : u - c ≠ 0 := (sub_pos.mpr hcu).ne'
  change ratRayScaleFun c u v u = v
  rw [ratRayScaleFun, ite_eq_right hcu.not_ge]
  field_simp
  ring

private def ratShiftIso (d : ℚ) : ℚ ≃o ℚ where
  toFun x := x + d
  invFun x := x - d
  left_inv x := add_sub_cancel_right x d
  right_inv x := sub_add_cancel x d
  map_rel_iff' := add_le_add_iff_right d

/-- Any strictly increasing map on a finite subset `S` of `ℚ` extends to an order automorphism
`π : ℚ ≃o ℚ`. -/
theorem exists_orderIso_rat_of_strictMonoOn_finset (k : ℕ) :
    ∀ (S : Finset ℚ) (_ : S.card = k) (f : ℚ → ℚ),
      (∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y) →
      ∃ π : ℚ ≃o ℚ, ∀ x ∈ S, π x = f x := by
  induction k with
  | zero =>
    intro S hcard _ _
    rw [Finset.card_eq_zero.mp hcard]
    exact ⟨OrderIso.refl ℚ, fun x hx ↦ absurd hx (Finset.notMem_empty x)⟩
  | succ m ih =>
    intro S hcard f hf
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let xMax := S.max' hS
    have hxMax : xMax ∈ S := Finset.max'_mem S hS
    let S' := S.erase xMax
    have hcard' : S'.card = m := by
      rw [Finset.card_erase_of_mem hxMax, hcard]; exact Nat.pred_succ m
    rcases m with _ | r
    · have hS'empty : S' = ∅ := Finset.card_eq_zero.mp hcard'
      refine ⟨ratShiftIso (f xMax - xMax), fun x hx ↦ ?_⟩
      have hxeq : x = xMax := by
        by_contra hne
        exact Finset.notMem_empty x (hS'empty ▸ Finset.mem_erase.mpr ⟨hne, hx⟩)
      rw [hxeq]
      change xMax + (f xMax - xMax) = f xMax
      ring
    · have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hf' : ∀ x ∈ S', ∀ y ∈ S', x < y → f x < f y :=
        fun x hx y hy hxy ↦ hf x (Finset.erase_subset _ _ hx) y (Finset.erase_subset _ _ hy) hxy
      obtain ⟨π₀, hπ₀⟩ := ih S' hcard' f hf'
      let xPrev := S'.max' hS'ne
      have hxPrev' : xPrev ∈ S' := Finset.max'_mem S' hS'ne
      have hxPrev : xPrev ∈ S := Finset.erase_subset _ _ hxPrev'
      have hprev_lt : xPrev < xMax :=
        lt_of_le_of_ne (Finset.le_max' S xPrev hxPrev) (Finset.mem_erase.mp hxPrev').1
      let c := f xPrev
      have hcu : c < π₀ xMax := by
        change f xPrev < π₀ xMax
        rw [← hπ₀ xPrev hxPrev']
        exact π₀.strictMono hprev_lt
      have hcv : c < f xMax := hf xPrev hxPrev xMax hxMax hprev_lt
      refine ⟨π₀.trans (ratRayScaleIso hcu hcv), fun x hx ↦ ?_⟩
      by_cases hxeq : x = xMax
      · rw [hxeq]; exact ratRayScaleIso_self hcu hcv
      · have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxeq, hx⟩
        have hfx_le : π₀ x ≤ c := by
          rw [hπ₀ x hx']
          rcases eq_or_lt_of_le (Finset.le_max' S' x hx') with heq | hlt
          · exact le_of_eq (congrArg f heq)
          · exact (hf x hx xPrev hxPrev hlt).le
        change ratRayScaleIso hcu hcv (π₀ x) = f x
        rw [ratRayScaleIso_of_le hcu hcv hfx_le, hπ₀ x hx']

/-- Any pair of strictly increasing `Fin k`-tuples in `ℚ` are related by an order automorphism
`π : ℚ ≃o ℚ`. -/
theorem exists_orderIso_rat_of_strictMono {k : ℕ} (p q : Fin k → ℚ)
    (hp : StrictMono p) (hq : StrictMono q) :
    ∃ π : ℚ ≃o ℚ, ∀ i : Fin k, π (p i) = q i := by
  classical
  let S : Finset ℚ := Finset.univ.image p
  let f : ℚ → ℚ := fun x ↦ if hx : ∃ i, p i = x then q hx.choose else x
  have hf_eq : ∀ i : Fin k, f (p i) = q i := fun i ↦ by
    dsimp [f]
    split_ifs with h
    · exact congrArg q (hp.injective h.choose_spec)
    · exact absurd ⟨i, rfl⟩ h
  have hf : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y := by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hf_eq i, hf_eq j]
    exact hq (hp.lt_iff_lt.mp hxy)
  obtain ⟨π, hπ⟩ := exists_orderIso_rat_of_strictMonoOn_finset S.card S rfl f hf
  exact ⟨π, fun i ↦ (hπ (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))).trans (hf_eq i)⟩

/-- Property (ii): if `a` and `b` are $m$-indistinguishable for all `m : ℕ`, then some shift
`g ∈ shiftSubgroup` maps `a i` to `b i` for all `i`. -/
theorem exists_shift_of_forall_qzIndist {n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ}
    (h : ∀ m : ℕ, qzIndist m a b) :
    ∃ g ∈ shiftSubgroup, ∀ i : Fin n, g (a i) = b i := by
  classical
  have hsame : ∀ i j : Fin n,
      (qzFst (a i) = qzFst (a j) ↔ qzFst (b i) = qzFst (b j)) ∧
      (qzFst (a i) = qzFst (a j) → qzSnd (a i) - qzSnd (a j) = qzSnd (b i) - qzSnd (b j)) := by
    intro i j
    have hfw : ∀ {u v : Fin n → ℚ ×ₗ ℤ}, (∀ m, qzIndist m u v) →
        qzFst (u i) = qzFst (u j) →
        qzFst (v i) = qzFst (v j) ∧ qzSnd (u i) - qzSnd (u j) = qzSnd (v i) - qzSnd (v j) := by
      intro u v huv hfeq
      let m := Int.natAbs (qzSnd (u i) - qzSnd (u j))
      have hm : qzAbsDiff (u i) (u j) ≤ m := qzAbsDiff_le_coe_iff.mpr ⟨hfeq, le_rfl⟩
      have hd := (qzIndist_iff.mp (huv m) i j).2 (Or.inl hm)
      rw [qzDiff_eq_some_iff.mpr ⟨hfeq, rfl⟩] at hd
      obtain ⟨hfv, hdv⟩ := qzDiff_eq_some_iff.mp hd.symm
      exact ⟨hfv, hdv.symm⟩
    refine ⟨⟨fun ha ↦ (hfw h ha).1, fun hb ↦ (hfw (fun m ↦ qzIndist_symm (h m)) hb).1⟩,
      fun ha ↦ (hfw h ha).2⟩
  have hflt : ∀ i j : Fin n, qzFst (a i) < qzFst (a j) ↔ qzFst (b i) < qzFst (b j) := by
    intro i j
    have hlt := (h 0).lt_iff i j
    constructor <;> intro hq
    · rcases qz_lt_iff.mp (hlt.mp (qz_lt_iff.mpr (Or.inl hq))) with hltb | ⟨heqb, _⟩
      · exact hltb
      · exact absurd ((hsame i j).1.mpr heqb) hq.ne
    · rcases qz_lt_iff.mp (hlt.mpr (qz_lt_iff.mpr (Or.inl hq))) with hlta | ⟨heqa, _⟩
      · exact hlta
      · exact absurd ((hsame i j).1.mp heqa) hq.ne
  let S : Finset ℚ := Finset.univ.image (fun i ↦ qzFst (a i))
  let f : ℚ → ℚ := fun q ↦ if hq : ∃ i, qzFst (a i) = q then qzFst (b hq.choose) else q
  have hf_eq : ∀ i : Fin n, f (qzFst (a i)) = qzFst (b i) := fun i ↦ by
    dsimp [f]
    split_ifs with hq
    · exact (hsame hq.choose i).1.mp hq.choose_spec
    · exact absurd ⟨i, rfl⟩ hq
  have hf : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y := by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hf_eq i, hf_eq j]
    exact (hflt i j).mp hxy
  obtain ⟨π, hπ⟩ := exists_orderIso_rat_of_strictMonoOn_finset S.card S rfl f hf
  have hπ_eq : ∀ i : Fin n, π (qzFst (a i)) = qzFst (b i) := fun i ↦
    (hπ (qzFst (a i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (hf_eq i)
  let shift : ℚ → ℤ := fun q ↦
    if hq : ∃ i, qzFst (a i) = q then qzSnd (b hq.choose) - qzSnd (a hq.choose) else 0
  have hshift_eq : ∀ i : Fin n, shift (qzFst (a i)) = qzSnd (b i) - qzSnd (a i) := fun i ↦ by
    dsimp [shift]
    split_ifs with hq
    · have hd := (hsame hq.choose i).2 hq.choose_spec
      omega
    · exact absurd ⟨i, rfl⟩ hq
  let g : Equiv.Perm (ℚ ×ₗ ℤ) :=
    { toFun := fun x ↦ qzMk (π (qzFst x)) (qzSnd x + shift (qzFst x))
      invFun := fun y ↦ qzMk (π.symm (qzFst y)) (qzSnd y - shift (π.symm (qzFst y)))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }
  have hg_shift : g ∈ shiftSubgroup := by
    rw [mem_shiftSubgroup_iff]
    refine ⟨⟨fun q ↦ ⟨π q, ?_, Or.inl fun z₁ z₂ hz ↦ ?_⟩, fun q z₁ z₂ hz ↦ ?_⟩, fun q₁ q₂ hq ↦ ?_⟩
    · ext x
      simp only [mem_image, mem_vertical_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩; simp [g, hw]
      · intro hx
        refine ⟨qzMk q (qzSnd x - shift q), qzFst_qzMk q _, ?_⟩
        simp [g, ← hx]
    · simp only [g, Equiv.coe_fn_mk, qzFst_qzMk, qzSnd_qzMk, qzMk_lt_iff, lt_self_iff_false,
        true_and, false_or]
      omega
    · simp only [g, Equiv.coe_fn_mk, qzFst_qzMk, qzSnd_qzMk, qzMk_lt_iff, lt_self_iff_false,
        true_and, false_or]
      omega
    · simp only [initFun_apply, g, Equiv.coe_fn_mk, qzFst_qzMk]
      exact π.strictMono hq
  refine ⟨g, hg_shift, fun i ↦ ?_⟩
  simp only [g, Equiv.coe_fn_mk]
  rw [hπ_eq i, hshift_eq i]
  have hzs : qzSnd (a i) + (qzSnd (b i) - qzSnd (a i)) = qzSnd (b i) := by omega
  rw [hzs, qzMk_eta]

/-- Any shift `g ∈ shiftSubgroup` is strictly monotone on `ℚ ×ₗ ℤ`. -/
theorem isShift_strictMono {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : g ∈ shiftSubgroup) :
    StrictMono g := by
  have hs := mem_shiftSubgroup_iff.mp hg
  intro x y hxy
  rw [qz_lt_iff] at hxy
  rcases hxy with hfq | ⟨hfq, hsz⟩
  · have hfx : qzFst (g x) = initFun g (qzFst x) := by
      have h := hs.1.1.isVerticalMap.qzFst_apply (qzFst x) (qzSnd x)
      rwa [qzMk_eta] at h
    have hfy : qzFst (g y) = initFun g (qzFst y) := by
      have h := hs.1.1.isVerticalMap.qzFst_apply (qzFst y) (qzSnd y)
      rwa [qzMk_eta] at h
    exact qz_lt_iff.mpr (Or.inl (by rw [hfx, hfy]; exact hs.2 hfq))
  · rw [← qzMk_eta x, ← qzMk_eta y, hfq]
    exact hs.1.2 _ _ _ hsz

/-- Every `∅`-definable relation `R` in `(ℚ ×ₗ ℤ, <)` is invariant under pairs of tuples that are
$m$-indistinguishable for all `m : ℕ`. -/
theorem mem_iff_of_forall_qzIndist {n : ℕ} {R : Set (Fin n → ℚ ×ₗ ℤ)}
    (hR : @Set.Definable (ℚ ×ₗ ℤ) ∅ Language.strictOrder (strictOrderStructure _) (Fin n) R)
    {a b : Fin n → ℚ ×ₗ ℤ} (h : ∀ m : ℕ, qzIndist m a b) :
    a ∈ R ↔ b ∈ R := by
  let _ : Language.Structure Language.strictOrder (ℚ ×ₗ ℤ) := strictOrderStructure (ℚ ×ₗ ℤ)
  obtain ⟨g, hg, hga⟩ := exists_shift_of_forall_qzIndist h
  have hsm := isShift_strictMono hg
  let e : Language.Equiv Language.strictOrder (ℚ ×ₗ ℤ) (ℚ ×ₗ ℤ) :=
    { toEquiv := g
      map_fun' := fun {_} f _ ↦ Empty.elim f
      map_rel' := fun {k} r v ↦ match k, r with
        | 2, .lt => by
          have h1 := relMap_ltSymb (L := Language.strictOrder) (M := ℚ ×ₗ ℤ) (g.toFun ∘ v)
          have h2 := relMap_ltSymb (L := Language.strictOrder) (M := ℚ ×ₗ ℤ) v
          exact h1.trans (hsm.lt_iff_lt.trans h2.symm) }
  rw [@Set.empty_definable_iff (ℚ ×ₗ ℤ) Language.strictOrder (strictOrderStructure _) _ _] at hR
  obtain ⟨φ, hφ⟩ := hR
  have hba : e.toElementaryEmbedding ∘ a = b := funext hga
  rw [hφ, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hba]
  exact (e.toElementaryEmbedding.map_formula φ a).symm

end Indistinguishability

/-! ### 2. Boundary Predicate, Quantifier Depth, and Back-and-Forth Lemmas -/

section BackAndForth

/-- A natural number `m` is a *boundary* for `R : Set (Fin n → ℚ ×ₗ ℤ)` if `R` does not
distinguish any two $m$-indistinguishable $n$-tuples. -/
def IsBoundary {n : ℕ} (R : Set (Fin n → ℚ ×ₗ ℤ)) (m : ℕ) : Prop :=
  ∀ a b : Fin n → ℚ ×ₗ ℤ, qzIndist m a b → (a ∈ R ↔ b ∈ R)

/-- Unfolding lemma for `IsBoundary`. -/
lemma isBoundary_def {n : ℕ} (R : Set (Fin n → ℚ ×ₗ ℤ)) (m : ℕ) :
    IsBoundary R m = (∀ a b : Fin n → ℚ ×ₗ ℤ, qzIndist m a b → (a ∈ R ↔ b ∈ R)) := by
  rw [IsBoundary]

/-- Characterization of `IsBoundary`. -/
@[simp] theorem isBoundary_iff {n : ℕ} {R : Set (Fin n → ℚ ×ₗ ℤ)} {m : ℕ} :
    IsBoundary R m ↔ ∀ a b : Fin n → ℚ ×ₗ ℤ, qzIndist m a b → (a ∈ R ↔ b ∈ R) := by
  rw [isBoundary_def]

/-- Any integer `k ≥ m` above a boundary `m` for `R` is also a boundary for `R`. -/
theorem IsBoundary.mono {n m k : ℕ} {R : Set (Fin n → ℚ ×ₗ ℤ)} (hmk : m ≤ k)
    (h : IsBoundary R m) : IsBoundary R k :=
  isBoundary_iff.mpr fun a b hab ↦ isBoundary_iff.mp h a b (qzIndist_mono hmk hab)

/-- A natural number `m` is a *boundary* for `R : Set (Fin n → ℤ)` if `R` does not distinguish
any two $m$-indistinguishable $n$-tuples in `ℤ`. -/
def IsIntBoundary {n : ℕ} (R : Set (Fin n → ℤ)) (m : ℕ) : Prop :=
  ∀ a b : Fin n → ℤ, intIndist m a b → (a ∈ R ↔ b ∈ R)

/-- Unfolding lemma for `IsIntBoundary`. -/
lemma isIntBoundary_def {n : ℕ} (R : Set (Fin n → ℤ)) (m : ℕ) :
    IsIntBoundary R m = (∀ a b : Fin n → ℤ, intIndist m a b → (a ∈ R ↔ b ∈ R)) := by
  rw [IsIntBoundary]

/-- Characterization of `IsIntBoundary`. -/
@[simp] theorem isIntBoundary_iff {n : ℕ} {R : Set (Fin n → ℤ)} {m : ℕ} :
    IsIntBoundary R m ↔ ∀ a b : Fin n → ℤ, intIndist m a b → (a ∈ R ↔ b ∈ R) := by
  rw [isIntBoundary_def]

/-- Any integer `k ≥ m` above a boundary `m` for `R : Set (Fin n → ℤ)` is also a boundary. -/
theorem IsIntBoundary.mono {n m k : ℕ} {R : Set (Fin n → ℤ)} (hmk : m ≤ k)
    (h : IsIntBoundary R m) : IsIntBoundary R k :=
  isIntBoundary_iff.mpr fun a b hab ↦ isIntBoundary_iff.mp h a b (intIndist_mono hmk hab)

/-- Boundary sequence `boundSeq d` needed for one-step back-and-forth elimination of `d` nested
quantifiers: `boundSeq 0 = 0`, `boundSeq (d + 1) = 2 * boundSeq d + 1`. -/
def boundSeq : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 * boundSeq d + 1

/-- Base value `boundSeq 0 = 0`. -/
@[simp] theorem boundSeq_zero : boundSeq 0 = 0 := by rw [boundSeq]

/-- Inductive step `boundSeq (d + 1) = 2 * boundSeq d + 1`. -/
@[simp] theorem boundSeq_succ (d : ℕ) : boundSeq (d + 1) = 2 * boundSeq d + 1 := by rw [boundSeq]

/-- Monotonicity of `boundSeq`. -/
theorem boundSeq_mono : Monotone boundSeq := by
  intro d₁ d₂ h
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by rw [boundSeq_succ]; omega)

/-- Quantifier depth of a bounded first-order formula. -/
def formulaDepth {L : FirstOrder.Language.{u, v}} {α : Type*} :
    ∀ {k : ℕ}, L.BoundedFormula α k → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (formulaDepth φ) (formulaDepth ψ)
  | _, .all φ => formulaDepth φ + 1

/-- Quantifier depth of `.falsum` is `0`. -/
@[simp] theorem formulaDepth_falsum {L : FirstOrder.Language.{u, v}} {α : Type*} {k : ℕ} :
    formulaDepth (.falsum : L.BoundedFormula α k) = 0 := by rw [formulaDepth]

/-- Quantifier depth of an equality atomic formula is `0`. -/
@[simp] theorem formulaDepth_equal {L : FirstOrder.Language.{u, v}} {α : Type*} {k : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    formulaDepth (.equal t₁ t₂ : L.BoundedFormula α k) = 0 := by rw [formulaDepth]

/-- Quantifier depth of a relational atomic formula is `0`. -/
@[simp] theorem formulaDepth_rel {L : FirstOrder.Language.{u, v}} {α : Type*} {k l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin k)) :
    formulaDepth (.rel R ts : L.BoundedFormula α k) = 0 := by rw [formulaDepth]

/-- Quantifier depth of an implication is the maximum of the two subformula depths. -/
@[simp] theorem formulaDepth_imp {L : FirstOrder.Language.{u, v}} {α : Type*} {k : ℕ}
    (φ ψ : L.BoundedFormula α k) :
    formulaDepth (φ.imp ψ) = max (formulaDepth φ) (formulaDepth ψ) := by rw [formulaDepth]

/-- Quantifier depth of a universally quantified formula increases by `1`. -/
@[simp] theorem formulaDepth_all {L : FirstOrder.Language.{u, v}} {α : Type*} {k : ℕ}
    (φ : L.BoundedFormula α (k + 1)) :
    formulaDepth φ.all = formulaDepth φ + 1 := by rw [formulaDepth]

private lemma qzIndist_snoc {m n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ} {x y : ℚ ×ₗ ℤ}
    (hab : qzIndist m a b)
    (hstep : ∀ i : Fin n, (a i < x ↔ b i < y) ∧ (x < a i ↔ y < b i) ∧
      ((qzAbsDiff x (a i) ≤ m ∨ qzAbsDiff y (b i) ≤ m) → qzDiff x (a i) = qzDiff y (b i))) :
    qzIndist m (Fin.snoc a x) (Fin.snoc b y) := by
  rw [qzIndist_iff]
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨(hstep j').2.1, fun hor ↦ (hstep j').2.2 hor⟩
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
    refine ⟨(hstep i').1, fun hor ↦ ?_⟩
    rw [qzAbsDiff_symm (a i') x, qzAbsDiff_symm (b i') y] at hor
    exact qzDiff_symm_eq ((hstep i').2.2 hor)
  · simp only [Fin.snoc_castSucc]
    exact qzIndist_iff.mp hab i' j'

private lemma qz_near_far_step {m : ℕ} {u v w : ℚ ×ₗ ℤ}
    (hfst : qzFst u = qzFst v) (hle : Int.natAbs (qzSnd u - qzSnd v) ≤ m)
    (hfar : ¬ qzAbsDiff v w ≤ (2 * m + 1 : ℕ)) :
    ¬ qzAbsDiff u w ≤ (m : ℕ) ∧ (u < w ↔ v < w) ∧ (w < u ↔ w < v) := by
  by_cases hvw : qzFst v = qzFst w
  · rw [qzAbsDiff_le_coe_iff, not_and, not_le] at hfar
    have hfar' := hfar hvw
    have huw : qzFst u = qzFst w := hfst.trans hvw
    refine ⟨?_, ?_, ?_⟩
    · rw [qzAbsDiff_le_coe_iff]; rintro ⟨_, hle2⟩; omega
    · rw [qz_lt_iff, qz_lt_iff, huw, hvw]
      simp only [lt_self_iff_false, true_and, false_or]; omega
    · rw [qz_lt_iff, qz_lt_iff, huw, hvw]
      simp only [lt_self_iff_false, true_and, false_or]; omega
  · have huw : qzFst u ≠ qzFst w := fun h ↦ hvw (hfst.symm.trans h)
    refine ⟨by simp [qzAbsDiff_le_coe_iff, huw], ?_, ?_⟩
    · rw [qz_lt_iff, qz_lt_iff, hfst]; simp [hvw]
    · rw [qz_lt_iff, qz_lt_iff, hfst]; simp [Ne.symm hvw]

private lemma qzIndist_extend_near {m n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ}
    (hab : qzIndist (2 * m + 1) a b) {x : ℚ ×ₗ ℤ} {i₀ : Fin n}
    (hnear : qzAbsDiff x (a i₀) ≤ (m : ℕ)) :
    ∃ y : ℚ ×ₗ ℤ, qzIndist m (Fin.snoc a x) (Fin.snoc b y) ∧
      ((∀ i, qzFst (b i) = 0) → qzFst y = 0) := by
  obtain ⟨hf_x, hle_x⟩ := qzAbsDiff_le_coe_iff.mp hnear
  let d : ℤ := qzSnd x - qzSnd (a i₀)
  let y : ℚ ×ₗ ℤ := qzMk (qzFst (b i₀)) (qzSnd (b i₀) + d)
  refine ⟨y, qzIndist_snoc (qzIndist_mono (by omega) hab) fun j ↦ ?_,
    fun hb0 ↦ by rw [qzFst_qzMk, hb0 i₀]⟩
  by_cases hclose : qzAbsDiff (a i₀) (a j) ≤ (2 * m + 1 : ℕ) ∨
      qzAbsDiff (b i₀) (b j) ≤ (2 * m + 1 : ℕ)
  · have hdiff := (qzIndist_iff.mp hab i₀ j).2 hclose
    cases ha_diff : qzDiff (a i₀) (a j) with
    | none =>
      rw [ha_diff] at hdiff
      have hna := qzDiff_eq_none_iff.mp ha_diff
      have hnb := qzDiff_eq_none_iff.mp hdiff.symm
      have hnx : qzFst x ≠ qzFst (a j) := fun h ↦ hna (hf_x.symm.trans h)
      have hny : qzFst y ≠ qzFst (b j) := fun h ↦ hnb ((qzFst_qzMk _ _).symm.trans h)
      refine ⟨?_, ?_, fun _ ↦ by rw [qzDiff_eq_none_iff.mpr hnx, qzDiff_eq_none_iff.mpr hny]⟩
      · rw [qz_lt_iff, qz_lt_iff, hf_x, qzFst_qzMk]
        simp only [hna.symm, hnb.symm, false_and, or_false]
        have h1 : a j < a i₀ ↔ qzFst (a j) < qzFst (a i₀) := by rw [qz_lt_iff]; simp [hna.symm]
        have h2 : b j < b i₀ ↔ qzFst (b j) < qzFst (b i₀) := by rw [qz_lt_iff]; simp [hnb.symm]
        exact h1.symm.trans ((hab.lt_iff j i₀).trans h2)
      · rw [qz_lt_iff, qz_lt_iff, hf_x, qzFst_qzMk]
        simp only [hna, hnb, false_and, or_false]
        have h1 : a i₀ < a j ↔ qzFst (a i₀) < qzFst (a j) := by rw [qz_lt_iff]; simp [hna]
        have h2 : b i₀ < b j ↔ qzFst (b i₀) < qzFst (b j) := by rw [qz_lt_iff]; simp [hnb]
        exact h1.symm.trans ((hab.lt_iff i₀ j).trans h2)
    | some d' =>
      rw [ha_diff] at hdiff
      obtain ⟨hfa, hda⟩ := qzDiff_eq_some_iff.mp ha_diff
      obtain ⟨hfb, hdb⟩ := qzDiff_eq_some_iff.mp hdiff.symm
      have hfxj : qzFst x = qzFst (a j) := hf_x.trans hfa
      have hfyj : qzFst y = qzFst (b j) := (qzFst_qzMk _ _).trans hfb
      have hdxj : qzSnd x - qzSnd (a j) = d + d' := by dsimp [d]; omega
      have hdyj : qzSnd y - qzSnd (b j) = d + d' := by rw [qzSnd_qzMk]; omega
      refine ⟨?_, ?_, fun _ ↦ ?_⟩
      · rw [qz_lt_iff, qz_lt_iff, hfxj, hfyj]
        simp only [lt_self_iff_false, true_and, false_or]; omega
      · rw [qz_lt_iff, qz_lt_iff, hfxj, hfyj]
        simp only [lt_self_iff_false, true_and, false_or]; omega
      · rw [qzDiff_eq_some_iff.mpr ⟨hfxj, hdxj⟩, qzDiff_eq_some_iff.mpr ⟨hfyj, hdyj⟩]
  · push Not at hclose
    have hdy : Int.natAbs (qzSnd y - qzSnd (b i₀)) ≤ m := by rw [qzSnd_qzMk]; omega
    have hA := qz_near_far_step hf_x hle_x (not_le_of_gt hclose.1)
    have hB := qz_near_far_step (qzFst_qzMk _ _) hdy (not_le_of_gt hclose.2)
    refine ⟨hA.2.2.trans ((hab.lt_iff j i₀).trans hB.2.2.symm),
      hA.2.1.trans ((hab.lt_iff i₀ j).trans hB.2.1.symm), fun hor ↦ ?_⟩
    exact hor.elim (fun ha' ↦ absurd ha' hA.1) (fun hb' ↦ absurd hb' hB.1)

private lemma not_qzAbsDiff_le_of_add {m : ℕ} {b₀ y bk : ℚ ×ₗ ℤ}
    (hyfst : qzFst y = qzFst b₀) (hysnd : qzSnd y = qzSnd b₀ + (m + 1 : ℤ))
    (hle : bk ≤ b₀) : ¬ qzAbsDiff y bk ≤ (m : ℕ) := by
  rw [qzAbsDiff_le_coe_iff]
  rintro ⟨hfk, hdk⟩
  have hfk' : qzFst b₀ = qzFst bk := hyfst.symm.trans hfk
  rw [le_iff_lt_or_eq, qz_lt_iff] at hle
  rcases hle with (hlt | ⟨_, hzs⟩) | heq
  · exact absurd hlt (by rw [hfk']; exact lt_irrefl _)
  · omega
  · have : qzSnd bk = qzSnd b₀ := congrArg qzSnd heq
    omega

private lemma not_qzAbsDiff_le_of_sub {m : ℕ} {b₀ y bk : ℚ ×ₗ ℤ}
    (hyfst : qzFst y = qzFst b₀) (hysnd : qzSnd y = qzSnd b₀ - (m + 1 : ℤ))
    (hle : b₀ ≤ bk) : ¬ qzAbsDiff y bk ≤ (m : ℕ) := by
  rw [qzAbsDiff_le_coe_iff]
  rintro ⟨hfk, hdk⟩
  have hfk' : qzFst b₀ = qzFst bk := hyfst.symm.trans hfk
  rw [le_iff_lt_or_eq, qz_lt_iff] at hle
  rcases hle with (hlt | ⟨_, hzs⟩) | heq
  · exact absurd hlt (by rw [hfk']; exact lt_irrefl _)
  · omega
  · have : qzSnd b₀ = qzSnd bk := congrArg qzSnd heq
    omega

private lemma qzFst_le_of_lt {u v : ℚ ×ₗ ℤ} (h : u < v) : qzFst u ≤ qzFst v := by
  rcases qz_lt_iff.mp h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

private lemma qz_far_left_step {m : ℕ} {ax x bk y : ℚ ×ₗ ℤ}
    (hax : ax < x) (hbk : bk < y) (hxa : ¬ qzAbsDiff x ax ≤ (m : ℕ))
    (hyb : ¬ qzAbsDiff y bk ≤ (m : ℕ)) :
    (ax < x ↔ bk < y) ∧ (x < ax ↔ y < bk) ∧
      ((qzAbsDiff x ax ≤ (m : ℕ) ∨ qzAbsDiff y bk ≤ (m : ℕ)) → qzDiff x ax = qzDiff y bk) :=
  ⟨⟨fun _ ↦ hbk, fun _ ↦ hax⟩,
    ⟨fun h ↦ absurd (hax.trans h) (lt_irrefl _), fun h ↦ absurd (hbk.trans h) (lt_irrefl _)⟩,
    fun hor ↦ hor.elim (fun h ↦ absurd h hxa) (fun h ↦ absurd h hyb)⟩

private lemma qz_far_right_step {m : ℕ} {ax x bk y : ℚ ×ₗ ℤ}
    (hax : x < ax) (hbk : y < bk) (hxa : ¬ qzAbsDiff x ax ≤ (m : ℕ))
    (hyb : ¬ qzAbsDiff y bk ≤ (m : ℕ)) :
    (ax < x ↔ bk < y) ∧ (x < ax ↔ y < bk) ∧
      ((qzAbsDiff x ax ≤ (m : ℕ) ∨ qzAbsDiff y bk ≤ (m : ℕ)) → qzDiff x ax = qzDiff y bk) :=
  ⟨⟨fun h ↦ absurd (h.trans hax) (lt_irrefl _), fun h ↦ absurd (h.trans hbk) (lt_irrefl _)⟩,
    ⟨fun _ ↦ hbk, fun _ ↦ hax⟩,
    fun hor ↦ hor.elim (fun h ↦ absurd h hxa) (fun h ↦ absurd h hyb)⟩

/-- One-step back-and-forth extension for `qzIndist`, preserving the vertical `qzFst = 0` when
all elements of `b` lie on vertical `0`. -/
theorem qzIndist_extend_fst_zero {m n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ}
    (hab : qzIndist (2 * m + 1) a b) (x : ℚ ×ₗ ℤ) :
    ∃ y : ℚ ×ₗ ℤ, qzIndist m (Fin.snoc a x) (Fin.snoc b y) ∧
      ((∀ i, qzFst (b i) = 0) → qzFst y = 0) := by
  classical
  by_cases hnear : ∃ i₀ : Fin n, qzAbsDiff x (a i₀) ≤ (m : ℕ)
  · obtain ⟨i₀, hi₀⟩ := hnear
    exact qzIndist_extend_near hab hi₀
  · push Not at hnear
    have hne : ∀ i : Fin n, x ≠ a i := fun i heq ↦
      (not_le_of_gt (hnear i)) ((by rw [heq, qzAbsDiff_self] : qzAbsDiff x (a i) = 0) ▸ zero_le)
    let L : Finset (Fin n) := Finset.univ.filter (fun i ↦ a i < x)
    let R : Finset (Fin n) := Finset.univ.filter (fun i ↦ x < a i)
    by_cases hL : L.Nonempty
    · obtain ⟨i₀, hi₀L, hi₀⟩ := L.exists_max_image a hL
      have hai₀ : a i₀ < x := (Finset.mem_filter.mp hi₀L).2
      let y : ℚ ×ₗ ℤ := qzMk (qzFst (b i₀)) (qzSnd (b i₀) + (m + 1 : ℤ))
      have hbi₀_y : b i₀ < y :=
        qz_lt_iff.mpr (Or.inr ⟨(qzFst_qzMk _ _).symm, by rw [qzSnd_qzMk]; omega⟩)
      refine ⟨y, qzIndist_snoc (qzIndist_mono (by omega) hab) fun k ↦ ?_,
        fun hb0 ↦ by rw [qzFst_qzMk, hb0 i₀]⟩
      by_cases hkL : k ∈ L
      · have hak : a k < x := (Finset.mem_filter.mp hkL).2
        have hle_b : b k ≤ b i₀ := (hab.le_iff k i₀).mp (hi₀ k hkL)
        exact qz_far_left_step hak (lt_of_le_of_lt hle_b hbi₀_y) (not_le_of_gt (hnear k))
          (not_qzAbsDiff_le_of_add (qzFst_qzMk _ _) (qzSnd_qzMk _ _) hle_b)
      · have hak : x < a k := by
          rcases lt_trichotomy (a k) x with h | h | h
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩) hkL
          · exact absurd h.symm (hne k)
          · exact h
        have hR : R.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hak⟩⟩
        obtain ⟨j₀, hj₀R, hj₀⟩ := R.exists_min_image a hR
        have haj₀ : x < a j₀ := (Finset.mem_filter.mp hj₀R).2
        have hfar_a : ¬ qzAbsDiff (a i₀) (a j₀) ≤ (2 * m + 1 : ℕ) := by
          rw [qzAbsDiff_le_coe_iff]
          rintro ⟨hf, hd⟩
          have hfx : qzFst x = qzFst (a i₀) :=
            le_antisymm (hf ▸ qzFst_le_of_lt haj₀) (qzFst_le_of_lt hai₀)
          have h1 := not_le_of_gt (hnear i₀)
          have h2 := not_le_of_gt (hnear j₀)
          rw [qzAbsDiff_le_coe_iff, not_and, not_le] at h1 h2
          have h1' := h1 hfx
          have h2' := h2 (hfx.trans hf)
          rw [qz_lt_iff, hfx] at hai₀
          rw [qz_lt_iff, hfx, hf] at haj₀
          rcases hai₀ with hbad | ⟨_, hz1⟩
          · exact absurd hbad (lt_irrefl _)
          · rcases haj₀ with hbad | ⟨_, hz2⟩
            · exact absurd hbad (lt_irrefl _)
            · omega
        have hfar_b : ¬ qzAbsDiff (b i₀) (b j₀) ≤ (2 * m + 1 : ℕ) := fun hb_le ↦
          hfar_a ((qzAbsDiff_eq_of_qzDiff_eq ((qzIndist_iff.mp hab i₀ j₀).2 (Or.inr hb_le))) ▸
            hb_le)
        have hb_lt : b i₀ < b j₀ := (hab.lt_iff i₀ j₀).mp (hai₀.trans haj₀)
        have hy_bj₀ : y < b j₀ := by
          rw [qz_lt_iff, qzFst_qzMk, qzSnd_qzMk]
          rcases qz_lt_iff.mp hb_lt with hfq | ⟨hfq, hsz⟩
          · exact Or.inl hfq
          · rw [qzAbsDiff_le_coe_iff, not_and, not_le] at hfar_b
            have hfar_b' := hfar_b hfq
            exact Or.inr ⟨hfq, by omega⟩
        have hle_b : b j₀ ≤ b k :=
          (hab.le_iff j₀ k).mp (hj₀ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hak⟩))
        have hy_not : ¬ qzAbsDiff y (b k) ≤ (m : ℕ) := by
          rw [qzAbsDiff_le_coe_iff]
          rintro ⟨hfk, hdk⟩
          have hfi₀k : qzFst (b i₀) = qzFst (b k) := (qzFst_qzMk _ _).symm.trans hfk
          have hfi₀j₀ : qzFst (b i₀) = qzFst (b j₀) := by
            refine le_antisymm (qzFst_le_of_lt hb_lt) (hfi₀k ▸ ?_)
            rcases eq_or_lt_of_le hle_b with heq | hlt
            · exact (congrArg qzFst heq).le
            · exact qzFst_le_of_lt hlt
          have hfar_b' : ¬ Int.natAbs (qzSnd (b i₀) - qzSnd (b j₀)) ≤ 2 * m + 1 :=
            fun hle ↦ hfar_b (qzAbsDiff_le_coe_iff.mpr ⟨hfi₀j₀, hle⟩)
          have hsz_ij : qzSnd (b i₀) < qzSnd (b j₀) := by
            rcases qz_lt_iff.mp hb_lt with h | ⟨_, h⟩
            · exact absurd hfi₀j₀ h.ne
            · exact h
          have hsz_jk : qzSnd (b j₀) ≤ qzSnd (b k) := by
            rcases eq_or_lt_of_le hle_b with heq | hlt
            · exact (congrArg qzSnd heq).le
            · rcases qz_lt_iff.mp hlt with h | ⟨_, h⟩
              · exact absurd (hfi₀j₀.symm.trans hfi₀k) h.ne
              · exact h.le
          rw [qzSnd_qzMk] at hdk; omega
        exact qz_far_right_step hak (lt_of_lt_of_le hy_bj₀ hle_b) (not_le_of_gt (hnear k)) hy_not
    · by_cases hR : R.Nonempty
      · obtain ⟨j₀, _, hj₀⟩ := R.exists_min_image a hR
        have hR_all : ∀ k : Fin n, x < a k := fun k ↦ by
          rcases lt_trichotomy (a k) x with h | h | h
          · exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩⟩ hL
          · exact absurd h.symm (hne k)
          · exact h
        let y : ℚ ×ₗ ℤ := qzMk (qzFst (b j₀)) (qzSnd (b j₀) - (m + 1 : ℤ))
        have hy_bj₀ : y < b j₀ :=
          qz_lt_iff.mpr (Or.inr ⟨qzFst_qzMk _ _, by rw [qzSnd_qzMk]; omega⟩)
        refine ⟨y, qzIndist_snoc (qzIndist_mono (by omega) hab) fun k ↦ ?_,
          fun hb0 ↦ by rw [qzFst_qzMk, hb0 j₀]⟩
        have hle_b : b j₀ ≤ b k :=
          (hab.le_iff j₀ k).mp (hj₀ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hR_all k⟩))
        exact qz_far_right_step (hR_all k) (lt_of_lt_of_le hy_bj₀ hle_b)
          (not_le_of_gt (hnear k))
          (not_qzAbsDiff_le_of_sub (qzFst_qzMk _ _) (qzSnd_qzMk _ _) hle_b)
      · have hempty : IsEmpty (Fin n) := ⟨fun i ↦ by
          rcases lt_trichotomy x (a i) with h | h | h
          · exact hR ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
          · exact hne i h
          · exact hL ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩⟩
        exact ⟨qzMk 0 0, qzIndist_iff.mpr fun i j ↦ Fin.lastCases
          (Fin.lastCases ⟨by simp, fun _ ↦ by simp⟩ (fun j' ↦ hempty.elim j'))
          (fun i' ↦ hempty.elim i') i j, fun _ ↦ qzFst_qzMk 0 0⟩

/-- One-step back-and-forth extension on `ℚ ×ₗ ℤ` for `qzIndist`. -/
theorem qzIndist_extend {m n : ℕ} {a b : Fin n → ℚ ×ₗ ℤ}
    (hab : qzIndist (2 * m + 1) a b) (x : ℚ ×ₗ ℤ) :
    ∃ y : ℚ ×ₗ ℤ, qzIndist m (Fin.snoc a x) (Fin.snoc b y) :=
  let ⟨y, hy, _⟩ := qzIndist_extend_fst_zero hab x
  ⟨y, hy⟩

/-- One-step back-and-forth extension on `ℤ` for `intIndist`. -/
theorem intIndist_extend {m n : ℕ} {a b : Fin n → ℤ}
    (hab : intIndist (2 * m + 1) a b) (x : ℤ) :
    ∃ y : ℤ, intIndist m (Fin.snoc a x) (Fin.snoc b y) := by
  have hab' : qzIndist (2 * m + 1) (fun i ↦ qzMk 0 (a i)) (fun i ↦ qzMk 0 (b i)) :=
    qzIndist_comp_qzMk_zero_iff.mpr hab
  obtain ⟨y', hy', hyfst⟩ := qzIndist_extend_fst_zero hab' (qzMk 0 x)
  have hfst : qzFst y' = 0 := hyfst (fun i ↦ qzFst_qzMk 0 (b i))
  refine ⟨qzSnd y', qzIndist_comp_qzMk_zero_iff.mp ?_⟩
  have h1 : (fun i : Fin (n + 1) ↦ qzMk 0 ((Fin.snoc a x : Fin (n + 1) → ℤ) i)) =
      Fin.snoc (fun i ↦ qzMk 0 (a i)) (qzMk 0 x) := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  have h2 : (fun i : Fin (n + 1) ↦ qzMk 0 ((Fin.snoc b (qzSnd y') : Fin (n + 1) → ℤ) i)) =
      Fin.snoc (fun i ↦ qzMk 0 (b i)) y' := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; rw [← hfst, qzMk_eta]
    · simp
  rwa [h1, h2]

/-- Mixed one-step forth extension from `ℤ` into `ℚ ×ₗ ℤ`. -/
theorem intQZIndist_extend_forth {m n : ℕ} {a : Fin n → ℤ} {b : Fin n → ℚ ×ₗ ℤ}
    (hab : qzIndist (2 * m + 1) (fun i ↦ qzMk 0 (a i)) b) (x : ℤ) :
    ∃ y : ℚ ×ₗ ℤ, qzIndist m (Fin.snoc (fun i ↦ qzMk 0 (a i)) (qzMk 0 x)) (Fin.snoc b y) :=
  qzIndist_extend hab (qzMk 0 x)

/-- Mixed one-step back extension from `ℚ ×ₗ ℤ` into `ℤ`. -/
theorem intQZIndist_extend_back {m n : ℕ} {a : Fin n → ℤ} {b : Fin n → ℚ ×ₗ ℤ}
    (hab : qzIndist (2 * m + 1) (fun i ↦ qzMk 0 (a i)) b) (y : ℚ ×ₗ ℤ) :
    ∃ x : ℤ, qzIndist m (Fin.snoc (fun i ↦ qzMk 0 (a i)) (qzMk 0 x)) (Fin.snoc b y) := by
  obtain ⟨x', hx', hxfst⟩ := qzIndist_extend_fst_zero (qzIndist_symm hab) y
  have hfst : qzFst x' = 0 := hxfst (fun i ↦ qzFst_qzMk 0 (a i))
  refine ⟨qzSnd x', qzIndist_symm ?_⟩
  have hx0 : qzMk 0 (qzSnd x') = x' := by rw [← hfst, qzMk_eta]
  rwa [hx0]

private lemma append_finSumFinEquiv {M : Type*} [LT M] {p k : ℕ} (v : Fin p → M) (xs : Fin k → M)
    (t : Language.strictOrder.Term (Fin p ⊕ Fin k)) :
    let _ := strictOrderStructure M
    t.realize (Sum.elim v xs) =
      Fin.append v xs (finSumFinEquiv (strictOrder.Term.toVar t)) := by
  rw [← strictOrder.Term.var_toVar t]
  cases strictOrder.Term.toVar t with
  | inl i => simp [Term.realize_var, finSumFinEquiv_apply_left, Fin.append_left]
  | inr j => simp [Term.realize_var, finSumFinEquiv_apply_right, Fin.append_right]

private lemma realize_strictOrder_rel_iff {M : Type*} [LT M] {p k : ℕ} (v : Fin p → M)
    (xs : Fin k → M) (ts : Fin 2 → Language.strictOrder.Term (Fin p ⊕ Fin k)) :
    @BoundedFormula.Realize Language.strictOrder M (strictOrderStructure M) _ k
        (.rel StrictOrderRel.lt ts) v xs ↔
      Fin.append v xs (finSumFinEquiv (strictOrder.Term.toVar (ts 0))) <
        Fin.append v xs (finSumFinEquiv (strictOrder.Term.toVar (ts 1))) := by
  let _ := strictOrderStructure M
  have hrel := relMap_ltSymb (L := Language.strictOrder)
    (fun i : Fin 2 ↦ (ts i).realize (Sum.elim v xs))
  change Structure.RelMap (ltSymb : Language.strictOrder.Relations 2)
    (fun i : Fin 2 ↦ (ts i).realize (Sum.elim v xs)) ↔ _
  rw [hrel, append_finSumFinEquiv, append_finSumFinEquiv]

private lemma realize_boundedFormula_of_extend {M N : Type*} [LT M] [LT N]
    (P : ℕ → ∀ {n : ℕ}, (Fin n → M) → (Fin n → N) → Prop)
    (hmono : ∀ {d₁ d₂ n} {a : Fin n → M} {b : Fin n → N}, d₁ ≤ d₂ → P d₂ a b → P d₁ a b)
    (heq : ∀ {d n} {a : Fin n → M} {b : Fin n → N} (i j : Fin n),
      P d a b → (a i = a j ↔ b i = b j))
    (hlt : ∀ {d n} {a : Fin n → M} {b : Fin n → N} (i j : Fin n),
      P d a b → (a i < a j ↔ b i < b j))
    (hf : ∀ {d n} {a : Fin n → M} {b : Fin n → N},
      P (2 * d + 1) a b → ∀ x : M, ∃ y : N, P d (Fin.snoc a x) (Fin.snoc b y))
    (hb : ∀ {d n} {a : Fin n → M} {b : Fin n → N},
      P (2 * d + 1) a b → ∀ y : N, ∃ x : M, P d (Fin.snoc a x) (Fin.snoc b y))
    {p k : ℕ} (φ : Language.strictOrder.BoundedFormula (Fin p) k)
    {v₁ : Fin p → M} {xs₁ : Fin k → M} {v₂ : Fin p → N} {xs₂ : Fin k → N}
    (h : P (boundSeq (formulaDepth φ)) (Fin.append v₁ xs₁) (Fin.append v₂ xs₂)) :
    @BoundedFormula.Realize Language.strictOrder M (strictOrderStructure M) _ k φ v₁ xs₁ ↔
      @BoundedFormula.Realize Language.strictOrder N (strictOrderStructure N) _ k φ v₂ xs₂ := by
  induction φ generalizing v₁ v₂ with
  | falsum => rfl
  | equal t₁ t₂ =>
    let _ := strictOrderStructure M
    change t₁.realize (Sum.elim v₁ xs₁) = t₂.realize (Sum.elim v₁ xs₁) ↔ _
    let _ := strictOrderStructure N
    change _ ↔ t₁.realize (Sum.elim v₂ xs₂) = t₂.realize (Sum.elim v₂ xs₂)
    rw [append_finSumFinEquiv (M := M), append_finSumFinEquiv (M := M),
      append_finSumFinEquiv (M := N), append_finSumFinEquiv (M := N)]
    exact heq _ _ h
  | rel R ts =>
    cases R
    rw [realize_strictOrder_rel_iff v₁ xs₁ ts, realize_strictOrder_rel_iff v₂ xs₂ ts]
    exact hlt _ _ h
  | imp φ ψ ih₁ ih₂ =>
    exact imp_congr (ih₁ (hmono (boundSeq_mono (le_max_left _ _)) h))
      (ih₂ (hmono (boundSeq_mono (le_max_right _ _)) h))
  | all φ ih =>
    rw [formulaDepth_all, boundSeq_succ] at h
    let _ := strictOrderStructure M
    change (∀ x : M, @BoundedFormula.Realize Language.strictOrder M (strictOrderStructure M)
        _ _ φ v₁ (Fin.snoc xs₁ x)) ↔
      (∀ y : N, @BoundedFormula.Realize Language.strictOrder N (strictOrderStructure N)
        _ _ φ v₂ (Fin.snoc xs₂ y))
    constructor
    · intro hall y
      obtain ⟨x, hx⟩ := hb h y
      rw [← Fin.append_snoc, ← Fin.append_snoc] at hx
      exact (ih hx).mp (hall x)
    · intro hall x
      obtain ⟨y, hy⟩ := hf h x
      rw [← Fin.append_snoc, ← Fin.append_snoc] at hy
      exact (ih hy).mpr (hall y)

/-- Back-and-forth realization invariance on `ℚ ×ₗ ℤ` for bounded formulas of depth `d` under
`boundSeq d`-indistinguishable tuples. -/
theorem realize_boundedFormula_iff_of_qzIndist {p k : ℕ}
    (φ : Language.strictOrder.BoundedFormula (Fin p) k)
    {v₁ v₂ : Fin p → ℚ ×ₗ ℤ} {xs₁ xs₂ : Fin k → ℚ ×ₗ ℤ}
    (h : qzIndist (boundSeq (formulaDepth φ))
      (Fin.append v₁ xs₁) (Fin.append v₂ xs₂)) :
    @BoundedFormula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _ k
        φ v₁ xs₁ ↔
      @BoundedFormula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _ k
        φ v₂ xs₂ :=
  realize_boundedFormula_of_extend (fun d _ ↦ qzIndist d)
    (fun hle hab ↦ qzIndist_mono hle hab)
    (fun i j hab ↦ hab.eq_iff i j) (fun i j hab ↦ hab.lt_iff i j)
    (fun hab x ↦ qzIndist_extend hab x)
    (fun hab y ↦ let ⟨x, hx⟩ := qzIndist_extend (qzIndist_symm hab) y; ⟨x, qzIndist_symm hx⟩)
    φ h

/-- Realization invariance on `ℚ ×ₗ ℤ` for strict-order formulas `φ : Formula (Fin n)`. -/
theorem realize_iff_of_indist {n : ℕ} (φ : Language.strictOrder.Formula (Fin n))
    {a b : Fin n → ℚ ×ₗ ℤ} (h : qzIndist (boundSeq (formulaDepth φ)) a b) :
    @Formula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _ φ a ↔
      @Formula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _ φ b := by
  have h' : qzIndist (boundSeq (formulaDepth φ))
      (Fin.append a ![]) (Fin.append b ![]) := by
    have ha : Fin.append a (![] : Fin 0 → ℚ ×ₗ ℤ) = a := by ext i; exact Fin.append_left a ![] i
    have hb : Fin.append b (![] : Fin 0 → ℚ ×ₗ ℤ) = b := by ext i; exact Fin.append_left b ![] i
    rwa [ha, hb]
  exact realize_boundedFormula_iff_of_qzIndist φ h'

/-- Mixed back-and-forth realization invariance between `ℤ` and `ℚ ×ₗ ℤ`. -/
theorem realize_boundedFormula_int_qz_iff_of_qzIndist {p k : ℕ}
    (φ : Language.strictOrder.BoundedFormula (Fin p) k)
    {v₁ : Fin p → ℤ} {xs₁ : Fin k → ℤ} {v₂ : Fin p → ℚ ×ₗ ℤ} {xs₂ : Fin k → ℚ ×ₗ ℤ}
    (h : qzIndist (boundSeq (formulaDepth φ))
      (fun i ↦ qzMk 0 (Fin.append v₁ xs₁ i)) (Fin.append v₂ xs₂)) :
    @BoundedFormula.Realize Language.strictOrder ℤ (strictOrderStructure _) _ k φ v₁ xs₁ ↔
      @BoundedFormula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _ k
        φ v₂ xs₂ := by
  have snoc_eq : ∀ {n} (u : Fin n → ℤ) (x : ℤ),
      (fun i ↦ qzMk 0 ((Fin.snoc u x : Fin (n + 1) → ℤ) i)) =
        Fin.snoc (fun i ↦ qzMk 0 (u i)) (qzMk 0 x) := by
    intro n u x; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  exact realize_boundedFormula_of_extend (fun d _ a b ↦ qzIndist d (fun i ↦ qzMk 0 (a i)) b)
    (fun hle hab ↦ qzIndist_mono hle hab)
    (fun i j hab ↦ by simpa [qzMk_inj] using hab.eq_iff i j)
    (fun i j hab ↦ by simpa [qzMk_lt_iff] using hab.lt_iff i j)
    (fun hab x ↦ by
      obtain ⟨y, hy⟩ := intQZIndist_extend_forth hab x
      exact ⟨y, by rwa [snoc_eq]⟩)
    (fun hab y ↦ by
      obtain ⟨x, hx⟩ := intQZIndist_extend_back hab y
      exact ⟨x, by rwa [snoc_eq]⟩)
    φ h

/-- Realization invariance on `ℤ` for strict-order formulas `φ : Formula (Fin n)`. -/
theorem realize_int_iff_of_intIndist {n : ℕ} (φ : Language.strictOrder.Formula (Fin n))
    {a b : Fin n → ℤ} (h : intIndist (boundSeq (formulaDepth φ)) a b) :
    @Formula.Realize Language.strictOrder ℤ (strictOrderStructure _) _ φ a ↔
      @Formula.Realize Language.strictOrder ℤ (strictOrderStructure _) _ φ b := by
  have append_eq : ∀ u : Fin n → ℤ,
      Fin.append (fun i ↦ qzMk 0 (u i)) (![] : Fin 0 → ℚ ×ₗ ℤ) =
        fun i ↦ qzMk 0 (Fin.append u (![] : Fin 0 → ℤ) i) := fun u ↦ by
    have h1 : Fin.append (fun i ↦ qzMk 0 (u i)) (![] : Fin 0 → ℚ ×ₗ ℤ) =
        fun i ↦ qzMk 0 (u i) := by
      ext i; exact Fin.append_left _ ![] i
    have h2 : Fin.append u (![] : Fin 0 → ℤ) = u := by
      ext i; exact Fin.append_left _ ![] i
    rw [h1, h2]
    rfl
  have h1 := realize_boundedFormula_int_qz_iff_of_qzIndist φ
    (v₁ := a) (xs₁ := ![]) (v₂ := fun i ↦ qzMk 0 (a i)) (xs₂ := ![])
    (by rw [← append_eq])
  have h2 := realize_iff_of_indist φ (qzIndist_comp_qzMk_zero_iff.mpr h)
  have h3 := realize_boundedFormula_int_qz_iff_of_qzIndist φ
    (v₁ := b) (xs₁ := ![]) (v₂ := fun i ↦ qzMk 0 (b i)) (xs₂ := ![])
    (by rw [← append_eq])
  exact h1.trans (h2.trans h3.symm)

end BackAndForth

/-! ### 3. Lemma 3 (`m`), Elementary Embedding `ℤ ↪ₑ ℚ ×ₗ ℤ`, and $\aleph_0$-Saturation -/

section BoundaryAndSaturation

/-- Lemma 3 (`m`): every `∅`-definable relation `R` on `(ℚ ×ₗ ℤ, <)` has a finite boundary `m`.
-/
theorem lemma3_m {n : ℕ} {R : Set (Fin n → ℚ ×ₗ ℤ)}
    (hR : @Set.Definable (ℚ ×ₗ ℤ) ∅ Language.strictOrder (strictOrderStructure _) (Fin n) R) :
    ∃ m : ℕ, IsBoundary R m := by
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  rw [@Set.empty_definable_iff (ℚ ×ₗ ℤ) Language.strictOrder (strictOrderStructure _) _ _] at hR
  obtain ⟨φ, hφ⟩ := hR
  refine ⟨boundSeq (formulaDepth φ), isBoundary_iff.mpr fun a b hab ↦ ?_⟩
  rw [hφ, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact realize_iff_of_indist φ hab

/-- Every relation belonging to `qzSpaceOrder` has a finite boundary. -/
theorem exists_boundary_of_mem_qzSpaceOrder {n : ℕ} {R : Set (Fin n → ℚ ×ₗ ℤ)}
    (hR : R ∈ (@DefinabilitySpace.carrier Language.strictOrder (ℚ ×ₗ ℤ)
      (strictOrderStructure _) qzSpaceOrder n)) : ∃ m : ℕ, IsBoundary R m :=
  lemma3_m (@DefinabilitySpace.definable_of_mem Language.strictOrder (ℚ ×ₗ ℤ)
    (strictOrderStructure _) qzSpaceOrder n R hR)

/-- Lemma 3 (`m`) on `ℤ`: every `∅`-definable relation `R` on `(ℤ, <)` has a finite boundary `m`.
-/
theorem lemma3_m_int {n : ℕ} {R : Set (Fin n → ℤ)}
    (hR : @Set.Definable ℤ ∅ Language.strictOrder (strictOrderStructure _) (Fin n) R) :
    ∃ m : ℕ, IsIntBoundary R m := by
  let _ := strictOrderStructure ℤ
  rw [@Set.empty_definable_iff ℤ Language.strictOrder (strictOrderStructure _) _ _] at hR
  obtain ⟨φ, hφ⟩ := hR
  refine ⟨boundSeq (formulaDepth φ), isIntBoundary_iff.mpr fun a b hab ↦ ?_⟩
  rw [hφ, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact realize_int_iff_of_intIndist φ hab

/-- Canonical elementary embedding `z ↦ qzMk 0 z` of `(ℤ, <)` into `(ℚ ×ₗ ℤ, <)`. -/
def intToQZ :
    @FirstOrder.Language.ElementaryEmbedding Language.strictOrder ℤ (ℚ ×ₗ ℤ)
      (strictOrderStructure ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) :=
  let _ := strictOrderStructure ℤ
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  { toFun := fun z ↦ qzMk 0 z
    map_formula' := fun {n} φ a ↦ by
      have h1 : Fin.append (fun i ↦ qzMk 0 (a i)) (![] : Fin 0 → ℚ ×ₗ ℤ) =
          fun i ↦ qzMk 0 (a i) := by
        ext i; exact Fin.append_left _ ![] i
      have h2 : Fin.append a (![] : Fin 0 → ℤ) = a := by
        ext i; exact Fin.append_left _ ![] i
      exact (realize_boundedFormula_int_qz_iff_of_qzIndist φ
        (v₁ := a) (xs₁ := ![]) (v₂ := fun i ↦ qzMk 0 (a i)) (xs₂ := ![])
        (by rw [h1, h2]; exact qzIndist_refl _ _)).symm }

/-- Evaluation of `intToQZ` at an integer `z`. -/
@[simp] theorem intToQZ_apply (z : ℤ) : intToQZ z = qzMk 0 z := by
  rw [intToQZ]; rfl

private lemma exists_conj_not_realize {I : Type}
    {a : I → ℚ ×ₗ ℤ} {p : Set (Language.strictOrder.Formula (I ⊕ Unit))}
    (h_top : ⊤ ∈ p) (h_inf : ∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p)
    (S : Finset (ℚ ×ₗ ℤ))
    (hS : ∀ s ∈ S, ∃ φ ∈ p,
      ¬ @Formula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _
          φ (Sum.elim a (fun _ : Unit ↦ s))) :
    ∃ φ : Language.strictOrder.Formula (I ⊕ Unit), φ ∈ p ∧ ∀ s ∈ S,
      ¬ @Formula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _
          φ (Sum.elim a (fun _ : Unit ↦ s)) := by
  classical
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  induction S using Finset.induction_on with
  | empty => exact ⟨⊤, h_top, fun _ hs ↦ absurd hs (Finset.notMem_empty _)⟩
  | @insert s₀ S' hs₀ ih =>
    obtain ⟨φ₁, hφ₁p, hφ₁⟩ := hS s₀ (Finset.mem_insert_self _ _)
    obtain ⟨φ₂, hφ₂p, hφ₂⟩ := ih (fun s hs ↦ hS s (Finset.mem_insert_of_mem hs))
    refine ⟨φ₁ ⊓ φ₂, h_inf φ₁ hφ₁p φ₂ hφ₂p, fun s hs ↦ ?_⟩
    rw [Formula.realize_inf]
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact fun ⟨h1, _⟩ ↦ hφ₁ h1
    · exact fun ⟨_, h2⟩ ↦ hφ₂ s hs' h2

private lemma exists_gap_of_cut {F Ggap : Finset ℚ}
    (hG0 : (0 : ℚ) ∈ Ggap) (hGsub : ∀ q ∈ F, q - 1 ∈ Ggap ∧ q + 1 ∈ Ggap)
    (hGmid : ∀ q₁ ∈ F, ∀ q₂ ∈ F, (q₁ + q₂) / 2 ∈ Ggap)
    {A B : Finset ℚ} (hAF : A ⊆ F) (hBF : B ⊆ F) (hAB : ∀ r₁ ∈ A, ∀ r₂ ∈ B, r₁ < r₂) :
    ∃ q ∈ Ggap, (∀ r ∈ A, r < q) ∧ (∀ r ∈ B, q < r) := by
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
  · let q₁ := A.max' hA
    let q₂ := B.min' hB
    have hlt : q₁ < q₂ := hAB q₁ (A.max'_mem hA) q₂ (B.min'_mem hB)
    refine ⟨(q₁ + q₂) / 2, hGmid q₁ (hAF (A.max'_mem hA)) q₂ (hBF (B.min'_mem hB)),
      fun r hr ↦ lt_of_le_of_lt (A.le_max' r hr) (by linarith),
      fun r hr ↦ lt_of_lt_of_le (by linarith) (B.min'_le r hr)⟩
  · refine ⟨A.max' hA + 1, (hGsub _ (hAF (A.max'_mem hA))).2,
      fun r hr ↦ lt_of_le_of_lt (A.le_max' r hr) (by linarith),
      fun r hr ↦ absurd ⟨r, hr⟩ hB⟩
  · refine ⟨B.min' hB - 1, (hGsub _ (hBF (B.min'_mem hB))).1,
      fun r hr ↦ absurd ⟨r, hr⟩ hA,
      fun r hr ↦ lt_of_lt_of_le (by linarith) (B.min'_le r hr)⟩
  · exact ⟨0, hG0, fun r hr ↦ absurd ⟨r, hr⟩ hA, fun r hr ↦ absurd ⟨r, hr⟩ hB⟩

private lemma exists_gap_indist {I : Type} [Finite I] (a : I → ℚ ×ₗ ℤ)
    (F : Finset ℚ) (hF : ∀ q : ℚ, q ∈ F ↔ ∃ i : I, qzFst (a i) = q)
    (Ggap : Finset ℚ) (hG0 : (0 : ℚ) ∈ Ggap)
    (hGsub : ∀ q ∈ F, q - 1 ∈ Ggap ∧ q + 1 ∈ Ggap)
    (hGmid : ∀ q₁ ∈ F, ∀ q₂ ∈ F, (q₁ + q₂) / 2 ∈ Ggap)
    (Gsame : Finset (ℚ ×ₗ ℤ))
    (hGsame : ∀ i₁ i₂ : I, ∀ y : ℚ ×ₗ ℤ,
      qzFst (a i₁) = qzFst (a i₂) → qzFst y = qzFst (a i₁) →
      qzSnd (a i₁) ≤ qzSnd y → qzSnd y ≤ qzSnd (a i₂) → y ∈ Gsame)
    {y : ℚ ×ₗ ℤ} (hyG : y ∉ Ggap.image (fun q ↦ qzMk q 0) ∪ Gsame) :
    ∃ g ∈ Ggap.image (fun q ↦ qzMk q 0) ∪ Gsame,
      ∀ i : I, (a i < y ↔ a i < g) ∧ (y < a i ↔ g < a i) ∧ qzAbsDiff g (a i) = ⊤ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have hFi : ∀ i : I, qzFst (a i) ∈ F := fun i ↦ (hF _).mpr ⟨i, rfl⟩
  have hy_not_same : y ∉ Gsame := fun h ↦ hyG (Finset.mem_union_right _ h)
  have of_ab : ∀ (A B : Finset ℚ), A ⊆ F → B ⊆ F → (∀ r₁ ∈ A, ∀ r₂ ∈ B, r₁ < r₂) →
      (∀ i : I, (qzFst (a i) ∈ A ↔ a i < y) ∧ (qzFst (a i) ∈ B ↔ y < a i)) →
      (∀ i : I, qzFst (a i) ∈ A ∨ qzFst (a i) ∈ B) →
      ∃ g ∈ Ggap.image (fun r ↦ qzMk r 0) ∪ Gsame,
        ∀ i : I, (a i < y ↔ a i < g) ∧ (y < a i ↔ g < a i) ∧ qzAbsDiff g (a i) = ⊤ := by
    intro A B hAF hBF hAB hcut hcov
    obtain ⟨q, hqG, hAq, hqB⟩ := exists_gap_of_cut hG0 hGsub hGmid hAF hBF hAB
    refine ⟨qzMk q 0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hqG), fun i ↦ ?_⟩
    have hneq : q ≠ qzFst (a i) := fun h ↦
      (hcov i).elim (fun hA ↦ (hAq _ hA).ne h.symm) (fun hB ↦ (hqB _ hB).ne h)
    refine ⟨(hcut i).1.symm.trans
        ⟨fun hA ↦ qz_lt_iff.mpr (Or.inl (by rw [qzFst_qzMk]; exact hAq _ hA)),
          fun hlt ↦ ?_⟩,
      (hcut i).2.symm.trans
        ⟨fun hB ↦ qz_lt_iff.mpr (Or.inl (by rw [qzFst_qzMk]; exact hqB _ hB)),
          fun hlt ↦ ?_⟩,
      by rw [qzAbsDiff_eq_top_iff, qzFst_qzMk]; exact hneq⟩
    · rcases qz_lt_iff.mp hlt with hq' | ⟨heq, _⟩
      · rw [qzFst_qzMk] at hq'
        exact (hcov i).elim id (fun hB ↦ absurd (hq'.trans (hqB _ hB)) (lt_irrefl _))
      · rw [qzFst_qzMk] at heq; exact absurd heq.symm hneq
    · rcases qz_lt_iff.mp hlt with hq' | ⟨heq, _⟩
      · rw [qzFst_qzMk] at hq'
        exact (hcov i).elim (fun hA ↦ absurd ((hAq _ hA).trans hq') (lt_irrefl _)) id
      · rw [qzFst_qzMk] at heq; exact absurd heq hneq
  by_cases hFy : qzFst y ∈ F
  · let Fsame : Finset I := Finset.univ.filter (fun i ↦ qzFst (a i) = qzFst y)
    have hFsame : Fsame.Nonempty :=
      let ⟨i, hi⟩ := (hF _).mp hFy
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨iMin, hiMin_mem, hiMin⟩ := Fsame.exists_min_image (fun i ↦ qzSnd (a i)) hFsame
    obtain ⟨iMax, hiMax_mem, hiMax⟩ := Fsame.exists_max_image (fun i ↦ qzSnd (a i)) hFsame
    have hfiMin : qzFst (a iMin) = qzFst y := (Finset.mem_filter.mp hiMin_mem).2
    have hfiMax : qzFst (a iMax) = qzFst y := (Finset.mem_filter.mp hiMax_mem).2
    rcases lt_or_ge (qzSnd y) (qzSnd (a iMin)) with hbelow | hge_min
    · refine of_ab (F.filter (· < qzFst y)) (F.filter (qzFst y ≤ ·))
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun _ h₁ _ h₂ ↦ lt_of_lt_of_le (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
        (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_filter]
        rcases lt_trichotomy (qzFst (a i)) (qzFst y) with hlt | heq | hgt
        · exact ⟨⟨fun h ↦ qz_lt_iff.mpr (Or.inl h.2), fun _ ↦ ⟨hFi i, hlt⟩⟩,
            ⟨fun h ↦ absurd h.2 hlt.not_ge, fun hy ↦ absurd (qzFst_le_of_lt hy) hlt.not_ge⟩⟩
        · have hiFs : i ∈ Fsame := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
          have hy_lt : y < a i :=
            qz_lt_iff.mpr (Or.inr ⟨heq.symm, lt_of_lt_of_le hbelow (hiMin i hiFs)⟩)
          exact ⟨⟨fun h ↦ absurd (heq ▸ h.2) (lt_irrefl _),
              fun h ↦ absurd (h.trans hy_lt) (lt_irrefl _)⟩,
            ⟨fun _ ↦ hy_lt, fun _ ↦ ⟨hFi i, heq.symm.le⟩⟩⟩
        · exact ⟨⟨fun h ↦ absurd h.2 hgt.not_gt, fun ha ↦ absurd (qzFst_le_of_lt ha) hgt.not_ge⟩,
            ⟨fun _ ↦ qz_lt_iff.mpr (Or.inl hgt), fun _ ↦ ⟨hFi i, hgt.le⟩⟩⟩
      · rcases lt_or_ge (qzFst (a i)) (qzFst y) with hlt | hge
        · exact Or.inl (Finset.mem_filter.mpr ⟨hFi i, hlt⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hFi i, hge⟩)
    · rcases le_or_gt (qzSnd y) (qzSnd (a iMax)) with hle_max | habove
      · exact absurd (hGsame iMin iMax y (hfiMin.trans hfiMax.symm) hfiMin.symm hge_min hle_max)
          hy_not_same
      · refine of_ab (F.filter (· ≤ qzFst y)) (F.filter (qzFst y < ·))
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (fun _ h₁ _ h₂ ↦ lt_of_le_of_lt (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
          (fun i ↦ ?_) (fun i ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_filter]
          rcases lt_trichotomy (qzFst (a i)) (qzFst y) with hlt | heq | hgt
          · exact ⟨⟨fun _ ↦ qz_lt_iff.mpr (Or.inl hlt), fun _ ↦ ⟨hFi i, hlt.le⟩⟩,
              ⟨fun h ↦ absurd h.2 hlt.not_gt, fun hy ↦ absurd (qzFst_le_of_lt hy) hlt.not_ge⟩⟩
          · have hiFs : i ∈ Fsame := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
            have ha_lt : a i < y :=
              qz_lt_iff.mpr (Or.inr ⟨heq, lt_of_le_of_lt (hiMax i hiFs) habove⟩)
            exact ⟨⟨fun _ ↦ ha_lt, fun _ ↦ ⟨hFi i, heq.le⟩⟩,
              ⟨fun h ↦ absurd (heq ▸ h.2) (lt_irrefl _),
                fun h ↦ absurd (ha_lt.trans h) (lt_irrefl _)⟩⟩
          · exact ⟨⟨fun h ↦ absurd h.2 hgt.not_ge,
                fun ha ↦ absurd (qzFst_le_of_lt ha) hgt.not_ge⟩,
              ⟨fun _ ↦ qz_lt_iff.mpr (Or.inl hgt), fun _ ↦ ⟨hFi i, hgt⟩⟩⟩
        · rcases le_or_gt (qzFst (a i)) (qzFst y) with hle | hgt
          · exact Or.inl (Finset.mem_filter.mpr ⟨hFi i, hle⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hFi i, hgt⟩)
  · refine of_ab (F.filter (· < qzFst y)) (F.filter (qzFst y < ·))
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun _ h₁ _ h₂ ↦ (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2)
      (fun i ↦ ?_) (fun i ↦ ?_)
    · have hneq : qzFst (a i) ≠ qzFst y := fun h ↦ hFy (h ▸ hFi i)
      simp [Finset.mem_filter, hFi i, qz_lt_iff, hneq, hneq.symm]
    · have hneq : qzFst (a i) ≠ qzFst y := fun h ↦ hFy (h ▸ hFi i)
      rcases lt_or_gt_of_ne hneq with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hFi i, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hFi i, h⟩)

/-- `(ℚ ×ₗ ℤ, <)` is $\aleph_0$-saturated in `Language.strictOrder`. -/
theorem qz_isLambdaSaturated_aleph0 :
    @FirstOrder.Language.IsLambdaSaturated Language.strictOrder (ℚ ×ₗ ℤ)
      (strictOrderStructure _) Cardinal.aleph0 := by
  classical
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  rw [FirstOrder.Language.isLambdaSaturated_iff_forall_directed_one_type]
  intro I hI a p h_top h_inf h_sat
  have hIfin : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
  let _ : Fintype I := Fintype.ofFinite I
  let F : Finset ℚ := Finset.univ.image (fun i : I ↦ qzFst (a i))
  let Ggap : Finset ℚ :=
    (F.image (fun q ↦ q - 1)) ∪ (F.image (fun q ↦ q + 1)) ∪
      ((F ×ˢ F).image (fun pr ↦ (pr.1 + pr.2) / 2)) ∪ {0}
  let Gsame : Finset (ℚ ×ₗ ℤ) :=
    (Finset.univ ×ˢ Finset.univ).biUnion fun pr : I × I ↦
      if qzFst (a pr.1) = qzFst (a pr.2) then
        (Finset.Icc (qzSnd (a pr.1)) (qzSnd (a pr.2))).image
          (fun z ↦ qzMk (qzFst (a pr.1)) z)
      else ∅
  let G : Finset (ℚ ×ₗ ℤ) := Ggap.image (fun q ↦ qzMk q 0) ∪ Gsame
  by_cases hGsat : ∃ g ∈ G, ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ g))
  · obtain ⟨g, _, hg⟩ := hGsat
    exact ⟨g, hg⟩
  · push Not at hGsat
    obtain ⟨φStar, hφStar_p, hφStar⟩ := exists_conj_not_realize h_top h_inf G hGsat
    let k : ℕ := Fintype.card I
    let eI : I ≃ Fin k := Fintype.equivFin I
    let a' : Fin k → ℚ ×ₗ ℤ := a ∘ eI.symm
    let f : I ⊕ Unit ≃ Fin (k + 1) :=
      { toFun := Sum.elim (fun i ↦ (eI i).castSucc) (fun _ ↦ Fin.last k)
        invFun := Fin.lastCases (Sum.inr ()) (fun j ↦ Sum.inl (eI.symm j))
        left_inv := fun x ↦ by rcases x with i | ⟨⟩ <;> simp
        right_inv := fun j ↦ by refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp }
    have hf_snoc : ∀ x : ℚ ×ₗ ℤ, Fin.snoc a' x ∘ f = Sum.elim a (fun _ : Unit ↦ x) := by
      intro x; ext u; rcases u with i | ⟨⟩ <;> simp [f, a']
    let φRel : Language.strictOrder.Formula (Fin (k + 1)) := φStar.relabel f
    let mStar : ℕ := boundSeq (formulaDepth φRel)
    let Bfin : Finset (ℚ ×ₗ ℤ) :=
      Finset.univ.biUnion fun i : I ↦
        (Finset.Icc (-(mStar : ℤ)) (mStar : ℤ)).image
          (fun d ↦ qzMk (qzFst (a i)) (qzSnd (a i) + d))
    have hBmem : ∀ y : ℚ ×ₗ ℤ, φStar.Realize (Sum.elim a (fun _ : Unit ↦ y)) → y ∈ Bfin := by
      intro y hy
      by_contra hyB
      have hfar : ∀ i : I, ¬ qzAbsDiff y (a i) ≤ (mStar : ℕ) := by
        intro i hle
        rw [qzAbsDiff_le_coe_iff] at hle
        apply hyB
        dsimp [Bfin]
        rw [Finset.mem_biUnion]
        refine ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
          ⟨qzSnd y - qzSnd (a i), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
        have hz : qzSnd (a i) + (qzSnd y - qzSnd (a i)) = qzSnd y := by omega
        rw [hz, ← hle.1, qzMk_eta]
      have hyG : y ∉ G := fun hmem ↦ hφStar y hmem hy
      obtain ⟨g, hgG, hg⟩ := exists_gap_indist a F
        (fun q ↦ by simp [F]) Ggap
        (Finset.mem_union_right _ (Finset.mem_singleton_self 0))
        (fun q hq ↦ ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hq))),
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hq)))⟩)
        (fun q₁ hq₁ q₂ hq₂ ↦ Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(q₁, q₂), Finset.mem_product.mpr ⟨hq₁, hq₂⟩, rfl⟩)))
        Gsame
        (fun i₁ i₂ w hfq hw hlo hhi ↦ Finset.mem_biUnion.mpr
          ⟨(i₁, i₂), Finset.mem_univ _, by
            rw [ite_eq_left hfq]
            exact Finset.mem_image.mpr ⟨qzSnd w, Finset.mem_Icc.mpr ⟨hlo, hhi⟩,
              by rw [← hw, qzMk_eta]⟩⟩)
        hyG
      have hind : qzIndist mStar (Fin.snoc a' y) (Fin.snoc a' g) := by
        refine qzIndist_snoc (qzIndist_refl mStar a') fun j ↦ ?_
        have hj := hg (eI.symm j)
        refine ⟨hj.1, hj.2.1, fun hor ↦ ?_⟩
        rcases hor with hy_le | hg_le
        · exact absurd hy_le (hfar (eI.symm j))
        · dsimp [a'] at hg_le
          rw [hj.2.2] at hg_le
          exact absurd hg_le (by simp)
      have hy_rel : φRel.Realize (Fin.snoc a' y) := by
        dsimp [φRel]; rw [Formula.realize_relabel, hf_snoc y]; exact hy
      have hg_rel : φRel.Realize (Fin.snoc a' g) := (realize_iff_of_indist φRel hind).mp hy_rel
      dsimp [φRel] at hg_rel
      rw [Formula.realize_relabel, hf_snoc g] at hg_rel
      exact hφStar g hgG hg_rel
    by_contra hno
    push Not at hno
    obtain ⟨ψAll, hψAll_p, hψAll⟩ := exists_conj_not_realize h_top h_inf Bfin (fun c _ ↦ hno c)
    obtain ⟨y, hy⟩ := h_sat (φStar ⊓ ψAll) (h_inf φStar hφStar_p ψAll hψAll_p)
    rw [Formula.realize_inf] at hy
    exact hψAll y (hBmem y hy.1) hy.2

end BoundaryAndSaturation

end Papers.arxiv_2411_18181
