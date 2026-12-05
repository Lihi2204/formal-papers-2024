module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Billiards, Checkers, and
   Quadratic Reciprocity", arXiv:2401.17135, https://arxiv.org/abs/2401.17135. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2401_17135.EulerCriterion

/-!
# Arithmetic Billiards and the Legendre Symbol (Sections 3–4 Setup, arXiv:2401.17135v1)

This module formalizes Section 3 and the billiard symbol setup of Section 4 of Johan Wästlund's
paper *Billiards, Checkers, and Quadratic Reciprocity* (`arXiv:2401.17135v1`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2401_17135.billiardCoord`, `Papers.arxiv_2401_17135.billiardDir`,
  `Papers.arxiv_2401_17135.billiardPos`: discrete 1D and 2D arithmetic billiard trajectories on
  $[0, n] \times [0, m]$ (width $n$, height $m$) with direction signs.
* `Papers.arxiv_2401_17135.billiardRealCoord`, `Papers.arxiv_2401_17135.billiardRealPos`:
  continuous real-time $45^\circ$ trajectories at unit-diagonal speed, agreeing with the discrete
  trajectory at natural-number times (`billiardRealCoord_natCast`, `billiardRealPos_natCast`).
* `Papers.arxiv_2401_17135.billiardPos_isCorner_iff`,
  `Papers.arxiv_2401_17135.billiardPos_eq_bottom_unique`,
  `Papers.arxiv_2401_17135.exists_bottom_bounce_of_coprime`: corner-hitting characterization,
  bounce uniqueness on all four sides, and existence/uniqueness of even base bounces when
  $\gcd(m, n) = 1$.
* `Papers.arxiv_2401_17135.bottomBounceSign`, `Papers.arxiv_2401_17135.topBounceSign`,
  `Papers.arxiv_2401_17135.leftBounceSign`, `Papers.arxiv_2401_17135.rightBounceSign`:
  computable bounce signs along each side of the rectangle ($0$ for unvisited points).
* `Papers.arxiv_2401_17135.billiardSym`: the generalized billiard symbol $(m \mid n)$.
* `Papers.arxiv_2401_17135.billiard_timeAndSpace`: space-time congruence modulo $n$ along the
  base.
* `Papers.arxiv_2401_17135.billiardSym_eq_legendreSym`: equality of the billiard symbol with the
  Legendre symbol for prime width $p$, proved via `euler_criterion_legendreSym`.
* `Papers.arxiv_2401_17135.legendreSym_neg_one_of_billiards`,
  `Papers.arxiv_2401_17135.legendreSym_two_of_billiards`: the first and second supplementary laws
  of quadratic reciprocity proved via arithmetic billiards.

## Source correspondence

* `main.tex` (`arXiv:2401.17135v1`):
  * Section 3 (and Figure 1): `billiardCoord`, `billiardDir`, `billiardPos`,
    `billiardRealCoord`, `billiardRealPos`, `billiardPos_isCorner_iff`,
    `billiardPos_eq_bottom_unique`, `exists_bottom_bounce_of_coprime`,
    `billiardSym_five_seven_witness`.
  * Lemma 3: `billiard_timeAndSpace`.
  * Theorem 4: `billiardSym_eq_legendreSym`.
  * Proposition 5: `legendreSym_neg_one_of_billiards`, `legendreSym_two_of_billiards`.
  * Section 4 (setup and Remark 4): `bottomBounceSign`, `topBounceSign`,
    `leftBounceSign`, `rightBounceSign`, `billiardSym`, `billiardSym_eq_prod_times`,
    `billiardSym_five_eight_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2401_17135

/-! ### 1. 1D and 2D Billiard Trajectories -/

/-- The 1D discrete billiard coordinate on `[0, L]` at integer time `t` (`0` when `L = 0`). -/
def billiardCoord (L t : ℕ) : ℕ :=
  if L = 0 then 0
  else if (t / L) % 2 = 0 then t % L
  else L - t % L

theorem billiardCoord_def (L t : ℕ) :
    billiardCoord L t =
      if L = 0 then 0 else if (t / L) % 2 = 0 then t % L else L - t % L :=
  rfl

@[simp, grind =]
theorem billiardCoord_zero (L : ℕ) : billiardCoord L 0 = 0 := by
  by_cases hL : L = 0 <;> simp [billiardCoord_def, hL]

@[simp, grind =]
theorem zero_billiardCoord (t : ℕ) : billiardCoord 0 t = 0 := by
  simp [billiardCoord_def]

/-- The 1D billiard coordinate stays within `[0, L]`. -/
theorem billiardCoord_le (L t : ℕ) : billiardCoord L t ≤ L := by
  by_cases hL : L = 0
  · subst hL; simp
  · have hmod : t % L < L := Nat.mod_lt t (Nat.pos_of_ne_zero hL)
    simp only [billiardCoord_def, hL, ↓reduceIte]
    split_ifs <;> omega

/-- When `0 < L` and `L ∤ t`, the 1D billiard coordinate is strictly less than `L`. -/
theorem billiardCoord_lt {L t : ℕ} (hL : 0 < L) (hndvd : ¬ L ∣ t) : billiardCoord L t < L := by
  simp only [billiardCoord_def, hL.ne', ↓reduceIte]
  have hmod : t % L < L := Nat.mod_lt t hL
  have hpos : 0 < t % L := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  split_ifs <;> omega

@[simp, grind =]
theorem billiardCoord_add_two_mul (L k t : ℕ) :
    billiardCoord L (t + 2 * k * L) = billiardCoord L t := by
  by_cases hL : L = 0
  · subst hL; simp
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL
  have hdiv : (t + 2 * k * L) / L = t / L + 2 * k := Nat.add_mul_div_right t (2 * k) hL_pos
  have hmod : (t + 2 * k * L) % L = t % L := Nat.add_mul_mod_self_right t (2 * k) L
  have hmod_div : (t / L + 2 * k) % 2 = (t / L) % 2 := by omega
  simp only [billiardCoord_def, hL, ↓reduceIte, hdiv, hmod, hmod_div]

@[simp, grind =]
theorem billiardCoord_add_two_mul_right (L t : ℕ) :
    billiardCoord L (t + 2 * L) = billiardCoord L t := by
  simpa using billiardCoord_add_two_mul L 1 t

/-- The 1D billiard coordinate depends only on `t % (2 * L)`. -/
theorem billiardCoord_mod_two_mul (L t : ℕ) :
    billiardCoord L (t % (2 * L)) = billiardCoord L t := by
  have hdiv : t = t % (2 * L) + 2 * (t / (2 * L)) * L := by
    calc
      t = t % (2 * L) + 2 * L * (t / (2 * L)) := (Nat.mod_add_div t (2 * L)).symm
      _ = t % (2 * L) + 2 * (t / (2 * L)) * L := by ring
  conv_rhs => rw [hdiv]
  exact (billiardCoord_add_two_mul L (t / (2 * L)) (t % (2 * L))).symm

@[simp, grind =]
theorem billiardCoord_two_mul_sub (L t : ℕ) (ht : t ≤ 2 * L) :
    billiardCoord L (2 * L - t) = billiardCoord L t := by
  by_cases hL : L = 0
  · subst hL; simp
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Nat.sub_zero, billiardCoord_zero]
    simpa using billiardCoord_add_two_mul_right L 0
  by_cases htL : t < L
  · have h1 : 2 * L - t = L * 1 + (L - t) := by omega
    have hdiv1 : (2 * L - t) / L = 1 := by
      rw [h1, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod1 : (2 * L - t) % L = L - t := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv2 : t / L = 0 := Nat.div_eq_of_lt htL
    have hmod2 : t % L = t := Nat.mod_eq_of_lt htL
    simp only [billiardCoord_def, hL, ↓reduceIte, hdiv1, hmod1, hdiv2, hmod2]
    have h12 : ¬ (1 : ℕ) % 2 = 0 := by decide
    simp only [h12, ↓reduceIte]
    omega
  by_cases ht_eq : t = L
  · subst ht_eq
    rw [show 2 * t - t = t by omega]
  by_cases ht2L : t = 2 * L
  · subst ht2L
    simp only [Nat.sub_self, billiardCoord_zero]
    simpa using (billiardCoord_add_two_mul_right L 0).symm
  · have hdiv1 : (2 * L - t) / L = 0 := Nat.div_eq_of_lt (by omega)
    have hmod1 : (2 * L - t) % L = 2 * L - t := Nat.mod_eq_of_lt (by omega)
    have h1 : t = L * 1 + (t - L) := by omega
    have hdiv2 : t / L = 1 := by
      rw [h1, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod2 : t % L = t - L := by
      nth_rw 1 [h1]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [billiardCoord_def, hL, ↓reduceIte, hdiv1, hmod1, hdiv2, hmod2]
    have h12 : ¬ (1 : ℕ) % 2 = 0 := by decide
    simp only [h12, ↓reduceIte]
    omega

/-- Time-reversal symmetry of the 1D billiard coordinate about any multiple `2 * k * L`. -/
theorem billiardCoord_two_mul_mul_sub (L k t : ℕ) (ht : t ≤ 2 * k * L) :
    billiardCoord L (2 * k * L - t) = billiardCoord L t := by
  by_cases hL : L = 0
  · subst hL; simp
  have h2L : 0 < 2 * L := by omega
  rw [← billiardCoord_mod_two_mul L (2 * k * L - t), ← billiardCoord_mod_two_mul L t]
  by_cases hr : t % (2 * L) = 0
  · have hdvd : 2 * L ∣ t := Nat.dvd_of_mod_eq_zero hr
    have hdvd_sub : 2 * L ∣ 2 * k * L - t := Nat.dvd_sub ⟨k, by ring⟩ hdvd
    rw [Nat.mod_eq_zero_of_dvd hdvd_sub, hr]
  · have hlt : t % (2 * L) < 2 * L := Nat.mod_lt t h2L
    have hdm : 2 * L * (t / (2 * L)) + t % (2 * L) = t := Nat.div_add_mod t (2 * L)
    have hqk : t / (2 * L) < k := by
      by_contra hge
      have hle : 2 * k * L ≤ 2 * L * (t / (2 * L)) := by
        rw [show 2 * k * L = 2 * L * k by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    have heq : 2 * k * L - t = (2 * L - t % (2 * L)) + (k - t / (2 * L) - 1) * (2 * L) := by
      have hk_split : k = (t / (2 * L) + 1) + (k - t / (2 * L) - 1) := by omega
      have h2kL : 2 * k * L =
          2 * L * (t / (2 * L)) + 2 * L + (k - t / (2 * L) - 1) * (2 * L) := by
        conv_lhs => rw [hk_split]
        ring
      omega
    have hmod_sub : (2 * k * L - t) % (2 * L) = 2 * L - t % (2 * L) := by
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_sub]
    exact billiardCoord_two_mul_sub L (t % (2 * L)) hlt.le

@[simp, grind =]
theorem billiardCoord_mod_two {L t : ℕ} (hL : 0 < L) :
    billiardCoord L t % 2 = t % 2 := by
  simp only [billiardCoord_def, hL.ne', ↓reduceIte]
  have hdm : t = L * (t / L) + t % L := (Nat.div_add_mod t L).symm
  have hmod_lt : t % L < L := Nat.mod_lt t hL
  split_ifs with h
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
    have h2q : t = 2 * (q * L) + t % L := by
      calc
        t = L * (t / L) + t % L := hdm
        _ = L * (2 * q) + t % L := by rw [hq]
        _ = 2 * (q * L) + t % L := by ring
    conv_rhs => rw [h2q]
    omega
  · set q : ℕ := t / L / 2
    have hq : t / L = 2 * q + 1 := by omega
    have h2q : t = 2 * (q * L) + (L + t % L) := by
      calc
        t = L * (t / L) + t % L := hdm
        _ = L * (2 * q + 1) + t % L := by rw [hq]
        _ = 2 * (q * L) + (L + t % L) := by ring
    conv_rhs => rw [h2q]
    omega

@[simp, grind =]
theorem billiardCoord_eq_zero_iff {L t : ℕ} (hL : 0 < L) :
    billiardCoord L t = 0 ↔ 2 * L ∣ t := by
  simp only [billiardCoord_def, hL.ne', ↓reduceIte]
  have hmod_lt : t % L < L := Nat.mod_lt t hL
  split_ifs with h
  · rw [← Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro hLt
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      have htm : t = L * (t / L) := (Nat.mul_div_cancel' hLt).symm
      refine ⟨q, ?_⟩
      calc
        t = L * (t / L) := htm
        _ = L * (2 * q) := by rw [hq]
        _ = 2 * L * q := by ring
    · intro h2Lt
      exact dvd_trans ⟨2, by ring⟩ h2Lt
  · constructor
    · intro hsub
      omega
    · intro h2Lt
      rcases h2Lt with ⟨q, rfl⟩
      have hdiv : (2 * L * q) / L = 2 * q := by
        rw [show 2 * L * q = L * (2 * q) by ring, Nat.mul_div_right _ hL]
      rw [hdiv] at h
      omega

/-- Characterization of hitting the right/top endpoint `L` for `0 < L`. -/
theorem billiardCoord_eq_self_iff {L t : ℕ} (hL : 0 < L) :
    billiardCoord L t = L ↔ L ∣ t ∧ ¬ 2 * L ∣ t := by
  simp only [billiardCoord_def, hL.ne', ↓reduceIte]
  have hmod_lt : t % L < L := Nat.mod_lt t hL
  split_ifs with h
  · constructor
    · intro heq
      omega
    · rintro ⟨hLt, h2Lt⟩
      exfalso
      apply h2Lt
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      have htm : t = L * (t / L) := (Nat.mul_div_cancel' hLt).symm
      refine ⟨q, ?_⟩
      calc
        t = L * (t / L) := htm
        _ = L * (2 * q) := by rw [hq]
        _ = 2 * L * q := by ring
  · constructor
    · intro hsub
      have hmod0 : t % L = 0 := by omega
      have hLt : L ∣ t := Nat.dvd_of_mod_eq_zero hmod0
      refine ⟨hLt, ?_⟩
      rintro ⟨q, rfl⟩
      have hdiv : (2 * L * q) / L = 2 * q := by
        rw [show 2 * L * q = L * (2 * q) by ring, Nat.mul_div_right _ hL]
      rw [hdiv] at h
      omega
    · rintro ⟨hLt, _⟩
      rw [Nat.mod_eq_zero_of_dvd hLt, Nat.sub_zero]

/-- For `0 < L`, `billiardCoord L t` hits `0` or `L` if and only if `L ∣ t`. -/
theorem billiardCoord_eq_zero_or_self_iff {L t : ℕ} (hL : 0 < L) :
    (billiardCoord L t = 0 ∨ billiardCoord L t = L) ↔ L ∣ t := by
  rw [billiardCoord_eq_zero_iff hL, billiardCoord_eq_self_iff hL]
  constructor
  · rintro (h2L | ⟨hL', _⟩)
    · exact dvd_trans ⟨2, by ring⟩ h2L
    · exact hL'
  · intro hLt
    by_cases h2L : 2 * L ∣ t
    · exact Or.inl h2L
    · exact Or.inr ⟨hLt, h2L⟩

/-- When `0 < L` and `2 * L ∤ t`, `billiardCoord L t` is strictly positive. -/
theorem billiardCoord_pos {L t : ℕ} (hL : 0 < L) (hndvd : ¬ 2 * L ∣ t) :
    0 < billiardCoord L t :=
  Nat.pos_of_ne_zero fun h => hndvd ((billiardCoord_eq_zero_iff hL).mp h)

/-- The direction sign (`+1` or `-1`) of the 1D billiard coordinate on `[0, L]` at time `t`. -/
def billiardDir (L t : ℕ) : ℤ :=
  if (t / L) % 2 = 0 then 1 else -1

theorem billiardDir_def (L t : ℕ) :
    billiardDir L t = if (t / L) % 2 = 0 then 1 else -1 :=
  rfl

@[simp, grind =]
theorem billiardDir_zero (L : ℕ) : billiardDir L 0 = 1 := by
  simp [billiardDir_def]

@[simp, grind =]
theorem billiardDir_sq (L t : ℕ) : billiardDir L t ^ 2 = 1 := by
  simp only [billiardDir_def]
  split_ifs <;> norm_num

@[simp, grind =]
theorem billiardDir_mul_self (L t : ℕ) : billiardDir L t * billiardDir L t = 1 := by
  simp only [billiardDir_def]
  split_ifs <;> norm_num

/-- Every billiard direction sign is either `1` or `-1`. -/
theorem billiardDir_eq_one_or_neg_one (L t : ℕ) :
    billiardDir L t = 1 ∨ billiardDir L t = -1 := by
  simp only [billiardDir_def]
  split_ifs <;> simp

/-- The billiard direction sign is never `0`. -/
theorem billiardDir_ne_zero (L t : ℕ) : billiardDir L t ≠ 0 := by
  rcases billiardDir_eq_one_or_neg_one L t with h | h <;> simp [h]

@[simp, grind =]
theorem billiardDir_add_two_mul (L k t : ℕ) :
    billiardDir L (t + 2 * k * L) = billiardDir L t := by
  by_cases hL : L = 0
  · subst hL; simp [billiardDir_def]
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL
  have hdiv : (t + 2 * k * L) / L = t / L + 2 * k := Nat.add_mul_div_right t (2 * k) hL_pos
  have hmod_div : (t / L + 2 * k) % 2 = (t / L) % 2 := by omega
  simp only [billiardDir_def, hdiv, hmod_div]

/-- Time reversal negates `billiardDir` away from multiples of `L`. -/
theorem billiardDir_two_mul_sub {L t : ℕ} (hL : 0 < L) (ht : t ≤ 2 * L) (hndvd : ¬ L ∣ t) :
    billiardDir L (2 * L - t) = -billiardDir L t := by
  have hmod0 : t % L ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have ht_ne_L : t ≠ L := fun h => hndvd (by simp [h])
  rcases lt_or_gt_of_ne ht_ne_L with htL | htL
  · have h1 : 2 * L - t = L * 1 + (L - t) := by omega
    have hlt_sub : L - t < L := by
      have hpos : 0 < t := Nat.pos_of_ne_zero fun h => hndvd (by simp [h])
      omega
    have hdiv1 : (2 * L - t) / L = 1 := by
      rw [h1, Nat.mul_add_div hL, Nat.div_eq_of_lt hlt_sub, add_zero]
    have hdiv2 : t / L = 0 := Nat.div_eq_of_lt htL
    simp [billiardDir_def, hdiv1, hdiv2]
  · have hdiv1 : (2 * L - t) / L = 0 := Nat.div_eq_of_lt (by omega)
    have h1 : t = L * 1 + (t - L) := by omega
    have hlt_sub : t - L < L := by
      have hne_2L : t ≠ 2 * L := fun h => hndvd (by rw [h]; exact dvd_mul_left L 2)
      omega
    have hdiv2 : t / L = 1 := by
      rw [h1, Nat.mul_add_div hL, Nat.div_eq_of_lt hlt_sub, add_zero]
    simp [billiardDir_def, hdiv1, hdiv2]

/-- Modular congruence linking `billiardCoord L t` and `billiardDir L t * t` modulo `L`. -/
theorem billiardCoord_zmod_eq {L t : ℕ} (hL : 0 < L) :
    (billiardCoord L t : ZMod L) = (billiardDir L t : ZMod L) * (t : ZMod L) := by
  simp only [billiardCoord_def, billiardDir_def, hL.ne', ↓reduceIte]
  split_ifs with h
  · simp [ZMod.natCast_mod]
  · have hle : t % L ≤ L := (Nat.mod_lt t hL).le
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
    simp

/-- The 2D discrete billiard position on `[0, n] × [0, m]` (width `n`, height `m`) at time `t`. -/
def billiardPos (m n t : ℕ) : ℕ × ℕ :=
  (billiardCoord n t, billiardCoord m t)

theorem billiardPos_def (m n t : ℕ) :
    billiardPos m n t = (billiardCoord n t, billiardCoord m t) :=
  rfl

@[simp, grind =]
theorem billiardPos_fst (m n t : ℕ) : (billiardPos m n t).1 = billiardCoord n t :=
  rfl

@[simp, grind =]
theorem billiardPos_snd (m n t : ℕ) : (billiardPos m n t).2 = billiardCoord m t :=
  rfl

@[simp, grind =]
theorem billiardPos_zero (m n : ℕ) : billiardPos m n 0 = (0, 0) := by
  simp [billiardPos_def]

/-- The 2D discrete billiard position always lies in `[0, n] × [0, m]`. -/
theorem billiardPos_bounds (m n t : ℕ) :
    (billiardPos m n t).1 ≤ n ∧ (billiardPos m n t).2 ≤ m :=
  ⟨billiardCoord_le n t, billiardCoord_le m t⟩

@[simp, grind =]
theorem billiardPos_add_two_mul_lcm (m n k t : ℕ) :
    billiardPos m n (t + 2 * k * Nat.lcm m n) = billiardPos m n t := by
  obtain ⟨am, hm⟩ := Nat.dvd_lcm_left m n
  obtain ⟨an, hn⟩ := Nat.dvd_lcm_right m n
  simp only [billiardPos_def]
  have hx : billiardCoord n (t + 2 * k * Nat.lcm m n) = billiardCoord n t := by
    rw [hn, show 2 * k * (n * an) = 2 * (k * an) * n by ring]
    exact billiardCoord_add_two_mul n (k * an) t
  have hy : billiardCoord m (t + 2 * k * Nat.lcm m n) = billiardCoord m t := by
    rw [hm, show 2 * k * (m * am) = 2 * (k * am) * m by ring]
    exact billiardCoord_add_two_mul m (k * am) t
  rw [hx, hy]

/-- The continuous 1D billiard coordinate on `[0, L]` at real time `t` (`0` when `L = 0`), moving
at unit speed on each interval between wall reflections. -/
noncomputable def billiardRealCoord (L : ℕ) (t : ℝ) : ℝ :=
  if L = 0 then 0
  else
    let q : ℤ := ⌊t / (L : ℝ)⌋
    if q % 2 = 0 then t - (q : ℝ) * L else ((q + 1 : ℤ) : ℝ) * L - t

theorem billiardRealCoord_def (L : ℕ) (t : ℝ) :
    billiardRealCoord L t =
      if L = 0 then 0
      else
        let q : ℤ := ⌊t / (L : ℝ)⌋
        if q % 2 = 0 then t - (q : ℝ) * L else ((q + 1 : ℤ) : ℝ) * L - t :=
  rfl

/-- The continuous 2D billiard trajectory on `[0, n] × [0, m]` at real time `t`, moving at
$45^\circ$ angles at unit-diagonal speed. -/
noncomputable def billiardRealPos (m n : ℕ) (t : ℝ) : ℝ × ℝ :=
  (billiardRealCoord n t, billiardRealCoord m t)

theorem billiardRealPos_def (m n : ℕ) (t : ℝ) :
    billiardRealPos m n t = (billiardRealCoord n t, billiardRealCoord m t) :=
  rfl

/-- The continuous 1D billiard coordinate stays within `[0, L]`. -/
theorem billiardRealCoord_bounds (L : ℕ) (t : ℝ) :
    0 ≤ billiardRealCoord L t ∧ billiardRealCoord L t ≤ L := by
  by_cases hL : L = 0
  · subst hL; simp [billiardRealCoord_def]
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
  simp only [billiardRealCoord_def, hL, ↓reduceIte]
  set q : ℤ := ⌊t / (L : ℝ)⌋
  have hq_le : (q : ℝ) ≤ t / (L : ℝ) := Int.floor_le _
  have hlt_q : t / (L : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (q : ℝ) * L ≤ t := (le_div_iff₀ hL_pos).mp hq_le
  have h2 : t < ((q : ℝ) + 1) * L := (div_lt_iff₀ hL_pos).mp hlt_q
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- At natural-number times, the continuous 1D billiard coordinate agrees with `billiardCoord`. -/
theorem billiardRealCoord_natCast (L t : ℕ) :
    billiardRealCoord L (t : ℝ) = (billiardCoord L t : ℝ) := by
  by_cases hL : L = 0
  · subst hL; simp [billiardRealCoord_def, billiardCoord_def]
  have hL_nat : 0 < L := Nat.pos_of_ne_zero hL
  have hL_real : (0 : ℝ) < L := Nat.cast_pos.mpr hL_nat
  have hfloor : ⌊(t : ℝ) / (L : ℝ)⌋ = ((t / L : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hL_real]
      exact_mod_cast Nat.div_mul_le_self t L
    · rw [div_lt_iff₀ hL_real]
      have hlt : t < (t / L + 1) * L := by
        have hdm := Nat.div_add_mod t L
        have hml := Nat.mod_lt t hL_nat
        nlinarith
      exact_mod_cast hlt
  simp only [billiardRealCoord_def, billiardCoord_def, hL, ↓reduceIte, hfloor]
  have heven_iff : (((t / L : ℕ) : ℤ) % 2 = 0) ↔ ((t / L) % 2 = 0) := by omega
  have hdm : t = L * (t / L) + t % L := (Nat.div_add_mod t L).symm
  by_cases hpar : (t / L) % 2 = 0
  · have hpar_z : ((t / L : ℕ) : ℤ) % 2 = 0 := heven_iff.mpr hpar
    simp only [hpar_z, hpar, ↓reduceIte]
    have hsub : (t / L) * L ≤ t := Nat.div_mul_le_self t L
    have hmod_eq : t - (t / L) * L = t % L := by
      have hdm_z : (t : ℤ) = (L : ℤ) * ((t / L : ℕ) : ℤ) + ((t % L : ℕ) : ℤ) := by
        exact_mod_cast hdm
      zify [hsub]
      linarith
    rw [← hmod_eq, Nat.cast_sub hsub, Nat.cast_mul, Int.cast_natCast]
  · have hpar_z : ((t / L : ℕ) : ℤ) % 2 ≠ 0 := fun h => hpar (heven_iff.mp h)
    simp only [hpar_z, hpar, ↓reduceIte]
    have hmod_le : t % L ≤ L := (Nat.mod_lt t hL_nat).le
    have hle2 : t ≤ (t / L + 1) * L := by
      have hml := Nat.mod_lt t hL_nat
      nlinarith
    have hsub : L - t % L = (t / L + 1) * L - t := by
      have hdm_z : (t : ℤ) = (L : ℤ) * ((t / L : ℕ) : ℤ) + ((t % L : ℕ) : ℤ) := by
        exact_mod_cast hdm
      zify [hmod_le, hle2]
      linarith
    rw [hsub, Nat.cast_sub hle2]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]

/-- At natural-number times, the continuous 2D billiard trajectory agrees with `billiardPos`. -/
theorem billiardRealPos_natCast (m n t : ℕ) :
    billiardRealPos m n (t : ℝ) =
      (((billiardPos m n t).1 : ℝ), ((billiardPos m n t).2 : ℝ)) := by
  simp only [billiardRealPos_def, billiardPos_def, billiardRealCoord_natCast]

/-! ### 2. Corner-Hitting and Bounce Uniqueness -/

/-- For `0 < m` and `0 < n`, the billiard reaches a corner at time `t` if and only if
`Nat.lcm m n ∣ t`. -/
theorem billiardPos_isCorner_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℕ) :
    billiardPos m n t ∈ ({(0, 0), (n, 0), (0, m), (n, m)} : Set (ℕ × ℕ)) ↔
      Nat.lcm m n ∣ t := by
  have hmem :
      billiardPos m n t ∈ ({(0, 0), (n, 0), (0, m), (n, m)} : Set (ℕ × ℕ)) ↔
        (billiardCoord n t = 0 ∨ billiardCoord n t = n) ∧
          (billiardCoord m t = 0 ∨ billiardCoord m t = m) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, billiardPos_def, Prod.ext_iff]
    tauto
  rw [hmem, billiardCoord_eq_zero_or_self_iff hn, billiardCoord_eq_zero_or_self_iff hm,
    Nat.lcm_dvd_iff, and_comm]

/-- Any time `t` when the ball sits on the bottom side `(x, 0)` (with `0 < m`) satisfies
`2 * m ∣ t`. -/
theorem two_mul_dvd_of_billiardPos_eq_bottom {m n x t : ℕ} (hm : 0 < m)
    (ht_pos : billiardPos m n t = (x, 0)) : 2 * m ∣ t := by
  have h2 : billiardCoord m t = 0 := by simpa [billiardPos_def] using congr_arg Prod.snd ht_pos
  exact (billiardCoord_eq_zero_iff hm).mp h2

private lemma billiardCoord_eq_imp_modEq_or_add_dvd {n x t₁ t₂ : ℕ} (hn : 0 < n)
    (hx0 : 0 < x) (hxn : x < n)
    (h₁ : billiardCoord n t₁ = x) (h₂ : billiardCoord n t₂ = x) :
    t₁ % (2 * n) = t₂ % (2 * n) ∨ 2 * n ∣ t₁ + t₂ := by
  have classify : ∀ t, billiardCoord n t = x →
      t % (2 * n) = x ∨ t % (2 * n) = 2 * n - x := by
    intro t ht
    have hmod_lt : t % (2 * n) < 2 * n := Nat.mod_lt t (by omega)
    rw [← billiardCoord_mod_two_mul n t] at ht
    set r := t % (2 * n)
    by_cases hrn : r < n
    · have hdiv : r / n = 0 := Nat.div_eq_of_lt hrn
      have hmod : r % n = r := Nat.mod_eq_of_lt hrn
      simp only [billiardCoord_def, hn.ne', ↓reduceIte, hdiv, hmod] at ht
      exact Or.inl ht
    · have h1 : r = n * 1 + (r - n) := by omega
      have hdiv : r / n = 1 := by
        rw [h1, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : r % n = r - n := by
        nth_rw 1 [h1]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [billiardCoord_def, hn.ne', ↓reduceIte, hdiv, hmod] at ht
      have h12 : ¬ (1 : ℕ) % 2 = 0 := by decide
      simp only [h12, ↓reduceIte] at ht
      right
      omega
  rcases classify t₁ h₁ with h1a | h1b <;> rcases classify t₂ h₂ with h2a | h2b
  · exact Or.inl (by omega)
  · right
    have hsum : (t₁ + t₂) % (2 * n) = 0 := by
      rw [Nat.add_mod, h1a, h2b, show x + (2 * n - x) = 2 * n by omega, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hsum
  · right
    have hsum : (t₁ + t₂) % (2 * n) = 0 := by
      rw [Nat.add_mod, h1b, h2a, show (2 * n - x) + x = 2 * n by omega, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hsum
  · exact Or.inl (by omega)

private lemma bounce_time_unique_aux {m n x t₁ t₂ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx0 : 0 < x) (hxn : x < n)
    (ht₁0 : 0 < t₁) (ht₁L : t₁ < Nat.lcm m n)
    (ht₂0 : 0 < t₂) (ht₂L : t₂ < Nat.lcm m n)
    (hc₁ : billiardCoord n t₁ = x) (hc₂ : billiardCoord n t₂ = x)
    (hm₁ : m ∣ t₁) (hm₂ : m ∣ t₂) (h2m : 2 * m ∣ t₁ + t₂) :
    t₁ = t₂ := by
  rcases billiardCoord_eq_imp_modEq_or_add_dvd hn hx0 hxn hc₁ hc₂ with hmod | h2n
  · have hmod_n : t₁ ≡ t₂ [MOD n] := by
      have h1 : t₁ % n = t₁ % (2 * n) % n := (Nat.mod_mod_of_dvd t₁ ⟨2, by ring⟩).symm
      have h2 : t₂ % n = t₂ % (2 * n) % n := (Nat.mod_mod_of_dvd t₂ ⟨2, by ring⟩).symm
      rw [Nat.ModEq, h1, h2, hmod]
    have hmod_m : t₁ ≡ t₂ [MOD m] := by
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hm₁, Nat.mod_eq_zero_of_dvd hm₂]
    have hmod_lcm : t₁ ≡ t₂ [MOD Nat.lcm m n] :=
      Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨hmod_m, hmod_n⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt ht₁L, Nat.mod_eq_of_lt ht₂L] at hmod_lcm
    exact hmod_lcm
  · exfalso
    have hn_sum : n ∣ t₁ + t₂ := dvd_trans ⟨2, by ring⟩ h2n
    have hm_sum : m ∣ t₁ + t₂ := dvd_add hm₁ hm₂
    have hlcm_sum : Nat.lcm m n ∣ t₁ + t₂ := Nat.lcm_dvd hm_sum hn_sum
    have hsum_pos : 0 < t₁ + t₂ := add_pos ht₁0 ht₂0
    have hsum_eq : t₁ + t₂ = Nat.lcm m n := by
      rcases hlcm_sum with ⟨k, hk⟩
      have hk0 : 0 < k := by
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · simp at hk; omega
        · exact hkpos
      have hk2 : k < 2 := by
        by_contra hge
        have hle : 2 * Nat.lcm m n ≤ Nat.lcm m n * k := by nlinarith
        omega
      have hk1 : k = 1 := by omega
      rw [hk, hk1, mul_one]
    rw [hsum_eq] at h2m h2n
    set L := Nat.lcm m n
    have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' hn.ne')
    rcases h2m with ⟨a, ha⟩
    rcases h2n with ⟨b, hb⟩
    have hm_half : m ∣ L / 2 := by
      refine ⟨a, ?_⟩
      rw [ha, mul_assoc, Nat.mul_div_right _ (by decide)]
    have hn_half : n ∣ L / 2 := by
      refine ⟨b, ?_⟩
      rw [hb, mul_assoc, Nat.mul_div_right _ (by decide)]
    have hlcm_half : L ∣ L / 2 := Nat.lcm_dvd hm_half hn_half
    have hhalf_pos : 0 < L / 2 := by omega
    have hle : L ≤ L / 2 := Nat.le_of_dvd hhalf_pos hlcm_half
    omega

/-- Uniqueness of bounce times along the interior of the bottom side `(0, n) × {0}` before the
first corner at `Nat.lcm m n`. -/
theorem billiardPos_eq_bottom_unique {m n x t₁ t₂ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx0 : 0 < x) (hxn : x < n)
    (ht₁0 : 0 < t₁) (ht₁L : t₁ < Nat.lcm m n)
    (ht₂0 : 0 < t₂) (ht₂L : t₂ < Nat.lcm m n)
    (h₁ : billiardPos m n t₁ = (x, 0)) (h₂ : billiardPos m n t₂ = (x, 0)) :
    t₁ = t₂ := by
  simp only [billiardPos_def, Prod.ext_iff] at h₁ h₂
  have h2m₁ : 2 * m ∣ t₁ := (billiardCoord_eq_zero_iff hm).mp h₁.2
  have h2m₂ : 2 * m ∣ t₂ := (billiardCoord_eq_zero_iff hm).mp h₂.2
  exact bounce_time_unique_aux hm hn hx0 hxn ht₁0 ht₁L ht₂0 ht₂L h₁.1 h₂.1
    (dvd_trans ⟨2, by ring⟩ h2m₁) (dvd_trans ⟨2, by ring⟩ h2m₂) (dvd_add h2m₁ h2m₂)

/-- Uniqueness of bounce times along the interior of the top side `(0, n) × {m}` before the
first corner at `Nat.lcm m n`. -/
theorem billiardPos_eq_top_unique {m n x t₁ t₂ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx0 : 0 < x) (hxn : x < n)
    (ht₁0 : 0 < t₁) (ht₁L : t₁ < Nat.lcm m n)
    (ht₂0 : 0 < t₂) (ht₂L : t₂ < Nat.lcm m n)
    (h₁ : billiardPos m n t₁ = (x, m)) (h₂ : billiardPos m n t₂ = (x, m)) :
    t₁ = t₂ := by
  simp only [billiardPos_def, Prod.ext_iff] at h₁ h₂
  obtain ⟨hm₁, hn2m₁⟩ := (billiardCoord_eq_self_iff hm).mp h₁.2
  obtain ⟨hm₂, hn2m₂⟩ := (billiardCoord_eq_self_iff hm).mp h₂.2
  obtain ⟨k₁, hk₁⟩ := hm₁
  obtain ⟨k₂, hk₂⟩ := hm₂
  have hk₁_odd : k₁ % 2 = 1 := by
    by_contra hev
    apply hn2m₁
    refine ⟨k₁ / 2, ?_⟩
    rw [hk₁]
    have hq : k₁ = 2 * (k₁ / 2) := by omega
    calc
      m * k₁ = m * (2 * (k₁ / 2)) := by nth_rw 1 [hq]
      _ = 2 * m * (k₁ / 2) := by ring
  have hk₂_odd : k₂ % 2 = 1 := by
    by_contra hev
    apply hn2m₂
    refine ⟨k₂ / 2, ?_⟩
    rw [hk₂]
    have hq : k₂ = 2 * (k₂ / 2) := by omega
    calc
      m * k₂ = m * (2 * (k₂ / 2)) := by nth_rw 1 [hq]
      _ = 2 * m * (k₂ / 2) := by ring
  have h2m_sum : 2 * m ∣ t₁ + t₂ := by
    refine ⟨(k₁ + k₂) / 2, ?_⟩
    rw [hk₁, hk₂]
    have hsum_even : 2 * ((k₁ + k₂) / 2) = k₁ + k₂ := by omega
    calc
      m * k₁ + m * k₂ = m * (k₁ + k₂) := (mul_add m k₁ k₂).symm
      _ = m * (2 * ((k₁ + k₂) / 2)) := by rw [hsum_even]
      _ = 2 * m * ((k₁ + k₂) / 2) := by ring
  exact bounce_time_unique_aux hm hn hx0 hxn ht₁0 ht₁L ht₂0 ht₂L h₁.1 h₂.1
    ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h2m_sum

/-- Uniqueness of bounce times along the interior of the left side `{0} × (0, m)` before the
first corner at `Nat.lcm m n`. -/
theorem billiardPos_eq_left_unique {m n y t₁ t₂ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hy0 : 0 < y) (hym : y < m)
    (ht₁0 : 0 < t₁) (ht₁L : t₁ < Nat.lcm m n)
    (ht₂0 : 0 < t₂) (ht₂L : t₂ < Nat.lcm m n)
    (h₁ : billiardPos m n t₁ = (0, y)) (h₂ : billiardPos m n t₂ = (0, y)) :
    t₁ = t₂ := by
  rw [Nat.lcm_comm] at ht₁L ht₂L
  simp only [billiardPos_def, Prod.ext_iff] at h₁ h₂
  exact billiardPos_eq_bottom_unique hn hm hy0 hym ht₁0 ht₁L ht₂0 ht₂L
    (by simp [billiardPos_def, h₁.1, h₁.2]) (by simp [billiardPos_def, h₂.1, h₂.2])

/-- Uniqueness of bounce times along the interior of the right side `{n} × (0, m)` before the
first corner at `Nat.lcm m n`. -/
theorem billiardPos_eq_right_unique {m n y t₁ t₂ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hy0 : 0 < y) (hym : y < m)
    (ht₁0 : 0 < t₁) (ht₁L : t₁ < Nat.lcm m n)
    (ht₂0 : 0 < t₂) (ht₂L : t₂ < Nat.lcm m n)
    (h₁ : billiardPos m n t₁ = (n, y)) (h₂ : billiardPos m n t₂ = (n, y)) :
    t₁ = t₂ := by
  rw [Nat.lcm_comm] at ht₁L ht₂L
  simp only [billiardPos_def, Prod.ext_iff] at h₁ h₂
  exact billiardPos_eq_top_unique hn hm hy0 hym ht₁0 ht₁L ht₂0 ht₂L
    (by simp [billiardPos_def, h₁.1, h₁.2]) (by simp [billiardPos_def, h₂.1, h₂.2])

private lemma billiardCoord_times_mem_even_bounds {m n j : ℕ} (_hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (hj1 : 1 ≤ j) (hjn : j ≤ (n - 1) / 2) :
    0 < billiardCoord n (2 * j * m) ∧ billiardCoord n (2 * j * m) < n ∧
      billiardCoord n (2 * j * m) % 2 = 0 := by
  have h2jn : 0 < 2 * j ∧ 2 * j < n := by omega
  have hndvd_n : ¬ n ∣ 2 * j * m := by
    intro hdvd
    have hdvd' : n ∣ 2 * j := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hle : n ≤ 2 * j := Nat.le_of_dvd h2jn.1 hdvd'
    omega
  have hndvd_2n : ¬ 2 * n ∣ 2 * j * m := fun h => hndvd_n (dvd_trans ⟨2, by ring⟩ h)
  refine ⟨billiardCoord_pos hn hndvd_2n, billiardCoord_lt hn hndvd_n, ?_⟩
  rw [billiardCoord_mod_two hn, mul_assoc, Nat.mul_mod_right]

private lemma injOn_billiardCoord_times {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    Set.InjOn (fun j => billiardCoord n (2 * j * m)) (Finset.Icc 1 ((n - 1) / 2) : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ hjeq
  rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  have hb := billiardCoord_times_mem_even_bounds hm hn hcop hj₁.1 hj₁.2
  have h2j₁n : 2 * j₁ < n := by omega
  have h2j₂n : 2 * j₂ < n := by omega
  have hlcm : Nat.lcm m n = m * n := hcop.lcm_eq_mul
  have hm₁ : billiardCoord m (2 * j₁ * m) = 0 :=
    (billiardCoord_eq_zero_iff hm).mpr ⟨j₁, by ring⟩
  have hm₂ : billiardCoord m (2 * j₂ * m) = 0 :=
    (billiardCoord_eq_zero_iff hm).mpr ⟨j₂, by ring⟩
  have ht_eq : 2 * j₁ * m = 2 * j₂ * m :=
    billiardPos_eq_bottom_unique hm hn hb.1 hb.2.1
      (by nlinarith) (by rw [hlcm]; nlinarith)
      (by nlinarith) (by rw [hlcm]; nlinarith)
      (by simp [billiardPos_def, hm₁]) (by simp [billiardPos_def, ← hjeq, hm₂])
  have heq2 : 2 * j₁ = 2 * j₂ := Nat.eq_of_mul_eq_mul_right hm ht_eq
  omega

private lemma even_bounce_image_eq {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    (Finset.Icc 1 ((n - 1) / 2)).image (fun j => billiardCoord n (2 * j * m)) =
      (Finset.Icc 1 ((n - 1) / 2)).image (fun k => 2 * k) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  set K := Finset.Icc 1 ((n - 1) / 2)
  set f : ℕ → ℕ := fun j => billiardCoord n (2 * j * m)
  have hsub : K.image f ⊆ K.image (fun k => 2 * k) := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    have hb := billiardCoord_times_mem_even_bounds hm hn hcop hj.1 hj.2
    have hpos : 0 < f j := hb.1
    have hlt : f j < n := hb.2.1
    have hev : f j % 2 = 0 := hb.2.2
    rw [Finset.mem_image]
    refine ⟨f j / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hcard : (K.image (fun k => 2 * k)).card ≤ (K.image f).card := by
    rw [Finset.card_image_of_injOn (injOn_billiardCoord_times hm hn hcop),
      Finset.card_image_of_injective K (fun a b h => by omega)]
  exact Finset.eq_of_subset_of_card_le hsub hcard

/-- When `m` and `n` are coprime, every even interior point `(x, 0)` on the base (`0 < x < n`)
is visited at a unique time `t ∈ (0, Nat.lcm m n)`. -/
theorem exists_bottom_bounce_of_coprime {m n x : ℕ} (hcop : Nat.Coprime m n)
    (hx0 : 0 < x) (hxn : x < n) (hx_even : Even x) :
    ∃! t : ℕ, t ∈ Finset.Ioo 0 (Nat.lcm m n) ∧ billiardPos m n t = (x, 0) := by
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    rw [Nat.coprime_zero_left] at hcop
    omega
  have hn : 0 < n := lt_trans hx0 hxn
  rcases hx_even with ⟨k, rfl⟩
  have hk_mem : k ∈ Finset.Icc 1 ((n - 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hx_mem : k + k ∈ (Finset.Icc 1 ((n - 1) / 2)).image (fun i => 2 * i) :=
    Finset.mem_image.mpr ⟨k, hk_mem, by omega⟩
  rw [← even_bounce_image_eq hm hcop, Finset.mem_image] at hx_mem
  rcases hx_mem with ⟨j, hj, hj_eq⟩
  rw [Finset.mem_Icc] at hj
  have h2jn : 2 * j < n := by omega
  have ht0 : 0 < 2 * j * m := by nlinarith
  have htL : 2 * j * m < Nat.lcm m n := by
    rw [hcop.lcm_eq_mul]
    nlinarith
  have hpos : billiardPos m n (2 * j * m) = (k + k, 0) := by
    simp only [billiardPos_def, Prod.ext_iff, hj_eq, true_and]
    exact (billiardCoord_eq_zero_iff hm).mpr ⟨j, by ring⟩
  refine ⟨2 * j * m, ⟨Finset.mem_Ioo.mpr ⟨ht0, htL⟩, hpos⟩, ?_⟩
  rintro t ⟨ht_mem, ht_pos⟩
  rw [Finset.mem_Ioo] at ht_mem
  exact billiardPos_eq_bottom_unique hm hn hx0 hxn ht_mem.1 ht_mem.2 ht0 htL ht_pos hpos

/-! ### 3. Bounce Signs Along the Four Sides -/

/-- Sign of the bounce at `(x, 0)` along the bottom side of the `[0, n] × [0, m]` rectangle,
returning `0` when `(x, 0)` is unvisited or not an interior point. -/
def bottomBounceSign (m n x : ℕ) : ℤ :=
  if 0 < x ∧ x < n then
    ∑ t ∈ Finset.Ioo 0 (Nat.lcm m n),
      if billiardPos m n t = (x, 0) then billiardDir n t else 0
  else 0

/-- Sign of the bounce at `(x, m)` along the top side of the `[0, n] × [0, m]` rectangle,
returning `0` when `(x, m)` is unvisited or not an interior point. -/
def topBounceSign (m n x : ℕ) : ℤ :=
  if 0 < x ∧ x < n then
    ∑ t ∈ Finset.Ioo 0 (Nat.lcm m n),
      if billiardPos m n t = (x, m) then billiardDir n t else 0
  else 0

/-- Sign of the bounce at `(0, y)` along the left side of the `[0, n] × [0, m]` rectangle,
returning `0` when `(0, y)` is unvisited or not an interior point. -/
def leftBounceSign (m n y : ℕ) : ℤ :=
  if 0 < y ∧ y < m then
    ∑ t ∈ Finset.Ioo 0 (Nat.lcm m n),
      if billiardPos m n t = (0, y) then billiardDir m t else 0
  else 0

/-- Sign of the bounce at `(n, y)` along the right side of the `[0, n] × [0, m]` rectangle,
returning `0` when `(n, y)` is unvisited or not an interior point. -/
def rightBounceSign (m n y : ℕ) : ℤ :=
  if 0 < y ∧ y < m then
    ∑ t ∈ Finset.Ioo 0 (Nat.lcm m n),
      if billiardPos m n t = (n, y) then billiardDir m t else 0
  else 0

theorem bottomBounceSign_def (m n x : ℕ) :
    bottomBounceSign m n x =
      if 0 < x ∧ x < n then
        ∑ t ∈ Finset.Ioo 0 (Nat.lcm m n),
          if billiardPos m n t = (x, 0) then billiardDir n t else 0
      else 0 :=
  rfl

theorem topBounceSign_def (m n x : ℕ) :
    topBounceSign m n x =
      if 0 < x ∧ x < n then
        ∑ t ∈ Finset.Ioo 0 (Nat.lcm m n),
          if billiardPos m n t = (x, m) then billiardDir n t else 0
      else 0 :=
  rfl

theorem leftBounceSign_def (m n y : ℕ) :
    leftBounceSign m n y =
      if 0 < y ∧ y < m then
        ∑ t ∈ Finset.Ioo 0 (Nat.lcm m n),
          if billiardPos m n t = (0, y) then billiardDir m t else 0
      else 0 :=
  rfl

theorem rightBounceSign_def (m n y : ℕ) :
    rightBounceSign m n y =
      if 0 < y ∧ y < m then
        ∑ t ∈ Finset.Ioo 0 (Nat.lcm m n),
          if billiardPos m n t = (n, y) then billiardDir m t else 0
      else 0 :=
  rfl

/-- Reflecting across the diagonal `x = y` identifies left bounce signs with bottom bounce signs of
the transposed rectangle. -/
theorem leftBounceSign_eq_bottomBounceSign (m n y : ℕ) :
    leftBounceSign m n y = bottomBounceSign n m y := by
  simp only [leftBounceSign_def, bottomBounceSign_def, Nat.lcm_comm]
  split_ifs with h
  · refine Finset.sum_congr rfl fun t _ => ?_
    have heq : (billiardPos m n t = (0, y)) ↔ (billiardPos n m t = (y, 0)) := by
      simp [billiardPos_def, Prod.ext_iff, and_comm]
    simp [heq]
  · rfl

/-- Reflecting across the diagonal `x = y` identifies right bounce signs with top bounce signs of
the transposed rectangle. -/
theorem rightBounceSign_eq_topBounceSign (m n y : ℕ) :
    rightBounceSign m n y = topBounceSign n m y := by
  simp only [rightBounceSign_def, topBounceSign_def, Nat.lcm_comm]
  split_ifs with h
  · refine Finset.sum_congr rfl fun t _ => ?_
    have heq : (billiardPos m n t = (n, y)) ↔ (billiardPos n m t = (y, n)) := by
      simp [billiardPos_def, Prod.ext_iff, and_comm]
    simp [heq]
  · rfl

/-- Evaluating `bottomBounceSign` when `(x, 0)` is visited at time `t ∈ (0, Nat.lcm m n)`. -/
theorem bottomBounceSign_eq_billiardDir_of_pos {m n x t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx0 : 0 < x) (hxn : x < n) (ht0 : 0 < t) (htL : t < Nat.lcm m n)
    (ht_pos : billiardPos m n t = (x, 0)) :
    bottomBounceSign m n x = billiardDir n t := by
  simp only [bottomBounceSign_def, hx0, hxn, and_self, ↓reduceIte]
  rw [Finset.sum_eq_single t]
  · simp [ht_pos]
  · intro s hs hst
    rw [Finset.mem_Ioo] at hs
    split_ifs with h
    · exact absurd (billiardPos_eq_bottom_unique hm hn hx0 hxn hs.1 hs.2 ht0 htL h ht_pos) hst
    · rfl
  · intro hnt
    exfalso
    exact hnt (Finset.mem_Ioo.mpr ⟨ht0, htL⟩)

/-- Evaluating `topBounceSign` when `(x, m)` is visited at time `t ∈ (0, Nat.lcm m n)`. -/
theorem topBounceSign_eq_billiardDir_of_pos {m n x t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx0 : 0 < x) (hxn : x < n) (ht0 : 0 < t) (htL : t < Nat.lcm m n)
    (ht_pos : billiardPos m n t = (x, m)) :
    topBounceSign m n x = billiardDir n t := by
  simp only [topBounceSign_def, hx0, hxn, and_self, ↓reduceIte]
  rw [Finset.sum_eq_single t]
  · simp [ht_pos]
  · intro s hs hst
    rw [Finset.mem_Ioo] at hs
    split_ifs with h
    · exact absurd (billiardPos_eq_top_unique hm hn hx0 hxn hs.1 hs.2 ht0 htL h ht_pos) hst
    · rfl
  · intro hnt
    exfalso
    exact hnt (Finset.mem_Ioo.mpr ⟨ht0, htL⟩)

/-- Evaluating `leftBounceSign` when `(0, y)` is visited at time `t ∈ (0, Nat.lcm m n)`. -/
theorem leftBounceSign_eq_billiardDir_of_pos {m n y t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hy0 : 0 < y) (hym : y < m) (ht0 : 0 < t) (htL : t < Nat.lcm m n)
    (ht_pos : billiardPos m n t = (0, y)) :
    leftBounceSign m n y = billiardDir m t := by
  rw [leftBounceSign_eq_bottomBounceSign]
  rw [Nat.lcm_comm] at htL
  simp only [billiardPos_def, Prod.ext_iff] at ht_pos
  exact bottomBounceSign_eq_billiardDir_of_pos hn hm hy0 hym ht0 htL
    (by simp [billiardPos_def, ht_pos.1, ht_pos.2])

/-- Evaluating `rightBounceSign` when `(n, y)` is visited at time `t ∈ (0, Nat.lcm m n)`. -/
theorem rightBounceSign_eq_billiardDir_of_pos {m n y t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hy0 : 0 < y) (hym : y < m) (ht0 : 0 < t) (htL : t < Nat.lcm m n)
    (ht_pos : billiardPos m n t = (n, y)) :
    rightBounceSign m n y = billiardDir m t := by
  rw [rightBounceSign_eq_topBounceSign]
  rw [Nat.lcm_comm] at htL
  simp only [billiardPos_def, Prod.ext_iff] at ht_pos
  exact topBounceSign_eq_billiardDir_of_pos hn hm hy0 hym ht0 htL
    (by simp [billiardPos_def, ht_pos.1, ht_pos.2])

/-! ### 4. Generalized Billiard Symbol -/

/-- The generalized billiard symbol `(m | n)` defined as the product of the bounce signs along the
interior even points `(2k, 0)` of the base when `0 < m`, `0 < n`, and `Nat.Coprime m n`, and `0`
otherwise. -/
def billiardSym (m n : ℕ) : ℤ :=
  if m = 0 ∨ n = 0 ∨ ¬ Nat.Coprime m n then 0
  else ∏ k ∈ Finset.Icc 1 ((n - 1) / 2), bottomBounceSign m n (2 * k)

theorem billiardSym_def (m n : ℕ) :
    billiardSym m n =
      if m = 0 ∨ n = 0 ∨ ¬ Nat.Coprime m n then 0
      else ∏ k ∈ Finset.Icc 1 ((n - 1) / 2), bottomBounceSign m n (2 * k) :=
  rfl

@[simp, grind =]
theorem billiardSym_zero_left (n : ℕ) : billiardSym 0 n = 0 := by
  simp [billiardSym_def]

@[simp, grind =]
theorem billiardSym_zero_right (m : ℕ) : billiardSym m 0 = 0 := by
  simp [billiardSym_def]

/-- The generalized billiard symbol vanishes whenever `m` and `n` are not coprime. -/
theorem billiardSym_eq_zero_of_not_coprime {m n : ℕ} (h : ¬ Nat.Coprime m n) :
    billiardSym m n = 0 := by
  simp [billiardSym_def, h]

/-- Unfolding `billiardSym m n` into a product of bounce signs when `0 < m`, `0 < n`, and
`Nat.Coprime m n`. -/
theorem billiardSym_of_pos_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    billiardSym m n = ∏ k ∈ Finset.Icc 1 ((n - 1) / 2), bottomBounceSign m n (2 * k) := by
  rw [billiardSym_def, ite_eq_right_iff]
  rintro (rfl | rfl | hnc)
  · omega
  · omega
  · exact absurd hcop hnc

/-- Expressing `billiardSym m n` as the product of horizontal bounce directions at the first
`(n - 1) / 2` base bounce times `2 * j * m`. -/
theorem billiardSym_eq_prod_times {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    billiardSym m n = ∏ j ∈ Finset.Icc 1 ((n - 1) / 2), billiardDir n (2 * j * m) := by
  rw [billiardSym_of_pos_of_coprime hm hn hcop]
  set K := Finset.Icc 1 ((n - 1) / 2)
  have h1 : ∏ k ∈ K, bottomBounceSign m n (2 * k) =
      ∏ x ∈ K.image (fun k => 2 * k), bottomBounceSign m n x := by
    rw [Finset.prod_image]
    intro a _ b _ hab
    dsimp only at hab
    omega
  rw [h1, ← even_bounce_image_eq hm hcop, Finset.prod_image (injOn_billiardCoord_times hm hn hcop)]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj_mem := Finset.mem_Icc.mp hj
  have hb := billiardCoord_times_mem_even_bounds hm hn hcop hj_mem.1 hj_mem.2
  have h2jn : 2 * j < n := by omega
  have hlcm : Nat.lcm m n = m * n := hcop.lcm_eq_mul
  have hm_eq : billiardCoord m (2 * j * m) = 0 :=
    (billiardCoord_eq_zero_iff hm).mpr ⟨j, by ring⟩
  exact bottomBounceSign_eq_billiardDir_of_pos hm hn hb.1 hb.2.1
    (by nlinarith) (by rw [hlcm]; nlinarith) (by simp [billiardPos_def, hm_eq])

/-- For coprime positive `m` and `n`, `billiardSym m n` is `1` or `-1`. -/
theorem billiardSym_eq_one_or_neg_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    billiardSym m n = 1 ∨ billiardSym m n = -1 := by
  rw [billiardSym_eq_prod_times hm hn hcop]
  have hsq : (∏ j ∈ Finset.Icc 1 ((n - 1) / 2), billiardDir n (2 * j * m)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ => billiardDir_sq n (2 * j * m)
  exact sq_eq_one_iff.mp hsq

/-! ### 5. Space-Time Lemma, Legendre Symbol, and Supplementary Laws -/

/-- Space-time congruence along the base: if the ball bounces at `(x, 0)` at time
`t ∈ (0, lcm m n)`, then `bottomBounceSign m n x * x ≡ t (mod n)`. -/
theorem billiard_timeAndSpace {m n x t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx0 : 0 < x) (hxn : x < n) (ht0 : 0 < t) (htL : t < Nat.lcm m n)
    (ht_pos : billiardPos m n t = (x, 0)) :
    ((bottomBounceSign m n x * (x : ℤ) : ℤ) : ZMod n) = (t : ZMod n) := by
  have hx_eq : billiardCoord n t = x := by
    simpa [billiardPos_def] using congr_arg Prod.fst ht_pos
  rw [bottomBounceSign_eq_billiardDir_of_pos hm hn hx0 hxn ht0 htL ht_pos]
  push_cast
  rw [← hx_eq, billiardCoord_zmod_eq hn, ← mul_assoc]
  have hsq : ((billiardDir n t : ZMod n) * (billiardDir n t : ZMod n)) = 1 := by
    rw [← Int.cast_mul, billiardDir_mul_self, Int.cast_one]
  rw [hsq, one_mul]

/-- The generalized billiard symbol `(m | p)` equals the Legendre symbol `legendreSym p m` for
every positive `m` and prime `p`. -/
theorem billiardSym_eq_legendreSym {m : ℕ} (hm : 0 < m) (p : ℕ) [Fact p.Prime] :
    billiardSym m p = legendreSym p m := by
  have hp_prime : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    by_cases h2m : 2 ∣ m
    · have hncop : ¬ Nat.Coprime m 2 := by
        intro hcop
        have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2m (dvd_refl 2)
        omega
      have hzmod : ((m : ℤ) : ZMod 2) = 0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff m 2).mpr h2m
      rw [billiardSym_eq_zero_of_not_coprime hncop, (legendreSym.eq_zero_iff 2 m).mpr hzmod]
    · have hcop : Nat.Coprime m 2 := (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr h2m |>.symm
      have hbs : billiardSym m 2 = 1 := by
        rw [billiardSym_of_pos_of_coprime hm (by decide) hcop]
        simp
      have hzmod_ne : ((m : ℤ) : ZMod 2) ≠ 0 := by
        intro h0
        apply h2m
        exact (ZMod.natCast_eq_zero_iff m 2).mp (by exact_mod_cast h0)
      have hzmod_one : ((m : ℤ) : ZMod 2) = 1 := by
        have hlt : ((m : ℤ) : ZMod 2).val < 2 := ZMod.val_lt _
        have hne : ((m : ℤ) : ZMod 2).val ≠ 0 := fun h =>
          hzmod_ne (ZMod.val_injective 2 (by simpa using h))
        have hval : ((m : ℤ) : ZMod 2).val = 1 := by omega
        exact ZMod.val_injective 2 (by rw [hval, ZMod.val_one])
      have hleg : legendreSym 2 m = 1 :=
        (legendreSym.eq_one_iff 2 hzmod_ne).mpr ⟨1, by rw [hzmod_one, mul_one]⟩
      rw [hbs, hleg]
  · have hp_pos : 0 < p := hp_prime.pos
    have hp_gt2 : 2 < p := lt_of_le_of_ne hp_prime.two_le (Ne.symm hp2)
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp2)
    by_cases hpm : p ∣ m
    · have hncop : ¬ Nat.Coprime m p := by
        intro hcop
        have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpm (dvd_refl p)
        exact hp_prime.not_dvd_one hp1
      have hzmod : ((m : ℤ) : ZMod p) = 0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff m p).mpr hpm
      rw [billiardSym_eq_zero_of_not_coprime hncop, (legendreSym.eq_zero_iff p m).mpr hzmod]
    · have hcop : Nat.Coprime m p := (hp_prime.coprime_iff_not_dvd.mpr hpm).symm
      set K := Finset.Icc 1 ((p - 1) / 2)
      have hcard : K.card = (p - 1) / 2 := by
        simp only [K, Nat.card_Icc]
        omega
      have hlcm : Nat.lcm m p = m * p := hcop.lcm_eq_mul
      have hcongr_j : ∀ j ∈ K,
          ((bottomBounceSign m p (billiardCoord p (2 * j * m)) *
              (billiardCoord p (2 * j * m) : ℤ) : ℤ) : ZMod p) =
            ((2 * j * m : ℕ) : ZMod p) := by
        intro j hj
        have hj_mem := Finset.mem_Icc.mp hj
        have hb := billiardCoord_times_mem_even_bounds hm hp_pos hcop hj_mem.1 hj_mem.2
        have h2jp : 2 * j < p := by omega
        have ht0 : 0 < 2 * j * m := by nlinarith
        have htL : 2 * j * m < Nat.lcm m p := by rw [hlcm]; nlinarith
        have hpos : billiardPos m p (2 * j * m) = (billiardCoord p (2 * j * m), 0) := by
          simp only [billiardPos_def, Prod.ext_iff, true_and]
          exact (billiardCoord_eq_zero_iff hm).mpr ⟨j, by ring⟩
        exact billiard_timeAndSpace hm hp_pos hb.1 hb.2.1 ht0 htL hpos
      have hprod_eq :
          (∏ j ∈ K, ((bottomBounceSign m p (billiardCoord p (2 * j * m)) *
              (billiardCoord p (2 * j * m) : ℤ) : ℤ) : ZMod p)) =
            ∏ j ∈ K, ((2 * j * m : ℕ) : ZMod p) :=
        Finset.prod_congr rfl hcongr_j
      have hinj := injOn_billiardCoord_times hm hp_pos hcop
      have h_lhs_split :
          (∏ j ∈ K, ((bottomBounceSign m p (billiardCoord p (2 * j * m)) *
              (billiardCoord p (2 * j * m) : ℤ) : ℤ) : ZMod p)) =
            (billiardSym m p : ZMod p) * ∏ k ∈ K, ((2 * k : ℕ) : ZMod p) := by
        simp_rw [Int.cast_mul, Int.cast_natCast, Finset.prod_mul_distrib]
        have hA : (∏ j ∈ K, (bottomBounceSign m p (billiardCoord p (2 * j * m)) : ZMod p)) =
            (billiardSym m p : ZMod p) := by
          rw [← Finset.prod_image (f := fun x : ℕ => (bottomBounceSign m p x : ZMod p))
            (g := fun j => billiardCoord p (2 * j * m)) hinj,
            even_bounce_image_eq hm hcop,
            Finset.prod_image (fun a _ b _ hab => by omega),
            billiardSym_of_pos_of_coprime hm hp_pos hcop, Int.cast_prod]
        have hB : (∏ j ∈ K, (billiardCoord p (2 * j * m) : ZMod p)) =
            ∏ k ∈ K, ((2 * k : ℕ) : ZMod p) := by
          rw [← Finset.prod_image (f := fun x : ℕ => (x : ZMod p))
            (g := fun j => billiardCoord p (2 * j * m)) hinj,
            even_bounce_image_eq hm hcop,
            Finset.prod_image (fun a _ b _ hab => by omega)]
        rw [hA, hB]
      have h_rhs_split :
          (∏ j ∈ K, ((2 * j * m : ℕ) : ZMod p)) =
            ((m : ℤ) : ZMod p) ^ ((p - 1) / 2) * ∏ k ∈ K, ((2 * k : ℕ) : ZMod p) := by
        have hmul : ∀ j ∈ K, ((2 * j * m : ℕ) : ZMod p) =
            ((m : ℤ) : ZMod p) * ((2 * j : ℕ) : ZMod p) := by
          intro j _
          push_cast
          ring
        rw [Finset.prod_congr rfl hmul, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      have hP_ne : (∏ k ∈ K, ((2 * k : ℕ) : ZMod p)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro k hk
        rw [Finset.mem_Icc] at hk
        intro hk0
        have hdvd : p ∣ 2 * k := (ZMod.natCast_eq_zero_iff (2 * k) p).mp hk0
        have hle : p ≤ 2 * k := Nat.le_of_dvd (by omega) hdvd
        omega
      have hzmod_eq : (billiardSym m p : ZMod p) = ((m : ℤ) : ZMod p) ^ ((p - 1) / 2) := by
        apply mul_right_cancel₀ hP_ne
        rw [← h_lhs_split, hprod_eq, h_rhs_split]
      have heuler : (legendreSym p (m : ℤ) : ZMod p) = ((m : ℤ) : ZMod p) ^ ((p - 1) / 2) :=
        (euler_criterion_legendreSym p hp2 (m : ℤ)).symm
      have hzmod_leg : (billiardSym m p : ZMod p) = (legendreSym p (m : ℤ) : ZMod p) :=
        hzmod_eq.trans heuler.symm
      have hm_zmod_ne : ((m : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        apply hpm
        exact (ZMod.natCast_eq_zero_iff m p).mp (by exact_mod_cast h0)
      have h1_ne_neg1 : (1 : ZMod p) ≠ -1 := by
        intro h
        have h2_0 : (2 : ZMod p) = 0 := by
          have := congr_arg (· + 1) h
          norm_num at this
          exact this
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2_0)
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        omega
      rcases billiardSym_eq_one_or_neg_one hm hp_pos hcop with hb1 | hb1 <;>
        rcases legendreSym.eq_one_or_neg_one p hm_zmod_ne with hl1 | hl1
      · rw [hb1, hl1]
      · exfalso
        rw [hb1, hl1] at hzmod_leg
        exact h1_ne_neg1 (by simpa using hzmod_leg)
      · exfalso
        rw [hb1, hl1] at hzmod_leg
        exact h1_ne_neg1 (by simpa using hzmod_leg.symm)
      · rw [hb1, hl1]

/-- The generalized billiard symbol `(p - 1 | p)` equals `1` if `p % 4 = 1` and `-1` otherwise,
for any odd prime `p`. -/
theorem billiardSym_sub_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    billiardSym (p - 1) p = if p % 4 = 1 then 1 else -1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp_prime.two_le (Ne.symm hp)
  have hm_pos : 0 < p - 1 := by omega
  have hp_pos : 0 < p := hp_prime.pos
  have hcop : Nat.Coprime (p - 1) p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hdvd_p : (p - 1).gcd p ∣ p := Nat.gcd_dvd_right (p - 1) p
    have hdvd_pm1 : (p - 1).gcd p ∣ p - 1 := Nat.gcd_dvd_left (p - 1) p
    have hdvd_1 : (p - 1).gcd p ∣ 1 := by
      have := Nat.dvd_sub hdvd_p hdvd_pm1
      rwa [show p - (p - 1) = 1 by omega] at this
    exact hne (Nat.dvd_one.mp hdvd_1)
  rw [billiardSym_eq_prod_times hm_pos hp_pos hcop]
  have hdir : ∀ j ∈ Finset.Icc 1 ((p - 1) / 2),
      billiardDir p (2 * j * (p - 1)) = -1 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have heq : 2 * j * (p - 1) = p * (2 * j - 1) + (p - 2 * j) := by
      zify [show 1 ≤ p by omega, show 1 ≤ 2 * j by omega, show 2 * j ≤ p by omega]
      ring
    have hrem : p - 2 * j < p := by omega
    have hdiv : (2 * j * (p - 1)) / p = 2 * j - 1 := by
      rw [heq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hrem, add_zero]
    simp only [billiardDir_def, hdiv]
    have hodd : (2 * j - 1) % 2 ≠ 0 := by omega
    simp [hodd]
  rw [Finset.prod_congr rfl hdir, Finset.prod_const, Nat.card_Icc]
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp)
  have hcard : (p - 1) / 2 + 1 - 1 = (p - 1) / 2 := by omega
  rw [hcard]
  by_cases h1 : p % 4 = 1
  · simp only [h1, ↓reduceIte]
    have heven : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
    exact heven.neg_one_pow
  · simp only [h1, ↓reduceIte]
    have h3 : p % 4 = 3 := by omega
    have hodd : Odd ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
    exact hodd.neg_one_pow

/-- First supplementary law of quadratic reciprocity proved via arithmetic billiards: for an odd
prime `p`, `(-1 | p) = 1` if `p ≡ 1 (mod 4)` and `-1` if `p ≡ 3 (mod 4)`. -/
theorem legendreSym_neg_one_of_billiards (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = if p % 4 = 1 then 1 else -1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp_prime.two_le (Ne.symm hp)
  have hm_pos : 0 < p - 1 := by omega
  have hmod : ((-1 : ℤ) : ZMod p) = (((p - 1 : ℕ) : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, zero_sub]
    simp
  have hleg_eq : legendreSym p (-1) = legendreSym p ((p - 1 : ℕ) : ℤ) := by
    simp only [legendreSym, hmod]
  rw [hleg_eq, ← billiardSym_eq_legendreSym hm_pos p, billiardSym_sub_one p hp]

/-- On the height-`2` billiard table `[0, p] × [0, 2]`, the bounce sign at `(2 * k, 0)` alternates
with the parity of `k`. -/
theorem bottomBounceSign_two_eq {p k : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hk1 : 1 ≤ k) (hkp : 2 * k < p) :
    bottomBounceSign 2 p (2 * k) = if Even k then 1 else -1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp)
  have hcop : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h => by
      have h0 : p % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
      omega
  have hlcm : Nat.lcm 2 p = 2 * p := hcop.lcm_eq_mul
  by_cases hke : Even k
  · rcases hke with ⟨j, rfl⟩
    have hj_pos : 0 < j := by omega
    have h4jp : 4 * j < p := by omega
    have hpos : billiardPos 2 p (4 * j) = (2 * (j + j), 0) := by
      have h1 : billiardCoord p (4 * j) = 2 * (j + j) := by
        have hdiv : 4 * j / p = 0 := Nat.div_eq_of_lt h4jp
        have hmod : 4 * j % p = 4 * j := Nat.mod_eq_of_lt h4jp
        simp only [billiardCoord_def, hp_pos.ne', ↓reduceIte, hdiv, hmod]
        omega
      have h2 : billiardCoord 2 (4 * j) = 0 :=
        (billiardCoord_eq_zero_iff (by decide)).mpr ⟨j, by ring⟩
      simp [billiardPos_def, h1, h2]
    have hdir : billiardDir p (4 * j) = 1 := by
      have hdiv : 4 * j / p = 0 := Nat.div_eq_of_lt h4jp
      simp [billiardDir_def, hdiv]
    rw [bottomBounceSign_eq_billiardDir_of_pos (by decide) hp_pos (by omega) hkp
      (by omega) (by rw [hlcm]; omega) hpos, hdir]
    simp
  · rw [Nat.even_iff] at hke
    set j := (p - k) / 2
    have h2j : 2 * j = p - k := by omega
    have hj_pos : 0 < j := by omega
    have h4j_gt : p < 4 * j := by omega
    have h4j_lt : 4 * j < 2 * p := by omega
    have h1 : 4 * j = p * 1 + (4 * j - p) := by omega
    have hdiv : 4 * j / p = 1 := by
      rw [h1, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : 4 * j % p = 4 * j - p := by
      nth_rw 1 [h1]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hpos : billiardPos 2 p (4 * j) = (2 * k, 0) := by
      have hx : billiardCoord p (4 * j) = 2 * k := by
        simp only [billiardCoord_def, hp_pos.ne', ↓reduceIte, hdiv, hmod]
        have h12 : ¬ (1 : ℕ) % 2 = 0 := by decide
        simp only [h12, ↓reduceIte]
        omega
      have hy : billiardCoord 2 (4 * j) = 0 :=
        (billiardCoord_eq_zero_iff (by decide)).mpr ⟨j, by ring⟩
      simp [billiardPos_def, hx, hy]
    have hdir : billiardDir p (4 * j) = -1 := by
      simp [billiardDir_def, hdiv]
    rw [bottomBounceSign_eq_billiardDir_of_pos (by decide) hp_pos (by omega) hkp
      (by omega) (by rw [hlcm]; omega) hpos, hdir]
    simp [Nat.even_iff, hke]

private lemma prod_Icc_even_sign (m : ℕ) :
    ∏ k ∈ Finset.Icc 1 m, (if Even k then (1 : ℤ) else -1) = (-1 : ℤ) ^ ((m + 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    by_cases hm : Even (m + 1)
    · have hm_eq : (m + 1 + 1) / 2 = (m + 1) / 2 := by
        rw [Nat.even_iff] at hm
        omega
      simp [hm, hm_eq]
    · have hm_eq : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by
        rw [Nat.even_iff] at hm
        omega
      simp [hm, hm_eq, pow_succ]

/-- The generalized billiard symbol `(2 | p)` equals `1` if `p % 8 = 1` or `p % 8 = 7`, and `-1`
otherwise, for any odd prime `p`. -/
theorem billiardSym_two_left (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    billiardSym 2 p = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp)
  have hcop : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h => by
      have h0 : p % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
      omega
  rw [billiardSym_of_pos_of_coprime (by decide) hp_pos hcop]
  have hprod :
      ∏ k ∈ Finset.Icc 1 ((p - 1) / 2), bottomBounceSign 2 p (2 * k) =
        ∏ k ∈ Finset.Icc 1 ((p - 1) / 2), (if Even k then (1 : ℤ) else -1) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    exact bottomBounceSign_two_eq hp hk.1 (by omega)
  rw [hprod, prod_Icc_even_sign]
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod8 with h | h | h | h
  · have heven : Even (((p - 1) / 2 + 1) / 2) := ⟨p / 8, by omega⟩
    simp [h, heven.neg_one_pow]
  · have hodd : Odd (((p - 1) / 2 + 1) / 2) := ⟨p / 8, by omega⟩
    simp [h, hodd.neg_one_pow]
  · have hodd : Odd (((p - 1) / 2 + 1) / 2) := ⟨p / 8, by omega⟩
    simp [h, hodd.neg_one_pow]
  · have heven : Even (((p - 1) / 2 + 1) / 2) := ⟨p / 8 + 1, by omega⟩
    simp [h, heven.neg_one_pow]

/-- Second supplementary law of quadratic reciprocity proved via arithmetic billiards: for an odd
prime `p`, `(2 | p) = 1` if `p ≡ ±1 (mod 8)` and `-1` if `p ≡ ±3 (mod 8)`. -/
theorem legendreSym_two_of_billiards (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have h := billiardSym_eq_legendreSym (m := 2) (by decide) p
  norm_num at h
  rw [← h, billiardSym_two_left p hp]

/-! ### 6. Concrete Witnesses -/

/-- Concrete billiard witness for `m = 5, n = 7`: `billiardSym 5 7 = -1`, with base bounces at
`+2`, `-4`, and `+6`. -/
theorem billiardSym_five_seven_witness :
    billiardSym 5 7 = -1 ∧
      bottomBounceSign 5 7 2 = 1 ∧
      bottomBounceSign 5 7 4 = -1 ∧
      bottomBounceSign 5 7 6 = 1 := by
  have hcop : Nat.Coprime 5 7 := by decide
  have hsym : billiardSym 5 7 = -1 := by
    rw [billiardSym_eq_prod_times (by decide) (by decide) hcop]
    decide
  refine ⟨hsym, ?_, ?_, ?_⟩
  · have hpos : billiardPos 5 7 30 = (2, 0) := by decide
    rw [bottomBounceSign_eq_billiardDir_of_pos (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hpos]
    decide
  · have hpos : billiardPos 5 7 10 = (4, 0) := by decide
    rw [bottomBounceSign_eq_billiardDir_of_pos (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hpos]
    decide
  · have hpos : billiardPos 5 7 20 = (6, 0) := by decide
    rw [bottomBounceSign_eq_billiardDir_of_pos (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hpos]
    decide

/-- Concrete even-denominator billiard witness at `m = 5, n = 8`: `billiardSym 5 8 = 1`. -/
theorem billiardSym_five_eight_witness : billiardSym 5 8 = 1 := by
  have hcop : Nat.Coprime 5 8 := by decide
  rw [billiardSym_eq_prod_times (by decide) (by decide) hcop]
  decide

end Papers.arxiv_2401_17135
