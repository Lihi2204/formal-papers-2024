module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "On weakly S-primary
   hyyperideals", arXiv:2408.01758v1, https://arxiv.org/abs/2408.01758v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_01758.Defs
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Basic
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Hyperideal
public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Krasner $(2, 3)$-Hyperring Examples

This module formalizes the concrete $(2, 3)$-hyperring examples from Section 3 of
Mahdi Anbarloei, *"On weakly $S$-primary hyperideals"* (`arXiv:2408.01758v1`), on canonical
carriers and under standard Lean axioms:

1. **Unit-interval Krasner $(2, 3)$-hyperring (`Set.Icc (0 : ℝ) 1`, Examples 3.2 and 3.4)**:
   explicit non-instance constructions `unitIntervalKrasnerHyperring` and `unitIntervalMN`, the
   hyperideal `Q_half = {x | x.1 ≤ 1 / 2}`, radical characterization `x ∈ Q_half.rad ↔ x.1 < 1`,
   strict $3$-ary $\{1\}$-primarity (and hence strict weakly and weakly $3$-ary $\{1\}$-primarity)
   with repaired $S = \{1\}$, and failure of weakly $3$-ary $\{1\}$-primeness witnessed by
   `(0.6, 0.7, 0.8)`.
2. **Modular quotient Krasner $(2, 3)$-hyperring (`KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)`,
   Examples 3.3 and 3.7)**: explicit non-instance `mod12MN`, projection `mod12Mk`, the $3$-ary
   multiplicative set `S_mod12 = {mod12Mk 1, mod12Mk 3, mod12Mk 9}`, the hyperideal
   `Q_mod12 = {mod12Mk 0, mod12Mk 4}`, exact radical `Q_mod12.rad = {0, 2, 4, 6}`, strict
   weakly (and weakly) $3$-ary $S_{\mathrm{mod} 12}$-primarity, failure of $3$-ary
   $S_{\mathrm{mod} 12}$-primeness via `(2, 2, 3)` (Example 3.7), and failure of weakly $3$-ary
   $S_{\mathrm{mod} 12}$-primeness via `(2, 2, 1)`.

## Main declarations

- `Papers.arxiv_2408_01758.unitIntervalKrasnerHyperring`,
  `Papers.arxiv_2408_01758.unitIntervalMN`, `Papers.arxiv_2408_01758.Q_half`
- `Papers.arxiv_2408_01758.Q_half_isStrictNArySPrimary`,
  `Papers.arxiv_2408_01758.Q_half_isStrictWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.Q_half_isWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.Q_half_not_isWeaklyNArySPrime`
- `Papers.arxiv_2408_01758.mod12MN`, `Papers.arxiv_2408_01758.mod12Mk`,
  `Papers.arxiv_2408_01758.S_mod12`, `Papers.arxiv_2408_01758.Q_mod12`
- `Papers.arxiv_2408_01758.S_mod12_isNAryMultiplicative`,
  `Papers.arxiv_2408_01758.Q_mod12_rad_eq`,
  `Papers.arxiv_2408_01758.Q_mod12_isStrictWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.Q_mod12_isWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.Q_mod12_not_isNArySPrime`,
  `Papers.arxiv_2408_01758.Q_mod12_not_isWeaklyNArySPrime`

## Source correspondence

- `main.tex`: Example 3.2, Example 3.3, Example 3.4 (lines 209–211), and Example 3.7 (lines
  226–228).

## Formalization Notes

- Example 3.2 lists $S = (0, 0.1] \cup \{1\}$, which intersects
  $Q = [0, 0.5]$ at $0.1$; here we formalize the repaired multiplicative set $S = \{1\}$ used
  in Example 3.4, while the counterexample for $S = (0, 0.1] \cup \{1\}$ appears in `Errata`.
-/

public section

namespace Papers.arxiv_2408_01758

open CanonicalNAryHypergroup CommKrasnerMNHyperring _root_.MNHyperideal

/-! ### Section 1: Unit Interval Krasner $(2, 3)$-Hyperring (`Set.Icc (0 : ℝ) 1`) -/

section UnitInterval

private abbrev Icc01 := Set.Icc (0 : ℝ) 1

private def iccMul (x y : Icc01) : Icc01 :=
  ⟨x.1 * y.1, mul_nonneg x.2.1 y.2.1,
    (mul_le_mul_of_nonneg_right x.2.2 y.2.1).trans (by simpa using y.2.2)⟩

private noncomputable def iccHadd (p q : Icc01) : Set Icc01 :=
  if p = q then {z | z.1 ≤ p.1}
  else {⟨max p.1 q.1, le_max_of_le_left p.2.1, max_le p.2.2 q.2.2⟩}

private lemma mem_iccHadd_iff (p q z : Icc01) :
    z ∈ iccHadd p q ↔ (p = q ∧ z.1 ≤ p.1) ∨ (p ≠ q ∧ z.1 = max p.1 q.1) := by
  by_cases hpq : p = q
  · simp [iccHadd, hpq]
  · simp [iccHadd, hpq, Subtype.ext_iff]

private lemma mem_iccHadd_iff_max (p q z : Icc01) :
    z ∈ iccHadd p q ↔ p.1 ≤ max q.1 z.1 ∧ q.1 ≤ max p.1 z.1 ∧ z.1 ≤ max p.1 q.1 := by
  rw [mem_iccHadd_iff]
  constructor
  · rintro (⟨rfl, hz⟩ | ⟨_, hz⟩)
    · exact ⟨le_max_left _ _, le_max_left _ _, by simpa using hz⟩
    · rw [hz]
      exact ⟨le_trans (le_max_left _ _) (le_max_right _ _),
        le_trans (le_max_right _ _) (le_max_right _ _), le_rfl⟩
  · rintro ⟨hp, hq, hz⟩
    by_cases hpq : p = q
    · exact Or.inl ⟨hpq, by simpa [hpq] using hz⟩
    · refine Or.inr ⟨hpq, le_antisymm hz ?_⟩
      have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_right hlt.le]
        exact (le_max_iff.mp hq).resolve_left (not_le_of_gt hlt)
      · rw [max_eq_left hgt.le]
        exact (le_max_iff.mp hp).resolve_left (not_le_of_gt hgt)

private lemma iccHadd_comm (p q : Icc01) : iccHadd p q = iccHadd q p := by
  ext z
  simp only [mem_iccHadd_iff_max]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by rwa [max_comm]⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by rwa [max_comm]⟩⟩

private lemma mem_iccHaddRight_iff (a b c w : Icc01) :
    w ∈ Hyperop.hopRight iccHadd (iccHadd a b) c ↔
      a.1 ≤ max b.1 (max c.1 w.1) ∧ b.1 ≤ max a.1 (max c.1 w.1) ∧
        c.1 ≤ max a.1 (max b.1 w.1) ∧ w.1 ≤ max a.1 (max b.1 c.1) := by
  rw [Hyperop.mem_hopRight_iff]
  constructor
  · rintro ⟨u, hu, hw⟩
    rw [mem_iccHadd_iff_max] at hu hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases le_max_iff.mp hu.1 with hab | hau
      · exact le_trans hab (le_max_left _ _)
      · exact le_trans (le_trans hau hw.1) (le_max_right _ _)
    · rcases le_max_iff.mp hu.2.1 with hba | hbu
      · exact le_trans hba (le_max_left _ _)
      · exact le_trans (le_trans hbu hw.1) (le_max_right _ _)
    · rcases le_max_iff.mp hw.2.1 with hcu | hcw
      · exact le_trans (le_trans hcu hu.2.2)
          (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact le_trans hcw (le_trans (le_max_right _ _) (le_max_right _ _))
    · rcases le_max_iff.mp hw.2.2 with hwu | hwc
      · exact le_trans (le_trans hwu hu.2.2)
          (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact le_trans hwc (le_trans (le_max_right _ _) (le_max_right _ _))
  · rintro ⟨ha, hb, hc, hw⟩
    by_cases hab : a = b
    · subst hab
      let u : Icc01 :=
        ⟨min a.1 (max c.1 w.1), le_min a.2.1 (le_max_of_le_left c.2.1),
          le_trans (min_le_left _ _) a.2.2⟩
      refine ⟨u, (mem_iccHadd_iff_max a a u).mpr ?_, (mem_iccHadd_iff_max u c w).mpr ?_⟩
      · exact ⟨le_max_left _ _, le_max_left _ _, le_trans (min_le_left _ _) (le_max_left _ _)⟩
      · refine ⟨min_le_right _ _, ?_, ?_⟩
        · rcases le_or_gt c.1 w.1 with hcw | hwc
          · exact le_max_of_le_right hcw
          · have hca : c.1 ≤ a.1 := by
              rcases le_max_iff.mp hc with hca' | hcaw
              · exact hca'
              · exact (le_max_iff.mp hcaw).resolve_right (not_le_of_gt hwc)
            have huc : u.1 = c.1 := by simp only [u, max_eq_left hwc.le]; exact min_eq_right hca
            exact huc ▸ le_max_left _ _
        · rcases le_or_gt w.1 c.1 with hwc | hcw
          · exact le_max_of_le_right hwc
          · have hwa : w.1 ≤ a.1 := by
              rcases le_max_iff.mp hw with hwa' | hwac
              · exact hwa'
              · exact (le_max_iff.mp hwac).resolve_right (not_le_of_gt hcw)
            have huw : u.1 = w.1 := by simp only [u, max_eq_right hcw.le]; exact min_eq_right hwa
            exact huw ▸ le_max_left _ _
    · let u : Icc01 := ⟨max a.1 b.1, le_max_of_le_left a.2.1, max_le a.2.2 b.2.2⟩
      refine ⟨u, (mem_iccHadd_iff_max a b u).mpr
        ⟨le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _), le_rfl⟩,
        (mem_iccHadd_iff_max u c w).mpr ⟨?_, ?_, ?_⟩⟩
      · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [show u.1 = b.1 from max_eq_right hlt.le]
          exact (le_max_iff.mp hb).resolve_left (not_le_of_gt hlt)
        · rw [show u.1 = a.1 from max_eq_left hgt.le]
          exact (le_max_iff.mp ha).resolve_left (not_le_of_gt hgt)
      · exact le_trans hc (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
      · exact le_trans hw (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))

private lemma iccHadd_assoc (a b c : Icc01) :
    Hyperop.hopRight iccHadd (iccHadd a b) c = Hyperop.hopLeft iccHadd a (iccHadd b c) := by
  ext w
  have hleft : w ∈ Hyperop.hopLeft iccHadd a (iccHadd b c) ↔
      w ∈ Hyperop.hopRight iccHadd (iccHadd b c) a := by
    simp only [Hyperop.mem_hopLeft_iff, Hyperop.mem_hopRight_iff]
    exact ⟨fun ⟨u, hu, hwu⟩ ↦ ⟨u, hu, iccHadd_comm a u ▸ hwu⟩,
      fun ⟨u, hu, hwu⟩ ↦ ⟨u, hu, iccHadd_comm u a ▸ hwu⟩⟩
  rw [hleft, mem_iccHaddRight_iff, mem_iccHaddRight_iff]
  constructor
  · rintro ⟨ha, hb, hc, hw⟩
    exact ⟨by simpa only [max_left_comm, max_comm] using hb,
      by simpa only [max_left_comm, max_comm] using hc,
      by simpa only [max_left_comm, max_comm] using ha,
      by simpa only [max_left_comm, max_comm] using hw⟩
  · rintro ⟨hb, hc, ha, hw⟩
    exact ⟨by simpa only [max_left_comm, max_comm] using ha,
      by simpa only [max_left_comm, max_comm] using hb,
      by simpa only [max_left_comm, max_comm] using hc,
      by simpa only [max_left_comm, max_comm] using hw⟩

private lemma iccMul_iccHadd (x y z : Icc01) :
    (iccMul x ·) '' iccHadd y z = iccHadd (iccMul x y) (iccMul x z) := by
  ext w
  simp only [Set.mem_image]
  by_cases hx0 : x.1 = 0
  · constructor
    · rintro ⟨u, _, rfl⟩
      refine (mem_iccHadd_iff_max _ _ _).mpr ?_
      simp [iccMul, hx0]
    · intro hw
      rw [mem_iccHadd_iff_max] at hw
      have hwx : w.1 = 0 :=
        le_antisymm (by simpa [iccMul, hx0] using hw.2.2) w.2.1
      obtain ⟨u, hu⟩ : (iccHadd y z).Nonempty := by
        by_cases hyz : y = z
        · exact ⟨y, (mem_iccHadd_iff y z y).mpr (Or.inl ⟨hyz, le_rfl⟩)⟩
        · exact ⟨⟨max y.1 z.1, le_max_of_le_left y.2.1, max_le y.2.2 z.2.2⟩,
            (mem_iccHadd_iff y z _).mpr (Or.inr ⟨hyz, rfl⟩)⟩
      refine ⟨u, hu, Subtype.ext ?_⟩
      change x.1 * u.1 = w.1
      rw [hx0, zero_mul, hwx]
  · have hxpos : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_iccHadd_iff_max] at hu ⊢
      change x.1 * y.1 ≤ max (x.1 * z.1) (x.1 * u.1) ∧
        x.1 * z.1 ≤ max (x.1 * y.1) (x.1 * u.1) ∧
        x.1 * u.1 ≤ max (x.1 * y.1) (x.1 * z.1)
      simp_rw [← mul_max_of_nonneg _ _ x.2.1]
      exact ⟨mul_le_mul_of_nonneg_left hu.1 x.2.1,
        mul_le_mul_of_nonneg_left hu.2.1 x.2.1,
        mul_le_mul_of_nonneg_left hu.2.2 x.2.1⟩
    · intro hw
      rw [mem_iccHadd_iff_max] at hw
      have hw_le : w.1 ≤ x.1 * max y.1 z.1 := by
        have h3 := hw.2.2
        change w.1 ≤ max (x.1 * y.1) (x.1 * z.1) at h3
        rwa [← mul_max_of_nonneg _ _ x.2.1] at h3
      have hu0 : 0 ≤ w.1 / x.1 := div_nonneg w.2.1 x.2.1
      have hu1 : w.1 / x.1 ≤ 1 := by
        rw [div_le_one hxpos]
        exact le_trans hw_le (mul_le_of_le_one_right x.2.1 (max_le y.2.2 z.2.2))
      let u : Icc01 := ⟨w.1 / x.1, hu0, hu1⟩
      have hxu : x.1 * u.1 = w.1 := mul_div_cancel₀ w.1 hx0
      refine ⟨u, (mem_iccHadd_iff_max y z u).mpr ?_, Subtype.ext hxu⟩
      refine ⟨le_of_mul_le_mul_left ?_ hxpos, le_of_mul_le_mul_left ?_ hxpos,
        le_of_mul_le_mul_left ?_ hxpos⟩
      · rw [mul_max_of_nonneg _ _ x.2.1, hxu]; exact hw.1
      · rw [mul_max_of_nonneg _ _ x.2.1, hxu]; exact hw.2.1
      · rw [mul_max_of_nonneg _ _ x.2.1, hxu]; exact hw.2.2

/-- Canonical binary commutative Krasner hyperring on the unit interval `Set.Icc (0 : ℝ) 1`
with `p ⊞ q = {max p q}` for `p ≠ q`, `p ⊞ p = [0, p]`, `-x = x`, and usual real
multiplication. Defined explicitly (non-instance) to avoid polluting upstream typeclasses. -/
@[instance_reducible]
noncomputable def unitIntervalKrasnerHyperring : CommKrasnerHyperring (Set.Icc (0 : ℝ) 1) where
  zero := ⟨0, le_rfl, zero_le_one⟩
  one := ⟨1, zero_le_one, le_rfl⟩
  neg x := x
  mul := iccMul
  npow k x := ⟨x.1 ^ k, pow_nonneg x.2.1 k, pow_le_one₀ x.2.1 x.2.2⟩
  npow_zero x := Subtype.ext (pow_zero x.1)
  npow_succ k x := Subtype.ext (pow_succ x.1 k)
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  zero_mul x := Subtype.ext (zero_mul x.1)
  mul_zero x := Subtype.ext (mul_zero x.1)
  mul_comm x y := Subtype.ext (mul_comm x.1 y.1)
  hadd := iccHadd
  hadd_nonempty p q := by
    by_cases hpq : p = q
    · exact ⟨p, (mem_iccHadd_iff p q p).mpr (Or.inl ⟨hpq, le_rfl⟩)⟩
    · exact ⟨⟨max p.1 q.1, le_max_of_le_left p.2.1, max_le p.2.2 q.2.2⟩,
        (mem_iccHadd_iff p q _).mpr (Or.inr ⟨hpq, rfl⟩)⟩
  hadd_assoc := iccHadd_assoc
  zero_hadd x := by
    ext z
    simp only [Set.mem_singleton_iff, mem_iccHadd_iff_max]
    change (0 : ℝ) ≤ max x.1 z.1 ∧ x.1 ≤ max (0 : ℝ) z.1 ∧ z.1 ≤ max (0 : ℝ) x.1 ↔ z = x
    rw [max_eq_right x.2.1, max_eq_right z.2.1]
    refine ⟨fun ⟨_, hxz, hzx⟩ ↦ Subtype.ext (le_antisymm hzx hxz), ?_⟩
    rintro rfl
    exact ⟨le_max_of_le_left z.2.1, le_rfl, le_rfl⟩
  hadd_zero x := by
    ext z
    simp only [Set.mem_singleton_iff, mem_iccHadd_iff_max]
    change x.1 ≤ max (0 : ℝ) z.1 ∧ (0 : ℝ) ≤ max x.1 z.1 ∧ z.1 ≤ max x.1 (0 : ℝ) ↔ z = x
    rw [max_eq_right z.2.1, max_eq_left x.2.1]
    refine ⟨fun ⟨hxz, _, hzx⟩ ↦ Subtype.ext (le_antisymm hzx hxz), ?_⟩
    rintro rfl
    exact ⟨le_rfl, le_max_of_le_left z.2.1, le_rfl⟩
  mem_hadd_rev {x y z} hz := by
    rw [mem_iccHadd_iff_max] at hz
    refine ⟨(mem_iccHadd_iff_max z y x).mpr ?_, (mem_iccHadd_iff_max x z y).mpr ?_⟩
    · exact ⟨hz.2.2.trans_eq (max_comm _ _), hz.2.1.trans_eq (max_comm _ _),
        hz.1.trans_eq (max_comm _ _)⟩
    · exact ⟨hz.1.trans_eq (max_comm _ _), hz.2.2, hz.2.1⟩
  hadd_comm := iccHadd_comm
  mul_hadd := iccMul_iccHadd
  hadd_mul x y z := by
    have hmul := iccMul_iccHadd z x y
    have h1 : (fun w ↦ iccMul w z) = (iccMul z ·) :=
      funext fun w ↦ Subtype.ext (mul_comm w.1 z.1)
    have h2 : iccMul x z = iccMul z x := Subtype.ext (mul_comm x.1 z.1)
    have h3 : iccMul y z = iccMul z y := Subtype.ext (mul_comm y.1 z.1)
    change (fun w ↦ iccMul w z) '' iccHadd x y = iccHadd (iccMul x z) (iccMul y z)
    rwa [h1, h2, h3]

/-- Lifted commutative Krasner `(2, 3)`-hyperring structure on `Set.Icc (0 : ℝ) 1` (explicit
non-instance). -/
@[instance_reducible]
noncomputable def unitIntervalMN : CommKrasnerMNHyperring (Set.Icc (0 : ℝ) 1) 2 3 :=
  let _ := unitIntervalKrasnerHyperring
  CommKrasnerHyperring.toCommKrasnerMNHyperring (Set.Icc (0 : ℝ) 1) (by omega : 2 ≤ 3)

/-- Definitional unfolding of `unitIntervalMN`. -/
theorem unitIntervalMN_def :
    unitIntervalMN =
      @CommKrasnerHyperring.toCommKrasnerMNHyperring (Set.Icc (0 : ℝ) 1)
        unitIntervalKrasnerHyperring 3 (by omega : 2 ≤ 3) := by
  unfold unitIntervalMN; rfl

/-- Underlying real value of `0` in `unitIntervalMN`. -/
theorem unitIntervalMN_zero_val :
    ((@Zero.zero _ unitIntervalMN.toZero : Set.Icc (0 : ℝ) 1) : ℝ) = 0 := by
  unfold unitIntervalMN unitIntervalKrasnerHyperring; rfl

/-- Underlying real value of `1` in `unitIntervalMN`. -/
theorem unitIntervalMN_one_val :
    ((@One.one _ unitIntervalMN.toOne : Set.Icc (0 : ℝ) 1) : ℝ) = 1 := by
  unfold unitIntervalMN unitIntervalKrasnerHyperring; rfl

/-- Negation is the identity in `unitIntervalMN`. -/
theorem unitIntervalMN_neg (x : Set.Icc (0 : ℝ) 1) :
    @Neg.neg _ unitIntervalMN.toNeg x = x := by
  unfold unitIntervalMN unitIntervalKrasnerHyperring; rfl

/-- Underlying real value of `mulTwo x y` in `unitIntervalMN`. -/
theorem unitIntervalMN_mulTwo_val (x y : Set.Icc (0 : ℝ) 1) :
    (@mulTwo _ 2 3 unitIntervalMN x y).1 = x.1 * y.1 := by
  let _ := unitIntervalKrasnerHyperring
  rw [unitIntervalMN_def, CommKrasnerHyperring.toCommKrasnerMNHyperring_mulTwo]
  rfl

/-- Underlying real value of `hmul v` in `unitIntervalMN`. -/
theorem unitIntervalMN_hmul_val (v : Fin 3 → Set.Icc (0 : ℝ) 1) :
    (@hmul _ 2 3 unitIntervalMN v).1 = (v 0).1 * ((v 1).1 * (v 2).1) := by
  let _ := unitIntervalKrasnerHyperring
  rw [unitIntervalMN_def, CommKrasnerHyperring.toCommKrasnerMNHyperring_hmul]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, mul_one]
  change (iccMul (v 0) (iccMul (v 1) (v 2))).1 = _
  rfl

/-- Underlying real value of `mpow x k` in `unitIntervalMN`. -/
theorem unitIntervalMN_mpow_val (x : Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (@mpow _ 2 3 unitIntervalMN x k).1 = x.1 ^ k := by
  let _ := unitIntervalKrasnerHyperring
  rw [unitIntervalMN_def, CommKrasnerHyperring.toCommKrasnerMNHyperring_mpow]
  change (unitIntervalKrasnerHyperring.npow k x).1 = x.1 ^ k
  unfold unitIntervalKrasnerHyperring
  rfl

/-- Membership characterization for binary hyperaddition `haddTwo` in `unitIntervalMN`. -/
theorem mem_unitIntervalMN_haddTwo_iff (p q z : Set.Icc (0 : ℝ) 1) :
    z ∈ @haddTwo _ 2 unitIntervalMN.toCanonicalNAryHypergroup p q ↔
      (p = q ∧ z.1 ≤ p.1) ∨ (p ≠ q ∧ z.1 = max p.1 q.1) := by
  let _ := unitIntervalKrasnerHyperring
  rw [unitIntervalMN_def, CommKrasnerHyperring.toCommKrasnerMNHyperring_haddTwo]
  change z ∈ unitIntervalKrasnerHyperring.hadd p q ↔ _
  unfold unitIntervalKrasnerHyperring
  exact mem_iccHadd_iff p q z

/-- The hyperideal `Q_half = [0, 1/2]` in the unit-interval `(2, 3)`-hyperring
(Examples 3.2 and 3.4). -/
noncomputable def Q_half : @MNHyperideal (Set.Icc (0 : ℝ) 1) 2 3 unitIntervalMN :=
  let _ := unitIntervalMN
  ofHaddTwo {x : Set.Icc (0 : ℝ) 1 | x.1 ≤ (1 / 2 : ℝ)}
    (by
      have h0 : ((@Zero.zero _ unitIntervalMN.toZero : Set.Icc (0 : ℝ) 1) : ℝ) = 0 :=
        unitIntervalMN_zero_val
      change ((@Zero.zero _ unitIntervalMN.toZero : Set.Icc (0 : ℝ) 1) : ℝ) ≤ (1 / 2 : ℝ)
      rw [h0]
      norm_num)
    (fun {a b} ha hb z hz ↦ by
      rw [mem_unitIntervalMN_haddTwo_iff] at hz
      rcases hz with ⟨rfl, hza⟩ | ⟨_, hzm⟩
      · exact hza.trans ha
      · change z.1 ≤ (1 / 2 : ℝ); rw [hzm]; exact max_le ha hb)
    (fun {a} ha ↦ by simpa [unitIntervalMN_neg] using ha)
    (fun r {a} ha ↦ by
      change (mulTwo r a).1 ≤ (1 / 2 : ℝ)
      rw [unitIntervalMN_mulTwo_val]
      exact le_trans (mul_le_of_le_one_left a.2.1 r.2.2) ha)

/-- Membership in `Q_half`. -/
@[simp] theorem mem_Q_half_iff (x : Set.Icc (0 : ℝ) 1) :
    x ∈ Q_half ↔ x.1 ≤ (1 / 2 : ℝ) := by
  unfold Q_half; rfl

private lemma real_pow_le_half_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ u : ℕ, 1 ≤ u ∧ x ^ u ≤ (1 / 2 : ℝ) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hx1
  refine ⟨n + 1, by omega, ?_⟩
  have hle : x ^ (n + 1) ≤ x ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx0 n) hx1.le
  exact hle.trans hn.le

/-- Radical characterization for `Q_half`: `x ∈ Q_half.rad ↔ x.1 < 1`. -/
@[simp] theorem mem_Q_half_rad_iff (x : Set.Icc (0 : ℝ) 1) :
    x ∈ @MNHyperideal.rad _ 2 3 unitIntervalMN Q_half ↔ x.1 < 1 := by
  let _ := unitIntervalMN
  rw [mem_rad_iff]
  simp only [mem_Q_half_iff, unitIntervalMN_mpow_val]
  constructor
  · rintro ⟨u, hu, hxu⟩
    by_contra hge
    have hx1 : x.1 = 1 := le_antisymm x.2.2 (not_lt.mp hge)
    rw [hx1, one_pow] at hxu
    norm_num at hxu
  · intro hx1
    exact real_pow_le_half_of_lt_one x.2.1 hx1

/-- The singleton `{1}` is `3`-ary multiplicative in `unitIntervalMN`. -/
theorem singleton_one_unitInterval_isNAryMultiplicative :
    @IsNAryMultiplicative _ 2 3 unitIntervalMN {@One.one _ unitIntervalMN.toOne} := by
  let _ := unitIntervalMN
  refine ⟨⟨1, rfl⟩, fun v hv ↦ ?_⟩
  rw [Set.mem_singleton_iff, Subtype.ext_iff, unitIntervalMN_hmul_val, unitIntervalMN_one_val]
  have h0 : (v 0).1 = 1 := by simpa [unitIntervalMN_one_val] using congrArg Subtype.val (hv 0)
  have h1 : (v 1).1 = 1 := by simpa [unitIntervalMN_one_val] using congrArg Subtype.val (hv 1)
  have h2 : (v 2).1 = 1 := by simpa [unitIntervalMN_one_val] using congrArg Subtype.val (hv 2)
  rw [h0, h1, h2]; norm_num

/-- Example 3.2 (`\label{hanieh2}`, repaired `S = {1}`): `Q_half = [0, 1/2]` is strictly `3`-ary
`{1}`-primary in `unitIntervalMN`. -/
theorem Q_half_isStrictNArySPrimary :
    @MNHyperideal.IsStrictNArySPrimary _ 2 3 unitIntervalMN Q_half
      {@One.one _ unitIntervalMN.toOne} := by
  let _ := unitIntervalMN
  rw [isStrictNArySPrimary_iff_mulTwo]
  refine ⟨?_, 1, Set.mem_singleton 1, fun a b hab ↦ ?_⟩
  · rw [Set.disjoint_singleton_right, SetLike.mem_coe, mem_Q_half_iff, unitIntervalMN_one_val]
    norm_num
  · rw [one_mulTwo, one_mulTwo, mem_Q_half_iff, mem_Q_half_rad_iff]
    rw [mem_Q_half_iff, unitIntervalMN_mulTwo_val] at hab
    by_cases hb1 : b.1 = 1
    · exact Or.inl (by simpa [hb1] using hab)
    · exact Or.inr (lt_of_le_of_ne b.2.2 hb1)

/-- Example 3.2 (`\label{hanieh2}`, repaired `S = {1}`): `Q_half` is strictly weakly `3`-ary
`{1}`-primary in `unitIntervalMN`. -/
theorem Q_half_isStrictWeaklyNArySPrimary :
    @IsStrictWeaklyNArySPrimary _ 2 3 unitIntervalMN Q_half
      {@One.one _ unitIntervalMN.toOne} :=
  @MNHyperideal.IsStrictNArySPrimary.isStrictWeaklyNArySPrimary _ 2 3 unitIntervalMN Q_half
    {@One.one _ unitIntervalMN.toOne} Q_half_isStrictNArySPrimary

/-- Example 3.2 (`\label{hanieh2}`, repaired `S = {1}`): `Q_half` is weakly `3`-ary
`{1}`-primary in `unitIntervalMN`. -/
theorem Q_half_isWeaklyNArySPrimary :
    @IsWeaklyNArySPrimary _ 2 3 unitIntervalMN Q_half {@One.one _ unitIntervalMN.toOne} :=
  @IsStrictWeaklyNArySPrimary.isWeaklyNArySPrimary _ 2 3 unitIntervalMN Q_half
    {@One.one _ unitIntervalMN.toOne} Q_half_isStrictWeaklyNArySPrimary

/-- Example 3.4: `Q_half = [0, 1/2]` is not weakly `3`-ary `{1}`-prime in `unitIntervalMN`,
witnessed by `(0.6, 0.7, 0.8)` whose product is `0.336 ≠ 0` in `Q_half`. -/
theorem Q_half_not_isWeaklyNArySPrime :
    ¬ @IsWeaklyNArySPrime _ 2 3 unitIntervalMN Q_half {@One.one _ unitIntervalMN.toOne} := by
  let _ := unitIntervalMN
  intro h'
  obtain ⟨_, s, hs, h⟩ := isWeaklyNArySPrime_iff.mp h'
  have hs1 : s = 1 := Set.mem_singleton_iff.mp hs
  let a : Fin 3 → Set.Icc (0 : ℝ) 1 :=
    ![⟨0.6, by norm_num, by norm_num⟩, ⟨0.7, by norm_num, by norm_num⟩,
      ⟨0.8, by norm_num, by norm_num⟩]
  have ha0 : hmul a ≠ 0 := by
    intro h0
    have hval : (hmul a).1 = ((@Zero.zero _ unitIntervalMN.toZero : Set.Icc (0 : ℝ) 1) : ℝ) :=
      congrArg Subtype.val h0
    rw [unitIntervalMN_hmul_val, unitIntervalMN_zero_val] at hval
    norm_num [a] at hval
  have haQ : hmul a ∈ Q_half := by
    rw [mem_Q_half_iff, unitIntervalMN_hmul_val]
    norm_num [a]
  obtain ⟨i, hi⟩ := h a ha0 haQ
  rw [hs1, one_mulTwo, mem_Q_half_iff] at hi
  fin_cases i <;> norm_num [a] at hi

end UnitInterval

/-! ### Section 2: Modular Quotient Krasner $(2, 3)$-Hyperring (`ZMod 12 / (ZMod 12)ˣ`) -/

section Mod12Quotient

/-- Lifted commutative Krasner `(2, 3)`-hyperring structure on
`KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)` (explicit non-instance). -/
@[instance_reducible]
def mod12MN : CommKrasnerMNHyperring (KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) 2 3 :=
  CommKrasnerHyperring.toCommKrasnerMNHyperring
    (KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) (by omega : 2 ≤ 3)

/-- Definitional unfolding of `mod12MN`. -/
theorem mod12MN_def :
    mod12MN = CommKrasnerHyperring.toCommKrasnerMNHyperring
      (KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) (by omega : 2 ≤ 3) := by
  unfold mod12MN; rfl

/-- Canonical projection from `ZMod 12` to `KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)`. -/
def mod12Mk (k : ZMod 12) : KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ) :=
  KrasnerQuotient.mk (⊤ : Subgroup (ZMod 12)ˣ) k

/-- Definitional unfolding of `mod12Mk`. -/
theorem mod12Mk_def (k : ZMod 12) :
    mod12Mk k = KrasnerQuotient.mk (⊤ : Subgroup (ZMod 12)ˣ) k := by
  unfold mod12Mk; rfl

/-- Coset class of `0 : ZMod 12` is `0`. -/
@[simp] theorem mod12Mk_zero : mod12Mk 0 = 0 := by
  rw [mod12Mk_def, KrasnerQuotient.mk_zero]

/-- Coset class of `1 : ZMod 12` is `1`. -/
@[simp] theorem mod12Mk_one : mod12Mk 1 = 1 := by
  rw [mod12Mk_def, KrasnerQuotient.mk_one]

/-- Multiplication of coset classes in `KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)`. -/
@[simp] theorem mod12Mk_mul (x y : ZMod 12) : mod12Mk x * mod12Mk y = mod12Mk (x * y) := by
  simp only [mod12Mk_def, KrasnerQuotient.mk_mul]

/-- Negation of a coset class in `KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)`. -/
@[simp] theorem mod12Mk_neg (x : ZMod 12) : -mod12Mk x = mod12Mk (-x) := by
  simp only [mod12Mk_def, KrasnerQuotient.neg_mk]

/-- Scalar `0` in `mod12MN` agrees with `mod12Mk 0`. -/
theorem mod12MN_zero : @Zero.zero _ mod12MN.toZero = mod12Mk 0 := by
  rw [mod12MN_def, mod12Mk_zero]; rfl

/-- Multiplicative identity `1` in `mod12MN` agrees with `mod12Mk 1`. -/
theorem mod12MN_one : @One.one _ mod12MN.toOne = mod12Mk 1 := by
  rw [mod12MN_def, mod12Mk_one]; rfl

/-- Binary multiplication `mulTwo` in `mod12MN` agrees with quotient multiplication. -/
theorem mod12MN_mulTwo (x y : KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) :
    @mulTwo _ 2 3 mod12MN x y = x * y := by
  rw [mod12MN_def]
  exact CommKrasnerHyperring.toCommKrasnerMNHyperring_mulTwo
    (KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) (by omega : 2 ≤ 3) x y

/-- Ternary multiplication `hmul` in `mod12MN` agrees with `(v 0) * ((v 1) * (v 2))`. -/
theorem mod12MN_hmul (v : Fin 3 → KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) :
    @hmul _ 2 3 mod12MN v = v 0 * (v 1 * v 2) := by
  rw [mod12MN_def, CommKrasnerHyperring.toCommKrasnerMNHyperring_hmul]
  simp [List.ofFn_succ, mul_one]

/-- Power `mpow` in `mod12MN` agrees with quotient exponentiation. -/
theorem mod12MN_mpow (x : KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) (k : ℕ) :
    @mpow _ 2 3 mod12MN x k = x ^ k := by
  rw [mod12MN_def]
  exact CommKrasnerHyperring.toCommKrasnerMNHyperring_mpow
    (KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) (by omega : 2 ≤ 3) x k

/-- Binary hyperaddition `haddTwo` in `mod12MN` agrees with `HyperAdd.hadd`. -/
theorem mod12MN_haddTwo (x y : KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) :
    @haddTwo _ 2 mod12MN.toCanonicalNAryHypergroup x y = HyperAdd.hadd x y := by
  rw [mod12MN_def]; rfl

private def u5 : (ZMod 12)ˣ := ⟨5, 5, by decide, by decide⟩
private def u7 : (ZMod 12)ˣ := ⟨7, 7, by decide, by decide⟩
private def u11 : (ZMod 12)ˣ := ⟨11, 11, by decide, by decide⟩

private lemma zmod12_unit_cases (u : (ZMod 12)ˣ) :
    (u : ZMod 12) = 1 ∨ (u : ZMod 12) = 5 ∨ (u : ZMod 12) = 7 ∨ (u : ZMod 12) = 11 := by
  have hinv : ∃ v : ZMod 12, (u : ZMod 12) * v = 1 := ⟨(u⁻¹ : (ZMod 12)ˣ), u.mul_inv⟩
  have hall : ∀ a : ZMod 12, (∃ v : ZMod 12, a * v = 1) →
      a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 := by decide
  exact hall (u : ZMod 12) hinv

/-- Decidable coset equality criterion in `KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)`. -/
theorem mod12Mk_eq_iff (x y : ZMod 12) :
    mod12Mk x = mod12Mk y ↔ y = x * 1 ∨ y = x * 5 ∨ y = x * 7 ∨ y = x * 11 := by
  rw [mod12Mk_def, mod12Mk_def, KrasnerQuotient.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, -, rfl⟩
    rcases zmod12_unit_cases u with hu | hu | hu | hu <;> simp [hu]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Subgroup.mem_top 1, rfl⟩
    · exact ⟨u5, Subgroup.mem_top u5, rfl⟩
    · exact ⟨u7, Subgroup.mem_top u7, rfl⟩
    · exact ⟨u11, Subgroup.mem_top u11, rfl⟩

/-- Zero-coset criterion in `mod12Mk`: `mod12Mk x = 0 ↔ x = 0`. -/
theorem mod12Mk_eq_zero_iff (x : ZMod 12) : mod12Mk x = 0 ↔ x = 0 := by
  rw [mod12Mk_def, KrasnerQuotient.mk_eq_zero_iff]

/-- Coset identity `mod12Mk 3 = mod12Mk 9` (since `9 = 3 * 7` in `ZMod 12`). -/
theorem mod12Mk_three_eq_nine : mod12Mk 3 = mod12Mk 9 :=
  (mod12Mk_eq_iff 3 9).mpr (by decide)

/-- The `3`-ary multiplicative subset `S_mod12 = {mod12Mk 1, mod12Mk 3, mod12Mk 9}` in
`KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)` (Example 3.3). -/
def S_mod12 : Set (KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) :=
  {mod12Mk 1, mod12Mk 3, mod12Mk 9}

/-- Definitional unfolding of `S_mod12`. -/
theorem S_mod12_def :
    S_mod12 = ({mod12Mk 1, mod12Mk 3, mod12Mk 9} :
      Set (KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ))) := by
  unfold S_mod12; rfl

/-- Membership characterization for `mod12Mk x ∈ S_mod12`. -/
theorem mod12Mk_mem_S_mod12_iff (x : ZMod 12) :
    mod12Mk x ∈ S_mod12 ↔ x = 1 ∨ x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 3 ∨ x = 9 := by
  rw [S_mod12_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mod12Mk_eq_iff]
  have hdec : ∀ a : ZMod 12,
      ((1 = a * 1 ∨ 1 = a * 5 ∨ 1 = a * 7 ∨ 1 = a * 11) ∨
        (3 = a * 1 ∨ 3 = a * 5 ∨ 3 = a * 7 ∨ 3 = a * 11) ∨
        (9 = a * 1 ∨ 9 = a * 5 ∨ 9 = a * 7 ∨ 9 = a * 11)) ↔
        (a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 ∨ a = 3 ∨ a = 9) := by decide
  exact hdec x

/-- Example 3.3: `S_mod12` is `3`-ary multiplicative in `mod12MN`. -/
theorem S_mod12_isNAryMultiplicative :
    @IsNAryMultiplicative (KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) 2 3 mod12MN S_mod12 := by
  let _ := mod12MN
  refine ⟨⟨mod12Mk 1, by simp [S_mod12_def]⟩, fun v hv ↦ ?_⟩
  rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) (v 0) with ⟨x₀, hx₀⟩
  rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) (v 1) with ⟨x₁, hx₁⟩
  rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) (v 2) with ⟨x₂, hx₂⟩
  change mod12Mk x₀ = v 0 at hx₀
  change mod12Mk x₁ = v 1 at hx₁
  change mod12Mk x₂ = v 2 at hx₂
  have h₀ : mod12Mk x₀ ∈ S_mod12 := hx₀ ▸ hv 0
  have h₁ : mod12Mk x₁ ∈ S_mod12 := hx₁ ▸ hv 1
  have h₂ : mod12Mk x₂ ∈ S_mod12 := hx₂ ▸ hv 2
  rw [mod12MN_hmul, ← hx₀, ← hx₁, ← hx₂, mod12Mk_mul, mod12Mk_mul, mod12Mk_mem_S_mod12_iff]
  rw [mod12Mk_mem_S_mod12_iff] at h₀ h₁ h₂
  have hclose : ∀ a b c : ZMod 12,
      (a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 ∨ a = 3 ∨ a = 9) →
      (b = 1 ∨ b = 5 ∨ b = 7 ∨ b = 11 ∨ b = 3 ∨ b = 9) →
      (c = 1 ∨ c = 5 ∨ c = 7 ∨ c = 11 ∨ c = 3 ∨ c = 9) →
      a * (b * c) = 1 ∨ a * (b * c) = 5 ∨ a * (b * c) = 7 ∨ a * (b * c) = 11 ∨
        a * (b * c) = 3 ∨ a * (b * c) = 9 := by decide
  exact hclose x₀ x₁ x₂ h₀ h₁ h₂

/-- The hyperideal `Q_mod12 = {mod12Mk 0, mod12Mk 4}` in `mod12MN` (Example 3.3). -/
def Q_mod12 : @MNHyperideal (KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)) 2 3 mod12MN :=
  let _ := mod12MN
  ofHaddTwo {mod12Mk 0, mod12Mk 4}
    (by
      change @Zero.zero _ mod12MN.toZero ∈ ({mod12Mk 0, mod12Mk 4} : Set _)
      rw [mod12MN_zero]
      exact Or.inl rfl)
    (fun {a b} ha hb z hz ↦ by
      rw [mod12MN_haddTwo] at hz
      rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) z with ⟨w, rfl⟩
      change mod12Mk w ∈ HyperAdd.hadd a b at hz
      change mod12Mk w ∈ ({mod12Mk 0, mod12Mk 4} : Set _)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Or.inl (by simpa [mod12Mk_zero] using hz)
      · exact Or.inr (by simpa [mod12Mk_zero] using hz)
      · exact Or.inr (by simpa [mod12Mk_zero] using hz)
      · simp only [mod12Mk_def] at hz
        rw [KrasnerQuotient.mem_hadd_mk_iff] at hz
        rcases hz with ⟨u, -, v, -, hw⟩
        have h44 : ∀ u' v' : ZMod 12,
            (u' = 1 ∨ u' = 5 ∨ u' = 7 ∨ u' = 11) →
            (v' = 1 ∨ v' = 5 ∨ v' = 7 ∨ v' = 11) →
            4 * u' + 4 * v' = 0 * 1 ∨ 4 * u' + 4 * v' = 4 * 1 ∨
              4 * u' + 4 * v' = 4 * 5 := by decide
        rcases h44 u v (zmod12_unit_cases u) (zmod12_unit_cases v) with h0 | h4 | h8
        · exact Or.inl ((mod12Mk_eq_iff 0 w).mpr (by simpa [hw] using h0)).symm
        · exact Or.inr ((mod12Mk_eq_iff 4 w).mpr (by simpa [hw] using Or.inl h4)).symm
        · exact Or.inr
            ((mod12Mk_eq_iff 4 w).mpr (by simpa [hw] using Or.inr (Or.inl h8))).symm)
    (fun {a} ha ↦ by
      rcases ha with rfl | rfl
      · left; exact mod12Mk_neg 0
      · right; rw [mod12Mk_neg]; exact ((mod12Mk_eq_iff 4 (-4)).mpr (by decide)).symm)
    (fun r {a} ha ↦ by
      rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) r with ⟨x, hx⟩
      change mod12Mk x = r at hx
      rw [← hx, mod12MN_mulTwo]
      rcases ha with rfl | rfl
      · left; simp [mod12Mk_zero]
      · rw [mod12Mk_mul]
        have hx4 : ∀ y : ZMod 12,
            y * 4 = 0 * 1 ∨ y * 4 = 4 * 1 ∨ y * 4 = 4 * 5 := by decide
        rcases hx4 x with h0 | h4 | h8
        · exact Or.inl ((mod12Mk_eq_iff 0 (x * 4)).mpr (Or.inl h0)).symm
        · exact Or.inr ((mod12Mk_eq_iff 4 (x * 4)).mpr (Or.inl h4)).symm
        · exact Or.inr ((mod12Mk_eq_iff 4 (x * 4)).mpr (Or.inr (Or.inl h8))).symm)

/-- Membership characterization for `mod12Mk x ∈ Q_mod12`. -/
@[simp] theorem mod12Mk_mem_Q_mod12_iff (x : ZMod 12) :
    mod12Mk x ∈ Q_mod12 ↔ x = 0 ∨ x = 4 ∨ x = 8 := by
  have hset : mod12Mk x ∈ Q_mod12 ↔
      mod12Mk x ∈ ({mod12Mk 0, mod12Mk 4} : Set _) := by
    unfold Q_mod12; rfl
  rw [hset]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mod12Mk_eq_iff]
  have hdec : ∀ a : ZMod 12,
      ((0 = a * 1 ∨ 0 = a * 5 ∨ 0 = a * 7 ∨ 0 = a * 11) ∨
        (4 = a * 1 ∨ 4 = a * 5 ∨ 4 = a * 7 ∨ 4 = a * 11)) ↔
        (a = 0 ∨ a = 4 ∨ a = 8) := by decide
  exact hdec x

private lemma zmod12_odd_pow (x : ZMod 12)
    (hx : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9 ∨ x = 11) (u : ℕ) :
    x ^ u = 1 ∨ x ^ u = 3 ∨ x ^ u = 5 ∨ x ^ u = 7 ∨ x ^ u = 9 ∨ x ^ u = 11 := by
  induction u with
  | zero => simp
  | succ u ih =>
      rw [pow_succ]
      have hmul : ∀ a b : ZMod 12,
          (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11) →
          (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11) →
          a * b = 1 ∨ a * b = 3 ∨ a * b = 5 ∨ a * b = 7 ∨ a * b = 9 ∨ a * b = 11 := by decide
      exact hmul (x ^ u) x ih hx

private lemma mod12Mk_pow (x : ZMod 12) (u : ℕ) :
    (mod12Mk x) ^ u = mod12Mk (x ^ u) := by
  induction u with
  | zero => simp [mod12Mk_one]
  | succ u ih => rw [pow_succ, pow_succ, ih, mod12Mk_mul]

/-- Membership characterization for `mod12Mk x ∈ Q_mod12.rad`. -/
@[simp] theorem mod12Mk_mem_Q_mod12_rad_iff (x : ZMod 12) :
    mod12Mk x ∈ @MNHyperideal.rad _ 2 3 mod12MN Q_mod12 ↔
      x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 10 := by
  let _ := mod12MN
  rw [mem_rad_iff]
  constructor
  · rintro ⟨u, _, huQ⟩
    rw [mod12MN_mpow, mod12Mk_pow, mod12Mk_mem_Q_mod12_iff] at huQ
    by_contra hnot
    have hodd : ∀ a : ZMod 12,
        ¬ (a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8 ∨ a = 10) →
        a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 := by decide
    have hpow_odd := zmod12_odd_pow x (hodd x hnot) u
    have hdisj : ∀ y : ZMod 12,
        (y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7 ∨ y = 9 ∨ y = 11) →
        ¬ (y = 0 ∨ y = 4 ∨ y = 8) := by decide
    exact hdisj (x ^ u) hpow_odd huQ
  · intro hx
    have hex : ∃ u : ℕ, 1 ≤ u ∧ (x ^ u = 0 ∨ x ^ u = 4 ∨ x ^ u = 8) := by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, le_rfl, Or.inl (by decide)⟩
      · exact ⟨2, by omega, Or.inr (Or.inl (by decide))⟩
      · exact ⟨1, le_rfl, Or.inr (Or.inl (by decide))⟩
      · exact ⟨2, by omega, Or.inl (by decide)⟩
      · exact ⟨1, le_rfl, Or.inr (Or.inr (by decide))⟩
      · exact ⟨2, by omega, Or.inr (Or.inl (by decide))⟩
    rcases hex with ⟨u, hu, hpow⟩
    refine ⟨u, hu, ?_⟩
    rw [mod12MN_mpow, mod12Mk_pow, mod12Mk_mem_Q_mod12_iff]
    exact hpow

/-- Example 3.3: the radical of `Q_mod12` is `{0, 2, 4, 6}`. -/
theorem Q_mod12_rad_eq :
    (@SetLike.coe _ _ (@MNHyperideal.instSetLike _ 2 3 mod12MN)
        (@MNHyperideal.rad _ 2 3 mod12MN Q_mod12)) =
      {mod12Mk 0, mod12Mk 2, mod12Mk 4, mod12Mk 6} := by
  let _ := mod12MN
  ext q
  rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) q with ⟨x, rfl⟩
  change mod12Mk x ∈ @MNHyperideal.rad _ 2 3 mod12MN Q_mod12 ↔
    mod12Mk x ∈ ({mod12Mk 0, mod12Mk 2, mod12Mk 4, mod12Mk 6} : Set _)
  rw [mod12Mk_mem_Q_mod12_rad_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mod12Mk_eq_iff]
  have hdec : ∀ a : ZMod 12,
      (a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8 ∨ a = 10) ↔
        ((0 = a * 1 ∨ 0 = a * 5 ∨ 0 = a * 7 ∨ 0 = a * 11) ∨
          (2 = a * 1 ∨ 2 = a * 5 ∨ 2 = a * 7 ∨ 2 = a * 11) ∨
          (4 = a * 1 ∨ 4 = a * 5 ∨ 4 = a * 7 ∨ 4 = a * 11) ∨
          (6 = a * 1 ∨ 6 = a * 5 ∨ 6 = a * 7 ∨ 6 = a * 11)) := by decide
  exact hdec x

/-- Example 3.3: `Q_mod12` is strictly `3`-ary `S_mod12`-primary in
`mod12MN`. -/
theorem Q_mod12_isStrictNArySPrimary :
    @MNHyperideal.IsStrictNArySPrimary _ 2 3 mod12MN Q_mod12 S_mod12 := by
  let _ := mod12MN
  rw [isStrictNArySPrimary_iff_mulTwo]
  refine ⟨?_, mod12Mk 3, by simp [S_mod12_def], fun a b hab ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro q hqQ hqS
    rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) q with ⟨x, rfl⟩
    change mod12Mk x ∈ Q_mod12 at hqQ
    change mod12Mk x ∈ S_mod12 at hqS
    rw [mod12Mk_mem_Q_mod12_iff] at hqQ
    rw [mod12Mk_mem_S_mod12_iff] at hqS
    have hdisj : ∀ y : ZMod 12,
        (y = 0 ∨ y = 4 ∨ y = 8) →
        ¬ (y = 1 ∨ y = 5 ∨ y = 7 ∨ y = 11 ∨ y = 3 ∨ y = 9) := by decide
    exact hdisj x hqQ hqS
  · rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) a with ⟨x, rfl⟩
    rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) b with ⟨y, rfl⟩
    change mulTwo (mod12Mk x) (mod12Mk y) ∈ Q_mod12 at hab
    rw [mod12MN_mulTwo, mod12Mk_mul, mod12Mk_mem_Q_mod12_iff] at hab
    rw [mod12MN_mulTwo, mod12MN_mulTwo]
    change mod12Mk 3 * mod12Mk x ∈ Q_mod12 ∨
      mod12Mk 3 * mod12Mk y ∈ @MNHyperideal.rad _ 2 3 mod12MN Q_mod12
    rw [mod12Mk_mul, mod12Mk_mul,
      mod12Mk_mem_Q_mod12_iff, mod12Mk_mem_Q_mod12_rad_iff]
    have hcheck : ∀ x' y' : ZMod 12,
        (x' * y' = 0 ∨ x' * y' = 4 ∨ x' * y' = 8) →
        (3 * x' = 0 ∨ 3 * x' = 4 ∨ 3 * x' = 8) ∨
        (3 * y' = 0 ∨ 3 * y' = 2 ∨ 3 * y' = 4 ∨ 3 * y' = 6 ∨ 3 * y' = 8 ∨ 3 * y' = 10) := by
      decide
    exact hcheck x y hab

/-- Example 3.3: `Q_mod12` is strictly weakly `3`-ary `S_mod12`-primary in
`mod12MN`. -/
theorem Q_mod12_isStrictWeaklyNArySPrimary :
    @IsStrictWeaklyNArySPrimary _ 2 3 mod12MN Q_mod12 S_mod12 :=
  @MNHyperideal.IsStrictNArySPrimary.isStrictWeaklyNArySPrimary _ 2 3 mod12MN Q_mod12 S_mod12
    Q_mod12_isStrictNArySPrimary

/-- Example 3.3: `Q_mod12` is weakly `3`-ary `S_mod12`-primary in
`mod12MN`. -/
theorem Q_mod12_isWeaklyNArySPrimary :
    @IsWeaklyNArySPrimary _ 2 3 mod12MN Q_mod12 S_mod12 :=
  @IsStrictWeaklyNArySPrimary.isWeaklyNArySPrimary _ 2 3 mod12MN Q_mod12 S_mod12
    Q_mod12_isStrictWeaklyNArySPrimary

/-- Example 3.7: `Q_mod12` is not `3`-ary `S_mod12`-prime in `mod12MN`, witnessed by
`![mod12Mk 2, mod12Mk 2, mod12Mk 3]`, whose product lies in `Q_mod12` while no `s ∈ S_mod12`
multiplies `mod12Mk 2` or `mod12Mk 3` into `Q_mod12`. -/
theorem Q_mod12_not_isNArySPrime :
    ¬ @MNHyperideal.IsNArySPrime _ 2 3 mod12MN Q_mod12 S_mod12 := by
  let _ := mod12MN
  intro h'
  rw [isNArySPrime_def] at h'
  rcases h' with ⟨_, s, hs, h⟩
  let v : Fin 3 → KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ) :=
    ![mod12Mk 2, mod12Mk 2, mod12Mk 3]
  have hvQ : hmul v ∈ Q_mod12 := by
    rw [mod12MN_hmul]
    change mod12Mk 2 * (mod12Mk 2 * mod12Mk 3) ∈ Q_mod12
    rw [mod12Mk_mul, mod12Mk_mul, mod12Mk_mem_Q_mod12_iff]
    decide
  rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) s with ⟨x, hx⟩
  change mod12Mk x = s at hx
  rw [← hx, mod12Mk_mem_S_mod12_iff] at hs
  obtain ⟨i, hi⟩ := h v hvQ
  rw [← hx, mod12MN_mulTwo] at hi
  have hno2 : ∀ y : ZMod 12,
      (y = 1 ∨ y = 5 ∨ y = 7 ∨ y = 11 ∨ y = 3 ∨ y = 9) →
      ¬ (y * 2 = 0 ∨ y * 2 = 4 ∨ y * 2 = 8) := by decide
  have hno3 : ∀ y : ZMod 12,
      (y = 1 ∨ y = 5 ∨ y = 7 ∨ y = 11 ∨ y = 3 ∨ y = 9) →
      ¬ (y * 3 = 0 ∨ y * 3 = 4 ∨ y * 3 = 8) := by decide
  fin_cases i
  · change mod12Mk x * mod12Mk 2 ∈ Q_mod12 at hi
    rw [mod12Mk_mul, mod12Mk_mem_Q_mod12_iff] at hi
    exact hno2 x hs hi
  · change mod12Mk x * mod12Mk 2 ∈ Q_mod12 at hi
    rw [mod12Mk_mul, mod12Mk_mem_Q_mod12_iff] at hi
    exact hno2 x hs hi
  · change mod12Mk x * mod12Mk 3 ∈ Q_mod12 at hi
    rw [mod12Mk_mul, mod12Mk_mem_Q_mod12_iff] at hi
    exact hno3 x hs hi

/-- Strengthened Example 3.7: `Q_mod12` is not even weakly `3`-ary `S_mod12`-prime in
`mod12MN`, witnessed by `![mod12Mk 2, mod12Mk 2, mod12Mk 1]` whose product `mod12Mk 4 ≠ 0` lies
in `Q_mod12`. -/
theorem Q_mod12_not_isWeaklyNArySPrime :
    ¬ @IsWeaklyNArySPrime _ 2 3 mod12MN Q_mod12 S_mod12 := by
  let _ := mod12MN
  intro h'
  obtain ⟨_, s, hs, h⟩ := isWeaklyNArySPrime_iff.mp h'
  let v : Fin 3 → KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ) :=
    ![mod12Mk 2, mod12Mk 2, mod12Mk 1]
  have hv0 : hmul v ≠ 0 := by
    rw [mod12MN_hmul]
    change mod12Mk 2 * (mod12Mk 2 * mod12Mk 1) ≠ mod12Mk 0
    rw [mod12Mk_mul, mod12Mk_mul, ne_eq, mod12Mk_eq_iff]
    decide
  have hvQ : hmul v ∈ Q_mod12 := by
    rw [mod12MN_hmul]
    change mod12Mk 2 * (mod12Mk 2 * mod12Mk 1) ∈ Q_mod12
    rw [mod12Mk_mul, mod12Mk_mul, mod12Mk_mem_Q_mod12_iff]
    decide
  rcases KrasnerQuotient.mk_surjective (⊤ : Subgroup (ZMod 12)ˣ) s with ⟨x, hx⟩
  change mod12Mk x = s at hx
  rw [← hx, mod12Mk_mem_S_mod12_iff] at hs
  obtain ⟨i, hi⟩ := h v hv0 hvQ
  rw [← hx, mod12MN_mulTwo] at hi
  have hno2 : ∀ y : ZMod 12,
      (y = 1 ∨ y = 5 ∨ y = 7 ∨ y = 11 ∨ y = 3 ∨ y = 9) →
      ¬ (y * 2 = 0 ∨ y * 2 = 4 ∨ y * 2 = 8) := by decide
  have hno1 : ∀ y : ZMod 12,
      (y = 1 ∨ y = 5 ∨ y = 7 ∨ y = 11 ∨ y = 3 ∨ y = 9) →
      ¬ (y * 1 = 0 ∨ y * 1 = 4 ∨ y * 1 = 8) := by decide
  fin_cases i
  · change mod12Mk x * mod12Mk 2 ∈ Q_mod12 at hi
    rw [mod12Mk_mul, mod12Mk_mem_Q_mod12_iff] at hi
    exact hno2 x hs hi
  · change mod12Mk x * mod12Mk 2 ∈ Q_mod12 at hi
    rw [mod12Mk_mul, mod12Mk_mem_Q_mod12_iff] at hi
    exact hno2 x hs hi
  · change mod12Mk x * mod12Mk 1 ∈ Q_mod12 at hi
    rw [mod12Mk_mul, mod12Mk_mem_Q_mod12_iff] at hi
    exact hno1 x hs hi

end Mod12Quotient

end Papers.arxiv_2408_01758
