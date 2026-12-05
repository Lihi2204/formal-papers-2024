module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Dexue Zhang, "The bounded ideal
   monad on the category of quasi-metric spaces and its algebras", arXiv:2410.04674,
   https://arxiv.org/abs/2410.04674v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Domain.LocalDcpo
public import Papers.arxiv_2410_04674.Defs

/-!
# Formal Balls, Yoneda Limits, and Standard Quasi-Metric Spaces

This module formalizes the formal-ball results in Section 2 of Kai Wang and Dexue Zhang,
*"The bounded ideal monad on the category of quasi-metric spaces and its algebras"*
(`arXiv:2410.04674`):

- Self-indexed directed sets `{(x_i, r_i)}_{i ∈ D}` of `FormalBall X` induce forward Cauchy nets
  `x_i` (`isForwardCauchy_of_directed_formalBall`, `isForwardCauchy_of_monotone_formalBall`).
- **Lemma 2.2**: if `x` is a Yoneda limit of `{x_i}` and
  `r = ⨅ i, r_i`, then `(x, r)` is a least upper bound of `D` in `FormalBall X`
  (`isLUB_formalBall_of_isYonedaLimit`).
- **Definition 2.3**: `IsStandard X` (whenever a directed set of
  formal balls has a join, its center net has a Yoneda limit), plus the componentwise join
  characterization (`isLUB_formalBall_iff_of_isStandard`).
- **Lemma 2.4**: if `⨅ r_i = 0`, `(b, 0)` is a join of
  `{(x_i, r_i)}`, and for every `t : ℝ≥0` the shifted set `{(x_i, t + r_i)}` has a join, then `b`
  is a Yoneda limit of `{x_i}` (`isYonedaLimit_of_formalBall_shift`).
- **Proposition 2.5**: equivalence between `IsStandard X` and
  the Goubault-Larrecq–Ng shift-and-retract join criterion (`IsStandardGLN`, `isStandard_iff_gln`).
- **Theorem 2.6** (`main.tex` lines 204–207):
  - (i) Every Yoneda complete quasi-metric space is standard (`IsYonedaComplete.isStandard`,
    Goubault-Larrecq and Ng 2017, Proposition 2.2).
  - (ii) A quasi-metric space is Yoneda complete if and only if `FormalBall X` is a dcpo
    (`isYonedaComplete_iff_isDirectedComplete_formalBall`, Kostanek and Waszkiewicz 2010,
    Theorem 7.1), together with arbitrary-universe forward Cauchy limit existence
    (`exists_isYonedaLimit_of_isDirectedComplete_formalBall`).

## Main declarations

* `Papers.arxiv_2410_04674.isForwardCauchy_of_directed_formalBall`
* `Papers.arxiv_2410_04674.isLUB_formalBall_of_isYonedaLimit`
* `Papers.arxiv_2410_04674.IsStandard`, `Papers.arxiv_2410_04674.isStandard_iff`
* `Papers.arxiv_2410_04674.isLUB_formalBall_iff_of_isStandard`
* `Papers.arxiv_2410_04674.isYonedaLimit_of_formalBall_shift`
* `Papers.arxiv_2410_04674.IsStandardGLN`, `Papers.arxiv_2410_04674.isStandard_iff_gln`
* `Papers.arxiv_2410_04674.IsYonedaComplete.isStandard`
* `Papers.arxiv_2410_04674.isYonedaComplete_iff_isDirectedComplete_formalBall`

## Source correspondence

* `main.tex`, Section 2 (lines 143–207):
  - Self-indexed directed sets and forward Cauchy property (lines 143–145)
  - Lemma 2.2 (`\label{join of directed set in BX}`, lines 147–148)
  - Definition 2.3 (`\label{defn of standard}`, lines 152–156)
  - Lemma 2.4 (`\label{yoneda complete = dcpo}`, lines 158–184)
  - Proposition 2.5 (`\label{equivalence of the defn}`, lines 187–202)
  - Theorem 2.6 (lines 204–207)

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal
open Set

namespace Papers.arxiv_2410_04674

universe u v

section DirectedFormalBall

variable {X : Type u} [QuasiMetricSpace X]

/-- Directedness of a subset `D : Set (FormalBall X)` induces `IsDirectedIndex D` on the
subtype `D` (viewing a directed set as a monotone self-indexed net; main.tex, line 143). -/
lemma isDirectedIndex_of_directedOn {D : Set (FormalBall X)}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    IsDirectedIndex D where
  nonempty := hne.to_subtype
  directed i j := by
    obtain ⟨k, hkD, hik, hjk⟩ := hdir i.1 i.2 j.1 j.2
    exact ⟨⟨k, hkD⟩, hik, hjk⟩

private lemma exists_lt_of_iInf_lt_ennreal {ι : Type*} (f : ι → ℝ≥0∞) {b : ℝ≥0∞}
    (h : (⨅ i : ι, f i) < b) : ∃ i : ι, f i < b := by
  by_contra hnot
  push Not at hnot
  exact absurd (le_iInf hnot) (not_le_of_gt h)

/-- In `ℝ≥0∞`, for a nonempty family `r : ι → ℝ≥0`, `⨅ i, (r i : ℝ≥0∞)` equals the coercion
of `⨅ i, r i : ℝ≥0`. -/
lemma iInf_nnreal_coe_eq {ι : Type*} [Nonempty ι] (r : ι → ℝ≥0) :
    ((⨅ i : ι, r i : ℝ≥0) : ℝ≥0∞) = ⨅ i : ι, (r i : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i ↦ ?_
    exact ENNReal.coe_le_coe.mpr (ciInf_le (OrderBot.bddBelow _) i)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ j : ι, r j) hε)
    have h1 : (⨅ j : ι, (r j : ℝ≥0∞)) ≤ (r i : ℝ≥0∞) := iInf_le _ i
    have h2 : (r i : ℝ≥0∞) ≤ ((⨅ j : ι, r j : ℝ≥0) : ℝ≥0∞) + (ε : ℝ≥0∞) := by
      exact_mod_cast hi.le
    exact h1.trans h2

/-- In `ℝ≥0∞`, `⨅ i, (r i : ℝ≥0∞) < ⊤` when `ι` is nonempty. -/
lemma iInf_nnreal_lt_top {ι : Type*} [Nonempty ι] (r : ι → ℝ≥0) :
    (⨅ i : ι, (r i : ℝ≥0∞)) < ⊤ :=
  lt_of_le_of_lt (iInf_le _ (Classical.arbitrary ι)) ENNReal.coe_lt_top

/-- If `D : Set (FormalBall X)` is nonempty and directed, then the center net `i ↦ i.1.center` on
`D` is forward Cauchy (main.tex, line 145). -/
theorem isForwardCauchy_of_directed_formalBall {D : Set (FormalBall X)}
    (hne : D.Nonempty) (_hdir : DirectedOn (· ≤ ·) D) :
    IsForwardCauchy (fun i : D ↦ i.1.center) := by
  have : Nonempty D := hne.to_subtype
  rw [isForwardCauchy_iff, ← nonpos_iff_eq_zero]
  set rInf : ℝ≥0 := ⨅ i : D, i.1.radius
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right rInf hε)
  refine (iInf_le _ i₀).trans ?_
  refine iSup₂_le fun j hij ↦ iSup₂_le fun k hjk ↦ ?_
  have hri : (j.1.radius : ℝ≥0∞) ≤ (i₀.1.radius : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (FormalBall.radius_anti hij)
  have hdk : qdist j.1.center k.1.center + (k.1.radius : ℝ≥0∞) ≤ (j.1.radius : ℝ≥0∞) :=
    FormalBall.le_iff.mp hjk
  have hrInf_le : (rInf : ℝ≥0∞) ≤ (k.1.radius : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (ciInf_le (OrderBot.bddBelow _) k)
  have hsum : qdist j.1.center k.1.center + (rInf : ℝ≥0∞) ≤ (i₀.1.radius : ℝ≥0∞) :=
    (add_le_add le_rfl hrInf_le).trans (hdk.trans hri)
  have hi₀_bound : (i₀.1.radius : ℝ≥0∞) ≤ (rInf : ℝ≥0∞) + (ε : ℝ≥0∞) := by
    exact_mod_cast hi₀.le
  rw [add_comm (rInf : ℝ≥0∞) (ε : ℝ≥0∞)] at hi₀_bound
  exact (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp (hsum.trans hi₀_bound)

/-- Generalized form of `isForwardCauchy_of_directed_formalBall` for any monotone net of formal
balls `b : D → FormalBall X` indexed by a nonempty preorder `D`. -/
theorem isForwardCauchy_of_monotone_formalBall {D : Type*} [Preorder D] [Nonempty D]
    (b : D → FormalBall X) (hb : Monotone b) :
    IsForwardCauchy (fun i ↦ (b i).center) := by
  rw [isForwardCauchy_iff, ← nonpos_iff_eq_zero]
  set rInf : ℝ≥0 := ⨅ i : D, (b i).radius
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right rInf hε)
  refine (iInf_le _ i₀).trans ?_
  refine iSup₂_le fun j hij ↦ iSup₂_le fun k hjk ↦ ?_
  have hri : ((b j).radius : ℝ≥0∞) ≤ ((b i₀).radius : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (FormalBall.radius_anti (hb hij))
  have hdk : qdist (b j).center (b k).center + ((b k).radius : ℝ≥0∞) ≤
      ((b j).radius : ℝ≥0∞) := FormalBall.le_iff.mp (hb hjk)
  have hrInf_le : (rInf : ℝ≥0∞) ≤ ((b k).radius : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (ciInf_le (OrderBot.bddBelow _) k)
  have hsum : qdist (b j).center (b k).center + (rInf : ℝ≥0∞) ≤ ((b i₀).radius : ℝ≥0∞) :=
    (add_le_add le_rfl hrInf_le).trans (hdk.trans hri)
  have hi₀_bound : ((b i₀).radius : ℝ≥0∞) ≤ (rInf : ℝ≥0∞) + (ε : ℝ≥0∞) := by
    exact_mod_cast hi₀.le
  rw [add_comm (rInf : ℝ≥0∞) (ε : ℝ≥0∞)] at hi₀_bound
  exact (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp (hsum.trans hi₀_bound)

/-- **Lemma 2.2**: Let `D : Set (FormalBall X)` be a
nonempty directed set of formal balls. If `x` is a Yoneda limit of the center net
`i ↦ i.1.center` and `r = ⨅ i : D, i.1.radius`, then `(x, r)` is a least upper bound of `D` in
`FormalBall X`. -/
theorem isLUB_formalBall_of_isYonedaLimit {D : Set (FormalBall X)}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D)
    {x : X} (hx : IsYonedaLimit (fun i : D ↦ i.1.center) x) :
    IsLUB D ⟨x, ⨅ i : D, i.1.radius⟩ := by
  have : Nonempty D := hne.to_subtype
  set r : ℝ≥0 := ⨅ i : D, i.1.radius
  refine ⟨?_, ?_⟩
  · rintro ⟨x₀, r₀⟩ hmem
    set i₀ : D := ⟨⟨x₀, r₀⟩, hmem⟩
    rw [FormalBall.le_iff]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hself := hx.qdist_eq x
    rw [qdist_self] at hself
    have hlt_inf : (⨅ k : D, ⨆ (l : D) (_ : k ≤ l), qdist l.1.center x) < (ε : ℝ≥0∞) := by
      rw [← hself]
      exact ENNReal.coe_pos.mpr hε
    obtain ⟨k, hk⟩ := exists_lt_of_iInf_lt_ennreal _ hlt_inf
    obtain ⟨n₀, hn₀D, hin₀, hkn₀⟩ := hdir i₀.1 i₀.2 k.1 k.2
    set n : D := ⟨n₀, hn₀D⟩
    have hn_bound : qdist n.1.center x ≤ (ε : ℝ≥0∞) :=
      (le_iSup₂ (f := fun l (_ : k ≤ l) ↦ qdist l.1.center x) n hkn₀).trans hk.le
    have hi₀n : qdist x₀ n.1.center + (n.1.radius : ℝ≥0∞) ≤ (r₀ : ℝ≥0∞) :=
      FormalBall.le_iff.mp hin₀
    have hr_le_n : (r : ℝ≥0∞) ≤ (n.1.radius : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr (ciInf_le (OrderBot.bddBelow _) n)
    calc
      qdist x₀ x + (r : ℝ≥0∞)
          ≤ (qdist x₀ n.1.center + qdist n.1.center x) + (r : ℝ≥0∞) :=
        add_le_add (qdist_triangle x₀ n.1.center x) le_rfl
      _ ≤ (qdist x₀ n.1.center + qdist n.1.center x) + (n.1.radius : ℝ≥0∞) :=
        add_le_add le_rfl hr_le_n
      _ = (qdist x₀ n.1.center + (n.1.radius : ℝ≥0∞)) + qdist n.1.center x := by
        ac_rfl
      _ ≤ (r₀ : ℝ≥0∞) + (ε : ℝ≥0∞) := add_le_add hi₀n hn_bound
  · rintro ⟨y, s⟩ hy
    rw [FormalBall.le_iff]
    have h_each : ∀ i : D, qdist x y + (s : ℝ≥0∞) ≤ (i.1.radius : ℝ≥0∞) := by
      intro i
      have hsup : (⨆ (j : D) (_ : i ≤ j), qdist j.1.center y) + (s : ℝ≥0∞) ≤
          (i.1.radius : ℝ≥0∞) := by
        rw [ENNReal.iSup_add]
        refine iSup_le fun j ↦ ?_
        by_cases hij : i ≤ j
        · rw [ciSup_pos hij]
          have hjy : qdist j.1.center y + (s : ℝ≥0∞) ≤ (j.1.radius : ℝ≥0∞) :=
            FormalBall.le_iff.mp (hy j.2)
          have hj_le_i : (j.1.radius : ℝ≥0∞) ≤ (i.1.radius : ℝ≥0∞) :=
            ENNReal.coe_le_coe.mpr (FormalBall.radius_anti hij)
          exact hjy.trans hj_le_i
        · rw [ciSup_neg hij, sSup_empty, bot_eq_zero, zero_add]
          exact ENNReal.coe_le_coe.mpr (FormalBall.radius_anti (hy i.2))
      have hinf_le : qdist x y ≤ ⨆ (j : D) (_ : i ≤ j), qdist j.1.center y := by
        rw [hx.qdist_eq y]
        exact iInf_le _ i
      exact (add_le_add hinf_le le_rfl).trans hsup
    have hle_inf : qdist x y + (s : ℝ≥0∞) ≤ ⨅ i : D, (i.1.radius : ℝ≥0∞) :=
      le_iInf h_each
    simpa [r, iInf_nnreal_coe_eq] using hle_inf

end DirectedFormalBall

/-! ### Standard Quasi-Metric Spaces (Definition 2.3, Lemma 2.4, Proposition 2.5, Theorem 2.6) -/

/-- **Definition 2.3**: A quasi-metric space `(X, d)` is *standard*
if whenever a nonempty directed set `D` of formal balls admits a least upper bound in
`FormalBall X`, the center net `i ↦ i.1.center` admits a Yoneda limit in `X`. -/
def IsStandard (X : Type u) [QuasiMetricSpace X] : Prop :=
  ∀ ⦃D : Set (FormalBall X)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
    (∃ b : FormalBall X, IsLUB D b) → ∃ x : X, IsYonedaLimit (fun i : D ↦ i.1.center) x

@[simp, grind =]
theorem isStandard_iff {X : Type u} [QuasiMetricSpace X] :
    IsStandard X ↔
      ∀ ⦃D : Set (FormalBall X)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
        (∃ b : FormalBall X, IsLUB D b) → ∃ x : X, IsYonedaLimit (fun i : D ↦ i.1.center) x :=
  Iff.rfl

/-- Componentwise join characterization for standard quasi-metric spaces (main.tex, line 154):
in a standard space `X`, `(b, r)` is a join of a nonempty directed set `D` of formal balls iff
`b` is a Yoneda limit of the center net and `r = ⨅ i : D, i.1.radius`. -/
theorem isLUB_formalBall_iff_of_isStandard {X : Type u} [QuasiMetricSpace X]
    (hstd : IsStandard X) {D : Set (FormalBall X)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) {b : X} {r : ℝ≥0} :
    IsLUB D ⟨b, r⟩ ↔
      IsYonedaLimit (fun i : D ↦ i.1.center) b ∧ r = ⨅ i : D, i.1.radius := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hstd hne hdir ⟨⟨b, r⟩, h⟩
    have hlub := isLUB_formalBall_of_isYonedaLimit hne hdir hx
    have heq := h.unique hlub
    have hcenter : b = x := congrArg FormalBall.center heq
    have hrad : r = ⨅ i : D, i.1.radius := congrArg FormalBall.radius heq
    subst hcenter
    exact ⟨hx, hrad⟩
  · rintro ⟨hx, rfl⟩
    exact isLUB_formalBall_of_isYonedaLimit hne hdir hx

/-- Radius shift map `(x, r) ↦ (x, t + r)` on `FormalBall X`, which is an order embedding. -/
def FormalBall.shift {X : Type u} [QuasiMetricSpace X] (t : ℝ≥0) :
    FormalBall X ↪o FormalBall X where
  toFun p := ⟨p.center, t + p.radius⟩
  inj' := fun _ _ h ↦ by
    rw [FormalBall.ext_iff] at h
    exact FormalBall.ext h.1 (add_left_cancel h.2)
  map_rel_iff' {p q} := by
    rw [FormalBall.le_iff, FormalBall.le_iff]
    change qdist p.center q.center + ((t + q.radius : ℝ≥0) : ℝ≥0∞) ≤
      ((t + p.radius : ℝ≥0) : ℝ≥0∞) ↔ _
    rw [ENNReal.coe_add, ENNReal.coe_add,
      add_comm (t : ℝ≥0∞) (q.radius : ℝ≥0∞), ← add_assoc,
      add_comm (t : ℝ≥0∞) (p.radius : ℝ≥0∞)]
    exact ENNReal.add_le_add_iff_right ENNReal.coe_ne_top

@[simp]
theorem FormalBall.shift_apply {X : Type u} [QuasiMetricSpace X] (t : ℝ≥0) (p : FormalBall X) :
    FormalBall.shift t p = ⟨p.center, t + p.radius⟩ := by rfl

/-- **Lemma 2.4**: Suppose `D` is a nonempty directed set of
`FormalBall X`. If `(i) ⨅ i : D, i.1.radius = 0`, `(ii) (b, 0)` is a join of `D`, and
`(iii)` for every `t : ℝ≥0` the shifted directed set `FormalBall.shift t '' D` has a join in
`FormalBall X`, then `b` is a Yoneda limit of the center net `i ↦ i.1.center`. -/
theorem isYonedaLimit_of_formalBall_shift {X : Type u} [QuasiMetricSpace X] {D : Set (FormalBall X)}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) {b : X}
    (hrInf : (⨅ i : D, i.1.radius) = 0)
    (hlub0 : IsLUB D ⟨b, 0⟩)
    (hshift : ∀ t : ℝ≥0, ∃ w : FormalBall X, IsLUB (FormalBall.shift t '' D) w) :
    IsYonedaLimit (fun i : D ↦ i.1.center) b := by
  have : Nonempty D := hne.to_subtype
  rw [isYonedaLimit_iff]
  intro y
  refine le_antisymm ?_ ?_
  · set tInf : ℝ≥0∞ := ⨅ i : D, ⨆ (j : D) (_ : i ≤ j), qdist j.1.center y
    by_cases ht : tInf = ⊤
    · simp [ht]
    · set t : ℝ≥0 := tInf.toNNReal
      have ht_eq : (t : ℝ≥0∞) = tInf := ENNReal.coe_toNNReal ht
      obtain ⟨⟨z, s⟩, hzs⟩ := hshift t
      have hbt_ub : ⟨b, t⟩ ∈ upperBounds (FormalBall.shift t '' D) := by
        rintro _ ⟨⟨x₀, r₀⟩, hx₀, rfl⟩
        rw [FormalBall.shift_apply, FormalBall.le_iff]
        have hx₀b : qdist x₀ b + (0 : ℝ≥0∞) ≤ (r₀ : ℝ≥0∞) :=
          FormalBall.le_iff.mp (hlub0.1 hx₀)
        simp only [add_zero] at hx₀b
        rw [ENNReal.coe_add, add_comm (t : ℝ≥0∞) (r₀ : ℝ≥0∞)]
        exact add_le_add hx₀b le_rfl
      have hzs_le_bt : FormalBall.mk z s ≤ ⟨b, t⟩ := hzs.2 hbt_ub
      have ht_le_s : t ≤ s := FormalBall.radius_anti hzs_le_bt
      have hs_le_t : s ≤ t := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (by rw [hrInf]; exact hε)
        have his : FormalBall.shift t i.1 ≤ ⟨z, s⟩ := hzs.1 ⟨i.1, i.2, rfl⟩
        have hs_le_ti : s ≤ t + i.1.radius := FormalBall.radius_anti his
        exact hs_le_ti.trans (add_le_add le_rfl hi.le)
      have hs_eq : s = t := le_antisymm hs_le_t ht_le_s
      subst hs_eq
      have hdzb : qdist z b = 0 := by
        have h := FormalBall.le_iff.mp hzs_le_bt
        have h0 : qdist z b + (t : ℝ≥0∞) ≤ 0 + (t : ℝ≥0∞) := by simpa using h
        exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp h0)
      have hz0_ub : ⟨z, 0⟩ ∈ upperBounds D := by
        intro p hp
        have hpz : FormalBall.shift t p ≤ ⟨z, t⟩ := hzs.1 ⟨p, hp, rfl⟩
        rw [FormalBall.shift_apply, FormalBall.le_iff, ENNReal.coe_add] at hpz
        rw [add_comm (t : ℝ≥0∞) (p.radius : ℝ≥0∞)] at hpz
        have h' := (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp hpz
        simpa [FormalBall.le_iff] using h'
      have hb_le_z : FormalBall.mk b 0 ≤ ⟨z, 0⟩ := hlub0.2 hz0_ub
      have hdbz : qdist b z = 0 := by
        simpa [FormalBall.le_iff] using hb_le_z
      have hbz_eq : b = z := eq_of_qdist_eq_zero hdbz hdzb
      have hy_ub : ⟨y, 0⟩ ∈ upperBounds (FormalBall.shift t '' D) := by
        rintro _ ⟨p, hp, rfl⟩
        rw [FormalBall.shift_apply, FormalBall.le_iff, ENNReal.coe_zero, add_zero, ENNReal.coe_add]
        set i : D := ⟨p, hp⟩
        have h_each : ∀ k : D, qdist p.center y ≤ (p.radius : ℝ≥0∞) +
            ⨆ (j : D) (_ : k ≤ j), qdist j.1.center y := by
          intro k
          obtain ⟨j₀, hj₀D, hij₀, hkj₀⟩ := hdir i.1 i.2 k.1 k.2
          set j : D := ⟨j₀, hj₀D⟩
          have hij : qdist p.center j.1.center + (j.1.radius : ℝ≥0∞) ≤ (p.radius : ℝ≥0∞) :=
            FormalBall.le_iff.mp hij₀
          have htri : qdist p.center y ≤ qdist p.center j.1.center + qdist j.1.center y :=
            qdist_triangle p.center j.1.center y
          have h1 : qdist p.center y ≤
              (qdist p.center j.1.center + (j.1.radius : ℝ≥0∞)) + qdist j.1.center y := by
            have hle : qdist p.center j.1.center ≤
                qdist p.center j.1.center + (j.1.radius : ℝ≥0∞) := le_self_add
            exact htri.trans (add_le_add hle le_rfl)
          have h2 : qdist p.center y ≤ (p.radius : ℝ≥0∞) + qdist j.1.center y :=
            h1.trans (add_le_add hij le_rfl)
          have hj_sup : qdist j.1.center y ≤ ⨆ (l : D) (_ : k ≤ l), qdist l.1.center y :=
            le_iSup₂ (f := fun l (_ : k ≤ l) ↦ qdist l.1.center y) j hkj₀
          exact h2.trans (add_le_add le_rfl hj_sup)
        have hinf_bound : qdist p.center y ≤
            ⨅ k : D, ((p.radius : ℝ≥0∞) + ⨆ (j : D) (_ : k ≤ j), qdist j.1.center y) :=
          le_iInf h_each
        rw [← ENNReal.add_iInf] at hinf_bound
        change qdist p.center y ≤ (p.radius : ℝ≥0∞) + tInf at hinf_bound
        rw [← ht_eq, add_comm (p.radius : ℝ≥0∞) (t : ℝ≥0∞)] at hinf_bound
        exact hinf_bound
      have hz_le_y : FormalBall.mk z t ≤ ⟨y, 0⟩ := hzs.2 hy_ub
      rw [FormalBall.le_iff, ENNReal.coe_zero, add_zero, ← hbz_eq] at hz_le_y
      exact hz_le_y.trans ht_eq.le
  · have h_each : ∀ i : D,
        (⨆ (j : D) (_ : i ≤ j), qdist j.1.center y) ≤ (i.1.radius : ℝ≥0∞) + qdist b y := by
      intro i
      refine iSup₂_le fun j hij ↦ ?_
      have hjb : qdist j.1.center b + (0 : ℝ≥0∞) ≤ (j.1.radius : ℝ≥0∞) :=
        FormalBall.le_iff.mp (hlub0.1 j.2)
      simp only [add_zero] at hjb
      have hj_le_i : (j.1.radius : ℝ≥0∞) ≤ (i.1.radius : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr (FormalBall.radius_anti hij)
      exact (qdist_triangle j.1.center b y).trans (add_le_add (hjb.trans hj_le_i) le_rfl)
    have hinf_bound :
        (⨅ i : D, ⨆ (j : D) (_ : i ≤ j), qdist j.1.center y) ≤
          ⨅ i : D, ((i.1.radius : ℝ≥0∞) + qdist b y) :=
      iInf_mono h_each
    rw [← ENNReal.iInf_add, ← iInf_nnreal_coe_eq, hrInf, ENNReal.coe_zero, zero_add] at hinf_bound
    exact hinf_bound

/-- Goubault-Larrecq–Ng characterization of standardness (Condition (2) of Proposition 2.5):
whenever a nonempty directed set `D` of formal balls has a join,
both `{(x_i, t + r_i)}` (for every `t : ℝ≥0`) and `{(x_i, r_i - ⨅ j, r_j)}` have joins. -/
def IsStandardGLN (X : Type u) [QuasiMetricSpace X] : Prop :=
  ∀ ⦃D : Set (FormalBall X)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
    (∃ b : FormalBall X, IsLUB D b) →
      (∀ t : ℝ≥0, ∃ w : FormalBall X, IsLUB (FormalBall.shift t '' D) w) ∧
        (∃ w : FormalBall X, IsLUB ((fun p : FormalBall X ↦
          ⟨p.center, p.radius - ⨅ i : D, i.1.radius⟩) '' D) w)

/-- **Proposition 2.5**: A quasi-metric space `X` is standard
(Definition 2.3) if and only if it satisfies the Goubault-Larrecq–Ng shift-and-retract join
condition `IsStandardGLN X`. -/
theorem isStandard_iff_gln {X : Type u} [QuasiMetricSpace X] :
    IsStandard X ↔ IsStandardGLN X := by
  constructor
  · intro hstd D hne hdir ⟨⟨b, r⟩, h⟩
    have : Nonempty D := hne.to_subtype
    obtain ⟨x, hx⟩ := hstd hne hdir ⟨⟨b, r⟩, h⟩
    have hlub := isLUB_formalBall_of_isYonedaLimit hne hdir hx
    have heq := h.unique hlub
    have hbx : b = x := congrArg FormalBall.center heq
    subst hbx
    constructor
    · intro t
      set Dt : Set (FormalBall X) := FormalBall.shift t '' D
      have hne_t : Dt.Nonempty := hne.image _
      have hdir_t : DirectedOn (· ≤ ·) Dt :=
        directedOn_image.mpr (hdir.mono fun p q hpq ↦ (FormalBall.shift t).monotone hpq)
      have hx_t : IsYonedaLimit (fun i : Dt ↦ i.1.center) b := by
        rw [isYonedaLimit_iff]
        intro y
        rw [hx.qdist_eq y]
        refine le_antisymm ?_ ?_
        · refine le_iInf fun i ↦ ?_
          obtain ⟨p, hpD, hpi⟩ := i.2
          refine (iInf_le _ (⟨p, hpD⟩ : D)).trans (iSup₂_le fun q hpq ↦ ?_)
          have hmem : FormalBall.shift t q.1 ∈ Dt := ⟨q.1, q.2, rfl⟩
          have hql : i ≤ (⟨FormalBall.shift t q.1, hmem⟩ : Dt) := by
            change i.1 ≤ FormalBall.shift t q.1
            rw [← hpi]
            exact (FormalBall.shift t).monotone hpq
          exact le_iSup₂ (f := fun l (_ : i ≤ l) ↦ qdist l.1.center y)
            (⟨FormalBall.shift t q.1, hmem⟩ : Dt) hql
        · refine le_iInf fun i ↦ ?_
          have hmem : FormalBall.shift t i.1 ∈ Dt := ⟨i.1, i.2, rfl⟩
          refine (iInf_le _ (⟨FormalBall.shift t i.1, hmem⟩ : Dt)).trans (iSup₂_le fun l hil ↦ ?_)
          obtain ⟨q, hqD, hql⟩ := l.2
          have hpq : i.1 ≤ q := (FormalBall.shift t).le_iff_le.mp (by rw [hql]; exact hil)
          have hqc : q.center = l.1.center := by rw [← hql]; rfl
          rw [← hqc]
          exact le_iSup₂ (f := fun j (_ : i ≤ j) ↦ qdist j.1.center y) ⟨q, hqD⟩ hpq
      exact ⟨_, isLUB_formalBall_of_isYonedaLimit hne_t hdir_t hx_t⟩
    · set s : ℝ≥0 := ⨅ i : D, i.1.radius
      let retract : FormalBall X → FormalBall X := fun p ↦ ⟨p.center, p.radius - s⟩
      set Dr : Set (FormalBall X) := retract '' D
      have hne_r : Dr.Nonempty := hne.image _
      have hmono_r : ∀ p ∈ D, ∀ q ∈ D, p ≤ q → retract p ≤ retract q := by
        intro p hp q hq hpq
        have hsp : s ≤ p.radius := ciInf_le (OrderBot.bddBelow _) (⟨p, hp⟩ : D)
        have hsq : s ≤ q.radius := ciInf_le (OrderBot.bddBelow _) (⟨q, hq⟩ : D)
        rw [FormalBall.le_iff] at hpq ⊢
        dsimp [retract]
        have hadd : qdist p.center q.center + ((q.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) ≤
            ((p.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) := by
          have hq' : ((q.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = (q.radius : ℝ≥0∞) := by
            exact_mod_cast tsub_add_cancel_of_le hsq
          have hp' : ((p.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = (p.radius : ℝ≥0∞) := by
            exact_mod_cast tsub_add_cancel_of_le hsp
          rw [add_assoc, hq', hp']
          exact hpq
        exact (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp hadd
      have hdir_r : DirectedOn (· ≤ ·) Dr := by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        obtain ⟨k, hkD, hpk, hqk⟩ := hdir p hp q hq
        exact ⟨retract k, ⟨k, hkD, rfl⟩, hmono_r p hp k hkD hpk, hmono_r q hq k hkD hqk⟩
      have hx_r : IsYonedaLimit (fun i : Dr ↦ i.1.center) b := by
        rw [isYonedaLimit_iff]
        intro y
        rw [hx.qdist_eq y]
        refine le_antisymm ?_ ?_
        · refine le_iInf fun i ↦ ?_
          obtain ⟨p, hpD, hpi⟩ := i.2
          refine (iInf_le _ (⟨p, hpD⟩ : D)).trans (iSup₂_le fun q hpq ↦ ?_)
          have hmem : retract q.1 ∈ Dr := ⟨q.1, q.2, rfl⟩
          have hql : i ≤ (⟨retract q.1, hmem⟩ : Dr) := by
            change i.1 ≤ retract q.1
            rw [← hpi]
            exact hmono_r p hpD q.1 q.2 hpq
          exact le_iSup₂ (f := fun l (_ : i ≤ l) ↦ qdist l.1.center y)
            (⟨retract q.1, hmem⟩ : Dr) hql
        · refine le_iInf fun i ↦ ?_
          have hmem : retract i.1 ∈ Dr := ⟨i.1, i.2, rfl⟩
          refine (iInf_le _ (⟨retract i.1, hmem⟩ : Dr)).trans (iSup₂_le fun l hil ↦ ?_)
          obtain ⟨q, hqD, hql⟩ := l.2
          have hsp : s ≤ i.1.radius := ciInf_le (OrderBot.bddBelow _) i
          have hsq : s ≤ q.radius := ciInf_le (OrderBot.bddBelow _) (⟨q, hqD⟩ : D)
          have hpq : i.1 ≤ q := by
            have hil' : retract i.1 ≤ retract q := by rw [hql]; exact hil
            rw [FormalBall.le_iff] at hil' ⊢
            dsimp [retract] at hil'
            have hadd := add_le_add hil' (le_refl (s : ℝ≥0∞))
            have hq' : ((q.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = (q.radius : ℝ≥0∞) := by
              exact_mod_cast tsub_add_cancel_of_le hsq
            have hp' : ((i.1.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = (i.1.radius : ℝ≥0∞) := by
              exact_mod_cast tsub_add_cancel_of_le hsp
            rw [add_assoc, hq', hp'] at hadd
            exact hadd
          have hqc : l.1.center = q.center := by rw [← hql]
          rw [hqc]
          exact le_iSup₂ (f := fun j (_ : i ≤ j) ↦ qdist j.1.center y) ⟨q, hqD⟩ hpq
      exact ⟨_, isLUB_formalBall_of_isYonedaLimit hne_r hdir_r hx_r⟩
  · intro hgln D hne hdir ⟨⟨x, r⟩, h⟩
    have : Nonempty D := hne.to_subtype
    set s : ℝ≥0 := ⨅ i : D, i.1.radius
    let retract : FormalBall X → FormalBall X := fun p ↦ ⟨p.center, p.radius - s⟩
    set Dr : Set (FormalBall X) := retract '' D
    have hne_r : Dr.Nonempty := hne.image _
    have hmono_r : ∀ p ∈ D, ∀ q ∈ D, p ≤ q → retract p ≤ retract q := by
      intro p hp q hq hpq
      have hsp : s ≤ p.radius := ciInf_le (OrderBot.bddBelow _) (⟨p, hp⟩ : D)
      have hsq : s ≤ q.radius := ciInf_le (OrderBot.bddBelow _) (⟨q, hq⟩ : D)
      rw [FormalBall.le_iff] at hpq ⊢
      dsimp [retract]
      have hadd : qdist p.center q.center + ((q.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) ≤
          ((p.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) := by
        have hq' : ((q.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = (q.radius : ℝ≥0∞) := by
          exact_mod_cast tsub_add_cancel_of_le hsq
        have hp' : ((p.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = (p.radius : ℝ≥0∞) := by
          exact_mod_cast tsub_add_cancel_of_le hsp
        rw [add_assoc, hq', hp']
        exact hpq
      exact (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp hadd
    have hdir_r : DirectedOn (· ≤ ·) Dr := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      obtain ⟨k, hkD, hpk, hqk⟩ := hdir p hp q hq
      exact ⟨retract k, ⟨k, hkD, rfl⟩, hmono_r p hp k hkD hpk, hmono_r q hq k hkD hqk⟩
    have hrInf_r : (⨅ i : Dr, i.1.radius) = 0 := by
      refine le_antisymm ?_ bot_le
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right s hε)
      have hmem : retract i.1 ∈ Dr := ⟨i.1, i.2, rfl⟩
      have hle : (⨅ k : Dr, k.1.radius) ≤ (retract i.1).radius :=
        ciInf_le (OrderBot.bddBelow _) (⟨retract i.1, hmem⟩ : Dr)
      refine hle.trans ?_
      dsimp [retract]
      exact tsub_le_iff_left.mpr (by simpa [add_comm] using hi.le)
    obtain ⟨_, ⟨⟨b, u⟩, hbu⟩⟩ := hgln hne hdir ⟨⟨x, r⟩, h⟩
    have hu0 : u = 0 := by
      refine le_antisymm ?_ bot_le
      rw [← hrInf_r]
      refine le_ciInf fun j ↦ ?_
      exact FormalBall.radius_anti (hbu.1 j.2)
    subst hu0
    have h_shifts_Dr : ∀ t : ℝ≥0, ∃ w : FormalBall X, IsLUB (FormalBall.shift t '' Dr) w := by
      intro t
      obtain ⟨w_all, _⟩ := hgln hne_r hdir_r ⟨⟨b, 0⟩, hbu⟩
      exact w_all t
    have hb_lim_r : IsYonedaLimit (fun i : Dr ↦ i.1.center) b :=
      isYonedaLimit_of_formalBall_shift hne_r hdir_r hrInf_r hbu h_shifts_Dr
    refine ⟨b, ?_⟩
    rw [isYonedaLimit_iff]
    intro y
    rw [hb_lim_r.qdist_eq y]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun i ↦ ?_
      have hmem : retract i.1 ∈ Dr := ⟨i.1, i.2, rfl⟩
      refine (iInf_le _ (⟨retract i.1, hmem⟩ : Dr)).trans (iSup₂_le fun l hil ↦ ?_)
      obtain ⟨q, hqD, hql⟩ := l.2
      have hsp : s ≤ i.1.radius := ciInf_le (OrderBot.bddBelow _) i
      have hsq : s ≤ q.radius := ciInf_le (OrderBot.bddBelow _) (⟨q, hqD⟩ : D)
      have hpq : i ≤ ⟨q, hqD⟩ := by
        change i.1 ≤ q
        have hil' : retract i.1 ≤ retract q := by rw [hql]; exact hil
        rw [FormalBall.le_iff] at hil' ⊢
        dsimp [retract] at hil'
        have hadd := add_le_add hil' (le_refl (s : ℝ≥0∞))
        have hq' : ((q.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = (q.radius : ℝ≥0∞) := by
          exact_mod_cast tsub_add_cancel_of_le hsq
        have hp' : ((i.1.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = (i.1.radius : ℝ≥0∞) := by
          exact_mod_cast tsub_add_cancel_of_le hsp
        rw [add_assoc, hq', hp'] at hadd
        exact hadd
      have hqc : l.1.center = q.center := by rw [← hql]
      rw [hqc]
      exact le_iSup₂ (f := fun j (_ : i ≤ j) ↦ qdist j.1.center y) ⟨q, hqD⟩ hpq
    · refine le_iInf fun i ↦ ?_
      obtain ⟨p, hpD, hpi⟩ := i.2
      refine (iInf_le _ (⟨p, hpD⟩ : D)).trans (iSup₂_le fun q hpq ↦ ?_)
      have hmem : retract q.1 ∈ Dr := ⟨q.1, q.2, rfl⟩
      have hql : i ≤ (⟨retract q.1, hmem⟩ : Dr) := by
        change i.1 ≤ retract q.1
        rw [← hpi]
        exact hmono_r p hpD q.1 q.2 hpq
      exact le_iSup₂ (f := fun l (_ : i ≤ l) ↦ qdist l.1.center y)
        (⟨retract q.1, hmem⟩ : Dr) hql

/-- Literal Goubault-Larrecq–Ng shift characterization of standardness (`main.tex`, lines 156 and
202): `(X, d)` is standard if and only if for every nonempty directed set `D` of formal balls and
every finite shift `s : ℝ≥0`, `D` has a join in `FormalBall X` iff `FormalBall.shift s '' D` has a
join in `FormalBall X`. -/
theorem isStandard_iff_shift_exists_isLUB {X : Type u} [QuasiMetricSpace X] :
    IsStandard X ↔
      ∀ ⦃D : Set (FormalBall X)⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ s : ℝ≥0,
        (∃ w : FormalBall X, IsLUB D w) ↔
          (∃ w : FormalBall X, IsLUB (FormalBall.shift s '' D) w) := by
  constructor
  · intro hstd D hne hdir s
    refine ⟨fun hD ↦ ((isStandard_iff_gln.mp hstd) hne hdir hD).1 s, fun hDs ↦ ?_⟩
    set Ds : Set (FormalBall X) := FormalBall.shift s '' D
    have hne_s : Ds.Nonempty := hne.image _
    have hdir_s : DirectedOn (· ≤ ·) Ds :=
      directedOn_image.mpr (hdir.mono fun _ _ h ↦ (FormalBall.shift s).monotone h)
    obtain ⟨b, hb⟩ := hstd hne_s hdir_s hDs
    have hb_D : IsYonedaLimit (fun i : D ↦ i.1.center) b := by
      rw [isYonedaLimit_iff]
      intro y
      rw [hb.qdist_eq y]
      refine le_antisymm ?_ ?_
      · refine le_iInf fun i ↦ ?_
        have hmem : FormalBall.shift s i.1 ∈ Ds := ⟨i.1, i.2, rfl⟩
        refine (iInf_le _ (⟨FormalBall.shift s i.1, hmem⟩ : Ds)).trans (iSup₂_le fun l hil ↦ ?_)
        obtain ⟨q, hqD, hql⟩ := l.2
        have hpq : i.1 ≤ q := (FormalBall.shift s).le_iff_le.mp (hql ▸ hil)
        have hqc : l.1.center = q.center := by rw [← hql]; rfl
        rw [hqc]
        exact le_iSup₂ (f := fun j (_ : i ≤ j) ↦ qdist j.1.center y) ⟨q, hqD⟩ hpq
      · refine le_iInf fun i ↦ ?_
        obtain ⟨p, hpD, hpi⟩ := i.2
        refine (iInf_le _ (⟨p, hpD⟩ : D)).trans (iSup₂_le fun q hpq ↦ ?_)
        have hmem : FormalBall.shift s q.1 ∈ Ds := ⟨q.1, q.2, rfl⟩
        have hql : i ≤ (⟨FormalBall.shift s q.1, hmem⟩ : Ds) := by
          change i.1 ≤ FormalBall.shift s q.1
          rw [← hpi]
          exact (FormalBall.shift s).monotone hpq
        exact le_iSup₂ (f := fun l (_ : i ≤ l) ↦ qdist l.1.center y)
          (⟨FormalBall.shift s q.1, hmem⟩ : Ds) hql
    exact ⟨_, isLUB_formalBall_of_isYonedaLimit hne hdir hb_D⟩
  · intro hshift
    rw [isStandard_iff_gln]
    intro D hne hdir hD
    refine ⟨fun t ↦ (hshift hne hdir t).mp hD, ?_⟩
    have : Nonempty D := hne.to_subtype
    set t : ℝ≥0 := ⨅ i : D, i.1.radius
    let retract : FormalBall X → FormalBall X := fun p ↦ ⟨p.center, p.radius - t⟩
    set Dr : Set (FormalBall X) := retract '' D
    have hne_r : Dr.Nonempty := hne.image _
    have hmono_r : ∀ p ∈ D, ∀ q ∈ D, p ≤ q → retract p ≤ retract q := by
      intro p hp q hq hpq
      have htp : t ≤ p.radius := ciInf_le (OrderBot.bddBelow _) (⟨p, hp⟩ : D)
      have htq : t ≤ q.radius := ciInf_le (OrderBot.bddBelow _) (⟨q, hq⟩ : D)
      rw [FormalBall.le_iff] at hpq ⊢
      dsimp [retract]
      have hq' : ((q.radius - t : ℝ≥0) : ℝ≥0∞) + (t : ℝ≥0∞) = (q.radius : ℝ≥0∞) := by
        exact_mod_cast tsub_add_cancel_of_le htq
      have hp' : ((p.radius - t : ℝ≥0) : ℝ≥0∞) + (t : ℝ≥0∞) = (p.radius : ℝ≥0∞) := by
        exact_mod_cast tsub_add_cancel_of_le htp
      have hadd : qdist p.center q.center + ((q.radius - t : ℝ≥0) : ℝ≥0∞) + (t : ℝ≥0∞) ≤
          ((p.radius - t : ℝ≥0) : ℝ≥0∞) + (t : ℝ≥0∞) := by
        rw [add_assoc, hq', hp']
        exact hpq
      exact (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp hadd
    have hdir_r : DirectedOn (· ≤ ·) Dr := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      obtain ⟨k, hkD, hpk, hqk⟩ := hdir p hp q hq
      exact ⟨retract k, ⟨k, hkD, rfl⟩, hmono_r p hp k hkD hpk, hmono_r q hq k hkD hqk⟩
    have hshift_Dr : FormalBall.shift t '' Dr = D := by
      ext p
      constructor
      · rintro ⟨_, ⟨q, hqD, rfl⟩, rfl⟩
        have htq : t ≤ q.radius := ciInf_le (OrderBot.bddBelow _) (⟨q, hqD⟩ : D)
        have heq : FormalBall.shift t (retract q) = q :=
          FormalBall.ext rfl (add_tsub_cancel_of_le htq)
        rwa [heq]
      · intro hpD
        have htp : t ≤ p.radius := ciInf_le (OrderBot.bddBelow _) (⟨p, hpD⟩ : D)
        exact ⟨retract p, ⟨p, hpD, rfl⟩, FormalBall.ext rfl (add_tsub_cancel_of_le htp)⟩
    exact (hshift hne_r hdir_r t).mpr (hshift_Dr ▸ hD)

/-- **Theorem 2.6(i)** (Goubault-Larrecq and Ng, main.tex line 205): every Yoneda complete
quasi-metric space is standard. -/
theorem IsYonedaComplete.isStandard {X : Type u} [QuasiMetricSpace X] (h : IsYonedaComplete X) :
    IsStandard X := by
  intro D hne hdir _
  have : IsDirectedIndex D := isDirectedIndex_of_directedOn hne hdir
  exact h.exists_limit (fun i : D ↦ i.1.center) (isForwardCauchy_of_directed_formalBall hne hdir)

/-- In a quasi-metric space `X` whose formal balls form a dcpo (`Order.IsDirectedComplete
(FormalBall X)`), EVERY forward Cauchy net `x : D → X` in ANY universe `D : Type v` admits a
Yoneda limit in `X` (used for Theorem 2.6(ii) and arbitrary-universe forward Cauchy nets). -/
theorem exists_isYonedaLimit_of_isDirectedComplete_formalBall {X : Type u} [QuasiMetricSpace X]
    {D : Type v} [Preorder D] (x : D → X) [Order.IsDirectedComplete (FormalBall X)]
    [IsDirectedIndex D] (hx : IsForwardCauchy x) :
    ∃ b : X, IsYonedaLimit x b := by
  set φ : X → ℝ≥0∞ := fun z ↦ ⨅ i : D, ⨆ (j : D) (_ : i ≤ j), qdist z (x j)
  set Bφ : Set (FormalBall X) := {p : FormalBall X | φ p.center < (p.radius : ℝ≥0∞)}
  have hfc : ∀ ε : ℝ≥0, 0 < ε →
      ∃ i₀ : D, ⨆ (j : D) (_ : i₀ ≤ j) (k : D) (_ : j ≤ k), qdist (x j) (x k) < (ε : ℝ≥0∞) := by
    intro ε hε
    have hlt : (⨅ i : D, ⨆ (j : D) (_ : i ≤ j) (k : D) (_ : j ≤ k), qdist (x j) (x k)) <
        (ε : ℝ≥0∞) := by
      rw [isForwardCauchy_iff] at hx
      rw [hx]
      exact ENNReal.coe_pos.mpr hε
    exact exists_lt_of_iInf_lt_ennreal _ hlt
  have h_small : ∀ ε : ℝ≥0, 0 < ε → ∃ i₀ : D,
      (∀ j : D, i₀ ≤ j → φ (x j) < (ε : ℝ≥0∞)) := by
    intro ε hε
    obtain ⟨i₀, hi₀⟩ := hfc ε hε
    refine ⟨i₀, fun j hij ↦ ?_⟩
    have hsup_lt : (⨆ (k : D) (_ : j ≤ k), qdist (x j) (x k)) < (ε : ℝ≥0∞) :=
      (le_iSup₂ (f := fun j' (_ : i₀ ≤ j') ↦
        ⨆ (k : D) (_ : j' ≤ k), qdist (x j') (x k)) j hij).trans_lt hi₀
    exact (iInf_le _ j).trans_lt hsup_lt
  have hne : Bφ.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := h_small 1 one_pos
    exact ⟨⟨x i₀, 1⟩, hi₀ i₀ le_rfl⟩
  have hdir_B : DirectedOn (· ≤ ·) Bφ := by
    rintro ⟨z₁, r₁⟩ hz₁ ⟨z₂, r₂⟩ hz₂
    obtain ⟨i₁, hi₁⟩ := exists_lt_of_iInf_lt_ennreal _ hz₁
    obtain ⟨i₂, hi₂⟩ := exists_lt_of_iInf_lt_ennreal _ hz₂
    set s₁ : ℝ≥0∞ := ⨆ (j : D) (_ : i₁ ≤ j), qdist z₁ (x j)
    set s₂ : ℝ≥0∞ := ⨆ (j : D) (_ : i₂ ≤ j), qdist z₂ (x j)
    have hs₁_lt : s₁ < (r₁ : ℝ≥0∞) := hi₁
    have hs₂_lt : s₂ < (r₂ : ℝ≥0∞) := hi₂
    have hs₁_ne : s₁ ≠ ⊤ := ne_top_of_lt (hs₁_lt.trans ENNReal.coe_lt_top)
    have hs₂_ne : s₂ ≠ ⊤ := ne_top_of_lt (hs₂_lt.trans ENNReal.coe_lt_top)
    set a₁ : ℝ≥0 := s₁.toNNReal
    set a₂ : ℝ≥0 := s₂.toNNReal
    have ha₁ : (a₁ : ℝ≥0∞) = s₁ := ENNReal.coe_toNNReal hs₁_ne
    have ha₂ : (a₂ : ℝ≥0∞) = s₂ := ENNReal.coe_toNNReal hs₂_ne
    have ha₁_lt : a₁ < r₁ := by
      rw [← ENNReal.coe_lt_coe, ha₁]
      exact hs₁_lt
    have ha₂_lt : a₂ < r₂ := by
      rw [← ENNReal.coe_lt_coe, ha₂]
      exact hs₂_lt
    set δ : ℝ≥0 := min (r₁ - a₁) (r₂ - a₂)
    have hδ_pos : 0 < δ := lt_min (tsub_pos_of_lt ha₁_lt) (tsub_pos_of_lt ha₂_lt)
    obtain ⟨i₀, hi₀⟩ := h_small δ hδ_pos
    obtain ⟨i₁₂, hi₁₂_1, hi₁₂_2⟩ := IsDirectedIndex.directed i₁ i₂
    obtain ⟨j, hj12, hj0⟩ := IsDirectedIndex.directed i₁₂ i₀
    refine ⟨⟨x j, δ⟩, hi₀ j hj0, ?_, ?_⟩
    · change FormalBall.mk z₁ r₁ ≤ ⟨x j, δ⟩
      rw [FormalBall.le_iff]
      have hq₁ : qdist z₁ (x j) ≤ (a₁ : ℝ≥0∞) := by
        rw [ha₁]
        exact le_iSup₂ (f := fun l (_ : i₁ ≤ l) ↦ qdist z₁ (x l)) j (hi₁₂_1.trans hj12)
      have hδ₁ : ((a₁ + δ : ℝ≥0) : ℝ≥0∞) ≤ (r₁ : ℝ≥0∞) := by
        refine ENNReal.coe_le_coe.mpr ?_
        calc
          a₁ + δ ≤ a₁ + (r₁ - a₁) := add_le_add le_rfl (min_le_left _ _)
          _ = r₁ := add_tsub_cancel_of_le ha₁_lt.le
      rw [ENNReal.coe_add] at hδ₁
      exact (add_le_add hq₁ le_rfl).trans hδ₁
    · change FormalBall.mk z₂ r₂ ≤ ⟨x j, δ⟩
      rw [FormalBall.le_iff]
      have hq₂ : qdist z₂ (x j) ≤ (a₂ : ℝ≥0∞) := by
        rw [ha₂]
        exact le_iSup₂ (f := fun l (_ : i₂ ≤ l) ↦ qdist z₂ (x l)) j (hi₁₂_2.trans hj12)
      have hδ₂ : ((a₂ + δ : ℝ≥0) : ℝ≥0∞) ≤ (r₂ : ℝ≥0∞) := by
        refine ENNReal.coe_le_coe.mpr ?_
        calc
          a₂ + δ ≤ a₂ + (r₂ - a₂) := add_le_add le_rfl (min_le_right _ _)
          _ = r₂ := add_tsub_cancel_of_le ha₂_lt.le
      rw [ENNReal.coe_add] at hδ₂
      exact (add_le_add hq₂ le_rfl).trans hδ₂
  have : Nonempty Bφ := hne.to_subtype
  have hrInf_B : (⨅ p : Bφ, p.1.radius) = 0 := by
    refine le_antisymm ?_ bot_le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨i₀, hi₀⟩ := h_small ε hε
    exact ciInf_le (OrderBot.bddBelow _) (⟨⟨x i₀, ε⟩, hi₀ i₀ le_rfl⟩ : Bφ)
  obtain ⟨⟨b, s⟩, hbs⟩ := Order.IsDirectedComplete.exists_isLUB hne hdir_B
  have hs0 : s = 0 := by
    refine le_antisymm ?_ bot_le
    rw [← hrInf_B]
    refine le_ciInf fun p ↦ FormalBall.radius_anti (hbs.1 p.2)
  subst hs0
  have h_shifts : ∀ t : ℝ≥0, ∃ w : FormalBall X, IsLUB (FormalBall.shift t '' Bφ) w := by
    intro t
    have hne_t : (FormalBall.shift t '' Bφ).Nonempty := hne.image _
    have hdir_t : DirectedOn (· ≤ ·) (FormalBall.shift t '' Bφ) :=
      directedOn_image.mpr (hdir_B.mono fun p q hpq ↦ (FormalBall.shift t).monotone hpq)
    exact Order.IsDirectedComplete.exists_isLUB hne_t hdir_t
  have hb_B : IsYonedaLimit (fun p : Bφ ↦ p.1.center) b :=
    isYonedaLimit_of_formalBall_shift hne hdir_B hrInf_B hbs h_shifts
  refine ⟨b, ?_⟩
  rw [isYonedaLimit_iff]
  intro y
  refine le_antisymm ?_ ?_
  · set M : ℝ≥0∞ := ⨅ i : D, ⨆ (j : D) (_ : i ≤ j), qdist (x j) y
    have h_elem : ∀ p : Bφ, qdist p.1.center y ≤ (p.1.radius : ℝ≥0∞) + M := by
      intro ⟨⟨z, r⟩, hz⟩
      have h_each : ∀ k : D, qdist z y ≤ (r : ℝ≥0∞) +
          ⨆ (j : D) (_ : k ≤ j), qdist (x j) y := by
        intro k
        obtain ⟨i₀, hi₀⟩ := exists_lt_of_iInf_lt_ennreal _ hz
        obtain ⟨j, hij, hkj⟩ := IsDirectedIndex.directed i₀ k
        have hzj : qdist z (x j) ≤ (r : ℝ≥0∞) :=
          (le_iSup₂ (f := fun l (_ : i₀ ≤ l) ↦ qdist z (x l)) j hij).trans hi₀.le
        have hjy : qdist (x j) y ≤ ⨆ (l : D) (_ : k ≤ l), qdist (x l) y :=
          le_iSup₂ (f := fun l (_ : k ≤ l) ↦ qdist (x l) y) j hkj
        exact (qdist_triangle z (x j) y).trans (add_le_add hzj hjy)
      have hinf := le_iInf h_each
      rwa [← ENNReal.add_iInf] at hinf
    rw [hb_B.qdist_eq y]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨p₀, hp₀⟩ := exists_lt_of_ciInf_lt (by rw [hrInf_B]; exact hε)
    refine (iInf_le _ p₀).trans ?_
    refine iSup₂_le fun q hpq ↦ ?_
    have hq_rad : (q.1.radius : ℝ≥0∞) ≤ (p₀.1.radius : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr (FormalBall.radius_anti hpq)
    have hp₀_le : (p₀.1.radius : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
      exact_mod_cast hp₀.le
    calc
      qdist q.1.center y ≤ (q.1.radius : ℝ≥0∞) + M := h_elem q
      _ ≤ (p₀.1.radius : ℝ≥0∞) + M := add_le_add hq_rad le_rfl
      _ ≤ (ε : ℝ≥0∞) + M := add_le_add hp₀_le le_rfl
      _ = M + (ε : ℝ≥0∞) := add_comm _ _
  · by_cases hby : qdist b y = ⊤
    · simp [hby]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt_B : (⨅ p : Bφ, ⨆ (q : Bφ) (_ : p ≤ q), qdist q.1.center y) <
          qdist b y + (ε : ℝ≥0∞) := by
        rw [← hb_B.qdist_eq y]
        exact ENNReal.lt_add_right hby (ENNReal.coe_pos.mpr hε).ne'
      obtain ⟨p₀, hp₀⟩ := exists_lt_of_iInf_lt_ennreal _ hlt_B
      obtain ⟨i₁, hi₁⟩ := exists_lt_of_iInf_lt_ennreal _ p₀.2
      set s₁ : ℝ≥0∞ := ⨆ (j : D) (_ : i₁ ≤ j), qdist p₀.1.center (x j)
      have hs₁_ne : s₁ ≠ ⊤ := ne_top_of_lt (hi₁.trans ENNReal.coe_lt_top)
      set a₁ : ℝ≥0 := s₁.toNNReal
      have ha₁ : (a₁ : ℝ≥0∞) = s₁ := ENNReal.coe_toNNReal hs₁_ne
      have ha₁_lt : a₁ < p₀.1.radius := by
        rw [← ENNReal.coe_lt_coe, ha₁]
        exact hi₁
      set δ : ℝ≥0 := p₀.1.radius - a₁
      have hδ_pos : 0 < δ := tsub_pos_of_lt ha₁_lt
      obtain ⟨i₀, hi₀⟩ := h_small δ hδ_pos
      obtain ⟨j₀, hj₀_1, hj₀_0⟩ := IsDirectedIndex.directed i₁ i₀
      refine (iInf_le _ j₀).trans (iSup₂_le fun j hj0j ↦ ?_)
      have hj_mem : FormalBall.mk (x j) δ ∈ Bφ := hi₀ j (hj₀_0.trans hj0j)
      have hp₀_le : p₀.1 ≤ ⟨x j, δ⟩ := by
        rw [FormalBall.le_iff]
        have hq : qdist p₀.1.center (x j) ≤ (a₁ : ℝ≥0∞) := by
          rw [ha₁]
          exact le_iSup₂ (f := fun l (_ : i₁ ≤ l) ↦ qdist p₀.1.center (x l)) j
            (hj₀_1.trans hj0j)
        have hadd : ((a₁ + δ : ℝ≥0) : ℝ≥0∞) = (p₀.1.radius : ℝ≥0∞) := by
          exact_mod_cast add_tsub_cancel_of_le ha₁_lt.le
        exact (add_le_add hq le_rfl).trans_eq (by rw [← ENNReal.coe_add, hadd])
      exact (le_iSup₂ (f := fun q (_ : p₀ ≤ q) ↦ qdist q.1.center y)
        ⟨⟨x j, δ⟩, hj_mem⟩ hp₀_le).trans hp₀.le

/-- **Theorem 2.6(ii)** (Kostanek and Waszkiewicz 2010, Theorem 7.1; main.tex line 206):
a quasi-metric space `(X, d)` is Yoneda complete if and only if its poset of formal balls
`(FormalBall X, ⊑)` is a dcpo (`Order.IsDirectedComplete (FormalBall X)`). -/
theorem isYonedaComplete_iff_isDirectedComplete_formalBall {X : Type u} [QuasiMetricSpace X] :
    IsYonedaComplete X ↔ Order.IsDirectedComplete (FormalBall X) := by
  constructor
  · intro hyc
    rw [Order.isDirectedComplete_iff]
    intro D hne hdir
    have : IsDirectedIndex D := isDirectedIndex_of_directedOn hne hdir
    obtain ⟨x, hx⟩ := hyc.exists_limit (fun i : D ↦ i.1.center)
      (isForwardCauchy_of_directed_formalBall hne hdir)
    exact ⟨_, isLUB_formalBall_of_isYonedaLimit hne hdir hx⟩
  · intro hdcpo
    rw [isYonedaComplete_iff]
    intro D _ _ x hx
    exact exists_isYonedaLimit_of_isDirectedComplete_formalBall x hx

/-! ### Non-Standard Quasi-Metric Witness (Converse of Lemma 2.2 Fails, `main.tex` line 150) -/

/-- Carrier `ℕ ∪ {∞}` (`Option ℕ`) equipped with `d(some m, some n) = 0` for `m ≤ n` (`⊤` else),
`d(some n, none) = 1`, `d(none, some n) = ⊤`, and `d(none, none) = 0`, witnessing that the
converse of Lemma 2.2 fails in general (`main.tex`, line 150) even when `FormalBall X` is a
local dcpo. -/
@[ext]
structure NonStandardQMet : Type where
  /-- Underlying element of `Option ℕ`. -/
  val : Option ℕ

/-- Directed distance on `Option ℕ` used for `NonStandardQMet`. -/
def nonStandardDist : Option ℕ → Option ℕ → ℝ≥0∞
  | some m, some n => if m ≤ n then 0 else ⊤
  | some _, none => 1
  | none, some _ => ⊤
  | none, none => 0

instance instQuasiMetricSpaceNonStandardQMet : QuasiMetricSpace NonStandardQMet where
  qdist x y := nonStandardDist x.val y.val
  qdist_self x := by
    rcases x with ⟨_ | n⟩ <;> simp [nonStandardDist]
  qdist_triangle x y z := by
    rcases x with ⟨_ | m⟩
    · rcases y with ⟨_ | k⟩
      · rcases z with ⟨_ | n⟩ <;> simp [nonStandardDist]
      · rcases z with ⟨_ | n⟩ <;> simp [nonStandardDist]
    · rcases y with ⟨_ | k⟩
      · rcases z with ⟨_ | n⟩ <;> simp [nonStandardDist]
      · rcases z with ⟨_ | n⟩
        · by_cases hmk : m ≤ k <;> simp [nonStandardDist, hmk]
        · by_cases hmk : m ≤ k <;> by_cases hkn : k ≤ n
          · simp [nonStandardDist, hmk, hkn, hmk.trans hkn]
          · simp [nonStandardDist, hkn]
          · simp [nonStandardDist, hmk]
          · simp [nonStandardDist, hmk]
  eq_of_qdist_eq_zero {x y} hxy hyx := by
    rcases x with ⟨_ | m⟩ <;> rcases y with ⟨_ | n⟩
    · rfl
    · simp [nonStandardDist] at hxy
    · simp [nonStandardDist] at hyx
    · have hmn : m ≤ n := by
        by_contra hnot
        simp [nonStandardDist, hnot] at hxy
      have hnm : n ≤ m := by
        by_contra hnot
        simp [nonStandardDist, hnot] at hyx
      exact NonStandardQMet.ext (congrArg some (le_antisymm hmn hnm))

instance instNontrivialNonStandardQMet : Nontrivial NonStandardQMet :=
  ⟨⟨⟨some 0⟩, ⟨none⟩, fun h ↦ by cases h⟩⟩

/-- The chain `{(some n, 1) | n : ℕ}` in `FormalBall NonStandardQMet`. -/
def nonStandardBallSet : Set (FormalBall NonStandardQMet) :=
  Set.range fun n : ℕ ↦ ⟨⟨some n⟩, 1⟩

theorem nonStandardBallSet_nonempty : nonStandardBallSet.Nonempty :=
  ⟨⟨⟨some 0⟩, 1⟩, 0, rfl⟩

theorem nonStandardBallSet_directedOn : DirectedOn (· ≤ ·) nonStandardBallSet := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  refine ⟨⟨⟨some (max m n)⟩, 1⟩, ⟨max m n, rfl⟩, ?_, ?_⟩
  · dsimp only
    rw [FormalBall.le_iff]
    change nonStandardDist (some m) (some (max m n)) + 1 ≤ 1
    simp [nonStandardDist]
  · dsimp only
    rw [FormalBall.le_iff]
    change nonStandardDist (some n) (some (max m n)) + 1 ≤ 1
    simp [nonStandardDist]

/-- `⟨⟨none⟩, 0⟩` is the least upper bound of `nonStandardBallSet`, even though every element of
`nonStandardBallSet` has radius `1`. -/
theorem isLUB_nonStandardBallSet : IsLUB nonStandardBallSet ⟨⟨none⟩, 0⟩ := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [FormalBall.le_iff]
    change nonStandardDist (some n) none + 0 ≤ 1
    simp [nonStandardDist]
  · rintro ⟨⟨z⟩, s⟩ hz
    rcases z with _ | k
    · have h0 := FormalBall.le_iff.mp (hz ⟨0, rfl⟩)
      change nonStandardDist (some 0) none + (s : ℝ≥0∞) ≤ 1 at h0
      simp only [nonStandardDist] at h0
      have hs0 : (s : ℝ≥0∞) = 0 :=
        nonpos_iff_eq_zero.mp
          ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using h0))
      rw [FormalBall.le_iff]
      change nonStandardDist none none + (s : ℝ≥0∞) ≤ 0
      simp [nonStandardDist, hs0]
    · exfalso
      have hk := FormalBall.le_iff.mp (hz ⟨k + 1, rfl⟩)
      change nonStandardDist (some (k + 1)) (some k) + (s : ℝ≥0∞) ≤ 1 at hk
      have hnot : ¬ k + 1 ≤ k := Nat.not_succ_le_self k
      simp [nonStandardDist, hnot] at hk

/-- The center net of `nonStandardBallSet` has no Yoneda limit in `NonStandardQMet` (`main.tex`,
line 150). -/
theorem not_exists_isYonedaLimit_nonStandardBallSet :
    ¬ ∃ b : NonStandardQMet, IsYonedaLimit (fun i : nonStandardBallSet ↦ i.1.center) b := by
  rintro ⟨⟨b⟩, hb⟩
  rcases b with _ | k
  · have hlim := hb.qdist_eq ⟨none⟩
    change nonStandardDist none none = _ at hlim
    simp only [nonStandardDist] at hlim
    have hge1 : (1 : ℝ≥0∞) ≤
        ⨅ i : nonStandardBallSet, ⨆ (j : nonStandardBallSet) (_ : i ≤ j),
          qdist j.1.center ⟨none⟩ := by
      refine le_iInf fun i ↦ ?_
      obtain ⟨n, hn⟩ := i.2
      refine le_trans ?_ (le_iSup₂ (f := fun j (_ : i ≤ j) ↦ qdist j.1.center ⟨none⟩) i le_rfl)
      have hic : i.1.center = ⟨some n⟩ := by rw [← hn]
      rw [hic]
      rfl
    rw [← hlim] at hge1
    exact absurd hge1 (by simp)
  · have hlim := hb.qdist_eq ⟨some k⟩
    change nonStandardDist (some k) (some k) = _ at hlim
    simp only [nonStandardDist, le_refl, ↓reduceIte] at hlim
    have htop : (⨅ i : nonStandardBallSet, ⨆ (j : nonStandardBallSet) (_ : i ≤ j),
        qdist j.1.center ⟨some k⟩) = ⊤ := by
      refine eq_top_iff.mpr (le_iInf fun i ↦ ?_)
      obtain ⟨m, hm⟩ := i.2
      let N := max m (k + 1)
      let jN : nonStandardBallSet := ⟨⟨⟨some N⟩, 1⟩, N, rfl⟩
      have hij : i ≤ jN := by
        change i.1 ≤ ⟨⟨some N⟩, 1⟩
        rw [← hm, FormalBall.le_iff]
        change nonStandardDist (some m) (some N) + 1 ≤ 1
        simp [nonStandardDist, N]
      have hq : qdist jN.1.center ⟨some k⟩ = ⊤ := by
        change nonStandardDist (some N) (some k) = ⊤
        have hnot : ¬ N ≤ k := by omega
        simp [nonStandardDist, hnot]
      exact hq ▸ le_iSup₂ (f := fun j (_ : i ≤ j) ↦ qdist (j.1.center) ⟨some k⟩) jN hij
    rw [htop] at hlim
    exact ENNReal.zero_ne_top hlim

/-- `NonStandardQMet` is not standard (`main.tex`, line 150: the converse of Lemma 2.2 fails in
general). -/
theorem not_isStandard_nonStandardQMet : ¬ IsStandard NonStandardQMet := by
  intro hstd
  exact not_exists_isYonedaLimit_nonStandardBallSet
    (hstd nonStandardBallSet_nonempty nonStandardBallSet_directedOn
      ⟨⟨⟨none⟩, 0⟩, isLUB_nonStandardBallSet⟩)

private lemma exists_max_center_of_bdd {D : Set (FormalBall NonStandardQMet)}
    (hne : D.Nonempty) (hno_none : ∀ r : ℝ≥0, (⟨⟨none⟩, r⟩ : FormalBall NonStandardQMet) ∉ D)
    (k : ℕ) (s : ℝ≥0) (hub : (⟨⟨some k⟩, s⟩ : FormalBall NonStandardQMet) ∈ upperBounds D) :
    ∃ (nMax : ℕ) (r₀ : ℝ≥0), (⟨⟨some nMax⟩, r₀⟩ : FormalBall NonStandardQMet) ∈ D ∧
      ∀ n r, (⟨⟨some n⟩, r⟩ : FormalBall NonStandardQMet) ∈ D → n ≤ nMax := by
  classical
  have hbound : ∀ n r, (⟨⟨some n⟩, r⟩ : FormalBall NonStandardQMet) ∈ D → n ≤ k := by
    intro n r hmem
    have hle := FormalBall.le_iff.mp (hub hmem)
    change nonStandardDist (some n) (some k) + (s : ℝ≥0∞) ≤ (r : ℝ≥0∞) at hle
    by_contra hnot
    simp only [nonStandardDist, hnot, ↓reduceIte, top_add] at hle
    exact (not_le_of_gt ENNReal.coe_lt_top) hle
  obtain ⟨⟨⟨x₀⟩, r_init⟩, hinit⟩ := hne
  rcases x₀ with _ | n₀
  · exact absurd hinit (hno_none r_init)
  · let P (m : ℕ) : Prop :=
      m ≤ k ∧ ∃ r : ℝ≥0, (⟨⟨some (k - m)⟩, r⟩ : FormalBall NonStandardQMet) ∈ D
    have hex : ∃ m : ℕ, P m := by
      refine ⟨k - n₀, Nat.sub_le k n₀, r_init, ?_⟩
      have hkn : k - (k - n₀) = n₀ := Nat.sub_sub_self (hbound n₀ r_init hinit)
      rwa [hkn]
    let m₀ := Nat.find hex
    obtain ⟨hm₀_le, r₀, hr₀⟩ := Nat.find_spec hex
    refine ⟨k - m₀, r₀, hr₀, fun n r hnr ↦ ?_⟩
    have hnk : n ≤ k := hbound n r hnr
    have hm₀_min : m₀ ≤ k - n := by
      by_contra hlt
      exact Nat.find_min hex (Nat.lt_of_not_ge hlt)
        ⟨Nat.sub_le k n, r, by rw [Nat.sub_sub_self hnk]; exact hnr⟩
    omega

/-- `FormalBall NonStandardQMet` is a local dcpo (`Order.IsLocalDirectedComplete`), demonstrating
that `IsLocalDirectedComplete (FormalBall X)` does not imply `IsStandard X`. -/
theorem isLocalDirectedComplete_formalBall_nonStandardQMet :
    Order.IsLocalDirectedComplete (FormalBall NonStandardQMet) := by
  rw [Order.isLocalDirectedComplete_iff]
  intro D hne hdir hbdd
  have : Nonempty D := hne.to_subtype
  set rInf : ℝ≥0 := ⨅ i : D, i.1.radius
  by_cases hnone : ∃ r₀ : ℝ≥0, (⟨⟨none⟩, r₀⟩ : FormalBall NonStandardQMet) ∈ D
  · obtain ⟨r₀, hr₀⟩ := hnone
    refine ⟨⟨⟨none⟩, rInf⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨⟨⟨qval⟩, qr⟩, hqD, hpq, hnone_q⟩ := hdir p hp ⟨⟨none⟩, r₀⟩ hr₀
      rcases qval with _ | m
      · have hq_le : (⟨⟨none⟩, qr⟩ : FormalBall NonStandardQMet) ≤ ⟨⟨none⟩, rInf⟩ := by
          rw [FormalBall.le_iff]
          change nonStandardDist none none + (rInf : ℝ≥0∞) ≤ (qr : ℝ≥0∞)
          simp only [nonStandardDist, zero_add, ENNReal.coe_le_coe]
          exact ciInf_le (OrderBot.bddBelow _) (⟨⟨⟨none⟩, qr⟩, hqD⟩ : D)
        exact hpq.trans hq_le
      · exfalso
        have hle := FormalBall.le_iff.mp hnone_q
        change nonStandardDist none (some m) + (qr : ℝ≥0∞) ≤ (r₀ : ℝ≥0∞) at hle
        simp only [nonStandardDist, top_add] at hle
        exact (not_le_of_gt ENNReal.coe_lt_top) hle
    · rintro ⟨⟨y⟩, u⟩ hy
      rcases y with _ | m
      · have hu_le : u ≤ rInf :=
          le_ciInf fun i ↦ FormalBall.radius_anti (hy i.2)
        rw [FormalBall.le_iff]
        change nonStandardDist none none + (u : ℝ≥0∞) ≤ (rInf : ℝ≥0∞)
        simpa [nonStandardDist] using hu_le
      · exfalso
        have hle := FormalBall.le_iff.mp (hy hr₀)
        change nonStandardDist none (some m) + (u : ℝ≥0∞) ≤ (r₀ : ℝ≥0∞) at hle
        simp only [nonStandardDist, top_add] at hle
        exact (not_le_of_gt ENNReal.coe_lt_top) hle
  · have hno_none : ∀ r : ℝ≥0, (⟨⟨none⟩, r⟩ : FormalBall NonStandardQMet) ∉ D :=
      fun r hr ↦ hnone ⟨r, hr⟩
    have hcenter_some : ∀ p ∈ D, ∃ n : ℕ, p.center = ⟨some n⟩ := by
      rintro ⟨⟨_ | n⟩, r⟩ hp
      · exact absurd hp (hno_none r)
      · exact ⟨n, rfl⟩
    by_cases hsome_ub :
        ∃ (k : ℕ) (s : ℝ≥0), (⟨⟨some k⟩, s⟩ : FormalBall NonStandardQMet) ∈ upperBounds D
    · obtain ⟨k, s, hub⟩ := hsome_ub
      obtain ⟨nMax, r₀, hr₀, hmax⟩ := exists_max_center_of_bdd hne hno_none k s hub
      refine ⟨⟨⟨some nMax⟩, rInf⟩, ?_, ?_⟩
      · intro p hp
        obtain ⟨q, hqD, hpq, hmax_q⟩ := hdir p hp ⟨⟨some nMax⟩, r₀⟩ hr₀
        obtain ⟨m, hm⟩ := hcenter_some q hqD
        have hq_eq : q = ⟨⟨some m⟩, q.radius⟩ := FormalBall.ext hm rfl
        have hm_le : m ≤ nMax := hmax m q.radius (hq_eq ▸ hqD)
        have hnMax_le : nMax ≤ m := by
          have hle := FormalBall.le_iff.mp hmax_q
          rw [hm] at hle
          change nonStandardDist (some nMax) (some m) + (q.radius : ℝ≥0∞) ≤ (r₀ : ℝ≥0∞) at hle
          by_contra hnot
          simp only [nonStandardDist, hnot, ↓reduceIte, top_add] at hle
          exact (not_le_of_gt ENNReal.coe_lt_top) hle
        have hm_eq : m = nMax := le_antisymm hm_le hnMax_le
        subst hm_eq
        have hq_rInf : q ≤ ⟨⟨some m⟩, rInf⟩ := by
          rw [FormalBall.le_iff, hm]
          change nonStandardDist (some m) (some m) + (rInf : ℝ≥0∞) ≤ (q.radius : ℝ≥0∞)
          simp only [nonStandardDist, le_refl, ↓reduceIte, zero_add, ENNReal.coe_le_coe]
          exact ciInf_le (OrderBot.bddBelow _) (⟨q, hqD⟩ : D)
        exact hpq.trans hq_rInf
      · rintro ⟨⟨y⟩, u⟩ hy
        rcases y with _ | l
        · have h1_le : ∀ i : D, 1 + u ≤ i.1.radius := by
            intro i
            obtain ⟨m, hm⟩ := hcenter_some i.1 i.2
            have hle := FormalBall.le_iff.mp (hy i.2)
            rw [hm] at hle
            change nonStandardDist (some m) none + (u : ℝ≥0∞) ≤ (i.1.radius : ℝ≥0∞) at hle
            simp only [nonStandardDist] at hle
            exact_mod_cast hle
          have h1_rInf : 1 + u ≤ rInf := le_ciInf h1_le
          rw [FormalBall.le_iff]
          change nonStandardDist (some nMax) none + (u : ℝ≥0∞) ≤ (rInf : ℝ≥0∞)
          simp only [nonStandardDist]
          exact_mod_cast h1_rInf
        · have hnMax_l : nMax ≤ l := by
            have hle := FormalBall.le_iff.mp (hy hr₀)
            change nonStandardDist (some nMax) (some l) + (u : ℝ≥0∞) ≤ (r₀ : ℝ≥0∞) at hle
            by_contra hnot
            simp only [nonStandardDist, hnot, ↓reduceIte, top_add] at hle
            exact (not_le_of_gt ENNReal.coe_lt_top) hle
          have hu_rInf : u ≤ rInf := le_ciInf fun i ↦ FormalBall.radius_anti (hy i.2)
          rw [FormalBall.le_iff]
          change nonStandardDist (some nMax) (some l) + (u : ℝ≥0∞) ≤ (rInf : ℝ≥0∞)
          simpa [nonStandardDist, hnMax_l] using hu_rInf
    · obtain ⟨⟨⟨y₀⟩, u₀⟩, hy₀⟩ := hbdd
      rcases y₀ with _ | k
      · have h1_rInf : (1 : ℝ≥0) ≤ rInf := by
          refine le_ciInf fun i ↦ ?_
          obtain ⟨m, hm⟩ := hcenter_some i.1 i.2
          have hle := FormalBall.le_iff.mp (hy₀ i.2)
          rw [hm] at hle
          change nonStandardDist (some m) none + (u₀ : ℝ≥0∞) ≤ (i.1.radius : ℝ≥0∞) at hle
          simp only [nonStandardDist] at hle
          have h1 : (1 : ℝ≥0∞) ≤ (i.1.radius : ℝ≥0∞) := le_self_add.trans hle
          exact_mod_cast h1
        refine ⟨⟨⟨none⟩, rInf - 1⟩, ?_, ?_⟩
        · intro p hp
          obtain ⟨m, hm⟩ := hcenter_some p hp
          have hr_le : rInf ≤ p.radius := ciInf_le (OrderBot.bddBelow _) (⟨p, hp⟩ : D)
          rw [FormalBall.le_iff, hm]
          change nonStandardDist (some m) none + ((rInf - 1 : ℝ≥0) : ℝ≥0∞) ≤ (p.radius : ℝ≥0∞)
          simp only [nonStandardDist]
          have hadd : (1 : ℝ≥0) + (rInf - 1) = rInf := add_tsub_cancel_of_le h1_rInf
          exact_mod_cast hadd.le.trans hr_le
        · rintro ⟨⟨y⟩, u⟩ hy
          rcases y with _ | l
          · have h1u_rInf : 1 + u ≤ rInf := by
              refine le_ciInf fun i ↦ ?_
              obtain ⟨m, hm⟩ := hcenter_some i.1 i.2
              have hle := FormalBall.le_iff.mp (hy i.2)
              rw [hm] at hle
              change nonStandardDist (some m) none + (u : ℝ≥0∞) ≤ (i.1.radius : ℝ≥0∞) at hle
              simp only [nonStandardDist] at hle
              exact_mod_cast hle
            have hu_sub : u ≤ rInf - 1 := le_tsub_of_add_le_left h1u_rInf
            rw [FormalBall.le_iff]
            change nonStandardDist none none + (u : ℝ≥0∞) ≤ ((rInf - 1 : ℝ≥0) : ℝ≥0∞)
            simp only [nonStandardDist, zero_add]
            exact_mod_cast hu_sub
          · exact absurd ⟨l, u, hy⟩ hsome_ub
      · exact absurd ⟨k, u₀, hy₀⟩ hsome_ub

/-- Non-vacuity and independence witness: `NonStandardQMet` is nontrivial, its formal-ball poset
is a local dcpo, yet `NonStandardQMet` is not standard. -/
theorem nonvacuity_nonStandard_localDcpo :
    Nontrivial NonStandardQMet ∧
      Order.IsLocalDirectedComplete (FormalBall NonStandardQMet) ∧
      ¬ IsStandard NonStandardQMet :=
  ⟨inferInstance, isLocalDirectedComplete_formalBall_nonStandardQMet,
    not_isStandard_nonStandardQMet⟩

end Papers.arxiv_2410_04674
