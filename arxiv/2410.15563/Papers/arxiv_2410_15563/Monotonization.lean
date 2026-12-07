module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Variants of Solovay
   reducibility", arXiv:2410.15563, https://arxiv.org/abs/2410.15563v3. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15563.PiecewiseLinear
public import Papers.arxiv_2410_15563.QTranslation
public import Papers.arxiv_2410_15563.RDefs
public import Papers.arxiv_2410_15563.Type2Helpers

import PaperLib.Computability.ComputableAnalysis.CauchyReal
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Monotonization of Real Translation Functions and Property (A)

This module formalizes `\label{real-monotonization}` and
`\label{eq:real-reducibility-is-monotonizable}` from Section 1.4 of Ivan Titov's preprint
*Variants of Solovay reducibility* (`arXiv:2410.15563v3`) under standard Lean axioms:

- **Running supremum and order/Lipschitz properties**: `monotonizeR` (clamped at $0$ for $x < 0$
  so that $\tilde{f}(x) = f(0)$ for $x \le 0$ and $\tilde{f}(x) = \max \{f(y) : y \in [0, x]\}$
  for $x \ge 0$), `monotonizeR_monotone`, and global Lipschitz preservation
  `monotonizeR_lipschitzWith`.
- **Type-2 computability, Property (A), and boundary behavior**: `Type2MonotonizationPropertyA`,
  `exists_code_monotonizeR_propertyA`, unconditional `monotonizeR_isRTranslationFun` and
  `monotonizeR_lipschitz` for $0 < \beta$, `counterexample_monotonizeR_at_zero`, and
  `realSolovayReducible_iff_monotone`.

## Main declarations

- `monotonizeR`, `monotonizeR_def`, `monotonizeR_apply`, `monotonizeR_of_nonneg`,
  `monotonizeR_of_nonpos`, `monotonizeR_monotone`, `monotonizeR_lipschitzWith`,
  `Type2MonotonizationPropertyA`, `exists_code_monotonizeR_propertyA`,
  `monotonizeR_isRTranslationFun`, `monotonizeR_lipschitz`, `counterexample_monotonizeR_at_zero`,
  `realSolovayReducible_iff_monotone` (in `namespace Papers.arxiv_2410_15563`).

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v3`, Section 1.4):
  `\label{real-monotonization}` and `\label{eq:real-reducibility-is-monotonizable}`.

## Formalization Notes

- `\label{real-monotonization}` (`Artikel.tex`, line 380) requires $0 < \beta$: when $\beta = 0$,
  $[0, 0) = \emptyset$ allows $f(x) = 1$ for $x < 0$ and $f(0) = 0$ to be an
  $\mathbb{R}$-translation function from $0$ to $1$, whereas $\tilde{f}(x) = f(0) = 0$ for
  $x \le 0$ has left limit $0 \ne 1$ at $0$ (`counterexample_monotonizeR_at_zero`).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2410_15563

open TauCeti.Oracle.Single Computability

/-! ### Private oracle-compiler and Type-2 evaluation helpers -/

section MonotonizationHelpers

private lemma ioo_mem_nhdsWithin_Iio' {a b : ℝ} (h : a < b) :
    Set.Ioo a b ∈ nhdsWithin b (Set.Iio b) := by
  rw [show Set.Ioo a b = Set.Iio b ∩ Set.Ioi a by ext x; exact and_comm]
  exact inter_mem_nhdsWithin (Set.Iio b) (Ioi_mem_nhds h)

private lemma two_zpow_neg_eq_double' (k : ℤ) : (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-(k + 1)) := by
  rw [show -k = -(k + 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]; ring

private lemma computable_ratMax : Computable₂ (Max.max : ℚ → ℚ → ℚ) := by
  refine Computable₂.mk <| (Computable.cond
    (computable_ratLe_bool.comp Computable.fst Computable.snd)
    Computable.snd Computable.fst).of_eq fun p ↦ ?_
  by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

end MonotonizationHelpers

/-! ### Monotonization of $\mathbb{R}$-translation functions and Property (A) -/

section Monotonization

/-- Running supremum $\tilde{f}(x) = \sup \{ f(y) : y \in [0, \max(0, x)] \}$ of a real function
$f$, coinciding with $\sup \{ f(y) : y \in [0, x] \}$ for $x \ge 0$ and extending continuously
by $f(0)$ for $x \le 0$. -/
noncomputable def monotonizeR (f : ℝ → ℝ) (x : ℝ) : ℝ := sSup (f '' Set.Icc 0 (Max.max 0 x))

/-- Definitional equality for `monotonizeR`. -/
theorem monotonizeR_def (f : ℝ → ℝ) (x : ℝ) :
    monotonizeR f x = sSup (f '' Set.Icc 0 (Max.max 0 x)) := rfl

/-- Unfolding equation for `monotonizeR`. -/
@[simp, grind =]
theorem monotonizeR_apply (f : ℝ → ℝ) (x : ℝ) :
    monotonizeR f x = sSup (f '' Set.Icc 0 (Max.max 0 x)) := rfl

/-- For $x \ge 0$, `monotonizeR f x` equals $\sup \{ f(y) : y \in [0, x] \}$. -/
theorem monotonizeR_of_nonneg {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    monotonizeR f x = sSup (f '' Set.Icc 0 x) := by
  rw [monotonizeR_apply, max_eq_right hx]

/-- For $x \le 0$, `monotonizeR f x` equals $f(0)$. -/
theorem monotonizeR_of_nonpos {f : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    monotonizeR f x = f 0 := by
  rw [monotonizeR_apply, max_eq_left hx, Set.Icc_self, Set.image_singleton, csSup_singleton]

private lemma monotonizeR_exists_max {f : ℝ → ℝ} {β : ℝ} (hf : ContinuousOn f (Set.Ico 0 β))
    {x : ℝ} (hx : x ∈ Set.Ico 0 β) :
    ∃ y ∈ Set.Icc 0 x, monotonizeR f x = f y ∧ ∀ z ∈ Set.Icc 0 x, f z ≤ f y := by
  have hsub : Set.Icc 0 x ⊆ Set.Ico 0 β := fun z hz ↦ ⟨hz.1, hz.2.trans_lt hx.2⟩
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hx.1) (hf.mono hsub)
  have hle : ∀ z ∈ Set.Icc 0 x, f z ≤ f y := fun z hz ↦ hmax hz
  have hsup : monotonizeR f x = f y := by
    rw [monotonizeR_of_nonneg hx.1]
    refine le_antisymm (csSup_le (Set.image_nonempty.mpr (Set.nonempty_Icc.mpr hx.1)) ?_)
      (le_csSup ⟨f y, fun _ ⟨z, hz, heq⟩ ↦ heq ▸ hle z hz⟩ ⟨y, hy, rfl⟩)
    rintro _ ⟨z, hz, heq⟩; exact heq ▸ hle z hz
  exact ⟨y, hy, hsup, hle⟩

/-- `monotonizeR f` is monotone nondecreasing on `[0, β)` whenever `f` is continuous on
`[0, β)`. -/
theorem monotonizeR_monotone {f : ℝ → ℝ} {β : ℝ} (hf : ContinuousOn f (Set.Ico 0 β)) :
    MonotoneOn (monotonizeR f) (Set.Ico 0 β) := by
  intro x hx y hy hxy
  obtain ⟨zx, hzx, hsupx, _⟩ := monotonizeR_exists_max hf hx
  obtain ⟨zy, hzy, hsupy, hmaxy⟩ := monotonizeR_exists_max hf hy
  rw [hsupx, hsupy]
  exact hmaxy zx (Set.Icc_subset_Icc_right hxy hzx)

private lemma monotonizeR_isRTranslationFun_of_computableOn {f : ℝ → ℝ} {β α : ℝ} (hβ : 0 < β)
    (hf : IsRTranslationFun f β α)
    (hcomp : IsType2ComputableOn (monotonizeR f) (Set.Ico 0 β)) :
    IsRTranslationFun (monotonizeR f) β α := by
  refine isRTranslationFun_iff.mpr ⟨hcomp, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy, hsup, _⟩ := monotonizeR_exists_max hf.computableOn.continuousOn hx
    rw [hsup]
    exact hf.mapsTo ⟨hy.1, hy.2.trans_lt hx.2⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    have htend := Metric.tendsto_nhds.mp hf.tendsto ε hε
    refine Filter.Eventually.mono (htend.and (ioo_mem_nhdsWithin_Iio' hβ)) ?_
    rintro x ⟨hdist, hlo, hhi⟩
    have hx : x ∈ Set.Ico 0 β := ⟨hlo.le, hhi⟩
    obtain ⟨y, hy, hsup, hmax⟩ := monotonizeR_exists_max hf.computableOn.continuousOn hx
    have hfx_le : f x ≤ monotonizeR f x := hsup ▸ hmax x ⟨hlo.le, le_rfl⟩
    have hlt_α : monotonizeR f x < α :=
      hsup ▸ (hf.mapsTo ⟨hy.1, hy.2.trans_lt hhi⟩).2
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    exact ⟨by linarith, by linarith⟩

/-- If $f : \mathbb{R} \to \mathbb{R}$ is $K$-Lipschitz on $\mathbb{R}$, then `monotonizeR f` is
also $K$-Lipschitz on $\mathbb{R}$. -/
theorem monotonizeR_lipschitzWith {f : ℝ → ℝ} {K : NNReal}
    (hlip : LipschitzWith K f) :
    LipschitzWith K (monotonizeR f) := by
  have hmax_att : ∀ u : ℝ, ∃ z ∈ Set.Icc 0 (Max.max 0 u),
      monotonizeR f u = f z ∧ ∀ w ∈ Set.Icc 0 (Max.max 0 u), f w ≤ f z := fun u ↦ by
    have h0 : 0 ≤ Max.max 0 u := le_max_left 0 u
    obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h0)
      hlip.continuous.continuousOn
    have hle : ∀ w ∈ Set.Icc 0 (Max.max 0 u), f w ≤ f z := fun w hw ↦ hmax hw
    refine ⟨z, hz, le_antisymm ?_ ?_, hle⟩
    · refine csSup_le (Set.image_nonempty.mpr (Set.nonempty_Icc.mpr h0)) ?_
      rintro _ ⟨w, hw, rfl⟩; exact hle w hw
    · exact le_csSup ⟨f z, fun _ ⟨w, hw, heq⟩ ↦ heq ▸ hle w hw⟩ ⟨z, hz, rfl⟩
  have hstep : ∀ ⦃x y : ℝ⦄, x ≤ y →
      0 ≤ monotonizeR f y - monotonizeR f x ∧
        monotonizeR f y - monotonizeR f x ≤ (K : ℝ) * (y - x) := by
    intro x y hxy
    obtain ⟨zx, hzx, hsupx, hmaxx⟩ := hmax_att x
    obtain ⟨zy, hzy, hsupy, hmaxy⟩ := hmax_att y
    have hX_le_Y : Max.max 0 x ≤ Max.max 0 y := max_le_max_left 0 hxy
    have hmono_xy : monotonizeR f x ≤ monotonizeR f y := by
      rw [hsupx, hsupy]; exact hmaxy zx ⟨hzx.1, hzx.2.trans hX_le_Y⟩
    refine ⟨sub_nonneg.mpr hmono_xy, ?_⟩
    rcases le_or_gt zy (Max.max 0 x) with hzyX | hXzy
    · have hle : monotonizeR f y ≤ monotonizeR f x := by
        rw [hsupy, hsupx]; exact hmaxx zy ⟨hzy.1, hzyX⟩
      exact (sub_nonpos.mpr hle).trans (mul_nonneg K.coe_nonneg (sub_nonneg.mpr hxy))
    · have hfX_le : f (Max.max 0 x) ≤ monotonizeR f x := by
        rw [hsupx]; exact hmaxx (Max.max 0 x) ⟨le_max_left 0 x, le_rfl⟩
      have hy_pos : 0 < y := by
        have hpos : 0 < Max.max 0 y := (le_max_left 0 x).trans_lt (hXzy.trans_le hzy.2)
        by_contra hy0; rw [max_eq_left (le_of_not_gt hy0)] at hpos; exact lt_irrefl 0 hpos
      have hY_eq : Max.max 0 y = y := max_eq_right hy_pos.le
      have hdist := (lipschitzWith_iff_dist_le_mul.mp hlip) zy (Max.max 0 x)
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hXzy)] at hdist
      have h1 : f zy - f (Max.max 0 x) ≤ (K : ℝ) * (zy - Max.max 0 x) :=
        (le_abs_self _).trans hdist
      have h2 : (K : ℝ) * (zy - Max.max 0 x) ≤ (K : ℝ) * (y - x) :=
        mul_le_mul_of_nonneg_left (by linarith [hzy.2, le_max_right 0 x]) K.coe_nonneg
      linarith [hsupy]
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · obtain ⟨h0, hle⟩ := hstep hxy
    rw [abs_sub_comm (monotonizeR f x) (monotonizeR f y), abs_sub_comm x y,
      abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle
  · obtain ⟨h0, hle⟩ := hstep hyx
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle

private def checkChainItem (M₀ : Code) (tolIdx : ℕ) (U cur : ℚ) (item : ℕ) : Option (ℚ × ℚ) :=
  let a := decodeRatStd item.unpair.1.unpair.1
  let b := decodeRatStd item.unpair.1.unpair.2
  let w := decRatList item.unpair.2.unpair.1
  let y := decodeRatStd item.unpair.2.unpair.2
  let c := w.getD (w.length - 1) 0
  bif decide (0 ≤ a) && decide (a ≤ cur) && decide (a ≤ b) && decide (b ≤ U) &&
      decide (0 < w.length) && isEffPrefixBool w &&
      decide (c - (2 : ℚ) ^ (-(w.length : ℤ)) ≤ a) &&
      decide (b ≤ c + (2 : ℚ) ^ (-(w.length : ℤ))) then
    Option.rec (none : Option (ℚ × ℚ)) (fun qs ↦
      bif isEffPrefixBool qs && checkCanonicalRatPrefix M₀ w (tolIdx + 7) &&
          decide (qs.getD (tolIdx + 6) 0 ≤ y) && decide (y ≤ qs.getD (tolIdx + 6) 0) then
        some (max cur b, y)
      else none) (evalPrefixQ M₀ w (tolIdx + 6))
  else none

private def encodeChainItem (a b : ℚ) (w : List ℚ) (y : ℚ) : ℕ :=
  Nat.pair (Nat.pair (Encodable.encode a) (Encodable.encode b))
    (Nat.pair (encRatList w) (Encodable.encode y))

private lemma computable_checkChainItem (M₀ : Code) :
    Computable fun p : (ℕ × ℚ) × (ℚ × ℕ) ↦ checkChainItem M₀ p.1.1 p.1.2 p.2.1 p.2.2 := by
  let P := (ℕ × ℚ) × (ℚ × ℕ)
  have htol : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hU : Computable fun p : P ↦ p.1.2 := Computable.snd.comp Computable.fst
  have hcur : Computable fun p : P ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hit : Computable fun p : P ↦ p.2.2 := Computable.snd.comp Computable.snd
  have ha := computable_decodeRatStd.comp (Computable.fst.comp
    (Computable.unpair.comp (Computable.fst.comp (Computable.unpair.comp hit))))
  have hb := computable_decodeRatStd.comp (Computable.snd.comp
    (Computable.unpair.comp (Computable.fst.comp (Computable.unpair.comp hit))))
  have hw := computable_decRatList.comp (Computable.fst.comp
    (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp hit))))
  have hy := computable_decodeRatStd.comp (Computable.snd.comp
    (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp hit))))
  have hwlen : Computable fun p : P ↦ (decRatList p.2.2.unpair.2.unpair.1).length :=
    Computable.list_length.comp hw
  have hrad := computable_rat_pow2_neg_nat.comp hwlen
  have hc : Computable fun p : P ↦
      (decRatList p.2.2.unpair.2.unpair.1).getD
        ((decRatList p.2.2.unpair.2.unpair.1).length - 1) 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp hw
      (Primrec.nat_sub.to_comp.comp hwlen (Computable.const 1))
  have hband : Computable₂ (fun a b : Bool ↦ a && b) := Primrec.and.to_comp
  have hcond : Computable fun p : P ↦
      decide (0 ≤ decodeRatStd p.2.2.unpair.1.unpair.1) &&
      decide (decodeRatStd p.2.2.unpair.1.unpair.1 ≤ p.2.1) &&
      decide (decodeRatStd p.2.2.unpair.1.unpair.1 ≤ decodeRatStd p.2.2.unpair.1.unpair.2) &&
      decide (decodeRatStd p.2.2.unpair.1.unpair.2 ≤ p.1.2) &&
      decide (0 < (decRatList p.2.2.unpair.2.unpair.1).length) &&
      isEffPrefixBool (decRatList p.2.2.unpair.2.unpair.1) &&
      decide ((decRatList p.2.2.unpair.2.unpair.1).getD
        ((decRatList p.2.2.unpair.2.unpair.1).length - 1) 0 -
        (2 : ℚ) ^ (-((decRatList p.2.2.unpair.2.unpair.1).length : ℤ)) ≤
        decodeRatStd p.2.2.unpair.1.unpair.1) &&
      decide (decodeRatStd p.2.2.unpair.1.unpair.2 ≤
        (decRatList p.2.2.unpair.2.unpair.1).getD
          ((decRatList p.2.2.unpair.2.unpair.1).length - 1) 0 +
        (2 : ℚ) ^ (-((decRatList p.2.2.unpair.2.unpair.1).length : ℤ))) :=
    hband.comp
      (hband.comp
        (hband.comp
          (hband.comp
            (hband.comp
              (hband.comp
                (hband.comp
                  (computable_ratLe_bool.comp (Computable.const 0) ha)
                  (computable_ratLe_bool.comp ha hcur))
                (computable_ratLe_bool.comp ha hb))
              (computable_ratLe_bool.comp hb hU))
            (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) hwlen))
          (computable_isEffPrefixBool.comp hw))
        (computable_ratLe_bool.comp (computable_rat_sub.comp hc hrad) ha))
      (computable_ratLe_bool.comp hb (computable_rat_add.comp hc hrad))
  have hev : Computable fun p : P ↦
      evalPrefixQ M₀ (decRatList p.2.2.unpair.2.unpair.1) (p.1.1 + 6) :=
    (computable_evalPrefixQ M₀).comp hw
      (Primrec.nat_add.to_comp.comp htol (Computable.const 6))
  have hcan : Computable fun p : P ↦
      checkCanonicalRatPrefix M₀ (decRatList p.2.2.unpair.2.unpair.1) (p.1.1 + 7) :=
    (computable_checkCanonicalRatPrefix M₀).comp hw
      (Primrec.nat_add.to_comp.comp htol (Computable.const 7))
  have hqget : Computable fun pq : P × List ℚ ↦ pq.2.getD (pq.1.1.1 + 6) 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp Computable.snd
      (Primrec.nat_add.to_comp.comp (htol.comp Computable.fst) (Computable.const 6))
  have hqsTest : Computable fun pq : P × List ℚ ↦
      isEffPrefixBool pq.2 &&
      checkCanonicalRatPrefix M₀ (decRatList pq.1.2.2.unpair.2.unpair.1) (pq.1.1.1 + 7) &&
      decide (pq.2.getD (pq.1.1.1 + 6) 0 ≤ decodeRatStd pq.1.2.2.unpair.2.unpair.2) &&
      decide (decodeRatStd pq.1.2.2.unpair.2.unpair.2 ≤ pq.2.getD (pq.1.1.1 + 6) 0) :=
    hband.comp
      (hband.comp
        (hband.comp (computable_isEffPrefixBool.comp Computable.snd) (hcan.comp Computable.fst))
        (computable_ratLe_bool.comp hqget (hy.comp Computable.fst)))
      (computable_ratLe_bool.comp (hy.comp Computable.fst) hqget)
  have hqsBranch : Computable₂ fun (p : P) (qs : List ℚ) ↦
      bif isEffPrefixBool qs &&
          checkCanonicalRatPrefix M₀ (decRatList p.2.2.unpair.2.unpair.1) (p.1.1 + 7) &&
          decide (qs.getD (p.1.1 + 6) 0 ≤ decodeRatStd p.2.2.unpair.2.unpair.2) &&
          decide (decodeRatStd p.2.2.unpair.2.unpair.2 ≤ qs.getD (p.1.1 + 6) 0) then
        some (max p.2.1 (decodeRatStd p.2.2.unpair.1.unpair.2),
          decodeRatStd p.2.2.unpair.2.unpair.2)
      else (none : Option (ℚ × ℚ)) :=
    Computable₂.mk <| Computable.cond hqsTest
      (Primrec.option_some.to_comp.comp
        ((computable_ratMax.comp (hcur.comp Computable.fst) (hb.comp Computable.fst)).pair
          (hy.comp Computable.fst)))
      (Computable.const (none : Option (ℚ × ℚ)))
  have hbody := Computable.option_casesOn hev (Computable.const (none : Option (ℚ × ℚ))) hqsBranch
  exact Computable.cond hcond hbody (Computable.const (none : Option (ℚ × ℚ)))

private def foldChain (M₀ : Code) (tolIdx : ℕ) (U : ℚ) (items : List ℕ)
    (init : Option (ℚ × ℚ)) : ℕ → Option (ℚ × ℚ)
  | 0 => init
  | k + 1 => (foldChain M₀ tolIdx U items init k).bind fun st ↦
      (checkChainItem M₀ tolIdx U st.1 (items.getD k 0)).map fun nxt ↦
        (nxt.1, max st.2 nxt.2)

private def foldChainAux (M₀ : Code) (tolIdx : ℕ) (U : ℚ) (items : List ℕ) (i : ℕ)
    (st : ℚ × ℚ) : Option (ℚ × ℚ) :=
  (checkChainItem M₀ tolIdx U st.1 (items.getD i 0)).map fun nxt ↦
    (nxt.1, max st.2 nxt.2)

private lemma computable_foldChainAux (M₀ : Code) :
    Computable fun q : (((ℕ × ℚ) × List ℕ) × ℕ) × (ℚ × ℚ) ↦
      foldChainAux M₀ q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 := by
  let Q := (((ℕ × ℚ) × List ℕ) × ℕ) × (ℚ × ℚ)
  let getArg : Q → (ℕ × ℚ) × (ℚ × ℕ) := fun q ↦
    ((q.1.1.1.1, q.1.1.1.2), (q.2.1, q.1.1.2.getD q.1.2 0))
  have hget : Computable getArg :=
    (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.fst.comp Computable.snd).pair
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp
          (Computable.snd.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst)))
  have hchk := (computable_checkChainItem M₀).comp hget
  let addMax : Q × (ℚ × ℚ) → ℚ × ℚ := fun p ↦ (p.2.1, max p.1.2.2 p.2.2)
  have haddMax : Computable addMax :=
    (Computable.fst.comp Computable.snd).pair
      (computable_ratMax.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Computable.snd.comp Computable.snd))
  exact (Computable.option_map hchk haddMax.to₂).of_eq fun _ ↦ rfl

private def foldChainStep (M₀ : Code) (a : (ℕ × ℚ) × List ℕ)
    (ia : ℕ × Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  ia.2.bind fun st ↦ foldChainAux M₀ a.1.1 a.1.2 a.2 ia.1 st

private lemma computable_foldChainStep (M₀ : Code) :
    Computable₂ (foldChainStep M₀) := by
  let P := ((ℕ × ℚ) × List ℕ) × (ℕ × Option (ℚ × ℚ))
  have hacc : Computable fun p : P ↦ p.2.2 := Computable.snd.comp Computable.snd
  let toQ : P × (ℚ × ℚ) → (((ℕ × ℚ) × List ℕ) × ℕ) × (ℚ × ℚ) := fun q ↦
    ((q.1.1, q.1.2.1), q.2)
  have htoQ : Computable toQ :=
    ((Computable.fst.comp Computable.fst).pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair Computable.snd
  have hinner := (computable_foldChainAux M₀).comp htoQ
  exact Computable₂.mk <| (Computable.option_bind hacc hinner.to₂).of_eq fun _ ↦ rfl

private lemma computable_foldChain (M₀ : Code) :
    Computable fun p : ((ℕ × ℚ) × List ℕ) × (Option (ℚ × ℚ) × ℕ) ↦
      foldChain M₀ p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 := by
  let P := ((ℕ × ℚ) × List ℕ) × (Option (ℚ × ℚ) × ℕ)
  have hf : Computable fun p : P ↦ p.2.2 := Computable.snd.comp Computable.snd
  have hg : Computable fun p : P ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hp1 : Computable fun p : P ↦ p.1 := Computable.fst
  have hia : Computable fun q : P × (ℕ × Option (ℚ × ℚ)) ↦ foldChainStep M₀ q.1.1 q.2 :=
    (computable_foldChainStep M₀).comp (hp1.comp Computable.fst) Computable.snd
  have hh := hia.to₂
  have hrec := Computable.nat_rec hf hg hh
  refine hrec.of_eq fun p ↦ ?_
  rcases p with ⟨⟨⟨tol, U⟩, items⟩, ⟨init, k⟩⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : Nat.rec init (fun i acc ↦ foldChainStep M₀ ((tol, U), items) (i, acc)) (k + 1) =
        foldChainStep M₀ ((tol, U), items)
          (k, Nat.rec init (fun i acc ↦ foldChainStep M₀ ((tol, U), items) (i, acc)) k) :=
      rfl
    rw [hstep, ih]
    rfl

private lemma foldChain_shift (M₀ : Code) (tolIdx : ℕ) (U : ℚ) (items : List ℕ)
    (initM₁ initM₂ : ℚ) (b : ℚ) (k : ℕ) :
    foldChain M₀ tolIdx U items (some (b, max initM₁ initM₂)) k =
      (foldChain M₀ tolIdx U items (some (b, initM₂)) k).map fun st ↦
        (st.1, max initM₁ st.2) := by
  induction k with
  | zero => simp [foldChain]
  | succ n ih =>
    simp only [foldChain, ih]
    cases hacc : foldChain M₀ tolIdx U items (some (b, initM₂)) n with
    | none => rfl
    | some st =>
      simp only [Option.map_some, Option.bind_some]
      cases checkChainItem M₀ tolIdx U st.1 (items.getD n 0) with
      | none => rfl
      | some nxt => simp [max_assoc]

private lemma foldChain_some_of_some {M₀ : Code} {tolIdx : ℕ} {U : ℚ} {items : List ℕ}
    {k : ℕ} {b m₁ m₂ : ℚ} {st₁ : ℚ × ℚ}
    (h : foldChain M₀ tolIdx U items (some (b, m₁)) k = some st₁) :
    ∃ st₂ : ℚ × ℚ, foldChain M₀ tolIdx U items (some (b, m₂)) k = some st₂ ∧
      st₂.1 = st₁.1 := by
  induction k generalizing st₁ with
  | zero =>
    obtain rfl : (b, m₁) = st₁ := Option.some.inj h
    exact ⟨(b, m₂), rfl, rfl⟩
  | succ n ih =>
    rw [foldChain, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, hs₁, hmap₁⟩ := h
    rw [Option.map_eq_some_iff] at hmap₁
    obtain ⟨nxt, hnxt, rfl⟩ := hmap₁
    obtain ⟨s₂, hs₂, hs_eq⟩ := ih hs₁
    refine ⟨(nxt.1, max s₂.2 nxt.2), ?_, rfl⟩
    rw [foldChain, hs₂, Option.bind_some, hs_eq, hnxt, Option.map_some]

private def checkChainInit (M₀ : Code) (tolIdx : ℕ) (U : ℚ) (items : List ℕ) :
    Option (ℚ × ℚ) :=
  items.head?.bind (checkChainItem M₀ tolIdx U 0)

private lemma computable_checkChainInit (M₀ : Code) :
    Computable fun p : (ℕ × ℚ) × List ℕ ↦ checkChainInit M₀ p.1.1 p.1.2 p.2 := by
  let P := (ℕ × ℚ) × List ℕ
  have hhd : Computable fun p : P ↦ p.2.head? := Primrec.list_head?.to_comp.comp Computable.snd
  let getArg : P × ℕ → (ℕ × ℚ) × (ℚ × ℕ) := fun q ↦ (q.1.1, (0, q.2))
  have hget : Computable getArg :=
    (Computable.fst.comp Computable.fst).pair ((Computable.const (0 : ℚ)).pair Computable.snd)
  have hinitFn := (computable_checkChainItem M₀).comp hget
  exact (Computable.option_bind hhd hinitFn.to₂).of_eq fun _ ↦ rfl

private def checkChainCode (M₀ : Code) (tolIdx : ℕ) (U : ℚ) (code : ℕ) : Option ℚ :=
  let items : List ℕ := Denumerable.ofNat (List ℕ) code
  let init : Option (ℚ × ℚ) := checkChainInit M₀ tolIdx U items
  let fin : Option (ℚ × ℚ) := foldChain M₀ tolIdx U items init items.length
  fin.bind fun st ↦ bif decide (U ≤ st.1) then some st.2 else none

private def checkChainFromItems (M₀ : Code) (tolIdx : ℕ) (U : ℚ) (items : List ℕ) : Option ℚ :=
  (foldChain M₀ tolIdx U items (checkChainInit M₀ tolIdx U items) items.length).bind fun st ↦
    bif decide (U ≤ st.1) then some st.2 else none

private lemma computable_checkChainFromItems (M₀ : Code) :
    Computable fun p : (ℕ × ℚ) × List ℕ ↦ checkChainFromItems M₀ p.1.1 p.1.2 p.2 := by
  let P := (ℕ × ℚ) × List ℕ
  have hinit : Computable fun p : P ↦ checkChainInit M₀ p.1.1 p.1.2 p.2 :=
    computable_checkChainInit M₀
  let foldArg : P → ((ℕ × ℚ) × List ℕ) × (Option (ℚ × ℚ) × ℕ) := fun p ↦
    (p, (checkChainInit M₀ p.1.1 p.1.2 p.2, p.2.length))
  have hfoldArg : Computable foldArg :=
    Computable.id.pair (hinit.pair (Computable.list_length.comp Computable.snd))
  have hfin := (computable_foldChain M₀).comp hfoldArg
  have htail : Computable₂ fun (p : P) (st : ℚ × ℚ) ↦
      bif decide (p.1.2 ≤ st.1) then some st.2 else (none : Option ℚ) :=
    Computable₂.mk <| Computable.cond
      (computable_ratLe_bool.comp
        (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
      (Primrec.option_some.to_comp.comp (Computable.snd.comp Computable.snd))
      (Computable.const (none : Option ℚ))
  exact (Computable.option_bind hfin htail).of_eq fun _ ↦ rfl

private lemma computable_checkChainCode (M₀ : Code) :
    Computable fun p : (ℕ × ℚ) × ℕ ↦ checkChainCode M₀ p.1.1 p.1.2 p.2 := by
  have hitems : Computable fun p : (ℕ × ℚ) × ℕ ↦ Denumerable.ofNat (List ℕ) p.2 :=
    (Primrec.ofNat (List ℕ)).to_comp.comp Computable.snd
  exact ((computable_checkChainFromItems M₀).comp (Computable.fst.pair hitems)).of_eq fun _ ↦ rfl

private lemma checkChainItem_spec {M₀ : Code} {f : ℝ → ℝ} {β : ℝ}
    (hM₀ : Type2ComputesOn M₀ f (Set.Ico 0 β))
    {tolIdx : ℕ} {U cur bNext y : ℚ} {item : ℕ}
    (h : checkChainItem M₀ tolIdx U cur item = some (bNext, y)) :
    let a := decodeRatStd item.unpair.1.unpair.1
    let b := decodeRatStd item.unpair.1.unpair.2
    0 ≤ a ∧ a ≤ cur ∧ a ≤ b ∧ b ≤ U ∧ bNext = max cur b ∧
      ∀ z : ℝ, z ∈ Set.Ico 0 β → (a : ℝ) ≤ z → z ≤ (b : ℝ) →
        |f z - (y : ℝ)| < (2 : ℝ) ^ (-((tolIdx : ℤ) + 5)) := by
  dsimp only [checkChainItem] at h
  set a := decodeRatStd item.unpair.1.unpair.1
  set b := decodeRatStd item.unpair.1.unpair.2
  set w := decRatList item.unpair.2.unpair.1
  set y' := decodeRatStd item.unpair.2.unpair.2
  set c := w.getD (w.length - 1) 0
  cases hcnd : decide (0 ≤ a) && decide (a ≤ cur) && decide (a ≤ b) && decide (b ≤ U) &&
      decide (0 < w.length) && isEffPrefixBool w &&
      decide (c - (2 : ℚ) ^ (-(w.length : ℤ)) ≤ a) &&
      decide (b ≤ c + (2 : ℚ) ^ (-(w.length : ℤ))) with
  | false => rw [hcnd] at h; simp at h
  | true =>
    rw [hcnd, Bool.cond_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
    rcases hcnd with ⟨⟨⟨⟨⟨⟨⟨ha0, hacur⟩, hab⟩, hbU⟩, hwpos⟩, hweff⟩, hca⟩, hbc⟩
    cases hev : evalPrefixQ M₀ w (tolIdx + 6) with
    | none => rw [hev] at h; simp at h
    | some qs =>
      rw [hev] at h
      cases hok : isEffPrefixBool qs && checkCanonicalRatPrefix M₀ w (tolIdx + 7) &&
          decide (qs.getD (tolIdx + 6) 0 ≤ y') && decide (y' ≤ qs.getD (tolIdx + 6) 0) with
      | false =>
        change (bif isEffPrefixBool qs && checkCanonicalRatPrefix M₀ w (tolIdx + 7) &&
            decide (qs.getD (tolIdx + 6) 0 ≤ y') && decide (y' ≤ qs.getD (tolIdx + 6) 0) then
          some (max cur b, y') else none) = some (bNext, y) at h
        rw [hok] at h; simp at h
      | true =>
        change (bif isEffPrefixBool qs && checkCanonicalRatPrefix M₀ w (tolIdx + 7) &&
            decide (qs.getD (tolIdx + 6) 0 ≤ y') && decide (y' ≤ qs.getD (tolIdx + 6) 0) then
          some (max cur b, y') else none) = some (bNext, y) at h
        rw [hok, Bool.cond_true] at h
        have hpair := Option.some.inj h
        have hbNext : bNext = max cur b := (Prod.ext_iff.mp hpair).1.symm
        have hy_val : y = y' := (Prod.ext_iff.mp hpair).2.symm
        rw [hy_val]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have hy_eq : qs.getD (tolIdx + 6) 0 = y' := le_antisymm hok.1.2 hok.2
        refine ⟨ha0, hacur, hab, hbU, hbNext, fun z hz haz hzb ↦ ?_⟩
        obtain ⟨hwlen, hweff'⟩ := (isEffPrefixBool_eq_true_iff w).mp hweff
        have hc_eq : c = w[w.length - 1] := by
          simp only [c, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show w.length - 1 < w.length by omega), Option.getD_some]
        have hzc : |z - (w[w.length - 1] : ℝ)| ≤ (2 : ℝ) ^ (-(w.length : ℤ)) := by
          rw [← hc_eq, abs_le]
          have h1' : (c : ℝ) - (2 : ℝ) ^ (-(w.length : ℤ)) ≤ (a : ℝ) := by
            simpa using Rat.cast_le (K := ℝ).mpr hca
          have h2' : (b : ℝ) ≤ (c : ℝ) + (2 : ℝ) ^ (-(w.length : ℤ)) := by
            simpa using Rat.cast_le (K := ℝ).mpr hbc
          exact ⟨by linarith, by linarith⟩
        obtain ⟨ψ, hψ_pref, hψ_eff, hψ_tend⟩ := isEffectiveApprox_extend_real hwlen hweff' hzc
        obtain ⟨hlen, hget⟩ := evalPrefixQ_eq_some_iff.mp hev
        obtain ⟨hqslen, hqseff⟩ := (isEffPrefixBool_eq_true_iff qs).mp hok.1.1.1
        have hcan := (checkCanonicalRatPrefix_eq_true_iff M₀ w (tolIdx + 7)).mp hok.1.1.2
        let qSeq : ℕ → ℚ := fun i ↦ if hi : i < qs.length then qs[i] else qs[qs.length - 1]
        have hhalts : Type2HaltsWithTol M₀ ψ (tolIdx + 5) y' := by
          rw [type2HaltsWithTol_iff]
          refine ⟨hψ_eff, qSeq, isEffectiveApprox_of_prefix hqslen hqseff, fun i hi ↦ ?_, ?_⟩
          · obtain ⟨d, hd, hqi⟩ := hget i (by omega)
            obtain ⟨d', hd', henc'⟩ := hcan i (by omega)
            rcases Option.some.inj (hd'.symm.trans hd) with rfl
            have hi_len : i < qs.length := by omega
            have hqseq_eq : qSeq i = decodeRatStd d'.output := by
              simp only [qSeq, hi_len, ↓reduceDIte]
              have hqi' : qs[i]? = some qs[i] := List.getElem?_eq_getElem hi_len
              exact Option.some.inj (hqi'.symm.trans hqi)
            rw [hqseq_eq, henc']
            refine Code.evaln_sound hd fun idx _ val hval ↦ ?_
            have hidx : idx < w.length := by
              by_contra hge
              have hnone : w[idx]? = none := List.getElem?_eq_none (by omega)
              rw [hnone] at hval
              simp at hval
            have hrep : w[idx]? = some (w[idx]'hidx) := List.getElem?_eq_getElem hidx
            rw [hrep, Option.map_some] at hval
            obtain rfl : Encodable.encode (w[idx]'hidx) = val := Option.some.inj hval
            exact Part.mem_some_iff.mpr
              ((Computability.encodeRatOracle_apply ψ idx).trans
                (congrArg Encodable.encode (hψ_pref idx hidx))).symm
          · have hm6 : tolIdx + 6 < qs.length := by omega
            simp only [qSeq, show (tolIdx + 5) + 1 < qs.length by omega, ↓reduceDIte]
            rw [← hy_eq, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hm6, Option.getD_some]
        simpa only [Nat.cast_add, Nat.cast_ofNat] using
          Type2HaltsWithTol.dist_lt hM₀ hz hψ_tend hhalts

private lemma checkChainCode_spec {M₀ : Code} {f : ℝ → ℝ} {β : ℝ}
    (hM₀ : Type2ComputesOn M₀ f (Set.Ico 0 β))
    {tolIdx : ℕ} {U : ℚ} {code : ℕ} {r : ℚ}
    (h : checkChainCode M₀ tolIdx U code = some r) :
    (∀ z : ℝ, 0 ≤ z → z ≤ (U : ℝ) → z < β →
      f z < (r : ℝ) + (2 : ℝ) ^ (-((tolIdx : ℤ) + 5))) ∧
    ((U : ℝ) < β → ∃ z : ℝ, z ∈ Set.Ico 0 β ∧ z ≤ (U : ℝ) ∧
      (r : ℝ) < f z + (2 : ℝ) ^ (-((tolIdx : ℤ) + 5))) := by
  dsimp only [checkChainCode, checkChainInit] at h
  set items := Denumerable.ofNat (List ℕ) code
  cases hhd : items.head? with
  | none =>
    rw [hhd] at h
    have hlen0 : items.length = 0 := List.length_eq_zero_iff.mpr (List.head?_eq_none_iff.mp hhd)
    rw [hlen0] at h
    simp [foldChain] at h
  | some it0 =>
    rw [hhd, Option.bind_some] at h
    cases hinit : checkChainItem M₀ tolIdx U 0 it0 with
    | none =>
      rw [hinit] at h
      have hfold_none : ∀ k : ℕ, foldChain M₀ tolIdx U items none k = none := fun k ↦ by
        induction k with
        | zero => rfl
        | succ m ihm => simp [foldChain, ihm]
      rw [hfold_none] at h
      simp at h
    | some st0 =>
      rw [hinit] at h
      obtain ⟨ha0_nonneg, ha0_le, ha0b0, hb0U, hst0_eq, hit0_spec⟩ :=
        checkChainItem_spec hM₀ hinit
      have hst0_cur : st0.1 = decodeRatStd it0.unpair.1.unpair.2 := by
        have h0b0 : 0 ≤ decodeRatStd it0.unpair.1.unpair.2 := ha0_nonneg.trans ha0b0
        exact hst0_eq.trans (max_eq_right h0b0)
      have hfold : ∀ k : ℕ, ∀ st : ℚ × ℚ,
          foldChain M₀ tolIdx U items (some (st0.1, st0.2)) k = some st →
          (∀ z : ℝ, 0 ≤ z → z ≤ (st.1 : ℝ) → z < β →
            f z < (st.2 : ℝ) + (2 : ℝ) ^ (-((tolIdx : ℤ) + 5))) ∧
          ((U : ℝ) < β → ∃ z : ℝ, z ∈ Set.Ico 0 β ∧ z ≤ (U : ℝ) ∧
            (st.2 : ℝ) < f z + (2 : ℝ) ^ (-((tolIdx : ℤ) + 5))) := by
        intro k
        induction k with
        | zero =>
          rintro ⟨c_fin, m_fin⟩ h0
          obtain ⟨rfl, rfl⟩ := Option.some.inj h0
          refine ⟨fun z hz0 hzst hzβ ↦ ?_, fun hUβ ↦ ?_⟩
          · have ha0_le' : (decodeRatStd it0.unpair.1.unpair.1 : ℝ) ≤ 0 := by
              exact_mod_cast ha0_le
            have hzb0 : z ≤ (decodeRatStd it0.unpair.1.unpair.2 : ℝ) := by
              rwa [← hst0_cur]
            have hdist := hit0_spec z ⟨hz0, hzβ⟩ (ha0_le'.trans hz0) hzb0
            rw [abs_lt] at hdist; linarith
          · set a0 := decodeRatStd it0.unpair.1.unpair.1
            set b0 := decodeRatStd it0.unpair.1.unpair.2
            have ha0_mem : (a0 : ℝ) ∈ Set.Ico 0 β :=
              ⟨Rat.cast_nonneg.mpr ha0_nonneg,
                (Rat.cast_le.mpr (ha0b0.trans hb0U)).trans_lt hUβ⟩
            have hdist := hit0_spec (a0 : ℝ) ha0_mem le_rfl (Rat.cast_le.mpr ha0b0)
            rw [abs_lt] at hdist
            exact ⟨(a0 : ℝ), ha0_mem, Rat.cast_le.mpr (ha0b0.trans hb0U), by linarith⟩
        | succ m ih =>
          intro st hm
          rw [foldChain, Option.bind_eq_some_iff] at hm
          obtain ⟨s, hs, hnxt_map⟩ := hm
          rw [Option.map_eq_some_iff] at hnxt_map
          obtain ⟨nxt, hnxt, rfl⟩ := hnxt_map
          obtain ⟨ih_cov, ih_wit⟩ := ih s hs
          obtain ⟨ha_nonneg, ha_le, hab, hbU, hnxt_eq, hit_spec⟩ :=
            checkChainItem_spec hM₀ hnxt
          set am := decodeRatStd (items.getD m 0).unpair.1.unpair.1
          set bm := decodeRatStd (items.getD m 0).unpair.1.unpair.2
          refine ⟨fun z hz0 hzmax hzβ ↦ ?_, fun hUβ ↦ ?_⟩
          · rw [hnxt_eq, Rat.cast_max] at hzmax
            rcases le_or_gt z (s.1 : ℝ) with hzs | hsz
            · have h1 := ih_cov z hz0 hzs hzβ
              have h2 : (s.2 : ℝ) ≤ (max s.2 nxt.2 : ℚ) := Rat.cast_le.mpr (le_max_left _ _)
              linarith
            · have hzb : z ≤ (bm : ℝ) := by
                rcases le_max_iff.mp hzmax with h1 | h2
                · linarith
                · exact h2
              have haz : (am : ℝ) ≤ z := (Rat.cast_le.mpr ha_le).trans hsz.le
              have hdist := hit_spec z ⟨hz0, hzβ⟩ haz hzb
              rw [abs_lt] at hdist
              have hle_max : (nxt.2 : ℝ) ≤ (max s.2 nxt.2 : ℚ) :=
                Rat.cast_le.mpr (le_max_right _ _)
              linarith
          · rcases le_total s.2 nxt.2 with hsn | hns
            · rw [max_eq_right hsn]
              have ham_mem : (am : ℝ) ∈ Set.Ico 0 β :=
                ⟨Rat.cast_nonneg.mpr ha_nonneg, (Rat.cast_le.mpr (hab.trans hbU)).trans_lt hUβ⟩
              have hdist := hit_spec (am : ℝ) ham_mem le_rfl (Rat.cast_le.mpr hab)
              rw [abs_lt] at hdist
              exact ⟨(am : ℝ), ham_mem, Rat.cast_le.mpr (hab.trans hbU), by linarith⟩
            · rw [max_eq_left hns]
              exact ih_wit hUβ
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨st, hst, hU_ite⟩ := h
      cases hUle : decide (U ≤ st.1) with
      | false => rw [hUle] at hU_ite; simp at hU_ite
      | true =>
        rw [hUle] at hU_ite
        simp only [Bool.cond_true, Option.some.injEq] at hU_ite
        obtain rfl := hU_ite
        have hUle' : U ≤ st.1 := decide_eq_true_eq.mp hUle
        obtain ⟨hcov, hwit⟩ := hfold items.length st hst
        exact ⟨fun z hz0 hzU hzβ ↦ hcov z hz0 (hzU.trans (Rat.cast_le.mpr hUle')) hzβ, hwit⟩

private lemma exists_fastEffectiveApprox_of_real (z : ℝ) :
    ∃ ψ : ℕ → ℚ, (∀ i : ℕ, |z - (ψ i : ℝ)| ≤ (2 : ℝ) ^ (-((i : ℤ) + 3))) ∧
      IsEffectiveApprox ψ ∧ Filter.Tendsto (fun k ↦ (ψ k : ℝ)) Filter.atTop (𝓝 z) := by
  let ψ : ℕ → ℚ := fun i ↦
    ((2 * ⌊z * (2 : ℝ) ^ (i + 2)⌋ + 1 : ℤ) : ℚ) * (2 : ℚ) ^ (-((i : ℤ) + 3))
  have hbound : ∀ i : ℕ, |z - (ψ i : ℝ)| ≤ (2 : ℝ) ^ (-((i : ℤ) + 3)) := fun i ↦ by
    set y : ℝ := z * (2 : ℝ) ^ (i + 2)
    have hz_eq : z = y * (2 : ℝ) ^ (-((i : ℤ) + 2)) := by
      dsimp only [y]
      rw [mul_assoc, ← zpow_natCast (2 : ℝ) (i + 2), ← zpow_add₀ (by norm_num)]; simp
    have hcast : (ψ i : ℝ) = (2 * (⌊y⌋ : ℝ) + 1) * (2 : ℝ) ^ (-((i : ℤ) + 3)) := by
      push_cast [ψ]; rfl
    rw [hcast, hz_eq, two_zpow_neg_eq_double' ((i : ℤ) + 2),
      show -((i : ℤ) + 3) = -(((i : ℤ) + 2) + 1) by omega, abs_le]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(((i : ℤ) + 2) + 1)) := by positivity
    constructor <;> nlinarith [Int.floor_le y, Int.lt_floor_add_one y]
  refine ⟨ψ, hbound, isEffectiveApprox_iff.mpr fun i ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · have h1 := hbound i
    have h2 := hbound (i + 1)
    have htri := abs_sub_le (ψ i : ℝ) z (ψ (i + 1) : ℝ)
    rw [abs_sub_comm (ψ i : ℝ) z] at htri
    have hp1 : (2 : ℝ) ^ (-((i : ℤ) + 3)) ≤ (2 : ℝ) ^ (-((i : ℤ) + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hp2 : (2 : ℝ) ^ (-(((i + 1 : ℕ) : ℤ) + 3)) < (2 : ℝ) ^ (-((i : ℤ) + 1)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (-(i : ℤ)) =
        (2 : ℝ) ^ (-((i : ℤ) + 1)) + (2 : ℝ) ^ (-((i : ℤ) + 1)) := by
      rw [two_zpow_neg_eq_double' i, two_mul]
    linarith
  · obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun i hi ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hexp : -((i : ℤ) + 3) ≤ -(N : ℤ) := by omega
    exact (hbound i).trans_lt ((zpow_le_zpow_right₀ (by norm_num) hexp).trans_lt hN)

private lemma exists_chain_of_cover {M₀ : Code} {f : ℝ → ℝ} {β : ℝ}
    (hM₀ : Type2ComputesOn M₀ f (Set.Ico 0 β))
    {tolIdx : ℕ} {U : ℚ} (hU0 : 0 ≤ U) (hUβ : (U : ℝ) < β) :
    ∃ code : ℕ, ∃ r : ℚ, checkChainCode M₀ tolIdx U code = some r := by
  classical
  have hpoint : ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) (U : ℝ) →
      ∃ (w : List ℚ) (qs : List ℚ) (hwpos : 0 < w.length), isEffPrefixBool w = true ∧
        |z - (w[w.length - 1]'(Nat.sub_lt hwpos one_pos) : ℝ)| <
          (2 : ℝ) ^ (-(w.length : ℤ)) ∧
        evalPrefixQ M₀ w (tolIdx + 6) = some qs ∧ isEffPrefixBool qs = true ∧
        checkCanonicalRatPrefix M₀ w (tolIdx + 7) = true := by
    intro z hz
    obtain ⟨ψ, hψ_bd, hψ_eff, hψ_tend⟩ := exists_fastEffectiveApprox_of_real z
    obtain ⟨k, hkpos, qs, hev, heff, hcan, _⟩ :=
      exists_evaln_of_type2ComputesOn hM₀ ⟨hz.1, hz.2.trans_lt hUβ⟩ hψ_eff hψ_tend (tolIdx + 6)
    let w := (List.range k).map ψ
    have hwlen : w.length = k := by simp [w]
    have hwpos : 0 < w.length := by omega
    have hweff : isEffPrefixBool w = true := by
      refine (isEffPrefixBool_eq_true_iff w).mpr ⟨hwpos, fun i hi ↦ ?_⟩
      simp only [w, List.length_map, List.length_range] at hi
      simp only [w, List.getElem_map, List.getElem_range]
      have hr := (isEffectiveApprox_iff.mp hψ_eff) i
      rw [abs_sub_comm] at hr
      exact Rat.cast_lt (K := ℝ).mp (by push_cast; exact hr)
    have hdist : |z - (w[w.length - 1]'(Nat.sub_lt hwpos one_pos) : ℝ)| <
        (2 : ℝ) ^ (-(w.length : ℤ)) := by
      have hlast : w[w.length - 1]'(Nat.sub_lt hwpos one_pos) = ψ (k - 1) := by
        simp [w, List.getElem_map, List.getElem_range]
      have hbd := hψ_bd (k - 1)
      have hk1 : 1 ≤ k := hkpos
      have hexp : -(((k - 1 : ℕ) : ℤ) + 3) < -(k : ℤ) := by
        have : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by exact_mod_cast Nat.sub_add_cancel hk1
        linarith
      have hlt : (2 : ℝ) ^ (-(((k - 1 : ℕ) : ℤ) + 3)) < (2 : ℝ) ^ (-(k : ℤ)) :=
        zpow_lt_zpow_right₀ (by norm_num) hexp
      rw [hlast, hwlen]
      exact hbd.trans_lt hlt
    exact ⟨w, qs, hwpos, hweff, hdist, hev, heff, hcan⟩
  choose wFn qsFn hwpos hweff hwdist hev heff hcan using hpoint
  let lastOf (p : Set.Icc (0 : ℝ) (U : ℝ)) : ℚ :=
    (wFn p.1 p.2)[(wFn p.1 p.2).length - 1]'(Nat.sub_lt (hwpos p.1 p.2) one_pos)
  let ballOf (p : Set.Icc (0 : ℝ) (U : ℝ)) : Set ℝ :=
    Set.Ioo ((lastOf p : ℝ) - (2 : ℝ) ^ (-((wFn p.1 p.2).length : ℤ)))
      ((lastOf p : ℝ) + (2 : ℝ) ^ (-((wFn p.1 p.2).length : ℤ)))
  have hcover : Set.Icc (0 : ℝ) (U : ℝ) ⊆ ⋃ p : Set.Icc (0 : ℝ) (U : ℝ), ballOf p := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    have hd := hwdist z hz
    rw [abs_lt] at hd
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S, hScover⟩ := isCompact_Icc.elim_finite_subcover ballOf
    (fun _ ↦ isOpen_Ioo) hcover
  have hS_ex : ∀ z : ℝ, 0 ≤ z → z ≤ (U : ℝ) →
      ∃ p ∈ S, (lastOf p : ℝ) - (2 : ℝ) ^ (-((wFn p.1 p.2).length : ℤ)) < z ∧
        z < (lastOf p : ℝ) + (2 : ℝ) ^ (-((wFn p.1 p.2).length : ℤ)) := by
    intro z hz0 hzU
    have hzmem := hScover ⟨hz0, hzU⟩
    simp only [Set.mem_iUnion, exists_prop] at hzmem
    obtain ⟨p, hpS, hpball⟩ := hzmem
    exact ⟨p, hpS, hpball.1, hpball.2⟩
  let rightOf (p : Set.Icc (0 : ℝ) (U : ℝ)) : ℚ :=
    min U (lastOf p + (2 : ℚ) ^ (-((wFn p.1 p.2).length : ℤ)))
  let T : Finset ℚ := S.image rightOf
  have hgreedy : ∀ (m : ℕ) (cur : ℚ), (T.filter (cur < ·)).card ≤ m →
      0 ≤ cur → cur ≤ U →
      ∃ tail : List ℕ, ∃ stFin : ℚ × ℚ,
        foldChain M₀ tolIdx U tail (some (cur, (0 : ℚ))) tail.length = some stFin ∧
        U ≤ stFin.1 := by
    intro m
    induction m with
    | zero =>
      intro cur hmcard hcur0 hcurU
      have hUcur : U ≤ cur := by
        by_contra hlt
        obtain ⟨p, hpS, hlo, hhi⟩ := hS_ex (cur : ℝ) (Rat.cast_nonneg.mpr hcur0)
          (Rat.cast_le.mpr hcurU)
        have hlt_right : cur < rightOf p := by
          rw [← Rat.cast_lt (K := ℝ)]
          push_cast [rightOf]
          exact lt_min (Rat.cast_lt.mpr (lt_of_not_ge hlt)) hhi
        have hmem : rightOf p ∈ T.filter (cur < ·) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem rightOf hpS, hlt_right⟩
        have hpos := Finset.card_pos.mpr ⟨rightOf p, hmem⟩
        omega
      exact ⟨[], (cur, 0), rfl, hUcur⟩
    | succ m ih =>
      intro cur hmcard hcur0 hcurU
      rcases le_or_gt U cur with hUcur | hcurU'
      · exact ⟨[], (cur, 0), rfl, hUcur⟩
      · obtain ⟨p, hpS, hlo, hhi⟩ := hS_ex (cur : ℝ) (Rat.cast_nonneg.mpr hcur0)
          (Rat.cast_le.mpr hcurU)
        let w := wFn p.1 p.2
        let qs := qsFn p.1 p.2
        let c := lastOf p
        let rad : ℚ := (2 : ℚ) ^ (-(w.length : ℤ))
        let a := max (0 : ℚ) (c - rad)
        let b := rightOf p
        let y := qs.getD (tolIdx + 6) 0
        let item := encodeChainItem a b w y
        have hcr_lo : c - rad < cur := by
          rw [← Rat.cast_lt (K := ℝ)]; push_cast [c, rad]; exact hlo
        have hcr_hi : cur < c + rad := by
          rw [← Rat.cast_lt (K := ℝ)]; push_cast [c, rad]; exact hhi
        have ha0 : 0 ≤ a := le_max_left _ _
        have hacur : a ≤ cur := max_le hcur0 hcr_lo.le
        have hab : a ≤ b :=
          le_min (hacur.trans hcurU'.le) (max_le (hcur0.trans hcr_hi.le) (by linarith))
        have hbU : b ≤ U := min_le_left _ _
        have hca : c - a ≤ rad := by
          have : c - rad ≤ a := le_max_right _ _
          linarith
        have hbc : b - c ≤ rad := by
          have : b ≤ c + rad := min_le_right _ _
          linarith
        have hcur_b : cur < b := lt_min hcurU' hcr_hi
        have hb0 : 0 ≤ b := hcur0.trans hcur_b.le
        have hsub : T.filter (b < ·) ⊂ T.filter (cur < ·) := by
          rw [Finset.ssubset_iff_of_subset fun x hx ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
              hcur_b.trans (Finset.mem_filter.mp hx).2⟩]
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem rightOf hpS, hcur_b⟩,
            fun hmem ↦ (lt_irrefl b) (Finset.mem_filter.mp hmem).2⟩
        have hcard_b : (T.filter (b < ·)).card ≤ m := by
          have := Finset.card_lt_card hsub; omega
        obtain ⟨tail, stFin, htail_rec, hUfin⟩ := ih b hcard_b hb0 hbU
        have hitem_ok : checkChainItem M₀ tolIdx U cur item = some (b, y) := by
          have ha_dec : decodeRatStd item.unpair.1.unpair.1 = a := by
            simp [item, encodeChainItem, Nat.unpair_pair, decodeRatStd_encode]
          have hb_dec : decodeRatStd item.unpair.1.unpair.2 = b := by
            simp [item, encodeChainItem, Nat.unpair_pair, decodeRatStd_encode]
          have hw_dec : decRatList item.unpair.2.unpair.1 = w := by
            simp [item, encodeChainItem, Nat.unpair_pair, decRatList_encRatList]
          have hy_dec : decodeRatStd item.unpair.2.unpair.2 = y := by
            simp [item, encodeChainItem, Nat.unpair_pair, decodeRatStd_encode]
          have hc_eq : w.getD (w.length - 1) 0 = c := by
            have hwpos' := hwpos p.1 p.2
            simp [c, lastOf, w, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem
                (show (wFn p.1 p.2).length - 1 < (wFn p.1 p.2).length by omega)]
          dsimp only [checkChainItem]
          rw [ha_dec, hb_dec, hw_dec, hy_dec, hc_eq]
          have hca' : c - (2 : ℚ) ^ (-(w.length : ℤ)) ≤ a := by linarith [hca]
          have hbc' : b ≤ c + (2 : ℚ) ^ (-(w.length : ℤ)) := by linarith [hbc]
          have hc1 : (decide (0 ≤ a) && decide (a ≤ cur) && decide (a ≤ b) && decide (b ≤ U) &&
              decide (0 < w.length) && isEffPrefixBool w &&
              decide (c - (2 : ℚ) ^ (-(w.length : ℤ)) ≤ a) &&
              decide (b ≤ c + (2 : ℚ) ^ (-(w.length : ℤ)))) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨⟨⟨⟨ha0, hacur⟩, hab⟩, hbU⟩, hwpos p.1 p.2⟩, hweff p.1 p.2⟩, hca'⟩, hbc'⟩
          rw [hc1, Bool.cond_true]
          rw [hev p.1 p.2]; dsimp only
          have hc2 : (isEffPrefixBool qs && checkCanonicalRatPrefix M₀ w (tolIdx + 7) &&
              decide (qs.getD (tolIdx + 6) 0 ≤ y) &&
              decide (y ≤ qs.getD (tolIdx + 6) 0)) = true := by
            have hqs_eff : isEffPrefixBool qs = true := heff p.1 p.2
            have hqs_can : checkCanonicalRatPrefix M₀ w (tolIdx + 7) = true := hcan p.1 p.2
            simp [hqs_eff, hqs_can, y]
          rw [hc2]; simp [max_eq_right hcur_b.le]
        have hfold_cons : ∀ (k : ℕ) (acc0 : Option (ℚ × ℚ)),
            foldChain M₀ tolIdx U (item :: tail) acc0 (k + 1) =
              foldChain M₀ tolIdx U tail
                (acc0.bind fun st ↦ (checkChainItem M₀ tolIdx U st.1 item).map fun nxt ↦
                  (nxt.1, max st.2 nxt.2)) k := by
          intro k acc0
          induction k with
          | zero => rfl
          | succ n ihn =>
            change (foldChain M₀ tolIdx U (item :: tail) acc0 (n + 1)).bind _ = _
            rw [ihn]
            rfl
        obtain ⟨st₂, hst₂, hst₂_fst⟩ := foldChain_some_of_some (m₂ := max 0 y) htail_rec
        refine ⟨item :: tail, st₂, ?_, hst₂_fst ▸ hUfin⟩
        rw [List.length_cons, hfold_cons]
        simp only [Option.bind_some, hitem_ok, Option.map_some, hst₂]
  obtain ⟨p₀, hp₀S, hlo₀, hhi₀⟩ := hS_ex 0 le_rfl (Rat.cast_nonneg.mpr hU0)
  let w₀ := wFn p₀.1 p₀.2
  let qs₀ := qsFn p₀.1 p₀.2
  let c₀ := lastOf p₀
  let rad₀ : ℚ := (2 : ℚ) ^ (-(w₀.length : ℤ))
  let a₀ := max (0 : ℚ) (c₀ - rad₀)
  let b₀ := rightOf p₀
  let y₀ := qs₀.getD (tolIdx + 6) 0
  let it₀ := encodeChainItem a₀ b₀ w₀ y₀
  have hcr₀_lo : c₀ - rad₀ < 0 := by rw [← Rat.cast_lt (K := ℝ)]; push_cast [c₀, rad₀]; exact hlo₀
  have hcr₀_hi : 0 < c₀ + rad₀ := by rw [← Rat.cast_lt (K := ℝ)]; push_cast [c₀, rad₀]; exact hhi₀
  have ha₀_eq : a₀ = 0 := max_eq_left hcr₀_lo.le
  have hb₀_nonneg : 0 ≤ b₀ := le_min hU0 hcr₀_hi.le
  have hb₀_le_U : b₀ ≤ U := min_le_left _ _
  have hit₀_ok : ∀ cur : ℚ, 0 ≤ cur →
      checkChainItem M₀ tolIdx U cur it₀ = some (max cur b₀, y₀) := by
    intro cur hcur0
    have ha_dec : decodeRatStd it₀.unpair.1.unpair.1 = a₀ := by
      simp [it₀, encodeChainItem, Nat.unpair_pair, decodeRatStd_encode]
    have hb_dec : decodeRatStd it₀.unpair.1.unpair.2 = b₀ := by
      simp [it₀, encodeChainItem, Nat.unpair_pair, decodeRatStd_encode]
    have hw_dec : decRatList it₀.unpair.2.unpair.1 = w₀ := by
      simp [it₀, encodeChainItem, Nat.unpair_pair, decRatList_encRatList]
    have hy_dec : decodeRatStd it₀.unpair.2.unpair.2 = y₀ := by
      simp [it₀, encodeChainItem, Nat.unpair_pair, decodeRatStd_encode]
    have hc_eq : w₀.getD (w₀.length - 1) 0 = c₀ := by
      have hwpos' := hwpos p₀.1 p₀.2
      have hlt' : (wFn p₀.1 p₀.2).length - 1 < (wFn p₀.1 p₀.2).length := by omega
      simp [c₀, lastOf, w₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
    dsimp only [checkChainItem]
    rw [ha_dec, hb_dec, hw_dec, hy_dec, hc_eq]
    have hca₀ : c₀ - (2 : ℚ) ^ (-(w₀.length : ℤ)) ≤ a₀ := le_max_right _ _
    have hbc₀ : b₀ ≤ c₀ + (2 : ℚ) ^ (-(w₀.length : ℤ)) := min_le_right _ _
    have hc1 : (decide (0 ≤ a₀) && decide (a₀ ≤ cur) && decide (a₀ ≤ b₀) && decide (b₀ ≤ U) &&
        decide (0 < w₀.length) && isEffPrefixBool w₀ &&
        decide (c₀ - (2 : ℚ) ^ (-(w₀.length : ℤ)) ≤ a₀) &&
        decide (b₀ ≤ c₀ + (2 : ℚ) ^ (-(w₀.length : ℤ)))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨ha₀_eq.ge, ha₀_eq ▸ hcur0⟩, ha₀_eq ▸ hb₀_nonneg⟩, hb₀_le_U⟩, hwpos p₀.1 p₀.2⟩,
        hweff p₀.1 p₀.2⟩, hca₀⟩, hbc₀⟩
    rw [hc1, Bool.cond_true]
    rw [hev p₀.1 p₀.2]; dsimp only
    have hc2 : (isEffPrefixBool qs₀ && checkCanonicalRatPrefix M₀ w₀ (tolIdx + 7) &&
        decide (qs₀.getD (tolIdx + 6) 0 ≤ y₀) &&
        decide (y₀ ≤ qs₀.getD (tolIdx + 6) 0)) = true := by
      have hqs₀_eff : isEffPrefixBool qs₀ = true := heff p₀.1 p₀.2
      have hqs₀_can : checkCanonicalRatPrefix M₀ w₀ (tolIdx + 7) = true := hcan p₀.1 p₀.2
      simp [hqs₀_eff, hqs₀_can, y₀]
    rw [hc2]; simp
  have hit₀_zero : checkChainItem M₀ tolIdx U 0 it₀ = some (b₀, y₀) := by
    rw [hit₀_ok 0 le_rfl, max_eq_right hb₀_nonneg]
  have hit₀_b₀ : checkChainItem M₀ tolIdx U b₀ it₀ = some (b₀, y₀) := by
    rw [hit₀_ok b₀ hb₀_nonneg, max_self]
  obtain ⟨tail, stFin, htail_rec, hUfin⟩ :=
    hgreedy T.card b₀ (Finset.card_filter_le _ _) hb₀_nonneg hb₀_le_U
  let items := it₀ :: tail
  have hfold_cons : ∀ (k : ℕ) (acc0 : Option (ℚ × ℚ)),
      foldChain M₀ tolIdx U (it₀ :: tail) acc0 (k + 1) =
        foldChain M₀ tolIdx U tail
          (acc0.bind fun st ↦ (checkChainItem M₀ tolIdx U st.1 it₀).map fun nxt ↦
            (nxt.1, max st.2 nxt.2)) k := by
    intro k acc0
    induction k with
    | zero => rfl
    | succ n ihn =>
      change (foldChain M₀ tolIdx U (it₀ :: tail) acc0 (n + 1)).bind _ = _
      rw [ihn]
      rfl
  obtain ⟨st₂, hst₂, hst₂_fst⟩ :=
    foldChain_some_of_some (m₂ := y₀) htail_rec
  refine ⟨@Encodable.encode (List ℕ) Primcodable.toEncodable items, st₂.2, ?_⟩
  dsimp only [checkChainCode, checkChainInit]
  rw [Denumerable.ofNat_encode items]
  simp only [items, List.head?_cons, Option.bind_some, hit₀_zero, List.length_cons]
  rw [hfold_cons]
  simp only [Option.bind_some, hit₀_b₀, Option.map_some, max_self, hst₂]
  have hU₂ : U ≤ st₂.1 := hst₂_fst ▸ hUfin
  simp [hU₂]

/-- Property (A) for a Type-2 Turing machine $M$ computing
$\tilde{f}(x) = \max \{ f(y) : y \in [0, x] \}$ on $[0, \beta)$: for every $x \in [0, \beta)$,
every rational $q > \beta$, every effective approximation $p$ of $x$, and every
$n \in \mathbb{N}$, if $M^{(q, q, \dots)}$ halts with tolerance $2^{-n}$ returning $r$ and $M^p$
halts with tolerance $2^{-n}$ returning $r_x$, then $r > r_x - 2^{-(n - 1)}$. -/
def Type2MonotonizationPropertyA (M : TauCeti.Oracle.Single.Code) (β : ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ Set.Ico 0 β → ∀ ⦃q : ℚ⦄, β < (q : ℝ) →
    ∀ ⦃p : ℕ → ℚ⦄, IsEffectiveApprox p →
      Filter.Tendsto (fun k ↦ (p k : ℝ)) Filter.atTop (𝓝 x) →
      ∀ (n : ℕ) (r r_x : ℚ),
        Type2HaltsWithTol M (fun _ ↦ q) n r →
        Type2HaltsWithTol M p n r_x →
        (r_x : ℝ) - (2 : ℝ) ^ (-((n : ℤ) - 1)) < (r : ℝ)

private def stepMonHi (M₀ : Code) (tolIdx : ℕ) (A B : ℚ) (codeA codeB : ℕ) : Option ℚ :=
  Option.casesOn (checkChainCode M₀ tolIdx A codeA) (none : Option ℚ) fun lo ↦
    Option.casesOn (checkChainCode M₀ tolIdx B codeB) (none : Option ℚ) fun hi ↦
      bif decide (hi - lo < (2 : ℚ) ^ (-((tolIdx : ℤ) + 3))) then some hi else none

private lemma computable_stepMonHi (M₀ : Code) :
    Computable fun p : (ℕ × ℚ × ℚ) × (ℕ × ℕ) ↦
      stepMonHi M₀ p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 := by
  let P := (ℕ × ℚ × ℚ) × (ℕ × ℕ)
  have htol : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hA : Computable fun p : P ↦ p.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hB : Computable fun p : P ↦ p.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hcA : Computable fun p : P ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hcB : Computable fun p : P ↦ p.2.2 := Computable.snd.comp Computable.snd
  have hchkA := (computable_checkChainCode M₀).comp ((htol.pair hA).pair hcA)
  have hchkB := (computable_checkChainCode M₀).comp ((htol.pair hB).pair hcB)
  have htolQ : Computable fun p : P ↦ (2 : ℚ) ^ (-((p.1.1 : ℤ) + 3)) :=
    computable_rat_pow2_neg.comp
      (primrec_int_add.to_comp.comp (primrec_int_ofNat.to_comp.comp htol) (Computable.const 3))
  let hiFn : P × ℚ → ℚ → Option ℚ := fun q hi ↦
    bif decide (hi - q.2 < (2 : ℚ) ^ (-((q.1.1.1 : ℤ) + 3))) then some hi else none
  have hhiFn : Computable₂ hiFn :=
    Computable₂.mk <| Computable.cond
      (computable_ratLt_bool.comp
        (computable_rat_sub.comp Computable.snd (Computable.snd.comp Computable.fst))
        (htolQ.comp (Computable.fst.comp Computable.fst)))
      (Primrec.option_some.to_comp.comp Computable.snd)
      (Computable.const (none : Option ℚ))
  let midFn : P → ℚ → Option ℚ := fun p lo ↦
    (checkChainCode M₀ p.1.1 p.1.2.2 p.2.2).bind (hiFn (p, lo))
  have hmid : Computable₂ midFn :=
    Computable₂.mk <| (Computable.option_bind (hchkB.comp Computable.fst) hhiFn).of_eq
      fun _ ↦ rfl
  refine (Computable.option_bind hchkA hmid).of_eq fun p ↦ ?_
  dsimp only [stepMonHi, midFn]
  cases hA' : checkChainCode M₀ p.1.1 p.1.2.1 p.2.1 with
  | none => rfl
  | some lo =>
    simp only [Option.bind_some]
    cases checkChainCode M₀ p.1.1 p.1.2.2 p.2.2 <;> rfl

private def stepMon (M₀ : Code) (pref : List ℚ) (tolIdx : ℕ) : Option ℚ :=
  let L₁ := pref.length.unpair.1
  let codeA := pref.length.unpair.2.unpair.1
  let codeB := pref.length.unpair.2.unpair.2
  let sub := pref.take L₁
  bif decide (2 ≤ L₁) && decide (L₁ ≤ pref.length) && isEffPrefixBool sub then
    let c := sub.getD (L₁ - 1) 0
    let rad := (2 : ℚ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1)
    let A := max (0 : ℚ) (c - rad)
    let B := c + rad
    bif decide (0 ≤ B) then stepMonHi M₀ tolIdx A B codeA codeB else none
  else none

private def stepMonCall (M₀ : Code) (p : List ℚ × ℕ) : Option ℚ :=
  let L₁ := p.1.length.unpair.1
  let sub := p.1.take L₁
  let c := sub.getD (L₁ - 1) 0
  let rad := (2 : ℚ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1)
  stepMonHi M₀ p.2 (max (0 : ℚ) (c - rad)) (c + rad)
    p.1.length.unpair.2.unpair.1 p.1.length.unpair.2.unpair.2

private lemma computable_stepMonCall (M₀ : Code) : Computable (stepMonCall M₀) := by
  let P := List ℚ × ℕ
  have hpref : Computable fun p : P ↦ p.1 := Computable.fst
  have htol : Computable fun p : P ↦ p.2 := Computable.snd
  have hs : Computable fun p : P ↦ p.1.length := Computable.list_length.comp hpref
  have hL₁ : Computable fun p : P ↦ p.1.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hs)
  have hcodeA : Computable fun p : P ↦ p.1.length.unpair.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp hs)))
  have hcodeB : Computable fun p : P ↦ p.1.length.unpair.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp hs)))
  have hsub : Computable fun p : P ↦ p.1.take p.1.length.unpair.1 :=
    Primrec.list_take.to_comp.comp hL₁ hpref
  have hc : Computable fun p : P ↦
      (p.1.take p.1.length.unpair.1).getD (p.1.length.unpair.1 - 1) 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp hsub
      (Primrec.nat_sub.to_comp.comp hL₁ (Computable.const 1))
  have hrad : Computable fun p : P ↦ (2 : ℚ) ^ (-((p.1.length.unpair.1 - 1 : ℕ) : ℤ) + 1) :=
    computable_rat_zpow.comp (Computable.const (2 : ℚ))
      (primrec_int_add.to_comp.comp
        (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp
          (Primrec.nat_sub.to_comp.comp hL₁ (Computable.const 1))))
        (Computable.const 1))
  have hA := computable_ratMax.comp (Computable.const (0 : ℚ)) (computable_rat_sub.comp hc hrad)
  have hB := computable_rat_add.comp hc hrad
  exact ((computable_stepMonHi M₀).comp
    ((htol.pair (hA.pair hB)).pair (hcodeA.pair hcodeB))).of_eq fun _ ↦ rfl

private lemma computable_stepMon (M₀ : Code) : Computable₂ (stepMon M₀) := by
  let P := List ℚ × ℕ
  have hpref : Computable fun p : P ↦ p.1 := Computable.fst
  have hs : Computable fun p : P ↦ p.1.length := Computable.list_length.comp hpref
  have hL₁ : Computable fun p : P ↦ p.1.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hs)
  have hsub : Computable fun p : P ↦ p.1.take p.1.length.unpair.1 :=
    Primrec.list_take.to_comp.comp hL₁ hpref
  have hc : Computable fun p : P ↦
      (p.1.take p.1.length.unpair.1).getD (p.1.length.unpair.1 - 1) 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp hsub
      (Primrec.nat_sub.to_comp.comp hL₁ (Computable.const 1))
  have hrad : Computable fun p : P ↦ (2 : ℚ) ^ (-((p.1.length.unpair.1 - 1 : ℕ) : ℤ) + 1) :=
    computable_rat_zpow.comp (Computable.const (2 : ℚ))
      (primrec_int_add.to_comp.comp
        (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp
          (Primrec.nat_sub.to_comp.comp hL₁ (Computable.const 1))))
        (Computable.const 1))
  have hB := computable_rat_add.comp hc hrad
  have hband : Computable₂ (fun a b : Bool ↦ a && b) := Primrec.and.to_comp
  have hcond1 := hband.comp
    (hband.comp
      (Primrec.nat_le.decide.to_comp.comp (Computable.const 2) hL₁)
      (Primrec.nat_le.decide.to_comp.comp hL₁ hs))
    (computable_isEffPrefixBool.comp hsub)
  have hinner := Computable.cond (computable_ratLe_bool.comp (Computable.const 0) hB)
    (computable_stepMonCall M₀) (Computable.const (none : Option ℚ))
  exact Computable₂.mk <|
    (Computable.cond hcond1 hinner (Computable.const (none : Option ℚ))).of_eq fun _ ↦ rfl

/-- For any $\mathbb{R}$-translation function $f$ from $\beta$ to $\alpha$, there exists a Type-2
oracle machine $M$ computing $\tilde{f}(x) = \max \{ f(y) : y \in [0, x] \}$ on $[0, \beta)$ that
satisfies Property (A). -/
theorem exists_code_monotonizeR_propertyA {f : ℝ → ℝ} {β α : ℝ}
    (hf : IsRTranslationFun f β α) :
    ∃ M : TauCeti.Oracle.Single.Code,
      Type2ComputesOn M (monotonizeR f) (Set.Ico 0 β) ∧
      Type2MonotonizationPropertyA M β := by
  obtain ⟨M₀, hM₀⟩ := isType2ComputableOn_iff.mp hf.computableOn
  have hstep_spec : ∀ {p : ℕ → ℚ} {s tolIdx : ℕ} {hi : ℚ},
      stepMon M₀ ((List.range s).map p) tolIdx = some hi →
      2 ≤ s.unpair.1 ∧ s.unpair.1 ≤ s ∧
        0 ≤ p (s.unpair.1 - 1) + (2 : ℚ) ^ (-((s.unpair.1 - 1 : ℕ) : ℤ) + 1) ∧
        (∀ z : ℝ, 0 ≤ z →
          z ≤ ((p (s.unpair.1 - 1) +
            (2 : ℚ) ^ (-((s.unpair.1 - 1 : ℕ) : ℤ) + 1) : ℚ) : ℝ) →
          z < β → f z < (hi : ℝ) + (2 : ℝ) ^ (-((tolIdx : ℤ) + 5))) ∧
        (((max (0 : ℚ) (p (s.unpair.1 - 1) -
            (2 : ℚ) ^ (-((s.unpair.1 - 1 : ℕ) : ℤ) + 1)) : ℚ) : ℝ) < β →
          ∃ z : ℝ, z ∈ Set.Ico 0 β ∧
            z ≤ ((max (0 : ℚ) (p (s.unpair.1 - 1) -
              (2 : ℚ) ^ (-((s.unpair.1 - 1 : ℕ) : ℤ) + 1)) : ℚ) : ℝ) ∧
            (hi : ℝ) < f z + (2 : ℝ) ^ (-((tolIdx : ℤ) + 3)) +
              (2 : ℝ) ^ (-((tolIdx : ℤ) + 5))) := by
    intro p s tolIdx hi h
    dsimp only [stepMon, stepMonHi] at h
    rw [List.length_map, List.length_range] at h
    set L₁ := s.unpair.1
    set codeA := s.unpair.2.unpair.1
    set codeB := s.unpair.2.unpair.2
    cases h1 : decide (2 ≤ L₁) && decide (L₁ ≤ s) &&
        isEffPrefixBool (((List.range s).map p).take L₁) with
    | false => rw [h1] at h; simp at h
    | true =>
      rw [h1, Bool.cond_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have htake : ((List.range s).map p).take L₁ = (List.range L₁).map p := by
        rw [← List.map_take, List.take_range, min_eq_left h1.1.2]
      have hgetL : (((List.range s).map p).take L₁).getD (L₁ - 1) 0 = p (L₁ - 1) := by
        rw [htake, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; omega),
          List.getElem_map, List.getElem_range, Option.getD_some]
      rw [hgetL] at h
      set rad := (2 : ℚ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1)
      set A := max (0 : ℚ) (p (L₁ - 1) - rad)
      set B := p (L₁ - 1) + rad
      cases h2 : decide (0 ≤ B) with
      | false => rw [h2] at h; simp at h
      | true =>
        rw [h2, Bool.cond_true] at h
        have hB0 : 0 ≤ B := decide_eq_true_eq.mp h2
        cases hchkA : checkChainCode M₀ tolIdx A codeA with
        | none => rw [hchkA] at h; simp at h
        | some lo =>
          rw [hchkA] at h; dsimp only at h
          cases hchkB : checkChainCode M₀ tolIdx B codeB with
          | none => rw [hchkB] at h; simp at h
          | some hi' =>
            rw [hchkB] at h; dsimp only at h
            cases h3 : decide (hi' - lo < (2 : ℚ) ^ (-((tolIdx : ℤ) + 3))) with
            | false => rw [h3] at h; simp at h
            | true =>
              rw [h3, Bool.cond_true] at h
              obtain rfl := Option.some.inj h
              have hdiff : (hi' : ℝ) - (lo : ℝ) < (2 : ℝ) ^ (-((tolIdx : ℤ) + 3)) := by
                have hr := Rat.cast_lt (K := ℝ).mpr (decide_eq_true_eq.mp h3)
                push_cast at hr; exact hr
              obtain ⟨hcovB, _⟩ := checkChainCode_spec hM₀ hchkB
              obtain ⟨_, hwitA⟩ := checkChainCode_spec hM₀ hchkA
              refine ⟨h1.1.1, h1.1.2, hB0, hcovB, fun hAβ ↦ ?_⟩
              obtain ⟨z, hz, hzA, hlo_lt⟩ := hwitA hAβ
              exact ⟨z, hz, hzA, by linarith⟩
  let P : (ℕ → ℚ) → Prop := fun p ↦
    ∃ x ∈ Set.Ico 0 β, IsEffectiveApprox p ∧ Filter.Tendsto (fun k ↦ (p k : ℝ)) Filter.atTop (𝓝 x)
  have hdom : ∀ ⦃p : ℕ → ℚ⦄, P p → ∀ tolIdx : ℕ,
      ∃ s : ℕ, (stepMon M₀ ((List.range s).map p) tolIdx).isSome := by
    rintro p ⟨x, hx, hpeff, hptend⟩ tolIdx
    set err : ℝ := (2 : ℝ) ^ (-((tolIdx : ℤ) + 5))
    have hcont := (hf.computableOn.continuousOn x hx).tendsto
    rw [Metric.tendsto_nhdsWithin_nhds] at hcont
    obtain ⟨δ, hδ, hδ_spec⟩ := hcont err (by positivity)
    have hrad_tend :
        Filter.Tendsto (fun L : ℕ ↦ (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ) + 1)) Filter.atTop (𝓝 0) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 2]
      refine tendsto_two_zpow_neg.congr fun k ↦ ?_
      congr 1; omega
    have hp_shift : Filter.Tendsto (fun L : ℕ ↦ (p (L - 1) : ℝ)) Filter.atTop (𝓝 x) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      exact hptend.congr fun k ↦ by simp
    have hB_tend : Filter.Tendsto
        (fun L : ℕ ↦ (p (L - 1) : ℝ) + (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ) + 1))
        Filter.atTop (𝓝 x) := by
      simpa only [add_zero] using hp_shift.add hrad_tend
    have hA_tend : Filter.Tendsto
        (fun L : ℕ ↦ (p (L - 1) : ℝ) - (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ) + 1))
        Filter.atTop (𝓝 x) := by
      simpa only [sub_zero] using hp_shift.sub hrad_tend
    have hB_ev : ∀ᶠ L : ℕ in Filter.atTop,
        (p (L - 1) : ℝ) + (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ) + 1) < min β (x + δ) :=
      hB_tend.eventually (gt_mem_nhds (lt_min hx.2 (lt_add_of_pos_right x hδ)))
    have hA_ev : ∀ᶠ L : ℕ in Filter.atTop,
        x - δ < (p (L - 1) : ℝ) - (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ) + 1) :=
      hA_tend.eventually (lt_mem_nhds (sub_lt_self x hδ))
    rw [Filter.eventually_atTop] at hB_ev hA_ev
    obtain ⟨LB, hLB⟩ := hB_ev
    obtain ⟨LA, hLA⟩ := hA_ev
    let L₁ := max LB LA + 2
    have hL₁_B := hLB L₁ (by omega)
    have hL₁_A := hLA L₁ (by omega)
    let rad : ℚ := (2 : ℚ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1)
    let A : ℚ := max (0 : ℚ) (p (L₁ - 1) - rad)
    let B : ℚ := p (L₁ - 1) + rad
    have hB_real : (B : ℝ) = (p (L₁ - 1) : ℝ) + (2 : ℝ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1) := by
      push_cast [B, rad]; rfl
    have hB_lt : (B : ℝ) < min β (x + δ) := hB_real ▸ hL₁_B
    have hBβ : (B : ℝ) < β := hB_lt.trans_le (min_le_left _ _)
    have hBxδ : (B : ℝ) - x < δ := by linarith [hB_lt.trans_le (min_le_right _ _)]
    have hxB : x < (B : ℝ) := by
      have hdist := hpeff.abs_sub_lt hptend (L₁ - 1)
      rw [abs_lt] at hdist
      have hpow : (2 : ℝ) ^ (-(((L₁ - 1 : ℕ) : ℤ) - 1)) ≤
          (2 : ℝ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith [hB_real]
    have hA_le_x : (A : ℝ) ≤ x := by
      have hdist := hpeff.abs_sub_lt hptend (L₁ - 1)
      rw [abs_lt] at hdist
      have hpow : (2 : ℝ) ^ (-(((L₁ - 1 : ℕ) : ℤ) - 1)) ≤
          (2 : ℝ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      push_cast [A, rad]
      exact max_le hx.1 (by linarith)
    have hAxδ : x - (A : ℝ) < δ := by
      have hsub : (p (L₁ - 1) : ℝ) - (2 : ℝ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1) ≤ (A : ℝ) := by
        push_cast [A, rad]; exact le_max_right _ _
      linarith [hL₁_A]
    have hA0 : 0 ≤ A := le_max_left _ _
    have hAβ : (A : ℝ) < β := hA_le_x.trans_lt hx.2
    have hB0 : 0 ≤ B := Rat.cast_nonneg (K := ℝ).mp (hx.1.trans hxB.le)
    obtain ⟨codeA, lo, hchkA⟩ := exists_chain_of_cover hM₀ (tolIdx := tolIdx) hA0 hAβ
    obtain ⟨codeB, hi, hchkB⟩ := exists_chain_of_cover hM₀ (tolIdx := tolIdx) hB0 hBβ
    obtain ⟨hcovA, _⟩ := checkChainCode_spec hM₀ hchkA
    obtain ⟨_, hwitB⟩ := checkChainCode_spec hM₀ hchkB
    obtain ⟨zB, hzB, hzBB, hhi_lt⟩ := hwitB hBβ
    have hfzB_le : f zB ≤ monotonizeR f (A : ℝ) + 2 * err := by
      rcases le_or_gt zB (A : ℝ) with hzA | hAz
      · obtain ⟨y, hy, hsup, hmax⟩ :=
          monotonizeR_exists_max hf.computableOn.continuousOn ⟨Rat.cast_nonneg.mpr hA0, hAβ⟩
        have h1 : f zB ≤ monotonizeR f (A : ℝ) := hsup ▸ hmax zB ⟨hzB.1, hzA⟩
        linarith [(by positivity : 0 < err)]
      · have hdB : |zB - x| < δ := by rw [abs_lt]; exact ⟨by linarith, by linarith⟩
        have hdA : |(A : ℝ) - x| < δ := by
          rw [abs_of_nonpos (sub_nonpos.mpr hA_le_x), neg_sub]; exact hAxδ
        have hfB := hδ_spec hzB hdB
        have hfA := hδ_spec ⟨Rat.cast_nonneg.mpr hA0, hAβ⟩ hdA
        rw [Real.dist_eq, abs_lt] at hfB hfA
        obtain ⟨y, hy, hsup, hmax⟩ :=
          monotonizeR_exists_max hf.computableOn.continuousOn ⟨Rat.cast_nonneg.mpr hA0, hAβ⟩
        have hfA_le : f (A : ℝ) ≤ monotonizeR f (A : ℝ) :=
          hsup ▸ hmax (A : ℝ) ⟨Rat.cast_nonneg.mpr hA0, le_rfl⟩
        linarith
    obtain ⟨yA, hyA, hsupA, _⟩ :=
      monotonizeR_exists_max hf.computableOn.continuousOn ⟨Rat.cast_nonneg.mpr hA0, hAβ⟩
    have hmonA_lt : monotonizeR f (A : ℝ) < (lo : ℝ) + err := by
      rw [hsupA]
      exact hcovA yA hyA.1 hyA.2 (hyA.2.trans_lt hAβ)
    have hdiff_real : (hi : ℝ) - (lo : ℝ) < (2 : ℝ) ^ (-((tolIdx : ℤ) + 3)) := by
      have h4err : 4 * err = (2 : ℝ) ^ (-((tolIdx : ℤ) + 3)) := by
        dsimp only [err]
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        ring_nf
      linarith
    have hdiff_rat : hi - lo < (2 : ℚ) ^ (-((tolIdx : ℤ) + 3)) := by
      rw [← Rat.cast_lt (K := ℝ)]; push_cast; exact hdiff_real
    let s := Nat.pair L₁ (Nat.pair codeA codeB)
    have hL₁_le_s : L₁ ≤ s := Nat.left_le_pair L₁ _
    have htake : ((List.range s).map p).take L₁ = (List.range L₁).map p := by
      rw [← List.map_take, List.take_range, min_eq_left hL₁_le_s]
    have hweff : isEffPrefixBool ((List.range L₁).map p) = true := by
      refine (isEffPrefixBool_eq_true_iff ((List.range L₁).map p)).mpr
        ⟨by simp [L₁], fun i hi' ↦ ?_⟩
      simp only [List.length_map, List.length_range] at hi'
      simp only [List.getElem_map, List.getElem_range]
      have hr := (isEffectiveApprox_iff.mp hpeff) i
      rw [abs_sub_comm] at hr
      exact Rat.cast_lt (K := ℝ).mp (by push_cast; exact hr)
    have hgetL : ((List.range L₁).map p).getD (L₁ - 1) 0 = p (L₁ - 1) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; omega),
        List.getElem_map, List.getElem_range, Option.getD_some]
    refine ⟨s, ?_⟩
    dsimp only [stepMon, stepMonHi]
    rw [List.length_map, List.length_range]
    simp only [s, Nat.unpair_pair, htake, show 2 ≤ L₁ by omega, hL₁_le_s, hweff, decide_true,
      Bool.and_self, Bool.cond_true, hgetL]
    have hA_eq : max (0 : ℚ) (p (L₁ - 1) - (2 : ℚ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1)) = A := rfl
    have hB_eq : p (L₁ - 1) + (2 : ℚ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1) = B := rfl
    rw [hA_eq, hB_eq, decide_eq_true hB0, Bool.cond_true, hchkA, hchkB]
    change (bif decide (hi - lo < (2 : ℚ) ^ (-((tolIdx : ℤ) + 3))) then some hi else none).isSome
      = true
    rw [decide_eq_true hdiff_rat]
    rfl
  obtain ⟨M, hM_dom, hM_univ⟩ :=
    exists_code_of_computable_option_universal (computable_stepMon M₀) hdom
  have hcomp_M : Type2ComputesOn M (monotonizeR f) (Set.Ico 0 β) := by
    rw [type2ComputesOn_iff]
    intro x hx p hpeff hptend
    choose q hq_mem hq_step using hM_dom ⟨x, hx, hpeff, hptend⟩
    have hq_dist : ∀ tolIdx : ℕ, |(q tolIdx : ℝ) - monotonizeR f x| <
        (2 : ℝ) ^ (-((tolIdx : ℤ) + 2)) := fun tolIdx ↦ by
      obtain ⟨s, hs⟩ := hq_step tolIdx
      obtain ⟨_, _, _, hcovB, hwitA⟩ := hstep_spec hs
      set L₁ := s.unpair.1
      set rad := (2 : ℚ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1)
      set A := max (0 : ℚ) (p (L₁ - 1) - rad)
      set B := p (L₁ - 1) + rad
      have hdist_p := hpeff.abs_sub_lt hptend (L₁ - 1); rw [abs_lt] at hdist_p
      have hpow : (2 : ℝ) ^ (-(((L₁ - 1 : ℕ) : ℤ) - 1)) ≤
          (2 : ℝ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hxB : x ≤ (B : ℝ) := by push_cast [B, rad]; linarith
      have hAx : (A : ℝ) ≤ x := by push_cast [A, rad]; exact max_le hx.1 (by linarith)
      obtain ⟨y, hy, hsup, _⟩ := monotonizeR_exists_max hf.computableOn.continuousOn hx
      have hupper : monotonizeR f x < (q tolIdx : ℝ) + (2 : ℝ) ^ (-((tolIdx : ℤ) + 5)) := by
        rw [hsup]; exact hcovB y hy.1 (hy.2.trans hxB) (hy.2.trans_lt hx.2)
      obtain ⟨z, hz, hzA, hlower⟩ := hwitA (hAx.trans_lt hx.2)
      obtain ⟨yx, hyx, hsupx, hmaxx⟩ := monotonizeR_exists_max hf.computableOn.continuousOn hx
      have hfz_le : f z ≤ monotonizeR f x := hsupx ▸ hmaxx z ⟨hz.1, hzA.trans hAx⟩
      have hp1 : (2 : ℝ) ^ (-((tolIdx : ℤ) + 5)) ≤ (2 : ℝ) ^ (-((tolIdx : ℤ) + 3)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hpow2 : (2 : ℝ) ^ (-((tolIdx : ℤ) + 2)) =
          (2 : ℝ) ^ (-((tolIdx : ℤ) + 3)) + (2 : ℝ) ^ (-((tolIdx : ℤ) + 3)) := by
        rw [two_zpow_neg_eq_double' ((tolIdx : ℤ) + 2),
          show -(((tolIdx : ℤ) + 2) + 1) = -((tolIdx : ℤ) + 3) by omega, two_mul]
      rw [abs_lt]; constructor <;> linarith
    refine ⟨q, isEffectiveApprox_iff.mpr fun m ↦ ?_,
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, hq_mem⟩
    · have h1 := hq_dist m; have h2 := hq_dist (m + 1)
      have htri := abs_sub_le (q m : ℝ) (monotonizeR f x) (q (m + 1) : ℝ)
      rw [abs_sub_comm (monotonizeR f x) (q (m + 1) : ℝ)] at htri
      have hp1 : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hp2 : (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℤ) + 2)) < (2 : ℝ) ^ (-((m : ℤ) + 1)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (-(m : ℤ)) =
          (2 : ℝ) ^ (-((m : ℤ) + 1)) + (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
        rw [two_zpow_neg_eq_double' m, two_mul]
      linarith
    · obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε)).exists
      refine ⟨N, fun m hm ↦ ?_⟩; rw [Real.dist_eq]
      linarith [hq_dist m,
        (zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (by omega : -((m : ℤ) + 2) ≤ -(N : ℤ)))]
  refine ⟨M, hcomp_M, fun x hx q hqβ p hpeff hptend n r r_x hr hrx ↦ ?_⟩
  rw [type2HaltsWithTol_iff] at hr
  obtain ⟨-, qSeq, _, hqmem_q, rfl⟩ := hr
  obtain ⟨s, hstep_q⟩ := hM_univ (fun _ ↦ q) (n + 1) (qSeq (n + 1)) (hqmem_q (n + 1) le_rfl)
  obtain ⟨_, _, _, hcovB, _⟩ := hstep_spec hstep_q
  set L₁ := s.unpair.1
  have hrad_pos : (0 : ℝ) < (2 : ℝ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1) := by positivity
  have hxB : x ≤ ((q + (2 : ℚ) ^ (-((L₁ - 1 : ℕ) : ℤ) + 1) : ℚ) : ℝ) := by
    push_cast; linarith [hx.2]
  obtain ⟨y, hy, hsup, _⟩ := monotonizeR_exists_max hf.computableOn.continuousOn hx
  have hmon_le :
      monotonizeR f x ≤ (qSeq (n + 1) : ℝ) + (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) + 5)) := by
    rw [hsup]; exact (hcovB y hy.1 (hy.2.trans hxB) (hy.2.trans_lt hx.2)).le
  have hrx_dist := Type2HaltsWithTol.dist_lt hcomp_M hx hptend hrx; rw [abs_lt] at hrx_dist
  have hp1 : (2 : ℝ) ^ (-((n : ℤ) + 1 + 5)) + (2 : ℝ) ^ (-(n : ℤ)) <
      (2 : ℝ) ^ (-((n : ℤ) - 1)) := by
    have ha : (2 : ℝ) ^ (-((n : ℤ) + 1 + 5)) < (2 : ℝ) ^ (-(n : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hb : (2 : ℝ) ^ (-(n : ℤ)) + (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-((n : ℤ) - 1)) := by
      rw [two_zpow_neg_eq_double' ((n : ℤ) - 1),
        show -(((n : ℤ) - 1) + 1) = -(n : ℤ) by omega, two_mul]
    linarith
  simp only [Nat.cast_add, Nat.cast_one] at hmon_le; linarith

/-- Whenever $0 < \beta$ and $f$ is an $\mathbb{R}$-translation function from $\beta$ to $\alpha$,
its running supremum `monotonizeR f` is also an $\mathbb{R}$-translation function from $\beta$ to
$\alpha$. -/
theorem monotonizeR_isRTranslationFun {f : ℝ → ℝ} {β α : ℝ} (hβ : 0 < β)
    (hf : IsRTranslationFun f β α) :
    IsRTranslationFun (monotonizeR f) β α := by
  obtain ⟨M, hM, _⟩ := exists_code_monotonizeR_propertyA hf
  exact monotonizeR_isRTranslationFun_of_computableOn hβ hf (isType2ComputableOn_iff.mpr ⟨M, hM⟩)

/-- Whenever $0 < \beta$ and $f$ is a $K$-Lipschitz $\mathbb{R}$-translation function from $\beta$
to $\alpha$, `monotonizeR f` is a $K$-Lipschitz $\mathbb{R}$-translation function from $\beta$ to
$\alpha$ that is monotone nondecreasing on $[0, \beta)$. -/
theorem monotonizeR_lipschitz {f : ℝ → ℝ} {β α : ℝ} {K : NNReal}
    (hβ : 0 < β) (hf : IsRTranslationFun f β α) (hlip : LipschitzWith K f) :
    LipschitzWith K (monotonizeR f) ∧ IsRTranslationFun (monotonizeR f) β α ∧
      MonotoneOn (monotonizeR f) (Set.Ico 0 β) :=
  ⟨monotonizeR_lipschitzWith hlip, monotonizeR_isRTranslationFun hβ hf,
    monotonizeR_monotone hf.computableOn.continuousOn⟩

/-- Boundary counterexample at $\beta = 0$: for $f(x) = 1$ ($x < 0$) and $f(x) = 0$ ($x \ge 0$),
$f$ is an $\mathbb{R}$-translation function from $0$ to $1$ ($[0, 0) = \emptyset$), whereas
`monotonizeR f` equals $0$ on $(-\infty, 0]$ and therefore fails to converge to $1$ from the left
at $0$. -/
theorem counterexample_monotonizeR_at_zero :
    ∃ f : ℝ → ℝ, IsRTranslationFun f 0 1 ∧ ¬ IsRTranslationFun (monotonizeR f) 0 1 := by
  let f : ℝ → ℝ := fun x ↦ if x < 0 then 1 else 0
  have hf_comp : IsType2ComputableOn f (Set.Ico 0 0) :=
    isType2ComputableOn_iff.mpr ⟨Code.zero, type2ComputesOn_iff.mpr fun _ hx ↦
      False.elim ((lt_irrefl (0 : ℝ)) (hx.1.trans_lt hx.2))⟩
  have hf_maps : Set.MapsTo f (Set.Ico 0 0) (Set.Ico 0 1) :=
    fun _ hx ↦ False.elim ((lt_irrefl (0 : ℝ)) (hx.1.trans_lt hx.2))
  have hf_tend : Filter.Tendsto f (nhdsWithin 0 (Set.Iio 0)) (𝓝 1) :=
    tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : x < 0) ↦ by
      simp [f, hx])
  refine ⟨f, isRTranslationFun_iff.mpr ⟨hf_comp, hf_maps, hf_tend⟩, fun hmon ↦ ?_⟩
  have hm_tend : Filter.Tendsto (monotonizeR f) (nhdsWithin 0 (Set.Iio 0)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : x < 0) ↦ by
      rw [monotonizeR_of_nonpos hx.le]; simp [f])
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Iio 0)) := Filter.neBot_iff.mpr fun hs ↦ by
    have hmem : (∅ : Set ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) := by
      rw [hs]; exact Filter.empty_mem_iff_bot.mpr rfl
    rw [mem_nhdsWithin] at hmem; obtain ⟨u, hu_open, h0u, hu_sub⟩ := hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu_open 0 h0u
    let r : ℝ := -Min.min (δ / 2) 1
    have hr_pos : 0 < Min.min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
    exact Set.notMem_empty r (hu_sub ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)), neg_lt_zero.mpr hr_pos⟩)
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique hmon.tendsto hm_tend
  norm_num at h01

/-- Real Solovay reducibility $\alpha \le_{\mathrm{S}}^{\mathbb{R}} \beta$ holds if and only if it
is witnessed by an $\mathbb{R}$-translation function that is monotone nondecreasing on
$[0, \beta)$. -/
theorem realSolovayReducible_iff_monotone (α β : ℝ) :
    RealSolovayReducible α β ↔
      ∃ f : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K f) ∧
        IsRTranslationFun f β α ∧ MonotoneOn f (Set.Ico 0 β) := by
  rw [realSolovayReducible_iff]
  refine ⟨?_, fun ⟨f, hlip, hf, _⟩ ↦ ⟨f, hlip, hf⟩⟩
  rintro ⟨f, ⟨K, hlip⟩, hf⟩
  rcases le_or_gt β 0 with hβ | hβ
  · refine ⟨f, ⟨K, hlip⟩, hf, fun x hx _ _ _ ↦ ?_⟩; exfalso; linarith [hx.1, hx.2, hβ]
  · obtain ⟨hlip', hf', hmono'⟩ := monotonizeR_lipschitz hβ hf hlip
    exact ⟨monotonizeR f, ⟨K, hlip'⟩, hf', hmono'⟩

end Monotonization

end Papers.arxiv_2410_15563
