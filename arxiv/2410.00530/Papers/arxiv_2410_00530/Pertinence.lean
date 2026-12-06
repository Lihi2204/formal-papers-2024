module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2410_00530.Existence

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Pertinence of Lower Semicontinuity in Supersolutions

This module formalizes Section 3.2 (Example 3.10) of Lê and Tapia-García (`arXiv:2410.00530v1`)
under standard Lean axioms, constructing an everywhere surjective map `ϕ : [0, 1] → [0, 1]` and a
nonnegative function `ψ : [0, 1] → ℝ` with `inf_{[0, 1]} ψ = 0` that fails to be lower
semicontinuous yet satisfies `lam * ψ + G[ψ] ≥ ℓ` everywhere while `T^∞ ψ = 0` fails to solve
`(𝒢_lam)` for any `lam ≥ 0`.

## Main declarations

- `Papers.«arxiv-2410.00530».everywhereSurjectiveIcc`,
  `image_everywhereSurjectiveIcc_of_isOpen_nonempty`: everywhere surjective map `[0, 1] → [0, 1]`.
- `Papers.«arxiv-2410.00530».pertinencePsi`, `isGLB_pertinencePsi`,
  `not_lowerSemicontinuous_pertinencePsi`, `globalSlope_pertinencePsi_zero`,
  `globalSlope_pertinencePsi_of_pos`, `pertinencePsi_supersolution_ineq`,
  `laxOleinikInfty_pertinencePsi_eq_zero`,
  `not_isRealSolution_laxOleinikInfty_pertinencePsi`,
  `pertinence_counterexample`: Example 3.10 showing Theorem 3.6 fails without lower
  semicontinuity of supersolutions.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`), Section 3.2
(`\label{subsec: pertinence}`): Example 3.10 (lines 859–881).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal Cardinal

namespace Papers.arxiv_2410_00530

section PertinenceExample

/-! ### Pertinence of lower semicontinuity in supersolutions -/

private def ratDiffSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, y - x = (q : ℝ)
  iseqv := ⟨fun x ↦ ⟨0, by simp⟩,
    fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩,
    fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by push_cast; linarith⟩⟩

private noncomputable def ratDiffEquivIcc :
    Quotient ratDiffSetoid ≃ Set.Icc (0 : ℝ) 1 := by
  classical
  have hle : #(Quotient ratDiffSetoid) ≤ 𝔠 := Cardinal.mk_quotient_le.trans_eq Cardinal.mk_real
  have hex_q (x : ℝ) : ∃ q : ℚ, x - Quotient.out (Quotient.mk ratDiffSetoid x) = (q : ℝ) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk ratDiffSetoid x))
  let qOf (x : ℝ) : ℚ := Classical.choose (hex_q x)
  let f : ℝ → Quotient ratDiffSetoid × ℚ := fun x ↦ (Quotient.mk ratDiffSetoid x, qOf x)
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have hout : Quotient.out (Quotient.mk ratDiffSetoid x) =
        Quotient.out (Quotient.mk ratDiffSetoid y) := congrArg Quotient.out (congrArg Prod.fst hxy)
    have hq : (qOf x : ℝ) = (qOf y : ℝ) := congrArg (Rat.cast : ℚ → ℝ) (congrArg Prod.snd hxy)
    linarith [Classical.choose_spec (hex_q x), Classical.choose_spec (hex_q y), hout, hq]
  have hprod : 𝔠 ≤ #(Quotient ratDiffSetoid) * ℵ₀ := by
    calc 𝔠 = #ℝ := Cardinal.mk_real.symm
      _ ≤ #(Quotient ratDiffSetoid × ℚ) := Cardinal.mk_le_of_injective hf_inj
      _ = #(Quotient ratDiffSetoid) * ℵ₀ := by simp [Cardinal.mk_prod]
  have hge_aleph0 : ℵ₀ ≤ #(Quotient ratDiffSetoid) := by
    by_contra! hlt
    have hmul_le : #(Quotient ratDiffSetoid) * ℵ₀ ≤ ℵ₀ :=
      (mul_le_mul' hlt.le le_rfl).trans_eq
        (Cardinal.mul_eq_left le_rfl le_rfl Cardinal.aleph0_ne_zero)
    exact not_lt_of_ge (hprod.trans hmul_le) Cardinal.aleph0_lt_continuum
  have hge : 𝔠 ≤ #(Quotient ratDiffSetoid) :=
    hprod.trans_eq (Cardinal.mul_eq_left hge_aleph0 hge_aleph0 Cardinal.aleph0_ne_zero)
  exact Classical.choice (Cardinal.eq.1
    ((le_antisymm hle hge).trans (Cardinal.mk_Icc_real zero_lt_one).symm))

/-- An everywhere surjective map `ϕ : [0, 1] → [0, 1]` constructed via `ℝ ⧸ ℚ`: on every nonempty
open subset `U ⊆ [0, 1]`, `everywhereSurjectiveIcc '' U = univ`. -/
noncomputable def everywhereSurjectiveIcc (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ratDiffEquivIcc (Quotient.mk ratDiffSetoid x.1)

/-- For every nonempty open set `U ⊆ [0, 1]`, `everywhereSurjectiveIcc '' U = univ`
(`ϕ(U) = [0, 1]`). -/
theorem image_everywhereSurjectiveIcc_of_isOpen_nonempty {U : Set (Set.Icc (0 : ℝ) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    everywhereSurjectiveIcc '' U = Set.univ := by
  refine eq_univ_iff_forall.2 fun y ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hex_Ioo : ∃ a b : ℝ, a < b ∧ 0 ≤ a ∧ b ≤ 1 ∧
      ∀ z, a < z → z < b → ∀ hz : z ∈ Set.Icc (0 : ℝ) 1, (⟨z, hz⟩ : Set.Icc (0 : ℝ) 1) ∈ U := by
    rcases lt_or_eq_of_le x₀.2.2 with hx1 | hx1
    · refine ⟨x₀.1, min 1 (x₀.1 + ε), lt_min hx1 (lt_add_of_pos_right _ hε), x₀.2.1,
        min_le_left _ _, fun z hza hzb hz ↦ hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hza)]
      linarith [hzb.trans_le (min_le_right 1 (x₀.1 + ε))]
    · refine ⟨max 0 (1 - ε), 1, max_lt zero_lt_one (sub_lt_self 1 hε), le_max_left _ _, le_rfl,
        fun z hza hzb hz ↦ hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, hx1, Real.dist_eq, abs_of_neg (sub_neg.2 hzb)]
      linarith [(le_max_right 0 (1 - ε)).trans_lt hza]
  obtain ⟨a, b, hab, ha0, hb1, hmemU⟩ := hex_Ioo
  let z₀ : ℝ := Quotient.out (ratDiffEquivIcc.symm y)
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (sub_lt_sub_right hab z₀)
  let z : ℝ := z₀ + (q : ℝ)
  have hza : a < z := by dsimp [z]; linarith
  have hzb : z < b := by dsimp [z]; linarith
  have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hza.le, hzb.le.trans hb1⟩
  have hrel0 : ratDiffSetoid.r z z₀ := ⟨-q, by dsimp [z]; push_cast; ring⟩
  have hrel : Quotient.mk ratDiffSetoid z = ratDiffEquivIcc.symm y :=
    (Quotient.sound hrel0).trans (Quotient.out_eq (ratDiffEquivIcc.symm y))
  exact ⟨⟨z, hzIcc⟩, hmemU z hza hzb hzIcc, by simp [everywhereSurjectiveIcc, hrel]⟩

/-- Restriction surjectivity form of `image_everywhereSurjectiveIcc_of_isOpen_nonempty`. -/
theorem surjective_domRestrict_everywhereSurjectiveIcc {U : Set (Set.Icc (0 : ℝ) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    Function.Surjective (U.domRestrict everywhereSurjectiveIcc) := fun y ↦ by
  obtain ⟨z, hzU, hz_eq⟩ := eq_univ_iff_forall.1
    (image_everywhereSurjectiveIcc_of_isOpen_nonempty hU hne) y
  exact ⟨⟨z, hzU⟩, hz_eq⟩

/-- Non-lower-semicontinuous candidate `ψ : [0, 1] → ℝ` satisfying `ψ(0) = 0` and taking every
value in `(0, 1]` on every nonempty open subset of `(0, 1]` via `everywhereSurjectiveIcc`. -/
noncomputable def pertinencePsi (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  if x.1 = 0 then 0 else
    if (everywhereSurjectiveIcc x).1 = 0 then 1 else (everywhereSurjectiveIcc x).1

theorem pertinencePsi_def (x : Set.Icc (0 : ℝ) 1) :
    pertinencePsi x = if x.1 = 0 then 0 else
      if (everywhereSurjectiveIcc x).1 = 0 then 1 else (everywhereSurjectiveIcc x).1 := by rfl

private lemma pertinencePsi_zero : pertinencePsi ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 := by
  simp [pertinencePsi_def]

private lemma pertinencePsi_pos_of_pos {x : Set.Icc (0 : ℝ) 1} (hx : 0 < x.1) :
    0 < pertinencePsi x := by
  rw [pertinencePsi_def]
  by_cases h0 : (everywhereSurjectiveIcc x).1 = 0
  · simp [hx.ne', h0]
  · simp [hx.ne', h0, lt_of_le_of_ne (everywhereSurjectiveIcc x).2.1 (Ne.symm h0)]

private lemma pertinencePsi_nonneg (x : Set.Icc (0 : ℝ) 1) : 0 ≤ pertinencePsi x := by
  rcases eq_or_lt_of_le x.2.1 with h0 | hpos
  · have hx : x = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext h0.symm
    rw [hx, pertinencePsi_zero]
  · exact (pertinencePsi_pos_of_pos hpos).le

private lemma exists_pertinencePsi_eq_on_open {U : Set (Set.Icc (0 : ℝ) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) (hposU : ∀ z ∈ U, 0 < z.1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : ∃ z ∈ U, pertinencePsi z = t := by
  obtain ⟨z, hzU, hz_eq⟩ := eq_univ_iff_forall.1
    (image_everywhereSurjectiveIcc_of_isOpen_nonempty hU hne) ⟨t, ⟨ht0.le, ht1⟩⟩
  have hval : (everywhereSurjectiveIcc z).1 = t := congrArg Subtype.val hz_eq
  refine ⟨z, hzU, ?_⟩
  simp [pertinencePsi_def, (hposU z hzU).ne', hval, ht0.ne']

/-- `pertinencePsi` has greatest lower bound `0` on `[0, 1]`. -/
theorem isGLB_pertinencePsi : IsGLB (range pertinencePsi) 0 :=
  ⟨by rintro _ ⟨x, rfl⟩; exact pertinencePsi_nonneg x,
    fun b hb ↦ (hb ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩).trans_eq pertinencePsi_zero⟩

private lemma not_lowerSemicontinuousAt_pertinencePsi_of_pos {x : Set.Icc (0 : ℝ) 1}
    (hx : 0 < x.1) : ¬ LowerSemicontinuousAt pertinencePsi x := by
  intro hlsc
  have hψx : 0 < pertinencePsi x := pertinencePsi_pos_of_pos hx
  let a : ℝ := min (pertinencePsi x / 2) (1 / 2)
  have ha_pos : 0 < a := lt_min (half_pos hψx) (by norm_num)
  have ha_lt : a < pertinencePsi x := (min_le_left _ _).trans_lt (half_lt_self hψx)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (lowerSemicontinuousAt_iff.1 hlsc a ha_lt)
  let U : Set (Set.Icc (0 : ℝ) 1) := Metric.ball x δ ∩ {z | 0 < z.1}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_subtype_val)
  have hxU : x ∈ U := ⟨Metric.mem_ball_self hδ, hx⟩
  obtain ⟨z, hzU, hz_eq⟩ := exists_pertinencePsi_eq_on_open hU_open ⟨x, hxU⟩ (fun _ hz ↦ hz.2)
    (half_pos ha_pos) ((half_le_self ha_pos.le).trans ((min_le_right _ _).trans (by norm_num)))
  have hgt : a < pertinencePsi z := hball (Metric.mem_ball.1 hzU.1)
  linarith

/-- `pertinencePsi` is not lower semicontinuous on `[0, 1]`. -/
theorem not_lowerSemicontinuous_pertinencePsi : ¬ LowerSemicontinuous pertinencePsi := fun h ↦
  not_lowerSemicontinuousAt_pertinencePsi_of_pos (x := ⟨1, ⟨zero_le_one, le_rfl⟩⟩) zero_lt_one
    (lowerSemicontinuous_iff.1 h _)

/-- At `0 ∈ [0, 1]`, the global slope of `pertinencePsi` vanishes (`G[ψ](0) = 0`). -/
theorem globalSlope_pertinencePsi_zero :
    globalSlope (fun y ↦ (pertinencePsi y : EReal)) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 :=
  globalSlope_coe_eq_zero_iff.2 fun y ↦ by rw [pertinencePsi_zero]; exact pertinencePsi_nonneg y

/-- At every `x ∈ (0, 1]`, the global slope of `pertinencePsi` is `+∞` (`G[ψ](x) = ⊤`). -/
theorem globalSlope_pertinencePsi_of_pos {x : Set.Icc (0 : ℝ) 1} (hx : 0 < x.1) :
    globalSlope (fun y ↦ (pertinencePsi y : EReal)) x = ⊤ := by
  by_contra hne
  exact not_lowerSemicontinuousAt_pertinencePsi_of_pos hx
    (lowerSemicontinuousAt_of_globalSlope_ne_top hne)

/-- `pertinencePsi` satisfies the pointwise supersolution inequality `lam * ψ + G[ψ] ≥ ℓ` on
`[0, 1]` for every `lam : ℝ` and every `ℓ : [0, 1] → ℝ` with `ℓ(0) ≤ 0`. -/
theorem pertinencePsi_supersolution_ineq (lam : ℝ) {ℓ : Set.Icc (0 : ℝ) 1 → ℝ}
    (hℓ0 : ℓ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ≤ 0) (x : Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (ℓ x) ≤
      ENNReal.ofReal (lam * pertinencePsi x) +
        globalSlope (fun y ↦ (pertinencePsi y : EReal)) x := by
  rcases eq_or_lt_of_le x.2.1 with h0 | hpos
  · have hx : x = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext h0.symm
    rw [hx, ENNReal.ofReal_eq_zero.2 hℓ0]; exact bot_le
  · rw [globalSlope_pertinencePsi_of_pos hpos, add_top]; exact le_top

/-- For every `0 ≤ lam` and nonnegative `ℓ : [0, 1] → ℝ`, the asymptotic Lax–Oleinik envelope of
`pertinencePsi` collapses identically to `0` (`T^∞ ψ = 0`). -/
theorem laxOleinikInfty_pertinencePsi_eq_zero {lam : ℝ} (hlam : 0 ≤ lam)
    {ℓ : Set.Icc (0 : ℝ) 1 → ℝ} (hℓ0 : ∀ x, 0 ≤ ℓ x) :
    laxOleinikInfty lam ℓ pertinencePsi = 0 := by
  set v := laxOleinikInfty lam ℓ pertinencePsi
  have hv_sub : IsRealSubsolution lam ℓ v :=
    isRealSubsolution_laxOleinikInfty_of_isGLB hlam hℓ0 isGLB_pertinencePsi
  have hv_lsc : LowerSemicontinuous v := hv_sub.lowerSemicontinuous
  funext x
  change v x = 0
  refine le_antisymm ?_ (laxOleinikInfty_nonneg lam ℓ pertinencePsi x)
  by_contra! hvx_pos
  have hx_pos : 0 < x.1 := by
    rcases eq_or_lt_of_le x.2.1 with h0 | hpos
    · have hx0 : x = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext h0.symm
      have hv0 : v x ≤ 0 := (laxOleinikInfty_le_self lam ℓ pertinencePsi_nonneg x).trans_eq
        (by rw [hx0, pertinencePsi_zero])
      linarith
    · exact hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hv_lsc x))
      (v x / 2) (half_lt_self hvx_pos))
  let U : Set (Set.Icc (0 : ℝ) 1) := Metric.ball x δ ∩ {z | 0 < z.1}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_subtype_val)
  let t : ℝ := min (v x / 4) (1 / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
  obtain ⟨z, hzU, hz_eq⟩ := exists_pertinencePsi_eq_on_open hU_open
    ⟨x, Metric.mem_ball_self hδ, hx_pos⟩ (fun _ hz ↦ hz.2) ht_pos
    ((min_le_right _ _).trans (by norm_num))
  have hvz_gt : v x / 2 < v z := hball (Metric.mem_ball.1 hzU.1)
  have hvz_le : v z ≤ t := (laxOleinikInfty_le_self lam ℓ pertinencePsi_nonneg z).trans_eq hz_eq
  have ht_le : t ≤ v x / 4 := min_le_left _ _
  linarith

/-- For `0 ≤ lam` and nonnegative `ℓ : [0, 1] → ℝ` that is strictly positive on `(0, 1]`,
`laxOleinikInfty lam ℓ pertinencePsi` is not a real-valued solution of `lam * u + G[u] = ℓ`. -/
theorem not_isRealSolution_laxOleinikInfty_pertinencePsi {lam : ℝ} (hlam : 0 ≤ lam)
    {ℓ : Set.Icc (0 : ℝ) 1 → ℝ} (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓ_pos : ∀ x : Set.Icc (0 : ℝ) 1, 0 < x.1 → 0 < ℓ x) :
    ¬ IsRealSolution lam ℓ (laxOleinikInfty lam ℓ pertinencePsi) := by
  rw [laxOleinikInfty_pertinencePsi_eq_zero hlam hℓ0]
  intro hsol
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hineq := (isRealSupersolution_iff.1 (isRealSolution_iff.1 hsol).2).2.2 x₁
  have hslope0 : globalSlope (fun _ : Set.Icc (0 : ℝ) 1 ↦ ((0 : ℝ) : EReal)) x₁ = 0 :=
    globalSlope_const_coe 0 x₁
  simp only [Pi.zero_apply, mul_zero, ENNReal.ofReal_zero, hslope0, add_zero,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hineq
  linarith [hℓ_pos x₁ zero_lt_one]

/-- Without lower semicontinuity, the pointwise supersolution inequality does not imply that the
asymptotic Lax–Oleinik envelope is a solution: `pertinencePsi : [0, 1] → ℝ` satisfies
`IsGLB (range pertinencePsi) 0`, fails to be lower semicontinuous, has global slope `0` at `0` and
`⊤` on `(0, 1]`, and for any `0 ≤ lam` and lower semicontinuous `ℓ : [0, 1] → ℝ` with `ℓ(0) = 0`
and `ℓ > 0` on `(0, 1]`, satisfies `lam * ψ + G[ψ] ≥ ℓ` everywhere while
`laxOleinikInfty lam ℓ pertinencePsi = 0` fails `IsRealSolution lam ℓ`. -/
theorem pertinence_counterexample {lam : ℝ} (hlam : 0 ≤ lam)
    {ℓ : Set.Icc (0 : ℝ) 1 → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ_zero : ℓ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0)
    (hℓ_pos : ∀ x : Set.Icc (0 : ℝ) 1, 0 < x.1 → 0 < ℓ x) :
    LowerSemicontinuous ℓ ∧ IsGLB (range pertinencePsi) 0 ∧
      ¬ LowerSemicontinuous pertinencePsi ∧
      globalSlope (fun y ↦ (pertinencePsi y : EReal)) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 ∧
      (∀ x : Set.Icc (0 : ℝ) 1, 0 < x.1 →
        globalSlope (fun y ↦ (pertinencePsi y : EReal)) x = ⊤) ∧
      (∀ x, ENNReal.ofReal (ℓ x) ≤ ENNReal.ofReal (lam * pertinencePsi x) +
        globalSlope (fun y ↦ (pertinencePsi y : EReal)) x) ∧
      laxOleinikInfty lam ℓ pertinencePsi = 0 ∧
      ¬ IsRealSolution lam ℓ (laxOleinikInfty lam ℓ pertinencePsi) := by
  have hℓ0 : ∀ x, 0 ≤ ℓ x := fun x ↦ by
    rcases eq_or_lt_of_le x.2.1 with h0 | hpos
    · have hx : x = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext h0.symm; rw [hx, hℓ_zero]
    · exact (hℓ_pos x hpos).le
  exact ⟨hℓ_lsc, isGLB_pertinencePsi, not_lowerSemicontinuous_pertinencePsi,
    globalSlope_pertinencePsi_zero, fun _ hx ↦ globalSlope_pertinencePsi_of_pos hx,
    pertinencePsi_supersolution_ineq lam hℓ_zero.le,
    laxOleinikInfty_pertinencePsi_eq_zero hlam hℓ0,
    not_isRealSolution_laxOleinikInfty_pertinencePsi hlam hℓ0 hℓ_pos⟩

end PertinenceExample

end Papers.arxiv_2410_00530
