module

/-
Source paper attribution (adapted work):
  Title: The combinatorial structure and value distributions of plateaued functions
  Authors: Lukas Kölsch, Alexandr Polujan
  Source: https://arxiv.org/abs/2410.00611 (arXiv:2410.00611; DOI: 10.1007/s00145-026-09578-5)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/),
    copyright (c) 2026 the author(s), provided without warranties
    (https://creativecommons.org/licenses/by/4.0/legalcode).
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs;
    no endorsement by the original authors is implied. See Papers/arxiv-2410.00611/README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2410_00611.AlmostBalancedWalsh

/-!
# Maiorana–McFarland Plateaued Constructions and Value Distributions

Formalization of the two Maiorana–McFarland plateaued families over finite fields of
characteristic $2$ from Section 5.2 of Lukas Kölsch and Alexandr Polujan, *The combinatorial
structure and value distributions of plateaued functions* (`arXiv:2410.00611`,
`REVISION3_publication.tex`).

## Main declarations

* **First Maiorana–McFarland construction**: `maioranaMcFarland1`,
  `walshTransform_maioranaMcFarland1`, `norm_sq_walshTransform_maioranaMcFarland1_zero`,
  `isTPlateaued_maioranaMcFarland1`, `norm_walshTransform_maioranaMcFarland1_eq_zero_or_pow`.
* **Value distribution and almost balancedness**: `prop_mm1_case1`,
  `prop_mm1_case2_preimageCard`, `prop_mm1_case2`, `prop_mm1_case3`.
* **Degenerate $m = 1$ counterexample and $m = 2$ witnesses**:
  `erratum_mm1_case2_m_eq_one_counterexample`, `mm1_case2_galoisField_two_two_witness`,
  `mm1_cases1_and_3_galoisField_two_two_witness`.
* **Second Maiorana–McFarland construction**: `maioranaMcFarland2`,
  `maioranaMcFarland2_component_bent_or_semiBent`, `isPlateaued_maioranaMcFarland2`,
  `prop_mm2`, `card_imageFinset_maioranaMcFarland2`, `mm2_galoisField_two_two_witness`.

## Source correspondence

* Section 5.2 (`\label{sec 4.2}`), Proposition 5.9 (`\label{prop: MM1}`): single-amplitude
  $2$-plateauedness (amplitude $2^{m+1}$) and zero-frequency squared Walsh spectrum of
  $F(x, y) = x \pi(y) + \varphi(y)$ when every fiber of $\pi$ has cardinality $0$ or $2$,
  together with Case 1 ($0 \notin \mathrm{im}(\pi)$ balanced), Case 2 ($0 \in \mathrm{im}(\pi)$
  with $\varphi(y_1) = \varphi(y_2) = \beta$), and Case 3 ($0 \in \mathrm{im}(\pi)$ with
  $\varphi(y_1) \ne \varphi(y_2)$).
* Section 5.2 (`\label{sec 4.2}`), Proposition 5.10 (`\label{prop: MM2}`): bent and semi-bent
  component structure (hence plateauedness) and fiber cardinalities of
  $F(x, y) = (x \pi(y), x \pi(y)^{2^i})$ when $\pi$ is a permutation and $\gcd(i, m) = 1$.

## Formalization notes

* In Proposition 5.9 (`\label{prop: MM1}`), Case 2 asserts that $F$ is almost balanced without
  excluding $m = 1$. While the preimage cardinality formulas $|F^{-1}(\beta)| = 2^m + 2(2^m - 1)$
  and $|F^{-1}(\alpha)| = 2^m - 2$ ($\alpha \ne \beta$) hold for all $m \ge 1$
  (`prop_mm1_case2_preimageCard`), when $m = 1$ the second formula evaluates to $2^1 - 2 = 0$, so
  $F$ is constant on $\mathbb{F}_2 \times \mathbb{F}_2$ with $|\mathrm{im}(F)| = 1$ and
  $\Xi(F) = 0$, hence neither surjective nor almost balanced
  (`erratum_mm1_case2_m_eq_one_counterexample`). Requiring $2 \le m$ repairs surjectivity and
  almost balancedness (`prop_mm1_case2`).
-/

public section

namespace Papers.arxiv_2410_00611

open Finset

/-! ### Internal Characteristic-2 and Combinatorial Helpers -/

section Helpers

private lemma stdAddChar_two_eq_ite (z : ZMod 2) :
    ZMod.stdAddChar (N := 2) z = if z = 0 then (1 : ℂ) else -1 := by
  have hz : z = 0 ∨ z = 1 := by revert z; decide
  rcases hz with rfl | rfl
  · simp
  · simp only [one_ne_zero, ↓reduceIte]
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ↑(1 : ℤ) / ↑(2 : ℕ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]

private lemma norm_sq_add_stdAddChar_two (z₁ z₂ : ZMod 2) :
    ‖ZMod.stdAddChar (N := 2) z₁ + ZMod.stdAddChar (N := 2) z₂‖ ^ 2 =
      if z₁ = z₂ then 4 else 0 := by
  rw [stdAddChar_two_eq_ite z₁, stdAddChar_two_eq_ite z₂]
  have hz₁ : z₁ = 0 ∨ z₁ = 1 := by revert z₁; decide
  have hz₂ : z₂ = 0 ∨ z₂ = 1 := by revert z₂; decide
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;> norm_num

private lemma preimageFinset_eq_pair_of_two {E : Type*} [Fintype E] [DecidableEq E]
    {π : E → E} {z y₁ y₂ : E} (hπ : preimageCard π z = 0 ∨ preimageCard π z = 2)
    (hy₁₂ : y₁ ≠ y₂) (h₁ : π y₁ = z) (h₂ : π y₂ = z) :
    preimageFinset π z = {y₁, y₂} := by
  have hsub : ({y₁, y₂} : Finset E) ⊆ preimageFinset π z := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_preimageFinset]
    rcases hy with rfl | rfl <;> assumption
  have hpair : ({y₁, y₂} : Finset E).card = 2 := Finset.card_pair hy₁₂
  have hle : 2 ≤ (preimageFinset π z).card := hpair ▸ Finset.card_le_card hsub
  rw [preimageCard_def] at hπ
  have hcard : (preimageFinset π z).card = 2 := by omega
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ y : β, (Finset.univ.filter (fun x : α ↦ P (x, y))).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private lemma two_le_two_pow_of_card_field {E : Type*} [Field E] [Fintype E] {m : ℕ}
    (hcard : Fintype.card E = 2 ^ m) : 2 ≤ 2 ^ m := by
  have h1 : 1 < Fintype.card E := Fintype.one_lt_card
  omega

private lemma add_self_eq_zero_of_algebra_zmod_two {E : Type*} [Ring E] [Algebra (ZMod 2) E]
    (x : E) : x + x = 0 := by
  have h := two_smul (ZMod 2) x
  rw [show (2 : ZMod 2) = 0 from rfl, zero_smul] at h
  exact h.symm

private lemma add_pow_two_pow {E : Type*} [CommRing E] [Algebra (ZMod 2) E] (u v : E) (i : ℕ) :
    (u + v) ^ (2 ^ i) = u ^ (2 ^ i) + v ^ (2 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih]
    have hsq : ∀ a b : E, (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := fun a b ↦ by ring
    rw [hsq, add_self_eq_zero_of_algebra_zmod_two, add_zero, ← pow_mul, ← pow_mul]

private lemma preimageCard_sq_add_self_zero_or_two {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod 2) E] (z : E) :
    preimageCard (fun y : E ↦ y ^ 2 + y) z = 0 ∨
      preimageCard (fun y : E ↦ y ^ 2 + y) z = 2 := by
  let π : E → E := fun y ↦ y ^ 2 + y
  have htwo : ∀ x : E, x + x = 0 := add_self_eq_zero_of_algebra_zmod_two
  by_cases hz : z ∈ imageFinset π
  · right
    obtain ⟨y₀, rfl⟩ := (mem_imageFinset π z).mp hz
    have hset : preimageFinset π (π y₀) = {y₀, y₀ + 1} := by
      ext y
      simp only [mem_preimageFinset, Finset.mem_insert, Finset.mem_singleton, π]
      rw [← sub_eq_zero]
      have hfac : y ^ 2 + y - (y₀ ^ 2 + y₀) = (y - y₀) * (y + y₀ + 1) := by ring
      rw [hfac, mul_eq_zero, sub_eq_zero]
      refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := congrArg (fun t ↦ t + (y₀ + 1)) h
        simp only [zero_add] at h1
        have hlhs : y + y₀ + 1 + (y₀ + 1) = y + (y₀ + y₀) + (1 + 1) := by ring
        rw [hlhs, htwo y₀, htwo 1, add_zero, add_zero] at h1
        exact h1
      · rw [h]
        have hlhs : y₀ + 1 + y₀ + 1 = (y₀ + y₀) + (1 + 1) := by ring
        rw [hlhs, htwo y₀, htwo 1, add_zero]
    have hne : y₀ ≠ y₀ + 1 := fun h ↦ (one_ne_zero (α := E)) (by simpa using h.symm)
    rw [preimageCard_def, hset, Finset.card_pair hne]
  · exact Or.inl (preimageCard_eq_zero_of_notMem_imageFinset hz)

end Helpers

/-! ### First Maiorana–McFarland Construction and Single-Amplitude Plateauedness -/

section MaioranaMcFarland1

/-- First Maiorana–McFarland map $F(x, y) = x \pi(y) + \varphi(y)$ on $E \times E \to E$. -/
def maioranaMcFarland1 {E : Type*} [Mul E] [Add E] (π φ : E → E) (xy : E × E) : E :=
  xy.1 * π xy.2 + φ xy.2

lemma maioranaMcFarland1_def {E : Type*} [Mul E] [Add E] (π φ : E → E) (xy : E × E) :
    maioranaMcFarland1 π φ xy = xy.1 * π xy.2 + φ xy.2 := by rfl

@[simp, grind =]
lemma maioranaMcFarland1_apply {E : Type*} [Mul E] [Add E] (π φ : E → E) (xy : E × E) :
    maioranaMcFarland1 π φ xy = xy.1 * π xy.2 + φ xy.2 := by rfl

/-- Exact Walsh transform formula for `maioranaMcFarland1 π φ` at any nonzero $b \in E$ and
frequency $a = (a_1, a_2) \in E \times E$:
$W_F(b, a) = |E| \sum_{y \in \pi^{-1}(b^{-1} a_1)} (-1)^{\mathrm{Tr}(b \varphi(y) - a_2 y)}$. -/
lemma walshTransform_maioranaMcFarland1 {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] (π φ : E → E) {b : E} (hb : b ≠ 0) (a : E × E) :
    walshTransform (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) b a =
      (Fintype.card E : ℂ) *
        ∑ y ∈ preimageFinset π (b⁻¹ * a.1),
          ZMod.stdAddChar (N := 2) (Algebra.trace (ZMod 2) E (b * φ y - a.2 * y)) := by
  rw [walshTransform_def, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ y : E,
      (∑ x : E, ZMod.stdAddChar (N := 2)
        (tracePairing 2 E b (maioranaMcFarland1 π φ (x, y)) -
          prodTracePairing 2 E E a (x, y))) =
      ZMod.stdAddChar (N := 2) (Algebra.trace (ZMod 2) E (b * φ y - a.2 * y)) *
        if π y = b⁻¹ * a.1 then (Fintype.card E : ℂ) else 0 := fun y ↦ by
    have hsplit : ∀ x : E,
        ZMod.stdAddChar (N := 2)
          (tracePairing 2 E b (maioranaMcFarland1 π φ (x, y)) -
            prodTracePairing 2 E E a (x, y)) =
        ZMod.stdAddChar (N := 2) (Algebra.trace (ZMod 2) E (b * φ y - a.2 * y)) *
          ZMod.stdAddChar (N := 2) (tracePairing 2 E (b * π y - a.1) x) := fun x ↦ by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [maioranaMcFarland1_apply, tracePairing_apply, prodTracePairing_apply]
      rw [← map_add (Algebra.trace (ZMod 2) E), ← map_sub (Algebra.trace (ZMod 2) E),
        ← map_add (Algebra.trace (ZMod 2) E)]
      congr 1
      ring
    simp_rw [hsplit, ← Finset.mul_sum, sum_stdAddChar_tracePairing]
    have hiff : b * π y - a.1 = 0 ↔ π y = b⁻¹ * a.1 := by
      rw [sub_eq_zero]
      exact ⟨fun h ↦ by rw [← h, inv_mul_cancel_left₀ hb],
        fun h ↦ by rw [h, mul_inv_cancel_left₀ hb]⟩
    rw [if_congr hiff rfl rfl]
  simp_rw [hinner, mul_ite, mul_zero]
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun y _ ↦ mul_comm _ _
  ext y
  simp [mem_preimageFinset]

/-- Zero-frequency squared Walsh norm formula for `maioranaMcFarland1 π φ` when every fiber of
$\pi$ has size $0$ or $2$ and $y_1 \ne y_2$ satisfy $\pi(y_1) = \pi(y_2) = 0$: for $b \ne 0$,
$|W_F(b, (0, 0))|^2 = 2^{2m+2}$ if $\mathrm{Tr}(b(\varphi(y_1) - \varphi(y_2))) = 0$, and $0$
otherwise. -/
lemma norm_sq_walshTransform_maioranaMcFarland1_zero {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod 2) E] {m : ℕ} (hcard : Fintype.card E = 2 ^ m)
    (π φ : E → E) (hπ : ∀ z : E, preimageCard π z = 0 ∨ preimageCard π z = 2)
    {y₁ y₂ : E} (hy₁₂ : y₁ ≠ y₂) (hπ₁ : π y₁ = 0) (hπ₂ : π y₂ = 0)
    {b : E} (hb : b ≠ 0) :
    ‖walshTransform (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) b 0‖ ^ 2 =
      if Algebra.trace (ZMod 2) E (b * (φ y₁ - φ y₂)) = 0 then (2 : ℝ) ^ (2 * m + 2) else 0 := by
  have hpair : preimageFinset π 0 = {y₁, y₂} :=
    preimageFinset_eq_pair_of_two (hπ 0) hy₁₂ hπ₁ hπ₂
  rw [walshTransform_maioranaMcFarland1 π φ hb 0]
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, sub_zero, hpair,
    Finset.sum_pair hy₁₂]
  rw [norm_mul, mul_pow, Complex.norm_natCast, norm_sq_add_stdAddChar_two, hcard]
  have hiff : Algebra.trace (ZMod 2) E (b * φ y₁) = Algebra.trace (ZMod 2) E (b * φ y₂) ↔
      Algebra.trace (ZMod 2) E (b * (φ y₁ - φ y₂)) = 0 := by
    rw [← sub_eq_zero, ← map_sub, mul_sub]
  rw [if_congr hiff rfl rfl]
  split_ifs
  · push_cast; ring
  · ring

/-- Whenever every preimage of $\pi : E \to E$ has size $0$ or $2$, the Maiorana–McFarland map
$F(x, y) = x \pi(y) + \varphi(y)$ is $2$-plateaued with respect to `prodTracePairing 2 E E` and
`tracePairing 2 E`. -/
theorem isTPlateaued_maioranaMcFarland1 {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] (π φ : E → E)
    (hπ : ∀ z : E, preimageCard π z = 0 ∨ preimageCard π z = 2) :
    IsTPlateaued (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E) 2
      (maioranaMcFarland1 π φ) := by
  rw [isTPlateaued_iff]
  intro b hb a
  rw [walshTransform_maioranaMcFarland1 π φ hb a]
  rcases hπ (b⁻¹ * a.1) with h0 | h2
  · rw [preimageCard_def, Finset.card_eq_zero] at h0
    left
    simp [h0]
  · rw [preimageCard_def, Finset.card_eq_two] at h2
    obtain ⟨y₁, y₂, hy₁₂, hset⟩ := h2
    rw [hset, Finset.sum_pair hy₁₂, norm_mul, mul_pow, Complex.norm_natCast,
      norm_sq_add_stdAddChar_two]
    split_ifs
    · right
      rw [Fintype.card_prod]
      push_cast
      ring
    · left
      ring

/-- Single-amplitude Walsh norm characterization for `maioranaMcFarland1 π φ` over a field $E$ of
cardinality $2^m$: when every fiber of $\pi$ has size $0$ or $2$, every nonzero component has
Walsh norm $0$ or $2^{m+1}$. -/
theorem norm_walshTransform_maioranaMcFarland1_eq_zero_or_pow {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod 2) E] {m : ℕ} (hcard : Fintype.card E = 2 ^ m)
    (π φ : E → E) (hπ : ∀ z : E, preimageCard π z = 0 ∨ preimageCard π z = 2)
    {b : E} (hb : b ≠ 0) (a : E × E) :
    ‖walshTransform (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) b a‖ = 0 ∨
      ‖walshTransform (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) b a‖ = (2 : ℝ) ^ (m + 1) := by
  have hplat := (isTPlateaued_iff (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E) 2
    (maioranaMcFarland1 π φ)).mp (isTPlateaued_maioranaMcFarland1 π φ hπ) b hb a
  rcases hplat with h0 | hamp
  · exact Or.inl (sq_eq_zero_iff.mp h0)
  · right
    rw [Fintype.card_prod, hcard] at hamp
    push_cast at hamp
    have hsq : ‖walshTransform (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) b a‖ ^ 2 = ((2 : ℝ) ^ (m + 1)) ^ 2 := by
      linear_combination hamp
    have hn : 0 ≤ ‖walshTransform (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) b a‖ := norm_nonneg _
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
    nlinarith

private lemma card_x_fiber_maioranaMcFarland1 {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (π φ : E → E) (y α : E) :
    (Finset.univ.filter (fun x : E ↦ maioranaMcFarland1 π φ (x, y) = α)).card =
      if π y = 0 then (if φ y = α then Fintype.card E else 0) else 1 := by
  split_ifs with hπy hφy
  · have hfilter : Finset.univ.filter (fun x : E ↦ maioranaMcFarland1 π φ (x, y) = α) =
        Finset.univ := by
      ext x
      simp [maioranaMcFarland1_apply, hπy, hφy]
    rw [hfilter, Finset.card_univ]
  · have hfilter : Finset.univ.filter (fun x : E ↦ maioranaMcFarland1 π φ (x, y) = α) = ∅ := by
      ext x
      simp [maioranaMcFarland1_apply, hπy, hφy]
    rw [hfilter, Finset.card_empty]
  · have hfilter : Finset.univ.filter (fun x : E ↦ maioranaMcFarland1 π φ (x, y) = α) =
        {(α - φ y) * (π y)⁻¹} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, maioranaMcFarland1_apply,
        Finset.mem_singleton]
      constructor
      · intro hx
        have hmul : x * π y = α - φ y := eq_sub_of_add_eq hx
        rw [← hmul, mul_inv_cancel_right₀ hπy]
      · rintro rfl
        rw [inv_mul_cancel_right₀ hπy, sub_add_cancel]
    rw [hfilter, Finset.card_singleton]

private lemma preimageCard_maioranaMcFarland1_eq_sum {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] (π φ : E → E) (α : E) :
    preimageCard (maioranaMcFarland1 π φ) α =
      ∑ y : E, if π y = 0 then (if φ y = α then Fintype.card E else 0) else 1 := by
  rw [preimageCard_eq_card_filter, card_filter_prod_eq_sum]
  exact Finset.sum_congr rfl fun y _ ↦ card_x_fiber_maioranaMcFarland1 π φ y α

private lemma preimageCard_maioranaMcFarland1_of_zero_pair {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] {π φ : E → E}
    (hπ : ∀ z : E, preimageCard π z = 0 ∨ preimageCard π z = 2)
    {y₁ y₂ : E} (hy₁₂ : y₁ ≠ y₂) (hπ₁ : π y₁ = 0) (hπ₂ : π y₂ = 0) (α : E) :
    preimageCard (maioranaMcFarland1 π φ) α =
      (if φ y₁ = α then Fintype.card E else 0) +
        (if φ y₂ = α then Fintype.card E else 0) + (Fintype.card E - 2) := by
  have hpair : preimageFinset π 0 = {y₁, y₂} :=
    preimageFinset_eq_pair_of_two (hπ 0) hy₁₂ hπ₁ hπ₂
  have hmem0 : ∀ y : E, π y = 0 ↔ y = y₁ ∨ y = y₂ := fun y ↦ by
    rw [← mem_preimageFinset, hpair, Finset.mem_insert, Finset.mem_singleton]
  rw [preimageCard_maioranaMcFarland1_eq_sum]
  let s : Finset E := {y₁, y₂}
  have hsub : s ⊆ Finset.univ := Finset.subset_univ s
  rw [← Finset.sum_sdiff hsub]
  have hsdiff : ∑ y ∈ Finset.univ \ s,
      (if π y = 0 then (if φ y = α then Fintype.card E else 0) else 1) =
      Fintype.card E - 2 := by
    have h1 : ∀ y ∈ Finset.univ \ s,
        (if π y = 0 then (if φ y = α then Fintype.card E else 0) else 1) = 1 := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
      have hne : π y ≠ 0 := fun h0 ↦ hy.2 ((hmem0 y).mp h0)
      simp [hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hsub, Finset.card_univ, Finset.card_pair hy₁₂, smul_eq_mul, mul_one]
  have hs : ∑ y ∈ s,
      (if π y = 0 then (if φ y = α then Fintype.card E else 0) else 1) =
      (if φ y₁ = α then Fintype.card E else 0) +
        (if φ y₂ = α then Fintype.card E else 0) := by
    rw [Finset.sum_pair hy₁₂]
    simp only [hπ₁, hπ₂, ↓reduceIte]
  rw [hsdiff, hs]
  omega

/-- If $0 \notin \mathrm{im}(\pi)$, then $F(x, y) = x \pi(y) + \varphi(y)$ has every preimage of
size $|E|$, is balanced and surjective, and has zero imbalance. -/
theorem prop_mm1_case1 {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 2) E]
    {π φ : E → E} (h0 : (0 : E) ∉ imageFinset π) :
    (∀ α : E, preimageCard (maioranaMcFarland1 π φ) α = Fintype.card E) ∧
      IsBalanced (maioranaMcFarland1 π φ) ∧
      Function.Surjective (maioranaMcFarland1 π φ) ∧
      imbalance (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) = 0 := by
  have hne0 : ∀ y : E, π y ≠ 0 := fun y hy ↦ h0 ((mem_imageFinset π 0).mpr ⟨y, hy⟩)
  have hpre : ∀ α : E, preimageCard (maioranaMcFarland1 π φ) α = Fintype.card E := fun α ↦ by
    rw [preimageCard_maioranaMcFarland1_eq_sum]
    simp [hne0]
  have hbal : IsBalanced (maioranaMcFarland1 π φ) := by
    rw [isBalanced_iff_mul]
    intro α
    rw [hpre α, Fintype.card_prod]
  have hsurj : Function.Surjective (maioranaMcFarland1 π φ) := hbal.surjective
  have himb : imbalance (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
      (maioranaMcFarland1 π φ) = 0 := by
    rw [imbalance_def]
    have hpre0_empty : preimageFinset π 0 = ∅ := by
      have hcard0 := preimageCard_eq_zero_of_notMem_imageFinset h0
      rwa [preimageCard_def, Finset.card_eq_zero] at hcard0
    have hW0 : ∀ b ∈ Finset.univ.erase (0 : E),
        ‖walshTransform (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
          (maioranaMcFarland1 π φ) b 0‖ ^ 2 = 0 := by
      intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      rw [walshTransform_maioranaMcFarland1 π φ hb0 0]
      simp [hpre0_empty]
    rw [Finset.sum_eq_zero hW0, zero_div]
  exact ⟨hpre, hbal, hsurj, himb⟩

/-- Exact preimage cardinalities for `maioranaMcFarland1 π φ` when every fiber of $\pi$ has size
$0$ or $2$ and $y_1 \ne y_2$ satisfy $\pi(y_1) = \pi(y_2) = 0$ and
$\varphi(y_1) = \varphi(y_2) = \beta$: valid for all $m \ge 1$, $|F^{-1}(\beta)| = 2^m + 2(2^m - 1)$
and $|F^{-1}(\alpha)| = 2^m - 2$ for $\alpha \ne \beta$. -/
theorem prop_mm1_case2_preimageCard {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {m : ℕ} (hcard : Fintype.card E = 2 ^ m) {π φ : E → E}
    (hπ : ∀ z : E, preimageCard π z = 0 ∨ preimageCard π z = 2)
    {y₁ y₂ β : E} (hy₁₂ : y₁ ≠ y₂) (hπ₁ : π y₁ = 0) (hπ₂ : π y₂ = 0)
    (hφ₁ : φ y₁ = β) (hφ₂ : φ y₂ = β) :
    preimageCard (maioranaMcFarland1 π φ) β = 2 ^ m + 2 * (2 ^ m - 1) ∧
      ∀ α : E, α ≠ β → preimageCard (maioranaMcFarland1 π φ) α = 2 ^ m - 2 := by
  have h2m : 2 ≤ 2 ^ m := two_le_two_pow_of_card_field hcard
  refine ⟨?_, fun α hα ↦ ?_⟩
  · rw [preimageCard_maioranaMcFarland1_of_zero_pair hπ hy₁₂ hπ₁ hπ₂ β, hcard]
    simp only [hφ₁, hφ₂, ↓reduceIte]
    omega
  · have hne1 : φ y₁ ≠ α := fun h ↦ hα (h.symm.trans hφ₁)
    have hne2 : φ y₂ ≠ α := fun h ↦ hα (h.symm.trans hφ₂)
    rw [preimageCard_maioranaMcFarland1_of_zero_pair hπ hy₁₂ hπ₁ hπ₂ α, hcard]
    simp only [hne1, hne2, ↓reduceIte]
    omega

/-- When $2 \le m$, every fiber of $\pi$ has size $0$ or $2$, and $y_1 \ne y_2$ satisfy
$\pi(y_1) = \pi(y_2) = 0$ and $\varphi(y_1) = \varphi(y_2) = \beta$, the Maiorana–McFarland map
$F(x, y) = x \pi(y) + \varphi(y)$ is surjective, has imbalance $(2^m - 1) \cdot 2^{m+2}$ and
imbalance defect $2(2^m - 1) \ne 0$, and is almost balanced of positive type (hence almost
balanced). -/
theorem prop_mm1_case2 {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card E = 2 ^ m) {π φ : E → E}
    (hπ : ∀ z : E, preimageCard π z = 0 ∨ preimageCard π z = 2)
    {y₁ y₂ β : E} (hy₁₂ : y₁ ≠ y₂) (hπ₁ : π y₁ = 0) (hπ₂ : π y₂ = 0)
    (hφ₁ : φ y₁ = β) (hφ₂ : φ y₂ = β) :
    Function.Surjective (maioranaMcFarland1 π φ) ∧
      preimageCard (maioranaMcFarland1 π φ) β = 2 ^ m + 2 * (2 ^ m - 1) ∧
      (∀ α : E, α ≠ β → preimageCard (maioranaMcFarland1 π φ) α = 2 ^ m - 2) ∧
      imbalance (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) = ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ (m + 2) ∧
      imbalanceDefect (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) = 2 * ((2 : ℝ) ^ m - 1) ∧
      IsAlmostBalancedPos (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) ∧
      IsAlmostBalanced (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
        (maioranaMcFarland1 π φ) := by
  obtain ⟨hpre_β, hpre_other⟩ :=
    prop_mm1_case2_preimageCard hcard hπ hy₁₂ hπ₁ hπ₂ hφ₁ hφ₂
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hsurj : Function.Surjective (maioranaMcFarland1 π φ) := by
    rw [surjective_iff_forall_preimageCard_pos]
    intro α
    by_cases hα : α = β
    · rw [hα, hpre_β]; omega
    · rw [hpre_other α hα]; omega
  have himb : imbalance (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
      (maioranaMcFarland1 π φ) = ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ (m + 2) := by
    rw [imbalance_def]
    have hW0 : ∀ b ∈ Finset.univ.erase (0 : E),
        ‖walshTransform (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
          (maioranaMcFarland1 π φ) b 0‖ ^ 2 = (2 : ℝ) ^ (2 * m + 2) := by
      intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      rw [norm_sq_walshTransform_maioranaMcFarland1_zero hcard π φ hπ hy₁₂ hπ₁ hπ₂ hb0]
      simp [hφ₁, hφ₂]
    rw [Finset.sum_congr rfl hW0, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : E)), Finset.card_univ, hcard, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    field_simp [h2m_ne]
    ring
  have h4R : (4 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h4
  have hdef : imbalanceDefect (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
      (maioranaMcFarland1 π φ) = 2 * ((2 : ℝ) ^ m - 1) := by
    rw [imbalanceDefect_of_surjective _ _ hsurj, himb, hcard, Nat.cast_pow, Nat.cast_ofNat]
    have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    have hinside : (1 - 1 / (2 : ℝ) ^ m) * (((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ (m + 2)) =
        (2 * ((2 : ℝ) ^ m - 1)) ^ 2 := by
      field_simp [h2m_ne]
      ring
    rw [hinside, Real.sqrt_sq (by linarith)]
  have hdef_ne : imbalanceDefect (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
      (maioranaMcFarland1 π φ) ≠ 0 := by
    rw [hdef]; linarith
  have hab_pos : IsAlmostBalancedPos (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
      (maioranaMcFarland1 π φ) := by
    rw [isAlmostBalancedPos_iff]
    refine ⟨hdef_ne, β, (mem_imageFinset _ β).mpr (hsurj β), ?_⟩
    have him_card : (imageFinset (maioranaMcFarland1 π φ)).card = 2 ^ m := by
      rw [(surjective_iff_imageFinset_eq_univ _).mp hsurj, Finset.card_univ, hcard]
    have h1le : 1 ≤ 2 ^ m := by omega
    rw [hpre_β, him_card, hdef, Fintype.card_prod, hcard]
    push_cast [Nat.cast_sub h1le]
    have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    field_simp [h2m_ne]
  have hab : IsAlmostBalanced (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E)
      (maioranaMcFarland1 π φ) := by
    rw [isAlmostBalanced_def]
    exact Or.inr hab_pos
  exact ⟨hsurj, hpre_β, hpre_other, himb, hdef, hab_pos, hab⟩

/-- Exact preimage cardinalities and surjectivity for `maioranaMcFarland1 π φ` when every fiber of
$\pi$ has size $0$ or $2$ and $y_1 \ne y_2$ satisfy $\pi(y_1) = \pi(y_2) = 0$ with distinct values
$\varphi(y_1) = \beta_1 \ne \beta_2 = \varphi(y_2)$: $F$ is surjective with
$|F^{-1}(\beta_1)| = |F^{-1}(\beta_2)| = 2^{m+1} - 2$ and $|F^{-1}(\alpha)| = 2^m - 2$ for
$\alpha \notin \{\beta_1, \beta_2\}$. -/
theorem prop_mm1_case3 {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {m : ℕ} (hcard : Fintype.card E = 2 ^ m) {π φ : E → E}
    (hπ : ∀ z : E, preimageCard π z = 0 ∨ preimageCard π z = 2)
    {y₁ y₂ β₁ β₂ : E} (hy₁₂ : y₁ ≠ y₂) (hπ₁ : π y₁ = 0) (hπ₂ : π y₂ = 0)
    (hφ₁ : φ y₁ = β₁) (hφ₂ : φ y₂ = β₂) (hβ₁₂ : β₁ ≠ β₂) :
    Function.Surjective (maioranaMcFarland1 π φ) ∧
      preimageCard (maioranaMcFarland1 π φ) β₁ = 2 ^ (m + 1) - 2 ∧
      preimageCard (maioranaMcFarland1 π φ) β₂ = 2 ^ (m + 1) - 2 ∧
      ∀ α : E, α ≠ β₁ → α ≠ β₂ → preimageCard (maioranaMcFarland1 π φ) α = 2 ^ m - 2 := by
  have h2m : 2 ≤ 2 ^ m := two_le_two_pow_of_card_field hcard
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hpre1 : preimageCard (maioranaMcFarland1 π φ) β₁ = 2 ^ (m + 1) - 2 := by
    have hne21 : φ y₂ ≠ β₁ := by rw [hφ₂]; exact hβ₁₂.symm
    rw [preimageCard_maioranaMcFarland1_of_zero_pair hπ hy₁₂ hπ₁ hπ₂ β₁, hcard, hpow]
    simp only [hφ₁, hne21, ↓reduceIte]
    omega
  have hpre2 : preimageCard (maioranaMcFarland1 π φ) β₂ = 2 ^ (m + 1) - 2 := by
    have hne12 : φ y₁ ≠ β₂ := by rw [hφ₁]; exact hβ₁₂
    rw [preimageCard_maioranaMcFarland1_of_zero_pair hπ hy₁₂ hπ₁ hπ₂ β₂, hcard, hpow]
    simp only [hne12, hφ₂, ↓reduceIte]
    omega
  have hpre_other : ∀ α : E, α ≠ β₁ → α ≠ β₂ →
      preimageCard (maioranaMcFarland1 π φ) α = 2 ^ m - 2 := fun α hα₁ hα₂ ↦ by
    have hne1 : φ y₁ ≠ α := fun h ↦ hα₁ (h.symm.trans hφ₁)
    have hne2 : φ y₂ ≠ α := fun h ↦ hα₂ (h.symm.trans hφ₂)
    rw [preimageCard_maioranaMcFarland1_of_zero_pair hπ hy₁₂ hπ₁ hπ₂ α, hcard]
    simp only [hne1, hne2, ↓reduceIte]
    omega
  have hsurj : Function.Surjective (maioranaMcFarland1 π φ) := by
    rw [surjective_iff_forall_preimageCard_pos]
    intro α
    by_cases hα₁ : α = β₁
    · rw [hα₁, hpre1]; omega
    · by_cases hα₂ : α = β₂
      · rw [hα₂, hpre2]; omega
      · have h3 : 3 ≤ 2 ^ m := by
          have hsub : ({α, β₁, β₂} : Finset E) ⊆ Finset.univ := Finset.subset_univ _
          have hcard3 : ({α, β₁, β₂} : Finset E).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hα₁, hα₂]), Finset.card_pair hβ₁₂]
          have hle := Finset.card_le_card hsub
          rw [hcard3, Finset.card_univ, hcard] at hle
          exact hle
        rw [hpre_other α hα₁ hα₂]
        omega
  exact ⟨hsurj, hpre1, hpre2, hpre_other⟩

/-- Counterexample for $m = 1$ on $E = \mathbb{F}_2$: taking $\pi = 0$ and $\varphi = 0$ satisfies
all un-repaired hypotheses of the $\varphi(y_1) = \varphi(y_2)$ Maiorana–McFarland case
(every fiber of $\pi$ has size $0$ or $2$, $F$ is $2$-plateaued with single amplitude $2^{1+1} = 4$,
$0 \in \mathrm{im}(\pi)$, and $0 \ne 1$ satisfy $\pi(0) = \pi(1) = 0$ and
$\varphi(0) = \varphi(1) = 0$), yet $F$ is constant, not surjective, has imbalance defect $0$, and
is not almost balanced. -/
theorem erratum_mm1_case2_m_eq_one_counterexample :
    let π : ZMod 2 → ZMod 2 := fun _ ↦ 0
    let φ : ZMod 2 → ZMod 2 := fun _ ↦ 0
    let F := maioranaMcFarland1 π φ
    Fintype.card (ZMod 2) = 2 ^ 1 ∧
      (∀ z : ZMod 2, preimageCard π z = 0 ∨ preimageCard π z = 2) ∧
      IsTPlateaued (p := 2) (prodTracePairing 2 (ZMod 2) (ZMod 2)) (tracePairing 2 (ZMod 2)) 2 F ∧
      (∀ b : ZMod 2, b ≠ 0 → ∀ a : ZMod 2 × ZMod 2,
        ‖walshTransform (p := 2) (prodTracePairing 2 (ZMod 2) (ZMod 2))
            (tracePairing 2 (ZMod 2)) F b a‖ = 0 ∨
          ‖walshTransform (p := 2) (prodTracePairing 2 (ZMod 2) (ZMod 2))
            (tracePairing 2 (ZMod 2)) F b a‖ = (2 : ℝ) ^ (1 + 1)) ∧
      (0 : ZMod 2) ∈ imageFinset π ∧
      (0 : ZMod 2) ≠ 1 ∧ π 0 = 0 ∧ π 1 = 0 ∧ φ 0 = 0 ∧ φ 1 = 0 ∧
      ¬ Function.Surjective F ∧
      imbalanceDefect (p := 2) (prodTracePairing 2 (ZMod 2) (ZMod 2))
        (tracePairing 2 (ZMod 2)) F = 0 ∧
      ¬ IsAlmostBalanced (p := 2) (prodTracePairing 2 (ZMod 2) (ZMod 2))
        (tracePairing 2 (ZMod 2)) F := by
  intro π φ F
  have hcard : Fintype.card (ZMod 2) = 2 ^ 1 := by rw [ZMod.card]; rfl
  have hπ : ∀ z : ZMod 2, preimageCard π z = 0 ∨ preimageCard π z = 2 := by
    intro z
    rw [preimageCard_eq_card_filter]
    revert z; decide
  have hplat : IsTPlateaued (p := 2) (prodTracePairing 2 (ZMod 2) (ZMod 2))
      (tracePairing 2 (ZMod 2)) 2 F := isTPlateaued_maioranaMcFarland1 π φ hπ
  have hamp : ∀ b : ZMod 2, b ≠ 0 → ∀ a : ZMod 2 × ZMod 2,
      ‖walshTransform (p := 2) (prodTracePairing 2 (ZMod 2) (ZMod 2))
          (tracePairing 2 (ZMod 2)) F b a‖ = 0 ∨
        ‖walshTransform (p := 2) (prodTracePairing 2 (ZMod 2) (ZMod 2))
          (tracePairing 2 (ZMod 2)) F b a‖ = (2 : ℝ) ^ (1 + 1) :=
    fun b hb a ↦ norm_walshTransform_maioranaMcFarland1_eq_zero_or_pow hcard π φ hπ hb a
  have h0_mem : (0 : ZMod 2) ∈ imageFinset π := (mem_imageFinset π 0).mpr ⟨0, rfl⟩
  have hnsurj : ¬ Function.Surjective F := by
    intro hsurj
    obtain ⟨xy, hxy⟩ := hsurj 1
    simp [F, maioranaMcFarland1_apply, π, φ] at hxy
  have him_card : (imageFinset F).card = 1 := by
    have him : imageFinset F = {0} := by
      ext z
      simp [mem_imageFinset, F, maioranaMcFarland1_apply, π, φ, eq_comm]
    rw [him, Finset.card_singleton]
  have hdef : imbalanceDefect (p := 2) (prodTracePairing 2 (ZMod 2) (ZMod 2))
      (tracePairing 2 (ZMod 2)) F = 0 := by
    rw [imbalanceDefect_def, him_card]
    norm_num
  have hnab : ¬ IsAlmostBalanced (p := 2) (prodTracePairing 2 (ZMod 2) (ZMod 2))
      (tracePairing 2 (ZMod 2)) F := by
    rw [isAlmostBalanced_iff]
    rintro ⟨h0, -⟩
    exact h0 hdef
  exact ⟨hcard, hπ, hplat, hamp, h0_mem, by decide, rfl, rfl, rfl, rfl, hnsurj, hdef, hnab⟩

/-- Intended-domain witness on $\mathbb{F}_{2^2}$ (`GaloisField 2 2`, $m = 2$): for
$\pi(y) = y^2 + y$ and $\varphi = 0$, every fiber of $\pi$ has size $0$ or $2$,
$\pi(0) = \pi(1) = 0$, and $F(x, y) = x(y^2 + y)$ is $2$-plateaued, surjective, and almost
balanced with fiber sizes $|F^{-1}(0)| = 10$ and $|F^{-1}(\alpha)| = 2$ for $\alpha \ne 0$. -/
theorem mm1_case2_galoisField_two_two_witness :
    ∃ (_ : Fintype (GaloisField 2 2)) (_ : DecidableEq (GaloisField 2 2)),
      let π : GaloisField 2 2 → GaloisField 2 2 := fun y ↦ y ^ 2 + y
      let φ : GaloisField 2 2 → GaloisField 2 2 := fun _ ↦ 0
      let F := maioranaMcFarland1 π φ
      Fintype.card (GaloisField 2 2) = 2 ^ 2 ∧
        (∀ z : GaloisField 2 2, preimageCard π z = 0 ∨ preimageCard π z = 2) ∧
        (0 : GaloisField 2 2) ∈ imageFinset π ∧
        π 0 = 0 ∧ π 1 = 0 ∧
        IsTPlateaued (p := 2) (prodTracePairing 2 (GaloisField 2 2) (GaloisField 2 2))
          (tracePairing 2 (GaloisField 2 2)) 2 F ∧
        Function.Surjective F ∧
        IsAlmostBalanced (p := 2) (prodTracePairing 2 (GaloisField 2 2) (GaloisField 2 2))
          (tracePairing 2 (GaloisField 2 2)) F ∧
        preimageCard F 0 = 10 ∧
        ∀ α : GaloisField 2 2, α ≠ 0 → preimageCard F α = 2 := by
  let instF : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let instD : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  refine ⟨instF, instD, ?_⟩
  intro π φ F
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  have hπ0 : π 0 = 0 := by simp [π]
  have hπ1 : π 1 = 0 := by
    change (1 : GaloisField 2 2) ^ 2 + 1 = 0
    rw [one_pow, add_self_eq_zero_of_algebra_zmod_two 1]
  have hπ : ∀ z : GaloisField 2 2, preimageCard π z = 0 ∨ preimageCard π z = 2 :=
    preimageCard_sq_add_self_zero_or_two
  have hplat := isTPlateaued_maioranaMcFarland1 π φ hπ
  obtain ⟨hsurj, hpre0, hpre_other, -, -, -, hab⟩ :=
    prop_mm1_case2 (m := 2) (φ := φ) (by decide) hcard hπ zero_ne_one hπ0 hπ1 (β := 0) rfl rfl
  refine ⟨hcard, hπ, (mem_imageFinset π 0).mpr ⟨0, hπ0⟩, hπ0, hπ1, hplat, hsurj, hab, ?_,
    hpre_other⟩
  rw [hpre0]
  norm_num

/-- Intended-domain witnesses on $\mathbb{F}_{2^2}$ (`GaloisField 2 2`, $m = 2$) for the balanced
($0 \notin \mathrm{im}(\pi)$) and two-peak ($\varphi(0) \ne \varphi(1)$) Maiorana–McFarland
regimes: shifting $\pi_0(y) = y^2 + y$ outside its image gives a $2$-to-$1$ map $\pi_1$ with
$0 \notin \mathrm{im}(\pi_1)$ whose Maiorana–McFarland function is $2$-plateaued and balanced,
while $\pi_0$ with $\varphi = \mathrm{id}$ is $2$-plateaued and surjective with fiber sizes
$6, 6, 2, 2$. -/
theorem mm1_cases1_and_3_galoisField_two_two_witness :
    ∃ (_ : Fintype (GaloisField 2 2)) (_ : DecidableEq (GaloisField 2 2))
      (c : GaloisField 2 2),
      let π₀ : GaloisField 2 2 → GaloisField 2 2 := fun y ↦ y ^ 2 + y
      let π₁ : GaloisField 2 2 → GaloisField 2 2 := fun y ↦ y ^ 2 + y + c
      let F₁ := maioranaMcFarland1 π₁ (fun _ ↦ 0)
      let F₃ := maioranaMcFarland1 π₀ id
      (∀ z : GaloisField 2 2, preimageCard π₁ z = 0 ∨ preimageCard π₁ z = 2) ∧
        (0 : GaloisField 2 2) ∉ imageFinset π₁ ∧
        IsTPlateaued (p := 2) (prodTracePairing 2 (GaloisField 2 2) (GaloisField 2 2))
          (tracePairing 2 (GaloisField 2 2)) 2 F₁ ∧
        IsBalanced F₁ ∧
        Function.Surjective F₃ ∧
        preimageCard F₃ 0 = 6 ∧
        preimageCard F₃ 1 = 6 ∧
        ∀ α : GaloisField 2 2, α ≠ 0 → α ≠ 1 → preimageCard F₃ α = 2 := by
  let instF : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let instD : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  let π₀ : GaloisField 2 2 → GaloisField 2 2 := fun y ↦ y ^ 2 + y
  have hπ₀0 : π₀ 0 = 0 := by simp [π₀]
  have hπ₀1 : π₀ 1 = 0 := by
    change (1 : GaloisField 2 2) ^ 2 + 1 = 0
    rw [one_pow, add_self_eq_zero_of_algebra_zmod_two 1]
  have him_lt : (imageFinset π₀).card < Fintype.card (GaloisField 2 2) := by
    have hsub : imageFinset π₀ ⊆ (Finset.univ.erase (1 : GaloisField 2 2)).image π₀ := by
      intro z hz
      obtain ⟨y, rfl⟩ := (mem_imageFinset π₀ z).mp hz
      by_cases hy : y = 1
      · rw [hy, hπ₀1, ← hπ₀0]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨zero_ne_one, Finset.mem_univ 0⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩, rfl⟩
    calc (imageFinset π₀).card ≤ ((Finset.univ.erase (1 : GaloisField 2 2)).image π₀).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase (1 : GaloisField 2 2)).card := Finset.card_image_le
      _ < Fintype.card (GaloisField 2 2) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hcard]; norm_num
  have hne_univ : imageFinset π₀ ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ] at him_lt; exact lt_irrefl _ him_lt
  have hex : ∃ c : GaloisField 2 2, c ∉ imageFinset π₀ := by
    by_contra! hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨c, hc⟩ := hex
  refine ⟨instF, instD, c, ?_⟩
  intro π₀' π₁ F₁ F₃
  have hπ₁ : ∀ z : GaloisField 2 2, preimageCard π₁ z = 0 ∨ preimageCard π₁ z = 2 := fun z ↦ by
    rw [show π₁ = fun y ↦ π₀ y + c from rfl, preimageCard_add_const]
    exact preimageCard_sq_add_self_zero_or_two (z - c)
  have h0_notMem : (0 : GaloisField 2 2) ∉ imageFinset π₁ := by
    intro hmem
    obtain ⟨y, hy⟩ := (mem_imageFinset π₁ 0).mp hmem
    apply hc
    rw [mem_imageFinset]
    refine ⟨y, ?_⟩
    have hadd := congrArg (· + c) hy
    simp only [π₁, zero_add] at hadd
    have hlhs : y ^ 2 + y + c + c = π₀ y + (c + c) := by simp [π₀, add_assoc]
    rw [hlhs, add_self_eq_zero_of_algebra_zmod_two c, add_zero] at hadd
    exact hadd
  have hplat₁ := isTPlateaued_maioranaMcFarland1 π₁ (fun _ ↦ 0) hπ₁
  obtain ⟨-, hbal₁, -, -⟩ := prop_mm1_case1 (φ := fun _ ↦ 0) h0_notMem
  have hπ₀ : ∀ z : GaloisField 2 2, preimageCard π₀' z = 0 ∨ preimageCard π₀' z = 2 :=
    preimageCard_sq_add_self_zero_or_two
  obtain ⟨hsurj₃, hpre₃_0, hpre₃_1, hpre₃_other⟩ :=
    prop_mm1_case3 (m := 2) (φ := id) hcard hπ₀ zero_ne_one hπ₀0 hπ₀1 (β₁ := 0) (β₂ := 1)
      rfl rfl zero_ne_one
  refine ⟨hπ₁, h0_notMem, hplat₁, hbal₁, hsurj₃, ?_, ?_, hpre₃_other⟩
  · rw [hpre₃_0]; norm_num
  · rw [hpre₃_1]; norm_num

end MaioranaMcFarland1

/-! ### Second Maiorana–McFarland Construction and Fiber Cardinalities -/

section MaioranaMcFarland2

/-- Second Maiorana–McFarland map $F(x, y) = (x \pi(y), x \pi(y)^{2^i})$ on
$E \times E \to E \times E$. -/
def maioranaMcFarland2 {E : Type*} [Mul E] [Pow E ℕ] (π : E → E) (i : ℕ) (xy : E × E) : E × E :=
  (xy.1 * π xy.2, xy.1 * (π xy.2) ^ (2 ^ i))

lemma maioranaMcFarland2_def {E : Type*} [Mul E] [Pow E ℕ] (π : E → E) (i : ℕ) (xy : E × E) :
    maioranaMcFarland2 π i xy = (xy.1 * π xy.2, xy.1 * (π xy.2) ^ (2 ^ i)) := by rfl

@[simp, grind =]
lemma maioranaMcFarland2_apply {E : Type*} [Mul E] [Pow E ℕ] (π : E → E) (i : ℕ) (xy : E × E) :
    maioranaMcFarland2 π i xy = (xy.1 * π xy.2, xy.1 * (π xy.2) ^ (2 ^ i)) := by rfl

private lemma two_pow_add_sub_one (a q : ℕ) :
    2 ^ (a + q) - 1 = (2 ^ a - 1) * 2 ^ q + (2 ^ q - 1) := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hq : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
  have hmul : (2 ^ a - 1) * 2 ^ q + 2 ^ q = 2 ^ (a + q) := by
    calc (2 ^ a - 1) * 2 ^ q + 2 ^ q = (2 ^ a - 1 + 1) * 2 ^ q := by ring
      _ = 2 ^ a * 2 ^ q := by rw [Nat.sub_add_cancel ha]
      _ = 2 ^ (a + q) := by rw [← pow_add]
  omega

private lemma gcd_two_pow_sub_one (a b : ℕ) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ Nat.gcd a b - 1 := by
  induction hN : a + b using Nat.strong_induction_on generalizing a b with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · rcases le_or_gt a b with hab | hba
        · let q := b - a
          have hb_eq : b = a + q := (Nat.add_sub_of_le hab).symm
          have hlt : a + q < N := by omega
          rw [hb_eq, two_pow_add_sub_one a q, Nat.gcd_mul_left_add_right,
            ih (a + q) hlt a q rfl, Nat.add_comm a q, Nat.gcd_add_self_right]
        · let q := a - b
          have ha_eq : a = b + q := (Nat.add_sub_of_le hba.le).symm
          have hlt : q + b < N := by omega
          rw [ha_eq, two_pow_add_sub_one b q, Nat.gcd_comm, Nat.gcd_mul_left_add_right,
            Nat.gcd_comm, ih (q + b) hlt q b rfl, Nat.add_comm b q, Nat.gcd_add_self_left]

private lemma eq_of_pow_two_pow_sub_one_eq {E : Type*} [Field E] [Fintype E] {m i : ℕ}
    (hcard : Fintype.card E = 2 ^ m) (hi : Nat.Coprime i m) {u u' : E}
    (hu : u ≠ 0) (hu' : u' ≠ 0) (hpow : u ^ (2 ^ i - 1) = u' ^ (2 ^ i - 1)) :
    u = u' := by
  classical
  let z : Eˣ := Units.mk0 u hu * (Units.mk0 u' hu')⁻¹
  have hz_pow_i : z ^ (2 ^ i - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
      Units.val_mk0, mul_pow, inv_pow, hpow,
      mul_inv_cancel₀ (pow_ne_zero (2 ^ i - 1) hu'), Units.val_one]
  have hz_pow_m : z ^ (2 ^ m - 1) = 1 := by
    have hcard_units : Fintype.card Eˣ = 2 ^ m - 1 := by
      rw [Fintype.card_units, hcard]
    rw [← hcard_units]
    exact pow_card_eq_one
  have hdvd : orderOf z ∣ Nat.gcd (2 ^ i - 1) (2 ^ m - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz_pow_i) (orderOf_dvd_of_pow_eq_one hz_pow_m)
  rw [gcd_two_pow_sub_one, hi.gcd_eq_one] at hdvd
  have hz1 : z = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  have hmk : Units.mk0 u hu = Units.mk0 u' hu' := mul_inv_eq_one.mp hz1
  exact congrArg Units.val hmk

private lemma walshTransform_maioranaMcFarland2 {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {π : E → E} (hπ : Function.Bijective π) (i : ℕ) (b a : E × E) :
    walshTransform (p := 2) (prodTracePairing 2 E E) (prodTracePairing 2 E E)
        (maioranaMcFarland2 π i) b a =
      (Fintype.card E : ℂ) *
        ∑ u ∈ preimageFinset (fun u : E ↦ b.1 * u + b.2 * u ^ (2 ^ i)) a.1,
          ZMod.stdAddChar (N := 2)
            (-Algebra.trace (ZMod 2) E (a.2 * (Equiv.ofBijective π hπ).symm u)) := by
  rw [walshTransform_def, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ y : E,
      (∑ x : E, ZMod.stdAddChar (N := 2)
        (prodTracePairing 2 E E b (maioranaMcFarland2 π i (x, y)) -
          prodTracePairing 2 E E a (x, y))) =
      ZMod.stdAddChar (N := 2) (-Algebra.trace (ZMod 2) E (a.2 * y)) *
        if b.1 * π y + b.2 * (π y) ^ (2 ^ i) = a.1 then (Fintype.card E : ℂ) else 0 := fun y ↦ by
    have hsplit : ∀ x : E,
        ZMod.stdAddChar (N := 2)
          (prodTracePairing 2 E E b (maioranaMcFarland2 π i (x, y)) -
            prodTracePairing 2 E E a (x, y)) =
        ZMod.stdAddChar (N := 2) (-Algebra.trace (ZMod 2) E (a.2 * y)) *
          ZMod.stdAddChar (N := 2)
            (tracePairing 2 E (b.1 * π y + b.2 * (π y) ^ (2 ^ i) - a.1) x) := fun x ↦ by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [maioranaMcFarland2_apply, prodTracePairing_apply, tracePairing_apply]
      rw [← map_add (Algebra.trace (ZMod 2) E), ← map_add (Algebra.trace (ZMod 2) E),
        ← map_sub (Algebra.trace (ZMod 2) E), ← map_neg (Algebra.trace (ZMod 2) E),
        ← map_add (Algebra.trace (ZMod 2) E)]
      congr 1
      ring
    simp_rw [hsplit, ← Finset.mul_sum, sum_stdAddChar_tracePairing, sub_eq_zero]
  simp_rw [hinner, mul_ite, mul_zero]
  let e := Equiv.ofBijective π hπ
  have hbij := Fintype.sum_bijective e e.bijective
    (fun y ↦ if b.1 * π y + b.2 * (π y) ^ (2 ^ i) = a.1 then
      ZMod.stdAddChar (N := 2) (-Algebra.trace (ZMod 2) E (a.2 * y)) * (Fintype.card E : ℂ) else 0)
    (fun u ↦ if b.1 * u + b.2 * u ^ (2 ^ i) = a.1 then
      ZMod.stdAddChar (N := 2) (-Algebra.trace (ZMod 2) E (a.2 * e.symm u)) *
        (Fintype.card E : ℂ) else 0)
    (fun y ↦ by
      have hey : e y = π y := rfl
      have hsymm : e.symm (e y) = y := e.symm_apply_apply y
      rw [← hey, hsymm])
  rw [hbij, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun u _ ↦ mul_comm _ _
  ext u
  simp [mem_preimageFinset]

/-- Component classification for `maioranaMcFarland2 π i` when $\pi$ is a bijection on a finite
field $E$ of cardinality $2^m$ and $\gcd(i, m) = 1$: every nonzero component $b = (b_1, b_2)$ is
bent when $b_1 = 0$ or $b_2 = 0$, and semi-bent ($2$-plateaued on dimension $2m$) when
$b_1 \ne 0$ and $b_2 \ne 0$. -/
theorem maioranaMcFarland2_component_bent_or_semiBent {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {m i : ℕ} (hcard : Fintype.card E = 2 ^ m)
    {π : E → E} (hπ : Function.Bijective π) (hi : Nat.Coprime i m)
    {b : E × E} (hb : b ≠ 0) :
    ((b.1 = 0 ∨ b.2 = 0) →
      IsBentScalar (p := 2) (prodTracePairing 2 E E)
        (fun xy ↦ prodTracePairing 2 E E b (maioranaMcFarland2 π i xy))) ∧
    ((b.1 ≠ 0 ∧ b.2 ≠ 0) →
      IsSemiBentScalar (p := 2) (prodTracePairing 2 E E) (2 * m)
        (fun xy ↦ prodTracePairing 2 E E b (maioranaMcFarland2 π i xy))) := by
  classical
  let g : E → E := fun u ↦ b.1 * u + b.2 * u ^ (2 ^ i)
  have htwo : ∀ x : E, x + x = 0 := add_self_eq_zero_of_algebra_zmod_two
  have hg_add : ∀ u v : E, g (u + v) = g u + g v := fun u v ↦ by
    simp only [g, mul_add, add_pow_two_pow]
    ring
  have hg0 : g 0 = 0 := by simp [g, zero_pow (pow_ne_zero i two_ne_zero)]
  have h1le_pow : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  have hpow_split : ∀ z : E, z ^ (2 ^ i) = z ^ (2 ^ i - 1) * z := fun z ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel h1le_pow, pow_succ]
  refine ⟨fun hb_or ↦ ?_, fun ⟨hb1, hb2⟩ ↦ ?_⟩
  · rw [isBentScalar_iff]
    intro a
    rw [← walshTransform_eq_scalarWalshTransform, walshTransform_maioranaMcFarland2 hπ i b a]
    have hg_bij : Function.Bijective g := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun u v huv ↦ ?_, rfl⟩
      have hdiff : g (u + v) = 0 := by rw [hg_add, huv, htwo]
      have huv0 : u + v = 0 := by
        rcases hb_or with hb1 | hb2
        · have hb2_ne : b.2 ≠ 0 := fun h ↦ hb (Prod.ext hb1 h)
          simp only [g, hb1, zero_mul, zero_add, mul_eq_zero, hb2_ne, false_or] at hdiff
          exact eq_zero_of_pow_eq_zero hdiff
        · have hb1_ne : b.1 ≠ 0 := fun h ↦ hb (Prod.ext h hb2)
          simp only [g, hb2, zero_mul, add_zero, mul_eq_zero, hb1_ne, false_or] at hdiff
          exact hdiff
      have hadd := congrArg (· + v) huv0
      simpa [add_assoc, htwo v] using hadd
    obtain ⟨u₀, hu₀⟩ := hg_bij.surjective a.1
    have hsing : preimageFinset g a.1 = {u₀} := by
      ext u
      simp only [mem_preimageFinset, Finset.mem_singleton]
      exact ⟨fun hu ↦ hg_bij.injective (hu.trans hu₀.symm), fun h ↦ h ▸ hu₀⟩
    rw [show (fun u : E ↦ b.1 * u + b.2 * u ^ (2 ^ i)) = g from rfl, hsing, Finset.sum_singleton,
      norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, Complex.norm_natCast,
      Fintype.card_prod]
    push_cast
    ring
  · rw [isSemiBentScalar_iff]
    have hcard_prod : Fintype.card (E × E) = 2 ^ (2 * m) := by
      rw [Fintype.card_prod, hcard, ← pow_add, ← two_mul]
    refine ⟨hcard_prod, Or.inr ⟨rfl, ⟨m, two_mul m⟩, ?_⟩⟩
    rw [isTPlateauedScalar_iff]
    intro a
    rw [← walshTransform_eq_scalarWalshTransform, walshTransform_maioranaMcFarland2 hπ i b a]
    have hinj_units : Function.Injective (fun w : Eˣ ↦ w ^ (2 ^ i - 1)) := fun w₁ w₂ hw ↦ by
      apply Units.ext
      exact eq_of_pow_two_pow_sub_one_eq hcard hi w₁.ne_zero w₂.ne_zero (by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hw)
    have hsurj_units : Function.Surjective (fun w : Eˣ ↦ w ^ (2 ^ i - 1)) :=
      Finite.injective_iff_surjective.mp hinj_units
    obtain ⟨w₀, hw₀⟩ := hsurj_units (Units.mk0 (b.2⁻¹ * b.1) (mul_ne_zero (inv_ne_zero hb2) hb1))
    let u₀ : E := w₀
    have hu₀_ne : u₀ ≠ 0 := w₀.ne_zero
    have hu₀_pow : u₀ ^ (2 ^ i - 1) = b.2⁻¹ * b.1 := by
      have hv := congrArg Units.val hw₀
      simpa [u₀, Units.val_pow_eq_pow_val] using hv
    have hg_ker : ∀ u : E, g u = 0 ↔ u = 0 ∨ u = u₀ := fun u ↦ by
      by_cases hu : u = 0
      · subst hu; simp [hg0]
      · simp only [hu, false_or]
        change b.1 * u + b.2 * u ^ (2 ^ i) = 0 ↔ u = u₀
        rw [hpow_split u]
        constructor
        · intro h
          have h1 : b.2 * u ^ (2 ^ i - 1) * u = b.1 * u := by
            have hadd := congrArg (fun t ↦ t + b.1 * u) h
            simp only [zero_add] at hadd
            have hlhs : b.1 * u + b.2 * (u ^ (2 ^ i - 1) * u) + b.1 * u =
                (b.1 * u + b.1 * u) + b.2 * u ^ (2 ^ i - 1) * u := by ring
            rw [hlhs, htwo (b.1 * u), zero_add] at hadd
            exact hadd
          have h2 : b.2 * u ^ (2 ^ i - 1) = b.1 := mul_right_cancel₀ hu h1
          have h3 : u ^ (2 ^ i - 1) = b.2⁻¹ * b.1 := by rw [← h2, inv_mul_cancel_left₀ hb2]
          exact eq_of_pow_two_pow_sub_one_eq hcard hi hu hu₀_ne (h3.trans hu₀_pow.symm)
        · rintro rfl
          have hprod : b.2 * (b.2⁻¹ * b.1 * u₀) = b.1 * u₀ := by
            rw [← mul_assoc, mul_inv_cancel_left₀ hb2]
          rw [hu₀_pow, hprod, htwo]
    by_cases ha1 : a.1 ∈ imageFinset g
    · obtain ⟨v₀, hv₀⟩ := (mem_imageFinset g a.1).mp ha1
      have hpair : preimageFinset g a.1 = {v₀, v₀ + u₀} := by
        ext u
        simp only [mem_preimageFinset, Finset.mem_insert, Finset.mem_singleton]
        have hker : g u = a.1 ↔ g (u + v₀) = 0 := by
          rw [hg_add, ← hv₀]
          exact ⟨fun h ↦ by rw [h, htwo], fun h ↦ by
            have hadd := congrArg (· + g v₀) h
            simpa [add_assoc, htwo (g v₀)] using hadd⟩
        rw [hker, hg_ker]
        refine or_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h, htwo]⟩
          ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hadd := congrArg (· + v₀) h
          simpa [add_assoc, htwo v₀] using hadd
        · have hadd := congrArg (fun t ↦ v₀ + t) h
          have hlhs : v₀ + (u + v₀) = u + (v₀ + v₀) := by ring
          rwa [hlhs, htwo v₀, add_zero] at hadd
        · rw [h]
          have hlhs : v₀ + u₀ + v₀ = (v₀ + v₀) + u₀ := by ring
          rw [hlhs, htwo v₀, zero_add]
      have hne_pair : v₀ ≠ v₀ + u₀ := fun h ↦ hu₀_ne (by simpa using h.symm)
      rw [show (fun u : E ↦ b.1 * u + b.2 * u ^ (2 ^ i)) = g from rfl, hpair,
        Finset.sum_pair hne_pair, norm_mul, mul_pow, Complex.norm_natCast,
        norm_sq_add_stdAddChar_two]
      split_ifs
      · right
        rw [Fintype.card_prod]
        push_cast
        ring
      · left
        ring
    · have hempty : preimageFinset g a.1 = ∅ := by
        have hc := preimageCard_eq_zero_of_notMem_imageFinset ha1
        rwa [preimageCard_def, Finset.card_eq_zero] at hc
      left
      rw [show (fun u : E ↦ b.1 * u + b.2 * u ^ (2 ^ i)) = g from rfl, hempty]
      simp

/-- When $\pi$ is a bijection on a finite field $E$ of cardinality $2^m$ and $\gcd(i, m) = 1$,
`maioranaMcFarland2 π i` is a vectorial plateaued function with respect to `prodTracePairing 2 E E`.
-/
theorem isPlateaued_maioranaMcFarland2 {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {m i : ℕ} (hcard : Fintype.card E = 2 ^ m)
    {π : E → E} (hπ : Function.Bijective π) (hi : Nat.Coprime i m) :
    IsPlateaued (p := 2) (prodTracePairing 2 E E) (prodTracePairing 2 E E)
      (maioranaMcFarland2 π i) := by
  classical
  rw [isPlateaued_iff]
  intro b hb
  obtain ⟨hbent, hsemi⟩ := maioranaMcFarland2_component_bent_or_semiBent hcard hπ hi hb
  by_cases h0 : b.1 = 0 ∨ b.2 = 0
  · exact ⟨0, (isBentScalar_iff_isTPlateauedScalar_zero _
      (fun _ h ↦ prodTracePairing_eq_zero_of_forall_right 2 E E h) _).mp (hbent h0)⟩
  · push Not at h0
    have hs := (isSemiBentScalar_iff (p := 2) (prodTracePairing 2 E E) (2 * m) _).mp (hsemi h0)
    rcases hs.2 with ⟨_, h1⟩ | ⟨_, _, h2⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩

/-- For $1 \le m$, a finite field $E$ of cardinality $2^m$, a bijection $\pi : E \to E$ with
$\pi(y^*) = 0$, and $i \in \mathbb{N}$ coprime to $m$, the map
$F(x, y) = (x \pi(y), x \pi(y)^{2^i})$ satisfies $|F^{-1}(0, 0)| = 2^{m+1} - 1$ and
$|F^{-1}(\alpha)| = 1$ for every $\alpha \in \mathrm{im}(F) \setminus \{(0, 0)\}$. -/
theorem prop_mm2 {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {m i : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card E = 2 ^ m)
    {π : E → E} (hπ : Function.Bijective π) {yStar : E} (hyStar : π yStar = 0)
    (hi : Nat.Coprime i m) :
    preimageCard (maioranaMcFarland2 π i) (0, 0) = 2 ^ (m + 1) - 1 ∧
      ∀ α ∈ (imageFinset (maioranaMcFarland2 π i)).erase (0, 0),
        preimageCard (maioranaMcFarland2 π i) α = 1 := by
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hπ_zero_iff : ∀ y : E, π y = 0 ↔ y = yStar := fun y ↦
    ⟨fun hy ↦ hπ.injective (hy.trans hyStar.symm), fun hy ↦ hy ▸ hyStar⟩
  have hzero_iff : ∀ x y : E, maioranaMcFarland2 π i (x, y) = (0, 0) ↔ x = 0 ∨ y = yStar := by
    intro x y
    rw [maioranaMcFarland2_apply, Prod.mk.injEq, mul_eq_zero, mul_eq_zero, hπ_zero_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [hyStar, zero_pow (pow_ne_zero i two_ne_zero)])
  refine ⟨?_, fun α hα ↦ ?_⟩
  · let s₁ : Finset (E × E) := ({0} : Finset E) ×ˢ Finset.univ
    let s₂ : Finset (E × E) := Finset.univ ×ˢ ({yStar} : Finset E)
    have hpre_eq : preimageFinset (maioranaMcFarland2 π i) (0, 0) = s₁ ∪ s₂ := by
      ext ⟨x, y⟩
      rw [mem_preimageFinset, hzero_iff]
      simp [s₁, s₂, eq_comm]
    have hinter : s₁ ∩ s₂ = {(0, yStar)} := by
      ext ⟨x, y⟩
      simp [s₁, s₂, eq_comm, and_comm]
    have hcard_union := Finset.card_union_add_card_inter s₁ s₂
    have hs₁ : s₁.card = 2 ^ m := by simp [s₁, hcard]
    have hs₂ : s₂.card = 2 ^ m := by simp [s₂, hcard]
    have hs₁₂ : (s₁ ∩ s₂).card = 1 := by rw [hinter, Finset.card_singleton]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [preimageCard_def, hpre_eq]
    omega
  · obtain ⟨hα0, hα_mem⟩ := Finset.mem_erase.mp hα
    obtain ⟨xy₀, hxy₀⟩ := (mem_imageFinset _ α).mp hα_mem
    have hsub_sing : preimageFinset (maioranaMcFarland2 π i) α = {xy₀} := by
      ext ⟨x, y⟩
      simp only [mem_preimageFinset, Finset.mem_singleton]
      refine ⟨fun hxy ↦ ?_, fun h ↦ by rw [h, hxy₀]⟩
      obtain ⟨x₀, y₀⟩ := xy₀
      have hne_zero : maioranaMcFarland2 π i (x, y) ≠ (0, 0) := by rwa [hxy]
      have hne_zero₀ : maioranaMcFarland2 π i (x₀, y₀) ≠ (0, 0) := by rwa [hxy₀]
      rw [Ne, hzero_iff, not_or] at hne_zero hne_zero₀
      obtain ⟨hx, hy⟩ := hne_zero
      obtain ⟨hx₀, hy₀⟩ := hne_zero₀
      have hu : π y ≠ 0 := fun h ↦ hy ((hπ_zero_iff y).mp h)
      have hu₀ : π y₀ ≠ 0 := fun h ↦ hy₀ ((hπ_zero_iff y₀).mp h)
      have heq : maioranaMcFarland2 π i (x, y) = maioranaMcFarland2 π i (x₀, y₀) :=
        hxy.trans hxy₀.symm
      rw [maioranaMcFarland2_apply, maioranaMcFarland2_apply, Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have hcross : (x₀ * π y₀) * (π y) ^ (2 ^ i) = (x₀ * (π y₀) ^ (2 ^ i)) * π y := by
        rw [← h1, ← h2]; ring
      have h1le_pow : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
      have hpow_split : ∀ z : E, z ^ (2 ^ i) = z ^ (2 ^ i - 1) * z := fun z ↦ by
        conv_lhs => rw [← Nat.sub_add_cancel h1le_pow, pow_succ]
      rw [hpow_split (π y), hpow_split (π y₀)] at hcross
      have hprod_eq : (x₀ * π y₀ * π y) * (π y) ^ (2 ^ i - 1) =
          (x₀ * π y₀ * π y) * (π y₀) ^ (2 ^ i - 1) := by
        linear_combination hcross
      have hprod_ne : x₀ * π y₀ * π y ≠ 0 := mul_ne_zero (mul_ne_zero hx₀ hu₀) hu
      have hpow_eq : (π y) ^ (2 ^ i - 1) = (π y₀) ^ (2 ^ i - 1) :=
        mul_left_cancel₀ hprod_ne hprod_eq
      have hu_eq : π y = π y₀ := eq_of_pow_two_pow_sub_one_eq hcard hi hu hu₀ hpow_eq
      have hy_eq : y = y₀ := hπ.injective hu_eq
      subst hy_eq
      exact Prod.ext (mul_right_cancel₀ hu h1) rfl
    rw [preimageCard_def, hsub_sing, Finset.card_singleton]

/-- Image cardinality of `maioranaMcFarland2 π i` under the hypotheses of the second
Maiorana–McFarland construction: $|\mathrm{im}(F)| = 2^{2m} - 2^{m+1} + 2$. -/
theorem card_imageFinset_maioranaMcFarland2 {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {m i : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card E = 2 ^ m)
    {π : E → E} (hπ : Function.Bijective π) {yStar : E} (hyStar : π yStar = 0)
    (hi : Nat.Coprime i m) :
    (imageFinset (maioranaMcFarland2 π i)).card = 2 ^ (2 * m) - 2 ^ (m + 1) + 2 := by
  obtain ⟨hpre0, hpre1⟩ := prop_mm2 hm hcard hπ hyStar hi
  have h0_mem : ((0 : E), (0 : E)) ∈ imageFinset (maioranaMcFarland2 π i) := by
    rw [mem_imageFinset]
    exact ⟨(0, yStar), by simp [maioranaMcFarland2_apply]⟩
  have hsum := sum_imageFinset_preimageCard (maioranaMcFarland2 π i)
  rw [Fintype.card_prod, hcard, ← pow_add, ← two_mul] at hsum
  have hsplit := Finset.add_sum_erase (imageFinset (maioranaMcFarland2 π i))
    (preimageCard (maioranaMcFarland2 π i)) h0_mem
  rw [hpre0, hsum, Finset.sum_congr rfl hpre1, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem h0_mem] at hsplit
  have hcard_pos : 1 ≤ (imageFinset (maioranaMcFarland2 π i)).card :=
    Finset.card_pos.mpr ⟨(0, 0), h0_mem⟩
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hpow_le : 2 ^ (m + 1) ≤ 2 ^ (2 * m) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Under the hypotheses of Proposition 5.10 ($1 \le m$, $\pi$ bijective on $|E| = 2^m$ with
$\pi(y^*) = 0$, and $\gcd(i, m) = 1$), `maioranaMcFarland2 π i` is non-surjective and almost
balanced of type `(+)` (`IsAlmostBalancedPos`, hence `IsAlmostBalanced`). -/
theorem isAlmostBalanced_maioranaMcFarland2 {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {m i : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card E = 2 ^ m)
    {π : E → E} (hπ : Function.Bijective π) {yStar : E} (hyStar : π yStar = 0)
    (hi : Nat.Coprime i m) :
    ¬ Function.Surjective (maioranaMcFarland2 π i) ∧
      IsAlmostBalancedPos (p := 2) (prodTracePairing 2 E E) (prodTracePairing 2 E E)
        (maioranaMcFarland2 π i) ∧
      IsAlmostBalanced (p := 2) (prodTracePairing 2 E E) (prodTracePairing 2 E E)
        (maioranaMcFarland2 π i) := by
  set F := maioranaMcFarland2 π i
  obtain ⟨hpre0_raw, hpre1_raw⟩ := prop_mm2 hm hcard hπ hyStar hi
  have hpre0 : preimageCard F (0, 0) = 2 ^ (m + 1) - 1 := hpre0_raw
  have hpre1 : ∀ α ∈ (imageFinset F).erase (0, 0), preimageCard F α = 1 := hpre1_raw
  have him_card : (imageFinset F).card = 2 ^ (2 * m) - 2 ^ (m + 1) + 2 :=
    card_imageFinset_maioranaMcFarland2 hm hcard hπ hyStar hi
  have hright : ∀ y : E × E, (∀ b : E × E, prodTracePairing 2 E E b y = 0) → y = 0 :=
    fun _ h ↦ prodTracePairing_eq_zero_of_forall_right 2 E E h
  have h0_mem : ((0 : E), (0 : E)) ∈ imageFinset F :=
    (mem_imageFinset F (0, 0)).mpr ⟨(0, yStar), by simp [F, maioranaMcFarland2_apply]⟩
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hpow_gt2 : 2 < 2 ^ (m + 1) := by rw [pow_succ]; omega
  have hpow_le : 2 ^ (m + 1) ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hnot_surj : ¬ Function.Surjective F := fun hsurj ↦ by
    have huniv : (imageFinset F).card = Fintype.card (E × E) := by
      rw [(surjective_iff_imageFinset_eq_univ F).mp hsurj, Finset.card_univ]
    rw [him_card, Fintype.card_prod, hcard, ← pow_add, ← two_mul] at huniv
    omega
  have herase_pos : 0 < ((imageFinset F).erase (0, 0)).card := by
    rw [Finset.card_erase_of_mem h0_mem, him_card]; omega
  obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp herase_pos
  have hα₀_card : preimageCard F α₀ = 1 := hpre1 α₀ hα₀
  have hΞ : imbalanceDefect (p := 2) (prodTracePairing 2 E E) (prodTracePairing 2 E E) F ≠ 0 :=
    fun h0 ↦ by
      have hb0 := preimageCard_bounds_imbalanceDefect (prodTracePairing 2 E E)
        (prodTracePairing 2 E E) hright F h0_mem
      have hb1 := preimageCard_bounds_imbalanceDefect (prodTracePairing 2 E E)
        (prodTracePairing 2 E E) hright F (Finset.mem_erase.mp hα₀).2
      rw [h0, sub_zero, add_zero] at hb0 hb1
      have heq_N : preimageCard F (0, 0) = preimageCard F α₀ :=
        Nat.cast_injective (by linarith [hb0.1, hb0.2, hb1.1, hb1.2] :
          (preimageCard F (0, 0) : ℝ) = (preimageCard F α₀ : ℝ))
      omega
  have hgt_avg : (Fintype.card (E × E) : ℝ) / ((imageFinset F).card : ℝ) <
      (preimageCard F (0, 0) : ℝ) := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(0, 0), h0_mem⟩))]
    have hnat_lt : Fintype.card (E × E) < preimageCard F (0, 0) * (imageFinset F).card := by
      rw [Fintype.card_prod, hcard, ← pow_add, ← two_mul, hpre0, him_card]
      set X : ℕ := 2 ^ m
      let Y : ℕ := X - 1
      have hY1 : 1 ≤ Y := by omega
      have hX_eq : X = Y + 1 := by omega
      rw [show 2 ^ (2 * m) = X * X by rw [mul_comm 2 m, pow_mul, sq],
        show 2 ^ (m + 1) = 2 * X by rw [pow_succ, mul_comm], hX_eq,
        show 2 * (Y + 1) - 1 = 2 * Y + 1 by omega,
        show (Y + 1) * (Y + 1) - 2 * (Y + 1) + 2 = Y * Y + 1 by
          zify [show 2 * (Y + 1) ≤ (Y + 1) * (Y + 1) by nlinarith]; ring]
      have hY3 : 1 ≤ Y * (Y * Y) := by nlinarith
      nlinarith
    exact_mod_cast hnat_lt
  have hΞ_nn : 0 ≤ imbalanceDefect (p := 2) (prodTracePairing 2 E E)
      (prodTracePairing 2 E E) F := by
    rw [imbalanceDefect_def]
    exact Real.sqrt_nonneg _
  have hPos : IsAlmostBalancedPos (p := 2) (prodTracePairing 2 E E) (prodTracePairing 2 E E) F := by
    rw [isAlmostBalancedPos_iff]
    refine ⟨hΞ, (0, 0), h0_mem, ?_⟩
    rcases preimageCard_eq_bound_of_const_on_erase (prodTracePairing 2 E E)
        (prodTracePairing 2 E E) hright hΞ h0_mem hpre1 with hneg | hpos
    · linarith
    · exact hpos
  exact ⟨hnot_surj, hPos,
    (isAlmostBalanced_def (prodTracePairing 2 E E) (prodTracePairing 2 E E) F).symm ▸ Or.inr hPos⟩

/-- Concrete intended-domain witness on $\mathbb{F}_{2^2}$ (`GaloisField 2 2`, $m = 2$, $i = 1$,
$\pi = \mathrm{id}$): $F(x, y) = (x y, x y^2)$ is plateaued, non-surjective, and almost balanced,
with $|F^{-1}(0, 0)| = 7$, $9$ nonzero image elements each of fiber cardinality $1$, and total
image size $10$. -/
theorem mm2_galoisField_two_two_witness :
    ∃ (_ : Fintype (GaloisField 2 2)) (_ : DecidableEq (GaloisField 2 2)),
      let F := maioranaMcFarland2 (id : GaloisField 2 2 → GaloisField 2 2) 1
      Fintype.card (GaloisField 2 2) = 2 ^ 2 ∧
        Nat.Coprime 1 2 ∧
        IsPlateaued (p := 2) (prodTracePairing 2 (GaloisField 2 2) (GaloisField 2 2))
          (prodTracePairing 2 (GaloisField 2 2) (GaloisField 2 2)) F ∧
        IsAlmostBalanced (p := 2) (prodTracePairing 2 (GaloisField 2 2) (GaloisField 2 2))
          (prodTracePairing 2 (GaloisField 2 2) (GaloisField 2 2)) F ∧
        preimageCard F (0, 0) = 7 ∧
        ((imageFinset F).erase (0, 0)).card = 9 ∧
        (∀ α ∈ (imageFinset F).erase (0, 0), preimageCard F α = 1) ∧
        (imageFinset F).card = 10 := by
  let instF : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let instD : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  refine ⟨instF, instD, ?_⟩
  intro F
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  have hcop : Nat.Coprime 1 2 := by decide
  have hplat := isPlateaued_maioranaMcFarland2 hcard Function.bijective_id hcop
  obtain ⟨_, _, hAB⟩ :=
    isAlmostBalanced_maioranaMcFarland2 (m := 2) (by decide) hcard
      Function.bijective_id (yStar := 0) rfl hcop
  obtain ⟨hpre0, hpre1⟩ :=
    prop_mm2 (m := 2) (by decide) hcard Function.bijective_id (yStar := 0) rfl hcop
  have him : (imageFinset F).card = 10 := by
    have h := card_imageFinset_maioranaMcFarland2 (m := 2) (by decide) hcard
      Function.bijective_id (yStar := 0) rfl hcop
    norm_num at h
    exact h
  have h0_mem : ((0 : GaloisField 2 2), (0 : GaloisField 2 2)) ∈ imageFinset F :=
    (mem_imageFinset F (0, 0)).mpr ⟨(0, 0), by simp [F, maioranaMcFarland2_apply]⟩
  have herase : ((imageFinset F).erase (0, 0)).card = 9 := by
    rw [Finset.card_erase_of_mem h0_mem, him]
  refine ⟨hcard, hcop, hplat, hAB, ?_, herase, hpre1, him⟩
  norm_num at hpre0
  exact hpre0

end MaioranaMcFarland2

/-! ### Nyberg's Existence Criterion for Vectorial Bent and Planar Boolean Functions -/

section NybergCriterion

private lemma pairing_surjective_of_left_nondeg {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Finite U] (B : U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2)
    (hB : ∀ u : U, (∀ x : U, B u x = 0) → u = 0) :
    Function.Surjective B := by
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun a ha ↦ hB a fun x ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp ha) x
  have hfin_eq : Module.finrank (ZMod 2) (LinearMap.range B) =
      Module.finrank (ZMod 2) (U →ₗ[ZMod 2] ZMod 2) := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_linearMap, Module.finrank_self, mul_one]
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin_eq)

/-- Nyberg's theorem (`[KaiNy91]`, Section 2): for $1 \le n$ and $1 \le m$, a vectorial bent
function $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$ exists if and only if $n$ is even and
$2 m \le n$ (equivalently $m \le n / 2$). -/
theorem exists_isBentVectorial_vecSpace_two_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (∃ F : VecSpace 2 n → VecSpace 2 m,
      IsBentVectorial (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 m) F) ↔
        Even n ∧ 2 * m ≤ n := by
  classical
  constructor
  · rintro ⟨F, hBent⟩
    let b₀ : VecSpace 2 m := fun i ↦ if (i : ℕ) = 0 then (1 : ZMod 2) else 0
    have hb₀ : b₀ ≠ 0 := fun h0 ↦
      one_ne_zero (α := ZMod 2) (by simpa [b₀] using congrFun h0 ⟨0, hm⟩)
    let a₀ : VecSpace 2 n := fun i ↦ if (i : ℕ) = 0 then (1 : ZMod 2) else 0
    have ha₀ : a₀ ≠ 0 := fun h0 ↦
      one_ne_zero (α := ZMod 2) (by simpa [a₀] using congrFun h0 ⟨0, hn⟩)
    have hint_walsh : ∀ b : VecSpace 2 m, b ≠ 0 →
        ∃ t : ℤ, walshTransform (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 m) F b a₀ =
          (t : ℂ) ∧ t.natAbs ^ 2 = 2 ^ n := fun b hb ↦ by
      let t : ℤ := ∑ x : VecSpace 2 n,
        if vecDotPairing 2 m b (F x) - vecDotPairing 2 n a₀ x = 0 then 1 else -1
      have ht : walshTransform (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 m) F b a₀ =
          (t : ℂ) := by
        rw [walshTransform_def, Int.cast_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [stdAddChar_two_eq_ite]; split_ifs <;> simp
      have hsq := (isBentScalar_iff (vecDotPairing 2 n) _).mp
        ((isBentVectorial_iff (vecDotPairing 2 n) (vecDotPairing 2 m) F).mp hBent b hb) a₀
      rw [← walshTransform_eq_scalarWalshTransform, ht, ← Complex.ofReal_intCast,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, card_vecSpace 2 n] at hsq
      have hsq_nat : t.natAbs ^ 2 = 2 ^ n := Nat.cast_injective (R := ℝ) <| by
        have hz : ((t.natAbs ^ 2 : ℕ) : ℝ) = (t : ℝ) ^ 2 := by
          rw [← Int.cast_natCast (R := ℝ), Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]
        rw [hz, hsq, Nat.cast_pow, Nat.cast_ofNat]
      exact ⟨t, ht, hsq_nat⟩
    obtain ⟨t₀, _, ht₀_sq⟩ := hint_walsh b₀ hb₀
    obtain ⟨hEven, _⟩ := even_and_eq_pow_of_sq_eq_prime_pow Nat.prime_two n t₀.natAbs ht₀_sq
    refine ⟨hEven, ?_⟩
    have hunit : ∀ b : VecSpace 2 m,
        ∃ ε : ℤ, (b ≠ 0 → (ε = 1 ∨ ε = -1) ∧
          walshTransform (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 m) F b a₀ =
            (((2 ^ (n / 2) : ℤ) * ε : ℤ) : ℂ)) := fun b ↦ by
      by_cases hb : b = 0
      · exact ⟨1, fun h ↦ absurd hb h⟩
      · obtain ⟨t, ht_eq, ht_sq⟩ := hint_walsh b hb
        obtain ⟨_, ht_abs⟩ := even_and_eq_pow_of_sq_eq_prime_pow Nat.prime_two n t.natAbs ht_sq
        rcases Int.natAbs_eq t with ht_pos | ht_neg
        · exact ⟨1, fun _ ↦ ⟨Or.inl rfl, by rw [ht_eq, ht_pos, ht_abs]; push_cast; ring⟩⟩
        · exact ⟨-1, fun _ ↦ ⟨Or.inr rfl, by rw [ht_eq, ht_neg, ht_abs]; push_cast; ring⟩⟩
    choose ε hε using hunit
    have hW0 : walshTransform (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 m) F 0 a₀ = 0 := by
      rw [walshTransform_def]
      simp_rw [show ∀ x : VecSpace 2 n, vecDotPairing 2 m 0 (F x) - vecDotPairing 2 n a₀ x =
        vecDotPairing 2 n (-a₀) x from fun x ↦ by simp]
      rw [sum_stdAddChar_vecDotPairing (p := 2) n (-a₀)]
      simp [ha₀]
    let S : ℤ := ∑ x ∈ Finset.univ.filter (fun x : VecSpace 2 n ↦ F x = 0),
      if vecDotPairing 2 n a₀ x = 0 then 1 else -1
    have hsum_all : (∑ b : VecSpace 2 m,
        walshTransform (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 m) F b a₀) =
        (((2 ^ m : ℤ) * S : ℤ) : ℂ) := by
      simp_rw [walshTransform_def, sub_eq_add_neg, AddChar.map_add_eq_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ x : VecSpace 2 n,
          (∑ b : VecSpace 2 m,
            ZMod.stdAddChar (vecDotPairing 2 m b (F x)) *
              ZMod.stdAddChar (-vecDotPairing 2 n a₀ x)) =
          if F x = 0 then (2 ^ m : ℂ) * ZMod.stdAddChar (-vecDotPairing 2 n a₀ x) else 0 :=
        fun x ↦ by
          rw [← Finset.sum_mul, sum_stdAddChar_pairing_right (vecDotPairing 2 m)
            (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h), card_vecSpace 2 m]
          split_ifs <;> simp
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
      have hS_eq : (∑ x ∈ Finset.univ.filter (fun x : VecSpace 2 n ↦ F x = 0),
          ZMod.stdAddChar (N := 2) (-vecDotPairing 2 n a₀ x)) = (S : ℂ) := by
        simp only [S, Int.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx0 : vecDotPairing 2 n a₀ x = 0 <;> simp [hx0, stdAddChar_two_eq_ite]
      rw [hS_eq]; push_cast; ring
    let T : ℤ := ∑ b ∈ Finset.univ.erase (0 : VecSpace 2 m), ε b
    have hsum_erase : (∑ b : VecSpace 2 m,
        walshTransform (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 m) F b a₀) =
        (((2 ^ (n / 2) : ℤ) * T : ℤ) : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), hW0, zero_add,
        Finset.sum_congr rfl (fun b hb ↦ (hε b (Finset.mem_erase.mp hb).1).2)]
      simp only [T, Int.cast_mul, Int.cast_sum, Finset.mul_sum]
    have hZ : (2 : ℤ) ^ m * S = (2 : ℤ) ^ (n / 2) * T :=
      Int.cast_injective (α := ℂ) (by simpa using hsum_all.symm.trans hsum_erase)
    have hT_mod2 : (T : ZMod 2) = 1 := by
      have hterm1 : ∀ b ∈ Finset.univ.erase (0 : VecSpace 2 m), ((ε b : ℤ) : ZMod 2) = 1 :=
        fun b hb ↦ by
          rcases (hε b (Finset.mem_erase.mp hb).1).1 with h1 | hm1
          · rw [h1]; decide
          · rw [hm1]; decide
      simp only [T, Int.cast_sum]
      rw [Finset.sum_congr rfl hterm1, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_vecSpace 2 m,
        nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.one_le_pow m 2 (by decide)),
        show ((2 ^ m : ℕ) : ZMod 2) = 0 by
          rw [Nat.cast_pow, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_pow (by omega)],
        Nat.cast_one]
      decide
    have hT_odd : ¬ (2 ∣ T.natAbs) := fun hdvd ↦ by
      obtain ⟨q, hq⟩ := hdvd
      have hT0 : (T : ZMod 2) = 0 := by
        rcases Int.natAbs_eq T with hT | hT <;>
          (rw [hT, hq]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; simp)
      exact zero_ne_one (hT0.symm.trans hT_mod2)
    have hcop : Nat.Coprime (2 ^ m) T.natAbs :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hT_odd).pow_left m
    have hnat_eq : 2 ^ m * S.natAbs = 2 ^ (n / 2) * T.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hZ
    have hdvd_pow : 2 ^ m ∣ 2 ^ (n / 2) :=
      hcop.dvd_of_dvd_mul_right ⟨S.natAbs, hnat_eq.symm⟩
    have hm_le : m ≤ n / 2 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (Nat.le_of_dvd (pow_pos (by decide) _) hdvd_pow)
    obtain ⟨k, hk⟩ := hEven
    omega
  · rintro ⟨hEven, h2m_le⟩
    let k : ℕ := n / 2
    have hn_eq : n = 2 * k := by obtain ⟨r, hr⟩ := hEven; omega
    have hmk : m ≤ k := by omega
    let E := GaloisField 2 k
    let _ : Fintype E := Fintype.ofFinite E
    have hcard_E : Fintype.card E = 2 ^ k := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k (by omega)]
    have hcard_EE : Fintype.card (E × E) = 2 ^ n := by
      rw [Fintype.card_prod, hcard_E, ← pow_add, hn_eq, two_mul]
    let eV : VecSpace 2 n ≃ₗ[ZMod 2] E × E :=
      (exists_linearEquiv_vecSpace 2 (E × E) hcard_EE).some.symm
    let eE : E ≃ₗ[ZMod 2] VecSpace 2 k :=
      (exists_linearEquiv_vecSpace 2 E hcard_E).some
    let proj : VecSpace 2 k →ₗ[ZMod 2] VecSpace 2 m :=
      { toFun := fun w i ↦ w ⟨(i : ℕ), lt_of_lt_of_le i.isLt hmk⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hproj_surj : Function.Surjective proj := fun y ↦
      ⟨fun j ↦ if hj : (j : ℕ) < m then y ⟨(j : ℕ), hj⟩ else 0, by ext i; simp [proj, i.isLt]⟩
    let G : E × E → E := fun uv ↦ uv.1 * uv.2
    have hG_bent : IsBentVectorial (p := 2) (prodTracePairing 2 E E) (tracePairing 2 E) G := by
      rw [isBentVectorial_iff]; intro b hb
      rw [isBentScalar_iff]; intro a
      have hW : scalarWalshTransform (p := 2) (prodTracePairing 2 E E)
          (fun uv ↦ tracePairing 2 E b (G uv)) a =
          ((2 ^ k : ℕ) : ℂ) *
            ZMod.stdAddChar (N := 2) (-Algebra.trace (ZMod 2) E (a.2 * (b⁻¹ * a.1))) := by
        rw [scalarWalshTransform_def, Fintype.sum_prod_type_right]
        have hinner : ∀ y : E,
            (∑ x : E, ZMod.stdAddChar (N := 2)
              (tracePairing 2 E b (G (x, y)) - prodTracePairing 2 E E a (x, y))) =
            ZMod.stdAddChar (N := 2) (-Algebra.trace (ZMod 2) E (a.2 * y)) *
              ∑ x : E, ZMod.stdAddChar (N := 2) (tracePairing 2 E (b * y - a.1) x) := fun y ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← AddChar.map_add_eq_mul]; congr 1
          simp only [tracePairing_apply, prodTracePairing_apply, G]
          rw [sub_mul, map_sub, show b * (x * y) = b * y * x by ring]; ring
        simp_rw [hinner, sum_stdAddChar_tracePairing (p := 2) E, hcard_E]
        have hcond : ∀ y : E, b * y - a.1 = 0 ↔ y = b⁻¹ * a.1 := fun y ↦ by
          rw [sub_eq_zero]
          exact ⟨fun h ↦ by rw [← h, inv_mul_cancel_left₀ hb],
            fun h ↦ by rw [h, mul_inv_cancel_left₀ hb]⟩
        simp_rw [hcond]; simp [mul_comm]
      have hunit :
          ‖ZMod.stdAddChar (N := 2) (-Algebra.trace (ZMod 2) E (a.2 * (b⁻¹ * a.1)))‖ = 1 := by
        rw [ZMod.stdAddChar_apply, Circle.norm_coe]
      rw [hW, norm_mul, Complex.norm_natCast, hunit, mul_one, Fintype.card_prod, hcard_E]
      push_cast; ring
    have htrE_surj := pairing_surjective_of_left_nondeg (tracePairing 2 E)
      (fun _ h ↦ tracePairing_eq_zero_of_forall 2 E h)
    have htrEE_surj := pairing_surjective_of_left_nondeg (prodTracePairing 2 E E)
      (fun _ h ↦ prodTracePairing_eq_zero_of_forall 2 E E h)
    refine ⟨fun v ↦ proj (eE (G (eV v))), ?_⟩
    rw [isBentVectorial_iff]; intro b hb
    rw [isBentScalar_iff]; intro a
    let φ_b : E →ₗ[ZMod 2] ZMod 2 := (vecDotPairing 2 m b).comp (proj.comp eE.toLinearMap)
    obtain ⟨b', hb'⟩ := htrE_surj φ_b
    have hb'_ne : b' ≠ 0 := fun hb'0 ↦ hb <| vecDotPairing_eq_zero_of_forall fun y ↦ by
      obtain ⟨w, rfl⟩ := hproj_surj y
      have hφ0 : φ_b = 0 := by rw [← hb', hb'0, map_zero]
      simpa [φ_b] using LinearMap.congr_fun hφ0 (eE.symm w)
    obtain ⟨a', ha'⟩ := htrEE_surj ((vecDotPairing 2 n a).comp eV.symm.toLinearMap)
    have hW_eq : scalarWalshTransform (p := 2) (vecDotPairing 2 n)
        (fun v ↦ vecDotPairing 2 m b (proj (eE (G (eV v))))) a =
        scalarWalshTransform (p := 2) (prodTracePairing 2 E E)
          (fun uv ↦ tracePairing 2 E b' (G uv)) a' := by
      rw [scalarWalshTransform_def, scalarWalshTransform_def]
      refine Fintype.sum_equiv eV.toEquiv _ _ fun v ↦ ?_
      have h1 : tracePairing 2 E b' (G (eV v)) = vecDotPairing 2 m b (proj (eE (G (eV v)))) :=
        LinearMap.congr_fun hb' (G (eV v))
      have h2 : prodTracePairing 2 E E a' (eV v) = vecDotPairing 2 n a v := by
        simpa using LinearMap.congr_fun ha' (eV v)
      exact congrArg ZMod.stdAddChar (congrArg₂ Sub.sub h1.symm h2.symm)
    rw [hW_eq, (isBentScalar_iff (prodTracePairing 2 E E) _).mp
      ((isBentVectorial_iff (prodTracePairing 2 E E) (tracePairing 2 E) G).mp hG_bent b' hb'_ne) a',
      hcard_EE, card_vecSpace 2 n]

/-- Planar version of Nyberg's theorem (`[KaiNy91]`, Section 2): for $1 \le n$ and $1 \le m$, a
planar function $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$ exists if and only if $n$ is even and
$2 m \le n$. -/
theorem exists_isPlanar_vecSpace_two_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (∃ F : VecSpace 2 n → VecSpace 2 m, IsPlanar F) ↔ Even n ∧ 2 * m ≤ n := by
  have hnt : Nontrivial (VecSpace 2 n) :=
    Fintype.one_lt_card_iff_nontrivial.mp <| by
      rw [card_vecSpace 2 n]
      exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  simp_rw [isPlanar_iff_isBentVectorial (p := 2) (vecDotPairing 2 n)
    (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h) (vecDotPairing 2 m)
    (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h)]
  exact exists_isBentVectorial_vecSpace_two_iff hn hm

end NybergCriterion

end Papers.arxiv_2410_00611
