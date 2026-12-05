module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Fidalgo-Díaz, Umberto
   Martínez-Peñas, "Distributed matrix multiplication with straggler tolerance over very small
   field", arXiv:2411.19065 (v1), https://arxiv.org/abs/2411.19065. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19065/README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2411_19065.MatdotCodes

import Mathlib.Analysis.MeanInequalities

/-!
# Half-Hyperbolic Matdot Codes and Symmetric Optimality

This module formalizes Section 4.2 (Lemma 2, Propositions 6 and 7, Construction 5, and the
specializing Remark) of Adrián Fidalgo-Díaz and Umberto Martínez-Peñas, *Distributed matrix
multiplication with straggler tolerance over very small fields* (`arXiv:2411.19065v1`), including:

* Lemma 2 (`realHyperbolicSet`, `convex_realHyperbolicSet`, `mem_realHyperbolicSet_combo`),
  together with a counterexample showing non-convexity without the orthant guard $a_i \le q$
  (`realHyperbolicSetUnconstrained`, `not_convex_realHyperbolicSetUnconstrained_two`).
* Proposition 6 (`le_setFootprint_minkowskiSum_self_iff`), characterizing $\mathrm{FB}(D + D) \ge F$
  in terms of $\mathrm{FB}(2\mathbf{a}) \ge F$ for $D \subseteq \mathbb{N}_{< q/2}^\ell$.
* Construction 5 (`halfHyperbolicSet`, `mem_halfHyperbolicSet_iff_of_two_mul_lt`,
  `sub_mem_halfHyperbolicSet_iff`, `halfHyperbolic_minkowskiSumMod_eq`,
  `halfHyperbolic_isMatdotSolution`, `halfHyperbolic_setFootprint_ge`).
* Section 4.2 Remark (`main.tex` line 600): specialization of Construction 5 at $F = 0$ yields
  Construction 4 with $\mathbf{m} = (d_1 + 1, \ldots, d_\ell + 1)$
  (`halfHyperbolicSet_zero_eq_boxMatdotSet`), together with the counterexample showing $\mathbf{m} =
  \mathbf{d}$ is incorrect (`halfHyperbolicSet_zero_ne_boxMatdotSet_self`).
* Proposition 7 (`halfHyperbolic_optimal_of_symmetric`,
  `halfHyperbolic_optimal_of_symmetric_subset`), proved unconditionally without assuming
  $2 d_i < q$, alongside a witness showing Proposition 7's hypotheses do not force $2 d_i < q$
  (`exists_isMatdotSolution_minkowskiSumMod_eq_not_two_mul_lt`).

## Source correspondence

* Section 4.2 (`\label{lemma:hyperbolic_convex}`, lines
  530–615).

## Formalization Notes

* Section 4.2, Lemma 2 (`\label{lemma:hyperbolic_convex}`, `main.tex` line 541): omitting the
  orthant restriction $a_i \le q$ makes the real hyperbolic set non-convex for $\ell \ge 2, F > 0$
  (`not_convex_realHyperbolicSetUnconstrained_two`); restricting to $(-\infty, q]^\ell$ validates
  Lemma 2 (`convex_realHyperbolicSet`) and Proposition 6 (`le_setFootprint_minkowskiSum_self_iff`).
* Section 4.2, Remark (`main.tex` line 600): prints $\mathbf{m} = \mathbf{d}$ when specializing
  Construction 5 at $F = 0$ to Construction 4, instead of $m_i = d_i + 1$
  (`halfHyperbolicSet_zero_eq_boxMatdotSet`, `halfHyperbolicSet_zero_ne_boxMatdotSet_self`).
* Section 4.2, Construction 5 & Proposition 7 (`main.tex` lines 583, 604–610): Construction 5
  restricts $\mathbf{d} \in \mathbb{N}_{< q/2}^\ell$, whereas Proposition 7's hypotheses
  ($D_A = D_B$ with $D_A +_q D_B = D_A + D_B$) do not imply $2 d_i < q$
  (`exists_isMatdotSolution_minkowskiSumMod_eq_not_two_mul_lt`). Nonetheless, Proposition 7 remains
  true verbatim without $2 d_i < q$ (`halfHyperbolic_optimal_of_symmetric`).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2411_19065

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      Real.mul_rpow (hf x (Finset.mem_insert_self x s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx := hf x (Finset.mem_insert_self x s)
    have hfgx := hfg x (Finset.mem_insert_self x s)
    exact mul_le_mul hfgx
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (hfx.trans hfgx)

/-! ### Part 1. Real Hyperbolic Convexity (Lemma 2) and Proposition 6 -/

/-- The orthant-restricted real hyperbolic set
$\mathrm{Hyp}_q(F, \ell)^*_{\le q} = \{a \in (-\infty, q]^\ell \mid \prod_{i=1}^\ell (q - a_i)
\ge F\}$. -/
def realHyperbolicSet (q F : ℝ) (ℓ : ℕ) : Set (Fin ℓ → ℝ) :=
  {a | (∀ i, a i ≤ q) ∧ F ≤ ∏ i : Fin ℓ, (q - a i)}

/-- Definitional formula for `realHyperbolicSet`. -/
theorem realHyperbolicSet_def (q F : ℝ) (ℓ : ℕ) :
    realHyperbolicSet q F ℓ = {a | (∀ i, a i ≤ q) ∧ F ≤ ∏ i : Fin ℓ, (q - a i)} := (rfl)

/-- Membership in `realHyperbolicSet q F ℓ`. -/
@[simp, grind =]
theorem mem_realHyperbolicSet_iff {q F : ℝ} {ℓ : ℕ} {a : Fin ℓ → ℝ} :
    a ∈ realHyperbolicSet q F ℓ ↔ (∀ i, a i ≤ q) ∧ F ≤ ∏ i : Fin ℓ, (q - a i) := Iff.rfl

/-- The unconstrained real hyperbolic set $\{a \in \mathbb{R}^\ell \mid \prod_{i=1}^\ell (q - a_i)
\ge F\}$ from `main.tex` line 541 (without the orthant guard $a_i \le q$). -/
def realHyperbolicSetUnconstrained (q F : ℝ) (ℓ : ℕ) : Set (Fin ℓ → ℝ) :=
  {a | F ≤ ∏ i : Fin ℓ, (q - a i)}

/-- Definitional formula for `realHyperbolicSetUnconstrained`. -/
theorem realHyperbolicSetUnconstrained_def (q F : ℝ) (ℓ : ℕ) :
    realHyperbolicSetUnconstrained q F ℓ = {a | F ≤ ∏ i : Fin ℓ, (q - a i)} := (rfl)

/-- Membership in `realHyperbolicSetUnconstrained q F ℓ`. -/
@[simp, grind =]
theorem mem_realHyperbolicSetUnconstrained_iff {q F : ℝ} {ℓ : ℕ} {a : Fin ℓ → ℝ} :
    a ∈ realHyperbolicSetUnconstrained q F ℓ ↔ F ≤ ∏ i : Fin ℓ, (q - a i) := Iff.rfl

/-- **Lemma 2 (`\label{lemma:hyperbolic_convex}`, repaired)**: for all $q, F \in \mathbb{R}$ and
$\ell \in \mathbb{N}$, the orthant-restricted real hyperbolic set `realHyperbolicSet q F ℓ` is
convex in $\mathbb{R}^\ell$. -/
theorem convex_realHyperbolicSet (q F : ℝ) (ℓ : ℕ) : Convex ℝ (realHyperbolicSet q F ℓ) := by
  intro x hx y hy a b ha hb hab
  rcases mem_realHyperbolicSet_iff.mp hx with ⟨hx_le, hx_prod⟩
  rcases mem_realHyperbolicSet_iff.mp hy with ⟨hy_le, hy_prod⟩
  rw [mem_realHyperbolicSet_iff]
  have hle : ∀ i : Fin ℓ, (a • x + b • y) i ≤ q := fun i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * x i + b * y i ≤ a * q + b * q :=
        add_le_add (mul_le_mul_of_nonneg_left (hx_le i) ha)
          (mul_le_mul_of_nonneg_left (hy_le i) hb)
      _ = (a + b) * q := by ring
      _ = q := by rw [hab, one_mul]
  refine ⟨hle, ?_⟩
  have hnonneg : ∀ i : Fin ℓ, 0 ≤ q - (a • x + b • y) i := fun i ↦ sub_nonneg.mpr (hle i)
  rcases le_or_gt F 0 with hF | hF
  · exact hF.trans (Finset.prod_nonneg fun i _ ↦ hnonneg i)
  · have hux_pos : ∀ i : Fin ℓ, 0 < q - x i := fun i ↦ by
      by_contra hle0
      have heq0 : q - x i = 0 := le_antisymm (not_lt.mp hle0) (sub_nonneg.mpr (hx_le i))
      have hprod0 : ∏ j : Fin ℓ, (q - x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) heq0
      linarith
    have huy_pos : ∀ i : Fin ℓ, 0 < q - y i := fun i ↦ by
      by_contra hle0
      have heq0 : q - y i = 0 := le_antisymm (not_lt.mp hle0) (sub_nonneg.mpr (hy_le i))
      have hprod0 : ∏ j : Fin ℓ, (q - y j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) heq0
      linarith
    have hcoord : ∀ i : Fin ℓ,
        (q - x i) ^ a * (q - y i) ^ b ≤ q - (a • x + b • y) i := fun i ↦ by
      have heq : q - (a • x + b • y) i = a * (q - x i) + b * (q - y i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          q - (a * x i + b * y i) = (a + b) * q - (a * x i + b * y i) := by rw [hab, one_mul]
          _ = a * (q - x i) + b * (q - y i) := by ring
      rw [heq]
      exact Real.geom_mean_le_arith_mean2_weighted ha hb (hux_pos i).le (huy_pos i).le hab
    calc
      F = F ^ (a + b) := by rw [hab, Real.rpow_one]
      _ = F ^ a * F ^ b := Real.rpow_add hF a b
      _ ≤ (∏ i : Fin ℓ, (q - x i)) ^ a * (∏ i : Fin ℓ, (q - y i)) ^ b :=
        mul_le_mul (Real.rpow_le_rpow hF.le hx_prod ha)
          (Real.rpow_le_rpow hF.le hy_prod hb)
          (Real.rpow_nonneg hF.le b) (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦
            (hux_pos i).le) a)
      _ = (∏ i : Fin ℓ, (q - x i) ^ a) * (∏ i : Fin ℓ, (q - y i) ^ b) := by
        rw [prod_rpow_eq Finset.univ (fun i ↦ q - x i) (fun i _ ↦ (hux_pos i).le),
          prod_rpow_eq Finset.univ (fun i ↦ q - y i) (fun i _ ↦ (huy_pos i).le)]
      _ = ∏ i : Fin ℓ, ((q - x i) ^ a * (q - y i) ^ b) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ i : Fin ℓ, (q - (a • x + b • y) i) :=
        prod_le_prod_nonneg Finset.univ _ _
          (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hux_pos i).le a)
            (Real.rpow_nonneg (huy_pos i).le b)) fun i _ ↦ hcoord i

/-- Two-point segment formulation of `convex_realHyperbolicSet` matching `main.tex` line 535. -/
theorem mem_realHyperbolicSet_combo {q F : ℝ} {ℓ : ℕ} {a a' : Fin ℓ → ℝ}
    (ha : a ∈ realHyperbolicSet q F ℓ) (ha' : a' ∈ realHyperbolicSet q F ℓ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (fun i ↦ lam * a i + (1 - lam) * a' i) ∈ realHyperbolicSet q F ℓ := by
  have h := convex_realHyperbolicSet q F ℓ ha ha' hlam.1 (sub_nonneg.mpr hlam.2)
    (add_sub_cancel _ _)
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h

/-- **Counterexample to unguarded Lemma 2 (`main.tex` line 541)**: without the orthant guard
$a_i \le q$, `realHyperbolicSetUnconstrained 4 1 2` is not convex, since $(2, 2)$ and $(6, 6)$
both have $(4 - a_0)(4 - a_1) = 4 \ge 1$ while their midpoint $(4, 4)$ has product $0 < 1$. -/
theorem not_convex_realHyperbolicSetUnconstrained_two :
    ¬ Convex ℝ (realHyperbolicSetUnconstrained 4 1 2) := by
  intro hconv
  have hx : (![2, 2] : Fin 2 → ℝ) ∈ realHyperbolicSetUnconstrained 4 1 2 := by
    rw [mem_realHyperbolicSetUnconstrained_iff, Fin.prod_univ_two]; norm_num
  have hy : (![6, 6] : Fin 2 → ℝ) ∈ realHyperbolicSetUnconstrained 4 1 2 := by
    rw [mem_realHyperbolicSetUnconstrained_iff, Fin.prod_univ_two]; norm_num
  have hmid := hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [mem_realHyperbolicSetUnconstrained_iff, Fin.prod_univ_two] at hmid
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmid
  norm_num at hmid

/-- **Proposition 6 (`\label{proposition:convex_ruano}`, \cite[Prop. 4]{garcia2020high})**: for a
nonempty set $D \subseteq \mathbb{N}_{< q/2}^\ell$, $\mathrm{FB}(D + D) \ge F$ if and only if
$\mathrm{FB}(2\mathbf{a}) \ge F$ for every $\mathbf{a} \in D$. -/
theorem le_setFootprint_minkowskiSum_self_iff {q ℓ F : ℕ} {D : Finset (Fin ℓ → ℕ)}
    (hD_ne : D.Nonempty) (hD : ∀ a ∈ D, ∀ i, 2 * a i < q) :
    F ≤ setFootprint q (minkowskiSum D D) ↔
      ∀ a ∈ D, F ≤ pointFootprint q (fun i ↦ 2 * a i) := by
  constructor
  · intro h a ha
    have hmem : a + a ∈ minkowskiSum D D := mem_minkowskiSum_iff.mpr ⟨a, ha, a, ha, rfl⟩
    have hle := h.trans (setFootprint_le_pointFootprint (q := q) hmem)
    have hpt : (fun i ↦ 2 * a i) = a + a := funext fun i ↦ by simp [Pi.add_apply, two_mul]
    rwa [hpt]
  · intro h
    rw [le_setFootprint_iff (minkowskiSum_nonempty hD_ne hD_ne)]
    intro c hc; rcases mem_minkowskiSum_iff.mp hc with ⟨a, ha, b, hb, rfl⟩
    have ha_real : (fun i ↦ (2 * a i : ℝ)) ∈ realHyperbolicSet (q : ℝ) (F : ℝ) ℓ := by
      rw [mem_realHyperbolicSet_iff]
      refine ⟨fun i ↦ by exact_mod_cast (hD a ha i).le, ?_⟩
      have hfa : (F : ℝ) ≤ ((pointFootprint q (fun i ↦ 2 * a i) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (h a ha)
      rw [pointFootprint_def, Nat.cast_prod] at hfa
      refine hfa.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
      have hai := (hD a ha i).le
      rw [Nat.cast_sub hai]; push_cast; ring
    have hb_real : (fun i ↦ (2 * b i : ℝ)) ∈ realHyperbolicSet (q : ℝ) (F : ℝ) ℓ := by
      rw [mem_realHyperbolicSet_iff]
      refine ⟨fun i ↦ by exact_mod_cast (hD b hb i).le, ?_⟩
      have hfb : (F : ℝ) ≤ ((pointFootprint q (fun i ↦ 2 * b i) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (h b hb)
      rw [pointFootprint_def, Nat.cast_prod] at hfb
      refine hfb.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
      have hbi := (hD b hb i).le
      rw [Nat.cast_sub hbi]; push_cast; ring
    have hlam : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmid := mem_realHyperbolicSet_combo ha_real hb_real hlam
    rw [mem_realHyperbolicSet_iff] at hmid
    have hcast : ((pointFootprint q (a + b) : ℕ) : ℝ) =
        ∏ i : Fin ℓ, ((q : ℝ) - ((1 / 2 : ℝ) * (2 * (a i : ℝ)) +
          (1 - 1 / 2 : ℝ) * (2 * (b i : ℝ)))) := by
      rw [pointFootprint_def, Nat.cast_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hai := hD a ha i; have hbi := hD b hb i
      have hab : a i + b i ≤ q := by omega
      rw [Pi.add_apply, Nat.cast_sub hab]; push_cast; ring
    exact Nat.cast_le.mp (hmid.2.trans_eq hcast.symm)

/-! ### Part 2. Construction 5 (Half Hyperbolic), Remark (`m = d`), and Proposition 7 -/

/-- The half-hyperbolic exponent set
$D_A = D_B = \{a \in \mathbb{N}_{< q/2}^\ell \mid a \le d,\, d - a \in \mathbb{N}_{< q/2}^\ell,\,
\mathrm{FB}(2a) \ge F,\, \mathrm{FB}(2(d - a)) \ge F\}$ of Construction 5. -/
def halfHyperbolicSet (q F : ℕ) {ℓ : ℕ} (d : Fin ℓ → ℕ) : Finset (Fin ℓ → ℕ) :=
  (TauCeti.reducedExponents q ℓ).filter fun a ↦
    (∀ i, 2 * a i < q) ∧ (∀ i, a i ≤ d i) ∧ (∀ i, 2 * (d i - a i) < q) ∧
    F ≤ pointFootprint q (fun i ↦ 2 * a i) ∧
    F ≤ pointFootprint q (fun i ↦ 2 * (d i - a i))

/-- Definitional formula for `halfHyperbolicSet`. -/
theorem halfHyperbolicSet_def (q F : ℕ) {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    halfHyperbolicSet q F d =
      (TauCeti.reducedExponents q ℓ).filter fun a ↦
        (∀ i, 2 * a i < q) ∧ (∀ i, a i ≤ d i) ∧ (∀ i, 2 * (d i - a i) < q) ∧
        F ≤ pointFootprint q (fun i ↦ 2 * a i) ∧
        F ≤ pointFootprint q (fun i ↦ 2 * (d i - a i)) := (rfl)

/-- Membership in `halfHyperbolicSet q F d`. -/
@[simp, grind =]
theorem mem_halfHyperbolicSet_iff {q F ℓ : ℕ} {d a : Fin ℓ → ℕ} :
    a ∈ halfHyperbolicSet q F d ↔
      a ∈ TauCeti.reducedExponents q ℓ ∧
      (∀ i, 2 * a i < q) ∧ (∀ i, a i ≤ d i) ∧ (∀ i, 2 * (d i - a i) < q) ∧
      F ≤ pointFootprint q (fun i ↦ 2 * a i) ∧
      F ≤ pointFootprint q (fun i ↦ 2 * (d i - a i)) := by simp [halfHyperbolicSet]

/-- For $1 \le q$ and `∀ i, 2 * d i < q`, membership in `halfHyperbolicSet q F d` simplifies to the
standard two-inequality form (the condition `2 * (d i - a i) < q` is redundant). -/
theorem mem_halfHyperbolicSet_iff_of_two_mul_lt {q F ℓ : ℕ} (hq : 1 ≤ q) {d : Fin ℓ → ℕ}
    (hd : ∀ i, 2 * d i < q) {a : Fin ℓ → ℕ} :
    a ∈ halfHyperbolicSet q F d ↔
      (∀ i, 2 * a i < q) ∧ (∀ i, a i ≤ d i) ∧
      F ≤ pointFootprint q (fun i ↦ 2 * a i) ∧
      F ≤ pointFootprint q (fun i ↦ 2 * (d i - a i)) := by
  rw [mem_halfHyperbolicSet_iff]; constructor
  · rintro ⟨_, h1, h2, _, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩
  · rintro ⟨h1, h2, h4, h5⟩
    refine ⟨TauCeti.mem_reducedExponents_iff.mpr fun i ↦ by have := h1 i; omega,
      h1, h2, fun i ↦ by have := h2 i; have := hd i; omega, h4, h5⟩

/-- Symmetry of `halfHyperbolicSet q F d`: $a \in D \implies d - a \in D$. -/
theorem sub_mem_halfHyperbolicSet_iff {q F ℓ : ℕ} {d a : Fin ℓ → ℕ}
    (ha : a ∈ halfHyperbolicSet q F d) : d - a ∈ halfHyperbolicSet q F d := by
  rcases mem_halfHyperbolicSet_iff.mp ha with ⟨_, h2a, had, h2da, hfp1, hfp2⟩
  rw [mem_halfHyperbolicSet_iff]
  have hsub_id : ∀ i, d i - (d i - a i) = a i := fun i ↦ by have := had i; omega
  refine ⟨TauCeti.mem_reducedExponents_iff.mpr fun i ↦ by
    have := h2da i; simp only [Pi.sub_apply]; omega,
    fun i ↦ by simpa only [Pi.sub_apply] using h2da i,
    fun i ↦ by simp only [Pi.sub_apply]; omega,
    fun i ↦ by simpa only [Pi.sub_apply, hsub_id] using h2a i,
    hfp2, by simpa only [Pi.sub_apply, hsub_id] using hfp1⟩

/-- The $q$-reduced Minkowski sum of `halfHyperbolicSet q F d` with itself always coincides with
its classical Minkowski sum. -/
theorem halfHyperbolic_minkowskiSumMod_eq (q F : ℕ) {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    minkowskiSumMod q (halfHyperbolicSet q F d) (halfHyperbolicSet q F d) =
      minkowskiSum (halfHyperbolicSet q F d) (halfHyperbolicSet q F d) :=
  minkowskiSumMod_eq_minkowskiSum fun a ha b hb i ↦ by
    have := (mem_halfHyperbolicSet_iff.mp ha).2.1 i
    have := (mem_halfHyperbolicSet_iff.mp hb).2.1 i
    omega

/-- **Construction 5, solution**: whenever
$d \in \mathbb{N}_{<q}^\ell$, `(halfHyperbolicSet q F d, halfHyperbolicSet q F d, d)` solves
Problem 2 (in particular whenever $1 \le q$ and $2 d_i < q$). -/
theorem halfHyperbolic_isMatdotSolution {q F ℓ : ℕ} {d : Fin ℓ → ℕ}
    (hd : d ∈ TauCeti.reducedExponents q ℓ) :
    let D := halfHyperbolicSet q F d
    IsMatdotSolution q ℓ #D D D d := by
  intro D; rw [isMatdotSolution_def]
  have hsub : D ⊆ TauCeti.reducedExponents q ℓ := fun a ha ↦ (mem_halfHyperbolicSet_iff.mp ha).1
  have hadd : ∀ a ∈ D, ∀ b ∈ D, ∀ i, a i + b i < q := fun a ha b hb i ↦ by
    have := (mem_halfHyperbolicSet_iff.mp ha).2.1 i
    have := (mem_halfHyperbolicSet_iff.mp hb).2.1 i; omega
  refine ⟨hsub, hsub, hd, rfl, rfl, ?_, ?_⟩
  · intro a ha; have had := (mem_halfHyperbolicSet_iff.mp ha).2.2.1
    refine ⟨d - a, ⟨sub_mem_halfHyperbolicSet_iff ha, ?_⟩, fun b ⟨hb, hsum⟩ ↦ ?_⟩
    · rw [reduceExpVec_add_eq_add (hadd a ha (d - a) (sub_mem_halfHyperbolicSet_iff ha))]
      ext i; have := had i; simp only [Pi.add_apply, Pi.sub_apply]; omega
    · rw [reduceExpVec_add_eq_add (hadd a ha b hb)] at hsum
      ext i; have hi : a i + b i = d i := congrFun hsum i; simp only [Pi.sub_apply]; omega
  · intro b hb; have hbd := (mem_halfHyperbolicSet_iff.mp hb).2.2.1
    refine ⟨d - b, ⟨sub_mem_halfHyperbolicSet_iff hb, ?_⟩, fun a ⟨ha, hsum⟩ ↦ ?_⟩
    · rw [reduceExpVec_add_eq_add (hadd (d - b) (sub_mem_halfHyperbolicSet_iff hb) b hb)]
      ext i; have := hbd i; simp only [Pi.add_apply, Pi.sub_apply]; omega
    · rw [reduceExpVec_add_eq_add (hadd a ha b hb)] at hsum
      ext i; have hi : a i + b i = d i := congrFun hsum i; simp only [Pi.sub_apply]; omega

/-- **Construction 5, footprint lower bound**: when `halfHyperbolicSet q F d` is nonempty,
$\mathrm{FB}(D_A +_q D_B) \ge F$ and the recovery threshold is at most $q^\ell - F + 1$. -/
theorem halfHyperbolic_setFootprint_ge {q F ℓ : ℕ} {d : Fin ℓ → ℕ}
    (hne : (halfHyperbolicSet q F d).Nonempty) :
    let D := halfHyperbolicSet q F d
    F ≤ setFootprint q (minkowskiSumMod q D D) ∧
      recoveryThreshold q ℓ (minkowskiSumMod q D D) ≤ q ^ ℓ - F + 1 := by
  intro D
  have hfp : F ≤ setFootprint q (minkowskiSumMod q D D) := by
    rw [halfHyperbolic_minkowskiSumMod_eq]
    rw [le_setFootprint_minkowskiSum_self_iff hne fun a ha ↦ (mem_halfHyperbolicSet_iff.mp ha).2.1]
    intro a ha; exact (mem_halfHyperbolicSet_iff.mp ha).2.2.2.2.1
  refine ⟨hfp, ?_⟩
  rw [recoveryThreshold_def]; omega

/-- **Section 4.2 Remark (`main.tex` line 600, repaired)**: specializing Construction 5 at
$F = 0$ (for $2 d_i < q$) yields Construction 4 with block vector $\mathbf{m} = (d_1 + 1, \ldots,
d_\ell + 1)$. -/
theorem halfHyperbolicSet_zero_eq_boxMatdotSet {q ℓ : ℕ} {d : Fin ℓ → ℕ} (hq : 1 ≤ q)
    (hd : ∀ i, 2 * d i < q) :
    halfHyperbolicSet q 0 d = boxMatdotSet (fun i ↦ d i + 1) := by
  ext a; rw [mem_halfHyperbolicSet_iff_of_two_mul_lt hq hd, mem_boxMatdotSet_iff]
  refine ⟨fun ⟨_, hle, _, _⟩ i ↦ by have := hle i; omega, fun ha ↦ ?_⟩
  exact ⟨fun i ↦ by have := ha i; have := hd i; omega,
    fun i ↦ by have := ha i; omega, Nat.zero_le _, Nat.zero_le _⟩

/-- **Counterexample to $\mathbf{m} = \mathbf{d}$ in the Remark at `main.tex` line 600**:
for $q = 5, \ell = 1, \mathbf{d} = (1)$, Construction 5 at $F = 0$ is $\{0, 1\}$ (cardinality $2$),
whereas Construction 4 with $\mathbf{m} = \mathbf{d}$ is $\{0\}$ (cardinality $1$). -/
theorem halfHyperbolicSet_zero_ne_boxMatdotSet_self :
    halfHyperbolicSet 5 0 (![1] : Fin 1 → ℕ) ≠ boxMatdotSet (![1] : Fin 1 → ℕ) := by
  intro h
  have hmem : (![1] : Fin 1 → ℕ) ∈ halfHyperbolicSet 5 0 (![1] : Fin 1 → ℕ) := by
    rw [mem_halfHyperbolicSet_iff_of_two_mul_lt (by decide)
      (fun i ↦ by rw [Fin.eq_zero i]; decide)]
    exact ⟨fun i ↦ by rw [Fin.eq_zero i]; decide, fun i ↦ by rw [Fin.eq_zero i],
      Nat.zero_le _, Nat.zero_le _⟩
  rw [h, mem_boxMatdotSet_iff] at hmem
  exact Nat.lt_irrefl 1 (hmem 0)

/-- **Counterexample showing Proposition 7's hypotheses do not force $2 d_i < q$ (`main.tex`
lines 583, 604–605)**: over $q = 5, \ell = 1, m = 2$, $D_A = D_B = \{1, 2\}$ and $d = (3)$ solve
Problem 2 with $D_A +_5 D_A = D_A + D_A$, even though $2 d_0 = 6 \ge 5$. -/
theorem exists_isMatdotSolution_minkowskiSumMod_eq_not_two_mul_lt :
    let DA : Finset (Fin 1 → ℕ) := {![1], ![2]}
    let d : Fin 1 → ℕ := ![3]
    IsMatdotSolution 5 1 2 DA DA d ∧
      minkowskiSumMod 5 DA DA = minkowskiSum DA DA ∧ ¬ (2 * d 0 < 5) := by
  intro DA d
  have hadd : ∀ a ∈ DA, ∀ b ∈ DA, ∀ i : Fin 1, a i + b i < 5 := by
    intro a ha b hb i; rw [Fin.eq_zero i]
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb <;>
      (try rw [Finset.mem_singleton.mp ha]) <;>
      (try rw [Finset.mem_singleton.mp hb]) <;> decide
  have hcard : #DA = 2 := by
    rw [Finset.card_insert_of_notMem (fun h ↦ by
      have h0 := congrFun (Finset.mem_singleton.mp h) 0; exfalso; revert h0; decide),
      Finset.card_singleton]
  have hsol : IsMatdotSolution 5 1 2 DA DA d := by
    rw [isMatdotSolution_def]
    refine ⟨?_, ?_, TauCeti.mem_reducedExponents_iff.mpr fun i ↦ by rw [Fin.eq_zero i]; decide,
      hcard, hcard, ?_, ?_⟩
    · intro a ha; rw [TauCeti.mem_reducedExponents_iff]; intro i; rw [Fin.eq_zero i]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · decide
      · rw [Finset.mem_singleton.mp ha]; decide
    · intro a ha; rw [TauCeti.mem_reducedExponents_iff]; intro i; rw [Fin.eq_zero i]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · decide
      · rw [Finset.mem_singleton.mp ha]; decide
    · intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
      · refine ⟨![2], ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩, ?_⟩
        · ext i; rw [Fin.eq_zero i]; simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d]
          decide
        · rintro b ⟨hb, hsum⟩; rcases Finset.mem_insert.mp hb with rfl | hb
          · have h0 := congrFun hsum 0
            simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d] at h0
            exfalso; revert h0; decide
          · exact Finset.mem_singleton.mp hb
      · rw [Finset.mem_singleton.mp ha]
        refine ⟨![1], ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
        · ext i; rw [Fin.eq_zero i]; simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d]
          decide
        · rintro b ⟨hb, hsum⟩; rcases Finset.mem_insert.mp hb with rfl | hb
          · rfl
          · rw [Finset.mem_singleton.mp hb] at hsum; have h0 := congrFun hsum 0
            simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d] at h0
            exfalso; revert h0; decide
    · intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb
      · refine ⟨![2], ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩, ?_⟩
        · ext i; rw [Fin.eq_zero i]; simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d]
          decide
        · rintro a ⟨ha, hsum⟩; rcases Finset.mem_insert.mp ha with rfl | ha
          · have h0 := congrFun hsum 0
            simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d] at h0
            exfalso; revert h0; decide
          · exact Finset.mem_singleton.mp ha
      · rw [Finset.mem_singleton.mp hb]
        refine ⟨![1], ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
        · ext i; rw [Fin.eq_zero i]; simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d]
          decide
        · rintro a ⟨ha, hsum⟩; rcases Finset.mem_insert.mp ha with rfl | ha
          · rfl
          · rw [Finset.mem_singleton.mp ha] at hsum; have h0 := congrFun hsum 0
            simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d] at h0
            exfalso; revert h0; decide
  exact ⟨hsol, minkowskiSumMod_eq_minkowskiSum hadd, by simp [d]⟩

/-- **Proposition 7 (`\label{proposition:matdot_equals_optimal}`, without assuming $2 d_i < q$)**:
for any symmetric solution $(D_A, D_A, d)$ to Problem 2 with $2 \le q$, $1 \le m$, and
$D_A +_q D_A = D_A + D_A$, setting $F = \mathrm{FB}(D_A + D_A)$ and $D' =
\mathrm{halfHyperbolicSet}\, q\, F\, d$ yields a solution $(D', D', d)$ of size $|D'| \ge m$ with
$D_A \subseteq D'$, $\mathrm{FB}(D_A + D_A) \le \mathrm{FB}(D' + D')$, and smaller or equal
recovery threshold. -/
theorem halfHyperbolic_optimal_of_symmetric {q ℓ m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    {DA : Finset (Fin ℓ → ℕ)} {d : Fin ℓ → ℕ} (hsol : IsMatdotSolution q ℓ m DA DA d)
    (heq : minkowskiSumMod q DA DA = minkowskiSum DA DA) :
    let F := setFootprint q (minkowskiSumMod q DA DA)
    let D' := halfHyperbolicSet q F d
    DA ⊆ D' ∧ m ≤ #D' ∧ IsMatdotSolution q ℓ #D' D' D' d ∧
      minkowskiSumMod q D' D' = minkowskiSum D' D' ∧
      setFootprint q (minkowskiSumMod q DA DA) ≤ setFootprint q (minkowskiSumMod q D' D') ∧
      recoveryThreshold q ℓ (minkowskiSumMod q D' D') ≤
        recoveryThreshold q ℓ (minkowskiSumMod q DA DA) := by
  intro F D'
  rcases (isMatdotSolution_def _ _ _ _ _ _).mp hsol with
    ⟨hDA, _, hd, hcardA, _, huniqA, _⟩
  have hadd : ∀ a ∈ DA, ∀ b ∈ DA, ∀ i : Fin ℓ, a i + b i < q :=
    add_lt_of_minkowskiSumMod_eq_minkowskiSum hq hDA hDA heq
  have hDA_sub : DA ⊆ D' := by
    intro a ha
    have h2a : ∀ i : Fin ℓ, 2 * a i < q := fun i ↦ by have := hadd a ha a ha i; omega
    obtain ⟨b, hb, hsum⟩ := (huniqA a ha).exists
    rw [reduceExpVec_add_eq_add (hadd a ha b hb)] at hsum
    have had : ∀ i : Fin ℓ, a i ≤ d i := fun i ↦ by
      have : a i + b i = d i := congrFun hsum i; omega
    have hda_eq : d - a = b := by
      ext i; have : a i + b i = d i := congrFun hsum i; simp only [Pi.sub_apply]; omega
    have h2da : ∀ i : Fin ℓ, 2 * (d i - a i) < q := fun i ↦ by
      have := hadd b hb b hb i; have := congrFun hda_eq i; simp only [Pi.sub_apply] at this; omega
    have hfp_a : F ≤ pointFootprint q (fun i ↦ 2 * a i) := by
      have hmem : a + a ∈ minkowskiSum DA DA := mem_minkowskiSum_iff.mpr ⟨a, ha, a, ha, rfl⟩
      rw [← heq] at hmem
      have hpt : (fun i ↦ 2 * a i) = a + a := funext fun i ↦ by simp [Pi.add_apply, two_mul]
      rw [hpt]; exact setFootprint_le_pointFootprint hmem
    have hfp_da : F ≤ pointFootprint q (fun i ↦ 2 * (d i - a i)) := by
      have hmem : b + b ∈ minkowskiSum DA DA := mem_minkowskiSum_iff.mpr ⟨b, hb, b, hb, rfl⟩
      rw [← heq] at hmem
      have hpt : (fun i ↦ 2 * (d i - a i)) = b + b := funext fun i ↦ by
        have := congrFun hda_eq i; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; omega
      rw [hpt]; exact setFootprint_le_pointFootprint hmem
    exact mem_halfHyperbolicSet_iff.mpr ⟨hDA ha, h2a, had, h2da, hfp_a, hfp_da⟩
  have hm_le : m ≤ #D' := hcardA ▸ Finset.card_le_card hDA_sub
  have hD'_ne : D'.Nonempty := Finset.card_pos.mp (hm.trans hm_le)
  have hfp_le := halfHyperbolic_setFootprint_ge (d := d) (F := F) hD'_ne
  dsimp only [D'] at hfp_le
  have hfp_le1 : F ≤ setFootprint q (minkowskiSumMod q D' D') := hfp_le.1
  exact ⟨hDA_sub, hm_le, halfHyperbolic_isMatdotSolution hd,
    halfHyperbolic_minkowskiSumMod_eq q F d, hfp_le1,
    by rw [recoveryThreshold_def, recoveryThreshold_def]; omega⟩

/-- **Proposition 7, subset corollary (`main.tex` lines 605–606)**: any subset $D \subseteq D'$ of
size $|D| = m$ yields a solution $(D, d - D, d)$ of size $m$ with footprint at least
$\mathrm{FB}(D_A + D_A)$ and smaller or equal recovery threshold. -/
theorem halfHyperbolic_optimal_of_symmetric_subset {q ℓ m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    {DA D : Finset (Fin ℓ → ℕ)} {d : Fin ℓ → ℕ} (hsol : IsMatdotSolution q ℓ m DA DA d)
    (heq : minkowskiSumMod q DA DA = minkowskiSum DA DA)
    (hD_sub : D ⊆ halfHyperbolicSet q (setFootprint q (minkowskiSumMod q DA DA)) d)
    (hD_card : #D = m) :
    let DB := D.image (fun a ↦ d - a)
    IsMatdotSolution q ℓ m D DB d ∧ minkowskiSumMod q D DB = minkowskiSum D DB ∧
      setFootprint q (minkowskiSumMod q DA DA) ≤ setFootprint q (minkowskiSumMod q D DB) ∧
      recoveryThreshold q ℓ (minkowskiSumMod q D DB) ≤
        recoveryThreshold q ℓ (minkowskiSumMod q DA DA) := by
  classical
  intro DB
  have hprop := halfHyperbolic_optimal_of_symmetric hq hm hsol heq
  set F := setFootprint q (minkowskiSumMod q DA DA)
  set D' := halfHyperbolicSet q F d
  have hDB_sub : DB ⊆ D' := Finset.image_subset_iff.mpr fun a ha ↦
    sub_mem_halfHyperbolicSet_iff (hD_sub ha)
  have hadd : ∀ a ∈ D, ∀ b ∈ DB, ∀ i, a i + b i < q := fun a ha b hb i ↦ by
    have := (mem_halfHyperbolicSet_iff.mp (hD_sub ha)).2.1 i
    have := (mem_halfHyperbolicSet_iff.mp (hDB_sub hb)).2.1 i; omega
  have hinj : Set.InjOn (fun a : Fin ℓ → ℕ ↦ d - a) D := fun a₁ ha₁ a₂ ha₂ heq' ↦ by
    ext i; have h1 := (mem_halfHyperbolicSet_iff.mp (hD_sub ha₁)).2.2.1 i
    have h2 := (mem_halfHyperbolicSet_iff.mp (hD_sub ha₂)).2.2.1 i
    have hi : d i - a₁ i = d i - a₂ i := congrFun heq' i; omega
  have hDB_card : #DB = m := by rw [← hD_card]; exact Finset.card_image_of_injOn hinj
  have hD_red : D ⊆ TauCeti.reducedExponents q ℓ :=
    fun a ha ↦ (mem_halfHyperbolicSet_iff.mp (hD_sub ha)).1
  have hDB_red : DB ⊆ TauCeti.reducedExponents q ℓ :=
    fun b hb ↦ (mem_halfHyperbolicSet_iff.mp (hDB_sub hb)).1
  have hsol_D : IsMatdotSolution q ℓ m D DB d := by
    rw [isMatdotSolution_def]
    refine ⟨hD_red, hDB_red, (isMatdotSolution_def _ _ _ _ _ _).mp hsol |>.2.2.1,
      hD_card, hDB_card, ?_, ?_⟩
    · intro a ha; have had := (mem_halfHyperbolicSet_iff.mp (hD_sub ha)).2.2.1
      have hda_mem : d - a ∈ DB := Finset.mem_image_of_mem _ ha
      refine ⟨d - a, ⟨hda_mem, ?_⟩, fun b ⟨hb, hsum⟩ ↦ ?_⟩
      · rw [reduceExpVec_add_eq_add (hadd a ha (d - a) hda_mem)]
        ext i; have := had i; simp only [Pi.add_apply, Pi.sub_apply]; omega
      · rw [reduceExpVec_add_eq_add (hadd a ha b hb)] at hsum
        ext i; have hi : a i + b i = d i := congrFun hsum i; simp only [Pi.sub_apply]; omega
    · intro b hb; rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      have had := (mem_halfHyperbolicSet_iff.mp (hD_sub ha)).2.2.1
      refine ⟨a, ⟨ha, ?_⟩, fun a' ⟨ha', hsum⟩ ↦ ?_⟩
      · rw [reduceExpVec_add_eq_add (hadd a ha (d - a) hb)]
        ext i; have := had i; simp only [Pi.add_apply, Pi.sub_apply]; omega
      · rw [reduceExpVec_add_eq_add (hadd a' ha' (d - a) hb)] at hsum
        ext i; have hi : a' i + (d i - a i) = d i := congrFun hsum i; have := had i; omega
  have hmmod : minkowskiSumMod q D DB = minkowskiSum D DB := minkowskiSumMod_eq_minkowskiSum hadd
  have hD_ne : D.Nonempty := Finset.card_pos.mp (hD_card.symm ▸ hm)
  have hDB_ne : DB.Nonempty := Finset.card_pos.mp (hDB_card.symm ▸ hm)
  have hsum_sub : minkowskiSumMod q D DB ⊆ minkowskiSumMod q D' D' := by
    intro c hc; rcases mem_minkowskiSumMod_iff.mp hc with ⟨a, ha, b, hb, rfl⟩
    exact mem_minkowskiSumMod_iff.mpr ⟨a, hD_sub ha, b, hDB_sub hb, rfl⟩
  have hfp_le : F ≤ setFootprint q (minkowskiSumMod q D DB) := by
    have h1 := hprop.2.2.2.2.1
    have h2 := setFootprint_anti (q := q) (minkowskiSumMod_nonempty hD_ne hDB_ne) hsum_sub
    exact h1.trans h2
  refine ⟨hsol_D, hmmod, hfp_le, ?_⟩
  rw [recoveryThreshold_def, recoveryThreshold_def]; omega

end Papers.arxiv_2411_19065
