module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2403_14307.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Belief-Propagation Fixed Points: Existence, Concavity, and Uniqueness

Analysis of the cavity belief-propagation recursion `bpIter` / `bpIterReal` on multiregular trees
(`arXiv:2403.14307v1`, `Draft2.tex` Sections 3.2–3.4): uniform bounds, monotonicity, existence of
monotone fixed points from sub- and supersolutions, concavity along nonnegative rays, uniqueness
under eventual strict growth or high temperature ($\rho(\boldsymbol{M}) < 1$), and uniqueness of
the nonnegative fixed point under strictly positive external fields.

## Source correspondence (`Draft2.tex`, `arXiv:2403.14307v1`)
- `\label{corollary_bounds_H}` (L663–674): `bpIterReal_bounds`.
- `\label{corollary_monotony_H}` (L676–692): `monotone_bpIterReal_hStar`, `monotone_bpIterReal_coe`,
  `monotone_bpIterReal_update`, `monotone_bpIterReal_field`, `deriv_bpIterReal_update_nonneg`.
- `\label{notation_fixed_point}`, `\label{lemma existence fixed point H_small H_big}` (L698–761):
  `bpLimit`, `tendsto_bpIterReal_of_subsolution`, `isBPFixedPoint_bpLimit_of_subsolution`,
  `le_bpLimit_of_subsolution`, `tendsto_bpIterReal_of_supersolution`,
  `isBPFixedPoint_bpLimit_of_supersolution`, `bpLimit_le_of_supersolution`,
  `bpLimit_le_liminf_le_limsup_le_bpLimit`, `tendsto_bpIterReal_of_bpLimit_eq`.
- `\label{corollary_existence}` (L763–769): `subsolution_zero_of_nonneg`,
  `bp_existence_zero_top_of_nonneg`.
- `\label{lemma_concavity}` (L783–825): `bpIterReal_nonneg_of_subsolution`,
  `bpIterReal_dir_hasDerivAt2`, `concaveOn_bpIterReal_dir`, `secondDeriv_bpIterReal_update_nonpos`.
- `\label{lemma_uniqueness}`, `\label{remark different condition uniqueness}` (L835–935):
  `bp_unique_of_eventually_strict_inc`, `bp_unique_of_strict_subsolution`.
- `\label{prop: uniqueness for high temp}` (L938–978): `bpIterReal_top_sub_bot_le_mulVec`,
  `bpIterReal_top_sub_bot_le_pow_mulVec`, `bp_unique_of_spectralRadius_lt_one`.
- `\label{corollary_final_strictlypositive_fields}` (L986–997): `le_of_isBPFixedPoint_nonneg`,
  `bp_unique_nonneg_of_pos_fields`.
-/

@[expose] public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix Set
open scoped ENNReal Topology

/-! ### 1. Step Identities, Bounds, Symmetry, Monotonicity, and Continuity -/

section BasicStepProperties

variable {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)

/-- Uniform step equation for `bpIterReal` at all $s + 1$ ($s \ge 0$). -/
theorem bpIterReal_succ (hStar : EdgeIdx k → EReal) (s : ℕ) :
    bpIterReal k β h hStar (s + 1) = bpStepEReal k β h (bpIter k β h hStar s) := by
  ext e; rw [bpIterReal_def, bpIter_succ, EReal.toReal_coe]

/-- Starting the recursion at boundary shifts $z_a^{(b)} - h_a$ of a fixed point $z$ leaves
`bpIterReal` constant at $z$. -/
theorem bpIterReal_fixedPoint {z : EdgeIdx k → ℝ} (hz : IsBPFixedPoint k β h z) (s : ℕ) :
    bpIterReal k β h (fun e ↦ ((z e - h e.1.1 : ℝ) : EReal)) s = z := by
  rw [isBPFixedPoint_def] at hz
  induction s with
  | zero => ext e; rw [bpIterReal_coe_zero]; ring
  | succ m ih => rw [bpIterReal_coe_succ, ih, hz]

private lemma edge_sub_eq_zero_of_classDeg_eq_one {e : EdgeIdx k} (hd : classDeg k e.1.1 = 1)
    (c : Fin n) : k e.1.1 c - (if e.1.2 = c then 1 else 0) = 0 := by
  have hsum : ∑ c' : Fin n, k e.1.1 c' = 1 := by rwa [← classDeg_def]
  have hpos : 1 ≤ k e.1.1 e.1.2 := Nat.pos_of_ne_zero e.2
  by_cases hc : e.1.2 = c
  · subst hc
    have hle : k e.1.1 e.1.2 ≤ 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e.1.2)).trans_eq hsum
    simp [le_antisymm hle hpos]
  · have hpair : k e.1.1 e.1.2 + k e.1.1 c ≤ 1 :=
      calc k e.1.1 e.1.2 + k e.1.1 c
          = ∑ c' ∈ ({e.1.2, c} : Finset (Fin n)), k e.1.1 c' := (Finset.sum_pair hc).symm
        _ ≤ ∑ c' : Fin n, k e.1.1 c' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
        _ = 1 := hsum
    simp [hc, show k e.1.1 c = 0 by omega]

/-- On a degree-1 class edge $(a, b)$, `bpStepEReal` outputs the bare external field $h_a$. -/
theorem bpStepEReal_of_classDeg_eq_one (z : EdgeIdx k → EReal) {e : EdgeIdx k}
    (hd : classDeg k e.1.1 = 1) : bpStepEReal k β h z e = h e.1.1 := by
  rw [bpStepEReal_def]
  have hsum : ∑ c : Fin n, (if hc : k c e.1.1 ≠ 0 then
      ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
        cavityFEReal (β e.1.1 c) (z ⟨(c, e.1.1), hc⟩) else 0) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by rw [edge_sub_eq_zero_of_classDeg_eq_one k hd c]; simp
  rw [hsum, add_zero]

/-- On a degree-1 class edge $(a, b)$, `bpStep` outputs the bare external field $h_a$. -/
theorem bpStep_of_classDeg_eq_one (z : EdgeIdx k → ℝ) {e : EdgeIdx k}
    (hd : classDeg k e.1.1 = 1) : bpStep k β h z e = h e.1.1 := by
  rw [← bpStepEReal_coe]; exact bpStepEReal_of_classDeg_eq_one k β h (fun e' ↦ (z e' : EReal)) hd

/-- On a degree-1 class edge $(a, b)$, `bpIterReal` equals $h_a$ for every $s \ge 1$. -/
theorem bpIterReal_succ_of_classDeg_eq_one (hStar : EdgeIdx k → EReal) (s : ℕ) {e : EdgeIdx k}
    (hd : classDeg k e.1.1 = 1) : bpIterReal k β h hStar (s + 1) e = h e.1.1 := by
  rw [bpIterReal_succ]; exact bpStepEReal_of_classDeg_eq_one k β h (bpIter k β h hStar s) hd

/-- Every fixed point of `bpStep` equals $h_a$ on every degree-1 class edge $(a, b)$. -/
theorem isBPFixedPoint_of_classDeg_eq_one {z : EdgeIdx k → ℝ} (hz : IsBPFixedPoint k β h z)
    {e : EdgeIdx k} (hd : classDeg k e.1.1 = 1) : z e = h e.1.1 := by
  rw [← (isBPFixedPoint_iff k β h).mp hz e]; exact bpStep_of_classDeg_eq_one k β h z hd

/-- Exact first iterate under $+\infty$ boundary fields. -/
theorem bpIterReal_top_one (e : EdgeIdx k) :
    bpIterReal k β h (fun _ ↦ ⊤) 1 e = h e.1.1 + ∑ c : Fin n,
      if k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) * β e.1.1 c else 0 := by
  rw [bpIterReal_one, bpStepEReal_def]; apply congrArg (h e.1.1 + ·)
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : k c e.1.1 ≠ 0
  · rw [dite_eq_left hc, ite_eq_left hc, bpIter_zero, EReal.coe_add_top, cavityFEReal_top]
  · rw [dite_eq_right hc, ite_eq_right hc]

/-- Exact first iterate under $-\infty$ boundary fields. -/
theorem bpIterReal_bot_one (e : EdgeIdx k) :
    bpIterReal k β h (fun _ ↦ ⊥) 1 e = h e.1.1 - ∑ c : Fin n,
      if k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) * β e.1.1 c else 0 := by
  rw [bpIterReal_one, bpStepEReal_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg (h e.1.1 + ·)
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : k c e.1.1 ≠ 0
  · rw [dite_eq_left hc, ite_eq_left hc, bpIter_zero, EReal.add_bot, cavityFEReal_bot, mul_neg]
  · rw [dite_eq_right hc, ite_eq_right hc, neg_zero]

/-- Oddness of `bpStepEReal` under simultaneous negation of external fields and messages. -/
theorem bpStepEReal_neg (z : EdgeIdx k → EReal) :
    bpStepEReal k β (-h) (-z) = -bpStepEReal k β h z := by
  ext e; simp only [bpStepEReal_def, Pi.neg_apply, cavityFEReal_neg, mul_neg, neg_add]
  congr 1; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp

private lemma ereal_coe_neg_add_neg (a : ℝ) (x : EReal) :
    ((-a : ℝ) : EReal) + (-x) = -((a : EReal) + x) := by
  induction x using EReal.rec with
  | bot => simp [EReal.add_bot]
  | top => simp [EReal.add_bot]
  | coe r =>
    rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg]; congr 1; ring

/-- Oddness of `bpIter` under simultaneous negation of external and boundary fields. -/
theorem bpIter_neg (hStar : EdgeIdx k → EReal) (s : ℕ) :
    bpIter k β (-h) (-hStar) s = -bpIter k β h hStar s := by
  induction s with
  | zero =>
    ext e; simp only [bpIter_zero, Pi.neg_apply]; exact ereal_coe_neg_add_neg (h e.1.1) (hStar e)
  | succ m ih =>
    ext e
    rw [bpIter_succ, ih, bpStepEReal_neg, Pi.neg_apply, Pi.neg_apply, EReal.coe_neg, bpIter_succ]

/-- Oddness of `bpIterReal` under simultaneous negation of external and boundary fields. -/
theorem bpIterReal_neg (hStar : EdgeIdx k → EReal) (s : ℕ) :
    bpIterReal k β (-h) (-hStar) s = -bpIterReal k β h hStar s := by
  ext e
  rw [bpIterReal_def, bpIter_neg, Pi.neg_apply, Pi.neg_apply, EReal.toReal_neg_eq, bpIterReal_def]

/-- Continuity of the one-step recursion map `bpStep k β h`. -/
theorem continuous_bpStep : Continuous (bpStep k β h) := by
  refine continuous_pi fun e ↦ ?_
  rw [show (fun z : EdgeIdx k → ℝ ↦ bpStep k β h z e) = fun z ↦
      h e.1.1 + ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
          cavityF (β e.1.1 c) (z ⟨(c, e.1.1), hc⟩) else 0 from
    funext fun z ↦ bpStep_def k β h z e]
  refine continuous_const.add (continuous_finsetSum _ fun c _ ↦ ?_)
  by_cases hc : k c e.1.1 ≠ 0
  · simp_rw [dite_eq_left hc]
    exact continuous_const.mul ((continuous_cavityF (β e.1.1 c)).comp (continuous_apply _))
  · simp_rw [dite_eq_right hc]; exact continuous_const

/-- Continuity of the $s$-step recursion map on finite real boundary fields. -/
theorem continuous_bpIterReal_finite (s : ℕ) :
    Continuous (fun hStar : EdgeIdx k → ℝ ↦ bpIterReal k β h (fun e ↦ (hStar e : EReal)) s) := by
  induction s with
  | zero =>
    refine continuous_pi fun e ↦ ?_
    rw [show (fun hStar : EdgeIdx k → ℝ ↦ bpIterReal k β h (fun e' ↦ (hStar e' : EReal)) 0 e) =
      fun hStar ↦ h e.1.1 + hStar e from funext fun hStar ↦ bpIterReal_coe_zero k β h hStar e]
    exact continuous_const.add (continuous_apply e)
  | succ m ih =>
    rw [show (fun hStar : EdgeIdx k → ℝ ↦
        bpIterReal k β h (fun e' ↦ (hStar e' : EReal)) (m + 1)) =
        bpStep k β h ∘ (fun hStar : EdgeIdx k → ℝ ↦
          bpIterReal k β h (fun e' ↦ (hStar e' : EReal)) m) from
      funext fun hStar ↦ bpIterReal_coe_succ k β h hStar m]
    exact (continuous_bpStep k β h).comp ih

end BasicStepProperties

section BoundsAndMonotonicity

variable {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) {β : Matrix (Fin n) (Fin n) ℝ} (h : Fin n → ℝ)
  (hβ : ∀ a b, 0 ≤ β a b)
include hβ

/-- Uniform lower and upper bounds on the belief-propagation iterates for all $s \ge 1$ and
nonnegative couplings. -/
theorem bpIterReal_bounds (hStar : EdgeIdx k → EReal) {s : ℕ} (hs : 1 ≤ s) (e : EdgeIdx k) :
    (h e.1.1 - ∑ c : Fin n, (if k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) * β e.1.1 c else 0)) ≤
      bpIterReal k β h hStar s e ∧
    bpIterReal k β h hStar s e ≤ h e.1.1 + ∑ c : Fin n, (if k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) * β e.1.1 c else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [← bpIterReal_bot_one k β h e, ← bpIterReal_top_one k β h e,
    bpIterReal_one, bpIterReal_one, bpIterReal_succ]
  exact ⟨mono_bpStepEReal k h hβ (fun _ ↦ by rw [bpIter_zero, EReal.add_bot]; exact bot_le) e,
    mono_bpStepEReal k h hβ (fun _ ↦ by rw [bpIter_zero, EReal.coe_add_top]; exact le_top) e⟩

/-- Monotonicity of `bpIterReal` in the extended-real boundary field for all $s \ge 1$. -/
theorem monotone_bpIterReal_hStar {s : ℕ} (hs : 1 ≤ s) :
    Monotone (fun hStar : EdgeIdx k → EReal ↦ bpIterReal k β h hStar s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  intro h₁ h₂ hle e
  simpa only [bpIter_succ_eq_coe_bpIterReal, EReal.coe_le_coe_iff] using
    mono_bpIter k h hβ (m + 1) hle e

/-- Monotonicity of `bpIterReal` in finite real boundary fields for all $s \ge 0$. -/
theorem monotone_bpIterReal_coe (s : ℕ) :
    Monotone (fun hStar : EdgeIdx k → ℝ ↦ bpIterReal k β h (fun e ↦ (hStar e : EReal)) s) := by
  cases s with
  | zero =>
    intro h₁ h₂ hle e; dsimp only
    rw [bpIterReal_coe_zero, bpIterReal_coe_zero]; exact add_le_add_right (hle e) _
  | succ m =>
    intro h₁ h₂ hle
    exact monotone_bpIterReal_hStar k h hβ (Nat.succ_pos m) fun e ↦
      EReal.coe_le_coe_iff.mpr (hle e)

/-- Coordinatewise monotonicity of `bpIterReal` in a single boundary field component. -/
theorem monotone_bpIterReal_update (hStar : EdgeIdx k → ℝ) (s : ℕ) (d : EdgeIdx k) :
    Monotone (fun t : ℝ ↦
      bpIterReal k β h (fun e' ↦ (Function.update hStar d t e' : EReal)) s) := fun _ _ hle ↦
  monotone_bpIterReal_coe k h hβ s fun e' ↦ by
    by_cases he : e' = d
    · subst he; simpa using hle
    · simp [he]

/-- Monotonicity of `bpIter` in the external field vector $\boldsymbol{h}$ for nonnegative
couplings. -/
theorem mono_bpIter_field {h₁ h₂ : Fin n → ℝ} (hh : h₁ ≤ h₂) (hStar : EdgeIdx k → EReal) (s : ℕ) :
    bpIter k β h₁ hStar s ≤ bpIter k β h₂ hStar s := by
  induction s with
  | zero =>
    intro e; rw [bpIter_zero, bpIter_zero]
    exact add_le_add_left (EReal.coe_le_coe_iff.mpr (hh e.1.1)) _
  | succ m ih =>
    intro e
    rw [bpIter_succ, bpIter_succ, EReal.coe_le_coe_iff, bpStepEReal_def, bpStepEReal_def]
    refine add_le_add (hh e.1.1) (Finset.sum_le_sum fun c _ ↦ ?_)
    by_cases hc : k c e.1.1 ≠ 0
    · rw [dite_eq_left hc, dite_eq_left hc]
      exact mul_le_mul_of_nonneg_left (mono_cavityFEReal (hβ e.1.1 c) (ih _)) (Nat.cast_nonneg _)
    · rw [dite_eq_right hc, dite_eq_right hc]

/-- Monotonicity of `bpIterReal` in the external field vector $\boldsymbol{h}$ for $s \ge 1$. -/
theorem monotone_bpIterReal_field {h₁ h₂ : Fin n → ℝ} (hh : h₁ ≤ h₂) (hStar : EdgeIdx k → EReal)
    {s : ℕ} (hs : 1 ≤ s) :
    bpIterReal k β h₁ hStar s ≤ bpIterReal k β h₂ hStar s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  intro e
  have hiter := mono_bpIter_field k hβ hh hStar (m + 1) e
  rwa [bpIter_succ_eq_coe_bpIterReal, bpIter_succ_eq_coe_bpIterReal, EReal.coe_le_coe_iff] at hiter

end BoundsAndMonotonicity

/-! ### 2. Canonical Limit and Existence of Monotone Fixed Points -/

section LimitBasic

variable {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)

/-- Canonical limit $\bar{\boldsymbol{z}}(\boldsymbol{h}_*) = \lim_{s \to \infty}
\boldsymbol{z}(s, \boldsymbol{h}_*)$ of the belief-propagation iterates. -/
noncomputable def bpLimit (hStar : EdgeIdx k → EReal) : EdgeIdx k → ℝ :=
  Filter.limUnder Filter.atTop (fun s ↦ bpIterReal k β h hStar s)

theorem bpLimit_def (hStar : EdgeIdx k → EReal) :
    bpLimit k β h hStar = Filter.limUnder Filter.atTop (fun s ↦ bpIterReal k β h hStar s) := rfl

/-- Whenever `bpIterReal k β h hStar` converges to `z`, `bpLimit k β h hStar = z`. -/
theorem bpLimit_eq_of_tendsto {hStar : EdgeIdx k → EReal} {z : EdgeIdx k → ℝ}
    (ht : Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop (nhds z)) :
    bpLimit k β h hStar = z := by
  rw [bpLimit_def]; exact ht.limUnder_eq

/-- For a fixed point `z`, `bpLimit` starting from boundary shift `z - h` equals `z`. -/
theorem bpLimit_fixedPoint {z : EdgeIdx k → ℝ} (hz : IsBPFixedPoint k β h z) :
    bpLimit k β h (fun e ↦ ((z e - h e.1.1 : ℝ) : EReal)) = z :=
  bpLimit_eq_of_tendsto k β h
    (by simpa only [bpIterReal_fixedPoint k β h hz] using tendsto_const_nhds)

/-- Oddness of `bpLimit` under negation of external and boundary fields when the limit exists. -/
theorem bpLimit_neg {hStar : EdgeIdx k → EReal}
    (ht : Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop
      (nhds (bpLimit k β h hStar))) :
    bpLimit k β (-h) (-hStar) = -bpLimit k β h hStar :=
  bpLimit_eq_of_tendsto k β (-h) (by simpa only [bpIterReal_neg] using ht.neg)

/-- Any limit of `bpIterReal k β h hStar` is a fixed point of `bpStep k β h`. -/
theorem isBPFixedPoint_of_tendsto {hStar : EdgeIdx k → EReal} {z : EdgeIdx k → ℝ}
    (ht : Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop (nhds z)) :
    IsBPFixedPoint k β h z := by
  rw [isBPFixedPoint_def]
  have h1 := (Filter.tendsto_add_atTop_iff_nat 1).mpr ht
  have h2 := (Filter.tendsto_add_atTop_iff_nat 2).mpr ht
  have hstep := (continuous_bpStep k β h).continuousAt.tendsto.comp h1
  rw [show (bpStep k β h ∘ fun s ↦ bpIterReal k β h hStar (s + 1)) =
      fun s ↦ bpIterReal k β h hStar (s + 2) from
    funext fun s ↦ (bpIterReal_succ_succ k β h hStar s).symm] at hstep
  exact tendsto_nhds_unique hstep h2

/-- The lower boundary choice $\underline{\boldsymbol{h}} = -\boldsymbol{\infty}$ always satisfies
the subsolution inequality. -/
theorem subsolution_bot :
    ∀ e : EdgeIdx k, (h e.1.1 : EReal) + ⊥ ≤ bpIter k β h (fun _ ↦ ⊥) 1 e := fun _ ↦ by
  rw [EReal.add_bot]; exact bot_le

/-- The upper boundary choice $\overline{\boldsymbol{h}} = +\boldsymbol{\infty}$ always satisfies
the supersolution inequality. -/
theorem supersolution_top :
    ∀ e : EdgeIdx k, bpIter k β h (fun _ ↦ ⊤) 1 e ≤ (h e.1.1 : EReal) + ⊤ := fun _ ↦ by
  rw [EReal.coe_add_top]; exact le_top

/-- Equivalent finite-real formulations of the subsolution condition. -/
theorem subsolution_coe_iff (hUnder : EdgeIdx k → ℝ) (e : EdgeIdx k) :
    ((h e.1.1 : EReal) + (hUnder e : EReal) ≤
        bpIter k β h (fun e' ↦ (hUnder e' : EReal)) 1 e ↔
      h e.1.1 + hUnder e ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 1 e) ∧
    (h e.1.1 + hUnder e ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 1 e ↔
      hUnder e ≤ ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
          cavityF (β e.1.1 c) (h c + hUnder ⟨(c, e.1.1), hc⟩) else 0) := by
  constructor
  · rw [← EReal.coe_add, bpIter_succ_eq_coe_bpIterReal k β h _ 0, EReal.coe_le_coe_iff]
  · rw [bpIterReal_coe_succ, bpStep_def]; simp_rw [bpIterReal_coe_zero]
    exact add_le_add_iff_left (h e.1.1)

private lemma zero_eq_coe_zero :
    (0 : EdgeIdx k → EReal) = fun e' ↦ (((0 : EdgeIdx k → ℝ) e' : ℝ) : EReal) := by
  ext; simp

private lemma subsolution_neg_of_supersolution {hOver : EdgeIdx k → EReal}
    (hsup : ∀ e : EdgeIdx k, bpIter k β h hOver 1 e ≤ (h e.1.1 : EReal) + hOver e)
    (e : EdgeIdx k) : ((-h) e.1.1 : EReal) + (-hOver) e ≤ bpIter k β (-h) (-hOver) 1 e := by
  rw [Pi.neg_apply, Pi.neg_apply, ereal_coe_neg_add_neg, bpIter_neg, Pi.neg_apply]
  exact EReal.neg_le_neg_iff.mpr (hsup e)

end LimitBasic

section Existence

variable {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) {β : Matrix (Fin n) (Fin n) ℝ} (h : Fin n → ℝ)
  (hβ : ∀ a b, 0 ≤ β a b)
include hβ

/-- Monotonicity of `bpLimit` in the boundary field when both limits exist. -/
theorem bpLimit_mono {hStar₁ hStar₂ : EdgeIdx k → EReal} (hle : hStar₁ ≤ hStar₂)
    (ht₁ : Filter.Tendsto (fun s ↦ bpIterReal k β h hStar₁ s) Filter.atTop
      (nhds (bpLimit k β h hStar₁)))
    (ht₂ : Filter.Tendsto (fun s ↦ bpIterReal k β h hStar₂ s) Filter.atTop
      (nhds (bpLimit k β h hStar₂))) :
    bpLimit k β h hStar₁ ≤ bpLimit k β h hStar₂ := fun e ↦
  le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp ht₁ e) (tendsto_pi_nhds.mp ht₂ e)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hs ↦ monotone_bpIterReal_hStar k h hβ hs hle e⟩)

/-- Monotonicity of `bpLimit` in the external field when both limits exist. -/
theorem bpLimit_field_mono {h₁ h₂ : Fin n → ℝ} (hh : h₁ ≤ h₂) (hStar : EdgeIdx k → EReal)
    (ht₁ : Filter.Tendsto (fun s ↦ bpIterReal k β h₁ hStar s) Filter.atTop
      (nhds (bpLimit k β h₁ hStar)))
    (ht₂ : Filter.Tendsto (fun s ↦ bpIterReal k β h₂ hStar s) Filter.atTop
      (nhds (bpLimit k β h₂ hStar))) :
    bpLimit k β h₁ hStar ≤ bpLimit k β h₂ hStar := fun e ↦
  le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp ht₁ e) (tendsto_pi_nhds.mp ht₂ e)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hs ↦ monotone_bpIterReal_field k hβ hh hStar hs e⟩)

/-- Monotonicity of `bpIter` in the iteration step $s$ from any subsolution. -/
theorem monotone_bpIter_of_subsolution {hUnder : EdgeIdx k → EReal}
    (hsub : ∀ e : EdgeIdx k, (h e.1.1 : EReal) + hUnder e ≤ bpIter k β h hUnder 1 e) :
    Monotone (fun s : ℕ ↦ bpIter k β h hUnder s) := by
  refine monotone_nat_of_le_succ fun s ↦ ?_
  induction s with
  | zero => intro e; simpa [bpIter_zero] using hsub e
  | succ m ih =>
    intro e; rw [bpIter_succ, bpIter_succ, EReal.coe_le_coe_iff]
    exact mono_bpStepEReal k h hβ ih e

/-- Monotonicity of $s \mapsto \boldsymbol{z}(s + 1, \underline{\boldsymbol{h}})$ from any
subsolution. -/
theorem monotone_bpIterReal_succ_of_subsolution {hUnder : EdgeIdx k → EReal}
    (hsub : ∀ e : EdgeIdx k, (h e.1.1 : EReal) + hUnder e ≤ bpIter k β h hUnder 1 e) :
    Monotone (fun s : ℕ ↦ bpIterReal k β h hUnder (s + 1)) := fun s₁ s₂ hle e ↦ by
  simpa only [bpIter_succ_eq_coe_bpIterReal, EReal.coe_le_coe_iff] using
    monotone_bpIter_of_subsolution k h hβ hsub (Nat.add_le_add_right hle 1) e

/-- Monotonicity of $s \mapsto \boldsymbol{z}(s, \underline{\boldsymbol{h}})$ for all $s \ge 0$
from a finite real subsolution. -/
theorem monotone_bpIterReal_coe_of_subsolution {hUnder : EdgeIdx k → ℝ}
    (hsub : ∀ e : EdgeIdx k,
      h e.1.1 + hUnder e ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 1 e) :
    Monotone (fun s : ℕ ↦ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) s) := by
  refine monotone_nat_of_le_succ fun s e ↦ ?_
  have hsub' : ∀ e', (h e'.1.1 : EReal) + (hUnder e' : EReal) ≤
      bpIter k β h (fun e'' ↦ (hUnder e'' : EReal)) 1 e' :=
    fun e' ↦ (subsolution_coe_iff k β h hUnder e').1.mpr (hsub e')
  cases s with
  | zero => rw [bpIterReal_coe_zero]; exact hsub e
  | succ m => exact monotone_bpIterReal_succ_of_subsolution k h hβ hsub' (Nat.le_succ m) e

/-- Convergence of the belief-propagation iterates from any subsolution to `bpLimit`. -/
theorem tendsto_bpIterReal_of_subsolution {hUnder : EdgeIdx k → EReal}
    (hsub : ∀ e : EdgeIdx k, (h e.1.1 : EReal) + hUnder e ≤ bpIter k β h hUnder 1 e) :
    Filter.Tendsto (fun s ↦ bpIterReal k β h hUnder s) Filter.atTop
      (nhds (bpLimit k β h hUnder)) := by
  have hz : Filter.Tendsto (fun s ↦ bpIterReal k β h hUnder s) Filter.atTop
      (nhds fun e ↦ ⨆ s : ℕ, bpIterReal k β h hUnder (s + 1) e) := by
    rw [tendsto_pi_nhds]; intro e
    have hbdd : BddAbove (Set.range fun s : ℕ ↦ bpIterReal k β h hUnder (s + 1) e) :=
      ⟨_, by rintro _ ⟨s, rfl⟩; exact (bpIterReal_bounds k h hβ hUnder (Nat.succ_pos s) e).2⟩
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp <| tendsto_atTop_ciSup
      (fun _ _ hle ↦ monotone_bpIterReal_succ_of_subsolution k h hβ hsub hle e) hbdd
  rwa [bpLimit_eq_of_tendsto k β h hz]

/-- The limit of the belief-propagation iterates from a subsolution is a fixed point. -/
theorem isBPFixedPoint_bpLimit_of_subsolution {hUnder : EdgeIdx k → EReal}
    (hsub : ∀ e : EdgeIdx k, (h e.1.1 : EReal) + hUnder e ≤ bpIter k β h hUnder 1 e) :
    IsBPFixedPoint k β h (bpLimit k β h hUnder) :=
  isBPFixedPoint_of_tendsto k β h (tendsto_bpIterReal_of_subsolution k h hβ hsub)

/-- Every iterate $s + 1$ from a subsolution lies below the limiting fixed point. -/
theorem bpIterReal_succ_le_bpLimit_of_subsolution {hUnder : EdgeIdx k → EReal}
    (hsub : ∀ e : EdgeIdx k, (h e.1.1 : EReal) + hUnder e ≤ bpIter k β h hUnder 1 e)
    (s : ℕ) (e : EdgeIdx k) : bpIterReal k β h hUnder (s + 1) e ≤ bpLimit k β h hUnder e := by
  refine ge_of_tendsto (tendsto_pi_nhds.mp (tendsto_bpIterReal_of_subsolution k h hβ hsub) e)
    (Filter.eventually_atTop.mpr ⟨s + 1, fun t ht ↦ ?_⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show s + 1 + m = (s + m) + 1 by omega]
  exact monotone_bpIterReal_succ_of_subsolution k h hβ hsub (Nat.le_add_right s m) e

/-- Lower bound $h_a + \underline{h}_a^{(b)} \le \bar{z}_a^{(b)}(\underline{\boldsymbol{h}})$ for
every subsolution. -/
theorem le_bpLimit_of_subsolution {hUnder : EdgeIdx k → EReal}
    (hsub : ∀ e : EdgeIdx k, (h e.1.1 : EReal) + hUnder e ≤ bpIter k β h hUnder 1 e)
    (e : EdgeIdx k) : (h e.1.1 : EReal) + hUnder e ≤ (bpLimit k β h hUnder e : EReal) :=
  (hsub e).trans <| by
    rw [bpIter_succ_eq_coe_bpIterReal k β h hUnder 0, EReal.coe_le_coe_iff]
    exact bpIterReal_succ_le_bpLimit_of_subsolution k h hβ hsub 0 e

/-- Antitonicity of `bpIter` in the iteration step $s$ from any supersolution. -/
theorem antitone_bpIter_of_supersolution {hOver : EdgeIdx k → EReal}
    (hsup : ∀ e : EdgeIdx k, bpIter k β h hOver 1 e ≤ (h e.1.1 : EReal) + hOver e) :
    Antitone (fun s : ℕ ↦ bpIter k β h hOver s) := fun _ _ hle e ↦ by
  simpa only [bpIter_neg, Pi.neg_apply, EReal.neg_le_neg_iff] using
    monotone_bpIter_of_subsolution k (-h) hβ (subsolution_neg_of_supersolution k β h hsup) hle e

/-- Antitonicity of $s \mapsto \boldsymbol{z}(s + 1, \overline{\boldsymbol{h}})$ from any
supersolution. -/
theorem antitone_bpIterReal_succ_of_supersolution {hOver : EdgeIdx k → EReal}
    (hsup : ∀ e : EdgeIdx k, bpIter k β h hOver 1 e ≤ (h e.1.1 : EReal) + hOver e) :
    Antitone (fun s : ℕ ↦ bpIterReal k β h hOver (s + 1)) := fun _ _ hle e ↦ by
  simpa only [bpIterReal_neg, Pi.neg_apply, neg_le_neg_iff] using
    monotone_bpIterReal_succ_of_subsolution k (-h) hβ
      (subsolution_neg_of_supersolution k β h hsup) hle e

/-- Antitonicity of $s \mapsto \boldsymbol{z}(s, \overline{\boldsymbol{h}})$ for all $s \ge 0$
from a finite real supersolution. -/
theorem antitone_bpIterReal_coe_of_supersolution {hOver : EdgeIdx k → ℝ}
    (hsup : ∀ e : EdgeIdx k,
      bpIterReal k β h (fun e' ↦ (hOver e' : EReal)) 1 e ≤ h e.1.1 + hOver e) :
    Antitone (fun s : ℕ ↦ bpIterReal k β h (fun e' ↦ (hOver e' : EReal)) s) := by
  have hneg_coe : (fun e' ↦ (((-hOver) e' : ℝ) : EReal)) = -(fun e' ↦ (hOver e' : EReal)) := by
    ext; simp
  have hsub : ∀ e, (-h) e.1.1 + (-hOver) e ≤
      bpIterReal k β (-h) (fun e' ↦ (((-hOver) e' : ℝ) : EReal)) 1 e := fun e ↦ by
    rw [hneg_coe, bpIterReal_neg, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply]; linarith [hsup e]
  intro s₁ s₂ hle e
  have hm := monotone_bpIterReal_coe_of_subsolution k (-h) hβ hsub hle e
  dsimp only at hm ⊢
  rwa [hneg_coe, bpIterReal_neg, bpIterReal_neg, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff] at hm

/-- Convergence of the belief-propagation iterates from any supersolution to `bpLimit`. -/
theorem tendsto_bpIterReal_of_supersolution {hOver : EdgeIdx k → EReal}
    (hsup : ∀ e : EdgeIdx k, bpIter k β h hOver 1 e ≤ (h e.1.1 : EReal) + hOver e) :
    Filter.Tendsto (fun s ↦ bpIterReal k β h hOver s) Filter.atTop
      (nhds (bpLimit k β h hOver)) := by
  have hconv : Filter.Tendsto (fun s ↦ bpIterReal k β h hOver s) Filter.atTop
      (nhds (-bpLimit k β (-h) (-hOver))) := by
    simpa only [bpIterReal_neg, neg_neg] using (tendsto_bpIterReal_of_subsolution k (-h) hβ
      (subsolution_neg_of_supersolution k β h hsup)).neg
  rwa [bpLimit_eq_of_tendsto k β h hconv]

/-- The limit of the belief-propagation iterates from a supersolution is a fixed point. -/
theorem isBPFixedPoint_bpLimit_of_supersolution {hOver : EdgeIdx k → EReal}
    (hsup : ∀ e : EdgeIdx k, bpIter k β h hOver 1 e ≤ (h e.1.1 : EReal) + hOver e) :
    IsBPFixedPoint k β h (bpLimit k β h hOver) :=
  isBPFixedPoint_of_tendsto k β h (tendsto_bpIterReal_of_supersolution k h hβ hsup)

/-- Every iterate $s + 1$ from a supersolution lies above the limiting fixed point. -/
theorem bpLimit_le_bpIterReal_succ_of_supersolution {hOver : EdgeIdx k → EReal}
    (hsup : ∀ e : EdgeIdx k, bpIter k β h hOver 1 e ≤ (h e.1.1 : EReal) + hOver e)
    (s : ℕ) (e : EdgeIdx k) : bpLimit k β h hOver e ≤ bpIterReal k β h hOver (s + 1) e := by
  have hle := bpIterReal_succ_le_bpLimit_of_subsolution k (-h) hβ
    (subsolution_neg_of_supersolution k β h hsup) s e
  rw [bpIterReal_neg, bpLimit_neg k β h (tendsto_bpIterReal_of_supersolution k h hβ hsup)] at hle
  simpa only [Pi.neg_apply, neg_le_neg_iff] using hle

/-- Upper bound $\bar{z}_a^{(b)}(\overline{\boldsymbol{h}}) \le h_a + \overline{h}_a^{(b)}$ for
every supersolution. -/
theorem bpLimit_le_of_supersolution {hOver : EdgeIdx k → EReal}
    (hsup : ∀ e : EdgeIdx k, bpIter k β h hOver 1 e ≤ (h e.1.1 : EReal) + hOver e)
    (e : EdgeIdx k) : (bpLimit k β h hOver e : EReal) ≤ (h e.1.1 : EReal) + hOver e :=
  le_trans (by
    rw [bpIter_succ_eq_coe_bpIterReal k β h hOver 0, EReal.coe_le_coe_iff]
    exact bpLimit_le_bpIterReal_succ_of_supersolution k h hβ hsup 0 e) (hsup e)

/-- Eventual upper boundedness of each coordinate sequence $s \mapsto z_e(s, \boldsymbol{h}_*)$. -/
theorem bpIterReal_isBoundedUnder_le (hStar : EdgeIdx k → EReal) (e : EdgeIdx k) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun s ↦ bpIterReal k β h hStar s e) :=
  ⟨_, Filter.eventually_atTop.mpr ⟨1, fun _ hs ↦ (bpIterReal_bounds k h hβ hStar hs e).2⟩⟩

/-- Eventual lower boundedness of each coordinate sequence $s \mapsto z_e(s, \boldsymbol{h}_*)$. -/
theorem bpIterReal_isBoundedUnder_ge (hStar : EdgeIdx k → EReal) (e : EdgeIdx k) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun s ↦ bpIterReal k β h hStar s e) :=
  ⟨_, Filter.eventually_atTop.mpr ⟨1, fun _ hs ↦ (bpIterReal_bounds k h hβ hStar hs e).1⟩⟩

/-- Squeeze bounds for `liminf` and `limsup` of any boundary field sandwiched between a subsolution
and a supersolution. -/
theorem bpLimit_le_liminf_le_limsup_le_bpLimit {hUnder hStar hOver : EdgeIdx k → EReal}
    (hsub : ∀ e : EdgeIdx k, (h e.1.1 : EReal) + hUnder e ≤ bpIter k β h hUnder 1 e)
    (hsup : ∀ e : EdgeIdx k, bpIter k β h hOver 1 e ≤ (h e.1.1 : EReal) + hOver e)
    (hle₁ : hUnder ≤ hStar) (hle₂ : hStar ≤ hOver) (e : EdgeIdx k) :
    bpLimit k β h hUnder e ≤ Filter.liminf (fun s ↦ bpIterReal k β h hStar s e) Filter.atTop ∧
    Filter.liminf (fun s ↦ bpIterReal k β h hStar s e) Filter.atTop ≤
      Filter.limsup (fun s ↦ bpIterReal k β h hStar s e) Filter.atTop ∧
    Filter.limsup (fun s ↦ bpIterReal k β h hStar s e) Filter.atTop ≤ bpLimit k β h hOver e := by
  have htU := tendsto_pi_nhds.mp (tendsto_bpIterReal_of_subsolution k h hβ hsub) e
  have htO := tendsto_pi_nhds.mp (tendsto_bpIterReal_of_supersolution k h hβ hsup) e
  have hbdS_le := bpIterReal_isBoundedUnder_le k h hβ hStar e
  have hbdS_ge := bpIterReal_isBoundedUnder_ge k h hβ hStar e
  refine ⟨?_, Filter.liminf_le_limsup hbdS_le hbdS_ge, ?_⟩
  · rw [← htU.liminf_eq]
    exact Filter.liminf_le_liminf
      (Filter.eventually_atTop.mpr ⟨1, fun _ hs ↦ monotone_bpIterReal_hStar k h hβ hs hle₁ e⟩)
      (bpIterReal_isBoundedUnder_ge k h hβ hUnder e) hbdS_le.isCoboundedUnder_ge
  · rw [← htO.limsup_eq]
    exact Filter.limsup_le_limsup
      (Filter.eventually_atTop.mpr ⟨1, fun _ hs ↦ monotone_bpIterReal_hStar k h hβ hs hle₂ e⟩)
      hbdS_ge.isCoboundedUnder_le (bpIterReal_isBoundedUnder_le k h hβ hOver e)

/-- Convergence of `bpIterReal k β h hStar` whenever its sandwiching sub- and supersolutions share
the same limiting fixed point. -/
theorem tendsto_bpIterReal_of_bpLimit_eq {hUnder hStar hOver : EdgeIdx k → EReal}
    (hsub : ∀ e : EdgeIdx k, (h e.1.1 : EReal) + hUnder e ≤ bpIter k β h hUnder 1 e)
    (hsup : ∀ e : EdgeIdx k, bpIter k β h hOver 1 e ≤ (h e.1.1 : EReal) + hOver e)
    (hle₁ : hUnder ≤ hStar) (hle₂ : hStar ≤ hOver)
    (heq : bpLimit k β h hUnder = bpLimit k β h hOver) :
    Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop
      (nhds (bpLimit k β h hUnder)) := by
  rw [tendsto_pi_nhds]; intro e
  have htU := tendsto_pi_nhds.mp (tendsto_bpIterReal_of_subsolution k h hβ hsub) e
  have htO := tendsto_pi_nhds.mp (tendsto_bpIterReal_of_supersolution k h hβ hsup) e
  rw [← heq] at htO
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htU htO
    (Filter.eventually_atTop.mpr ⟨1, fun _ hs ↦ monotone_bpIterReal_hStar k h hβ hs hle₁ e⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hs ↦ monotone_bpIterReal_hStar k h hβ hs hle₂ e⟩)

/-- Convergence of the $-\infty$ boundary recursion for all nonnegative couplings. -/
theorem tendsto_bpIterReal_bot : Filter.Tendsto (fun s ↦ bpIterReal k β h (fun _ ↦ ⊥) s)
    Filter.atTop (nhds (bpLimit k β h (fun _ ↦ ⊥))) :=
  tendsto_bpIterReal_of_subsolution k h hβ (subsolution_bot k β h)

/-- The $-\infty$ boundary limit is always a fixed point of `bpStep`. -/
theorem isBPFixedPoint_bpLimit_bot : IsBPFixedPoint k β h (bpLimit k β h (fun _ ↦ ⊥)) :=
  isBPFixedPoint_bpLimit_of_subsolution k h hβ (subsolution_bot k β h)

/-- Convergence of the $+\infty$ boundary recursion for all nonnegative couplings. -/
theorem tendsto_bpIterReal_top : Filter.Tendsto (fun s ↦ bpIterReal k β h (fun _ ↦ ⊤) s)
    Filter.atTop (nhds (bpLimit k β h (fun _ ↦ ⊤))) :=
  tendsto_bpIterReal_of_supersolution k h hβ (supersolution_top k β h)

/-- The $+\infty$ boundary limit is always a fixed point of `bpStep`. -/
theorem isBPFixedPoint_bpLimit_top : IsBPFixedPoint k β h (bpLimit k β h (fun _ ↦ ⊤)) :=
  isBPFixedPoint_bpLimit_of_supersolution k h hβ (supersolution_top k β h)

/-- Under nonnegative external fields, free boundary conditions ($\underline{\boldsymbol{h}} = 0$)
satisfy the subsolution inequality. -/
theorem subsolution_zero_of_nonneg {h : Fin n → ℝ} (hh : ∀ a : Fin n, 0 ≤ h a) (e : EdgeIdx k) :
    (h e.1.1 : EReal) + (0 : EdgeIdx k → EReal) e ≤ bpIter k β h 0 1 e := by
  rw [zero_eq_coe_zero k]
  refine (subsolution_coe_iff k β h 0 e).1.mpr ((subsolution_coe_iff k β h 0 e).2.mpr ?_)
  refine Finset.sum_nonneg fun c _ ↦ ?_
  by_cases hc : k c e.1.1 ≠ 0
  · rw [dite_eq_left hc, Pi.zero_apply, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (cavityF_nonneg (hβ e.1.1 c) (hh c))
  · rw [dite_eq_right hc]

/-- Under nonnegative external fields and couplings, free ($0$) and plus ($+\infty$) boundary
conditions yield monotone non-decreasing and non-increasing sequences converging to fixed points
with $\bar{\boldsymbol{z}}(0) \ge \boldsymbol{h}$. -/
theorem bp_existence_zero_top_of_nonneg {h : Fin n → ℝ} (hh : ∀ a : Fin n, 0 ≤ h a) :
    Monotone (fun s : ℕ ↦ bpIterReal k β h 0 s) ∧
    Filter.Tendsto (fun s ↦ bpIterReal k β h 0 s) Filter.atTop (nhds (bpLimit k β h 0)) ∧
    IsBPFixedPoint k β h (bpLimit k β h 0) ∧
    (∀ e : EdgeIdx k, h e.1.1 ≤ bpLimit k β h 0 e) ∧
    Antitone (fun s : ℕ ↦ bpIterReal k β h (fun _ ↦ ⊤) (s + 1)) ∧
    Filter.Tendsto (fun s ↦ bpIterReal k β h (fun _ ↦ ⊤) s) Filter.atTop
      (nhds (bpLimit k β h (fun _ ↦ ⊤))) ∧
    IsBPFixedPoint k β h (bpLimit k β h (fun _ ↦ ⊤)) := by
  have hsub0 := subsolution_zero_of_nonneg k hβ hh
  have hsubR : ∀ e, h e.1.1 + (0 : EdgeIdx k → ℝ) e ≤
      bpIterReal k β h (fun e' ↦ ((0 : EdgeIdx k → ℝ) e' : EReal)) 1 e := fun e ↦
    (subsolution_coe_iff k β h 0 e).1.mp (by rw [← zero_eq_coe_zero k]; exact hsub0 e)
  refine ⟨by simpa only [← zero_eq_coe_zero k] using
      monotone_bpIterReal_coe_of_subsolution k h hβ hsubR,
    tendsto_bpIterReal_of_subsolution k h hβ hsub0,
    isBPFixedPoint_bpLimit_of_subsolution k h hβ hsub0,
    fun e ↦ by simpa only [Pi.zero_apply, add_zero, EReal.coe_le_coe_iff] using
      le_bpLimit_of_subsolution k h hβ hsub0 e,
    antitone_bpIterReal_succ_of_supersolution k h hβ (supersolution_top k β h),
    tendsto_bpIterReal_top k h hβ, isBPFixedPoint_bpLimit_top k h hβ⟩

end Existence

/-! ### 3. Concavity of Iterates Along Nonnegative Perturbations -/

private lemma hasDerivAt_cavityF_comp {b x : ℝ} {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun ρ ↦ cavityF b (f ρ)) (deriv (cavityF b) (f x) * f') x :=
  (by rw [deriv_cavityF_eq]; exact hasDerivAt_cavityF b (f x) :
    HasDerivAt (cavityF b) (deriv (cavityF b) (f x)) (f x)).comp x hf

private lemma hasDerivAt_deriv_cavityF_comp {b x : ℝ} {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun ρ ↦ deriv (cavityF b) (f ρ))
      (deriv (deriv (cavityF b)) (f x) * f') x :=
  (by rw [(hasDerivAt_deriv_cavityF b (f x)).deriv]; exact hasDerivAt_deriv_cavityF b (f x) :
    HasDerivAt (deriv (cavityF b)) (deriv (deriv (cavityF b)) (f x)) (f x)).comp x hf

section Concavity

variable {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) {β : Matrix (Fin n) (Fin n) ℝ} (h : Fin n → ℝ)
  (hβ : ∀ a b, 0 ≤ β a b)
include hβ

/-- Nonnegativity of all iterates starting from any boundary field above a nonnegative-shifted
subsolution. -/
theorem bpIterReal_nonneg_of_subsolution {hUnder hStar : EdgeIdx k → ℝ}
    (hsub : ∀ e : EdgeIdx k,
      h e.1.1 + hUnder e ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 1 e)
    (hpos : ∀ e : EdgeIdx k, 0 ≤ h e.1.1 + hUnder e) (hle : hUnder ≤ hStar)
    (s : ℕ) (e : EdgeIdx k) :
    0 ≤ bpIterReal k β h (fun e' ↦ (hStar e' : EReal)) s e :=
  calc (0 : ℝ) ≤ h e.1.1 + hUnder e := hpos e
    _ = bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 0 e :=
        (bpIterReal_coe_zero k β h hUnder e).symm
    _ ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) s e :=
        monotone_bpIterReal_coe_of_subsolution k h hβ hsub (Nat.zero_le s) e
    _ ≤ bpIterReal k β h (fun e' ↦ (hStar e' : EReal)) s e :=
        monotone_bpIterReal_coe k h hβ s hle e

private lemma bpIterReal_dir_hasDerivAt2_aux {hStar v : EdgeIdx k → ℝ}
    (hv : ∀ e : EdgeIdx k, 0 ≤ v e) (s : ℕ) :
    ∃ g' g'' : EdgeIdx k → ℝ → ℝ, ∀ (e : EdgeIdx k) (ρ : ℝ),
      HasDerivAt
        (fun r : ℝ ↦ bpIterReal k β h (fun e' ↦ ((hStar e' + r * v e' : ℝ) : EReal)) s e)
        (g' e ρ) ρ ∧
      HasDerivAt (g' e) (g'' e ρ) ρ ∧
      0 ≤ g' e ρ ∧
      ((∀ m < s, ∀ e' : EdgeIdx k,
          0 ≤ bpIterReal k β h (fun e'' ↦ ((hStar e'' + ρ * v e'' : ℝ) : EReal)) m e') →
        g'' e ρ ≤ 0) := by
  induction s with
  | zero =>
    refine ⟨fun e _ ↦ v e, fun _ _ ↦ 0, fun e ρ ↦ ?_⟩
    rw [show (fun r : ℝ ↦ bpIterReal k β h (fun e' ↦ ((hStar e' + r * v e' : ℝ) : EReal)) 0 e) =
        fun r ↦ h e.1.1 + (hStar e + r * v e) from
      funext fun r ↦ bpIterReal_coe_zero k β h (fun e' ↦ hStar e' + r * v e') e]
    exact ⟨((((hasDerivAt_id' ρ).mul_const (v e)).congr_deriv (one_mul _)).const_add
        (hStar e)).const_add (h e.1.1), hasDerivAt_const ρ (v e), hv e, fun _ ↦ le_refl 0⟩
  | succ m ih =>
    obtain ⟨g', g'', hih⟩ := ih
    let G : EdgeIdx k → ℝ → ℝ := fun e ρ ↦
      bpIterReal k β h (fun e' ↦ ((hStar e' + ρ * v e' : ℝ) : EReal)) m e
    let G' : EdgeIdx k → ℝ → ℝ := fun e ρ ↦ ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
      ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
        (deriv (cavityF (β e.1.1 c)) (G ⟨(c, e.1.1), hc⟩ ρ) * g' ⟨(c, e.1.1), hc⟩ ρ) else 0
    let G'' : EdgeIdx k → ℝ → ℝ := fun e ρ ↦ ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
      ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
        (deriv (deriv (cavityF (β e.1.1 c))) (G ⟨(c, e.1.1), hc⟩ ρ) *
            g' ⟨(c, e.1.1), hc⟩ ρ * g' ⟨(c, e.1.1), hc⟩ ρ +
          deriv (cavityF (β e.1.1 c)) (G ⟨(c, e.1.1), hc⟩ ρ) * g'' ⟨(c, e.1.1), hc⟩ ρ) else 0
    refine ⟨G', G'', fun e ρ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [show (fun r : ℝ ↦ bpIterReal k β h
            (fun e' ↦ ((hStar e' + r * v e' : ℝ) : EReal)) (m + 1) e) =
          fun r ↦ h e.1.1 + ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
            ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
              cavityF (β e.1.1 c) (G ⟨(c, e.1.1), hc⟩ r) else 0 from
        funext fun r ↦ by rw [bpIterReal_coe_succ, bpStep_def]]
      refine (HasDerivAt.fun_sum fun c _ ↦ ?_).const_add (h e.1.1)
      by_cases hc : k c e.1.1 ≠ 0
      · simp_rw [dite_eq_left hc]
        exact (hasDerivAt_cavityF_comp (hih ⟨(c, e.1.1), hc⟩ ρ).1).const_mul _
      · simp_rw [dite_eq_right hc]; exact hasDerivAt_const ρ (0 : ℝ)
    · refine HasDerivAt.fun_sum fun c _ ↦ ?_
      by_cases hc : k c e.1.1 ≠ 0
      · simp_rw [dite_eq_left hc]
        exact ((hasDerivAt_deriv_cavityF_comp (b := β e.1.1 c) (hih ⟨(c, e.1.1), hc⟩ ρ).1).mul
          (hih ⟨(c, e.1.1), hc⟩ ρ).2.1).const_mul _
      · simp_rw [dite_eq_right hc]; exact hasDerivAt_const ρ (0 : ℝ)
    · refine Finset.sum_nonneg fun c _ ↦ ?_
      by_cases hc : k c e.1.1 ≠ 0
      · rw [dite_eq_left hc]
        exact mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (deriv_cavityF_nonneg (hβ e.1.1 c) _) (hih ⟨(c, e.1.1), hc⟩ ρ).2.2.1)
      · rw [dite_eq_right hc]
    · intro hnn
      refine Finset.sum_nonpos fun c _ ↦ ?_
      by_cases hc : k c e.1.1 ≠ 0
      · rw [dite_eq_left hc]
        have ht1 : deriv (deriv (cavityF (β e.1.1 c))) (G ⟨(c, e.1.1), hc⟩ ρ) *
            g' ⟨(c, e.1.1), hc⟩ ρ * g' ⟨(c, e.1.1), hc⟩ ρ ≤ 0 := by
          rw [mul_assoc, ← sq]
          exact mul_nonpos_of_nonpos_of_nonneg
            (secondDeriv_cavityF_nonpos (hβ e.1.1 c) (hnn m (Nat.lt_succ_self m) _)) (sq_nonneg _)
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (add_nonpos ht1 <|
          mul_nonpos_of_nonneg_of_nonpos (deriv_cavityF_nonneg (hβ e.1.1 c) _)
            ((hih ⟨(c, e.1.1), hc⟩ ρ).2.2.2 fun j hj ↦ hnn j (Nat.lt_succ_of_lt hj)))
      · rw [dite_eq_right hc]

/-- Twice differentiability along any nonnegative ray $\rho \mapsto \boldsymbol{h}_* + \rho
\boldsymbol{v}$ with nonnegative first derivative on $\mathbb{R}$ and nonpositive second
derivative on $[0, \infty)$. -/
theorem bpIterReal_dir_hasDerivAt2 {hUnder hStar v : EdgeIdx k → ℝ}
    (hsub : ∀ e : EdgeIdx k,
      h e.1.1 + hUnder e ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 1 e)
    (hpos : ∀ e : EdgeIdx k, 0 ≤ h e.1.1 + hUnder e) (hle : hUnder ≤ hStar)
    (hv : ∀ e : EdgeIdx k, 0 ≤ v e) (s : ℕ) :
    ∃ g' g'' : EdgeIdx k → ℝ → ℝ, ∀ (e : EdgeIdx k) (ρ : ℝ),
      HasDerivAt
        (fun r : ℝ ↦ bpIterReal k β h (fun e' ↦ ((hStar e' + r * v e' : ℝ) : EReal)) s e)
        (g' e ρ) ρ ∧
      HasDerivAt (g' e) (g'' e ρ) ρ ∧
      0 ≤ g' e ρ ∧ (0 ≤ ρ → g'' e ρ ≤ 0) := by
  obtain ⟨g', g'', hder⟩ := bpIterReal_dir_hasDerivAt2_aux k h hβ (hStar := hStar) hv s
  refine ⟨g', g'', fun e ρ ↦ ⟨(hder e ρ).1, (hder e ρ).2.1, (hder e ρ).2.2.1, fun hρ ↦
    (hder e ρ).2.2.2 fun m _ e' ↦ bpIterReal_nonneg_of_subsolution k h hβ hsub hpos
      (fun e'' ↦ (hle e'').trans (le_add_of_nonneg_right (mul_nonneg hρ (hv e'')))) m e'⟩⟩

/-- Directional concavity of $\rho \mapsto z_e(s, \boldsymbol{h}_* + \rho \boldsymbol{v})$ on
$[0, \infty)$ for any nonnegative direction $\boldsymbol{v}$. -/
theorem concaveOn_bpIterReal_dir {hUnder hStar v : EdgeIdx k → ℝ}
    (hsub : ∀ e : EdgeIdx k,
      h e.1.1 + hUnder e ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 1 e)
    (hpos : ∀ e : EdgeIdx k, 0 ≤ h e.1.1 + hUnder e) (hle : hUnder ≤ hStar)
    (hv : ∀ e : EdgeIdx k, 0 ≤ v e) (s : ℕ) (e : EdgeIdx k) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun ρ : ℝ ↦ bpIterReal k β h (fun e' ↦ ((hStar e' + ρ * v e' : ℝ) : EReal)) s e) := by
  obtain ⟨_, _, hder⟩ := bpIterReal_dir_hasDerivAt2 k h hβ hsub hpos hle hv s
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0)
    (fun ρ _ ↦ (hder e ρ).1.continuousAt.continuousWithinAt)
    (fun ρ _ ↦ (hder e ρ).1.hasDerivWithinAt)
    (fun ρ _ ↦ (hder e ρ).2.1.hasDerivWithinAt)
    (fun ρ hρ ↦ (hder e ρ).2.2.2 (by rw [interior_Ici] at hρ; exact le_of_lt hρ))

private lemma bpIterReal_update_hasDerivAt2 (hStar : EdgeIdx k → ℝ) (s : ℕ) (d e : EdgeIdx k) :
    ∃ g' g'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun x : ℝ ↦
          bpIterReal k β h (fun e' ↦ (Function.update hStar d x e' : EReal)) s e) (g' t) t) ∧
      HasDerivAt g' (g'' (hStar d)) (hStar d) ∧ 0 ≤ g' (hStar d) ∧
      ((∀ m < s, ∀ e' : EdgeIdx k,
          0 ≤ bpIterReal k β h (fun e'' ↦ (hStar e'' : EReal)) m e') → g'' (hStar d) ≤ 0) := by
  classical
  let v : EdgeIdx k → ℝ := fun e' ↦ if e' = d then 1 else 0
  obtain ⟨g', g'', hder⟩ := bpIterReal_dir_hasDerivAt2_aux k h hβ (hStar := hStar) (v := v)
    (fun e' ↦ by dsimp only [v]; split_ifs <;> norm_num) s
  have hfun : (fun x : ℝ ↦
      bpIterReal k β h (fun e' ↦ (Function.update hStar d x e' : EReal)) s e) =
      fun x ↦ bpIterReal k β h (fun e' ↦ ((hStar e' + (x - hStar d) * v e' : ℝ) : EReal)) s e :=
    funext fun x ↦ by
      congr 1; ext e'; dsimp only [v]
      by_cases he : e' = d
      · subst he; simp
      · simp [he]
  refine ⟨fun t ↦ g' e (t - hStar d), fun t ↦ g'' e (t - hStar d), fun t ↦ ?_, ?_,
    by simpa only [sub_self] using (hder e 0).2.2.1, fun hnn ↦ by
      simpa only [sub_self] using (hder e 0).2.2.2 (by simpa only [zero_mul, add_zero] using hnn)⟩
  · rw [hfun]
    exact ((hder e (t - hStar d)).1.comp t ((hasDerivAt_id' t).sub_const (hStar d))).congr_deriv
      (mul_one _)
  · have hd0 : HasDerivAt (g' e) (g'' e (hStar d - hStar d)) (hStar d - hStar d) := by
      rw [sub_self]; exact (hder e 0).2.1
    exact (HasDerivAt.comp (h := fun t : ℝ ↦ t - hStar d) (hStar d) hd0
      ((hasDerivAt_id' (hStar d)).sub_const (hStar d))).congr_deriv (mul_one _)

/-- Nonnegativity of the first partial derivative of $z_e(s, \boldsymbol{h}_*)$ with respect to any
coordinate $h_{*d}$ for all finite boundary fields. -/
theorem deriv_bpIterReal_update_nonneg (hStar : EdgeIdx k → ℝ) (s : ℕ) (d e : EdgeIdx k) :
    0 ≤ deriv (fun t : ℝ ↦
      bpIterReal k β h (fun e' ↦ (Function.update hStar d t e' : EReal)) s e) (hStar d) := by
  obtain ⟨_, _, hd1, _, hnn, _⟩ := bpIterReal_update_hasDerivAt2 k h hβ hStar s d e
  rw [(hd1 (hStar d)).deriv]; exact hnn

/-- Nonpositivity of the second partial derivative of $z_e(s, \boldsymbol{h}_*)$ with respect to
any coordinate $h_{*d}$ above a nonnegative-shifted subsolution. -/
theorem secondDeriv_bpIterReal_update_nonpos {hUnder hStar : EdgeIdx k → ℝ}
    (hsub : ∀ e : EdgeIdx k,
      h e.1.1 + hUnder e ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 1 e)
    (hpos : ∀ e : EdgeIdx k, 0 ≤ h e.1.1 + hUnder e) (hle : hUnder ≤ hStar)
    (s : ℕ) (d e : EdgeIdx k) :
    deriv (deriv (fun t : ℝ ↦
      bpIterReal k β h (fun e' ↦ (Function.update hStar d t e' : EReal)) s e)) (hStar d) ≤ 0 := by
  obtain ⟨g', _, hd1, hd2, _, hnp⟩ := bpIterReal_update_hasDerivAt2 k h hβ hStar s d e
  rw [show deriv (fun x : ℝ ↦
        bpIterReal k β h (fun e' ↦ (Function.update hStar d x e' : EReal)) s e) = g' from
      funext fun t ↦ (hd1 t).deriv, hd2.deriv]
  exact hnp fun m _ e' ↦ bpIterReal_nonneg_of_subsolution k h hβ hsub hpos hle m e'

end Concavity

/-! ### 4. Uniqueness via Concavity and High-Temperature Contraction -/

private lemma concaveOn_slope_bound {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) : f R - f 0 ≤ (R / ρ) * (f ρ - f 0) := by
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  have hc := hf.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hR.le)
    (sub_nonneg.mpr ((div_le_one hR).mpr hρR)) (div_nonneg hρ.le hR.le) (sub_add_cancel 1 (ρ / R))
  simp only [smul_eq_mul] at hc
  rw [mul_zero, zero_add, div_mul_cancel₀ _ hR.ne'] at hc
  have hdiff : (ρ / R) * (f R - f 0) ≤ f ρ - f 0 := by linarith
  have hcancel : (R / ρ) * (ρ / R) = 1 := by field_simp [hρ.ne', hR.ne']
  calc f R - f 0 = (R / ρ) * ((ρ / R) * (f R - f 0)) := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (R / ρ) * (f ρ - f 0) := mul_le_mul_of_nonneg_left hdiff (div_nonneg hR.le hρ.le)

private lemma sum_range_sub_shift (u : ℕ → ℝ) (t S : ℕ) :
    ∑ s ∈ Finset.range (t + 1), (u (s + S) - u s) =
      ∑ j ∈ Finset.range S, (u (t + 1 + j) - u j) := by
  have hinner : ∀ s : ℕ, u (s + S) - u s =
      ∑ j ∈ Finset.range S, (u (s + j + 1) - u (s + j)) := fun s ↦ by
    simpa only [add_zero, Nat.add_assoc] using (Finset.sum_range_sub (fun j ↦ u (s + j)) S).symm
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : ∑ s ∈ Finset.range (t + 1), (u (s + 1 + j) - u (s + j)) = u (t + 1 + j) - u j := by
    simpa only [zero_add] using Finset.sum_range_sub (fun s ↦ u (s + j)) (t + 1)
  rw [← heq]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [show s + j + 1 = s + 1 + j by omega]

private lemma mulVec_mono_of_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {u v : ι → ℝ} (hle : ∀ j, u j ≤ v j) (i : ι) :
    (M.mulVec u) i ≤ (M.mulVec v) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hM i j)

private lemma map_pow_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (s : ℕ) :
    (M ^ s).map (Complex.ofReal : ℝ → ℂ) = (M.map (Complex.ofReal : ℝ → ℂ)) ^ s := by
  induction s with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ m ih => rw [pow_succ, pow_succ, ← ih]; ext i j; simp [Matrix.mul_apply]

open scoped Matrix.Norms.Operator in
private lemma tendsto_pow_mulVec_zero_of_spectralRadius_lt_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι ℝ) (v : ι → ℝ)
    (hρ : (spectralRadius ℂ (M.map (Complex.ofReal : ℝ → ℂ))).toReal < 1) (e : ι) :
    Filter.Tendsto (fun s : ℕ ↦ |((M ^ s).mulVec v) e|) Filter.atTop (nhds 0) := by
  let MC : Matrix ι ι ℂ := M.map (Complex.ofReal : ℝ → ℂ)
  have hgel_lt : gelfandRadius MC < 1 := by
    rwa [spectrum.spectralRadius_eq_gelfandRadius MC,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg MC)] at hρ
  let r : ℝ := (gelfandRadius MC + 1) / 2
  have hr_gt : gelfandRadius MC < r := by dsimp only [r]; linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt MC hr_gt
  let vC : ι → ℂ := fun e' ↦ (v e' : ℂ)
  have hle : ∀ s : ℕ, |((M ^ s).mulVec v) e| ≤ (C * ‖vC‖) * r ^ s := fun s ↦ by
    have hcoe : (((M ^ s).mulVec v) e : ℂ) = ((MC ^ s).mulVec vC) e := by
      rw [← map_pow_ofReal]; simp [Matrix.mulVec, dotProduct, vC]
    calc |((M ^ s).mulVec v) e| = ‖(((M ^ s).mulVec v) e : ℂ)‖ := (Complex.norm_real _).symm
      _ = ‖((MC ^ s).mulVec vC) e‖ := by rw [hcoe]
      _ ≤ ‖(MC ^ s).mulVec vC‖ := norm_le_pi_norm _ e
      _ ≤ ‖MC ^ s‖ * ‖vC‖ := Matrix.linfty_opNorm_mulVec (MC ^ s) vC
      _ ≤ (C * r ^ s) * ‖vC‖ := mul_le_mul_of_nonneg_right (hC s) (norm_nonneg _)
      _ = (C * ‖vC‖) * r ^ s := by ring
  refine squeeze_zero (fun _ ↦ abs_nonneg _) hle ?_
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (le_trans (gelfandRadius_nonneg MC) hr_gt.le) (by dsimp only [r]; linarith)).const_mul _

section Uniqueness

variable {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) {β : Matrix (Fin n) (Fin n) ℝ} (h : Fin n → ℝ)
  (hβ : ∀ a b, 0 ≤ β a b)
include hβ

private lemma bpLimit_eq_of_le_shift {hStar₁ hStar₂ : EdgeIdx k → EReal} (hle : hStar₁ ≤ hStar₂)
    (ht₁ : Filter.Tendsto (fun s ↦ bpIterReal k β h hStar₁ s) Filter.atTop
      (nhds (bpLimit k β h hStar₁)))
    (ht₂ : Filter.Tendsto (fun s ↦ bpIterReal k β h hStar₂ s) Filter.atTop
      (nhds (bpLimit k β h hStar₂)))
    (hshift : (∀ s, bpIterReal k β h hStar₂ s ≤ bpIterReal k β h hStar₁ (s + 1)) ∨
      (∀ s, bpIterReal k β h hStar₂ (s + 1) ≤ bpIterReal k β h hStar₁ s)) :
    bpLimit k β h hStar₁ = bpLimit k β h hStar₂ := by
  refine le_antisymm (bpLimit_mono k h hβ hle ht₁ ht₂) fun e ↦ ?_
  rcases hshift with hsh | hsh
  · exact le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp ht₂ e)
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_pi_nhds.mp ht₁ e))
      (Filter.Eventually.of_forall fun s ↦ hsh s e)
  · exact le_of_tendsto_of_tendsto
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_pi_nhds.mp ht₂ e))
      (tendsto_pi_nhds.mp ht₁ e) (Filter.Eventually.of_forall fun s ↦ hsh s e)

private lemma bpLimit_eq_of_concave_ray {hUnder' v : EdgeIdx k → ℝ} {ρ R : ℝ} {S : ℕ}
    (hv_nn : ∀ e, 0 ≤ v e) (hρ_pos : 0 < ρ) (hρ_le_R : ρ ≤ R)
    (hpos' : ∀ e, 0 ≤ h e.1.1 + hUnder' e)
    (hsub' : ∀ e, h e.1.1 + hUnder' e ≤ bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) 1 e)
    (hsupR : ∀ e, bpIterReal k β h (fun e' ↦ ((hUnder' e' + R * v e' : ℝ) : EReal)) 1 e ≤
      h e.1.1 + (hUnder' e + R * v e))
    (hTilde_le_S : ∀ s, bpIterReal k β h (fun e' ↦ ((hUnder' e' + ρ * v e' : ℝ) : EReal)) s ≤
      bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) (s + S)) :
    bpLimit k β h (fun e' ↦ (hUnder' e' : EReal)) =
      bpLimit k β h (fun e' ↦ ((hUnder' e' + R * v e' : ℝ) : EReal)) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hρ_pos hρ_le_R
  have hsubE' : ∀ e, (h e.1.1 : EReal) + (hUnder' e : EReal) ≤
      bpIter k β h (fun e' ↦ (hUnder' e' : EReal)) 1 e :=
    fun e ↦ (subsolution_coe_iff k β h hUnder' e).1.mpr (hsub' e)
  have hsupE : ∀ e, bpIter k β h (fun e' ↦ ((hUnder' e' + R * v e' : ℝ) : EReal)) 1 e ≤
      (h e.1.1 : EReal) + ((hUnder' e + R * v e : ℝ) : EReal) := fun e ↦ by
    rw [bpIter_succ_eq_coe_bpIterReal k β h _ 0, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hsupR e
  ext e
  let u : ℕ → ℝ := fun s ↦ bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) s e
  let w : ℕ → ℝ := fun s ↦ bpIterReal k β h (fun e' ↦ ((hUnder' e' + R * v e' : ℝ) : EReal)) s e
  have hu_mono : Monotone u := fun _ _ hle ↦
    monotone_bpIterReal_coe_of_subsolution k h hβ hsub' hle e
  have hw_anti : Antitone w := fun _ _ hle ↦
    antitone_bpIterReal_coe_of_supersolution k h hβ hsupR hle e
  let Mtop : ℝ := bpIterReal k β h (fun _ ↦ ⊤) 1 e
  let C : ℝ := (R / ρ) * ((S : ℝ) * (Mtop - u 0))
  have hbound : ∀ t : ℕ, w t - u t ≤ C / ((t + 1 : ℕ) : ℝ) := fun t ↦ by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos t)), mul_comm]
    have hstep : ∀ s ∈ Finset.range (t + 1), w t - u t ≤ (R / ρ) * (u (s + S) - u s) := by
      intro s hs
      have hst : s ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      have hslope := concaveOn_slope_bound
        (concaveOn_bpIterReal_dir k h hβ hsub' hpos' le_rfl hv_nn s e) hρ_pos hρ_le_R
      rw [show bpIterReal k β h (fun e' ↦ ((hUnder' e' + 0 * v e' : ℝ) : EReal)) s e = u s by
        simp only [zero_mul, add_zero]; rfl] at hslope
      exact (sub_le_sub (hw_anti hst) (hu_mono hst)).trans <| hslope.trans <|
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hTilde_le_S s e) _)
          (div_nonneg hR_pos.le hρ_pos.le)
    have htele : ∑ s ∈ Finset.range (t + 1), (u (s + S) - u s) ≤ (S : ℝ) * (Mtop - u 0) := by
      rw [sum_range_sub_shift]
      calc ∑ j ∈ Finset.range S, (u (t + 1 + j) - u j)
          ≤ ∑ _ ∈ Finset.range S, (Mtop - u 0) := Finset.sum_le_sum fun j _ ↦ by
            have hub : u (t + 1 + j) ≤ Mtop := by
              dsimp only [u, Mtop]; rw [bpIterReal_top_one]
              exact (bpIterReal_bounds k h hβ _ (by omega) e).2
            exact sub_le_sub hub (hu_mono (Nat.zero_le j))
        _ = (S : ℝ) * (Mtop - u 0) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ((t + 1 : ℕ) : ℝ) * (w t - u t)
        = ∑ _ ∈ Finset.range (t + 1), (w t - u t) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.range (t + 1), (R / ρ) * (u (s + S) - u s) := Finset.sum_le_sum hstep
      _ = (R / ρ) * ∑ s ∈ Finset.range (t + 1), (u (s + S) - u s) := (Finset.mul_sum _ _ _).symm
      _ ≤ C := mul_le_mul_of_nonneg_left htele (div_nonneg hR_pos.le hρ_pos.le)
  have ht_diff := (tendsto_pi_nhds.mp (tendsto_bpIterReal_of_supersolution k h hβ hsupE) e).sub
    (tendsto_pi_nhds.mp (tendsto_bpIterReal_of_subsolution k h hβ hsubE') e)
  have ht_zero : Filter.Tendsto (fun t : ℕ ↦ C / ((t + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hge0 := ge_of_tendsto' ht_diff fun t ↦ sub_nonneg.mpr <|
    monotone_bpIterReal_coe k h hβ t
      (fun e' ↦ le_add_of_nonneg_right (mul_nonneg hR_pos.le (hv_nn e'))) e
  have hle0 := le_of_tendsto_of_tendsto' ht_diff ht_zero hbound
  linarith

private lemma bpLimit_eq_top_of_normalized_strict_inc {hUnder' : EdgeIdx k → ℝ}
    (hdeg1 : ∀ e : EdgeIdx k, classDeg k e.1.1 = 1 → hUnder' e = 0)
    (hpos' : ∀ e, 0 ≤ h e.1.1 + hUnder' e)
    (hsub' : ∀ e, h e.1.1 + hUnder' e ≤ bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) 1 e)
    {S : ℕ} (hS_pos : 1 ≤ S)
    (hstrict : ∀ e : EdgeIdx k, 2 ≤ classDeg k e.1.1 →
      bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) 0 e <
        bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) S e) :
    bpLimit k β h (fun e' ↦ (hUnder' e' : EReal)) = bpLimit k β h (fun _ ↦ ⊤) := by
  classical
  let v : EdgeIdx k → ℝ := fun e ↦ if 2 ≤ classDeg k e.1.1 then 1 else 0
  have hv_nn : ∀ e, 0 ≤ v e := fun e ↦ by dsimp only [v]; split_ifs <;> norm_num
  have hdeg_pos : ∀ e : EdgeIdx k, 1 ≤ classDeg k e.1.1 := fun e ↦ by
    rw [classDeg_def]
    exact (Nat.pos_of_ne_zero e.2).trans_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e.1.2))
  let B : EdgeIdx k → ℝ := fun e ↦ bpIterReal k β h (fun _ ↦ ⊤) 1 e - h e.1.1
  let R : ℝ := 1 + ∑ e : EdgeIdx k, (|B e| + |hUnder' e|)
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ e : EdgeIdx k, (|B e| + |hUnder' e|) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  let hOver : EdgeIdx k → ℝ := fun e ↦ hUnder' e + R * v e
  have htop_le_hOver : ∀ e, bpIterReal k β h (fun _ ↦ ⊤) 1 e ≤ h e.1.1 + hOver e := fun e ↦ by
    by_cases h2 : 2 ≤ classDeg k e.1.1
    · have hterm := Finset.single_le_sum (f := fun e' ↦ |B e'| + |hUnder' e'|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ e)
      dsimp only [hOver, v, B] at hterm ⊢; rw [ite_eq_left h2, mul_one]
      linarith [le_abs_self (bpIterReal k β h (fun _ ↦ ⊤) 1 e - h e.1.1), neg_abs_le (hUnder' e)]
    · have hd : classDeg k e.1.1 = 1 := by have := hdeg_pos e; omega
      dsimp only [hOver, v]
      rw [hdeg1 e hd, ite_eq_right h2, mul_zero, add_zero, add_zero,
        bpIterReal_succ_of_classDeg_eq_one k β h _ 0 hd]
  have hsupR : ∀ e, bpIterReal k β h (fun e' ↦ (hOver e' : EReal)) 1 e ≤ h e.1.1 + hOver e :=
    fun e ↦ (monotone_bpIterReal_hStar k h hβ le_rfl (fun _ ↦ le_top) e).trans (htop_le_hOver e)
  have hsupE : ∀ e, bpIter k β h (fun e' ↦ (hOver e' : EReal)) 1 e ≤
      (h e.1.1 : EReal) + (hOver e : EReal) := fun e ↦ by
    rw [bpIter_succ_eq_coe_bpIterReal k β h _ 0, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hsupR e
  have hlim_O_eq_top := bpLimit_eq_of_le_shift k h hβ (fun _ ↦ le_top)
    (tendsto_bpIterReal_of_supersolution k h hβ hsupE) (tendsto_bpIterReal_top k h hβ) <|
    Or.inr fun s ↦ by
      induction s with
      | zero => intro e; rw [bpIterReal_coe_zero]; exact htop_le_hOver e
      | succ m ih => rw [bpIterReal_succ_succ, bpIterReal_coe_succ]; exact mono_bpStep k h hβ ih
  rw [← hlim_O_eq_top]
  let E2 : Finset (EdgeIdx k) := Finset.univ.filter fun e ↦ 2 ≤ classDeg k e.1.1
  by_cases hE2 : E2.Nonempty
  · let δ : EdgeIdx k → ℝ := fun e ↦ bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) S e -
      bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) 0 e
    let ρ : ℝ := min (R / 2) (E2.inf' hE2 δ)
    have hρ_pos : 0 < ρ := lt_min (half_pos hR_pos)
      ((Finset.lt_inf'_iff hE2).mpr fun e he ↦ sub_pos.mpr (hstrict e (Finset.mem_filter.mp he).2))
    have hTilde_le_S : ∀ s, bpIterReal k β h (fun e' ↦ ((hUnder' e' + ρ * v e' : ℝ) : EReal)) s ≤
        bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) (s + S) := fun s ↦ by
      induction s with
      | zero =>
        intro e; rw [bpIterReal_coe_zero, zero_add]
        by_cases h2 : 2 ≤ classDeg k e.1.1
        · have hρ_le_δ : ρ ≤ δ e := (min_le_right _ _).trans
            (Finset.inf'_le δ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2⟩))
          dsimp only [δ, v] at hρ_le_δ ⊢; rw [ite_eq_left h2, mul_one]
          rw [bpIterReal_coe_zero] at hρ_le_δ; linarith
        · have hd : classDeg k e.1.1 = 1 := by have := hdeg_pos e; omega
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hS_pos
          dsimp only [v]
          rw [hdeg1 e hd, ite_eq_right h2, mul_zero, add_zero, add_zero, hm,
            bpIterReal_succ_of_classDeg_eq_one k β h _ m hd]
      | succ m ih =>
        rw [bpIterReal_coe_succ, Nat.succ_add, bpIterReal_coe_succ]; exact mono_bpStep k h hβ ih
    exact bpLimit_eq_of_concave_ray k h hβ hv_nn hρ_pos ((min_le_left _ _).trans (by linarith))
      hpos' hsub' hsupR hTilde_le_S
  · rw [show hOver = hUnder' by
      ext e; dsimp only [hOver, v]
      rw [ite_eq_right fun h2 ↦ hE2 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2⟩⟩,
        mul_zero, add_zero]]

/-- Generalized concavity uniqueness theorem: if $\underline{\boldsymbol{h}}$ is a
nonnegative-shifted subsolution that strictly increases at some finite step on every edge with
$k_a \ge 2$, then $\bar{\boldsymbol{z}}(\underline{\boldsymbol{h}}) =
\bar{\boldsymbol{z}}(+\boldsymbol{\infty})$, giving a unique fixed point above
$\boldsymbol{h} + \underline{\boldsymbol{h}}$ and global convergence from every
$\boldsymbol{h}_* \ge \underline{\boldsymbol{h}}$. -/
theorem bp_unique_of_eventually_strict_inc {hUnder : EdgeIdx k → ℝ}
    (hpos : ∀ e : EdgeIdx k, 0 ≤ h e.1.1 + hUnder e)
    (hsub : ∀ e : EdgeIdx k,
      h e.1.1 + hUnder e ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 1 e)
    (hinc : ∀ e : EdgeIdx k, 2 ≤ classDeg k e.1.1 →
      ∃ sStar : ℕ, 1 ≤ sStar ∧
        bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) (sStar - 1) e <
          bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) sStar e) :
    (∃! z : EdgeIdx k → ℝ, (∀ e, h e.1.1 + hUnder e ≤ z e) ∧ IsBPFixedPoint k β h z) ∧
    (∀ hStar : EdgeIdx k → EReal, (∀ e, (hUnder e : EReal) ≤ hStar e) →
      Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop
        (nhds (bpLimit k β h (fun e' ↦ (hUnder e' : EReal))))) := by
  classical
  have hsubE : ∀ e, (h e.1.1 : EReal) + (hUnder e : EReal) ≤
      bpIter k β h (fun e' ↦ (hUnder e' : EReal)) 1 e :=
    fun e ↦ (subsolution_coe_iff k β h hUnder e).1.mpr (hsub e)
  let hUnder' : EdgeIdx k → ℝ := fun e ↦ if classDeg k e.1.1 = 1 then 0 else hUnder e
  have hle_hUnder' : hUnder ≤ hUnder' := fun e ↦ by
    dsimp only [hUnder']; split_ifs with hd
    · have h1 := hsub e; rw [bpIterReal_succ_of_classDeg_eq_one k β h _ 0 hd] at h1; linarith
    · exact le_rfl
  have hsub' : ∀ e, h e.1.1 + hUnder' e ≤ bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) 1 e :=
    fun e ↦ by
      dsimp only [hUnder']
      by_cases hd : classDeg k e.1.1 = 1
      · rw [ite_eq_left hd, add_zero, bpIterReal_succ_of_classDeg_eq_one k β h _ 0 hd]
      · rw [ite_eq_right hd]
        exact (hsub e).trans (monotone_bpIterReal_coe k h hβ 1 hle_hUnder' e)
  have hsubE' : ∀ e, (h e.1.1 : EReal) + (hUnder' e : EReal) ≤
      bpIter k β h (fun e' ↦ (hUnder' e' : EReal)) 1 e :=
    fun e ↦ (subsolution_coe_iff k β h hUnder' e).1.mpr (hsub' e)
  have hlim_U_eq := bpLimit_eq_of_le_shift k h hβ
    (fun e ↦ EReal.coe_le_coe_iff.mpr (hle_hUnder' e))
    (tendsto_bpIterReal_of_subsolution k h hβ hsubE)
    (tendsto_bpIterReal_of_subsolution k h hβ hsubE') <| Or.inl fun s ↦ by
      induction s with
      | zero =>
        intro e; rw [bpIterReal_coe_zero]; dsimp only [hUnder']
        by_cases hd : classDeg k e.1.1 = 1
        · rw [ite_eq_left hd, add_zero, bpIterReal_succ_of_classDeg_eq_one k β h _ 0 hd]
        · rw [ite_eq_right hd]; exact hsub e
      | succ m ih => rw [bpIterReal_coe_succ, bpIterReal_coe_succ]; exact mono_bpStep k h hβ ih
  let sChoice : EdgeIdx k → ℕ := fun e ↦
    if h2 : 2 ≤ classDeg k e.1.1 then (hinc e h2).choose else 0
  let S : ℕ := max 1 (Finset.univ.sup sChoice)
  have hstrict : ∀ e : EdgeIdx k, 2 ≤ classDeg k e.1.1 →
      bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) 0 e <
        bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) S e := fun e h2 ↦ by
    obtain ⟨_, hlt⟩ := (hinc e h2).choose_spec
    have hs_le : (hinc e h2).choose ≤ S := le_trans (by
      rw [show (hinc e h2).choose = sChoice e by dsimp only [sChoice]; rw [dite_eq_left h2]]
      exact Finset.le_sup (Finset.mem_univ e)) (le_max_right _ _)
    have hmonoU := monotone_bpIterReal_coe_of_subsolution k h hβ hsub
    calc bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) 0 e
        = bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 0 e := by
          rw [bpIterReal_coe_zero, bpIterReal_coe_zero]; dsimp only [hUnder']
          rw [ite_eq_right (by omega : classDeg k e.1.1 ≠ 1)]
      _ ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) ((hinc e h2).choose - 1) e :=
          hmonoU (Nat.zero_le _) e
      _ < bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) (hinc e h2).choose e := hlt
      _ ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) S e := hmonoU hs_le e
      _ ≤ bpIterReal k β h (fun e' ↦ (hUnder' e' : EReal)) S e :=
          monotone_bpIterReal_coe k h hβ S hle_hUnder' e
  have hlim_eq_top := hlim_U_eq.trans <| bpLimit_eq_top_of_normalized_strict_inc k h hβ
    (fun e hd ↦ by dsimp only [hUnder']; rw [ite_eq_left hd])
    (fun e ↦ by linarith [hpos e, hle_hUnder' e]) hsub' (le_max_left _ _) hstrict
  have hconv_all : ∀ hStar : EdgeIdx k → EReal, (∀ e, (hUnder e : EReal) ≤ hStar e) →
      Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop
        (nhds (bpLimit k β h (fun e' ↦ (hUnder e' : EReal)))) :=
    fun hStar hle ↦ tendsto_bpIterReal_of_bpLimit_eq k h hβ hsubE (supersolution_top k β h)
      hle (fun _ ↦ le_top) hlim_eq_top
  refine ⟨⟨bpLimit k β h (fun e' ↦ (hUnder e' : EReal)),
      ⟨fun e ↦ by
        have hle := le_bpLimit_of_subsolution k h hβ hsubE e
        rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at hle,
      isBPFixedPoint_bpLimit_of_subsolution k h hβ hsubE⟩, ?_⟩, hconv_all⟩
  rintro z ⟨hz_le, hz_fp⟩
  have ht1 := hconv_all (fun e ↦ ((z e - h e.1.1 : ℝ) : EReal))
    fun e ↦ EReal.coe_le_coe_iff.mpr (by linarith [hz_le e])
  exact tendsto_nhds_unique
    (by simpa only [bpIterReal_fixedPoint k β h hz_fp] using tendsto_const_nhds) ht1

/-- Concavity uniqueness theorem: if $\underline{\boldsymbol{h}}$ is a nonnegative-shifted
subsolution with strict one-step increase on every edge having $k_a \ge 2$, then there is a unique
fixed point above $\boldsymbol{h} + \underline{\boldsymbol{h}}$, reached from every
$\boldsymbol{h}_* \ge \underline{\boldsymbol{h}}$. -/
theorem bp_unique_of_strict_subsolution {hUnder : EdgeIdx k → ℝ}
    (hpos : ∀ e : EdgeIdx k, 0 ≤ h e.1.1 + hUnder e)
    (hsub : ∀ e : EdgeIdx k,
      h e.1.1 + hUnder e ≤ bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 1 e)
    (hstrict : ∀ e : EdgeIdx k, 2 ≤ classDeg k e.1.1 →
      h e.1.1 + hUnder e < bpIterReal k β h (fun e' ↦ (hUnder e' : EReal)) 1 e) :
    (∃! z : EdgeIdx k → ℝ, (∀ e, h e.1.1 + hUnder e ≤ z e) ∧ IsBPFixedPoint k β h z) ∧
    (∀ hStar : EdgeIdx k → EReal, (∀ e, (hUnder e : EReal) ≤ hStar e) →
      Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop
        (nhds (bpLimit k β h (fun e' ↦ (hUnder e' : EReal))))) :=
  bp_unique_of_eventually_strict_inc k h hβ hpos hsub fun e h2 ↦
    ⟨1, le_rfl, by rw [Nat.sub_self, bpIterReal_coe_zero]; exact hstrict e h2⟩

/-- One-step linearization bound comparing the $+\infty$ and $-\infty$ iterates via the weighted
non-backtracking matrix $\boldsymbol{M}$. -/
theorem bpIterReal_top_sub_bot_le_mulVec (s : ℕ) (e : EdgeIdx k) :
    bpIterReal k β h (fun _ ↦ ⊤) (s + 2) e - bpIterReal k β h (fun _ ↦ ⊥) (s + 2) e ≤
      ((nonBacktrackingMatrix k β).mulVec fun e' ↦
        bpIterReal k β h (fun _ ↦ ⊤) (s + 1) e' - bpIterReal k β h (fun _ ↦ ⊥) (s + 1) e') e := by
  rw [bpIterReal_succ_succ, bpIterReal_succ_succ, bpStep_def, bpStep_def,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, nonBacktrackingMatrix_mulVec]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  by_cases hc : k c e.1.1 ≠ 0
  · rw [dite_eq_left hc, dite_eq_left hc, dite_eq_left hc, ← mul_sub]
    have hle := monotone_bpIterReal_hStar k h hβ (Nat.succ_pos s)
      (fun _ ↦ (bot_le : (⊥ : EReal) ≤ ⊤)) ⟨(c, e.1.1), hc⟩
    have hlin := mul_le_mul_of_nonneg_left (cavityF_sub_le_tanh_mul (hβ e.1.1 c) hle)
      (Nat.cast_nonneg (k e.1.1 c - if e.1.2 = c then 1 else 0))
    linarith
  · rw [dite_eq_right hc, dite_eq_right hc, dite_eq_right hc, sub_self]

/-- Iterated matrix bound comparing the $+\infty$ and $-\infty$ iterates via powers of
$\boldsymbol{M}$. -/
theorem bpIterReal_top_sub_bot_le_pow_mulVec (s : ℕ) (e : EdgeIdx k) :
    bpIterReal k β h (fun _ ↦ ⊤) (s + 1) e - bpIterReal k β h (fun _ ↦ ⊥) (s + 1) e ≤
      (((nonBacktrackingMatrix k β) ^ s).mulVec fun e' ↦
        bpIterReal k β h (fun _ ↦ ⊤) 1 e' - bpIterReal k β h (fun _ ↦ ⊥) 1 e') e := by
  induction s generalizing e with
  | zero => simp
  | succ m ih =>
    calc bpIterReal k β h (fun _ ↦ ⊤) (m + 2) e - bpIterReal k β h (fun _ ↦ ⊥) (m + 2) e
        ≤ ((nonBacktrackingMatrix k β).mulVec fun e' ↦
            bpIterReal k β h (fun _ ↦ ⊤) (m + 1) e' -
              bpIterReal k β h (fun _ ↦ ⊥) (m + 1) e') e :=
          bpIterReal_top_sub_bot_le_mulVec k h hβ m e
      _ ≤ ((nonBacktrackingMatrix k β).mulVec (((nonBacktrackingMatrix k β) ^ m).mulVec fun e' ↦
            bpIterReal k β h (fun _ ↦ ⊤) 1 e' - bpIterReal k β h (fun _ ↦ ⊥) 1 e')) e :=
          mulVec_mono_of_nonneg (nonBacktrackingMatrix_nonneg k hβ) ih e
      _ = (((nonBacktrackingMatrix k β) ^ (m + 1)).mulVec fun e' ↦
            bpIterReal k β h (fun _ ↦ ⊤) 1 e' - bpIterReal k β h (fun _ ↦ ⊥) 1 e') e := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']

/-- High-temperature uniqueness: when $\rho(\boldsymbol{M}) < 1$, the $-\infty$ and $+\infty$
limits coincide, there is a unique fixed point of `bpStep k β h`, and every boundary field
$\boldsymbol{h}_* \in [-\infty, +\infty]^{\mathcal{E}}$ converges to it. -/
theorem bp_unique_of_spectralRadius_lt_one (hρ : nonBacktrackingSpectralRadius k β < 1) :
    bpLimit k β h (fun _ ↦ ⊥) = bpLimit k β h (fun _ ↦ ⊤) ∧
    (∃! z : EdgeIdx k → ℝ, IsBPFixedPoint k β h z) ∧
    (∀ hStar : EdgeIdx k → EReal,
      Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop
        (nhds (bpLimit k β h (fun _ ↦ ⊥)))) := by
  have hρ' : (spectralRadius ℂ
      ((nonBacktrackingMatrix k β).map (Complex.ofReal : ℝ → ℂ))).toReal < 1 := by
    rwa [← nonBacktrackingSpectralRadius_def]
  let e0 : EdgeIdx k → ℝ := fun e' ↦
    bpIterReal k β h (fun _ ↦ ⊤) 1 e' - bpIterReal k β h (fun _ ↦ ⊥) 1 e'
  have hlim_eq : bpLimit k β h (fun _ ↦ ⊥) = bpLimit k β h (fun _ ↦ ⊤) := by
    ext e
    have ht_diff := ((Filter.tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pi_nhds.mp (tendsto_bpIterReal_top k h hβ) e)).sub
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pi_nhds.mp (tendsto_bpIterReal_bot k h hβ) e))
    have hge0 := ge_of_tendsto' ht_diff fun s ↦ sub_nonneg.mpr
      (monotone_bpIterReal_hStar k h hβ (Nat.succ_pos s) (fun _ ↦ bot_le) e)
    have hle0 := le_of_tendsto_of_tendsto' ht_diff
      (tendsto_pow_mulVec_zero_of_spectralRadius_lt_one (nonBacktrackingMatrix k β) e0 hρ' e)
      fun s ↦ (bpIterReal_top_sub_bot_le_pow_mulVec k h hβ s e).trans (le_abs_self _)
    linarith
  have hconv : ∀ hStar : EdgeIdx k → EReal, Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s)
      Filter.atTop (nhds (bpLimit k β h (fun _ ↦ ⊥))) :=
    fun hStar ↦ tendsto_bpIterReal_of_bpLimit_eq k h hβ (subsolution_bot k β h)
      (supersolution_top k β h) (fun _ ↦ bot_le) (fun _ ↦ le_top) hlim_eq
  refine ⟨hlim_eq, ⟨bpLimit k β h (fun _ ↦ ⊥), isBPFixedPoint_bpLimit_bot k h hβ, ?_⟩, hconv⟩
  intro z hz
  exact tendsto_nhds_unique
    (by simpa only [bpIterReal_fixedPoint k β h hz] using tendsto_const_nhds)
    (hconv (fun e ↦ ((z e - h e.1.1 : ℝ) : EReal)))

end Uniqueness

/-! ### 5. Strictly Positive External Fields -/

section StrictlyPositiveFields

variable {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) {β : Matrix (Fin n) (Fin n) ℝ} (h : Fin n → ℝ)

/-- Every componentwise nonnegative fixed point of `bpStep` satisfies $h_a \le z_a^{(b)}$ for
nonnegative couplings. -/
theorem le_of_isBPFixedPoint_nonneg (hβ : ∀ a b, 0 ≤ β a b) {z : EdgeIdx k → ℝ}
    (hz_nn : ∀ e : EdgeIdx k, 0 ≤ z e) (hz : IsBPFixedPoint k β h z) (e : EdgeIdx k) :
    h e.1.1 ≤ z e := by
  rw [← (isBPFixedPoint_iff k β h).mp hz e, bpStep_def]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun c _ ↦ ?_)
  by_cases hc : k c e.1.1 ≠ 0
  · rw [dite_eq_left hc]
    exact mul_nonneg (Nat.cast_nonneg _) (cavityF_nonneg (hβ e.1.1 c) (hz_nn _))
  · rw [dite_eq_right hc]

private lemma exists_pos_sub_of_two_le_classDeg {e : EdgeIdx k} (h2 : 2 ≤ classDeg k e.1.1) :
    ∃ c : Fin n, 0 < k e.1.1 c - (if e.1.2 = c then 1 else 0) := by
  by_contra hnone; push Not at hnone
  have hsum : classDeg k e.1.1 ≤ 1 := by
    rw [classDeg_def]
    calc ∑ c : Fin n, k e.1.1 c
        ≤ ∑ c : Fin n, (if e.1.2 = c then 1 else 0) := Finset.sum_le_sum fun c _ ↦
          Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero (hnone c))
      _ = 1 := by simp
  omega

/-- Under symmetric support of $\mathbf{k}$, ferromagnetic couplings, and strictly positive
external fields $h_a > 0$, there exists a unique nonnegative fixed point of `bpStep k β h`,
namely `bpLimit k β h 0`, whose components satisfy $h_a \le \bar{z}_a^{(b)}$ and which is reached
from every boundary field $\boldsymbol{h}_* \in [0, +\infty]^{\mathcal{E}}$. -/
theorem bp_unique_nonneg_of_pos_fields (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    (hβ : IsFerromagneticCoupling k β) {h : Fin n → ℝ} (hh : ∀ a : Fin n, 0 < h a) :
    (∃! z : EdgeIdx k → ℝ, (∀ e, 0 ≤ z e) ∧ IsBPFixedPoint k β h z) ∧
    IsBPFixedPoint k β h (bpLimit k β h 0) ∧
    (∀ e : EdgeIdx k, h e.1.1 ≤ bpLimit k β h 0 e) ∧
    (∀ hStar : EdgeIdx k → EReal, (∀ e, 0 ≤ hStar e) →
      Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop
        (nhds (bpLimit k β h 0))) := by
  have hsubR : ∀ e, h e.1.1 + (0 : EdgeIdx k → ℝ) e ≤
      bpIterReal k β h (fun e' ↦ ((0 : EdgeIdx k → ℝ) e' : EReal)) 1 e := fun e ↦
    (subsolution_coe_iff k β h 0 e).1.mp <| by
      rw [← zero_eq_coe_zero k]; exact subsolution_zero_of_nonneg k hβ.nonneg (fun a ↦ (hh a).le) e
  have hstrict : ∀ e : EdgeIdx k, 2 ≤ classDeg k e.1.1 →
      h e.1.1 + (0 : EdgeIdx k → ℝ) e <
        bpIterReal k β h (fun e' ↦ ((0 : EdgeIdx k → ℝ) e' : EReal)) 1 e := by
    intro e h2
    rw [Pi.zero_apply, add_zero, bpIterReal_coe_succ, bpStep_def]
    simp_rw [bpIterReal_coe_zero, Pi.zero_apply, add_zero]
    refine lt_add_of_pos_right _ ?_
    obtain ⟨c, hc_pos⟩ := exists_pos_sub_of_two_le_classDeg k h2
    have hke : k e.1.1 c ≠ 0 := fun h0 ↦ by simp [h0] at hc_pos
    have hkc : k c e.1.1 ≠ 0 := (hsym e.1.1 c).mp hke
    let term : Fin n → ℝ := fun c' ↦ if hc : k c' e.1.1 ≠ 0 then
      ((k e.1.1 c' - if e.1.2 = c' then 1 else 0 : ℕ) : ℝ) * cavityF (β e.1.1 c') (h c') else 0
    have hterm_pos : 0 < term c := by
      dsimp only [term]; rw [dite_eq_left hkc]
      exact mul_pos (Nat.cast_pos.mpr hc_pos) (cavityF_pos (hβ.pos_of_ne_zero hke) (hh c))
    refine lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := term) (fun c' _ ↦ ?_)
      (Finset.mem_univ c))
    dsimp only [term]
    by_cases hc' : k c' e.1.1 ≠ 0
    · rw [dite_eq_left hc']
      exact mul_nonneg (Nat.cast_nonneg _) (cavityF_nonneg (hβ.nonneg _ _) (hh c').le)
    · rw [dite_eq_right hc']
  have ⟨huniq_ge, hconv⟩ := bp_unique_of_strict_subsolution k h hβ.nonneg
    (fun e ↦ by simp only [Pi.zero_apply, add_zero]; exact (hh e.1.1).le) hsubR hstrict
  rw [← zero_eq_coe_zero k] at hconv
  have hex := bp_existence_zero_top_of_nonneg k hβ.nonneg fun a ↦ (hh a).le
  refine ⟨⟨bpLimit k β h 0, ⟨fun e ↦ (hh e.1.1).le.trans (hex.2.2.2.1 e), hex.2.2.1⟩, ?_⟩,
    hex.2.2.1, hex.2.2.2.1, fun hStar hnn ↦ hconv hStar fun e ↦ by simpa using hnn e⟩
  rintro z ⟨hz_nn, hz_fp⟩
  exact huniq_ge.unique
    ⟨fun e ↦ by simpa only [Pi.zero_apply, add_zero] using
      le_of_isBPFixedPoint_nonneg k h hβ.nonneg hz_nn hz_fp e, hz_fp⟩
    ⟨fun e ↦ by simpa only [Pi.zero_apply, add_zero] using hex.2.2.2.1 e, hex.2.2.1⟩

end StrictlyPositiveFields

end Papers.arxiv_2403_14307
