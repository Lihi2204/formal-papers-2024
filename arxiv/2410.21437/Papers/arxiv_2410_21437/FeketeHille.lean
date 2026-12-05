module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Revisiting Fekete's
   Lemma, Subadditive and Periodic Sequences", arXiv:2410.21437,
   https://arxiv.org/abs/2410.21437. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_21437/README.md.
-/

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Real

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Piecewise-Affine Interpolation, Hille's Theorem, and Fekete's Lemma

This module formalizes the bridge between sequential and functional subadditivity on $[1, \infty)$,
connecting positive-index subadditive sequences to continuous, almost everywhere differentiable
subadditive functions via piecewise-affine interpolation, and deducing Fekete's subadditive lemma
from Hille's subadditive theorem.

## Main declarations

* `Papers.arxiv_2410_21437.SubadditiveOnIci`: subadditivity $f(x + y) \le f(x) + f(y)$ for all
  $x, y \in [1, \infty)$, with unfolding lemmas `subadditiveOnIci_def` and `subadditiveOnIci_iff`,
  and natural-multiple bound `SubadditiveOnIci.natCast_mul_le`.
* `Papers.arxiv_2410_21437.seqInterp`: piecewise-affine interpolation of $u : \mathbb{N} \to
  \mathbb{R}$ matching $u(n)$ at all $n \ge 1$ and extended linearly from $0$ at $0$ to $u(1)$ at
  $1$, with `seqInterp_def`, `seqInterp_natCast`, `seqInterp_of_le_one`, and
  `seqInterp_of_mem_Icc`.
* `Papers.arxiv_2410_21437.continuous_seqInterp`,
  `Papers.arxiv_2410_21437.continuousOn_seqInterp_Ici`,
  `Papers.arxiv_2410_21437.differentiableAt_seqInterp_of_not_int`,
  `Papers.arxiv_2410_21437.ae_differentiableAt_seqInterp_Ici`,
  `Papers.arxiv_2410_21437.subadditiveOnIci_seqInterp`, and
  `Papers.arxiv_2410_21437.posSubadditive_of_subadditiveOnIci`: continuity, almost everywhere
  differentiability on $[1, \infty)$, and bidirectional preservation of subadditivity between
  sequences and interpolating functions.
* `Papers.arxiv_2410_21437.iInf_seqInterp_div_ereal`,
  `Papers.arxiv_2410_21437.bddBelow_seqInterp_div_iff`, and
  `Papers.arxiv_2410_21437.sInf_seqInterp_div_eq`: equality of infima and lower-boundedness
  equivalence for $x \mapsto \mathrm{seqInterp}\ u\ x / x$ on $[1, \infty)$ and
  $n \mapsto u(n) / n$ on $\mathbb{N} \cap [1, \infty)$.
* `Papers.arxiv_2410_21437.hille_tendsto_ereal_of_bddAbove`,
  `Papers.arxiv_2410_21437.hille_tendsto_ereal_of_continuousOn`,
  `Papers.arxiv_2410_21437.hille_tendsto_of_bddAbove`, and
  `Papers.arxiv_2410_21437.hille_tendsto_of_continuousOn`: Hille's subadditive theorem on
  $[1, \infty)$ under boundedness above on $[1, 2]$ or continuity on $[1, \infty)$.
* `Papers.arxiv_2410_21437.fekete_tendsto_ereal_via_hille` and
  `Papers.arxiv_2410_21437.fekete_tendsto_via_hille`: Fekete's subadditive lemma deduced from
  piecewise-affine interpolation, infimum preservation, and Hille's subadditive theorem.

## Source correspondence

Formalizes Section 2 ("On Fekete's Lemma") of Angshuman R. Goswami, "Revisiting Fekete's Lemma,
Subadditive and Periodic Sequences" (`arXiv:2410.21437`):

* `SubadditiveOnIci` and `seqInterp`: functional subadditivity `(196)-(198)` and the piecewise
  linear interpolation formula `(4000)`.
* `continuous_seqInterp`, `ae_differentiableAt_seqInterp_Ici`, `subadditiveOnIci_seqInterp`, and
  `posSubadditive_of_subadditiveOnIci`: equivalence between positive-index subadditive sequences
  and continuous, almost everywhere differentiable subadditive functions on $[1, \infty)$.
* `iInf_seqInterp_div_ereal`, `bddBelow_seqInterp_div_iff`, `sInf_seqInterp_div_eq`: equality of
  the continuous and discrete infima `(771)`.
* `hille_tendsto_ereal_of_bddAbove`, `hille_tendsto_ereal_of_continuousOn`,
  `hille_tendsto_of_continuousOn`: repaired Hille subadditive theorem on $[1, \infty)$.
* `fekete_tendsto_ereal_via_hille`, `fekete_tendsto_via_hille`: Fekete's subadditive lemma deduced
  directly via interpolation, infimum preservation, and Hille's subadditive theorem.

## Formalization Notes

In Section 2 of `arXiv:2410.21437`, Hille's subadditive theorem is stated for every subadditive
function $f : [1, \infty) \to \mathbb{R}$ without a local regularity or upper-boundedness
hypothesis (which is necessary to rule out pathological additive functions via a Hamel basis) and
without a lower-boundedness hypothesis for convergence to a finite real limit. This module proves
the sharp repaired versions `hille_tendsto_ereal_of_bddAbove` (requiring only boundedness above on
$[1, 2]$ for convergence in $\overline{\mathbb{R}}$), `hille_tendsto_ereal_of_continuousOn`, and
`hille_tendsto_of_continuousOn` (requiring lower boundedness of $f(x)/x$ on $[1, \infty)$ for a
finite limit in $\mathbb{R}$). In addition, the final algebraic line of the second-case
interpolation subadditivity display contains a sign/term misprint ($u_{n_1} + u_{n_1+1} - u_{n_2} -
u_{n_1+n_2+1}$ instead of $u_{n_2} + u_{n_1+1} - u_{n_1+n_2+1}$), which is avoided by the direct
nonnegative-coefficient decomposition in `subadditiveOnIci_seqInterp`.
-/

@[expose] public section

namespace Papers.arxiv_2410_21437

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-! ### 1. Functional subadditivity on `[1, ∞)` and piecewise-affine interpolation -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is subadditive on $[1, \infty)$ if
$f(x + y) \le f(x) + f(y)$ for all $x, y \in [1, \infty)$. -/
def SubadditiveOnIci (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ici (1 : ℝ), ∀ y ∈ Ici (1 : ℝ), f (x + y) ≤ f x + f y

/-- Definitional equality expanding `SubadditiveOnIci f`. -/
theorem subadditiveOnIci_def (f : ℝ → ℝ) :
    SubadditiveOnIci f = (∀ x ∈ Ici (1 : ℝ), ∀ y ∈ Ici (1 : ℝ), f (x + y) ≤ f x + f y) := rfl

/-- Unfolding equivalence for `SubadditiveOnIci f`. -/
@[simp, grind =] theorem subadditiveOnIci_iff {f : ℝ → ℝ} :
    SubadditiveOnIci f ↔ ∀ x ∈ Ici (1 : ℝ), ∀ y ∈ Ici (1 : ℝ), f (x + y) ≤ f x + f y := Iff.rfl

/-- Positive integer-multiple bound $f(k x) \le k f(x)$ for $1 \le k$ and $x \in [1, \infty)$
whenever $f$ is subadditive on $[1, \infty)$. -/
theorem SubadditiveOnIci.natCast_mul_le {f : ℝ → ℝ} (hf : SubadditiveOnIci f) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx : x ∈ Ici (1 : ℝ)) : f ((k : ℝ) * x) ≤ (k : ℝ) * f x := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_cast : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hmx : (m : ℝ) * x ∈ Ici (1 : ℝ) := by
      change 1 ≤ (m : ℝ) * x
      nlinarith [mem_Ici.mp hx]
    calc f (((m + 1 : ℕ) : ℝ) * x) = f ((m : ℝ) * x + x) := by push_cast; ring_nf
      _ ≤ f ((m : ℝ) * x) + f x := hf ((m : ℝ) * x) hmx x hx
      _ ≤ (m : ℝ) * f x + f x := by linarith
      _ = ((m + 1 : ℕ) : ℝ) * f x := by push_cast; ring

def _root_.TauCeti.linearInterpolate (g : ℕ → ℝ) (x : ℝ) : ℝ :=
  g ⌊x⌋₊ + (x - (⌊x⌋₊ : ℝ)) * (g (⌊x⌋₊ + 1) - g ⌊x⌋₊)

private theorem linearInterpolate_def (g : ℕ → ℝ) (x : ℝ) :
    TauCeti.linearInterpolate g x =
      g ⌊x⌋₊ + (x - (⌊x⌋₊ : ℝ)) * (g (⌊x⌋₊ + 1) - g ⌊x⌋₊) := rfl

private theorem linearInterpolate_natCast (g : ℕ → ℝ) (n : ℕ) :
    TauCeti.linearInterpolate g (n : ℝ) = g n := by
  simp [TauCeti.linearInterpolate]

private theorem linearInterpolate_of_mem_Icc (g : ℕ → ℝ) {k : ℕ} {x : ℝ}
    (hx : x ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    TauCeti.linearInterpolate g x = g k + (x - (k : ℝ)) * (g (k + 1) - g k) := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · have hfl : ⌊x⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hx.1)).mpr ⟨hx.1, hlt⟩
    rw [TauCeti.linearInterpolate, hfl]
  · rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, linearInterpolate_natCast]
    push_cast
    ring

private theorem posZeroExtend_zero (u : ℕ → ℝ) : Subadditive.posZeroExtend u 0 = 0 := by
  rw [Subadditive.posZeroExtend_def, ite_eq_left rfl]

private theorem posZeroExtend_of_pos (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Subadditive.posZeroExtend u n = u n := by
  rw [Subadditive.posZeroExtend_def, ite_eq_right (by omega)]

/-- Piecewise-affine interpolation of a sequence $u : \mathbb{N} \to \mathbb{R}$ matching $u(n)$
at every positive integer $n \ge 1$, extended affinely from $0$ at $0$. -/
def seqInterp (u : ℕ → ℝ) (x : ℝ) : ℝ :=
  TauCeti.linearInterpolate (Subadditive.posZeroExtend u) x

/-- Definitional equality expanding `seqInterp u x`. -/
theorem seqInterp_def (u : ℕ → ℝ) (x : ℝ) :
    seqInterp u x = TauCeti.linearInterpolate (Subadditive.posZeroExtend u) x := rfl

/-- At $0$, `seqInterp u 0` equals $0$. -/
@[simp] theorem seqInterp_zero (u : ℕ → ℝ) : seqInterp u 0 = 0 := by
  calc seqInterp u 0 = TauCeti.linearInterpolate (Subadditive.posZeroExtend u) ((0 : ℕ) : ℝ) := by
        rw [seqInterp_def, Nat.cast_zero]
    _ = 0 := by rw [linearInterpolate_natCast, posZeroExtend_zero]

/-- At every positive integer $n \ge 1$, `seqInterp u n` recovers `u n`. -/
@[simp] theorem seqInterp_natCast (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) : seqInterp u n = u n := by
  rw [seqInterp_def, linearInterpolate_natCast, posZeroExtend_of_pos u hn]

/-- For $x \le 1$, `seqInterp u x` agrees with the linear map $x \mapsto x \cdot u(1)$. -/
theorem seqInterp_of_le_one (u : ℕ → ℝ) {x : ℝ} (hx : x ≤ 1) : seqInterp u x = x * u 1 := by
  rcases hx.lt_or_eq with hlt | rfl
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
    rw [seqInterp_def, linearInterpolate_def, hfl, posZeroExtend_zero]
    simp
  · rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, seqInterp_natCast u le_rfl]
    norm_num

/-- On the unit interval $[n, n + 1]$ with $1 \le n$, `seqInterp u x` is the affine interpolation
between $u(n)$ and $u(n + 1)$. -/
theorem seqInterp_of_mem_Icc (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (n : ℝ) (n + 1)) :
    seqInterp u x = u n + (x - n) * (u (n + 1) - u n) := by
  rw [seqInterp_def, linearInterpolate_of_mem_Icc (Subadditive.posZeroExtend u) hx,
    posZeroExtend_of_pos u hn,
    posZeroExtend_of_pos u (Nat.le_succ_of_le hn)]

private lemma seqInterp_eqOn_Icc (u : ℕ → ℝ) (n : ℕ) :
    EqOn (seqInterp u)
      (fun t : ℝ ↦ Subadditive.posZeroExtend u n +
        (t - n) * (Subadditive.posZeroExtend u (n + 1) - Subadditive.posZeroExtend u n))
      (Icc (n : ℝ) (n + 1)) := fun _ hx ↦ by
  rw [seqInterp_def, linearInterpolate_of_mem_Icc (Subadditive.posZeroExtend u) hx]

/-! ### 2. Continuity, a.e. differentiability, and subadditivity equivalence -/

/-- The piecewise-affine interpolation `seqInterp u` is continuous on $\mathbb{R}$. -/
theorem continuous_seqInterp (u : ℕ → ℝ) : Continuous (seqInterp u) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hev : seqInterp u =ᶠ[𝓝 x] fun t : ℝ ↦ t * u 1 :=
      Filter.eventually_of_mem (Iio_mem_nhds hx1) fun t ht ↦ seqInterp_of_le_one u (le_of_lt ht)
    exact (continuousAt_id.mul continuousAt_const).congr_of_eventuallyEq hev
  · set n : ℕ := ⌊x⌋₊
    have hn : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx1
    have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    rcases hnx.lt_or_eq with hlt | h_eq
    · have hev : seqInterp u =ᶠ[𝓝 x]
          fun t : ℝ ↦ u n + (t - n) * (u (n + 1) - u n) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hlt hxn1) fun t ht ↦
          seqInterp_of_mem_Icc u hn ⟨ht.1.le, ht.2.le⟩
      have hcont : ContinuousAt (fun t : ℝ ↦ u n + (t - n) * (u (n + 1) - u n)) x :=
        (continuousAt_const.add
          ((continuousAt_id.sub continuousAt_const).mul continuousAt_const))
      exact hcont.congr_of_eventuallyEq hev
    · set m : ℕ := n - 1
      have hmn : m + 1 = n := Nat.sub_add_cancel hn
      have hL_cont : ContinuousOn (seqInterp u) (Icc (m : ℝ) n) := by
        have hIcc : Icc (m : ℝ) ((m : ℝ) + 1) = Icc (m : ℝ) n := by
          rw [← hmn, Nat.cast_add, Nat.cast_one]
        have haff : ContinuousOn
            (fun t : ℝ ↦ Subadditive.posZeroExtend u m +
              (t - m) * (Subadditive.posZeroExtend u (m + 1) -
                Subadditive.posZeroExtend u m))
            (Icc (m : ℝ) n) :=
          (continuous_const.add
            ((continuous_id.sub continuous_const).mul continuous_const)).continuousOn
        exact haff.congr (fun t ht ↦ seqInterp_eqOn_Icc u m (hIcc ▸ ht))
      have hR_cont : ContinuousOn (seqInterp u) (Icc (n : ℝ) (n + 1)) := by
        have haff : ContinuousOn
            (fun t : ℝ ↦ Subadditive.posZeroExtend u n +
              (t - n) * (Subadditive.posZeroExtend u (n + 1) -
                Subadditive.posZeroExtend u n))
            (Icc (n : ℝ) (n + 1)) :=
          (continuous_const.add
            ((continuous_id.sub continuous_const).mul continuous_const)).continuousOn
        exact haff.congr (seqInterp_eqOn_Icc u n)
      have hunion : ContinuousOn (seqInterp u) (Icc (m : ℝ) n ∪ Icc (n : ℝ) (n + 1)) :=
        hL_cont.union_of_isClosed hR_cont isClosed_Icc isClosed_Icc
      have hmn_le : (m : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have h_eq_Icc : Icc (m : ℝ) n ∪ Icc (n : ℝ) (n + 1) = Icc (m : ℝ) (n + 1) :=
        Set.Icc_union_Icc_eq_Icc hmn_le (by linarith)
      rw [h_eq_Icc] at hunion
      have hmlt : (m : ℝ) < x := by
        rw [← h_eq]
        exact_mod_cast Nat.sub_lt hn zero_lt_one
      have hlt_r : x < (n : ℝ) + 1 := by linarith
      exact hunion.continuousAt (Icc_mem_nhds hmlt hlt_r)

/-- The piecewise-affine interpolation `seqInterp u` is continuous on $[1, \infty)$. -/
theorem continuousOn_seqInterp_Ici (u : ℕ → ℝ) : ContinuousOn (seqInterp u) (Ici 1) :=
  (continuous_seqInterp u).continuousOn

/-- At every non-integer point $x \ge 1$, `seqInterp u` is differentiable. -/
theorem differentiableAt_seqInterp_of_not_int (u : ℕ → ℝ) {x : ℝ} (hx1 : 1 ≤ x)
    (hx : ∀ n : ℕ, x ≠ n) : DifferentiableAt ℝ (seqInterp u) x := by
  set n : ℕ := ⌊x⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx1
  have hnx : (n : ℝ) < x := lt_of_le_of_ne (Nat.floor_le (by linarith)) (hx n).symm
  have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hev : seqInterp u =ᶠ[𝓝 x] fun t : ℝ ↦ u n + (t - n) * (u (n + 1) - u n) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hnx hxn1) fun t ht ↦
      seqInterp_of_mem_Icc u hn ⟨ht.1.le, ht.2.le⟩
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ u n + (t - n) * (u (n + 1) - u n)) x :=
    (differentiableAt_const _).add
      (((differentiableAt_id.sub (differentiableAt_const _)).mul (differentiableAt_const _)))
  exact hdiff.congr_of_eventuallyEq hev

/-- The piecewise-affine interpolation `seqInterp u` is differentiable almost everywhere on
$[1, \infty)$ with respect to Lebesgue measure. -/
theorem ae_differentiableAt_seqInterp_Ici (u : ℕ → ℝ) :
    ∀ᵐ x ∂(volume.restrict (Ici (1 : ℝ))), DifferentiableAt ℝ (seqInterp u) x := by
  have h_mem : ∀ᵐ x ∂(volume.restrict (Ici (1 : ℝ))), x ∈ Ici (1 : ℝ) :=
    ae_restrict_mem measurableSet_Ici
  have h_zero : (volume.restrict (Ici (1 : ℝ))) (range (Nat.cast : ℕ → ℝ)) = 0 :=
    (countable_range (Nat.cast : ℕ → ℝ)).measure_zero (volume.restrict (Ici (1 : ℝ)))
  have h_not_int : ∀ᵐ x ∂(volume.restrict (Ici (1 : ℝ))), x ∉ range (Nat.cast : ℕ → ℝ) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using h_zero
  filter_upwards [h_mem, h_not_int] with x hx1 hx_not_int
  exact differentiableAt_seqInterp_of_not_int u hx1 fun n hn ↦ hx_not_int ⟨n, hn.symm⟩

/-- If $u : \mathbb{N} \to \mathbb{R}$ is positive-index subadditive, then `seqInterp u` is
subadditive on $[1, \infty)$. -/
theorem subadditiveOnIci_seqInterp {u : ℕ → ℝ} (hu : Subadditive.PosSubadditive u) :
    SubadditiveOnIci (seqInterp u) := by
  intro x hx y hy
  set n₁ : ℕ := ⌊x⌋₊
  set n₂ : ℕ := ⌊y⌋₊
  have hn₁ : 1 ≤ n₁ := (Nat.one_le_floor_iff x).mpr hx
  have hn₂ : 1 ≤ n₂ := (Nat.one_le_floor_iff y).mpr hy
  have hx_mem : x ∈ Icc (n₁ : ℝ) (n₁ + 1) :=
    ⟨Nat.floor_le (by linarith [mem_Ici.mp hx]), (Nat.lt_floor_add_one x).le⟩
  have hy_mem : y ∈ Icc (n₂ : ℝ) (n₂ + 1) :=
    ⟨Nat.floor_le (by linarith [mem_Ici.mp hy]), (Nat.lt_floor_add_one y).le⟩
  set s₁ : ℝ := x - n₁
  set s₂ : ℝ := y - n₂
  have hs₁₀ : 0 ≤ s₁ := sub_nonneg.mpr hx_mem.1
  have hs₁₁ : s₁ ≤ 1 := by linarith [hx_mem.2]
  have hs₂₀ : 0 ≤ s₂ := sub_nonneg.mpr hy_mem.1
  have hs₂₁ : s₂ ≤ 1 := by linarith [hy_mem.2]
  have hx_val : seqInterp u x = u n₁ + s₁ * (u (n₁ + 1) - u n₁) :=
    seqInterp_of_mem_Icc u hn₁ hx_mem
  have hy_val : seqInterp u y = u n₂ + s₂ * (u (n₂ + 1) - u n₂) :=
    seqInterp_of_mem_Icc u hn₂ hy_mem
  have h1 : u (n₁ + n₂) ≤ u n₁ + u n₂ := hu n₁ n₂ hn₁ hn₂
  have h2 : u (n₁ + n₂ + 1) ≤ u n₁ + u (n₂ + 1) := by
    simpa only [add_assoc] using hu n₁ (n₂ + 1) hn₁ (by omega)
  have h3 : u (n₁ + n₂ + 1) ≤ u (n₁ + 1) + u n₂ := by
    simpa only [add_right_comm] using hu (n₁ + 1) n₂ (by omega) hn₂
  have h4 : u (n₁ + n₂ + 2) ≤ u (n₁ + 1) + u (n₂ + 1) := by
    have hidx : n₁ + 1 + (n₂ + 1) = n₁ + n₂ + 2 := by omega
    simpa only [hidx] using hu (n₁ + 1) (n₂ + 1) (by omega) (by omega)
  rcases le_or_gt (s₁ + s₂) 1 with hs | hs
  · have hxy_mem : x + y ∈ Icc ((n₁ + n₂ : ℕ) : ℝ) ((n₁ + n₂ : ℕ) + 1) := by
      have hsum : x + y = ((n₁ + n₂ : ℕ) : ℝ) + (s₁ + s₂) := by
        dsimp only [s₁, s₂]; push_cast; ring
      rw [hsum]
      exact ⟨by linarith, by linarith⟩
    have hxy_val := seqInterp_of_mem_Icc u (by omega : 1 ≤ n₁ + n₂) hxy_mem
    have hs_eq : x + y - ((n₁ + n₂ : ℕ) : ℝ) = s₁ + s₂ := by
      dsimp only [s₁, s₂]; push_cast; ring
    rw [hs_eq] at hxy_val
    have ha : 0 ≤ (1 - s₁ - s₂) * (u n₁ + u n₂ - u (n₁ + n₂)) :=
      mul_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ s₁ * (u (n₁ + 1) + u n₂ - u (n₁ + n₂ + 1)) :=
      mul_nonneg hs₁₀ (by linarith)
    have hc : 0 ≤ s₂ * (u n₁ + u (n₂ + 1) - u (n₁ + n₂ + 1)) :=
      mul_nonneg hs₂₀ (by linarith)
    linarith
  · have hxy_mem : x + y ∈ Icc ((n₁ + n₂ + 1 : ℕ) : ℝ) ((n₁ + n₂ + 1 : ℕ) + 1) := by
      have hsum : x + y = ((n₁ + n₂ + 1 : ℕ) : ℝ) + (s₁ + s₂ - 1) := by
        dsimp only [s₁, s₂]; push_cast; ring
      rw [hsum]
      exact ⟨by linarith, by linarith⟩
    have hxy_val := seqInterp_of_mem_Icc u (by omega : 1 ≤ n₁ + n₂ + 1) hxy_mem
    have hs_eq : x + y - ((n₁ + n₂ + 1 : ℕ) : ℝ) = s₁ + s₂ - 1 := by
      dsimp only [s₁, s₂]; push_cast; ring
    have hidx2 : n₁ + n₂ + 1 + 1 = n₁ + n₂ + 2 := by omega
    rw [hs_eq, hidx2] at hxy_val
    have ha : 0 ≤ (1 - s₁) * (u n₁ + u (n₂ + 1) - u (n₁ + n₂ + 1)) :=
      mul_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ (1 - s₂) * (u (n₁ + 1) + u n₂ - u (n₁ + n₂ + 1)) :=
      mul_nonneg (by linarith) (by linarith)
    have hc : 0 ≤ (s₁ + s₂ - 1) * (u (n₁ + 1) + u (n₂ + 1) - u (n₁ + n₂ + 2)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- Converse: sampling a function $f$ subadditive on $[1, \infty)$ at positive integers gives a
positive-index subadditive sequence. -/
theorem posSubadditive_of_subadditiveOnIci {f : ℝ → ℝ} (hf : SubadditiveOnIci f) :
    Subadditive.PosSubadditive (fun n : ℕ ↦ f n) := by
  intro m n hm hn
  simpa only [Nat.cast_add] using hf m (Nat.one_le_cast.mpr hm) n (Nat.one_le_cast.mpr hn)

/-! ### 3. Preservation of infima for the normalized ratio -/

private lemma min_div_le_seqInterp_div (u : ℕ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    min (u ⌊x⌋₊ / (⌊x⌋₊ : ℝ)) (u (⌊x⌋₊ + 1) / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) ≤
      seqInterp u x / x := by
  set n : ℕ := ⌊x⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hx_mem : x ∈ Icc (n : ℝ) (n + 1) :=
    ⟨Nat.floor_le (by linarith), (Nat.lt_floor_add_one x).le⟩
  set s : ℝ := x - n
  have hs0 : 0 ≤ s := sub_nonneg.mpr hx_mem.1
  have hs1 : s ≤ 1 := by linarith [hx_mem.2]
  have hx_eq : x = (1 - s) * n + s * ((n + 1 : ℕ) : ℝ) := by
    dsimp only [s]; push_cast; ring
  have hval : seqInterp u x = (1 - s) * u n + s * u (n + 1) := by
    rw [seqInterp_of_mem_Icc u hn hx_mem]
    dsimp only [s]
    ring
  set m : ℝ := min (u n / (n : ℝ)) (u (n + 1) / ((n + 1 : ℕ) : ℝ))
  have hm1 : m * (n : ℝ) ≤ u n := (le_div_iff₀ hn_pos).mp (min_le_left _ _)
  have hm2 : m * ((n + 1 : ℕ) : ℝ) ≤ u (n + 1) := (le_div_iff₀ hn1_pos).mp (min_le_right _ _)
  have hx_pos : 0 < x := by linarith
  refine (le_div_iff₀ hx_pos).mpr ?_
  calc m * x = (1 - s) * (m * n) + s * (m * ((n + 1 : ℕ) : ℝ)) := by rw [hx_eq]; ring
    _ ≤ (1 - s) * u n + s * u (n + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hm1 (by linarith))
          (mul_le_mul_of_nonneg_left hm2 hs0)
    _ = seqInterp u x := hval.symm

/-- The extended-real infimum of $\mathrm{seqInterp}\ u\ x / x$ over $x \in [1, \infty)$ equals
the infimum of $u(n) / n$ over $n \ge 1$. -/
theorem iInf_seqInterp_div_ereal (u : ℕ → ℝ) :
    (⨅ x ∈ Ici (1 : ℝ), ((seqInterp u x / x : ℝ) : EReal)) =
      ⨅ n ∈ Ici (1 : ℕ), ((u n / (n : ℝ) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
    calc (⨅ x ∈ Ici (1 : ℝ), ((seqInterp u x / x : ℝ) : EReal))
        ≤ ((seqInterp u n / (n : ℝ) : ℝ) : EReal) :=
          iInf₂_le (n : ℝ) (Nat.one_le_cast.mpr hn)
      _ = ((u n / (n : ℝ) : ℝ) : EReal) := by rw [seqInterp_natCast u hn]
  · refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
    set n : ℕ := ⌊x⌋₊
    have hn : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
    have hmin : min (u n / (n : ℝ)) (u (n + 1) / ((n + 1 : ℕ) : ℝ)) ≤ seqInterp u x / x :=
      min_div_le_seqInterp_div u hx
    rcases le_total (u n / (n : ℝ)) (u (n + 1) / ((n + 1 : ℕ) : ℝ)) with hle | hle
    · have hreal : u n / (n : ℝ) ≤ seqInterp u x / x := by
        simpa only [min_eq_left hle] using hmin
      exact (iInf₂_le n hn).trans (EReal.coe_le_coe_iff.mpr hreal)
    · have hreal : u (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ seqInterp u x / x := by
        simpa only [min_eq_right hle] using hmin
      exact (iInf₂_le (n + 1) (Nat.le_succ_of_le hn)).trans (EReal.coe_le_coe_iff.mpr hreal)

/-- Lower boundedness of $\mathrm{seqInterp}\ u\ x / x$ on $[1, \infty)$ is equivalent to lower
boundedness of $u(n) / n$ on $n \ge 1$. -/
theorem bddBelow_seqInterp_div_iff (u : ℕ → ℝ) :
    BddBelow ((fun x : ℝ ↦ seqInterp u x / x) '' Ici 1) ↔
      BddBelow ((fun n : ℕ ↦ u n / (n : ℝ)) '' Ici 1) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    dsimp only
    rw [← seqInterp_natCast u hn]
    exact hb ⟨n, Nat.one_le_cast.mpr hn, rfl⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    set n : ℕ := ⌊x⌋₊
    have hn : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
    have hb1 : b ≤ u n / (n : ℝ) := hb ⟨n, hn, rfl⟩
    have hb2 : b ≤ u (n + 1) / ((n + 1 : ℕ) : ℝ) := hb ⟨n + 1, Nat.le_succ_of_le hn, rfl⟩
    exact (le_min hb1 hb2).trans (min_div_le_seqInterp_div u hx)

/-- The real infimum of $\mathrm{seqInterp}\ u\ x / x$ over $[1, \infty)$ agrees with the
infimum of $u(n) / n$ over $n \ge 1$. -/
theorem sInf_seqInterp_div_eq (u : ℕ → ℝ) :
    sInf ((fun x : ℝ ↦ seqInterp u x / x) '' Ici 1) =
      sInf ((fun n : ℕ ↦ u n / (n : ℝ)) '' Ici 1) := by
  by_cases hbdd : BddBelow ((fun n : ℕ ↦ u n / (n : ℝ)) '' Ici 1)
  · have hbdd_real : BddBelow ((fun x : ℝ ↦ seqInterp u x / x) '' Ici 1) :=
      (bddBelow_seqInterp_div_iff u).mpr hbdd
    have hne_nat : ((fun n : ℕ ↦ u n / (n : ℝ)) '' Ici 1).Nonempty :=
      ⟨_, (1 : ℕ), mem_Ici.mpr le_rfl, rfl⟩
    have hne_real : ((fun x : ℝ ↦ seqInterp u x / x) '' Ici 1).Nonempty :=
      ⟨_, (1 : ℝ), mem_Ici.mpr le_rfl, rfl⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf hne_nat ?_
      rintro _ ⟨n, hn, rfl⟩
      dsimp only
      rw [← seqInterp_natCast u hn]
      exact csInf_le hbdd_real ⟨n, Nat.one_le_cast.mpr hn, rfl⟩
    · refine le_csInf hne_real ?_
      rintro _ ⟨x, hx, rfl⟩
      set n : ℕ := ⌊x⌋₊
      have hn : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
      have hs1 : sInf ((fun n : ℕ ↦ u n / (n : ℝ)) '' Ici 1) ≤ u n / (n : ℝ) :=
        csInf_le hbdd ⟨n, hn, rfl⟩
      have hs2 :
          sInf ((fun n : ℕ ↦ u n / (n : ℝ)) '' Ici 1) ≤ u (n + 1) / ((n + 1 : ℕ) : ℝ) :=
        csInf_le hbdd ⟨n + 1, Nat.le_succ_of_le hn, rfl⟩
      exact (le_min hs1 hs2).trans (min_div_le_seqInterp_div u hx)
  · have hbdd_real : ¬ BddBelow ((fun x : ℝ ↦ seqInterp u x / x) '' Ici 1) := by
      rwa [bddBelow_seqInterp_div_iff]
    rw [Real.sInf_of_not_bddBelow hbdd_real, Real.sInf_of_not_bddBelow hbdd]

/-! ### 4. Hille's subadditive theorem on `[1, ∞)` -/

private lemma bddAbove_Icc_add_two {f : ℝ → ℝ} (hf : SubadditiveOnIci f)
    (hbdd : BddAbove (f '' Icc 1 2)) :
    ∀ m : ℕ, BddAbove (f '' Icc 1 ((m : ℝ) + 2)) := by
  intro m
  induction m with
  | zero => simpa only [Nat.cast_zero, zero_add] using hbdd
  | succ m ih =>
    rcases ih with ⟨M, hM⟩
    refine ⟨max M (M + f 1), ?_⟩
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    rcases le_or_gt x ((m : ℝ) + 2) with hle | hgt
    · exact (hM ⟨x, ⟨hx1, hle⟩, rfl⟩).trans (le_max_left _ _)
    · have hx_sub_mem : x - 1 ∈ Icc (1 : ℝ) ((m : ℝ) + 2) := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        refine ⟨by linarith, ?_⟩
        push_cast at hx2
        linarith
      have h_sub_le : f (x - 1) ≤ M := hM ⟨x - 1, hx_sub_mem, rfl⟩
      have h_add : f x ≤ f (x - 1) + f 1 := by
        have hx_eq : x = (x - 1) + 1 := by ring
        conv_lhs => rw [hx_eq]
        exact hf (x - 1) hx_sub_mem.1 1 le_rfl
      exact (by linarith : f x ≤ M + f 1).trans (le_max_right _ _)

private lemma bddAbove_Icc_of_bddAbove {f : ℝ → ℝ} (hf : SubadditiveOnIci f)
    (hbdd : BddAbove (f '' Icc 1 2)) (B : ℝ) : BddAbove (f '' Icc 1 B) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (B - 2)
  have hsub : Icc (1 : ℝ) B ⊆ Icc (1 : ℝ) ((m : ℝ) + 2) :=
    Icc_subset_Icc_right (by linarith)
  exact (bddAbove_Icc_add_two hf hbdd m).mono (image_mono hsub)

/-- Hille's subadditive theorem in $\overline{\mathbb{R}}$ under boundedness above on $[1, 2]$:
if $f : \mathbb{R} \to \mathbb{R}$ is subadditive on $[1, \infty)$ and bounded above on $[1, 2]$,
then $f(x) / x$ converges in $\overline{\mathbb{R}}$ as $x \to \infty$ to
$\inf_{x \ge 1} f(x) / x$. -/
theorem hille_tendsto_ereal_of_bddAbove {f : ℝ → ℝ} (hf : SubadditiveOnIci f)
    (hbdd : BddAbove (f '' Icc 1 2)) :
    Tendsto (fun x : ℝ ↦ ((f x / x : ℝ) : EReal)) atTop
      (𝓝 (⨅ x ∈ Ici (1 : ℝ), ((f x / x : ℝ) : EReal))) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ha.trans_le (iInf₂_le x hx)
  · cases b with
    | bot => exact absurd hb not_lt_bot
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe A =>
      simp only [iInf_lt_iff] at hb
      obtain ⟨t₀, ht₀, ht₀_lt⟩ := hb
      have ht₀_lt_real : f t₀ / t₀ < A := EReal.coe_lt_coe_iff.mp ht₀_lt
      have ht₀_pos : 0 < t₀ := by linarith [mem_Ici.mp ht₀]
      obtain ⟨M, hM⟩ := bddAbove_Icc_of_bddAbove hf hbdd (2 * t₀)
      set ε : ℝ := A - f t₀ / t₀
      have hε : 0 < ε := sub_pos.mpr ht₀_lt_real
      set C : ℝ := max (M + 2 * |f t₀|) 1
      have hC_pos : 0 < C := by positivity
      have hMC : M + 2 * |f t₀| ≤ C := le_max_left _ _
      refine (eventually_ge_atTop (max (2 * t₀) (C / ε + 1))).mono fun t ht ↦ ?_
      have ht_2t₀ : 2 * t₀ ≤ t := (le_max_left _ _).trans ht
      have ht_C : C / ε + 1 ≤ t := (le_max_right _ _).trans ht
      have ht_pos : 0 < t := by linarith
      have hdiv_ge : 2 ≤ t / t₀ := (le_div_iff₀ ht₀_pos).mpr ht_2t₀
      set n : ℕ := ⌊t / t₀⌋₊
      have hn : 2 ≤ n := Nat.le_floor hdiv_ge
      set k : ℕ := n - 1
      have hk : 1 ≤ k := by omega
      have hkn : k + 1 = n := Nat.sub_add_cancel (by omega)
      set r : ℝ := t - (k : ℝ) * t₀
      have hr_ge : t₀ ≤ r := by
        have hfl : (n : ℝ) ≤ t / t₀ := Nat.floor_le (by positivity)
        have hle : ((k : ℝ) + 1) ≤ t / t₀ := by
          rw [← hkn, Nat.cast_add, Nat.cast_one] at hfl
          exact hfl
        have hmul : ((k : ℝ) + 1) * t₀ ≤ t := (le_div_iff₀ ht₀_pos).mp hle
        dsimp only [r]
        linarith
      have hr_le : r ≤ 2 * t₀ := by
        have hlt : t / t₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / t₀)
        have hlt' : t / t₀ < (k : ℝ) + 2 := by
          rw [← hkn, Nat.cast_add, Nat.cast_one] at hlt
          linarith
        have hmul : t < ((k : ℝ) + 2) * t₀ := (div_lt_iff₀ ht₀_pos).mp hlt'
        dsimp only [r]
        linarith
      have hr_mem_Icc : r ∈ Icc (1 : ℝ) (2 * t₀) :=
        ⟨(mem_Ici.mp ht₀).trans hr_ge, hr_le⟩
      have hr_Ici : r ∈ Ici (1 : ℝ) := hr_mem_Icc.1
      have hkt₀_Ici : (k : ℝ) * t₀ ∈ Ici (1 : ℝ) := by
        change 1 ≤ (k : ℝ) * t₀
        nlinarith [show (1 : ℝ) ≤ k from Nat.one_le_cast.mpr hk, mem_Ici.mp ht₀]
      have h_ft_le : f t ≤ (k : ℝ) * f t₀ + M := by
        have hsum : (k : ℝ) * t₀ + r = t := by dsimp only [r]; ring
        calc f t = f ((k : ℝ) * t₀ + r) := by rw [hsum]
          _ ≤ f ((k : ℝ) * t₀) + f r := hf ((k : ℝ) * t₀) hkt₀_Ici r hr_Ici
          _ ≤ (k : ℝ) * f t₀ + M :=
              add_le_add (hf.natCast_mul_le hk ht₀) (hM ⟨r, hr_mem_Icc, rfl⟩)
      have hk_eq : (k : ℝ) * f t₀ = t * (f t₀ / t₀) + (r / t₀) * (-f t₀) := by
        have hr_def : (k : ℝ) * t₀ = t - r := by dsimp only [r]; ring
        calc (k : ℝ) * f t₀ = ((k : ℝ) * t₀) * (f t₀ / t₀) := by
              field_simp [ht₀_pos.ne']
          _ = (t - r) * (f t₀ / t₀) := by rw [hr_def]
          _ = t * (f t₀ / t₀) + (r / t₀) * (-f t₀) := by ring
      have hr_nonneg : 0 ≤ r / t₀ := div_nonneg (by linarith) ht₀_pos.le
      have hr_div_le : r / t₀ ≤ 2 := (div_le_iff₀ ht₀_pos).mpr (by linarith)
      have h_neg_bound : (r / t₀) * (-f t₀) ≤ 2 * |f t₀| :=
        calc (r / t₀) * (-f t₀) ≤ (r / t₀) * |f t₀| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) hr_nonneg
          _ ≤ 2 * |f t₀| := mul_le_mul_of_nonneg_right hr_div_le (abs_nonneg _)
      have h_ft_bound : f t ≤ t * (f t₀ / t₀) + C := by
        linarith [h_ft_le, hk_eq, h_neg_bound, hMC]
      have h_div_bound : f t / t ≤ f t₀ / t₀ + C / t := by
        refine (div_le_iff₀ ht_pos).mpr ?_
        calc f t ≤ t * (f t₀ / t₀) + C := h_ft_bound
          _ = (f t₀ / t₀ + C / t) * t := by field_simp [ht_pos.ne']
      have hC_lt : C / t < ε := by
        have h1 : C / ε < t := by linarith
        have h2 : C < t * ε := (div_lt_iff₀ hε).mp h1
        exact (div_lt_iff₀ ht_pos).mpr (by linarith)
      exact EReal.coe_lt_coe_iff.mpr (by linarith [h_div_bound, hC_lt])

/-- Hille's subadditive theorem in $\overline{\mathbb{R}}$ for functions continuous on
$[1, \infty)$: if $f : \mathbb{R} \to \mathbb{R}$ is subadditive and continuous on $[1, \infty)$,
then $f(x) / x$ converges in $\overline{\mathbb{R}}$ as $x \to \infty$ to
$\inf_{x \ge 1} f(x) / x$. -/
theorem hille_tendsto_ereal_of_continuousOn {f : ℝ → ℝ} (hf : SubadditiveOnIci f)
    (hcont : ContinuousOn f (Ici 1)) :
    Tendsto (fun x : ℝ ↦ ((f x / x : ℝ) : EReal)) atTop
      (𝓝 (⨅ x ∈ Ici (1 : ℝ), ((f x / x : ℝ) : EReal))) :=
  hille_tendsto_ereal_of_bddAbove hf
    (isCompact_Icc.image_of_continuousOn (hcont.mono Icc_subset_Ici_self)).bddAbove

/-- Hille's subadditive theorem in $\mathbb{R}$ under boundedness above on $[1, 2]$ and lower
boundedness of $f(x) / x$ on $[1, \infty)$. -/
theorem hille_tendsto_of_bddAbove {f : ℝ → ℝ} (hf : SubadditiveOnIci f)
    (hbdd_above : BddAbove (f '' Icc 1 2))
    (hbdd_below : BddBelow ((fun x : ℝ ↦ f x / x) '' Ici 1)) :
    Tendsto (fun x : ℝ ↦ f x / x) atTop (𝓝 (sInf ((fun x : ℝ ↦ f x / x) '' Ici 1))) := by
  set S : Set ℝ := (fun x : ℝ ↦ f x / x) '' Ici 1
  set I : EReal := ⨅ x ∈ Ici (1 : ℝ), ((f x / x : ℝ) : EReal)
  have hS_ne : S.Nonempty := ⟨f 1 / 1, 1, le_rfl, rfl⟩
  obtain ⟨b, hb⟩ := hbdd_below
  have hI_ge_b : (b : EReal) ≤ I :=
    le_iInf fun x ↦ le_iInf fun hx ↦ EReal.coe_le_coe_iff.mpr (hb ⟨x, hx, rfl⟩)
  have hI_ne_bot : I ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe b).trans_le hI_ge_b)
  have hI_le_one : I ≤ ((f 1 / 1 : ℝ) : EReal) := iInf₂_le (1 : ℝ) le_rfl
  have hI_ne_top : I ≠ ⊤ := ne_of_lt (hI_le_one.trans_lt (EReal.coe_lt_top _))
  have hI_eq : I = ((sInf S : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [← EReal.coe_toReal hI_ne_top hI_ne_bot]
      refine EReal.coe_le_coe_iff.mpr (le_csInf hS_ne ?_)
      rintro _ ⟨x, hx, rfl⟩
      refine EReal.coe_le_coe_iff.mp ?_
      rw [EReal.coe_toReal hI_ne_top hI_ne_bot]
      exact iInf₂_le x hx
    · exact le_iInf fun x ↦ le_iInf fun hx ↦
        EReal.coe_le_coe_iff.mpr (csInf_le ⟨b, hb⟩ ⟨x, hx, rfl⟩)
  have htend : Tendsto (fun x : ℝ ↦ ((f x / x : ℝ) : EReal)) atTop (𝓝 ((sInf S : ℝ) : EReal)) :=
    hI_eq ▸ hille_tendsto_ereal_of_bddAbove hf hbdd_above
  exact EReal.tendsto_coe.mp htend

/-- Hille's subadditive theorem in $\mathbb{R}$ for functions continuous on $[1, \infty)$ whose
normalized ratio $f(x) / x$ is bounded below on $[1, \infty)$. -/
theorem hille_tendsto_of_continuousOn {f : ℝ → ℝ} (hf : SubadditiveOnIci f)
    (hcont : ContinuousOn f (Ici 1))
    (hbdd : BddBelow ((fun x : ℝ ↦ f x / x) '' Ici 1)) :
    Tendsto (fun x : ℝ ↦ f x / x) atTop (𝓝 (sInf ((fun x : ℝ ↦ f x / x) '' Ici 1))) :=
  hille_tendsto_of_bddAbove hf
    (isCompact_Icc.image_of_continuousOn (hcont.mono Icc_subset_Ici_self)).bddAbove hbdd

/-! ### 5. Fekete's subadditive lemma deduced from Hille's theorem -/

/-- Fekete's subadditive lemma in $\overline{\mathbb{R}}$ deduced from piecewise-affine
interpolation, infimum preservation, and Hille's subadditive theorem: for any positive-index
subadditive sequence $u : \mathbb{N} \to \mathbb{R}$, $u(n) / n$ converges in
$\overline{\mathbb{R}}$ as $n \to \infty$ to $\inf_{n \ge 1} u(n) / n$. -/
theorem fekete_tendsto_ereal_via_hille {u : ℕ → ℝ} (hu : Subadditive.PosSubadditive u) :
    Tendsto (fun n : ℕ ↦ ((u n / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (⨅ n ∈ Ici (1 : ℕ), ((u n / (n : ℝ) : ℝ) : EReal))) := by
  have h_hille := hille_tendsto_ereal_of_continuousOn
    (subadditiveOnIci_seqInterp hu) (continuousOn_seqInterp_Ici u)
  rw [iInf_seqInterp_div_ereal u] at h_hille
  refine (h_hille.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, seqInterp_natCast u hn]

/-- Fekete's subadditive lemma in $\mathbb{R}$ deduced from piecewise-affine interpolation,
infimum preservation, and Hille's subadditive theorem: if $u : \mathbb{N} \to \mathbb{R}$ is
positive-index subadditive and $u(n) / n$ is bounded below on $n \ge 1$, then $u(n) / n$
converges to $\inf_{n \ge 1} u(n) / n$. -/
theorem fekete_tendsto_via_hille {u : ℕ → ℝ} (hu : Subadditive.PosSubadditive u)
    (hbdd : BddBelow ((fun n : ℕ ↦ u n / (n : ℝ)) '' Ici 1)) :
    Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop
      (𝓝 (sInf ((fun n : ℕ ↦ u n / (n : ℝ)) '' Ici 1))) := by
  have h_hille := hille_tendsto_of_continuousOn
    (subadditiveOnIci_seqInterp hu) (continuousOn_seqInterp_Ici u)
    ((bddBelow_seqInterp_div_iff u).mpr hbdd)
  rw [sInf_seqInterp_div_eq u] at h_hille
  refine (h_hille.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, seqInterp_natCast u hn]

end

end Papers.arxiv_2410_21437
