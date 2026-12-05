module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Lüchtrath, Christian Mönch, "A very
   short proof of Sidorenko's inequality for counts of homomorphism between graphs",
   arXiv:2408.01478, https://arxiv.org/abs/2408.01478, DOI:
   https://doi.org/10.1017/S000497272500019X. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2408_01478.Sidorenko

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Double-Star Total Order and Corollary 2

Formalization of the proof and statements of Corollary 2 (`cor:thm1.2`) from `arXiv:2408.01478v2`
(`sidosimplev2.tex:183-204`): the symmetric exponential moment function `\phi(p)`, its symmetry,
derivatives, convexity, minimum at `p = 1/2`, and monotonicity on `[1/2, 1]`, the total order on
`\mathcal{T}(k, k - 1)` under `\preceq`, the isomorphism between `(starGraph r).adjoinLeaf u` and
`doubleStar (k - 2) 1`, the repaired Corollary 2 (`T \preceq T_{k-1, 1} \preceq S_k` for non-star
trees `T`), and the explicit counterexample showing the necessity of the non-star hypothesis.

## Main declarations

* `Papers.«arxiv-2408.01478».doubleStarMoment`, `doubleStarMoment_one_sub`,
  `convexOn_doubleStarMoment`, `monotoneOn_doubleStarMoment`: the symmetric convex moment `\phi`.
* `Papers.«arxiv-2408.01478».doubleStar_homLe_of_max_le`,
  `doubleStar_homLe_iff_max_le`: total order characterization on double stars.
* `Papers.«arxiv-2408.01478».treesWithLeaves_pred_total`,
  `treesWithLeaves_pred_min_odd`, `treesWithLeaves_pred_min_even`,
  `treesWithLeaves_pred_max`: total order, minimum, and maximum on `\mathcal{T}(k, k - 1)`.
* `Papers.«arxiv-2408.01478».starGraph_adjoinLeaf_iso_doubleStar`:
  `(starGraph r).adjoinLeaf u ≃g doubleStar (k - 2) 1` for `3 ≤ k`.
* `Papers.«arxiv-2408.01478».corollary_two`: repaired Corollary 2 (`T ≼ T_{k-1, 1} ≼ S_k`).
* `Papers.«arxiv-2408.01478».counterexample_cor2_k3`,
  `counterexample_cor2_general`: verified counterexamples when `T` is a star (`k ≥ 3`).

## Source correspondence

Corresponds to `sidosimplev2.tex` (`arXiv:2408.01478v2`):
* Moment function `\phi(p)`, symmetry, derivatives, convexity (`sidosimplev2.tex:190-202`):
  `doubleStarMoment`, `doubleStarMoment_one_sub`, `hasDerivAt_doubleStarMoment`,
  `hasDerivAt_doubleStarMomentDeriv`, `convexOn_doubleStarMoment`, `monotoneOn_doubleStarMoment`.
* Total order and extrema on `\mathcal{T}(k, k - 1)` (`sidosimplev2.tex:202-204`):
  `treesWithLeaves_pred_total`, `treesWithLeaves_pred_min_odd`,
  `treesWithLeaves_pred_min_even`, `treesWithLeaves_pred_max`.
* Corollary 2 (`sidosimplev2.tex:183-188`, `cor:thm1.2`): `corollary_two`,
  `corollary_two_eq_two`.

## Formalization notes

In `sidosimplev2.tex:183-188` (`cor:thm1.2`), the statement omits the hypothesis that `T` is not a
star graph when `k ≥ 3`; `counterexample_cor2_k3` and `counterexample_cor2_general` witness that
`S_k ≼ T_{k-1, 1}` fails for `T = S_k` and `H = S_2` (`10 > 8` at `k = 3`).
-/

public section

namespace Papers.arxiv_2408_01478

open SimpleGraph

/-! ### 1. The Symmetric Exponential Moment Function `ϕ(p)` -/

section MomentFunction

/-- Twice the number of edges of `H`, i.e. `|{ (u, v) : H.Adj u v }|` as a real number. -/
noncomputable def edgePairCard {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : ℝ :=
  ∑ u : W, ∑ v : W, if H.Adj u v then (1 : ℝ) else 0

private lemma edgePairCard_nonneg {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : 0 ≤ edgePairCard H := by
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs <;> norm_num

private lemma edgePairCard_eq_zero_iff {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    edgePairCard H = 0 ↔ ∀ u v : W, ¬ H.Adj u v := by
  rw [edgePairCard, Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ by split_ifs <;> norm_num)]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h u v hadj
    have hu := Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ ↦ by split_ifs <;> norm_num) |>.mp (h u) v (Finset.mem_univ v)
    simp [hadj] at hu
  · intro h u
    exact Finset.sum_eq_zero fun v _ ↦ by simp [h u v]

private noncomputable def degLog {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) (v : W) : ℝ :=
  (m : ℝ) * Real.log (H.degree v)

/-- The symmetric moment function `ϕ(p) = 𝔼[exp(p g(U) + (1 - p) g(V))]` from the proof of
Corollary 2 (`sidosimplev2.tex:195-198`), with `g(v) = m * log (H.degree v)` and `(U, V)` uniform
over ordered adjacent pairs of `H` (taking value `0` if `H` has no edges). -/
noncomputable def doubleStarMoment {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) (p : ℝ) : ℝ :=
  (edgePairCard H)⁻¹ * ∑ u : W, ∑ v : W, if H.Adj u v then
    Real.exp (p * degLog H m u + (1 - p) * degLog H m v) else 0

/-- First derivative `ϕ'(p)` (`sidosimplev2.tex:201`). -/
noncomputable def doubleStarMomentDeriv {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) (p : ℝ) : ℝ :=
  (edgePairCard H)⁻¹ * ∑ u : W, ∑ v : W, if H.Adj u v then
    (degLog H m u - degLog H m v) *
      Real.exp (p * degLog H m u + (1 - p) * degLog H m v) else 0

/-- Second derivative `ϕ''(p)` (`sidosimplev2.tex:201`). -/
noncomputable def doubleStarMomentDeriv₂ {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) (p : ℝ) : ℝ :=
  (edgePairCard H)⁻¹ * ∑ u : W, ∑ v : W, if H.Adj u v then
    (degLog H m u - degLog H m v) ^ 2 *
      Real.exp (p * degLog H m u + (1 - p) * degLog H m v) else 0

/-- Symmetry `ϕ(1 - p) = ϕ(p)` (`sidosimplev2.tex:198-199`). -/
theorem doubleStarMoment_one_sub {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) (p : ℝ) :
    doubleStarMoment H m (1 - p) = doubleStarMoment H m p := by
  simp only [doubleStarMoment]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hadj : H.Adj v u
  · simp only [hadj, hadj.symm, ↓reduceIte, sub_sub_cancel, add_comm]
  · have hadj' : ¬ H.Adj u v := fun h ↦ hadj h.symm
    simp [hadj, hadj']

private lemma hasDerivAt_exp_affine (a b p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t * a + (1 - t) * b))
      ((a - b) * Real.exp (p * a + (1 - p) * b)) p := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t * a + (1 - t) * b) (a - b) p :=
    (((hasDerivAt_id p).mul_const a).add
      (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul_const b)).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.exp (t * a + (1 - t) * b))
      (Real.exp (p * a + (1 - p) * b) * (a - b)) p :=
    hlin.exp
  exact hcomp.congr_deriv (mul_comm _ _)

/-- `doubleStarMomentDeriv H m p` is the derivative of `doubleStarMoment H m` at `p`. -/
theorem hasDerivAt_doubleStarMoment {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) (p : ℝ) :
    HasDerivAt (doubleStarMoment H m) (doubleStarMomentDeriv H m p) p := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ u : W, ∑ v : W, if H.Adj u v then
        Real.exp (t * degLog H m u + (1 - t) * degLog H m v) else 0)
      (∑ u : W, ∑ v : W, if H.Adj u v then
        (degLog H m u - degLog H m v) *
          Real.exp (p * degLog H m u + (1 - p) * degLog H m v) else 0) p := by
    refine HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ ?_
    by_cases hadj : H.Adj u v
    · simp only [hadj, ↓reduceIte]
      exact hasDerivAt_exp_affine (degLog H m u) (degLog H m v) p
    · simp only [hadj, ↓reduceIte]
      exact hasDerivAt_const p (0 : ℝ)
  exact hsum.const_mul (edgePairCard H)⁻¹

/-- `doubleStarMomentDeriv₂ H m p` is the derivative of `doubleStarMomentDeriv H m` at `p`. -/
theorem hasDerivAt_doubleStarMomentDeriv {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) (p : ℝ) :
    HasDerivAt (doubleStarMomentDeriv H m) (doubleStarMomentDeriv₂ H m p) p := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ u : W, ∑ v : W, if H.Adj u v then
        (degLog H m u - degLog H m v) *
          Real.exp (t * degLog H m u + (1 - t) * degLog H m v) else 0)
      (∑ u : W, ∑ v : W, if H.Adj u v then
        (degLog H m u - degLog H m v) ^ 2 *
          Real.exp (p * degLog H m u + (1 - p) * degLog H m v) else 0) p := by
    refine HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ ?_
    by_cases hadj : H.Adj u v
    · simp only [hadj, ↓reduceIte]
      exact ((hasDerivAt_exp_affine (degLog H m u) (degLog H m v) p).const_mul
        (degLog H m u - degLog H m v)).congr_deriv (by ring)
    · simp only [hadj, ↓reduceIte]
      exact hasDerivAt_const p (0 : ℝ)
  exact hsum.const_mul (edgePairCard H)⁻¹

theorem doubleStarMomentDeriv₂_nonneg {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) (p : ℝ) :
    0 ≤ doubleStarMomentDeriv₂ H m p := by
  refine mul_nonneg (inv_nonneg.mpr (edgePairCard_nonneg H)) ?_
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  · exact le_rfl

/-- `doubleStarMomentDeriv` vanishes at `p = 1 / 2`. -/
theorem doubleStarMomentDeriv_half {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) :
    doubleStarMomentDeriv H m (1 / 2 : ℝ) = 0 := by
  set S : ℝ := ∑ u : W, ∑ v : W, if H.Adj u v then
    (degLog H m u - degLog H m v) *
      Real.exp ((1 / 2 : ℝ) * degLog H m u + (1 - 1 / 2 : ℝ) * degLog H m v) else 0
  have hneg : S = -S := by
    dsimp [S]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hadj : H.Adj v u
    · simp only [hadj, hadj.symm, ↓reduceIte]
      have hexp : (1 / 2 : ℝ) * degLog H m v + (1 - 1 / 2 : ℝ) * degLog H m u =
          (1 / 2 : ℝ) * degLog H m u + (1 - 1 / 2 : ℝ) * degLog H m v := by ring
      rw [hexp]
      ring
    · have hadj' : ¬ H.Adj u v := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  have hS0 : S = 0 := by linarith
  rw [doubleStarMomentDeriv]
  change (edgePairCard H)⁻¹ * S = 0
  rw [hS0, mul_zero]

/-- `doubleStarMoment H m` is convex on `ℝ` (`sidosimplev2.tex:202`). -/
theorem convexOn_doubleStarMoment {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) :
    ConvexOn ℝ Set.univ (doubleStarMoment H m) := by
  have hderiv : deriv (doubleStarMoment H m) = doubleStarMomentDeriv H m :=
    funext fun p ↦ (hasDerivAt_doubleStarMoment H m p).deriv
  have hderiv2 : ∀ p, deriv (deriv (doubleStarMoment H m)) p = doubleStarMomentDeriv₂ H m p :=
    fun p ↦ by rw [hderiv]; exact (hasDerivAt_doubleStarMomentDeriv H m p).deriv
  refine convexOn_of_deriv2_nonneg' convex_univ
    (fun p _ ↦ (hasDerivAt_doubleStarMoment H m p).differentiableAt.differentiableWithinAt)
    (fun p _ ↦ by
      rw [hderiv]
      exact (hasDerivAt_doubleStarMomentDeriv H m p).differentiableAt.differentiableWithinAt)
    (fun p _ ↦ by
      change 0 ≤ deriv (deriv (doubleStarMoment H m)) p
      rw [hderiv2 p]
      exact doubleStarMomentDeriv₂_nonneg H m p)

theorem doubleStarMomentDeriv_nonneg {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) {p : ℝ} (hp : (1 / 2 : ℝ) ≤ p) :
    0 ≤ doubleStarMomentDeriv H m p := by
  have hmono : MonotoneOn (doubleStarMomentDeriv H m) Set.univ :=
    monotoneOn_of_hasDerivWithinAt_nonneg convex_univ
      (fun x _ ↦ (hasDerivAt_doubleStarMomentDeriv H m x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_doubleStarMomentDeriv H m x).hasDerivWithinAt)
      (fun x _ ↦ doubleStarMomentDeriv₂_nonneg H m x)
  rw [← doubleStarMomentDeriv_half H m]
  exact hmono (Set.mem_univ _) (Set.mem_univ _) hp

/-- `doubleStarMoment H m` is non-decreasing on `[1 / 2, ∞)` (`sidosimplev2.tex:202`). -/
theorem monotoneOn_doubleStarMoment {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) :
    MonotoneOn (doubleStarMoment H m) (Set.Ici (1 / 2 : ℝ)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x _ ↦ (hasDerivAt_doubleStarMoment H m x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_doubleStarMoment H m x).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ici] at hx
  exact doubleStarMomentDeriv_nonneg H m hx.le

/-- `doubleStarMoment H m` attains its global minimum at `p = 1 / 2` (`sidosimplev2.tex:202`). -/
theorem doubleStarMoment_half_le {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) (p : ℝ) :
    doubleStarMoment H m (1 / 2 : ℝ) ≤ doubleStarMoment H m p := by
  rcases le_total (1 / 2 : ℝ) p with hp | hp
  · exact monotoneOn_doubleStarMoment H m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hp) hp
  · rw [← doubleStarMoment_one_sub H m p]
    exact monotoneOn_doubleStarMoment H m (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by linarith)) (by linarith)

/-- `doubleStarMoment H m` attains its maxima on `[0, 1]` at `0` and `1`
(`sidosimplev2.tex:199`). -/
theorem doubleStarMoment_le_one {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    doubleStarMoment H m p ≤ doubleStarMoment H m 1 := by
  rcases le_total (1 / 2 : ℝ) p with hp | hp
  · exact monotoneOn_doubleStarMoment H m (Set.mem_Ici.mpr hp) (Set.mem_Ici.mpr (by norm_num))
      hp1
  · rw [← doubleStarMoment_one_sub H m p]
    exact monotoneOn_doubleStarMoment H m (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by norm_num)) (by linarith)

/-- Bridge between `Nat.card (doubleStar d₁ d₂ →g H)` and `doubleStarMoment H m (d₁ / m)`
(`sidosimplev2.tex:192`). -/
theorem card_doubleStar_hom_eq_edgePairCard_mul_doubleStarMoment {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {d₁ d₂ m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hsum : d₁ + d₂ = m) :
    (Nat.card (doubleStar d₁ d₂ →g H) : ℝ) =
      edgePairCard H * doubleStarMoment H m ((d₁ : ℝ) / (m : ℝ)) := by
  rw [natCard_hom_doubleStar H d₁ d₂]
  by_cases h0 : edgePairCard H = 0
  · have hadj0 := (edgePairCard_eq_zero_iff H).mp h0
    simp only [h0, zero_mul]
    norm_cast
    exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hadj0 u v]
  · have hm : (m : ℝ) ≠ 0 := by
      have : 2 ≤ m := by omega
      positivity
    rw [doubleStarMoment, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hadj
    · have hdu : 0 < (H.degree u : ℝ) := by
        have hpos : 0 < H.degree u := by
          rw [← card_neighborFinset_eq_degree, Finset.card_pos]
          exact ⟨v, (mem_neighborFinset H u v).mpr hadj⟩
        exact Nat.cast_pos.mpr hpos
      have hdv : 0 < (H.degree v : ℝ) := by
        have hpos : 0 < H.degree v := by
          rw [← card_neighborFinset_eq_degree, Finset.card_pos]
          exact ⟨u, (mem_neighborFinset H v u).mpr hadj.symm⟩
        exact Nat.cast_pos.mpr hpos
      have hsub : 1 - (d₁ : ℝ) / (m : ℝ) = (d₂ : ℝ) / (m : ℝ) := by
        have hm' : (m : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hsum.symm
        rw [hm']
        field_simp
        ring
      have h1 : (d₁ : ℝ) / (m : ℝ) * degLog H m u = (d₁ : ℝ) * Real.log (H.degree u) := by
        dsimp [degLog]
        field_simp
      have h2 : (1 - (d₁ : ℝ) / (m : ℝ)) * degLog H m v =
          (d₂ : ℝ) * Real.log (H.degree v) := by
        rw [hsub]
        dsimp [degLog]
        field_simp
      rw [h1, h2, Real.exp_add]
      push_cast
      rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hdu, Real.exp_log hdv]
    · simp

end MomentFunction

/-! ### 2. Total Order on Double Stars and `\mathcal{T}(k, k - 1)` -/

section DoubleStarOrder

private lemma doubleStar_homLe_of_le_of_le {d₁ d₂ d₁' d₂' : ℕ}
    (h12 : d₂ ≤ d₁) (hd₂ : 1 ≤ d₂) (h12' : d₂' ≤ d₁') (hd₂' : 1 ≤ d₂')
    (hsum : d₁ + d₂ = d₁' + d₂') (hle : d₁ ≤ d₁') :
    doubleStar d₁ d₂ ≼ doubleStar d₁' d₂' := by
  classical
  rw [homLe_def]
  intro W _ H
  have : Fintype W := Fintype.ofFinite W
  set m : ℕ := d₁ + d₂
  have hd₁ : 1 ≤ d₁ := le_trans hd₂ h12
  have hd₁' : 1 ≤ d₁' := le_trans hd₂' h12'
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : 2 ≤ m := by omega
    positivity
  have hp : (1 / 2 : ℝ) ≤ (d₁ : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hmpos]
    have hm2 : (m : ℝ) ≤ 2 * (d₁ : ℝ) := by
      have : m ≤ 2 * d₁ := by omega
      exact_mod_cast this
    linarith
  have hp' : (1 / 2 : ℝ) ≤ (d₁' : ℝ) / (m : ℝ) :=
    hp.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hmpos.le)
  have hpp' : (d₁ : ℝ) / (m : ℝ) ≤ (d₁' : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hmpos.le
  have hmom := monotoneOn_doubleStarMoment H m hp hp' hpp'
  have hreal : (Nat.card (doubleStar d₁ d₂ →g H) : ℝ) ≤
      (Nat.card (doubleStar d₁' d₂' →g H) : ℝ) := by
    rw [card_doubleStar_hom_eq_edgePairCard_mul_doubleStarMoment H hd₁ hd₂ rfl,
      card_doubleStar_hom_eq_edgePairCard_mul_doubleStarMoment H hd₁' hd₂' hsum.symm]
    exact mul_le_mul_of_nonneg_left hmom (edgePairCard_nonneg H)
  exact Nat.cast_le.mp hreal

/-- If `d₁ + d₂ = d₁' + d₂'` with `d₁, d₂, d₁', d₂' ≥ 1`, then
`doubleStar d₁ d₂ ≼ doubleStar d₁' d₂'` whenever `max d₁ d₂ ≤ max d₁' d₂'`. -/
theorem doubleStar_homLe_of_max_le {d₁ d₂ d₁' d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₁' : 1 ≤ d₁') (hd₂' : 1 ≤ d₂')
    (hsum : d₁ + d₂ = d₁' + d₂') (hmax : max d₁ d₂ ≤ max d₁' d₂') :
    doubleStar d₁ d₂ ≼ doubleStar d₁' d₂' := by
  rcases le_total d₂ d₁ with h12 | h21
  · rcases le_total d₂' d₁' with h12' | h21'
    · exact doubleStar_homLe_of_le_of_le h12 hd₂ h12' hd₂' hsum
        (by simpa [max_eq_left h12, max_eq_left h12'] using hmax)
    · refine homLe_of_iso_right ?_ (doubleStarCommIso d₂' d₁')
      exact doubleStar_homLe_of_le_of_le h12 hd₂ h21' hd₁' (by omega)
        (by simpa [max_eq_left h12, max_eq_right h21'] using hmax)
  · refine homLe_of_iso_left (doubleStarCommIso d₁ d₂) ?_
    rcases le_total d₂' d₁' with h12' | h21'
    · exact doubleStar_homLe_of_le_of_le h21 hd₁ h12' hd₂' (by omega)
        (by simpa [max_eq_right h21, max_eq_left h12'] using hmax)
    · refine homLe_of_iso_right ?_ (doubleStarCommIso d₂' d₁')
      exact doubleStar_homLe_of_le_of_le h21 hd₁ h21' hd₁' (by omega)
        (by simpa [max_eq_right h21, max_eq_right h21'] using hmax)

/-- Exact count of homomorphisms from `starGraph (0 : Fin (k + 1))` into `starGraph (0 : Fin 3)`
(`S_2`, `sidosimplev2.tex` / erratum witness). -/
theorem natCard_hom_starGraph_starTwo (k : ℕ) :
    Nat.card (starGraph (0 : Fin (k + 1)) →g starGraph (0 : Fin 3)) = 2 ^ k + 2 := by
  rw [natCard_hom_starGraph, Fintype.card_fin, Nat.add_sub_cancel, Fin.sum_univ_three]
  have hd0 : (starGraph (0 : Fin 3)).degree 0 = 2 := by decide
  have hd1 : (starGraph (0 : Fin 3)).degree 1 = 1 := by decide
  have hd2 : (starGraph (0 : Fin 3)).degree 2 = 1 := by decide
  rw [hd0, hd1, hd2, one_pow]
  ring

/-- Exact count of homomorphisms from `doubleStar d₁ d₂` into `starGraph (0 : Fin 3)` (`S_2`). -/
theorem natCard_hom_doubleStar_starTwo (d₁ d₂ : ℕ) :
    Nat.card (doubleStar d₁ d₂ →g starGraph (0 : Fin 3)) = 2 ^ (d₁ + 1) + 2 ^ (d₂ + 1) := by
  rw [natCard_hom_doubleStar]
  have hd0 : (starGraph (0 : Fin 3)).degree 0 = 2 := by decide
  have hd1 : (starGraph (0 : Fin 3)).degree 1 = 1 := by decide
  have hd2 : (starGraph (0 : Fin 3)).degree 2 = 1 := by decide
  simp only [Fin.sum_univ_three, hd0, hd1, hd2, one_pow, mul_one, one_mul]
  have h00 : ¬ (starGraph (0 : Fin 3)).Adj 0 0 := by decide
  have h01 : (starGraph (0 : Fin 3)).Adj 0 1 := by decide
  have h02 : (starGraph (0 : Fin 3)).Adj 0 2 := by decide
  have h10 : (starGraph (0 : Fin 3)).Adj 1 0 := by decide
  have h11 : ¬ (starGraph (0 : Fin 3)).Adj 1 1 := by decide
  have h12 : ¬ (starGraph (0 : Fin 3)).Adj 1 2 := by decide
  have h20 : (starGraph (0 : Fin 3)).Adj 2 0 := by decide
  have h21 : ¬ (starGraph (0 : Fin 3)).Adj 2 1 := by decide
  have h22 : ¬ (starGraph (0 : Fin 3)).Adj 2 2 := by decide
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, ↓reduceIte]
  ring

/-- Characterization of `≼` on double stars with the same edge count (`d₁ + d₂ = d₁' + d₂'`). -/
theorem doubleStar_homLe_iff_max_le {d₁ d₂ d₁' d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₁' : 1 ≤ d₁') (hd₂' : 1 ≤ d₂')
    (hsum : d₁ + d₂ = d₁' + d₂') :
    doubleStar d₁ d₂ ≼ doubleStar d₁' d₂' ↔ max d₁ d₂ ≤ max d₁' d₂' := by
  refine ⟨fun hle ↦ ?_, fun hmax ↦ doubleStar_homLe_of_max_le hd₁ hd₂ hd₁' hd₂' hsum hmax⟩
  by_contra hlt
  push Not at hlt
  have hle0 := (homLe_universe_iff.{0, 0, _, 0} _ _).mp hle
  rw [homLe_def] at hle0
  have hcount := hle0 (starGraph (0 : Fin 3))
  rw [natCard_hom_doubleStar_starTwo, natCard_hom_doubleStar_starTwo] at hcount
  set a : ℕ := max d₁ d₂
  set b : ℕ := min d₁ d₂
  set a' : ℕ := max d₁' d₂'
  set b' : ℕ := min d₁' d₂'
  have hab : 2 ^ (d₁ + 1) + 2 ^ (d₂ + 1) = 2 ^ (a + 1) + 2 ^ (b + 1) := by
    rcases le_total d₁ d₂ with h | h
    · simp [a, b, h, add_comm]
    · simp [a, b, h]
  have hab' : 2 ^ (d₁' + 1) + 2 ^ (d₂' + 1) = 2 ^ (a' + 1) + 2 ^ (b' + 1) := by
    rcases le_total d₁' d₂' with h | h
    · simp [a', b', h, add_comm]
    · simp [a', b', h]
  have ha' : a' + 1 ≤ a := hlt
  have hb' : b' + 1 ≤ a := by
    have : b' ≤ a' := min_le_max
    omega
  have h1 : 2 ^ (a' + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha'
  have h2 : 2 ^ (b' + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hb'
  have hsum2 : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by ring
  have hpos : 0 < 2 ^ (b + 1) := by positivity
  rw [hab, hab'] at hcount
  omega

private lemma isNonLeaf_ncard_eq_two_of_mem_treesWithLeaves_pred {k : ℕ} (hk : 3 ≤ k)
    {T : SimpleGraph (Fin (k + 1))} (hT : T ∈ treesWithLeaves k (k - 1)) :
    T.IsTree ∧ {u : Fin (k + 1) | T.IsNonLeaf u}.ncard = 2 := by
  have : Nontrivial (Fin (k + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  rw [mem_treesWithLeaves_iff] at hT
  have hcompl : T.leafSetᶜ = {u : Fin (k + 1) | T.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT.1.connected).symm
  have h2 : {u : Fin (k + 1) | T.IsNonLeaf u}.ncard = 2 := by
    rw [← hcompl, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← card_leafFinset_eq_ncard_leafSet, hT.2]
    omega
  exact ⟨hT.1, h2⟩

/-- Every tree `T ∈ \mathcal{T}(k, k - 1)` (`k ≥ 3`) is isomorphic to `doubleStar d₁ d₂` for
some `d₁, d₂ ≥ 1` with `d₁ + d₂ = k - 1`. -/
theorem mem_treesWithLeaves_pred_iso_doubleStar {k : ℕ} (hk : 3 ≤ k)
    {T : SimpleGraph (Fin (k + 1))} (hT : T ∈ treesWithLeaves k (k - 1)) :
    ∃ d₁ d₂ : ℕ, 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ d₁ + d₂ = k - 1 ∧ Nonempty (T ≃g doubleStar d₁ d₂) := by
  have : Nontrivial (Fin (k + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨hTtree, h2⟩ := isNonLeaf_ncard_eq_two_of_mem_treesWithLeaves_pred hk hT
  have hTcard := (mem_treesWithLeaves_iff.mp hT).2
  obtain ⟨u₁, u₂, hne12, hu₁, hu₂, hsum, hiso⟩ :=
    hTtree.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two h2
  have hset2 : {u : Fin (k + 1) | T.IsNonLeaf u} = {u₁, u₂} := by
    have hsub : ({u₁, u₂} : Set (Fin (k + 1))) ⊆ {u | T.IsNonLeaf u} := by
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [h2, Set.ncard_pair hne12])
      (Set.toFinite _)).symm
  have hall : ∀ w : Fin (k + 1), T.IsNonLeaf w → w = u₁ ∨ w = u₂ := fun w hw ↦ by
    have : w ∈ ({u₁, u₂} : Set (Fin (k + 1))) := hset2 ▸ hw
    simpa using this
  have hpos_ln : ∀ {a b : Fin (k + 1)}, a ≠ b → T.IsNonLeaf a →
      (∀ w, T.IsNonLeaf w → w = a ∨ w = b) → 1 ≤ (T.leafNeighbors a).ncard := by
    intro a b hab ha hmem
    refine Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ?_)
    obtain ⟨x, hx, y, hy, hxy⟩ := ha
    by_cases hxl : T.IsLeaf x
    · exact ⟨x, hx, hxl⟩
    · by_cases hyl : T.IsLeaf y
      · exact ⟨y, hy, hyl⟩
      · exfalso
        have hxnl : T.IsNonLeaf x := (isNonLeaf_iff_not_isLeaf hTtree.connected).mpr hxl
        have hynl : T.IsNonLeaf y := (isNonLeaf_iff_not_isLeaf hTtree.connected).mpr hyl
        have hxb : x = b := (hmem x hxnl).resolve_left (T.ne_of_adj hx).symm
        have hyb : y = b := (hmem y hynl).resolve_left (T.ne_of_adj hy).symm
        exact hxy (hxb.trans hyb.symm)
  refine ⟨(T.leafNeighbors u₁).ncard, (T.leafNeighbors u₂).ncard,
    hpos_ln hne12 hu₁ hall, hpos_ln hne12.symm hu₂ (fun w hw ↦ (hall w hw).symm), ?_, hiso⟩
  rw [hsum, ← card_leafFinset_eq_ncard_leafSet, hTcard]

/-- Total order on `\mathcal{T}(k, k - 1)` under `≼` (`sidosimplev2.tex:202`). -/
theorem treesWithLeaves_pred_total {k : ℕ} (hk : 3 ≤ k)
    {T₁ T₂ : SimpleGraph (Fin (k + 1))}
    (h₁ : T₁ ∈ treesWithLeaves k (k - 1)) (h₂ : T₂ ∈ treesWithLeaves k (k - 1)) :
    T₁ ≼ T₂ ∨ T₂ ≼ T₁ := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hs₁, ⟨e₁⟩⟩ := mem_treesWithLeaves_pred_iso_doubleStar hk h₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hs₂, ⟨e₂⟩⟩ := mem_treesWithLeaves_pred_iso_doubleStar hk h₂
  rcases le_total (max a₁ b₁) (max a₂ b₂) with hm | hm
  · left
    exact homLe_of_iso_left e₁ (homLe_of_iso_right
      (doubleStar_homLe_of_max_le ha₁ hb₁ ha₂ hb₂ (hs₁.trans hs₂.symm) hm) e₂.symm)
  · right
    exact homLe_of_iso_left e₂ (homLe_of_iso_right
      (doubleStar_homLe_of_max_le ha₂ hb₂ ha₁ hb₁ (hs₂.trans hs₁.symm) hm) e₁.symm)

/-- When `k ≥ 3` is odd, the minimum in `\mathcal{T}(k, k - 1)` is attained at
`d₁ = d₂ = (k - 1) / 2` (`sidosimplev2.tex:203`). -/
theorem treesWithLeaves_pred_min_odd {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    {T : SimpleGraph (Fin (k + 1))} (hT : T ∈ treesWithLeaves k (k - 1)) :
    doubleStar ((k - 1) / 2) ((k - 1) / 2) ≼ T := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hsum, ⟨e⟩⟩ := mem_treesWithLeaves_pred_iso_doubleStar hk hT
  obtain ⟨m, rfl⟩ := hodd
  have h1 : 1 ≤ (2 * m + 1 - 1) / 2 := by omega
  have hsum' : (2 * m + 1 - 1) / 2 + (2 * m + 1 - 1) / 2 = d₁ + d₂ := by omega
  have hmax : max ((2 * m + 1 - 1) / 2) ((2 * m + 1 - 1) / 2) ≤ max d₁ d₂ := by omega
  exact homLe_of_iso_right (doubleStar_homLe_of_max_le h1 h1 hd₁ hd₂ hsum' hmax) e.symm

/-- When `k ≥ 4` is even, the minimum in `\mathcal{T}(k, k - 1)` is attained at
`d₁ = k / 2`, `d₂ = k / 2 - 1` (`sidosimplev2.tex:203`). -/
theorem treesWithLeaves_pred_min_even {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {T : SimpleGraph (Fin (k + 1))} (hT : T ∈ treesWithLeaves k (k - 1)) :
    doubleStar (k / 2) (k / 2 - 1) ≼ T := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hsum, ⟨e⟩⟩ := mem_treesWithLeaves_pred_iso_doubleStar (by omega) hT
  obtain ⟨m, rfl⟩ := heven
  have h1 : 1 ≤ (m + m) / 2 := by omega
  have h2 : 1 ≤ (m + m) / 2 - 1 := by omega
  have hsum' : (m + m) / 2 + ((m + m) / 2 - 1) = d₁ + d₂ := by omega
  have hmax : max ((m + m) / 2) ((m + m) / 2 - 1) ≤ max d₁ d₂ := by omega
  exact homLe_of_iso_right (doubleStar_homLe_of_max_le h1 h2 hd₁ hd₂ hsum' hmax) e.symm

/-- For `k ≥ 3`, the maximum in `\mathcal{T}(k, k - 1)` is attained at `d₁ = k - 2`, `d₂ = 1`
(`sidosimplev2.tex:203`). -/
theorem treesWithLeaves_pred_max {k : ℕ} (hk : 3 ≤ k)
    {T : SimpleGraph (Fin (k + 1))} (hT : T ∈ treesWithLeaves k (k - 1)) :
    T ≼ doubleStar (k - 2) 1 := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hsum, ⟨e⟩⟩ := mem_treesWithLeaves_pred_iso_doubleStar hk hT
  have hk2 : 1 ≤ k - 2 := by omega
  have hsum' : d₁ + d₂ = (k - 2) + 1 := by omega
  have hmax : max d₁ d₂ ≤ max (k - 2) 1 := by omega
  exact homLe_of_iso_left e (doubleStar_homLe_of_max_le hd₁ hd₂ hk2 le_rfl hsum' hmax)

end DoubleStarOrder

/-! ### 3. Attaching a Leaf to `S_{k-1}` and Corollary 2 -/

section CorollaryTwo

/-- In a star graph on `k ≥ 2` vertices, every vertex distinct from the center `r` is a leaf. -/
theorem isLeaf_starGraph_of_ne {V : Type*} {r u : V} (hne : u ≠ r) :
    (starGraph r).IsLeaf u := by
  refine ⟨r, starGraph_center_adj' hne.symm, fun y hy ↦ ?_⟩
  dsimp only at hy
  rw [starGraph_adj] at hy
  rcases hy with ⟨_, rfl | rfl⟩
  · exact absurd rfl hne
  · rfl

/-- In a star graph on `k ≥ 3` vertices, `u` is a leaf iff `u ≠ r`. -/
theorem isLeaf_starGraph_iff {V : Type*} [Finite V] (hcard : 3 ≤ Nat.card V) {r u : V} :
    (starGraph r).IsLeaf u ↔ u ≠ r := by
  classical
  refine ⟨?_, isLeaf_starGraph_of_ne⟩
  rintro hl rfl
  have : Fintype V := Fintype.ofFinite V
  have hcard' : 3 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  have hsub : 2 ≤ Fintype.card {x : V // x ≠ u} := by
    rw [Fintype.card_subtype_compl, Fintype.card_unique (α := {x : V // x = u})]
    omega
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hsub
  exact hab (Subtype.ext (hl.eq_of_adj (starGraph_center_adj a.2.symm)
    (starGraph_center_adj b.2.symm)))

/-- Attaching a single leaf to a leaf `u` of the `(k - 1)`-edge star `starGraph r` (`k ≥ 3`)
produces a graph isomorphic to `doubleStar (k - 2) 1`. -/
theorem starGraph_adjoinLeaf_iso_doubleStar {V' : Type*} [Finite V']
    {k : ℕ} (hk : 3 ≤ k) (hcard : Nat.card V' = k) {r u : V'} (hne : u ≠ r) :
    Nonempty ((starGraph r).adjoinLeaf u ≃g doubleStar (k - 2) 1) := by
  classical
  have : Fintype V' := Fintype.ofFinite V'
  have hcardV' : Fintype.card V' = k := by rwa [← Nat.card_eq_fintype_card]
  let S := {x : V' // x ≠ r ∧ x ≠ u}
  have hcardS : Fintype.card S = k - 2 := by
    have hsplit : Fintype.card V' = Fintype.card S + 2 := by
      have heq : Finset.univ =
          Finset.univ.filter (fun x : V' ↦ x ≠ r ∧ x ≠ u) ∪ {r, u} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hdisj : Disjoint (Finset.univ.filter (fun x : V' ↦ x ≠ r ∧ x ≠ u)) {r, u} := by
        rw [Finset.disjoint_right]
        intro x hx hmem
        rw [Finset.mem_filter] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hmem.2.1 rfl
        · exact hmem.2.2 rfl
      have hcard_pair : ({r, u} : Finset V').card = 2 := Finset.card_pair hne.symm
      have hS_eq : Fintype.card S = (Finset.univ.filter (fun x : V' ↦ x ≠ r ∧ x ≠ u)).card :=
        Fintype.card_subtype _
      rw [← Finset.card_univ (α := V'), heq, Finset.card_union_of_disjoint hdisj,
        hcard_pair, ← hS_eq]
    omega
  let eS : S ≃ Fin (k - 2) := Fintype.equivFinOfCardEq hcardS
  let e : Option (Fin (k - 2)) ⊕ Option (Fin 1) ≃ Option V' :=
    { toFun := fun
        | .inl none => some r
        | .inl (some i) => some (eS.symm i).1
        | .inr none => some u
        | .inr (some _) => none
      invFun := fun
        | none => .inr (some 0)
        | some x =>
          if hxr : x = r then .inl none
          else if hxu : x = u then .inr none
          else .inl (some (eS ⟨x, hxr, hxu⟩))
      left_inv := fun
        | .inl none => by simp
        | .inl (some i) => by
          have h1 : (eS.symm i).1 ≠ r := (eS.symm i).2.1
          have h2 : (eS.symm i).1 ≠ u := (eS.symm i).2.2
          simp [h1, h2]
        | .inr none => by simp [hne]
        | .inr (some j) => by
          rw [Subsingleton.elim j 0]
      right_inv := fun
        | none => rfl
        | some x => by
          dsimp
          by_cases hxr : x = r
          · simp only [hxr, ↓reduceDIte]
          · by_cases hxu : x = u
            · subst hxu
              simp only [hne, ↓reduceDIte]
            · simp only [hxr, ↓reduceDIte, hxu, Equiv.symm_apply_apply] }
  refine ⟨⟨e.symm, fun {x y} ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  simp only [Equiv.symm_apply_apply]
  rcases a with (_ | i) | (_ | j) <;> rcases b with (_ | i') | (_ | j')
  · simp [e]
  · have h1 : (eS.symm i').1 ≠ r := (eS.symm i').2.1
    simp [e, starGraph_adj, h1.symm]
  · simp [e, starGraph_adj, hne.symm]
  · simp [e, hne.symm]
  · have h1 : (eS.symm i).1 ≠ r := (eS.symm i).2.1
    simp [e, starGraph_adj, h1]
  · have h1 : (eS.symm i).1 ≠ r := (eS.symm i).2.1
    have h1' : (eS.symm i').1 ≠ r := (eS.symm i').2.1
    simp [e, starGraph_adj, h1, h1']
  · have h1 : (eS.symm i).1 ≠ r := (eS.symm i).2.1
    simp [e, starGraph_adj, h1, hne]
  · have h2 : (eS.symm i).1 ≠ u := (eS.symm i).2.2
    simp [e, h2]
  · simp [e, starGraph_adj, hne]
  · have h1' : (eS.symm i').1 ≠ r := (eS.symm i').2.1
    simp [e, starGraph_adj, h1', hne]
  · simp [e]
  · simp [e]
  · simp [e, hne.symm]
  · have h2' : (eS.symm i').1 ≠ u := (eS.symm i').2.2
    simp [e, h2']
  · simp [e]
  · simp [e]

/-- Repaired Corollary 2 (`cor:thm1.2`, `sidosimplev2.tex:183-188`; Sidorenko 1994 Theorem 1.2):
for `k ≥ 3`, every non-star `k`-edge tree `T` satisfies `T ≼ T_{k-1, 1} ≼ S_k`, where
`T_{k-1, 1} = (starGraph r).adjoinLeaf u` is obtained by attaching a leaf to a leaf `u` of
`S_{k-1} = starGraph r`. -/
theorem corollary_two {V V' V'' : Type*} [Finite V] [Finite V'] [Finite V'']
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 3 ≤ k)
    (hcardT : Nat.card V = k + 1) (hnotstar : ¬ Nonempty (T ≃g starGraph (0 : Fin (k + 1))))
    {r : V'} (hcard' : Nat.card V' = k) {u : V'} (hu : (starGraph r).IsLeaf u)
    (hcard'' : Nat.card V'' = k + 1) (r'' : V'') :
    T ≼ (starGraph r).adjoinLeaf u ∧ (starGraph r).adjoinLeaf u ≼ starGraph r'' := by
  have hne : u ≠ r := (isLeaf_starGraph_iff (by omega)).mp hu
  obtain ⟨iso⟩ := starGraph_adjoinLeaf_iso_doubleStar hk hcard' hne
  have h1 : T ≼ (starGraph r).adjoinLeaf u := by
    rw [homLe_def]
    intro W _ H
    obtain ⟨d₁, d₂, hd₁, hd₂, hsum, hle⟩ := exists_doubleStar_hom_le hT hk hcardT hnotstar H
    have hmax : max d₁ d₂ ≤ max (k - 2) 1 := by omega
    have hdouble := doubleStar_homLe_of_max_le hd₁ hd₂ (by omega : 1 ≤ k - 2) le_rfl
      (by omega : d₁ + d₂ = (k - 2) + 1) hmax
    rw [homLe_def] at hdouble
    rw [natCard_hom_congr_left iso H]
    exact hle.trans (hdouble H)
  have h2 : (starGraph r).adjoinLeaf u ≼ starGraph r'' := by
    have htree_adj : ((starGraph r).adjoinLeaf u).IsTree :=
      isTree_attachLeaf (isTree_starGraph r) u
    have hcard_opt : Nat.card (Option V') = k + 1 := by
      have : Fintype V' := Fintype.ofFinite V'
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard']
    exact sidorenko_homLe htree_adj.connected (hcard_opt.trans hcard''.symm) r''
  exact ⟨h1, h2⟩

/-- In the boundary case `k = 2`, attaching a leaf to a leaf of `S_1` yields `S_2`, so
`T ≼ T_{1,1} ≼ S_2` holds for every `2`-edge tree `T`. -/
theorem corollary_two_eq_two {V V' V'' : Type*} [Finite V] [Finite V'] [Finite V'']
    {T : SimpleGraph V} (hT : T.IsTree) (hcardT : Nat.card V = 3)
    {r : V'} (hcard' : Nat.card V' = 2) {u : V'} (hu : (starGraph r).IsLeaf u)
    (hcard'' : Nat.card V'' = 3) (r'' : V'') :
    T ≼ (starGraph r).adjoinLeaf u ∧ (starGraph r).adjoinLeaf u ≼ starGraph r'' := by
  classical
  obtain ⟨w, hw, _⟩ := hu
  have hwu : w ≠ u := ((starGraph r).ne_of_adj hw).symm
  have htree_adj : ((starGraph r).adjoinLeaf u).IsTree :=
    isTree_attachLeaf (isTree_starGraph r) u
  have hcard_opt : Nat.card (Option V') = 3 := by
    have : Fintype V' := Fintype.ofFinite V'
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard']
  have hiso_star : Nonempty ((starGraph r).adjoinLeaf u ≃g starGraph (some u : Option V')) := by
    have : Fintype V' := Fintype.ofFinite V'
    have huniq : ∀ x : V', x = u ∨ x = w := fun x ↦ by
      by_contra h
      push Not at h
      have hsub : ({u, w, x} : Finset V').card ≤ Fintype.card V' := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (by simp [h.1.symm, hwu.symm]),
        Finset.card_pair h.2.symm, ← Nat.card_eq_fintype_card, hcard'] at hsub
      omega
    refine ⟨⟨Equiv.refl (Option V'), fun {x y} ↦ ?_⟩⟩
    rcases x with _ | x <;> rcases y with _ | y
    · simp
    · simp [starGraph_adj, eq_comm]
    · simp [starGraph_adj, eq_comm]
    · rcases huniq x with rfl | rfl <;> rcases huniq y with rfl | rfl
      · simp
      · refine iff_of_true ?_ (by simpa using hw)
        rw [starGraph_adj]
        exact ⟨by simp [hwu.symm], Or.inl rfl⟩
      · refine iff_of_true ?_ (by simpa using hw.symm)
        rw [starGraph_adj]
        exact ⟨by simp [hwu], Or.inr rfl⟩
      · simp
  obtain ⟨iso⟩ := hiso_star
  have h1 : T ≼ (starGraph r).adjoinLeaf u :=
    homLe_of_iso_right (sidorenko_homLe hT.connected (hcardT.trans hcard_opt.symm) (some u))
      iso.symm
  have h2 : (starGraph r).adjoinLeaf u ≼ starGraph r'' :=
    sidorenko_homLe htree_adj.connected (hcard_opt.trans hcard''.symm) r''
  exact ⟨h1, h2⟩

/-- Non-vacuity witness for `corollary_two`: `doubleStar 1 1` is a non-star `3`-edge tree
satisfying all hypotheses of `corollary_two` alongside `S_2 = starGraph (0 : Fin 3)` and leaf
`1`. -/
theorem corollary_two_nonvacuous :
    (doubleStar 1 1).IsTree ∧
      Nat.card (Option (Fin 1) ⊕ Option (Fin 1)) = 4 ∧
      ¬ Nonempty (doubleStar 1 1 ≃g starGraph (0 : Fin 4)) ∧
      Nat.card (Fin 3) = 3 ∧
      (starGraph (0 : Fin 3)).IsLeaf 1 ∧
      Nat.card (Fin 4) = 4 := by
  have htree : (doubleStar 1 1).IsTree := isTree_doubleStar 1 1
  have hcardD : Nat.card (Option (Fin 1) ⊕ Option (Fin 1)) = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hnotstar : ¬ Nonempty (doubleStar 1 1 ≃g starGraph (0 : Fin 4)) := by
    rintro ⟨e⟩
    have hcard_l := e.image_leafSet
    have h1 : (doubleStar 1 1).leafSet.ncard = (starGraph (0 : Fin 4)).leafSet.ncard := by
      rw [← hcard_l, Set.ncard_image_of_injective _ e.injective]
    have h2 : (doubleStar 1 1).leafSet.ncard = 2 := by
      simpa using ncard_leafSet_doubleStar (m := 1) (n := 1) le_rfl le_rfl
    have h3 : (starGraph (0 : Fin 4)).leafSet.ncard = 3 := by
      have hset : (starGraph (0 : Fin 4)).leafSet = ({0} : Set (Fin 4))ᶜ := by
        ext x
        rw [mem_leafSet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact isLeaf_starGraph_iff (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
      rw [hset, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  exact ⟨htree, hcardD, hnotstar, by rw [Nat.card_eq_fintype_card, Fintype.card_fin],
    isLeaf_starGraph_of_ne (by decide), by rw [Nat.card_eq_fintype_card, Fintype.card_fin]⟩

end CorollaryTwo

/-! ### 4. Counterexamples to the Unrepaired Statement of Corollary 2 -/

section ErrataCounterexample

/-- Concrete counterexample at `k = 3` (`README.md#formalization-notes`): taking
`T = starGraph (0 : Fin 4)`,
`T_{2,1} = (starGraph (0 : Fin 3)).adjoinLeaf 1`, and `H = starGraph (0 : Fin 3)` gives
`#hom(T, H) = 10` and `#hom(T_{2,1}, H) = 8`, falsifying `T ≼ T_{2,1}`. -/
theorem counterexample_cor2_k3 :
    (starGraph (0 : Fin 4)).IsTree ∧
      Nat.card (Fin 4) = 4 ∧
      (starGraph (0 : Fin 3)).IsLeaf 1 ∧
      Nat.card (starGraph (0 : Fin 4) →g starGraph (0 : Fin 3)) = 10 ∧
      Nat.card ((starGraph (0 : Fin 3)).adjoinLeaf 1 →g starGraph (0 : Fin 3)) = 8 ∧
      ¬ (starGraph (0 : Fin 4) ≼ (starGraph (0 : Fin 3)).adjoinLeaf 1) := by
  have hleaf : (starGraph (0 : Fin 3)).IsLeaf 1 := isLeaf_starGraph_of_ne (by decide)
  obtain ⟨iso⟩ := starGraph_adjoinLeaf_iso_doubleStar (k := 3) le_rfl
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]) (r := (0 : Fin 3)) (u := 1)
    (by decide)
  have hc1 : Nat.card (starGraph (0 : Fin 4) →g starGraph (0 : Fin 3)) = 10 := by
    rw [natCard_hom_starGraph_starTwo 3]
    norm_num
  have hc2 : Nat.card ((starGraph (0 : Fin 3)).adjoinLeaf 1 →g starGraph (0 : Fin 3)) = 8 := by
    rw [natCard_hom_congr_left iso (starGraph (0 : Fin 3)), natCard_hom_doubleStar_starTwo]
    norm_num
  refine ⟨isTree_starGraph 0, by rw [Nat.card_eq_fintype_card, Fintype.card_fin], hleaf,
    hc1, hc2, fun hle ↦ ?_⟩
  have hle0 := (homLe_universe_iff.{0, 0, _, 0} _ _).mp hle
  rw [homLe_def] at hle0
  have h8 := hle0 (starGraph (0 : Fin 3))
  omega

/-- General counterexample for all `k ≥ 3` (`README.md#formalization-notes`): `S_k ≼ T_{k-1,1}`
fails on
`H = starGraph (0 : Fin 3)` since `2 ^ k + 2 > 2 ^ (k - 1) + 4`. -/
theorem counterexample_cor2_general {k : ℕ} (hk : 3 ≤ k) :
    let r₀ : Fin k := ⟨0, by omega⟩
    let u : Fin k := ⟨1, by omega⟩
    (starGraph (0 : Fin (k + 1))).IsTree ∧
      Nat.card (Fin (k + 1)) = k + 1 ∧
      Nat.card (Fin k) = k ∧
      (starGraph r₀).IsLeaf u ∧
      ¬ (starGraph (0 : Fin (k + 1)) ≼ (starGraph r₀).adjoinLeaf u) := by
  intro r₀ u
  have hne : u ≠ r₀ := fun h ↦ by
    have := congrArg Fin.val h
    simp [u, r₀] at this
  have hleaf : (starGraph r₀).IsLeaf u := isLeaf_starGraph_of_ne hne
  obtain ⟨iso⟩ := starGraph_adjoinLeaf_iso_doubleStar hk
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]) hne
  refine ⟨isTree_starGraph 0, by rw [Nat.card_eq_fintype_card, Fintype.card_fin],
    by rw [Nat.card_eq_fintype_card, Fintype.card_fin], hleaf, fun hle ↦ ?_⟩
  have hle0 := (homLe_universe_iff.{0, 0, _, 0} _ _).mp hle
  rw [homLe_def] at hle0
  have hcount := hle0 (starGraph (0 : Fin 3))
  rw [natCard_hom_starGraph_starTwo k,
    natCard_hom_congr_left iso (starGraph (0 : Fin 3)),
    natCard_hom_doubleStar_starTwo] at hcount
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']
  have hk_ge : 4 ≤ 2 ^ (k - 1) := by
    have : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h21 : 2 ^ (1 + 1) = 4 := by decide
  have hk1 : k - 2 + 1 = k - 1 := by omega
  rw [hk1, h21, hpow] at hcount
  omega

end ErrataCounterexample

end Papers.arxiv_2408_01478
