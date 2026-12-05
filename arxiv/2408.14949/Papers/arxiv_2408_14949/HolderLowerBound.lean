module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14949.HolderClass

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Compactly-Supported Wavelets and $L^2([0, 1])$ Covering Lower Bound

Constructs compactly supported $C^n$ dyadic wavelets and Varshamov–Gilbert Hamming packings to
prove the Kolmogorov–Tikhomirov / Lorentz $L^2([0, 1])$ metric entropy lower bound
$g \varepsilon^{-1 / (n + \alpha)} \le \log N_2(\varepsilon)$ for Hölder density classes.

## Main declarations

- `Papers.arxiv_2408_14949.bumpPhi`: smooth compactly-supported polynomial bump
  $t^{n+1}(1 - t)^{n+1}$ on $[0, 1]$.
- `Papers.arxiv_2408_14949.bumpPsi`: zero-mean dyadic wavelet $\psi_n(t) = \varphi_n(2t) -
  \varphi_n(2t - 1)$ supported in $[0, 1]$.
- `Papers.arxiv_2408_14949.l2CoveringNumber_holder_lower`: $L^2([0, 1])$ covering number lower
  bound $\log N_2(\varepsilon) \ge g \varepsilon^{-1 / (n + \alpha)}$.

## Source correspondence
From `PreciseInformation.tex` (`arXiv:2408.14949v1`):
- Section 4.4 (lines 591–601): `bumpPhi`, `bumpPsi`, `l2CoveringNumber_holder_lower`.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2408_14949

/-! ### 4. Smooth Compactly-Supported Wavelets, Hamming Packing, and $L^2([0, 1])$ Lower Bound -/

section LowerBound

/-- Smooth compactly-supported polynomial bump function $t^{n+1} (1 - t)^{n+1}$ on $[0, 1]$,
extended by zero outside $[0, 1]$. -/
@[expose] noncomputable def bumpPhi (n : ℕ) (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then t ^ (n + 1) * (1 - t) ^ (n + 1) else 0

/-- Zero-mean dyadic wavelet $\psi_n(t) = \varphi_n(2t) - \varphi_n(2t - 1)$ supported in
$[0, 1]$. -/
@[expose] noncomputable def bumpPsi (n : ℕ) (t : ℝ) : ℝ :=
  bumpPhi n (2 * t) - bumpPhi n (2 * t - 1)

private def bumpPoly (n : ℕ) (t : ℝ) : ℝ := t ^ (n + 1) * (1 - t) ^ (n + 1)

private lemma contDiff_bumpPoly (n : ℕ) : ContDiff ℝ ⊤ (bumpPoly n) := by unfold bumpPoly; fun_prop

private lemma contDiff_top_iteratedDeriv_bumpPoly (n k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k (bumpPoly n)) := by
  induction k with
  | zero => simpa using contDiff_bumpPoly n
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (ih : ContDiff ℝ (⊤ + 1) (iteratedDeriv k (bumpPoly n))).deriv'

private lemma iteratedDeriv_bumpPoly_zero (n k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (bumpPoly n) 0 = 0 := by
  have heq : bumpPoly n = (fun t : ℝ ↦ t ^ (n + 1)) * (fun t : ℝ ↦ (1 - t) ^ (n + 1)) := rfl
  rw [heq, iteratedDeriv_mul (by fun_prop) (by fun_prop)]
  refine Finset.sum_eq_zero (fun i hi ↦ ?_)
  have hi_le : i ≤ k := by simp only [Finset.mem_range] at hi; omega
  have hpow0 : iteratedDeriv i (fun t : ℝ ↦ t ^ (n + 1)) (0 : ℝ) = 0 := by
    rw [iteratedDeriv_pow, zero_pow (by omega), mul_zero]
  rw [hpow0, mul_zero, zero_mul]

private lemma iteratedDeriv_bumpPoly_one (n k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (bumpPoly n) 1 = 0 := by
  have hsymm : (fun t : ℝ ↦ bumpPoly n (1 - t)) = bumpPoly n := by
    ext t; simp only [bumpPoly, sub_sub_cancel]; ring
  have hcomp := congrFun (iteratedDeriv_comp_const_sub k (bumpPoly n) 1) 0
  rw [hsymm, sub_zero, smul_eq_mul, iteratedDeriv_bumpPoly_zero n k hk] at hcomp
  exact (mul_eq_zero.mp hcomp.symm).resolve_left (pow_ne_zero k (by norm_num))

private noncomputable def bumpPiece (n k : ℕ) (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then iteratedDeriv k (bumpPoly n) t else 0

private lemma bumpPiece_eq_zero_of_le_zero {n k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : t ≤ 0) :
    bumpPiece n k t = 0 := by
  dsimp only [bumpPiece]; rcases lt_or_eq_of_le ht with hlt | rfl
  · rw [ite_eq_right (fun hmem ↦ absurd hmem.1 (not_le.mpr hlt))]
  · rw [ite_eq_left ⟨le_rfl, zero_le_one⟩, iteratedDeriv_bumpPoly_zero n k hk]

private lemma bumpPiece_eq_zero_of_one_le {n k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : 1 ≤ t) :
    bumpPiece n k t = 0 := by
  dsimp only [bumpPiece]; rcases lt_or_eq_of_le ht with hlt | rfl
  · rw [ite_eq_right (fun hmem ↦ absurd hmem.2 (not_le.mpr hlt))]
  · rw [ite_eq_left ⟨zero_le_one, le_rfl⟩, iteratedDeriv_bumpPoly_one n k hk]

private lemma continuous_bumpPiece (n k : ℕ) (hk : k ≤ n) : Continuous (bumpPiece n k) := by
  have h1 : ContinuousOn (bumpPiece n k) (Set.Iic (0 : ℝ)) :=
    continuousOn_const.congr (fun _ ht ↦ bumpPiece_eq_zero_of_le_zero hk ht)
  have h2 : ContinuousOn (bumpPiece n k) (Set.Icc (0 : ℝ) 1) :=
    (contDiff_top_iteratedDeriv_bumpPoly n k).continuous.continuousOn.congr
      (fun _ ht ↦ ite_eq_left ht)
  have h3 : ContinuousOn (bumpPiece n k) (Set.Ici (1 : ℝ)) :=
    continuousOn_const.congr (fun _ ht ↦ bumpPiece_eq_zero_of_one_le hk ht)
  have huniv : (Set.Iic (0 : ℝ) ∪ Set.Icc 0 1) ∪ Set.Ici 1 = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_or_gt t 0 with h0 | h0
    · exact Or.inl (Or.inl h0)
    · rcases le_or_gt t 1 with h1' | h1'
      · exact Or.inl (Or.inr ⟨h0.le, h1'⟩)
      · exact Or.inr h1'.le
  rw [← continuousOn_univ, ← huniv]
  exact (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma hasDerivAt_bumpPiece (n k : ℕ) (hk : k < n) (t : ℝ) :
    HasDerivAt (bumpPiece n k) (bumpPiece n (k + 1) t) t := by
  have hderiv_poly : ∀ x : ℝ, HasDerivAt (iteratedDeriv k (bumpPoly n))
      (iteratedDeriv (k + 1) (bumpPoly n) x) x := fun x ↦ by
    rw [iteratedDeriv_succ]
    exact ((contDiff_top_iteratedDeriv_bumpPoly n k).differentiable
      (by simp)).differentiableAt.hasDerivAt
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [bumpPiece_eq_zero_of_le_zero (by omega) ht0.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht0] with x hx
          exact bumpPiece_eq_zero_of_le_zero (by omega) hx.le)
  · rw [bumpPiece_eq_zero_of_le_zero (by omega) le_rfl]
    have hleft : HasDerivWithinAt (bumpPiece n k) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr
        (fun _ hx ↦ bumpPiece_eq_zero_of_le_zero (by omega) hx)
        (bumpPiece_eq_zero_of_le_zero (by omega) le_rfl)
    have hright : HasDerivWithinAt (bumpPiece n k) 0 (Set.Icc 0 1) 0 := by
      have hd0 := (hderiv_poly 0).hasDerivWithinAt (s := Set.Icc 0 1)
      rw [iteratedDeriv_bumpPoly_zero n (k + 1) (by omega)] at hd0
      exact hd0.congr (fun _ hx ↦ ite_eq_left hx) (ite_eq_left ⟨le_rfl, zero_le_one⟩)
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Icc 0 1 = Set.Iic 1 := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
      refine ⟨fun h ↦ by rcases h with h | ⟨_, h⟩ <;> linarith, fun h ↦ ?_⟩
      rcases le_or_gt x 0 with hx0 | hx0
      · exact Or.inl hx0
      · exact Or.inr ⟨hx0.le, h⟩
    have hu := hleft.union hright; rw [hunion] at hu; exact hu.hasDerivAt (Iic_mem_nhds zero_lt_one)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · dsimp only [bumpPiece]; rw [ite_eq_left ⟨ht0.le, ht1.le⟩]
      exact (hderiv_poly t).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx; exact ite_eq_left ⟨hx.1.le, hx.2.le⟩)
    · rw [bumpPiece_eq_zero_of_one_le (by omega) le_rfl]
      have hleft : HasDerivWithinAt (bumpPiece n k) 0 (Set.Icc 0 1) 1 := by
        have hd1 := (hderiv_poly 1).hasDerivWithinAt (s := Set.Icc 0 1)
        rw [iteratedDeriv_bumpPoly_one n (k + 1) (by omega)] at hd1
        exact hd1.congr (fun _ hx ↦ ite_eq_left hx) (ite_eq_left ⟨zero_le_one, le_rfl⟩)
      have hright : HasDerivWithinAt (bumpPiece n k) 0 (Set.Ici 1) 1 :=
        (hasDerivWithinAt_const 1 (Set.Ici 1) (0 : ℝ)).congr
          (fun _ hx ↦ bumpPiece_eq_zero_of_one_le (by omega) hx)
          (bumpPiece_eq_zero_of_one_le (by omega) le_rfl)
      have hunion : Set.Icc (0 : ℝ) 1 ∪ Set.Ici 1 = Set.Ici 0 := by
        ext x; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
        refine ⟨fun h ↦ by rcases h with ⟨h, _⟩ | h <;> linarith, fun h ↦ ?_⟩
        rcases le_or_gt x 1 with hx1 | hx1
        · exact Or.inl ⟨h, hx1⟩
        · exact Or.inr hx1.le
      have hu := hleft.union hright
      rw [hunion] at hu
      exact hu.hasDerivAt (Ici_mem_nhds zero_lt_one)
    · rw [bumpPiece_eq_zero_of_one_le (by omega) ht1.le]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds ht1] with x hx
            exact bumpPiece_eq_zero_of_one_le (by omega) hx.le)

private lemma iteratedDeriv_bumpPhi_eq (n k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (bumpPhi n) = bumpPiece n k := by
  induction k with
  | zero => ext t; simp [bumpPhi, bumpPiece, bumpPoly]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih (by omega)]; ext t
    exact (hasDerivAt_bumpPiece n m (by omega) t).deriv

private lemma contDiff_bumpPhi (n : ℕ) : ContDiff ℝ n (bumpPhi n) := by
  have hgen : ∀ m ≤ n, ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (bumpPiece n (n - m)) := by
    intro m; induction m with
    | zero =>
      intro _; rw [Nat.cast_zero, contDiff_zero]
      exact continuous_bumpPiece n (n - 0) (by omega)
    | succ m ih =>
      intro hm
      have hcast : (((m + 1 : ℕ) : ℕ) : WithTop ℕ∞) = ((m : ℕ) : WithTop ℕ∞) + 1 := by
        push_cast; rfl
      rw [hcast, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hasDerivAt_bumpPiece n (n - (m + 1)) (by omega) t).differentiableAt,
        fun hω ↦ absurd hω WithTop.coe_ne_top, ?_⟩
      have hd : deriv (bumpPiece n (n - (m + 1))) = bumpPiece n (n - m) := by
        ext t; rw [(hasDerivAt_bumpPiece n (n - (m + 1)) (by omega) t).deriv,
          show n - (m + 1) + 1 = n - m by omega]
      rw [hd]; exact ih (by omega)
  have h0 := hgen n le_rfl; rw [Nat.sub_self] at h0
  rwa [show bumpPiece n 0 = bumpPhi n by ext t; simp [bumpPiece, bumpPhi, bumpPoly]] at h0

private lemma contDiff_bumpPsi (n : ℕ) : ContDiff ℝ n (bumpPsi n) := by
  unfold bumpPsi
  exact ((contDiff_bumpPhi n).comp (contDiff_const.mul contDiff_id)).sub
    ((contDiff_bumpPhi n).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma iteratedDeriv_bumpPsi_eq (n k : ℕ) (hk : k ≤ n) (t : ℝ) :
    iteratedDeriv k (bumpPsi n) t =
      (2 : ℝ) ^ k * (bumpPiece n k (2 * t) - bumpPiece n k (2 * t - 1)) := by
  have hphi_cd : ContDiff ℝ k (bumpPhi n) := (contDiff_bumpPhi n).of_le (Nat.cast_le.mpr hk)
  have h1_cd : ContDiff ℝ k (fun u : ℝ ↦ bumpPhi n (2 * u)) :=
    hphi_cd.comp (contDiff_const.mul contDiff_id)
  have h2_cd : ContDiff ℝ k (fun u : ℝ ↦ bumpPhi n (2 * u - 1)) :=
    hphi_cd.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  change iteratedDeriv k ((fun u ↦ bumpPhi n (2 * u)) - (fun u ↦ bumpPhi n (2 * u - 1))) t = _
  rw [iteratedDeriv_sub h1_cd.contDiffAt h2_cd.contDiffAt]
  have hd1 := congrFun (iteratedDeriv_comp_const_mul hphi_cd 2) t
  have hshift_cd : ContDiff ℝ k (fun v : ℝ ↦ bumpPhi n (v - 1)) :=
    hphi_cd.comp (contDiff_id.sub contDiff_const)
  have hd2_a := congrFun
    (iteratedDeriv_comp_const_mul (f := fun v : ℝ ↦ bumpPhi n (v - 1)) hshift_cd 2) t
  have hd2_b := congrFun (iteratedDeriv_comp_sub_const k (bumpPhi n) 1) (2 * t)
  change iteratedDeriv k (fun u ↦ bumpPhi n (2 * u)) t -
      iteratedDeriv k (fun u ↦ (fun v ↦ bumpPhi n (v - 1)) (2 * u)) t = _
  rw [hd1, hd2_a, hd2_b, iteratedDeriv_bumpPhi_eq n k hk]; ring

private lemma iteratedDeriv_bumpPsi_eq_zero_of_notMem_Ioo {n k : ℕ} (hk : k ≤ n) {t : ℝ}
    (ht : t ∉ Set.Ioo (0 : ℝ) 1) : iteratedDeriv k (bumpPsi n) t = 0 := by
  rw [iteratedDeriv_bumpPsi_eq n k hk t]; simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with ht0 | ht1
  · rw [bumpPiece_eq_zero_of_le_zero hk (by linarith),
      bumpPiece_eq_zero_of_le_zero hk (by linarith), sub_self, mul_zero]
  · rw [bumpPiece_eq_zero_of_one_le hk (by linarith),
      bumpPiece_eq_zero_of_one_le hk (by linarith), sub_self, mul_zero]

private lemma bumpPiece_lipschitz (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |bumpPiece n n x - bumpPiece n n y| ≤ L * |x - y| := by
  let Q := iteratedDeriv n (bumpPoly n)
  have hderiv_cont : Continuous (deriv Q) := by
    dsimp [Q]; rw [← iteratedDeriv_succ]
    exact (contDiff_top_iteratedDeriv_bumpPoly n (n + 1)).continuous
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont.continuousOn
  let L : ℝ := max L₀ 0; have hL : 0 ≤ L := le_max_right L₀ 0
  have hlip_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |Q u - Q v| ≤ L * |u - v| := by
    intro u hu v hv
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Q) (f' := deriv Q)
        (fun z _ ↦ ((contDiff_top_iteratedDeriv_bumpPoly n n).differentiable
          (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt)
        (fun z hz ↦ (hL₀ z hz).trans (le_max_left L₀ 0)) hv hu
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp_eq : ∀ x : ℝ, bumpPiece n n x = Q (clamp x) := by
    intro x; rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · rw [bumpPiece_eq_zero_of_le_zero le_rfl hx0.le]
      have : clamp x = 0 := by dsimp [clamp]; rw [min_eq_right (by linarith), max_eq_left hx0.le]
      rw [this]; exact (iteratedDeriv_bumpPoly_zero n n le_rfl).symm
    · have : clamp 0 = 0 := by simp [clamp]
      rw [this]; dsimp [bumpPiece, Q]; rw [ite_eq_left ⟨le_rfl, zero_le_one⟩]
    · rcases le_or_gt x 1 with hx1 | hx1
      · have : clamp x = x := by dsimp [clamp]; rw [min_eq_right hx1, max_eq_right hx0.le]
        rw [this]; dsimp [bumpPiece, Q]; rw [ite_eq_left ⟨hx0.le, hx1⟩]
      · rw [bumpPiece_eq_zero_of_one_le le_rfl hx1.le]
        have : clamp x = 1 := by dsimp [clamp]; rw [min_eq_left hx1.le, max_eq_right zero_le_one]
        rw [this]; exact (iteratedDeriv_bumpPoly_one n n le_rfl).symm
  have hmax_le : ∀ a b : ℝ, max (0 : ℝ) a - max 0 b ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_right ha]; linarith [le_max_right (0 : ℝ) b, le_abs_self (a - b)]
    · rw [max_eq_left ha]; linarith [le_max_left (0 : ℝ) b, abs_nonneg (a - b)]
  have hmin_le : ∀ a b : ℝ, min (1 : ℝ) a - min 1 b ≤ |a - b| := fun a b ↦ by
    rcases le_total b 1 with hb | hb
    · rw [min_eq_right hb]; linarith [min_le_right (1 : ℝ) a, le_abs_self (a - b)]
    · rw [min_eq_left hb]; linarith [min_le_left (1 : ℝ) a, abs_nonneg (a - b)]
  refine ⟨L, hL, fun x y ↦ ?_⟩; rw [hclamp_eq x, hclamp_eq y]
  refine (hlip_Icc _ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
    _ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 y)⟩).trans
    (mul_le_mul_of_nonneg_left ((abs_sub_le_iff.mpr ⟨hmax_le _ _, by
      rw [abs_sub_comm]; exact hmax_le _ _⟩).trans (abs_sub_le_iff.mpr ⟨hmin_le x y, by
      rw [abs_sub_comm]; exact hmin_le y x⟩)) hL)

private lemma bumpPsi_bounds_and_holder {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    ∃ (B_psi C_hol : ℝ), 1 ≤ B_psi ∧ 1 ≤ C_hol ∧
      (∀ k ≤ n, ∀ t : ℝ, |iteratedDeriv k (bumpPsi n) t| ≤ B_psi) ∧
      (∀ u v : ℝ, |iteratedDeriv n (bumpPsi n) u - iteratedDeriv n (bumpPsi n) v| ≤
        C_hol * |u - v| ^ α) := by
  have hex : ∀ k ∈ Finset.range (n + 1), ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t : ℝ, |bumpPiece n k t| ≤ M₀ := by
    intro k hk; obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_bumpPiece n k (by simp only [Finset.mem_range] at hk; omega)).continuousOn
    refine ⟨max M₁ 0, le_max_right M₁ 0, fun t ↦ ?_⟩
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simpa only [Real.norm_eq_abs] using (hM₁ t ht).trans (le_max_left M₁ 0)
    · dsimp [bumpPiece]; rw [ite_eq_right ht, abs_zero]; exact le_max_right M₁ 0
  choose M_fn hM_nn hM_bd using hex
  let M_piece : ℝ := ∑ k ∈ (Finset.range (n + 1)).attach, M_fn k.1 k.2
  have hM_piece : ∀ k ≤ n, ∀ t : ℝ, |bumpPiece n k t| ≤ M_piece := fun k hk t ↦
    (hM_bd k (Finset.mem_range.mpr (by omega)) t).trans (Finset.single_le_sum
      (f := fun x : {x // x ∈ Finset.range (n + 1)} ↦ M_fn x.1 x.2)
      (fun x _ ↦ hM_nn x.1 x.2) (Finset.mem_attach _ ⟨k, Finset.mem_range.mpr (by omega)⟩))
  obtain ⟨L_piece, hL_nn, hL_lip⟩ := bumpPiece_lipschitz n
  let C_piece : ℝ := max L_piece (2 * M_piece)
  have hM_nn' : 0 ≤ M_piece := (abs_nonneg _).trans (hM_piece 0 (Nat.zero_le n) 0)
  have hC_nn : 0 ≤ C_piece := le_max_of_le_left hL_nn
  have hpiece_hol : ∀ x y : ℝ, |bumpPiece n n x - bumpPiece n n y| ≤ C_piece * |x - y| ^ α := by
    intro x y; rcases le_or_gt |x - y| 1 with hle | hgt
    · rcases eq_or_ne x y with rfl | hxy
      · simp [Real.zero_rpow hα.ne']
      · have hpow : |x - y| ≤ |x - y| ^ α := (Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hxy)) hle hα1)
        exact (hL_lip x y).trans
          ((mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hpow hC_nn))
    · have hpow : 1 ≤ |x - y| ^ α :=
        (Real.one_rpow α).symm.trans_le (Real.rpow_le_rpow zero_le_one hgt.le hα.le)
      calc _ ≤ |bumpPiece n n x| + |bumpPiece n n y| := abs_sub _ _
        _ ≤ C_piece * 1 := by
            rw [mul_one]; linarith [hM_piece n le_rfl x, hM_piece n le_rfl y,
              le_max_right L_piece (2 * M_piece)]
        _ ≤ C_piece * |x - y| ^ α := mul_le_mul_of_nonneg_left hpow hC_nn
  refine ⟨max 1 ((2 : ℝ) ^ n * (2 * M_piece)), max 1 ((2 : ℝ) ^ (n + 2) * C_piece),
    le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · intro k hk t; rw [iteratedDeriv_bumpPsi_eq n k hk t, abs_mul, abs_pow, abs_of_pos zero_lt_two]
    calc (2 : ℝ) ^ k * |bumpPiece n k (2 * t) - bumpPiece n k (2 * t - 1)|
        ≤ (2 : ℝ) ^ n * (|bumpPiece n k (2 * t)| + |bumpPiece n k (2 * t - 1)|) :=
          mul_le_mul (pow_le_pow_right₀ one_le_two hk) (abs_sub _ _) (abs_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ n * (2 * M_piece) := mul_le_mul_of_nonneg_left
          (by linarith [hM_piece k hk (2 * t), hM_piece k hk (2 * t - 1)]) (by positivity)
      _ ≤ _ := le_max_right _ _
  · intro u v
    rw [iteratedDeriv_bumpPsi_eq n n le_rfl u, iteratedDeriv_bumpPsi_eq n n le_rfl v,
      ← mul_sub, abs_mul, abs_pow, abs_of_pos zero_lt_two]
    rw [show bumpPiece n n (2 * u) - bumpPiece n n (2 * u - 1) -
        (bumpPiece n n (2 * v) - bumpPiece n n (2 * v - 1)) =
      (bumpPiece n n (2 * u) - bumpPiece n n (2 * v)) -
        (bumpPiece n n (2 * u - 1) - bumpPiece n n (2 * v - 1)) by ring]
    have h2α : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
    have harg1 : |(2 * u) - (2 * v)| ^ α = (2 : ℝ) ^ α * |u - v| ^ α := by
      rw [show 2 * u - 2 * v = 2 * (u - v) by ring, abs_mul, abs_of_pos zero_lt_two,
        Real.mul_rpow zero_le_two (abs_nonneg _)]
    have harg2 : |(2 * u - 1) - (2 * v - 1)| ^ α = (2 : ℝ) ^ α * |u - v| ^ α := by
      rw [show (2 * u - 1) - (2 * v - 1) = 2 * (u - v) by ring, abs_mul, abs_of_pos zero_lt_two,
        Real.mul_rpow zero_le_two (abs_nonneg _)]
    calc (2 : ℝ) ^ n * |(bumpPiece n n (2 * u) - bumpPiece n n (2 * v)) -
            (bumpPiece n n (2 * u - 1) - bumpPiece n n (2 * v - 1))|
        ≤ (2 : ℝ) ^ n * (C_piece * |(2 * u) - (2 * v)| ^ α +
            C_piece * |(2 * u - 1) - (2 * v - 1)| ^ α) :=
          mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (hpiece_hol _ _) (hpiece_hol _ _)))
            (by positivity)
      _ = (2 : ℝ) ^ n * (2 * C_piece * ((2 : ℝ) ^ α * |u - v| ^ α)) := by rw [harg1, harg2]; ring
      _ ≤ (2 : ℝ) ^ n * (2 * C_piece * (2 * |u - v| ^ α)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2α
            (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)) (by positivity)
      _ = ((2 : ℝ) ^ (n + 2) * C_piece) * |u - v| ^ α := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma integral_bumpPsi_eq_zero (n : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, bumpPsi n x = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hc := (contDiff_bumpPhi n).continuous
  dsimp only [bumpPsi]
  rw [intervalIntegral.integral_sub (f := fun x ↦ bumpPhi n (2 * x))
    (g := fun x ↦ bumpPhi n (2 * x - 1))
    ((hc.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    ((hc.comp ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable 0 1)]
  have h1 : (∫ x in (0 : ℝ)..1, bumpPhi n (2 * x)) =
      (2 : ℝ)⁻¹ • ∫ u in (0 : ℝ)..2, bumpPhi n u := by
    have := intervalIntegral.integral_comp_mul_left (bumpPhi n) (by norm_num : (2 : ℝ) ≠ 0)
      (a := (0 : ℝ)) (b := 1)
    simpa only [mul_zero, mul_one] using this
  have h2 : (∫ x in (0 : ℝ)..1, bumpPhi n (2 * x - 1)) =
      (2 : ℝ)⁻¹ • ∫ u in (-1 : ℝ)..1, bumpPhi n u := by
    have := intervalIntegral.integral_comp_mul_add (bumpPhi n) (by norm_num : (2 : ℝ) ≠ 0) (-1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, zero_add, mul_one] at this
    simpa only [sub_eq_add_neg, show (2 : ℝ) + -1 = 1 by norm_num] using this
  have h012 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable (μ := volume) 1 2)).symm
  have hm101 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1) 0) (hc.intervalIntegrable (μ := volume) 0 1)).symm
  have hz12 : (∫ u in (1 : ℝ)..2, bumpPhi n u) = 0 :=
    (intervalIntegral.integral_congr (fun u hu ↦ by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
      rw [show bumpPhi n u = bumpPiece n 0 u by simp [bumpPhi, bumpPiece, bumpPoly]]
      exact bumpPiece_eq_zero_of_one_le (Nat.zero_le n) hu.1)).trans
      (intervalIntegral.integral_zero (μ := volume))
  have hzm10 : (∫ u in (-1 : ℝ)..0, bumpPhi n u) = 0 :=
    (intervalIntegral.integral_congr (fun u hu ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
      rw [show bumpPhi n u = bumpPiece n 0 u by simp [bumpPhi, bumpPiece, bumpPoly]]
      exact bumpPiece_eq_zero_of_le_zero (Nat.zero_le n) hu.2)).trans
      (intervalIntegral.integral_zero (μ := volume))
  rw [h1, h2, h012, hm101, hz12, hzm10, add_zero, zero_add, sub_self]

private lemma integral_bumpPsi_sq_pos (n : ℕ) :
    0 < ∫ x in Set.Icc (0 : ℝ) 1, (bumpPsi n x) ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_pos zero_lt_one
    (((contDiff_bumpPsi n).continuous.pow 2).continuousOn) (fun _ _ ↦ sq_nonneg _)
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hval : bumpPsi n (1 / 4) = (1 / 2 : ℝ) ^ (n + 1) * (1 - 1 / 2) ^ (n + 1) := by
    dsimp [bumpPsi, bumpPhi]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩,
      ite_eq_right (by simp only [Set.mem_Icc, not_and_or, not_le]; left; norm_num)]
    norm_num
  rw [hval]; positivity

private lemma integral_Icc_rescaled_of_eq_zero {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : ∀ u ∉ Set.Ioo (0 : ℝ) 1, g u = 0) {m : ℕ} (hm : 1 ≤ m) (k : Fin m) :
    (∫ x in Set.Icc (0 : ℝ) 1, g ((m : ℝ) * x - (k.1 : ℝ))) =
      (m : ℝ)⁻¹ * ∫ u in Set.Icc (0 : ℝ) 1, g u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp := intervalIntegral.integral_comp_mul_add g hm_pos.ne' (-(k.1 : ℝ))
    (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, zero_add, mul_one] at hcomp
  rw [show (fun x ↦ g ((m : ℝ) * x - (k.1 : ℝ))) =
      (fun x ↦ g ((m : ℝ) * x + -(k.1 : ℝ))) from funext fun x ↦ by rw [sub_eq_add_neg],
    hcomp, smul_eq_mul]
  congr 1
  have hk0 : -(k.1 : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k.1)
  have hk_lt : (k.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
  have hk1 : (1 : ℝ) ≤ (m : ℝ) + -(k.1 : ℝ) := by linarith
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-(k.1 : ℝ)) 0)
    (hg.intervalIntegrable (μ := volume) 0 ((m : ℝ) + -(k.1 : ℝ)))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 1)
    (hg.intervalIntegrable (μ := volume) 1 ((m : ℝ) + -(k.1 : ℝ)))).symm
  have hz1 : (∫ u in (-(k.1 : ℝ))..0, g u) = 0 :=
    (intervalIntegral.integral_congr (fun u hu ↦ by
      rw [uIcc_of_le hk0] at hu; exact hsupp u (fun h ↦ not_lt.mpr hu.2 h.1))).trans
      (intervalIntegral.integral_zero (μ := volume))
  have hz2 : (∫ u in (1 : ℝ)..((m : ℝ) + -(k.1 : ℝ)), g u) = 0 :=
    (intervalIntegral.integral_congr (fun u hu ↦ by
      rw [uIcc_of_le hk1] at hu; exact hsupp u (fun h ↦ not_lt.mpr hu.1 h.2))).trans
      (intervalIntegral.integral_zero (μ := volume))
  rw [hsplit1, hsplit2, hz1, hz2, zero_add, add_zero]

private lemma hammingBall_card_le (m : ℕ) :
    ((Finset.univ.filter (fun σ : Fin m → Bool ↦
      (Finset.univ.filter (fun i ↦ σ i = true)).card ≤ m / 8)).card : ℝ) ≤ (3 / 2 : ℝ) ^ m := by
  let w : (Fin m → Bool) → ℕ := fun σ ↦ (Finset.univ.filter (fun i ↦ σ i = true)).card
  let B : Finset (Fin m → Bool) := Finset.univ.filter (fun σ ↦ w σ ≤ m / 8)
  have hsum_one : ∑ σ : Fin m → Bool, (1 / 8 : ℝ) ^ w σ * (7 / 8 : ℝ) ^ (m - w σ) = 1 := by
    have hprod_eq : ∀ σ : Fin m → Bool,
        (∏ i : Fin m, (if σ i = true then (1 / 8 : ℝ) else 7 / 8)) =
          (1 / 8 : ℝ) ^ w σ * (7 / 8 : ℝ) ^ (m - w σ) := by
      intro σ; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]; congr 2
      have hcompl : Finset.univ.filter (fun i : Fin m ↦ ¬ (σ i = true)) =
          Finset.univ \ Finset.univ.filter (fun i : Fin m ↦ σ i = true) := by ext i; simp
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    calc ∑ σ : Fin m → Bool, (1 / 8 : ℝ) ^ w σ * (7 / 8 : ℝ) ^ (m - w σ)
        = ∑ σ ∈ Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset Bool)),
            ∏ i : Fin m, (if σ i = true then (1 / 8 : ℝ) else 7 / 8) := by
          rw [Fintype.piFinset_univ]; exact Finset.sum_congr rfl (fun σ _ ↦ (hprod_eq σ).symm)
      _ = ∏ _ : Fin m, ∑ b ∈ (Finset.univ : Finset Bool),
            (if b = true then (1 / 8 : ℝ) else 7 / 8) :=
          (Finset.prod_univ_sum (fun _ : Fin m ↦ (Finset.univ : Finset Bool))
            (fun _ b ↦ if b = true then (1 / 8 : ℝ) else 7 / 8)).symm
      _ = 1 := by simp; norm_num
  have hcard_le : (B.card : ℝ) * (7 : ℝ) ^ (m - m / 8) ≤ (8 : ℝ) ^ m := by
    have hle : (B.card : ℝ) * ((7 : ℝ) ^ (m - m / 8) / (8 : ℝ) ^ m) ≤ 1 := by
      calc (B.card : ℝ) * ((7 : ℝ) ^ (m - m / 8) / (8 : ℝ) ^ m)
          = ∑ _ ∈ B, ((7 : ℝ) ^ (m - m / 8) / (8 : ℝ) ^ m) := by simp
        _ ≤ ∑ σ ∈ B, (1 / 8 : ℝ) ^ w σ * (7 / 8 : ℝ) ^ (m - w σ) := by
            refine Finset.sum_le_sum (fun σ hσ ↦ ?_)
            have hw : w σ ≤ m / 8 := (Finset.mem_filter.mp hσ).2
            have hw_le_m : w σ ≤ m := (Finset.card_filter_le _ _).trans (by simp)
            rw [div_pow, div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add,
              Nat.add_sub_of_le hw_le_m]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left hw m)) (by positivity)
        _ ≤ ∑ σ : Fin m → Bool, (1 / 8 : ℝ) ^ w σ * (7 / 8 : ℝ) ^ (m - w σ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
        _ = 1 := hsum_one
    rwa [← mul_div_assoc, div_le_one (by positivity)] at hle
  have h16_le : (16 : ℝ) ^ m ≤ (3 : ℝ) ^ m * (7 : ℝ) ^ (m - m / 8) := by
    set q : ℕ := m / 8; set rem : ℕ := m % 8
    have hm_eq : m = 8 * q + rem := (Nat.div_add_mod m 8).symm
    have hsub_eq : 8 * q + rem - q = 7 * q + rem := by omega
    rw [hm_eq, hsub_eq, pow_add, pow_mul, pow_add, pow_mul, pow_add, pow_mul]
    calc ((16 : ℝ) ^ 8) ^ q * (16 : ℝ) ^ rem
        ≤ ((3 : ℝ) ^ 8 * (7 : ℝ) ^ 7) ^ q * ((3 : ℝ) ^ rem * (7 : ℝ) ^ rem) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) q)
            (by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) rem)
            (by positivity) (by positivity)
      _ = ((3 : ℝ) ^ 8) ^ q * (3 : ℝ) ^ rem * (((7 : ℝ) ^ 7) ^ q * (7 : ℝ) ^ rem) := by
          rw [mul_pow]; ring
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc (B.card : ℝ) * (2 : ℝ) ^ m
      ≤ (B.card : ℝ) * ((3 : ℝ) ^ m * (7 : ℝ) ^ (m - m / 8) / (8 : ℝ) ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [le_div_iff₀ (by positivity)]
        have : (2 : ℝ) ^ m * (8 : ℝ) ^ m = (16 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        linarith
    _ = ((B.card : ℝ) * (7 : ℝ) ^ (m - m / 8)) * (3 : ℝ) ^ m / (8 : ℝ) ^ m := by ring
    _ ≤ (8 : ℝ) ^ m * (3 : ℝ) ^ m / (8 : ℝ) ^ m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le (by positivity))
          (by positivity)
    _ = (3 : ℝ) ^ m := by field_simp

private lemma exists_hamming_packing (m : ℕ) :
    ∃ S : Finset (Fin m → Bool),
      (4 / 3 : ℝ) ^ m ≤ (S.card : ℝ) ∧
        ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → m / 8 < (Finset.univ.filter (fun i ↦ σ i ≠ τ i)).card := by
  classical
  let dH : (Fin m → Bool) → (Fin m → Bool) → ℕ :=
    fun σ τ ↦ (Finset.univ.filter (fun i ↦ σ i ≠ τ i)).card
  let good : Finset (Fin m → Bool) → Prop :=
    fun S ↦ ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → m / 8 < dH σ τ
  let ℱ := Finset.univ.powerset.filter good
  obtain ⟨S, hSℱ, hSmax⟩ := Finset.exists_max_image ℱ Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [good]⟩⟩
  have hSgood : good S := (Finset.mem_filter.mp hSℱ).2
  refine ⟨S, ?_, hSgood⟩
  let ball : (Fin m → Bool) → Finset (Fin m → Bool) :=
    fun σ ↦ Finset.univ.filter (fun τ ↦ dH σ τ ≤ m / 8)
  have hball_card : ∀ σ : Fin m → Bool, ((ball σ).card : ℝ) ≤ (3 / 2 : ℝ) ^ m := fun σ ↦ by
    have hbij : (ball σ).card = (Finset.univ.filter (fun τ : Fin m → Bool ↦
        (Finset.univ.filter (fun i ↦ τ i = true)).card ≤ m / 8)).card := by
      refine Finset.card_bij (fun τ _ i ↦ bne (σ i) (τ i)) ?_ ?_ ?_
      · intro τ hτ; simp only [ball, dH, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        convert hτ using 2; ext i; cases h1 : σ i <;> cases h2 : τ i <;> simp [h1, h2]
      · intro τ₁ _ τ₂ _ h; ext i; have hi := congrFun h i
        cases h1 : σ i <;> cases h2 : τ₁ i <;> cases h3 : τ₂ i <;> simp_all
      · intro ρ hρ; refine ⟨fun i ↦ bne (σ i) (ρ i), ?_, ?_⟩
        · simp only [ball, dH, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
          convert hρ using 2; ext i; cases h1 : σ i <;> cases h2 : ρ i <;> simp [h1, h2]
        · ext i; cases h1 : σ i <;> cases h2 : ρ i <;> simp [h1, h2]
    rw [hbij]; exact hammingBall_card_le m
  have huniv_sub : (Finset.univ : Finset (Fin m → Bool)) ⊆ S.biUnion ball := by
    intro τ _; by_contra hnot
    simp only [Finset.mem_biUnion, ball, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists, not_and, not_le] at hnot
    have hτ_not_S : τ ∉ S := fun hτS ↦ by
      have h0 : dH τ τ = 0 := by simp [dH]
      exact absurd (h0 ▸ hnot τ hτS) (Nat.not_lt_zero _)
    have hins_good : good (insert τ S) := by
      intro x hx y hy hxy; rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · have hsymm : dH x y = dH y x := by
          dsimp [dH]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ne_comm
        rw [hsymm]; exact hnot y hy
      · exact hnot x hx
      · exact hSgood x hx y hy hxy
    have hle := hSmax (insert τ S)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hins_good⟩)
    rw [Finset.card_insert_of_notMem hτ_not_S] at hle; omega
  have h2m : (2 : ℝ) ^ m ≤ (S.card : ℝ) * (3 / 2 : ℝ) ^ m := by
    have hc : (((Finset.univ : Finset (Fin m → Bool)).card : ℕ) : ℝ) ≤
        ((∑ σ ∈ S, (ball σ).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card huniv_sub).trans Finset.card_biUnion_le)
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum] at hc
    exact hc.trans ((Finset.sum_le_sum (fun σ _ ↦ hball_card σ)).trans_eq (by simp))
  have hdiv : (2 : ℝ) ^ m / (3 / 2 : ℝ) ^ m = (4 / 3 : ℝ) ^ m := by rw [← div_pow]; norm_num
  rw [← hdiv, div_le_iff₀ (by positivity)]; exact h2m

private noncomputable def waveletFn (n m : ℕ) (r δ₀ : ℝ) (σ : Fin m → Bool) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then
    1 + δ₀ * (m : ℝ) ^ (-r) *
      ∑ k : Fin m, (if σ k then (1 : ℝ) else 0) * bumpPsi n ((m : ℝ) * x - (k.1 : ℝ))
  else 0

private lemma unique_dyadic_interval {m : ℕ} (x : ℝ) {k₁ k₂ : Fin m}
    (h1 : (m : ℝ) * x - (k₁.1 : ℝ) ∈ Set.Ioo 0 1)
    (h2 : (m : ℝ) * x - (k₂.1 : ℝ) ∈ Set.Ioo 0 1) : k₁ = k₂ := by
  ext
  have hk12 : k₁.1 < k₂.1 + 1 :=
    by exact_mod_cast (by linarith [h1.1, h2.2] : (k₁.1 : ℝ) < (k₂.1 : ℝ) + 1)
  have hk21 : k₂.1 < k₁.1 + 1 :=
    by exact_mod_cast (by linarith [h2.1, h1.2] : (k₂.1 : ℝ) < (k₁.1 : ℝ) + 1)
  omega

private lemma sum_indicator_holder_diff {m n : ℕ} {α C_hol : ℝ} (hC : 0 ≤ C_hol)
    (hm : 0 < (m : ℝ)) (σ : Fin m → Bool)
    (hH_hol : ∀ u v : ℝ, |iteratedDeriv n (bumpPsi n) u - iteratedDeriv n (bumpPsi n) v| ≤
      C_hol * |u - v| ^ α) (x y : ℝ) :
    |(∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
        iteratedDeriv n (bumpPsi n) ((m : ℝ) * x - (k.1 : ℝ))) -
      (∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
        iteratedDeriv n (bumpPsi n) ((m : ℝ) * y - (k.1 : ℝ)))| ≤
      2 * C_hol * (m : ℝ) ^ α * |x - y| ^ α := by
  classical
  let A : ℝ → Finset (Fin m) := fun z ↦
    Finset.univ.filter (fun k ↦ (m : ℝ) * z - (k.1 : ℝ) ∈ Set.Ioo 0 1)
  have hA_le : ∀ z : ℝ, (A z).card ≤ 1 := fun z ↦ Finset.card_le_one.mpr
    (fun a ha b hb ↦ unique_dyadic_interval z
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  let S : Finset (Fin m) := A x ∪ A y
  have hS_le : (S.card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_union_le (A x) (A y)).trans (by linarith [hA_le x, hA_le y])
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ S) (fun k _ hkS ↦ by
    have hkx : (m : ℝ) * x - (k.1 : ℝ) ∉ Set.Ioo 0 1 := fun h ↦ hkS (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
    have hky : (m : ℝ) * y - (k.1 : ℝ) ∉ Set.Ioo 0 1 := fun h ↦ hkS (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
    rw [iteratedDeriv_bumpPsi_eq_zero_of_notMem_Ioo le_rfl hkx,
      iteratedDeriv_bumpPsi_eq_zero_of_notMem_Ioo le_rfl hky]; simp)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ S, |(if σ k then (1 : ℝ) else 0) *
          iteratedDeriv n (bumpPsi n) ((m : ℝ) * x - (k.1 : ℝ)) -
        (if σ k then (1 : ℝ) else 0) * iteratedDeriv n (bumpPsi n) ((m : ℝ) * y - (k.1 : ℝ))|
      ≤ ∑ _ ∈ S, C_hol * (m : ℝ) ^ α * |x - y| ^ α := by
        refine Finset.sum_le_sum (fun k _ ↦ ?_); rw [← mul_sub, abs_mul]
        have hb : |(if σ k then (1 : ℝ) else (0 : ℝ))| ≤ 1 := by split_ifs <;> norm_num
        have harg : |((m : ℝ) * x - (k.1 : ℝ)) - ((m : ℝ) * y - (k.1 : ℝ))| ^ α =
            (m : ℝ) ^ α * |x - y| ^ α := by
          rw [show ((m : ℝ) * x - (k.1 : ℝ)) - ((m : ℝ) * y - (k.1 : ℝ)) =
              (m : ℝ) * (x - y) by ring,
            abs_mul, abs_of_pos hm, Real.mul_rpow hm.le (abs_nonneg _)]
        calc _ ≤ 1 * (C_hol * |((m : ℝ) * x - (k.1 : ℝ)) - ((m : ℝ) * y - (k.1 : ℝ))| ^ α) :=
              mul_le_mul hb (hH_hol _ _) (abs_nonneg _) zero_le_one
          _ = C_hol * (m : ℝ) ^ α * |x - y| ^ α := by rw [one_mul, harg]; ring
    _ = (S.card : ℝ) * (C_hol * (m : ℝ) ^ α * |x - y| ^ α) := by simp
    _ ≤ 2 * (C_hol * (m : ℝ) ^ α * |x - y| ^ α) := mul_le_mul_of_nonneg_right hS_le (by positivity)
    _ = 2 * C_hol * (m : ℝ) ^ α * |x - y| ^ α := by ring

private lemma waveletFn_mem_holder {M α lam : ℝ} (hM : 1 < M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (n : ℕ) :
    ∃ δ₀ > 0, ∀ (m : ℕ), 1 ≤ m → ∀ σ : Fin m → Bool,
      waveletFn n m ((n : ℝ) + α) δ₀ σ ∈ holderDensityFnSet M α lam n := by
  obtain ⟨B_psi, C_hol, hB1, hC1, hB_bound, hC_hol⟩ := bumpPsi_bounds_and_holder hα hα1 n
  have hMinv : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
  let margin : ℝ := min (1 - M⁻¹) (M - 1)
  have hmargin : 0 < margin := lt_min (by linarith) (by linarith)
  let δ₀ : ℝ := min (margin / (2 * B_psi)) (lam / (2 * (B_psi + C_hol)))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  refine ⟨δ₀, hδ₀, ?_⟩; intro m hm σ; rw [mem_holderDensityFnSet_iff]
  let r : ℝ := (n : ℝ) + α; have hr : 0 < r := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let F : ℝ → ℝ := fun x ↦
    1 + δ₀ * (m : ℝ) ^ (-r) *
      ∑ k : Fin m, (if σ k then (1 : ℝ) else 0) * bumpPsi n ((m : ℝ) * x - (k.1 : ℝ))
  have hF_cd : ContDiff ℝ n F := contDiff_const.add (contDiff_const.mul (ContDiff.sum
    (fun k _ ↦ contDiff_const.mul ((contDiff_bumpPsi n).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))))
  have hderiv_F : ∀ j ≤ n, ∀ x : ℝ,
      iteratedDeriv j F x =
        (if j = 0 then 1 else 0) + δ₀ * (m : ℝ) ^ (-r + (j : ℝ)) *
          ∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
            iteratedDeriv j (bumpPsi n) ((m : ℝ) * x - (k.1 : ℝ)) := by
    intro j hj x; have hpsi_cd := (contDiff_bumpPsi n).of_le (Nat.cast_le.mpr hj)
    have hsum_d : iteratedDeriv j (fun z : ℝ ↦ ∑ k : Fin m,
        (if σ k then (1 : ℝ) else 0) * bumpPsi n ((m : ℝ) * z - (k.1 : ℝ))) x =
        ∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
          ((m : ℝ) ^ j * iteratedDeriv j (bumpPsi n) ((m : ℝ) * x - (k.1 : ℝ))) := by
      have hterm_cd : ∀ k ∈ (Finset.univ : Finset (Fin m)), ContDiffAt ℝ j
          (fun z : ℝ ↦ (if σ k then (1 : ℝ) else 0) * bumpPsi n ((m : ℝ) * z - (k.1 : ℝ))) x :=
        fun k _ ↦ (contDiff_const.mul (hpsi_cd.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const))).contDiffAt
      rw [iteratedDeriv_fun_sum hterm_cd]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_); rw [iteratedDeriv_const_mul_field]; congr 1
      have hsc_cd := hpsi_cd.comp (contDiff_id.sub (contDiff_const (c := (k.1 : ℝ))))
      exact (congrFun (iteratedDeriv_comp_const_mul
        (f := fun v : ℝ ↦ bumpPsi n (v - (k.1 : ℝ))) hsc_cd (m : ℝ)) x).trans
        (by rw [congrFun (iteratedDeriv_comp_sub_const j (bumpPsi n) (k.1 : ℝ)) ((m : ℝ) * x)])
    cases j with
    | zero => simp [F]
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]; dsimp only [F]
      rw [iteratedDeriv_const_add (Nat.succ_pos d), iteratedDeriv_const_mul_field, hsum_d]
      have hfactor : ∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
            ((m : ℝ) ^ (d + 1) * iteratedDeriv (d + 1) (bumpPsi n) ((m : ℝ) * x - (k.1 : ℝ))) =
          (m : ℝ) ^ (d + 1) * ∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
            iteratedDeriv (d + 1) (bumpPsi n) ((m : ℝ) * x - (k.1 : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ ↦ by ring)
      rw [hfactor, ← mul_assoc, mul_assoc δ₀, ← Real.rpow_natCast (m : ℝ) (d + 1),
        ← Real.rpow_add hm_pos]
  have hsum_bound : ∀ j ≤ n, ∀ x : ℝ,
      |∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
        iteratedDeriv j (bumpPsi n) ((m : ℝ) * x - (k.1 : ℝ))| ≤ B_psi := by
    intro j hj x; by_cases hex : ∃ k : Fin m, (m : ℝ) * x - (k.1 : ℝ) ∈ Set.Ioo 0 1
    · obtain ⟨k₀, hk₀⟩ := hex
      rw [Finset.sum_eq_single k₀ (fun k _ hk_ne ↦ by
        rw [iteratedDeriv_bumpPsi_eq_zero_of_notMem_Ioo hj
          (fun hmem ↦ hk_ne (unique_dyadic_interval x hmem hk₀)), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ k₀) h), abs_mul]
      have hb : |(if σ k₀ then (1 : ℝ) else (0 : ℝ))| ≤ 1 := by split_ifs <;> norm_num
      exact (mul_le_mul hb (hB_bound j hj _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B_psi)
    · push Not at hex
      rw [Finset.sum_eq_zero (fun k _ ↦ by
        rw [iteratedDeriv_bumpPsi_eq_zero_of_notMem_Ioo hj (hex k), mul_zero]), abs_zero]; linarith
  have heq_Icc : Set.EqOn (waveletFn n m r δ₀ σ) F (Set.Icc 0 1) := fun _ hx ↦ ite_eq_left hx
  have hderiv_within : ∀ j ≤ n, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin j (waveletFn n m r δ₀ σ) (Set.Icc 0 1) x = iteratedDeriv j F x :=
    fun j hj x hx ↦ by rw [iteratedDerivWithin_congr heq_Icc hx,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hF_cd.of_le (Nat.cast_le.mpr hj)).contDiffAt) hx]
  refine ⟨fun x hx ↦ ite_eq_right hx, ?_, ?_, hF_cd.contDiffOn.congr heq_Icc, ?_, ?_⟩
  · intro x hx; rw [heq_Icc hx]
    have hmr := Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith : -r ≤ 0)
    have hsb := hsum_bound 0 (Nat.zero_le n) x; simp only [iteratedDeriv_zero] at hsb
    have hpert : |δ₀ * (m : ℝ) ^ (-r) *
        (∑ k : Fin m, (if σ k then (1 : ℝ) else 0) * bumpPsi n ((m : ℝ) * x - (k.1 : ℝ)))| ≤
        margin / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hδ₀, abs_of_pos (Real.rpow_pos_of_pos hm_pos _)]
      calc δ₀ * (m : ℝ) ^ (-r) * |∑ k : Fin m, _|
          ≤ (margin / (2 * B_psi)) * 1 * B_psi :=
            mul_le_mul (mul_le_mul (min_le_left _ _) hmr (by positivity) (by positivity))
              hsb (abs_nonneg _) (by positivity)
        _ = margin / 2 := by field_simp
    rw [abs_le] at hpert; dsimp [F]
    constructor <;> linarith [min_le_left (1 - M⁻¹) (M - 1), min_le_right (1 - M⁻¹) (M - 1)]
  · rw [setIntegral_congr_fun measurableSet_Icc heq_Icc]
    have hpsi_cont := (contDiff_bumpPsi n).continuous
    have hint_k : ∀ k : Fin m,
        (∫ x in Set.Icc (0 : ℝ) 1, bumpPsi n ((m : ℝ) * x - (k.1 : ℝ))) = 0 := fun k ↦ by
      rw [integral_Icc_rescaled_of_eq_zero hpsi_cont
        (fun u hu ↦ by simpa using iteratedDeriv_bumpPsi_eq_zero_of_notMem_Ioo (Nat.zero_le n) hu)
        hm k, integral_bumpPsi_eq_zero n, mul_zero]
    have hint_term : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        IntegrableOn (fun a : ℝ ↦
          (if σ k then (1 : ℝ) else 0) * bumpPsi n ((m : ℝ) * a - (k.1 : ℝ))) (Set.Icc 0 1) :=
      fun k _ ↦ (continuous_const.mul (hpsi_cont.comp
        ((continuous_const.mul continuous_id).sub continuous_const))).integrableOn_Icc
    dsimp [F]; rw [integral_add (integrableOn_const (by simp))
      ((MeasureTheory.integrable_finsetSum _ hint_term).const_mul _), integral_const_mul,
      MeasureTheory.integral_finsetSum _ hint_term,
      Finset.sum_eq_zero (fun k _ ↦ by rw [integral_const_mul, hint_k k, mul_zero]),
      mul_zero, add_zero]
    simp
  · intro j hj1 hjn x hx
    rw [hderiv_within j hjn x hx, hderiv_F j hjn x, ite_eq_right (by omega), zero_add,
      abs_mul, abs_mul, abs_of_pos hδ₀, abs_of_pos (Real.rpow_pos_of_pos hm_pos _)]
    have hexp_le : (m : ℝ) ^ (-r + (j : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm_ge1
      (by have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hjn; dsimp [r]; linarith)
    calc δ₀ * (m : ℝ) ^ (-r + (j : ℝ)) * |∑ k : Fin m, _|
        ≤ (lam / (2 * (B_psi + C_hol))) * 1 * B_psi :=
          mul_le_mul (mul_le_mul (min_le_right _ _) hexp_le (by positivity) (by positivity))
            (hsum_bound j hjn x) (abs_nonneg _) (by positivity)
      _ ≤ lam := by
          have : lam / (2 * (B_psi + C_hol)) * 1 * B_psi ≤ lam / 2 := by
            rw [mul_one, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
          linarith
  · intro x hx y hy; rw [hderiv_within n le_rfl x hx, hderiv_within n le_rfl y hy,
      hderiv_F n le_rfl x, hderiv_F n le_rfl y]
    let D_sum : ℝ :=
      (∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
        iteratedDeriv n (bumpPsi n) ((m : ℝ) * x - (k.1 : ℝ))) -
      (∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
        iteratedDeriv n (bumpPsi n) ((m : ℝ) * y - (k.1 : ℝ)))
    have hsub_const : ((if n = 0 then (1 : ℝ) else 0) +
          δ₀ * (m : ℝ) ^ (-r + (n : ℝ)) * ∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
            iteratedDeriv n (bumpPsi n) ((m : ℝ) * x - (k.1 : ℝ))) -
        ((if n = 0 then (1 : ℝ) else 0) +
          δ₀ * (m : ℝ) ^ (-r + (n : ℝ)) * ∑ k : Fin m, (if σ k then (1 : ℝ) else 0) *
            iteratedDeriv n (bumpPsi n) ((m : ℝ) * y - (k.1 : ℝ))) =
        δ₀ * (m : ℝ) ^ (-α) * D_sum := by
      dsimp only [D_sum]
      rw [add_sub_add_left_eq_sub, show -r + (n : ℝ) = -α by dsimp [r]; ring, ← mul_sub]
    rw [hsub_const, abs_mul, abs_mul, abs_of_pos hδ₀,
      abs_of_pos (Real.rpow_pos_of_pos hm_pos _)]
    have hcancel : (m : ℝ) ^ (-α) * (m : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero]
    calc δ₀ * (m : ℝ) ^ (-α) * |D_sum|
        ≤ δ₀ * (m : ℝ) ^ (-α) * (2 * C_hol * (m : ℝ) ^ α * |x - y| ^ α) :=
          mul_le_mul_of_nonneg_left (sum_indicator_holder_diff (by positivity) hm_pos σ hC_hol x y)
            (by positivity)
      _ = δ₀ * (2 * C_hol) * |x - y| ^ α := by
          calc _ = δ₀ * (2 * C_hol) * ((m : ℝ) ^ (-α) * (m : ℝ) ^ α) * |x - y| ^ α := by ring
            _ = _ := by rw [hcancel, mul_one]
      _ ≤ (lam / (2 * (B_psi + C_hol)) * (2 * C_hol)) * |x - y| ^ α :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
            (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ lam * |x - y| ^ α := by
          have hfrac : lam / (2 * (B_psi + C_hol)) * (2 * C_hol) ≤ lam := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
          exact mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg (abs_nonneg _) _)

private lemma waveletFn_l2_dist_ge {n m : ℕ} (hm : 1 ≤ m) {r δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {σ τ : Fin m → Bool} (hsep : m / 8 < (Finset.univ.filter (fun i ↦ σ i ≠ τ i)).card) :
    δ₀ * Real.sqrt ((∫ u in Set.Icc (0 : ℝ) 1, (bumpPsi n u) ^ 2) / 8) * (m : ℝ) ^ (-r) ≤
      l2IntervalDist (waveletFn n m r δ₀ σ) (waveletFn n m r δ₀ τ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpsi_cont := (contDiff_bumpPsi n).continuous
  have hpsi0 : ∀ u ∉ Set.Ioo (0 : ℝ) 1, bumpPsi n u = 0 := fun u hu ↦ by
    simpa only [iteratedDeriv_zero] using
      iteratedDeriv_bumpPsi_eq_zero_of_notMem_Ioo (Nat.zero_le n) hu
  have hsq_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (waveletFn n m r δ₀ σ x - waveletFn n m r δ₀ τ x) ^ 2 =
        δ₀ ^ 2 * (m : ℝ) ^ (-2 * r) *
          ∑ k : Fin m, (if σ k ≠ τ k then (1 : ℝ) else 0) *
            (bumpPsi n ((m : ℝ) * x - (k.1 : ℝ))) ^ 2 := by
    intro x hx; dsimp [waveletFn]; rw [ite_eq_left hx, ite_eq_left hx]
    have hdiff : (1 + δ₀ * (m : ℝ) ^ (-r) *
          ∑ k : Fin m, (if σ k then (1 : ℝ) else 0) * bumpPsi n ((m : ℝ) * x - (k.1 : ℝ))) -
        (1 + δ₀ * (m : ℝ) ^ (-r) *
          ∑ k : Fin m, (if τ k then (1 : ℝ) else 0) * bumpPsi n ((m : ℝ) * x - (k.1 : ℝ))) =
        δ₀ * (m : ℝ) ^ (-r) * ∑ k : Fin m,
          ((if σ k then (1 : ℝ) else 0) - (if τ k then (1 : ℝ) else 0)) *
            bumpPsi n ((m : ℝ) * x - (k.1 : ℝ)) := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]; congr 2; ext k; ring
    rw [hdiff, mul_pow, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (-r)) 2,
      ← Real.rpow_mul hm_pos.le, show -r * ((2 : ℕ) : ℝ) = -2 * r by push_cast; ring]
    congr 1
    by_cases hex : ∃ k₀ : Fin m, (m : ℝ) * x - (k₀.1 : ℝ) ∈ Set.Ioo 0 1
    · obtain ⟨k₀, hk₀⟩ := hex
      rw [Finset.sum_eq_single k₀ (fun k _ hk_ne ↦ by
        rw [hpsi0 _ (fun h ↦ hk_ne (unique_dyadic_interval x h hk₀)), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ k₀) h),
        Finset.sum_eq_single k₀ (fun k _ hk_ne ↦ by
        rw [hpsi0 _ (fun h ↦ hk_ne (unique_dyadic_interval x h hk₀))]; simp)
        (fun h ↦ absurd (Finset.mem_univ k₀) h), mul_pow]
      congr 1; cases hσ : σ k₀ <;> cases hτ : τ k₀ <;> simp
    · push Not at hex
      rw [Finset.sum_eq_zero (fun k _ ↦ by rw [hpsi0 _ (hex k), mul_zero]),
        Finset.sum_eq_zero (fun k _ ↦ by rw [hpsi0 _ (hex k)]; simp), sq, zero_mul]
  let I_psi : ℝ := ∫ u in Set.Icc (0 : ℝ) 1, (bumpPsi n u) ^ 2
  have hI_pos : 0 < I_psi := integral_bumpPsi_sq_pos n
  have hint_k : ∀ k : Fin m,
      (∫ x in Set.Icc (0 : ℝ) 1, (bumpPsi n ((m : ℝ) * x - (k.1 : ℝ))) ^ 2) =
        (m : ℝ)⁻¹ * I_psi := fun k ↦
    integral_Icc_rescaled_of_eq_zero (hpsi_cont.pow 2)
      (fun u hu ↦ by dsimp only [Pi.pow_apply]; rw [hpsi0 u hu]; simp) hm k
  have hint_total : (∫ x in Set.Icc (0 : ℝ) 1,
      (waveletFn n m r δ₀ σ x - waveletFn n m r δ₀ τ x) ^ 2) =
      δ₀ ^ 2 * (m : ℝ) ^ (-2 * r) * (m : ℝ)⁻¹ * I_psi *
        ((Finset.univ.filter (fun i ↦ σ i ≠ τ i)).card : ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Icc hsq_eq, integral_const_mul, integral_finsetSum]
    · have hsum_eq : (∑ k : Fin m, ∫ x in Set.Icc (0 : ℝ) 1,
          (if σ k ≠ τ k then (1 : ℝ) else 0) * (bumpPsi n ((m : ℝ) * x - (k.1 : ℝ))) ^ 2) =
          ((Finset.univ.filter (fun i ↦ σ i ≠ τ i)).card : ℝ) * ((m : ℝ)⁻¹ * I_psi) := by
        calc ∑ k : Fin m, ∫ x in Set.Icc (0 : ℝ) 1,
              (if σ k ≠ τ k then (1 : ℝ) else 0) * (bumpPsi n ((m : ℝ) * x - (k.1 : ℝ))) ^ 2
            = (∑ k : Fin m, (if σ k ≠ τ k then (1 : ℝ) else 0)) * ((m : ℝ)⁻¹ * I_psi) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun k _ ↦ by rw [integral_const_mul, hint_k k])
          _ = ((Finset.univ.filter (fun i ↦ σ i ≠ τ i)).card : ℝ) * ((m : ℝ)⁻¹ * I_psi) := by
              simp [Finset.sum_ite]
      rw [hsum_eq]; ring
    · intro k _; exact (continuous_const.mul ((hpsi_cont.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).pow 2)).integrableOn_Icc
  have hd_ge : (m : ℝ) / 8 ≤ ((Finset.univ.filter (fun i ↦ σ i ≠ τ i)).card : ℝ) := by
    have hnat : m < 8 * (Finset.univ.filter (fun i ↦ σ i ≠ τ i)).card := by
      have := Nat.lt_mul_div_succ m (by norm_num : 0 < 8); omega
    have hreal : (m : ℝ) < 8 * ((Finset.univ.filter (fun i ↦ σ i ≠ τ i)).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hsq_ge : (δ₀ * Real.sqrt (I_psi / 8) * (m : ℝ) ^ (-r)) ^ 2 ≤
      ∫ x in Set.Icc (0 : ℝ) 1, (waveletFn n m r δ₀ σ x - waveletFn n m r δ₀ τ x) ^ 2 := by
    rw [hint_total]
    have hmr_sq : ((m : ℝ) ^ (-r)) ^ 2 = (m : ℝ) ^ (-2 * r) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (-r)) 2, ← Real.rpow_mul hm_pos.le]; ring_nf
    calc (δ₀ * Real.sqrt (I_psi / 8) * (m : ℝ) ^ (-r)) ^ 2
        = δ₀ ^ 2 * (m : ℝ) ^ (-2 * r) * (m : ℝ)⁻¹ * I_psi * ((m : ℝ) / 8) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hmr_sq]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd_ge (by positivity)
  rw [l2IntervalDist_def]
  exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_ge)

/-- Constructive Kolmogorov–Tikhomirov / Lorentz $L^2([0, 1])$ metric entropy lower bound:
for `1 < M`, `0 < α ≤ 1`, `0 < lam`, and `n : ℕ`, there exist `g > 0` and `ε₀ > 0` such that
$g \varepsilon^{-1 / (n + \alpha)} \le \log N_2(\varepsilon)$ for all `0 < ε < ε₀`. -/
theorem l2CoveringNumber_holder_lower {M α lam : ℝ} (hM : 1 < M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (n : ℕ) :
    ∃ g > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      g * ε ^ (-(1 / ((n : ℝ) + α))) ≤
        Real.log ((l2CoveringNumber ε (holderDensityFnSet M α lam n)).toNat : ℝ) := by
  classical
  let r : ℝ := (n : ℝ) + α; have hr : 0 < r := by positivity
  obtain ⟨δ₀, hδ₀, hmem_wav⟩ := waveletFn_mem_holder hM hα hα1 hlam n
  let I_psi : ℝ := ∫ u in Set.Icc (0 : ℝ) 1, (bumpPsi n u) ^ 2
  have hI_pos : 0 < I_psi := integral_bumpPsi_sq_pos n
  let c₀ : ℝ := δ₀ * Real.sqrt (I_psi / 8); have hc₀ : 0 < c₀ := by positivity
  let ε₀ : ℝ := c₀ / 3; have hε₀ : 0 < ε₀ := by positivity
  let g : ℝ := (Real.log (4 / 3) / 2) * ε₀ ^ (1 / r)
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨g, by positivity, ε₀, hε₀, ?_⟩; intro ε hε hε_lt
  let X : ℝ := (ε₀ / ε) ^ (1 / r)
  have hX_gt : 1 < X := Real.one_lt_rpow ((one_lt_div hε).mpr hε_lt) (by positivity)
  let m : ℕ := Nat.floor X
  have hm_ge1 : 1 ≤ m := Nat.floor_pos.mpr hX_gt.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  obtain ⟨S, hS_card, hS_sep⟩ := exists_hamming_packing m
  let P : Finset (ℝ → ℝ) := S.image (waveletFn n m r δ₀)
  have hP_inj : Set.InjOn (waveletFn n m r δ₀) (S : Set (Fin m → Bool)) := by
    intro σ hσ τ hτ heq; by_contra hne
    have hdist := waveletFn_l2_dist_ge (n := n) (r := r) hm_ge1 hδ₀ (hS_sep σ hσ τ hτ hne)
    rw [heq, l2IntervalDist_self] at hdist
    linarith [(by positivity : 0 < c₀ * (m : ℝ) ^ (-r))]
  have h3ε_le : 3 * ε ≤ c₀ * (m : ℝ) ^ (-r) := by
    have hmr_le : (m : ℝ) ^ r ≤ ε₀ / ε :=
      (Real.rpow_le_rpow hm_pos.le (Nat.floor_le (by positivity)) hr.le).trans_eq
        (by
          dsimp [X]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one])
    have hinv : ε / ε₀ ≤ (m : ℝ) ^ (-r) := by
      rw [Real.rpow_neg hm_pos.le, ← one_div, le_div_iff₀ (by positivity)]
      calc (ε / ε₀) * (m : ℝ) ^ r ≤ (ε / ε₀) * (ε₀ / ε) :=
            mul_le_mul_of_nonneg_left hmr_le (by positivity)
        _ = 1 := by field_simp
    calc 3 * ε = c₀ * (ε / ε₀) := by dsimp [ε₀]; field_simp
      _ ≤ c₀ * (m : ℝ) ^ (-r) := mul_le_mul_of_nonneg_left hinv hc₀.le
  have hP_sep : ∀ f₁ ∈ (P : Set (ℝ → ℝ)), ∀ f₂ ∈ (P : Set (ℝ → ℝ)), f₁ ≠ f₂ →
      3 * ε ≤ l2IntervalDist f₁ f₂ := by
    intro f₁ hf₁ f₂ hf₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hf₁) with ⟨σ, hσ, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hf₂) with ⟨τ, hτ, rfl⟩
    exact h3ε_le.trans (waveletFn_l2_dist_ge (n := n) (r := r) hm_ge1 hδ₀
      (hS_sep σ hσ τ hτ (fun h ↦ hne (congrArg _ h))))
  have hpack_le : (P.card : ℕ∞) ≤ l2CoveringNumber ε (holderDensityFnSet M α lam n) := by
    calc (P.card : ℕ∞) = (P : Set (ℝ → ℝ)).encard := (Set.encard_coe_eq_coe_finsetCard P).symm
      _ ≤ l2PackingNumber (3 * ε) (holderDensityFnSet M α lam n) :=
          le_iSup₂_of_le (P : Set (ℝ → ℝ)) (fun f hf ↦ by
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hf) with ⟨σ, _, rfl⟩
            exact hmem_wav m hm_ge1 σ) (le_iSup_of_le hP_sep le_rfl)
      _ ≤ l2CoveringNumber ε (holderDensityFnSet M α lam n) :=
          l2PackingNumber_three_mul_le_l2CoveringNumber
            (fun _ hf ↦ memLp_of_isHolderDensityFn hf) hε
  have hne_top := l2CoveringNumber_holder_ne_top (M := M) hM.le hα hα1 hlam.le n hε
  set N : ℕ := (l2CoveringNumber ε (holderDensityFnSet M α lam n)).toNat
  have hP_le_N : P.card ≤ N := Nat.cast_le.mp (by
    dsimp only [N]; rw [ENat.natCast_toNat hne_top]; exact hpack_le)
  have hS_eq_P : (S.card : ℝ) = (P.card : ℝ) := by
    exact_mod_cast (Finset.card_image_of_injOn hP_inj).symm
  have h43_le_N : (4 / 3 : ℝ) ^ m ≤ (N : ℝ) :=
    hS_card.trans ((hS_eq_P).trans_le (Nat.cast_le.mpr hP_le_N))
  have hX_lt : X < 2 * (m : ℝ) := by
    have h1 : X < (Nat.floor X : ℝ) + 1 := Nat.lt_floor_add_one X
    change X < (m : ℝ) + 1 at h1
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    linarith
  have hX_eq : X = ε₀ ^ (1 / r) * ε ^ (-(1 / r)) := by
    dsimp only [X]; rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hε.le),
      Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
  calc g * ε ^ (-(1 / r))
      = (ε₀ ^ (1 / r) * ε ^ (-(1 / r)) / 2) * Real.log (4 / 3) := by dsimp [g]; ring
    _ ≤ (m : ℝ) * Real.log (4 / 3) :=
        mul_le_mul_of_nonneg_right (by rw [← hX_eq]; linarith) hlog43.le
    _ = Real.log ((4 / 3 : ℝ) ^ m) := (Real.log_pow _ _).symm
    _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h43_le_N

end LowerBound

end Papers.arxiv_2408_14949
