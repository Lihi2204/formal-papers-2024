module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, "When big data
   actually are low-rank, or entrywise approximation of certain function-generated matrices",
   arXiv:2407.03250, https://arxiv.org/abs/2407.03250, DOI: https://doi.org/10.1137/24M1687133.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.Probability.Concentration.GaussianBilinearCompression
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2407_03250.Defs
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multivariate Taylor Approximation and Udell–Townsend Rank Bounds

This module formalizes Appendix A, Examples 1.1 and 1.2, Eq. (1.1), Lemma 2.2, Theorem 2.1,
and Theorem 2.3 (together with its proof in Appendix B) from `arXiv:2407.03250` (*When big data
actually are low-rank, or entrywise approximation of certain function-generated matrices* by
Stanislav Budzinskiy), proved entirely from standard Lean axioms:

* Multi-index partial derivatives `multiPartialDeriv`, bridges to `TauCeti.coordinateDeriv` and
  local eventually-equal functions, unit balls `unitInterval` and `unitEuclideanBall`, guarded
  supremum norms `supAbsOn`, `linfNormOnBall1`, and `linfNormOnBallM`, and multivariate Taylor
  polynomials with Lagrange remainder (`taylor_lagrange_remainder_multi`).
* Example 1.1 (`example_1d_*`): 1D Taylor approximation and exponential Stirling rank bounds.
* Example 1.2 & Eq. (1.1) (`example_multi_dimensions_*`, `analytical_rank_bound_ineq`):
  multivariate Taylor approximation, combinatorial rank count $\binom{m + \rho - 1}{m}$, and
  exponential upper estimates.
* Udell–Townsend bounds: Lemma 2.2 (`lemma_ut`), Theorem 2.1 (`theorem_ut`), and Theorem 2.3
  (`theorem_ut_tighter`).
-/

public section

namespace Papers.arxiv_2407_03250

open scoped ContDiff Matrix

namespace ContDiffCompactMap
/-- Canonical coordinate word repeating each index $i \in \mathrm{Fin}\, m$ exactly $\gamma_i$
times. -/
def wordOfMultiIndex {m : ℕ} (γ : MultiIndex m) : List (Fin m) :=
  (List.finRange m).flatMap fun i ↦ List.replicate (γ i) i
/-- Definitional characterization of `ContDiffCompactMap.wordOfMultiIndex`. -/
theorem wordOfMultiIndex_def {m : ℕ} (γ : MultiIndex m) :
    wordOfMultiIndex γ = (List.finRange m).flatMap fun i ↦ List.replicate (γ i) i := by rfl
/-- The length of `ContDiffCompactMap.wordOfMultiIndex γ` equals `∑ i, γ i`. -/
theorem length_wordOfMultiIndex {m : ℕ} (γ : MultiIndex m) :
    (wordOfMultiIndex γ).length = ∑ i, γ i := by
  rw [wordOfMultiIndex, List.length_flatMap, Fin.sum_univ_def]; simp
end ContDiffCompactMap

/-! ### Domains, Bounded Supremum Norms, and Multi-Index Finsets -/

/-- The open unit interval $\mathbb{B}_1 = (-1, 1) \subset \mathbb{R}$. -/
def unitInterval : Set ℝ := Set.Ioo (-1 : ℝ) 1

/-- Definitional characterization of `unitInterval`. -/
theorem unitInterval_def : unitInterval = Set.Ioo (-1 : ℝ) 1 := by rfl

/-- Membership characterization for `unitInterval`. -/
@[simp, grind =]
theorem mem_unitInterval_iff (x : ℝ) : x ∈ unitInterval ↔ -1 < x ∧ x < 1 := by rfl

/-- Zero belongs to `unitInterval`. -/
theorem zero_mem_unitInterval : (0 : ℝ) ∈ unitInterval := by simp

/-- `unitInterval` is convex. -/
theorem convex_unitInterval : Convex ℝ unitInterval := unitInterval_def ▸ convex_Ioo (-1 : ℝ) 1

/-- `unitInterval` is open. -/
theorem isOpen_unitInterval : IsOpen unitInterval := unitInterval_def ▸ isOpen_Ioo

/-- Absolute value bound $|y| < 1$ for $y \in \mathbb{B}_1$. -/
theorem abs_lt_one_of_mem_unitInterval {y : ℝ} (hy : y ∈ unitInterval) : |y| < 1 :=
  abs_lt.mpr ((mem_unitInterval_iff y).mp hy)

/-- The open unit Euclidean ball $\mathbb{B}_m = \{x \in \mathbb{R}^m : \|x\|_2 < 1\}$. -/
noncomputable def unitEuclideanBall (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1

/-- Definitional characterization of `unitEuclideanBall`. -/
theorem unitEuclideanBall_def (m : ℕ) :
    unitEuclideanBall m = Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by rfl

/-- Membership characterization for `unitEuclideanBall`. -/
@[simp, grind =]
theorem mem_unitEuclideanBall_iff {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ unitEuclideanBall m ↔ ‖x‖ < 1 := by
  rw [unitEuclideanBall_def, Metric.mem_ball, dist_zero_right]

/-- Zero belongs to `unitEuclideanBall m`. -/
theorem zero_mem_unitEuclideanBall (m : ℕ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ unitEuclideanBall m := by simp

/-- `unitEuclideanBall m` is convex. -/
theorem convex_unitEuclideanBall (m : ℕ) : Convex ℝ (unitEuclideanBall m) :=
  unitEuclideanBall_def m ▸ convex_ball 0 1

/-- `unitEuclideanBall m` is open. -/
theorem isOpen_unitEuclideanBall (m : ℕ) : IsOpen (unitEuclideanBall m) :=
  unitEuclideanBall_def m ▸ Metric.isOpen_ball

/-- Coordinatewise bound $|y_j| \le 1$ for $y \in \mathbb{B}_m$. -/
theorem abs_apply_le_one_of_mem_unitEuclideanBall {m : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ unitEuclideanBall m) (j : Fin m) : |y.ofLp j| ≤ 1 :=
  (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y j).trans ((mem_unitEuclideanBall_iff y).mp hy).le

/-- Monomial bound $|y^\gamma| \le 1$ for $y \in \mathbb{B}_m$. -/
theorem abs_monomial_le_one_of_mem_unitEuclideanBall {m : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ unitEuclideanBall m) (γ : MultiIndex m) : |MultiIndex.monomial y.ofLp γ| ≤ 1 := by
  rw [MultiIndex.monomial_def, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_apply_le_one_of_mem_unitEuclideanBall hy j)

/-- Essential supremum norm $\sup_{z \in S} |g(z)|$ on a set $S$. -/
noncomputable def supAbsOn {α : Type*} (S : Set α) (g : α → ℝ) : ℝ := sSup ((fun z ↦ |g z|) '' S)

/-- Definitional characterization of `supAbsOn`. -/
theorem supAbsOn_def {α : Type*} (S : Set α) (g : α → ℝ) :
    supAbsOn S g = sSup ((fun z ↦ |g z|) '' S) := by rfl

/-- Nonnegativity of `supAbsOn` on a nonempty set with bounded values. -/
theorem supAbsOn_nonneg {α : Type*} {S : Set α} (hS : S.Nonempty) {g : α → ℝ}
    (hbdd : ∃ B : ℝ, ∀ z ∈ S, |g z| ≤ B) : 0 ≤ supAbsOn S g :=
  let ⟨z₀, hz₀⟩ := hS; let ⟨B, hB⟩ := hbdd
  (abs_nonneg (g z₀)).trans (le_csSup ⟨B, fun _ ⟨z, hz, r⟩ ↦ r ▸ hB z hz⟩ ⟨z₀, hz₀, rfl⟩)

/-- Pointwise domination $|g(z)| \le \mathrm{supAbsOn}\, S\, g$ under boundedness. -/
theorem abs_le_supAbsOn {α : Type*} {S : Set α} {g : α → ℝ}
    (hbdd : ∃ B : ℝ, ∀ z ∈ S, |g z| ≤ B) {z : α} (hz : z ∈ S) : |g z| ≤ supAbsOn S g :=
  let ⟨B, hB⟩ := hbdd; le_csSup ⟨B, fun _ ⟨w, hw, r⟩ ↦ r ▸ hB w hw⟩ ⟨z, hz, rfl⟩

/-- Upper bound on `supAbsOn` from a uniform pointwise bound on a nonempty set. -/
theorem supAbsOn_le {α : Type*} {S : Set α} (hS : S.Nonempty) {g : α → ℝ} {B : ℝ}
    (hB : ∀ z ∈ S, |g z| ≤ B) : supAbsOn S g ≤ B :=
  let ⟨z₀, hz₀⟩ := hS; csSup_le ⟨|g z₀|, z₀, hz₀, rfl⟩ fun _ ⟨z, hz, r⟩ ↦ r ▸ hB z hz

/-- The $L^\infty(\mathbb{B}_1^2)$ norm $\|f\|_{L^\infty((-1,1)^2)}$ of a bivariate function. -/
noncomputable def linfNormOnBall1 (f : ℝ → ℝ → ℝ) : ℝ :=
  supAbsOn (unitInterval ×ˢ unitInterval) (Function.uncurry f)

/-- Definitional characterization of `linfNormOnBall1`. -/
theorem linfNormOnBall1_def (f : ℝ → ℝ → ℝ) :
    linfNormOnBall1 f = supAbsOn (unitInterval ×ˢ unitInterval) (Function.uncurry f) := by rfl

/-- Nonnegativity of `linfNormOnBall1` for bounded functions on $\mathbb{B}_1^2$. -/
theorem linfNormOnBall1_nonneg {f : ℝ → ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x y| ≤ B) :
    0 ≤ linfNormOnBall1 f :=
  let ⟨B, hB⟩ := hbdd; supAbsOn_nonneg
    ⟨(0, 0), Set.mk_mem_prod zero_mem_unitInterval zero_mem_unitInterval⟩
    ⟨B, fun _ hp ↦ hB _ hp.1 _ hp.2⟩

/-- Pointwise bound $|f(x, y)| \le \|f\|_{L^\infty(\mathbb{B}_1^2)}$ for bounded functions. -/
theorem abs_le_linfNormOnBall1 {f : ℝ → ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x y| ≤ B)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) : |f x y| ≤ linfNormOnBall1 f :=
  let ⟨B, hB⟩ := hbdd; abs_le_supAbsOn (S := unitInterval ×ˢ unitInterval)
    (g := Function.uncurry f) ⟨B, fun _ hp ↦ hB _ hp.1 _ hp.2⟩ (Set.mk_mem_prod hx hy)

/-- Strict positivity of `linfNormOnBall1` when $f$ does not vanish identically on
$\mathbb{B}_1^2$. -/
theorem linfNormOnBall1_pos_of_ne_zero {f : ℝ → ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x y| ≤ B)
    (hne : ∃ x ∈ unitInterval, ∃ y ∈ unitInterval, f x y ≠ 0) : 0 < linfNormOnBall1 f :=
  let ⟨_, hx, _, hy, hne⟩ := hne
  lt_of_lt_of_le (abs_pos.mpr hne) (abs_le_linfNormOnBall1 hbdd hx hy)

/-- The $L^\infty(\mathbb{B}_m^2)$ norm $\|f\|_{L^\infty(\mathbb{B}_m^2)}$ of a bivariate function
on the $m$-dimensional Euclidean unit ball. -/
noncomputable def linfNormOnBallM {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) : ℝ :=
  supAbsOn (unitEuclideanBall m ×ˢ unitEuclideanBall m) (Function.uncurry f)

/-- Definitional characterization of `linfNormOnBallM`. -/
theorem linfNormOnBallM_def {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) :
    linfNormOnBallM f =
      supAbsOn (unitEuclideanBall m ×ˢ unitEuclideanBall m) (Function.uncurry f) := by rfl

/-- Nonnegativity of `linfNormOnBallM` for bounded functions on $\mathbb{B}_m^2$. -/
theorem linfNormOnBallM_nonneg {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B) :
    0 ≤ linfNormOnBallM f :=
  let ⟨B, hB⟩ := hbdd; supAbsOn_nonneg
    ⟨(0, 0), Set.mk_mem_prod (zero_mem_unitEuclideanBall m) (zero_mem_unitEuclideanBall m)⟩
    ⟨B, fun _ hp ↦ hB _ hp.1 _ hp.2⟩

/-- Pointwise bound $|f(x, y)| \le \|f\|_{L^\infty(\mathbb{B}_m^2)}$ for bounded functions. -/
theorem abs_le_linfNormOnBallM {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ unitEuclideanBall m)
    (hy : y ∈ unitEuclideanBall m) : |f x y| ≤ linfNormOnBallM f :=
  let ⟨B, hB⟩ := hbdd; abs_le_supAbsOn (S := unitEuclideanBall m ×ˢ unitEuclideanBall m)
    (g := Function.uncurry f) ⟨B, fun _ hp ↦ hB _ hp.1 _ hp.2⟩ (Set.mk_mem_prod hx hy)

/-- Strict positivity of `linfNormOnBallM` when $f$ does not vanish identically on
$\mathbb{B}_m^2$. -/
theorem linfNormOnBallM_pos_of_ne_zero {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hne : ∃ x ∈ unitEuclideanBall m, ∃ y ∈ unitEuclideanBall m, f x y ≠ 0) :
    0 < linfNormOnBallM f :=
  let ⟨_, hx, _, hy, hne⟩ := hne
  lt_of_lt_of_le (abs_pos.mpr hne) (abs_le_linfNormOnBallM hbdd hx hy)

/-- The finite set $\{\gamma \in \mathbb{N}_0^m : |\gamma| < \rho\}$. -/
def multiIndexLtFinset (m ρ : ℕ) : Finset (MultiIndex m) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range ρ).filter (MultiIndex.degree · < ρ)

/-- Definitional characterization of `multiIndexLtFinset`. -/
theorem multiIndexLtFinset_def (m ρ : ℕ) : multiIndexLtFinset m ρ =
    (Fintype.piFinset fun _ : Fin m ↦ Finset.range ρ).filter (MultiIndex.degree · < ρ) := by
  rfl

/-- Membership characterization for `multiIndexLtFinset`. -/
@[simp, grind =]
theorem mem_multiIndexLtFinset_iff {m ρ : ℕ} {γ : MultiIndex m} :
    γ ∈ multiIndexLtFinset m ρ ↔ γ.degree < ρ := by
  rw [multiIndexLtFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨fun i ↦ Finset.mem_range.mpr (lt_of_le_of_lt (MultiIndex.apply_le_degree γ i) h), h⟩⟩

/-- `multiIndexLtFinset m 0` is empty. -/
@[simp]
theorem multiIndexLtFinset_zero (m : ℕ) : multiIndexLtFinset m 0 = ∅ := by ext; simp

/-- The finite set $\{\gamma \in \mathbb{N}_0^m : |\gamma| = \rho\}$. -/
def multiIndexEqFinset (m ρ : ℕ) : Finset (MultiIndex m) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (ρ + 1)).filter (MultiIndex.degree · = ρ)

/-- Definitional characterization of `multiIndexEqFinset`. -/
theorem multiIndexEqFinset_def (m ρ : ℕ) :
    multiIndexEqFinset m ρ = (Fintype.piFinset fun _ : Fin m ↦ Finset.range (ρ + 1)).filter
      fun γ : MultiIndex m ↦ MultiIndex.degree γ = ρ := by rfl

/-- Membership characterization for `multiIndexEqFinset`. -/
@[simp, grind =]
theorem mem_multiIndexEqFinset_iff {m ρ : ℕ} {γ : MultiIndex m} :
    γ ∈ multiIndexEqFinset m ρ ↔ γ.degree = ρ := by
  rw [multiIndexEqFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((MultiIndex.apply_le_degree γ i).trans h.le)), h⟩⟩

/-- `multiIndexEqFinset m 0` is the singleton `{0}`. -/
@[simp]
theorem multiIndexEqFinset_zero (m : ℕ) : multiIndexEqFinset m 0 = {0} := by ext; simp

/-- `multiIndexLtFinset m ρ` is the disjoint union of `multiIndexEqFinset m t` for $t < \rho$. -/
theorem multiIndexLtFinset_eq_biUnion (m ρ : ℕ) :
    multiIndexLtFinset m ρ = (Finset.range ρ).biUnion (multiIndexEqFinset m) := by
  ext γ; simp [Finset.mem_biUnion]

/-- Degree strata `multiIndexEqFinset m t` are pairwise disjoint. -/
theorem pairwiseDisjoint_multiIndexEqFinset (m ρ : ℕ) :
    (Finset.range ρ : Set ℕ).PairwiseDisjoint (multiIndexEqFinset m) := by
  intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]
  intro γ ha hb; rw [mem_multiIndexEqFinset_iff] at ha hb; exact hab (ha.symm.trans hb)

private lemma card_multiIndexLtFinset_succ :
    ∀ (m k : ℕ), (multiIndexLtFinset m (k + 1)).card = Nat.choose (m + k) m
  | 0, k => by
    have h : multiIndexLtFinset 0 (k + 1) = {0} := by
      ext γ; rw [Subsingleton.elim γ 0]; simp [MultiIndex.degree_def]
    rw [h, Finset.card_singleton, Nat.choose_zero_right]
  | m + 1, 0 => by
    have h : multiIndexLtFinset (m + 1) 1 = {0} := by ext γ; simp
    rw [h, Finset.card_singleton, add_zero, Nat.choose_self]
  | m + 1, k + 1 => by
    have hpart := (Finset.card_filter_add_card_filter_not (s := multiIndexLtFinset (m + 1) (k + 2))
      (fun γ : MultiIndex (m + 1) ↦ γ 0 = 0)).symm
    have hS₀ : ((multiIndexLtFinset (m + 1) (k + 2)).filter fun γ ↦ γ 0 = 0).card =
        (multiIndexLtFinset m (k + 2)).card := by
      refine Finset.card_bij (fun γ _ i ↦ γ i.succ) (fun γ hγ ↦ ?_) (fun γ₁ h₁ γ₂ h₂ h ↦ ?_)
        (fun γ' hγ' ↦ ⟨Fin.cons 0 γ', ?_, funext fun _ ↦ rfl⟩)
      · rw [Finset.mem_filter, mem_multiIndexLtFinset_iff, MultiIndex.degree_def, Fin.sum_univ_succ]
          at hγ; rw [mem_multiIndexLtFinset_iff, MultiIndex.degree_def]; omega
      · rw [Finset.mem_filter] at h₁ h₂
        exact funext (Fin.cases (h₁.2.trans h₂.2.symm) fun i ↦ congrFun h i)
      · rw [mem_multiIndexLtFinset_iff, MultiIndex.degree_def] at hγ'
        exact Finset.mem_filter.mpr ⟨mem_multiIndexLtFinset_iff.mpr (by
          rw [MultiIndex.degree_def, Fin.sum_univ_succ]; simpa using hγ'), rfl⟩
    have hS₁ : ((multiIndexLtFinset (m + 1) (k + 2)).filter fun γ ↦ ¬ γ 0 = 0).card =
        (multiIndexLtFinset (m + 1) (k + 1)).card := by
      refine Finset.card_bij (fun γ _ ↦ Fin.cons (γ 0 - 1) fun i ↦ γ i.succ) (fun γ hγ ↦ ?_)
        (fun γ₁ h₁ γ₂ h₂ h ↦ ?_) (fun γ' hγ' ↦ ⟨Fin.cons (γ' 0 + 1) fun i ↦ γ' i.succ, ?_,
          funext (Fin.cases (by simp) fun i ↦ by simp)⟩)
      · rw [Finset.mem_filter, mem_multiIndexLtFinset_iff, MultiIndex.degree_def, Fin.sum_univ_succ]
          at hγ; rw [mem_multiIndexLtFinset_iff, MultiIndex.degree_def, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]; omega
      · rw [Finset.mem_filter] at h₁ h₂; have h0 := congrFun h 0; simp only [Fin.cons_zero] at h0
        exact funext (Fin.cases (by omega) fun i ↦ by simpa using congrFun h i.succ)
      · rw [mem_multiIndexLtFinset_iff, MultiIndex.degree_def, Fin.sum_univ_succ] at hγ'
        exact Finset.mem_filter.mpr ⟨mem_multiIndexLtFinset_iff.mpr (by
          rw [MultiIndex.degree_def, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]; omega), by simp⟩
    rw [hpart, hS₀, hS₁, card_multiIndexLtFinset_succ m (k + 1),
      card_multiIndexLtFinset_succ (m + 1) k, show m + 1 + (k + 1) = (m + k + 1) + 1 by omega,
      show m + (k + 1) = m + k + 1 by omega, show m + 1 + k = m + k + 1 by omega]
    exact (Nat.choose_succ_succ (m + k + 1) m).symm

/-- Exact count $|\{\gamma \in \mathbb{N}_0^m : |\gamma| < \rho\}| = \binom{m + \rho - 1}{m}$ for
$\rho \ge 1$. -/
theorem fintype_card_multiIndex_degree_lt {m ρ : ℕ} (hρ : 1 ≤ ρ)
    [Fintype {γ : MultiIndex m // γ.degree < ρ}] :
    Fintype.card {γ : MultiIndex m // γ.degree < ρ} = Nat.choose (m + ρ - 1) m := by
  let e : {γ : MultiIndex m // γ.degree < ρ} ≃ {γ : MultiIndex m // γ ∈ multiIndexLtFinset m ρ} :=
    ⟨fun γ ↦ ⟨γ.1, mem_multiIndexLtFinset_iff.mpr γ.2⟩,
     fun γ ↦ ⟨γ.1, mem_multiIndexLtFinset_iff.mp γ.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  rw [Fintype.card_congr e, Fintype.card_coe, card_multiIndexLtFinset_succ m k]; rfl

/-- Exact cardinality `(multiIndexLtFinset m ρ).card = Nat.choose (m + ρ - 1) m` for
$\rho \ge 1$. -/
theorem card_multiIndexLtFinset {m ρ : ℕ} (hρ : 1 ≤ ρ) :
    (multiIndexLtFinset m ρ).card = Nat.choose (m + ρ - 1) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  rw [card_multiIndexLtFinset_succ m k]; rfl

/-- Multinomial identity $\sum_{|\gamma| = \rho} \frac{1}{\gamma!} = \frac{m^\rho}{\rho!}$. -/
theorem sum_inv_factorial_multiIndexEqFinset (m ρ : ℕ) :
    ∑ γ ∈ multiIndexEqFinset m ρ, (1 : ℝ) / (γ.factorial : ℝ) =
      (m : ℝ) ^ ρ / (ρ.factorial : ℝ) := by
  have hmult := Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun _ : Fin m ↦ (1 : ℝ)) ρ
  rw [show (∑ _ : Fin m, (1 : ℝ)) ^ ρ = (m : ℝ) ^ ρ by simp,
    show Finset.piAntidiag (Finset.univ : Finset (Fin m)) ρ = multiIndexEqFinset m ρ by
      ext γ; simp [Finset.mem_piAntidiag, MultiIndex.degree_def]] at hmult
  have hrhs : ∑ γ ∈ multiIndexEqFinset m ρ, (Nat.multinomial Finset.univ γ : ℝ) *
      ∏ i : Fin m, (1 : ℝ) ^ γ i =
      (ρ.factorial : ℝ) * ∑ γ ∈ multiIndexEqFinset m ρ, (1 : ℝ) / (γ.factorial : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hnat := Nat.multinomial_spec Finset.univ γ
    rw [← MultiIndex.degree_def, mem_multiIndexEqFinset_iff.mp hγ, ← MultiIndex.factorial_def]
      at hnat
    have hspec : (γ.factorial : ℝ) * (Nat.multinomial Finset.univ γ : ℝ) = (ρ.factorial : ℝ) := by
      exact_mod_cast hnat
    have hγne : (γ.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero γ
    simp only [one_pow, Finset.prod_const_one, mul_one]; field_simp; linarith
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ρ))
    (by linarith [hmult, hrhs])

/-- Any finite sum of $a^{|\gamma|} / \gamma!$ is bounded by $\exp(m a)$ for $a \ge 0$. -/
theorem sum_pow_div_factorial_le_exp {m : ℕ} (S : Finset (MultiIndex m)) {a : ℝ} (ha : 0 ≤ a) :
    ∑ γ ∈ S, a ^ γ.degree / (γ.factorial : ℝ) ≤ Real.exp ((m : ℝ) * a) := by
  let T : ℕ := S.sup MultiIndex.degree + 1
  have heq : ∑ γ ∈ multiIndexLtFinset m T, a ^ γ.degree / (γ.factorial : ℝ) =
      ∑ t ∈ Finset.range T, ((m : ℝ) * a) ^ t / (t.factorial : ℝ) := by
    rw [multiIndexLtFinset_eq_biUnion,
      Finset.sum_biUnion (pairwiseDisjoint_multiIndexEqFinset m T)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcongr : ∑ γ ∈ multiIndexEqFinset m t, a ^ γ.degree / (γ.factorial : ℝ) =
        a ^ t * ∑ γ ∈ multiIndexEqFinset m t, (1 : ℝ) / (γ.factorial : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [mem_multiIndexEqFinset_iff.mp hγ]; ring
    rw [hcongr, sum_inv_factorial_multiIndexEqFinset, mul_pow]; ring
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun γ hγ ↦ mem_multiIndexLtFinset_iff.mpr (Nat.lt_succ_of_le (Finset.le_sup hγ)))
    fun _ _ _ ↦ by positivity).trans (heq.le.trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg (Nat.cast_nonneg m) ha) T))

/-! ### Multi-Index Partial Derivatives and Local Bridges -/

/-- Multi-index partial derivative $\partial^\gamma g(y) = \partial_1^{\gamma_1} \cdots
\partial_m^{\gamma_m} g(y)$ on $\mathbb{R}^m$. -/
noncomputable def multiPartialDeriv {m : ℕ} (γ : MultiIndex m)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  iteratedFDeriv ℝ γ.degree g y (fun i ↦ EuclideanSpace.single
    ((ContDiffCompactMap.wordOfMultiIndex γ).get
      (i.cast (ContDiffCompactMap.length_wordOfMultiIndex γ).symm)) (1 : ℝ))

/-- Definitional characterization of `multiPartialDeriv`. -/
theorem multiPartialDeriv_def {m : ℕ} (γ : MultiIndex m)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    multiPartialDeriv γ g y = iteratedFDeriv ℝ γ.degree g y (fun i ↦ EuclideanSpace.single
      ((ContDiffCompactMap.wordOfMultiIndex γ).get
        (i.cast (ContDiffCompactMap.length_wordOfMultiIndex γ).symm)) (1 : ℝ)) := by rfl

private lemma iteratedFDeriv_cast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {y : E} {k₁ k₂ : ℕ} (hk : k₁ = k₂) (v : Fin k₂ → E) :
    iteratedFDeriv ℝ k₁ g y (fun i ↦ v (i.cast hk)) = iteratedFDeriv ℝ k₂ g y v := by
  subst hk; rfl

/-- Zero-order multi-index partial derivative recovers the function value $\partial^0 g(y) =
g(y)$. -/
@[simp]
theorem multiPartialDeriv_zero {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : multiPartialDeriv 0 g y = g y := by
  rw [multiPartialDeriv_def, show (fun i : Fin (0 : MultiIndex m).degree ↦ EuclideanSpace.single
      ((ContDiffCompactMap.wordOfMultiIndex (0 : MultiIndex m)).get
        (i.cast (ContDiffCompactMap.length_wordOfMultiIndex 0).symm)) (1 : ℝ)) =
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin m))) from
    funext fun i ↦ Fin.elim0 (i.cast (MultiIndex.degree_zero (d := m)))]
  simpa using iteratedFDeriv_cast (E := EuclideanSpace ℝ (Fin m)) (g := g) (y := y)
    (MultiIndex.degree_zero (d := m)) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin m)))

/-- Bridge between `multiPartialDeriv` and `TauCeti.coordinateDeriv` for globally $C^{|\gamma|}$
functions on $\mathbb{R}^m$. -/
theorem multiPartialDeriv_eq_coordinateDeriv {m : ℕ} (γ : MultiIndex m)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ γ.degree g)
    (y : EuclideanSpace ℝ (Fin m)) :
    multiPartialDeriv γ g y =
      TauCeti.coordinateDeriv (ContDiffCompactMap.wordOfMultiIndex γ) g y := by
  rw [multiPartialDeriv_def]
  have hlen : (ContDiffCompactMap.wordOfMultiIndex γ).length = γ.degree :=
    ContDiffCompactMap.length_wordOfMultiIndex γ
  rw [TauCeti.coordinateDeriv_eq_iteratedFDeriv _ (by simpa [hlen] using hg) y]
  exact iteratedFDeriv_cast (E := EuclideanSpace ℝ (Fin m)) hlen.symm
    (fun i ↦ EuclideanSpace.single ((ContDiffCompactMap.wordOfMultiIndex γ).get i) (1 : ℝ))

/-- Local invariance of `multiPartialDeriv`: functions agreeing near $y$ have the same partial
derivatives at $y$. -/
theorem multiPartialDeriv_congr_of_eventuallyEq {m : ℕ} (γ : MultiIndex m)
    {g₁ g₂ : EuclideanSpace ℝ (Fin m) → ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (h : g₁ =ᶠ[nhds y] g₂) : multiPartialDeriv γ g₁ y = multiPartialDeriv γ g₂ y := by
  rw [multiPartialDeriv_def, multiPartialDeriv_def, (h.iteratedFDeriv ℝ γ.degree).self_of_nhds]

/-- On an open set $U$, `multiPartialDeriv γ g y` equals `iteratedFDerivWithin` at $y \in U$. -/
theorem multiPartialDeriv_eq_iteratedFDerivWithin_of_isOpen {m : ℕ} (γ : MultiIndex m)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiffOn ℝ γ.degree g U)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ U) :
    multiPartialDeriv γ g y = iteratedFDerivWithin ℝ γ.degree g U y (fun i ↦ EuclideanSpace.single
      ((ContDiffCompactMap.wordOfMultiIndex γ).get
        (i.cast (ContDiffCompactMap.length_wordOfMultiIndex γ).symm)) (1 : ℝ)) := by
  rw [multiPartialDeriv_def,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hg.contDiffAt (hU.mem_nhds hy)) hy]

/-! ### Multivariate Taylor Polynomials, Open-Set Symmetry, and Lagrange Remainder -/

/-- Univariate truncated Taylor polynomial $\sum_{\gamma = 0}^{r - 1}
\frac{h^{(\gamma)}(0)}{\gamma!} y^\gamma$ at $0$ on $\mathbb{B}_1 = (-1, 1)$. -/
noncomputable def taylorPoly1d (h : ℝ → ℝ) (r : ℕ) (y : ℝ) : ℝ :=
  ∑ γ ∈ Finset.range r, iteratedDerivWithin γ h unitInterval 0 * (y ^ γ / (γ.factorial : ℝ))

/-- Definitional characterization of `taylorPoly1d`. -/
theorem taylorPoly1d_def (h : ℝ → ℝ) (r : ℕ) (y : ℝ) :
    taylorPoly1d h r y = ∑ γ ∈ Finset.range r,
      iteratedDerivWithin γ h unitInterval 0 * (y ^ γ / (γ.factorial : ℝ)) := by rfl

/-- Zero-term truncation `taylorPoly1d h 0 y = 0`. -/
@[simp]
theorem taylorPoly1d_zero (h : ℝ → ℝ) (y : ℝ) : taylorPoly1d h 0 y = 0 := by
  simp [taylorPoly1d_def]

/-- Multivariate truncated Taylor polynomial $\sum_{|\gamma| < \rho}
\partial^\gamma g(0) \frac{y^\gamma}{\gamma!}$ at $0$. -/
noncomputable def taylorPolyMulti {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) (ρ : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ γ ∈ multiIndexLtFinset m ρ,
    multiPartialDeriv γ g 0 * (MultiIndex.monomial y.ofLp γ / (γ.factorial : ℝ))

/-- Definitional characterization of `taylorPolyMulti`. -/
theorem taylorPolyMulti_def {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) (ρ : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    taylorPolyMulti g ρ y = ∑ γ ∈ multiIndexLtFinset m ρ,
      multiPartialDeriv γ g 0 * (MultiIndex.monomial y.ofLp γ / (γ.factorial : ℝ)) := by rfl

/-- Zero-degree truncation `taylorPolyMulti g 0 y = 0`. -/
@[simp]
theorem taylorPolyMulti_zero {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : taylorPolyMulti g 0 y = 0 := by simp [taylorPolyMulti_def]

private lemma iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s)
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiffOn ℝ n f s) :
    ∀ {k : ℕ}, (k : WithTop ℕ∞) ≤ n → ∀ (v : Fin k → E) {x : E}, x ∈ s →
      TauCeti.iteratedFDerivAlong ℝ (List.ofFn v) f x = iteratedFDeriv ℝ k f x v
  | 0, _, v, x, _ => by simp [Subsingleton.elim v Fin.elim0]
  | k + 1, hk, v, x, hx => by
    have hlt : (k : WithTop ℕ∞) < n := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk
    have hev : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i : Fin k ↦ v i.succ) f =ᶠ[nhds x]
        fun y ↦ iteratedFDeriv ℝ k f y (fun i ↦ v i.succ) :=
      Filter.Eventually.mono (hs.mem_nhds hx) fun _ hy ↦
        iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_isOpen hs hf hlt.le _ hy
    have hd := (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv hlt
    rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hd, iteratedFDeriv_succ_apply_left]; rfl

private lemma iteratedFDerivAlong_swap_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s)
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiffOn ℝ n f s)
    (v w : E) (vs : List E) (hvs : ((v :: w :: vs).length : WithTop ℕ∞) ≤ n)
    {x : E} (hx : x ∈ s) :
    TauCeti.iteratedFDerivAlong ℝ (v :: w :: vs) f x =
      TauCeti.iteratedFDerivAlong ℝ (w :: v :: vs) f x := by
  have h2le : (2 : WithTop ℕ∞) + (vs.length : WithTop ℕ∞) ≤ n :=
    le_of_eq_of_le (by simp only [List.length_cons]; push_cast; ring) hvs
  have h2at := (hf.iteratedFDerivAlong hs vs h2le).contDiffAt (hs.mem_nhds hx)
  have hd := (h2at.fderiv_right le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
    fderiv_clm_apply hd (differentiableAt_const w), TauCeti.iteratedFDerivAlong_cons_apply,
    TauCeti.iteratedFDerivAlong_cons, fderiv_clm_apply hd (differentiableAt_const v)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (h2at.isSymmSndFDerivAt (by simp)) v w

private lemma perm_iteratedFDerivAlong_eq_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s)
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiffOn ℝ n f s)
    {vs ws : List E} (h : vs.Perm ws) (hvs : (vs.length : WithTop ℕ∞) ≤ n)
    {x : E} (hx : x ∈ s) :
    TauCeti.iteratedFDerivAlong ℝ vs f x = TauCeti.iteratedFDerivAlong ℝ ws f x := by
  induction h generalizing x with
  | nil => rfl
  | @cons v l₁ l₂ _ ih =>
    have hlt : (l₁.length : WithTop ℕ∞) ≤ n := le_trans (by exact_mod_cast Nat.le_succ _) hvs
    have hev : TauCeti.iteratedFDerivAlong ℝ l₁ f =ᶠ[nhds x]
        TauCeti.iteratedFDerivAlong ℝ l₂ f :=
      Filter.Eventually.mono (hs.mem_nhds hx) fun _ hy ↦ ih hlt hy
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      hev.fderiv_eq]
  | swap v w l => exact iteratedFDerivAlong_swap_of_isOpen hs hf w v l hvs hx
  | trans h₁₂ _ ih₁ ih₂ => exact (ih₁ hvs hx).trans (ih₂ (h₁₂.length_eq ▸ hvs) hx)

private def fiberCount {m k : ℕ} (r : Fin k → Fin m) : MultiIndex m :=
  fun j ↦ (Finset.univ.filter fun i : Fin k ↦ r i = j).card

private lemma fiberCount_degree {m k : ℕ} (r : Fin k → Fin m) : (fiberCount r).degree = k := by
  rw [MultiIndex.degree_def]
  simpa [fiberCount] using
    (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin m))) (f := r) (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma fiberCount_cons {m k : ℕ} (a : Fin m) (r : Fin k → Fin m) :
    fiberCount (Fin.cons a r) = Pi.single a 1 + fiberCount r := by
  ext j; simp only [fiberCount, Pi.add_apply, Pi.single_apply, Finset.card_filter,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases haj : a = j <;> simp [haj, Ne.symm]

private lemma count_ofFn_eq_fiberCount {m k : ℕ} (r : Fin k → Fin m) (j : Fin m) :
    (List.ofFn r).count j = fiberCount r j := by
  induction k with
  | zero => simp [fiberCount]
  | succ k ih =>
    have hr : r = Fin.cons (r 0) (fun i ↦ r i.succ) := funext (Fin.cases rfl fun _ ↦ rfl)
    rw [List.ofFn_succ, List.count_cons, ih (fun i ↦ r i.succ)]
    conv_rhs => rw [hr, fiberCount_cons]
    by_cases h0 : r 0 = j <;> simp [h0, Ne.symm, Nat.add_comm]

private lemma count_flatMap_replicate {m : ℕ} (l : List (Fin m)) (hl : l.Nodup)
    (γ : MultiIndex m) (j : Fin m) :
    (l.flatMap fun a ↦ List.replicate (γ a) a).count j = if j ∈ l then γ j else 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
    by_cases haj : a = j
    · subst haj; simp [hl.1]
    · simp [haj, Ne.symm haj]

private lemma ofFn_perm_wordOfMultiIndex {m k : ℕ} (r : Fin k → Fin m) :
    (List.ofFn r).Perm (ContDiffCompactMap.wordOfMultiIndex (fiberCount r)) := by
  rw [List.perm_iff_count]; intro j
  rw [count_ofFn_eq_fiberCount, ContDiffCompactMap.wordOfMultiIndex_def,
    count_flatMap_replicate (List.finRange m) (List.nodup_finRange m)]; simp

private lemma prod_apply_eq_monomial_fiberCount {m k : ℕ} (y : Fin m → ℝ) (r : Fin k → Fin m) :
    (∏ i : Fin k, y (r i)) = MultiIndex.monomial y (fiberCount r) := by
  rw [MultiIndex.monomial_def, ← Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin m)))
    (g := r) (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ y (r i))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
    Finset.prod_const]; rfl

private lemma single_add_sub_single_eq {m : ℕ} {γ : MultiIndex m} {j : Fin m} (hj : 0 < γ j) :
    Pi.single j 1 + (γ - Pi.single j 1) = γ := by
  ext t; by_cases hjt : j = t
  · subst hjt; simp; omega
  · simp [Pi.single_eq_of_ne (Ne.symm hjt)]

private lemma card_fiberCount_eq_factorial {m : ℕ} :
    ∀ (k : ℕ) (γ : MultiIndex m), γ.degree = k →
      γ.factorial * (Finset.univ.filter fun r : Fin k → Fin m ↦ fiberCount r = γ).card =
        k.factorial
  | 0, γ, hdeg => by
    obtain rfl : γ = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    rw [Finset.filter_true_of_mem fun _ _ ↦ funext fun j ↦ by simp [fiberCount]]; simp
  | k + 1, γ, hdeg => by
    let S := Finset.univ.filter fun j : Fin m ↦ 0 < γ j
    let T := fun j : Fin m ↦ Finset.univ.filter fun r : Fin k → Fin m ↦
      fiberCount r = γ - Pi.single j 1
    have hcard_eq : (Finset.univ.filter fun r : Fin (k + 1) → Fin m ↦ fiberCount r = γ).card =
        (S.sigma T).card := by
      refine Finset.card_bij (fun r _ ↦ ⟨r 0, fun i ↦ r i.succ⟩) ?_ ?_ ?_
      · intro r hr
        have hr0 : r = Fin.cons (r 0) (fun i ↦ r i.succ) := funext (Fin.cases rfl fun _ ↦ rfl)
        have hfc : Pi.single (r 0) 1 + fiberCount (fun i ↦ r i.succ) = γ := by
          have h := (Finset.mem_filter.mp hr).2; rwa [hr0, fiberCount_cons] at h
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [← hfc]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hfc]; ext t; simp⟩⟩
      · exact fun _ _ _ _ h ↦ funext (Fin.cases (congrArg Sigma.fst h)
          (fun j ↦ congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) j))
      · rintro ⟨j, r'⟩ hjr
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hjr
        exact ⟨Fin.cons j r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [fiberCount_cons, hjr.2.2, single_add_sub_single_eq hjr.1.2]⟩, rfl⟩
    rw [hcard_eq, Finset.card_sigma, Finset.mul_sum]
    have hsum : ∑ j ∈ S, γ.factorial * (T j).card = ∑ j ∈ S, γ j * k.factorial := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjpos : 0 < γ j := (Finset.mem_filter.mp hj).2
      have hfac : γ.factorial = γ j * (γ - Pi.single j 1).factorial := by
        conv_lhs => rw [← single_add_sub_single_eq hjpos, MultiIndex.factorial_single_one_add]
        congr 1; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
      have hdeg' : (γ - Pi.single j 1).degree = k := by
        have hda := congrArg MultiIndex.degree (single_add_sub_single_eq hjpos)
        rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at hda; omega
      rw [hfac, mul_assoc, card_fiberCount_eq_factorial k (γ - Pi.single j 1) hdeg']
    have hS : ∑ j ∈ S, γ j = ∑ j : Fin m, γ j :=
      Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by simp [S] at hj; omega
    rw [hsum, ← Finset.sum_mul, hS, ← MultiIndex.degree_def, hdeg, Nat.factorial_succ]

private lemma card_multiIndexEqFinset_le_pow (m t : ℕ) :
    (multiIndexEqFinset m t).card ≤ m ^ t := by
  have himg : multiIndexEqFinset m t ⊆ Finset.univ.image (fiberCount (m := m) (k := t)) := by
    intro γ hγ
    have hlen : (ContDiffCompactMap.wordOfMultiIndex γ).length = t := by
      rw [ContDiffCompactMap.length_wordOfMultiIndex, ← MultiIndex.degree_def,
        mem_multiIndexEqFinset_iff.mp hγ]
    refine Finset.mem_image.mpr
      ⟨fun i ↦ (ContDiffCompactMap.wordOfMultiIndex γ).get (i.cast hlen.symm),
        Finset.mem_univ _, funext fun j ↦ ?_⟩
    rw [← count_ofFn_eq_fiberCount, (List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp :
        List.ofFn _ = ContDiffCompactMap.wordOfMultiIndex γ),
      ContDiffCompactMap.wordOfMultiIndex_def,
      count_flatMap_replicate (List.finRange m) (List.nodup_finRange m)]; simp
  exact (Finset.card_le_card himg).trans (Finset.card_image_le.trans (by simp))

private lemma iteratedFDeriv_single_eq_multiPartialDeriv {m k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ U) (r : Fin k → Fin m) :
    iteratedFDeriv ℝ k g z (fun i ↦ EuclideanSpace.single (r i) (1 : ℝ)) =
      multiPartialDeriv (fiberCount r) g z := by
  let w := ContDiffCompactMap.wordOfMultiIndex (fiberCount r)
  have hlen_w : w.length = (fiberCount r).degree := ContDiffCompactMap.length_wordOfMultiIndex _
  have hperm : (List.ofFn (fun i : Fin k ↦ EuclideanSpace.single (r i) (1 : ℝ))).Perm
      (w.map fun j ↦ EuclideanSpace.single j (1 : ℝ)) := by
    rw [show (fun i : Fin k ↦ EuclideanSpace.single (r i) (1 : ℝ)) =
        (fun j : Fin m ↦ EuclideanSpace.single j (1 : ℝ)) ∘ r from rfl, ← List.map_ofFn]
    exact (ofFn_perm_wordOfMultiIndex r).map _
  have h3 := iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_isOpen hU hg (by simp)
    (fun i : Fin (fiberCount r).degree ↦
      EuclideanSpace.single (w.get (i.cast hlen_w.symm)) (1 : ℝ)) hz
  have hofFn : (w.map fun j ↦ EuclideanSpace.single j (1 : ℝ)) =
      List.ofFn fun i : Fin (fiberCount r).degree ↦
        EuclideanSpace.single (w.get (i.cast hlen_w.symm)) (1 : ℝ) :=
    List.ext_getElem (by simp [hlen_w]) fun i _ _ ↦ by simp [List.get_eq_getElem]
  rw [← hofFn] at h3
  exact (iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_isOpen hU hg (by simp) _ hz).symm.trans
    ((perm_iteratedFDerivAlong_eq_of_isOpen hU hg hperm (by simp) hz).trans h3)

private lemma iteratedFDeriv_eval_const_div_factorial {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ U) (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    iteratedFDeriv ℝ k g z (fun _ ↦ y) / (k.factorial : ℝ) =
      ∑ γ ∈ multiIndexEqFinset m k,
        multiPartialDeriv γ g z * (MultiIndex.monomial y.ofLp γ / (γ.factorial : ℝ)) := by
  have hexpand : iteratedFDeriv ℝ k g z (fun _ ↦ y) =
      ∑ r : Fin k → Fin m, (∏ i : Fin k, y.ofLp (r i)) *
        iteratedFDeriv ℝ k g z (fun i ↦ EuclideanSpace.single (r i) (1 : ℝ)) := by
    conv_lhs => rw [show y = ∑ j : Fin m, y.ofLp j • EuclideanSpace.single j (1 : ℝ) from
      PiLp.ext fun i ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    change (iteratedFDeriv ℝ k g z).toMultilinearMap
      (fun _ ↦ ∑ j : Fin m, y.ofLp j • EuclideanSpace.single j (1 : ℝ)) = _
    rw [(iteratedFDeriv ℝ k g z).toMultilinearMap.map_sum
      (fun (_ : Fin k) (j : Fin m) ↦ y.ofLp j • EuclideanSpace.single j (1 : ℝ))]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [(iteratedFDeriv ℝ k g z).toMultilinearMap.map_smul_univ]; simp [smul_eq_mul]
  rw [hexpand, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := multiIndexEqFinset m k)
    (g := fiberCount) (fun r _ ↦ mem_multiIndexEqFinset_iff.mpr (fiberCount_degree r))]
  have hsum :
      (∑ γ ∈ multiIndexEqFinset m k, ∑ r ∈ Finset.univ with fiberCount r = γ,
        (∏ i : Fin k, y.ofLp (r i)) *
          iteratedFDeriv ℝ k g z (fun i ↦ EuclideanSpace.single (r i) (1 : ℝ))) =
        (k.factorial : ℝ) * ∑ γ ∈ multiIndexEqFinset m k,
          multiPartialDeriv γ g z * (MultiIndex.monomial y.ofLp γ / (γ.factorial : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hc : ∑ r ∈ Finset.univ with fiberCount r = γ, (∏ i : Fin k, y.ofLp (r i)) *
          iteratedFDeriv ℝ k g z (fun i ↦ EuclideanSpace.single (r i) (1 : ℝ)) =
        ((Finset.univ.filter fun r : Fin k → Fin m ↦ fiberCount r = γ).card : ℝ) *
          (MultiIndex.monomial y.ofLp γ * multiPartialDeriv γ g z) := by
      rw [Finset.sum_congr rfl (fun r hr ↦ by rw [prod_apply_eq_monomial_fiberCount,
        iteratedFDeriv_single_eq_multiPartialDeriv hU hg hz r, (Finset.mem_filter.mp hr).2]),
        Finset.sum_const, nsmul_eq_mul]
    have hfacR : (γ.factorial : ℝ) *
        ((Finset.univ.filter fun r : Fin k → Fin m ↦ fiberCount r = γ).card : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast card_fiberCount_eq_factorial k γ (mem_multiIndexEqFinset_iff.mp hγ)
    rw [hc, mul_left_comm _ (MultiIndex.monomial _ _), ← mul_div_cancel_left₀
        ((Finset.univ.filter fun r : Fin k → Fin m ↦ fiberCount r = γ).card : ℝ)
        (MultiIndex.cast_factorial_ne_zero γ), hfacR]; ring
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- **Multivariate Taylor Lagrange remainder identity** on the open unit Euclidean ball
$\mathbb{B}_m$. -/
theorem taylor_lagrange_remainder_multi {m ρ : ℕ} (hρ : 1 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (unitEuclideanBall m))
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ unitEuclideanBall m) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      g y - taylorPolyMulti g ρ y =
        ∑ γ ∈ multiIndexEqFinset m ρ,
          multiPartialDeriv γ g (α • y) * (MultiIndex.monomial y.ofLp γ / (γ.factorial : ℝ)) := by
  by_cases hy0 : y = 0
  · subst hy0; refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
    rw [show taylorPolyMulti g ρ 0 = g 0 by
        rw [taylorPolyMulti_def, Finset.sum_eq_single (0 : MultiIndex m)]
        · simp
        · exact fun γ _ hγ0 ↦ by simp [MultiIndex.monomial_zero_left, hγ0]
        · exact fun h ↦ absurd (mem_multiIndexLtFinset_iff.mpr
            (by rw [MultiIndex.degree_zero]; omega)) h,
      sub_self, Finset.sum_eq_zero fun γ hγ ↦ by
        have hne0 : γ ≠ 0 := fun h0 ↦ by
          rw [mem_multiIndexEqFinset_iff, h0, MultiIndex.degree_zero] at hγ; omega
        simp [MultiIndex.monomial_zero_left, hne0]]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ρ ≠ 0)
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := (ContinuousLinearMap.id ℝ ℝ).smulRight y
    let U : Set ℝ := L ⁻¹' unitEuclideanBall m
    have hU_open : IsOpen U := (isOpen_unitEuclideanBall m).preimage L.continuous
    have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U := fun t ht ↦ by
      rw [Set.mem_preimage, mem_unitEuclideanBall_iff, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
      rw [mem_unitEuclideanBall_iff] at hy
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
        (norm_nonneg y)).trans_lt (by simpa using hy)
    have hφ : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ L) U := hg.comp_continuousLinearMap L
    obtain ⟨α, hα, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (zero_ne_one' ℝ) (by
      rw [Set.uIcc_of_le (zero_le_one' ℝ)]
      exact (hφ.mono hIcc_sub).of_le (by exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)))
    rw [Set.uIoo_of_le (zero_le_one' ℝ)] at hα
    have hderiv_eq : ∀ (k : ℕ) {t : ℝ}, t ∈ U →
        iteratedDeriv k (g ∘ L) t = iteratedFDeriv ℝ k g (t • y) (fun _ ↦ y) := fun k t ht ↦ by
      have hk : (k : ℕ∞) ≤ ⊤ := le_top
      rw [iteratedDeriv_eq_iteratedFDeriv, (iteratedFDerivWithin_eq_iteratedFDeriv
          hU_open.uniqueDiffOn ((hφ.contDiffAt (hU_open.mem_nhds ht)).of_le
            (by exact_mod_cast hk)) ht).symm,
        L.iteratedFDerivWithin_comp_right hg (isOpen_unitEuclideanBall m).uniqueDiffOn
          hU_open.uniqueDiffOn (x := t) ht (by exact_mod_cast hk),
        iteratedFDerivWithin_eq_iteratedFDeriv (isOpen_unitEuclideanBall m).uniqueDiffOn
          ((hg.contDiffAt ((isOpen_unitEuclideanBall m).mem_nhds ht)).of_le
            (by exact_mod_cast hk)) ht]
      simp [L]
    have hpoly : taylorWithinEval (g ∘ L) n (Set.uIcc 0 1) 0 1 = taylorPolyMulti g (n + 1) y := by
      rw [taylor_within_apply, taylorPolyMulti_def, multiIndexLtFinset_eq_biUnion,
        Finset.sum_biUnion (pairwiseDisjoint_multiIndexEqFinset m (n + 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h0U : (0 : ℝ) ∈ U := hIcc_sub (Set.left_mem_Icc.mpr zero_le_one)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (zero_ne_one' ℝ))
          ((hφ.contDiffAt (hU_open.mem_nhds h0U)).of_le
            (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))) Set.left_mem_uIcc,
        hderiv_eq k h0U, zero_smul, sub_zero, one_pow, mul_one, smul_eq_mul, inv_mul_eq_div]
      exact iteratedFDeriv_eval_const_div_factorial (isOpen_unitEuclideanBall m) hg
        (zero_mem_unitEuclideanBall m) y k
    have hαU : α ∈ U := hIcc_sub (Set.Ioo_subset_Icc_self hα)
    refine ⟨α, hα, ?_⟩
    rw [show g y = (g ∘ L) 1 by simp [L], ← hpoly, hrem, sub_zero, one_pow, mul_one,
      hderiv_eq (n + 1) hαU]
    exact iteratedFDeriv_eval_const_div_factorial (isOpen_unitEuclideanBall m) hg hαU y (n + 1)

/-- Multivariate Taylor remainder bound on $\mathbb{B}_m$. -/
theorem taylor_eval_bound_multi {m ρ : ℕ} (hρ : 1 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (unitEuclideanBall m))
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hderiv : ∀ γ ∈ multiIndexEqFinset m ρ, ∀ z ∈ unitEuclideanBall m,
      |multiPartialDeriv γ g z| ≤ B * M ^ ρ)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ unitEuclideanBall m) :
    |g y - taylorPolyMulti g ρ y| ≤ B * (((m : ℝ) * M) ^ ρ / (ρ.factorial : ℝ)) := by
  obtain ⟨α, hα, hrem⟩ := taylor_lagrange_remainder_multi hρ hg hy
  have hαy : α • y ∈ unitEuclideanBall m := by
    rw [mem_unitEuclideanBall_iff] at hy ⊢; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα.1]
    exact (mul_le_mul_of_nonneg_right hα.2.le (norm_nonneg y)).trans_lt (by simpa using hy)
  have hsum : ∑ γ ∈ multiIndexEqFinset m ρ,
      |multiPartialDeriv γ g (α • y) * (MultiIndex.monomial y.ofLp γ / (γ.factorial : ℝ))| ≤
      ∑ γ ∈ multiIndexEqFinset m ρ, (B * M ^ ρ) * ((1 : ℝ) / (γ.factorial : ℝ)) :=
    Finset.sum_le_sum fun γ hγ ↦ by
      rw [abs_mul, abs_div, Nat.abs_cast]
      exact mul_le_mul (hderiv γ hγ (α • y) hαy)
        (div_le_div_of_nonneg_right (abs_monomial_le_one_of_mem_unitEuclideanBall hy γ)
          (Nat.cast_nonneg _)) (by positivity) (by positivity)
  rw [hrem]; refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans_eq ?_)
  rw [← Finset.mul_sum, sum_inv_factorial_multiIndexEqFinset, mul_pow]; ring

/-! ### Example 1.1: Univariate Analytic Low-Rank Approximation -/

private lemma pow_div_exp_lt_factorial {t : ℕ} (ht1 : 1 ≤ t) :
    ((t : ℝ) / Real.exp 1) ^ t < (t.factorial : ℝ) := by
  have hpi : (1 : ℝ) < 2 * Real.pi * t := by
    nlinarith [Real.two_le_pi, (by exact_mod_cast ht1 : (1 : ℝ) ≤ t)]
  have : 1 < Real.sqrt (2 * Real.pi * t) := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hpi
  have : 0 < ((t : ℝ) / Real.exp 1) ^ t :=
    pow_pos (div_pos (by exact_mod_cast ht1) (Real.exp_pos 1)) t
  exact (lt_of_eq_of_lt (one_mul _).symm (by gcongr)).trans_le (Stirling.le_factorial_stirling t)

private lemma mul_exp_neg_le_of_log_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {r : ℝ}
    (hr : Real.log (C / ε) ≤ r) : C * Real.exp (-r) ≤ ε := by
  have h1 := Real.exp_le_exp.mpr (neg_le_neg hr)
  rw [Real.exp_neg (Real.log (C / ε)), Real.exp_log (div_pos hC hε), inv_div] at h1
  exact (mul_le_mul_of_nonneg_left h1 hC.le).trans_eq (mul_div_cancel₀ ε hC.ne')

/-- Univariate Taylor remainder bound for smooth bivariate functions on $\mathbb{B}_1^2$. -/
theorem example_1d_taylor_bound {f : ℝ → ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitInterval, ContDiffOn ℝ (⊤ : ℕ∞) (f x) unitInterval)
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitInterval, ∀ γ : ℕ, ∀ y ∈ unitInterval,
      |iteratedDerivWithin γ (f x) unitInterval y| ≤ C * M ^ γ * linfNormOnBall1 f)
    (r : ℕ) {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    |f x y - taylorPoly1d (f x) r y| ≤ C * (M ^ r / (r.factorial : ℝ)) * linfNormOnBall1 f := by
  have hL : 0 ≤ linfNormOnBall1 f := linfNormOnBall1_nonneg hbdd
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using (abs_le_linfNormOnBall1 hbdd hx hy).trans (le_mul_of_one_le_left hL hC)
  · rw [show taylorPoly1d (f x) r y = ∑ s ∈ Finset.range r,
        iteratedDerivWithin s (f x) unitInterval 0 / (s.factorial : ℝ) * (y - 0) ^ s by
      rw [taylorPoly1d_def]; exact Finset.sum_congr rfl fun s _ ↦ by rw [sub_zero]; ring]
    have hbd := taylor_eval_bound_on_convex convex_unitInterval zero_mem_unitInterval hr
      ((hsmooth x hx).of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤)))
      (fun z hz ↦ hderiv x hx r z hz) hy
    have hy1 : |y - 0| ^ r ≤ 1 := by
      rw [sub_zero]; exact pow_le_one₀ (abs_nonneg y) (abs_lt_one_of_mem_unitInterval hy).le
    exact hbd.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy1
      (Nat.cast_nonneg _)) (by positivity)).trans_eq (by ring))

/-- Slicewise $L^\infty(\mathbb{B}_1)$ Taylor remainder bound for smooth bivariate functions on
$\mathbb{B}_1^2$. -/
theorem example_1d_taylor_sup_bound {f : ℝ → ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitInterval, ContDiffOn ℝ (⊤ : ℕ∞) (f x) unitInterval)
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitInterval, ∀ γ : ℕ, ∀ y ∈ unitInterval,
      |iteratedDerivWithin γ (f x) unitInterval y| ≤ C * M ^ γ * linfNormOnBall1 f)
    (r : ℕ) {x : ℝ} (hx : x ∈ unitInterval) :
    supAbsOn unitInterval (fun y ↦ f x y - taylorPoly1d (f x) r y) ≤
      C * (M ^ r / (r.factorial : ℝ)) * linfNormOnBall1 f :=
  supAbsOn_le ⟨0, zero_mem_unitInterval⟩ fun _ hy ↦
    example_1d_taylor_bound hbdd hsmooth hC hM hderiv r hx hy

/-- Unconditional Stirling tail bound for the 1D Taylor remainder when $r \ge e^2 M$. -/
theorem example_1d_stirling_bound {f : ℝ → ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitInterval, ContDiffOn ℝ (⊤ : ℕ∞) (f x) unitInterval)
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitInterval, ∀ γ : ℕ, ∀ y ∈ unitInterval,
      |iteratedDerivWithin γ (f x) unitInterval y| ≤ C * M ^ γ * linfNormOnBall1 f)
    {r : ℕ} (hr : Real.exp 1 ^ 2 * M ≤ (r : ℝ)) :
    supAbsOn (unitInterval ×ˢ unitInterval)
        (fun p ↦ f p.1 p.2 - taylorPoly1d (f p.1) r p.2) ≤
      C * Real.exp (-(r : ℝ)) * linfNormOnBall1 f ∧
    ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      |f x y - taylorPoly1d (f x) r y| ≤ C * Real.exp (-(r : ℝ)) * linfNormOnBall1 f := by
  have := linfNormOnBall1_nonneg hbdd; have := (pow_div_factorial_lt_exp_neg hM hr).le
  have hpt : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      |f x y - taylorPoly1d (f x) r y| ≤ C * Real.exp (-(r : ℝ)) * linfNormOnBall1 f :=
    fun x hx y hy ↦ (example_1d_taylor_bound hbdd hsmooth hC hM hderiv r hx hy).trans (by gcongr)
  exact ⟨supAbsOn_le ⟨(0, 0), Set.mk_mem_prod zero_mem_unitInterval zero_mem_unitInterval⟩
    fun _ hp ↦ hpt _ hp.1 _ hp.2, hpt⟩

/-- Strict Stirling tail bound for the 1D Taylor remainder when $f$ is not identically zero on
$\mathbb{B}_1^2$ and $r \ge e^2 M$. -/
theorem example_1d_stirling_lt_of_ne_zero {f : ℝ → ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitInterval, ContDiffOn ℝ (⊤ : ℕ∞) (f x) unitInterval)
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitInterval, ∀ γ : ℕ, ∀ y ∈ unitInterval,
      |iteratedDerivWithin γ (f x) unitInterval y| ≤ C * M ^ γ * linfNormOnBall1 f)
    (hne : ∃ x₀ ∈ unitInterval, ∃ y₀ ∈ unitInterval, f x₀ y₀ ≠ 0)
    {r : ℕ} (hr : Real.exp 1 ^ 2 * M ≤ (r : ℝ)) :
    supAbsOn (unitInterval ×ˢ unitInterval)
        (fun p ↦ f p.1 p.2 - taylorPoly1d (f p.1) r p.2) <
      C * Real.exp (-(r : ℝ)) * linfNormOnBall1 f ∧
    ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      |f x y - taylorPoly1d (f x) r y| < C * Real.exp (-(r : ℝ)) * linfNormOnBall1 f := by
  have := linfNormOnBall1_pos_of_ne_zero hbdd hne
  have := pow_div_factorial_lt_exp_neg hM hr
  have hstrict : C * (M ^ r / (r.factorial : ℝ)) * linfNormOnBall1 f <
      C * Real.exp (-(r : ℝ)) * linfNormOnBall1 f := by gcongr
  exact ⟨(supAbsOn_le ⟨(0, 0), Set.mk_mem_prod zero_mem_unitInterval zero_mem_unitInterval⟩
      fun _ hp ↦ example_1d_taylor_bound hbdd hsmooth hC hM hderiv r hp.1 hp.2).trans_lt hstrict,
    fun _ hx _ hy ↦ (example_1d_taylor_bound hbdd hsmooth hC hM hderiv r hx hy).trans_lt hstrict⟩

/-- Explicit rank-$r$ three-factor Taylor matrix approximation for 1D-variable generating
functions. -/
theorem example_1d_matrix_bound {n₁ n₂ : ℕ} {f : ℝ → ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitInterval, ContDiffOn ℝ (⊤ : ℕ∞) (f x) unitInterval)
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitInterval, ∀ γ : ℕ, ∀ y ∈ unitInterval,
      |iteratedDerivWithin γ (f x) unitInterval y| ≤ C * M ^ γ * linfNormOnBall1 f)
    {r : ℕ} (hr : Real.exp 1 ^ 2 * M ≤ (r : ℝ))
    (x : Fin n₁ → ℝ) (hx : ∀ i, x i ∈ unitInterval)
    (y : Fin n₂ → ℝ) (hy : ∀ j, y j ∈ unitInterval) :
    let L : Matrix (Fin n₁) (Fin r) ℝ :=
      Matrix.of fun i γ ↦ iteratedDerivWithin γ.1 (f (x i)) unitInterval 0
    let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun γ ↦ 1 / (γ.1.factorial : ℝ)
    let R : Matrix (Fin n₂) (Fin r) ℝ := Matrix.of fun j γ ↦ y j ^ γ.1
    let G : Matrix (Fin n₁) (Fin n₂) ℝ := L * D * Rᵀ
    G.rank ≤ r ∧
      (funcGenMatrix f x y - G).linfNorm ≤ C * Real.exp (-(r : ℝ)) * linfNormOnBall1 f := by
  intro L D R G; have hG_entry : ∀ i j, G i j = taylorPoly1d (f (x i)) r (y j) := fun i j ↦ by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      L, D, R, taylorPoly1d_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun γ _ ↦ by ring
  have := linfNormOnBall1_nonneg hbdd
  refine ⟨(Matrix.rank_le_iff_exists_eq_mul G r).mpr ⟨L * D, Rᵀ, rfl⟩,
    (Matrix.linfNorm_le_iff (by positivity) _).mpr fun i j ↦ ?_⟩
  simp only [Matrix.sub_apply, funcGenMatrix_apply, hG_entry]
  exact (example_1d_stirling_bound hbdd hsmooth hC hM hderiv hr).2 (x i) (hx i) (y j) (hy j)

/-- $\varepsilon$-accuracy rank bound $r = \lceil \max\{\log(C / \varepsilon), e^2 M\} \rceil$ for
1D-variable generating functions. -/
theorem example_1d_eps_rank_bound {n₁ n₂ : ℕ} {f : ℝ → ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitInterval, ContDiffOn ℝ (⊤ : ℕ∞) (f x) unitInterval)
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitInterval, ∀ γ : ℕ, ∀ y ∈ unitInterval,
      |iteratedDerivWithin γ (f x) unitInterval y| ≤ C * M ^ γ * linfNormOnBall1 f)
    {ε : ℝ} (hε : 0 < ε)
    (x : Fin n₁ → ℝ) (hx : ∀ i, x i ∈ unitInterval)
    (y : Fin n₂ → ℝ) (hy : ∀ j, y j ∈ unitInterval) :
    let r : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * M)⌉₊
    ∃ G : Matrix (Fin n₁) (Fin n₂) ℝ,
      G.rank ≤ r ∧
      (G.rank : ℝ) < max (Real.log (C / ε)) (Real.exp 1 ^ 2 * M) + 1 ∧
      (funcGenMatrix f x y - G).linfNorm ≤ ε * linfNormOnBall1 f := by
  intro r; have hexp_le := mul_exp_neg_le_of_log_le (C := C) (by linarith) hε (r := (r : ℝ))
    ((le_max_left _ _).trans (Nat.le_ceil _))
  have ⟨hGrank, hGerr⟩ := example_1d_matrix_bound hbdd hsmooth hC hM hderiv (r := r)
    ((le_max_right _ _).trans (Nat.le_ceil _)) x hx y hy
  exact ⟨_, hGrank, (Nat.cast_le.mpr hGrank).trans_lt
      (Nat.ceil_lt_add_one (le_max_of_le_right (mul_nonneg (sq_nonneg _) hM.le))),
    hGerr.trans (mul_le_mul_of_nonneg_right hexp_le (linfNormOnBall1_nonneg hbdd))⟩

/-! ### Example 1.2 and Eq. (1.1): Multivariate Analytic Low-Rank Bounds -/

private lemma sum_multiPartialDeriv_sq_div_factorial_le {m ρ : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {C M L : ℝ}
    (hd : ∀ γ : MultiIndex m, |multiPartialDeriv γ g 0| ≤ C * M ^ γ.degree * L) :
    ∑ γ ∈ multiIndexLtFinset m ρ, (multiPartialDeriv γ g 0) ^ 2 / (γ.factorial : ℝ) ≤
      (C * L) ^ 2 * Real.exp ((m : ℝ) * M ^ 2) := by
  have h1 : ∑ γ ∈ multiIndexLtFinset m ρ, (multiPartialDeriv γ g 0) ^ 2 / (γ.factorial : ℝ) ≤
      (C * L) ^ 2 * ∑ γ ∈ multiIndexLtFinset m ρ, (M ^ 2) ^ γ.degree / (γ.factorial : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ _ ↦ ?_
    have hsq : (multiPartialDeriv γ g 0) ^ 2 ≤ (C * M ^ γ.degree * L) ^ 2 :=
      sq_abs (multiPartialDeriv γ g 0) ▸ pow_le_pow_left₀ (abs_nonneg _) (hd γ) 2
    refine (div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)).trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm γ.degree 2]; ring
  exact h1.trans (mul_le_mul_of_nonneg_left
    (sum_pow_div_factorial_le_exp (multiIndexLtFinset m ρ) (sq_nonneg M)) (sq_nonneg _))

private lemma sum_monomial_sq_div_factorial_le {m ρ : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ unitEuclideanBall m) :
    ∑ γ ∈ multiIndexLtFinset m ρ, (MultiIndex.monomial y.ofLp γ) ^ 2 / (γ.factorial : ℝ) ≤
      Real.exp (m : ℝ) := by
  have h1 : ∑ γ ∈ multiIndexLtFinset m ρ,
      (MultiIndex.monomial y.ofLp γ) ^ 2 / (γ.factorial : ℝ) ≤
      ∑ γ ∈ multiIndexLtFinset m ρ, (1 : ℝ) ^ γ.degree / (γ.factorial : ℝ) :=
    Finset.sum_le_sum fun γ _ ↦ div_le_div_of_nonneg_right (by
      rw [one_pow]; exact (sq_le_one_iff_abs_le_one _).mpr
        (abs_monomial_le_one_of_mem_unitEuclideanBall hy γ)) (Nat.cast_nonneg _)
  exact h1.trans ((sum_pow_div_factorial_le_exp (multiIndexLtFinset m ρ) zero_le_one).trans_eq
    (by rw [mul_one]))

private lemma taylor_matrix_factors {m n₁ n₂ ρ : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin n₁ → EuclideanSpace ℝ (Fin m)) (y : Fin n₂ → EuclideanSpace ℝ (Fin m))
    {C M L s : ℝ} (hs : 0 < s)
    (hd : ∀ i γ, |multiPartialDeriv γ (f (x i)) 0| ≤ C * M ^ γ.degree * L)
    (hy : ∀ j, y j ∈ unitEuclideanBall m) :
    ∃ (k : ℕ) (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ),
      k = (multiIndexLtFinset m ρ).card ∧
      (∀ i j, (A * Bᵀ) i j = taylorPolyMulti (f (x i)) ρ (y j)) ∧
      (∀ i, ∑ l : Fin k, (A i l) ^ 2 ≤ (C * L / s) ^ 2 * Real.exp ((m : ℝ) * M ^ 2)) ∧
      (∀ j, ∑ l : Fin k, (B j l) ^ 2 ≤ s ^ 2 * Real.exp (m : ℝ)) := by
  let k : ℕ := (multiIndexLtFinset m ρ).card
  let e : Fin k ≃ {γ : MultiIndex m // γ ∈ multiIndexLtFinset m ρ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (multiIndexLtFinset m ρ))).symm
  let A : Matrix (Fin n₁) (Fin k) ℝ := Matrix.of fun i l ↦
    multiPartialDeriv (e l).1 (f (x i)) 0 / (s * Real.sqrt ((e l).1.factorial : ℝ))
  let B : Matrix (Fin n₂) (Fin k) ℝ := Matrix.of fun j l ↦
    s * (MultiIndex.monomial (y j).ofLp (e l).1 / Real.sqrt ((e l).1.factorial : ℝ))
  refine ⟨k, A, B, rfl, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, A, B]
    rw [Fintype.sum_equiv e _ (fun γ ↦ multiPartialDeriv γ.1 (f (x i)) 0 *
        (MultiIndex.monomial (y j).ofLp γ.1 / (γ.1.factorial : ℝ))) (fun l ↦ by
      rw [mul_div_assoc', div_mul_div_comm, mul_assoc s, Real.mul_self_sqrt (Nat.cast_nonneg _),
        mul_left_comm _ s, mul_div_mul_left _ _ hs.ne', mul_div_assoc]),
      Finset.sum_coe_sort (multiIndexLtFinset m ρ) (fun γ ↦ multiPartialDeriv γ (f (x i)) 0 *
        (MultiIndex.monomial (y j).ofLp γ / (γ.factorial : ℝ))), taylorPolyMulti_def]
  · rw [Fintype.sum_equiv e _ (fun γ ↦
        (1 / s ^ 2) * ((multiPartialDeriv γ.1 (f (x i)) 0) ^ 2 / (γ.1.factorial : ℝ)))
      (fun l ↦ by simp [A, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring),
      Finset.sum_coe_sort (multiIndexLtFinset m ρ) (fun γ ↦
        (1 / s ^ 2) * ((multiPartialDeriv γ (f (x i)) 0) ^ 2 / (γ.factorial : ℝ))),
      ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_multiPartialDeriv_sq_div_factorial_le (hd i))
      (by positivity)).trans_eq (by ring)
  · rw [Fintype.sum_equiv e _ (fun γ ↦
        s ^ 2 * ((MultiIndex.monomial (y j).ofLp γ.1) ^ 2 / (γ.1.factorial : ℝ)))
      (fun l ↦ by simp [B, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]),
      Finset.sum_coe_sort (multiIndexLtFinset m ρ) (fun γ ↦
        s ^ 2 * ((MultiIndex.monomial (y j).ofLp γ) ^ 2 / (γ.factorial : ℝ))),
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_monomial_sq_div_factorial_le (hy j)) (sq_nonneg s)

/-- Multivariate Taylor remainder bound for smooth bivariate functions on $\mathbb{B}_m^2$. -/
theorem example_multi_dimensions_taylor_bound {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitEuclideanBall m, ContDiffOn ℝ (⊤ : ℕ∞) (f x) (unitEuclideanBall m))
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitEuclideanBall m, ∀ γ : MultiIndex m, ∀ y ∈ unitEuclideanBall m,
      |multiPartialDeriv γ (f x) y| ≤ C * M ^ γ.degree * linfNormOnBallM f)
    (ρ : ℕ) {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitEuclideanBall m) (hy : y ∈ unitEuclideanBall m) :
    |f x y - taylorPolyMulti (f x) ρ y| ≤
      C * (((m : ℝ) * M) ^ ρ / (ρ.factorial : ℝ)) * linfNormOnBallM f := by
  have hL : 0 ≤ linfNormOnBallM f := linfNormOnBallM_nonneg hbdd
  rcases Nat.eq_zero_or_pos ρ with rfl | hρ
  · simpa using (abs_le_linfNormOnBallM hbdd hx hy).trans (le_mul_of_one_le_left hL hC)
  · refine (taylor_eval_bound_multi hρ (hsmooth x hx) (B := C * linfNormOnBallM f)
      (M := M) (by positivity) hM.le (fun γ hγ z hz ↦ ?_) hy).trans_eq (by ring)
    have hd := hderiv x hx γ z hz; rw [mem_multiIndexEqFinset_iff.mp hγ] at hd
    exact hd.trans_eq (by ring)

/-- Slicewise $L^\infty(\mathbb{B}_m)$ Taylor remainder bound for smooth bivariate functions on
$\mathbb{B}_m^2$. -/
theorem example_multi_dimensions_taylor_sup_bound {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitEuclideanBall m, ContDiffOn ℝ (⊤ : ℕ∞) (f x) (unitEuclideanBall m))
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitEuclideanBall m, ∀ γ : MultiIndex m, ∀ y ∈ unitEuclideanBall m,
      |multiPartialDeriv γ (f x) y| ≤ C * M ^ γ.degree * linfNormOnBallM f)
    (ρ : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ unitEuclideanBall m) :
    supAbsOn (unitEuclideanBall m) (fun y ↦ f x y - taylorPolyMulti (f x) ρ y) ≤
      C * (((m : ℝ) * M) ^ ρ / (ρ.factorial : ℝ)) * linfNormOnBallM f :=
  supAbsOn_le ⟨0, zero_mem_unitEuclideanBall m⟩ fun _ hy ↦
    example_multi_dimensions_taylor_bound hbdd hsmooth hC hM hderiv ρ hx hy

/-- Unconditional Stirling tail bound for the multivariate Taylor remainder when $\rho \ge e^2 m
M$. -/
theorem example_multi_dimensions_stirling_bound {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitEuclideanBall m, ContDiffOn ℝ (⊤ : ℕ∞) (f x) (unitEuclideanBall m))
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitEuclideanBall m, ∀ γ : MultiIndex m, ∀ y ∈ unitEuclideanBall m,
      |multiPartialDeriv γ (f x) y| ≤ C * M ^ γ.degree * linfNormOnBallM f)
    {ρ : ℕ} (hρ : Real.exp 1 ^ 2 * (m : ℝ) * M ≤ (ρ : ℝ)) :
    supAbsOn (unitEuclideanBall m ×ˢ unitEuclideanBall m)
        (fun p ↦ f p.1 p.2 - taylorPolyMulti (f p.1) ρ p.2) ≤
      C * Real.exp (-(ρ : ℝ)) * linfNormOnBallM f ∧
    ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m,
      |f x y - taylorPolyMulti (f x) ρ y| ≤ C * Real.exp (-(ρ : ℝ)) * linfNormOnBallM f := by
  have := linfNormOnBallM_nonneg hbdd
  have := (pow_div_factorial_lt_exp_neg (mul_pos (Nat.cast_pos.mpr hm) hM) (by linarith)).le
  have hpt : ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m,
      |f x y - taylorPolyMulti (f x) ρ y| ≤ C * Real.exp (-(ρ : ℝ)) * linfNormOnBallM f :=
    fun x hx y hy ↦ (example_multi_dimensions_taylor_bound hbdd hsmooth hC hM hderiv ρ hx
      hy).trans (by gcongr)
  exact ⟨supAbsOn_le ⟨(0, 0), Set.mk_mem_prod (zero_mem_unitEuclideanBall m)
    (zero_mem_unitEuclideanBall m)⟩ fun _ hp ↦ hpt _ hp.1 _ hp.2, hpt⟩

/-- Strict Stirling tail bound for the multivariate Taylor remainder when $f$ does not vanish
identically on $\mathbb{B}_m^2$ and $\rho \ge e^2 m M$. -/
theorem example_multi_dimensions_stirling_lt_of_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitEuclideanBall m, ContDiffOn ℝ (⊤ : ℕ∞) (f x) (unitEuclideanBall m))
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitEuclideanBall m, ∀ γ : MultiIndex m, ∀ y ∈ unitEuclideanBall m,
      |multiPartialDeriv γ (f x) y| ≤ C * M ^ γ.degree * linfNormOnBallM f)
    (hne : ∃ x₀ ∈ unitEuclideanBall m, ∃ y₀ ∈ unitEuclideanBall m, f x₀ y₀ ≠ 0)
    {ρ : ℕ} (hρ : Real.exp 1 ^ 2 * (m : ℝ) * M ≤ (ρ : ℝ)) :
    supAbsOn (unitEuclideanBall m ×ˢ unitEuclideanBall m)
        (fun p ↦ f p.1 p.2 - taylorPolyMulti (f p.1) ρ p.2) <
      C * Real.exp (-(ρ : ℝ)) * linfNormOnBallM f ∧
    ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m,
      |f x y - taylorPolyMulti (f x) ρ y| < C * Real.exp (-(ρ : ℝ)) * linfNormOnBallM f := by
  have := linfNormOnBallM_pos_of_ne_zero hbdd hne
  have := pow_div_factorial_lt_exp_neg (mul_pos (Nat.cast_pos.mpr hm) hM) (by linarith)
  have hstrict : C * (((m : ℝ) * M) ^ ρ / (ρ.factorial : ℝ)) * linfNormOnBallM f <
      C * Real.exp (-(ρ : ℝ)) * linfNormOnBallM f := by gcongr
  exact ⟨(supAbsOn_le ⟨(0, 0), Set.mk_mem_prod (zero_mem_unitEuclideanBall m)
      (zero_mem_unitEuclideanBall m)⟩ fun _ hp ↦
      example_multi_dimensions_taylor_bound hbdd hsmooth hC hM hderiv ρ hp.1 hp.2).trans_lt
      hstrict, fun _ hx _ hy ↦
    (example_multi_dimensions_taylor_bound hbdd hsmooth hC hM hderiv ρ hx hy).trans_lt hstrict⟩

/-- Combinatorial rank-$\binom{m + \rho - 1}{m}$ matrix approximation from multivariate Taylor
truncation. -/
theorem example_multi_dimensions_matrix_bound {m n₁ n₂ ρ : ℕ} (hρ : 1 ≤ ρ)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitEuclideanBall m, ContDiffOn ℝ (⊤ : ℕ∞) (f x) (unitEuclideanBall m))
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitEuclideanBall m, ∀ γ : MultiIndex m, ∀ y ∈ unitEuclideanBall m,
      |multiPartialDeriv γ (f x) y| ≤ C * M ^ γ.degree * linfNormOnBallM f)
    (x : Fin n₁ → EuclideanSpace ℝ (Fin m)) (hx : ∀ i, x i ∈ unitEuclideanBall m)
    (y : Fin n₂ → EuclideanSpace ℝ (Fin m)) (hy : ∀ j, y j ∈ unitEuclideanBall m) :
    ∃ G : Matrix (Fin n₁) (Fin n₂) ℝ,
      G.rank ≤ Nat.choose (m + ρ - 1) m ∧
      (funcGenMatrix f x y - G).linfNorm ≤
        C * (((m : ℝ) * M) ^ ρ / (ρ.factorial : ℝ)) * linfNormOnBallM f := by
  obtain ⟨k, A, B, hk, hAB, _, _⟩ := taylor_matrix_factors (ρ := ρ) f x y zero_lt_one
    (fun i γ ↦ hderiv (x i) (hx i) γ 0 (zero_mem_unitEuclideanBall m)) hy
  have := linfNormOnBallM_nonneg hbdd
  refine ⟨A * Bᵀ, ((Matrix.rank_le_iff_exists_eq_mul (A * Bᵀ) k).mpr ⟨A, Bᵀ, rfl⟩).trans
      (by rw [hk, card_multiIndexLtFinset hρ]),
    (Matrix.linfNorm_le_iff (by positivity) _).mpr fun i j ↦ ?_⟩
  simp only [Matrix.sub_apply, funcGenMatrix_apply, hAB i j]
  exact example_multi_dimensions_taylor_bound hbdd hsmooth hC hM hderiv ρ (hx i) (hy j)

/-- $\varepsilon$-accuracy combinatorial rank bound
$\binom{m + \rho_* - 1}{m}$ with $\rho_* = \lceil \max\{\log(C / \varepsilon), e^2 m M\}
\rceil$. -/
theorem example_multi_dimensions_eps_rank_bound {m n₁ n₂ : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitEuclideanBall m, ContDiffOn ℝ (⊤ : ℕ∞) (f x) (unitEuclideanBall m))
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitEuclideanBall m, ∀ γ : MultiIndex m, ∀ y ∈ unitEuclideanBall m,
      |multiPartialDeriv γ (f x) y| ≤ C * M ^ γ.degree * linfNormOnBallM f)
    {ε : ℝ} (hε : 0 < ε)
    (x : Fin n₁ → EuclideanSpace ℝ (Fin m)) (hx : ∀ i, x i ∈ unitEuclideanBall m)
    (y : Fin n₂ → EuclideanSpace ℝ (Fin m)) (hy : ∀ j, y j ∈ unitEuclideanBall m) :
    let ρ_star : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * (m : ℝ) * M)⌉₊
    1 ≤ ρ_star ∧
      ∃ G : Matrix (Fin n₁) (Fin n₂) ℝ,
        G.rank ≤ Nat.choose (m + ρ_star - 1) m ∧
        (funcGenMatrix f x y - G).linfNorm ≤ ε * linfNormOnBallM f := by
  intro ρ_star; have hρ1 : 1 ≤ ρ_star :=
    Nat.ceil_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  have hexp_le := mul_exp_neg_le_of_log_le (C := C) (by linarith) hε (r := (ρ_star : ℝ))
    ((le_max_left _ _).trans (Nat.le_ceil _))
  obtain ⟨G, hGrank, hGerr⟩ :=
    example_multi_dimensions_matrix_bound hρ1 hbdd hsmooth hC hM hderiv x hx y hy
  have := (pow_div_factorial_lt_exp_neg (mul_pos (Nat.cast_pos.mpr hm) hM)
    (by linarith [(le_max_right _ _).trans (Nat.le_ceil _ : _ ≤ (ρ_star : ℝ))])).le
  have hL := linfNormOnBallM_nonneg hbdd
  exact ⟨hρ1, G, hGrank, hGerr.trans ((by gcongr : C * (((m : ℝ) * M) ^ ρ_star /
    (ρ_star.factorial : ℝ)) * linfNormOnBallM f ≤ C * Real.exp (-(ρ_star : ℝ)) *
      linfNormOnBallM f).trans (mul_le_mul_of_nonneg_right hexp_le hL))⟩

/-- Combinatorial-to-exponential rank upper inequalities
$\binom{m + \rho - 1}{m} \le e^m (1 + (\rho - 1)/m)^m \le e^{m + \rho - 1}$ for $m, \rho \ge 1$,
strict on the second step when $\rho \ge 2$ and strictly smaller end-to-end for all $m, \rho \ge
1$. -/
theorem analytical_rank_bound_ineq {m ρ : ℕ} (hm : 1 ≤ m) (hρ : 1 ≤ ρ) :
    ((Nat.choose (m + ρ - 1) m : ℝ) ≤
        Real.exp (m : ℝ) * (1 + ((ρ : ℝ) - 1) / (m : ℝ)) ^ m) ∧
      (Real.exp (m : ℝ) * (1 + ((ρ : ℝ) - 1) / (m : ℝ)) ^ m ≤
        Real.exp ((m : ℝ) + (ρ : ℝ) - 1)) ∧
      (2 ≤ ρ →
        Real.exp (m : ℝ) * (1 + ((ρ : ℝ) - 1) / (m : ℝ)) ^ m <
          Real.exp ((m : ℝ) + (ρ : ℝ) - 1)) ∧
      ((Nat.choose (m + ρ - 1) m : ℝ) < Real.exp ((m : ℝ) + (ρ : ℝ) - 1)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ_one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hcast : ((m + ρ - 1 : ℕ) : ℝ) = (m : ℝ) + (ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m + ρ), Nat.cast_add, Nat.cast_one]
  have h1 : (Nat.choose (m + ρ - 1) m : ℝ) ≤
      Real.exp (m : ℝ) * (1 + ((ρ : ℝ) - 1) / (m : ℝ)) ^ m := by
    have hpow_le := div_le_div_of_nonneg_left (a := ((m + ρ - 1 : ℕ) : ℝ) ^ m) (by positivity)
      (pow_pos (div_pos hm_pos (Real.exp_pos 1)) m) (pow_div_exp_lt_factorial hm).le
    refine (Nat.choose_le_pow_div (α := ℝ) m (m + ρ - 1)).trans (hpow_le.trans_eq ?_)
    rw [show (1 : ℝ) + ((ρ : ℝ) - 1) / (m : ℝ) = ((m : ℝ) + (ρ : ℝ) - 1) / (m : ℝ) by
      field_simp; ring, hcast, div_pow, div_pow, ← Real.exp_nat_mul, mul_one]; field_simp
  have hbase_pos : 0 < 1 + ((ρ : ℝ) - 1) / (m : ℝ) := by positivity
  have hexp_eq : Real.exp (m : ℝ) * (Real.exp (((ρ : ℝ) - 1) / (m : ℝ))) ^ m =
      Real.exp ((m : ℝ) + (ρ : ℝ) - 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; field_simp; ring
  have h2 : Real.exp (m : ℝ) * (1 + ((ρ : ℝ) - 1) / (m : ℝ)) ^ m ≤
      Real.exp ((m : ℝ) + (ρ : ℝ) - 1) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_pos.le
      (by linarith [Real.add_one_le_exp (((ρ : ℝ) - 1) / (m : ℝ))]) m)
      (Real.exp_pos _).le).trans_eq hexp_eq
  have h3 : 2 ≤ ρ → Real.exp (m : ℝ) * (1 + ((ρ : ℝ) - 1) / (m : ℝ)) ^ m <
      Real.exp ((m : ℝ) + (ρ : ℝ) - 1) := fun hρ2 ↦ by
    have hρ_two : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ2
    have hlt := Real.add_one_lt_exp (x := ((ρ : ℝ) - 1) / (m : ℝ))
      (div_ne_zero (by linarith) hm_pos.ne')
    exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) hbase_pos.le (by omega))
      (Real.exp_pos _)).trans_eq hexp_eq
  refine ⟨h1, h2, h3, ?_⟩
  rcases (by omega : ρ = 1 ∨ 2 ≤ ρ) with rfl | hρ2
  · simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, Real.one_lt_exp_iff]; linarith
  · exact h1.trans_lt (h3 hρ2)

/-- Purely analytical exponential rank bound `(G.rank : ℝ) < exp(m + ρ_* - 1)` from
multivariate Taylor truncation and combinatorial rank bounds. -/
theorem example_multi_dimensions_analytical_bound {m n₁ n₂ : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitEuclideanBall m, ContDiffOn ℝ (⊤ : ℕ∞) (f x) (unitEuclideanBall m))
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitEuclideanBall m, ∀ γ : MultiIndex m, ∀ y ∈ unitEuclideanBall m,
      |multiPartialDeriv γ (f x) y| ≤ C * M ^ γ.degree * linfNormOnBallM f)
    {ε : ℝ} (hε : 0 < ε)
    (x : Fin n₁ → EuclideanSpace ℝ (Fin m)) (hx : ∀ i, x i ∈ unitEuclideanBall m)
    (y : Fin n₂ → EuclideanSpace ℝ (Fin m)) (hy : ∀ j, y j ∈ unitEuclideanBall m) :
    let ρ_star : ℕ := ⌈max (Real.log (C / ε)) (Real.exp 1 ^ 2 * (m : ℝ) * M)⌉₊
    ∃ G : Matrix (Fin n₁) (Fin n₂) ℝ,
      (G.rank : ℝ) < Real.exp ((m : ℝ) + (ρ_star : ℝ) - 1) ∧
      (funcGenMatrix f x y - G).linfNorm ≤ ε * linfNormOnBallM f := by
  intro ρ_star; obtain ⟨hρ1, G, hGrank, hGerr⟩ :=
    example_multi_dimensions_eps_rank_bound hm hbdd hsmooth hC hM hderiv hε x hx y hy
  exact ⟨G, (Nat.cast_le.mpr hGrank).trans_lt (analytical_rank_bound_ineq hm hρ1).2.2.2, hGerr⟩

/-! ### Udell–Townsend Bounds: Lemma 2.2, Theorem 2.1, and Theorem 2.3 -/

/-- Explicit latent-variable-model constant $C_u(m, C, M) = C^2 e^{m M^2} + C^2 m^m + 1$ for
Udell–Townsend factorizations. -/
noncomputable def utConstU (m : ℕ) (C M : ℝ) : ℝ :=
  C ^ 2 * Real.exp ((m : ℝ) * M ^ 2) + C ^ 2 * (m : ℝ) ^ m + 1

/-- Definitional characterization of `utConstU`. -/
theorem utConstU_def (m : ℕ) (C M : ℝ) :
    utConstU m C M = C ^ 2 * Real.exp ((m : ℝ) * M ^ 2) + C ^ 2 * (m : ℝ) ^ m + 1 := by rfl

/-- Explicit strict lower bound $C^2 m^m < C_u(m, C, M)$. -/
theorem mul_pow_lt_utConstU (m : ℕ) (C M : ℝ) : C ^ 2 * (m : ℝ) ^ m < utConstU m C M := by
  rw [utConstU_def]; linarith [show 0 ≤ C ^ 2 * Real.exp ((m : ℝ) * M ^ 2) by positivity]

/-- Explicit latent-variable-model constant $C_v(m) = e^m + m^m + 1$ for Udell–Townsend
factorizations. -/
noncomputable def utConstV (m : ℕ) : ℝ := Real.exp (m : ℝ) + (m : ℝ) ^ m + 1

/-- Definitional characterization of `utConstV`. -/
theorem utConstV_def (m : ℕ) : utConstV m = Real.exp (m : ℝ) + (m : ℝ) ^ m + 1 := by rfl

/-- Explicit strict lower bound $m^m < C_v(m)$. -/
theorem pow_lt_utConstV (m : ℕ) : (m : ℝ) ^ m < utConstV m := by
  rw [utConstV_def]; linarith [Real.exp_pos (m : ℝ)]

/-- Multivariate Taylor rank-$k$ factorization $G(i, j) = u_i^\top v_j$ with $k \le (\rho + 1)
m^\rho$, $\rho \le \max\{2 e m M, \log_2(C / \varepsilon)\} + 1$, and LVM-only factor norms
$\|u_i\|_2^2 \le C_u \|f\|_{L^\infty(\mathbb{B}_m^2)}$ and
$\|v_j\|_2^2 \le C_v \|f\|_{L^\infty(\mathbb{B}_m^2)}$. -/
theorem lemma_ut {m n₁ n₂ : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitEuclideanBall m, ContDiffOn ℝ (⊤ : ℕ∞) (f x) (unitEuclideanBall m))
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitEuclideanBall m, ∀ γ : MultiIndex m, ∀ y ∈ unitEuclideanBall m,
      |multiPartialDeriv γ (f x) y| ≤ C * M ^ γ.degree * linfNormOnBallM f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : Fin n₁ → EuclideanSpace ℝ (Fin m)) (hx : ∀ i, x i ∈ unitEuclideanBall m)
    (y : Fin n₂ → EuclideanSpace ℝ (Fin m)) (hy : ∀ j, y j ∈ unitEuclideanBall m) :
    ∃ ρ : ℕ, 1 ≤ ρ ∧
      (ρ : ℝ) ≤ max (2 * Real.exp 1 * (m : ℝ) * M) (Real.logb 2 (C / ε)) + 1 ∧
      ∃ k : ℕ, k ≤ (ρ + 1) * m ^ ρ ∧
        ∃ (u : Fin n₁ → Fin k → ℝ) (v : Fin n₂ → Fin k → ℝ),
          let G : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.of fun i j ↦ u i ⬝ᵥ v j
          G.rank ≤ (ρ + 1) * m ^ ρ ∧
            (funcGenMatrix f x y - G).linfNorm ≤ ε * linfNormOnBallM f ∧
            (∀ i : Fin n₁, ∑ l : Fin k, (u i l) ^ 2 ≤ utConstU m C M * linfNormOnBallM f) ∧
            (∀ j : Fin n₂, ∑ l : Fin k, (v j l) ^ 2 ≤ utConstV m * linfNormOnBallM f) := by
  let ρ : ℕ := ⌈max (2 * Real.exp 1 * (m : ℝ) * M) (Real.logb 2 (C / ε))⌉₊
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hC_pos : 0 < C := by linarith
  have hmax_pos : 0 < max (2 * Real.exp 1 * (m : ℝ) * M) (Real.logb 2 (C / ε)) :=
    lt_of_lt_of_le (Real.logb_pos one_lt_two ((one_lt_div hε0).mpr (by linarith)))
      (le_max_right _ _)
  have hρ1 : 1 ≤ ρ := Nat.ceil_pos.mpr hmax_pos
  have hρ_ub : (ρ : ℝ) ≤ max (2 * Real.exp 1 * (m : ℝ) * M) (Real.logb 2 (C / ε)) + 1 :=
    (Nat.ceil_lt_add_one hmax_pos.le).le
  have hk_le : (multiIndexLtFinset m ρ).card ≤ (ρ + 1) * m ^ ρ := by
    rw [multiIndexLtFinset_eq_biUnion,
      Finset.card_biUnion (pairwiseDisjoint_multiIndexEqFinset m ρ)]
    refine (Finset.sum_le_sum fun t ht ↦ (card_multiIndexEqFinset_le_pow m t).trans
      (Nat.pow_le_pow_right hm (Finset.mem_range.mp ht).le)).trans ?_
    simpa [Finset.sum_const, smul_eq_mul] using Nat.mul_le_mul_right (m ^ ρ) (Nat.le_succ ρ)
  have herr_coeff : C * (((m : ℝ) * M) ^ ρ / (ρ.factorial : ℝ)) ≤ ε := by
    have hρ_pos : (0 : ℝ) < ρ := by exact_mod_cast hρ1
    have h1 : ((m : ℝ) * M) ^ ρ / (ρ.factorial : ℝ) ≤ (Real.exp 1 * m * M / ρ) ^ ρ :=
      (div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg hm_pos.le hM.le) ρ)
        (pow_pos (div_pos hρ_pos (Real.exp_pos 1)) ρ) (pow_div_exp_lt_factorial hρ1).le).trans_eq
        (by rw [← div_pow]; congr 1; field_simp)
    have h2 : (Real.exp 1 * (m : ℝ) * M / (ρ : ℝ)) ^ ρ ≤ (1 / 2 : ℝ) ^ ρ :=
      pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ hρ_pos zero_lt_two).mpr
        (by linarith [((le_max_left _ _).trans (Nat.le_ceil _ : _ ≤ (ρ : ℝ)))])) ρ
    have h3 : (1 / 2 : ℝ) ^ ρ ≤ ε / C := by
      rw [one_div, inv_pow, ← inv_div C ε]
      exact inv_anti₀ (div_pos hC_pos hε0) ((Real.rpow_natCast (2 : ℝ) ρ).symm ▸
        (Real.logb_le_iff_le_rpow one_lt_two (div_pos hC_pos hε0)).mp
          ((le_max_right _ _).trans (Nat.le_ceil _)))
    exact (mul_le_mul_of_nonneg_left ((h1.trans h2).trans h3) hC_pos.le).trans_eq
      (mul_div_cancel₀ ε hC_pos.ne')
  let L : ℝ := linfNormOnBallM f; have hL_nonneg : 0 ≤ L := linfNormOnBallM_nonneg hbdd
  by_cases hL0 : L = 0
  · refine ⟨ρ, hρ1, hρ_ub, (multiIndexLtFinset m ρ).card, hk_le, 0, 0,
      by simp [show (Matrix.of fun (_ : Fin n₁) (_ : Fin n₂) ↦ (0 : ℝ)) = 0 from rfl],
      (Matrix.linfNorm_le_iff (mul_nonneg hε0.le hL_nonneg) _).mpr fun i j ↦ by
        simpa [L, hL0] using abs_le_linfNormOnBallM hbdd (hx i) (hy j),
      fun _ ↦ by simp [L, hL0], fun _ ↦ by simp [L, hL0]⟩
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    obtain ⟨k, A, B, hk_eq, hAB, hA, hB⟩ := taylor_matrix_factors (ρ := ρ) f x y
      (Real.sqrt_pos.mpr hL_pos)
      (fun i γ ↦ hderiv (x i) (hx i) γ 0 (zero_mem_unitEuclideanBall m)) hy
    have hGU : (Matrix.of fun i j ↦ A i ⬝ᵥ B j) = A * Bᵀ := by
      ext i j; simp [Matrix.mul_apply, dotProduct]
    refine ⟨ρ, hρ1, hρ_ub, k, hk_eq ▸ hk_le, A, B,
      ((Matrix.rank_le_iff_exists_eq_mul _ k).mpr ⟨A, Bᵀ, hGU⟩).trans (hk_eq ▸ hk_le),
      (Matrix.linfNorm_le_iff (mul_nonneg hε0.le hL_pos.le) _).mpr fun i j ↦ by
        simp only [Matrix.sub_apply, funcGenMatrix_apply,
          (congrFun (congrFun hGU i) j).trans (hAB i j)]
        exact (example_multi_dimensions_taylor_bound hbdd hsmooth hC hM hderiv ρ
          (hx i) (hy j)).trans (mul_le_mul_of_nonneg_right herr_coeff hL_pos.le),
      fun i ↦ (hA i).trans ?_, fun j ↦ (hB j).trans ?_⟩
    · rw [div_pow, mul_pow, Real.sq_sqrt hL_pos.le, utConstU_def,
        show C ^ 2 * L ^ 2 / L * Real.exp ((m : ℝ) * M ^ 2) =
          C ^ 2 * Real.exp ((m : ℝ) * M ^ 2) * L by field_simp [hL_pos.ne']]
      nlinarith [show 0 ≤ (C ^ 2 * (m : ℝ) ^ m + 1) * L by positivity]
    · rw [Real.sq_sqrt hL_pos.le, mul_comm L, utConstV_def]
      nlinarith [show 0 ≤ ((m : ℝ) ^ m + 1) * L by positivity]

/-- Existence of LVM-only constants $C_u > C^2 m^m$ and $C_v > m^m$ yielding rank
$\lceil 8 \log(n_1 + n_2 + 1) (1 + 2(C_u + C_v + 1)/\varepsilon)^2 \rceil$ approximations for all
$\varepsilon \in (0, 1)$ and $n_1, n_2 \ge 1$. -/
theorem theorem_ut {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitEuclideanBall m, ContDiffOn ℝ (⊤ : ℕ∞) (f x) (unitEuclideanBall m))
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitEuclideanBall m, ∀ γ : MultiIndex m, ∀ y ∈ unitEuclideanBall m,
      |multiPartialDeriv γ (f x) y| ≤ C * M ^ γ.degree * linfNormOnBallM f) :
    ∃ C_u C_v : ℝ, C ^ 2 * (m : ℝ) ^ m < C_u ∧ (m : ℝ) ^ m < C_v ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (x : Fin n₁ → EuclideanSpace ℝ (Fin m)),
          (∀ i, x i ∈ unitEuclideanBall m) → ∀ (y : Fin n₂ → EuclideanSpace ℝ (Fin m)),
          (∀ j, y j ∈ unitEuclideanBall m) →
          let r : ℕ := ⌈8 * Real.log ((n₁ : ℝ) + (n₂ : ℝ) + 1) *
            (1 + 2 * (C_u + C_v + 1) / ε) ^ 2⌉₊
          ∃ G : Matrix (Fin n₁) (Fin n₂) ℝ, G.rank ≤ r ∧
            (funcGenMatrix f x y - G).linfNorm ≤ ε * linfNormOnBallM f := by
  let C_u : ℝ := utConstU m C M; let C_v : ℝ := utConstV m
  refine ⟨C_u, C_v, mul_pow_lt_utConstU m C M, pow_lt_utConstV m, ?_⟩
  intro ε hε0 hε1 n₁ n₂ _ _ x hx y hy r
  let L : ℝ := linfNormOnBallM f; have hL_nonneg : 0 ≤ L := linfNormOnBallM_nonneg hbdd
  have hCu_pos : 0 < C_u := lt_of_le_of_lt (by positivity) (mul_pow_lt_utConstU m C M)
  have hCv_pos : 0 < C_v := lt_of_le_of_lt (by positivity) (pow_lt_utConstV m)
  let ε₁ : ℝ := ε / 2
  obtain ⟨_, _, _, k, _, u, v, _, hG₀err, hu, hv⟩ :=
    lemma_ut hm hbdd hsmooth hC hM hderiv (half_pos hε0) (by change ε / 2 < 1; linarith) x hx y hy
  let A := Matrix.of u; let B := Matrix.of v
  let G₀ : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.of fun i j ↦ u i ⬝ᵥ v j
  have hG₀_eq : A * Bᵀ = G₀ := by ext i j; simp [G₀, A, B, Matrix.mul_apply, dotProduct]
  have hA_norm : A.maxRowEuclideanNorm ≤ Real.sqrt (C_u * L) :=
    (A.maxRowEuclideanNorm_le_iff (Real.sqrt_nonneg _)).mpr fun i ↦
      Real.sqrt_le_sqrt (by simpa [A, Real.norm_eq_abs, sq_abs] using hu i)
  have hB_norm : B.maxRowEuclideanNorm ≤ Real.sqrt (C_v * L) :=
    (B.maxRowEuclideanNorm_le_iff (Real.sqrt_nonneg _)).mpr fun j ↦
      Real.sqrt_le_sqrt (by simpa [B, Real.norm_eq_abs, sq_abs] using hv j)
  let ε₂ : ℝ := ε / (C_u + C_v + 1)
  have hε₂0 : 0 < ε₂ := div_pos hε0 (by linarith)
  have hε₂1 : ε₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨G, hGrank, hGerr⟩ := Matrix.exists_rank_le_linfNorm_mul_transpose_sub_le hε₂0 hε₂1 A B
  have hn₁ : (1 : ℝ) ≤ n₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n₁)
  have hn₂ : (1 : ℝ) ≤ n₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n₂)
  have hlog_nonneg : 0 ≤ Real.log ((n₁ : ℝ) + (n₂ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) ≤ 2 * Real.log ((n₁ : ℝ) + (n₂ : ℝ) + 1) :=
    (Real.log_le_log (by positivity) (show 3 * (n₁ : ℝ) * (n₂ : ℝ) ≤
      ((n₁ : ℝ) + (n₂ : ℝ) + 1) ^ 2 by nlinarith [sq_nonneg ((n₁ : ℝ) - (n₂ : ℝ))])).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hrank_real : 9 * Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) / ε₂ ^ 2 ≤
      8 * Real.log ((n₁ : ℝ) + (n₂ : ℝ) + 1) * (1 + 2 * (C_u + C_v + 1) / ε) ^ 2 := by
    let X : ℝ := (C_u + C_v + 1) / ε; have hX : 0 ≤ X := by positivity
    rw [show 9 * Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) / ε₂ ^ 2 =
        9 * Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) * X ^ 2 by
      simp only [ε₂, X, div_eq_mul_inv]; field_simp]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
        (sq_nonneg X)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (by nlinarith : 18 * X ^ 2 ≤ 8 * (1 + 2 * X) ^ 2)
        hlog_nonneg).trans_eq (by ring))
  have hamgm : Real.sqrt (C_u * C_v) ≤ (C_u + C_v + 1) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (C_u - C_v)]⟩
  have hGerr_L : (G₀ - G).linfNorm ≤ ε₁ * L := by
    have hprod : Real.sqrt (C_u * L) * Real.sqrt (C_v * L) = Real.sqrt (C_u * C_v) * L := by
      rw [← Real.sqrt_mul (mul_nonneg hCu_pos.le hL_nonneg),
        show C_u * L * (C_v * L) = (C_u * C_v) * L ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg hCu_pos.le hCv_pos.le), Real.sqrt_sq hL_nonneg]
    have h1 : (G₀ - G).linfNorm ≤ ε₂ * (Real.sqrt (C_u * L) * Real.sqrt (C_v * L)) :=
      (hG₀_eq ▸ hGerr).trans (by rw [mul_assoc]; gcongr; exact B.maxRowEuclideanNorm_nonneg)
    exact (h1.trans_eq (by rw [hprod])).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hamgm hL_nonneg) hε₂0.le).trans_eq
      (by simp only [ε₁, ε₂]; field_simp))
  exact ⟨G, hGrank.trans (by
      rw [Matrix.srebroShraibmanRank_apply, Fintype.card_fin, Fintype.card_fin]
      exact Nat.ceil_mono hrank_real),
    ((show funcGenMatrix f x y - G = (funcGenMatrix f x y - G₀) + (G₀ - G) by abel) ▸
      Matrix.linfNorm_add_le _ _).trans
      ((add_le_add hG₀err hGerr_L).trans_eq (by simp [ε₁]; ring))⟩

/-- Improved exponential rank bound $\lceil 9 \log(3 n_1 n_2) \frac{C^2}{\varepsilon^2}
e^{m(1 + M^2)} \rceil$ via multivariate Taylor series, random bilinear compression, and
sequential compactness. -/
theorem theorem_ut_tighter {m n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x ∈ unitEuclideanBall m, ∀ y ∈ unitEuclideanBall m, |f x y| ≤ B)
    (hsmooth : ∀ x ∈ unitEuclideanBall m, ContDiffOn ℝ (⊤ : ℕ∞) (f x) (unitEuclideanBall m))
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (hderiv : ∀ x ∈ unitEuclideanBall m, ∀ γ : MultiIndex m, ∀ y ∈ unitEuclideanBall m,
      |multiPartialDeriv γ (f x) y| ≤ C * M ^ γ.degree * linfNormOnBallM f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : Fin n₁ → EuclideanSpace ℝ (Fin m)) (hx : ∀ i, x i ∈ unitEuclideanBall m)
    (y : Fin n₂ → EuclideanSpace ℝ (Fin m)) (hy : ∀ j, y j ∈ unitEuclideanBall m) :
    let r : ℕ := ⌈9 * Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) * (C ^ 2 / ε ^ 2) *
      Real.exp ((m : ℝ) * (1 + M ^ 2))⌉₊
    ∃ G : Matrix (Fin n₁) (Fin n₂) ℝ, G.rank ≤ r ∧
      (funcGenMatrix f x y - G).linfNorm ≤ ε * linfNormOnBallM f := by
  intro r
  let L : ℝ := linfNormOnBallM f; have hL_nonneg : 0 ≤ L := linfNormOnBallM_nonneg hbdd
  by_cases hL0 : L = 0
  · refine ⟨0, by simp, ?_⟩
    rw [sub_zero, Matrix.linfNorm_le_iff (mul_nonneg hε0.le hL_nonneg)]; intro i j
    simpa [funcGenMatrix_apply, L, hL0] using abs_le_linfNormOnBallM hbdd (hx i) (hy j)
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    have hC_pos : 0 < C := by linarith
    let ε_tilde : ℝ := ε * C⁻¹ * Real.exp (-((m : ℝ) / 2) * (1 + M ^ 2))
    have hε_tilde0 : 0 < ε_tilde := by positivity
    have hε_tilde1 : ε_tilde < 1 := by
      have h1 : C⁻¹ * Real.exp (-((m : ℝ) / 2) * (1 + M ^ 2)) ≤ 1 :=
        (mul_le_mul (inv_le_one_of_one_le₀ hC)
          (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg M]))
          (by positivity) zero_le_one).trans_eq (one_mul 1)
      nlinarith
    have hr_eq : Matrix.srebroShraibmanRank n₁ n₂ ε_tilde = r := by
      rw [Matrix.srebroShraibmanRank_apply]; congr 1
      rw [show ε_tilde ^ 2 = ε ^ 2 * C⁻¹ ^ 2 * Real.exp (-((m : ℝ) * (1 + M ^ 2))) by
          simp only [ε_tilde, mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf,
        div_eq_mul_inv, mul_inv, mul_inv, Real.exp_neg, inv_inv, inv_pow, inv_inv]; ring
    refine exists_rank_le_of_forall_pos_linfNorm_sub_le
      (mul_nonneg hε0.le hL_pos.le) fun δ hδ ↦ ?_
    let ρ : ℕ := ⌈max 1 (max (Real.exp 1 ^ 2 * ((m : ℝ) * M)) (Real.log (C * L / δ)))⌉₊
    have hρ1 : 1 ≤ ρ := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have hδ_bound : C * (((m : ℝ) * M) ^ ρ / (ρ.factorial : ℝ)) * L ≤ δ := by
      have := pow_div_factorial_le_exp_neg (mul_nonneg (Nat.cast_nonneg m) hM.le) hρ1
        (((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_ceil _))
      have hexp_le := mul_exp_neg_le_of_log_le (C := C * L) (mul_pos hC_pos hL_pos) hδ
        (r := (ρ : ℝ)) (((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_ceil _))
      exact ((by gcongr : C * (((m : ℝ) * M) ^ ρ / (ρ.factorial : ℝ)) * L ≤
        C * Real.exp (-(ρ : ℝ)) * L).trans_eq (by ring)).trans hexp_le
    obtain ⟨_, A, B, _, hAB, hA, hB⟩ := taylor_matrix_factors (ρ := ρ) f x y zero_lt_one
      (fun i γ ↦ hderiv (x i) (hx i) γ 0 (zero_mem_unitEuclideanBall m)) hy
    have hA_norm : A.maxRowEuclideanNorm ≤ C * L * Real.exp (((m : ℝ) / 2) * M ^ 2) :=
      (A.maxRowEuclideanNorm_le_iff (by positivity)).mpr fun i ↦
        (Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs, sq_abs] using hA i)).trans_eq (by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hC_pos.le hL_pos.le),
            Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 2; ring)
    have hB_norm : B.maxRowEuclideanNorm ≤ Real.exp ((m : ℝ) / 2) :=
      (B.maxRowEuclideanNorm_le_iff (Real.exp_pos _).le).mpr fun j ↦
        (Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs, sq_abs] using hB j)).trans_eq
          (by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring)
    obtain ⟨G, hGrank, hGerr⟩ :=
      Matrix.exists_rank_le_linfNorm_mul_transpose_sub_le hε_tilde0 hε_tilde1 A B
    have hG_eps : (A * Bᵀ - G).linfNorm ≤ ε * L := by
      refine (hGerr.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA_norm hε_tilde0.le) hB_norm
        B.maxRowEuclideanNorm_nonneg (by positivity))).trans_eq ?_
      rw [show ε_tilde * (C * L * Real.exp (((m : ℝ) / 2) * M ^ 2)) * Real.exp ((m : ℝ) / 2) =
        ε * L * (C⁻¹ * C) * Real.exp (-((m : ℝ) / 2) * (1 + M ^ 2) +
          ((m : ℝ) / 2 * M ^ 2 + (m : ℝ) / 2)) by simp only [ε_tilde, Real.exp_add]; ring,
        inv_mul_cancel₀ hC_pos.ne', show -((m : ℝ) / 2) * (1 + M ^ 2) +
          ((m : ℝ) / 2 * M ^ 2 + (m : ℝ) / 2) = 0 by ring, Real.exp_zero, mul_one, mul_one]
    have hF_tay : (funcGenMatrix f x y - A * Bᵀ).linfNorm ≤ δ :=
      (Matrix.linfNorm_le_iff hδ.le _).mpr fun i j ↦ by
        simp only [Matrix.sub_apply, funcGenMatrix_apply, hAB i j]
        exact (example_multi_dimensions_taylor_bound hbdd hsmooth hC hM hderiv ρ
          (hx i) (hy j)).trans hδ_bound
    exact ⟨G, by simpa only [Fintype.card_fin, hr_eq] using hGrank,
      ((show funcGenMatrix f x y - G = (funcGenMatrix f x y - A * Bᵀ) + (A * Bᵀ - G) by abel) ▸
        Matrix.linfNorm_add_le _ _).trans ((add_le_add hF_tay hG_eps).trans_eq (add_comm _ _))⟩

end Papers.arxiv_2407_03250
