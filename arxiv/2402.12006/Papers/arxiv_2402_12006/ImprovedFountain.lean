module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.Ekeland
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.Analysis.BrouwerDegree.Borsuk
import PaperLib.Analysis.CalculusOfVariations.MountainPass
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Gu–Zhou Improved Fountain Theorem

This module formalizes Proposition 3.1 of Shen, Squassina, and Zeng
(`arXiv:2402.12006`), the **Improved Fountain Theorem** of Gu and Zhou
(*Adv. Nonlinear Stud.* **17** (2017), 727–738, Theorem 2.1), on a real Hilbert space
`X = Y ⊕⊥ Z` equipped with the auxiliary `τ`-norm
`‖u‖_τ = max { ∑_{j=0}^∞ 2^{-(j+1)} |⟪P u, e_j⟫|, ‖Q u‖ }`:

1. Orthogonal decomposition `X = Y_k ⊕⊥ Z_k` along finite-dimensional truncations
   `Y_k = Y ⊕ span {f_0, …, f_{k-1}}` and `Z_k = (span {f_0, …, f_{k-1}})ᗮ ∩ Z`.
2. Seminorm/norm axioms for `tauNorm`, comparison `‖u‖_τ ≤ ‖u‖`, equality on `Z`, and
   `τ`-sequential compactness of bounded balls `B_k = {u ∈ Y_k | ‖u‖ ≤ ρ}`.
3. The Borsuk–Ulam intersection lemma (`exists_mem_fountainZ_sphere_of_mem_Gamma`) showing
   every `τ`-continuous odd map `γ : B_k → X` fixing `∂B_k` intersects `{u ∈ Z_k | ‖u‖ = r}`
   for `0 < r < ρ`.
4. The Gu–Zhou Improved Fountain Theorem (`improvedFountainTheorem`), producing an unbounded
   sequence of critical points `u_k` of an even $C^1$ functional `Φ` satisfying `(PS)_c`, weak
   sequential continuity of `Φ'`, `τ`-upper semicontinuity, and linking conditions `(A₁)`–`(A₄)`.

## Main declarations

* `Papers.arxiv_2402_12006.FountainSplitting`: orthogonal projection splitting `X = Y ⊕⊥ Z`
  with complete orthonormal-or-zero sequence `e` in `Y` and Hilbert basis `f` of `Z`.
* `Papers.arxiv_2402_12006.fountainFinZ`, `Papers.arxiv_2402_12006.fountainY`,
  `Papers.arxiv_2402_12006.fountainZ`: finite-dimensional increments and orthogonal complements.
* `Papers.arxiv_2402_12006.tauNorm`, `Papers.arxiv_2402_12006.tauDist`:
  the Gu–Zhou `τ`-norm and `τ`-distance on `X`.
* `Papers.arxiv_2402_12006.FountainBall`, `Papers.arxiv_2402_12006.FountainBallPt`,
  `Papers.arxiv_2402_12006.FountainShiftMap`: `τ`-compact balls `B_k` and minimax maps `Γ_k`.
* `Papers.arxiv_2402_12006.tendsto_toWeakSpace_of_isBounded_of_tauNorm`:
  bounded `τ`-convergence implies weak convergence in `X`.
* `Papers.arxiv_2402_12006.exists_mem_fountainZ_sphere_of_mem_Gamma`: intersection lemma via
  `BrouwerDegree.brouwerDegree_ne_zero_of_odd_on`.
* `Papers.arxiv_2402_12006.improvedFountainTheorem`: Proposition 3.1.

## Source correspondence

* `LMX24.tex`
  (`\section{Proofs of the main results}`, lines 818–846):
  * `τ`-norm Eq. (16) (lines 828–831): `tauNorm`.
  * Subspaces `Y_k` and `Z_k` (lines 842–846): `fountainFinZ`, `fountainY`, `fountainZ`.
  * Proposition 3.1 (lines 818–835): `improvedFountainTheorem`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Real NNReal

namespace Papers.arxiv_2402_12006

/-! ### Orthogonal Splitting `X = Y ⊕ Z` and Subspaces `Y_k`, `Z_k` -/

section OrthogonalSplitting

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Orthogonal splitting `X = Y ⊕⊥ Z` with complementary orthogonal projections `P`, `Q`, a
complete orthonormal-or-zero sequence `e : ℕ → X` in `Y`, and a countable Hilbert basis `f` of
`Z`. Allowing `e j = 0` for large `j` covers both finite- and infinite-dimensional `Y`. -/
structure FountainSplitting (P Q : X →L[ℝ] X) (e : ℕ → X) (Y Z : Submodule ℝ X)
    (f : HilbertBasis ℕ ℝ Z) : Prop where
  range_P : LinearMap.range (P : X →ₗ[ℝ] X) = Y
  range_Q : LinearMap.range (Q : X →ₗ[ℝ] X) = Z
  proj_add : ∀ u : X, P u + Q u = u
  proj_P_idem : ∀ u : X, P (P u) = P u
  proj_Q_idem : ∀ u : X, Q (Q u) = Q u
  proj_P_Q : ∀ u : X, P (Q u) = 0
  proj_Q_P : ∀ u : X, Q (P u) = 0
  inner_P_Q : ∀ u v : X, ⟪P u, Q v⟫_ℝ = 0
  e_mem : ∀ j : ℕ, e j ∈ Y
  norm_e_le_one : ∀ j : ℕ, ‖e j‖ ≤ 1
  inner_e_orth : ∀ i j : ℕ, i ≠ j → ⟪e i, e j⟫_ℝ = 0
  e_complete : ∀ y ∈ Y, (∀ j : ℕ, ⟪y, e j⟫_ℝ = 0) → y = 0

/-- Finite-dimensional span of the first `k` basis vectors `f 0, …, f (k - 1)` in `X`. -/
@[expose] def fountainFinZ {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z) (k : ℕ) : Submodule ℝ X :=
  Submodule.span ℝ (Set.range fun i : Fin k ↦ (f i : X))

/-- Definitional formula for `fountainFinZ`. -/
theorem fountainFinZ_def {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z) (k : ℕ) :
    fountainFinZ f k = Submodule.span ℝ (Set.range fun i : Fin k ↦ (f i : X)) := rfl

/-- The `k`-th fountain subspace `Y_k = Y ⊕ span {f 0, …, f (k - 1)}`. -/
@[expose] def fountainY (Y : Submodule ℝ X) {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z) (k : ℕ) :
    Submodule ℝ X :=
  Y ⊔ fountainFinZ f k

/-- Definitional formula for `fountainY`. -/
theorem fountainY_def (Y : Submodule ℝ X) {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z) (k : ℕ) :
    fountainY Y f k = Y ⊔ fountainFinZ f k := rfl

/-- The `k`-th complementary tail subspace `Z_k = (span {f 0, …, f (k - 1)})ᗮ ⊓ Z`. -/
@[expose] def fountainZ {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z) (k : ℕ) : Submodule ℝ X :=
  (fountainFinZ f k)ᗮ ⊓ Z

/-- Definitional formula for `fountainZ`. -/
theorem fountainZ_def {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z) (k : ℕ) :
    fountainZ f k = (fountainFinZ f k)ᗮ ⊓ Z := rfl

section SplittingProps

variable {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X} {f : HilbertBasis ℕ ℝ Z}

lemma FountainSplitting.mem_Y_iff (h : FountainSplitting P Q e Y Z f) {u : X} :
    u ∈ Y ↔ P u = u := by
  rw [← h.range_P, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ h.proj_P_idem x, fun hu ↦ ⟨u, hu⟩⟩

lemma FountainSplitting.mem_Z_iff (h : FountainSplitting P Q e Y Z f) {u : X} :
    u ∈ Z ↔ Q u = u := by
  rw [← h.range_Q, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ h.proj_Q_idem x, fun hu ↦ ⟨u, hu⟩⟩

lemma FountainSplitting.proj_P_mem (h : FountainSplitting P Q e Y Z f) (u : X) : P u ∈ Y :=
  h.range_P ▸ LinearMap.mem_range_self (P : X →ₗ[ℝ] X) u

lemma FountainSplitting.proj_Q_mem (h : FountainSplitting P Q e Y Z f) (u : X) : Q u ∈ Z :=
  h.range_Q ▸ LinearMap.mem_range_self (Q : X →ₗ[ℝ] X) u

lemma FountainSplitting.proj_Q_eq_zero_of_mem_Y (h : FountainSplitting P Q e Y Z f) {u : X}
    (hu : u ∈ Y) : Q u = 0 := by
  rw [← h.mem_Y_iff.mp hu, h.proj_Q_P]

lemma FountainSplitting.proj_P_eq_zero_of_mem_Z (h : FountainSplitting P Q e Y Z f) {u : X}
    (hu : u ∈ Z) : P u = 0 := by
  rw [← h.mem_Z_iff.mp hu, h.proj_P_Q]

lemma FountainSplitting.inner_eq_zero_of_mem (h : FountainSplitting P Q e Y Z f) {y z : X}
    (hy : y ∈ Y) (hz : z ∈ Z) : ⟪y, z⟫_ℝ = 0 := by
  rw [← h.mem_Y_iff.mp hy, ← h.mem_Z_iff.mp hz, h.inner_P_Q]

lemma FountainSplitting.norm_sq_eq (h : FountainSplitting P Q e Y Z f) (u : X) :
    ‖u‖ ^ 2 = ‖P u‖ ^ 2 + ‖Q u‖ ^ 2 := by
  have hu : u = P u + Q u := (h.proj_add u).symm
  calc ‖u‖ ^ 2 = ⟪P u + Q u, P u + Q u⟫_ℝ := by rw [← hu, real_inner_self_eq_norm_sq]
    _ = ⟪P u, P u⟫_ℝ + ⟪P u, Q u⟫_ℝ + (⟪Q u, P u⟫_ℝ + ⟪Q u, Q u⟫_ℝ) := by
        rw [inner_add_left, inner_add_right, inner_add_right]
    _ = ‖P u‖ ^ 2 + ‖Q u‖ ^ 2 := by
        have h1 : ⟪P u, Q u⟫_ℝ = 0 := h.inner_P_Q u u
        have h2 : ⟪Q u, P u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.inner_P_Q u u
        rw [h1, h2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring

lemma FountainSplitting.norm_proj_P_le (h : FountainSplitting P Q e Y Z f) (u : X) :
    ‖P u‖ ≤ ‖u‖ := by
  have hsq : ‖P u‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith [h.norm_sq_eq u, sq_nonneg ‖Q u‖]
  nlinarith [norm_nonneg (P u), norm_nonneg u]

lemma FountainSplitting.norm_proj_Q_le (h : FountainSplitting P Q e Y Z f) (u : X) :
    ‖Q u‖ ≤ ‖u‖ := by
  have hsq : ‖Q u‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith [h.norm_sq_eq u, sq_nonneg ‖P u‖]
  nlinarith [norm_nonneg (Q u), norm_nonneg u]

lemma FountainSplitting.isClosed_Y (h : FountainSplitting P Q e Y Z f) : IsClosed (Y : Set X) := by
  have heq : (Y : Set X) = {u : X | Q u = 0} := by
    ext u
    refine ⟨fun hu ↦ h.proj_Q_eq_zero_of_mem_Y hu, fun hu ↦ h.mem_Y_iff.mpr ?_⟩
    have := h.proj_add u
    rw [hu, add_zero] at this
    exact this
  rw [heq]
  exact isClosed_eq Q.continuous continuous_const

lemma FountainSplitting.isClosed_Z (h : FountainSplitting P Q e Y Z f) : IsClosed (Z : Set X) := by
  have heq : (Z : Set X) = {u : X | P u = 0} := by
    ext u
    refine ⟨fun hu ↦ h.proj_P_eq_zero_of_mem_Z hu, fun hu ↦ h.mem_Z_iff.mpr ?_⟩
    have := h.proj_add u
    rw [hu, zero_add] at this
    exact this
  rw [heq]
  exact isClosed_eq P.continuous continuous_const

lemma fountainFinZ_le_Z (f : HilbertBasis ℕ ℝ Z) (k : ℕ) : fountainFinZ f k ≤ Z := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact (f i).2

/-- Orthogonal projection onto `fountainFinZ f k` in `X`. -/
def projFinZ {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z) (k : ℕ) : X →L[ℝ] X :=
  ∑ i : Fin k, (innerSL ℝ (f i : X)).smulRight (f i : X)

lemma projFinZ_apply {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z) (k : ℕ) (u : X) :
    projFinZ f k u = ∑ i : Fin k, ⟪(f i : X), u⟫_ℝ • (f i : X) := by
  simp [projFinZ]

lemma projFinZ_mem {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z) (k : ℕ) (u : X) :
    projFinZ f k u ∈ fountainFinZ f k := by
  rw [projFinZ_apply]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma sub_projFinZ_mem_fountainZ (k : ℕ) {z : X} (hz : z ∈ Z) :
    z - projFinZ f k z ∈ fountainZ f k := by
  refine ⟨(Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_,
    Submodule.sub_mem Z hz (fountainFinZ_le_Z f k (projFinZ_mem f k z))⟩
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    rw [inner_sub_right, projFinZ_apply, inner_sum]
    have horth : ∀ j : Fin k, ⟪(f i : X), ⟪(f j : X), z⟫_ℝ • (f j : X)⟫_ℝ =
        if j = i then ⟪(f i : X), z⟫_ℝ else 0 := fun j ↦ by
      rw [inner_smul_right]
      have hinner : ⟪(f i : X), (f j : X)⟫_ℝ = ⟪f i, f j⟫_ℝ := rfl
      rw [hinner, orthonormal_iff_ite.mp f.orthonormal (i : ℕ) (j : ℕ)]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hji : j = i := Fin.ext hij.symm
        subst hji
        simp
      · have hji : j ≠ i := fun heq ↦ hij (congrArg Fin.val heq.symm)
        simp [hij, hji]
    simp [horth]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- Orthogonal decomposition `X = Y_k ⊕⊥ Z_k`: orthogonality of `fountainY Y f k` and
`fountainZ f k`. -/
theorem inner_eq_zero_of_mem_fountainY_fountainZ (h : FountainSplitting P Q e Y Z f) (k : ℕ)
    {y z : X} (hy : y ∈ fountainY Y f k) (hz : z ∈ fountainZ f k) : ⟪y, z⟫_ℝ = 0 := by
  rw [fountainY_def, Submodule.mem_sup] at hy
  rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rw [inner_add_left, h.inner_eq_zero_of_mem hy₁ hz.2, zero_add]
  exact Submodule.inner_right_of_mem_orthogonal hy₂ hz.1

/-- Orthogonal decomposition `X = Y_k ⊕⊥ Z_k`: `IsCompl (fountainY Y f k) (fountainZ f k)`. -/
theorem isCompl_fountainY_fountainZ (h : FountainSplitting P Q e Y Z f) (k : ℕ) :
    IsCompl (fountainY Y f k) (fountainZ f k) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro u ⟨huY, huZ⟩
    have h0 := inner_eq_zero_of_mem_fountainY_fountainZ h k huY huZ
    exact inner_self_eq_zero.mp h0
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro u
    have hu : u = (P u + projFinZ f k (Q u)) + (Q u - projFinZ f k (Q u)) := by
      calc u = P u + Q u := (h.proj_add u).symm
        _ = (P u + projFinZ f k (Q u)) + (Q u - projFinZ f k (Q u)) := by abel
    rw [hu]
    refine Submodule.add_mem_sup ?_ (sub_projFinZ_mem_fountainZ k (h.proj_Q_mem u))
    exact Submodule.add_mem_sup (h.proj_P_mem u) (projFinZ_mem f k (Q u))

end SplittingProps

end OrthogonalSplitting

/-! ### The `τ`-Norm and Compactness of `B_k` -/

section TauNorm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The Gu–Zhou `τ`-norm `‖u‖_τ = max { ∑_{j=0}^∞ 2^{-(j+1)} |⟪P u, e_j⟫|, ‖Q u‖ }`. -/
@[expose] def tauNorm (P Q : X →L[ℝ] X) (e : ℕ → X) (u : X) : ℝ :=
  max (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ|) ‖Q u‖

/-- Definitional formula for `tauNorm`. -/
theorem tauNorm_def (P Q : X →L[ℝ] X) (e : ℕ → X) (u : X) :
    tauNorm P Q e u = max (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ|) ‖Q u‖ := rfl

section TauNormProps

variable {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X} {f : HilbertBasis ℕ ℝ Z}

lemma summable_half_pow_succ : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) := by
  have hs : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa only [pow_succ'] using hs.mul_left (1 / 2 : ℝ)

lemma tsum_half_pow_succ : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) = 1 := by
  have hs : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num

lemma summable_tauNorm_term (h : FountainSplitting P Q e Y Z f) (u : X) :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ|) := by
  refine (summable_half_pow_succ.mul_right ‖P u‖).of_nonneg_of_le
    (fun j ↦ by positivity) (fun j ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |⟪P u, e j⟫_ℝ| ≤ ‖P u‖ * ‖e j‖ := abs_real_inner_le_norm (P u) (e j)
    _ ≤ ‖P u‖ * 1 := mul_le_mul_of_nonneg_left (h.norm_e_le_one j) (norm_nonneg _)
    _ = ‖P u‖ := mul_one _

@[simp]
theorem tauNorm_nonneg (P Q : X →L[ℝ] X) (e : ℕ → X) (u : X) :
    0 ≤ tauNorm P Q e u :=
  (norm_nonneg (Q u)).trans (le_max_right _ _)

@[simp]
theorem tauNorm_zero (P Q : X →L[ℝ] X) (e : ℕ → X) :
    tauNorm P Q e 0 = 0 := by
  simp [tauNorm]

@[simp]
theorem tauNorm_neg (P Q : X →L[ℝ] X) (e : ℕ → X) (u : X) :
    tauNorm P Q e (-u) = tauNorm P Q e u := by
  simp [tauNorm]

@[simp]
theorem tauNorm_smul (P Q : X →L[ℝ] X) (e : ℕ → X) (c : ℝ) (u : X) :
    tauNorm P Q e (c • u) = |c| * tauNorm P Q e u := by
  rw [tauNorm_def, tauNorm_def]
  have htsum : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * |⟪P (c • u), e j⟫_ℝ|) =
      |c| * ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ| := by
    rw [← tsum_mul_left]
    congr 1 with j
    rw [map_smul, inner_smul_left, RCLike.conj_to_real, abs_mul]
    ring
  rw [htsum, map_smul, norm_smul, Real.norm_eq_abs, mul_max_of_nonneg _ _ (abs_nonneg c)]

theorem tauNorm_add_le (h : FountainSplitting P Q e Y Z f) (u v : X) :
    tauNorm P Q e (u + v) ≤ tauNorm P Q e u + tauNorm P Q e v := by
  rw [tauNorm_def]
  refine max_le ?_ ?_
  · have hle : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * |⟪P (u + v), e j⟫_ℝ|) ≤
        ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ| +
          (1 / 2 : ℝ) ^ (j + 1) * |⟪P v, e j⟫_ℝ|) := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_tauNorm_term h (u + v))
        ((summable_tauNorm_term h u).add (summable_tauNorm_term h v))
      rw [map_add, inner_add_left, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    rw [(summable_tauNorm_term h u).tsum_add (summable_tauNorm_term h v)] at hle
    exact hle.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [map_add]
    exact (norm_add_le (Q u) (Q v)).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem tauNorm_sub_le (h : FountainSplitting P Q e Y Z f) (u v : X) :
    tauNorm P Q e (u - v) ≤ tauNorm P Q e u + tauNorm P Q e v := by
  rw [sub_eq_add_neg, ← tauNorm_neg (P := P) (Q := Q) (e := e) v]
  exact tauNorm_add_le h u (-v)

theorem tauNorm_le_norm (h : FountainSplitting P Q e Y Z f) (u : X) :
    tauNorm P Q e u ≤ ‖u‖ := by
  refine max_le ?_ (h.norm_proj_Q_le u)
  have hle : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ|) ≤
      ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * ‖P u‖ := by
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_tauNorm_term h u)
      (summable_half_pow_succ.mul_right ‖P u‖)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |⟪P u, e j⟫_ℝ| ≤ ‖P u‖ * ‖e j‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖P u‖ * 1 := mul_le_mul_of_nonneg_left (h.norm_e_le_one j) (norm_nonneg _)
      _ = ‖P u‖ := mul_one _
  rw [tsum_mul_right, tsum_half_pow_succ, one_mul] at hle
  exact hle.trans (h.norm_proj_P_le u)

theorem tauNorm_eq_zero_iff (h : FountainSplitting P Q e Y Z f) (u : X) :
    tauNorm P Q e u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ hu ▸ tauNorm_zero P Q e⟩
  have hQ0 : Q u = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans_eq h0)
  have hPsum0 : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ|) = 0 :=
    le_antisymm ((le_max_left _ _).trans_eq h0) (tsum_nonneg fun _ ↦ by positivity)
  have hP0 : P u = 0 := h.e_complete (P u) (h.proj_P_mem u) fun j ↦ by
    have hj : (1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ| ≤ 0 :=
      ((summable_tauNorm_term h u).le_tsum j fun _ _ ↦ by positivity).trans hPsum0.le
    have hj0 : (1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ| = 0 :=
      le_antisymm hj (by positivity)
    rcases mul_eq_zero.mp hj0 with hpow | habs
    · exact absurd hpow (by positivity)
    · exact abs_eq_zero.mp habs
  rw [← h.proj_add u, hP0, hQ0, add_zero]

theorem tauNorm_eq_norm_of_mem_Z (h : FountainSplitting P Q e Y Z f) {u : X} (hu : u ∈ Z) :
    tauNorm P Q e u = ‖u‖ := by
  rw [tauNorm_def, h.proj_P_eq_zero_of_mem_Z hu, h.mem_Z_iff.mp hu]
  simp

lemma abs_inner_proj_P_le_tauNorm (P Q : X →L[ℝ] X) (e : ℕ → X) (h : FountainSplitting P Q e Y Z f)
    (u : X) (j : ℕ) : |⟪P u, e j⟫_ℝ| ≤ (2 : ℝ) ^ (j + 1) * tauNorm P Q e u := by
  have hterm : (1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ| ≤
      ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * |⟪P u, e i⟫_ℝ| :=
    (summable_tauNorm_term h u).le_tsum j fun _ _ ↦ by positivity
  have hle : (1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ| ≤ tauNorm P Q e u :=
    hterm.trans (le_max_left _ _)
  have hpow : (2 : ℝ) ^ (j + 1) * ((1 / 2 : ℝ) ^ (j + 1) * |⟪P u, e j⟫_ℝ|) = |⟪P u, e j⟫_ℝ| := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [← hpow]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end TauNormProps

end TauNorm

section BallCompactness

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The Gu–Zhou `τ`-metric distance `tauNorm P Q e (u - v)` on `X`. -/
@[expose] def tauDist (P Q : X →L[ℝ] X) (e : ℕ → X) (u v : X) : ℝ := tauNorm P Q e (u - v)

/-- Definitional formula for `tauDist`. -/
theorem tauDist_def (P Q : X →L[ℝ] X) (e : ℕ → X) (u v : X) :
    tauDist P Q e u v = tauNorm P Q e (u - v) := rfl

/-- The norm-bounded ball `{u ∈ fountainY Y f m | ‖u‖ ≤ ρ}` inside `Y_m`. -/
@[expose] def FountainBall (Y : Submodule ℝ X) {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z)
    (m : ℕ) (ρ : ℝ) : Set X := {u | u ∈ fountainY Y f m ∧ ‖u‖ ≤ ρ}

/-- Definitional formula for `FountainBall`. -/
theorem fountainBall_def (Y : Submodule ℝ X) {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z)
    (m : ℕ) (ρ : ℝ) : FountainBall Y f m ρ = {u | u ∈ fountainY Y f m ∧ ‖u‖ ≤ ρ} := rfl

/-- Membership characterization for `FountainBall`. -/
@[simp] theorem mem_fountainBall_iff {Y : Submodule ℝ X} {Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} {m : ℕ} {ρ : ℝ} {u : X} :
    u ∈ FountainBall Y f m ρ ↔ u ∈ fountainY Y f m ∧ ‖u‖ ≤ ρ := Iff.rfl

/-- Subtype wrapper on `FountainBall Y f m ρ` equipped with the `τ`-metric `tauDist`,
antipodal negation, and `τ`-compactness, keeping custom metric instances isolated from `X`. -/
@[ext]
structure FountainBallPt {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} (h : FountainSplitting P Q e Y Z f) (m : ℕ) (ρ : ℝ) where
  /-- Underlying vector in `X`. -/
  val : X
  /-- Proof that `val` belongs to `FountainBall Y f m ρ`. -/
  prop : val ∈ FountainBall Y f m ρ

/-- Projection of a `FountainBallPt` constructed by `⟨x, hx⟩`. -/
@[simp] theorem FountainBallPt.val_mk {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} {h : FountainSplitting P Q e Y Z f} {m : ℕ} {ρ : ℝ}
    (x : X) (hx : x ∈ FountainBall Y f m ρ) : (⟨x, hx⟩ : FountainBallPt h m ρ).val = x := rfl

/-- Antipodal negation on `FountainBallPt`. -/
instance instNegFountainBallPt {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} (h : FountainSplitting P Q e Y Z f) (m : ℕ) (ρ : ℝ) :
    Neg (FountainBallPt h m ρ) where
  neg u := ⟨-u.val, (fountainY Y f m).neg_mem u.prop.1, by simpa using u.prop.2⟩

/-- Negation on `FountainBallPt` is involutive. -/
instance instInvolutiveNegFountainBallPt {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} (h : FountainSplitting P Q e Y Z f) (m : ℕ) (ρ : ℝ) :
    InvolutiveNeg (FountainBallPt h m ρ) where
  neg_neg u := by ext; exact neg_neg u.val

/-- Underlying vector of `-u` for `u : FountainBallPt`. -/
@[simp] theorem FountainBallPt.val_neg {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} {h : FountainSplitting P Q e Y Z f} {m : ℕ} {ρ : ℝ}
    (u : FountainBallPt h m ρ) : (-u).val = -u.val := rfl

/-- The `τ`-metric `tauDist` on `FountainBallPt`. -/
instance instMetricSpaceFountainBallPt {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} (h : FountainSplitting P Q e Y Z f) (m : ℕ) (ρ : ℝ) :
    MetricSpace (FountainBallPt h m ρ) where
  dist u v := tauDist P Q e u.val v.val
  dist_self u := by simp [tauDist]
  dist_comm u v := by simp only [tauDist]; rw [← neg_sub v.val u.val, tauNorm_neg]
  dist_triangle u v w := by
    simp only [tauDist]; rw [show u.val - w.val = (u.val - v.val) + (v.val - w.val) by abel]
    exact tauNorm_add_le h _ _
  eq_of_dist_eq_zero {u v} h0 := by
    ext; exact sub_eq_zero.mp ((tauNorm_eq_zero_iff h _).mp (by simpa [tauDist] using h0))

/-- Characterization of `dist` on `FountainBallPt` in terms of `tauDist`. -/
@[simp] theorem FountainBallPt.dist_eq {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} {h : FountainSplitting P Q e Y Z f} {m : ℕ} {ρ : ℝ}
    (u v : FountainBallPt h m ρ) : dist u v = tauDist P Q e u.val v.val := rfl

/-- Comparison between `dist` on `FountainBallPt` and the Hilbert norm on `X`. -/
theorem FountainBallPt.dist_le_norm {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} {h : FountainSplitting P Q e Y Z f} {m : ℕ} {ρ : ℝ}
    (u v : FountainBallPt h m ρ) : dist u v ≤ ‖u.val - v.val‖ := tauNorm_le_norm h _

private lemma surjective_inclusionInDoubleDual (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := fun φ ↦ by
  let L := φ.comp (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ E).symm L, ContinuousLinearMap.ext fun g ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective g
  change ((InnerProductSpace.toDual ℝ E) y) ((InnerProductSpace.toDual ℝ E).symm L) =
    φ ((InnerProductSpace.toDual ℝ E) y)
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

private lemma mem_fountainFinZ_proj_Q_of_mem_fountainY {P Q : X →L[ℝ] X} {e : ℕ → X}
    {Y Z : Submodule ℝ X} {f : HilbertBasis ℕ ℝ Z} (h : FountainSplitting P Q e Y Z f)
    {m : ℕ} {w : X} (hw : w ∈ fountainY Y f m) : Q w ∈ fountainFinZ f m := by
  rcases Submodule.mem_sup.mp (fountainY_def Y f m ▸ hw) with ⟨y, hy, z, hz, rfl⟩
  rwa [map_add, h.proj_Q_eq_zero_of_mem_Y hy, zero_add, h.mem_Z_iff.mp (fountainFinZ_le_Z f m hz)]

private lemma tsum_half_pow_nat_add (N : ℕ) :
    ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N + 1) = (1 / 2 : ℝ) ^ N := by
  rw [show (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + N + 1)) =
    fun j ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (j + 1) by ext j; ring,
    tsum_mul_left, tsum_half_pow_succ, mul_one]

/-- Every sequence in `FountainBallPt` has a `τ`-convergent subsequence when `X` is complete. -/
instance instSeqCompactSpaceFountainBallPt [CompleteSpace X] {P Q : X →L[ℝ] X} {e : ℕ → X}
    {Y Z : Submodule ℝ X} {f : HilbertBasis ℕ ℝ Z} (h : FountainSplitting P Q e Y Z f)
    (m : ℕ) (ρ : ℝ) : SeqCompactSpace (FountainBallPt h m ρ) := by
  refine ⟨fun u _ ↦ ?_⟩
  obtain ⟨_, ⟨u_w, hu_w_ball, rfl⟩, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall (surjective_inclusionInDoubleDual X) 0 ρ))
      (x := fun n ↦ toWeakSpace ℝ X (u n).val) fun n ↦
        mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (u n).prop.2)
  have _ : FiniteDimensional ℝ ↥(fountainFinZ f m) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range fun i : Fin m ↦ (f i : X))
  obtain ⟨⟨q, hq_fin⟩, -, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
    (isCompact_closedBall (0 : ↥(fountainFinZ f m)) ρ).isSeqCompact
      (x := fun n ↦ (⟨Q (u (φ₁ n)).val,
        mem_fountainFinZ_proj_Q_of_mem_fountainY h (u (φ₁ n)).prop.1⟩ : ↥(fountainFinZ f m)))
      fun n ↦ mem_closedBall_zero_iff.mpr ((h.norm_proj_Q_le _).trans (u (φ₁ n)).prop.2)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hweak_φ : Tendsto (fun n ↦ toWeakSpace ℝ X (u (φ n)).val) atTop
      (𝓝 (toWeakSpace ℝ X u_w)) := hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hQ_lim : Tendsto (fun n ↦ Q (u (φ n)).val) atTop (𝓝 q) :=
    (continuous_subtype_val.tendsto ⟨q, hq_fin⟩).comp hφ₂_lim
  have hQu_eq : Q u_w = q := (toWeakSpace ℝ X).injective <| tendsto_nhds_unique
    ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto (u := fun n ↦ Q (u (φ n)).val)
      (x := Q u_w)).mpr fun g ↦ (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        hweak_φ) ((g : X →L[ℝ] ℝ).comp Q))
    (by simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using
      ((toWeakSpaceCLM ℝ X).continuous.tendsto q).comp hQ_lim)
  let u₀ : FountainBallPt h m ρ := ⟨u_w, by
    rw [← h.proj_add u_w, hQu_eq, fountainY_def]
    exact Submodule.add_mem_sup (h.proj_P_mem u_w) hq_fin, mem_closedBall_zero_iff.mp hu_w_ball⟩
  refine ⟨u₀, trivial, φ, hφ₁_mono.comp hφ₂_mono, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (show Tendsto (fun N : ℕ ↦ (2 * ρ + 1) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1))).eventually (gt_mem_nhds (half_pos hε)) |>.exists
  have hfin : Tendsto (fun n ↦ ∑ j ∈ Finset.range N,
      (1 / 2 : ℝ) ^ (j + 1) * |⟪P ((u (φ n)).val - u₀.val), e j⟫_ℝ|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _j ∈ Finset.range N, (0 : ℝ) by simp]
    refine tendsto_finsetSum (Finset.range N) fun j _ ↦ ?_
    have hg := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak_φ)
      ((innerSL ℝ (e j)).comp P)
    have hsub : Tendsto (fun n ↦ ⟪P ((u (φ n)).val - u₀.val), e j⟫_ℝ) atTop (𝓝 0) := by
      simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_sub, inner_sub_left,
        real_inner_comm (P _)] using hg.sub_const (((innerSL ℝ (e j)).comp P) u_w)
    exact (tendsto_const_nhds.mul hsub.abs).trans_eq (by simp)
  filter_upwards [(by simpa [map_sub, ← hQu_eq] using (hQ_lim.sub_const q).norm :
      Tendsto (fun n ↦ ‖Q ((u (φ n)).val - u₀.val)‖) atTop (𝓝 0)).eventually (gt_mem_nhds hε),
    hfin.eventually (gt_mem_nhds (half_pos hε))] with n hnQ hnP
  rw [Function.comp_apply, FountainBallPt.dist_eq, tauDist_def, tauNorm_def]
  refine max_lt ?_ hnQ
  rw [← (summable_tauNorm_term h ((u (φ n)).val - u₀.val)).sum_add_tsum_nat_add N]
  have hbd : ∀ j, |⟪P ((u (φ n)).val - u₀.val), e (j + N)⟫_ℝ| ≤ 2 * ρ + 1 := fun j ↦
    (abs_real_inner_le_norm _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _)
      (h.norm_e_le_one _)).trans <| (h.norm_proj_P_le _).trans <|
      (norm_sub_le _ _).trans (by linarith [(u (φ n)).prop.2, u₀.prop.2])
  have htail : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N + 1) *
      |⟪P ((u (φ n)).val - u₀.val), e (j + N)⟫_ℝ|) ≤ (2 * ρ + 1) * (1 / 2 : ℝ) ^ N :=
    (Summable.tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_left (hbd j) (pow_nonneg (by norm_num) _))
      ((summable_nat_add_iff N).mpr (summable_tauNorm_term h ((u (φ n)).val - u₀.val)))
      (((summable_nat_add_iff N).mpr summable_half_pow_succ).mul_right (2 * ρ + 1))).trans_eq
      (by rw [tsum_mul_right, tsum_half_pow_nat_add N, mul_comm])
  exact (add_lt_add hnP (htail.trans_lt hN)).trans_eq (add_halves ε)

/-- `FountainBallPt` is compact in the `τ`-metric when `X` is complete. -/
instance instCompactSpaceFountainBallPt [CompleteSpace X] {P Q : X →L[ℝ] X} {e : ℕ → X}
    {Y Z : Submodule ℝ X} {f : HilbertBasis ℕ ℝ Z} (h : FountainSplitting P Q e Y Z f)
    (m : ℕ) (ρ : ℝ) : CompactSpace (FountainBallPt h m ρ) :=
  compactSpace_iff_seqCompactSpace.mpr inferInstance

/-- Norm-bounded sequences converging in `tauNorm` converge weakly in `X`. -/
theorem tendsto_toWeakSpace_of_isBounded_of_tauNorm [CompleteSpace X]
    {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X} {f : HilbertBasis ℕ ℝ Z}
    (hsplit : FountainSplitting P Q e Y Z f) {u : ℕ → X} {u₀ : X}
    (hbdd : Bornology.IsBounded (Set.range u))
    (htau : Tendsto (fun n ↦ tauNorm P Q e (u n - u₀)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro g; obtain ⟨ψ, rfl⟩ := (InnerProductSpace.toDual ℝ X).surjective g
  suffices h0 : Tendsto (fun n ↦ ⟪u n - u₀, ψ⟫_ℝ) atTop (𝓝 0) by
    simpa [InnerProductSpace.toDual_apply_apply, inner_sub_left, real_inner_comm _ ψ] using
      (tendsto_const_nhds (x := ⟪u₀, ψ⟫_ℝ)).add h0
  have hQ_lim : Tendsto (fun n ↦ ⟪u n - u₀, Q ψ⟫_ℝ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [Real.norm_eq_abs, show ⟪u n - u₀, Q ψ⟫_ℝ = ⟪Q (u n - u₀), Q ψ⟫_ℝ by
        conv_lhs => rw [← hsplit.proj_add (u n - u₀), inner_add_left, hsplit.inner_P_Q, zero_add]]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
      ((htau.mul_const ‖Q ψ‖).trans_eq (by simp))
  let E_cl : Submodule ℝ X := (Submodule.span ℝ (Set.range e)).topologicalClosure
  have hP_mem_cl : P ψ ∈ (E_cl : Set X) := by
    have : CompleteSpace ↥E_cl := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    obtain ⟨y₁, hy₁, y₂, hy₂, hsp⟩ := Submodule.exists_add_mem_mem_orthogonal (K := E_cl) (P ψ)
    have hy₁_Y : y₁ ∈ Y := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr <| by rintro _ ⟨j, rfl⟩; exact hsplit.e_mem j)
      hsplit.isClosed_Y hy₁
    have hy₂_0 : y₂ = 0 := hsplit.e_complete y₂
      (by rw [eq_sub_of_add_eq' hsp.symm]; exact Y.sub_mem (hsplit.proj_P_mem ψ) hy₁_Y)
      fun j ↦ (real_inner_comm _ _).trans ((Submodule.mem_orthogonal E_cl y₂).mp hy₂ (e j)
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self j))))
    rwa [hsp, hy₂_0, add_zero]
  have hspan_lim : ∀ v ∈ Submodule.span ℝ (Set.range e),
      Tendsto (fun n ↦ ⟪u n - u₀, v⟫_ℝ) atTop (𝓝 0) := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) ((htau.const_mul ((2 : ℝ) ^ (j + 1))).trans_eq (by simp))
      have hp_eq : ⟪u n - u₀, e j⟫_ℝ = ⟪P (u n - u₀), e j⟫_ℝ := by
        have h0 := hsplit.inner_eq_zero_of_mem (hsplit.e_mem j) (hsplit.proj_Q_mem (u n - u₀))
        rw [real_inner_comm] at h0
        conv_lhs => rw [← hsplit.proj_add (u n - u₀), inner_add_left, h0, add_zero]
      rw [Real.norm_eq_abs, hp_eq]; exact abs_inner_proj_P_le_tauNorm P Q e hsplit (u n - u₀) j
    | zero => simp
    | add _ _ _ _ hx hy => simpa only [inner_add_right, add_zero] using hx.add hy
    | smul c _ _ hx => simpa only [inner_smul_right, mul_zero] using hx.const_mul c
  have hP_lim : Tendsto (fun n ↦ ⟪u n - u₀, P ψ⟫_ℝ) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hbdd.exists_norm_le; let M : ℝ := C + ‖u₀‖ + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ C := (norm_nonneg (u 0)).trans (hC (u 0) (mem_range_self 0)); positivity
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨v, hv_span, hv_dist⟩ :=
      Metric.mem_closure_iff.mp hP_mem_cl (ε / (2 * M)) (by positivity)
    filter_upwards [(hspan_lim v hv_span).abs.eventually
      (gt_mem_nhds (by simpa only [abs_zero] using half_pos hε))] with n hn
    rw [Real.dist_eq, sub_zero]
    have htail : |⟪u n - u₀, P ψ - v⟫_ℝ| ≤ ε / 2 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul ((norm_sub_le _ _).trans (by linarith [hC (u n) (mem_range_self n)]))
        (by simpa [dist_eq_norm] using hv_dist.le) (norm_nonneg _) hM_pos.le).trans_eq
        (by field_simp))
    rw [show ⟪u n - u₀, P ψ⟫_ℝ = ⟪u n - u₀, v⟫_ℝ + ⟪u n - u₀, P ψ - v⟫_ℝ by
      rw [← inner_add_right, add_sub_cancel]]
    exact (abs_add_le _ _).trans_lt (by linarith)
  rw [show (fun n ↦ ⟪u n - u₀, ψ⟫_ℝ) = fun n ↦ ⟪u n - u₀, P ψ⟫_ℝ + ⟪u n - u₀, Q ψ⟫_ℝ by
    ext n; rw [← inner_add_right, hsplit.proj_add]]
  simpa using hP_lim.add hQ_lim

end BallCompactness

/-! ### Minimax Class `Γ_k` and Borsuk–Ulam Intersection Lemma -/

section BorsukIntersection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The Gu–Zhou minimax class `Γ_k` of odd `τ`-to-norm continuous maps `K : B_{k+1} → X`
satisfying `Φ (u - K u) ≤ α₀` on the sphere `‖u‖ = ρ`. -/
@[expose] def FountainShiftMap {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} (h : FountainSplitting P Q e Y Z f) (Φ : X → ℝ) (k : ℕ)
    (ρ α₀ : ℝ) : Set C(FountainBallPt h (k + 1) ρ, X) :=
  {K | (∀ u : FountainBallPt h (k + 1) ρ, K (-u) = -K u) ∧
    (∀ u : FountainBallPt h (k + 1) ρ, ‖u.val‖ = ρ → Φ (u.val - K u) ≤ α₀)}

/-- Definitional formula for `FountainShiftMap`. -/
theorem fountainShiftMap_def {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} (h : FountainSplitting P Q e Y Z f) (Φ : X → ℝ) (k : ℕ)
    (ρ α₀ : ℝ) :
    FountainShiftMap h Φ k ρ α₀ = {K | (∀ u : FountainBallPt h (k + 1) ρ, K (-u) = -K u) ∧
      (∀ u : FountainBallPt h (k + 1) ρ, ‖u.val‖ = ρ → Φ (u.val - K u) ≤ α₀)} := rfl

/-- Membership characterization for `FountainShiftMap`. -/
@[simp] theorem mem_fountainShiftMap_iff {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} {h : FountainSplitting P Q e Y Z f} {Φ : X → ℝ} {k : ℕ}
    {ρ α₀ : ℝ} {K : C(FountainBallPt h (k + 1) ρ, X)} :
    K ∈ FountainShiftMap h Φ k ρ α₀ ↔
      (∀ u : FountainBallPt h (k + 1) ρ, K (-u) = -K u) ∧
        (∀ u : FountainBallPt h (k + 1) ρ, ‖u.val‖ = ρ → Φ (u.val - K u) ≤ α₀) := Iff.rfl

private def fountainProjY (P Q : X →L[ℝ] X) {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z)
    (m : ℕ) : X →L[ℝ] X := P + (projFinZ f m).comp Q

private def fountainProjZ (Q : X →L[ℝ] X) {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z)
    (m : ℕ) : X →L[ℝ] X := Q - (projFinZ f m).comp Q

private lemma fountainY_le_succ (Y : Submodule ℝ X) {Z : Submodule ℝ X}
    (f : HilbertBasis ℕ ℝ Z) (k : ℕ) : fountainY Y f k ≤ fountainY Y f (k + 1) :=
  sup_le_sup_left (Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.castSucc, rfl⟩) Y

private lemma basis_mem_fountainZ {Z : Submodule ℝ X} (f : HilbertBasis ℕ ℝ Z) (k : ℕ) :
    (f k : X) ∈ fountainZ f k := by
  have hp : projFinZ f k (f k : X) = 0 := by
    rw [projFinZ_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show ⟪(f i : X), (f k : X)⟫_ℝ = ⟪f i, f k⟫_ℝ from rfl,
      orthonormal_iff_ite.mp f.orthonormal i k,
      ite_eq_right_iff.mpr fun heq ↦ (i.isLt.ne heq).elim, zero_smul]
  simpa [hp] using sub_projFinZ_mem_fountainZ (f := f) k (f k).2

section BorsukHelpers

variable {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X} {f : HilbertBasis ℕ ℝ Z}

private lemma fountainProjY_add_fountainProjZ (h : FountainSplitting P Q e Y Z f)
    (m : ℕ) (x : X) : fountainProjY P Q f m x + fountainProjZ Q f m x = x := by
  simp only [fountainProjY, fountainProjZ, add_apply, sub_apply, ContinuousLinearMap.comp_apply]
  rw [add_add_sub_cancel, h.proj_add]

private lemma fountainProjY_mem (h : FountainSplitting P Q e Y Z f) (m : ℕ) (x : X) :
    fountainProjY P Q f m x ∈ fountainY Y f m :=
  Submodule.add_mem_sup (h.proj_P_mem x) (projFinZ_mem f m (Q x))

private lemma fountainProjZ_mem (h : FountainSplitting P Q e Y Z f) (m : ℕ) (x : X) :
    fountainProjZ Q f m x ∈ fountainZ f m := sub_projFinZ_mem_fountainZ m (h.proj_Q_mem x)

private lemma fountainProjZ_eq_zero_of_mem_fountainY (h : FountainSplitting P Q e Y Z f)
    {m : ℕ} {x : X} (hx : x ∈ fountainY Y f m) : fountainProjZ Q f m x = 0 :=
  ((isCompl_fountainY_fountainZ h m).disjoint.le_bot : _) ⟨by
    rw [eq_sub_of_add_eq' (fountainProjY_add_fountainProjZ h m x)]
    exact (fountainY Y f m).sub_mem hx (fountainProjY_mem h m x), fountainProjZ_mem h m x⟩

private lemma fountainProjY_eq_self_of_mem_fountainY (h : FountainSplitting P Q e Y Z f)
    {m : ℕ} {x : X} (hx : x ∈ fountainY Y f m) : fountainProjY P Q f m x = x := by
  simpa [fountainProjZ_eq_zero_of_mem_fountainY h hx] using fountainProjY_add_fountainProjZ h m x

private lemma fountainProjY_eq_zero_of_mem_fountainZ (h : FountainSplitting P Q e Y Z f)
    {m : ℕ} {x : X} (hx : x ∈ fountainZ f m) : fountainProjY P Q f m x = 0 :=
  ((isCompl_fountainY_fountainZ h m).disjoint.le_bot : _) ⟨fountainProjY_mem h m x, by
    rw [eq_sub_of_add_eq (fountainProjY_add_fountainProjZ h m x)]
    exact (fountainZ f m).sub_mem hx (fountainProjZ_mem h m x)⟩

private lemma fountainProjZ_eq_self_of_mem_fountainZ (h : FountainSplitting P Q e Y Z f)
    {m : ℕ} {x : X} (hx : x ∈ fountainZ f m) : fountainProjZ Q f m x = x := by
  simpa [fountainProjY_eq_zero_of_mem_fountainZ h hx] using fountainProjY_add_fountainProjZ h m x

private lemma mem_fountainZ_eq_basis_sub (h : FountainSplitting P Q e Y Z f) {k : ℕ} {u z K_val : X}
    (hu : u ∈ fountainY Y f (k + 1)) (hz : z ∈ fountainZ f k) (hzu : z = u - K_val) :
    z = ⟪(f k : X), z⟫_ℝ • (f k : X) - fountainProjZ Q f (k + 1) K_val := by
  have hZ : fountainProjZ Q f (k + 1) z = -fountainProjZ Q f (k + 1) K_val := by
    rw [hzu, map_sub, fountainProjZ_eq_zero_of_mem_fountainY h hu, zero_sub]
  have hsub : fountainProjZ Q f k z - fountainProjZ Q f (k + 1) z =
      ⟪(f k : X), Q z⟫_ℝ • (f k : X) := by
    simp [fountainProjZ, projFinZ_apply, Fin.sum_univ_castSucc]
  calc z = (fountainProjZ Q f k z - fountainProjZ Q f (k + 1) z) + fountainProjZ Q f (k + 1) z :=
        by rw [fountainProjZ_eq_self_of_mem_fountainZ h hz]; abel
    _ = _ := by rw [hsub, h.mem_Z_iff.mp hz.2, hZ, sub_eq_add_neg]

private lemma continuous_neg_fountainBallPt (h : FountainSplitting P Q e Y Z f)
    (m : ℕ) (ρ : ℝ) : Continuous (fun u : FountainBallPt h m ρ ↦ -u) :=
  Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v hv ↦ by
    rwa [FountainBallPt.dist_eq, tauDist_def, FountainBallPt.val_neg, FountainBallPt.val_neg,
      show -v.val - -u.val = -(v.val - u.val) by abel, tauNorm_neg]⟩

private lemma exists_finDim_odd_approx [CompleteSpace X] (h : FountainSplitting P Q e Y Z f)
    {m : ℕ} {ρ : ℝ} (_hρ : 0 < ρ) (K : C(FountainBallPt h m ρ, X))
    (hK_odd : ∀ u : FountainBallPt h m ρ, K (-u) = -K u) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K' : C(FountainBallPt h m ρ, X)) (S : Finset X),
      (∀ u, K' (-u) = -K' u) ∧ (∀ u, ‖K' u - K u‖ < ε) ∧
        (∀ u, K' u ∈ Submodule.span ℝ (S : Set X)) := by
  classical
  let B := FountainBallPt h m ρ
  choose δ hδ_pos hδ using fun u : B ↦ by
    simpa only [dist_eq_norm] using Metric.continuous_iff.mp K.continuous u (ε / 2) (half_pos hε)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun u : B ↦ Metric.ball u (δ u))
    (fun _ ↦ Metric.isOpen_ball) (fun w _ ↦ mem_iUnion.mpr ⟨w, Metric.mem_ball_self (hδ_pos w)⟩)
  let denom : B → ℝ := fun w ↦ ∑ u ∈ s, TauCeti.tentFunction u (δ u) w
  have hdenom_pos : ∀ w : B, 0 < denom w := fun w ↦
    let ⟨u, hu, hbu⟩ := mem_iUnion₂.mp (hs (mem_univ w))
    lt_of_lt_of_le (lt_max_of_lt_right (sub_pos.mpr ((div_lt_one (hδ_pos u)).mpr hbu)))
      (Finset.single_le_sum (fun v _ ↦ TauCeti.tentFunction_nonneg v (δ v) w) hu)
  let L : C(B, X) :=
    { toFun w := (denom w)⁻¹ • ∑ u ∈ s, TauCeti.tentFunction u (δ u) w • K u
      continuous_toFun := ((continuous_finsetSum s fun u _ ↦
        (TauCeti.tentFunction u (δ u)).continuous).inv₀ fun w ↦ (hdenom_pos w).ne').smul
        (continuous_finsetSum s fun u _ ↦
          (TauCeti.tentFunction u (δ u)).continuous.smul continuous_const) }
  have hL_close : ∀ w : B, ‖L w - K w‖ ≤ ε / 2 := fun w ↦ by
    have hdiff : L w - K w =
        (denom w)⁻¹ • ∑ u ∈ s, TauCeti.tentFunction u (δ u) w • (K u - K w) := by
      have hKw : (denom w)⁻¹ • ∑ u ∈ s, TauCeti.tentFunction u (δ u) w • K w = K w := by
        rw [← Finset.sum_smul, inv_smul_smul₀ (hdenom_pos w).ne']
      conv_lhs => rw [← hKw]; simp only [L, ContinuousMap.coe_mk]
      rw [← smul_sub, ← Finset.sum_sub_distrib]; congr 2; ext u; rw [smul_sub]
    have hsum_le : ∑ u ∈ s, ‖TauCeti.tentFunction u (δ u) w • (K u - K w)‖ ≤
        ∑ u ∈ s, TauCeti.tentFunction u (δ u) w * (ε / 2) := Finset.sum_le_sum fun u _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (TauCeti.tentFunction_nonneg u (δ u) w)]
      by_cases ht : TauCeti.tentFunction u (δ u) w = 0; · simp [ht]
      have hd : dist w u < δ u := by
        by_contra! hd; exact ht (TauCeti.tentFunction_eq_zero_of_le_dist (hδ_pos u) hd)
      exact mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact (hδ u w hd).le)
        (TauCeti.tentFunction_nonneg u (δ u) w)
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hdenom_pos w))]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (hsum_le.trans_eq (by rw [← Finset.sum_mul]))) (inv_pos.mpr (hdenom_pos w)).le).trans_eq
      (inv_mul_cancel_left₀ (hdenom_pos w).ne' _)
  let K' : C(B, X) := ⟨fun w ↦ (1 / 2 : ℝ) • (L w - L (-w)), continuous_const.smul
    (L.continuous.sub (L.continuous.comp (continuous_neg_fountainBallPt h m ρ)))⟩
  refine ⟨K', s.image K, fun u ↦ by simp only [K', ContinuousMap.coe_mk, neg_neg, ← smul_neg,
      neg_sub], fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [show K' u - K u = (1 / 2 : ℝ) • ((L u - K u) - (L (-u) - K (-u))) by
        dsimp only [K', ContinuousMap.coe_mk]; rw [hK_odd u]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_sub_le (L u - K u) (L (-u) - K (-u)), hL_close u, hL_close (-u)]
  · let E := Submodule.span ℝ ((s.image K : Finset X) : Set X)
    have hL : ∀ w : B, L w ∈ E := fun w ↦ E.smul_mem _ <| E.sum_mem fun v hv ↦
      E.smul_mem _ <| Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem K hv))
    exact E.smul_mem _ (E.sub_mem (hL u) (hL (-u)))

private lemma exists_subseq_limit_of_approx [CompleteSpace X] (h : FountainSplitting P Q e Y Z f)
    {k : ℕ} {r ρ : ℝ} (K : C(FountainBallPt h (k + 1) ρ, X))
    (K_seq : ℕ → C(FountainBallPt h (k + 1) ρ, X)) (u_seq : ℕ → FountainBallPt h (k + 1) ρ)
    (h_close : Tendsto (fun n ↦ ‖K_seq n (u_seq n) - K (u_seq n)‖) atTop (𝓝 0))
    (hz_mem : ∀ n, (u_seq n).val - K_seq n (u_seq n) ∈ fountainZ f k)
    (hz_norm : ∀ n, ‖(u_seq n).val - K_seq n (u_seq n)‖ ≤ r) :
    ∃ (u₀ : FountainBallPt h (k + 1) ρ) (z₀ : X) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun n ↦ (u_seq (φ n)).val) atTop (𝓝 u₀.val) ∧
        Tendsto (fun n ↦ (u_seq (φ n)).val - K_seq (φ n) (u_seq (φ n))) atTop (𝓝 z₀) ∧
        z₀ ∈ fountainZ f k ∧ ‖z₀‖ ≤ r ∧ u₀.val = z₀ + K u₀ := by
  obtain ⟨u₀, -, φ₁, hφ₁, hφ₁_lim⟩ := isCompact_univ.isSeqCompact (fun n ↦ mem_univ (u_seq n))
  let z_seq : ℕ → X := fun n ↦ (u_seq n).val - K_seq n (u_seq n)
  let c_seq : ℕ → ℝ := fun n ↦ ⟪(f k : X), z_seq (φ₁ n)⟫_ℝ
  obtain ⟨c₀, -, φ₂, hφ₂, hφ₂_lim⟩ :=
    (isCompact_Icc (a := -r) (b := r)).isSeqCompact (x := c_seq) fun n ↦ by
      rw [mem_Icc, ← abs_le]; exact (abs_real_inner_le_norm _ _).trans
        (by rw [show ‖(f k : X)‖ = 1 from f.orthonormal.1 k, one_mul]; exact hz_norm _)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂; have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hu_lim : Tendsto (fun n ↦ u_seq (φ n)) atTop (𝓝 u₀) := hφ₁_lim.comp hφ₂.tendsto_atTop
  have hKn_lim : Tendsto (fun n ↦ K_seq (φ n) (u_seq (φ n))) atTop (𝓝 (K u₀)) := by
    have h1 := (K.continuous.tendsto u₀).comp hu_lim
    have h2 := tendsto_zero_iff_norm_tendsto_zero.mpr (h_close.comp hφ.tendsto_atTop)
    simpa only [Function.comp_apply, add_sub_cancel, add_zero] using h1.add h2
  let z₀ : X := c₀ • (f k : X) - fountainProjZ Q f (k + 1) (K u₀)
  have hz_lim : Tendsto (fun n ↦ z_seq (φ n)) atTop (𝓝 z₀) := by
    simp_rw [show ∀ n, z_seq (φ n) = c_seq (φ₂ n) • (f k : X) -
      fountainProjZ Q f (k + 1) (K_seq (φ n) (u_seq (φ n))) from fun n ↦
        mem_fountainZ_eq_basis_sub h (u_seq (φ n)).prop.1 (hz_mem (φ n)) rfl]
    exact (hφ₂_lim.smul_const _).sub
      (((fountainProjZ Q f (k + 1)).continuous.tendsto _).comp hKn_lim)
  have hz₀_mem : z₀ ∈ fountainZ f k := by
    rw [← tendsto_nhds_unique (Tendsto.congr
      (fun n ↦ fountainProjZ_eq_self_of_mem_fountainZ h (hz_mem (φ n)))
      (((fountainProjZ Q f k).continuous.tendsto z₀).comp hz_lim)) hz_lim]
    exact fountainProjZ_mem h k z₀
  have hu_norm_lim : Tendsto (fun n ↦ (u_seq (φ n)).val) atTop (𝓝 (z₀ + K u₀)) := by
    simpa [z_seq] using hz_lim.add hKn_lim
  have htau1 : Tendsto (fun n ↦ tauNorm P Q e ((u_seq (φ n)).val - u₀.val)) atTop (𝓝 0) := by
    simpa only [FountainBallPt.dist_eq, tauDist_def] using tendsto_iff_dist_tendsto_zero.mp hu_lim
  have htau2 : Tendsto (fun n ↦ tauNorm P Q e ((u_seq (φ n)).val - (z₀ + K u₀))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ tauNorm_nonneg P Q e _) (fun n ↦ tauNorm_le_norm h _)
      (tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hu_norm_lim.sub_const (z₀ + K u₀)))
  have hu₀_eq : u₀.val = z₀ + K u₀ := sub_eq_zero.mp <| (tauNorm_eq_zero_iff h _).mp <|
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using htau1.add htau2)
      fun n ↦ by
        rw [show u₀.val - (z₀ + K u₀) =
          -((u_seq (φ n)).val - u₀.val) + ((u_seq (φ n)).val - (z₀ + K u₀)) by abel]
        exact (tauNorm_add_le h _ _).trans_eq (by rw [tauNorm_neg])) (tauNorm_nonneg P Q e _)
  exact ⟨u₀, z₀, φ, hφ, hu₀_eq ▸ hu_norm_lim, hz_lim, hz₀_mem,
    le_of_tendsto hz_lim.norm (.of_forall fun n ↦ hz_norm (φ n)), hu₀_eq⟩

private lemma exists_mem_fountainZ_sphere_of_finDim
    (h : FountainSplitting P Q e Y Z f) (k : ℕ) {r ρ : ℝ} (hr0 : 0 < r) (hrρ : r < ρ)
    (K' : C(FountainBallPt h (k + 1) ρ, X))
    (hK'_odd : ∀ u : FountainBallPt h (k + 1) ρ, K' (-u) = -K' u) (S : Finset X)
    (hK'_span : ∀ u : FountainBallPt h (k + 1) ρ, K' u ∈ Submodule.span ℝ (S : Set X))
    (hK'_bdry : ∀ u : FountainBallPt h (k + 1) ρ, ‖u.val‖ = ρ →
      ¬ (u.val - K' u ∈ fountainZ f k ∧ ‖u.val - K' u‖ ≤ r)) :
    ∃ u : FountainBallPt h (k + 1) ρ, u.val - K' u ∈ fountainZ f k ∧ ‖u.val - K' u‖ = r := by
  have hρ_pos : 0 < ρ := hr0.trans hrρ; let B := FountainBallPt h (k + 1) ρ
  let W : Submodule ℝ X := Submodule.span ℝ (fountainProjY P Q f k '' (S : Set X))
  have hW_le : W ≤ fountainY Y f k :=
    Submodule.span_le.mpr <| by rintro _ ⟨y, _, rfl⟩; exact fountainProjY_mem h k y
  let V : Submodule ℝ X :=
    Submodule.span ℝ (insert (f k : X) (fountainProjY P Q f k '' (S : Set X)))
  have _ : FiniteDimensional ℝ ↥V :=
    FiniteDimensional.span_of_finite ℝ ((S.finite_toSet.image _).insert _)
  have hV_le_Y : V ≤ fountainY Y f (k + 1) := Submodule.span_le.mpr <| by
    rintro x (rfl | ⟨y, _, rfl⟩)
    exacts [Submodule.mem_sup_right (Submodule.subset_span ⟨Fin.last k, rfl⟩),
      fountainY_le_succ Y f k (fountainProjY_mem h k y)]
  have hprojY_K' : ∀ u : B, fountainProjY P Q f k (K' u) ∈ W := fun u ↦ by
    rw [show W = Submodule.map (fountainProjY P Q f k : X →ₗ[ℝ] X)
      (Submodule.span ℝ (S : Set X)) from (Submodule.map_span _ _).symm]
    exact Submodule.mem_map_of_mem (hK'_span u)
  have hprojY_V : ∀ v : ↥V, fountainProjY P Q f k (v : X) ∈ W := fun v ↦
    (show V.map (fountainProjY P Q f k : X →ₗ[ℝ] X) ≤ W by
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨z, hz, rfl⟩
      dsimp only [ContinuousLinearMap.coe_coe]
      rcases hz with rfl | ⟨y, hy, rfl⟩
      · rw [fountainProjY_eq_zero_of_mem_fountainZ h (basis_mem_fountainZ f k)]; exact W.zero_mem
      · rw [fountainProjY_eq_self_of_mem_fountainY h (fountainProjY_mem h k y)]
        exact Submodule.subset_span ⟨y, hy, rfl⟩) (Submodule.mem_map_of_mem v.2)
  let r_fn : ↥V → X := fun v ↦ (max 1 (‖(v : X)‖ / ρ))⁻¹ • (v : X)
  let retract : ↥V → B := fun v ↦ ⟨r_fn v, hV_le_Y (V.smul_mem _ v.2), by
    have hm : 0 < max 1 (‖(v : X)‖ / ρ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), inv_mul_le_iff₀ hm]
    by_cases hn : ‖(v : X)‖ ≤ ρ
    · exact hn.trans (le_mul_of_one_le_left hρ_pos.le (le_max_left _ _))
    · exact (by field_simp : ‖(v : X)‖ = (‖(v : X)‖ / ρ) * ρ).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ_pos.le)⟩
  have hretract_cont : Continuous retract := Metric.continuous_iff.mpr fun v₀ ε hε ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp (((continuous_const.max
      (continuous_subtype_val.norm.div_const ρ)).inv₀ fun v ↦
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul continuous_subtype_val) v₀ ε hε
    refine ⟨δ, hδ_pos, fun v hvv ↦ (FountainBallPt.dist_le_norm _ _).trans_lt ?_⟩
    simpa only [dist_eq_norm] using show dist (r_fn v) (r_fn v₀) < ε from hδ v hvv
  have hretract_neg : ∀ v : ↥V, retract (-v) = -retract v := fun v ↦ FountainBallPt.ext <| by
    rw [FountainBallPt.val_neg]; simp [retract, r_fn, smul_neg]
  have hretract_id : ∀ v : ↥V, ‖(v : X)‖ ≤ ρ → (retract v).val = (v : X) := fun v hv ↦ by
    simp [retract, r_fn, max_eq_left ((div_le_one hρ_pos).mpr hv)]
  let g : ↥V → ↥V := fun v ↦ ⟨fountainProjY P Q f k ((v : X) - K' (retract v)),
    (Submodule.span_mono (Set.subset_insert _ _))
      (by rw [map_sub]; exact W.sub_mem (hprojY_V v) (hprojY_K' (retract v)))⟩
  have hg_cont : Continuous g := Continuous.subtype_mk ((fountainProjY P Q f k).continuous.comp
    (continuous_subtype_val.sub (K'.continuous.comp hretract_cont))) _
  have hsub_neg : ∀ v : ↥V, ((-v : ↥V) : X) - K' (retract (-v)) = -((v : X) - K' (retract v)) :=
    fun v ↦ by rw [Submodule.coe_neg, hretract_neg, hK'_odd]; abel
  have hg_odd : ∀ v : ↥V, g (-v) = -g v := fun v ↦ Subtype.ext <| by
    dsimp [g]; rw [← Submodule.coe_neg V v, hsub_neg, map_neg]
  let zPart : ↥V → X := fun v ↦ fountainProjZ Q f k ((v : X) - K' (retract v))
  have hzPart_cont : Continuous zPart := (fountainProjZ Q f k).continuous.comp
    (continuous_subtype_val.sub (K'.continuous.comp hretract_cont))
  let U : Set ↥V := {v : ↥V | ‖(v : X)‖ < ρ ∧ ‖zPart v‖ < r}
  have hU_open : IsOpen U := (isOpen_lt continuous_subtype_val.norm continuous_const).inter
    (isOpen_lt hzPart_cont.norm continuous_const)
  have hU_bdd : Bornology.IsBounded U := (Metric.isBounded_ball (x := (0 : ↥V)) (r := ρ)).subset
    fun v hv ↦ by rw [Metric.mem_ball, dist_zero_right]; exact hv.1
  have h0_K' : K' (retract 0) = 0 := by
    have h0 : -K' (retract 0) = K' (retract 0) := by rw [← hK'_odd, ← hretract_neg, neg_zero]
    exact (smul_eq_zero.mp (by rw [two_smul]; nth_rw 1 [← h0]; simp :
      (2 : ℝ) • K' (retract 0) = 0)).resolve_left two_ne_zero
  have h0_U : (0 : ↥V) ∈ U := ⟨by simpa using hρ_pos,
    by simpa [zPart, hretract_id 0 (by simp [hρ_pos.le]), h0_K'] using hr0⟩
  have hU_symm : ∀ v ∈ U, -v ∈ U := fun v hv ↦ ⟨by simpa using hv.1, by
    simpa only [U, Set.mem_ofPred_eq, zPart, hsub_neg, map_neg, norm_neg] using hv.2⟩
  have hcl_sub : closure U ⊆ {v : ↥V | ‖(v : X)‖ ≤ ρ ∧ ‖zPart v‖ ≤ r} := closure_minimal
    (fun v hv ↦ ⟨hv.1.le, hv.2.le⟩) ((isClosed_le continuous_subtype_val.norm
      continuous_const).inter (isClosed_le hzPart_cont.norm continuous_const))
  by_contra! hno
  have hg_fr : (0 : ↥V) ∉ g '' frontier U := by
    rintro ⟨v, hv_fr, hgv⟩; rw [hU_open.frontier_eq] at hv_fr
    have hv_cl := hcl_sub hv_fr.1; have hre_v : (retract v).val = (v : X) := hretract_id v hv_cl.1
    have hdiff_eq : (v : X) - K' (retract v) = zPart v := by
      have hsum := fountainProjY_add_fountainProjZ h k ((v : X) - K' (retract v))
      rw [show fountainProjY P Q f k ((v : X) - K' (retract v)) = ((g v : ↥V) : X) from rfl,
        hgv, Submodule.coe_zero, zero_add] at hsum; exact hsum.symm
    have hmemZ : (retract v).val - K' (retract v) ∈ fountainZ f k := by
      rw [hre_v, hdiff_eq]; exact fountainProjZ_mem h k _
    by_cases hρ_eq : ‖(v : X)‖ = ρ
    · exact hK'_bdry (retract v) (by rw [hre_v, hρ_eq])
        ⟨hmemZ, by rw [hre_v, hdiff_eq]; exact hv_cl.2⟩
    · refine hv_fr.2 ⟨lt_of_le_of_ne hv_cl.1 hρ_eq, ?_⟩; by_contra! hr_ge
      exact hno (retract v) hmemZ (by rw [hre_v, hdiff_eq, le_antisymm hv_cl.2 hr_ge])
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ frontier U, δ ≤ ‖g v‖ := by
    rcases (frontier U).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun v hv ↦ by simp [hemp] at hv⟩
    · obtain ⟨vmin, hvm, hvmin⟩ := ((isCompact_closedBall (0 : ↥V) ρ).of_isClosed_subset
        isClosed_frontier fun v hv ↦ (mem_closedBall_zero_iff).mpr
          (hcl_sub (frontier_subset_closure hv)).1).exists_isMinOn hne hg_cont.norm.continuousOn
      exact ⟨‖g vmin‖, norm_pos_iff.mpr fun h0 ↦ hg_fr ⟨vmin, hvm, h0⟩, hvmin⟩
  let y₀ : ↥V := ⟨(δ / 2) • (f k : X), V.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))⟩
  have hy₀_norm : ‖y₀‖ = δ / 2 := by
    change ‖(δ / 2) • (f k : X)‖ = δ / 2
    rw [norm_smul, show ‖(f k : X)‖ = 1 from f.orthonormal.1 k, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ_pos)]
  let H : ℝ × ↥V → ↥V := fun tv ↦ g tv.2 - tv.1 • y₀
  have hdeg_eq := TauCeti.brouwerDegree_eq_of_homotopyOn (H := H) hU_open hU_bdd
    ((hg_cont.comp continuous_snd).sub (continuous_fst.smul continuous_const)).continuousOn
    fun t ht v hv h0 ↦ by
      have hnorm_t : ‖t • y₀‖ ≤ δ / 2 := by
        rw [norm_smul, hy₀_norm, Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2]
      linarith [sub_eq_zero.mp h0 ▸ hδ v hv]
  have hdeg_zero : TauCeti.brouwerDegree (fun v ↦ H (1, v)) U 0 = 0 :=
    TauCeti.brouwerDegree_eq_zero_of_forall_ne fun v _ h0 ↦ by
      have hgv : (g v : X) = (y₀ : X) :=
        congrArg Subtype.val (sub_eq_zero.mp (by simpa [H] using h0))
      have hinner0 : ⟪(y₀ : X), (f k : X)⟫_ℝ = 0 := inner_eq_zero_of_mem_fountainY_fountainZ h k
        (hgv ▸ hW_le (by dsimp [g]; rw [map_sub]; exact W.sub_mem (hprojY_V v) (hprojY_K' _)))
        (basis_mem_fountainZ f k)
      change ⟪(δ / 2) • (f k : X), (f k : X)⟫_ℝ = 0 at hinner0
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        show ‖(f k : X)‖ = 1 from f.orthonormal.1 k, one_pow, mul_one] at hinner0; linarith
  rw [show (fun v ↦ H (0, v)) = g from by ext v; simp [H], hdeg_zero] at hdeg_eq
  exact (BrouwerDegree.brouwerDegree_ne_zero_of_odd_on hU_open hU_bdd h0_U hU_symm
    hg_cont.continuousOn hg_fr (fun v _ ↦ hg_odd v)) hdeg_eq

end BorsukHelpers

/-- **Borsuk–Ulam intersection lemma for `Γ_k`**: every odd `τ`-to-norm continuous map `K` on
`B_{k+1}` avoiding `D_k = {z ∈ Z_k | ‖z‖ ≤ r}` on the boundary sphere `‖u‖ = ρ` satisfies
`u - K u ∈ {z ∈ Z_k | ‖z‖ = r}` for some `u ∈ B_{k+1}`. -/
theorem exists_mem_fountainZ_sphere_of_mem_Gamma [CompleteSpace X]
    {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X} {f : HilbertBasis ℕ ℝ Z}
    (h : FountainSplitting P Q e Y Z f) (k : ℕ) {r ρ : ℝ} (hr0 : 0 < r) (hrρ : r < ρ)
    (K : C(FountainBallPt h (k + 1) ρ, X))
    (hK_odd : ∀ u : FountainBallPt h (k + 1) ρ, K (-u) = -K u)
    (hK_bdry : ∀ u : FountainBallPt h (k + 1) ρ, ‖u.val‖ = ρ →
      ¬ (u.val - K u ∈ fountainZ f k ∧ ‖u.val - K u‖ ≤ r)) :
    ∃ u : FountainBallPt h (k + 1) ρ, u.val - K u ∈ fountainZ f k ∧ ‖u.val - K u‖ = r := by
  choose K_seq S_seq hK_odd_seq hK_close hK_span using fun n : ℕ ↦
    exists_finDim_odd_approx h (hr0.trans hrρ) K hK_odd (by positivity : (0 : ℝ) < 1 / (n + 1))
  have hbdry : ∃ N : ℕ, ∀ n ≥ N, ∀ u : FountainBallPt h (k + 1) ρ, ‖u.val‖ = ρ →
      ¬ (u.val - K_seq n u ∈ fountainZ f k ∧ ‖u.val - K_seq n u‖ ≤ r) := by
    by_contra! hbad; choose φ_idx hφ_ge u_bad hu_norm hu_mem hu_r using hbad
    let arg : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ φ_idx prev + 1
    let idx : ℕ → ℕ := fun n ↦ φ_idx (arg n)
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (idx n)) (hφ_ge (idx n + 1))
    obtain ⟨u₀, _, ψ, -, hu_lim, -, hz₀_mem, hz₀_r, hu₀_eq⟩ := exists_subseq_limit_of_approx h K
      (K_seq ∘ idx) (fun n ↦ u_bad (arg n))
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hK_close (idx n) _).le)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hidx_mono.tendsto_atTop))
      (fun n ↦ hu_mem (arg n)) fun n ↦ hu_r (arg n)
    exact hK_bdry u₀
      (tendsto_const_nhds_iff.mp (hu_lim.norm.congr fun n ↦ hu_norm (arg (ψ n)))).symm
      ⟨sub_eq_of_eq_add hu₀_eq ▸ hz₀_mem, sub_eq_of_eq_add hu₀_eq ▸ hz₀_r⟩
  obtain ⟨N, hN⟩ := hbdry
  choose u_sol hu_sol_mem hu_sol_r using fun n : ℕ ↦
    exists_mem_fountainZ_sphere_of_finDim h k hr0 hrρ (K_seq (n + N)) (hK_odd_seq (n + N))
      (S_seq (n + N)) (hK_span (n + N)) (hN (n + N) (Nat.le_add_left N n))
  obtain ⟨u₀, _, ψ, -, -, hz_lim, hz₀_mem, _, hu₀_eq⟩ := exists_subseq_limit_of_approx h K
    (fun n ↦ K_seq (n + N)) u_sol
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hK_close (n + N) (u_sol n)).le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N)))
    hu_sol_mem fun n ↦ (hu_sol_r n).le
  exact ⟨u₀, sub_eq_of_eq_add hu₀_eq ▸ hz₀_mem, sub_eq_of_eq_add hu₀_eq ▸
    (tendsto_const_nhds_iff.mp (hz_lim.norm.congr fun n ↦ hu_sol_r (ψ n))).symm⟩

end BorsukIntersection

/-! ### Improved Fountain Theorem via Pseudogradient Flow and Ekeland Principle -/

section MinimaxTheorem

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma abs_max_sub_max_le (a b c : ℝ) : |max a b - max a c| ≤ |b - c| :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (max_le (le_add_of_le_of_nonneg (le_max_left a c) (abs_nonneg _))
      (by linarith [le_max_right a c, le_abs_self (b - c)])),
    sub_le_iff_le_add'.mpr (max_le (le_add_of_le_of_nonneg (le_max_left a b) (abs_nonneg _))
      (by linarith [le_max_right a b, neg_le_abs (b - c)]))⟩

private def tentTau (P Q : X →L[ℝ] X) (e : ℕ → X) (x : X) (r : ℝ) (y : X) : ℝ :=
  max 0 (1 - tauNorm P Q e (y - x) / r)

private lemma fderiv_neg_apply_of_even {Φ : X → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_even : ∀ u, Φ (-u) = Φ u) (y v : X) : fderiv ℝ Φ y (-v) = fderiv ℝ Φ (-y) v := by
  have hd := ((hΦ_cd.differentiable one_ne_zero (-y)).hasFDerivAt).comp y (hasFDerivAt_id y).neg
  simpa using congrArg (fun L : X →L[ℝ] ℝ ↦ L (-v))
    (hd.congr_of_eventuallyEq (.of_forall fun x ↦ (hΦ_even x).symm)).fderiv

variable {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X} {f : HilbertBasis ℕ ℝ Z}

private lemma abs_tauNorm_sub_le (h : FountainSplitting P Q e Y Z f) (a b c : X) :
    |tauNorm P Q e (a - c) - tauNorm P Q e (b - c)| ≤ tauNorm P Q e (a - b) :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (by
      rw [show a - c = (a - b) + (b - c) by abel]; exact tauNorm_add_le h _ _),
    sub_le_iff_le_add.mpr (by
      rw [show b - c = -(a - b) + (a - c) by abel]
      exact (tauNorm_add_le h _ _).trans_eq (by rw [tauNorm_neg]))⟩

private lemma abs_tentTau_sub_le (h : FountainSplitting P Q e Y Z f) (x : X) {r : ℝ} (hr : 0 < r)
    (y₁ y₂ : X) :
    |tentTau P Q e x r y₁ - tentTau P Q e x r y₂| ≤ r⁻¹ * tauNorm P Q e (y₁ - y₂) := by
  refine (abs_max_sub_max_le 0 _ _).trans ?_
  rw [show (1 - tauNorm P Q e (y₁ - x) / r) - (1 - tauNorm P Q e (y₂ - x) / r) =
      r⁻¹ * (tauNorm P Q e (y₂ - x) - tauNorm P Q e (y₁ - x)) by ring,
    abs_mul, abs_of_pos (inv_pos.mpr hr)]
  exact mul_le_mul_of_nonneg_left ((abs_tauNorm_sub_le h y₂ y₁ x).trans_eq
    (by rw [← neg_sub y₁ y₂, tauNorm_neg])) (inv_nonneg.mpr hr.le)

private lemma exists_lipschitz_odd_tent_field [CompleteSpace X] (h : FountainSplitting P Q e Y Z f)
    {Φ : X → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_even : ∀ u, Φ (-u) = Φ u)
    (hΦ_wsc : ∀ (u : ℕ → X) (u₀ : X),
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)) →
        ∀ ψ : X, Tendsto (fun n ↦ fderiv ℝ Φ (u n) ψ) atTop (𝓝 (fderiv ℝ Φ u₀ ψ)))
    {B : Type*} [TopologicalSpace B] {A₀_B : Set B} (hA₀_ne : A₀_B.Nonempty)
    (hA₀_comp : IsCompact A₀_B) (g₀ : B → X)
    (hg₀_cont : ∀ x₀ : X, Continuous (fun w : B ↦ tauNorm P Q e (g₀ w - x₀)))
    {ε R : ℝ} (hε : 0 < ε) (hderiv : ∀ u ∈ A₀_B, ε < ‖fderiv ℝ Φ (g₀ u)‖) :
    ∃ (W : X → X) (L : ℝ≥0) (_hW_lip : LipschitzWith L W) (r_min : ℝ), 0 < r_min ∧
      (∀ u ∈ A₀_B, ∀ y ∈ Metric.closedBall (0 : X) R,
        tauNorm P Q e (y - g₀ u) < r_min / 4 → fderiv ℝ Φ y (W y) ≤ -(ε / 4)) ∧
      (∀ y₁ y₂ : X, ‖W y₁ - W y₂‖ ≤ (L : ℝ) * tauNorm P Q e (y₁ - y₂)) ∧
      (∀ y : X, ‖W y‖ ≤ 1) ∧ (∀ y : X, W (-y) = -W y) ∧
      (∀ y ∈ Metric.closedBall (0 : X) R, fderiv ℝ Φ y (W y) ≤ 0) := by
  classical
  have hdir : ∀ u ∈ A₀_B, ∃ v : X, ‖v‖ ≤ 1 ∧ fderiv ℝ Φ (g₀ u) v < -ε := fun u hu ↦ by
    by_contra! hno
    refine absurd ((ContinuousLinearMap.opNorm_le_iff hε.le).mpr fun x ↦ ?_)
      (not_le.mpr (hderiv u hu))
    by_cases hx : x = 0; · simp [hx]
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hw : ‖‖x‖⁻¹ • x‖ ≤ 1 := by simp [norm_smul, inv_mul_cancel₀ hp.ne']
    have habs : |fderiv ℝ Φ (g₀ u) (‖x‖⁻¹ • x)| ≤ ε := abs_le.mpr ⟨hno _ hw, by
      have h2 := hno (-(‖x‖⁻¹ • x)) (by simpa using hw); rw [map_neg] at h2; linarith⟩
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp)] at habs
    rw [Real.norm_eq_abs]; exact ((inv_mul_le_iff₀ hp).mp habs).trans_eq (mul_comm _ _)
  have hloc : ∀ u : B, ∃ r : ℝ, ∃ v : X, 0 < r ∧ r ≤ 1 ∧ ‖v‖ ≤ 1 ∧
      (u ∈ A₀_B → ∀ y ∈ Metric.closedBall (0 : X) R, tauNorm P Q e (y - g₀ u) < r →
        fderiv ℝ Φ y v < -(ε / 2)) := fun u ↦ by
    by_cases hu : u ∈ A₀_B
    · obtain ⟨v, hv_norm, _⟩ := hdir u hu; by_contra! hbad
      choose y hy_ball hy_tau hy_ge using fun n : ℕ ↦ (hbad (1 / ((n : ℝ) + 1)) v (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)) hv_norm).2
      linarith [ge_of_tendsto' (hΦ_wsc y (g₀ u) (tendsto_toWeakSpace_of_isBounded_of_tauNorm h
        (Metric.isBounded_closedBall.subset (Set.range_subset_iff.mpr hy_ball))
        (squeeze_zero (fun _ ↦ tauNorm_nonneg P Q e _) (fun n ↦ (hy_tau n).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))) v) hy_ge]
    · exact ⟨1, 0, one_pos, le_rfl, by simp, fun hmem ↦ absurd hmem hu⟩
  choose r_cov v_cov hcov_all using hloc
  obtain ⟨b', hb'_sub, hb'_fin, hb'_cov⟩ := hA₀_comp.elim_finite_subcover_image
    (c := fun u : B ↦ {w : B | tauNorm P Q e (g₀ w - g₀ u) < r_cov u / 4})
    (fun (u : B) _ ↦ isOpen_lt (hg₀_cont (g₀ u)) continuous_const) (fun u hu ↦ mem_iUnion₂.mpr
      ⟨u, hu, by simpa [tauNorm_zero] using div_pos (hcov_all u).1 (by norm_num : (0 : ℝ) < 4)⟩)
  let s : Finset B := hb'_fin.toFinset
  have hs_cov : ∀ u ∈ A₀_B, ∃ u₀ ∈ s, tauNorm P Q e (g₀ u - g₀ u₀) < r_cov u₀ / 4 := fun u hu ↦
    let ⟨u₀, hu₀, hlt⟩ := mem_iUnion₂.mp (hb'_cov hu); ⟨u₀, hb'_fin.mem_toFinset.mpr hu₀, hlt⟩
  let ⟨u₀, hu₀, _⟩ := hs_cov hA₀_ne.some hA₀_ne.some_mem
  obtain ⟨u_min, _, hr_min_le⟩ := s.exists_min_image r_cov ⟨u₀, hu₀⟩
  let S : X → ℝ := fun y ↦ ∑ u ∈ s, tentTau P Q e (g₀ u) (r_cov u) y
  let D : X → ℝ := fun y ↦ max (1 / 2) (S y)
  let N : X → X := fun y ↦ ∑ u ∈ s, tentTau P Q e (g₀ u) (r_cov u) y • v_cov u
  let W₀ : X → X := fun y ↦ (D y)⁻¹ • N y
  let W : X → X := fun y ↦ (1 / 2 : ℝ) • (W₀ y - W₀ (-y))
  let C : ℝ := ∑ u ∈ s, (r_cov u)⁻¹
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun u _ ↦ (inv_pos.mpr (hcov_all u).1).le
  have hD_pos : ∀ y, 0 < D y := fun y ↦ lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hD_inv_le : ∀ y, (D y)⁻¹ ≤ 2 := fun y ↦
    (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)).trans_eq (by norm_num)
  have hW₀_norm : ∀ y, ‖W₀ y‖ ≤ 1 := fun y ↦ by
    have hN_le : ‖N y‖ ≤ D y := ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun u _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact mul_le_of_le_one_right (le_max_left _ _) (hcov_all u).2.2.1).trans (le_max_right _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hD_pos y))]
    exact (mul_le_mul_of_nonneg_left hN_le (inv_pos.mpr (hD_pos y)).le).trans_eq
      (inv_mul_cancel₀ (hD_pos y).ne')
  have hN_lip : ∀ y₁ y₂, ‖N y₁ - N y₂‖ ≤ C * tauNorm P Q e (y₁ - y₂) := fun y₁ y₂ ↦ by
    rw [show N y₁ - N y₂ = ∑ u ∈ s, (tentTau P Q e (g₀ u) (r_cov u) y₁ -
        tentTau P Q e (g₀ u) (r_cov u) y₂) • v_cov u by
      simp only [N, ← Finset.sum_sub_distrib, ← sub_smul], Finset.sum_mul]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun u _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_of_le_one_right (abs_nonneg _)
        (hcov_all u).2.2.1).trans (abs_tentTau_sub_le h _ (hcov_all u).1 y₁ y₂)
  have hD_lip : ∀ y₁ y₂, |D y₁ - D y₂| ≤ C * tauNorm P Q e (y₁ - y₂) := fun y₁ y₂ ↦
    (abs_max_sub_max_le _ _ _).trans <| by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun u _ ↦ abs_tentTau_sub_le h _ (hcov_all u).1 y₁ y₂
  have hW₀_lip : ∀ y₁ y₂, ‖W₀ y₁ - W₀ y₂‖ ≤ 4 * C * tauNorm P Q e (y₁ - y₂) := fun y₁ y₂ ↦ by
    have hD2 : 0 ≤ (D y₂)⁻¹ := (inv_pos.mpr (hD_pos y₂)).le
    have hn1 : ‖((D y₁)⁻¹ - (D y₂)⁻¹) • N y₁‖ ≤ 2 * C * tauNorm P Q e (y₁ - y₂) := by
      rw [show ((D y₁)⁻¹ - (D y₂)⁻¹) • N y₁ = ((D y₂ - D y₁) * (D y₂)⁻¹) • W₀ y₁ by
        dsimp only [W₀]; rw [smul_smul]; congr 1; field_simp [(hD_pos y₁).ne', (hD_pos y₂).ne'],
        norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hD2, abs_sub_comm]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hD2) (hW₀_norm y₁)).trans <|
        (mul_le_mul (hD_lip y₁ y₂) (hD_inv_le y₂) hD2
          (mul_nonneg hC_nn (tauNorm_nonneg P Q e _))).trans_eq (by ring)
    have hn2 : ‖(D y₂)⁻¹ • (N y₁ - N y₂)‖ ≤ 2 * C * tauNorm P Q e (y₁ - y₂) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD2]; exact (mul_le_mul (hD_inv_le y₂)
        (hN_lip y₁ y₂) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    rw [show W₀ y₁ - W₀ y₂ = ((D y₁)⁻¹ - (D y₂)⁻¹) • N y₁ + (D y₂)⁻¹ • (N y₁ - N y₂) by
      dsimp only [W₀]; rw [sub_smul, smul_sub]; abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hW_tau : ∀ y₁ y₂, ‖W y₁ - W y₂‖ ≤ (4 * C) * tauNorm P Q e (y₁ - y₂) := fun y₁ y₂ ↦ by
    rw [show W y₁ - W y₂ = (1 / 2 : ℝ) • ((W₀ y₁ - W₀ y₂) - (W₀ (-y₁) - W₀ (-y₂))) by
      dsimp only [W]; module, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 := (hW₀_lip (-y₁) (-y₂)).trans_eq (by rw [neg_sub_neg, ← neg_sub y₁ y₂, tauNorm_neg])
    linarith [norm_sub_le (W₀ y₁ - W₀ y₂) (W₀ (-y₁) - W₀ (-y₂)), hW₀_lip y₁ y₂]
  let L : ℝ≥0 := ⟨4 * C, mul_nonneg (by norm_num) hC_nn⟩
  have hW_lip : LipschitzWith L W := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hW_tau y₁ y₂).trans (mul_le_mul_of_nonneg_left (tauNorm_le_norm h _) L.coe_nonneg)
  have hW₀_nonpos : ∀ y ∈ Metric.closedBall (0 : X) R,
      fderiv ℝ Φ y (W₀ y) ≤ (D y)⁻¹ * (S y * -(ε / 2)) := fun y hy ↦ by
    rw [show fderiv ℝ Φ y (W₀ y) = (D y)⁻¹ * ∑ u ∈ s,
        tentTau P Q e (g₀ u) (r_cov u) y * fderiv ℝ Φ y (v_cov u) by
      simp only [W₀, N, map_smul, map_sum, smul_eq_mul], Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ ?_) (inv_pos.mpr (hD_pos y)).le
    by_cases hlt : tauNorm P Q e (y - g₀ u) < r_cov u
    · exact mul_le_mul_of_nonneg_left ((hcov_all u).2.2.2
        (hb'_sub (hb'_fin.mem_toFinset.mp hu)) y hy hlt).le (le_max_left _ _)
    · simp [tentTau, max_eq_left
        (sub_nonpos.mpr ((one_le_div (hcov_all u).1).mpr (not_lt.mp hlt)))]
  have hW_even : ∀ y : X, fderiv ℝ Φ y (W y) =
      (1 / 2 : ℝ) * (fderiv ℝ Φ y (W₀ y) + fderiv ℝ Φ (-y) (W₀ (-y))) := fun y ↦ by
    simp only [W, map_smul, map_sub, smul_eq_mul]
    rw [← fderiv_neg_apply_of_even hΦ_cd hΦ_even y (W₀ (-y)), map_neg]; ring
  have hW₀_le0 : ∀ y ∈ Metric.closedBall (0 : X) R, fderiv ℝ Φ y (W₀ y) ≤ 0 := fun y hy ↦
    (hW₀_nonpos y hy).trans (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hD_pos y)).le
      (mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
        (by linarith)))
  refine ⟨W, L, hW_lip, r_cov u_min, (hcov_all u_min).1, ?_, hW_tau, ?_,
    fun y ↦ by simp only [W, neg_neg, ← smul_neg, neg_sub],
    fun y hy ↦ by rw [hW_even y]; linarith [hW₀_le0 y hy, hW₀_le0 (-y) (by simpa using hy)]⟩
  · intro u hu y hy htau; obtain ⟨u₀, hu₀, hgu₀⟩ := hs_cov u hu
    have hy₀ : tauNorm P Q e (y - g₀ u₀) < r_cov u₀ / 2 := by
      rw [show y - g₀ u₀ = (y - g₀ u) + (g₀ u - g₀ u₀) by abel]
      linarith [tauNorm_add_le h (y - g₀ u) (g₀ u - g₀ u₀), hr_min_le u₀ hu₀]
    have hdiv : tauNorm P Q e (y - g₀ u₀) / r_cov u₀ < 1 / 2 :=
      (div_lt_iff₀ (hcov_all u₀).1).mpr (by linarith)
    have hSy : 1 / 2 ≤ S y := (le_trans (by linarith) (le_max_right 0 _ :
        1 - tauNorm P Q e (y - g₀ u₀) / r_cov u₀ ≤ tentTau P Q e (g₀ u₀) (r_cov u₀) y)).trans
      (Finset.single_le_sum (fun v _ ↦ (le_max_left 0 _ :
        0 ≤ tentTau P Q e (g₀ v) (r_cov v) y)) hu₀)
    have hW₀y : fderiv ℝ Φ y (W₀ y) ≤ -(ε / 2) := (hW₀_nonpos y hy).trans_eq <| by
      rw [show D y = S y from max_eq_right hSy, ← mul_assoc,
        inv_mul_cancel₀ (by linarith : S y ≠ 0), one_mul]
    rw [hW_even y]; linarith [hW₀_le0 (-y) (by simpa using hy)]
  · intro y; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_sub_le (W₀ y) (W₀ (-y)), hW₀_norm y, hW₀_norm (-y)]

private lemma norm_globalSolution_sub_le_tauNorm [CompleteSpace X]
    (h : FountainSplitting P Q e Y Z f) {W : X → X} {L : ℝ≥0} (hW_lip : LipschitzWith L W)
    (hW_tau : ∀ y₁ y₂ : X, ‖W y₁ - W y₂‖ ≤ (L : ℝ) * tauNorm P Q e (y₁ - y₂))
    (x y : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖(ODE.globalSolution W hW_lip x t - x) - (ODE.globalSolution W hW_lip y t - y)‖ ≤
      Real.exp ((L : ℝ) * t) * tauNorm P Q e (x - y) := by
  let γx := ODE.globalSolution W hW_lip x; let γy := ODE.globalSolution W hW_lip y
  let τ₀ : ℝ := tauNorm P Q e (x - y)
  let g : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, ‖W (γx r) - W (γy r)‖
  let hfn : ℝ → ℝ := fun s ↦ Real.exp (-(L : ℝ) * s) * (g s + τ₀)
  have hγc : ∀ z : X, Continuous fun s ↦ W (ODE.globalSolution W hW_lip z s) := fun z ↦
    hW_lip.continuous.comp (ODE.continuous_globalSolution_apply W hW_lip z)
  have hWc : Continuous fun s ↦ W (γx s) - W (γy s) := (hγc x).sub (hγc y)
  have hsub_le : ∀ s : ℝ, 0 ≤ s → ‖(γx s - x) - (γy s - y)‖ ≤ g s := fun s hs ↦ by
    rw [show (γx s - x) - (γy s - y) = ∫ r in (0 : ℝ)..s, (W (γx r) - W (γy r)) by
      dsimp only [γx, γy]; rw [ODE.globalSolution_eq_integral W hW_lip x s,
        ODE.globalSolution_eq_integral W hW_lip y s, add_sub_cancel_left, add_sub_cancel_left]
      exact (intervalIntegral.integral_sub ((hγc x).intervalIntegrable 0 s)
        ((hγc y).intervalIntegrable 0 s)).symm]
    exact intervalIntegral.norm_integral_le_integral_norm hs
  have hanti : AntitoneOn hfn (Set.Ici 0) := by
    have hh : ∀ s : ℝ, HasDerivAt hfn
        (Real.exp (-(L : ℝ) * s) * (‖W (γx s) - W (γy s)‖ - (L : ℝ) * (g s + τ₀))) s := fun s ↦
      (((Real.hasDerivAt_exp (-(L : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (-(L : ℝ)))).mul
        ((intervalIntegral.integral_hasDerivAt_right (hWc.norm.intervalIntegrable 0 s)
          (hWc.norm.stronglyMeasurableAtFilter _ _) hWc.norm.continuousAt).add_const τ₀)
        ).congr_deriv (by simp only [Function.comp_def, g]; ring)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (((Continuous.comp Real.continuous_exp (continuous_const.mul continuous_id)).mul
        ((intervalIntegral.continuous_primitive (fun a b ↦ hWc.norm.intervalIntegrable a b) 0).add
          continuous_const)).continuousOn)
      (fun s _ ↦ (hh s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hh s).deriv]; refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hτ_le : tauNorm P Q e (γx s - γy s) ≤ g s + τ₀ := by
      rw [show γx s - γy s = (x - y) + ((γx s - x) - (γy s - y)) by abel]
      linarith [tauNorm_add_le h (x - y) ((γx s - x) - (γy s - y)),
        tauNorm_le_norm h ((γx s - x) - (γy s - y)), hsub_le s (interior_subset hs)]
    linarith [hW_tau (γx s) (γy s), mul_le_mul_of_nonneg_left hτ_le L.coe_nonneg]
  have hgt : g t + τ₀ ≤ Real.exp ((L : ℝ) * t) * τ₀ := by
    simpa [hfn, ← mul_assoc, ← Real.exp_add] using mul_le_mul_of_nonneg_left
      ((hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht).trans_eq (by simp [hfn, g]))
      (Real.exp_pos ((L : ℝ) * t)).le
  exact (hsub_le t ht).trans (by linarith [tauNorm_nonneg P Q e (x - y)])

end MinimaxTheorem

/-- **Gu–Zhou Improved Fountain Theorem** (Proposition 3.1 of Shen–Squassina–Zeng,
Gu–Zhou *Adv. Nonlinear Stud.* **17** (2017), Theorem 2.1): an even $C^1$ functional `Φ` on a
Hilbert splitting `X = Y ⊕⊥ Z` satisfying `(PS)_c`, weak sequential continuity of `Φ'`,
`τ`-upper semicontinuity on bounded sets, and linking conditions `(A₁)`–`(A₄)` admits a sequence
of critical points `u_k` with `‖u_k‖ → +∞`. -/
theorem improvedFountainTheorem {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {P Q : X →L[ℝ] X} {e : ℕ → X} {Y Z : Submodule ℝ X}
    {f : HilbertBasis ℕ ℝ Z} (hsplit : FountainSplitting P Q e Y Z f)
    {Φ : X → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_even : ∀ u : X, Φ (-u) = Φ u)
    (hΦ_PS : ∀ c : ℝ, TauCeti.IsPalaisSmaleAt Φ c)
    (hΦ_wsc : ∀ (u : ℕ → X) (u₀ : X),
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)) →
        ∀ ψ : X, Tendsto (fun n ↦ fderiv ℝ Φ (u n) ψ) atTop (𝓝 (fderiv ℝ Φ u₀ ψ)))
    (hΦ_tau_usc : ∀ (u : ℕ → X) (u₀ : X), Bornology.IsBounded (Set.range u) →
      Tendsto (fun n ↦ tauNorm P Q e (u n - u₀)) atTop (𝓝 0) →
        ∀ M : ℝ, (∀ n, M ≤ Φ (u n)) → M ≤ Φ u₀)
    {r ρ : ℕ → ℝ} (hr : ∀ k, 0 < r k ∧ r k < ρ k)
    (hA1 : ∀ k, BddAbove (Φ '' {u : X | u ∈ fountainY Y f (k + 1) ∧ ‖u‖ ≤ ρ k}))
    (hA2 : ∀ k, ∃ a_k m_k : ℝ, a_k < m_k ∧
      (∀ u ∈ fountainY Y f (k + 1), ‖u‖ = ρ k → Φ u ≤ a_k) ∧
      (∀ z ∈ fountainZ f k, ‖z‖ ≤ r k → m_k ≤ Φ z))
    (hA3 : Tendsto (fun k : ℕ ↦ sInf (Φ '' {z : X | z ∈ fountainZ f k ∧ ‖z‖ = r k})) atTop atTop)
    (hA4 : ∀ σ : ℝ, 0 < σ → ∃ C_σ : ℝ, ∀ u : X, tauNorm P Q e u < σ → Φ u ≤ C_σ) :
    ∃ u : ℕ → X, (∀ k : ℕ, fderiv ℝ Φ (u k) = 0) ∧ Tendsto (fun k : ℕ ↦ ‖u k‖) atTop atTop := by
  have hcrit : ∀ k : ℕ, ∃ u_k : X, fderiv ℝ Φ u_k = 0 ∧
      sInf (Φ '' {z : X | z ∈ fountainZ f k ∧ ‖z‖ = r k}) ≤ Φ u_k := fun k ↦ by
    obtain ⟨a_k, m_k, ham, hA2_y, hA2_z⟩ := hA2 k
    let α₀ : ℝ := (a_k + m_k) / 2; let B := FountainBallPt hsplit (k + 1) (ρ k)
    let Γ_k : Set C(B, X) := FountainShiftMap hsplit Φ k (ρ k) α₀
    let b₀ : B := ⟨0, (fountainY Y f (k + 1)).zero_mem, by simpa using ((hr k).1.trans (hr k).2).le⟩
    have h0_Γ : (0 : C(B, X)) ∈ Γ_k := ⟨fun _ ↦ by simp, fun u hu ↦ by
      simpa using (hA2_y u.val u.prop.1 hu).trans (by dsimp only [α₀]; linarith)⟩
    have hΓ_closed : IsClosed Γ_k := by
      rw [show Γ_k = (⋂ u : B, {K : C(B, X) | K (-u) = -K u}) ∩
          (⋂ u : B, {K : C(B, X) | ‖u.val‖ = ρ k → Φ (u.val - K u) ≤ α₀}) by
        ext K; dsimp only [Γ_k, B]; simp]
      refine (isClosed_iInter fun u ↦ isClosed_eq (continuous_eval_const (-u))
        (continuous_eval_const u).neg).inter (isClosed_iInter fun u ↦ ?_)
      by_cases hu : ‖u.val‖ = ρ k
      · simp only [hu, true_implies]
        exact isClosed_le (hΦ_cd.continuous.comp (continuous_const.sub (continuous_eval_const u)))
          continuous_const
      · simp [hu]
    have hJ_bdd : ∀ K : C(B, X), BddAbove (range fun w : B ↦ Φ (w.val - K w)) := fun K ↦ by
      by_cases hK : K = 0
      · obtain ⟨M, hM⟩ := hA1 k
        exact ⟨M, by rintro _ ⟨w, rfl⟩; simpa [hK] using hM ⟨w.val, w.prop, by simp⟩⟩
      · obtain ⟨C_σ, hC_σ⟩ := hA4 (ρ k + ‖K‖ + 1) (by linarith [(hr k).1, (hr k).2, norm_nonneg K])
        exact ⟨C_σ, by rintro _ ⟨w, rfl⟩; exact hC_σ _ ((tauNorm_le_norm hsplit _).trans_lt
          ((norm_sub_le _ _).trans_lt (by linarith [w.prop.2, K.norm_coe_le_norm w])))⟩
    let J : C(B, X) → ℝ := fun K ↦ sSup (range fun w : B ↦ Φ (w.val - K w))
    have hJ_ge : ∀ K ∈ Γ_k,
        sInf (Φ '' {z : X | z ∈ fountainZ f k ∧ ‖z‖ = r k}) ≤ J K := fun K hK ↦ by
      obtain ⟨u, hu_mem, hu_r⟩ := exists_mem_fountainZ_sphere_of_mem_Gamma hsplit k (hr k).1
        (hr k).2 K hK.1 fun u hu_norm ⟨hz, hzr⟩ ↦ by
          have := hK.2 u hu_norm; have := hA2_z _ hz hzr; dsimp only [α₀] at *; linarith
      exact le_trans (csInf_le ⟨m_k, by rintro _ ⟨z, hz, rfl⟩; exact hA2_z z hz.1 hz.2.le⟩
        ⟨u.val - K u, ⟨hu_mem, hu_r⟩, rfl⟩) (le_csSup (hJ_bdd K) (mem_range_self u))
    have hJ_bddBelow : BddBelow (J '' Γ_k) := ⟨sInf (Φ '' {z : X | z ∈ fountainZ f k ∧ ‖z‖ = r k}),
      by rintro _ ⟨K, hK, rfl⟩; exact hJ_ge K hK⟩
    have hJ_lsc : LowerSemicontinuous J := lowerSemicontinuous_iff_isOpen_preimage.mpr fun a ↦ by
      rw [isOpen_iff_mem_nhds]; intro K₀ hK₀
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (lt_csSup_iff (hJ_bdd K₀) ⟨_, mem_range_self b₀⟩).mp hK₀
      filter_upwards [(isOpen_lt continuous_const
        (hΦ_cd.continuous.comp (continuous_const.sub (continuous_eval_const u)))).mem_nhds hu]
        with K hK using hK.trans_le (le_csSup (hJ_bdd K) (mem_range_self u))
    let c_k : ℝ := sInf (J '' Γ_k); have hne_J : (J '' Γ_k).Nonempty := ⟨J 0, ⟨0, h0_Γ, rfl⟩⟩
    have hc_ge : sInf (Φ '' {z : X | z ∈ fountainZ f k ∧ ‖z‖ = r k}) ≤ c_k :=
      le_csInf hne_J (by rintro _ ⟨K, hK, rfl⟩; exact hJ_ge K hK)
    have happrox : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        ∃ x : X, |Φ x - c_k| ≤ ε ∧ ‖fderiv ℝ Φ x‖ ≤ ε := fun ε ⟨hε0, hε1⟩ ↦ by
      by_contra! hno
      let δ : ℝ := min (ε / 8) (Real.sqrt (ε / 2))
      have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
      have hδ_lt : δ < ε / 4 := (min_le_left _ _).trans_lt (by linarith)
      have hδ_sq : δ ^ 2 ≤ ε / 2 := (pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2).trans_eq
        (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ε / 2))
      obtain ⟨_, ⟨K_init, hK_init, rfl⟩, hK_init_lt⟩ :=
        exists_lt_of_csInf_lt hne_J (lt_add_of_pos_right c_k (sq_pos_of_pos hδ_pos))
      obtain ⟨K₀, hK₀_Γ, hK₀_le, _, hEk⟩ := TauCeti.ekeland_on_isClosed hΓ_closed
        (hJ_lsc.lowerSemicontinuousOn Γ_k) hJ_bddBelow (sq_pos_of_pos hδ_pos) hδ_pos hK_init
        hK_init_lt.le
      have hK₀_ge : c_k ≤ J K₀ := csInf_le hJ_bddBelow ⟨K₀, hK₀_Γ, rfl⟩
      let g₀ : B → X := fun w ↦ w.val - K₀ w; let A₀_B : Set B := {w : B | J K₀ - δ ^ 2 ≤ Φ (g₀ w)}
      have hA₀_ne : A₀_B.Nonempty :=
        let ⟨_, ⟨w, rfl⟩, hw⟩ := (lt_csSup_iff (hJ_bdd K₀) ⟨_, mem_range_self b₀⟩).mp
          (sub_lt_self (J K₀) (sq_pos_of_pos hδ_pos)); ⟨w, hw.le⟩
      have hA₀_comp : IsCompact A₀_B := isCompact_univ.of_isClosed_subset
        (IsSeqClosed.isClosed (s := A₀_B) fun w_seq w₀ hw_mem hw_lim ↦ by
          have h1 : Tendsto (fun n ↦ tauNorm P Q e ((w_seq n).val - w₀.val)) atTop (𝓝 0) :=
            tendsto_iff_dist_tendsto_zero.mp hw_lim
          have h2 := h1.add (((K₀.continuous.tendsto w₀).comp hw_lim).sub_const (K₀ w₀)).norm
          exact hΦ_tau_usc _ (g₀ w₀)
            ((Metric.isBounded_closedBall (x := (0 : X)) (r := ρ k + ‖K₀‖)).subset <|
              Set.range_subset_iff.mpr fun n ↦ by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact (norm_sub_le _ _).trans
                  (add_le_add (w_seq n).prop.2 (K₀.norm_coe_le_norm (w_seq n))))
            (squeeze_zero (fun _ ↦ tauNorm_nonneg P Q e _) (fun n ↦
              le_of_eq_of_le (congrArg (tauNorm P Q e) (by dsimp only [g₀]; abel))
                ((tauNorm_sub_le hsplit ((w_seq n).val - w₀.val) (K₀ (w_seq n) - K₀ w₀)).trans
                  (add_le_add le_rfl (tauNorm_le_norm hsplit _))))
              (by simpa using h2)) (J K₀ - δ ^ 2) hw_mem) (subset_univ _)
      have hg₀_cont : ∀ x₀ : X, Continuous (fun w : B ↦ tauNorm P Q e (g₀ w - x₀)) := fun x₀ ↦
        Metric.continuous_iff.mpr fun w₀ η hη ↦ by
          obtain ⟨δ₁, hδ₁, hδ₁_s⟩ := Metric.continuous_iff.mp K₀.continuous w₀ (η / 2) (half_pos hη)
          refine ⟨min (η / 2) δ₁, lt_min (half_pos hη) hδ₁, fun w hw ↦ ?_⟩
          rw [Real.dist_eq]; refine (abs_tauNorm_sub_le hsplit (g₀ w) (g₀ w₀) x₀).trans_lt ?_
          rw [show g₀ w - g₀ w₀ = (w.val - w₀.val) - (K₀ w - K₀ w₀) by dsimp only [g₀]; abel]
          have hd1 : tauNorm P Q e (w.val - w₀.val) < η / 2 := hw.trans_le (min_le_left _ _)
          have hd2 : tauNorm P Q e (K₀ w - K₀ w₀) < η / 2 := (tauNorm_le_norm hsplit _).trans_lt <|
            by simpa [dist_eq_norm] using hδ₁_s w (hw.trans_le (min_le_right _ _))
          exact (tauNorm_sub_le hsplit _ _).trans_lt (by linarith)
      have hderiv : ∀ w ∈ A₀_B, ε < ‖fderiv ℝ Φ (g₀ w)‖ := fun w hw ↦ hno (g₀ w) <| abs_le.mpr
        ⟨by have hw' : J K₀ - δ ^ 2 ≤ Φ (g₀ w) := hw; linarith [hK₀_ge, hδ_sq, hε0],
        by linarith [le_csSup (hJ_bdd K₀) (mem_range_self w), hK₀_le, hK_init_lt, hδ_sq, hε0,
          show (0 : ℝ) ≤ δ ^ 2 / δ * dist K₀ K_init by positivity]⟩
      let R : ℝ := ρ k + ‖K₀‖ + 1
      obtain ⟨W, L, hW_lip, r_min, _, hW_neg, hW_tau, hW_norm, hW_odd, hW_nonpos⟩ :=
        exists_lipschitz_odd_tent_field hsplit hΦ_cd hΦ_even hΦ_wsc hA₀_ne hA₀_comp g₀ hg₀_cont hε0
          (R := R) hderiv
      let T : ℝ := min (r_min / 8) (min (δ ^ 2) 1)
      have hT_pos : 0 < T := lt_min (by positivity) (lt_min (sq_pos_of_pos hδ_pos) one_pos)
      let γ : X → ℝ → X := ODE.globalSolution W hW_lip
      have hγ_step : ∀ x : X, ∀ {t : ℝ}, 0 ≤ t → ‖γ x t - x‖ ≤ t := fun x {t} ht ↦ by
        dsimp only [γ]; rw [ODE.globalSolution_eq_integral W hW_lip x t, add_sub_cancel_left]
        simpa using (intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
          ht).trans (intervalIntegral.integral_mono_on ht ((hW_lip.continuous.comp
            (ODE.continuous_globalSolution_apply W hW_lip x)).norm.intervalIntegrable 0 t)
            (continuous_const.intervalIntegrable 0 t) fun s _ ↦ hW_norm (γ x s))
      have hγ_ball : ∀ w : B, ∀ t ∈ Set.Icc (0 : ℝ) T, γ (g₀ w) t ∈ Metric.closedBall (0 : X) R :=
        fun w t ht ↦ by
          rw [Metric.mem_closedBall, dist_zero_right,
            show γ (g₀ w) t = g₀ w + (γ (g₀ w) t - g₀ w) by abel]
          linarith [norm_add_le (g₀ w) (γ (g₀ w) t - g₀ w),
            (norm_sub_le w.val (K₀ w)).trans (add_le_add w.prop.2 (K₀.norm_coe_le_norm w)),
            hγ_step (g₀ w) ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_right _ 1))]
      have hγ_cont : Continuous (fun w : B ↦ γ (g₀ w) T - g₀ w) :=
        Metric.continuous_iff.mpr fun w₀ η hη ↦ by
          have hC := Real.exp_pos ((L : ℝ) * T)
          obtain ⟨δ₁, hδ₁, hδ₁_s⟩ := Metric.continuous_iff.mp (hg₀_cont (g₀ w₀)) w₀
            (η / Real.exp ((L : ℝ) * T)) (div_pos hη hC)
          refine ⟨δ₁, hδ₁, fun w hw ↦ ?_⟩
          have htau_g : tauNorm P Q e (g₀ w - g₀ w₀) < η / Real.exp ((L : ℝ) * T) := by
            have hs := hδ₁_s w hw; rwa [Real.dist_eq, sub_self, tauNorm_zero, sub_zero,
              abs_of_nonneg (tauNorm_nonneg P Q e _)] at hs
          rw [dist_eq_norm]
          exact (norm_globalSolution_sub_le_tauNorm hsplit hW_lip hW_tau (g₀ w) (g₀ w₀)
            hT_pos.le).trans_lt ((mul_lt_mul_of_pos_left htau_g hC).trans_eq
              (mul_div_cancel₀ η hC.ne'))
      let K₁ : C(B, X) := ⟨fun w ↦ K₀ w - (γ (g₀ w) T - g₀ w), K₀.continuous.sub hγ_cont⟩
      have hγ_odd : ∀ x : X, γ (-x) T = -γ x T := fun x ↦ by
        have hη : ∀ s : ℝ, HasDerivAt (fun r ↦ -γ x r) (W (-γ x s)) s := fun s ↦ by
          dsimp only [γ]; rw [hW_odd]; exact (ODE.hasDerivAt_globalSolution W hW_lip x s).neg
        simpa [γ, ODE.globalSolution_zero] using
          (congrFun (ODE.eq_globalSolution W hW_lip hη) T).symm
      have hΦ_bound : ∀ (w : B) {C : ℝ}, (∀ s ∈ interior (Set.Icc (0 : ℝ) T),
            fderiv ℝ Φ (γ (g₀ w) s) (W (γ (g₀ w) s)) ≤ C) → Φ (γ (g₀ w) T) - Φ (g₀ w) ≤ C * T :=
        fun w {C} hle ↦ by
          have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Φ (γ (g₀ w) s))
              (fderiv ℝ Φ (γ (g₀ w) t) (W (γ (g₀ w) t))) t := fun t ↦
            ((hΦ_cd.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
              (ODE.hasDerivAt_globalSolution W hW_lip (g₀ w) t)
          simpa only [Function.comp_apply, ODE.globalSolution_zero, sub_zero] using
            Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 T) (hΦ_cd.continuous.comp
              (ODE.continuous_globalSolution_apply W hW_lip (g₀ w))).continuousOn
              (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) (C := C)
              (fun s hs ↦ by
                change deriv (fun r ↦ Φ (γ (g₀ w) r)) s ≤ C; rw [(hd s).deriv]; exact hle s hs)
              0 ⟨le_rfl, hT_pos.le⟩ T ⟨hT_pos.le, le_rfl⟩ hT_pos.le
      have hΦ_decr : ∀ w : B, Φ (γ (g₀ w) T) ≤ Φ (g₀ w) := fun w ↦ by
        linarith [hΦ_bound w (C := 0) fun s hs ↦ hW_nonpos _ (hγ_ball w s (interior_subset hs))]
      have hK₁_Γ : K₁ ∈ Γ_k :=
        ⟨fun w ↦ by simp only [K₁, ContinuousMap.coe_mk, g₀, FountainBallPt.val_neg, hK₀_Γ.1 w,
          show -w.val - -K₀ w = -(w.val - K₀ w) by abel, hγ_odd]; abel,
        fun w hw ↦ by
          rw [show w.val - K₁ w = γ (g₀ w) T by simp only [K₁, ContinuousMap.coe_mk, g₀]; abel]
          exact (hΦ_decr w).trans (hK₀_Γ.2 w hw)⟩
      have hdist : dist K₁ K₀ ≤ T := (ContinuousMap.dist_le hT_pos.le).mpr fun w ↦ by
        rw [dist_eq_norm, show K₁ w - K₀ w = -(γ (g₀ w) T - g₀ w) by dsimp [K₁]; abel, norm_neg]
        exact hγ_step (g₀ w) hT_pos.le
      have hJ₁_le : J K₁ ≤ J K₀ - (ε / 4) * T := csSup_le ⟨_, mem_range_self b₀⟩ <| by
        rintro _ ⟨w, rfl⟩; dsimp only
        rw [show w.val - K₁ w = γ (g₀ w) T by simp only [K₁, ContinuousMap.coe_mk, g₀]; abel]
        by_cases hw : w ∈ A₀_B
        · have hle := hΦ_bound w (C := -(ε / 4)) fun s hs ↦
            hW_neg w hw _ (hγ_ball w s (interior_subset hs))
              ((tauNorm_le_norm hsplit _).trans_lt ((hγ_step (g₀ w) (interior_subset hs).1).trans_lt
                ((interior_subset hs).2.trans_lt ((min_le_left _ _).trans_lt (by linarith)))))
          linarith [le_csSup (hJ_bdd K₀) (mem_range_self w)]
        · have hw' : Φ (g₀ w) < J K₀ - δ ^ 2 := not_le.mp (show ¬ J K₀ - δ ^ 2 ≤ Φ (g₀ w) from hw)
          linarith [hΦ_decr w, (mul_le_of_le_one_left hT_pos.le (by linarith : ε / 4 ≤ 1)).trans
            ((min_le_right (r_min / 8) _).trans (min_le_left (δ ^ 2) 1))]
      have hEk_K₁ := hEk K₁ hK₁_Γ fun heq ↦ by
        rw [heq] at hJ₁_le; linarith [mul_pos (by linarith : 0 < ε / 4) hT_pos]
      rw [show δ ^ 2 / δ = δ by field_simp [hδ_pos.ne']] at hEk_K₁
      linarith [(mul_le_mul_of_nonneg_left hdist hδ_pos.le).trans_lt
        (mul_lt_mul_of_pos_right hδ_lt hT_pos)]
    choose x hx_val hx_deriv using fun n : ℕ ↦ happrox (1 / ((n : ℝ) + 1))
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hps_seq : TauCeti.IsPalaisSmaleSeqAt Φ c_k x :=
      ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hx_val
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))),
      squeeze_zero (fun _ ↦ norm_nonneg _) hx_deriv
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))⟩
    obtain ⟨u_k, σ, hσ, hlim⟩ := hΦ_PS c_k x hps_seq
    exact ⟨u_k, tendsto_nhds_unique (((hΦ_cd.continuous_fderiv one_ne_zero).tendsto u_k).comp hlim)
      (hps_seq.tendsto_fderiv.comp hσ.tendsto_atTop),
      (tendsto_nhds_unique ((hΦ_cd.continuous.tendsto u_k).comp hlim)
        (hps_seq.tendsto_apply.comp hσ.tendsto_atTop)).symm ▸ hc_ge⟩
  choose u hu_crit hu_ge using hcrit
  refine ⟨u, hu_crit, Filter.tendsto_atTop.mpr fun M ↦ ?_⟩
  obtain ⟨C_σ, hC_σ⟩ := hA4 (max M 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  filter_upwards [(Filter.tendsto_atTop.mp (tendsto_atTop_mono hu_ge hA3)) (C_σ + 1)] with k hk
  have hnot : ¬ tauNorm P Q e (u k) < max M 1 := fun hlt ↦ by linarith [hC_σ (u k) hlt]
  exact (le_max_left M 1).trans ((not_lt.mp hnot).trans (tauNorm_le_norm hsplit (u k)))

attribute [nolint defsWithUnderscore] fountainFinZ fountainY fountainZ projFinZ tauNorm tauDist
attribute [nolint defsWithUnderscore] FountainBall FountainBallPt.val instNegFountainBallPt
attribute [nolint defsWithUnderscore] instInvolutiveNegFountainBallPt FountainShiftMap
attribute [nolint defsWithUnderscore] instMetricSpaceFountainBallPt

end Papers.arxiv_2402_12006
