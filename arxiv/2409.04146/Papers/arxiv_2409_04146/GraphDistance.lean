module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Clare, Chi-Kwong Li, Edward Poon,
   Eric Swartz, "Noncommutative distances on graphs: An explicit approach via Birkhoff-James
   orthogonality", arXiv:2409.04146, https://arxiv.org/abs/2409.04146v1, DOI:
   https://doi.org/10.1016/j.geomphys.2025.105483. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BirkhoffOrthogonality
public import PaperLib.Analysis.Matrix.SkewNormalForm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.Analysis.NormedSpace.Orthogonality

/-!
# Noncommutative Graph Distance, Trace Formulation, and Birkhoff--James Orthogonality

Formalizes the graph noncommutative distance framework, C\*-algebraic reductions, geodesic upper
bound, skew-symmetric canonical form, trace formulation, and Birkhoff--James orthogonality tools
from Clare--Li--Poon--Swartz (`arXiv:2409.04146v1`).

## Main declarations

- `IsDiracCompatible`, `ncDistance`, `ncDistanceReal`, `ncDistanceHermitianReal`,
  `ncDistance_self`, `ncDistance_symm`, `ncDistance_triangle`, `commutator_diagonal_apply`,
  `l2_opNorm_commutator_diagonal_neg`, `l2_opNorm_commutator_diagonal_add_const`,
  `l2_opNorm_map_ofReal`
- `walkWeightSum`, `walkWeightSum_nil`, `walkWeightSum_cons`, `walkWeight`, `walkWeight_nil`,
  `walkWeight_cons`, `geodesicDistance`, `ncDistance_eq_iSup_real`, `ncDistance_eq_iSup_nonneg`,
  `ncDistance_ofReal_eq_iSup_real`, `abs_sub_le_of_l2_opNorm_commutator_le`,
  `ncDistance_le_walk_weight_sum`, `ncDistance_le_geodesicDistance`,
  `ncDistance_lt_top_iff_reachable`, `ncDistance_ofReal_lt_top_iff_reachable`,
  `isGreatest_ncDistanceReal_commutator_eq_one`,
  `isGreatest_ncDistanceReal_nonneg_eq_one`, `ncDistance_ofReal_eq_ofReal_ncDistanceReal`,
  `isGreatest_ncDistanceHermitianReal_commutator_le_one`,
  `isGreatest_ncDistanceHermitianReal_commutator_eq_one`,
  `isGreatest_ncDistanceHermitianReal_nonneg_eq_one`,
  `ncDistance_eq_ofReal_ncDistanceHermitianReal`, `ncDistanceHermitianReal_map_ofReal`
- `commutator_diagonal_transpose_of_isSymm`, `prop_skew_canonical`, `prop_skew_rayleigh`,
  `traceSet`, `trace_diagonal_mul_commutator_vecMulVec`,
  `l2_opNorm_commutator_le_one_iff_trace_le_one`, `isGreatest_ncDistanceReal_trace`
- `thm_birkhoff_james`, `thm_birkhoff_james_of_dims`, `thm_birkhoff_james_real`, `eq_BJ_local`,
  `eq_BJ_ortho`, `erratum_T_BJ_fin_one`, `erratum_skew_fin_one`, `erratum_skew_rayleigh_fin_one`

## Formalization notes

In `\label{T:BJ}`, `m = n = 1, A = 0, B ≠ 0` fails (`erratum_T_BJ_fin_one`; valid: `A ≠ 0` or
`A ≠ 0 ∨ 1 < m ∨ 1 < n ∨ B = 0`); `\label{skew}` (`erratum_skew_fin_one`,
`erratum_skew_rayleigh_fin_one`) and trace form require `2 ≤ n`; `\label{sec-first-reduc}` norm
attainment `‖[diag a, D]‖ = 1` requires `i ≠ j`.
-/

public section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
  NNReal ENNReal

namespace Papers.arxiv_2409_04146

/-! ### 1. Dirac Operator Compatibility and Noncommutative Distance -/

section DiracAndDistance

/-- Compatibility of `D : Matrix V V ℂ` with `G`: Hermitian and zero off `G.Adj`. -/
def IsDiracCompatible {V : Type*} (G : SimpleGraph V) (D : Matrix V V ℂ) : Prop :=
  D.IsHermitian ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → D i j = 0

/-- Definitional characterization of `IsDiracCompatible`. -/
theorem isDiracCompatible_def {V : Type*} (G : SimpleGraph V) (D : Matrix V V ℂ) :
    IsDiracCompatible G D ↔ D.IsHermitian ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → D i j = 0 := by rfl

/-- Simplification lemma for `IsDiracCompatible`. -/
@[simp, grind =]
theorem isDiracCompatible_iff {V : Type*} (G : SimpleGraph V) (D : Matrix V V ℂ) :
    IsDiracCompatible G D ↔ D.IsHermitian ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → D i j = 0 := by rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Noncommutative distance `d^D(i, j)` between vertices `i` and `j` with respect to `D`. -/
noncomputable def ncDistance (D : Matrix V V ℂ) (i j : V) : ℝ≥0∞ :=
  ⨆ (a : V → ℂ) (_ : ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1),
    ENNReal.ofReal ‖a i - a j‖

/-- Definitional expansion of `ncDistance`. -/
theorem ncDistance_def (D : Matrix V V ℂ) (i j : V) :
    ncDistance D i j = ⨆ (a : V → ℂ) (_ : ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1),
      ENNReal.ofReal ‖a i - a j‖ := by rfl

/-- Real-valued noncommutative distance functional `sSup { a i - a j | ‖[diag a, D]‖ ≤ 1 }`. -/
noncomputable def ncDistanceReal (D : Matrix V V ℝ) (i j : V) : ℝ :=
  sSup { r : ℝ | ∃ a : V → ℝ, ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1 ∧ r = a i - a j }

/-- Definitional expansion of `ncDistanceReal`. -/
theorem ncDistanceReal_def (D : Matrix V V ℝ) (i j : V) :
    ncDistanceReal D i j = sSup { r : ℝ |
      ∃ a : V → ℝ, ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1 ∧ r = a i - a j } := by rfl

/-- The noncommutative distance from any vertex to itself is zero. -/
@[simp]
theorem ncDistance_self (D : Matrix V V ℂ) (i : V) : ncDistance D i i = 0 := by
  rw [ncDistance_def]; simp

/-- Symmetry of the noncommutative distance. -/
theorem ncDistance_symm (D : Matrix V V ℂ) (i j : V) : ncDistance D i j = ncDistance D j i := by
  simp only [ncDistance_def, norm_sub_rev]

/-- Triangle inequality for the noncommutative distance. -/
theorem ncDistance_triangle (D : Matrix V V ℂ) (i j k : V) :
    ncDistance D i k ≤ ncDistance D i j + ncDistance D j k :=
  ncDistance_def D i k ▸ iSup₂_le fun a ha ↦
    (ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ _ _)).trans <|
      (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).le.trans
        (add_le_add (le_iSup₂_of_le a ha le_rfl) (le_iSup₂_of_le a ha le_rfl))

/-- Entrywise formula for the commutator `[diag a, D]`. -/
theorem commutator_diagonal_apply {R : Type*} [CommRing R] (a : V → R) (D : Matrix V V R)
    (i j : V) : (Matrix.diagonal a * D - D * Matrix.diagonal a) i j = (a i - a j) * D i j := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

/-- Negating `a` negates the commutator `[diag a, D]`. -/
theorem commutator_diagonal_neg {R : Type*} [CommRing R] (a : V → R) (D : Matrix V V R) :
    Matrix.diagonal (-a) * D - D * Matrix.diagonal (-a) =
      -(Matrix.diagonal a * D - D * Matrix.diagonal a) := by
  ext i j; simp only [Matrix.neg_apply, commutator_diagonal_apply, Pi.neg_apply]; ring

/-- Adding a constant vector `fun _ ↦ r` leaves `[diag a, D]` invariant. -/
theorem commutator_diagonal_add_const {R : Type*} [CommRing R] (a : V → R) (D : Matrix V V R)
    (r : R) : Matrix.diagonal (a + fun _ ↦ r) * D - D * Matrix.diagonal (a + fun _ ↦ r) =
      Matrix.diagonal a * D - D * Matrix.diagonal a := by
  ext i j; simp only [commutator_diagonal_apply, Pi.add_apply]; ring

private lemma commutator_diagonal_smul {R : Type*} [CommRing R] (c : R) (a : V → R)
    (D : Matrix V V R) : Matrix.diagonal (c • a) * D - D * Matrix.diagonal (c • a) =
      c • (Matrix.diagonal a * D - D * Matrix.diagonal a) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, commutator_diagonal_apply, Pi.smul_apply]
  ring

/-- Negation invariance of the Euclidean operator norm of `[diag a, D]`. -/
theorem l2_opNorm_commutator_diagonal_neg {𝕜 : Type*} [RCLike 𝕜] (a : V → 𝕜) (D : Matrix V V 𝕜) :
    ‖Matrix.diagonal (-a) * D - D * Matrix.diagonal (-a)‖ =
      ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ := by
  rw [commutator_diagonal_neg, norm_neg]

/-- Constant-shift invariance of the Euclidean operator norm of `[diag a, D]`. -/
theorem l2_opNorm_commutator_diagonal_add_const {𝕜 : Type*} [RCLike 𝕜]
    (a : V → 𝕜) (D : Matrix V V 𝕜) (r : 𝕜) :
    ‖Matrix.diagonal (a + fun _ ↦ r) * D - D * Matrix.diagonal (a + fun _ ↦ r)‖ =
      ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ := by
  rw [commutator_diagonal_add_const]

/-- Complexifying a real square matrix preserves its Euclidean operator norm. -/
theorem l2_opNorm_map_ofReal (M : Matrix V V ℝ) : ‖M.map (Complex.ofReal : ℝ → ℂ)‖ = ‖M‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def, Matrix.norm_toEuclideanCLM_map_ofReal]

private lemma commutator_diagonal_map_ofReal (a : V → ℝ) (D : Matrix V V ℝ) :
    (Matrix.diagonal a * D - D * Matrix.diagonal a).map (Complex.ofReal : ℝ → ℂ) =
      Matrix.diagonal (fun k ↦ (a k : ℂ)) * D.map Complex.ofReal -
        D.map Complex.ofReal * Matrix.diagonal (fun k ↦ (a k : ℂ)) := by
  ext i j; rw [Matrix.map_apply, commutator_diagonal_apply, commutator_diagonal_apply]; simp

end DiracAndDistance

/-! ### 2. Real/Nonnegative Reduction, Geodesic Bound, and Attainment -/

section WalkWeights

/-- Weighted length `∑ |D u v|⁻¹` of a walk `p : G.Walk i j` in `ℝ`. -/
noncomputable def walkWeightSum {V : Type*} {G : SimpleGraph V} (D : Matrix V V ℝ) :
    {i j : V} → G.Walk i j → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ q => |D u v|⁻¹ + walkWeightSum D q

/-- Simplification of `walkWeightSum` on the empty walk. -/
@[simp]
theorem walkWeightSum_nil {V : Type*} {G : SimpleGraph V} (D : Matrix V V ℝ) (i : V) :
    walkWeightSum D (SimpleGraph.Walk.nil : G.Walk i i) = 0 := by rfl

/-- Simplification of `walkWeightSum` on a cons walk. -/
@[simp]
theorem walkWeightSum_cons {V : Type*} {G : SimpleGraph V} (D : Matrix V V ℝ) {u v w : V}
    (h : G.Adj u v) (q : G.Walk v w) :
    walkWeightSum D (.cons h q) = |D u v|⁻¹ + walkWeightSum D q := by rfl

private lemma walkWeightSum_nonneg {V : Type*} {G : SimpleGraph V} (D : Matrix V V ℝ)
    {i j : V} (p : G.Walk i j) : 0 ≤ walkWeightSum D p := by
  induction p with
  | nil => simp
  | @cons u v _ _ q ih => simp only [walkWeightSum_cons]; positivity

/-- Extended-real weighted length `∑ (|D u v|)⁻¹` of a walk `p : G.Walk i j` in `ℝ≥0∞`, where
zero-weight edges contribute `⊤`. -/
noncomputable def walkWeight {V : Type*} {G : SimpleGraph V} (D : Matrix V V ℂ) :
    {i j : V} → G.Walk i j → ℝ≥0∞
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ q => (ENNReal.ofReal ‖D u v‖)⁻¹ + walkWeight D q

/-- Simplification of `walkWeight` on the empty walk. -/
@[simp]
theorem walkWeight_nil {V : Type*} {G : SimpleGraph V} (D : Matrix V V ℂ) (i : V) :
    walkWeight D (SimpleGraph.Walk.nil : G.Walk i i) = 0 := by rfl

/-- Simplification of `walkWeight` on a cons walk. -/
@[simp]
theorem walkWeight_cons {V : Type*} {G : SimpleGraph V} (D : Matrix V V ℂ) {u v w : V}
    (h : G.Adj u v) (q : G.Walk v w) :
    walkWeight D (.cons h q) = (ENNReal.ofReal ‖D u v‖)⁻¹ + walkWeight D q := by rfl

/-- Geodesic distance `ℓ^D(i, j)` associated with `D` on `G`. -/
noncomputable def geodesicDistance {V : Type*} (G : SimpleGraph V) (D : Matrix V V ℂ)
    (i j : V) : ℝ≥0∞ :=
  ⨅ p : G.Walk i j, walkWeight D p

/-- Definitional expansion of `geodesicDistance`. -/
theorem geodesicDistance_def {V : Type*} (G : SimpleGraph V) (D : Matrix V V ℂ) (i j : V) :
    geodesicDistance G D i j = ⨅ p : G.Walk i j, walkWeight D p := by rfl

private lemma walkWeight_map_ofReal_eq {V : Type*} {G : SimpleGraph V} (D : Matrix V V ℝ)
    {i j : V} (p : G.Walk i j) (hp : ∀ d ∈ p.darts, D d.fst d.snd ≠ 0) :
    walkWeight (D.map Complex.ofReal) p = ENNReal.ofReal (walkWeightSum D p) := by
  induction p with
  | nil => simp [walkWeight, walkWeightSum]
  | @cons u v _ hadj q ih =>
    have huv_pos : 0 < |D u v| := abs_pos.mpr (hp ⟨(u, v), hadj⟩ (by simp))
    dsimp only [walkWeight, walkWeightSum]
    rw [ih fun d hd ↦ hp d (by simp [hd]), Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs,
      ← ENNReal.ofReal_inv_of_pos huv_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr huv_pos.le) (walkWeightSum_nonneg D q)]

end WalkWeights

section RealReductionAndGeodesic

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma norm_apply_le_l2_opNorm {𝕜 : Type*} [RCLike 𝕜] (M : Matrix V V 𝕜) (u v : V) :
    ‖M u v‖ ≤ ‖M‖ := by
  let ev : EuclideanSpace 𝕜 V := WithLp.toLp 2 (Pi.single v (1 : 𝕜))
  have hev : ‖ev‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, one_pow, Finset.sum_eq_single v]
    · simp [ev]
    · intro k _ hk; simp [ev, Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ v) h
  calc ‖M u v‖ = ‖(M.toEuclideanLin ev) u‖ := by
        change ‖M u v‖ = ‖(M *ᵥ Pi.single v (1 : 𝕜)) u‖; simp
    _ ≤ ‖M.toEuclideanLin ev‖ := PiLp.norm_apply_le _ u
    _ ≤ ‖M‖ * ‖ev‖ := by
        rw [Matrix.l2_opNorm_def]
        exact (LinearMap.toContinuousLinearMap M.toEuclideanLin).le_opNorm ev
    _ = ‖M‖ := by rw [hev, mul_one]

/-- **C*-algebraic real reduction**: for Hermitian `D`, the supremum defining `ncDistance D i j`
may be restricted to real-valued diagonal vectors `a : V → ℝ`. -/
theorem ncDistance_eq_iSup_real {D : Matrix V V ℂ} (hD : D.IsHermitian) (i j : V) :
    ncDistance D i j = ⨆ (a : V → ℝ) (_ : ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D -
      D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ ≤ 1), ENNReal.ofReal |a i - a j| := by
  rw [ncDistance_def]
  refine le_antisymm ?_ (iSup₂_le fun a ha ↦ ?_)
  · refine iSup₂_le fun a ha ↦ ?_
    let z : ℂ := a i - a j
    by_cases hz : z = 0
    · rw [show a i - a j = 0 from hz, norm_zero, ENNReal.ofReal_zero]; exact bot_le
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let ω : ℂ := star z / (‖z‖ : ℂ)
      have hω_norm : ‖ω‖ = 1 := by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
          div_self hz_pos.ne']
      have hωz : ω * z = (‖z‖ : ℂ) := by
        rw [div_mul_eq_mul_div, show star z * z = (‖z‖ : ℂ) ^ 2 by
          rw [RCLike.star_def, Complex.conj_mul'], sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
      let b : V → ℝ := fun k ↦ (ω * a k).re
      have hB_eq : Matrix.diagonal (fun k ↦ (b k : ℂ)) =
          ((1 / 2 : ℝ) : ℂ) • (ω • Matrix.diagonal a + (ω • Matrix.diagonal a)ᴴ) := by
        ext u v; by_cases huv : u = v
        · subst huv
          have h2 : ω * a u + star (ω * a u) = 2 * ((ω * a u).re : ℂ) := by
            simpa [RCLike.star_def, Complex.ofReal_mul] using Complex.add_conj (ω * a u)
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.add_apply,
            Matrix.conjTranspose_apply, smul_eq_mul, b]
          rw [h2]; push_cast; ring
        · simp [b, huv]
      let M : Matrix V V ℂ := ω • Matrix.diagonal a
      have hcomm_eq : Matrix.diagonal (fun k ↦ (b k : ℂ)) * D -
          D * Matrix.diagonal (fun k ↦ (b k : ℂ)) =
          ((1 / 2 : ℝ) : ℂ) • ((M * D - D * M) - (M * D - D * M)ᴴ) := by
        rw [hB_eq, smul_mul_assoc, mul_smul_comm, ← smul_sub, add_mul, mul_add,
          conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hD.eq]
        congr 1; abel
      have hM_comm : M * D - D * M = ω • (Matrix.diagonal a * D - D * Matrix.diagonal a) := by
        dsimp only [M]; rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      have hb_norm : ‖Matrix.diagonal (fun k ↦ (b k : ℂ)) * D -
          D * Matrix.diagonal (fun k ↦ (b k : ℂ))‖ ≤ 1 := by
        rw [hcomm_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        have htri := (norm_sub_le (M * D - D * M) (M * D - D * M)ᴴ).trans_eq
          (by rw [Matrix.l2_opNorm_conjTranspose, hM_comm, norm_smul, hω_norm, one_mul, ← two_mul])
        linarith
      rw [← show |b i - b j| = ‖a i - a j‖ by
        rw [show b i - b j = (ω * z).re by simp [b, z, mul_sub], hωz, Complex.ofReal_re,
          abs_of_nonneg (norm_nonneg _)]]
      exact le_iSup₂_of_le b hb_norm le_rfl
  · rw [← show ‖(a i : ℂ) - (a j : ℂ)‖ = |a i - a j| by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]]
    exact le_iSup₂_of_le (fun k ↦ (a k : ℂ)) ha le_rfl

/-- **Nonnegative reduction**: for Hermitian `D`, `ncDistance D i j` is achieved by restricting
to nonnegative real vectors `a : V → ℝ` with `∀ k, 0 ≤ a k`. -/
theorem ncDistance_eq_iSup_nonneg {D : Matrix V V ℂ} (hD : D.IsHermitian) (i j : V) :
    ncDistance D i j = ⨆ (a : V → ℝ) (_ : (∀ k, 0 ≤ a k) ∧
      ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D -
        D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ ≤ 1), ENNReal.ofReal |a i - a j| := by
  rw [ncDistance_eq_iSup_real hD]
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun a ha ↦ le_iSup₂_of_le a ha.2 le_rfl)
  let a' : V → ℝ := a + fun _ ↦ ‖a‖
  rw [← show |a' i - a' j| = |a i - a j| by simp [a']]
  refine le_iSup₂_of_le a' ⟨fun k ↦ ?_, ?_⟩ le_rfl
  · have hk : |a k| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a k
    dsimp only [a', Pi.add_apply]; linarith [neg_abs_le (a k)]
  · rw [show (fun k ↦ (a' k : ℂ)) = (fun k ↦ (a k : ℂ)) + fun _ ↦ (‖a‖ : ℂ) by ext k; simp [a'],
      l2_opNorm_commutator_diagonal_add_const]
    exact ha

/-- For a real symmetric matrix `D`, `ncDistance (D.map Complex.ofReal) i j` reduces to the
real supremum over `a : V → ℝ` of `ENNReal.ofReal (a i - a j)`. -/
theorem ncDistance_ofReal_eq_iSup_real {D : Matrix V V ℝ} (hD : D.IsSymm) (i j : V) :
    ncDistance (D.map Complex.ofReal) i j =
      ⨆ (a : V → ℝ) (_ : ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1),
        ENNReal.ofReal (a i - a j) := by
  have hHerm : (D.map Complex.ofReal).IsHermitian := by
    ext u v; simp [Matrix.conjTranspose_apply, hD.apply v u]
  rw [ncDistance_eq_iSup_real hHerm]
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
  · rw [← commutator_diagonal_map_ofReal, l2_opNorm_map_ofReal] at ha
    rcases le_total 0 (a i - a j) with hpos | hneg
    · rw [abs_of_nonneg hpos]; exact le_iSup₂_of_le a ha le_rfl
    · rw [abs_of_nonpos hneg, ← show (-a) i - (-a) j = -(a i - a j) by simp; ring]
      exact le_iSup₂_of_le (-a) (by rwa [l2_opNorm_commutator_diagonal_neg]) le_rfl
  · refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (le_iSup₂_of_le a ?_ le_rfl)
    rwa [← commutator_diagonal_map_ofReal, l2_opNorm_map_ofReal]

/-- Entrywise edge bound: `|a u - a v| * |D u v| ≤ ‖[diag a, D]‖`. -/
theorem abs_sub_le_of_l2_opNorm_commutator_le (a : V → ℝ) (D : Matrix V V ℝ) (u v : V) :
    |a u - a v| * |D u v| ≤ ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ := by
  have h := norm_apply_le_l2_opNorm (Matrix.diagonal a * D - D * Matrix.diagonal a) u v
  rwa [commutator_diagonal_apply, Real.norm_eq_abs, abs_mul] at h

/-- Along any walk `p : G.Walk i j` whose darts carry nonzero `D` weights,
`|a i - a j| ≤ ‖[diag a, D]‖ * walkWeightSum D p`. -/
theorem abs_sub_le_l2_opNorm_commutator_mul_walkWeightSum {G : SimpleGraph V}
    (a : V → ℝ) (D : Matrix V V ℝ) {i j : V} (p : G.Walk i j)
    (hp : ∀ d ∈ p.darts, D d.fst d.snd ≠ 0) :
    |a i - a j| ≤ ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ * walkWeightSum D p := by
  induction p with
  | nil => simp [walkWeightSum]
  | @cons u v w hadj q ih =>
    have huv_bd : |a u - a v| ≤ ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ * |D u v|⁻¹ :=
      (le_mul_inv_iff₀ (abs_pos.mpr (hp ⟨(u, v), hadj⟩ (by simp)))).mpr
        (abs_sub_le_of_l2_opNorm_commutator_le a D u v)
    have hq_bd := ih fun d hd ↦ hp d (by simp [hd])
    dsimp only [walkWeightSum]; linarith [abs_sub_le (a u) (a v) (a w), huv_bd, hq_bd]

/-- The noncommutative distance is bounded above by the geodesic distance `ℓ^D(i, j)`. -/
theorem ncDistance_le_geodesicDistance (G : SimpleGraph V) (D : Matrix V V ℂ) (i j : V) :
    ncDistance D i j ≤ geodesicDistance G D i j := by
  rw [ncDistance_def, geodesicDistance_def]
  refine iSup₂_le fun a ha ↦ le_iInf fun p ↦ ?_
  induction p with
  | nil => simp [walkWeight]
  | @cons u v w _ q ih =>
    dsimp only [walkWeight]
    by_cases huv : D u v = 0
    · simp [huv]
    · have huv_pos : 0 < ‖D u v‖ := norm_pos_iff.mpr huv
      have h_entry := norm_apply_le_l2_opNorm (Matrix.diagonal a * D - D * Matrix.diagonal a) u v
      rw [commutator_diagonal_apply, norm_mul] at h_entry
      have huv_enn : ENNReal.ofReal ‖a u - a v‖ ≤ (ENNReal.ofReal ‖D u v‖)⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos huv_pos]
        exact ENNReal.ofReal_le_ofReal
          (by simpa using (le_mul_inv_iff₀ huv_pos).mpr (h_entry.trans ha))
      exact (ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ _ _)).trans <|
        (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).le.trans (add_le_add huv_enn ih)

/-- Upper bound for `ncDistance (D.map Complex.ofReal) i j` by the weight sum of any walk
connecting `i` and `j` with nonzero `D` edge entries. -/
theorem ncDistance_le_walk_weight_sum {G : SimpleGraph V} (D : Matrix V V ℝ) {i j : V}
    (p : G.Walk i j) (hp : ∀ d ∈ p.darts, D d.fst d.snd ≠ 0) :
    ncDistance (D.map Complex.ofReal) i j ≤ ENNReal.ofReal (walkWeightSum D p) :=
  (ncDistance_le_geodesicDistance G _ i j).trans <|
    (iInf_le (walkWeight (D.map Complex.ofReal)) p).trans_eq (walkWeight_map_ofReal_eq D p hp)

/-- On a connected graph whose edges carry nonzero `D` weights, `ncDistance (D.map Complex.ofReal)`
is finite for every pair of vertices. -/
theorem ncDistance_ofReal_lt_top {G : SimpleGraph V} {D : Matrix V V ℝ} (hG : G.Connected)
    (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) (i j : V) :
    ncDistance (D.map Complex.ofReal) i j < ⊤ := by
  obtain ⟨p⟩ := hG i j
  exact (ncDistance_le_walk_weight_sum D p fun d _ ↦ hD_nz _ _ d.adj).trans_lt ENNReal.ofReal_lt_top

private lemma walkWeight_lt_top {V : Type*} {G : SimpleGraph V} {D : Matrix V V ℂ}
    (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) {i j : V} (p : G.Walk i j) :
    walkWeight D p < ⊤ := by
  induction p with
  | nil => simp
  | @cons u v _ hadj q ih =>
    rw [walkWeight_cons]
    refine ENNReal.add_lt_top.mpr ⟨?_, ih⟩
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (hD_nz u v hadj)))

/-- For `D` compatible with `G` and nonzero on edges, `ncDistance D i j < ⊤` holds if and only
if `i` and `j` lie in the same connected component of `G`. -/
theorem ncDistance_lt_top_iff_reachable {G : SimpleGraph V} {D : Matrix V V ℂ}
    (hcompat : IsDiracCompatible G D) (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) (i j : V) :
    ncDistance D i j < ⊤ ↔ G.Reachable i j := by
  refine ⟨fun hlt ↦ ?_, fun ⟨p⟩ ↦ ?_⟩
  · classical
    by_contra hnreach
    have htop : ncDistance D i j = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun t ↦ ?_
      let a : V → ℂ := fun k ↦ if G.Reachable i k then (t : ℂ) else 0
      have hcomm : Matrix.diagonal a * D - D * Matrix.diagonal a = 0 := by
        ext u v
        rw [commutator_diagonal_apply, Matrix.zero_apply]
        by_cases huv : u = v
        · subst huv; simp
        · by_cases hadj : G.Adj u v
          · have hiff : G.Reachable i u ↔ G.Reachable i v :=
              ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
            simp [a, hiff]
          · simp [hcompat.2 u v huv hadj]
      have ha_norm : ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1 := by
        rw [hcomm, norm_zero]; exact zero_le_one
      have haij : ‖a i - a j‖ = (t : ℝ) := by simp [a, hnreach]
      calc (t : ℝ≥0∞) = ENNReal.ofReal ‖a i - a j‖ := by rw [haij, ENNReal.ofReal_coe_nnreal]
        _ ≤ ncDistance D i j := by
          rw [ncDistance_def]; exact le_iSup₂_of_le a ha_norm le_rfl
    exact hlt.ne htop
  · exact (ncDistance_le_geodesicDistance G D i j).trans_lt
      ((iInf_le (walkWeight D) p).trans_lt (walkWeight_lt_top hD_nz p))

/-- Real-matrix finiteness characterization: for symmetric `D` supported on edges of `G` and
nonzero on every edge, `ncDistance (D.map Complex.ofReal) i j < ⊤` iff `G.Reachable i j`. -/
theorem ncDistance_ofReal_lt_top_iff_reachable {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD_symm : D.IsSymm) (hD_off : ∀ i j, i ≠ j → ¬ G.Adj i j → D i j = 0)
    (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) (i j : V) :
    ncDistance (D.map Complex.ofReal) i j < ⊤ ↔ G.Reachable i j := by
  have hHerm : (D.map Complex.ofReal).IsHermitian := by
    ext u v; simp [Matrix.conjTranspose_apply, hD_symm.apply v u]
  refine ncDistance_lt_top_iff_reachable ⟨hHerm, ?_⟩ ?_ i j
  · intro u v huv hnad; simp [hD_off u v huv hnad]
  · intro u v hadj; simp [hD_nz u v hadj]

/-- On a connected graph with nonzero `D` edge entries, the real feasible set achieves its
supremum `ncDistanceReal D i j` under the commutator constraint `‖[diag a, D]‖ ≤ 1`. -/
theorem isGreatest_ncDistanceReal_commutator_le_one {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hG : G.Connected) (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) (i j : V) :
    IsGreatest { r : ℝ |
      ∃ a : V → ℝ, ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1 ∧ r = a i - a j }
      (ncDistanceReal D i j) := by
  let S : Set (V → ℝ) :=
    { a : V → ℝ | a j = 0 ∧ ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1 }
  let L : (V → ℝ) →ₗ[ℝ] Matrix V V ℝ :=
    { toFun := fun a ↦ Matrix.diagonal a * D - D * Matrix.diagonal a
      map_add' := fun a b ↦ by
        ext u v; simp only [Matrix.add_apply, commutator_diagonal_apply, Pi.add_apply]; ring
      map_smul' := fun c a ↦ by simpa only [RingHom.id_apply] using commutator_diagonal_smul c a D }
  choose p hp_nz using fun k : V ↦
    show ∃ p : G.Walk k j, ∀ d ∈ p.darts, D d.fst d.snd ≠ 0 from
      let ⟨p⟩ := hG k j; ⟨p, fun d _ ↦ hD_nz _ _ d.adj⟩
  have hS_bdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨∑ k : V, walkWeightSum D (p k), fun a ha ↦ (pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun k _ ↦ walkWeightSum_nonneg D (p k))).mpr fun k ↦ ?_⟩
    have h1 := abs_sub_le_l2_opNorm_commutator_mul_walkWeightSum a D (p k) (hp_nz k)
    rw [ha.1, sub_zero, ← Real.norm_eq_abs] at h1
    exact (h1.trans
      (by simpa using mul_le_mul_of_nonneg_right ha.2 (walkWeightSum_nonneg D (p k)))).trans
      (Finset.single_le_sum (fun m _ ↦ walkWeightSum_nonneg D (p m)) (Finset.mem_univ k))
  obtain ⟨a_max, ha_mem, ha_max⟩ := (Metric.isCompact_of_isClosed_isBounded
    ((isClosed_singleton.preimage (continuous_apply j)).inter
      (isClosed_Iic.preimage L.continuous_of_finiteDimensional.norm)) hS_bdd).exists_isMaxOn
    ⟨0, rfl, by simp⟩ ((continuous_apply i).sub (continuous_apply j)).continuousOn
  have hmax_mem : a_max i - a_max j ∈ { r : ℝ |
      ∃ a : V → ℝ, ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1 ∧ r = a i - a j } :=
    ⟨a_max, ha_mem.2, rfl⟩
  have hmax_ub : ∀ r ∈ { r : ℝ |
      ∃ a : V → ℝ, ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1 ∧ r = a i - a j },
      r ≤ a_max i - a_max j := by
    rintro r ⟨a, ha, rfl⟩
    let a' : V → ℝ := a + fun _ ↦ -a j
    simpa [a'] using ha_max (show a' ∈ S from
      ⟨by simp [a'], by dsimp [a']; rwa [l2_opNorm_commutator_diagonal_add_const]⟩)
  rw [show ncDistanceReal D i j = a_max i - a_max j from by
    rw [ncDistanceReal_def]
    exact le_antisymm (csSup_le ⟨_, hmax_mem⟩ hmax_ub) (le_csSup ⟨_, hmax_ub⟩ hmax_mem)]
  exact ⟨hmax_mem, hmax_ub⟩

private lemma l2_opNorm_commutator_inv_smul {x : V → ℝ} {D : Matrix V V ℝ}
    (hx : 0 < ‖Matrix.diagonal x * D - D * Matrix.diagonal x‖) :
    ‖Matrix.diagonal (‖Matrix.diagonal x * D - D * Matrix.diagonal x‖⁻¹ • x) * D -
      D * Matrix.diagonal (‖Matrix.diagonal x * D - D * Matrix.diagonal x‖⁻¹ • x)‖ = 1 := by
  rw [commutator_diagonal_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
    inv_mul_cancel₀ hx.ne']

/-- On a connected graph with nonzero `D` edge entries and distinct vertices `i ≠ j`, the supremum
`ncDistanceReal D i j` is attained at a diagonal vector with `‖[diag a, D]‖ = 1`. -/
theorem isGreatest_ncDistanceReal_commutator_eq_one {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hG : G.Connected) (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) {i j : V} (hij : i ≠ j) :
    IsGreatest { r : ℝ |
      ∃ a : V → ℝ, ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ = 1 ∧ r = a i - a j }
      (ncDistanceReal D i j) := by
  obtain ⟨⟨a, ha_le, ha_eq⟩, ha_ub⟩ := isGreatest_ncDistanceReal_commutator_le_one hG hD_nz i j
  obtain ⟨w, hw_adj⟩ := (hG i j).nonempty_neighborSet_left hij
  let e : V → ℝ := Pi.single i (1 : ℝ)
  have he_norm_pos : 0 < ‖Matrix.diagonal e * D - D * Matrix.diagonal e‖ := by
    refine norm_pos_iff.mpr fun hzero ↦ hD_nz i w hw_adj ?_
    have h0 := congrFun (congrFun hzero i) w
    rw [commutator_diagonal_apply, Matrix.zero_apply] at h0
    simpa [e, hw_adj.ne.symm] using h0
  let c : ℝ := ‖Matrix.diagonal e * D - D * Matrix.diagonal e‖⁻¹
  have hpos_dist : 0 < ncDistanceReal D i j := by
    have hle := ha_ub ⟨c • e, (l2_opNorm_commutator_inv_smul he_norm_pos).le, rfl⟩
    have hce : (c • e) i - (c • e) j = c := by simp [e, hij.symm]
    linarith [hce, inv_pos.mpr he_norm_pos]
  have ha_norm_pos : 0 < ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ := by
    refine norm_pos_iff.mpr fun hzero ↦ (lt_irrefl (0 : ℝ)) ?_
    obtain ⟨p⟩ := hG i j
    have hbd := abs_sub_le_l2_opNorm_commutator_mul_walkWeightSum a D p (fun d _ ↦ hD_nz _ _ d.adj)
    rw [hzero, norm_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at hbd
    rwa [ha_eq, hbd, sub_self] at hpos_dist
  have ha_norm_eq : ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ = 1 := by
    by_contra hne
    let s : ℝ := ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖⁻¹
    have hs_gt : 1 < s := (one_lt_inv₀ ha_norm_pos).mpr (lt_of_le_of_ne ha_le hne)
    have hle := ha_ub ⟨s • a, (l2_opNorm_commutator_inv_smul ha_norm_pos).le, rfl⟩
    rw [show (s • a) i - (s • a) j = s * ncDistanceReal D i j by
      simp [Pi.smul_apply, smul_eq_mul, ha_eq]; ring] at hle
    nlinarith
  exact ⟨⟨a, ha_norm_eq, ha_eq⟩, fun r ⟨b, hb, hr⟩ ↦ hr ▸ ha_ub ⟨b, hb.le, rfl⟩⟩

/-- Nonnegative attainment of `ncDistanceReal D i j`: there exists `a : V → ℝ` with `∀ k, 0 ≤ a k`,
`‖[diag a, D]‖ = 1`, and `|a i - a j| = ncDistanceReal D i j`. -/
theorem isGreatest_ncDistanceReal_nonneg_eq_one {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hG : G.Connected) (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) {i j : V} (hij : i ≠ j) :
    IsGreatest { r : ℝ | ∃ a : V → ℝ, (∀ k, 0 ≤ a k) ∧
      ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ = 1 ∧ r = |a i - a j| }
      (ncDistanceReal D i j) := by
  obtain ⟨⟨a, ha_norm, ha_eq⟩, _⟩ := isGreatest_ncDistanceReal_commutator_eq_one hG hD_nz hij
  have h_le_all := (isGreatest_ncDistanceReal_commutator_le_one hG hD_nz i j).2
  let b : V → ℝ := a + fun _ ↦ ‖a‖
  refine ⟨⟨b, fun k ↦ ?_,
    by simpa only [b, l2_opNorm_commutator_diagonal_add_const] using ha_norm,
    by rw [show b i - b j = a i - a j by simp [b], ← ha_eq,
      abs_of_nonneg (h_le_all ⟨0, by simp, by simp⟩)]⟩, ?_⟩
  · have hk : |a k| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a k
    dsimp only [b, Pi.add_apply]; linarith [neg_abs_le (a k)]
  · rintro r ⟨c, _, hc_norm, rfl⟩
    have hneg : -c i - -c j ≤ ncDistanceReal D i j :=
      h_le_all ⟨-c, by rw [l2_opNorm_commutator_diagonal_neg, hc_norm], rfl⟩
    exact abs_le.mpr ⟨by linarith, h_le_all ⟨c, hc_norm.le, rfl⟩⟩

/-- For connected `G`, real symmetric `D` with nonzero edge weights, `ncDistance (D.map ofReal)`
equals `ENNReal.ofReal (ncDistanceReal D i j)`. -/
theorem ncDistance_ofReal_eq_ofReal_ncDistanceReal {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hG : G.Connected) (hD_symm : D.IsSymm) (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) (i j : V) :
    ncDistance (D.map Complex.ofReal) i j = ENNReal.ofReal (ncDistanceReal D i j) := by
  rw [ncDistance_ofReal_eq_iSup_real hD_symm]
  obtain ⟨⟨a, ha_le, ha_eq⟩, ha_ub⟩ := isGreatest_ncDistanceReal_commutator_le_one hG hD_nz i j
  exact le_antisymm (iSup₂_le fun b hb ↦ ENNReal.ofReal_le_ofReal (ha_ub ⟨b, hb, rfl⟩))
    (ha_eq ▸ le_iSup₂_of_le a ha_le le_rfl)

/-- Real-valued noncommutative distance functional for complex `D`:
`sSup { a i - a j | a : V → ℝ, ‖[diag a, D]‖ ≤ 1 }`. -/
noncomputable def ncDistanceHermitianReal (D : Matrix V V ℂ) (i j : V) : ℝ :=
  sSup { r : ℝ | ∃ a : V → ℝ,
    ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ ≤ 1 ∧
      r = a i - a j }

/-- Definitional expansion of `ncDistanceHermitianReal`. -/
theorem ncDistanceHermitianReal_def (D : Matrix V V ℂ) (i j : V) :
    ncDistanceHermitianReal D i j = sSup { r : ℝ | ∃ a : V → ℝ,
      ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ ≤ 1 ∧
        r = a i - a j } := by rfl

private lemma commutator_diagonal_ofReal_smul (c : ℝ) (a : V → ℝ) (D : Matrix V V ℂ) :
    Matrix.diagonal (fun k ↦ ((c • a) k : ℂ)) * D -
      D * Matrix.diagonal (fun k ↦ ((c • a) k : ℂ)) =
      c • (Matrix.diagonal (fun k ↦ (a k : ℂ)) * D -
        D * Matrix.diagonal (fun k ↦ (a k : ℂ))) := by
  ext u v
  simp only [Matrix.smul_apply, commutator_diagonal_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.real_smul]
  ring

private lemma abs_sub_le_l2_opNorm_commutator_ofReal_mul_walkWeightSum {G : SimpleGraph V}
    (a : V → ℝ) (D : Matrix V V ℂ) {i j : V} (p : G.Walk i j)
    (hp : ∀ d ∈ p.darts, D d.fst d.snd ≠ 0) :
    |a i - a j| ≤
      ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ *
        walkWeightSum (D.map norm) p := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have huv_pos : 0 < ‖D u v‖ := norm_pos_iff.mpr (hp ⟨(u, v), hadj⟩ (by simp))
    have h_entry := norm_apply_le_l2_opNorm
      (Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))) u v
    rw [commutator_diagonal_apply, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h_entry
    have huv_bd : |a u - a v| ≤
        ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ *
          |(D.map norm) u v|⁻¹ := by
      rw [Matrix.map_apply, abs_of_nonneg huv_pos.le]
      exact (le_mul_inv_iff₀ huv_pos).mpr h_entry
    have hq_bd := ih fun d hd ↦ hp d (by simp [hd])
    rw [walkWeightSum_cons]
    linarith [abs_sub_le (a u) (a v) (a w), huv_bd, hq_bd]

private lemma l2_opNorm_commutator_ofReal_inv_smul {x : V → ℝ} {D : Matrix V V ℂ}
    (hx : 0 < ‖Matrix.diagonal (fun k ↦ (x k : ℂ)) * D -
      D * Matrix.diagonal (fun k ↦ (x k : ℂ))‖) :
    ‖Matrix.diagonal (fun k ↦ ((‖Matrix.diagonal (fun m ↦ (x m : ℂ)) * D -
        D * Matrix.diagonal (fun m ↦ (x m : ℂ))‖⁻¹ • x) k : ℂ)) * D -
      D * Matrix.diagonal (fun k ↦ ((‖Matrix.diagonal (fun m ↦ (x m : ℂ)) * D -
        D * Matrix.diagonal (fun m ↦ (x m : ℂ))‖⁻¹ • x) k : ℂ))‖ = 1 := by
  rw [commutator_diagonal_ofReal_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
    inv_mul_cancel₀ hx.ne']

/-- On a connected graph with nonzero `D` edge entries, the real feasible set achieves its
supremum `ncDistanceHermitianReal D i j` under `‖[diag a, D]‖ ≤ 1`. -/
theorem isGreatest_ncDistanceHermitianReal_commutator_le_one {G : SimpleGraph V}
    {D : Matrix V V ℂ} (hG : G.Connected) (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) (i j : V) :
    IsGreatest { r : ℝ | ∃ a : V → ℝ,
      ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ ≤ 1 ∧
        r = a i - a j } (ncDistanceHermitianReal D i j) := by
  let S : Set (V → ℝ) := { a : V → ℝ | a j = 0 ∧
    ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ ≤ 1 }
  let L : (V → ℝ) →ₗ[ℝ] Matrix V V ℂ :=
    { toFun := fun a ↦
        Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))
      map_add' := fun a b ↦ by
        ext u v
        simp only [Matrix.add_apply, commutator_diagonal_apply, Pi.add_apply, Complex.ofReal_add]
        ring
      map_smul' := fun c a ↦ by
        simpa only [RingHom.id_apply] using commutator_diagonal_ofReal_smul c a D }
  choose p hp_nz using fun k : V ↦
    show ∃ p : G.Walk k j, ∀ d ∈ p.darts, D d.fst d.snd ≠ 0 from
      let ⟨p⟩ := hG k j; ⟨p, fun d _ ↦ hD_nz _ _ d.adj⟩
  have hS_bdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨∑ k : V, walkWeightSum (D.map norm) (p k), fun a ha ↦ (pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun k _ ↦ walkWeightSum_nonneg (D.map norm) (p k))).mpr fun k ↦ ?_⟩
    have h1 :=
      abs_sub_le_l2_opNorm_commutator_ofReal_mul_walkWeightSum a D (p k) (hp_nz k)
    rw [ha.1, sub_zero, ← Real.norm_eq_abs] at h1
    exact (h1.trans
      (by simpa using
        mul_le_mul_of_nonneg_right ha.2 (walkWeightSum_nonneg (D.map norm) (p k)))).trans
      (Finset.single_le_sum
        (fun m _ ↦ walkWeightSum_nonneg (D.map norm) (p m)) (Finset.mem_univ k))
  obtain ⟨a_max, ha_mem, ha_max⟩ := (Metric.isCompact_of_isClosed_isBounded
    ((isClosed_singleton.preimage (continuous_apply j)).inter
      (isClosed_Iic.preimage L.continuous_of_finiteDimensional.norm)) hS_bdd).exists_isMaxOn
    ⟨0, rfl, by simp⟩ ((continuous_apply i).sub (continuous_apply j)).continuousOn
  have hmax_mem : a_max i - a_max j ∈ { r : ℝ | ∃ a : V → ℝ,
      ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ ≤ 1 ∧
        r = a i - a j } := ⟨a_max, ha_mem.2, rfl⟩
  have hmax_ub : ∀ r ∈ { r : ℝ | ∃ a : V → ℝ,
      ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ ≤ 1 ∧
        r = a i - a j }, r ≤ a_max i - a_max j := by
    rintro r ⟨a, ha, rfl⟩
    let a' : V → ℝ := a + fun _ ↦ -a j
    have ha'_norm : ‖Matrix.diagonal (fun k ↦ (a' k : ℂ)) * D -
        D * Matrix.diagonal (fun k ↦ (a' k : ℂ))‖ ≤ 1 := by
      have hshift : (fun k ↦ (a' k : ℂ)) = (fun k ↦ (a k : ℂ)) + fun _ ↦ (-a j : ℂ) := by
        ext k; simp [a']
      rw [hshift, l2_opNorm_commutator_diagonal_add_const]
      exact ha
    simpa [a'] using ha_max (show a' ∈ S from ⟨by simp [a'], ha'_norm⟩)
  rw [show ncDistanceHermitianReal D i j = a_max i - a_max j from by
    rw [ncDistanceHermitianReal_def]
    exact le_antisymm (csSup_le ⟨_, hmax_mem⟩ hmax_ub) (le_csSup ⟨_, hmax_ub⟩ hmax_mem)]
  exact ⟨hmax_mem, hmax_ub⟩

/-- On a connected graph with nonzero `D` edge entries and distinct vertices `i ≠ j`, the supremum
`ncDistanceHermitianReal D i j` is attained at a real diagonal vector with `‖[diag a, D]‖ = 1`. -/
theorem isGreatest_ncDistanceHermitianReal_commutator_eq_one {G : SimpleGraph V}
    {D : Matrix V V ℂ} (hG : G.Connected) (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0)
    {i j : V} (hij : i ≠ j) :
    IsGreatest { r : ℝ | ∃ a : V → ℝ,
      ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ = 1 ∧
        r = a i - a j } (ncDistanceHermitianReal D i j) := by
  obtain ⟨⟨a, ha_le, ha_eq⟩, ha_ub⟩ :=
    isGreatest_ncDistanceHermitianReal_commutator_le_one hG hD_nz i j
  obtain ⟨w, hw_adj⟩ := (hG i j).nonempty_neighborSet_left hij
  let e : V → ℝ := Pi.single i (1 : ℝ)
  have he_norm_pos : 0 < ‖Matrix.diagonal (fun k ↦ (e k : ℂ)) * D -
      D * Matrix.diagonal (fun k ↦ (e k : ℂ))‖ := by
    refine norm_pos_iff.mpr fun hzero ↦ hD_nz i w hw_adj ?_
    have h0 := congrFun (congrFun hzero i) w
    rw [commutator_diagonal_apply, Matrix.zero_apply] at h0
    simpa [e, hw_adj.ne.symm] using h0
  let c : ℝ := ‖Matrix.diagonal (fun k ↦ (e k : ℂ)) * D -
    D * Matrix.diagonal (fun k ↦ (e k : ℂ))‖⁻¹
  have hpos_dist : 0 < ncDistanceHermitianReal D i j := by
    have hle := ha_ub ⟨c • e, (l2_opNorm_commutator_ofReal_inv_smul he_norm_pos).le, rfl⟩
    have hce : (c • e) i - (c • e) j = c := by simp [e, hij.symm]
    linarith [hce, inv_pos.mpr he_norm_pos]
  have ha_norm_pos : 0 < ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D -
      D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ := by
    refine norm_pos_iff.mpr fun hzero ↦ (lt_irrefl (0 : ℝ)) ?_
    obtain ⟨p⟩ := hG i j
    have hbd := abs_sub_le_l2_opNorm_commutator_ofReal_mul_walkWeightSum
      a D p (fun d _ ↦ hD_nz _ _ d.adj)
    rw [hzero, norm_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at hbd
    rwa [ha_eq, hbd, sub_self] at hpos_dist
  have ha_norm_eq : ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D -
      D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ = 1 := by
    by_contra hne
    let s : ℝ := ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D -
      D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖⁻¹
    have hs_gt : 1 < s := (one_lt_inv₀ ha_norm_pos).mpr (lt_of_le_of_ne ha_le hne)
    have hle := ha_ub ⟨s • a, (l2_opNorm_commutator_ofReal_inv_smul ha_norm_pos).le, rfl⟩
    rw [show (s • a) i - (s • a) j = s * ncDistanceHermitianReal D i j by
      simp [Pi.smul_apply, smul_eq_mul, ha_eq]; ring] at hle
    nlinarith
  exact ⟨⟨a, ha_norm_eq, ha_eq⟩, fun r ⟨b, hb, hr⟩ ↦ hr ▸ ha_ub ⟨b, hb.le, rfl⟩⟩

/-- Nonnegative attainment of `ncDistanceHermitianReal D i j`: there exists `a : V → ℝ` with
`∀ k, 0 ≤ a k`, `‖[diag a, D]‖ = 1`, and `|a i - a j| = ncDistanceHermitianReal D i j`. -/
theorem isGreatest_ncDistanceHermitianReal_nonneg_eq_one {G : SimpleGraph V}
    {D : Matrix V V ℂ} (hG : G.Connected) (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0)
    {i j : V} (hij : i ≠ j) :
    IsGreatest { r : ℝ | ∃ a : V → ℝ, (∀ k, 0 ≤ a k) ∧
      ‖Matrix.diagonal (fun k ↦ (a k : ℂ)) * D - D * Matrix.diagonal (fun k ↦ (a k : ℂ))‖ = 1 ∧
        r = |a i - a j| } (ncDistanceHermitianReal D i j) := by
  obtain ⟨⟨a, ha_norm, ha_eq⟩, _⟩ :=
    isGreatest_ncDistanceHermitianReal_commutator_eq_one hG hD_nz hij
  have h_le_all := (isGreatest_ncDistanceHermitianReal_commutator_le_one hG hD_nz i j).2
  let b : V → ℝ := a + fun _ ↦ ‖a‖
  have hb_norm : ‖Matrix.diagonal (fun k ↦ (b k : ℂ)) * D -
      D * Matrix.diagonal (fun k ↦ (b k : ℂ))‖ = 1 := by
    have hshift : (fun k ↦ (b k : ℂ)) = (fun k ↦ (a k : ℂ)) + fun _ ↦ (‖a‖ : ℂ) := by
      ext k; simp [b]
    rw [hshift, l2_opNorm_commutator_diagonal_add_const]
    exact ha_norm
  refine ⟨⟨b, fun k ↦ ?_, hb_norm,
    by rw [show b i - b j = a i - a j by simp [b], ← ha_eq,
      abs_of_nonneg (h_le_all ⟨0, by simp, by simp⟩)]⟩, ?_⟩
  · have hk : |a k| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a k
    dsimp only [b, Pi.add_apply]; linarith [neg_abs_le (a k)]
  · rintro r ⟨c, _, hc_norm, rfl⟩
    have hneg_norm : ‖Matrix.diagonal (fun k ↦ ((-c) k : ℂ)) * D -
        D * Matrix.diagonal (fun k ↦ ((-c) k : ℂ))‖ = 1 := by
      have hneg_fn : (fun k ↦ ((-c) k : ℂ)) = -(fun k ↦ (c k : ℂ)) := by ext k; simp
      rw [hneg_fn, l2_opNorm_commutator_diagonal_neg]
      exact hc_norm
    have hneg : -c i - -c j ≤ ncDistanceHermitianReal D i j :=
      h_le_all ⟨-c, hneg_norm.le, rfl⟩
    exact abs_le.mpr ⟨by linarith, h_le_all ⟨c, hc_norm.le, rfl⟩⟩

/-- For connected `G` and Hermitian `D` with nonzero edge weights, `ncDistance D i j` equals
`ENNReal.ofReal (ncDistanceHermitianReal D i j)`. -/
theorem ncDistance_eq_ofReal_ncDistanceHermitianReal {G : SimpleGraph V} {D : Matrix V V ℂ}
    (hG : G.Connected) (hD : D.IsHermitian) (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) (i j : V) :
    ncDistance D i j = ENNReal.ofReal (ncDistanceHermitianReal D i j) := by
  rw [ncDistance_eq_iSup_real hD]
  obtain ⟨⟨a, ha_le, ha_eq⟩, ha_ub⟩ :=
    isGreatest_ncDistanceHermitianReal_commutator_le_one hG hD_nz i j
  refine le_antisymm (iSup₂_le fun b hb ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · rcases le_total 0 (b i - b j) with hpos | hneg
    · rw [abs_of_nonneg hpos]; exact ha_ub ⟨b, hb, rfl⟩
    · rw [abs_of_nonpos hneg, ← show (-b) i - (-b) j = -(b i - b j) by simp; ring]
      have hneg_norm : ‖Matrix.diagonal (fun k ↦ ((-b) k : ℂ)) * D -
          D * Matrix.diagonal (fun k ↦ ((-b) k : ℂ))‖ ≤ 1 := by
        have hneg_fn : (fun k ↦ ((-b) k : ℂ)) = -(fun k ↦ (b k : ℂ)) := by ext k; simp
        rw [hneg_fn, l2_opNorm_commutator_diagonal_neg]
        exact hb
      exact ha_ub ⟨-b, hneg_norm, rfl⟩
  · exact (ENNReal.ofReal_le_ofReal (ha_eq ▸ le_abs_self _)).trans (le_iSup₂_of_le a ha_le le_rfl)

/-- For a real matrix `D`, `ncDistanceHermitianReal (D.map Complex.ofReal) i j` agrees with
`ncDistanceReal D i j`. -/
theorem ncDistanceHermitianReal_map_ofReal (D : Matrix V V ℝ) (i j : V) :
    ncDistanceHermitianReal (D.map Complex.ofReal) i j = ncDistanceReal D i j := by
  rw [ncDistanceHermitianReal_def, ncDistanceReal_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, ← commutator_diagonal_map_ofReal, l2_opNorm_map_ofReal]

end RealReductionAndGeodesic

/-! ### 3. Commutator Skew-Symmetry, Canonical Form, and Trace Formulation -/

section SkewAndTraceForm

/-- When `D` is symmetric, the commutator `[diag a, D]` is skew-symmetric. -/
theorem commutator_diagonal_transpose_of_isSymm {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (a : V → R) {D : Matrix V V R} (hD : D.IsSymm) :
    (Matrix.diagonal a * D - D * Matrix.diagonal a)ᵀ =
      -(Matrix.diagonal a * D - D * Matrix.diagonal a) := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, hD.eq]; abel

/-- **Real skew-symmetric canonical form**: orthogonal congruence to `skewCanonicalMatrix`,
nonzero complex eigenvalues `± i s_j`, and leading parameter `s 0 = ‖T‖`. -/
theorem prop_skew_canonical {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : Tᵀ = -T) :
    ∃ (r : ℕ) (h2r : 2 * r ≤ n) (s : Fin r → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ),
      Q ∈ orthogonalGroup (Fin n) ℝ ∧ Antitone s ∧ (∀ j, 0 < s j) ∧
      Qᵀ * T * Q = skewCanonicalMatrix n r h2r s ∧
      (∀ {z : ℂ}, z ≠ 0 →
        ((T.map Complex.ofRealHom).charpoly.IsRoot z ↔
          ∃ j : Fin r, z = Complex.I * (s j : ℂ) ∨ z = -(Complex.I * (s j : ℂ)))) ∧
      (∀ hr : 0 < r, s ⟨0, hr⟩ = ‖T‖) := by
  obtain ⟨r, h2r, s, Q, hQ, hs_anti, hs_pos, hQTQ⟩ :=
    Matrix.exists_orthogonal_skewCanonicalMatrix hT
  exact ⟨r, h2r, s, Q, hQ, hs_anti, hs_pos, hQTQ,
    fun hz ↦ Matrix.isRoot_charpoly_map_ofReal_iff_of_skew hQ hQTQ hz,
    fun hr ↦ Matrix.head_eq_l2_opNorm_of_skewCanonical hr hs_anti hs_pos hQ hQTQ⟩

/-- **Orthonormal Rayleigh characterization** of `‖T‖` for real skew-symmetric `T` when
`2 ≤ n`. -/
theorem prop_skew_rayleigh {n : ℕ} (hn : 2 ≤ n) {T : Matrix (Fin n) (Fin n) ℝ} (hT : Tᵀ = -T) :
    IsGreatest ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ (T *ᵥ p.2)) ''
      { p | p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 ∧ p.1 ⬝ᵥ p.2 = 0 }) ‖T‖ := by
  obtain ⟨x, y, hx, hy, hxy, hray⟩ :=
    Matrix.exists_orthonormal_dotProduct_eq_l2_opNorm_of_skew hn hT
  exact ⟨⟨(x, y), ⟨hx, hy, hxy⟩, hray⟩, fun _ ⟨⟨u, v⟩, ⟨hu, hv, _⟩, hrfl⟩ ↦
    hrfl ▸ Matrix.dotProduct_mulVec_le_l2_opNorm_of_unit T u v hu hv⟩

/-- The set `S(D) = { D x yᵀ - x yᵀ D | ‖x‖ = ‖y‖ = 1, x ⬝ᵥ y = 0 }` of rank-two commutators. -/
def traceSet {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { R | ∃ x y : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 ∧
    R = D * Matrix.vecMulVec x y - Matrix.vecMulVec x y * D }

/-- Definitional characterization of `traceSet`. -/
theorem traceSet_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    traceSet D = { R | ∃ x y : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 ∧
      R = D * Matrix.vecMulVec x y - Matrix.vecMulVec x y * D } := by rfl

private lemma trace_mul_vecMulVec {V R : Type*} [Fintype V] [CommRing R] (M : Matrix V V R)
    (x y : V → R) : (M * Matrix.vecMulVec x y).trace = y ⬝ᵥ (M *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    mulVec]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Trace-Rayleigh identity:
`tr(diag(a) * (D x yᵀ - x yᵀ D)) = y ⬝ᵥ ((diag(a) * D - D * diag(a)) *ᵥ x)`. -/
theorem trace_diagonal_mul_commutator_vecMulVec {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (a x y : V → R) (D : Matrix V V R) :
    (Matrix.diagonal a * (D * Matrix.vecMulVec x y - Matrix.vecMulVec x y * D)).trace =
      y ⬝ᵥ ((Matrix.diagonal a * D - D * Matrix.diagonal a) *ᵥ x) := by
  rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, trace_mul_vecMulVec, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (Matrix.diagonal a * Matrix.vecMulVec x y) D, ← Matrix.mul_assoc,
    trace_mul_vecMulVec, Matrix.sub_mulVec, dotProduct_sub]

/-- Dual trace characterization of `‖[diag a, D]‖ ≤ 1` when `2 ≤ n` and `D` is symmetric. -/
theorem l2_opNorm_commutator_le_one_iff_trace_le_one {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    ‖Matrix.diagonal a * D - D * Matrix.diagonal a‖ ≤ 1 ↔
      ∀ R ∈ traceSet D, (Matrix.diagonal a * R).trace ≤ 1 := by
  refine ⟨fun hnorm R hR ↦ ?_, fun htr ↦ ?_⟩
  · obtain ⟨x, y, hx, hy, -, rfl⟩ := (traceSet_def D ▸ hR)
    rw [trace_diagonal_mul_commutator_vecMulVec]
    exact (Matrix.dotProduct_mulVec_le_l2_opNorm_of_unit _ y x hy hx).trans hnorm
  · obtain ⟨y, x, hy, hx, hyx, hray⟩ := Matrix.exists_orthonormal_dotProduct_eq_l2_opNorm_of_skew
      hn (commutator_diagonal_transpose_of_isSymm a hD)
    have hle := htr _ ⟨x, y, hx, hy, by rwa [dotProduct_comm], rfl⟩
    rwa [trace_diagonal_mul_commutator_vecMulVec, hray] at hle

/-- **Trace reformulation of the noncommutative distance**: on a connected graph on `Fin n` with
`2 ≤ n`, real symmetric `D`, and nonzero `D` edge entries, `ncDistanceReal D i j` is the maximum
of `a i - a j` subject to `tr(diag(a) * R) ≤ 1` for all `R ∈ traceSet D`. -/
theorem isGreatest_ncDistanceReal_trace {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    {D : Matrix (Fin n) (Fin n) ℝ} (hG : G.Connected) (hD_symm : D.IsSymm)
    (hD_nz : ∀ u v, G.Adj u v → D u v ≠ 0) (i j : Fin n) :
    IsGreatest { r : ℝ | ∃ a : Fin n → ℝ,
      (∀ R ∈ traceSet D, (Matrix.diagonal a * R).trace ≤ 1) ∧ r = a i - a j }
      (ncDistanceReal D i j) := by
  convert isGreatest_ncDistanceReal_commutator_le_one hG hD_nz i j using 2
  ext r; simp only [l2_opNorm_commutator_le_one_iff_trace_le_one hn _ hD_symm]

end SkewAndTraceForm

/-! ### 4. Birkhoff--James Orthogonality Characterization -/

section BirkhoffJames
/-- **Li--Schneider characterization of Birkhoff--James orthogonality**: for nonzero `A` in
`Matrix (Fin m) (Fin n) 𝕜`, `A ⊥_BJ B` iff unit vectors `x, y` satisfy `⟪x, A y⟫ = ‖A‖` and
`⟪x, B y⟫ = 0`. -/
theorem thm_birkhoff_james {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) 𝕜} (hA : A ≠ 0) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 A B ↔
      ∃ (x : EuclideanSpace 𝕜 (Fin m)) (y : EuclideanSpace 𝕜 (Fin n)),
        ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, A.toEuclideanLin y⟫_𝕜 = (‖A‖ : 𝕜) ∧
          ⟪x, B.toEuclideanLin y⟫_𝕜 = 0 :=
  Matrix.isBirkhoffOrthogonal_iff_exists_unit_inner_eq_l2_opNorm hA

/-- **Dimension-aware Li--Schneider characterization**: extends `thm_birkhoff_james` to allow
`A = 0` whenever `[NeZero m] [NeZero n]` and `A ≠ 0 ∨ 1 < m ∨ 1 < n ∨ B = 0`. -/
theorem thm_birkhoff_james_of_dims {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} [NeZero m] [NeZero n]
    {A B : Matrix (Fin m) (Fin n) 𝕜} (h : A ≠ 0 ∨ 1 < m ∨ 1 < n ∨ B = 0) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 A B ↔
      ∃ (x : EuclideanSpace 𝕜 (Fin m)) (y : EuclideanSpace 𝕜 (Fin n)),
        ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, A.toEuclideanLin y⟫_𝕜 = (‖A‖ : 𝕜) ∧
          ⟪x, B.toEuclideanLin y⟫_𝕜 = 0 :=
  Matrix.isBirkhoffOrthogonal_iff_exists_unit_inner_eq_l2_opNorm_of_dims h

/-- **Real coordinate Li--Schneider characterization**: for nonzero real matrices `A, B`,
`IsBirkhoffOrthogonal ℝ A B` iff unit vectors `x, y` satisfy `x ⬝ᵥ (A *ᵥ y) = ‖A‖` and
`x ⬝ᵥ (B *ᵥ y) = 0`. -/
theorem thm_birkhoff_james_real {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    NormedSpace.IsBirkhoffOrthogonal ℝ A B ↔
      ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
        x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ (A *ᵥ y) = ‖A‖ ∧ x ⬝ᵥ (B *ᵥ y) = 0 :=
  Matrix.isBirkhoffOrthogonal_real_iff_exists_unit_dotProduct_eq_l2_opNorm hA

/-- **Local optimality equivalence for Birkhoff--James orthogonality**: global `‖A‖ ≤ ‖A + γ • B‖`
is equivalent to local `‖A‖ ≤ ‖A + γ • B‖` on an open ball `‖γ‖ < ε`. -/
theorem eq_BJ_local {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) 𝕜) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 A B ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ γ : 𝕜, ‖γ‖ < ε → ‖A‖ ≤ ‖A + γ • B‖ :=
  NormedSpace.isBirkhoffOrthogonal_iff_eventually_norm_le

/-- **Inner-product equivalence for Birkhoff--James orthogonality**: in a real inner product
space, `∀ t : ℝ, ‖v‖ ≤ ‖v + t • u‖` holds iff `⟪v, u⟫_ℝ = 0`. -/
theorem eq_BJ_ortho {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v u : E) :
    (∀ t : ℝ, ‖v‖ ≤ ‖v + t • u‖) ↔ ⟪v, u⟫_ℝ = 0 :=
  NormedSpace.isBirkhoffOrthogonal_def.symm.trans NormedSpace.isBirkhoffOrthogonal_iff_inner_eq_zero

/-- **Sharpness counterexample at `1 × 1` when `A = 0`**: `A = 0` and `B = 1` in
`Matrix (Fin 1) (Fin 1) ℝ` are Birkhoff--James orthogonal with no unit vectors witnessing
`xᵀ B y = 0`. -/
theorem erratum_T_BJ_fin_one :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℝ,
      NormedSpace.IsBirkhoffOrthogonal ℝ A B ∧
        (¬ ∃ (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)),
          ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, B.toEuclideanLin y⟫_ℝ = 0) ∧
        (¬ ∃ (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)),
          ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, A.toEuclideanLin y⟫_ℝ = (‖A‖ : ℝ) ∧
            ⟪x, B.toEuclideanLin y⟫_ℝ = 0) :=
  Matrix.exists_isBirkhoffOrthogonal_not_exists_unit_inner_fin_one

/-- **Dimension obstruction at `n = 1` for orthonormal Rayleigh witness**: no orthonormal pair
exists in `Fin 1 → ℝ`. -/
theorem erratum_skew_fin_one :
    ¬ ∃ x y : Fin 1 → ℝ, x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 :=
  Matrix.not_exists_orthonormal_pair_fin_one

/-- **Counterexample to Proposition `\ref{skew}` Rayleigh attainment at `n = 1`**: for `T = 0` in
`Matrix (Fin 1) (Fin 1) ℝ`, `Tᵀ = -T`, yet `‖T‖` is not achieved over orthonormal pairs. -/
theorem erratum_skew_rayleigh_fin_one :
    ∃ T : Matrix (Fin 1) (Fin 1) ℝ, Tᵀ = -T ∧
      ¬ IsGreatest ((fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 ⬝ᵥ (T *ᵥ p.2)) ''
        { p | p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 ∧ p.1 ⬝ᵥ p.2 = 0 }) ‖T‖ := by
  refine ⟨0, by simp, fun h ↦ erratum_skew_fin_one ?_⟩
  obtain ⟨⟨x, y⟩, hxy, _⟩ := h.1
  exact ⟨x, y, hxy⟩

end BirkhoffJames

end Papers.arxiv_2409_04146
