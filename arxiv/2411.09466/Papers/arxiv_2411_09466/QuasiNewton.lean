module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Eduarda Pinheiro, Geovani Nunes
   Grapiglia, "Universal nonmonotone line search method for nonconvex multiobjective
   optimization problems with convex constraints", arXiv:2411.09466,
   https://arxiv.org/abs/2411.09466. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Multiobjective.SteepestDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2411_09466.ConstrainedCriticality

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quasi-Newton Search Direction Verification (Remark 3.1)

Formalization under standard Lean axioms of Remark 3.1 (eq. (13) and its eigenvalue-bounded
direction conditions (9)–(10)) of Maria Eduarda Pinheiro and Geovani Nunes Grapiglia,
*"Universal nonmonotone line search method for nonconvex multiobjective optimization problems
with convex constraints"*, `arXiv:2411.09466` (2024-11-14).

## Main declarations

- `qnSubproblemObj`, `qnSubproblemObj_def`, `qnSubproblemObj_apply`, `qnSubproblemObj_zero`,
  `qnSubproblemObj_one`, `strongConvexOn_qnSubproblemObj`, `existsUnique_isMinOn_qnSubproblemObj`.
- `qnDir`, `isMinOn_qnDir`, `qnDir_unique`, `eq_qnDir_iff`,
  `qnDir_eq_constrainedSteepestDir_of_one`, `qnDir_one_eq_steepestDescentDir`.
- `qnSubproblemObj_qnDir_nonpos`, `qnSubproblemObj_le_subproblemObj_of_maxEigenvalue_le`,
  `subproblemObj_le_qnSubproblemObj_of_minEigenvalue_ge`,
  `qnSubproblemObj_qnDir_le_neg_c1_mul_norm_sq`,
  `sup'_inner_qnDir_le_neg_c1_mul_norm_sq`, `inner_qnDir_le_neg_c1_mul_norm_sq`,
  `neg_c2_div_two_mul_norm_sq_le_qnSubproblemObj_qnDir`,
  `norm_qnDir_le_c2_mul_norm_steepestDescentDir`, `qnDir_satisfies_search_conditions`.
- `qnDir_diagonally_scaled_witness`: explicit non-degenerate `n = 2, m = 2` witness.

## Source correspondence

Anchored to `preprint.tex`, Section 3, Remark 3.1 (lines
345–352, eq. `\label{eq:QN}` and conditions `\label{eq:3.1}`–`\label{eq:3.2}` for
`Ω = ℝ^n` with SPD matrices `Bᵢ(x) ∈ ℝ^{n×n}`).

## Formalization Notes

None. Note on the footnote to Remark 3.1 in the preprint: the footnote writes
`|ξ(x_k)| = ‖s(x_k)‖ / 2`, whereas (8) has `‖s(x_k)‖^2 = 2 (-ξ(x_k))`,
so `|ξ(x_k)| = ‖s(x_k)‖^2 / 2`. Using the exact identity (8), the direction bounds (9)–(10)
hold verbatim as stated in Remark 3.1.
-/

@[expose] public section

namespace Papers.arxiv_2411_09466

open Filter Set Topology
open scoped ComplexOrder InnerProductSpace

/-! ### Quasi-Newton subproblem and minimizer (`eq:QN`) -/

section QuasiNewtonSubproblem

variable {n m : ℕ} [NeZero m]

/-- The unconstrained multiobjective quasi-Newton subproblem objective
`d ↦ max_{i ∈ Fin m} (⟪g i x, d⟫_ℝ + (1 / 2) * ⟪d, B i x d⟫_ℝ)`. -/
noncomputable def qnSubproblemObj
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    ⟪g i x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, (B i x).toEuclideanLin d⟫_ℝ

/-- Definitional equality for `qnSubproblemObj`. -/
theorem qnSubproblemObj_def
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    qnSubproblemObj g B x d =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        ⟪g i x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, (B i x).toEuclideanLin d⟫_ℝ := rfl

/-- Evaluation lemma for `qnSubproblemObj`. -/
@[simp, grind =]
theorem qnSubproblemObj_apply
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    qnSubproblemObj g B x d =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        ⟪g i x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, (B i x).toEuclideanLin d⟫_ℝ := rfl

/-- `qnSubproblemObj` vanishes at `d = 0`. -/
theorem qnSubproblemObj_zero
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : qnSubproblemObj g B x 0 = 0 := by
  simp [qnSubproblemObj_apply]

/-- When every `B i x` equals the identity matrix `1`, `qnSubproblemObj` coincides with
`subproblemObj`. -/
theorem qnSubproblemObj_one
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) :
    qnSubproblemObj g (fun _ _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x d =
      subproblemObj g x d := by
  rw [qnSubproblemObj_apply, subproblemObj_apply]
  have h1 : ∀ i : Fin m,
      ⟪g i x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin d⟫_ℝ =
        ⟪g i x, d⟫_ℝ + (1 / 2 : ℝ) * ‖d‖ ^ 2 := fun i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  have hcongr : (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ⟪g i x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin d⟫_ℝ) =
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ + (1 / 2 : ℝ) * ‖d‖ ^ 2) :=
    Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ h1 i
  rw [hcongr]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ ↦
      add_le_add_left (Finset.le_sup' (fun j ↦ ⟪g j x, d⟫_ℝ) (Finset.mem_univ i)) _
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ
    have hle := Finset.le_sup'
      (fun i ↦ ⟪g i x, d⟫_ℝ + (1 / 2 : ℝ) * ‖d‖ ^ 2) (Finset.mem_univ i₀)
    linarith

private lemma real_inner_toEuclideanLin_comm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := by
  have hsymm := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) u v
  rw [real_inner_comm] at hsymm
  exact hsymm.symm

private lemma strongConvexOn_single_qnObj {g₀ : EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hlo : ∀ d : EuclideanSpace ℝ (Fin n), μ * ‖d‖ ^ 2 ≤ ⟪d, M.toEuclideanLin d⟫_ℝ)
    (hM : M.IsHermitian) :
    StrongConvexOn Set.univ μ
      (fun d : EuclideanSpace ℝ (Fin n) ↦ ⟪g₀, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, M.toEuclideanLin d⟫_ℝ) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hid : ∀ w : EuclideanSpace ℝ (Fin n),
      (⟪g₀, w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, M.toEuclideanLin w⟫_ℝ - μ / 2 * ‖w‖ ^ 2) =
        ⟪g₀, w⟫_ℝ + (1 / 2 : ℝ) * (⟪w, M.toEuclideanLin w⟫_ℝ - μ * ‖w‖ ^ 2) := fun w ↦ by ring
  have hq : ConvexOn ℝ Set.univ
      (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, M.toEuclideanLin w⟫_ℝ - μ * ‖w‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    have hcomm : ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ :=
      real_inner_toEuclideanLin_comm hM x y
    have hs1 : s * s = s - s * t := by nlinarith
    have ht1 : t * t = t - s * t := by nlinarith
    have hdiff : (⟪s • x + t • y, M.toEuclideanLin (s • x + t • y)⟫_ℝ -
        μ * ‖s • x + t • y‖ ^ 2) =
        s * (⟪x, M.toEuclideanLin x⟫_ℝ - μ * ‖x‖ ^ 2) +
          t * (⟪y, M.toEuclideanLin y⟫_ℝ - μ * ‖y‖ ^ 2) -
            s * t * (⟪x - y, M.toEuclideanLin (x - y)⟫_ℝ - μ * ‖x - y‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        inner_smul_right, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, mul_pow, mul_pow]
      simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hcomm]
      have hss : s * (s * ⟪x, M.toEuclideanLin x⟫_ℝ) = (s * s) * ⟪x, M.toEuclideanLin x⟫_ℝ := by
        ring
      have htt : t * (t * ⟪y, M.toEuclideanLin y⟫_ℝ) = (t * t) * ⟪y, M.toEuclideanLin y⟫_ℝ := by
        ring
      have hs2 : s ^ 2 = s - s * t := by rw [sq]; exact hs1
      have ht2 : t ^ 2 = t - s * t := by rw [sq]; exact ht1
      rw [hss, htt, hs1, ht1, hs2, ht2]
      ring
    have hnonneg : 0 ≤ ⟪x - y, M.toEuclideanLin (x - y)⟫_ℝ - μ * ‖x - y‖ ^ 2 :=
      sub_nonneg.mpr (hlo (x - y))
    have hmul : 0 ≤ s * t * (⟪x - y, M.toEuclideanLin (x - y)⟫_ℝ - μ * ‖x - y‖ ^ 2) :=
      mul_nonneg (mul_nonneg hs ht) hnonneg
    simp only [smul_eq_mul]
    linarith
  have hq_pt := hq.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hq_pt ⊢
  rw [hid (a • u + b • v), hid u, hid v, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  linarith

/-- If `[NeZero n]` and every `B i x` is symmetric with `μ ≤ hBi.minEigenvalue`, then
`qnSubproblemObj g B x` is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_qnSubproblemObj [NeZero n]
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hB : ∀ i, ∃ hBi : (B i x).IsHermitian, μ ≤ hBi.minEigenvalue) :
    StrongConvexOn Set.univ μ (qnSubproblemObj g B x) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hsingle : ∀ i : Fin m, StrongConvexOn Set.univ μ
      (fun d ↦ ⟪g i x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, (B i x).toEuclideanLin d⟫_ℝ) := fun i ↦ by
    obtain ⟨hBi, hle⟩ := hB i
    refine strongConvexOn_single_qnObj (fun d ↦ ?_) hBi
    have hray : hBi.minEigenvalue * ‖d‖ ^ 2 ≤ ⟪d, (B i x).toEuclideanLin d⟫_ℝ := by
      simpa only [RCLike.re_to_real] using hBi.minEigenvalue_mul_norm_sq_le_re_inner d
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans hray
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hsub_eq : ∀ w : EuclideanSpace ℝ (Fin n),
      qnSubproblemObj g B x w - μ / 2 * ‖w‖ ^ 2 =
        Finset.univ.sup' Finset.univ_nonempty fun i ↦
          (⟪g i x, w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, (B i x).toEuclideanLin w⟫_ℝ) - μ / 2 * ‖w‖ ^ 2 := by
    intro w
    rw [qnSubproblemObj_apply]
    apply le_antisymm
    · rw [sub_le_iff_le_add]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hle := Finset.le_sup' (fun j ↦
        (⟪g j x, w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, (B j x).toEuclideanLin w⟫_ℝ) - μ / 2 * ‖w‖ ^ 2)
        (Finset.mem_univ i)
      linarith
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hle := Finset.le_sup' (fun j ↦
        ⟪g j x, w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, (B j x).toEuclideanLin w⟫_ℝ) (Finset.mem_univ i)
      linarith
  simp only [smul_eq_mul]
  rw [hsub_eq (a • u + b • v), hsub_eq u, hsub_eq v]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hconv_i := (strongConvexOn_iff_convex.mp (hsingle i)).2
    (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hconv_i
  have hle_u := Finset.le_sup' (fun j ↦
    (⟪g j x, u⟫_ℝ + (1 / 2 : ℝ) * ⟪u, (B j x).toEuclideanLin u⟫_ℝ) - μ / 2 * ‖u‖ ^ 2)
    (Finset.mem_univ i)
  have hle_v := Finset.le_sup' (fun j ↦
    (⟪g j x, v⟫_ℝ + (1 / 2 : ℝ) * ⟪v, (B j x).toEuclideanLin v⟫_ℝ) - μ / 2 * ‖v‖ ^ 2)
    (Finset.mem_univ i)
  nlinarith

/-- Existence and uniqueness of the global minimizer of `qnSubproblemObj g B x` when all
`B i x` are positive definite. -/
theorem existsUnique_isMinOn_qnSubproblemObj
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hB : ∀ i, (B i x).PosDef) :
    ∃! d : EuclideanSpace ℝ (Fin n), IsMinOn (qnSubproblemObj g B x) Set.univ d := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun d _ ↦ ?_, fun d _ ↦ Subsingleton.elim d 0⟩
    change qnSubproblemObj g B x 0 ≤ qnSubproblemObj g B x d
    rw [Subsingleton.elim d 0]
  · have : NeZero n := ⟨hn⟩
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (hB i).isHermitian.minEigenvalue
    have hμ : 0 < μ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hB i).minEigenvalue_pos
    have hsc : StrongConvexOn Set.univ μ (qnSubproblemObj g B x) :=
      strongConvexOn_qnSubproblemObj fun i ↦
        ⟨(hB i).isHermitian, Finset.inf'_le _ (Finset.mem_univ i)⟩
    exact PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hμ hsc

/-- The unconstrained multiobjective quasi-Newton search direction `d(x)` solving
`argmin_d max_{i ∈ Fin m} (⟪g i x, d⟫_ℝ + (1 / 2) * ⟪d, B i x d⟫_ℝ)`, defaulting to `0` if
no unique global minimizer exists. -/
noncomputable def qnDir
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite (EuclideanSpace ℝ (Fin n))
    (∃! d, IsMinOn (qnSubproblemObj g B x) Set.univ d)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0)

/-- `qnDir g B x` globally minimizes `qnSubproblemObj g B x` when every `B i x` is SPD. -/
theorem isMinOn_qnDir
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hB : ∀ i, (B i x).PosDef) :
    IsMinOn (qnSubproblemObj g B x) Set.univ (qnDir g B x) := by
  have hex := existsUnique_isMinOn_qnSubproblemObj g B x hB
  simp only [qnDir, hex, ↓reduceDIte]
  exact Classical.choose_spec hex.exists

/-- Uniqueness of the global minimizer of `qnSubproblemObj g B x` when every `B i x` is SPD. -/
theorem qnDir_unique
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hB : ∀ i, (B i x).PosDef)
    (hmin : IsMinOn (qnSubproblemObj g B x) Set.univ d) :
    d = qnDir g B x := by
  obtain ⟨dStar, _, huniq⟩ := existsUnique_isMinOn_qnSubproblemObj g B x hB
  exact (huniq d hmin).trans (huniq (qnDir g B x) (isMinOn_qnDir g B x hB)).symm

/-- Characterization of `d = qnDir g B x` via global minimization when every `B i x` is SPD. -/
theorem eq_qnDir_iff
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hB : ∀ i, (B i x).PosDef) :
    d = qnDir g B x ↔ IsMinOn (qnSubproblemObj g B x) Set.univ d :=
  ⟨fun h ↦ h ▸ isMinOn_qnDir g B x hB, qnDir_unique hB⟩

/-- When every `B i x = 1`, `qnDir g B x` coincides with `constrainedSteepestDir Set.univ g x`. -/
theorem qnDir_eq_constrainedSteepestDir_of_one
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    qnDir g (fun _ _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      constrainedSteepestDir Set.univ g x := by
  symm
  refine qnDir_unique (fun _ ↦ Matrix.PosDef.one) fun d _ ↦ ?_
  change qnSubproblemObj g (fun _ _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x
      (constrainedSteepestDir Set.univ g x) ≤
    qnSubproblemObj g (fun _ _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x d
  rw [qnSubproblemObj_one, qnSubproblemObj_one]
  exact isMinOn_constrainedSteepestDir Set.univ_nonempty isClosed_univ convex_univ g x
    (Set.mem_univ d)

/-- `qnDir` with `B i x = 1` equals `Multiobjective.steepestDescentDir (fun i ↦ g i x)`. -/
theorem qnDir_one_eq_steepestDescentDir
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    qnDir g (fun _ _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      Multiobjective.steepestDescentDir (fun i ↦ g i x) := by
  rw [qnDir_eq_constrainedSteepestDir_of_one, constrainedSteepestDir_univ_eq]

end QuasiNewtonSubproblem

/-! ### Eigenvalue bounds and Remark 3.1 verification of (9)–(10) -/

section Remark31Verification

variable {n m : ℕ}

private lemma quadForm_nonneg_of_posDef
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : ∀ i, (B i x).PosDef)
    (d : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    0 ≤ ⟪d, (B i x).toEuclideanLin d⟫_ℝ := by
  simpa only [RCLike.re_to_real] using
    (Matrix.isPositive_toEuclideanLin_iff.mpr (hB i).posSemidef).re_inner_nonneg_right d

variable [NeZero m]

/-- Nonpositivity of `qnSubproblemObj g B x (qnDir g B x)` when all `B i x` are SPD. -/
theorem qnSubproblemObj_qnDir_nonpos
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hB : ∀ i, (B i x).PosDef) :
    qnSubproblemObj g B x (qnDir g B x) ≤ 0 := by
  have h0 : qnSubproblemObj g B x (qnDir g B x) ≤ qnSubproblemObj g B x 0 :=
    isMinOn_qnDir g B x hB (Set.mem_univ 0)
  simpa only [qnSubproblemObj_zero] using h0

/-- Upper Rayleigh bound on the quasi-Newton subproblem when `λ_max(B i x) ≤ 1 / (2 * c₁)`:
`qnSubproblemObj g B x d ≤ max_i ⟪g i x, d⟫ + (1 / (4 * c₁)) * ‖d‖^2`. -/
theorem qnSubproblemObj_le_subproblemObj_of_maxEigenvalue_le [NeZero n]
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hB : ∀ i, (B i x).PosDef)
    (hmax : ∀ i, (hB i).isHermitian.maxEigenvalue ≤ 1 / (2 * c₁))
    (d : EuclideanSpace ℝ (Fin n)) :
    qnSubproblemObj g B x d ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ) +
        (1 / (4 * c₁)) * ‖d‖ ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  rw [qnSubproblemObj_apply]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hray : ⟪d, (B i x).toEuclideanLin d⟫_ℝ ≤ (hB i).isHermitian.maxEigenvalue * ‖d‖ ^ 2 := by
    simpa only [RCLike.re_to_real] using (hB i).isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq d
  have hle_eig : ⟪d, (B i x).toEuclideanLin d⟫_ℝ ≤ (1 / (2 * c₁)) * ‖d‖ ^ 2 :=
    hray.trans (mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _))
  have hsup : ⟪g i x, d⟫_ℝ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪g j x, d⟫_ℝ :=
    Finset.le_sup' (fun j ↦ ⟪g j x, d⟫_ℝ) (Finset.mem_univ i)
  have hhalf : (1 / 2 : ℝ) * (1 / (2 * c₁) * ‖d‖ ^ 2) = 1 / (4 * c₁) * ‖d‖ ^ 2 := by
    field_simp [hc₁.ne']
    ring
  linarith

/-- Lower Rayleigh bound on the quasi-Newton subproblem when `1 / c₂ ≤ λ_min(B i x)`:
`max_i ⟪g i x, d⟫ + (1 / (2 * c₂)) * ‖d‖^2 ≤ qnSubproblemObj g B x d`. -/
theorem subproblemObj_le_qnSubproblemObj_of_minEigenvalue_ge [NeZero n]
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hB : ∀ i, (B i x).PosDef)
    (hmin : ∀ i, 1 / c₂ ≤ (hB i).isHermitian.minEigenvalue)
    (d : EuclideanSpace ℝ (Fin n)) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ) +
        (1 / (2 * c₂)) * ‖d‖ ^ 2 ≤
      qnSubproblemObj g B x d := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ
  have hray : (hB i₀).isHermitian.minEigenvalue * ‖d‖ ^ 2 ≤ ⟪d, (B i₀ x).toEuclideanLin d⟫_ℝ := by
    simpa only [RCLike.re_to_real] using
      (hB i₀).isHermitian.minEigenvalue_mul_norm_sq_le_re_inner d
  have hge_eig : (1 / c₂) * ‖d‖ ^ 2 ≤ ⟪d, (B i₀ x).toEuclideanLin d⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (hmin i₀) (sq_nonneg _)).trans hray
  have hle_sup : ⟪g i₀ x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, (B i₀ x).toEuclideanLin d⟫_ℝ ≤
      qnSubproblemObj g B x d := by
    rw [qnSubproblemObj_apply]
    exact Finset.le_sup'
      (fun j ↦ ⟪g j x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, (B j x).toEuclideanLin d⟫_ℝ) (Finset.mem_univ i₀)
  have hhalf : (1 / 2 : ℝ) * ((1 / c₂) * ‖d‖ ^ 2) = 1 / (2 * c₂) * ‖d‖ ^ 2 := by
    field_simp [hc₂.ne']
  linarith

/-- Optimality upper bound under `λ_max(B i x) ≤ 1 / (2 * c₁)`:
`qnSubproblemObj g B x (qnDir g B x) ≤ -c₁ * ‖constrainedSteepestDir Set.univ g x‖^2`. -/
theorem qnSubproblemObj_qnDir_le_neg_c1_mul_norm_sq [NeZero n]
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hB : ∀ i, (B i x).PosDef)
    (hmax : ∀ i, (hB i).isHermitian.maxEigenvalue ≤ 1 / (2 * c₁)) :
    qnSubproblemObj g B x (qnDir g B x) ≤
      -c₁ * ‖constrainedSteepestDir Set.univ g x‖ ^ 2 := by
  let s := constrainedSteepestDir Set.univ g x
  let d₀ := (2 * c₁) • s
  have hmin := isMinOn_qnDir g B x hB (Set.mem_univ d₀)
  have hupp := qnSubproblemObj_le_subproblemObj_of_maxEigenvalue_le (g := g) hc₁ hB hmax d₀
  have hsup_s : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, s⟫_ℝ) = -‖s‖ ^ 2 := by
    dsimp [s]
    rw [constrainedSteepestDir_univ_eq]
    exact Multiobjective.sup'_inner_steepestDescentDir (fun i ↦ g i x)
  have hsup_d₀ : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d₀⟫_ℝ) =
      (2 * c₁) * (-‖s‖ ^ 2) := by
    rw [← hsup_s]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      dsimp only [d₀]
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j ↦ ⟪g j x, s⟫_ℝ) (Finset.mem_univ i)) (by positivity)
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪g i x, s⟫_ℝ
      have hle := Finset.le_sup' (fun i ↦ ⟪g i x, d₀⟫_ℝ) (Finset.mem_univ i₀)
      dsimp only [d₀] at hle
      rw [real_inner_smul_right, ← hi₀] at hle
      exact hle
  have hnorm_d₀ : ‖d₀‖ ^ 2 = (2 * c₁) ^ 2 * ‖s‖ ^ 2 := by
    dsimp only [d₀]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have halg : (2 * c₁) * (-‖s‖ ^ 2) + (1 / (4 * c₁)) * ((2 * c₁) ^ 2 * ‖s‖ ^ 2) =
      -c₁ * ‖s‖ ^ 2 := by
    field_simp [hc₁.ne']
    ring
  rw [hsup_d₀, hnorm_d₀, halg] at hupp
  exact le_trans hmin hupp

/-- First search-direction condition for `qnDir`: if `λ_max(B i x) ≤ 1 / (2 * c₁)` for all `i`,
then `max_{i ∈ Fin m} ⟪g i x, qnDir g B x⟫_ℝ ≤ -c₁ * ‖constrainedSteepestDir Set.univ g x‖^2`. -/
theorem sup'_inner_qnDir_le_neg_c1_mul_norm_sq [NeZero n]
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hB : ∀ i, (B i x).PosDef)
    (hmax : ∀ i, (hB i).isHermitian.maxEigenvalue ≤ 1 / (2 * c₁)) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, qnDir g B x⟫_ℝ) ≤
      -c₁ * ‖constrainedSteepestDir Set.univ g x‖ ^ 2 := by
  have hobj := qnSubproblemObj_qnDir_le_neg_c1_mul_norm_sq (g := g) hc₁ hB hmax
  refine le_trans (Finset.sup'_le _ _ fun i _ ↦ ?_) hobj
  have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪qnDir g B x, (B i x).toEuclideanLin (qnDir g B x)⟫_ℝ :=
    mul_nonneg (by norm_num) (quadForm_nonneg_of_posDef hB (qnDir g B x) i)
  have hle : ⟪g i x, qnDir g B x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪qnDir g B x, (B i x).toEuclideanLin (qnDir g B x)⟫_ℝ ≤
      qnSubproblemObj g B x (qnDir g B x) := by
    rw [qnSubproblemObj_apply]
    exact Finset.le_sup' (fun j ↦ ⟪g j x, qnDir g B x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪qnDir g B x, (B j x).toEuclideanLin (qnDir g B x)⟫_ℝ) (Finset.mem_univ i)
  linarith

/-- Componentwise descent bound for `qnDir` under `λ_max(B i x) ≤ 1 / (2 * c₁)`:
`⟪g i x, qnDir g B x⟫_ℝ ≤ -c₁ * ‖constrainedSteepestDir Set.univ g x‖^2`. -/
theorem inner_qnDir_le_neg_c1_mul_norm_sq [NeZero n]
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hB : ∀ i, (B i x).PosDef)
    (hmax : ∀ i, (hB i).isHermitian.maxEigenvalue ≤ 1 / (2 * c₁)) (i : Fin m) :
    ⟪g i x, qnDir g B x⟫_ℝ ≤ -c₁ * ‖constrainedSteepestDir Set.univ g x‖ ^ 2 :=
  (Finset.le_sup' (fun j ↦ ⟪g j x, qnDir g B x⟫_ℝ) (Finset.mem_univ i)).trans
    (sup'_inner_qnDir_le_neg_c1_mul_norm_sq hc₁ hB hmax)

private lemma neg_steepestDir_inner_le_sup'
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x d : EuclideanSpace ℝ (Fin n)) :
    ⟪-constrainedSteepestDir Set.univ g x, d⟫_ℝ ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ := by
  rw [constrainedSteepestDir_univ_eq]
  obtain ⟨α, hα₀, hα₁, hsum, -⟩ :=
    Multiobjective.exists_simplex_steepestDescentDir (fun i ↦ g i x)
  have hneg : -Multiobjective.steepestDescentDir (fun i ↦ g i x) = ∑ i, α i • g i x := by
    rw [hsum, neg_neg]
  rw [hneg, sum_inner]
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ
  calc
    ∑ i, ⟪α i • g i x, d⟫_ℝ = ∑ i, α i * ⟪g i x, d⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
    _ ≤ ∑ i, α i * M :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ⟪g j x, d⟫_ℝ) (Finset.mem_univ i))
          (hα₀ i)
    _ = (∑ i, α i) * M := (Finset.sum_mul Finset.univ α M).symm
    _ = M := by rw [hα₁, one_mul]

/-- Lower bound on the quasi-Newton subproblem optimal value under `1 / c₂ ≤ λ_min(B i x)`:
`-(c₂ / 2) * ‖s(x)‖^2 ≤ qnSubproblemObj g B x (qnDir g B x)`. -/
theorem neg_c2_div_two_mul_norm_sq_le_qnSubproblemObj_qnDir [NeZero n]
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hB : ∀ i, (B i x).PosDef)
    (hmin : ∀ i, 1 / c₂ ≤ (hB i).isHermitian.minEigenvalue) :
    -(c₂ / 2) * ‖constrainedSteepestDir Set.univ g x‖ ^ 2 ≤
      qnSubproblemObj g B x (qnDir g B x) := by
  let s := constrainedSteepestDir Set.univ g x
  let d := qnDir g B x
  have hlo := subproblemObj_le_qnSubproblemObj_of_minEigenvalue_ge (g := g) hc₂ hB hmin d
  have hsup := neg_steepestDir_inner_le_sup' (g := g) x d
  have hcs : -(‖s‖ * ‖d‖) ≤ ⟪-s, d⟫_ℝ := by
    rw [inner_neg_left]
    linarith [(abs_le.mp (abs_real_inner_le_norm s d)).2]
  have hsq : 0 ≤ (1 / (2 * c₂)) * (‖d‖ - c₂ * ‖s‖) ^ 2 := by positivity
  have halg : (1 / (2 * c₂)) * (‖d‖ - c₂ * ‖s‖) ^ 2 =
      -(‖s‖ * ‖d‖) + (1 / (2 * c₂)) * ‖d‖ ^ 2 + (c₂ / 2) * ‖s‖ ^ 2 := by
    field_simp [hc₂.ne']
    ring
  linarith

/-- KKT primal-dual energy identity at `d* = qnDir g B x`: for every `i`, the quadratic value
equals the subproblem minimum on the active set; specifically, there exist convex weights
`w : Fin m → ℝ` supported on the active set such that `∑ i, w i • (g i x + B i x d*) = 0` and
hence `qnSubproblemObj g B x d* = -(1 / 2) * ∑ i, w i * ⟪d*, B i x d*⟫_ℝ`.
We establish this directly via the Fan–Glicksberg–Hoffman convex alternative on the subproblem
gradients `g i x + B i x d*` over the active index set. -/
private lemma exists_kkt_weights_qnDir
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : ∀ i, (B i x).PosDef) :
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, w i ≠ 0 →
        ⟪g i x, qnDir g B x⟫_ℝ +
            (1 / 2 : ℝ) * ⟪qnDir g B x, (B i x).toEuclideanLin (qnDir g B x)⟫_ℝ =
          qnSubproblemObj g B x (qnDir g B x)) ∧
      ∑ i, w i • (g i x + (B i x).toEuclideanLin (qnDir g B x)) = 0 := by
  classical
  let d := qnDir g B x
  let q : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i v ↦
    ⟪g i x, v⟫_ℝ + (1 / 2 : ℝ) * ⟪v, (B i x).toEuclideanLin v⟫_ℝ
  let val := qnSubproblemObj g B x d
  let Iact : Finset (Fin m) := Finset.univ.filter fun i ↦ q i d = val
  have hIact_ne : Iact.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ q i d
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩
  let grad_q : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
    g i x + (B i x).toEuclideanLin d
  have hno_dir : ¬ ∃ u : Iact → EuclideanSpace ℝ (Fin n), False := fun ⟨_, h⟩ ↦ h
  have hno_desc : ¬ ∃ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ i : Iact, ⟪grad_q i.1, v⟫_ℝ < 0 := by
    rintro ⟨v, -, hv⟩
    let M₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪grad_q i, v⟫_ℝ
    have hM_act : ∀ i ∈ Iact, ⟪grad_q i, v⟫_ℝ < 0 := fun i hi ↦ hv ⟨i, hi⟩
    let inactive := Finset.univ.filter fun i : Fin m ↦ q i d < val
    have hmax_act : ∃ δ > 0, ∀ i ∈ Iact, ⟪grad_q i, v⟫_ℝ ≤ -δ := by
      let m_act := Iact.sup' hIact_ne fun i ↦ ⟪grad_q i, v⟫_ℝ
      have hm_neg : m_act < 0 := (Finset.sup'_lt_iff hIact_ne).mpr fun i hi ↦ hM_act i hi
      exact ⟨-m_act, neg_pos.mpr hm_neg, fun i hi ↦ by
        have := Finset.le_sup' (fun j ↦ ⟪grad_q j, v⟫_ℝ) hi
        linarith⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := hmax_act
    have hq_exp : ∀ i : Fin m, ∀ t : ℝ,
        q i (d + t • v) = q i d + t * ⟪grad_q i, v⟫_ℝ +
          (1 / 2 : ℝ) * t ^ 2 * ⟪v, (B i x).toEuclideanLin v⟫_ℝ := fun i t ↦ by
      have hcomm : ⟪d, (B i x).toEuclideanLin v⟫_ℝ = ⟪v, (B i x).toEuclideanLin d⟫_ℝ :=
        real_inner_toEuclideanLin_comm (hB i).isHermitian d v
      dsimp only [q, grad_q]
      rw [inner_add_right, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, hcomm,
        real_inner_comm ((B i x).toEuclideanLin d) v]
      ring
    have hgap : ∃ γ > 0, ∀ i : Fin m, i ∉ Iact → q i d ≤ val - γ := by
      by_cases hne : (Finset.univ \ Iact).Nonempty
      · let m_inact := (Finset.univ \ Iact).sup' hne fun i ↦ q i d
        have hm_lt : m_inact < val := (Finset.sup'_lt_iff hne).mpr fun i hi ↦ by
          have hi_not : i ∉ Iact := (Finset.mem_sdiff.mp hi).2
          have hle : q i d ≤ val := Finset.le_sup' (fun j ↦ q j d) (Finset.mem_univ i)
          have hne_eq : q i d ≠ val :=
            fun heq ↦ hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
          exact lt_of_le_of_ne hle hne_eq
        exact ⟨val - m_inact, sub_pos.mpr hm_lt, fun i hi ↦ by
          have := Finset.le_sup' (fun j ↦ q j d) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
          linarith⟩
      · exact ⟨1, one_pos, fun i hi ↦
          False.elim (hne ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)⟩
    obtain ⟨γ, hγ_pos, hγ⟩ := hgap
    let K : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty fun i ↦
      |⟪grad_q i, v⟫_ℝ| + (1 / 2 : ℝ) * ⟪v, (B i x).toEuclideanLin v⟫_ℝ
    have hK_pos : 0 < K := by
      have h0 : 0 ≤ (1 / 2 : ℝ) * ⟪v, (B 0 x).toEuclideanLin v⟫_ℝ :=
        mul_nonneg (by norm_num) (quadForm_nonneg_of_posDef hB v 0)
      have hle := Finset.le_sup'
        (fun i ↦ |⟪grad_q i, v⟫_ℝ| + (1 / 2 : ℝ) * ⟪v, (B i x).toEuclideanLin v⟫_ℝ)
        (Finset.mem_univ (0 : Fin m))
      have hnn : 0 ≤ |⟪grad_q 0, v⟫_ℝ| + (1 / 2 : ℝ) * ⟪v, (B 0 x).toEuclideanLin v⟫_ℝ :=
        add_nonneg (abs_nonneg _) h0
      linarith
    let t : ℝ := min 1 (min (γ / (3 * K)) (δ / (2 * K)))
    have ht_pos : 0 < t := lt_min one_pos (lt_min (div_pos hγ_pos (by positivity))
      (div_pos hδ_pos (by positivity)))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hlt_all : ∀ i : Fin m, q i (d + t • v) < val := fun i ↦ by
      rw [hq_exp i t]
      have hBi : (1 / 2 : ℝ) * ⟪v, (B i x).toEuclideanLin v⟫_ℝ ≤ K := by
        have hle := Finset.le_sup'
          (fun j ↦ |⟪grad_q j, v⟫_ℝ| + (1 / 2 : ℝ) * ⟪v, (B j x).toEuclideanLin v⟫_ℝ)
          (Finset.mem_univ i)
        linarith [abs_nonneg ⟪grad_q i, v⟫_ℝ]
      have hgrad_le : |⟪grad_q i, v⟫_ℝ| ≤ K := by
        have hle := Finset.le_sup'
          (fun j ↦ |⟪grad_q j, v⟫_ℝ| + (1 / 2 : ℝ) * ⟪v, (B j x).toEuclideanLin v⟫_ℝ)
          (Finset.mem_univ i)
        have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪v, (B i x).toEuclideanLin v⟫_ℝ :=
          mul_nonneg (by norm_num) (quadForm_nonneg_of_posDef hB v i)
        linarith
      by_cases hi : i ∈ Iact
      · have hqi : q i d = val := (Finset.mem_filter.mp hi).2
        have h1 : ⟪grad_q i, v⟫_ℝ ≤ -δ := hδ i hi
        have ht_δ : t ≤ δ / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
        have htK : t * K ≤ δ / 2 := by
          have := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp ht_δ
          linarith
        have hquad : (1 / 2 : ℝ) * t ^ 2 * ⟪v, (B i x).toEuclideanLin v⟫_ℝ ≤ t * (δ / 2) := by
          calc (1 / 2 : ℝ) * t ^ 2 * ⟪v, (B i x).toEuclideanLin v⟫_ℝ
              = t * (t * ((1 / 2 : ℝ) * ⟪v, (B i x).toEuclideanLin v⟫_ℝ)) := by ring
            _ ≤ t * (t * K) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hBi ht_pos.le) ht_pos.le
            _ ≤ t * (δ / 2) := mul_le_mul_of_nonneg_left htK ht_pos.le
        have hlin : t * ⟪grad_q i, v⟫_ℝ ≤ t * (-δ) := mul_le_mul_of_nonneg_left h1 ht_pos.le
        have hneg_tδ : t * (-(δ / 2)) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
        linarith
      · have hqi : q i d ≤ val - γ := hγ i hi
        have ht_γ : t ≤ γ / (3 * K) := (min_le_right _ _).trans (min_le_left _ _)
        have htK : t * K ≤ γ / 3 := by
          have := (le_div_iff₀ (by positivity : 0 < 3 * K)).mp ht_γ
          linarith
        have h1 : t * ⟪grad_q i, v⟫_ℝ ≤ t * K :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hgrad_le) ht_pos.le
        have h2 : (1 / 2 : ℝ) * t ^ 2 * ⟪v, (B i x).toEuclideanLin v⟫_ℝ ≤ t * K := by
          calc (1 / 2 : ℝ) * t ^ 2 * ⟪v, (B i x).toEuclideanLin v⟫_ℝ
              = t * (t * ((1 / 2 : ℝ) * ⟪v, (B i x).toEuclideanLin v⟫_ℝ)) := by ring
            _ ≤ t * (1 * K) := mul_le_mul_of_nonneg_left
                (mul_le_mul ht_le1 hBi (mul_nonneg (by norm_num) (quadForm_nonneg_of_posDef hB v i))
                  zero_le_one) ht_pos.le
            _ = t * K := by ring
        have h2tK : 2 * (t * K) < γ := by linarith
        have hsum : t * ⟪grad_q i, v⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * ⟪v, (B i x).toEuclideanLin v⟫_ℝ ≤
            2 * (t * K) := by
          have h12 := add_le_add h1 h2
          linarith
        linarith
    have hobj_lt : qnSubproblemObj g B x (d + t • v) < val :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hlt_all i
    have hmin := isMinOn_qnDir g B x hB (Set.mem_univ (d + t • v))
    change val ≤ qnSubproblemObj g B x (d + t • v) at hmin
    linarith
  have : Nonempty Iact := ⟨⟨hIact_ne.choose, hIact_ne.choose_spec⟩⟩
  have hconv : ∀ i : Iact, ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun v ↦ ⟪grad_q i.1, v⟫_ℝ) := fun i ↦
    ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
      simp only [inner_add_right, real_inner_smul_right, smul_eq_mul, le_rfl]⟩
  obtain ⟨μ, hμ_nn, hμ_sum, hnonneg⟩ :=
    Multiobjective.exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt convex_univ hconv hno_desc
  have hgrad_zero : ∑ i : Iact, μ i • grad_q i.1 = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [sum_inner, inner_zero_left]
    have heq : ∑ i : Iact, ⟪μ i • grad_q i.1, v⟫_ℝ = ∑ i : Iact, μ i * ⟪grad_q i.1, v⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
    rw [heq]
    have hpos := hnonneg v (Set.mem_univ v)
    have hneg := hnonneg (-v) (Set.mem_univ (-v))
    simp only [inner_neg_right, mul_neg, Finset.sum_neg_distrib] at hneg
    linarith
  let w : Fin m → ℝ := fun i ↦ if hi : i ∈ Iact then μ ⟨i, hi⟩ else 0
  refine ⟨w, fun i ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩
  · dsimp only [w]
    split_ifs with hi
    · exact hμ_nn ⟨i, hi⟩
    · exact le_rfl
  · calc ∑ i : Fin m, w i
        = ∑ i ∈ Iact, w i := (Finset.sum_subset (Finset.subset_univ Iact) fun i _ hi ↦ by
            simp [w, hi]).symm
      _ = ∑ i : Iact, μ i := by
          rw [← Finset.sum_coe_sort Iact]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [w, i.2]
      _ = 1 := hμ_sum
  · have hi_act : i ∈ Iact := by
      by_contra hnot
      simp [w, hnot] at hi
    exact (Finset.mem_filter.mp hi_act).2
  · calc ∑ i : Fin m, w i • grad_q i
        = ∑ i ∈ Iact, w i • grad_q i := (Finset.sum_subset (Finset.subset_univ Iact)
            fun i _ hi ↦ by simp [w, hi]).symm
      _ = ∑ i : Iact, μ i • grad_q i.1 := by
          rw [← Finset.sum_coe_sort Iact]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [w, i.2]
      _ = 0 := hgrad_zero

/-- Norm-ratio bound for the unconstrained quasi-Newton search direction:
if `1 / c₂ ≤ λ_min(B i x)` for all `i`, then
`‖qnDir g B x‖ ≤ c₂ * ‖constrainedSteepestDir Set.univ g x‖`. -/
theorem norm_qnDir_le_c2_mul_norm_steepestDescentDir [NeZero n]
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hB : ∀ i, (B i x).PosDef)
    (hmin : ∀ i, 1 / c₂ ≤ (hB i).isHermitian.minEigenvalue) :
    ‖qnDir g B x‖ ≤ c₂ * ‖constrainedSteepestDir Set.univ g x‖ := by
  let d := qnDir g B x
  let s := constrainedSteepestDir Set.univ g x
  obtain ⟨w, hw_nn, hw_sum, hw_act, hw_grad⟩ := exists_kkt_weights_qnDir hB
  have hid1 : ∑ i : Fin m, w i * (⟪g i x, d⟫_ℝ +
      (1 / 2 : ℝ) * ⟪d, (B i x).toEuclideanLin d⟫_ℝ) = qnSubproblemObj g B x d := by
    have hterm : ∀ i : Fin m, w i * (⟪g i x, d⟫_ℝ +
        (1 / 2 : ℝ) * ⟪d, (B i x).toEuclideanLin d⟫_ℝ) = w i * qnSubproblemObj g B x d :=
      fun i ↦ by
        by_cases hw0 : w i = 0
        · simp [hw0]
        · rw [hw_act i hw0]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have hid2 : ∑ i : Fin m, w i * (⟪g i x, d⟫_ℝ + ⟪d, (B i x).toEuclideanLin d⟫_ℝ) = 0 := by
    have h0 : ⟪∑ i : Fin m, w i • (g i x + (B i x).toEuclideanLin d), d⟫_ℝ = 0 := by
      rw [hw_grad, inner_zero_left]
    rw [sum_inner] at h0
    have heq : (∑ i : Fin m, ⟪w i • (g i x + (B i x).toEuclideanLin d), d⟫_ℝ) =
        ∑ i : Fin m, w i * (⟪g i x, d⟫_ℝ + ⟪d, (B i x).toEuclideanLin d⟫_ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_left, inner_add_left, real_inner_comm ((B i x).toEuclideanLin d) d]
    linarith
  have hval_eq : qnSubproblemObj g B x d =
      -(1 / 2 : ℝ) * ∑ i : Fin m, w i * ⟪d, (B i x).toEuclideanLin d⟫_ℝ := by
    have hsub : ∑ i : Fin m, w i * (⟪g i x, d⟫_ℝ +
        (1 / 2 : ℝ) * ⟪d, (B i x).toEuclideanLin d⟫_ℝ) -
        ∑ i : Fin m, w i * (⟪g i x, d⟫_ℝ + ⟪d, (B i x).toEuclideanLin d⟫_ℝ) =
        -(1 / 2 : ℝ) * ∑ i : Fin m, w i * ⟪d, (B i x).toEuclideanLin d⟫_ℝ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hquad_lo : (1 / c₂) * ‖d‖ ^ 2 ≤
      ∑ i : Fin m, w i * ⟪d, (B i x).toEuclideanLin d⟫_ℝ := by
    have hterm : ∀ i : Fin m, w i * ((1 / c₂) * ‖d‖ ^ 2) ≤
        w i * ⟪d, (B i x).toEuclideanLin d⟫_ℝ := fun i ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
      have hray : (hB i).isHermitian.minEigenvalue * ‖d‖ ^ 2 ≤
          ⟪d, (B i x).toEuclideanLin d⟫_ℝ := by
        simpa only [RCLike.re_to_real] using
          (hB i).isHermitian.minEigenvalue_mul_norm_sq_le_re_inner d
      exact (mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)).trans hray
    calc (1 / c₂) * ‖d‖ ^ 2 = (∑ i : Fin m, w i) * ((1 / c₂) * ‖d‖ ^ 2) := by
          rw [hw_sum, one_mul]
      _ = ∑ i : Fin m, w i * ((1 / c₂) * ‖d‖ ^ 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin m, w i * ⟪d, (B i x).toEuclideanLin d⟫_ℝ := Finset.sum_le_sum fun i _ ↦ hterm i
  have hobj_hi : qnSubproblemObj g B x d ≤ -(1 / (2 * c₂)) * ‖d‖ ^ 2 := by
    rw [hval_eq]
    have halg : -(1 / 2 : ℝ) * ((1 / c₂) * ‖d‖ ^ 2) = -(1 / (2 * c₂)) * ‖d‖ ^ 2 := by
      field_simp [hc₂.ne']
    linarith
  have hobj_lo := neg_c2_div_two_mul_norm_sq_le_qnSubproblemObj_qnDir (g := g) hc₂ hB hmin
  have hsq_le : ‖d‖ ^ 2 ≤ (c₂ * ‖s‖) ^ 2 := by
    have hdiff : (1 / (2 * c₂)) * ‖d‖ ^ 2 ≤ (c₂ / 2) * ‖s‖ ^ 2 := by
      have hlo' : -(c₂ / 2) * ‖s‖ ^ 2 ≤ qnSubproblemObj g B x d := hobj_lo
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 * c₂)
    have hlhs : 2 * c₂ * (1 / (2 * c₂) * ‖d‖ ^ 2) = ‖d‖ ^ 2 := by
      field_simp [hc₂.ne']
    have hrhs : 2 * c₂ * (c₂ / 2 * ‖s‖ ^ 2) = (c₂ * ‖s‖) ^ 2 := by
      ring
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc₂.le (norm_nonneg _)) hsq_le

/-- Combined search-direction verification for the unconstrained quasi-Newton subproblem:
for `0 < c₁, c₂`, if every `B i x` is SPD with `1 / c₂ ≤ λ_min(B i x)` and
`λ_max(B i x) ≤ 1 / (2 * c₁)`, then `d(x) = qnDir g B x` satisfies both the
directional-descent bound and the norm-ratio bound relative to
`s(x) = constrainedSteepestDir Set.univ g x`. -/
theorem qnDir_satisfies_search_conditions [NeZero n]
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hB : ∀ i, (B i x).PosDef)
    (hmin : ∀ i, 1 / c₂ ≤ (hB i).isHermitian.minEigenvalue)
    (hmax : ∀ i, (hB i).isHermitian.maxEigenvalue ≤ 1 / (2 * c₁)) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, qnDir g B x⟫_ℝ) ≤
        -c₁ * ‖constrainedSteepestDir Set.univ g x‖ ^ 2 ∧
      ‖qnDir g B x‖ ≤ c₂ * ‖constrainedSteepestDir Set.univ g x‖ :=
  ⟨sup'_inner_qnDir_le_neg_c1_mul_norm_sq hc₁ hB hmax,
    norm_qnDir_le_c2_mul_norm_steepestDescentDir hc₂ hB hmin⟩

end Remark31Verification

/-! ### Non-degenerate `n = 2, m = 2` diagonally scaled witness -/

section Witnesses

private lemma inner_eucl2_qn (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma norm_sq_eucl2_qn (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eucl2_qn]; ring

/-- Non-degenerate `n = 2, m = 2` witness for the unconstrained quasi-Newton direction: with
diagonal SPD Hessians `B₀ = diag(1, 2)` and `B₁ = diag(1, 4)` (eigenvalues in `[1, 4]`, so
`c₁ = 1/8, c₂ = 1`) and gradients `g₀ = (1, 1)`, `g₁ = (1, -1)` at `x = 0`, we have
`s(0) = (-1, 0)`, `qnDir = (-1, 0)`, and both search-direction conditions hold. -/
theorem qnDir_diagonally_scaled_witness :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i _ ↦ if i = 0 then WithLp.toLp 2 ![(1 : ℝ), 1] else WithLp.toLp 2 ![(1 : ℝ), -1]
    let B : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i _ ↦ if i = 0 then Matrix.diagonal ![(1 : ℝ), 2] else Matrix.diagonal ![(1 : ℝ), 4]
    let x : EuclideanSpace ℝ (Fin 2) := 0
    (∀ i, (B i x).PosDef) ∧
    (∃ hB : ∀ i, (B i x).PosDef,
      (∀ i, (1 : ℝ) ≤ (hB i).isHermitian.minEigenvalue) ∧
      (∀ i, (hB i).isHermitian.maxEigenvalue ≤ 1 / (2 * (1 / 8 : ℝ)))) ∧
    constrainedSteepestDir Set.univ g x = WithLp.toLp 2 ![(-1 : ℝ), 0] ∧
    qnDir g B x = WithLp.toLp 2 ![(-1 : ℝ), 0] ∧
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, qnDir g B x⟫_ℝ) ≤
      -(1 / 8 : ℝ) * ‖constrainedSteepestDir Set.univ g x‖ ^ 2 ∧
    ‖qnDir g B x‖ ≤ (1 : ℝ) * ‖constrainedSteepestDir Set.univ g x‖ := by
  intro g B x
  have hB : ∀ i : Fin 2, (B i x).PosDef := fun i ↦ by
    fin_cases i
    · exact Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num
    · exact Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num
  have hB0_eq : ∀ u : EuclideanSpace ℝ (Fin 2),
      ⟪u, (B 0 x).toEuclideanLin u⟫_ℝ = u 0 ^ 2 + 2 * u 1 ^ 2 := fun u ↦ by
    rw [inner_eucl2_qn]
    have hmv : ∀ j : Fin 2, (B 0 x).toEuclideanLin u j =
        ∑ k : Fin 2, (Matrix.diagonal ![(1 : ℝ), 2]) j k * u k := fun j ↦ by
      simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hmv 0, hmv 1, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : Matrix.diagonal ![(1 : ℝ), 2] 0 0 = 1 := by simp
    have h01 : Matrix.diagonal ![(1 : ℝ), 2] 0 1 = 0 := by simp
    have h10 : Matrix.diagonal ![(1 : ℝ), 2] 1 0 = 0 := by simp
    have h11 : Matrix.diagonal ![(1 : ℝ), 2] 1 1 = 2 := by simp
    rw [h00, h01, h10, h11]
    ring
  have hB1_eq : ∀ u : EuclideanSpace ℝ (Fin 2),
      ⟪u, (B 1 x).toEuclideanLin u⟫_ℝ = u 0 ^ 2 + 4 * u 1 ^ 2 := fun u ↦ by
    rw [inner_eucl2_qn]
    have hmv : ∀ j : Fin 2, (B 1 x).toEuclideanLin u j =
        ∑ k : Fin 2, (Matrix.diagonal ![(1 : ℝ), 4]) j k * u k := fun j ↦ by
      simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hmv 0, hmv 1, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : Matrix.diagonal ![(1 : ℝ), 4] 0 0 = 1 := by simp
    have h01 : Matrix.diagonal ![(1 : ℝ), 4] 0 1 = 0 := by simp
    have h10 : Matrix.diagonal ![(1 : ℝ), 4] 1 0 = 0 := by simp
    have h11 : Matrix.diagonal ![(1 : ℝ), 4] 1 1 = 4 := by simp
    rw [h00, h01, h10, h11]
    ring
  have hmin : ∀ i : Fin 2, (1 : ℝ) ≤ (hB i).isHermitian.minEigenvalue := fun i ↦ by
    rw [Matrix.IsHermitian.minEigenvalue_eq_sInf_range]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    have hdiag : ∀ u : EuclideanSpace ℝ (Fin 2), 1 * ‖u‖ ^ 2 ≤ ⟪u, (B i x).toEuclideanLin u⟫_ℝ :=
      fun u ↦ by
        rw [one_mul, norm_sq_eucl2_qn]
        fin_cases i
        · have hu := hB0_eq u
          have heq : ⟪u, (B ((fun i ↦ i) ⟨0, by decide⟩) x).toEuclideanLin u⟫_ℝ =
              u 0 ^ 2 + 2 * u 1 ^ 2 := hu
          rw [heq]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        · have hu := hB1_eq u
          have heq : ⟪u, (B ((fun i ↦ i) ⟨1, by decide⟩) x).toEuclideanLin u⟫_ℝ =
              u 0 ^ 2 + 4 * u 1 ^ 2 := hu
          rw [heq]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    let u := (hB i).isHermitian.eigenvectorBasis k
    have hu_norm : ‖u‖ = 1 := (hB i).isHermitian.eigenvectorBasis.orthonormal.1 k
    have hu_eig : (B i x).toEuclideanLin u = (hB i).isHermitian.eigenvalues k • u := by
      have hmul := (hB i).isHermitian.mulVec_eigenvectorBasis k
      apply WithLp.ofLp_injective 2
      change Matrix.mulVec (B i x) u.ofLp = ((hB i).isHermitian.eigenvalues k • u).ofLp
      rw [hmul]
      rfl
    have h1 := hdiag u
    rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm] at h1
    linarith
  have hmax : ∀ i : Fin 2, (hB i).isHermitian.maxEigenvalue ≤ 1 / (2 * (1 / 8 : ℝ)) := fun i ↦ by
    rw [show (1 / (2 * (1 / 8 : ℝ)) : ℝ) = 4 by norm_num,
      Matrix.IsHermitian.maxEigenvalue_eq_sSup_range]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    have hdiag : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪u, (B i x).toEuclideanLin u⟫_ℝ ≤ 4 * ‖u‖ ^ 2 :=
      fun u ↦ by
        rw [norm_sq_eucl2_qn]
        fin_cases i
        · have hu := hB0_eq u
          have heq : ⟪u, (B ((fun i ↦ i) ⟨0, by decide⟩) x).toEuclideanLin u⟫_ℝ =
              u 0 ^ 2 + 2 * u 1 ^ 2 := hu
          rw [heq]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        · have hu := hB1_eq u
          have heq : ⟪u, (B ((fun i ↦ i) ⟨1, by decide⟩) x).toEuclideanLin u⟫_ℝ =
              u 0 ^ 2 + 4 * u 1 ^ 2 := hu
          rw [heq]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    let u := (hB i).isHermitian.eigenvectorBasis k
    have hu_norm : ‖u‖ = 1 := (hB i).isHermitian.eigenvectorBasis.orthonormal.1 k
    have hu_eig : (B i x).toEuclideanLin u = (hB i).isHermitian.eigenvalues k • u := by
      have hmul := (hB i).isHermitian.mulVec_eigenvectorBasis k
      apply WithLp.ofLp_injective 2
      change Matrix.mulVec (B i x) u.ofLp = ((hB i).isHermitian.eigenvalues k • u).ofLp
      rw [hmul]
      rfl
    have h1 := hdiag u
    rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm] at h1
    linarith
  let dStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
  have hs_eq : constrainedSteepestDir Set.univ g x = dStar := by
    symm
    refine constrainedSteepestDir_unique Set.univ_nonempty isClosed_univ convex_univ
      (Set.mem_univ dStar) fun d _ ↦ ?_
    change subproblemObj g x dStar ≤ subproblemObj g x d
    rw [subproblemObj_apply, subproblemObj_apply]
    have hleft : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, dStar⟫_ℝ) +
        (1 / 2 : ℝ) * ‖dStar‖ ^ 2 = -(1 / 2 : ℝ) := by
      have h0 : ⟪g 0 x, dStar⟫_ℝ = -1 := by
        rw [inner_eucl2_qn]; simp [g, dStar]
      have h1 : ⟪g 1 x, dStar⟫_ℝ = -1 := by
        rw [inner_eucl2_qn]; simp [g, dStar]
      have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, dStar⟫_ℝ) = -1 := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun i _ ↦ by
            fin_cases i
            · exact h0.le
            · exact h1.le
        · exact le_trans h0.ge
            (Finset.le_sup' (fun i ↦ ⟪g i x, dStar⟫_ℝ) (Finset.mem_univ (0 : Fin 2)))
      have hn : ‖dStar‖ ^ 2 = 1 := by rw [norm_sq_eucl2_qn]; simp [dStar]
      linarith
    have hd0 : ⟪g 0 x, d⟫_ℝ = d 0 + d 1 := by
      rw [inner_eucl2_qn]; simp [g]
    have hd1 : ⟪g 1 x, d⟫_ℝ = d 0 - d 1 := by
      rw [inner_eucl2_qn]; simp [g]; ring
    have hle0 := Finset.le_sup' (fun i ↦ ⟪g i x, d⟫_ℝ) (Finset.mem_univ (0 : Fin 2))
    have hle1 := Finset.le_sup' (fun i ↦ ⟪g i x, d⟫_ℝ) (Finset.mem_univ (1 : Fin 2))
    have hnd : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := norm_sq_eucl2_qn d
    nlinarith [sq_nonneg (d 0 + 1), sq_nonneg (d 1)]
  have hqn_eq : qnDir g B x = dStar := by
    symm
    refine qnDir_unique hB fun d _ ↦ ?_
    change qnSubproblemObj g B x dStar ≤ qnSubproblemObj g B x d
    rw [qnSubproblemObj_apply, qnSubproblemObj_apply]
    have hleft : (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        ⟪g i x, dStar⟫_ℝ + (1 / 2 : ℝ) * ⟪dStar, (B i x).toEuclideanLin dStar⟫_ℝ) =
        -(1 / 2 : ℝ) := by
      have h0 : ⟪g 0 x, dStar⟫_ℝ + (1 / 2 : ℝ) * ⟪dStar, (B 0 x).toEuclideanLin dStar⟫_ℝ =
          -(1 / 2 : ℝ) := by
        rw [hB0_eq, inner_eucl2_qn]; simp [g, dStar]; norm_num
      have h1 : ⟪g 1 x, dStar⟫_ℝ + (1 / 2 : ℝ) * ⟪dStar, (B 1 x).toEuclideanLin dStar⟫_ℝ =
          -(1 / 2 : ℝ) := by
        rw [hB1_eq, inner_eucl2_qn]; simp [g, dStar]; norm_num
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i _ ↦ by
          fin_cases i
          · exact h0.le
          · exact h1.le
      · exact le_trans h0.ge (Finset.le_sup' (fun i ↦ ⟪g i x, dStar⟫_ℝ +
          (1 / 2 : ℝ) * ⟪dStar, (B i x).toEuclideanLin dStar⟫_ℝ) (Finset.mem_univ (0 : Fin 2)))
    have hq0 : ⟪g 0 x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, (B 0 x).toEuclideanLin d⟫_ℝ =
        d 0 + d 1 + (1 / 2 : ℝ) * (d 0 ^ 2 + 2 * d 1 ^ 2) := by
      rw [hB0_eq, inner_eucl2_qn]; simp [g]
    have hq1 : ⟪g 1 x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, (B 1 x).toEuclideanLin d⟫_ℝ =
        d 0 - d 1 + (1 / 2 : ℝ) * (d 0 ^ 2 + 4 * d 1 ^ 2) := by
      rw [hB1_eq, inner_eucl2_qn]; simp [g]; ring
    have hle0 := Finset.le_sup' (fun i ↦ ⟪g i x, d⟫_ℝ +
      (1 / 2 : ℝ) * ⟪d, (B i x).toEuclideanLin d⟫_ℝ) (Finset.mem_univ (0 : Fin 2))
    have hle1 := Finset.le_sup' (fun i ↦ ⟪g i x, d⟫_ℝ +
      (1 / 2 : ℝ) * ⟪d, (B i x).toEuclideanLin d⟫_ℝ) (Finset.mem_univ (1 : Fin 2))
    nlinarith [sq_nonneg (d 0 + 1), sq_nonneg (d 1)]
  have hmin' : ∀ i : Fin 2, 1 / (1 : ℝ) ≤ (hB i).isHermitian.minEigenvalue := by
    simpa only [div_one] using hmin
  have hcond := qnDir_satisfies_search_conditions (g := g) (c₁ := (1 / 8 : ℝ)) (c₂ := (1 : ℝ))
    (by norm_num) one_pos hB hmin' hmax
  exact ⟨hB, ⟨hB, hmin, hmax⟩, hs_eq, hqn_eq, hcond.1, hcond.2⟩

end Witnesses

end Papers.arxiv_2411_09466
