module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.Displacement
public import Papers.arxiv_2412_04439.CapillaryDiffusion

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bisection Algorithms for Saddle-to-Saddle and Boundary Connections

Formalization of Appendix A (Algorithms 1–3) of `arXiv:2412.04439` (*Structure of
undercompressive shock waves in three-phase flow in porous media* by L. F. Lozano, I. Ledoino,
B. J. Plohr, and D. Marchesin), built on `NumericalAnalysis.bisectionInterval` and
`NumericalAnalysis.bisectionMidpoint` from
`PaperLib.NumericalAnalysis.SemiLagrangian.Displacement`.

## Main declarations

* **Sotomayor line & transversal displacement**: `sotomayorLine`, `sotomayorDispVec`,
  `signedDisp`, `sotomayorLine_sub_eq_dispVec`, `sotomayorDispVec_dotProduct_pos_iff`,
  `sotomayorDispVec_dotProduct_nonpos_iff`, `norm_sotomayorDispVec`.
* **Algorithm 1 (`\label{Alg:1}`, saddle-to-saddle connection)**: `normalizedDisp`,
  `saddleSaddleIter`, `saddleSaddleMid`, `saddleSaddleIter_length`, `saddleSaddleIter_invariants`,
  `saddleSaddleIter_exists_zero`, `saddleSaddleIter_termination`,
  `saddleSaddleIter_dispVec_termination`, `IsHugoniotSaddleBranch`,
  `isHugoniotSaddleBranch_of_isCrossingDiscontinuity`,
  `isHugoniotSaddleBranch_id_of_isCrossingDiscontinuity`, `saddleSaddleAlg_correct`.
* **Algorithm 2 (`\label{Alg:2}`, undercompressive boundary point)**: `boundarySegmentState`,
  `boundaryBisectIndicator`, `boundaryBisectInterval`, `boundaryBisectMidpoint`,
  `boundaryBisectLeftState`, `boundaryBisectRightState`, `boundaryBisectMidState`,
  `boundaryBisectInterval_invariants`, `norm_boundaryBisect_sub`, `boundaryBisect_termination`,
  `boundaryBisect_exists_frontier`, `boundaryBisect_undercompressiveDomain`.
* **Algorithm 3 (`\label{Alg:3}`, saddle-to-saddle-node connection)**: `ssnBisectInterval`,
  `ssnBisectMidpoint`, `ssnBisectLeftState`, `ssnBisectRightState`, `ssnBisectMidState`,
  `IsCharSSNBranch`, `isCharSSNBranch_of_generalSCB`, `isCharSSNBranch_of_generalUCB`,
  `ssnBisectInterval_invariants`, `norm_ssnBisect_sub`, `ssnBisect_exists_zero`,
  `ssnBisect_termination`, `ssnAlg_correct`.

## Source correspondence

* `main.tex` Appendix A:
  * Sotomayor line $\overline{s}$ and displacement $\mathbf{d}(U^-, U^+)$ (lines 1384–1396).
  * Algorithm 1 (`\label{Alg:1}`, lines 1408–1450): saddle-to-saddle bisection along a Hugoniot
    arc parameterized by shock speed $\sigma$.
  * Algorithm 2 (`\label{Alg:2}`, lines 1452–1476): state-segment bisection locating a boundary
    point of the undercompressive region.
  * Algorithm 3 (`\label{Alg:3}`, lines 1477–1500): characteristic saddle-to-saddle-node bisection
    along a state segment $[U_L^-, U_L^+]$.

## Formalization Notes

* In `main.tex` Appendix A, Algorithm 3 (line 1496), the update $\mathbf{d}^+ \leftarrow
  \mathbf{d}_{SS}$ is a minor typographical slip for $\mathbf{d}_{SSN}$.
* In Section 7.2 (lines 1242 and 1244), the text cross-references `\ref{Alg:2}` and `\ref{Alg:3}`
  are transposed relative to the captions of Algorithms 2 and 3 in Appendix A.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2412_04439

/-! ### 1. Sotomayor Line and Transversal Displacement Vector -/

section SotomayorLine

/-- Parametrized Sotomayor line `\overline{s}` in planar saturation space:
`t ↦ p₀ + t • dir`. -/
def sotomayorLine (p₀ dir : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  p₀ + t • dir

/-- Definitional unfolding of `sotomayorLine`. -/
lemma sotomayorLine_def :
    sotomayorLine = fun p₀ dir t ↦ p₀ + t • dir := (rfl)

/-- Pointwise evaluation of `sotomayorLine`. -/
@[simp] lemma sotomayorLine_apply (p₀ dir : Fin 2 → ℝ) (t : ℝ) :
    sotomayorLine p₀ dir t = p₀ + t • dir := (rfl)

/-- Displacement vector `\mathbf{d} = d • dir` on the Sotomayor line with direction `dir`. -/
def sotomayorDispVec (dir : Fin 2 → ℝ) (d : ℝ) : Fin 2 → ℝ :=
  d • dir

/-- Definitional unfolding of `sotomayorDispVec`. -/
lemma sotomayorDispVec_def :
    sotomayorDispVec = fun dir d ↦ d • dir := (rfl)

/-- Pointwise evaluation of `sotomayorDispVec`. -/
@[simp] lemma sotomayorDispVec_apply (dir : Fin 2 → ℝ) (d : ℝ) :
    sotomayorDispVec dir d = d • dir := (rfl)

/-- Signed scalar displacement `t⁺(σ) - t⁻(σ)` between two invariant-manifold intersection
parameters along a fixed Sotomayor line. -/
def signedDisp (tMinus tPlus : ℝ → ℝ) (σ : ℝ) : ℝ :=
  tPlus σ - tMinus σ

/-- Definitional unfolding of `signedDisp`. -/
lemma signedDisp_def :
    signedDisp = fun tMinus tPlus σ ↦ tPlus σ - tMinus σ := (rfl)

/-- Pointwise evaluation of `signedDisp`. -/
@[simp] lemma signedDisp_apply (tMinus tPlus : ℝ → ℝ) (σ : ℝ) :
    signedDisp tMinus tPlus σ = tPlus σ - tMinus σ := (rfl)

/-- The vector difference between two points on `sotomayorLine p₀ dir` is the scaled displacement
vector `sotomayorDispVec dir (tPlus - tMinus)`. -/
theorem sotomayorLine_sub_eq_dispVec (p₀ dir : Fin 2 → ℝ) (tMinus tPlus : ℝ) :
    sotomayorLine p₀ dir tPlus - sotomayorLine p₀ dir tMinus =
      sotomayorDispVec dir (tPlus - tMinus) := by
  ext i
  simp only [sotomayorLine_apply, sotomayorDispVec_apply, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The vector difference between invariant-manifold intersection points at parameter `σ` equals
`sotomayorDispVec dir (signedDisp tMinus tPlus σ)`. -/
theorem sotomayorLine_signedDisp_eq (p₀ dir : Fin 2 → ℝ) (tMinus tPlus : ℝ → ℝ) (σ : ℝ) :
    sotomayorLine p₀ dir (tPlus σ) - sotomayorLine p₀ dir (tMinus σ) =
      sotomayorDispVec dir (signedDisp tMinus tPlus σ) :=
  sotomayorLine_sub_eq_dispVec p₀ dir (tMinus σ) (tPlus σ)

/-- Euclidean inner product of two displacement vectors along `dir`. -/
theorem sotomayorDispVec_dotProduct (dir : Fin 2 → ℝ) (d₁ d₂ : ℝ) :
    sotomayorDispVec dir d₁ ⬝ᵥ sotomayorDispVec dir d₂ = (d₁ * d₂) * (dir ⬝ᵥ dir) := by
  simp only [sotomayorDispVec_apply, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

private lemma dotProduct_self_pos_of_ne_zero {dir : Fin 2 → ℝ} (hdir : dir ≠ 0) :
    0 < dir ⬝ᵥ dir := by
  have hex : dir 0 ≠ 0 ∨ dir 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hdir
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  simp only [dotProduct, Fin.sum_univ_two]
  rcases hex with h0 | h1
  · linarith [mul_self_pos.mpr h0, mul_self_nonneg (dir 1)]
  · linarith [mul_self_nonneg (dir 0), mul_self_pos.mpr h1]

/-- For nonzero direction `dir`, two displacement vectors point in the same direction
(`d₁ · d₂ > 0`) iff their signed scalar displacements have positive product. -/
theorem sotomayorDispVec_dotProduct_pos_iff {dir : Fin 2 → ℝ} (hdir : dir ≠ 0) (d₁ d₂ : ℝ) :
    0 < sotomayorDispVec dir d₁ ⬝ᵥ sotomayorDispVec dir d₂ ↔ 0 < d₁ * d₂ := by
  rw [sotomayorDispVec_dotProduct]
  exact mul_pos_iff_of_pos_right (dotProduct_self_pos_of_ne_zero hdir)

/-- For nonzero direction `dir`, two displacement vectors have nonpositive dot product
(`d₁ · d₂ ≤ 0`) iff their signed scalar displacements satisfy `d₁ * d₂ ≤ 0`. -/
theorem sotomayorDispVec_dotProduct_nonpos_iff {dir : Fin 2 → ℝ} (hdir : dir ≠ 0) (d₁ d₂ : ℝ) :
    sotomayorDispVec dir d₁ ⬝ᵥ sotomayorDispVec dir d₂ ≤ 0 ↔ d₁ * d₂ ≤ 0 := by
  have hpos := dotProduct_self_pos_of_ne_zero hdir
  rw [sotomayorDispVec_dotProduct]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonpos_of_nonneg h hpos.le⟩

/-- Norm scaling of a transversal displacement vector: `‖d • dir‖ = |d| * ‖dir‖`. -/
theorem norm_sotomayorDispVec (dir : Fin 2 → ℝ) (d : ℝ) :
    ‖sotomayorDispVec dir d‖ = |d| * ‖dir‖ := by
  rw [sotomayorDispVec_apply, norm_smul, Real.norm_eq_abs]

/-- For nonzero direction `dir`, a displacement vector vanishes iff its signed scalar
displacement vanishes. -/
theorem sotomayorDispVec_eq_zero_iff {dir : Fin 2 → ℝ} (hdir : dir ≠ 0) (d : ℝ) :
    sotomayorDispVec dir d = 0 ↔ d = 0 := by
  rw [sotomayorDispVec_apply, smul_eq_zero, or_iff_left hdir]

/-- For nonzero direction `dir`, the two manifold intersections on `sotomayorLine p₀ dir` coincide
iff `signedDisp tMinus tPlus σ = 0`. -/
theorem sotomayorLine_eq_iff_signedDisp_eq_zero {p₀ dir : Fin 2 → ℝ} (hdir : dir ≠ 0)
    (tMinus tPlus : ℝ → ℝ) (σ : ℝ) :
    sotomayorLine p₀ dir (tPlus σ) = sotomayorLine p₀ dir (tMinus σ) ↔
      signedDisp tMinus tPlus σ = 0 := by
  rw [← sub_eq_zero, sotomayorLine_signedDisp_eq, sotomayorDispVec_eq_zero_iff hdir]

end SotomayorLine

/-! ### 2. Algorithm 1: Saddle-to-Saddle Connection in Two Dimensions -/

section Algorithm1

/-- Orientation-normalized scalar displacement on `[σp, σn]`: keeps `g` when
`0 ≤ g σp ∧ g σn ≤ 0` and flips to `-g` otherwise, so any opposite-sign bracket `g σp * g σn ≤ 0`
satisfies `0 ≤ normalizedDisp g σp σn σp` and `normalizedDisp g σp σn σn ≤ 0`. -/
def normalizedDisp (g : ℝ → ℝ) (σp σn σ : ℝ) : ℝ :=
  if 0 ≤ g σp ∧ g σn ≤ 0 then g σ else -g σ

/-- Definitional unfolding of `normalizedDisp`. -/
lemma normalizedDisp_def :
    normalizedDisp = fun g σp σn σ ↦ if 0 ≤ g σp ∧ g σn ≤ 0 then g σ else -g σ := (rfl)

/-- Pointwise evaluation of `normalizedDisp`. -/
@[simp] lemma normalizedDisp_apply (g : ℝ → ℝ) (σp σn σ : ℝ) :
    normalizedDisp g σp σn σ = if 0 ≤ g σp ∧ g σn ≤ 0 then g σ else -g σ := (rfl)

private lemma normalizedDisp_endpoints {g : ℝ → ℝ} {σp σn : ℝ} (hsign : g σp * g σn ≤ 0) :
    0 ≤ normalizedDisp g σp σn σp ∧ normalizedDisp g σp σn σn ≤ 0 := by
  simp only [normalizedDisp_apply]
  split_ifs with h
  · exact h
  · rcases lt_trichotomy (g σp) 0 with hlt | heq | hgt
    · have hge : 0 ≤ g σn := by
        by_contra hneg
        push Not at hneg
        linarith [mul_pos_of_neg_of_neg hlt hneg]
      exact ⟨by linarith, by linarith⟩
    · have hgt' : 0 < g σn := by
        by_contra hle
        push Not at hle
        exact h ⟨heq.ge, hle⟩
      exact ⟨by linarith, by linarith⟩
    · have hle : g σn ≤ 0 := by
        by_contra hpos
        push Not at hpos
        linarith [mul_pos hgt hpos]
      exact (h ⟨hgt.le, hle⟩).elim

private lemma normalizedDisp_mul_eq (g : ℝ → ℝ) (σp σn a b : ℝ) :
    normalizedDisp g σp σn a * normalizedDisp g σp σn b = g a * g b := by
  simp only [normalizedDisp_apply]
  split_ifs <;> ring

private lemma normalizedDisp_eq_zero_iff (g : ℝ → ℝ) (σp σn σ : ℝ) :
    normalizedDisp g σp σn σ = 0 ↔ g σ = 0 := by
  simp only [normalizedDisp_apply]
  split_ifs <;> simp

private lemma continuousOn_normalizedDisp {g : ℝ → ℝ} {s : Set ℝ} (hg : ContinuousOn g s)
    (σp σn : ℝ) : ContinuousOn (normalizedDisp g σp σn) s := by
  have hfun : normalizedDisp g σp σn = if 0 ≤ g σp ∧ g σn ≤ 0 then g else -g := by
    ext σ
    simp only [normalizedDisp_apply]
    split_ifs <;> rfl
  rw [hfun]
  split_ifs
  · exact hg
  · exact hg.neg

/-- `k`-th speed bracket `(σ_p^{(k)}, σ_n^{(k)})` of Algorithm 1, delegating to
`NumericalAnalysis.bisectionInterval` on the orientation-normalized displacement. -/
def saddleSaddleIter (g : ℝ → ℝ) (σp σn : ℝ) (k : ℕ) : ℝ × ℝ :=
  NumericalAnalysis.bisectionInterval (normalizedDisp g σp σn) σp σn k

/-- Definitional unfolding of `saddleSaddleIter`. -/
lemma saddleSaddleIter_def :
    saddleSaddleIter = fun g σp σn k ↦
      NumericalAnalysis.bisectionInterval (normalizedDisp g σp σn) σp σn k := (rfl)

/-- Initial bracket `(σp, σn)` at step `0` of Algorithm 1. -/
@[simp] lemma saddleSaddleIter_zero (g : ℝ → ℝ) (σp σn : ℝ) :
    saddleSaddleIter g σp σn 0 = (σp, σn) :=
  NumericalAnalysis.bisectionInterval_zero _ _ _

/-- Recursive step of Algorithm 1 on the normalized displacement. -/
lemma saddleSaddleIter_succ (g : ℝ → ℝ) (σp σn : ℝ) (k : ℕ) :
    saddleSaddleIter g σp σn (k + 1) =
      let ab := saddleSaddleIter g σp σn k
      let m := (ab.1 + ab.2) / 2
      if 0 ≤ normalizedDisp g σp σn m then (m, ab.2) else (ab.1, m) :=
  NumericalAnalysis.bisectionInterval_succ _ _ _ _

/-- `k`-th midpoint shock speed `σ_c^{(k)} = (σ_p^{(k)} + σ_n^{(k)}) / 2` of Algorithm 1. -/
def saddleSaddleMid (g : ℝ → ℝ) (σp σn : ℝ) (k : ℕ) : ℝ :=
  NumericalAnalysis.bisectionMidpoint (normalizedDisp g σp σn) σp σn k

/-- Definitional unfolding of `saddleSaddleMid`. -/
lemma saddleSaddleMid_def :
    saddleSaddleMid = fun g σp σn k ↦
      NumericalAnalysis.bisectionMidpoint (normalizedDisp g σp σn) σp σn k := (rfl)

/-- Explicit midpoint formula for `saddleSaddleMid`. -/
@[simp] lemma saddleSaddleMid_apply (g : ℝ → ℝ) (σp σn : ℝ) (k : ℕ) :
    saddleSaddleMid g σp σn k =
      ((saddleSaddleIter g σp σn k).1 + (saddleSaddleIter g σp σn k).2) / 2 :=
  NumericalAnalysis.bisectionMidpoint_apply _ _ _ _

/-- Exact speed-bracket length `(σ_n^{(k)} - σ_p^{(k)}) = (σn - σp) / 2 ^ k`. -/
theorem saddleSaddleIter_length (g : ℝ → ℝ) (σp σn : ℝ) (k : ℕ) :
    (saddleSaddleIter g σp σn k).2 - (saddleSaddleIter g σp σn k).1 =
      (σn - σp) / (2 : ℝ) ^ k :=
  NumericalAnalysis.bisectionInterval_length _ _ _ _

/-- Opposite-sign bracket preservation invariant of Algorithm 1: whenever `σp ≤ σn` and
`g σp * g σn ≤ 0`, every iterate `(a, b) = saddleSaddleIter g σp σn k` satisfies
`σp ≤ a ≤ b ≤ σn`, `0 ≤ normalizedDisp g σp σn a`, `normalizedDisp g σp σn b ≤ 0`, and
`g a * g b ≤ 0`. -/
theorem saddleSaddleIter_invariants {g : ℝ → ℝ} {σp σn : ℝ} (hσ : σp ≤ σn)
    (hsign : g σp * g σn ≤ 0) (k : ℕ) :
    let ab := saddleSaddleIter g σp σn k
    σp ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ σn ∧
      0 ≤ normalizedDisp g σp σn ab.1 ∧ normalizedDisp g σp σn ab.2 ≤ 0 ∧
      g ab.1 * g ab.2 ≤ 0 := by
  have ⟨h0, h1⟩ := normalizedDisp_endpoints hsign
  induction k with
  | zero =>
    rw [saddleSaddleIter_zero]
    exact ⟨le_rfl, hσ, le_rfl, h0, h1, hsign⟩
  | succ k ih =>
    obtain ⟨ha, hab, hb, hga, hgb, _⟩ := ih
    rw [saddleSaddleIter_succ]
    dsimp only
    split_ifs with hm
    · refine ⟨by linarith, by linarith, hb, hm, hgb, ?_⟩
      rw [← normalizedDisp_mul_eq g σp σn]
      exact mul_nonpos_of_nonneg_of_nonpos hm hgb
    · have hm' : normalizedDisp g σp σn (((saddleSaddleIter g σp σn k).1 +
          (saddleSaddleIter g σp σn k).2) / 2) ≤ 0 := le_of_not_ge hm
      refine ⟨ha, by linarith, by linarith, hga, hm', ?_⟩
      rw [← normalizedDisp_mul_eq g σp σn]
      exact mul_nonpos_of_nonneg_of_nonpos hga hm'

/-- Monotonicity of the left and right bracket endpoints in `saddleSaddleIter`. -/
theorem saddleSaddleIter_mono_endpoints {g : ℝ → ℝ} {σp σn : ℝ} (hσ : σp ≤ σn)
    (hsign : g σp * g σn ≤ 0) (k : ℕ) :
    (saddleSaddleIter g σp σn k).1 ≤ (saddleSaddleIter g σp σn (k + 1)).1 ∧
      (saddleSaddleIter g σp σn (k + 1)).2 ≤ (saddleSaddleIter g σp σn k).2 := by
  obtain ⟨_, hab, _, _, _, _⟩ := saddleSaddleIter_invariants hσ hsign k
  rw [saddleSaddleIter_succ]
  dsimp only
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Vector opposite-direction invariant for Algorithm 1: if the initial displacement vectors
satisfy `\mathbf{d}_p · \mathbf{d}_n ≤ 0`, the same holds at every iteration `k`. -/
theorem saddleSaddleIter_dotProduct_nonpos {dir : Fin 2 → ℝ} (hdir : dir ≠ 0)
    {g : ℝ → ℝ} {σp σn : ℝ} (hσ : σp ≤ σn)
    (hdot : sotomayorDispVec dir (g σp) ⬝ᵥ sotomayorDispVec dir (g σn) ≤ 0) (k : ℕ) :
    let ab := saddleSaddleIter g σp σn k
    sotomayorDispVec dir (g ab.1) ⬝ᵥ sotomayorDispVec dir (g ab.2) ≤ 0 := by
  have hsign : g σp * g σn ≤ 0 := (sotomayorDispVec_dotProduct_nonpos_iff hdir _ _).mp hdot
  have hinv := saddleSaddleIter_invariants hσ hsign k
  exact (sotomayorDispVec_dotProduct_nonpos_iff hdir _ _).mpr hinv.2.2.2.2.2

/-- Exact match between the normalized bisection test and Algorithm 1's dot-product test
`\mathbf{d}_p · \mathbf{d}_c > 0` whenever both displacements are nonzero. -/
theorem saddleSaddleIter_test_iff_dotProduct_pos {dir : Fin 2 → ℝ} (hdir : dir ≠ 0)
    {g : ℝ → ℝ} {σp σn : ℝ} (hσ : σp ≤ σn) (hsign : g σp * g σn ≤ 0) (k : ℕ)
    (hpa : g (saddleSaddleIter g σp σn k).1 ≠ 0)
    (hm : g (saddleSaddleMid g σp σn k) ≠ 0) :
    0 ≤ normalizedDisp g σp σn (saddleSaddleMid g σp σn k) ↔
      0 < sotomayorDispVec dir (g (saddleSaddleIter g σp σn k).1) ⬝ᵥ
        sotomayorDispVec dir (g (saddleSaddleMid g σp σn k)) := by
  have hinv := saddleSaddleIter_invariants hσ hsign k
  have ha_pos : 0 < normalizedDisp g σp σn (saddleSaddleIter g σp σn k).1 :=
    lt_of_le_of_ne hinv.2.2.2.1 (Ne.symm ((normalizedDisp_eq_zero_iff g σp σn _).not.mpr hpa))
  have hm_ne : normalizedDisp g σp σn (saddleSaddleMid g σp σn k) ≠ 0 :=
    (normalizedDisp_eq_zero_iff g σp σn _).not.mpr hm
  rw [sotomayorDispVec_dotProduct_pos_iff hdir, ← normalizedDisp_mul_eq g σp σn]
  constructor
  · intro hge
    exact mul_pos ha_pos (lt_of_le_of_ne hge (Ne.symm hm_ne))
  · intro hmul
    exact ((mul_pos_iff_of_pos_left ha_pos).mp hmul).le

/-- Existence of a connecting zero `σ* ∈ [σ_p^{(k)}, σ_n^{(k)}]` and midpoint error bound
`|σ* - σ_c^{(k)}| ≤ (σn - σp) / 2 ^ (k + 1)` under continuity of `g` on `[σp, σn]`. -/
theorem saddleSaddleIter_exists_zero {g : ℝ → ℝ} {σp σn : ℝ} (hσ : σp ≤ σn)
    (hsign : g σp * g σn ≤ 0) (hcont : ContinuousOn g (Set.Icc σp σn)) (k : ℕ) :
    ∃ σStar ∈ Set.Icc (saddleSaddleIter g σp σn k).1 (saddleSaddleIter g σp σn k).2,
      g σStar = 0 ∧
      |σStar - saddleSaddleMid g σp σn k| ≤ (σn - σp) / (2 : ℝ) ^ (k + 1) := by
  obtain ⟨ha, hab, hb, hga, hgb, _⟩ := saddleSaddleIter_invariants hσ hsign k
  have hcont_norm :
      ContinuousOn (normalizedDisp g σp σn)
        (Set.Icc (saddleSaddleIter g σp σn k).1 (saddleSaddleIter g σp σn k).2) :=
    (continuousOn_normalizedDisp hcont σp σn).mono (Set.Icc_subset_Icc ha hb)
  obtain ⟨σStar, hmem, hzero⟩ := intermediate_value_Icc' hab hcont_norm ⟨hgb, hga⟩
  have hlen := saddleSaddleIter_length g σp σn k
  refine ⟨σStar, hmem, (normalizedDisp_eq_zero_iff g σp σn σStar).mp hzero, ?_⟩
  rw [saddleSaddleMid_apply, abs_le, pow_succ]
  have hhalf :
      ((saddleSaddleIter g σp σn k).2 - (saddleSaddleIter g σp σn k).1) / 2 =
        (σn - σp) / ((2 : ℝ) ^ k * 2) := by
    rw [hlen, div_div]
  constructor <;> linarith [hmem.1, hmem.2, hhalf]

private lemma exists_two_pow_ge (x : ℝ) : ∃ k : ℕ, x ≤ (2 : ℝ) ^ k := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  refine ⟨k, le_trans hk.le ?_⟩
  exact_mod_cast (Nat.lt_two_pow_self (n := k)).le

/-- Speed-tolerance bound and finite-step termination for Algorithm 1: whenever
`(σn - σp) / δ ≤ 2 ^ k`, the `k`-th speed bracket has width `≤ δ` and contains a zero within
`δ / 2` of the midpoint; moreover, such a step `k` always exists. -/
theorem saddleSaddleIter_termination {g : ℝ → ℝ} {σp σn δ : ℝ} (hσ : σp ≤ σn) (hδ : 0 < δ)
    (hsign : g σp * g σn ≤ 0) (hcont : ContinuousOn g (Set.Icc σp σn)) :
    (∀ k : ℕ, (σn - σp) / δ ≤ (2 : ℝ) ^ k →
      (saddleSaddleIter g σp σn k).2 - (saddleSaddleIter g σp σn k).1 ≤ δ ∧
      ∃ σStar ∈ Set.Icc (saddleSaddleIter g σp σn k).1 (saddleSaddleIter g σp σn k).2,
        g σStar = 0 ∧ |σStar - saddleSaddleMid g σp σn k| ≤ δ / 2) ∧
    ∃ k : ℕ, (σn - σp) / δ ≤ (2 : ℝ) ^ k := by
  refine ⟨fun k hk ↦ ?_, exists_two_pow_ge ((σn - σp) / δ)⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hwidth : (σn - σp) / (2 : ℝ) ^ k ≤ δ := by
    rw [div_le_iff₀ hpow]
    have hmul := mul_le_mul_of_nonneg_left hk hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at hmul
    linarith
  obtain ⟨σStar, hmem, hzero, herr⟩ := saddleSaddleIter_exists_zero hσ hsign hcont k
  refine ⟨(saddleSaddleIter_length g σp σn k).trans_le hwidth, σStar, hmem, hzero, ?_⟩
  calc
    |σStar - saddleSaddleMid g σp σn k| ≤ (σn - σp) / (2 : ℝ) ^ (k + 1) := herr
    _ = ((σn - σp) / (2 : ℝ) ^ k) / 2 := by rw [pow_succ, div_div]
    _ ≤ δ / 2 := by linarith

/-- Finite-step termination of Algorithm 1's speed bracket width and vector stopping criterion
`\max\{\|\mathbf{d}_p\|, \|\mathbf{d}_n\|\} \le \delta` under continuity of `g` on `[σp, σn]`. -/
theorem saddleSaddleIter_dispVec_termination (dir : Fin 2 → ℝ) {g : ℝ → ℝ} {σp σn δ : ℝ}
    (hσ : σp ≤ σn) (hδ : 0 < δ) (hsign : g σp * g σn ≤ 0)
    (hcont : ContinuousOn g (Set.Icc σp σn)) :
    ∃ k : ℕ,
      let ab := saddleSaddleIter g σp σn k
      ab.2 - ab.1 ≤ δ ∧
      max ‖sotomayorDispVec dir (g ab.1)‖ ‖sotomayorDispVec dir (g ab.2)‖ ≤ δ := by
  have hunif : UniformContinuousOn g (Set.Icc σp σn) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  have hden : 0 < ‖dir‖ + 1 := by linarith [norm_nonneg dir]
  have hε : 0 < δ / (‖dir‖ + 1) := div_pos hδ hden
  obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp hunif (δ / (‖dir‖ + 1)) hε
  let m := min δ (η / 2)
  have hm : 0 < m := lt_min hδ (half_pos hη)
  obtain ⟨k, hk⟩ := exists_two_pow_ge ((σn - σp) / m)
  refine ⟨k, ?_⟩
  obtain ⟨ha, hab, hb, _, _, _⟩ := saddleSaddleIter_invariants hσ hsign k
  obtain ⟨σStar, hmem, hzero, _⟩ := saddleSaddleIter_exists_zero hσ hsign hcont k
  have hle_m : (σn - σp) / (2 : ℝ) ^ k ≤ m := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ hpow]
    have hmul := mul_le_mul_of_nonneg_left hk hm.le
    rw [mul_div_cancel₀ _ hm.ne'] at hmul
    linarith
  have hwidth_le : (saddleSaddleIter g σp σn k).2 - (saddleSaddleIter g σp σn k).1 ≤ δ :=
    (saddleSaddleIter_length g σp σn k).trans_le (hle_m.trans (min_le_left _ _))
  have hwidth_lt : (saddleSaddleIter g σp σn k).2 - (saddleSaddleIter g σp σn k).1 < η := by
    rw [saddleSaddleIter_length]
    linarith [hle_m.trans (min_le_right δ (η / 2))]
  have hStar_mem : σStar ∈ Set.Icc σp σn := Set.Icc_subset_Icc ha hb hmem
  have hbound : ∀ t ∈ Set.Icc (saddleSaddleIter g σp σn k).1 (saddleSaddleIter g σp σn k).2,
      ‖sotomayorDispVec dir (g t)‖ ≤ δ := by
    intro t ht
    have ht_mem : t ∈ Set.Icc σp σn := Set.Icc_subset_Icc ha hb ht
    have hdist : dist t σStar < η := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hmem.1, hmem.2]
    have hg_lt : |g t| < δ / (‖dir‖ + 1) := by
      simpa [Real.dist_eq, hzero] using hη_spec t ht_mem σStar hStar_mem hdist
    rw [norm_sotomayorDispVec]
    calc
      |g t| * ‖dir‖ ≤ (δ / (‖dir‖ + 1)) * ‖dir‖ :=
        mul_le_mul_of_nonneg_right hg_lt.le (norm_nonneg dir)
      _ ≤ (δ / (‖dir‖ + 1)) * (‖dir‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = δ := div_mul_cancel₀ δ hden.ne'
  exact ⟨hwidth_le, max_le (hbound _ ⟨le_rfl, hab⟩) (hbound _ ⟨hab, le_rfl⟩)⟩

/-- A Hugoniot arc `Uplus : ℝ → Fin 2 → ℝ` parameterized by shock speed `σ ∈ [σp, σn]` for a
fixed left state `Uminus` and diffusion matrix `B`: every point lies in `satTriangle \ {Uminus}`,
satisfies Rankine–Hugoniot for `coreyFlux`, and is a planar saddle of the rescaled
traveling-wave linearization `linearizedRescaledField μw μo μg B σ (Uplus σ)`. -/
def IsHugoniotSaddleBranch (μw μo μg σp σn : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (Uminus : Fin 2 → ℝ)
    (Uplus : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ σ ∈ Set.Icc σp σn,
    Uplus σ ∈ satTriangle ∧
    Uplus σ ≠ Uminus ∧
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus (Uplus σ) ∧
    IsPlanarSaddle (linearizedRescaledField μw μo μg B σ (Uplus σ))

/-- Definitional characterization of `IsHugoniotSaddleBranch`. -/
@[simp] lemma isHugoniotSaddleBranch_iff {μw μo μg σp σn : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {Uminus : Fin 2 → ℝ}
    {Uplus : ℝ → Fin 2 → ℝ} :
    IsHugoniotSaddleBranch μw μo μg σp σn B Uminus Uplus ↔
      ∀ σ ∈ Set.Icc σp σn,
        Uplus σ ∈ satTriangle ∧
        Uplus σ ≠ Uminus ∧
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus (Uplus σ) ∧
        IsPlanarSaddle (linearizedRescaledField μw μo μg B σ (Uplus σ)) := (Iff.rfl)

/-- For positive viscosities `μw, μo, μg > 0` and positive-determinant viscosity `B`, any arc of
crossing discontinuities in `satTriangle` forms a Hugoniot saddle branch for `\eqref{V9}`. -/
theorem isHugoniotSaddleBranch_of_isCrossingDiscontinuity {μw μo μg σp σn : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {Uminus : Fin 2 → ℝ}
    {Uplus : ℝ → Fin 2 → ℝ}
    (hBm : 0 < (B Uminus).det)
    (hBp : ∀ σ ∈ Set.Icc σp σn, 0 < (B (Uplus σ)).det)
    (hcross : ∀ σ ∈ Set.Icc σp σn,
      Uplus σ ∈ satTriangle ∧ IsCrossingDiscontinuity μw μo μg σ Uminus (Uplus σ)) :
    IsHugoniotSaddleBranch μw μo μg σp σn B Uminus Uplus := by
  intro σ hσ
  obtain ⟨hmem, hc⟩ := hcross σ hσ
  have hsad := (crossing_saddles_of_det_pos hμw hμo hμg hBm (hBp σ hσ) hc).2
  rw [isCrossingDiscontinuity_iff] at hc
  exact ⟨hmem, hc.1.symm, hc.2.1, hsad⟩

/-- Specialization of `isHugoniotSaddleBranch_of_isCrossingDiscontinuity` to identity viscosity
`B = I`. -/
theorem isHugoniotSaddleBranch_id_of_isCrossingDiscontinuity {μw μo μg σp σn : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) {Uminus : Fin 2 → ℝ}
    {Uplus : ℝ → Fin 2 → ℝ}
    (hcross : ∀ σ ∈ Set.Icc σp σn,
      Uplus σ ∈ satTriangle ∧ IsCrossingDiscontinuity μw μo μg σ Uminus (Uplus σ)) :
    IsHugoniotSaddleBranch μw μo μg σp σn (fun _ ↦ 1) Uminus Uplus :=
  isHugoniotSaddleBranch_of_isCrossingDiscontinuity hμw hμo hμg
    (by simp) (fun _ _ ↦ by simp) hcross

/-- End-to-end correctness of Algorithm 1 along a Hugoniot saddle branch: every midpoint state
`U⁺(σ_c^{(k)})` is a distinct saddle equilibrium in `hugoniotLocus`, there exists a
zero-displacement connecting speed `σ* ∈ [σp, σn]` approximated to `(σn - σp) / 2 ^ (k + 1)`, and
for any `δ > 0` both the speed bracket width and the vector stopping criterion fall below `δ` in
finitely many steps. -/
theorem saddleSaddleAlg_correct {μw μo μg σp σn δ : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {Uminus dir : Fin 2 → ℝ}
    {Uplus : ℝ → Fin 2 → ℝ} {g : ℝ → ℝ}
    (hσ : σp ≤ σn) (hδ : 0 < δ) (hdir : dir ≠ 0)
    (hbranch : IsHugoniotSaddleBranch μw μo μg σp σn B Uminus Uplus)
    (hdot : sotomayorDispVec dir (g σp) ⬝ᵥ sotomayorDispVec dir (g σn) ≤ 0)
    (hcont : ContinuousOn g (Set.Icc σp σn)) :
    (∀ k : ℕ,
      let σc := saddleSaddleMid g σp σn k
      Uplus σc ∈ hugoniotLocus μw μo μg Uminus ∧
      Uplus σc ≠ Uminus ∧
      rescaledViscousField (coreyFlux μw μo μg) B Uminus σc (Uplus σc) = 0 ∧
      IsPlanarSaddle (linearizedRescaledField μw μo μg B σc (Uplus σc))) ∧
    (∃ σStar ∈ Set.Icc σp σn,
      g σStar = 0 ∧
      Uplus σStar ∈ hugoniotLocus μw μo μg Uminus ∧
      Uplus σStar ≠ Uminus ∧
      IsPlanarSaddle (linearizedRescaledField μw μo μg B σStar (Uplus σStar)) ∧
      ∀ k : ℕ,
        ∃ σk ∈ Set.Icc (saddleSaddleIter g σp σn k).1 (saddleSaddleIter g σp σn k).2,
          g σk = 0 ∧ |σk - saddleSaddleMid g σp σn k| ≤ (σn - σp) / (2 : ℝ) ^ (k + 1)) ∧
    (∃ k : ℕ,
      let ab := saddleSaddleIter g σp σn k
      ab.2 - ab.1 ≤ δ ∧
      max ‖sotomayorDispVec dir (g ab.1)‖ ‖sotomayorDispVec dir (g ab.2)‖ ≤ δ) := by
  have hsign : g σp * g σn ≤ 0 := (sotomayorDispVec_dotProduct_nonpos_iff hdir _ _).mp hdot
  refine ⟨?_, ?_, saddleSaddleIter_dispVec_termination dir hσ hδ hsign hcont⟩
  · intro k
    obtain ⟨ha, hab, hb, _, _, _⟩ := saddleSaddleIter_invariants hσ hsign k
    have hmid_mem : saddleSaddleMid g σp σn k ∈ Set.Icc σp σn := by
      rw [saddleSaddleMid_apply]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hmem, hne, hRH, hsad⟩ := hbranch _ hmid_mem
    have heq := (equilibrium_of_satisfiesRankineHugoniot (coreyFlux μw μo μg) B hRH).2
    exact ⟨mem_hugoniotLocus_iff.mpr ⟨hmem, saddleSaddleMid g σp σn k, hRH⟩, hne, heq, hsad⟩
  · obtain ⟨σStar, hmem0, hzero0, _⟩ := saddleSaddleIter_exists_zero hσ hsign hcont 0
    rw [saddleSaddleIter_zero] at hmem0
    obtain ⟨hmemU, hne, hRH, hsad⟩ := hbranch σStar hmem0
    exact ⟨σStar, hmem0, hzero0, mem_hugoniotLocus_iff.mpr ⟨hmemU, σStar, hRH⟩, hne, hsad,
      fun k ↦ saddleSaddleIter_exists_zero hσ hsign hcont k⟩

end Algorithm1

/-! ### 3. Algorithm 2: Undercompressive Boundary Point along a State Segment -/

section Algorithm2

/-- Affine parametrization `t ↦ (1 - t) • U_L⁻ + t • U_L⁺` of the state segment `[U_L⁻, U_L⁺]`
used in Algorithms 2 and 3. -/
def boundarySegmentState (UminusL UplusL : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  (1 - t) • UminusL + t • UplusL

/-- Definitional unfolding of `boundarySegmentState`. -/
lemma boundarySegmentState_def :
    boundarySegmentState = fun UminusL UplusL t ↦ (1 - t) • UminusL + t • UplusL := (rfl)

/-- Pointwise evaluation of `boundarySegmentState`. -/
lemma boundarySegmentState_apply (UminusL UplusL : Fin 2 → ℝ) (t : ℝ) :
    boundarySegmentState UminusL UplusL t = (1 - t) • UminusL + t • UplusL := (rfl)

/-- Left endpoint evaluation `t = 0` of `boundarySegmentState`. -/
@[simp] lemma boundarySegmentState_zero (UminusL UplusL : Fin 2 → ℝ) :
    boundarySegmentState UminusL UplusL 0 = UminusL := by
  simp [boundarySegmentState_apply]

/-- Right endpoint evaluation `t = 1` of `boundarySegmentState`. -/
@[simp] lemma boundarySegmentState_one (UminusL UplusL : Fin 2 → ℝ) :
    boundarySegmentState UminusL UplusL 1 = UplusL := by
  simp [boundarySegmentState_apply]

/-- Difference of two states along `boundarySegmentState`. -/
theorem boundarySegmentState_sub (UminusL UplusL : Fin 2 → ℝ) (a b : ℝ) :
    boundarySegmentState UminusL UplusL b - boundarySegmentState UminusL UplusL a =
      (b - a) • (UplusL - UminusL) := by
  ext i
  simp only [boundarySegmentState_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Distance between two states along `boundarySegmentState`. -/
theorem norm_boundarySegmentState_sub (UminusL UplusL : Fin 2 → ℝ) (a b : ℝ) :
    ‖boundarySegmentState UminusL UplusL b - boundarySegmentState UminusL UplusL a‖ =
      |b - a| * ‖UplusL - UminusL‖ := by
  rw [boundarySegmentState_sub, norm_smul, Real.norm_eq_abs]

/-- Midpoint identity matching line 2 of Algorithms 2 and 3:
`U((a + b) / 2) = U(a) + (1 / 2) • (U(b) - U(a))`. -/
theorem boundarySegmentState_midpoint (UminusL UplusL : Fin 2 → ℝ) (a b : ℝ) :
    boundarySegmentState UminusL UplusL ((a + b) / 2) =
      boundarySegmentState UminusL UplusL a +
        (1 / 2 : ℝ) •
          (boundarySegmentState UminusL UplusL b - boundarySegmentState UminusL UplusL a) := by
  ext i
  simp only [boundarySegmentState_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every parameter `t ∈ [0, 1]` yields a state in `stateSegment UminusL UplusL`. -/
theorem boundarySegmentState_mem_stateSegment (UminusL UplusL : Fin 2 → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    boundarySegmentState UminusL UplusL t ∈ stateSegment UminusL UplusL := by
  rw [stateSegment_def]
  exact ⟨t, ht, by ext i; simp [boundarySegmentState_apply]⟩

/-- Continuity of the segment parametrization `t ↦ boundarySegmentState UminusL UplusL t`. -/
theorem continuous_boundarySegmentState (UminusL UplusL : Fin 2 → ℝ) :
    Continuous (boundarySegmentState UminusL UplusL) := by
  have hfun : boundarySegmentState UminusL UplusL = fun t ↦ (1 - t) • UminusL + t • UplusL :=
    funext (boundarySegmentState_apply UminusL UplusL)
  rw [hfun]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- Signed indicator on `[0, 1]` for Algorithm 2: `+1` when the state along
`[U_L⁻, U_L⁺]` admits a saddle-to-saddle connection (`hasSS`), and `-1` otherwise. -/
def boundaryBisectIndicator (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    (t : ℝ) : ℝ :=
  @ite _ (hasSS (boundarySegmentState UminusL UplusL t)) (Classical.propDecidable _) 1 (-1)

/-- Definitional unfolding of `boundaryBisectIndicator`. -/
lemma boundaryBisectIndicator_def :
    boundaryBisectIndicator = fun hasSS UminusL UplusL t ↦
      @ite _ (hasSS (boundarySegmentState UminusL UplusL t)) (Classical.propDecidable _) 1 (-1) :=
  (rfl)

/-- Pointwise evaluation of `boundaryBisectIndicator`. -/
lemma boundaryBisectIndicator_apply (hasSS : (Fin 2 → ℝ) → Prop)
    (UminusL UplusL : Fin 2 → ℝ) (t : ℝ) :
    boundaryBisectIndicator hasSS UminusL UplusL t =
      @ite _ (hasSS (boundarySegmentState UminusL UplusL t)) (Classical.propDecidable _) 1 (-1) :=
  (rfl)

/-- Nonnegativity of `boundaryBisectIndicator` characterizes `hasSS`. -/
@[simp] theorem boundaryBisectIndicator_nonneg_iff (hasSS : (Fin 2 → ℝ) → Prop)
    (UminusL UplusL : Fin 2 → ℝ) (t : ℝ) :
    0 ≤ boundaryBisectIndicator hasSS UminusL UplusL t ↔
      hasSS (boundarySegmentState UminusL UplusL t) := by
  rw [boundaryBisectIndicator_apply]
  split_ifs with h
  · exact iff_of_true (by norm_num) h
  · exact iff_of_false (by norm_num) h

/-- Nonpositivity of `boundaryBisectIndicator` characterizes `¬ hasSS`. -/
@[simp] theorem boundaryBisectIndicator_nonpos_iff (hasSS : (Fin 2 → ℝ) → Prop)
    (UminusL UplusL : Fin 2 → ℝ) (t : ℝ) :
    boundaryBisectIndicator hasSS UminusL UplusL t ≤ 0 ↔
      ¬ hasSS (boundarySegmentState UminusL UplusL t) := by
  rw [boundaryBisectIndicator_apply]
  split_ifs with h
  · exact iff_of_false (by norm_num) (not_not.mpr h)
  · exact iff_of_true (by norm_num) h

/-- `k`-th parameter bracket `(a_k, b_k) ⊆ [0, 1]` of Algorithm 2, built on
`NumericalAnalysis.bisectionInterval`. -/
def boundaryBisectInterval (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    (k : ℕ) : ℝ × ℝ :=
  NumericalAnalysis.bisectionInterval (boundaryBisectIndicator hasSS UminusL UplusL) 0 1 k

/-- Definitional unfolding of `boundaryBisectInterval`. -/
lemma boundaryBisectInterval_def :
    boundaryBisectInterval = fun hasSS UminusL UplusL k ↦
      NumericalAnalysis.bisectionInterval (boundaryBisectIndicator hasSS UminusL UplusL) 0 1 k :=
  (rfl)

/-- Initial parameter bracket `(0, 1)` of Algorithm 2. -/
@[simp] lemma boundaryBisectInterval_zero (hasSS : (Fin 2 → ℝ) → Prop)
    (UminusL UplusL : Fin 2 → ℝ) :
    boundaryBisectInterval hasSS UminusL UplusL 0 = (0, 1) :=
  NumericalAnalysis.bisectionInterval_zero _ _ _

/-- Recursive step of Algorithm 2 on `[0, 1]`. -/
lemma boundaryBisectInterval_succ (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    (k : ℕ) :
    boundaryBisectInterval hasSS UminusL UplusL (k + 1) =
      let ab := boundaryBisectInterval hasSS UminusL UplusL k
      let m := (ab.1 + ab.2) / 2
      if 0 ≤ boundaryBisectIndicator hasSS UminusL UplusL m then (m, ab.2) else (ab.1, m) :=
  NumericalAnalysis.bisectionInterval_succ _ _ _ _

/-- `k`-th midpoint parameter `m_k = (a_k + b_k) / 2` of Algorithm 2. -/
def boundaryBisectMidpoint (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    (k : ℕ) : ℝ :=
  NumericalAnalysis.bisectionMidpoint (boundaryBisectIndicator hasSS UminusL UplusL) 0 1 k

/-- Explicit midpoint formula for `boundaryBisectMidpoint`. -/
@[simp] lemma boundaryBisectMidpoint_apply (hasSS : (Fin 2 → ℝ) → Prop)
    (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) :
    boundaryBisectMidpoint hasSS UminusL UplusL k =
      ((boundaryBisectInterval hasSS UminusL UplusL k).1 +
        (boundaryBisectInterval hasSS UminusL UplusL k).2) / 2 :=
  NumericalAnalysis.bisectionMidpoint_apply _ _ _ _

/-- Left bracket state `U_{L, k}^-` of Algorithm 2. -/
def boundaryBisectLeftState (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    (k : ℕ) : Fin 2 → ℝ :=
  boundarySegmentState UminusL UplusL (boundaryBisectInterval hasSS UminusL UplusL k).1

/-- Right bracket state `U_{L, k}^+` of Algorithm 2. -/
def boundaryBisectRightState (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    (k : ℕ) : Fin 2 → ℝ :=
  boundarySegmentState UminusL UplusL (boundaryBisectInterval hasSS UminusL UplusL k).2

/-- Midpoint state `U_{L, k}` of Algorithm 2. -/
def boundaryBisectMidState (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    (k : ℕ) : Fin 2 → ℝ :=
  boundarySegmentState UminusL UplusL (boundaryBisectMidpoint hasSS UminusL UplusL k)

/-- Pointwise evaluation of `boundaryBisectLeftState`. -/
@[simp] lemma boundaryBisectLeftState_apply (hasSS : (Fin 2 → ℝ) → Prop)
    (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) :
    boundaryBisectLeftState hasSS UminusL UplusL k =
      boundarySegmentState UminusL UplusL (boundaryBisectInterval hasSS UminusL UplusL k).1 :=
  (rfl)

/-- Pointwise evaluation of `boundaryBisectRightState`. -/
@[simp] lemma boundaryBisectRightState_apply (hasSS : (Fin 2 → ℝ) → Prop)
    (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) :
    boundaryBisectRightState hasSS UminusL UplusL k =
      boundarySegmentState UminusL UplusL (boundaryBisectInterval hasSS UminusL UplusL k).2 :=
  (rfl)

/-- Pointwise evaluation of `boundaryBisectMidState`. -/
@[simp] lemma boundaryBisectMidState_apply (hasSS : (Fin 2 → ℝ) → Prop)
    (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) :
    boundaryBisectMidState hasSS UminusL UplusL k =
      boundarySegmentState UminusL UplusL (boundaryBisectMidpoint hasSS UminusL UplusL k) :=
  (rfl)

/-- Exact parameter bracket length `b_k - a_k = 1 / 2 ^ k` of Algorithm 2. -/
theorem boundaryBisectInterval_length (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    (k : ℕ) :
    (boundaryBisectInterval hasSS UminusL UplusL k).2 -
        (boundaryBisectInterval hasSS UminusL UplusL k).1 =
      1 / (2 : ℝ) ^ k := by
  rw [boundaryBisectInterval_def]
  simpa only [sub_zero] using
    NumericalAnalysis.bisectionInterval_length
      (boundaryBisectIndicator hasSS UminusL UplusL) 0 1 k

/-- Invariant of Algorithm 2: when `hasSS UminusL` and `¬ hasSS UplusL`, every step `k`
preserves `0 ≤ a_k ≤ b_k ≤ 1`, `hasSS U_{L, k}^-`, and `¬ hasSS U_{L, k}^+`. -/
theorem boundaryBisectInterval_invariants {hasSS : (Fin 2 → ℝ) → Prop}
    {UminusL UplusL : Fin 2 → ℝ} (hL : hasSS UminusL) (hR : ¬ hasSS UplusL) (k : ℕ) :
    let ab := boundaryBisectInterval hasSS UminusL UplusL k
    0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 1 ∧
      hasSS (boundaryBisectLeftState hasSS UminusL UplusL k) ∧
      ¬ hasSS (boundaryBisectRightState hasSS UminusL UplusL k) := by
  induction k with
  | zero =>
    simp [boundaryBisectLeftState_apply, boundaryBisectRightState_apply, hL, hR]
  | succ k ih =>
    obtain ⟨h0, hab, h1, hleft, hright⟩ := ih
    rw [boundaryBisectLeftState_apply, boundaryBisectRightState_apply,
      boundaryBisectInterval_succ]
    dsimp only
    split_ifs with hm
    · exact ⟨by linarith, by linarith, h1,
        (boundaryBisectIndicator_nonneg_iff hasSS UminusL UplusL _).mp hm, hright⟩
    · have hm' : ¬ hasSS (boundarySegmentState UminusL UplusL
          (((boundaryBisectInterval hasSS UminusL UplusL k).1 +
            (boundaryBisectInterval hasSS UminusL UplusL k).2) / 2)) :=
        (boundaryBisectIndicator_nonneg_iff hasSS UminusL UplusL _).not.mp hm
      exact ⟨h0, by linarith, by linarith, hleft, hm'⟩

/-- Exact state-space bracket norm `‖U_{L, k}^+ - U_{L, k}^-‖ = ‖U_L^+ - U_L^-‖ / 2 ^ k`. -/
theorem norm_boundaryBisect_sub (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    (k : ℕ) :
    ‖boundaryBisectRightState hasSS UminusL UplusL k -
        boundaryBisectLeftState hasSS UminusL UplusL k‖ =
      ‖UplusL - UminusL‖ / (2 : ℝ) ^ k := by
  rw [boundaryBisectRightState_apply, boundaryBisectLeftState_apply,
    norm_boundarySegmentState_sub, boundaryBisectInterval_length,
    abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]

/-- Midpoint update identity matching lines 2 and 9 of Algorithm 2. -/
theorem boundaryBisectMidState_eq_avg (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    (k : ℕ) :
    boundaryBisectMidState hasSS UminusL UplusL k =
      boundaryBisectLeftState hasSS UminusL UplusL k +
        (1 / 2 : ℝ) •
          (boundaryBisectRightState hasSS UminusL UplusL k -
            boundaryBisectLeftState hasSS UminusL UplusL k) := by
  simpa only [boundaryBisectMidState_apply, boundaryBisectMidpoint_apply,
    boundaryBisectLeftState_apply, boundaryBisectRightState_apply] using
    boundarySegmentState_midpoint UminusL UplusL
      (boundaryBisectInterval hasSS UminusL UplusL k).1
      (boundaryBisectInterval hasSS UminusL UplusL k).2

/-- All Algorithm 2 iterates remain inside the saturation triangle `satTriangle` whenever both
initial endpoints belong to `satTriangle`. -/
theorem boundaryBisect_mem_satTriangle {hasSS : (Fin 2 → ℝ) → Prop}
    {UminusL UplusL : Fin 2 → ℝ} (hL : hasSS UminusL) (hR : ¬ hasSS UplusL)
    (hUminus : UminusL ∈ satTriangle) (hUplus : UplusL ∈ satTriangle) (k : ℕ) :
    boundaryBisectLeftState hasSS UminusL UplusL k ∈ satTriangle ∧
      boundaryBisectRightState hasSS UminusL UplusL k ∈ satTriangle ∧
      boundaryBisectMidState hasSS UminusL UplusL k ∈ satTriangle := by
  obtain ⟨h0, hab, h1, _, _⟩ := boundaryBisectInterval_invariants hL hR k
  have hsub := stateSegment_subset_satTriangle hUminus hUplus
  refine ⟨hsub (boundarySegmentState_mem_stateSegment UminusL UplusL ⟨h0, hab.trans h1⟩),
    hsub (boundarySegmentState_mem_stateSegment UminusL UplusL ⟨h0.trans hab, h1⟩),
    hsub (boundarySegmentState_mem_stateSegment UminusL UplusL ?_)⟩
  rw [boundaryBisectMidpoint_apply]
  exact ⟨by linarith, by linarith⟩

/-- Explicit step-count bound and finite-step termination for Algorithm 2's loop guard
`‖U_L^+ - U_L^-‖ > δ`. -/
theorem boundaryBisect_termination (hasSS : (Fin 2 → ℝ) → Prop) (UminusL UplusL : Fin 2 → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ k : ℕ, ‖UplusL - UminusL‖ / δ ≤ (2 : ℝ) ^ k →
      ‖boundaryBisectRightState hasSS UminusL UplusL k -
          boundaryBisectLeftState hasSS UminusL UplusL k‖ ≤ δ) ∧
    ∃ k : ℕ, ‖UplusL - UminusL‖ / δ ≤ (2 : ℝ) ^ k := by
  refine ⟨fun k hk ↦ ?_, exists_two_pow_ge (‖UplusL - UminusL‖ / δ)⟩
  rw [norm_boundaryBisect_sub]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hpow]
  have hmul := mul_le_mul_of_nonneg_left hk hδ.le
  rw [mul_div_cancel₀ _ hδ.ne'] at hmul
  linarith

/-- Convergence of Algorithm 2 to a topological boundary point `U* ∈ frontier {U | hasSS U}` on
`[U_L⁻, U_L⁺]`, with geometric error bound `‖U* - U_{L, k}‖ ≤ ‖U_L^+ - U_L^-‖ / 2 ^ (k + 1)`. -/
theorem boundaryBisect_exists_frontier {hasSS : (Fin 2 → ℝ) → Prop}
    {UminusL UplusL : Fin 2 → ℝ} (hL : hasSS UminusL) (hR : ¬ hasSS UplusL) :
    ∃ tStar ∈ Set.Icc (0 : ℝ) 1,
      boundarySegmentState UminusL UplusL tStar ∈ frontier {U | hasSS U} ∧
      ∀ k : ℕ,
        tStar ∈ Set.Icc (boundaryBisectInterval hasSS UminusL UplusL k).1
          (boundaryBisectInterval hasSS UminusL UplusL k).2 ∧
        ‖boundarySegmentState UminusL UplusL tStar -
            boundaryBisectMidState hasSS UminusL UplusL k‖ ≤
          ‖UplusL - UminusL‖ / (2 : ℝ) ^ (k + 1) := by
  let a : ℕ → ℝ := fun k ↦ (boundaryBisectInterval hasSS UminusL UplusL k).1
  let b : ℕ → ℝ := fun k ↦ (boundaryBisectInterval hasSS UminusL UplusL k).2
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k ↦ by
    obtain ⟨_, hab, _, _, _⟩ := boundaryBisectInterval_invariants hL hR k
    simp only [a, boundaryBisectInterval_succ]
    split_ifs <;> linarith
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨_, hab, _, _, _⟩ := boundaryBisectInterval_invariants hL hR k
    simp only [b, boundaryBisectInterval_succ]
    split_ifs <;> linarith
  have ha_bdd : BddAbove (Set.range a) := ⟨1, by
    rintro _ ⟨k, rfl⟩
    obtain ⟨_, hab, h1, _, _⟩ := boundaryBisectInterval_invariants hL hR k
    exact hab.trans h1⟩
  let tStar := ⨆ k, a k
  have ha_le : ∀ k, a k ≤ tStar := fun k ↦ le_ciSup ha_bdd k
  have ht_le_b : ∀ k, tStar ≤ b k := fun k ↦ ciSup_le fun j ↦ by
    rcases le_total j k with hjk | hkj
    · exact (ha_mono hjk).trans (boundaryBisectInterval_invariants hL hR k).2.1
    · exact (boundaryBisectInterval_invariants hL hR j).2.1.trans (hb_anti hkj)
  have ht_mem : tStar ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 := boundaryBisectInterval_invariants hL hR 0
    exact ⟨h0.1.trans (ha_le 0), (ht_le_b 0).trans h0.2.2.1⟩
  have hdiff_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have ha_tendsto : Tendsto a atTop (𝓝 tStar) :=
    tendsto_atTop_ciSup ha_mono ha_bdd
  have hb_tendsto : Tendsto b atTop (𝓝 tStar) := by
    have hsum : b = fun k ↦ a k + 1 / (2 : ℝ) ^ k := funext fun k ↦ by
      have hlen := boundaryBisectInterval_length hasSS UminusL UplusL k
      linarith
    rw [hsum]
    simpa using ha_tendsto.add hdiff_zero
  have hcont := (continuous_boundarySegmentState UminusL UplusL).continuousAt (x := tStar)
  have hU_left : Tendsto (boundaryBisectLeftState hasSS UminusL UplusL) atTop
      (𝓝 (boundarySegmentState UminusL UplusL tStar)) :=
    hcont.tendsto.comp ha_tendsto
  have hU_right : Tendsto (boundaryBisectRightState hasSS UminusL UplusL) atTop
      (𝓝 (boundarySegmentState UminusL UplusL tStar)) :=
    hcont.tendsto.comp hb_tendsto
  have hcl_in : boundarySegmentState UminusL UplusL tStar ∈ closure {U | hasSS U} :=
    mem_closure_of_tendsto hU_left
      (Eventually.of_forall fun k ↦ (boundaryBisectInterval_invariants hL hR k).2.2.2.1)
  have hcl_out : boundarySegmentState UminusL UplusL tStar ∈ closure ({U | hasSS U}ᶜ) :=
    mem_closure_of_tendsto hU_right
      (Eventually.of_forall fun k ↦ (boundaryBisectInterval_invariants hL hR k).2.2.2.2)
  have hfront : boundarySegmentState UminusL UplusL tStar ∈ frontier {U | hasSS U} := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hcl_in, hcl_out⟩
  refine ⟨tStar, ht_mem, hfront, fun k ↦ ⟨⟨ha_le k, ht_le_b k⟩, ?_⟩⟩
  rw [boundaryBisectMidState_apply, norm_boundarySegmentState_sub, boundaryBisectMidpoint_apply]
  have hlen := boundaryBisectInterval_length hasSS UminusL UplusL k
  have habs : |tStar - (a k + b k) / 2| ≤ 1 / (2 : ℝ) ^ (k + 1) := by
    rw [abs_le, pow_succ]
    have hhalf : (b k - a k) / 2 = 1 / ((2 : ℝ) ^ k * 2) := by
      rw [show b k - a k = 1 / (2 : ℝ) ^ k from hlen, div_div]
    constructor <;> linarith [ha_le k, ht_le_b k, hhalf]
  calc
    |tStar - (a k + b k) / 2| * ‖UplusL - UminusL‖
        ≤ (1 / (2 : ℝ) ^ (k + 1)) * ‖UplusL - UminusL‖ :=
      mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    _ = ‖UplusL - UminusL‖ / (2 : ℝ) ^ (k + 1) := by rw [one_div, inv_mul_eq_div]

/-- Specialization of Algorithm 2 to the undercompressive domain
`undercompressiveDomain μw μo μg B`: locates a topological boundary state
`U* ∈ frontier (undercompressiveDomain μw μo μg B)` along `[U_L⁻, U_L⁺]` to within any `δ > 0`. -/
theorem boundaryBisect_undercompressiveDomain {μw μo μg δ : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {UminusL UplusL : Fin 2 → ℝ} (hδ : 0 < δ)
    (hL : UminusL ∈ undercompressiveDomain μw μo μg B)
    (hR : UplusL ∉ undercompressiveDomain μw μo μg B) :
    let hasSS := fun U ↦ U ∈ undercompressiveDomain μw μo μg B
    (∀ k : ℕ,
      boundaryBisectLeftState hasSS UminusL UplusL k ∈ undercompressiveDomain μw μo μg B ∧
      boundaryBisectRightState hasSS UminusL UplusL k ∉ undercompressiveDomain μw μo μg B) ∧
    (∃ tStar ∈ Set.Icc (0 : ℝ) 1,
      boundarySegmentState UminusL UplusL tStar ∈ frontier (undercompressiveDomain μw μo μg B)) ∧
    (∃ k : ℕ,
      ‖boundaryBisectRightState hasSS UminusL UplusL k -
          boundaryBisectLeftState hasSS UminusL UplusL k‖ ≤ δ) := by
  intro hasSS
  obtain ⟨tStar, ht, hfr, _⟩ := boundaryBisect_exists_frontier (hasSS := hasSS) hL hR
  obtain ⟨hbound, k, hk⟩ := boundaryBisect_termination hasSS UminusL UplusL hδ
  refine ⟨fun k ↦ ?_, ⟨tStar, ht, hfr⟩, ⟨k, hbound k hk⟩⟩
  have hinv := boundaryBisectInterval_invariants (hasSS := hasSS) hL hR k
  exact ⟨hinv.2.2.2.1, hinv.2.2.2.2⟩

end Algorithm2

/-! ### 4. Algorithm 3: Saddle-to-Saddle-Node Connection in Two Dimensions -/

section Algorithm3

/-- `k`-th parameter bracket `(t_a^{(k)}, t_b^{(k)}) ⊆ [0, 1]` of Algorithm 3
for a signed Sotomayor displacement `dSSN : ℝ → ℝ` along `[U_L⁻, U_L⁺]`, reusing
`saddleSaddleIter`. -/
def ssnBisectInterval (dSSN : ℝ → ℝ) (k : ℕ) : ℝ × ℝ :=
  saddleSaddleIter dSSN 0 1 k

/-- Definitional unfolding of `ssnBisectInterval`. -/
lemma ssnBisectInterval_def :
    ssnBisectInterval = fun dSSN k ↦ saddleSaddleIter dSSN 0 1 k := (rfl)

/-- Initial parameter bracket `(0, 1)` of Algorithm 3. -/
@[simp] lemma ssnBisectInterval_zero (dSSN : ℝ → ℝ) :
    ssnBisectInterval dSSN 0 = (0, 1) :=
  saddleSaddleIter_zero dSSN 0 1

/-- `k`-th midpoint parameter `t_c^{(k)} = (t_a^{(k)} + t_b^{(k)}) / 2` of Algorithm 3. -/
def ssnBisectMidpoint (dSSN : ℝ → ℝ) (k : ℕ) : ℝ :=
  saddleSaddleMid dSSN 0 1 k

/-- Explicit midpoint formula for `ssnBisectMidpoint`. -/
@[simp] lemma ssnBisectMidpoint_apply (dSSN : ℝ → ℝ) (k : ℕ) :
    ssnBisectMidpoint dSSN k =
      ((ssnBisectInterval dSSN k).1 + (ssnBisectInterval dSSN k).2) / 2 :=
  saddleSaddleMid_apply dSSN 0 1 k

/-- Left bracket state `U_{L, k}^-` of Algorithm 3 along `[U_L⁻, U_L⁺]`. -/
def ssnBisectLeftState (dSSN : ℝ → ℝ) (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  boundarySegmentState UminusL UplusL (ssnBisectInterval dSSN k).1

/-- Right bracket state `U_{L, k}^+` of Algorithm 3 along `[U_L⁻, U_L⁺]`. -/
def ssnBisectRightState (dSSN : ℝ → ℝ) (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  boundarySegmentState UminusL UplusL (ssnBisectInterval dSSN k).2

/-- Midpoint state `U_{L, k}` of Algorithm 3 along `[U_L⁻, U_L⁺]`. -/
def ssnBisectMidState (dSSN : ℝ → ℝ) (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  boundarySegmentState UminusL UplusL (ssnBisectMidpoint dSSN k)

/-- Pointwise evaluation of `ssnBisectLeftState`. -/
@[simp] lemma ssnBisectLeftState_apply (dSSN : ℝ → ℝ) (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) :
    ssnBisectLeftState dSSN UminusL UplusL k =
      boundarySegmentState UminusL UplusL (ssnBisectInterval dSSN k).1 := (rfl)

/-- Pointwise evaluation of `ssnBisectRightState`. -/
@[simp] lemma ssnBisectRightState_apply (dSSN : ℝ → ℝ) (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) :
    ssnBisectRightState dSSN UminusL UplusL k =
      boundarySegmentState UminusL UplusL (ssnBisectInterval dSSN k).2 := (rfl)

/-- Pointwise evaluation of `ssnBisectMidState`. -/
@[simp] lemma ssnBisectMidState_apply (dSSN : ℝ → ℝ) (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) :
    ssnBisectMidState dSSN UminusL UplusL k =
      boundarySegmentState UminusL UplusL (ssnBisectMidpoint dSSN k) := (rfl)

/-- A characteristic saddle-node-to-saddle family along `[U_L⁻, U_L⁺]` for Algorithm 3: both
endpoints lie in `satTriangle`, and at every parameter `t ∈ [0, 1]`, the selected opposite state
`Ussn t ∈ satTriangle` is distinct from `U_L(t)`, satisfies Rankine–Hugoniot from `U_L(t)` at
characteristic speed `σ(t) = familySpeed μw μo μg isFast (U_L(t))`, and is a planar saddle of
the rescaled traveling-wave linearization `linearizedRescaledField μw μo μg B (σ(t)) (Ussn t)`. -/
def IsCharSSNBranch (μw μo μg : ℝ) (isFast : Bool)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (UminusL UplusL : Fin 2 → ℝ)
    (Ussn : ℝ → Fin 2 → ℝ) : Prop :=
  UminusL ∈ satTriangle ∧ UplusL ∈ satTriangle ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    let UL := boundarySegmentState UminusL UplusL t
    let σ := familySpeed μw μo μg isFast UL
    Ussn t ∈ satTriangle ∧
    Ussn t ≠ UL ∧
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ UL (Ussn t) ∧
    IsPlanarSaddle (linearizedRescaledField μw μo μg B σ (Ussn t))

/-- Definitional characterization of `IsCharSSNBranch`. -/
@[simp] lemma isCharSSNBranch_iff {μw μo μg : ℝ} {isFast : Bool}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {UminusL UplusL : Fin 2 → ℝ}
    {Ussn : ℝ → Fin 2 → ℝ} :
    IsCharSSNBranch μw μo μg isFast B UminusL UplusL Ussn ↔
      UminusL ∈ satTriangle ∧ UplusL ∈ satTriangle ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let UL := boundarySegmentState UminusL UplusL t
        let σ := familySpeed μw μo μg isFast UL
        Ussn t ∈ satTriangle ∧
        Ussn t ≠ UL ∧
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ UL (Ussn t) ∧
        IsPlanarSaddle (linearizedRescaledField μw μo μg B σ (Ussn t)) := (Iff.rfl)

/-- Any family of `generalSCB` equilibria along `[U_L⁻, U_L⁺] ⊆ satTriangle` with
`det B(U_SSN(t)) > 0` forms a slow characteristic saddle-node-to-saddle branch (`isFast = false`)
for Algorithm 3. -/
theorem isCharSSNBranch_of_generalSCB {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {UminusL UplusL : Fin 2 → ℝ}
    {Ussn : ℝ → Fin 2 → ℝ} (hUm : UminusL ∈ satTriangle) (hUp : UplusL ∈ satTriangle)
    (hBp : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (B (Ussn t)).det)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let UL := boundarySegmentState UminusL UplusL t
      (UL, Ussn t, slowSpeed μw μo μg UL) ∈ generalSCB μw μo μg B) :
    IsCharSSNBranch μw μo μg false B UminusL UplusL Ussn := by
  refine ⟨hUm, hUp, fun t ht ↦ ?_⟩
  have hscb := hmem t ht
  have hsad := (generalSCB_equilibria_of_det_pos hμw hμo hμg hscb (hBp t ht)).2
  rw [mem_generalSCB_iff, isLeftCharSShock_iff] at hscb
  dsimp only at hscb hsad ⊢
  have hne : Ussn t ≠ boundarySegmentState UminusL UplusL t := by
    intro heq
    have hlt := hscb.2.2.1.2.1
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hscb.2.1, hne, by simpa [familySpeed_false] using hscb.2.2.1.1,
    by simpa [familySpeed_false] using hsad⟩

/-- Any family of distinct `generalUCB` equilibria along `[U_L⁻, U_L⁺] ⊆ satTriangle` with
`det B(U_SSN(t)) > 0` forms a fast characteristic saddle-node-to-saddle branch (`isFast = true`)
for Algorithm 3. -/
theorem isCharSSNBranch_of_generalUCB {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {UminusL UplusL : Fin 2 → ℝ}
    {Ussn : ℝ → Fin 2 → ℝ} (hUm : UminusL ∈ satTriangle) (hUp : UplusL ∈ satTriangle)
    (hBp : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (B (Ussn t)).det)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ussn t ≠ boundarySegmentState UminusL UplusL t)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let UL := boundarySegmentState UminusL UplusL t
      (UL, Ussn t, fastSpeed μw μo μg UL) ∈ generalUCB μw μo μg B) :
    IsCharSSNBranch μw μo μg true B UminusL UplusL Ussn := by
  refine ⟨hUm, hUp, fun t ht ↦ ?_⟩
  have hucb := hmem t ht
  have hsad := (generalUCB_equilibria_of_det_pos hμw hμo hμg hucb (hBp t ht)).2
  rw [mem_generalUCB_iff, isLeftCharUShock_iff] at hucb
  dsimp only at hucb hsad ⊢
  exact ⟨hucb.2.1, hne t ht, by simpa [familySpeed_true] using hucb.2.2.1.1,
    by simpa [familySpeed_true] using hsad⟩

/-- Opposite-sign bracket preservation invariant of Algorithm 3 on `[0, 1]`. -/
theorem ssnBisectInterval_invariants {dSSN : ℝ → ℝ} (hsign : dSSN 0 * dSSN 1 ≤ 0) (k : ℕ) :
    let ab := ssnBisectInterval dSSN k
    0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 1 ∧ dSSN ab.1 * dSSN ab.2 ≤ 0 := by
  obtain ⟨h0, hab, h1, _, _, hprod⟩ :=
    saddleSaddleIter_invariants (by norm_num : (0 : ℝ) ≤ 1) hsign k
  exact ⟨h0, hab, h1, hprod⟩

/-- Exact state-space step length `‖U_{L, k}^+ - U_{L, k}^-‖ = ‖U_L^+ - U_L^-‖ / 2 ^ k` of
Algorithm 3. -/
theorem norm_ssnBisect_sub (dSSN : ℝ → ℝ) (UminusL UplusL : Fin 2 → ℝ) (k : ℕ) :
    ‖ssnBisectRightState dSSN UminusL UplusL k - ssnBisectLeftState dSSN UminusL UplusL k‖ =
      ‖UplusL - UminusL‖ / (2 : ℝ) ^ k := by
  rw [ssnBisectRightState_apply, ssnBisectLeftState_apply, norm_boundarySegmentState_sub]
  have hlen : (ssnBisectInterval dSSN k).2 - (ssnBisectInterval dSSN k).1 = 1 / (2 : ℝ) ^ k := by
    simpa only [ssnBisectInterval, sub_zero] using saddleSaddleIter_length dSSN 0 1 k
  rw [hlen, abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]

/-- Existence of a connecting zero `t* ∈ [t_a^{(k)}, t_b^{(k)}]` with state-space midpoint error
`‖U_L(t*) - U_{L, k}‖ ≤ ‖U_L^+ - U_L^-‖ / 2 ^ (k + 1)` under continuity of `dSSN` on `[0, 1]`. -/
theorem ssnBisect_exists_zero {dSSN : ℝ → ℝ} (UminusL UplusL : Fin 2 → ℝ)
    (hsign : dSSN 0 * dSSN 1 ≤ 0) (hcont : ContinuousOn dSSN (Set.Icc (0 : ℝ) 1)) (k : ℕ) :
    ∃ tStar ∈ Set.Icc (ssnBisectInterval dSSN k).1 (ssnBisectInterval dSSN k).2,
      dSSN tStar = 0 ∧
      ‖boundarySegmentState UminusL UplusL tStar - ssnBisectMidState dSSN UminusL UplusL k‖ ≤
        ‖UplusL - UminusL‖ / (2 : ℝ) ^ (k + 1) := by
  obtain ⟨tStar, hmem, hzero, herr⟩ :=
    saddleSaddleIter_exists_zero (by norm_num : (0 : ℝ) ≤ 1) hsign hcont k
  refine ⟨tStar, hmem, hzero, ?_⟩
  rw [ssnBisectMidState_apply, norm_boundarySegmentState_sub]
  have herr' : |tStar - ssnBisectMidpoint dSSN k| ≤ 1 / (2 : ℝ) ^ (k + 1) := by
    simpa only [ssnBisectMidpoint, sub_zero] using herr
  calc
    |tStar - ssnBisectMidpoint dSSN k| * ‖UplusL - UminusL‖
        ≤ (1 / (2 : ℝ) ^ (k + 1)) * ‖UplusL - UminusL‖ :=
      mul_le_mul_of_nonneg_right herr' (norm_nonneg _)
    _ = ‖UplusL - UminusL‖ / (2 : ℝ) ^ (k + 1) := by rw [one_div, inv_mul_eq_div]

/-- Finite-step termination of Algorithm 3 for both state-segment tolerance `‖U_L^+ - U_L^-‖ ≤ δ`
and the displacement-vector loop guard `\max\{\|\mathbf{d}^-\|, \|\mathbf{d}^+\|\} \le \delta`. -/
theorem ssnBisect_termination (dir : Fin 2 → ℝ) {dSSN : ℝ → ℝ} (UminusL UplusL : Fin 2 → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsign : dSSN 0 * dSSN 1 ≤ 0)
    (hcont : ContinuousOn dSSN (Set.Icc (0 : ℝ) 1)) :
    (∀ k : ℕ, ‖UplusL - UminusL‖ / δ ≤ (2 : ℝ) ^ k →
      ‖ssnBisectRightState dSSN UminusL UplusL k -
          ssnBisectLeftState dSSN UminusL UplusL k‖ ≤ δ) ∧
    ∃ k : ℕ,
      let ab := ssnBisectInterval dSSN k
      max ‖sotomayorDispVec dir (dSSN ab.1)‖ ‖sotomayorDispVec dir (dSSN ab.2)‖ ≤ δ := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [norm_ssnBisect_sub]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ hpow]
    have hmul := mul_le_mul_of_nonneg_left hk hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at hmul
    linarith
  · obtain ⟨k, _, hmax⟩ :=
      saddleSaddleIter_dispVec_termination dir (by norm_num : (0 : ℝ) ≤ 1) hδ hsign hcont
    exact ⟨k, hmax⟩

/-- End-to-end correctness of Algorithm 3 along a characteristic saddle-node-to-saddle family:
every midpoint state `U_{L, k}` lies on `[U_L⁻, U_L⁺] ⊆ Ω` with characteristic speed
`σ = familySpeed μw μo μg isFast U_{L, k}` and distinct saddle equilibrium
`U_SSN(t_c) ∈ H(U_{L, k})`, there exists `t* ∈ [0, 1]` with `dSSN t* = 0` giving a characteristic
saddle-node-to-saddle pair `(U_L(t*), U_SSN(t*))` in `Ω × Ω` whose traveling-wave vector field
vanishes at both endpoints, and Algorithm 3 terminates in finitely many steps for any tolerance
`δ > 0`. -/
theorem ssnAlg_correct {μw μo μg δ : ℝ} {isFast : Bool}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {UminusL UplusL dir : Fin 2 → ℝ}
    {Ussn : ℝ → Fin 2 → ℝ} {dSSN : ℝ → ℝ}
    (hδ : 0 < δ) (hdir : dir ≠ 0)
    (hbranch : IsCharSSNBranch μw μo μg isFast B UminusL UplusL Ussn)
    (hdot : sotomayorDispVec dir (dSSN 0) ⬝ᵥ sotomayorDispVec dir (dSSN 1) ≤ 0)
    (hcont : ContinuousOn dSSN (Set.Icc (0 : ℝ) 1)) :
    (∀ k : ℕ,
      let tc := ssnBisectMidpoint dSSN k
      let UL := ssnBisectMidState dSSN UminusL UplusL k
      let σ := familySpeed μw μo μg isFast UL
      UL ∈ stateSegment UminusL UplusL ∧
      UL ∈ satTriangle ∧
      Ussn tc ∈ hugoniotLocus μw μo μg UL ∧
      Ussn tc ≠ UL ∧
      rescaledViscousField (coreyFlux μw μo μg) B UL σ (Ussn tc) = 0 ∧
      IsPlanarSaddle (linearizedRescaledField μw μo μg B σ (Ussn tc))) ∧
    (∃ tStar ∈ Set.Icc (0 : ℝ) 1,
      let UL := boundarySegmentState UminusL UplusL tStar
      let σ := familySpeed μw μo μg isFast UL
      dSSN tStar = 0 ∧
      UL ∈ stateSegment UminusL UplusL ∧
      UL ∈ satTriangle ∧
      Ussn tStar ∈ satTriangle ∧
      Ussn tStar ≠ UL ∧
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ UL (Ussn tStar) ∧
      rescaledViscousField (coreyFlux μw μo μg) B UL σ UL = 0 ∧
      rescaledViscousField (coreyFlux μw μo μg) B UL σ (Ussn tStar) = 0 ∧
      IsPlanarSaddle (linearizedRescaledField μw μo μg B σ (Ussn tStar))) ∧
    (∃ k : ℕ,
      let ab := ssnBisectInterval dSSN k
      max ‖sotomayorDispVec dir (dSSN ab.1)‖ ‖sotomayorDispVec dir (dSSN ab.2)‖ ≤ δ) := by
  have hsign : dSSN 0 * dSSN 1 ≤ 0 := (sotomayorDispVec_dotProduct_nonpos_iff hdir _ _).mp hdot
  obtain ⟨hUm, hUp, hfam⟩ := hbranch
  have hsub := stateSegment_subset_satTriangle hUm hUp
  refine ⟨?_, ?_, (ssnBisect_termination dir UminusL UplusL hδ hsign hcont).2⟩
  · intro k
    obtain ⟨h0, hab, h1, _⟩ := ssnBisectInterval_invariants hsign k
    have hmid_mem : ssnBisectMidpoint dSSN k ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ssnBisectMidpoint_apply]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hmem, hne, hRH, hsad⟩ := hfam _ hmid_mem
    have hseg := boundarySegmentState_mem_stateSegment UminusL UplusL hmid_mem
    have heq := (equilibrium_of_satisfiesRankineHugoniot (coreyFlux μw μo μg) B hRH).2
    exact ⟨hseg, hsub hseg, mem_hugoniotLocus_iff.mpr ⟨hmem, _, hRH⟩, hne, heq, hsad⟩
  · obtain ⟨tStar, hmem0, hzero0, _⟩ := ssnBisect_exists_zero UminusL UplusL hsign hcont 0
    rw [ssnBisectInterval_zero] at hmem0
    obtain ⟨hmem, hne, hRH, hsad⟩ := hfam tStar hmem0
    have hseg := boundarySegmentState_mem_stateSegment UminusL UplusL hmem0
    obtain ⟨heqL, heqR⟩ := equilibrium_of_satisfiesRankineHugoniot (coreyFlux μw μo μg) B hRH
    exact ⟨tStar, hmem0, hzero0, hseg, hsub hseg, hmem, hne, hRH, heqL, heqR, hsad⟩

end Algorithm3

end Papers.arxiv_2412_04439
