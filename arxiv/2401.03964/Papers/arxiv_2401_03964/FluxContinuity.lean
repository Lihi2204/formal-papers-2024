module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Knobloch, Dmitri Kuzmin, Abhinav Jha,
   "Well-balanced convex limiting for finite element discretizations of steady
   convection-diffusion-reaction equations", arXiv:2401.03964 (v1),
   https://arxiv.org/abs/2401.03964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.P1Nodal
public import PaperLib.Topology.FixedPoint.AcuteAngleZero
public import «Papers».arxiv_2401_03964.WellBalancedScheme

/-!
# Residual Equivalences, Temam's Lemma, and Continuity of Limited Fluxes

This module formalizes the first half of Section 5 (`\label{sec:analysis}`, lines 687–865) of
Knobloch, Kuzmin, and Jha (`arXiv:2401.03964v1`):

1. **Equivalent Galerkin-defect residual formulation (`\label{eq:ub2}`, `\label{eq:fijq2}`,
   `\label{wmc2}`)**:
   rewriting the WMC scheme as the standard Galerkin residual perturbed by the flux-limiting
   difference $\sum_{j \in \mathcal{N}_i \setminus \{i\}} (f_{ij}^s - f_{ij}^{s,*})$.
2. **Temam's acute-angle zero lemma (`temam_acute_angle_zero`, `\label{lem:Temam}`)**:
   existence of a zero in the closed ball $\|x\|_X \le K$ for a continuous mapping $T : X \to X$
   on a finite-dimensional real inner product space satisfying $(Tx, x)_X > 0$ on $\|x\|_X = K$.
3. **Continuity of the limited balancing fluxes $\alpha_{ij} P_{ij}$ and limited fluxes
   $f_{ij}^{s,*}$ (`\label{eq:cont_est}`)**:
   continuity across zero-flux loci via $|(\alpha_{ij} P_{ij})(u)| \le |P_{ij}(u)|$ and
   $|f_{ij}^{s,*}(u)| \le |f_{ij}^s(u)|$, for both standard and simplified
   (`\label{remark:simpler}`) limiters.

## Main declarations

* `Papers.arxiv_2401_03964.P1LagrangeMesh.artDiff_mul_sub_eq`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wbFlux_eq_barState_form`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wmc_row_iff_galerkin_defect`:
  algebraic identities `\eqref{eq:ub2}`, `\eqref{eq:fijq2}`, and `\eqref{wmc2}`.
* `Papers.arxiv_2401_03964.temam_acute_angle_zero`:
  Temam's acute-angle zero lemma (`\label{lem:Temam}`).
* `Papers.arxiv_2401_03964.P1LagrangeMesh.continuous_corrFactor_mul_balFlux`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.continuous_wbLimitedFlux`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.continuous_simplified_wbLimitedFlux`:
  continuity of $\alpha_{ij} P_{ij}$ and $f_{ij}^{s,*}$ on $\mathbb{R}^{N_h}$.

## Source correspondence

Corresponds to `AFC_Source_Terms.tex` (`arXiv:2401.03964v1`):
* Section 5 (`\label{sec:analysis}`), `\label{eq:ub2}`, `\label{eq:fijq2}`, `\label{wmc2}`,
  Lemma 1 (`\label{lem:Temam}`), Theorem 1 (`\label{eq:cont_est}`, `\label{eq:est1}`,
  `\label{eq:est2}`, `\label{eq:est3}`), and Remark 5 (`\label{remark:simpler}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_03964

open Bornology Filter Function MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Temam's Acute-Angle Zero Lemma (`\label{lem:Temam}`) -/

section TemamLemma

/-- **Temam's acute-angle zero lemma (`\label{lem:Temam}`)**:
let `X` be a finite-dimensional real inner product space, `T : X → X` be continuous, and `K > 0`
be such that `inner ℝ (T x) x > 0` for every `x ∈ X` with `‖x‖ = K`. Then there exists `x ∈ X`
such that `‖x‖ ≤ K` and `T x = 0`. -/
theorem temam_acute_angle_zero {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {T : X → X} (hT : Continuous T) {K : ℝ} (hK : 0 < K)
    (hpos : ∀ x : X, ‖x‖ = K → 0 < inner ℝ (T x) x) :
    ∃ x : X, ‖x‖ ≤ K ∧ T x = 0 :=
  exists_zero_of_inner_pos_on_sphere hT hK hpos

end TemamLemma

/-! ### 2. Equivalent Galerkin-Defect Residual Formulation (`\label{wmc2}`) -/

namespace P1LagrangeMesh

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {N M : ℕ}

/-- Bar-state identity `\label{eq:ub2}`:
`d_{ij} (u_i - u_j) = 2 d_{ij} (u_i - ū_{ij}) + a_{ij}^C (u_i - u_j)`. -/
theorem artDiff_mul_sub_eq (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) {δ : ℝ}
    (hδ : 0 < δ) (u : Fin N → ℝ) {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    m.artDiff vel δ i j * (u i - u j) =
      2 * m.artDiff vel δ i j * (u i - m.barState vel δ u i j) +
        m.convMat vel i j * (u i - u j) := by
  have hd : m.artDiff vel δ i j ≠ 0 := (m.artDiff_offDiag_pos vel hδ hij).ne'
  simp only [barState]
  field_simp
  ring

/-- Source-modified target flux identity `\label{eq:fijq2}`:
`f_{ij}^s = 2 d_{ij} (u_i - ū_{ij}^s) + (a_{ij}^C + a_{ij}^R)(u_i - u_j) + 2 d_{ij} (b_i / a_i^C)`.
-/
theorem wbFlux_eq_barState_form (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    m.wbFlux data δ α u (m.intIdx i) j =
      2 * m.artDiff data.vel δ (m.intIdx i) j *
          (u (m.intIdx i) - m.wbBarState data δ α u i j) +
        (m.convMat data.vel (m.intIdx i) j + m.reacMat data.reac (m.intIdx i) j) *
          (u (m.intIdx i) - u j) +
        2 * m.artDiff data.vel δ (m.intIdx i) j *
          (m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)) := by
  have hub2 := m.artDiff_mul_sub_eq data.vel hδ u hij
  simp only [wbFlux, wbBarState]
  linarith

/-- Equivalence between the WMC equation (`\label{mcl:bar}`) and the perturbed Galerkin residual
form (`\label{wmc2}`):
`a_i^R u_i + ∑_{j ∈ 𝒩_i \ {i}} (a_{ij}^D + a_{ij}^C + a_{ij}^R)(u_j - u_i) +
  ∑_{j ∈ 𝒩_i \ {i}} (f_{ij}^s - f_{ij}^{s,*}) = b_i`. -/
theorem wmc_row_iff_galerkin_defect (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) :
    (m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) -
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbCorrectedBarState data δ α u i j - u (m.intIdx i)) -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i))) = 0) ↔
    (m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) +
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
          m.reacMat data.reac (m.intIdx i) j) * (u j - u (m.intIdx i)) +
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.wbFlux data δ α u (m.intIdx i) j -
          m.wbLimitedFlux data δ α u (m.intIdx i) j) =
      m.loadVec data.src (m.intIdx i)) := by
  have haC : m.lumpedConv data.vel δ (m.intIdx i) ≠ 0 :=
    (m.lumpedConv_pos data.vel hδ i).ne'
  have hdiff_sum :
      (m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) -
        ∑ j ∈ m.offDiagNbr (m.intIdx i),
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbCorrectedBarState data δ α u i j - u (m.intIdx i)) -
            m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)))) =
      (m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) -
        ∑ j ∈ m.offDiagNbr (m.intIdx i),
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarState data δ α u i j - u (m.intIdx i)) +
            m.wbFlux data δ α u (m.intIdx i) j -
            m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)))) +
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.wbFlux data δ α u (m.intIdx i) j -
          m.wbLimitedFlux data δ α u (m.intIdx i) j) := by
    have hpt : ∀ j ∈ m.offDiagNbr (m.intIdx i),
        2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbCorrectedBarState data δ α u i j - u (m.intIdx i)) -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) =
        (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarState data δ α u i j - u (m.intIdx i)) +
          m.wbFlux data δ α u (m.intIdx i) j -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i))) -
        (m.wbFlux data δ α u (m.intIdx i) j -
          m.wbLimitedFlux data δ α u (m.intIdx i) j) := by
      intro j hij
      have hd : m.artDiff data.vel δ (m.intIdx i) j ≠ 0 :=
        (m.artDiff_offDiag_pos data.vel hδ hij).ne'
      simp only [wbCorrectedBarState]
      field_simp [hd]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
    ring
  rw [hdiff_sum]
  have hrel :
      (m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) +
        ∑ j ∈ m.offDiagNbr (m.intIdx i),
          (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
            m.reacMat data.reac (m.intIdx i) j) * (u j - u (m.intIdx i))) -
      m.loadVec data.src (m.intIdx i) =
      m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) -
        ∑ j ∈ m.offDiagNbr (m.intIdx i),
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarState data δ α u i j - u (m.intIdx i)) +
            m.wbFlux data δ α u (m.intIdx i) j -
            m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i))) := by
    have hpt2 : ∀ j ∈ m.offDiagNbr (m.intIdx i),
        2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarState data δ α u i j - u (m.intIdx i)) +
          m.wbFlux data δ α u (m.intIdx i) j -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) =
        -(m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
          m.reacMat data.reac (m.intIdx i) j) * (u j - u (m.intIdx i)) +
        (2 * m.artDiff data.vel δ (m.intIdx i) j) *
          (m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)) := by
      intro j hij
      have hd : m.artDiff data.vel δ (m.intIdx i) j ≠ 0 :=
        (m.artDiff_offDiag_pos data.vel hδ hij).ne'
      simp only [wbBarState, wbFlux, barState]
      field_simp
      ring
    rw [Finset.sum_congr rfl hpt2, Finset.sum_add_distrib, ← Finset.sum_mul]
    change _ = _ - (_ + m.lumpedConv data.vel δ (m.intIdx i) *
      (m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)))
    rw [mul_div_cancel₀ _ haC]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  constructor <;> intro h <;> linarith

/-! ### 3. Continuity of Limited Fluxes on `ℝ^{N_h}` -/

private lemma continuous_sign_mul_min_of_nonneg {f q : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) (hq : Continuous q) (hq0 : ∀ u, 0 ≤ q u) :
    Continuous (fun u ↦ (SignType.sign (f u) : ℝ) * min (f u) (q u)) := by
  have heq : (fun u ↦ (SignType.sign (f u) : ℝ) * min (f u) (q u)) =
      fun u ↦ min (max (f u) 0) (q u) + max (-f u) 0 := by
    ext u
    rcases lt_trichotomy (f u) 0 with hneg | hzero | hpos
    · rw [sign_neg hneg, min_eq_left (le_trans hneg.le (hq0 u)), max_eq_right hneg.le,
        min_eq_left (hq0 u), max_eq_left (neg_pos.mpr hneg).le]
      simp only [SignType.coe_neg, SignType.coe_one]
      ring
    · simp [hzero, min_eq_left (hq0 u)]
    · rw [sign_pos hpos, max_eq_left hpos.le, max_eq_right (neg_nonpos.mpr hpos.le)]
      simp
  rw [heq]
  exact ((hf.max continuous_const).min hq).add (hf.neg.max continuous_const)

private lemma continuous_sign_mul_max_of_nonpos {f q : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) (hq : Continuous q) (hq0 : ∀ u, q u ≤ 0) :
    Continuous (fun u ↦ (SignType.sign (f u) : ℝ) * max (f u) (q u)) := by
  have heq : (fun u ↦ (SignType.sign (f u) : ℝ) * max (f u) (q u)) =
      fun u ↦ max (f u) 0 + max 0 (min (-f u) (-q u)) := by
    ext u
    rcases lt_trichotomy (f u) 0 with hneg | hzero | hpos
    · have hmin_nn : 0 ≤ min (-f u) (-q u) :=
        le_min (neg_pos.mpr hneg).le (neg_nonneg.mpr (hq0 u))
      rw [sign_neg hneg, max_eq_right hneg.le, max_eq_right hmin_nn, min_neg_neg]
      simp only [SignType.coe_neg, SignType.coe_one]
      ring
    · simp [hzero, max_eq_left (hq0 u), min_eq_left (neg_nonneg.mpr (hq0 u))]
    · have hmin_le : min (-f u) (-q u) ≤ 0 := (min_le_left _ _).trans (neg_nonpos.mpr hpos.le)
      rw [sign_pos hpos, max_eq_left (le_trans (hq0 u) hpos.le), max_eq_left hpos.le,
        max_eq_left hmin_le]
      simp
  rw [heq]
  exact (hf.max continuous_const).add (continuous_const.max (hf.neg.min hq.neg))

private lemma continuous_of_bound_at_zero {f g : (Fin N → ℝ) → ℝ}
    (hf_cont : Continuous f) (hg_le : ∀ u, |g u| ≤ |f u|)
    (hg_ne : ∀ u₀, f u₀ ≠ 0 → ContinuousAt g u₀) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases hf0 : f u₀ = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hf_at : ContinuousAt f u₀ := hf_cont.continuousAt
    rw [Metric.continuousAt_iff] at hf_at
    obtain ⟨δ, hδ, hball⟩ := hf_at ε hε
    refine ⟨δ, hδ, fun {u} hu ↦ ?_⟩
    have hgu0 : g u₀ = 0 := by
      have h0 := hg_le u₀
      rw [hf0, abs_zero] at h0
      exact abs_nonpos_iff.mp h0
    rw [hgu0, Real.dist_eq, sub_zero]
    have hfu : dist (f u) (f u₀) < ε := hball hu
    rw [hf0, Real.dist_eq, sub_zero] at hfu
    exact lt_of_le_of_lt (hg_le u) hfu
  · exact hg_ne u₀ hf0

theorem continuous_balFlux (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (i j : Fin N) :
    Continuous (fun u ↦ m.balFlux data u i j) := by
  simp only [balFlux, netSource]
  fun_prop

theorem continuous_fictVal (m : P1LagrangeMesh hmesh N M) (i : Fin M) (j : Fin N) :
    Continuous (fun u ↦ m.fictVal u i j) := by
  have hfn : (fun u ↦ m.fictVal u i j) = fun u ↦
      @dite _ (m.fictCell i j ∈ mesh) (Classical.dec _)
        (fun hK ↦ u (m.intIdx i) + inner ℝ (gradient (FiniteElement.localPolyRep hK
          (m.feApprox u) : Euc[d] → ℝ) (m.node (m.intIdx i))) (m.node (m.intIdx i) - m.node j))
        (fun _ ↦ 0) := rfl
  rw [hfn]
  split_ifs with hK
  · let L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦
          u (m.intIdx i) + inner ℝ (gradient (FiniteElement.localPolyRep hK (m.feApprox u) :
            Euc[d] → ℝ) (m.node (m.intIdx i))) (m.node (m.intIdx i) - m.node j)
        map_add' := fun u v ↦ by
          have hfe : m.feApprox (u + v) = m.feApprox u + m.feApprox v := by
            simp [feApprox, add_smul, Finset.sum_add_distrib]
          rw [hfe, map_add, FiniteElement.gradient_polyFun_add, Pi.add_apply, inner_add_left]
          change u (m.intIdx i) + v (m.intIdx i) + _ = _
          ring
        map_smul' := fun r u ↦ by
          have hfe : m.feApprox (r • u) = r • m.feApprox u := by
            simp [feApprox, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
          rw [hfe, map_smul, FiniteElement.gradient_polyFun_smul, Pi.smul_apply,
            real_inner_smul_left, smul_eq_mul]
          change r * u (m.intIdx i) + _ = r * (u (m.intIdx i) + _)
          ring }
    exact L.continuous_of_finiteDimensional
  · exact continuous_const

theorem continuous_boundPlus (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (i : Fin M) (j : Fin N) :
    Continuous (fun u ↦ m.boundPlus data δ u i j) := by
  simp only [boundPlus, barState]
  have hfict := m.continuous_fictVal i j
  have h1 : Continuous (fun u : Fin N → ℝ ↦ (m.fictVal u i j - u (m.intIdx i)) / 2) :=
    (hfict.sub (continuous_apply (m.intIdx i))).div_const 2
  have h2 : Continuous (fun u : Fin N → ℝ ↦
      max (u (m.intIdx i)) (u j) -
        ((u j + u (m.intIdx i)) / 2 -
          m.convMat data.vel (m.intIdx i) j * (u j - u (m.intIdx i)) /
            (2 * m.artDiff data.vel δ (m.intIdx i) j)) -
        m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)) := by
    fun_prop
  exact h1.max h2

theorem continuous_boundMinus (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (i : Fin M) (j : Fin N) :
    Continuous (fun u ↦ m.boundMinus data δ u i j) := by
  simp only [boundMinus, barState]
  have hfict := m.continuous_fictVal i j
  have h1 : Continuous (fun u : Fin N → ℝ ↦ (m.fictVal u i j - u (m.intIdx i)) / 2) :=
    (hfict.sub (continuous_apply (m.intIdx i))).div_const 2
  have h2 : Continuous (fun u : Fin N → ℝ ↦
      min (u (m.intIdx i)) (u j) -
        ((u j + u (m.intIdx i)) / 2 -
          m.convMat data.vel (m.intIdx i) j * (u j - u (m.intIdx i)) /
            (2 * m.artDiff data.vel δ (m.intIdx i) j)) -
        m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)) := by
    fun_prop
  exact h1.min h2

private lemma continuous_piecewiseLimRatio_mul_abs_balFlux (m : P1LagrangeMesh hmesh N M)
    (data : CDRData d) (qplus qminus : (Fin N → ℝ) → Fin M → Fin N → ℝ)
    (hqplus_cont : ∀ (k : Fin M) (l : Fin N), Continuous (fun u ↦ qplus u k l))
    (hqminus_cont : ∀ (k : Fin M) (l : Fin N), Continuous (fun u ↦ qminus u k l))
    (hqp_nn : ∀ u (k : Fin M) {l : Fin N}, l ∈ m.offDiagNbr (m.intIdx k) →
      m.loadVec data.src (m.intIdx k) ≤ 0 → 0 ≤ qplus u k l)
    (hqm_np : ∀ u (k : Fin M) {l : Fin N}, l ∈ m.offDiagNbr (m.intIdx k) →
      0 ≤ m.loadVec data.src (m.intIdx k) → qminus u k l ≤ 0)
    {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    Continuous (fun u ↦
      (if hi : i.1 < M then
        let iM : Fin M := ⟨i.1, hi⟩
        let bi := m.loadVec data.src i
        let pij := m.balFlux data u i j
        if bi ≤ 0 ∧ qplus u iM j < pij then qplus u iM j / pij
        else if 0 ≤ bi ∧ pij < qminus u iM j then qminus u iM j / pij
        else 1
      else 1) * |m.balFlux data u i j|) := by
  by_cases hi : i.1 < M
  · let iM : Fin M := ⟨i.1, hi⟩
    have hbranch : ∀ u,
        (if hi' : i.1 < M then
          let iM' : Fin M := ⟨i.1, hi'⟩
          let bi := m.loadVec data.src i
          let pij := m.balFlux data u i j
          if bi ≤ 0 ∧ qplus u iM' j < pij then qplus u iM' j / pij
          else if 0 ≤ bi ∧ pij < qminus u iM' j then qminus u iM' j / pij
          else 1
        else 1) * |m.balFlux data u i j| =
        if m.loadVec data.src (m.intIdx iM) < 0 ∨
            (m.loadVec data.src (m.intIdx iM) = 0 ∧ 0 ≤ m.balFlux data u (m.intIdx iM) j) then
          (SignType.sign (m.balFlux data u (m.intIdx iM) j) : ℝ) *
            min (m.balFlux data u (m.intIdx iM) j) (qplus u iM j)
        else
          (SignType.sign (m.balFlux data u (m.intIdx iM) j) : ℝ) *
            max (m.balFlux data u (m.intIdx iM) j) (qminus u iM j) := by
      intro u
      simp_rw [dite_eq_left hi]
      change (if m.loadVec data.src (m.intIdx iM) ≤ 0 ∧
            qplus u iM j < m.balFlux data u (m.intIdx iM) j then
          qplus u iM j / m.balFlux data u (m.intIdx iM) j
        else if 0 ≤ m.loadVec data.src (m.intIdx iM) ∧
            m.balFlux data u (m.intIdx iM) j < qminus u iM j then
          qminus u iM j / m.balFlux data u (m.intIdx iM) j
        else 1) * |m.balFlux data u (m.intIdx iM) j| = _
      by_cases hcond : m.loadVec data.src (m.intIdx iM) < 0 ∨
          (m.loadVec data.src (m.intIdx iM) = 0 ∧ 0 ≤ m.balFlux data u (m.intIdx iM) j)
      · rw [ite_eq_left hcond]
        have hbi : m.loadVec data.src (m.intIdx iM) ≤ 0 := by
          rcases hcond with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
        have hqp := hqp_nn u iM hij hbi
        by_cases h1 : qplus u iM j < m.balFlux data u (m.intIdx iM) j
        · rw [ite_eq_left ⟨hbi, h1⟩]
          have hp_pos : 0 < m.balFlux data u (m.intIdx iM) j := lt_of_le_of_lt hqp h1
          rw [abs_of_pos hp_pos, div_mul_cancel₀ _ hp_pos.ne', sign_pos hp_pos,
            min_eq_right h1.le]
          simp
        · have hnot2 : ¬(0 ≤ m.loadVec data.src (m.intIdx iM) ∧
              m.balFlux data u (m.intIdx iM) j < qminus u iM j) := by
            intro h2
            have hqm := hqm_np u iM hij h2.1
            rcases hcond with hlt | ⟨_, hp0⟩ <;> linarith [h2.2]
          rw [ite_eq_right (fun h ↦ h1 h.2), ite_eq_right hnot2, one_mul,
            min_eq_left (not_lt.mp h1)]
          rcases lt_trichotomy (m.balFlux data u (m.intIdx iM) j) 0 with hneg | hzero | hpos
          · rw [sign_neg hneg, abs_of_neg hneg]; simp
          · simp [hzero]
          · rw [sign_pos hpos, abs_of_pos hpos]; simp
      · rw [ite_eq_right hcond]
        push Not at hcond
        have hbi : 0 ≤ m.loadVec data.src (m.intIdx iM) := hcond.1
        have hqm := hqm_np u iM hij hbi
        have hnot1 : ¬(m.loadVec data.src (m.intIdx iM) ≤ 0 ∧
            qplus u iM j < m.balFlux data u (m.intIdx iM) j) := by
          intro h1
          have hqp := hqp_nn u iM hij h1.1
          have hp_neg := hcond.2 (le_antisymm h1.1 hbi)
          linarith [h1.2]
        rw [ite_eq_right hnot1]
        by_cases h2 : m.balFlux data u (m.intIdx iM) j < qminus u iM j
        · rw [ite_eq_left ⟨hbi, h2⟩]
          have hp_neg : m.balFlux data u (m.intIdx iM) j < 0 := lt_of_lt_of_le h2 hqm
          rw [abs_of_neg hp_neg, sign_neg hp_neg, max_eq_right h2.le]
          have hdiv : qminus u iM j / m.balFlux data u (m.intIdx iM) j *
              -m.balFlux data u (m.intIdx iM) j = -qminus u iM j := by
            field_simp [hp_neg.ne]
          rw [hdiv]; simp
        · rw [ite_eq_right (fun h ↦ h2 h.2), one_mul, max_eq_left (not_lt.mp h2)]
          rcases lt_trichotomy (m.balFlux data u (m.intIdx iM) j) 0 with hneg | hzero | hpos
          · rw [sign_neg hneg, abs_of_neg hneg]; simp
          · simp [hzero]
          · rw [sign_pos hpos, abs_of_pos hpos]; simp
    simp_rw [hbranch]
    rcases lt_trichotomy (m.loadVec data.src (m.intIdx iM)) 0 with hneg | hzero | hpos
    · have hcond : ∀ u, m.loadVec data.src (m.intIdx iM) < 0 ∨
          (m.loadVec data.src (m.intIdx iM) = 0 ∧ 0 ≤ m.balFlux data u (m.intIdx iM) j) :=
        fun _ ↦ Or.inl hneg
      simp_rw [ite_eq_left (hcond _)]
      exact continuous_sign_mul_min_of_nonneg (m.continuous_balFlux data (m.intIdx iM) j)
        (hqplus_cont iM j) (fun u ↦ hqp_nn u iM hij hneg.le)
    · have heq0 : (fun u ↦
          if m.loadVec data.src (m.intIdx iM) < 0 ∨
              (m.loadVec data.src (m.intIdx iM) = 0 ∧ 0 ≤ m.balFlux data u (m.intIdx iM) j) then
            (SignType.sign (m.balFlux data u (m.intIdx iM) j) : ℝ) *
              min (m.balFlux data u (m.intIdx iM) j) (qplus u iM j)
          else
            (SignType.sign (m.balFlux data u (m.intIdx iM) j) : ℝ) *
              max (m.balFlux data u (m.intIdx iM) j) (qminus u iM j)) =
          fun u ↦
            (SignType.sign (m.balFlux data u (m.intIdx iM) j) : ℝ) *
              min (m.balFlux data u (m.intIdx iM) j) (qplus u iM j) +
            (SignType.sign (m.balFlux data u (m.intIdx iM) j) : ℝ) *
              max (m.balFlux data u (m.intIdx iM) j) (qminus u iM j) -
            |m.balFlux data u (m.intIdx iM) j| := by
        ext u
        have hqp := hqp_nn u iM hij hzero.le
        have hqm := hqm_np u iM hij hzero.ge
        rcases le_total 0 (m.balFlux data u (m.intIdx iM) j) with hp_ge | hp_le
        · have hcond : m.loadVec data.src (m.intIdx iM) < 0 ∨
              (m.loadVec data.src (m.intIdx iM) = 0 ∧ 0 ≤ m.balFlux data u (m.intIdx iM) j) :=
            Or.inr ⟨hzero, hp_ge⟩
          rw [ite_eq_left hcond, max_eq_left (hqm.trans hp_ge), abs_of_nonneg hp_ge]
          rcases eq_or_lt_of_le hp_ge with hp0 | hp_pos
          · simp [← hp0]
          · rw [sign_pos hp_pos]; simp
        · by_cases hp0 : m.balFlux data u (m.intIdx iM) j = 0
          · simp [hp0]
          · have hp_neg : m.balFlux data u (m.intIdx iM) j < 0 := lt_of_le_of_ne hp_le hp0
            have hcond : ¬(m.loadVec data.src (m.intIdx iM) < 0 ∨
                (m.loadVec data.src (m.intIdx iM) = 0 ∧ 0 ≤ m.balFlux data u (m.intIdx iM) j)) := by
              intro hc; rcases hc with hlt | ⟨_, hp_ge⟩ <;> linarith
            rw [ite_eq_right hcond, min_eq_left (hp_le.trans hqp), abs_of_neg hp_neg,
              sign_neg hp_neg]
            simp only [SignType.coe_neg, SignType.coe_one]
            ring
      rw [heq0]
      exact ((continuous_sign_mul_min_of_nonneg (m.continuous_balFlux data (m.intIdx iM) j)
          (hqplus_cont iM j) (fun u ↦ hqp_nn u iM hij hzero.le)).add
        (continuous_sign_mul_max_of_nonpos (m.continuous_balFlux data (m.intIdx iM) j)
          (hqminus_cont iM j) (fun u ↦ hqm_np u iM hij hzero.ge))).sub
        (m.continuous_balFlux data (m.intIdx iM) j).abs
    · have hcond : ∀ u, ¬(m.loadVec data.src (m.intIdx iM) < 0 ∨
          (m.loadVec data.src (m.intIdx iM) = 0 ∧ 0 ≤ m.balFlux data u (m.intIdx iM) j)) := by
        intro u hc; rcases hc with hlt | ⟨heq, _⟩ <;> linarith
      simp_rw [ite_eq_right (hcond _)]
      exact continuous_sign_mul_max_of_nonpos (m.continuous_balFlux data (m.intIdx iM) j)
        (hqminus_cont iM j) (fun u ↦ hqm_np u iM hij hpos.le)
  · simp_rw [dite_eq_right hi, one_mul]
    exact (m.continuous_balFlux data i j).abs

theorem continuous_limRatio_mul_abs_balFlux (m : P1LagrangeMesh hmesh N M) (data : CDRData d)
    {δ : ℝ} (hδ : 0 < δ) {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    Continuous (fun u ↦ m.limRatio data δ u i j * |m.balFlux data u i j|) :=
  m.continuous_piecewiseLimRatio_mul_abs_balFlux data
    (fun u k l ↦ m.boundPlus data δ u k l) (fun u k l ↦ m.boundMinus data δ u k l)
    (fun k l ↦ m.continuous_boundPlus data δ k l) (fun k l ↦ m.continuous_boundMinus data δ k l)
    (fun u _ _ hkl hb ↦ m.boundPlus_nonneg_of_load_nonpos data hδ u hkl hb)
    (fun u _ _ hkl hb ↦ m.boundMinus_nonpos_of_load_nonneg data hδ u hkl hb) hij

/-- Continuity of `α_{ij}(u) P_{ij}(u)` on `ℝ^{N_h}` (`\label{eq:cont_est}`). -/
theorem continuous_corrFactor_mul_balFlux (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    Continuous (fun u ↦ m.corrFactor data δ u i j * m.balFlux data u i j) := by
  have hP := m.continuous_balFlux data i j
  have hR1 := m.continuous_limRatio_mul_abs_balFlux data hδ hij
  have hR2 := m.continuous_limRatio_mul_abs_balFlux data hδ (m.offDiagNbr_symm.mp hij)
  refine continuous_of_bound_at_zero hP ?_ ?_
  · intro u
    rw [abs_mul]
    have hα := m.corrFactor_mem_Icc data hδ u hij
    rw [abs_of_nonneg hα.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hα.2
  · intro u₀ hp0
    have heq : (fun u ↦ m.corrFactor data δ u i j * m.balFlux data u i j) =
        fun u ↦ (SignType.sign (m.balFlux data u i j) : ℝ) *
          min (m.limRatio data δ u i j * |m.balFlux data u i j|)
            (m.limRatio data δ u j i * |m.balFlux data u j i|) :=
      funext fun u ↦ m.corrFactor_mul_balFlux_eq data δ u i j
    rw [heq]
    have hsign_at : ContinuousAt (fun u ↦ (SignType.sign (m.balFlux data u i j) : ℝ)) u₀ := by
      rcases lt_or_gt_of_ne hp0 with hneg | hpos
      · have hev : (fun u ↦ (SignType.sign (m.balFlux data u i j) : ℝ)) =ᶠ[𝓝 u₀]
            fun _ ↦ (-1 : ℝ) := by
          filter_upwards [(hP.continuousAt.eventually_lt continuousAt_const hneg)] with u hu
          rw [sign_neg hu]; simp
        exact continuousAt_const.congr hev.symm
      · have hev : (fun u ↦ (SignType.sign (m.balFlux data u i j) : ℝ)) =ᶠ[𝓝 u₀]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [(continuousAt_const.eventually_lt hP.continuousAt hpos)] with u hu
          rw [sign_pos hu]; simp
        exact continuousAt_const.congr hev.symm
    exact hsign_at.mul (hR1.min hR2).continuousAt

private lemma continuous_wbFlux_of_continuous_mul (m : P1LagrangeMesh hmesh N M)
    (data : CDRData d) (δ : ℝ) (α : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (hαP : ∀ (k : Fin M) {l : Fin N}, l ∈ m.offDiagNbr (m.intIdx k) →
      Continuous (fun u ↦ α u (m.intIdx k) l * m.balFlux data u (m.intIdx k) l))
    (i : Fin M) {j : Fin N} (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    Continuous (fun u ↦ m.wbFlux data δ (α u) u (m.intIdx i) j) := by
  have h1 : Continuous (fun u : Fin N → ℝ ↦
      2 * m.artDiff data.vel δ (m.intIdx i) j * ((u (m.intIdx i) - u j) / 2)) := by fun_prop
  have h2 : Continuous (fun u : Fin N → ℝ ↦
      2 * m.artDiff data.vel δ (m.intIdx i) j *
        (α u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j)) :=
    continuous_const.mul (hαP i hij)
  have h3 : Continuous (fun u : Fin N → ℝ ↦
      m.reacMat data.reac (m.intIdx i) j * (u (m.intIdx i) - u j)) := by fun_prop
  have heq : (fun u ↦ m.wbFlux data δ (α u) u (m.intIdx i) j) =
      fun u ↦ (2 * m.artDiff data.vel δ (m.intIdx i) j * ((u (m.intIdx i) - u j) / 2) -
        2 * m.artDiff data.vel δ (m.intIdx i) j *
          (α u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j)) +
        m.reacMat data.reac (m.intIdx i) j * (u (m.intIdx i) - u j) := by
    ext u; simp only [wbFlux]; ring
  rw [heq]
  exact (h1.sub h2).add h3

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ s.sup' hs (fun b ↦ f b x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun b ↦ f b x)) =
        fun x ↦ max (f a x) (s.sup' hs (fun b ↦ f b x)) := by
      ext x; exact Finset.sup'_cons (H := hs) (f := fun b ↦ f b x)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma continuous_finset_inf' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ s.inf' hs (fun b ↦ f b x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq : (fun x ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) (fun b ↦ f b x)) =
        fun x ↦ min (f a x) (s.inf' hs (fun b ↦ f b x)) := by
      ext x; exact Finset.inf'_cons (H := hs) (f := fun b ↦ f b x)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma continuous_wbLimitedFlux_of_continuous_mul (m : P1LagrangeMesh hmesh N M)
    (data : CDRData d) {δ : ℝ} (hδ : 0 < δ) (α : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (hαP : ∀ (k : Fin M) {l : Fin N}, l ∈ m.offDiagNbr (m.intIdx k) →
      Continuous (fun u ↦ α u (m.intIdx k) l * m.balFlux data u (m.intIdx k) l))
    (i : Fin M) {j : Fin N} (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    Continuous (fun u ↦ m.wbLimitedFlux data δ (α u) u (m.intIdx i) j) := by
  have hwbBar_cont : ∀ (k : Fin M) {l : Fin N}, l ∈ m.offDiagNbr (m.intIdx k) →
      Continuous (fun u ↦ m.wbBarState data δ (α u) u k l) := by
    intro k l hkl
    simp only [wbBarState, barState]
    have h1 : Continuous (fun u : Fin N → ℝ ↦
        (u l + u (m.intIdx k)) / 2 -
          m.convMat data.vel (m.intIdx k) l * (u l - u (m.intIdx k)) /
            (2 * m.artDiff data.vel δ (m.intIdx k) l)) := by fun_prop
    exact (h1.add (hαP k hkl)).add continuous_const
  have hwbFlux_cont := m.continuous_wbFlux_of_continuous_mul data δ α hαP i hij
  have hmax_cont : ∀ k : Fin M, Continuous (fun u ↦ m.wbBarMax data δ (α u) u k) := fun k ↦
    continuous_finset_sup' (m.offDiagNbr (m.intIdx k)) (m.nbr_nonempty_offDiag k)
      (fun l u ↦ m.wbBarState data δ (α u) u k l) fun l hl ↦ hwbBar_cont k hl
  have hmin_cont : ∀ k : Fin M, Continuous (fun u ↦ m.wbBarMin data δ (α u) u k) := fun k ↦
    continuous_finset_inf' (m.offDiagNbr (m.intIdx k)) (m.nbr_nonempty_offDiag k)
      (fun l u ↦ m.wbBarState data δ (α u) u k l) fun l hl ↦ hwbBar_cont k hl
  refine continuous_of_bound_at_zero hwbFlux_cont
    (fun u ↦ m.abs_wbLimitedFlux_le data hδ (α u) u i hij) ?_
  intro u₀ hf0
  have hbi := hwbBar_cont i hij
  have hmaxi := hmax_cont i
  have hmini := hmin_cont i
  dsimp only [wbLimitedFlux]
  simp_rw [dite_eq_left (show (m.intIdx i).1 < M from i.2)]
  by_cases hj : j.1 < M
  · simp_rw [dite_eq_left hj]
    let jM : Fin M := ⟨j.1, hj⟩
    have hji : m.intIdx i ∈ m.offDiagNbr (m.intIdx jM) := m.offDiagNbr_symm.mp hij
    have hbj := hwbBar_cont jM hji
    have hmaxj := hmax_cont jM
    have hminj := hmin_cont jM
    have hpos_branch : Continuous (fun u ↦
        min (m.wbFlux data δ (α u) u (m.intIdx i) j)
          (min (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMax data δ (α u) u i - m.wbBarState data δ (α u) u i j))
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarState data δ (α u) u jM (m.intIdx i) -
                m.wbBarMin data δ (α u) u jM)))) :=
      hwbFlux_cont.min ((continuous_const.mul (hmaxi.sub hbi)).min
        (continuous_const.mul (hbj.sub hminj)))
    have hneg_branch : Continuous (fun u ↦
        max (m.wbFlux data δ (α u) u (m.intIdx i) j)
          (max (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMin data δ (α u) u i - m.wbBarState data δ (α u) u i j))
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarState data δ (α u) u jM (m.intIdx i) -
                m.wbBarMax data δ (α u) u jM)))) :=
      hwbFlux_cont.max ((continuous_const.mul (hmini.sub hbi)).max
        (continuous_const.mul (hbj.sub hmaxj)))
    rcases lt_or_gt_of_ne hf0 with hneg | hpos
    · have hev : (fun u ↦
          if 0 < m.wbFlux data δ (α u) u (m.intIdx i) j then
            min (m.wbFlux data δ (α u) u (m.intIdx i) j)
              (min (2 * m.artDiff data.vel δ (m.intIdx i) j *
                  (m.wbBarMax data δ (α u) u i - m.wbBarState data δ (α u) u i j))
                (2 * m.artDiff data.vel δ (m.intIdx i) j *
                  (m.wbBarState data δ (α u) u jM (m.intIdx i) -
                    m.wbBarMin data δ (α u) u jM)))
          else if m.wbFlux data δ (α u) u (m.intIdx i) j = 0 then 0
          else
            max (m.wbFlux data δ (α u) u (m.intIdx i) j)
              (max (2 * m.artDiff data.vel δ (m.intIdx i) j *
                  (m.wbBarMin data δ (α u) u i - m.wbBarState data δ (α u) u i j))
                (2 * m.artDiff data.vel δ (m.intIdx i) j *
                  (m.wbBarState data δ (α u) u jM (m.intIdx i) -
                    m.wbBarMax data δ (α u) u jM)))) =ᶠ[𝓝 u₀]
          fun u ↦ max (m.wbFlux data δ (α u) u (m.intIdx i) j)
            (max (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMin data δ (α u) u i - m.wbBarState data δ (α u) u i j))
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarState data δ (α u) u jM (m.intIdx i) -
                  m.wbBarMax data δ (α u) u jM))) := by
        filter_upwards [(hwbFlux_cont.continuousAt.eventually_lt continuousAt_const hneg)]
          with u hu
        rw [ite_eq_right (not_lt.mpr hu.le), ite_eq_right hu.ne]
      exact hneg_branch.continuousAt.congr hev.symm
    · have hev : (fun u ↦
          if 0 < m.wbFlux data δ (α u) u (m.intIdx i) j then
            min (m.wbFlux data δ (α u) u (m.intIdx i) j)
              (min (2 * m.artDiff data.vel δ (m.intIdx i) j *
                  (m.wbBarMax data δ (α u) u i - m.wbBarState data δ (α u) u i j))
                (2 * m.artDiff data.vel δ (m.intIdx i) j *
                  (m.wbBarState data δ (α u) u jM (m.intIdx i) -
                    m.wbBarMin data δ (α u) u jM)))
          else if m.wbFlux data δ (α u) u (m.intIdx i) j = 0 then 0
          else
            max (m.wbFlux data δ (α u) u (m.intIdx i) j)
              (max (2 * m.artDiff data.vel δ (m.intIdx i) j *
                  (m.wbBarMin data δ (α u) u i - m.wbBarState data δ (α u) u i j))
                (2 * m.artDiff data.vel δ (m.intIdx i) j *
                  (m.wbBarState data δ (α u) u jM (m.intIdx i) -
                    m.wbBarMax data δ (α u) u jM)))) =ᶠ[𝓝 u₀]
          fun u ↦ min (m.wbFlux data δ (α u) u (m.intIdx i) j)
            (min (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMax data δ (α u) u i - m.wbBarState data δ (α u) u i j))
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarState data δ (α u) u jM (m.intIdx i) -
                  m.wbBarMin data δ (α u) u jM))) := by
        filter_upwards [(continuousAt_const.eventually_lt hwbFlux_cont.continuousAt hpos)]
          with u hu
        rw [ite_eq_left hu]
      exact hpos_branch.continuousAt.congr hev.symm
  · simp_rw [dite_eq_right hj]
    have hpos_branch : Continuous (fun u ↦
        min (m.wbFlux data δ (α u) u (m.intIdx i) j)
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarMax data δ (α u) u i - m.wbBarState data δ (α u) u i j))) :=
      hwbFlux_cont.min (continuous_const.mul (hmaxi.sub hbi))
    have hneg_branch : Continuous (fun u ↦
        max (m.wbFlux data δ (α u) u (m.intIdx i) j)
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarMin data δ (α u) u i - m.wbBarState data δ (α u) u i j))) :=
      hwbFlux_cont.max (continuous_const.mul (hmini.sub hbi))
    rcases lt_or_gt_of_ne hf0 with hneg | hpos
    · have hev : (fun u ↦
          if 0 < m.wbFlux data δ (α u) u (m.intIdx i) j then
            min (m.wbFlux data δ (α u) u (m.intIdx i) j)
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMax data δ (α u) u i - m.wbBarState data δ (α u) u i j))
          else if m.wbFlux data δ (α u) u (m.intIdx i) j = 0 then 0
          else
            max (m.wbFlux data δ (α u) u (m.intIdx i) j)
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMin data δ (α u) u i - m.wbBarState data δ (α u) u i j))) =ᶠ[𝓝 u₀]
          fun u ↦ max (m.wbFlux data δ (α u) u (m.intIdx i) j)
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMin data δ (α u) u i - m.wbBarState data δ (α u) u i j)) := by
        filter_upwards [(hwbFlux_cont.continuousAt.eventually_lt continuousAt_const hneg)]
          with u hu
        rw [ite_eq_right (not_lt.mpr hu.le), ite_eq_right hu.ne]
      exact hneg_branch.continuousAt.congr hev.symm
    · have hev : (fun u ↦
          if 0 < m.wbFlux data δ (α u) u (m.intIdx i) j then
            min (m.wbFlux data δ (α u) u (m.intIdx i) j)
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMax data δ (α u) u i - m.wbBarState data δ (α u) u i j))
          else if m.wbFlux data δ (α u) u (m.intIdx i) j = 0 then 0
          else
            max (m.wbFlux data δ (α u) u (m.intIdx i) j)
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMin data δ (α u) u i - m.wbBarState data δ (α u) u i j))) =ᶠ[𝓝 u₀]
          fun u ↦ min (m.wbFlux data δ (α u) u (m.intIdx i) j)
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMax data δ (α u) u i - m.wbBarState data δ (α u) u i j)) := by
        filter_upwards [(continuousAt_const.eventually_lt hwbFlux_cont.continuousAt hpos)]
          with u hu
        rw [ite_eq_left hu]
      exact hpos_branch.continuousAt.congr hev.symm

/-- Continuity of the well-balanced limited flux `f_{ij}^{s,*}(u)` on `ℝ^{N_h}`. -/
theorem continuous_wbLimitedFlux (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (i : Fin M) {j : Fin N} (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    Continuous (fun u ↦
      m.wbLimitedFlux data δ (m.corrFactor data δ u) u (m.intIdx i) j) :=
  m.continuous_wbLimitedFlux_of_continuous_mul data hδ (m.corrFactor data δ)
    (fun _ _ hkl ↦ m.continuous_corrFactor_mul_balFlux data hδ hkl) i hij

private lemma simplifiedBoundPlus_nonneg_of_load_nonpos (m : P1LagrangeMesh hmesh N M)
    (data : CDRData d) {δ : ℝ} (hδ : 0 < δ) (u : Fin N → ℝ) {i : Fin M} {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) (hb : m.loadVec data.src (m.intIdx i) ≤ 0) :
    0 ≤ m.simplifiedBoundPlus data δ u i j := by
  have hbar := (m.barState_mem_Icc data.vel hδ u hij).2
  have haC : 0 < m.lumpedConv data.vel δ (m.intIdx i) := m.lumpedConv_pos data.vel hδ i
  have hdiv : m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hb haC.le
  simp only [simplifiedBoundPlus]
  linarith

private lemma simplifiedBoundMinus_nonpos_of_load_nonneg (m : P1LagrangeMesh hmesh N M)
    (data : CDRData d) {δ : ℝ} (hδ : 0 < δ) (u : Fin N → ℝ) {i : Fin M} {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) (hb : 0 ≤ m.loadVec data.src (m.intIdx i)) :
    m.simplifiedBoundMinus data δ u i j ≤ 0 := by
  have hbar := (m.barState_mem_Icc data.vel hδ u hij).1
  have haC : 0 < m.lumpedConv data.vel δ (m.intIdx i) := m.lumpedConv_pos data.vel hδ i
  have hdiv : 0 ≤ m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i) :=
    div_nonneg hb haC.le
  simp only [simplifiedBoundMinus]
  linarith

private lemma continuous_simplifiedCorrFactor_mul_balFlux (m : P1LagrangeMesh hmesh N M)
    (data : CDRData d) {δ : ℝ} (hδ : 0 < δ) {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    Continuous (fun u ↦ m.simplifiedCorrFactor data δ u i j * m.balFlux data u i j) := by
  have hqplus_cont : ∀ (k : Fin M) (l : Fin N),
      Continuous (fun u ↦ m.simplifiedBoundPlus data δ u k l) := by
    intro k l
    simp only [simplifiedBoundPlus, barState]
    have h1 : Continuous (fun u : Fin N → ℝ ↦ max (u (m.intIdx k)) (u l)) := by fun_prop
    have h2 : Continuous (fun u : Fin N → ℝ ↦
        (u l + u (m.intIdx k)) / 2 -
          m.convMat data.vel (m.intIdx k) l * (u l - u (m.intIdx k)) /
            (2 * m.artDiff data.vel δ (m.intIdx k) l)) := by fun_prop
    exact (h1.sub h2).sub continuous_const
  have hqminus_cont : ∀ (k : Fin M) (l : Fin N),
      Continuous (fun u ↦ m.simplifiedBoundMinus data δ u k l) := by
    intro k l
    simp only [simplifiedBoundMinus, barState]
    have h1 : Continuous (fun u : Fin N → ℝ ↦ min (u (m.intIdx k)) (u l)) := by fun_prop
    have h2 : Continuous (fun u : Fin N → ℝ ↦
        (u l + u (m.intIdx k)) / 2 -
          m.convMat data.vel (m.intIdx k) l * (u l - u (m.intIdx k)) /
            (2 * m.artDiff data.vel δ (m.intIdx k) l)) := by fun_prop
    exact (h1.sub h2).sub continuous_const
  have hR_cont : ∀ {a b : Fin N}, b ∈ m.offDiagNbr a →
      Continuous (fun u ↦ m.simplifiedLimRatio data δ u a b * |m.balFlux data u a b|) :=
    fun hab ↦ m.continuous_piecewiseLimRatio_mul_abs_balFlux data
      (fun u k l ↦ m.simplifiedBoundPlus data δ u k l)
      (fun u k l ↦ m.simplifiedBoundMinus data δ u k l)
      hqplus_cont hqminus_cont
      (fun u _ _ hkl hb ↦ m.simplifiedBoundPlus_nonneg_of_load_nonpos data hδ u hkl hb)
      (fun u _ _ hkl hb ↦ m.simplifiedBoundMinus_nonpos_of_load_nonneg data hδ u hkl hb) hab
  have hP := m.continuous_balFlux data i j
  have hR1 := hR_cont hij
  have hR2 := hR_cont (m.offDiagNbr_symm.mp hij)
  refine continuous_of_bound_at_zero hP ?_ ?_
  · intro u
    rw [abs_mul]
    have hα := m.simplifiedCorrFactor_mem_Icc data hδ u hij
    rw [abs_of_nonneg hα.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hα.2
  · intro u₀ hp0
    have heq : (fun u ↦ m.simplifiedCorrFactor data δ u i j * m.balFlux data u i j) =
        fun u ↦ (SignType.sign (m.balFlux data u i j) : ℝ) *
          min (m.simplifiedLimRatio data δ u i j * |m.balFlux data u i j|)
            (m.simplifiedLimRatio data δ u j i * |m.balFlux data u j i|) := by
      ext u
      have hskew : m.balFlux data u j i = -m.balFlux data u i j := m.balFlux_skew data u j i
      have habs : |m.balFlux data u j i| = |m.balFlux data u i j| := by rw [hskew, abs_neg]
      rw [habs, ← min_mul_of_nonneg _ _ (abs_nonneg _)]
      change m.simplifiedCorrFactor data δ u i j * m.balFlux data u i j =
        (SignType.sign (m.balFlux data u i j) : ℝ) *
          (m.simplifiedCorrFactor data δ u i j * |m.balFlux data u i j|)
      rcases lt_trichotomy (m.balFlux data u i j) 0 with hneg | hzero | hpos
      · rw [sign_neg hneg, abs_of_neg hneg]
        simp only [SignType.coe_neg, SignType.coe_one]
        ring
      · simp [hzero]
      · rw [sign_pos hpos, abs_of_pos hpos]
        simp only [SignType.coe_one]
        ring
    rw [heq]
    have hsign_at : ContinuousAt (fun u ↦ (SignType.sign (m.balFlux data u i j) : ℝ)) u₀ := by
      rcases lt_or_gt_of_ne hp0 with hneg | hpos
      · have hev : (fun u ↦ (SignType.sign (m.balFlux data u i j) : ℝ)) =ᶠ[𝓝 u₀]
            fun _ ↦ (-1 : ℝ) := by
          filter_upwards [(hP.continuousAt.eventually_lt continuousAt_const hneg)] with u hu
          rw [sign_neg hu]; simp
        exact continuousAt_const.congr hev.symm
      · have hev : (fun u ↦ (SignType.sign (m.balFlux data u i j) : ℝ)) =ᶠ[𝓝 u₀]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [(continuousAt_const.eventually_lt hP.continuousAt hpos)] with u hu
          rw [sign_pos hu]; simp
        exact continuousAt_const.congr hev.symm
    exact hsign_at.mul (hR1.min hR2).continuousAt

/-- Continuity of the simplified fictitious-node-free limited flux `f_{ij}^{s,*}(u)`
(`\label{remark:simpler}`) on `ℝ^{N_h}`. -/
theorem continuous_simplified_wbLimitedFlux (m : P1LagrangeMesh hmesh N M) (data : CDRData d)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin M) {j : Fin N} (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    Continuous (fun u ↦
      m.wbLimitedFlux data δ (m.simplifiedCorrFactor data δ u) u (m.intIdx i) j) :=
  m.continuous_wbLimitedFlux_of_continuous_mul data hδ (m.simplifiedCorrFactor data δ)
    (fun _ _ hkl ↦ m.continuous_simplifiedCorrFactor_mul_balFlux data hδ hkl) i hij

/-- Weakly acute / nonpositive off-diagonal diffusion matrix condition:
`a_{ij}^D ≤ 0` for all `i ≠ j`. -/
def HasNonposOffDiagDiff (m : P1LagrangeMesh hmesh N M) (eps : ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → m.diffMat eps i j ≤ 0

/-- Diffusion-connectivity condition (`\label{eq:connect}`): from every interior node `i`,
there exists a simple path of interior nodes `i = i_0, i_1, ..., i_l` terminating at a Dirichlet
boundary node `k ≥ M` along nonzero entries of the diffusion matrix `A^D`. -/
def IsDiffConnected (m : P1LagrangeMesh hmesh N M) (eps : ℝ) : Prop :=
  ∀ i : Fin M, ∃ (l : ℕ) (path : Fin (l + 1) → Fin M) (k : Fin N),
    M ≤ k.1 ∧ path 0 = i ∧ Function.Injective path ∧
    (∀ r : Fin l, m.diffMat eps (m.intIdx (path r.castSucc)) (m.intIdx (path r.succ)) ≠ 0) ∧
    m.diffMat eps (m.intIdx (path (Fin.last l))) k ≠ 0

end P1LagrangeMesh

end Papers.arxiv_2401_03964
