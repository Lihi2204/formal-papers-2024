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

public import «Papers».arxiv_2401_03964.WellBalanced

/-!
# Well-Balanced Limited Fluxes, WMC Nonlinear Scheme, and Exact Equilibrium Preservation

This module formalizes Sections 4.4–4.6 (`\label{sec:well_balanced}`) of Knobloch, Kuzmin, and Jha
(`arXiv:2401.03964v1`):

1. **Division-free practical evaluation formulas (`\label{eq:alpha_rel1}`,
   `\label{eq:alpha_rel2}`)**:
   expressing $\alpha_{ij} P_{ij}$ and $R_{ij} |P_{ij}|$ without division by zero.
2. **Well-balanced limited fluxes $f_{ij}^{s,*}$ and corrected states $\bar{u}_{ij}^{s,*}$**:
   skew-symmetry on interior edges, magnitude bound $|f_{ij}^{s,*}| \le |f_{ij}^s|$, and local
   convexity bounds $\bar{u}_i^{\min} \le \bar{u}_{ij}^{s,*} \le \bar{u}_i^{\max}$
   (`\label{eq:constraints}`).
3. **Homogeneous WMC scheme (`\label{wmc}`) and bound-preserving fixed-point form (Remark 3)**:
   equivalence between the nonlinear residual equations `\label{mcl:bar}` and the fixed-point
   iteration with positive diagonal coefficient $a_i > 0$.
4. **Exact well-balanced preservation of constant-coefficient linear equilibria
   (Remark 4, `\label{remark:WB}`) and simplified fictitious-node-free limiter
   (Remark 5, `\label{remark:simpler}`)**:
   verifying $P_{ij} = (u_i - u_j)/2$, $\alpha_{ij} = 1$, $f_{ij}^s = f_{ij}^{s,*} = 0$, and
   $u_i = \hat{u}(\mathbf{x}_i)$ solves `\label{wmc}`, together with unconditional bar-state
   bounds for the simplified limiter $\tilde{\alpha}_{ij}$.

## Main declarations

* `Papers.arxiv_2401_03964.P1LagrangeMesh.corrFactor_mul_balFlux_eq`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.limRatio_mul_abs_balFlux_eq`:
  division-free formulas `\label{eq:alpha_rel1}` and `\label{eq:alpha_rel2}`.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.wbBarMin`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wbBarMax`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wbLimitedFlux`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wbCorrectedBarState`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wbCorrectedBarState_bounds`:
  well-balanced limited fluxes and local convexity bounds `\label{eq:constraints}`.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.IsWMCSolutionWith`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.IsWMCSolution`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.fixedPointDiag`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wmc_row_iff_fixedPoint`:
  homogeneous WMC nonlinear system and Remark 3 fixed-point equivalence.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.wellBalanced_linearEquilibrium`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.simplifiedCorrFactor`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.simplifiedWBBarState_bounds`:
  exact well-balancedness (Remark 4) and simplified fictitious-node-free limiter (Remark 5).

## Source correspondence

Corresponds to `AFC_Source_Terms.tex` (`arXiv:2401.03964v1`):
* `\label{eq:alpha_rel1}`, `\label{eq:alpha_rel2}`, `\label{eq:limited_flux}`,
  `\label{eq:constraints}`, `\label{eq:limited_flux2}`, `\label{wmc}`, `\label{mcl:bar}`,
  `\label{eq:wmc_bc}`, Remark 3, Remark 4 (`\label{remark:WB}`), Remark 5
  (`\label{remark:simpler}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_03964

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

namespace P1LagrangeMesh

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {N M : ℕ}

/-! ### 4. Division-Free Practical Formulas (`\label{eq:alpha_rel1}`, `\label{eq:alpha_rel2}`) -/

/-- Division-free formula `\label{eq:alpha_rel1}`:
`α_{ij} P_{ij} = sgn(P_{ij}) min{R_{ij} |P_{ij}|, R_{ji} |P_{ji}|}`. -/
theorem corrFactor_mul_balFlux_eq (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (u : Fin N → ℝ) (i j : Fin N) :
    m.corrFactor data δ u i j * m.balFlux data u i j =
      SignType.sign (m.balFlux data u i j) *
        min (m.limRatio data δ u i j * |m.balFlux data u i j|)
          (m.limRatio data δ u j i * |m.balFlux data u j i|) := by
  have hskew : m.balFlux data u j i = -m.balFlux data u i j := m.balFlux_skew data u j i
  have habs : |m.balFlux data u j i| = |m.balFlux data u i j| := by rw [hskew, abs_neg]
  rw [habs, ← min_mul_of_nonneg _ _ (abs_nonneg _)]
  change m.corrFactor data δ u i j * m.balFlux data u i j =
    (SignType.sign (m.balFlux data u i j) : ℝ) *
      (m.corrFactor data δ u i j * |m.balFlux data u i j|)
  rcases lt_trichotomy (m.balFlux data u i j) 0 with hneg | hzero | hpos
  · rw [sign_neg hneg, abs_of_neg hneg]
    simp only [SignType.coe_neg, SignType.coe_one]
    ring
  · simp [hzero]
  · rw [sign_pos hpos, abs_of_pos hpos]
    simp only [SignType.coe_one]
    ring

/-- Division-free formula `\label{eq:alpha_rel2}` for interior nodes `i : Fin M`:
`R_{ij} |P_{ij}| = sgn(P_{ij}) min{P_{ij}, Q_{ij}^+}` if `b_i < 0` or (`b_i = 0` and `P_{ij} ≥ 0`),
and `sgn(P_{ij}) max{P_{ij}, Q_{ij}^-}` if `b_i > 0` or (`b_i = 0` and `P_{ij} ≤ 0`). -/
theorem limRatio_mul_abs_balFlux_eq (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    m.limRatio data δ u (m.intIdx i) j * |m.balFlux data u (m.intIdx i) j| =
      if m.loadVec data.src (m.intIdx i) < 0 ∨
          (m.loadVec data.src (m.intIdx i) = 0 ∧ 0 ≤ m.balFlux data u (m.intIdx i) j) then
        (SignType.sign (m.balFlux data u (m.intIdx i) j) : ℝ) *
          min (m.balFlux data u (m.intIdx i) j) (m.boundPlus data δ u i j)
      else
        (SignType.sign (m.balFlux data u (m.intIdx i) j) : ℝ) *
          max (m.balFlux data u (m.intIdx i) j) (m.boundMinus data δ u i j) := by
  have hi_lt : (m.intIdx i).1 < M := i.2
  split_ifs with hcond
  · have hbi : m.loadVec data.src (m.intIdx i) ≤ 0 := by
      rcases hcond with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    have hqp : 0 ≤ m.boundPlus data δ u i j :=
      m.boundPlus_nonneg_of_load_nonpos data hδ u hij hbi
    by_cases hp_gt : m.boundPlus data δ u i j < m.balFlux data u (m.intIdx i) j
    · have hp_pos : 0 < m.balFlux data u (m.intIdx i) j := lt_of_le_of_lt hqp hp_gt
      have hR : m.limRatio data δ u (m.intIdx i) j =
          m.boundPlus data δ u i j / m.balFlux data u (m.intIdx i) j := by
        dsimp only [limRatio]
        rw [dite_eq_left hi_lt]
        exact ite_eq_left ⟨hbi, hp_gt⟩
      rw [hR, abs_of_pos hp_pos, div_mul_cancel₀ _ hp_pos.ne', sign_pos hp_pos,
        min_eq_right hp_gt.le]
      simp
    · have hp_le : m.balFlux data u (m.intIdx i) j ≤ m.boundPlus data δ u i j :=
        not_lt.mp hp_gt
      have hR : m.limRatio data δ u (m.intIdx i) j = 1 := by
        have hnot2 : ¬(0 ≤ m.loadVec data.src (m.intIdx i) ∧
            m.balFlux data u (m.intIdx i) j < m.boundMinus data δ u i j) := by
          intro h2
          have hqm := m.boundMinus_nonpos_of_load_nonneg data hδ u hij h2.1
          rcases hcond with hlt | ⟨_, hp0⟩
          · linarith
          · linarith [h2.2]
        dsimp only [limRatio]
        rw [dite_eq_left hi_lt]
        change (if m.loadVec data.src (m.intIdx i) ≤ 0 ∧
              m.boundPlus data δ u i j < m.balFlux data u (m.intIdx i) j then _
            else if 0 ≤ m.loadVec data.src (m.intIdx i) ∧
              m.balFlux data u (m.intIdx i) j < m.boundMinus data δ u i j then _ else 1) = 1
        rw [ite_eq_right (fun h1 ↦ hp_gt h1.2), ite_eq_right hnot2]
      rw [hR, one_mul, min_eq_left hp_le]
      rcases lt_trichotomy (m.balFlux data u (m.intIdx i) j) 0 with hneg | hzero | hpos
      · rw [sign_neg hneg, abs_of_neg hneg]; simp
      · simp [hzero]
      · rw [sign_pos hpos, abs_of_pos hpos]; simp
  · push Not at hcond
    have hbi : 0 ≤ m.loadVec data.src (m.intIdx i) := hcond.1
    have hqm : m.boundMinus data δ u i j ≤ 0 :=
      m.boundMinus_nonpos_of_load_nonneg data hδ u hij hbi
    by_cases hp_lt : m.balFlux data u (m.intIdx i) j < m.boundMinus data δ u i j
    · have hp_neg : m.balFlux data u (m.intIdx i) j < 0 := lt_of_lt_of_le hp_lt hqm
      have hR : m.limRatio data δ u (m.intIdx i) j =
          m.boundMinus data δ u i j / m.balFlux data u (m.intIdx i) j := by
        have hnot1 : ¬(m.loadVec data.src (m.intIdx i) ≤ 0 ∧
            m.boundPlus data δ u i j < m.balFlux data u (m.intIdx i) j) := by
          intro h1
          have hqp := m.boundPlus_nonneg_of_load_nonpos data hδ u hij h1.1
          linarith [h1.2]
        dsimp only [limRatio]
        rw [dite_eq_left hi_lt]
        change (if m.loadVec data.src (m.intIdx i) ≤ 0 ∧
              m.boundPlus data δ u i j < m.balFlux data u (m.intIdx i) j then _
            else if 0 ≤ m.loadVec data.src (m.intIdx i) ∧
              m.balFlux data u (m.intIdx i) j < m.boundMinus data δ u i j then
              m.boundMinus data δ u i j / m.balFlux data u (m.intIdx i) j else 1) = _
        rw [ite_eq_right hnot1, ite_eq_left ⟨hbi, hp_lt⟩]
      rw [hR, abs_of_neg hp_neg, sign_neg hp_neg, max_eq_right hp_lt.le]
      have hdiv : m.boundMinus data δ u i j / m.balFlux data u (m.intIdx i) j *
          -m.balFlux data u (m.intIdx i) j = -m.boundMinus data δ u i j := by
        field_simp [hp_neg.ne]
      rw [hdiv]
      simp
    · have hp_ge : m.boundMinus data δ u i j ≤ m.balFlux data u (m.intIdx i) j :=
        not_lt.mp hp_lt
      have hR : m.limRatio data δ u (m.intIdx i) j = 1 := by
        have hnot1 : ¬(m.loadVec data.src (m.intIdx i) ≤ 0 ∧
            m.boundPlus data δ u i j < m.balFlux data u (m.intIdx i) j) := by
          intro h1
          have hbi0 : m.loadVec data.src (m.intIdx i) = 0 := le_antisymm h1.1 hbi
          have hqp := m.boundPlus_nonneg_of_load_nonpos data hδ u hij h1.1
          have hp0 : 0 ≤ m.balFlux data u (m.intIdx i) j := le_trans hqp h1.2.le
          exact (not_le.mpr (hcond.2 hbi0)) hp0
        dsimp only [limRatio]
        rw [dite_eq_left hi_lt]
        change (if m.loadVec data.src (m.intIdx i) ≤ 0 ∧
              m.boundPlus data δ u i j < m.balFlux data u (m.intIdx i) j then _
            else if 0 ≤ m.loadVec data.src (m.intIdx i) ∧
              m.balFlux data u (m.intIdx i) j < m.boundMinus data δ u i j then _ else 1) = 1
        rw [ite_eq_right hnot1, ite_eq_right (fun h2 ↦ hp_lt h2.2)]
      rw [hR, one_mul, max_eq_left hp_ge]
      rcases lt_trichotomy (m.balFlux data u (m.intIdx i) j) 0 with hneg | hzero | hpos
      · rw [sign_neg hneg, abs_of_neg hneg]; simp
      · simp [hzero]
      · rw [sign_pos hpos, abs_of_pos hpos]; simp

/-! ### 5. Well-Balanced Limited Fluxes, WMC Scheme, and Well-Balancedness -/

/-- Minimum of source-modified bar states `ū_i^{min} = min_{j ∈ 𝒩_i \ {i}} ū_{ij}^s`. -/
def wbBarMin (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) : ℝ :=
  (m.offDiagNbr (m.intIdx i)).inf' (m.nbr_nonempty_offDiag i) (m.wbBarState data δ α u i)

/-- Maximum of source-modified bar states `ū_i^{max} = max_{j ∈ 𝒩_i \ {i}} ū_{ij}^s`. -/
def wbBarMax (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) : ℝ :=
  (m.offDiagNbr (m.intIdx i)).sup' (m.nbr_nonempty_offDiag i) (m.wbBarState data δ α u i)

/-- Well-balanced limited flux `f_{ij}^{s,*}` (`\label{eq:limited_flux}` for interior-interior
edges and `\label{eq:limited_flux2}` for interior-boundary edges; `0` otherwise). -/
def wbLimitedFlux (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if hi : i.1 < M then
    let iM : Fin M := ⟨i.1, hi⟩
    let fijs := m.wbFlux data δ α u i j
    let dij := m.artDiff data.vel δ i j
    let ubarij := m.wbBarState data δ α u iM j
    if hj : j.1 < M then
      let jM : Fin M := ⟨j.1, hj⟩
      let ubarji := m.wbBarState data δ α u jM i
      if 0 < fijs then
        min fijs (min (2 * dij * (m.wbBarMax data δ α u iM - ubarij))
          (2 * dij * (ubarji - m.wbBarMin data δ α u jM)))
      else if fijs = 0 then 0
      else
        max fijs (max (2 * dij * (m.wbBarMin data δ α u iM - ubarij))
          (2 * dij * (ubarji - m.wbBarMax data δ α u jM)))
    else
      if 0 < fijs then
        min fijs (2 * dij * (m.wbBarMax data δ α u iM - ubarij))
      else if fijs = 0 then 0
      else
        max fijs (2 * dij * (m.wbBarMin data δ α u iM - ubarij))
  else 0

theorem wbLimitedFlux_skew_interior (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    {α : Fin N → Fin N → ℝ} (hα : ∀ i j, α i j = α j i) (u : Fin N → ℝ) (i j : Fin M) :
    m.wbLimitedFlux data δ α u (m.intIdx i) (m.intIdx j) =
      -m.wbLimitedFlux data δ α u (m.intIdx j) (m.intIdx i) := by
  have hf : m.wbFlux data δ α u (m.intIdx j) (m.intIdx i) =
      -m.wbFlux data δ α u (m.intIdx i) (m.intIdx j) :=
    m.wbFlux_skew data δ hα u (m.intIdx j) (m.intIdx i)
  have hd : m.artDiff data.vel δ (m.intIdx j) (m.intIdx i) =
      m.artDiff data.vel δ (m.intIdx i) (m.intIdx j) :=
    m.artDiff_symm data.vel δ (m.intIdx j) (m.intIdx i)
  dsimp only [wbLimitedFlux]
  rw [dite_eq_left (show (m.intIdx i).1 < M from i.2),
    dite_eq_left (show (m.intIdx j).1 < M from j.2),
    dite_eq_left (show (m.intIdx j).1 < M from j.2),
    dite_eq_left (show (m.intIdx i).1 < M from i.2)]
  change (if 0 < m.wbFlux data δ α u (m.intIdx i) (m.intIdx j) then _ else _) =
    -(if 0 < m.wbFlux data δ α u (m.intIdx j) (m.intIdx i) then _ else _)
  simp_rw [hf, hd]
  have hneg_min : ∀ a b : ℝ, -min a b = max (-a) (-b) := fun a b ↦ by rw [max_neg_neg]
  have hneg_max : ∀ a b : ℝ, -max a b = min (-a) (-b) := fun a b ↦ by rw [min_neg_neg]
  rcases lt_trichotomy (m.wbFlux data δ α u (m.intIdx i) (m.intIdx j)) 0 with hneg | hzero | hpos
  · have h1 : ¬0 < m.wbFlux data δ α u (m.intIdx i) (m.intIdx j) := not_lt.mpr hneg.le
    have h2 : m.wbFlux data δ α u (m.intIdx i) (m.intIdx j) ≠ 0 := hneg.ne
    have h3 : 0 < -m.wbFlux data δ α u (m.intIdx i) (m.intIdx j) := neg_pos.mpr hneg
    simp only [h1, h2, h3, ↓reduceIte]
    rw [hneg_min, hneg_min, neg_neg]
    congr 1
    rw [max_comm]
    congr 1 <;> ring
  · simp [hzero]
  · have h1 : ¬0 < -m.wbFlux data δ α u (m.intIdx i) (m.intIdx j) := by linarith
    have h2 : -m.wbFlux data δ α u (m.intIdx i) (m.intIdx j) ≠ 0 := by linarith
    simp only [hpos, h1, h2, ↓reduceIte]
    rw [hneg_max, hneg_max, neg_neg]
    congr 1
    rw [min_comm]
    congr 1 <;> ring

/-- Magnitude bound `|f_{ij}^{s,*}| ≤ |f_{ij}^s|` for all interior nodes `i : Fin M` and
neighbors `j ∈ 𝒩_i \ {i}`. -/
theorem abs_wbLimitedFlux_le (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    |m.wbLimitedFlux data δ α u (m.intIdx i) j| ≤ |m.wbFlux data δ α u (m.intIdx i) j| := by
  have hd : 0 < m.artDiff data.vel δ (m.intIdx i) j := m.artDiff_offDiag_pos data.vel hδ hij
  have h2d : 0 ≤ 2 * m.artDiff data.vel δ (m.intIdx i) j := by linarith
  have hbar_lo : m.wbBarMin data δ α u i ≤ m.wbBarState data δ α u i j :=
    Finset.inf'_le _ hij
  have hbar_hi : m.wbBarState data δ α u i j ≤ m.wbBarMax data δ α u i :=
    Finset.le_sup' _ hij
  dsimp only [wbLimitedFlux]
  rw [dite_eq_left (show (m.intIdx i).1 < M from i.2)]
  by_cases hj : j.1 < M
  · rw [dite_eq_left hj]
    let jM : Fin M := ⟨j.1, hj⟩
    have hji : m.intIdx i ∈ m.offDiagNbr (m.intIdx jM) := m.offDiagNbr_symm.mp hij
    change |if 0 < m.wbFlux data δ α u (m.intIdx i) j then
        min (m.wbFlux data δ α u (m.intIdx i) j)
          (min (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j))
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMin data δ α u jM)))
      else if m.wbFlux data δ α u (m.intIdx i) j = 0 then 0
      else
        max (m.wbFlux data δ α u (m.intIdx i) j)
          (max (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j))
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMax data δ α u jM)))| ≤
      |m.wbFlux data δ α u (m.intIdx i) j|
    rcases lt_trichotomy (m.wbFlux data δ α u (m.intIdx i) j) 0 with hneg | hzero | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne]
      have hnonpos : max (m.wbFlux data δ α u (m.intIdx i) j)
          (max (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j))
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMax data δ α u jM))) ≤ 0 :=
        max_le hneg.le (max_le
          (mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr hbar_lo))
          (mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr (Finset.le_sup' _ hji))))
      rw [abs_of_nonpos hnonpos, abs_of_neg hneg]
      exact neg_le_neg (le_max_left _ _)
    · rw [ite_eq_right (by linarith), ite_eq_left hzero]
      simp [hzero]
    · rw [ite_eq_left hpos]
      have hnonneg : 0 ≤ min (m.wbFlux data δ α u (m.intIdx i) j)
          (min (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j))
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMin data δ α u jM))) :=
        le_min hpos.le (le_min
          (mul_nonneg h2d (sub_nonneg.mpr hbar_hi))
          (mul_nonneg h2d (sub_nonneg.mpr (Finset.inf'_le _ hji))))
      rw [abs_of_nonneg hnonneg, abs_of_pos hpos]
      exact min_le_left _ _
  · rw [dite_eq_right hj]
    change |if 0 < m.wbFlux data δ α u (m.intIdx i) j then
        min (m.wbFlux data δ α u (m.intIdx i) j)
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j))
      else if m.wbFlux data δ α u (m.intIdx i) j = 0 then 0
      else
        max (m.wbFlux data δ α u (m.intIdx i) j)
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j))| ≤
      |m.wbFlux data δ α u (m.intIdx i) j|
    rcases lt_trichotomy (m.wbFlux data δ α u (m.intIdx i) j) 0 with hneg | hzero | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne]
      have hnonpos : max (m.wbFlux data δ α u (m.intIdx i) j)
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j)) ≤ 0 :=
        max_le hneg.le (mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr hbar_lo))
      rw [abs_of_nonpos hnonpos, abs_of_neg hneg]
      exact neg_le_neg (le_max_left _ _)
    · rw [ite_eq_right (by linarith), ite_eq_left hzero]
      simp [hzero]
    · rw [ite_eq_left hpos]
      have hnonneg : 0 ≤ min (m.wbFlux data δ α u (m.intIdx i) j)
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j)) :=
        le_min hpos.le (mul_nonneg h2d (sub_nonneg.mpr hbar_hi))
      rw [abs_of_nonneg hnonneg, abs_of_pos hpos]
      exact min_le_left _ _

/-- Flux-corrected intermediate state `ū_{ij}^{s,*} = ū_{ij}^s + f_{ij}^{s,*} / (2 d_{ij})`. -/
def wbCorrectedBarState (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) (j : Fin N) : ℝ :=
  m.wbBarState data δ α u i j +
    m.wbLimitedFlux data δ α u (m.intIdx i) j / (2 * m.artDiff data.vel δ (m.intIdx i) j)

/-- Convexity / local bound preservation (`\label{eq:constraints}`):
`ū_i^{min} ≤ ū_{ij}^{s,*} ≤ ū_i^{max}` for all `i : Fin M` and `j ∈ 𝒩_i \ {i}`. -/
theorem wbCorrectedBarState_bounds (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    m.wbBarMin data δ α u i ≤ m.wbCorrectedBarState data δ α u i j ∧
      m.wbCorrectedBarState data δ α u i j ≤ m.wbBarMax data δ α u i := by
  have hd : 0 < m.artDiff data.vel δ (m.intIdx i) j := m.artDiff_offDiag_pos data.vel hδ hij
  have h2d : 0 < 2 * m.artDiff data.vel δ (m.intIdx i) j := by linarith
  have hbar_lo : m.wbBarMin data δ α u i ≤ m.wbBarState data δ α u i j :=
    Finset.inf'_le _ hij
  have hbar_hi : m.wbBarState data δ α u i j ≤ m.wbBarMax data δ α u i :=
    Finset.le_sup' _ hij
  dsimp only [wbCorrectedBarState, wbLimitedFlux]
  rw [dite_eq_left (show (m.intIdx i).1 < M from i.2)]
  by_cases hj : j.1 < M
  · rw [dite_eq_left hj]
    let jM : Fin M := ⟨j.1, hj⟩
    have hji : m.intIdx i ∈ m.offDiagNbr (m.intIdx jM) := m.offDiagNbr_symm.mp hij
    change m.wbBarMin data δ α u i ≤ m.wbBarState data δ α u i j +
        (if 0 < m.wbFlux data δ α u (m.intIdx i) j then
          min (m.wbFlux data δ α u (m.intIdx i) j)
            (min (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j))
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMin data δ α u jM)))
        else if m.wbFlux data δ α u (m.intIdx i) j = 0 then 0
        else
          max (m.wbFlux data δ α u (m.intIdx i) j)
            (max (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j))
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMax data δ α u jM)))) /
          (2 * m.artDiff data.vel δ (m.intIdx i) j) ∧
      m.wbBarState data δ α u i j +
        (if 0 < m.wbFlux data δ α u (m.intIdx i) j then
          min (m.wbFlux data δ α u (m.intIdx i) j)
            (min (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j))
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMin data δ α u jM)))
        else if m.wbFlux data δ α u (m.intIdx i) j = 0 then 0
        else
          max (m.wbFlux data δ α u (m.intIdx i) j)
            (max (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j))
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMax data δ α u jM)))) /
          (2 * m.artDiff data.vel δ (m.intIdx i) j) ≤ m.wbBarMax data δ α u i
    rcases lt_trichotomy (m.wbFlux data δ α u (m.intIdx i) j) 0 with hneg | hzero | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne]
      have hnonpos : max (m.wbFlux data δ α u (m.intIdx i) j)
          (max (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j))
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMax data δ α u jM))) ≤ 0 :=
        max_le hneg.le (max_le
          (mul_nonpos_of_nonneg_of_nonpos h2d.le (sub_nonpos.mpr hbar_lo))
          (mul_nonpos_of_nonneg_of_nonpos h2d.le (sub_nonpos.mpr (Finset.le_sup' _ hji))))
      constructor
      · have hge : (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j) *
            (2 * m.artDiff data.vel δ (m.intIdx i) j) ≤
            max (m.wbFlux data δ α u (m.intIdx i) j)
              (max (2 * m.artDiff data.vel δ (m.intIdx i) j *
                  (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j))
                (2 * m.artDiff data.vel δ (m.intIdx i) j *
                  (m.wbBarState data δ α u jM (m.intIdx i) -
                    m.wbBarMax data δ α u jM))) := by
          rw [mul_comm]
          exact (le_max_left _ _).trans (le_max_right _ _)
        have hdiv := (le_div_iff₀ h2d).mpr hge
        linarith
      · exact add_le_of_le_of_nonpos hbar_hi (div_nonpos_of_nonpos_of_nonneg hnonpos h2d.le)
    · rw [ite_eq_right (by linarith), ite_eq_left hzero, zero_div, add_zero]
      exact ⟨hbar_lo, hbar_hi⟩
    · rw [ite_eq_left hpos]
      have hnonneg : 0 ≤ min (m.wbFlux data δ α u (m.intIdx i) j)
          (min (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j))
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMin data δ α u jM))) :=
        le_min hpos.le (le_min
          (mul_nonneg h2d.le (sub_nonneg.mpr hbar_hi))
          (mul_nonneg h2d.le (sub_nonneg.mpr (Finset.inf'_le _ hji))))
      constructor
      · exact le_add_of_le_of_nonneg hbar_lo (div_nonneg hnonneg h2d.le)
      · have hle : min (m.wbFlux data δ α u (m.intIdx i) j)
            (min (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j))
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMin data δ α u jM))) ≤
            (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j) *
              (2 * m.artDiff data.vel δ (m.intIdx i) j) := by
          rw [mul_comm]
          exact (min_le_right _ _).trans (min_le_left _ _)
        have hdiv := (div_le_iff₀ h2d).mpr hle
        linarith
  · rw [dite_eq_right hj]
    change m.wbBarMin data δ α u i ≤ m.wbBarState data δ α u i j +
        (if 0 < m.wbFlux data δ α u (m.intIdx i) j then
          min (m.wbFlux data δ α u (m.intIdx i) j)
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j))
        else if m.wbFlux data δ α u (m.intIdx i) j = 0 then 0
        else
          max (m.wbFlux data δ α u (m.intIdx i) j)
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j))) /
          (2 * m.artDiff data.vel δ (m.intIdx i) j) ∧
      m.wbBarState data δ α u i j +
        (if 0 < m.wbFlux data δ α u (m.intIdx i) j then
          min (m.wbFlux data δ α u (m.intIdx i) j)
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j))
        else if m.wbFlux data δ α u (m.intIdx i) j = 0 then 0
        else
          max (m.wbFlux data δ α u (m.intIdx i) j)
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j))) /
          (2 * m.artDiff data.vel δ (m.intIdx i) j) ≤ m.wbBarMax data δ α u i
    rcases lt_trichotomy (m.wbFlux data δ α u (m.intIdx i) j) 0 with hneg | hzero | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne]
      have hnonpos : max (m.wbFlux data δ α u (m.intIdx i) j)
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j)) ≤ 0 :=
        max_le hneg.le (mul_nonpos_of_nonneg_of_nonpos h2d.le (sub_nonpos.mpr hbar_lo))
      constructor
      · have hge : (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j) *
            (2 * m.artDiff data.vel δ (m.intIdx i) j) ≤
            max (m.wbFlux data δ α u (m.intIdx i) j)
              (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbBarMin data δ α u i - m.wbBarState data δ α u i j)) := by
          rw [mul_comm]
          exact le_max_right _ _
        have hdiv := (le_div_iff₀ h2d).mpr hge
        linarith
      · exact add_le_of_le_of_nonpos hbar_hi (div_nonpos_of_nonpos_of_nonneg hnonpos h2d.le)
    · rw [ite_eq_right (by linarith), ite_eq_left hzero, zero_div, add_zero]
      exact ⟨hbar_lo, hbar_hi⟩
    · rw [ite_eq_left hpos]
      have hnonneg : 0 ≤ min (m.wbFlux data δ α u (m.intIdx i) j)
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j)) :=
        le_min hpos.le (mul_nonneg h2d.le (sub_nonneg.mpr hbar_hi))
      constructor
      · exact le_add_of_le_of_nonneg hbar_lo (div_nonneg hnonneg h2d.le)
      · have hle : min (m.wbFlux data δ α u (m.intIdx i) j)
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j)) ≤
            (m.wbBarMax data δ α u i - m.wbBarState data δ α u i j) *
              (2 * m.artDiff data.vel δ (m.intIdx i) j) := by
          rw [mul_comm]
          exact min_le_right _ _
        have hdiv := (div_le_iff₀ h2d).mpr hle
        linarith

/-- Well-balanced monolithic convex limiting (WMC) nonlinear system (`\label{wmc}`:
`\label{mcl:bar}` + `\label{eq:wmc_bc}`) for a general symmetric correction factor `α`. -/
def IsWMCSolutionWith (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (α : (Fin N → ℝ) → Fin N → Fin N → ℝ) (u : Fin N → ℝ) : Prop :=
  (∀ i : Fin M,
    m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) -
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbCorrectedBarState data δ (α u) u i j - u (m.intIdx i)) -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i))) = 0) ∧
  (∀ i : Fin N, M ≤ i.1 → u i = data.bc (m.node i))

/-- Standard well-balanced monolithic convex limiting (WMC) solution using `corrFactor`
(`\label{wmc}`). -/
def IsWMCSolution (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (u : Fin N → ℝ) : Prop :=
  m.IsWMCSolutionWith data δ (m.corrFactor data δ) u

/-- Fixed-point diagonal coefficient `a_i = a_i^R + a_i^C - ∑_{j ∈ 𝒩_i \ {i}} a_{ij}^D` (Remark 3).
-/
def fixedPointDiag (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ) (i : Fin M) : ℝ :=
  m.lumpedReac data.reac (m.intIdx i) + m.lumpedConv data.vel δ (m.intIdx i) -
    ∑ j ∈ m.offDiagNbr (m.intIdx i), m.diffMat data.eps (m.intIdx i) j

theorem fixedPointDiag_pos (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : ∀ i j : Fin N, i ≠ j → m.diffMat data.eps i j ≤ 0) (i : Fin M) :
    0 < m.fixedPointDiag data δ i := by
  have haR : 0 ≤ m.lumpedReac data.reac (m.intIdx i) := m.lumpedReac_nonneg hc (m.intIdx i)
  have haC : 0 < m.lumpedConv data.vel δ (m.intIdx i) := m.lumpedConv_pos data.vel hδ i
  have haD : ∑ j ∈ m.offDiagNbr (m.intIdx i), m.diffMat data.eps (m.intIdx i) j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ hdiff _ _ (m.mem_offDiagNbr_iff.mp hj).1.symm
  simp only [fixedPointDiag]
  linarith

/-- Equivalence between the WMC equation (`\label{mcl:bar}`) and the bound-preserving fixed-point
update `u_i = (1 / a_i) ∑_{j ∈ 𝒩_i \ {i}} [2 d_{ij} ū_{ij}^{s,*} - a_{ij}^D u_j]` (Remark 3). -/
theorem wmc_row_iff_fixedPoint (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : ∀ i j : Fin N, i ≠ j → m.diffMat data.eps i j ≤ 0)
    (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) :
    (m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) -
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbCorrectedBarState data δ α u i j - u (m.intIdx i)) -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i))) = 0) ↔
    u (m.intIdx i) = (1 / m.fixedPointDiag data δ i) *
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (2 * m.artDiff data.vel δ (m.intIdx i) j * m.wbCorrectedBarState data δ α u i j -
          m.diffMat data.eps (m.intIdx i) j * u j) := by
  have hai : m.fixedPointDiag data δ i ≠ 0 := (m.fixedPointDiag_pos hc hδ hdiff i).ne'
  have hexpand :
      m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) -
        ∑ j ∈ m.offDiagNbr (m.intIdx i),
          (2 * m.artDiff data.vel δ (m.intIdx i) j *
              (m.wbCorrectedBarState data δ α u i j - u (m.intIdx i)) -
            m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i))) =
      m.fixedPointDiag data δ i * u (m.intIdx i) -
        ∑ j ∈ m.offDiagNbr (m.intIdx i),
          (2 * m.artDiff data.vel δ (m.intIdx i) j * m.wbCorrectedBarState data δ α u i j -
            m.diffMat data.eps (m.intIdx i) j * u j) := by
    have hpt : ∀ j ∈ m.offDiagNbr (m.intIdx i),
        2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbCorrectedBarState data δ α u i j - u (m.intIdx i)) -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) =
        (2 * m.artDiff data.vel δ (m.intIdx i) j * m.wbCorrectedBarState data δ α u i j -
            m.diffMat data.eps (m.intIdx i) j * u j) -
          (2 * m.artDiff data.vel δ (m.intIdx i) j -
            m.diffMat data.eps (m.intIdx i) j) * u (m.intIdx i) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib]
    simp only [fixedPointDiag, lumpedConv, Finset.sum_sub_distrib, sub_mul, add_mul]
    ring
  rw [hexpand]
  constructor
  · intro h
    have hmul : m.fixedPointDiag data δ i * u (m.intIdx i) =
        ∑ j ∈ m.offDiagNbr (m.intIdx i),
          (2 * m.artDiff data.vel δ (m.intIdx i) j * m.wbCorrectedBarState data δ α u i j -
            m.diffMat data.eps (m.intIdx i) j * u j) := by linarith
    rw [← hmul, one_div, inv_mul_cancel_left₀ hai]
  · intro h
    rw [h, ← mul_assoc, mul_one_div_cancel hai, one_mul, sub_self]

private lemma integrableOn_finsetSum_wb {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      have ha_int : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a I)
      have hI_int : IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      exact ha_int.add hI_int

private lemma setIntegral_finsetSum_wb {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    (∫ x in s, ∑ i ∈ I, f i x ∂μ) = ∑ i ∈ I, ∫ x in s, f i x ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      have ha_int : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a I)
      have hI_int : IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ :=
        integrableOn_finsetSum_wb I fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add ha_int hI_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [NeZero d] in
private lemma integrableOn_inner_memLp_wb {f g : Euc[d] → Euc[d]}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    IntegrableOn (fun x ↦ inner ℝ (f x) (g x)) Ω volume := by
  have hpt : (fun x ↦ inner ℝ (f x) (g x)) =
      fun x ↦ ∑ c : Fin d, (f x).ofLp c * (g x).ofLp c := by
    ext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [mul_comm]
  rw [hpt]
  refine integrableOn_finsetSum_wb Finset.univ fun c _ ↦ ?_
  exact FiniteElement.integrableOn_mul_of_memLp
    ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hf)
    ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hg)

/-- Integration by parts against a constant vector field `w` for any interior `P₁` basis function
`φ_i`: `∫_Ω ∇_h φ_i ⋅ w dx = 0`. -/
theorem setIntegral_piecewiseGrad_inner_const_eq_zero (m : P1LagrangeMesh hmesh N M)
    (i : Fin M) (w : Euc[d]) :
    ∫ x in Ω, inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x) w = 0 := by
  have hint : IntegrableOn (fun x ↦
      inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x) w) Ω volume := by
    have hfin : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
    exact integrableOn_inner_memLp_wb
      (FiniteElement.memLp_piecewiseGrad hmesh (m.basis (m.intIdx i))) (memLp_const w)
  rw [hmesh.setIntegral_eq_sum_closedInterior hint]
  have hcell : ∀ T ∈ mesh,
      ∫ x in T.closedInterior, inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x) w =
        ∑ k : Fin (d + 1), ∫ x in FiniteElement.simplexFace T k,
          (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
            inner ℝ w (FiniteElement.simplexOutwardNormal T k)
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
    intro T hT
    let pi := (FiniteElement.localPolyRep hT (m.basis (m.intIdx i)) : Euc[d] → ℝ)
    let Φ : Euc[d] → Euc[d] := fun x ↦ pi x • w
    have hpi_c1 : ContDiff ℝ 1 pi :=
      (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule
        (FiniteElement.localPolyRep hT (m.basis (m.intIdx i))).2).contDiff.of_le le_top
    have hΦ_c1 : ContDiff ℝ 1 Φ := hpi_c1.smul contDiff_const
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have htr : ∀ x ∈ interior T.closedInterior,
        LinearMap.trace ℝ Euc[d] (fderiv ℝ Φ x : Euc[d] →ₗ[ℝ] Euc[d]) =
          inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x) w := by
      intro x hx
      rw [hmesh.piecewiseGrad_eq_of_mem_interior hT (m.basis (m.intIdx i)) hx]
      have hd_pi : HasFDerivAt pi (fderiv ℝ pi x) x :=
        ((FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (FiniteElement.localPolyRep hT (m.basis (m.intIdx i))).2).1 x).hasFDerivAt
      have hd_Φ : HasFDerivAt Φ ((fderiv ℝ pi x).smulRight w) x :=
        hd_pi.smul_const w
      rw [hd_Φ.fderiv, LinearMap.trace_eq_sum_inner _ b, real_inner_comm]
      have hsum_b : ∀ l : Fin d,
          ⟪b l, ((fderiv ℝ pi x).smulRight w) (b l)⟫ =
            (gradient pi x).ofLp l * w.ofLp l := fun l ↦ by
        rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_right]
        have hb_inner : ⟪gradient pi x, b l⟫ = (gradient pi x).ofLp l := by
          dsimp only [b]
          rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul,
            conj_trivial]
        have hbw : ⟪b l, w⟫ = w.ofLp l := by
          dsimp only [b]
          rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, conj_trivial,
            one_mul]
        rw [hbw, ← inner_gradient_left, hb_inner, mul_comm]
      trans ∑ l : Fin d, (gradient pi x).ofLp l * w.ofLp l
      · exact Finset.sum_congr rfl fun l _ ↦ hsum_b l
      · rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
        ring
    have hae : (fun x ↦ inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x) w)
        =ᵐ[volume.restrict T.closedInterior]
        fun x ↦ LinearMap.trace ℝ Euc[d] (fderiv ℝ Φ x : Euc[d] →ₗ[ℝ] Euc[d]) := by
      rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
      exact (ae_restrict_iff' isOpen_interior.measurableSet).mpr
        (.of_forall fun x hx ↦ (htr x hx).symm)
    rw [integral_congr_ae hae,
      FiniteElement.setIntegral_simplex_closedInterior_trace_fderiv T hΦ_c1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace T k) fun x hx ↦ ?_
    have heq_pi : pi x = (m.basis (m.intIdx i) : Euc[d] → ℝ) x :=
      (FiniteElement.eqOn_localPolyRep hT (m.basis (m.intIdx i)) hx.1).symm
    simp only [Φ, heq_pi, real_inner_smul_left]
  rw [Finset.sum_congr rfl hcell,
    FiniteElement.sum_mesh_facets_eq_boundary_add_interior Ω mesh
      (fun p ↦ ∫ x in FiniteElement.simplexFace p.1 p.2,
        (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
          inner ℝ w (FiniteElement.simplexOutwardNormal p.1 p.2)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))]
  have hbnd : ∑ p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      ∫ x in FiniteElement.simplexFace p.1 p.2,
        (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
          inner ℝ w (FiniteElement.simplexOutwardNormal p.1 p.2)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsub := (FiniteElement.mem_boundaryMeshFacets_iff.mp hp).2
    rw [setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) (g := 0)
      fun x hx ↦ by
        have hz : (m.basis (m.intIdx i) : Euc[d] → ℝ) x = 0 :=
          m.basis_interior_zero_frontier i x (hsub hx)
        simp [hz]]
    simp
  have hint_facets : ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
      ∫ x in FiniteElement.simplexFace p.1 p.2,
        (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
          inner ℝ w (FiniteElement.simplexOutwardNormal p.1 p.2)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) = 0 := by
    have hF_cont : ContinuousOn (fun x ↦ (m.basis (m.intIdx i) : Euc[d] → ℝ) x • w) (closure Ω) :=
      (m.basis (m.intIdx i)).2.1.smul continuousOn_const
    have h0 := hmesh.sum_interiorMeshFacets_inner_normal_eq_zero hF_cont
    rw [← h0]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun x _ ↦ ?_
    simp [real_inner_smul_left]
  rw [hbnd, hint_facets, add_zero]

/-- **Well-balancedness at constant-coefficient linear equilibria (`\label{remark:WB}`)**:
under `v ≡ v̂ ≠ 0`, `c ≡ 0`, `f ≡ f̂`, and `u_D = û`, the nodal interpolant
`u_i = û(x_i)` satisfies `P_{ij} = (u_i - u_j)/2`, `α_{ij} = 1`, `f_{ij}^s = 0 = f_{ij}^{s,*}`,
and is an exact solution of the nonlinear WMC scheme (`\label{wmc}`). -/
theorem wellBalanced_linearEquilibrium (m : P1LagrangeMesh hmesh N M) (eps : ℝ)
    {vHat : Euc[d]} (hv : vHat ≠ 0) (fHat : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let data : CDRData d :=
      { eps := eps, vel := fun _ ↦ vHat, reac := fun _ ↦ 0, src := fun _ ↦ fHat,
        bc := linearEquilibriumState vHat fHat }
    let uHat : Fin N → ℝ := fun k ↦ linearEquilibriumState vHat fHat (m.node k)
    (∀ i : Fin N, ∀ j ∈ m.offDiagNbr i, m.balFlux data uHat i j = (uHat i - uHat j) / 2) ∧
    (∀ i : Fin N, ∀ j ∈ m.offDiagNbr i, m.corrFactor data δ uHat i j = 1) ∧
    (∀ i : Fin N, ∀ j ∈ m.offDiagNbr i, m.wbFlux data δ (m.corrFactor data δ uHat) uHat i j = 0) ∧
    (∀ i : Fin M, ∀ j ∈ m.offDiagNbr (m.intIdx i),
      m.wbLimitedFlux data δ (m.corrFactor data δ uHat) uHat (m.intIdx i) j = 0) ∧
    m.IsWMCSolution data δ uHat := by
  intro data uHat
  have hnorm : ‖vHat‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hbal : ∀ i : Fin N, ∀ j ∈ m.offDiagNbr i,
      m.balFlux data uHat i j = (uHat i - uHat j) / 2 := by
    intro i j _
    simp only [balFlux, netSource, data, uHat, linearEquilibriumState, zero_mul, sub_zero,
      max_self]
    have h1 : (1 / 2 : ℝ) * ((fHat + fHat) / 2) = fHat / 2 := by ring
    have h2 : inner ℝ (m.node i - m.node j) (vHat + vHat) =
        2 * (inner ℝ (m.node i) vHat - inner ℝ (m.node j) vHat) := by
      rw [inner_sub_left, inner_add_right, inner_add_right]
      ring
    rw [h1, h2]
    field_simp
  have hR1 : ∀ i j : Fin N, j ∈ m.offDiagNbr i → m.limRatio data δ uHat i j = 1 := by
    intro i j hij
    simp only [limRatio]
    split_ifs with hi h1 h2
    · exfalso
      let iM : Fin M := ⟨i.1, hi⟩
      have hiN : m.intIdx iM = i := Fin.ext rfl
      have hij' : j ∈ m.offDiagNbr (m.intIdx iM) := hiN ▸ hij
      have hfict := m.fictVal_sub_self_of_affine (linearEquilibriumAffineMap vHat fHat) iM hij'
      change m.fictVal uHat iM j - uHat (m.intIdx iM) = uHat (m.intIdx iM) - uHat j at hfict
      have hqp_ge : (uHat i - uHat j) / 2 ≤ m.boundPlus data δ uHat iM j := by
        simp only [boundPlus, ← hiN]
        rw [← hfict]
        exact le_max_left _ _
      have hp_eq := hbal i j hij
      linarith [h1.2]
    · exfalso
      let iM : Fin M := ⟨i.1, hi⟩
      have hiN : m.intIdx iM = i := Fin.ext rfl
      have hij' : j ∈ m.offDiagNbr (m.intIdx iM) := hiN ▸ hij
      have hfict := m.fictVal_sub_self_of_affine (linearEquilibriumAffineMap vHat fHat) iM hij'
      change m.fictVal uHat iM j - uHat (m.intIdx iM) = uHat (m.intIdx iM) - uHat j at hfict
      have hqm_le : m.boundMinus data δ uHat iM j ≤ (uHat i - uHat j) / 2 := by
        simp only [boundMinus, ← hiN]
        rw [← hfict]
        exact min_le_left _ _
      have hp_eq := hbal i j hij
      linarith [h2.2]
    · rfl
    · rfl
  have hα1 : ∀ i : Fin N, ∀ j ∈ m.offDiagNbr i, m.corrFactor data δ uHat i j = 1 := by
    intro i j hij
    simp only [corrFactor, hR1 i j hij, hR1 j i (m.offDiagNbr_symm.mp hij), min_self]
  have hfij0 : ∀ i : Fin N, ∀ j ∈ m.offDiagNbr i,
      m.wbFlux data δ (m.corrFactor data δ uHat) uHat i j = 0 := by
    intro i j hij
    have hreac0 : m.reacMat data.reac i j = 0 := by simp [reacMat, data]
    simp only [wbFlux, hα1 i j hij, hbal i j hij, hreac0]
    ring
  have hfstar0 : ∀ i : Fin M, ∀ j ∈ m.offDiagNbr (m.intIdx i),
      m.wbLimitedFlux data δ (m.corrFactor data δ uHat) uHat (m.intIdx i) j = 0 := by
    intro i j hij
    have hf0 : m.wbFlux data δ (m.corrFactor data δ uHat) uHat (m.intIdx i) j = 0 :=
      hfij0 (m.intIdx i) j hij
    dsimp only [wbLimitedFlux]
    rw [dite_eq_left (show (m.intIdx i).1 < M from i.2)]
    change (if hj : j.1 < M then _ else _) = 0
    split_ifs <;> simp [hf0] at *
  refine ⟨hbal, hα1, hfij0, hfstar0, ?_, fun i _ ↦ rfl⟩
  intro i
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  have hgrad_cell : ∀ T ∈ mesh, ∀ x ∈ interior T.closedInterior,
      FiniteElement.piecewiseGrad (m.feApprox uHat) x = (fHat / ‖vHat‖ ^ 2) • vHat := by
    intro T hT x hxT
    rw [hmesh.piecewiseGrad_eq_of_mem_interior hT _ hxT]
    have hrep : FiniteElement.localPolyRep hT (m.feApprox uHat) =
        ⟨linearEquilibriumState vHat fHat,
          affineMap_mem_polyFunSubmodule_one (linearEquilibriumAffineMap vHat fHat)⟩ := by
      refine FiniteElement.localPolyRep_eq_of_eqOn hT fun y hy ↦ ?_
      rw [m.feApprox_apply]
      exact m.affine_repro (linearEquilibriumAffineMap vHat fHat) y
        (hmesh.closedInterior_subset_closure hT hy)
    rw [hrep]
    exact gradient_linearEquilibriumState vHat fHat x
  have hgal_std :
      ∑ j : Fin N,
        (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
          m.reacMat data.reac (m.intIdx i) j) * uHat j =
        m.loadVec data.src (m.intIdx i) := by
    have hreac_row : ∀ j, m.reacMat data.reac (m.intIdx i) j = 0 := fun j ↦ by
      simp [reacMat, data]
    have hdiff_row : ∑ j : Fin N, m.diffMat data.eps (m.intIdx i) j * uHat j = 0 := by
      simp only [diffMat, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
      suffices hint0 : ∑ j : Fin N, (∫ x in Ω, inner ℝ (FiniteElement.piecewiseGrad
          (m.basis (m.intIdx i)) x) (FiniteElement.piecewiseGrad (m.basis j) x)) *
          uHat j = 0 by
        rw [hint0, mul_zero]
      have hint : ∀ j : Fin N, IntegrableOn (fun x ↦
          inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x)
            (FiniteElement.piecewiseGrad (m.basis j) x) * uHat j) Ω volume := fun j ↦
        (integrableOn_inner_memLp_wb
          (FiniteElement.memLp_piecewiseGrad hmesh (m.basis (m.intIdx i)))
          (FiniteElement.memLp_piecewiseGrad hmesh (m.basis j))).mul_const _
      simp_rw [← integral_mul_const]
      rw [← setIntegral_finsetSum_wb Finset.univ (fun j _ ↦ hint j)]
      have hpt : (fun x ↦ ∑ j : Fin N, inner ℝ (FiniteElement.piecewiseGrad
          (m.basis (m.intIdx i)) x) (FiniteElement.piecewiseGrad (m.basis j) x) * uHat j) =
          fun x ↦ inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x)
            (FiniteElement.piecewiseGrad (m.feApprox uHat) x) := by
        ext x
        simp only [feApprox, map_sum, map_smul, inner_sum, real_inner_smul_right,
          Finset.sum_apply, Pi.smul_apply]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hpt]
      have hint_lhs : IntegrableOn (fun x ↦ inner ℝ
          (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x)
          (FiniteElement.piecewiseGrad (m.feApprox uHat) x)) Ω volume :=
        integrableOn_inner_memLp_wb
          (FiniteElement.memLp_piecewiseGrad hmesh (m.basis (m.intIdx i)))
          (FiniteElement.memLp_piecewiseGrad hmesh (m.feApprox uHat))
      have hint_rhs : IntegrableOn (fun x ↦ inner ℝ
          (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x)
          ((fHat / ‖vHat‖ ^ 2) • vHat)) Ω volume :=
        integrableOn_inner_memLp_wb
          (FiniteElement.memLp_piecewiseGrad hmesh (m.basis (m.intIdx i))) (memLp_const _)
      rw [hmesh.setIntegral_eq_sum_closedInterior hint_lhs]
      have hcell_eq : ∑ T ∈ mesh, ∫ x in T.closedInterior,
            inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x)
              (FiniteElement.piecewiseGrad (m.feApprox uHat) x) =
          ∑ T ∈ mesh, ∫ x in T.closedInterior,
            inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x)
              ((fHat / ‖vHat‖ ^ 2) • vHat) := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        refine integral_congr_ae ?_
        rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
        exact (ae_restrict_iff' isOpen_interior.measurableSet).mpr
          (.of_forall fun x hx ↦ by dsimp only; rw [hgrad_cell T hT x hx])
      rw [hcell_eq, ← hmesh.setIntegral_eq_sum_closedInterior hint_rhs]
      exact m.setIntegral_piecewiseGrad_inner_const_eq_zero i ((fHat / ‖vHat‖ ^ 2) • vHat)
    have hconv_row : ∑ j : Fin N, m.convMat data.vel (m.intIdx i) j * uHat j =
        m.loadVec data.src (m.intIdx i) := by
      simp only [convMat, Matrix.of_apply, data]
      have hint : ∀ j : Fin N, IntegrableOn (fun x ↦ (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
          inner ℝ vHat (FiniteElement.piecewiseGrad (m.basis j) x) * uHat j) Ω volume :=
        fun j ↦ (m.integrableOn_convIntegrand (memLp_const vHat) (m.intIdx i) j).mul_const _
      simp_rw [← integral_mul_const]
      rw [← setIntegral_finsetSum_wb Finset.univ (fun j _ ↦ hint j)]
      have hpt : (fun x ↦ ∑ j : Fin N, (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
          inner ℝ vHat (FiniteElement.piecewiseGrad (m.basis j) x) * uHat j) =
          fun x ↦ (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
            inner ℝ vHat (FiniteElement.piecewiseGrad (m.feApprox uHat) x) := by
        ext x
        simp only [feApprox, map_sum, map_smul, inner_sum, real_inner_smul_right,
          Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpt]
      have hint_lhs : IntegrableOn (fun x ↦ (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
          inner ℝ vHat (FiniteElement.piecewiseGrad (m.feApprox uHat) x)) Ω volume := by
        have hsum : (fun x ↦ (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
            inner ℝ vHat (FiniteElement.piecewiseGrad (m.feApprox uHat) x)) =
            fun x ↦ ∑ j : Fin N, (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
              inner ℝ vHat (FiniteElement.piecewiseGrad (m.basis j) x) * uHat j := hpt.symm
        rw [hsum]
        exact integrableOn_finsetSum_wb Finset.univ fun j _ ↦ hint j
      have hint_rhs : IntegrableOn (fun x ↦
          (m.basis (m.intIdx i) : Euc[d] → ℝ) x * fHat) Ω volume :=
        (((m.basis (m.intIdx i)).2.1.integrableOn_compact hmesh.isCompact_closure).mono_set
          subset_closure).mul_const fHat
      rw [hmesh.setIntegral_eq_sum_closedInterior hint_lhs]
      have hcell_eq : ∑ T ∈ mesh, ∫ x in T.closedInterior,
            (m.basis (m.intIdx i) : Euc[d] → ℝ) x *
              inner ℝ vHat (FiniteElement.piecewiseGrad (m.feApprox uHat) x) =
          ∑ T ∈ mesh, ∫ x in T.closedInterior,
            (m.basis (m.intIdx i) : Euc[d] → ℝ) x * fHat := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        refine integral_congr_ae ?_
        rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
        refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
        dsimp only
        rw [hgrad_cell T hT x hx, real_inner_smul_right, real_inner_self_eq_norm_sq]
        congr 1
        field_simp
      rw [hcell_eq, ← hmesh.setIntegral_eq_sum_closedInterior hint_rhs]
      rfl
    simp_rw [add_mul, Finset.sum_add_distrib, hreac_row, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hdiff_row, zero_add, hconv_row]
  rw [m.galerkin_row_iff_lumped data (memLp_const vHat) uHat (m.intIdx i)] at hgal_std
  rw [m.galerkin_lumped_iff_wbGalerkin data hδ (m.corrFactor data δ uHat) uHat i] at hgal_std
  have hcor_sum :
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbCorrectedBarState data δ (m.corrFactor data δ uHat) uHat i j -
              uHat (m.intIdx i)) -
          m.diffMat data.eps (m.intIdx i) j * (uHat j - uHat (m.intIdx i))) =
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarState data δ (m.corrFactor data δ uHat) uHat i j - uHat (m.intIdx i)) +
          m.wbFlux data δ (m.corrFactor data δ uHat) uHat (m.intIdx i) j -
          m.diffMat data.eps (m.intIdx i) j * (uHat j - uHat (m.intIdx i))) := by
    refine Finset.sum_congr rfl fun j hij ↦ ?_
    simp only [wbCorrectedBarState, hfstar0 i j hij, hfij0 (m.intIdx i) j hij, zero_div, add_zero]
  rw [hcor_sum]
  exact hgal_std

/-! ### 6. Simplified Fictitious-Node-Free Limiter (`\label{remark:simpler}`) -/

/-- Simplified upper bound `Q̃_{ij}^+ = max{u_i, u_j} - ū_{ij} - b_i / a_i^C` avoiding fictitious
node evaluations (Remark 5). -/
def simplifiedBoundPlus (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (u : Fin N → ℝ) (i : Fin M) (j : Fin N) : ℝ :=
  max (u (m.intIdx i)) (u j) - m.barState data.vel δ u (m.intIdx i) j -
    m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)

/-- Simplified lower bound `Q̃_{ij}^- = min{u_i, u_j} - ū_{ij} - b_i / a_i^C` avoiding fictitious
node evaluations (Remark 5). -/
def simplifiedBoundMinus (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (u : Fin N → ℝ) (i : Fin M) (j : Fin N) : ℝ :=
  min (u (m.intIdx i)) (u j) - m.barState data.vel δ u (m.intIdx i) j -
    m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)

/-- Simplified directional limiter `R̃_{ij}` (Remark 5). -/
def simplifiedLimRatio (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (u : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if hi : i.1 < M then
    let iM : Fin M := ⟨i.1, hi⟩
    let bi := m.loadVec data.src i
    let pij := m.balFlux data u i j
    let qplus := m.simplifiedBoundPlus data δ u iM j
    let qminus := m.simplifiedBoundMinus data δ u iM j
    if bi ≤ 0 ∧ qplus < pij then qplus / pij
    else if 0 ≤ bi ∧ pij < qminus then qminus / pij
    else 1
  else 1

/-- Simplified symmetric correction factor `α̃_{ij} = min{R̃_{ij}, R̃_{ji}}` (Remark 5). -/
def simplifiedCorrFactor (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (u : Fin N → ℝ) (i j : Fin N) : ℝ :=
  min (m.simplifiedLimRatio data δ u i j) (m.simplifiedLimRatio data δ u j i)

theorem simplifiedCorrFactor_symm (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (u : Fin N → ℝ) (i j : Fin N) :
    m.simplifiedCorrFactor data δ u i j = m.simplifiedCorrFactor data δ u j i :=
  min_comm _ _

theorem simplifiedCorrFactor_mem_Icc (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (u : Fin N → ℝ) {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    m.simplifiedCorrFactor data δ u i j ∈ Set.Icc 0 1 := by
  have hR : ∀ a b : Fin N, b ∈ m.offDiagNbr a →
      m.simplifiedLimRatio data δ u a b ∈ Set.Icc 0 1 := by
    intro a b hab
    simp only [simplifiedLimRatio]
    split_ifs with ha h1 h2
    · have hbar := (m.barState_mem_Icc data.vel hδ u hab).2
      have haC := m.lumpedConv_pos data.vel hδ ⟨a.1, ha⟩
      have hdiv : m.loadVec data.src a / m.lumpedConv data.vel δ a ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h1.1 haC.le
      have hq : 0 ≤ m.simplifiedBoundPlus data δ u ⟨a.1, ha⟩ b := by
        simp only [simplifiedBoundPlus, intIdx]; linarith
      have hp : 0 < m.balFlux data u a b := lt_of_le_of_lt hq h1.2
      exact ⟨div_nonneg hq hp.le, (div_le_one hp).mpr h1.2.le⟩
    · have hbar := (m.barState_mem_Icc data.vel hδ u hab).1
      have haC := m.lumpedConv_pos data.vel hδ ⟨a.1, ha⟩
      have hdiv : 0 ≤ m.loadVec data.src a / m.lumpedConv data.vel δ a :=
        div_nonneg h2.1 haC.le
      have hq : m.simplifiedBoundMinus data δ u ⟨a.1, ha⟩ b ≤ 0 := by
        simp only [simplifiedBoundMinus, intIdx]; linarith
      have hp : m.balFlux data u a b < 0 := lt_of_lt_of_le h2.2 hq
      exact ⟨div_nonneg_of_nonpos hq hp.le, (div_le_one_of_neg hp).mpr h2.2.le⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have h1 := hR i j hij
  have h2 := hR j i (m.offDiagNbr_symm.mp hij)
  exact ⟨le_min h1.1 h2.1, (min_le_left _ _).trans h1.2⟩

/-- Unconditional bar-state DMP bounds for the simplified limiter (`\label{remark:simpler}`):
`b_i ≤ 0 ⇒ ū_{ij}^s ≤ max{u_i, u_j}` and `b_i ≥ 0 ⇒ ū_{ij}^s ≥ min{u_i, u_j}` for all
`j ∈ 𝒩_i \ {i}` (without requiring `u_i` to be a local extremum). -/
theorem simplifiedWBBarState_bounds (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    (m.loadVec data.src (m.intIdx i) ≤ 0 →
      m.wbBarState data δ (m.simplifiedCorrFactor data δ u) u i j ≤ max (u (m.intIdx i)) (u j)) ∧
    (0 ≤ m.loadVec data.src (m.intIdx i) →
      min (u (m.intIdx i)) (u j) ≤
        m.wbBarState data δ (m.simplifiedCorrFactor data δ u) u i j) := by
  have hα := m.simplifiedCorrFactor_mem_Icc data hδ u hij
  have hα_le_R : m.simplifiedCorrFactor data δ u (m.intIdx i) j ≤
      m.simplifiedLimRatio data δ u (m.intIdx i) j := min_le_left _ _
  have haC := m.lumpedConv_pos data.vel hδ i
  constructor
  · intro hb
    have hbar := (m.barState_mem_Icc data.vel hδ u hij).2
    have hdiv : m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hb haC.le
    have hq : 0 ≤ m.simplifiedBoundPlus data δ u i j := by
      simp only [simplifiedBoundPlus]; linarith
    have hαP : m.simplifiedCorrFactor data δ u (m.intIdx i) j *
          m.balFlux data u (m.intIdx i) j ≤
        m.simplifiedBoundPlus data δ u i j := by
      by_cases hp_gt : m.simplifiedBoundPlus data δ u i j < m.balFlux data u (m.intIdx i) j
      · have hp_pos : 0 < m.balFlux data u (m.intIdx i) j := lt_of_le_of_lt hq hp_gt
        have hR : m.simplifiedLimRatio data δ u (m.intIdx i) j =
            m.simplifiedBoundPlus data δ u i j / m.balFlux data u (m.intIdx i) j := by
          dsimp only [simplifiedLimRatio]
          split_ifs with hi h1 _
          · rfl
          · exfalso; exact h1 ⟨hb, hp_gt⟩
          · exfalso; exact h1 ⟨hb, hp_gt⟩
          · exfalso; exact hi i.2
        calc m.simplifiedCorrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j
            ≤ m.simplifiedLimRatio data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j :=
              mul_le_mul_of_nonneg_right hα_le_R hp_pos.le
          _ = m.simplifiedBoundPlus data δ u i j := by rw [hR, div_mul_cancel₀ _ hp_pos.ne']
      · have hp_le : m.balFlux data u (m.intIdx i) j ≤ m.simplifiedBoundPlus data δ u i j :=
          not_lt.mp hp_gt
        by_cases hp_nonneg : 0 ≤ m.balFlux data u (m.intIdx i) j
        · calc m.simplifiedCorrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j
              ≤ 1 * m.balFlux data u (m.intIdx i) j := mul_le_mul_of_nonneg_right hα.2 hp_nonneg
            _ ≤ m.simplifiedBoundPlus data δ u i j := by linarith
        · exact (mul_nonpos_of_nonneg_of_nonpos hα.1 (not_le.mp hp_nonneg).le).trans hq
    simp only [wbBarState, simplifiedBoundPlus] at hαP ⊢
    linarith
  · intro hb
    have hbar := (m.barState_mem_Icc data.vel hδ u hij).1
    have hdiv : 0 ≤ m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i) :=
      div_nonneg hb haC.le
    have hq : m.simplifiedBoundMinus data δ u i j ≤ 0 := by
      simp only [simplifiedBoundMinus]; linarith
    have hαP : m.simplifiedBoundMinus data δ u i j ≤
        m.simplifiedCorrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j := by
      by_cases hp_lt : m.balFlux data u (m.intIdx i) j < m.simplifiedBoundMinus data δ u i j
      · have hp_neg : m.balFlux data u (m.intIdx i) j < 0 := lt_of_lt_of_le hp_lt hq
        have hR : m.simplifiedLimRatio data δ u (m.intIdx i) j =
            m.simplifiedBoundMinus data δ u i j / m.balFlux data u (m.intIdx i) j := by
          have hnot1 : ¬(m.loadVec data.src (m.intIdx i) ≤ 0 ∧
              m.simplifiedBoundPlus data δ u i j < m.balFlux data u (m.intIdx i) j) := by
            intro h1
            have hbar2 := (m.barState_mem_Icc data.vel hδ u hij).2
            have hdiv2 : m.loadVec data.src (m.intIdx i) /
                m.lumpedConv data.vel δ (m.intIdx i) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg h1.1 haC.le
            have hqp : 0 ≤ m.simplifiedBoundPlus data δ u i j := by
              simp only [simplifiedBoundPlus]; linarith
            linarith [h1.2]
          dsimp only [simplifiedLimRatio]
          split_ifs with hi h1 h2
          · exfalso; exact hnot1 h1
          · rfl
          · exfalso; exact h2 ⟨hb, hp_lt⟩
          · exfalso; exact hi i.2
        calc m.simplifiedBoundMinus data δ u i j
            = m.simplifiedLimRatio data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j := by
              rw [hR, div_mul_cancel₀ _ hp_neg.ne]
          _ ≤ m.simplifiedCorrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j :=
              mul_le_mul_of_nonpos_right hα_le_R hp_neg.le
      · have hp_ge : m.simplifiedBoundMinus data δ u i j ≤ m.balFlux data u (m.intIdx i) j :=
          not_lt.mp hp_lt
        by_cases hp_nonpos : m.balFlux data u (m.intIdx i) j ≤ 0
        · calc m.simplifiedBoundMinus data δ u i j
              ≤ 1 * m.balFlux data u (m.intIdx i) j := by linarith
            _ ≤ m.simplifiedCorrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j :=
                mul_le_mul_of_nonpos_right hα.2 hp_nonpos
        · exact hq.trans (mul_nonneg hα.1 (not_le.mp hp_nonpos).le)
    simp only [wbBarState, simplifiedBoundMinus] at hαP ⊢
    linarith

end P1LagrangeMesh

end Papers.arxiv_2401_03964
