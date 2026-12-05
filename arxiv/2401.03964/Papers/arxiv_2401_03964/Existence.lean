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

public import «Papers».arxiv_2401_03964.Coercivity

/-!
# Solvability of the Well-Balanced Monolithic Convex Limiting Scheme

This module formalizes Theorem 1 (`\label{sec:analysis}`, lines 751–865) of Knobloch, Kuzmin,
and Jha (`arXiv:2401.03964v1`), together with solvability for the simplified limiter of Remark 5
(`\label{remark:simpler}`):

1. **Symmetric flux-correction ratio matrix `b_{ij}(u) ∈ [0, 1]` (`fluxCorrRatio`)**:
   energy dissipation identity
   `I = (1/2) ∑_{i,j=1}^{N_h} b_{ij} d_{ij} (z_i - z_j)^2 ≥ 0` (`\label{eq:est2}`) and linear
   boundary/source bound `|II| ≤ C_2 ‖v‖ + C_3` (`\label{eq:est3}`).
2. **Reduced nonlinear residual operator `T : ℝ^{M_h} → ℝ^{M_h}` (`wmcOp`)**:
   equivalence `wmcOp v = 0 ↔ IsWMCSolutionWith (extendBC bc v)` and continuity on `ℝ^{M_h}`.
3. **Existence of WMC solutions (`exists_wmc_solution`, Theorem 1)**:
   for `ε > 0`, `∇ ⋅ v = 0`, and `c ≡ 0`, the nonlinear WMC problem (`\label{wmc}`) admits at
   least one solution, as does the simplified variant of Remark 5
   (`exists_simplified_wmc_solution`).

## Main declarations

* `Papers.arxiv_2401_03964.P1LagrangeMesh.fluxCorrRatio`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.fluxCorrRatio_symm`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.fluxCorrRatio_mem_Icc`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.fluxCorrRatio_mul_wbFlux_eq`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.fluxCorrRatio_eq_zero_of_notMem_offDiagNbr`:
  symmetric flux-correction ratios `b_{ij}(u) ∈ [0, 1]`.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.extendBC`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wmcRhs`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wmcOp`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wmcOp_eq_zero_iff`:
  Dirichlet extension, reduced right-hand side, and WMC nonlinear operator.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.exists_wmc_solution_with`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.exists_wmc_solution`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.exists_simplified_wmc_solution`:
  Theorem 1 existence of WMC solutions and Remark 5 simplified-limiter solvability.

## Source correspondence

Corresponds to `AFC_Source_Terms.tex` (`arXiv:2401.03964v1`):
* Section 5 (`\label{sec:analysis}`), Theorem 1 (`\label{eq:est1}`, `\label{eq:est2}`,
  `\label{eq:est3}`, lines 751–865), and Remark 5 (`\label{remark:simpler}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_03964

open MeasureTheory Set
open scoped RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

namespace P1LagrangeMesh

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {N M : ℕ}

/-! ### Flux-Correction Decomposition and Existence of WMC Solutions (Theorem 1) -/

private lemma sub_div_self_mem_Icc_of_between {x y : ℝ}
    (hpos : 0 < x → 0 ≤ y ∧ y ≤ x) (hneg : x < 0 → x ≤ y ∧ y ≤ 0) (hx : x ≠ 0) :
    (x - y) / x ∈ Set.Icc 0 1 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨hxy, hy0⟩ := hneg hlt
    exact ⟨div_nonneg_of_nonpos (by linarith) hlt.le, (div_le_one_of_neg hlt).mpr (by linarith)⟩
  · obtain ⟨hy0, hyx⟩ := hpos hgt
    exact ⟨div_nonneg (by linarith) hgt.le, (div_le_one hgt).mpr (by linarith)⟩

private lemma wbLimitedFlux_between (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    (0 < m.wbFlux data δ α u (m.intIdx i) j →
        0 ≤ m.wbLimitedFlux data δ α u (m.intIdx i) j ∧
        m.wbLimitedFlux data δ α u (m.intIdx i) j ≤ m.wbFlux data δ α u (m.intIdx i) j) ∧
      (m.wbFlux data δ α u (m.intIdx i) j < 0 →
        m.wbFlux data δ α u (m.intIdx i) j ≤ m.wbLimitedFlux data δ α u (m.intIdx i) j ∧
        m.wbLimitedFlux data δ α u (m.intIdx i) j ≤ 0) := by
  have hd : 0 < m.artDiff data.vel δ (m.intIdx i) j := m.artDiff_offDiag_pos data.vel hδ hij
  have h2d : 0 ≤ 2 * m.artDiff data.vel δ (m.intIdx i) j := by linarith
  have hbar_lo : m.wbBarMin data δ α u i ≤ m.wbBarState data δ α u i j := Finset.inf'_le _ hij
  have hbar_hi : m.wbBarState data δ α u i j ≤ m.wbBarMax data δ α u i := Finset.le_sup' _ hij
  dsimp only [wbLimitedFlux]
  rw [dite_eq_left (show (m.intIdx i).1 < M from i.2)]
  by_cases hj : j.1 < M
  · rw [dite_eq_left hj]
    let jM : Fin M := ⟨j.1, hj⟩
    have hji : m.intIdx i ∈ m.offDiagNbr (m.intIdx jM) := m.offDiagNbr_symm.mp hij
    change (0 < m.wbFlux data δ α u (m.intIdx i) j → 0 ≤ (if 0 < _ then _ else _) ∧ _) ∧
      (m.wbFlux data δ α u (m.intIdx i) j < 0 → _ ≤ (if 0 < _ then _ else _) ∧ _)
    constructor
    · intro hpos
      rw [ite_eq_left hpos]
      exact ⟨le_min hpos.le (le_min (mul_nonneg h2d (sub_nonneg.mpr hbar_hi))
        (mul_nonneg h2d (sub_nonneg.mpr (Finset.inf'_le _ hji)))), min_le_left _ _⟩
    · intro hneg
      rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne]
      exact ⟨le_max_left _ _, max_le hneg.le (max_le
        (mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr hbar_lo))
        (mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr (Finset.le_sup' _ hji))))⟩
  · rw [dite_eq_right hj]
    change (0 < m.wbFlux data δ α u (m.intIdx i) j → 0 ≤ (if 0 < _ then _ else _) ∧ _) ∧
      (m.wbFlux data δ α u (m.intIdx i) j < 0 → _ ≤ (if 0 < _ then _ else _) ∧ _)
    constructor
    · intro hpos
      rw [ite_eq_left hpos]
      exact ⟨le_min hpos.le (mul_nonneg h2d (sub_nonneg.mpr hbar_hi)), min_le_left _ _⟩
    · intro hneg
      rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne]
      exact ⟨le_max_left _ _, max_le hneg.le
        (mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr hbar_lo))⟩

/-- Symmetric matrix `b_{ij}(u) ∈ [0, 1]` of flux-correction ratios (`\label{sec:analysis}`):
`b_{ij}(u) = (f_{ij}^s(u) - f_{ij}^{s,*}(u)) / f_{ij}^s(u)` for interior nodes `i < M` and
`j ∈ 𝒩_i \ {i}` with `f_{ij}^s(u) ≠ 0`, extended symmetrically to boundary rows `i ≥ M`. -/
def fluxCorrRatio (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if hi : i.1 < M then
    let iM : Fin M := ⟨i.1, hi⟩
    if j ∈ m.offDiagNbr (m.intIdx iM) ∧ m.wbFlux data δ α u i j ≠ 0 then
      (m.wbFlux data δ α u i j - m.wbLimitedFlux data δ α u i j) / m.wbFlux data δ α u i j
    else 0
  else if hj : j.1 < M then
    let jM : Fin M := ⟨j.1, hj⟩
    if i ∈ m.offDiagNbr (m.intIdx jM) ∧ m.wbFlux data δ α u j i ≠ 0 then
      (m.wbFlux data δ α u j i - m.wbLimitedFlux data δ α u j i) / m.wbFlux data δ α u j i
    else 0
  else 0

theorem fluxCorrRatio_symm (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    {α : Fin N → Fin N → ℝ} (hα : ∀ a b, α a b = α b a) (u : Fin N → ℝ) (i j : Fin N) :
    m.fluxCorrRatio data δ α u i j = m.fluxCorrRatio data δ α u j i := by
  dsimp only [fluxCorrRatio]
  by_cases hi : i.1 < M <;> by_cases hj : j.1 < M
  · rw [dite_eq_left hi, dite_eq_left hj]
    let iM : Fin M := ⟨i.1, hi⟩
    let jM : Fin M := ⟨j.1, hj⟩
    have hi_eq : m.intIdx iM = i := Fin.ext rfl
    have hj_eq : m.intIdx jM = j := Fin.ext rfl
    change (if j ∈ m.offDiagNbr (m.intIdx iM) ∧ m.wbFlux data δ α u i j ≠ 0 then
          (m.wbFlux data δ α u i j - m.wbLimitedFlux data δ α u i j) / m.wbFlux data δ α u i j
        else 0) =
      (if i ∈ m.offDiagNbr (m.intIdx jM) ∧ m.wbFlux data δ α u j i ≠ 0 then
          (m.wbFlux data δ α u j i - m.wbLimitedFlux data δ α u j i) / m.wbFlux data δ α u j i
        else 0)
    rw [hi_eq, hj_eq]
    have hnbr : j ∈ m.offDiagNbr i ↔ i ∈ m.offDiagNbr j := m.offDiagNbr_symm
    have hwf : m.wbFlux data δ α u j i = -m.wbFlux data δ α u i j := m.wbFlux_skew data δ hα u j i
    have hwlf : m.wbLimitedFlux data δ α u j i = -m.wbLimitedFlux data δ α u i j := by
      rw [← hi_eq, ← hj_eq]
      exact m.wbLimitedFlux_skew_interior data δ hα u jM iM
    have hne : m.wbFlux data δ α u i j ≠ 0 ↔ m.wbFlux data δ α u j i ≠ 0 := by
      rw [hwf, neg_ne_zero]
    by_cases hcond : j ∈ m.offDiagNbr i ∧ m.wbFlux data δ α u i j ≠ 0
    · have hcond' : i ∈ m.offDiagNbr j ∧ m.wbFlux data δ α u j i ≠ 0 :=
        ⟨hnbr.mp hcond.1, hne.mp hcond.2⟩
      rw [ite_eq_left hcond, ite_eq_left hcond', hwf, hwlf]
      field_simp [hcond.2]
      ring
    · have hcond' : ¬(i ∈ m.offDiagNbr j ∧ m.wbFlux data δ α u j i ≠ 0) :=
        fun h ↦ hcond ⟨hnbr.mpr h.1, hne.mpr h.2⟩
      rw [ite_eq_right hcond, ite_eq_right hcond']
  · rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi]
  · rw [dite_eq_right hi, dite_eq_left hj, dite_eq_left hj]
  · rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hj, dite_eq_right hi]

theorem fluxCorrRatio_mem_Icc (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i j : Fin N) :
    m.fluxCorrRatio data δ α u i j ∈ Set.Icc 0 1 := by
  have hcell : ∀ (a : Fin M) (b : Fin N),
      (if b ∈ m.offDiagNbr (m.intIdx a) ∧ m.wbFlux data δ α u (m.intIdx a) b ≠ 0 then
        (m.wbFlux data δ α u (m.intIdx a) b - m.wbLimitedFlux data δ α u (m.intIdx a) b) /
          m.wbFlux data δ α u (m.intIdx a) b
      else 0) ∈ Set.Icc 0 1 := by
    intro a b
    by_cases h : b ∈ m.offDiagNbr (m.intIdx a) ∧ m.wbFlux data δ α u (m.intIdx a) b ≠ 0
    · rw [ite_eq_left h]
      obtain ⟨hpos, hneg⟩ := m.wbLimitedFlux_between data hδ α u a h.1
      exact sub_div_self_mem_Icc_of_between hpos hneg h.2
    · rw [ite_eq_right h]
      exact Set.left_mem_Icc.mpr zero_le_one
  dsimp only [fluxCorrRatio]
  by_cases hi : i.1 < M
  · rw [dite_eq_left hi]
    exact hcell ⟨i.1, hi⟩ j
  · rw [dite_eq_right hi]
    by_cases hj : j.1 < M
    · rw [dite_eq_left hj]
      exact hcell ⟨j.1, hj⟩ i
    · rw [dite_eq_right hj]
      exact Set.left_mem_Icc.mpr zero_le_one

theorem fluxCorrRatio_mul_wbFlux_eq (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    m.fluxCorrRatio data δ α u (m.intIdx i) j * m.wbFlux data δ α u (m.intIdx i) j =
      m.wbFlux data δ α u (m.intIdx i) j - m.wbLimitedFlux data δ α u (m.intIdx i) j := by
  have hi_eq : (⟨(m.intIdx i).1, i.2⟩ : Fin M) = i := Fin.ext rfl
  dsimp only [fluxCorrRatio]
  rw [dite_eq_left (show (m.intIdx i).1 < M from i.2)]
  change (if j ∈ m.offDiagNbr (m.intIdx ⟨(m.intIdx i).1, i.2⟩) ∧
        m.wbFlux data δ α u (m.intIdx i) j ≠ 0 then _ else 0) *
      m.wbFlux data δ α u (m.intIdx i) j = _
  rw [hi_eq]
  by_cases hf : m.wbFlux data δ α u (m.intIdx i) j = 0
  · have hfl : m.wbLimitedFlux data δ α u (m.intIdx i) j = 0 := by
      have habs := m.abs_wbLimitedFlux_le data hδ α u i hij
      rw [hf, abs_zero, abs_nonpos_iff] at habs
      exact habs
    rw [hf, hfl, mul_zero, sub_zero]
  · rw [ite_eq_left ⟨hij, hf⟩, div_mul_cancel₀ _ hf]

theorem fluxCorrRatio_eq_zero_of_notMem_offDiagNbr (m : P1LagrangeMesh hmesh N M)
    (data : CDRData d) (δ : ℝ) (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∉ m.offDiagNbr (m.intIdx i)) :
    m.fluxCorrRatio data δ α u (m.intIdx i) j = 0 := by
  have hi_eq : (⟨(m.intIdx i).1, i.2⟩ : Fin M) = i := Fin.ext rfl
  dsimp only [fluxCorrRatio]
  rw [dite_eq_left (show (m.intIdx i).1 < M from i.2)]
  change (if j ∈ m.offDiagNbr (m.intIdx ⟨(m.intIdx i).1, i.2⟩) ∧ _ then _ else 0) = 0
  rw [hi_eq]
  exact ite_eq_right fun h ↦ hij h.1

private lemma fluxCorrRatio_mul_artDiff_nonneg (m : P1LagrangeMesh hmesh N M) (data : CDRData d)
    {δ : ℝ} (hδ : 0 < δ) {α : Fin N → Fin N → ℝ} (hα : ∀ a b, α a b = α b a) (u : Fin N → ℝ)
    (i j : Fin N) :
    0 ≤ m.fluxCorrRatio data δ α u i j * m.artDiff data.vel δ i j := by
  have hcell : ∀ (a : Fin M) (b : Fin N),
      0 ≤ m.fluxCorrRatio data δ α u (m.intIdx a) b * m.artDiff data.vel δ (m.intIdx a) b := by
    intro a b
    by_cases hab : b ∈ m.offDiagNbr (m.intIdx a)
    · exact mul_nonneg (m.fluxCorrRatio_mem_Icc data hδ α u (m.intIdx a) b).1
        (m.artDiff_offDiag_pos data.vel hδ hab).le
    · rw [m.fluxCorrRatio_eq_zero_of_notMem_offDiagNbr data δ α u a hab, zero_mul]
  by_cases hi : i.1 < M
  · have hi_eq : m.intIdx ⟨i.1, hi⟩ = i := Fin.ext rfl
    rw [← hi_eq]
    exact hcell ⟨i.1, hi⟩ j
  · by_cases hj : j.1 < M
    · have hj_eq : m.intIdx ⟨j.1, hj⟩ = j := Fin.ext rfl
      rw [m.fluxCorrRatio_symm data δ hα u i j, m.artDiff_symm data.vel δ i j, ← hj_eq]
      exact hcell ⟨j.1, hj⟩ i
    · dsimp only [fluxCorrRatio]
      rw [dite_eq_right hi, dite_eq_right hj, zero_mul]

/-- Nodal vector `(v, u_B) ∈ ℝ^{N_h}` extending interior values `v : Fin M → ℝ` by the Dirichlet
boundary values `u_D(x_i)` for `i ≥ M` (`\label{eq:wmc_bc}`). -/
def extendBC (m : P1LagrangeMesh hmesh N M) (bc : Euc[d] → ℝ) (v : Fin M → ℝ) (i : Fin N) : ℝ :=
  if hi : i.1 < M then v ⟨i.1, hi⟩ else bc (m.node i)

@[simp, grind =]
theorem extendBC_intIdx (m : P1LagrangeMesh hmesh N M) (bc : Euc[d] → ℝ) (v : Fin M → ℝ)
    (i : Fin M) :
    m.extendBC bc v (m.intIdx i) = v i := by
  simp [extendBC, intIdx, i.2]

theorem extendBC_of_ge (m : P1LagrangeMesh hmesh N M) (bc : Euc[d] → ℝ) (v : Fin M → ℝ)
    {i : Fin N} (hi : M ≤ i.1) :
    m.extendBC bc v i = bc (m.node i) :=
  dite_eq_right (not_lt.mpr hi)

private lemma continuous_extendBC (m : P1LagrangeMesh hmesh N M) (bc : Euc[d] → ℝ) :
    Continuous (fun v : Euc[M] ↦ m.extendBC bc v.ofLp) := by
  refine continuous_pi fun i ↦ ?_
  dsimp only [extendBC]
  by_cases hi : i.1 < M
  · simp_rw [dite_eq_left hi]
    exact (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin M ↦ ℝ) ⟨i.1, hi⟩).continuous
  · simp_rw [dite_eq_right hi]
    exact continuous_const

private lemma sum_finN_eq_int_add_bnd (hMN : M ≤ N) (f : Fin N → ℝ) :
    (∑ j : Fin N, f j) =
      (∑ j : Fin M, f ⟨j.1, lt_of_lt_of_le j.2 hMN⟩) +
      (∑ j : Fin N with M ≤ j.1, f j) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.1 < M) f]
  congr 1
  · symm
    refine Finset.sum_nbij (fun (j : Fin M) ↦ (⟨j.1, lt_of_lt_of_le j.2 hMN⟩ : Fin N))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [not_lt]

/-- Reduced right-hand side vector `g ∈ ℝ^{M_h}` after eliminating Dirichlet boundary nodes:
`g_i = b_i - ∑_{j = M_h + 1}^{N_h} (a_{ij}^D + a_{ij}^C + a_{ij}^R) u_D(x_j)`. -/
def wmcRhs (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (i : Fin M) : ℝ :=
  m.loadVec data.src (m.intIdx i) -
    ∑ j : Fin N with M ≤ j.1,
      (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
        m.reacMat data.reac (m.intIdx i) j) * data.bc (m.node j)

/-- Nonlinear residual operator `T : ℝ^{M_h} → ℝ^{M_h}` of the WMC scheme (`\label{sec:analysis}`),
whose zeros `T v = 0` correspond bijectively to solutions `u = (v, u_B)` of `\label{wmc}`. -/
def wmcOp (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (α : (Fin N → ℝ) → Fin N → Fin N → ℝ) (v : Euc[M]) : Euc[M] :=
  WithLp.toLp 2 fun i : Fin M ↦
    ∑ j : Fin M,
      (m.diffMat data.eps (m.intIdx i) (m.intIdx j) +
        m.convMat data.vel (m.intIdx i) (m.intIdx j) +
        m.reacMat data.reac (m.intIdx i) (m.intIdx j)) * v.ofLp j +
    ∑ j ∈ m.offDiagNbr (m.intIdx i),
      (m.wbFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
          (m.intIdx i) j -
        m.wbLimitedFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
          (m.intIdx i) j) -
    m.wmcRhs data i

theorem wmcOp_eq_zero_iff (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (hvel : MemLp data.vel 2 (volume.restrict Ω)) {δ : ℝ} (hδ : 0 < δ)
    (α : (Fin N → ℝ) → Fin N → Fin N → ℝ) (v : Euc[M]) :
    m.wmcOp data δ α v = 0 ↔ m.IsWMCSolutionWith data δ α (m.extendBC data.bc v.ofLp) := by
  let z := m.extendBC data.bc v.ofLp
  have hrow : ∀ i : Fin M,
      (m.wmcOp data δ α v).ofLp i = 0 ↔
        (m.lumpedReac data.reac (m.intIdx i) * z (m.intIdx i) -
          ∑ j ∈ m.offDiagNbr (m.intIdx i),
            (2 * m.artDiff data.vel δ (m.intIdx i) j *
                (m.wbCorrectedBarState data δ (α z) z i j - z (m.intIdx i)) -
              m.diffMat data.eps (m.intIdx i) j * (z j - z (m.intIdx i))) = 0) := by
    intro i
    let coeff : Fin N → ℝ := fun j ↦
      m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
        m.reacMat data.reac (m.intIdx i) j
    have hsplit : ∑ j : Fin N, coeff j * z j =
        (∑ j : Fin M, coeff (m.intIdx j) * v.ofLp j) +
        (∑ j : Fin N with M ≤ j.1, coeff j * data.bc (m.node j)) := by
      have hs := sum_finN_eq_int_add_bnd m.hMN fun j : Fin N ↦ coeff j * z j
      have hi_eq : (∑ j : Fin M, coeff ⟨j.1, lt_of_lt_of_le j.2 m.hMN⟩ *
          z ⟨j.1, lt_of_lt_of_le j.2 m.hMN⟩) =
          ∑ j : Fin M, coeff (m.intIdx j) * v.ofLp j :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [z]
          change coeff (m.intIdx j) * m.extendBC data.bc v.ofLp (m.intIdx j) = _
          rw [m.extendBC_intIdx]
      have hb_eq : (∑ j : Fin N with M ≤ j.1, coeff j * z j) =
          ∑ j : Fin N with M ≤ j.1, coeff j * data.bc (m.node j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          dsimp only [z]
          rw [m.extendBC_of_ge data.bc v.ofLp (Finset.mem_filter.mp hj).2]
      rw [hs, hi_eq, hb_eq]
    have hgal_lump : ∑ j : Fin N, coeff j * z j =
        m.lumpedReac data.reac (m.intIdx i) * z (m.intIdx i) +
        ∑ j ∈ m.offDiagNbr (m.intIdx i), coeff j * (z j - z (m.intIdx i)) := by
      have hsub_nbr : ∑ j : Fin N, coeff j * z j =
          ∑ j ∈ m.nbr (m.intIdx i), coeff j * z j := by
        rw [← Finset.sum_subset (Finset.subset_univ (m.nbr (m.intIdx i)))]
        intro j _ hj
        simp [coeff, m.diffMat_eq_zero_of_notMem_nbr data.eps hj,
          m.convMat_eq_zero_of_notMem_nbr data.vel hj,
          m.reacMat_eq_zero_of_notMem_nbr data.reac hj]
      have hsum_a : ∑ j ∈ m.nbr (m.intIdx i), coeff j = m.lumpedReac data.reac (m.intIdx i) := by
        simp only [coeff, Finset.sum_add_distrib, lumpedReac]
        have hD : ∑ j ∈ m.nbr (m.intIdx i), m.diffMat data.eps (m.intIdx i) j = 0 := by
          rw [Finset.sum_subset (Finset.subset_univ (m.nbr (m.intIdx i)))
            (fun j _ hj ↦ m.diffMat_eq_zero_of_notMem_nbr data.eps hj)]
          exact m.sum_diffMat_row data.eps (m.intIdx i)
        have hC : ∑ j ∈ m.nbr (m.intIdx i), m.convMat data.vel (m.intIdx i) j = 0 := by
          rw [Finset.sum_subset (Finset.subset_univ (m.nbr (m.intIdx i)))
            (fun j _ hj ↦ m.convMat_eq_zero_of_notMem_nbr data.vel hj)]
          exact m.sum_convMat_row hvel (m.intIdx i)
        linarith
      change _ = m.lumpedReac data.reac (m.intIdx i) * z (m.intIdx i) +
        ∑ j ∈ (m.nbr (m.intIdx i)).erase (m.intIdx i), coeff j * (z j - z (m.intIdx i))
      rw [hsub_nbr, ← hsum_a]
      have hsplit1 := Finset.add_sum_erase (m.nbr (m.intIdx i)) (fun j ↦ coeff j * z j)
        (m.self_mem_nbr (m.intIdx i))
      have hsplit2 := Finset.add_sum_erase (m.nbr (m.intIdx i)) coeff (m.self_mem_nbr (m.intIdx i))
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [← hsplit1, ← hsplit2]
      ring
    have h1 := (m.wmc_row_iff_galerkin_defect data hδ (α z) z i).symm
    have hdiff_row : (m.wmcOp data δ α v).ofLp i =
        (∑ j : Fin N, coeff j * z j) - m.loadVec data.src (m.intIdx i) +
        ∑ j ∈ m.offDiagNbr (m.intIdx i),
          (m.wbFlux data δ (α z) z (m.intIdx i) j -
            m.wbLimitedFlux data δ (α z) z (m.intIdx i) j) := by
      dsimp only [wmcOp, wmcRhs, z]
      rw [hsplit]
      ring
    rw [hdiff_row, hgal_lump]
    dsimp only [coeff]
    have hsub_iff :
        m.lumpedReac data.reac (m.intIdx i) * z (m.intIdx i) +
          ∑ j ∈ m.offDiagNbr (m.intIdx i),
            (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
              m.reacMat data.reac (m.intIdx i) j) * (z j - z (m.intIdx i)) -
          m.loadVec data.src (m.intIdx i) +
          ∑ j ∈ m.offDiagNbr (m.intIdx i),
            (m.wbFlux data δ (α z) z (m.intIdx i) j -
              m.wbLimitedFlux data δ (α z) z (m.intIdx i) j) = 0 ↔
        m.lumpedReac data.reac (m.intIdx i) * z (m.intIdx i) +
          ∑ j ∈ m.offDiagNbr (m.intIdx i),
            (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
              m.reacMat data.reac (m.intIdx i) j) * (z j - z (m.intIdx i)) +
          ∑ j ∈ m.offDiagNbr (m.intIdx i),
            (m.wbFlux data δ (α z) z (m.intIdx i) j -
              m.wbLimitedFlux data δ (α z) z (m.intIdx i) j) =
          m.loadVec data.src (m.intIdx i) := by
      constructor <;> intro h <;> linarith
    exact hsub_iff.trans h1
  constructor
  · intro hv0
    refine ⟨fun i ↦ (hrow i).mp ?_, fun i hi ↦ m.extendBC_of_ge data.bc v.ofLp hi⟩
    rw [hv0]
    rfl
  · intro hsol
    apply PiLp.ext
    intro i
    exact (hrow i).mpr (hsol.1 i)

private lemma continuous_wmcOp (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (α : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (hαP_cont : ∀ (i : Fin M), ∀ j ∈ m.offDiagNbr (m.intIdx i),
      Continuous (fun u ↦ α u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j))
    (hlim_cont : ∀ (i : Fin M), ∀ j ∈ m.offDiagNbr (m.intIdx i),
      Continuous (fun u ↦ m.wbLimitedFlux data δ (α u) u (m.intIdx i) j)) :
    Continuous (m.wmcOp data δ α) := by
  have hext := m.continuous_extendBC data.bc
  have hcoord : ∀ i : Fin M, Continuous (fun v : Euc[M] ↦ v.ofLp i) := fun i ↦
    (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin M ↦ ℝ) i).continuous
  have hwf_cont : ∀ (i : Fin M), ∀ j ∈ m.offDiagNbr (m.intIdx i),
      Continuous (fun v : Euc[M] ↦
        m.wbFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
          (m.intIdx i) j) := by
    intro i j hij
    have h1 : Continuous (fun u : Fin N → ℝ ↦
        2 * m.artDiff data.vel δ (m.intIdx i) j * ((u (m.intIdx i) - u j) / 2)) := by fun_prop
    have h2 : Continuous (fun u : Fin N → ℝ ↦
        2 * m.artDiff data.vel δ (m.intIdx i) j *
          (α u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j)) :=
      continuous_const.mul (hαP_cont i j hij)
    have h3 : Continuous (fun u : Fin N → ℝ ↦
        m.reacMat data.reac (m.intIdx i) j * (u (m.intIdx i) - u j)) := by fun_prop
    have hcomp : Continuous (fun u : Fin N → ℝ ↦ m.wbFlux data δ (α u) u (m.intIdx i) j) := by
      have heq : (fun u ↦ m.wbFlux data δ (α u) u (m.intIdx i) j) =
          fun u ↦ (2 * m.artDiff data.vel δ (m.intIdx i) j * ((u (m.intIdx i) - u j) / 2) -
            2 * m.artDiff data.vel δ (m.intIdx i) j *
              (α u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j)) +
            m.reacMat data.reac (m.intIdx i) j * (u (m.intIdx i) - u j) := by
        ext u; simp only [wbFlux]; ring
      rw [heq]
      exact (h1.sub h2).add h3
    exact hcomp.comp hext
  have hrow_cont : ∀ i : Fin M, Continuous (fun v : Euc[M] ↦ (m.wmcOp data δ α v).ofLp i) := by
    intro i
    dsimp only [wmcOp]
    have hlin : Continuous (fun v : Euc[M] ↦
        ∑ j : Fin M,
          (m.diffMat data.eps (m.intIdx i) (m.intIdx j) +
            m.convMat data.vel (m.intIdx i) (m.intIdx j) +
            m.reacMat data.reac (m.intIdx i) (m.intIdx j)) * v.ofLp j) := by
      induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (hcoord a)).add ih
    have hflux_set : ∀ S : Finset (Fin N),
        (∀ j ∈ S, Continuous (fun v : Euc[M] ↦
          m.wbFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
            (m.intIdx i) j -
          m.wbLimitedFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
            (m.intIdx i) j)) →
        Continuous (fun v : Euc[M] ↦ ∑ j ∈ S,
          (m.wbFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
              (m.intIdx i) j -
            m.wbLimitedFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
              (m.intIdx i) j)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp [continuous_const]
      | insert a s ha ih =>
          intro hS
          simp_rw [Finset.sum_insert ha]
          exact (hS a (Finset.mem_insert_self a s)).add
            (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
    exact (hlin.add (hflux_set (m.offDiagNbr (m.intIdx i)) fun j hj ↦
      (hwf_cont i j hj).sub ((hlim_cont i j hj).comp hext))).sub continuous_const
  have heq : m.wmcOp data δ α = fun v : Euc[M] ↦
      ∑ i : Fin M, (m.wmcOp data δ α v).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext v i
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  rw [heq]
  induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hrow_cont a).smul continuous_const).add ih

private lemma reacMat_eq_zero_of_reac_eq_zero (m : P1LagrangeMesh hmesh N M) {reac : Euc[d] → ℝ}
    (hc0 : ∀ x ∈ closure Ω, reac x = 0) (i j : Fin N) :
    m.reacMat reac i j = 0 := by
  simp only [reacMat, Matrix.of_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  simp [hc0 x (subset_closure hx)]

private lemma balFlux_eq_zero_vec_of_reac_eq_zero (m : P1LagrangeMesh hmesh N M) (data : CDRData d)
    (hc0 : ∀ x ∈ closure Ω, data.reac x = 0) (u : Fin N → ℝ) (i j : Fin N) :
    m.balFlux data u i j = m.balFlux data 0 i j := by
  have hns : ∀ k : Fin N, m.netSource data u k = m.netSource data 0 k := fun k ↦ by
    simp [netSource, hc0 (m.node k) (m.node_mem_closure k)]
  simp only [balFlux, hns]

/-- General existence theorem for the WMC nonlinear system (`\label{wmc}`) with any symmetric
correction factor `α(u) ∈ [0, 1]` whose limited balancing fluxes `α_{ij}(u) P_{ij}(u)` and
limited fluxes `f_{ij}^{s,*}(u)` are continuous in `u` (`\label{sec:analysis}`, Theorem 1). -/
theorem exists_wmc_solution_with (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (heps : 0 < data.eps)
    (hvel_smooth : ContDiffOn ℝ 1 data.vel (closure Ω))
    (hdiv : ∀ x ∈ Ω, LinearMap.trace ℝ Euc[d] (fderiv ℝ data.vel x : Euc[d] →ₗ[ℝ] Euc[d]) = 0)
    (hc0 : ∀ x ∈ closure Ω, data.reac x = 0)
    (α : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (hα_symm : ∀ u i j, α u i j = α u j i)
    (hα_Icc : ∀ u (i : Fin M), ∀ j ∈ m.offDiagNbr (m.intIdx i),
      α u (m.intIdx i) j ∈ Set.Icc 0 1)
    (hαP_cont : ∀ (i : Fin M), ∀ j ∈ m.offDiagNbr (m.intIdx i),
      Continuous (fun u ↦ α u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j))
    (hlim_cont : ∀ (i : Fin M), ∀ j ∈ m.offDiagNbr (m.intIdx i),
      Continuous (fun u ↦ m.wbLimitedFlux data δ (α u) u (m.intIdx i) j)) :
    ∃ u : Fin N → ℝ, m.IsWMCSolutionWith data δ α u := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  have hvel_memLp : MemLp data.vel 2 (volume.restrict Ω) :=
    (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
      hmesh.isBounded hvel_smooth.continuousOn).mono_exponent le_top
  obtain ⟨C₁, hC₁_pos, hcoerc⟩ := m.exists_diffMat_coercive heps
  have hconv0 : ∀ v : Euc[M],
      ∑ i : Fin M, ∑ j : Fin M,
        v.ofLp i * m.convMat data.vel (m.intIdx i) (m.intIdx j) * v.ofLp j = 0 :=
    fun v ↦ m.sum_convMat_quad_eq_zero hvel_smooth hdiv v.ofLp
  have hreac0 : ∀ i j : Fin N, m.reacMat data.reac i j = 0 :=
    m.reacMat_eq_zero_of_reac_eq_zero hc0
  let C₂ : ℝ :=
    (∑ i : Fin N with M ≤ i.1, ∑ j : Fin N with j.1 < M,
      |m.artDiff data.vel δ i j| * |data.bc (m.node i)|) +
    2 * ∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
      |m.artDiff data.vel δ (m.intIdx i) j| * |m.balFlux data 0 (m.intIdx i) j|
  let C₃ : ℝ :=
    (∑ i : Fin N with M ≤ i.1, ∑ j : Fin N with M ≤ j.1,
      |m.artDiff data.vel δ i j| * |data.bc (m.node i) - data.bc (m.node j)| *
        |data.bc (m.node i)|) +
    (∑ i : Fin N with M ≤ i.1, ∑ j : Fin N with j.1 < M,
      |m.artDiff data.vel δ i j| * |data.bc (m.node i)| ^ 2)
  have hC₂_nn : 0 ≤ C₂ := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hC₃_nn : 0 ≤ C₃ := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (sq_nonneg _))
  let g : Euc[M] := WithLp.toLp 2 (m.wmcRhs data)
  have hinner_bound : ∀ v : Euc[M],
      C₁ * ‖v‖ ^ 2 - (C₂ + ‖g‖) * ‖v‖ - C₃ ≤ inner ℝ (m.wmcOp data δ α v) v := by
    intro v
    let z : Fin N → ℝ := m.extendBC data.bc v.ofLp
    let b : Fin N → Fin N → ℝ := m.fluxCorrRatio data δ (α z) z
    have hb_symm : ∀ i j, b i j = b j i := m.fluxCorrRatio_symm data δ (hα_symm z) z
    have hb_Icc : ∀ i j, b i j ∈ Set.Icc 0 1 := m.fluxCorrRatio_mem_Icc data hδ (α z) z
    have hbd_nn : ∀ i j, 0 ≤ b i j * m.artDiff data.vel δ i j :=
      m.fluxCorrRatio_mul_artDiff_nonneg data hδ (hα_symm z) z
    have hinner_expand : inner ℝ (m.wmcOp data δ α v) v =
        (∑ i : Fin M, ∑ j : Fin M,
          v.ofLp i * m.diffMat data.eps (m.intIdx i) (m.intIdx j) * v.ofLp j) +
        (∑ i : Fin M, ∑ j : Fin M,
          v.ofLp i * m.convMat data.vel (m.intIdx i) (m.intIdx j) * v.ofLp j) +
        (∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
          v.ofLp i * (m.wbFlux data δ (α z) z (m.intIdx i) j -
            m.wbLimitedFlux data δ (α z) z (m.intIdx i) j)) -
        inner ℝ g v := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      dsimp only [wmcOp, g, z]
      simp only [RCLike.inner_apply, conj_trivial]
      have hterm_i : ∀ i : Fin M,
          v.ofLp i * ((∑ j : Fin M,
              (m.diffMat data.eps (m.intIdx i) (m.intIdx j) +
                m.convMat data.vel (m.intIdx i) (m.intIdx j) +
                m.reacMat data.reac (m.intIdx i) (m.intIdx j)) * v.ofLp j) +
            (∑ j ∈ m.offDiagNbr (m.intIdx i),
              (m.wbFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
                  (m.intIdx i) j -
                m.wbLimitedFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
                  (m.intIdx i) j)) - m.wmcRhs data i) =
          (∑ j : Fin M, v.ofLp i * m.diffMat data.eps (m.intIdx i) (m.intIdx j) * v.ofLp j) +
          (∑ j : Fin M, v.ofLp i * m.convMat data.vel (m.intIdx i) (m.intIdx j) * v.ofLp j) +
          (∑ j ∈ m.offDiagNbr (m.intIdx i),
            v.ofLp i * (m.wbFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
                (m.intIdx i) j -
              m.wbLimitedFlux data δ (α (m.extendBC data.bc v.ofLp)) (m.extendBC data.bc v.ofLp)
                (m.intIdx i) j)) -
          v.ofLp i * m.wmcRhs data i := by
        intro i
        rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hreac0]
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm_i i, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_add_distrib]
    let termI : ℝ := ∑ i : Fin N, ∑ j : Fin N,
      b i j * m.artDiff data.vel δ i j * (z i - z j) * z i
    let termII : ℝ :=
      (∑ i : Fin N with M ≤ i.1, ∑ j : Fin N,
        b i j * m.artDiff data.vel δ i j * (z i - z j) * z i) +
      2 * ∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
        m.artDiff data.vel δ (m.intIdx i) j * (b (m.intIdx i) j * α z (m.intIdx i) j) *
          m.balFlux data 0 (m.intIdx i) j * v.ofLp i
    have hflux_split :
        (∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
          v.ofLp i * (m.wbFlux data δ (α z) z (m.intIdx i) j -
            m.wbLimitedFlux data δ (α z) z (m.intIdx i) j)) = termI - termII := by
      have hterm_pt : ∀ (i : Fin M), ∀ j ∈ m.offDiagNbr (m.intIdx i),
          v.ofLp i * (m.wbFlux data δ (α z) z (m.intIdx i) j -
            m.wbLimitedFlux data δ (α z) z (m.intIdx i) j) =
          b (m.intIdx i) j * m.artDiff data.vel δ (m.intIdx i) j *
            (z (m.intIdx i) - z j) * z (m.intIdx i) -
          2 * (m.artDiff data.vel δ (m.intIdx i) j * (b (m.intIdx i) j * α z (m.intIdx i) j) *
            m.balFlux data 0 (m.intIdx i) j * v.ofLp i) := by
        intro i j hij
        rw [← m.fluxCorrRatio_mul_wbFlux_eq data hδ (α z) z i hij]
        change v.ofLp i * (b (m.intIdx i) j * m.wbFlux data δ (α z) z (m.intIdx i) j) = _
        have hzi : z (m.intIdx i) = v.ofLp i := m.extendBC_intIdx data.bc v.ofLp i
        have hd_ne : m.artDiff data.vel δ (m.intIdx i) j ≠ 0 :=
          (m.artDiff_offDiag_pos data.vel hδ hij).ne'
        simp only [wbFlux, hreac0, zero_mul, add_zero,
          m.balFlux_eq_zero_vec_of_reac_eq_zero data hc0 z]
        rw [hzi]
        field_simp [hd_ne]
      have hsum_off : ∀ i : Fin M,
          (∑ j ∈ m.offDiagNbr (m.intIdx i),
            b (m.intIdx i) j * m.artDiff data.vel δ (m.intIdx i) j *
              (z (m.intIdx i) - z j) * z (m.intIdx i)) =
          ∑ j : Fin N,
            b (m.intIdx i) j * m.artDiff data.vel δ (m.intIdx i) j *
              (z (m.intIdx i) - z j) * z (m.intIdx i) := fun i ↦
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
          dsimp only [b]
          rw [m.fluxCorrRatio_eq_zero_of_notMem_offDiagNbr data δ (α z) z i hj,
            zero_mul, zero_mul, zero_mul]
      have hsplitI := sum_finN_eq_int_add_bnd m.hMN fun i : Fin N ↦
        ∑ j : Fin N, b i j * m.artDiff data.vel δ i j * (z i - z j) * z i
      dsimp only [termI, termII]
      rw [hsplitI]
      have hintI : ∑ i : Fin M, ∑ j : Fin N,
          b ⟨i.1, lt_of_lt_of_le i.2 m.hMN⟩ j *
            m.artDiff data.vel δ ⟨i.1, lt_of_lt_of_le i.2 m.hMN⟩ j *
            (z ⟨i.1, lt_of_lt_of_le i.2 m.hMN⟩ - z j) *
            z ⟨i.1, lt_of_lt_of_le i.2 m.hMN⟩ =
          ∑ i : Fin M, ∑ j : Fin N,
            b (m.intIdx i) j * m.artDiff data.vel δ (m.intIdx i) j *
              (z (m.intIdx i) - z j) * z (m.intIdx i) := rfl
      rw [hintI]
      calc ∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
              v.ofLp i * (m.wbFlux data δ (α z) z (m.intIdx i) j -
                m.wbLimitedFlux data δ (α z) z (m.intIdx i) j)
          = ∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
              (b (m.intIdx i) j * m.artDiff data.vel δ (m.intIdx i) j *
                (z (m.intIdx i) - z j) * z (m.intIdx i) -
              2 * (m.artDiff data.vel δ (m.intIdx i) j * (b (m.intIdx i) j * α z (m.intIdx i) j) *
                m.balFlux data 0 (m.intIdx i) j * v.ofLp i)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hterm_pt i j hj
        _ = (∑ i : Fin M, ∑ j : Fin N,
              b (m.intIdx i) j * m.artDiff data.vel δ (m.intIdx i) j *
                (z (m.intIdx i) - z j) * z (m.intIdx i)) -
            2 * ∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
              m.artDiff data.vel δ (m.intIdx i) j * (b (m.intIdx i) j * α z (m.intIdx i) j) *
                m.balFlux data 0 (m.intIdx i) j * v.ofLp i := by
            simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_off]
        _ = _ := by ring
    have htermI_nn : 0 ≤ termI := by
      have hswap : termI = ∑ i : Fin N, ∑ j : Fin N,
          b i j * m.artDiff data.vel δ i j * (z j - z i) * z j := by
        dsimp only [termI]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hb_symm j i, m.artDiff_symm data.vel δ j i]
      have h2I : 2 * termI = ∑ i : Fin N, ∑ j : Fin N,
          b i j * m.artDiff data.vel δ i j * (z i - z j) ^ 2 := by
        calc 2 * termI = termI + termI := two_mul _
          _ = (∑ i : Fin N, ∑ j : Fin N,
                b i j * m.artDiff data.vel δ i j * (z i - z j) * z i) +
              (∑ i : Fin N, ∑ j : Fin N,
                b i j * m.artDiff data.vel δ i j * (z j - z i) * z j) := by
              conv_rhs => rw [← hswap]
          _ = ∑ i : Fin N, ∑ j : Fin N,
                b i j * m.artDiff data.vel δ i j * (z i - z j) ^ 2 := by
              simp_rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      have h2nn : 0 ≤ 2 * termI := by
        rw [h2I]
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hbd_nn i j) (sq_nonneg _)
      linarith
    have htermII_le : |termII| ≤ C₂ * ‖v‖ + C₃ := by
      have hb_abs : ∀ i j, |b i j| ≤ 1 := fun i j ↦ by
        rw [abs_of_nonneg (hb_Icc i j).1]; exact (hb_Icc i j).2
      have hsum1 :
          |∑ i : Fin N with M ≤ i.1, ∑ j : Fin N,
            b i j * m.artDiff data.vel δ i j * (z i - z j) * z i| ≤
          (∑ i : Fin N with M ≤ i.1, ∑ j : Fin N with j.1 < M,
            |m.artDiff data.vel δ i j| * |data.bc (m.node i)|) * ‖v‖ + C₃ := by
        calc |∑ i : Fin N with M ≤ i.1, ∑ j : Fin N,
                b i j * m.artDiff data.vel δ i j * (z i - z j) * z i|
            ≤ ∑ i : Fin N with M ≤ i.1, ∑ j : Fin N,
                |b i j * m.artDiff data.vel δ i j * (z i - z j) * z i| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : Fin N with M ≤ i.1,
                ((∑ j : Fin N with j.1 < M,
                    (|m.artDiff data.vel δ i j| * |data.bc (m.node i)| * ‖v‖ +
                    |m.artDiff data.vel δ i j| * |data.bc (m.node i)| ^ 2)) +
                  (∑ j : Fin N with M ≤ j.1,
                    |m.artDiff data.vel δ i j| * |data.bc (m.node i) - data.bc (m.node j)| *
                      |data.bc (m.node i)|)) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hiM : M ≤ i.1 := (Finset.mem_filter.mp hi).2
              have hzi : z i = data.bc (m.node i) := m.extendBC_of_ge data.bc v.ofLp hiM
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.1 < M)]
              refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) ?_
              · have hjM : j.1 < M := (Finset.mem_filter.mp hj).2
                have hzj : z j = v.ofLp ⟨j.1, hjM⟩ :=
                  m.extendBC_intIdx data.bc v.ofLp ⟨j.1, hjM⟩
                have hvj : |v.ofLp ⟨j.1, hjM⟩| ≤ ‖v‖ := PiLp.norm_apply_le v ⟨j.1, hjM⟩
                simp only [abs_mul, hzi, hzj]
                calc |b i j| * |m.artDiff data.vel δ i j| *
                        |data.bc (m.node i) - v.ofLp ⟨j.1, hjM⟩| * |data.bc (m.node i)|
                    ≤ 1 * |m.artDiff data.vel δ i j| *
                        (|data.bc (m.node i)| + ‖v‖) * |data.bc (m.node i)| := by
                      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                      refine mul_le_mul ?_ ((abs_sub _ _).trans (add_le_add_right hvj _))
                        (abs_nonneg _) (mul_nonneg zero_le_one (abs_nonneg _))
                      exact mul_le_mul_of_nonneg_right (hb_abs i j) (abs_nonneg _)
                  _ = |m.artDiff data.vel δ i j| * |data.bc (m.node i)| * ‖v‖ +
                        |m.artDiff data.vel δ i j| * |data.bc (m.node i)| ^ 2 := by ring
              · have hfilt : Finset.univ.filter (fun j : Fin N ↦ ¬j.1 < M) =
                    Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1) := by
                  ext j; simp [not_lt]
                rw [hfilt]
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjM : M ≤ j.1 := (Finset.mem_filter.mp hj).2
                have hzj : z j = data.bc (m.node j) := m.extendBC_of_ge data.bc v.ofLp hjM
                simp only [abs_mul, hzi, hzj]
                calc |b i j| * |m.artDiff data.vel δ i j| *
                        |data.bc (m.node i) - data.bc (m.node j)| * |data.bc (m.node i)|
                    ≤ 1 * |m.artDiff data.vel δ i j| *
                        |data.bc (m.node i) - data.bc (m.node j)| * |data.bc (m.node i)| := by
                      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                      exact mul_le_mul_of_nonneg_right (hb_abs i j) (abs_nonneg _)
                  _ = _ := by ring
          _ = (∑ i : Fin N with M ≤ i.1, ∑ j : Fin N with j.1 < M,
                |m.artDiff data.vel δ i j| * |data.bc (m.node i)|) * ‖v‖ + C₃ := by
              dsimp only [C₃]
              simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
              ring
      have hsum2 :
          |2 * ∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
            m.artDiff data.vel δ (m.intIdx i) j * (b (m.intIdx i) j * α z (m.intIdx i) j) *
              m.balFlux data 0 (m.intIdx i) j * v.ofLp i| ≤
          (2 * ∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
            |m.artDiff data.vel δ (m.intIdx i) j| * |m.balFlux data 0 (m.intIdx i) j|) * ‖v‖ := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        have hinner2 :
            |∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
              m.artDiff data.vel δ (m.intIdx i) j * (b (m.intIdx i) j * α z (m.intIdx i) j) *
                m.balFlux data 0 (m.intIdx i) j * v.ofLp i| ≤
            (∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
              |m.artDiff data.vel δ (m.intIdx i) j| * |m.balFlux data 0 (m.intIdx i) j|) * ‖v‖ := by
          calc |∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
                  m.artDiff data.vel δ (m.intIdx i) j * (b (m.intIdx i) j * α z (m.intIdx i) j) *
                    m.balFlux data 0 (m.intIdx i) j * v.ofLp i|
              ≤ ∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
                  |m.artDiff data.vel δ (m.intIdx i) j * (b (m.intIdx i) j * α z (m.intIdx i) j) *
                    m.balFlux data 0 (m.intIdx i) j * v.ofLp i| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
                  |m.artDiff data.vel δ (m.intIdx i) j| * |m.balFlux data 0 (m.intIdx i) j| *
                    ‖v‖ := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
                have hα_abs : |α z (m.intIdx i) j| ≤ 1 := by
                  rw [abs_of_nonneg (hα_Icc z i j hj).1]; exact (hα_Icc z i j hj).2
                have hvi : |v.ofLp i| ≤ ‖v‖ := PiLp.norm_apply_le v i
                simp only [abs_mul]
                calc |m.artDiff data.vel δ (m.intIdx i) j| *
                        (|b (m.intIdx i) j| * |α z (m.intIdx i) j|) *
                        |m.balFlux data 0 (m.intIdx i) j| * |v.ofLp i|
                    ≤ |m.artDiff data.vel δ (m.intIdx i) j| * (1 * 1) *
                        |m.balFlux data 0 (m.intIdx i) j| * ‖v‖ := by
                      refine mul_le_mul ?_ hvi (abs_nonneg _) (by positivity)
                      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                      exact mul_le_mul_of_nonneg_left
                        (mul_le_mul (hb_abs _ _) hα_abs (abs_nonneg _) zero_le_one) (abs_nonneg _)
                  _ = |m.artDiff data.vel δ (m.intIdx i) j| *
                        |m.balFlux data 0 (m.intIdx i) j| * ‖v‖ := by ring
            _ = (∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
                  |m.artDiff data.vel δ (m.intIdx i) j| * |m.balFlux data 0 (m.intIdx i) j|) *
                  ‖v‖ := by simp_rw [← Finset.sum_mul]
        calc 2 * |∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
                m.artDiff data.vel δ (m.intIdx i) j * (b (m.intIdx i) j * α z (m.intIdx i) j) *
                  m.balFlux data 0 (m.intIdx i) j * v.ofLp i|
            ≤ 2 * ((∑ i : Fin M, ∑ j ∈ m.offDiagNbr (m.intIdx i),
                |m.artDiff data.vel δ (m.intIdx i) j| * |m.balFlux data 0 (m.intIdx i) j|) *
                ‖v‖) := mul_le_mul_of_nonneg_left hinner2 zero_le_two
          _ = _ := by ring
      dsimp only [termII, C₂]
      calc |_| ≤ _ + _ := abs_add_le _ _
        _ ≤ _ := add_le_add hsum1 hsum2
        _ = _ := by ring
    have hgv_le : inner ℝ g v ≤ ‖g‖ * ‖v‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm g v)
    have hII_up : termII ≤ C₂ * ‖v‖ + C₃ := (le_abs_self _).trans htermII_le
    rw [hinner_expand, hflux_split, hconv0 v]
    have hdiff_v := hcoerc v
    linarith
  let K : ℝ := max 1 ((C₂ + C₃ + ‖g‖ + 1) / C₁)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hK_gt : (C₂ + C₃ + ‖g‖ + 1) / C₁ ≤ K := le_max_right _ _
  have hpos_sphere : ∀ v : Euc[M], ‖v‖ = K → 0 < inner ℝ (m.wmcOp data δ α v) v := by
    intro v hvK
    have hb := hinner_bound v
    rw [hvK] at hb
    have hC₃K : C₃ ≤ C₃ * K := le_mul_of_one_le_right hC₃_nn hK1
    have hC₁K : C₂ + C₃ + ‖g‖ + 1 ≤ C₁ * K := by
      rw [mul_comm]
      exact (div_le_iff₀ hC₁_pos).mp hK_gt
    have hlin_lt : (C₂ + ‖g‖) * K + C₃ < (C₁ * K) * K := by
      calc (C₂ + ‖g‖) * K + C₃ ≤ (C₂ + ‖g‖) * K + C₃ * K :=
            add_le_add_right hC₃K ((C₂ + ‖g‖) * K)
        _ = (C₂ + C₃ + ‖g‖) * K := by ring
        _ < (C₂ + C₃ + ‖g‖ + 1) * K := mul_lt_mul_of_pos_right (by linarith) hK_pos
        _ ≤ (C₁ * K) * K := mul_le_mul_of_nonneg_right hC₁K hK_pos.le
    have hsq : (C₁ * K) * K = C₁ * K ^ 2 := by ring
    linarith
  obtain ⟨v, _, hv0⟩ := temam_acute_angle_zero
    (m.continuous_wmcOp data δ α hαP_cont hlim_cont) hK_pos hpos_sphere
  exact ⟨m.extendBC data.bc v.ofLp, (m.wmcOp_eq_zero_iff hvel_memLp hδ α v).mp hv0⟩

/-- **Theorem 1 (`\label{sec:analysis}`)**:
for `ε > 0`, divergence-free velocity `∇ ⋅ v = 0`, and zero reaction `c ≡ 0`, the nonlinear
well-balanced monolithic convex limiting scheme (`\label{wmc}`) admits at least one solution. -/
theorem exists_wmc_solution (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (heps : 0 < data.eps)
    (hvel_smooth : ContDiffOn ℝ 1 data.vel (closure Ω))
    (hdiv : ∀ x ∈ Ω, LinearMap.trace ℝ Euc[d] (fderiv ℝ data.vel x : Euc[d] →ₗ[ℝ] Euc[d]) = 0)
    (hc0 : ∀ x ∈ closure Ω, data.reac x = 0) :
    ∃ u : Fin N → ℝ, m.IsWMCSolution data δ u :=
  m.exists_wmc_solution_with data hδ heps hvel_smooth hdiv hc0 (m.corrFactor data δ)
    (fun u i j ↦ m.corrFactor_symm data δ u i j)
    (fun u _ _ hij ↦ m.corrFactor_mem_Icc data hδ u hij)
    (fun _ _ hij ↦ m.continuous_corrFactor_mul_balFlux data hδ hij)
    (fun i _ hij ↦ m.continuous_wbLimitedFlux data hδ i hij)

/-- Solvability of the WMC scheme with the simplified fictitious-node-free limiter `α̃_{ij}`
(`\label{remark:simpler}`) under the assumptions of Theorem 1 (`ε > 0`, `∇ ⋅ v = 0`, `c ≡ 0`). -/
theorem exists_simplified_wmc_solution (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (heps : 0 < data.eps)
    (hvel_smooth : ContDiffOn ℝ 1 data.vel (closure Ω))
    (hdiv : ∀ x ∈ Ω, LinearMap.trace ℝ Euc[d] (fderiv ℝ data.vel x : Euc[d] →ₗ[ℝ] Euc[d]) = 0)
    (hc0 : ∀ x ∈ closure Ω, data.reac x = 0) :
    ∃ u : Fin N → ℝ, m.IsWMCSolutionWith data δ (m.simplifiedCorrFactor data δ) u := by
  refine m.exists_wmc_solution_with data hδ heps hvel_smooth hdiv hc0
    (m.simplifiedCorrFactor data δ)
    (fun u i j ↦ m.simplifiedCorrFactor_symm data δ u i j)
    (fun u _ _ hij ↦ m.simplifiedCorrFactor_mem_Icc data hδ u hij) ?_
    (fun i _ hij ↦ m.continuous_simplified_wbLimitedFlux data hδ i hij)
  intro i j hij
  have hbal0 : ∀ u : Fin N → ℝ,
      m.balFlux data u (m.intIdx i) j = m.balFlux data 0 (m.intIdx i) j := fun u ↦
    m.balFlux_eq_zero_vec_of_reac_eq_zero data hc0 u (m.intIdx i) j
  simp_rw [hbal0]
  by_cases hp0 : m.balFlux data 0 (m.intIdx i) j = 0
  · simp [hp0, continuous_const]
  · have hqplus_cont : ∀ (k : Fin M) (l : Fin N),
        Continuous (fun u ↦ m.simplifiedBoundPlus data δ u k l) := fun k l ↦ by
      simp only [simplifiedBoundPlus, barState]
      have h1 : Continuous (fun u : Fin N → ℝ ↦ max (u (m.intIdx k)) (u l)) := by fun_prop
      have h2 : Continuous (fun u : Fin N → ℝ ↦
          (u l + u (m.intIdx k)) / 2 -
            m.convMat data.vel (m.intIdx k) l * (u l - u (m.intIdx k)) /
              (2 * m.artDiff data.vel δ (m.intIdx k) l)) := by fun_prop
      exact (h1.sub h2).sub continuous_const
    have hqminus_cont : ∀ (k : Fin M) (l : Fin N),
        Continuous (fun u ↦ m.simplifiedBoundMinus data δ u k l) := fun k l ↦ by
      simp only [simplifiedBoundMinus, barState]
      have h1 : Continuous (fun u : Fin N → ℝ ↦ min (u (m.intIdx k)) (u l)) := by fun_prop
      have h2 : Continuous (fun u : Fin N → ℝ ↦
          (u l + u (m.intIdx k)) / 2 -
            m.convMat data.vel (m.intIdx k) l * (u l - u (m.intIdx k)) /
              (2 * m.artDiff data.vel δ (m.intIdx k) l)) := by fun_prop
      exact (h1.sub h2).sub continuous_const
    have hR_cont : ∀ {a b : Fin N}, b ∈ m.offDiagNbr a → m.balFlux data 0 a b ≠ 0 →
        Continuous (fun u ↦ m.simplifiedLimRatio data δ u a b) := by
      intro a b hab hp_ne
      dsimp only [simplifiedLimRatio]
      by_cases ha : a.1 < M
      · simp_rw [dite_eq_left ha]
        let aM : Fin M := ⟨a.1, ha⟩
        have ha_eq : m.intIdx aM = a := Fin.ext rfl
        have hab' : b ∈ m.offDiagNbr (m.intIdx aM) := by rwa [ha_eq]
        have hba : m.loadVec data.src a = m.loadVec data.src (m.intIdx aM) := rfl
        have hpa : ∀ u : Fin N → ℝ, m.balFlux data u a b = m.balFlux data 0 a b := fun u ↦
          m.balFlux_eq_zero_vec_of_reac_eq_zero data hc0 u a b
        simp_rw [hba, hpa]
        have haC : 0 < m.lumpedConv data.vel δ (m.intIdx aM) := m.lumpedConv_pos data.vel hδ aM
        have hqp_nn : m.loadVec data.src (m.intIdx aM) ≤ 0 →
            ∀ u : Fin N → ℝ, 0 ≤ m.simplifiedBoundPlus data δ u aM b := fun hb u ↦ by
          have hbar := (m.barState_mem_Icc data.vel hδ u hab').2
          have hdiv := div_nonpos_of_nonpos_of_nonneg hb haC.le
          simp only [simplifiedBoundPlus]; linarith
        have hqm_np : 0 ≤ m.loadVec data.src (m.intIdx aM) →
            ∀ u : Fin N → ℝ, m.simplifiedBoundMinus data δ u aM b ≤ 0 := fun hb u ↦ by
          have hbar := (m.barState_mem_Icc data.vel hδ u hab').1
          have hdiv := div_nonneg hb haC.le
          simp only [simplifiedBoundMinus]; linarith
        have hmin_minus : 0 ≤ m.loadVec data.src (m.intIdx aM) → m.balFlux data 0 a b < 0 →
            Continuous (fun u : Fin N → ℝ ↦
              if 0 ≤ m.loadVec data.src (m.intIdx aM) ∧
                  m.balFlux data 0 a b < m.simplifiedBoundMinus data δ u aM b then
                m.simplifiedBoundMinus data δ u aM b / m.balFlux data 0 a b
              else 1) := by
          intro h0_b hp_neg
          have heq : (fun u : Fin N → ℝ ↦
              if 0 ≤ m.loadVec data.src (m.intIdx aM) ∧
                  m.balFlux data 0 a b < m.simplifiedBoundMinus data δ u aM b then
                m.simplifiedBoundMinus data δ u aM b / m.balFlux data 0 a b
              else 1) =
              fun u ↦ min (m.simplifiedBoundMinus data δ u aM b / m.balFlux data 0 a b) 1 := by
            ext u; split_ifs with h
            · exact (min_eq_left ((div_le_one_of_neg hp_neg).mpr h.2.le)).symm
            · exact (min_eq_right
                ((one_le_div_of_neg hp_neg).mpr (not_lt.mp fun hlt ↦ h ⟨h0_b, hlt⟩))).symm
          rw [heq]; exact ((hqminus_cont aM b).div_const _).min continuous_const
        by_cases h1_b : m.loadVec data.src (m.intIdx aM) ≤ 0
        · rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
          · have hnot1 : ∀ u : Fin N → ℝ,
                ¬(m.loadVec data.src (m.intIdx aM) ≤ 0 ∧
                  m.simplifiedBoundPlus data δ u aM b < m.balFlux data 0 a b) := fun u h ↦ by
              linarith [hqp_nn h1_b u, h.2]
            have heq_ite : (fun u : Fin N → ℝ ↦
                if m.loadVec data.src (m.intIdx aM) ≤ 0 ∧
                    m.simplifiedBoundPlus data δ u aM b < m.balFlux data 0 a b then
                  m.simplifiedBoundPlus data δ u aM b / m.balFlux data 0 a b
                else if 0 ≤ m.loadVec data.src (m.intIdx aM) ∧
                    m.balFlux data 0 a b < m.simplifiedBoundMinus data δ u aM b then
                  m.simplifiedBoundMinus data δ u aM b / m.balFlux data 0 a b
                else 1) =
                fun u : Fin N → ℝ ↦
                  if 0 ≤ m.loadVec data.src (m.intIdx aM) ∧
                      m.balFlux data 0 a b < m.simplifiedBoundMinus data δ u aM b then
                    m.simplifiedBoundMinus data δ u aM b / m.balFlux data 0 a b
                  else 1 := by
              ext u; exact ite_eq_right (hnot1 u)
            rw [heq_ite]
            by_cases h0_b : 0 ≤ m.loadVec data.src (m.intIdx aM)
            · exact hmin_minus h0_b hp_neg
            · simp_rw [ite_eq_right (fun h : 0 ≤ m.loadVec data.src (m.intIdx aM) ∧ _ ↦ h0_b h.1)]
              exact continuous_const
          · have hnot2 : ∀ u : Fin N → ℝ,
                ¬(0 ≤ m.loadVec data.src (m.intIdx aM) ∧
                  m.balFlux data 0 a b < m.simplifiedBoundMinus data δ u aM b) := fun u h ↦ by
              linarith [hqm_np h.1 u, h.2]
            have heq : (fun u : Fin N → ℝ ↦
                if m.loadVec data.src (m.intIdx aM) ≤ 0 ∧
                    m.simplifiedBoundPlus data δ u aM b < m.balFlux data 0 a b then
                  m.simplifiedBoundPlus data δ u aM b / m.balFlux data 0 a b
                else if 0 ≤ m.loadVec data.src (m.intIdx aM) ∧
                    m.balFlux data 0 a b < m.simplifiedBoundMinus data δ u aM b then
                  m.simplifiedBoundMinus data δ u aM b / m.balFlux data 0 a b
                else 1) =
                fun u ↦ min (m.simplifiedBoundPlus data δ u aM b / m.balFlux data 0 a b) 1 := by
              ext u; split_ifs with h1 h2
              · exact (min_eq_left ((div_le_one hp_pos).mpr h1.2.le)).symm
              · exact False.elim (hnot2 u h2)
              · exact (min_eq_right
                  ((one_le_div hp_pos).mpr (not_lt.mp fun hlt ↦ h1 ⟨h1_b, hlt⟩))).symm
            rw [heq]; exact ((hqplus_cont aM b).div_const _).min continuous_const
        · have h0_b : 0 ≤ m.loadVec data.src (m.intIdx aM) := (not_le.mp h1_b).le
          simp_rw [ite_eq_right (fun h : m.loadVec data.src (m.intIdx aM) ≤ 0 ∧ _ ↦ h1_b h.1)]
          rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
          · exact hmin_minus h0_b hp_neg
          · have hnot2 : ∀ u : Fin N → ℝ,
                ¬(0 ≤ m.loadVec data.src (m.intIdx aM) ∧
                  m.balFlux data 0 a b < m.simplifiedBoundMinus data δ u aM b) := fun u h ↦ by
              linarith [hqm_np h.1 u, h.2]
            have heq_ite : (fun u : Fin N → ℝ ↦
                if 0 ≤ m.loadVec data.src (m.intIdx aM) ∧
                    m.balFlux data 0 a b < m.simplifiedBoundMinus data δ u aM b then
                  m.simplifiedBoundMinus data δ u aM b / m.balFlux data 0 a b
                else 1) = fun _ ↦ (1 : ℝ) := by
              ext u; exact ite_eq_right (hnot2 u)
            rw [heq_ite]
            exact continuous_const
      · simp_rw [dite_eq_right ha]
        exact continuous_const
    have hp0_symm : m.balFlux data 0 j (m.intIdx i) ≠ 0 := by
      rw [m.balFlux_skew data 0 j (m.intIdx i), neg_ne_zero]
      exact hp0
    exact ((hR_cont hij hp0).min (hR_cont (m.offDiagNbr_symm.mp hij) hp0_symm)).mul
      continuous_const

end P1LagrangeMesh

end Papers.arxiv_2401_03964
