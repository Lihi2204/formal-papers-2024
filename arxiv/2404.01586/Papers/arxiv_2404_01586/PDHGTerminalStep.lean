module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.PDHGDualForm

/-!
# PDHG Dual Extrapolation and Terminal Density Proximal Projection

Formalizes the Chambolle-Pock dual extrapolation step, the discrete terminal density proximal
objective, the unconstrained Gauss-Legendre nodal equivalence, the nonnegative cone
`nonnegSpatialFESpaceM`, the projected nodal update and variational inequality equivalence, and the
Section 3.2.3 terminal negativity counterexample on `unitCube3D` (`arXiv:2404.01586v1`,
Sections 3.2, 3.2.2, 3.2.3, and 4.1). All declarations depend only on standard Lean axioms.

## Main declarations

* `pdhgExtrapolate`, `pdhgExtrapolate_eq_add_sub`: over-relaxed dual extrapolation
  `\tilde\phi_h^{k+1} = 2\phi_h^{k+1} - \phi_h^k`.
* `pdhgTerminalObjective`, `terminal_variational_iff_nodal`,
  `isMinOn_pdhgTerminalObjective_iff_nodal`, `isMinOn_pdhgTerminalObjective_iff_variational`:
  unconstrained terminal density proximal objective and nodal/variational equivalences.
* `nonnegSpatialFESpaceM`, `convex_nonnegSpatialFESpaceM`,
  `isMinOn_pdhgTerminalObjective_nonneg_iff`, `isMinOn_pdhgTerminalObjective_nonneg_iff_vi`:
  nonnegative spatial finite element cone and projected `max(0, \cdot)` / VI equivalences.
* `errata_step3_terminal_negativity_counterexample`: explicit Section 4.1 counterexample on
  `unitCube3D` (`meshGrid16Cube3D`, `N_T = 8`, `T = 1`, `deg = 3`, `N = 3`, `σ_u = 1`).

## Source correspondence

* `arXiv:2404.01586v1`, Section 3.2, eqs. `(3.8b)`–`(3.8c)`, Section 3.2.2, eq. `(3.12)`,
  Section 3.2.3, eqs. `(3.13)`–`(3.14)`, and Section 4.1: `pdhgExtrapolate`,
  `pdhgExtrapolate_eq_add_sub`, `pdhgTerminalObjective`, `terminal_variational_iff_nodal`,
  `isMinOn_pdhgTerminalObjective_iff_nodal`, `isMinOn_pdhgTerminalObjective_iff_variational`,
  `nonnegSpatialFESpaceM`, `isMinOn_pdhgTerminalObjective_nonneg_iff`,
  `isMinOn_pdhgTerminalObjective_nonneg_iff_vi`,
  `errata_step3_terminal_negativity_counterexample`.

## Formalization Notes

* In `arXiv:2404.01586v1`, Section 3.2.3, eqs. `(3.13)`–`(3.14)` state the unconstrained `L^2`
  update `\varrho_h = \varrho_h^k - \sigma_u \sum_{i=1}^N \tilde\phi_{i,h}^{k+1}` on `M_h^{k-1}`,
  whereas Section 3.1 restricts `\varrho_h` to nonnegative Gauss-Legendre nodal values;
  `errata_step3_terminal_negativity_counterexample` constructs admissible Section 4.1 iterates on
  `[0, 1]^3` where `(3.14)` equals `-2 < 0` at every spatial node, and
  `isMinOn_pdhgTerminalObjective_nonneg_iff` proves the projected update `\max(0, \cdot)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Polynomial Topology

/-! ### 1. Dual Extrapolation Step -/

section ExtrapolationStep

variable {d N : ℕ}

/-- Over-relaxed Chambolle-Pock dual extrapolation
`\tilde\phi_h^{k+1} = 2\phi_h^{k+1} - \phi_h^k`. -/
def pdhgExtrapolate (φ_curr φ_next : DualTuple d N) (i : Fin N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := 2 * φ_next i t x - φ_curr i t x

theorem pdhgExtrapolate_def (φ_curr φ_next : DualTuple d N) (i : Fin N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pdhgExtrapolate φ_curr φ_next i t x = 2 * φ_next i t x - φ_curr i t x := by rfl

@[simp, grind =] theorem pdhgExtrapolate_apply (φ_curr φ_next : DualTuple d N) (i : Fin N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pdhgExtrapolate φ_curr φ_next i t x = 2 * φ_next i t x - φ_curr i t x := by rfl

/-- Increment form `\phi_h^{k+1} + (\phi_h^{k+1} - \phi_h^k) = \tilde\phi_h^{k+1}` of
extrapolation. -/
theorem pdhgExtrapolate_eq_add_sub (φ_curr φ_next : DualTuple d N) (i : Fin N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    φ_next i t x + (φ_next i t x - φ_curr i t x) = pdhgExtrapolate φ_curr φ_next i t x := by
  rw [pdhgExtrapolate_apply]; ring

end ExtrapolationStep

/-! ### 2. Terminal Density Proximal Step, Nonnegative Projection, and Negativity Counterexample -/

section TerminalStep

variable {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {deg : ℕ}

/-- Discrete terminal density proximal objective in the primal update step. -/
def pdhgTerminalObjective (T : ℝ) (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ) (σ_u : ℝ)
    (ϱ_curr : SpaceField d) (φ_tilde : DualTuple d N) (ϱ_h : SpaceField d) : ℝ :=
  discreteTerminalPairing T a b M deg ϱ_h φ_tilde +
    (1 / (2 * σ_u)) * discreteSpatialIntegral a b M deg (fun x ↦ (ϱ_h x - ϱ_curr x) ^ 2)

theorem pdhgTerminalObjective_def (σ_u : ℝ) (ϱ_curr : SpaceField d) (φ_tilde : DualTuple d N)
    (ϱ_h : SpaceField d) : pdhgTerminalObjective T a b M deg σ_u ϱ_curr φ_tilde ϱ_h =
      discreteTerminalPairing T a b M deg ϱ_h φ_tilde +
        (1 / (2 * σ_u)) * discreteSpatialIntegral a b M deg (fun x ↦ (ϱ_h x - ϱ_curr x) ^ 2) := by
  rfl

private lemma pdhgTerminalObjective_complete_sq {σ_u : ℝ} (hσ_u : σ_u ≠ 0)
    (ϱ_curr : SpaceField d) (φ_tilde : DualTuple d N) (ϱ_h : SpaceField d) :
    pdhgTerminalObjective T a b M deg σ_u ϱ_curr φ_tilde ϱ_h =
      (1 / (2 * σ_u)) * discreteSpatialIntegral a b M deg
        (fun x ↦ (ϱ_h x - (ϱ_curr x - σ_u * ∑ i : Fin N, φ_tilde i T x)) ^ 2) +
      (1 / (2 * σ_u)) * discreteSpatialIntegral a b M deg
        (fun x ↦ (ϱ_curr x) ^ 2 - (ϱ_curr x - σ_u * ∑ i : Fin N, φ_tilde i T x) ^ 2) := by
  rw [pdhgTerminalObjective_def, discreteTerminalPairing_def, discreteSpatialIntegral_def,
    discreteSpatialIntegral_def, discreteSpatialIntegral_def, discreteSpatialIntegral_def,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set S : ℝ := ∑ i : Fin N, φ_tilde i T (spaceQuadNode a b M deg j)
  field_simp; ring

/-- Equivalence between the unconstrained terminal variational equation on `spatialFESpaceM` and
the pointwise Gauss-Legendre nodal update formula. -/
theorem terminal_variational_iff_nodal (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) (σ_u : ℝ)
    (ϱ_curr ϱ_next : SpaceField d) (φ_tilde : DualTuple d N) :
    (∀ ν_h ∈ spatialFESpaceM a b M deg,
      discreteSpatialIntegral a b M deg (fun x ↦ (ϱ_next x - ϱ_curr x) * ν_h x) =
        -σ_u * discreteSpatialIntegral a b M deg (fun x ↦ (∑ i : Fin N, φ_tilde i T x) * ν_h x)) ↔
      ∀ j : SpaceQuadIdx M deg, ϱ_next (spaceQuadNode a b M deg j) =
        ϱ_curr (spaceQuadNode a b M deg j) -
          σ_u * ∑ i : Fin N, φ_tilde i T (spaceQuadNode a b M deg j) := by
  refine ⟨fun hvar j ↦ ?_, fun hnod ν_h _ ↦ ?_⟩
  · have hj := hvar (spatialGLBasis a b M deg j)
      (spatialGLBasis_mem_spatialFESpaceM (fun r ↦ (hab r).le) hM j)
    simp only [discreteSpatialIntegral_def, spatialGLBasis_spaceQuadNode hab hM, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
    have hlin : spaceQuadWeight a b M deg j *
        (ϱ_next (spaceQuadNode a b M deg j) - (ϱ_curr (spaceQuadNode a b M deg j) -
          σ_u * ∑ i : Fin N, φ_tilde i T (spaceQuadNode a b M deg j))) = 0 := by linarith
    linarith [(mul_eq_zero.mp hlin).resolve_left (spaceQuadWeight_pos hab hM j).ne']
  · simp only [discreteSpatialIntegral_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hnod j]; ring

/-- Unconstrained minimization of `pdhgTerminalObjective` on `spatialFESpaceM` is equivalent to the
pointwise Gauss-Legendre nodal update formula. -/
theorem isMinOn_pdhgTerminalObjective_iff_nodal (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    {σ_u : ℝ} (hσ_u : 0 < σ_u) (ϱ_curr : SpaceField d) (φ_tilde : DualTuple d N)
    (ϱ_next : SpaceField d) :
    IsMinOn (pdhgTerminalObjective T a b M deg σ_u ϱ_curr φ_tilde)
        (spatialFESpaceM a b M deg : Set (SpaceField d)) ϱ_next ↔
      ∀ j : SpaceQuadIdx M deg, ϱ_next (spaceQuadNode a b M deg j) =
        ϱ_curr (spaceQuadNode a b M deg j) -
          σ_u * ∑ i : Fin N, φ_tilde i T (spaceQuadNode a b M deg j) := by
  let c : SpaceQuadIdx M deg → ℝ := fun j ↦
    ϱ_curr (spaceQuadNode a b M deg j) - σ_u * ∑ i : Fin N, φ_tilde i T (spaceQuadNode a b M deg j)
  rw [isMinOn_iff]; refine ⟨fun hmin j ↦ ?_, fun hnod ϱ_h _ ↦ ?_⟩
  · let ϱ_star := (spatialFENodalEquiv deg hab hM).symm c
    have hle := hmin ϱ_star.1 ϱ_star.2
    rw [pdhgTerminalObjective_complete_sq hσ_u.ne' ϱ_curr φ_tilde ϱ_next,
      pdhgTerminalObjective_complete_sq hσ_u.ne' ϱ_curr φ_tilde ϱ_star.1] at hle
    have hstar0 : discreteSpatialIntegral a b M deg
        (fun x ↦ (ϱ_star.1 x - (ϱ_curr x - σ_u * ∑ i : Fin N, φ_tilde i T x)) ^ 2) = 0 := by
      rw [discreteSpatialIntegral_def]; refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hj' : ϱ_star.1 (spaceQuadNode a b M deg j') = c j' := by
        rw [← spatialFENodalEquiv_apply hab hM]; exact congrFun
          ((spatialFENodalEquiv deg hab hM).apply_symm_apply c) j'
      rw [hj']; dsimp only [c]; ring
    rw [hstar0, mul_zero, zero_add] at hle
    have hmul_le : (1 / (2 * σ_u)) * discreteSpatialIntegral a b M deg
        (fun x ↦ (ϱ_next x - (ϱ_curr x - σ_u * ∑ i : Fin N, φ_tilde i T x)) ^ 2) ≤ 0 := by
      linarith
    have hnn_sum : 0 ≤ discreteSpatialIntegral a b M deg
        (fun x ↦ (ϱ_next x - (ϱ_curr x - σ_u * ∑ i : Fin N, φ_tilde i T x)) ^ 2) := by
      rw [discreteSpatialIntegral_def]; exact Finset.sum_nonneg fun j' _ ↦
        mul_nonneg (spaceQuadWeight_pos hab hM j').le (sq_nonneg _)
    have hsum0 := le_antisymm
      (nonpos_of_mul_nonpos_right hmul_le (by positivity : 0 < 1 / (2 * σ_u))) hnn_sum
    rw [discreteSpatialIntegral_def] at hsum0
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (spaceQuadWeight_pos hab hM j').le (sq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left
      (spaceQuadWeight_pos hab hM j).ne')]
  · rw [pdhgTerminalObjective_complete_sq hσ_u.ne' ϱ_curr φ_tilde ϱ_next,
      pdhgTerminalObjective_complete_sq hσ_u.ne' ϱ_curr φ_tilde ϱ_h]
    have hnext0 : discreteSpatialIntegral a b M deg
        (fun x ↦ (ϱ_next x - (ϱ_curr x - σ_u * ∑ i : Fin N, φ_tilde i T x)) ^ 2) = 0 := by
      rw [discreteSpatialIntegral_def]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hnod j]; ring
    have hnn : 0 ≤ (1 / (2 * σ_u)) * discreteSpatialIntegral a b M deg
        (fun x ↦ (ϱ_h x - (ϱ_curr x - σ_u * ∑ i : Fin N, φ_tilde i T x)) ^ 2) :=
      mul_nonneg (by positivity) (discreteSpatialIntegral_def a b M deg _ ▸ Finset.sum_nonneg
        fun j _ ↦ mul_nonneg (spaceQuadWeight_pos hab hM j).le (sq_nonneg _))
    rw [hnext0, mul_zero, zero_add]; linarith

/-- Unconstrained minimization of `pdhgTerminalObjective` on `spatialFESpaceM` is equivalent to the
terminal `L^2` variational equation. -/
theorem isMinOn_pdhgTerminalObjective_iff_variational (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    {σ_u : ℝ} (hσ_u : 0 < σ_u) (ϱ_curr : SpaceField d) (φ_tilde : DualTuple d N)
    (ϱ_next : SpaceField d) :
    IsMinOn (pdhgTerminalObjective T a b M deg σ_u ϱ_curr φ_tilde)
        (spatialFESpaceM a b M deg : Set (SpaceField d)) ϱ_next ↔
      ∀ ν_h ∈ spatialFESpaceM a b M deg,
        discreteSpatialIntegral a b M deg (fun x ↦ (ϱ_next x - ϱ_curr x) * ν_h x) =
          -σ_u * discreteSpatialIntegral a b M deg
            (fun x ↦ (∑ i : Fin N, φ_tilde i T x) * ν_h x) :=
  (isMinOn_pdhgTerminalObjective_iff_nodal hab hM hσ_u ϱ_curr φ_tilde ϱ_next).trans
    (terminal_variational_iff_nodal hab hM σ_u ϱ_curr ϱ_next φ_tilde).symm

/-- Nonnegative cone in `spatialFESpaceM a b M deg` requiring nonnegative Gauss-Legendre nodal
values at all spatial quadrature points. -/
def nonnegSpatialFESpaceM (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ) : Set (SpaceField d) :=
  {ϱ_h ∈ spatialFESpaceM a b M deg | ∀ j : SpaceQuadIdx M deg, 0 ≤ ϱ_h (spaceQuadNode a b M deg j)}

theorem nonnegSpatialFESpaceM_def : nonnegSpatialFESpaceM a b M deg =
    {ϱ_h ∈ spatialFESpaceM a b M deg |
      ∀ j : SpaceQuadIdx M deg, 0 ≤ ϱ_h (spaceQuadNode a b M deg j)} := by rfl

@[simp, grind =] theorem mem_nonnegSpatialFESpaceM_iff {ϱ_h : SpaceField d} :
    ϱ_h ∈ nonnegSpatialFESpaceM a b M deg ↔ ϱ_h ∈ spatialFESpaceM a b M deg ∧
      ∀ j : SpaceQuadIdx M deg, 0 ≤ ϱ_h (spaceQuadNode a b M deg j) := by rfl

/-- Convexity of the nonnegative spatial finite element cone `nonnegSpatialFESpaceM`. -/
theorem convex_nonnegSpatialFESpaceM : Convex ℝ (nonnegSpatialFESpaceM a b M deg) :=
  fun _ h₁ _ h₂ _ _ hc₁ hc₂ _ ↦ ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ h₁.1)
    (Submodule.smul_mem _ _ h₂.1), fun j ↦ add_nonneg (mul_nonneg hc₁ (h₁.2 j))
    (mul_nonneg hc₂ (h₂.2 j))⟩

private lemma max_zero_proj_sq_sub (c y : ℝ) (hy : 0 ≤ y) :
    (y - max 0 c) ^ 2 ≤ (y - c) ^ 2 - (max 0 c - c) ^ 2 := by
  rcases le_total 0 c with hc | hc <;> [rw [max_eq_right hc]; rw [max_eq_left hc]] <;> nlinarith

private lemma max_zero_proj_vi (c y : ℝ) (hy : 0 ≤ y) :
    0 ≤ (max 0 c - c) * (y - max 0 c) := by
  rcases le_total 0 c with hc | hc <;> [rw [max_eq_right hc]; rw [max_eq_left hc]] <;> nlinarith

/-- Minimization of `pdhgTerminalObjective` over `nonnegSpatialFESpaceM` is equivalent to the
pointwise projected formula `max 0 (...)` at every spatial Gauss-Legendre node. -/
theorem isMinOn_pdhgTerminalObjective_nonneg_iff (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    {σ_u : ℝ} (hσ_u : 0 < σ_u) (ϱ_curr : SpaceField d) (φ_tilde : DualTuple d N)
    {ϱ_next : SpaceField d} (hϱ_next : ϱ_next ∈ nonnegSpatialFESpaceM a b M deg) :
    IsMinOn (pdhgTerminalObjective T a b M deg σ_u ϱ_curr φ_tilde)
        (nonnegSpatialFESpaceM a b M deg) ϱ_next ↔
      ∀ j : SpaceQuadIdx M deg, ϱ_next (spaceQuadNode a b M deg j) =
        max 0 (ϱ_curr (spaceQuadNode a b M deg j) -
          σ_u * ∑ i : Fin N, φ_tilde i T (spaceQuadNode a b M deg j)) := by
  let c : SpaceQuadIdx M deg → ℝ := fun j ↦
    ϱ_curr (spaceQuadNode a b M deg j) - σ_u * ∑ i : Fin N, φ_tilde i T (spaceQuadNode a b M deg j)
  let ϱ_proj := (spatialFENodalEquiv deg hab hM).symm (fun j ↦ max 0 (c j))
  have hproj_ev (j : SpaceQuadIdx M deg) : ϱ_proj.1 (spaceQuadNode a b M deg j) = max 0 (c j) := by
    rw [← spatialFENodalEquiv_apply hab hM]
    exact congrFun ((spatialFENodalEquiv deg hab hM).apply_symm_apply _) j
  have hproj_mem : ϱ_proj.1 ∈ nonnegSpatialFESpaceM a b M deg :=
    ⟨ϱ_proj.2, fun j ↦ by rw [hproj_ev j]; exact le_max_left 0 _⟩
  rw [isMinOn_iff]; refine ⟨fun hmin j ↦ ?_, fun hnod ϱ_h hϱ_h ↦ ?_⟩
  · have hle := hmin ϱ_proj.1 hproj_mem
    rw [pdhgTerminalObjective_complete_sq hσ_u.ne' ϱ_curr φ_tilde ϱ_next,
      pdhgTerminalObjective_complete_sq hσ_u.ne' ϱ_curr φ_tilde ϱ_proj.1] at hle
    have hmul_le : (1 / (2 * σ_u)) *
        (discreteSpatialIntegral a b M deg
          (fun x ↦ (ϱ_next x - (ϱ_curr x - σ_u * ∑ i, φ_tilde i T x)) ^ 2) -
         discreteSpatialIntegral a b M deg
          (fun x ↦ (ϱ_proj.1 x - (ϱ_curr x - σ_u * ∑ i, φ_tilde i T x)) ^ 2)) ≤ 0 := by linarith
    have hdiff_le : (∑ j' : SpaceQuadIdx M deg, spaceQuadWeight a b M deg j' *
        ((ϱ_next (spaceQuadNode a b M deg j') - c j') ^ 2 -
          (ϱ_proj.1 (spaceQuadNode a b M deg j') - c j') ^ 2)) ≤ 0 := by
      have hsub := nonpos_of_mul_nonpos_right hmul_le (by positivity : 0 < 1 / (2 * σ_u))
      simpa only [discreteSpatialIntegral_def, mul_sub, Finset.sum_sub_distrib, c] using hsub
    have hsq0 := le_antisymm (le_trans (Finset.sum_le_sum fun j' _ ↦ mul_le_mul_of_nonneg_left
      (by rw [hproj_ev j']; exact max_zero_proj_sq_sub (c j') _ ((mem_nonnegSpatialFESpaceM_iff.mp
        hϱ_next).2 j')) (spaceQuadWeight_pos hab hM j').le) hdiff_le) (Finset.sum_nonneg fun j' _ ↦
      mul_nonneg (spaceQuadWeight_pos hab hM j').le (sq_nonneg _))
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (spaceQuadWeight_pos hab hM j').le (sq_nonneg _)).mp hsq0 j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left
      (spaceQuadWeight_pos hab hM j).ne')]
  · rw [pdhgTerminalObjective_complete_sq hσ_u.ne' ϱ_curr φ_tilde ϱ_next,
      pdhgTerminalObjective_complete_sq hσ_u.ne' ϱ_curr φ_tilde ϱ_h]
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    simp only [discreteSpatialIntegral_def]
    refine Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ?_ (spaceQuadWeight_pos hab hM j).le
    rw [hnod j]
    have h := max_zero_proj_sq_sub (c j) (ϱ_h (spaceQuadNode a b M deg j))
      ((mem_nonnegSpatialFESpaceM_iff.mp hϱ_h).2 j)
    linarith [sq_nonneg (ϱ_h (spaceQuadNode a b M deg j) - max 0 (c j))]

/-- Variational inequality characterization of `pdhgTerminalObjective` minimization on
`nonnegSpatialFESpaceM`. -/
theorem isMinOn_pdhgTerminalObjective_nonneg_iff_vi (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    {σ_u : ℝ} (hσ_u : 0 < σ_u) (ϱ_curr : SpaceField d) (φ_tilde : DualTuple d N)
    {ϱ_next : SpaceField d} (hϱ_next : ϱ_next ∈ nonnegSpatialFESpaceM a b M deg) :
    IsMinOn (pdhgTerminalObjective T a b M deg σ_u ϱ_curr φ_tilde)
        (nonnegSpatialFESpaceM a b M deg) ϱ_next ↔
      ∀ ν_h ∈ nonnegSpatialFESpaceM a b M deg, 0 ≤ discreteSpatialIntegral a b M deg
        (fun x ↦ (ϱ_next x - ϱ_curr x + σ_u * ∑ i : Fin N, φ_tilde i T x) *
          (ν_h x - ϱ_next x)) := by
  rw [isMinOn_pdhgTerminalObjective_nonneg_iff hab hM hσ_u ϱ_curr φ_tilde hϱ_next]
  let c : SpaceQuadIdx M deg → ℝ := fun j ↦
    ϱ_curr (spaceQuadNode a b M deg j) - σ_u * ∑ i : Fin N, φ_tilde i T (spaceQuadNode a b M deg j)
  refine ⟨fun hnod ν_h hν ↦ ?_, fun hvi j ↦ ?_⟩
  · rw [discreteSpatialIntegral_def]; refine Finset.sum_nonneg fun j _ ↦
      mul_nonneg (spaceQuadWeight_pos hab hM j).le ?_
    have h := max_zero_proj_vi (c j) (ν_h (spaceQuadNode a b M deg j))
      ((mem_nonnegSpatialFESpaceM_iff.mp hν).2 j)
    rw [hnod j]; dsimp only [c] at h ⊢; linarith
  · let ϱ_proj := (spatialFENodalEquiv deg hab hM).symm (fun j' ↦ max 0 (c j'))
    have hproj_ev (j' : SpaceQuadIdx M deg) : ϱ_proj.1 (spaceQuadNode a b M deg j') =
        max 0 (c j') := by
      rw [← spatialFENodalEquiv_apply hab hM]
      exact congrFun ((spatialFENodalEquiv deg hab hM).apply_symm_apply _) j'
    have h0 := hvi ϱ_proj.1 ⟨ϱ_proj.2, fun j' ↦ by rw [hproj_ev j']; exact le_max_left 0 _⟩
    have hsum_neg : -(∑ j' : SpaceQuadIdx M deg, spaceQuadWeight a b M deg j' *
        (ϱ_next (spaceQuadNode a b M deg j') - max 0 (c j')) ^ 2) ≥
        discreteSpatialIntegral a b M deg (fun x ↦
          (ϱ_next x - ϱ_curr x + σ_u * ∑ i, φ_tilde i T x) * (ϱ_proj.1 x - ϱ_next x)) := by
      rw [discreteSpatialIntegral_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j' _ ↦ ?_
      rw [← mul_neg, hproj_ev j']
      refine mul_le_mul_of_nonneg_left ?_ (spaceQuadWeight_pos hab hM j').le
      have hp := max_zero_proj_vi (c j') (ϱ_next (spaceQuadNode a b M deg j'))
        ((mem_nonnegSpatialFESpaceM_iff.mp hϱ_next).2 j')
      dsimp only [c] at hp ⊢; nlinarith
    have hsq0 := le_antisymm (by linarith) (Finset.sum_nonneg fun j' _ ↦
      mul_nonneg (spaceQuadWeight_pos hab hM j').le (sq_nonneg _))
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (spaceQuadWeight_pos hab hM j').le (sq_nonneg _)).mp hsq0 j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left
      (spaceQuadWeight_pos hab hM j).ne')]

/-- **Real-carrier negativity counterexample on `unitCube3D` (`meshGrid16Cube3D`, `N_T = 8`,
`T = 1`, `deg = 3`, `N = 3`, `σ_u = 1`)**: exhibits an explicit nonnegative terminal iterate in
`spatialFESpaceM 0 1 meshGrid16Cube3D 3` and a dual tuple in
`spacetimeFESpaceV 1 0 1 8 meshGrid16Cube3D 4` for which the unconstrained update evaluates to
`-2 < 0` at every spatial Gauss-Legendre node while `0` uniquely minimizes `pdhgTerminalObjective`
over `nonnegSpatialFESpaceM`. -/
theorem errata_step3_terminal_negativity_counterexample :
    ∃ (ϱ_curr : SpaceField 3) (φ_tilde : DualTuple 3 3),
      ϱ_curr ∈ spatialFESpaceM 0 1 meshGrid16Cube3D 3 ∧
      (∀ x ∈ unitCube3D, 0 ≤ ϱ_curr x) ∧
      (∀ i : Fin 3, φ_tilde i ∈ spacetimeFESpaceV 1 0 1 8 meshGrid16Cube3D 4) ∧
      (∀ j : SpaceQuadIdx meshGrid16Cube3D 3,
        ϱ_curr (spaceQuadNode 0 1 meshGrid16Cube3D 3 j) -
          (1 : ℝ) * ∑ i : Fin 3, φ_tilde i 1 (spaceQuadNode 0 1 meshGrid16Cube3D 3 j) = -2) ∧
      IsMinOn (pdhgTerminalObjective 1 0 1 meshGrid16Cube3D 3 1 ϱ_curr φ_tilde)
        (nonnegSpatialFESpaceM 0 1 meshGrid16Cube3D 3) 0 ∧
      ∀ ϱ_alt ∈ nonnegSpatialFESpaceM 0 1 meshGrid16Cube3D 3,
        IsMinOn (pdhgTerminalObjective 1 0 1 meshGrid16Cube3D 3 1 ϱ_curr φ_tilde)
          (nonnegSpatialFESpaceM 0 1 meshGrid16Cube3D 3) ϱ_alt → ϱ_alt = 0 := by
  have hab : ∀ r : Fin 3, (0 : Fin 3 → ℝ) r < (1 : Fin 3 → ℝ) r := fun _ ↦ zero_lt_one
  have hM : ∀ r : Fin 3, 1 ≤ meshGrid16Cube3D r := fun r ↦ by simp [meshGrid16Cube3D_apply]
  let ϱ_curr : SpaceField 3 := Set.indicator (boxDomain 0 1) fun _ ↦ 1
  let φ_tilde : DualTuple 3 3 := fun _ _ _ ↦ 1
  have hϱ_mem : ϱ_curr ∈ spatialFESpaceM 0 1 meshGrid16Cube3D 3 := mem_spatialFESpaceM_iff.mpr
    ⟨fun _ hx ↦ Set.indicator_of_notMem hx _, fun n ↦ ⟨FiniteElement.monomialFun 0,
      FiniteElement.monomialFun_mem_coordPolySubmodule fun _ ↦ Nat.zero_le 3, fun x hx ↦ by
        have hxb : x ∈ boxDomain 0 1 := iUnion_partSpaceCell_eq_boxDomain (fun _ ↦ zero_le_one) hM ▸
          Set.mem_iUnion.mpr ⟨n, hx⟩
        dsimp only [ϱ_curr]; rw [Set.indicator_of_mem hxb, FiniteElement.monomialFun_def]; simp⟩⟩
  have hφ_mem : ∀ i : Fin 3, φ_tilde i ∈ spacetimeFESpaceV 1 0 1 8 meshGrid16Cube3D 4 := fun i ↦ by
    refine mem_spacetimeFESpaceV_of_mem_spacetimeCoordPolySubmodule 1 0 1 8 meshGrid16Cube3D ?_
    have heq : φ_tilde i = fun t x ↦ t ^ 0 * FiniteElement.monomialFun 0 x := by
      ext t x; simp [φ_tilde, FiniteElement.monomialFun_def]
    rw [heq]; exact monomial_mem_spacetimeCoordPolySubmodule (Nat.zero_le 4) fun _ ↦ Nat.zero_le 4
  have hnod (j : SpaceQuadIdx meshGrid16Cube3D 3) :
      ϱ_curr (spaceQuadNode 0 1 meshGrid16Cube3D 3 j) -
        (1 : ℝ) * ∑ i : Fin 3, φ_tilde i 1 (spaceQuadNode 0 1 meshGrid16Cube3D 3 j) = -2 := by
    dsimp only [ϱ_curr, φ_tilde]
    rw [Set.indicator_of_mem (spaceQuadNode_mem_boxDomain hab hM j)]; norm_num
  have h0_cone : (0 : SpaceField 3) ∈ nonnegSpatialFESpaceM 0 1 meshGrid16Cube3D 3 :=
    ⟨Submodule.zero_mem _, fun _ ↦ le_rfl⟩
  refine ⟨ϱ_curr, φ_tilde, hϱ_mem, ?_, hφ_mem, hnod, ?_, ?_⟩
  · intro x hx; rw [unitCube3D_def] at hx; dsimp only [ϱ_curr]; rw [Set.indicator_of_mem hx]
    exact zero_le_one
  · rw [isMinOn_pdhgTerminalObjective_nonneg_iff hab hM zero_lt_one ϱ_curr φ_tilde h0_cone]
    intro j; rw [hnod j, Pi.zero_apply, eq_comm, max_eq_left (by norm_num : (-2 : ℝ) ≤ 0)]
  · intro ϱ_alt hϱ_alt hmin_alt
    have halt_nod := (isMinOn_pdhgTerminalObjective_nonneg_iff hab hM zero_lt_one ϱ_curr φ_tilde
      hϱ_alt).mp hmin_alt
    exact congrArg Subtype.val <| (spatialFENodalEquiv 3 hab hM).injective
      (a₁ := ⟨ϱ_alt, (mem_nonnegSpatialFESpaceM_iff.mp hϱ_alt).1⟩) (a₂ := 0) <| by
        ext j; rw [map_zero, Pi.zero_apply, spatialFENodalEquiv_apply]; dsimp only
        rw [halt_nod j, hnod j, max_eq_left (by norm_num : (-2 : ℝ) ≤ 0)]

end TerminalStep

end Papers.arxiv_2404_01586
end
end
