module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Necmiye Ozay, "A Simulation
   Preorder for Koopman-like Lifted Control Systems", arXiv:2401.14909 (v1),
   https://arxiv.org/abs/2401.14909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14909.BlockDecomposition

/-!
# Theorem 5: Characterization of Affine Refinement Maps Between Affine Lifted Systems

Formalizes the proof and characterization of Theorem 5 in Section 4.2
of Antoine Aspeel and Necmiye Ozay, *A Simulation Preorder for Koopman-like Lifted Control Systems*
(`arXiv:2401.14909v1`), together with the statement-discrepancy analysis for unbounded disturbance
polyhedra $W_{\mathcal{Z}}$ documented in `README.md#formalization-notes`:

1. `affineRefinementMap_output_cond_iff`, `reducedAffineRefinementMap_psi_cond_iff`,
   `reducedAffineRefinementMap_dyn_cond_iff`, and
   `refinesWith_reducedAffineRefinementMap_of_conditions` establish the step-by-step equivalences
   and the sufficiency direction of Theorem 5 under Assumption 2 alone.
2. `exists_affineRefinementMap_iff_affineOrderConditions` proves the full equivalence of Theorem 5
   under Assumption 2 when `W_Z` is bounded (`Bornology.IsBounded W_Z`, matching the polytope
   setting of Appendix A), together with `affineComparison_bounded_nonempty_witness` witnessing
   joint satisfiability on nontrivial bounded `Set.Icc` polytopes across distinct dimensions.
3. `counterexample_thm_order_affine_unbounded_WZ` provides a compiling counterexample on
   `n_X = 1, n_Y = n_Z = 2, n_U = 1` with `X = U = Set.Icc (-1) 1` when `W_Z = ℝ^2` is an
   unbounded full-dimensional convex polyhedron.

## Main declarations

- `Papers.arxiv_2401_14909.affineRefinementMap_output_cond_iff`,
  `Papers.arxiv_2401_14909.reducedAffineRefinementMap_psi_cond_iff`,
  `Papers.arxiv_2401_14909.reducedAffineRefinementMap_dyn_cond_iff`,
  `Papers.arxiv_2401_14909.refinesWith_reducedAffineRefinementMap_of_conditions`,
  `Papers.arxiv_2401_14909.exists_affineRefinementMap_iff_affineOrderConditions`,
  `Papers.arxiv_2401_14909.affineComparison_bounded_nonempty_witness`
- `Papers.arxiv_2401_14909.counterexampleAZ`,
  `Papers.arxiv_2401_14909.counterexamplePsi`,
  `Papers.arxiv_2401_14909.counterexample_thm_order_affine_unbounded_WZ`

## Source correspondence

In `arxiv_v2.tex` (`arXiv:2401.14909v1`):
- `\label{thm:order:affine}`, and `\label{eq:affine:inclusion:proof}` (lines 378–415):
  `affineRefinementMap_output_cond_iff`, `reducedAffineRefinementMap_psi_cond_iff`,
  `reducedAffineRefinementMap_dyn_cond_iff`,
  `refinesWith_reducedAffineRefinementMap_of_conditions`,
  `exists_affineRefinementMap_iff_affineOrderConditions`,
  `affineComparison_bounded_nonempty_witness`,
  `counterexample_thm_order_affine_unbounded_WZ`.

## Formalization Notes

In `arXiv:2401.14909v1`, Section 4.2, Theorem 5 (`\label{thm:order:affine}`, lines 378–415):
Definition 5 (line 101) allows the disturbance set $W_{\mathcal{A}}$ of an affine lifted system to
be a "(possibly unbounded) polyhedron", and Assumption 2 (line 360) states only that
"The dynamics $f_{\mathcal{A}}$ is affine with full-dimensional $W_{\mathcal{A}}$" (whereas
Appendix A, lines 448–459, treats $W_{\mathcal{Z}}$ as a bounded polytope). In the proof of
Theorem 5 (line 414), deducing $(A_{\mathcal{Y}} R - R A_{\mathcal{Z}})^{:\bar{x}} = 0$
(`\eqref{eq:order:affine:dyn:x_bar}`) from `\eqref{eq:affine:inclusion:proof}` uses the boundedness
of the right-hand side $R W_{\mathcal{Z}} \oplus W_\rho$, which requires boundedness of
$W_{\mathcal{Z}}$ (or $R W_{\mathcal{Z}}$) in addition to boundedness of $W_\rho$. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14909

open Set Function Matrix BigOperators
open scoped Pointwise

/-! ### Proof of Theorem 5 -/

section Theorem5

variable {nX nU nYBar nZBar : ℕ}
variable {X : Set (Fin nX → ℝ)} {U : Set (Fin nU → ℝ)}

/-- First step in the proof of Theorem 5 (lines 392–398): for a nonempty set `W_ρ`, the affine
refinement map `ρ(z) = R z ⊕ W_ρ` satisfies output condition (4c) (`g_Y(ρ(z)) ⊆ {g_Z(z)}`)
if and only if `R^{x:} = [I  0]` and `W_ρ = {0_{n_X}} × W_ρ^{\bar{x}}` for some nonempty set
`W_ρ^{\bar{x}} ⊆ ℝ^{n_Y - n_X}` (namely `sndBlock '' W_ρ`). -/
theorem affineRefinementMap_output_cond_iff
    {lsysY : LiftedSystem X U (nX + nYBar)} {lsysZ : LiftedSystem X U (nX + nZBar)}
    (hgY : ∀ y, lsysY.g y = projMatrix nX nYBar *ᵥ y)
    (hgZ : ∀ z, lsysZ.g z = projMatrix nX nZBar *ᵥ z)
    (R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ)
    {W_ρ : Set (Fin (nX + nYBar) → ℝ)} (hW_ρ : W_ρ.Nonempty) :
    (∀ z : Fin (nX + nZBar) → ℝ,
      lsysY.g '' affineRefinementMap R W_ρ z ⊆ {lsysZ.g z}) ↔
      blockRowX R = projMatrix nX nZBar ∧
        W_ρ = blockProd ({0} : Set (Fin nX → ℝ)) (sndBlock '' W_ρ) := by
  constructor
  · intro hout
    have hpoint : ∀ (z : Fin (nX + nZBar) → ℝ), ∀ w ∈ W_ρ,
        blockRowX R *ᵥ z + fstBlock w = fstBlock z := by
      intro z w hw
      have hmem : lsysY.g (R *ᵥ z + w) ∈ ({lsysZ.g z} : Set (Fin nX → ℝ)) :=
        hout z ⟨R *ᵥ z + w, Set.mem_add.mpr ⟨R *ᵥ z, mem_singleton _, w, hw, rfl⟩, rfl⟩
      rw [mem_singleton_iff, hgY, hgZ, projMatrix_mulVec, projMatrix_mulVec,
        fstBlock_add, fstBlock_mulVec] at hmem
      exact hmem
    rcases hW_ρ with ⟨w₀, hw₀⟩
    have hw₀_fst : fstBlock w₀ = 0 := by
      have h0 := hpoint 0 w₀ hw₀
      simpa using h0
    have hR : blockRowX R = projMatrix nX nZBar := by
      ext i k
      have hk := congr_fun (hpoint (Pi.single k 1) w₀ hw₀) i
      rw [hw₀_fst, add_zero, ← projMatrix_mulVec] at hk
      simpa [mulVec, dotProduct, Pi.single_apply] using hk
    have hw_fst : ∀ w ∈ W_ρ, fstBlock w = 0 := by
      intro w hw
      have h0 := hpoint 0 w hw
      simpa using h0
    refine ⟨hR, ?_⟩
    ext w
    constructor
    · intro hw
      exact ⟨mem_singleton_iff.mpr (hw_fst w hw), ⟨w, hw, rfl⟩⟩
    · rintro ⟨hw1, ⟨w', hw', hsnd⟩⟩
      rw [mem_singleton_iff] at hw1
      have hweq : w = w' := by
        rw [← joinBlock_fstBlock_sndBlock w, ← joinBlock_fstBlock_sndBlock w',
          hw1, hw_fst w' hw', hsnd]
      rwa [hweq]
  · rintro ⟨hR, hW_eq⟩ z _ ⟨y, hy, rfl⟩
    rw [hW_eq] at hy
    rcases Set.mem_add.mp hy with ⟨v, hv, w, ⟨hw1, _hw2⟩, rfl⟩
    rw [mem_singleton_iff] at hv hw1
    subst hv
    rw [mem_singleton_iff, hgY, hgZ, projMatrix_mulVec, projMatrix_mulVec,
      fstBlock_add, fstBlock_mulVec, hR, projMatrix_mulVec, hw1, add_zero]

/-- Second step in the proof of Theorem 5 (line 399): when `R^{x:} = [I  0]` and
`W_ρ = {0_{n_X}} × W_ρ^{\bar{x}}`, lifting condition (4a) holds if and only if
condition (10b) holds. -/
theorem reducedAffineRefinementMap_psi_cond_iff
    {lsysY : LiftedSystem X U (nX + nYBar)} {lsysZ : LiftedSystem X U (nX + nZBar)}
    {ψYBar : (Fin nX → ℝ) → (Fin nYBar → ℝ)}
    {ψZBar : (Fin nX → ℝ) → (Fin nZBar → ℝ)}
    (hψY : ∀ x, lsysY.ψ x = joinBlock x (ψYBar x))
    (hψZ : ∀ x, lsysZ.ψ x = joinBlock x (ψZBar x))
    {R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ}
    (hR : blockRowX R = projMatrix nX nZBar)
    (W_ρ_bar : Set (Fin nYBar → ℝ)) :
    (∀ x ∈ X, lsysY.ψ x ∈
      affineRefinementMap R (blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar) (lsysZ.ψ x)) ↔
      ∀ x ∈ X, ψYBar x - blockRowBar R *ᵥ lsysZ.ψ x ∈ W_ρ_bar := by
  rw [← reducedAffineRefinementMap_eq_affineRefinementMap hR W_ρ_bar]
  constructor
  · intro h x hx
    have hmem := h x hx
    rw [reducedAffineRefinementMap_apply, mem_blockProd_iff] at hmem
    rcases hmem with ⟨_hfst, hsnd⟩
    rw [hψY x, sndBlock_joinBlock] at hsnd
    rcases Set.mem_add.mp hsnd with ⟨v, hv, wBar, hwBar, hsum⟩
    rw [mem_singleton_iff] at hv
    subst hv
    have hwBar_eq : wBar = ψYBar x - blockRowBar R *ᵥ lsysZ.ψ x := by
      rw [← hsum]
      abel
    rwa [← hwBar_eq]
  · intro h x hx
    rw [reducedAffineRefinementMap_apply, mem_blockProd_iff]
    rw [hψY x, hψZ x]
    refine ⟨by simp, ?_⟩
    rw [sndBlock_joinBlock, ← hψZ x]
    exact Set.mem_add.mpr
      ⟨blockRowBar R *ᵥ lsysZ.ψ x, mem_singleton _,
        ψYBar x - blockRowBar R *ᵥ lsysZ.ψ x, h x hx, by abel⟩

/-- Fourth step in the proof of Theorem 5 (lines 403–413): under Assumption 2 and
`W_ρ = {0_{n_X}} × W_ρ^{\bar{x}}`, dynamics condition (4b) holds if and
only if inclusion (11) holds. -/
theorem reducedAffineRefinementMap_dyn_cond_iff
    {lsysY : LiftedSystem X U (nX + nYBar)} {lsysZ : LiftedSystem X U (nX + nZBar)}
    {ψYBar : (Fin nX → ℝ) → (Fin nYBar → ℝ)}
    {ψZBar : (Fin nX → ℝ) → (Fin nZBar → ℝ)}
    {A_Y : Matrix (Fin (nX + nYBar)) (Fin (nX + nYBar)) ℝ}
    {B_Y : Matrix (Fin (nX + nYBar)) (Fin nU) ℝ}
    {W_Y : Set (Fin (nX + nYBar) → ℝ)}
    {A_Z : Matrix (Fin (nX + nZBar)) (Fin (nX + nZBar)) ℝ}
    {B_Z : Matrix (Fin (nX + nZBar)) (Fin nU) ℝ}
    {W_Z : Set (Fin (nX + nZBar) → ℝ)}
    (hY : AffineSystemAssumption lsysY ψYBar A_Y B_Y W_Y)
    (hZ : AffineSystemAssumption lsysZ ψZBar A_Z B_Z W_Z)
    (R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ)
    (W_ρ_bar : Set (Fin nYBar → ℝ)) :
    (∀ z ∈ lsysZ.domain, ∀ u ∈ U,
      setValuedImage2 lsysY.f
        (affineRefinementMap R (blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar) z) u ⊆
        setValuedImage
          (affineRefinementMap R (blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar))
          (lsysZ.f z u)) ↔
      ((A_Y * R - R * A_Z) *ᵥ ·) '' lsysZ.domain +
        ((B_Y - R * B_Z) *ᵥ ·) '' U +
        (blockColBar A_Y *ᵥ ·) '' W_ρ_bar +
        W_Y ⊆
        (R *ᵥ ·) '' W_Z + blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar := by
  constructor
  · intro hdyn v hv
    rcases Set.mem_add.mp hv with ⟨v₁, hv₁, wY, hwY, rfl⟩
    rcases Set.mem_add.mp hv₁ with ⟨v₂, hv₂, vρ, ⟨wρBar, hwρBar, rfl⟩, rfl⟩
    rcases Set.mem_add.mp hv₂ with ⟨_, ⟨z, hz, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    let wρ : Fin (nX + nYBar) → ℝ := joinBlock 0 wρBar
    have hwρ_mem : wρ ∈ blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar := by
      simp [wρ, hwρBar]
    have hy_mem : R *ᵥ z + wρ ∈
        affineRefinementMap R (blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar) z :=
      Set.mem_add.mpr ⟨R *ᵥ z, mem_singleton _, wρ, hwρ_mem, rfl⟩
    have hyPlus_mem : A_Y *ᵥ (R *ᵥ z + wρ) + B_Y *ᵥ u + wY ∈
        lsysY.f (R *ᵥ z + wρ) u := by
      rw [hY.f_eq]
      exact Set.mem_add.mpr ⟨_, mem_singleton _, wY, hwY, rfl⟩
    have hstep := hdyn z hz u hu
      (mem_setValuedImage2_iff.mpr ⟨R *ᵥ z + wρ, hy_mem, hyPlus_mem⟩)
    rcases mem_setValuedImage_iff.mp hstep with ⟨zPlus, hzPlus, hyzPlus⟩
    rw [hZ.f_eq] at hzPlus
    rcases Set.mem_add.mp hzPlus with ⟨_, hzPlus1, wZ, hwZ, rfl⟩
    rw [mem_singleton_iff] at hzPlus1
    subst hzPlus1
    rcases Set.mem_add.mp hyzPlus with ⟨_, hyzPlus1, wρ', hwρ', heq⟩
    rw [mem_singleton_iff] at hyzPlus1
    subst hyzPlus1
    refine Set.mem_add.mpr ⟨R *ᵥ wZ, ⟨wZ, hwZ, rfl⟩, wρ', hwρ', ?_⟩
    have hA_wρ : A_Y *ᵥ wρ = blockColBar A_Y *ᵥ wρBar :=
      mulVec_joinBlock_zero_left A_Y wρBar
    calc
      R *ᵥ wZ + wρ'
        = (R *ᵥ (A_Z *ᵥ z + B_Z *ᵥ u + wZ) + wρ') -
            ((R * A_Z) *ᵥ z + (R * B_Z) *ᵥ u) := by
          simp only [mulVec_add, mulVec_mulVec]
          abel
      _ = (A_Y *ᵥ (R *ᵥ z + wρ) + B_Y *ᵥ u + wY) -
            ((R * A_Z) *ᵥ z + (R * B_Z) *ᵥ u) := by
          rw [heq]
      _ = (A_Y * R - R * A_Z) *ᵥ z + (B_Y - R * B_Z) *ᵥ u +
            blockColBar A_Y *ᵥ wρBar + wY := by
          simp only [mulVec_add, sub_mulVec, mulVec_mulVec, hA_wρ]
          abel
  · intro hinc z hz u hu yPlus hyPlus
    rcases mem_setValuedImage2_iff.mp hyPlus with ⟨y, hy, hyPlus'⟩
    rcases Set.mem_add.mp hy with ⟨_, hy1, wρ, hwρ, rfl⟩
    rw [mem_singleton_iff] at hy1
    subst hy1
    rw [hY.f_eq] at hyPlus'
    rcases Set.mem_add.mp hyPlus' with ⟨_, hyPlus1, wY, hwY, rfl⟩
    rw [mem_singleton_iff] at hyPlus1
    subst hyPlus1
    rcases hwρ with ⟨hwρ1, hwρ2⟩
    rw [mem_singleton_iff] at hwρ1
    have hwρ_eq : wρ = joinBlock 0 (sndBlock wρ) := by
      rw [← hwρ1, joinBlock_fstBlock_sndBlock]
    have hA_wρ : A_Y *ᵥ wρ = blockColBar A_Y *ᵥ sndBlock wρ := by
      conv_lhs => rw [hwρ_eq]
      exact mulVec_joinBlock_zero_left A_Y (sndBlock wρ)
    have hmem_lhs :
        (A_Y * R - R * A_Z) *ᵥ z + (B_Y - R * B_Z) *ᵥ u +
          blockColBar A_Y *ᵥ sndBlock wρ + wY ∈
        ((A_Y * R - R * A_Z) *ᵥ ·) '' lsysZ.domain +
          ((B_Y - R * B_Z) *ᵥ ·) '' U +
          (blockColBar A_Y *ᵥ ·) '' W_ρ_bar +
          W_Y :=
      Set.mem_add.mpr
        ⟨_, Set.mem_add.mpr
          ⟨_, Set.mem_add.mpr
            ⟨_, ⟨z, hz, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩,
            _, ⟨sndBlock wρ, hwρ2, rfl⟩, rfl⟩,
          wY, hwY, rfl⟩
    rcases Set.mem_add.mp (hinc hmem_lhs) with ⟨_, ⟨wZ, hwZ, rfl⟩, wρ', hwρ', hsum⟩
    rw [mem_setValuedImage_iff]
    refine ⟨A_Z *ᵥ z + B_Z *ᵥ u + wZ, ?_, ?_⟩
    · rw [hZ.f_eq]
      exact Set.mem_add.mpr ⟨_, mem_singleton _, wZ, hwZ, rfl⟩
    · refine Set.mem_add.mpr ⟨_, mem_singleton _, wρ', hwρ', ?_⟩
      calc
        R *ᵥ (A_Z *ᵥ z + B_Z *ᵥ u + wZ) + wρ'
          = (R * A_Z) *ᵥ z + (R * B_Z) *ᵥ u + (R *ᵥ wZ + wρ') := by
            simp only [mulVec_add, mulVec_mulVec]
            abel
        _ = (R * A_Z) *ᵥ z + (R * B_Z) *ᵥ u +
              ((A_Y * R - R * A_Z) *ᵥ z + (B_Y - R * B_Z) *ᵥ u +
                blockColBar A_Y *ᵥ sndBlock wρ + wY) := by
            rw [hsum]
        _ = A_Y *ᵥ (R *ᵥ z + wρ) + B_Y *ᵥ u + wY := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec, hA_wρ]
            abel

/-- Sufficiency direction of Theorem 5 (`\label{thm:order:affine}`, lines 378–390): under
Assumption 2, if a matrix `R` and a nonempty set `W_ρ^{\bar{x}}` satisfy conditions (10a)–(10d)
(`AffineOrderConditions`), then `ρ(z) = {z_{1:n_X}} × (R^{\bar{x}:} z ⊕ W_ρ^{\bar{x}})` is a
refinement map satisfying `LifSys_Y ≼_ρ LifSys_Z`. -/
theorem refinesWith_reducedAffineRefinementMap_of_conditions
    {lsysY : LiftedSystem X U (nX + nYBar)} {lsysZ : LiftedSystem X U (nX + nZBar)}
    {ψYBar : (Fin nX → ℝ) → (Fin nYBar → ℝ)}
    {ψZBar : (Fin nX → ℝ) → (Fin nZBar → ℝ)}
    {A_Y : Matrix (Fin (nX + nYBar)) (Fin (nX + nYBar)) ℝ}
    {B_Y : Matrix (Fin (nX + nYBar)) (Fin nU) ℝ}
    {W_Y : Set (Fin (nX + nYBar) → ℝ)}
    {A_Z : Matrix (Fin (nX + nZBar)) (Fin (nX + nZBar)) ℝ}
    {B_Z : Matrix (Fin (nX + nZBar)) (Fin nU) ℝ}
    {W_Z : Set (Fin (nX + nZBar) → ℝ)}
    (hassump : AffineComparisonAssumption lsysY lsysZ ψYBar ψZBar A_Y B_Y W_Y A_Z B_Z W_Z)
    {R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ}
    {W_ρ_bar : Set (Fin nYBar → ℝ)}
    (hcond : AffineOrderConditions X U ψYBar lsysZ.ψ A_Y B_Y W_Y A_Z B_Z W_Z R W_ρ_bar) :
    lsysY.RefinesWith lsysZ (reducedAffineRefinementMap R W_ρ_bar) := by
  rw [reducedAffineRefinementMap_eq_affineRefinementMap hcond.rowX_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (reducedAffineRefinementMap_psi_cond_iff
      hassump.sysY.ψ_eq hassump.sysZ.ψ_eq hcond.rowX_eq W_ρ_bar).mpr hcond.psi_mem
  · rw [reducedAffineRefinementMap_dyn_cond_iff hassump.sysY hassump.sysZ R W_ρ_bar,
      hassump.sysZ.domain_eq, image_mulVec_blockProd, hcond.dyn_x_bar_eq_zero]
    have hsub :
        (blockColX (A_Y * R - R * A_Z) *ᵥ ·) '' X +
          ((0 : Matrix (Fin (nX + nYBar)) (Fin nZBar) ℝ) *ᵥ ·) '' univ ⊆
          (blockColX (A_Y * R - R * A_Z) *ᵥ ·) '' X := by
      intro v hv
      rcases Set.mem_add.mp hv with ⟨v₁, hv₁, _, ⟨zBar, _hzBar, rfl⟩, rfl⟩
      simpa using hv₁
    exact Subset.trans
      (add_subset_add_right
        (add_subset_add_right
          (add_subset_add_right hsub)))
      hcond.dyn_x_subset
  · rintro z _ ⟨y, hy, rfl⟩
    rcases Set.mem_add.mp hy with ⟨v, hv, w, ⟨hw1, _hw2⟩, rfl⟩
    rw [mem_singleton_iff] at hv hw1
    subst hv
    rw [mem_singleton_iff, hassump.sysY.g_eq, hassump.sysZ.g_eq,
      projMatrix_mulVec, projMatrix_mulVec, fstBlock_add, fstBlock_mulVec,
      hcond.rowX_eq, projMatrix_mulVec, hw1, add_zero]
  · apply LiftedSystem.block_cond_of_nonempty
    intro y u _hu
    rcases hassump.sysY.nonempty_W with ⟨w₀, hw₀⟩
    rw [hassump.sysY.f_eq]
    exact ⟨A_Y *ᵥ y + B_Y *ᵥ u + w₀,
      Set.mem_add.mpr ⟨_, mem_singleton _, w₀, hw₀, rfl⟩⟩

/-- Helper lemma for the necessity of (10d) in Theorem 5: if a translate `c₀ + range(M *ᵥ ·)` of
the image of `ℝ^{nZBar}` under a matrix `M` is contained in a metrically bounded set `S`, then
`M = 0`. -/
private theorem matrix_eq_zero_of_translate_range_subset_isBounded
    {mDim nDim : ℕ} {M : Matrix (Fin mDim) (Fin nDim) ℝ}
    {c₀ : Fin mDim → ℝ} {S : Set (Fin mDim → ℝ)}
    (hbdd : Bornology.IsBounded S)
    (hsub : ∀ xBar : Fin nDim → ℝ, c₀ + M *ᵥ xBar ∈ S) :
    M = 0 := by
  rcases hbdd.subset_closedBall c₀ with ⟨r, hr⟩
  ext i j
  by_contra hij
  have hij' : M i j ≠ 0 := hij
  let t : ℝ := (|r| + 1) / |M i j|
  have habs_pos : 0 < |M i j| := abs_pos.mpr hij'
  have hmem : c₀ + M *ᵥ (t • Pi.single j (1 : ℝ)) ∈ Metric.closedBall c₀ r :=
    hr (hsub (t • Pi.single j (1 : ℝ)))
  rw [Metric.mem_closedBall, dist_self_add_left] at hmem
  have hcoord : |M i j| * |t| ≤ ‖M *ᵥ (t • Pi.single j (1 : ℝ))‖ := by
    have hle := norm_le_pi_norm (M *ᵥ (t • Pi.single j (1 : ℝ))) i
    have hval : (M *ᵥ (t • Pi.single j (1 : ℝ))) i = M i j * t := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [hval, Real.norm_eq_abs, abs_mul] at hle
    exact hle
  have ht_pos : 0 < t := div_pos (by positivity) habs_pos
  have hprod : |M i j| * |t| = |r| + 1 := by
    rw [abs_of_pos ht_pos]
    exact mul_div_cancel₀ (|r| + 1) (ne_of_gt habs_pos)
  have hr_le : r ≤ |r| := le_abs_self r
  linarith

/-- Theorem 5 (`\label{thm:order:affine}`, lines 378–415): given two affine lifted systems
`LifSys_Y` and `LifSys_Z` satisfying Assumption 2 with bounded disturbance set `W_Z` (as in the
polytope setting of Appendix A), there exists an affine refinement map `ρ` such that
`LifSys_Y ≼_ρ LifSys_Z` if and only if there exist a matrix `R ∈ ℝ^{n_Y × n_Z}` and a nonempty
bounded polytope `W_ρ^{\bar{x}} ⊆ ℝ^{n_Y - n_X}` satisfying conditions (10a)–(10d)
(`AffineOrderConditions`). -/
theorem exists_affineRefinementMap_iff_affineOrderConditions
    {lsysY : LiftedSystem X U (nX + nYBar)} {lsysZ : LiftedSystem X U (nX + nZBar)}
    {ψYBar : (Fin nX → ℝ) → (Fin nYBar → ℝ)}
    {ψZBar : (Fin nX → ℝ) → (Fin nZBar → ℝ)}
    {A_Y : Matrix (Fin (nX + nYBar)) (Fin (nX + nYBar)) ℝ}
    {B_Y : Matrix (Fin (nX + nYBar)) (Fin nU) ℝ}
    {W_Y : Set (Fin (nX + nYBar) → ℝ)}
    {A_Z : Matrix (Fin (nX + nZBar)) (Fin (nX + nZBar)) ℝ}
    {B_Z : Matrix (Fin (nX + nZBar)) (Fin nU) ℝ}
    {W_Z : Set (Fin (nX + nZBar) → ℝ)}
    (hassump : AffineComparisonAssumption lsysY lsysZ ψYBar ψZBar A_Y B_Y W_Y A_Z B_Z W_Z)
    (hbdd_WZ : Bornology.IsBounded W_Z) :
    (∃ ρ : (Fin (nX + nZBar) → ℝ) → Set (Fin (nX + nYBar) → ℝ),
      IsAffineRefinementMap ρ ∧ lsysY.RefinesWith lsysZ ρ) ↔
      ∃ (R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ)
        (W_ρ_bar : Set (Fin nYBar → ℝ)),
        Convex.IsPolytope W_ρ_bar ∧ W_ρ_bar.Nonempty ∧ Bornology.IsBounded W_ρ_bar ∧
          AffineOrderConditions X U ψYBar lsysZ.ψ A_Y B_Y W_Y A_Z B_Z W_Z R W_ρ_bar := by
  constructor
  · rintro ⟨ρ, ⟨R, W_ρ, hpoly_Wρ, hne_Wρ, hbdd_Wρ, rfl⟩, href⟩
    have hout := (affineRefinementMap_output_cond_iff
      hassump.sysY.g_eq hassump.sysZ.g_eq R hne_Wρ).mp href.output_cond
    rcases hout with ⟨hR, hWρ_eq⟩
    let W_ρ_bar : Set (Fin nYBar → ℝ) := sndBlock '' W_ρ
    have hpoly_bar : Convex.IsPolytope W_ρ_bar :=
      hpoly_Wρ.image_linearMap (sndBlockLinearMap nX nYBar)
    have hne_bar : W_ρ_bar.Nonempty := hne_Wρ.image sndBlock
    have hbdd_bar : Bornology.IsBounded W_ρ_bar :=
      isBounded_image_sndBlock hbdd_Wρ
    have hpsi_cond := href.psi_cond
    rw [hWρ_eq] at hpsi_cond
    have hpsi_mem : ∀ x ∈ X, ψYBar x - blockRowBar R *ᵥ lsysZ.ψ x ∈ W_ρ_bar :=
      (reducedAffineRefinementMap_psi_cond_iff
        hassump.sysY.ψ_eq hassump.sysZ.ψ_eq hR W_ρ_bar).mp hpsi_cond
    have hdyn_cond := href.dyn_cond
    rw [hWρ_eq] at hdyn_cond
    have hinc := (reducedAffineRefinementMap_dyn_cond_iff
      hassump.sysY hassump.sysZ R W_ρ_bar).mp hdyn_cond
    rw [hassump.sysZ.domain_eq, image_mulVec_blockProd] at hinc
    rcases hassump.fullDim_X.nonempty with ⟨x₀, hx₀⟩
    rcases hassump.fullDim_U.nonempty with ⟨u₀, hu₀⟩
    have ⟨wρ₀, hwρ₀⟩ := hne_bar
    rcases hassump.sysY.nonempty_W with ⟨wY₀, hwY₀⟩
    have hbdd_rhs : Bornology.IsBounded
        ((R *ᵥ ·) '' W_Z + blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar) :=
      (isBounded_image_mulVec R hbdd_WZ).add (isBounded_blockProd_singleton_zero hbdd_bar)
    have hbar_zero : blockColBar (A_Y * R - R * A_Z) = 0 := by
      let c₀ : Fin (nX + nYBar) → ℝ :=
        blockColX (A_Y * R - R * A_Z) *ᵥ x₀ + (B_Y - R * B_Z) *ᵥ u₀ +
          blockColBar A_Y *ᵥ wρ₀ + wY₀
      refine matrix_eq_zero_of_translate_range_subset_isBounded (c₀ := c₀) hbdd_rhs ?_
      intro xBar
      have hmem_lhs :
          c₀ + blockColBar (A_Y * R - R * A_Z) *ᵥ xBar ∈
            (blockColX (A_Y * R - R * A_Z) *ᵥ ·) '' X +
              (blockColBar (A_Y * R - R * A_Z) *ᵥ ·) '' univ +
              ((B_Y - R * B_Z) *ᵥ ·) '' U +
              (blockColBar A_Y *ᵥ ·) '' W_ρ_bar +
              W_Y := by
        have hrearr :
            c₀ + blockColBar (A_Y * R - R * A_Z) *ᵥ xBar =
              (blockColX (A_Y * R - R * A_Z) *ᵥ x₀ +
                blockColBar (A_Y * R - R * A_Z) *ᵥ xBar) +
                (B_Y - R * B_Z) *ᵥ u₀ +
                blockColBar A_Y *ᵥ wρ₀ + wY₀ := by
          dsimp [c₀]
          abel
        rw [hrearr]
        exact Set.mem_add.mpr
          ⟨_, Set.mem_add.mpr
            ⟨_, Set.mem_add.mpr
              ⟨_, Set.mem_add.mpr
                ⟨_, ⟨x₀, hx₀, rfl⟩, _, ⟨xBar, mem_univ xBar, rfl⟩, rfl⟩,
                _, ⟨u₀, hu₀, rfl⟩, rfl⟩,
              _, ⟨wρ₀, hwρ₀, rfl⟩, rfl⟩,
            wY₀, hwY₀, rfl⟩
      exact hinc hmem_lhs
    have hdyn_x :
        (blockColX (A_Y * R - R * A_Z) *ᵥ ·) '' X +
          ((B_Y - R * B_Z) *ᵥ ·) '' U +
          (blockColBar A_Y *ᵥ ·) '' W_ρ_bar +
          W_Y ⊆
          (R *ᵥ ·) '' W_Z + blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar := by
      have hsub :
          (blockColX (A_Y * R - R * A_Z) *ᵥ ·) '' X ⊆
            (blockColX (A_Y * R - R * A_Z) *ᵥ ·) '' X +
              (blockColBar (A_Y * R - R * A_Z) *ᵥ ·) '' univ := by
        intro v hv
        refine Set.mem_add.mpr ⟨v, hv, 0, ⟨0, mem_univ 0, by simp⟩, add_zero v⟩
      exact Subset.trans
        (add_subset_add_right
          (add_subset_add_right
            (add_subset_add_right hsub)))
        hinc
    exact ⟨R, W_ρ_bar, hpoly_bar, hne_bar, hbdd_bar,
      ⟨hR, hpsi_mem, hdyn_x, hbar_zero⟩⟩
  · rintro ⟨R, W_ρ_bar, hpoly_bar, hne_bar, hbdd_bar, hcond⟩
    let W_ρ := blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar
    refine ⟨affineRefinementMap R W_ρ, ?_, ?_⟩
    · refine ⟨R, W_ρ, isPolytope_blockProd_singleton_zero hpoly_bar, ?_,
        isBounded_blockProd_singleton_zero hbdd_bar, rfl⟩
      rcases hne_bar with ⟨wBar, hwBar⟩
      exact ⟨joinBlock 0 wBar, by simp [W_ρ, hwBar]⟩
    · rw [← reducedAffineRefinementMap_eq_affineRefinementMap hcond.rowX_eq W_ρ_bar]
      exact refinesWith_reducedAffineRefinementMap_of_conditions hassump hcond

end Theorem5

/-! ### Counterexample to Necessity of (10d) When `W_Z` Is an Unbounded Polyhedron -/

section UnboundedCounterexample

/-- Counterexample matrix `A_Z = [[0, 1], [0, 0]] ∈ ℝ^{2 × 2}` on `Fin (1 + 1)`. -/
def counterexampleAZ : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Counterexample lifting map `ψ(x) = [x; 0] ∈ ℝ^{1 + 1}`. -/
def counterexamplePsi (x : Fin 1 → ℝ) : Fin (1 + 1) → ℝ :=
  joinBlock x 0

theorem projMatrix_mulVec_counterexamplePsi (x : Fin 1 → ℝ) :
    projMatrix 1 1 *ᵥ counterexamplePsi x = x := by
  rw [counterexamplePsi, projMatrix_mulVec, fstBlock_joinBlock]

/-- Counterexample demonstrating that when `W_Z = univ` is an unbounded full-dimensional convex
polyhedron in `ℝ^2` (permitted by Definition 5, line 101, and Assumption 2, lines 349–363), there
exist two affine lifted systems `LifSys_Y` and `LifSys_Z` on `n_X = 1, n_Y = n_Z = 2, n_U = 1`
with canonical box state/input polytopes `X = U = Set.Icc (-1) 1` satisfying all hypotheses of
Definition 5 and Assumption 2 such that:
1. `LifSys_Y ≼_ρ LifSys_Z` holds for an affine refinement map `ρ`, yet
2. No matrix `R ∈ ℝ^{2 × 2}` satisfies both `\eqref{eq:order:affine:simple}` (`R^{x:} = [I  0]`)
   and `\eqref{eq:order:affine:dyn:x_bar}` (`(A_Y R - R A_Z)^{:\bar{x}} = 0`). -/
theorem counterexample_thm_order_affine_unbounded_WZ :
    let box1 : Set (Fin 1 → ℝ) := Set.Icc (-1 : Fin 1 → ℝ) 1
    let lsysY := LiftedSystem.ofAffine box1 box1 counterexamplePsi 0 0
      (projMatrix 1 1) univ projMatrix_mulVec_counterexamplePsi
    let lsysZ := LiftedSystem.ofAffine box1 box1 counterexamplePsi counterexampleAZ 0
      (projMatrix 1 1) univ projMatrix_mulVec_counterexamplePsi
    AffineComparisonAssumption lsysY lsysZ (fun _ ↦ 0) (fun _ ↦ 0) 0 0 univ
        counterexampleAZ 0 univ ∧
      (∃ ρ, IsAffineRefinementMap ρ ∧ lsysY.RefinesWith lsysZ ρ) ∧
      ¬ ∃ (R : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) (W_ρ_bar : Set (Fin 1 → ℝ)),
        AffineOrderConditions box1 box1 (fun _ ↦ 0) lsysZ.ψ 0 0 univ
          counterexampleAZ 0 univ R W_ρ_bar := by
  intro box1 lsysY lsysZ
  have hpoly_box : Convex.IsPolytope box1 := isPolytope_Icc (fun _ ↦ by norm_num)
  have hfull_box : Convex.IsFullDimensional box1 := isFullDimensional_Icc (fun _ ↦ by norm_num)
  have hbdd_box : Bornology.IsBounded box1 :=
    (isCompact_Icc : IsCompact (Set.Icc (-1 : Fin 1 → ℝ) 1)).isBounded
  have hzero_box : (0 : Fin 1 → ℝ) ∈ box1 :=
    Set.mem_Icc.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hpoly_ψ : IsPolynomialVecMap counterexamplePsi := by
    intro k
    fin_cases k
    · exact isPolynomialFn_proj 0
    · exact isPolynomialFn_const 0
  have hfull_univ : Convex.IsFullDimensional (univ : Set (Fin (1 + 1) → ℝ)) := by
    rw [Convex.isFullDimensional_iff, AffineSubspace.span_univ]
  have h0_mem : joinBlock (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) ∈
      blockProd ({0} : Set (Fin 1 → ℝ)) box1 :=
    joinBlock_mem_blockProd_iff.mpr ⟨mem_singleton 0, hzero_box⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hpoly_box, hfull_box, hpoly_box, hfull_box,
      ⟨fun _ ↦ rfl, fun _ ↦ rfl, hpoly_ψ, fun _ _ ↦ rfl,
        TauCeti.isConvexPolyhedron_univ, hfull_univ⟩,
      ⟨fun _ ↦ rfl, fun _ ↦ rfl, hpoly_ψ, fun _ _ ↦ rfl,
        TauCeti.isConvexPolyhedron_univ, hfull_univ⟩⟩
  · refine ⟨affineRefinementMap 1 (blockProd ({0} : Set (Fin 1 → ℝ)) box1), ?_, ?_⟩
    · refine ⟨1, blockProd ({0} : Set (Fin 1 → ℝ)) box1,
        isPolytope_blockProd_singleton_zero hpoly_box,
        ⟨joinBlock 0 0, h0_mem⟩,
        isBounded_blockProd_singleton_zero hbdd_box, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x _hx
        exact Set.mem_add.mpr
          ⟨counterexamplePsi x, by simp [lsysZ], joinBlock 0 0, h0_mem, by simp [lsysY]⟩
      · intro z _hz u _hu yPlus _hyPlus
        rw [mem_setValuedImage_iff]
        refine ⟨yPlus, ?_, ?_⟩
        · exact Set.mem_add.mpr ⟨_, mem_singleton _,
            yPlus - (counterexampleAZ *ᵥ z + 0 *ᵥ u), mem_univ _, by abel⟩
        · exact Set.mem_add.mpr ⟨yPlus, by simp, joinBlock 0 0, h0_mem, by simp⟩
      · rintro z _ ⟨y, hy, rfl⟩
        rcases Set.mem_add.mp hy with ⟨v, hv, w, ⟨hw1, _hw2⟩, rfl⟩
        rw [mem_singleton_iff] at hv hw1
        subst hv
        rw [mem_singleton_iff, LiftedSystem.ofAffine_g, LiftedSystem.ofAffine_g,
          one_mulVec, projMatrix_mulVec, projMatrix_mulVec, fstBlock_add, hw1, add_zero]
      · apply LiftedSystem.block_cond_of_nonempty
        intro y u _hu
        exact ⟨0, Set.mem_add.mpr ⟨_, mem_singleton _, -(0 *ᵥ y + 0 *ᵥ u), mem_univ _, by abel⟩⟩
  · rintro ⟨R, _W_ρ_bar, hcond⟩
    have hR00 : R 0 0 = 1 := by
      have h := congr_fun (congr_fun hcond.rowX_eq 0) (Fin.castAdd 1 0)
      rw [blockRowX_apply, projMatrix_apply_castAdd] at h
      simpa using h
    have hR01 : R 0 1 = 0 := by
      have h := congr_fun (congr_fun hcond.rowX_eq 0) (Fin.natAdd 1 0)
      rw [blockRowX_apply, projMatrix_apply_natAdd] at h
      exact h
    have hbar00 : blockColBar ((0 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) * R -
        R * counterexampleAZ) 0 0 = 0 := by
      rw [hcond.dyn_x_bar_eq_zero]
      rfl
    have hcalc : blockColBar ((0 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) * R -
        R * counterexampleAZ) 0 0 = -1 := by
      rw [zero_mul, zero_sub]
      change -(R * counterexampleAZ) 0 1 = -1
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hAZ01 : counterexampleAZ 0 1 = 1 := rfl
      have hAZ11 : counterexampleAZ 1 1 = 0 := rfl
      rw [hAZ01, hAZ11, hR00, hR01]
      ring
    linarith

end UnboundedCounterexample

/-! ### Joint Bounded-Polytope Non-Vacuity Witness Across Distinct Dimensions -/

section BoundedComparisonWitness

private def witnessPsiYBar (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (x 0) ^ 2

private def witnessPsiZBar (x : Fin 1 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then (x 0) ^ 2 else (x 0) ^ 3

private noncomputable def witnessAY : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 / 4 else 0

private def witnessBY : Matrix (Fin (1 + 1)) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private noncomputable def witnessAZ : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 / 4 else if i = 1 ∧ j = 1 then -(1 / 8) else 0

private noncomputable def witnessR : Matrix (Fin (1 + 1)) (Fin (1 + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 1 then 1 else 0

private theorem witness_proj_Y (x : Fin 1 → ℝ) :
    projMatrix 1 1 *ᵥ joinBlock x (witnessPsiYBar x) = x := by
  rw [projMatrix_mulVec, fstBlock_joinBlock]

private theorem witness_proj_Z (x : Fin 1 → ℝ) :
    projMatrix 1 2 *ᵥ joinBlock x (witnessPsiZBar x) = x := by
  rw [projMatrix_mulVec, fstBlock_joinBlock]

/-- Nontrivial bounded-polytope joint witness for Theorem 5 across
distinct lifted dimensions (`n_X = 1`, `n_Y = 1 + 1 = 2`, `n_Z = 1 + 2 = 3`, `n_U = 1`), where
`X, U, W_Y, W_Z, W_ρ_bar` are all bounded full-dimensional `Set.Icc` polytopes, `ψ_Y` and `ψ_Z`
are nonlinear polynomial liftings, `(A_Y R - R A_Z)^{:x} ≠ 0`, `B_Y - R B_Z ≠ 0`,
`A_Y^{:\bar{x}} ≠ 0`, and `AffineComparisonAssumption`, `AffineOrderConditions`,
`IsAffineRefinementMap`, and `lsysY.RefinesWith lsysZ ρ` all hold simultaneously. -/
theorem affineComparison_bounded_nonempty_witness :
    ∃ (X : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (ψYBar : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (ψZBar : (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (A_Y : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) (B_Y : Matrix (Fin (1 + 1)) (Fin 1) ℝ)
      (W_Y : Set (Fin (1 + 1) → ℝ))
      (A_Z : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) (B_Z : Matrix (Fin (1 + 2)) (Fin 1) ℝ)
      (W_Z : Set (Fin (1 + 2) → ℝ))
      (lsysY : LiftedSystem X U (1 + 1)) (lsysZ : LiftedSystem X U (1 + 2))
      (R : Matrix (Fin (1 + 1)) (Fin (1 + 2)) ℝ) (W_ρ_bar : Set (Fin 1 → ℝ)),
      AffineComparisonAssumption lsysY lsysZ ψYBar ψZBar A_Y B_Y W_Y A_Z B_Z W_Z ∧
        Bornology.IsBounded W_Y ∧
        Bornology.IsBounded W_Z ∧
        AffineOrderConditions X U ψYBar lsysZ.ψ A_Y B_Y W_Y A_Z B_Z W_Z R W_ρ_bar ∧
        blockColX (A_Y * R - R * A_Z) ≠ 0 ∧
        B_Y - R * B_Z ≠ 0 ∧
        blockColBar A_Y ≠ 0 ∧
        IsAffineRefinementMap
          (affineRefinementMap R (blockProd ({0} : Set (Fin 1 → ℝ)) W_ρ_bar)) ∧
        lsysY.RefinesWith lsysZ (reducedAffineRefinementMap R W_ρ_bar) := by
  let X : Set (Fin 1 → ℝ) := Set.Icc (-1 : Fin 1 → ℝ) 1
  let U : Set (Fin 1 → ℝ) := Set.Icc (-1 : Fin 1 → ℝ) 1
  let W_Y : Set (Fin (1 + 1) → ℝ) := Set.Icc (-1 : Fin (1 + 1) → ℝ) 1
  let W_Z : Set (Fin (1 + 2) → ℝ) := Set.Icc (-5 : Fin (1 + 2) → ℝ) 5
  let W_ρ_bar : Set (Fin 1 → ℝ) := Set.Icc (-1 : Fin 1 → ℝ) 1
  let B_Z : Matrix (Fin (1 + 2)) (Fin 1) ℝ := 0
  let lsysY : LiftedSystem X U (1 + 1) :=
    LiftedSystem.ofAffine X U (fun x ↦ joinBlock x (witnessPsiYBar x))
      witnessAY witnessBY (projMatrix 1 1) W_Y witness_proj_Y
  let lsysZ : LiftedSystem X U (1 + 2) :=
    LiftedSystem.ofAffine X U (fun x ↦ joinBlock x (witnessPsiZBar x))
      witnessAZ B_Z (projMatrix 1 2) W_Z witness_proj_Z
  have hpoly_X : Convex.IsPolytope X := isPolytope_Icc (fun _ ↦ by norm_num)
  have hfull_X : Convex.IsFullDimensional X := isFullDimensional_Icc (fun _ ↦ by norm_num)
  have hpoly_U : Convex.IsPolytope U := isPolytope_Icc (fun _ ↦ by norm_num)
  have hfull_U : Convex.IsFullDimensional U := isFullDimensional_Icc (fun _ ↦ by norm_num)
  have hpoly_WρBar : Convex.IsPolytope W_ρ_bar := isPolytope_Icc (fun _ ↦ by norm_num)
  have hbdd_WρBar : Bornology.IsBounded W_ρ_bar :=
    (isCompact_Icc : IsCompact (Set.Icc (-1 : Fin 1 → ℝ) 1)).isBounded
  have hbdd_WY : Bornology.IsBounded W_Y :=
    (isCompact_Icc : IsCompact (Set.Icc (-1 : Fin (1 + 1) → ℝ) 1)).isBounded
  have hbdd_WZ : Bornology.IsBounded W_Z :=
    (isCompact_Icc : IsCompact (Set.Icc (-5 : Fin (1 + 2) → ℝ) 5)).isBounded
  have hpoly_ψY : IsPolynomialVecMap lsysY.ψ := by
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      have hfun : (fun v : Fin 1 → ℝ ↦ lsysY.ψ v (Fin.castAdd 1 0)) = fun v ↦ v 0 :=
        funext fun v ↦ joinBlock_apply_castAdd v (witnessPsiYBar v) 0
      rw [hfun]
      exact isPolynomialFn_proj 0
    · have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      have hfun : (fun v : Fin 1 → ℝ ↦ lsysY.ψ v (Fin.natAdd 1 0)) = fun v ↦ (v 0) ^ 2 :=
        funext fun v ↦ joinBlock_apply_natAdd v (witnessPsiYBar v) 0
      rw [hfun]
      exact (isPolynomialFn_proj 0).pow 2
  have hpoly_ψZ : IsPolynomialVecMap lsysZ.ψ := by
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      have hfun : (fun v : Fin 1 → ℝ ↦ lsysZ.ψ v (Fin.castAdd 2 0)) = fun v ↦ v 0 :=
        funext fun v ↦ joinBlock_apply_castAdd v (witnessPsiZBar v) 0
      rw [hfun]
      exact isPolynomialFn_proj 0
    · rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · have hfun : (fun v : Fin 1 → ℝ ↦ lsysZ.ψ v (Fin.natAdd 1 0)) =
            fun v ↦ (v 0) ^ 2 :=
          funext fun v ↦
            (joinBlock_apply_natAdd v (witnessPsiZBar v) 0).trans (by simp [witnessPsiZBar])
        rw [hfun]
        exact (isPolynomialFn_proj 0).pow 2
      · have hfun : (fun v : Fin 1 → ℝ ↦ lsysZ.ψ v (Fin.natAdd 1 1)) =
            fun v ↦ (v 0) ^ 3 :=
          funext fun v ↦
            (joinBlock_apply_natAdd v (witnessPsiZBar v) 1).trans (by simp [witnessPsiZBar])
        rw [hfun]
        exact (isPolynomialFn_proj 0).pow 3
  have hassump : AffineComparisonAssumption lsysY lsysZ witnessPsiYBar witnessPsiZBar
      witnessAY witnessBY W_Y witnessAZ B_Z W_Z :=
    ⟨hpoly_X, hfull_X, hpoly_U, hfull_U,
      ⟨fun _ ↦ rfl, fun _ ↦ rfl, hpoly_ψY, fun _ _ ↦ rfl,
        isConvexPolyhedron_Icc (-1) 1, isFullDimensional_Icc (fun _ ↦ by norm_num)⟩,
      ⟨fun _ ↦ rfl, fun _ ↦ rfl, hpoly_ψZ, fun _ _ ↦ rfl,
        isConvexPolyhedron_Icc (-5) 5, isFullDimensional_Icc (fun _ ↦ by norm_num)⟩⟩
  have hrowX : blockRowX witnessR = projMatrix 1 2 := by
    ext i j
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    rw [blockRowX_apply]
    fin_cases j
    · change witnessR (Fin.castAdd 1 0) (Fin.castAdd 2 0) =
        projMatrix 1 2 0 (Fin.castAdd 2 0)
      rw [projMatrix_apply_castAdd]
      simp [witnessR]
    · change witnessR (Fin.castAdd 1 0) (Fin.natAdd 1 0) =
        projMatrix 1 2 0 (Fin.natAdd 1 0)
      rw [projMatrix_apply_natAdd]
      simp [witnessR]
    · change witnessR (Fin.castAdd 1 0) (Fin.natAdd 1 1) =
        projMatrix 1 2 0 (Fin.natAdd 1 1)
      rw [projMatrix_apply_natAdd]
      simp [witnessR]
  have hdiff_mat :
      ∀ i : Fin (1 + 1), ∀ j : Fin (1 + 2),
        (witnessAY * witnessR - witnessR * witnessAZ) i j =
          if i = 0 ∧ j = 0 then (9 / 8 : ℝ) else 0 := by
    intro i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [witnessAY, witnessAZ, witnessR] <;> norm_num
  have hdyn_bar : blockColBar (witnessAY * witnessR - witnessR * witnessAZ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiff_mat]
  have hcolX_ne : blockColX (witnessAY * witnessR - witnessR * witnessAZ) ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp only [blockColX_apply, hdiff_mat, Matrix.zero_apply] at h00
    norm_num at h00
  have hB_ne : witnessBY - witnessR * B_Z ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp only [B_Z, Matrix.mul_zero, sub_zero, witnessBY, Matrix.of_apply,
      Matrix.zero_apply] at h00
    norm_num at h00
  have hAbar_ne : blockColBar witnessAY ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp only [blockColBar_apply, witnessAY, Matrix.of_apply, Matrix.zero_apply] at h00
    norm_num at h00
  have hpsi_mem : ∀ x ∈ X, witnessPsiYBar x - blockRowBar witnessR *ᵥ lsysZ.ψ x ∈ W_ρ_bar := by
    intro x hx
    rcases Set.mem_Icc.mp hx with ⟨hxlo, hxhi⟩
    have hxlo0 : -1 ≤ x 0 := hxlo 0
    have hxhi0 : x 0 ≤ 1 := hxhi 0
    have hval : (witnessPsiYBar x - blockRowBar witnessR *ᵥ lsysZ.ψ x) 0 = -(1 / 2 : ℝ) * x 0 := by
      have hψZ0 : lsysZ.ψ x (Fin.castAdd 2 0) = x 0 :=
        joinBlock_apply_castAdd x (witnessPsiZBar x) 0
      have hψZ1 : lsysZ.ψ x (Fin.natAdd 1 0) = (x 0) ^ 2 :=
        (joinBlock_apply_natAdd x (witnessPsiZBar x) 0).trans (by simp [witnessPsiZBar])
      rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_one,
        Fin.sum_univ_two]
      simp only [witnessPsiYBar, blockRowBar_apply, hψZ0, hψZ1]
      have hR0 : witnessR (Fin.natAdd 1 0) (Fin.castAdd 2 0) = (1 / 2 : ℝ) := by
        simp [witnessR]
      have hR1 : witnessR (Fin.natAdd 1 0) (Fin.natAdd 1 0) = 1 := by
        simp [witnessR]
      have hR2 : witnessR (Fin.natAdd 1 0) (Fin.natAdd 1 1) = 0 := by
        simp [witnessR]
      rw [hR0, hR1, hR2]
      ring
    refine Set.mem_Icc.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      change -1 ≤ (witnessPsiYBar x - blockRowBar witnessR *ᵥ lsysZ.ψ x) 0
      rw [hval]
      linarith
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      change (witnessPsiYBar x - blockRowBar witnessR *ᵥ lsysZ.ψ x) 0 ≤ 1
      rw [hval]
      linarith
  have h0_WρBar : (0 : Fin 1 → ℝ) ∈ W_ρ_bar :=
    Set.mem_Icc.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hdyn_x :
      (blockColX (witnessAY * witnessR - witnessR * witnessAZ) *ᵥ ·) '' X +
        ((witnessBY - witnessR * B_Z) *ᵥ ·) '' U +
        (blockColBar witnessAY *ᵥ ·) '' W_ρ_bar +
        W_Y ⊆
        (witnessR *ᵥ ·) '' W_Z + blockProd ({0} : Set (Fin 1 → ℝ)) W_ρ_bar := by
    intro v hv
    rcases Set.mem_add.mp hv with ⟨v₁, hv₁, wY, hwY, rfl⟩
    rcases Set.mem_add.mp hv₁ with ⟨v₂, hv₂, _, ⟨wρ, hwρ, rfl⟩, rfl⟩
    rcases Set.mem_add.mp hv₂ with ⟨_, ⟨x, hx, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    rcases Set.mem_Icc.mp hx with ⟨hxlo, hxhi⟩
    rcases Set.mem_Icc.mp hu with ⟨hulo, huhi⟩
    rcases Set.mem_Icc.mp hwρ with ⟨hwρlo, hwρhi⟩
    rcases Set.mem_Icc.mp hwY with ⟨hwYlo, hwYhi⟩
    have hx0lo : -1 ≤ x 0 := hxlo 0
    have hx0hi : x 0 ≤ 1 := hxhi 0
    have hu0lo : -1 ≤ u 0 := hulo 0
    have hu0hi : u 0 ≤ 1 := huhi 0
    have hwρ0lo : -1 ≤ wρ 0 := hwρlo 0
    have hwρ0hi : wρ 0 ≤ 1 := hwρhi 0
    have hwY0lo : -1 ≤ wY 0 := hwYlo 0
    have hwY0hi : wY 0 ≤ 1 := hwYhi 0
    have hwY1lo : -1 ≤ wY 1 := hwYlo 1
    have hwY1hi : wY 1 ≤ 1 := hwYhi 1
    let lhs :=
      blockColX (witnessAY * witnessR - witnessR * witnessAZ) *ᵥ x +
        (witnessBY - witnessR * B_Z) *ᵥ u +
        blockColBar witnessAY *ᵥ wρ + wY
    have hcol00 : blockColX (witnessAY * witnessR - witnessR * witnessAZ) 0 0 = (9 / 8 : ℝ) := by
      rw [blockColX_apply]
      simpa using hdiff_mat 0 (Fin.castAdd 2 0)
    have hcol10 : blockColX (witnessAY * witnessR - witnessR * witnessAZ) 1 0 = 0 := by
      rw [blockColX_apply]
      simpa using hdiff_mat 1 (Fin.castAdd 2 0)
    have ht1_0 : (blockColX (witnessAY * witnessR - witnessR * witnessAZ) *ᵥ x) 0 =
        (9 / 8 : ℝ) * x 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hcol00]
    have ht1_1 : (blockColX (witnessAY * witnessR - witnessR * witnessAZ) *ᵥ x) 1 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hcol10, zero_mul]
    have ht2_0 : ((witnessBY - witnessR * B_Z) *ᵥ u) 0 = u 0 := by
      simp [B_Z, witnessBY, Matrix.mulVec, dotProduct]
    have ht2_1 : ((witnessBY - witnessR * B_Z) *ᵥ u) 1 = 0 := by
      simp [B_Z, witnessBY, Matrix.mulVec, dotProduct]
    have ht3_0 : (blockColBar witnessAY *ᵥ wρ) 0 = (1 / 4 : ℝ) * wρ 0 := by
      simp [blockColBar_apply, witnessAY, Matrix.mulVec, dotProduct]
    have ht3_1 : (blockColBar witnessAY *ᵥ wρ) 1 = 0 := by
      simp [blockColBar_apply, witnessAY, Matrix.mulVec, dotProduct]
    have hlhs0 : lhs 0 = (9 / 8 : ℝ) * x 0 + u 0 + (1 / 4 : ℝ) * wρ 0 + wY 0 := by
      simp only [lhs, Pi.add_apply, ht1_0, ht2_0, ht3_0]
    have hlhs1 : lhs 1 = wY 1 := by
      simp only [lhs, Pi.add_apply, ht1_1, ht2_1, ht3_1, zero_add]
    have hlhs0_lo : -4 ≤ lhs 0 := by rw [hlhs0]; linarith
    have hlhs0_hi : lhs 0 ≤ 4 := by rw [hlhs0]; linarith
    have hlhs1_lo : -1 ≤ lhs 1 := by rw [hlhs1]; exact hwY1lo
    have hlhs1_hi : lhs 1 ≤ 1 := by rw [hlhs1]; exact hwY1hi
    let wZ : Fin (1 + 2) → ℝ :=
      fun j ↦ if j = 0 then lhs 0 else if j = 1 then lhs 1 - (1 / 2 : ℝ) * lhs 0 else 0
    have hwZ_mem : wZ ∈ W_Z := by
      refine Set.mem_Icc.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · change -5 ≤ wZ j
        fin_cases j <;> dsimp [wZ] <;> linarith
      · change wZ j ≤ 5
        fin_cases j <;> dsimp [wZ] <;> linarith
    have hRwZ : witnessR *ᵥ wZ = lhs := by
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, witnessR, wZ]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, witnessR, wZ]
    have h0_prod : (0 : Fin (1 + 1) → ℝ) ∈ blockProd ({0} : Set (Fin 1 → ℝ)) W_ρ_bar :=
      ⟨mem_singleton 0, h0_WρBar⟩
    exact Set.mem_add.mpr ⟨witnessR *ᵥ wZ, ⟨wZ, hwZ_mem, rfl⟩, 0, h0_prod, by rw [hRwZ, add_zero]⟩
  have hcond : AffineOrderConditions X U witnessPsiYBar lsysZ.ψ witnessAY witnessBY W_Y
      witnessAZ B_Z W_Z witnessR W_ρ_bar :=
    ⟨hrowX, hpsi_mem, hdyn_x, hdyn_bar⟩
  have href_map : IsAffineRefinementMap
      (affineRefinementMap witnessR (blockProd ({0} : Set (Fin 1 → ℝ)) W_ρ_bar)) :=
    ⟨witnessR, blockProd ({0} : Set (Fin 1 → ℝ)) W_ρ_bar,
      isPolytope_blockProd_singleton_zero hpoly_WρBar,
      ⟨0, ⟨mem_singleton 0, h0_WρBar⟩⟩,
      isBounded_blockProd_singleton_zero hbdd_WρBar, rfl⟩
  exact ⟨X, U, witnessPsiYBar, witnessPsiZBar, witnessAY, witnessBY, W_Y, witnessAZ, B_Z, W_Z,
    lsysY, lsysZ, witnessR, W_ρ_bar, hassump, hbdd_WY, hbdd_WZ, hcond, hcolX_ne, hB_ne,
    hAbar_ne, href_map, refinesWith_reducedAffineRefinementMap_of_conditions hassump hcond⟩

end BoundedComparisonWitness

end Papers.arxiv_2401_14909
