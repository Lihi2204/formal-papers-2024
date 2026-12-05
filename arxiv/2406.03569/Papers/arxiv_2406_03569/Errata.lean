module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oisín M. Morrison, Federico Pichi, Jan S.
   Hesthaven, "GFN: A graph feedforward network for resolution-invariant reduced operator
   learning in multifidelity applications", arXiv:2406.03569, https://arxiv.org/abs/2406.03569.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03569.Decomposition
public import Papers.arxiv_2406_03569.ErrorBounds

/-!
# Source Statement Discrepancies (Counterexamples) and Intended-Domain Non-Vacuity

This module provides compiling Euclidean counterexamples on `ℝ` (satisfying every standing
assumption of `arXiv:2406.03569`, including duplicate-free meshes and strictly unique nearest
neighbours) for the four statement discrepancies recorded in `README.md#formalization-notes`,
together with a concrete multi-layer intended-domain joint non-vacuity witness for the main
error-bound and transform theorems.

## Main declarations

- `Papers.arxiv_2406_03569.erratum_mapper_bound_missing_hidden_prod`: refutes the Section 5.1.3
  display inequality omitting `∏_{p=1}^P ‖W^{(p)}‖_∞` for `P = 1` (repaired by
  `gfn_mapper_error_bound`, matching Appendix A.7).
- `Papers.arxiv_2406_03569.erratum_autoencoder_bound_missing_hidden_prod`: refutes the
  Section 5.1.4 display inequality omitting `∏_{p=1}^Q ‖W^{(p)}‖_∞` for `Q = 1` (repaired by
  `gfn_autoencoder_error_bound`, matching Appendix A.8).
- `Papers.arxiv_2406_03569.erratum_auxMesh_not_agglomerative`: constructs tie-free 1D meshes
  `M_o = {0}`, `M_n = {1, 7/5}` for which the auxiliary mesh `M = {0, 7/5}` of Section 4.2.3 /
  Appendix A.5 fails the agglomerative condition (`¬ IsAgglomerative M M_n`).
- `Papers.arxiv_2406_03569.erratum_auxMesh_gfn_comp_ne`: shows on the same tie-free meshes that
  composing two general GFN transforms `GFN^{M → M_n} ∘ GFN^{M_o → M}` differs from
  `GFN^{M_o → M_n}` (`3/4 ≠ 1/2`), whereas the algebraic two-step `Agglomerate ∘ Expand` formula
  holds (`gfnEncWeight_eq_agglomerative_comp_expansive`).
- `Papers.arxiv_2406_03569.erratum_algorithm2_literal_overwrite`: constructs tie-free
  agglomerative 1D meshes `M_o = {0, 3/2}`, `M_n = {1}` on which the literal overwrite step in
  Algorithm 2 (`alg:gfn_agglomerate`, line 430) disagrees with `eq:gfn_agg` (`2 ≠ 3`).
- `Papers.arxiv_2406_03569.multilayer_euclidean_joint_nonvacuity`: concrete multi-layer
  (`P = 1, Q = 2`) Euclidean witness jointly inhabiting all hypotheses of `Transforms`,
  `Decomposition`, and `ErrorBounds`.

## Source correspondence

From `main.tex` (`arXiv:2406.03569`):

- Section 5.1.3 (line 536) vs. Appendix A.7 (line 1186):
  `erratum_mapper_bound_missing_hidden_prod`.
- Section 5.1.4 (line 548) vs. Appendix A.8 (line 1238):
  `erratum_autoencoder_bound_missing_hidden_prod`.
- Section 4.2.3 (lines 443–447) & Appendix A.5 (line 1078):
  `erratum_auxMesh_not_agglomerative`, `erratum_auxMesh_gfn_comp_ne`.
- Algorithm 2 (`\label{alg:gfn_agglomerate}`, line 430) vs. `\label{eq:gfn_agg}` (line 413):
  `erratum_algorithm2_literal_overwrite`.

## Formalization Notes

Documents and formally disproves the four source statement discrepancies summarized in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_03569

open NeuralNetwork
open scoped NNReal

/-! ### Helper Mesh Constructors on `ℝ` -/

section Helpers

private def mesh1 (x : ℝ) : Mesh ℝ 1 where
  pos := fun _ ↦ x
  injective := fun i j _ ↦ Subsingleton.elim i j

private def mesh2 (x y : ℝ) (hxy : x ≠ y) : Mesh ℝ 2 where
  pos := ![x, y]
  injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

private lemma matLinftyNorm_oneByOne (c : ℝ) :
    matLinftyNorm (Matrix.of fun (_ _ : Fin 1) ↦ c) = |c| := by
  rw [matLinftyNorm_eq_sup]
  simp [Real.norm_eq_abs]

end Helpers

/-! ### Erratum 1: Omitted Hidden Weight-Norm Product in Section 5.1.3 (Mapper Bound) -/

section Erratum1

/-- Counterexample refuting the Section 5.1.3 display inequality (line 536) when `P ≥ 1`:
for a 1-hidden-layer encoder (`P = 1`) with `W^e = [1]`, `W^{(1)} = [2]`, identity activation
(`C = 1`), `α = 0`, and `δ = 1`, the actual mapper error on `M_n` is `2`, exceeding
`α + δ C^{P+1} ‖W^e‖_∞ = 1`. The repaired bound including `∏_{p=1}^P ‖W^{(p)}‖_∞`
(Appendix A.7, line 1186) is proved in `gfn_mapper_error_bound`. -/
theorem erratum_mapper_bound_missing_hidden_prod :
    ∃ (M_o M_n : Mesh ℝ 1) (ae : GFNAutoencoder 1 1 1 1) (σ : ℝ → ℝ) (C : ℝ≥0)
      (mapper : Unit → Fin 1 → ℝ) (u_o u_n : Fin 1 → ℝ) (δ α : ℝ),
      HasUniqueNN M_o M_n ∧
      ae.encDepth = 1 ∧
      LipschitzWith C σ ∧
      (∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ) ∧
      (∀ i, |mapper () i - gfnEncode M_o M_o ae σ u_o i| ≤ α) ∧
      α + δ * (C : ℝ) ^ (ae.encDepth + 1) * matLinftyNorm ae.encFirst.weight <
        |mapper () 0 - gfnEncode M_o M_n ae σ u_n 0| := by
  let M_o : Mesh ℝ 1 := mesh1 0
  let M_n : Mesh ℝ 1 := mesh1 1
  let enc0 : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  let hid1 : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ 2, fun _ ↦ 0⟩
  let dec0 : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  let ae : GFNAutoencoder 1 1 1 1 := ⟨enc0, HiddenStack.cons hid1 HiddenStack.nil,
    HiddenStack.nil, dec0⟩
  let mapper : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
  let u_o : Fin 1 → ℝ := fun _ ↦ 0
  let u_n : Fin 1 → ℝ := fun _ ↦ 1
  have hdepth : ae.encDepth = 1 := by simp [ae, GFNAutoencoder.encDepth_def]
  refine ⟨M_o, M_n, ae, id, 1, mapper, u_o, u_n, 1, 0, ?_, hdepth, LipschitzWith.id, ?_, ?_, ?_⟩
  · rw [hasUniqueNN_iff, hasUniqueLeftNN_iff, hasUniqueRightNN_iff]
    exact ⟨fun j ↦ ⟨0, (leftArrow_iff ..).mpr ((isNearestIn_iff ..).mpr fun k' ↦ by
        fin_cases k'; exact le_rfl),
        fun i _ ↦ Subsingleton.elim i 0⟩,
      fun i ↦ ⟨0, (rightArrow_iff ..).mpr ((isNearestIn_iff ..).mpr fun k' ↦ by
        fin_cases k'; exact le_rfl),
        fun j _ ↦ Subsingleton.elim j 0⟩⟩
  · intro i_o j_n _
    norm_num [u_o, u_n]
  · intro i
    fin_cases i
    simp [ae, enc0, hid1, mapper, u_o, gfnEncode_def, gfnEncode0_apply, AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct]
  · have hnorm : matLinftyNorm ae.encFirst.weight = 1 := by
      simpa [ae, enc0] using matLinftyNorm_oneByOne 1
    have heval : gfnEncode M_o M_n ae id u_n 0 = 2 := by
      have heithL : eitherLeftFinset M_o M_n 0 = {0} := by
        ext k
        fin_cases k
        simp [eitherArrow_iff, leftArrow_iff, isNearestIn_iff]
      have heithR : eitherRightFinset M_o M_n 0 = {0} := by
        ext k
        fin_cases k
        simp [eitherArrow_iff, rightArrow_iff, isNearestIn_iff]
      simp [ae, enc0, hid1, u_n, gfnEncode_def, gfnEncode0_apply, gfnEncWeight_apply,
        heithL, heithR, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    rw [hdepth, hnorm, heval]
    norm_num [mapper]

end Erratum1

/-! ### Erratum 2: Omitted Hidden Weight-Norm Product in Section 5.1.4 (Autoencoder Bound) -/

section Erratum2

/-- Counterexample refuting the Section 5.1.4 display inequality (line 548) when `Q ≥ 1`:
for a 1-hidden-layer autoencoder (`Q = 1`) with `W^e = [1]`, `W^{(1)} = [4]`, `W^d = [1]`,
identity activation (`C = 1`), `β = 0`, and `δ = 1`, the autoencoder error on `M_n` is `3`,
exceeding `β + δ + δ C^{Q+1} ‖W^d‖_∞ ‖W^e‖_∞ = 2`. The repaired bound including
`∏_{p=1}^Q ‖W^{(p)}‖_∞` (Appendix A.8, line 1238) is proved in `gfn_autoencoder_error_bound`. -/
theorem erratum_autoencoder_bound_missing_hidden_prod :
    ∃ (M_o M_n : Mesh ℝ 1) (ae : GFNAutoencoder 1 1 1 1) (σ : ℝ → ℝ) (C : ℝ≥0)
      (u_o u_n : Fin 1 → ℝ) (δ β : ℝ),
      HasUniqueNN M_o M_n ∧
      ae.totalHiddenDepth = 1 ∧
      LipschitzWith C σ ∧
      (∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ) ∧
      (∀ i_o, |u_o i_o - gfnAutoencode M_o M_o ae σ u_o i_o| ≤ β) ∧
      β + δ + δ * (C : ℝ) ^ (ae.totalHiddenDepth + 1) *
          matLinftyNorm ae.decLast.weight * matLinftyNorm ae.encFirst.weight <
        |u_n 0 - gfnAutoencode M_o M_n ae σ u_n 0| := by
  let M_o : Mesh ℝ 1 := mesh1 0
  let M_n : Mesh ℝ 1 := mesh1 1
  let enc0 : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  let hid1 : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ 4, fun _ ↦ 0⟩
  let dec0 : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  let ae : GFNAutoencoder 1 1 1 1 := ⟨enc0, HiddenStack.cons hid1 HiddenStack.nil,
    HiddenStack.nil, dec0⟩
  let u_o : Fin 1 → ℝ := fun _ ↦ 0
  let u_n : Fin 1 → ℝ := fun _ ↦ 1
  have hdepth : ae.totalHiddenDepth = 1 := by simp [ae, GFNAutoencoder.totalHiddenDepth_def]
  refine ⟨M_o, M_n, ae, id, 1, u_o, u_n, 1, 0, ?_, hdepth, LipschitzWith.id, ?_, ?_, ?_⟩
  · rw [hasUniqueNN_iff, hasUniqueLeftNN_iff, hasUniqueRightNN_iff]
    exact ⟨fun j ↦ ⟨0, (leftArrow_iff ..).mpr ((isNearestIn_iff ..).mpr fun k' ↦ by
        fin_cases k'; exact le_rfl),
        fun i _ ↦ Subsingleton.elim i 0⟩,
      fun i ↦ ⟨0, (rightArrow_iff ..).mpr ((isNearestIn_iff ..).mpr fun k' ↦ by
        fin_cases k'; exact le_rfl),
        fun j _ ↦ Subsingleton.elim j 0⟩⟩
  · intro i_o j_n _
    norm_num [u_o, u_n]
  · intro i_o
    fin_cases i_o
    simp [ae, enc0, hid1, dec0, u_o, gfnAutoencode_def, gfnDecode_def, gfnDecodeLast_apply,
      gfnEncode_def, gfnEncode0_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  · have hnormE : matLinftyNorm ae.encFirst.weight = 1 := by
      simpa [ae, enc0] using matLinftyNorm_oneByOne 1
    have hnormD : matLinftyNorm ae.decLast.weight = 1 := by
      simpa [ae, dec0] using matLinftyNorm_oneByOne 1
    have heithL : eitherLeftFinset M_o M_n 0 = {0} := by
      ext k
      fin_cases k
      simp [eitherArrow_iff, leftArrow_iff, isNearestIn_iff]
    have heithR : eitherRightFinset M_o M_n 0 = {0} := by
      ext k
      fin_cases k
      simp [eitherArrow_iff, rightArrow_iff, isNearestIn_iff]
    have heval : gfnAutoencode M_o M_n ae id u_n 0 = 4 := by
      simp [ae, enc0, hid1, dec0, u_n, gfnAutoencode_def, gfnDecode_def, gfnDecodeLast_apply,
        gfnDecWeight_apply, gfnDecBias_apply, gfnEncode_def, gfnEncode0_apply,
        gfnEncWeight_apply, heithL, heithR, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    rw [hdepth, hnormE, heval]
    norm_num [u_n]

end Erratum2

/-! ### Erratum 3: Auxiliary Mesh Transition `M → M_n` Need Not Be Agglomerative -/

section Erratum3

/-- Reference 1D mesh `M_o = {0}` for the auxiliary-mesh counterexample. -/
def erratum3MeshO : Mesh ℝ 1 := mesh1 0

/-- Target 1D mesh `M_n = {1, 7/5}` for the auxiliary-mesh counterexample. -/
noncomputable def erratum3MeshN : Mesh ℝ 2 := mesh2 1 (7 / 5) (by norm_num)

/-- Every nearest neighbour between `M_o = {0}` and `M_n = {1, 7/5}` is strictly unique. -/
theorem erratum3_hasUniqueNN : HasUniqueNN erratum3MeshO erratum3MeshN := by
  rw [hasUniqueNN_iff, hasUniqueLeftNN_iff, hasUniqueRightNN_iff]
  refine ⟨fun j ↦ ⟨0, (leftArrow_iff ..).mpr ((isNearestIn_iff ..).mpr fun k' ↦ by
      fin_cases k'; exact le_rfl),
      fun i _ ↦ Subsingleton.elim i 0⟩, fun i ↦ ?_⟩
  fin_cases i
  refine ⟨0, ?_, ?_⟩
  · dsimp only
    rw [rightArrow_iff, isNearestIn_iff]
    intro k'
    fin_cases k' <;> simp [erratum3MeshO, erratum3MeshN, mesh1, mesh2, Real.dist_eq]
    norm_num
  · intro j hj
    dsimp only at hj
    rw [rightArrow_iff, isNearestIn_iff] at hj
    fin_cases j
    · rfl
    · have hle := hj 0
      simp only [erratum3MeshO, erratum3MeshN, mesh1, mesh2, Matrix.cons_val_zero,
        Real.dist_eq] at hle
      norm_num at hle

private lemma erratum3_extraNodeFinset :
    extraNodeFinset erratum3MeshO erratum3MeshN = {1} := by
  ext i
  rw [mem_extraNodeFinset, Finset.mem_singleton]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, iff_false, not_exists, not_and,
      Classical.not_not]
    intro j _
    fin_cases j
    rw [rightArrow_iff, isNearestIn_iff]
    intro k'
    fin_cases k' <;> simp [erratum3MeshO, erratum3MeshN, mesh1, mesh2, Real.dist_eq]
    norm_num
  · simp only [Fin.mk_one, Fin.isValue, iff_true]
    refine ⟨0, ?_, ?_⟩
    · rw [leftArrow_iff, isNearestIn_iff]
      intro k'; fin_cases k'; exact le_rfl
    · intro hr
      rw [rightArrow_iff, isNearestIn_iff] at hr
      have hle := hr 0
      simp only [erratum3MeshO, erratum3MeshN, mesh1, mesh2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.dist_eq] at hle
      norm_num at hle

/-- Although `gfnEncWeight_eq_agglomerative_comp_expansive` proves that the algebraic two-step
formula `Agglomerate ∘ Expand` over the auxiliary mesh `M` equals `GFN^{M_o → M_n}`, the second
mesh pair `M → M_n` need not satisfy the agglomerative condition (`eq:agg`): for
`M_o = {0}` and `M_n = {1, 7/5}`, the auxiliary mesh is `M = {0, 7/5}`, where node `1 ∈ M_n`
has unique nearest neighbour `7/5 ∈ M` (`dist = 2/5 < 1`), whose nearest neighbour in `M_n` is
`7/5 ≠ 1`. -/
theorem erratum_auxMesh_not_agglomerative :
    ¬ IsAgglomerative
      (auxMesh erratum3MeshO erratum3MeshN
        ((hasUniqueNN_iff erratum3MeshO erratum3MeshN).mp erratum3_hasUniqueNN).1)
      erratum3MeshN := by
  intro hagg
  let hL := ((hasUniqueNN_iff erratum3MeshO erratum3MeshN).mp erratum3_hasUniqueNN).1
  let M := auxMesh erratum3MeshO erratum3MeshN hL
  have hcard : (extraNodeFinset erratum3MeshO erratum3MeshN).card = 1 := by
    rw [erratum3_extraNodeFinset]; rfl
  let r0 : Fin (extraNodeFinset erratum3MeshO erratum3MeshN).card := ⟨0, by omega⟩
  have hr0_val : (extraNodeEquiv erratum3MeshO erratum3MeshN r0).1 = 1 := by
    have hmem : (extraNodeEquiv erratum3MeshO erratum3MeshN r0).1 ∈ ({1} : Finset (Fin 2)) :=
      erratum3_extraNodeFinset ▸ (extraNodeEquiv erratum3MeshO erratum3MeshN r0).2
    exact Finset.mem_singleton.mp hmem
  let l1 := auxMeshInr erratum3MeshO erratum3MeshN r0
  have hpos_l1 : M.pos l1 = 7 / 5 := by
    change (auxMesh erratum3MeshO erratum3MeshN hL).pos
      (auxMeshInr erratum3MeshO erratum3MeshN r0) = 7 / 5
    rw [auxMesh_pos_inr, hr0_val]
    simp [erratum3MeshN, mesh2]
  have hleft : LeftArrow M erratum3MeshN l1 0 := by
    rw [leftArrow_iff, isNearestIn_iff]
    intro k'
    rcases eq_auxMeshInl_or_auxMeshInr erratum3MeshO erratum3MeshN k' with ⟨k, rfl⟩ | ⟨r, rfl⟩
    · have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      have hpos_k : M.pos (auxMeshInl erratum3MeshO erratum3MeshN 0) = 0 := by
        change (auxMesh erratum3MeshO erratum3MeshN hL).pos
          (auxMeshInl erratum3MeshO erratum3MeshN 0) = 0
        rw [auxMesh_pos_inl]
        rfl
      rw [hpos_l1, hpos_k]
      simp [erratum3MeshN, mesh2, Real.dist_eq]
      norm_num
    · have hr_eq : r = r0 := Fin.ext (by omega)
      subst hr_eq
      exact le_rfl
  have hright : RightArrow M erratum3MeshN l1 0 := (isAgglomerative_iff ..).mp hagg l1 0 hleft
  rw [rightArrow_iff, isNearestIn_iff] at hright
  have hle := hright 1
  rw [hpos_l1] at hle
  simp only [erratum3MeshN, mesh2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq] at hle
  norm_num at hle

/-- On the same tie-free 1D meshes `M_o = {0}` and `M_n = {1, 7/5}`, composing two general GFN
transforms `GFN^{M → M_n} ∘ GFN^{M_o → M}` disagrees with `GFN^{M_o → M_n}` (`3/4 ≠ 1/2`),
confirming that the second step of the decomposition in Section 4.2.3 / Appendix A.5 must use the
agglomerative update formula (`agglomerativeEncLayer`) rather than the general GFN transform. -/
theorem erratum_auxMesh_gfn_comp_ne :
    let hL := ((hasUniqueNN_iff erratum3MeshO erratum3MeshN).mp erratum3_hasUniqueNN).1
    let M := auxMesh erratum3MeshO erratum3MeshN hL
    let W_e : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    gfnEncWeight M erratum3MeshN (gfnEncWeight erratum3MeshO M W_e) 0 0 = 3 / 4 ∧
    gfnEncWeight erratum3MeshO erratum3MeshN W_e 0 0 = 1 / 2 ∧
    gfnEncWeight M erratum3MeshN (gfnEncWeight erratum3MeshO M W_e) ≠
      gfnEncWeight erratum3MeshO erratum3MeshN W_e := by
  intro hL M W_e
  have hcard : (extraNodeFinset erratum3MeshO erratum3MeshN).card = 1 := by
    rw [erratum3_extraNodeFinset]; rfl
  let r0 : Fin (extraNodeFinset erratum3MeshO erratum3MeshN).card := ⟨0, by omega⟩
  have hr0_val : (extraNodeEquiv erratum3MeshO erratum3MeshN r0).1 = 1 := by
    have hmem : (extraNodeEquiv erratum3MeshO erratum3MeshN r0).1 ∈ ({1} : Finset (Fin 2)) :=
      erratum3_extraNodeFinset ▸ (extraNodeEquiv erratum3MeshO erratum3MeshN r0).2
    exact Finset.mem_singleton.mp hmem
  let l0 := auxMeshInl erratum3MeshO erratum3MeshN 0
  let l1 := auxMeshInr erratum3MeshO erratum3MeshN r0
  have hl0_ne_l1 : l0 ≠ l1 := auxMeshInl_ne_auxMeshInr erratum3MeshO erratum3MeshN 0 r0
  have hpos_l0 : M.pos l0 = 0 := by
    change (auxMesh erratum3MeshO erratum3MeshN hL).pos _ = 0
    rw [auxMesh_pos_inl]; rfl
  have hpos_l1 : M.pos l1 = 7 / 5 := by
    change (auxMesh erratum3MeshO erratum3MeshN hL).pos _ = 7 / 5
    rw [auxMesh_pos_inr, hr0_val]
    simp [erratum3MeshN, mesh2]
  have hallM : ∀ l : Fin (auxMeshCard erratum3MeshO erratum3MeshN), l = l0 ∨ l = l1 := by
    intro l
    rcases eq_auxMeshInl_or_auxMeshInr erratum3MeshO erratum3MeshN l with ⟨k, rfl⟩ | ⟨r, rfl⟩
    · left; fin_cases k; rfl
    · right; have : r = r0 := Fin.ext (by omega); subst this; rfl
  have hunivM :
      (Finset.univ : Finset (Fin (auxMeshCard erratum3MeshO erratum3MeshN))) = {l0, l1} := by
    ext l
    simp [hallM l]
  have hdirect : gfnEncWeight erratum3MeshO erratum3MeshN W_e 0 0 = 1 / 2 := by
    have heL : eitherLeftFinset erratum3MeshO erratum3MeshN 0 = {0} := by
      ext k; fin_cases k
      simp [eitherArrow_iff, leftArrow_iff, isNearestIn_iff]
    have heR : eitherRightFinset erratum3MeshO erratum3MeshN 0 = Finset.univ := by
      ext j
      simp only [mem_eitherRightFinset, Finset.mem_univ, iff_true]
      rw [eitherArrow_iff]
      left
      rw [leftArrow_iff, isNearestIn_iff]
      intro k'; fin_cases k'; exact le_rfl
    rw [gfnEncWeight_apply, heL, Finset.sum_singleton, heR, Finset.card_univ, Fintype.card_fin]
    norm_num [W_e]
  have hstep1 : ∀ l, gfnEncWeight erratum3MeshO M W_e 0 l = 1 / 2 := by
    intro l
    rw [gfnEncWeight_eq_expansive (isExpansive_auxMesh hL) (hasUniqueLeftNN_auxMesh hL),
      expansiveEncWeight_apply]
    have hnn : nnLeft erratum3MeshO M (hasUniqueLeftNN_auxMesh hL) l = 0 := Subsingleton.elim _ 0
    have hout : leftOutFinset erratum3MeshO M 0 = Finset.univ := by
      ext x
      simp only [mem_leftOutFinset, Finset.mem_univ, iff_true]
      rw [leftArrow_iff, isNearestIn_iff]
      intro k'; fin_cases k'; exact le_rfl
    rw [hnn, hout, hunivM, Finset.card_pair hl0_ne_l1]
    norm_num [W_e]
  have hRA_l0 : ∀ j : Fin 2, RightArrow M erratum3MeshN l0 j ↔ j = 0 := by
    intro j; fin_cases j
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
      rw [rightArrow_iff, isNearestIn_iff]
      intro k'; fin_cases k' <;> simp [hpos_l0, erratum3MeshN, mesh2, Real.dist_eq]
      norm_num
    · constructor
      · intro hr
        rw [rightArrow_iff, isNearestIn_iff] at hr
        have hle := hr 0
        simp only [hpos_l0, erratum3MeshN, mesh2, Matrix.cons_val_zero, Real.dist_eq] at hle
        norm_num at hle
      · intro h; exact absurd h (by decide)
  have hRA_l1 : ∀ j : Fin 2, RightArrow M erratum3MeshN l1 j ↔ j = 1 := by
    intro j; fin_cases j
    · constructor
      · intro hr
        rw [rightArrow_iff, isNearestIn_iff] at hr
        have hle := hr 1
        simp only [hpos_l1, erratum3MeshN, mesh2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.dist_eq] at hle
        norm_num at hle
      · intro h; exact absurd h (by decide)
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
      rw [rightArrow_iff, isNearestIn_iff]
      intro k'; fin_cases k' <;> simp [hpos_l1, erratum3MeshN, mesh2, Real.dist_eq]
  have hLA_0 : ∀ l, LeftArrow M erratum3MeshN l 0 ↔ l = l1 := by
    intro l
    rcases hallM l with rfl | rfl
    · simp only [hl0_ne_l1, iff_false]
      intro hl
      rw [leftArrow_iff, isNearestIn_iff] at hl
      have hle := hl l1
      simp only [hpos_l0, hpos_l1, erratum3MeshN, mesh2, Matrix.cons_val_zero,
        Real.dist_eq] at hle
      norm_num at hle
    · simp only [iff_true]
      rw [leftArrow_iff, isNearestIn_iff]
      intro k'
      rcases hallM k' with rfl | rfl
      · simp [hpos_l0, hpos_l1, erratum3MeshN, mesh2, Real.dist_eq]; norm_num
      · exact le_rfl
  have hLA_1 : ∀ l, LeftArrow M erratum3MeshN l 1 ↔ l = l1 := by
    intro l
    rcases hallM l with rfl | rfl
    · simp only [hl0_ne_l1, iff_false]
      intro hl
      rw [leftArrow_iff, isNearestIn_iff] at hl
      have hle := hl l1
      simp only [hpos_l0, hpos_l1, erratum3MeshN, mesh2, Matrix.cons_val_one,
        Real.dist_eq] at hle
      norm_num at hle
    · simp only [iff_true]
      rw [leftArrow_iff, isNearestIn_iff]
      intro k'
      rcases hallM k' with rfl | rfl
      · simp [hpos_l0, hpos_l1, erratum3MeshN, mesh2]; norm_num
      · exact le_rfl
  have heL_M : eitherLeftFinset M erratum3MeshN 0 = {l0, l1} := by
    ext l
    rw [mem_eitherLeftFinset, eitherArrow_iff, hLA_0 l]
    rcases hallM l with rfl | rfl
    · simp [hRA_l0 0]
    · simp
  have heR_l0 : eitherRightFinset M erratum3MeshN l0 = {0} := by
    ext j
    rw [mem_eitherRightFinset, eitherArrow_iff, hRA_l0 j, Finset.mem_singleton]
    fin_cases j
    · simp
    · simp [hLA_1 l0, hl0_ne_l1]
  have heR_l1 : eitherRightFinset M erratum3MeshN l1 = {0, 1} := by
    ext j
    rw [mem_eitherRightFinset, eitherArrow_iff, hRA_l1 j]
    fin_cases j
    · simp [hLA_0 l1]
    · simp
  have hcomp : gfnEncWeight M erratum3MeshN (gfnEncWeight erratum3MeshO M W_e) 0 0 = 3 / 4 := by
    rw [gfnEncWeight_apply, heL_M, Finset.sum_pair hl0_ne_l1, heR_l0, heR_l1,
      Finset.card_singleton, Finset.card_pair (by decide : (0 : Fin 2) ≠ 1),
      hstep1 l0, hstep1 l1]
    norm_num
  refine ⟨hcomp, hdirect, ?_⟩
  intro heq
  have h00 : gfnEncWeight M erratum3MeshN (gfnEncWeight erratum3MeshO M W_e) 0 0 =
      gfnEncWeight erratum3MeshO erratum3MeshN W_e 0 0 := congrFun (congrFun heq 0) 0
  linarith

end Erratum3

/-! ### Erratum 4: Algorithm 2 Overwrite vs. Summation in Line 430 -/

section Erratum4

/-- Counterexample on tie-free agglomerative 1D meshes `M_o = {0, 3/2}` and `M_n = {1}` showing
that the literal assignment `W̃^e[:, j_n] ← W^e[:, i_o]` in Algorithm 2 (`alg:gfn_agglomerate`,
line 430) overwrites rather than sums when multiple nodes of `M_o` share a nearest neighbour
`j_n ∈ M_n`, yielding `2` instead of `1 + 2 = 3 = eq:gfn_agg`. The repaired accumulating loop
(`agglomerateAlgo`) is proved equivalent to `eq:gfn_agg` in `agglomerateAlgo_eq_gfn`. -/
theorem erratum_algorithm2_literal_overwrite :
    ∃ (M_o : Mesh ℝ 2) (M_n : Mesh ℝ 1) (h : HasUniqueNN M_o M_n)
      (W_e : Matrix (Fin 1) (Fin 2) ℝ),
      IsAgglomerative M_o M_n ∧
      agglomerateAlgoLiteralEnc M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).2 W_e 0 0 = 2 ∧
      gfnEncWeight M_o M_n W_e 0 0 = 3 ∧
      agglomerateAlgoLiteralEnc M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).2 W_e ≠
        gfnEncWeight M_o M_n W_e := by
  let M_o : Mesh ℝ 2 := mesh2 0 (3 / 2) (by norm_num)
  let M_n : Mesh ℝ 1 := mesh1 1
  have huniq : HasUniqueNN M_o M_n := by
    rw [hasUniqueNN_iff, hasUniqueLeftNN_iff, hasUniqueRightNN_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ⟨0, (rightArrow_iff ..).mpr ((isNearestIn_iff ..).mpr fun k' ↦ by
      fin_cases k'; exact le_rfl),
      fun j _ ↦ Subsingleton.elim j 0⟩⟩
    fin_cases j
    refine ⟨1, ?_, ?_⟩
    · dsimp only
      rw [leftArrow_iff, isNearestIn_iff]
      intro k'
      fin_cases k' <;> simp [M_o, M_n, mesh1, mesh2, Real.dist_eq]
      norm_num
    · intro i hi
      dsimp only at hi
      rw [leftArrow_iff, isNearestIn_iff] at hi
      fin_cases i
      · have hle := hi 1
        simp only [M_o, M_n, mesh1, mesh2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.dist_eq] at hle
        norm_num at hle
      · rfl
  have hagg : IsAgglomerative M_o M_n := by
    rw [isAgglomerative_iff]
    intro i j _
    rw [rightArrow_iff, isNearestIn_iff]
    intro k'
    fin_cases j; fin_cases k'; exact le_rfl
  let W_e : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
  let hR := ((hasUniqueNN_iff M_o M_n).mp huniq).2
  have hlit : agglomerateAlgoLiteralEnc M_o M_n hR W_e 0 0 = 2 := by
    have hlast := agglomerateAlgoLiteralEnc_apply_eq_of_last M_o M_n hR W_e 0 0 1
      (Subsingleton.elim _ 0) (fun i _ ↦ by fin_cases i <;> decide)
    simpa [W_e] using hlast
  have htrue : gfnEncWeight M_o M_n W_e 0 0 = 3 := by
    rw [gfnEncWeight_eq_agglomerative hagg hR, agglomerativeEncWeight_apply]
    have hrin : rightInFinset M_o M_n 0 = Finset.univ := by
      ext k
      simp only [mem_rightInFinset, Finset.mem_univ, iff_true]
      rw [rightArrow_iff, isNearestIn_iff]
      intro k'; fin_cases k'; exact le_rfl
    rw [hrin, Fin.sum_univ_two]
    norm_num [W_e]
  refine ⟨M_o, M_n, huniq, W_e, hagg, hlit, htrue, ?_⟩
  intro heq
  have h00 : agglomerateAlgoLiteralEnc M_o M_n hR W_e 0 0 = gfnEncWeight M_o M_n W_e 0 0 :=
    congrFun (congrFun heq 0) 0
  linarith

end Erratum4

/-! ### Multi-Layer Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

private lemma lipschitzWith_relu : LipschitzWith 1 (fun x : ℝ ↦ max x 0) := by
  simpa using (LipschitzWith.id (α := ℝ)).max (LipschitzWith.const (0 : ℝ))

/-- Concrete multi-layer (`P = 1`, `Q = 2`, 2-node coarse mesh, 4-node fine mesh) Euclidean
witness jointly satisfying every hypothesis of the expansive simplification, self-consistency,
auxiliary-mesh decomposition, and all three super-resolution error bounds (`gfn_rom_error_bound`,
`gfn_mapper_error_bound`, `gfn_autoencoder_error_bound`) with nontrivial weights and ReLU
activation. -/
theorem multilayer_euclidean_joint_nonvacuity :
    ∃ (M_o : Mesh ℝ 2) (M_n : Mesh ℝ 4) (ae : GFNAutoencoder 2 2 1 2)
      (mapper : ℝ → Fin 1 → ℝ) (u_o : Fin 2 → ℝ) (u_n : Fin 4 → ℝ),
      IsExpansive M_o M_n ∧
      HasUniqueNN M_o M_n ∧
      ae.encDepth = 1 ∧
      ae.totalHiddenDepth = 2 ∧
      (∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ 1 / 2) ∧
      (∀ i_o, |u_o i_o - gfnDecode M_o M_o ae (fun x ↦ max x 0) (mapper 1) i_o| ≤ 1) ∧
      (∀ i, |mapper 1 i - gfnEncode M_o M_o ae (fun x ↦ max x 0) u_o i| ≤ 1) ∧
      (∀ i_o, |u_o i_o - gfnAutoencode M_o M_o ae (fun x ↦ max x 0) u_o i_o| ≤ 2) ∧
      (∀ i_n, |u_n i_n - gfnDecode M_o M_n ae (fun x ↦ max x 0) (mapper 1) i_n| ≤ 1 + 1 / 2) ∧
      (∀ i, |mapper 1 i - gfnEncode M_o M_n ae (fun x ↦ max x 0) u_n i| ≤
        1 + (1 / 2) * (1 : ℝ) ^ (ae.encDepth + 1) *
          matLinftyNorm ae.encFirst.weight * ae.encHidden.weightNormProd) ∧
      (∀ i_n, |u_n i_n - gfnAutoencode M_o M_n ae (fun x ↦ max x 0) u_n i_n| ≤
        2 + 1 / 2 + (1 / 2) * (1 : ℝ) ^ (ae.totalHiddenDepth + 1) *
          matLinftyNorm ae.decLast.weight * matLinftyNorm ae.encFirst.weight *
          (ae.encHidden.append ae.decHidden).weightNormProd) := by
  let M_o : Mesh ℝ 2 := mesh2 (1 / 2) (3 / 2) (by norm_num)
  let M_n : Mesh ℝ 4 :=
    { pos := ![1 / 4, 1 / 2, 5 / 4, 3 / 2]
      injective := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij }
  have hsub : M_o.nodes ⊆ M_n.nodes := by
    intro x hx
    rw [Mesh.mem_nodes] at hx ⊢
    rcases hx with ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, by simp [M_o, M_n, mesh2]⟩
    · exact ⟨3, by simp [M_o, M_n, mesh2]⟩
  have hexp : IsExpansive M_o M_n := isExpansive_of_nodes_subset hsub
  have hR : HasUniqueRightNN M_o M_n := hasUniqueRightNN_of_nodes_subset hsub
  have hL : HasUniqueLeftNN M_o M_n := by
    rw [hasUniqueLeftNN_iff]
    intro j
    fin_cases j
    · refine ⟨0, ?_, ?_⟩
      · dsimp only
        rw [leftArrow_iff, isNearestIn_iff]
        intro k'; fin_cases k' <;> simp [M_o, M_n, mesh2, Real.dist_eq]; norm_num
      · intro i hi; dsimp only at hi; rw [leftArrow_iff, isNearestIn_iff] at hi; fin_cases i
        · rfl
        · have hle := hi 0
          simp only [M_o, M_n, mesh2, Matrix.cons_val_zero, Real.dist_eq] at hle; norm_num at hle
    · refine ⟨0, ?_, ?_⟩
      · dsimp only
        rw [leftArrow_iff, isNearestIn_iff]
        intro k'; fin_cases k' <;> simp [M_o, M_n, mesh2, Real.dist_eq]
      · intro i hi; dsimp only at hi; rw [leftArrow_iff, isNearestIn_iff] at hi; fin_cases i
        · rfl
        · have hle := hi 0
          simp only [M_o, M_n, mesh2, Matrix.cons_val_zero, Real.dist_eq] at hle; norm_num at hle
    · refine ⟨1, ?_, ?_⟩
      · dsimp only
        rw [leftArrow_iff, isNearestIn_iff]
        intro k'; fin_cases k' <;> simp [M_o, M_n, mesh2, Real.dist_eq]; norm_num
      · intro i hi; dsimp only at hi; rw [leftArrow_iff, isNearestIn_iff] at hi; fin_cases i
        · have hle := hi 1
          simp only [M_o, M_n, mesh2, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.dist_eq] at hle; norm_num at hle
        · rfl
    · refine ⟨1, ?_, ?_⟩
      · dsimp only
        rw [leftArrow_iff, isNearestIn_iff]
        intro k'; fin_cases k' <;> simp [M_o, M_n, mesh2, Real.dist_eq]
      · intro i hi; dsimp only at hi; rw [leftArrow_iff, isNearestIn_iff] at hi; fin_cases i
        · have hle := hi 1
          simp only [M_o, M_n, mesh2, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.dist_eq] at hle; norm_num at hle
        · rfl
  let enc0 : AffineLayer 2 2 := ⟨Matrix.of fun i j ↦ if i = j then 1 else 0, fun _ ↦ 0⟩
  let hidE : AffineLayer 2 1 := ⟨Matrix.of fun _ _ ↦ 1 / 2, fun _ ↦ 0⟩
  let hidD : AffineLayer 1 2 := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  let dec0 : AffineLayer 2 2 := ⟨Matrix.of fun i j ↦ if i = j then 1 else 0, fun _ ↦ 0⟩
  let ae : GFNAutoencoder 2 2 1 2 :=
    ⟨enc0, HiddenStack.cons hidE HiddenStack.nil, HiddenStack.cons hidD HiddenStack.nil, dec0⟩
  let mapper : ℝ → Fin 1 → ℝ := fun μ _ ↦ μ
  let u_o : Fin 2 → ℝ := ![1 / 2, 3 / 2]
  let u_n : Fin 4 → ℝ := ![1 / 4, 1 / 2, 5 / 4, 3 / 2]
  have hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ (1 / 2 : ℝ) := by
    intro i_o j_n h
    have hleft : LeftArrow M_o M_n i_o j_n := by
      rcases (eitherArrow_iff M_o M_n i_o j_n).mp h with hl | hr
      · exact hl
      · exact (isExpansive_iff M_o M_n).mp hexp i_o j_n hr
    rw [leftArrow_iff, isNearestIn_iff] at hleft
    fin_cases i_o <;> fin_cases j_n
    · dsimp only [u_o, u_n]; norm_num
    · dsimp only [u_o, u_n]; norm_num
    · have hle := hleft 1
      simp [M_o, M_n, mesh2, Real.dist_eq] at hle
      norm_num at hle
    · have hle := hleft 1
      simp [M_o, M_n, mesh2, Real.dist_eq] at hle
      norm_num at hle
    · have hle := hleft 0
      simp [M_o, M_n, mesh2, Real.dist_eq] at hle
      norm_num at hle
    · have hle := hleft 0
      simp [M_o, M_n, mesh2, Real.dist_eq] at hle
      norm_num at hle
    · dsimp only [u_o, u_n]; norm_num
    · dsimp only [u_o, u_n]; norm_num
  have href : ∀ i_o, |u_o i_o - gfnDecode M_o M_o ae (fun x ↦ max x 0) (mapper 1) i_o| ≤ 1 := by
    intro i_o
    fin_cases i_o <;>
      simp [ae, hidD, dec0, mapper, u_o, gfnDecode_def, gfnDecodeLast_apply,
        AffineLayer.eval_apply, Matrix.mulVec, dotProduct] <;> norm_num
  have hmap : ∀ i, |mapper 1 i - gfnEncode M_o M_o ae (fun x ↦ max x 0) u_o i| ≤ 1 := by
    intro i
    fin_cases i
    simp [ae, enc0, hidE, mapper, u_o, gfnEncode_def, gfnEncode0_apply,
      AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    norm_num
  have hauto : ∀ i_o, |u_o i_o - gfnAutoencode M_o M_o ae (fun x ↦ max x 0) u_o i_o| ≤ 2 := by
    intro i_o
    fin_cases i_o <;>
      simp [ae, enc0, hidE, hidD, dec0, u_o, gfnAutoencode_def, gfnDecode_def,
        gfnDecodeLast_apply, gfnEncode_def, gfnEncode0_apply, AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct] <;> norm_num
  have hdepthE : ae.encDepth = 1 := by simp [ae, GFNAutoencoder.encDepth_def]
  have hdepthQ : ae.totalHiddenDepth = 2 := by simp [ae, GFNAutoencoder.totalHiddenDepth_def]
  refine ⟨M_o, M_n, ae, mapper, u_o, u_n, hexp, (hasUniqueNN_iff M_o M_n).mpr ⟨hL, hR⟩,
    hdepthE, hdepthQ, hmesh, href, hmap, hauto,
    gfn_rom_error_bound M_o M_n ae (fun x ↦ max x 0) mapper 1 hmesh href,
    ?_, ?_⟩
  · simpa using gfn_mapper_error_bound M_o M_n ae lipschitzWith_relu mapper 1 hmesh hmap
  · simpa using gfn_autoencoder_error_bound M_o M_n ae lipschitzWith_relu hmesh hauto

end NonVacuity

end Papers.arxiv_2406_03569
