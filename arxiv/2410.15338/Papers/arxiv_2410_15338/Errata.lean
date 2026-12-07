module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Lorenzo Giambagli,
   Riccardo Muolo, Ginestra Bianconi, "Global Topological Dirac Synchronization",
   arXiv:2410.15338 (v2), https://arxiv.org/abs/2410.15338, DOI:
   https://doi.org/10.1088/2632-072X/add0fe. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15338.BlockMatrixSpectrum
public import Papers.arxiv_2410_15338.DiracComplex
public import Papers.arxiv_2410_15338.StuartLandau
public import Papers.arxiv_2410_15338.TorusComplexes

import Mathlib.Tactic.FinCases

/-!
# Statement Discrepancies and Counterexamples for `arXiv:2410.15338v2`

This module formalizes concrete, non-degenerate counterexamples and exact discrepancy
characterizations for the four statement, typographical, and formula discrepancies identified in
*Global Topological Dirac Synchronization* (`arXiv:2410.15338v2`), under standard Lean axioms:

1. **Hodge Laplacian nonzero-spectrum mismatch** (Sec. 4.3, `L190`, and Sec. 5, `L218`): on
   `trianglePlusPendantComplex` (the filled triangle `{0, 1, 2}` with pendant edge `{0, 3}`),
   `μ = 4` is a nonzero eigenvalue of `L₁^{down}` that is not an eigenvalue of `L₁^{up}` or `L₂`
   (`hodgeLaplacian₁Down_up_nonzero_spectrum_counterexample`,
   `hodgeLaplacian₁Down_hodgeLaplacian₂_nonzero_spectrum_counterexample`).
2. **Block-perturbed matrix powers, `(2, 2)` square block, and trace linear combinations**
   (Prop. 1 `\label{prop:coeffb2}`, L509–518, and App. B `\label{sec:profprop}`, L811–881):
   degree equality fails even when all four `2 × 2` blocks are nonzero
   (`blockPerturbMatrix_pow_degree_equality_counterexample`), collected with the `(2, 2)` square
   formula discrepancy and the trace linear-combination impossibility
   (`blockPerturbMatrix_errata_summary_witness`).
3. **Stuart–Landau `4 × 4` mode Jacobian `a₄` formula discrepancy** (Sec. 7.2 `\label{eq:coeff}`,
   L601, and App. D, L930): `slA4SourceFormula` omits `b ^ 4 * μ₀.im ^ 2 * |μ₁| ^ 2`
   (`slA4_sub_slA4SourceFormula`, `slModeMatrix_det_eq_slA4SourceFormula_iff`,
   `slModeMatrix_det_source_formula_counterexample`).
4. **Weighted triangulated `2`-torus (WTT) `1`-skeleton regularity discrepancy** (App. E, L982):
   a regular graph cannot simultaneously contain vertices of two distinct degrees
   (`simpleGraph_regular_not_two_degrees`), and for every `L ≥ 3` (including `L = 5` from
   Fig. 8), `wttSkeletonGraph L` is `6`-regular with no degree-`4` vertex
   (`wttSkeletonGraph_regular_erratum`).

## Source correspondence

- `Global_Dirac_resubmission_final.tex`:
  Sec. 4.3 (L190), Sec. 5 (L218), Sec. 7.1 / Prop. 1 (L509–521), Sec. 7.2 Eq. `\eqref{eq:coeff}`
  (L601), App. B (L811–881), App. D (L930), and App. E (L982).
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2410_15338

/-! ### 1. Hodge Laplacian Nonzero-Spectrum Discrepancies on `trianglePlusPendantComplex` -/

section HodgeSpectrumErrata

/-- Finite abstract simplicial complex on `Fin 4` consisting of the filled triangle `{0, 1, 2}`
together with the pendant edge `{0, 3}` and all nonempty subfaces. -/
def trianglePlusPendantComplex : AbstractSimplicialComplex (Fin 4) where
  faces := {s : Finset (Fin 4) |
    s.Nonempty ∧ (s ⊆ ({0, 1, 2} : Finset (Fin 4)) ∨ s ⊆ ({0, 3} : Finset (Fin 4)))}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun {t} hts ht ↦ ⟨ht, ?_⟩⟩
    rcases hs.2 with htri | hedge
    · exact Or.inl (hts.trans htri)
    · exact Or.inr (hts.trans hedge)
  singleton_mem := by
    intro v
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    fin_cases v <;> decide

/-- Definitional characterization of `trianglePlusPendantComplex.faces`. -/
theorem trianglePlusPendantComplex_def :
    trianglePlusPendantComplex.faces = {s : Finset (Fin 4) |
      s.Nonempty ∧ (s ⊆ ({0, 1, 2} : Finset (Fin 4)) ∨ s ⊆ ({0, 3} : Finset (Fin 4)))} := by
  rfl

/-- Membership characterization for `trianglePlusPendantComplex`. -/
@[simp, grind =]
theorem mem_trianglePlusPendantComplex_iff (s : Finset (Fin 4)) :
    s ∈ trianglePlusPendantComplex ↔
      s.Nonempty ∧ (s ⊆ ({0, 1, 2} : Finset (Fin 4)) ∨ s ⊆ ({0, 3} : Finset (Fin 4))) := by
  rfl

/-- Decidable membership instance for `trianglePlusPendantComplex`. -/
instance instDecidableMemTrianglePlusPendantComplex (s : Finset (Fin 4)) :
    Decidable (s ∈ trianglePlusPendantComplex) :=
  decidable_of_iff
    (s.Nonempty ∧ (s ⊆ ({0, 1, 2} : Finset (Fin 4)) ∨ s ⊆ ({0, 3} : Finset (Fin 4))))
    (mem_trianglePlusPendantComplex_iff s).symm

/-- The unique `2`-simplex `{0, 1, 2}` of `trianglePlusPendantComplex`. -/
def trianglePlusPendantTriangle : trianglePlusPendantComplex.RealizationCell 2 :=
  ⟨⟨{0, 1, 2}, by decide⟩, by decide⟩

/-- The `2`-cell type of `trianglePlusPendantComplex` is nonempty. -/
theorem nonempty_trianglePlusPendantComplex_cell_two :
    Nonempty (trianglePlusPendantComplex.RealizationCell 2) :=
  ⟨trianglePlusPendantTriangle⟩

/-- The unweighted boundary operators on `trianglePlusPendantComplex` satisfy `B₁ * B₂ = 0`. -/
theorem trianglePlusPendantComplex_boundary_comp_eq_zero :
    simplicialUnweightedBoundary trianglePlusPendantComplex 0 *
      simplicialUnweightedBoundary trianglePlusPendantComplex 1 = 0 :=
  simplicialUnweightedBoundary_comp_eq_zero trianglePlusPendantComplex 0

private theorem trianglePlusPendant_cell2_eq
    (c : trianglePlusPendantComplex.RealizationCell 2) :
    c = trianglePlusPendantTriangle := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  have hmem : c.1.1 ∈ trianglePlusPendantComplex := c.1.2
  rw [mem_trianglePlusPendantComplex_iff] at hmem
  have hcard : c.1.1.card = 3 := c.2
  have hsub : ∀ s : Finset (Fin 4),
      s.Nonempty ∧ (s ⊆ ({0, 1, 2} : Finset (Fin 4)) ∨ s ⊆ ({0, 3} : Finset (Fin 4))) →
      s.card = 3 → s = {0, 1, 2} := by
    decide
  exact hsub c.1.1 hmem hcard

private def tpEdgeSet : Fin 4 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {1, 2}
  | 3 => {0, 3}

private def tpCell0 (i : Fin 4) : trianglePlusPendantComplex.RealizationCell 0 :=
  AbstractSimplicialComplex.RealizationCell.vertex trianglePlusPendantComplex i

private def tpCell1 (k : Fin 4) : trianglePlusPendantComplex.RealizationCell 1 :=
  ⟨⟨tpEdgeSet k, by fin_cases k <;> decide⟩, by fin_cases k <;> decide⟩

private lemma tpCell0_injective : Function.Injective tpCell0 := by
  intro i j hij
  have hval := congrArg (fun d : trianglePlusPendantComplex.RealizationCell 0 ↦ d.1.1) hij
  simpa [tpCell0, Finset.singleton_inj] using hval

private lemma tpCell1_injective : Function.Injective tpCell1 := by
  intro i j hij
  have hval : tpEdgeSet i = tpEdgeSet j :=
    congrArg (fun e : trianglePlusPendantComplex.RealizationCell 1 ↦ e.1.1) hij
  revert i j hval
  decide

private lemma univ_eq_image_tpCell0 :
    (Finset.univ : Finset (trianglePlusPendantComplex.RealizationCell 0)) =
      Finset.univ.image tpCell0 := by
  ext d
  simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
  exact ⟨d.vertexEmbedding 0, d.eq_vertex.symm⟩

private lemma univ_eq_image_tpCell1 :
    (Finset.univ : Finset (trianglePlusPendantComplex.RealizationCell 1)) =
      Finset.univ.image tpCell1 := by
  ext e
  simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
  have hmem : e.1.1 ∈ trianglePlusPendantComplex := e.1.2
  rw [mem_trianglePlusPendantComplex_iff] at hmem
  have hcard : e.1.1.card = 2 := e.2
  have hsub : ∀ s : Finset (Fin 4),
      s.Nonempty ∧ (s ⊆ ({0, 1, 2} : Finset (Fin 4)) ∨ s ⊆ ({0, 3} : Finset (Fin 4))) →
      s.card = 2 → s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨ s = {0, 3} := by
    decide
  rcases hsub e.1.1 hmem hcard with h | h | h | h
  · exact ⟨0, AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  · exact ⟨1, AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  · exact ⟨2, AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  · exact ⟨3, AbstractSimplicialComplex.RealizationCell.ext h.symm⟩

private lemma tpEdge_vertexEmbedding (e : trianglePlusPendantComplex.RealizationCell 1)
    {a b : Fin 4} (hab : a < b) (he : e.1.1 = {a, b}) :
    e.vertexEmbedding 0 = a ∧ e.vertexEmbedding 1 = b := by
  have h0 : e.vertexEmbedding 0 ∈ ({a, b} : Finset (Fin 4)) := by
    simpa [he] using e.vertexEmbedding_mem 0
  have h1 : e.vertexEmbedding 1 ∈ ({a, b} : Finset (Fin 4)) := by
    simpa [he] using e.vertexEmbedding_mem 1
  have hlt : e.vertexEmbedding 0 < e.vertexEmbedding 1 :=
    e.strictMono_vertexEmbedding (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0 ▸ h1 ▸ hlt) (lt_irrefl _)
  · exact ⟨h0, h1⟩
  · exact absurd (h0 ▸ h1 ▸ hlt) (lt_asymm hab)
  · exact absurd (h0 ▸ h1 ▸ hlt) (lt_irrefl _)

private lemma tpEdge_faces {e : trianglePlusPendantComplex.RealizationCell 1}
    {a b : Fin 4} (hab : a < b) (he : e.1.1 = {a, b}) :
    e.face 0 = tpCell0 b ∧ e.face 1 = tpCell0 a := by
  obtain ⟨hv0, hv1⟩ := tpEdge_vertexEmbedding e hab he
  refine ⟨AbstractSimplicialComplex.RealizationCell.ext ?_,
    AbstractSimplicialComplex.RealizationCell.ext ?_⟩
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hv0, he,
      Finset.erase_insert (Finset.notMem_singleton.mpr hab.ne), tpCell0,
      AbstractSimplicialComplex.RealizationCell.vertex_val]
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hv1, he, Finset.pair_comm a b,
      Finset.erase_insert (Finset.notMem_singleton.mpr hab.ne'), tpCell0,
      AbstractSimplicialComplex.RealizationCell.vertex_val]

private lemma boundaryCell_edge_apply (d : trianglePlusPendantComplex.RealizationCell 0)
    (e : trianglePlusPendantComplex.RealizationCell 1) :
    simplicialUnweightedBoundary trianglePlusPendantComplex 0 d e =
      (if d = e.face 0 then (1 : ℝ) else 0) - (if d = e.face 1 then 1 else 0) := by
  rw [simplicialUnweightedBoundary_apply, TauCeti.OrderedSimplicialChain.boundaryCell_def,
    Finsupp.finsetSum_apply, Fin.sum_univ_two]
  have hne : e.face 0 ≠ e.face 1 := e.face_injective.ne (by decide)
  by_cases h0 : d = e.face 0
  · subst h0; simp [hne]
  · by_cases h1 : d = e.face 1
    · subst h1; simp [Ne.symm hne]
    · simp [h0, h1]

noncomputable section

private def pendantEigenvector₀ (d : trianglePlusPendantComplex.RealizationCell 0) : ℝ :=
  if (0 : Fin 4) ∈ d.1.1 then 3 else -1

private lemma pendantEigenvector₀_tpCell0 (i : Fin 4) :
    pendantEigenvector₀ (tpCell0 i) = if i = 0 then 3 else -1 := by
  simp [pendantEigenvector₀, tpCell0, eq_comm]

private lemma tpCell1_faces (k : Fin 4) :
    (tpCell1 k).face 0 = tpCell0 (match k with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3) ∧
      (tpCell1 k).face 1 = tpCell0 (match k with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0) := by
  fin_cases k
  · exact tpEdge_faces (by decide) rfl
  · exact tpEdge_faces (by decide) rfl
  · exact tpEdge_faces (by decide) rfl
  · exact tpEdge_faces (by decide) rfl

private lemma transpose_boundary_mulVec_pendantEigenvector₀ (k : Fin 4) :
    ((simplicialUnweightedBoundary trianglePlusPendantComplex 0)ᵀ *ᵥ pendantEigenvector₀)
        (tpCell1 k) =
      match k with | 0 => -4 | 1 => -4 | 2 => 0 | 3 => -4 := by
  rw [Matrix.mulVec, dotProduct, univ_eq_image_tpCell0, Finset.sum_image (fun _ _ _ _ h ↦
    tpCell0_injective h), Fin.sum_univ_four]
  simp_rw [Matrix.transpose_apply, boundaryCell_edge_apply, (tpCell1_faces k).1,
    (tpCell1_faces k).2, pendantEigenvector₀_tpCell0]
  fin_cases k <;> simp [tpCell0_injective.eq_iff] <;> norm_num

private lemma hodgeLaplacian₀_mulVec_pendantEigenvector₀ :
    hodgeLaplacian₀ (simplicialUnweightedBoundary trianglePlusPendantComplex 0) *ᵥ
        pendantEigenvector₀ =
      (4 : ℝ) • pendantEigenvector₀ := by
  ext d
  obtain ⟨i, rfl⟩ : ∃ i, tpCell0 i = d := ⟨d.vertexEmbedding 0, d.eq_vertex.symm⟩
  rw [hodgeLaplacian₀_def, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    univ_eq_image_tpCell1, Finset.sum_image (fun _ _ _ _ h ↦ tpCell1_injective h),
    Fin.sum_univ_four]
  simp_rw [transpose_boundary_mulVec_pendantEigenvector₀, boundaryCell_edge_apply,
    (tpCell1_faces _).1, (tpCell1_faces _).2, Pi.smul_apply, smul_eq_mul,
    pendantEigenvector₀_tpCell0]
  fin_cases i <;> simp [tpCell0_injective.eq_iff]
  norm_num

private lemma hodgeLaplacian₂_trianglePlusPendant_self :
    hodgeLaplacian₂ (simplicialUnweightedBoundary trianglePlusPendantComplex 1)
      trianglePlusPendantTriangle trianglePlusPendantTriangle = 3 := by
  let B₂ := simplicialUnweightedBoundary trianglePlusPendantComplex 1
  let c₂ := trianglePlusPendantTriangle
  change (B₂ᵀ * B₂) c₂ c₂ = 3
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, ← sq]
  have hzero : ∀ e ∈ (Finset.univ : Finset (trianglePlusPendantComplex.RealizationCell 1)),
      e ∉ Finset.univ.image c₂.face → B₂ e c₂ ^ 2 = 0 := by
    intro e _ he
    have hnsub : ¬ e.1.1 ⊆ c₂.1.1 := by
      rw [← c₂.exists_face_eq_iff_subset e]
      rintro ⟨j, hj⟩
      exact he (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    rw [show B₂ e c₂ = TauCeti.OrderedSimplicialChain.boundaryCell ℝ c₂ e from rfl,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ c₂ e hnsub]
    norm_num
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image c₂.face)) hzero,
    Finset.sum_image (fun _ _ _ _ h ↦ c₂.face_injective h)]
  have hterm : ∀ j : Fin 3, B₂ (c₂.face j) c₂ ^ 2 = 1 := fun j ↦ by
    rw [show B₂ (c₂.face j) c₂ = TauCeti.OrderedSimplicialChain.boundaryCell ℝ c₂ (c₂.face j)
      from rfl, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
      ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  simp [hterm]

private theorem not_eigenvalue_four_hodgeLaplacian₂_trianglePlusPendant :
    ¬ ∃ y ≠ 0,
      hodgeLaplacian₂ (simplicialUnweightedBoundary trianglePlusPendantComplex 1) *ᵥ y =
        (4 : ℝ) • y := by
  rintro ⟨y, hy0, hy⟩
  have h4 := congrFun hy trianglePlusPendantTriangle
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single trianglePlusPendantTriangle
    (fun c _ hc ↦ absurd (trianglePlusPendant_cell2_eq c) hc)
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
    hodgeLaplacian₂_trianglePlusPendant_self, Pi.smul_apply, smul_eq_mul] at h4
  have hyc : y trianglePlusPendantTriangle = 0 := by linarith
  apply hy0
  ext c
  rw [trianglePlusPendant_cell2_eq c, hyc, Pi.zero_apply]

/-- Counterexample on `trianglePlusPendantComplex` refuting equality of the nonzero spectra of
`L₁^{down}` and `L₁^{up}`: `μ = 4` is an eigenvalue of `hodgeLaplacian₁Down B₁` (via duality with
`hodgeLaplacian₀ B₁` on the eigenvector `3` at vertex `0` and `-1` on `{1, 2, 3}`), whereas `4`
is not an eigenvalue of `hodgeLaplacian₁Up B₂`. -/
theorem hodgeLaplacian₁Down_up_nonzero_spectrum_counterexample :
    let B₁ := simplicialUnweightedBoundary trianglePlusPendantComplex 0
    let B₂ := simplicialUnweightedBoundary trianglePlusPendantComplex 1
    ∃ μ : ℝ, μ ≠ 0 ∧
      (∃ u ≠ 0, hodgeLaplacian₁Down B₁ *ᵥ u = μ • u) ∧
      ¬ (∃ w ≠ 0, hodgeLaplacian₁Up B₂ *ᵥ w = μ • w) := by
  intro B₁ B₂
  refine ⟨4, by norm_num, ?_, ?_⟩
  · refine (eigenvalue_hodgeLaplacian₀_iff_hodgeLaplacian₁Down B₁ (by norm_num)).mp ?_
    refine ⟨pendantEigenvector₀, fun h0 ↦ ?_, hodgeLaplacian₀_mulVec_pendantEigenvector₀⟩
    have hv0 := congrFun h0 (tpCell0 0)
    rw [pendantEigenvector₀_tpCell0] at hv0
    norm_num at hv0
  · rw [← eigenvalue_hodgeLaplacian₂_iff_hodgeLaplacian₁Up B₂ (by norm_num)]
    exact not_eigenvalue_four_hodgeLaplacian₂_trianglePlusPendant

/-- Counterexample on `trianglePlusPendantComplex` refuting equality of the nonzero spectra of
`L₁^{down}` and `L₂`: `μ = 4` is an eigenvalue of `hodgeLaplacian₁Down B₁` but not of
`hodgeLaplacian₂ B₂`. -/
theorem hodgeLaplacian₁Down_hodgeLaplacian₂_nonzero_spectrum_counterexample :
    let B₁ := simplicialUnweightedBoundary trianglePlusPendantComplex 0
    let B₂ := simplicialUnweightedBoundary trianglePlusPendantComplex 1
    ∃ μ : ℝ, μ ≠ 0 ∧
      (∃ u ≠ 0, hodgeLaplacian₁Down B₁ *ᵥ u = μ • u) ∧
      ¬ (∃ y ≠ 0, hodgeLaplacian₂ B₂ *ᵥ y = μ • y) := by
  obtain ⟨μ, hμ, hdown, hup⟩ := hodgeLaplacian₁Down_up_nonzero_spectrum_counterexample
  exact ⟨μ, hμ, hdown, fun hy ↦
    hup ((eigenvalue_hodgeLaplacian₂_iff_hodgeLaplacian₁Up
      (simplicialUnweightedBoundary trianglePlusPendantComplex 1) hμ).mp hy)⟩

end

end HodgeSpectrumErrata

/-! ### 2. Block-Perturbed Matrix Degree Equality and Trace Linear-Combination Discrepancies -/

section BlockMatrixErrata

private lemma poly_eq_C_of_eval_sq {p : ℝ[X]} {c : ℝ}
    (h : ∀ w : ℝ, w ≠ 0 → p.eval (w ^ 2) = c) : p = C c := by
  by_contra hne
  have hsub : p - C c ≠ 0 := sub_ne_zero.mpr hne
  have hinf : Set.Infinite {x : ℝ | (p - C c).IsRoot x} := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℝ) + 1) ?_ ?_
    · intro m n hmn
      dsimp only at hmn
      exact Nat.cast_injective (add_right_cancel hmn)
    · intro n
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C,
        sub_eq_zero]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hpos.le
      rw [← hsq]
      exact h _ (Real.sqrt_pos.mpr hpos).ne'
  exact hinf ((p - C c).roots.toFinset.finite_toSet.subset fun x hx ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub).mpr hx))

/-- Counterexample refuting exact polynomial-degree equality (`deg p₁ = k, deg p₄ = k` and
`deg p₂ = k - 1, deg p₃ = k - 1`) in even powers of `blockPerturbMatrix` for `k = 2`: even
with all four `2 × 2` blocks nonzero, every matrix-polynomial representation of `M(w) ^ (2 * 2)`
has constant polynomial blocks of degree `0`, failing both `= 2` and `= 2 - 1`. -/
theorem blockPerturbMatrix_pow_degree_equality_counterexample :
    ∃ (A₁ A₂ A₃ A₄ : Matrix (Fin 2) (Fin 2) ℝ),
      A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧ A₄ ≠ 0 ∧
      ∀ (P₁ P₂ P₃ P₄ : Matrix (Fin 2) (Fin 2) ℝ[X]),
        (∀ w : ℝ, (blockPerturbMatrix A₁ A₂ A₃ A₄ w) ^ (2 * 2) =
          Matrix.fromBlocks (evalMatrixPoly P₁ (w ^ 2)) (w • evalMatrixPoly P₂ (w ^ 2))
            (w • evalMatrixPoly P₃ (w ^ 2)) (evalMatrixPoly P₄ (w ^ 2))) →
        matrixPolyNatDeg P₁ ≠ 2 ∧ matrixPolyNatDeg P₂ ≠ 2 - 1 ∧
          matrixPolyNatDeg P₃ ≠ 2 - 1 ∧ matrixPolyNatDeg P₄ ≠ 2 := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hE_ne : E ≠ 0 := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    norm_num [E] at h01
  have hEE : E * E = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
  refine ⟨1, E, E, 1, one_ne_zero, hE_ne, hE_ne, one_ne_zero, fun P₁ P₂ P₃ P₄ hpow ↦ ?_⟩
  have hpow4 : ∀ w : ℝ, (blockPerturbMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) E E 1 w) ^ (2 * 2) =
      Matrix.fromBlocks 1 ((4 * w) • E) ((4 * w) • E) 1 := fun w ↦ by
    have hsq : (blockPerturbMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) E E 1 w) ^ 2 =
        Matrix.fromBlocks 1 ((2 * w) • E) ((2 * w) • E) 1 := by
      rw [blockPerturbMatrix_sq, hEE, one_pow, smul_zero, add_zero, zero_add,
        one_mul, mul_one, ← two_smul ℝ E, smul_smul, mul_comm w 2]
    rw [show 2 * 2 = 2 + 2 by norm_num, pow_add, hsq, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hEE,
      smul_zero, add_zero, zero_add]
    congr 1 <;> [ext i j; ext i j] <;> simp <;> ring
  have hP₁ : P₁ = (1 : Matrix (Fin 2) (Fin 2) ℝ).map C := by
    refine Matrix.ext fun i j ↦ poly_eq_C_of_eval_sq fun w _ ↦ ?_
    have h1 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦ M.toBlocks₁₁ i j)
      ((hpow w).symm.trans (hpow4 w))
    simpa [evalMatrixPoly_apply] using h1
  have hP₄ : P₄ = (1 : Matrix (Fin 2) (Fin 2) ℝ).map C := by
    refine Matrix.ext fun i j ↦ poly_eq_C_of_eval_sq fun w _ ↦ ?_
    have h4 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦ M.toBlocks₂₂ i j)
      ((hpow w).symm.trans (hpow4 w))
    simpa [evalMatrixPoly_apply] using h4
  have hP₂ : P₂ = ((4 : ℝ) • E).map C := by
    refine Matrix.ext fun i j ↦ poly_eq_C_of_eval_sq fun w hw ↦ ?_
    have h2 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦ M.toBlocks₁₂ i j)
      ((hpow w).symm.trans (hpow4 w))
    simp only [Matrix.toBlocks_fromBlocks₁₂, Matrix.smul_apply, smul_eq_mul,
      evalMatrixPoly_apply] at h2 ⊢
    exact mul_left_cancel₀ hw (by linear_combination h2)
  have hP₃ : P₃ = ((4 : ℝ) • E).map C := by
    refine Matrix.ext fun i j ↦ poly_eq_C_of_eval_sq fun w hw ↦ ?_
    have h3 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦ M.toBlocks₂₁ i j)
      ((hpow w).symm.trans (hpow4 w))
    simp only [Matrix.toBlocks_fromBlocks₂₁, Matrix.smul_apply, smul_eq_mul,
      evalMatrixPoly_apply] at h3 ⊢
    exact mul_left_cancel₀ hw (by linear_combination h3)
  rw [hP₁, hP₂, hP₃, hP₄, matrixPolyNatDeg_map_C, matrixPolyNatDeg_map_C]
  omega

/-- Combined witness summarizing all three block-perturbed matrix discrepancies over `ℝ`:
the `(2, 2)` square block mismatch, the polynomial-degree equality failure, and the
impossibility of expressing `det` as a linear combination of power traces. -/
theorem blockPerturbMatrix_errata_summary_witness :
    (let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
     let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
     let A₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
     let A₄ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
     let w : ℝ := 1
     ((blockPerturbMatrix A₁ A₂ A₃ A₄ w) ^ 2).toBlocks₂₂ ≠ w ^ 2 • (A₂ * A₂) + A₄ ^ 2) ∧
    (∃ (A₁ A₂ A₃ A₄ : Matrix (Fin 2) (Fin 2) ℝ),
      A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧ A₄ ≠ 0 ∧
      ∀ (P₁ P₂ P₃ P₄ : Matrix (Fin 2) (Fin 2) ℝ[X]),
        (∀ w : ℝ, (blockPerturbMatrix A₁ A₂ A₃ A₄ w) ^ (2 * 2) =
          Matrix.fromBlocks (evalMatrixPoly P₁ (w ^ 2)) (w • evalMatrixPoly P₂ (w ^ 2))
            (w • evalMatrixPoly P₃ (w ^ 2)) (evalMatrixPoly P₄ (w ^ 2))) →
        matrixPolyNatDeg P₁ ≠ 2 ∧ matrixPolyNatDeg P₂ ≠ 2 - 1 ∧
          matrixPolyNatDeg P₃ ≠ 2 - 1 ∧ matrixPolyNatDeg P₄ ≠ 2) ∧
    (¬ ∃ (s : Finset ℕ) (c : ℕ → ℝ),
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = ∑ k ∈ s, c k * (M ^ k).trace) :=
  ⟨blockPerturbMatrix_sq_source_typo_counterexample,
    blockPerturbMatrix_pow_degree_equality_counterexample,
    not_exists_det_eq_linear_comb_trace_pow⟩

end BlockMatrixErrata

/-! ### 3. Stuart–Landau Mode Jacobian `a₄` Coefficient Discrepancy -/

section StuartLandauErrata

noncomputable section

/-- Source-printed formula for `a₄` replacing `|μ₀| ^ 2` by `|μ₀.re| ^ 2`. -/
def slA4SourceFormula (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : ℝ :=
  b ^ 4 * μ₀.re ^ 2 * Complex.normSq μ₁ -
    4 * b ^ 2 * (σ_re ^ 2 / β_re ^ 2) * slC1 ⟨β_re, β_im⟩ μ₀ μ₁

/-- Definitional unfolding of `slA4SourceFormula`. -/
theorem slA4SourceFormula_def (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slA4SourceFormula σ_re β_re β_im μ₀ μ₁ b =
      b ^ 4 * μ₀.re ^ 2 * Complex.normSq μ₁ -
        4 * b ^ 2 * (σ_re ^ 2 / β_re ^ 2) * slC1 ⟨β_re, β_im⟩ μ₀ μ₁ := by
  rfl

/-- Expanded evaluation of `slA4SourceFormula`. -/
@[simp, grind =]
theorem slA4SourceFormula_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slA4SourceFormula σ_re β_re β_im μ₀ μ₁ b =
      b ^ 4 * μ₀.re ^ 2 * Complex.normSq μ₁ -
        4 * b ^ 2 * (σ_re ^ 2 / β_re ^ 2) *
          ((β_re * μ₀.re + β_im * μ₀.im) * (β_re * μ₁.re + β_im * μ₁.im)) := by
  simp [slA4SourceFormula_def]

/-- Exact difference `slA4 - slA4SourceFormula = b ^ 4 * μ₀.im ^ 2 * |μ₁| ^ 2`. -/
theorem slA4_sub_slA4SourceFormula (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slA4 σ_re β_re β_im μ₀ μ₁ b - slA4SourceFormula σ_re β_re β_im μ₀ μ₁ b =
      b ^ 4 * μ₀.im ^ 2 * Complex.normSq μ₁ := by
  simp only [slA4_def, slA4SourceFormula_def, Complex.normSq_apply]
  ring

/-- The true determinant `det(J_α)` agrees with the source-printed `a₄` formula if and only if
`b = 0`, `μ₀.im = 0`, or `μ₁ = 0`. -/
theorem slModeMatrix_det_eq_slA4SourceFormula_iff {σ_re β_re β_im : ℝ} (hβ : β_re ≠ 0)
    (μ₀ μ₁ : ℂ) (b : ℝ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).det =
        slA4SourceFormula σ_re β_re β_im μ₀ μ₁ b ↔
      b = 0 ∨ μ₀.im = 0 ∨ μ₁ = 0 := by
  rw [det_slModeMatrix σ_re β_re β_im hβ, ← sub_eq_zero, slA4_sub_slA4SourceFormula]
  simp [mul_eq_zero, or_assoc]

/-- Non-degenerate counterexample showing that under all standing positivity and nonvanishing
hypotheses, the determinant of `slModeMatrix` disagrees with `slA4SourceFormula` while
matching the repaired formula `slA4`. -/
theorem slModeMatrix_det_source_formula_counterexample :
    ∃ (σ β μ₀ μ₁ : ℂ) (b : ℝ),
      0 < σ.re ∧ 0 < β.re ∧ β.im ≠ 0 ∧ μ₀ ≠ 0 ∧ μ₁ ≠ 0 ∧ b ≠ 0 ∧
      (slModeMatrix σ.re β.re β.im μ₀ μ₁ b).det = slA4 σ.re β.re β.im μ₀ μ₁ b ∧
      (slModeMatrix σ.re β.re β.im μ₀ μ₁ b).det ≠
        slA4SourceFormula σ.re β.re β.im μ₀ μ₁ b := by
  refine ⟨⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, 1, by norm_num, by norm_num, by norm_num,
    by simp [Complex.ext_iff], by simp [Complex.ext_iff], by norm_num,
    det_slModeMatrix 1 1 1 (by norm_num) ⟨1, 1⟩ ⟨1, 1⟩ 1, ?_⟩
  dsimp only
  rw [ne_eq, slModeMatrix_det_eq_slA4SourceFormula_iff (by norm_num)]
  simp [Complex.ext_iff]

end

end StuartLandauErrata

/-! ### 4. Weighted Triangulated `2`-Torus (WTT) `1`-Skeleton Regularity Discrepancy -/

section WTTRegularityErrata

/-- A regular simple graph of degree `d₁` cannot contain any vertex of a distinct degree `d₂`. -/
theorem simpleGraph_regular_not_two_degrees {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {d₁ d₂ : ℕ} (hd : d₁ ≠ d₂) (hreg : G.IsRegularOfDegree d₁) :
    ¬ ∃ v : V, G.degree v = d₂ := by
  rintro ⟨v, hv⟩
  exact hd ((hreg v).symm.trans hv)

/-- For every `L ≥ 3`, the periodic triangulated `2`-torus `wttSkeletonGraph L` is `6`-regular
and contains no vertex of degree `4`. -/
theorem wttSkeletonGraph_regular_erratum {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    (wttSkeletonGraph L).IsRegularOfDegree 6 ∧
      ¬ ∃ v : WTTVertex L, (wttSkeletonGraph L).degree v = 4 := by
  have hreg : (wttSkeletonGraph L).IsRegularOfDegree 6 :=
    wttSkeletonGraph_isRegularOfDegree_six hL
  exact ⟨hreg, simpleGraph_regular_not_two_degrees (wttSkeletonGraph L) (by decide) hreg⟩

/-- Concrete `L = 5` witness of `wttSkeletonGraph_regular_erratum`. -/
theorem wttSkeletonGraph_five_regular_erratum :
    (wttSkeletonGraph 5).IsRegularOfDegree 6 ∧
      ¬ ∃ v : WTTVertex 5, (wttSkeletonGraph 5).degree v = 4 :=
  wttSkeletonGraph_regular_erratum (L := 5) (by decide)

end WTTRegularityErrata

end Papers.arxiv_2410_15338
