module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Irena M. Jovanović, Johnny
   Lim, "Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs", arXiv:2405.09093,
   https://arxiv.org/abs/2405.09093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09093.LoopedGraph
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.LinearAlgebra.TraceNorm.RegularBlock
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Foundational Carriers, Self-Loop Line Graphs, Complements, and Complete Self-Loop Spectra

Foundational graph-theoretic, matrix-theoretic, and spectral infrastructure in Lean with standard
axioms for graphs with self-loops from `arXiv:2405.09093` (*Line graphs and Nordhaus-Gaddum-type
bounds for self-loop graphs*, by Saieed Akbari, Irena M. Jovanović, and Johnny Lim).

## Main declarations

- **Subgraphs & spectral radius**: `loopedComap`, `loopedInduce`, `loopedSpectralRadius`,
  `selfLoopSpectralRadius`, `loopedSpectralRadius_eq_maxEigenvalue`,
  `loopedSpectralRadius_eq_adjEigenvalues_zero`, `selfLoopSpectralRadius_empty`,
  `Iso.loopedSpectralRadius_eq`, `exists_unit_nonneg_eigenvector_loopedSpectralRadius`.
- **Self-loop complement**: `loopedCompl`, `selfLoopCompl`, `loopedCompl_loopedCompl`,
  `selfLoopCompl_eq`, `adjMatrix_withLoops_add_selfLoopCompl`.
- **Self-loop line graph & incidence**: `loopedLineGraph`, `selfLoopLineGraph`,
  `selfLoopLineGraphIso`, `isIndepSet_loopSet_selfLoopLineGraph`,
  `induceComplLoopSetSelfLoopLineGraphIso`, `loopedInduceComplLoopSetSelfLoopLineGraphIso`,
  `loopEdgeAdjMatrix`, `adjMatrix_selfLoopLineGraph`, `edgeIncMatrix`, `loopIncMatrix`,
  `selfLoopIncMatrix`, `selfLoopSignlessLapMatrix`.
- **Degrees & matrix regularity**: `selfLoopDegree`, `selfLoopFirstZagrebIndex`,
  `cast_selfLoopFirstZagrebIndex`, `degreeDeviation`, `degreeDeviation_compl`,
  `degreeDeviation_eq_zero_iff_isRegular`, `IsRowRegularMatrix`, `IsColRegularMatrix`,
  `IsRegularMatrix`, `IsRowSemiregularMatrix`, `IsColSemiregularMatrix`, `IsSemiregularMatrix`,
  `isRowSemiregularMatrix_iff_exists_set`.
- **Spectral inequalities, moments & `(K_n)_S`**: `weyl_eigenvalues₀_add_le`,
  `weyl_le_eigenvalues₀_add`, `interlacing_induce_simpleGraph`, `interlacing_induce_loopedGraph`,
  `sum_adjEigenvalues_withLoops`, `sum_sq_adjEigenvalues_withLoops`, `completeLoopedPosEig`,
  `completeLoopedNegEig`, `adjEigenvalues_top_withLoops_empty`,
  `adjEigenvalues_top_withLoops_of_pos_of_lt`, `adjEigenvalues_top_withLoops_univ`.

## Source correspondence

Corresponds to `main5.5_accepted_ver_May2024.tex`: Section 1
(lines 306–380), Theorem 1.1, Theorem 1.2, Lemma 1.3, Definition 2.4 & Section 2
(lines 450–503), Definition 4.3, Remark 4.10, Theorem 4.12, and Theorem 4.14.

## Formalization Notes

None.
-/

@[expose] public section
open scoped Matrix Polynomial NNReal ENNReal
namespace Papers.arxiv_2405_09093

/-! ### 1. Induced Looped Subgraphs and Self-Loop Spectral Radius -/
section LoopedInduceAndSpectralRadius
variable {V W : Type*}

/-- Pullback of a looped graph `L : LoopedGraph V` along a map `f : W → V`. -/
def loopedComap (L : LoopedGraph V) (f : W → V) : LoopedGraph W where
  Adj u v := L.Adj (f u) (f v)
  symm := ⟨fun _ _ h ↦ L.adj_symm h⟩
theorem loopedComap_def (L : LoopedGraph V) (f : W → V) :
    (loopedComap L f).Adj = fun u v ↦ L.Adj (f u) (f v) := rfl
@[simp, grind =] theorem loopedComap_adj (L : LoopedGraph V) (f : W → V) (u v : W) :
    (loopedComap L f).Adj u v ↔ L.Adj (f u) (f v) := Iff.rfl
theorem adjMatrix_loopedComap (L : LoopedGraph V) (f : W → V) (R : Type*) [Zero R] [One R] :
    (loopedComap L f).adjMatrix R = (L.adjMatrix R).submatrix f f := by
  ext u v; simp only [Matrix.submatrix_apply]; by_cases h : L.Adj (f u) (f v) <;> simp [h]

/-- The induced looped subgraph of `L : LoopedGraph V` on a vertex subset `S : Set V`. -/
def loopedInduce (L : LoopedGraph V) (S : Set V) : LoopedGraph S where
  Adj u v := L.Adj u.1 v.1
  symm := ⟨fun _ _ h ↦ L.adj_symm h⟩
theorem loopedInduce_def (L : LoopedGraph V) (S : Set V) :
    (loopedInduce L S).Adj = fun u v ↦ L.Adj u.1 v.1 := rfl
@[simp, grind =] theorem loopedInduce_adj (L : LoopedGraph V) (S : Set V) (u v : S) :
    (loopedInduce L S).Adj u v ↔ L.Adj u.1 v.1 := Iff.rfl
theorem loopedInduce_eq_loopedComap (L : LoopedGraph V) (S : Set V) :
    loopedInduce L S = loopedComap L Subtype.val := rfl
@[simp, grind =] theorem toSimpleGraph_loopedInduce (L : LoopedGraph V) (S : Set V) :
    (loopedInduce L S).toSimpleGraph = L.toSimpleGraph.induce S := by
  ext u v; simp [Subtype.ext_iff]
@[simp, grind =] theorem loopSet_loopedInduce (L : LoopedGraph V) (S : Set V) :
    (loopedInduce L S).loopSet = Subtype.val ⁻¹' L.loopSet := rfl
theorem adjMatrix_loopedInduce (L : LoopedGraph V) (S : Set V) (R : Type*) [Zero R] [One R] :
    (loopedInduce L S).adjMatrix R = (L.adjMatrix R).submatrix Subtype.val Subtype.val :=
  adjMatrix_loopedComap L Subtype.val R
@[simp, grind =] theorem loopedInduce_withLoops (G : SimpleGraph V) (T S : Set V) :
    loopedInduce (G.withLoops T) S = (G.induce S).withLoops (Subtype.val ⁻¹' T) := by
  ext u v; simp [SimpleGraph.withLoops_adj, Subtype.ext_iff]
@[simp] theorem loopedInduce_toLoopedGraph (G : SimpleGraph V) (S : Set V) :
    loopedInduce G.toLoopedGraph S = (G.induce S).toLoopedGraph := by
  simp [SimpleGraph.toLoopedGraph_def]

theorem adjMatrix_loopedGraph_nonneg (L : LoopedGraph V) (u v : V) : 0 ≤ L.adjMatrix ℝ u v := by
  by_cases h : L.Adj u v <;> simp [h]

/-- The real adjacency spectral radius of a finite looped graph `L`. -/
noncomputable def loopedSpectralRadius [Fintype V] (L : LoopedGraph V) : ℝ :=
  (L.adjMatrix ℝ).realSpectralRadius
theorem loopedSpectralRadius_def [Fintype V] (L : LoopedGraph V) :
    loopedSpectralRadius L = (L.adjMatrix ℝ).realSpectralRadius := rfl

/-- The real adjacency spectral radius of the self-loop graph `G.withLoops S`. -/
noncomputable def selfLoopSpectralRadius [Fintype V] (G : SimpleGraph V) (S : Set V) : ℝ :=
  loopedSpectralRadius (G.withLoops S)
theorem selfLoopSpectralRadius_def [Fintype V] (G : SimpleGraph V) (S : Set V) :
    selfLoopSpectralRadius G S = loopedSpectralRadius (G.withLoops S) := rfl

theorem loopedSpectralRadius_nonneg [Fintype V] (L : LoopedGraph V) :
    0 ≤ loopedSpectralRadius L := (L.adjMatrix ℝ).realSpectralRadius_nonneg
theorem selfLoopSpectralRadius_nonneg [Fintype V] (G : SimpleGraph V) (S : Set V) :
    0 ≤ selfLoopSpectralRadius G S := loopedSpectralRadius_nonneg _
@[simp] theorem loopedSpectralRadius_isEmpty [Fintype V] [IsEmpty V] (L : LoopedGraph V) :
    loopedSpectralRadius L = 0 := (L.adjMatrix ℝ).realSpectralRadius_isEmpty
@[simp] theorem selfLoopSpectralRadius_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (S : Set V) : selfLoopSpectralRadius G S = 0 := loopedSpectralRadius_isEmpty _

/-- On a nonempty finite vertex type, `loopedSpectralRadius L` equals `maxEigenvalue` of
`L.adjMatrix ℝ`. -/
theorem loopedSpectralRadius_eq_maxEigenvalue [Fintype V] [Nonempty V] (L : LoopedGraph V) :
    loopedSpectralRadius L = (L.isSymm_adjMatrix ℝ).maxEigenvalue :=
  (L.isSymm_adjMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    (adjMatrix_loopedGraph_nonneg L)
theorem selfLoopSpectralRadius_eq_maxEigenvalue [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (S : Set V) :
    selfLoopSpectralRadius G S = ((G.withLoops S).isSymm_adjMatrix ℝ).maxEigenvalue :=
  loopedSpectralRadius_eq_maxEigenvalue _

/-- On a nonempty finite vertex type, `loopedSpectralRadius L` equals
`L.adjEigenvalues ⟨0, Fintype.card_pos⟩`. -/
theorem loopedSpectralRadius_eq_adjEigenvalues_zero [Fintype V] [DecidableEq V] [Nonempty V]
    (L : LoopedGraph V) : loopedSpectralRadius L = L.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
  rw [loopedSpectralRadius_eq_maxEigenvalue,
    (L.isSymm_adjMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero, LoopedGraph.adjEigenvalues_def]
theorem selfLoopSpectralRadius_eq_adjEigenvalues_zero [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (S : Set V) :
    selfLoopSpectralRadius G S = (G.withLoops S).adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
  loopedSpectralRadius_eq_adjEigenvalues_zero _

@[simp] theorem loopedSpectralRadius_toLoopedGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : loopedSpectralRadius G.toLoopedGraph = G.adjSpectralRadius := by
  rw [loopedSpectralRadius_def, G.adjMatrix_toLoopedGraph ℝ, SimpleGraph.adjSpectralRadius_def]
@[simp] theorem selfLoopSpectralRadius_empty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    selfLoopSpectralRadius G ∅ = G.adjSpectralRadius := by
  rw [selfLoopSpectralRadius_def, ← G.toLoopedGraph_def, loopedSpectralRadius_toLoopedGraph]

/-- Isomorphic finite looped graphs have equal real spectral radii. -/
theorem Iso.loopedSpectralRadius_eq [Fintype V] [Fintype W] {L₁ : LoopedGraph V}
    {L₂ : LoopedGraph W} (e : L₁.Iso L₂) : loopedSpectralRadius L₁ = loopedSpectralRadius L₂ := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [loopedSpectralRadius_isEmpty, loopedSpectralRadius_isEmpty]
  · have : Nonempty W := hV.map e
    rw [loopedSpectralRadius_eq_adjEigenvalues_zero, loopedSpectralRadius_eq_adjEigenvalues_zero,
      e.adjEigenvalues_eq]
    rfl

/-- Rayleigh upper and lower bounds for `loopedSpectralRadius` and `selfLoopSpectralRadius`. -/
theorem loopedSpectralRadius_dotProduct_mulVec_le [Fintype V] (L : LoopedGraph V) (c : V → ℝ) :
    c ⬝ᵥ (L.adjMatrix ℝ *ᵥ c) ≤ loopedSpectralRadius L * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · rw [loopedSpectralRadius_eq_maxEigenvalue]
    exact (L.isSymm_adjMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul c
theorem le_loopedSpectralRadius_of_dotProduct_mulVec [Fintype V] {L : LoopedGraph V} {c : V → ℝ}
    (hc : c ≠ 0) {r : ℝ} (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (L.adjMatrix ℝ *ᵥ c)) :
    r ≤ loopedSpectralRadius L := by
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact le_of_mul_le_mul_right (hrc.trans (loopedSpectralRadius_dotProduct_mulVec_le L c)) hc_pos
theorem selfLoopSpectralRadius_dotProduct_mulVec_le [Fintype V] (G : SimpleGraph V) (S : Set V)
    (c : V → ℝ) : c ⬝ᵥ ((G.withLoops S).adjMatrix ℝ *ᵥ c) ≤ selfLoopSpectralRadius G S * (c ⬝ᵥ c) :=
  loopedSpectralRadius_dotProduct_mulVec_le (G.withLoops S) c
theorem le_selfLoopSpectralRadius_of_dotProduct_mulVec [Fintype V] {G : SimpleGraph V} {S : Set V}
    {c : V → ℝ} (hc : c ≠ 0) {r : ℝ}
    (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ ((G.withLoops S).adjMatrix ℝ *ᵥ c)) :
    r ≤ selfLoopSpectralRadius G S :=
  le_loopedSpectralRadius_of_dotProduct_mulVec hc hrc

/-- Every finite looped graph on a nonempty vertex type admits a nonnegative unit eigenvector for
`loopedSpectralRadius L`. -/
theorem exists_unit_nonneg_eigenvector_loopedSpectralRadius [Fintype V] [Nonempty V]
    (L : LoopedGraph V) : ∃ v : V → ℝ,
      (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧ L.adjMatrix ℝ *ᵥ v = loopedSpectralRadius L • v := by
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hAw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (adjMatrix_loopedGraph_nonneg L)
  have hr_eq : loopedSpectralRadius L = r := by
    rw [loopedSpectralRadius_def, Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ ((L.adjMatrix ℝ).map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  refine ⟨s • w, fun i ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hw0 i), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      show s * s = (w ⬝ᵥ w)⁻¹ by simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le],
      inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hAw, hr_eq, smul_comm]
end LoopedInduceAndSpectralRadius

/-! ### 2. Self-Loop Graph Complement -/

section SelfLoopCompl
variable {V : Type*}

/-- The complement of a looped graph `L : LoopedGraph V`, complementing `L.toSimpleGraph` while
preserving `L.loopSet`. -/
def loopedCompl (L : LoopedGraph V) : LoopedGraph V := L.toSimpleGraphᶜ.withLoops L.loopSet
theorem loopedCompl_def (L : LoopedGraph V) :
    loopedCompl L = L.toSimpleGraphᶜ.withLoops L.loopSet := rfl

/-- The self-loop complement of `G.withLoops S`, equal to `Gᶜ.withLoops S`. -/
def selfLoopCompl (G : SimpleGraph V) (S : Set V) : LoopedGraph V := loopedCompl (G.withLoops S)
theorem selfLoopCompl_def (G : SimpleGraph V) (S : Set V) :
    selfLoopCompl G S = loopedCompl (G.withLoops S) := rfl

@[grind =] theorem loopedCompl_adj (L : LoopedGraph V) (u v : V) :
    (loopedCompl L).Adj u v ↔ (u = v ∧ L.Adj u v) ∨ (u ≠ v ∧ ¬ L.Adj u v) := by
  by_cases huv : u = v
  · subst huv; simp [loopedCompl_def]
  · simp [loopedCompl_def, SimpleGraph.withLoops_adj, huv]
@[simp, grind =] theorem loopedCompl_adj_self (L : LoopedGraph V) (v : V) :
    (loopedCompl L).Adj v v ↔ L.Adj v v := by simp [loopedCompl_def]
theorem loopedCompl_adj_of_ne (L : LoopedGraph V) {u v : V} (hne : u ≠ v) :
    (loopedCompl L).Adj u v ↔ ¬ L.Adj u v := by simp [loopedCompl_adj, hne]
@[simp, grind =] theorem toSimpleGraph_loopedCompl (L : LoopedGraph V) :
    (loopedCompl L).toSimpleGraph = L.toSimpleGraphᶜ := by simp [loopedCompl_def]
@[simp, grind =] theorem loopSet_loopedCompl (L : LoopedGraph V) :
    (loopedCompl L).loopSet = L.loopSet := by simp [loopedCompl_def]
@[simp, grind =] theorem loopedCompl_loopedCompl (L : LoopedGraph V) :
    loopedCompl (loopedCompl L) = L := by
  rw [loopedCompl_def, toSimpleGraph_loopedCompl, compl_compl, loopSet_loopedCompl,
    L.toSimpleGraph_withLoops_loopSet]
@[simp, grind =] theorem selfLoopCompl_eq (G : SimpleGraph V) (S : Set V) :
    selfLoopCompl G S = Gᶜ.withLoops S := by simp [selfLoopCompl_def, loopedCompl_def]

/-- Sum of the adjacency matrices of `L` and `loopedCompl L` in terms of the complete self-loop
graph on `L.loopSet`. -/
theorem adjMatrix_add_loopedCompl [DecidableEq V] (L : LoopedGraph V) (R : Type*)
    [AddZeroClass R] [One R] :
    L.adjMatrix R + (loopedCompl L).adjMatrix R =
      ((⊤ : SimpleGraph V).withLoops L.loopSet).adjMatrix R +
        Matrix.diagonal (L.loopSet.indicator fun _ ↦ (1 : R)) := by
  ext u v; by_cases huv : u = v
  · subst huv; by_cases hu : L.Adj u u <;> simp [hu]
  · have htop : ((⊤ : SimpleGraph V).withLoops L.loopSet).Adj u v :=
      ((⊤ : SimpleGraph V).withLoops_adj_of_ne L.loopSet huv).mpr
        ((SimpleGraph.top_adj u v).mpr huv)
    by_cases hadj : L.Adj u v
    · have hcompl : ¬ (loopedCompl L).Adj u v := by simp [loopedCompl_adj_of_ne L huv, hadj]
      simp [Matrix.diagonal_apply_ne _ huv, hadj, hcompl, htop]
    · have hcompl : (loopedCompl L).Adj u v := (loopedCompl_adj_of_ne L huv).mpr hadj
      simp [Matrix.diagonal_apply_ne _ huv, hadj, hcompl, htop]

/-- Adjacency matrix sum identity for `G.withLoops S` and `selfLoopCompl G S`. -/
theorem adjMatrix_withLoops_add_selfLoopCompl [DecidableEq V] (G : SimpleGraph V) (S : Set V)
    (R : Type*) [AddZeroClass R] [One R] :
    (G.withLoops S).adjMatrix R + (selfLoopCompl G S).adjMatrix R =
      ((⊤ : SimpleGraph V).withLoops S).adjMatrix R +
        Matrix.diagonal (S.indicator fun _ ↦ (1 : R)) := by
  rw [selfLoopCompl_def]; simpa using adjMatrix_add_loopedCompl (G.withLoops S) R

theorem adjMatrix_withLoops_add_selfLoopCompl_eq_of [DecidableEq V] (G : SimpleGraph V)
    (S : Set V) (R : Type*) [AddCommGroupWithOne R] :
    (G.withLoops S).adjMatrix R + (selfLoopCompl G S).adjMatrix R =
      Matrix.of (fun _ _ ↦ (1 : R)) - 1 +
        2 • Matrix.diagonal (S.indicator fun _ ↦ (1 : R)) := by
  rw [adjMatrix_withLoops_add_selfLoopCompl]
  ext u v; by_cases huv : u = v
  · subst huv; by_cases hu : u ∈ S <;> simp [hu, two_smul]
  · have htop : ((⊤ : SimpleGraph V).withLoops S).Adj u v :=
      ((⊤ : SimpleGraph V).withLoops_adj_of_ne S huv).mpr ((SimpleGraph.top_adj u v).mpr huv)
    simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv, htop]

theorem adjMatrix_withLoops_add_selfLoopCompl_eq_allOnes [DecidableEq V] (G : SimpleGraph V)
    (S : Set V) (R : Type*) [AddCommGroupWithOne R] :
    (G.withLoops S).adjMatrix R + (selfLoopCompl G S).adjMatrix R =
      Matrix.allOnes V V R - 1 + 2 • Matrix.diagonal (S.indicator fun _ ↦ (1 : R)) :=
  adjMatrix_withLoops_add_selfLoopCompl_eq_of G S R

end SelfLoopCompl

/-! ### 3. Line Graph of a Self-Loop Graph, Incidence Matrices, and Looped Signless Laplacian -/

section SelfLoopLineGraph
variable {V : Type*}

/-- The line graph of a looped graph `L : LoopedGraph V`, on vertex sum
`↥L.toSimpleGraph.edgeSet ⊕ ↥L.loopSet`. -/
def loopedLineGraph (L : LoopedGraph V) :
    LoopedGraph (↥L.toSimpleGraph.edgeSet ⊕ ↥L.loopSet) where
  Adj
    | .inl e₁, .inl e₂ => L.toSimpleGraph.lineGraph.Adj e₁ e₂
    | .inl e, .inr v | .inr v, .inl e => (v : V) ∈ (e : Sym2 V)
    | .inr v₁, .inr v₂ => v₁ = v₂
  symm := ⟨by rintro (e₁ | v₁) (e₂ | v₂) h; exacts [h.symm, h, h, h.symm]⟩
theorem loopedLineGraph_def (L : LoopedGraph V) :
    (loopedLineGraph L).Adj = fun x y ↦ match x, y with
      | .inl e₁, .inl e₂ => L.toSimpleGraph.lineGraph.Adj e₁ e₂
      | .inl e, .inr v | .inr v, .inl e => (v : V) ∈ (e : Sym2 V)
      | .inr v₁, .inr v₂ => v₁ = v₂ := rfl
@[simp, grind =] theorem loopedLineGraph_adj_inl_inl (L : LoopedGraph V)
    (e₁ e₂ : ↥L.toSimpleGraph.edgeSet) :
    (loopedLineGraph L).Adj (.inl e₁) (.inl e₂) ↔ L.toSimpleGraph.lineGraph.Adj e₁ e₂ := Iff.rfl
@[simp, grind =] theorem loopedLineGraph_adj_inl_inr (L : LoopedGraph V)
    (e : ↥L.toSimpleGraph.edgeSet) (v : ↥L.loopSet) :
    (loopedLineGraph L).Adj (.inl e) (.inr v) ↔ (v : V) ∈ (e : Sym2 V) := Iff.rfl
@[simp, grind =] theorem loopedLineGraph_adj_inr_inl (L : LoopedGraph V) (v : ↥L.loopSet)
    (e : ↥L.toSimpleGraph.edgeSet) :
    (loopedLineGraph L).Adj (.inr v) (.inl e) ↔ (v : V) ∈ (e : Sym2 V) := Iff.rfl
@[simp, grind =] theorem loopedLineGraph_adj_inr_inr (L : LoopedGraph V) (v₁ v₂ : ↥L.loopSet) :
    (loopedLineGraph L).Adj (.inr v₁) (.inr v₂) ↔ v₁ = v₂ := Iff.rfl
@[simp, grind =] theorem loopSet_loopedLineGraph (L : LoopedGraph V) :
    (loopedLineGraph L).loopSet = Set.range Sum.inr := by ext (e | v) <;> simp

/-- The line graph `L(G_S)` of a self-loop graph `G.withLoops S`, defined directly on
`↥G.edgeSet ⊕ ↥S`. -/
def selfLoopLineGraph (G : SimpleGraph V) (S : Set V) : LoopedGraph (↥G.edgeSet ⊕ ↥S) where
  Adj
    | .inl e₁, .inl e₂ => G.lineGraph.Adj e₁ e₂
    | .inl e, .inr v | .inr v, .inl e => (v : V) ∈ (e : Sym2 V)
    | .inr v₁, .inr v₂ => v₁ = v₂
  symm := ⟨by rintro (e₁ | v₁) (e₂ | v₂) h; exacts [h.symm, h, h, h.symm]⟩
theorem selfLoopLineGraph_def (G : SimpleGraph V) (S : Set V) :
    (selfLoopLineGraph G S).Adj = fun x y ↦ match x, y with
      | .inl e₁, .inl e₂ => G.lineGraph.Adj e₁ e₂
      | .inl e, .inr v | .inr v, .inl e => (v : V) ∈ (e : Sym2 V)
      | .inr v₁, .inr v₂ => v₁ = v₂ := rfl
@[simp, grind =] theorem selfLoopLineGraph_adj_inl_inl (G : SimpleGraph V) (S : Set V)
    (e₁ e₂ : ↥G.edgeSet) :
    (selfLoopLineGraph G S).Adj (.inl e₁) (.inl e₂) ↔ G.lineGraph.Adj e₁ e₂ := Iff.rfl
@[simp, grind =] theorem selfLoopLineGraph_adj_inl_inr (G : SimpleGraph V) (S : Set V)
    (e : ↥G.edgeSet) (v : ↥S) :
    (selfLoopLineGraph G S).Adj (.inl e) (.inr v) ↔ (v : V) ∈ (e : Sym2 V) := Iff.rfl
@[simp, grind =] theorem selfLoopLineGraph_adj_inr_inl (G : SimpleGraph V) (S : Set V)
    (v : ↥S) (e : ↥G.edgeSet) :
    (selfLoopLineGraph G S).Adj (.inr v) (.inl e) ↔ (v : V) ∈ (e : Sym2 V) := Iff.rfl
@[simp, grind =] theorem selfLoopLineGraph_adj_inr_inr (G : SimpleGraph V) (S : Set V)
    (v₁ v₂ : ↥S) : (selfLoopLineGraph G S).Adj (.inr v₁) (.inr v₂) ↔ v₁ = v₂ := Iff.rfl

/-- Canonical looped-graph isomorphism identifying `selfLoopLineGraph G S` with
`loopedLineGraph (G.withLoops S)`. -/
def selfLoopLineGraphIso (G : SimpleGraph V) (S : Set V) :
    (selfLoopLineGraph G S).Iso (loopedLineGraph (G.withLoops S)) where
  toFun
    | .inl e => .inl ⟨e.1, Eq.mpr (congrArg (e.1 ∈ ·.edgeSet) (G.toSimpleGraph_withLoops S)) e.2⟩
    | .inr v => .inr ⟨v.1, Eq.mpr (congrArg (v.1 ∈ ·) (G.loopSet_withLoops S)) v.2⟩
  invFun
    | .inl e => .inl ⟨e.1, Eq.mp (congrArg (e.1 ∈ ·.edgeSet) (G.toSimpleGraph_withLoops S)) e.2⟩
    | .inr v => .inr ⟨v.1, Eq.mp (congrArg (v.1 ∈ ·) (G.loopSet_withLoops S)) v.2⟩
  left_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
  map_rel_iff' := by
    rintro (e₁ | v₁) (e₂ | v₂)
    · simp [SimpleGraph.lineGraph_adj_iff_exists, Subtype.ext_iff]
    · rfl
    · rfl
    · simp [Subtype.ext_iff]
@[simp] theorem selfLoopLineGraphIso_apply_inl (G : SimpleGraph V) (S : Set V) (e : ↥G.edgeSet) :
    selfLoopLineGraphIso G S (.inl e) =
      .inl ⟨e.1, Eq.mpr (congrArg (e.1 ∈ ·.edgeSet) (G.toSimpleGraph_withLoops S)) e.2⟩ := by rfl
@[simp] theorem selfLoopLineGraphIso_apply_inr (G : SimpleGraph V) (S : Set V) (v : ↥S) :
    selfLoopLineGraphIso G S (.inr v) =
      .inr ⟨v.1, Eq.mpr (congrArg (v.1 ∈ ·) (G.loopSet_withLoops S)) v.2⟩ := by rfl

/-- Loop set, loop count, and independence of loop vertices in `selfLoopLineGraph G S`. -/
@[simp, grind =] theorem loopSet_selfLoopLineGraph (G : SimpleGraph V) (S : Set V) :
    (selfLoopLineGraph G S).loopSet = Set.range Sum.inr := by ext (e | v) <;> simp
theorem ncard_loopSet_selfLoopLineGraph (G : SimpleGraph V) (S : Set V) :
    (selfLoopLineGraph G S).loopSet.ncard = S.ncard := by
  rw [loopSet_selfLoopLineGraph, ← Set.image_univ,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_coe_set_eq]
theorem isIndepSet_loopSet_selfLoopLineGraph (G : SimpleGraph V) (S : Set V) :
    (selfLoopLineGraph G S).toSimpleGraph.IsIndepSet (Set.range Sum.inr) := by
  rintro _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩ hne ⟨hv, _⟩; exact hne (congrArg Sum.inr hv)

/-- Canonical equivalence between `↥G.edgeSet` and `(Set.range Sum.inr)ᶜ` inside
`↥G.edgeSet ⊕ ↥S`. -/
def edgeSetEquivComplRangeInr (G : SimpleGraph V) (S : Set V) :
    ↥G.edgeSet ≃ ↥(Set.range (Sum.inr : ↥S → ↥G.edgeSet ⊕ ↥S))ᶜ where
  toFun e := ⟨.inl e, by simp⟩
  invFun x := x.1.getLeft (by
    cases hx : x.1 with
    | inl _ => rfl
    | inr v => exact False.elim (x.2 ⟨v, hx.symm⟩))
  left_inv _ := rfl
  right_inv x := Subtype.ext (Sum.inl_getLeft x.1 _)
theorem edgeSetEquivComplRangeInr_def (G : SimpleGraph V) (S : Set V) (e : ↥G.edgeSet) :
    edgeSetEquivComplRangeInr G S e = ⟨.inl e, by simp⟩ := rfl
@[simp] theorem coe_edgeSetEquivComplRangeInr (G : SimpleGraph V) (S : Set V) (e : ↥G.edgeSet) :
    ((edgeSetEquivComplRangeInr G S e :
      ↥(Set.range (Sum.inr : ↥S → ↥G.edgeSet ⊕ ↥S))ᶜ) : ↥G.edgeSet ⊕ ↥S) = .inl e := rfl

/-- Canonical simple-graph isomorphism between the induced subgraph of
`(selfLoopLineGraph G S).toSimpleGraph` on `(Set.range Sum.inr)ᶜ` and `G.lineGraph`. -/
def induceComplLoopSetSelfLoopLineGraphIso (G : SimpleGraph V) (S : Set V) :
    ((selfLoopLineGraph G S).toSimpleGraph.induce
      (Set.range (Sum.inr : ↥S → ↥G.edgeSet ⊕ ↥S))ᶜ) ≃g G.lineGraph where
  toEquiv := (edgeSetEquivComplRangeInr G S).symm
  map_rel_iff' := by
    intro x y
    obtain ⟨e₁, rfl⟩ := (edgeSetEquivComplRangeInr G S).surjective x
    obtain ⟨e₂, rfl⟩ := (edgeSetEquivComplRangeInr G S).surjective y
    simp only [Equiv.symm_apply_apply, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      coe_edgeSetEquivComplRangeInr, LoopedGraph.toSimpleGraph_adj, selfLoopLineGraph_adj_inl_inl,
      ne_eq, Sum.inl.injEq]
    exact (and_iff_left_of_imp fun h ↦ G.lineGraph.ne_of_adj h).symm
theorem induceComplLoopSetSelfLoopLineGraphIso_def (G : SimpleGraph V) (S : Set V) :
    (induceComplLoopSetSelfLoopLineGraphIso G S).toEquiv =
      (edgeSetEquivComplRangeInr G S).symm := rfl

/-- Canonical looped-graph isomorphism between `loopedInduce (selfLoopLineGraph G S)
(Set.range Sum.inr)ᶜ` and `G.lineGraph.toLoopedGraph`. -/
def loopedInduceComplLoopSetSelfLoopLineGraphIso (G : SimpleGraph V) (S : Set V) :
    (loopedInduce (selfLoopLineGraph G S)
      (Set.range (Sum.inr : ↥S → ↥G.edgeSet ⊕ ↥S))ᶜ).Iso G.lineGraph.toLoopedGraph where
  toEquiv := (edgeSetEquivComplRangeInr G S).symm
  map_rel_iff' := by
    intro x y
    obtain ⟨e₁, rfl⟩ := (edgeSetEquivComplRangeInr G S).surjective x
    obtain ⟨e₂, rfl⟩ := (edgeSetEquivComplRangeInr G S).surjective y
    simp
theorem loopedInduceComplLoopSetSelfLoopLineGraphIso_def (G : SimpleGraph V) (S : Set V) :
    (loopedInduceComplLoopSetSelfLoopLineGraphIso G S).toEquiv =
      (edgeSetEquivComplRangeInr G S).symm := rfl

/-- The `{0, 1}` loop-edge adjacency matrix `M` of `G` and `S`, indexed by `↥S × ↥G.edgeSet`. -/
noncomputable def loopEdgeAdjMatrix (G : SimpleGraph V) (S : Set V) (R : Type*) [Zero R] [One R] :
    Matrix ↥S ↥G.edgeSet R :=
  Matrix.of fun (v : ↥S) (e : ↥G.edgeSet) ↦
    {e' : ↥G.edgeSet | v.1 ∈ (e' : Sym2 V)}.indicator (fun _ ↦ (1 : R)) e
theorem loopEdgeAdjMatrix_def (G : SimpleGraph V) (S : Set V) (R : Type*) [Zero R] [One R] :
    loopEdgeAdjMatrix G S R =
      Matrix.of fun (v : ↥S) (e : ↥G.edgeSet) ↦
        {e' : ↥G.edgeSet | v.1 ∈ (e' : Sym2 V)}.indicator (fun _ ↦ (1 : R)) e := rfl
theorem loopEdgeAdjMatrix_apply (G : SimpleGraph V) (S : Set V) (R : Type*) [Zero R] [One R]
    (v : ↥S) (e : ↥G.edgeSet) [Decidable (v.1 ∈ (e : Sym2 V))] :
    loopEdgeAdjMatrix G S R v e = if v.1 ∈ (e : Sym2 V) then 1 else 0 :=
  Set.indicator_apply {e' : ↥G.edgeSet | v.1 ∈ (e' : Sym2 V)} (fun _ ↦ (1 : R)) e
@[simp, grind =] theorem loopEdgeAdjMatrix_apply_of_mem {G : SimpleGraph V} {S : Set V}
    {R : Type*} [Zero R] [One R] {v : ↥S} {e : ↥G.edgeSet} (h : v.1 ∈ (e : Sym2 V)) :
    loopEdgeAdjMatrix G S R v e = 1 := Set.indicator_of_mem h (fun _ ↦ (1 : R))
@[simp, grind =] theorem loopEdgeAdjMatrix_apply_of_notMem {G : SimpleGraph V} {S : Set V}
    {R : Type*} [Zero R] [One R] {v : ↥S} {e : ↥G.edgeSet} (h : v.1 ∉ (e : Sym2 V)) :
    loopEdgeAdjMatrix G S R v e = 0 := Set.indicator_of_notMem h (fun _ ↦ (1 : R))

/-- Block decomposition of the adjacency matrix of `selfLoopLineGraph G S`:
`[[A(L(G)), Mᵀ], [M, I_σ]]`. -/
theorem adjMatrix_selfLoopLineGraph [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.lineGraph.Adj] (S : Set V) (R : Type*) [Zero R] [One R] :
    (selfLoopLineGraph G S).adjMatrix R =
      Matrix.fromBlocks (G.lineGraph.adjMatrix R) (loopEdgeAdjMatrix G S R)ᵀ
        (loopEdgeAdjMatrix G S R) 1 := by
  ext (e₁ | v₁) (e₂ | v₂)
  · by_cases h : G.lineGraph.Adj e₁ e₂ <;> simp [h]
  · by_cases h : v₂.1 ∈ (e₁ : Sym2 V) <;> simp [h]
  · by_cases h : v₁.1 ∈ (e₂ : Sym2 V) <;> simp [h]
  · by_cases h : v₁ = v₂
    · subst h; simp
    · simp [h, Matrix.one_apply_ne h]

/-- The `{0, 1}` vertex-edge incidence matrix `B(G)` indexed by `V × ↥G.edgeSet`. -/
noncomputable def edgeIncMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [One R] :
    Matrix V ↥G.edgeSet R :=
  Matrix.of fun (v : V) (e : ↥G.edgeSet) ↦
    {e' : ↥G.edgeSet | v ∈ (e' : Sym2 V)}.indicator (fun _ ↦ (1 : R)) e
theorem edgeIncMatrix_def (G : SimpleGraph V) (R : Type*) [Zero R] [One R] :
    edgeIncMatrix G R =
      Matrix.of fun (v : V) (e : ↥G.edgeSet) ↦
        {e' : ↥G.edgeSet | v ∈ (e' : Sym2 V)}.indicator (fun _ ↦ (1 : R)) e := rfl
theorem edgeIncMatrix_apply (G : SimpleGraph V) (R : Type*) [Zero R] [One R] (v : V)
    (e : ↥G.edgeSet) [Decidable (v ∈ (e : Sym2 V))] :
    edgeIncMatrix G R v e = if v ∈ (e : Sym2 V) then 1 else 0 :=
  Set.indicator_apply {e' : ↥G.edgeSet | v ∈ (e' : Sym2 V)} (fun _ ↦ (1 : R)) e
@[simp, grind =] theorem edgeIncMatrix_apply_of_mem {G : SimpleGraph V} {R : Type*} [Zero R]
    [One R] {v : V} {e : ↥G.edgeSet} (h : v ∈ (e : Sym2 V)) :
    edgeIncMatrix G R v e = 1 := Set.indicator_of_mem h (fun _ ↦ (1 : R))
@[simp, grind =] theorem edgeIncMatrix_apply_of_notMem {G : SimpleGraph V} {R : Type*} [Zero R]
    [One R] {v : V} {e : ↥G.edgeSet} (h : v ∉ (e : Sym2 V)) :
    edgeIncMatrix G R v e = 0 := Set.indicator_of_notMem h (fun _ ↦ (1 : R))

theorem edgeIncMatrix_eq_submatrix_incMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Zero R] [One R] :
    edgeIncMatrix G R = (G.incMatrix R).submatrix id Subtype.val := by
  ext v e; rw [Matrix.submatrix_apply, id_eq, SimpleGraph.incMatrix_apply']
  have hmem : (e : Sym2 V) ∈ G.incidenceSet v ↔ v ∈ (e : Sym2 V) :=
    ⟨fun h ↦ h.2, fun h ↦ ⟨e.2, h⟩⟩
  by_cases h : v ∈ (e : Sym2 V) <;> simp [h, hmem]

theorem loopEdgeAdjMatrix_eq_submatrix_edgeIncMatrix (G : SimpleGraph V) (S : Set V) (R : Type*)
    [Zero R] [One R] :
    loopEdgeAdjMatrix G S R = (edgeIncMatrix G R).submatrix Subtype.val id := by
  ext v e; by_cases h : v.1 ∈ (e : Sym2 V) <;> simp [h]

theorem reindex_loopEdgeAdjMatrix_univ (G : SimpleGraph V) (R : Type*) [Zero R] [One R] :
    Matrix.reindex (Equiv.Set.univ V) (Equiv.refl ↥G.edgeSet)
      (loopEdgeAdjMatrix G Set.univ R) = edgeIncMatrix G R := by
  ext v e
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : v ∈ (e : Sym2 V) <;> simp [h]

/-- The `{0, 1}` vertex-loop incidence matrix `N` indexed by `V × ↥S`. -/
noncomputable def loopIncMatrix (S : Set V) (R : Type*) [Zero R] [One R] : Matrix V ↥S R :=
  Matrix.of fun (v : V) (u : ↥S) ↦ {w : ↥S | v = w.1}.indicator (fun _ ↦ (1 : R)) u
theorem loopIncMatrix_def (S : Set V) (R : Type*) [Zero R] [One R] :
    loopIncMatrix S R =
      Matrix.of fun (v : V) (u : ↥S) ↦ {w : ↥S | v = w.1}.indicator (fun _ ↦ (1 : R)) u := rfl
theorem loopIncMatrix_apply (S : Set V) (R : Type*) [Zero R] [One R] (v : V) (u : ↥S)
    [Decidable (v = u.1)] :
    loopIncMatrix S R v u = if v = u.1 then 1 else 0 :=
  Set.indicator_apply {w : ↥S | v = w.1} (fun _ ↦ (1 : R)) u
@[simp, grind =] theorem loopIncMatrix_apply_of_eq (S : Set V) (R : Type*) [Zero R] [One R]
    {v : V} {u : ↥S} (h : v = u.1) : loopIncMatrix S R v u = 1 :=
  Set.indicator_of_mem h (fun _ ↦ (1 : R))
@[simp, grind =] theorem loopIncMatrix_apply_of_ne (S : Set V) (R : Type*) [Zero R] [One R]
    {v : V} {u : ↥S} (h : v ≠ u.1) : loopIncMatrix S R v u = 0 :=
  Set.indicator_of_notMem h (fun _ ↦ (1 : R))

/-- Product identities `Nᵀ * B(G) = M`, `Nᵀ * N = I_σ`, and `N * Nᵀ = diag(1_S)`. -/
@[simp] theorem transpose_loopIncMatrix_mul_edgeIncMatrix [Fintype V] (G : SimpleGraph V)
    (S : Set V) (R : Type*) [NonAssocSemiring R] :
    (loopIncMatrix S R)ᵀ * edgeIncMatrix G R = loopEdgeAdjMatrix G S R := by
  ext u e; rw [Matrix.mul_apply, Finset.sum_eq_single u.1]
  · rw [Matrix.transpose_apply, loopIncMatrix_apply_of_eq S R (u := u) rfl, one_mul]
    by_cases h : u.1 ∈ (e : Sym2 V) <;> simp [h]
  · intro v _ hvu; rw [Matrix.transpose_apply, loopIncMatrix_apply_of_ne S R hvu, zero_mul]
  · intro hu; exact absurd (Finset.mem_univ u.1) hu
@[simp] theorem transpose_loopIncMatrix_mul_self [Fintype V] [DecidableEq V] (S : Set V)
    (R : Type*) [NonAssocSemiring R] : (loopIncMatrix S R)ᵀ * loopIncMatrix S R = 1 := by
  ext u₁ u₂; rw [Matrix.mul_apply, Finset.sum_eq_single u₁.1]
  · rw [Matrix.transpose_apply, loopIncMatrix_apply_of_eq S R (u := u₁) rfl, one_mul]
    by_cases h : u₁ = u₂
    · subst h; simp
    · simp [Matrix.one_apply_ne h, loopIncMatrix_apply_of_ne S R (fun hv ↦ h (Subtype.ext hv))]
  · intro v _ hv; rw [Matrix.transpose_apply, loopIncMatrix_apply_of_ne S R hv, zero_mul]
  · intro hu; exact absurd (Finset.mem_univ u₁.1) hu
theorem loopIncMatrix_mul_transpose [DecidableEq V] (S : Set V) [Fintype ↥S] (R : Type*)
    [NonAssocSemiring R] : loopIncMatrix S R * (loopIncMatrix S R)ᵀ =
      Matrix.diagonal (S.indicator fun _ ↦ (1 : R)) := by
  ext v₁ v₂; rw [Matrix.mul_apply]
  by_cases hv₁ : v₁ ∈ S
  · rw [Finset.sum_eq_single ⟨v₁, hv₁⟩]
    · rw [loopIncMatrix_apply_of_eq S R (u := ⟨v₁, hv₁⟩) rfl, one_mul, Matrix.transpose_apply]
      by_cases hv : v₁ = v₂
      · subst hv; simp [hv₁]
      · simp [Matrix.diagonal_apply_ne _ hv,
          loopIncMatrix_apply_of_ne S R (u := ⟨v₁, hv₁⟩) (Ne.symm hv)]
    · intro u _ hu; rw [loopIncMatrix_apply_of_ne S R (fun h ↦ hu (Subtype.ext h.symm)), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_zero fun u _ ↦ by
      have hne : v₁ ≠ u.1 := fun h ↦ hv₁ (h.symm ▸ u.2)
      rw [loopIncMatrix_apply_of_ne S R hne, zero_mul]]
    by_cases hv : v₁ = v₂
    · subst hv; simp [hv₁]
    · simp [Matrix.diagonal_apply_ne _ hv]

/-- The `{0, 1}` incidence matrix `B(G_S) = (B(G) | N)` of `G.withLoops S`, indexed by
`V × (↥G.edgeSet ⊕ ↥S)`. -/
noncomputable def selfLoopIncMatrix (G : SimpleGraph V) (S : Set V) (R : Type*) [Zero R] [One R] :
    Matrix V (↥G.edgeSet ⊕ ↥S) R := Matrix.fromCols (edgeIncMatrix G R) (loopIncMatrix S R)
theorem selfLoopIncMatrix_def (G : SimpleGraph V) (S : Set V) (R : Type*) [Zero R] [One R] :
    selfLoopIncMatrix G S R = Matrix.fromCols (edgeIncMatrix G R) (loopIncMatrix S R) := rfl
@[simp, grind =] theorem selfLoopIncMatrix_apply_inl (G : SimpleGraph V) (S : Set V) (R : Type*)
    [Zero R] [One R] (v : V) (e : ↥G.edgeSet) :
    selfLoopIncMatrix G S R v (.inl e) = edgeIncMatrix G R v e := rfl
@[simp, grind =] theorem selfLoopIncMatrix_apply_inr (G : SimpleGraph V) (S : Set V) (R : Type*)
    [Zero R] [One R] (v : V) (u : ↥S) :
    selfLoopIncMatrix G S R v (.inr u) = loopIncMatrix S R v u := rfl

section SignlessLap
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- The signless Laplacian matrix `Q(G_S) = Q(G) + diag(1_S)` of `G.withLoops S`. -/
noncomputable def selfLoopSignlessLapMatrix (S : Set V) (R : Type*) [AddMonoidWithOne R] :
    Matrix V V R := G.signlessLapMatrix R + Matrix.diagonal (S.indicator fun _ ↦ (1 : R))
theorem selfLoopSignlessLapMatrix_def (S : Set V) (R : Type*) [AddMonoidWithOne R] :
    selfLoopSignlessLapMatrix G S R =
      G.signlessLapMatrix R + Matrix.diagonal (S.indicator fun _ ↦ (1 : R)) := rfl
@[simp, grind =] theorem selfLoopSignlessLapMatrix_apply_eq_of_mem (S : Set V) (R : Type*)
    [AddMonoidWithOne R] {v : V} (hv : v ∈ S) :
    selfLoopSignlessLapMatrix G S R v v = (G.degree v : R) + 1 := by
  simp [selfLoopSignlessLapMatrix_def, hv]
@[simp, grind =] theorem selfLoopSignlessLapMatrix_apply_eq_of_notMem (S : Set V) (R : Type*)
    [AddMonoidWithOne R] {v : V} (hv : v ∉ S) :
    selfLoopSignlessLapMatrix G S R v v = (G.degree v : R) := by
  simp [selfLoopSignlessLapMatrix_def, hv]
@[simp, grind =] theorem selfLoopSignlessLapMatrix_apply_ne (S : Set V) (R : Type*)
    [AddMonoidWithOne R] {u v : V} (h : u ≠ v) :
    selfLoopSignlessLapMatrix G S R u v = if G.Adj u v then 1 else 0 := by
  simp [selfLoopSignlessLapMatrix_def, h]
@[simp] theorem selfLoopSignlessLapMatrix_empty (R : Type*) [AddMonoidWithOne R] :
    selfLoopSignlessLapMatrix G ∅ R = G.signlessLapMatrix R := by
  simp [selfLoopSignlessLapMatrix_def]
theorem isSymm_selfLoopSignlessLapMatrix (S : Set V) (R : Type*) [AddMonoidWithOne R] :
    (selfLoopSignlessLapMatrix G S R).IsSymm :=
  (G.isSymm_signlessLapMatrix R).add (Matrix.isSymm_diagonal _)
theorem isHermitian_selfLoopSignlessLapMatrix_real (S : Set V) :
    (selfLoopSignlessLapMatrix G S ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_selfLoopSignlessLapMatrix G S ℝ
end SignlessLap
end SelfLoopLineGraph

/-! ### 4. Self-Loop Degree, Zagreb Index, Degree Deviation, and Matrix Regularity -/
section DegreeAndMatrixRegularity
section GraphDegrees
variable {V W : Type*} [Fintype V]

/-- The vertex degree `d_{G_S}(v)` in `G.withLoops S`, where each attached self-loop at `v ∈ S`
contributes `2` to the degree (`G.degree v + 2` if `v ∈ S`, and `G.degree v` otherwise). -/
noncomputable def selfLoopDegree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (v : V) :
    ℕ := G.degree v + S.indicator (fun _ ↦ 2) v
theorem selfLoopDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (v : V) :
    selfLoopDegree G S v = G.degree v + S.indicator (fun _ ↦ 2) v := rfl
theorem selfLoopDegree_apply (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (v : V)
    [Decidable (v ∈ S)] : selfLoopDegree G S v = G.degree v + if v ∈ S then 2 else 0 := by
  rw [selfLoopDegree_def, Set.indicator_apply]
@[simp, grind =] theorem selfLoopDegree_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set V} {v : V} (hv : v ∈ S) : selfLoopDegree G S v = G.degree v + 2 := by
  simp [selfLoopDegree_def, hv]
@[simp, grind =] theorem selfLoopDegree_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set V} {v : V} (hv : v ∉ S) : selfLoopDegree G S v = G.degree v := by
  simp [selfLoopDegree_def, hv]
@[grind =] theorem selfLoopDegree_empty (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    selfLoopDegree G ∅ v = G.degree v := by simp
@[grind =] theorem selfLoopDegree_univ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    selfLoopDegree G Set.univ v = G.degree v + 2 := by simp

/-- Handshaking identity for `selfLoopDegree`: `∑ v, d_{G_S}(v) = 2 |E(G)| + 2 |S|`. -/
theorem sum_selfLoopDegree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    ∑ v : V, selfLoopDegree G S v = 2 * G.edgeFinset.card + 2 * S.ncard := by
  classical
  simp only [selfLoopDegree_def, Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges]
  congr 1
  have hsum : ∑ x : V, S.indicator (fun _ ↦ 2) x = ∑ x ∈ Finset.univ.filter (· ∈ S), 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ Set.indicator_apply S (fun _ ↦ 2) x
  have hcard : (Finset.univ.filter (· ∈ S)).card = S.ncard := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, hcard]

/-- The first Zagreb index `M_1(G_S) = ∑ v, d_{G_S}(v)^2` of `G.withLoops S`. -/
noncomputable def selfLoopFirstZagrebIndex (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    ℕ := ∑ v : V, selfLoopDegree G S v ^ 2
theorem selfLoopFirstZagrebIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    selfLoopFirstZagrebIndex G S = ∑ v : V, selfLoopDegree G S v ^ 2 := rfl
@[simp] theorem selfLoopFirstZagrebIndex_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    selfLoopFirstZagrebIndex G ∅ = ∑ v : V, G.degree v ^ 2 := by simp [selfLoopFirstZagrebIndex_def]
@[grind =] theorem cast_selfLoopFirstZagrebIndex_empty (G : SimpleGraph V)
    [DecidableRel G.Adj] : (selfLoopFirstZagrebIndex G ∅ : ℝ) = G.firstZagrebIndex := by
  rw [selfLoopFirstZagrebIndex_empty, G.firstZagrebIndex_eq_sum_degree_sq]; push_cast; rfl

/-- Indicator-sum and `Finset` expansions of `selfLoopFirstZagrebIndex G S` over `ℝ`. -/
theorem cast_selfLoopFirstZagrebIndex_eq_indicator (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) :
    (selfLoopFirstZagrebIndex G S : ℝ) =
      G.firstZagrebIndex + 4 * ∑ v : V, S.indicator (fun u ↦ (G.degree u : ℝ)) v +
        4 * (S.ncard : ℝ) := by
  classical
  rw [selfLoopFirstZagrebIndex_def, G.firstZagrebIndex_eq_sum_degree_sq, Nat.cast_sum]
  have hterm : ∀ v : V, ((selfLoopDegree G S v ^ 2 : ℕ) : ℝ) =
      (G.degree v : ℝ) ^ 2 + 4 * S.indicator (fun u ↦ (G.degree u : ℝ)) v +
        4 * S.indicator (fun _ ↦ (1 : ℝ)) v := fun v ↦ by
    by_cases hv : v ∈ S
    · simp only [selfLoopDegree_of_mem G hv, Set.indicator_of_mem hv]; push_cast; ring
    · simp only [selfLoopDegree_of_notMem G hv, Set.indicator_of_notMem hv]; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs : ∑ x : V, S.indicator (fun _ ↦ (1 : ℝ)) x =
      ∑ x : V, if x ∈ S then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ Set.indicator_apply S _ x
  have hcard : (Finset.univ.filter (· ∈ S)).card = S.ncard := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
  rw [hs, Finset.sum_boole, hcard]

theorem cast_selfLoopFirstZagrebIndex (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [Fintype ↥S] :
    (selfLoopFirstZagrebIndex G S : ℝ) =
      G.firstZagrebIndex + 4 * ∑ v ∈ S.toFinset, (G.degree v : ℝ) + 4 * (S.ncard : ℝ) := by
  classical
  have hsum : ∑ v : V, S.indicator (fun u ↦ (G.degree u : ℝ)) v =
      ∑ v ∈ S.toFinset, (G.degree v : ℝ) := by
    have hsub : S.toFinset = Finset.univ.filter (· ∈ S.toFinset) := by ext v; simp
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ S <;> simp [hv]
  rw [cast_selfLoopFirstZagrebIndex_eq_indicator, hsum]

/-- Nikiforov's total degree deviation `s(G) = ∑ v, |d_G(v) - 2 |E(G)| / |V||` of a finite simple
graph `G`. -/
noncomputable def degreeDeviation (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ v : V, |(G.degree v : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)|
theorem degreeDeviation_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeDeviation G =
      ∑ v : V, |(G.degree v : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)| := rfl
@[simp] theorem degreeDeviation_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeDeviation G = 0 := by simp [degreeDeviation_def]
@[simp] theorem degreeDeviation_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    degreeDeviation (⊥ : SimpleGraph V) = 0 := by simp [degreeDeviation_def]
theorem degreeDeviation_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ degreeDeviation G := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem degreeDeviation_eq_sum_abs_sub_averageDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeDeviation G = ∑ v : V, |(G.degree v : ℝ) - G.averageDegree| := by
  rw [degreeDeviation_def, SimpleGraph.averageDegree_def]
theorem Iso.degreeDeviation_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    degreeDeviation G = degreeDeviation H := by
  rw [degreeDeviation_eq_sum_abs_sub_averageDegree,
    degreeDeviation_eq_sum_abs_sub_averageDegree, e.averageDegree_eq,
    ← e.toEquiv.sum_comp (fun w ↦ |(H.degree w : ℝ) - H.averageDegree|)]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [e.degree_eq v]

/-- Complement invariance of degree deviation: `s(Gᶜ) = s(G)`. -/
@[simp] theorem degreeDeviation_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] : degreeDeviation Gᶜ = degreeDeviation G := by
  rcases isEmpty_or_nonempty V with _ | hNE
  · simp
  · have : Nonempty V := hNE
    set n := Fintype.card V
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hdeg : ∀ v : V, (Gᶜ.degree v : ℝ) = (n : ℝ) - 1 - (G.degree v : ℝ) := fun v ↦ by
      rw [G.degree_compl, Nat.cast_sub (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)),
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hsum_compl :
        2 * (Gᶜ.edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) - 2 * (G.edgeFinset.card : ℝ) := by
      have h1r : (∑ v : V, (Gᶜ.degree v : ℝ)) = 2 * (Gᶜ.edgeFinset.card : ℝ) := by
        exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges
      have h2r : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      rw [← h1r, ← h2r]
      simp_rw [hdeg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [n]; ring
    have havg : 2 * (Gᶜ.edgeFinset.card : ℝ) / (n : ℝ) =
        (n : ℝ) - 1 - 2 * (G.edgeFinset.card : ℝ) / (n : ℝ) := by
      rw [hsum_compl, sub_div, mul_div_cancel_left₀ _ hn_ne]
    rw [degreeDeviation_def, degreeDeviation_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change |(Gᶜ.degree v : ℝ) - 2 * (Gᶜ.edgeFinset.card : ℝ) / (n : ℝ)| =
      |(G.degree v : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (n : ℝ)|
    rw [hdeg v, havg,
      show (n : ℝ) - 1 - (G.degree v : ℝ) - ((n : ℝ) - 1 - 2 * (G.edgeFinset.card : ℝ) / (n : ℝ)) =
        -((G.degree v : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (n : ℝ)) by ring, abs_neg]

/-- `degreeDeviation G = 0` if and only if `G` is regular. -/
theorem degreeDeviation_eq_zero_iff_isRegular (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeDeviation G = 0 ↔ G.IsRegular := by
  rcases isEmpty_or_nonempty V with _ | hNE
  · exact ⟨fun _ ↦ ⟨0, fun v ↦ isEmptyElim v⟩, fun _ ↦ degreeDeviation_isEmpty G⟩
  · have : Nonempty V := hNE; obtain ⟨v₀⟩ := hNE
    refine ⟨fun h0 ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp h0
      have heq : ∀ v : V,
          (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := fun v ↦
        sub_eq_zero.mp (abs_eq_zero.mp (hall v (Finset.mem_univ v)))
      exact ⟨G.degree v₀, fun v ↦ Nat.cast_injective (R := ℝ) ((heq v).trans (heq v₀).symm)⟩
    · have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h2m : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
        have hsr : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        rw [← hsr]; simp [hd.degree_eq, nsmul_eq_mul]
      rw [degreeDeviation_def]; refine Finset.sum_congr rfl (fun _ _ ↦ rfl) |>.trans ?_
      exact Finset.sum_eq_zero fun v _ ↦ by
        rw [hd.degree_eq v, h2m, mul_div_cancel_left₀ _ hn_ne, sub_self, abs_zero]

end GraphDegrees

section MatrixRegularity
variable {m n R : Type*} [AddCommMonoid R]

/-- A matrix `A : Matrix m n R` is **row-regular** if all its row sums are equal. -/
def IsRowRegularMatrix [Fintype n] (A : Matrix m n R) : Prop := ∃ r : R, ∀ i : m, ∑ j : n, A i j = r
theorem isRowRegularMatrix_def [Fintype n] (A : Matrix m n R) :
    IsRowRegularMatrix A = ∃ r : R, ∀ i : m, ∑ j : n, A i j = r := rfl
@[simp, grind =] theorem isRowRegularMatrix_iff [Fintype n] {A : Matrix m n R} :
    IsRowRegularMatrix A ↔ ∃ r : R, ∀ i : m, ∑ j : n, A i j = r := Iff.rfl
theorem isRowRegularMatrix_iff_exists_hasConstRowSum [Fintype n] {A : Matrix m n R} :
    IsRowRegularMatrix A ↔ ∃ r : R, A.HasConstRowSum r := Iff.rfl

/-- A matrix `A : Matrix m n R` is **column-regular** if all its column sums are equal. -/
def IsColRegularMatrix [Fintype m] (A : Matrix m n R) : Prop := ∃ c : R, ∀ j : n, ∑ i : m, A i j = c
theorem isColRegularMatrix_def [Fintype m] (A : Matrix m n R) :
    IsColRegularMatrix A = ∃ c : R, ∀ j : n, ∑ i : m, A i j = c := rfl
@[simp, grind =] theorem isColRegularMatrix_iff [Fintype m] {A : Matrix m n R} :
    IsColRegularMatrix A ↔ ∃ c : R, ∀ j : n, ∑ i : m, A i j = c := Iff.rfl
theorem isColRegularMatrix_transpose [Fintype n] (A : Matrix m n R) :
    IsColRegularMatrix Aᵀ ↔ IsRowRegularMatrix A := Iff.rfl
theorem isRowRegularMatrix_transpose [Fintype m] (A : Matrix m n R) :
    IsRowRegularMatrix Aᵀ ↔ IsColRegularMatrix A := Iff.rfl

/-- A square matrix `A : Matrix n n R` is **regular** if it is both row-regular and column-regular.
-/
def IsRegularMatrix [Fintype n] (A : Matrix n n R) : Prop :=
  IsRowRegularMatrix A ∧ IsColRegularMatrix A
theorem isRegularMatrix_def [Fintype n] (A : Matrix n n R) :
    IsRegularMatrix A = (IsRowRegularMatrix A ∧ IsColRegularMatrix A) := rfl
@[simp, grind =] theorem isRegularMatrix_iff [Fintype n] {A : Matrix n n R} :
    IsRegularMatrix A ↔ IsRowRegularMatrix A ∧ IsColRegularMatrix A := Iff.rfl
theorem isRegularMatrix_iff_of_isSymm [Fintype n] {A : Matrix n n R} (hA : A.IsSymm) :
    IsRegularMatrix A ↔ IsRowRegularMatrix A :=
  ⟨And.left, fun hrow ↦ ⟨hrow, by rwa [← isRowRegularMatrix_transpose, hA.eq]⟩⟩

/-- A square matrix `A : Matrix n n R` is **row-semiregular** if up to a bijection
`σ : Fin k ⊕ Fin l ≃ n` with `0 < k` and `0 < l`, `A` has off-diagonal block form
`Matrix.fromBlocks 0 B C 0` with both `B` and `C` row-regular. -/
def IsRowSemiregularMatrix (A : Matrix n n R) : Prop :=
  ∃ (k l : ℕ) (σ : Fin k ⊕ Fin l ≃ n) (B : Matrix (Fin k) (Fin l) R)
    (C : Matrix (Fin l) (Fin k) R),
    0 < k ∧ 0 < l ∧ IsRowRegularMatrix B ∧ IsRowRegularMatrix C ∧
      A.submatrix σ σ = Matrix.fromBlocks 0 B C 0
theorem isRowSemiregularMatrix_def (A : Matrix n n R) :
    IsRowSemiregularMatrix A =
      ∃ (k l : ℕ) (σ : Fin k ⊕ Fin l ≃ n) (B : Matrix (Fin k) (Fin l) R)
        (C : Matrix (Fin l) (Fin k) R),
        0 < k ∧ 0 < l ∧ IsRowRegularMatrix B ∧ IsRowRegularMatrix C ∧
          A.submatrix σ σ = Matrix.fromBlocks 0 B C 0 := rfl
@[grind =] theorem isRowSemiregularMatrix_iff {A : Matrix n n R} :
    IsRowSemiregularMatrix A ↔
      ∃ (k l : ℕ) (σ : Fin k ⊕ Fin l ≃ n) (B : Matrix (Fin k) (Fin l) R)
        (C : Matrix (Fin l) (Fin k) R),
        0 < k ∧ 0 < l ∧ IsRowRegularMatrix B ∧ IsRowRegularMatrix C ∧
          A.submatrix σ σ = Matrix.fromBlocks 0 B C 0 := Iff.rfl

theorem isRowSemiregularMatrix_fin_iff {p : ℕ} {A : Matrix (Fin p) (Fin p) R} :
    IsRowSemiregularMatrix A ↔
      ∃ (k l : ℕ) (e : k + l = p) (P : Equiv.Perm (Fin p)) (B : Matrix (Fin k) (Fin l) R)
        (C : Matrix (Fin l) (Fin k) R),
        0 < k ∧ 0 < l ∧ IsRowRegularMatrix B ∧ IsRowRegularMatrix C ∧
          A.submatrix (P ∘ finCongr e ∘ finSumFinEquiv) (P ∘ finCongr e ∘ finSumFinEquiv) =
            Matrix.fromBlocks 0 B C 0 := by
  constructor
  · rintro ⟨k, l, σ, B, C, hk, hl, hB, hC, hsub⟩
    have e : k + l = p := by simpa using Fintype.card_congr σ
    let φ : Fin k ⊕ Fin l ≃ Fin p := finSumFinEquiv.trans (finCongr e)
    let P : Equiv.Perm (Fin p) := φ.symm.trans σ
    have hcomp : (P ∘ finCongr e ∘ finSumFinEquiv : Fin k ⊕ Fin l → Fin p) = σ := by
      ext x; simp [P, φ]
    exact ⟨k, l, e, P, B, C, hk, hl, hB, hC, hcomp.symm ▸ hsub⟩
  · rintro ⟨k, l, e, P, B, C, hk, hl, hB, hC, hsub⟩
    exact ⟨k, l, finSumFinEquiv.trans ((finCongr e).trans P), B, C, hk, hl, hB, hC, hsub⟩

/-- Set-bipartition characterization of `IsRowSemiregularMatrix` via nonempty complementary sets
`(U, Uᶜ)`. -/
theorem isRowSemiregularMatrix_iff_exists_set [Fintype n] {A : Matrix n n R} :
    IsRowSemiregularMatrix A ↔
      ∃ U : Set n, U.Nonempty ∧ Uᶜ.Nonempty ∧
        (∀ i ∈ U, ∀ j ∈ U, A i j = 0) ∧
        (∀ i ∈ Uᶜ, ∀ j ∈ Uᶜ, A i j = 0) ∧
        (∃ r₁ : R, ∀ i ∈ U, ∑ j : n, A i j = r₁) ∧
        (∃ r₂ : R, ∀ i ∈ Uᶜ, ∑ j : n, A i j = r₂) := by
  classical
  constructor
  · rintro ⟨k, l, σ, B, C, hk, hl, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, hsub⟩
    let U : Set n := Set.range (fun x : Fin k ↦ σ (.inl x))
    have hU_mem : ∀ z : Fin k ⊕ Fin l, σ z ∈ U ↔ ∃ x : Fin k, z = .inl x := fun z ↦ by
      simp [U, σ.injective.eq_iff, eq_comm]
    have hUc_mem : ∀ z : Fin k ⊕ Fin l, σ z ∈ Uᶜ ↔ ∃ y : Fin l, z = .inr y := fun z ↦ by
      rw [Set.mem_compl_iff, hU_mem]; cases z <;> simp
    have hA_entry : ∀ z₁ z₂ : Fin k ⊕ Fin l,
        A (σ z₁) (σ z₂) = (Matrix.fromBlocks 0 B C 0) z₁ z₂ := fun z₁ z₂ ↦ by
      simpa [Matrix.submatrix_apply] using congrFun (congrFun hsub z₁) z₂
    refine ⟨U, ⟨σ (.inl ⟨0, hk⟩), ⟨⟨0, hk⟩, rfl⟩⟩,
      ⟨σ (.inr ⟨0, hl⟩), (hUc_mem (.inr ⟨0, hl⟩)).mpr ⟨⟨0, hl⟩, rfl⟩⟩, ?_, ?_,
      ⟨r₁, ?_⟩, ⟨r₂, ?_⟩⟩
    · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩; rw [hA_entry]; rfl
    · intro i hi j hj
      obtain ⟨z₁, rfl⟩ := σ.surjective i; obtain ⟨z₂, rfl⟩ := σ.surjective j
      obtain ⟨y₁, rfl⟩ := (hUc_mem z₁).mp hi; obtain ⟨y₂, rfl⟩ := (hUc_mem z₂).mp hj
      rw [hA_entry]; rfl
    · rintro _ ⟨x, rfl⟩; rw [← σ.sum_comp]
      simp_rw [hA_entry, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Finset.sum_const_zero, zero_add, hr₁ x]
    · intro i hi; obtain ⟨z, rfl⟩ := σ.surjective i; obtain ⟨y, rfl⟩ := (hUc_mem z).mp hi
      rw [← σ.sum_comp]
      simp_rw [hA_entry, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Finset.sum_const_zero, add_zero, hr₂ y]
  · rintro ⟨U, hU, hUc, hUU, hUcUc, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
    let k := Fintype.card ↥U; let l := Fintype.card ↥Uᶜ
    have hk : 0 < k := Fintype.card_pos_iff.mpr hU.to_subtype
    have hl : 0 < l := Fintype.card_pos_iff.mpr hUc.to_subtype
    let eU : Fin k ≃ ↥U := (Fintype.equivFin ↥U).symm
    let eUc : Fin l ≃ ↥Uᶜ := (Fintype.equivFin ↥Uᶜ).symm
    let σ : Fin k ⊕ Fin l ≃ n := (Equiv.sumCongr eU eUc).trans (Equiv.Set.sumCompl U)
    let B : Matrix (Fin k) (Fin l) R := Matrix.of fun x y ↦ A (eU x).1 (eUc y).1
    let C : Matrix (Fin l) (Fin k) R := Matrix.of fun y x ↦ A (eUc y).1 (eU x).1
    refine ⟨k, l, σ, B, C, hk, hl, ⟨r₁, fun x ↦ ?_⟩, ⟨r₂, fun y ↦ ?_⟩, ?_⟩
    · have htot := hr₁ (eU x).1 (eU x).2
      rw [← σ.sum_comp, Fintype.sum_sum_type] at htot
      have hzero : ∑ x' : Fin k, A (eU x).1 (σ (.inl x')) = 0 :=
        Finset.sum_eq_zero fun x' _ ↦ hUU _ (eU x).2 _ (eU x').2
      rw [hzero, zero_add] at htot; exact htot
    · have htot := hr₂ (eUc y).1 (eUc y).2
      rw [← σ.sum_comp, Fintype.sum_sum_type] at htot
      have hzero : ∑ y' : Fin l, A (eUc y).1 (σ (.inr y')) = 0 :=
        Finset.sum_eq_zero fun y' _ ↦ hUcUc _ (eUc y).2 _ (eUc y').2
      rw [hzero, add_zero] at htot; exact htot
    · ext (x₁ | y₁) (x₂ | y₂); exacts [hUU _ (eU x₁).2 _ (eU x₂).2, rfl, rfl,
        hUcUc _ (eUc y₁).2 _ (eUc y₂).2]

/-- A square matrix `A : Matrix n n R` is **column-semiregular** if up to a bijection
`σ : Fin k ⊕ Fin l ≃ n` with `0 < k` and `0 < l`, `A` has off-diagonal block form
`Matrix.fromBlocks 0 B C 0` with both `B` and `C` column-regular. -/
def IsColSemiregularMatrix (A : Matrix n n R) : Prop :=
  ∃ (k l : ℕ) (σ : Fin k ⊕ Fin l ≃ n) (B : Matrix (Fin k) (Fin l) R)
    (C : Matrix (Fin l) (Fin k) R),
    0 < k ∧ 0 < l ∧ IsColRegularMatrix B ∧ IsColRegularMatrix C ∧
      A.submatrix σ σ = Matrix.fromBlocks 0 B C 0
theorem isColSemiregularMatrix_def (A : Matrix n n R) :
    IsColSemiregularMatrix A =
      ∃ (k l : ℕ) (σ : Fin k ⊕ Fin l ≃ n) (B : Matrix (Fin k) (Fin l) R)
        (C : Matrix (Fin l) (Fin k) R),
        0 < k ∧ 0 < l ∧ IsColRegularMatrix B ∧ IsColRegularMatrix C ∧
          A.submatrix σ σ = Matrix.fromBlocks 0 B C 0 := rfl
@[grind =] theorem isColSemiregularMatrix_iff {A : Matrix n n R} :
    IsColSemiregularMatrix A ↔
      ∃ (k l : ℕ) (σ : Fin k ⊕ Fin l ≃ n) (B : Matrix (Fin k) (Fin l) R)
        (C : Matrix (Fin l) (Fin k) R),
        0 < k ∧ 0 < l ∧ IsColRegularMatrix B ∧ IsColRegularMatrix C ∧
          A.submatrix σ σ = Matrix.fromBlocks 0 B C 0 := Iff.rfl
@[simp] theorem isColSemiregularMatrix_iff_isRowSemiregularMatrix_transpose
    (A : Matrix n n R) : IsColSemiregularMatrix A ↔ IsRowSemiregularMatrix Aᵀ :=
  ⟨fun ⟨k, l, σ, B, C, hk, hl, hB, hC, hsub⟩ ↦ ⟨k, l, σ, Cᵀ, Bᵀ, hk, hl, hC, hB,
    by simpa [Matrix.fromBlocks_transpose] using congrArg Matrix.transpose hsub⟩,
   fun ⟨k, l, σ, B, C, hk, hl, hB, hC, hsub⟩ ↦ ⟨k, l, σ, Cᵀ, Bᵀ, hk, hl, hC, hB,
    by simpa [Matrix.fromBlocks_transpose] using congrArg Matrix.transpose hsub⟩⟩

/-- A square matrix `A : Matrix n n R` is **semiregular** if it is both row-semiregular and
column-semiregular. -/
def IsSemiregularMatrix (A : Matrix n n R) : Prop :=
  IsRowSemiregularMatrix A ∧ IsColSemiregularMatrix A
theorem isSemiregularMatrix_def (A : Matrix n n R) :
    IsSemiregularMatrix A = (IsRowSemiregularMatrix A ∧ IsColSemiregularMatrix A) := rfl
@[simp, grind =] theorem isSemiregularMatrix_iff {A : Matrix n n R} :
    IsSemiregularMatrix A ↔ IsRowSemiregularMatrix A ∧ IsColSemiregularMatrix A := Iff.rfl
theorem isSemiregularMatrix_iff_of_isSymm {A : Matrix n n R} (hA : A.IsSymm) :
    IsSemiregularMatrix A ↔ IsRowSemiregularMatrix A :=
  ⟨And.left, fun hrow ↦
    ⟨hrow, by rwa [isColSemiregularMatrix_iff_isRowSemiregularMatrix_transpose, hA.eq]⟩⟩

theorem IsRowSemiregularMatrix.trace_eq_zero [Fintype n] {A : Matrix n n R}
    (hA : IsRowSemiregularMatrix A) : A.trace = 0 := by
  obtain ⟨k, l, σ, B, C, -, -, -, -, hsub⟩ := hA
  rw [Matrix.trace, ← σ.sum_comp]
  have hdiag : ∀ x : Fin k ⊕ Fin l, A (σ x) (σ x) = (Matrix.fromBlocks 0 B C 0) x x := fun x ↦ by
    simpa [Matrix.submatrix_apply] using congrFun (congrFun hsub x) x
  simp [hdiag, Fintype.sum_sum_type]
theorem IsColSemiregularMatrix.trace_eq_zero [Fintype n] {A : Matrix n n R}
    (hA : IsColSemiregularMatrix A) : A.trace = 0 := by
  rw [← Matrix.trace_transpose]
  exact ((isColSemiregularMatrix_iff_isRowSemiregularMatrix_transpose A).mp hA).trace_eq_zero
theorem IsSemiregularMatrix.trace_eq_zero [Fintype n] {A : Matrix n n R}
    (hA : IsSemiregularMatrix A) : A.trace = 0 := hA.1.trace_eq_zero

end MatrixRegularity
end DegreeAndMatrixRegularity

/-! ### 5. Foundational Spectral Inequalities, Moments, and Complete Self-Loop Spectrum -/

section FoundationalSpectral

/-- **Courant–Weyl upper inequality**: for `n × n` Hermitian matrices `A, B` and `j ≤ i`,
`λ_i(A + B) ≤ λ_j(A) + λ_{i - j}(B)` in zero-based nonincreasing indexing. -/
theorem weyl_eigenvalues₀_add_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card ι)} (hji : j ≤ i) :
    (hA.add hB).eigenvalues₀ i ≤
      hA.eigenvalues₀ j + hB.eigenvalues₀ ⟨i.1 - j.1, by omega⟩ :=
  hA.eigenvalues₀_add_le hB (k := i) (i := j) (j := ⟨i.1 - j.1, by omega⟩) (by simp; omega)

/-- **Courant–Weyl lower inequality**: for `n × n` Hermitian matrices `A, B` and `i ≤ j`,
`λ_j(A) + λ_{i + n - 1 - j}(B) ≤ λ_i(A + B)` in zero-based nonincreasing indexing. -/
theorem weyl_le_eigenvalues₀_add {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card ι)} (hij : i ≤ j) :
    hA.eigenvalues₀ j + hB.eigenvalues₀ ⟨i.1 + Fintype.card ι - 1 - j.1, by omega⟩ ≤
      (hA.add hB).eigenvalues₀ i :=
  hA.le_eigenvalues₀_add hB (k := i) (i := j)
    (j := ⟨i.1 + Fintype.card ι - 1 - j.1, by omega⟩) (by simp; omega)

private lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl

/-- **Cauchy interlacing for embedded looped subgraphs**: for any finite looped graph `L` on `V`
and embedding `f : W ↪ V`, the sorted eigenvalues of `loopedComap L f` interlace those of `L`. -/
theorem interlacing_submatrix_loopedGraph {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (L : LoopedGraph V) (f : W ↪ V) (i : Fin (Fintype.card W)) :
    L.adjEigenvalues
        ⟨Fintype.card V - Fintype.card W + i.1,
          by have := Fintype.card_le_of_embedding f; omega⟩ ≤
      (loopedComap L f).adjEigenvalues i ∧
    (loopedComap L f).adjEigenvalues i ≤
      L.adjEigenvalues ⟨i.1, lt_of_lt_of_le i.2 (Fintype.card_le_of_embedding f)⟩ := by
  have heq : (loopedComap L f).adjEigenvalues =
      (L.isHermitian_adjMatrix_real.submatrix f).eigenvalues₀ :=
    eigenvalues₀_congr (loopedComap L f).isHermitian_adjMatrix_real
      (L.isHermitian_adjMatrix_real.submatrix f) (adjMatrix_loopedComap L f ℝ)
  rw [heq, LoopedGraph.adjEigenvalues_def]
  refine ⟨?_, L.isHermitian_adjMatrix_real.eigenvalues₀_submatrix_le f i⟩
  have hlow := L.isHermitian_adjMatrix_real.eigenvalues₀_le_eigenvalues₀_submatrix f i
  have hidx :
      Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        (i.addNat (Fintype.card V - Fintype.card W)) =
      ⟨Fintype.card V - Fintype.card W + i.1,
        by have := Fintype.card_le_of_embedding f; omega⟩ := by ext; simp; omega
  rwa [hidx] at hlow

private def setSubtypeEmb {V : Type*} (S : Set V) : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩

/-- **Cauchy interlacing for induced looped subgraphs**. -/
theorem interlacing_induce_loopedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (L : LoopedGraph V) (S : Set V) [Fintype ↥S] (i : Fin (Fintype.card ↥S)) :
    L.adjEigenvalues
        ⟨Fintype.card V - Fintype.card ↥S + i.1,
          by have := Fintype.card_le_of_embedding (setSubtypeEmb S); omega⟩ ≤
      (loopedInduce L S).adjEigenvalues i ∧
    (loopedInduce L S).adjEigenvalues i ≤
      L.adjEigenvalues
        ⟨i.1, by have := Fintype.card_le_of_embedding (setSubtypeEmb S); omega⟩ :=
  interlacing_submatrix_loopedGraph L (setSubtypeEmb S) i

/-- **Cauchy interlacing for induced simple subgraphs**. -/
theorem interlacing_induce_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype ↥S]
    [DecidableRel (G.induce S).Adj] (i : Fin (Fintype.card ↥S)) :
    G.adjEigenvalues
        ⟨Fintype.card V - Fintype.card ↥S + i.1,
          by have := Fintype.card_le_of_embedding (setSubtypeEmb S); omega⟩ ≤
      (G.induce S).adjEigenvalues i ∧
    (G.induce S).adjEigenvalues i ≤
      G.adjEigenvalues ⟨i.1, by have := Fintype.card_le_of_embedding (setSubtypeEmb S); omega⟩ := by
  have hG : G.toLoopedGraph.adjEigenvalues = G.adjEigenvalues := by
    rw [LoopedGraph.adjEigenvalues_def, SimpleGraph.adjEigenvalues_def]
    exact eigenvalues₀_congr G.toLoopedGraph.isHermitian_adjMatrix_real G.isHermitian_adjMatrix_real
      (G.adjMatrix_toLoopedGraph ℝ)
  have hGS : (loopedInduce G.toLoopedGraph S).adjEigenvalues = (G.induce S).adjEigenvalues := by
    rw [loopedInduce_toLoopedGraph, LoopedGraph.adjEigenvalues_def, SimpleGraph.adjEigenvalues_def]
    exact eigenvalues₀_congr (G.induce S).toLoopedGraph.isHermitian_adjMatrix_real
      (G.induce S).isHermitian_adjMatrix_real ((G.induce S).adjMatrix_toLoopedGraph ℝ)
  have hint := interlacing_induce_loopedGraph G.toLoopedGraph S i
  rwa [hG, hGS] at hint

/-- **First spectral moment of a self-loop graph**: `∑ i, λ_i(G_S) = |S|`. -/
theorem sum_adjEigenvalues_withLoops {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Set V) : ∑ i : Fin (Fintype.card V), (G.withLoops S).adjEigenvalues i = (S.ncard : ℝ) := by
  simpa using (G.withLoops S).sum_adjEigenvalues_eq_ncard_loopSet

private lemma trace_sq_eq_sum_sq_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i ^ 2 := by
  let U := hA.eigenvectorUnitary
  let D : Matrix V V ℝ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hspec : A = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U D := hA.spectral_theorem
  have hAA : A * A = (U : Matrix V V ℝ) * (D * D) * star (U : Matrix V V ℝ) := by
    calc
      A * A = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U D *
          Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U D := by rw [← hspec]
      _ = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U (D * D) := (map_mul _ D D).symm
      _ = (U : Matrix V V ℝ) * (D * D) * star (U : Matrix V V ℝ) :=
          Unitary.conjStarAlgAut_apply U (D * D)
  have htr : (A * A).trace = (D * D).trace := by
    rw [hAA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hDD : (D * D).trace = ∑ v : V, hA.eigenvalues v ^ 2 := by
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
  rw [htr, hDD]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    (fun v ↦ hA.eigenvalues v ^ 2) (fun i ↦ hA.eigenvalues₀ i ^ 2) fun v ↦ rfl

/-- **Second spectral moment of a looped graph**:
`∑ i, λ_i(L)^2 = 2 |E(L.toSimpleGraph)| + |L.loopSet|`. -/
theorem sum_sq_adjEigenvalues_loopedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (L : LoopedGraph V) [DecidableRel L.toSimpleGraph.Adj] :
    ∑ i : Fin (Fintype.card V), L.adjEigenvalues i ^ 2 =
      2 * (L.toSimpleGraph.edgeFinset.card : ℝ) + (L.loopSet.ncard : ℝ) := by
  classical
  rw [LoopedGraph.adjEigenvalues_def, ← trace_sq_eq_sum_sq_eigenvalues₀]
  have htr : (L.adjMatrix ℝ * L.adjMatrix ℝ).trace = ∑ u : V, ∑ v : V, L.adjMatrix ℝ u v := by
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : L.Adj u v
    · simp [h, L.adj_symm h]
    · simp [h, show ¬ L.Adj v u from fun hvu ↦ h (L.adj_symm hvu)]
  have hsplit : L.adjMatrix ℝ =
      Matrix.diagonal (L.loopSet.indicator fun _ ↦ (1 : ℝ)) + L.toSimpleGraph.adjMatrix ℝ := by
    simpa [L.toSimpleGraph_withLoops_loopSet] using
      L.toSimpleGraph.adjMatrix_withLoops L.loopSet ℝ
  rw [htr, hsplit]; simp only [Matrix.add_apply, Finset.sum_add_distrib]
  have hloop : ∑ u : V, ∑ v : V,
      Matrix.diagonal (L.loopSet.indicator fun _ ↦ (1 : ℝ)) u v = (L.loopSet.ncard : ℝ) := by
    have hdiag : ∀ u : V, ∑ v : V, Matrix.diagonal (L.loopSet.indicator fun _ ↦ (1 : ℝ)) u v =
        if u ∈ L.loopSet then (1 : ℝ) else 0 := fun u ↦ by
      rw [Finset.sum_eq_single u]
      · by_cases hu : u ∈ L.loopSet <;> simp [hu]
      · intro v _ hvu; exact Matrix.diagonal_apply_ne _ hvu.symm
      · intro hu; exact absurd (Finset.mem_univ u) hu
    simp_rw [hdiag, Finset.sum_boole, Set.ncard_eq_toFinset_card']; congr 2; ext u; simp
  have hedge : ∑ u : V, ∑ v : V, L.toSimpleGraph.adjMatrix ℝ u v =
      2 * (L.toSimpleGraph.edgeFinset.card : ℝ) := by
    have hrow : ∀ u : V, ∑ v : V, L.toSimpleGraph.adjMatrix ℝ u v =
        (L.toSimpleGraph.degree u : ℝ) := fun u ↦ by
      simpa [Matrix.mulVec, dotProduct] using
        L.toSimpleGraph.adjMatrix_mulVec_const_apply (a := (1 : ℝ)) (v := u)
    simp_rw [hrow]; exact_mod_cast L.toSimpleGraph.sum_degrees_eq_twice_card_edges
  linarith

/-- **Second spectral moment of a self-loop graph**: `∑ i, λ_i(G_S)^2 = 2 |E(G)| + |S|`. -/
theorem sum_sq_adjEigenvalues_withLoops {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    ∑ i : Fin (Fintype.card V), (G.withLoops S).adjEigenvalues i ^ 2 =
      2 * (G.edgeFinset.card : ℝ) + (S.ncard : ℝ) := by
  classical
  have h := sum_sq_adjEigenvalues_loopedGraph (G.withLoops S)
  have hfin : (G.withLoops S).toSimpleGraph.edgeFinset = G.edgeFinset := by
    ext e; simp [SimpleGraph.mem_edgeFinset]
  rw [h, hfin, G.loopSet_withLoops]

theorem sum_sq_adjEigenvalues_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
  have hG : G.toLoopedGraph.adjEigenvalues = G.adjEigenvalues := by
    rw [LoopedGraph.adjEigenvalues_def, SimpleGraph.adjEigenvalues_def]
    exact eigenvalues₀_congr G.toLoopedGraph.isHermitian_adjMatrix_real G.isHermitian_adjMatrix_real
      (G.adjMatrix_toLoopedGraph ℝ)
  have h0 := sum_sq_adjEigenvalues_withLoops G ∅
  rw [← G.toLoopedGraph_def, hG] at h0; simpa using h0

/-! #### Complete Self-Loop Graph Spectrum -/

/-- The positive quadratic eigenvalue `((n - 1) + √((n - 1)^2 + 4 σ)) / 2` of `(K_n)_S` with
`|S| = σ`. -/
noncomputable def completeLoopedPosEig (n σ : ℕ) : ℝ :=
  ((n : ℝ) - 1 + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (σ : ℝ))) / 2
theorem completeLoopedPosEig_def (n σ : ℕ) :
    completeLoopedPosEig n σ =
      ((n : ℝ) - 1 + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (σ : ℝ))) / 2 := rfl
/-- The negative quadratic eigenvalue `((n - 1) - √((n - 1)^2 + 4 σ)) / 2` of `(K_n)_S` with
`|S| = σ`. -/
noncomputable def completeLoopedNegEig (n σ : ℕ) : ℝ :=
  ((n : ℝ) - 1 - Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (σ : ℝ))) / 2
theorem completeLoopedNegEig_def (n σ : ℕ) :
    completeLoopedNegEig n σ =
      ((n : ℝ) - 1 - Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (σ : ℝ))) / 2 := rfl
theorem completeLoopedPosEig_add_negEig (n σ : ℕ) :
    completeLoopedPosEig n σ + completeLoopedNegEig n σ = (n : ℝ) - 1 := by
  rw [completeLoopedPosEig_def, completeLoopedNegEig_def]; ring

theorem completeLoopedPosEig_pos {n σ : ℕ} (hn : 1 ≤ n) (hσ : 0 < σ) :
    0 < completeLoopedPosEig n σ := by
  rw [completeLoopedPosEig_def]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
  have hrad : 0 < ((n : ℝ) - 1) ^ 2 + 4 * (σ : ℝ) := by
    have : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr hσ; positivity
  linarith [Real.sqrt_pos.mpr hrad]

theorem completeLoopedNegEig_neg {n σ : ℕ} (hn : 1 ≤ n) (hσ : 0 < σ) :
    completeLoopedNegEig n σ < 0 := by
  rw [completeLoopedNegEig_def]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
  have hlt : (n : ℝ) - 1 < Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (σ : ℝ)) := by
    conv_lhs => rw [← Real.sqrt_sq hn1]
    apply Real.sqrt_lt_sqrt (sq_nonneg _)
    have : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr hσ; linarith
  linarith

theorem neg_one_lt_completeLoopedNegEig {n σ : ℕ} (hσn : σ < n) :
    -1 < completeLoopedNegEig n σ := by
  rw [completeLoopedNegEig_def]
  have hlt : Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (σ : ℝ)) < (n : ℝ) + 1 := by
    have hn1_pos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    conv_rhs => rw [← Real.sqrt_sq hn1_pos]
    apply Real.sqrt_lt_sqrt (by positivity)
    have hcast : (σ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hσn; nlinarith
  linarith

private lemma charpoly_sub_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) : (M - 1).charpoly = M.charpoly.comp (Polynomial.X + 1) := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)
  have hcm : (M - 1).charmatrix = M.charmatrix.map φ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [φ, Matrix.charmatrix_apply_eq]; ring
    · simp [φ, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.one_apply_ne hij]
  rw [Matrix.charpoly, hcm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.charpoly]; rfl

private lemma charpoly_allOnes_real {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (Matrix.allOnes ι ι ℝ).charpoly =
      (Polynomial.X - Polynomial.C (Fintype.card ι : ℝ)) * Polynomial.X ^ (Fintype.card ι - 1) := by
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  rw [Matrix.allOnes_eq_vecMulVec, Matrix.charpoly_vecMulVec]
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, mul_one, nsmul_eq_mul,
    Polynomial.smul_eq_C_mul]
  conv_lhs => enter [1]; rw [← Nat.sub_add_cancel h1, pow_succ]
  ring

private lemma roots_charpoly_allOnes_real {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (Matrix.allOnes ι ι ℝ).charpoly.roots =
      {(Fintype.card ι : ℝ)} + Multiset.replicate (Fintype.card ι - 1) 0 := by
  rw [charpoly_allOnes_real,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (pow_ne_zero _ Polynomial.X_ne_zero)),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton]

private lemma charpoly_allOnes_sub_one_real {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (Matrix.allOnes ι ι ℝ - 1).charpoly =
      (Polynomial.X - Polynomial.C ((Fintype.card ι : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (Fintype.card ι - 1) := by
  rw [charpoly_sub_one, charpoly_allOnes_real, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  congr 1; · (ext; simp; ring)
  · (congr 1; ext; simp)

private lemma roots_charpoly_allOnes_sub_one_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    (Matrix.allOnes ι ι ℝ - 1).charpoly.roots =
      {(Fintype.card ι : ℝ) - 1} + Multiset.replicate (Fintype.card ι - 1) (-1) := by
  rw [charpoly_allOnes_sub_one_real,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton]

private lemma adjEigenvalues_eq_of_antitone_of_roots {V : Type*} [Fintype V] [DecidableEq V]
    {L : LoopedGraph V} {f : Fin (Fintype.card V) → ℝ} (hf : Antitone f)
    (hroots : ((L.adjMatrix ℝ).charpoly).roots = Multiset.map f Finset.univ.val) :
    L.adjEigenvalues = f := by
  have hsortL : (((L.adjMatrix ℝ).charpoly).roots).sort (· ≥ ·) = List.ofFn L.adjEigenvalues := by
    simpa [LoopedGraph.adjEigenvalues_def] using
      L.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
  have hval : Multiset.map f Finset.univ.val = (List.ofFn f : Multiset ℝ) := by
    rw [Fin.univ_val_map]
  have hsortf : ((List.ofFn f : Multiset ℝ)).sort (· ≥ ·) = List.ofFn f := by
    rw [Multiset.coe_sort]; apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hf.sortedGE_ofFn
  rw [hroots, hval, hsortf] at hsortL; exact List.ofFn_inj.mp hsortL.symm

private lemma multiset_map_Ico_const (a b : ℕ) {g : ℕ → ℝ} {c : ℝ}
    (hg : ∀ k ∈ Finset.Ico a b, g k = c) :
    (Finset.Ico a b).val.map g = Multiset.replicate (b - a) c := by
  rw [Multiset.map_congr rfl hg]; simp

private lemma fin_univ_val_map_eq_Ico (n : ℕ) (g : ℕ → ℝ) :
    Multiset.map (fun i : Fin n ↦ g i.1) Finset.univ.val = (Finset.Ico 0 n).val.map g := by
  have hfin : (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico 0 n := by
    ext k; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_Ico, zero_le]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hk ↦ ⟨⟨k, hk⟩, rfl⟩⟩
  rw [← hfin, Finset.map_val, Multiset.map_map]; rfl

private lemma Ico_val_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (Finset.Ico a c).val = (Finset.Ico a b).val + (Finset.Ico b c).val := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc,
    ← Finset.disjUnion_eq_union _ _ (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.disjUnion_val]

private lemma adjEigenvalues_two_step {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {L : LoopedGraph V} {a b : ℝ} (hba : b ≤ a)
    (hr : ((L.adjMatrix ℝ).charpoly).roots = {a} + Multiset.replicate (Fintype.card V - 1) b)
    (i : Fin (Fintype.card V)) : L.adjEigenvalues i = if i.1 = 0 then a else b := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  let g : ℕ → ℝ := fun k ↦ if k = 0 then a else b
  let f : Fin (Fintype.card V) → ℝ := fun j ↦ g j.1
  suffices h : L.adjEigenvalues = f from congrFun h i
  apply adjEigenvalues_eq_of_antitone_of_roots
  · intro j₁ j₂ hj; have hj' : j₁.1 ≤ j₂.1 := hj
    dsimp only [f, g]; split_ifs <;> first | exact le_rfl | linarith | omega
  · rw [hr, fin_univ_val_map_eq_Ico _ g, Ico_val_split (Nat.zero_le 1) hn, Multiset.map_add,
      multiset_map_Ico_const 0 1 (c := a) (fun k hk ↦ by simp [g, show k = 0 by simp at hk; omega]),
      multiset_map_Ico_const 1 (Fintype.card V) (c := b)
        (fun k hk ↦ by simp [g, show k ≠ 0 by simp at hk; omega])]
    simp

theorem adjMatrix_top_withLoops_empty {V : Type*} [DecidableEq V] (R : Type*)
    [AddCommGroupWithOne R] :
    ((⊤ : SimpleGraph V).withLoops ∅).adjMatrix R = Matrix.allOnes V V R - 1 := by
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · simp [((⊤ : SimpleGraph V).withLoops_adj_of_ne ∅ huv).mpr ((SimpleGraph.top_adj u v).mpr huv),
      Matrix.one_apply_ne huv]
theorem adjMatrix_top_withLoops_univ {V : Type*} (R : Type*) [Zero R] [One R] :
    ((⊤ : SimpleGraph V).withLoops Set.univ).adjMatrix R = Matrix.allOnes V V R := by
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · simp [((⊤ : SimpleGraph V).withLoops_adj_of_ne Set.univ huv).mpr
      ((SimpleGraph.top_adj u v).mpr huv)]

/-- Spectrum of `(⊤ : SimpleGraph V).withLoops ∅` (`K_n` with `σ = 0`). -/
theorem charpoly_adjMatrix_top_withLoops_empty {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] : (((⊤ : SimpleGraph V).withLoops ∅).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1)) *
        (Polynomial.X + 1) ^ (Fintype.card V - 1) := by
  rw [adjMatrix_top_withLoops_empty, charpoly_allOnes_sub_one_real]; congr 2; ext; simp
theorem roots_charpoly_adjMatrix_top_withLoops_empty {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] : (((⊤ : SimpleGraph V).withLoops ∅).adjMatrix ℝ).charpoly.roots =
      {(Fintype.card V : ℝ) - 1} + Multiset.replicate (Fintype.card V - 1) (-1) := by
  rw [adjMatrix_top_withLoops_empty, roots_charpoly_allOnes_sub_one_real]
theorem adjEigenvalues_top_withLoops_empty {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (i : Fin (Fintype.card V)) : ((⊤ : SimpleGraph V).withLoops ∅).adjEigenvalues i =
      if i.1 = 0 then (Fintype.card V : ℝ) - 1 else -1 :=
  adjEigenvalues_two_step (by linarith [Nat.one_le_cast (α := ℝ).mpr (Fintype.card_pos (α := V))])
    roots_charpoly_adjMatrix_top_withLoops_empty i

/-- Spectrum of `(⊤ : SimpleGraph V).withLoops Set.univ` (`\widehat{K_n}`, `σ = n`). -/
theorem charpoly_adjMatrix_top_withLoops_univ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] : (((⊤ : SimpleGraph V).withLoops Set.univ).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (Fintype.card V : ℝ)) *
        Polynomial.X ^ (Fintype.card V - 1) := by
  rw [adjMatrix_top_withLoops_univ, charpoly_allOnes_real]
theorem roots_charpoly_adjMatrix_top_withLoops_univ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] : (((⊤ : SimpleGraph V).withLoops Set.univ).adjMatrix ℝ).charpoly.roots =
      {(Fintype.card V : ℝ)} + Multiset.replicate (Fintype.card V - 1) 0 := by
  rw [adjMatrix_top_withLoops_univ, roots_charpoly_allOnes_real]
theorem adjEigenvalues_top_withLoops_univ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (i : Fin (Fintype.card V)) : ((⊤ : SimpleGraph V).withLoops Set.univ).adjEigenvalues i =
      if i.1 = 0 then (Fintype.card V : ℝ) else 0 :=
  adjEigenvalues_two_step (Nat.cast_nonneg _) roots_charpoly_adjMatrix_top_withLoops_univ i

/-- Eigenvalue multiset of `(⊤ : SimpleGraph V).withLoops S` when `0 < S.ncard < Fintype.card V`. -/
theorem roots_charpoly_adjMatrix_top_withLoops_of_pos_of_lt {V : Type*} [Fintype V]
    [DecidableEq V] {S : Set V} (hpos : 0 < S.ncard) (hlt : S.ncard < Fintype.card V) :
    (((⊤ : SimpleGraph V).withLoops S).adjMatrix ℝ).charpoly.roots =
      {completeLoopedPosEig (Fintype.card V) S.ncard} +
        Multiset.replicate (S.ncard - 1) 0 +
        Multiset.replicate (Fintype.card V - S.ncard - 1) (-1) +
        {completeLoopedNegEig (Fintype.card V) S.ncard} := by
  classical
  set n := Fintype.card V; set σ := S.ncard
  have hcardS : Fintype.card ↥S = σ := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum_card : Fintype.card ↥S + Fintype.card ↥Sᶜ = n := by
    simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl S)
  have hcardSc : Fintype.card ↥Sᶜ = n - σ := by omega
  have hneS : Nonempty ↥S := Fintype.card_pos_iff.mp (hcardS ▸ hpos)
  have hneSc : Nonempty ↥Sᶜ := Fintype.card_pos_iff.mp (by omega)
  let e : ↥S ⊕ ↥Sᶜ ≃ V := Equiv.Set.sumCompl S
  have hreind :
      Matrix.reindex e.symm e.symm (((⊤ : SimpleGraph V).withLoops S).adjMatrix ℝ) =
        Matrix.fromBlocks (Matrix.allOnes ↥S ↥S ℝ) (Matrix.allOnes ↥S ↥Sᶜ ℝ)
          (Matrix.allOnes ↥Sᶜ ↥S ℝ) (Matrix.allOnes ↥Sᶜ ↥Sᶜ ℝ - 1) := by
    ext (u₁ | u₁) (u₂ | u₂)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, Matrix.allOnes_apply]
      by_cases hu : u₁ = u₂
      · subst hu; simp [e, u₁.2]
      · have hne : (e (.inl u₁)) ≠ (e (.inl u₂)) := e.injective.ne (Sum.inl_injective.ne hu)
        exact LoopedGraph.adjMatrix_apply_of_adj
          (((⊤ : SimpleGraph V).withLoops_adj_of_ne S hne).mpr ((SimpleGraph.top_adj _ _).mpr hne))
    · have hne : (e (.inl u₁)) ≠ (e (.inr u₂)) := e.injective.ne (by simp)
      simpa using LoopedGraph.adjMatrix_apply_of_adj
        (((⊤ : SimpleGraph V).withLoops_adj_of_ne S hne).mpr ((SimpleGraph.top_adj _ _).mpr hne))
    · have hne : (e (.inr u₁)) ≠ (e (.inl u₂)) := e.injective.ne (by simp)
      simpa using LoopedGraph.adjMatrix_apply_of_adj
        (((⊤ : SimpleGraph V).withLoops_adj_of_ne S hne).mpr ((SimpleGraph.top_adj _ _).mpr hne))
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.allOnes_apply]
      by_cases hu : u₁ = u₂
      · subst hu
        have hnadj : ¬ ((⊤ : SimpleGraph V).withLoops S).Adj (e (.inr u₁)) (e (.inr u₁)) := by
          simp [e, show u₁.1 ∉ S from u₁.2]
        simp [LoopedGraph.adjMatrix_apply_of_not_adj hnadj]
      · have hne : (e (.inr u₁)) ≠ (e (.inr u₂)) := e.injective.ne (Sum.inr_injective.ne hu)
        have hadj : ((⊤ : SimpleGraph V).withLoops S).Adj (e (.inr u₁)) (e (.inr u₂)) :=
          ((⊤ : SimpleGraph V).withLoops_adj_of_ne S hne).mpr ((SimpleGraph.top_adj _ _).mpr hne)
        simp [LoopedGraph.adjMatrix_apply_of_adj hadj, Matrix.one_apply_ne hu]
  have hchar_eq : (((⊤ : SimpleGraph V).withLoops S).adjMatrix ℝ).charpoly =
      (Matrix.fromBlocks (Matrix.allOnes ↥S ↥S ℝ) (Matrix.allOnes ↥S ↥Sᶜ ℝ)
        (Matrix.allOnes ↥Sᶜ ↥S ℝ) (Matrix.allOnes ↥Sᶜ ↥Sᶜ ℝ - 1)).charpoly := by
    rw [← hreind, Matrix.charpoly_reindex]
  have hrow₁ : (Matrix.allOnes ↥S ↥S ℝ).HasConstRowSum (σ : ℝ) := by
    simpa [hcardS] using Matrix.hasConstRowSum_allOnes (ι := ↥S) (κ := ↥S) (R := ℝ)
  have hrow₂ : (Matrix.allOnes ↥Sᶜ ↥Sᶜ ℝ - 1).HasConstRowSum ((n : ℝ) - (σ : ℝ) - 1) := by
    have hA := Matrix.hasConstRowSum_allOnes (ι := ↥Sᶜ) (κ := ↥Sᶜ) (R := ℝ)
    rw [hcardSc, Nat.cast_sub hlt.le] at hA; exact hA.sub Matrix.hasConstRowSum_one
  have herase₁ :
      (Matrix.allOnes ↥S ↥S ℝ).charpoly.roots.erase (σ : ℝ) = Multiset.replicate (σ - 1) 0 := by
    rw [roots_charpoly_allOnes_real, hcardS, Multiset.singleton_add, Multiset.erase_cons_head]
  have herase₂ :
      (Matrix.allOnes ↥Sᶜ ↥Sᶜ ℝ - 1).charpoly.roots.erase ((n : ℝ) - (σ : ℝ) - 1) =
        Multiset.replicate (n - σ - 1) (-1) := by
    rw [roots_charpoly_allOnes_sub_one_real, hcardSc, Nat.cast_sub hlt.le,
      Multiset.singleton_add, Multiset.erase_cons_head]
  rw [hchar_eq, Matrix.IsSymm.roots_charpoly_fromBlocks_allOnes Matrix.isSymm_allOnes
    (Matrix.isSymm_allOnes.sub Matrix.isSymm_one) hrow₁ hrow₂, herase₁, herase₂, hcardS, hcardSc,
    Nat.cast_sub hlt.le]
  rw [show (σ : ℝ) + ((n : ℝ) - (σ : ℝ) - 1) = (n : ℝ) - 1 by ring,
    show ((σ : ℝ) - ((n : ℝ) - (σ : ℝ) - 1)) ^ 2 + 4 * (σ : ℝ) * ((n : ℝ) - (σ : ℝ)) =
      ((n : ℝ) - 1) ^ 2 + 4 * (σ : ℝ) by ring,
    ← completeLoopedPosEig_def, ← completeLoopedNegEig_def]
  change Multiset.replicate (σ - 1) 0 + Multiset.replicate (n - σ - 1) (-1) +
      ({completeLoopedPosEig n σ} + {completeLoopedNegEig n σ}) = _
  ac_rfl

/-- Sorted `Antitone` eigenvalues of `(⊤ : SimpleGraph V).withLoops S` when
`0 < S.ncard < Fintype.card V`. -/
theorem adjEigenvalues_top_withLoops_of_pos_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} (hpos : 0 < S.ncard) (hlt : S.ncard < Fintype.card V)
    (i : Fin (Fintype.card V)) :
    ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues i =
      if i.1 = 0 then completeLoopedPosEig (Fintype.card V) S.ncard
      else if i.1 < S.ncard then 0
      else if i.1 = S.ncard then completeLoopedNegEig (Fintype.card V) S.ncard else -1 := by
  have hn1 : 1 ≤ Fintype.card V := by omega
  have hpos_eig := completeLoopedPosEig_pos hn1 hpos
  have hneg_eig := completeLoopedNegEig_neg hn1 hpos
  have hgt_neg_one := neg_one_lt_completeLoopedNegEig hlt
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then completeLoopedPosEig (Fintype.card V) S.ncard
    else if k < S.ncard then 0
    else if k = S.ncard then completeLoopedNegEig (Fintype.card V) S.ncard else -1
  let f : Fin (Fintype.card V) → ℝ := fun j ↦ g j.1
  change ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues i = f i
  refine congrFun (adjEigenvalues_eq_of_antitone_of_roots ?_ ?_) i
  · intro j₁ j₂ hj; have hjval : j₁.1 ≤ j₂.1 := hj
    dsimp only [f, g]; split_ifs <;> first | exact le_rfl | linarith | omega
  · rw [roots_charpoly_adjMatrix_top_withLoops_of_pos_of_lt hpos hlt,
      fin_univ_val_map_eq_Ico _ g,
      Ico_val_split (show 0 ≤ S.ncard + 1 by omega) (show S.ncard + 1 ≤ Fintype.card V by omega),
      Ico_val_split (show 0 ≤ S.ncard by omega) (Nat.le_succ S.ncard),
      Ico_val_split (Nat.zero_le 1) (show 1 ≤ S.ncard by omega),
      Multiset.map_add, Multiset.map_add, Multiset.map_add]
    have hI1 : (Finset.Ico 0 1).val.map g = {completeLoopedPosEig (Fintype.card V) S.ncard} := by
      simpa using multiset_map_Ico_const 0 1 (g := g)
        (c := completeLoopedPosEig (Fintype.card V) S.ncard)
        (fun k hk ↦ by simp [g, show k = 0 by simp at hk; omega])
    have hI2 : (Finset.Ico 1 S.ncard).val.map g = Multiset.replicate (S.ncard - 1) 0 :=
      multiset_map_Ico_const 1 S.ncard (g := g) (c := 0) (fun k hk ↦ by
        simp only [Finset.mem_Ico] at hk; simp [g, show k ≠ 0 by omega, hk.2])
    have hI3 : (Finset.Ico S.ncard (S.ncard + 1)).val.map g =
        {completeLoopedNegEig (Fintype.card V) S.ncard} := by
      simpa using multiset_map_Ico_const S.ncard (S.ncard + 1) (g := g)
        (c := completeLoopedNegEig (Fintype.card V) S.ncard) (fun k hk ↦ by
          simp only [Finset.mem_Ico] at hk
          simp [g, show k = S.ncard by omega, show S.ncard ≠ 0 from hpos.ne'])
    have hI4 : (Finset.Ico (S.ncard + 1) (Fintype.card V)).val.map g =
        Multiset.replicate (Fintype.card V - S.ncard - 1) (-1) := by
      rw [← show Fintype.card V - (S.ncard + 1) = Fintype.card V - S.ncard - 1 by omega]
      exact multiset_map_Ico_const (S.ncard + 1) (Fintype.card V) (g := g) (c := -1)
        (fun k hk ↦ by
          simp only [Finset.mem_Ico] at hk
          simp [g, show k ≠ 0 by omega, show ¬ k < S.ncard by omega, show k ≠ S.ncard by omega])
    rw [hI1, hI2, hI3, hI4]; ac_rfl

theorem adjEigenvalues_top_withLoops_of_ncard_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {S : Set V} (hS : S.ncard = 0) (i : Fin (Fintype.card V)) :
    ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues i =
      if i.1 = 0 then (Fintype.card V : ℝ) - 1 else -1 := by
  have hempty : S = ∅ := (Set.ncard_eq_zero (s := S)).mp hS
  subst hempty; exact adjEigenvalues_top_withLoops_empty i

theorem adjEigenvalues_top_withLoops_of_ncard_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {S : Set V} (hS : S.ncard = Fintype.card V) (i : Fin (Fintype.card V)) :
    ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues i =
      if i.1 = 0 then (Fintype.card V : ℝ) else 0 := by
  have huniv : S = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ S)
    (by simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hS.ge)
  subst huniv; exact adjEigenvalues_top_withLoops_univ i

@[simp] theorem selfLoopSpectralRadius_top_univ {V : Type*} [Fintype V] [Nonempty V] :
    selfLoopSpectralRadius (⊤ : SimpleGraph V) Set.univ = (Fintype.card V : ℝ) := by
  classical
  rw [selfLoopSpectralRadius_eq_adjEigenvalues_zero, adjEigenvalues_top_withLoops_univ]; simp

theorem selfLoopSpectralRadius_top_of_pos_of_lt {V : Type*} [Fintype V] {S : Set V}
    (hpos : 0 < S.ncard) (hlt : S.ncard < Fintype.card V) :
    selfLoopSpectralRadius (⊤ : SimpleGraph V) S =
      completeLoopedPosEig (Fintype.card V) S.ncard := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_trans hpos hlt)
  rw [selfLoopSpectralRadius_eq_adjEigenvalues_zero,
    adjEigenvalues_top_withLoops_of_pos_of_lt hpos hlt]; simp

end FoundationalSpectral

end Papers.arxiv_2405_09093
