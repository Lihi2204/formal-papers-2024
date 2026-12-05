module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cai, Bo Zhou, "Spectral conditions for
   graphs in which every edge belongs to a factor", arXiv:2401.12984 (v1),
   https://arxiv.org/abs/2401.12984v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Sum

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Preliminaries for Factor-Covered Spectral Graph Theory (`α`-Spectral Radius & Lemmas 2.1–2.3)

This module formalizes the core spectral graph theory preliminaries of Jin Cai and Bo Zhou,
"Spectral conditions for graphs in which every edge belongs to a factor" (`arXiv:2401.12984v1`),
under standard Lean axioms:

1. **Unified `α`-matrix & connected Perron–Frobenius theory (`alphaMatrix`,
   `alphaSpectralRadius`)**: irreducibility (`isIrreducible_alphaMatrix`,
   `isIrreducible_signlessLapMatrix`), strict positivity and eigenvalue identification of nonzero
   nonnegative eigenvectors, existence and uniqueness of the unit positive Perron eigenvector, and
   automorphism invariance (`aut_apply_eq_of_pos_unit_eigenvector_*`).
2. **Subgraph and edge-addition monotonicity (`Lemma 2.1`)**: spanning-subgraph
   monotonicity and strictness, and maximum-degree upper bounds.
3. **Equitable quotient spectrum (`Lemma 2.2`)**: characteristic roots and
   greatest-root identification for `alphaMatrix α G`, `G.adjMatrix ℝ`, and
   `G.signlessLapMatrix ℝ`.
4. **Edge-rotation strict increase (`Lemma 2.3`)**:
   `alphaSpectralRadius_lt_rotateEdges` for any `α ≥ 0` and
   `signlessLapSpectralRadius_lt_rotateEdges`.

## Source correspondence

Corresponds to Section 2 (`Preliminaries`, lines 82–159) of `arXiv:2401.12984v1`
(`main.tex`, Lemmas 2.1–2.3); join-union carriers, Lemma 2.4,
majorization, spanning embeddings, and 3-block quotients live in `JoinSpectral.lean`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2401_12984

/-! ### 1. Unified `α`-Matrix, `α`-Spectral Radius, and Connected Perron–Frobenius Theory -/

section AlphaMatrix

variable {V : Type*} [Fintype V]

/-- The unified matrix `α D(G) + A(G)` of a finite simple graph `G`. -/
def alphaMatrix (α : ℝ) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  α • G.degMatrix ℝ + G.adjMatrix ℝ

/-- Definitional unfolding of `alphaMatrix`. -/
theorem alphaMatrix_def (α : ℝ) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaMatrix α G = α • G.degMatrix ℝ + G.adjMatrix ℝ := rfl

@[simp] theorem alphaMatrix_zero [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaMatrix 0 G = G.adjMatrix ℝ := by simp [alphaMatrix_def]

@[simp] theorem alphaMatrix_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaMatrix 1 G = G.signlessLapMatrix ℝ := by
  simp [alphaMatrix_def, SimpleGraph.signlessLapMatrix_def]

/-- Symmetry of `alphaMatrix α G`. -/
theorem isSymm_alphaMatrix (α : ℝ) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (alphaMatrix α G).IsSymm := ((G.isSymm_degMatrix ℝ).smul α).add G.isSymm_adjMatrix

/-- Real Hermitianness of `alphaMatrix α G`. -/
theorem isHermitian_alphaMatrix (α : ℝ) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (alphaMatrix α G).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_alphaMatrix α G)

@[simp, grind =] theorem alphaMatrix_apply_eq (α : ℝ) [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : alphaMatrix α G u u = α * (G.degree u : ℝ) := by
  simp [alphaMatrix_def, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]

@[simp, grind =] theorem alphaMatrix_apply_ne (α : ℝ) [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : u ≠ v) :
    alphaMatrix α G u v = if G.Adj u v then 1 else 0 := by
  simp [alphaMatrix_def, SimpleGraph.degMatrix, h, SimpleGraph.adjMatrix_apply]

/-- Entrywise nonnegativity of `alphaMatrix α G` for `0 ≤ α`. -/
theorem alphaMatrix_nonneg {α : ℝ} (hα : 0 ≤ α) [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : 0 ≤ alphaMatrix α G u v := by
  by_cases h : u = v
  · subst h; rw [alphaMatrix_apply_eq]; exact mul_nonneg hα (Nat.cast_nonneg _)
  · simp only [alphaMatrix_apply_ne α G h]; split_ifs <;> norm_num

/-- Matrix-vector product entry formula for `alphaMatrix α G`. -/
theorem alphaMatrix_mulVec_apply (α : ℝ) [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (x : V → ℝ) :
    (alphaMatrix α G *ᵥ x) v = α * (G.degree v : ℝ) * x v + ∑ u ∈ G.neighborFinset v, x u := by
  simp_rw [alphaMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    SimpleGraph.degMatrix_mulVec_apply, SimpleGraph.adjMatrix_mulVec_apply, smul_eq_mul, mul_assoc]

/-- Independence of `alphaMatrix` from the `DecidableEq V` instance. -/
theorem alphaMatrix_congr_decEq (α : ℝ) {G : SimpleGraph V} [DecidableRel G.Adj]
    (d₁ d₂ : DecidableEq V) : @alphaMatrix V _ α d₁ G _ = @alphaMatrix V _ α d₂ G _ := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma alphaMatrix_eq_of_eq (α : ℝ) [DecidableEq V] {H G : SimpleGraph V}
    {dH : DecidableRel H.Adj} {dG : DecidableRel G.Adj} (hHG : H = G) :
    @alphaMatrix V _ α _ H dH = @alphaMatrix V _ α _ G dG := by
  subst hHG; cases (funext₂ fun _ _ ↦ Subsingleton.elim _ _ : dH = dG); rfl

/-- The real spectral radius `λ_α(G)` of `α D(G) + A(G)`. -/
noncomputable def alphaSpectralRadius (α : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := by
  classical exact (alphaMatrix α G).realSpectralRadius

/-- Definitional unfolding of `alphaSpectralRadius`. -/
theorem alphaSpectralRadius_def (α : ℝ) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSpectralRadius α G = (alphaMatrix α G).realSpectralRadius :=
  congrArg Matrix.realSpectralRadius (alphaMatrix_congr_decEq α _ _)

@[simp] theorem alphaSpectralRadius_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSpectralRadius 0 G = G.adjSpectralRadius := by
  classical rw [alphaSpectralRadius_def, alphaMatrix_zero, SimpleGraph.adjSpectralRadius_def]

@[simp] theorem alphaSpectralRadius_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSpectralRadius 1 G = G.signlessLapSpectralRadius := by
  classical
  rw [alphaSpectralRadius_def, alphaMatrix_one, SimpleGraph.signlessLapSpectralRadius_def]

@[simp] theorem alphaSpectralRadius_isEmpty [IsEmpty V] (α : ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : alphaSpectralRadius α G = 0 := by
  classical rw [alphaSpectralRadius_def]; exact (alphaMatrix α G).realSpectralRadius_isEmpty

/-- Equality between `alphaSpectralRadius α G` and the largest real eigenvalue of `alphaMatrix α G`
for `0 ≤ α` on a nonempty vertex type. -/
theorem alphaSpectralRadius_eq_maxEigenvalue [Nonempty V] [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSpectralRadius α G = (isSymm_alphaMatrix α G).maxEigenvalue := by
  rw [alphaSpectralRadius_def]
  exact (isSymm_alphaMatrix α G).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    (alphaMatrix_nonneg hα G)

/-- Rayleigh-quotient upper bound `c ⬝ᵥ (alphaMatrix α G *ᵥ c) ≤ λ_α(G) * (c ⬝ᵥ c)` for `0 ≤ α`. -/
theorem alphaSpectralRadius_dotProduct_mulVec_le [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ) :
    c ⬝ᵥ (alphaMatrix α G *ᵥ c) ≤ alphaSpectralRadius α G * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · rw [alphaSpectralRadius_eq_maxEigenvalue hα G]
    exact (isSymm_alphaMatrix α G).dotProduct_mulVec_le_maxEigenvalue_mul c

/-- Rayleigh-quotient lower bound `r ≤ λ_α(G)` from `r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (alphaMatrix α G *ᵥ c)`
for nonzero `c` and `0 ≤ α`. -/
theorem le_alphaSpectralRadius_of_dotProduct_mulVec [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → ℝ} (hc : c ≠ 0) {r : ℝ}
    (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (alphaMatrix α G *ᵥ c)) : r ≤ alphaSpectralRadius α G := by
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact le_of_mul_le_mul_right (hrc.trans (alphaSpectralRadius_dotProduct_mulVec_le hα G c)) hc_pos

/-- Existence of a unit nonnegative eigenvector for `alphaSpectralRadius α G` (`0 ≤ α`). -/
theorem exists_unit_nonneg_eigenvector_alphaSpectralRadius [Nonempty V] [DecidableEq V] {α : ℝ}
    (hα : 0 ≤ α) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧
      alphaMatrix α G *ᵥ v = alphaSpectralRadius α G • v := by
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hAw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (alphaMatrix_nonneg hα G)
  have hr_eq : alphaSpectralRadius α G = r := by
    rw [alphaSpectralRadius_def, Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ ((alphaMatrix α G).map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  refine ⟨s • w, fun i ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hw0 i), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hAw, hr_eq, smul_comm]

private lemma reindex_alphaMatrix {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W] (α : ℝ)
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : (alphaMatrix α G).reindex e e = alphaMatrix α H := by
  ext u v; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  let u' : V := e.symm u; let v' : V := e.symm v
  have hu' : e u' = u := e.apply_symm_apply u; have hv' : e v' = v := e.apply_symm_apply v
  change alphaMatrix α G u' v' = alphaMatrix α H u v
  by_cases huv : u = v
  · subst huv
    have hdeg : H.degree u = G.degree u' := by
      rw [← hu']
      exact e.toEmbedding.degree_eq_of_neighborSet_subset_range fun w _ ↦
        ⟨e.symm w, e.apply_symm_apply w⟩
    rw [show v' = u' from rfl, alphaMatrix_apply_eq, alphaMatrix_apply_eq, hdeg]
  · have huv' : u' ≠ v' := fun h ↦ huv (by rw [← hu', ← hv', h])
    rw [alphaMatrix_apply_ne α G huv', alphaMatrix_apply_ne α H huv]
    have hadj : G.Adj u' v' ↔ H.Adj u v := by
      simpa only [hu', hv'] using (e.map_rel_iff (a := u') (b := v')).symm
    simp only [hadj]

/-- Independence of `alphaSpectralRadius` from the `DecidableRel` instance. -/
theorem alphaSpectralRadius_congr_decRel (α : ℝ) (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @alphaSpectralRadius V _ α G d₁ = @alphaSpectralRadius V _ α G d₂ := by
  classical
  rw [@alphaSpectralRadius_def V _ α _ G d₁, @alphaSpectralRadius_def V _ α _ G d₂]
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd; rfl

/-- Graph isomorphism invariance of `alphaSpectralRadius α`. -/
theorem Iso.alphaSpectralRadius_eq {W : Type*} [Fintype W] (α : ℝ) {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    alphaSpectralRadius α G = alphaSpectralRadius α H := by
  classical
  rw [alphaSpectralRadius_def, alphaSpectralRadius_def, ← reindex_alphaMatrix α e,
    Matrix.realSpectralRadius_def, Matrix.realSpectralRadius_def]
  have hmap : (((alphaMatrix α G).reindex e e).map Complex.ofRealHom : Matrix W W ℂ) =
      Matrix.reindexAlgEquiv ℂ ℂ e.toEquiv ((alphaMatrix α G).map Complex.ofRealHom) := by
    ext u v; rfl
  rw [hmap]; congr 1
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, AlgEquiv.spectrum_eq]

private noncomputable def walkToAlphaQuiverPath [DecidableEq V] (α : ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V (alphaMatrix α G).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V (alphaMatrix α G).toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V := (alphaMatrix α G).toQuiver
    have hpos : (0 : ℝ) < alphaMatrix α G _ _ := by
      rw [alphaMatrix_apply_ne α G (G.ne_of_adj hadj)]; simp [hadj]
    (Quiver.Hom.toPath (PLift.up hpos)).comp (walkToAlphaQuiverPath α G w)

private lemma walkToAlphaQuiverPath_length [DecidableEq V] (α : ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V (alphaMatrix α G).toQuiver _ _ (walkToAlphaQuiverPath α G w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V := (alphaMatrix α G).toQuiver; dsimp only [walkToAlphaQuiverPath]
    rw [@Quiver.Path.length_comp V (alphaMatrix α G).toQuiver,
      @Quiver.Path.length_toPath V (alphaMatrix α G).toQuiver,
      walkToAlphaQuiverPath_length α G w, SimpleGraph.Walk.length_cons, Nat.add_comm]

/-- Irreducibility of `alphaMatrix α G` (`0 ≤ α`) for connected graphs on `[Nontrivial V]`. -/
theorem isIrreducible_alphaMatrix [DecidableEq V] [Nontrivial V] {α : ℝ} (hα : 0 ≤ α)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (alphaMatrix α G).IsIrreducible := by
  refine ⟨alphaMatrix_nonneg hα G, fun i j ↦ ?_⟩
  obtain ⟨k, hki⟩ := exists_ne i; obtain ⟨w₁⟩ := hG i k; obtain ⟨w₂⟩ := hG k j
  have hw₁_pos : 0 < w₁.length := Nat.pos_iff_ne_zero.mpr fun hlen ↦
    hki.symm (SimpleGraph.Walk.eq_of_length_eq_zero hlen)
  refine ⟨walkToAlphaQuiverPath α G (w₁.append w₂), ?_⟩
  rw [walkToAlphaQuiverPath_length α G, SimpleGraph.Walk.length_append]
  exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

/-- Irreducibility of `G.signlessLapMatrix ℝ` for connected graphs on `[Nontrivial V]`. -/
theorem isIrreducible_signlessLapMatrix [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) : (G.signlessLapMatrix ℝ).IsIrreducible := by
  rw [← alphaMatrix_one]; exact isIrreducible_alphaMatrix zero_le_one hG

/-- Strict positivity of nonzero nonnegative eigenvectors of `alphaMatrix α G` (`0 ≤ α`). -/
theorem pos_of_alphaMatrix_mulVec_eq_smul [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ} (heig : alphaMatrix α G *ᵥ w = r • w) (i : V) :
    0 < w i := by
  rcases subsingleton_or_nontrivial V with _ | _
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0; exact Subsingleton.elim i j ▸ (hw j).lt_of_ne' hj
  · exact (isIrreducible_alphaMatrix hα hG).pos_of_mulVec_eq_smul hw hw0 heig i

/-- Strict positivity of nonzero nonnegative eigenvectors of `G.signlessLapMatrix ℝ`. -/
theorem pos_of_signlessLapMatrix_mulVec_eq_smul [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0)
    {r : ℝ} (heig : G.signlessLapMatrix ℝ *ᵥ w = r • w) (i : V) : 0 < w i :=
  pos_of_alphaMatrix_mulVec_eq_smul zero_le_one hG hw hw0 (by simpa using heig) i

/-- Eigenvalue identification for nonzero nonnegative eigenvectors of `alphaMatrix α G`. -/
theorem eq_alphaSpectralRadius_of_nonneg_mulVec_eq_smul [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ} (heig : alphaMatrix α G *ᵥ w = r • w) :
    r = alphaSpectralRadius α G := by
  have : Nonempty V := hG.nonempty; rw [alphaSpectralRadius_def]
  exact (Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (alphaMatrix_nonneg hα G)
    (pos_of_alphaMatrix_mulVec_eq_smul hα hG hw hw0 heig) heig).symm

/-- Eigenvalue identification for nonzero nonnegative eigenvectors of `G.signlessLapMatrix ℝ`. -/
theorem eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0)
    {r : ℝ} (heig : G.signlessLapMatrix ℝ *ᵥ w = r • w) : r = G.signlessLapSpectralRadius := by
  rw [← alphaSpectralRadius_one]
  exact eq_alphaSpectralRadius_of_nonneg_mulVec_eq_smul zero_le_one hG hw hw0 (by simpa using heig)

/-- Uniqueness of unit nonnegative eigenvectors of `alphaMatrix α G` (`0 ≤ α`) on connected `G`. -/
theorem eq_of_nonneg_unit_eigenvector_alphaMatrix [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {x y : V → ℝ} {r₁ r₂ : ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx1 : x ⬝ᵥ x = 1) (hx_eig : alphaMatrix α G *ᵥ x = r₁ • x)
    (hy_nn : ∀ i, 0 ≤ y i) (hy1 : y ⬝ᵥ y = 1) (hy_eig : alphaMatrix α G *ᵥ y = r₂ • y) :
    x = y := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1
  have hx_pos := pos_of_alphaMatrix_mulVec_eq_smul hα hG hx_nn hx_ne hx_eig
  have hy_pos := pos_of_alphaMatrix_mulVec_eq_smul hα hG hy_nn hy_ne hy_eig
  rcases subsingleton_or_nontrivial V with _ | _
  · obtain ⟨i₀⟩ := hG.nonempty; let _ : Unique V := uniqueOfSubsingleton i₀
    have hxi : x default = 1 := by
      have hsq : x default * x default = 1 := by simpa [dotProduct] using hx1
      nlinarith [hx_pos default]
    have hyi : y default = 1 := by
      have hsq : y default * y default = 1 := by simpa [dotProduct] using hy1
      nlinarith [hy_pos default]
    ext i; rw [Subsingleton.elim i default, hxi, hyi]
  · obtain ⟨c, hc_pos, rfl⟩ :=
      (isIrreducible_alphaMatrix hα hG).exists_pos_eq_smul_of_mulVec_eq_smul
        hx_pos hx_eig hy_nn hy_ne hy_eig
    have hc_sq : c * c = 1 := by
      simpa [dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc, hx1] using hy1
    have hc1 : c = 1 := by nlinarith
    simp [hc1]

/-- Existence and uniqueness of the unit positive Perron eigenvector of `alphaMatrix α G`. -/
theorem existsUnique_pos_unit_eigenvector_alphaSpectralRadius [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃! x : V → ℝ, (∀ i, 0 < x i) ∧ x ⬝ᵥ x = 1 ∧
      alphaMatrix α G *ᵥ x = alphaSpectralRadius α G • x := by
  have : Nonempty V := hG.nonempty
  obtain ⟨x, hx_nn, hx1, hx_eig⟩ := exists_unit_nonneg_eigenvector_alphaSpectralRadius hα G
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  refine ⟨x, ⟨pos_of_alphaMatrix_mulVec_eq_smul hα hG hx_nn hx_ne hx_eig, hx1, hx_eig⟩,
    fun y ⟨hy_pos, hy1, hy_eig⟩ ↦ eq_of_nonneg_unit_eigenvector_alphaMatrix hα hG
      (fun i ↦ (hy_pos i).le) hy1 hy_eig hx_nn hx1 hx_eig⟩

/-- Existence and uniqueness of the unit positive Perron eigenvector of `G.adjMatrix ℝ`. -/
theorem existsUnique_pos_unit_eigenvector_adjSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃! x : V → ℝ, (∀ i, 0 < x i) ∧ x ⬝ᵥ x = 1 ∧ G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
  classical simpa using existsUnique_pos_unit_eigenvector_alphaSpectralRadius le_rfl hG

/-- Existence and uniqueness of the unit positive Perron eigenvector of `G.signlessLapMatrix ℝ`. -/
theorem existsUnique_pos_unit_eigenvector_signlessLapSpectralRadius [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃! x : V → ℝ, (∀ i, 0 < x i) ∧ x ⬝ᵥ x = 1 ∧
      G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x := by
  simpa using existsUnique_pos_unit_eigenvector_alphaSpectralRadius zero_le_one hG

/-- Graph automorphism invariance of the unit positive Perron eigenvector of `alphaMatrix α G`. -/
theorem aut_apply_eq_of_pos_unit_eigenvector_alphaMatrix [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (φ : G ≃g G) {x : V → ℝ} {r : ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx1 : x ⬝ᵥ x = 1) (hx_eig : alphaMatrix α G *ᵥ x = r • x) (u : V) :
    x (φ u) = x u := by
  let y : V → ℝ := fun v ↦ x (φ v)
  have hy1 : y ⬝ᵥ y = 1 := by
    simpa only [dotProduct, y] using (Fintype.sum_equiv φ.toEquiv
      (fun v ↦ x (φ v) * x (φ v)) (fun v ↦ x v * x v) fun _ ↦ rfl).trans hx1
  have hy_eig : alphaMatrix α G *ᵥ y = r • y := by
    ext v
    have hmul : (alphaMatrix α G *ᵥ y) v = (alphaMatrix α G *ᵥ x) (φ v) := by
      conv_lhs => rw [← reindex_alphaMatrix α φ.symm]
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, y]
      exact Fintype.sum_equiv φ.toEquiv _ _ fun _ ↦ rfl
    rw [hmul, hx_eig, Pi.smul_apply, Pi.smul_apply]
  exact congrFun (eq_of_nonneg_unit_eigenvector_alphaMatrix hα hG (fun i ↦ (hx_pos (φ i)).le)
    hy1 hy_eig (fun i ↦ (hx_pos i).le) hx1 hx_eig) u

/-- Automorphism invariance of the unit positive Perron eigenvector for `G.adjMatrix ℝ`. -/
theorem aut_apply_eq_of_pos_unit_eigenvector_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (φ : G ≃g G) {x : V → ℝ} {r : ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx1 : x ⬝ᵥ x = 1) (hx_eig : G.adjMatrix ℝ *ᵥ x = r • x) (u : V) : x (φ u) = x u := by
  classical
  exact aut_apply_eq_of_pos_unit_eigenvector_alphaMatrix le_rfl hG φ hx_pos hx1
    (by simpa using hx_eig) u

/-- Automorphism invariance of the unit positive Perron eigenvector for `G.signlessLapMatrix ℝ`. -/
theorem aut_apply_eq_of_pos_unit_eigenvector_signlessLapMatrix [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (φ : G ≃g G) {x : V → ℝ} {r : ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = r • x) (u : V) : x (φ u) = x u :=
  aut_apply_eq_of_pos_unit_eigenvector_alphaMatrix zero_le_one hG φ hx_pos hx1
    (by simpa using hx_eig) u

end AlphaMatrix

/-! ### 2. Subgraph and Edge-Addition Monotonicity and Strict Equality Characterization -/

section SubgraphMonotonicity

variable {V : Type*} [Fintype V]

private lemma alphaMatrix_le_of_le [DecidableEq V] {α : ℝ} (hα : 0 ≤ α) {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) (i j : V) :
    alphaMatrix α H i j ≤ alphaMatrix α G i j := by
  by_cases hij : i = j
  · subst hij; simp only [alphaMatrix_apply_eq]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hα
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun u hu ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact hHG hu
  · simp only [alphaMatrix_apply_ne α H hij, alphaMatrix_apply_ne α G hij]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hHG h1) h2
    · exact zero_le_one
    · exact le_rfl

private lemma dotProduct_alphaMatrix_mulVec_le_of_le [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) {v : V → ℝ}
    (hv : ∀ i, 0 ≤ v i) : v ⬝ᵥ (alphaMatrix α H *ᵥ v) ≤ v ⬝ᵥ (alphaMatrix α G *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (alphaMatrix_le_of_le hα hHG i j) (hv j)) (hv i)

/-- Spanning-subgraph monotonicity of `alphaSpectralRadius α` (`0 ≤ α`). -/
theorem alphaSpectralRadius_mono {α : ℝ} (hα : 0 ≤ α) {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) : alphaSpectralRadius α H ≤ alphaSpectralRadius α G := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · rw [alphaSpectralRadius_isEmpty, alphaSpectralRadius_isEmpty]
  · obtain ⟨v, hv_nn, hv1, heig⟩ := exists_unit_nonneg_eigenvector_alphaSpectralRadius hα H
    have hle := dotProduct_alphaMatrix_mulVec_le_of_le hα hHG hv_nn
    have hG_ray := alphaSpectralRadius_dotProduct_mulVec_le hα G v
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hle; rw [hv1, mul_one] at hG_ray
    exact hle.trans hG_ray

/-- Strict spanning-subgraph equality characterization for `alphaSpectralRadius α` (`0 ≤ α`). -/
theorem alphaSpectralRadius_eq_iff_eq_of_le_right {α : ℝ} (hα : 0 ≤ α) {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H ≤ G) :
    alphaSpectralRadius α H = alphaSpectralRadius α G ↔ H = G := by
  classical
  refine ⟨fun heq ↦ ?_, fun h_eq ↦ ?_⟩
  · have : Nonempty V := hG.nonempty
    obtain ⟨v, hv_nn, hv1, heigH⟩ := exists_unit_nonneg_eigenvector_alphaSpectralRadius hα H
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hH_ray : v ⬝ᵥ (alphaMatrix α H *ᵥ v) = alphaSpectralRadius α G := by
      rw [heigH, dotProduct_smul, smul_eq_mul, hv1, mul_one, heq]
    have hG_ray : v ⬝ᵥ (alphaMatrix α G *ᵥ v) ≤ alphaSpectralRadius α G := by
      simpa [hv1] using alphaSpectralRadius_dotProduct_mulVec_le hα G v
    have hG_att : v ⬝ᵥ (alphaMatrix α G *ᵥ v) =
        (isSymm_alphaMatrix α G).maxEigenvalue * (v ⬝ᵥ v) := by
      rw [← alphaSpectralRadius_eq_maxEigenvalue hα G, hv1, mul_one]
      exact le_antisymm hG_ray (hH_ray ▸ dotProduct_alphaMatrix_mulVec_le_of_le hα hHG hv_nn)
    have heigG : alphaMatrix α G *ᵥ v = alphaSpectralRadius α G • v := by
      rw [alphaSpectralRadius_eq_maxEigenvalue hα G]
      exact (isSymm_alphaMatrix α G).mulVec_eq_maxEigenvalue_smul_of_dotProduct hG_att
    have hv_pos := pos_of_alphaMatrix_mulVec_eq_smul hα hG hv_nn hv_ne heigG
    have hdiff_zero : v ⬝ᵥ ((alphaMatrix α G - alphaMatrix α H) *ᵥ v) = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hH_ray, heigG, dotProduct_smul, smul_eq_mul, hv1,
        mul_one, sub_self]
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply] at hdiff_zero
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hv_nn i)
      (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (sub_nonneg.mpr (alphaMatrix_le_of_le hα hHG i j)) (hv_nn j))).mp hdiff_zero
    ext i j; refine ⟨fun hij ↦ hHG hij, fun hij ↦ ?_⟩
    have hne : i ≠ j := G.ne_of_adj hij
    have hrow_i := (mul_eq_zero.mp (hrow i (Finset.mem_univ i))).resolve_left (hv_pos i).ne'
    have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (alphaMatrix_le_of_le hα hHG i k)) (hv_nn k)).mp
      hrow_i j (Finset.mem_univ j)
    have hsub0 := (mul_eq_zero.mp hcol).resolve_right (hv_pos j).ne'
    by_contra hnH
    simp only [alphaMatrix_apply_ne α G hne, alphaMatrix_apply_ne α H hne, hij, ↓reduceIte, hnH,
      sub_zero, one_ne_zero] at hsub0
  · rw [alphaSpectralRadius_def, alphaSpectralRadius_def, alphaMatrix_eq_of_eq α h_eq]

/-- Strict spanning-subgraph monotonicity of `alphaSpectralRadius α` (`0 ≤ α`) on connected `G`. -/
theorem alphaSpectralRadius_lt_of_lt_right {α : ℝ} (hα : 0 ≤ α) {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H < G) :
    alphaSpectralRadius α H < alphaSpectralRadius α G :=
  (alphaSpectralRadius_mono hα hHG.le).lt_of_ne
    (mt (alphaSpectralRadius_eq_iff_eq_of_le_right hα hG hHG.le).mp hHG.ne)

/-- Strict spanning-subgraph equality characterization for `signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_eq_iff_eq_of_le_right {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H ≤ G) :
    H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ H = G := by
  rw [← alphaSpectralRadius_one H, ← alphaSpectralRadius_one G]
  exact alphaSpectralRadius_eq_iff_eq_of_le_right zero_le_one hG hHG

/-- Strict spanning-subgraph monotonicity of `signlessLapSpectralRadius` on connected `G`. -/
theorem signlessLapSpectralRadius_lt_of_lt_right {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hG : G.Connected) (hHG : H < G) :
    H.signlessLapSpectralRadius < G.signlessLapSpectralRadius := by
  rw [← alphaSpectralRadius_one H, ← alphaSpectralRadius_one G]
  exact alphaSpectralRadius_lt_of_lt_right zero_le_one hG hHG

/-- Adding an edge does not decrease `adjSpectralRadius`. -/
theorem adjSpectralRadius_le_sup_edge (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    G.adjSpectralRadius ≤ (G ⊔ SimpleGraph.edge u v).adjSpectralRadius :=
  SimpleGraph.adjSpectralRadius_mono le_sup_left

/-- Adding an edge does not decrease `signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_le_sup_edge (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    G.signlessLapSpectralRadius ≤ (G ⊔ SimpleGraph.edge u v).signlessLapSpectralRadius :=
  SimpleGraph.signlessLapSpectralRadius_mono le_sup_left

/-- Adding an edge does not decrease `alphaSpectralRadius α` (`0 ≤ α`). -/
theorem alphaSpectralRadius_le_sup_edge {α : ℝ} (hα : 0 ≤ α) (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    alphaSpectralRadius α G ≤ alphaSpectralRadius α (G ⊔ SimpleGraph.edge u v) :=
  alphaSpectralRadius_mono hα le_sup_left

omit [Fintype V] in
private lemma lt_sup_edge_of_not_adj {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hadj : ¬ G.Adj u v) : G < G ⊔ SimpleGraph.edge u v :=
  left_lt_sup.mpr fun h ↦ hadj (h ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩))

/-- Adding a non-edge strictly increases `adjSpectralRadius` when `G ⊔ edge u v` is connected. -/
theorem adjSpectralRadius_lt_sup_edge_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v) [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj]
    (hconn : (G ⊔ SimpleGraph.edge u v).Connected) :
    G.adjSpectralRadius < (G ⊔ SimpleGraph.edge u v).adjSpectralRadius :=
  hconn.adjSpectralRadius_lt_of_lt_right (lt_sup_edge_of_not_adj huv hadj)

/-- Adding a non-edge strictly increases `signlessLapSpectralRadius` when connected. -/
theorem signlessLapSpectralRadius_lt_sup_edge_of_connected {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj]
    (hconn : (G ⊔ SimpleGraph.edge u v).Connected) :
    G.signlessLapSpectralRadius < (G ⊔ SimpleGraph.edge u v).signlessLapSpectralRadius :=
  signlessLapSpectralRadius_lt_of_lt_right hconn (lt_sup_edge_of_not_adj huv hadj)

/-- Adding a non-edge strictly increases `alphaSpectralRadius α` (`0 ≤ α`) when connected. -/
theorem alphaSpectralRadius_lt_sup_edge_of_connected {α : ℝ} (hα : 0 ≤ α) {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj]
    (hconn : (G ⊔ SimpleGraph.edge u v).Connected) :
    alphaSpectralRadius α G < alphaSpectralRadius α (G ⊔ SimpleGraph.edge u v) :=
  alphaSpectralRadius_lt_of_lt_right hα hconn (lt_sup_edge_of_not_adj huv hadj)

/-- Maximum-degree upper bound for `alphaSpectralRadius α` (`0 ≤ α`). -/
theorem alphaSpectralRadius_le_of_forall_degree_le {α : ℝ} (hα : 0 ≤ α) (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    alphaSpectralRadius α G ≤ (α + 1) * (d : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · rw [alphaSpectralRadius_isEmpty]; positivity
  · obtain ⟨x, hx_nn, hx1, heig⟩ := exists_unit_nonneg_eigenvector_alphaSpectralRadius hα G
    obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hxv_pos : 0 < x v := by
      have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
      obtain ⟨w, hw⟩ := Function.ne_iff.mp hx_ne
      exact lt_of_lt_of_le ((hx_nn w).lt_of_ne' hw) (hv_max w (Finset.mem_univ w))
    have hrow := congrFun heig v
    rw [alphaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have h1 : (G.degree v : ℝ) * x v ≤ (d : ℝ) * x v :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd v)) hxv_pos.le
    have h2 : ∑ u ∈ G.neighborFinset v, x u ≤ (d : ℝ) * x v :=
      (Finset.sum_le_sum fun u _ ↦ hv_max u (Finset.mem_univ u)).trans
        (by rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]; exact h1)
    have hmul : alphaSpectralRadius α G * x v ≤ ((α + 1) * (d : ℝ)) * x v := by
      have hα1 := mul_le_mul_of_nonneg_left h1 hα; linarith
    exact le_of_mul_le_mul_right hmul hxv_pos

/-- Maximum-degree upper bound for `adjSpectralRadius`. -/
theorem adjSpectralRadius_le_of_forall_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : ∀ v : V, G.degree v ≤ d) : G.adjSpectralRadius ≤ (d : ℝ) := by
  simpa using alphaSpectralRadius_le_of_forall_degree_le le_rfl G hd

/-- Maximum-degree upper bound for `signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_le_two_mul_of_forall_degree_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    G.signlessLapSpectralRadius ≤ 2 * (d : ℝ) := by
  simpa [one_add_one_eq_two] using alphaSpectralRadius_le_of_forall_degree_le zero_le_one G hd

end SubgraphMonotonicity

/-! ### 3. Equitable Quotient Matrices and Spectral Radius -/

section EquitableQuotient

variable {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]

/-- On `[Nonempty V]`, `alphaSpectralRadius α G` is the greatest root of an equitable quotient. -/
theorem equitable_isGreatest_alphaSpectralRadius [DecidableEq V] [Nonempty V] {α : ℝ} (hα : 0 ≤ α)
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k} (hπ : Function.Surjective π)
    {B : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π B (alphaMatrix α G)) :
    IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} (alphaSpectralRadius α G) := by
  rw [alphaSpectralRadius_eq_maxEigenvalue hα G]
  exact h.isGreatest_isRoot_charpoly_maxEigenvalue hπ (isHermitian_alphaMatrix α G)
    (alphaMatrix_nonneg hα G)

/-- Every root of an equitable quotient of `G.adjMatrix ℝ` is a characteristic root. -/
theorem equitable_isRoot_charpoly_adjMatrix [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {π : V → k} (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)) {μ : ℝ} (hμ : B.charpoly.IsRoot μ) :
    (G.adjMatrix ℝ).charpoly.IsRoot μ := h.isRoot_charpoly hπ hμ

/-- `G.adjSpectralRadius` is the greatest real root of any surjective equitable quotient `B`. -/
theorem equitable_isGreatest_adjSpectralRadius [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {π : V → k} (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)) :
    IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} G.adjSpectralRadius := by
  classical
  rw [← alphaSpectralRadius_zero G]
  exact equitable_isGreatest_alphaSpectralRadius le_rfl hπ (by simpa using h)

/-- Every root of an equitable quotient of `G.signlessLapMatrix ℝ` is a characteristic root. -/
theorem equitable_isRoot_charpoly_signlessLapMatrix [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {π : V → k} (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π B (G.signlessLapMatrix ℝ)) {μ : ℝ}
    (hμ : B.charpoly.IsRoot μ) : (G.signlessLapMatrix ℝ).charpoly.IsRoot μ :=
  h.isRoot_charpoly hπ hμ

/-- `G.signlessLapSpectralRadius` is the greatest real root of any surjective equitable quotient. -/
theorem equitable_isGreatest_signlessLapSpectralRadius [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k} (hπ : Function.Surjective π)
    {B : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π B (G.signlessLapMatrix ℝ)) :
    IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} G.signlessLapSpectralRadius := by
  rw [← alphaSpectralRadius_one G]
  exact equitable_isGreatest_alphaSpectralRadius zero_le_one hπ (by simpa using h)

/-- Equitable quotient spectrum theorem for `H_mat ∈ {G.adjMatrix ℝ, G.signlessLapMatrix ℝ}`. -/
theorem equitable_charpoly_and_spectralRadius [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H_mat : Matrix V V ℝ}
    (hH : H_mat ∈ ({G.adjMatrix ℝ, G.signlessLapMatrix ℝ} : Set (Matrix V V ℝ)))
    {π : V → k} (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π B H_mat) :
    (∀ μ : ℝ, B.charpoly.IsRoot μ → H_mat.charpoly.IsRoot μ) ∧
      IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} H_mat.realSpectralRadius := by
  refine ⟨fun _ hμ ↦ h.isRoot_charpoly hπ hμ, ?_⟩
  rcases hH with rfl | rfl
  · rw [← SimpleGraph.adjSpectralRadius_def]; exact equitable_isGreatest_adjSpectralRadius hπ h
  · rw [← SimpleGraph.signlessLapSpectralRadius_def]
    exact equitable_isGreatest_signlessLapSpectralRadius hπ h

end EquitableQuotient

/-! ### 4. Edge-Rotation Perturbation for `α D(G) + A(G)` -/

section RotateEdgesAlpha

variable {V : Type*} [Fintype V]

private lemma rotateEdges_degree_u (G : SimpleGraph V) (u v : V) (N : Set V)
    [DecidableRel G.Adj] [DecidableRel (G.rotateEdges u v N).Adj]
    [DecidablePred (· ∈ N ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    (G.rotateEdges u v N).degree u = G.degree u +
      (Finset.univ.filter (· ∈ N ∩ (G.neighborSet v \ insert u (G.neighborSet u)))).card := by
  classical
  let Tfin := Finset.univ.filter (· ∈ N ∩ (G.neighborSet v \ insert u (G.neighborSet u)))
  have hnbr : (G.rotateEdges u v N).neighborFinset u = G.neighborFinset u ∪ Tfin := by
    ext w; simpa [Tfin, SimpleGraph.mem_neighborFinset] using
      Set.ext_iff.mp (G.rotateEdges_neighborSet_u u v N) w
  have hdisj : Disjoint (G.neighborFinset u) Tfin := Finset.disjoint_left.mpr fun w hwu hwT ↦ by
    simp only [Tfin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_sdiff, Set.mem_insert_iff, not_or] at hwT
    exact hwT.2.2.2 ((SimpleGraph.mem_neighborFinset G u w).mp hwu)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    hnbr, Finset.card_union_of_disjoint hdisj]

private lemma rotateEdges_degree_v (G : SimpleGraph V) (u v : V) (N : Set V)
    [DecidableRel G.Adj] [DecidableRel (G.rotateEdges u v N).Adj]
    [DecidablePred (· ∈ N ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    ((G.rotateEdges u v N).degree v : ℝ) = (G.degree v : ℝ) -
      ((Finset.univ.filter
        (· ∈ N ∩ (G.neighborSet v \ insert u (G.neighborSet u)))).card : ℝ) := by
  classical
  let Tfin := Finset.univ.filter (· ∈ N ∩ (G.neighborSet v \ insert u (G.neighborSet u)))
  have hnbr : (G.rotateEdges u v N).neighborFinset v = G.neighborFinset v \ Tfin := by
    ext w; simpa [Tfin, SimpleGraph.mem_neighborFinset] using
      Set.ext_iff.mp (G.rotateEdges_neighborSet_v u v N) w
  have hsub : Tfin ⊆ G.neighborFinset v := fun w hw ↦ by
    simp only [Tfin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_sdiff] at hw
    exact (G.mem_neighborFinset v w).mpr hw.2.1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    hnbr, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]

private lemma rotateEdges_degree_of_ne (G : SimpleGraph V) {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) (N : Set V) [DecidableRel G.Adj]
    [DecidableRel (G.rotateEdges u v N).Adj] :
    (G.rotateEdges u v N).degree w = G.degree w := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hwT : w ∈ N ∧ G.Adj v w ∧ ¬ G.Adj u w
  · obtain ⟨hwN, hvw, hnuw⟩ := hwT
    have hnbr : (G.rotateEdges u v N).neighborFinset w =
        insert u ((G.neighborFinset w).erase v) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.rotateEdges_adj, Finset.mem_insert,
        Finset.mem_erase]; tauto
    have hv_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
    have hu_notMem : u ∉ (G.neighborFinset w).erase v := fun hu ↦
      hnuw ((G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2).symm
    rw [hnbr, Finset.card_insert_of_notMem hu_notMem, Finset.card_erase_of_mem hv_mem]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hv_mem⟩)
  · congr 1; ext z; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.rotateEdges_adj]; tauto

private lemma dotProduct_degMatrix_rotateEdges_sub_mulVec_self [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (N : Set V) [DecidableRel G.Adj]
    [DecidableRel (G.rotateEdges u v N).Adj]
    [DecidablePred (· ∈ N ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] (x : V → ℝ) :
    x ⬝ᵥ (((G.rotateEdges u v N).degMatrix ℝ - G.degMatrix ℝ) *ᵥ x) =
      ((Finset.univ.filter
        (· ∈ N ∩ (G.neighborSet v \ insert u (G.neighborSet u)))).card : ℝ) *
        (x u - x v) * (x u + x v) := by
  let Tfin := Finset.univ.filter (· ∈ N ∩ (G.neighborSet v \ insert u (G.neighborSet u)))
  let f : V → ℝ := fun w ↦
    (((G.rotateEdges u v N).degree w : ℝ) - (G.degree w : ℝ)) * (x w * x w)
  have hexp : x ⬝ᵥ (((G.rotateEdges u v N).degMatrix ℝ - G.degMatrix ℝ) *ᵥ x) = ∑ w, f w := by
    simp only [Matrix.sub_mulVec, dotProduct_sub, SimpleGraph.dotProduct_mulVec_degMatrix,
      ← Finset.sum_sub_distrib, f]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, f w = 0 := Finset.sum_eq_zero fun w hw ↦ by
    simp [f, rotateEdges_degree_of_ne G (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      (Finset.mem_erase.mp hw).1 N]
  have hfu : f u = (Tfin.card : ℝ) * (x u * x u) := by
    simp only [f, rotateEdges_degree_u G u v N, Nat.cast_add, add_sub_cancel_left, Tfin]
  have hfv : f v = -(Tfin.card : ℝ) * (x v * x v) := by
    simp only [f, rotateEdges_degree_v G u v N, Tfin]; ring
  rw [hrest, add_zero, hfu, hfv]; ring

/-- Edge-rotation strict spectral-radius increase for `alphaMatrix α G` (`0 ≤ α`). -/
theorem alphaSpectralRadius_lt_rotateEdges {α : ℝ} (hα : 0 ≤ α) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V} {N : Set V}
    [DecidableRel (G.rotateEdges u v N).Adj] {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : by classical exact alphaMatrix α G *ᵥ x = alphaSpectralRadius α G • x)
    (hvu : x v ≤ x u) (hN : N ⊆ G.neighborSet v \ insert u (G.neighborSet u))
    (hN_ne : N.Nonempty) :
    alphaSpectralRadius α G < alphaSpectralRadius α (G.rotateEdges u v N) := by
  classical
  let H := G.rotateEdges u v N
  let Tfin := Finset.univ.filter (· ∈ N ∩ (G.neighborSet v \ insert u (G.neighborSet u)))
  obtain ⟨w₀, hw₀N⟩ := hN_ne; have : Nonempty V := ⟨w₀⟩; have hw₀_sdiff := hN hw₀N
  have huv : u ≠ v := fun h ↦ by subst h; exact hw₀_sdiff.2 (Or.inr hw₀_sdiff.1)
  have hw₀T : w₀ ∈ Tfin := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, ⟨hw₀N, hw₀_sdiff⟩⟩
  have hx_pos := pos_of_alphaMatrix_mulVec_eq_smul hα hG hx_nn hx_ne hx_eig
  have hsum_pos : 0 < ∑ w ∈ Tfin, x w :=
    lt_of_lt_of_le (hx_pos w₀) (Finset.single_le_sum (fun w _ ↦ (hx_pos w).le) hw₀T)
  have hTcard_pos : (0 : ℝ) < (Tfin.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w₀, hw₀T⟩)
  have hquad : x ⬝ᵥ ((alphaMatrix α H - alphaMatrix α G) *ᵥ x) =
      (x u - x v) * (α * (Tfin.card : ℝ) * (x u + x v) + 2 * ∑ w ∈ Tfin, x w) := by
    have hsub : alphaMatrix α H - alphaMatrix α G =
        α • (H.degMatrix ℝ - G.degMatrix ℝ) + (H.adjMatrix ℝ - G.adjMatrix ℝ) := by
      simp only [alphaMatrix_def, smul_sub]; abel
    rw [hsub, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_degMatrix_rotateEdges_sub_mulVec_self G huv N x,
      SimpleGraph.dotProduct_adjMatrix_rotateEdges_sub_mulVec_self G u v N x]; ring
  rcases hvu.lt_or_eq with hlt | heq
  · have hpos : 0 < x ⬝ᵥ ((alphaMatrix α H - alphaMatrix α G) *ᵥ x) := by
      rw [hquad]
      refine mul_pos (sub_pos.mpr hlt) (add_pos_of_nonneg_of_pos ?_ (mul_pos two_pos hsum_pos))
      exact mul_nonneg (mul_nonneg hα hTcard_pos.le) (add_nonneg (hx_pos u).le (hx_pos v).le)
    have hxx_pos : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
    rw [Matrix.sub_mulVec, dotProduct_sub, hx_eig, dotProduct_smul, smul_eq_mul] at hpos
    have hray := alphaSpectralRadius_dotProduct_mulVec_le hα H x
    exact lt_of_mul_lt_mul_right (by linarith : alphaSpectralRadius α G * (x ⬝ᵥ x) < _) hxx_pos.le
  · have hdiff0 : x ⬝ᵥ ((alphaMatrix α H - alphaMatrix α G) *ᵥ x) = 0 := by
      rw [hquad, heq, sub_self, zero_mul]
    have hHquad : x ⬝ᵥ (alphaMatrix α H *ᵥ x) = alphaSpectralRadius α G * (x ⬝ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hx_eig, dotProduct_smul, smul_eq_mul] at hdiff0
      linarith
    refine lt_of_le_of_ne (le_alphaSpectralRadius_of_dotProduct_mulVec hα hx_ne hHquad.ge)
      fun hρeq ↦ ?_
    have hH_att : x ⬝ᵥ (alphaMatrix α H *ᵥ x) =
        (isSymm_alphaMatrix α H).maxEigenvalue * (x ⬝ᵥ x) := by
      rw [← alphaSpectralRadius_eq_maxEigenvalue hα H, ← hρeq, hHquad]
    have hHeig : alphaMatrix α H *ᵥ x = alphaSpectralRadius α G • x := by
      rw [hρeq, alphaSpectralRadius_eq_maxEigenvalue hα H]
      exact (isSymm_alphaMatrix α H).mulVec_eq_maxEigenvalue_smul_of_dotProduct hH_att
    have hrow_eq : (alphaMatrix α H *ᵥ x) u = (alphaMatrix α G *ᵥ x) u := by rw [hHeig, hx_eig]
    rw [alphaMatrix_mulVec_apply, alphaMatrix_mulVec_apply, rotateEdges_degree_u G u v N] at hrow_eq
    have hnbr_u : H.neighborFinset u = G.neighborFinset u ∪ Tfin := by
      ext w; simpa [H, Tfin, SimpleGraph.mem_neighborFinset] using
        Set.ext_iff.mp (G.rotateEdges_neighborSet_u u v N) w
    have hdisj : Disjoint (G.neighborFinset u) Tfin := Finset.disjoint_left.mpr fun w hwu hwT ↦ by
      simp only [Tfin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_insert_iff, not_or] at hwT
      exact hwT.2.2.2 ((SimpleGraph.mem_neighborFinset G u w).mp hwu)
    rw [hnbr_u, Finset.sum_union hdisj, Nat.cast_add] at hrow_eq
    have hadd_nn : 0 ≤ α * (Tfin.card : ℝ) * x u :=
      mul_nonneg (mul_nonneg hα hTcard_pos.le) (hx_pos u).le
    linarith

/-- Non-strict edge-rotation inequality for `alphaSpectralRadius α` (`0 ≤ α`). -/
theorem alphaSpectralRadius_le_rotateEdges {α : ℝ} (hα : 0 ≤ α) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V} {N : Set V}
    [DecidableRel (G.rotateEdges u v N).Adj] {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : by classical exact alphaMatrix α G *ᵥ x = alphaSpectralRadius α G • x)
    (hvu : x v ≤ x u) (hN : N ⊆ G.neighborSet v \ insert u (G.neighborSet u))
    (hN_ne : N.Nonempty) :
    alphaSpectralRadius α G ≤ alphaSpectralRadius α (G.rotateEdges u v N) :=
  (alphaSpectralRadius_lt_rotateEdges hα hG hx_nn hx_ne hx_eig hvu hN hN_ne).le

/-- Edge-rotation strict increase for `signlessLapSpectralRadius` (`α = 1`). -/
theorem signlessLapSpectralRadius_lt_rotateEdges [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V} {N : Set V}
    [DecidableRel (G.rotateEdges u v N).Adj] {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hvu : x v ≤ x u) (hN : N ⊆ G.neighborSet v \ insert u (G.neighborSet u))
    (hN_ne : N.Nonempty) :
    G.signlessLapSpectralRadius < (G.rotateEdges u v N).signlessLapSpectralRadius := by
  rw [← alphaSpectralRadius_one G, ← alphaSpectralRadius_one (G.rotateEdges u v N)]
  refine alphaSpectralRadius_lt_rotateEdges zero_le_one hG hx_nn hx_ne ?_ hvu hN hN_ne
  simpa [alphaMatrix_congr_decEq 1 (Classical.decEq V) ‹DecidableEq V›] using hx_eig

end RotateEdgesAlpha

end Papers.arxiv_2401_12984
