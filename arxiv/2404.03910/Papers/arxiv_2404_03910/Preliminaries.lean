module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giusy Monzillo, Safet Penić, "On
   combinatorial structure and algebraic characterizations of distance-regular digraphs",
   arXiv:2404.03910, https://arxiv.org/abs/2404.03910. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2404_03910.Predistance

import PaperLib.Combinatorics.Digraph.Eulerian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Algebraic Graph Theory Preliminaries for Directed Graphs

This module formalizes the foundational spectral, matrix-theoretic, and combinatorial results on
directed graphs from Section 2 of Monzillo and Penić (`arXiv:2404.03910v1`), proved in Lean with
standard axioms:

1. **Spectrum and eigenvalue multiplicities**: finite spectrum `specFinset`, distinct-eigenvalue
   count `numDistinctEigenvalues`, algebraic multiplicity `algMult`, and geometric multiplicity
   `geomMult`, together with root-sum and multiplicity-comparison identities over `ℂ`.
2. **Walk enumeration, irreducibility, and Perron–Frobenius theory**: powers of the complex
   adjacency matrix count directed walks of prescribed length; strong connectivity on a nontrivial
   vertex set is equivalent to irreducibility of the real adjacency matrix; and every strongly
   connected digraph on a nontrivial finite vertex set has a simple positive spectral-radius
   eigenvalue realized by a normalized positive Perron–Frobenius eigenvector.
3. **Normal vs. diagonalizable matrices, simultaneous diagonalization, and unitary families**:
   sharp equivalences `(i) ↔ (ii)` for normality (orthonormal eigenbasis of `ℂ^|X|`) and
   `(iii) ↔ (iv)` for diagonalizability (equality of algebraic and geometric multiplicities), the
   implication `(i) → (iii)`, an explicit `3`-vertex simple strongly connected counterexample to
   `(iii)/(iv) → (i)/(ii)`, simultaneous diagonalization of commuting diagonalizable matrices,
   common unitary diagonalization of commuting normal families, and the polynomial adjoint
   characterization `Aᴴ = p(A)` of normality.
4. **Hoffman–McAndrew polynomial theorem and regular component multiplicity**: polynomial
   characterization `J = h(A)` of strongly connected positive-degree regular digraphs, explicit
   minimal-degree Hoffman polynomial `|X| s(t) / s(k)` from `minpoly ℂ A = (t - k) s(t)`,
   simplicity of the degree eigenvalue `k` on strongly connected `k`-regular digraphs, and equality
   between the number of weakly connected components of a diagonalizable `k`-regular digraph and
   the algebraic multiplicity of `k`.

## Main declarations

- `Papers.arxiv_2404_03910.specFinset`, `Papers.arxiv_2404_03910.numDistinctEigenvalues`,
  `Papers.arxiv_2404_03910.algMult`, `Papers.arxiv_2404_03910.geomMult`: finite spectrum and
  algebraic/geometric eigenvalue multiplicities of `Matrix X X ℂ`.
- `Papers.arxiv_2404_03910.adjMatrix_pow_apply_eq_walk_card`,
  `Papers.arxiv_2404_03910.isStronglyConnected_iff_isIrreducible_adjMatrix`,
  `Papers.arxiv_2404_03910.perron_frobenius_digraph`: walk counting, irreducibility, and the
  directed Perron–Frobenius theorem.
- `Papers.arxiv_2404_03910.isStarNormal_iff_orthonormalBasis_eigenvectors`,
  `Papers.arxiv_2404_03910.isDiagonalizable_iff_algMult_eq_geomMult`,
  `Papers.arxiv_2404_03910.isDiagonalizable_of_isStarNormal`,
  `Papers.arxiv_2404_03910.exists_simple_stronglyConnected_diagonalizable_not_normal`: sharp
  normality and diagonalizability equivalences and `Fin 3` digraph counterexample.
- `Papers.arxiv_2404_03910.simultaneouslyDiagonalizable_iff_commute`,
  `Papers.arxiv_2404_03910.exists_unitary_simultaneous_diag_of_commute`,
  `Papers.arxiv_2404_03910.exists_unitary_simultaneous_diag_of_set_commute`,
  `Papers.arxiv_2404_03910.isStarNormal_iff_conjTranspose_eq_aeval`: commuting diagonalization
  and polynomial adjoint normality criteria.
- `Papers.arxiv_2404_03910.hoffmanPoly`, `Papers.arxiv_2404_03910.hoffman_mcandrew_iff`,
  `Papers.arxiv_2404_03910.hoffman_mcandrew_min_poly`: Hoffman–McAndrew theorem and unique
  least-degree Hoffman polynomial.
- `Papers.arxiv_2404_03910.algMult_deg_eq_one`,
  `Papers.arxiv_2404_03910.card_wcc_eq_algMult_deg`,
  `Papers.arxiv_2404_03910.card_wcc_eq_iff_algMult_deg_eq`: valency multiplicity and connected
  component count for diagonalizable regular digraphs.

## Source correspondence

`directed-distance-regular-graphs_v41.tex` (Section 2):
- Lemma 2.1: `adjMatrix_pow_apply_eq_walk_card`.
- Lemma 2.2: `isStronglyConnected_iff_isIrreducible_adjMatrix`.
- Theorem 2.3: `perron_frobenius_digraph`, `perron_frobenius_digraph_sup'`.
- Theorem 2.4: `isStarNormal_iff_orthonormalBasis_eigenvectors`,
  `isDiagonalizable_iff_algMult_eq_geomMult`, `isDiagonalizable_of_isStarNormal`,
  `exists_simple_stronglyConnected_diagonalizable_not_normal`.
- Lemma 2.5: `simultaneouslyDiagonalizable_iff_commute`.
- Theorem 2.6: `exists_unitary_simultaneous_diag_of_commute`,
  `exists_unitary_simultaneous_diag_of_set_commute`.
- Theorem 2.7: `hoffmanPoly`, `hoffman_mcandrew_iff`, `hoffman_mcandrew_min_poly`.
- Lemma 2.8: `isStarNormal_iff_conjTranspose_eq_aeval`.
- Lemma 2.13: `algMult_deg_eq_one`.
- Proposition 2.14: `natCard_wcc_eq_algMult_deg`, `card_wcc_eq_algMult_deg`,
  `card_wcc_eq_iff_algMult_deg_eq`.

## Formalization Notes

- In `arXiv:2404.03910v1`, Theorem 2.4 states that conditions (i)–(iv) are mutually
  equivalent for any complex square matrix `A`. In fact, conditions (i) (`A` is normal) and (ii)
  (`ℂ^|X|` admits an orthonormal basis of eigenvectors of `A`) are equivalent, conditions (iii)
  (`A` is diagonalizable) and (iv) (algebraic and geometric multiplicities coincide at every
  eigenvalue) are equivalent, and `(i) → (iii)` holds, whereas `(iii)/(iv) → (i)/(ii)` does not
  hold in general even for the adjacency matrix of a simple strongly connected digraph; see
  `exists_simple_stronglyConnected_diagonalizable_not_normal` on `Fin 3` (`0 → 1 → 2 → 0` with
  chord `0 → 2`, annihilated by the separable polynomial `X^3 - X - 1`). Similarly, the proof of
  Proposition 2.14 invokes an orthonormal eigenbasis for a diagonalizable adjacency
  matrix, whereas the proposition's statement itself holds under `Matrix.IsDiagonalizable` directly
  via eigenspace dimension (`card_wcc_eq_algMult_deg`).
-/

@[expose] public section

open Finset Function Polynomial Relation
open scoped Matrix Polynomial

namespace Papers.arxiv_2404_03910

/-! ### Part 1: Spectrum and Eigenvalue Multiplicities -/

section SpectrumAndMultiplicity
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The finite set of distinct complex eigenvalues (roots of the characteristic polynomial) of a
square matrix `A : Matrix X X ℂ`. -/
noncomputable def specFinset (A : Matrix X X ℂ) : Finset ℂ :=
  A.charpoly.roots.toFinset

lemma specFinset_def (A : Matrix X X ℂ) :
    specFinset A = A.charpoly.roots.toFinset := rfl

/-- Membership in `specFinset A` is equivalent to being a root of `A.charpoly`. -/
@[grind =] theorem mem_specFinset_iff {A : Matrix X X ℂ} {μ : ℂ} :
    μ ∈ specFinset A ↔ A.charpoly.IsRoot μ := by
  rw [specFinset_def, Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero]

/-- On a nonempty finite index type, every complex square matrix has a nonempty spectrum. -/
theorem specFinset_nonempty [Nonempty X] (A : Matrix X X ℂ) : (specFinset A).Nonempty := by
  have hcard : A.charpoly.roots.card = Fintype.card X := by
    rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  have hne : A.charpoly.roots ≠ 0 := fun h0 ↦ by
    rw [h0, Multiset.card_zero] at hcard
    exact Fintype.card_pos.ne' hcard.symm
  obtain ⟨μ, hμ⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨μ, Multiset.mem_toFinset.mpr hμ⟩

/-- The number of distinct complex eigenvalues of `A : Matrix X X ℂ`. -/
noncomputable def numDistinctEigenvalues (A : Matrix X X ℂ) : ℕ :=
  (specFinset A).card

lemma numDistinctEigenvalues_def (A : Matrix X X ℂ) :
    numDistinctEigenvalues A = (specFinset A).card := rfl

/-- The algebraic multiplicity of `μ ∈ ℂ` as a root of `A.charpoly`. -/
noncomputable def algMult (A : Matrix X X ℂ) (μ : ℂ) : ℕ :=
  A.charpoly.rootMultiplicity μ

lemma algMult_def (A : Matrix X X ℂ) (μ : ℂ) :
    algMult A μ = A.charpoly.rootMultiplicity μ := rfl

/-- `algMult A μ` is strictly positive if and only if `μ ∈ specFinset A`. -/
theorem algMult_pos_iff {A : Matrix X X ℂ} {μ : ℂ} :
    0 < algMult A μ ↔ μ ∈ specFinset A := by
  rw [algMult_def, mem_specFinset_iff, Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero]

/-- `algMult A μ` vanishes outside `specFinset A`. -/
theorem algMult_eq_zero_iff {A : Matrix X X ℂ} {μ : ℂ} :
    algMult A μ = 0 ↔ μ ∉ specFinset A := by
  rw [← algMult_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- Over `ℂ`, the algebraic multiplicities over `specFinset A` sum to `Fintype.card X`. -/
theorem sum_algMult_eq_card (A : Matrix X X ℂ) :
    ∑ μ ∈ specFinset A, algMult A μ = Fintype.card X := by
  rw [specFinset_def]
  have hcnt : ∀ μ : ℂ, algMult A μ = A.charpoly.roots.count μ := fun μ ↦
    (Polynomial.count_roots A.charpoly).symm
  simp_rw [hcnt]
  rw [Multiset.toFinset_sum_count_eq,
    ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

/-- The geometric multiplicity of `μ ∈ ℂ` for `A : Matrix X X ℂ`, defined as the `ℂ`-dimension of
the eigenspace `Module.End.eigenspace A.toLin' μ`. -/
noncomputable def geomMult (A : Matrix X X ℂ) (μ : ℂ) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace A.toLin' μ)

lemma geomMult_def (A : Matrix X X ℂ) (μ : ℂ) :
    geomMult A μ = Module.finrank ℂ (Module.End.eigenspace A.toLin' μ) := rfl

/-- For every complex square matrix `A` and scalar `μ`, `geomMult A μ ≤ algMult A μ`. -/
theorem geomMult_le_algMult (A : Matrix X X ℂ) (μ : ℂ) :
    geomMult A μ ≤ algMult A μ := by
  rw [geomMult_def, algMult_def, ← Matrix.charpoly_toLin' A]
  exact LinearMap.finrank_eigenspace_le A.toLin' μ

private lemma exists_mulVec_of_mem_specFinset {A : Matrix X X ℂ} {μ : ℂ} (hμ : μ ∈ specFinset A) :
    ∃ w : X → ℂ, w ≠ 0 ∧ A *ᵥ w = μ • w := by
  have hroot : A.charpoly.eval μ = 0 := mem_specFinset_iff.mp hμ
  rw [Matrix.eval_charpoly] at hroot
  have hdet0 : (A - Matrix.scalar X μ).det = 0 := by
    have hneg : A - Matrix.scalar X μ = -(Matrix.scalar X μ - A) := by abel
    rw [hneg, Matrix.det_neg, hroot, mul_zero]
  obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  refine ⟨w, hw_ne, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hw0
  ext x
  simpa using congr_fun hw0 x

private lemma rootMultiplicity_map_algebraMap_real_complex (p : ℝ[X]) (r : ℝ) :
    (p.map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) = p.rootMultiplicity r := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  obtain ⟨g, hp_eq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp r
  have hg_eval : g.eval r ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hg_map_eval : ¬ (g.map (algebraMap ℝ ℂ)).IsRoot (r : ℂ) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    change ¬ Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ r) g = 0
    rw [Polynomial.eval₂_at_apply]
    exact fun h0 ↦ hg_eval (RingHom.injective (algebraMap ℝ ℂ) (by simpa using h0))
  have hg_map_ne : g.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦ hg_map_eval (by simp [h0])
  have hpow_ne : (Polynomial.X - C (r : ℂ)) ^ p.rootMultiplicity r ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hmap_eq : p.map (algebraMap ℝ ℂ) =
      (Polynomial.X - C (r : ℂ)) ^ p.rootMultiplicity r * g.map (algebraMap ℝ ℂ) := by
    conv_lhs => rw [hp_eq]
    simp
  rw [hmap_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne hg_map_ne),
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hg_map_eval,
    add_zero]

private lemma algMult_adjMatrix_ofReal (G : Digraph X) (r : ℝ) :
    algMult (G.adjMatrix ℂ) (r : ℂ) = (G.adjMatrix ℝ).charpoly.rootMultiplicity r := by
  have hmap : (G.adjMatrix ℝ).map (algebraMap ℝ ℂ) = G.adjMatrix ℂ :=
    G.map_adjMatrix (algebraMap ℝ ℂ) (map_zero _) (map_one _)
  have hcp : (G.adjMatrix ℂ).charpoly = (G.adjMatrix ℝ).charpoly.map (algebraMap ℝ ℂ) := by
    rw [← hmap, Matrix.charpoly_map]
  rw [algMult_def, hcp, rootMultiplicity_map_algebraMap_real_complex]

end SpectrumAndMultiplicity

/-! ### Part 2: Walk Counting, Irreducibility, and Directed Perron–Frobenius -/

section WalkCountingAndPerronFrobenius

/-- Entry `(x, y)` of `(G.adjMatrix ℂ) ^ ℓ` equals the number of directed walks of length `ℓ` in
`G` from `x` to `y`. -/
theorem adjMatrix_pow_apply_eq_walk_card {X : Type*} [Fintype X] [DecidableEq X]
    (G : Digraph X) (ℓ : ℕ) (x y : X) :
    ((G.adjMatrix ℂ) ^ ℓ) x y = ((G.finsetWalkLength ℓ x y).card : ℂ) :=
  G.adjMatrix_pow_apply_eq_card_finsetWalkLength ℂ ℓ x y

private lemma quiverPath_toQuiver_of_reflTransGen {X : Type*} (G : Digraph X) {u v : X}
    (h : ReflTransGen G.Adj u v) :
    Nonempty (@Quiver.Path X (G.adjMatrix ℝ).toQuiver u v) := by
  let _ : Quiver X := (G.adjMatrix ℝ).toQuiver
  induction h with
  | refl => exact ⟨Quiver.Path.nil⟩
  | @tail w z _ hwz ih =>
    have hpos : 0 < G.adjMatrix ℝ w z := by
      rw [G.adjMatrix_apply_of_adj hwz]
      exact one_pos
    exact ⟨ih.some.cons ⟨hpos⟩⟩

private lemma reflTransGen_of_quiverPath_toQuiver {X : Type*} (G : Digraph X) {u v : X}
    (p : @Quiver.Path X (G.adjMatrix ℝ).toQuiver u v) :
    ReflTransGen G.Adj u v := by
  let _ : Quiver X := (G.adjMatrix ℝ).toQuiver
  induction p with
  | nil => exact .refl
  | @cons w z _ e ih =>
    have hadj : G.Adj w z := by
      by_contra hnadj
      have h0 : G.adjMatrix ℝ w z = 0 := G.adjMatrix_apply_of_not_adj hnadj
      exact lt_irrefl (0 : ℝ) (h0 ▸ e.down)
    exact ih.tail hadj

/-- On a vertex type with at least two vertices, a digraph `G` is strongly connected if and only if
its real adjacency matrix `G.adjMatrix ℝ` is irreducible. -/
theorem isStronglyConnected_iff_isIrreducible_adjMatrix {X : Type*} [Nontrivial X]
    (G : Digraph X) :
    G.IsStronglyConnected ↔ (G.adjMatrix ℝ).IsIrreducible := by
  let _ : Quiver X := (G.adjMatrix ℝ).toQuiver
  refine ⟨fun hconn ↦ ?_, fun hirr u v ↦ ?_⟩
  · have hnonneg : ∀ i j : X, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
      classical
      rw [Digraph.adjMatrix_apply]
      split_ifs <;> positivity
    have hq_sc : @Quiver.IsStronglyConnected X (G.adjMatrix ℝ).toQuiver :=
      fun u v ↦ quiverPath_toQuiver_of_reflTransGen G (hconn u v)
    obtain ⟨u₀, v₀, hne⟩ := exists_pair_ne X
    have hex_arc : ∃ a b : X, G.Adj a b := by
      have hpath := hconn u₀ v₀
      cases hpath with
      | refl => exact (hne rfl).elim
      | @tail w _ _ hwv => exact ⟨w, v₀, hwv⟩
    obtain ⟨a₀, b₀, hab₀⟩ := hex_arc
    have he₀ : 0 < G.adjMatrix ℝ a₀ b₀ := by
      rw [G.adjMatrix_apply_of_adj hab₀]
      exact one_pos
    exact ⟨hnonneg, Quiver.IsStronglyConnected.isSStronglyConnected_of_hom hq_sc ⟨he₀⟩⟩
  · obtain ⟨p, -⟩ := hirr.connected u v
    exact reflTransGen_of_quiverPath_toQuiver G p

/-- **Perron–Frobenius theorem for strongly connected digraphs**: for any strongly connected
digraph `G` on a finite vertex type `X` with at least two vertices, there exists a positive real
eigenvalue `θ > 0` of `G.adjMatrix ℂ` such that `θ` equals the spectral radius
`max_{μ ∈ spec(G)} ‖μ‖`, `θ` has algebraic multiplicity `1`, and `G.adjMatrix ℝ` admits a
Perron–Frobenius eigenvector `ν : X → ℝ` normalized so that `min_x ν(x) = 1`. -/
theorem perron_frobenius_digraph {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    {G : Digraph X} (hconn : G.IsStronglyConnected) :
    ∃ θ : ℝ, 0 < θ ∧
      (θ : ℂ) ∈ specFinset (G.adjMatrix ℂ) ∧
      (∀ μ ∈ specFinset (G.adjMatrix ℂ), ‖μ‖ ≤ θ) ∧
      θ = (specFinset (G.adjMatrix ℂ)).sup' (specFinset_nonempty (G.adjMatrix ℂ)) (fun μ ↦ ‖μ‖) ∧
      algMult (G.adjMatrix ℂ) (θ : ℂ) = 1 ∧
      ∃ ν : X → ℝ, (∀ x : X, 1 ≤ ν x) ∧ (∃ x : X, ν x = 1) ∧ G.adjMatrix ℝ *ᵥ ν = θ • ν := by
  have hirr : (G.adjMatrix ℝ).IsIrreducible :=
    (isStronglyConnected_iff_isIrreducible_adjMatrix G).mp hconn
  obtain ⟨θ, hθ_pos, v, hv_pos, hAv⟩ := hirr.exists_mulVec_eq_smul
  have halg : algMult (G.adjMatrix ℂ) (θ : ℂ) = 1 := by
    rw [algMult_adjMatrix_ofReal]
    exact hirr.rootMultiplicity_charpoly_eq_one hv_pos hAv
  have hθ_mem : (θ : ℂ) ∈ specFinset (G.adjMatrix ℂ) :=
    algMult_pos_iff.mp (by omega)
  let m : ℝ := univ.inf' univ_nonempty v
  have hm_pos : 0 < m := (Finset.lt_inf'_iff univ_nonempty).mpr fun x _ ↦ hv_pos x
  obtain ⟨x_min, -, hx_min⟩ := Finset.exists_mem_eq_inf' univ_nonempty v
  let ν : X → ℝ := m⁻¹ • v
  have hν_ge_one : ∀ x : X, 1 ≤ ν x := fun x ↦ by
    change 1 ≤ m⁻¹ * v x
    rw [← inv_mul_cancel₀ hm_pos.ne']
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le v (mem_univ x)) (inv_nonneg.mpr hm_pos.le)
  have hν_pos : ∀ x : X, 0 < ν x := fun x ↦ lt_of_lt_of_le one_pos (hν_ge_one x)
  have hν_eq_one : ∃ x : X, ν x = 1 :=
    ⟨x_min, by change m⁻¹ * v x_min = 1; rw [← hx_min, inv_mul_cancel₀ hm_pos.ne']⟩
  have hAν : G.adjMatrix ℝ *ᵥ ν = θ • ν := by
    change G.adjMatrix ℝ *ᵥ (m⁻¹ • v) = θ • (m⁻¹ • v)
    rw [Matrix.mulVec_smul, hAv, smul_comm]
  have hbound : ∀ μ ∈ specFinset (G.adjMatrix ℂ), ‖μ‖ ≤ θ := by
    intro μ hμ
    obtain ⟨w, hw_ne, hAw⟩ := exists_mulVec_of_mem_specFinset hμ
    obtain ⟨x₀, -, hx₀_max⟩ :=
      Finset.exists_max_image univ (fun x : X ↦ ‖w x‖ / ν x) univ_nonempty
    let M : ℝ := ‖w x₀‖ / ν x₀
    have hM_pos : 0 < M := by
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hw_ne
      exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hy) (hν_pos y)) (hx₀_max y (mem_univ y))
    have hw_le : ∀ y : X, ‖w y‖ ≤ M * ν y := fun y ↦
      (div_le_iff₀ (hν_pos y)).mp (hx₀_max y (mem_univ y))
    have hwx₀ : ‖w x₀‖ = M * ν x₀ := (div_mul_cancel₀ ‖w x₀‖ (hν_pos x₀).ne').symm
    have hrow := congr_arg (‖·‖) (congr_fun hAw x₀)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, norm_mul] at hrow
    have hineq : ‖μ‖ * (M * ν x₀) ≤ θ * (M * ν x₀) :=
      calc ‖μ‖ * (M * ν x₀)
          = ‖μ‖ * ‖w x₀‖ := by rw [hwx₀]
        _ = ‖∑ y : X, G.adjMatrix ℂ x₀ y * w y‖ := hrow.symm
        _ ≤ ∑ y : X, ‖G.adjMatrix ℂ x₀ y * w y‖ := norm_sum_le _ _
        _ = ∑ y : X, G.adjMatrix ℝ x₀ y * ‖w y‖ :=
            Finset.sum_congr rfl fun y _ ↦ by
              classical
              rw [norm_mul, ← G.ofReal_adjMatrix_apply x₀ y, Complex.norm_of_nonneg]
              rw [Digraph.adjMatrix_apply]; split_ifs <;> positivity
        _ ≤ ∑ y : X, G.adjMatrix ℝ x₀ y * (M * ν y) :=
            Finset.sum_le_sum fun y _ ↦ by
              classical
              have hnn : 0 ≤ G.adjMatrix ℝ x₀ y := by
                rw [Digraph.adjMatrix_apply]; split_ifs <;> positivity
              exact mul_le_mul_of_nonneg_left (hw_le y) hnn
        _ = M * ∑ y : X, G.adjMatrix ℝ x₀ y * ν y := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = M * ((G.adjMatrix ℝ *ᵥ ν) x₀) := rfl
        _ = θ * (M * ν x₀) := by rw [hAν, Pi.smul_apply, smul_eq_mul]; ring
    exact le_of_mul_le_mul_right hineq (mul_pos hM_pos (hν_pos x₀))
  have hsup :
      θ = (specFinset (G.adjMatrix ℂ)).sup' (specFinset_nonempty (G.adjMatrix ℂ))
        (fun μ ↦ ‖μ‖) := by
    refine le_antisymm ?_ (Finset.sup'_le _ _ hbound)
    have hnorm_θ : ‖(θ : ℂ)‖ = θ := Complex.norm_of_nonneg hθ_pos.le
    exact hnorm_θ ▸ Finset.le_sup' (fun μ : ℂ ↦ ‖μ‖) hθ_mem
  exact ⟨θ, hθ_pos, hθ_mem, hbound, hsup, halg, ν, hν_ge_one, hν_eq_one, hAν⟩

/-- Spectral-radius formulation of the directed Perron–Frobenius theorem: setting
`θ := max_{μ ∈ spec(G)} ‖μ‖`, one has `0 < θ`, `(θ : ℂ) ∈ specFinset (G.adjMatrix ℂ)`,
`algMult (G.adjMatrix ℂ) θ = 1`, and a normalized positive Perron–Frobenius eigenvector. -/
theorem perron_frobenius_digraph_sup' {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    {G : Digraph X} (hconn : G.IsStronglyConnected) :
    let θ := (specFinset (G.adjMatrix ℂ)).sup' (specFinset_nonempty (G.adjMatrix ℂ)) (fun μ ↦ ‖μ‖)
    0 < θ ∧
      (θ : ℂ) ∈ specFinset (G.adjMatrix ℂ) ∧
      algMult (G.adjMatrix ℂ) (θ : ℂ) = 1 ∧
      ∃ ν : X → ℝ, (∀ x : X, 1 ≤ ν x) ∧ (∃ x : X, ν x = 1) ∧ G.adjMatrix ℝ *ᵥ ν = θ • ν := by
  obtain ⟨θ₀, hpos, hmem, -, hsup, halg, hex⟩ := perron_frobenius_digraph hconn
  dsimp only
  rw [← hsup]
  exact ⟨hpos, hmem, halg, hex⟩

end WalkCountingAndPerronFrobenius

/-! ### Part 3: Normality vs. Diagonalizability, Simultaneous Diagonalization & Counterexample -/

section NormalAndDiagonalizable
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A complex square matrix `A` is normal if and only if `EuclideanSpace ℂ X` admits an orthonormal
basis consisting of eigenvectors of `Matrix.toEuclideanLin A`. -/
theorem isStarNormal_iff_orthonormalBasis_eigenvectors (A : Matrix X X ℂ) :
    IsStarNormal A ↔
      ∃ b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X),
        ∀ i : X, ∃ μ : ℂ, Matrix.toEuclideanLin A (b i) = μ • b i := by
  refine ⟨fun hA ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · have : IsStarNormal A := hA
    obtain ⟨b, μ, hb_eq⟩ := LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
      (Matrix.toEuclideanLin A) finrank_euclideanSpace.symm
    exact ⟨b, fun i ↦ ⟨μ i, hb_eq i⟩⟩
  · choose d hd using hb
    let s := (EuclideanSpace.basisFun X ℂ).toBasis
    let U : Matrix X X ℂ := s.toMatrix b.toBasis
    have hU : U ∈ Matrix.unitaryGroup X ℂ :=
      (EuclideanSpace.basisFun X ℂ).toMatrix_orthonormalBasis_mem_unitary b
    have hstar : star U = b.toBasis.toMatrix s := by
      rw [← Matrix.mul_one (star U), ← s.toMatrix_mul_toMatrix_flip b.toBasis,
        ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
    have hA_diag : star U * A * U = Matrix.diagonal d := by
      have hAm : A = LinearMap.toMatrix s s (Matrix.toEuclideanLin A) := by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
      rw [hstar, hAm, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
      ext i j
      by_cases hij : i = j <;> simp [LinearMap.toMatrix_apply, hd, hij]
    have hAh_diag : star U * Aᴴ * U = Matrix.diagonal (star d) := by
      have hconj : star U * Aᴴ * U = (star U * A * U)ᴴ := by
        change Uᴴ * Aᴴ * U = (Uᴴ * A * U)ᴴ
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hconj, hA_diag, Matrix.diagonal_conjTranspose]
    have hcomm_conj : star U * (Aᴴ * A) * U = star U * (A * Aᴴ) * U := by
      have hmul : ∀ M N : Matrix X X ℂ,
          star U * (M * N) * U = (star U * M * U) * (star U * N * U) := fun M N ↦ by
        calc star U * (M * N) * U
            = star U * M * (U * star U) * N * U := by rw [hU.2, Matrix.mul_one]; simp [mul_assoc]
          _ = (star U * M * U) * (star U * N * U) := by simp [Matrix.mul_assoc]
      rw [hmul, hmul, hAh_diag, hA_diag, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact mul_comm _ _
    refine ⟨?_⟩
    change Aᴴ * A = A * Aᴴ
    calc Aᴴ * A
        = (U * star U) * (Aᴴ * A) * (U * star U) := by rw [hU.2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * (Aᴴ * A) * U) * star U := by simp [Matrix.mul_assoc]
      _ = U * (star U * (A * Aᴴ) * U) * star U := by rw [hcomm_conj]
      _ = (U * star U) * (A * Aᴴ) * (U * star U) := by simp [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hU.2, Matrix.one_mul, Matrix.mul_one]

/-- A complex square matrix `A` is diagonalizable if and only if the algebraic multiplicity equals
the geometric multiplicity for every scalar `μ ∈ ℂ`. -/
theorem isDiagonalizable_iff_algMult_eq_geomMult (A : Matrix X X ℂ) :
    A.IsDiagonalizable ↔ ∀ μ : ℂ, algMult A μ = geomMult A μ := by
  let φ : Module.End ℂ (X → ℂ) := A.toLin'
  refine ⟨fun hA μ ↦ ?_, fun heq ↦ ?_⟩
  · have hss : φ.IsFinitelySemisimple :=
      (hA.isDiagonalizable_toLin').isSemisimple.isFinitelySemisimple
    rw [algMult_def, geomMult_def, ← Matrix.charpoly_toLin' A]
    exact hss.rootMultiplicity_charpoly μ
  · rw [Matrix.isDiagonalizable_iff_isDiagonalizable_toLin', Module.End.isDiagonalizable_iff]
    have heq_sub : φ.eigenspace = φ.maxGenEigenspace := funext fun μ ↦ by
      refine Submodule.eq_of_le_of_finrank_eq (φ.genEigenspace_le_maximal μ 1) ?_
      rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin' A]
      exact (heq μ).symm
    rw [heq_sub]
    exact Module.End.iSup_maxGenEigenspace_eq_top φ

/-- Every normal complex square matrix is diagonalizable. -/
theorem isDiagonalizable_of_isStarNormal {A : Matrix X X ℂ} (hA : IsStarNormal A) :
    A.IsDiagonalizable := by
  have : IsStarNormal A := hA
  obtain ⟨U, hU, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  let u : GL X ℂ := ⟨U, star U, hU.2, hU.1⟩
  exact ⟨u, d, hd⟩

private def chordedThreeCycle : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2)

private lemma chordedThreeCycle_adj_iff {u v : Fin 3} :
    chordedThreeCycle.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2) :=
  Iff.rfl

/-- Explicit `3`-vertex simple strongly connected digraph whose complex adjacency matrix is
diagonalizable (hence satisfies `algMult = geomMult` at every eigenvalue) yet is not normal. -/
theorem exists_simple_stronglyConnected_diagonalizable_not_normal :
    ∃ G : Digraph (Fin 3),
      G.IsLoopless ∧
      G.IsStronglyConnected ∧
      (G.adjMatrix ℂ).IsDiagonalizable ∧
      (∀ μ : ℂ, algMult (G.adjMatrix ℂ) μ = geomMult (G.adjMatrix ℂ) μ) ∧
      ¬ IsStarNormal (G.adjMatrix ℂ) := by
  classical
  let G := chordedThreeCycle
  let A := G.adjMatrix ℂ
  have hloop : G.IsLoopless := by
    intro v hv
    rw [chordedThreeCycle_adj_iff] at hv
    fin_cases v <;> simp at hv
  have hconn : G.IsStronglyConnected := by
    have h01 : ReflTransGen G.Adj 0 1 := .single (by simp [G, chordedThreeCycle_adj_iff])
    have h12 : ReflTransGen G.Adj 1 2 := .single (by simp [G, chordedThreeCycle_adj_iff])
    have h20 : ReflTransGen G.Adj 2 0 := .single (by simp [G, chordedThreeCycle_adj_iff])
    intro u v
    fin_cases u <;> fin_cases v
    exacts [.refl, h01, h01.trans h12, h12.trans h20, .refl, h12, h20, h20.trans h01, .refl]
  have hnot_norm : ¬ IsStarNormal A := by
    intro hnorm
    have hcomm : Aᴴ * A = A * Aᴴ := hnorm.star_comm_self.eq
    have h00 := congr_fun (congr_fun hcomm 0) 0
    have hlhs : (Aᴴ * A) 0 0 = 1 := by
      simp [A, G, Matrix.mul_apply, Digraph.adjMatrix_apply, chordedThreeCycle_adj_iff]
    have hrhs : (A * Aᴴ) 0 0 = 2 := by
      norm_num [A, G, Matrix.mul_apply, Fin.sum_univ_three, Digraph.adjMatrix_apply,
        chordedThreeCycle_adj_iff]
    rw [hlhs, hrhs] at h00
    norm_num at h00
  have hdiag : A.IsDiagonalizable := by
    let p : ℂ[X] := Polynomial.X ^ 3 - Polynomial.X - 1
    have hsep : Polynomial.Separable p := by
      refine ⟨C ((23 : ℂ)⁻¹) * ((18 : ℂ[X]) * Polynomial.X - 27),
        C ((23 : ℂ)⁻¹) * (-(6 : ℂ[X]) * Polynomial.X ^ 2 + 9 * Polynomial.X + 4), ?_⟩
      have hderiv : Polynomial.derivative p = 3 * Polynomial.X ^ 2 - 1 := by
        simp only [p, map_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow,
          Polynomial.derivative_X, Polynomial.C_eq_natCast]
        norm_num
      rw [hderiv]
      dsimp only [p]
      have hpoly :
          ((18 : ℂ[X]) * Polynomial.X - 27) * (Polynomial.X ^ 3 - Polynomial.X - 1) +
            (-(6 : ℂ[X]) * Polynomial.X ^ 2 + 9 * Polynomial.X + 4) *
              (3 * Polynomial.X ^ 2 - 1) =
          C (23 : ℂ) := by
        rw [map_ofNat]; ring
      calc C ((23 : ℂ)⁻¹) * ((18 : ℂ[X]) * Polynomial.X - 27) *
              (Polynomial.X ^ 3 - Polynomial.X - 1) +
            C ((23 : ℂ)⁻¹) * (-(6 : ℂ[X]) * Polynomial.X ^ 2 + 9 * Polynomial.X + 4) *
              (3 * Polynomial.X ^ 2 - 1)
          = C ((23 : ℂ)⁻¹) *
              (((18 : ℂ[X]) * Polynomial.X - 27) * (Polynomial.X ^ 3 - Polynomial.X - 1) +
                (-(6 : ℂ[X]) * Polynomial.X ^ 2 + 9 * Polynomial.X + 4) *
                  (3 * Polynomial.X ^ 2 - 1)) := by
              ring
        _ = C ((23 : ℂ)⁻¹ * 23) := by rw [hpoly, ← map_mul]
        _ = 1 := by rw [inv_mul_cancel₀ (by norm_num), map_one]
    have hae : aeval A p = 0 := by
      have hp_ae : aeval A p = A ^ 3 - A - 1 := by simp [p]
      rw [hp_ae]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [A, G, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three,
          Digraph.adjMatrix_apply, chordedThreeCycle_adj_iff]
    exact Matrix.isDiagonalizable_of_squarefree_splits_aeval_eq_zero
      hsep.squarefree (IsAlgClosed.splits p) hae
  exact ⟨G, hloop, hconn, hdiag, (isDiagonalizable_iff_algMult_eq_geomMult A).mp hdiag, hnot_norm⟩

/-- Two diagonalizable complex square matrices `A` and `B` are simultaneously diagonalizable by a
single invertible matrix `S : (Matrix X X ℂ)ˣ` if and only if they commute. -/
theorem simultaneouslyDiagonalizable_iff_commute {A B : Matrix X X ℂ}
    (hA : A.IsDiagonalizable) (hB : B.IsDiagonalizable) :
    (∃ S : (Matrix X X ℂ)ˣ, (S⁻¹.1 * A * S.1).IsDiag ∧ (S⁻¹.1 * B * S.1).IsDiag) ↔
      Commute A B := by
  refine ⟨fun ⟨S, hSA, hSB⟩ ↦ ?_, fun hcomm ↦ ?_⟩
  · have hcomm_diag :
        (S⁻¹.1 * A * S.1) * (S⁻¹.1 * B * S.1) = (S⁻¹.1 * B * S.1) * (S⁻¹.1 * A * S.1) := by
      rw [← hSA.diagonal_diag, ← hSB.diagonal_diag, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact mul_comm _ _
    have hmul : ∀ M N : Matrix X X ℂ,
        (S⁻¹.1 * M * S.1) * (S⁻¹.1 * N * S.1) = S⁻¹.1 * (M * N) * S.1 := fun M N ↦ by
      calc (S⁻¹.1 * M * S.1) * (S⁻¹.1 * N * S.1)
          = S⁻¹.1 * M * (S.1 * S⁻¹.1) * N * S.1 := by simp [Matrix.mul_assoc]
        _ = S⁻¹.1 * (M * N) * S.1 := by rw [Units.mul_inv, Matrix.mul_one]; simp [Matrix.mul_assoc]
    rw [hmul A B, hmul B A] at hcomm_diag
    change A * B = B * A
    calc A * B
        = (S.1 * S⁻¹.1) * (A * B) * (S.1 * S⁻¹.1) := by
            rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = S.1 * (S⁻¹.1 * (A * B) * S.1) * S⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = S.1 * (S⁻¹.1 * (B * A) * S.1) * S⁻¹.1 := by rw [hcomm_diag]
      _ = (S.1 * S⁻¹.1) * (B * A) * (S.1 * S⁻¹.1) := by simp [Matrix.mul_assoc]
      _ = B * A := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
  · classical
    let φA : Module.End ℂ (X → ℂ) := A.toLin'
    let φB : Module.End ℂ (X → ℂ) := B.toLin'
    have hcomm_lin : ∀ v : X → ℂ, φA (φB v) = φB (φA v) := fun v ↦ by
      change A *ᵥ (B *ᵥ v) = B *ᵥ (A *ᵥ v)
      rw [Matrix.mulVec_mulVec, hcomm.eq, Matrix.mulVec_mulVec]
    have hIntA : DirectSum.IsInternal φA.eigenspace :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        φA.eigenspaces_iSupIndep
        (Module.End.isDiagonalizable_iff.mp hA.isDiagonalizable_toLin')
    have hinv : ∀ μ : ℂ, ∀ v ∈ φA.eigenspace μ, φB v ∈ φA.eigenspace μ := fun μ v hv ↦ by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [hcomm_lin v, hv, map_smul]
    let ψ : ∀ μ : ℂ, Module.End ℂ (φA.eigenspace μ) := fun μ ↦ φB.restrict (hinv μ)
    have hψ_diag : ∀ μ : ℂ, (ψ μ).IsDiagonalizable := fun μ ↦
      hB.isDiagonalizable_toLin'.restrict (hinv μ)
    have hIntB : ∀ μ : ℂ, DirectSum.IsInternal (ψ μ).eigenspace := fun μ ↦
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (ψ μ).eigenspaces_iSupIndep (Module.End.isDiagonalizable_iff.mp (hψ_diag μ))
    let b_sub := fun (μ : ℂ) (ν : ℂ) ↦ Module.Basis.ofVectorSpace ℂ ((ψ μ).eigenspace ν)
    let b_μ := fun μ : ℂ ↦ (hIntB μ).collectedBasis (b_sub μ)
    let b₀ := hIntA.collectedBasis b_μ
    let e := b₀.indexEquiv (Pi.basisFun ℂ X)
    let b : Module.Basis X ℂ (X → ℂ) := b₀.reindex e
    have hb_eig : ∀ i : X, ∃ μ ν : ℂ, φA (b i) = μ • b i ∧ φB (b i) = ν • b i := fun i ↦ by
      let idx := e.symm i
      have hbi : b i = ((b_μ idx.1 idx.2 : φA.eigenspace idx.1) : X → ℂ) := by
        simp [b, b₀, idx]
      let sub_idx := idx.2
      have hmemA : ((b_μ idx.1 sub_idx : φA.eigenspace idx.1) : X → ℂ) ∈
          φA.eigenspace idx.1 := (b_μ idx.1 sub_idx).2
      have hmemB : b_μ idx.1 sub_idx ∈ (ψ idx.1).eigenspace sub_idx.1 :=
        (hIntB idx.1).collectedBasis_mem (b_sub idx.1) sub_idx
      refine ⟨idx.1, sub_idx.1, ?_, ?_⟩
      · rw [hbi]; exact Module.End.mem_eigenspace_iff.mp hmemA
      · rw [hbi]
        have hψ_eq := Module.End.mem_eigenspace_iff.mp hmemB
        simpa [ψ] using congr_arg Subtype.val hψ_eq
    choose dA dB hdAB using hb_eig
    let s := Pi.basisFun ℂ X
    let S : (Matrix X X ℂ)ˣ :=
      ⟨s.toMatrix b, b.toMatrix s,
        s.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip s⟩
    have hconj_diag : ∀ (M : Matrix X X ℂ) (d : X → ℂ),
        (∀ i : X, M.toLin' (b i) = d i • b i) → (S⁻¹.1 * M * S.1).IsDiag := by
      intro M d hdM
      have hMm : M = LinearMap.toMatrix s s M.toLin' := by
        simp [s]
      have hS_eq : S⁻¹.1 * M * S.1 = Matrix.diagonal d := by
        change b.toMatrix s * M * s.toMatrix b = Matrix.diagonal d
        rw [hMm, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
        ext i j
        by_cases hij : i = j <;> simp [LinearMap.toMatrix_apply, hdM, hij]
      rw [hS_eq]
      exact Matrix.isDiag_diagonal d
    exact ⟨S, hconj_diag A dA (fun i ↦ (hdAB i).1), hconj_diag B dB (fun i ↦ (hdAB i).2)⟩

/-- Any pairwise commuting family `M : ι → Matrix X X ℂ` of normal matrices is simultaneously
unitarily diagonalizable by a single unitary matrix `U ∈ Matrix.unitaryGroup X ℂ`. -/
theorem exists_unitary_simultaneous_diag_of_commute {ι : Type*} (M : ι → Matrix X X ℂ)
    (hnorm : ∀ i, IsStarNormal (M i)) (hcomm : Pairwise (fun i j ↦ Commute (M i) (M j))) :
    ∃ U ∈ Matrix.unitaryGroup X ℂ, ∃ d : ι → X → ℂ,
      ∀ i, star U * M i * U = Matrix.diagonal (d i) :=
  TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal M hnorm hcomm

/-- Set-indexed simultaneous unitary diagonalization: for any set `S` of pairwise commuting normal
matrices in `Matrix X X ℂ`, there exists `U ∈ Matrix.unitaryGroup X ℂ` such that `star U * A * U`
is diagonal for every `A ∈ S`. -/
theorem exists_unitary_simultaneous_diag_of_set_commute (S : Set (Matrix X X ℂ))
    (hnorm : ∀ A ∈ S, IsStarNormal A) (hcomm : S.Pairwise Commute) :
    ∃ U ∈ Matrix.unitaryGroup X ℂ, ∀ A ∈ S, (star U * A * U).IsDiag := by
  obtain ⟨U, hU, d, hd⟩ := exists_unitary_simultaneous_diag_of_commute
    (fun A : S ↦ A.1) (fun A ↦ hnorm A.1 A.2)
    (fun A B hne ↦ hcomm A.2 B.2 (Subtype.coe_ne_coe.mpr hne))
  exact ⟨U, hU, fun A hA ↦ by rw [hd ⟨A, hA⟩]; exact Matrix.isDiag_diagonal _⟩

/-- A complex square matrix `A` is normal if and only if its conjugate transpose `Aᴴ` is a
polynomial `aeval A p` in `A`. -/
theorem isStarNormal_iff_conjTranspose_eq_aeval (A : Matrix X X ℂ) :
    IsStarNormal A ↔ ∃ p : ℂ[X], Aᴴ = aeval A p := by
  refine ⟨fun hA ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · have : IsStarNormal A := hA
    let S := A.charpoly.roots.toFinset
    let p : ℂ[X] := Lagrange.interpolate S id star
    refine ⟨p, ?_⟩
    have hA_sum : A = ∑ μ ∈ S, μ • eigenProj A μ := by
      simpa using aeval_eq_sum_eigenProj A Polynomial.X
    have hAh_sum : Aᴴ = ∑ μ ∈ S, star μ • eigenProj A μ := by
      conv_lhs => rw [hA_sum]
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by
        rw [Matrix.conjTranspose_smul, eigenProj_conjTranspose]
    rw [hAh_sum, aeval_eq_sum_eigenProj A p]
    exact Finset.sum_congr rfl fun μ hμ ↦ by
      have hev := Lagrange.eval_interpolate_at_node (star : ℂ → ℂ) injective_id.injOn hμ
      dsimp only [p, S, id_eq] at hev ⊢
      rw [hev]
  · refine ⟨?_⟩
    change Aᴴ * A = A * Aᴴ
    have hcomm :
        aeval A (Polynomial.X : ℂ[X]) * aeval A p =
          aeval A p * aeval A (Polynomial.X : ℂ[X]) := by
      rw [← map_mul, mul_comm, map_mul]
    rw [hp]
    simpa using hcomm.symm

end NormalAndDiagonalizable

/-! ### Part 4: Valency Multiplicity and Hoffman–McAndrew Polynomial Theorem -/

section HoffmanMcAndrew
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For a strongly connected `k`-regular digraph `G` on a nonempty finite vertex set `X`, the
degree `(k : ℂ)` has algebraic multiplicity `1` in `(G.adjMatrix ℂ).charpoly`. -/
theorem algMult_deg_eq_one [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    algMult (G.adjMatrix ℂ) (k : ℂ) = 1 := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · have : Unique X := uniqueOfSubsingleton (Classical.arbitrary X)
    have hdiag_eq : G.adjMatrix ℂ = Matrix.diagonal (fun _ : X ↦ (k : ℂ)) := by
      ext u v
      obtain rfl : u = default := Subsingleton.elim u default
      obtain rfl : v = default := Subsingleton.elim v default
      have hsum := hreg.sum_adjMatrix_row ℂ (default : X)
      rw [Finset.univ_unique, Finset.sum_singleton] at hsum
      simpa using hsum
    rw [algMult_def, hdiag_eq, Matrix.charpoly_diagonal, Finset.univ_unique,
      Finset.prod_singleton, Polynomial.rootMultiplicity_X_sub_C, ite_eq_left rfl]
  · have hirr : (G.adjMatrix ℝ).IsIrreducible :=
      (isStronglyConnected_iff_isIrreducible_adjMatrix G).mp hconn
    have hv_pos : ∀ x : X, (0 : ℝ) < const X 1 x := fun _ ↦ one_pos
    have hAv : G.adjMatrix ℝ *ᵥ const X 1 = (k : ℝ) • const X 1 := by
      rw [hreg.adjMatrix_mulVec_const, mul_one]
      ext x; simp
    have hk_cast : (k : ℂ) = ((k : ℝ) : ℂ) := by norm_cast
    rw [hk_cast, algMult_adjMatrix_ofReal]
    exact hirr.rootMultiplicity_charpoly_eq_one hv_pos hAv

/-- The Hoffman polynomial `|X| s(t) / s(k)` of a `k`-regular digraph `G`, where
`s(t) = minpoly ℂ (G.adjMatrix ℂ) /ₘ (t - k)`. -/
noncomputable def hoffmanPoly (G : Digraph X) (k : ℕ) : ℂ[X] :=
  let s := minpoly ℂ (G.adjMatrix ℂ) /ₘ (Polynomial.X - C (k : ℂ))
  C ((Fintype.card X : ℂ) / s.eval (k : ℂ)) * s

lemma hoffmanPoly_def (G : Digraph X) (k : ℕ) :
    hoffmanPoly G k =
      C ((Fintype.card X : ℂ) /
          (minpoly ℂ (G.adjMatrix ℂ) /ₘ (Polynomial.X - C (k : ℂ))).eval (k : ℂ)) *
        (minpoly ℂ (G.adjMatrix ℂ) /ₘ (Polynomial.X - C (k : ℂ))) := rfl

private lemma aeval_matrix_mulVec_of_mulVec_eq_smul {A : Matrix X X ℂ} {v : X → ℂ} {μ : ℂ}
    (hv : A *ᵥ v = μ • v) (p : ℂ[X]) :
    aeval A p *ᵥ v = p.eval μ • v := by
  have hlin : (A.toLin' : Module.End ℂ (X → ℂ)) v = μ • v := hv
  have hae := Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) hlin
  have hmap : Polynomial.aeval (A.toLin' : Module.End ℂ (X → ℂ)) p =
      (aeval A p).toLin' :=
    Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv'.toAlgHom A p
  rwa [hmap, Matrix.toLin'_apply] at hae

/-- **Hoffman–McAndrew minimal-degree polynomial theorem**: for a strongly connected `k`-regular
digraph `G` on a finite vertex set `X` with at least two vertices, setting
`s := minpoly ℂ (G.adjMatrix ℂ) /ₘ (X - C k)`, the minimal polynomial factors as
`minpoly ℂ A = (X - C k) * s` with `s(k) ≠ 0`, `hoffmanPoly G k` evaluates at `G.adjMatrix ℂ` to
the all-ones matrix `AssociationScheme.allOnes X ℂ`, and `hoffmanPoly G k` is the unique polynomial
of least degree satisfying `J = h(A)`. -/
theorem hoffman_mcandrew_min_poly [Nontrivial X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    let A := G.adjMatrix ℂ
    let s := minpoly ℂ A /ₘ (Polynomial.X - C (k : ℂ))
    minpoly ℂ A = (Polynomial.X - C (k : ℂ)) * s ∧
      s.eval (k : ℂ) ≠ 0 ∧
      AssociationScheme.allOnes X ℂ = aeval A (hoffmanPoly G k) ∧
      ∀ h : ℂ[X], AssociationScheme.allOnes X ℂ = aeval A h →
        (hoffmanPoly G k).natDegree ≤ h.natDegree ∧
          (h.natDegree ≤ (hoffmanPoly G k).natDegree → h = hoffmanPoly G k) := by
  let A := G.adjMatrix ℂ
  let μ := minpoly ℂ A
  let s := μ /ₘ (Polynomial.X - C (k : ℂ))
  let x₀ : X := Classical.arbitrary X
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hones : A *ᵥ const X (1 : ℂ) = (k : ℂ) • const X (1 : ℂ) := by
    rw [hreg.adjMatrix_mulVec_const, mul_one]; ext x; simp
  have hk_root : μ.IsRoot (k : ℂ) := by
    have h0 := aeval_matrix_mulVec_of_mulVec_eq_smul hones μ
    rw [minpoly.aeval ℂ A, Matrix.zero_mulVec] at h0
    have hx₀ := congr_fun h0 x₀
    simpa using hx₀.symm
  have hμ_fac : μ = (Polynomial.X - C (k : ℂ)) * s :=
    (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hk_root).symm
  have hs_eval_ne : s.eval (k : ℂ) ≠ 0 := by
    intro hs0
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hs0
    have hsq_dvd_μ : (Polynomial.X - C (k : ℂ)) ^ 2 ∣ μ := by
      refine ⟨r, ?_⟩
      rw [hμ_fac, hr, sq, mul_assoc]
    have hsq_dvd_cp : (Polynomial.X - C (k : ℂ)) ^ 2 ∣ A.charpoly :=
      hsq_dvd_μ.trans (minpoly.dvd ℂ A (Matrix.aeval_self_charpoly A))
    have hle2 : 2 ≤ algMult A (k : ℂ) := by
      rw [algMult_def]
      exact (Polynomial.le_rootMultiplicity_iff A.charpoly_monic.ne_zero).mpr hsq_dvd_cp
    have halg1 : algMult A (k : ℂ) = 1 := algMult_deg_eq_one hconn hreg
    omega
  have hs_ne : s ≠ 0 := fun hs0 ↦ hs_eval_ne (by simp [hs0])
  let M : Matrix X X ℂ := aeval A s
  have hX_aeval : aeval A (Polynomial.X - C (k : ℂ)) = A - (k : ℂ) • (1 : Matrix X X ℂ) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hAM : A * M = (k : ℂ) • M := by
    have h0 : (A - (k : ℂ) • (1 : Matrix X X ℂ)) * M = 0 := by
      rw [← hX_aeval, ← map_mul, ← hμ_fac, minpoly.aeval ℂ A]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at h0
    exact h0
  have hMA : M * A = (k : ℂ) • M := by
    have h0 : M * (A - (k : ℂ) • (1 : Matrix X X ℂ)) = 0 := by
      rw [← hX_aeval, ← map_mul, mul_comm, ← hμ_fac, minpoly.aeval ℂ A]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_zero] at h0
    exact h0
  have hcol_const : ∀ x y z : X, M x z = M y z := by
    intro x y z
    let col_z : X → ℂ := fun u ↦ M u z
    have hcol : A *ᵥ col_z = (k : ℂ) • col_z := by
      ext u
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, col_z] using
        congr_fun (congr_fun hAM u) z
    exact const_of_adjMatrix_mulVec_eq_deg hconn hreg hcol x y
  have hrow_const : ∀ x y z : X, M x y = M x z := by
    intro x y z
    let row_x : X → ℂ := fun u ↦ M x u
    have htr : G.reverse.adjMatrix ℂ * Mᵀ = (k : ℂ) • Mᵀ := by
      have ht := congr_arg Matrix.transpose hMA
      simpa [Matrix.transpose_mul, Matrix.transpose_smul, Digraph.adjMatrix_transpose, A] using ht
    have hrow : G.reverse.adjMatrix ℂ *ᵥ row_x = (k : ℂ) • row_x := by
      ext u
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, row_x] using
        congr_fun (congr_fun htr u) x
    exact const_of_adjMatrix_mulVec_eq_deg hconn.reverse
      (Digraph.isRegularOfDegree_reverse_iff.mpr hreg) hrow y z
  let α : ℂ := M x₀ x₀
  have hM_eq : M = α • AssociationScheme.allOnes X ℂ := by
    ext x y
    rw [Matrix.smul_apply, AssociationScheme.allOnes_apply, smul_eq_mul, mul_one]
    exact (hrow_const x y x₀).trans (hcol_const x x₀ x₀)
  have hα_eq : α * (Fintype.card X : ℂ) = s.eval (k : ℂ) := by
    have hlhs := aeval_matrix_mulVec_of_mulVec_eq_smul hones s
    change M *ᵥ const X (1 : ℂ) = s.eval (k : ℂ) • const X (1 : ℂ) at hlhs
    rw [hM_eq] at hlhs
    have hx₀ := congr_fun hlhs x₀
    simpa [Matrix.smul_mulVec, Matrix.mulVec, dotProduct, AssociationScheme.allOnes_apply,
      mul_comm] using hx₀
  have hJ_eq : AssociationScheme.allOnes X ℂ = aeval A (hoffmanPoly G k) := by
    rw [hoffmanPoly_def, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul]
    change AssociationScheme.allOnes X ℂ = ((Fintype.card X : ℂ) / s.eval (k : ℂ)) • M
    rw [hM_eq, smul_smul, ← hα_eq]
    have hcoeff : ((Fintype.card X : ℂ) / (α * (Fintype.card X : ℂ))) * α = 1 := by
      have hα_ne : α ≠ 0 := fun h0 ↦ hs_eval_ne (by rw [← hα_eq, h0, zero_mul])
      field_simp [hcard_ne, hα_ne]
    rw [hcoeff, one_smul]
  have hh0_deg : (hoffmanPoly G k).natDegree = s.natDegree := by
    rw [hoffmanPoly_def, Polynomial.natDegree_C_mul (div_ne_zero hcard_ne hs_eval_ne)]
  have hμ_deg : μ.natDegree = (hoffmanPoly G k).natDegree + 1 := by
    rw [hμ_fac, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hs_ne,
      Polynomial.natDegree_X_sub_C, hh0_deg, add_comm]
  refine ⟨hμ_fac, hs_eval_ne, hJ_eq, fun h hh ↦ ?_⟩
  have hmin : ∀ hne : h ≠ hoffmanPoly G k, (hoffmanPoly G k).natDegree < h.natDegree := by
    intro hne
    have hsub_ne : h - hoffmanPoly G k ≠ 0 := sub_ne_zero.mpr hne
    have hae0 : aeval A (h - hoffmanPoly G k) = 0 := by
      rw [map_sub, ← hh, ← hJ_eq, sub_self]
    have hdvd : μ ∣ h - hoffmanPoly G k := minpoly.dvd ℂ A hae0
    have hle1 : μ.natDegree ≤ (h - hoffmanPoly G k).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hsub_ne
    have hle2 : (h - hoffmanPoly G k).natDegree ≤ max h.natDegree (hoffmanPoly G k).natDegree :=
      Polynomial.natDegree_sub_le h (hoffmanPoly G k)
    rw [hμ_deg] at hle1
    omega
  refine ⟨?_, fun hle ↦ by_contra fun hne ↦ Nat.not_lt.mpr hle (hmin hne)⟩
  by_cases hne : h = hoffmanPoly G k
  · rw [hne]
  · exact (hmin hne).le

/-- **Hoffman–McAndrew theorem**: for a digraph `G` on a finite vertex set `X` with at least two
vertices, the all-ones matrix `AssociationScheme.allOnes X ℂ` is a polynomial in `G.adjMatrix ℂ` if
and only if `G` is strongly connected and `k`-regular for some positive integer `k > 0`. -/
theorem hoffman_mcandrew_iff [Nontrivial X] (G : Digraph X) :
    (∃ h : ℂ[X], AssociationScheme.allOnes X ℂ = aeval (G.adjMatrix ℂ) h) ↔
      G.IsStronglyConnected ∧ ∃ k : ℕ, 0 < k ∧ G.IsRegularOfDegree k := by
  let A := G.adjMatrix ℂ
  let J := AssociationScheme.allOnes X ℂ
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨hconn, k, _, hreg⟩ ↦
    ⟨hoffmanPoly G k, (hoffman_mcandrew_min_poly hconn hreg).2.2.1⟩⟩
  have hAJ_eq_JA : A * J = J * A := by
    have hcomm :
        aeval A (Polynomial.X : ℂ[X]) * aeval A h =
          aeval A h * aeval A (Polynomial.X : ℂ[X]) := by
      rw [← map_mul, mul_comm, map_mul]
    change A * J = J * A
    rw [show J = aeval A h from hh]
    simpa using hcomm
  have hout_eq_in : ∀ x y : X, G.outDegree x = G.inDegree y := by
    intro x y
    have hxy := congr_fun (congr_fun hAJ_eq_JA x) y
    have hlhs : (A * J) x y = (G.outDegree x : ℂ) := by
      simp [A, J, Matrix.mul_apply, AssociationScheme.allOnes_apply, G.sum_adjMatrix_row ℂ x]
    have hrhs : (J * A) x y = (G.inDegree y : ℂ) := by
      simp [A, J, Matrix.mul_apply, AssociationScheme.allOnes_apply, G.sum_adjMatrix_col ℂ y]
    rw [hlhs, hrhs] at hxy
    exact Nat.cast_inj.mp hxy
  let x₀ : X := Classical.arbitrary X
  let k : ℕ := G.inDegree x₀
  have hreg : G.IsRegularOfDegree k := fun x ↦
    ⟨hout_eq_in x x₀, (hout_eq_in x₀ x).symm.trans (hout_eq_in x₀ x₀)⟩
  have hconn : G.IsStronglyConnected := by
    intro u v
    by_cases huv : u = v
    · subst huv; exact .refl
    · have h1 : (aeval A h) u v = 1 := by
        rw [← hh]; simp [AssociationScheme.allOnes_apply]
      have hex_pow : ∃ m : ℕ, 1 ≤ m ∧ (A ^ m) u v ≠ 0 := by
        by_contra hnone
        push Not at hnone
        rw [Polynomial.aeval_eq_sum_range] at h1
        have hsum0 : (∑ m ∈ Finset.range (h.natDegree + 1), h.coeff m • A ^ m) u v = 0 := by
          rw [Matrix.sum_apply]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [Matrix.smul_apply, smul_eq_mul]
          rcases eq_or_ne m 0 with rfl | hm0
          · simp [pow_zero, huv]
          · rw [hnone m (Nat.one_le_iff_ne_zero.mpr hm0), mul_zero]
        rw [hsum0] at h1
        exact zero_ne_one h1
      obtain ⟨m, _, hpow_ne⟩ := hex_pow
      obtain ⟨p, -⟩ :=
        (G.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk ℂ m u v).mp hpow_ne
      exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
  have hk_pos : 0 < k := by
    obtain ⟨y₀, hy₀⟩ := exists_ne x₀
    have hex_in : ∃ w : X, G.Adj w y₀ := by
      cases hconn x₀ y₀ with
      | refl => exact (hy₀ rfl).elim
      | @tail w _ _ hwy => exact ⟨w, hwy⟩
    obtain ⟨w, hw⟩ := hex_in
    have hpos : (0 : ℝ) < (k : ℝ) := by
      rw [← hreg.sum_adjMatrix_col ℝ y₀]
      refine Finset.sum_pos' (fun z _ ↦ ?_) ⟨w, mem_univ w, ?_⟩
      · classical rw [Digraph.adjMatrix_apply]; split_ifs <;> positivity
      · rw [G.adjMatrix_apply_of_adj hw]; exact one_pos
    exact Nat.cast_pos.mp hpos
  exact ⟨hconn, k, hk_pos, hreg⟩

end HoffmanMcAndrew

/-! ### Part 5: Weakly Connected Components and Valency Multiplicity -/

section ConnectedComponentsMultiplicity
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private lemma const_on_wcc_of_adjMatrix_mulVec_eq_deg {G : Digraph X} {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {v : X → ℂ}
    (hv : G.adjMatrix ℂ *ᵥ v = (k : ℂ) • v) {x y : X} (hxy : G.toWCC x = G.toWCC y) :
    v x = v y := by
  classical
  have hbal : G.IsBalanced := fun z ↦ (hreg.inDegree_eq z).trans (hreg.outDegree_eq z).symm
  let C : G.WCC := G.toWCC x
  have hreal_const : ∀ f : X → ℝ,
      (∀ u : X, ∑ w : X, G.adjMatrix ℝ u w * f w = (k : ℝ) * f u) → f x = f y := by
    intro f hf
    obtain ⟨x₀, hx₀C, hx₀_max⟩ := Finset.exists_max_image C.finset f C.finset_nonempty
    have hstep : ∀ u w : X, u ∈ C.finset → f u = f x₀ → G.Adj u w → f w = f x₀ := by
      intro u w huC hfu hadj
      have hwC : w ∈ C.finset := Digraph.WCC.mem_finset_of_adj_left huC hadj
      by_contra hfw_ne
      have hfw_lt : f w < f x₀ := lt_of_le_of_ne (hx₀_max w hwC) hfw_ne
      have hsum_lt : ∑ z : X, G.adjMatrix ℝ u z * f z < ∑ z : X, G.adjMatrix ℝ u z * f x₀ := by
        refine Finset.sum_lt_sum (fun z _ ↦ ?_) ⟨w, mem_univ w, ?_⟩
        · by_cases huz : G.Adj u z
          · have hzC : z ∈ C.finset := Digraph.WCC.mem_finset_of_adj_left huC huz
            rw [G.adjMatrix_apply_of_adj huz, one_mul, one_mul]
            exact hx₀_max z hzC
          · rw [G.adjMatrix_apply_of_not_adj huz, zero_mul, zero_mul]
        · rw [G.adjMatrix_apply_of_adj hadj, one_mul, one_mul]; exact hfw_lt
      rw [hf u, ← Finset.sum_mul, hreg.sum_adjMatrix_row ℝ u, hfu] at hsum_lt
      exact lt_irrefl _ hsum_lt
    have hreach : ∀ z : X, ReflTransGen G.Adj x₀ z → z ∈ C.finset ∧ f z = f x₀ := fun z hz ↦ by
      induction hz with
      | refl => exact ⟨hx₀C, rfl⟩
      | @tail a b _ hab ih =>
        exact ⟨Digraph.WCC.mem_finset_of_adj_left ih.1 hab, hstep a b ih.1 ih.2 hab⟩
    have hreach_x : ReflTransGen G.Adj x₀ x :=
      hbal.reflTransGen_iff_reachable.mpr
        (Digraph.toWCC_eq_iff_reachable.mp (Digraph.WCC.mem_finset.mp hx₀C))
    have hreach_y : ReflTransGen G.Adj x₀ y :=
      hbal.reflTransGen_iff_reachable.mpr
        (Digraph.toWCC_eq_iff_reachable.mp ((Digraph.WCC.mem_finset.mp hx₀C).trans hxy))
    rw [(hreach x hreach_x).2, (hreach y hreach_y).2]
  have hre_eq : ∀ u : X, ∑ w : X, G.adjMatrix ℝ u w * (v w).re = (k : ℝ) * (v u).re := fun u ↦ by
    have hu := congr_arg Complex.re (congr_fun hv u)
    have hku : (((k : ℂ) • v) u).re = (k : ℝ) * (v u).re := by
      change ((k : ℂ) * v u).re = (k : ℝ) * (v u).re
      have hcast : (k : ℂ) = ((k : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    rw [← hku, ← hu]
    simp only [Matrix.mulVec, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [← G.ofReal_adjMatrix_apply u w, Complex.re_ofReal_mul]
  have him_eq : ∀ u : X, ∑ w : X, G.adjMatrix ℝ u w * (v w).im = (k : ℝ) * (v u).im := fun u ↦ by
    have hu := congr_arg Complex.im (congr_fun hv u)
    have hku : (((k : ℂ) • v) u).im = (k : ℝ) * (v u).im := by
      change ((k : ℂ) * v u).im = (k : ℝ) * (v u).im
      have hcast : (k : ℂ) = ((k : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.im_ofReal_mul]
    rw [← hku, ← hu]
    simp only [Matrix.mulVec, dotProduct, Complex.im_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [← G.ofReal_adjMatrix_apply u w, Complex.im_ofReal_mul]
  exact Complex.ext (hreal_const _ hre_eq) (hreal_const _ him_eq)

/-- For a `k`-regular digraph `G` on a finite vertex set `X` with diagonalizable complex adjacency
matrix, the number `Nat.card G.WCC` of weakly connected components of `G` equals the algebraic
multiplicity of `(k : ℂ)` in `(G.adjMatrix ℂ).charpoly`. -/
theorem natCard_wcc_eq_algMult_deg {G : Digraph X} {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiag : (G.adjMatrix ℂ).IsDiagonalizable) :
    Nat.card G.WCC = algMult (G.adjMatrix ℂ) (k : ℂ) := by
  classical
  let _ : Fintype G.WCC := Fintype.ofFinite G.WCC
  rw [Nat.card_eq_fintype_card, (isDiagonalizable_iff_algMult_eq_geomMult (G.adjMatrix ℂ)).mp hdiag,
    geomMult_def]
  let E := Module.End.eigenspace (G.adjMatrix ℂ).toLin' (k : ℂ)
  have hmem : ∀ f : G.WCC → ℂ, (fun x : X ↦ f (G.toWCC x)) ∈ E := by
    intro f
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ y : X, G.adjMatrix ℂ x y * f (G.toWCC y) =
        ∑ y : X, G.adjMatrix ℂ x y * f (G.toWCC x) :=
      Finset.sum_congr rfl fun y _ ↦ by
        by_cases hxy : G.Adj x y
        · rw [Digraph.toWCC_eq_of_adj hxy]
        · rw [G.adjMatrix_apply_of_not_adj hxy, zero_mul, zero_mul]
    rw [hsum, ← Finset.sum_mul, hreg.sum_adjMatrix_row ℂ x]
  let φ : (G.WCC → ℂ) →ₗ[ℂ] E :=
    { toFun := fun f ↦ ⟨fun x ↦ f (G.toWCC x), hmem f⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  have hbij : Bijective φ := by
    refine ⟨fun f₁ f₂ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · funext C
      obtain ⟨x, rfl⟩ := G.toWCC_surjective C
      exact congr_fun (congr_arg Subtype.val h) x
    · have hv' : G.adjMatrix ℂ *ᵥ v = (k : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
      let f : G.WCC → ℂ := fun C ↦ v C.carrier_nonempty.some
      refine ⟨f, Subtype.ext (funext fun x ↦ ?_)⟩
      change v (G.toWCC x).carrier_nonempty.some = v x
      have hsome : G.toWCC (G.toWCC x).carrier_nonempty.some = G.toWCC x :=
        (G.toWCC x).carrier_nonempty.some_mem
      exact const_on_wcc_of_adjMatrix_mulVec_eq_deg hreg hv' hsome
  have hequiv := LinearEquiv.ofBijective φ hbij
  rw [← hequiv.finrank_eq, Module.finrank_pi]

/-- Equivalence form of `natCard_wcc_eq_algMult_deg`: for a diagonalizable `k`-regular digraph `G`,
`Nat.card G.WCC = ℓ` if and only if `algMult (G.adjMatrix ℂ) (k : ℂ) = ℓ`. -/
theorem natCard_wcc_eq_iff_algMult_deg_eq {G : Digraph X} {k ℓ : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiag : (G.adjMatrix ℂ).IsDiagonalizable) :
    Nat.card G.WCC = ℓ ↔ algMult (G.adjMatrix ℂ) (k : ℂ) = ℓ := by
  rw [natCard_wcc_eq_algMult_deg hreg hdiag]

/-- For a `k`-regular digraph `G` on a finite vertex set `X` with `[Fintype G.WCC]` and
diagonalizable complex adjacency matrix, `Fintype.card G.WCC` equals the algebraic multiplicity of
`(k : ℂ)` in `(G.adjMatrix ℂ).charpoly`. -/
theorem card_wcc_eq_algMult_deg {G : Digraph X} [Fintype G.WCC] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiag : (G.adjMatrix ℂ).IsDiagonalizable) :
    Fintype.card G.WCC = algMult (G.adjMatrix ℂ) (k : ℂ) := by
  rw [← Nat.card_eq_fintype_card, natCard_wcc_eq_algMult_deg hreg hdiag]

/-- For a `k`-regular digraph `G` on a finite vertex set `X` with `[Fintype G.WCC]` and
diagonalizable complex adjacency matrix, `G` has `ℓ` weakly connected components if and only if
the algebraic multiplicity of the eigenvalue `(k : ℂ)` is `ℓ`. -/
theorem card_wcc_eq_iff_algMult_deg_eq {G : Digraph X} [Fintype G.WCC] {k ℓ : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiag : (G.adjMatrix ℂ).IsDiagonalizable) :
    Fintype.card G.WCC = ℓ ↔ algMult (G.adjMatrix ℂ) (k : ℂ) = ℓ := by
  rw [card_wcc_eq_algMult_deg hreg hdiag]

end ConnectedComponentsMultiplicity

end Papers.arxiv_2404_03910
