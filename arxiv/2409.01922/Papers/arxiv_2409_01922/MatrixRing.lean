module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân,
   "A complete classification of perfect unitary Cayley graphs", arXiv:2409.01922,
   https://arxiv.org/abs/2409.01922. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CayleyBipartite
public import PaperLib.Combinatorics.SimpleGraph.PerfectProd
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.LinearAlgebra.Matrix.SumOfUnits
public import Papers.arxiv_2409_01922.Defs

import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 3: Unitary Cayley Graphs of Matrix Rings over Finite Fields

Formalization of Section 3 (`R` is a matrix ring `M_d(F)`, `d ≥ 2`, `F` a finite field) of
Mináč–Nguyen–Tân (`arXiv:2409.01922`):

1. **Diagonal embedding obstruction (Proposition 3.2)**:
   `unitaryCayleyGraphDiagonalEmbedding` embeds `unitaryCayleyGraph (Fin d → F)` as an induced
   subgraph of `unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)`, yielding
   `eq_two_or_card_eq_two_of_isPerfect_unitaryCayleyGraph_matrix` (`d = 2` or `|F| = 2`).
2. **Non-bipartiteness of `G_{M_d(F)}` (Lemma 3.3, Lemma 3.4, Proposition 3.5)**:
   `isBipartite_mulCayley_iff_exists_index_two_of_symmetric`, `exists_isUnit_add_eq_matrix`, and
   `not_isBipartite_unitaryCayleyGraph_matrix`.
3. **Induced `5`-cycles in non-perfect matrix rings (Propositions 3.6, 3.7, and 3.8)**:
   * `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two` (`char(F) ≠ 2`,
     including the concrete `M_2(𝔽_3)` witness);
   * `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_eq_two` (`char(F) = 2` and
     `F ≠ 𝔽_2`);
   * `hasInducedCycle_five_unitaryCayleyGraph_matrix_zmod_two_of_three_le` (`d ≥ 3` over `𝔽_2` via
     `0 → I + A → A → I + A + Bᵀ → I + B` and tridiagonal determinant recurrence, plus the
     general finite-field version `hasInducedCycle_five_unitaryCayleyGraph_matrix_of_three_le`).
4. **Perfection of `G_{M_2(𝔽_2)}` and complete classification for matrix rings (Theorem 3.9)**:
   `unitaryCayleyGraph_matrix_two_zmod_two_iso_boxProd` establishes an explicit graph isomorphism
   `unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2)) ≃g K₄ □ K₄`, proving
   `isPerfect_unitaryCayleyGraph_matrix_two_zmod_two` under standard Lean axioms and concluding
   `isPerfect_unitaryCayleyGraph_matrix_iff`.

## Main declarations

* `Papers.arxiv_2409_01922.unitaryCayleyGraphDiagonalEmbedding`,
  `Papers.arxiv_2409_01922.not_isPerfect_unitaryCayleyGraph_matrix_of_three_le_of_card_ne_two`,
  `Papers.arxiv_2409_01922.eq_two_or_card_eq_two_of_isPerfect_unitaryCayleyGraph_matrix`.
* `Papers.arxiv_2409_01922.isBipartite_mulCayley_iff_exists_index_two_of_symmetric`,
  `Papers.arxiv_2409_01922.exists_isUnit_add_eq_matrix`,
  `Papers.arxiv_2409_01922.not_isBipartite_unitaryCayleyGraph_matrix`.
* `Papers.arxiv_2409_01922.hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two`,
  `Papers.arxiv_2409_01922.hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_three`,
  `Papers.arxiv_2409_01922.hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_eq_two`,
  `Papers.arxiv_2409_01922.hasInducedCycle_five_unitaryCayleyGraph_matrix_zmod_two_of_three_le`,
  `Papers.arxiv_2409_01922.hasInducedCycle_five_unitaryCayleyGraph_matrix_of_three_le`.
* `Papers.arxiv_2409_01922.unitaryCayleyGraph_matrix_two_zmod_two_iso_boxProd`,
  `Papers.arxiv_2409_01922.isPerfect_unitaryCayleyGraph_matrix_two_zmod_two`,
  `Papers.arxiv_2409_01922.fieldEquivZModTwoOfCardEqTwo`,
  `Papers.arxiv_2409_01922.isPerfect_unitaryCayleyGraph_matrix_iff`.

## Source correspondence

`perfect_unitary_cayley.tex` (`arXiv:2409.01922`, Section 3):
* Proposition 3.2: `unitaryCayleyGraphDiagonalEmbedding`,
  `eq_two_or_card_eq_two_of_isPerfect_unitaryCayleyGraph_matrix`.
* `\label{lem:bipartite}` (Lemma 3.3): `isBipartite_mulCayley_iff_exists_index_two_of_symmetric`.
* `\label{lem:sum_of_two}` (Lemma 3.4): `exists_isUnit_add_eq_matrix`.
* Proposition 3.5: `not_isBipartite_unitaryCayleyGraph_matrix`.
* Proposition 3.6: `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two`,
  `not_isPerfect_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two`.
* Proposition 3.7: `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_eq_two`,
  `not_isPerfect_unitaryCayleyGraph_matrix_two_of_ringChar_eq_two`.
* Proposition 3.8: `hasInducedCycle_five_unitaryCayleyGraph_matrix_zmod_two_of_three_le`,
  `hasInducedCycle_five_unitaryCayleyGraph_matrix_of_three_le`,
  `not_isPerfect_unitaryCayleyGraph_matrix_zmod_two_of_three_le`.
* Theorem 3.9: `isPerfect_unitaryCayleyGraph_matrix_iff`.
-/

public section

namespace Papers.arxiv_2409_01922

section DiagonalEmbedding

private lemma isUnit_pi_field_iff {ι : Type*} {F : Type*} [Field F] (v : ι → F) :
    IsUnit v ↔ ∀ i, v i ≠ 0 := by
  refine ⟨fun hu i h0 ↦ ?_, fun hne ↦ ?_⟩
  · have h1 := congrFun hu.unit.mul_inv i
    simp [h0] at h1
  · exact ⟨⟨v, fun i ↦ (v i)⁻¹,
      funext fun i ↦ mul_inv_cancel₀ (hne i),
      funext fun i ↦ inv_mul_cancel₀ (hne i)⟩, rfl⟩

/-- Diagonal ring embedding `(Fin d → F) →+* Matrix (Fin d) (Fin d) F` induces an
induced-subgraph embedding
`unitaryCayleyGraph (Fin d → F) ↪g unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)`. -/
def unitaryCayleyGraphDiagonalEmbedding (d : ℕ) (F : Type*) [Field F] :
    unitaryCayleyGraph (Fin d → F) ↪g unitaryCayleyGraph (Matrix (Fin d) (Fin d) F) :=
  unitaryCayleyGraphRingHomEmbedding (Matrix.diagonalRingHom (Fin d) F)
    Matrix.diagonal_injective fun v hu ↦ by
      rw [Matrix.diagonalRingHom_apply, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
        isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hu
      exact (isUnit_pi_field_iff v).mpr fun i ↦ hu i (Finset.mem_univ i)

private noncomputable def tensorPowThreeToFinPiEmbedding {d : ℕ} (hd : 3 ≤ d) {F : Type*} [Field F]
    [Fintype F] (h3F : 3 ≤ Fintype.card F) :
    ((⊤ : SimpleGraph (Fin 3)).tensorPow 3) ↪g unitaryCayleyGraph (Fin d → F) :=
  let eF : Fin 3 ↪ F :=
    ⟨fun i ↦ (Fintype.equivFin F).symm ⟨i.val, by omega⟩, fun i j hij ↦ by
      have hmk := (Fintype.equivFin F).symm.injective hij
      exact Fin.ext (Fin.mk.inj hmk)⟩
  let f : (Fin 3 → Fin 3) → (Fin d → F) :=
    fun x i ↦ if h : i.val < 3 then eF (x ⟨i.val, h⟩) else eF (x 0)
  { toFun := f
    inj' := fun x y hxy ↦ by
      ext k
      have hk := congrFun hxy ⟨k.val, by omega⟩
      dsimp only [f] at hk
      split_ifs at hk with h
      · exact Fin.val_eq_of_eq (eF.injective hk)
      · omega
    map_rel_iff' := fun {x y} ↦ by
      rw [SimpleGraph.tensorPow_adj_of_pos (by omega), unitaryCayleyGraph_adj, isUnit_pi_field_iff]
      simp only [SimpleGraph.top_adj, ne_eq, Pi.sub_apply, sub_ne_zero]
      change (f x ≠ f y ∧ ∀ i, f x i ≠ f y i) ↔ ∀ k, x k ≠ y k
      refine ⟨fun ⟨_, hall⟩ k ↦ ?_, fun hall ↦ ⟨?_, fun i ↦ ?_⟩⟩
      · have hk := hall ⟨k.val, by omega⟩
        dsimp only [f] at hk
        split_ifs at hk with h
        · exact fun hxk ↦ hk (congrArg eF hxk)
        · omega
      · intro hxy
        have h0 := congrFun hxy ⟨0, by omega⟩
        dsimp only [f] at h0
        split_ifs at h0 with h
        · exact hall 0 (eF.injective h0)
        · omega
      · dsimp only [f]
        split_ifs with hi
        · exact fun h ↦ hall ⟨i.val, hi⟩ (eF.injective h)
        · exact fun h ↦ hall 0 (eF.injective h) }

/-- When `3 ≤ d` and `F` is a finite field with `Fintype.card F ≠ 2`, `unitaryCayleyGraph
(Matrix (Fin d) (Fin d) F)` contains an induced `5`-cycle and is therefore not perfect. -/
theorem not_isPerfect_unitaryCayleyGraph_matrix_of_three_le_of_card_ne_two
    {d : ℕ} (hd : 3 ≤ d) {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F ≠ 2) :
    ¬ (unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)).IsPerfect := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have h3F : 3 ≤ Fintype.card F := by omega
  intro hperf
  exact SimpleGraph.not_isPerfect_top_fin_three_tensorPow_three
    (((unitaryCayleyGraphDiagonalEmbedding d F).comp
      (tensorPowThreeToFinPiEmbedding hd h3F)).isPerfect hperf)

/-- **Proposition 3.2**: for `2 ≤ d` and a finite field `F`, if
`unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)` is perfect, then `d = 2` or `Fintype.card F = 2`. -/
theorem eq_two_or_card_eq_two_of_isPerfect_unitaryCayleyGraph_matrix
    {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] [Fintype F]
    (hperf : (unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)).IsPerfect) :
    d = 2 ∨ Fintype.card F = 2 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hd2, hcard2⟩
  exact not_isPerfect_unitaryCayleyGraph_matrix_of_three_le_of_card_ne_two (by omega) hcard2 hperf

end DiagonalEmbedding

section NotBipartite

/-- **Lemma 3.3 (`\label{lem:bipartite}`)**: let `G` be a nontrivial group and `S` a
symmetric subset of `G` with `1 ∉ S` such that `SimpleGraph.mulCayley S` is connected. Then
`SimpleGraph.mulCayley S` is bipartite if and only if there exists an index-`2` subgroup `H` of `G`
disjoint from `S`. -/
theorem isBipartite_mulCayley_iff_exists_index_two_of_symmetric
    {G : Type*} [Group G] [Nontrivial G] (S : Set G) (_hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (h1 : (1 : G) ∉ S) (hconn : (SimpleGraph.mulCayley S).Connected) :
    (SimpleGraph.mulCayley S).IsBipartite ↔
      ∃ H : Subgroup G, H.index = 2 ∧ Disjoint (H : Set G) S :=
  SimpleGraph.isBipartite_mulCayley_iff_exists_index_two_of_notMem hconn h1

/-- **Lemma 3.4 (`\label{lem:sum_of_two}`)**: over any field `F`, if `2 ≤ d`, then every matrix in
`Matrix (Fin d) (Fin d) F` can be written as a sum of two invertible matrices. -/
theorem exists_isUnit_add_eq_matrix {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (M : Matrix (Fin d) (Fin d) F) :
    ∃ A B : Matrix (Fin d) (Fin d) F, IsUnit A ∧ IsUnit B ∧ A + B = M :=
  Matrix.exists_isUnit_add_eq hd M

/-- **Proposition 3.5**: if `2 ≤ d` and `F` is a field, then
`unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)` is not bipartite. -/
theorem not_isBipartite_unitaryCayleyGraph_matrix {d : ℕ} (hd : 2 ≤ d) (F : Type*) [Field F] :
    ¬ (unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)).IsBipartite := by
  have : NeZero d := ⟨by omega⟩
  have h01 : (0 : Matrix (Fin d) (Fin d) F) ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have : Nontrivial (Matrix (Fin d) (Fin d) F) := ⟨⟨0, 1, h01⟩⟩
  rw [unitaryCayleyGraph_eq_addCayley]
  exact SimpleGraph.not_isBipartite_addCayley_of_forall_exists_add_mem not_isUnit_zero fun M ↦ by
    obtain ⟨A, B, hA, hB, hsum⟩ := Matrix.exists_isUnit_add_eq hd M
    exact ⟨A, hA, B, hB, hsum⟩

end NotBipartite

section TwoByTwoCycles

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private lemma mat2_sub {R : Type*} [Sub R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl

private lemma isUnit_mat2_iff {F : Type*} [Field F] (a b c d : F) :
    IsUnit (mat2 a b c d) ↔ a * d - b * c ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_mat2, isUnit_iff_ne_zero]

private lemma adj_mat2_iff {F : Type*} [Field F] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F) :
    (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) F)).Adj
      (mat2 a₁ b₁ c₁ d₁) (mat2 a₂ b₂ c₂ d₂) ↔
      (a₁ - a₂) * (d₁ - d₂) - (b₁ - b₂) * (c₁ - c₂) ≠ 0 := by
  rw [unitaryCayleyGraph_adj_of_nontrivial, mat2_sub, isUnit_mat2_iff]

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (h : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).1 (by exact_mod_cast h2)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · exact h ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp hdvd).symm
  · rw [h0] at hdvd
    omega

/-- **Proposition 3.6 (induced `5`-cycle)**: if `F` is a field with `ringChar F ≠ 2`, then
`unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) F)` contains an induced `5`-cycle. -/
theorem hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two
    {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) F)).HasInducedCycle 5 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  rw [SimpleGraph.hasInducedCycle_five_iff]
  refine ⟨mat2 0 0 0 0, mat2 2 1 1 0, mat2 (-2) (-2) (-1) (-1),
    mat2 (-1) (-2) (-1) (-2), mat2 (-2) (-1) (-1) (-1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adj_mat2_iff]; intro h; apply one_ne_zero (α := F); linear_combination -h
  · rw [adj_mat2_iff]; intro h; apply h2; linear_combination -h
  · rw [adj_mat2_iff]; intro h; apply one_ne_zero (α := F); linear_combination -h
  · rw [adj_mat2_iff]; intro h; apply one_ne_zero (α := F); linear_combination -h
  · rw [adj_mat2_iff]; intro h; apply one_ne_zero (α := F); linear_combination h
  · rw [adj_mat2_iff]; push Not; ring
  · rw [adj_mat2_iff]; push Not; ring
  · rw [adj_mat2_iff]; push Not; ring
  · rw [adj_mat2_iff]; push Not; ring
  · rw [adj_mat2_iff]; push Not; ring

/-- Concrete `M_2(𝔽_3)` witness from Section 3:
`unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 3))` contains an induced `5`-cycle. -/
theorem hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_three :
    (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 3))).HasInducedCycle 5 :=
  hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two (by
    rw [ZMod.ringChar_zmod_n]; decide)

/-- **Proposition 3.6**: if `F` is a field with `ringChar F ≠ 2`, then
`unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) F)` is not perfect. -/
theorem not_isPerfect_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two
    {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    ¬ (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) F)).IsPerfect := fun hperf ↦ by
  obtain ⟨emb⟩ := hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two hchar
  exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
    (by decide) le_rfl (emb.isPerfect hperf)

/-- **Proposition 3.7 (induced `5`-cycle)**: if `F` is a field with `ringChar F = 2` and an
element `z ∈ F \ {0, 1}`, then `unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) F)` contains an
induced `5`-cycle. -/
theorem hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_eq_two
    {F : Type*} [Field F] (hchar : ringChar F = 2) {z : F} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) F)).HasInducedCycle 5 := by
  have h2 : (2 : F) = 0 := by exact_mod_cast (ringChar.spec F 2).2 (hchar ▸ dvd_rfl)
  have hz1_ne : z + 1 ≠ 0 := by
    intro h
    apply hz1
    calc
      z = z + 1 + 1 - (2 : F) := by ring
      _ = 0 + 1 - 0 := by rw [h, h2]
      _ = 1 := by ring
  rw [SimpleGraph.hasInducedCycle_five_iff]
  refine ⟨mat2 0 0 0 0, mat2 1 0 1 1, mat2 (z + 1) 0 1 0,
    mat2 1 (z + 1) 1 (z + 1), mat2 (z + 1) 1 1 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adj_mat2_iff]; intro h; apply one_ne_zero (α := F); linear_combination h
  · rw [adj_mat2_iff]; intro h; apply hz0; linear_combination -h
  · rw [adj_mat2_iff]; intro h; apply mul_ne_zero hz0 hz1_ne; linear_combination -h
  · rw [adj_mat2_iff]; intro h; apply mul_ne_zero hz0 hz0; linear_combination -h
  · rw [adj_mat2_iff]; intro h; apply hz0; linear_combination h
  · rw [adj_mat2_iff]; push Not; ring
  · rw [adj_mat2_iff]; push Not; ring
  · rw [adj_mat2_iff]; push Not; ring
  · rw [adj_mat2_iff]; push Not; ring
  · rw [adj_mat2_iff]; push Not; ring

/-- **Proposition 3.7**: if `F` is a finite field with `ringChar F = 2` and `Fintype.card F ≠ 2`,
then `unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) F)` is not perfect. -/
theorem not_isPerfect_unitaryCayleyGraph_matrix_two_of_ringChar_eq_two
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F = 2) (hcard : Fintype.card F ≠ 2) :
    ¬ (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) F)).IsPerfect := by
  classical
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have h3 : 3 ≤ Fintype.card F := by omega
  have hne_sub : (Finset.univ \ ({0, 1} : Finset F)).Nonempty := by
    rw [← Finset.card_pos]
    have hle : ({0, 1} : Finset F).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hsub : ({0, 1} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
    omega
  obtain ⟨z, hz⟩ := hne_sub
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  obtain ⟨emb⟩ := hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_eq_two
    hchar hz.2.1 hz.2.2
  exact fun hperf ↦ PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
    (by decide) le_rfl (emb.isPerfect hperf)

end TwoByTwoCycles

section HigherDimZModTwo

private def upperTwoOnes (d : ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.val < 2 ∧ j.val < 2 then 1 else 0

private def jordanBlock (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0

private def tridiagUnit (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  jordanBlock n + Matrix.transpose (jordanBlock n)

private lemma upperTwoOnes_sq {d : ℕ} (hd : 2 ≤ d) : upperTwoOnes d * upperTwoOnes d = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := by simp [k₀, k₁, Fin.ext_iff]
  have hrest : ∀ k ∈ (Finset.univ.erase k₀).erase k₁,
      upperTwoOnes d i k * upperTwoOnes d k j = 0 := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    have hne1 : k.val ≠ k₁.val := Fin.val_ne_of_ne hk.1
    have hne0 : k.val ≠ k₀.val := Fin.val_ne_of_ne hk.2.1
    simp only [k₀, k₁] at hne0 hne1
    simp only [upperTwoOnes, Matrix.of_apply]
    split_ifs <;> first | omega | decide
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k₁⟩),
    Finset.sum_eq_zero hrest, add_zero]
  simp only [upperTwoOnes, Matrix.of_apply, k₀, k₁]
  split_ifs <;> first | decide | omega

private lemma isUnit_one_add_upperTwoOnes {d : ℕ} (hd : 2 ≤ d) :
    IsUnit (1 + upperTwoOnes d) := by
  refine ⟨⟨1 + upperTwoOnes d, 1 + upperTwoOnes d, ?_, ?_⟩, rfl⟩
  all_goals
    calc
      (1 + upperTwoOnes d) * (1 + upperTwoOnes d)
          = 1 + (upperTwoOnes d + upperTwoOnes d) + upperTwoOnes d * upperTwoOnes d := by
        noncomm_ring
      _ = 1 := by
        rw [upperTwoOnes_sq hd, add_zero]
        ext i j
        simp only [Matrix.add_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          generalize upperTwoOnes d i i = x
          fin_cases x <;> decide
        · simp only [hij, ↓reduceIte, zero_add]
          generalize upperTwoOnes d i j = x
          fin_cases x <;> decide

private lemma det_one_add_jordanBlock (d : ℕ) : (1 + jordanBlock d).det = 1 := by
  induction d with
  | zero =>
    rw [Matrix.det_isEmpty]
  | succ d ih =>
    rw [Matrix.det_succ_column_zero (1 + jordanBlock (d + 1)), Fin.sum_univ_succ]
    have h00 : (1 + jordanBlock (d + 1)) 0 0 = 1 := by
      simp [jordanBlock]
    have hrest : ∑ i : Fin d,
        (-1 : ZMod 2) ^ (i.succ : ℕ) * (1 + jordanBlock (d + 1)) i.succ 0 *
          ((1 + jordanBlock (d + 1)).submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hz : (1 + jordanBlock (d + 1)) i.succ 0 = 0 := by
        simp [jordanBlock]
      rw [hz, mul_zero, zero_mul]
    have hsub : (1 + jordanBlock (d + 1)).submatrix (0 : Fin (d + 1)).succAbove Fin.succ =
        1 + jordanBlock d := by
      ext i j
      simp [jordanBlock, Matrix.one_apply]
    rw [hrest, add_zero, h00, mul_one, Fin.val_zero, pow_zero, one_mul, hsub, ih]

private lemma isUnit_one_add_jordanBlock (d : ℕ) : IsUnit (1 + jordanBlock d) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_one_add_jordanBlock]
  exact isUnit_one

private lemma isUnit_one_add_jordanBlock_transpose (d : ℕ) :
    IsUnit (1 + Matrix.transpose (jordanBlock d)) := by
  have htr : Matrix.transpose (1 + jordanBlock d) = 1 + Matrix.transpose (jordanBlock d) := by
    simp
  rw [Matrix.isUnit_iff_isUnit_det, ← htr, Matrix.det_transpose, det_one_add_jordanBlock]
  exact isUnit_one

private lemma tridiagUnit_apply (n : ℕ) (i j : Fin n) :
    tridiagUnit n i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by
  simp only [tridiagUnit, Matrix.add_apply, Matrix.transpose_apply, jordanBlock, Matrix.of_apply]
  by_cases h1 : i.val + 1 = j.val <;> by_cases h2 : j.val + 1 = i.val
  · exfalso; omega
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma det_tridiagUnit_succ_succ (n : ℕ) :
    (tridiagUnit (n + 2)).det = (tridiagUnit n).det := by
  rw [Matrix.det_succ_row_zero (tridiagUnit (n + 2)), Fin.sum_univ_succ]
  have h00 : tridiagUnit (n + 2) 0 0 = 0 := by simp [tridiagUnit_apply]
  rw [h00, mul_zero, zero_mul, zero_add, Fin.sum_univ_succ]
  have hrest0 : ∑ j : Fin n,
      (-1 : ZMod 2) ^ (j.succ.succ : ℕ) * tridiagUnit (n + 2) 0 j.succ.succ *
        ((tridiagUnit (n + 2)).submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hz : tridiagUnit (n + 2) 0 j.succ.succ = 0 := by simp [tridiagUnit_apply]
    rw [hz, mul_zero, zero_mul]
  rw [hrest0, add_zero]
  have h01 : tridiagUnit (n + 2) 0 (0 : Fin (n + 1)).succ = 1 := by simp [tridiagUnit_apply]
  rw [h01, mul_one]
  let M₁ := (tridiagUnit (n + 2)).submatrix Fin.succ (0 : Fin (n + 1)).succ.succAbove
  have hM1_col0 : M₁ 0 0 = 1 ∧ ∀ i : Fin n, M₁ i.succ 0 = 0 := by
    refine ⟨?_, fun i ↦ ?_⟩
    · simp [M₁, tridiagUnit_apply]
    · simp [M₁, tridiagUnit_apply]
  rw [Matrix.det_succ_column_zero M₁, Fin.sum_univ_succ]
  have hrest1 : ∑ i : Fin n,
      (-1 : ZMod 2) ^ (i.succ : ℕ) * M₁ i.succ 0 *
        (M₁.submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hM1_col0.2 i, mul_zero, zero_mul]
  rw [hrest1, add_zero, hM1_col0.1, mul_one]
  have hsub_eq : M₁.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = tridiagUnit n := by
    ext i j
    simp [M₁, tridiagUnit_apply]
  rw [hsub_eq]
  have hsign : ∀ k : ℕ, (-1 : ZMod 2) ^ k = 1 := fun k ↦ by
    have : (-1 : ZMod 2) = 1 := by decide
    rw [this, one_pow]
  simp only [hsign, one_mul]

private lemma det_tridiagUnit (n : ℕ) :
    (tridiagUnit n).det = if Even n then 1 else 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Matrix.det_isEmpty]
    simp
  | one =>
    rw [Matrix.det_fin_one]
    simp [tridiagUnit_apply]
  | more n ih _ =>
    rw [det_tridiagUnit_succ_succ, ih]
    simp [Nat.even_add]

private lemma det_upperTwoOnes_add_tridiagUnit (m : ℕ) :
    (upperTwoOnes (m + 3) + tridiagUnit (m + 3)).det = 1 := by
  let M := upperTwoOnes (m + 3) + tridiagUnit (m + 3)
  have hmod : 2 % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  have hrow0 : M 0 0 = 1 ∧ ∀ j : Fin (m + 2), M 0 j.succ = 0 := by
    refine ⟨?_, fun j ↦ ?_⟩
    · simp [M, upperTwoOnes, tridiagUnit_apply]
    · rcases j with ⟨_ | j, hj⟩
      · simp only [M, upperTwoOnes, tridiagUnit_apply, Matrix.add_apply, Matrix.of_apply,
          Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceLT, Nat.lt_add_one, and_self,
          ↓reduceIte, true_or]
        decide
      · simp [M, upperTwoOnes, tridiagUnit_apply]
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ]
  have hrest0 : ∑ j : Fin (m + 2),
      (-1 : ZMod 2) ^ (j.succ : ℕ) * M 0 j.succ *
        (M.submatrix Fin.succ j.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hrow0.2 j, mul_zero, zero_mul]
  rw [hrest0, add_zero, hrow0.1, mul_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  let M₁ := M.submatrix Fin.succ Fin.succ
  have hM1_row0 : M₁ 0 0 = 1 ∧ M₁ 0 (0 : Fin (m + 1)).succ = 1 ∧
      ∀ j : Fin m, M₁ 0 j.succ.succ = 0 := by
    refine ⟨?_, ?_, fun j ↦ ?_⟩
    · simp [M₁, M, upperTwoOnes, tridiagUnit_apply]
    · simp [M₁, M, upperTwoOnes, tridiagUnit_apply, hmod]
    · simp [M₁, M, upperTwoOnes, tridiagUnit_apply]
  rw [Matrix.det_succ_row_zero M₁, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest1 : ∑ j : Fin m,
      (-1 : ZMod 2) ^ (j.succ.succ : ℕ) * M₁ 0 j.succ.succ *
        (M₁.submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hM1_row0.2.2 j, mul_zero, zero_mul]
  rw [hrest1, add_zero, hM1_row0.1, hM1_row0.2.1]
  have hsubA : M₁.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove =
      tridiagUnit (m + 1) := by
    ext i j
    simp [M₁, M, upperTwoOnes, tridiagUnit_apply]
  let M₂ := M₁.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 1)).succ.succAbove
  have hM2_col0 : M₂ 0 0 = 1 ∧ ∀ i : Fin m, M₂ i.succ 0 = 0 := by
    refine ⟨?_, fun i ↦ ?_⟩
    · simp [M₂, M₁, M, upperTwoOnes, tridiagUnit_apply, hmod]
    · simp [M₂, M₁, M, upperTwoOnes, tridiagUnit_apply]
  have hdetM2 : M₂.det = (tridiagUnit m).det := by
    rw [Matrix.det_succ_column_zero M₂, Fin.sum_univ_succ]
    have hrest2 : ∑ i : Fin m,
        (-1 : ZMod 2) ^ (i.succ : ℕ) * M₂ i.succ 0 *
          (M₂.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hM2_col0.2 i, mul_zero, zero_mul]
    rw [hrest2, add_zero, hM2_col0.1, mul_one, Fin.val_zero, pow_zero, one_mul]
    have hsubB : M₂.submatrix (0 : Fin (m + 1)).succAbove Fin.succ = tridiagUnit m := by
      ext i j
      simp [M₂, M₁, M, upperTwoOnes, tridiagUnit_apply]
    rw [hsubB]
  have hsign : ∀ k : ℕ, (-1 : ZMod 2) ^ k = 1 := fun k ↦ by
    have : (-1 : ZMod 2) = 1 := by decide
    rw [this, one_pow]
  have hsucc0 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := by
    ext; simp
  simp only [hsign, one_mul, Fin.succAbove_zero]
  rw [hsucc0]
  rw [show M₁.submatrix Fin.succ Fin.succ = tridiagUnit (m + 1) by
    simpa only [Fin.succAbove_zero] using hsubA]
  rw [show M₁.submatrix Fin.succ (1 : Fin (m + 2)).succAbove = M₂ by
    simp only [M₂, Fin.succAbove_zero, hsucc0]]
  rw [hdetM2, det_tridiagUnit, det_tridiagUnit]
  by_cases hm : Even m
  · have hm1 : ¬ Even (m + 1) := by simp [hm, Nat.even_add]
    simp [hm, hm1]
  · have hm1 : Even (m + 1) := by simp [hm, Nat.even_add]
    simp [hm, hm1]

/-- **Proposition 3.8 (induced `5`-cycle over `𝔽_2`)**: for every `d ≥ 3`,
`unitaryCayleyGraph (Matrix (Fin d) (Fin d) (ZMod 2))` contains the induced `5`-cycle
`0 → I + A → A → I + A + Bᵀ → I + B`. -/
theorem hasInducedCycle_five_unitaryCayleyGraph_matrix_zmod_two_of_three_le
    {d : ℕ} (hd : 3 ≤ d) :
    (unitaryCayleyGraph (Matrix (Fin d) (Fin d) (ZMod 2))).HasInducedCycle 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  let A := upperTwoOnes (m + 3)
  let B := jordanBlock (m + 3)
  have hneg : ∀ X : Matrix (Fin (m + 3)) (Fin (m + 3)) (ZMod 2), -X = X := by
    intro X
    ext i j
    simp only [Matrix.neg_apply]
    match X i j with
    | 0 => decide
    | 1 => decide
  rw [SimpleGraph.hasInducedCycle_five_iff]
  refine ⟨0, 1 + A, A, 1 + A + Matrix.transpose B, 1 + B,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [unitaryCayleyGraph_adj_of_nontrivial, zero_sub]
    exact (isUnit_one_add_upperTwoOnes (by omega)).neg
  · rw [unitaryCayleyGraph_adj_of_nontrivial]
    have hdiff : 1 + A - A = (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) (ZMod 2)) :=
      add_sub_cancel_right 1 A
    rw [hdiff]
    exact isUnit_one
  · rw [unitaryCayleyGraph_adj_of_nontrivial]
    have hdiff : A - (1 + A + Matrix.transpose B) = -(1 + Matrix.transpose B) := by abel
    rw [hdiff]
    exact (isUnit_one_add_jordanBlock_transpose (m + 3)).neg
  · rw [unitaryCayleyGraph_adj_of_nontrivial]
    have hdiff : 1 + A + Matrix.transpose B - (1 + B) = A + tridiagUnit (m + 3) := by
      have hnegB : -B = B := hneg B
      calc
        1 + A + Matrix.transpose B - (1 + B) = A + (Matrix.transpose B + -B) := by abel
        _ = A + (B + Matrix.transpose B) := by rw [hnegB, add_comm (Matrix.transpose B) B]
    rw [hdiff, Matrix.isUnit_iff_isUnit_det, det_upperTwoOnes_add_tridiagUnit]
    exact isUnit_one
  · rw [unitaryCayleyGraph_adj_of_nontrivial, sub_zero]
    exact isUnit_one_add_jordanBlock (m + 3)
  · rw [unitaryCayleyGraph_adj_of_nontrivial, zero_sub, IsUnit.neg_iff,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    exact Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (by simp) (funext fun k ↦ by simp [A, upperTwoOnes])
  · rw [unitaryCayleyGraph_adj_of_nontrivial, zero_sub, IsUnit.neg_iff,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    exact Matrix.det_eq_zero_of_column_eq_zero (⟨0, by omega⟩ : Fin (m + 3)) fun i ↦ by
      rcases i with ⟨_ | _ | i, hi⟩
      · simp only [A, B, upperTwoOnes, jordanBlock, Matrix.add_apply, Matrix.one_apply,
          Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte,
          Nat.zero_lt_two, and_self, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        decide
      · simp only [A, B, upperTwoOnes, jordanBlock, Matrix.add_apply, Matrix.one_apply,
          Matrix.transpose_apply, Matrix.of_apply, Fin.mk.injEq, one_ne_zero, ↓reduceIte,
          Nat.one_lt_two, Nat.zero_lt_two, and_self, zero_add]
        decide
      · simp [A, B, upperTwoOnes, jordanBlock]
  · rw [unitaryCayleyGraph_adj_of_nontrivial, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
    have hdiff : 1 + A - (1 + A + Matrix.transpose B) = -Matrix.transpose B := by abel
    rw [hdiff]
    exact Matrix.det_eq_zero_of_column_eq_zero (Fin.last (m + 2)) fun i ↦ by
      simp [B, jordanBlock]
      omega
  · rw [unitaryCayleyGraph_adj_of_nontrivial, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
    exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last (m + 2)) fun j ↦ by
      simp [A, B, upperTwoOnes, jordanBlock]
      omega
  · rw [unitaryCayleyGraph_adj_of_nontrivial, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
    exact Matrix.det_eq_zero_of_row_eq_zero (⟨0, by omega⟩ : Fin (m + 3)) fun j ↦ by
      rcases j with ⟨_ | _ | j, hj⟩
      · simp [A, B, upperTwoOnes, jordanBlock]
      · simp [A, B, upperTwoOnes, jordanBlock]
      · simp [A, B, upperTwoOnes, jordanBlock]

/-- **Proposition 3.8 (non-perfection over `𝔽_2`)**: for every `d ≥ 3`,
`unitaryCayleyGraph (Matrix (Fin d) (Fin d) (ZMod 2))` is not perfect. -/
theorem not_isPerfect_unitaryCayleyGraph_matrix_zmod_two_of_three_le
    {d : ℕ} (hd : 3 ≤ d) :
    ¬ (unitaryCayleyGraph (Matrix (Fin d) (Fin d) (ZMod 2))).IsPerfect := fun hperf ↦ by
  obtain ⟨emb⟩ := hasInducedCycle_five_unitaryCayleyGraph_matrix_zmod_two_of_three_le hd
  exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
    (by decide) le_rfl (emb.isPerfect hperf)

end HigherDimZModTwo

section TwoByTwoZModTwoAndClassification

/-- Any finite field `F` of cardinality `2` is ring-isomorphic to `ZMod 2`. -/
noncomputable def fieldEquivZModTwoOfCardEqTwo {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) : F ≃+* ZMod 2 := by
  classical
  have huniv : (Finset.univ : Finset F) = {0, 1} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, hcard, Finset.card_pair zero_ne_one]
  have h01 : ∀ x : F, x = 0 ∨ x = 1 := fun x ↦ by
    have hx : x ∈ ({0, 1} : Finset F) := huniv ▸ Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  refine
    { toFun := fun x ↦ if x = 0 then 0 else 1
      invFun := fun z ↦ if z = 0 then 0 else 1
      left_inv := fun x ↦ by
        rcases h01 x with rfl | rfl
        · simp only [↓reduceIte]
        · simp only [one_ne_zero, ↓reduceIte]
      right_inv := fun z ↦ by
        have hzlt : z.val < 2 := ZMod.val_lt z
        rcases (by omega : z.val = 0 ∨ z.val = 1) with h0 | h1
        · have hz : z = 0 := by rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero]
          rw [hz]
          simp only [↓reduceIte]
        · have hz : z = 1 := by rw [← ZMod.natCast_zmod_val z, h1, Nat.cast_one]
          rw [hz]
          simp only [one_ne_zero, ↓reduceIte]
      map_mul' := fun x y ↦ by
        rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;> simp
      map_add' := fun x y ↦ by
        rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;>
          simp only [add_zero, zero_add, one_ne_zero, ↓reduceIte]
        by_cases h2 : (1 + 1 : F) = 0
        · simp only [h2, ↓reduceIte]; decide
        · rcases h01 (1 + 1 : F) with h2' | h2'
          · exact absurd h2' h2
          · have h10 : (1 : F) = 0 := by linear_combination h2'
            exact absurd h10 one_ne_zero }

/-- **Proposition 3.8 (general finite field `F`, `d ≥ 3`)**: for any finite field `F` and `3 ≤ d`,
`unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)` contains an induced `5`-cycle. -/
theorem hasInducedCycle_five_unitaryCayleyGraph_matrix_of_three_le
    {d : ℕ} (hd : 3 ≤ d) {F : Type*} [Field F] [Finite F] :
    (unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)).HasInducedCycle 5 := by
  let _ : Fintype F := Fintype.ofFinite F
  by_cases hcard : Fintype.card F = 2
  · let eF : F ≃+* ZMod 2 := fieldEquivZModTwoOfCardEqTwo hcard
    let eM : Matrix (Fin d) (Fin d) F ≃+* Matrix (Fin d) (Fin d) (ZMod 2) :=
      RingEquiv.mapMatrix eF
    exact (unitaryCayleyGraphRingEquivIso eM).hasInducedCycle_iff.mpr
      (hasInducedCycle_five_unitaryCayleyGraph_matrix_zmod_two_of_three_le hd)
  · have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    have h3F : 3 ≤ Fintype.card F := by omega
    let embC5 : SimpleGraph.cycleGraph 5 ↪g ((⊤ : SimpleGraph (Fin 3)).tensorPow 3) :=
      { toFun := fun
          | 0 => ![0, 0, 0]
          | 1 => ![1, 1, 1]
          | 2 => ![0, 2, 2]
          | 3 => ![1, 1, 0]
          | 4 => ![2, 2, 1]
        inj' := by decide
        map_rel_iff' := by decide }
    exact ⟨((unitaryCayleyGraphDiagonalEmbedding d F).comp
      (tensorPowThreeToFinPiEmbedding hd h3F)).comp embC5⟩

private def f4Mat : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => mat2 0 0 0 0
  | 1 => mat2 1 0 0 1
  | 2 => mat2 1 1 1 0
  | 3 => mat2 0 1 1 1

private def boxToMat2ZMod2 (p : Fin 4 × Fin 4) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  f4Mat p.1 + f4Mat p.2 * mat2 0 1 1 0

private lemma boxToMat2ZMod2_injective : Function.Injective boxToMat2ZMod2 := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  revert i₂ j₂
  fin_cases i₁ <;> fin_cases j₁ <;> decide

private lemma boxToMat2ZMod2_adj_iff (p q : Fin 4 × Fin 4) :
    (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj
      (boxToMat2ZMod2 p) (boxToMat2ZMod2 q) ↔
    ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))).Adj p q := by
  rcases p with ⟨i₁, j₁⟩
  rcases q with ⟨i₂, j₂⟩
  rw [unitaryCayleyGraph_adj, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two,
    isUnit_iff_ne_zero, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, SimpleGraph.top_adj]
  revert i₂ j₂
  fin_cases i₁ <;> fin_cases j₁ <;> decide

/-- Explicit graph isomorphism realizing `unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))`
as the Cartesian product `K₄ □ K₄` via `(i, j) ↦ ω_i + ω_j J` over `𝔽₄ ⊂ M₂(𝔽₂)`. -/
noncomputable def unitaryCayleyGraph_matrix_two_zmod_two_iso_boxProd :
    unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2)) ≃g
      ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))) := by
  have hbij : Function.Bijective boxToMat2ZMod2 :=
    (Fintype.bijective_iff_injective_and_card boxToMat2ZMod2).mpr
      ⟨boxToMat2ZMod2_injective, by decide⟩
  exact
    { toEquiv := (Equiv.ofBijective boxToMat2ZMod2 hbij).symm
      map_rel_iff' := fun {A B} ↦ by
        obtain ⟨p, rfl⟩ := hbij.2 A
        obtain ⟨q, rfl⟩ := hbij.2 B
        simp only [Equiv.ofBijective_symm_apply_apply]
        exact (boxToMat2ZMod2_adj_iff p q).symm }

/-- **Perfection of `G_{M_2(𝔽_2)}`**: `unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))` is
perfect, proved unconditionally under standard Lean axioms via `K₄ □ K₄`. -/
theorem isPerfect_unitaryCayleyGraph_matrix_two_zmod_two :
    (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).IsPerfect :=
  unitaryCayleyGraph_matrix_two_zmod_two_iso_boxProd.isPerfect_iff.mpr
    SimpleGraph.isPerfect_top_fin_four_boxProd

/-- **Theorem 3.9**: for `2 ≤ d` and a finite field `F`,
`unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)` is perfect if and only if
`d = 2` and `Fintype.card F = 2`. -/
theorem isPerfect_unitaryCayleyGraph_matrix_iff {d : ℕ} (hd : 2 ≤ d)
    (F : Type*) [Field F] [Fintype F] :
    (unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)).IsPerfect ↔
      d = 2 ∧ Fintype.card F = 2 := by
  refine ⟨fun hperf ↦ ?_, fun ⟨hd2, hcard⟩ ↦ ?_⟩
  · have hcases := eq_two_or_card_eq_two_of_isPerfect_unitaryCayleyGraph_matrix hd hperf
    rcases hcases with rfl | hcard
    · refine ⟨rfl, ?_⟩
      by_contra hcard
      by_cases hchar : ringChar F = 2
      · exact not_isPerfect_unitaryCayleyGraph_matrix_two_of_ringChar_eq_two hchar hcard hperf
      · exact not_isPerfect_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two hchar hperf
    · refine ⟨?_, hcard⟩
      by_contra hd2
      obtain ⟨emb⟩ :=
        hasInducedCycle_five_unitaryCayleyGraph_matrix_of_three_le (d := d) (by omega) (F := F)
      exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
        (by decide) le_rfl (emb.isPerfect hperf)
  · subst hd2
    let eF : F ≃+* ZMod 2 := fieldEquivZModTwoOfCardEqTwo hcard
    let eM : Matrix (Fin 2) (Fin 2) F ≃+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      RingEquiv.mapMatrix eF
    exact (unitaryCayleyGraphRingEquivIso eM).isPerfect_iff.mpr
      isPerfect_unitaryCayleyGraph_matrix_two_zmod_two

end TwoByTwoZModTwoAndClassification

end Papers.arxiv_2409_01922
