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

public import Papers.arxiv_2409_01922.Defs
public import Papers.arxiv_2409_01922.MatrixRing
public import Papers.arxiv_2409_01922.Reduction

import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 4: Complete Classification of Perfect Unitary Cayley Graphs of Finite Rings

Formalization of Section 4 of Mináč–Nguyen–Tân (`arXiv:2409.01922`):

1. **Three-field obstruction (Lemma 4.1)**:
   `hasInducedCycle_five_unitaryCayleyGraph_prod_three_fields` and
   `not_isPerfect_unitaryCayleyGraph_prod_three_fields` exhibit the induced `5`-cycle
   `(0,0,0) → (1,1,1) → (0,a,b) → (1,1,0) → (c,a,1)` in `G_{R₁ × R₂ × R₃}` for finite fields
   `R₁, R₂, R₃` with `|Rᵢ| ≥ 3`.
2. **Induced cycles in tensor products from closed walks (Lemma 4.2)**:
   `hasInducedCycle_piTensorProd_of_hom` lifts an induced `k`-cycle in one factor together with
   closed `k`-walks `cycleGraph k →g G i` in all factors to `SimpleGraph.piTensorProd G`, with
   triangle-walk constructors for finite fields (`|F| ≥ 3`) and matrix rings (`d ≥ 2`).
3. **Mixed and repeated `M_2(𝔽_2)` obstructions (Lemmas 4.3 and 4.4)**:
   `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_field` (`M_2(𝔽_2) × F` for
   `F ≠ 𝔽_2`) and `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_self`
   (`M_2(𝔽_2) × M_2(𝔽_2)`).
4. **Main Classification Theorem (Theorem 4.5, `\label{thm:main}`)**:
   `isPerfect_unitaryCayleyGraph_iff_of_semisimple_decomp` and
   `exists_semisimple_decomp_and_isPerfect_iff` establish that for every finite unital associative
   ring `R` with semisimplification `R ⧸ Ring.jacobson R ≃+* ∏_{i=1}^s R_i × ∏_{j=1}^r M_{d_j}(F_j)`
   (`2 ≤ |R_1| ≤ ... ≤ |R_s|`, `d_j ≥ 2`), `unitaryCayleyGraph R` is perfect if and only if
   (1) `|R_1| = 2`, (2) `s ≤ 2` and `r = 0`, or (3) `R ⧸ Ring.jacobson R ≃+* M_2(𝔽_2)`.

## Main declarations

* `Papers.arxiv_2409_01922.hasInducedCycle_five_unitaryCayleyGraph_prod_three_fields`,
  `Papers.arxiv_2409_01922.not_isPerfect_unitaryCayleyGraph_prod_three_fields`.
* `Papers.arxiv_2409_01922.hasInducedCycle_piTensorProd_of_hom`.
* `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_field` and
  `not_isPerfect_unitaryCayleyGraph_matrix_two_zmod_two_prod_field`.
* `Papers.arxiv_2409_01922.hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_self`
  and `Papers.arxiv_2409_01922.not_isPerfect_unitaryCayleyGraph_matrix_two_zmod_two_prod_self`.
* `Papers.arxiv_2409_01922.isPerfect_unitaryCayleyGraph_iff_of_semisimple_decomp`,
  `Papers.arxiv_2409_01922.exists_semisimple_decomp_and_isPerfect_iff`.

## Source correspondence

`perfect_unitary_cayley.tex` (`arXiv:2409.01922`, Section 4):
* Lemma 4.1: `hasInducedCycle_five_unitaryCayleyGraph_prod_three_fields`,
  `not_isPerfect_unitaryCayleyGraph_prod_three_fields`.
* Lemma 4.2: `hasInducedCycle_piTensorProd_of_hom`.
* Lemma 4.3: `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_field`,
  `not_isPerfect_unitaryCayleyGraph_matrix_two_zmod_two_prod_field`.
* Lemma 4.4: `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_self`,
  `not_isPerfect_unitaryCayleyGraph_matrix_two_zmod_two_prod_self`.
* `\label{thm:main}` (Theorem 4.5): `isPerfect_unitaryCayleyGraph_iff_of_semisimple_decomp`,
  `exists_semisimple_decomp_and_isPerfect_iff`.
-/

public section

namespace Papers.arxiv_2409_01922

section Helpers

private lemma exists_ne_zero_ne_one {F : Type*} [Field F] [Fintype F]
    (h3 : 3 ≤ Fintype.card F) : ∃ z : F, z ≠ 0 ∧ z ≠ 1 := by
  classical
  have hne_sub : (Finset.univ \ ({0, 1} : Finset F)).Nonempty := by
    rw [← Finset.card_pos]
    have hle : ({0, 1} : Finset F).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hsub : ({0, 1} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
    omega
  obtain ⟨z, hz⟩ := hne_sub
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz.2.1, hz.2.2⟩

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private def triangleCycleFiveHom {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    SimpleGraph.cycleGraph 5 →g G where
  toFun := fun
    | 0 => x
    | 1 => y
    | 2 => x
    | 3 => y
    | 4 => z
  map_rel' {u v} hadj := by
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd hadj (by decide)
      | exact hxy
      | exact hxy.symm
      | exact hyz
      | exact hyz.symm
      | exact hzx
      | exact hzx.symm

private lemma exists_cycleFiveHom_unitaryCayleyGraph_field
    {F : Type*} [Field F] [Fintype F] (h3 : 3 ≤ Fintype.card F) :
    Nonempty (SimpleGraph.cycleGraph 5 →g unitaryCayleyGraph F) := by
  obtain ⟨z, hz0, hz1⟩ := exists_ne_zero_ne_one h3
  have h01 : (unitaryCayleyGraph F).Adj 0 1 :=
    unitaryCayleyGraph_adj_of_nontrivial.mpr (by simp [isUnit_iff_ne_zero])
  have h1z : (unitaryCayleyGraph F).Adj 1 z :=
    unitaryCayleyGraph_adj_of_nontrivial.mpr (by
      rw [isUnit_iff_ne_zero, sub_ne_zero]
      exact hz1.symm)
  have hz0' : (unitaryCayleyGraph F).Adj z 0 :=
    unitaryCayleyGraph_adj_of_nontrivial.mpr (by
      rw [sub_zero, isUnit_iff_ne_zero]
      exact hz0)
  exact ⟨triangleCycleFiveHom h01 h1z hz0'⟩

private lemma exists_cycleFiveHom_unitaryCayleyGraph_matrix
    {d : ℕ} (hd : 2 ≤ d) (F : Type*) [Field F] :
    Nonempty (SimpleGraph.cycleGraph 5 →g unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)) := by
  have : NeZero d := ⟨by omega⟩
  have h01 : (0 : Matrix (Fin d) (Fin d) F) ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have : Nontrivial (Matrix (Fin d) (Fin d) F) := ⟨⟨0, 1, h01⟩⟩
  obtain ⟨A, B, hA, hB, hsum⟩ := Matrix.exists_isUnit_add_eq hd (1 : Matrix (Fin d) (Fin d) F)
  have h0A : (unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)).Adj 0 A :=
    unitaryCayleyGraph_adj_of_nontrivial.mpr (by rw [zero_sub]; exact hA.neg)
  have hA1 : (unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)).Adj A 1 := by
    rw [unitaryCayleyGraph_adj_of_nontrivial]
    have hdiff : A - 1 = -B := by
      calc
        A - 1 = A - (A + B) := by rw [hsum]
        _ = -B := by abel
    rw [hdiff]
    exact hB.neg
  have h10 : (unitaryCayleyGraph (Matrix (Fin d) (Fin d) F)).Adj 1 0 :=
    unitaryCayleyGraph_adj_of_nontrivial.mpr (by rw [sub_zero]; exact isUnit_one)
  exact ⟨triangleCycleFiveHom h0A hA1 h10⟩

end Helpers

section ThreeFieldsCycle

/-- **Lemma 4.1 (induced `5`-cycle)**: if `R₁`, `R₂`, and `R₃` are finite fields each of
cardinality at least `3`, then `unitaryCayleyGraph (R₁ × (R₂ × R₃))` contains the induced `5`-cycle
`(0, 0, 0) → (1, 1, 1) → (0, a, b) → (1, 1, 0) → (c, a, 1)`. -/
theorem hasInducedCycle_five_unitaryCayleyGraph_prod_three_fields
    {R₁ R₂ R₃ : Type*} [Field R₁] [Fintype R₁] [Field R₂] [Fintype R₂] [Field R₃] [Fintype R₃]
    (h1 : 3 ≤ Fintype.card R₁) (h2 : 3 ≤ Fintype.card R₂) (h3 : 3 ≤ Fintype.card R₃) :
    (unitaryCayleyGraph (R₁ × (R₂ × R₃))).HasInducedCycle 5 := by
  obtain ⟨c, hc0, hc1⟩ := exists_ne_zero_ne_one h1
  obtain ⟨a, ha0, ha1⟩ := exists_ne_zero_ne_one h2
  obtain ⟨b, hb0, hb1⟩ := exists_ne_zero_ne_one h3
  have hadj_iff : ∀ x y : R₁ × (R₂ × R₃),
      (unitaryCayleyGraph (R₁ × (R₂ × R₃))).Adj x y ↔
        x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2 := fun x y ↦ by
    rw [unitaryCayleyGraph_adj_of_nontrivial, Prod.isUnit_iff, Prod.isUnit_iff,
      isUnit_iff_ne_zero, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
      sub_ne_zero, sub_ne_zero, sub_ne_zero]
  rw [SimpleGraph.hasInducedCycle_five_iff]
  refine ⟨(0, (0, 0)), (1, (1, 1)), (0, (a, b)), (1, (1, 0)), (c, (a, 1)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hadj_iff]; exact ⟨zero_ne_one, zero_ne_one, zero_ne_one⟩
  · rw [hadj_iff]; exact ⟨one_ne_zero, ha1.symm, hb1.symm⟩
  · rw [hadj_iff]; exact ⟨zero_ne_one, ha1, hb0⟩
  · rw [hadj_iff]; exact ⟨hc1.symm, ha1.symm, zero_ne_one⟩
  · rw [hadj_iff]; exact ⟨hc0, ha0, one_ne_zero⟩
  · rw [hadj_iff]; rintro ⟨h, _⟩; exact h rfl
  · rw [hadj_iff]; rintro ⟨_, _, h⟩; exact h rfl
  · rw [hadj_iff]; rintro ⟨h, _⟩; exact h rfl
  · rw [hadj_iff]; rintro ⟨_, _, h⟩; exact h rfl
  · rw [hadj_iff]; rintro ⟨_, h, _⟩; exact h rfl

/-- **Lemma 4.1 (non-perfection)**: if `R₁`, `R₂`, and `R₃` are finite fields each of cardinality at
least `3`, then `unitaryCayleyGraph (R₁ × (R₂ × R₃))` is not perfect. -/
theorem not_isPerfect_unitaryCayleyGraph_prod_three_fields
    {R₁ R₂ R₃ : Type*} [Field R₁] [Fintype R₁] [Field R₂] [Fintype R₂] [Field R₃] [Fintype R₃]
    (h1 : 3 ≤ Fintype.card R₁) (h2 : 3 ≤ Fintype.card R₂) (h3 : 3 ≤ Fintype.card R₃) :
    ¬ (unitaryCayleyGraph (R₁ × (R₂ × R₃))).IsPerfect := fun hperf ↦ by
  obtain ⟨emb⟩ := hasInducedCycle_five_unitaryCayleyGraph_prod_three_fields h1 h2 h3
  exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
    (by decide) le_rfl (emb.isPerfect hperf)

end ThreeFieldsCycle

section ProductCycleLifting

/-- **Lemma 4.2**: if each factor graph `G i` admits a closed `k`-walk
`hom i : SimpleGraph.cycleGraph k →g G i` and at some coordinate `i₀ : ι` this walk is an induced
`k`-cycle `emb : SimpleGraph.cycleGraph k ↪g G i₀`, then `SimpleGraph.piTensorProd G` contains an
induced `k`-cycle. -/
theorem hasInducedCycle_piTensorProd_of_hom {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) {k : ℕ} (i₀ : ι)
    (emb : SimpleGraph.cycleGraph k ↪g G i₀)
    (hom : ∀ i, SimpleGraph.cycleGraph k →g G i)
    (hi₀ : hom i₀ = emb.toHom) :
    (SimpleGraph.piTensorProd G).HasInducedCycle k := by
  let f : Fin k → ∀ i, V i := fun v i ↦ hom i v
  refine ⟨
    { toFun := f
      inj' := fun u v huv ↦ by
        have h0 : hom i₀ u = hom i₀ v := congrFun huv i₀
        rw [hi₀] at h0
        exact emb.injective h0
      map_rel_iff' := fun {u v} ↦ by
        rw [SimpleGraph.piTensorProd_adj]
        change (Nonempty ι ∧ ∀ i, (G i).Adj (hom i u) (hom i v)) ↔
          (SimpleGraph.cycleGraph k).Adj u v
        refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun hadj ↦ ⟨⟨i₀⟩, fun i ↦ (hom i).map_rel hadj⟩⟩
        have h0 := hall i₀
        rw [hi₀] at h0
        exact emb.map_rel_iff.mp h0 }⟩

private theorem hasInducedCycle_piTensorProd_of_two {ι : Type*}
    {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) {n : ℕ}
    {k₀ k₁ : ι} (hk01 : k₀ ≠ k₁)
    (emb : SimpleGraph.cycleGraph n ↪g (G k₀).tensorProd (G k₁))
    (hwalk : ∀ k, Nonempty (SimpleGraph.cycleGraph n →g G k)) :
    (SimpleGraph.piTensorProd G).HasInducedCycle n := by
  classical
  let f : Fin n → ∀ i, V i := fun v k ↦
    if h0 : k = k₀ then h0 ▸ (emb v).1
    else if h1 : k = k₁ then h1 ▸ (emb v).2
    else (hwalk k).some v
  refine ⟨
    { toFun := f
      inj' := fun u v huv ↦ by
        have h0 : (emb u).1 = (emb v).1 := by
          have h : f u k₀ = f v k₀ := congrFun huv k₀
          dsimp only [f] at h
          rw [dite_eq_left_of_eq_true (eq_true rfl),
            dite_eq_left_of_eq_true (eq_true rfl)] at h
          exact h
        have h1 : (emb u).2 = (emb v).2 := by
          have h : f u k₁ = f v k₁ := congrFun huv k₁
          dsimp only [f] at h
          rw [dite_eq_right_of_eq_false (eq_false hk01.symm),
            dite_eq_left_of_eq_true (eq_true rfl),
            dite_eq_right_of_eq_false (eq_false hk01.symm),
            dite_eq_left_of_eq_true (eq_true rfl)] at h
          exact h
        exact emb.injective (Prod.ext h0 h1)
      map_rel_iff' := fun {u v} ↦ by
        rw [SimpleGraph.piTensorProd_adj]
        refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun hadj ↦ ⟨⟨k₀⟩, fun k ↦ ?_⟩⟩
        · have h0 : (G k₀).Adj (emb u).1 (emb v).1 := by
            have h : (G k₀).Adj (f u k₀) (f v k₀) := hall k₀
            dsimp only [f] at h
            rw [dite_eq_left_of_eq_true (eq_true rfl),
              dite_eq_left_of_eq_true (eq_true rfl)] at h
            exact h
          have h1 : (G k₁).Adj (emb u).2 (emb v).2 := by
            have h : (G k₁).Adj (f u k₁) (f v k₁) := hall k₁
            dsimp only [f] at h
            rw [dite_eq_right_of_eq_false (eq_false hk01.symm),
              dite_eq_left_of_eq_true (eq_true rfl),
              dite_eq_right_of_eq_false (eq_false hk01.symm),
              dite_eq_left_of_eq_true (eq_true rfl)] at h
            exact h
          exact emb.map_rel_iff.mp ⟨h0, h1⟩
        · obtain ⟨h0, h1⟩ := emb.map_rel_iff.mpr hadj
          change (G k).Adj (f u k) (f v k)
          by_cases hk0 : k = k₀
          · subst hk0
            dsimp only [f]
            rw [dite_eq_left_of_eq_true (eq_true rfl),
              dite_eq_left_of_eq_true (eq_true rfl)]
            exact h0
          · by_cases hk1 : k = k₁
            · subst hk1
              dsimp only [f]
              rw [dite_eq_right_of_eq_false (eq_false hk01.symm),
                dite_eq_left_of_eq_true (eq_true rfl),
                dite_eq_right_of_eq_false (eq_false hk01.symm),
                dite_eq_left_of_eq_true (eq_true rfl)]
              exact h1
            · dsimp only [f]
              rw [dite_eq_right_of_eq_false (eq_false hk0),
                dite_eq_right_of_eq_false (eq_false hk1),
                dite_eq_right_of_eq_false (eq_false hk0),
                dite_eq_right_of_eq_false (eq_false hk1)]
              exact (hwalk k).some.map_rel hadj }⟩

private theorem hasInducedCycle_piTensorProd_of_three {ι : Type*}
    {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) {n : ℕ}
    {k₀ k₁ k₂ : ι} (hk01 : k₀ ≠ k₁) (hk02 : k₀ ≠ k₂) (hk12 : k₁ ≠ k₂)
    (emb : SimpleGraph.cycleGraph n ↪g (G k₀).tensorProd ((G k₁).tensorProd (G k₂)))
    (hwalk : ∀ k, Nonempty (SimpleGraph.cycleGraph n →g G k)) :
    (SimpleGraph.piTensorProd G).HasInducedCycle n := by
  classical
  let f : Fin n → ∀ i, V i := fun v k ↦
    if h0 : k = k₀ then h0 ▸ (emb v).1
    else if h1 : k = k₁ then h1 ▸ (emb v).2.1
    else if h2 : k = k₂ then h2 ▸ (emb v).2.2
    else (hwalk k).some v
  refine ⟨
    { toFun := f
      inj' := fun u v huv ↦ by
        have h0 : (emb u).1 = (emb v).1 := by
          have h : f u k₀ = f v k₀ := congrFun huv k₀
          dsimp only [f] at h
          rw [dite_eq_left_of_eq_true (eq_true rfl),
            dite_eq_left_of_eq_true (eq_true rfl)] at h
          exact h
        have h1 : (emb u).2.1 = (emb v).2.1 := by
          have h : f u k₁ = f v k₁ := congrFun huv k₁
          dsimp only [f] at h
          rw [dite_eq_right_of_eq_false (eq_false hk01.symm),
            dite_eq_left_of_eq_true (eq_true rfl),
            dite_eq_right_of_eq_false (eq_false hk01.symm),
            dite_eq_left_of_eq_true (eq_true rfl)] at h
          exact h
        have h2 : (emb u).2.2 = (emb v).2.2 := by
          have h : f u k₂ = f v k₂ := congrFun huv k₂
          dsimp only [f] at h
          rw [dite_eq_right_of_eq_false (eq_false hk02.symm),
            dite_eq_right_of_eq_false (eq_false hk12.symm),
            dite_eq_left_of_eq_true (eq_true rfl),
            dite_eq_right_of_eq_false (eq_false hk02.symm),
            dite_eq_right_of_eq_false (eq_false hk12.symm),
            dite_eq_left_of_eq_true (eq_true rfl)] at h
          exact h
        exact emb.injective (Prod.ext h0 (Prod.ext h1 h2))
      map_rel_iff' := fun {u v} ↦ by
        rw [SimpleGraph.piTensorProd_adj]
        refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun hadj ↦ ⟨⟨k₀⟩, fun k ↦ ?_⟩⟩
        · have h0 : (G k₀).Adj (emb u).1 (emb v).1 := by
            have h : (G k₀).Adj (f u k₀) (f v k₀) := hall k₀
            dsimp only [f] at h
            rw [dite_eq_left_of_eq_true (eq_true rfl),
              dite_eq_left_of_eq_true (eq_true rfl)] at h
            exact h
          have h1 : (G k₁).Adj (emb u).2.1 (emb v).2.1 := by
            have h : (G k₁).Adj (f u k₁) (f v k₁) := hall k₁
            dsimp only [f] at h
            rw [dite_eq_right_of_eq_false (eq_false hk01.symm),
              dite_eq_left_of_eq_true (eq_true rfl),
              dite_eq_right_of_eq_false (eq_false hk01.symm),
              dite_eq_left_of_eq_true (eq_true rfl)] at h
            exact h
          have h2 : (G k₂).Adj (emb u).2.2 (emb v).2.2 := by
            have h : (G k₂).Adj (f u k₂) (f v k₂) := hall k₂
            dsimp only [f] at h
            rw [dite_eq_right_of_eq_false (eq_false hk02.symm),
              dite_eq_right_of_eq_false (eq_false hk12.symm),
              dite_eq_left_of_eq_true (eq_true rfl),
              dite_eq_right_of_eq_false (eq_false hk02.symm),
              dite_eq_right_of_eq_false (eq_false hk12.symm),
              dite_eq_left_of_eq_true (eq_true rfl)] at h
            exact h
          exact emb.map_rel_iff.mp ⟨h0, ⟨h1, h2⟩⟩
        · obtain ⟨h0, h1, h2⟩ := emb.map_rel_iff.mpr hadj
          change (G k).Adj (f u k) (f v k)
          by_cases hk0 : k = k₀
          · subst hk0
            dsimp only [f]
            rw [dite_eq_left_of_eq_true (eq_true rfl),
              dite_eq_left_of_eq_true (eq_true rfl)]
            exact h0
          · by_cases hk1 : k = k₁
            · subst hk1
              dsimp only [f]
              rw [dite_eq_right_of_eq_false (eq_false hk01.symm),
                dite_eq_left_of_eq_true (eq_true rfl),
                dite_eq_right_of_eq_false (eq_false hk01.symm),
                dite_eq_left_of_eq_true (eq_true rfl)]
              exact h1
            · by_cases hk2 : k = k₂
              · subst hk2
                dsimp only [f]
                rw [dite_eq_right_of_eq_false (eq_false hk02.symm),
                  dite_eq_right_of_eq_false (eq_false hk12.symm),
                  dite_eq_left_of_eq_true (eq_true rfl),
                  dite_eq_right_of_eq_false (eq_false hk02.symm),
                  dite_eq_right_of_eq_false (eq_false hk12.symm),
                  dite_eq_left_of_eq_true (eq_true rfl)]
                exact h2
              · dsimp only [f]
                rw [dite_eq_right_of_eq_false (eq_false hk0),
                  dite_eq_right_of_eq_false (eq_false hk1),
                  dite_eq_right_of_eq_false (eq_false hk2),
                  dite_eq_right_of_eq_false (eq_false hk0),
                  dite_eq_right_of_eq_false (eq_false hk1),
                  dite_eq_right_of_eq_false (eq_false hk2)]
                exact (hwalk k).some.map_rel hadj }⟩

end ProductCycleLifting

section MatrixTwoZModTwoProducts

/-- **Lemma 4.3 (induced `5`-cycle with `α ∈ F \ {0, 1}`)**: for any field `F` and element
`α ∈ F \ {0, 1}`, `unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2) × F)` contains an induced
`5`-cycle. -/
theorem hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_field_of_mem
    {F : Type*} [Field F] {α : F} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2) × F)).HasInducedCycle 5 := by
  have hadj_iff : ∀ p q : Matrix (Fin 2) (Fin 2) (ZMod 2) × F,
      (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2) × F)).Adj p q ↔
        (p.1 - q.1).det = 1 ∧ p.2 ≠ q.2 := fun p q ↦ by
    rw [unitaryCayleyGraph_adj_of_nontrivial, Prod.isUnit_iff,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Prod.fst_sub, Prod.snd_sub, sub_ne_zero]
    refine and_congr_left fun _ ↦ ?_
    generalize (p.1 - q.1).det = d
    have hd : d = 0 ∨ d = 1 := by fin_cases d <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hd with rfl | rfl <;> simp only [not_isUnit_zero, isUnit_one, zero_ne_one]
  let m₁ := mat2 (0 : ZMod 2) 0 0 0
  let m₂ := mat2 (1 : ZMod 2) 1 0 1
  let m₃ := mat2 (0 : ZMod 2) 0 1 1
  let m₄ := mat2 (1 : ZMod 2) 0 0 0
  let m₅ := mat2 (1 : ZMod 2) 1 1 0
  rw [SimpleGraph.hasInducedCycle_five_iff]
  refine ⟨(m₁, 0), (m₂, 1), (m₃, α), (m₄, 0), (m₅, α),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hadj_iff]; exact ⟨by dsimp only [m₁, m₂]; decide, zero_ne_one⟩
  · rw [hadj_iff]; exact ⟨by dsimp only [m₂, m₃]; decide, hα1.symm⟩
  · rw [hadj_iff]; exact ⟨by dsimp only [m₃, m₄]; decide, hα0⟩
  · rw [hadj_iff]; exact ⟨by dsimp only [m₄, m₅]; decide, hα0.symm⟩
  · rw [hadj_iff]; exact ⟨by dsimp only [m₅, m₁]; decide, hα0⟩
  · rw [hadj_iff]; rintro ⟨hdet, _⟩; dsimp only [m₁, m₃] at hdet; revert hdet; decide
  · rw [hadj_iff]; rintro ⟨_, h⟩; exact h rfl
  · rw [hadj_iff]; rintro ⟨hdet, _⟩; dsimp only [m₂, m₄] at hdet; revert hdet; decide
  · rw [hadj_iff]; rintro ⟨hdet, _⟩; dsimp only [m₂, m₅] at hdet; revert hdet; decide
  · rw [hadj_iff]; rintro ⟨_, h⟩; exact h rfl

/-- **Lemma 4.3**: for any finite field `F` with `Fintype.card F ≠ 2`,
`unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2) × F)` contains an induced `5`-cycle. -/
theorem hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_field
    {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F ≠ 2) :
    (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2) × F)).HasInducedCycle 5 := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨α, hα0, hα1⟩ := exists_ne_zero_ne_one (F := F) (by omega)
  exact hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_field_of_mem hα0 hα1

/-- **Lemma 4.3 (non-perfection)**: for any finite field `F` with `Fintype.card F ≠ 2`,
`unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2) × F)` is not perfect. -/
theorem not_isPerfect_unitaryCayleyGraph_matrix_two_zmod_two_prod_field
    {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F ≠ 2) :
    ¬ (unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2) × F)).IsPerfect := fun hperf ↦ by
  obtain ⟨emb⟩ := hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_field hcard
  exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
    (by decide) le_rfl (emb.isPerfect hperf)

/-- **Lemma 4.4 (induced `5`-cycle)**:
`unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2))` contains
an induced `5`-cycle. -/
theorem hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_self :
    (unitaryCayleyGraph
      (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2))).HasInducedCycle 5 := by
  let a₁ := mat2 (0 : ZMod 2) 0 0 0
  let a₂ := mat2 (1 : ZMod 2) 0 1 1
  let a₃ := mat2 (1 : ZMod 2) 1 0 1
  let b₁ := mat2 (0 : ZMod 2) 1 1 1
  let b₂ := mat2 (1 : ZMod 2) 0 0 1
  let b₃ := mat2 (1 : ZMod 2) 1 1 1
  let b₄ := mat2 (1 : ZMod 2) 0 0 0
  let b₅ := mat2 (0 : ZMod 2) 0 0 1
  have hadj_iff : ∀ p q : Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2),
      (unitaryCayleyGraph
        (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj p q ↔
        (p.1 - q.1).det = 1 ∧ (p.2 - q.2).det = 1 := fun p q ↦ by
    rw [unitaryCayleyGraph_adj_of_nontrivial, Prod.isUnit_iff,
      Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
      Prod.fst_sub, Prod.snd_sub]
    refine and_congr ?_ ?_
    · generalize (p.1 - q.1).det = d₁
      have hd₁ : d₁ = 0 ∨ d₁ = 1 := by fin_cases d₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hd₁ with rfl | rfl <;> simp only [not_isUnit_zero, isUnit_one, zero_ne_one]
    · generalize (p.2 - q.2).det = d₂
      have hd₂ : d₂ = 0 ∨ d₂ = 1 := by fin_cases d₂ <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hd₂ with rfl | rfl <;> simp only [not_isUnit_zero, isUnit_one, zero_ne_one]
  rw [SimpleGraph.hasInducedCycle_five_iff]
  refine ⟨(a₁, b₁), (a₂, b₂), (a₃, b₃), (a₂, b₄), (a₃, b₅),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hadj_iff]; dsimp only [a₁, a₂, b₁, b₂]; decide
  · rw [hadj_iff]; dsimp only [a₂, a₃, b₂, b₃]; decide
  · rw [hadj_iff]; dsimp only [a₃, a₂, b₃, b₄]; decide
  · rw [hadj_iff]; dsimp only [a₂, a₃, b₄, b₅]; decide
  · rw [hadj_iff]; dsimp only [a₃, a₁, b₅, b₁]; decide
  · rw [hadj_iff]; dsimp only [a₁, a₃, b₁, b₃]; decide
  · rw [hadj_iff]; dsimp only [a₁, a₂, b₁, b₄]; decide
  · rw [hadj_iff]; dsimp only [a₂, a₂, b₂, b₄]; decide
  · rw [hadj_iff]; dsimp only [a₂, a₃, b₂, b₅]; decide
  · rw [hadj_iff]; dsimp only [a₃, a₃, b₃, b₅]; decide

/-- **Lemma 4.4 (non-perfection)**:
`unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2))` is not
perfect. -/
theorem not_isPerfect_unitaryCayleyGraph_matrix_two_zmod_two_prod_self :
    ¬ (unitaryCayleyGraph
      (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2))).IsPerfect :=
  fun hperf ↦ by
    obtain ⟨emb⟩ := hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_self
    exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
      (by decide) le_rfl (emb.isPerfect hperf)

end MatrixTwoZModTwoProducts

section MainClassificationTheorem

universe u

private theorem isPerfect_top_simpleGraph (V : Type*) :
    (⊤ : SimpleGraph V).IsPerfect := by
  refine SimpleGraph.Embedding.isPerfect
    { toFun := fun v ↦ (v, ())
      inj' := fun _ _ h ↦ congrArg Prod.fst h
      map_rel_iff' := fun {u v} ↦ by
        simp only [SimpleGraph.boxProd_adj, SimpleGraph.top_adj, ne_eq, not_true_eq_false,
          false_and, or_false, and_true]
        rfl }
    SimpleGraph.isPerfect_top_boxProd_top

private lemma isPerfect_unitaryCayleyGraph_of_isPerfectClassification
    {R : Type u} [Ring R] [Finite R] (D : SemisimpleWedderburnData R)
    (hclass : D.IsPerfectClassification) :
    (unitaryCayleyGraph R).IsPerfect := by
  rw [isPerfect_unitaryCayleyGraph_iff_quotient_jacobson,
    (unitaryCayleyGraphRingEquivIso D.equiv).isPerfect_iff]
  let FProd := ∀ i : Fin D.s, D.fieldFactor i
  let MProd := ∀ j : Fin D.r, Matrix (Fin (D.matSize j)) (Fin (D.matSize j)) (D.matField j)
  rcases hclass with ⟨hs, hcard2⟩ | ⟨hs2, hr0⟩ | ⟨hs0, hr1, hmat2⟩
  · -- Branch (1): |R_0| = 2, hence G_{FProd × MProd} is bipartite (2-colorable) and thus perfect.
    let e2 : D.fieldFactor ⟨0, hs⟩ ≃+* ZMod 2 := fieldEquivZModTwoOfCardEqTwo hcard2
    let π : FProd × MProd →+* ZMod 2 :=
      e2.toRingHom.comp ((Pi.evalRingHom D.fieldFactor ⟨0, hs⟩).comp (RingHom.fst FProd MProd))
    have hcol : (unitaryCayleyGraph (FProd × MProd)).Colorable 2 := by
      refine ⟨⟨fun x ↦ ⟨(π x).val, (π x).isLt⟩, fun {x y} hadj ↦ ?_⟩⟩
      intro hval
      have heq : π x = π y := Fin.ext (congrArg Fin.val hval)
      have hu : IsUnit (x - y) := (unitaryCayleyGraph_adj.mp hadj).2
      have hu2 : IsUnit (π (x - y)) := hu.map π.toMonoidHom
      rw [map_sub, heq, sub_self] at hu2
      exact not_isUnit_zero hu2
    exact PaperLib.SimpleGraph.Colorable.isPerfect_of_two hcol
  · -- Branch (2): s ≤ 2 and r = 0.
    let hMsub : Subsingleton MProd :=
      ⟨fun m₁ m₂ ↦ funext fun j ↦ Fin.elim0 (hr0 ▸ j)⟩
    let eM : FProd × MProd ≃+* FProd :=
      { toFun := Prod.fst
        invFun := fun f ↦ (f, 0)
        left_inv := fun ⟨f, m⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 m)
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    rw [(unitaryCayleyGraphRingEquivIso eM).isPerfect_iff]
    rcases (by omega : D.s = 0 ∨ D.s = 1 ∨ D.s = 2) with h_s | h_s | h_s
    · let hFsub : Subsingleton FProd :=
        ⟨fun f₁ f₂ ↦ funext fun i ↦ Fin.elim0 (h_s ▸ i)⟩
      have hbot : unitaryCayleyGraph FProd = ⊥ := unitaryCayleyGraph_of_subsingleton FProd
      rw [hbot]
      have hcol : (⊥ : SimpleGraph FProd).Colorable 2 := ⟨⟨fun _ ↦ 0, fun h ↦ False.elim h⟩⟩
      exact PaperLib.SimpleGraph.Colorable.isPerfect_of_two hcol
    · have hs0 : 0 < D.s := by omega
      let e1 : FProd ≃+* D.fieldFactor ⟨0, hs0⟩ :=
        { toFun := fun f ↦ f ⟨0, hs0⟩
          invFun := fun x i ↦ (show i = ⟨0, hs0⟩ from Fin.ext (by omega)) ▸ x
          left_inv := fun f ↦ by
            ext ⟨i, hi⟩
            have hi0 : i = 0 := by omega
            subst hi0
            rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      rw [(unitaryCayleyGraphRingEquivIso e1).isPerfect_iff, unitaryCayleyGraph_field_eq_top]
      exact isPerfect_top_simpleGraph _
    · have hs0 : 0 < D.s := by omega
      have hs1 : 1 < D.s := by omega
      let e2 : FProd ≃+* D.fieldFactor ⟨0, hs0⟩ × D.fieldFactor ⟨1, hs1⟩ :=
        { toFun := fun f ↦ (f ⟨0, hs0⟩, f ⟨1, hs1⟩)
          invFun := fun p ⟨iv, hiv⟩ ↦
            if hi0 : iv = 0 then (show (⟨iv, hiv⟩ : Fin D.s) = ⟨0, hs0⟩ from Fin.ext hi0) ▸ p.1
            else (show (⟨iv, hiv⟩ : Fin D.s) = ⟨1, hs1⟩ from
              Fin.ext (by dsimp only; have hiv2 : iv < 2 := h_s ▸ hiv; omega)) ▸ p.2
          left_inv := fun f ↦ by
            ext ⟨i, hi⟩
            have hi2 : i < 2 := by rw [← h_s]; exact hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hi1 | rfl
            · have hi0 : i = 0 := by omega
              subst hi0
              rfl
            · rfl
          right_inv := fun ⟨x, y⟩ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      rw [(unitaryCayleyGraphRingEquivIso e2).isPerfect_iff,
        (unitaryCayleyGraphProdIso _ _).isPerfect_iff,
        unitaryCayleyGraph_field_eq_top, unitaryCayleyGraph_field_eq_top]
      exact SimpleGraph.isPerfect_top_tensorProd_top
  · -- Branch (3): R ⧸ J(R) ≃+* M_2(𝔽_2).
    have hr0 : 0 < D.r := by omega
    let hFsub : Subsingleton FProd :=
      ⟨fun f₁ f₂ ↦ funext fun i ↦ Fin.elim0 (hs0 ▸ i)⟩
    let e3 : FProd × MProd ≃+*
        Matrix (Fin (D.matSize ⟨0, hr0⟩)) (Fin (D.matSize ⟨0, hr0⟩)) (D.matField ⟨0, hr0⟩) :=
      { toFun := fun p ↦ p.2 ⟨0, hr0⟩
        invFun := fun M ↦ (0, fun j ↦ (show j = ⟨0, hr0⟩ from Fin.ext (by omega)) ▸ M)
        left_inv := fun ⟨f, m⟩ ↦ by
          refine Prod.ext (Subsingleton.elim 0 f) ?_
          ext ⟨j, hj⟩
          have hj0 : j = 0 := by omega
          subst hj0
          rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    rw [(unitaryCayleyGraphRingEquivIso e3).isPerfect_iff]
    exact (isPerfect_unitaryCayleyGraph_matrix_iff (D.two_le_matSize ⟨0, hr0⟩)
      (D.matField ⟨0, hr0⟩)).mpr (hmat2 ⟨0, hr0⟩)

private def wedderburnFactor {R : Type u} [Ring R]
    (D : SemisimpleWedderburnData R) : Fin D.s ⊕ Fin D.r → Type u
  | Sum.inl i => D.fieldFactor i
  | Sum.inr j => Matrix (Fin (D.matSize j)) (Fin (D.matSize j)) (D.matField j)

private instance wedderburnFactorRing {R : Type u} [Ring R]
    (D : SemisimpleWedderburnData R) (k : Fin D.s ⊕ Fin D.r) :
    Ring (wedderburnFactor D k) :=
  match k with
  | Sum.inl i => (D.instFieldFactor i).toDivisionRing.toRing
  | Sum.inr _ => Matrix.instRing

private lemma isPerfectClassification_of_isPerfect_unitaryCayleyGraph
    {R : Type u} [Ring R] [Finite R] (D : SemisimpleWedderburnData R)
    (hperf : (unitaryCayleyGraph R).IsPerfect) :
    D.IsPerfectClassification := by
  by_contra hnot
  rw [isPerfect_unitaryCayleyGraph_iff_quotient_jacobson,
    (unitaryCayleyGraphRingEquivIso D.equiv).isPerfect_iff] at hperf
  let FProd := ∀ i : Fin D.s, D.fieldFactor i
  let MProd := ∀ j : Fin D.r, Matrix (Fin (D.matSize j)) (Fin (D.matSize j)) (D.matField j)
  let Factor := wedderburnFactor D
  have instNontrivFactor : ∀ k, Nontrivial (Factor k) := fun k ↦
    match k with
    | Sum.inl i => (D.instFieldFactor i).toNontrivial
    | Sum.inr j => by
      have hd2 := D.two_le_matSize j
      have : NeZero (D.matSize j) := ⟨by omega⟩
      have h01 : (0 : Matrix (Fin (D.matSize j)) (Fin (D.matSize j)) (D.matField j)) ≠ 1 := by
        intro h
        have h00 := congrFun (congrFun h 0) 0
        simp at h00
      exact ⟨⟨0, 1, h01⟩⟩
  let toSum : (FProd × MProd) → (∀ k : Fin D.s ⊕ Fin D.r, Factor k) :=
    fun p k ↦ match k with
      | Sum.inl i => p.1 i
      | Sum.inr j => p.2 j
  let ofSum : (∀ k : Fin D.s ⊕ Fin D.r, Factor k) → (FProd × MProd) :=
    fun g ↦ (fun i ↦ g (Sum.inl i), fun j ↦ g (Sum.inr j))
  let eSum : (FProd × MProd) ≃+* (∀ k : Fin D.s ⊕ Fin D.r, Factor k) :=
    { toFun := toSum
      invFun := ofSum
      left_inv := fun ⟨f, m⟩ ↦ rfl
      right_inv := fun g ↦ by
        ext k
        cases k <;> rfl
      map_mul' := fun _ _ ↦ by
        ext k
        cases k <;> rfl
      map_add' := fun _ _ ↦ by
        ext k
        cases k <;> rfl }
  have hperfPi : (SimpleGraph.piTensorProd (fun k ↦ unitaryCayleyGraph (Factor k))).IsPerfect :=
    (unitaryCayleyGraphPiIso Factor).isPerfect_iff.mp
      ((unitaryCayleyGraphRingEquivIso eSum).isPerfect_iff.mp hperf)
  -- Every field factor has cardinality ≥ 3 (otherwise Branch (1) holds).
  have hfield3 : ∀ i : Fin D.s, 3 ≤ Fintype.card (D.fieldFactor i) := by
    intro i
    have h1 : 1 < Fintype.card (D.fieldFactor i) := Fintype.one_lt_card
    have h0 : 0 < D.s := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    have hle : Fintype.card (D.fieldFactor ⟨0, h0⟩) ≤ Fintype.card (D.fieldFactor i) :=
      D.card_fieldFactor_mono (Nat.zero_le i.val)
    have hne2 : Fintype.card (D.fieldFactor ⟨0, h0⟩) ≠ 2 :=
      fun hc ↦ hnot (Or.inl ⟨h0, hc⟩)
    have h0_lt : 1 < Fintype.card (D.fieldFactor ⟨0, h0⟩) := Fintype.one_lt_card
    omega
  -- Every factor admits a closed 5-walk from a triangle.
  have hwalk5 : ∀ k : Fin D.s ⊕ Fin D.r,
      Nonempty (SimpleGraph.cycleGraph 5 →g unitaryCayleyGraph (Factor k)) := fun k ↦
    match k with
    | Sum.inl i => by
      dsimp only [Factor, wedderburnFactor]
      exact exists_cycleFiveHom_unitaryCayleyGraph_field (hfield3 i)
    | Sum.inr j => exists_cycleFiveHom_unitaryCayleyGraph_matrix
        (D.two_le_matSize j) (D.matField j)
  -- No factor has an induced 5-cycle.
  have hnoC5 : ∀ k, ¬ (unitaryCayleyGraph (Factor k)).HasInducedCycle 5 := fun k ⟨emb⟩ ↦ by
    have hex :
        (SimpleGraph.piTensorProd (fun k' ↦ unitaryCayleyGraph (Factor k'))).HasInducedCycle 5 :=
      hasInducedCycle_piTensorProd_of_hom (fun k' ↦ unitaryCayleyGraph (Factor k')) k emb
        (fun k' ↦ if h : k' = k then h ▸ emb.toHom else (hwalk5 k').some)
        (by simp)
    obtain ⟨embPi⟩ := hex
    exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
      (by decide) le_rfl (embPi.isPerfect hperfPi)
  -- Consequently every matrix factor has d_j = 2 and |F_j| = 2.
  have hmat2 : ∀ j : Fin D.r, D.matSize j = 2 ∧ Fintype.card (D.matField j) = 2 := by
    intro j
    by_contra hmj
    have hd2 := D.two_le_matSize j
    by_cases hdj : D.matSize j = 2
    · have hcardj : Fintype.card (D.matField j) ≠ 2 := fun hc ↦ hmj ⟨hdj, hc⟩
      have hC5 : (unitaryCayleyGraph (Factor (Sum.inr j))).HasInducedCycle 5 := by
        change (unitaryCayleyGraph
          (Matrix (Fin (D.matSize j)) (Fin (D.matSize j)) (D.matField j))).HasInducedCycle 5
        rw [hdj]
        by_cases hchar : ringChar (D.matField j) = 2
        · have h1 : 1 < Fintype.card (D.matField j) := Fintype.one_lt_card
          obtain ⟨z, hz0, hz1⟩ := exists_ne_zero_ne_one (F := D.matField j) (by omega)
          exact hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_eq_two hchar hz0 hz1
        · exact hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two hchar
      exact hnoC5 (Sum.inr j) hC5
    · have hC5 : (unitaryCayleyGraph (Factor (Sum.inr j))).HasInducedCycle 5 := by
        change (unitaryCayleyGraph
          (Matrix (Fin (D.matSize j)) (Fin (D.matSize j)) (D.matField j))).HasInducedCycle 5
        exact hasInducedCycle_five_unitaryCayleyGraph_matrix_of_three_le (by omega)
      exact hnoC5 (Sum.inr j) hC5
  -- Now split on r = 0, r = 1, or r ≥ 2 to derive a contradiction in every case.
  rcases Nat.lt_trichotomy D.r 1 with hr0 | hr1 | hr2
  · -- r = 0: since Branch (2) fails, s ≥ 3, contradicting Lemma 4.1.
    have hr_eq0 : D.r = 0 := by omega
    have hs3 : 3 ≤ D.s := by
      by_contra hs2
      exact hnot (Or.inr (Or.inl ⟨by omega, hr_eq0⟩))
    let k₀ : Fin D.s ⊕ Fin D.r := Sum.inl ⟨0, by omega⟩
    let k₁ : Fin D.s ⊕ Fin D.r := Sum.inl ⟨1, by omega⟩
    let k₂ : Fin D.s ⊕ Fin D.r := Sum.inl ⟨2, by omega⟩
    obtain ⟨emb3⟩ := hasInducedCycle_five_unitaryCayleyGraph_prod_three_fields
      (hfield3 ⟨0, by omega⟩) (hfield3 ⟨1, by omega⟩) (hfield3 ⟨2, by omega⟩)
    let iso3 : unitaryCayleyGraph (Factor k₀ × (Factor k₁ × Factor k₂)) ≃g
        (unitaryCayleyGraph (Factor k₀)).tensorProd
          ((unitaryCayleyGraph (Factor k₁)).tensorProd (unitaryCayleyGraph (Factor k₂))) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by
          change ((unitaryCayleyGraph (Factor k₀)).tensorProd
            ((unitaryCayleyGraph (Factor k₁)).tensorProd (unitaryCayleyGraph (Factor k₂)))).Adj
            a b ↔ (unitaryCayleyGraph (Factor k₀ × (Factor k₁ × Factor k₂))).Adj a b
          rw [← (unitaryCayleyGraphProdIso (Factor k₀) (Factor k₁ × Factor k₂)).map_rel_iff]
          simp only [SimpleGraph.tensorProd_adj]
          exact and_congr_right fun _ ↦
            (unitaryCayleyGraphProdIso (Factor k₁) (Factor k₂)).map_rel_iff }
    obtain ⟨liftEmb⟩ := hasInducedCycle_piTensorProd_of_three
      (fun k ↦ unitaryCayleyGraph (Factor k))
      (by simp [k₀, k₁]) (by simp [k₀, k₂]) (by simp [k₁, k₂])
      (iso3.toEmbedding.comp emb3) hwalk5
    exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
      (by decide) le_rfl (liftEmb.isPerfect hperfPi)
  · -- r = 1: since Branch (3) fails, s ≥ 1, contradicting Lemma 4.3.
    have hs1 : 1 ≤ D.s := by
      by_contra hs0
      exact hnot (Or.inr (Or.inr ⟨by omega, hr1, hmat2⟩))
    let j0 : Fin D.r := ⟨0, by omega⟩
    let i0 : Fin D.s := ⟨0, by omega⟩
    let kM : Fin D.s ⊕ Fin D.r := Sum.inr j0
    let kF : Fin D.s ⊕ Fin D.r := Sum.inl i0
    obtain ⟨hd0, hc0⟩ := hmat2 j0
    let eF0 : D.matField j0 ≃+* ZMod 2 := fieldEquivZModTwoOfCardEqTwo hc0
    let eM0Raw :
        Matrix (Fin (D.matSize j0)) (Fin (D.matSize j0)) (D.matField j0) ≃+*
          Matrix (Fin 2) (Fin 2) (ZMod 2) := by
      rw [hd0]
      exact RingEquiv.mapMatrix eF0
    let eM0 : Factor kM ≃+* Matrix (Fin 2) (Fin 2) (ZMod 2) := eM0Raw
    have hcardF : Fintype.card (D.fieldFactor i0) ≠ 2 := by
      have := hfield3 i0
      omega
    obtain ⟨embMF⟩ := hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_field hcardF
    let embMF' : SimpleGraph.cycleGraph 5 ↪g
        (unitaryCayleyGraph (Factor kM)).tensorProd (unitaryCayleyGraph (Factor kF)) :=
      (unitaryCayleyGraphProdIso (Factor kM) (Factor kF)).toEmbedding.comp
        ((unitaryCayleyGraphRingEquivIso
          (eM0.prodCongr (RingEquiv.refl (Factor kF)))).symm.toEmbedding.comp embMF)
    obtain ⟨liftEmb⟩ := hasInducedCycle_piTensorProd_of_two
      (fun k ↦ unitaryCayleyGraph (Factor k)) (by simp [kM, kF]) embMF' hwalk5
    exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
      (by decide) le_rfl (liftEmb.isPerfect hperfPi)
  · -- r ≥ 2: two M_2(𝔽_2) factors contradict Lemma 4.4.
    let j0 : Fin D.r := ⟨0, by omega⟩
    let j1 : Fin D.r := ⟨1, by omega⟩
    let k₀ : Fin D.s ⊕ Fin D.r := Sum.inr j0
    let k₁ : Fin D.s ⊕ Fin D.r := Sum.inr j1
    obtain ⟨hd0, hc0⟩ := hmat2 j0
    obtain ⟨hd1, hc1⟩ := hmat2 j1
    let eF0 : D.matField j0 ≃+* ZMod 2 := fieldEquivZModTwoOfCardEqTwo hc0
    let eF1 : D.matField j1 ≃+* ZMod 2 := fieldEquivZModTwoOfCardEqTwo hc1
    let eM0Raw :
        Matrix (Fin (D.matSize j0)) (Fin (D.matSize j0)) (D.matField j0) ≃+*
          Matrix (Fin 2) (Fin 2) (ZMod 2) := by
      rw [hd0]
      exact RingEquiv.mapMatrix eF0
    let eM1Raw :
        Matrix (Fin (D.matSize j1)) (Fin (D.matSize j1)) (D.matField j1) ≃+*
          Matrix (Fin 2) (Fin 2) (ZMod 2) := by
      rw [hd1]
      exact RingEquiv.mapMatrix eF1
    let eM0 : Factor k₀ ≃+* Matrix (Fin 2) (Fin 2) (ZMod 2) := eM0Raw
    let eM1 : Factor k₁ ≃+* Matrix (Fin 2) (Fin 2) (ZMod 2) := eM1Raw
    obtain ⟨embMM⟩ := hasInducedCycle_five_unitaryCayleyGraph_matrix_two_zmod_two_prod_self
    let embMM' : SimpleGraph.cycleGraph 5 ↪g
        (unitaryCayleyGraph (Factor k₀)).tensorProd (unitaryCayleyGraph (Factor k₁)) :=
      (unitaryCayleyGraphProdIso (Factor k₀) (Factor k₁)).toEmbedding.comp
        ((unitaryCayleyGraphRingEquivIso (eM0.prodCongr eM1)).symm.toEmbedding.comp embMM)
    obtain ⟨liftEmb⟩ := hasInducedCycle_piTensorProd_of_two
      (fun k ↦ unitaryCayleyGraph (Factor k)) (by simp [k₀, k₁, j0, j1]) embMM' hwalk5
    exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
      (by decide) le_rfl (liftEmb.isPerfect hperfPi)

/-- **Theorem 4.5 (`\label{thm:main}`)**: let `R` be a finite unital associative ring and
`D : SemisimpleWedderburnData R` be a sorted Artin–Wedderburn decomposition of its
semisimplification
`R ⧸ Ring.jacobson R ≃+* ∏_{i=1}^s R_i × ∏_{j=1}^r M_{d_j}(F_j)`
with `2 ≤ |R_1| ≤ ... ≤ |R_s|` and `d_j ≥ 2`. Then `unitaryCayleyGraph R` is perfect if and only
if:
1. `|R_1| = 2` (in which case `unitaryCayleyGraph R` is bipartite),
2. `s ≤ 2` and `r = 0`, or
3. `R ⧸ Ring.jacobson R ≃+* M_2(𝔽_2)`. -/
theorem isPerfect_unitaryCayleyGraph_iff_of_semisimple_decomp
    {R : Type u} [Ring R] [Finite R] (D : SemisimpleWedderburnData R) :
    (unitaryCayleyGraph R).IsPerfect ↔ D.IsPerfectClassification :=
  ⟨isPerfectClassification_of_isPerfect_unitaryCayleyGraph D,
    isPerfect_unitaryCayleyGraph_of_isPerfectClassification D⟩

/-- **Theorem 4.5 (`\label{thm:main}`, existential form)**: every finite unital associative ring
`R` admits a sorted Wedderburn–Artin decomposition `D` of `R ⧸ Ring.jacobson R` such that
`unitaryCayleyGraph R` is perfect if and only if `D.IsPerfectClassification`. -/
theorem exists_semisimple_decomp_and_isPerfect_iff (R : Type u) [Ring R] [Finite R] :
    ∃ D : SemisimpleWedderburnData R,
      (unitaryCayleyGraph R).IsPerfect ↔ D.IsPerfectClassification := by
  obtain ⟨D⟩ := nonempty_semisimpleWedderburnData R
  exact ⟨D, isPerfect_unitaryCayleyGraph_iff_of_semisimple_decomp D⟩

section ConcreteWitnesses

private lemma zmod_isUnit_sub_iff_coprime {n : ℕ} [NeZero n] (x y : ZMod n) :
    IsUnit (x - y) ↔ Nat.Coprime (x.val + (n - y.val)) n := by
  have hy : y.val ≤ n := (ZMod.val_lt y).le
  have hsub : (((x.val + (n - y.val)) : ℕ) : ZMod n) = x - y := by
    simp only [Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_zmod_val, CharP.cast_eq_zero,
      zero_sub, ← sub_eq_add_neg]
  rw [← hsub, ZMod.isUnit_iff_coprime]

private lemma unitaryCayleyGraph_zmod_prime_eq_top {p : ℕ} (hp : Nat.Prime p) :
    unitaryCayleyGraph (ZMod p) = ⊤ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  ext x y
  rw [unitaryCayleyGraph_adj, SimpleGraph.top_adj, zmod_isUnit_sub_iff_coprime]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm⟩⟩
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hval_ne : x.val ≠ y.val := fun h ↦ hne (ZMod.val_injective p h)
  have hpos : 0 < x.val + (p - y.val) := by omega
  have hlt : x.val + (p - y.val) < 2 * p := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : k = 1 := by nlinarith [hp.two_le]
  rw [hk1, mul_one] at hk
  omega

/-- Branch (1) witness: `unitaryCayleyGraph (ZMod 6)` is perfect (`ZMod 6 ≃+* ZMod 2 × ZMod 3`,
with `|R_1| = 2`). -/
theorem isPerfect_unitaryCayleyGraph_zmod_six :
    (unitaryCayleyGraph (ZMod 6)).IsPerfect := by
  have hcol : (unitaryCayleyGraph (ZMod 6)).Colorable 2 := by
    refine ⟨⟨fun x ↦ ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩, fun {x y} hadj hval ↦ ?_⟩⟩
    rw [unitaryCayleyGraph_adj, zmod_isUnit_sub_iff_coprime] at hadj
    have hy : y.val ≤ 6 := (ZMod.val_lt y).le
    have hmod : x.val % 2 = y.val % 2 := Fin.ext_iff.mp hval
    have hdvd : 2 ∣ x.val + (6 - y.val) := by omega
    have hcop2 : Nat.Coprime (x.val + (6 - y.val)) 2 := hadj.2.coprime_dvd_right (by decide)
    exact absurd (Nat.dvd_gcd hdvd dvd_rfl) (by rw [hcop2]; decide)
  exact PaperLib.SimpleGraph.Colorable.isPerfect_of_two hcol

/-- Branch (2) witness: `unitaryCayleyGraph (ZMod 3 × ZMod 5)` is perfect (`s = 2, r = 0`). -/
theorem isPerfect_unitaryCayleyGraph_zmod_three_prod_zmod_five :
    (unitaryCayleyGraph (ZMod 3 × ZMod 5)).IsPerfect := by
  have : Nontrivial (ZMod 3) := ⟨⟨0, 1, by decide⟩⟩
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  refine (unitaryCayleyGraphProdIso (ZMod 3) (ZMod 5)).isPerfect_iff.mpr ?_
  rw [unitaryCayleyGraph_zmod_prime_eq_top (by decide),
    unitaryCayleyGraph_zmod_prime_eq_top (by decide)]
  exact SimpleGraph.isPerfect_top_tensorProd_top

/-- Non-semisimple Branch (1) witness: `unitaryCayleyGraph (ZMod 4)` is perfect (`ZMod 4` has
Jacobson radical `(2)` and semisimplification `𝔽_2`). -/
theorem isPerfect_unitaryCayleyGraph_zmod_four :
    (unitaryCayleyGraph (ZMod 4)).IsPerfect := by
  have hcol : (unitaryCayleyGraph (ZMod 4)).Colorable 2 := by
    refine ⟨⟨fun x ↦ ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩, fun {x y} hadj hval ↦ ?_⟩⟩
    rw [unitaryCayleyGraph_adj, zmod_isUnit_sub_iff_coprime] at hadj
    have hy : y.val ≤ 4 := (ZMod.val_lt y).le
    have hmod : x.val % 2 = y.val % 2 := Fin.ext_iff.mp hval
    have hdvd : 2 ∣ x.val + (4 - y.val) := by omega
    have hcop2 : Nat.Coprime (x.val + (4 - y.val)) 2 := hadj.2.coprime_dvd_right (by decide)
    exact absurd (Nat.dvd_gcd hdvd dvd_rfl) (by rw [hcop2]; decide)
  exact PaperLib.SimpleGraph.Colorable.isPerfect_of_two hcol

/-- Non-perfect witness: `unitaryCayleyGraph (ZMod 3 × (ZMod 5 × ZMod 7))` is not perfect
(`s = 3, r = 0`, `|R_i| ≥ 3`). -/
theorem not_isPerfect_unitaryCayleyGraph_zmod_three_prod_zmod_five_prod_zmod_seven :
    ¬ (unitaryCayleyGraph (ZMod 3 × (ZMod 5 × ZMod 7))).IsPerfect := by
  have : Nontrivial (ZMod 3) := ⟨⟨0, 1, by decide⟩⟩
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  have : Nontrivial (ZMod 7) := ⟨⟨0, 1, by decide⟩⟩
  have hadj : ∀ x y : ZMod 3 × (ZMod 5 × ZMod 7),
      (unitaryCayleyGraph (ZMod 3 × (ZMod 5 × ZMod 7))).Adj x y ↔
        IsUnit (x.1 - y.1) ∧ IsUnit (x.2.1 - y.2.1) ∧ IsUnit (x.2.2 - y.2.2) := fun x y ↦ by
    rw [unitaryCayleyGraph_adj_of_nontrivial, Prod.isUnit_iff, Prod.isUnit_iff,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub]
  have hC5 : (unitaryCayleyGraph (ZMod 3 × (ZMod 5 × ZMod 7))).HasInducedCycle 5 := by
    rw [SimpleGraph.hasInducedCycle_five_iff]
    refine ⟨(0, (0, 0)), (1, (1, 1)), (0, (2, 2)), (1, (1, 0)), (2, (2, 1)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hadj]; decide
  obtain ⟨emb⟩ := hC5
  exact fun hperf ↦ PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le
    (by decide) le_rfl (emb.isPerfect hperf)

end ConcreteWitnesses

end MainClassificationTheorem

end Papers.arxiv_2409_01922
