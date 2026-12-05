module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel McGuigan, Katherine Pan, "Bipartite
   and Euclidean Gallai-Ramsey Theory", arXiv:2410.07634 (v1), https://arxiv.org/abs/2410.07634v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07634.EuclideanGallaiRamsey

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concrete Non-Vacuity Witnesses, Tightness Bounds, and Errata Counterexamples

Provides concrete intended-domain witnesses, tightness constructions, regular-simplex product
inhabitation checks, and compiling counterexamples for the boundary discrepancies in
`arXiv:2410.07634v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2410_07634.witness_thm_K_st`,
  `Papers.arxiv_2410_07634.witness_thm_star`,
  `Papers.arxiv_2410_07634.witness_thm_K_2t`: concrete graph Gallai–Ramsey witnesses.
- `Papers.arxiv_2410_07634.not_isGallaiRamsey_completeBipartiteGraph_mul`,
  `Papers.arxiv_2410_07634.not_isOrientedBipartiteGallaiRamsey_mul`: linear-in-`r` tightness
  constructions on $K_{(t - 1)r, (t - 1)r}$.
- `Papers.arxiv_2410_07634.witness_regularSimplexConfig_inhabited`,
  `Papers.arxiv_2410_07634.witness_thm_simplex`,
  `Papers.arxiv_2410_07634.witness_thm_prism_rectangle`,
  `Papers.arxiv_2410_07634.witness_thm_simplex_product`: concrete regular-simplex product
  inhabitation and Euclidean Gallai–Ramsey witnesses.
- `Papers.arxiv_2410_07634.erratum_zarankiewicz_strict_lt`,
  `Papers.arxiv_2410_07634.erratum_zarankiewicz_n_sub_t_add_one`,
  `Papers.arxiv_2410_07634.erratum_size_bound_strict_gt_at_t_one`,
  `Papers.arxiv_2410_07634.erratum_adj_colors_two_diagonal`,
  `Papers.arxiv_2410_07634.erratum_adj_colors_two_diagonal_two_left`,
  `Papers.arxiv_2410_07634.erratum_prism_polytope_at_t_one`: compiling errata counterexamples.

## Source correspondence

- Tightness construction (`introduction.tex:51`):
  `Papers.arxiv_2410_07634.not_isGallaiRamsey_completeBipartiteGraph_mul`,
  `Papers.arxiv_2410_07634.not_isOrientedBipartiteGallaiRamsey_mul`.
- Concrete witnesses for `\label{thm:K_st}`, and `\label{thm:prism_polytope}`:
  `witness_thm_K_st`, `witness_thm_star`, `witness_thm_K_2t`, `witness_thm_simplex_product`,
  `witness_thm_simplex`, `witness_thm_prism_rectangle`.

## Formalization Notes

1. `\label{lem:zarankiewicz}` (`graphnumbers.tex:7-10`): strict `<` with factor `n - t + 1`
   fails at `(1, 1, 2, 2)`, `(2, 1, 2, 2)`, `(3, 1, 2, 2)`, and `(1, 2, 2, 2)`
   (`erratum_zarankiewicz_strict_lt`, `erratum_zarankiewicz_strict_lt_examples`), and when
   `n < t - 1` fails `<` at `(2, 1, 3, 3)` and even fails `≤` at `(1, 1, 5, 3)`
   (`erratum_zarankiewicz_n_sub_t_add_one`).
2. `\label{lem:size_bound}` (`graphnumbers.tex:14-17`): strict `>` fails at `t = 1` on $K_{1, 1}$
   with `(m, s, t, k) = (1, 2, 1, 1)` (`erratum_size_bound_strict_gt_at_t_one`).
3. `\label{lem:adj_colors_2}` (`graphnumbers.tex:87-89`): omitting `i ≠ j` fails along the
   diagonal `i = j = 0`, demonstrated at `(n₁, n₂, r, t) = (1, 1000, 100, 2)` and
   `(2, 990, 100, 2)` for both oriented and unoriented $K_{2, 2}$-freeness
   (`erratum_adj_colors_two_diagonal`, `erratum_adj_colors_two_diagonal_two_left`).
4. `\label{thm:prism_polytope}` (`introduction.tex:74-77`): omitting `2 ≤ t` fails at
   `t = 1, r = 3`, where the integer dimension formula evaluates to `0` while `ℝ⁰` has cardinality
   `1` and cannot contain a `2`-point prism `Q_{2, 1} * Q_{1, 1}`
   (`erratum_prism_polytope_at_t_one`).
-/

public section

namespace Papers.arxiv_2410_07634

open Finset

private def mkBipartiteLabeling {n₁ n₂ : ℕ} {κ : Type*} (f : Fin n₁ → Fin n₂ → κ) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y hxy ↦ match x, y with
      | .inl u, .inr v => f u v
      | .inr v, .inl u => f u v
      | .inl _, .inl _ => False.elim (by simp at hxy)
      | .inr _, .inr _ => False.elim (by simp at hxy))
    (by rintro (u₁ | v₁) (u₂ | v₂) hxy <;> simp at hxy <;> rfl)

private lemma mkBipartiteLabeling_get {n₁ n₂ : ℕ} {κ : Type*} (f : Fin n₁ → Fin n₂ → κ)
    (u : Fin n₁) (v : Fin n₂) :
    (mkBipartiteLabeling f).get (.inl u) (.inr v)
      (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = f u v :=
  SimpleGraph.EdgeLabeling.get_mk ..

/-! ### 1. Graph Gallai–Ramsey Witnesses and Linear Tightness -/

section GraphWitnessesAndTightness

/-- Explicit value `bipartiteLinearBoundConst 2 2 = 768`. -/
theorem witness_bipartiteLinearBoundConst_two_two : bipartiteLinearBoundConst 2 2 = 768 := by
  rw [bipartiteLinearBoundConst_eq_of_two_le (by decide) (by decide)]; decide

/-- Concrete intended-domain witness for $K_{s, t}$ at `s = 2, t = 2, r = 2`
($K_{1536, 1536}$). -/
theorem witness_thm_K_st :
    (completeBipartiteGraph (Fin (bipartiteLinearBoundConst 2 2 * 2))
      (Fin (bipartiteLinearBoundConst 2 2 * 2))).IsGallaiRamsey (Fin 2)
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 2) (Fin 2)) :=
  bipartite_gallaiRamsey_linear_const (by decide) (by decide) (by decide)

/-- Unoriented linear-in-`r` tightness bound on $K_{(t - 1)r, (t - 1)r}$ when `2 ≤ t` and `t ≤ s`:
partitioning vertices into `r` monochromatic blocks of size `t - 1` avoids both rainbow and
monochromatic copies of $K_{s, t}$. -/
theorem not_isGallaiRamsey_completeBipartiteGraph_mul {s t r : ℕ} (ht : 2 ≤ t) (hts : t ≤ s) :
    ¬ (completeBipartiteGraph (Fin ((t - 1) * r)) (Fin ((t - 1) * r))).IsGallaiRamsey (Fin r)
      (completeBipartiteGraph (Fin s) (Fin t)) (completeBipartiteGraph (Fin s) (Fin t)) := by
  rw [SimpleGraph.isGallaiRamsey_iff_of_target_iso
    (SimpleGraph.completeBipartiteGraphSwapIso (Fin s) (Fin t))
    (SimpleGraph.completeBipartiteGraphSwapIso (Fin s) (Fin t))]
  exact SimpleGraph.not_isGallaiRamsey_completeBipartiteGraph_mul ht hts

/-- Oriented linear-in-`r` tightness bound on $K_{(t - 1)r, (t - 1)r}$ for all `2 ≤ s` and
`2 ≤ t`: coloring edge `(u_i, v_j)` by `j / (t - 1)` avoids both oriented rainbow and oriented
monochromatic copies of $K_{s, t}$. -/
theorem not_isOrientedBipartiteGallaiRamsey_mul {s t r : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    ¬ IsOrientedBipartiteGallaiRamsey ((t - 1) * r) ((t - 1) * r) (Fin r) s t s t := by
  rw [isOrientedBipartiteGallaiRamsey_iff]; intro hGR
  by_cases hr0 : r = 0
  · subst hr0
    let C := mkBipartiteLabeling (n₁ := (t - 1) * 0) (n₂ := (t - 1) * 0) (κ := Fin 0)
      fun u _ ↦ Fin.elim0 (Fin.cast (Nat.mul_zero _) u)
    rcases hGR C with hrain | hmono
    · obtain ⟨S, -, hS, -, -⟩ := hasOrientedRainbowBipartite_iff.mp hrain
      have : #S ≤ 0 := by simpa using S.card_le_univ
      omega
    · obtain ⟨c, -⟩ := hasOrientedMonoBipartite_iff.mp hmono; exact Fin.elim0 c
  · let m : ℕ := (t - 1) * r
    let C := mkBipartiteLabeling (n₁ := m) (n₂ := m) (κ := Fin r)
      fun _ j ↦ ⟨j.1 / (t - 1), Nat.div_lt_of_lt_mul j.2⟩
    rcases hGR C with hrain | hmono
    · obtain ⟨S, T, hS, hT, hdist⟩ := hasOrientedRainbowBipartite_iff.mp hrain
      obtain ⟨u₁, hu₁, u₂, hu₂, hune⟩ := one_lt_card.mp (by omega : 1 < #S)
      obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < #T)
      exact hdist hu₁ hv₀ hu₂ hv₀ (fun hEq ↦ hune (Prod.mk.inj hEq).1)
        (by simp [C, mkBipartiteLabeling_get])
    · obtain ⟨c, S, T, hS, hT, hcol⟩ := hasOrientedMonoBipartite_iff.mp hmono
      obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < #S)
      have hdiv (v : Fin m) (hv : v ∈ T) : v.1 / (t - 1) = c.1 := by
        simpa [C, mkBipartiteLabeling_get] using congrArg Fin.val (hcol u₀ hu₀ v hv)
      let f : Fin m → Fin (t - 1) := fun v ↦ ⟨v.1 % (t - 1), Nat.mod_lt v.1 (by omega)⟩
      have hinj : Set.InjOn f (T : Set (Fin m)) := fun v₁ hv₁ v₂ hv₂ hfeq ↦ by
        have hmod : v₁.1 % (t - 1) = v₂.1 % (t - 1) := congrArg Fin.val hfeq
        have h1 := Nat.div_add_mod v₁.1 (t - 1); have h2 := Nat.div_add_mod v₂.1 (t - 1)
        rw [hdiv v₁ hv₁, hmod] at h1; rw [hdiv v₂ hv₂] at h2; exact Fin.ext (by omega)
      have : #T ≤ t - 1 := by
        simpa [Fintype.card_fin] using card_le_card_of_injOn f (fun _ _ ↦ mem_univ _) hinj
      omega

/-- Concrete star Gallai–Ramsey witness at `r = 2, p = 3, q = 3` ($K_{1, 5}$). -/
theorem witness_thm_star :
    (completeBipartiteGraph (Fin 1) (Fin 5)).IsGallaiRamsey (Fin 2)
      (completeBipartiteGraph (Fin 1) (Fin 3)) (completeBipartiteGraph (Fin 1) (Fin 3)) :=
  star_gallaiRamsey 2 3 3

/-- Sharp failure of the star Gallai–Ramsey bound one vertex below `(p - 1)(q - 1) + 1 = 5`. -/
theorem witness_tightness_star :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).IsGallaiRamsey (Fin 2)
      (completeBipartiteGraph (Fin 1) (Fin 3)) (completeBipartiteGraph (Fin 1) (Fin 3)) :=
  SimpleGraph.not_isGallaiRamsey_completeBipartiteGraph_one_four_three_three

/-- Explicit host part sizes `k2tLeftSize 2 2 = 12` and `k2tRightSize 2 2 = 40` at
`r = 2, t = 2`. -/
theorem witness_k2t_sizes_two_two : k2tLeftSize 2 2 = 12 ∧ k2tRightSize 2 2 = 40 := by
  rw [k2tLeftSize_def, k2tRightSize_def]; decide

/-- Concrete witness for the linear $K_{2, t}$ Gallai–Ramsey theorem at `r = 2, t = 2`
($K_{12, 40}$). -/
theorem witness_thm_K_2t :
    (completeBipartiteGraph (Fin (k2tLeftSize 2 2)) (Fin (k2tRightSize 2 2))).IsGallaiRamsey
      (Fin 2) (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 2) (Fin 2)) :=
  k2t_gallaiRamsey (by decide) (by decide)

end GraphWitnessesAndTightness

/-! ### 2. Regular Simplex Product Inhabitation and Euclidean Witnesses -/

section EuclideanWitnesses

/-- Concrete intended-domain inhabitation of regular simplex configurations with positive side
lengths (`1 > 0` and `2 > 0`) and their 6-vertex equilateral triangular prism product in `ℝ⁵`. -/
theorem witness_regularSimplexConfig_inhabited :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      (EuclideanSpace.regularSimplexCoord 2 1).IsRegularSimplexConfig 1 1 ∧
      (EuclideanSpace.regularSimplexCoord 3 2).IsRegularSimplexConfig 2 2 ∧
      ((EuclideanSpace.regularSimplexCoord 2 1).euclideanProd
        (EuclideanSpace.regularSimplexCoord 3 2)).ncard = 6 := by
  refine ⟨by norm_num, by norm_num,
    EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord 1 (by norm_num),
    EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord 2 (by norm_num), ?_⟩
  rw [Set.ncard_euclideanProd, EuclideanSpace.ncard_regularSimplexCoord (by norm_num),
    EuclideanSpace.ncard_regularSimplexCoord (by norm_num)]

/-- Concrete Euclidean simplex Gallai–Ramsey witness (`p = 2, q = 3, b = 1, r = 2` in `ℝ⁸`). -/
theorem witness_thm_simplex :
    EuclideanSpace.ArrowsGallaiRamsey (2 * 3 + 2) 2
      (EuclideanSpace.regularSimplexCoord 3 1) (EuclideanSpace.regularSimplexCoord 4 1) :=
  euclidean_simplex_gallaiRamsey
    (EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord 2 (by norm_num))
    (EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord 3 (by norm_num))

/-- Concrete Euclidean rectangle Gallai–Ramsey witness (`t = 2, r = 2, a = 1, b = 2` in `ℝ⁵²`). -/
theorem witness_thm_prism_rectangle :
    EuclideanSpace.ArrowsGallaiRamsey (8 * 2 + 36) 2
      ((EuclideanSpace.regularSimplexCoord 2 1).euclideanProd
        (EuclideanSpace.regularSimplexCoord 2 2))
      ((EuclideanSpace.regularSimplexCoord 2 1).euclideanProd
        (EuclideanSpace.regularSimplexCoord 2 2)) :=
  euclidean_rectangle_gallaiRamsey
    (EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord 1 (by norm_num))
    (EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord 1 (by norm_num))

/-- Concrete Euclidean simplex-product linear Gallai–Ramsey witness (`s = 2, t = 3, a = 1, b = 2`,
an equilateral triangular prism). -/
theorem witness_thm_simplex_product :
    ∃ C : ℕ, 0 < C ∧ ∀ r : ℕ,
      EuclideanSpace.ArrowsGallaiRamsey (C * r) r
        ((EuclideanSpace.regularSimplexCoord 2 1).euclideanProd
          (EuclideanSpace.regularSimplexCoord 3 2))
        ((EuclideanSpace.regularSimplexCoord 2 1).euclideanProd
          (EuclideanSpace.regularSimplexCoord 3 2)) :=
  euclidean_simplex_product_linear (s := 2) (t := 3) (a := 1) (b := 2)
    (by decide) (by decide)
    (EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord 1 (by norm_num))
    (EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord 2 (by norm_num))

end EuclideanWitnesses

/-! ### 3. Compiling Errata Counterexamples -/

section ErrataCounterexamples

private lemma card_edgeFinset_completeBipartiteGraph_fin (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    #(completeBipartiteGraph (Fin m) (Fin n)).edgeFinset = m * n := by
  rw [← SimpleGraph.sum_degree_inl_eq_card_edgeFinset
    (le_rfl : completeBipartiteGraph (Fin m) (Fin n) ≤ completeBipartiteGraph (Fin m) (Fin n))]
  have hdeg (u : Fin m) : (completeBipartiteGraph (Fin m) (Fin n)).degree (.inl u) = n := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl u) =
        (Finset.univ : Finset (Fin n)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp
    rw [heq, card_map, card_univ, Fintype.card_fin]
  simp_rw [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private lemma zarankiewicz_eq_mul_of_min_lt {m n s t : ℕ} (hlt : min m n < min s t) :
    SimpleGraph.zarankiewicz m n s t = m * n := by
  classical
  apply le_antisymm
  · rw [SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
      (Fintype.card_fin s) (Fintype.card_fin t)]
    intro G _ hG _
    exact (card_le_card (SimpleGraph.edgeFinset_mono hG)).trans_eq
      (card_edgeFinset_completeBipartiteGraph_fin m n)
  · rcases Nat.eq_zero_or_pos (m * n) with hmn | hpos
    · rw [hmn]; exact Nat.zero_le _
    · suffices m * n - 1 < SimpleGraph.zarankiewicz m n s t by omega
      rw [SimpleGraph.lt_zarankiewicz_iff (Fintype.card_fin m) (Fintype.card_fin n)
        (Fintype.card_fin s) (Fintype.card_fin t)]
      refine ⟨completeBipartiteGraph (Fin m) (Fin n), inferInstance, le_rfl, fun ⟨f⟩ ↦ ?_, ?_⟩
      · have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
        have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
        rcases f.completeBipartiteGraph_part_dichotomy le_rfl with ⟨gα, gβ, -⟩ | ⟨gα, gβ, -⟩ <;>
          { have := Fintype.card_le_of_embedding gα
            have := Fintype.card_le_of_embedding gβ
            simp only [Fintype.card_fin] at *; omega }
      · rw [card_edgeFinset_completeBipartiteGraph_fin]; omega

/-- Counterexample to strict `<` in the Kővári–Sós–Turán upper bound with factor `n - t + 1` at
`(m, n, s, t) = (1, 1, 2, 2)`: both sides equal `1`, so strict inequality fails. -/
theorem erratum_zarankiewicz_strict_lt :
    ¬ ((SimpleGraph.zarankiewicz 1 1 2 2 : ℝ) <
      ((2 : ℝ) - 1) ^ ((1 : ℝ) / (2 : ℝ)) * ((1 : ℝ) - (2 : ℝ) + 1) *
        (1 : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ)) + ((2 : ℝ) - 1) * (1 : ℝ)) := by
  rw [zarankiewicz_eq_mul_of_min_lt (by decide)]; norm_num

/-- Additional counterexamples to strict `<` in the Kővári–Sós–Turán upper bound with factor
`n - t + 1` at `(2, 1, 2, 2)`, `(3, 1, 2, 2)`, and `(1, 2, 2, 2)` (where `n - t + 1 > 0`). -/
theorem erratum_zarankiewicz_strict_lt_examples :
    ¬ ((SimpleGraph.zarankiewicz 2 1 2 2 : ℝ) <
      ((2 : ℝ) - 1) ^ ((1 : ℝ) / (2 : ℝ)) * ((1 : ℝ) - (2 : ℝ) + 1) *
        (2 : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ)) + ((2 : ℝ) - 1) * (2 : ℝ)) ∧
    ¬ ((SimpleGraph.zarankiewicz 3 1 2 2 : ℝ) <
      ((2 : ℝ) - 1) ^ ((1 : ℝ) / (2 : ℝ)) * ((1 : ℝ) - (2 : ℝ) + 1) *
        (3 : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ)) + ((2 : ℝ) - 1) * (3 : ℝ)) ∧
    ¬ ((SimpleGraph.zarankiewicz 1 2 2 2 : ℝ) <
      ((2 : ℝ) - 1) ^ ((1 : ℝ) / (2 : ℝ)) * ((2 : ℝ) - (2 : ℝ) + 1) *
        (1 : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ)) + ((2 : ℝ) - 1) * (1 : ℝ)) := by
  rw [zarankiewicz_eq_mul_of_min_lt (m := 2) (n := 1) (s := 2) (t := 2) (by decide),
    zarankiewicz_eq_mul_of_min_lt (m := 3) (n := 1) (s := 2) (t := 2) (by decide),
    zarankiewicz_eq_mul_of_min_lt (m := 1) (n := 2) (s := 2) (t := 2) (by decide)]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- Counterexamples to the `n - t + 1` factor in the Kővári–Sós–Turán formula when `n < t - 1`:
at `(m, n, s, t) = (2, 1, 3, 3)` strict `<` fails (`2 = 2`), and at `(m, n, s, t) = (1, 1, 5, 3)`
even non-strict `≤` fails (`1 > 2 - 4 ^ (1 / 3)`). -/
theorem erratum_zarankiewicz_n_sub_t_add_one :
    ¬ ((SimpleGraph.zarankiewicz 2 1 3 3 : ℝ) <
      ((3 : ℝ) - 1) ^ ((1 : ℝ) / (3 : ℝ)) * ((1 : ℝ) - (3 : ℝ) + 1) *
        (2 : ℝ) ^ (1 - (1 : ℝ) / (3 : ℝ)) + ((3 : ℝ) - 1) * (2 : ℝ)) ∧
    ¬ ((SimpleGraph.zarankiewicz 1 1 5 3 : ℝ) ≤
      ((5 : ℝ) - 1) ^ ((1 : ℝ) / (3 : ℝ)) * ((1 : ℝ) - (3 : ℝ) + 1) *
        (1 : ℝ) ^ (1 - (1 : ℝ) / (3 : ℝ)) + ((3 : ℝ) - 1) * (1 : ℝ)) := by
  rw [zarankiewicz_eq_mul_of_min_lt (m := 2) (n := 1) (s := 3) (t := 3) (by decide),
    zarankiewicz_eq_mul_of_min_lt (m := 1) (n := 1) (s := 5) (t := 3) (by decide)]
  refine ⟨?_, ?_⟩
  · have hmul : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    norm_num; linarith
  · have hgt : (1 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by positivity)
    norm_num at hgt ⊢; linarith

/-- Counterexample to strict `>` in the bipartite right-part lower bound at `t = 1`:
`H = K_{1, 1}` is $K_{2, 1}$-free and every left vertex has degree `1`, yet
`(1 / (2 - 1)) ^ (1 / 1) * (1 - 1 + 1) = 1 = |V|`. -/
theorem erratum_size_bound_strict_gt_at_t_one :
    ∃ (H : SimpleGraph (Fin 1 ⊕ Fin 1)) (_ : DecidableRel H.Adj),
      H ≤ completeBipartiteGraph (Fin 1) (Fin 1) ∧
      (completeBipartiteGraph (Fin 2) (Fin 1)).Free H ∧
      (∀ u : Fin 1, 1 ≤ H.degree (.inl u)) ∧
      ¬ (((1 : ℝ) / ((2 : ℝ) - 1)) ^ ((1 : ℝ) / (1 : ℝ)) * ((1 : ℝ) - (1 : ℝ) + 1) <
        (Fintype.card (Fin 1) : ℝ)) := by
  classical
  refine ⟨completeBipartiteGraph (Fin 1) (Fin 1), inferInstance, le_rfl,
    fun ⟨f⟩ ↦ ?_, fun u ↦ ?_, by norm_num⟩
  · have hcard := Fintype.card_le_of_injective f f.injective; simp at hcard
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨.inr 0,
      ((completeBipartiteGraph (Fin 1) (Fin 1)).mem_neighborFinset (.inl u) (.inr 0)).mpr
        (SimpleGraph.completeBipartiteGraph_adj_inl_inr u 0)⟩

private lemma card_filter_mod_le {n M q r₀ : ℕ} (hn : n ≤ M * q) :
    #(Finset.univ.filter fun k : Fin n ↦ k.1 % M = r₀) ≤ q := by
  let qMap : Fin n → Fin q := fun k ↦ ⟨k.1 / M, Nat.div_lt_of_lt_mul (k.2.trans_le hn)⟩
  have hinj : Set.InjOn qMap ((Finset.univ.filter fun k : Fin n ↦ k.1 % M = r₀) : Set (Fin n)) :=
    fun k₁ hk₁ k₂ hk₂ hq ↦ by
      have hm₁ : k₁.1 % M = r₀ := (mem_filter.mp hk₁).2
      have hm₂ : k₂.1 % M = r₀ := (mem_filter.mp hk₂).2
      have hdiv : k₁.1 / M = k₂.1 / M := congrArg Fin.val hq
      have h1 := Nat.div_add_mod k₁.1 M; have h2 := Nat.div_add_mod k₂.1 M
      rw [hdiv, hm₁] at h1; rw [hm₂] at h2; exact Fin.ext (h1.symm.trans h2)
  simpa [Fintype.card_fin] using card_le_card_of_injOn qMap (fun _ _ ↦ mem_univ _) hinj

/-- Diagonal counterexample (`i = j = 0`) to the pairwise monochromatic-degree bound without
`i ≠ j` at `(n₁, n₂, r, t) = (1, 1000, 100, 2)`: coloring edge `(0, k)` by `k % 100` is both
oriented and unoriented `(K_{2, 2}, K_{2, 2})`-free, yet every color has degree
`10 < (1000 - 101) / 4 = 224.75`. -/
theorem erratum_adj_colors_two_diagonal :
    ∃ C : (completeBipartiteGraph (Fin 1) (Fin 1000)).EdgeLabeling (Fin 100),
      ¬ HasOrientedRainbowBipartite C 2 2 ∧
      ¬ HasOrientedMonoBipartite C 2 2 ∧
      ¬ C.HasRainbowCopy (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      ¬ C.HasMonoCopy (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      ∀ c : Fin 100,
        (#(Finset.univ.filter fun k : Fin 1000 ↦
          C.get (.inl 0) (.inr k)
            (SimpleGraph.completeBipartiteGraph_adj_inl_inr 0 k) = c) : ℝ) <
          ((1000 : ℝ) - ((2 : ℝ) - 1) * ((100 : ℝ) + 1)) / (4 * ((2 : ℝ) - 1)) := by
  let C := mkBipartiteLabeling (n₁ := 1) (n₂ := 1000) (κ := Fin 100)
    fun _ k ↦ ⟨k.1 % 100, Nat.mod_lt k.1 (by decide)⟩
  have hno_two (S : Finset (Fin 1)) (hS : #S = 2) : False := by
    have : #S ≤ 1 := by simpa using S.card_le_univ
    omega
  refine ⟨C, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨S, -, hS, -⟩ := hasOrientedRainbowBipartite_iff.mp h; exact hno_two S hS
  · obtain ⟨-, S, -, hS, -⟩ := hasOrientedMonoBipartite_iff.mp h; exact hno_two S hS
  · rw [SimpleGraph.EdgeLabeling.hasRainbowCopy_completeBipartiteGraph_fin_iff
      (by decide) (by decide)] at h
    rcases h with ⟨S, -, hS, -⟩ | ⟨S, -, hS, -⟩ <;> exact hno_two S hS
  · rw [SimpleGraph.EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_iff
      (by decide) (by decide)] at h
    rcases h with ⟨-, ⟨S, -, hS, -⟩ | ⟨S, -, hS, -⟩⟩ <;> exact hno_two S hS
  · have hsub : (Finset.univ.filter fun k : Fin 1000 ↦
        C.get (.inl 0) (.inr k) (SimpleGraph.completeBipartiteGraph_adj_inl_inr 0 k) = c) ⊆
        Finset.univ.filter (fun k : Fin 1000 ↦ k.1 % 100 = c.1) := fun k hk ↦
      mem_filter.mpr ⟨mem_univ _,
        by simpa [C, mkBipartiteLabeling_get] using congrArg Fin.val (mem_filter.mp hk).2⟩
    have hle : (#(Finset.univ.filter fun k : Fin 1000 ↦
        C.get (.inl 0) (.inr k) (SimpleGraph.completeBipartiteGraph_adj_inl_inr 0 k) = c) : ℝ) ≤
        10 := by
      exact_mod_cast (card_le_card hsub).trans
        (card_filter_mod_le (M := 100) (q := 10) (by decide))
    linarith

/-- Two-left-vertex diagonal counterexample (`i = j = 0`) to the pairwise monochromatic-degree
bound without `i ≠ j` at `(n₁, n₂, r, t) = (2, 990, 100, 2)`: coloring `(0, k)` by `k % 99` and
`(1, k)` by `99` avoids both oriented and unoriented rainbow or monochromatic $K_{2, 2}$, while
vertex `0` has monochromatic degree at most `10 < 889 / 4`. -/
theorem erratum_adj_colors_two_diagonal_two_left :
    ∃ C : (completeBipartiteGraph (Fin 2) (Fin 990)).EdgeLabeling (Fin 100),
      ¬ HasOrientedRainbowBipartite C 2 2 ∧
      ¬ HasOrientedMonoBipartite C 2 2 ∧
      ¬ C.HasRainbowCopy (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      ¬ C.HasMonoCopy (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      ∀ c : Fin 100,
        (#(Finset.univ.filter fun k : Fin 990 ↦
          C.get (.inl 0) (.inr k)
            (SimpleGraph.completeBipartiteGraph_adj_inl_inr 0 k) = c) : ℝ) <
          ((990 : ℝ) - ((2 : ℝ) - 1) * ((100 : ℝ) + 1)) / (4 * ((2 : ℝ) - 1)) := by
  let C := mkBipartiteLabeling (n₁ := 2) (n₂ := 990) (κ := Fin 100)
    fun u k ↦ if u = 0 then ⟨k.1 % 99, by omega⟩ else ⟨99, by decide⟩
  have hS_eq {S : Finset (Fin 2)} (hS : #S = 2) : S = univ :=
    eq_univ_of_card S (by simpa using hS)
  have hno_rain : ¬ HasOrientedRainbowBipartite C 2 2 := fun h ↦ by
    obtain ⟨S, T, hS, hT, hdist⟩ := hasOrientedRainbowBipartite_iff.mp h
    rw [hS_eq hS] at hdist
    obtain ⟨k₁, hk₁, k₂, hk₂, hkne⟩ := one_lt_card.mp (by omega : 1 < #T)
    exact hdist (mem_univ (1 : Fin 2)) hk₁ (mem_univ (1 : Fin 2)) hk₂
      (fun hEq ↦ hkne (Prod.mk.inj hEq).2) (by simp [C, mkBipartiteLabeling_get])
  have hno_mono : ¬ HasOrientedMonoBipartite C 2 2 := fun h ↦ by
    obtain ⟨c, S, T, hS, hT, hcol⟩ := hasOrientedMonoBipartite_iff.mp h
    rw [hS_eq hS] at hcol
    obtain ⟨k₀, hk₀⟩ := card_pos.mp (by omega : 0 < #T)
    have hc0 : (⟨k₀.1 % 99, by omega⟩ : Fin 100) = c := by
      simpa [C, mkBipartiteLabeling_get] using hcol 0 (mem_univ _) k₀ hk₀
    have hc1 : (⟨99, by decide⟩ : Fin 100) = c := by
      simpa [C, mkBipartiteLabeling_get] using hcol 1 (mem_univ _) k₀ hk₀
    have hval : k₀.1 % 99 = 99 := congrArg Fin.val (hc0.trans hc1.symm)
    omega
  refine ⟨C, hno_rain, hno_mono, fun h ↦ ?_, fun h ↦ ?_, fun c ↦ ?_⟩
  · rw [SimpleGraph.EdgeLabeling.hasRainbowCopy_completeBipartiteGraph_fin_iff
      (by decide) (by decide)] at h
    rcases h with ⟨S, T, hS, hT, hr⟩ | ⟨S, T, hS, hT, hr⟩ <;>
      exact hno_rain (hasOrientedRainbowBipartite_iff.mpr ⟨S, T, hS, hT, hr⟩)
  · rw [SimpleGraph.EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_iff
      (by decide) (by decide)] at h
    rcases h with ⟨c, ⟨S, T, hS, hT, hm⟩ | ⟨S, T, hS, hT, hm⟩⟩ <;>
      exact hno_mono (hasOrientedMonoBipartite_iff.mpr ⟨c, S, T, hS, hT, hm⟩)
  · have hsub : (Finset.univ.filter fun k : Fin 990 ↦
        C.get (.inl 0) (.inr k) (SimpleGraph.completeBipartiteGraph_adj_inl_inr 0 k) = c) ⊆
        Finset.univ.filter (fun k : Fin 990 ↦ k.1 % 99 = c.1) := fun k hk ↦
      mem_filter.mpr ⟨mem_univ _,
        by simpa [C, mkBipartiteLabeling_get] using congrArg Fin.val (mem_filter.mp hk).2⟩
    have hle : (#(Finset.univ.filter fun k : Fin 990 ↦
        C.get (.inl 0) (.inr k) (SimpleGraph.completeBipartiteGraph_adj_inl_inr 0 k) = c) : ℝ) ≤
        10 := by
      exact_mod_cast (card_le_card hsub).trans
        (card_filter_mod_le (M := 99) (q := 10) (by decide))
    linarith

/-- Counterexample to the right prismatic polytope formula without `2 ≤ t` at `t = 1, r = 3,
a = 1, b = 1`: `Q_{2, 1}` is a `1`-simplex of length `1`, `Q_{1, 1}` is a `(1 - 1)`-simplex of
side length `1`, the integer dimension formula `(6 * (1 - 1) - 1) * 3 + 3 * (1 - 1) * (3 + 1) +
2 * (1 - 1) * (6 * (1 - 1)).choose 2 + 3` evaluates to `0`, yet `ℝ⁰` has cardinality `1` and cannot
contain a `2`-point prism congruent to `Q_{2, 1} * Q_{1, 1}`. -/
theorem erratum_prism_polytope_at_t_one :
    ((6 * ((1 : ℤ) - 1) - 1) * 3 + 3 * ((1 : ℤ) - 1) * (3 + 1) +
        2 * ((1 : ℤ) - 1) * ((6 * (1 - 1)).choose 2 : ℤ) + 3 = 0) ∧
      (EuclideanSpace.regularSimplexCoord 2 1).IsRegularSimplexConfig 1 1 ∧
      (EuclideanSpace.regularSimplexCoord 1 1).IsRegularSimplexConfig (1 - 1) 1 ∧
      ¬ EuclideanSpace.ArrowsGallaiRamsey 0 3
        ((EuclideanSpace.regularSimplexCoord 2 1).euclideanProd
          (EuclideanSpace.regularSimplexCoord 1 1))
        ((EuclideanSpace.regularSimplexCoord 2 1).euclideanProd
          (EuclideanSpace.regularSimplexCoord 1 1)) := by
  refine ⟨by decide,
    EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord 1 (by norm_num),
    EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord 0 (by norm_num),
    fun h ↦ ?_⟩
  rw [EuclideanSpace.arrowsGallaiRamsey_iff] at h
  have hncard :
      ((EuclideanSpace.regularSimplexCoord 2 1).euclideanProd
        (EuclideanSpace.regularSimplexCoord 1 1)).ncard = 2 := by
    rw [Set.ncard_euclideanProd, EuclideanSpace.ncard_regularSimplexCoord (by norm_num),
      EuclideanSpace.ncard_regularSimplexCoord (by norm_num)]
  have hbad : ∀ S : Set (EuclideanSpace ℝ (Fin 0)),
      ((EuclideanSpace.regularSimplexCoord 2 1).euclideanProd
        (EuclideanSpace.regularSimplexCoord 1 1)).AreCongruent S → False := fun S hcongr ↦ by
    have hle : S.ncard ≤ 1 :=
      (Set.ncard_le_ncard (Set.subset_univ S)).trans (by simp [Set.ncard_univ])
    have heq : S.ncard = 2 := hcongr.ncard_eq.symm.trans hncard
    omega
  rcases h (fun _ ↦ 0) with ⟨S, hcongr, -⟩ | ⟨S, hcongr, -⟩ <;> exact hbad S hcongr

end ErrataCounterexamples

end Papers.arxiv_2410_07634
