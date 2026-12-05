module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Bailey, David Brown, Michael Snyder,
   Nicole Turner, "Dot Product Representations of Graphs Using Tropical Arithmetic",
   arXiv:2402.14953v1, https://arxiv.org/abs/2402.14953. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2402_14953.Caterpillars
public import Papers.arxiv_2402_14953.DualityAndBounds

import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Classical vs. Tropical Dot Product Dimensions and Conjecture Disproof

This module formalizes the comparisons between classical Euclidean dot product dimension (`ρ`),
min-plus tropical dot product dimension (`ρ_T`), and max-plus tropical dot product dimension
(`ρ_{T̂}`), together with the separation (`P₆`) and conjecture disproof (`P₆ᶜ`) from
`Tropical_ArXiv.tex` (`arXiv:2402.14953v1`, `L137`, `L309`,
`L384-388`, `L464`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2402_14953.dotProductDim_completeBipartiteGraph`:
  `(completeBipartiteGraph (Fin m) (Fin n)).dotProductDim = min m n` (`L137`, `L309`, citing
  Fiduccia–Scheinerman–Trenk–Zito 1998).
- `Papers.arxiv_2402_14953.dotProductDim_le_thresholdDimension` and
  `Papers.arxiv_2402_14953.dotProductDim_le_maxTropicalDotProductDim`:
  `G.dotProductDim ≤ G.thresholdDimension` and `G.dotProductDim ≤ G.maxTropicalDotProductDim`
  (`L309`, citing Reiterman–Rödl–Šiňajová 1989).
- `Papers.arxiv_2402_14953.dotProductDim_twoK2Graph`,
  `Papers.arxiv_2402_14953.dotProductDim_twoK2_lt_minTropical`,
  `Papers.arxiv_2402_14953.minTropicalDotProductDim_completeBipartiteGraph`,
  `Papers.arxiv_2402_14953.minTropical_lt_dotProductDim_completeBipartite`, and
  `Papers.arxiv_2402_14953.classical_and_minTropical_incomparable`: two-way incomparability of
  `ρ` and `ρ_T` via `2K₂` (`1 < 2`) and `K_{m,n}` for `m, n ≥ 3` (`2 < min m n`).
- `indepNum_pathGraph_six`, `thresholdDimension_pathGraph_six`,
  `not_isThresholdGraph_pathGraph_six`, `maxTropicalDotProductDim_pathGraph_six`,
  `minTropicalDotProductDim_pathGraph_six`, `minTropicalDotProductDim_compl_pathGraph_six`,
  `maxTropicalDotProductDim_compl_pathGraph_six`,
  `minTropicalDotProductDim_pathGraph_six_lt_maxTropicalDotProductDim`,
  `maxTropicalDotProductDim_compl_pathGraph_six_lt_minTropicalDotProductDim`,
  `thm_exists_min_ne_max`, and `disproof_min_le_max_conjecture`: separation
  `ρ_T(P₆) = 2 ≠ 3 = ρ_{T̂}(P₆)` and disproof of `∀ G, ρ_T(G) ≤ ρ_{T̂}(G)` via `P₆ᶜ`
  (`L384-388`, `L464`).

## Source correspondence

- `Tropical_ArXiv.tex`:
  - `L137`, `L309` (`\cite{Fid98}`): `dotProductDim_completeBipartiteGraph`.
  - `L309` (`\cite{Reit89}`): `dotProductDim_le_thresholdDimension`,
    `dotProductDim_le_maxTropicalDotProductDim`, `dotProductDim_twoK2Graph`,
    `dotProductDim_twoK2_lt_minTropical`, `minTropicalDotProductDim_completeBipartiteGraph`,
    `minTropical_lt_dotProductDim_completeBipartite`, `classical_and_minTropical_incomparable`.
  - `L384-388`, `L464`: `indepNum_pathGraph_six`, `thresholdDimension_pathGraph_six`,
    `not_isThresholdGraph_pathGraph_six`, `maxTropicalDotProductDim_pathGraph_six`,
    `minTropicalDotProductDim_pathGraph_six`, `minTropicalDotProductDim_compl_pathGraph_six`,
    `maxTropicalDotProductDim_compl_pathGraph_six`, `thm_exists_min_ne_max`,
    `disproof_min_le_max_conjecture`.

## Formalization Notes

- **False conjecture (`L388`, repeated as Open Question 1 at `L464`)**: The conjecture
  `∀ G, ρ_T(G) ≤ ρ_{T̂}(G)` is false, disproved by the 6-vertex path complement `P₆ᶜ`, which has
  `ρ_T(P₆ᶜ) = 3 > 2 = ρ_{T̂}(P₆ᶜ)` (`disproof_min_le_max_conjecture`).
-/

public section

namespace Papers.arxiv_2402_14953

open SimpleGraph

/-! ### Classical dot product dimension of complete bipartite graphs -/

section CompleteBipartite

private def completeBipartiteSwapIso (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' {u v} := by
    rcases u with u | u <;> rcases v with v | v <;> simp [completeBipartiteGraph]

private lemma dotProductDim_completeBipartiteGraph_le_left (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).dotProductDim ≤ m := by
  rw [dotProductDim_le_iff]
  let f : Fin m ⊕ Fin n → Fin m → ℝ
    | .inl i => fun r ↦ if r = i then (m : ℝ) + 1 else 0
    | .inr _ => fun _ ↦ 1 / ((m : ℝ) + 1)
  refine ⟨f, 1, zero_lt_one, fun u v huv ↦ ?_⟩
  rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
  · have hne : i₁ ≠ i₂ := fun h ↦ huv (congrArg Sum.inl h)
    have hdot : f (.inl i₁) ⬝ᵥ f (.inl i₂) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : r = i₁
      · subst h1; simp [f, hne]
      · simp [f, h1]
    rw [hdot]
    simp [completeBipartiteGraph]
  · have hdot : f (.inl i₁) ⬝ᵥ f (.inr j₂) = 1 := by
      rw [dotProduct, Finset.sum_eq_single i₁]
      · have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        simp only [f, ↓reduceIte]
        field_simp
      · intro r _ hr
        simp [f, hr]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    rw [hdot]
    simp [completeBipartiteGraph]
  · have hdot : f (.inr j₁) ⬝ᵥ f (.inl i₂) = 1 := by
      rw [dotProduct_comm, dotProduct, Finset.sum_eq_single i₂]
      · have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        simp only [f, ↓reduceIte]
        field_simp
      · intro r _ hr
        simp [f, hr]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    rw [hdot]
    simp [completeBipartiteGraph]
  · have hdot : f (.inr j₁) ⬝ᵥ f (.inr j₂) = (m : ℝ) / ((m : ℝ) + 1) ^ 2 := by
      simp only [dotProduct, f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hlt : (m : ℝ) / ((m : ℝ) + 1) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    rw [hdot]
    simp [completeBipartiteGraph, hlt.not_ge]

private lemma dotProductDim_completeBipartiteGraph_le (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).dotProductDim ≤ min m n := by
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn]
    exact dotProductDim_completeBipartiteGraph_le_left m n
  · rw [min_eq_right hnm, (completeBipartiteSwapIso (Fin m) (Fin n)).dotProductDim_eq]
    exact dotProductDim_completeBipartiteGraph_le_left n m

private lemma exists_prob_vec_sum_sq_lt_one {d k : ℕ} (hkd : k < d) (g : Fin d → Fin k → ℝ)
    (hg : ∀ i j : Fin d, i ≠ j → g i ⬝ᵥ g j < 1) :
    ∃ p : Fin d → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∑ r : Fin k, (∑ i : Fin d, p i * g i r) ^ 2 < 1 := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x r ↦ ∑ i : Fin d, x i * g i r
      map_add' := fun x y ↦ funext fun r ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ funext fun r ↦ by simp [mul_assoc, Finset.mul_sum] }
  have hfr : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (Fin d → ℝ) := by
    simpa [Module.finrank_fin_fun] using hkd
  obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfr)
  let x : Fin d → ℝ := if 0 ≤ ∑ i, x₀ i then x₀ else -x₀
  have hx_ne : x ≠ 0 := by
    dsimp [x]
    split_ifs
    · exact hx₀_ne
    · exact neg_ne_zero.mpr hx₀_ne
  have hx_ker : L x = 0 := by
    have h0 : L x₀ = 0 := LinearMap.mem_ker.mp hx₀_ker
    dsimp [x]
    split_ifs
    · exact h0
    · rw [map_neg, h0, neg_zero]
  have hx_sum : 0 ≤ ∑ i, x i := by
    dsimp [x]
    split_ifs with hs
    · exact hs
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_nonneg]
      linarith
  let xp : Fin d → ℝ := fun i ↦ max (x i) 0
  let xn : Fin d → ℝ := fun i ↦ max (-x i) 0
  have hxp_nn : ∀ i, 0 ≤ xp i := fun i ↦ le_max_right _ _
  have hxn_nn : ∀ i, 0 ≤ xn i := fun i ↦ le_max_right _ _
  have hx_split : ∀ i, x i = xp i - xn i := fun i ↦ by
    dsimp [xp, xn]
    rcases le_total (x i) 0 with hi | hi <;> simp [hi]
  have hx_disj : ∀ i, xp i * xn i = 0 := fun i ↦ by
    dsimp [xp, xn]
    rcases le_total (x i) 0 with hi | hi <;> simp [hi]
  have hsum_split : ∑ i, x i = ∑ i, xp i - ∑ i, xn i := by
    simp_rw [hx_split, Finset.sum_sub_distrib]
  have hS_pos : 0 < ∑ i, xp i := by
    have hnn : 0 ≤ ∑ i, xp i := Finset.sum_nonneg fun i _ ↦ hxp_nn i
    refine lt_of_le_of_ne hnn fun hzero ↦ hx_ne (funext fun i ↦ ?_)
    have hpz : ∑ j, xp j = 0 := hzero.symm
    have hnz : ∑ j, xn j = 0 := by
      have hle : ∑ j, xn j ≤ 0 := by linarith
      exact le_antisymm hle (Finset.sum_nonneg fun j _ ↦ hxn_nn j)
    have hpi : xp i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hxp_nn j).mp hpz i (Finset.mem_univ i)
    have hni : xn i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hxn_nn j).mp hnz i (Finset.mem_univ i)
    simp [hx_split i, hpi, hni]
  let S : ℝ := ∑ i, xp i
  let p : Fin d → ℝ := fun i ↦ xp i / S
  let q : Fin d → ℝ := fun i ↦ xn i / S
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ div_nonneg (hxp_nn i) hS_pos.le
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (hxn_nn i) hS_pos.le
  have hp_sum : ∑ i, p i = 1 := by
    simp only [p, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hS_pos.ne'
  have hq_sum_le : ∑ i, q i ≤ 1 := by
    simp only [q, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_one hS_pos]
    change ∑ i, xn i ≤ ∑ i, xp i
    linarith
  have hpq_disj : ∀ i, p i * q i = 0 := fun i ↦ by
    dsimp [p, q]
    rw [div_mul_div_comm, hx_disj i, zero_div]
  have hLp_eq_Lq : L p = L q := by
    have hpq_eq : p - q = S⁻¹ • x := funext fun i ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, p, q, hx_split i]
      ring
    have hdiff : L p - L q = 0 := by
      rw [← map_sub, hpq_eq, map_smul, hx_ker, smul_zero]
    exact sub_eq_zero.mp hdiff
  refine ⟨p, hp_nn, hp_sum, ?_⟩
  have hsq_eq : ∑ r : Fin k, (∑ i : Fin d, p i * g i r) ^ 2 =
      ∑ z : Fin d × Fin d, p z.1 * q z.2 * (g z.1 ⬝ᵥ g z.2) := by
    have h1 : ∑ r : Fin k, (∑ i : Fin d, p i * g i r) ^ 2 = ∑ r : Fin k, L p r * L q r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : L p r = L q r := congrFun hLp_eq_Lq r
      change (L p r) ^ 2 = L p r * L q r
      rw [sq, hr]
    rw [h1]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    calc
      ∑ r : Fin k, (∑ i : Fin d, p i * g i r) * (∑ j : Fin d, q j * g j r)
          = ∑ r : Fin k, ∑ i : Fin d, ∑ j : Fin d, (p i * q j) * (g i r * g j r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ r : Fin k, (p i * q j) * (g i r * g j r) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d, p i * q j * (g i ⬝ᵥ g j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum, dotProduct]
      _ = ∑ z : Fin d × Fin d, p z.1 * q z.2 * (g z.1 ⬝ᵥ g z.2) :=
            (Fintype.sum_prod_type fun z : Fin d × Fin d ↦ p z.1 * q z.2 * (g z.1 ⬝ᵥ g z.2)).symm
  rw [hsq_eq]
  by_cases hq_zero : ∑ j, q j = 0
  · have hq_all : ∀ j, q j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hq_nn i).mp hq_zero j (Finset.mem_univ j)
    have hzero : ∑ z : Fin d × Fin d, p z.1 * q z.2 * (g z.1 ⬝ᵥ g z.2) = 0 :=
      Finset.sum_eq_zero fun z _ ↦ by simp [hq_all z.2]
    rw [hzero]
    exact zero_lt_one
  · have hq_pos : 0 < ∑ j, q j :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hq_nn j) (Ne.symm hq_zero)
    have hi₀ : ∃ i₀ : Fin d, 0 < p i₀ := by
      by_contra! hle
      have hsum_le : ∑ i : Fin d, p i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
      linarith
    have hj₀ : ∃ j₀ : Fin d, 0 < q j₀ := by
      by_contra! hle
      have hsum_le : ∑ j : Fin d, q j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hle j
      linarith
    rcases hi₀ with ⟨i₀, hi₀⟩
    rcases hj₀ with ⟨j₀, hj₀⟩
    have hij₀ : i₀ ≠ j₀ := by
      intro heq
      subst heq
      have hpos : 0 < p i₀ * q i₀ := mul_pos hi₀ hj₀
      linarith [hpq_disj i₀]
    have hlt_sum : ∑ z : Fin d × Fin d, p z.1 * q z.2 * (g z.1 ⬝ᵥ g z.2) <
        ∑ z : Fin d × Fin d, p z.1 * q z.2 := by
      refine Finset.sum_lt_sum (fun z _ ↦ ?_)
        ⟨(i₀, j₀), Finset.mem_univ _, ?_⟩
      · by_cases hEq : z.1 = z.2
        · have hz0 : p z.1 * q z.2 = 0 := hEq ▸ hpq_disj z.1
          simp [hz0]
        · exact mul_le_of_le_one_right (mul_nonneg (hp_nn z.1) (hq_nn z.2)) (hg z.1 z.2 hEq).le
      · exact mul_lt_of_lt_one_right (mul_pos hi₀ hj₀) (hg i₀ j₀ hij₀)
    have hprod_sum : ∑ z : Fin d × Fin d, p z.1 * q z.2 ≤ 1 := by
      rw [Fintype.sum_prod_type]
      have hmul : (∑ i : Fin d, ∑ j : Fin d, p i * q j) = (∑ i, p i) * (∑ j, q j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hmul, hp_sum, one_mul]
      exact hq_sum_le
    exact lt_of_lt_of_le hlt_sum hprod_sum

/-- **Fiduccia–Scheinerman–Trenk–Zito (1998)** (`L137`, `L309`): the classical Euclidean dot
product dimension of the complete bipartite graph `K_{m,n}` equals `min m n`. -/
theorem dotProductDim_completeBipartiteGraph (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).dotProductDim = min m n := by
  apply le_antisymm (dotProductDim_completeBipartiteGraph_le m n)
  rw [le_dotProductDim_iff]
  intro k hrep
  by_contra! hlt
  have hkm : k < m := lt_of_lt_of_le hlt (min_le_left m n)
  have hkn : k < n := lt_of_lt_of_le hlt (min_le_right m n)
  obtain ⟨f, hf⟩ := hrep.exists_one
  have hL : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → f (.inl i₁) ⬝ᵥ f (.inl i₂) < 1 := by
    intro i₁ i₂ hne
    by_contra! hle
    have hadj : (completeBipartiteGraph (Fin m) (Fin n)).Adj (.inl i₁) (.inl i₂) :=
      (hf.2 (fun h ↦ hne (Sum.inl.inj h))).mpr hle
    simp [completeBipartiteGraph] at hadj
  have hR : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → f (.inr j₁) ⬝ᵥ f (.inr j₂) < 1 := by
    intro j₁ j₂ hne
    by_contra! hle
    have hadj : (completeBipartiteGraph (Fin m) (Fin n)).Adj (.inr j₁) (.inr j₂) :=
      (hf.2 (fun h ↦ hne (Sum.inr.inj h))).mpr hle
    simp [completeBipartiteGraph] at hadj
  have hLR : ∀ (i : Fin m) (j : Fin n), 1 ≤ f (.inl i) ⬝ᵥ f (.inr j) := fun i j ↦
    (hf.2 Sum.inl_ne_inr).mp (by simp [completeBipartiteGraph])
  obtain ⟨p, hp_nn, hp_sum, hp_sq⟩ := exists_prob_vec_sum_sq_lt_one hkm (fun i ↦ f (.inl i)) hL
  obtain ⟨a, ha_nn, ha_sum, ha_sq⟩ := exists_prob_vec_sum_sq_lt_one hkn (fun j ↦ f (.inr j)) hR
  let u : Fin k → ℝ := fun r ↦ ∑ i : Fin m, p i * f (.inl i) r
  let v : Fin k → ℝ := fun r ↦ ∑ j : Fin n, a j * f (.inr j) r
  have huv_ge : 1 ≤ ∑ r : Fin k, u r * v r := by
    have hexpand : ∑ r : Fin k, u r * v r =
        ∑ i : Fin m, ∑ j : Fin n, p i * a j * (f (.inl i) ⬝ᵥ f (.inr j)) := by
      calc
        ∑ r : Fin k, (∑ i : Fin m, p i * f (.inl i) r) * (∑ j : Fin n, a j * f (.inr j) r)
            = ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin n,
                (p i * a j) * (f (.inl i) r * f (.inr j) r) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Fin m, ∑ j : Fin n, ∑ r : Fin k,
              (p i * a j) * (f (.inl i) r * f (.inr j) r) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin n, p i * a j * (f (.inl i) ⬝ᵥ f (.inr j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.mul_sum, dotProduct]
    have hone : (∑ i : Fin m, ∑ j : Fin n, p i * a j) = 1 := by
      have hmul : (∑ i : Fin m, ∑ j : Fin n, p i * a j) = (∑ i, p i) * (∑ j, a j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hmul, hp_sum, ha_sum, one_mul]
    rw [hexpand, ← hone]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact le_mul_of_one_le_right (mul_nonneg (hp_nn i) (ha_nn j)) (hLR i j)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) u v
  have h1sq : 1 ≤ (∑ r : Fin k, u r * v r) ^ 2 := by nlinarith
  have hu_nn : 0 ≤ ∑ r : Fin k, u r ^ 2 := Finset.sum_nonneg fun r _ ↦ sq_nonneg (u r)
  have hv_nn : 0 ≤ ∑ r : Fin k, v r ^ 2 := Finset.sum_nonneg fun r _ ↦ sq_nonneg (v r)
  have hprod_lt : (∑ r : Fin k, u r ^ 2) * (∑ r : Fin k, v r ^ 2) < 1 := by
    have hu_lt : ∑ r : Fin k, u r ^ 2 < 1 := hp_sq
    have hv_lt : ∑ r : Fin k, v r ^ 2 < 1 := ha_sq
    calc
      (∑ r : Fin k, u r ^ 2) * (∑ r : Fin k, v r ^ 2)
          ≤ (∑ r : Fin k, u r ^ 2) * 1 := mul_le_mul_of_nonneg_left hv_lt.le hu_nn
      _ = ∑ r : Fin k, u r ^ 2 := mul_one _
      _ < 1 := hu_lt
  linarith

end CompleteBipartite

/-! ### Classical dimension bounded by threshold dimension and two-way incomparability -/

section ClassicalVsThresholdAndIncomparability

/-- **Reiterman–Rödl–Šiňajová (1989)** (`L309`): the classical Euclidean dot product dimension of
any finite simple graph is at most its threshold dimension. -/
theorem dotProductDim_le_thresholdDimension {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.dotProductDim ≤ G.thresholdDimension := by
  by_cases hk0 : G.thresholdDimension = 0
  · rw [hk0]
    exact Nat.le_of_eq (dotProductDim_eq_zero_iff.mpr (thresholdDimension_eq_zero_iff.mp hk0))
  have hk_pos : 0 < G.thresholdDimension := Nat.pos_of_ne_zero hk0
  let k := G.thresholdDimension
  obtain ⟨T, hT, hsup⟩ := G.hasThresholdDimensionLe_thresholdDimension
  choose w hw_eq using
    fun i : Fin k ↦ isThresholdGraph_iff_exists_weightedThresholdGraphLe_one.mp (hT i)
  let _ := Fintype.ofFinite V
  classical
  let bad : Finset (Fin k × V × V) :=
    Finset.univ.filter fun p ↦ p.2.1 ≠ p.2.2 ∧ ¬ (T p.1).Adj p.2.1 p.2.2
  let S : Finset ℝ := insert 1 (bad.image fun p ↦ 1 - (w p.1 p.2.1 + w p.1 p.2.2))
  let δ : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hy' with ⟨⟨i, u, v⟩, hp, rfl⟩
      obtain ⟨huv, hnadj⟩ := (Finset.mem_filter.mp hp).2
      rw [hw_eq i, weightedThresholdGraphLe_adj] at hnadj
      push Not at hnadj
      linarith [hnadj huv]
  have hδ_le : ∀ (i : Fin k) {u v : V}, u ≠ v → ¬ (T i).Adj u v →
      δ ≤ 1 - (w i u + w i v) := by
    intro i u v huv hnadj
    refine Finset.min'_le S _ (Finset.mem_insert_of_mem ?_)
    refine Finset.mem_image.mpr ⟨(i, u, v), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, huv, hnadj⟩, rfl⟩
  have hk1_gt : (1 : ℝ) < (k : ℝ) + 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    linarith
  have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos hk1_gt
  let α : ℝ := Real.log ((k : ℝ) + 1) / δ
  have hα_pos : 0 < α := div_pos hlog_pos hδ_pos
  let g : V → Fin k → ℝ := fun v i ↦ Real.exp (α * (w i v - 1 / 2))
  have hmul : ∀ u v i, g u i * g v i = Real.exp (α * (w i u + w i v - 1)) := fun u v i ↦ by
    dsimp [g]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [dotProductDim_le_iff]
  refine ⟨g, 1, zero_lt_one, fun u v huv ↦ ?_⟩
  constructor
  · intro hadj
    obtain ⟨i₀, hi₀⟩ := iSup_adj.mp (hsup.symm ▸ hadj)
    rw [hw_eq i₀, weightedThresholdGraphLe_adj] at hi₀
    have hexp : 1 ≤ g u i₀ * g v i₀ := by
      rw [hmul u v i₀, Real.one_le_exp_iff]
      exact mul_nonneg hα_pos.le (sub_nonneg.mpr hi₀.2)
    rw [dotProduct]
    exact hexp.trans (Finset.single_le_sum (f := fun i ↦ g u i * g v i)
      (fun i _ ↦ (hmul u v i ▸ Real.exp_pos _).le) (Finset.mem_univ i₀))
  · intro hdot
    by_contra hnadj
    have hterm : ∀ i : Fin k, g u i * g v i ≤ 1 / ((k : ℝ) + 1) := fun i ↦ by
      have hTi : ¬ (T i).Adj u v := fun h ↦ hnadj (hsup ▸ le_iSup T i h)
      have hgap := hδ_le i huv hTi
      have harg : α * (w i u + w i v - 1) ≤ -Real.log ((k : ℝ) + 1) := by
        have h1 : w i u + w i v - 1 ≤ -δ := by linarith
        have h2 : α * (w i u + w i v - 1) ≤ α * (-δ) := mul_le_mul_of_nonneg_left h1 hα_pos.le
        have hαδ : α * (-δ) = -Real.log ((k : ℝ) + 1) := by
          dsimp [α]
          field_simp [hδ_pos.ne']
        exact h2.trans_eq hαδ
      rw [hmul u v i]
      calc
        Real.exp (α * (w i u + w i v - 1)) ≤ Real.exp (-Real.log ((k : ℝ) + 1)) :=
          Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log ((k : ℝ) + 1)))⁻¹ := Real.exp_neg _
        _ = 1 / ((k : ℝ) + 1) := by
          rw [Real.exp_log (by positivity), one_div]
    have hsum_lt : g u ⬝ᵥ g v < 1 := by
      rw [dotProduct]
      calc
        ∑ i : Fin k, g u i * g v i ≤ ∑ _ : Fin k, (1 / ((k : ℝ) + 1)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (k : ℝ) / ((k : ℝ) + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        _ < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
    linarith

/-- Corollary (`L309`): the classical dot product dimension is at most the max-plus tropical dot
product dimension for every finite simple graph. -/
theorem dotProductDim_le_maxTropicalDotProductDim {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.dotProductDim ≤ G.maxTropicalDotProductDim := by
  rw [max_tropical_eq_threshold_dim]
  exact dotProductDim_le_thresholdDimension G

/-- Classical Euclidean dot product dimension of `twoK2Graph` (`2K₂`): `twoK2Graph.dotProductDim =
1` (`L226`, `L309`). -/
theorem dotProductDim_twoK2Graph : twoK2Graph.dotProductDim = 1 := by
  apply le_antisymm
  · rw [dotProductDim_le_iff]
    let f : Fin 2 ⊕ Fin 2 → Fin 1 → ℝ | .inl _ => fun _ ↦ 1 | .inr _ => fun _ ↦ -1
    refine ⟨f, 1, zero_lt_one, fun u v huv ↦ ?_⟩
    rcases u with u | u <;> rcases v with v | v
    · have hne : u ≠ v := fun h ↦ huv (congrArg Sum.inl h); simp [f, dotProduct, hne]
    · simp [f, dotProduct]
    · simp [f, dotProduct]
    · have hne : u ≠ v := fun h ↦ huv (congrArg Sum.inr h); simp [f, dotProduct, hne]
  · by_contra! hlt
    have hbot : twoK2Graph = ⊥ := dotProductDim_eq_zero_iff.mp (by omega)
    have hadj : twoK2Graph.Adj (.inl 0) (.inl 1) := twoK2Graph_adj_inl.mpr (by decide)
    rw [hbot] at hadj; simp at hadj

/-- Strict separation `ρ(2K₂) < ρ_T(2K₂)` (`1 < 2`, `L226`, `L309`). -/
theorem dotProductDim_twoK2_lt_minTropical :
    twoK2Graph.dotProductDim < twoK2Graph.minTropicalDotProductDim := by
  rw [dotProductDim_twoK2Graph, min_tropical_twoK2]
  omega

/-- Exact evaluation `ρ_T(K_{m,n}) = 2` whenever `m ≥ 2` and `n ≥ 2` (`L309`, via complete
multipartite equality). -/
theorem minTropicalDotProductDim_completeBipartiteGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).minTropicalDotProductDim = 2 := by
  let V : Fin 2 → Type := Fin.cases (Fin m) (fun _ ↦ Fin n)
  have hfin : ∀ i : Fin 2, Finite (V i) := fun i ↦ by
    rcases i with ⟨k, hk⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      [exact (inferInstance : Finite (Fin m)); exact (inferInstance : Finite (Fin n))]
  have hnt : ∀ i : Fin 2, Nontrivial (V i) := fun i ↦ by
    rcases i with ⟨k, hk⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Fin.nontrivial_iff_two_le.mpr hm
    · exact Fin.nontrivial_iff_two_le.mpr hn
  let e : completeBipartiteGraph (Fin m) (Fin n) ≃g completeMultipartiteGraph V :=
    { toFun := fun x ↦ match x with
        | .inl i => ⟨0, i⟩
        | .inr j => ⟨1, j⟩
      invFun := fun ⟨i, x⟩ ↦ Fin.cases (fun x ↦ .inl x) (fun _ x ↦ .inr x) i x
      left_inv := fun x ↦ by rcases x with i | j <;> rfl
      right_inv := fun ⟨i, x⟩ ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> simp [completeBipartiteGraph] }
  rw [e.minTropicalDotProductDim_eq]
  exact @complete_k_partite_min_tropical_eq_of_nontrivial 2 V hfin hnt

/-- Reverse strict separation `ρ_T(K_{m,n}) < ρ(K_{m,n})` for `m, n ≥ 3` (`L309`). -/
theorem minTropical_lt_dotProductDim_completeBipartite {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).minTropicalDotProductDim <
      (completeBipartiteGraph (Fin m) (Fin n)).dotProductDim := by
  rw [minTropicalDotProductDim_completeBipartiteGraph (by omega) (by omega),
    dotProductDim_completeBipartiteGraph]
  omega

/-- Two-way incomparability of classical dot product dimension `ρ` and min-plus tropical dot
product dimension `ρ_T` (`L309`). -/
theorem classical_and_minTropical_incomparable :
    (∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.dotProductDim < G.minTropicalDotProductDim) ∧
    (∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.minTropicalDotProductDim < G.dotProductDim) :=
  ⟨⟨Fin 2 ⊕ Fin 2, inferInstance, twoK2Graph, dotProductDim_twoK2_lt_minTropical⟩,
    ⟨Fin 3 ⊕ Fin 3, inferInstance, completeBipartiteGraph (Fin 3) (Fin 3),
      minTropical_lt_dotProductDim_completeBipartite le_rfl le_rfl⟩⟩

end ClassicalVsThresholdAndIncomparability

/-! ### `P₆`, separation `ρ_T ≠ ρ_{T̂}`, and disproof of `∀ G, ρ_T(G) ≤ ρ_{T̂}(G)` (`L384-388`) -/

section SeparationAndConjecture

private lemma indepNum_le_of_paired_adj {k : ℕ} (G : SimpleGraph (Fin (2 * k)))
    (hpair : ∀ i : Fin k, G.Adj ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩) :
    G.indepNum ≤ k := by
  refine csSup_le' fun n ⟨s, hs, hcard⟩ ↦ ?_
  rw [← hcard]
  let f : s → Fin k := fun v ↦ ⟨v.1.val / 2, by omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
    by_contra hne
    have hdiv : u.val / 2 = v.val / 2 := congrArg Fin.val heq
    have hadj_q := hpair ⟨u.val / 2, by omega⟩
    have huv_ne : u ≠ v := fun h ↦ hne (Subtype.ext h)
    have hcase : (u = ⟨2 * (u.val / 2), by omega⟩ ∧ v = ⟨2 * (u.val / 2) + 1, by omega⟩) ∨
        (v = ⟨2 * (u.val / 2), by omega⟩ ∧ u = ⟨2 * (u.val / 2) + 1, by omega⟩) := by
      rcases Nat.even_or_odd' u.val with ⟨a, hu_eq | hu_eq⟩ <;>
        rcases Nat.even_or_odd' v.val with ⟨b, hv_eq | hv_eq⟩
      · exact (huv_ne (Fin.ext (by omega))).elim
      · exact .inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      · exact .inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      · exact (huv_ne (Fin.ext (by omega))).elim
    rcases hcase with ⟨hu_eq, hv_eq⟩ | ⟨hv_eq, hu_eq⟩
    · rw [← hu_eq, ← hv_eq] at hadj_q
      exact hs hu hv huv_ne hadj_q
    · rw [← hu_eq, ← hv_eq] at hadj_q
      exact hs hv hu huv_ne.symm hadj_q
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

private lemma indepNum_eq_of_paired_adj {k : ℕ} (G : SimpleGraph (Fin (2 * k)))
    (hpair : ∀ i : Fin k, G.Adj ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩)
    (I : Finset (Fin (2 * k))) (hI : G.IsIndepSet (I : Set (Fin (2 * k)))) (hcard : I.card = k) :
    G.indepNum = k :=
  le_antisymm (indepNum_le_of_paired_adj G hpair) (le_of_eq_of_le hcard.symm hI.card_le_indepNum)

/-- The `6`-vertex path `pathGraph 6` has independence number `3`. -/
theorem indepNum_pathGraph_six : (pathGraph 6).indepNum = 3 :=
  indepNum_eq_of_paired_adj (k := 3) (pathGraph 6) (fun _ ↦ pathGraph_adj.mpr (.inl rfl))
    {0, 2, 4}
    (fun u hu v hv hne ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide)
    (by decide)

/-- The `6`-vertex path `pathGraph 6` has threshold dimension `3` (by Chvátal–Hammer, `L385`). -/
theorem thresholdDimension_pathGraph_six : (pathGraph 6).thresholdDimension = 3 := by
  have hcf : (pathGraph 6).CliqueFree 3 := cliqueFree_hasse_three (α := Fin 6)
  rw [hcf.thresholdDimension_eq_natCard_sub_indepNum, Nat.card_fin, indepNum_pathGraph_six]

/-- The `6`-vertex path `pathGraph 6` is not a threshold graph. -/
theorem not_isThresholdGraph_pathGraph_six : ¬ (pathGraph 6).IsThresholdGraph := fun h ↦ by
  have hle := thresholdDimension_le_one_iff.mpr h
  rw [thresholdDimension_pathGraph_six] at hle
  omega

/-- The `6`-vertex path `pathGraph 6` has max-plus tropical dot product dimension `3` (`L385`). -/
theorem maxTropicalDotProductDim_pathGraph_six : (pathGraph 6).maxTropicalDotProductDim = 3 := by
  rw [max_tropical_eq_threshold_dim, thresholdDimension_pathGraph_six]

/-- The `6`-vertex path `pathGraph 6` has min-plus tropical dot product dimension `2` (`L385`). -/
theorem minTropicalDotProductDim_pathGraph_six : (pathGraph 6).minTropicalDotProductDim = 2 :=
  cor_path_min_tropical_eq_two (by omega)

/-- The complement `(pathGraph 6)ᶜ` has min-plus tropical dot product dimension `3`. -/
theorem minTropicalDotProductDim_compl_pathGraph_six :
    (pathGraph 6)ᶜ.minTropicalDotProductDim = 3 := by
  rw [(fourfold_duality (pathGraph 6)ᶜ).2.1, compl_compl,
    maxTropicalDotProductDim_pathGraph_six]

/-- The complement `(pathGraph 6)ᶜ` has max-plus tropical dot product dimension `2`. -/
theorem maxTropicalDotProductDim_compl_pathGraph_six :
    (pathGraph 6)ᶜ.maxTropicalDotProductDim = 2 := by
  rw [← (fourfold_duality (pathGraph 6)).2.1, minTropicalDotProductDim_pathGraph_six]

/-- Strict separation on `pathGraph 6`: `minTropicalDotProductDim < maxTropicalDotProductDim`. -/
theorem minTropicalDotProductDim_pathGraph_six_lt_maxTropicalDotProductDim :
    (pathGraph 6).minTropicalDotProductDim < (pathGraph 6).maxTropicalDotProductDim := by
  rw [minTropicalDotProductDim_pathGraph_six, maxTropicalDotProductDim_pathGraph_six]
  omega

/-- Reverse separation on `(pathGraph 6)ᶜ`: `maxTropicalDotProductDim < minTropicalDotProductDim`.
-/
theorem maxTropicalDotProductDim_compl_pathGraph_six_lt_minTropicalDotProductDim :
    (pathGraph 6)ᶜ.maxTropicalDotProductDim < (pathGraph 6)ᶜ.minTropicalDotProductDim := by
  rw [maxTropicalDotProductDim_compl_pathGraph_six, minTropicalDotProductDim_compl_pathGraph_six]
  omega

/-- **Separation (`L384`)**: there exist finite simple graphs with `ρ_T(G) ≠ ρ_{T̂}(G)` (witnessed
by `P₆`, where `ρ_T(P₆) = 2` and `ρ_{T̂}(P₆) = 3`). -/
theorem thm_exists_min_ne_max :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.minTropicalDotProductDim ≠ G.maxTropicalDotProductDim := by
  refine ⟨Fin 6, inferInstance, pathGraph 6, ?_⟩
  rw [minTropicalDotProductDim_pathGraph_six, maxTropicalDotProductDim_pathGraph_six]
  omega

/-- **Disproof of Conjecture (`L388`, Open Question 1 at `L464`)**: the conjecture
`∀ G, ρ_T(G) ≤ ρ_{T̂}(G)` is false, disproved by `(pathGraph 6)ᶜ`, which satisfies
`ρ_T(P₆ᶜ) = 3 > 2 = ρ_{T̂}(P₆ᶜ)`. -/
theorem disproof_min_le_max_conjecture :
    ¬ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.minTropicalDotProductDim ≤ G.maxTropicalDotProductDim := by
  intro hconj
  have hle := hconj (Fin 6) (pathGraph 6)ᶜ
  rw [minTropicalDotProductDim_compl_pathGraph_six,
    maxTropicalDotProductDim_compl_pathGraph_six] at hle
  omega

end SeparationAndConjecture

end Papers.arxiv_2402_14953
