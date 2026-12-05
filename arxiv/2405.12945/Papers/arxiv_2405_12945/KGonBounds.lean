module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishikesh Gajjala, Jayanth Ravi, "Improved
   upper bounds for the Heilbronn's Problem for $k$-gons", arXiv:2405.12945 (v1),
   https://arxiv.org/abs/2405.12945. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Heilbronn.Defs
public import PaperLib.Geometry.Convex.Heilbronn.Equipartition
public import PaperLib.Geometry.Convex.Heilbronn.Extremal
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.Nat.Log
import Papers.arxiv_2405_12945.GridConstructions

/-!
# Upper Bounds for Heilbronn's Problem for Convex $k$-Gons

Pigeonhole subdivision reductions, iterated $s$-fold dyadic halving, exact dyadic upper bounds,
quantitative $O(n^{-3/2})$ estimates, unconditional $o(1 / n)$ asymptotic upper bounds, exact
$\alpha = 2$ extremal values, and conditional grid-optimality consequences for Heilbronn's
$k$-gon problem on $[0, 1]^2$, unit-area axis-aligned rectangles, and arbitrary unit-area planar
convex sets, formalized under standard Lean axioms:

1. **Pigeonhole subdivision for general $k$-gons**:
   `heilbronnRect_le_inv_floor_mul_of_le` and `heilbronnConvex_le_inv_floor_mul_of_le` establish
   $\Delta'_k(n) \le \lfloor (n - 1) / (n' - 1) \rfloor^{-1} \Delta'_k(n')$ and
   $\Delta''_k(n) \le \lfloor (n - 1) / (n' - 1) \rfloor^{-1} \Delta''_k(n')$ for
   $3 \le k \le n' \le n$.
2. **Iterated dyadic halving and exact dyadic upper bounds**:
   `dyadic_kgon_count_eq`, `exists_polytope_dyadic_halving_kgon`, and
   `exists_convex_dyadic_halving_kgon` prove that $s$-fold area-bisecting cuts through sample
   points yield a subpolytope (or bounded convex subset) of area $2^{-i}$ containing at least
   $2^{s - i} k - 2^{s + 1 - i} + 2 = 2^{s - i}(k - 2) + 2$ points for every $0 \le i \le s$,
   establishing $\Delta_k(n) \le \Delta'_k(n) \le \Delta''_k(n) \le 2^{-s} = (k - 2) / (n - 2)$
   along $n = 2^s k - 2^{s + 1} + 2$ (`heilbronnConvex_kgon_dyadic_le`,
   `heilbronnRect_kgon_dyadic_le`, `heilbronnSquare_kgon_dyadic_le`,
   `heilbronnSquare_le_heilbronnRect_kgon_dyadic_le`).
3. **Quantitative $O(n^{-3/2})$ and little-$o(1 / n)$ upper bounds**:
   combining dyadic bracketing (`exists_dyadic_kgon_bracket`) at $s = \lceil i / 2 \rceil$ with
   pigeonhole subdivision yields
   $\Delta''_k(n) \le \frac{k - 2}{n} + \frac{6(k - 2)^{3/2}}{n^{3/2}}$ for all $k \ge 3$ and
   $n \ge 25(k - 2)$ (`heilbronnConvex_kgon_le_sub_two_div_add_rpow`,
   `heilbronnRect_kgon_le_sub_two_div_add_rpow`, `heilbronnSquare_kgon_le_sub_two_div_add_rpow`),
   implying $\Delta_k(n), \Delta'_k(n), \Delta''_k(n) \le \frac{k - 2}{n} + o(1 / n)$
   (`exists_isLittleO_heilbronnSquare_kgon`, `exists_isLittleO_heilbronnRect_kgon`,
   `exists_isLittleO_heilbronnConvex_kgon`) and $\limsup$ bounds
   (`limsup_mul_heilbronnSquare_kgon_le`, `limsup_mul_heilbronnRect_kgon_le`,
   `limsup_mul_heilbronnConvex_kgon_le`).
4. **Exact $\alpha = 2$ extremal values and conditional grid-optimality bounds**:
   `heilbronnSquare_two_mul_sub_one_eq_one_half`, `heilbronnRect_two_mul_sub_one_eq_one_half`,
   and `heilbronnConvex_two_mul_sub_one_eq_one_half` prove
   $\Delta_k(2(k - 1)) = \Delta'_k(2(k - 1)) = \Delta''_k(2(k - 1)) = 1 / 2$ unconditionally for
   all $k \ge 3$, alongside `heilbronnNinePointConjecture_of_gridOptimalityConjecture`,
   `heilbronnRect_le_half_k_div_of_gridOptimalityConjecture`, and
   `heilbronnSquare_le_half_k_div_of_gridOptimalityConjecture`.

## Main declarations

* `Papers.arxiv_2405_12945.heilbronnRect_le_inv_floor_mul_of_le`,
  `Papers.arxiv_2405_12945.heilbronnConvex_le_inv_floor_mul_of_le`.
* `Papers.arxiv_2405_12945.dyadic_kgon_count_eq`,
  `Papers.arxiv_2405_12945.exists_polytope_dyadic_halving_kgon`,
  `Papers.arxiv_2405_12945.exists_convex_dyadic_halving_kgon`,
  `Papers.arxiv_2405_12945.heilbronnConvex_kgon_dyadic_le`,
  `Papers.arxiv_2405_12945.heilbronnRect_kgon_dyadic_le`,
  `Papers.arxiv_2405_12945.heilbronnSquare_kgon_dyadic_le`,
  `Papers.arxiv_2405_12945.heilbronnSquare_le_heilbronnRect_kgon_dyadic_le`.
* `Papers.arxiv_2405_12945.exists_dyadic_kgon_bracket`,
  `Papers.arxiv_2405_12945.heilbronnConvex_kgon_le_sub_two_div_add_rpow`,
  `Papers.arxiv_2405_12945.heilbronnRect_kgon_le_sub_two_div_add_rpow`,
  `Papers.arxiv_2405_12945.heilbronnSquare_kgon_le_sub_two_div_add_rpow`,
  `Papers.arxiv_2405_12945.exists_isLittleO_heilbronnConvex_kgon`,
  `Papers.arxiv_2405_12945.exists_isLittleO_heilbronnRect_kgon`,
  `Papers.arxiv_2405_12945.exists_isLittleO_heilbronnSquare_kgon`,
  `Papers.arxiv_2405_12945.limsup_mul_heilbronnConvex_kgon_le`,
  `Papers.arxiv_2405_12945.limsup_mul_heilbronnRect_kgon_le`,
  `Papers.arxiv_2405_12945.limsup_mul_heilbronnSquare_kgon_le`.
* `Papers.arxiv_2405_12945.heilbronnConvex_two_mul_sub_one_eq_one_half`,
  `Papers.arxiv_2405_12945.heilbronnRect_two_mul_sub_one_eq_one_half`,
  `Papers.arxiv_2405_12945.heilbronnSquare_two_mul_sub_one_eq_one_half`,
  `Papers.arxiv_2405_12945.heilbronnNinePointConjecture_of_gridOptimalityConjecture`,
  `Papers.arxiv_2405_12945.heilbronnRect_le_half_k_div_of_gridOptimalityConjecture`,
  `Papers.arxiv_2405_12945.heilbronnSquare_le_half_k_div_of_gridOptimalityConjecture`,
  `Papers.arxiv_2405_12945.nonvacuity_kgon_dyadic_and_asymptotic`.

## Source correspondence

* `text.tex` (`\label{thm2}`, Corollary on lines 231--242,
  `\label{gen_conjecture}` and lines 244--250, arXiv:2405.12945v1).

## Formalization Notes

* In the proof of the $(k - 2) / n + o(1 / n)$ corollary (`text.tex:236`), the step
  $\frac{k - 2}{n' - 2} < \frac{k - 2}{n' - 1}$ reverses the inequality for $k \ge 3$ and
  $n' > 2$; multiplying $\frac{k - 2}{n' - 2} = 2^{-s}$ directly by the integer-division
  reciprocal bound $\lfloor (n - 1) / (n' - 1) \rfloor^{-1} \le (n' - 1) / (n - n' + 1)$ preserves
  the exact $(k - 2) / n + O(n^{-3/2})$ bound; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_12945

open Filter MeasureTheory Metric Set

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Pigeonhole Subdivision Inequalities for General $k$-Gons -/

section PigeonholeSubdivision

/-- Pigeonhole subdivision upper bound on unit-area rectangles: for all integers
$3 \le k \le n' \le n$,
$$\Delta'_k(n) \le \left\lfloor \frac{n - 1}{n' - 1} \right\rfloor^{-1} \Delta'_k(n').$$ -/
theorem heilbronnRect_le_inv_floor_mul_of_le {k n' n : ℕ} (hk : 3 ≤ k) (hkn' : k ≤ n')
    (hn'n : n' ≤ n) :
    EuclideanGeometry.heilbronnRect k n ≤
      (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ)⁻¹ *
        EuclideanGeometry.heilbronnRect k n' :=
  EuclideanGeometry.heilbronnRect_le_inv_floor_mul hk hkn' hn'n

/-- Pigeonhole subdivision upper bound across unit-area planar convex sets: for all integers
$3 \le k \le n' \le n$,
$$\Delta''_k(n) \le \left\lfloor \frac{n - 1}{n' - 1} \right\rfloor^{-1} \Delta''_k(n').$$ -/
theorem heilbronnConvex_le_inv_floor_mul_of_le {k n' n : ℕ} (hk : 3 ≤ k) (hkn' : k ≤ n')
    (hn'n : n' ≤ n) :
    EuclideanGeometry.heilbronnConvex k n ≤
      (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ)⁻¹ *
        EuclideanGeometry.heilbronnConvex k n' :=
  EuclideanGeometry.heilbronnConvex_le_inv_floor_mul hk hkn' hn'n

end PigeonholeSubdivision

/-! ### Iterated Dyadic Halving and Exact Dyadic Upper Bounds -/

section DyadicHalvingAndExactBounds

private lemma exists_half_card_add_two {C C₁ C₂ : Set E2} {P : Finset E2}
    (hPC : (P : Set E2) ⊆ C) (hunion : C ⊆ C₁ ∪ C₂) (hinter : ∃ p ∈ P, p ∈ C₁ ∧ p ∈ C₂)
    {m : ℕ} (hm : 2 * m + 2 ≤ P.card) :
    (∃ P₁ ⊆ P, (P₁ : Set E2) ⊆ C₁ ∧ m + 2 ≤ P₁.card) ∨
      (∃ P₂ ⊆ P, (P₂ : Set E2) ⊆ C₂ ∧ m + 2 ≤ P₂.card) := by
  classical
  obtain ⟨p, hpP, hp₁, hp₂⟩ := hinter
  let P₀ : Finset E2 := P.erase p
  have hP₀_card : P₀.card = P.card - 1 := Finset.card_erase_of_mem hpP
  let P₁ : Finset E2 := P₀.filter (· ∈ C₁)
  let P₂ : Finset E2 := P₀.filter (· ∈ C₂)
  have hP₀_sub : P₀ ⊆ P₁ ∪ P₂ := by
    intro q hq
    have hqC : q ∈ C := hPC (Finset.mem_coe.mpr (Finset.erase_subset p P hq))
    rcases hunion hqC with hq₁ | hq₂
    · exact Finset.mem_union_left P₂ (Finset.mem_filter.mpr ⟨hq, hq₁⟩)
    · exact Finset.mem_union_right P₁ (Finset.mem_filter.mpr ⟨hq, hq₂⟩)
  have hsum : 2 * m + 1 ≤ P₁.card + P₂.card := by
    have hle : P₀.card ≤ (P₁ ∪ P₂).card := Finset.card_le_card hP₀_sub
    have hun : (P₁ ∪ P₂).card ≤ P₁.card + P₂.card := Finset.card_union_le P₁ P₂
    omega
  have hp_not_P₀ : p ∉ P₀ := Finset.notMem_erase p P
  rcases le_or_gt (m + 1) P₁.card with h1 | h1
  · left
    have hp_not_P₁ : p ∉ P₁ := fun h ↦ hp_not_P₀ (Finset.filter_subset _ P₀ h)
    refine ⟨insert p P₁, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq₁
      · exact hpP
      · exact Finset.erase_subset p P (Finset.filter_subset _ P₀ hq₁)
    · intro q hq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hq₁
      · exact hp₁
      · exact (Finset.mem_filter.mp hq₁).2
    · have hcard_ins : (insert p P₁).card = P₁.card + 1 := Finset.card_insert_of_notMem hp_not_P₁
      omega
  · right
    have hp_not_P₂ : p ∉ P₂ := fun h ↦ hp_not_P₀ (Finset.filter_subset _ P₀ h)
    refine ⟨insert p P₂, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq₂
      · exact hpP
      · exact Finset.erase_subset p P (Finset.filter_subset _ P₀ hq₂)
    · intro q hq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hq₂
      · exact hp₂
      · exact (Finset.mem_filter.mp hq₂).2
    · have hcard_ins : (insert p P₂).card = P₂.card + 1 := Finset.card_insert_of_notMem hp_not_P₂
      omega

private lemma exists_convex_halving_of_card_le
    {C : Set E2} (hC_bdd : Bornology.IsBounded C) (hC_conv : Convex ℝ C)
    {P : Finset E2} (hPC : (P : Set E2) ⊆ C) {m : ℕ} (hm : 2 * m + 2 ≤ P.card) :
    ∃ C' : Set E2, ∃ P' ⊆ P,
      Convex ℝ C' ∧ Bornology.IsBounded C' ∧ C' ⊆ C ∧
        volume.real C' = volume.real C / 2 ∧ (P' : Set E2) ⊆ C' ∧ m + 2 ≤ P'.card := by
  obtain ⟨p, hpP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have hpC : p ∈ C := hPC (Finset.mem_coe.mpr hpP)
  obtain ⟨θ, -, hvol₁, hvol₂⟩ :=
    EuclideanGeometry.exists_orientedHalfPlane_bisect_volumeReal hC_bdd
      (hC_conv.nullMeasurableSet volume) p
  let C₁ : Set E2 := C ∩ EuclideanGeometry.orientedHalfPlanePos p θ
  let C₂ : Set E2 := C ∩ EuclideanGeometry.orientedHalfPlaneNeg p θ
  have hsub₁ : C₁ ⊆ C := Set.inter_subset_left
  have hsub₂ : C₂ ⊆ C := Set.inter_subset_left
  have hunion : C ⊆ C₁ ∪ C₂ := by
    dsimp [C₁, C₂]
    rw [← Set.inter_union_distrib_left, EuclideanGeometry.orientedHalfPlanePos_union_neg,
      Set.inter_univ]
  have hp₁ : p ∈ C₁ := ⟨hpC, EuclideanGeometry.self_mem_orientedHalfPlanePos p θ⟩
  have hp₂ : p ∈ C₂ := ⟨hpC, EuclideanGeometry.self_mem_orientedHalfPlaneNeg p θ⟩
  rcases exists_half_card_add_two hPC hunion ⟨p, hpP, hp₁, hp₂⟩ hm with
    ⟨P₁, hP₁P, hP₁C₁, hc₁⟩ | ⟨P₂, hP₂P, hP₂C₂, hc₂⟩
  · exact ⟨C₁, P₁, hP₁P, hC_conv.inter (EuclideanGeometry.convex_orientedHalfPlanePos p θ),
      hC_bdd.subset hsub₁, hsub₁, hvol₁, hP₁C₁, hc₁⟩
  · exact ⟨C₂, P₂, hP₂P, hC_conv.inter (EuclideanGeometry.convex_orientedHalfPlaneNeg p θ),
      hC_bdd.subset hsub₂, hsub₂, hvol₂, hP₂C₂, hc₂⟩

private lemma exists_polytope_halving_of_card_le
    {C : Set E2} (hC : Convex.IsPolytope C) {P : Finset E2} (hPC : (P : Set E2) ⊆ C) {m : ℕ}
    (hm : 2 * m + 2 ≤ P.card) :
    ∃ C' : Set E2, ∃ P' ⊆ P,
      Convex.IsPolytope C' ∧ C' ⊆ C ∧
        volume.real C' = volume.real C / 2 ∧ (P' : Set E2) ⊆ C' ∧ m + 2 ≤ P'.card := by
  obtain ⟨p, hpP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have hpC : p ∈ C := hPC (Finset.mem_coe.mpr hpP)
  obtain ⟨C₁, C₂, hC₁, hC₂, hsub₁, hsub₂, hp₁, hp₂, hunion, hvol₁, hvol₂⟩ :=
    EuclideanGeometry.exists_planarPolytope_halfPlane_bisect hC hpC
  rcases exists_half_card_add_two hPC hunion.subset ⟨p, hpP, hp₁, hp₂⟩ hm with
    ⟨P₁, hP₁P, hP₁C₁, hc₁⟩ | ⟨P₂, hP₂P, hP₂C₂, hc₂⟩
  · exact ⟨C₁, P₁, hP₁P, hC₁, hsub₁, hvol₁, hP₁C₁, hc₁⟩
  · exact ⟨C₂, P₂, hP₂P, hC₂, hsub₂, hvol₂, hP₂C₂, hc₂⟩

private lemma exists_convex_dyadic_halving_aux
    {C : Set E2} (hC_bdd : Bornology.IsBounded C) (hC_conv : Convex ℝ C)
    {P : Finset E2} (hPC : (P : Set E2) ⊆ C) {s β : ℕ} (hcard : 2 ^ s * β + 2 ≤ P.card) :
    ∀ i : ℕ, i ≤ s →
      ∃ C_i : Set E2, ∃ P_i ⊆ P,
        Convex ℝ C_i ∧ Bornology.IsBounded C_i ∧ C_i ⊆ C ∧
          volume.real C_i = volume.real C / (2 : ℝ) ^ i ∧
          (P_i : Set E2) ⊆ C_i ∧ 2 ^ (s - i) * β + 2 ≤ P_i.card := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨C, P, Subset.rfl, hC_conv, hC_bdd, Subset.rfl, by simp, hPC, by simpa using hcard⟩
  | succ i ih =>
    intro his
    obtain ⟨C_i, P_i, hPiP, hCi_conv, hCi_bdd, hCi_sub, hCi_vol, hPiCi, hCi_card⟩ :=
      ih (Nat.le_of_succ_le his)
    have hpow : 2 ^ (s - i) * β + 2 = 2 * (2 ^ (s - (i + 1)) * β) + 2 := by
      have hsi : s - i = (s - (i + 1)) + 1 := by omega
      rw [hsi, pow_succ']
      ring
    obtain ⟨C', P', hP'Pi, hC'_conv, hC'_bdd, hC'_sub, hC'_vol, hP'C', hC'_card⟩ :=
      exists_convex_halving_of_card_le hCi_bdd hCi_conv hPiCi (hpow ▸ hCi_card)
    refine ⟨C', P', hP'Pi.trans hPiP, hC'_conv, hC'_bdd, hC'_sub.trans hCi_sub, ?_, hP'C',
      hC'_card⟩
    rw [hC'_vol, hCi_vol, pow_succ, div_div]

private lemma exists_polytope_dyadic_halving_aux
    {C : Set E2} (hC : Convex.IsPolytope C)
    {P : Finset E2} (hPC : (P : Set E2) ⊆ C) {s β : ℕ} (hcard : 2 ^ s * β + 2 ≤ P.card) :
    ∀ i : ℕ, i ≤ s →
      ∃ C_i : Set E2, ∃ P_i ⊆ P,
        Convex.IsPolytope C_i ∧ C_i ⊆ C ∧
          volume.real C_i = volume.real C / (2 : ℝ) ^ i ∧
          (P_i : Set E2) ⊆ C_i ∧ 2 ^ (s - i) * β + 2 ≤ P_i.card := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨C, P, Subset.rfl, hC, Subset.rfl, by simp, hPC, by simpa using hcard⟩
  | succ i ih =>
    intro his
    obtain ⟨C_i, P_i, hPiP, hCi, hCi_sub, hCi_vol, hPiCi, hCi_card⟩ :=
      ih (Nat.le_of_succ_le his)
    have hpow : 2 ^ (s - i) * β + 2 = 2 * (2 ^ (s - (i + 1)) * β) + 2 := by
      have hsi : s - i = (s - (i + 1)) + 1 := by omega
      rw [hsi, pow_succ']
      ring
    obtain ⟨C', P', hP'Pi, hC', hC'_sub, hC'_vol, hP'C', hC'_card⟩ :=
      exists_polytope_halving_of_card_le hCi hPiCi (hpow ▸ hCi_card)
    refine ⟨C', P', hP'Pi.trans hPiP, hC', hC'_sub.trans hCi_sub, ?_, hP'C', hC'_card⟩
    rw [hC'_vol, hCi_vol, pow_succ, div_div]

/-- Exact natural-number identity $2^{s - i} k - 2^{s + 1 - i} + 2 = 2^{s - i}(k - 2) + 2$ for
all $k \in \mathbb{N}$ and $i \le s$. -/
theorem dyadic_kgon_count_eq (k : ℕ) {s i : ℕ} (hi : i ≤ s) :
    2 ^ (s - i) * k - 2 ^ (s + 1 - i) + 2 = 2 ^ (s - i) * (k - 2) + 2 := by
  have hexp : s + 1 - i = (s - i) + 1 := by omega
  rw [hexp, pow_succ, Nat.mul_sub]

/-- Iterated dyadic halving on unit-area planar convex polygons: any planar convex polytope
$C \subseteq \mathbb{R}^2$ of unit Lebesgue area containing a finite point set $Q \subseteq C$ of
cardinality at least $2^s k - 2^{s + 1} + 2$ admits, for every $i \le s$, a planar convex
subpolytope $C_i \subseteq C$ of area $2^{-i}$ (and hence at most $2^{-i}$) and a subset
$Q_i \subseteq Q$ in $C_i$ of cardinality at least $2^{s - i} k - 2^{s + 1 - i} + 2$. -/
theorem exists_polytope_dyadic_halving_kgon
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex.IsPolytope C)
    (hC_vol : MeasureTheory.volume.real C = 1)
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQC : (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C) {k s : ℕ}
    (hcard : 2 ^ s * k - 2 ^ (s + 1) + 2 ≤ Q.card) :
    ∀ i : ℕ, i ≤ s →
      ∃ C_i : Set (EuclideanSpace ℝ (Fin 2)), ∃ Q_i ⊆ Q,
        Convex.IsPolytope C_i ∧ C_i ⊆ C ∧
          MeasureTheory.volume.real C_i = 1 / (2 : ℝ) ^ i ∧
          MeasureTheory.volume.real C_i ≤ 1 / (2 : ℝ) ^ i ∧
          (Q_i : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C_i ∧
          2 ^ (s - i) * k - 2 ^ (s + 1 - i) + 2 ≤ Q_i.card := by
  have h0 : 2 ^ s * k - 2 ^ (s + 1) + 2 = 2 ^ s * (k - 2) + 2 := by
    simpa using dyadic_kgon_count_eq k (s := s) (i := 0) (Nat.zero_le s)
  have hcard0 : 2 ^ s * (k - 2) + 2 ≤ Q.card := h0 ▸ hcard
  intro i hi
  obtain ⟨C_i, Q_i, hQiQ, hCi, hCi_sub, hCi_vol, hQiCi, hCi_card⟩ :=
    exists_polytope_dyadic_halving_aux hC hQC hcard0 i hi
  rw [hC_vol] at hCi_vol
  rw [← dyadic_kgon_count_eq k hi] at hCi_card
  exact ⟨C_i, Q_i, hQiQ, hCi, hCi_sub, hCi_vol, hCi_vol.le, hQiCi, hCi_card⟩

/-- Iterated dyadic halving on unit-area planar convex sets: any planar convex set
$C \subseteq \mathbb{R}^2$ of unit Lebesgue area containing a finite point set $Q \subseteq C$ of
cardinality at least $2^s k - 2^{s + 1} + 2$ admits, for every $i \le s$, a bounded convex subset
$C_i \subseteq C$ of area $2^{-i}$ (and hence at most $2^{-i}$) and a subset $Q_i \subseteq Q$ in
$C_i$ of cardinality at least $2^{s - i} k - 2^{s + 1 - i} + 2$. -/
theorem exists_convex_dyadic_halving_kgon
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (hC_vol : MeasureTheory.volume.real C = 1)
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQC : (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C) {k s : ℕ}
    (hcard : 2 ^ s * k - 2 ^ (s + 1) + 2 ≤ Q.card) :
    ∀ i : ℕ, i ≤ s →
      ∃ C_i : Set (EuclideanSpace ℝ (Fin 2)), ∃ Q_i ⊆ Q,
        Convex ℝ C_i ∧ Bornology.IsBounded C_i ∧ C_i ⊆ C ∧
          MeasureTheory.volume.real C_i = 1 / (2 : ℝ) ^ i ∧
          MeasureTheory.volume.real C_i ≤ 1 / (2 : ℝ) ^ i ∧
          (Q_i : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C_i ∧
          2 ^ (s - i) * k - 2 ^ (s + 1 - i) + 2 ≤ Q_i.card := by
  have hC_bdd : Bornology.IsBounded C := hC.isBounded_of_volumeReal_pos (by linarith)
  have h0 : 2 ^ s * k - 2 ^ (s + 1) + 2 = 2 ^ s * (k - 2) + 2 := by
    simpa using dyadic_kgon_count_eq k (s := s) (i := 0) (Nat.zero_le s)
  have hcard0 : 2 ^ s * (k - 2) + 2 ≤ Q.card := h0 ▸ hcard
  intro i hi
  obtain ⟨C_i, Q_i, hQiQ, hCi_conv, hCi_bdd, hCi_sub, hCi_vol, hQiCi, hCi_card⟩ :=
    exists_convex_dyadic_halving_aux hC_bdd hC hQC hcard0 i hi
  rw [hC_vol] at hCi_vol
  rw [← dyadic_kgon_count_eq k hi] at hCi_card
  exact ⟨C_i, Q_i, hQiQ, hCi_conv, hCi_bdd, hCi_sub, hCi_vol, hCi_vol.le, hQiCi, hCi_card⟩

/-- Exact dyadic upper bound across unit-area planar convex sets: for all $k \ge 3$ and
$s \in \mathbb{N}$, $\Delta''_k(2^s k - 2^{s + 1} + 2) \le 2^{-s}$. -/
theorem heilbronnConvex_kgon_dyadic_le {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    EuclideanGeometry.heilbronnConvex k (2 ^ s * k - 2 ^ (s + 1) + 2) ≤ 1 / (2 : ℝ) ^ s := by
  let n : ℕ := 2 ^ s * k - 2 ^ (s + 1) + 2
  rw [EuclideanGeometry.heilbronnConvex_def]
  refine csSup_le (EuclideanGeometry.nonempty_heilbronnConvex k n) ?_
  rintro _ ⟨C, hC_conv, hC_vol, rfl⟩
  rw [EuclideanGeometry.heilbronnArea_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨Q, hQ_card, hQC, rfl⟩
  obtain ⟨C_s, Q', hQ'Q, hCs_conv, hCs_bdd, _, hCs_vol, _, hQ'Cs, hCs_card⟩ :=
    exists_convex_dyadic_halving_kgon hC_conv hC_vol hQC hQ_card.symm.le s le_rfl
  have hkQ' : k ≤ Q'.card := by
    have hcnt := dyadic_kgon_count_eq k (s := s) (i := s) le_rfl
    rw [hcnt, Nat.sub_self, pow_zero, one_mul] at hCs_card
    omega
  obtain ⟨R, hR⟩ := hCs_bdd.subset_closedBall 0
  have hCs_fin : volume C_s ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hR) (isCompact_closedBall (0 : E2) R).measure_lt_top).ne
  calc
    EuclideanGeometry.minHullArea k Q ≤ EuclideanGeometry.minHullArea k Q' :=
      EuclideanGeometry.minHullArea_mono (by omega : 0 < k) hkQ' hQ'Q
    _ ≤ volume.real C_s :=
      EuclideanGeometry.minHullArea_le_volumeReal_of_subset_convex hCs_conv hCs_fin hQ'Cs
    _ = 1 / (2 : ℝ) ^ s := hCs_vol

/-- Exact dyadic upper bound across unit-area rectangles: for all $k \ge 3$ and
$s \in \mathbb{N}$, $\Delta'_k(2^s k - 2^{s + 1} + 2) \le 2^{-s}$. -/
theorem heilbronnRect_kgon_dyadic_le {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    EuclideanGeometry.heilbronnRect k (2 ^ s * k - 2 ^ (s + 1) + 2) ≤ 1 / (2 : ℝ) ^ s :=
  (EuclideanGeometry.heilbronnRect_le_heilbronnConvex k _).trans
    (heilbronnConvex_kgon_dyadic_le hk s)

/-- Exact dyadic upper bound on the unit square: for all $k \ge 3$ and $s \in \mathbb{N}$,
$\Delta_k(2^s k - 2^{s + 1} + 2) \le 2^{-s}$. -/
theorem heilbronnSquare_kgon_dyadic_le {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    EuclideanGeometry.heilbronnSquare k (2 ^ s * k - 2 ^ (s + 1) + 2) ≤ 1 / (2 : ℝ) ^ s :=
  (EuclideanGeometry.heilbronnSquare_le_heilbronnRect k _).trans
    (heilbronnRect_kgon_dyadic_le hk s)

/-- Exact dyadic hierarchy and rational identity: for $k \ge 3$ and
$n = 2^s k - 2^{s + 1} + 2$,
$$\Delta_k(n) \le \Delta'_k(n) \le \frac{1}{2^s} = \frac{k - 2}{n - 2}.$$ -/
theorem heilbronnSquare_le_heilbronnRect_kgon_dyadic_le {k s n : ℕ} (hk : 3 ≤ k)
    (hn : n = 2 ^ s * k - 2 ^ (s + 1) + 2) :
    EuclideanGeometry.heilbronnSquare k n ≤ EuclideanGeometry.heilbronnRect k n ∧
      EuclideanGeometry.heilbronnRect k n ≤ 1 / (2 : ℝ) ^ s ∧
      (1 : ℝ) / (2 : ℝ) ^ s = ((k : ℝ) - 2) / ((n : ℝ) - 2) := by
  subst hn
  refine ⟨EuclideanGeometry.heilbronnSquare_le_heilbronnRect k _,
    heilbronnRect_kgon_dyadic_le hk s, ?_⟩
  have hcnt : 2 ^ s * k - 2 ^ (s + 1) + 2 = 2 ^ s * (k - 2) + 2 := by
    simpa using dyadic_kgon_count_eq k (s := s) (i := 0) (Nat.zero_le s)
  rw [hcnt]
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hk_ne : (k : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 2))
  have h2_ne : (2 : ℝ) ^ s ≠ 0 := by positivity
  push_cast
  rw [hk2]
  field_simp
  ring

end DyadicHalvingAndExactBounds

/-! ### Quantitative $O(n^{-3/2})$ Estimates and Asymptotic $o(1 / n)$ Upper Bounds -/

section QuantitativeAndAsymptoticBounds

/-- Dyadic bracketing for $k$-gon point counts: for all integers $3 \le k \le n$, there exists
$i \ge 1$ such that $2^{i - 1} k - 2^i + 2 \le n < 2^i k - 2^{i + 1} + 2$. -/
theorem exists_dyadic_kgon_bracket {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    ∃ i : ℕ, 1 ≤ i ∧
      2 ^ (i - 1) * k - 2 ^ i + 2 ≤ n ∧ n < 2 ^ i * k - 2 ^ (i + 1) + 2 := by
  let c : ℕ := k - 2
  have hc_pos : 1 ≤ c := by omega
  let q : ℕ := (n - 2) / c
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hc_pos).mpr (by omega)
  let i : ℕ := Nat.log 2 q + 1
  have hi_pos : 1 ≤ i := by omega
  refine ⟨i, hi_pos, ?_, ?_⟩
  · have hlo_eq : 2 ^ (i - 1) * k - 2 ^ i + 2 = 2 ^ (i - 1) * c + 2 := by
      have h0 := dyadic_kgon_count_eq k (s := i - 1) (i := 0) (Nat.zero_le _)
      simpa [Nat.sub_add_cancel hi_pos, c] using h0
    have hpow_le : 2 ^ (i - 1) ≤ q := by
      simpa [i] using Nat.pow_log_le_self 2 (by omega : q ≠ 0)
    have hmul_le : 2 ^ (i - 1) * c ≤ n - 2 :=
      (Nat.mul_le_mul_right c hpow_le).trans (Nat.div_mul_le_self (n - 2) c)
    omega
  · have hhi_eq : 2 ^ i * k - 2 ^ (i + 1) + 2 = 2 ^ i * c + 2 := by
      simpa [c] using dyadic_kgon_count_eq k (s := i) (i := 0) (Nat.zero_le _)
    have hlt_pow : q < 2 ^ i := by
      simpa [i] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) q
    have hlt1 : n - 2 < q * c + c := Nat.lt_div_mul_add hc_pos
    have hle2 : (q + 1) * c ≤ 2 ^ i * c := Nat.mul_le_mul_right c (by omega : q + 1 ≤ 2 ^ i)
    have hlt_mul : n - 2 < 2 ^ i * c := by nlinarith
    omega

private lemma inv_floor_sub_one_div_le {n' n : ℕ} (hn' : 2 ≤ n') (hn : n' ≤ n) :
    (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ)⁻¹ ≤
      ((n' : ℝ) - 1) / ((n : ℝ) - (n' : ℝ) + 1) := by
  have hn'1_pos : (0 : ℝ) < (n' : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
    linarith
  have hlt := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)))
    hn'1_pos
  rw [sub_mul, div_mul_cancel₀ _ hn'1_pos.ne', one_mul] at hlt
  have hmul_int : (n : ℤ) - (n' : ℤ) <
      Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) * ((n' : ℤ) - 1) := by
    exact_mod_cast (by linarith :
      (n : ℝ) - (n' : ℝ) < (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ) * ((n' : ℝ) - 1))
  have hle_real : (n : ℝ) - (n' : ℝ) + 1 ≤
      ((n' : ℝ) - 1) * (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ) := by
    rw [mul_comm]
    exact_mod_cast (by omega :
      (n : ℤ) - (n' : ℤ) + 1 ≤ Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) * ((n' : ℤ) - 1))
  have hden_pos : (0 : ℝ) < (n : ℝ) - (n' : ℝ) + 1 := by
    have hle : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfl_pos : (0 : ℝ) < (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ) := by
    by_contra hnp
    push Not at hnp
    have hmul_np : (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ) * ((n' : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnp hn'1_pos.le
    linarith
  rw [inv_eq_one_div, div_le_div_iff₀ hfl_pos hden_pos, one_mul]
  exact hle_real

/-- Quantitative $O(n^{-3/2})$ upper bound across unit-area planar convex sets: for all
integers $k \ge 3$ and $n \ge 25(k - 2)$,
$$\Delta''_k(n) \le \frac{k - 2}{n} + \frac{6(k - 2)^{3/2}}{n^{3/2}}.$$ -/
theorem heilbronnConvex_kgon_le_sub_two_div_add_rpow {k n : ℕ} (hk : 3 ≤ k)
    (hn : 25 * (k - 2) ≤ n) :
    EuclideanGeometry.heilbronnConvex k n ≤
      ((k : ℝ) - 2) / n + 6 * ((k : ℝ) - 2) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  let c : ℕ := k - 2
  have hc_pos : 1 ≤ c := by omega
  have hn_ge25 : 25 ≤ n := by omega
  obtain ⟨i, hi_pos, hlo_i, hhi_i⟩ := exists_dyadic_kgon_bracket hk (by omega : k ≤ n)
  have hlo_c : 2 ^ (i - 1) * c + 2 ≤ n := by
    have h0 := dyadic_kgon_count_eq k (s := i - 1) (i := 0) (Nat.zero_le _)
    have heq : 2 ^ (i - 1) * k - 2 ^ i + 2 = 2 ^ (i - 1) * c + 2 := by
      simpa [Nat.sub_add_cancel hi_pos, c] using h0
    omega
  have hhi_c : n - 2 < 2 ^ i * c := by
    have heq : 2 ^ i * k - 2 ^ (i + 1) + 2 = 2 ^ i * c + 2 := by
      simpa [c] using dyadic_kgon_count_eq k (s := i) (i := 0) (Nat.zero_le _)
    omega
  have hi_ge2 : 2 ≤ i := by
    by_contra hlt2
    have hi1 : i = 1 := by omega
    rw [hi1] at hhi_c
    omega
  let s : ℕ := (i + 1) / 2
  have hs_ge1 : 1 ≤ s := by omega
  have hs_le : s ≤ i - 1 := by omega
  have hi_le_2s : i ≤ 2 * s := by omega
  let n' : ℕ := 2 ^ s * k - 2 ^ (s + 1) + 2
  have hn'_eq : n' = 2 ^ s * c + 2 := by
    simpa [n', c] using dyadic_kgon_count_eq k (s := s) (i := 0) (Nat.zero_le _)
  have hkn' : k ≤ n' := by
    have h2s : 2 ≤ 2 ^ s :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hs_ge1)
    have hmul : 2 * c ≤ 2 ^ s * c := Nat.mul_le_mul_right c h2s
    omega
  have hn'n : n' ≤ n := by
    have hpow : 2 ^ s ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by omega) hs_le
    have hmul : 2 ^ s * c ≤ 2 ^ (i - 1) * c := Nat.mul_le_mul_right c hpow
    omega
  have hsub := heilbronnConvex_le_inv_floor_mul_of_le hk hkn' hn'n
  have hdyad := heilbronnConvex_kgon_dyadic_le hk s
  have hfl := inv_floor_sub_one_div_le (by omega : 2 ≤ n') hn'n
  have hden_pos : (0 : ℝ) < (n : ℝ) - (n' : ℝ) + 1 := by
    have hle : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'n
    linarith
  have hn'1_nn : (0 : ℝ) ≤ (n' : ℝ) - 1 := by
    have hle : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (by omega : 1 ≤ n')
    linarith
  have hstep1 : EuclideanGeometry.heilbronnConvex k n ≤
      ((c : ℝ) + 1 / (2 : ℝ) ^ s) / ((n : ℝ) - (n' : ℝ) + 1) := by
    have hprod : EuclideanGeometry.heilbronnConvex k n ≤
        (((n' : ℝ) - 1) / ((n : ℝ) - (n' : ℝ) + 1)) * (1 / (2 : ℝ) ^ s) :=
      hsub.trans (mul_le_mul hfl hdyad (EuclideanGeometry.heilbronnConvex_nonneg k n')
        (div_nonneg hn'1_nn hden_pos.le))
    have hn'1_eq : (n' : ℝ) - 1 = (2 : ℝ) ^ s * (c : ℝ) + 1 := by
      rw [hn'_eq]; push_cast; ring
    have h2_ne : (2 : ℝ) ^ s ≠ 0 := by positivity
    refine hprod.trans_eq ?_
    rw [hn'1_eq]
    field_simp [hden_pos.ne', h2_ne]
  have hsq_up_nat : (2 ^ s * c) ^ 2 ≤ 4 * c * n := by
    have h2s_le : 2 * s ≤ (i - 1) + 2 := by omega
    have hpow2 : (2 ^ s) ^ 2 ≤ 4 * 2 ^ (i - 1) := by
      rw [← pow_mul, mul_comm s 2]
      calc
        2 ^ (2 * s) ≤ 2 ^ ((i - 1) + 2) := Nat.pow_le_pow_right (by omega) h2s_le
        _ = 4 * 2 ^ (i - 1) := by rw [pow_add]; ring
    calc
      (2 ^ s * c) ^ 2 = (2 ^ s) ^ 2 * c * c := by ring
      _ ≤ (4 * 2 ^ (i - 1)) * c * c :=
        Nat.mul_le_mul_right c (Nat.mul_le_mul_right c hpow2)
      _ = 4 * c * (2 ^ (i - 1) * c) := by ring
      _ ≤ 4 * c * n := Nat.mul_le_mul_left (4 * c) (by omega)
  have hsq_lo_nat : 81 * c * n ≤ 100 * (2 ^ s * c) ^ 2 := by
    have hpow_lo : 2 ^ i ≤ (2 ^ s) ^ 2 := by
      rw [← pow_mul, mul_comm s 2]
      exact Nat.pow_le_pow_right (by omega) hi_le_2s
    have hn_le : 81 * n ≤ 100 * ((2 ^ s) ^ 2 * c) := by
      have h1 : 81 * n ≤ 100 * (n - 2) := by omega
      have h2 : n - 2 ≤ (2 ^ s) ^ 2 * c :=
        le_of_lt (lt_of_lt_of_le hhi_c (Nat.mul_le_mul_right c hpow_lo))
      omega
    calc
      81 * c * n = c * (81 * n) := by ring
      _ ≤ c * (100 * ((2 ^ s) ^ 2 * c)) := Nat.mul_le_mul_left c hn_le
      _ = 100 * (2 ^ s * c) ^ 2 := by ring
  have hc_real : (c : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := by positivity
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let x : ℝ := Real.sqrt ((c : ℝ) * (n : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (mul_pos hc_pos_r hn_pos_r)
  have hx_sq : x ^ 2 = (c : ℝ) * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hx_ge5 : 5 ≤ x :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by nlinarith : 25 ≤ c * n))
  have hx_le_n5 : x ≤ (n : ℝ) / 5 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hcast : 25 * ((c : ℝ) * (n : ℝ)) ≤ (n : ℝ) * (n : ℝ) := by
      exact_mod_cast (by nlinarith : 25 * (c * n) ≤ n * n)
    linarith
  have h2sc_le : ((2 ^ s * c : ℕ) : ℝ) ≤ 2 * x := by
    have hsq_r : ((2 ^ s * c : ℕ) : ℝ) ^ 2 ≤ (2 * x) ^ 2 := by
      calc
        ((2 ^ s * c : ℕ) : ℝ) ^ 2 ≤ 4 * (c : ℝ) * (n : ℝ) := by exact_mod_cast hsq_up_nat
        _ = 4 * x ^ 2 := by rw [hx_sq]; ring
        _ = (2 * x) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_r (by positivity)
  have h9x_le : 9 * x ≤ 10 * ((2 ^ s * c : ℕ) : ℝ) := by
    have hsq_r : (9 * x) ^ 2 ≤ (10 * ((2 ^ s * c : ℕ) : ℝ)) ^ 2 := by
      calc
        (9 * x) ^ 2 = 81 * x ^ 2 := by ring
        _ = 81 * (c : ℝ) * (n : ℝ) := by rw [hx_sq]; ring
        _ ≤ 100 * ((2 ^ s * c : ℕ) : ℝ) ^ 2 := by exact_mod_cast hsq_lo_nat
        _ = (10 * ((2 ^ s * c : ℕ) : ℝ)) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_r (by positivity)
  have hpow_inv_le : (1 : ℝ) / (2 : ℝ) ^ s ≤ 10 * (c : ℝ) * x / (9 * (n : ℝ)) := by
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    rw [div_le_div_iff₀ h2_pos (by positivity)]
    have hcast_2sc : ((2 ^ s * c : ℕ) : ℝ) = (2 : ℝ) ^ s * (c : ℝ) := by push_cast; rfl
    rw [hcast_2sc] at h9x_le
    calc
      1 * (9 * (n : ℝ)) = 9 * (n : ℝ) := one_mul _
      _ ≤ 9 * ((c : ℝ) * (n : ℝ)) := by nlinarith
      _ = (9 * x) * x := by rw [← hx_sq]; ring
      _ ≤ (10 * ((2 : ℝ) ^ s * (c : ℝ))) * x :=
        mul_le_mul_of_nonneg_right h9x_le hx_pos.le
      _ = 10 * (c : ℝ) * x * (2 : ℝ) ^ s := by ring
  have hn'1_eq : (n' : ℝ) - 1 = ((2 ^ s * c : ℕ) : ℝ) + 1 := by
    rw [hn'_eq]; push_cast; ring
  have hn'1_le : (n' : ℝ) - 1 ≤ (11 / 5 : ℝ) * x := by linarith
  have hden_ge : (14 / 25 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (n' : ℝ) + 1 := by linarith
  have hsplit : ((c : ℝ) + 1 / (2 : ℝ) ^ s) / ((n : ℝ) - (n' : ℝ) + 1) =
      (c : ℝ) / (n : ℝ) +
        ((c : ℝ) * ((n' : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - (n' : ℝ) + 1)) +
        (1 / (2 : ℝ) ^ s) / ((n : ℝ) - (n' : ℝ) + 1) := by
    field_simp [hn_pos_r.ne', hden_pos.ne']
    ring
  have herr1 : ((c : ℝ) * ((n' : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - (n' : ℝ) + 1)) ≤
      (55 / 14 : ℝ) * (c : ℝ) * x / (n : ℝ) ^ 2 := by
    have hnum : (c : ℝ) * ((n' : ℝ) - 1) ≤ (11 / 5 : ℝ) * (c : ℝ) * x := by
      nlinarith
    have hden : (14 / 25 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - (n' : ℝ) + 1) := by
      calc
        (14 / 25 : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) * ((14 / 25 : ℝ) * (n : ℝ)) := by ring
        _ ≤ (n : ℝ) * ((n : ℝ) - (n' : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hden_ge hn_pos_r.le
    calc
      ((c : ℝ) * ((n' : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - (n' : ℝ) + 1))
          ≤ ((11 / 5 : ℝ) * (c : ℝ) * x) / ((14 / 25 : ℝ) * (n : ℝ) ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (55 / 14 : ℝ) * (c : ℝ) * x / (n : ℝ) ^ 2 := by ring
  have herr2 : (1 / (2 : ℝ) ^ s) / ((n : ℝ) - (n' : ℝ) + 1) ≤
      (125 / 63 : ℝ) * (c : ℝ) * x / (n : ℝ) ^ 2 := by
    calc
      (1 / (2 : ℝ) ^ s) / ((n : ℝ) - (n' : ℝ) + 1)
          ≤ (10 * (c : ℝ) * x / (9 * (n : ℝ))) / ((14 / 25 : ℝ) * (n : ℝ)) :=
        div_le_div₀ (by positivity) hpow_inv_le (by positivity) hden_ge
      _ = (125 / 63 : ℝ) * (c : ℝ) * x / (n : ℝ) ^ 2 := by ring
  have herr_sum : (55 / 14 : ℝ) * (c : ℝ) * x / (n : ℝ) ^ 2 +
      (125 / 63 : ℝ) * (c : ℝ) * x / (n : ℝ) ^ 2 ≤ 6 * (c : ℝ) * x / (n : ℝ) ^ 2 := by
    have hcx_nn : 0 ≤ (c : ℝ) * x / (n : ℝ) ^ 2 := by positivity
    calc
      (55 / 14 : ℝ) * (c : ℝ) * x / (n : ℝ) ^ 2 + (125 / 63 : ℝ) * (c : ℝ) * x / (n : ℝ) ^ 2
          = (745 / 126 : ℝ) * ((c : ℝ) * x / (n : ℝ) ^ 2) := by ring
      _ ≤ 6 * ((c : ℝ) * x / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) hcx_nn
      _ = 6 * (c : ℝ) * x / (n : ℝ) ^ 2 := by ring
  have hrpow_eq : 6 * (c : ℝ) * x / (n : ℝ) ^ 2 =
      6 * (c : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hx_rpow : x = (c : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp only [x]
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hc_pos_r.le hn_pos_r.le]
    have hc32 : (c : ℝ) * (c : ℝ) ^ ((1 : ℝ) / 2) = (c : ℝ) ^ ((3 : ℝ) / 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one (c : ℝ)]
      rw [← Real.rpow_add hc_pos_r]
      norm_num
    have hn32 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos_r]
      norm_num
    rw [hx_rpow]
    calc
      6 * (c : ℝ) * ((c : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) / (n : ℝ) ^ 2
          = 6 * ((c : ℝ) * (c : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((1 : ℝ) / 2) /
              ((n : ℝ) ^ (2 : ℝ)) := by norm_num; ring
      _ = 6 * (c : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) /
              ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by rw [hc32, hn32]
      _ = 6 * (c : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
          have hn12_ne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos_r _).ne'
          field_simp [hn12_ne]
  rw [← hc_real]
  linarith

/-- Quantitative $O(n^{-3/2})$ upper bound across unit-area rectangles: for all integers
$k \ge 3$ and $n \ge 25(k - 2)$,
$$\Delta'_k(n) \le \frac{k - 2}{n} + \frac{6(k - 2)^{3/2}}{n^{3/2}}.$$ -/
theorem heilbronnRect_kgon_le_sub_two_div_add_rpow {k n : ℕ} (hk : 3 ≤ k)
    (hn : 25 * (k - 2) ≤ n) :
    EuclideanGeometry.heilbronnRect k n ≤
      ((k : ℝ) - 2) / n + 6 * ((k : ℝ) - 2) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) :=
  (EuclideanGeometry.heilbronnRect_le_heilbronnConvex k n).trans
    (heilbronnConvex_kgon_le_sub_two_div_add_rpow hk hn)

/-- Quantitative $O(n^{-3/2})$ upper bound on the unit square: for all integers $k \ge 3$ and
$n \ge 25(k - 2)$,
$$\Delta_k(n) \le \frac{k - 2}{n} + \frac{6(k - 2)^{3/2}}{n^{3/2}}.$$ -/
theorem heilbronnSquare_kgon_le_sub_two_div_add_rpow {k n : ℕ} (hk : 3 ≤ k)
    (hn : 25 * (k - 2) ≤ n) :
    EuclideanGeometry.heilbronnSquare k n ≤
      ((k : ℝ) - 2) / n + 6 * ((k : ℝ) - 2) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) :=
  (EuclideanGeometry.heilbronnSquare_le_heilbronnRect k n).trans
    (heilbronnRect_kgon_le_sub_two_div_add_rpow hk hn)

private lemma limsup_mul_le_of_isLittleO {f : ℕ → ℝ} {c : ℝ}
    (hf_nonneg : ∀ n : ℕ, 0 ≤ f n)
    (hlo : ∃ r : ℕ → ℝ, (r =o[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / n) ∧
      (∀ n : ℕ, 0 ≤ r n) ∧ (∀ n : ℕ, f n ≤ c / n + r n)) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) * f n) Filter.atTop ≤ c := by
  obtain ⟨r, hr_lo, hr_nn, hf_le⟩ := hlo
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_lo : ∀ᶠ n : ℕ in Filter.atTop, ‖r n‖ ≤ ε * ‖(1 : ℝ) / (n : ℝ)‖ :=
    (Asymptotics.isLittleO_iff.mp hr_lo) hε
  have hev_pos : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n :=
    Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) * f n ≤ c + ε := by
    filter_upwards [hev_lo, hev_pos] with n hn_lo hn_pos
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hinv_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (hr_nn n), Real.norm_of_nonneg hinv_nn] at hn_lo
    have hnr : (n : ℝ) * r n ≤ ε := by
      calc
        (n : ℝ) * r n ≤ (n : ℝ) * (ε * ((1 : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hn_lo hn_r.le
        _ = ε := by field_simp [hn_r.ne']
    calc
      (n : ℝ) * f n ≤ (n : ℝ) * (c / (n : ℝ) + r n) :=
        mul_le_mul_of_nonneg_left (hf_le n) hn_r.le
      _ = c + (n : ℝ) * r n := by field_simp [hn_r.ne']
      _ ≤ c + ε := by linarith
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ (n : ℝ) * f n) := by
    refine ⟨0, fun b hb ↦ ?_⟩
    obtain ⟨n, hn⟩ := (Filter.eventually_map.mp hb).exists
    exact le_trans (mul_nonneg (Nat.cast_nonneg n) (hf_nonneg n)) hn
  exact Filter.limsup_le_of_le hcobdd hev_le

/-- Asymptotic $o(1 / n)$ upper bound across unit-area planar convex sets: for every integer
$k \ge 3$, there exists a nonnegative sequence $r = o(1 / n)$ such that
$\Delta''_k(n) \le \frac{k - 2}{n} + r(n)$ for all $n \in \mathbb{N}$. -/
theorem exists_isLittleO_heilbronnConvex_kgon {k : ℕ} (hk : 3 ≤ k) :
    ∃ r : ℕ → ℝ,
      (r =o[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / n) ∧
        (∀ n : ℕ, 0 ≤ r n) ∧
        (∀ n : ℕ, EuclideanGeometry.heilbronnConvex k n ≤ ((k : ℝ) - 2) / (n : ℝ) + r n) := by
  let c₀ : ℝ := 6 * ((k : ℝ) - 2) ^ ((3 : ℝ) / 2)
  let r : ℕ → ℝ := fun n ↦
    if n < 25 * (k - 2) then 1 else c₀ / (n : ℝ) ^ ((3 : ℝ) / 2)
  have hk2_nn : (0 : ℝ) ≤ (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hc₀_nn : 0 ≤ c₀ := by positivity
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let N : ℕ := max (25 * (k - 2)) (Nat.ceil ((c₀ / ε) ^ 2) + 1)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn25 : 25 * (k - 2) ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : 0 < n)
    have hr_eq : r n = c₀ / (n : ℝ) ^ ((3 : ℝ) / 2) := by
      dsimp [r]
      split_ifs with hlt
      · omega
      · rfl
    have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs =>
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hceil : (c₀ / ε) ^ 2 < (n : ℝ) := by
      have h1 : Nat.ceil ((c₀ / ε) ^ 2) + 1 ≤ n := (le_max_right _ _).trans hn
      have h2 : (c₀ / ε) ^ 2 ≤ (Nat.ceil ((c₀ / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil ((c₀ / ε) ^ 2) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hdiv_le : c₀ / Real.sqrt (n : ℝ) ≤ ε := by
      have hsq : c₀ / ε < Real.sqrt (n : ℝ) := (Real.lt_sqrt (by positivity)).mpr hceil
      rw [div_le_iff₀ hsqrt_pos]
      linarith [(div_lt_iff₀ hε).mp hsq]
    have hr_nn : 0 ≤ r n := by rw [hr_eq]; positivity
    have hinv_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg hr_nn, Real.norm_of_nonneg hinv_nn, hr_eq, hn32]
    calc
      c₀ / ((n : ℝ) * Real.sqrt (n : ℝ))
          = (c₀ / Real.sqrt (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) := by ring
      _ ≤ ε * ((1 : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hdiv_le hinv_nn
  · intro n
    dsimp [r]
    split_ifs
    · exact zero_le_one
    · positivity
  · intro n
    dsimp [r]
    split_ifs with hlt
    · have h1 : EuclideanGeometry.heilbronnConvex k n ≤ 1 :=
        EuclideanGeometry.heilbronnConvex_le_one k n
      have h2 : 0 ≤ ((k : ℝ) - 2) / (n : ℝ) := by positivity
      linarith
    · exact heilbronnConvex_kgon_le_sub_two_div_add_rpow hk (by omega)

/-- Asymptotic $o(1 / n)$ upper bound across unit-area rectangles: for every integer $k \ge 3$,
there exists a nonnegative sequence $r = o(1 / n)$ such that
$\Delta'_k(n) \le \frac{k - 2}{n} + r(n)$ for all $n \in \mathbb{N}$. -/
theorem exists_isLittleO_heilbronnRect_kgon {k : ℕ} (hk : 3 ≤ k) :
    ∃ r : ℕ → ℝ,
      (r =o[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / n) ∧
        (∀ n : ℕ, 0 ≤ r n) ∧
        (∀ n : ℕ, EuclideanGeometry.heilbronnRect k n ≤ ((k : ℝ) - 2) / (n : ℝ) + r n) := by
  obtain ⟨r, hr_lo, hr_nn, hr_le⟩ := exists_isLittleO_heilbronnConvex_kgon hk
  exact ⟨r, hr_lo, hr_nn,
    fun n ↦ (EuclideanGeometry.heilbronnRect_le_heilbronnConvex k n).trans (hr_le n)⟩

/-- Asymptotic $o(1 / n)$ upper bound on the unit square: for every integer $k \ge 3$, there
exists a nonnegative sequence $r = o(1 / n)$ such that
$\Delta_k(n) \le \frac{k - 2}{n} + r(n)$ for all $n \in \mathbb{N}$. -/
theorem exists_isLittleO_heilbronnSquare_kgon {k : ℕ} (hk : 3 ≤ k) :
    ∃ r : ℕ → ℝ,
      (r =o[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / n) ∧
        (∀ n : ℕ, 0 ≤ r n) ∧
        (∀ n : ℕ, EuclideanGeometry.heilbronnSquare k n ≤ ((k : ℝ) - 2) / (n : ℝ) + r n) := by
  obtain ⟨r, hr_lo, hr_nn, hr_le⟩ := exists_isLittleO_heilbronnRect_kgon hk
  exact ⟨r, hr_lo, hr_nn,
    fun n ↦ (EuclideanGeometry.heilbronnSquare_le_heilbronnRect k n).trans (hr_le n)⟩

/-- Asymptotic $\limsup$ upper bound across unit-area planar convex sets: for every integer
$k \ge 3$, $\limsup_{n \to \infty} n\,\Delta''_k(n) \le k - 2$. -/
theorem limsup_mul_heilbronnConvex_kgon_le {k : ℕ} (hk : 3 ≤ k) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) * EuclideanGeometry.heilbronnConvex k n) Filter.atTop ≤
      (k : ℝ) - 2 :=
  limsup_mul_le_of_isLittleO (EuclideanGeometry.heilbronnConvex_nonneg k)
    (exists_isLittleO_heilbronnConvex_kgon hk)

/-- Asymptotic $\limsup$ upper bound across unit-area rectangles: for every integer $k \ge 3$,
$\limsup_{n \to \infty} n\,\Delta'_k(n) \le k - 2$. -/
theorem limsup_mul_heilbronnRect_kgon_le {k : ℕ} (hk : 3 ≤ k) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) * EuclideanGeometry.heilbronnRect k n) Filter.atTop ≤
      (k : ℝ) - 2 :=
  limsup_mul_le_of_isLittleO (EuclideanGeometry.heilbronnRect_nonneg k)
    (exists_isLittleO_heilbronnRect_kgon hk)

/-- Asymptotic $\limsup$ upper bound on the unit square: for every integer $k \ge 3$,
$\limsup_{n \to \infty} n\,\Delta_k(n) \le k - 2$. -/
theorem limsup_mul_heilbronnSquare_kgon_le {k : ℕ} (hk : 3 ≤ k) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) * EuclideanGeometry.heilbronnSquare k n) Filter.atTop ≤
      (k : ℝ) - 2 :=
  limsup_mul_le_of_isLittleO (EuclideanGeometry.heilbronnSquare_nonneg k)
    (exists_isLittleO_heilbronnSquare_kgon hk)

end QuantitativeAndAsymptoticBounds

/-! ### Exact $\alpha = 2$ Extremal Value and Conditional Grid-Optimality Bounds -/

section AlphaTwoAndConditional

/-- Unconditional exact $\alpha = 2$ extremal value across unit-area planar convex sets: for
every $k \ge 3$, $\Delta''_k(2(k - 1)) = 1 / 2$. -/
theorem heilbronnConvex_two_mul_sub_one_eq_one_half {k : ℕ} (hk : 3 ≤ k) :
    EuclideanGeometry.heilbronnConvex k (2 * (k - 1)) = 1 / 2 := by
  have hcnt : 2 ^ 1 * k - 2 ^ (1 + 1) + 2 = 2 * (k - 1) := by
    have h1 := dyadic_kgon_count_eq k (s := 1) (i := 0) (Nat.zero_le _)
    omega
  have hup : EuclideanGeometry.heilbronnConvex k (2 * (k - 1)) ≤ 1 / 2 := by
    have h := heilbronnConvex_kgon_dyadic_le hk 1
    rw [hcnt] at h
    norm_num at h
    exact h
  have hlo : (1 : ℝ) / 2 ≤ EuclideanGeometry.heilbronnConvex k (2 * (k - 1)) := by
    have h := one_div_two_mul_sub_one_le_heilbronnConvex (k := k) (α := 2) (by omega) (by omega)
    norm_num at h
    exact h
  exact le_antisymm hup hlo

/-- Unconditional exact $\alpha = 2$ extremal value across unit-area rectangles: for every
$k \ge 3$, $\Delta'_k(2(k - 1)) = 1 / 2$. -/
theorem heilbronnRect_two_mul_sub_one_eq_one_half {k : ℕ} (hk : 3 ≤ k) :
    EuclideanGeometry.heilbronnRect k (2 * (k - 1)) = 1 / 2 := by
  have hup : EuclideanGeometry.heilbronnRect k (2 * (k - 1)) ≤ 1 / 2 :=
    (EuclideanGeometry.heilbronnRect_le_heilbronnConvex k _).trans
      (heilbronnConvex_two_mul_sub_one_eq_one_half hk).le
  have hlo : (1 : ℝ) / 2 ≤ EuclideanGeometry.heilbronnRect k (2 * (k - 1)) := by
    have h := one_div_two_mul_sub_one_le_heilbronnRect (k := k) (α := 2) (by omega) (by omega)
    norm_num at h
    exact h
  exact le_antisymm hup hlo

/-- Unconditional exact $\alpha = 2$ extremal value on the unit square: for every $k \ge 3$,
$\Delta_k(2(k - 1)) = 1 / 2$. -/
theorem heilbronnSquare_two_mul_sub_one_eq_one_half {k : ℕ} (hk : 3 ≤ k) :
    EuclideanGeometry.heilbronnSquare k (2 * (k - 1)) = 1 / 2 := by
  have hup : EuclideanGeometry.heilbronnSquare k (2 * (k - 1)) ≤ 1 / 2 :=
    (EuclideanGeometry.heilbronnSquare_le_heilbronnRect k _).trans
      (heilbronnRect_two_mul_sub_one_eq_one_half hk).le
  have hlo : (1 : ℝ) / 2 ≤ EuclideanGeometry.heilbronnSquare k (2 * (k - 1)) := by
    have h := one_div_two_mul_sub_one_le_heilbronnSquare (k := k) (α := 2) (by omega) (by omega)
    norm_num at h
    exact h
  exact le_antisymm hup hlo

/-- The $\alpha \times (k - 1)$ grid optimality conjecture specializes at $k = 4$ and
$\alpha = 3$ to the nine-point quadrilateral conjecture $\Delta'_4(9) = 1 / 4$. -/
theorem heilbronnNinePointConjecture_of_gridOptimalityConjecture
    (h : EuclideanGeometry.HeilbronnGridOptimalityConjecture) :
    EuclideanGeometry.HeilbronnNinePointConjecture :=
  h.ninePoint

/-- Conditional $\frac{k}{2n} + O(n^{-2})$ upper bound across unit-area rectangles assuming
`EuclideanGeometry.HeilbronnGridOptimalityConjecture` for $k \ge 3$ and $n \ge (k - 1)^2$. -/
theorem heilbronnRect_le_half_k_div_of_gridOptimalityConjecture
    (h : EuclideanGeometry.HeilbronnGridOptimalityConjecture) {k n : ℕ} (hk : 3 ≤ k)
    (hn : (k - 1) ^ 2 ≤ n) :
    EuclideanGeometry.heilbronnRect k n ≤
      (k : ℝ) / (2 * ((n : ℝ) - ((k - 1 : ℕ) : ℝ) ^ 2 + 1)) :=
  h.heilbronnRect_le_half_k_div hk hn

/-- Conditional $\frac{k}{2n} + O(n^{-2})$ upper bound on the unit square assuming
`EuclideanGeometry.HeilbronnGridOptimalityConjecture` for $k \ge 3$ and $n \ge (k - 1)^2$. -/
theorem heilbronnSquare_le_half_k_div_of_gridOptimalityConjecture
    (h : EuclideanGeometry.HeilbronnGridOptimalityConjecture) {k n : ℕ} (hk : 3 ≤ k)
    (hn : (k - 1) ^ 2 ≤ n) :
    EuclideanGeometry.heilbronnSquare k n ≤
      (k : ℝ) / (2 * ((n : ℝ) - ((k - 1 : ℕ) : ℝ) ^ 2 + 1)) :=
  h.heilbronnSquare_le_half_k_div hk hn

end AlphaTwoAndConditional

/-! ### Intended-Domain Joint Non-Vacuity -/

section NonVacuity

private lemma isPolytope_unitCoordSquare : Convex.IsPolytope EuclideanGeometry.unitCoordSquare := by
  let v : Fin 2 → E2 := fun i ↦
    if i = 0 then EuclideanGeometry.planarPoint 1 0 else EuclideanGeometry.planarPoint 0 1
  have heq : Convex.zonotope Finset.univ v = EuclideanGeometry.unitCoordSquare := by
    ext p
    rw [Convex.mem_zonotope_iff, EuclideanGeometry.mem_unitCoordSquare_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [Fin.sum_univ_two]
      have h0 := hc 0 (Finset.mem_univ 0)
      have h1 := hc 1 (Finset.mem_univ 1)
      simp only [v, Fin.isValue, ↓reduceIte, one_ne_zero, PiLp.add_apply, PiLp.smul_apply,
        EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      exact ⟨h0, h1⟩
    · rintro ⟨hp0, hp1⟩
      refine ⟨fun i ↦ if i = 0 then p 0 else p 1, fun i _ ↦ ?_, ?_⟩
      · fin_cases i
        · exact hp0
        · exact hp1
      · ext j
        rw [Fin.sum_univ_two]
        fin_cases j <;> simp [v]
  rw [← heq]
  exact Convex.isPolytope_zonotope Finset.univ v

/-- Concrete intended-domain joint non-vacuity check for pentagons ($k = 5$): simultaneously
witnesses a $14$-point subset of the unit-area convex polygon $[0, 1]^2$ admitting a $2$-step
dyadic subpolytope of area $1 / 4$ with at least $5$ points, the exact $\alpha = 2$ value
$\Delta_5(8) = \Delta'_5(8) = \Delta''_5(8) = 1 / 2$, the non-degenerate dyadic sandwich
$1 / 6 \le \Delta_5(14) \le \Delta'_5(14) \le \Delta''_5(14) \le 1 / 4$, and the quantitative
$O(n^{-3/2})$ estimate $\Delta''_5(100) < 1 / 10$ at $n = 100 \ge 25(5 - 2)$. -/
theorem nonvacuity_kgon_dyadic_and_asymptotic :
    Convex.IsPolytope EuclideanGeometry.unitCoordSquare ∧
      MeasureTheory.volume.real EuclideanGeometry.unitCoordSquare = 1 ∧
      (∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
        Q.card = 14 ∧ (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ EuclideanGeometry.unitCoordSquare ∧
          ∃ C₂ : Set (EuclideanSpace ℝ (Fin 2)), ∃ Q₂ ⊆ Q,
            Convex.IsPolytope C₂ ∧ C₂ ⊆ EuclideanGeometry.unitCoordSquare ∧
              MeasureTheory.volume.real C₂ = 1 / 4 ∧
              (Q₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C₂ ∧ 5 ≤ Q₂.card) ∧
      EuclideanGeometry.heilbronnSquare 5 8 = 1 / 2 ∧
      EuclideanGeometry.heilbronnConvex 5 8 = 1 / 2 ∧
      (1 / 6 : ℝ) ≤ EuclideanGeometry.heilbronnSquare 5 14 ∧
      EuclideanGeometry.heilbronnSquare 5 14 ≤ EuclideanGeometry.heilbronnRect 5 14 ∧
      EuclideanGeometry.heilbronnRect 5 14 ≤ EuclideanGeometry.heilbronnConvex 5 14 ∧
      EuclideanGeometry.heilbronnConvex 5 14 ≤ 1 / 4 ∧
      EuclideanGeometry.heilbronnConvex 5 100 < 1 / 10 := by
  have hpoly : Convex.IsPolytope EuclideanGeometry.unitCoordSquare := isPolytope_unitCoordSquare
  have hvol : volume.real EuclideanGeometry.unitCoordSquare = 1 := by
    rw [← EuclideanGeometry.unitRectangle_one_eq_unitCoordSquare]
    exact EuclideanGeometry.volumeReal_unitRectangle zero_lt_one
  have hcard16 : (alphaGrid 5 4 1).card = 16 := alphaGrid_card (by omega) (by omega) zero_lt_one
  have hsub16 : (alphaGrid 5 4 1 : Set E2) ⊆ EuclideanGeometry.unitCoordSquare := by
    rw [← EuclideanGeometry.unitRectangle_one_eq_unitCoordSquare]
    exact alphaGrid_subset_unitRectangle (by omega) (by omega) zero_lt_one
  obtain ⟨Q, hQ_sub16, hQ_card⟩ :=
    Finset.exists_subset_card_eq (by rw [hcard16]; omega : 14 ≤ (alphaGrid 5 4 1).card)
  have hQ_sq : (Q : Set E2) ⊆ EuclideanGeometry.unitCoordSquare :=
    (Finset.coe_subset.mpr hQ_sub16).trans hsub16
  have hQ_dyad : 2 ^ 2 * 5 - 2 ^ (2 + 1) + 2 ≤ Q.card := by omega
  obtain ⟨C₂, Q₂, hQ₂Q, hC₂_poly, hC₂_sub, hC₂_vol, _, hQ₂C₂, hC₂_card⟩ :=
    exists_polytope_dyadic_halving_kgon hpoly hvol hQ_sq hQ_dyad 2 le_rfl
  have h58_sq : EuclideanGeometry.heilbronnSquare 5 8 = 1 / 2 := by
    simpa using heilbronnSquare_two_mul_sub_one_eq_one_half (k := 5) (by omega)
  have h58_cvx : EuclideanGeometry.heilbronnConvex 5 8 = 1 / 2 := by
    simpa using heilbronnConvex_two_mul_sub_one_eq_one_half (k := 5) (by omega)
  have h16_lo : (1 / 6 : ℝ) ≤ EuclideanGeometry.heilbronnSquare 5 16 := by
    have h := one_div_two_mul_sub_one_le_heilbronnSquare (k := 5) (α := 4) (by omega) (by omega)
    norm_num at h
    exact h
  have h14_lo : (1 / 6 : ℝ) ≤ EuclideanGeometry.heilbronnSquare 5 14 :=
    h16_lo.trans (EuclideanGeometry.heilbronnSquare_mono (by omega) (by omega) (by omega))
  have h14_hi : EuclideanGeometry.heilbronnConvex 5 14 ≤ 1 / 4 := by
    have h := heilbronnConvex_kgon_dyadic_le (k := 5) (by omega) 2
    norm_num at h
    exact h
  have h100_le := heilbronnConvex_kgon_le_sub_two_div_add_rpow (k := 5) (n := 100)
    (by omega) (by omega)
  have h100_lt : EuclideanGeometry.heilbronnConvex 5 100 < 1 / 10 := by
    have h3 : (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 6 := by
      have hsq : ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) ≤ (6 : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num)).mp hsq
    norm_num at h100_le
    linarith
  refine ⟨hpoly, hvol, ⟨Q, hQ_card, hQ_sq, C₂, Q₂, hQ₂Q, hC₂_poly, hC₂_sub, ?_, hQ₂C₂, ?_⟩,
    h58_sq, h58_cvx, h14_lo,
    EuclideanGeometry.heilbronnSquare_le_heilbronnRect 5 14,
    EuclideanGeometry.heilbronnRect_le_heilbronnConvex 5 14, h14_hi, h100_lt⟩
  · norm_num at hC₂_vol; exact hC₂_vol
  · norm_num at hC₂_card; exact hC₂_card

end NonVacuity

end Papers.arxiv_2405_12945
