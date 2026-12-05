module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.RootFiber
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2408_15883.DSEAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mellin Weights, Admissible Words (Eq. (5)), and General Combinatorial Classes

Formalizes Section 3 (Example 3.1, Eq. (4)--(5)) and Section 3.2 (negative-root signed
admissible words, finite sums of Mellin transforms, and general combinatorial classes) of
`arXiv:2408.15883v1` (`resurgent_tubings.tex`) under standard Lean axioms:

1. **Mellin weights & Example 3.1**: `mellinMonomial`, `anomalousDimMellinWeight`,
   `tubeContribPhiL`, `coeff_one_tubeContribPhiL`, `yukawa_anomalousDimMellinWeight`, and
   `yukawa_tree_tubing_weight_sum` ($2^{1-2|u|} N(u)$).
2. **Admissible words Eq. (4)--(5)**: `AdmissibleWord`, `admissibleWordEquivFun`,
   `admissibleWordCount_eq_sum_monotone`, and `admissibleWordSeries_mul_prod_eq_one`.
3. **Section 3.2 generalizations**:
   - Negative-root signed admissible words `SignedAdmissibleWord`, `signedAdmissibleWordCount`,
     and `signedAdmissibleWordSeries_mul_prod_eq_one` for
     $\prod (1 - a_j X)^{-1} \prod (1 + b_i X)^{-1}$.
   - Finite sums of Mellin transforms `anomalousDimMellinWeight_sum`.
   - General combinatorial class structures `TubingVertexStructure` and
     `card_tubingVertexStructure`.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v1`):
  - Section 2, `c(\tau)` and `\phi_L(\tau)`: `mellinMonomial`, `anomalousDimMellinWeight`,
    `tubeContribPhiL`, `coeff_one_tubeContribPhiL`.
  - Example 3.1 `\label{eg yukawa}`: `yukawa_anomalousDimMellinWeight`,
    `yukawa_tree_tubing_weight_sum`.
  - Eq. (4)--(5) `\label{eq nice mellin}`, `\label{eq number of admissible words}`:
    `AdmissibleWord`, `admissibleWordCount_eq_sum_monotone`,
    `admissibleWordSeries_mul_prod_eq_one`.
  - Section 3.2: `SignedAdmissibleWord`, `signedAdmissibleWordCount`,
    `signedAdmissibleWordSeries_mul_prod_eq_one`, `anomalousDimMellinWeight_sum`,
    `TubingVertexStructure`, `card_tubingVertexStructure`.
-/

public section

namespace Papers.arxiv_2408_15883

open Finset PowerSeries
open scoped BigOperators

section Weights

variable {R : Type*} [CommSemiring R]

/-- The Mellin monomial $c(\tau) = \prod_{v \in V(t) \setminus \{r\}} c_{b(v, \tau) - 1}$ of a
binary tubing `τ` of a labeled plane rooted tree `t`. -/
noncomputable def mellinMonomial (c : ℕ → R) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) : R :=
  ∏ v ∈ t.vertexFinset.erase t.label, c (t.rootMultiplicity τ v - 1)

/-- Definitional characterization of `mellinMonomial`. -/
theorem mellinMonomial_def (c : ℕ → R) (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) :
    mellinMonomial c t τ =
      ∏ v ∈ t.vertexFinset.erase t.label, c (t.rootMultiplicity τ v - 1) := by rfl

/-- The anomalous-dimension Mellin weight $\prod_{v \in V(t)} c_{b(v, \tau) - 1}$ including the
root vertex $r = t.\mathrm{label}$. -/
noncomputable def anomalousDimMellinWeight (c : ℕ → R) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) : R :=
  ∏ v ∈ t.vertexFinset, c (t.rootMultiplicity τ v - 1)

/-- Definitional characterization of `anomalousDimMellinWeight`. -/
theorem anomalousDimMellinWeight_def (c : ℕ → R) (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) :
    anomalousDimMellinWeight c t τ =
      ∏ v ∈ t.vertexFinset, c (t.rootMultiplicity τ v - 1) := by rfl

/-- $\prod_{v \in V(t)} c_{b(v,\tau)-1} = c(\tau) \, c_{b(r,\tau)-1}$. -/
theorem anomalousDimMellinWeight_eq_mul_mellinMonomial (c : ℕ → R) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) :
    anomalousDimMellinWeight c t τ =
      mellinMonomial c t τ * c (t.rootMultiplicity τ t.label - 1) := by
  rw [anomalousDimMellinWeight_def, mellinMonomial_def,
    Finset.prod_erase_mul t.vertexFinset _ t.label_mem_vertexFinset]

/-- The tubing polynomial/power-series contribution
$\phi_L(\tau) = c(\tau) \sum_{i=1}^{b(\tau)} c_{b(\tau)-i} \frac{L^i}{i!}$. -/
noncomputable def tubeContribPhiL [Algebra ℚ R] (c : ℕ → R) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) : PowerSeries R :=
  C (mellinMonomial c t τ) *
    ∑ i ∈ Finset.Icc 1 (t.rootMultiplicity τ t.label),
      C (c (t.rootMultiplicity τ t.label - i) * algebraMap ℚ R ((i.factorial : ℚ)⁻¹)) * X ^ i

/-- Constant coefficient `[L^0] φ_L(τ) = 0`. -/
@[simp]
theorem constantCoeff_tubeContribPhiL [Algebra ℚ R] (c : ℕ → R) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) : constantCoeff (tubeContribPhiL c t τ) = 0 := by
  rw [tubeContribPhiL, map_mul, map_sum]
  have hzero : ∀ i ∈ Finset.Icc 1 (t.rootMultiplicity τ t.label),
      constantCoeff (C (c (t.rootMultiplicity τ t.label - i) *
        algebraMap ℚ R ((i.factorial : ℚ)⁻¹)) * (X : PowerSeries R) ^ i) = 0 := fun i hi ↦ by
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
  rw [sum_eq_zero hzero, mul_zero]

/-- Coefficient `[L^1] φ_L(τ) = anomalousDimMellinWeight c t τ` for any binary tubing `τ` of a
distinct-label tree `t`. -/
theorem coeff_one_tubeContribPhiL [Algebra ℚ R] (c : ℕ → R) {t : OrderedTree ℕ}
    (ht : t.IsDistinctLabels) {τ : Finset (Finset ℕ)} (hτ : t.IsBinaryTubing τ) :
    coeff 1 (tubeContribPhiL c t τ) = anomalousDimMellinWeight c t τ := by
  rw [tubeContribPhiL, coeff_C_mul, map_sum]
  have hb1 : 1 ≤ t.rootMultiplicity τ t.label :=
    OrderedTree.one_le_rootMultiplicity ht hτ t.label_mem_vertexFinset
  have hterm : ∀ i ∈ Finset.Icc 1 (t.rootMultiplicity τ t.label),
      coeff 1 (C (c (t.rootMultiplicity τ t.label - i) *
        algebraMap ℚ R ((i.factorial : ℚ)⁻¹)) * (X : PowerSeries R) ^ i) =
        if 1 = i then c (t.rootMultiplicity τ t.label - 1) else 0 := fun i _ ↦ by
    rw [coeff_C_mul_X_pow]; split_ifs with hi
    · subst hi; simp [Nat.factorial_one]
    · rfl
  have hmem : 1 ∈ Finset.Icc 1 (t.rootMultiplicity τ t.label) := mem_Icc.mpr ⟨le_rfl, hb1⟩
  rw [sum_congr rfl hterm, sum_ite_eq, ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn),
    ← anomalousDimMellinWeight_eq_mul_mellinMonomial]

/-- Section 3.2: for a finite sum $c = \sum_{s : \mathrm{Fin}\, K} c^{(s)}$ of Mellin sequences,
`anomalousDimMellinWeight c t τ` expands as the sum over vertex colorings
`col : {v // v ∈ t.vertexFinset} → Fin K` of the corresponding vertex-wise products. -/
theorem anomalousDimMellinWeight_sum {K : ℕ} (c : Fin K → ℕ → R)
    (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) :
    anomalousDimMellinWeight (fun i ↦ ∑ s : Fin K, c s i) t τ =
      ∑ col : {v // v ∈ t.vertexFinset} → Fin K,
        ∏ v : {v // v ∈ t.vertexFinset}, c (col v) (t.rootMultiplicity τ v.1 - 1) := by
  rw [anomalousDimMellinWeight_def, ← Finset.prod_coe_sort t.vertexFinset
    (fun v ↦ ∑ s : Fin K, c s (t.rootMultiplicity τ v - 1))]
  exact Fintype.prod_sum
    (fun (v : {v // v ∈ t.vertexFinset}) (s : Fin K) ↦ c s (t.rootMultiplicity τ v.1 - 1))

end Weights

/-- Example 3.1: for $c_i = 2^{-(i+1)}$, every binary tubing `τ` of a
distinct-label tree `t` has weight $2^{1 - 2|t|}$. -/
theorem yukawa_anomalousDimMellinWeight {t : OrderedTree ℕ} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset ℕ)} (hτ : t.IsBinaryTubing τ) :
    anomalousDimMellinWeight yukawaMellinCoeff t τ = (1 / 2 : ℚ) ^ (2 * t.nodeCount - 1) := by
  rw [anomalousDimMellinWeight_def]
  have hfac : ∀ v ∈ t.vertexFinset,
      yukawaMellinCoeff (t.rootMultiplicity τ v - 1) = (1 / 2 : ℚ) ^ (t.rootMultiplicity τ v) :=
    fun v hv ↦ by
      rw [yukawaMellinCoeff_apply,
        Nat.sub_add_cancel (OrderedTree.one_le_rootMultiplicity ht hτ hv)]
  rw [prod_congr rfl hfac, prod_pow_eq_pow_sum, OrderedTree.sum_rootMultiplicity ht hτ]

/-- Example 3.1: summing over all binary tubings of an unlabeled plane
rooted tree `u` yields $2^{1 - 2|u|} N(u)$. -/
theorem yukawa_tree_tubing_weight_sum (u : OrderedTree Unit) :
    ∑ τ ∈ u.planeBinaryTubings,
        anomalousDimMellinWeight yukawaMellinCoeff u.indexPreOrder τ.tubes =
      (1 / 2 : ℚ) ^ (2 * u.nodeCount - 1) * (Fintype.card u.indexPreOrder.BinaryTubing : ℚ) := by
  have hterm : ∀ τ ∈ u.planeBinaryTubings,
      anomalousDimMellinWeight yukawaMellinCoeff u.indexPreOrder τ.tubes =
        (1 / 2 : ℚ) ^ (2 * u.nodeCount - 1) := fun τ _ ↦ by
    rw [yukawa_anomalousDimMellinWeight (OrderedTree.isDistinctLabels_indexPreOrder u)
      τ.isBinaryTubing, OrderedTree.nodeCount_indexPreOrder]
  rw [sum_congr rfl hterm, sum_const, OrderedTree.card_planeBinaryTubings, nsmul_eq_mul, mul_comm]

/-- An admissible word of length `n` on disjoint alphabets $\Omega_1, \dots, \Omega_m$ of sizes
`a j`: a list of letters `(j, c)` (`j : Fin m`, `c : Fin (a j)`) whose alphabet indices are
nondecreasing (`x.1 ≤ y.1` pairwise). -/
@[ext]
structure AdmissibleWord {m : ℕ} (a : Fin m → ℕ) (n : ℕ) where
  /-- Underlying list of letters from $\Omega_1 \sqcup \dots \sqcup \Omega_m$. -/
  letters : List (Σ j : Fin m, Fin (a j))
  /-- Length constraint `letters.length = n`. -/
  length_eq : letters.length = n
  /-- Admissibility constraint: letters from earlier alphabets precede later alphabets. -/
  pairwise_le : letters.Pairwise (fun x y ↦ x.1 ≤ y.1)

/-- Equivalence between `AdmissibleWord a n` and `n`-tuples of letters whose alphabet indices are
monotone. -/
def admissibleWordEquivFun {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    AdmissibleWord a n ≃ {f : Fin n → Σ j : Fin m, Fin (a j) // Monotone (fun k ↦ (f k).1)} where
  toFun w :=
    ⟨fun k ↦ w.letters.get (k.cast w.length_eq.symm), fun k₁ k₂ hk ↦ by
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_get.mp w.pairwise_le (k₁.cast w.length_eq.symm)
          (k₂.cast w.length_eq.symm) hlt⟩
  invFun f :=
    ⟨List.ofFn f.1, List.length_ofFn, by
      rw [List.pairwise_iff_get]; intro i j hij
      rw [List.get_ofFn, List.get_ofFn]; exact f.2 (Fin.le_of_lt hij)⟩
  left_inv w := by ext1; exact List.ext_get (by simp [w.length_eq]) fun i _ _ ↦ by simp
  right_inv f := Subtype.ext (funext fun k ↦ by simp)

/-- Finite instance for `AdmissibleWord a n` induced by `admissibleWordEquivFun`. -/
scoped instance instFintypeAdmissibleWord {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    Fintype (AdmissibleWord a n) :=
  Fintype.ofEquiv _ (admissibleWordEquivFun a n).symm

/-- Number $w_n$ of admissible words of length `n` on alphabets of sizes `a 0, ..., a (m - 1)`. -/
def admissibleWordCount {m : ℕ} (a : Fin m → ℕ) (n : ℕ) : ℕ :=
  Fintype.card (AdmissibleWord a n)

/-- Definitional characterization of `admissibleWordCount`. -/
theorem admissibleWordCount_def {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    admissibleWordCount a n = Fintype.card (AdmissibleWord a n) := by rfl

/-- Equation (5):
$w_n = \sum_{1 \le i_1 \le \dots \le i_n \le m} a_{i_1} \cdots a_{i_n}$. -/
theorem admissibleWordCount_eq_sum_monotone {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    admissibleWordCount a n =
      ∑ j : {j : Fin n → Fin m // Monotone j}, ∏ k : Fin n, a (j.1 k) := by
  let e : {f : Fin n → Σ j : Fin m, Fin (a j) // Monotone (fun k ↦ (f k).1)} ≃
      Σ j : {j : Fin n → Fin m // Monotone j}, ∀ k : Fin n, Fin (a (j.1 k)) :=
    { toFun := fun f ↦ ⟨⟨fun k ↦ (f.1 k).1, f.2⟩, fun k ↦ (f.1 k).2⟩
      invFun := fun p ↦ ⟨fun k ↦ ⟨p.1.1 k, p.2 k⟩, p.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [admissibleWordCount_def, Fintype.card_congr ((admissibleWordEquivFun a n).trans e),
    Fintype.card_sigma]
  refine sum_congr rfl fun j _ ↦ by rw [Fintype.card_pi]; simp

private theorem card_filter_lt_fin (n p : ℕ) (hp : p ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun k ↦ k.1 < p)).card = p := by
  have hbij : (Finset.univ : Finset (Fin n)).filter (fun k ↦ k.1 < p) =
      (Finset.range p).attach.map
        ⟨fun x ↦ ⟨x.1, by have := mem_range.mp x.2; omega⟩,
          fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists,
      mem_range, Fin.ext_iff]
    exact ⟨fun hk ↦ ⟨k.1, hk, rfl⟩, fun ⟨_, hx, h⟩ ↦ h ▸ hx⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]

private theorem downward_closed_filter_fin {n : ℕ} (S : Finset (Fin n))
    (hdown : ∀ k₁ k₂ : Fin n, k₁ ≤ k₂ → k₂ ∈ S → k₁ ∈ S) :
    ∀ k : Fin n, k ∈ S ↔ k.1 < S.card := by
  have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hS_eq : S = (Finset.univ : Finset (Fin n)).filter (fun k ↦ k.1 < S.card) := by
    have hlt : ∀ k ∈ S, k.1 < S.card := fun k hk ↦ by
      have hcard : ((Finset.univ : Finset (Fin n)).filter (fun j ↦ j ≤ k)).card ≤ S.card :=
        Finset.card_le_card fun j hj ↦ hdown j k (mem_filter.mp hj).2 hk
      have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j ↦ j ≤ k) =
          (Finset.univ : Finset (Fin n)).filter (fun j ↦ j.1 < k.1 + 1) := by
        ext j; simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega
      rw [hfilt, card_filter_lt_fin n (k.1 + 1) (by omega)] at hcard; omega
    exact Finset.eq_of_subset_of_card_le (fun k hk ↦ mem_filter.mpr ⟨mem_univ _, hlt k hk⟩)
      (by rw [card_filter_lt_fin n S.card hle])
  intro k; conv_lhs => rw [hS_eq]; simp

private theorem admissibleWordCount_succ {m : ℕ} (a : Fin (m + 1) → ℕ) (n : ℕ) :
    admissibleWordCount a n = ∑ p ∈ antidiagonal n,
      admissibleWordCount (fun j : Fin m ↦ a j.castSucc) p.1 * a (Fin.last m) ^ p.2 := by
  let a' : Fin m → ℕ := fun j ↦ a j.castSucc
  rw [admissibleWordCount_eq_sum_monotone]
  let key : {f : Fin n → Fin (m + 1) // Monotone f} → ℕ :=
    fun f ↦ ((Finset.univ : Finset (Fin n)).filter (fun k ↦ f.1 k ≠ Fin.last m)).card
  have hmaps : ∀ f ∈ (Finset.univ : Finset {f : Fin n → Fin (m + 1) // Monotone f}),
      key f ∈ Finset.range (n + 1) := fun f _ ↦ by
    rw [mem_range]
    have : key f ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ p ∈ Finset.range (n + 1),
      ∑ f ∈ (Finset.univ : Finset {f : Fin n → Fin (m + 1) // Monotone f}).filter
        (fun f ↦ key f = p), (∏ k : Fin n, a (f.1 k)) =
      admissibleWordCount a' p * a (Fin.last m) ^ (n - p) := by
    intro p hp; have hp_le : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
    let F := (Finset.univ : Finset {f : Fin n → Fin (m + 1) // Monotone f}).filter
      (fun f ↦ key f = p)
    let e : ↥F ≃ {g : Fin p → Fin m // Monotone g} :=
      { toFun := fun ⟨f, hf⟩ ↦
          have hfp : key f = p := (mem_filter.mp hf).2
          let S := (Finset.univ : Finset (Fin n)).filter (fun k ↦ f.1 k ≠ Fin.last m)
          have hiff := downward_closed_filter_fin S fun k₁ k₂ hle hk2 ↦
            mem_filter.mpr ⟨mem_univ _, fun heq ↦ (mem_filter.mp hk2).2
              (le_antisymm (Fin.le_last _) (heq ▸ f.2 hle))⟩
          ⟨fun k ↦
            have hkS : (⟨k.1, by omega⟩ : Fin n) ∈ S :=
              (hiff _).mpr (by rw [show S.card = p from hfp]; exact k.isLt)
            ⟨(f.1 ⟨k.1, by omega⟩).1, by
              have hne := (mem_filter.mp hkS).2
              have hlt := (f.1 ⟨k.1, by omega⟩).isLt
              have : (f.1 ⟨k.1, by omega⟩).1 ≠ m := fun heq ↦ hne (Fin.ext heq)
              omega⟩,
          fun k₁ k₂ hle ↦ f.2 (show (⟨k₁.1, by omega⟩ : Fin n) ≤ ⟨k₂.1, by omega⟩ from hle)⟩
        invFun := fun g ↦
          ⟨⟨fun k ↦ if h : k.1 < p then (g.1 ⟨k.1, h⟩).castSucc else Fin.last m,
            fun k₁ k₂ hle ↦ by
              dsimp only; split_ifs with h1 h2 h2
              · exact Fin.castSucc_le_castSucc_iff.mpr (g.2 hle)
              · exact Fin.le_last _
              · exact absurd (Nat.lt_of_le_of_lt (Fin.le_def.mp hle) h2) h1
              · exact le_rfl⟩,
          mem_filter.mpr ⟨mem_univ _, by
            have hfilt : (Finset.univ : Finset (Fin n)).filter (fun k ↦
                (if h : k.1 < p then (g.1 ⟨k.1, h⟩).castSucc else Fin.last m) ≠ Fin.last m) =
                (Finset.univ : Finset (Fin n)).filter (fun k ↦ k.1 < p) := by
              ext k; simp only [mem_filter, mem_univ, true_and]; split_ifs with hk
              · exact ⟨fun _ ↦ hk, fun _ ↦ Fin.castSucc_ne_last _⟩
              · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hk⟩
            change ((Finset.univ : Finset (Fin n)).filter _).card = p
            rw [hfilt, card_filter_lt_fin n p hp_le]⟩⟩
        left_inv := fun ⟨f, hf⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; funext k; dsimp only
          let S := (Finset.univ : Finset (Fin n)).filter (fun j ↦ f.1 j ≠ Fin.last m)
          have hiff := downward_closed_filter_fin S fun k₁ k₂ hle hk2 ↦
            mem_filter.mpr ⟨mem_univ _, fun heq ↦ (mem_filter.mp hk2).2
              (le_antisymm (Fin.le_last _) (heq ▸ f.2 hle))⟩
          split_ifs with hk
          · exact Fin.ext rfl
          · have hkS : k ∉ S := fun hm ↦ hk ((show S.card = p from (mem_filter.mp hf).2) ▸
              (hiff k).mp hm)
            simp only [S, mem_filter, mem_univ, true_and, not_not] at hkS; exact hkS.symm
        right_inv := fun g ↦ Subtype.ext (funext fun k ↦ by simp [k.isLt]) }
    rw [admissibleWordCount_eq_sum_monotone, Finset.sum_mul,
      show ∑ f ∈ F, (∏ k : Fin n, a (f.1 k)) = ∑ f : ↥F, ∏ k : Fin n, a (f.1.1 k) from
        (Finset.sum_coe_sort F (fun f ↦ ∏ k : Fin n, a (f.1 k))).symm]
    refine Fintype.sum_equiv e _ (fun g ↦ (∏ k : Fin p, a' (g.1 k)) * a (Fin.last m) ^ (n - p))
      fun ⟨f, hf⟩ ↦ ?_
    let S := (Finset.univ : Finset (Fin n)).filter (fun k ↦ f.1 k ≠ Fin.last m)
    have hiff := downward_closed_filter_fin S fun k₁ k₂ hle hk2 ↦
      mem_filter.mpr ⟨mem_univ _, fun heq ↦ (mem_filter.mp hk2).2
        (le_antisymm (Fin.le_last _) (heq ▸ f.2 hle))⟩
    rw [(Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n ↦ k.1 < p)
      (fun k ↦ a (f.1 k))).symm]
    congr 1
    · refine Finset.prod_bij (fun k hk ↦ ⟨k.1, (mem_filter.mp hk).2⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin p → ℕ) h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, k.isLt⟩, rfl⟩)
        fun k hk ↦ ?_
      change a (f.1 k) = a ((e ⟨f, hf⟩).1 ⟨k.1, (mem_filter.mp hk).2⟩).castSucc
      rfl
    · have hconst : ∀ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k ↦ ¬ k.1 < p),
          a (f.1 k) = a (Fin.last m) := fun k hk ↦ by
        have hkS : k ∉ S := fun hmem ↦ (mem_filter.mp hk).2
          ((show S.card = p from (mem_filter.mp hf).2) ▸ (hiff k).mp hmem)
        simp only [S, mem_filter, mem_univ, true_and, not_not] at hkS; rw [hkS]
      have hcard_c : ((Finset.univ : Finset (Fin n)).filter (fun k ↦ ¬ k.1 < p)).card = n - p := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun k ↦ k.1 < p)
        rw [card_filter_lt_fin n p hp_le, Finset.card_univ, Fintype.card_fin] at hsum; omega
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard_c]
  rw [Finset.sum_congr rfl hfiber, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ admissibleWordCount a' i * a (Fin.last m) ^ j)]

/-- Generating series identity for admissible words:
$\left(\prod_{j=1}^m (1 - a_j X)\right) \sum_{n \ge 0} w_n X^n = 1$ in `PowerSeries ℚ`. -/
theorem admissibleWordSeries_mul_prod_eq_one {m : ℕ} (a : Fin m → ℕ) :
    (∏ j : Fin m, (1 - C (a j : ℚ) * X)) *
      PowerSeries.mk (fun n ↦ (admissibleWordCount a n : ℚ)) = 1 := by
  induction m with
  | zero =>
    have h0 : admissibleWordCount a 0 = 1 := by
      rw [admissibleWordCount_eq_sum_monotone]
      have huniv : (Finset.univ : Finset {j : Fin 0 → Fin 0 // Monotone j}) =
          {⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩} := by
        ext j; simp only [mem_univ, mem_singleton, true_iff]; ext i; exact Fin.elim0 i
      rw [huniv, sum_singleton]; simp
    have hpos : ∀ n : ℕ, 0 < n → admissibleWordCount a n = 0 := fun n hn ↦ by
      rw [admissibleWordCount_eq_sum_monotone]
      have hemp : IsEmpty {j : Fin n → Fin 0 // Monotone j} := ⟨fun j ↦ Fin.elim0 (j.1 ⟨0, hn⟩)⟩
      simp
    simp only [Finset.univ_eq_empty, prod_empty, one_mul]
    ext n; rcases n with _ | n <;> simp [h0, hpos]
  | succ m ih =>
    let a' : Fin m → ℕ := fun j ↦ a j.castSucc
    let W := PowerSeries.mk (fun n ↦ (admissibleWordCount a n : ℚ))
    let W' := PowerSeries.mk (fun n ↦ (admissibleWordCount a' n : ℚ))
    let G := PowerSeries.mk (fun q : ℕ ↦ ((a (Fin.last m) : ℚ) ^ q))
    have hW : W = W' * G := by
      ext n; simp only [W, W', G, coeff_mk, coeff_mul]
      exact mod_cast admissibleWordCount_succ a n
    have hG : (1 - C (a (Fin.last m) : ℚ) * X) * G = 1 := by
      ext n; rcases n with _ | n
      · simp [G]
      · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_one,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n))]
        simp only [G, coeff_mk, pow_succ']; ring
    calc (∏ j : Fin (m + 1), (1 - C (a j : ℚ) * X)) * W
        = ((∏ j : Fin m, (1 - C (a' j : ℚ) * X)) * W') *
            ((1 - C (a (Fin.last m) : ℚ) * X) * G) := by rw [Fin.prod_univ_castSucc, hW]; ring
      _ = 1 := by rw [ih a', hG, mul_one]

section Sec32Extensions

/-- Alphabet index `Fin (mPos + mNeg)` of a positive or primed (negative-root) letter. -/
@[expose] def signedLetterIdx {mPos mNeg : ℕ} {a : Fin mPos → ℕ} {b : Fin mNeg → ℕ}
    (x : (Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i))) : Fin (mPos + mNeg) :=
  Sum.elim (fun p ↦ p.1.castAdd mNeg) (fun q ↦ q.1.natAdd mPos) x

/-- Section 3.2: an admissible word of length `n` on positive-root alphabets $\Omega_1, \dots,
\Omega_{m_+}$ (`a`) and negative-root primed alphabets $\Omega'_1, \dots, \Omega'_{m_-}$ (`b`),
where positive letters precede primed letters and alphabet indices are nondecreasing within each
block. -/
@[ext]
structure SignedAdmissibleWord {mPos mNeg : ℕ} (a : Fin mPos → ℕ) (b : Fin mNeg → ℕ)
    (n : ℕ) where
  /-- Letters from the disjoint union of positive and primed alphabets. -/
  letters : List ((Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i)))
  /-- Length constraint `letters.length = n`. -/
  length_eq : letters.length = n
  /-- Admissibility constraint under `signedLetterIdx`. -/
  pairwise_le : letters.Pairwise (fun x y ↦ signedLetterIdx x ≤ signedLetterIdx y)

/-- Number of primed (negative-root) letters appearing in a `SignedAdmissibleWord`. -/
def SignedAdmissibleWord.negLen {mPos mNeg : ℕ} {a : Fin mPos → ℕ} {b : Fin mNeg → ℕ}
    {n : ℕ} (w : SignedAdmissibleWord a b n) : ℕ :=
  w.letters.countP Sum.isRight

/-- Definitional characterization of `SignedAdmissibleWord.negLen`. -/
theorem SignedAdmissibleWord.negLen_def {mPos mNeg : ℕ} {a : Fin mPos → ℕ} {b : Fin mNeg → ℕ}
    {n : ℕ} (w : SignedAdmissibleWord a b n) :
    w.negLen = w.letters.countP Sum.isRight := by rfl

private theorem countP_ofFn {α : Type*} (p : α → Bool) :
    ∀ {n : ℕ} (f : Fin n → α),
      (List.ofFn f).countP p = ∑ k : Fin n, if p (f k) then 1 else 0
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn p (fun i : Fin n ↦ f i.succ),
      Fin.sum_univ_succ]
    cases p (f 0) <;> simp [Nat.add_comm]

/-- Equivalence between `SignedAdmissibleWord a b n` and monotone `Fin n`-indexed letter
sequences. -/
def signedAdmissibleWordEquivFun {mPos mNeg : ℕ} (a : Fin mPos → ℕ) (b : Fin mNeg → ℕ)
    (n : ℕ) :
    SignedAdmissibleWord a b n ≃
      {f : Fin n → (Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i)) //
        Monotone (fun k ↦ signedLetterIdx (f k))} where
  toFun w :=
    ⟨fun k ↦ w.letters.get (k.cast w.length_eq.symm), fun k₁ k₂ hk ↦ by
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_get.mp w.pairwise_le (k₁.cast w.length_eq.symm)
          (k₂.cast w.length_eq.symm) hlt⟩
  invFun f :=
    ⟨List.ofFn f.1, List.length_ofFn, by
      rw [List.pairwise_iff_get]; intro i j hij
      rw [List.get_ofFn, List.get_ofFn]; exact f.2 (Fin.le_of_lt hij)⟩
  left_inv w := by ext1; exact List.ext_get (by simp [w.length_eq]) fun i _ _ ↦ by simp
  right_inv f := Subtype.ext (funext fun k ↦ by simp)

/-- Value of `negLen` on `(signedAdmissibleWordEquivFun a b n).symm f`. -/
theorem negLen_signedAdmissibleWordEquivFun_symm {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) (n : ℕ)
    (f : {f : Fin n → (Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i)) //
      Monotone (fun k ↦ signedLetterIdx (f k))}) :
    ((signedAdmissibleWordEquivFun a b n).symm f).negLen =
      ∑ k : Fin n, if (f.1 k).isRight then 1 else 0 := by
  change (List.ofFn f.1).countP Sum.isRight = _
  exact countP_ofFn Sum.isRight f.1

private def getLeftOpt {α β : Type*} : α ⊕ β → Option α
  | .inl x => some x
  | .inr _ => none

private def getRightOpt {α β : Type*} : α ⊕ β → Option β
  | .inl _ => none
  | .inr y => some y

private theorem signedList_split {mPos mNeg : ℕ} {a : Fin mPos → ℕ} {b : Fin mNeg → ℕ} :
    ∀ l : List ((Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i))),
      l.Pairwise (fun x y ↦ signedLetterIdx x ≤ signedLetterIdx y) →
      l = (l.filterMap getLeftOpt).map Sum.inl ++ (l.filterMap getRightOpt).map Sum.inr ∧
      (l.filterMap getLeftOpt).Pairwise (fun x y ↦ x.1 ≤ y.1) ∧
      (l.filterMap getRightOpt).Pairwise (fun x y ↦ x.1 ≤ y.1)
  | [], _ => ⟨rfl, List.Pairwise.nil, List.Pairwise.nil⟩
  | .inl x :: xs, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hsplit, hpl, hpr⟩ := signedList_split xs htail
    refine ⟨?_, ?_, hpr⟩
    · rw [List.filterMap_cons, List.filterMap_cons]
      change Sum.inl x :: xs =
        (Sum.inl x :: (xs.filterMap getLeftOpt).map Sum.inl) ++
          (xs.filterMap getRightOpt).map Sum.inr
      exact congrArg (.inl x :: ·) hsplit
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hpl⟩
      have hy_in : Sum.inl y ∈ xs := by
        rw [hsplit]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
      have hle := hhead _ hy_in
      rw [signedLetterIdx, signedLetterIdx, Sum.elim_inl, Sum.elim_inl, Fin.le_def,
        Fin.val_castAdd, Fin.val_castAdd] at hle
      exact Fin.le_def.mpr hle
  | .inr y :: xs, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hsplit, _, hpr⟩ := signedList_split xs htail
    have hno_left : ∀ z ∈ xs, getLeftOpt z = none := fun z hz ↦ by
      cases z with
      | inl x =>
        exfalso
        have hle := hhead (.inl x) hz
        have hlt : (x.1.castAdd mNeg).1 < (y.1.natAdd mPos).1 := by
          simp [Fin.val_castAdd, Fin.val_natAdd]; omega
        have hle' : (y.1.natAdd mPos).1 ≤ (x.1.castAdd mNeg).1 := hle
        omega
      | inr _ => rfl
    have hleft_nil : xs.filterMap getLeftOpt = [] := List.filterMap_eq_nil_iff.mpr hno_left
    refine ⟨?_, ?_, ?_⟩
    · rw [List.filterMap_cons, List.filterMap_cons]
      change Sum.inr y :: xs =
        (xs.filterMap getLeftOpt).map Sum.inl ++
          (Sum.inr y :: (xs.filterMap getRightOpt).map Sum.inr)
      rw [hleft_nil, List.map_nil, List.nil_append] at hsplit ⊢
      exact congrArg (.inr y :: ·) hsplit
    · rw [List.filterMap_cons]; change (xs.filterMap getLeftOpt).Pairwise _
      rw [hleft_nil]; exact List.Pairwise.nil
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hpr⟩
      have hz_in : Sum.inr z ∈ xs := by
        rw [hsplit, hleft_nil]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
      have hle := hhead _ hz_in
      rw [signedLetterIdx, signedLetterIdx, Sum.elim_inr, Sum.elim_inr, Fin.le_def,
        Fin.val_natAdd, Fin.val_natAdd] at hle
      exact Fin.le_def.mpr (by omega)

private theorem filterMap_getLeftOpt_append {α β : Type*} (u : List α) (v : List β) :
    (u.map Sum.inl ++ v.map Sum.inr).filterMap getLeftOpt = u := by
  induction u with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    exact List.filterMap_eq_nil_iff.mpr fun z hz ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; rfl
  | cons x xs ih => simp [getLeftOpt, ih]

private theorem filterMap_getRightOpt_append {α β : Type*} (u : List α) (v : List β) :
    (u.map Sum.inl ++ v.map Sum.inr).filterMap getRightOpt = v := by
  rw [List.filterMap_append]
  have h1 : (u.map (Sum.inl : α → α ⊕ β)).filterMap getRightOpt = [] :=
    List.filterMap_eq_nil_iff.mpr fun z hz ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; rfl
  have h2 : (v.map (Sum.inr : β → α ⊕ β)).filterMap getRightOpt = v := by
    induction v with
    | nil => rfl
    | cons y ys ih => simp [getRightOpt, ih]
  rw [h1, h2, List.nil_append]

/-- Equivalence decomposing `SignedAdmissibleWord a b n` into a pair of `AdmissibleWord a pq.1`
and `AdmissibleWord b pq.2` indexed by `pq ∈ Finset.antidiagonal n`. -/
def signedAdmissibleWordEquivAntidiagonal {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) (n : ℕ) :
    SignedAdmissibleWord a b n ≃
      Σ pq : ↥(antidiagonal n), AdmissibleWord a pq.1.1 × AdmissibleWord b pq.1.2 where
  toFun w :=
    let h := signedList_split w.letters w.pairwise_le
    let u := w.letters.filterMap getLeftOpt
    let v := w.letters.filterMap getRightOpt
    have hlen : u.length + v.length = n := by
      have hlen0 := congrArg List.length h.1
      rw [List.length_append, List.length_map, List.length_map, w.length_eq] at hlen0
      exact hlen0.symm
    ⟨⟨(u.length, v.length), HasAntidiagonal.mem_antidiagonal.mpr hlen⟩,
      ⟨u, rfl, h.2.1⟩, ⟨v, rfl, h.2.2⟩⟩
  invFun p :=
    ⟨p.2.1.letters.map Sum.inl ++ p.2.2.letters.map Sum.inr, by
      have hp := HasAntidiagonal.mem_antidiagonal.mp p.1.2
      rw [List.length_append, List.length_map, List.length_map, p.2.1.length_eq,
        p.2.2.length_eq, hp], by
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · refine List.pairwise_map.mpr (p.2.1.pairwise_le.imp fun {x y} hxy ↦ ?_)
        rw [signedLetterIdx, signedLetterIdx, Sum.elim_inl, Sum.elim_inl, Fin.le_def,
          Fin.val_castAdd, Fin.val_castAdd]
        exact hxy
      · refine List.pairwise_map.mpr (p.2.2.pairwise_le.imp fun {x y} hxy ↦ ?_)
        rw [signedLetterIdx, signedLetterIdx, Sum.elim_inr, Sum.elim_inr, Fin.le_def,
          Fin.val_natAdd, Fin.val_natAdd]
        exact Nat.add_le_add_left hxy mPos
      · intro x hx y hy
        obtain ⟨x', _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨y', _, rfl⟩ := List.mem_map.mp hy
        simp only [signedLetterIdx, Sum.elim_inl, Sum.elim_inr, Fin.le_def,
          Fin.val_castAdd, Fin.val_natAdd]
        omega⟩
  left_inv w := by
    ext1
    exact (signedList_split w.letters w.pairwise_le).1.symm
  right_inv p := by
    rcases p with ⟨⟨⟨p1, p2⟩, hp⟩, ⟨u, v⟩⟩
    have hu : (u.letters.map Sum.inl ++ v.letters.map Sum.inr).filterMap getLeftOpt =
        u.letters := filterMap_getLeftOpt_append u.letters v.letters
    have hv : (u.letters.map Sum.inl ++ v.letters.map Sum.inr).filterMap getRightOpt =
        v.letters := filterMap_getRightOpt_append u.letters v.letters
    have hpair : ∀ (q1 q2 : ℕ) (hq : (q1, q2) ∈ antidiagonal n)
        (u' : AdmissibleWord a q1) (v' : AdmissibleWord b q2),
        q1 = p1 → q2 = p2 → u'.letters = u.letters → v'.letters = v.letters →
        (⟨⟨(q1, q2), hq⟩, (u', v')⟩ :
          Σ pq : ↥(antidiagonal n), AdmissibleWord a pq.1.1 × AdmissibleWord b pq.1.2) =
        ⟨⟨(p1, p2), hp⟩, (u, v)⟩ := by
      intro q1 q2 hq u' v' hq1 hq2 hu' hv'
      cases hq1; cases hq2
      exact congrArg
        (fun x : AdmissibleWord a p1 × AdmissibleWord b p2 ↦
          (⟨⟨(p1, p2), hp⟩, x⟩ :
            Σ pq : ↥(antidiagonal n), AdmissibleWord a pq.1.1 × AdmissibleWord b pq.1.2))
        (Prod.ext (AdmissibleWord.ext hu') (AdmissibleWord.ext hv'))
    refine hpair _ _ _ _ _ (by rw [hu]; exact u.length_eq) (by rw [hv]; exact v.length_eq) hu hv

/-- Finite instance for `SignedAdmissibleWord a b n` induced by
`signedAdmissibleWordEquivAntidiagonal`. -/
scoped instance instFintypeSignedAdmissibleWord {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) (n : ℕ) : Fintype (SignedAdmissibleWord a b n) :=
  Fintype.ofEquiv _ (signedAdmissibleWordEquivAntidiagonal a b n).symm

/-- Signed count $w_n(a; -b) = \sum_w (-1)^{\mathrm{negLen}(w)}$ of signed admissible words
of length `n`. -/
noncomputable def signedAdmissibleWordCount {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) (n : ℕ) : ℤ :=
  ∑ w : SignedAdmissibleWord a b n, (-1 : ℤ) ^ w.negLen

/-- Definitional characterization of `signedAdmissibleWordCount`. -/
theorem signedAdmissibleWordCount_def {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) (n : ℕ) :
    signedAdmissibleWordCount a b n =
      ∑ w : SignedAdmissibleWord a b n, (-1 : ℤ) ^ w.negLen := by rfl

/-- Convolution formula for `signedAdmissibleWordCount`. -/
theorem signedAdmissibleWordCount_eq_sum_antidiagonal {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) (n : ℕ) :
    signedAdmissibleWordCount a b n =
      ∑ pq ∈ antidiagonal n,
        (admissibleWordCount a pq.1 : ℤ) *
          ((-1 : ℤ) ^ pq.2 * (admissibleWordCount b pq.2 : ℤ)) := by
  let e := signedAdmissibleWordEquivAntidiagonal a b n
  rw [signedAdmissibleWordCount_def]
  refine (Fintype.sum_equiv e _ (fun p ↦ (-1 : ℤ) ^ p.1.1.2) fun w ↦ ?_).trans ?_
  · congr 1
    rw [SignedAdmissibleWord.negLen_def, (signedList_split w.letters w.pairwise_le).1,
      List.countP_append, List.countP_map, List.countP_map]
    have h1 : (w.letters.filterMap getLeftOpt).countP
        (Sum.isRight ∘ (Sum.inl : (Σ j : Fin mPos, Fin (a j)) →
          (Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i)))) = 0 :=
      List.countP_eq_zero.mpr fun _ _ ↦ by simp
    have h2 : (w.letters.filterMap getRightOpt).countP
        (Sum.isRight ∘ (Sum.inr : (Σ i : Fin mNeg, Fin (b i)) →
          (Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i)))) =
        (w.letters.filterMap getRightOpt).length :=
      List.countP_eq_length.mpr fun _ _ ↦ by simp
    rw [h1, h2, zero_add]; rfl
  · rw [Fintype.sum_sigma]
    have hterm : ∀ pq : ↥(antidiagonal n),
        ∑ uv : AdmissibleWord a pq.1.1 × AdmissibleWord b pq.1.2, (-1 : ℤ) ^ pq.1.2 =
          (admissibleWordCount a pq.1.1 : ℤ) *
            ((-1 : ℤ) ^ pq.1.2 * (admissibleWordCount b pq.1.2 : ℤ)) := fun pq ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        ← admissibleWordCount_def, ← admissibleWordCount_def, nsmul_eq_mul, Nat.cast_mul]
      ring
    simp_rw [hterm]
    exact Finset.sum_coe_sort (antidiagonal n) fun pq ↦
      (admissibleWordCount a pq.1 : ℤ) * ((-1 : ℤ) ^ pq.2 * (admissibleWordCount b pq.2 : ℤ))

/-- Section 3.2 generating series identity with both positive and negative rational roots:
$\left(\prod_{j=1}^{m_+} (1 - a_j X)\right)\left(\prod_{i=1}^{m_-} (1 + b_i X)\right)
\sum_{n \ge 0} w_n(a; -b) X^n = 1$ in `PowerSeries ℚ`. -/
theorem signedAdmissibleWordSeries_mul_prod_eq_one {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) :
    (∏ j : Fin mPos, (1 - C (a j : ℚ) * X)) *
      (∏ i : Fin mNeg, (1 + C (b i : ℚ) * X)) *
      PowerSeries.mk (fun n ↦ (signedAdmissibleWordCount a b n : ℚ)) = 1 := by
  let Wpos := PowerSeries.mk (fun n ↦ (admissibleWordCount a n : ℚ))
  let Wneg := PowerSeries.rescale (-1 : ℚ) (PowerSeries.mk (fun n ↦ (admissibleWordCount b n : ℚ)))
  have hconv : PowerSeries.mk (fun n ↦ (signedAdmissibleWordCount a b n : ℚ)) = Wpos * Wneg := by
    ext n
    simp only [Wpos, Wneg, coeff_mk, coeff_mul, coeff_rescale]
    have hq := congrArg (Int.cast : ℤ → ℚ) (signedAdmissibleWordCount_eq_sum_antidiagonal a b n)
    push_cast at hq
    exact hq
  have hneg_id : (∏ i : Fin mNeg, (1 + C (b i : ℚ) * X)) * Wneg = 1 := by
    have h0 := congrArg (PowerSeries.rescale (-1 : ℚ)) (admissibleWordSeries_mul_prod_eq_one b)
    rw [map_mul, map_one, map_prod] at h0
    have hfac : ∀ i : Fin mNeg,
        PowerSeries.rescale (-1 : ℚ) (1 - C (b i : ℚ) * X) = 1 + C (b i : ℚ) * X := fun i ↦ by
      ext k; rcases k with _ | _ | k <;> simp
    simp_rw [hfac] at h0
    exact h0
  calc (∏ j : Fin mPos, (1 - C (a j : ℚ) * X)) *
        (∏ i : Fin mNeg, (1 + C (b i : ℚ) * X)) *
        PowerSeries.mk (fun n ↦ (signedAdmissibleWordCount a b n : ℚ))
      = ((∏ j : Fin mPos, (1 - C (a j : ℚ) * X)) * Wpos) *
          ((∏ i : Fin mNeg, (1 + C (b i : ℚ) * X)) * Wneg) := by rw [hconv]; ring
    _ = 1 := by rw [admissibleWordSeries_mul_prod_eq_one a, hneg_id, mul_one]

/-- Section 3.2: assignment of a combinatorial $\mathcal{C}$-structure of size `b(v, τ) - 1`
(the upper-tube root-fiber size at `v`) to each vertex `v ∈ t.vertexFinset` of a tubing `τ`. -/
@[ext]
structure TubingVertexStructure (C : ℕ → Type*) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) where
  /-- Choice of a $\mathcal{C}$-object of size `t.rootMultiplicity τ v.1 - 1` at each vertex. -/
  atVertex : ∀ v : {v // v ∈ t.vertexFinset}, C (t.rootMultiplicity τ v.1 - 1)

/-- Finite instance for `TubingVertexStructure C t τ`. -/
noncomputable scoped instance instFintypeTubingVertexStructure (C : ℕ → Type*)
    [∀ i, Fintype (C i)] (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) :
    Fintype (TubingVertexStructure C t τ) :=
  Fintype.ofEquiv (∀ v : {v // v ∈ t.vertexFinset}, C (t.rootMultiplicity τ v.1 - 1))
    { toFun := fun f ↦ ⟨f⟩, invFun := TubingVertexStructure.atVertex,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Section 3.2: the number of $\mathcal{C}$-vertex-structured tubings equals the
anomalous-dimension Mellin weight for $c_i = |\mathcal{C}_i|$. -/
theorem card_tubingVertexStructure (C : ℕ → Type*) [∀ i, Fintype (C i)]
    (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) :
    Fintype.card (TubingVertexStructure C t τ) =
      anomalousDimMellinWeight (fun i ↦ Fintype.card (C i)) t τ := by
  let e : TubingVertexStructure C t τ ≃
      ∀ v : {v // v ∈ t.vertexFinset}, C (t.rootMultiplicity τ v.1 - 1) :=
    { toFun := TubingVertexStructure.atVertex, invFun := fun f ↦ ⟨f⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_pi, anomalousDimMellinWeight_def]
  exact Finset.prod_coe_sort t.vertexFinset
    (fun v ↦ Fintype.card (C (t.rootMultiplicity τ v - 1)))

end Sec32Extensions

end Papers.arxiv_2408_15883
