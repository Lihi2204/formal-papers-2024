module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# Erdős Upper Bound on Clique Cover Number vs. Independence Number

This module proves Erdős's (1967) upper bound
`G.cliqueCoverNumber.toNat / G.indepNum ≤ C * n / (log₂ n)²` for every finite graph `G` on
`n ≥ 2` vertices, using only standard Lean axioms. The proof combines the Erdős–Szekeres Ramsey
bound `SimpleGraph.cliqueRamsey_le_choose` with greedy removal of large cliques.

## Main declarations

- `one_le_indepNum_of_nonempty`: every finite nonempty graph has independence number at least `1`.
- `exists_const_cliqueCoverNumber_div_indepNum_le`: there exists an absolute constant `C > 0`
  such that every graph `G` on `Fin n` (`2 ≤ n`) satisfies
  `(G.cliqueCoverNumber.toNat : ℝ) / (G.indepNum : ℝ) ≤ C * n / (Real.logb 2 n) ^ 2`.

## Source correspondence

Supports `nearly.tex` (`arXiv:2402.08274v1`), Section 4,
Remark 4.10, which invokes Erdős (1967) to bound the ratio
`\overline{\chi}(G) / \alpha(G)` by `O(n / \log^2 n)`.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph

/-- Compatibility alias for `PaperLib.SimpleGraph.IsCliqueCoverable`. -/
abbrev IsCliqueCoverable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  PaperLib.SimpleGraph.IsCliqueCoverable G k

/-- Compatibility alias for `PaperLib.SimpleGraph.cliqueCoverNumber`. -/
noncomputable abbrev cliqueCoverNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  PaperLib.SimpleGraph.cliqueCoverNumber G

/-- Compatibility alias for `PaperLib.SimpleGraph.isCliqueCoverable_iff`. -/
theorem isCliqueCoverable_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.IsCliqueCoverable k ↔ Gᶜ.Colorable k :=
  PaperLib.SimpleGraph.isCliqueCoverable_iff

/-- Compatibility alias for `PaperLib.SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable`. -/
theorem cliqueCoverNumber_le_iff_isCliqueCoverable {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.cliqueCoverNumber ≤ k ↔ G.IsCliqueCoverable k :=
  PaperLib.SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable

/-- Compatibility alias for `PaperLib.SimpleGraph.isCliqueCoverable_toNat_cliqueCoverNumber`. -/
theorem isCliqueCoverable_toNat_cliqueCoverNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsCliqueCoverable G.cliqueCoverNumber.toNat :=
  PaperLib.SimpleGraph.isCliqueCoverable_toNat_cliqueCoverNumber G

end SimpleGraph

namespace Papers.arxiv_2402_08274

/-- Every finite nonempty simple graph has independence number at least `1`. -/
theorem one_le_indepNum_of_nonempty {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h : G.IsIndepSet ({v} : Finset V) := by
    rw [← SimpleGraph.isClique_compl]
    simp
  simpa using h.card_le_indepNum

/-- Every induced subgraph of `G` on a vertex subset `S` of cardinality at least
`(a + t - 1).choose a` contains a `G`-clique of size `t`, provided `G.indepNum ≤ a` and `1 ≤ t`. -/
private theorem exists_clique_subset_of_choose_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Finset V} {a t : ℕ} (ha : G.indepNum ≤ a) (ht : 1 ≤ t)
    (hcard : (a + t - 1).choose a ≤ S.card) :
    ∃ K : Finset V, K ⊆ S ∧ G.IsClique (K : Set V) ∧ K.card = t := by
  classical
  let H : SimpleGraph S := G.induce (S : Set V)
  have hindep : Hᶜ.CliqueFree (a + 1) := by
    intro T hT
    let U : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hU : G.IsIndepSet (U : Set V) := by
      intro x hx y hy hxy
      rcases Finset.mem_coe.mp hx |> Finset.mem_map.mp with ⟨u, hu, rfl⟩
      rcases Finset.mem_coe.mp hy |> Finset.mem_map.mp with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hxy (congrArg Subtype.val h)
      have hadj : Hᶜ.Adj u v := hT.isClique hu hv huv
      exact ((SimpleGraph.compl_adj _ _ _).mp hadj).2
    have hle : U.card ≤ G.indepNum := hU.card_le_indepNum
    have hUcard : U.card = a + 1 := by rw [Finset.card_map, hT.card_eq]
    omega
  have hnotfree : ¬ H.CliqueFree t := by
    intro hfree
    have hRle : SimpleGraph.cliqueRamsey (a + 1) t ≤ S.card := by
      have hch := SimpleGraph.cliqueRamsey_le_choose (s := a + 1) (t := t) (Nat.succ_pos a) ht
      have h1 : a + 1 + t - 2 = a + t - 1 := by omega
      have h2 : a + 1 - 1 = a := Nat.succ_sub_one a
      rw [h1, h2] at hch
      exact le_trans hch hcard
    have hR : (⊤ : SimpleGraph (Fin S.card)).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin (a + 1))) (⊤ : SimpleGraph (Fin t)) :=
      SimpleGraph.cliqueRamsey_le_iff.mp hRle
    let e : Fin S.card ≃ S :=
      (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin S).symm
    have hR' : (⊤ : SimpleGraph S).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin (a + 1))) (⊤ : SimpleGraph (Fin t)) :=
      (SimpleGraph.Iso.completeGraph e).isContained.isEdgeRamsey₂ hR
    rcases SimpleGraph.isEdgeRamsey₂_iff.mp hR' H.toTopEdgeLabeling with h0 | h1
    · rw [SimpleGraph.toTopEdgeLabeling_labelGraph_compl,
        ← SimpleGraph.not_cliqueFree_iff_top_isContained] at h0
      exact h0 hindep
    · rw [SimpleGraph.toTopEdgeLabeling_labelGraph,
        ← SimpleGraph.not_cliqueFree_iff_top_isContained] at h1
      exact h1 hfree
  change ¬ ∀ T, ¬ H.IsNClique t T at hnotfree
  push Not at hnotfree
  obtain ⟨T, hT⟩ := hnotfree
  have hGK : G.IsNClique t (T.map (.subtype _)) :=
    (SimpleGraph.isNClique_induce_iff (S : Set V) T t).mp hT
  refine ⟨T.map (.subtype _), ?_, hGK.isClique, hGK.card_eq⟩
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨u, -, rfl⟩
  exact u.2

/-- Greedy clique-cover induction: if every subset `S' ⊆ S` of size at least `m` contains a
`G`-clique of size `t ≥ 1`, then `(G.induce S)ᶜ` is `(S.card / t + m)`-colorable. -/
private theorem colorable_compl_induce_of_clique_extract {V : Type*}
    {G : SimpleGraph V} {t m : ℕ} (ht : 1 ≤ t) :
    ∀ k : ℕ, ∀ S : Finset V, S.card ≤ k →
      (∀ S' : Finset V, S' ⊆ S → m ≤ S'.card →
        ∃ K : Finset V, K ⊆ S' ∧ G.IsClique (K : Set V) ∧ K.card = t) →
      (G.induce (S : Set V))ᶜ.Colorable (S.card / t + m) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hSk _
    have hS0 : S.card = 0 := Nat.eq_zero_of_le_zero hSk
    refine ⟨SimpleGraph.Coloring.mk
      (fun u ↦ False.elim (by
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u.1, u.2⟩
        omega))
      (fun {u} _ _ ↦ False.elim (by
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u.1, u.2⟩
        omega))⟩
  | succ k ih =>
    intro S hSk hextract
    by_cases hlt : S.card < m
    · have hle : S.card ≤ S.card / t + m :=
        Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_left m (S.card / t))
      let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      refine ⟨SimpleGraph.Coloring.mk (fun u ↦ Fin.castLE hle (e u)) ?_⟩
      intro u v huv heq
      have hne : u ≠ v := ((SimpleGraph.compl_adj _ _ _).mp huv).1
      exact hne (e.injective (Fin.castLE_injective hle heq))
    · have hm : m ≤ S.card := le_of_not_gt hlt
      obtain ⟨K, hKS, hKcl, hKcard⟩ := hextract S (Finset.Subset.refl S) hm
      have htS : t ≤ S.card := hKcard ▸ Finset.card_le_card hKS
      have hsdiff : (S \ K).card = S.card - t := by
        rw [Finset.card_sdiff_of_subset hKS, hKcard]
      have hcard_le : (S \ K).card ≤ k := by omega
      have hsub_ext : ∀ S' : Finset V, S' ⊆ S \ K → m ≤ S'.card →
          ∃ K' : Finset V, K' ⊆ S' ∧ G.IsClique (K' : Set V) ∧ K'.card = t :=
        fun S' hS' hm' ↦ hextract S' (Finset.Subset.trans hS' Finset.sdiff_subset) hm'
      obtain ⟨c⟩ := ih (S \ K) hcard_le hsub_ext
      have hdiv : S.card / t + m = (S \ K).card / t + m + 1 := by
        rw [hsdiff]
        have hstep : S.card / t = (S.card - t) / t + 1 := by
          rw [Nat.div_eq_sub_div (by omega) htS]
        omega
      let f : S → Fin ((S \ K).card / t + m + 1) := fun u ↦
        if hu : u.1 ∈ K then 0
        else (c ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩).succ
      have hcol : (G.induce (S : Set V))ᶜ.Colorable ((S \ K).card / t + m + 1) := by
        refine ⟨SimpleGraph.Coloring.mk f ?_⟩
        intro u v huv
        have hne : u ≠ v := ((SimpleGraph.compl_adj _ _ _).mp huv).1
        have hnadj : ¬ G.Adj u.1 v.1 := ((SimpleGraph.compl_adj _ _ _).mp huv).2
        dsimp only [f]
        split_ifs with hu hv hv
        · exact False.elim (hnadj (hKcl hu hv (fun h ↦ hne (Subtype.ext h))))
        · exact (Fin.succ_ne_zero _).symm
        · exact Fin.succ_ne_zero _
        · intro heq
          have hceq : c ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩ =
              c ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ := Fin.succ_injective _ heq
          have hadj' : (G.induce ((S \ K : Finset V) : Set V))ᶜ.Adj
              ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩
              ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ := by
            rw [SimpleGraph.compl_adj]
            exact ⟨fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)), hnadj⟩
          exact c.valid hadj' hceq
      exact hdiv.symm ▸ hcol

/-- Every finite graph `G` on `Fin n` has `G.cliqueCoverNumber.toNat ≤ n`. -/
private theorem cliqueCoverNumber_toNat_le_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.cliqueCoverNumber.toNat ≤ n := by
  have hcol : Gᶜ.Colorable n :=
    ⟨SimpleGraph.Coloring.mk id (fun huv ↦ ((SimpleGraph.compl_adj _ _ _).mp huv).1)⟩
  have hcov : G.IsCliqueCoverable n := SimpleGraph.isCliqueCoverable_iff.mpr hcol
  have hle : G.cliqueCoverNumber ≤ n :=
    SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable.mpr hcov
  exact ENat.toNat_le_of_le_natCast hle

/-- Greedy clique-cover bound on `Fin n`: if `G.indepNum ≤ a`, `1 ≤ t`, and
`(a + t - 1).choose a ≤ m`, then `G.cliqueCoverNumber.toNat ≤ n / t + m`. -/
private theorem cliqueCoverNumber_toNat_le_div_add {n a t m : ℕ} (G : SimpleGraph (Fin n))
    (ha : G.indepNum ≤ a) (ht : 1 ≤ t) (hchoose : (a + t - 1).choose a ≤ m) :
    G.cliqueCoverNumber.toNat ≤ n / t + m := by
  have hextract : ∀ S' : Finset (Fin n), S' ⊆ Finset.univ → m ≤ S'.card →
      ∃ K : Finset (Fin n), K ⊆ S' ∧ G.IsClique (K : Set (Fin n)) ∧ K.card = t :=
    fun S' _ hm ↦ exists_clique_subset_of_choose_le ha ht (le_trans hchoose hm)
  have hcol_ind :=
    colorable_compl_induce_of_clique_extract ht n (Finset.univ : Finset (Fin n))
      (by simp) hextract
  rw [Finset.card_univ, Fintype.card_fin] at hcol_ind
  obtain ⟨c⟩ := hcol_ind
  have hcol : Gᶜ.Colorable (n / t + m) := by
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ c ⟨v, Finset.mem_univ v⟩) ?_⟩
    intro u v huv
    have hadj : (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)))ᶜ.Adj
        ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ := by
      rw [SimpleGraph.compl_adj] at huv ⊢
      exact ⟨fun h ↦ huv.1 (congrArg Subtype.val h), huv.2⟩
    exact c.valid hadj
  have hle : G.cliqueCoverNumber ≤ (n / t + m : ℕ) :=
    SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable.mpr
      (SimpleGraph.isCliqueCoverable_iff.mpr hcol)
  exact ENat.toNat_le_of_le_natCast hle

/-- Elementary binomial upper bound: `((k + ℓ).choose k : ℝ) ≤ (e * (k + ℓ) / k) ^ k`
for `1 ≤ k`. -/
private theorem choose_add_le_exp_mul_div_pow {k ℓ : ℕ} (hk : 1 ≤ k) :
    ((k + ℓ).choose k : ℝ) ≤ (Real.exp 1 * (((k + ℓ : ℕ) : ℝ) / (k : ℝ))) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc_nat : (k + ℓ).choose k * k.factorial ≤ (k + ℓ) ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (k + ℓ) k
  have hdesc : ((k + ℓ).choose k : ℝ) * (k.factorial : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) ^ k := by
    exact_mod_cast hdesc_nat
  have hch_le : ((k + ℓ).choose k : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfact_pos).mpr hdesc
  have hexp_k : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have h1 := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rwa [h2] at h1
  have hrew : ((k + ℓ : ℕ) : ℝ) ^ k / (k.factorial : ℝ) =
      (((k + ℓ : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    rw [div_pow, div_mul_div_comm, mul_comm ((k : ℝ) ^ k),
      mul_div_mul_right _ _ (pow_ne_zero k hkpos.ne')]
  calc ((k + ℓ).choose k : ℝ)
      ≤ ((k + ℓ : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := hch_le
    _ = (((k + ℓ : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := hrew
    _ ≤ (((k + ℓ : ℕ) : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left hexp_k (by positivity)
    _ = (Real.exp 1 * (((k + ℓ : ℕ) : ℝ) / (k : ℝ))) ^ k := by
        rw [mul_pow, mul_comm]

/-- Exponential upper bound on `(a + t - 1).choose a`: if `1 ≤ a`, `1 ≤ t`, `0 < L`, and
`(a : ℝ) * (t : ℝ) ≤ L ^ 2 / 32`, then `((a + t - 1).choose a : ℝ) ≤ Real.exp (L / 2)`. -/
private theorem choose_sub_one_le_exp_half {a t : ℕ} {L : ℝ} (ha : 1 ≤ a) (ht : 1 ≤ t)
    (hL : 0 < L) (hprod : (a : ℝ) * (t : ℝ) ≤ L ^ 2 / 32) :
    ((a + t - 1).choose a : ℝ) ≤ Real.exp (L / 2) := by
  have hmono : (a + t - 1).choose a ≤ (a + t).choose a :=
    Nat.choose_le_choose a (Nat.sub_le (a + t) 1)
  have hmono_r : ((a + t - 1).choose a : ℝ) ≤ ((a + t).choose a : ℝ) := by
    exact_mod_cast hmono
  let k : ℕ := min a t
  let ℓ : ℕ := max a t
  have hk : 1 ≤ k := le_min ha ht
  have hkℓ : k ≤ ℓ := min_le_max
  have hsum : k + ℓ = a + t := min_add_max a t
  have hmul : k * ℓ = a * t := min_mul_max a t
  have hch_eq : (a + t).choose a = (k + ℓ).choose k := by
    rw [hsum]
    rcases le_total a t with h | h
    · simp [k, min_eq_left h]
    · simp only [k, min_eq_right h]
      rw [← Nat.choose_symm (Nat.le_add_right a t), Nat.add_sub_cancel_left]
  have hkl_prod : (k : ℝ) * (ℓ : ℝ) ≤ L ^ 2 / 32 := by
    have hmul_r : (k : ℝ) * (ℓ : ℝ) = (a : ℝ) * (t : ℝ) := by exact_mod_cast hmul
    linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le_l : (k : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hkℓ
  let u : ℝ := (k : ℝ) / (L / 4)
  have hL4 : (0 : ℝ) < L / 4 := by linarith
  have hupos : 0 < u := div_pos hkpos hL4
  have hu_le : u ≤ 1 := by
    have hsq : (k : ℝ) ^ 2 ≤ (L / 4) ^ 2 := by
      have h1 : (k : ℝ) ^ 2 ≤ (k : ℝ) * (ℓ : ℝ) := by nlinarith
      nlinarith
    have hk_le_L4 : (k : ℝ) ≤ L / 4 := by nlinarith
    exact (div_le_one hL4).mpr hk_le_L4
  have hratio : ((k + ℓ : ℕ) : ℝ) / (k : ℝ) ≤ 1 / u ^ 2 := by
    have h1 : ((k + ℓ : ℕ) : ℝ) / (k : ℝ) = ((k : ℝ) + (ℓ : ℝ)) / (k : ℝ) := by push_cast; rfl
    rw [h1]
    have h2 : ((k : ℝ) + (ℓ : ℝ)) / (k : ℝ) ≤ 2 * (ℓ : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff_of_pos_right hkpos]
      linarith
    have h3 : 2 * (ℓ : ℝ) / (k : ℝ) = 2 * ((k : ℝ) * (ℓ : ℝ)) / (k : ℝ) ^ 2 := by
      field_simp [hkpos.ne']
    have h4 : 2 * ((k : ℝ) * (ℓ : ℝ)) / (k : ℝ) ^ 2 ≤ (L / 4) ^ 2 / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hkpos)]
      nlinarith
    have h5 : (L / 4) ^ 2 / (k : ℝ) ^ 2 = 1 / u ^ 2 := by
      dsimp only [u]
      field_simp [hL4.ne', hkpos.ne']
    linarith
  have hbase : Real.exp 1 * (((k + ℓ : ℕ) : ℝ) / (k : ℝ)) ≤ Real.exp 1 / u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hratio (Real.exp_pos 1).le
    rwa [mul_one_div] at h
  have hpow : (Real.exp 1 * (((k + ℓ : ℕ) : ℝ) / (k : ℝ))) ^ k ≤ (Real.exp 1 / u ^ 2) ^ k :=
    pow_le_pow_left₀ (by positivity) hbase k
  have hexp_eq : (Real.exp 1 / u ^ 2) ^ k =
      Real.exp ((k : ℝ) * (1 + 2 * Real.log (1 / u))) := by
    have hpos : 0 < Real.exp 1 / u ^ 2 := div_pos (Real.exp_pos 1) (sq_pos_of_pos hupos)
    have hlog : Real.log (Real.exp 1 / u ^ 2) = 1 + 2 * Real.log (1 / u) := by
      rw [Real.log_div (Real.exp_pos 1).ne' (sq_pos_of_pos hupos).ne', Real.log_exp,
        Real.log_pow, Real.log_div one_ne_zero hupos.ne', Real.log_one]
      ring
    calc (Real.exp 1 / u ^ 2) ^ k
        = (Real.exp (Real.log (Real.exp 1 / u ^ 2))) ^ k := by rw [Real.exp_log hpos]
      _ = Real.exp ((k : ℝ) * Real.log (Real.exp 1 / u ^ 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((k : ℝ) * (1 + 2 * Real.log (1 / u))) := by rw [hlog]
  have hexponent : (k : ℝ) * (1 + 2 * Real.log (1 / u)) ≤ L / 2 := by
    have hlog_le : Real.log (1 / u) ≤ 1 / u - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos hupos)
    have hu_bound : u * (1 + 2 * Real.log (1 / u)) ≤ 2 := by
      have h1 : u * (1 + 2 * Real.log (1 / u)) ≤ u * (1 + 2 * (1 / u - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hupos.le
      have h2 : u * (1 + 2 * (1 / u - 1)) = 2 - u := by
        field_simp [hupos.ne']
        ring
      linarith
    have hk_eq : (k : ℝ) = (L / 4) * u := by
      dsimp only [u]
      field_simp [hL4.ne']
    rw [hk_eq, mul_assoc]
    nlinarith
  calc ((a + t - 1).choose a : ℝ)
      ≤ ((a + t).choose a : ℝ) := hmono_r
    _ = ((k + ℓ).choose k : ℝ) := by exact_mod_cast hch_eq
    _ ≤ (Real.exp 1 * (((k + ℓ : ℕ) : ℝ) / (k : ℝ))) ^ k := choose_add_le_exp_mul_div_pow hk
    _ ≤ (Real.exp 1 / u ^ 2) ^ k := hpow
    _ = Real.exp ((k : ℝ) * (1 + 2 * Real.log (1 / u))) := hexp_eq
    _ ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr hexponent

/-- Natural-logarithm form of Erdős's (1967) upper bound with explicit constant `80`. -/
private theorem cliqueCoverNumber_div_indepNum_le_log {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) :
    (G.cliqueCoverNumber.toNat : ℝ) / (G.indepNum : ℝ) ≤
      80 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  let L : ℝ := Real.log (n : ℝ)
  have hL_pos : 0 < L := Real.log_pos hn_gt_one
  have ha_nat : 1 ≤ G.indepNum := one_le_indepNum_of_nonempty G
  have ha_ge_one : (1 : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast ha_nat
  have ha_pos : (0 : ℝ) < (G.indepNum : ℝ) := by linarith
  change (G.cliqueCoverNumber.toNat : ℝ) / (G.indepNum : ℝ) ≤ 80 * (n : ℝ) / L ^ 2
  by_cases hbig : L ^ 2 / 32 ≤ (G.indepNum : ℝ)
  · have hcov_le : (G.cliqueCoverNumber.toNat : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast cliqueCoverNumber_toNat_le_card G
    have h1 : (G.cliqueCoverNumber.toNat : ℝ) / (G.indepNum : ℝ) ≤
        (n : ℝ) / (L ^ 2 / 32) :=
      div_le_div₀ hn_pos.le hcov_le (by positivity) hbig
    have h2 : (n : ℝ) / (L ^ 2 / 32) = 32 * (n : ℝ) / L ^ 2 := by
      field_simp [hL_pos.ne']
    have h3 : 32 * (n : ℝ) / L ^ 2 ≤ 80 * (n : ℝ) / L ^ 2 := by
      rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hL_pos)]
      linarith
    linarith
  · push Not at hbig
    let x : ℝ := L ^ 2 / (32 * (G.indepNum : ℝ))
    have hx_gt_one : 1 < x := by
      dsimp only [x]
      rw [one_lt_div (by positivity)]
      linarith
    let t : ℕ := ⌊x⌋₊
    have ht_nat : 1 ≤ t := Nat.le_floor (by exact_mod_cast hx_gt_one.le)
    have ht_ge_one : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_nat
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    have ht_le_x : (t : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_le_two_t : x ≤ 2 * (t : ℝ) := by
      have hlt : x < (t : ℝ) + 1 := Nat.lt_floor_add_one x
      linarith
    have hprod_le : (G.indepNum : ℝ) * (t : ℝ) ≤ L ^ 2 / 32 := by
      have h1 : (G.indepNum : ℝ) * (t : ℝ) ≤ (G.indepNum : ℝ) * x :=
        mul_le_mul_of_nonneg_left ht_le_x ha_pos.le
      have h2 : (G.indepNum : ℝ) * x = L ^ 2 / 32 := by
        dsimp only [x]
        field_simp [ha_pos.ne']
      linarith
    have hprod_ge : L ^ 2 / 64 ≤ (G.indepNum : ℝ) * (t : ℝ) := by
      have h1 : (G.indepNum : ℝ) * x ≤ (G.indepNum : ℝ) * (2 * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hx_le_two_t ha_pos.le
      have h2 : (G.indepNum : ℝ) * x = L ^ 2 / 32 := by
        dsimp only [x]
        field_simp [ha_pos.ne']
      linarith
    let m : ℕ := Nat.sqrt n + 1
    have hexp_sq : Real.exp (L / 2) ^ 2 = (n : ℝ) := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log hn_pos]
    have hexp_le_m : Real.exp (L / 2) ≤ (m : ℝ) := by
      have hsq_nat : n ≤ m ^ 2 := by
        have hlt := Nat.lt_succ_sqrt n
        simpa [m, sq] using hlt.le
      have hsq_r : (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hsq_nat
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hexp_nonneg : 0 ≤ Real.exp (L / 2) := (Real.exp_pos _).le
      nlinarith
    have hchoose_r : ((G.indepNum + t - 1).choose G.indepNum : ℝ) ≤ (m : ℝ) :=
      le_trans (choose_sub_one_le_exp_half ha_nat ht_nat hL_pos hprod_le) hexp_le_m
    have hchoose : (G.indepNum + t - 1).choose G.indepNum ≤ m := by
      exact_mod_cast hchoose_r
    have hcov_nat : G.cliqueCoverNumber.toNat ≤ n / t + m :=
      cliqueCoverNumber_toNat_le_div_add G le_rfl ht_nat hchoose
    have hcov_r : (G.cliqueCoverNumber.toNat : ℝ) ≤ (n : ℝ) / (t : ℝ) + (m : ℝ) := by
      have h1 : (G.cliqueCoverNumber.toNat : ℝ) ≤ ((n / t : ℕ) : ℝ) + (m : ℝ) := by
        exact_mod_cast hcov_nat
      have h2 : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) := Nat.cast_div_le
      linarith
    have hterm1 : (n : ℝ) / (t : ℝ) / (G.indepNum : ℝ) ≤ 64 * (n : ℝ) / L ^ 2 := by
      rw [div_div, mul_comm (t : ℝ) (G.indepNum : ℝ)]
      have h1 : (n : ℝ) / ((G.indepNum : ℝ) * (t : ℝ)) ≤ (n : ℝ) / (L ^ 2 / 64) :=
        div_le_div₀ hn_pos.le le_rfl (by positivity) hprod_ge
      have h2 : (n : ℝ) / (L ^ 2 / 64) = 64 * (n : ℝ) / L ^ 2 := by
        field_simp [hL_pos.ne']
      linarith
    have hterm2 : (m : ℝ) / (G.indepNum : ℝ) ≤ 16 * (n : ℝ) / L ^ 2 := by
      have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.exp (L / 2) := by
        have hsq_nat : (Nat.sqrt n) ^ 2 ≤ n := by
          simpa [sq] using Nat.sqrt_le n
        have hsq_r : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq_nat
        have h0 : (0 : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_nonneg _
        have h1 : 0 ≤ Real.exp (L / 2) := (Real.exp_pos _).le
        nlinarith
      have hone_le_exp : (1 : ℝ) ≤ Real.exp (L / 2) :=
        Real.one_le_exp (by linarith)
      have hm_le : (m : ℝ) ≤ 2 * Real.exp (L / 2) := by
        have hm_eq : (m : ℝ) = (Nat.sqrt n : ℝ) + 1 := by simp [m]
        linarith
      have hL2_le : L ^ 2 ≤ 8 * Real.exp (L / 2) := by
        have h := Real.pow_div_factorial_le_exp (L / 2) (by linarith) 2
        norm_num [Nat.factorial] at h
        linarith
      have hmL2 : (m : ℝ) * L ^ 2 ≤ 16 * (n : ℝ) := by
        have h1 : (m : ℝ) * L ^ 2 ≤ (2 * Real.exp (L / 2)) * (8 * Real.exp (L / 2)) :=
          mul_le_mul hm_le hL2_le (sq_nonneg L) (by positivity)
        have h2 : (2 * Real.exp (L / 2)) * (8 * Real.exp (L / 2)) = 16 * (n : ℝ) := by
          nlinarith [hexp_sq]
        linarith
      have hm_div : (m : ℝ) ≤ 16 * (n : ℝ) / L ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hL_pos)).mpr hmL2
      have hdiv_le : (m : ℝ) / (G.indepNum : ℝ) ≤ (m : ℝ) :=
        div_le_self (Nat.cast_nonneg m) ha_ge_one
      linarith
    have hsum : (G.cliqueCoverNumber.toNat : ℝ) / (G.indepNum : ℝ) ≤
        (n : ℝ) / (t : ℝ) / (G.indepNum : ℝ) + (m : ℝ) / (G.indepNum : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hcov_r ha_pos.le
    have hadd : 64 * (n : ℝ) / L ^ 2 + 16 * (n : ℝ) / L ^ 2 = 80 * (n : ℝ) / L ^ 2 := by ring
    linarith

/-- Erdős's (1967) upper bound on the ratio of clique cover number to independence number:
there exists an absolute constant `C > 0` such that every finite graph `G` on `n ≥ 2` vertices
satisfies `G.cliqueCoverNumber.toNat / G.indepNum ≤ C * n / (log₂ n)²`. -/
theorem exists_const_cliqueCoverNumber_div_indepNum_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ G : SimpleGraph (Fin n),
        (G.cliqueCoverNumber.toNat : ℝ) / (G.indepNum : ℝ) ≤
          C * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨80 / (Real.log 2) ^ 2, div_pos (by norm_num) (sq_pos_of_pos hlog2), fun n hn G ↦ ?_⟩
  have h := cliqueCoverNumber_div_indepNum_le_log hn G
  have hlogb : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
  have hrew : (80 / (Real.log 2) ^ 2) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 =
      80 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    rw [hlogb]
    field_simp [hlog2.ne']
  rwa [hrew]

end Papers.arxiv_2402_08274
