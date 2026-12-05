module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Venkatesan Guruswami,
   "Near-Tight Bounds for 3-Query Locally Correctable Binary Linear Codes via Rainbow Cycles",
   arXiv:2404.05864, https://arxiv.org/abs/2404.05864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.RainbowCyclePillar
public import Papers.arxiv_2404_05864.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rainbow LDC Thresholds, Odd-Even Covers, and General LCC-to-Rainbow-LDC Reduction

Formalization of Section 4 up to `\label{thm:main-general}` and the $r = 2$ threshold bounds
from *Near-Tight Bounds for 3-Query Locally Correctable
Binary Linear Codes via Rainbow Cycles* (`3-lcc.tex`, lines
412–443):

1. **Colored rainbow even covers and rainbow LDC thresholds**:
   `TauCeti.HasRainbowEvenCover`, `TauCeti.IsRainbowLDCBound`, `TauCeti.rainbowLDCThreshold`,
   monotonicity, finiteness (`rainbowLDCThreshold_le_succ`), positivity
   (`one_le_rainbowLDCThreshold`), threshold equivalence
   (`isRainbowLDCBound_iff_rainbowLDCThreshold_le`), universe-polymorphic cover extraction
   (`hasRainbowEvenCover_of_rainbowLDCThreshold_le`), `[Nontrivial]` witnesses, and the
   uncolored-union erratum counterexample (`exists_counterexample_uncolored_rainbow_ldc`).
2. **Odd-even covers and binary linear LDC dimension bounds**:
   `TauCeti.HasOddEvenCover`, `TauCeti.IsOddLDCBound`, `TauCeti.oddCoverThreshold`, the comparison
   `oddCoverThreshold_le_rainbowLDCThreshold`, `[Nontrivial]` witnesses, and the standard Lean
   axioms dimension
   bounds `Matrix.IsLocallyDecodable.card_lt_oddCoverThreshold` and
   `Matrix.IsLocallyDecodable.card_lt_rainbowLDCThreshold`.
3. **Two-query rainbow LDC hypercube lower bound, ABSZZ upper bound, and `n = 2` boundary
   counterexamples**:
   `TauCeti.lt_oddCoverThreshold_two_hypercube`, `TauCeti.lt_rainbowLDCThreshold_two_hypercube`,
   `TauCeti.exists_rainbowLDCThreshold_two_le`, `TauCeti.not_rainbowLDCThreshold_two_le_at_two`,
   and `TauCeti.exists_counterexample_rainbowLDCThreshold_two_at_two`.
4. **General reduction from `r`-query binary linear LCCs to `(r - 1)`-query rainbow LDC bounds**:
   `TauCeti.LinearCode.card_edges_mul_le_card_of_isEdgeMatching`,
   `TauCeti.LinearCode.IsLocallyCorrectable.mul_le_one`, and
   `TauCeti.LinearCode.exists_lcc_finrank_le_rainbowLDCThreshold`.

## Main declarations

* `TauCeti.HasRainbowEvenCover`, `TauCeti.hasRainbowEvenCover_def`,
  `TauCeti.hasRainbowEvenCover_iff`, `TauCeti.HasRainbowEvenCover.of_comp_embedding`,
  `TauCeti.HasRainbowEvenCover.congr_equiv`, `TauCeti.IsRainbowLDCBound`,
  `TauCeti.isRainbowLDCBound_def`, `TauCeti.isRainbowLDCBound_iff`, `TauCeti.rainbowLDCThreshold`,
  `TauCeti.rainbowLDCThreshold_def`, `TauCeti.IsRainbowLDCBound.mono`,
  `TauCeti.not_isRainbowLDCBound_zero`, `TauCeti.isRainbowLDCBound_succ`,
  `TauCeti.isRainbowLDCBound_rainbowLDCThreshold`,
  `TauCeti.isRainbowLDCBound_iff_rainbowLDCThreshold_le`,
  `TauCeti.one_le_rainbowLDCThreshold`, `TauCeti.rainbowLDCThreshold_le_succ`,
  `TauCeti.hasRainbowEvenCover_of_rainbowLDCThreshold_le`,
  `TauCeti.exists_nontrivial_hasRainbowEvenCover`,
  `TauCeti.exists_nontrivial_not_hasRainbowEvenCover`,
  `TauCeti.isRainbowLDCBound_two_half_two_three`,
  `TauCeti.not_isRainbowLDCBound_two_half_two_one`,
  `TauCeti.exists_counterexample_uncolored_rainbow_ldc`.
* `TauCeti.HasOddEvenCover`, `TauCeti.hasOddEvenCover_def`, `TauCeti.hasOddEvenCover_iff`,
  `TauCeti.HasRainbowEvenCover.hasOddEvenCover`, `TauCeti.IsOddLDCBound`,
  `TauCeti.isOddLDCBound_def`, `TauCeti.isOddLDCBound_iff`, `TauCeti.oddCoverThreshold`,
  `TauCeti.oddCoverThreshold_def`, `TauCeti.IsRainbowLDCBound.isOddLDCBound`,
  `TauCeti.IsOddLDCBound.mono`, `TauCeti.not_isOddLDCBound_zero`, `TauCeti.isOddLDCBound_succ`,
  `TauCeti.isOddLDCBound_oddCoverThreshold`, `TauCeti.isOddLDCBound_iff_oddCoverThreshold_le`,
  `TauCeti.one_le_oddCoverThreshold`, `TauCeti.oddCoverThreshold_le_rainbowLDCThreshold`,
  `TauCeti.exists_nontrivial_hasOddEvenCover`, `TauCeti.exists_nontrivial_not_hasOddEvenCover`,
  `TauCeti.isOddLDCBound_two_half_two_three`, `TauCeti.not_isOddLDCBound_two_half_two_one`,
  `Matrix.IsLocallyDecodable.card_lt_oddCoverThreshold`,
  `Matrix.IsLocallyDecodable.card_lt_rainbowLDCThreshold`.
* `TauCeti.lt_oddCoverThreshold_two_hypercube`, `TauCeti.lt_rainbowLDCThreshold_two_hypercube`,
  `TauCeti.exists_rainbowLDCThreshold_two_le`, `TauCeti.not_rainbowLDCThreshold_two_le_at_two`,
  `TauCeti.exists_counterexample_rainbowLDCThreshold_two_at_two`.
* `TauCeti.LinearCode.card_edges_mul_le_card_of_isEdgeMatching`,
  `TauCeti.LinearCode.IsLocallyCorrectable.mul_le_one`,
  `TauCeti.LinearCode.exists_lcc_finrank_le_rainbowLDCThreshold`.

## Source correspondence

Anchored to `3-lcc.tex`:
* `\label{def:rainbow-ldc-lbs}` (lines 419–423): `TauCeti.HasRainbowEvenCover`,
  `TauCeti.IsRainbowLDCBound`, `TauCeti.rainbowLDCThreshold`,
  `TauCeti.isRainbowLDCBound_iff_rainbowLDCThreshold_le`, `TauCeti.one_le_rainbowLDCThreshold`,
  and `TauCeti.rainbowLDCThreshold_le_succ`.
* `\label{prop:ldc-lbs}` (lines 426–431): `TauCeti.HasOddEvenCover`, `TauCeti.IsOddLDCBound`,
  `TauCeti.oddCoverThreshold`, `TauCeti.HasRainbowEvenCover.hasOddEvenCover`,
  `TauCeti.oddCoverThreshold_le_rainbowLDCThreshold`,
  `Matrix.IsLocallyDecodable.card_lt_oddCoverThreshold`, and
  `Matrix.IsLocallyDecodable.card_lt_rainbowLDCThreshold`.
* `\label{sec:rainbow-ldc-higher-query}` ($r = 2$ bounds, line 443):
  `TauCeti.lt_oddCoverThreshold_two_hypercube`, `TauCeti.lt_rainbowLDCThreshold_two_hypercube`,
  `TauCeti.exists_rainbowLDCThreshold_two_le`, `TauCeti.not_rainbowLDCThreshold_two_le_at_two`,
  and `TauCeti.exists_counterexample_rainbowLDCThreshold_two_at_two`.
* `\label{thm:main-general}` (lines 433–441):
  `TauCeti.LinearCode.exists_lcc_finrank_le_rainbowLDCThreshold`.

## Formalization Notes

* **Colored vs uncolored union in `\label{def:rainbow-ldc-lbs}` and `\label{prop:ldc-lbs}`**:
  Writing an uncolored subset $\mathcal{E} \subseteq \bigcup_{i=1}^k \mathcal{H}_i$ with
  $|\mathcal{E} \cap \mathcal{H}_i| \le 1$ collapses repeated hyperedges shared across distinct
  matchings $\mathcal{H}_i = \mathcal{H}_j$: if $k$ identical $2$-matchings on $[2]$ each equal
  $\{\{1, 2\}\}$ ($\delta = 1 / 2$), no nonempty subset of the uncolored union $\{\{1, 2\}\}$ has
  empty symmetric difference for any $k \in \mathbb{N}$
  (`TauCeti.exists_counterexample_uncolored_rainbow_ldc`). Consistent with Footnote 5 and Eq.
  (480) of the source, hyperedges are indexed by their color class (`S : Finset κ` with
  `E i ∈ (H i).edges` for `i ∈ S`, and `F : κ → Finset (Finset V)` with `F i ⊆ (H i).edges`).
* **Unguarded $\log \log n$ at $n \le 2$ in `\label{thm:abszz}` (lines 328–334) and the $r = 2$
  rainbow threshold upper bound (line 443)**:
  At $n = 2$, $\log 2 \in (0, 1)$ gives $\log(\log 2) < 0$, so $C_0 \delta^{-1} \log 2 \log \log 2 <
  0 < 1 \le k_{\mathrm{rainbow}}^{(2)}(\delta, 2)$ for all $C_0 > 0$ and $\delta > 0$
  (`TauCeti.not_rainbowLDCThreshold_two_le_at_two`,
  `TauCeti.exists_counterexample_rainbowLDCThreshold_two_at_two`, mirroring
  `SimpleGraph.exists_counterexample_abszz_at_two`). Accordingly,
  `TauCeti.exists_rainbowLDCThreshold_two_le` requires `3 ≤ n`.
-/

@[expose] public section

open Finset Function Matrix
open scoped BigOperators symmDiff

/-! ### 1. Symmetric-Difference Indicator & Map Helpers -/

private lemma zmod2_eq_zero_or_one' (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma finset_eq_of_sum_single_zmod2 {V : Type*} [DecidableEq V] {A B : Finset V}
    (h : (∑ x ∈ A, (Pi.single x 1 : V → ZMod 2)) = ∑ x ∈ B, (Pi.single x 1 : V → ZMod 2)) :
    A = B := by
  ext y
  have hy := congrFun h y
  simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq] at hy
  by_cases hA : y ∈ A <;> by_cases hB : y ∈ B <;> simp_all

private lemma finset_eq_empty_of_sum_single_zmod2 {V : Type*} [DecidableEq V] {A : Finset V}
    (h : (∑ x ∈ A, (Pi.single x 1 : V → ZMod 2)) = 0) : A = ∅ :=
  finset_eq_of_sum_single_zmod2 (by simpa using h)

private lemma symmDiff_map_emb {U V : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) (A B : Finset U) :
    symmDiff (A.map f) (B.map f) = (symmDiff A B).map f := by
  ext v
  simp only [Finset.mem_symmDiff, Finset.mem_map]
  constructor
  · rintro (⟨⟨u, hu, rfl⟩, hB⟩ | ⟨⟨u, hu, rfl⟩, hA⟩)
    · exact ⟨u, Or.inl ⟨hu, fun h ↦ hB ⟨u, h, rfl⟩⟩, rfl⟩
    · exact ⟨u, Or.inr ⟨hu, fun h ↦ hA ⟨u, h, rfl⟩⟩, rfl⟩
  · rintro ⟨u, (⟨huA, huB⟩ | ⟨huB, huA⟩), rfl⟩
    · refine Or.inl ⟨⟨u, huA, rfl⟩, ?_⟩
      rintro ⟨u', hu', heq⟩; exact huB (f.injective heq ▸ hu')
    · refine Or.inr ⟨⟨u, huB, rfl⟩, ?_⟩
      rintro ⟨u', hu', heq⟩; exact huA (f.injective heq ▸ hu')

private lemma fold_symmDiff_map_emb {κ U V : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) (S : Finset κ) (E : κ → Finset U) :
    S.fold symmDiff ∅ (fun i ↦ (E i).map f) = (S.fold symmDiff ∅ E).map f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, ih, symmDiff_map_emb]

private lemma fold_symmDiff_ite_mem {κ V : Type*} [DecidableEq κ] [DecidableEq V]
    (U S : Finset κ) (E : κ → Finset V) :
    U.fold symmDiff ∅ (fun i ↦ if i ∈ S then E i else ∅) = (U ∩ S).fold symmDiff ∅ E := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.fold_insert ha, ih]
    by_cases haS : a ∈ S
    · have hmem : a ∉ T ∩ S := fun h ↦ ha (Finset.mem_inter.mp h).1
      simp only [Finset.insert_inter_of_mem haS, Finset.fold_insert hmem, haS, ↓reduceIte]
    · simp only [Finset.insert_inter_of_notMem haS, haS, ↓reduceIte]
      exact bot_symmDiff _

/-! ### 2. Rainbow Even Covers and Rainbow LDC Thresholds -/

namespace TauCeti

/-- An indexed family `H : κ → UniformHypergraph r V` of `r`-uniform hypergraphs admits a *rainbow
even cover* when there exist a nonempty color subset `S : Finset κ` and hyperedges
`E i ∈ (H i).edges` (`i ∈ S`) whose iterated symmetric difference `S.fold symmDiff ∅ E` is `∅`. -/
def HasRainbowEvenCover {r : ℕ} {V κ : Type*} [DecidableEq V]
    (H : κ → UniformHypergraph r V) : Prop :=
  ∃ (S : Finset κ) (E : κ → Finset V),
    S.Nonempty ∧ (∀ i ∈ S, E i ∈ (H i).edges) ∧ S.fold symmDiff ∅ E = ∅

/-- Definitional expansion of `TauCeti.HasRainbowEvenCover`. -/
theorem hasRainbowEvenCover_def {r : ℕ} {V κ : Type*} [DecidableEq V]
    (H : κ → UniformHypergraph r V) :
    HasRainbowEvenCover H =
      ∃ (S : Finset κ) (E : κ → Finset V),
        S.Nonempty ∧ (∀ i ∈ S, E i ∈ (H i).edges) ∧ S.fold symmDiff ∅ E = ∅ := rfl

@[grind =]
theorem hasRainbowEvenCover_iff {r : ℕ} {V κ : Type*} [DecidableEq V]
    {H : κ → UniformHypergraph r V} :
    HasRainbowEvenCover H ↔
      ∃ (S : Finset κ) (E : κ → Finset V),
        S.Nonempty ∧ (∀ i ∈ S, E i ∈ (H i).edges) ∧ S.fold symmDiff ∅ E = ∅ := Iff.rfl

/-- Pulling back a rainbow even cover along an injective index embedding `emb : κ₁ ↪ κ₂` yields a
rainbow even cover of the ambient family. -/
theorem HasRainbowEvenCover.of_comp_embedding {r : ℕ} {V κ₁ κ₂ : Type*} [DecidableEq V]
    {H : κ₂ → UniformHypergraph r V} (emb : κ₁ ↪ κ₂)
    (h : HasRainbowEvenCover fun i ↦ H (emb i)) : HasRainbowEvenCover H := by
  classical
  obtain ⟨S, E, hS, hmem, hfold⟩ := h
  let E' : κ₂ → Finset V := fun j ↦ if hex : ∃ i, emb i = j then E hex.choose else ∅
  have hE' : ∀ i : κ₁, E' (emb i) = E i := fun i ↦ by
    have hex : ∃ i', emb i' = emb i := ⟨i, rfl⟩
    exact (dite_eq_left_iff.mpr fun hno ↦ (hno hex).elim).trans
      (congrArg E (emb.injective hex.choose_spec))
  refine ⟨S.map emb, E', S.map_nonempty.mpr hS, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    rw [hE' i]; exact hmem i hi
  · rw [Finset.fold_map]
    have hfn : E' ∘ emb = E := funext hE'
    rwa [hfn]

/-- Transporting `HasRainbowEvenCover` across index and vertex equivalences. -/
theorem HasRainbowEvenCover.congr_equiv {r : ℕ} {U V κ₁ κ₂ : Type*}
    [DecidableEq U] [DecidableEq V]
    {H : κ₁ → UniformHypergraph r U} (eκ : κ₁ ≃ κ₂) (eV : U ≃ V)
    (h : HasRainbowEvenCover H) :
    HasRainbowEvenCover (fun j ↦ (H (eκ.symm j)).mapEquiv eV) := by
  obtain ⟨S, E, hS, hmem, hfold⟩ := h
  refine ⟨S.map eκ.toEmbedding, fun j ↦ (E (eκ.symm j)).map eV.toEmbedding,
    S.map_nonempty.mpr hS, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    exact UniformHypergraph.map_mem_mapEquiv_edges_iff.mpr (hmem i hi)
  · rw [Finset.fold_map]
    have hfn : (fun i ↦ (E (eκ.symm (eκ i))).map eV.toEmbedding) =
        fun i ↦ (E i).map eV.toEmbedding := by ext i; simp
    change S.fold symmDiff ∅ (fun i ↦ (E (eκ.symm (eκ i))).map eV.toEmbedding) = ∅
    rw [hfn, fold_symmDiff_map_emb, hfold, Finset.map_empty]

/-- Natural number `k` is an `(r, δ)`-*rainbow LDC bound* at block length `n` when every family of
`k` `r`-uniform edge matchings `H : Fin k → UniformHypergraph r (Fin n)` with each matching having
at least `δ * n` hyperedges admits a rainbow even cover. -/
def IsRainbowLDCBound (r : ℕ) (δ : ℝ) (n k : ℕ) : Prop :=
  ∀ (H : Fin k → UniformHypergraph r (Fin n)),
    (∀ i, (H i).IsEdgeMatching) →
    (∀ i, δ * (n : ℝ) ≤ ((H i).edges.card : ℝ)) →
    HasRainbowEvenCover H

/-- Definitional expansion of `TauCeti.IsRainbowLDCBound`. -/
theorem isRainbowLDCBound_def (r : ℕ) (δ : ℝ) (n k : ℕ) :
    IsRainbowLDCBound r δ n k =
      ∀ (H : Fin k → UniformHypergraph r (Fin n)),
        (∀ i, (H i).IsEdgeMatching) →
        (∀ i, δ * (n : ℝ) ≤ ((H i).edges.card : ℝ)) →
        HasRainbowEvenCover H := rfl

@[grind =]
theorem isRainbowLDCBound_iff {r : ℕ} {δ : ℝ} {n k : ℕ} :
    IsRainbowLDCBound r δ n k ↔
      ∀ (H : Fin k → UniformHypergraph r (Fin n)),
        (∀ i, (H i).IsEdgeMatching) →
        (∀ i, δ * (n : ℝ) ≤ ((H i).edges.card : ℝ)) →
        HasRainbowEvenCover H := Iff.rfl

/-- The *rainbow LDC threshold* $k_{\mathrm{rainbow}}^{(r)}(\delta, n)$: the smallest `k : ℕ`
satisfying `IsRainbowLDCBound r δ n k`. -/
noncomputable def rainbowLDCThreshold (r : ℕ) (δ : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | IsRainbowLDCBound r δ n k}

/-- Definitional expansion of `TauCeti.rainbowLDCThreshold`. -/
theorem rainbowLDCThreshold_def (r : ℕ) (δ : ℝ) (n : ℕ) :
    rainbowLDCThreshold r δ n = sInf {k : ℕ | IsRainbowLDCBound r δ n k} := rfl

/-- Monotonicity of `IsRainbowLDCBound` in the number of matchings `k`. -/
theorem IsRainbowLDCBound.mono {r : ℕ} {δ : ℝ} {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsRainbowLDCBound r δ n k₁) : IsRainbowLDCBound r δ n k₂ := by
  intro H hmatch hcard
  exact (h (fun i ↦ H (Fin.castLEEmb hk i)) (fun i ↦ hmatch _)
    (fun i ↦ hcard _)).of_comp_embedding (Fin.castLEEmb hk)

/-- Zero matchings never admit a nonempty rainbow even cover. -/
@[simp]
theorem not_isRainbowLDCBound_zero (r : ℕ) (δ : ℝ) (n : ℕ) : ¬ IsRainbowLDCBound r δ n 0 := by
  intro h
  obtain ⟨S, _, ⟨i, _⟩, _, _⟩ := h Fin.elim0 (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
  exact Fin.elim0 i

/-- Over `Fin n` (`1 ≤ n`) with `0 < δ`, any `n + 1` nonempty hypergraphs admit a rainbow even cover
by `ZMod 2`-linear dependence in `Fin n → ZMod 2`. -/
theorem isRainbowLDCBound_succ {r : ℕ} {δ : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : 1 ≤ n) :
    IsRainbowLDCBound r δ n (n + 1) := by
  intro H _ hcard
  have hnonempty : ∀ i : Fin (n + 1), (H i).edges.Nonempty := fun i ↦ by
    have hpos : (0 : ℝ) < ((H i).edges.card : ℝ) :=
      lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr hn)) (hcard i)
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  let E : Fin (n + 1) → Finset (Fin n) := fun i ↦ (hnonempty i).choose
  have hE : ∀ i : Fin (n + 1), E i ∈ (H i).edges := fun i ↦ (hnonempty i).choose_spec
  let v : Fin (n + 1) → (Fin n → ZMod 2) := fun i ↦ ∑ x ∈ E i, Pi.single x 1
  have hnot_li : ¬ LinearIndependent (ZMod 2) v := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hc_sum, i₀, hi₀⟩ := hnot_li
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ c i = 1
  have hi₀_one : c i₀ = 1 := (zmod2_eq_zero_or_one' (c i₀)).resolve_left hi₀
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_one⟩⟩
  refine ⟨S, E, hS, fun i _ ↦ hE i, finset_eq_empty_of_sum_single_zmod2 ?_⟩
  rw [Finset.sum_fold_symmDiff_zmod2, ← hc_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one' (c i) with h0 | h1
  · simp [h0, v]
  · simp [h1, v]

/-- For `0 < δ` and `1 ≤ n`, `rainbowLDCThreshold r δ n` itself satisfies `IsRainbowLDCBound`. -/
theorem isRainbowLDCBound_rainbowLDCThreshold {r : ℕ} {δ : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hn : 1 ≤ n) :
    IsRainbowLDCBound r δ n (rainbowLDCThreshold r δ n) := by
  rw [rainbowLDCThreshold_def]
  exact Nat.sInf_mem (s := {k : ℕ | IsRainbowLDCBound r δ n k})
    ⟨n + 1, isRainbowLDCBound_succ hδ hn⟩

/-- For `0 < δ` and `1 ≤ n`, `IsRainbowLDCBound r δ n k` holds if and only if
`rainbowLDCThreshold r δ n ≤ k`. -/
theorem isRainbowLDCBound_iff_rainbowLDCThreshold_le {r : ℕ} {δ : ℝ} {n k : ℕ}
    (hδ : 0 < δ) (hn : 1 ≤ n) :
    IsRainbowLDCBound r δ n k ↔ rainbowLDCThreshold r δ n ≤ k :=
  ⟨fun h ↦ Nat.sInf_le h, fun hle ↦ (isRainbowLDCBound_rainbowLDCThreshold hδ hn).mono hle⟩

/-- For `0 < δ` and `1 ≤ n`, the rainbow LDC threshold is at least `1`. -/
theorem one_le_rainbowLDCThreshold {r : ℕ} {δ : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : 1 ≤ n) :
    1 ≤ rainbowLDCThreshold r δ n := by
  by_contra hlt
  have h0 : rainbowLDCThreshold r δ n = 0 := by omega
  exact not_isRainbowLDCBound_zero r δ n (h0 ▸ isRainbowLDCBound_rainbowLDCThreshold hδ hn)

/-- For `0 < δ` and `1 ≤ n`, the rainbow LDC threshold never exceeds `n + 1`. -/
theorem rainbowLDCThreshold_le_succ {r : ℕ} {δ : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : 1 ≤ n) :
    rainbowLDCThreshold r δ n ≤ n + 1 :=
  Nat.sInf_le (isRainbowLDCBound_succ hδ hn)

/-- Universe-polymorphic bridge from `rainbowLDCThreshold` to `HasRainbowEvenCover` on any finite
nonempty vertex type `V` and finite color index type `κ`. -/
theorem hasRainbowEvenCover_of_rainbowLDCThreshold_le {r : ℕ} {δ : ℝ} {V κ : Type*}
    [Fintype V] [Nonempty V] [DecidableEq V] [Fintype κ]
    (hδ : 0 < δ) (hk : rainbowLDCThreshold r δ (Fintype.card V) ≤ Fintype.card κ)
    (H : κ → UniformHypergraph r V)
    (hmatch : ∀ i, (H i).IsEdgeMatching)
    (hcard : ∀ i, δ * (Fintype.card V : ℝ) ≤ ((H i).edges.card : ℝ)) :
    HasRainbowEvenCover H := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hbound : IsRainbowLDCBound r δ (Fintype.card V) (Fintype.card κ) :=
    (isRainbowLDCBound_iff_rainbowLDCThreshold_le hδ hn).mpr hk
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let H' : Fin (Fintype.card κ) → UniformHypergraph r (Fin (Fintype.card V)) :=
    fun j ↦ (H (eκ.symm j)).mapEquiv eV
  have hcov' : HasRainbowEvenCover H' := hbound H'
    (fun j ↦ (UniformHypergraph.isEdgeMatching_mapEquiv eV _).mpr (hmatch _))
    (fun j ↦ by simpa [H'] using hcard (eκ.symm j))
  convert hcov'.congr_equiv eκ.symm eV.symm with i
  simp [H', UniformHypergraph.mapEquiv_trans]

private def singlePairHypergraphFin2 : UniformHypergraph 2 (Fin 2) where
  edges := {{0, 1}}
  edge_card E hE := by rw [Finset.mem_singleton.mp hE]; decide

private lemma isEdgeMatching_singlePairHypergraphFin2 :
    singlePairHypergraphFin2.IsEdgeMatching := by
  rw [UniformHypergraph.isEdgeMatching_iff]
  intro e₁ he₁ e₂ he₂ hne
  exact absurd ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm) hne

private lemma hasRainbowEvenCover_singlePair_fin_two :
    HasRainbowEvenCover (fun _ : Fin 2 ↦ singlePairHypergraphFin2) := by
  refine ⟨Finset.univ, fun _ ↦ {0, 1}, Finset.univ_nonempty,
    fun _ _ ↦ Finset.mem_singleton_self _, ?_⟩
  decide

private lemma not_hasRainbowEvenCover_singlePair_fin_one :
    ¬ HasRainbowEvenCover (fun _ : Fin 1 ↦ singlePairHypergraphFin2) := by
  rintro ⟨S, E, ⟨j, hj⟩, hmem, hfold⟩
  have hS_eq : S = {0} := by
    ext i; fin_cases i; fin_cases j
    simpa using hj
  have hE0 : E 0 = {0, 1} :=
    Finset.mem_singleton.mp (hmem 0 (hS_eq ▸ Finset.mem_singleton_self 0))
  have hfold0 : S.fold symmDiff ∅ E = E 0 := by
    rw [hS_eq, Finset.fold_singleton]; exact symmDiff_bot (E 0)
  rw [hfold0, hE0] at hfold
  revert hfold; decide

/-- **Positive `[Nontrivial]` witness for `HasRainbowEvenCover`**: there exists a pair of nonempty
`2`-uniform edge matchings on `Fin 2` admitting a rainbow even cover. -/
theorem exists_nontrivial_hasRainbowEvenCover :
    ∃ H : Fin 2 → UniformHypergraph 2 (Fin 2),
      (∀ i, (H i).IsEdgeMatching) ∧ (∀ i, (H i).edges.Nonempty) ∧ HasRainbowEvenCover H :=
  ⟨fun _ ↦ singlePairHypergraphFin2, fun _ ↦ isEdgeMatching_singlePairHypergraphFin2,
    fun _ ↦ ⟨{0, 1}, Finset.mem_singleton_self _⟩, hasRainbowEvenCover_singlePair_fin_two⟩

/-- **Negative `[Nontrivial]` witness for `HasRainbowEvenCover`**: there exists a nonempty
`2`-uniform edge matching on `Fin 2` with no rainbow even cover. -/
theorem exists_nontrivial_not_hasRainbowEvenCover :
    ∃ H : Fin 1 → UniformHypergraph 2 (Fin 2),
      (∀ i, (H i).IsEdgeMatching) ∧ (∀ i, (H i).edges.Nonempty) ∧ ¬ HasRainbowEvenCover H :=
  ⟨fun _ ↦ singlePairHypergraphFin2, fun _ ↦ isEdgeMatching_singlePairHypergraphFin2,
    fun _ ↦ ⟨{0, 1}, Finset.mem_singleton_self _⟩, not_hasRainbowEvenCover_singlePair_fin_one⟩

/-- **Positive `[Nontrivial]` witness for `IsRainbowLDCBound`**: `k = 3` matchings of density
`1 / 2` on `Fin 2` always admit a rainbow even cover. -/
theorem isRainbowLDCBound_two_half_two_three : IsRainbowLDCBound 2 (1 / 2) 2 3 :=
  isRainbowLDCBound_succ (by norm_num) (by decide)

/-- **Negative `[Nontrivial]` witness for `IsRainbowLDCBound`**: `k = 1` matching of density
`1 / 2` on `Fin 2` does not guarantee a rainbow even cover. -/
theorem not_isRainbowLDCBound_two_half_two_one : ¬ IsRainbowLDCBound 2 (1 / 2) 2 1 := by
  intro h
  exact not_hasRainbowEvenCover_singlePair_fin_one
    (h (fun _ ↦ singlePairHypergraphFin2) (fun _ ↦ isEdgeMatching_singlePairHypergraphFin2)
      (fun _ ↦ by simp [singlePairHypergraphFin2]))

/-- **Erratum counterexample (uncolored vs colored hyperedge union)**: for every `k : ℕ`,
taking `k` copies of the `2`-matching `{{0, 1}}` on `Fin 2` (`δ = 1 / 2`) yields a family that
admits a colored rainbow even cover whenever `2 ≤ k`, whereas its uncolored union
`⋃ i, (H i).edges ⊆ {{0, 1}}` contains no nonempty subset folding under `symmDiff` to `∅`. -/
theorem exists_counterexample_uncolored_rainbow_ldc (k : ℕ) :
    ∃ H : Fin k → UniformHypergraph 2 (Fin 2),
      (∀ i, (H i).IsEdgeMatching) ∧
      (∀ i, (1 / 2 : ℝ) * (2 : ℝ) ≤ ((H i).edges.card : ℝ)) ∧
      (2 ≤ k → HasRainbowEvenCover H) ∧
      ¬ ∃ E_set : Finset (Finset (Fin 2)),
          E_set.Nonempty ∧ E_set ⊆ Finset.univ.biUnion (fun i ↦ (H i).edges) ∧
          E_set.fold symmDiff ∅ id = ∅ := by
  refine ⟨fun _ ↦ singlePairHypergraphFin2, fun _ ↦ isEdgeMatching_singlePairHypergraphFin2,
    fun _ ↦ by simp [singlePairHypergraphFin2], fun hk ↦ ?_, ?_⟩
  · exact hasRainbowEvenCover_singlePair_fin_two.of_comp_embedding (Fin.castLEEmb hk)
  · rintro ⟨E_set, ⟨e₀, he₀⟩, hsub, hfold⟩
    have hsub' : E_set ⊆ {{0, 1}} := fun e he ↦ by
      obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp (hsub he)
      exact hmem
    have hE_eq : E_set = {{0, 1}} := by
      apply Finset.Subset.antisymm hsub'
      rw [Finset.singleton_subset_iff]
      exact Finset.mem_singleton.mp (hsub' he₀) ▸ he₀
    have hfold_eq : E_set.fold symmDiff ∅ id = ({0, 1} : Finset (Fin 2)) := by
      rw [hE_eq, Finset.fold_singleton, id_eq]; exact symmDiff_bot _
    rw [hfold_eq] at hfold
    revert hfold; decide

/-! ### 3. Odd-Even Covers and Binary Linear LDC Dimension Bounds -/

/-- An indexed family `H : κ → UniformHypergraph r V` on a finite color palette `κ` admits an
*odd-even cover* when there exist subsets `F i ⊆ (H i).edges` such that `(F i).card` is odd for at
least one color `i : κ` and the total symmetric difference across all selected hyperedges is `∅`. -/
def HasOddEvenCover {r : ℕ} {V κ : Type*} [Fintype κ] [DecidableEq V]
    (H : κ → UniformHypergraph r V) : Prop :=
  ∃ F : κ → Finset (Finset V),
    (∀ i, F i ⊆ (H i).edges) ∧
    (∃ i, Odd (F i).card) ∧
    Finset.univ.fold symmDiff ∅ (fun i ↦ (F i).fold symmDiff ∅ id) = ∅

/-- Definitional expansion of `TauCeti.HasOddEvenCover`. -/
theorem hasOddEvenCover_def {r : ℕ} {V κ : Type*} [Fintype κ] [DecidableEq V]
    (H : κ → UniformHypergraph r V) :
    HasOddEvenCover H =
      ∃ F : κ → Finset (Finset V),
        (∀ i, F i ⊆ (H i).edges) ∧
        (∃ i, Odd (F i).card) ∧
        Finset.univ.fold symmDiff ∅ (fun i ↦ (F i).fold symmDiff ∅ id) = ∅ := rfl

@[grind =]
theorem hasOddEvenCover_iff {r : ℕ} {V κ : Type*} [Fintype κ] [DecidableEq V]
    {H : κ → UniformHypergraph r V} :
    HasOddEvenCover H ↔
      ∃ F : κ → Finset (Finset V),
        (∀ i, F i ⊆ (H i).edges) ∧
        (∃ i, Odd (F i).card) ∧
        Finset.univ.fold symmDiff ∅ (fun i ↦ (F i).fold symmDiff ∅ id) = ∅ := Iff.rfl

/-- Every rainbow even cover yields an odd-even cover in which each color in `S` contributes a
singleton (`card = 1`, which is odd) and all other colors contribute `∅`. -/
theorem HasRainbowEvenCover.hasOddEvenCover {r : ℕ} {V κ : Type*} [Fintype κ] [DecidableEq V]
    {H : κ → UniformHypergraph r V} (h : HasRainbowEvenCover H) : HasOddEvenCover H := by
  classical
  obtain ⟨S, E, ⟨i₀, hi₀⟩, hmem, hfold⟩ := h
  let F : κ → Finset (Finset V) := fun i ↦ if i ∈ S then {E i} else ∅
  refine ⟨F, fun i ↦ ?_, ⟨i₀, ?_⟩, ?_⟩
  · dsimp only [F]
    split_ifs with hi
    · exact Finset.singleton_subset_iff.mpr (hmem i hi)
    · exact Finset.empty_subset _
  · simp [F, hi₀]
  · have hinner : (fun i ↦ (F i).fold symmDiff ∅ id) = fun i ↦ if i ∈ S then E i else ∅ := by
      ext i : 1
      by_cases hi : i ∈ S
      · simp only [F, hi, ↓reduceIte, Finset.fold_singleton, id_eq]
        exact symmDiff_bot (E i)
      · simp [F, hi]
    rw [hinner, fold_symmDiff_ite_mem, Finset.univ_inter, hfold]

/-- Natural number `k` is an `(r, δ)`-*odd LDC bound* at block length `n` when every family of `k`
`r`-uniform edge matchings `H : Fin k → UniformHypergraph r (Fin n)` of size at least `δ * n`
admits an odd-even cover. -/
def IsOddLDCBound (r : ℕ) (δ : ℝ) (n k : ℕ) : Prop :=
  ∀ (H : Fin k → UniformHypergraph r (Fin n)),
    (∀ i, (H i).IsEdgeMatching) →
    (∀ i, δ * (n : ℝ) ≤ ((H i).edges.card : ℝ)) →
    HasOddEvenCover H

/-- Definitional expansion of `TauCeti.IsOddLDCBound`. -/
theorem isOddLDCBound_def (r : ℕ) (δ : ℝ) (n k : ℕ) :
    IsOddLDCBound r δ n k =
      ∀ (H : Fin k → UniformHypergraph r (Fin n)),
        (∀ i, (H i).IsEdgeMatching) →
        (∀ i, δ * (n : ℝ) ≤ ((H i).edges.card : ℝ)) →
        HasOddEvenCover H := rfl

@[grind =]
theorem isOddLDCBound_iff {r : ℕ} {δ : ℝ} {n k : ℕ} :
    IsOddLDCBound r δ n k ↔
      ∀ (H : Fin k → UniformHypergraph r (Fin n)),
        (∀ i, (H i).IsEdgeMatching) →
        (∀ i, δ * (n : ℝ) ≤ ((H i).edges.card : ℝ)) →
        HasOddEvenCover H := Iff.rfl

/-- The *odd-even cover threshold* $k_{\mathrm{odd}}^{(r)}(\delta, n)$: the smallest `k : ℕ`
satisfying `IsOddLDCBound r δ n k`. -/
noncomputable def oddCoverThreshold (r : ℕ) (δ : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | IsOddLDCBound r δ n k}

/-- Definitional expansion of `TauCeti.oddCoverThreshold`. -/
theorem oddCoverThreshold_def (r : ℕ) (δ : ℝ) (n : ℕ) :
    oddCoverThreshold r δ n = sInf {k : ℕ | IsOddLDCBound r δ n k} := rfl

/-- Every rainbow LDC bound is an odd LDC bound. -/
theorem IsRainbowLDCBound.isOddLDCBound {r : ℕ} {δ : ℝ} {n k : ℕ}
    (h : IsRainbowLDCBound r δ n k) : IsOddLDCBound r δ n k :=
  fun H hmatch hcard ↦ (h H hmatch hcard).hasOddEvenCover

/-- Monotonicity of `IsOddLDCBound` in the number of matchings `k`. -/
theorem IsOddLDCBound.mono {r : ℕ} {δ : ℝ} {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsOddLDCBound r δ n k₁) : IsOddLDCBound r δ n k₂ := by
  classical
  intro H hmatch hcard
  let emb : Fin k₁ ↪ Fin k₂ := Fin.castLEEmb hk
  obtain ⟨F, hsub, ⟨i₀, hi₀⟩, hfold⟩ :=
    h (fun i ↦ H (emb i)) (fun i ↦ hmatch _) (fun i ↦ hcard _)
  let F' : Fin k₂ → Finset (Finset (Fin n)) :=
    fun j ↦ if hex : ∃ i, emb i = j then F hex.choose else ∅
  have hF' : ∀ i : Fin k₁, F' (emb i) = F i := fun i ↦ by
    have hex : ∃ i', emb i' = emb i := ⟨i, rfl⟩
    exact (dite_eq_left_iff.mpr fun hno ↦ (hno hex).elim).trans
      (congrArg F (emb.injective hex.choose_spec))
  refine ⟨F', fun j ↦ ?_, ⟨emb i₀, by rw [hF']; exact hi₀⟩, ?_⟩
  · by_cases hex : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hex
      rw [hF' i]; exact hsub i
    · have h0 : F' j = ∅ := dite_eq_right_iff.mpr fun h' ↦ (hex h').elim
      rw [h0]; exact Finset.empty_subset _
  · let S_img : Finset (Fin k₂) := Finset.univ.map emb
    have hinner : (fun j ↦ (F' j).fold symmDiff ∅ id) =
        fun j ↦ if j ∈ S_img then (F' j).fold symmDiff ∅ id else ∅ := by
      ext j : 1
      by_cases hj : j ∈ S_img
      · simp [hj]
      · have hno : ¬ ∃ i, emb i = j := fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, mem_univ i, hi⟩)
        have h0 : F' j = ∅ := dite_eq_right_iff.mpr fun h' ↦ (hno h').elim
        simp [hj, h0]
    rw [hinner, fold_symmDiff_ite_mem, Finset.univ_inter, Finset.fold_map]
    convert hfold using 2
    ext i : 1; simp [hF']

/-- Zero matchings never admit an odd-even cover. -/
@[simp]
theorem not_isOddLDCBound_zero (r : ℕ) (δ : ℝ) (n : ℕ) : ¬ IsOddLDCBound r δ n 0 := by
  intro h
  obtain ⟨_, _, ⟨i, _⟩, _⟩ := h Fin.elim0 (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
  exact Fin.elim0 i

/-- Over `Fin n` (`1 ≤ n`) with `0 < δ`, `n + 1` matchings always admit an odd-even cover. -/
theorem isOddLDCBound_succ {r : ℕ} {δ : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : 1 ≤ n) :
    IsOddLDCBound r δ n (n + 1) :=
  (isRainbowLDCBound_succ hδ hn).isOddLDCBound

/-- For `0 < δ` and `1 ≤ n`, `oddCoverThreshold r δ n` satisfies `IsOddLDCBound`. -/
theorem isOddLDCBound_oddCoverThreshold {r : ℕ} {δ : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : 1 ≤ n) :
    IsOddLDCBound r δ n (oddCoverThreshold r δ n) := by
  rw [oddCoverThreshold_def]
  exact Nat.sInf_mem (s := {k : ℕ | IsOddLDCBound r δ n k}) ⟨n + 1, isOddLDCBound_succ hδ hn⟩

/-- For `0 < δ` and `1 ≤ n`, `IsOddLDCBound r δ n k` holds if and only if
`oddCoverThreshold r δ n ≤ k`. -/
theorem isOddLDCBound_iff_oddCoverThreshold_le {r : ℕ} {δ : ℝ} {n k : ℕ}
    (hδ : 0 < δ) (hn : 1 ≤ n) :
    IsOddLDCBound r δ n k ↔ oddCoverThreshold r δ n ≤ k :=
  ⟨fun h ↦ Nat.sInf_le h, fun hle ↦ (isOddLDCBound_oddCoverThreshold hδ hn).mono hle⟩

/-- For `0 < δ` and `1 ≤ n`, the odd-even cover threshold is at least `1`. -/
theorem one_le_oddCoverThreshold {r : ℕ} {δ : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : 1 ≤ n) :
    1 ≤ oddCoverThreshold r δ n := by
  by_contra hlt
  have h0 : oddCoverThreshold r δ n = 0 := by omega
  exact not_isOddLDCBound_zero r δ n (h0 ▸ isOddLDCBound_oddCoverThreshold hδ hn)

/-- For `0 < δ` and `1 ≤ n`, the odd-even cover threshold never exceeds the rainbow LDC
threshold: $k_{\mathrm{odd}}^{(r)}(\delta, n) \le k_{\mathrm{rainbow}}^{(r)}(\delta, n)$. -/
theorem oddCoverThreshold_le_rainbowLDCThreshold {r : ℕ} {δ : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hn : 1 ≤ n) :
    oddCoverThreshold r δ n ≤ rainbowLDCThreshold r δ n :=
  Nat.sInf_le (isRainbowLDCBound_rainbowLDCThreshold hδ hn).isOddLDCBound

private lemma not_hasOddEvenCover_singlePair_fin_one :
    ¬ HasOddEvenCover (fun _ : Fin 1 ↦ singlePairHypergraphFin2) := by
  rintro ⟨F, hsub, ⟨i₀, hi₀⟩, hfold⟩
  fin_cases i₀
  have hle : (F 0).card ≤ 1 :=
    (Finset.card_le_card (hsub 0)).trans (by simp [singlePairHypergraphFin2])
  have hpos : 0 < (F 0).card := by
    dsimp at hi₀; rcases hi₀ with ⟨t, ht⟩; omega
  have hcard1 : (F 0).card = 1 := by omega
  have hF0 : F 0 = {{0, 1}} := by
    apply Finset.eq_of_subset_of_card_le (hsub 0)
    change ({({0, 1} : Finset (Fin 2))} : Finset (Finset (Fin 2))).card ≤ (F 0).card
    simp [hcard1]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hfold_eq : Finset.univ.fold symmDiff ∅ (fun i ↦ (F i).fold symmDiff ∅ id) =
      ({0, 1} : Finset (Fin 2)) := by
    rw [huniv, Finset.fold_singleton, hF0, Finset.fold_singleton, id_eq]
    exact (symmDiff_bot _).trans (symmDiff_bot _)
  rw [hfold_eq] at hfold
  revert hfold; decide

/-- **Positive `[Nontrivial]` witness for `HasOddEvenCover`**: there exists a pair of nonempty
`2`-uniform edge matchings on `Fin 2` admitting an odd-even cover. -/
theorem exists_nontrivial_hasOddEvenCover :
    ∃ H : Fin 2 → UniformHypergraph 2 (Fin 2),
      (∀ i, (H i).IsEdgeMatching) ∧ (∀ i, (H i).edges.Nonempty) ∧ HasOddEvenCover H :=
  ⟨fun _ ↦ singlePairHypergraphFin2, fun _ ↦ isEdgeMatching_singlePairHypergraphFin2,
    fun _ ↦ ⟨{0, 1}, Finset.mem_singleton_self _⟩,
    hasRainbowEvenCover_singlePair_fin_two.hasOddEvenCover⟩

/-- **Negative `[Nontrivial]` witness for `HasOddEvenCover`**: there exists a nonempty `2`-uniform
edge matching on `Fin 2` admitting no odd-even cover. -/
theorem exists_nontrivial_not_hasOddEvenCover :
    ∃ H : Fin 1 → UniformHypergraph 2 (Fin 2),
      (∀ i, (H i).IsEdgeMatching) ∧ (∀ i, (H i).edges.Nonempty) ∧ ¬ HasOddEvenCover H :=
  ⟨fun _ ↦ singlePairHypergraphFin2, fun _ ↦ isEdgeMatching_singlePairHypergraphFin2,
    fun _ ↦ ⟨{0, 1}, Finset.mem_singleton_self _⟩, not_hasOddEvenCover_singlePair_fin_one⟩

/-- **Positive `[Nontrivial]` witness for `IsOddLDCBound`**: `k = 3` matchings of density `1 / 2`
on `Fin 2` always admit an odd-even cover. -/
theorem isOddLDCBound_two_half_two_three : IsOddLDCBound 2 (1 / 2) 2 3 :=
  isOddLDCBound_succ (by norm_num) (by decide)

/-- **Negative `[Nontrivial]` witness for `IsOddLDCBound`**: `k = 1` matching of density `1 / 2`
on `Fin 2` does not guarantee an odd-even cover. -/
theorem not_isOddLDCBound_two_half_two_one : ¬ IsOddLDCBound 2 (1 / 2) 2 1 :=
  fun h ↦ not_hasOddEvenCover_singlePair_fin_one
    (h (fun _ ↦ singlePairHypergraphFin2) (fun _ ↦ isEdgeMatching_singlePairHypergraphFin2)
      (fun _ ↦ by simp [singlePairHypergraphFin2]))

end TauCeti

namespace Matrix

/-- **Odd-even cover dimension upper bound for binary linear LDCs**: every `(r, δ)`-locally
decodable binary matrix `M : Matrix ι ρ (ZMod 2)` on a nonempty finite coordinate set `ι` with
`0 < δ` has message dimension strictly less than `TauCeti.oddCoverThreshold r δ (Fintype.card ι)`.
-/
theorem IsLocallyDecodable.card_lt_oddCoverThreshold
    {ι ρ : Type*} [Fintype ι] [Nonempty ι] [Fintype ρ] [DecidableEq ρ]
    {M : Matrix ι ρ (ZMod 2)} {r : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hM : M.IsLocallyDecodable r δ) :
    Fintype.card ρ < TauCeti.oddCoverThreshold r δ (Fintype.card ι) := by
  classical
  by_contra hnot_lt
  have hle : TauCeti.oddCoverThreshold r δ (Fintype.card ι) ≤ Fintype.card ρ :=
    Nat.le_of_not_lt hnot_lt
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hbound : TauCeti.IsOddLDCBound r δ (Fintype.card ι) (Fintype.card ρ) :=
    (TauCeti.isOddLDCBound_iff_oddCoverThreshold_le hδ hn).mpr hle
  obtain ⟨H, hmatch, hcard, hsum⟩ := isLocallyDecodable_zmod_two_iff.mp hM
  let eV : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eρ : Fin (Fintype.card ρ) ≃ ρ := (Fintype.equivFin ρ).symm
  let H' : Fin (Fintype.card ρ) → TauCeti.UniformHypergraph r (Fin (Fintype.card ι)) :=
    fun j ↦ (H (eρ j)).mapEquiv eV
  obtain ⟨F', hsub', ⟨j₀, hj₀_odd⟩, hfold'⟩ := hbound H'
    (fun j ↦ (TauCeti.UniformHypergraph.isEdgeMatching_mapEquiv eV _).mpr (hmatch (eρ j)))
    (fun j ↦ by simpa [H'] using hcard (eρ j))
  let rowFn : Fin (Fintype.card ι) → (ρ → ZMod 2) := fun x ↦ M.row (eV.symm x)
  have hzero : (∑ j : Fin (Fintype.card ρ), ∑ E' ∈ F' j, ∑ x ∈ E', rowFn x) = 0 := by
    have h1 := Finset.sum_fold_symmDiff_zmod2 Finset.univ
      (fun j ↦ (F' j).fold symmDiff ∅ id) rowFn
    rw [hfold', Finset.sum_empty] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Finset.sum_fold_symmDiff_zmod2 (F' j) id rowFn).symm
  have hedge_sum : ∀ (j : Fin (Fintype.card ρ)), ∀ E' ∈ F' j,
      (∑ x ∈ E', rowFn x) = Pi.single (eρ j) (1 : ZMod 2) := by
    intro j E' hE'
    have hmem : E'.map eV.symm.toEmbedding ∈ (H (eρ j)).edges :=
      TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff.mp (hsub' j hE')
    have hmap : ∑ a ∈ E'.map eV.symm.toEmbedding, M.row a = ∑ x ∈ E', rowFn x :=
      Finset.sum_map E' eV.symm.toEmbedding M.row
    exact hmap.symm.trans (hsum (eρ j) _ hmem).symm
  have hsingle_sum : (∑ j : Fin (Fintype.card ρ),
      ((F' j).card : ZMod 2) • (Pi.single (eρ j) 1 : ρ → ZMod 2)) = 0 := by
    rw [← hzero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (hedge_sum j), Finset.sum_const, Nat.cast_smul_eq_nsmul (ZMod 2)]
  have hat := congrFun hsingle_sum (eρ j₀)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Pi.zero_apply,
    eρ.injective.eq_iff] at hat
  have hcard_zero : ((F' j₀).card : ZMod 2) = 0 := by simpa using hat
  rcases hj₀_odd with ⟨m, hm⟩
  have hcard_one : ((F' j₀).card : ZMod 2) = 1 := by
    rw [hm]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  exact zero_ne_one (hcard_zero.symm.trans hcard_one)

/-- **Rainbow even-cover dimension upper bound for binary linear LDCs**: every `(r, δ)`-locally
decodable binary matrix `M : Matrix ι ρ (ZMod 2)` on a nonempty finite coordinate set `ι` with
`0 < δ` has message dimension strictly less than
`TauCeti.rainbowLDCThreshold r δ (Fintype.card ι)`. -/
theorem IsLocallyDecodable.card_lt_rainbowLDCThreshold
    {ι ρ : Type*} [Fintype ι] [Nonempty ι] [Fintype ρ] [DecidableEq ρ]
    {M : Matrix ι ρ (ZMod 2)} {r : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hM : M.IsLocallyDecodable r δ) :
    Fintype.card ρ < TauCeti.rainbowLDCThreshold r δ (Fintype.card ι) :=
  (hM.card_lt_oddCoverThreshold hδ).trans_le
    (TauCeti.oddCoverThreshold_le_rainbowLDCThreshold hδ Fintype.card_pos)

end Matrix

/-! ### 4. Two-Query Hypercube Lower Bound and ABSZZ Upper Bound -/

namespace TauCeti

/-- **Hypercube lower bound on `oddCoverThreshold 2 (1 / 2) (2 ^ d)`**: the coordinate matrix
`M : Matrix (Fin d → Bool) (Fin d) (ZMod 2)` (`M u j = 1` iff `u j = true`) is `(2, 1 / 2)`-locally
decodable via the `d` coordinate-direction hypercube matchings, so
`d < oddCoverThreshold 2 (1 / 2) (2 ^ d)` for every `d : ℕ`. -/
theorem lt_oddCoverThreshold_two_hypercube (d : ℕ) :
    d < oddCoverThreshold 2 (1 / 2) (2 ^ d) := by
  classical
  let M : Matrix (Fin d → Bool) (Fin d) (ZMod 2) :=
    Matrix.of fun u j ↦ if u j = true then 1 else 0
  have hM : M.IsLocallyDecodable 2 (1 / 2) := by
    rw [Matrix.isLocallyDecodable_zmod_two_iff]
    let base : Fin d → Finset (Fin d → Bool) :=
      fun j ↦ Finset.univ.filter fun x ↦ x j = false
    let pairOf : Fin d → (Fin d → Bool) → Finset (Fin d → Bool) :=
      fun j x ↦ {x, Function.update x j true}
    have hcard_pair : ∀ (j : Fin d), ∀ x ∈ base j, (pairOf j x).card = 2 := by
      intro j x hx
      refine Finset.card_pair fun heq ↦ ?_
      have hxj : x j = false := (Finset.mem_filter.mp hx).2
      have hup : (Function.update x j true) j = true := Function.update_self j true x
      exact Bool.false_ne_true (hxj ▸ heq ▸ hup)
    let H : Fin d → UniformHypergraph 2 (Fin d → Bool) := fun j ↦
      { edges := (base j).image (pairOf j)
        edge_card := fun E hE ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hE
          exact hcard_pair j x hx }
    have hinj : ∀ j : Fin d, Set.InjOn (pairOf j) (base j) := by
      intro j x₁ hx₁ x₂ _ heq
      have hx₁_mem : x₁ ∈ pairOf j x₂ := heq ▸ Finset.mem_insert_self x₁ _
      rcases Finset.mem_insert.mp hx₁_mem with rfl | hmem
      · rfl
      · have h1 : x₁ j = false := (Finset.mem_filter.mp hx₁).2
        have h2 : x₁ j = true := by
          rw [Finset.mem_singleton.mp hmem, Function.update_self]
        exact absurd (h1.symm.trans h2) Bool.false_ne_true
    refine ⟨H, fun j ↦ ?_, fun j ↦ ?_, fun j E hE ↦ ?_⟩
    · rw [UniformHypergraph.isEdgeMatching_iff]
      intro e₁ he₁ e₂ he₂ hne
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp he₂
      have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg (pairOf j) h)
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hx_ne ?_
      have hrec : ∀ x ∈ base j, z ∈ pairOf j x → x = Function.update z j false := by
        intro x hx hz
        have hxj : x j = false := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_insert.mp hz with rfl | hsingle
        · ext i; by_cases hij : i = j <;> simp [hij, hxj]
        · rw [Finset.mem_singleton.mp hsingle]
          ext i; by_cases hij : i = j <;> simp [hij, hxj]
      exact (hrec x₁ hx₁ hz₁).trans (hrec x₂ hx₂ hz₂).symm
    · have hcard_edges : (H j).edges.card = (base j).card := Finset.card_image_of_injOn (hinj j)
      let comp : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦ ¬ (x j = false)
      have hsum_card : (base j).card + comp.card = Fintype.card (Fin d → Bool) := by
        simpa [base, comp] using
          (Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun x : Fin d → Bool ↦ x j = false))
      have hbij : (base j).card = comp.card := by
        refine Finset.card_bij (fun x _ ↦ Function.update x j true) ?_ ?_ ?_
        · intro x _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          ext i
          by_cases hij : i = j
          · subst hij
            exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
          · simpa [hij] using congrFun heq i
        · intro y hy
          have hyj : y j = true := by
            have hnf := (Finset.mem_filter.mp hy).2
            cases h : y j <;> simp_all
          refine ⟨Function.update y j false,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
          ext i; by_cases hij : i = j <;> simp [hij, hyj]
      have hcard_cube : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
      have h2 : 2 * (H j).edges.card = Fintype.card (Fin d → Bool) := by omega
      have hreal : (2 : ℝ) * ((H j).edges.card : ℝ) = (Fintype.card (Fin d → Bool) : ℝ) := by
        exact_mod_cast h2
      linarith
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hE
      have hxj : x j = false := (Finset.mem_filter.mp hx).2
      have hne : x ≠ Function.update x j true := fun heq ↦ by
        have hup : (Function.update x j true) j = true := Function.update_self j true x
        exact Bool.false_ne_true (hxj ▸ heq ▸ hup)
      ext i
      rw [Finset.sum_apply i (pairOf j x) (fun a ↦ M a), Finset.sum_pair hne]
      by_cases hij : i = j
      · subst hij; simp [M, hxj]
      · cases hxi : x i <;> simp [M, hij, hxi]; rfl
  have hlt := hM.card_lt_oddCoverThreshold (by norm_num)
  simpa using hlt

/-- **Hypercube lower bound on `rainbowLDCThreshold 2 (1 / 2) (2 ^ d)`**: the `d` direction
matchings of the `d`-dimensional hypercube have density `1 / 2` on `2 ^ d` vertices and admit no
rainbow even cover, so `d < rainbowLDCThreshold 2 (1 / 2) (2 ^ d)` for every `d : ℕ`. -/
theorem lt_rainbowLDCThreshold_two_hypercube (d : ℕ) :
    d < rainbowLDCThreshold 2 (1 / 2) (2 ^ d) :=
  (lt_oddCoverThreshold_two_hypercube d).trans_le
    (oddCoverThreshold_le_rainbowLDCThreshold (by norm_num) Nat.one_le_two_pow)

/-- **Two-query rainbow LDC upper bound via Alon–Bucić–Sauermann–Zakharov–Zamir**: there exists an
absolute constant `C₀ > 0` such that for all `n ≥ 3` and `0 < δ < 1`,
`rainbowLDCThreshold 2 δ n ≤ C₀ * δ⁻¹ * log n * log (log n)`. -/
theorem exists_rainbowLDCThreshold_two_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {n : ℕ}, 3 ≤ n →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 →
          (rainbowLDCThreshold 2 δ n : ℝ) ≤
            C₀ * δ⁻¹ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  obtain ⟨c₀, hc₀, habszz⟩ := SimpleGraph.exists_abszz_rainbow_even_cover
  have hexp_lt_three : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog3_gt_one : 1 < Real.log (3 : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (by positivity) hexp_lt_three
  have hloglog3_pos : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hlog3_gt_one
  let m₃ : ℝ := Real.log (3 : ℝ) * Real.log (Real.log (3 : ℝ))
  have hm₃_pos : 0 < m₃ := mul_pos (by linarith) hloglog3_pos
  refine ⟨(1 + m₃⁻¹) * c₀, by positivity, fun {n} hn3 {δ} hδ0 hδ1 ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlogn : Real.log (3 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_real
  have hloglogn : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith) hlogn
  have hδinv_ge_one : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1.le
  let X : ℝ := c₀ * δ⁻¹ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
  have hm₃_le_m : m₃ ≤ Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
    mul_le_mul hlogn hloglogn hloglog3_pos.le (by linarith)
  have hm₃_le_X : m₃ ≤ X := by
    have h1 : 1 * m₃ ≤ (c₀ * δ⁻¹) * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
      mul_le_mul (by nlinarith) hm₃_le_m hm₃_pos.le (by positivity)
    simpa [X, mul_assoc] using h1
  let k : ℕ := ⌈X⌉₊
  have hbound : IsRainbowLDCBound 2 δ n k := by
    intro H hmatch hcard
    have hsum : c₀ * (Fintype.card (Fin n) : ℝ) * Real.log (Fintype.card (Fin n) : ℝ) *
        Real.log (Real.log (Fintype.card (Fin n) : ℝ)) ≤
        ∑ i : Fin k, ((H i).edges.card : ℝ) := by
      simp only [Fintype.card_fin]
      calc c₀ * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
          = X * (δ * (n : ℝ)) := by
            dsimp only [X]
            have hcancel : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ0.ne'
            linear_combination
              -(c₀ * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) * hcancel
        _ ≤ (k : ℝ) * (δ * (n : ℝ)) := by gcongr; exact Nat.le_ceil X
        _ = ∑ _i : Fin k, δ * (n : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ i : Fin k, ((H i).edges.card : ℝ) := Finset.sum_le_sum fun i _ ↦ hcard i
    obtain ⟨S, e, hS2, hmem, hfold⟩ :=
      habszz (by simpa using hn3) (fun i ↦ (H i).edges)
        (fun i E hE ↦ (H i).edge_card E hE)
        (fun i ↦ (UniformHypergraph.isEdgeMatching_def (H i)) ▸ hmatch i) hsum
    exact ⟨S, e, Finset.card_pos.mp (by omega), hmem, hfold⟩
  have hth_le : (rainbowLDCThreshold 2 δ n : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (isRainbowLDCBound_iff_rainbowLDCThreshold_le hδ0 hn1).mp hbound
  have hk_lt : (k : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (le_trans hm₃_pos.le hm₃_le_X)).le
  have hone_le : 1 ≤ m₃⁻¹ * X := by
    rwa [← div_eq_inv_mul, one_le_div hm₃_pos]
  calc (rainbowLDCThreshold 2 δ n : ℝ)
      ≤ X + 1 := hth_le.trans hk_lt
    _ ≤ X + m₃⁻¹ * X := by linarith
    _ = ((1 + m₃⁻¹) * c₀) * δ⁻¹ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      dsimp only [X]; ring

/-- At block length `n = 2` with `0 < C₀` and `0 < δ`, the unguarded `log 2 * log (log 2)` upper
bound fails because `1 ≤ rainbowLDCThreshold 2 δ 2` while `Real.log (Real.log 2) < 0`. -/
theorem not_rainbowLDCThreshold_two_le_at_two {C₀ δ : ℝ} (hC₀ : 0 < C₀) (hδ : 0 < δ) :
    ¬ ((rainbowLDCThreshold 2 δ 2 : ℝ) ≤
      C₀ * δ⁻¹ * Real.log (2 : ℝ) * Real.log (Real.log (2 : ℝ))) := by
  intro hle
  have h1 : (1 : ℝ) ≤ (rainbowLDCThreshold 2 δ 2 : ℝ) := by
    exact_mod_cast one_le_rainbowLDCThreshold hδ (by decide : 1 ≤ 2)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log (2 : ℝ) < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.exp_one_gt_d9])
  have hloglog2_neg : Real.log (Real.log (2 : ℝ)) < 0 :=
    Real.log_neg hlog2_pos hlog2_lt_one
  have hneg : C₀ * δ⁻¹ * Real.log (2 : ℝ) * Real.log (Real.log (2 : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hloglog2_neg
  linarith

/-- **Boundary `n = 2` counterexample for the two-query rainbow LDC upper bound**: there exist
`n ≥ 2` and `δ ∈ (0, 1)` such that for every positive constant `C₀ > 0`,
`rainbowLDCThreshold 2 δ n` strictly exceeds `C₀ * δ⁻¹ * log n * log (log n)`. -/
theorem exists_counterexample_rainbowLDCThreshold_two_at_two :
    ∃ (n : ℕ) (δ : ℝ),
      2 ≤ n ∧ 0 < δ ∧ δ < 1 ∧
      ∀ C₀ : ℝ, 0 < C₀ →
        ¬ ((rainbowLDCThreshold 2 δ n : ℝ) ≤
          C₀ * δ⁻¹ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  ⟨2, 1 / 2, le_rfl, by norm_num, by norm_num, fun _ hC₀ ↦
    not_rainbowLDCThreshold_two_le_at_two hC₀ (by norm_num)⟩

end TauCeti

/-! ### 5. General Reduction from `r`-LCCs to `(r - 1)`-Rainbow LDC Bounds -/

private lemma sum_pow_range_le_pow {n : ℕ} (hn : 2 ≤ n) :
    ∀ B : ℕ, ∑ j ∈ Finset.range B, n ^ j ≤ n ^ B
  | 0 => by simp
  | B + 1 => by
    rw [Finset.sum_range_succ]
    calc (∑ j ∈ Finset.range B, n ^ j) + n ^ B
        ≤ n ^ B + n ^ B := Nat.add_le_add_right (sum_pow_range_le_pow hn B) (n ^ B)
      _ = 2 * n ^ B := (two_mul _).symm
      _ ≤ n * n ^ B := Nat.mul_le_mul_right (n ^ B) hn
      _ = n ^ (B + 1) := by ring

namespace TauCeti
namespace LinearCode

/-- Every `r`-uniform edge matching `H` on a finite vertex type `ι` satisfies
`r * H.edges.card ≤ Fintype.card ι`. -/
theorem card_edges_mul_le_card_of_isEdgeMatching {ι : Type*} [Fintype ι] {r : ℕ}
    {H : UniformHypergraph r ι} (hmatch : H.IsEdgeMatching) :
    r * H.edges.card ≤ Fintype.card ι := by
  classical
  calc r * H.edges.card
      = ∑ _E ∈ H.edges, r := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ E ∈ H.edges, E.card :=
        Finset.sum_congr rfl fun E hE ↦ (H.edge_card E hE).symm
    _ = (H.edges.biUnion id).card :=
        (Finset.card_biUnion ((UniformHypergraph.isEdgeMatching_def H) ▸ hmatch)).symm
    _ ≤ Fintype.card ι := Finset.card_le_univ _

/-- Every binary linear `(r, δ)`-locally correctable code on a nonempty finite coordinate type `ι`
satisfies `(r : ℝ) * δ ≤ 1`. -/
theorem IsLocallyCorrectable.mul_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {C : LinearCode (ZMod 2) ι} {r : ℕ} {δ : ℝ}
    (hC : C.IsLocallyCorrectable r δ) : (r : ℝ) * δ ≤ 1 := by
  obtain ⟨_, _, -, hLCC⟩ := isLocallyCorrectable_iff.mp hC
  obtain ⟨H, hmatch, hcard, -⟩ := Matrix.isLocallyCorrectableMatrix_iff.mp hLCC
  let i₀ : ι := Classical.arbitrary ι
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (r : ℝ) * ((H i₀).edges.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast card_edges_mul_le_card_of_isEdgeMatching (hmatch i₀)
  have h2 : ((r : ℝ) * δ) * (Fintype.card ι : ℝ) ≤ 1 * (Fintype.card ι : ℝ) := calc
    ((r : ℝ) * δ) * (Fintype.card ι : ℝ)
        = (r : ℝ) * (δ * (Fintype.card ι : ℝ)) := by ring
      _ ≤ (r : ℝ) * ((H i₀).edges.card : ℝ) := by gcongr; exact hcard i₀
      _ ≤ 1 * (Fintype.card ι : ℝ) := by linarith
  exact le_of_mul_le_mul_right h2 hn_pos

private lemma shift_set_card_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {k r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (M : Matrix ι (Fin k) (ZMod 2))
    (H : ι → UniformHypergraph r ι)
    (hmatch : ∀ i, (H i).IsEdgeMatching)
    (hcard : ∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ))
    (hsum : ∀ i, ∀ E ∈ (H i).edges, M i = ∑ a ∈ E, M a)
    (T W : Finset ι)
    (hTK : rainbowLDCThreshold (r - 1) (δ / 2) (Fintype.card ι) ≤ T.card)
    (hW : ∀ j : ι, j ∈ W ↔
      ∃ T' : Multiset ι, j ∈ T' ∧ T'.card ≤ T.card ∧
        (T'.map M.row).sum = ∑ t ∈ T, M.row t) :
    (δ / 2) * (Fintype.card ι : ℝ) ≤ (W.card : ℝ) := by
  classical
  by_contra hnot_le
  have hlt : (W.card : ℝ) < (δ / 2) * (Fintype.card ι : ℝ) := lt_of_not_ge hnot_le
  let i₀ : ι := Classical.arbitrary ι
  let headOf : Finset ι → ι := fun E ↦ if h : E.Nonempty then h.choose else i₀
  let tailOf : Finset ι → Finset ι := fun E ↦ E.erase (headOf E)
  have hhead_mem : ∀ (t : ι), ∀ E ∈ (H t).edges, headOf E ∈ E := by
    intro t E hE
    have hne : E.Nonempty := Finset.card_pos.mp (by have := (H t).edge_card E hE; omega)
    have heq : headOf E = hne.choose := dite_eq_left_of_eq_true (eq_true hne)
    rw [heq]; exact hne.choose_spec
  have htail_card : ∀ (t : ι), ∀ E ∈ (H t).edges, (tailOf E).card = r - 1 := by
    intro t E hE
    rw [Finset.card_erase_of_mem (hhead_mem t E hE), (H t).edge_card E hE]
  have hinj_head : ∀ t : ι, Set.InjOn headOf ((H t).edges : Set (Finset ι)) := by
    intro t E₁ hE₁ E₂ hE₂ heq
    by_contra hne
    have hdisj := UniformHypergraph.isEdgeMatching_iff.mp (hmatch t) hE₁ hE₂ hne
    exact Finset.disjoint_left.mp hdisj (hhead_mem t E₁ hE₁) (heq ▸ hhead_mem t E₂ hE₂)
  have hinj_tail : ∀ t : ι, Set.InjOn tailOf ((H t).edges : Set (Finset ι)) := by
    intro t E₁ hE₁ E₂ hE₂ heq
    by_contra hne
    have hne_tail : (tailOf E₁).Nonempty :=
      Finset.card_pos.mp (by rw [htail_card t E₁ hE₁]; omega)
    obtain ⟨x, hx⟩ := hne_tail
    have hx₁ : x ∈ E₁ := Finset.erase_subset _ _ hx
    have hx₂ : x ∈ E₂ := Finset.erase_subset _ _ (heq ▸ hx)
    exact Finset.disjoint_left.mp
      (UniformHypergraph.isEdgeMatching_iff.mp (hmatch t) hE₁ hE₂ hne) hx₁ hx₂
  let F_good : ι → Finset (Finset ι) := fun t ↦ (H t).edges.filter fun E ↦ headOf E ∉ W
  let G : ↥T → UniformHypergraph (r - 1) ι := fun t ↦
    { edges := (F_good t.1).image tailOf
      edge_card := fun e he ↦ by
        obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp he
        exact htail_card t.1 E (Finset.mem_filter.mp hE).1 }
  have hG_match : ∀ t : ↥T, (G t).IsEdgeMatching := by
    intro t; rw [UniformHypergraph.isEdgeMatching_iff]
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨E₂, hE₂, rfl⟩ := Finset.mem_image.mp he₂
    have hneE : E₁ ≠ E₂ := fun h ↦ hne (congrArg tailOf h)
    exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      (UniformHypergraph.isEdgeMatching_iff.mp (hmatch t.1)
        (Finset.mem_filter.mp hE₁).1 (Finset.mem_filter.mp hE₂).1 hneE)
  have hG_card : ∀ t : ↥T, (δ / 2) * (Fintype.card ι : ℝ) ≤ ((G t).edges.card : ℝ) := by
    intro t
    have himg : (G t).edges.card = (F_good t.1).card :=
      Finset.card_image_of_injOn
        ((hinj_tail t.1).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    let F_bad : Finset (Finset ι) := (H t.1).edges.filter fun E ↦ ¬ (headOf E ∉ W)
    have hpart : (F_good t.1).card + F_bad.card = (H t.1).edges.card :=
      Finset.card_filter_add_card_filter_not _
    have hbad_le : F_bad.card ≤ W.card := by
      refine Finset.card_le_card_of_injOn headOf (fun E hE ↦ ?_)
        ((hinj_head t.1).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      exact not_not.mp (Finset.mem_filter.mp hE).2
    have hpart_real : ((F_good t.1).card : ℝ) + (F_bad.card : ℝ) = ((H t.1).edges.card : ℝ) := by
      exact_mod_cast hpart
    have hbad_real : (F_bad.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hbad_le
    rw [himg]; linarith [hcard t.1]
  have hcov : HasRainbowEvenCover G :=
    hasRainbowEvenCover_of_rainbowLDCThreshold_le (half_pos hδ) (by simpa using hTK)
      G hG_match hG_card
  obtain ⟨S_sub, e_sub, hS_ne, hmem_sub, hfold_sub⟩ := hcov
  let valEmb : ↥T ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset ι := S_sub.map valEmb
  have hST : S ⊆ T := by
    intro x hx; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
  have hexE : ∀ t : ↥T, t ∈ S_sub → ∃ E ∈ F_good t.1, tailOf E = e_sub t :=
    fun t ht ↦ Finset.mem_image.mp (hmem_sub t ht)
  let E_sub : ↥T → Finset ι := fun t ↦ if ht : t ∈ S_sub then (hexE t ht).choose else ∅
  have hE_good : ∀ t ∈ S_sub, E_sub t ∈ F_good t.1 := fun t ht ↦ by
    have heq : E_sub t = (hexE t ht).choose := dite_eq_left_of_eq_true (eq_true ht)
    rw [heq]; exact (hexE t ht).choose_spec.1
  have hE_tail : ∀ t ∈ S_sub, tailOf (E_sub t) = e_sub t := fun t ht ↦ by
    have heq : E_sub t = (hexE t ht).choose := dite_eq_left_of_eq_true (eq_true ht)
    rw [heq]; exact (hexE t ht).choose_spec.2
  let T₀ : Finset ι := T \ S
  let T' : Multiset ι := T₀.val + S_sub.val.map (fun t ↦ headOf (E_sub t))
  have hT'_card : T'.card ≤ T.card := by
    have hcard_S : S.card = S_sub.card := Finset.card_map valEmb
    have hcard_T₀ : T₀.card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hST
    simp only [T', Multiset.card_add, Multiset.card_map, Finset.card_val]
    omega
  have hT'_sum : (T'.map M.row).sum = ∑ t ∈ T, M.row t := by
    have hsplit_T : ∑ t ∈ T, M.row t = (∑ t ∈ T₀, M.row t) + ∑ t ∈ S, M.row t := by
      rw [← Finset.sum_union (Finset.sdiff_disjoint), Finset.sdiff_union_of_subset hST]
    have hS_sum : ∑ t ∈ S, M.row t = ∑ u ∈ S_sub, M.row u.1 := Finset.sum_map S_sub valEmb M.row
    have htail_zero : ∑ u ∈ S_sub, ∑ x ∈ e_sub u, M.row x = 0 := by
      rw [← Finset.sum_fold_symmDiff_zmod2 S_sub e_sub M.row, hfold_sub, Finset.sum_empty]
    have hexpand : ∑ u ∈ S_sub, M.row u.1 = ∑ u ∈ S_sub, M.row (headOf (E_sub u)) := by
      calc ∑ u ∈ S_sub, M.row u.1
          = ∑ u ∈ S_sub, (M.row (headOf (E_sub u)) + ∑ x ∈ e_sub u, M.row x) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hEg := hE_good u hu
            have hEh : E_sub u ∈ (H u.1).edges := (Finset.mem_filter.mp hEg).1
            have hrow : M.row u.1 = ∑ x ∈ E_sub u, M.row x := hsum u.1 (E_sub u) hEh
            have hins : E_sub u = insert (headOf (E_sub u)) (tailOf (E_sub u)) :=
              (Finset.insert_erase (hhead_mem u.1 (E_sub u) hEh)).symm
            rw [hrow]
            conv_lhs => rw [hins]
            rw [Finset.sum_insert (Finset.notMem_erase _ _),
              show (E_sub u).erase (headOf (E_sub u)) = e_sub u from hE_tail u hu]
        _ = (∑ u ∈ S_sub, M.row (headOf (E_sub u))) + ∑ u ∈ S_sub, ∑ x ∈ e_sub u, M.row x :=
            Finset.sum_add_distrib
        _ = ∑ u ∈ S_sub, M.row (headOf (E_sub u)) := by rw [htail_zero, add_zero]
    rw [hsplit_T, hS_sum, hexpand]
    simp [T', Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  obtain ⟨u₀, hu₀⟩ := hS_ne
  let a₀ : ι := headOf (E_sub u₀)
  have ha₀_notW : a₀ ∉ W := (Finset.mem_filter.mp (hE_good u₀ hu₀)).2
  have ha₀_mem : a₀ ∈ T' :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨u₀, hu₀, rfl⟩))
  exact ha₀_notW ((hW a₀).mpr ⟨T', ha₀_mem, hT'_card, hT'_sum⟩)

private lemma exists_disjoint_slices_of_mul_le
    {ι : Type*} {p K : ℕ} {I : Finset ι} (hge : p * K ≤ I.card) :
    ∃ T : Fin p → Finset ι,
      (∀ ℓ, T ℓ ⊆ I) ∧
      (∀ ℓ, (T ℓ).card = K) ∧
      (Set.univ : Set (Fin p)).PairwiseDisjoint T := by
  let eI : Fin I.card ≃ ↥I := I.equivFin.symm
  have hidx_lt : ∀ (ℓ : Fin p) (s : Fin K), ℓ.val * K + s.val < I.card := fun ℓ s ↦ by
    have h1 : (ℓ.val + 1) * K ≤ p * K := Nat.mul_le_mul_right K ℓ.isLt
    have h2 : ℓ.val * K + s.val < (ℓ.val + 1) * K := by rw [Nat.add_mul, one_mul]; omega
    omega
  have hidx_inj : ∀ (ℓ₁ : Fin p) (s₁ : Fin K) (ℓ₂ : Fin p) (s₂ : Fin K),
      ℓ₁.val * K + s₁.val = ℓ₂.val * K + s₂.val → ℓ₁ = ℓ₂ ∧ s₁ = s₂ := by
    intro ℓ₁ s₁ ℓ₂ s₂ heq
    have hℓ : ℓ₁.val = ℓ₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hle : (ℓ₁.val + 1) * K ≤ ℓ₂.val * K := Nat.mul_le_mul_right K h12
        rw [Nat.add_mul, one_mul] at hle; omega
      · have hle : (ℓ₂.val + 1) * K ≤ ℓ₁.val * K := Nat.mul_le_mul_right K h21
        rw [Nat.add_mul, one_mul] at hle; omega
    rw [hℓ] at heq
    exact ⟨Fin.ext hℓ, Fin.ext (Nat.add_left_cancel heq)⟩
  let sliceEmb : Fin p → Fin K ↪ ι := fun ℓ ↦
    { toFun := fun s ↦ (eI ⟨ℓ.val * K + s.val, hidx_lt ℓ s⟩).1
      inj' := fun s₁ s₂ heq ↦ by
        have hsub := eI.injective (Subtype.ext heq)
        exact (hidx_inj ℓ s₁ ℓ s₂ (Fin.mk.inj hsub)).2 }
  refine ⟨fun ℓ ↦ Finset.univ.map (sliceEmb ℓ), fun ℓ x hx ↦ ?_, fun ℓ ↦ by simp,
    fun ℓ₁ _ ℓ₂ _ hne ↦ ?_⟩
  · obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hx
    exact (eI _).2
  · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨s₂, _, heq⟩ := Finset.mem_map.mp hx₂
    have hsub := eI.injective (Subtype.ext heq)
    exact (hidx_inj ℓ₂ s₂ ℓ₁ s₁ (Fin.mk.inj hsub)).1.symm

private lemma exists_smaller_compressed_row_sum_step {ι : Type*} [Fintype ι] [Nonempty ι]
    {k r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (M : Matrix ι (Fin k) (ZMod 2))
    (H : ι → UniformHypergraph r ι)
    (hmatch : ∀ i, (H i).IsEdgeMatching)
    (hcard : ∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ))
    (hsum : ∀ i, ∀ E ∈ (H i).edges, M i = ∑ a ∈ E, M a)
    {I : Finset ι}
    (hge : ⌈4 / δ⌉₊ * rainbowLDCThreshold (r - 1) (δ / 2) (Fintype.card ι) ≤ I.card) :
    ∃ I_new : Finset ι, I_new.card < I.card ∧ ∑ i ∈ I_new, M.row i = ∑ i ∈ I, M.row i := by
  classical
  let p : ℕ := ⌈4 / δ⌉₊
  let K : ℕ := rainbowLDCThreshold (r - 1) (δ / 2) (Fintype.card ι)
  change p * K ≤ I.card at hge
  have hp2 : 2 ≤ p := by
    have hrδ : (r : ℝ) * δ ≤ 1 := by
      let i₀ : ι := Classical.arbitrary ι
      have hbi := card_edges_mul_le_card_of_isEdgeMatching (hmatch i₀)
      have hbi_r : (r : ℝ) * ((H i₀).edges.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hbi
      have hc0 := hcard i₀
      have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      nlinarith
    have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h4 : (2 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ]; nlinarith
    exact Nat.ceil_mono h4 |>.trans' (by norm_num)
  obtain ⟨T, hT_sub, hT_card, hT_disj⟩ := exists_disjoint_slices_of_mul_le hge
  let W : Fin p → Finset ι := fun ℓ ↦
    Finset.univ.filter fun j : ι ↦
      ∃ T' : Multiset ι, j ∈ T' ∧ T'.card ≤ (T ℓ).card ∧
        (T'.map M.row).sum = ∑ t ∈ T ℓ, M.row t
  have hW_card : ∀ ℓ : Fin p, (δ / 2) * (Fintype.card ι : ℝ) ≤ ((W ℓ).card : ℝ) := fun ℓ ↦
    shift_set_card_ge hr hδ M H hmatch hcard hsum (T ℓ) (W ℓ)
      (by rw [hT_card ℓ]) (fun j ↦ by simp [W])
  have hW_sum_gt : Fintype.card ι < ∑ ℓ : Fin p, (W ℓ).card := by
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hp_ge : 4 / δ ≤ (p : ℝ) := Nat.le_ceil (4 / δ)
    have hreal : (Fintype.card ι : ℝ) < ∑ ℓ : Fin p, ((W ℓ).card : ℝ) := calc
      (Fintype.card ι : ℝ)
          < 2 * (Fintype.card ι : ℝ) := by linarith
        _ = (4 / δ) * ((δ / 2) * (Fintype.card ι : ℝ)) := by field_simp; ring
        _ ≤ (p : ℝ) * ((δ / 2) * (Fintype.card ι : ℝ)) := by gcongr
        _ = ∑ _ℓ : Fin p, (δ / 2) * (Fintype.card ι : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ ℓ : Fin p, ((W ℓ).card : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ hW_card ℓ
    exact_mod_cast hreal
  have hnot_disj : ∃ ℓ₁ ℓ₂ : Fin p, ℓ₁ ≠ ℓ₂ ∧ ¬ Disjoint (W ℓ₁) (W ℓ₂) := by
    by_contra hall
    push Not at hall
    have hdisj : ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint W :=
      fun ℓ₁ _ ℓ₂ _ hne ↦ hall ℓ₁ ℓ₂ hne
    have hle : ∑ ℓ : Fin p, (W ℓ).card ≤ Fintype.card ι := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_univ _
    omega
  obtain ⟨ℓ₁, ℓ₂, hℓ_ne, hnot_d⟩ := hnot_disj
  obtain ⟨j, hj₁, hj₂⟩ := Finset.not_disjoint_iff.mp hnot_d
  obtain ⟨T₁', hjT₁, hcard₁, hsum₁⟩ := (Finset.mem_filter.mp hj₁).2
  obtain ⟨T₂', hjT₂, hcard₂, hsum₂⟩ := (Finset.mem_filter.mp hj₂).2
  let U₁ : Multiset ι := T₁'.erase j
  let U₂ : Multiset ι := T₂'.erase j
  have hU₁_card : U₁.card + 1 = T₁'.card := Multiset.card_erase_add_one hjT₁
  have hU₂_card : U₂.card + 1 = T₂'.card := Multiset.card_erase_add_one hjT₂
  have hU₁_sum : M.row j + (U₁.map M.row).sum = (T₁'.map M.row).sum := by
    conv_rhs => rw [← Multiset.cons_erase hjT₁, Multiset.map_cons, Multiset.sum_cons]
  have hU₂_sum : M.row j + (U₂.map M.row).sum = (T₂'.map M.row).sum := by
    conv_rhs => rw [← Multiset.cons_erase hjT₂, Multiset.map_cons, Multiset.sum_cons]
  let RestIdx : Finset (Fin p) := (Finset.univ.erase ℓ₁).erase ℓ₂
  let U_all : Finset ι := Finset.univ.biUnion T
  let R_rem : Finset ι := I \ U_all
  have hU_all_sub : U_all ⊆ I := Finset.biUnion_subset.mpr fun ℓ _ ↦ hT_sub ℓ
  have hU_all_card : U_all.card = p * K := by
    rw [Finset.card_biUnion (by simpa using hT_disj)]
    simp [hT_card]
  let S_mult : Multiset ι :=
    U₁ + U₂ + RestIdx.val.bind (fun ℓ ↦ (T ℓ).val) + R_rem.val
  have hRest_card : (RestIdx.val.bind (fun ℓ ↦ (T ℓ).val)).card = (p - 2) * K := by
    have hℓ₁_ne : ℓ₁ ∈ Finset.univ.erase ℓ₂ :=
      Finset.mem_erase.mpr ⟨hℓ_ne, Finset.mem_univ ℓ₁⟩
    have hRest_eq : RestIdx = (Finset.univ.erase ℓ₂).erase ℓ₁ := by
      ext x; simp [RestIdx, and_comm]
    have hrc : RestIdx.card = p - 2 := by
      rw [hRest_eq, Finset.card_erase_of_mem hℓ₁_ne, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hbind : (RestIdx.val.bind (fun ℓ ↦ (T ℓ).val)).card = ∑ ℓ ∈ RestIdx, (T ℓ).card := by
      rw [Multiset.card_bind]; rfl
    rw [hbind]; simp [hT_card, hrc]
  have hS_card_lt : S_mult.card < I.card := by
    have hR_card : R_rem.card + U_all.card = I.card :=
      Finset.card_sdiff_add_card_eq_card hU_all_sub
    have h1 : T₁'.card ≤ K := hcard₁.trans_eq (hT_card ℓ₁)
    have h2 : T₂'.card ≤ K := hcard₂.trans_eq (hT_card ℓ₂)
    have hpK : (p - 2) * K + 2 * K = p * K := by
      have hsub : p - 2 + 2 = p := Nat.sub_add_cancel hp2
      calc (p - 2) * K + 2 * K = (p - 2 + 2) * K := (Nat.add_mul _ _ _).symm
        _ = p * K := by rw [hsub]
    simp only [S_mult, Multiset.card_add, hRest_card, Finset.card_val]
    omega
  have hS_sum : (S_mult.map M.row).sum = ∑ i ∈ I, M.row i := by
    have hI_split : ∑ i ∈ I, M.row i = (∑ i ∈ U_all, M.row i) + ∑ i ∈ R_rem, M.row i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hU_all_sub]
    have hU_split : ∑ i ∈ U_all, M.row i = ∑ ℓ : Fin p, ∑ i ∈ T ℓ, M.row i :=
      Finset.sum_biUnion (by simpa using hT_disj)
    have hℓ₂_mem : ℓ₂ ∈ Finset.univ.erase ℓ₁ :=
      Finset.mem_erase.mpr ⟨hℓ_ne.symm, Finset.mem_univ ℓ₂⟩
    have hp_split : ∑ ℓ : Fin p, ∑ i ∈ T ℓ, M.row i =
        (∑ i ∈ T ℓ₁, M.row i) + ((∑ i ∈ T ℓ₂, M.row i) +
          ∑ ℓ ∈ RestIdx, ∑ i ∈ T ℓ, M.row i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ₁), ← Finset.add_sum_erase _ _ hℓ₂_mem]
    have hjj : M.row j + M.row j = 0 := by
      simpa [show (1 : ZMod 2) + 1 = 0 from rfl] using (add_smul (1 : ZMod 2) 1 (M.row j)).symm
    have hcancel_U : (U₁.map M.row).sum + (U₂.map M.row).sum =
        (∑ i ∈ T ℓ₁, M.row i) + ∑ i ∈ T ℓ₂, M.row i := by
      rw [← hsum₁, ← hsum₂, ← hU₁_sum, ← hU₂_sum]
      calc (U₁.map M.row).sum + (U₂.map M.row).sum
          = (M.row j + M.row j) + ((U₁.map M.row).sum + (U₂.map M.row).sum) := by
            rw [hjj, zero_add]
        _ = (M.row j + (U₁.map M.row).sum) + (M.row j + (U₂.map M.row).sum) := by abel
    have hbind_sum : ((RestIdx.val.bind (fun ℓ ↦ (T ℓ).val)).map M.row).sum =
        ∑ ℓ ∈ RestIdx, ∑ i ∈ T ℓ, M.row i := by
      rw [Multiset.map_bind, Multiset.sum_bind]; rfl
    simp only [S_mult, Multiset.map_add, Multiset.sum_add, hbind_sum]
    rw [hI_split, hU_split, hp_split, ← add_assoc (∑ i ∈ T ℓ₁, M.row i), ← hcancel_U]
    abel
  exact ⟨S_mult.oddSupport,
    (Multiset.card_oddSupport_le_card S_mult).trans_lt hS_card_lt,
    (Multiset.sum_oddSupport_eq_sum_map S_mult M.row).trans hS_sum⟩

private lemma exists_compressed_row_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {k r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (M : Matrix ι (Fin k) (ZMod 2))
    (H : ι → UniformHypergraph r ι)
    (hmatch : ∀ i, (H i).IsEdgeMatching)
    (hcard : ∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ))
    (hsum : ∀ i, ∀ E ∈ (H i).edges, M i = ∑ a ∈ E, M a) :
    ∀ (c : ℕ) (I : Finset ι), I.card = c →
      ∃ J : Finset ι,
        J.card < ⌈4 / δ⌉₊ * rainbowLDCThreshold (r - 1) (δ / 2) (Fintype.card ι) ∧
        ∑ i ∈ J, M.row i = ∑ i ∈ I, M.row i := by
  let B : ℕ := ⌈4 / δ⌉₊ * rainbowLDCThreshold (r - 1) (δ / 2) (Fintype.card ι)
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro I hIc
    by_cases hlt : I.card < B
    · exact ⟨I, hlt, rfl⟩
    obtain ⟨I_new, hI_new_lt, hI_new_sum⟩ :=
      exists_smaller_compressed_row_sum_step hr hδ M H hmatch hcard hsum (Nat.le_of_not_lt hlt)
    obtain ⟨J, hJ_lt, hJ_sum⟩ := ih I_new.card (hIc ▸ hI_new_lt) I_new rfl
    exact ⟨J, hJ_lt, hJ_sum.trans hI_new_sum⟩

/-- **General LCC-to-rainbow-LDC dimension reduction**: there exists an absolute constant `C₀ > 0`
such that for every `r ≥ 3`, `δ > 0`, and binary linear `(r, δ)`-locally correctable code `C` on a
nonempty finite coordinate type `ι`,
`finrank (ZMod 2) C ≤ C₀ * δ⁻¹ * log |ι| * rainbowLDCThreshold (r - 1) (δ / 2) |ι|`. -/
theorem exists_lcc_finrank_le_rainbowLDCThreshold :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℕ}, 3 ≤ r →
        ∀ {δ : ℝ}, 0 < δ →
          ∀ (C : LinearCode (ZMod 2) ι), C.IsLocallyCorrectable r δ →
            (Module.finrank (ZMod 2) C : ℝ) ≤
              C₀ * δ⁻¹ * Real.log (Fintype.card ι : ℝ) *
                (TauCeti.rainbowLDCThreshold (r - 1) (δ / 2) (Fintype.card ι) : ℝ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  refine ⟨5 / Real.log (2 : ℝ), by positivity, fun {ι} _ _ {r} hr {δ} hδ C hC ↦ ?_⟩
  classical
  have hrn : r ≤ Fintype.card ι := hC.le_card hδ
  have hn3 : 3 ≤ Fintype.card ι := hr.trans hrn
  have hrδ : (r : ℝ) * δ ≤ 1 := hC.mul_le_one
  have h3δ : 3 * δ ≤ 1 := by
    have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  obtain ⟨k, M, hM_gen, hM_lcc⟩ := isLocallyCorrectable_iff.mp hC
  have hfinrank : Module.finrank (ZMod 2) C = k := by
    rw [hM_gen.finrank_eq_card, Fintype.card_fin]
  obtain ⟨H, hmatch, hcard, hsum⟩ := Matrix.isLocallyCorrectableMatrix_iff.mp hM_lcc
  let p : ℕ := ⌈4 / δ⌉₊
  let K : ℕ := rainbowLDCThreshold (r - 1) (δ / 2) (Fintype.card ι)
  let B : ℕ := p * K
  have hrep : ∀ x : Fin k → ZMod 2, ∃ J : Finset ι, J.card < B ∧ ∑ i ∈ J, M.row i = x := by
    intro x
    obtain ⟨I, hI_sum⟩ := hM_gen.exists_finset_sum_eq x
    obtain ⟨J, hJ_lt, hJ_sum⟩ :=
      exists_compressed_row_sum hr hδ M H hmatch hcard hsum I.card I rfl
    exact ⟨J, hJ_lt, hJ_sum.trans hI_sum⟩
  let chosen : (Fin k → ZMod 2) → Finset ι := fun x ↦ (hrep x).choose
  let pool : Finset (Finset ι) :=
    (Finset.range B).biUnion fun j ↦ (Finset.univ : Finset ι).powersetCard j
  have hchosen_mem : ∀ x : Fin k → ZMod 2, chosen x ∈ pool := fun x ↦ by
    refine Finset.mem_biUnion.mpr ⟨(chosen x).card, Finset.mem_range.mpr (hrep x).choose_spec.1, ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  have hchosen_inj : Function.Injective chosen := fun x₁ x₂ heq ↦ by
    have h₁ : ∑ i ∈ chosen x₁, M.row i = x₁ := (hrep x₁).choose_spec.2
    have h₂ : ∑ i ∈ chosen x₂, M.row i = x₂ := (hrep x₂).choose_spec.2
    rw [← h₁, ← h₂, heq]
  have hcard_le : 2 ^ k ≤ (Fintype.card ι) ^ B := calc
    2 ^ k = (Finset.univ : Finset (Fin k → ZMod 2)).card := by simp
    _ ≤ pool.card :=
        Finset.card_le_card_of_injOn chosen (fun x _ ↦ hchosen_mem x)
          (fun _ _ _ _ h ↦ hchosen_inj h)
    _ ≤ ∑ j ∈ Finset.range B, ((Finset.univ : Finset ι).powersetCard j).card :=
        Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range B, (Fintype.card ι).choose j := by simp
    _ ≤ ∑ j ∈ Finset.range B, (Fintype.card ι) ^ j := Finset.sum_le_sum fun j _ ↦
        Nat.choose_eq_descFactorial_div_factorial (Fintype.card ι) j ▸
          (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow (Fintype.card ι) j)
    _ ≤ (Fintype.card ι) ^ B := sum_pow_range_le_pow (by omega) B
  have hcard_real : ((2 : ℝ) ^ k) ≤ ((Fintype.card ι : ℝ) ^ B) := by exact_mod_cast hcard_le
  have hlog_le : (k : ℝ) * Real.log (2 : ℝ) ≤ (B : ℝ) * Real.log (Fintype.card ι : ℝ) := by
    have h := Real.log_le_log (by positivity) hcard_real
    simpa [Real.log_pow] using h
  have hδinv1 : 1 ≤ δ⁻¹ := by
    rw [one_le_inv₀ hδ]; linarith
  have hp_le : (p : ℝ) ≤ 5 * δ⁻¹ := by
    have hc : (p : ℝ) ≤ 4 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [div_eq_mul_inv] at hc; linarith
  have hlogn_nonneg : 0 ≤ Real.log (Fintype.card ι : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card ι by omega))
  have hB_le : (B : ℝ) * Real.log (Fintype.card ι : ℝ) ≤
      5 * δ⁻¹ * Real.log (Fintype.card ι : ℝ) * (K : ℝ) := by
    have hB_eq : (B : ℝ) = (p : ℝ) * (K : ℝ) := by simp [B]
    rw [hB_eq]
    calc (p : ℝ) * (K : ℝ) * Real.log (Fintype.card ι : ℝ)
        ≤ (5 * δ⁻¹) * (K : ℝ) * Real.log (Fintype.card ι : ℝ) := by gcongr
      _ = 5 * δ⁻¹ * Real.log (Fintype.card ι : ℝ) * (K : ℝ) := by ring
  rw [hfinrank]
  calc (k : ℝ)
      = ((k : ℝ) * Real.log (2 : ℝ)) / Real.log (2 : ℝ) :=
        (mul_div_cancel_right₀ (k : ℝ) hlog2_pos.ne').symm
    _ ≤ (5 * δ⁻¹ * Real.log (Fintype.card ι : ℝ) * (K : ℝ)) / Real.log (2 : ℝ) :=
        div_le_div_of_nonneg_right (hlog_le.trans hB_le) hlog2_pos.le
    _ = 5 / Real.log (2 : ℝ) * δ⁻¹ * Real.log (Fintype.card ι : ℝ) * (K : ℝ) := by ring

end LinearCode
end TauCeti
