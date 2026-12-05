module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398,
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.ConfigurationModel.CutExpansion

import PaperLib.Combinatorics.SpectralGraph.RandomCayleyExpander

/-!
# Tight Host Graph Construction and Regularity (Diskin–Geisler, Section 4)

This module constructs the tight $d$-regular $n$-vertex host graph of Diskin–Geisler
(`arXiv:2409.14398`, `main.tex`) for
separating the hitting times and thresholds of minimum degree one and connectivity in bond
percolation:

1. **Universal-regime expander existence (`exists_regular_edgeExpander_any_density`)**:
   combines the sparse configuration-model expander existence
   (`SimpleGraph.exists_regular_edgeExpander_of_four_million_le`) for
   $2 d_1 \le N$ and $d_1 \le 3000 \log N$ with the logarithmic/dense Cayley expander existence
   (`SimpleGraph.exists_cayley_edgeExpander_of_log_le`) for $3000 \log N \le d_1$, yielding a
   $d_1$-regular $(d_1 / 3)$-edge-expander on $\mathrm{Fin}\,N$ for every even $d_1 \ge 4000000$
   with $d_1 \le N - 2$.
2. **Tight host graph construction (`tightRawGraph`, `tightVertexEquiv`, `tightGraph`)**:
   replaces each vertex $v \in V(H)$ by $v$ together with a $(d + 1)$-clique $K(v)$ minus a
   matching $M(v)$ of size $(d - d_1) / 2$ (yielding $F(v)$), connecting $v$ to the $d - d_1$
   endpoints of $M(v)$. Proves $d$-regularity (`isRegularOfDegree_tightGraph`).

## Main declarations

- `Papers.arxiv_2409_14398.exists_regular_edgeExpander_any_density`: universal-regime regular
  edge-expander existence on `Fin N`.
- `Papers.arxiv_2409_14398.tightRawGraph`, `Papers.arxiv_2409_14398.tightRawGraph_def`,
  `Papers.arxiv_2409_14398.tightRawGraph_adj`,
  `Papers.arxiv_2409_14398.instDecidableRelTightRawGraphAdj`.
- `Papers.arxiv_2409_14398.tightVertexEquiv`, `Papers.arxiv_2409_14398.tightVertexEquiv_def`,
  `Papers.arxiv_2409_14398.tightVertexEquiv_val_inl`,
  `Papers.arxiv_2409_14398.tightVertexEquiv_val_inr`,
  `Papers.arxiv_2409_14398.tightVertexEquiv_apply`,
  `Papers.arxiv_2409_14398.tightVertexEquiv_apply_inl`,
  `Papers.arxiv_2409_14398.tightVertexEquiv_apply_inr`,
  `Papers.arxiv_2409_14398.tightVertexEquiv_symm_apply`.
- `Papers.arxiv_2409_14398.tightGraph`, `Papers.arxiv_2409_14398.tightGraph_def`,
  `Papers.arxiv_2409_14398.tightGraphIsoTightRawGraph`,
  `Papers.arxiv_2409_14398.tightGraphIsoTightRawGraph_apply`,
  `Papers.arxiv_2409_14398.tightGraphIsoTightRawGraph_symm_apply`,
  `Papers.arxiv_2409_14398.tightGraph_adj`,
  `Papers.arxiv_2409_14398.instDecidableRelTightGraphAdj`,
  `Papers.arxiv_2409_14398.isRegularOfDegree_tightGraph`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - `l.313` & `\label{expansionH global}` (universal-regime regular expander existence):
    `Papers.arxiv_2409_14398.exists_regular_edgeExpander_any_density`.
  - `l.314–317` (tight host graph construction and $d$-regularity):
    `Papers.arxiv_2409_14398.tightRawGraph`, `Papers.arxiv_2409_14398.tightVertexEquiv`,
    `Papers.arxiv_2409_14398.tightGraph`,
    `Papers.arxiv_2409_14398.isRegularOfDegree_tightGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open Finset SimpleGraph
open scoped BigOperators

/-! ### 1. Universal-Regime Regular Edge Expanders -/

section UniversalExpander

private lemma three_thousand_log_two_mul_le {d₁ : ℕ} (hd₁ : 4000000 ≤ d₁) :
    3000 * Real.log (2 * (d₁ : ℝ)) ≤ (d₁ : ℝ) := by
  have hd_ge : (4000000 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd_pos : (0 : ℝ) < (d₁ : ℝ) := by linarith
  have hdiv : Real.log (2 * (d₁ : ℝ) / 1000000) ≤ 2 * (d₁ : ℝ) / 1000000 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by positivity) (by norm_num))
  rw [Real.log_div (by positivity) (by norm_num)] at hdiv
  have hlog106 : Real.log (1000000 : ℝ) ≤ 20 := by
    have h2 : Real.log ((2 : ℝ) ^ (20 : ℕ)) = 20 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    linarith [Real.log_le_log (by positivity)
      (by norm_num : (1000000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ)),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Universal-regime existence of `d₁`-regular `(d₁ / 3)`-edge-expanders on `Fin N` for any even
`d₁ ≥ 4000000` with `d₁ ≤ N - 2`. -/
theorem exists_regular_edgeExpander_any_density {N d₁ : ℕ} (hd₁ : 4000000 ≤ d₁)
    (heven : Even d₁) (hdN : d₁ ≤ N - 2) :
    ∃ (H : SimpleGraph (Fin N)) (_ : DecidableRel H.Adj), H.IsRegularOfDegree d₁ ∧
      ∀ U : Finset (Fin N), #U ≤ N / 2 →
        (d₁ : ℝ) / 3 * (#U : ℝ) ≤ ((H.edgeBoundarySet (U : Set (Fin N))).ncard : ℝ) := by
  by_cases hcm : 2 * d₁ ≤ N ∧ (d₁ : ℝ) ≤ 3000 * Real.log (N : ℝ)
  · exact PaperLib.SimpleGraph.exists_regular_edgeExpander_of_four_million_le
      hd₁ heven hcm.1 hcm.2
  · have hlog : 3000 * Real.log (N : ℝ) ≤ (d₁ : ℝ) := by
      by_cases hN2 : 2 * d₁ ≤ N
      · exact le_of_not_ge fun h ↦ hcm ⟨hN2, h⟩
      · have hN_lt : (N : ℝ) ≤ 2 * (d₁ : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * d₁)
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_mono : Real.log (N : ℝ) ≤ Real.log (2 * (d₁ : ℝ)) :=
          Real.log_le_log hN_pos hN_lt
        linarith [three_thousand_log_two_mul_le hd₁]
    obtain ⟨H, hspec, hexp⟩ :=
      exists_cayley_edgeExpander_of_log_le heven (by omega : 100 ≤ d₁) hdN hlog
    classical
    exact ⟨H, inferInstance, hspec.isRegularOfDegree, hexp⟩

end UniversalExpander

/-! ### 2. Tight Host Graph Construction and Regularity -/

section HostGraph

/-- Raw tight host graph on `Fin N ⊕ (Fin N × Fin (d + 1))` constructed from an `N`-vertex graph
`H`: copies `H` on `Sum.inl`, replaces each `v : Fin N` by a `(d + 1)`-clique `K(v)` minus the
matching `{{2t, 2t + 1} | 2t + 1 < d - d₁}` on `Sum.inr (v, _)`, and joins `Sum.inl v` to the
matched vertices `{j | j.1 < d - d₁}` of `K(v)`. -/
def tightRawGraph {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ : ℕ) :
    SimpleGraph (Fin N ⊕ (Fin N × Fin (d + 1))) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => H.Adj u v
    | Sum.inl v, Sum.inr (w, j) => v = w ∧ j.1 < d - d₁
    | Sum.inr (w, j), Sum.inl v => v = w ∧ j.1 < d - d₁
    | Sum.inr (v, j₁), Sum.inr (w, j₂) =>
        v = w ∧ j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2)
  symm := by
    refine ⟨?_⟩
    rintro (u | ⟨v, j₁⟩) (v' | ⟨w, j₂⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, fun ⟨h1, h2, h3⟩ ↦ h.2.2 ⟨h2, h1, h3.symm⟩⟩
  loopless := by
    refine ⟨?_⟩
    rintro (u | ⟨v, j⟩) h
    · exact H.loopless.irrefl u h
    · exact h.2.1 rfl

/-- Definitional expansion of `tightRawGraph`. -/
theorem tightRawGraph_def {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ : ℕ) :
    tightRawGraph H d d₁ =
      { Adj := fun a b ↦ match a, b with
          | Sum.inl u, Sum.inl v => H.Adj u v
          | Sum.inl v, Sum.inr (w, j) => v = w ∧ j.1 < d - d₁
          | Sum.inr (w, j), Sum.inl v => v = w ∧ j.1 < d - d₁
          | Sum.inr (v, j₁), Sum.inr (w, j₂) =>
              v = w ∧ j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2)
        symm := ⟨by
          rintro (u | ⟨v, j₁⟩) (v' | ⟨w, j₂⟩) h
          · exact h.symm
          · exact h
          · exact h
          · exact ⟨h.1.symm, h.2.1.symm, fun ⟨h1, h2, h3⟩ ↦ h.2.2 ⟨h2, h1, h3.symm⟩⟩⟩
        loopless := ⟨by
          rintro (u | ⟨v, j⟩) h
          · exact H.loopless.irrefl u h
          · exact h.2.1 rfl⟩ } := rfl

/-- Adjacency characterization for `tightRawGraph`. -/
@[simp, grind =]
theorem tightRawGraph_adj {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ : ℕ)
    (a b : Fin N ⊕ (Fin N × Fin (d + 1))) :
    (tightRawGraph H d d₁).Adj a b ↔
      match a, b with
      | Sum.inl u, Sum.inl v => H.Adj u v
      | Sum.inl v, Sum.inr (w, j) => v = w ∧ j.1 < d - d₁
      | Sum.inr (w, j), Sum.inl v => v = w ∧ j.1 < d - d₁
      | Sum.inr (v, j₁), Sum.inr (w, j₂) =>
          v = w ∧ j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2) :=
  Iff.rfl

/-- Decidable adjacency instance for `tightRawGraph` whenever `H.Adj` is decidable. -/
instance instDecidableRelTightRawGraphAdj {N : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (d d₁ : ℕ) :
    DecidableRel (tightRawGraph H d d₁).Adj := fun a b ↦
  match a, b with
  | Sum.inl u, Sum.inl v =>
      decidable_of_iff (H.Adj u v) (tightRawGraph_adj H d d₁ (Sum.inl u) (Sum.inl v)).symm
  | Sum.inl v, Sum.inr (w, j) =>
      decidable_of_iff (v = w ∧ j.1 < d - d₁)
        (tightRawGraph_adj H d d₁ (Sum.inl v) (Sum.inr (w, j))).symm
  | Sum.inr (w, j), Sum.inl v =>
      decidable_of_iff (v = w ∧ j.1 < d - d₁)
        (tightRawGraph_adj H d d₁ (Sum.inr (w, j)) (Sum.inl v)).symm
  | Sum.inr (v, j₁), Sum.inr (w, j₂) =>
      decidable_of_iff
        (v = w ∧ j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2))
        (tightRawGraph_adj H d d₁ (Sum.inr (v, j₁)) (Sum.inr (w, j₂))).symm

/-- Canonical vertex equivalence identifying `Fin N ⊕ (Fin N × Fin (d + 1))` with `Fin n` when
`n = N * (d + 2)`, mapping block `v` to the contiguous range `[(d + 2) * v, (d + 2) * (v + 1))`.
-/
def tightVertexEquiv (N d n : ℕ) (hn : n = N * (d + 2)) :
    Fin N ⊕ (Fin N × Fin (d + 1)) ≃ Fin n where
  toFun
    | Sum.inl v => ⟨(d + 2) * v.1, by
        calc (d + 2) * v.1 < (d + 2) * (v.1 + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _)
          _ ≤ (d + 2) * N := Nat.mul_le_mul_left (d + 2) v.2
          _ = n := by rw [hn, mul_comm]⟩
    | Sum.inr (v, j) => ⟨(d + 2) * v.1 + j.1 + 1, by
        have hj1 : j.1 + 1 ≤ d + 1 := j.2
        calc (d + 2) * v.1 + j.1 + 1 < (d + 2) * v.1 + (d + 2) := by omega
          _ = (d + 2) * (v.1 + 1) := by ring
          _ ≤ (d + 2) * N := Nat.mul_le_mul_left (d + 2) v.2
          _ = n := by rw [hn, mul_comm]⟩
  invFun k :=
    if h : k.1 % (d + 2) = 0 then
      Sum.inl ⟨k.1 / (d + 2), Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn]; exact k.2)⟩
    else
      Sum.inr (⟨k.1 / (d + 2), Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn]; exact k.2)⟩,
        ⟨k.1 % (d + 2) - 1,
          by have hmod : k.1 % (d + 2) < d + 2 := Nat.mod_lt k.1 (by omega); omega⟩)
  left_inv x := by
    rcases x with v | ⟨v, j⟩
    · have hm : ((d + 2) * v.1) % (d + 2) = 0 := by simp
      have hd : ((d + 2) * v.1) / (d + 2) = v.1 := Nat.mul_div_right _ (by omega)
      simp only [hm, ↓reduceDIte, hd, Fin.eta]
    · have hj : j.1 + 1 < d + 2 := by omega
      have hmod : ((d + 2) * v.1 + j.1 + 1) % (d + 2) = j.1 + 1 := by
        rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hdiv : ((d + 2) * v.1 + j.1 + 1) / (d + 2) = v.1 := by
        rw [add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
      have hne : ¬ j.1 + 1 = 0 := Nat.succ_ne_zero j.1
      simp only [hmod, hdiv, hne, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  right_inv k := by
    have hdm : (d + 2) * (k.1 / (d + 2)) + k.1 % (d + 2) = k.1 := Nat.div_add_mod k.1 (d + 2)
    by_cases h : k.1 % (d + 2) = 0
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega

/-- Definitional expansion of `tightVertexEquiv`. -/
theorem tightVertexEquiv_def (N d n : ℕ) (hn : n = N * (d + 2)) :
    tightVertexEquiv N d n hn =
      { toFun := fun
          | Sum.inl v => ⟨(d + 2) * v.1, (tightVertexEquiv N d n hn (Sum.inl v)).2⟩
          | Sum.inr (v, j) => ⟨(d + 2) * v.1 + j.1 + 1,
              (tightVertexEquiv N d n hn (Sum.inr (v, j))).2⟩
        invFun := fun k ↦
          if h : k.1 % (d + 2) = 0 then
            Sum.inl ⟨k.1 / (d + 2), Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn]; exact k.2)⟩
          else
            Sum.inr (⟨k.1 / (d + 2), Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn]; exact k.2)⟩,
              ⟨k.1 % (d + 2) - 1,
                by have hlt := Nat.pos_of_ne_zero h
                   have hmod : k.1 % (d + 2) < d + 2 := Nat.mod_lt k.1 (by omega)
                   omega⟩)
        left_inv := (tightVertexEquiv N d n hn).left_inv
        right_inv := (tightVertexEquiv N d n hn).right_inv } := rfl

/-- Evaluation of `tightVertexEquiv` on `Sum.inl v` at `.val`. -/
@[simp, grind =]
theorem tightVertexEquiv_val_inl (N d n : ℕ) (hn : n = N * (d + 2)) (v : Fin N) :
    (tightVertexEquiv N d n hn (Sum.inl v)).1 = (d + 2) * v.1 := rfl

/-- Evaluation of `tightVertexEquiv` on `Sum.inr (v, j)` at `.val`. -/
@[simp, grind =]
theorem tightVertexEquiv_val_inr (N d n : ℕ) (hn : n = N * (d + 2)) (v : Fin N)
    (j : Fin (d + 1)) :
    (tightVertexEquiv N d n hn (Sum.inr (v, j))).1 = (d + 2) * v.1 + j.1 + 1 := rfl

/-- Evaluation of `tightVertexEquiv` on `Sum.inl v`. -/
theorem tightVertexEquiv_apply_inl (N d n : ℕ) (hn : n = N * (d + 2)) (v : Fin N) :
    tightVertexEquiv N d n hn (Sum.inl v) =
      ⟨(d + 2) * v.1, (tightVertexEquiv N d n hn (Sum.inl v)).2⟩ := rfl

/-- Evaluation of `tightVertexEquiv` on `Sum.inr (v, j)`. -/
theorem tightVertexEquiv_apply_inr (N d n : ℕ) (hn : n = N * (d + 2)) (v : Fin N)
    (j : Fin (d + 1)) :
    tightVertexEquiv N d n hn (Sum.inr (v, j)) =
      ⟨(d + 2) * v.1 + j.1 + 1, (tightVertexEquiv N d n hn (Sum.inr (v, j))).2⟩ := rfl

/-- General evaluation formula for `tightVertexEquiv`. -/
theorem tightVertexEquiv_apply (N d n : ℕ) (hn : n = N * (d + 2))
    (x : Fin N ⊕ (Fin N × Fin (d + 1))) :
    tightVertexEquiv N d n hn x =
      match x with
      | Sum.inl v => ⟨(d + 2) * v.1, (tightVertexEquiv N d n hn (Sum.inl v)).2⟩
      | Sum.inr (v, j) =>
          ⟨(d + 2) * v.1 + j.1 + 1, (tightVertexEquiv N d n hn (Sum.inr (v, j))).2⟩ := by
  cases x <;> rfl

/-- Inverse evaluation formula for `tightVertexEquiv`. -/
theorem tightVertexEquiv_symm_apply (N d n : ℕ) (hn : n = N * (d + 2)) (k : Fin n) :
    (tightVertexEquiv N d n hn).symm k =
      if h : k.1 % (d + 2) = 0 then
        Sum.inl ⟨k.1 / (d + 2), Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn]; exact k.2)⟩
      else
        Sum.inr (⟨k.1 / (d + 2), Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn]; exact k.2)⟩,
          ⟨k.1 % (d + 2) - 1,
            by have hlt := Nat.pos_of_ne_zero h
               have hmod : k.1 % (d + 2) < d + 2 := Nat.mod_lt k.1 (by omega)
               omega⟩) :=
  rfl

/-- Tight $n$-vertex host graph on `Fin n` (with `n = N * (d + 2)`) obtained by transporting
`tightRawGraph H d d₁` along `tightVertexEquiv N d n hn`. -/
def tightGraph {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ) (hn : n = N * (d + 2)) :
    SimpleGraph (Fin n) :=
  (tightRawGraph H d d₁).map (tightVertexEquiv N d n hn).toEmbedding

/-- Definitional expansion of `tightGraph`. -/
theorem tightGraph_def {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ) (hn : n = N * (d + 2)) :
    tightGraph H d d₁ n hn = (tightRawGraph H d d₁).map (tightVertexEquiv N d n hn).toEmbedding :=
  rfl

/-- Canonical graph isomorphism between `tightGraph` and `tightRawGraph`. -/
def tightGraphIsoTightRawGraph {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ)
    (hn : n = N * (d + 2)) :
    tightGraph H d d₁ n hn ≃g tightRawGraph H d d₁ where
  toEquiv := (tightVertexEquiv N d n hn).symm
  map_rel_iff' {x y} := by
    rw [tightGraph_def, SimpleGraph.map_adj]
    constructor
    · intro h
      refine ⟨(tightVertexEquiv N d n hn).symm x, (tightVertexEquiv N d n hn).symm y, h,
        (tightVertexEquiv N d n hn).apply_symm_apply x,
        (tightVertexEquiv N d n hn).apply_symm_apply y⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      simpa only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using hab

/-- Forward evaluation of `tightGraphIsoTightRawGraph`. -/
@[simp, grind =]
theorem tightGraphIsoTightRawGraph_apply {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ)
    (hn : n = N * (d + 2)) (x : Fin n) :
    tightGraphIsoTightRawGraph H d d₁ n hn x = (tightVertexEquiv N d n hn).symm x :=
  rfl

/-- Inverse evaluation of `tightGraphIsoTightRawGraph`. -/
@[simp, grind =]
theorem tightGraphIsoTightRawGraph_symm_apply {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ)
    (hn : n = N * (d + 2)) (x : Fin N ⊕ (Fin N × Fin (d + 1))) :
    (tightGraphIsoTightRawGraph H d d₁ n hn).symm x = tightVertexEquiv N d n hn x :=
  rfl

/-- Adjacency characterization in `tightGraph`. -/
@[simp, grind =]
theorem tightGraph_adj {N : ℕ} (H : SimpleGraph (Fin N)) (d d₁ n : ℕ) (hn : n = N * (d + 2))
    (x y : Fin n) :
    (tightGraph H d d₁ n hn).Adj x y ↔
      (tightRawGraph H d d₁).Adj
        ((tightVertexEquiv N d n hn).symm x) ((tightVertexEquiv N d n hn).symm y) :=
  (tightGraphIsoTightRawGraph H d d₁ n hn).map_rel_iff.symm

/-- Decidable adjacency instance for `tightGraph` whenever `H.Adj` is decidable. -/
instance instDecidableRelTightGraphAdj {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (d d₁ n : ℕ) (hn : n = N * (d + 2)) :
    DecidableRel (tightGraph H d d₁ n hn).Adj := fun x y ↦
  decidable_of_iff
    ((tightRawGraph H d d₁).Adj
      ((tightVertexEquiv N d n hn).symm x) ((tightVertexEquiv N d n hn).symm y))
    (tightGraph_adj H d d₁ n hn x y).symm

private lemma card_fin_filter_lt (m k : ℕ) (hk : k ≤ m) :
    #(Finset.univ.filter fun j : Fin m ↦ j.1 < k) = k := by
  have heq : Fintype.card {j : Fin m // j.1 < k} = k :=
    (Fintype.card_congr (α := {j : Fin m // j.1 < k}) (β := Fin k)
      { toFun := fun j ↦ ⟨j.1.1, j.2⟩
        invFun := fun i ↦ ⟨⟨i.1, i.2.trans_le hk⟩, i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin k)
  simpa only [Fintype.card_subtype] using heq

private lemma tightRawGraph_isRegularOfDegree {N : ℕ} {H : SimpleGraph (Fin N)}
    [DecidableRel H.Adj] {d d₁ : ℕ} (hreg : H.IsRegularOfDegree d₁) (hd : Even d)
    (hd₁ : Even d₁) (hle : d₁ ≤ d) :
    (tightRawGraph H d d₁).IsRegularOfDegree d := by
  intro x
  rw [← card_neighborFinset_eq_degree]
  rcases x with v | ⟨v, j⟩
  · let leftNbrs : Finset (Fin N ⊕ (Fin N × Fin (d + 1))) :=
      (H.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩
    let rightNbrs : Finset (Fin N ⊕ (Fin N × Fin (d + 1))) :=
      (Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁).map
        ⟨fun j ↦ Sum.inr (v, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
    have hdisj : Disjoint leftNbrs rightNbrs := by
      rw [Finset.disjoint_left]
      rintro _ hy1 hy2
      rcases Finset.mem_map.mp hy1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hy2 with ⟨_, _, h⟩
      exact Sum.inr_ne_inl h
    have heq : (tightRawGraph H d d₁).neighborFinset (Sum.inl v) = leftNbrs ∪ rightNbrs := by
      ext y
      rw [mem_neighborFinset, Finset.mem_union]
      rcases y with u | ⟨w, j⟩
      · simp only [tightRawGraph_adj, leftNbrs, rightNbrs, Finset.mem_map, mem_neighborFinset]
        exact ⟨fun hadj ↦ Or.inl ⟨u, hadj, rfl⟩,
          fun h ↦ h.elim (fun ⟨_, hu', heq⟩ ↦ Sum.inl.inj heq ▸ hu')
            fun ⟨_, _, heq⟩ ↦ absurd heq Sum.inr_ne_inl⟩
      · simp only [tightRawGraph_adj, leftNbrs, rightNbrs, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl, hj⟩; exact Or.inr ⟨j, hj, rfl⟩
        · rintro (⟨_, _, heq⟩ | ⟨j', hj', heq⟩)
          · exact absurd heq Sum.inl_ne_inr
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
            exact ⟨rfl, hj'⟩
    rw [heq, Finset.card_union_of_disjoint hdisj]
    simp only [leftNbrs, rightNbrs, Finset.card_map, card_neighborFinset_eq_degree,
      hreg.degree_eq v, card_fin_filter_lt (d + 1) (d - d₁) (by omega)]
    omega
  · let Fnbrs : Finset (Fin (d + 1)) :=
      (Finset.univ.erase j).filter
        fun j' ↦ ¬ (j.1 < d - d₁ ∧ j'.1 < d - d₁ ∧ j.1 / 2 = j'.1 / 2)
    let rightNbrs : Finset (Fin N ⊕ (Fin N × Fin (d + 1))) :=
      Fnbrs.map ⟨fun j' ↦ Sum.inr (v, j'), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
    let leftNbrs : Finset (Fin N ⊕ (Fin N × Fin (d + 1))) :=
      if j.1 < d - d₁ then {Sum.inl v} else ∅
    have hdisj : Disjoint leftNbrs rightNbrs := by
      rw [Finset.disjoint_left]
      intro _ hy1 hy2
      rcases Finset.mem_map.mp hy2 with ⟨_, _, rfl⟩
      by_cases hj : j.1 < d - d₁ <;> simp [leftNbrs, hj] at hy1
    have heq : (tightRawGraph H d d₁).neighborFinset (Sum.inr (v, j)) =
        leftNbrs ∪ rightNbrs := by
      ext y
      rw [mem_neighborFinset, Finset.mem_union]
      rcases y with u | ⟨w, j'⟩
      · simp only [tightRawGraph_adj, leftNbrs, rightNbrs, Finset.mem_map]
        constructor
        · rintro ⟨rfl, hj⟩; exact Or.inl (by simp [hj])
        · rintro (h1 | ⟨_, _, h⟩)
          · by_cases hj : j.1 < d - d₁
            · simp only [hj, ↓reduceIte, Finset.mem_singleton] at h1
              exact ⟨Sum.inl.inj h1, hj⟩
            · simp [hj] at h1
          · simp at h
      · simp only [tightRawGraph_adj, leftNbrs, rightNbrs, Fnbrs, Finset.mem_map,
          Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨rfl, hne, hnot⟩
          exact Or.inr ⟨j', ⟨hne.symm, hnot⟩, rfl⟩
        · rintro (h1 | ⟨j'', ⟨hne, hnot⟩, h⟩)
          · by_cases hj : j.1 < d - d₁
            · simp only [hj, ↓reduceIte, Finset.mem_singleton] at h1
              exact absurd h1 Sum.inr_ne_inl
            · simp [hj] at h1
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
            exact ⟨rfl, hne.symm, hnot⟩
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    by_cases hj : j.1 < d - d₁
    · obtain ⟨k, hk⟩ := hd
      obtain ⟨k₁, hk₁⟩ := hd₁
      have heven_diff : (d - d₁) % 2 = 0 := by omega
      let pVal : ℕ := if j.1 % 2 = 0 then j.1 + 1 else j.1 - 1
      have hp_lt_diff : pVal < d - d₁ := by dsimp [pVal]; split_ifs <;> omega
      let p : Fin (d + 1) := ⟨pVal, by omega⟩
      have hp_ne : p ≠ j := by
        intro h; have hv := congrArg Fin.val h; dsimp [p, pVal] at hv; split_ifs at hv <;> omega
      have hFnbrs_eq : Fnbrs = (Finset.univ.erase j).erase p := by
        ext j'
        simp only [Fnbrs, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hne, hnot⟩
          refine ⟨fun hjp ↦ hnot ⟨hj, ?_, ?_⟩, hne⟩
          · subst hjp; exact hp_lt_diff
          · subst hjp; dsimp [p, pVal]; split_ifs <;> omega
        · rintro ⟨hjp, hne⟩
          refine ⟨hne, fun ⟨_, _, hdiv⟩ ↦ hjp (Fin.ext ?_)⟩
          have hne_val : j'.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
          dsimp [p, pVal]; split_ifs <;> omega
      rw [hFnbrs_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      simp only [leftNbrs, hj, ↓reduceIte, Finset.card_singleton]
      omega
    · have hFnbrs_eq : Fnbrs = Finset.univ.erase j := by
        ext j'
        simp only [Fnbrs, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨hj', _⟩ ↦ hj hj'⟩⟩
      rw [hFnbrs_eq, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
      simp [leftNbrs, hj]

/-- Whenever `H : SimpleGraph (Fin N)` is `d₁`-regular with `d, d₁` even and `d₁ ≤ d`, the tight
host graph `tightGraph H d d₁ n hn` is `d`-regular. -/
theorem isRegularOfDegree_tightGraph {N : ℕ} {H : SimpleGraph (Fin N)} [DecidableRel H.Adj]
    {d d₁ n : ℕ} (hn : n = N * (d + 2)) (hreg : H.IsRegularOfDegree d₁)
    (hd : Even d) (hd₁ : Even d₁) (hle : d₁ ≤ d) :
    (tightGraph H d d₁ n hn).IsRegularOfDegree d := fun x ↦ by
  rw [← (tightGraphIsoTightRawGraph H d d₁ n hn).degree_eq x]
  exact tightRawGraph_isRegularOfDegree hreg hd hd₁ hle _

end HostGraph

end Papers.arxiv_2409_14398
