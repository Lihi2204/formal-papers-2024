module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Brinkmann, "Generating Maps on
   Oriented Surfaces Using the Homomorphism Principle", arXiv:2408.16512,
   https://arxiv.org/abs/2408.16512, DOI: https://doi.org/10.1007/s00454-025-00734-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16512.SubgraphRestriction

/-!
# Partial-Embedding Prefix Pruning, Preimage Saturation, and Vertex-`0` Orientation

This module builds on `Papers.arxiv_2408_16512.SubgraphRestriction` to formalize
partial-embedding prefix and suffix map strings, direct automorphism evaluation, the Section 3
saturation erratum with sharp repairs, the three prefix-comparison laws, and vertex-`0` orientation
determination (`arXiv:2408.16512`), proved under standard Lean axioms:

* **Prefix and suffix map strings**: `prefixLength`,
  `RotationScheme.prefixOrientPresString`, `RotationScheme.prefixOrientRevString`,
  `RotationScheme.prefixMapString`, `RotationScheme.suffixOrientPresString`,
  `RotationScheme.suffixOrientRevString`, `RotationScheme.suffixMapString`, and exact prefix
  commutation `(RotationScheme.mapString R).take (prefixLength G k) =
  RotationScheme.prefixMapString R k`.
* **Partial-embedding evaluation**: `RotationScheme.autVertexString` and
  `RotationScheme.autPrefixMapString` compute
  `RotationScheme.prefixMapString (φ.mapRotationScheme R) k` directly from `R₀` whenever `φ.symm`
  of vertices `< k` are saturated in `G₀`.
* **Saturation erratum (`K₅`, 3-cycle `φ = (0 1 2)`)**:
  `exists_prefixMapString_mapRotationScheme_ne_of_image_saturated` refutes literal `φ(i)`
  saturation, while `RotationScheme.prefixStrings_mapRotationScheme_congr_of_preimage_saturated`,
  `RotationScheme.prefixStrings_symm_mapRotationScheme_congr_of_image_saturated`, and
  `RotationScheme.prefixStrings_mapRotationScheme_congr_of_mul_self_eq_one` supply the exact
  repairs.
* **Three prefix-comparison laws and vertex-`0` orientation**:
  `RotationScheme.prefix_pruning_not_isCanonicalRep`,
  `RotationScheme.prefix_automorphism_elimination`, `RotationScheme.prefix_equal_suffix_le_iff`,
  `RotationScheme.orientPresString_lt_and_mapString_eq_of_vertexZero_lt`, and
  `RotationScheme.orientRevString_lt_and_mapString_eq_of_rev_vertexZero_lt`.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2408_16512`:

* `prefixLength`, `prefixLength_of_ge`, `RotationScheme.prefixOrientPresString`,
  `RotationScheme.prefixOrientRevString`, `RotationScheme.prefixMapString`,
  `RotationScheme.suffixOrientPresString`, `RotationScheme.suffixOrientRevString`,
  `RotationScheme.suffixMapString`, `RotationScheme.mapString_take_prefixLength`,
  `RotationScheme.mapString_eq_prefix_append_suffix`,
  `RotationScheme.prefixStrings_eq_of_restrictSubgraph_eq`.
* `RotationScheme.autVertexString`,
  `RotationScheme.vertexString_mapRotationScheme_eq_autVertexString`,
  `RotationScheme.autPrefixOrientPresString`, `RotationScheme.autPrefixOrientRevString`,
  `RotationScheme.autPrefixMapString`,
  `RotationScheme.prefixMapString_mapRotationScheme_eq_aut`.
* `exists_prefixMapString_mapRotationScheme_ne_of_image_saturated`,
  `RotationScheme.prefixStrings_mapRotationScheme_congr_of_preimage_saturated`,
  `RotationScheme.prefixStrings_symm_mapRotationScheme_congr_of_image_saturated`,
  `RotationScheme.prefixStrings_mapRotationScheme_congr_of_mul_self_eq_one`,
  `RotationScheme.prefix_pruning_not_isCanonicalRep`,
  `RotationScheme.prefix_automorphism_elimination`,
  `RotationScheme.isCanonicalRep_iff_of_prefix_lt`,
  `RotationScheme.prefix_equal_suffix_le_iff`,
  `RotationScheme.vertexString_ne_rev_of_three_le_degree`,
  `RotationScheme.vertexString_zero_ne_rev_of_saturated`,
  `RotationScheme.orientPresString_lt_and_mapString_eq_of_vertexZero_lt`,
  `RotationScheme.orientRevString_lt_and_mapString_eq_of_rev_vertexZero_lt`.

## Source correspondence

* Section 3 (The Algorithm, lines 524–537, 572–573: prefix map-string evaluation, early
  backtracking, automorphism elimination, equal-prefix offset continuation, and vertex-`0`
  orientation determination):
  `prefixLength`, `RotationScheme.prefixMapString`, `RotationScheme.autPrefixMapString`,
  `RotationScheme.prefix_pruning_not_isCanonicalRep`,
  `RotationScheme.prefix_automorphism_elimination`, `RotationScheme.prefix_equal_suffix_le_iff`,
  `RotationScheme.orientPresString_lt_and_mapString_eq_of_vertexZero_lt`,
  `RotationScheme.orientRevString_lt_and_mapString_eq_of_rev_vertexZero_lt`.

## Formalization Notes

* **Section 3, lines 524–525 ($\phi(i)$ vs $\phi^{-1}(i)$ saturation for $\phi(M)$)**:
  Under `s'(e) = \phi(s(\phi^{-1}(e)))`, $s_{\phi(M)}(i)$ reads $s$ at
  $\phi^{-1}(i)$ rather than $\phi(i)$. For non-involutive $\phi$, literal image saturation at
  $\phi(i)$ leaves $\phi^{-1}(i)$ unsaturated:
  `exists_prefixMapString_mapRotationScheme_ne_of_image_saturated` exhibits a $3$-cycle
  $\phi = (0\;1\;2)$ on $K_5$ and $G_0 = K_5 \setminus \{\{2, 4\}\}$ with $0$ and $\phi(0) = 1$
  saturated yet distinct completions at vertex $0$. Sharp repairs hold under preimage saturation
  (`RotationScheme.prefixStrings_mapRotationScheme_congr_of_preimage_saturated`), for
  $\phi^{-1}(M)$ under image saturation
  (`RotationScheme.prefixStrings_symm_mapRotationScheme_congr_of_image_saturated`), and for
  involutions (`RotationScheme.prefixStrings_mapRotationScheme_congr_of_mul_self_eq_one`).
-/

@[expose] public section

namespace Papers.arxiv_2408_16512

open SimpleGraph
open scoped Iso

/-! ### 1. Prefix and Suffix Map Strings and Partial-Embedding Evaluation -/

section PrefixAndSuffixStrings

section ListOrderHelpers

variable {α : Type*} [LinearOrder α]

private lemma list_monotone_take (L : ℕ) : Monotone (List.take L : List α → List α) := by
  induction L with
  | zero => intro _ _ _; simp
  | succ L ih =>
    intro l₁ l₂ h
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons _ _ => exact le_of_lt (show List.Lex (· < ·) [] _ from List.Lex.nil)
    | cons a as =>
      cases l₂ with
      | nil => exact (not_lt_of_ge h (List.nil_lt_cons a as)).elim
      | cons b bs =>
        simp only [List.take_succ_cons]
        rcases eq_or_lt_of_le h with heq | hlt
        · obtain ⟨rfl, rfl⟩ := List.cons.inj heq; exact le_rfl
        · change List.Lex (· < ·) (a :: as) (b :: bs) at hlt
          cases hlt with
          | rel hab => exact le_of_lt (show List.Lex (· < ·) _ _ from List.Lex.rel hab)
          | cons htail => exact List.cons_le_cons a (ih (le_of_lt htail))

/-- If `l₁.take L < l₂.take L` then `l₁ < l₂`. -/
private lemma list_lt_of_take_lt {L : ℕ} {l₁ l₂ : List α} (h : l₁.take L < l₂.take L) :
    l₁ < l₂ := by
  by_contra hge; exact not_lt_of_ge (list_monotone_take L (le_of_not_gt hge)) h

private lemma list_append_le_append_left_iff (p s₁ s₂ : List α) :
    p ++ s₁ ≤ p ++ s₂ ↔ s₁ ≤ s₂ := by
  induction p with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append]
    refine ⟨fun h ↦ ?_, fun h ↦ List.cons_le_cons a (ih.mpr h)⟩
    rcases eq_or_lt_of_le h with heq | hlt
    · exact ih.mp (le_of_eq (List.cons.inj heq).2)
    · change List.Lex (· < ·) (a :: (as ++ s₁)) (a :: (as ++ s₂)) at hlt
      cases hlt with
      | rel hab => exact (lt_irrefl a hab).elim
      | cons htail => exact ih.mp (le_of_lt htail)

private lemma list_le_iff_drop_le_of_take_eq {L : ℕ} {l₁ l₂ : List α}
    (heq : l₁.take L = l₂.take L) : l₁ ≤ l₂ ↔ l₁.drop L ≤ l₂.drop L := by
  conv_lhs => rw [← List.take_append_drop L l₁, ← List.take_append_drop L l₂, heq]
  exact list_append_le_append_left_iff (l₂.take L) (l₁.drop L) (l₂.drop L)

end ListOrderHelpers

private lemma val_lt_of_mem_take_finRange {n k : ℕ} {v : Fin n}
    (hv : v ∈ (List.finRange n).take k) : v.1 < k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [List.length_take, List.length_finRange] at hi
  rw [List.getElem_take, List.getElem_finRange]
  exact lt_of_lt_of_le hi (Nat.min_le_left k n)

section PrefixDefs

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Total length of the map-string prefix covering the first `k` vertices of `G`. -/
noncomputable def prefixLength (k : ℕ) : ℕ :=
  (((List.finRange n).take k).map fun v ↦ Nat.card (G.neighborSet v)).sum

lemma prefixLength_def (k : ℕ) :
    prefixLength G k = (((List.finRange n).take k).map fun v ↦ Nat.card (G.neighborSet v)).sum :=
  rfl
@[simp, grind =] lemma prefixLength_zero : prefixLength G 0 = 0 := rfl

/-- When `n ≤ k`, `prefixLength G k` equals the full map-string length
`2 * Nat.card G.edgeSet`. -/
theorem prefixLength_of_ge {k : ℕ} (hk : n ≤ k) :
    prefixLength G k = 2 * Nat.card G.edgeSet := by
  rw [prefixLength_def, List.take_of_length_le (by rw [List.length_finRange]; exact hk),
    sum_natCard_neighborSet_eq_two_mul_edgeSet]

end PrefixDefs

section PrefixRotDefs

variable {n : ℕ} {G : SimpleGraph (Fin n)} (R : G.RotationScheme)

/-- Orientation-preserving prefix string covering the first `k` vertices of `Fin n`. -/
noncomputable def RotationScheme.prefixOrientPresString (k : ℕ) : List (Fin n) :=
  ((List.finRange n).take k).flatMap (RotationScheme.vertexString R)

lemma RotationScheme.prefixOrientPresString_def (k : ℕ) :
    RotationScheme.prefixOrientPresString R k =
      ((List.finRange n).take k).flatMap (RotationScheme.vertexString R) := rfl
@[simp, grind =] lemma RotationScheme.prefixOrientPresString_zero :
    RotationScheme.prefixOrientPresString R 0 = [] := rfl
@[simp, grind =] lemma RotationScheme.length_prefixOrientPresString (k : ℕ) :
    (RotationScheme.prefixOrientPresString R k).length = prefixLength G k := by
  rw [RotationScheme.prefixOrientPresString_def, prefixLength_def, List.length_flatMap]
  simp_rw [RotationScheme.length_vertexString]

/-- Orientation-reversing prefix string covering the first `k` vertices of `Fin n`. -/
noncomputable def RotationScheme.prefixOrientRevString (k : ℕ) : List (Fin n) :=
  RotationScheme.prefixOrientPresString R.rev k

lemma RotationScheme.prefixOrientRevString_def (k : ℕ) :
    RotationScheme.prefixOrientRevString R k =
      RotationScheme.prefixOrientPresString R.rev k := rfl
@[simp, grind =] lemma RotationScheme.prefixOrientRevString_zero :
    RotationScheme.prefixOrientRevString R 0 = [] := rfl
@[simp, grind =] lemma RotationScheme.prefixOrientRevString_rev (k : ℕ) :
    RotationScheme.prefixOrientRevString R.rev k = RotationScheme.prefixOrientPresString R k := by
  rw [RotationScheme.prefixOrientRevString_def, R.rev_rev]
@[simp, grind =] lemma RotationScheme.length_prefixOrientRevString (k : ℕ) :
    (RotationScheme.prefixOrientRevString R k).length = prefixLength G k :=
  RotationScheme.length_prefixOrientPresString R.rev k

/-- Unoriented prefix map string covering the first `k` vertices of `Fin n`. -/
noncomputable def RotationScheme.prefixMapString (k : ℕ) : List (Fin n) :=
  min (RotationScheme.prefixOrientPresString R k) (RotationScheme.prefixOrientRevString R k)

lemma RotationScheme.prefixMapString_def (k : ℕ) :
    RotationScheme.prefixMapString R k =
      min (RotationScheme.prefixOrientPresString R k)
        (RotationScheme.prefixOrientRevString R k) := rfl
@[simp, grind =] lemma RotationScheme.prefixMapString_zero :
    RotationScheme.prefixMapString R 0 = [] := rfl
@[simp, grind =] lemma RotationScheme.prefixMapString_rev (k : ℕ) :
    RotationScheme.prefixMapString R.rev k = RotationScheme.prefixMapString R k := by
  rw [RotationScheme.prefixMapString_def, RotationScheme.prefixMapString_def,
    RotationScheme.prefixOrientRevString_rev, ← RotationScheme.prefixOrientRevString_def, min_comm]
@[simp, grind =] lemma RotationScheme.length_prefixMapString (k : ℕ) :
    (RotationScheme.prefixMapString R k).length = prefixLength G k := by
  rw [RotationScheme.prefixMapString_def]
  rcases min_choice (RotationScheme.prefixOrientPresString R k)
      (RotationScheme.prefixOrientRevString R k) with h | h <;>
    rw [h] <;> simp

/-- Orientation-preserving suffix string covering vertices from index `k` onward. -/
noncomputable def RotationScheme.suffixOrientPresString (k : ℕ) : List (Fin n) :=
  ((List.finRange n).drop k).flatMap (RotationScheme.vertexString R)

lemma RotationScheme.suffixOrientPresString_def (k : ℕ) :
    RotationScheme.suffixOrientPresString R k =
      ((List.finRange n).drop k).flatMap (RotationScheme.vertexString R) := rfl

/-- Orientation-reversing suffix string covering vertices from index `k` onward. -/
noncomputable def RotationScheme.suffixOrientRevString (k : ℕ) : List (Fin n) :=
  RotationScheme.suffixOrientPresString R.rev k

lemma RotationScheme.suffixOrientRevString_def (k : ℕ) :
    RotationScheme.suffixOrientRevString R k =
      RotationScheme.suffixOrientPresString R.rev k := rfl
@[simp, grind =] lemma RotationScheme.suffixOrientRevString_rev (k : ℕ) :
    RotationScheme.suffixOrientRevString R.rev k = RotationScheme.suffixOrientPresString R k := by
  rw [RotationScheme.suffixOrientRevString_def, R.rev_rev]

/-- Unoriented suffix map string starting after the first `k` vertices. -/
noncomputable def RotationScheme.suffixMapString (k : ℕ) : List (Fin n) :=
  (RotationScheme.mapString R).drop (prefixLength G k)

lemma RotationScheme.suffixMapString_def (k : ℕ) :
    RotationScheme.suffixMapString R k = (RotationScheme.mapString R).drop (prefixLength G k) :=
  rfl
@[simp, grind =] lemma RotationScheme.suffixMapString_rev (k : ℕ) :
    RotationScheme.suffixMapString R.rev k = RotationScheme.suffixMapString R k := by
  rw [RotationScheme.suffixMapString_def, RotationScheme.suffixMapString_def,
    RotationScheme.mapString_rev]

/-- Exact prefix-plus-suffix decomposition of `RotationScheme.orientPresString R` at vertex cutoff
`k`. -/
theorem RotationScheme.orientPresString_eq_prefix_append_suffix (k : ℕ) :
    RotationScheme.orientPresString R =
      RotationScheme.prefixOrientPresString R k ++ RotationScheme.suffixOrientPresString R k := by
  rw [RotationScheme.orientPresString_def, RotationScheme.prefixOrientPresString_def,
    RotationScheme.suffixOrientPresString_def, ← List.flatMap_append]
  exact congrArg (·.flatMap (RotationScheme.vertexString R))
    (List.take_append_drop k (List.finRange n)).symm

/-- Exact prefix-plus-suffix decomposition of `RotationScheme.orientRevString R` at vertex cutoff
`k`. -/
theorem RotationScheme.orientRevString_eq_prefix_append_suffix (k : ℕ) :
    RotationScheme.orientRevString R =
      RotationScheme.prefixOrientRevString R k ++ RotationScheme.suffixOrientRevString R k :=
  RotationScheme.orientPresString_eq_prefix_append_suffix R.rev k

@[simp, grind =] theorem RotationScheme.orientPresString_take_prefixLength (k : ℕ) :
    (RotationScheme.orientPresString R).take (prefixLength G k) =
      RotationScheme.prefixOrientPresString R k := by
  rw [RotationScheme.orientPresString_eq_prefix_append_suffix R k,
    List.take_left' (RotationScheme.length_prefixOrientPresString R k)]

@[simp, grind =] theorem RotationScheme.orientRevString_take_prefixLength (k : ℕ) :
    (RotationScheme.orientRevString R).take (prefixLength G k) =
      RotationScheme.prefixOrientRevString R k :=
  RotationScheme.orientPresString_take_prefixLength R.rev k

/-- **Exact prefix-minimum commutation**: taking the first `prefixLength G k` entries of
`RotationScheme.mapString R` equals `RotationScheme.prefixMapString R k`. -/
@[simp, grind =] theorem RotationScheme.mapString_take_prefixLength (k : ℕ) :
    (RotationScheme.mapString R).take (prefixLength G k) = RotationScheme.prefixMapString R k := by
  rw [RotationScheme.mapString_def, (list_monotone_take (prefixLength G k)).map_min,
    RotationScheme.orientPresString_take_prefixLength,
    RotationScheme.orientRevString_take_prefixLength, ← RotationScheme.prefixMapString_def]

/-- Exact prefix-plus-suffix decomposition of `RotationScheme.mapString R` at vertex cutoff `k`. -/
theorem RotationScheme.mapString_eq_prefix_append_suffix (k : ℕ) :
    RotationScheme.mapString R =
      RotationScheme.prefixMapString R k ++ RotationScheme.suffixMapString R k := by
  rw [← RotationScheme.mapString_take_prefixLength R k, RotationScheme.suffixMapString_def,
    List.take_append_drop]

end PrefixRotDefs

section AutPrefixDefs

variable {n : ℕ} {G₀ G : SimpleGraph (Fin n)}

/-- When all vertices `< k` have their `G`-incident edges in `G₀ ≤ G`, every completion `R` of `R₀`
agrees with `R₀` on `RotationScheme.prefixOrientPresString`, `RotationScheme.prefixOrientRevString`,
and `RotationScheme.prefixMapString` at cutoff `k`. -/
theorem RotationScheme.prefixStrings_eq_of_restrictSubgraph_eq {hle : G₀ ≤ G}
    {R : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR : RotationScheme.restrictSubgraph hle R = R₀) {k : ℕ}
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u) :
    RotationScheme.prefixOrientPresString R k = RotationScheme.prefixOrientPresString R₀ k ∧
      RotationScheme.prefixOrientRevString R k = RotationScheme.prefixOrientRevString R₀ k ∧
      RotationScheme.prefixMapString R k = RotationScheme.prefixMapString R₀ k := by
  have hp : RotationScheme.prefixOrientPresString R k =
      RotationScheme.prefixOrientPresString R₀ k := by
    rw [RotationScheme.prefixOrientPresString_def, RotationScheme.prefixOrientPresString_def]
    exact List.flatMap_congr fun v hv ↦
      RotationScheme.vertexString_eq_of_restrictSubgraph_eq hR
        (hsat v (val_lt_of_mem_take_finRange hv))
  have hr : RotationScheme.prefixOrientRevString R k =
      RotationScheme.prefixOrientRevString R₀ k := by
    rw [RotationScheme.prefixOrientRevString_def, RotationScheme.prefixOrientRevString_def,
      RotationScheme.prefixOrientPresString_def, RotationScheme.prefixOrientPresString_def]
    exact List.flatMap_congr fun v hv ↦
      RotationScheme.vertexString_rev_eq_of_restrictSubgraph_eq hR
        (hsat v (val_lt_of_mem_take_finRange hv))
  exact ⟨hp, hr, by rw [RotationScheme.prefixMapString_def, RotationScheme.prefixMapString_def,
    hp, hr]⟩

/-- Direct partial-embedding evaluation of the `φ`-pushed local string at vertex `v` from `R₀`,
given that `φ.symm v` is saturated in `G₀`. -/
noncomputable def RotationScheme.autVertexString (R₀ : G₀.RotationScheme) (φ : G ≃g G) (v : Fin n)
    (hsat : ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) : List (Fin n) :=
  if h : (G.neighborSet v).toFinite.toFinset.Nonempty then
    let w₁ := (G.neighborSet v).toFinite.toFinset.min' h
    let d₀ : G₀.Dart := ⟨(φ.symm v, φ.symm w₁), hsat (φ.symm w₁) (φ.symm.map_adj_iff.mpr
      ((Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ h)))⟩
    (List.range (Nat.card (G.neighborSet v))).map fun m ↦ φ ((R₀.rot ^ m) d₀).snd
  else []

lemma RotationScheme.autVertexString_def (R₀ : G₀.RotationScheme) (φ : G ≃g G) (v : Fin n)
    (hsat : ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    RotationScheme.autVertexString R₀ φ v hsat =
      if h : (G.neighborSet v).toFinite.toFinset.Nonempty then
        let w₁ := (G.neighborSet v).toFinite.toFinset.min' h
        let d₀ : G₀.Dart := ⟨(φ.symm v, φ.symm w₁), hsat (φ.symm w₁) (φ.symm.map_adj_iff.mpr
          ((Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ h)))⟩
        (List.range (Nat.card (G.neighborSet v))).map fun m ↦ φ ((R₀.rot ^ m) d₀).snd
      else [] := rfl

/-- For every completion `R` of `R₀` (`RotationScheme.restrictSubgraph hle R = R₀`),
`RotationScheme.vertexString (φ.mapRotationScheme R) v` equals
`RotationScheme.autVertexString R₀ φ v hsat` whenever `φ.symm v` is saturated in `G₀`. -/
theorem RotationScheme.vertexString_mapRotationScheme_eq_autVertexString {hle : G₀ ≤ G}
    {R : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR : RotationScheme.restrictSubgraph hle R = R₀) (φ : G ≃g G) (v : Fin n)
    (hsat : ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    RotationScheme.vertexString (φ.mapRotationScheme R) v =
      RotationScheme.autVertexString R₀ φ v hsat := by
  rw [RotationScheme.vertexString_def, RotationScheme.autVertexString_def]
  split_ifs with h
  · set w₁ := (G.neighborSet v).toFinite.toFinset.min' h
    set hadj : G.Adj v w₁ := (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ h)
    let d₁ : G.Dart := ⟨(v, w₁), hadj⟩
    let d₀ : G₀.Dart := ⟨(φ.symm v, φ.symm w₁), hsat (φ.symm w₁) (φ.symm.map_adj_iff.mpr hadj)⟩
    have hpow : ∀ m : ℕ, ((φ.mapRotationScheme R).rot ^ m) d₁ =
        φ.dartEquiv (Dart.ofLE hle ((R₀.rot ^ m) d₀)) := fun m ↦ by
      induction m with
      | zero => exact Dart.ext _ _ (Prod.ext (φ.apply_symm_apply v).symm
          (φ.apply_symm_apply w₁).symm)
      | succ m ihm =>
        have hfst : ((R₀.rot ^ m) d₀).fst = φ.symm v := by
          clear ihm; induction m with
          | zero => rfl
          | succ r ihr => rw [pow_succ', Equiv.Perm.mul_apply, R₀.fst_rot, ihr]
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm,
          Iso.rot_mapRotationScheme_dartEquiv,
          RotationScheme.rot_eq_of_restrictSubgraph_eq hR hsat hfst]
    refine List.map_congr_left fun m _ ↦ ?_
    change (((φ.mapRotationScheme R).rot ^ m) d₁).snd = φ ((R₀.rot ^ m) d₀).snd
    rw [hpow m, SimpleGraph.Iso.dartEquiv_snd, Dart.ofLE_snd]
  · rfl

/-- Direct partial-embedding evaluation of
`RotationScheme.prefixOrientPresString (φ.mapRotationScheme R) k`. -/
noncomputable def RotationScheme.autPrefixOrientPresString (R₀ : G₀.RotationScheme) (φ : G ≃g G)
    (k : ℕ)
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    List (Fin n) :=
  ((List.finRange n).take k).flatMap fun v ↦
    if hv : v.1 < k then RotationScheme.autVertexString R₀ φ v (hsat v hv) else []

lemma RotationScheme.autPrefixOrientPresString_def (R₀ : G₀.RotationScheme) (φ : G ≃g G)
    (k : ℕ)
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    RotationScheme.autPrefixOrientPresString R₀ φ k hsat =
      ((List.finRange n).take k).flatMap (fun v ↦
        if hv : v.1 < k then RotationScheme.autVertexString R₀ φ v (hsat v hv) else []) := rfl

/-- Direct partial-embedding evaluation of
`RotationScheme.prefixOrientRevString (φ.mapRotationScheme R) k`. -/
noncomputable def RotationScheme.autPrefixOrientRevString (R₀ : G₀.RotationScheme) (φ : G ≃g G)
    (k : ℕ)
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    List (Fin n) :=
  RotationScheme.autPrefixOrientPresString R₀.rev φ k hsat

lemma RotationScheme.autPrefixOrientRevString_def (R₀ : G₀.RotationScheme) (φ : G ≃g G)
    (k : ℕ)
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    RotationScheme.autPrefixOrientRevString R₀ φ k hsat =
      RotationScheme.autPrefixOrientPresString R₀.rev φ k hsat := rfl

/-- Direct partial-embedding evaluation of
`RotationScheme.prefixMapString (φ.mapRotationScheme R) k`. -/
noncomputable def RotationScheme.autPrefixMapString (R₀ : G₀.RotationScheme) (φ : G ≃g G) (k : ℕ)
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    List (Fin n) :=
  min (RotationScheme.autPrefixOrientPresString R₀ φ k hsat)
    (RotationScheme.autPrefixOrientRevString R₀ φ k hsat)

lemma RotationScheme.autPrefixMapString_def (R₀ : G₀.RotationScheme) (φ : G ≃g G) (k : ℕ)
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    RotationScheme.autPrefixMapString R₀ φ k hsat =
      min (RotationScheme.autPrefixOrientPresString R₀ φ k hsat)
        (RotationScheme.autPrefixOrientRevString R₀ φ k hsat) := rfl

/-- For every completion `R` (`RotationScheme.restrictSubgraph hle R = R₀`),
`RotationScheme.prefixOrientPresString (φ.mapRotationScheme R) k` equals
`RotationScheme.autPrefixOrientPresString R₀ φ k hsat`. -/
theorem RotationScheme.prefixOrientPresString_mapRotationScheme_eq_aut {hle : G₀ ≤ G}
    {R : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR : RotationScheme.restrictSubgraph hle R = R₀) (φ : G ≃g G) (k : ℕ)
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    RotationScheme.prefixOrientPresString (φ.mapRotationScheme R) k =
      RotationScheme.autPrefixOrientPresString R₀ φ k hsat := by
  rw [RotationScheme.prefixOrientPresString_def, RotationScheme.autPrefixOrientPresString_def]
  refine List.flatMap_congr fun v hv ↦ ?_
  have hlt := val_lt_of_mem_take_finRange hv
  have hd :
      (if hv' : v.1 < k then RotationScheme.autVertexString R₀ φ v (hsat v hv') else []) =
      RotationScheme.autVertexString R₀ φ v (hsat v hlt) := by simp [hlt]
  rw [hd]
  exact RotationScheme.vertexString_mapRotationScheme_eq_autVertexString hR φ v (hsat v hlt)

/-- For every completion `R` (`RotationScheme.restrictSubgraph hle R = R₀`),
`RotationScheme.prefixOrientRevString (φ.mapRotationScheme R) k` equals
`RotationScheme.autPrefixOrientRevString R₀ φ k hsat`. -/
theorem RotationScheme.prefixOrientRevString_mapRotationScheme_eq_aut {hle : G₀ ≤ G}
    {R : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR : RotationScheme.restrictSubgraph hle R = R₀) (φ : G ≃g G) (k : ℕ)
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    RotationScheme.prefixOrientRevString (φ.mapRotationScheme R) k =
      RotationScheme.autPrefixOrientRevString R₀ φ k hsat := by
  rw [RotationScheme.prefixOrientRevString_def, Iso.rev_mapRotationScheme,
    RotationScheme.autPrefixOrientRevString_def]
  exact RotationScheme.prefixOrientPresString_mapRotationScheme_eq_aut
    ((RotationScheme.restrictSubgraph_rev hle R).trans
      (congrArg SimpleGraph.RotationScheme.rev hR)) φ k hsat

/-- **Exact partial-embedding evaluation of pushed prefix map strings**: for every completion `R`
(`RotationScheme.restrictSubgraph hle R = R₀`),
`RotationScheme.prefixMapString (φ.mapRotationScheme R) k` equals
`RotationScheme.autPrefixMapString R₀ φ k hsat`. -/
theorem RotationScheme.prefixMapString_mapRotationScheme_eq_aut {hle : G₀ ≤ G}
    {R : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR : RotationScheme.restrictSubgraph hle R = R₀) (φ : G ≃g G) (k : ℕ)
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    RotationScheme.prefixMapString (φ.mapRotationScheme R) k =
      RotationScheme.autPrefixMapString R₀ φ k hsat := by
  rw [RotationScheme.prefixMapString_def, RotationScheme.autPrefixMapString_def,
    RotationScheme.prefixOrientPresString_mapRotationScheme_eq_aut hR φ k hsat,
    RotationScheme.prefixOrientRevString_mapRotationScheme_eq_aut hR φ k hsat]

end AutPrefixDefs

end PrefixAndSuffixStrings

/-! ### 2. Saturation Counterexample, Prefix-Comparison Laws, and Vertex-`0` Orientation -/

section ErratumAndPrefixLaws

/-- Rotation scheme constructor on `K₅ = (⊤ : SimpleGraph (Fin 5))` from an explicit cyclic
successor map `next`. -/
def k5RotOfNext (next : Fin 5 → Fin 5 → Fin 5)
    (hne : ∀ u v : Fin 5, v ≠ u → next u v ≠ u)
    (hiter : ∀ u v : Fin 5, v ≠ u → next u (next u (next u (next u v))) = v)
    (horb : ∀ u v w : Fin 5, v ≠ u → w ≠ u →
      w = v ∨ w = next u v ∨ w = next u (next u v) ∨ w = next u (next u (next u v))) :
    (⊤ : SimpleGraph (Fin 5)).RotationScheme where
  rot :=
    { toFun := fun d ↦ ⟨(d.fst, next d.fst d.snd), (hne d.fst d.snd d.adj.symm).symm⟩
      invFun := fun d ↦ ⟨(d.fst, next d.fst (next d.fst (next d.fst d.snd))),
        (hne _ _ (hne _ _ (hne d.fst d.snd d.adj.symm))).symm⟩
      left_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (hiter d.fst d.snd d.adj.symm))
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (hiter d.fst d.snd d.adj.symm)) }
  fst_rot _ := rfl
  sameCycle_of_fst_eq {d₁ d₂} hfst := by
    rcases horb d₁.fst d₁.snd d₂.snd d₁.adj.symm (hfst ▸ d₂.adj.symm) with h | h | h | h
    · exact ⟨0, Dart.ext _ _ (Prod.ext hfst h.symm)⟩
    · exact ⟨1, Dart.ext _ _ (Prod.ext hfst h.symm)⟩
    · exact ⟨(2 : ℕ), by
        rw [zpow_natCast, sq, Equiv.Perm.mul_apply]; exact Dart.ext _ _ (Prod.ext hfst h.symm)⟩
    · refine ⟨(3 : ℕ), ?_⟩
      rw [zpow_natCast, show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply]
      exact Dart.ext _ _ (Prod.ext hfst h.symm)

lemma k5RotOfNext_def (next : Fin 5 → Fin 5 → Fin 5)
    (hne : ∀ u v : Fin 5, v ≠ u → next u v ≠ u)
    (hiter : ∀ u v : Fin 5, v ≠ u → next u (next u (next u (next u v))) = v)
    (horb : ∀ u v w : Fin 5, v ≠ u → w ≠ u →
      w = v ∨ w = next u v ∨ w = next u (next u v) ∨ w = next u (next u (next u v)))
    (d : (⊤ : SimpleGraph (Fin 5)).Dart) :
    ((k5RotOfNext next hne hiter horb).rot d).toProd = (d.fst, next d.fst d.snd) := rfl

lemma k5_vertexString_of_eq (R : (⊤ : SimpleGraph (Fin 5)).RotationScheme) (v b : Fin 5)
    (hmin : ∀ w : Fin 5, w ≠ v → b ≤ w) (hb : b ≠ v) (f : Fin 5 → Fin 5)
    (hrot : ∀ d : (⊤ : SimpleGraph (Fin 5)).Dart, d.fst = v → (R.rot d).snd = f d.snd) :
    RotationScheme.vertexString R v = [b, f b, f (f b), f (f (f b))] := by
  classical
  let K₅ : SimpleGraph (Fin 5) := ⊤
  have hfs : K₅.neighborFinset v = Finset.univ.erase v := by ext w; simp [K₅, ne_comm]
  have hne : (K₅.neighborFinset v).Nonempty := ⟨b, (K₅.mem_neighborFinset v b).mpr hb.symm⟩
  have hdeg : K₅.degree v = 4 := by
    rw [← K₅.card_neighborFinset_eq_degree, hfs, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  rw [RotationScheme.vertexString_eq_neighborFinset]
  split_ifs with hne'
  · have hmin_eq : (K₅.neighborFinset v).min' hne' = b :=
      le_antisymm (Finset.min'_le _ b ((K₅.mem_neighborFinset v b).mpr hb.symm))
        (Finset.le_min' _ _ _ fun y hy ↦ hmin y ((K₅.mem_neighborFinset v y).mp hy).symm)
    let d₁ : K₅.Dart := ⟨(v, b), hb.symm⟩
    have hd_eq : (⟨(v, (K₅.neighborFinset v).min' hne'),
        (K₅.mem_neighborFinset v _).mp (Finset.min'_mem _ hne')⟩ : K₅.Dart) = d₁ :=
      Dart.ext _ _ (Prod.ext rfl hmin_eq)
    have hpow : ∀ m : ℕ, (((R.rot ^ m) d₁).fst = v) ∧ (((R.rot ^ m) d₁).snd = (f^[m]) b) :=
      fun m ↦ by induction m with
      | zero => exact ⟨rfl, rfl⟩
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
        exact ⟨(R.fst_rot _).trans ih.1, (hrot _ ih.1).trans (congrArg f ih.2)⟩
    change List.map (fun k ↦ ((R.rot ^ k) _).snd) (List.range (K₅.degree v)) = _
    rw [hdeg, hd_eq]; have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hr4, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      (hpow 0).2, (hpow 1).2, (hpow 2).2, (hpow 3).2]; rfl
  · exact (hne' hne).elim

lemma k5_prefixMapString_one_of_vs (R : (⊤ : SimpleGraph (Fin 5)).RotationScheme)
    {p0 r0 : List (Fin 5)} (hp0 : RotationScheme.vertexString R 0 = p0)
    (hr0 : RotationScheme.vertexString R.rev 0 = r0) :
    RotationScheme.prefixMapString R 1 = min p0 r0 := by
  have ht : (List.finRange 5).take 1 = [0] := rfl
  rw [RotationScheme.prefixMapString_def, RotationScheme.prefixOrientPresString_def,
    RotationScheme.prefixOrientRevString_def, RotationScheme.prefixOrientPresString_def, ht,
    List.flatMap_singleton, List.flatMap_singleton, hp0, hr0]

private def erratumNext₁ : Fin 5 → Fin 5 → Fin 5
  | 2, 0 => 4 | 2, 4 => 1 | 2, 1 => 3 | 2, 3 => 0
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 1
  | 1, 0 => 2 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 0
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 4 | 3, 4 => 0
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 0
  | _, x => x

private def erratumNext₂ : Fin 5 → Fin 5 → Fin 5
  | 2, 0 => 1 | 2, 1 => 4 | 2, 4 => 3 | 2, 3 => 0
  | u, v => erratumNext₁ u v

private def erratumPerm : Equiv.Perm (Fin 5) where
  toFun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4
  invFun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4
  left_inv := by decide
  right_inv := by decide

private lemma k5_erratum_restrict_eq (R : (⊤ : SimpleGraph (Fin 5)).RotationScheme)
    (nxt : Fin 5 → Fin 5 → Fin 5) (hR : ∀ d : (⊤ : SimpleGraph (Fin 5)).Dart,
      (R.rot d).toProd = (d.fst, nxt d.fst d.snd))
    (d : ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(2, 4)}).Dart) (hfst2 : d.fst = 2)
    (w : Fin 5) (hw : ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(2, 4)}).Adj 2 w)
    (hc : (nxt 2 d.snd = w) ∨ (nxt 2 d.snd = 4 ∧ nxt 2 4 = w)) :
    (RotationScheme.restrictSubgraph ((⊤ : SimpleGraph (Fin 5)).deleteEdges_le {s(2, 4)}) R).rot d =
      ⟨(2, w), hw⟩ := by
  let hle := (⊤ : SimpleGraph (Fin 5)).deleteEdges_le {s(2, 4)}
  have hstep1 : (R.rot (Dart.ofLE hle d)).toProd = (2, nxt 2 d.snd) := by
    rw [hR, Dart.ofLE_fst, Dart.ofLE_snd, hfst2]
  rcases hc with h1 | ⟨h1, h2⟩
  · refine (RotationScheme.rot_restrictSubgraph_eq_iff hle R d _).mpr ⟨1, Nat.one_pos,
      Dart.ext _ _ (by rw [pow_one]; exact hstep1.trans (by rw [h1]; rfl)),
      fun j hj1 hj2 ↦ by omega⟩
  · refine (RotationScheme.rot_restrictSubgraph_eq_iff hle R d _).mpr
      ⟨2, by decide, ?_, fun j hj1 hj2 ↦ ?_⟩
    · apply Dart.ext; rw [sq, Equiv.Perm.mul_apply, hR]
      have hf1 : (R.rot (Dart.ofLE hle d)).fst = 2 := congrArg Prod.fst hstep1
      have hs1 : (R.rot (Dart.ofLE hle d)).snd = 4 := (congrArg Prod.snd hstep1).trans h1
      exact Prod.ext hf1 (by rw [hf1, hs1, h2]; rfl)
    · have hj : j = 1 := by omega
      rw [hj, pow_one, deleteEdges_adj]; intro ⟨_, hne⟩; apply hne
      have hp : (R.rot (Dart.ofLE hle d)).toProd = (2, 4) := hstep1.trans (by rw [h1])
      exact Sym2.ext fun x ↦ by rw [congrArg Prod.fst hp, congrArg Prod.snd hp]

/-- **Image-saturation counterexample on `K₅`**: on `K₅ = (⊤ : SimpleGraph (Fin 5))` with the
`3`-cycle `φ = (0 1 2)` (`0 ↦ 1 ↦ 2 ↦ 0`) and `G₀ = K₅.deleteEdges {s(2, 4)}`, both `K₅` and `G₀`
are connected and all `K₅`-edges incident to vertex `0` and to the forward image `φ 0 = 1` belong
to `G₀`, yet there exist a partial embedding `R₀ : G₀.RotationScheme` and two completions
`R₁, R₂ : K₅.RotationScheme` of `R₀` whose `φ`-pushed vertex strings, reversed vertex strings, and
`k = 1` prefix map strings all disagree. -/
theorem exists_prefixMapString_mapRotationScheme_ne_of_image_saturated :
    let K₅ : SimpleGraph (Fin 5) := ⊤
    let G₀ : SimpleGraph (Fin 5) := K₅.deleteEdges {s(2, 4)}
    let hle : G₀ ≤ K₅ := K₅.deleteEdges_le {s(2, 4)}
    ∃ (φ : K₅ ≃g K₅) (R₀ : G₀.RotationScheme) (R₁ R₂ : K₅.RotationScheme),
      K₅.Connected ∧ G₀.Connected ∧
      (∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj v u → G₀.Adj v u) ∧
      (∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj (φ v) u → G₀.Adj (φ v) u) ∧
      RotationScheme.restrictSubgraph hle R₁ = R₀ ∧
      RotationScheme.restrictSubgraph hle R₂ = R₀ ∧
      RotationScheme.vertexString (φ.mapRotationScheme R₁) 0 ≠
        RotationScheme.vertexString (φ.mapRotationScheme R₂) 0 ∧
      RotationScheme.vertexString (φ.mapRotationScheme R₁).rev 0 ≠
        RotationScheme.vertexString (φ.mapRotationScheme R₂).rev 0 ∧
      RotationScheme.prefixMapString (φ.mapRotationScheme R₁) 1 ≠
        RotationScheme.prefixMapString (φ.mapRotationScheme R₂) 1 := by
  intro K₅ G₀ hle
  let φ : K₅ ≃g K₅ := ⟨erratumPerm, erratumPerm.injective.ne_iff⟩
  let R₁ := k5RotOfNext erratumNext₁ (by decide) (by decide) (by decide)
  let R₂ := k5RotOfNext erratumNext₂ (by decide) (by decide) (by decide)
  have hconnK : K₅.Connected :=
    ⟨fun u v ↦ if huv : u = v then huv ▸ Reachable.rfl else Adj.reachable huv⟩
  have hconnG₀ : G₀.Connected := ⟨fun u v ↦ by
    have hr0 : ∀ x : Fin 5, G₀.Reachable 0 x := fun x ↦
      if hx : x = 0 then hx ▸ Reachable.rfl else Adj.reachable (by
        rw [deleteEdges_adj]; revert x hx; decide)
    exact (hr0 u).symm.trans (hr0 v)⟩
  have hsat0 : ∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj v u → G₀.Adj v u :=
    fun v hv u hadj ↦ by
      have hv0 : v = 0 := Fin.ext (by omega)
      subst hv0; rw [deleteEdges_adj]; revert u hadj; decide
  have hsat_img : ∀ v : Fin 5, v.1 < 1 → ∀ u : Fin 5, K₅.Adj (φ v) u → G₀.Adj (φ v) u :=
    fun v hv u hadj ↦ by
      have hv0 : v = 0 := Fin.ext (by omega)
      subst hv0; change G₀.Adj 1 u; rw [deleteEdges_adj]; revert u hadj; decide
  have hres : RotationScheme.restrictSubgraph hle R₁ = RotationScheme.restrictSubgraph hle R₂ := by
    apply SimpleGraph.RotationScheme.ext; apply Equiv.ext; intro d
    by_cases hfst2 : d.fst = 2
    · have hsnd_cases : d.snd = 0 ∨ d.snd = 1 ∨ d.snd = 3 := by
        have hadj := d.adj; rw [deleteEdges_adj, hfst2] at hadj
        rcases d with ⟨⟨u, w⟩, _⟩; dsimp only at hfst2 ⊢; subst hfst2; revert w hadj; decide
      rcases hsnd_cases with hs | hs | hs
      · exact (k5_erratum_restrict_eq R₁ erratumNext₁ (fun _ ↦ rfl) d hfst2 1
          (by rw [deleteEdges_adj]; decide) (Or.inr ⟨by rw [hs]; rfl, rfl⟩)).trans
          (k5_erratum_restrict_eq R₂ erratumNext₂ (fun _ ↦ rfl) d hfst2 1
            (by rw [deleteEdges_adj]; decide) (Or.inl (by rw [hs]; rfl))).symm
      · exact (k5_erratum_restrict_eq R₁ erratumNext₁ (fun _ ↦ rfl) d hfst2 3
          (by rw [deleteEdges_adj]; decide) (Or.inl (by rw [hs]; rfl))).trans
          (k5_erratum_restrict_eq R₂ erratumNext₂ (fun _ ↦ rfl) d hfst2 3
            (by rw [deleteEdges_adj]; decide) (Or.inr ⟨by rw [hs]; rfl, rfl⟩)).symm
      · exact (k5_erratum_restrict_eq R₁ erratumNext₁ (fun _ ↦ rfl) d hfst2 0
          (by rw [deleteEdges_adj]; decide) (Or.inl (by rw [hs]; rfl))).trans
          (k5_erratum_restrict_eq R₂ erratumNext₂ (fun _ ↦ rfl) d hfst2 0
            (by rw [deleteEdges_adj]; decide) (Or.inl (by rw [hs]; rfl))).symm
    · have hpow_eq : ∀ m : ℕ, (R₁.rot ^ m) (Dart.ofLE hle d) = (R₂.rot ^ m) (Dart.ofLE hle d) :=
        fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ih =>
            have hfst_m : ((R₂.rot ^ m) (Dart.ofLE hle d)).fst = d.fst := by
              clear ih; induction m with
              | zero => rfl
              | succ r ihr => rw [pow_succ', Equiv.Perm.mul_apply, R₂.fst_rot, ihr]
            rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
            apply Dart.ext; refine Prod.ext rfl ?_
            have hne2 : ((R₂.rot ^ m) (Dart.ofLE hle d)).fst ≠ 2 := hfst_m.trans_ne hfst2
            change erratumNext₁ ((R₂.rot ^ m) (Dart.ofLE hle d)).fst
                ((R₂.rot ^ m) (Dart.ofLE hle d)).snd =
              erratumNext₂ ((R₂.rot ^ m) (Dart.ofLE hle d)).fst
                ((R₂.rot ^ m) (Dart.ofLE hle d)).snd
            generalize ((R₂.rot ^ m) (Dart.ofLE hle d)).fst = a at hne2
            generalize ((R₂.rot ^ m) (Dart.ofLE hle d)).snd = b; revert a b hne2; decide
      obtain ⟨k, hk0, hkeq, hkmin⟩ :=
        (RotationScheme.rot_restrictSubgraph_eq_iff hle R₂ d
          ((RotationScheme.restrictSubgraph hle R₂).rot d)).mp rfl
      exact (RotationScheme.rot_restrictSubgraph_eq_iff hle R₁ d _).mpr
        ⟨k, hk0, (hpow_eq k).trans hkeq, fun j hj0 hjk ↦ (hpow_eq j).symm ▸ hkmin j hj0 hjk⟩
  have hv₁ : RotationScheme.vertexString (φ.mapRotationScheme R₁) 0 = [1, 4, 2, 3] :=
    k5_vertexString_of_eq _ 0 1 (by decide) (by decide)
      (fun w ↦ erratumPerm (erratumNext₁ 2 (erratumPerm.symm w))) fun d hd ↦ by
        rw [Iso.rot_mapRotationScheme_apply, SimpleGraph.Iso.dartEquiv_snd]
        change erratumPerm (erratumNext₁ (erratumPerm.symm d.fst) (erratumPerm.symm d.snd)) = _
        rw [hd]; rfl
  have hv₁_rev : RotationScheme.vertexString (φ.mapRotationScheme R₁).rev 0 = [1, 3, 2, 4] :=
    k5_vertexString_of_eq _ 0 1 (by decide) (by decide)
      (fun w ↦ erratumPerm (erratumNext₁ 2 (erratumNext₁ 2 (erratumNext₁ 2
        (erratumPerm.symm w))))) fun d hd ↦ by
        rw [Iso.rev_mapRotationScheme, Iso.rot_mapRotationScheme_apply,
          SimpleGraph.Iso.dartEquiv_snd]
        change erratumPerm (erratumNext₁ (erratumPerm.symm d.fst) (erratumNext₁
          (erratumPerm.symm d.fst) (erratumNext₁ (erratumPerm.symm d.fst)
            (erratumPerm.symm d.snd)))) = _
        rw [hd]; rfl
  have hv₂ : RotationScheme.vertexString (φ.mapRotationScheme R₂) 0 = [1, 2, 4, 3] :=
    k5_vertexString_of_eq _ 0 1 (by decide) (by decide)
      (fun w ↦ erratumPerm (erratumNext₂ 2 (erratumPerm.symm w))) fun d hd ↦ by
        rw [Iso.rot_mapRotationScheme_apply, SimpleGraph.Iso.dartEquiv_snd]
        change erratumPerm (erratumNext₂ (erratumPerm.symm d.fst) (erratumPerm.symm d.snd)) = _
        rw [hd]; rfl
  have hv₂_rev : RotationScheme.vertexString (φ.mapRotationScheme R₂).rev 0 = [1, 3, 4, 2] :=
    k5_vertexString_of_eq _ 0 1 (by decide) (by decide)
      (fun w ↦ erratumPerm (erratumNext₂ 2 (erratumNext₂ 2 (erratumNext₂ 2
        (erratumPerm.symm w))))) fun d hd ↦ by
        rw [Iso.rev_mapRotationScheme, Iso.rot_mapRotationScheme_apply,
          SimpleGraph.Iso.dartEquiv_snd]
        change erratumPerm (erratumNext₂ (erratumPerm.symm d.fst) (erratumNext₂
          (erratumPerm.symm d.fst) (erratumNext₂ (erratumPerm.symm d.fst)
            (erratumPerm.symm d.snd)))) = _
        rw [hd]; rfl
  have hp₁ : RotationScheme.prefixMapString (φ.mapRotationScheme R₁) 1 = [1, 3, 2, 4] := by
    rw [k5_prefixMapString_one_of_vs _ hv₁ hv₁_rev]; decide
  have hp₂ : RotationScheme.prefixMapString (φ.mapRotationScheme R₂) 1 = [1, 2, 4, 3] := by
    rw [k5_prefixMapString_one_of_vs _ hv₂ hv₂_rev]; decide
  refine ⟨φ, RotationScheme.restrictSubgraph hle R₁, R₁, R₂, hconnK, hconnG₀, hsat0, hsat_img,
    rfl, hres.symm, ?_, ?_, ?_⟩
  · rw [hv₁, hv₂]; decide
  · rw [hv₁_rev, hv₂_rev]; decide
  · rw [hp₁, hp₂]; decide

section PrefixLaws

variable {n : ℕ} {G₀ G : SimpleGraph (Fin n)}

/-- **Preimage-saturation invariance of pushed prefix strings**: when all `G`-edges incident to
`φ.symm v` (`v.1 < k`) belong to `G₀ ≤ G`,
`RotationScheme.prefixOrientPresString (φ.mapRotationScheme R) k`,
`RotationScheme.prefixOrientRevString (φ.mapRotationScheme R) k`, and
`RotationScheme.prefixMapString (φ.mapRotationScheme R) k` are uniquely determined by `R₀` across
all completions `R` of `R₀`. -/
theorem RotationScheme.prefixStrings_mapRotationScheme_congr_of_preimage_saturated {hle : G₀ ≤ G}
    {R₁ R₂ : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR₁ : RotationScheme.restrictSubgraph hle R₁ = R₀)
    (hR₂ : RotationScheme.restrictSubgraph hle R₂ = R₀) (φ : G ≃g G) (k : ℕ)
    (hsat : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u) :
    RotationScheme.prefixOrientPresString (φ.mapRotationScheme R₁) k =
        RotationScheme.prefixOrientPresString (φ.mapRotationScheme R₂) k ∧
      RotationScheme.prefixOrientRevString (φ.mapRotationScheme R₁) k =
        RotationScheme.prefixOrientRevString (φ.mapRotationScheme R₂) k ∧
      RotationScheme.prefixMapString (φ.mapRotationScheme R₁) k =
        RotationScheme.prefixMapString (φ.mapRotationScheme R₂) k :=
  ⟨(RotationScheme.prefixOrientPresString_mapRotationScheme_eq_aut hR₁ φ k hsat).trans
      (RotationScheme.prefixOrientPresString_mapRotationScheme_eq_aut hR₂ φ k hsat).symm,
   (RotationScheme.prefixOrientRevString_mapRotationScheme_eq_aut hR₁ φ k hsat).trans
      (RotationScheme.prefixOrientRevString_mapRotationScheme_eq_aut hR₂ φ k hsat).symm,
   (RotationScheme.prefixMapString_mapRotationScheme_eq_aut hR₁ φ k hsat).trans
      (RotationScheme.prefixMapString_mapRotationScheme_eq_aut hR₂ φ k hsat).symm⟩

/-- **Image-saturation invariance of inverse-pushed prefix strings**: when all `G`-edges incident
to `φ v` (`v.1 < k`) belong to `G₀ ≤ G`, the inverse pushforward `φ.symm.mapRotationScheme R` has
all three `k`-prefixes uniquely determined by `R₀` across all completions `R` of `R₀`. -/
theorem RotationScheme.prefixStrings_symm_mapRotationScheme_congr_of_image_saturated {hle : G₀ ≤ G}
    {R₁ R₂ : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR₁ : RotationScheme.restrictSubgraph hle R₁ = R₀)
    (hR₂ : RotationScheme.restrictSubgraph hle R₂ = R₀) (φ : G ≃g G) (k : ℕ)
    (hsat_img : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ v) u → G₀.Adj (φ v) u) :
    RotationScheme.prefixOrientPresString (φ.symm.mapRotationScheme R₁) k =
        RotationScheme.prefixOrientPresString (φ.symm.mapRotationScheme R₂) k ∧
      RotationScheme.prefixOrientRevString (φ.symm.mapRotationScheme R₁) k =
        RotationScheme.prefixOrientRevString (φ.symm.mapRotationScheme R₂) k ∧
      RotationScheme.prefixMapString (φ.symm.mapRotationScheme R₁) k =
        RotationScheme.prefixMapString (φ.symm.mapRotationScheme R₂) k :=
  RotationScheme.prefixStrings_mapRotationScheme_congr_of_preimage_saturated hR₁ hR₂ φ.symm k
    hsat_img

/-- Testing `φ.symm.mapRotationScheme R` across all `φ : G ≃g G` is equivalent to
`RotationScheme.IsCanonicalRep R`. -/
theorem RotationScheme.isCanonicalRep_iff_forall_symm_le (R : G.RotationScheme) :
    RotationScheme.IsCanonicalRep R ↔
      ∀ φ : G ≃g G,
        RotationScheme.mapString R ≤ RotationScheme.mapString (φ.symm.mapRotationScheme R) := by
  rw [RotationScheme.isCanonicalRep_iff_forall_le]
  exact ⟨fun h φ ↦ h φ.symm, fun h φ ↦ h φ.symm⟩

/-- **Involution specialization (`φ * φ = 1`)**: when `φ : G ≃g G` is an involution, image
saturation at `φ v` (`v.1 < k`) uniquely determines `φ.mapRotationScheme R` on all three
`k`-prefixes across completions `R` of `R₀`. -/
theorem RotationScheme.prefixStrings_mapRotationScheme_congr_of_mul_self_eq_one {hle : G₀ ≤ G}
    {R₁ R₂ : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR₁ : RotationScheme.restrictSubgraph hle R₁ = R₀)
    (hR₂ : RotationScheme.restrictSubgraph hle R₂ = R₀) {φ : G ≃g G} (hinv : φ * φ = 1) (k : ℕ)
    (hsat_img : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ v) u → G₀.Adj (φ v) u) :
    RotationScheme.prefixOrientPresString (φ.mapRotationScheme R₁) k =
        RotationScheme.prefixOrientPresString (φ.mapRotationScheme R₂) k ∧
      RotationScheme.prefixOrientRevString (φ.mapRotationScheme R₁) k =
        RotationScheme.prefixOrientRevString (φ.mapRotationScheme R₂) k ∧
      RotationScheme.prefixMapString (φ.mapRotationScheme R₁) k =
        RotationScheme.prefixMapString (φ.mapRotationScheme R₂) k := by
  have hsymm : φ.symm = φ := by
    apply RelIso.ext; intro v
    have hv := DFunLike.congr_fun hinv (φ.symm v)
    change φ (φ (φ.symm v)) = φ.symm v at hv
    rw [φ.apply_symm_apply] at hv; exact hv.symm
  exact RotationScheme.prefixStrings_mapRotationScheme_congr_of_preimage_saturated hR₁ hR₂ φ k
    (hsymm.symm ▸ hsat_img)

/-- **Early prefix-pruning non-canonicity**: if vertices `< k` and their `φ.symm`-preimages are
saturated in `G₀ ≤ G` and `RotationScheme.autPrefixMapString R₀ φ k hsatφ <
RotationScheme.prefixMapString R₀ k`, then for every completion `R` of `R₀`
(`RotationScheme.restrictSubgraph hle R = R₀`),
`RotationScheme.mapString (φ.mapRotationScheme R) < RotationScheme.mapString R` and
`¬ RotationScheme.IsCanonicalRep R`. -/
theorem RotationScheme.prefix_pruning_not_isCanonicalRep {hle : G₀ ≤ G} {R₀ : G₀.RotationScheme}
    {φ : G ≃g G} {k : ℕ}
    (hsat₀ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u)
    (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u)
    (hlt : RotationScheme.autPrefixMapString R₀ φ k hsatφ < RotationScheme.prefixMapString R₀ k)
    {R : G.RotationScheme} (hR : RotationScheme.restrictSubgraph hle R = R₀) :
    RotationScheme.mapString (φ.mapRotationScheme R) < RotationScheme.mapString R ∧
      ¬ RotationScheme.IsCanonicalRep R := by
  have htake : (RotationScheme.mapString (φ.mapRotationScheme R)).take (prefixLength G k) <
      (RotationScheme.mapString R).take (prefixLength G k) := by
    rw [RotationScheme.mapString_take_prefixLength, RotationScheme.mapString_take_prefixLength,
      RotationScheme.prefixMapString_mapRotationScheme_eq_aut hR φ k hsatφ,
      (RotationScheme.prefixStrings_eq_of_restrictSubgraph_eq hR hsat₀).2.2]
    exact hlt
  have hmap_lt := list_lt_of_take_lt htake
  exact ⟨hmap_lt, fun hcan ↦
    not_lt_of_ge ((RotationScheme.isCanonicalRep_iff_forall_le R).mp hcan φ) hmap_lt⟩

/-- **Prefix automorphism elimination**: if
`RotationScheme.prefixMapString R₀ k < RotationScheme.autPrefixMapString R₀ φ k hsatφ`, then every
completion `R` of `R₀` satisfies
`RotationScheme.mapString R < RotationScheme.mapString (φ.mapRotationScheme R)`, so `φ` can be
permanently removed from any candidate automorphism set `Φ : Set (G ≃g G)`. -/
theorem RotationScheme.prefix_automorphism_elimination {hle : G₀ ≤ G} {R₀ : G₀.RotationScheme}
    {φ : G ≃g G} {k : ℕ}
    (hsat₀ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u)
    (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u)
    (hlt : RotationScheme.prefixMapString R₀ k < RotationScheme.autPrefixMapString R₀ φ k hsatφ)
    {R : G.RotationScheme} (hR : RotationScheme.restrictSubgraph hle R = R₀) (Φ : Set (G ≃g G)) :
    RotationScheme.mapString R < RotationScheme.mapString (φ.mapRotationScheme R) ∧
      ((∀ ψ ∈ Φ, RotationScheme.mapString R ≤ RotationScheme.mapString (ψ.mapRotationScheme R)) ↔
        ∀ ψ ∈ Φ \ {φ},
          RotationScheme.mapString R ≤ RotationScheme.mapString (ψ.mapRotationScheme R)) := by
  have htake : (RotationScheme.mapString R).take (prefixLength G k) <
      (RotationScheme.mapString (φ.mapRotationScheme R)).take (prefixLength G k) := by
    rw [RotationScheme.mapString_take_prefixLength, RotationScheme.mapString_take_prefixLength,
      (RotationScheme.prefixStrings_eq_of_restrictSubgraph_eq hR hsat₀).2.2,
      RotationScheme.prefixMapString_mapRotationScheme_eq_aut hR φ k hsatφ]
    exact hlt
  have hmap_lt := list_lt_of_take_lt htake
  refine ⟨hmap_lt, ⟨fun h ψ hψ ↦ h ψ hψ.1, fun h ψ hψ ↦ ?_⟩⟩
  by_cases hφ : ψ = φ
  · exact hφ ▸ le_of_lt hmap_lt
  · exact h ψ ⟨hψ, hφ⟩

/-- Canonicity equivalence after eliminating `φ` from an active candidate set `Φ` whose complement
is already dominated. -/
theorem RotationScheme.isCanonicalRep_iff_of_prefix_lt {hle : G₀ ≤ G} {R₀ : G₀.RotationScheme}
    {φ : G ≃g G} {k : ℕ}
    (hsat₀ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u)
    (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u)
    (hlt : RotationScheme.prefixMapString R₀ k < RotationScheme.autPrefixMapString R₀ φ k hsatφ)
    {R : G.RotationScheme} (hR : RotationScheme.restrictSubgraph hle R = R₀) {Φ : Set (G ≃g G)}
    (hout : ∀ ψ : G ≃g G, ψ ∉ Φ →
      RotationScheme.mapString R ≤ RotationScheme.mapString (ψ.mapRotationScheme R)) :
    RotationScheme.IsCanonicalRep R ↔
      ∀ ψ ∈ Φ \ {φ},
        RotationScheme.mapString R ≤ RotationScheme.mapString (ψ.mapRotationScheme R) := by
  classical
  rw [RotationScheme.isCanonicalRep_iff_forall_le,
    ← (RotationScheme.prefix_automorphism_elimination hsat₀ hsatφ hlt hR Φ).2]
  exact ⟨fun h ψ _ ↦ h ψ, fun h ψ ↦ if hψ : ψ ∈ Φ then h ψ hψ else hout ψ hψ⟩

/-- **Equal-prefix suffix comparison**: if
`RotationScheme.prefixMapString R₀ k = RotationScheme.autPrefixMapString R₀ φ k hsatφ`, then for
every completion `R` of `R₀` (`RotationScheme.restrictSubgraph hle R = R₀`), comparing
`RotationScheme.mapString R` with `RotationScheme.mapString (φ.mapRotationScheme R)` is equivalent
to comparing only the suffixes `RotationScheme.suffixMapString R k` and
`RotationScheme.suffixMapString (φ.mapRotationScheme R) k` starting after the first `k` vertices.
-/
theorem RotationScheme.prefix_equal_suffix_le_iff {hle : G₀ ≤ G} {R₀ : G₀.RotationScheme}
    {φ : G ≃g G} {k : ℕ}
    (hsat₀ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj v u → G₀.Adj v u)
    (hsatφ : ∀ v : Fin n, v.1 < k → ∀ u : Fin n, G.Adj (φ.symm v) u → G₀.Adj (φ.symm v) u)
    (heq : RotationScheme.prefixMapString R₀ k = RotationScheme.autPrefixMapString R₀ φ k hsatφ)
    {R : G.RotationScheme} (hR : RotationScheme.restrictSubgraph hle R = R₀) :
    RotationScheme.mapString R ≤ RotationScheme.mapString (φ.mapRotationScheme R) ↔
      RotationScheme.suffixMapString R k ≤
        RotationScheme.suffixMapString (φ.mapRotationScheme R) k := by
  have htake : (RotationScheme.mapString R).take (prefixLength G k) =
      (RotationScheme.mapString (φ.mapRotationScheme R)).take (prefixLength G k) := by
    rw [RotationScheme.mapString_take_prefixLength, RotationScheme.mapString_take_prefixLength,
      (RotationScheme.prefixStrings_eq_of_restrictSubgraph_eq hR hsat₀).2.2,
      RotationScheme.prefixMapString_mapRotationScheme_eq_aut hR φ k hsatφ, heq]
  exact list_le_iff_drop_le_of_take_eq htake

/-- At any vertex `v` of degree at least `3` in `G : SimpleGraph (Fin n)`, the
orientation-preserving and orientation-reversing vertex strings `RotationScheme.vertexString R v`
and `RotationScheme.vertexString R.rev v` are strictly distinct. -/
theorem RotationScheme.vertexString_ne_rev_of_three_le_degree [DecidableRel G.Adj]
    (R : G.RotationScheme) {v : Fin n} (hdeg : 3 ≤ G.degree v) :
    RotationScheme.vertexString R v ≠ RotationScheme.vertexString R.rev v := by
  intro heq
  have hrot := (RotationScheme.vertexString_eq_iff_rot_eq R R.rev v).mp heq
  rw [← G.card_neighborFinset_eq_degree] at hdeg
  obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < (G.neighborFinset v).card)
  let d₁ : G.Dart := ⟨(v, w₁), (G.mem_neighborFinset v w₁).mp hw₁⟩
  let d₂ : G.Dart := ⟨(v, w₂), (G.mem_neighborFinset v w₂).mp hw₂⟩
  let d₃ : G.Dart := ⟨(v, w₃), (G.mem_neighborFinset v w₃).mp hw₃⟩
  have hpow : ∀ m : ℕ, (R.rot ^ m) d₁ = (R.rev.rot ^ m) d₁ := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hfst : ((R.rev.rot ^ m) d₁).fst = v := by
        clear ih; induction m with
        | zero => rfl
        | succ r ihr => rw [pow_succ', Equiv.Perm.mul_apply, R.rev.fst_rot, ihr]
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hrot _ hfst]
  have hsame :
      RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ↔
        RotationScheme.RespectsThreeDartOrder R.rev d₁ d₂ d₃ := by
    simp only [RotationScheme.respectsThreeDartOrder_def, hpow]
  exact iff_not_self (hsame.trans (RotationScheme.respectsThreeDartOrder_rev_iff R
    (fun h ↦ h₁₂ (congrArg (·.snd) h)) (fun h ↦ h₁₃ (congrArg (·.snd) h))
    (fun h ↦ h₂₃ (congrArg (·.snd) h)) rfl rfl))

private lemma take_one_finRange {n : ℕ} (hn : 0 < n) :
    (List.finRange n).take 1 = [⟨0, hn⟩] :=
  List.ext_getElem (by simp [Nat.min_eq_left hn]) fun i hi _ ↦ by
    have hi0 : i = 0 := by simp [Nat.min_eq_left hn] at hi; omega
    subst hi0; simp

/-- When vertex `0` (`⟨0, hn⟩`) has degree at least `3` in `G` and all its `G`-incident edges
belong to `G₀ ≤ G`, `RotationScheme.vertexString R₀ ⟨0, hn⟩ ≠
RotationScheme.vertexString R₀.rev ⟨0, hn⟩`. -/
theorem RotationScheme.vertexString_zero_ne_rev_of_saturated (hn : 0 < n) [DecidableRel G.Adj]
    (hle : G₀ ≤ G) (hdeg : 3 ≤ G.degree ⟨0, hn⟩)
    (hsat : ∀ w : Fin n, G.Adj ⟨0, hn⟩ w → G₀.Adj ⟨0, hn⟩ w) (R₀ : G₀.RotationScheme) :
    RotationScheme.vertexString R₀ ⟨0, hn⟩ ≠ RotationScheme.vertexString R₀.rev ⟨0, hn⟩ := by
  obtain ⟨R, hR⟩ := RotationScheme.exists_restrictSubgraph_eq hle R₀
  rw [← RotationScheme.vertexString_eq_of_restrictSubgraph_eq hR hsat,
     ← RotationScheme.vertexString_rev_eq_of_restrictSubgraph_eq hR hsat]
  exact RotationScheme.vertexString_ne_rev_of_three_le_degree R hdeg

/-- **Vertex-`0` orientation determination (orientation-preserving branch)**: once all `G`-edges
incident to vertex `0` (`⟨0, hn⟩`) belong to `G₀ ≤ G` and
`RotationScheme.vertexString R₀ ⟨0, hn⟩ < RotationScheme.vertexString R₀.rev ⟨0, hn⟩`, every
completion `R` of `R₀` satisfies `RotationScheme.orientPresString R <
RotationScheme.orientRevString R`, `RotationScheme.mapString R = RotationScheme.orientPresString R`,
and `RotationScheme.suffixMapString R k = RotationScheme.suffixOrientPresString R k` for all
`1 ≤ k`. -/
theorem RotationScheme.orientPresString_lt_and_mapString_eq_of_vertexZero_lt (hn : 0 < n)
    {hle : G₀ ≤ G} {R₀ : G₀.RotationScheme}
    (hsat : ∀ w : Fin n, G.Adj ⟨0, hn⟩ w → G₀.Adj ⟨0, hn⟩ w)
    (hlt : RotationScheme.vertexString R₀ ⟨0, hn⟩ < RotationScheme.vertexString R₀.rev ⟨0, hn⟩)
    {R : G.RotationScheme} (hR : RotationScheme.restrictSubgraph hle R = R₀) :
    RotationScheme.orientPresString R < RotationScheme.orientRevString R ∧
      RotationScheme.mapString R = RotationScheme.orientPresString R ∧
      ∀ k : ℕ, 1 ≤ k →
        RotationScheme.suffixMapString R k = RotationScheme.suffixOrientPresString R k := by
  have htake : (RotationScheme.orientPresString R).take (prefixLength G 1) <
      (RotationScheme.orientRevString R).take (prefixLength G 1) := by
    rw [RotationScheme.orientPresString_take_prefixLength,
      RotationScheme.orientRevString_take_prefixLength,
      RotationScheme.prefixOrientPresString_def, RotationScheme.prefixOrientRevString_def,
      RotationScheme.prefixOrientPresString_def, take_one_finRange hn,
      List.flatMap_singleton, List.flatMap_singleton,
      RotationScheme.vertexString_eq_of_restrictSubgraph_eq hR hsat,
      RotationScheme.vertexString_rev_eq_of_restrictSubgraph_eq hR hsat]
    exact hlt
  have horient := list_lt_of_take_lt htake
  have hmap : RotationScheme.mapString R = RotationScheme.orientPresString R := by
    rw [RotationScheme.mapString_def]; exact min_eq_left (le_of_lt horient)
  refine ⟨horient, hmap, fun k _ ↦ ?_⟩
  rw [RotationScheme.suffixMapString_def, hmap,
    RotationScheme.orientPresString_eq_prefix_append_suffix R k,
    List.drop_left' (RotationScheme.length_prefixOrientPresString R k)]

/-- **Vertex-`0` orientation determination (orientation-reversing branch)**: once all `G`-edges
incident to vertex `0` (`⟨0, hn⟩`) belong to `G₀ ≤ G` and
`RotationScheme.vertexString R₀.rev ⟨0, hn⟩ < RotationScheme.vertexString R₀ ⟨0, hn⟩`, every
completion `R` of `R₀` satisfies `RotationScheme.orientRevString R <
RotationScheme.orientPresString R`, `RotationScheme.mapString R = RotationScheme.orientRevString R`,
and `RotationScheme.suffixMapString R k = RotationScheme.suffixOrientRevString R k` for all
`1 ≤ k`. -/
theorem RotationScheme.orientRevString_lt_and_mapString_eq_of_rev_vertexZero_lt (hn : 0 < n)
    {hle : G₀ ≤ G} {R₀ : G₀.RotationScheme}
    (hsat : ∀ w : Fin n, G.Adj ⟨0, hn⟩ w → G₀.Adj ⟨0, hn⟩ w)
    (hlt : RotationScheme.vertexString R₀.rev ⟨0, hn⟩ < RotationScheme.vertexString R₀ ⟨0, hn⟩)
    {R : G.RotationScheme} (hR : RotationScheme.restrictSubgraph hle R = R₀) :
    RotationScheme.orientRevString R < RotationScheme.orientPresString R ∧
      RotationScheme.mapString R = RotationScheme.orientRevString R ∧
      ∀ k : ℕ, 1 ≤ k →
        RotationScheme.suffixMapString R k = RotationScheme.suffixOrientRevString R k := by
  have hrev := RotationScheme.orientPresString_lt_and_mapString_eq_of_vertexZero_lt hn hsat
    (by rwa [R₀.rev_rev])
    ((RotationScheme.restrictSubgraph_rev hle R).trans
      (congrArg SimpleGraph.RotationScheme.rev hR))
  rw [RotationScheme.orientRevString_rev, RotationScheme.mapString_rev,
    ← RotationScheme.orientRevString_def] at hrev
  refine ⟨hrev.1, hrev.2.1, fun k hk ↦ ?_⟩
  rw [← RotationScheme.suffixMapString_rev, hrev.2.2 k hk,
    ← RotationScheme.suffixOrientRevString_def]

end PrefixLaws

end ErratumAndPrefixLaws

end Papers.arxiv_2408_16512


