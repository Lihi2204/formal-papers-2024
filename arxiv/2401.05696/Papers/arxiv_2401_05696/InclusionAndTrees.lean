module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05696.Basic
public import Papers.arxiv_2401_05696.Examples
public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Inclusion-Exclusion and Co-Polynomial Trees

Formalization of Proposition 2.2 (`prop:inclusion-exclusion`) and the non-uniqueness examples in
Section 2 (`sec:basics`, lines 144–154 and 203–266) of `arXiv:2401.05696` (*General Position
Polynomials* by Vesna Iršič, Sandi Klavžar, Gregor Rus, and James Tuite) under standard Lean
axioms:

1. **Inclusion-exclusion (Proposition 2.2)**: `IsMaximalGeneralPositionSet` and
   `generalPositionPoly_eq_inclusionExclusion`.
2. **Non-uniqueness for graphs (`P_4` vs `C_4`)**: `pathGraph_four_cycleGraph_four_coPolynomial`.
3. **Co-polynomial non-isomorphic spider trees**: general formula for 3-arm `spiderGraph`,
   repaired infinite co-polynomial non-isomorphic tree family `(12k, 4k, 3k)` vs `(9k, 8k, 2k)`
   on `19k + 1` vertices, and literal `P_{13k}, P_{5k}, P_{4k}` disproof at `k = 2`.

## Main declarations

- `Papers.arxiv_2401_05696.IsMaximalGeneralPositionSet`,
  `Papers.arxiv_2401_05696.isMaximalGeneralPositionSet_def`,
  `Papers.arxiv_2401_05696.isMaximalGeneralPositionSet_iff`,
  `Papers.arxiv_2401_05696.Iso.isMaximalGeneralPositionSet_image_iff`,
  `Papers.arxiv_2401_05696.exists_maximal_generalPositionSet_superset`,
  `Papers.arxiv_2401_05696.generalPositionPoly_eq_inclusionExclusion`
- `Papers.arxiv_2401_05696.pathGraph_four_cycleGraph_four_coPolynomial`
- `Papers.arxiv_2401_05696.isGeneralPositionSet_spiderGraph_three_iff`,
  `Papers.arxiv_2401_05696.generalPositionNum_spiderGraph_three`,
  `Papers.arxiv_2401_05696.generalPositionPoly_spiderGraph_three`,
  `Papers.arxiv_2401_05696.isEmpty_spiderGraph_three_iso_of_min_lt`
- `Papers.arxiv_2401_05696.spiderTreeOne`, `Papers.arxiv_2401_05696.spiderTreeTwo`,
  `Papers.arxiv_2401_05696.card_spiderTreeOne`,
  `Papers.arxiv_2401_05696.card_spiderTreeTwo`,
  `Papers.arxiv_2401_05696.spiderTree_card_eq_twenty_mul_iff`,
  `Papers.arxiv_2401_05696.literalSpiderTreeOne`,
  `Papers.arxiv_2401_05696.literalSpiderTreeTwo`,
  `Papers.arxiv_2401_05696.spiderTreeOne_spiderTreeTwo_coPolynomial`,
  `Papers.arxiv_2401_05696.literalSpiderTreeOne_two_disproof`,
  `Papers.arxiv_2401_05696.literalSpiderTree_one_eq`,
  `Papers.arxiv_2401_05696.extra_coPolynomial_spiderTrees`

## Source correspondence

- `main.tex` (Section 2, lines 144–154 and 203–266):
  - Proposition 2.2 (`prop:inclusion-exclusion`, lines 146–154)
  - Non-uniqueness (`P_4` vs `C_4`, line 203; spider trees `T_1^(k)`, `T_2^(k)`,
    `fig:two-trees`, lines 203–266; `(15, 6, 4)` vs `(12, 10, 3)` on `26` vertices, line 265)

## Formalization Notes

- For `k ≥ 2`, the literal phrasing identifying one leaf of `P_{13k}, P_{5k}, P_{4k}` and
  `P_{10k}, P_{9k}, P_{3k}` yields `22k - 2` vertices (`42 ≠ 40` at `k = 2`) and unequal
  `x^3` coefficients (`1575 ≠ 1615` at `k = 2`); the true arm lengths `(12k, 4k, 3k)` and
  `(9k, 8k, 2k)` give `19k + 1` vertices (equal to `20k` only for `k = 1`) and equal polynomials
  for all `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

section InclusionExclusion

private lemma sum_X_pow_card_powerset {V : Type*} (A : Finset V) :
    ∑ S ∈ A.powerset, (Polynomial.X : Polynomial ℤ) ^ S.card = (1 + Polynomial.X) ^ A.card := by
  classical
  ext k
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, add_comm (1 : Polynomial ℤ),
    Polynomial.coeff_X_add_one_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : A.powerset.filter (fun S ↦ k = S.card) = A.powersetCard k := by
    ext S; simp [Finset.mem_powersetCard, eq_comm]
  rw [h, Finset.card_powersetCard]

/-- A vertex subset `S` of `G` is a *maximal general position set* if it is a general position set
and admits no strictly larger general position superset. -/
def IsMaximalGeneralPositionSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  IsGeneralPositionSet G S ∧ ∀ T : Set V, S ⊆ T → IsGeneralPositionSet G T → T = S

/-- Definitional unfolding of `IsMaximalGeneralPositionSet`. -/
theorem isMaximalGeneralPositionSet_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsMaximalGeneralPositionSet G S =
      (IsGeneralPositionSet G S ∧ ∀ T : Set V, S ⊆ T → IsGeneralPositionSet G T → T = S) := by
  rfl

/-- Characterization of `IsMaximalGeneralPositionSet`. -/
theorem isMaximalGeneralPositionSet_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsMaximalGeneralPositionSet G S ↔
      IsGeneralPositionSet G S ∧ ∀ T : Set V, S ⊆ T → IsGeneralPositionSet G T → T = S := by
  rw [isMaximalGeneralPositionSet_def]

/-- Graph isomorphisms preserve and reflect maximal general position sets. -/
theorem Iso.isMaximalGeneralPositionSet_image_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    IsMaximalGeneralPositionSet H (e '' S) ↔ IsMaximalGeneralPositionSet G S := by
  simp only [isMaximalGeneralPositionSet_iff, Iso.isGeneralPositionSet_image_iff]
  refine ⟨fun ⟨hgp, hmax⟩ ↦ ⟨hgp, fun T hST hT ↦ e.injective.image_injective
    (hmax (e '' T) (Set.image_mono hST) ((Iso.isGeneralPositionSet_image_iff e T).mpr hT))⟩,
    fun ⟨hgp, hmax⟩ ↦ ⟨hgp, fun T hST hT ↦ ?_⟩⟩
  have hsub : S ⊆ e.symm '' T := fun x hx ↦ ⟨e x, hST ⟨x, hx, rfl⟩, by simp⟩
  have hEq := hmax (e.symm '' T) hsub ((Iso.isGeneralPositionSet_image_iff e.symm T).mpr hT)
  ext y; exact ⟨fun hy ↦ ⟨e.symm y, hEq ▸ ⟨y, hy, rfl⟩, by simp⟩, fun hy ↦ hST hy⟩

/-- Every general position set of a finite simple graph is contained in a maximal general position
set. -/
theorem exists_maximal_generalPositionSet_superset {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : IsGeneralPositionSet G (S : Set V)) :
    ∃ M : Finset V, S ⊆ M ∧ IsMaximalGeneralPositionSet G (M : Set V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let F : Finset (Finset V) :=
    Finset.univ.filter (fun T : Finset V ↦ S ⊆ T ∧ IsGeneralPositionSet G (T : Set V))
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image F Finset.card ⟨S, by simp [F, hS]⟩
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hM
  refine ⟨M, hM.1, hM.2, fun T hMT hT ↦ ?_⟩
  let Tf : Finset V := T.toFinset
  have hTf_coe : (Tf : Set V) = T := Set.coe_toFinset T
  have hMTf : M ⊆ Tf := fun x hx ↦ by rw [← Finset.mem_coe, hTf_coe]; exact hMT hx
  have hle : Tf.card ≤ M.card := hMmax Tf (by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hTf_coe]
    exact ⟨hM.1.trans hMTf, hT⟩)
  rw [← hTf_coe, ← Finset.eq_of_subset_of_card_le hMTf hle]

private lemma sum_Icc_neg_one_pow_mul_choose {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (m.choose k : ℤ) = 1 := by
  have hsplit :
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (m.choose k : ℤ) =
        ∑ k ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (k - 1) * (m.choose k : ℤ) := by
    symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmn) fun k hk hnot ↦ ?_
    simp only [Finset.mem_Icc] at hk hnot
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hsplit]
  have hbin : (1 + (-1 : ℤ)) ^ m =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) := by
    rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [add_neg_cancel, zero_pow (by omega : m ≠ 0), Finset.sum_range_succ'] at hbin
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
  have hshift :
      ∑ k ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (k - 1) * (m.choose k : ℤ) =
        - ∑ k ∈ Finset.range m, (-1 : ℤ) ^ (k + 1) * (m.choose (k + 1) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]; ring)
  rw [hshift]; linarith

/-- If `X : Fin n → Finset V` enumerates the maximal general position sets of a finite simple
graph `G` (so `S` is a maximal general position set iff `S = X i` for some `i`), then `1 ≤ n`
and `generalPositionPoly G` is given by inclusion-exclusion over all nonempty subfamilies of `X`.
-/
theorem generalPositionPoly_eq_inclusionExclusion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (X : Fin n → Finset V)
    (hX_range :
      ∀ S : Finset V, IsMaximalGeneralPositionSet G (S : Set V) ↔ ∃ i : Fin n, X i = S) :
    1 ≤ n ∧
      generalPositionPoly G =
        ∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (k - 1)) •
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (1 + Polynomial.X) ^
              (Finset.univ.filter (fun v : V ↦ ∀ i ∈ I, v ∈ X i)).card := by
  classical
  have hn1 : 1 ≤ n := by
    obtain ⟨M, _, hM⟩ := exists_maximal_generalPositionSet_superset
      (G := G) (S := (∅ : Finset V)) (by simp)
    obtain ⟨i, _⟩ := (hX_range M).mp hM; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine ⟨hn1, ?_⟩
  let cap : Finset (Fin n) → Finset V := fun I ↦ Finset.univ.filter (fun v : V ↦ ∀ i ∈ I, v ∈ X i)
  let J : Finset V → Finset (Fin n) := fun S ↦ Finset.univ.filter (fun i : Fin n ↦ S ⊆ X i)
  have hmem_cap : ∀ (I : Finset (Fin n)) (S : Finset V), S ∈ (cap I).powerset ↔ I ⊆ J S := by
    intro I S; simp only [cap, J, Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h i hi v hv ↦ h hv i hi, fun h v hv i hi ↦ h hi hv⟩
  have hrhs :
      ∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (k - 1)) •
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (1 + Polynomial.X) ^ (cap I).card =
      ∑ S : Finset V,
          (∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (((J S).powersetCard k).card : ℤ)) •
            (Polynomial.X : Polynomial ℤ) ^ S.card := by
    calc
      ∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (k - 1)) •
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (1 + Polynomial.X) ^ (cap I).card
        = ∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (k - 1)) •
            ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∑ S : Finset V, if I ⊆ J S then (Polynomial.X : Polynomial ℤ) ^ S.card else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ congrArg _ <| Finset.sum_congr rfl fun I _ ↦ ?_
          rw [← sum_X_pow_card_powerset, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext S; simp [hmem_cap]) (fun _ _ ↦ rfl)
      _ = ∑ k ∈ Finset.Icc 1 n, ∑ S : Finset V,
            ((-1 : ℤ) ^ (k - 1) * (((J S).powersetCard k).card : ℤ)) •
              (Polynomial.X : Polynomial ℤ) ^ S.card := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const,
            show ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I ↦ I ⊆ J S) =
              (J S).powersetCard k from by ext I; simp [Finset.mem_powersetCard, and_comm],
            ← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
      _ = ∑ S : Finset V,
            (∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (((J S).powersetCard k).card : ℤ)) •
              (Polynomial.X : Polynomial ℤ) ^ S.card := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_smul.symm
  rw [hrhs, generalPositionPoly_eq_sum_filter, Finset.sum_filter]; symm
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hgp : IsGeneralPositionSet G (S : Set V)
  · simp only [hgp, ↓reduceIte]
    obtain ⟨M, hSM, hM⟩ := exists_maximal_generalPositionSet_superset hgp
    obtain ⟨i₀, hi₀⟩ := (hX_range M).mp hM
    rw [show ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (((J S).powersetCard k).card : ℤ) = 1
      from by
        simp only [Finset.card_powersetCard]
        exact sum_Icc_neg_one_pow_mul_choose (Finset.card_pos.mpr ⟨i₀, by simp [J, hi₀, hSM]⟩)
          (by simpa using (J S).card_le_univ), one_smul]
  · simp only [hgp, ↓reduceIte]
    have hJempty : J S = ∅ := by
      ext i; simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hsub
      exact hgp (((hX_range (X i)).mpr ⟨i, rfl⟩).1.subset (Finset.coe_subset.mpr hsub))
    rw [show ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (((J S).powersetCard k).card : ℤ) = 0
      from by
        rw [hJempty]; refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_Icc] at hk
        rw [Finset.card_powersetCard, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]; simp,
      zero_smul]

end InclusionExclusion

section NonUniqueness

/-- `pathGraph 4` and `cycleGraph 4` have the same general position polynomial `1 + 4x + 6x^2`,
yet are non-isomorphic. -/
theorem pathGraph_four_cycleGraph_four_coPolynomial :
    generalPositionPoly (pathGraph 4) = 1 + (4 : ℤ) • Polynomial.X + (6 : ℤ) • Polynomial.X ^ 2 ∧
      generalPositionPoly (cycleGraph 4) =
        1 + (4 : ℤ) • Polynomial.X + (6 : ℤ) • Polynomial.X ^ 2 ∧
      IsEmpty (pathGraph 4 ≃g cycleGraph 4) := by
  have hp : generalPositionPoly (pathGraph 4) =
      1 + (4 : ℤ) • Polynomial.X + (6 : ℤ) • Polynomial.X ^ 2 := by
    simpa [show (4 : ℕ).choose 2 = 6 by decide] using
      generalPositionPoly_pathGraph (n := 4)
  have hc : generalPositionPoly (cycleGraph 4) =
      1 + (4 : ℤ) • Polynomial.X + (6 : ℤ) • Polynomial.X ^ 2 := by
    have h := generalPositionPoly_cycleGraph_even (n := 4) (by omega) (by decide : Even 4)
    simpa [show (4 : ℕ).choose 2 = 6 by decide, show (4 : ℕ).choose 3 = 4 by decide] using h
  refine ⟨hp, hc, ⟨fun e ↦ ?_⟩⟩
  have hdeg0 : (pathGraph 4).degree (0 : Fin 4) = 1 := by decide
  have hdeg_e : (cycleGraph 4).degree (e 0) = 1 := by
    rw [← hdeg0]; exact e.degree_eq 0
  have hc2 : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := by decide
  have := hc2 (e 0); omega

end NonUniqueness

section SpiderHelpers

private lemma isTree_dist_eq_length_of_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : G.dist u v = p.length := by
  obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist u v
  have heq : (⟨q, q.isPath_of_length_eq_dist hq⟩ : G.Path u v) = ⟨p, hp⟩ :=
    (hG.isAcyclic.subsingleton_path u v).elim _ _
  exact hq.symm.trans (congrArg (fun r : G.Path u v ↦ r.val.length) heq)

private def spiderToCenterWalk {ι : Type*} (arms : ι → ℕ) (i : ι) :
    ∀ (k : ℕ) (hk : k < arms i), (spiderGraph arms).Walk (some ⟨i, ⟨k, hk⟩⟩) none
  | 0, hk => .cons (show (spiderGraph arms).Adj (some ⟨i, ⟨0, hk⟩⟩) none from rfl) .nil
  | k + 1, hk => .cons
      (show (spiderGraph arms).Adj (some ⟨i, ⟨k + 1, hk⟩⟩) (some ⟨i, ⟨k, by omega⟩⟩) from
        ⟨rfl, Or.inr rfl⟩)
      (spiderToCenterWalk arms i k (by omega))

private lemma length_spiderToCenterWalk {ι : Type*} (arms : ι → ℕ) (i : ι) :
    ∀ (k : ℕ) (hk : k < arms i), (spiderToCenterWalk arms i k hk).length = k + 1
  | 0, _ => rfl
  | k + 1, hk => by simp [spiderToCenterWalk, length_spiderToCenterWalk arms i k (by omega)]

private lemma mem_support_spiderToCenterWalk {ι : Type*} (arms : ι → ℕ) (i : ι) :
    ∀ (k : ℕ) (hk : k < arms i) {x : Option (Σ j : ι, Fin (arms j))},
      x ∈ (spiderToCenterWalk arms i k hk).support →
        x = none ∨ ∃ (m : Fin (arms i)), x = some ⟨i, m⟩ ∧ m.1 ≤ k
  | 0, hk, x, hx => by
    simp only [spiderToCenterWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    exact hx.elim (fun h ↦ Or.inr ⟨⟨0, hk⟩, h, le_rfl⟩) Or.inl
  | k + 1, hk, x, hx => by
    simp only [spiderToCenterWalk, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨⟨k + 1, hk⟩, rfl, le_rfl⟩
    · rcases mem_support_spiderToCenterWalk arms i k (by omega) hx with rfl | ⟨m, rfl, hm⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m, rfl, by omega⟩

private lemma isPath_spiderToCenterWalk {ι : Type*} (arms : ι → ℕ) (i : ι) :
    ∀ (k : ℕ) (hk : k < arms i), (spiderToCenterWalk arms i k hk).IsPath
  | 0, _ => Walk.IsPath.cons Walk.IsPath.nil (by simp)
  | k + 1, hk =>
    Walk.IsPath.cons (isPath_spiderToCenterWalk arms i k (by omega)) fun hmem ↦ by
      rcases mem_support_spiderToCenterWalk arms i k (by omega) hmem with h | ⟨m, h, hm⟩
      · exact Option.some_ne_none _ h
      · have hk1 : k + 1 = m.1 := by
          have h2 := (Sigma.ext_iff.mp (Option.some.inj h)).2
          exact congrArg Fin.val (eq_of_heq h2 : (⟨k + 1, hk⟩ : Fin (arms i)) = m)
        omega

private def spiderArmSegWalk {ι : Type*} (arms : ι → ℕ) (i : ι) :
    ∀ (k d : ℕ) (hkd : k + d < arms i),
      (spiderGraph arms).Walk (some ⟨i, ⟨k, by omega⟩⟩) (some ⟨i, ⟨k + d, hkd⟩⟩)
  | _, 0, _ => .nil
  | k, d + 1, hkd => .cons
      (show (spiderGraph arms).Adj (some ⟨i, ⟨k, by omega⟩⟩) (some ⟨i, ⟨k + 1, by omega⟩⟩) from
        ⟨rfl, Or.inl rfl⟩)
      ((spiderArmSegWalk arms i (k + 1) d (by omega)).copy rfl (by congr 2; ext; dsimp; omega))

private lemma length_spiderArmSegWalk {ι : Type*} (arms : ι → ℕ) (i : ι) :
    ∀ (k d : ℕ) (hkd : k + d < arms i), (spiderArmSegWalk arms i k d hkd).length = d
  | _, 0, _ => rfl
  | k, d + 1, hkd => by
    simp [spiderArmSegWalk, length_spiderArmSegWalk arms i (k + 1) d (by omega)]

private lemma mem_support_spiderArmSegWalk {ι : Type*} (arms : ι → ℕ) (i : ι) :
    ∀ (k d : ℕ) (hkd : k + d < arms i) {x : Option (Σ j : ι, Fin (arms j))},
      x ∈ (spiderArmSegWalk arms i k d hkd).support →
        ∃ (m : Fin (arms i)), x = some ⟨i, m⟩ ∧ k ≤ m.1 ∧ m.1 ≤ k + d
  | k, 0, hkd, x, hx => by
    simp only [spiderArmSegWalk, Walk.support_nil, List.mem_singleton] at hx
    exact ⟨⟨k, by omega⟩, hx, le_rfl, by dsimp; omega⟩
  | k, d + 1, hkd, x, hx => by
    simp only [spiderArmSegWalk, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨⟨k, by omega⟩, rfl, le_rfl, by dsimp; omega⟩
    · rw [Walk.support_copy] at hx
      obtain ⟨m, rfl, h1, h2⟩ := mem_support_spiderArmSegWalk arms i (k + 1) d (by omega) hx
      exact ⟨m, rfl, by omega, by omega⟩

private lemma isPath_spiderArmSegWalk {ι : Type*} (arms : ι → ℕ) (i : ι) :
    ∀ (k d : ℕ) (hkd : k + d < arms i), (spiderArmSegWalk arms i k d hkd).IsPath
  | _, 0, _ => Walk.IsPath.nil
  | k, d + 1, hkd => by
    dsimp only [spiderArmSegWalk]; apply Walk.IsPath.cons
    · rw [Walk.isPath_def, Walk.support_copy]
      exact (isPath_spiderArmSegWalk arms i (k + 1) d (by omega)).support_nodup
    · intro hmem; rw [Walk.support_copy] at hmem
      obtain ⟨m, h, h1, _⟩ := mem_support_spiderArmSegWalk arms i (k + 1) d (by omega) hmem
      have hk1 : k = m.1 := by
        have h2 := (Sigma.ext_iff.mp (Option.some.inj h)).2
        exact congrArg Fin.val (eq_of_heq h2 : (⟨k, by omega⟩ : Fin (arms i)) = m)
      omega

/-- Distance in `spiderGraph arms` from an arm vertex `some ⟨i, k⟩` to the center `none`. -/
theorem spiderGraph_dist_some_none {ι : Type*} (arms : ι → ℕ) (i : ι) (k : Fin (arms i)) :
    (spiderGraph arms).dist (some ⟨i, k⟩) none = k.val + 1 := by
  simpa [length_spiderToCenterWalk] using isTree_dist_eq_length_of_isPath (isTree_spiderGraph arms)
    (isPath_spiderToCenterWalk arms i k.1 k.2)

/-- Distance in `spiderGraph arms` from the center `none` to an arm vertex `some ⟨i, k⟩`. -/
theorem spiderGraph_dist_none_some {ι : Type*} (arms : ι → ℕ) (i : ι) (k : Fin (arms i)) :
    (spiderGraph arms).dist none (some ⟨i, k⟩) = k.val + 1 := by
  rw [dist_comm, spiderGraph_dist_some_none]

private lemma spiderGraph_dist_some_same_of_le {ι : Type*} (arms : ι → ℕ) (i : ι)
    {k l : Fin (arms i)} (hkl : k ≤ l) :
    (spiderGraph arms).dist (some ⟨i, k⟩) (some ⟨i, l⟩) = l.val - k.val := by
  have hkd : k.1 + (l.1 - k.1) < arms i := by omega
  have heq_end : (some ⟨i, ⟨k.1 + (l.1 - k.1), hkd⟩⟩ : Option (Σ j : ι, Fin (arms j))) =
      some ⟨i, l⟩ := by congr 2; ext; dsimp; omega
  let p := (spiderArmSegWalk arms i k.1 (l.1 - k.1) hkd).copy rfl heq_end
  have hp : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy]
    exact (isPath_spiderArmSegWalk arms i k.1 (l.1 - k.1) hkd).support_nodup
  simpa [p, length_spiderArmSegWalk] using isTree_dist_eq_length_of_isPath
    (isTree_spiderGraph arms) hp

/-- Distance in `spiderGraph arms` between two vertices on the same arm `i`. -/
theorem spiderGraph_dist_some_same {ι : Type*} (arms : ι → ℕ) (i : ι) (k l : Fin (arms i)) :
    (spiderGraph arms).dist (some ⟨i, k⟩) (some ⟨i, l⟩) = ((k.val : ℤ) - l.val).natAbs := by
  rcases le_total k l with hkl | hlk
  · rw [spiderGraph_dist_some_same_of_le arms i hkl]; omega
  · rw [dist_comm, spiderGraph_dist_some_same_of_le arms i hlk]; omega

/-- Distance in `spiderGraph arms` between vertices on distinct arms `i ≠ j`. -/
theorem spiderGraph_dist_some_ne {ι : Type*} (arms : ι → ℕ) {i j : ι} (hij : i ≠ j)
    (k : Fin (arms i)) (l : Fin (arms j)) :
    (spiderGraph arms).dist (some ⟨i, k⟩) (some ⟨j, l⟩) = k.val + l.val + 2 := by
  let p₁ := spiderToCenterWalk arms i k.1 k.2
  let p₂ := (spiderToCenterWalk arms j l.1 l.2).reverse
  have hp₁ := isPath_spiderToCenterWalk arms i k.1 k.2
  have hp₂ := (isPath_spiderToCenterWalk arms j l.1 l.2).reverse
  have hpath : (p₁.append p₂).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr
      ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun x hx₁ y hy₂ hxy ↦ ?_⟩
    subst hxy; have hx₂' := List.mem_of_mem_tail hy₂
    rw [Walk.support_reverse, List.mem_reverse] at hx₂'
    rcases mem_support_spiderToCenterWalk arms j l.1 l.2 hx₂' with rfl | ⟨mj, rfl, _⟩
    · have hnd := hp₂.support_nodup
      cases hsupp : p₂.support with
      | nil => simp [hsupp] at hy₂
      | cons hd tl =>
        have hhd : hd = none := by
          have := Walk.head_support p₂; simp only [hsupp, List.head_cons] at this; exact this
        subst hhd; rw [hsupp, List.nodup_cons] at hnd; rw [hsupp, List.tail_cons] at hy₂
        exact hnd.1 hy₂
    · rcases mem_support_spiderToCenterWalk arms i k.1 k.2 hx₁ with h | ⟨mi, h, _⟩
      · exact Option.some_ne_none _ h
      · exact hij (congrArg Sigma.fst (Option.some.inj h)).symm
  have hd : (spiderGraph arms).dist (some ⟨i, k⟩) (some ⟨j, l⟩) = (p₁.append p₂).length :=
    isTree_dist_eq_length_of_isPath (isTree_spiderGraph arms) hpath
  rw [Walk.length_append, Walk.length_reverse] at hd; dsimp only [p₁, p₂] at hd
  rw [length_spiderToCenterWalk, length_spiderToCenterWalk] at hd; omega

private lemma spiderGraph_degree_none {ι : Type*} [Fintype ι] [DecidableEq ι]
    {arms : ι → ℕ} (hpos : ∀ i : ι, 0 < arms i) :
    (spiderGraph arms).degree none = Fintype.card ι := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_univ]
  refine (Finset.card_bij
    (fun (i : ι) _ ↦ (some ⟨i, ⟨0, hpos i⟩⟩ : Option (Σ j : ι, Fin (arms j))))
    (fun i _ ↦ by simp [mem_neighborFinset])
    (fun _ _ _ _ heq ↦ congrArg Sigma.fst (Option.some.inj heq)) ?_).symm
  rintro (none | ⟨i, ⟨k, hk⟩⟩) hx
  · simp [mem_neighborFinset] at hx
  · simp only [mem_neighborFinset, spiderGraph_adj_none_some] at hx
    subst hx; exact ⟨i, Finset.mem_univ i, rfl⟩

private lemma spiderGraph_degree_some {ι : Type*} [Fintype ι] [DecidableEq ι]
    (arms : ι → ℕ) (i : ι) (k : Fin (arms i)) :
    (spiderGraph arms).degree (some ⟨i, k⟩) = if k.val + 1 = arms i then 1 else 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let prev : Option (Σ j : ι, Fin (arms j)) :=
    if hk0 : k.val = 0 then none else some ⟨i, ⟨k.val - 1, by omega⟩⟩
  have hadj_prev : (spiderGraph arms).Adj (some ⟨i, k⟩) prev := by
    by_cases hk0 : k.val = 0
    · simp [prev, hk0, spiderGraph_adj_some_none]
    · simp only [prev, hk0, ↓reduceDIte, spiderGraph_adj_some_some]
      exact ⟨trivial, Or.inr (by omega)⟩
  split_ifs with htip
  · have hnf : (spiderGraph arms).neighborFinset (some ⟨i, k⟩) = {prev} := by
      ext w; simp only [mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hw; rcases w with none | ⟨j, m⟩
        · have hk0 : k.val = 0 := hw; simp [prev, hk0]
        · simp only [spiderGraph_adj_some_some] at hw
          rcases hw with ⟨rfl, h | h⟩
          · have hm := m.isLt; omega
          · have hk0 : k.val ≠ 0 := by omega
            simp only [prev, hk0, ↓reduceDIte]
            congr 2; ext; dsimp; omega
      · rintro rfl; exact hadj_prev
    rw [hnf, Finset.card_singleton]
  · let nxt : Option (Σ j : ι, Fin (arms j)) := some ⟨i, ⟨k.val + 1, by omega⟩⟩
    have hadj_nxt : (spiderGraph arms).Adj (some ⟨i, k⟩) nxt := ⟨rfl, Or.inl rfl⟩
    have hne : prev ≠ nxt := by
      by_cases hk0 : k.val = 0
      · simp [prev, nxt, hk0]
      · simp only [prev, nxt, hk0, ↓reduceDIte, ne_eq, Option.some.injEq]
        intro heq
        have : k.val - 1 = k.val + 1 := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp heq).2)
        omega
    have hnf : (spiderGraph arms).neighborFinset (some ⟨i, k⟩) = {prev, nxt} := by
      ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw; rcases w with none | ⟨j, m⟩
        · have hk0 : k.val = 0 := hw; exact Or.inl (by simp [prev, hk0])
        · simp only [spiderGraph_adj_some_some] at hw
          rcases hw with ⟨rfl, h | h⟩
          · exact Or.inr (by simp only [nxt]; congr 2; ext; dsimp; omega)
          · have hk0 : k.val ≠ 0 := by omega
            exact Or.inl (by simp only [prev, hk0, ↓reduceDIte]; congr 2; ext; dsimp; omega)
      · rintro (rfl | rfl); exacts [hadj_prev, hadj_nxt]
    rw [hnf, Finset.card_pair hne]

end SpiderHelpers

section SpiderTrees

private lemma exists_between_of_three_ne {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a < b ∧ b < c) ∨ (c < b ∧ b < a) ∨
      (b < a ∧ a < c) ∨ (c < a ∧ a < b) ∨
      (a < c ∧ c < b) ∨ (b < c ∧ c < a) := by
  omega

/-- Characterization of general position sets of size at least `3` in a `3`-arm spider graph:
`S` is in general position iff `S.card = 3`, `none ∉ S`, and all vertices in `S` lie on pairwise
distinct arms. -/
theorem isGeneralPositionSet_spiderGraph_three_iff (arms : Fin 3 → ℕ)
    {S : Finset (Option (Σ i : Fin 3, Fin (arms i)))} (hS : 3 ≤ S.card) :
    IsGeneralPositionSet (spiderGraph arms)
        (S : Set (Option (Σ i : Fin 3, Fin (arms i)))) ↔
      S.card = 3 ∧ none ∉ S ∧
        ∀ p q : Σ i : Fin 3, Fin (arms i), some p ∈ S → some q ∈ S → p ≠ q → p.1 ≠ q.1 := by
  rw [isGeneralPositionSet_iff_dist]
  have hconn : (spiderGraph arms).Connected := (isTree_spiderGraph arms).connected
  constructor
  · intro hgp
    have hnone : none ∉ S := by
      intro hnone_in
      have hcard2 : 1 < (S.erase none).card := by
        rw [Finset.card_erase_of_mem hnone_in]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard2
      have hu_ne : u ≠ none := (Finset.mem_erase.mp hu).1
      have hv_ne : v ≠ none := (Finset.mem_erase.mp hv).1
      have huS : u ∈ S := (Finset.mem_erase.mp hu).2
      have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
      rcases u with rfl | ⟨i, k⟩
      · exact absurd rfl hu_ne
      rcases v with rfl | ⟨j, l⟩
      · exact absurd rfl hv_ne
      by_cases hij : i = j
      · subst hij
        have hkl : k.val ≠ l.val := fun h ↦
          huv (congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext h))))
        rcases lt_or_gt_of_ne hkl with hlt | hgt
        · refine hgp hnone_in hvS huS (by simp) (by simp) huv.symm ⟨hconn _ _, ?_⟩
          rw [spiderGraph_dist_none_some, spiderGraph_dist_some_same,
            spiderGraph_dist_none_some]
          omega
        · refine hgp hnone_in huS hvS (by simp) (by simp) huv ⟨hconn _ _, ?_⟩
          rw [spiderGraph_dist_none_some, spiderGraph_dist_some_same,
            spiderGraph_dist_none_some]
          omega
      · refine hgp huS hvS hnone_in huv (by simp) (by simp) ⟨hconn _ _, ?_⟩
        rw [spiderGraph_dist_some_none, spiderGraph_dist_none_some,
          spiderGraph_dist_some_ne arms hij]
        omega
    have huniq : ∀ p q : Σ i : Fin 3, Fin (arms i),
        some p ∈ S → some q ∈ S → p ≠ q → p.1 ≠ q.1 := by
      rintro ⟨i, k⟩ ⟨j, l⟩ hp hq hpq hij
      dsimp only at hij; subst hij
      have hne : (some ⟨i, k⟩ : Option (Σ r : Fin 3, Fin (arms r))) ≠ some ⟨i, l⟩ :=
        fun h ↦ hpq (Option.some.inj h)
      have hpos : 0 < ((S.erase (some ⟨i, k⟩)).erase (some ⟨i, l⟩)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hq⟩),
          Finset.card_erase_of_mem hp]
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hwl : w ≠ some ⟨i, l⟩ := (Finset.mem_erase.mp hw).1
      have hw' := Finset.mem_erase.mp (Finset.mem_erase.mp hw).2
      have hwk : w ≠ some ⟨i, k⟩ := hw'.1
      have hwS : w ∈ S := hw'.2
      rcases w with rfl | ⟨m, r⟩
      · exact absurd hwS hnone
      have hkl : k.val ≠ l.val := fun h ↦
        hpq (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
      by_cases hmi : m = i
      · subst hmi
        have hrk : r.val ≠ k.val := fun h ↦
          hwk (congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext h))))
        have hrl : r.val ≠ l.val := fun h ↦
          hwl (congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext h))))
        rcases exists_between_of_three_ne hkl hrk.symm hrl.symm with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine hgp hp hwS hq hwk.symm hne hwl ⟨hconn _ _, ?_⟩
          simp only [spiderGraph_dist_some_same]; omega
        · refine hgp hp hwS hq hwk.symm hne hwl ⟨hconn _ _, ?_⟩
          simp only [spiderGraph_dist_some_same]; omega
        · refine hgp hq hwS hp hwl.symm hne.symm hwk ⟨hconn _ _, ?_⟩
          simp only [spiderGraph_dist_some_same]; omega
        · refine hgp hq hwS hp hwl.symm hne.symm hwk ⟨hconn _ _, ?_⟩
          simp only [spiderGraph_dist_some_same]; omega
        · refine hgp hp hq hwS hne hwk.symm hwl.symm ⟨hconn _ _, ?_⟩
          simp only [spiderGraph_dist_some_same]; omega
        · refine hgp hp hq hwS hne hwk.symm hwl.symm ⟨hconn _ _, ?_⟩
          simp only [spiderGraph_dist_some_same]; omega
      · rcases lt_or_gt_of_ne hkl with hlt | hgt
        · refine hgp hwS hq hp hwl hwk hne.symm ⟨hconn _ _, ?_⟩
          rw [spiderGraph_dist_some_ne arms hmi, spiderGraph_dist_some_same,
            spiderGraph_dist_some_ne arms hmi]
          omega
        · refine hgp hwS hp hq hwk hwl hne ⟨hconn _ _, ?_⟩
          rw [spiderGraph_dist_some_ne arms hmi, spiderGraph_dist_some_same,
            spiderGraph_dist_some_ne arms hmi]
          omega
    let armIdx : Option (Σ i : Fin 3, Fin (arms i)) → Fin 3 :=
      fun v ↦ Option.elim v 0 Sigma.fst
    have hinj : Set.InjOn armIdx (S : Set (Option (Σ i : Fin 3, Fin (arms i)))) := by
      intro u hu v hv heq
      rcases u with rfl | p; · exact absurd hu hnone
      rcases v with rfl | q; · exact absurd hv hnone
      by_contra hne
      exact huniq p q hu hv (fun h ↦ hne (congrArg some h)) heq
    have hle3 : S.card ≤ 3 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    exact ⟨by omega, hnone, huniq⟩
  · rintro ⟨_, hnone, huniq⟩ u v w hu hv hw huv huw hvw ⟨_, hd⟩
    rcases u with rfl | p; · exact absurd hu hnone
    rcases v with rfl | q; · exact absurd hv hnone
    rcases w with rfl | r; · exact absurd hw hnone
    have hpq : p.1 ≠ q.1 := huniq p q hu hv (fun h ↦ huv (congrArg some h))
    have hpr : p.1 ≠ r.1 := huniq p r hu hw (fun h ↦ huw (congrArg some h))
    have hrq : r.1 ≠ q.1 := huniq r q hw hv (fun h ↦ hvw.symm (congrArg some h))
    rw [spiderGraph_dist_some_ne arms hpr, spiderGraph_dist_some_ne arms hrq,
      spiderGraph_dist_some_ne arms hpq] at hd
    omega

/-- The number of vertices of a `3`-arm spider graph `spiderGraph arms` is
`arms 0 + arms 1 + arms 2 + 1`. -/
private lemma card_spiderGraph_three (arms : Fin 3 → ℕ) :
    Fintype.card (Option (Σ i : Fin 3, Fin (arms i))) = arms 0 + arms 1 + arms 2 + 1 := by
  simp [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three]

/-- Every `3`-arm spider graph with all arms positive has general position number `3`. -/
theorem generalPositionNum_spiderGraph_three (arms : Fin 3 → ℕ) (hpos : ∀ i, 0 < arms i) :
    generalPositionNum (spiderGraph arms) = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hgp, hcard⟩ := exists_finset_card_eq_generalPositionNum (spiderGraph arms)
    rw [← hcard]
    by_cases hle : S.card ≤ 2
    · omega
    · have h3 := (isGeneralPositionSet_spiderGraph_three_iff arms (by omega)).mp hgp
      omega
  · let S₀ : Finset (Option (Σ i : Fin 3, Fin (arms i))) :=
      {some ⟨0, ⟨0, hpos 0⟩⟩, some ⟨1, ⟨0, hpos 1⟩⟩, some ⟨2, ⟨0, hpos 2⟩⟩}
    have hcard : S₀.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
    have hgp : IsGeneralPositionSet (spiderGraph arms) (S₀ : Set _) := by
      rw [isGeneralPositionSet_spiderGraph_three_iff arms (by omega)]
      refine ⟨hcard, by simp [S₀], fun p q hp hq hpq ↦ ?_⟩
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> simp_all
    simpa [hcard] using card_le_generalPositionNum hgp

/-- Exact general position polynomial of a `3`-arm spider graph `spiderGraph arms`. -/
theorem generalPositionPoly_spiderGraph_three (arms : Fin 3 → ℕ) :
    generalPositionPoly (spiderGraph arms) =
      1 + ((arms 0 + arms 1 + arms 2 + 1 : ℕ) : ℤ) • Polynomial.X +
        (((arms 0 + arms 1 + arms 2 + 1).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((arms 0 * arms 1 * arms 2 : ℕ) : ℤ) • Polynomial.X ^ 3 := by
  classical
  ext d
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rcases d with _ | _ | _ | _ | d
  · simp
  · rw [generalPositionPoly_coeff_one, Nat.card_eq_fintype_card, card_spiderGraph_three]
    simp
  · rw [generalPositionPoly_coeff_two, Nat.card_eq_fintype_card, card_spiderGraph_three]
    simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero]
    rw [generalPositionPoly_coeff_eq_card_filter]
    have hbij :
        (Finset.univ.filter fun S : Finset (Option (Σ i : Fin 3, Fin (arms i))) ↦
          IsGeneralPositionSet (spiderGraph arms) (S : Set _) ∧ S.card = 3).card =
          arms 0 * arms 1 * arms 2 := by
      have hprod :
          (Finset.univ : Finset (Fin (arms 0) × Fin (arms 1) × Fin (arms 2))).card =
            arms 0 * arms 1 * arms 2 := by
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_assoc]
      rw [← hprod]
      symm
      refine Finset.card_bij
        (fun p _ ↦ ({some ⟨0, p.1⟩, some ⟨1, p.2.1⟩, some ⟨2, p.2.2⟩} :
          Finset (Option (Σ i : Fin 3, Fin (arms i))))) ?_ ?_ ?_
      · intro p _
        have hS3 : ({some ⟨0, p.1⟩, some ⟨1, p.2.1⟩, some ⟨2, p.2.2⟩} :
            Finset (Option (Σ i : Fin 3, Fin (arms i)))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hS3⟩
        rw [isGeneralPositionSet_spiderGraph_three_iff arms (by omega)]
        refine ⟨hS3, by simp, fun q r hq hr hqr ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq] at hq hr
        rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> simp_all
      · intro a _ b _ heq
        have h0 : some ⟨(0 : Fin 3), a.1⟩ ∈
            ({some ⟨0, b.1⟩, some ⟨1, b.2.1⟩, some ⟨2, b.2.2⟩} :
              Finset (Option (Σ i : Fin 3, Fin (arms i)))) := by
          rw [← heq]; simp
        have h1 : some ⟨(1 : Fin 3), a.2.1⟩ ∈
            ({some ⟨0, b.1⟩, some ⟨1, b.2.1⟩, some ⟨2, b.2.2⟩} :
              Finset (Option (Σ i : Fin 3, Fin (arms i)))) := by
          rw [← heq]; simp
        have h2 : some ⟨(2 : Fin 3), a.2.2⟩ ∈
            ({some ⟨0, b.1⟩, some ⟨1, b.2.1⟩, some ⟨2, b.2.2⟩} :
              Finset (Option (Σ i : Fin 3, Fin (arms i)))) := by
          rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq] at h0 h1 h2
        have ha0 : a.1 = b.1 := by
          rcases h0 with h | h | h
          · exact eq_of_heq (Sigma.ext_iff.mp h).2
          · exact absurd (Sigma.ext_iff.mp h).1 (by simp)
          · exact absurd (Sigma.ext_iff.mp h).1 (by simp)
        have ha1 : a.2.1 = b.2.1 := by
          rcases h1 with h | h | h
          · exact absurd (Sigma.ext_iff.mp h).1 (by simp)
          · exact eq_of_heq (Sigma.ext_iff.mp h).2
          · exact absurd (Sigma.ext_iff.mp h).1 (by simp)
        have ha2 : a.2.2 = b.2.2 := by
          rcases h2 with h | h | h
          · exact absurd (Sigma.ext_iff.mp h).1 (by simp)
          · exact absurd (Sigma.ext_iff.mp h).1 (by simp)
          · exact eq_of_heq (Sigma.ext_iff.mp h).2
        exact Prod.ext ha0 (Prod.ext ha1 ha2)
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        obtain ⟨_, hnone, huniq⟩ :=
          (isGeneralPositionSet_spiderGraph_three_iff arms (by omega)).mp hS.1
        let armIdx : Option (Σ i : Fin 3, Fin (arms i)) → Fin 3 :=
          fun v ↦ Option.elim v 0 Sigma.fst
        have hinj : Set.InjOn armIdx (S : Set (Option (Σ i : Fin 3, Fin (arms i)))) := by
          intro u hu v hv heq
          rcases u with rfl | p; · exact absurd hu hnone
          rcases v with rfl | q; · exact absurd hv hnone
          by_contra hne
          exact huniq p q hu hv (fun h ↦ hne (congrArg some h)) heq
        have hI : S.image armIdx = Finset.univ := Finset.eq_univ_of_card _
          (by rw [Finset.card_image_of_injOn hinj, hS.2, Fintype.card_fin])
        have hex : ∀ i : Fin 3, ∃ k : Fin (arms i), some ⟨i, k⟩ ∈ S := by
          intro i
          have hi : i ∈ S.image armIdx := hI ▸ Finset.mem_univ i
          obtain ⟨v, hvS, hvi⟩ := Finset.mem_image.mp hi
          rcases v with rfl | ⟨j, k⟩
          · exact absurd hvS hnone
          · dsimp [armIdx] at hvi; subst hvi; exact ⟨k, hvS⟩
        obtain ⟨k₀, hk₀⟩ := hex 0
        obtain ⟨k₁, hk₁⟩ := hex 1
        obtain ⟨k₂, hk₂⟩ := hex 2
        refine ⟨(k₀, k₁, k₂), Finset.mem_univ _, Finset.eq_of_subset_of_card_le ?_ ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [hS.2, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
    rw [hbij]
  · simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero]
    rw [generalPositionPoly_coeff_eq_card_filter, Finset.filter_eq_empty_iff.mpr fun S _ ↦ by
      rintro ⟨hgp, hcard⟩
      have h3 := (isGeneralPositionSet_spiderGraph_three_iff arms (by omega)).mp hgp
      omega]
    simp

/-- Two `3`-arm spider trees with all arms positive are non-isomorphic whenever the second has an
arm strictly shorter than every arm of the first. -/
theorem isEmpty_spiderGraph_three_iso_of_min_lt {arms₁ arms₂ : Fin 3 → ℕ}
    (hpos₁ : ∀ i, 0 < arms₁ i) (hpos₂ : ∀ i, 0 < arms₂ i)
    (hlt : ∃ j, ∀ i, arms₂ j < arms₁ i) :
    IsEmpty (spiderGraph arms₁ ≃g spiderGraph arms₂) := by
  refine ⟨fun e ↦ ?_⟩
  let f := e.symm
  have hdeg_none₁ : (spiderGraph arms₁).degree none = 3 := by
    simpa using spiderGraph_degree_none hpos₁
  have hdeg_none₂ : (spiderGraph arms₂).degree none = 3 := by
    simpa using spiderGraph_degree_none hpos₂
  have hf_none : f none = none := by
    have hdeg := f.degree_eq none
    rw [hdeg_none₂] at hdeg
    rcases hfn : f none with _ | ⟨i, k⟩
    · rfl
    · rw [hfn, spiderGraph_degree_some] at hdeg
      split_ifs at hdeg <;> omega
  obtain ⟨j, hj⟩ := hlt
  let u : Option (Σ i : Fin 3, Fin (arms₂ i)) :=
    some ⟨j, ⟨arms₂ j - 1, Nat.sub_lt (hpos₂ j) zero_lt_one⟩⟩
  have hdeg_u : (spiderGraph arms₂).degree u = 1 := by
    rw [spiderGraph_degree_some]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_add_cancel (hpos₂ j)) h
  have hdeg_fu : (spiderGraph arms₁).degree (f u) = 1 := by
    rw [f.degree_eq u, hdeg_u]
  rcases hfu : f u with _ | ⟨i, k⟩
  · rw [hfu, hdeg_none₁] at hdeg_fu; omega
  · rw [hfu, spiderGraph_degree_some] at hdeg_fu
    have htip : k.val + 1 = arms₁ i := by
      split_ifs at hdeg_fu with h
      · exact h
      · omega
    have hdist := f.dist_eq u none
    dsimp [u] at hdist
    rw [hf_none, hfu, spiderGraph_dist_some_none, spiderGraph_dist_some_none, htip] at hdist
    have hlt_i := hj i
    omega

/-- The `3`-arm spider tree `T_1^(k)` with arm lengths `(12 * k, 4 * k, 3 * k)` on `19 * k + 1`
vertices. -/
def spiderTreeOne (k : ℕ) :
    SimpleGraph (Option (Σ i : Fin 3, Fin (![12 * k, 4 * k, 3 * k] i))) :=
  spiderGraph ![12 * k, 4 * k, 3 * k]

/-- Definitional unfolding of `spiderTreeOne`. -/
theorem spiderTreeOne_def (k : ℕ) :
    spiderTreeOne k = spiderGraph ![12 * k, 4 * k, 3 * k] := by
  rfl

/-- The second co-polynomial spider tree `T_2^(k)` with arm lengths `(9k, 8k, 2k)` on `19k + 1`
vertices. -/
def spiderTreeTwo (k : ℕ) :
    SimpleGraph (Option (Σ i : Fin 3, Fin (![9 * k, 8 * k, 2 * k] i))) :=
  spiderGraph ![9 * k, 8 * k, 2 * k]

/-- Definitional unfolding of `spiderTreeTwo`. -/
theorem spiderTreeTwo_def (k : ℕ) :
    spiderTreeTwo k = spiderGraph ![9 * k, 8 * k, 2 * k] := by
  rfl

/-- The `3`-arm spider tree obtained by identifying one leaf each of paths of orders `13 * k`,
`5 * k`, and `4 * k` (arm lengths `13 * k - 1`, `5 * k - 1`, and `4 * k - 1`). -/
def literalSpiderTreeOne (k : ℕ) :
    SimpleGraph (Option (Σ i : Fin 3, Fin (![13 * k - 1, 5 * k - 1, 4 * k - 1] i))) :=
  spiderGraph ![13 * k - 1, 5 * k - 1, 4 * k - 1]

/-- Unfolding of the `3`-arm spider tree with arm lengths `(13 * k - 1, 5 * k - 1, 4 * k - 1)`. -/
theorem literalSpiderTreeOne_def (k : ℕ) :
    literalSpiderTreeOne k = spiderGraph ![13 * k - 1, 5 * k - 1, 4 * k - 1] := by
  rfl

/-- The `3`-arm spider tree obtained by identifying one leaf each of paths of orders `10 * k`,
`9 * k`, and `3 * k` (arm lengths `10 * k - 1`, `9 * k - 1`, and `3 * k - 1`). -/
def literalSpiderTreeTwo (k : ℕ) :
    SimpleGraph (Option (Σ i : Fin 3, Fin (![10 * k - 1, 9 * k - 1, 3 * k - 1] i))) :=
  spiderGraph ![10 * k - 1, 9 * k - 1, 3 * k - 1]

/-- Unfolding of the `3`-arm spider tree with arm lengths `(10 * k - 1, 9 * k - 1, 3 * k - 1)`. -/
theorem literalSpiderTreeTwo_def (k : ℕ) :
    literalSpiderTreeTwo k = spiderGraph ![10 * k - 1, 9 * k - 1, 3 * k - 1] := by
  rfl

/-- `spiderTreeOne k` is a tree for every `k : ℕ`. -/
theorem isTree_spiderTreeOne (k : ℕ) : (spiderTreeOne k).IsTree := by
  rw [spiderTreeOne_def]; exact isTree_spiderGraph _

/-- `spiderTreeTwo k` is a tree for every `k : ℕ`. -/
theorem isTree_spiderTreeTwo (k : ℕ) : (spiderTreeTwo k).IsTree := by
  rw [spiderTreeTwo_def]; exact isTree_spiderGraph _

/-- The vertex count of `spiderTreeOne k` is `19 * k + 1`. -/
theorem card_spiderTreeOne (k : ℕ) :
    Fintype.card (Option (Σ i : Fin 3, Fin (![12 * k, 4 * k, 3 * k] i))) = 19 * k + 1 := by
  rw [card_spiderGraph_three]; simp; omega

/-- The vertex count of `spiderTreeTwo k` is `19 * k + 1`. -/
theorem card_spiderTreeTwo (k : ℕ) :
    Fintype.card (Option (Σ i : Fin 3, Fin (![9 * k, 8 * k, 2 * k] i))) = 19 * k + 1 := by
  rw [card_spiderGraph_three]; simp; omega

/-- The true vertex count `19 * k + 1` of the spider trees equals `20 * k` iff `k = 1`. -/
theorem spiderTree_card_eq_twenty_mul_iff (k : ℕ) : 19 * k + 1 = 20 * k ↔ k = 1 := by
  omega

/-- For every `k ≥ 1`, `generalPositionNum (spiderTreeOne k) = 3`. -/
theorem generalPositionNum_spiderTreeOne {k : ℕ} (hk : 1 ≤ k) :
    generalPositionNum (spiderTreeOne k) = 3 := by
  rw [spiderTreeOne_def]
  exact generalPositionNum_spiderGraph_three _ fun i ↦ by fin_cases i <;> simp <;> omega

/-- For every `k ≥ 1`, `generalPositionNum (spiderTreeTwo k) = 3`. -/
theorem generalPositionNum_spiderTreeTwo {k : ℕ} (hk : 1 ≤ k) :
    generalPositionNum (spiderTreeTwo k) = 3 := by
  rw [spiderTreeTwo_def]
  exact generalPositionNum_spiderGraph_three _ fun i ↦ by fin_cases i <;> simp <;> omega

/-- Exact general position polynomial of `spiderTreeOne k`. -/
theorem generalPositionPoly_spiderTreeOne (k : ℕ) :
    generalPositionPoly (spiderTreeOne k) =
      1 + ((19 * k + 1 : ℕ) : ℤ) • Polynomial.X +
        (((19 * k + 1).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((144 * k ^ 3 : ℕ) : ℤ) • Polynomial.X ^ 3 := by
  rw [spiderTreeOne_def, generalPositionPoly_spiderGraph_three]
  have hsum : ![12 * k, 4 * k, 3 * k] 0 + ![12 * k, 4 * k, 3 * k] 1 +
      ![12 * k, 4 * k, 3 * k] 2 + 1 = 19 * k + 1 := by simp; omega
  have hprod : ![12 * k, 4 * k, 3 * k] 0 * ![12 * k, 4 * k, 3 * k] 1 *
      ![12 * k, 4 * k, 3 * k] 2 = 144 * k ^ 3 := by simp; ring
  rw [hsum, hprod]

/-- Exact general position polynomial of `spiderTreeTwo k`. -/
theorem generalPositionPoly_spiderTreeTwo (k : ℕ) :
    generalPositionPoly (spiderTreeTwo k) =
      1 + ((19 * k + 1 : ℕ) : ℤ) • Polynomial.X +
        (((19 * k + 1).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((144 * k ^ 3 : ℕ) : ℤ) • Polynomial.X ^ 3 := by
  rw [spiderTreeTwo_def, generalPositionPoly_spiderGraph_three]
  have hsum : ![9 * k, 8 * k, 2 * k] 0 + ![9 * k, 8 * k, 2 * k] 1 +
      ![9 * k, 8 * k, 2 * k] 2 + 1 = 19 * k + 1 := by simp; omega
  have hprod : ![9 * k, 8 * k, 2 * k] 0 * ![9 * k, 8 * k, 2 * k] 1 *
      ![9 * k, 8 * k, 2 * k] 2 = 144 * k ^ 3 := by simp; ring
  rw [hsum, hprod]

/-- For every `k ≥ 1`, `spiderTreeOne k` and `spiderTreeTwo k` are non-isomorphic. -/
theorem isEmpty_spiderTreeOne_iso_spiderTreeTwo {k : ℕ} (hk : 1 ≤ k) :
    IsEmpty (spiderTreeOne k ≃g spiderTreeTwo k) := by
  rw [spiderTreeOne_def, spiderTreeTwo_def]
  exact isEmpty_spiderGraph_three_iso_of_min_lt (fun i ↦ by fin_cases i <;> simp <;> omega)
    (fun i ↦ by fin_cases i <;> simp <;> omega)
    ⟨2, fun i ↦ by fin_cases i <;> simp <;> omega⟩

/-- For every `k ≥ 1`, `spiderTreeOne k` and `spiderTreeTwo k` are non-isomorphic trees with
general position number `3` and identical general position polynomial. -/
theorem spiderTreeOne_spiderTreeTwo_coPolynomial {k : ℕ} (hk : 1 ≤ k) :
    (spiderTreeOne k).IsTree ∧ (spiderTreeTwo k).IsTree ∧
      generalPositionNum (spiderTreeOne k) = 3 ∧ generalPositionNum (spiderTreeTwo k) = 3 ∧
      generalPositionPoly (spiderTreeOne k) = generalPositionPoly (spiderTreeTwo k) ∧
      IsEmpty (spiderTreeOne k ≃g spiderTreeTwo k) :=
  ⟨isTree_spiderTreeOne k, isTree_spiderTreeTwo k, generalPositionNum_spiderTreeOne hk,
    generalPositionNum_spiderTreeTwo hk,
    (generalPositionPoly_spiderTreeOne k).trans (generalPositionPoly_spiderTreeTwo k).symm,
    isEmpty_spiderTreeOne_iso_spiderTreeTwo hk⟩

/-- At `k = 2`, the `3`-arm spider trees with arm lengths `(13 * 2 - 1, 5 * 2 - 1, 4 * 2 - 1)`
and `(10 * 2 - 1, 9 * 2 - 1, 3 * 2 - 1)` both have `42` vertices (`≠ 20 * 2`) and unequal
cubic coefficients (`1575 ≠ 1615`, with `1575 ≠ 144 * 2 ^ 3`). -/
theorem literalSpiderTreeOne_two_disproof :
    Fintype.card (Option (Σ i : Fin 3, Fin (![13 * 2 - 1, 5 * 2 - 1, 4 * 2 - 1] i))) = 42 ∧
      Fintype.card (Option (Σ i : Fin 3, Fin (![13 * 2 - 1, 5 * 2 - 1, 4 * 2 - 1] i))) ≠
        20 * 2 ∧
      (generalPositionPoly (literalSpiderTreeOne 2)).coeff 3 = 1575 ∧
      (generalPositionPoly (literalSpiderTreeTwo 2)).coeff 3 = 1615 ∧
      (1575 : ℤ) ≠ 144 * 2 ^ 3 ∧
      generalPositionPoly (literalSpiderTreeOne 2) ≠
        generalPositionPoly (literalSpiderTreeTwo 2) := by
  have hc1 : Fintype.card
      (Option (Σ i : Fin 3, Fin (![13 * 2 - 1, 5 * 2 - 1, 4 * 2 - 1] i))) = 42 := by
    rw [card_spiderGraph_three]; decide
  have h1 : (generalPositionPoly (literalSpiderTreeOne 2)).coeff 3 = 1575 := by
    rw [literalSpiderTreeOne_def, generalPositionPoly_spiderGraph_three]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have h2 : (generalPositionPoly (literalSpiderTreeTwo 2)).coeff 3 = 1615 := by
    rw [literalSpiderTreeTwo_def, generalPositionPoly_spiderGraph_three]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  refine ⟨hc1, by omega, h1, h2, by norm_num, fun heq ↦ ?_⟩
  have h3 := congrArg (fun P : Polynomial ℤ ↦ P.coeff 3) heq
  omega

/-- At `k = 1`, the `3`-arm spider trees with arm lengths `(13 * 1 - 1, 5 * 1 - 1, 4 * 1 - 1)`
and `(10 * 1 - 1, 9 * 1 - 1, 3 * 1 - 1)` coincide with `spiderTreeOne 1` and `spiderTreeTwo 1`
and have equal general position polynomials. -/
theorem literalSpiderTree_one_eq :
    literalSpiderTreeOne 1 = spiderTreeOne 1 ∧
      literalSpiderTreeTwo 1 = spiderTreeTwo 1 ∧
      generalPositionPoly (literalSpiderTreeOne 1) = generalPositionPoly (spiderTreeOne 1) ∧
      generalPositionPoly (literalSpiderTreeTwo 1) = generalPositionPoly (spiderTreeTwo 1) := by
  have hg1 : literalSpiderTreeOne 1 = spiderTreeOne 1 := by
    rw [literalSpiderTreeOne_def, spiderTreeOne_def]
  have hg2 : literalSpiderTreeTwo 1 = spiderTreeTwo 1 := by
    rw [literalSpiderTreeTwo_def, spiderTreeTwo_def]
  exact ⟨hg1, hg2, congrArg generalPositionPoly hg1, congrArg generalPositionPoly hg2⟩

/-- The `3`-arm spider trees with arm lengths `(15, 6, 4)` and `(12, 10, 3)` are non-isomorphic
trees with general position number `3` and common general position polynomial
`1 + 26x + 325x^2 + 360x^3`. -/
theorem extra_coPolynomial_spiderTrees :
    (spiderGraph ![15, 6, 4]).IsTree ∧ (spiderGraph ![12, 10, 3]).IsTree ∧
      generalPositionNum (spiderGraph ![15, 6, 4]) = 3 ∧
      generalPositionNum (spiderGraph ![12, 10, 3]) = 3 ∧
      generalPositionPoly (spiderGraph ![15, 6, 4]) =
        1 + (26 : ℤ) • Polynomial.X + (325 : ℤ) • Polynomial.X ^ 2 +
          (360 : ℤ) • Polynomial.X ^ 3 ∧
      generalPositionPoly (spiderGraph ![15, 6, 4]) =
        generalPositionPoly (spiderGraph ![12, 10, 3]) ∧
      IsEmpty (spiderGraph ![15, 6, 4] ≃g spiderGraph ![12, 10, 3]) := by
  have hgp1 : generalPositionNum (spiderGraph ![15, 6, 4]) = 3 :=
    generalPositionNum_spiderGraph_three _ fun i ↦ by fin_cases i <;> decide
  have hgp2 : generalPositionNum (spiderGraph ![12, 10, 3]) = 3 :=
    generalPositionNum_spiderGraph_three _ fun i ↦ by fin_cases i <;> decide
  have hp1 : generalPositionPoly (spiderGraph ![15, 6, 4]) =
      1 + (26 : ℤ) • Polynomial.X + (325 : ℤ) • Polynomial.X ^ 2 +
        (360 : ℤ) • Polynomial.X ^ 3 := by
    rw [generalPositionPoly_spiderGraph_three]
    have hch : (26 : ℕ).choose 2 = 325 := by decide
    simp [hch]
  have hp2 : generalPositionPoly (spiderGraph ![12, 10, 3]) =
      1 + (26 : ℤ) • Polynomial.X + (325 : ℤ) • Polynomial.X ^ 2 +
        (360 : ℤ) • Polynomial.X ^ 3 := by
    rw [generalPositionPoly_spiderGraph_three]
    have hch : (26 : ℕ).choose 2 = 325 := by decide
    simp [hch]
  have hiso : IsEmpty (spiderGraph ![15, 6, 4] ≃g spiderGraph ![12, 10, 3]) :=
    isEmpty_spiderGraph_three_iso_of_min_lt (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide) ⟨2, fun i ↦ by fin_cases i <;> decide⟩
  exact ⟨isTree_spiderGraph _, isTree_spiderGraph _, hgp1, hgp2, hp1, hp1.trans hp2.symm, hiso⟩

end SpiderTrees

end Papers.arxiv_2401_05696
