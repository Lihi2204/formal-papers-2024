module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09617.ParameterClosure
public import Papers.arxiv_2410_09617.Supersaturation

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import Mathlib.Tactic.Positivity

/-!
# Robust Turán-Type Functions and Monotone Graph Speed

Formalization of Section 5 (robust Turán-type functions, partitions suitable for robust
Turán-type functions, the robust asymptotic lower bound, and monotone graph speed bounds) of
Dániel Gerbner, Hilal Hama Karim, and Gaurav Kucheriya, *On Turán-type problems and the abstract
chromatic number* (`main.tex`, lines 382–397), proved under standard
Lean axioms.

## Main declarations

- **Robust Turán-type functions (Section 5, `Papers.«arxiv-2410.09617»`)**:
  `GraphParameter.IsRobust`, `GraphParameter.isRobust_def`, `isRobust_edgeCountParameter`,
  `GraphPartition.IsSuitableForRobustAt`, `GraphPartition.isSuitableForRobustAt_def`,
  `GraphPartition.IsSuitableForRobust`, `GraphPartition.isSuitableForRobust_def`,
  `GraphPartition.IsSuitableAt.isSuitableForRobustAt`,
  `GraphParameter.IsRobust.lower_bound_of_isSuitableForRobustAt`.
- **Monotone graph speed (Section 5, line 397)**: `monotone_classSpeed_bounds`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Lines 382–387 (robust functions & suitability): `GraphParameter.IsRobust`,
  `isRobust_edgeCountParameter`, `GraphPartition.IsSuitableForRobustAt`,
  `GraphPartition.IsSuitableForRobust`, `GraphPartition.IsSuitableAt.isSuitableForRobustAt`,
  `GraphParameter.IsRobust.lower_bound_of_isSuitableForRobustAt`.
- Line 397 (counting labeled graphs in a monotone partition): `monotone_classSpeed_bounds`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Asymptotics SimpleGraph Finset

section RobustAndSpeed

/-- A graph parameter `h` is **robust** at `k` if whenever a sequence `G n` on `Fin n` eventually
contains `turanGraph n (k - 1)` and `G' n` differs from `G n` in `o(n^2)` edges (measured by
`editDist`), we have `h (G' n) - h (G n) = o(h (G n))`. -/
def GraphParameter.IsRobust (h : GraphParameter) (k : ℕ) : Prop :=
  ∀ G G' : ∀ n, SimpleGraph (Fin n),
    (∀ᶠ n in atTop, turanGraph n (k - 1) ⊑ G n) →
    (fun n ↦ (editDist (G n) (G' n) : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) →
    (fun n ↦ h (G' n) - h (G n)) =o[atTop] (fun n ↦ h (G n))

theorem GraphParameter.isRobust_def (h : GraphParameter) (k : ℕ) :
    h.IsRobust k ↔
      ∀ G G' : ∀ n, SimpleGraph (Fin n),
        (∀ᶠ n in atTop, turanGraph n (k - 1) ⊑ G n) →
        (fun n ↦ (editDist (G n) (G' n) : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) →
        (fun n ↦ h (G' n) - h (G n)) =o[atTop] (fun n ↦ h (G n)) := Iff.rfl

/-- **Intended-domain witness**: for every `k ≥ 3`, `edgeCountParameter` is robust at `k`. -/
theorem isRobust_edgeCountParameter {k : ℕ} (hk : 3 ≤ k) : edgeCountParameter.IsRobust k := by
  classical
  intro G G' hG_cont hdiff
  have hdiff_bound : ∀ n : ℕ,
      ‖edgeCountParameter (G' n) - edgeCountParameter (G n)‖ ≤ (editDist (G n) (G' n) : ℝ) := by
    intro n
    rw [edgeCountParameter_apply, edgeCountParameter_apply, editDist_def, Real.norm_eq_abs]
    have hsub1 : (G' n).edgeFinset ⊆
        (G n).edgeFinset ∪ symmDiff (G n).edgeFinset (G' n).edgeFinset :=
      fun e he ↦ by
        by_cases h1 : e ∈ (G n).edgeFinset
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨he, h1⟩))
    have hsub2 : (G n).edgeFinset ⊆
        (G' n).edgeFinset ∪ symmDiff (G n).edgeFinset (G' n).edgeFinset :=
      fun e he ↦ by
        by_cases h2 : e ∈ (G' n).edgeFinset
        · exact Finset.mem_union_left _ h2
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨he, h2⟩))
    have h1 : (G' n).edgeFinset.card ≤
        (G n).edgeFinset.card + #(symmDiff (G n).edgeFinset (G' n).edgeFinset) :=
      (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
    have h2 : (G n).edgeFinset.card ≤
        (G' n).edgeFinset.card + #(symmDiff (G n).edgeFinset (G' n).edgeFinset) :=
      (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    have hr1 : ((G' n).edgeFinset.card : ℝ) ≤
        ((G n).edgeFinset.card : ℝ) + (#(symmDiff (G n).edgeFinset (G' n).edgeFinset) : ℝ) := by
      exact_mod_cast h1
    have hr2 : ((G n).edgeFinset.card : ℝ) ≤
        ((G' n).edgeFinset.card : ℝ) + (#(symmDiff (G n).edgeFinset (G' n).edgeFinset) : ℝ) := by
      exact_mod_cast h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlow_G : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 / 8 ≤ ‖edgeCountParameter (G n)‖ := by
    filter_upwards [hG_cont, eventually_ge_atTop (k - 1)] with n ⟨f⟩ hn
    have hcard_le : (turanGraph n (k - 1)).edgeFinset.card ≤ (G n).edgeFinset.card :=
      Finset.card_le_card_of_injOn (Sym2.map f)
        (fun e he ↦ by
          induction e using Sym2.ind with | _ u v =>
          rw [Finset.mem_coe, mem_edgeFinset] at he ⊢
          exact f.toHom.map_adj he)
        (fun _ _ _ _ h ↦ Sym2.map.injective f.injective h)
    have hsub := sub_le_card_edgeFinset_turanGraph_real n (k - 1) (by omega)
    have hdiv : 1 / ((k - 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k - 1))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hrn : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrn2 : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hcard_r : ((turanGraph n (k - 1)).edgeFinset.card : ℝ) ≤ ((G n).edgeFinset.card : ℝ) := by
      exact_mod_cast hcard_le
    rw [edgeCountParameter_apply, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    nlinarith
  have hbigO : (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[atTop] (fun n ↦ edgeCountParameter (G n)) := by
    rw [isBigO_iff]; refine ⟨8, ?_⟩
    filter_upwards [hlow_G] with n hn
    rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith
  have h1 : (fun n ↦ edgeCountParameter (G' n) - edgeCountParameter (G n)) =O[atTop]
      (fun n ↦ (editDist (G n) (G' n) : ℝ)) :=
    Asymptotics.isBigO_of_le atTop fun n ↦ by
      simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hdiff_bound n
  exact (h1.trans_isLittleO hdiff).trans_isBigO hbigO

/-- `P.IsSuitableForRobustAt k` holds if `1 ≤ k`, every sequence `T n` of `n`-vertex complete
`(k - 1)`-partite graphs with minimum part size tending to `∞` can be approximated within
`o(n^2)` edge edits by a sequence `G n` in `P.allowed`, and for sufficiently large `m`, every
sequence `G n` in `P.allowed` becomes `turanGraph m k`-free after deleting `o(n^2)` edges. -/
def GraphPartition.IsSuitableForRobustAt (P : GraphPartition) (k : ℕ) : Prop :=
  1 ≤ k ∧
  (∀ T : ∀ n, SimpleGraph (Fin n),
    (∀ m : ℕ, ∀ᶠ n in atTop, IsCompleteMultipartiteWithMinPart (k - 1) m (T n)) →
    ∃ G : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop, P.allowed (G n)) ∧
      (fun n ↦ (editDist (T n) (G n) : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
  (∀ᶠ m in atTop, ∀ G : ∀ n, SimpleGraph (Fin n),
    (∀ᶠ n in atTop, P.allowed (G n)) →
    ∃ G' : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop, G' n ≤ G n ∧ (turanGraph m k).Free (G' n)) ∧
      (fun n ↦ (editDist (G n) (G' n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2))

theorem GraphPartition.isSuitableForRobustAt_def (P : GraphPartition) (k : ℕ) :
    P.IsSuitableForRobustAt k ↔
      1 ≤ k ∧
      (∀ T : ∀ n, SimpleGraph (Fin n),
        (∀ m : ℕ, ∀ᶠ n in atTop, IsCompleteMultipartiteWithMinPart (k - 1) m (T n)) →
        ∃ G : ∀ n, SimpleGraph (Fin n),
          (∀ᶠ n in atTop, P.allowed (G n)) ∧
          (fun n ↦ (editDist (T n) (G n) : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
      (∀ᶠ m in atTop, ∀ G : ∀ n, SimpleGraph (Fin n),
        (∀ᶠ n in atTop, P.allowed (G n)) →
        ∃ G' : ∀ n, SimpleGraph (Fin n),
          (∀ᶠ n in atTop, G' n ≤ G n ∧ (turanGraph m k).Free (G' n)) ∧
          (fun n ↦ (editDist (G n) (G' n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2)) :=
  Iff.rfl

/-- A `GraphPartition` is **suitable for robust Turán-type functions** if either sufficiently
large complete graphs are allowed or `P.IsSuitableForRobustAt k` holds for some `k`. -/
def GraphPartition.IsSuitableForRobust (P : GraphPartition) : Prop :=
  (∀ᶠ n in atTop, P.allowed (⊤ : SimpleGraph (Fin n))) ∨ ∃ k : ℕ, P.IsSuitableForRobustAt k

theorem GraphPartition.isSuitableForRobust_def (P : GraphPartition) :
    P.IsSuitableForRobust ↔
      (∀ᶠ n in atTop, P.allowed (⊤ : SimpleGraph (Fin n))) ∨ ∃ k : ℕ, P.IsSuitableForRobustAt k :=
  Iff.rfl

/-- Every partition suitable at `k` is also suitable for robust Turán-type functions at `k`. -/
theorem GraphPartition.IsSuitableAt.isSuitableForRobustAt {P : GraphPartition} {k : ℕ}
    (hSk : P.IsSuitableAt k) : P.IsSuitableForRobustAt k := by
  have h0 : ∀ {n : ℕ} (H : SimpleGraph (Fin n)), (editDist H H : ℝ) = 0 := fun H ↦ by
    simp [editDist_self]
  refine ⟨hSk.1, fun T hT ↦ ⟨T, ?_, (isLittleO_zero _ _).congr'
    (Eventually.of_forall fun n ↦ (h0 (T n)).symm) EventuallyEq.rfl⟩,
    hSk.2.2.mono fun _ hm G hG ↦ ⟨G, hG.mono fun n hn ↦ ⟨le_rfl, hm (G n) hn⟩,
      (isLittleO_zero _ _).congr' (Eventually.of_forall fun n ↦ (h0 (G n)).symm) EventuallyEq.rfl⟩⟩
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hSk.2.1
  exact (hT m₀).mono fun n hn ↦ hm₀ m₀ le_rfl (T n) hn

/-- **Robust asymptotic lower bound**: if `h` is robust at `k`, `P` is suitable for robust
Turán-type functions at `k`, and `T n` is a sequence of `n`-vertex complete `(k - 1)`-partite
graphs whose minimum part sizes tend to `∞` and which eventually contain `turanGraph n (k - 1)`
(for instance `T n = turanGraph n (k - 1)`), then there exists an allowed sequence `G n` with
`h (G n) - h (T n) = o(h (T n))`, so `(1 - ε) * h (T n) ≤ partitionTuranFun h n P` eventually
whenever `0 ≤ h (T n)` eventually. -/
theorem GraphParameter.IsRobust.lower_bound_of_isSuitableForRobustAt
    {h : GraphParameter} {k : ℕ} (hRob : h.IsRobust k)
    {P : GraphPartition} (hPRob : P.IsSuitableForRobustAt k)
    (T : ∀ n, SimpleGraph (Fin n))
    (hT_min : ∀ m : ℕ, ∀ᶠ n in atTop, IsCompleteMultipartiteWithMinPart (k - 1) m (T n))
    (hT_cont : ∀ᶠ n in atTop, turanGraph n (k - 1) ⊑ T n) :
    (∃ G : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop, P.allowed (G n)) ∧
      (fun n ↦ h (G n) - h (T n)) =o[atTop] (fun n ↦ h (T n))) ∧
    ((∀ᶠ n in atTop, 0 ≤ h (T n)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (1 - ε) * h (T n) ≤ partitionTuranFun h n P) := by
  obtain ⟨G, hG_all, hG_diff⟩ := hPRob.2.1 T hT_min
  have hG_o := hRob T G hT_cont hG_diff
  refine ⟨⟨G, hG_all, hG_o⟩, fun hT_nonneg ε hε ↦ ?_⟩
  filter_upwards [hG_all, hT_nonneg, hG_o.bound hε] with n hall h0 hb
  rw [Real.norm_of_nonneg h0] at hb
  have hsub : h (T n) - h (G n) ≤ ‖h (G n) - h (T n)‖ := by
    rw [← norm_neg, neg_sub]; exact le_abs_self _
  linarith [le_partitionTuranFun h hall]

/-- **Monotone graph speed bounds**: if `P` is a monotone suitable `GraphPartition` with abstract
chromatic number `k` (`2 ≤ k`), then for sufficiently large `n` the labeled speed
`classSpeed P.allowed n` satisfies
`2 ^ (turanGraph n (k - 1)).edgeSet.ncard ≤ classSpeed P.allowed n` (from all subgraphs of
`turanGraph n (k - 1)`) and
`classSpeed P.allowed n ≤ classSpeed (fun ⦃_⦄ G ↦ (turanGraph m k).Free G) n` for a fixed
`k`-chromatic Turán graph `turanGraph m k`. -/
theorem monotone_classSpeed_bounds {P : GraphPartition} (hMon : P.IsMonotone)
    (hSuit : P.IsSuitable) {k : ℕ} (hk : 2 ≤ k)
    (hChi : P.abstractChromaticNumber = (k : ℕ∞)) :
    (∀ᶠ n in atTop,
      2 ^ (turanGraph n (k - 1)).edgeSet.ncard ≤ classSpeed P.allowed n) ∧
    ∃ m : ℕ, (turanGraph m k).chromaticNumber = (k : ℕ∞) ∧
      ∀ n : ℕ, classSpeed P.allowed n ≤ classSpeed (fun ⦃_⦄ G ↦ (turanGraph m k).Free G) n := by
  classical
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hSk.2.1
  obtain ⟨m, hF_chi, _, hfree_m⟩ := exists_turanGraph_witness_aux hk hSk
  refine ⟨eventually_atTop.mpr ⟨(k - 1) * m₀, fun n hn ↦ ?_⟩,
    ⟨m, hF_chi, fun n ↦ Set.ncard_le_ncard (fun G hG ↦ hfree_m G hG)
      (finite_labeledGraphsInClass _ n)⟩⟩
  let T := turanGraph n (k - 1)
  have hT_all : P.allowed T :=
    hm₀ m₀ le_rfl T (isCompleteMultipartiteWithMinPart_turanGraph (by omega) hn)
  let φ : T.edgeFinset.powerset → labeledGraphsInClass P.allowed n := fun ⟨E, hE⟩ ↦
    ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))),
      hMon (IsContained.of_le ((fromEdgeSet_mono (fun _ he ↦
        mem_edgeFinset.mp (Finset.mem_powerset.mp hE he))).trans_eq (fromEdgeSet_edgeSet T)))
        hT_all⟩
  have hφ_inj : Function.Injective φ := fun ⟨E₁, hE₁⟩ ⟨E₂, hE₂⟩ heq ↦ by
    have hg := Subtype.ext_iff.mp heq
    have hmem := congrArg (fun G : SimpleGraph (Fin n) ↦ G.edgeSet) hg
    dsimp only [φ] at hmem
    rw [edgeSet_fromEdgeSet, edgeSet_fromEdgeSet] at hmem
    refine Subtype.ext (Finset.coe_injective (Set.ext fun e ↦ ?_))
    have hdiag₁ : e ∈ E₁ → e ∉ Sym2.diagSet := fun he ↦
      Sym2.mem_diagSet.not.mpr (T.not_isDiag_of_mem_edgeFinset (Finset.mem_powerset.mp hE₁ he))
    have hdiag₂ : e ∈ E₂ → e ∉ Sym2.diagSet := fun he ↦
      Sym2.mem_diagSet.not.mpr (T.not_isDiag_of_mem_edgeFinset (Finset.mem_powerset.mp hE₂ he))
    have he : e ∈ (E₁ : Set (Sym2 (Fin n))) \ Sym2.diagSet ↔
        e ∈ (E₂ : Set (Sym2 (Fin n))) \ Sym2.diagSet := by rw [hmem]
    simp only [Set.mem_sdiff, Finset.mem_coe] at he
    exact ⟨fun h ↦ (he.mp ⟨h, hdiag₁ h⟩).1, fun h ↦ (he.mpr ⟨h, hdiag₂ h⟩).1⟩
  rw [classSpeed_eq_natCard, ← coe_edgeFinset T, Set.ncard_coe_finset]
  have hpow : 2 ^ #T.edgeFinset ≤ Nat.card (↥T.edgeFinset.powerset) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]
  exact hpow.trans (Nat.card_le_card_of_injective φ hφ_inj)

end RobustAndSpeed

end Papers.arxiv_2410_09617
