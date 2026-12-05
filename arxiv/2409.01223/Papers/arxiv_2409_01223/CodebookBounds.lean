module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Hao Ling, Jonathan Scarlett, "Exact
   Error Exponents of Concatenated Codes for DNA Storage", arXiv:2409.01223,
   https://arxiv.org/abs/2409.01223, DOI: https://doi.org/10.1109/tit.2025.3581559. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01223.CodebookSeparation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Combinatorial and Asymptotic Bounds on Outer Codebook Separation

This module formalizes the codebook existence and separation bounds from Ling and Scarlett
(`arXiv:2409.01223`) under standard Lean axioms:

1. **Greedy packing and index-based collision-free codebooks (`lem:collision_free`)**:
   a finite greedy packing lemma on bounded-degree symmetric conflict graphs, index-based block
   constructions over `Fin M → Fin b`, and both general-scaling and floor specializations of
   Lemma `lem:collision_free`.
2. **Upper bound on `K_1` (`thm:k1_bound`)**: non-asymptotic Gilbert-Varshamov greedy
   packing upper bound
   `separationK1 Q M J ≤ ⌈max (log J / (c' * log M)) (e * M ^ (2 - α + c'))⌉₊` for both
   general multiset-free codebooks and index-based block codebooks.
3. **Lower bound on `K_2` and Erratum 1 (`thm:k2_bound`)**: explicit finite pigeonhole lower bound
   (`Q ^ K < J / 2 → K ≤ separationK2 Q M J`), counterexamples (`M = 2, α = 2, Q = 4, J = 8` and
   the infinite family `M ≥ 2, Q = M^2, J = 2*M^2`) refuting the unadjusted floor bound in
   `thm:k2_bound`, and the sharp `- 1` and `J / 2 - 1` repairs.
4. **Plotkin / Cauchy-Schwarz lower bound on `K_3` (`thm:k_large`)**: finite-parameter Plotkin
   bound and the `M ^ (2 - α) - M / (J / 2 - 1)` lower bound when multisets are disallowed.
5. **Asymptotic scaling corollaries**: `K_1 = O(log J / log M)` and `K_2 = Ω(log J / log M)` in
   the large-`J` low-rate regime.

## Source correspondence

- `isit_part.tex` (`arXiv:2409.01223`):
  - `\label{lem:collision_free}`: `eventually_exists_isIndexBased_inter_lt`,
    `eventually_exists_isIndexBased_inter_lt_floor`.
- `main.tex` (`arXiv:2409.01223`):
  - `\label{thm:k1_bound}`: `separationK1_le_ceil_max`,
    `exists_isIndexBased_inter_le_ceil_max`.
  - `\label{thm:k2_bound}`: `le_separationK2_of_pow_lt`, `floor_sub_one_le_separationK2`,
    `floor_log_pred_le_separationK2`, `counterexample_separationK2_bound`,
    `counterexample_separationK2_family`.
  - `\label{thm:k_large}`: `separationK3_ge_plotkin_nat`, `separationK3_ge_rpow_sub`.
  - `\label{eq:K1_scaling}` and `\label{thm:main_exponent}`:
    `eventually_separationK1_le_mul_log_div_log`,
    `eventually_mul_log_div_log_le_separationK2`.

## Formalization Notes

- **Erratum 1 (`thm:k2_bound`, `main.tex:277-293`)**: the paper claims
  `⌊(1 / α) * (log (J / 2) / log M)⌋₊ ≤ K_2` whenever `J ≤ 2 * M ^ (α * M)`. Because the
  pigeonhole step requires strictly fewer than `J / 2` prefix bins (`Q ^ K < J / 2`), equality
  `M ^ (α * K) = J / 2` fails: for `(M, α, Q, J) = (2, 2, 4, 8)` (and every `M ≥ 2` with
  `Q = M ^ 2`, `J = 2 * M ^ 2`), the `J / 2 = M ^ 2` pairwise disjoint constant codewords
  `replicate M i` give `K_2 = 0 < 1 = ⌊(1 / 2) * (log (J / 2) / log M)⌋₊`. Both the `- 1`
  repair (`floor_sub_one_le_separationK2`) and the `J / 2 - 1` repair
  (`floor_log_pred_le_separationK2`) hold universally.
-/

public section

namespace Papers.arxiv_2409_01223

open Filter
open scoped BigOperators Finset Topology

/-! ### 1. Finite Greedy Packing and Index-Based Collision-Free Codebooks -/

section GreedyPacking

private lemma exists_greedy_packing_aux {Ω : Type*} [Fintype Ω]
    (bad : Ω → Ω → Prop) [DecidableRel bad] (hbad : ∀ x y, bad x y → bad y x) {B : ℕ}
    (hB : ∀ x : Ω, #{y : Ω | bad x y} ≤ B) :
    ∀ k : ℕ, (k - 1) * B < Fintype.card Ω →
      ∃ f : Fin k → Ω, ∀ i j : Fin k, i ≠ j → ¬ bad (f i) (f j)
  | 0, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | k + 1, hk => by
      classical
      have hk_sub : k * B < Fintype.card Ω := by simpa using hk
      obtain ⟨f, hf⟩ := exists_greedy_packing_aux bad hbad hB k
        ((Nat.mul_le_mul_right B (Nat.sub_le k 1)).trans_lt hk_sub)
      let blocked : Finset Ω :=
        Finset.univ.biUnion fun i : Fin k ↦ Finset.univ.filter fun y : Ω ↦ bad (f i) y
      have hcard_blocked : blocked.card ≤ k * B :=
        Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ ↦ hB (f i)).trans_eq (by simp))
      have hdiff : (Finset.univ \ blocked).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ]
        exact Nat.sub_pos_of_lt (hcard_blocked.trans_lt hk_sub)
      obtain ⟨ω, hω⟩ := hdiff
      have hnot : ∀ i : Fin k, ¬ bad (f i) ω := fun i hbi ↦
        (Finset.mem_sdiff.mp hω).2 <| Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hbi⟩⟩
      refine ⟨Fin.snoc f ω, fun i j hij ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simpa using hf i' j' fun h ↦ hij (congrArg Fin.castSucc h)
      · simpa using hnot i'
      · simpa using fun h ↦ hnot j' (hbad _ _ h)
      · exact absurd rfl hij

/-- Finite greedy packing lemma: in a finite type `Ω` with a symmetric conflict relation `bad`
of maximum degree at most `B`, if `(J - 1) * B < Fintype.card Ω`, then there exist `J` points in
`Ω` with no bad pair. -/
theorem exists_greedy_packing {Ω : Type*} [Fintype Ω]
    (bad : Ω → Ω → Prop) [DecidableRel bad] (hbad : ∀ x y, bad x y → bad y x)
    {B J : ℕ} (hB : ∀ x : Ω, #{y : Ω | bad x y} ≤ B) (hcard : (J - 1) * B < Fintype.card Ω) :
    ∃ f : Fin J → Ω, ∀ i j : Fin J, i ≠ j → ¬ bad (f i) (f j) :=
  exists_greedy_packing_aux bad hbad hB J hcard

/-- Multiplicative form of `exists_greedy_packing`: if `1 ≤ B` and `J * B ≤ Fintype.card Ω`,
then there exist `J` points in `Ω` with no bad pair (including `J = 0`). -/
theorem exists_greedy_packing_of_mul_le {Ω : Type*} [Fintype Ω]
    (bad : Ω → Ω → Prop) [DecidableRel bad] (hbad : ∀ x y, bad x y → bad y x)
    {B J : ℕ} (hB : ∀ x : Ω, #{y : Ω | bad x y} ≤ B)
    (hB1 : 1 ≤ B) (hcard : J * B ≤ Fintype.card Ω) :
    ∃ f : Fin J → Ω, ∀ i j : Fin J, i ≠ j → ¬ bad (f i) (f j) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  · have hmul : (J - 1) * B + B = J * B := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hJ]
    exact exists_greedy_packing bad hbad hB (by omega)

private lemma card_filter_agree_on_subset {M b : ℕ} (U : Finset (Fin M)) (f : Fin M → Fin b) :
    #{g : Fin M → Fin b | ∀ i ∈ U, g i = f i} = b ^ (M - U.card) := by
  let S : Finset (Fin M) := Finset.univ \ U
  let φ : {g : Fin M → Fin b // ∀ i ∈ U, g i = f i} ≃ (S → Fin b) :=
    { toFun := fun g s ↦ g.1 s.1
      invFun := fun h ↦ ⟨fun i ↦ if hi : i ∈ S then h ⟨i, hi⟩ else f i, fun i hi ↦ by
        simp [show i ∉ S from fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hi]⟩
      left_inv := fun g ↦ by
        ext i; by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, g.2 i (by
            by_contra hiU; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩))]
      right_inv := fun h ↦ by ext s; simp [s.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr φ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
    Fintype.card_fin]

/-- For `K ≤ M` and any `f : Fin M → Fin b`, at most `M.choose K * b ^ (M - K)` vectors `g`
agree with `f` on at least `K` coordinates. -/
theorem card_filter_le_agree_ge_choose {M b K : ℕ} (_hK : K ≤ M) (f : Fin M → Fin b) :
    #{g : Fin M → Fin b | K ≤ #{i : Fin M | f i = g i}} ≤ M.choose K * b ^ (M - K) := by
  have hsub : Finset.univ.filter (fun g : Fin M → Fin b ↦ K ≤ #{i : Fin M | f i = g i}) ⊆
      ((Finset.univ : Finset (Fin M)).powersetCard K).biUnion fun U ↦
        Finset.univ.filter fun g : Fin M → Fin b ↦ ∀ i ∈ U, g i = f i := by
    intro g hg
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hg).2
    exact Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hUcard⟩,
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ g, fun i hi ↦ ((Finset.mem_filter.mp (hUsub hi)).2).symm⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq ?_)
  calc
    ∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard K, #{g : Fin M → Fin b | ∀ i ∈ U, g i = f i}
      = ∑ _U ∈ (Finset.univ : Finset (Fin M)).powersetCard K, b ^ (M - K) :=
          Finset.sum_congr rfl fun U hU ↦ by
            rw [card_filter_agree_on_subset, (Finset.mem_powersetCard.mp hU).2]
    _ = M.choose K * b ^ (M - K) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]

/-- Binary-power version of `card_filter_le_agree_ge_choose`: at most `2 ^ M * b ^ (M - K)`
vectors agree with `f` on at least `K` coordinates. -/
theorem card_filter_le_agree_ge_two_pow {M b K : ℕ} (hK : K ≤ M) (f : Fin M → Fin b) :
    #{g : Fin M → Fin b | K ≤ #{i : Fin M | f i = g i}} ≤ 2 ^ M * b ^ (M - K) :=
  (card_filter_le_agree_ge_choose hK f).trans (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow M K))

private def blockAtom {Q M b : ℕ} (hMbQ : M * b ≤ Q) (i : Fin M) (j : Fin b) : Fin Q :=
  ⟨i.1 * b + j.1, by nlinarith [Nat.mul_le_mul_right b i.2, j.2]⟩

private lemma blockAtom_inj {Q M b : ℕ} (hMbQ : M * b ≤ Q) {i₁ i₂ : Fin M} {j₁ j₂ : Fin b}
    (heq : blockAtom hMbQ i₁ j₁ = blockAtom hMbQ i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hval : i₁.1 * b + j₁.1 = i₂.1 * b + j₂.1 := congrArg Fin.val heq
  have hi : i₁.1 = i₂.1 := by
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | he | hgt
    · nlinarith [Nat.mul_le_mul_right b hlt, j₁.2]
    · exact he
    · nlinarith [Nat.mul_le_mul_right b hgt, j₂.2]
  have hj : j₁.1 = j₂.1 := by rw [hi] at hval; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

private def codebookOfBlockMap {Q M J b : ℕ} (hMbQ : M * b ≤ Q)
    (g : Fin J → Fin M → Fin b) : OuterCodebook Q M J :=
  fun m ↦ ⟨Finset.univ.val.map fun i ↦ blockAtom hMbQ i (g m i), by simp⟩

private lemma isIndexBased_codebookOfBlockMap {Q M J b : ℕ} (hMbQ : M * b ≤ Q)
    (g : Fin J → Fin M → Fin b) : IsIndexBased (codebookOfBlockMap hMbQ g) := by
  rw [isIndexBased_iff]
  refine ⟨fun i ↦ Finset.univ.image (blockAtom hMbQ i), b,
    fun i₁ i₂ hne ↦ ?_, fun i ↦ ?_, fun m ↦ ?_⟩
  · rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, heq⟩
    exact hne (blockAtom_inj hMbQ heq.symm).1
  · rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq ↦ (blockAtom_inj hMbQ heq).2),
      Finset.card_univ, Fintype.card_fin]
  · exact ⟨fun i ↦ blockAtom hMbQ i (g m i),
      fun i ↦ Finset.mem_image.mpr ⟨g m i, Finset.mem_univ _, rfl⟩, rfl⟩

private lemma codewordInterCard_codebookOfBlockMap {Q M J b : ℕ} (hMbQ : M * b ≤ Q)
    (g : Fin J → Fin M → Fin b) (m₁ m₂ : Fin J) :
    codewordInterCard (codebookOfBlockMap hMbQ g m₁) (codebookOfBlockMap hMbQ g m₂) =
      #{i : Fin M | g m₁ i = g m₂ i} := by
  rw [codewordInterCard_eq_toFinset_inter_card
    ((isMultisetFree_iff _).mp (isIndexBased_codebookOfBlockMap hMbQ g).isMultisetFree m₁)]
  have hto : ∀ m : Fin J, (codebookOfBlockMap hMbQ g m).1.toFinset =
      Finset.univ.image (fun i : Fin M ↦ blockAtom hMbQ i (g m i)) := fun m ↦ by
    ext x; simp [codebookOfBlockMap]
  rw [hto m₁, hto m₂]
  have himage : Finset.univ.image (fun i ↦ blockAtom hMbQ i (g m₁ i)) ∩
        Finset.univ.image (fun i ↦ blockAtom hMbQ i (g m₂ i)) =
      (Finset.univ.filter fun i : Fin M ↦ g m₁ i = g m₂ i).image
        (fun i ↦ blockAtom hMbQ i (g m₁ i)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i₁, rfl⟩, ⟨i₂, heq⟩⟩
      obtain ⟨rfl, hj⟩ := blockAtom_inj hMbQ heq
      exact ⟨i₂, hj.symm, rfl⟩
    · rintro ⟨i, hgi, rfl⟩
      exact ⟨⟨i, rfl⟩, ⟨i, by rw [hgi]⟩⟩
  rw [himage, Finset.card_image_of_injective _ (fun i₁ i₂ heq ↦ (blockAtom_inj hMbQ heq).1)]

/-- Binomial index-based packing: if `1 ≤ b`, `M * b ≤ Q`, `K ≤ M`, and `J * M.choose K ≤ b ^ K`,
then there exists an index-based outer codebook of size `J` with all distinct pairwise
intersections strictly less than `K`. -/
theorem exists_isIndexBased_inter_lt_of_choose_le {Q M J b K : ℕ}
    (hb : 1 ≤ b) (hMbQ : M * b ≤ Q) (hKM : K ≤ M) (hJ : J * M.choose K ≤ b ^ K) :
    ∃ C : OuterCodebook Q M J, IsIndexBased C ∧
      ∀ i j : Fin J, i ≠ j → codewordInterCard (C i) (C j) < K := by
  let bad : (Fin M → Fin b) → (Fin M → Fin b) → Prop := fun f g ↦ K ≤ #{i : Fin M | f i = g i}
  have hbad_symm : ∀ f g, bad f g → bad g f := fun f g hfg ↦ by
    have heq : Finset.univ.filter (fun i : Fin M ↦ f i = g i) =
        Finset.univ.filter (fun i : Fin M ↦ g i = f i) := by ext i; simp [eq_comm]
    simpa [bad, heq] using hfg
  have hcard : J * (M.choose K * b ^ (M - K)) ≤ Fintype.card (Fin M → Fin b) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ hJ).trans_eq (by rw [← pow_add, Nat.add_sub_of_le hKM])
  obtain ⟨g, hg⟩ := exists_greedy_packing_of_mul_le bad hbad_symm
    (fun f ↦ card_filter_le_agree_ge_choose hKM f)
    (Nat.mul_pos (Nat.choose_pos hKM) (pow_pos hb _)) hcard
  refine ⟨codebookOfBlockMap hMbQ g, isIndexBased_codebookOfBlockMap hMbQ g, fun i j hij ↦ ?_⟩
  rw [codewordInterCard_codebookOfBlockMap]
  exact Nat.lt_of_not_ge (hg i j hij)

/-- Binary-power index-based packing: if `1 ≤ b`, `M * b ≤ Q`, `K ≤ M`, and `J * 2 ^ M ≤ b ^ K`,
then there exists an index-based outer codebook of size `J` with all distinct pairwise
intersections strictly less than `K`. -/
theorem exists_isIndexBased_inter_lt_of_two_pow_le {Q M J b K : ℕ}
    (hb : 1 ≤ b) (hMbQ : M * b ≤ Q) (hKM : K ≤ M) (hJ : J * 2 ^ M ≤ b ^ K) :
    ∃ C : OuterCodebook Q M J, IsIndexBased C ∧
      ∀ i j : Fin J, i ≠ j → codewordInterCard (C i) (C j) < K :=
  exists_isIndexBased_inter_lt_of_choose_le hb hMbQ hKM
    ((Nat.mul_le_mul_left J (Nat.choose_le_two_pow M K)).trans hJ)

/-- Lemma `lem:collision_free` (`isit_part.tex:399-430`), general asymptotic scaling form:
if `Real.log (Q M) / Real.log M → α > 1` and
`Real.log (J M) / (M * Real.log M) → (α - 1) * R₀` with `R₀ ∈ (0, 1)`, then for every `ε > 0`,
for all sufficiently large `M` there exists an index-based outer codebook of size `J M` over
`Fin (Q M)` whose distinct codewords overlap in fewer than `(R₀ + ε) * M` molecules. -/
theorem eventually_exists_isIndexBased_inter_lt {α R₀ ε : ℝ}
    (hα : 1 < α) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) {Q J : ℕ → ℕ}
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop
      (𝓝 ((α - 1) * R₀))) :
    ∀ᶠ M in atTop, ∃ C : OuterCodebook (Q M) M (J M), IsIndexBased C ∧
      ∀ i j : Fin (J M), i ≠ j → (codewordInterCard (C i) (C j) : ℝ) < (R₀ + ε) * M := by
  let δ : ℝ := min (ε / 2) ((1 - R₀) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith [hR₀.2])
  let r : ℝ := R₀ + δ
  have hr_gt : R₀ < r := by linarith
  have hr_lt_one : r < 1 := by linarith [min_le_right (ε / 2) ((1 - R₀) / 2), hR₀.2]
  have hr_lt_eps : r < R₀ + ε := by linarith [min_le_left (ε / 2) ((1 - R₀) / 2)]
  have hr_pos : 0 < r := hR₀.1.trans hr_gt
  have hlogM : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hM2 : ∀ᶠ M : ℕ in atTop, 2 ≤ M := eventually_ge_atTop 2
  have hM_r_pos : ∀ᶠ M : ℕ in atTop, 1 ≤ r * (M : ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈1 / r⌉₊ + 1)] with M hM
    have hM1 : (1 / r : ℝ) ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / r⌉₊ ≤ M))
    calc (1 : ℝ) = r * (1 / r) := by field_simp
      _ ≤ r * M := mul_le_mul_of_nonneg_left hM1 hr_pos.le
  have hM_pow : ∀ᶠ M : ℕ in atTop, 2 * (M : ℝ) ≤ (Q M : ℝ) := by
    have hdiv : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ ((α - 1) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < (α - 1) / 2)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hM2, hQ.eventually (Ioi_mem_nhds (by linarith : (1 + α) / 2 < α)),
      hdiv.eventually_ge_atTop 2] with M hM2' hQ' hpow
    have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2')
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogQ : ((1 + α) / 2) * Real.log M < Real.log (Q M) := (lt_div_iff₀ hlog_pos).mp hQ'
    have hQpos : (0 : ℝ) < Q M := by
      by_contra hle; push Not at hle
      have hQ0 : Q M = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
      rw [hQ0, Nat.cast_zero, Real.log_zero] at hlogQ
      nlinarith [show (0 : ℝ) < (1 + α) / 2 by linarith]
    have hexp : (M : ℝ) ^ ((1 + α) / 2) < (Q M : ℝ) := by
      rw [← Real.exp_log hQpos, Real.rpow_def_of_pos hMpos]
      exact Real.exp_lt_exp.mpr (by linarith)
    calc 2 * (M : ℝ) ≤ (M : ℝ) ^ ((α - 1) / 2) * M := mul_le_mul_of_nonneg_right hpow hMpos.le
      _ = (M : ℝ) ^ ((α - 1) / 2) * (M : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (M : ℝ) ^ ((1 + α) / 2) := by
          rw [← Real.rpow_add hMpos, show (α - 1) / 2 + 1 = (1 + α) / 2 by ring]
      _ ≤ (Q M : ℝ) := hexp.le
  have hlog2_div : Tendsto (fun M : ℕ ↦ Real.log 2 / Real.log (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogM
  have hK_div : Tendsto (fun M : ℕ ↦ ((⌊r * (M : ℝ)⌋₊ : ℕ) : ℝ) / M) atTop (𝓝 r) := by
    have h0 : Tendsto (fun M : ℕ ↦ r - 1 / (M : ℝ)) atTop (𝓝 (r - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    · filter_upwards [hM2] with M hM2'
      have hMpos : (0 : ℝ) < M := by positivity
      have hdiv_lt := div_lt_div_of_pos_right (Nat.sub_one_lt_floor (r * M)) hMpos
      have hsub_eq : r - 1 / (M : ℝ) = (r * M - 1) / M := by field_simp [hMpos.ne']
      linarith
    · filter_upwards [hM2] with M _
      have hMpos : (0 : ℝ) < M := by positivity
      exact (div_le_iff₀ hMpos).mpr (Nat.floor_le (by positivity))
  have hb_lower : ∀ᶠ M : ℕ in atTop,
      Real.log (Q M) / Real.log M - 1 - Real.log 2 / Real.log M ≤
        Real.log ((Q M / M : ℕ) : ℝ) / Real.log M := by
    filter_upwards [hM2, hM_pow] with M hM2' hMQ
    have hMpos : (0 : ℝ) < M := by positivity
    have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2')
    have h1 : (Q M : ℝ) / M - 1 < ((Q M / M : ℕ) : ℝ) := by
      have hrem : Q M < (Q M / M + 1) * M := by
        nlinarith [Nat.div_add_mod (Q M) M, Nat.mod_lt (Q M) (by omega : 0 < M)]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hMpos]
      exact_mod_cast hrem
    have hb_ge : (Q M : ℝ) / (2 * M) ≤ ((Q M / M : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ (Q M : ℝ) / M := (le_div_iff₀ hMpos).mpr hMQ
      linarith [show (Q M : ℝ) / M - (Q M : ℝ) / (2 * M) = ((Q M : ℝ) / M) / 2 by ring]
    have hQpos : (0 : ℝ) < Q M := by linarith
    have hlog_ge := Real.log_le_log (by positivity) hb_ge
    rw [Real.log_div hQpos.ne' (by positivity), Real.log_mul (by norm_num) hMpos.ne'] at hlog_ge
    calc Real.log (Q M) / Real.log M - 1 - Real.log 2 / Real.log M
        = (Real.log (Q M) - (Real.log 2 + Real.log M)) / Real.log M := by
            field_simp [hlog_pos.ne']; ring
      _ ≤ Real.log ((Q M / M : ℕ) : ℝ) / Real.log M :=
            div_le_div_of_nonneg_right hlog_ge hlog_pos.le
  let mid : ℝ := (α - 1) * ((r + R₀) / 2)
  have hmid_lt : mid < r * (α - 1) := by dsimp [mid]; nlinarith
  have hmid_gt : (α - 1) * R₀ < mid := by dsimp [mid]; nlinarith
  have hLHS_lim : Tendsto
      (fun M : ℕ ↦ ((⌊r * (M : ℝ)⌋₊ : ℕ) : ℝ) / M *
        (Real.log (Q M) / Real.log M - 1 - Real.log 2 / Real.log M))
      atTop (𝓝 (r * (α - 1))) := by
    simpa [sub_zero] using hK_div.mul ((hQ.sub (tendsto_const_nhds (x := (1 : ℝ)))).sub hlog2_div)
  have hJ_pos : ∀ᶠ M : ℕ in atTop, 1 ≤ J M := by
    filter_upwards [hM2, hJ.eventually (Ioi_mem_nhds (mul_pos (by linarith) hR₀.1))]
      with M hM2' hJM
    have hlogM_pos : 0 < (M : ℝ) * Real.log M :=
      mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hM2'))
    by_contra hJ0
    have hJeq : J M = 0 := by omega
    rw [hJeq, Nat.cast_zero, Real.log_zero, zero_div] at hJM
    linarith [mul_pos (by linarith : 0 < α - 1) hR₀.1]
  have hRHS_lim : Tendsto
      (fun M : ℕ ↦ Real.log (((J M * 2 ^ M : ℕ) : ℝ)) / ((M : ℝ) * Real.log M))
      atTop (𝓝 ((α - 1) * R₀)) := by
    have hsum : Tendsto
        (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M) + Real.log 2 / Real.log M)
        atTop (𝓝 ((α - 1) * R₀ + 0)) := hJ.add hlog2_div
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hM2, hJ_pos] with M hM2' hJ1
    have hMpos : (0 : ℝ) < M := by positivity
    have hJpos : (0 : ℝ) < J M := by exact_mod_cast hJ1
    have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2')
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul hJpos.ne' (by positivity),
      Real.log_pow]
    field_simp [hMpos.ne', hlog_pos.ne']
  filter_upwards [hM2, hM_r_pos, hM_pow, hb_lower, hJ_pos,
    hLHS_lim.eventually (Ioi_mem_nhds hmid_lt), hRHS_lim.eventually (Iio_mem_nhds hmid_gt)]
    with M hM2' hrM hMQ hb_lo hJ1 hLHS_gt hRHS_lt
  let b : ℕ := Q M / M
  let K : ℕ := ⌊r * (M : ℝ)⌋₊
  have hb1 : 1 ≤ b :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by exact_mod_cast (by linarith : (1 * M : ℝ) ≤ Q M))
  have hMpos : (0 : ℝ) < M := by positivity
  have hKM : K ≤ M := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans (by nlinarith : r * (M : ℝ) ≤ M)
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2')
  have hLHS_le : mid < ((K : ℝ) / M) * (Real.log (b : ℝ) / Real.log M) :=
    hLHS_gt.trans_le (mul_le_mul_of_nonneg_left hb_lo (by positivity))
  have hlog_lt : Real.log ((J M * 2 ^ M : ℕ) : ℝ) < Real.log ((b ^ K : ℕ) : ℝ) := by
    have h1 := (div_lt_iff₀ (mul_pos hMpos hlog_pos)).mp hRHS_lt
    have h2 := mul_lt_mul_of_pos_right hLHS_le (mul_pos hMpos hlog_pos)
    have h3 : ((K : ℝ) / M) * (Real.log (b : ℝ) / Real.log M) * ((M : ℝ) * Real.log M) =
        Real.log ((b ^ K : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; field_simp [hMpos.ne', hlog_pos.ne']
    linarith
  have hpow_nat : J M * 2 ^ M ≤ b ^ K := by
    have hlt_real : ((J M * 2 ^ M : ℕ) : ℝ) < ((b ^ K : ℕ) : ℝ) :=
      (Real.log_lt_log_iff (by exact_mod_cast Nat.mul_pos hJ1 (pow_pos (by decide) M))
        (by exact_mod_cast pow_pos hb1 K)).mp hlog_lt
    exact (Nat.cast_lt.mp hlt_real).le
  obtain ⟨C, hC_ib, hC_lt⟩ :=
    exists_isIndexBased_inter_lt_of_two_pow_le hb1 (Nat.mul_div_le (Q M) M) hKM hpow_nat
  refine ⟨C, hC_ib, fun i j hij ↦ ?_⟩
  have hltK : (codewordInterCard (C i) (C j) : ℝ) < K := by exact_mod_cast hC_lt i j hij
  linarith [Nat.floor_le (by positivity : 0 ≤ r * (M : ℝ)),
    mul_lt_mul_of_pos_right hr_lt_eps hMpos]

private lemma tendsto_log_floor_div {f g : ℕ → ℝ} {L : ℝ}
    (hg : Tendsto g atTop atTop) (hf_lim : Tendsto (fun M ↦ Real.log (f M) / g M) atTop (𝓝 L))
    (hf_atTop : Tendsto f atTop atTop) :
    Tendsto (fun M : ℕ ↦ Real.log (⌊f M⌋₊ : ℝ) / g M) atTop (𝓝 L) := by
  have hlow :
      Tendsto (fun M : ℕ ↦ Real.log (f M) / g M + Real.log (1 / 2) / g M) atTop (𝓝 (L + 0)) :=
    hf_lim.add (tendsto_const_nhds.div_atTop hg)
  rw [add_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hf_lim ?_ ?_
  · filter_upwards [hg.eventually_gt_atTop 0, hf_atTop.eventually_ge_atTop 2] with M hg0 hf2
    have hlog_ge := Real.log_le_log (by positivity)
      (by linarith [Nat.sub_one_lt_floor (f M)] : (1 / 2 : ℝ) * f M ≤ (⌊f M⌋₊ : ℝ))
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog_ge
    exact (by ring : Real.log (f M) / g M + Real.log (1 / 2) / g M =
      (Real.log (1 / 2) + Real.log (f M)) / g M).trans_le
      (div_le_div_of_nonneg_right hlog_ge hg0.le)
  · filter_upwards [hg.eventually_gt_atTop 0, hf_atTop.eventually_ge_atTop 1] with M hg0 hf1
    have hfl_pos : (0 : ℝ) < (⌊f M⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using hf1)
    exact div_le_div_of_nonneg_right (Real.log_le_log hfl_pos (Nat.floor_le (by linarith))) hg0.le

/-- Direct floor specialization of `eventually_exists_isIndexBased_inter_lt` for
`Q M = ⌊M ^ α⌋₊` and `J M = ⌊exp ((α - 1) * R₀ * M * log M)⌋₊`. -/
theorem eventually_exists_isIndexBased_inter_lt_floor {α R₀ ε : ℝ}
    (hα : 1 < α) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop,
      ∃ C : OuterCodebook ⌊(M : ℝ) ^ α⌋₊ M
          ⌊Real.exp ((α - 1) * R₀ * (M : ℝ) * Real.log M)⌋₊,
        IsIndexBased C ∧
          ∀ i j : Fin ⌊Real.exp ((α - 1) * R₀ * (M : ℝ) * Real.log M)⌋₊, i ≠ j →
            (codewordInterCard (C i) (C j) : ℝ) < (R₀ + ε) * M := by
  have hlogM : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQ_raw : Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) ^ α) / Real.log M) atTop (𝓝 α) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM2
    rw [Real.log_rpow (by positivity),
      mul_div_cancel_right₀ _ (Real.log_pos (by exact_mod_cast hM2)).ne']
  have hQ := tendsto_log_floor_div hlogM hQ_raw
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  let g : ℕ → ℝ := fun M ↦ (α - 1) * R₀ * (M : ℝ) * Real.log M
  have hML : Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.log M) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlogM
  have hg_top : Tendsto (fun M : ℕ ↦ Real.exp (g M)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (by simpa [g, mul_assoc] using Tendsto.const_mul_atTop (mul_pos (by linarith) hR₀.1) hML)
  have hJ_raw :
      Tendsto (fun M : ℕ ↦ Real.log (Real.exp (g M)) / ((M : ℝ) * Real.log M))
        atTop (𝓝 ((α - 1) * R₀)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM2
    have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
    have hML_pos : 0 < (M : ℝ) * Real.log M := mul_pos (by positivity) hlog_pos
    dsimp [g]; rw [Real.log_exp]; field_simp [hML_pos.ne']
  exact eventually_exists_isIndexBased_inter_lt hα hR₀ hε hQ
    (tendsto_log_floor_div hML hJ_raw hg_top)

end GreedyPacking

/-! ### 2. Upper Bound on `K_1` (`thm:k1_bound`) -/

section K1UpperBound

private lemma card_finset_inter_ge_le {Q M m : ℕ}
    (s : {u : Finset (Fin Q) // u.card = M}) :
    #{t : {u : Finset (Fin Q) // u.card = M} | m ≤ (s.1 ∩ t.1).card} ≤
      M.choose m * (Q - m).choose (M - m) := by
  have hsub : (Finset.univ.filter fun t : {v : Finset (Fin Q) // v.card = M} ↦
      m ≤ (s.1 ∩ t.1).card) ⊆
      (s.1.powersetCard m).biUnion fun u ↦
        Finset.univ.filter fun t : {v : Finset (Fin Q) // v.card = M} ↦ u ⊆ t.1 := by
    intro t ht
    obtain ⟨u, husub, hucard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp ht).2
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_powersetCard.mpr
      ⟨husub.trans Finset.inter_subset_left, hucard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, husub.trans Finset.inter_subset_right⟩⟩
  have hfiber : ∀ u ∈ s.1.powersetCard m,
      #{t : {v : Finset (Fin Q) // v.card = M} | u ⊆ t.1} ≤ (Q - m).choose (M - m) := by
    intro u hu
    have huc := (Finset.mem_powersetCard.mp hu).2
    let φ : {t : {v : Finset (Fin Q) // v.card = M} // u ⊆ t.1} →
        ((Finset.univ \ u).powersetCard (M - m)) :=
      fun t ↦ ⟨t.1.1 \ u, Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩,
         by rw [Finset.card_sdiff_of_subset t.2, t.1.2, huc]⟩⟩
    have hφ : Function.Injective φ := fun t₁ t₂ h ↦ by
      have hdiff : t₁.1.1 \ u = t₂.1.1 \ u := congrArg Subtype.val h
      ext1; ext1
      rw [← Finset.sdiff_union_of_subset t₁.2, ← Finset.sdiff_union_of_subset t₂.2, hdiff]
    have hle := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ u), Finset.card_univ, Fintype.card_fin,
      huc] at hle
    simpa [← Fintype.card_subtype] using hle
  calc
    #{t : {v : Finset (Fin Q) // v.card = M} | m ≤ (s.1 ∩ t.1).card} ≤
        ∑ u ∈ s.1.powersetCard m,
          #{t : {v : Finset (Fin Q) // v.card = M} | u ⊆ t.1} :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ s.1.powersetCard m, (Q - m).choose (M - m) := Finset.sum_le_sum hfiber
    _ = M.choose m * (Q - m).choose (M - m) := by
        rw [Finset.sum_const, Finset.card_powersetCard, s.2, smul_eq_mul]

private lemma rpow_div_choose_le_choose_div {Q M m : ℕ} (hM : 1 ≤ M) (hm : m ≤ M) (hMQ : M ≤ Q) :
    ((Q : ℝ) / M) ^ m * (M.choose m : ℝ) ≤ (Q.choose m : ℝ) := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hdesc_le : ((Q : ℝ) / M) ^ m * (M.descFactorial m : ℝ) ≤ (Q.descFactorial m : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    push_cast
    rw [show ((Q : ℝ) / M) ^ m = ∏ _r ∈ Finset.range m, ((Q : ℝ) / M) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun r _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _))
      fun r hr ↦ ?_
    have hrM : r < M := (Finset.mem_range.mp hr).trans_le hm
    rw [Nat.cast_sub hrM.le, Nat.cast_sub (hrM.trans_le hMQ).le, div_mul_eq_mul_div,
      div_le_iff₀ hMpos]
    nlinarith [mul_le_mul_of_nonneg_right
      (by exact_mod_cast hMQ : (M : ℝ) ≤ Q) (Nat.cast_nonneg r)]
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hQeq : (Q.descFactorial m : ℝ) = (m.factorial : ℝ) * (Q.choose m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose Q m
  have hMeq : (M.descFactorial m : ℝ) = (m.factorial : ℝ) * (M.choose m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M m
  rw [hQeq, hMeq] at hdesc_le
  nlinarith

private lemma ceil_max_packing_ineq {Q M J m : ℕ} {α c' : ℝ}
    (hM2 : 2 ≤ M) (hc' : 0 < c') (hQ : (M : ℝ) ^ α ≤ Q) (hm1 : 1 ≤ m)
    (hJ_le : Real.log J / (c' * Real.log M) ≤ (m : ℝ) - 1)
    (hexp_le : Real.exp 1 * (M : ℝ) ^ (2 - α + c') ≤ m) :
    (J : ℝ) * (Real.exp 1 * (M : ℝ) / m) ^ m ≤ ((Q : ℝ) / M) ^ m := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hJ_bound : (J : ℝ) ≤ ((M : ℝ) ^ c') ^ m := by
    rcases Nat.eq_zero_or_pos J with rfl | hJpos
    · simp only [Nat.cast_zero]; positivity
    · have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
      have hK_mul : Real.log J ≤ (c' * ((m : ℝ) - 1)) * Real.log M := by
        linarith [(div_le_iff₀ (mul_pos hc' hlogM)).mp hJ_le]
      have hJ_le_K : (J : ℝ) ≤ ((M : ℝ) ^ c') ^ (m - 1) := by
        rw [← Real.exp_log (by exact_mod_cast hJpos : (0 : ℝ) < J),
          ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le, Real.rpow_def_of_pos hMpos,
          Nat.cast_sub hm1, Nat.cast_one]
        exact Real.exp_le_exp.mpr (by linarith)
      exact hJ_le_K.trans (pow_le_pow_right₀
        (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M)) hc'.le) (Nat.sub_le m 1))
  have hbase : (M : ℝ) ^ c' ≤ (Q : ℝ) * m / (Real.exp 1 * (M : ℝ) ^ 2) := by
    have hQm := mul_le_mul hQ hexp_le (by positivity) (by positivity)
    have hid : (M : ℝ) ^ α * (Real.exp 1 * (M : ℝ) ^ (2 - α + c')) =
        (Real.exp 1 * (M : ℝ) ^ 2) * (M : ℝ) ^ c' := by
      calc (M : ℝ) ^ α * (Real.exp 1 * (M : ℝ) ^ (2 - α + c')) =
            Real.exp 1 * ((M : ℝ) ^ α * (M : ℝ) ^ (2 - α + c')) := by ring
        _ = Real.exp 1 * ((M : ℝ) ^ (2 : ℝ) * (M : ℝ) ^ c') := by
            rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos,
              show α + (2 - α + c') = 2 + c' by ring]
        _ = (Real.exp 1 * (M : ℝ) ^ 2) * (M : ℝ) ^ c' := by rw [Real.rpow_two]; ring
    rw [hid] at hQm
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  calc
    (J : ℝ) * (Real.exp 1 * (M : ℝ) / m) ^ m ≤
        ((Q : ℝ) * m / (Real.exp 1 * (M : ℝ) ^ 2)) ^ m * (Real.exp 1 * (M : ℝ) / m) ^ m :=
      mul_le_mul_of_nonneg_right
        (hJ_bound.trans (pow_le_pow_left₀ (by positivity) hbase m)) (by positivity)
    _ = ((Q : ℝ) / M) ^ m := by
      rw [← mul_pow]; congr 1; field_simp [hMpos.ne', (show (m : ℝ) ≠ 0 by positivity)]

/-- Theorem `thm:k1_bound` (`main.tex:248-275`): for `1 ≤ M`, `1 ≤ α`, `0 < c'`, and
`M ^ α ≤ Q`,
`separationK1 Q M J ≤ ⌈max (log J / (c' * log M)) (e * M ^ (2 - α + c'))⌉₊`. -/
theorem separationK1_le_ceil_max {Q M J : ℕ} {α c' : ℝ}
    (hM : 1 ≤ M) (hα : 1 ≤ α) (hc' : 0 < c') (hQ : (M : ℝ) ^ α ≤ Q) :
    separationK1 Q M J ≤
      ⌈max (Real.log J / (c' * Real.log M)) (Real.exp 1 * (M : ℝ) ^ (2 - α + c'))⌉₊ := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hMQ : M ≤ Q := by
    have h1 : (M : ℝ) ≤ (M : ℝ) ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) hα
    exact_mod_cast h1.trans hQ
  let K : ℕ := ⌈max (Real.log J / (c' * Real.log M)) (Real.exp 1 * (M : ℝ) ^ (2 - α + c'))⌉₊
  change separationK1 Q M J ≤ K
  by_cases hMK : M ≤ K
  · exact (separationK1_le_card hMQ J).trans hMK
  · have hKM : K < M := lt_of_not_ge hMK
    have hKpos : 1 ≤ K := Nat.succ_le_iff.mpr <| Nat.ceil_pos.mpr <|
      lt_max_of_lt_right (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hMpos _))
    let m : ℕ := K + 1
    have hJ_le : Real.log J / (c' * Real.log M) ≤ (m : ℝ) - 1 := by
      have := (le_max_left _ _).trans (Nat.le_ceil _ : _ ≤ (K : ℝ))
      have : (K : ℝ) = (m : ℝ) - 1 := by simp [m]
      linarith
    have hexp_le : Real.exp 1 * (M : ℝ) ^ (2 - α + c') ≤ m :=
      ((le_max_right _ _).trans (Nat.le_ceil _)).trans (by exact_mod_cast Nat.le_succ K)
    have hineq := ceil_max_packing_ineq (by omega : 2 ≤ M) hc' hQ (by omega : 1 ≤ m) hJ_le hexp_le
    have hJ_choose : J * (M.choose m) ^ 2 ≤ Q.choose m := by
      have hch := Real.choose_le_exp_mul_div_pow M (by omega : 1 ≤ m)
      have h2 : (J : ℝ) * (M.choose m : ℝ) ^ 2 ≤ (Q.choose m : ℝ) := calc
        (J : ℝ) * (M.choose m : ℝ) ^ 2 =
            ((J : ℝ) * (M.choose m : ℝ)) * (M.choose m : ℝ) := by ring
        _ ≤ ((J : ℝ) * (Real.exp 1 * (M : ℝ) / m) ^ m) * (M.choose m : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch (by positivity))
              (by positivity)
        _ ≤ ((Q : ℝ) / M) ^ m * (M.choose m : ℝ) :=
            mul_le_mul_of_nonneg_right hineq (by positivity)
        _ ≤ (Q.choose m : ℝ) := rpow_div_choose_le_choose_div hM hKM hMQ
      exact_mod_cast h2
    have hJ_mul : J * (M.choose m * (Q - m).choose (M - m)) ≤ Q.choose M := by
      have hmul : J * (M.choose m * (Q - m).choose (M - m)) * M.choose m ≤
          Q.choose M * M.choose m := calc
        J * (M.choose m * (Q - m).choose (M - m)) * M.choose m =
            (J * (M.choose m) ^ 2) * (Q - m).choose (M - m) := by ring
        _ ≤ Q.choose m * (Q - m).choose (M - m) := Nat.mul_le_mul_right _ hJ_choose
        _ = Q.choose M * M.choose m := (Nat.choose_mul hKM).symm
      exact Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hKM)
    let Ω := {s : Finset (Fin Q) // s.card = M}
    let bad : Ω → Ω → Prop := fun s t ↦ m ≤ (s.1 ∩ t.1).card
    have hcard_Ω : Fintype.card Ω = Q.choose M := by
      rw [Fintype.card_subtype, show Finset.univ.filter (fun s : Finset (Fin Q) ↦ s.card = M) =
          (Finset.univ : Finset (Fin Q)).powersetCard M by ext s; simp [Finset.mem_powersetCard],
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    obtain ⟨A, hA⟩ := exists_greedy_packing_of_mul_le bad
      (fun s t hst ↦ by simpa [bad, Finset.inter_comm] using hst)
      (fun s ↦ card_finset_inter_ge_le s)
      (Nat.mul_pos (Nat.choose_pos hKM) (Nat.choose_pos (Nat.sub_le_sub_right hMQ m)))
      (hcard_Ω ▸ hJ_mul)
    refine separationK1_le_of_codebook (isMultisetFree_outerCodebookOfFinsets A) fun i j hij ↦ ?_
    rw [codewordInterCard_outerCodebookOfFinsets]
    have hnot := hA i j hij
    dsimp [bad, m] at hnot
    omega

/-- Index-based companion to `separationK1_le_ceil_max` when `Q = M * b` with `1 ≤ b` and
`M ^ α ≤ Q`: constructs an `IsIndexBased` outer codebook with pairwise intersections bounded by
`⌈max (log J / (c' * log M)) (e * M ^ (2 - α + c'))⌉₊`. -/
theorem exists_isIndexBased_inter_le_ceil_max {M J b : ℕ} {α c' : ℝ}
    (hM : 1 ≤ M) (hb : 1 ≤ b) (_hα : 1 ≤ α) (hc' : 0 < c')
    (hQ : (M : ℝ) ^ α ≤ (M * b : ℕ)) :
    ∃ C : OuterCodebook (M * b) M J, IsIndexBased C ∧
      ∀ i j : Fin J, i ≠ j →
        codewordInterCard (C i) (C j) ≤
          ⌈max (Real.log J / (c' * Real.log M)) (Real.exp 1 * (M : ℝ) ^ (2 - α + c'))⌉₊ := by
  let K : ℕ := ⌈max (Real.log J / (c' * Real.log M)) (Real.exp 1 * (M : ℝ) ^ (2 - α + c'))⌉₊
  by_cases hMK : M ≤ K
  · exact ⟨codebookOfBlockMap (le_refl (M * b)) (fun _ _ ↦ ⟨0, hb⟩),
      isIndexBased_codebookOfBlockMap _ _, fun i j _ ↦ (codewordInterCard_le _ _).trans hMK⟩
  · have hKM : K < M := lt_of_not_ge hMK
    have hMpos : (0 : ℝ) < M := by positivity
    have hKpos : 1 ≤ K := Nat.succ_le_iff.mpr <| Nat.ceil_pos.mpr <|
      lt_max_of_lt_right (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hMpos _))
    let m : ℕ := K + 1
    have hJ_le : Real.log J / (c' * Real.log M) ≤ (m : ℝ) - 1 := by
      have := (le_max_left _ _).trans (Nat.le_ceil _ : _ ≤ (K : ℝ))
      have : (K : ℝ) = (m : ℝ) - 1 := by simp [m]
      linarith
    have hexp_le : Real.exp 1 * (M : ℝ) ^ (2 - α + c') ≤ m :=
      ((le_max_right _ _).trans (Nat.le_ceil _)).trans (by exact_mod_cast Nat.le_succ K)
    have hineq := ceil_max_packing_ineq (by omega : 2 ≤ M) hc' hQ (by omega : 1 ≤ m) hJ_le hexp_le
    have hJ_choose : J * M.choose m ≤ b ^ m := by
      have hdiv_eq : ((M * b : ℕ) : ℝ) / M = b := by rw [Nat.cast_mul]; field_simp [hMpos.ne']
      have hreal : (J : ℝ) * (M.choose m : ℝ) ≤ (b : ℝ) ^ m :=
        (mul_le_mul_of_nonneg_left
          (Real.choose_le_exp_mul_div_pow M (by omega : 1 ≤ m)) (by positivity)).trans
          (hineq.trans_eq (by rw [hdiv_eq]))
      exact_mod_cast hreal
    obtain ⟨C, hC_ib, hC_lt⟩ :=
      exists_isIndexBased_inter_lt_of_choose_le hb (le_refl (M * b)) hKM hJ_choose
    exact ⟨C, hC_ib, fun i j hij ↦ Nat.lt_succ_iff.mp (hC_lt i j hij)⟩

end K1UpperBound

/-! ### 3. Lower Bound on `K_2` and Erratum 1 (`thm:k2_bound`) -/

section K2LowerBound

/-- Finite pigeonhole lower bound for `K_2`: if `1 ≤ Q`, `K ≤ M`, and `Q ^ K < J / 2`, then
`K ≤ separationK2 Q M J`. -/
theorem le_separationK2_of_pow_lt {Q M J K : ℕ}
    (hQ : 1 ≤ Q) (hKM : K ≤ M) (hpow : Q ^ K < J / 2) :
    K ≤ separationK2 Q M J := by
  refine le_separationK2_of_forall hQ fun C ↦ ?_
  choose ℓ hℓ using fun i : Fin (J / 2) ↦ exists_listing (C i).1 (C i).2
  let pref : Fin (J / 2) → (Fin K → Fin Q) := fun i k ↦ ℓ i (Fin.castLE hKM k)
  obtain ⟨i, j, hij, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref (by
    simpa [Fintype.card_fun, Fintype.card_fin] using hpow)
  refine ⟨i, j, hij, ?_⟩
  let P : Multiset (Fin Q) := Finset.univ.val.map (pref i)
  have hP_le : ∀ (m : Fin (J / 2)) (hm : pref m = pref i), P ≤ (C m).1 := fun m hm ↦ by
    rw [← hℓ m, show P = (Finset.univ.val.map (Fin.castLE hKM)).map (ℓ m) by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun k _ ↦ congrFun hm.symm k]
    exact Multiset.map_le_map <| (Multiset.le_iff_subset
      ((Multiset.nodup_map_iff_of_injective
        (Fin.castLE_injective hKM)).mpr Finset.univ.nodup)).mpr
      fun x _ ↦ Finset.mem_val.mpr (Finset.mem_univ x)
  have hP_inter : P ≤ (C i).1 ∩ (C j).1 := Multiset.le_iff_count.mpr fun x ↦ by
    rw [Multiset.count_inter]
    exact le_min (Multiset.le_iff_count.mp (hP_le i rfl) x)
      (Multiset.le_iff_count.mp (hP_le j hpref.symm) x)
  rw [codewordInterCard_def]
  exact (by simp [P] : P.card = K) ▸ Multiset.card_le_card hP_inter

private lemma rpow_le_div_two_imp_lt {Q M J K : ℕ} {α : ℝ}
    (hM : 2 ≤ M) (hα : 1 < α) (hQ1 : 1 ≤ Q) (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α)
    (hJ4 : 4 ≤ J) (hKM : K ≤ M)
    (h_sub : (K : ℝ) < (1 / α) * (Real.log ((J : ℝ) / 2) / Real.log M))
    (h_succ : ((K + 1 : ℕ) : ℝ) ≤ (1 / α) * (Real.log ((J : ℝ) / 2) / Real.log M)) :
    K ≤ separationK2 Q M J := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hJ2pos : (0 : ℝ) < (J : ℝ) / 2 := by linarith [show (4 : ℝ) ≤ J by exact_mod_cast hJ4]
  have hid : α * ((1 / α) * (Real.log ((J : ℝ) / 2) / Real.log M)) =
      Real.log ((J : ℝ) / 2) / Real.log M := by field_simp [(by linarith : α ≠ 0)]
  have hK_mul : α * K * Real.log M < Real.log ((J : ℝ) / 2) := by
    have h1 := mul_lt_mul_of_pos_left h_sub (by linarith : 0 < α)
    rw [hid, lt_div_iff₀ hlogM] at h1; linarith
  have hQ_rpow : ((Q ^ K : ℕ) : ℝ) < (J : ℝ) / 2 := calc
    ((Q ^ K : ℕ) : ℝ) = (Q : ℝ) ^ K := by push_cast; rfl
    _ ≤ ((M : ℝ) ^ α) ^ K := pow_le_pow_left₀ (by positivity) hQ K
    _ = Real.exp (α * K * Real.log M) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le, Real.rpow_def_of_pos hMpos,
          mul_assoc, mul_comm (Real.log M), ← mul_assoc]
    _ < (J : ℝ) / 2 := (Real.exp_lt_exp.mpr hK_mul).trans_eq (Real.exp_log hJ2pos)
  have hK1_mul : α * ((K + 1 : ℕ) : ℝ) * Real.log M ≤ Real.log ((J : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left h_succ (by linarith : 0 ≤ α)
    rw [hid, le_div_iff₀ hlogM] at h1; linarith
  have hQ1_rpow : ((Q ^ (K + 1) : ℕ) : ℝ) ≤ (J : ℝ) / 2 := calc
    ((Q ^ (K + 1) : ℕ) : ℝ) = (Q : ℝ) ^ (K + 1) := by push_cast; rfl
    _ ≤ ((M : ℝ) ^ α) ^ (K + 1) := pow_le_pow_left₀ (by positivity) hQ (K + 1)
    _ = Real.exp (α * ((K + 1 : ℕ) : ℝ) * Real.log M) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le, Real.rpow_def_of_pos hMpos,
          mul_assoc, mul_comm (Real.log M), ← mul_assoc]
    _ ≤ (J : ℝ) / 2 := (Real.exp_le_exp.mpr hK1_mul).trans_eq (Real.exp_log hJ2pos)
  have hpow_lt : Q ^ K < J / 2 := by
    by_contra hle; push Not at hle
    have hJ_le_odd : (J : ℝ) ≤ 2 * ((J / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : J ≤ 2 * (J / 2) + 1)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rcases eq_or_lt_of_le hQ1 with rfl | hQ2
      · simp only [one_pow] at heq; omega
      · have h2J : 2 * ((J / 2 : ℕ) : ℝ) ≤ (J : ℝ) / 2 :=
          (by exact_mod_cast (heq ▸ (pow_succ' Q K ▸ Nat.mul_le_mul_right _ hQ2)) :
            2 * ((J / 2 : ℕ) : ℝ) ≤ ((Q ^ (K + 1) : ℕ) : ℝ)).trans hQ1_rpow
        linarith [show (4 : ℝ) ≤ J by exact_mod_cast hJ4]
    · have : ((J / 2 : ℕ) : ℝ) + 1 ≤ ((Q ^ K : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
  exact le_separationK2_of_pow_lt hQ1 hKM hpow_lt

private lemma floor_log_div_le_M {M : ℕ} {α v : ℝ} (hM : 2 ≤ M) (hα : 1 < α)
    (hv_pos : 0 < v) (hv_le_pow : v ≤ (M : ℝ) ^ (α * M)) :
    ⌊(1 / α) * (Real.log v / Real.log M)⌋₊ ≤ M := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hlog_le : Real.log v ≤ (α * M) * Real.log M :=
    (Real.log_le_log hv_pos hv_le_pow).trans_eq (Real.log_rpow hMpos _)
  have hv_le : (1 / α) * (Real.log v / Real.log M) ≤ M := calc
    (1 / α) * (Real.log v / Real.log M) ≤ (1 / α) * (((α * M) * Real.log M) / Real.log M) := by
      gcongr
    _ = M := by field_simp [(by linarith : α ≠ 0), hlogM.ne']
  by_cases h : 0 ≤ (1 / α) * (Real.log v / Real.log M)
  · exact_mod_cast (Nat.floor_le h).trans hv_le
  · rw [Nat.floor_of_nonpos (le_of_not_ge h)]; exact Nat.zero_le M

/-- Sharp `- 1` repair of `thm:k2_bound` (`main.tex:277-293`): for `2 ≤ M`, `1 < α`, `1 ≤ Q`,
`Q ≤ M ^ α`, `4 ≤ J`, and `J ≤ 2 * M ^ (α * M)`,
`⌊(1 / α) * (Real.log (J / 2) / Real.log M)⌋₊ - 1 ≤ separationK2 Q M J`. -/
theorem floor_sub_one_le_separationK2 {Q M J : ℕ} {α : ℝ}
    (hM : 2 ≤ M) (hα : 1 < α) (hQ1 : 1 ≤ Q) (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α)
    (hJ4 : 4 ≤ J) (hJ : (J : ℝ) ≤ 2 * (M : ℝ) ^ (α * M)) :
    ⌊(1 / α) * (Real.log ((J : ℝ) / 2) / Real.log M)⌋₊ - 1 ≤ separationK2 Q M J := by
  let v : ℝ := (1 / α) * (Real.log ((J : ℝ) / 2) / Real.log M)
  change ⌊v⌋₊ - 1 ≤ separationK2 Q M J
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hJ2 : (2 : ℝ) ≤ (J : ℝ) / 2 := by linarith [show (4 : ℝ) ≤ J by exact_mod_cast hJ4]
  have hv_nn : 0 ≤ v := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (J : ℝ) / 2); positivity
  have hKM : ⌊v⌋₊ - 1 ≤ M :=
    (Nat.sub_le _ 1).trans (floor_log_div_le_M hM hα (by linarith) (by linarith))
  by_cases h0 : ⌊v⌋₊ = 0
  · simp [h0]
  · have hfl_pos : 1 ≤ ⌊v⌋₊ := Nat.pos_of_ne_zero h0
    have hK_lt : ((⌊v⌋₊ - 1 : ℕ) : ℝ) < v :=
      (by exact_mod_cast Nat.sub_lt hfl_pos Nat.zero_lt_one :
        ((⌊v⌋₊ - 1 : ℕ) : ℝ) < (⌊v⌋₊ : ℝ)).trans_le (Nat.floor_le hv_nn)
    have hK1_le : (((⌊v⌋₊ - 1 + 1 : ℕ) : ℝ)) ≤ v := by
      rw [Nat.sub_add_cancel hfl_pos]; exact Nat.floor_le hv_nn
    exact rpow_le_div_two_imp_lt hM hα hQ1 hQ hJ4 hKM hK_lt hK1_le

/-- Strict-margin companion to `floor_sub_one_le_separationK2`: when `Q ^ ⌊...⌋₊ < J / 2` holds
strictly, no `- 1` adjustment is needed. -/
theorem floor_le_separationK2_of_pow_lt {Q M J : ℕ} {α : ℝ}
    (hM : 2 ≤ M) (hα : 1 < α) (hQ1 : 1 ≤ Q) (hJ4 : 4 ≤ J)
    (hJ : (J : ℝ) ≤ 2 * (M : ℝ) ^ (α * M))
    (hpow : Q ^ ⌊(1 / α) * (Real.log ((J : ℝ) / 2) / Real.log M)⌋₊ < J / 2) :
    ⌊(1 / α) * (Real.log ((J : ℝ) / 2) / Real.log M)⌋₊ ≤ separationK2 Q M J :=
  have hJ2pos : (0 : ℝ) < (J : ℝ) / 2 := by linarith [show (4 : ℝ) ≤ J by exact_mod_cast hJ4]
  le_separationK2_of_pow_lt hQ1 (floor_log_div_le_M hM hα hJ2pos (by linarith)) hpow

/-- Sharp `J / 2 - 1` repair of `thm:k2_bound` (`main.tex:277-293`): for `2 ≤ M`, `1 < α`,
`1 ≤ Q`, `Q ≤ M ^ α`, `6 ≤ J`, and `(J / 2 - 1 : ℕ) ≤ M ^ (α * M)`,
`⌊(1 / α) * (Real.log ((J / 2 - 1 : ℕ) : ℝ) / Real.log M)⌋₊ ≤ separationK2 Q M J`. -/
theorem floor_log_pred_le_separationK2 {Q M J : ℕ} {α : ℝ}
    (hM : 2 ≤ M) (hα : 1 < α) (hQ1 : 1 ≤ Q) (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α)
    (hJ6 : 6 ≤ J) (hJ : ((J / 2 - 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ (α * M)) :
    ⌊(1 / α) * (Real.log ((J / 2 - 1 : ℕ) : ℝ) / Real.log M)⌋₊ ≤ separationK2 Q M J := by
  let K : ℕ := ⌊(1 / α) * (Real.log ((J / 2 - 1 : ℕ) : ℝ) / Real.log M)⌋₊
  change K ≤ separationK2 Q M J
  have hMpos : (0 : ℝ) < M := by positivity
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hpred_ge : (2 : ℝ) ≤ ((J / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ J / 2 - 1)
  have hv_nn : 0 ≤ (1 / α) * (Real.log ((J / 2 - 1 : ℕ) : ℝ) / Real.log M) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ ((J / 2 - 1 : ℕ) : ℝ)); positivity
  have hKM : K ≤ M := floor_log_div_le_M hM hα (by linarith) hJ
  have hK_mul : α * K * Real.log M ≤ Real.log ((J / 2 - 1 : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (Nat.floor_le hv_nn) (by linarith : 0 ≤ α)
    have hid : α * ((1 / α) * (Real.log ((J / 2 - 1 : ℕ) : ℝ) / Real.log M)) =
        Real.log ((J / 2 - 1 : ℕ) : ℝ) / Real.log M := by field_simp [(by linarith : α ≠ 0)]
    rw [hid, le_div_iff₀ hlogM] at h1; linarith
  have hQK_le : ((Q ^ K : ℕ) : ℝ) ≤ ((J / 2 - 1 : ℕ) : ℝ) := calc
    ((Q ^ K : ℕ) : ℝ) = (Q : ℝ) ^ K := by push_cast; rfl
    _ ≤ ((M : ℝ) ^ α) ^ K := pow_le_pow_left₀ (by positivity) hQ K
    _ = Real.exp (α * K * Real.log M) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le, Real.rpow_def_of_pos hMpos,
          mul_assoc, mul_comm (Real.log M), ← mul_assoc]
    _ ≤ ((J / 2 - 1 : ℕ) : ℝ) :=
        (Real.exp_le_exp.mpr hK_mul).trans_eq (Real.exp_log (by linarith))
  have hQK_nat : Q ^ K ≤ J / 2 - 1 := by exact_mod_cast hQK_le
  have hJ2 : 1 ≤ J / 2 := by omega
  exact le_separationK2_of_pow_lt hQ1 hKM (by omega)

/-- Erratum 1 infinite counterexample family (`thm:k2_bound`, `main.tex:277-293`): for every
`M ≥ 2`, with `α = 2`, `Q = M ^ 2`, and `J = 2 * M ^ 2`, all standing assumptions hold
(`(J : ℝ) ≤ 2 * (M : ℝ) ^ ((2 : ℝ) * M)`), yet `separationK2 (M ^ 2) M (2 * M ^ 2) = 0` while
`⌊(1 / (2 : ℝ)) * (Real.log ((J : ℝ) / 2) / Real.log M)⌋₊ = 1`. -/
theorem counterexample_separationK2_family {M : ℕ} (hM : 2 ≤ M) :
    ((2 * M ^ 2 : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ ((2 : ℝ) * M) ∧
      separationK2 (M ^ 2) M (2 * M ^ 2) = 0 ∧
      ⌊(1 / (2 : ℝ)) * (Real.log (((2 * M ^ 2 : ℕ) : ℝ) / 2) / Real.log M)⌋₊ = 1 := by
  have hM1 : 1 ≤ M := by omega
  have hJ_le : ((2 * M ^ 2 : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ ((2 : ℝ) * M) := by
    have hreal : (M : ℝ) ^ (2 : ℕ) ≤ (M : ℝ) ^ (2 * M) := by
      exact_mod_cast Nat.pow_le_pow_right hM1 (by omega : 2 ≤ 2 * M)
    calc ((2 * M ^ 2 : ℕ) : ℝ) = 2 * (M : ℝ) ^ (2 : ℕ) := by push_cast; ring
      _ ≤ 2 * (M : ℝ) ^ (2 * M) := by gcongr
      _ = 2 * (M : ℝ) ^ ((2 : ℝ) * M) := by
          rw [← Real.rpow_natCast, show ((2 * M : ℕ) : ℝ) = (2 : ℝ) * M by push_cast; ring]
  have hK2_zero : separationK2 (M ^ 2) M (2 * M ^ 2) = 0 := by
    let C : OuterCodebook (M ^ 2) M (2 * M ^ 2 / 2) := fun i ↦
      ⟨Multiset.replicate M ⟨i.1, by omega⟩, Multiset.card_replicate M _⟩
    obtain ⟨i, j, hij, hge⟩ := exists_pair_ge_separationK2 (pow_pos hM1 2) (by nlinarith) C
    have hinter0 : codewordInterCard (C i) (C j) = 0 := by
      rw [codewordInterCard_eq_sum_min_count]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hi : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      by_cases hxi : x.1 = i.1
      · have hj0 : (C j).1.count x = 0 := by
          simp only [C, Multiset.count_replicate, ite_eq_right_iff]
          intro h; have hjx : j.1 = x.1 := congrArg Fin.val h; omega
        simp [hj0]
      · have hi0 : (C i).1.count x = 0 := by
          simp only [C, Multiset.count_replicate, ite_eq_right_iff]
          intro h; have hix : i.1 = x.1 := congrArg Fin.val h; omega
        simp [hi0]
    omega
  have hfloor :
      ⌊(1 / (2 : ℝ)) * (Real.log (((2 * M ^ 2 : ℕ) : ℝ) / 2) / Real.log M)⌋₊ = 1 := by
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
    rw [show (((2 * M ^ 2 : ℕ) : ℝ) / 2) = (M : ℝ) ^ (2 : ℕ) by push_cast; ring, Real.log_pow]
    push_cast
    rw [show (1 / (2 : ℝ)) * ((2 : ℝ) * Real.log M / Real.log M) = 1 by field_simp [hlogM.ne'],
      Nat.floor_one]
  exact ⟨hJ_le, hK2_zero, hfloor⟩

/-- Concrete Erratum 1 counterexample (`thm:k2_bound`, `main.tex:277-293`): for `M = 2, α = 2,
Q = 4, J = 8`, `separationK2 4 2 8 = 0 < 1 = ⌊(1 / 2) * (log (8 / 2) / log 2)⌋₊`. -/
theorem counterexample_separationK2_bound :
    separationK2 4 2 8 < ⌊(1 / (2 : ℝ)) * (Real.log ((8 : ℝ) / 2) / Real.log 2)⌋₊ ∧
      separationK2 4 2 8 = 0 ∧
      ⌊(1 / (2 : ℝ)) * (Real.log ((8 : ℝ) / 2) / Real.log 2)⌋₊ = 1 := by
  have hfam := counterexample_separationK2_family (M := 2) (by decide)
  have hK2 : separationK2 4 2 8 = 0 := hfam.2.1
  have hfl : ⌊(1 / (2 : ℝ)) * (Real.log ((8 : ℝ) / 2) / Real.log 2)⌋₊ = 1 := by
    simpa [show ((2 * 2 ^ 2 : ℕ) : ℝ) = 8 by norm_num] using hfam.2.2
  exact ⟨by omega, hK2, hfl⟩

end K2LowerBound

/-! ### 4. Plotkin / Cauchy-Schwarz Lower Bound on `K_3` (`thm:k_large`) -/

section K3LowerBound

private lemma plotkin_pair_bound {Q M J' : ℕ} (hQ : 1 ≤ Q) (hJ'2 : 2 ≤ J')
    {C : OuterCodebook Q M J'} (hC : IsMultisetFree C) :
    ∃ i j : Fin J', i ≠ j ∧
      ((M : ℝ) ^ 2 * J') / ((Q : ℝ) * ((J' : ℝ) - 1)) - (M : ℝ) / ((J' : ℝ) - 1) ≤
        (codewordInterCard (C i) (C j) : ℝ) := by
  let S : Fin J' → Finset (Fin Q) := fun i ↦ (C i).1.toFinset
  have hS_card : ∀ i : Fin J', (S i).card = M := fun i ↦
    (Multiset.toFinset_card_of_nodup ((isMultisetFree_iff _).mp hC i)).trans (C i).2
  let c : Fin Q → ℕ := fun x ↦ #{i : Fin J' | x ∈ S i}
  have hc_sum : ∀ x : Fin Q, c x = ∑ i : Fin J', if x ∈ S i then 1 else 0 := fun x ↦ by
    dsimp [c]; rw [Finset.card_filter]
  have hsum_c : (∑ x : Fin Q, (c x : ℝ)) = (M : ℝ) * J' := by
    have hnat : ∑ x : Fin Q, c x = M * J' := calc
      ∑ x : Fin Q, c x = ∑ x : Fin Q, ∑ i : Fin J', (if x ∈ S i then 1 else 0) :=
        Finset.sum_congr rfl fun x _ ↦ hc_sum x
      _ = ∑ i : Fin J', ∑ x : Fin Q, (if x ∈ S i then 1 else 0) := Finset.sum_comm
      _ = ∑ i : Fin J', (S i).card := Finset.sum_congr rfl fun i _ ↦ by
          simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = M * J' := by simp [hS_card, mul_comm]
    exact_mod_cast hnat
  have hcs : ((M : ℝ) * J') ^ 2 ≤ (Q : ℝ) * ∑ x : Fin Q, (c x : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin Q))
      (fun _ ↦ (1 : ℝ)) (fun x ↦ (c x : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    rwa [hsum_c] at h
  have hsum_sq :
      (∑ x : Fin Q, (c x : ℝ) ^ 2) =
        (M : ℝ) * J' + ∑ i : Fin J', ∑ j ∈ Finset.univ.erase i, ((S i ∩ S j).card : ℝ) := by
    have h1 : ∀ x : Fin Q, c x ^ 2 = ∑ i : Fin J', ∑ j : Fin J', if x ∈ S i ∩ S j then 1 else 0 :=
      fun x ↦ by
        rw [sq, hc_sum x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : x ∈ S i <;> by_cases hj : x ∈ S j <;> simp [hi, hj]
    have hnat : ∑ x : Fin Q, c x ^ 2 =
        M * J' + ∑ i : Fin J', ∑ j ∈ Finset.univ.erase i, (S i ∩ S j).card := calc
      ∑ x : Fin Q, c x ^ 2 =
          ∑ x : Fin Q, ∑ i : Fin J', ∑ j : Fin J', if x ∈ S i ∩ S j then 1 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ h1 x
      _ = ∑ i : Fin J', ∑ j : Fin J', ∑ x : Fin Q, if x ∈ S i ∩ S j then 1 else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin J', ∑ j : Fin J', (S i ∩ S j).card :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : Fin J', ((S i).card + ∑ j ∈ Finset.univ.erase i, (S i ∩ S j).card) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (S i ∩ S j).card) (Finset.mem_univ i),
            Finset.inter_self]
      _ = M * J' + ∑ i : Fin J', ∑ j ∈ Finset.univ.erase i, (S i ∩ S j).card := by
        rw [Finset.sum_add_distrib]; simp [hS_card, mul_comm]
    exact_mod_cast hnat
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hJ'sub : (0 : ℝ) < (J' : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ J' by exact_mod_cast hJ'2]
  let K : ℝ := ((M : ℝ) ^ 2 * J') / ((Q : ℝ) * ((J' : ℝ) - 1)) - (M : ℝ) / ((J' : ℝ) - 1)
  by_contra hnone; push Not at hnone
  have hpair_lt : ∀ i : Fin J', ∀ j ∈ Finset.univ.erase i, ((S i ∩ S j).card : ℝ) < K :=
    fun i j hj ↦ (codewordInterCard_eq_toFinset_inter_card ((isMultisetFree_iff _).mp hC i)) ▸
      hnone i j (Finset.mem_erase.mp hj).1.symm
  let z0 : Fin J' := ⟨0, by omega⟩
  let z1 : Fin J' := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := fun h ↦ by have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hinner : ∀ i : Fin J',
      (∑ j ∈ Finset.univ.erase i, ((S i ∩ S j).card : ℝ)) < ((J' : ℝ) - 1) * K := fun i ↦ by
    have hne : (Finset.univ.erase i).Nonempty := by
      by_cases hi0 : i = z0
      · exact ⟨z1, Finset.mem_erase.mpr ⟨by rw [hi0]; exact h01.symm, Finset.mem_univ _⟩⟩
      · exact ⟨z0, Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ _⟩⟩
    calc ∑ j ∈ Finset.univ.erase i, ((S i ∩ S j).card : ℝ) <
          ∑ _j ∈ Finset.univ.erase i, K := Finset.sum_lt_sum_of_nonempty hne (hpair_lt i)
      _ = ((J' : ℝ) - 1) * K := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ J'), Nat.cast_one]
  have hsum_lt : (∑ i : Fin J', ∑ j ∈ Finset.univ.erase i, ((S i ∩ S j).card : ℝ)) <
      (J' : ℝ) * ((J' : ℝ) - 1) * K := calc
    ∑ i : Fin J', ∑ j ∈ Finset.univ.erase i, ((S i ∩ S j).card : ℝ) <
        ∑ _i : Fin J', (((J' : ℝ) - 1) * K) :=
      Finset.sum_lt_sum_of_nonempty ⟨z0, Finset.mem_univ _⟩ fun i _ ↦ hinner i
    _ = (J' : ℝ) * ((J' : ℝ) - 1) * K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have heq_RHS :
      (Q : ℝ) * ((M : ℝ) * J' + (J' : ℝ) * ((J' : ℝ) - 1) * K) = ((M : ℝ) * J') ^ 2 := by
    dsimp [K]; field_simp [hQpos.ne', hJ'sub.ne']; ring
  nlinarith

/-- Finite-parameter Plotkin / Cauchy-Schwarz lower bound on `K_3`:
for `1 ≤ Q`, `M ≤ Q`, and `4 ≤ J` (with `J' := J / 2 ≥ 2`),
`M ^ 2 * J' / (Q * (J' - 1)) - M / (J' - 1) ≤ separationK3 Q M J`. -/
theorem separationK3_ge_plotkin_nat {Q M J : ℕ}
    (hQ : 1 ≤ Q) (hMQ : M ≤ Q) (hJ : 4 ≤ J) :
    ((M : ℝ) ^ 2 * (J / 2 : ℕ)) / ((Q : ℝ) * (((J / 2 : ℕ) : ℝ) - 1)) -
        (M : ℝ) / (((J / 2 : ℕ) : ℝ) - 1) ≤
      (separationK3 Q M J : ℝ) := by
  let K : ℝ := ((M : ℝ) ^ 2 * (J / 2 : ℕ)) / ((Q : ℝ) * (((J / 2 : ℕ) : ℝ) - 1)) -
    (M : ℝ) / (((J / 2 : ℕ) : ℝ) - 1)
  change K ≤ (separationK3 Q M J : ℝ)
  rcases le_or_gt K 0 with hK0 | hKpos
  · exact hK0.trans (Nat.cast_nonneg _)
  · have hK_nat : ⌈K⌉₊ ≤ separationK3 Q M J := by
      refine le_separationK3_of_forall hMQ fun C hC ↦ ?_
      obtain ⟨i, j, hij, hge⟩ := plotkin_pair_bound hQ (by omega : 2 ≤ J / 2) hC
      exact ⟨i, j, hij, Nat.ceil_le.mpr hge⟩
    exact (Nat.le_ceil K).trans (by exact_mod_cast hK_nat)

/-- Theorem `thm:k_large` (`main.tex:371-405`): for `2 ≤ M`, `α ∈ (1, 2)`, `M ≤ Q`,
`Q ≤ M ^ α`, and `2 * M ^ α < J`,
both `M ^ (2 - α) - M / ((J / 2 : ℕ) - 1) ≤ separationK3 Q M J` and
`M ^ (2 - α) - M / ((J : ℝ) / 2 - 1) ≤ separationK3 Q M J` hold. -/
theorem separationK3_ge_rpow_sub {Q M J : ℕ} {α : ℝ}
    (hM : 2 ≤ M) (hα : α ∈ Set.Ioo (1 : ℝ) 2) (hMQ : M ≤ Q) (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α)
    (hJ : 2 * (M : ℝ) ^ α < J) :
    (M : ℝ) ^ (2 - α) - (M : ℝ) / (((J / 2 : ℕ) : ℝ) - 1) ≤ (separationK3 Q M J : ℝ) ∧
      (M : ℝ) ^ (2 - α) - (M : ℝ) / ((J : ℝ) / 2 - 1) ≤ (separationK3 Q M J : ℝ) := by
  have hQ1 : 1 ≤ Q := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  have hMa_gt2 : 2 < (M : ℝ) ^ α := calc
    (2 : ℝ) ≤ M := by exact_mod_cast hM
    _ = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < (M : ℝ) ^ α := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hM) hα.1
  have hJ_gt4 : 4 < J := by exact_mod_cast (by linarith : (4 : ℝ) < J)
  have hJ5 : 5 ≤ J := by omega
  let J' : ℕ := J / 2
  have hJ'sub : (0 : ℝ) < (J' : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ J' by exact_mod_cast (by omega : 2 ≤ J')]
  have hJ2sub : (0 : ℝ) < (J : ℝ) / 2 - 1 := by linarith
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hM2_Q_ge : (M : ℝ) ^ (2 - α) ≤ (M : ℝ) ^ 2 / Q := by
    rw [le_div_iff₀ hQpos]
    calc (M : ℝ) ^ (2 - α) * Q ≤ (M : ℝ) ^ (2 - α) * (M : ℝ) ^ α :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = (M : ℝ) ^ 2 := by rw [← Real.rpow_add hMpos, sub_add_cancel, Real.rpow_two]
  have hplot := separationK3_ge_plotkin_nat hQ1 hMQ (by omega : 4 ≤ J)
  have hdiv : ((M : ℝ) ^ 2 * J') / ((Q : ℝ) * ((J' : ℝ) - 1)) =
      (M : ℝ) ^ 2 / Q + ((M : ℝ) ^ 2 / Q) / ((J' : ℝ) - 1) := by
    field_simp [hQpos.ne', hJ'sub.ne']; ring
  have hnat_bound : (M : ℝ) ^ (2 - α) - (M : ℝ) / ((J' : ℝ) - 1) ≤ (separationK3 Q M J : ℝ) := by
    have : 0 ≤ ((M : ℝ) ^ 2 / Q) / ((J' : ℝ) - 1) := by positivity
    linarith
  have hreal_bound :
      (M : ℝ) ^ (2 - α) - (M : ℝ) / ((J : ℝ) / 2 - 1) ≤ (separationK3 Q M J : ℝ) := by
    have hJ'le : (J' : ℝ) ≤ (J : ℝ) / 2 := by
      have : 2 * (J' : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.mul_div_le J 2
      linarith
    have hJ'ge : (J : ℝ) / 2 - 1 / 2 ≤ (J' : ℝ) := by
      have : (J : ℝ) ≤ 2 * (J' : ℝ) + 1 := by exact_mod_cast (by omega : J ≤ 2 * J' + 1)
      linarith
    have hdiff : (M : ℝ) / ((J' : ℝ) - 1) - (M : ℝ) / ((J : ℝ) / 2 - 1) =
        ((M : ℝ) * ((J : ℝ) / 2 - (J' : ℝ))) / (((J' : ℝ) - 1) * ((J : ℝ) / 2 - 1)) := by
      rw [div_sub_div _ _ hJ'sub.ne' hJ2sub.ne']; congr 1; ring
    have hslack : (M : ℝ) / ((J' : ℝ) - 1) - (M : ℝ) / ((J : ℝ) / 2 - 1) ≤
        ((M : ℝ) ^ 2 / Q) / ((J' : ℝ) - 1) := by
      rw [hdiff, div_le_div_iff₀ (mul_pos hJ'sub hJ2sub) hJ'sub]
      have hnum : (M : ℝ) * ((J : ℝ) / 2 - (J' : ℝ)) ≤ (M : ℝ) / 2 := by nlinarith
      have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hprod : (M : ℝ) / 2 ≤ ((M : ℝ) ^ 2 / Q) * ((J : ℝ) / 2 - 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : (Q : ℝ) / 2 ≤ (J : ℝ) / 2 - 1)
          (sq_nonneg (M : ℝ)), mul_nonneg (by linarith : (0 : ℝ) ≤ M - 1)
          (mul_nonneg hMpos.le hQpos.le)]
      nlinarith
    linarith
  exact ⟨hnat_bound, hreal_bound⟩

end K3LowerBound

/-! ### 5. Asymptotic Scaling Corollaries for `K_1` and `K_2` -/

section AsymptoticScaling

/-- Asymptotic upper scaling for `K_1` (`eq:K1_scaling` in `main.tex:324`):
under `1 < α`, `0 < c`, `exp (M ^ (2 - α + c)) ≤ J M` eventually, `log (J M) / log M → ∞`,
and `M ^ α ≤ Q M` eventually, there exists `C₁ > 0` such that
eventually `separationK1 (Q M) M (J M) ≤ C₁ * (log (J M) / log M)`. -/
theorem eventually_separationK1_le_mul_log_div_log {α c : ℝ} {Q J : ℕ → ℕ}
    (hα : 1 < α) (hc : 0 < c)
    (hQ : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ α ≤ Q M)
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ᶠ M : ℕ in atTop,
        (separationK1 (Q M) M (J M) : ℝ) ≤ C₁ * (Real.log (J M) / Real.log M) := by
  let c' : ℝ := c / 2
  have hc' : 0 < c' := by positivity
  refine ⟨2 / c', by positivity, ?_⟩
  have hdiv_M : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ) ^ (c / 2)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by positivity : 0 < c / 2)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have hexp_dom : ∀ᶠ M : ℕ in atTop,
      Real.exp 1 * (M : ℝ) ^ (2 - α + c') ≤ (1 / c') * (Real.log (J M) / Real.log M) := by
    filter_upwards [eventually_ge_atTop 2, hJ_lo,
      hdiv_M.eventually_le_const (by positivity : 0 < 1 / (c' * Real.exp 1))]
      with M hM2 hJM hsmall
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
    have hlogJ : (M : ℝ) ^ (2 - α + c) ≤ Real.log (J M) := by
      simpa using Real.log_le_log (Real.exp_pos _) hJM
    have hsplit : (M : ℝ) ^ (2 - α + c) = (M : ℝ) ^ (2 - α + c') * (M : ℝ) ^ (c / 2) := by
      rw [← Real.rpow_add hMpos, show (2 - α + c') + c / 2 = 2 - α + c by dsimp [c']; ring]
    have hratio : Real.exp 1 * Real.log (M : ℝ) ≤ (1 / c') * (M : ℝ) ^ (c / 2) := calc
      Real.exp 1 * Real.log (M : ℝ) ≤
          Real.exp 1 * ((1 / (c' * Real.exp 1)) * (M : ℝ) ^ (c / 2)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hsmall) (Real.exp_pos 1).le
      _ = (1 / c') * (M : ℝ) ^ (c / 2) := by field_simp [hc'.ne', (Real.exp_pos 1).ne']
    have h1 : Real.exp 1 * (M : ℝ) ^ (2 - α + c') =
        (M : ℝ) ^ (2 - α + c') * (Real.exp 1 * Real.log M) / Real.log M := by
      field_simp [hlogM_pos.ne']
    calc Real.exp 1 * (M : ℝ) ^ (2 - α + c') =
          (M : ℝ) ^ (2 - α + c') * (Real.exp 1 * Real.log M) / Real.log M := h1
      _ ≤ (M : ℝ) ^ (2 - α + c') * ((1 / c') * (M : ℝ) ^ (c / 2)) / Real.log M := by gcongr
      _ = (1 / c') * ((M : ℝ) ^ (2 - α + c) / Real.log M) := by rw [hsplit]; ring
      _ ≤ (1 / c') * (Real.log (J M) / Real.log M) := by gcongr
  filter_upwards [eventually_ge_atTop 2, hQ, hJ_hi.eventually_ge_atTop c', hexp_dom]
    with M hM2 hQM hJbig hexp
  have hK1_le := separationK1_le_ceil_max (J := J M) (by omega : 1 ≤ M) hα.le hc' hQM
  let mval : ℝ := max (Real.log (J M) / (c' * Real.log M)) (Real.exp 1 * (M : ℝ) ^ (2 - α + c'))
  have hmax_le : mval ≤ (1 / c') * (Real.log (J M) / Real.log M) :=
    max_le (le_of_eq (by ring)) hexp
  have hceil_lt : (⌈mval⌉₊ : ℝ) < (1 / c') * (Real.log (J M) / Real.log M) + 1 :=
    (Nat.ceil_lt_add_one (le_max_of_le_right (by positivity))).trans_le (by linarith)
  have hone_le : (1 : ℝ) ≤ (1 / c') * (Real.log (J M) / Real.log M) := calc
    (1 : ℝ) = (1 / c') * c' := by field_simp [hc'.ne']
    _ ≤ (1 / c') * (Real.log (J M) / Real.log M) := by gcongr
  have hK1_real : (separationK1 (Q M) M (J M) : ℝ) ≤ (⌈mval⌉₊ : ℝ) := by exact_mod_cast hK1_le
  calc (separationK1 (Q M) M (J M) : ℝ) ≤ (1 / c') * (Real.log (J M) / Real.log M) + 1 :=
        hK1_real.trans hceil_lt.le
    _ ≤ (1 / c') * (Real.log (J M) / Real.log M) + (1 / c') * (Real.log (J M) / Real.log M) :=
        by linarith
    _ = (2 / c') * (Real.log (J M) / Real.log M) := by ring

/-- Asymptotic lower scaling for `K_2` (`eq:K2_floor` in `main.tex:341`):
under `1 < α`, `1 ≤ Q M`, `(Q M : ℝ) ≤ C₀ * (M : ℝ) ^ α` with `1 ≤ C₀`,
`Real.log (J M) / Real.log M → ∞`, and `(J M : ℝ) ≤ 2 * (M : ℝ) ^ (α * M)` eventually,
there exists `C₂ > 0` such that eventually
`C₂ * (log (J M) / log M) ≤ separationK2 (Q M) M (J M)`. -/
theorem eventually_mul_log_div_log_le_separationK2 {α C₀ : ℝ} {Q J : ℕ → ℕ}
    (hα : 1 < α) (_hC₀ : 1 ≤ C₀)
    (hQ1 : ∀ᶠ M : ℕ in atTop, 1 ≤ Q M)
    (hQ : ∀ᶠ M : ℕ in atTop, (Q M : ℝ) ≤ C₀ * (M : ℝ) ^ α)
    (hJ_lo : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_hi : ∀ᶠ M : ℕ in atTop, (J M : ℝ) ≤ 2 * (M : ℝ) ^ (α * M)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ᶠ M : ℕ in atTop,
        C₂ * (Real.log (J M) / Real.log M) ≤ (separationK2 (Q M) M (J M) : ℝ) := by
  let α' : ℝ := α + 1
  have hα' : 1 < α' := by linarith
  refine ⟨1 / (8 * α'), by positivity, ?_⟩
  have hQ_rpow : ∀ᶠ M : ℕ in atTop, (Q M : ℝ) ≤ (M : ℝ) ^ α' := by
    filter_upwards [eventually_ge_atTop (⌈C₀⌉₊ + 1), hQ] with M hM hQM
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 1 ≤ M)
    have hC_le_M : C₀ ≤ M := (Nat.le_ceil C₀).trans (by exact_mod_cast (by omega : ⌈C₀⌉₊ ≤ M))
    calc (Q M : ℝ) ≤ C₀ * (M : ℝ) ^ α := hQM
      _ ≤ (M : ℝ) * (M : ℝ) ^ α := mul_le_mul_of_nonneg_right hC_le_M (by positivity)
      _ = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ α := by rw [Real.rpow_one]
      _ = (M : ℝ) ^ α' := by rw [← Real.rpow_add hMpos]; simp [α', add_comm]
  have hJ_large : ∀ᶠ M : ℕ in atTop, 8 ≤ J M := by
    filter_upwards [eventually_ge_atTop 2,
      hJ_lo.eventually_ge_atTop (Real.log 8 / Real.log 2 + 1)] with M hM2 hJM
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have h1 := (le_div_iff₀ hlogM).mp hJM
    have h2 : Real.log 8 ≤ (Real.log 8 / Real.log 2) * Real.log M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hM2))
        (Real.log_nonneg (by norm_num))
    have hJM_ge : Real.log 8 < Real.log (J M) := by nlinarith
    by_contra hlt
    rcases Nat.eq_zero_or_pos (J M) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero] at hJM_ge
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 8)]
    · have hleR : (J M : ℝ) ≤ 8 := by exact_mod_cast (by omega : J M ≤ 8)
      linarith [Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < J M) hleR]
  have hlog2_div : Tendsto (fun M : ℕ ↦ Real.log 2 / Real.log (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, hQ1, hQ_rpow, hJ_large, hJ_hi,
    hJ_lo.eventually_ge_atTop (8 * α'),
    hlog2_div.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with M hM2 hQ1' hQM' hJ8 hJM_hi hJ_big hlog2_small
  have hJ_hi' : (J M : ℝ) ≤ 2 * (M : ℝ) ^ (α' * M) := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have h1 := Real.rpow_le_rpow_of_exponent_le hM1 (by dsimp [α']; nlinarith : α * M ≤ α' * M)
    linarith
  have hK2_floor :=
    floor_sub_one_le_separationK2 hM2 hα' hQ1' hQM' (by omega : 4 ≤ J M) hJ_hi'
  have hJ_pos : (0 : ℝ) < J M := by exact_mod_cast (by omega : 0 < J M)
  have hlogJ2 : Real.log ((J M : ℝ) / 2) = Real.log (J M) - Real.log 2 :=
    Real.log_div hJ_pos.ne' (by norm_num)
  have hv_ge : (1 / (2 * α')) * (Real.log (J M) / Real.log M) ≤
      (1 / α') * (Real.log ((J M : ℝ) / 2) / Real.log M) := by
    rw [hlogJ2, sub_div]
    have hsub : (1 / 2 : ℝ) * (Real.log (J M) / Real.log M) ≤
        Real.log (J M) / Real.log M - Real.log 2 / Real.log M := by linarith
    calc (1 / (2 * α')) * (Real.log (J M) / Real.log M) =
          (1 / α') * ((1 / 2 : ℝ) * (Real.log (J M) / Real.log M)) := by
            rw [mul_comm (2 : ℝ) α', ← one_div_mul_one_div, mul_assoc]
      _ ≤ (1 / α') * (Real.log (J M) / Real.log M - Real.log 2 / Real.log M) := by gcongr
  have hval_ge4 : (4 : ℝ) ≤ (1 / α') * (Real.log ((J M : ℝ) / 2) / Real.log M) := by
    have h1 : (4 : ℝ) = (1 / (2 * α')) * (8 * α') := by field_simp [hα'.ne']; norm_num
    exact (h1 ▸ by gcongr : (4 : ℝ) ≤ (1 / (2 * α')) * (Real.log (J M) / Real.log M)).trans hv_ge
  have hfl_gt : (1 / α') * (Real.log ((J M : ℝ) / 2) / Real.log M) - 2 <
      ((⌊(1 / α') * (Real.log ((J M : ℝ) / 2) / Real.log M)⌋₊ - 1 : ℕ) : ℝ) := by
    have hcast : ((⌊(1 / α') * (Real.log ((J M : ℝ) / 2) / Real.log M)⌋₊ - 1 : ℕ) : ℝ) =
        (⌊(1 / α') * (Real.log ((J M : ℝ) / 2) / Real.log M)⌋₊ : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (Nat.le_floor (by linarith))
    rw [hcast]
    linarith [Nat.sub_one_lt_floor ((1 / α') * (Real.log ((J M : ℝ) / 2) / Real.log M))]
  have hK2_real : ((⌊(1 / α') * (Real.log ((J M : ℝ) / 2) / Real.log M)⌋₊ - 1 : ℕ) : ℝ) ≤
      (separationK2 (Q M) M (J M) : ℝ) := by exact_mod_cast hK2_floor
  have hquarter : (1 / (8 * α')) * (Real.log (J M) / Real.log M) ≤
      (1 / (4 * α')) * (Real.log (J M) / Real.log M) := by
    have : 0 ≤ Real.log (J M) / Real.log M := by linarith
    gcongr; norm_num
  calc (1 / (8 * α')) * (Real.log (J M) / Real.log M) ≤
        (1 / (4 * α')) * (Real.log (J M) / Real.log M) := hquarter
    _ = (1 / 2 : ℝ) * ((1 / (2 * α')) * (Real.log (J M) / Real.log M)) := by
        rw [← mul_assoc, one_div_mul_one_div, show (2 : ℝ) * (2 * α') = 4 * α' by ring]
    _ ≤ (1 / 2 : ℝ) * ((1 / α') * (Real.log ((J M : ℝ) / 2) / Real.log M)) := by gcongr
    _ ≤ ((⌊(1 / α') * (Real.log ((J M : ℝ) / 2) / Real.log M)⌋₊ - 1 : ℕ) : ℝ) := by linarith
    _ ≤ (separationK2 (Q M) M (J M) : ℝ) := hK2_real

end AsymptoticScaling

end Papers.arxiv_2409_01223
