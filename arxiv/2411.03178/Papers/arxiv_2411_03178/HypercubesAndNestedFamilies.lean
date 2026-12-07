module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Grace Wisdom, "Leaky
   forcing and resilience of Cartesian products of $K_n$", arXiv:2411.03178v1,
   https://arxiv.org/abs/2411.03178v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.Resilience
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Hypercube Subdegree Leaky Forcing, $Q_5$ Candidate Set, and Nested Families

Analysis of the hypercube subdegree leaky-forcing question (`Z_{(2)}(Q_3) = 6` and
`Z_{(3)}(Q_4) = 10` matching $2^{d - 1} + 2$ while refuting the compiled $2^{d - 2} + 2$ formula
at $d = 3$), refutation of the $Q_5$ candidate $18$-vertex set
(`not_isLeakyForcingSet_three_figSixHypercubeFiveSet` and
`not_isLeakyForcingSet_four_figSixHypercubeFiveSet`), and construction of an infinite family of
strictly nested minimum leaky forcing sets using `SimpleGraph.IsMinimumLeakyForcingSet`,
formalized under standard Lean axioms from Rebekah Herrman and Grace Wisdom, *Leaky forcing and
resilience of Cartesian products of $K_n$* (`arXiv:2411.03178v1`).

## Main declarations

- **Hypercube subdegree evaluations & questions**:
  `Papers.arxiv_2411_03178.HypercubeSubdegreeLeakyConjecture`,
  `Papers.arxiv_2411_03178.HypercubeSubdegreeLeakyRevisedQuestion`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_two_hypercubeGraph_three`,
  `Papers.arxiv_2411_03178.not_hypercubeSubdegreeLeakyConjecture`, and
  `Papers.arxiv_2411_03178.leakyForcingNumber_three_hypercubeGraph_four`.
- **$Q_5$ candidate diagram & nested minimum leaky forcing families**:
  `Papers.arxiv_2411_03178.figSixHypercubeFiveSet`,
  `Papers.arxiv_2411_03178.ncard_figSixHypercubeFiveSet`,
  `Papers.arxiv_2411_03178.not_isLeakyForcingSet_three_figSixHypercubeFiveSet`,
  `Papers.arxiv_2411_03178.not_isLeakyForcingSet_four_figSixHypercubeFiveSet`, and
  `Papers.arxiv_2411_03178.exists_infinite_family_strict_nested_minimum_leakyForcingSets`.

## Source correspondence

Corresponds to `LeakyForcing.tex`:
- Section 3 (Conclusion): Hypercube subdegree evaluations $Z_{(2)}(Q_3) = 6$,
  $Z_{(3)}(Q_4) = 10$, and the $2^{d - 2} + 2$ question.
- Section 3 (Conclusion): The $Q_5$ diagram and the infinite nested minimum
  leaky forcing family problem.

## Formalization Notes

1. In `LeakyForcing.tex` (Conclusion), the compiled text states
   that $Z_{(2)}(Q_3) = 6$ and $Z_{(3)}(Q_4) = 10$ are equal to $2^{d - 2} + 2$ and asks whether
   $Z_{(d - 1)}(Q_d) = 2^{d - 2} + 2$ for all $d \ge 3$, whereas $2^{d - 2} + 2$ yields `4` at
   `d = 3` and `6` at `d = 4` (while $2^{d - 1} + 2$ yields `6`, `10`, and `18` at `d = 3, 4, 5`).
   `leakyForcingNumber_two_hypercubeGraph_three` establishes $Z_{(2)}(Q_3) = 6$, disproving the
   literal $2^{d - 2} + 2$ statement (`not_hypercubeSubdegreeLeakyConjecture`), and
   `leakyForcingNumber_three_hypercubeGraph_four` verifies $Z_{(3)}(Q_4) = 10$.
2. In Figure 6, the authors explicitly mark the $18$-vertex blue subset of $Q_5$ as
   unverified ("appears to be $4$-leaky forcing, however a formal proof or exhaustive computer
   search is still needed"); `figSixHypercubeFiveSet` matches 1-to-1 the $18$ geometric $Q_5$
   blue vertices in Figure 6 (`SimpleGraph.hypercubeGraph 5`, with `W = (3, -2) ↦ 11101` and
   `AE = (8, -2) ↦ 11111` in `(y, x, z, b₃, b₄)` order), whereas in the literal TikZ source
   the vertical order of `(W, X)` and `(AE, AF)` is inverted relative to `(G, H)` and `(O, P)` so
   the $4$ vertical edges `G--W`, `H--X`, `O--AE`, `P--AF` cross relative to $Q_5$ (turning it into
   a non-$Q_5$ $5$-regular graph with $5$-cycles, where the $18$ blue vertices also fail
   $3$- and $4$-leaky forcing, as does the alphabetical `01101`/`01111` mapping on $Q_5$). On $Q_5$,
   `not_isLeakyForcingSet_three_figSixHypercubeFiveSet` and
   `not_isLeakyForcingSet_four_figSixHypercubeFiveSet` exhibit an explicit $6$-vertex
   $3$-leaky fort disjoint from `figSixHypercubeFiveSet`.
-/

public section

namespace Papers.arxiv_2411_03178

open PaperLib.SimpleGraph

section HypercubesAndNestedFamilies

/-- Hypercube subdegree leaky forcing question as printed in the source: whether
$Z_{(d - 1)}(Q_d) = 2^{d - 2} + 2$ for all `3 ≤ d`. -/
def HypercubeSubdegreeLeakyConjecture : Prop :=
  ∀ d : ℕ, 3 ≤ d → leakyForcingNumber (SimpleGraph.hypercubeGraph d) (d - 1) = 2 ^ (d - 2) + 2

lemma hypercubeSubdegreeLeakyConjecture_def :
    HypercubeSubdegreeLeakyConjecture =
      (∀ d : ℕ, 3 ≤ d →
        leakyForcingNumber (SimpleGraph.hypercubeGraph d) (d - 1) = 2 ^ (d - 2) + 2) := by rfl

@[simp, grind =]
lemma hypercubeSubdegreeLeakyConjecture_iff :
    HypercubeSubdegreeLeakyConjecture ↔
      ∀ d : ℕ, 3 ≤ d →
        leakyForcingNumber (SimpleGraph.hypercubeGraph d) (d - 1) = 2 ^ (d - 2) + 2 := by rfl

/-- Revised hypercube subdegree leaky forcing question matching the values `6` at `d = 3` and
`10` at `d = 4`: whether $Z_{(d - 1)}(Q_d) = 2^{d - 1} + 2$ for all `3 ≤ d`. -/
def HypercubeSubdegreeLeakyRevisedQuestion : Prop :=
  ∀ d : ℕ, 3 ≤ d → leakyForcingNumber (SimpleGraph.hypercubeGraph d) (d - 1) = 2 ^ (d - 1) + 2

lemma hypercubeSubdegreeLeakyRevisedQuestion_def :
    HypercubeSubdegreeLeakyRevisedQuestion =
      (∀ d : ℕ, 3 ≤ d →
        leakyForcingNumber (SimpleGraph.hypercubeGraph d) (d - 1) = 2 ^ (d - 1) + 2) := by rfl

@[simp, grind =]
lemma hypercubeSubdegreeLeakyRevisedQuestion_iff :
    HypercubeSubdegreeLeakyRevisedQuestion ↔
      ∀ d : ℕ, 3 ≤ d →
        leakyForcingNumber (SimpleGraph.hypercubeGraph d) (d - 1) = 2 ^ (d - 1) + 2 := by rfl

private def parity3 (x : Fin 3 → Bool) : Bool := xor (x 0) (xor (x 1) (x 2))

private def q3BoundaryCard (F : Finset (Fin 3 → Bool)) : ℕ :=
  (Finset.univ.filter fun v : Fin 3 → Bool ↦
    v ∉ F ∧ (Finset.univ.filter fun u : Fin 3 → Bool ↦ hammingDist v u = 1 ∧ u ∈ F).card = 1).card

private lemma q3BoundaryCard_eq (F : Finset (Fin 3 → Bool)) :
    q3BoundaryCard F = {v ∈ (F : Set (Fin 3 → Bool))ᶜ |
      ((SimpleGraph.hypercubeGraph 3).neighborSet v ∩
        (F : Set (Fin 3 → Bool))).ncard = 1}.ncard := by
  have hset : {v ∈ (F : Set (Fin 3 → Bool))ᶜ |
      ((SimpleGraph.hypercubeGraph 3).neighborSet v ∩
        (F : Set (Fin 3 → Bool))).ncard = 1} =
      ((Finset.univ.filter fun v : Fin 3 → Bool ↦
        v ∉ F ∧ (Finset.univ.filter fun u : Fin 3 → Bool ↦
          hammingDist v u = 1 ∧ u ∈ F).card = 1 : Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hnb : ((SimpleGraph.hypercubeGraph 3).neighborSet v ∩ (F : Set (Fin 3 → Bool))).ncard =
        (Finset.univ.filter fun u : Fin 3 → Bool ↦ hammingDist v u = 1 ∧ u ∈ F).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u
      rw [Set.mem_inter_iff, SimpleGraph.mem_neighborSet,
        SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]; simp
    rw [hnb]
  rw [hset, Set.ncard_coe_finset, q3BoundaryCard]

private lemma hammingDist_eq_two_of_ne_of_parity3_eq {x y : Fin 3 → Bool}
    (hne : x ≠ y) (hpar : parity3 x = parity3 y) : hammingDist x y = 2 :=
  (by decide : ∀ a b : Fin 3 → Bool, a ≠ b → parity3 a = parity3 b → hammingDist a b = 2) x y hne
    hpar

private lemma isLeakyFort_two_hypercubeGraph_three_pair {y₁ y₂ : Fin 3 → Bool}
    (hne : y₁ ≠ y₂) (hdist : hammingDist y₁ y₂ = 2) :
    IsLeakyFort (SimpleGraph.hypercubeGraph 3) 2 ({y₁, y₂} : Set (Fin 3 → Bool)) := by
  refine isLeakyFort_iff_ncard.mpr ⟨Set.insert_nonempty _ _, ?_⟩
  have hcoe : (({y₁, y₂} : Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) = {y₁, y₂} := by
    ext z; simp
  rw [← hcoe, ← q3BoundaryCard_eq]
  exact (by decide : ∀ a b : Fin 3 → Bool, a ≠ b → hammingDist a b = 2 →
    q3BoundaryCard {a, b} ≤ 2) y₁ y₂ hne hdist

/-- Exact Dillman–Kenter value $Z_{(2)}(Q_3) = 6 = 2^{3 - 1} + 2$. -/
theorem leakyForcingNumber_two_hypercubeGraph_three :
    leakyForcingNumber (SimpleGraph.hypercubeGraph 3) 2 = 6 := by
  let w₁ : Fin 3 → Bool := ![false, true, true]
  let w₂ : Fin 3 → Bool := fun _ ↦ true
  let B : Set (Fin 3 → Bool) := ({w₁, w₂} : Set (Fin 3 → Bool))ᶜ
  have hw₁₂ : w₁ ≠ w₂ := fun h ↦ by simpa [w₁, w₂] using congrFun h 0
  have hBcard : B.ncard = 6 := by
    have hsum := Set.ncard_add_ncard_compl ({w₁, w₂} : Set (Fin 3 → Bool))
    rw [Set.ncard_pair hw₁₂, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hsum; change 2 + B.ncard = 8 at hsum; omega
  have hB : IsLeakyForcingSet (SimpleGraph.hypercubeGraph 3) 2 B := by
    refine isLeakyForcingSet_iff_inter_isLeakyFort.mpr fun S hS ↦ ?_
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : S ⊆ {w₁, w₂} := fun x hxS ↦ by_contra fun hxc ↦
      Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxc, hxS⟩
    have hnot_fort : 3 ≤ q3BoundaryCard {w₁} ∧ 3 ≤ q3BoundaryCard {w₂} ∧
        3 ≤ q3BoundaryCard {w₁, w₂} := by decide
    obtain ⟨y, hyS⟩ := (isLeakyFort_iff_ncard.mp hS).1
    have check_fort : ∀ F : Finset (Fin 3 → Bool), (F : Set (Fin 3 → Bool)) = S →
        3 ≤ q3BoundaryCard F → False := fun F hFS h3 ↦ by
      have hle := (isLeakyFort_iff_ncard.mp hS).2
      rw [← hFS, ← q3BoundaryCard_eq] at hle; omega
    by_cases hw1 : w₁ ∈ S <;> by_cases hw2 : w₂ ∈ S
    · exact check_fort {w₁, w₂} (by
        ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (· ▸ hw1) (· ▸ hw2), fun hx ↦ by simpa using hsub hx⟩)
        hnot_fort.2.2
    · exact check_fort {w₁} (by
        ext x; simp only [Finset.coe_singleton, Set.mem_singleton_iff]
        exact ⟨(· ▸ hw1), fun hx ↦ (hsub hx).elim id (fun h ↦ (hw2 (h ▸ hx)).elim)⟩) hnot_fort.1
    · exact check_fort {w₂} (by
        ext x; simp only [Finset.coe_singleton, Set.mem_singleton_iff]
        exact ⟨(· ▸ hw2), fun hx ↦ (hsub hx).elim (fun h ↦ (hw1 (h ▸ hx)).elim) id⟩) hnot_fort.2.1
    · exact (hsub hyS).elim (fun h ↦ hw1 (h ▸ hyS)) (fun h ↦ hw2 (h ▸ hyS))
  refine le_antisymm ?_
    (le_leakyForcingNumber_iff.mpr fun B' hB' ↦ ?_)
  · simpa [hBcard] using
      leakyForcingNumber_le_of_isLeakyForcingSet hB
  · have hinj : Set.InjOn parity3 B'ᶜ := fun y₁ hy₁ y₂ hy₂ hpar ↦ by_contra fun hne ↦ by
      obtain ⟨x, hxB', hxU⟩ := isLeakyForcingSet_iff_inter_isLeakyFort.mp hB' {y₁, y₂}
        (isLeakyFort_two_hypercubeGraph_three_pair hne
          (hammingDist_eq_two_of_ne_of_parity3_eq hne hpar))
      rcases hxU with rfl | rfl <;> contradiction
    have hle2 : B'ᶜ.ncard ≤ 2 := by
      have hcard := Set.ncard_le_ncard_of_injOn parity3 (fun _ _ ↦ Set.mem_univ _) hinj
        (Set.toFinite Set.univ)
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] using hcard
    have hsum := Set.ncard_add_ncard_compl B'
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
    omega

/-- Refutation of the literal printed formula $Z_{(d - 1)}(Q_d) = 2^{d - 2} + 2$: at `d = 3`,
$Z_{(2)}(Q_3) = 6 \ne 4 = 2^{3 - 2} + 2$. -/
theorem not_hypercubeSubdegreeLeakyConjecture : ¬ HypercubeSubdegreeLeakyConjecture := by
  intro h
  have h3 := h 3 le_rfl
  rw [leakyForcingNumber_two_hypercubeGraph_three] at h3
  norm_num at h3

private def parity4 (x : Fin 4 → Bool) : Bool :=
  xor (x 0) (xor (x 1) (xor (x 2) (x 3)))

private def antipodal4 (x : Fin 4 → Bool) : Fin 4 → Bool := fun i ↦ !x i

private def q4BoundaryCard (F : Finset (Fin 4 → Bool)) : ℕ :=
  (Finset.univ.filter fun v : Fin 4 → Bool ↦
    v ∉ F ∧ (Finset.univ.filter fun u : Fin 4 → Bool ↦ hammingDist v u = 1 ∧ u ∈ F).card = 1).card

private lemma q4BoundaryCard_eq (F : Finset (Fin 4 → Bool)) :
    q4BoundaryCard F = {v ∈ (F : Set (Fin 4 → Bool))ᶜ |
      ((SimpleGraph.hypercubeGraph 4).neighborSet v ∩
        (F : Set (Fin 4 → Bool))).ncard = 1}.ncard := by
  have hset : {v ∈ (F : Set (Fin 4 → Bool))ᶜ |
      ((SimpleGraph.hypercubeGraph 4).neighborSet v ∩
        (F : Set (Fin 4 → Bool))).ncard = 1} =
      ((Finset.univ.filter fun v : Fin 4 → Bool ↦
        v ∉ F ∧ (Finset.univ.filter fun u : Fin 4 → Bool ↦
          hammingDist v u = 1 ∧ u ∈ F).card = 1 : Finset (Fin 4 → Bool)) : Set (Fin 4 → Bool)) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hnb : ((SimpleGraph.hypercubeGraph 4).neighborSet v ∩ (F : Set (Fin 4 → Bool))).ncard =
        (Finset.univ.filter fun u : Fin 4 → Bool ↦ hammingDist v u = 1 ∧ u ∈ F).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u
      rw [Set.mem_inter_iff, SimpleGraph.mem_neighborSet,
        SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]; simp
    rw [hnb]
  rw [hset, Set.ncard_coe_finset, q4BoundaryCard]

private lemma antipodal4_invol (x : Fin 4 → Bool) : antipodal4 (antipodal4 x) = x := by
  ext i; simp [antipodal4]

private lemma parity4_antipodal4 (x : Fin 4 → Bool) : parity4 (antipodal4 x) = parity4 x := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp [parity4, antipodal4, h0, h1, h2, h3]

private lemma hammingDist_two_of_same_parity_ne_antipodal {x y : Fin 4 → Bool}
    (hpar : parity4 x = parity4 y) (hne : x ≠ y) (hna : y ≠ antipodal4 x) :
    hammingDist x y = 2 := by
  have hle : hammingDist x y ≤ 4 := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hne
  have hlt4 : hammingDist x y < 4 := by
    by_contra hge4
    have h4 : hammingDist x y = 4 := by omega
    have hall : ∀ i : Fin 4, x i ≠ y i := by
      have hc : (Finset.univ.filter fun i : Fin 4 ↦ x i ≠ y i).card =
          (Finset.univ : Finset (Fin 4)).card := by
        simpa [hammingDist] using h4
      have huniv : Finset.univ.filter (fun i : Fin 4 ↦ x i ≠ y i) = Finset.univ :=
        Finset.eq_univ_of_card _ hc
      intro i
      have hi : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ x j ≠ y j) := by
        rw [huniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    exact hna (funext fun i ↦ by
      have hxy := hall i
      cases hx : x i <;> cases hy : y i <;> simp_all [antipodal4])
  have hc_sum : hammingDist x y =
      (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) +
        (if x 2 ≠ y 2 then 1 else 0) + (if x 3 ≠ y 3 then 1 else 0) := by
    rw [hammingDist, Finset.card_filter, Fin.sum_univ_four]
  have heven : hammingDist x y % 2 = 0 := by
    rw [hc_sum]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> cases hx3 : x 3 <;>
      cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> cases hy3 : y 3 <;>
      simp_all [parity4]
  omega

private def flipMask4 (m x : Fin 4 → Bool) : Fin 4 → Bool := fun i ↦ xor (m i) (x i)

private lemma flipMask4_invol (m x : Fin 4 → Bool) : flipMask4 m (flipMask4 m x) = x := by
  ext i; dsimp [flipMask4]; cases hm : m i <;> cases hx : x i <;> rfl

private lemma flipMask4_inj (m : Fin 4 → Bool) : Function.Injective (flipMask4 m) :=
  fun _ _ h ↦ by simpa [flipMask4_invol] using congrArg (flipMask4 m) h

private lemma hammingDist_flipMask4 (m x y : Fin 4 → Bool) :
    hammingDist (flipMask4 m x) (flipMask4 m y) = hammingDist x y := by
  rw [hammingDist, hammingDist]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipMask4]
  cases hm : m i <;> cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

private lemma flipMask4_self (m : Fin 4 → Bool) : flipMask4 m m = fun _ ↦ false := by
  ext i; dsimp [flipMask4]; cases hm : m i <;> rfl

private lemma flipMask4_antipodal4 (m x : Fin 4 → Bool) :
    flipMask4 m (antipodal4 x) = antipodal4 (flipMask4 m x) := by
  ext i; dsimp [flipMask4, antipodal4]; cases hm : m i <;> cases hx : x i <;> rfl

private lemma q4BoundaryCard_image_flipMask4 (m : Fin 4 → Bool) (F : Finset (Fin 4 → Bool)) :
    q4BoundaryCard (F.image (flipMask4 m)) = q4BoundaryCard F := by
  classical
  have hnb : ∀ v : Fin 4 → Bool,
      (Finset.univ.filter fun u : Fin 4 → Bool ↦
        hammingDist (flipMask4 m v) u = 1 ∧ u ∈ F.image (flipMask4 m)).card =
      (Finset.univ.filter fun u : Fin 4 → Bool ↦ hammingDist v u = 1 ∧ u ∈ F).card := by
    intro v
    refine Finset.card_bij (fun u _ ↦ flipMask4 m u) ?_ (fun _ _ _ _ h ↦ flipMask4_inj m h) ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hhd := hammingDist_flipMask4 m v (flipMask4 m u)
        rw [flipMask4_invol] at hhd
        exact hhd.symm.trans hu.2.1
      · rcases Finset.mem_image.mp hu.2.2 with ⟨u₀, hu₀F, hu₀⟩
        have h1 := congrArg (flipMask4 m) hu₀
        rw [flipMask4_invol] at h1
        exact h1 ▸ hu₀F
    · intro u₀ hu₀
      rw [Finset.mem_filter] at hu₀
      refine ⟨flipMask4 m u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        Finset.mem_image_of_mem _ hu₀.2.2⟩, flipMask4_invol m u₀⟩
      simpa [hammingDist_flipMask4] using hu₀.2.1
  unfold q4BoundaryCard
  refine Finset.card_bij (fun v _ ↦ flipMask4 m v) ?_ (fun _ _ _ _ h ↦ flipMask4_inj m h) ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, fun hmem ↦ hv.2.1 ?_, ?_⟩
    · simpa [flipMask4_invol] using Finset.mem_image_of_mem (flipMask4 m) hmem
    · have hnb' := hnb (flipMask4 m v)
      rw [flipMask4_invol] at hnb'
      exact hnb'.symm.trans hv.2.2
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨flipMask4 m v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem ↦ hv.2.1 ?_, ?_⟩,
      flipMask4_invol m v⟩
    · rcases Finset.mem_image.mp hmem with ⟨u, huF, hu⟩
      exact (flipMask4_inj m hu) ▸ huF
    · exact (hnb v).trans hv.2.2

private def q4Verts : List (Fin 4 → Bool) :=
  [ ![false, false, false, false], ![false, false, false, true],
    ![false, false, true, false],  ![false, false, true, true],
    ![false, true, false, false],  ![false, true, false, true],
    ![false, true, true, false],   ![false, true, true, true],
    ![true, false, false, false],  ![true, false, false, true],
    ![true, false, true, false],   ![true, false, true, true],
    ![true, true, false, false],   ![true, true, false, true],
    ![true, true, true, false],    ![true, true, true, true] ]

private def q4BoolEq (x y : Fin 4 → Bool) : Bool :=
  (x 0 == y 0) && (x 1 == y 1) && (x 2 == y 2) && (x 3 == y 3)

private lemma q4BoolEq_eq (x y : Fin 4 → Bool) : q4BoolEq x y = true ↔ x = y := by
  simp only [q4BoolEq, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
    fun h ↦ by subst h; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩

private def q4AdjBool (x y : Fin 4 → Bool) : Bool :=
  ((if x 0 != y 0 then 1 else 0) + (if x 1 != y 1 then 1 else 0) +
    (if x 2 != y 2 then 1 else 0) + (if x 3 != y 3 then 1 else 0) : Nat) == 1

private lemma q4AdjBool_eq (x y : Fin 4 → Bool) :
    q4AdjBool x y = true ↔ hammingDist x y = 1 := by
  have hsum : hammingDist x y =
      (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) +
        (if x 2 ≠ y 2 then 1 else 0) + (if x 3 ≠ y 3 then 1 else 0) := by
    rw [hammingDist, Finset.card_filter, Fin.sum_univ_four]
  rw [hsum]; simp only [q4AdjBool, beq_iff_eq, bne_iff_ne]

private def q4ListBoundaryCount (S : List (Fin 4 → Bool)) : ℕ :=
  (q4Verts.filter fun v ↦
    !(S.any (q4BoolEq v)) &&
      (q4Verts.filter fun u ↦ S.any (q4BoolEq u) && q4AdjBool v u).length == 1).length

private lemma mem_q4Verts (x : Fin 4 → Bool) : x ∈ q4Verts := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp [q4Verts, funext_iff, Fin.forall_fin_succ, h0, h1, h2, h3]

private lemma q4Verts_nodup : q4Verts.Nodup := by decide

private lemma q4Verts_filter_length (p : (Fin 4 → Bool) → Bool) :
    (q4Verts.filter p).length = (Finset.univ.filter fun x : Fin 4 → Bool ↦ p x = true).card := by
  rw [← List.toFinset_card_of_nodup (q4Verts_nodup.filter p)]
  congr 1; ext x
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_q4Verts x, h⟩⟩

private lemma q4BoundaryCard_eq_q4ListBoundaryCount (F : Finset (Fin 4 → Bool))
    (S : List (Fin 4 → Bool)) (hFS : ∀ x, x ∈ F ↔ x ∈ S) :
    q4BoundaryCard F = q4ListBoundaryCount S := by
  classical
  have hmem : ∀ v, S.any (q4BoolEq v) = decide (v ∈ F) := fun v ↦ by
    cases h : S.any (q4BoolEq v)
    · symm; rw [decide_eq_false_iff_not, hFS]
      intro hv; have ht : S.any (q4BoolEq v) = true :=
        List.any_eq_true.mpr ⟨v, hv, (q4BoolEq_eq v v).mpr rfl⟩
      rw [h] at ht; contradiction
    · symm; rw [decide_eq_true_eq, hFS]
      obtain ⟨w, hwS, hw⟩ := List.any_eq_true.mp h
      rw [(q4BoolEq_eq v w).mp hw]; exact hwS
  unfold q4BoundaryCard q4ListBoundaryCount
  rw [q4Verts_filter_length]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, hmem, decide_eq_false_iff_not]
  refine and_congr Iff.rfl (Iff.of_eq (congrArg (· = 1) ?_))
  rw [q4Verts_filter_length]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
    q4AdjBool_eq, and_comm]

private def q4Wt2List : List (Fin 4 → Bool) :=
  [ ![true, true, false, false], ![true, false, true, false], ![true, false, false, true],
    ![false, true, true, false], ![false, true, false, true], ![false, false, true, true] ]

private lemma mem_q4Wt2List_of_hammingDist {x : Fin 4 → Bool}
    (hx : hammingDist (fun _ ↦ false) x = 2) : x ∈ q4Wt2List := by
  have hsum : hammingDist (fun _ ↦ false) x =
      (if false ≠ x 0 then 1 else 0) + (if false ≠ x 1 then 1 else 0) +
        (if false ≠ x 2 then 1 else 0) + (if false ≠ x 3 then 1 else 0) := by
    rw [hammingDist, Finset.card_filter, Fin.sum_univ_four]
  rw [hsum] at hx
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp_all [q4Wt2List, funext_iff, Fin.forall_fin_succ]

private lemma hammingDist_two_bool_eq {x y : Fin 4 → Bool} :
    (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) +
      (if x 2 ≠ y 2 then 1 else 0) + (if x 3 ≠ y 3 then 1 else 0) = hammingDist x y := by
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_four]

private def q4Dist2Bool (x y : Fin 4 → Bool) : Bool :=
  ((if x 0 != y 0 then 1 else 0) + (if x 1 != y 1 then 1 else 0) +
    (if x 2 != y 2 then 1 else 0) + (if x 3 != y 3 then 1 else 0) : Nat) == 2

private lemma q4Dist2Bool_eq (x y : Fin 4 → Bool) :
    q4Dist2Bool x y = true ↔ hammingDist x y = 2 := by
  rw [← hammingDist_two_bool_eq]; simp [q4Dist2Bool]

private lemma q4BoundaryCard_triple_le_three {a b c : Fin 4 → Bool}
    (hab : hammingDist a b = 2) (hac : hammingDist a c = 2) (hbc : hammingDist b c = 2) :
    q4BoundaryCard {a, b, c} ≤ 3 := by
  have hdec : q4Wt2List.all (fun x ↦ q4Wt2List.all fun y ↦
      !q4Dist2Bool x y || decide (q4ListBoundaryCount [fun _ ↦ false, x, y] ≤ 3)) = true := by
    decide
  have himg : ({a, b, c} : Finset (Fin 4 → Bool)).image (flipMask4 a) =
      {fun _ ↦ false, flipMask4 a b, flipMask4 a c} := by
    simp [Finset.image_insert, Finset.image_singleton, flipMask4_self]
  rw [← q4BoundaryCard_image_flipMask4 a {a, b, c}, himg]
  have h0b : hammingDist (fun _ ↦ false) (flipMask4 a b) = 2 := by
    rw [← flipMask4_self a, hammingDist_flipMask4]; exact hab
  have h0c : hammingDist (fun _ ↦ false) (flipMask4 a c) = 2 := by
    rw [← flipMask4_self a, hammingDist_flipMask4]; exact hac
  have hbc' : hammingDist (flipMask4 a b) (flipMask4 a c) = 2 := by
    rw [hammingDist_flipMask4]; exact hbc
  have hlist := List.all_eq_true.mp (List.all_eq_true.mp hdec (flipMask4 a b)
    (mem_q4Wt2List_of_hammingDist h0b)) (flipMask4 a c) (mem_q4Wt2List_of_hammingDist h0c)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq] at hlist
  have hle3 : q4ListBoundaryCount [fun _ ↦ false, flipMask4 a b, flipMask4 a c] ≤ 3 :=
    hlist.resolve_left fun h ↦ h ((q4Dist2Bool_eq _ _).mpr hbc')
  rw [q4BoundaryCard_eq_q4ListBoundaryCount _ [fun _ ↦ false, flipMask4 a b, flipMask4 a c]
    (fun z ↦ by simp)]
  exact hle3

private lemma q4BoundaryCard_two_antipodal_le_three {v w : Fin 4 → Bool}
    (hvw : hammingDist v w = 2) :
    q4BoundaryCard {v, antipodal4 v, w, antipodal4 w} ≤ 3 := by
  have hdec : q4Wt2List.all (fun u ↦
      decide (q4ListBoundaryCount
        [fun _ ↦ false, antipodal4 (fun _ ↦ false), u, antipodal4 u] ≤ 3)) = true := by
    decide
  have himg : ({v, antipodal4 v, w, antipodal4 w} : Finset (Fin 4 → Bool)).image (flipMask4 v) =
      {fun _ ↦ false, antipodal4 (fun _ ↦ false), flipMask4 v w,
        antipodal4 (flipMask4 v w)} := by
    simp [Finset.image_insert, Finset.image_singleton, flipMask4_self, flipMask4_antipodal4]
  rw [← q4BoundaryCard_image_flipMask4 v {v, antipodal4 v, w, antipodal4 w}, himg]
  have h0w : hammingDist (fun _ ↦ false) (flipMask4 v w) = 2 := by
    rw [← flipMask4_self v, hammingDist_flipMask4]; exact hvw
  have hle3 : q4ListBoundaryCount
      [fun _ ↦ false, antipodal4 (fun _ ↦ false), flipMask4 v w, antipodal4 (flipMask4 v w)] ≤
        3 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hdec _ (mem_q4Wt2List_of_hammingDist h0w))
  rw [q4BoundaryCard_eq_q4ListBoundaryCount _
    [fun _ ↦ false, antipodal4 (fun _ ↦ false), flipMask4 v w, antipodal4 (flipMask4 v w)]
    (fun z ↦ by simp)]
  exact hle3

private def allSublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: as => let r := allSublists as; r ++ r.map (a :: ·)

private lemma filter_mem_allSublists {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.filter p ∈ allSublists l
  | [] => by simp [allSublists]
  | a :: as => by
    dsimp [allSublists, List.filter]; cases p a
    · exact List.mem_append_left _ (filter_mem_allSublists p as)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, filter_mem_allSublists p as, rfl⟩)

private lemma isLeakyForcingSet_three_q4_of_list_powerset (U : List (Fin 4 → Bool))
    (hpow : (allSublists U).all
      (fun S ↦ S.isEmpty || decide (4 ≤ q4ListBoundaryCount S)) = true) :
    IsLeakyForcingSet (SimpleGraph.hypercubeGraph 4) 3 ({p : Fin 4 → Bool | p ∉ U}) := by
  classical
  refine isLeakyForcingSet_iff_inter_isLeakyFort.mpr fun S ⟨hSne, _, hScard⟩ ↦ ?_
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hSU : ∀ x ∈ S, x ∈ U := fun x hxS ↦ by
    by_contra hxU; exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxU, hxS⟩
  let Slist : List (Fin 4 → Bool) := U.filter (fun x ↦ decide (x ∈ S))
  have hSlist_mem : ∀ x, x ∈ Slist ↔ x ∈ S := fun x ↦ by
    simp only [Slist, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSU x h, h⟩⟩
  have hSne_list : Slist.isEmpty = false := by
    obtain ⟨x, hx⟩ := hSne
    exact List.isEmpty_eq_false_iff_exists_mem.mpr ⟨x, (hSlist_mem x).mpr hx⟩
  have hcnt := List.all_eq_true.mp hpow Slist (filter_mem_allSublists _ U)
  simp only [Bool.or_eq_true, hSne_list, Bool.false_eq_true, false_or, decide_eq_true_eq] at hcnt
  let F : Finset (Fin 4 → Bool) := S.toFinset
  have hFS : (F : Set (Fin 4 → Bool)) = S := Set.coe_toFinset S
  have hq4_eq : q4BoundaryCard F = q4ListBoundaryCount Slist :=
    q4BoundaryCard_eq_q4ListBoundaryCount F Slist fun x ↦ by
      simp only [F, Set.mem_toFinset, hSlist_mem]
  have hle4 : 4 ≤ (leakyFortBoundary (SimpleGraph.hypercubeGraph 4) S).ncard := by
    rw [leakyFortBoundary_eq_ncard, ← hFS, ← q4BoundaryCard_eq, hq4_eq]; exact hcnt
  omega

/-- Exact Dillman–Kenter value $Z_{(3)}(Q_4) = 10 = 2^{4 - 1} + 2$. -/
theorem leakyForcingNumber_three_hypercubeGraph_four :
    leakyForcingNumber (SimpleGraph.hypercubeGraph 4) 3 = 10 := by
  classical
  let U10 : List (Fin 4 → Bool) :=
    [ ![false, false, false, true], ![false, false, true, true], ![false, true, true, false],
      ![false, true, true, true], ![true, false, false, true], ![true, true, true, false] ]
  let B : Set (Fin 4 → Bool) := {p | p ∉ U10}
  have hB : IsLeakyForcingSet (SimpleGraph.hypercubeGraph 4) 3 B :=
    isLeakyForcingSet_three_q4_of_list_powerset U10 (by decide)
  have hBcard : B.ncard = 10 := by
    have hcomp : Bᶜ = (U10.toFinset : Set (Fin 4 → Bool)) := by ext p; simp [B]
    have hsum := Set.ncard_add_ncard_compl B
    rw [hcomp, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at hsum
    have hU6 : U10.toFinset.card = 6 := by decide
    omega
  refine le_antisymm
    ((leakyForcingNumber_le_of_isLeakyForcingSet hB).trans_eq hBcard)
    (le_leakyForcingNumber_iff.mpr fun B' hB' ↦ ?_)
  by_contra hlt
  have hU7 : 7 ≤ B'ᶜ.ncard := by
    have hsum := Set.ncard_add_ncard_compl B'
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
    omega
  let Uf : Finset (Fin 4 → Bool) := B'ᶜ.toFinset
  have hUcard : 7 ≤ Uf.card := by rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  let evenPart : Finset (Fin 4 → Bool) := Uf.filter fun x ↦ parity4 x = false
  let oddPart : Finset (Fin 4 → Bool) := Uf.filter fun x ↦ parity4 x = true
  have hsplit := Finset.card_filter_add_card_filter_not (s := Uf) (p := fun x ↦ parity4 x = false)
  have hodd_eq : oddPart = Uf.filter fun x ↦ ¬ parity4 x = false := by
    ext x; simp [oddPart]
  rw [← hodd_eq] at hsplit
  have h4 : 4 ≤ evenPart.card ∨ 4 ≤ oddPart.card := by
    change evenPart.card + oddPart.card = Uf.card at hsplit; omega
  have hfort_of_four : ∀ (P : Finset (Fin 4 → Bool)), P ⊆ Uf → 4 ≤ P.card →
      (∀ x ∈ P, ∀ y ∈ P, parity4 x = parity4 y) → False := by
    intro P hPU hP4 hpar
    have hnot_fort : ∀ F : Finset (Fin 4 → Bool), F ⊆ P → F.Nonempty →
        3 < q4BoundaryCard F := fun F hFP hFne ↦ by
      have hFU : (F : Set (Fin 4 → Bool)) ⊆ B'ᶜ := fun x hx ↦ by
        have hxP : x ∈ Uf := hPU (hFP hx)
        simpa [Uf] using hxP
      by_contra hle3
      have hfort : IsLeakyFort (SimpleGraph.hypercubeGraph 4) 3 (F : Set (Fin 4 → Bool)) := by
        rw [isLeakyFort_iff_ncard]
        refine ⟨hFne, ?_⟩
        rw [← q4BoundaryCard_eq F]; omega
      obtain ⟨x, hxB', hxF⟩ :=
        isLeakyForcingSet_iff_inter_isLeakyFort.mp hB' (F : Set (Fin 4 → Bool)) hfort
      exact hFU hxF hxB'
    by_cases hex3 : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ≠ antipodal4 a ∧ c ≠ antipodal4 a ∧ c ≠ antipodal4 b
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hba', hca', hcb'⟩ := hex3
      have hle3 := q4BoundaryCard_triple_le_three
        (hammingDist_two_of_same_parity_ne_antipodal (hpar a ha b hb) hab hba')
        (hammingDist_two_of_same_parity_ne_antipodal (hpar a ha c hc) hac hca')
        (hammingDist_two_of_same_parity_ne_antipodal (hpar b hb c hc) hbc hcb')
      have hsub : ({a, b, c} : Finset (Fin 4 → Bool)) ⊆ P :=
        Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr
          ⟨hb, Finset.singleton_subset_iff.mpr hc⟩⟩
      have h3 := hnot_fort {a, b, c} hsub ⟨a, Finset.mem_insert_self _ _⟩
      omega
    · have hex_pair : ∀ x ∈ P, antipodal4 x ∈ P →
          (P \ {x, antipodal4 x}).Nonempty := fun x _ _ ↦ by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hc := (Finset.card_le_card hemp).trans (Finset.card_le_two)
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      have hv_anti : antipodal4 v ∈ P := by
        by_contra hnv
        have hP3 : 3 ≤ (P.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
        obtain ⟨b, hbP, c, hcP, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.erase v).card)
        have hbv : b ≠ v := (Finset.mem_erase.mp hbP).1
        have hcv : c ≠ v := (Finset.mem_erase.mp hcP).1
        have hb : b ∈ P := (Finset.mem_erase.mp hbP).2
        have hc : c ∈ P := (Finset.mem_erase.mp hcP).2
        have hba' : b ≠ antipodal4 v := fun h ↦ hnv (h ▸ hb)
        have hca' : c ≠ antipodal4 v := fun h ↦ hnv (h ▸ hc)
        by_cases hcb' : c = antipodal4 b
        · have hsub : P ⊆ {v, b, antipodal4 b} := fun z hz ↦ by
            by_contra hnz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnz
            exact hex3 ⟨v, hv, b, hb, z, hz, hbv.symm, Ne.symm hnz.1, Ne.symm hnz.2.1, hba',
              fun h ↦ hnv (h ▸ hz), hnz.2.2⟩
          have hc3 := (Finset.card_le_card hsub).trans (Finset.card_le_three)
          omega
        · exact hex3 ⟨v, hv, b, hb, c, hc, hbv.symm, hcv.symm, hbc, hba', hca', hcb'⟩
      obtain ⟨w, hw_sdiff⟩ := hex_pair v hv hv_anti
      obtain ⟨hwP, hwn⟩ := Finset.mem_sdiff.mp hw_sdiff
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
      have hvw_dist : hammingDist v w = 2 :=
        hammingDist_two_of_same_parity_ne_antipodal (hpar v hv w hwP) (Ne.symm hwn.1) hwn.2
      have hw_anti : antipodal4 w ∈ P := by
        by_contra hnw
        have hP4' := hP4
        obtain ⟨z, hzP, hzne1, hzne2, hzne3⟩ : ∃ z ∈ P, z ≠ v ∧ z ≠ antipodal4 v ∧ z ≠ w := by
          have hs : (P \ {v, antipodal4 v, w}).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            have hc := (Finset.card_le_card hemp).trans (Finset.card_le_three)
            omega
          obtain ⟨z, hz⟩ := hs
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          exact ⟨z, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩
        have hza' : z ≠ antipodal4 w := fun h ↦ hnw (h ▸ hzP)
        exact hex3 ⟨v, hv, w, hwP, z, hzP, Ne.symm hwn.1, hzne1.symm, hzne3.symm, hwn.2,
          hzne2, hza'⟩
      have hle3 := q4BoundaryCard_two_antipodal_le_three hvw_dist
      have hsub : ({v, antipodal4 v, w, antipodal4 w} : Finset (Fin 4 → Bool)) ⊆ P :=
        Finset.insert_subset_iff.mpr ⟨hv, Finset.insert_subset_iff.mpr
          ⟨hv_anti, Finset.insert_subset_iff.mpr ⟨hwP, Finset.singleton_subset_iff.mpr hw_anti⟩⟩⟩
      have h4' := hnot_fort {v, antipodal4 v, w, antipodal4 w} hsub ⟨v, Finset.mem_insert_self _ _⟩
      omega
  rcases h4 with hev | hodd
  · exact hfort_of_four evenPart (Finset.filter_subset _ _) hev
      (fun x hx y hy ↦ (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  · exact hfort_of_four oddPart (Finset.filter_subset _ _) hodd
      (fun x hx y hy ↦ (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

/-- An $18$-vertex candidate subset of $Q_5$ (`Fin 5 → Bool`) given in geometric 3D-cube
coordinates `(b₀, b₁, b₂) = (y, x, z)` (vertical, horizontal, depth) across the `2 × 2` grid
`(b₃, b₄)`, matching the geometric blue node positions of Figure 6 (`W = (3, -2) ↦ 11101`,
`AE = (8, -2) ↦ 11111`). -/
def figSixHypercubeFiveSet : Set (Fin 5 → Bool) :=
  { ![false, false, false, false, false], ![true,  false, false, false, false],
    ![false, true,  false, false, false], ![true,  true,  false, false, false],
    ![true,  false, true,  false, false], ![false, false, true,  false, false],
    ![false, false, false, true,  false], ![true,  false, false, true,  false],
    ![true,  true,  false, true,  false], ![false, false, true,  true,  false],
    ![false, true,  true,  true,  false], ![false, true,  false, false, true],
    ![true,  true,  false, false, true],  ![false, false, true,  false, true],
    ![true,  true,  true,  false, true],  ![true,  false, false, true,  true],
    ![true,  true,  false, true,  true],  ![true,  true,  true,  true,  true] }

lemma figSixHypercubeFiveSet_def :
    figSixHypercubeFiveSet =
      { ![false, false, false, false, false], ![true,  false, false, false, false],
        ![false, true,  false, false, false], ![true,  true,  false, false, false],
        ![true,  false, true,  false, false], ![false, false, true,  false, false],
        ![false, false, false, true,  false], ![true,  false, false, true,  false],
        ![true,  true,  false, true,  false], ![false, false, true,  true,  false],
        ![false, true,  true,  true,  false], ![false, true,  false, false, true],
        ![true,  true,  false, false, true],  ![false, false, true,  false, true],
        ![true,  true,  true,  false, true],  ![true,  false, false, true,  true],
        ![true,  true,  false, true,  true],  ![true,  true,  true,  true,  true] } := by rfl

private def figSixHypercubeFiveFinset : Finset (Fin 5 → Bool) :=
  { ![false, false, false, false, false], ![true,  false, false, false, false],
    ![false, true,  false, false, false], ![true,  true,  false, false, false],
    ![true,  false, true,  false, false], ![false, false, true,  false, false],
    ![false, false, false, true,  false], ![true,  false, false, true,  false],
    ![true,  true,  false, true,  false], ![false, false, true,  true,  false],
    ![false, true,  true,  true,  false], ![false, true,  false, false, true],
    ![true,  true,  false, false, true],  ![false, false, true,  false, true],
    ![true,  true,  true,  false, true],  ![true,  false, false, true,  true],
    ![true,  true,  false, true,  true],  ![true,  true,  true,  true,  true] }

private lemma coe_figSixHypercubeFiveFinset :
    (figSixHypercubeFiveFinset : Set (Fin 5 → Bool)) = figSixHypercubeFiveSet := by
  ext x; simp [figSixHypercubeFiveFinset, figSixHypercubeFiveSet]

/-- The cardinality of `figSixHypercubeFiveSet` is `18`. -/
theorem ncard_figSixHypercubeFiveSet : figSixHypercubeFiveSet.ncard = 18 := by
  rw [← coe_figSixHypercubeFiveFinset, Set.ncard_coe_finset]; decide

private def figSixFortSixFinset : Finset (Fin 5 → Bool) :=
  { ![false, false, false, false, true], ![false, false, true,  true,  true],
    ![false, true,  true,  false, true], ![true,  false, true,  false, true],
    ![true,  false, true,  true,  false], ![true,  true,  true,  false, false] }

private def figSixLeakThreeFinset : Finset (Fin 5 → Bool) :=
  { ![false, false, false, false, false], ![true,  false, false, true,  false],
    ![true,  true,  false, false, false] }

private lemma isLeakyFort_three_figSixFortSix :
    IsLeakyFort (SimpleGraph.hypercubeGraph 5) 3 (figSixFortSixFinset : Set (Fin 5 → Bool)) := by
  refine isLeakyFort_iff_exists_leaks_ncard.mpr
    ⟨⟨![false, false, false, false, true], by decide⟩, (figSixLeakThreeFinset : Set (Fin 5 → Bool)),
      fun x hxL hxS ↦ absurd (hxL : x ∈ figSixLeakThreeFinset) (by revert x; decide),
      by rw [Set.ncard_coe_finset]; decide, fun x hx ↦ ?_⟩
  have hdec : ∀ y : Fin 5 → Bool, y ∉ figSixFortSixFinset → y ∉ figSixLeakThreeFinset →
      ((SimpleGraph.hypercubeGraph 5).neighborFinset y ∩ figSixFortSixFinset).card = 0 ∨
        2 ≤ ((SimpleGraph.hypercubeGraph 5).neighborFinset y ∩ figSixFortSixFinset).card := by
    decide
  have hcoe : ((SimpleGraph.hypercubeGraph 5).neighborSet x ∩
      (figSixFortSixFinset : Set (Fin 5 → Bool))) =
      (((SimpleGraph.hypercubeGraph 5).neighborFinset x ∩ figSixFortSixFinset :
        Finset (Fin 5 → Bool)) : Set (Fin 5 → Bool)) := by ext z; simp
  rw [hcoe]
  rcases hdec x hx.1 hx.2 with h0 | h2
  · left; exact_mod_cast Finset.card_eq_zero.mp h0
  · right; rwa [Set.ncard_coe_finset]

/-- Refutation of `figSixHypercubeFiveSet` on $Q_5$ (the $Q_5$ candidate diagram): it is not a
$3$-leaky forcing set of $Q_5$, because the $6$-vertex $3$-leaky fort `figSixFortSixFinset`
(with boundary `{00000, 10010, 11000}`) is disjoint from `figSixHypercubeFiveSet`. -/
theorem not_isLeakyForcingSet_three_figSixHypercubeFiveSet :
    ¬ IsLeakyForcingSet (SimpleGraph.hypercubeGraph 5) 3 figSixHypercubeFiveSet := by
  intro hB
  rw [← coe_figSixHypercubeFiveFinset, isLeakyForcingSet_iff_inter_isLeakyFort] at hB
  obtain ⟨x, hxB, hxS⟩ := hB _ isLeakyFort_three_figSixFortSix
  have hdisj : Disjoint figSixHypercubeFiveFinset figSixFortSixFinset := by decide
  exact Finset.disjoint_left.mp hdisj hxB hxS

/-- Refutation of `figSixHypercubeFiveSet` on $Q_5$: it is not a $4$-leaky forcing set of $Q_5$. -/
theorem not_isLeakyForcingSet_four_figSixHypercubeFiveSet :
    ¬ IsLeakyForcingSet (SimpleGraph.hypercubeGraph 5) 4 figSixHypercubeFiveSet := fun h ↦
  not_isLeakyForcingSet_three_figSixHypercubeFiveSet (h.anti_leaks (by omega))

/-- Existence of strictly nested minimum leaky forcing sets: for every starting level `k : ℕ`,
there exists an infinite family of pairwise non-isomorphic connected finite graphs `F n` (with
canonical induced graph embeddings $e_n : F_n \hookrightarrow_g F_{n + 1}$) and minimum
`m`-leaky forcing sets `B m` of `F (k + m)` forming a strictly increasing nested chain
$e_{k + m}'' B_m \subsetneq B_{m + 1}$ for all `m : ℕ`. -/
theorem exists_infinite_family_strict_nested_minimum_leakyForcingSets (k : ℕ) :
    ∃ (F : ∀ n : ℕ, SimpleGraph (Fin (n + 2)))
      (e : ∀ n : ℕ, F n ↪g F (n + 1))
      (B : ∀ m : ℕ, Set (Fin (k + m + 2))),
      (∀ n : ℕ, (F n).Connected) ∧
      (∀ m n : ℕ, m ≠ n → IsEmpty (F m ≃g F n)) ∧
      (∀ m : ℕ, IsMinimumLeakyForcingSet (F (k + m)) m (B m)) ∧
      (∀ m : ℕ, e (k + m) '' B m ⊂ B (m + 1)) := by
  let F : ∀ n : ℕ, SimpleGraph (Fin (n + 2)) := fun _ ↦ ⊤
  let e : ∀ n : ℕ, F n ↪g F (n + 1) := fun n ↦
    { toEmbedding := Fin.castSuccEmb, map_rel_iff' := by intro a b; simp [F] }
  let B : ∀ m : ℕ, Set (Fin (k + m + 2)) :=
    fun m ↦ ({Fin.last (k + m + 1)}ᶜ : Set (Fin (k + m + 2)))
  refine ⟨F, e, B, fun n ↦ ⟨fun u v ↦ (eq_or_ne u v).elim (fun h ↦ h ▸ ⟨SimpleGraph.Walk.nil⟩)
      (fun huv ↦ ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩)⟩,
    fun m n hmn ↦ ⟨fun iso ↦ by
      have hc := Fintype.card_congr iso.toEquiv; simp only [Fintype.card_fin] at hc; omega⟩,
    fun m ↦ ?_, fun m ↦ ?_⟩
  · have hadd : m + 2 ≤ Fintype.card (Fin (k + m + 2)) := by simp
    have hset : IsLeakyForcingSet (F (k + m)) m (B m) :=
      isLeakyForcingSet_top_compl_singleton hadd (Fin.last (k + m + 1))
    have hnum : leakyForcingNumber (F (k + m)) m = k + m + 1 := by
      rw [leakyForcingNumber_top_of_add_two_le hadd, Fintype.card_fin]; omega
    have hsum := Set.ncard_add_ncard_compl ({Fin.last (k + m + 1)} : Set (Fin (k + m + 2)))
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    change 1 + (B m).ncard = k + m + 2 at hsum
    rw [isMinimumLeakyForcingSet_iff_ncard_eq]
    exact ⟨hset, by omega⟩
  · refine ⟨fun x hx ↦ ?_, fun hsup ↦ ?_⟩
    · obtain ⟨y, _, rfl⟩ := hx
      simp only [B, Set.mem_compl_iff, Set.mem_singleton_iff, e]
      intro hlast
      have hval := congrArg Fin.val hlast
      simp only [RelEmbedding.coe_mk, Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at hval
      have hylt := y.isLt; omega
    · let z : Fin (k + (m + 1) + 2) := ⟨k + m + 1, by omega⟩
      have hzB : z ∈ B (m + 1) := by
        simp only [B, Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_last, z]
        omega
      obtain ⟨y, hyB, hyz⟩ := hsup hzB
      have hval := congrArg Fin.val hyz
      simp only [e, RelEmbedding.coe_mk, Fin.castSuccEmb_apply, Fin.val_castSucc, z] at hval
      exact hyB (Fin.ext (by simp [Fin.val_last, hval]))

end HypercubesAndNestedFamilies

end Papers.arxiv_2411_03178
