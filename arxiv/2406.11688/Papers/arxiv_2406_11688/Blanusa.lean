module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atílio Gomes Luiz, Francisco Anderson Silva
   Vieira, "Independent [k]-Roman Domination on Graphs", arXiv:2406.11688 (v1),
   https://arxiv.org/abs/2406.11688v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11688.BlanusaConstruction
public import Papers.arxiv_2406_11688.Bounds

/-!
# Independent `[k]`-Roman Domination on Generalized Blanuša Snarks

Formalization of the main results of Section 4 (`\label{sec:blanusa}`, lines 912–1555) of Atílio G.
Luiz and Francisco Anderson Silva Vieira, *Independent `[k]`-Roman Domination on Graphs*
(`arXiv:2406.11688v1`), under standard Lean axioms:

- **Theorem 16**: Explicit base-case `[k]`-IRDFs for $B_1^1, B_1^2$
  and special `[k]`-IRDFs for $B_2^1, B_3^1, B_2^2, B_3^2$, inductive gluing along the link graph
  $LG_i$, and the upper bound on $i_{[kR]}(B_i^t)$ for all $t \in \{1, 2\}$, $i \ge 1$, and
  $k \in \mathbb{N}$ (in particular $k \ge 2$).
- **Theorem 19**: Exact values of $\gamma(B_i^t)$ and
  $i(B_i^t)$ ($2i + 4$ when $t = 1$, $i \ge 3$, $i$ odd; $2i + 3$ otherwise), proved under standard
  Lean axioms via cubic closed-neighborhood counting, minimum-plus transfer matrices across the
  `2`-edge block cuts of $B_i^1$, and Theorem 16.
- **Theorem 20**: Sharp lower bound
  $(k + 1)(2i + 2) + 2k - 2 \le i_{[kR]}(B_i^1)$ for odd $i \ge 3$ and $k \ge 2$.
- **Theorem 21 & Corollary 22**:
  Exact value $i_{[kR]}(B_i^t) = (k + 1)(2i + 3)$ and the `IsIndepKRomanGraph` property for
  $k \ge 4$ when $t = 2$, $(t = 1 \wedge i = 1)$, or $(t = 1 \wedge \mathrm{Even}\; i)$.

## Main declarations

- **Special `[k]`-IRDFs & upper bound**: `blanusaUpperWeight`, `IsSpecialBlanusaIRDF`,
  `isSpecialBlanusaIRDF_iff_of_one_le`, `blanusaLinkSet`, `blanusaLinkLabeling`,
  `blanusaStepLabeling`, `isSpecialBlanusaIRDF_step`, `exists_isSpecialBlanusaIRDF`,
  `indepKRomanDomNum_blanusaSnark_le`.
- **Domination & independent domination numbers**: `dominationNumber_blanusaSnark`,
  `indepDomNum_blanusaSnark`, `indepDomNum_eq_dominationNumber_blanusaSnark`.
- **Lower bounds, exact values & `[k]`-Roman classification**:
  `lower_bound_indepKRomanDomNum_blanusaSnark_odd`, `indepKRomanDomNum_blanusaSnark_eq`,
  `isIndepKRomanGraph_blanusaSnark`.

## Source correspondence

- `main.tex`, Section 4:
  - Theorem 16 (`\label{thm:upperiDRBlanusa}`, lines 914–1456, Figures 9–12):
    `IsSpecialBlanusaIRDF`, `exists_isSpecialBlanusaIRDF`, `indepKRomanDomNum_blanusaSnark_le`.
  - Theorem 19 (`\label{thm:PereiraGammaBlanusa}`, lines 1500–1509; Pereira 2020):
    `dominationNumber_blanusaSnark`, `indepDomNum_blanusaSnark`,
    `indepDomNum_eq_dominationNumber_blanusaSnark`.
  - Theorem 20 (`\label{thm:loweriDRBlanusa}`, lines 1511–1522):
    `lower_bound_indepKRomanDomNum_blanusaSnark_odd`.
  - Theorem 21 (`\label{thm:loweriDRBlanusa2}`, lines 1525–1543):
    `indepKRomanDomNum_blanusaSnark_eq`.
  - Corollary 22 (`\label{cor:indepRomanBlanusa}`, lines 1546–1554):
    `isIndepKRomanGraph_blanusaSnark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11688

open SimpleGraph

private lemma ite_of_pos {α : Sort*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by split_ifs; rfl

private lemma ite_of_neg {α : Sort*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by split_ifs; rfl

/-! ### 1. Special `[k]`-IRDFs and Upper Bound -/

section UpperBound

/-- Target weight formula for the generalized Blanuša `[k]`-IRDF upper bound:
`(k + 1) * (2 * i + 2) + 2 * k` when `t = 1 ∧ 3 ≤ i ∧ Odd i`, and `(k + 1) * (2 * i + 3)`
otherwise. -/
def blanusaUpperWeight (t i k : ℕ) : ℕ :=
  if t = 1 ∧ 3 ≤ i ∧ Odd i then (k + 1) * (2 * i + 2) + 2 * k else (k + 1) * (2 * i + 3)

lemma blanusaUpperWeight_def (t i k : ℕ) :
    blanusaUpperWeight t i k =
      if t = 1 ∧ 3 ≤ i ∧ Odd i then (k + 1) * (2 * i + 2) + 2 * k else (k + 1) * (2 * i + 3) := rfl

/-- A `[k]`-IRDF `f` on $B_i^t$ is **special** if `1 ≤ i`, `f(a) = k + 1`, `f(b) = 0`,
`f(w_i) = k + 1`, `f(z_i) = 0`, and $\omega(f)$ equals `blanusaUpperWeight t i k`. -/
def IsSpecialBlanusaIRDF (t i k : ℕ) (f : BlanusaVert i → ℕ) : Prop :=
  IsIndepKRomanDomFn (blanusaSnark t i) k f ∧
    f (Sum.inl blanusaA) = k + 1 ∧ f (Sum.inl blanusaB) = 0 ∧
    (∃ hi : 1 ≤ i,
      f (Sum.inr (⟨i - 1, by omega⟩, blanusaW)) = k + 1 ∧
        f (Sum.inr (⟨i - 1, by omega⟩, blanusaZ)) = 0) ∧
    kRomanWeight f = blanusaUpperWeight t i k

lemma isSpecialBlanusaIRDF_iff_of_one_le {t i k : ℕ} (hi : 1 ≤ i) {f : BlanusaVert i → ℕ} :
    IsSpecialBlanusaIRDF t i k f ↔
      IsIndepKRomanDomFn (blanusaSnark t i) k f ∧
        f (Sum.inl blanusaA) = k + 1 ∧ f (Sum.inl blanusaB) = 0 ∧
        f (Sum.inr (⟨i - 1, by omega⟩, blanusaW)) = k + 1 ∧
        f (Sum.inr (⟨i - 1, by omega⟩, blanusaZ)) = 0 ∧
        kRomanWeight f = blanusaUpperWeight t i k := by
  simp only [IsSpecialBlanusaIRDF, hi, exists_true_left, and_assoc]

private def adjSnarkB (t i : ℕ) (u v : BlanusaVert i) : Bool :=
  @decide ((blanusaSnark t i).Adj u v) (instDecidableRelBlanusaSnark t i u v)

private lemma adjSnarkB_eq_true_iff {t i : ℕ} {u v : BlanusaVert i} :
    adjSnarkB t i u v = true ↔ (blanusaSnark t i).Adj u v :=
  @decide_eq_true_iff _ (instDecidableRelBlanusaSnark t i u v)

private def allBlanusaVerts (i : ℕ) : List (BlanusaVert i) :=
  (List.finRange 10).map Sum.inl ++
    (List.finRange i).flatMap fun j ↦ (List.finRange 8).map fun y ↦ Sum.inr (j, y)

private lemma mem_allBlanusaVerts {i : ℕ} (u : BlanusaVert i) : u ∈ allBlanusaVerts i := by
  simp only [allBlanusaVerts, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap]
  rcases u with x | ⟨j, y⟩
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨j, y, rfl⟩

private def checkIndepDomB (t i : ℕ) (S : Finset (BlanusaVert i)) : Bool :=
  (allBlanusaVerts i).all fun u ↦
    if decide (u ∈ S) then (allBlanusaVerts i).all fun v ↦ !(decide (v ∈ S) && adjSnarkB t i u v)
    else (allBlanusaVerts i).any fun v ↦ decide (v ∈ S) && adjSnarkB t i u v

private lemma isIndepDominatingSet_of_checkIndepDomB {t i : ℕ} {S : Finset (BlanusaVert i)}
    (h : checkIndepDomB t i S = true) :
    IsIndepDominatingSet (blanusaSnark t i) (S : Set (BlanusaVert i)) := by
  simp only [checkIndepDomB, List.all_eq_true] at h
  refine ⟨fun u hu v hv _ hadj ↦ ?_, fun u hu ↦ ?_⟩
  · have hu' := h u (mem_allBlanusaVerts u)
    have huS : u ∈ S := hu; have hvS : v ∈ S := hv
    simp only [huS, decide_true, ↓reduceIte, List.all_eq_true] at hu'
    have hfv := hu' v (mem_allBlanusaVerts v)
    simp only [hvS, decide_true, Bool.true_and, Bool.not_eq_true'] at hfv
    exact absurd (adjSnarkB_eq_true_iff.mpr hadj) (by simp [hfv])
  · have hu' := h u (mem_allBlanusaVerts u)
    have huS : u ∉ S := hu
    simp only [huS, decide_false, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, adjSnarkB_eq_true_iff] at hu'
    obtain ⟨v, _, hvS, hadj⟩ := hu'
    exact ⟨v, hvS, hadj⟩

private lemma bound_of_exists_adj_succ {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {f : V → ℕ} {v w : V} (hadj : G.Adj v w) (hfw : f w = k + 1) :
    k + (G.activeNeighborFinset f v).card ≤ f v + ∑ u ∈ G.activeNeighborFinset f v, f u := by
  classical
  have hw : w ∈ G.activeNeighborFinset f v := mem_activeNeighborFinset.mpr ⟨hadj, by omega⟩
  have hrest : ((G.activeNeighborFinset f v).erase w).card ≤
      ∑ u ∈ (G.activeNeighborFinset f v).erase w, f u := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ hu ↦ (mem_activeNeighborFinset.mp (Finset.mem_of_mem_erase hu)).2
  have hcard := Finset.card_erase_add_one hw
  have hsum := Finset.add_sum_erase (G.activeNeighborFinset f v) f hw
  omega

private def blanusaB11Set : Finset (BlanusaVert 1) :=
  {Sum.inl 1, Sum.inl 3, Sum.inl 9, Sum.inr (0, 4), Sum.inr (0, 6)}
private def blanusaB12Set : Finset (BlanusaVert 1) :=
  {Sum.inl 0, Sum.inl 6, Sum.inl 9, Sum.inr (0, 2), Sum.inr (0, 5)}
private def blanusaB21Set : Finset (BlanusaVert 2) :=
  {Sum.inl 0, Sum.inl 7, Sum.inl 8, Sum.inr (0, 0), Sum.inr (0, 7), Sum.inr (1, 2), Sum.inr (1, 5)}
private def blanusaB22Set : Finset (BlanusaVert 2) :=
  {Sum.inl 0, Sum.inl 6, Sum.inl 8, Sum.inr (0, 0), Sum.inr (0, 7), Sum.inr (1, 2), Sum.inr (1, 5)}
private def blanusaB32Set : Finset (BlanusaVert 3) :=
  {Sum.inl 0, Sum.inl 6, Sum.inl 9, Sum.inr (0, 2), Sum.inr (0, 5), Sum.inr (1, 0),
   Sum.inr (1, 7), Sum.inr (2, 2), Sum.inr (2, 5)}
private def blanusaB31SetK : Finset (BlanusaVert 3) := {Sum.inl 5, Sum.inr (0, 0)}
private def blanusaB31SetSucc : Finset (BlanusaVert 3) :=
  {Sum.inl 0, Sum.inl 7, Sum.inr (0, 2), Sum.inr (0, 5), Sum.inr (1, 0), Sum.inr (1, 7),
   Sum.inr (2, 2), Sum.inr (2, 5)}
private def blanusaB31Labeling (k : ℕ) (v : BlanusaVert 3) : ℕ :=
  if v ∈ blanusaB31SetSucc then k + 1 else if v ∈ blanusaB31SetK then k else 0

private lemma exists_irdf_blanusaSnark_one {t : ℕ} (ht : t = 1 ∨ t = 2) (k : ℕ) :
    ∃ f : BlanusaVert 1 → ℕ,
      IsIndepKRomanDomFn (blanusaSnark t 1) k f ∧ kRomanWeight f = blanusaUpperWeight t 1 k := by
  rcases ht with rfl | rfl
  · have hS := isIndepDominatingSet_of_checkIndepDomB (t := 1) (i := 1) (S := blanusaB11Set)
      (by decide)
    have hc : blanusaB11Set.card = 5 := by decide
    refine ⟨indepSetKRomanFn k blanusaB11Set, isIndepKRomanDomFn_indepSetKRomanFn k hS, ?_⟩
    rw [kRomanWeight_indepSetKRomanFn, hc, blanusaUpperWeight_def]; simp
  · have hS := isIndepDominatingSet_of_checkIndepDomB (t := 2) (i := 1) (S := blanusaB12Set)
      (by decide)
    have hc : blanusaB12Set.card = 5 := by decide
    refine ⟨indepSetKRomanFn k blanusaB12Set, isIndepKRomanDomFn_indepSetKRomanFn k hS, ?_⟩
    rw [kRomanWeight_indepSetKRomanFn, hc, blanusaUpperWeight_def]; simp

private lemma isSpecialBlanusaIRDF_two {t : ℕ} (ht : t = 1 ∨ t = 2) (k : ℕ) :
    ∃ f : BlanusaVert 2 → ℕ, IsSpecialBlanusaIRDF t 2 k f := by
  rcases ht with rfl | rfl
  · have hS := isIndepDominatingSet_of_checkIndepDomB (t := 1) (i := 2) (S := blanusaB21Set)
      (by decide)
    have hc : blanusaB21Set.card = 7 := by decide
    refine ⟨indepSetKRomanFn k blanusaB21Set,
      (isSpecialBlanusaIRDF_iff_of_one_le (by omega)).mpr ⟨isIndepKRomanDomFn_indepSetKRomanFn k hS,
        indepSetKRomanFn_of_mem (show Sum.inl blanusaA ∈ blanusaB21Set by decide),
        indepSetKRomanFn_of_notMem (show Sum.inl blanusaB ∉ blanusaB21Set by decide),
        indepSetKRomanFn_of_mem (show Sum.inr (1, blanusaW) ∈ blanusaB21Set by decide),
        indepSetKRomanFn_of_notMem (show Sum.inr (1, blanusaZ) ∉ blanusaB21Set by decide), ?_⟩⟩
    rw [kRomanWeight_indepSetKRomanFn, hc, blanusaUpperWeight_def]; simp
  · have hS := isIndepDominatingSet_of_checkIndepDomB (t := 2) (i := 2) (S := blanusaB22Set)
      (by decide)
    have hc : blanusaB22Set.card = 7 := by decide
    refine ⟨indepSetKRomanFn k blanusaB22Set,
      (isSpecialBlanusaIRDF_iff_of_one_le (by omega)).mpr ⟨isIndepKRomanDomFn_indepSetKRomanFn k hS,
        indepSetKRomanFn_of_mem (show Sum.inl blanusaA ∈ blanusaB22Set by decide),
        indepSetKRomanFn_of_notMem (show Sum.inl blanusaB ∉ blanusaB22Set by decide),
        indepSetKRomanFn_of_mem (show Sum.inr (1, blanusaW) ∈ blanusaB22Set by decide),
        indepSetKRomanFn_of_notMem (show Sum.inr (1, blanusaZ) ∉ blanusaB22Set by decide), ?_⟩⟩
    rw [kRomanWeight_indepSetKRomanFn, hc, blanusaUpperWeight_def]; simp

private def checkB31B : Bool :=
  (allBlanusaVerts 3).all fun u ↦
    if decide (u ∈ blanusaB31SetSucc ∪ blanusaB31SetK) then
      (allBlanusaVerts 3).all fun v ↦
        !(decide (v ∈ blanusaB31SetSucc ∪ blanusaB31SetK) && adjSnarkB 1 3 u v)
    else
      (allBlanusaVerts 3).any fun w ↦ decide (w ∈ blanusaB31SetSucc) && adjSnarkB 1 3 u w

private lemma isSpecialBlanusaIRDF_three_one (k : ℕ) :
    IsSpecialBlanusaIRDF 1 3 k (blanusaB31Labeling k) := by
  have hB31 : checkB31B = true := by decide
  simp only [checkB31B, List.all_eq_true] at hB31
  have hdisj : Disjoint blanusaB31SetSucc blanusaB31SetK := by decide
  have hc_succ : blanusaB31SetSucc.card = 8 := by decide
  have hc_k : blanusaB31SetK.card = 2 := by decide
  rw [isSpecialBlanusaIRDF_iff_of_one_le (by omega)]
  refine ⟨⟨isKRomanDomFn_iff_activeNeighborFinset.mpr ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [blanusaB31Labeling]; split_ifs <;> omega
  · have hn1 : v ∉ blanusaB31SetSucc := fun h ↦ by simp [blanusaB31Labeling, h] at hv
    have hn2 : v ∉ blanusaB31SetK := fun h ↦ by simp [blanusaB31Labeling, hn1, h] at hv
    have hnot_u : v ∉ blanusaB31SetSucc ∪ blanusaB31SetK := by simp [hn1, hn2]
    have hv' := hB31 v (mem_allBlanusaVerts v)
    simp only [hnot_u, decide_false, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, adjSnarkB_eq_true_iff] at hv'
    obtain ⟨w, _, hw, hadj⟩ := hv'
    exact bound_of_exists_adj_succ hadj (by simp [blanusaB31Labeling, hw])
  · intro u hu v hv _ hadj
    have hact : ∀ z, 1 ≤ blanusaB31Labeling k z → z ∈ blanusaB31SetSucc ∪ blanusaB31SetK := by
      intro z hz; by_contra hnot; simp only [Finset.mem_union, not_or] at hnot
      have h0 : blanusaB31Labeling k z = 0 := by simp [blanusaB31Labeling, hnot.1, hnot.2]
      omega
    have hu' := hB31 u (mem_allBlanusaVerts u)
    simp only [hact u hu, decide_true, ↓reduceIte, List.all_eq_true] at hu'
    have hfv := hu' v (mem_allBlanusaVerts v)
    simp only [hact v hv, decide_true, Bool.true_and, Bool.not_eq_true'] at hfv
    exact absurd (adjSnarkB_eq_true_iff.mpr hadj) (by simp [hfv])
  · simp [blanusaB31Labeling, show (Sum.inl blanusaA : BlanusaVert 3) ∈ blanusaB31SetSucc by decide]
  · simp [blanusaB31Labeling, show (Sum.inl blanusaB : BlanusaVert 3) ∉ blanusaB31SetSucc by decide,
      show (Sum.inl blanusaB : BlanusaVert 3) ∉ blanusaB31SetK by decide]
  · change blanusaB31Labeling k (Sum.inr (2, blanusaW)) = k + 1
    simp [blanusaB31Labeling,
      show (Sum.inr (2, blanusaW) : BlanusaVert 3) ∈ blanusaB31SetSucc by decide]
  · change blanusaB31Labeling k (Sum.inr (2, blanusaZ)) = 0
    simp [blanusaB31Labeling,
      show (Sum.inr (2, blanusaZ) : BlanusaVert 3) ∉ blanusaB31SetSucc by decide,
      show (Sum.inr (2, blanusaZ) : BlanusaVert 3) ∉ blanusaB31SetK by decide]
  · have hsum : kRomanWeight (blanusaB31Labeling k) =
        (k + 1) * blanusaB31SetSucc.card + k * blanusaB31SetK.card := by
      rw [kRomanWeight_def, ← Finset.sum_add_sum_compl blanusaB31SetSucc]
      have hs1 : ∑ v ∈ blanusaB31SetSucc, blanusaB31Labeling k v =
          (k + 1) * blanusaB31SetSucc.card := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ k + 1) fun v hv ↦ by simp [blanusaB31Labeling, hv],
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hs2 : ∑ v ∈ blanusaB31SetSuccᶜ, blanusaB31Labeling k v =
          k * blanusaB31SetK.card := by
        have hsub : blanusaB31SetK ⊆ blanusaB31SetSuccᶜ := fun x hx ↦
          Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hx)
        rw [← Finset.sum_subset hsub fun x hx hnot ↦ by
          simp [blanusaB31Labeling, Finset.mem_compl.mp hx, hnot]]
        rw [Finset.sum_congr rfl (g := fun _ ↦ k) fun x hx ↦ by
          simp [blanusaB31Labeling, Finset.disjoint_right.mp hdisj hx, hx],
          Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hodd3 : Odd 3 := ⟨1, rfl⟩
    rw [hsum, hc_succ, hc_k, blanusaUpperWeight_def]
    simp only [le_refl, hodd3, and_self, ↓reduceIte]
    ring

private lemma isSpecialBlanusaIRDF_three {t : ℕ} (ht : t = 1 ∨ t = 2) (k : ℕ) :
    ∃ f : BlanusaVert 3 → ℕ, IsSpecialBlanusaIRDF t 3 k f := by
  rcases ht with rfl | rfl
  · exact ⟨blanusaB31Labeling k, isSpecialBlanusaIRDF_three_one k⟩
  · have hS := isIndepDominatingSet_of_checkIndepDomB (t := 2) (i := 3) (S := blanusaB32Set)
      (by decide)
    have hc : blanusaB32Set.card = 9 := by decide
    refine ⟨indepSetKRomanFn k blanusaB32Set,
      (isSpecialBlanusaIRDF_iff_of_one_le (by omega)).mpr ⟨isIndepKRomanDomFn_indepSetKRomanFn k hS,
        indepSetKRomanFn_of_mem (show Sum.inl blanusaA ∈ blanusaB32Set by decide),
        indepSetKRomanFn_of_notMem (show Sum.inl blanusaB ∉ blanusaB32Set by decide),
        indepSetKRomanFn_of_mem (show Sum.inr (2, blanusaW) ∈ blanusaB32Set by decide),
        indepSetKRomanFn_of_notMem (show Sum.inr (2, blanusaZ) ∉ blanusaB32Set by decide), ?_⟩⟩
    rw [kRomanWeight_indepSetKRomanFn, hc, blanusaUpperWeight_def]; simp

/-- The `4`-vertex active subset `{(false, x), (false, z), (true, y), (true, w)}` of the link graph
$LG_i$. -/
def blanusaLinkSet : Finset (Bool × Fin 8) :=
  {(false, blanusaX), (false, blanusaZ), (true, blanusaY), (true, blanusaW)}

/-- The link-graph labeling $\varphi : V(LG_i) \to \{0, k + 1\}$ assigning `k + 1` on
`blanusaLinkSet` and `0` elsewhere. -/
def blanusaLinkLabeling (k : ℕ) (p : Bool × Fin 8) : ℕ :=
  if p ∈ blanusaLinkSet then k + 1 else 0

/-- Glued labeling $f_i : V(B_i^t) \to \mathbb{N}$ extending $f_{i - 2}$ on $V(B_{i - 2}^t)$ by
$\varphi$ (`blanusaLinkLabeling k`) on $V(LG_i)$ along `blanusaRecEquiv`. -/
def blanusaStepLabeling {i : ℕ} (hi : 2 ≤ i) (k : ℕ) (f₀ : BlanusaVert (i - 2) → ℕ) :
    BlanusaVert i → ℕ :=
  Sum.elim f₀ (blanusaLinkLabeling k) ∘ (blanusaRecEquiv hi).symm

lemma blanusaStepLabeling_prevEmb {i : ℕ} (hi : 2 ≤ i) (k : ℕ)
    (f₀ : BlanusaVert (i - 2) → ℕ) (u₀ : BlanusaVert (i - 2)) :
    blanusaStepLabeling hi k f₀ (blanusaPrevEmb hi u₀) = f₀ u₀ := by
  unfold blanusaStepLabeling
  rw [Function.comp_apply, ← blanusaRecEquiv_inl, Equiv.symm_apply_apply]
  rfl

lemma blanusaStepLabeling_linkEmb {i : ℕ} (hi : 2 ≤ i) (k : ℕ)
    (f₀ : BlanusaVert (i - 2) → ℕ) (p : Bool × Fin 8) :
    blanusaStepLabeling hi k f₀ (blanusaLinkEmb hi p) = blanusaLinkLabeling k p := by
  unfold blanusaStepLabeling
  rw [Function.comp_apply, ← blanusaRecEquiv_inr, Equiv.symm_apply_apply]
  rfl

@[simp] lemma blanusaStepLabeling_inl {i : ℕ} (hi : 2 ≤ i) (k : ℕ)
    (f₀ : BlanusaVert (i - 2) → ℕ) (x : Fin 10) :
    blanusaStepLabeling hi k f₀ (Sum.inl x) = f₀ (Sum.inl x) :=
  blanusaStepLabeling_prevEmb hi k f₀ (Sum.inl x)

private lemma adj_prevEmb_prevEmb_imp {t i : ℕ} (hi : 2 ≤ i) {u₀ v₀ : BlanusaVert (i - 2)}
    (hadj : (blanusaSnark t i).Adj (blanusaPrevEmb hi u₀) (blanusaPrevEmb hi v₀)) :
    (blanusaSnark t (i - 2)).Adj u₀ v₀ := by
  rcases u₀ with x₁ | ⟨j₁, y₁⟩ <;> rcases v₀ with x₂ | ⟨j₂, y₂⟩
  · exact hadj
  · have := j₂.isLt
    simp only [blanusaPrevEmb_inl, blanusaPrevEmb_inr, blanusaSnark_adj_inl_inr] at hadj ⊢
    rcases hadj with h | ⟨h1, _⟩
    · exact .inl h
    · omega
  · have := j₁.isLt
    simp only [blanusaPrevEmb_inr, blanusaPrevEmb_inl, blanusaSnark_adj_inr_inl] at hadj ⊢
    rcases hadj with h | ⟨h1, _⟩
    · exact .inl h
    · omega
  · simp only [blanusaPrevEmb_inr, blanusaSnark_adj_inr_inr, Fin.ext_iff] at hadj ⊢
    exact hadj

private lemma adj_prevEmb_prevEmb_iff_of_not_border {t i : ℕ} (hi : 4 ≤ i)
    {u₀ : BlanusaVert (i - 2)} (v₀ : BlanusaVert (i - 2))
    (huA : u₀ ≠ Sum.inl blanusaA) (huB : u₀ ≠ Sum.inl blanusaB)
    (huW : u₀ ≠ Sum.inr (⟨i - 2 - 1, by omega⟩, blanusaW))
    (huZ : u₀ ≠ Sum.inr (⟨i - 2 - 1, by omega⟩, blanusaZ)) :
    (blanusaSnark t i).Adj (blanusaPrevEmb (by omega) u₀) (blanusaPrevEmb (by omega) v₀) ↔
      (blanusaSnark t (i - 2)).Adj u₀ v₀ := by
  refine ⟨adj_prevEmb_prevEmb_imp (by omega), fun hadj ↦ ?_⟩
  rcases u₀ with x₁ | ⟨j₁, y₁⟩ <;> rcases v₀ with x₂ | ⟨j₂, y₂⟩
  · exact hadj
  · simp only [blanusaPrevEmb_inl, blanusaPrevEmb_inr, blanusaSnark_adj_inl_inr] at hadj ⊢
    rcases hadj with h | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact .inl h
    · exact absurd rfl huA
    · exact absurd rfl huB
  · simp only [blanusaPrevEmb_inr, blanusaPrevEmb_inl, blanusaSnark_adj_inr_inl] at hadj ⊢
    have := j₁.isLt
    rcases hadj with h | ⟨hj1, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact .inl h
    · have hj : j₁ = ⟨i - 2 - 1, by omega⟩ := Fin.ext (by change j₁.val = i - 2 - 1; omega)
      exact (huZ (by rw [hj])).elim
    · have hj : j₁ = ⟨i - 2 - 1, by omega⟩ := Fin.ext (by change j₁.val = i - 2 - 1; omega)
      exact (huW (by rw [hj])).elim
  · simp only [blanusaPrevEmb_inr, blanusaSnark_adj_inr_inr, Fin.ext_iff] at hadj ⊢
    exact hadj

private lemma adj_prevEmb_linkEmb_iff {t i : ℕ} (hi : 4 ≤ i) (u₀ : BlanusaVert (i - 2))
    (p : Bool × Fin 8) :
    (blanusaSnark t i).Adj (blanusaPrevEmb (by omega) u₀) (blanusaLinkEmb (by omega) p) ↔
      (u₀ = Sum.inl blanusaA ∧ p = (true, blanusaZ)) ∨
      (u₀ = Sum.inl blanusaB ∧ p = (true, blanusaW)) ∨
      (u₀ = Sum.inr (⟨i - 2 - 1, by omega⟩, blanusaW) ∧ p = (false, blanusaY)) ∨
      (u₀ = Sum.inr (⟨i - 2 - 1, by omega⟩, blanusaZ) ∧ p = (false, blanusaX)) := by
  rcases u₀ with x | ⟨j, x⟩ <;> rcases p with ⟨b, y⟩ <;> cases b
  · simp only [blanusaPrevEmb_inl, blanusaLinkEmb_false, blanusaSnark_adj_inl_inr, Sum.inl.injEq,
      Prod.mk.injEq, reduceCtorEq, false_and, and_false, or_self, iff_false]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
  · simp only [blanusaPrevEmb_inl, blanusaLinkEmb_true, blanusaSnark_adj_inl_inr, Sum.inl.injEq,
      Prod.mk.injEq, true_and, reduceCtorEq, false_and, or_false]
    refine ⟨fun h ↦ ?_, fun h ↦ .inr ⟨by omega, h⟩⟩
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · omega
    · exact h2
  · have := j.isLt
    simp only [blanusaPrevEmb_inr, blanusaLinkEmb_false, blanusaSnark_adj_inr_inr, Sum.inr.injEq,
      Prod.mk.injEq, Fin.ext_iff, reduceCtorEq, true_and, and_false, false_and, false_or]
    refine ⟨fun h ↦ ?_, fun h ↦ .inr (.inl ?_)⟩
    · rcases h with ⟨h1, _⟩ | ⟨h1, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨h1, _⟩
      · omega
      · exact .inl ⟨⟨by omega, hx⟩, hy⟩
      · exact .inr ⟨⟨by omega, hx⟩, hy⟩
      · omega
    · rcases h with ⟨⟨hj, hx⟩, hy⟩ | ⟨⟨hj, hx⟩, hy⟩
      · exact ⟨by omega, .inl ⟨hx, hy⟩⟩
      · exact ⟨by omega, .inr ⟨hx, hy⟩⟩
  · have := j.isLt
    simp only [blanusaPrevEmb_inr, blanusaLinkEmb_true, blanusaSnark_adj_inr_inr, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq, and_false, false_and, or_self, iff_false]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
    · have := congrArg Fin.val h1; dsimp at this; omega
    · omega
    · omega

private lemma adj_linkEmb_linkEmb_iff {t i : ℕ} (hi : 2 ≤ i) (p q : Bool × Fin 8) :
    (blanusaSnark t i).Adj (blanusaLinkEmb hi p) (blanusaLinkEmb hi q) ↔
      blanusaLinkGraph.Adj p q := by
  rcases p with ⟨b₁, x⟩; rcases q with ⟨b₂, y⟩
  cases b₁ <;> cases b₂
  · simp only [blanusaLinkEmb_false, blanusaSnark_adj_inr_inr, blanusaLinkGraph_adj_mk_same,
      true_and]
    exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim (fun ⟨h1, _⟩ ↦ by omega) (fun ⟨h1, _⟩ ↦ by omega),
      fun h ↦ .inl h⟩
  · simp only [blanusaLinkEmb_false, blanusaLinkEmb_true, blanusaSnark_adj_inr_inr,
      blanusaLinkGraph_adj_false_true, Fin.ext_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ by omega)
      (fun h' ↦ h'.elim (fun ⟨_, h2⟩ ↦ h2) (fun ⟨h1, _⟩ ↦ by omega)),
      fun h ↦ .inr (.inl ⟨by omega, h⟩)⟩
  · simp only [blanusaLinkEmb_true, blanusaLinkEmb_false, blanusaSnark_adj_inr_inr,
      blanusaLinkGraph_adj_true_false, Fin.ext_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ by omega)
      (fun h' ↦ h'.elim (fun ⟨h1, _⟩ ↦ by omega) (fun ⟨_, h2⟩ ↦ h2)),
      fun h ↦ .inr (.inr ⟨by omega, h⟩)⟩
  · simp only [blanusaLinkEmb_true, blanusaSnark_adj_inr_inr, blanusaLinkGraph_adj_mk_same,
      true_and]
    exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim (fun ⟨h1, _⟩ ↦ by omega) (fun ⟨h1, _⟩ ↦ by omega),
      fun h ↦ .inl h⟩

/-- Inductive step (`4 ≤ i`): gluing any special `[k]`-IRDF `f₀` of $B_{i - 2}^t$ with
`blanusaLinkLabeling k` produces a special `[k]`-IRDF of $B_i^t$. -/
theorem isSpecialBlanusaIRDF_step {t i k : ℕ} (hi : 4 ≤ i) {f₀ : BlanusaVert (i - 2) → ℕ}
    (hf₀ : IsSpecialBlanusaIRDF t (i - 2) k f₀) :
    IsSpecialBlanusaIRDF t i k (blanusaStepLabeling (by omega) k f₀) := by
  have hi2 : 2 ≤ i := by omega
  have hi_prev : 1 ≤ i - 2 := by omega
  obtain ⟨hf₀_irdf, hf₀A, hf₀B, hf₀W, hf₀Z, hw₀⟩ :=
    (isSpecialBlanusaIRDF_iff_of_one_le hi_prev).mp hf₀
  let f := blanusaStepLabeling hi2 k f₀
  have hlink_props :
      (∀ p ∈ blanusaLinkSet, ∀ q ∈ blanusaLinkSet, ¬ blanusaLinkGraph.Adj p q) ∧
      (∀ p : Bool × Fin 8, p ∉ blanusaLinkSet → p ≠ (false, blanusaY) → p ≠ (true, blanusaZ) →
        ∃ q ∈ blanusaLinkSet, blanusaLinkGraph.Adj p q) := by decide
  have hind_cross : ∀ u₀ : BlanusaVert (i - 2), ∀ p : Bool × Fin 8,
      1 ≤ f₀ u₀ → 1 ≤ blanusaLinkLabeling k p →
        ¬ (blanusaSnark t i).Adj (blanusaPrevEmb hi2 u₀) (blanusaLinkEmb hi2 p) := by
    intro u₀ p hu₀ hp hadj
    have hp_mem : p ∈ blanusaLinkSet := by
      by_contra hnot; simp [blanusaLinkLabeling, hnot] at hp
    rcases (adj_prevEmb_linkEmb_iff hi u₀ p).mp hadj with
        ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact absurd hp_mem (by decide)
    · rw [hf₀B] at hu₀; omega
    · exact absurd hp_mem (by decide)
    · rw [hf₀Z] at hu₀; omega
  have hind : (blanusaSnark t i).IsIndepSet (activeSet f) := by
    intro u hu v hv _ hadj
    obtain ⟨u', rfl⟩ := (blanusaRecEquiv hi2).surjective u
    obtain ⟨v', rfl⟩ := (blanusaRecEquiv hi2).surjective v
    rcases u' with u₀ | p₁ <;> rcases v' with v₀ | p₂
    · have hadj₀ := adj_prevEmb_prevEmb_imp hi2 hadj
      have hu₀ : 1 ≤ f₀ u₀ := by
        simpa only [mem_activeSet, blanusaRecEquiv_inl, f, blanusaStepLabeling_prevEmb] using hu
      have hv₀ : 1 ≤ f₀ v₀ := by
        simpa only [mem_activeSet, blanusaRecEquiv_inl, f, blanusaStepLabeling_prevEmb] using hv
      exact hf₀_irdf.isIndepSet_activeSet hu₀ hv₀ hadj₀.ne hadj₀
    · have hu₀ : 1 ≤ f₀ u₀ := by
        simpa only [mem_activeSet, blanusaRecEquiv_inl, f, blanusaStepLabeling_prevEmb] using hu
      have hp₂ : 1 ≤ blanusaLinkLabeling k p₂ := by
        simpa only [mem_activeSet, blanusaRecEquiv_inr, f, blanusaStepLabeling_linkEmb] using hv
      exact hind_cross u₀ p₂ hu₀ hp₂ hadj
    · have hv₀ : 1 ≤ f₀ v₀ := by
        simpa only [mem_activeSet, blanusaRecEquiv_inl, f, blanusaStepLabeling_prevEmb] using hv
      have hp₁ : 1 ≤ blanusaLinkLabeling k p₁ := by
        simpa only [mem_activeSet, blanusaRecEquiv_inr, f, blanusaStepLabeling_linkEmb] using hu
      exact hind_cross v₀ p₁ hv₀ hp₁ hadj.symm
    · have hmem (q : Bool × Fin 8) (hq : blanusaRecEquiv hi2 (Sum.inr q) ∈ activeSet f) :
          q ∈ blanusaLinkSet := by
        by_contra hnot
        have h1 : 1 ≤ blanusaLinkLabeling k q := by
          simpa only [mem_activeSet, blanusaRecEquiv_inr, f, blanusaStepLabeling_linkEmb] using hq
        simp [blanusaLinkLabeling, hnot] at h1
      exact hlink_props.1 p₁ (hmem p₁ hu) p₂ (hmem p₂ hv)
        ((adj_linkEmb_linkEmb_iff hi2 p₁ p₂).mp hadj)
  have hkdom : (blanusaSnark t i).IsKRomanDomFn k f := by
    rw [isKRomanDomFn_iff_activeNeighborFinset]
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨v', rfl⟩ := (blanusaRecEquiv hi2).surjective v
      rcases v' with u₀ | p
      · simpa only [blanusaRecEquiv_inl, f, blanusaStepLabeling_prevEmb] using
          hf₀_irdf.isKRomanDomFn.le_add_one u₀
      · simp only [blanusaRecEquiv_inr, f, blanusaStepLabeling_linkEmb, blanusaLinkLabeling]
        split_ifs <;> omega
    · obtain ⟨v', rfl⟩ := (blanusaRecEquiv hi2).surjective v
      rcases v' with u₀ | p
      · simp only [blanusaRecEquiv_inl] at hv ⊢
        have hv₀ : f₀ u₀ < k := by
          simpa only [f, blanusaStepLabeling_prevEmb] using hv
        by_cases huB : u₀ = Sum.inl blanusaB
        · rw [huB]
          have hadj : (blanusaSnark t i).Adj (blanusaPrevEmb hi2 (Sum.inl blanusaB))
              (blanusaLinkEmb hi2 (true, blanusaW)) :=
            (adj_prevEmb_linkEmb_iff hi _ _).mpr (.inr (.inl ⟨rfl, rfl⟩))
          exact bound_of_exists_adj_succ (f := f) hadj (by
            dsimp only [f]; rw [blanusaStepLabeling_linkEmb]
            exact ite_of_pos (by decide) _ _)
        · by_cases huZ : u₀ = Sum.inr (⟨i - 2 - 1, by omega⟩, blanusaZ)
          · rw [huZ]
            have hadj : (blanusaSnark t i).Adj
                (blanusaPrevEmb hi2 (Sum.inr (⟨i - 2 - 1, by omega⟩, blanusaZ)))
                (blanusaLinkEmb hi2 (false, blanusaX)) :=
              (adj_prevEmb_linkEmb_iff hi _ _).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
            exact bound_of_exists_adj_succ (f := f) hadj (by
              dsimp only [f]; rw [blanusaStepLabeling_linkEmb]
              exact ite_of_pos (by decide) _ _)
          · have huA : u₀ ≠ Sum.inl blanusaA := fun h ↦ by rw [h, hf₀A] at hv₀; omega
            have huW : u₀ ≠ Sum.inr (⟨i - 2 - 1, by omega⟩, blanusaW) := fun h ↦ by
              rw [h, hf₀W] at hv₀; omega
            have hAN : (blanusaSnark t i).activeNeighborFinset f (blanusaPrevEmb hi2 u₀) =
                ((blanusaSnark t (i - 2)).activeNeighborFinset f₀ u₀).map
                  (blanusaPrevEmb hi2) := by
              ext w
              obtain ⟨w', rfl⟩ := (blanusaRecEquiv hi2).surjective w
              rcases w' with w₀ | q
              · simp only [blanusaRecEquiv_inl, mem_activeNeighborFinset, Finset.mem_map]
                rw [show f (blanusaPrevEmb hi2 w₀) = f₀ w₀ from
                  blanusaStepLabeling_prevEmb hi2 k f₀ w₀,
                  adj_prevEmb_prevEmb_iff_of_not_border hi w₀ huA huB huW huZ]
                exact ⟨fun h ↦ ⟨w₀, h, rfl⟩,
                  fun ⟨w₁, hw₁, hEq⟩ ↦ (blanusaPrevEmb hi2).injective hEq ▸ hw₁⟩
              · simp only [blanusaRecEquiv_inr, mem_activeNeighborFinset, Finset.mem_map]
                have hno_adj : ¬ (blanusaSnark t i).Adj (blanusaPrevEmb hi2 u₀)
                    (blanusaLinkEmb hi2 q) := by
                  rw [adj_prevEmb_linkEmb_iff hi u₀ q]
                  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                  exacts [huA h, huB h, huW h, huZ h]
                have hno_mem : ¬ ∃ a, ((blanusaSnark t (i - 2)).Adj u₀ a ∧ 1 ≤ f₀ a) ∧
                    blanusaPrevEmb hi2 a = blanusaLinkEmb hi2 q := by
                  rintro ⟨a, _, hEq⟩; exact blanusaPrevEmb_ne_blanusaLinkEmb hi2 a q hEq
                simp [hno_adj, hno_mem]
            rw [hAN, Finset.card_map, Finset.sum_map]
            dsimp only [f]
            rw [blanusaStepLabeling_prevEmb]
            have hsum_eq :
                (∑ x ∈ (blanusaSnark t (i - 2)).activeNeighborFinset f₀ u₀,
                  blanusaStepLabeling hi2 k f₀ (blanusaPrevEmb hi2 x)) =
                ∑ x ∈ (blanusaSnark t (i - 2)).activeNeighborFinset f₀ u₀, f₀ x :=
              Finset.sum_congr rfl fun x _ ↦ blanusaStepLabeling_prevEmb hi2 k f₀ x
            rw [hsum_eq]
            exact hf₀_irdf.isKRomanDomFn.bound_activeNeighborFinset_of_lt hv₀
      · simp only [blanusaRecEquiv_inr] at hv ⊢
        have hp_not : p ∉ blanusaLinkSet := fun hp ↦ by
          dsimp only [f] at hv
          rw [blanusaStepLabeling_linkEmb, blanusaLinkLabeling, ite_of_pos hp] at hv
          omega
        by_cases hpY : p = (false, blanusaY)
        · rw [hpY]
          have hadj : (blanusaSnark t i).Adj (blanusaLinkEmb hi2 (false, blanusaY))
              (blanusaPrevEmb hi2 (Sum.inr (⟨i - 2 - 1, by omega⟩, blanusaW))) :=
            ((adj_prevEmb_linkEmb_iff hi _ _).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))).symm
          exact bound_of_exists_adj_succ (f := f) hadj (by
            dsimp only [f]; rw [blanusaStepLabeling_prevEmb]; exact hf₀W)
        · by_cases hpZ : p = (true, blanusaZ)
          · rw [hpZ]
            have hadj : (blanusaSnark t i).Adj (blanusaLinkEmb hi2 (true, blanusaZ))
                (blanusaPrevEmb hi2 (Sum.inl blanusaA)) :=
              ((adj_prevEmb_linkEmb_iff hi _ _).mpr (.inl ⟨rfl, rfl⟩)).symm
            exact bound_of_exists_adj_succ (f := f) hadj (by
              dsimp only [f]; rw [blanusaStepLabeling_prevEmb]; exact hf₀A)
          · obtain ⟨q, hq_mem, hadjL⟩ := hlink_props.2 p hp_not hpY hpZ
            have hadj : (blanusaSnark t i).Adj (blanusaLinkEmb hi2 p) (blanusaLinkEmb hi2 q) :=
              (adj_linkEmb_linkEmb_iff hi2 p q).mpr hadjL
            exact bound_of_exists_adj_succ (f := f) hadj (by
              dsimp only [f]
              rw [blanusaStepLabeling_linkEmb, blanusaLinkLabeling, ite_of_pos hq_mem])
  rw [isSpecialBlanusaIRDF_iff_of_one_le (by omega)]
  refine ⟨⟨hkdom, hind⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [blanusaStepLabeling_inl, hf₀A]
  · rw [blanusaStepLabeling_inl, hf₀B]
  · change blanusaStepLabeling hi2 k f₀ (blanusaLinkEmb hi2 (true, blanusaW)) = k + 1
    rw [blanusaStepLabeling_linkEmb]
    exact ite_of_pos (by decide) _ _
  · change blanusaStepLabeling hi2 k f₀ (blanusaLinkEmb hi2 (true, blanusaZ)) = 0
    rw [blanusaStepLabeling_linkEmb]
    exact ite_of_neg (by decide) _ _
  · have hw_eq : kRomanWeight f = kRomanWeight f₀ + kRomanWeight (blanusaLinkLabeling k) := by
      have hcomp := kRomanWeight_comp_equiv (blanusaRecEquiv hi2).symm
        (Sum.elim f₀ (blanusaLinkLabeling k))
      rw [show f = Sum.elim f₀ (blanusaLinkLabeling k) ∘ (blanusaRecEquiv hi2).symm from rfl, hcomp]
      simp [kRomanWeight_def]
    have hw_link : kRomanWeight (blanusaLinkLabeling k) = 4 * (k + 1) := by
      have hc4 : blanusaLinkSet.card = 4 := by decide
      rw [kRomanWeight_def]
      simp only [blanusaLinkLabeling, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, smul_eq_mul, hc4]
    rw [hw_eq, hw₀, hw_link]
    obtain ⟨d, rfl⟩ : ∃ d, i = d + 4 := ⟨i - 4, by omega⟩
    have hsub_eq : d + 4 - 2 = d + 2 := by omega
    rw [hsub_eq, blanusaUpperWeight_def, blanusaUpperWeight_def]
    have hodd_iff : Odd (d + 4) ↔ (3 ≤ d + 2 ∧ Odd (d + 2)) := by
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨by omega, ⟨m - 1, by omega⟩⟩,
        fun ⟨_, m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
    by_cases ht1 : t = 1
    · subst ht1
      by_cases hodd : Odd (d + 4)
      · have hprev := hodd_iff.mp hodd
        have hc1 : (1 : ℕ) = 1 ∧ 3 ≤ d + 2 ∧ Odd (d + 2) := ⟨rfl, hprev.1, hprev.2⟩
        have hc2 : (1 : ℕ) = 1 ∧ 3 ≤ d + 4 ∧ Odd (d + 4) := ⟨rfl, by omega, hodd⟩
        rw [ite_of_pos hc1, ite_of_pos hc2]
        ring
      · have hc1 : ¬ ((1 : ℕ) = 1 ∧ 3 ≤ d + 2 ∧ Odd (d + 2)) := fun ⟨_, hp⟩ ↦
          hodd (hodd_iff.mpr hp)
        have hc2 : ¬ ((1 : ℕ) = 1 ∧ 3 ≤ d + 4 ∧ Odd (d + 4)) := fun ⟨_, _, ho⟩ ↦ hodd ho
        rw [ite_of_neg hc1, ite_of_neg hc2]
        ring
    · have hc1 : ¬ (t = 1 ∧ 3 ≤ d + 2 ∧ Odd (d + 2)) := fun ⟨h, _⟩ ↦ ht1 h
      have hc2 : ¬ (t = 1 ∧ 3 ≤ d + 4 ∧ Odd (d + 4)) := fun ⟨h, _⟩ ↦ ht1 h
      rw [ite_of_neg hc1, ite_of_neg hc2]
      ring

/-- Strong-induction existence of special `[k]`-IRDFs on $B_i^t$ for all `t ∈ {1, 2}`, `2 ≤ i`,
and `k : ℕ`. -/
theorem exists_isSpecialBlanusaIRDF {t i : ℕ} (ht : t = 1 ∨ t = 2) (hi : 2 ≤ i) (k : ℕ) :
    ∃ f : BlanusaVert i → ℕ, IsSpecialBlanusaIRDF t i k f := by
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn2 : n = 2
    · exact hn2 ▸ isSpecialBlanusaIRDF_two ht k
    · by_cases hn3 : n = 3
      · exact hn3 ▸ isSpecialBlanusaIRDF_three ht k
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨f₀, hf₀⟩ := ih (n - 2) (by omega) (by omega)
        exact ⟨blanusaStepLabeling (by omega) k f₀, isSpecialBlanusaIRDF_step hn4 hf₀⟩

/-- For `t ∈ {1, 2}`, `1 ≤ i`, and `k : ℕ`, $i_{[kR]}(B_i^t)$ is bounded above by
$(k + 1)(2i + 2) + 2k$ when `t = 1 ∧ 3 ≤ i ∧ Odd i` and by $(k + 1)(2i + 3)$ otherwise. -/
theorem indepKRomanDomNum_blanusaSnark_le {t i : ℕ} (ht : t = 1 ∨ t = 2) (hi : 1 ≤ i) (k : ℕ) :
    indepKRomanDomNum (blanusaSnark t i) k ≤
      if t = 1 ∧ 3 ≤ i ∧ Odd i then (k + 1) * (2 * i + 2) + 2 * k else (k + 1) * (2 * i + 3) := by
  rw [← blanusaUpperWeight_def]
  by_cases hi1 : i = 1
  · subst hi1
    obtain ⟨f, hf, hwf⟩ := exists_irdf_blanusaSnark_one ht k
    exact (indepKRomanDomNum_le_of_isIndepKRomanDomFn hf).trans_eq hwf
  · have hi2 : 2 ≤ i := by omega
    obtain ⟨f, hf⟩ := exists_isSpecialBlanusaIRDF ht hi2 k
    have hsp := (isSpecialBlanusaIRDF_iff_of_one_le hi).mp hf
    exact (indepKRomanDomNum_le_of_isIndepKRomanDomFn hsp.1).trans_eq hsp.2.2.2.2.2

end UpperBound

/-! ### 2. Domination and Independent Domination Numbers (Theorem 19) -/

section DominationNumbers

private def boolWeight (b : Bool) : ℕ := if b then 1 else 0

private def cutPairState (uMem vMem : Bool) : Fin 3 :=
  if vMem then 2 else if uMem then 0 else 1

private def encodeCutState (u₁ v₁ u₂ v₂ : Bool) : Fin 9 :=
  ⟨3 * (cutPairState u₁ v₁).val + (cutPairState u₂ v₂).val, by
    have := (cutPairState u₁ v₁).isLt; have := (cutPairState u₂ v₂).isLt; omega⟩

private def costB01Nat : ℕ → ℕ → ℕ
  | 0, 0 => 4 | 0, 8 => 2 | 0, _ => 3
  | 1, 0 => 4 | 1, 8 => 2 | 1, _ => 3
  | 2, 0 => 4 | 2, 3 => 4 | 2, 6 => 4 | 2, _ => 3
  | 3, 0 => 4 | 3, 8 => 2 | 3, _ => 3
  | 4, 0 => 4 | 4, _ => 3
  | 5, 0 => 5 | 5, 5 => 3 | 5, 8 => 3 | 5, _ => 4
  | 6, 0 => 4 | 6, 1 => 4 | 6, 2 => 4 | 6, _ => 3
  | 7, 0 => 5 | 7, 7 => 3 | 7, 8 => 3 | 7, _ => 4
  | _, 0 => 5 | _, 8 => 3 | _, _ => 4

private def costLNat : ℕ → ℕ → ℕ
  | 0, 0 => 3 | 0, 1 => 3 | 0, 3 => 3 | 0, _ => 2
  | 1, 4 => 2 | 1, 5 => 2 | 1, 7 => 2 | 1, 8 => 2 | 1, _ => 3
  | 2, 6 => 2 | 2, 8 => 2 | 2, _ => 3
  | 3, 4 => 2 | 3, 5 => 2 | 3, 7 => 2 | 3, 8 => 2 | 3, _ => 3
  | 4, 5 => 2 | 4, 7 => 2 | 4, 8 => 2 | 4, _ => 3
  | 5, 0 => 4 | 5, 3 => 4 | 5, _ => 3
  | 6, 2 => 2 | 6, 8 => 2 | 6, _ => 3
  | 7, 0 => 4 | 7, 1 => 4 | 7, _ => 3
  | _, 0 => 4 | _, 1 => 4 | _, 3 => 4 | _, _ => 3

private def costB01 (a b : Fin 9) : ℕ := costB01Nat a.val b.val
private def costL (a b : Fin 9) : ℕ := costLNat a.val b.val

private def minPlusMul (A B : Fin 9 → Fin 9 → ℕ) (a b : Fin 9) : ℕ :=
  List.foldr (fun s acc ↦ min (A a s + B s b) acc) (A a 0 + B 0 b) (List.finRange 9)

private lemma minPlusMul_le_add (A B : Fin 9 → Fin 9 → ℕ) (a s b : Fin 9) :
    minPlusMul A B a b ≤ A a s + B s b := by
  have haux : ∀ l : List (Fin 9), s ∈ l →
      List.foldr (fun t acc ↦ min (A a t + B t b) acc) (A a 0 + B 0 b) l ≤ A a s + B s b := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hl with rfl | htl
      · exact Nat.min_le_left _ _
      · exact (Nat.min_le_right _ _).trans (ih htl)
  exact haux (List.finRange 9) (List.mem_finRange s)

private lemma minPlusMul_add_left (A B : Fin 9 → Fin 9 → ℕ) (c : ℕ) (a b : Fin 9) :
    minPlusMul (fun x y ↦ A x y + c) B a b = minPlusMul A B a b + c := by
  have haux : ∀ l : List (Fin 9),
      List.foldr (fun t acc ↦ min (A a t + c + B t b) acc) (A a 0 + c + B 0 b) l =
        List.foldr (fun t acc ↦ min (A a t + B t b) acc) (A a 0 + B 0 b) l + c := by
    intro l
    induction l with
    | nil => simp only [List.foldr_nil]; omega
    | cons hd tl ih => simp only [List.foldr_cons, ih]; omega
  exact haux (List.finRange 9)

private def chainCost : ℕ → Fin 9 → Fin 9 → ℕ
  | 0 => costB01
  | m + 1 => minPlusMul (chainCost m) costL

private lemma chainCost_six_eq : ∀ a b : Fin 9, chainCost 6 a b = chainCost 4 a b + 4 := by decide

private lemma chainCost_add_two_of_four_le (n : ℕ) :
    ∀ a b : Fin 9, chainCost (n + 6) a b = chainCost (n + 4) a b + 4 := by
  induction n with
  | zero => exact chainCost_six_eq
  | succ n ih =>
    intro a b
    have hfun : chainCost (n + 6) = fun x y ↦ chainCost (n + 4) x y + 4 :=
      funext fun x ↦ funext fun y ↦ ih x y
    change minPlusMul (chainCost (n + 6)) costL a b = minPlusMul (chainCost (n + 4)) costL a b + 4
    rw [hfun, minPlusMul_add_left]

private lemma chainCost_three_diag : ∀ s : Fin 9, 10 ≤ chainCost 3 s s := by decide
private lemma chainCost_five_diag : ∀ s : Fin 9, 14 ≤ chainCost 5 s s := by decide

private lemma le_chainCost_diag_of_odd {i : ℕ} (hi : 3 ≤ i) (hodd : Odd i) (s : Fin 9) :
    2 * i + 4 ≤ chainCost i s s := by
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simpa using chainCost_three_diag s
  | succ m ih =>
    rcases m with _ | m'
    · simpa using chainCost_five_diag s
    · have hstep := chainCost_add_two_of_four_le (2 * m' + 1) s s
      have heq1 : (2 * m' + 1) + 6 = 2 * (m' + 1 + 1 + 1) + 1 := by omega
      have heq2 : (2 * m' + 1) + 4 = 2 * (m' + 1 + 1) + 1 := by omega
      rw [heq1, heq2] at hstep
      omega

private def allBools (p : Bool → Bool) : Bool := p false && p true

private lemma allBools_apply {p : Bool → Bool} (h : allBools p = true) (b : Bool) : p b = true := by
  simp only [allBools, Bool.and_eq_true] at h; cases b; exacts [h.1, h.2]

private def domClauseL (u₁ u₂ v₁ v₂ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) : Bool :=
  (b₀ || u₂ || b₁ || b₃) && (b₁ || b₀ || b₂ || b₆) && (b₂ || u₁ || b₁ || b₄) &&
    (b₃ || b₀ || b₄ || b₅) && (b₄ || b₂ || b₃ || b₇) && (b₅ || v₁ || b₃ || b₆) &&
    (b₆ || b₁ || b₅ || b₇) && (b₇ || v₂ || b₄ || b₆)

private def checkAllL : Bool :=
  allBools fun b₀ ↦ allBools fun b₁ ↦ allBools fun b₂ ↦ allBools fun b₃ ↦
  allBools fun b₄ ↦ allBools fun b₅ ↦ allBools fun b₆ ↦ allBools fun b₇ ↦
    !((b₁ || b₀ || b₂ || b₆) && (b₃ || b₀ || b₄ || b₅) &&
      (b₄ || b₂ || b₃ || b₇) && (b₆ || b₁ || b₅ || b₇)) ||
    allBools fun u₁ ↦ allBools fun u₂ ↦ allBools fun v₁ ↦ allBools fun v₂ ↦
      !((b₀ || u₂ || b₁ || b₃) && (b₂ || u₁ || b₁ || b₄) &&
        (b₅ || v₁ || b₃ || b₆) && (b₇ || v₂ || b₄ || b₆)) ||
      decide (costL (encodeCutState u₁ b₂ u₂ b₀) (encodeCutState b₅ v₁ b₇ v₂) ≤
        boolWeight b₀ + boolWeight b₁ + boolWeight b₂ + boolWeight b₃ +
          boolWeight b₄ + boolWeight b₅ + boolWeight b₆ + boolWeight b₇)

private lemma checkAllL_eq_true : checkAllL = true := by decide

private lemma costL_le_sum (u₁ u₂ v₁ v₂ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool)
    (hdom : domClauseL u₁ u₂ v₁ v₂ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ = true) :
    costL (encodeCutState u₁ b₂ u₂ b₀) (encodeCutState b₅ v₁ b₇ v₂) ≤
      boolWeight b₀ + boolWeight b₁ + boolWeight b₂ + boolWeight b₃ +
        boolWeight b₄ + boolWeight b₅ + boolWeight b₆ + boolWeight b₇ := by
  have h1 := allBools_apply (allBools_apply (allBools_apply (allBools_apply
    (allBools_apply (allBools_apply (allBools_apply (allBools_apply
      checkAllL_eq_true b₀) b₁) b₂) b₃) b₄) b₅) b₆) b₇
  simp only [domClauseL, Bool.and_eq_true] at hdom
  obtain ⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hdom
  simp only [c1, c3, c4, c6, Bool.and_self, Bool.not_true, Bool.false_or] at h1
  have h2 := allBools_apply (allBools_apply (allBools_apply (allBools_apply
    h1 u₁) u₂) v₁) v₂
  simp only [c0, c2, c5, c7, Bool.and_self, Bool.not_true, Bool.false_or] at h2
  exact of_decide_eq_true h2

private def domClauseB01 (u₁ u₂ v₁ v₂ x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : Bool) : Bool :=
  (x₀ || u₂ || x₁ || x₃) && (x₁ || x₀ || x₂ || x₆) && (x₂ || u₁ || x₁ || x₄) &&
    (x₃ || x₀ || x₄ || x₅) && (x₄ || x₂ || x₃ || x₇) && (x₅ || x₃ || x₆ || x₈) &&
    (x₆ || x₁ || x₅ || x₇) && (x₇ || x₄ || x₆ || x₉) && (x₈ || v₁ || x₅ || x₉) &&
    (x₉ || v₂ || x₇ || x₈)

private def checkAllB01 : Bool :=
  allBools fun x₀ ↦ allBools fun x₁ ↦ allBools fun x₂ ↦ allBools fun x₃ ↦
  allBools fun x₄ ↦ allBools fun x₅ ↦ allBools fun x₆ ↦ allBools fun x₇ ↦
  allBools fun x₈ ↦ allBools fun x₉ ↦
    !((x₁ || x₀ || x₂ || x₆) && (x₃ || x₀ || x₄ || x₅) && (x₄ || x₂ || x₃ || x₇) &&
      (x₅ || x₃ || x₆ || x₈) && (x₆ || x₁ || x₅ || x₇) && (x₇ || x₄ || x₆ || x₉)) ||
    allBools fun u₁ ↦ allBools fun u₂ ↦ allBools fun v₁ ↦ allBools fun v₂ ↦
      !((x₀ || u₂ || x₁ || x₃) && (x₂ || u₁ || x₁ || x₄) &&
        (x₈ || v₁ || x₅ || x₉) && (x₉ || v₂ || x₇ || x₈)) ||
      decide (costB01 (encodeCutState u₁ x₂ u₂ x₀) (encodeCutState x₈ v₁ x₉ v₂) ≤
        boolWeight x₀ + boolWeight x₁ + boolWeight x₂ + boolWeight x₃ + boolWeight x₄ +
          boolWeight x₅ + boolWeight x₆ + boolWeight x₇ + boolWeight x₈ + boolWeight x₉)

private lemma checkAllB01_eq_true : checkAllB01 = true := by decide

private lemma costB01_le_sum (u₁ u₂ v₁ v₂ x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : Bool)
    (hdom : domClauseB01 u₁ u₂ v₁ v₂ x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ = true) :
    costB01 (encodeCutState u₁ x₂ u₂ x₀) (encodeCutState x₈ v₁ x₉ v₂) ≤
      boolWeight x₀ + boolWeight x₁ + boolWeight x₂ + boolWeight x₃ + boolWeight x₄ +
        boolWeight x₅ + boolWeight x₆ + boolWeight x₇ + boolWeight x₈ + boolWeight x₉ := by
  have h1 := allBools_apply (allBools_apply (allBools_apply (allBools_apply (allBools_apply
    (allBools_apply (allBools_apply (allBools_apply (allBools_apply (allBools_apply
      checkAllB01_eq_true x₀) x₁) x₂) x₃) x₄) x₅) x₆) x₇) x₈) x₉
  simp only [domClauseB01, Bool.and_eq_true] at hdom
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := hdom
  simp only [c1, c3, c4, c5, c6, c7, Bool.and_self, Bool.not_true, Bool.false_or] at h1
  have h2 := allBools_apply (allBools_apply (allBools_apply (allBools_apply
    h1 u₁) u₂) v₁) v₂
  simp only [c0, c2, c8, c9, Bool.and_self, Bool.not_true, Bool.false_or] at h2
  exact of_decide_eq_true h2

private lemma dom_or4_of_adj_three {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsDominatingSet (S : Set V)) {v n₁ n₂ n₃ : V}
    (hadj : ∀ w : V, G.Adj v w → w = n₁ ∨ w = n₂ ∨ w = n₃) :
    (decide (v ∈ S) || decide (n₁ ∈ S) || decide (n₂ ∈ S) || decide (n₃ ∈ S)) = true := by
  by_cases hv : v ∈ S
  · simp [hv]
  · obtain ⟨w, hwS, hvw⟩ := hS v hv
    have hw' : w ∈ S := hwS
    rcases hadj w hvw with rfl | rfl | rfl <;> simp [hw']

private lemma adj_blanusaBlock01_internal :
    (∀ z : Fin 10, blanusaBlock01.Adj 0 z → z = 1 ∨ z = 3) ∧
    (∀ z : Fin 10, blanusaBlock01.Adj 1 z → z = 0 ∨ z = 2 ∨ z = 6) ∧
    (∀ z : Fin 10, blanusaBlock01.Adj 2 z → z = 1 ∨ z = 4) ∧
    (∀ z : Fin 10, blanusaBlock01.Adj 3 z → z = 0 ∨ z = 4 ∨ z = 5) ∧
    (∀ z : Fin 10, blanusaBlock01.Adj 4 z → z = 2 ∨ z = 3 ∨ z = 7) ∧
    (∀ z : Fin 10, blanusaBlock01.Adj 5 z → z = 3 ∨ z = 6 ∨ z = 8) ∧
    (∀ z : Fin 10, blanusaBlock01.Adj 6 z → z = 1 ∨ z = 5 ∨ z = 7) ∧
    (∀ z : Fin 10, blanusaBlock01.Adj 7 z → z = 4 ∨ z = 6 ∨ z = 9) ∧
    (∀ z : Fin 10, blanusaBlock01.Adj 8 z → z = 5 ∨ z = 9) ∧
    (∀ z : Fin 10, blanusaBlock01.Adj 9 z → z = 7 ∨ z = 8) := by decide

private lemma adj_blanusaBlockL_internal :
    (∀ z : Fin 8, blanusaBlockL.Adj 0 z → z = 1 ∨ z = 3) ∧
    (∀ z : Fin 8, blanusaBlockL.Adj 1 z → z = 0 ∨ z = 2 ∨ z = 6) ∧
    (∀ z : Fin 8, blanusaBlockL.Adj 2 z → z = 1 ∨ z = 4) ∧
    (∀ z : Fin 8, blanusaBlockL.Adj 3 z → z = 0 ∨ z = 4 ∨ z = 5) ∧
    (∀ z : Fin 8, blanusaBlockL.Adj 4 z → z = 2 ∨ z = 3 ∨ z = 7) ∧
    (∀ z : Fin 8, blanusaBlockL.Adj 5 z → z = 3 ∨ z = 6) ∧
    (∀ z : Fin 8, blanusaBlockL.Adj 6 z → z = 1 ∨ z = 5 ∨ z = 7) ∧
    (∀ z : Fin 8, blanusaBlockL.Adj 7 z → z = 4 ∨ z = 6) := by decide

private lemma sum_fin_ten (g : Fin 10 → ℕ) :
    ∑ x : Fin 10, g x = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
  change g 0 + (g 1 + (g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9)) = _
  omega

private lemma sharp_dominationNumber_blanusaSnark_odd {i : ℕ} (hi : 3 ≤ i) (hodd : Odd i) :
    2 * i + 4 ≤ (blanusaSnark 1 i).dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := (blanusaSnark 1 i).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  let memB (v : BlanusaVert i) : Bool := decide (v ∈ S)
  let first : Fin i := ⟨0, by omega⟩
  let last : Fin i := ⟨i - 1, by omega⟩
  let cutAt (q : ℕ) (hq : q ≤ i) : Fin 9 :=
    if hq0 : q = 0 then
      encodeCutState (memB (Sum.inl 8)) (memB (Sum.inr (first, 2)))
        (memB (Sum.inl 9)) (memB (Sum.inr (first, 0)))
    else if hqi : q = i then
      encodeCutState (memB (Sum.inr (last, 5))) (memB (Sum.inl 2))
        (memB (Sum.inr (last, 7))) (memB (Sum.inl 0))
    else
      encodeCutState (memB (Sum.inr (⟨q - 1, by omega⟩, 5))) (memB (Sum.inr (⟨q, by omega⟩, 2)))
        (memB (Sum.inr (⟨q - 1, by omega⟩, 7))) (memB (Sum.inr (⟨q, by omega⟩, 0)))
  have hb01 := adj_blanusaBlock01_internal
  have hdom_B01 : domClauseB01 (memB (Sum.inr (last, 5))) (memB (Sum.inr (last, 7)))
      (memB (Sum.inr (first, 2))) (memB (Sum.inr (first, 0)))
      (memB (Sum.inl 0)) (memB (Sum.inl 1)) (memB (Sum.inl 2)) (memB (Sum.inl 3))
      (memB (Sum.inl 4)) (memB (Sum.inl 5)) (memB (Sum.inl 6)) (memB (Sum.inl 7))
      (memB (Sum.inl 8)) (memB (Sum.inl 9)) = true := by
    have c0 : (memB (Sum.inl 0) || memB (Sum.inr (last, 7)) ||
        memB (Sum.inl 1) || memB (Sum.inl 3)) = true :=
      dom_or4_of_adj_three hS fun w hw ↦ by
        rcases w with z | ⟨j, y⟩
        · exact (hb01.1 z hw).elim (.inr ∘ .inl ∘ congrArg Sum.inl)
            (.inr ∘ .inr ∘ congrArg Sum.inl)
        · rw [blanusaSnark_adj_inl_inr, blanusaA_def, blanusaB_def, blanusaC_def, blanusaD_def,
            blanusaZ_def] at hw
          rcases hw with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨hj1, ⟨_, rfl⟩ | ⟨h1, _⟩⟩
          exacts [absurd h1 (by decide), absurd h1 (by decide),
            .inl (congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp [last]; omega)) rfl)),
            absurd h1 (by decide)]
    have c2 : (memB (Sum.inl 2) || memB (Sum.inr (last, 5)) ||
        memB (Sum.inl 1) || memB (Sum.inl 4)) = true :=
      dom_or4_of_adj_three hS fun w hw ↦ by
        rcases w with z | ⟨j, y⟩
        · exact (hb01.2.2.1 z hw).elim (.inr ∘ .inl ∘ congrArg Sum.inl)
            (.inr ∘ .inr ∘ congrArg Sum.inl)
        · rw [blanusaSnark_adj_inl_inr, blanusaA_def, blanusaB_def, blanusaC_def, blanusaD_def,
            blanusaW_def] at hw
          rcases hw with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨hj1, ⟨h1, _⟩ | ⟨_, rfl⟩⟩
          exacts [absurd h1 (by decide), absurd h1 (by decide), absurd h1 (by decide),
            .inl (congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp [last]; omega)) rfl))]
    have c8 : (memB (Sum.inl 8) || memB (Sum.inr (first, 2)) ||
        memB (Sum.inl 5) || memB (Sum.inl 9)) = true :=
      dom_or4_of_adj_three hS fun w hw ↦ by
        rcases w with z | ⟨j, y⟩
        · exact (hb01.2.2.2.2.2.2.2.2.1 z hw).elim (.inr ∘ .inl ∘ congrArg Sum.inl)
            (.inr ∘ .inr ∘ congrArg Sum.inl)
        · rw [blanusaSnark_adj_inl_inr, blanusaA_def, blanusaB_def, blanusaC_def, blanusaD_def,
            blanusaY_def] at hw
          rcases hw with ⟨hj0, ⟨_, rfl⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          exacts [.inl (congrArg Sum.inr (Prod.ext (Fin.ext hj0) rfl)), absurd h1 (by decide),
            absurd h1 (by decide), absurd h1 (by decide)]
    have c9 : (memB (Sum.inl 9) || memB (Sum.inr (first, 0)) ||
        memB (Sum.inl 7) || memB (Sum.inl 8)) = true :=
      dom_or4_of_adj_three hS fun w hw ↦ by
        rcases w with z | ⟨j, y⟩
        · exact (hb01.2.2.2.2.2.2.2.2.2 z hw).elim (.inr ∘ .inl ∘ congrArg Sum.inl)
            (.inr ∘ .inr ∘ congrArg Sum.inl)
        · rw [blanusaSnark_adj_inl_inr, blanusaA_def, blanusaB_def, blanusaC_def, blanusaD_def,
            blanusaX_def] at hw
          rcases hw with ⟨hj0, ⟨h1, _⟩ | ⟨_, rfl⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          exacts [absurd h1 (by decide), .inl (congrArg Sum.inr (Prod.ext (Fin.ext hj0) rfl)),
            absurd h1 (by decide), absurd h1 (by decide)]
    have cint : ∀ x : Fin 10, x ∉ ({0, 2, 8, 9} : Finset (Fin 10)) →
        ∀ w : BlanusaVert i, (blanusaSnark 1 i).Adj (Sum.inl x) w →
          ∃ z : Fin 10, blanusaBlock01.Adj x z ∧ w = Sum.inl z := by
      intro x hx w hw
      rcases w with z | ⟨j, y⟩
      · exact ⟨z, hw, rfl⟩
      · rw [blanusaSnark_adj_inl_inr, blanusaA_def, blanusaB_def, blanusaC_def, blanusaD_def] at hw
        rcases hw with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
          exact absurd (by decide) hx
    have c1 : (memB (Sum.inl 1) || memB (Sum.inl 0) || memB (Sum.inl 2) ||
        memB (Sum.inl 6)) = true := dom_or4_of_adj_three hS fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := cint 1 (by decide) w hw
      rcases hb01.2.1 z hz with rfl | rfl | rfl <;> simp
    have c3 : (memB (Sum.inl 3) || memB (Sum.inl 0) || memB (Sum.inl 4) ||
        memB (Sum.inl 5)) = true := dom_or4_of_adj_three hS fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := cint 3 (by decide) w hw
      rcases hb01.2.2.2.1 z hz with rfl | rfl | rfl <;> simp
    have c4 : (memB (Sum.inl 4) || memB (Sum.inl 2) || memB (Sum.inl 3) ||
        memB (Sum.inl 7)) = true := dom_or4_of_adj_three hS fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := cint 4 (by decide) w hw
      rcases hb01.2.2.2.2.1 z hz with rfl | rfl | rfl <;> simp
    have c5 : (memB (Sum.inl 5) || memB (Sum.inl 3) || memB (Sum.inl 6) ||
        memB (Sum.inl 8)) = true := dom_or4_of_adj_three hS fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := cint 5 (by decide) w hw
      rcases hb01.2.2.2.2.2.1 z hz with rfl | rfl | rfl <;> simp
    have c6 : (memB (Sum.inl 6) || memB (Sum.inl 1) || memB (Sum.inl 5) ||
        memB (Sum.inl 7)) = true := dom_or4_of_adj_three hS fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := cint 6 (by decide) w hw
      rcases hb01.2.2.2.2.2.2.1 z hz with rfl | rfl | rfl <;> simp
    have c7 : (memB (Sum.inl 7) || memB (Sum.inl 4) || memB (Sum.inl 6) ||
        memB (Sum.inl 9)) = true := dom_or4_of_adj_three hS fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := cint 7 (by decide) w hw
      rcases hb01.2.2.2.2.2.2.2.1 z hz with rfl | rfl | rfl <;> simp
    simp [domClauseB01, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
  have hbase_B01 : costB01 (cutAt i le_rfl) (cutAt 0 (Nat.zero_le i)) ≤
      ∑ x : Fin 10, boolWeight (memB (Sum.inl x)) := by
    have hi_ne0 : i ≠ 0 := by omega
    have hcut_i : cutAt i le_rfl = encodeCutState (memB (Sum.inr (last, 5))) (memB (Sum.inl 2))
        (memB (Sum.inr (last, 7))) (memB (Sum.inl 0)) := by simp [cutAt, hi_ne0]
    have hcut_0 : cutAt 0 (Nat.zero_le i) = encodeCutState (memB (Sum.inl 8))
        (memB (Sum.inr (first, 2))) (memB (Sum.inl 9)) (memB (Sum.inr (first, 0))) := by
      simp [cutAt]
    rw [hcut_i, hcut_0, sum_fin_ten]
    exact costB01_le_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdom_B01
  have hbL := adj_blanusaBlockL_internal
  have hstep_L : ∀ m : ℕ, (hm : m + 1 ≤ i) →
      costL (cutAt m (by omega)) (cutAt (m + 1) hm) ≤
        ∑ y : Fin 8, boolWeight (memB (Sum.inr (⟨m, hm⟩, y))) := by
    intro m hm
    let j : Fin i := ⟨m, hm⟩
    let prevW : BlanusaVert i := if h : m = 0 then Sum.inl 8 else Sum.inr (⟨m - 1, by omega⟩, 5)
    let prevZ : BlanusaVert i := if h : m = 0 then Sum.inl 9 else Sum.inr (⟨m - 1, by omega⟩, 7)
    let nextY : BlanusaVert i := if h : m + 1 = i then Sum.inl 2 else Sum.inr (⟨m + 1, by omega⟩, 2)
    let nextX : BlanusaVert i := if h : m + 1 = i then Sum.inl 0 else Sum.inr (⟨m + 1, by omega⟩, 0)
    have hcut_left : cutAt m (by omega) = encodeCutState (memB prevW) (memB (Sum.inr (j, 2)))
        (memB prevZ) (memB (Sum.inr (j, 0))) := by
      by_cases hm0 : m = 0
      · subst hm0; rfl
      · have hm_ne_i : m ≠ i := by omega
        dsimp only [cutAt, prevW, prevZ, j]; simp only [hm0, hm_ne_i, ↓reduceDIte]
    have hcut_right : cutAt (m + 1) hm = encodeCutState (memB (Sum.inr (j, 5))) (memB nextY)
        (memB (Sum.inr (j, 7))) (memB nextX) := by
      by_cases hmi : m + 1 = i
      · have hi_ne0 : i ≠ 0 := by omega
        have hj_last : j = last := Fin.ext (by change m = i - 1; omega)
        dsimp only [cutAt, nextY, nextX]; simp only [hmi, hi_ne0, ↓reduceDIte, hj_last]
      · have hm1_ne0 : m + 1 ≠ 0 := by omega
        have hj_sub : (⟨m + 1 - 1, by omega⟩ : Fin i) = j :=
          Fin.ext (by change m + 1 - 1 = m; omega)
        dsimp only [cutAt, nextY, nextX]; simp only [hm1_ne0, hmi, ↓reduceDIte, hj_sub]
    have hdom_L : domClauseL (memB prevW) (memB prevZ) (memB nextY) (memB nextX)
        (memB (Sum.inr (j, 0))) (memB (Sum.inr (j, 1))) (memB (Sum.inr (j, 2)))
        (memB (Sum.inr (j, 3))) (memB (Sum.inr (j, 4))) (memB (Sum.inr (j, 5)))
        (memB (Sum.inr (j, 6))) (memB (Sum.inr (j, 7))) = true := by
      have l0 : (memB (Sum.inr (j, 0)) || memB prevZ ||
          memB (Sum.inr (j, 1)) || memB (Sum.inr (j, 3))) = true :=
        dom_or4_of_adj_three hS fun w hw ↦ by
          rcases w with x | ⟨j', z⟩
          · rw [blanusaSnark_adj_inr_inl, blanusaA_def, blanusaB_def, blanusaC_def, blanusaD_def,
              blanusaX_def, blanusaY_def, blanusaW_def, blanusaZ_def] at hw
            rcases hw with ⟨hm0, ⟨_, h1⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
            exacts [absurd h1 (by decide), .inl (by have hm0' : m = 0 := hm0; simp [prevZ, hm0']),
              absurd h1 (by decide), absurd h1 (by decide)]
          · rw [blanusaSnark_adj_inr_inr, blanusaX_def, blanusaY_def, blanusaW_def,
              blanusaZ_def] at hw
            rcases hw with ⟨rfl, hL⟩ | ⟨_, ⟨h2, _⟩ | ⟨h2, _⟩⟩ | ⟨h1, ⟨_, h2⟩ | ⟨rfl, _⟩⟩
            · exact (hbL.1 z hL).elim
                (fun h ↦ .inr (.inl (congrArg (fun u ↦ Sum.inr (j, u)) h)))
                (fun h ↦ .inr (.inr (congrArg (fun u ↦ Sum.inr (j, u)) h)))
            · exact absurd h2 (by decide)
            · exact absurd h2 (by decide)
            · exact absurd h2 (by decide)
            · have hm0 : m ≠ 0 := by dsimp [j] at h1; omega
              have hj' : j' = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp [j] at h1 ⊢; omega)
              exact .inl (by simp [prevZ, hm0, hj'])
      have l2 : (memB (Sum.inr (j, 2)) || memB prevW ||
          memB (Sum.inr (j, 1)) || memB (Sum.inr (j, 4))) = true :=
        dom_or4_of_adj_three hS fun w hw ↦ by
          rcases w with x | ⟨j', z⟩
          · rw [blanusaSnark_adj_inr_inl, blanusaA_def, blanusaB_def, blanusaC_def, blanusaD_def,
              blanusaX_def, blanusaY_def, blanusaW_def, blanusaZ_def] at hw
            rcases hw with ⟨hm0, ⟨rfl, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
            exacts [.inl (by have hm0' : m = 0 := hm0; simp [prevW, hm0']), absurd h1 (by decide),
              absurd h1 (by decide), absurd h1 (by decide)]
          · rw [blanusaSnark_adj_inr_inr, blanusaX_def, blanusaY_def, blanusaW_def,
              blanusaZ_def] at hw
            rcases hw with ⟨rfl, hL⟩ | ⟨_, ⟨h2, _⟩ | ⟨h2, _⟩⟩ | ⟨h1, ⟨rfl, _⟩ | ⟨_, h2⟩⟩
            · exact (hbL.2.2.1 z hL).elim
                (fun h ↦ .inr (.inl (congrArg (fun u ↦ Sum.inr (j, u)) h)))
                (fun h ↦ .inr (.inr (congrArg (fun u ↦ Sum.inr (j, u)) h)))
            · exact absurd h2 (by decide)
            · exact absurd h2 (by decide)
            · have hm0 : m ≠ 0 := by dsimp [j] at h1; omega
              have hj' : j' = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp [j] at h1 ⊢; omega)
              exact .inl (by simp [prevW, hm0, hj'])
            · exact absurd h2 (by decide)
      have l5 : (memB (Sum.inr (j, 5)) || memB nextY ||
          memB (Sum.inr (j, 3)) || memB (Sum.inr (j, 6))) = true :=
        dom_or4_of_adj_three hS fun w hw ↦ by
          rcases w with x | ⟨j', z⟩
          · rw [blanusaSnark_adj_inr_inl, blanusaA_def, blanusaB_def, blanusaC_def, blanusaD_def,
              blanusaX_def, blanusaY_def, blanusaW_def, blanusaZ_def] at hw
            rcases hw with ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩ | ⟨hmi, ⟨_, h1⟩ | ⟨rfl, _⟩⟩
            exacts [absurd h1 (by decide), absurd h1 (by decide), absurd h1 (by decide),
              .inl (by have hmi' : m + 1 = i := hmi; simp [nextY, hmi'])]
          · have := j'.isLt
            rw [blanusaSnark_adj_inr_inr, blanusaX_def, blanusaY_def, blanusaW_def,
              blanusaZ_def] at hw
            rcases hw with ⟨rfl, hL⟩ | ⟨h1, ⟨_, rfl⟩ | ⟨h2, _⟩⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
            · exact (hbL.2.2.2.2.2.1 z hL).elim
                (fun h ↦ .inr (.inl (congrArg (fun u ↦ Sum.inr (j, u)) h)))
                (fun h ↦ .inr (.inr (congrArg (fun u ↦ Sum.inr (j, u)) h)))
            · have hmi : m + 1 ≠ i := by dsimp [j] at h1; omega
              have hj' : j' = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp [j] at h1 ⊢; omega)
              exact .inl (by simp [nextY, hmi, hj'])
            all_goals exact absurd h2 (by decide)
      have l7 : (memB (Sum.inr (j, 7)) || memB nextX ||
          memB (Sum.inr (j, 4)) || memB (Sum.inr (j, 6))) = true :=
        dom_or4_of_adj_three hS fun w hw ↦ by
          rcases w with x | ⟨j', z⟩
          · rw [blanusaSnark_adj_inr_inl, blanusaA_def, blanusaB_def, blanusaC_def, blanusaD_def,
              blanusaX_def, blanusaY_def, blanusaW_def, blanusaZ_def] at hw
            rcases hw with ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩ | ⟨hmi, ⟨rfl, _⟩ | ⟨_, h1⟩⟩
            exacts [absurd h1 (by decide), absurd h1 (by decide),
              .inl (by have hmi' : m + 1 = i := hmi; simp [nextX, hmi']), absurd h1 (by decide)]
          · have := j'.isLt
            rw [blanusaSnark_adj_inr_inr, blanusaX_def, blanusaY_def, blanusaW_def,
              blanusaZ_def] at hw
            rcases hw with ⟨rfl, hL⟩ | ⟨h1, ⟨h2, _⟩ | ⟨_, rfl⟩⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
            · exact (hbL.2.2.2.2.2.2.2 z hL).elim
                (fun h ↦ .inr (.inl (congrArg (fun u ↦ Sum.inr (j, u)) h)))
                (fun h ↦ .inr (.inr (congrArg (fun u ↦ Sum.inr (j, u)) h)))
            · exact absurd h2 (by decide)
            · have hmi : m + 1 ≠ i := by dsimp [j] at h1; omega
              have hj' : j' = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp [j] at h1 ⊢; omega)
              exact .inl (by simp [nextX, hmi, hj'])
            all_goals exact absurd h2 (by decide)
      have lint : ∀ y : Fin 8, y ∉ ({0, 2, 5, 7} : Finset (Fin 8)) →
          ∀ w : BlanusaVert i, (blanusaSnark 1 i).Adj (Sum.inr (j, y)) w →
            ∃ z : Fin 8, blanusaBlockL.Adj y z ∧ w = Sum.inr (j, z) := by
        intro y hy w hw
        rcases w with x | ⟨j', z⟩
        · rw [blanusaSnark_adj_inr_inl, blanusaX_def, blanusaY_def, blanusaW_def,
            blanusaZ_def] at hw
          rcases hw with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
            exact absurd (by decide) hy
        · rw [blanusaSnark_adj_inr_inr, blanusaX_def, blanusaY_def, blanusaW_def,
            blanusaZ_def] at hw
          rcases hw with ⟨rfl, hL⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
          · exact ⟨z, hL, rfl⟩
          all_goals exact absurd (by decide) hy
      have l1 : (memB (Sum.inr (j, 1)) || memB (Sum.inr (j, 0)) || memB (Sum.inr (j, 2)) ||
          memB (Sum.inr (j, 6))) = true := dom_or4_of_adj_three hS fun w hw ↦ by
        obtain ⟨z, hz, rfl⟩ := lint 1 (by decide) w hw
        rcases hbL.2.1 z hz with rfl | rfl | rfl <;> simp
      have l3 : (memB (Sum.inr (j, 3)) || memB (Sum.inr (j, 0)) || memB (Sum.inr (j, 4)) ||
          memB (Sum.inr (j, 5))) = true := dom_or4_of_adj_three hS fun w hw ↦ by
        obtain ⟨z, hz, rfl⟩ := lint 3 (by decide) w hw
        rcases hbL.2.2.2.1 z hz with rfl | rfl | rfl <;> simp
      have l4 : (memB (Sum.inr (j, 4)) || memB (Sum.inr (j, 2)) || memB (Sum.inr (j, 3)) ||
          memB (Sum.inr (j, 7))) = true := dom_or4_of_adj_three hS fun w hw ↦ by
        obtain ⟨z, hz, rfl⟩ := lint 4 (by decide) w hw
        rcases hbL.2.2.2.2.1 z hz with rfl | rfl | rfl <;> simp
      have l6 : (memB (Sum.inr (j, 6)) || memB (Sum.inr (j, 1)) || memB (Sum.inr (j, 5)) ||
          memB (Sum.inr (j, 7))) = true := dom_or4_of_adj_three hS fun w hw ↦ by
        obtain ⟨z, hz, rfl⟩ := lint 6 (by decide) w hw
        rcases hbL.2.2.2.2.2.2.1 z hz with rfl | rfl | rfl <;> simp
      simp [domClauseL, l0, l1, l2, l3, l4, l5, l6, l7]
    rw [hcut_left, hcut_right, Fin.sum_univ_eight]
    exact costL_le_sum _ _ _ _ _ _ _ _ _ _ _ _ hdom_L
  let gNat (q : ℕ) : ℕ :=
    if hq : q < i then ∑ y : Fin 8, boolWeight (memB (Sum.inr (⟨q, hq⟩, y))) else 0
  have hchain : ∀ m : ℕ, (hm : m ≤ i) →
      chainCost m (cutAt i le_rfl) (cutAt m hm) ≤
        (∑ x : Fin 10, boolWeight (memB (Sum.inl x))) + ∑ q ∈ Finset.range m, gNat q := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [Finset.range_zero, Finset.sum_empty, add_zero]
      exact hbase_B01
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep_L m hm
      have h3 := minPlusMul_le_add (chainCost m) costL (cutAt i le_rfl)
        (cutAt m (by omega)) (cutAt (m + 1) hm)
      have hg_m : gNat m = ∑ y : Fin 8, boolWeight (memB (Sum.inr (⟨m, hm⟩, y))) := by
        dsimp only [gNat]
        simp only [show m < i from hm, ↓reduceDIte]
      rw [Finset.sum_range_succ, hg_m]
      change minPlusMul (chainCost m) costL (cutAt i le_rfl) (cutAt (m + 1) hm) ≤ _
      omega
  have htot := hchain i le_rfl
  have hsum_card :
      (∑ x : Fin 10, boolWeight (memB (Sum.inl x))) + (∑ q ∈ Finset.range i, gNat q) = S.card := by
    have hrange : (∑ q ∈ Finset.range i, gNat q) =
        ∑ j : Fin i, ∑ y : Fin 8, boolWeight (memB (Sum.inr (j, y))) := by
      rw [← Fin.sum_univ_eq_sum_range gNat i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [gNat]
      simp only [j.isLt, ↓reduceDIte]
    have hcard_eq : ∑ v : BlanusaVert i, boolWeight (memB v) = S.card := by
      have hmem_nat : ∀ v : BlanusaVert i, boolWeight (memB v) = if v ∈ S then 1 else 0 :=
        fun v ↦ by by_cases hv : v ∈ S <;> simp [boolWeight, memB, hv]
      simp only [hmem_nat, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_eq_sum_ones]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hcard_eq
    rw [hrange]
    exact hcard_eq
  exact (le_chainCost_diag_of_odd hi hodd (cutAt i le_rfl)).trans (htot.trans_eq hsum_card)

private lemma card_le_four_mul_dominationNumber_of_isRegularOfDegree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) :
    Fintype.card V ≤ 4 * G.dominationNumber := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have huniv := (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S).mp hS
  have hc := Finset.card_biUnion_le (s := S) (t := G.closedNeighborFinset)
  rw [← G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset, huniv, Finset.card_univ] at hc
  have h4 (u : V) : (G.closedNeighborFinset u).card = 4 := by
    rw [G.closedNeighborFinset_def u,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      G.card_neighborFinset_eq_degree u, hreg u]
  rw [Finset.sum_congr rfl fun u _ ↦ h4 u, Finset.sum_const, smul_eq_mul, mul_comm, hcard] at hc
  exact hc

private lemma indepDomNum_blanusaSnark_le {t i : ℕ} (ht : t = 1 ∨ t = 2) (hi : 1 ≤ i) :
    (blanusaSnark t i).indepDominationNumber ≤
      if t = 1 ∧ 3 ≤ i ∧ Odd i then 2 * i + 4 else 2 * i + 3 := by
  let k := 2 * i + 5
  have hk1 : 1 ≤ k := by omega
  have hmul := mul_indepDomNum_le_indepKRomanDomNum (blanusaSnark t i) hk1
  have hup := indepKRomanDomNum_blanusaSnark_le ht hi k
  by_cases hcond : t = 1 ∧ 3 ≤ i ∧ Odd i
  · rw [ite_of_pos hcond] at hup ⊢
    dsimp only [k] at hmul hup
    nlinarith
  · rw [ite_of_neg hcond] at hup ⊢
    dsimp only [k] at hmul hup
    nlinarith

private lemma le_dominationNumber_blanusaSnark {t i : ℕ} (ht : t = 1 ∨ t = 2) (hi : 1 ≤ i) :
    (if t = 1 ∧ 3 ≤ i ∧ Odd i then 2 * i + 4 else 2 * i + 3) ≤
      (blanusaSnark t i).dominationNumber := by
  by_cases hcond : t = 1 ∧ 3 ≤ i ∧ Odd i
  · rw [ite_of_pos hcond]
    rcases hcond with ⟨rfl, hi3, hodd⟩
    exact sharp_dominationNumber_blanusaSnark_odd hi3 hodd
  · rw [ite_of_neg hcond]
    have h4 := card_le_four_mul_dominationNumber_of_isRegularOfDegree_three
      (isRegularOfDegree_blanusaSnark ht hi)
    rw [card_blanusaVert] at h4
    omega

/-- Exact domination number of the generalized Blanuša snark $B_i^t$: for `t ∈ {1, 2}` and `1 ≤ i`,
$\gamma(B_i^t) = 2i + 4$ when `t = 1 ∧ 3 ≤ i ∧ Odd i`, and $\gamma(B_i^t) = 2i + 3$ otherwise. -/
theorem dominationNumber_blanusaSnark {t i : ℕ} (ht : t = 1 ∨ t = 2) (hi : 1 ≤ i) :
    (blanusaSnark t i).dominationNumber =
      if t = 1 ∧ 3 ≤ i ∧ Odd i then 2 * i + 4 else 2 * i + 3 :=
  le_antisymm
    ((blanusaSnark t i).dominationNumber_le_indepDominationNumber.trans
      (indepDomNum_blanusaSnark_le ht hi))
    (le_dominationNumber_blanusaSnark ht hi)

/-- Exact independent domination number of the generalized Blanuša snark $B_i^t$: for `t ∈ {1, 2}`
and `1 ≤ i`, $i(B_i^t) = 2i + 4$ when `t = 1 ∧ 3 ≤ i ∧ Odd i`, and $i(B_i^t) = 2i + 3$
otherwise. -/
theorem indepDomNum_blanusaSnark {t i : ℕ} (ht : t = 1 ∨ t = 2) (hi : 1 ≤ i) :
    (blanusaSnark t i).indepDominationNumber =
      if t = 1 ∧ 3 ≤ i ∧ Odd i then 2 * i + 4 else 2 * i + 3 :=
  le_antisymm (indepDomNum_blanusaSnark_le ht hi)
    ((le_dominationNumber_blanusaSnark ht hi).trans
      (blanusaSnark t i).dominationNumber_le_indepDominationNumber)

/-- For `t ∈ {1, 2}` and `1 ≤ i`, the independent domination number and domination number of
$B_i^t$ coincide: $i(B_i^t) = \gamma(B_i^t)$. -/
theorem indepDomNum_eq_dominationNumber_blanusaSnark {t i : ℕ} (ht : t = 1 ∨ t = 2) (hi : 1 ≤ i) :
    (blanusaSnark t i).indepDominationNumber = (blanusaSnark t i).dominationNumber := by
  rw [indepDomNum_blanusaSnark ht hi, dominationNumber_blanusaSnark ht hi]

end DominationNumbers

/-! ### 3. Sharp Lower Bound for Odd $B_i^1$ -/

section OddLowerBound

/-- Lower bound on the independent `[k]`-Roman domination number of $B_i^1$: for `2 ≤ k`, `3 ≤ i`,
and `Odd i`, $(k + 1)(2i + 2) + 2k - 2 \le i_{[kR]}(B_i^1)$. -/
theorem lower_bound_indepKRomanDomNum_blanusaSnark_odd {i k : ℕ} (hk : 2 ≤ k) (hi : 3 ≤ i)
    (hodd : Odd i) :
    (k + 1) * (2 * i + 2) + 2 * k - 2 ≤ indepKRomanDomNum (blanusaSnark 1 i) k := by
  by_contra! hlt
  have hlt' : indepKRomanDomNum (blanusaSnark 1 i) k + 3 ≤ (k + 1) * (2 * i + 2) + 2 * k := by
    omega
  obtain ⟨f, hf⟩ := exists_isMinIndepKRomanDomFn (blanusaSnark 1 i) k
  have hi_dom : (blanusaSnark 1 i).indepDominationNumber = 2 * i + 4 := by
    rw [indepDomNum_blanusaSnark (.inl rfl) (by omega)]
    exact ite_of_pos ⟨rfl, hi, hodd⟩ _ _
  have h18 := add_one_mul_indepDomNum_le_add_card_levelFinset_k (by omega) hf
  rw [hi_dom] at h18
  have hvk_ge5 : 5 ≤ (levelFinset f k).card := by nlinarith
  have h17 := mul_card_levelFinset_k_add_le_of_isRegularOfDegree_three hk
    (isRegularOfDegree_blanusaSnark (.inl rfl) (by omega)) hf
  rw [card_blanusaVert] at h17
  let m := 3 * k - 5
  have hm : m + 5 = 3 * k := by omega
  change m * (levelFinset f k).card + 2 * (k + 1) * (8 * i + 10) ≤
    8 * indepKRomanDomNum (blanusaSnark 1 i) k at h17
  have hmul5 : 5 * m ≤ m * (levelFinset f k).card := by nlinarith
  nlinarith

end OddLowerBound

/-! ### 4. Exact Value and Independent `[k]`-Roman Classification -/

section ExactAndKRoman

private lemma blanusa_not_odd_of_ht {t i : ℕ}
    (ht : t = 2 ∨ (t = 1 ∧ i = 1) ∨ (t = 1 ∧ Even i)) :
    (t = 1 ∨ t = 2) ∧ ¬ (t = 1 ∧ 3 ≤ i ∧ Odd i) := by
  refine ⟨?_, ?_⟩
  · rcases ht with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [.inr rfl, .inl rfl, .inl rfl]
  · rcases ht with rfl | ⟨-, rfl⟩ | ⟨-, heven⟩
    · rintro ⟨h, -⟩; omega
    · rintro ⟨-, h, -⟩; omega
    · rintro ⟨-, -, hodd⟩; exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- Exact independent `[k]`-Roman domination number of $B_i^t$: for `1 ≤ i`, `4 ≤ k`, and
`t = 2 ∨ (t = 1 ∧ i = 1) ∨ (t = 1 ∧ Even i)`, $i_{[kR]}(B_i^t) = (k + 1)(2i + 3)$. -/
theorem indepKRomanDomNum_blanusaSnark_eq {t i k : ℕ} (hi : 1 ≤ i) (hk : 4 ≤ k)
    (ht : t = 2 ∨ (t = 1 ∧ i = 1) ∨ (t = 1 ∧ Even i)) :
    indepKRomanDomNum (blanusaSnark t i) k = (k + 1) * (2 * i + 3) := by
  obtain ⟨ht12, hnot_odd⟩ := blanusa_not_odd_of_ht ht
  have hup : indepKRomanDomNum (blanusaSnark t i) k ≤ (k + 1) * (2 * i + 3) := by
    have h := indepKRomanDomNum_blanusaSnark_le ht12 hi k
    rwa [ite_of_neg hnot_odd] at h
  apply le_antisymm hup
  let G := blanusaSnark t i
  change (k + 1) * (2 * i + 3) ≤ indepKRomanDomNum G k
  by_contra! hlt
  have hreg : G.IsRegularOfDegree 3 := isRegularOfDegree_blanusaSnark ht12 hi
  obtain ⟨f, hf⟩ := exists_isMinIndepKRomanDomFn G k
  have hi_dom : G.indepDominationNumber = 2 * i + 3 := by
    have h := indepDomNum_blanusaSnark ht12 hi
    rwa [ite_of_neg hnot_odd] at h
  have h18 := add_one_mul_indepDomNum_le_add_card_levelFinset_k (by omega) hf
  rw [hi_dom] at h18
  have hvk_ge1 : 1 ≤ (levelFinset f k).card := by omega
  have h17 := mul_card_levelFinset_k_add_le_of_isRegularOfDegree_three (by omega) hreg hf
  have hcardV : Fintype.card (BlanusaVert i) = 8 * i + 10 := card_blanusaVert i
  rw [hcardV] at h17
  let m := 3 * k - 5
  have hm : m + 5 = 3 * k := by omega
  change m * (levelFinset f k).card + 2 * (k + 1) * (8 * i + 10) ≤ 8 * indepKRomanDomNum G k at h17
  have hvk_lt2 : (levelFinset f k).card < 2 := by
    by_contra! hge2
    have hmul2 : 2 * m ≤ m * (levelFinset f k).card := by nlinarith
    nlinarith
  have hvk_eq1 : (levelFinset f k).card = 1 := by omega
  have hact_ge : 2 * i + 3 ≤ (activeFinset f).card := by
    rw [← hi_dom]
    exact G.indepDominationNumber_le_of_isIndepDominatingSet
      (hf.isIndepKRomanDomFn.isIndepDominatingSet_activeFinset (by omega))
  have hact_card := card_activeFinset_eq_add (by omega) hf.isIndepKRomanDomFn
  have hvk1_ge : 2 * i + 2 ≤ (levelFinset f (k + 1)).card := by omega
  have hw := hf.kRomanWeight_eq.symm.trans
    (kRomanWeight_eq_of_isIndepKRomanDomFn (by omega) hf.isIndepKRomanDomFn)
  rw [hvk_eq1, mul_one] at hw
  have hvk1_eq : (levelFinset f (k + 1)).card = 2 * i + 2 := by nlinarith
  let Vₖ₁ : Finset (BlanusaVert i) := levelFinset f (k + 1)
  have hclosed_le : (G.finsetClosedNeighborFinset Vₖ₁).card ≤ 8 * i + 8 := by
    have hc := Finset.card_biUnion_le (s := Vₖ₁) (t := G.closedNeighborFinset)
    rw [← G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset] at hc
    have h4 (u : BlanusaVert i) : (G.closedNeighborFinset u).card = 4 := by
      rw [G.closedNeighborFinset_def u,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
        G.card_neighborFinset_eq_degree u, hreg u]
    rw [Finset.sum_congr rfl fun u _ ↦ h4 u, Finset.sum_const, smul_eq_mul, hvk1_eq] at hc
    omega
  have hunion_lt :
      (G.finsetClosedNeighborFinset Vₖ₁ ∪ levelFinset f k).card <
        (Finset.univ : Finset (BlanusaVert i)).card := by
    have hcu := Finset.card_union_le (G.finsetClosedNeighborFinset Vₖ₁) (levelFinset f k)
    rw [Finset.card_univ, card_blanusaVert]
    omega
  obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  simp only [Finset.mem_union, mem_finsetClosedNeighborFinset, mem_levelFinset, not_or] at hw_not
  obtain ⟨⟨hw_not_succ, hw_no_adj⟩, hw_not_k⟩ := hw_not
  have hw_not_succ' : f w ≠ k + 1 := by simpa [Vₖ₁] using hw_not_succ
  have hfw0 : f w = 0 := by
    rcases apply_eq_zero_or_eq_or_eq_succ_of_isIndepKRomanDomFn hf.isIndepKRomanDomFn w with
        h | h | h
    · exact h
    · exact absurd h hw_not_k
    · exact absurd h hw_not_succ'
  rcases exists_adj_succ_or_two_le_card_inter_levelFinset_k hf.isIndepKRomanDomFn (by omega) hfw0
      with ⟨u, hadj, hfu⟩ | h2
  · exact hw_no_adj ⟨u, mem_levelFinset.mpr hfu, hadj.symm⟩
  · have hle1 : (G.neighborFinset w ∩ levelFinset f k).card ≤ (levelFinset f k).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega

/-- For `1 ≤ i`, `4 ≤ k`, and `t = 2 ∨ (t = 1 ∧ i = 1) ∨ (t = 1 ∧ Even i)`, the generalized
Blanuša snark $B_i^t$ is an independent `[k]`-Roman graph ($i_{[kR]}(B_i^t) = (k + 1) i(B_i^t)$). -/
theorem isIndepKRomanGraph_blanusaSnark {t i k : ℕ} (hi : 1 ≤ i) (hk : 4 ≤ k)
    (ht : t = 2 ∨ (t = 1 ∧ i = 1) ∨ (t = 1 ∧ Even i)) :
    IsIndepKRomanGraph (blanusaSnark t i) k := by
  obtain ⟨ht12, hnot_odd⟩ := blanusa_not_odd_of_ht ht
  rw [isIndepKRomanGraph_iff, indepKRomanDomNum_blanusaSnark_eq hi hk ht,
    indepDomNum_blanusaSnark ht12 hi, ite_of_neg hnot_odd]

end ExactAndKRoman

end Papers.arxiv_2406_11688
