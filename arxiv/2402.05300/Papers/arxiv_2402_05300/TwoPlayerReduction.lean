module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.TwoPlayerDominanceCases
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Two-Player General-$r$ Reduction to $(\text{P-}1, 2, \dots, r)$ (Section III-C and Appendix C)

Formalization of the general-$r$ explicit worst-case utility formula (`main.tex:1138`), the
subset-indexed linear programs $(\text{P-}a_1,\dots,a_r)$ (`main.tex:1140-1147`), Appendix C
Lemmas 15–16, and Lemma 13 reducing general two-player maximin optimization to
$(\text{P-}1,\dots,r)$ in Mevan Wijewardena and Michael J. Neely, *Multi-Player
Resource-Sharing Games with Fair Reward Allocation* (`arXiv:2402.05300v4`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2402_05300.twoPlayerWorstCaseFormula`,
  `Papers.arxiv_2402_05300.worstCaseUtility_two_eq`:
  explicit general-$r$ formula for $f^{\mathrm{worst}}(\vec{p})$ when $m = 2$.
- `Papers.arxiv_2402_05300.twoPlayerLPObj`,
  `Papers.arxiv_2402_05300.twoPlayerLPFeasibleSet`,
  `Papers.arxiv_2402_05300.prefixFinset`,
  `Papers.arxiv_2402_05300.twoPlayerLPObj_eq_worstCaseUtility_of_mem_feasibleSet`,
  `Papers.arxiv_2402_05300.exists_mem_twoPlayerLPFeasibleSet_of_mem_hypersimplex`:
  subset-indexed linear programs $(\text{P-}S)$ and $(\text{P-}1,\dots,r)$ bridge.
- `Papers.arxiv_2402_05300.bad1Set`, `Papers.arxiv_2402_05300.bad2Set`,
  `Papers.arxiv_2402_05300.exists_isMaxOn_twoPlayerLPFeasibleSet_tieBreak`,
  `Papers.arxiv_2402_05300.exists_eq_lp_threshold`,
  `Papers.arxiv_2402_05300.exists_optimal_bad_eq_threshold`,
  `Papers.arxiv_2402_05300.exists_twoPlayerLP1_ge_twoPlayerLP`,
  `Papers.arxiv_2402_05300.exists_twoPlayerLP1_ge_of_strictMono`:
  Appendix C Lemmas 15–16 and Lemma 13 domination by $(\text{P-}1, 2, \dots, r)$.

## Source correspondence

- Section III-C (`\label{subsec:solving_a0b0_non_singleton}`, `main.tex:1136-1154`), Lemma 13.
- Appendix C (`\label{app:a0b0_1}`, `main.tex:1407-1479`), Lemma 15, Lemma 16.

## Source notes

None.
-/

public section

open Set

namespace Papers.arxiv_2402_05300

/-! ### Private Finite-Sum and Two-Coordinate Shift Helpers -/

private theorem sum_le_sum_of_sdiff_le' {α : Type*} {w : α → ℝ} {S T : Finset α}
    (hcard : T.card = S.card) (hdom : ∀ a ∈ S, ∀ b ∈ T, b ∉ S → w b ≤ w a) :
    ∑ x ∈ T, w x ≤ ∑ x ∈ S, w x := by
  classical
  have hsc : (T \ S).card = (S \ T).card := by
    have := Finset.card_inter_add_card_sdiff T S
    have := Finset.card_inter_add_card_sdiff S T; rw [Finset.inter_comm T S] at *; omega
  have hss : ∑ b ∈ T \ S, w b ≤ ∑ a ∈ S \ T, w a := by
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' hne w
      refine (Finset.sum_le_sum fun b hb ↦ hdom a₀ (Finset.mem_sdiff.mp ha₀).1 b
        (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2).trans ?_
      rw [Finset.sum_const, hsc, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a ha ↦ hmin ▸ Finset.inf'_le w ha
    · have hST : S \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hST, Finset.card_eq_zero.mp (by simp [hsc, hST] : (T \ S).card = 0)]
  have hT := Finset.sum_union (f := w) (Finset.disjoint_sdiff_inter T S)
  have hS := Finset.sum_union (f := w) (Finset.disjoint_sdiff_inter S T)
  rw [Finset.sdiff_union_inter, Finset.inter_comm] at hT
  rw [Finset.sdiff_union_inter] at hS; linarith

private noncomputable def shiftTwoCoords {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (δ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ if k = i then p i - δ else if k = j then p j + δ else p k

private theorem shiftTwoCoords_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (δ : ℝ) (k : Fin n) :
    shiftTwoCoords p i j δ k =
      if k = i then p i - δ else if k = j then p j + δ else p k := by rfl

private theorem shiftTwoCoords_mem_hypersimplex {n : ℕ} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n r) {i j : Fin n} (hij : i ≠ j)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδi : δ ≤ p i) (hδj : δ ≤ 1 - p j) :
    shiftTwoCoords p i j δ ∈ hypersimplex n r := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [shiftTwoCoords_apply]; split_ifs
    · exact ⟨by linarith, by linarith [(hp.1 i).2]⟩
    · exact ⟨by linarith [(hp.1 j).1], by linarith⟩
    · exact hp.1 k
  · have hterm : ∀ k : Fin n, shiftTwoCoords p i j δ k - p k =
        (if k = j then δ else 0) - (if k = i then δ else 0) := fun k ↦ by
      rw [shiftTwoCoords_apply]
      rcases eq_or_ne k i with rfl | hki
      · simp [hij]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [hki]
        · simp [hki, hkj]
    have hsub : (∑ k : Fin n, shiftTwoCoords p i j δ k) - ∑ k : Fin n, p k = 0 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ hterm k,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    linarith [hp.2]

private theorem sum_mem_shiftTwoCoords_mul {n : ℕ} (S : Finset (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) (E : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (δ : ℝ) :
    (∑ k ∈ S, shiftTwoCoords p i j δ k * E k) - ∑ k ∈ S, p k * E k =
      (if j ∈ S then δ * E j else 0) - (if i ∈ S then δ * E i else 0) := by
  have hterm : ∀ k ∈ S, shiftTwoCoords p i j δ k * E k - p k * E k =
      (if k = j then δ * E j else 0) - (if k = i then δ * E i else 0) := fun k _ ↦ by
    rw [shiftTwoCoords_apply]
    rcases eq_or_ne k i with rfl | hki
    · simp [hij]; ring
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hki]; ring
      · simp [hki, hkj]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']

private theorem sum_shiftTwoCoords_mul {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (E : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (δ : ℝ) :
    (∑ k : Fin n, shiftTwoCoords p i j δ k * E k) - ∑ k : Fin n, p k * E k =
      δ * (E j - E i) := by
  have h := sum_mem_shiftTwoCoords_mul Finset.univ p E hij δ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  linarith

/-! ### General-$r$ Explicit $f^{\mathrm{worst}}$ and $(\text{P-}a_1,\dots,a_r)$ Linear Programs -/

/-- Explicit worst-case expected utility formula (`main.tex:1138`) for two players ($m = 2$):
$\sum_{k=1}^n p_k E_k - \frac{1}{2} \sum_{j=1}^r \max_{(j)} \{p_k E_k \mid 1 \le k \le n\}$. -/
noncomputable def twoPlayerWorstCaseFormula {n : ℕ} (r : ℕ) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k : Fin n, p k * E k) -
    (1 / 2 : ℝ) * ∑ j : Fin n with j.1 < r,
      p (Tuple.sortDesc (fun k : Fin n ↦ p k * E k) j) *
        E (Tuple.sortDesc (fun k : Fin n ↦ p k * E k) j)

theorem twoPlayerWorstCaseFormula_def {n : ℕ} (r : ℕ) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    twoPlayerWorstCaseFormula r E p = (∑ k : Fin n, p k * E k) -
      (1 / 2 : ℝ) * ∑ j : Fin n with j.1 < r,
        p (Tuple.sortDesc (fun k : Fin n ↦ p k * E k) j) *
          E (Tuple.sortDesc (fun k : Fin n ↦ p k * E k) j) := by rfl

private theorem card_filter_lt {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < r).card = r := by
  have hbij : Finset.univ.filter (fun j : Fin n ↦ j.1 < r) =
      (Finset.range r).attach.image fun j ↦ ⟨j.1, by
        have := Finset.mem_range.mp j.2; omega⟩ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨k.1, h, rfl⟩, fun ⟨a, ha, h⟩ ↦ by omega⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private theorem expectedUtility_two_eq {n r : ℕ} (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    {x : Fin n → ℕ} (hx : x ∈ actionSet n 1 r) :
    expectedUtility E p x =
      (∑ k : Fin n, p k * E k) - (1 / 2 : ℝ) * ∑ k : Fin n, (x k : ℝ) * (p k * E k) := by
  rw [expectedUtility_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hxk : x k = 0 ∨ x k = 1 := by have := hx.1 k; omega
  rcases hxk with h0 | h1
  · simp [h0]; ring
  · simp [h1]; ring

/-- Exact identity between `worstCaseUtility 2 r E p` and `twoPlayerWorstCaseFormula r E p`
(`main.tex:1138`) for all $r \le n$ and $\vec{p} \in \mathbb{R}^n$. -/
theorem worstCaseUtility_two_eq {n r : ℕ} (hr : r ≤ n) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    worstCaseUtility 2 r E p = twoPlayerWorstCaseFormula r E p := by
  let w : Fin n → ℝ := fun k ↦ p k * E k
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc w
  let A : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < r
  let xStar : Fin n → ℕ := fun k ↦ if (σ.symm k).1 < r then 1 else 0
  have hxStar : xStar ∈ actionSet n 1 r := by
    refine ⟨fun k ↦ by dsimp only [xStar]; split_ifs <;> omega, ?_⟩
    rw [← Equiv.sum_comp σ]; dsimp only [xStar]
    simp only [Equiv.symm_apply_apply, Finset.sum_boole, Nat.cast_id]
    rw [one_mul]; exact card_filter_lt hr
  have hxStar_sum : ∑ k : Fin n, (xStar k : ℝ) * w k = ∑ j ∈ A, w (σ j) := by
    rw [← Equiv.sum_comp σ]; dsimp only [xStar, A]
    simp_rw [Equiv.symm_apply_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine le_antisymm ?_ ?_
  · have hle := worstCaseUtility_le_expectedUtility (m := 2) E p hxStar
    rw [expectedUtility_two_eq E p hxStar, hxStar_sum] at hle
    simpa [twoPlayerWorstCaseFormula_def, w, σ, A] using hle
  · rw [le_worstCaseUtility_iff (by omega) hr E p _]; intro x hx
    rw [expectedUtility_two_eq E p hx]
    let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ x (σ j) = 1
    have hBx : ∑ k : Fin n, (x k : ℝ) * w k = ∑ j ∈ B, w (σ j) := by
      rw [← Equiv.sum_comp σ]
      have hterm : ∀ j : Fin n, (x (σ j) : ℝ) * w (σ j) = if x (σ j) = 1 then w (σ j) else 0 :=
        fun j ↦ by
          have hxj : x (σ j) = 0 ∨ x (σ j) = 1 := by have := hx.1 (σ j); omega
          rcases hxj with h0 | h1
          · simp [h0]
          · simp [h1]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]; rfl
    have hB_card : B.card = r := by
      have hsum_B : B.card = ∑ j : Fin n, x (σ j) := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hxj : x (σ j) = 0 ∨ x (σ j) = 1 := by have := hx.1 (σ j); omega
        rcases hxj with h0 | h1
        · simp [h0]
        · simp [h1]
      have hx_sum : ∑ k : Fin n, x k = r := by simpa using hx.2
      rw [hsum_B, Equiv.sum_comp σ, hx_sum]
    have hdom : ∑ j ∈ B, w (σ j) ≤ ∑ j ∈ A, w (σ j) :=
      sum_le_sum_of_sdiff_le' (hB_card.trans (card_filter_lt hr).symm) fun a ha b _ hbA ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hbA
        have hle := Tuple.antitone_sortDesc (fun k ↦ p k * E k)
          (show a ≤ b by change a.1 ≤ b.1; omega)
        simpa [w, σ, Function.comp_apply] using hle
    rw [hBx, twoPlayerWorstCaseFormula_def]; dsimp only [w, σ, A] at *; linarith

/-- Objective function $\sum_{j=1}^n q_j E_j - \frac{1}{2} \sum_{j \in S} q_j E_j$ of the
subset-indexed linear program $(\text{P-}S)$ (`main.tex:1141`). -/
noncomputable def twoPlayerLPObj {n : ℕ} (S : Finset (Fin n)) (E : Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, q j * E j - (1 / 2 : ℝ) * ∑ j ∈ S, q j * E j

theorem twoPlayerLPObj_def {n : ℕ} (S : Finset (Fin n)) (E : Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    twoPlayerLPObj S E q = ∑ j : Fin n, q j * E j - (1 / 2 : ℝ) * ∑ j ∈ S, q j * E j := by rfl

/-- Feasible set of the subset-indexed linear program $(\text{P-}S)$ (`main.tex:1143-1145`). -/
def twoPlayerLPFeasibleSet {n : ℕ} (S : Finset (Fin n)) (E : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {qγ | qγ.1 ∈ hypersimplex n (S.card : ℝ) ∧
    (∀ j ∈ S, qγ.2 ≤ qγ.1 j * E j) ∧ (∀ t ∉ S, qγ.1 t * E t ≤ qγ.2)}

@[simp]
theorem mem_twoPlayerLPFeasibleSet_iff {n : ℕ} {S : Finset (Fin n)} {E : Fin n → ℝ}
    {qγ : EuclideanSpace ℝ (Fin n) × ℝ} :
    qγ ∈ twoPlayerLPFeasibleSet S E ↔ qγ.1 ∈ hypersimplex n (S.card : ℝ) ∧
      (∀ j ∈ S, qγ.2 ≤ qγ.1 j * E j) ∧ (∀ t ∉ S, qγ.1 t * E t ≤ qγ.2) := by exact Iff.rfl

/-- Canonical prefix index set $\{0, \dots, r - 1\} \subseteq \mathrm{Fin}(n)$ corresponding to
$\{1, \dots, r\}$. -/
def prefixFinset (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ k.1 + 1 ≤ r

@[simp]
theorem mem_prefixFinset_iff {n r : ℕ} {k : Fin n} :
    k ∈ prefixFinset n r ↔ k.1 + 1 ≤ r := by simp [prefixFinset]

theorem card_prefixFinset {n r : ℕ} (hr : r ≤ n) : (prefixFinset n r).card = r := by
  simpa [prefixFinset, Nat.add_one_le_iff] using card_filter_lt hr

theorem twoPlayerLPObj_prefixFinset_eq {n r : ℕ} (E : Fin n → ℝ) :
    twoPlayerLPObj (prefixFinset n r) E = twoPlayerLP1Obj r E := by
  ext q; rw [twoPlayerLPObj_def, twoPlayerLP1Obj_def]; rfl

theorem twoPlayerLPFeasibleSet_prefixFinset_eq {n r : ℕ} (hr : r ≤ n) (E : Fin n → ℝ) :
    twoPlayerLPFeasibleSet (prefixFinset n r) E = twoPlayerLP1FeasibleSet r E := by
  ext ⟨q, γ⟩
  simp only [mem_twoPlayerLPFeasibleSet_iff, mem_twoPlayerLP1FeasibleSet_iff,
    mem_prefixFinset_iff, Nat.not_le, card_prefixFinset hr]

/-- Every feasible point $(\vec{p}, \gamma)$ of $(\text{P-}S)$ with $|S| = r$ satisfies
`twoPlayerLPObj S E p = worstCaseUtility 2 r E p`. -/
theorem twoPlayerLPObj_eq_worstCaseUtility_of_mem_feasibleSet {n r : ℕ} (hr : r ≤ n)
    {S : Finset (Fin n)} (hS : S.card = r) {E : Fin n → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hfeas : (p, γ) ∈ twoPlayerLPFeasibleSet S E) :
    twoPlayerLPObj S E p = worstCaseUtility 2 r E p := by
  let w : Fin n → ℝ := fun k ↦ p k * E k
  let σ := Tuple.sortDesc w
  let T : Finset (Fin n) := (Finset.univ.filter fun j : Fin n ↦ j.1 < r).image σ
  have hT_card : T.card = r := by
    rw [Finset.card_image_of_injective _ σ.injective]; exact card_filter_lt hr
  have hT_sum : ∑ k ∈ T, w k = ∑ j : Fin n with j.1 < r, w (σ j) :=
    Finset.sum_image fun _ _ _ _ h ↦ σ.injective h
  have hS_le_T : ∑ k ∈ S, w k ≤ ∑ k ∈ T, w k :=
    sum_le_sum_of_sdiff_le' (hS.trans hT_card.symm) fun a ha b hb hbT ↦ by
      obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.mp ha
      have hjb : ¬ (σ.symm b).1 < r := fun hlt ↦
        hbT (Finset.mem_image.mpr ⟨σ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Equiv.apply_symm_apply σ b⟩)
      rw [Finset.mem_filter] at hja
      have hle := Tuple.antitone_sortDesc (fun k ↦ p k * E k)
        (show ja ≤ σ.symm b by change ja.1 ≤ _; omega)
      simpa [w, σ, Function.comp_apply, Equiv.apply_symm_apply] using hle
  have hT_le_S : ∑ k ∈ T, w k ≤ ∑ k ∈ S, w k :=
    sum_le_sum_of_sdiff_le' (hT_card.trans hS.symm) fun a ha b hb hbS ↦
      (hfeas.2.2 b hbS).trans (hfeas.2.1 a ha)
  have hST : ∑ k ∈ S, w k = ∑ k ∈ T, w k := le_antisymm hS_le_T hT_le_S
  rw [worstCaseUtility_two_eq hr, twoPlayerWorstCaseFormula_def, twoPlayerLPObj_def, ← hT_sum, hST]

/-- Every $\vec{p} \in \mathcal{I}$ is feasible (with an explicit threshold $\gamma$) for some
problem $(\text{P-}S)$ with $|S| = r$ and objective equal to $f^{\mathrm{worst}}(\vec{p})$. -/
theorem exists_mem_twoPlayerLPFeasibleSet_of_mem_hypersimplex {n r : ℕ} (hr : r ≤ n)
    (E : Fin n → ℝ) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n (r : ℝ)) :
    ∃ S : Finset (Fin n), ∃ γ : ℝ, S.card = r ∧ (p, γ) ∈ twoPlayerLPFeasibleSet S E ∧
      twoPlayerLPObj S E p = worstCaseUtility 2 r E p := by
  let w : Fin n → ℝ := fun k ↦ p k * E k
  let σ := Tuple.sortDesc w
  let S : Finset (Fin n) := (Finset.univ.filter fun j : Fin n ↦ j.1 < r).image σ
  have hS : S.card = r := by
    rw [Finset.card_image_of_injective _ σ.injective]; exact card_filter_lt hr
  have hp_S : p ∈ hypersimplex n (S.card : ℝ) := hS ▸ hp
  by_cases hr0 : r = 0
  · subst hr0
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
    let γ : ℝ := if hn : 0 < n then
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w else 0
    have hfeas : (p, γ) ∈ twoPlayerLPFeasibleSet S E := by
      refine ⟨hp_S, fun j hj ↦ by simp [hS0] at hj, fun t _ ↦ ?_⟩
      dsimp only [γ]; split_ifs with hn
      · exact Finset.le_sup' w (Finset.mem_univ t)
      · exact absurd (Nat.zero_lt_of_lt t.isLt) hn
    exact ⟨S, γ, hS, hfeas, twoPlayerLPObj_eq_worstCaseUtility_of_mem_feasibleSet hr hS hfeas⟩
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    let ir : Fin n := ⟨r - 1, by omega⟩
    let γ : ℝ := w (σ ir)
    have hfeas : (p, γ) ∈ twoPlayerLPFeasibleSet S E := by
      refine ⟨hp_S, fun j hj ↦ ?_, fun t ht ↦ ?_⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_filter] at hk
        have hle := Tuple.antitone_sortDesc (fun k ↦ p k * E k)
          (show k ≤ ir by dsimp [ir]; change k.1 ≤ r - 1; omega)
        simpa [w, σ, γ, Function.comp_apply] using hle
      · have hkt : ¬ (σ.symm t).1 < r := fun hlt ↦ ht (Finset.mem_image.mpr
          ⟨σ.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Equiv.apply_symm_apply σ t⟩)
        have hle := Tuple.antitone_sortDesc (fun k ↦ p k * E k)
          (show ir ≤ σ.symm t by dsimp [ir]; change r - 1 ≤ _; omega)
        simpa [w, σ, γ, Function.comp_apply, Equiv.apply_symm_apply] using hle
    exact ⟨S, γ, hS, hfeas, twoPlayerLPObj_eq_worstCaseUtility_of_mem_feasibleSet hr hS hfeas⟩

/-! ### Appendix C and Lemma 13: Reduction to $(\text{P-}1, 2, \dots, r)$ -/

/-- Set of *bad-1* indices $\mathcal{A}_{\mathrm{bad}} = S \setminus [1:r]$ in Appendix C. -/
def bad1Set (n r : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S \ prefixFinset n r

/-- Set of *bad-2* indices $\mathcal{B}_{\mathrm{bad}} = [1:r] \setminus S$ in Appendix C. -/
def bad2Set (n r : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  prefixFinset n r \ S

theorem mem_bad1Set_iff {n r : ℕ} {S : Finset (Fin n)} {k : Fin n} :
    k ∈ bad1Set n r S ↔ k ∈ S ∧ r < k.1 + 1 := by
  simp only [bad1Set, Finset.mem_sdiff, mem_prefixFinset_iff, Nat.not_le]

theorem mem_bad2Set_iff {n r : ℕ} {S : Finset (Fin n)} {k : Fin n} :
    k ∈ bad2Set n r S ↔ k.1 + 1 ≤ r ∧ k ∉ S := by
  simp [bad2Set]

theorem card_bad1Set_eq_card_bad2Set {n r : ℕ} (hr : r ≤ n) {S : Finset (Fin n)}
    (hS : S.card = r) : (bad1Set n r S).card = (bad2Set n r S).card := by
  have h1 := Finset.card_sdiff_add_card_inter S (prefixFinset n r)
  have h2 := Finset.card_sdiff_add_card_inter (prefixFinset n r) S
  rw [Finset.inter_comm (prefixFinset n r) S] at h2
  rw [hS] at h1
  rw [card_prefixFinset hr] at h2
  have hb1 : bad1Set n r S = S \ prefixFinset n r := rfl
  have hb2 : bad2Set n r S = prefixFinset n r \ S := rfl
  rw [hb1, hb2]; omega

private theorem continuous_twoPlayerLPObj {n : ℕ} (S : Finset (Fin n)) (E : Fin n → ℝ) :
    Continuous (twoPlayerLPObj S E) := by
  have hdef : twoPlayerLPObj S E =
      fun q ↦ ∑ j : Fin n, q j * E j - (1 / 2 : ℝ) * ∑ j ∈ S, q j * E j :=
    funext (twoPlayerLPObj_def S E)
  rw [hdef]
  refine (continuous_finsetSum _ fun j _ ↦
    (PiLp.continuous_apply 2 _ j).mul continuous_const).sub
      (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        (PiLp.continuous_apply 2 _ j).mul continuous_const))

private theorem isCompact_twoPlayerLPFeasibleSet {n : ℕ} {S : Finset (Fin n)}
    (hS_ne : S.Nonempty) (hSc_ne : (Finset.univ \ S).Nonempty) (E : Fin n → ℝ) :
    IsCompact (twoPlayerLPFeasibleSet S E) := by
  let M : ℝ := ∑ k : Fin n, |E k|
  have hsub : twoPlayerLPFeasibleSet S E ⊆ hypersimplex n (S.card : ℝ) ×ˢ Set.Icc (-M) M := by
    rintro ⟨p, γ⟩ ⟨hp, hge, hle⟩
    refine ⟨hp, ?_, ?_⟩
    · obtain ⟨t₀, ht₀⟩ := hSc_ne
      have ht₀' : t₀ ∉ S := (Finset.mem_sdiff.mp ht₀).2
      have h1 : -|E t₀| ≤ p t₀ * E t₀ := by
        rw [neg_le]; calc -(p t₀ * E t₀) ≤ |-(p t₀ * E t₀)| := le_abs_self _
          _ = |p t₀| * |E t₀| := by rw [abs_neg, abs_mul]
          _ ≤ 1 * |E t₀| := mul_le_mul_of_nonneg_right
              (abs_le.mpr ⟨by linarith [(hp.1 t₀).1], (hp.1 t₀).2⟩) (abs_nonneg _)
          _ = |E t₀| := one_mul _
      have h2 : |E t₀| ≤ M :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (E k)) (Finset.mem_univ t₀)
      linarith [hle t₀ ht₀']
    · obtain ⟨j₀, hj₀⟩ := hS_ne
      have h1 : p j₀ * E j₀ ≤ |E j₀| := by
        calc p j₀ * E j₀ ≤ |p j₀ * E j₀| := le_abs_self _
          _ = |p j₀| * |E j₀| := abs_mul _ _
          _ ≤ 1 * |E j₀| := mul_le_mul_of_nonneg_right
              (abs_le.mpr ⟨by linarith [(hp.1 j₀).1], (hp.1 j₀).2⟩) (abs_nonneg _)
          _ = |E j₀| := one_mul _
      have h2 : |E j₀| ≤ M :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (E k)) (Finset.mem_univ j₀)
      linarith [hge j₀ hj₀]
  have hclosed : IsClosed (twoPlayerLPFeasibleSet S E) := by
    have heq : twoPlayerLPFeasibleSet S E =
        {qγ : EuclideanSpace ℝ (Fin n) × ℝ | qγ.1 ∈ hypersimplex n (S.card : ℝ)} ∩
          (⋂ j ∈ S, {qγ : EuclideanSpace ℝ (Fin n) × ℝ | qγ.2 ≤ qγ.1 j * E j}) ∩
          (⋂ t ∈ Finset.univ \ S,
            {qγ : EuclideanSpace ℝ (Fin n) × ℝ | qγ.1 t * E t ≤ qγ.2}) := by
      ext ⟨q, γ⟩
      simp only [mem_twoPlayerLPFeasibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [heq]
    refine (((isClosed_hypersimplex n (S.card : ℝ)).preimage continuous_fst).inter
      (isClosed_biInter fun j _ ↦ isClosed_le continuous_snd
        (((PiLp.continuous_apply 2 _ j).comp continuous_fst).mul continuous_const))).inter
      (isClosed_biInter fun t _ ↦ isClosed_le
        (((PiLp.continuous_apply 2 _ t).comp continuous_fst).mul continuous_const) continuous_snd)
  exact ((isCompact_hypersimplex n (S.card : ℝ)).prod isCompact_Icc).of_isClosed_subset hclosed hsub

private theorem mem_twoPlayerLPFeasibleSet_swap {n : ℕ} {S : Finset (Fin n)} {E : Fin n → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hfeas : (p, γ) ∈ twoPlayerLPFeasibleSet S E)
    {j k : Fin n} (hEjk : E j = E k)
    (hsame : (j ∈ S ∧ k ∈ S) ∨ (j ∉ S ∧ k ∉ S)) :
    let p' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ p (Equiv.swap j k i)
    (p', γ) ∈ twoPlayerLPFeasibleSet S E ∧ twoPlayerLPObj S E p' = twoPlayerLPObj S E p := by
  classical
  dsimp only; set σ := Equiv.swap j k
  set p' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ p (σ i)
  have hE_swap : ∀ i : Fin n, E (σ i) = E i := fun i ↦ by
    dsimp only [σ]; rcases eq_or_ne i j with rfl | hij
    · simpa using hEjk.symm
    · rcases eq_or_ne i k with rfl | hik
      · simpa using hEjk
      · simp [Equiv.swap_apply_of_ne_of_ne hij hik]
  have hmem_iff : ∀ i : Fin n, σ i ∈ S ↔ i ∈ S := fun i ↦ by
    dsimp only [σ]; rcases eq_or_ne i j with rfl | hij
    · rw [Equiv.swap_apply_left]; rcases hsame with ⟨hj, hk⟩ | ⟨hj, hk⟩ <;> simp [hj, hk]
    · rcases eq_or_ne i k with rfl | hik
      · rw [Equiv.swap_apply_right]; rcases hsame with ⟨hj, hk⟩ | ⟨hj, hk⟩ <;> simp [hj, hk]
      · simp [Equiv.swap_apply_of_ne_of_ne hij hik]
  have hp'_mem : p' ∈ hypersimplex n (S.card : ℝ) := by
    refine ⟨fun i ↦ hfeas.1.1 (σ i), ?_⟩
    change (∑ i : Fin n, p (σ i)) = _; rw [Equiv.sum_comp σ, hfeas.1.2]
  have hge' : ∀ i ∈ S, γ ≤ p' i * E i := fun i hi ↦ by
    change γ ≤ p (σ i) * E i; rw [← hE_swap i]
    exact hfeas.2.1 (σ i) ((hmem_iff i).mpr hi)
  have hle' : ∀ t ∉ S, p' t * E t ≤ γ := fun t ht ↦ by
    change p (σ t) * E t ≤ γ; rw [← hE_swap t]
    exact hfeas.2.2 (σ t) (by rwa [hmem_iff t])
  have hobj : twoPlayerLPObj S E p' = twoPlayerLPObj S E p := by
    have hs1 : (∑ i : Fin n, p' i * E i) = ∑ i : Fin n, p i * E i := by
      calc (∑ i : Fin n, p (σ i) * E i) = ∑ i : Fin n, p (σ i) * E (σ i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hE_swap i]
        _ = ∑ i : Fin n, p i * E i := Equiv.sum_comp σ fun i ↦ p i * E i
    have hs2 : (∑ i ∈ S, p' i * E i) = ∑ i ∈ S, p i * E i := by
      have hite : ∀ i : Fin n, (if i ∈ S then p (σ i) * E i else 0) =
          if σ i ∈ S then p (σ i) * E (σ i) else 0 := fun i ↦ by
        simp only [hmem_iff i, hE_swap i]
      calc (∑ i ∈ S, p' i * E i)
          = ∑ i ∈ Finset.univ ∩ S, p' i * E i := by rw [Finset.univ_inter]
        _ = ∑ i : Fin n, if i ∈ S then p (σ i) * E i else 0 := (Finset.sum_ite_mem _ _ _).symm
        _ = ∑ i : Fin n, if σ i ∈ S then p (σ i) * E (σ i) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ hite i
        _ = ∑ i : Fin n, if i ∈ S then p i * E i else 0 :=
            Equiv.sum_comp σ fun i ↦ if i ∈ S then p i * E i else 0
        _ = ∑ i ∈ Finset.univ ∩ S, p i * E i := Finset.sum_ite_mem _ _ _
        _ = ∑ i ∈ S, p i * E i := by rw [Finset.univ_inter]
    rw [twoPlayerLPObj_def, twoPlayerLPObj_def, hs1, hs2]
  exact ⟨⟨hp'_mem, hge', hle'⟩, hobj⟩

/-- Existence of an optimal solution `(pStar, γStar)` to $(\text{P-}S)$ satisfying tie-breaking
conditions **C1** and **C2** (`main.tex:1449-1451`). -/
theorem exists_isMaxOn_twoPlayerLPFeasibleSet_tieBreak {n r : ℕ}
    {S : Finset (Fin n)} (hS_ne : S.Nonempty)
    (hSc_ne : (Finset.univ \ S).Nonempty) (E : Fin n → ℝ)
    (hne : (twoPlayerLPFeasibleSet S E).Nonempty) :
    ∃ pStar : EuclideanSpace ℝ (Fin n), ∃ γStar : ℝ,
      (pStar, γStar) ∈ twoPlayerLPFeasibleSet S E ∧
      IsMaxOn (fun qγ ↦ twoPlayerLPObj S E qγ.1) (twoPlayerLPFeasibleSet S E) (pStar, γStar) ∧
      (∀ k ∈ S \ bad1Set n r S, ∀ j ∈ bad1Set n r S, E k = E j → pStar j ≤ pStar k) ∧
      (∀ k ∉ S, k ∉ bad2Set n r S → ∀ j ∈ bad2Set n r S, E k = E j → pStar k ≤ pStar j) := by
  have hcomp := isCompact_twoPlayerLPFeasibleSet hS_ne hSc_ne E
  have hcont : Continuous (fun qγ : EuclideanSpace ℝ (Fin n) × ℝ ↦ twoPlayerLPObj S E qγ.1) :=
    (continuous_twoPlayerLPObj S E).comp continuous_fst
  obtain ⟨q₀, hq₀, hq₀_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  let Z : ℝ := twoPlayerLPObj S E q₀.1
  let Opt : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {qγ ∈ twoPlayerLPFeasibleSet S E | twoPlayerLPObj S E qγ.1 = Z}
  have hOpt_ne : Opt.Nonempty := ⟨q₀, hq₀, rfl⟩
  have hOpt_closed : IsClosed Opt :=
    hcomp.isClosed.inter (isClosed_eq hcont continuous_const)
  have hOpt_comp : IsCompact Opt := hcomp.of_isClosed_subset hOpt_closed (fun _ h ↦ h.1)
  let tieW : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun qγ ↦ ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * qγ.1 i
  have htie_cont : Continuous tieW := continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_fst)
  obtain ⟨⟨pStar, γStar⟩, ⟨hfeas, hobjZ⟩, htie_max⟩ :=
    hOpt_comp.exists_isMaxOn hOpt_ne htie_cont.continuousOn
  have hmax : IsMaxOn (fun qγ ↦ twoPlayerLPObj S E qγ.1)
      (twoPlayerLPFeasibleSet S E) (pStar, γStar) := by
    intro q hq; change twoPlayerLPObj S E q.1 ≤ twoPlayerLPObj S E pStar
    rw [hobjZ]; exact hq₀_max hq
  have hswap_tie : ∀ (a b : Fin n), a.1 < b.1 → E a = E b →
      ((a ∈ S ∧ b ∈ S) ∨ (a ∉ S ∧ b ∉ S)) → pStar b ≤ pStar a := by
    intro a b hab hEab hsame
    let p' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ pStar (Equiv.swap a b i)
    obtain ⟨hfeas', hobj'⟩ := mem_twoPlayerLPFeasibleSet_swap hfeas hEab hsame
    have hle := htie_max ⟨hfeas', hobj'.trans hobjZ⟩
    change tieW (p', γStar) ≤ tieW (pStar, γStar) at hle
    have hab_ne : a ≠ b := Fin.ne_of_val_ne hab.ne
    have hdiff : tieW (p', γStar) - tieW (pStar, γStar) =
        (((n - a.1 : ℕ) : ℝ) - ((n - b.1 : ℕ) : ℝ)) * (pStar b - pStar a) := by
      dsimp only [tieW, p']
      rw [← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase a).erase b,
          (((n - i.1 : ℕ) : ℝ) * pStar (Equiv.swap a b i) - ((n - i.1 : ℕ) : ℝ) * pStar i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hib := (Finset.mem_erase.mp hi).1
          have hia := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [Equiv.swap_apply_of_ne_of_ne hia hib]
      rw [hrest, add_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    have hpos : (0 : ℝ) < ((n - a.1 : ℕ) : ℝ) - ((n - b.1 : ℕ) : ℝ) := by
      rw [sub_pos, Nat.cast_lt]; omega
    nlinarith
  refine ⟨pStar, γStar, hfeas, hmax, fun k hk j hj hEkj ↦ ?_, fun k hkS hk2 j hj hEkj ↦ ?_⟩
  · have hkS : k ∈ S := (Finset.mem_sdiff.mp hk).1
    have hk_not1 : k ∉ bad1Set n r S := (Finset.mem_sdiff.mp hk).2
    have hkr : k.1 + 1 ≤ r := by
      by_contra hlt; exact hk_not1 (mem_bad1Set_iff.mpr ⟨hkS, not_le.mp hlt⟩)
    obtain ⟨hjS, hjr⟩ := mem_bad1Set_iff.mp hj
    exact hswap_tie k j (by omega) hEkj (Or.inl ⟨hkS, hjS⟩)
  · obtain ⟨hjr, hjS⟩ := mem_bad2Set_iff.mp hj
    have hkr : r < k.1 + 1 := by
      by_contra hle; exact hk2 (mem_bad2Set_iff.mpr ⟨not_lt.mp hle, hkS⟩)
    exact hswap_tie j k (by omega) hEkj.symm (Or.inr ⟨hjS, hkS⟩)

/-- **Appendix C, Lemma 15**: If $(\vec{p}, \gamma)$ is optimal for
$(\text{P-}S)$ and there exist a bad-1 index $a'$ and a bad-2 index $b'$ with $E_{a'} < E_{b'}$,
then equality holds for at least one constraint in $S$ and at least one constraint outside $S$. -/
theorem exists_eq_lp_threshold {n r : ℕ} {S : Finset (Fin n)} {E : Fin n → ℝ}
    (hE : IsPosReward E) {pStar : EuclideanSpace ℝ (Fin n)} {γStar : ℝ}
    (hfeas : (pStar, γStar) ∈ twoPlayerLPFeasibleSet S E)
    (hmax : IsMaxOn (fun qγ ↦ twoPlayerLPObj S E qγ.1)
      (twoPlayerLPFeasibleSet S E) (pStar, γStar))
    {a' b' : Fin n} (ha' : a' ∈ bad1Set n r S) (hb' : b' ∈ bad2Set n r S)
    (hEab : E a' < E b') :
    (∃ t ∈ S, pStar t * E t = γStar) ∧ (∃ s ∉ S, pStar s * E s = γStar) := by
  have ha'S : a' ∈ S := (mem_bad1Set_iff.mp ha').1
  have hb'S : b' ∉ S := (mem_bad2Set_iff.mp hb').2
  have hab' : a' ≠ b' := fun h ↦ hb'S (h ▸ ha'S)
  have perturb : ∀ γNew : ℝ,
      (∀ j ∈ S, γNew < pStar j * E j) → (∀ t ∉ S, pStar t * E t < γNew) → False := by
    intro γNew hS_lt hSc_lt
    have hEa' := hE a'; have hEb' := hE b'
    have hp_a'_pos : 0 < pStar a' := by
      have h1 : 0 ≤ pStar b' * E b' := mul_nonneg (hfeas.1.1 b').1 hEb'.le
      have h2 := lt_trans (hSc_lt b' hb'S) (hS_lt a' ha'S)
      exact pos_of_mul_pos_left (lt_of_le_of_lt h1 h2) hEa'.le
    have hp_b'_lt : pStar b' < 1 := by
      have h1 : pStar b' * E b' < pStar a' * E a' := lt_trans (hSc_lt b' hb'S) (hS_lt a' ha'S)
      have h2 : pStar a' * E a' ≤ 1 * E a' := mul_le_mul_of_nonneg_right (hfeas.1.1 a').2 hEa'.le
      nlinarith
    let δ := min (min (pStar a') (1 - pStar b'))
      (min ((pStar a' * E a' - γNew) / E a') ((γNew - pStar b' * E b') / E b'))
    have hδ_pos : 0 < δ := lt_min (lt_min hp_a'_pos (sub_pos.mpr hp_b'_lt))
      (lt_min (div_pos (sub_pos.mpr (hS_lt a' ha'S)) hEa')
        (div_pos (sub_pos.mpr (hSc_lt b' hb'S)) hEb'))
    have hδ1 : δ ≤ pStar a' := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ 1 - pStar b' := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ ≤ (pStar a' * E a' - γNew) / E a' := (min_le_right _ _).trans (min_le_left _ _)
    have hδ4 : δ ≤ (γNew - pStar b' * E b') / E b' := (min_le_right _ _).trans (min_le_right _ _)
    let p' := shiftTwoCoords pStar a' b' δ
    have hp'_mem : p' ∈ hypersimplex n (S.card : ℝ) :=
      shiftTwoCoords_mem_hypersimplex hfeas.1 hab' hδ_pos.le hδ1 hδ2
    have hp'_feas : (p', γNew) ∈ twoPlayerLPFeasibleSet S E := by
      refine ⟨hp'_mem, fun j hj ↦ ?_, fun t ht ↦ ?_⟩
      · dsimp only [p']; rw [shiftTwoCoords_apply]; split_ifs with hja hjb
        · subst hja; have hmul := (le_div_iff₀ hEa').mp hδ3; nlinarith
        · exact absurd (hjb ▸ hj) hb'S
        · exact (hS_lt j hj).le
      · dsimp only [p']; rw [shiftTwoCoords_apply]; split_ifs with hta htb
        · exact absurd (hta ▸ ha'S) ht
        · subst htb; have hmul := (le_div_iff₀ hEb').mp hδ4; nlinarith
        · exact (hSc_lt t ht).le
    have hs1 := sum_shiftTwoCoords_mul pStar E hab' δ
    have hs2 := sum_mem_shiftTwoCoords_mul S pStar E hab' δ
    simp only [ha'S, hb'S, ↓reduceIte, zero_sub] at hs2
    have hdiff : twoPlayerLPObj S E p' - twoPlayerLPObj S E pStar = δ * (E b' - E a' / 2) := by
      rw [twoPlayerLPObj_def, twoPlayerLPObj_def]; linarith
    have hpos : 0 < δ * (E b' - E a' / 2) := mul_pos hδ_pos (by linarith)
    have hle := hmax hp'_feas
    change twoPlayerLPObj S E p' ≤ twoPlayerLPObj S E pStar at hle; linarith
  refine ⟨?_, ?_⟩
  · by_contra hno; push Not at hno
    have hlt : ∀ j ∈ S, γStar < pStar j * E j :=
      fun j hj ↦ lt_of_le_of_ne (hfeas.2.1 j hj) (Ne.symm (hno j hj))
    let mA := S.inf' ⟨a', ha'S⟩ fun j ↦ pStar j * E j
    have hmA : γStar < mA := (Finset.lt_inf'_iff _).mpr hlt
    exact perturb ((mA + γStar) / 2) (fun j hj ↦ by
      have hmA_le := Finset.inf'_le (fun i ↦ pStar i * E i) hj; linarith)
      (fun t ht ↦ by linarith [hfeas.2.2 t ht])
  · by_contra hno; push Not at hno
    have hlt : ∀ t ∉ S, pStar t * E t < γStar :=
      fun t ht ↦ lt_of_le_of_ne (hfeas.2.2 t ht) (hno t ht)
    have hSc_ne : (Finset.univ \ S).Nonempty := ⟨b', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb'S⟩⟩
    let mB := (Finset.univ \ S).sup' hSc_ne fun t ↦ pStar t * E t
    have hmB : mB < γStar := (Finset.sup'_lt_iff _).mpr fun t ht ↦ hlt t (Finset.mem_sdiff.mp ht).2
    exact perturb ((mB + γStar) / 2) (fun j hj ↦ by linarith [hfeas.2.1 j hj])
      (fun t ht ↦ by
        have hle := Finset.le_sup' (fun k ↦ pStar k * E k)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩)
        linarith)

/-- **Appendix C, Lemma 16**: For a tie-break optimal solution
$(\vec{p}, \gamma)$ of $(\text{P-}S)$ under **Case 2**, there exists a bad-1 index $a$ with
$p_a E_a = \gamma$ and a bad-2 index $b$ with $p_b E_b = \gamma$. -/
theorem exists_optimal_bad_eq_threshold {n r : ℕ} {S : Finset (Fin n)} {E : Fin n → ℝ}
    (hE : IsPosReward E) (hAnti : Antitone E)
    {pStar : EuclideanSpace ℝ (Fin n)} {γStar : ℝ}
    (hfeas : (pStar, γStar) ∈ twoPlayerLPFeasibleSet S E)
    (hmax : IsMaxOn (fun qγ ↦ twoPlayerLPObj S E qγ.1)
      (twoPlayerLPFeasibleSet S E) (pStar, γStar))
    (hC1 : ∀ k ∈ S \ bad1Set n r S, ∀ j ∈ bad1Set n r S, E k = E j → pStar j ≤ pStar k)
    (hC2 : ∀ k ∉ S, k ∉ bad2Set n r S → ∀ j ∈ bad2Set n r S, E k = E j → pStar k ≤ pStar j)
    {a' b' : Fin n} (ha' : a' ∈ bad1Set n r S) (hb' : b' ∈ bad2Set n r S)
    (hEab : E a' < E b') :
    (∃ a ∈ bad1Set n r S, pStar a * E a = γStar) ∧
      (∃ b ∈ bad2Set n r S, pStar b * E b = γStar) := by
  obtain ⟨⟨t₀, ht₀S, ht₀_eq⟩, ⟨s₀, hs₀S, hs₀_eq⟩⟩ :=
    exists_eq_lp_threshold hE hfeas hmax ha' hb' hEab
  refine ⟨?_, ?_⟩
  · by_contra hno; push Not at hno
    have hgt : ∀ j ∈ bad1Set n r S, γStar < pStar j * E j := fun j hj ↦
      lt_of_le_of_ne (hfeas.2.1 j (mem_bad1Set_iff.mp hj).1) (Ne.symm (hno j hj))
    have ht₀_not1 : t₀ ∉ bad1Set n r S := fun h ↦ (hno t₀ h) ht₀_eq
    have ht₀_le : t₀.1 + 1 ≤ r := by
      by_contra hlt; exact ht₀_not1 (mem_bad1Set_iff.mpr ⟨ht₀S, not_le.mp hlt⟩)
    have hEj_le : ∀ j ∈ bad1Set n r S, E j ≤ E t₀ := fun j hj ↦
      hAnti (show t₀ ≤ j by change t₀.1 ≤ j.1; have := (mem_bad1Set_iff.mp hj).2; omega)
    have hex_i : ∃ i ∈ bad1Set n r S, E i < E t₀ := by
      by_contra hno_i; push Not at hno_i
      have hEa' : E t₀ = E a' := le_antisymm (hno_i a' ha') (hEj_le a' ha')
      have hp_le := hC1 t₀ (Finset.mem_sdiff.mpr ⟨ht₀S, ht₀_not1⟩) a' ha' hEa'
      have hmul := mul_le_mul_of_nonneg_right hp_le (hE a').le
      have ht₀_eq' : pStar t₀ * E a' = γStar := by rw [← hEa']; exact ht₀_eq
      linarith [hgt a' ha', ht₀_eq']
    obtain ⟨i, hi1, hEit⟩ := hex_i
    have hiS : i ∈ S := (mem_bad1Set_iff.mp hi1).1
    have hit_ne : i ≠ t₀ := fun h ↦ ht₀_not1 (h ▸ hi1)
    have hEi := hE i; have hEt := hE t₀
    have hp_i_pos : 0 < pStar i := by
      have h1 : 0 ≤ pStar t₀ * E t₀ := mul_nonneg (hfeas.1.1 t₀).1 hEt.le
      have h2 := hgt i hi1; rw [← ht₀_eq] at h2
      exact pos_of_mul_pos_left (lt_of_le_of_lt h1 h2) hEi.le
    have hp_t_lt : pStar t₀ < 1 := by
      have h1 : pStar t₀ * E t₀ < pStar i * E i := by rw [ht₀_eq]; exact hgt i hi1
      have h2 : pStar i * E i ≤ 1 * E i := mul_le_mul_of_nonneg_right (hfeas.1.1 i).2 hEi.le
      nlinarith
    let δ := min (min (pStar i) (1 - pStar t₀)) ((pStar i * E i - γStar) / E i)
    have hδ_pos : 0 < δ :=
      lt_min (lt_min hp_i_pos (sub_pos.mpr hp_t_lt)) (div_pos (sub_pos.mpr (hgt i hi1)) hEi)
    have hδ1 : δ ≤ pStar i := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ 1 - pStar t₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ ≤ (pStar i * E i - γStar) / E i := min_le_right _ _
    let p' := shiftTwoCoords pStar i t₀ δ
    have hp'_mem : p' ∈ hypersimplex n (S.card : ℝ) :=
      shiftTwoCoords_mem_hypersimplex hfeas.1 hit_ne hδ_pos.le hδ1 hδ2
    have hp'_feas : (p', γStar) ∈ twoPlayerLPFeasibleSet S E := by
      refine ⟨hp'_mem, fun j hj ↦ ?_, fun t ht ↦ ?_⟩
      · dsimp only [p']; rw [shiftTwoCoords_apply]; split_ifs with hji hjt
        · subst hji; have hmul := (le_div_iff₀ hEi).mp hδ3; nlinarith
        · subst hjt; nlinarith
        · exact hfeas.2.1 j hj
      · dsimp only [p']; rw [shiftTwoCoords_apply]; split_ifs with hti htt
        · exact absurd (hti ▸ hiS) ht
        · exact absurd (htt ▸ ht₀S) ht
        · exact hfeas.2.2 t ht
    have hs1 := sum_shiftTwoCoords_mul pStar E hit_ne δ
    have hs2 := sum_mem_shiftTwoCoords_mul S pStar E hit_ne δ
    simp only [hiS, ht₀S, ↓reduceIte] at hs2
    have hdiff : twoPlayerLPObj S E p' - twoPlayerLPObj S E pStar =
        (1 / 2 : ℝ) * δ * (E t₀ - E i) := by
      rw [twoPlayerLPObj_def, twoPlayerLPObj_def]; linarith
    have hpos : 0 < (1 / 2 : ℝ) * δ * (E t₀ - E i) := by positivity
    have hle := hmax hp'_feas
    change twoPlayerLPObj S E p' ≤ twoPlayerLPObj S E pStar at hle; linarith
  · by_contra hno; push Not at hno
    have hlt : ∀ j ∈ bad2Set n r S, pStar j * E j < γStar := fun j hj ↦
      lt_of_le_of_ne (hfeas.2.2 j (mem_bad2Set_iff.mp hj).2) (hno j hj)
    have hs₀_not2 : s₀ ∉ bad2Set n r S := fun h ↦ (hno s₀ h) hs₀_eq
    have hs₀_gt : r < s₀.1 + 1 := by
      by_contra hle; exact hs₀_not2 (mem_bad2Set_iff.mpr ⟨not_lt.mp hle, hs₀S⟩)
    have hEs_le : ∀ j ∈ bad2Set n r S, E s₀ ≤ E j := fun j hj ↦
      hAnti (show j ≤ s₀ by change j.1 ≤ s₀.1; have := (mem_bad2Set_iff.mp hj).1; omega)
    have hex_i : ∃ i ∈ bad2Set n r S, E s₀ < E i := by
      by_contra hno_i; push Not at hno_i
      have hEb' : E s₀ = E b' := le_antisymm (hEs_le b' hb') (hno_i b' hb')
      have hp_le := hC2 s₀ hs₀S hs₀_not2 b' hb' hEb'
      have hmul := mul_le_mul_of_nonneg_right hp_le (hE b').le
      have hs₀_eq' : pStar s₀ * E b' = γStar := by rw [← hEb']; exact hs₀_eq
      linarith [hlt b' hb', hs₀_eq']
    obtain ⟨i, hi2, hEsi⟩ := hex_i
    have hiSc : i ∉ S := (mem_bad2Set_iff.mp hi2).2
    have his_ne : i ≠ s₀ := fun h ↦ hs₀_not2 (h ▸ hi2)
    have hEi := hE i; have hEs := hE s₀
    have hp_i_lt : pStar i < 1 := by
      have h1 : pStar i * E i < pStar s₀ * E s₀ := by rw [hs₀_eq]; exact hlt i hi2
      have h2 : pStar s₀ * E s₀ ≤ 1 * E s₀ := mul_le_mul_of_nonneg_right (hfeas.1.1 s₀).2 hEs.le
      nlinarith
    have hp_s_pos : 0 < pStar s₀ := by
      have h1 : 0 ≤ pStar i * E i := mul_nonneg (hfeas.1.1 i).1 hEi.le
      have h2 := hlt i hi2; rw [← hs₀_eq] at h2
      exact pos_of_mul_pos_left (lt_of_le_of_lt h1 h2) hEs.le
    let δ := min (min (1 - pStar i) (pStar s₀)) ((γStar - pStar i * E i) / E i)
    have hδ_pos : 0 < δ :=
      lt_min (lt_min (sub_pos.mpr hp_i_lt) hp_s_pos) (div_pos (sub_pos.mpr (hlt i hi2)) hEi)
    have hδ1 : δ ≤ 1 - pStar i := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ pStar s₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ ≤ (γStar - pStar i * E i) / E i := min_le_right _ _
    let p' := shiftTwoCoords pStar s₀ i δ
    have hp'_mem : p' ∈ hypersimplex n (S.card : ℝ) :=
      shiftTwoCoords_mem_hypersimplex hfeas.1 his_ne.symm hδ_pos.le hδ2 hδ1
    have hp'_feas : (p', γStar) ∈ twoPlayerLPFeasibleSet S E := by
      refine ⟨hp'_mem, fun j hj ↦ ?_, fun t ht ↦ ?_⟩
      · dsimp only [p']; rw [shiftTwoCoords_apply]; split_ifs with hjs hji
        · exact absurd (hjs ▸ hj) hs₀S
        · exact absurd (hji ▸ hj) hiSc
        · exact hfeas.2.1 j hj
      · dsimp only [p']; rw [shiftTwoCoords_apply]; split_ifs with hts hti
        · subst hts; nlinarith
        · subst hti; have hmul := (le_div_iff₀ hEi).mp hδ3; nlinarith
        · exact hfeas.2.2 t ht
    have hs1 := sum_shiftTwoCoords_mul pStar E his_ne.symm δ
    have hs2 := sum_mem_shiftTwoCoords_mul S pStar E his_ne.symm δ
    simp only [hiSc, hs₀S, ↓reduceIte, sub_self] at hs2
    have hdiff : twoPlayerLPObj S E p' - twoPlayerLPObj S E pStar = δ * (E i - E s₀) := by
      rw [twoPlayerLPObj_def, twoPlayerLPObj_def]; linarith
    have hpos : 0 < δ * (E i - E s₀) := by positivity
    have hle := hmax hp'_feas
    change twoPlayerLPObj S E p' ≤ twoPlayerLPObj S E pStar at hle; linarith

/-- **Lemma 13**: Under positive nonincreasing rewards $E$, any feasible
solution $(\vec{p}, \gamma)$ of $(\text{P-}S)$ with $|S| = r$ is dominated in objective value by
some feasible solution $(\vec{p}_1, \gamma_1)$ of $(\text{P-}1, 2, \dots, r)$. -/
theorem exists_twoPlayerLP1_ge_twoPlayerLP {n r : ℕ} (hr : r ≤ n) {E : Fin n → ℝ}
    (hE : IsPosReward E) (hAnti : Antitone E) {S : Finset (Fin n)} (hS : S.card = r)
    {p : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hfeas : (p, γ) ∈ twoPlayerLPFeasibleSet S E) :
    ∃ p1 : EuclideanSpace ℝ (Fin n), ∃ γ1 : ℝ,
      (p1, γ1) ∈ twoPlayerLP1FeasibleSet r E ∧ twoPlayerLPObj S E p ≤ twoPlayerLP1Obj r E p1 := by
  suffices h : ∀ k : ℕ, ∀ (S : Finset (Fin n)), S.card = r → (bad1Set n r S).card = k →
      ∀ {p : EuclideanSpace ℝ (Fin n)} {γ : ℝ}, (p, γ) ∈ twoPlayerLPFeasibleSet S E →
        ∃ p1 : EuclideanSpace ℝ (Fin n), ∃ γ1 : ℝ,
          (p1, γ1) ∈ twoPlayerLP1FeasibleSet r E ∧
          twoPlayerLPObj S E p ≤ twoPlayerLP1Obj r E p1 from
    h (bad1Set n r S).card S hS rfl hfeas
  intro k; induction k with
  | zero =>
    intro S hS_card hbad1 p γ hp_feas
    have hbad1_empty : bad1Set n r S = ∅ := Finset.card_eq_zero.mp hbad1
    have hS_sub : S ⊆ prefixFinset n r := Finset.sdiff_eq_empty_iff_subset.mp hbad1_empty
    have hS_eq : S = prefixFinset n r :=
      Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, card_prefixFinset hr])
    subst hS_eq
    rw [twoPlayerLPFeasibleSet_prefixFinset_eq hr] at hp_feas
    rw [twoPlayerLPObj_prefixFinset_eq]
    exact ⟨p, γ, hp_feas, le_rfl⟩
  | succ k ih =>
    intro S hS_card hbad1 p γ hp_feas
    have hbad1_ne : (bad1Set n r S).Nonempty := Finset.card_pos.mp (by omega)
    have hbad2_card : (bad2Set n r S).card = k + 1 := by
      rw [← card_bad1Set_eq_card_bad2Set hr hS_card, hbad1]
    have hbad2_ne : (bad2Set n r S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀⟩ := hbad1_ne; obtain ⟨b₀, hb₀⟩ := hbad2_ne
    have hS_ne : S.Nonempty := ⟨a₀, (mem_bad1Set_iff.mp ha₀).1⟩
    have hSc_ne : (Finset.univ \ S).Nonempty :=
      ⟨b₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (mem_bad2Set_iff.mp hb₀).2⟩⟩
    have hswap_S : ∀ (a b : Fin n), a ∈ bad1Set n r S → b ∈ bad2Set n r S →
        let S' := insert b (S.erase a)
        S'.card = r ∧ (bad1Set n r S').card = k := by
      intro a b ha hb; dsimp only
      have haS : a ∈ S := (mem_bad1Set_iff.mp ha).1
      have hbS : b ∉ S := (mem_bad2Set_iff.mp hb).2
      have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨a, haS⟩
      have hb_not_er : b ∉ S.erase a := fun h ↦ hbS (Finset.erase_subset _ _ h)
      have hcard' : (insert b (S.erase a)).card = r := by
        rw [Finset.card_insert_of_notMem hb_not_er, Finset.card_erase_of_mem haS, hS_card] at *
        omega
      have hbad1_eq : bad1Set n r (insert b (S.erase a)) = (bad1Set n r S).erase a := by
        ext x; simp only [mem_bad1Set_iff, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | ⟨hxa, hxS⟩, hxr⟩
          · exfalso; exact (not_le.mpr hxr) (mem_bad2Set_iff.mp hb).1
          · exact ⟨hxa, hxS, hxr⟩
        · rintro ⟨hxa, hxS, hxr⟩; exact ⟨Or.inr ⟨hxa, hxS⟩, hxr⟩
      rw [hbad1_eq, Finset.card_erase_of_mem ha, hbad1]; exact ⟨hcard', rfl⟩
    by_cases hcase2 : ∃ a' ∈ bad1Set n r S, ∃ b' ∈ bad2Set n r S, E a' < E b'
    · obtain ⟨a', ha', b', hb', hEab⟩ := hcase2
      obtain ⟨pStar, γStar, hfeasStar, hmaxStar, hC1, hC2⟩ :=
        exists_isMaxOn_twoPlayerLPFeasibleSet_tieBreak (r := r) hS_ne hSc_ne E ⟨(p, γ), hp_feas⟩
      obtain ⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩⟩ :=
        exists_optimal_bad_eq_threshold hE hAnti hfeasStar hmaxStar hC1 hC2 ha' hb' hEab
      have haS : a ∈ S := (mem_bad1Set_iff.mp ha).1
      have hbS : b ∉ S := (mem_bad2Set_iff.mp hb).2
      let S' := insert b (S.erase a)
      obtain ⟨hS'_card, hbad1'⟩ := hswap_S a b ha hb
      have hfeas' : (pStar, γStar) ∈ twoPlayerLPFeasibleSet S' E := by
        refine ⟨hS'_card ▸ hS_card ▸ hfeasStar.1, fun j hj ↦ ?_, fun t ht ↦ ?_⟩
        · rcases Finset.mem_insert.mp hj with rfl | hj_er
          · exact hb_eq.ge
          · exact hfeasStar.2.1 j (Finset.erase_subset _ _ hj_er)
        · by_cases hta : t = a
          · subst hta; exact ha_eq.le
          · exact hfeasStar.2.2 t fun htS ↦
              ht (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hta, htS⟩))
      have hobj_eq : twoPlayerLPObj S' E pStar = twoPlayerLPObj S E pStar := by
        have hb_not_er : b ∉ S.erase a := fun h ↦ hbS (Finset.erase_subset _ _ h)
        rw [twoPlayerLPObj_def, twoPlayerLPObj_def,
          Finset.sum_insert hb_not_er, ← Finset.add_sum_erase S (fun j ↦ pStar j * E j) haS,
          ha_eq, hb_eq]
      obtain ⟨p1, γ1, hp1_feas, hp1_le⟩ := ih S' hS'_card hbad1' hfeas'
      have hp_le_star : twoPlayerLPObj S E p ≤ twoPlayerLPObj S E pStar := hmaxStar hp_feas
      exact ⟨p1, γ1, hp1_feas, le_trans hp_le_star (hobj_eq ▸ hp1_le)⟩
    · push Not at hcase2
      have hE_eq : E a₀ = E b₀ := by
        have ha₀_gt := (mem_bad1Set_iff.mp ha₀).2
        have hb₀_le := (mem_bad2Set_iff.mp hb₀).1
        exact le_antisymm (hAnti (show b₀ ≤ a₀ by change b₀.1 ≤ a₀.1; omega)) (hcase2 a₀ ha₀ b₀ hb₀)
      have ha₀S : a₀ ∈ S := (mem_bad1Set_iff.mp ha₀).1
      have hb₀S : b₀ ∉ S := (mem_bad2Set_iff.mp hb₀).2
      have hab_ne : a₀ ≠ b₀ := fun h ↦ hb₀S (h ▸ ha₀S)
      let S' := insert b₀ (S.erase a₀)
      obtain ⟨hS'_card, hbad1'⟩ := hswap_S a₀ b₀ ha₀ hb₀
      let σ := Equiv.swap a₀ b₀
      let p' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ p (σ i)
      have hE_swap : ∀ i : Fin n, E (σ i) = E i := fun i ↦ by
        dsimp only [σ]; rcases eq_or_ne i a₀ with rfl | hia
        · simp [Equiv.swap_apply_left, hE_eq]
        · rcases eq_or_ne i b₀ with rfl | hib
          · simp [Equiv.swap_apply_right, hE_eq]
          · simp [Equiv.swap_apply_of_ne_of_ne hia hib]
      have hmem_S' : ∀ i : Fin n, i ∈ S' ↔ σ i ∈ S := fun i ↦ by
        dsimp only [S', σ]; rcases eq_or_ne i a₀ with rfl | hia
        · simp [Equiv.swap_apply_left, hb₀S, hab_ne]
        · rcases eq_or_ne i b₀ with rfl | hib
          · simp [Equiv.swap_apply_right, ha₀S]
          · simp [Equiv.swap_apply_of_ne_of_ne hia hib, hia, hib]
      have hfeas' : (p', γ) ∈ twoPlayerLPFeasibleSet S' E := by
        refine ⟨⟨fun i ↦ hp_feas.1.1 (σ i), ?_⟩, fun j hj ↦ ?_, fun t ht ↦ ?_⟩
        · change (∑ i : Fin n, p (σ i)) = _; rw [Equiv.sum_comp σ, hp_feas.1.2, hS_card, hS'_card]
        · change γ ≤ p (σ j) * E j; rw [← hE_swap j]
          exact hp_feas.2.1 (σ j) ((hmem_S' j).mp hj)
        · change p (σ t) * E t ≤ γ; rw [← hE_swap t]
          exact hp_feas.2.2 (σ t) fun h ↦ ht ((hmem_S' t).mpr h)
      have hobj' : twoPlayerLPObj S' E p' = twoPlayerLPObj S E p := by
        classical
        have hs1 : (∑ i : Fin n, p' i * E i) = ∑ i : Fin n, p i * E i := by
          calc (∑ i : Fin n, p (σ i) * E i) = ∑ i : Fin n, p (σ i) * E (σ i) :=
                Finset.sum_congr rfl fun i _ ↦ by rw [hE_swap i]
            _ = ∑ i : Fin n, p i * E i := Equiv.sum_comp σ fun i ↦ p i * E i
        have hs2 : (∑ i ∈ S', p' i * E i) = ∑ i ∈ S, p i * E i := by
          have hite : ∀ i : Fin n, (if i ∈ S' then p (σ i) * E i else 0) =
              if σ i ∈ S then p (σ i) * E (σ i) else 0 := fun i ↦ by
            simp only [hmem_S' i, hE_swap i]
          calc (∑ i ∈ S', p' i * E i)
              = ∑ i ∈ Finset.univ ∩ S', p' i * E i := by rw [Finset.univ_inter]
            _ = ∑ i : Fin n, if i ∈ S' then p (σ i) * E i else 0 :=
                (Finset.sum_ite_mem _ _ _).symm
            _ = ∑ i : Fin n, if σ i ∈ S then p (σ i) * E (σ i) else 0 :=
                Finset.sum_congr rfl fun i _ ↦ hite i
            _ = ∑ i : Fin n, if i ∈ S then p i * E i else 0 :=
                Equiv.sum_comp σ fun i ↦ if i ∈ S then p i * E i else 0
            _ = ∑ i ∈ Finset.univ ∩ S, p i * E i := Finset.sum_ite_mem _ _ _
            _ = ∑ i ∈ S, p i * E i := by rw [Finset.univ_inter]
        rw [twoPlayerLPObj_def, twoPlayerLPObj_def, hs1, hs2]
      obtain ⟨p1, γ1, hp1_feas, hp1_le⟩ := ih S' hS'_card hbad1' hfeas'
      exact ⟨p1, γ1, hp1_feas, hobj' ▸ hp1_le⟩

/-- **Lemma 13** (ordered $r$-tuple formulation, `main.tex:1149-1154`): any feasible solution of
$(\text{P-}a_1,\dots,a_r)$ for strictly increasing $a : \mathrm{Fin}(r) \to \mathrm{Fin}(n)$ is
dominated by a feasible solution of $(\text{P-}1,2,\dots,r)$. -/
theorem exists_twoPlayerLP1_ge_of_strictMono {n r : ℕ} (hr : r ≤ n) {E : Fin n → ℝ}
    (hE : IsPosReward E) (hAnti : Antitone E) {a : Fin r → Fin n} (ha : StrictMono a)
    {p : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hfeas : (p, γ) ∈ twoPlayerLPFeasibleSet (Finset.univ.image a) E) :
    ∃ p1 : EuclideanSpace ℝ (Fin n), ∃ γ1 : ℝ,
      (p1, γ1) ∈ twoPlayerLP1FeasibleSet r E ∧
      twoPlayerLPObj (Finset.univ.image a) E p ≤ twoPlayerLP1Obj r E p1 :=
  exists_twoPlayerLP1_ge_twoPlayerLP hr hE hAnti
    (by rw [Finset.card_image_of_injective _ ha.injective, Finset.card_fin]) hfeas

/-- Optimal objective value of $(\text{P-}S)$ (`main.tex:1140-1147`), defined as the supremum of
`twoPlayerLPObj S E p` over feasible pairs `(p, γ) ∈ twoPlayerLPFeasibleSet S E`. -/
@[expose] noncomputable def twoPlayerLPOptVal {n : ℕ} (S : Finset (Fin n)) (E : Fin n → ℝ) : ℝ :=
  sSup ((fun qγ : EuclideanSpace ℝ (Fin n) × ℝ ↦ twoPlayerLPObj S E qγ.1) ''
    twoPlayerLPFeasibleSet S E)

/-- Definitional unfolding of `twoPlayerLPOptVal`. -/
theorem twoPlayerLPOptVal_def {n : ℕ} (S : Finset (Fin n)) (E : Fin n → ℝ) :
    twoPlayerLPOptVal S E =
      sSup ((fun qγ : EuclideanSpace ℝ (Fin n) × ℝ ↦ twoPlayerLPObj S E qγ.1) ''
        twoPlayerLPFeasibleSet S E) := rfl

private theorem bddAbove_twoPlayerLPObj_image {n : ℕ} (S : Finset (Fin n)) {E : Fin n → ℝ}
    (hE : IsPosReward E) :
    BddAbove ((fun qγ : EuclideanSpace ℝ (Fin n) × ℝ ↦ twoPlayerLPObj S E qγ.1) ''
      twoPlayerLPFeasibleSet S E) := by
  refine ⟨∑ k : Fin n, E k, ?_⟩
  rintro _ ⟨⟨p, γ⟩, hp_feas, rfl⟩
  dsimp only
  rw [twoPlayerLPObj_def]
  have hp_le1 : ∀ k : Fin n, p k ≤ 1 := fun k ↦ (hp_feas.1.1 k).2
  have hsum_eq : (∑ t ∈ Finset.univ \ S, p t * E t) + (∑ j ∈ S, p j * E j) =
      ∑ k : Fin n, p k * E k :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have h1 : (∑ t ∈ Finset.univ \ S, p t * E t) + (∑ j ∈ S, p j * E j) ≤ ∑ k : Fin n, E k := by
    rw [hsum_eq]
    exact Finset.sum_le_sum fun k _ ↦ by
      simpa using mul_le_mul_of_nonneg_right (hp_le1 k) (hE k).le
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * ∑ j ∈ S, p j * E j :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_feas.1.1 j).1 (hE j).le)
  have hrem_nn : 0 ≤ ∑ t ∈ Finset.univ \ S, p t * E t :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp_feas.1.1 t).1 (hE t).le
  linarith

/-- **Lemma 13** (optimal objective value formulation,
`main.tex:1149-1154`):
for $E_1 \ge \dots \ge E_n > 0$ and strictly increasing $a : \mathrm{Fin}(r) \to \mathrm{Fin}(n)$
with
$r \le n$ and nonempty feasible set for $(\text{P-}a_1,\dots,a_r)$, the optimal objective value of
$(\text{P-}1,2,\dots,r)$ is at least that of $(\text{P-}a_1,\dots,a_r)$. -/
theorem twoPlayerLPOptVal_le_prefixFinset {n r : ℕ} (hr : r ≤ n) {E : Fin n → ℝ}
    (hE : IsPosReward E) (hAnti : Antitone E) {a : Fin r → Fin n} (ha : StrictMono a)
    (hne : (twoPlayerLPFeasibleSet (Finset.univ.image a) E).Nonempty) :
    twoPlayerLPOptVal (Finset.univ.image a) E ≤ twoPlayerLPOptVal (prefixFinset n r) E := by
  rw [twoPlayerLPOptVal_def, twoPlayerLPOptVal_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨⟨p, γ⟩, hfeas, rfl⟩
  obtain ⟨p1, γ1, hp1_feas, hp1_le⟩ :=
    exists_twoPlayerLP1_ge_of_strictMono hr hE hAnti ha hfeas
  have hp1_feas' : (p1, γ1) ∈ twoPlayerLPFeasibleSet (prefixFinset n r) E := by
    rw [mem_twoPlayerLPFeasibleSet_iff]
    rw [mem_twoPlayerLP1FeasibleSet_iff] at hp1_feas
    refine ⟨⟨hp1_feas.1.1, ?_⟩,
      fun j hj ↦ hp1_feas.2.1 j (by rw [mem_prefixFinset_iff] at hj; omega),
      fun t ht ↦ hp1_feas.2.2 t (by rw [mem_prefixFinset_iff] at ht; omega)⟩
    rw [hp1_feas.1.2, card_prefixFinset hr]
  exact le_trans hp1_le (le_csSup (bddAbove_twoPlayerLPObj_image (prefixFinset n r) hE)
    ⟨(p1, γ1), hp1_feas', rfl⟩)

end Papers.arxiv_2402_05300

end
