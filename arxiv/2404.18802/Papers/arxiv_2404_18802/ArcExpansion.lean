module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.Size2Enum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Arc expansion of pattern-avoiding matchings

This module constructs the arc-expansion map `expandMatching` taking a `pattern21`-avoiding
perfect matching `β` of size `m` and per-arc extra weights `w : Fin m → ℕ` to a perfect matching
of size `m + totalExtra w`, proves exact `pattern21` and `pattern321` occurrence counts under
expansion, and establishes injectivity of `expandMatching` on `(β, w)`.

## Main declarations

* `Papers.arxiv_2404_18802.isPattern321Start`,
  `Papers.arxiv_2404_18802.occurrenceCount_pattern321_eq_card_start`,
  `Papers.arxiv_2404_18802.isPattern321Start_iff_isPattern21Start_and`:
  characterization of `pattern321` occurrences as overlapping pairs of `pattern21` occurrences.
* `Papers.arxiv_2404_18802.totalExtra`,
  `Papers.arxiv_2404_18802.expandMatching`:
  expanding each arc `r` of a base matching into `1 + w r` parallel nested arcs.
* `Papers.arxiv_2404_18802.expandMatching_occurrenceCount_pattern21`,
  `Papers.arxiv_2404_18802.expandMatching_occurrenceCount_pattern321`,
  `Papers.arxiv_2404_18802.expandMatching_inj`:
  occurrence counts and injectivity for `expandMatching`.

## Source correspondence

* Section 2.5 (proof of Theorem 2.20)

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2404_18802

section ArcExpansion

/-- Starting point predicate for an occurrence of `pattern321`: `i`, `i + 1`, and `i + 2` are
starting points with `μ(i) = μ(i + 2) + 2` and `μ(i + 1) = μ(i + 2) + 1`. -/
def isPattern321Start {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    Prop :=
  ∃ hi2 : i.1 + 2 < 2 * n,
    i.1 + 2 < (μ.val ⟨i.1 + 2, hi2⟩).1 ∧
    (μ.val i).1 = (μ.val ⟨i.1 + 2, hi2⟩).1 + 2 ∧
    (μ.val ⟨i.1 + 1, by omega⟩).1 = (μ.val ⟨i.1 + 2, hi2⟩).1 + 1

/-- Defining equivalence for `isPattern321Start`. -/
theorem isPattern321Start_def {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) :
    isPattern321Start μ i ↔
      ∃ hi2 : i.1 + 2 < 2 * n,
        i.1 + 2 < (μ.val ⟨i.1 + 2, hi2⟩).1 ∧
        (μ.val i).1 = (μ.val ⟨i.1 + 2, hi2⟩).1 + 2 ∧
        (μ.val ⟨i.1 + 1, by omega⟩).1 = (μ.val ⟨i.1 + 2, hi2⟩).1 + 1 := by rfl

/-- Decidability of `isPattern321Start`. -/
instance instDecidableIsPattern321Start {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) : Decidable (isPattern321Start μ i) :=
  decidable_of_iff
    (∃ hi2 : i.1 + 2 < 2 * n,
      i.1 + 2 < (μ.val ⟨i.1 + 2, hi2⟩).1 ∧
      (μ.val i).1 = (μ.val ⟨i.1 + 2, hi2⟩).1 + 2 ∧
      (μ.val ⟨i.1 + 1, by omega⟩).1 = (μ.val ⟨i.1 + 2, hi2⟩).1 + 1)
    (isPattern321Start_def μ i).symm

/-- `i` satisfies `isPattern321Start μ i` iff `μ` has a `pattern321` occurrence starting at `i`. -/
theorem isPattern321Start_iff_exists {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) :
    isPattern321Start μ i ↔ ∃ j : ℕ, HasOccurrence μ pattern321 i.1 j := by
  constructor
  · rintro ⟨hi2, hlt, heq0, heq1⟩
    refine ⟨(μ.val ⟨i.1 + 2, hi2⟩).1, (hasOccurrence_pattern321_iff μ i.1 _).mpr ?_⟩
    have hlt2n : (μ.val i).1 < 2 * n := (μ.val i).2
    refine ⟨hlt, by omega, i.2, by omega, hi2, heq0, heq1, rfl⟩
  · rintro ⟨j, hj⟩
    rcases (hasOccurrence_pattern321_iff μ i.1 j).mp hj with
      ⟨_, _, hi0, hi1, hi2, h0, h1, h2⟩
    have hfin0 : (⟨i.1, hi0⟩ : Fin (2 * n)) = i := Fin.ext rfl
    rw [hfin0] at h0
    have hfin1 : (⟨i.1 + 1, hi1⟩ : Fin (2 * n)) = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
    rw [hfin1] at h1
    exact ⟨hi2, by omega, by omega, by omega⟩

/-- The number of `pattern321` occurrences in `μ` equals the number of vertices `i` satisfying
`isPattern321Start μ i`. -/
theorem occurrenceCount_pattern321_eq_card_start {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    occurrenceCount μ pattern321 = (Finset.univ.filter (isPattern321Start μ)).card := by
  rw [occurrenceCount_def]
  refine Finset.card_bij (fun ij _ ↦ ij.1) ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isPattern321Start_iff_exists μ ij.1).mpr ⟨ij.2.1, (mem_occurrenceFinset μ _ ij).mp hij⟩
  · intro ij₁ h₁ ij₂ h₂ hfst
    have ho₁ := (mem_occurrenceFinset μ pattern321 ij₁).mp h₁
    have ho₂ := (mem_occurrenceFinset μ pattern321 ij₂).mp h₂
    have h2 : ij₁.2.1 = ij₂.2.1 := ho₁.unique_right (by omega) (hfst ▸ ho₂)
    exact Prod.ext hfst (Fin.ext h2)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases (isPattern321Start_iff_exists μ i).mp hi with ⟨j, hj⟩
    have hlt : j < 2 * n := by have := hj.right_add_le; omega
    exact ⟨(i, ⟨j, hlt⟩), (mem_occurrenceFinset μ pattern321 _).mpr hj, rfl⟩

/-- `i` starts a `pattern321` occurrence iff both `i` and `i + 1` start `pattern21` occurrences. -/
theorem isPattern321Start_iff_isPattern21Start_and {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    isPattern321Start μ i ↔
      ∃ hi1 : i.1 + 1 < 2 * n,
        isPattern21Start μ i ∧ isPattern21Start μ ⟨i.1 + 1, hi1⟩ := by
  constructor
  · rintro ⟨hi2, hlt2, h0, h1⟩
    have hi1 : i.1 + 1 < 2 * n := by omega
    refine ⟨hi1, (isPattern21Start_def μ i).mpr ⟨hi1, by omega, by omega⟩,
      (isPattern21Start_def μ ⟨i.1 + 1, hi1⟩).mpr ⟨hi2, hlt2, ?_⟩⟩
    exact h1
  · rintro ⟨hi1, h21_0, h21_1⟩
    rcases (isPattern21Start_def μ i).mp h21_0 with ⟨hi1', _, h0⟩
    rcases (isPattern21Start_def μ ⟨i.1 + 1, hi1⟩).mp h21_1 with ⟨hi2, hlt2, h1⟩
    have hfin1 : (⟨i.1 + 1, hi1'⟩ : Fin (2 * n)) = ⟨i.1 + 1, hi1⟩ := Fin.ext rfl
    have hfin2 : (⟨(⟨i.1 + 1, hi1⟩ : Fin (2 * n)).1 + 1, hi2⟩ : Fin (2 * n)) =
        ⟨i.1 + 2, by omega⟩ := Fin.ext rfl
    have hfin1' : (⟨i.1 + 1, by omega⟩ : Fin (2 * n)) = ⟨i.1 + 1, hi1⟩ := Fin.ext rfl
    rw [hfin1] at h0
    rw [hfin2] at h1 hlt2
    refine ⟨by omega, hlt2, ?_, ?_⟩
    · omega
    · rw [hfin1']; exact h1

/-- Ordered bijection from `Fin m` to the `m` starting points of a matching `β` of size `m`. -/
def startOrderIso {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m))) :
    Fin m ≃o {x : Fin (2 * m) // isStart β x} :=
  (Finset.orderIsoOfFin (Finset.univ.filter (isStart β)) (card_filter_isStart β)).trans
    (Set.orderIsoOfEq (↑(Finset.univ.filter (isStart β))) (Set.ofPred (isStart β))
      (by ext x; simp))

/-- Arc index of a starting point `x` in `β`. -/
def arcIndexOfStart {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (x : Fin (2 * m)) (hx : isStart β x) : Fin m :=
  (startOrderIso β).symm ⟨x, hx⟩

theorem startOrderIso_arcIndex {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (x : Fin (2 * m)) (hx : isStart β x) :
    ((startOrderIso β (arcIndexOfStart β x hx)).1) = x :=
  congrArg Subtype.val ((startOrderIso β).apply_symm_apply ⟨x, hx⟩)

theorem arcIndexOfStart_startOrderIso {m : ℕ}
    (β : TauCeti.PerfectMatching (Fin (2 * m))) (r : Fin m) :
    arcIndexOfStart β (startOrderIso β r).1 (startOrderIso β r).2 = r :=
  (startOrderIso β).symm_apply_apply r

/-- Expansion multiplicity `1 + w r` assigned to both endpoints of arc `r` in `β`. -/
def vertexWeight {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (x : Fin (2 * m)) : ℕ :=
  if h : isStart β x then 1 + w (arcIndexOfStart β x h)
  else 1 + w (arcIndexOfStart β (β.val x) ((isStart_apply_iff_isEnd β x).mpr
    ((isEnd_iff_not_isStart β x).mpr h)))

theorem vertexWeight_pos {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (x : Fin (2 * m)) : 0 < vertexWeight β w x := by
  dsimp [vertexWeight]
  split_ifs <;> omega

theorem vertexWeight_of_isStart {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) {x : Fin (2 * m)} (hx : isStart β x) :
    vertexWeight β w x = 1 + w (arcIndexOfStart β x hx) := by
  simp only [vertexWeight, hx, ↓reduceDIte]

theorem vertexWeight_apply {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (x : Fin (2 * m)) :
    vertexWeight β w (β.val x) = vertexWeight β w x := by
  by_cases hx : isStart β x
  · have hnx : ¬ isStart β (β.val x) :=
      (isStart_iff_not_isEnd β _).not.mpr (not_not.mpr ((isEnd_apply_iff_isStart β x).mpr hx))
    simp only [vertexWeight, hx, ↓reduceDIte, hnx, β.apply_apply]
  · have hbx : isStart β (β.val x) :=
      (isStart_apply_iff_isEnd β x).mpr ((isEnd_iff_not_isStart β x).mpr hx)
    simp only [vertexWeight, hx, ↓reduceDIte, hbx]

/-- Total number of extra arcs `∑ r, w r` added by expansion. -/
def totalExtra {m : ℕ} (w : Fin m → ℕ) : ℕ :=
  ∑ r : Fin m, w r

/-- Defining equation for `totalExtra`. -/
theorem totalExtra_def {m : ℕ} (w : Fin m → ℕ) :
    totalExtra w = ∑ r : Fin m, w r := by rfl

theorem sum_vertexWeight {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) :
    ∑ x : Fin (2 * m), vertexWeight β w x = 2 * (m + totalExtra w) := by
  let S := Finset.univ.filter (isStart β)
  let E := Finset.univ.filter (isEnd β)
  have hdisj : Disjoint S E := by
    rw [Finset.disjoint_filter]
    intro x _ hs he
    exact (isStart_iff_not_isEnd β x).mp hs he
  have hunion : S ∪ E = Finset.univ := by
    ext x
    simp only [S, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [isEnd_iff_not_isStart]
    exact em _
  rw [← hunion, Finset.sum_union hdisj]
  have hS_sum : ∑ x ∈ S, vertexWeight β w x = m + totalExtra w := by
    have hbij : ∑ x ∈ S, vertexWeight β w x = ∑ r : Fin m, (1 + w r) := by
      refine Finset.sum_bij (fun x hx ↦ arcIndexOfStart β x (Finset.mem_filter.mp hx).2)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb heq
        have ha' := startOrderIso_arcIndex β a (Finset.mem_filter.mp ha).2
        have hb' := startOrderIso_arcIndex β b (Finset.mem_filter.mp hb).2
        rw [heq] at ha'
        exact ha'.symm.trans hb'
      · intro r _
        exact ⟨(startOrderIso β r).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (startOrderIso β r).2⟩,
          arcIndexOfStart_startOrderIso β r⟩
      · intro x hx
        have hxs : isStart β x := (Finset.mem_filter.mp hx).2
        exact vertexWeight_of_isStart β w hxs
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, totalExtra]
  have hE_sum : ∑ x ∈ E, vertexWeight β w x = ∑ x ∈ S, vertexWeight β w x := by
    refine Finset.sum_bij (fun x _ ↦ β.val x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, E, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (isStart_apply_iff_isEnd β x).mpr hx
    · intro a _ b _ heq; exact β.val.injective heq
    · intro y hy
      simp only [S, E, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨β.val y, (isEnd_apply_iff_isStart β y).mpr hy, β.apply_apply y⟩
    · intro x _
      exact (vertexWeight_apply β w x).symm
  rw [hE_sum, hS_sum]
  omega

/-- Index equivalence flattening the expanded vertex blocks `(x, k)` onto
`Fin (2 * (m + totalExtra w))`. -/
def expandFinEquiv {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) :
    ((x : Fin (2 * m)) × Fin (vertexWeight β w x)) ≃ Fin (2 * (m + totalExtra w)) :=
  finSigmaFinEquiv.trans (finCongr (sum_vertexWeight β w))

theorem expandFinEquiv_val {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (p : (x : Fin (2 * m)) × Fin (vertexWeight β w x)) :
    (expandFinEquiv β w p).1 =
      (∑ i : Fin p.1.1, vertexWeight β w (Fin.castLE p.1.2.le i)) + p.2.1 := by
  change ((finCongr (sum_vertexWeight β w)) (finSigmaFinEquiv p)).1 = _
  rw [finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]

theorem expandFinEquiv_lt_iff {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (a b : (x : Fin (2 * m)) × Fin (vertexWeight β w x)) :
    expandFinEquiv β w a < expandFinEquiv β w b ↔
      (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1)) := by
  rcases a with ⟨⟨xa, ha⟩, ⟨ka, hka⟩⟩
  rcases b with ⟨⟨xb, hb⟩, ⟨kb, hkb⟩⟩
  rw [Fin.lt_def, expandFinEquiv_val, expandFinEquiv_val]
  dsimp
  have hsum_step : ∀ x y : ℕ, (hx : x < 2 * m) → (hy : y < 2 * m) → x < y →
      (∑ i : Fin x, vertexWeight β w (Fin.castLE hx.le i)) + vertexWeight β w ⟨x, hx⟩ ≤
        ∑ i : Fin y, vertexWeight β w (Fin.castLE hy.le i) := by
    intro x y hx hy hxy
    have hsplit : ∑ i : Fin y, vertexWeight β w (Fin.castLE hy.le i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin y ↦ i.1 < x),
          vertexWeight β w (Fin.castLE hy.le i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin y ↦ x ≤ i.1),
          vertexWeight β w (Fin.castLE hy.le i) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin y ↦ i.1 < x)]
      congr 2
      ext i
      simp [not_lt]
    have hfirst : ∑ i ∈ Finset.univ.filter (fun i : Fin y ↦ i.1 < x),
        vertexWeight β w (Fin.castLE hy.le i) =
        ∑ i : Fin x, vertexWeight β w (Fin.castLE hx.le i) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (fun z : Fin x ↦ z.1) h)
      · intro i _
        exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩
      · intro i _; rfl
    have hx_mem : (⟨x, hxy⟩ : Fin y) ∈ Finset.univ.filter (fun i : Fin y ↦ x ≤ i.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have hsecond : vertexWeight β w ⟨x, hx⟩ ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin y ↦ x ≤ i.1),
          vertexWeight β w (Fin.castLE hy.le i) :=
      Finset.single_le_sum (f := fun i : Fin y ↦ vertexWeight β w (Fin.castLE hy.le i))
        (fun _ _ ↦ Nat.zero_le _) hx_mem
    rw [hsplit, hfirst]
    omega
  constructor
  · intro hlt
    rcases lt_trichotomy xa xb with hxab | rfl | hxba
    · exact Or.inl (Fin.lt_def.mpr hxab)
    · exact Or.inr ⟨rfl, by omega⟩
    · have hle := hsum_step xb xa hb ha hxba
      omega
  · rintro (hx | ⟨hxeq, hk⟩)
    · have hle := hsum_step xa xb ha hb (Fin.lt_def.mp hx)
      omega
    · have hxeq' : xa = xb := congrArg Fin.val hxeq
      subst hxeq'
      omega

private theorem expandFinEquiv_val_add_one {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (x : Fin (2 * m)) (k : Fin (vertexWeight β w x)) :
    ∀ hk1 : k.1 + 1 < vertexWeight β w x,
      (expandFinEquiv β w ⟨x, ⟨k.1 + 1, hk1⟩⟩).1 = (expandFinEquiv β w ⟨x, k⟩).1 + 1 := by
  intro hk1
  rw [expandFinEquiv_val, expandFinEquiv_val]
  dsimp
  omega

private theorem expandFinEquiv_val_succ_block {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (x : Fin (2 * m)) (hx1 : x.1 + 1 < 2 * m) :
    (expandFinEquiv β w ⟨⟨x.1 + 1, hx1⟩, ⟨0, vertexWeight_pos β w _⟩⟩).1 =
      (expandFinEquiv β w ⟨x, ⟨vertexWeight β w x - 1,
        Nat.sub_lt (vertexWeight_pos β w x) Nat.zero_lt_one⟩⟩).1 + 1 := by
  rw [expandFinEquiv_val, expandFinEquiv_val]
  dsimp
  have hsum : ∑ i : Fin (x.1 + 1), vertexWeight β w (Fin.castLE hx1.le i) =
      (∑ i : Fin x.1, vertexWeight β w (Fin.castLE x.2.le i)) + vertexWeight β w x := by
    rw [Fin.sum_univ_castSucc]
    congr 1
  rw [hsum]
  have hp := vertexWeight_pos β w x
  omega

/-- Auxiliary involution on the expanded sigma type: sends `(x, k)` to `(β x, weight x - 1 - k)`. -/
def expandSigmaInv {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (p : (x : Fin (2 * m)) × Fin (vertexWeight β w x)) :
    (x : Fin (2 * m)) × Fin (vertexWeight β w x) :=
  ⟨β.val p.1, ⟨vertexWeight β w p.1 - 1 - p.2.1, by
    rw [vertexWeight_apply]
    omega⟩⟩

theorem expandSigmaInv_eq {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (x : Fin (2 * m)) (k : Fin (vertexWeight β w x))
    (j : Fin (vertexWeight β w (β.val x)))
    (hj : j.1 = vertexWeight β w x - 1 - k.1) :
    expandSigmaInv β w ⟨x, k⟩ = ⟨β.val x, j⟩ := by
  refine Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr ?_)
  exact hj.symm

theorem expandSigmaInv_involutive {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) : Function.Involutive (expandSigmaInv β w) := fun ⟨x, k⟩ ↦ by
  dsimp [expandSigmaInv]
  have hfst : β.val (β.val x) = x := β.apply_apply x
  refine Sigma.ext hfst ?_
  have hwt : vertexWeight β w (β.val (β.val x)) = vertexWeight β w x := congrArg _ hfst
  have h_eq : vertexWeight β w (β.val x) - 1 - (vertexWeight β w x - 1 - k.1) = k.1 := by
    rw [vertexWeight_apply]
    have hk := k.2
    omega
  exact (Fin.heq_ext_iff hwt).mpr h_eq

theorem expandSigmaInv_ne {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (p : (x : Fin (2 * m)) × Fin (vertexWeight β w x)) :
    expandSigmaInv β w p ≠ p := by
  intro heq
  have h1 := congrArg Sigma.fst heq
  exact β.apply_ne p.1 h1

/-- Expanded perfect matching of size `m + ∑ w` obtained from `β` by duplicating arc `r` into a
stack of `1 + w r` parallel nested arcs. -/
def expandMatching {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) : TauCeti.PerfectMatching (Fin (2 * (m + totalExtra w))) :=
  TauCeti.PerfectMatching.congr (expandFinEquiv β w)
    (TauCeti.PerfectMatching.ofInvolutive (expandSigmaInv_involutive β w) (expandSigmaInv_ne β w))

theorem expandMatching_val_apply {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (p : (x : Fin (2 * m)) × Fin (vertexWeight β w x)) :
    (expandMatching β w).val (expandFinEquiv β w p) =
      expandFinEquiv β w (expandSigmaInv β w p) := by
  rw [expandMatching, TauCeti.PerfectMatching.congr_val_apply_apply,
    TauCeti.PerfectMatching.ofInvolutive_apply]

theorem isStart_expandMatching_iff {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (p : (x : Fin (2 * m)) × Fin (vertexWeight β w x)) :
    isStart (expandMatching β w) (expandFinEquiv β w p) ↔ isStart β p.1 := by
  rw [isStart_iff, expandMatching_val_apply, expandFinEquiv_lt_iff]
  dsimp [expandSigmaInv]
  rw [isStart_iff]
  constructor
  · rintro (hlt | ⟨heq, _⟩)
    · exact hlt
    · exact absurd heq.symm (β.apply_ne p.1)
  · intro hlt
    exact Or.inl hlt

private theorem expandFinEquiv_symm_add_one {m : ℕ} (β : TauCeti.PerfectMatching (Fin (2 * m)))
    (w : Fin m → ℕ) (x : Fin (2 * m)) (k : Fin (vertexWeight β w x)) :
    ∀ hlt : (expandFinEquiv β w ⟨x, k⟩).1 + 1 < 2 * (m + totalExtra w),
      (⟨(expandFinEquiv β w ⟨x, k⟩).1 + 1, hlt⟩ : Fin (2 * (m + totalExtra w))) =
        if hk1 : k.1 + 1 < vertexWeight β w x then
          expandFinEquiv β w ⟨x, ⟨k.1 + 1, hk1⟩⟩
        else
          expandFinEquiv β w ⟨⟨x.1 + 1, by
            by_contra hxge
            have hklast : k.1 = vertexWeight β w x - 1 := by have := k.2; omega
            have htot := sum_vertexWeight β w
            have hlast_val : (expandFinEquiv β w ⟨x, k⟩).1 + 1 = 2 * (m + totalExtra w) := by
              rw [expandFinEquiv_val, ← htot, hklast]
              dsimp
              have hsplit : ∑ y : Fin (2 * m), vertexWeight β w y =
                  (∑ i : Fin x.1, vertexWeight β w (Fin.castLE x.2.le i)) +
                    vertexWeight β w x := by
                let f0 : Fin (x.1 + 1) → ℕ := fun i ↦ vertexWeight β w ⟨i.1, by omega⟩
                have heq_sum : ∑ y : Fin (2 * m), vertexWeight β w y =
                    ∑ i : Fin (x.1 + 1), f0 i := by
                  refine Finset.sum_bij (fun y _ ↦ ⟨y.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
                    (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin (x.1 + 1) ↦ z.1) h))
                    (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                    (fun _ _ ↦ rfl)
                rw [heq_sum, Fin.sum_univ_castSucc]
                congr 1
              rw [hsplit]
              omega
            omega⟩, ⟨0, vertexWeight_pos β w _⟩⟩ := by
  intro hlt
  split_ifs with hk1
  · exact Fin.ext (expandFinEquiv_val_add_one β w x k hk1).symm
  · have hx1 : x.1 + 1 < 2 * m := by
      by_contra hxge
      have hklast : k.1 = vertexWeight β w x - 1 := by have := k.2; omega
      have htot := sum_vertexWeight β w
      rw [expandFinEquiv_val, hklast] at hlt
      dsimp at hlt
      have hsplit : ∑ y : Fin (2 * m), vertexWeight β w y =
          (∑ i : Fin x.1, vertexWeight β w (Fin.castLE x.2.le i)) + vertexWeight β w x := by
        let f0 : Fin (x.1 + 1) → ℕ := fun i ↦ vertexWeight β w ⟨i.1, by omega⟩
        have heq_sum : ∑ y : Fin (2 * m), vertexWeight β w y = ∑ i : Fin (x.1 + 1), f0 i := by
          refine Finset.sum_bij (fun y _ ↦ ⟨y.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin (x.1 + 1) ↦ z.1) h))
            (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [heq_sum, Fin.sum_univ_castSucc]
        congr 1
      have hp := vertexWeight_pos β w x
      omega
    apply Fin.ext
    have h1 := expandFinEquiv_val_succ_block β w x hx1
    have hk_eq : (⟨vertexWeight β w x - 1, Nat.sub_lt (vertexWeight_pos β w x) Nat.zero_lt_one⟩ :
        Fin (vertexWeight β w x)) = k := Fin.ext (by dsimp; have := k.2; omega)
    have hfin : (⟨x, ⟨vertexWeight β w x - 1,
        Nat.sub_lt (vertexWeight_pos β w x) Nat.zero_lt_one⟩⟩ :
        (y : Fin (2 * m)) × Fin (vertexWeight β w y)) = ⟨x, k⟩ :=
      congrArg (Sigma.mk x) hk_eq
    rw [hfin] at h1
    exact h1.symm

private theorem sigma_snd_val_eq_of_eq {α : Type*} {f : α → ℕ}
    {a b : (x : α) × Fin (f x)} (h : a = b) : a.2.1 = b.2.1 := by
  subst h; rfl

theorem isPattern21Start_expandMatching_iff {m : ℕ}
    (β : TauCeti.PerfectMatching (Fin (2 * m))) (hβ : occurrenceCount β pattern21 = 0)
    (w : Fin m → ℕ) (x : Fin (2 * m)) (k : Fin (vertexWeight β w x)) :
    isPattern21Start (expandMatching β w) (expandFinEquiv β w ⟨x, k⟩) ↔
      isStart β x ∧ k.1 + 1 < vertexWeight β w x := by
  have hβ_no : ∀ z : Fin (2 * m), ¬ isPattern21Start β z := by
    intro z hz
    obtain ⟨j, hj⟩ := (isPattern21Start_iff_exists β z).mp hz
    exact ((occurrenceCount_eq_zero_iff (by omega) β pattern21).mp hβ) z.1 j hj
  rw [isPattern21Start_def]
  constructor
  · rintro ⟨hlt, hnext_lt, heq⟩
    have hsucc := expandFinEquiv_symm_add_one β w x k hlt
    by_cases hk1 : k.1 + 1 < vertexWeight β w x
    · simp only [hk1, ↓reduceDIte] at hsucc
      have hstart_next : isStart (expandMatching β w)
          (expandFinEquiv β w ⟨x, ⟨k.1 + 1, hk1⟩⟩) := by
        rw [isStart_iff, Fin.lt_def, ← hsucc]
        exact hnext_lt
      exact ⟨(isStart_expandMatching_iff β w ⟨x, ⟨k.1 + 1, hk1⟩⟩).mp hstart_next, hk1⟩
    · exfalso
      simp only [hk1, ↓reduceDIte] at hsucc
      set x' : Fin (2 * m) := ⟨x.1 + 1, by
        by_contra hxge
        have hklast : k.1 = vertexWeight β w x - 1 := by have := k.2; omega
        have htot := sum_vertexWeight β w
        rw [expandFinEquiv_val, hklast] at hlt
        dsimp at hlt
        have hsplit : ∑ y : Fin (2 * m), vertexWeight β w y =
            (∑ i : Fin x.1, vertexWeight β w (Fin.castLE x.2.le i)) + vertexWeight β w x := by
          let f0 : Fin (x.1 + 1) → ℕ := fun i ↦ vertexWeight β w ⟨i.1, by omega⟩
          have heq_sum : ∑ y : Fin (2 * m), vertexWeight β w y = ∑ i : Fin (x.1 + 1), f0 i := by
            refine Finset.sum_bij (fun y _ ↦ ⟨y.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin (x.1 + 1) ↦ z.1) h))
              (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ ↦ rfl)
          rw [heq_sum, Fin.sum_univ_castSucc]
          congr 1
        have hp := vertexWeight_pos β w x
        omega⟩
      have hx'_start : isStart β x' := by
        have hs : isStart (expandMatching β w)
            (expandFinEquiv β w ⟨x', ⟨0, vertexWeight_pos β w x'⟩⟩) := by
          rw [isStart_iff, Fin.lt_def, ← hsucc]
          exact hnext_lt
        exact (isStart_expandMatching_iff β w ⟨x', ⟨0, vertexWeight_pos β w x'⟩⟩).mp hs
      have happly1 : ((expandMatching β w).val (expandFinEquiv β w ⟨x, k⟩)).1 =
          ((expandMatching β w).val
            (expandFinEquiv β w ⟨x', ⟨0, vertexWeight_pos β w x'⟩⟩)).1 + 1 := by
        simpa only [← hsucc] using heq
      rw [expandMatching_val_apply, expandMatching_val_apply] at happly1
      dsimp [expandSigmaInv] at happly1
      have hk_last : k.1 = vertexWeight β w x - 1 := by have := k.2; omega
      have hidx_zero_val : vertexWeight β w x - 1 - k.1 = 0 := by omega
      have hidx_top_val : vertexWeight β w x' - 1 - 0 = vertexWeight β w x' - 1 := by omega
      have hwxp := vertexWeight_pos β w x
      have hwxp' := vertexWeight_pos β w x'
      have hwa : vertexWeight β w (β.val x) = vertexWeight β w x := vertexWeight_apply β w x
      have hwa' : vertexWeight β w (β.val x') = vertexWeight β w x' := vertexWeight_apply β w x'
      have hzero_val : (expandFinEquiv β w ⟨β.val x, ⟨vertexWeight β w x - 1 - k.1, by
            rw [vertexWeight_apply]; omega⟩⟩).1 =
          (expandFinEquiv β w ⟨β.val x, ⟨0, by rw [vertexWeight_apply]; exact hwxp⟩⟩).1 :=
        congrArg Fin.val (congrArg (expandFinEquiv β w)
          (Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hidx_zero_val)))
      have happly1' :
          (expandFinEquiv β w ⟨β.val x, ⟨0, by rw [vertexWeight_apply]; exact hwxp⟩⟩).1 =
          (expandFinEquiv β w ⟨β.val x', ⟨vertexWeight β w x' - 1, by
            rw [vertexWeight_apply]; omega⟩⟩).1 + 1 := by
        rw [← hzero_val]
        exact happly1
      have hlt_exp : expandFinEquiv β w ⟨β.val x',
          ⟨vertexWeight β w x' - 1, by rw [vertexWeight_apply]; omega⟩⟩ <
          expandFinEquiv β w ⟨β.val x, ⟨0, by rw [vertexWeight_apply]; exact hwxp⟩⟩ := by
        rw [Fin.lt_def]
        omega
      rw [expandFinEquiv_lt_iff] at hlt_exp
      have hβx'_lt_βx : β.val x' < β.val x := by
        rcases hlt_exp with hltb | ⟨heqb, _⟩
        · exact hltb
        · have hxx : x' = x := β.val.injective heqb
          have := congrArg Fin.val hxx
          dsimp [x'] at this
          omega
      have hlt_step : (expandFinEquiv β w ⟨β.val x',
          ⟨vertexWeight β w x' - 1, by rw [vertexWeight_apply]; omega⟩⟩).1 + 1 <
          2 * (m + totalExtra w) := by
        have hlt2 := (expandFinEquiv β w ⟨β.val x, ⟨0, by rw [vertexWeight_apply]; exact hwxp⟩⟩).2
        omega
      have hfin_next := expandFinEquiv_symm_add_one β w (β.val x')
        ⟨vertexWeight β w x' - 1, by rw [vertexWeight_apply]; omega⟩ hlt_step
      have hnot_inner : ¬ ((vertexWeight β w x' - 1) + 1 < vertexWeight β w (β.val x')) := by
        omega
      simp only [hnot_inner, ↓reduceDIte] at hfin_next
      have hblock_eq : expandFinEquiv β w ⟨β.val x, ⟨0, by rw [vertexWeight_apply]; exact hwxp⟩⟩ =
          expandFinEquiv β w ⟨⟨(β.val x').1 + 1, by
            by_contra hxge
            have htot := sum_vertexWeight β w
            have hlast : (expandFinEquiv β w ⟨β.val x',
                ⟨vertexWeight β w x' - 1, by rw [vertexWeight_apply]; omega⟩⟩).1 + 1 =
                2 * (m + totalExtra w) := by
              rw [expandFinEquiv_val, ← htot]
              dsimp
              have hsplit : ∑ y : Fin (2 * m), vertexWeight β w y =
                  (∑ i : Fin (β.val x').1, vertexWeight β w (Fin.castLE (β.val x').2.le i)) +
                    vertexWeight β w (β.val x') := by
                let f0 : Fin ((β.val x').1 + 1) → ℕ := fun i ↦ vertexWeight β w ⟨i.1, by omega⟩
                have heq_sum : ∑ y : Fin (2 * m), vertexWeight β w y =
                    ∑ i : Fin ((β.val x').1 + 1), f0 i := by
                  refine Finset.sum_bij (fun y _ ↦ ⟨y.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
                    (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin ((β.val x').1 + 1) ↦ z.1) h))
                    (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                    (fun _ _ ↦ rfl)
                rw [heq_sum, Fin.sum_univ_castSucc]
                congr 1
              rw [hsplit]
              omega
            omega⟩, ⟨0, vertexWeight_pos β w _⟩⟩ := by
        rw [← hfin_next]
        exact Fin.ext happly1'
      have hinj := (expandFinEquiv β w).injective hblock_eq
      have hβx_eq : (β.val x).1 = (β.val x').1 + 1 :=
        congrArg Fin.val (congrArg Sigma.fst hinj)
      have hx'_lt_βx' : x'.1 < (β.val x').1 := Fin.lt_def.mp ((isStart_iff β x').mp hx'_start)
      exact hβ_no x ((isPattern21Start_def β x).mpr ⟨x'.2, by omega, hβx_eq⟩)
  · rintro ⟨hx, hk1⟩
    have hlt : (expandFinEquiv β w ⟨x, k⟩).1 + 1 < 2 * (m + totalExtra w) := by
      have h1 := expandFinEquiv_val_add_one β w x k hk1
      rw [← h1]
      exact (expandFinEquiv β w ⟨x, ⟨k.1 + 1, hk1⟩⟩).2
    have hsucc := expandFinEquiv_symm_add_one β w x k hlt
    simp only [hk1, ↓reduceDIte] at hsucc
    refine ⟨hlt, ?_, ?_⟩
    · have hs : isStart (expandMatching β w) (expandFinEquiv β w ⟨x, ⟨k.1 + 1, hk1⟩⟩) :=
        (isStart_expandMatching_iff β w ⟨x, ⟨k.1 + 1, hk1⟩⟩).mpr hx
      rw [← hsucc] at hs
      exact Fin.lt_def.mp ((isStart_iff _ _).mp hs)
    · rw [hsucc, expandMatching_val_apply, expandMatching_val_apply]
      dsimp [expandSigmaInv]
      have hwx : vertexWeight β w (β.val x) = vertexWeight β w x := vertexWeight_apply β w x
      have hlt_b : vertexWeight β w x - 1 - (k.1 + 1) + 1 < vertexWeight β w (β.val x) := by omega
      have hadd := expandFinEquiv_val_add_one β w (β.val x)
        ⟨vertexWeight β w x - 1 - (k.1 + 1), by omega⟩ hlt_b
      have hfin : (⟨vertexWeight β w x - 1 - (k.1 + 1) + 1, hlt_b⟩ :
          Fin (vertexWeight β w (β.val x))) =
          ⟨vertexWeight β w x - 1 - k.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at hadd
      exact hadd

/-- Expanding a `pattern21`-avoiding matching with weights `w` produces `∑ w` occurrences of
`pattern21`. -/
theorem expandMatching_occurrenceCount_pattern21 {m : ℕ}
    (β : TauCeti.PerfectMatching (Fin (2 * m))) (hβ : occurrenceCount β pattern21 = 0)
    (w : Fin m → ℕ) :
    occurrenceCount (expandMatching β w) pattern21 = totalExtra w := by
  rw [occurrenceCount_pattern21_eq_card_start]
  have hbij : (Finset.univ.filter (isPattern21Start (expandMatching β w))).card =
      ((Finset.univ : Finset (Fin m)).sigma fun r ↦ Finset.range (w r)).card := by
    refine Finset.card_bij
      (fun v hv ↦ ⟨arcIndexOfStart β ((expandFinEquiv β w).symm v).1 (by
        have hp := (Finset.mem_filter.mp hv).2
        have hv_eq : expandFinEquiv β w ((expandFinEquiv β w).symm v) = v :=
          (expandFinEquiv β w).apply_symm_apply v
        rw [← hv_eq] at hp
        exact ((isPattern21Start_expandMatching_iff β hβ w _ _).mp hp).1),
        ((expandFinEquiv β w).symm v).2.1⟩) ?_ ?_ ?_
    · intro v hv
      have hp := (Finset.mem_filter.mp hv).2
      have hv_eq : expandFinEquiv β w ((expandFinEquiv β w).symm v) = v :=
        (expandFinEquiv β w).apply_symm_apply v
      rw [← hv_eq] at hp
      obtain ⟨hxs, hk1⟩ := (isPattern21Start_expandMatching_iff β hβ w
        ((expandFinEquiv β w).symm v).1 ((expandFinEquiv β w).symm v).2).mp hp
      rw [Finset.mem_sigma, Finset.mem_range]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp
      have hk_lt : ((expandFinEquiv β w).symm v).2.1 + 1 <
          1 + w (arcIndexOfStart β ((expandFinEquiv β w).symm v).1 hxs) :=
        lt_of_lt_of_eq hk1 (vertexWeight_of_isStart β w hxs)
      omega
    · intro v₁ hv₁ v₂ hv₂ heq
      have hp₁ := (Finset.mem_filter.mp hv₁).2
      have hp₂ := (Finset.mem_filter.mp hv₂).2
      have h1_eq : expandFinEquiv β w ((expandFinEquiv β w).symm v₁) = v₁ :=
        (expandFinEquiv β w).apply_symm_apply v₁
      have h2_eq : expandFinEquiv β w ((expandFinEquiv β w).symm v₂) = v₂ :=
        (expandFinEquiv β w).apply_symm_apply v₂
      have hs₁ := ((isPattern21Start_expandMatching_iff β hβ w _ _).mp (h1_eq ▸ hp₁)).1
      have hs₂ := ((isPattern21Start_expandMatching_iff β hβ w _ _).mp (h2_eq ▸ hp₂)).1
      have hfst : arcIndexOfStart β ((expandFinEquiv β w).symm v₁).1 hs₁ =
          arcIndexOfStart β ((expandFinEquiv β w).symm v₂).1 hs₂ :=
        Fin.ext (congrArg Fin.val (congrArg Sigma.fst heq))
      have hx_eq : ((expandFinEquiv β w).symm v₁).1 = ((expandFinEquiv β w).symm v₂).1 := by
        have e1 := startOrderIso_arcIndex β ((expandFinEquiv β w).symm v₁).1 hs₁
        have e2 := startOrderIso_arcIndex β ((expandFinEquiv β w).symm v₂).1 hs₂
        rw [hfst] at e1
        exact e1.symm.trans e2
      have hwt : vertexWeight β w ((expandFinEquiv β w).symm v₁).1 =
          vertexWeight β w ((expandFinEquiv β w).symm v₂).1 := congrArg _ hx_eq
      have hsnd_val : ((expandFinEquiv β w).symm v₁).2.1 = ((expandFinEquiv β w).symm v₂).2.1 :=
        congrArg Sigma.snd heq
      have hp_eq : (expandFinEquiv β w).symm v₁ = (expandFinEquiv β w).symm v₂ :=
        Sigma.ext hx_eq ((Fin.heq_ext_iff hwt).mpr hsnd_val)
      exact (expandFinEquiv β w).symm.injective hp_eq
    · intro p hrk
      rcases p with ⟨r, k⟩
      rw [Finset.mem_sigma, Finset.mem_range] at hrk
      dsimp at hrk
      let x : Fin (2 * m) := (startOrderIso β r).1
      have hxs : isStart β x := (startOrderIso β r).2
      have hwt := vertexWeight_of_isStart β w hxs
      rw [arcIndexOfStart_startOrderIso] at hwt
      have hk_lt : k < vertexWeight β w x := by rw [hwt]; omega
      have hk1 : k + 1 < vertexWeight β w x := by rw [hwt]; omega
      refine ⟨expandFinEquiv β w ⟨x, ⟨k, hk_lt⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (isPattern21Start_expandMatching_iff β hβ w x ⟨k, hk_lt⟩).mpr ⟨hxs, hk1⟩
      · have hp_eq : (expandFinEquiv β w).symm (expandFinEquiv β w ⟨x, ⟨k, hk_lt⟩⟩) =
            ⟨x, ⟨k, hk_lt⟩⟩ :=
          (expandFinEquiv β w).symm_apply_apply _
        have hfst_eq : ((expandFinEquiv β w).symm (expandFinEquiv β w ⟨x, ⟨k, hk_lt⟩⟩)).1 = x :=
          congrArg Sigma.fst hp_eq
        refine Sigma.ext ?_ ?_
        · dsimp
          have harc : ∀ (y : Fin (2 * m)) (hy : isStart β y), y = x →
              arcIndexOfStart β y hy = r := by
            intro y hy hyx
            subst hyx
            exact arcIndexOfStart_startOrderIso β r
          exact harc _ _ hfst_eq
        · refine heq_of_eq ?_
          dsimp
          exact sigma_snd_val_eq_of_eq hp_eq
  rw [hbij, Finset.card_sigma]
  simp only [Finset.card_range, totalExtra]

/-- Expanding a `pattern21`-avoiding matching with weights `w` produces `∑ r, (w r - 1)`
occurrences of `pattern321`. -/
theorem expandMatching_occurrenceCount_pattern321 {m : ℕ}
    (β : TauCeti.PerfectMatching (Fin (2 * m))) (hβ : occurrenceCount β pattern21 = 0)
    (w : Fin m → ℕ) :
    occurrenceCount (expandMatching β w) pattern321 = ∑ r : Fin m, (w r - 1) := by
  rw [occurrenceCount_pattern321_eq_card_start]
  have hbij : (Finset.univ.filter (isPattern321Start (expandMatching β w))).card =
      ((Finset.univ : Finset (Fin m)).sigma fun r ↦ Finset.range (w r - 1)).card := by
    refine Finset.card_bij
      (fun v hv ↦ ⟨arcIndexOfStart β ((expandFinEquiv β w).symm v).1 (by
        have hp3 := (Finset.mem_filter.mp hv).2
        obtain ⟨_, hp2, _⟩ := (isPattern321Start_iff_isPattern21Start_and _ v).mp hp3
        have hv_eq : expandFinEquiv β w ((expandFinEquiv β w).symm v) = v :=
          (expandFinEquiv β w).apply_symm_apply v
        rw [← hv_eq] at hp2
        exact ((isPattern21Start_expandMatching_iff β hβ w _ _).mp hp2).1),
        ((expandFinEquiv β w).symm v).2.1⟩) ?_ ?_ ?_
    · intro v hv
      have hp3 := (Finset.mem_filter.mp hv).2
      obtain ⟨hlt, hp2, hp2_next⟩ := (isPattern321Start_iff_isPattern21Start_and _ v).mp hp3
      have hv_eq : expandFinEquiv β w ((expandFinEquiv β w).symm v) = v :=
        (expandFinEquiv β w).apply_symm_apply v
      rw [← hv_eq] at hp2
      obtain ⟨hxs, hk1⟩ := (isPattern21Start_expandMatching_iff β hβ w
        ((expandFinEquiv β w).symm v).1 ((expandFinEquiv β w).symm v).2).mp hp2
      have hsucc := expandFinEquiv_symm_add_one β w
        ((expandFinEquiv β w).symm v).1 ((expandFinEquiv β w).symm v).2
        (by rw [hv_eq]; exact hlt)
      have hv_next : (⟨v.1 + 1, hlt⟩ : Fin (2 * (m + totalExtra w))) =
          expandFinEquiv β w ⟨((expandFinEquiv β w).symm v).1,
            ⟨((expandFinEquiv β w).symm v).2.1 + 1, hk1⟩⟩ := by
        simp only [hk1, ↓reduceDIte] at hsucc
        have hv_val : (expandFinEquiv β w ((expandFinEquiv β w).symm v)).1 = v.1 :=
          congrArg Fin.val hv_eq
        have hstep : (expandFinEquiv β w ⟨((expandFinEquiv β w).symm v).1,
            ((expandFinEquiv β w).symm v).2⟩).1 = v.1 := hv_val
        apply Fin.ext
        rw [← congrArg Fin.val hsucc]
        dsimp
        omega
      rw [hv_next] at hp2_next
      obtain ⟨_, hk2⟩ := (isPattern21Start_expandMatching_iff β hβ w
        ((expandFinEquiv β w).symm v).1 ⟨((expandFinEquiv β w).symm v).2.1 + 1, hk1⟩).mp
        hp2_next
      rw [Finset.mem_sigma, Finset.mem_range]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp
      have hk2_lt : ((expandFinEquiv β w).symm v).2.1 + 1 + 1 <
          1 + w (arcIndexOfStart β ((expandFinEquiv β w).symm v).1 hxs) :=
        lt_of_lt_of_eq hk2 (vertexWeight_of_isStart β w hxs)
      omega
    · intro v₁ hv₁ v₂ hv₂ heq
      have hp₁ := (Finset.mem_filter.mp hv₁).2
      have hp₂ := (Finset.mem_filter.mp hv₂).2
      obtain ⟨_, hp2₁, _⟩ := (isPattern321Start_iff_isPattern21Start_and _ v₁).mp hp₁
      obtain ⟨_, hp2₂, _⟩ := (isPattern321Start_iff_isPattern21Start_and _ v₂).mp hp₂
      have h1_eq : expandFinEquiv β w ((expandFinEquiv β w).symm v₁) = v₁ :=
        (expandFinEquiv β w).apply_symm_apply v₁
      have h2_eq : expandFinEquiv β w ((expandFinEquiv β w).symm v₂) = v₂ :=
        (expandFinEquiv β w).apply_symm_apply v₂
      have hs₁ := ((isPattern21Start_expandMatching_iff β hβ w _ _).mp (h1_eq ▸ hp2₁)).1
      have hs₂ := ((isPattern21Start_expandMatching_iff β hβ w _ _).mp (h2_eq ▸ hp2₂)).1
      have hfst : arcIndexOfStart β ((expandFinEquiv β w).symm v₁).1 hs₁ =
          arcIndexOfStart β ((expandFinEquiv β w).symm v₂).1 hs₂ :=
        Fin.ext (congrArg Fin.val (congrArg Sigma.fst heq))
      have hx_eq : ((expandFinEquiv β w).symm v₁).1 = ((expandFinEquiv β w).symm v₂).1 := by
        have e1 := startOrderIso_arcIndex β ((expandFinEquiv β w).symm v₁).1 hs₁
        have e2 := startOrderIso_arcIndex β ((expandFinEquiv β w).symm v₂).1 hs₂
        rw [hfst] at e1
        exact e1.symm.trans e2
      have hwt : vertexWeight β w ((expandFinEquiv β w).symm v₁).1 =
          vertexWeight β w ((expandFinEquiv β w).symm v₂).1 := congrArg _ hx_eq
      have hsnd_val : ((expandFinEquiv β w).symm v₁).2.1 = ((expandFinEquiv β w).symm v₂).2.1 :=
        congrArg Sigma.snd heq
      have hp_eq : (expandFinEquiv β w).symm v₁ = (expandFinEquiv β w).symm v₂ :=
        Sigma.ext hx_eq ((Fin.heq_ext_iff hwt).mpr hsnd_val)
      exact (expandFinEquiv β w).symm.injective hp_eq
    · intro p hrk
      rcases p with ⟨r, k⟩
      rw [Finset.mem_sigma, Finset.mem_range] at hrk
      dsimp at hrk
      let x : Fin (2 * m) := (startOrderIso β r).1
      have hxs : isStart β x := (startOrderIso β r).2
      have hwt := vertexWeight_of_isStart β w hxs
      rw [arcIndexOfStart_startOrderIso] at hwt
      have hk_lt : k < vertexWeight β w x := by rw [hwt]; omega
      have hk1 : k + 1 < vertexWeight β w x := by rw [hwt]; omega
      have hk2 : k + 2 < vertexWeight β w x := by rw [hwt]; omega
      refine ⟨expandFinEquiv β w ⟨x, ⟨k, hk_lt⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [isPattern321Start_iff_isPattern21Start_and]
        have hlt : (expandFinEquiv β w ⟨x, ⟨k, hk_lt⟩⟩).1 + 1 < 2 * (m + totalExtra w) := by
          have h1 := expandFinEquiv_val_add_one β w x ⟨k, hk_lt⟩ hk1
          rw [← h1]
          exact (expandFinEquiv β w ⟨x, ⟨k + 1, hk1⟩⟩).2
        refine ⟨hlt, (isPattern21Start_expandMatching_iff β hβ w x ⟨k, hk_lt⟩).mpr ⟨hxs, hk1⟩, ?_⟩
        have hsucc := expandFinEquiv_symm_add_one β w x ⟨k, hk_lt⟩ hlt
        simp only [hk1, ↓reduceDIte] at hsucc
        change isPattern21Start (expandMatching β w)
          (⟨(expandFinEquiv β w ⟨x, ⟨k, hk_lt⟩⟩).1 + 1, hlt⟩)
        rw [hsucc]
        exact (isPattern21Start_expandMatching_iff β hβ w x ⟨k + 1, hk1⟩).mpr ⟨hxs, hk2⟩
      · have hp_eq : (expandFinEquiv β w).symm (expandFinEquiv β w ⟨x, ⟨k, hk_lt⟩⟩) =
            ⟨x, ⟨k, hk_lt⟩⟩ :=
          (expandFinEquiv β w).symm_apply_apply _
        have hfst_eq : ((expandFinEquiv β w).symm (expandFinEquiv β w ⟨x, ⟨k, hk_lt⟩⟩)).1 = x :=
          congrArg Sigma.fst hp_eq
        refine Sigma.ext ?_ ?_
        · dsimp
          have harc : ∀ (y : Fin (2 * m)) (hy : isStart β y), y = x →
              arcIndexOfStart β y hy = r := by
            intro y hy hyx
            subst hyx
            exact arcIndexOfStart_startOrderIso β r
          exact harc _ _ hfst_eq
        · refine heq_of_eq ?_
          dsimp
          exact sigma_snd_val_eq_of_eq hp_eq
  rw [hbij, Finset.card_sigma]
  simp only [Finset.card_range]

private theorem congr_fin_isStart_iff {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (μ : TauCeti.PerfectMatching (Fin (2 * n₁))) (v : Fin (2 * n₂)) :
    isStart (TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) h)) μ) v ↔
      isStart μ ((finCongr (congrArg (2 * ·) h)).symm v) := by
  subst h
  simp

private theorem congr_fin_isPattern21Start_iff {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (μ : TauCeti.PerfectMatching (Fin (2 * n₁))) (v : Fin (2 * n₂)) :
    isPattern21Start (TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) h)) μ) v ↔
      isPattern21Start μ ((finCongr (congrArg (2 * ·) h)).symm v) := by
  subst h
  simp

private theorem congr_fin_val_apply {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (μ : TauCeti.PerfectMatching (Fin (2 * n₁))) (v : Fin (2 * n₂)) :
    ((TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) h)) μ).val v).1 =
      (μ.val ((finCongr (congrArg (2 * ·) h)).symm v)).1 := by
  subst h
  simp

private theorem expandMatching_inj_aux {m : ℕ}
    (β₁ : TauCeti.PerfectMatching (Fin (2 * m))) (hβ₁ : occurrenceCount β₁ pattern21 = 0)
    (w₁ : Fin m → ℕ)
    (β₂ : TauCeti.PerfectMatching (Fin (2 * m))) (hβ₂ : occurrenceCount β₂ pattern21 = 0)
    (w₂ : Fin m → ℕ)
    (hsum : totalExtra w₁ = totalExtra w₂)
    (heq : TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·)
        (congrArg (m + ·) hsum))) (expandMatching β₁ w₁) = expandMatching β₂ w₂) :
    β₁ = β₂ ∧ w₁ = w₂ := by
  let hn : m + totalExtra w₁ = m + totalExtra w₂ := congrArg (m + ·) hsum
  let e : Fin (2 * (m + totalExtra w₁)) ≃ Fin (2 * (m + totalExtra w₂)) :=
    finCongr (congrArg (2 * ·) hn)
  have hstart_eq : ∀ (v₁ : Fin (2 * (m + totalExtra w₁))) (v₂ : Fin (2 * (m + totalExtra w₂))),
      v₁.1 = v₂.1 →
      (isStart (expandMatching β₁ w₁) v₁ ↔ isStart (expandMatching β₂ w₂) v₂) ∧
      (isPattern21Start (expandMatching β₁ w₁) v₁ ↔
        isPattern21Start (expandMatching β₂ w₂) v₂) ∧
      ((expandMatching β₁ w₁).val v₁).1 = ((expandMatching β₂ w₂).val v₂).1 := by
    intro v₁ v₂ hv
    have hv' : e.symm v₂ = v₁ := Fin.ext (by simp [e, finCongr_apply, hv])
    have hs1 : isStart (expandMatching β₂ w₂) v₂ ↔
        isStart (TauCeti.PerfectMatching.congr e (expandMatching β₁ w₁)) v₂ := by rw [heq]
    have hp1 : isPattern21Start (expandMatching β₂ w₂) v₂ ↔
        isPattern21Start (TauCeti.PerfectMatching.congr e (expandMatching β₁ w₁)) v₂ := by rw [heq]
    have ha1 : ((expandMatching β₂ w₂).val v₂).1 =
        ((TauCeti.PerfectMatching.congr e (expandMatching β₁ w₁)).val v₂).1 := by rw [heq]
    rw [congr_fin_isStart_iff hn, hv'] at hs1
    rw [congr_fin_isPattern21Start_iff hn, hv'] at hp1
    rw [congr_fin_val_apply hn, hv'] at ha1
    exact ⟨hs1.symm, hp1.symm, ha1.symm⟩
  have hblock : ∀ x : ℕ, (hx : x < 2 * m) →
      (isStart β₁ ⟨x, hx⟩ ↔ isStart β₂ ⟨x, hx⟩) ∧
      vertexWeight β₁ w₁ ⟨x, hx⟩ = vertexWeight β₂ w₂ ⟨x, hx⟩ := by
    intro x hx
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      have hprefix : ∑ i : Fin x, vertexWeight β₁ w₁ (Fin.castLE hx.le i) =
          ∑ i : Fin x, vertexWeight β₂ w₂ (Fin.castLE hx.le i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (ih i.1 i.2 (by omega)).2
      have hlt_blocks : ∀ (y₁ y₂ : Fin (2 * m)) (k₁ : Fin (vertexWeight β₁ w₁ y₁))
          (k₂ : Fin (vertexWeight β₂ w₂ y₂)), y₁.1 < x → y₂.1 < x →
          (expandFinEquiv β₁ w₁ ⟨y₁, k₁⟩).1 = (expandFinEquiv β₂ w₂ ⟨y₂, k₂⟩).1 →
          y₁ = y₂ ∧ k₁.1 = k₂.1 := by
        intro y₁ y₂ k₁ k₂ hy₁ hy₂ hveq
        have hy_sum : ∀ z : Fin (2 * m), z.1 ≤ x →
            ∑ i : Fin z.1, vertexWeight β₁ w₁ (Fin.castLE z.2.le i) =
            ∑ i : Fin z.1, vertexWeight β₂ w₂ (Fin.castLE z.2.le i) := by
          intro z hz
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (ih i.1 (by omega) (by omega)).2
        have hw_y₁ : vertexWeight β₁ w₁ y₁ = vertexWeight β₂ w₂ y₁ :=
          (ih y₁.1 hy₁ y₁.2).2
        have hlt_ord : ∀ (a b : Fin (2 * m)) (ka : Fin (vertexWeight β₂ w₂ a))
            (kb : Fin (vertexWeight β₂ w₂ b)),
            (expandFinEquiv β₂ w₂ ⟨a, ka⟩).1 = (expandFinEquiv β₂ w₂ ⟨b, kb⟩).1 →
            a = b ∧ ka.1 = kb.1 := by
          intro a b ka kb hab
          have hinj := (expandFinEquiv β₂ w₂).injective (Fin.ext hab)
          have hfst := congrArg Sigma.fst hinj
          refine ⟨hfst, sigma_snd_val_eq_of_eq hinj⟩
        have hval1 : (expandFinEquiv β₁ w₁ ⟨y₁, k₁⟩).1 =
            (expandFinEquiv β₂ w₂ ⟨y₁, ⟨k₁.1, hw_y₁ ▸ k₁.2⟩⟩).1 := by
          rw [expandFinEquiv_val, expandFinEquiv_val]
          dsimp
          rw [hy_sum y₁ (le_of_lt hy₁)]
        exact hlt_ord y₁ y₂ ⟨k₁.1, hw_y₁ ▸ k₁.2⟩ k₂ (hval1.symm.trans hveq)
      set b₁ := ∑ i : Fin x, vertexWeight β₁ w₁ (Fin.castLE hx.le i)
      have hb₁_lt : b₁ < 2 * (m + totalExtra w₁) := by
        have := (expandFinEquiv β₁ w₁ ⟨⟨x, hx⟩, ⟨0, vertexWeight_pos β₁ w₁ _⟩⟩).2
        rwa [expandFinEquiv_val] at this
      have hb₂_lt : b₁ < 2 * (m + totalExtra w₂) := by omega
      have hst0 := (hstart_eq ⟨b₁, hb₁_lt⟩ ⟨b₁, hb₂_lt⟩ rfl).1
      have h10 : ⟨b₁, hb₁_lt⟩ =
          expandFinEquiv β₁ w₁ ⟨⟨x, hx⟩, ⟨0, vertexWeight_pos β₁ w₁ _⟩⟩ := by
        apply Fin.ext; rw [expandFinEquiv_val]; dsimp [b₁]
      have h20 : ⟨b₁, hb₂_lt⟩ =
          expandFinEquiv β₂ w₂ ⟨⟨x, hx⟩, ⟨0, vertexWeight_pos β₂ w₂ _⟩⟩ := by
        apply Fin.ext; rw [expandFinEquiv_val]; dsimp [b₁]; exact hprefix
      rw [h10, h20, isStart_expandMatching_iff, isStart_expandMatching_iff] at hst0
      have hw_eq : vertexWeight β₁ w₁ ⟨x, hx⟩ = vertexWeight β₂ w₂ ⟨x, hx⟩ := by
        by_cases hxs : isStart β₁ ⟨x, hx⟩
        · have hxs₂ : isStart β₂ ⟨x, hx⟩ := hst0.mp hxs
          have hstep : ∀ (w'₁ w'₂ : Fin m → ℕ)
              (β'₁ β'₂ : TauCeti.PerfectMatching (Fin (2 * m))),
              occurrenceCount β'₁ pattern21 = 0 → occurrenceCount β'₂ pattern21 = 0 →
              isStart β'₁ ⟨x, hx⟩ → isStart β'₂ ⟨x, hx⟩ →
              (∑ i : Fin x, vertexWeight β'₁ w'₁ (Fin.castLE hx.le i)) =
                (∑ i : Fin x, vertexWeight β'₂ w'₂ (Fin.castLE hx.le i)) →
              (∀ (v₁ : Fin (2 * (m + totalExtra w'₁))) (v₂ : Fin (2 * (m + totalExtra w'₂))),
                v₁.1 = v₂.1 → (isPattern21Start (expandMatching β'₁ w'₁) v₁ ↔
                  isPattern21Start (expandMatching β'₂ w'₂) v₂)) →
              vertexWeight β'₁ w'₁ ⟨x, hx⟩ < vertexWeight β'₂ w'₂ ⟨x, hx⟩ → False := by
            intro w'₁ w'₂ β'₁ β'₂ hβ'₁ hβ'₂ hs₁ hs₂ hpref hp21 hlt
            let k := vertexWeight β'₁ w'₁ ⟨x, hx⟩ - 1
            have hk₁ : k < vertexWeight β'₁ w'₁ ⟨x, hx⟩ :=
              Nat.sub_lt (vertexWeight_pos β'₁ w'₁ _) Nat.zero_lt_one
            have hk₂ : k < vertexWeight β'₂ w'₂ ⟨x, hx⟩ := by omega
            let v₁ := expandFinEquiv β'₁ w'₁ ⟨⟨x, hx⟩, ⟨k, hk₁⟩⟩
            let v₂ := expandFinEquiv β'₂ w'₂ ⟨⟨x, hx⟩, ⟨k, hk₂⟩⟩
            have hv_eq : v₁.1 = v₂.1 := by
              dsimp [v₁, v₂]; rw [expandFinEquiv_val, expandFinEquiv_val]; dsimp; rw [hpref]
            have hp2 : isPattern21Start (expandMatching β'₂ w'₂) v₂ :=
              (isPattern21Start_expandMatching_iff β'₂ hβ'₂ w'₂ ⟨x, hx⟩ ⟨k, hk₂⟩).mpr
                ⟨hs₂, by dsimp [k]; omega⟩
            have hp1 : isPattern21Start (expandMatching β'₁ w'₁) v₁ := (hp21 v₁ v₂ hv_eq).mpr hp2
            have hp1' := (isPattern21Start_expandMatching_iff β'₁ hβ'₁ w'₁ ⟨x, hx⟩ ⟨k, hk₁⟩).mp hp1
            have hkp1 := hp1'.2
            dsimp [k] at hkp1
            have hp' := vertexWeight_pos β'₁ w'₁ ⟨x, hx⟩
            omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hstep w₁ w₂ β₁ β₂ hβ₁ hβ₂ hxs hxs₂ hprefix
              (fun v₁ v₂ hv ↦ (hstart_eq v₁ v₂ hv).2.1) hlt
          · exact hstep w₂ w₁ β₂ β₁ hβ₂ hβ₁ hxs₂ hxs hprefix.symm
              (fun v₂ v₁ hv ↦ (hstart_eq v₁ v₂ hv.symm).2.1.symm) hgt
        · have hnx₂ : ¬ isStart β₂ ⟨x, hx⟩ := fun h ↦ hxs (hst0.mpr h)
          have hy₁ : (β₁.val ⟨x, hx⟩).1 < x := by
            rw [isStart_iff, Fin.lt_def] at hxs
            have hne := β₁.apply_ne ⟨x, hx⟩
            have hnv : (β₁.val ⟨x, hx⟩).1 ≠ x := fun h ↦ hne (Fin.ext h)
            dsimp at hxs ⊢; omega
          have hy₂ : (β₂.val ⟨x, hx⟩).1 < x := by
            rw [isStart_iff, Fin.lt_def] at hnx₂
            have hne := β₂.apply_ne ⟨x, hx⟩
            have hnv : (β₂.val ⟨x, hx⟩).1 ≠ x := fun h ↦ hne (Fin.ext h)
            dsimp at hnx₂ ⊢; omega
          have hval0 := (hstart_eq ⟨b₁, hb₁_lt⟩ ⟨b₁, hb₂_lt⟩ rfl).2.2
          rw [h10, h20, expandMatching_val_apply, expandMatching_val_apply] at hval0
          dsimp [expandSigmaInv] at hval0
          have heqb := hlt_blocks (β₁.val ⟨x, hx⟩) (β₂.val ⟨x, hx⟩) _ _ hy₁ hy₂ hval0
          have hβ_eq : β₁.val ⟨x, hx⟩ = β₂.val ⟨x, hx⟩ := heqb.1
          have hsnd := heqb.2
          dsimp at hsnd
          have hwa₁ := vertexWeight_apply β₁ w₁ ⟨x, hx⟩
          have hwa₂ := vertexWeight_apply β₂ w₂ ⟨x, hx⟩
          have hpos₁ := vertexWeight_pos β₁ w₁ ⟨x, hx⟩
          have hpos₂ := vertexWeight_pos β₂ w₂ ⟨x, hx⟩
          omega
      exact ⟨hst0, hw_eq⟩
  have hβ_eq : β₁ = β₂ := by
    refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    have hsum_all : ∀ z : Fin (2 * m),
        ∑ i : Fin z.1, vertexWeight β₁ w₁ (Fin.castLE z.2.le i) =
        ∑ i : Fin z.1, vertexWeight β₂ w₂ (Fin.castLE z.2.le i) := by
      intro z
      exact Finset.sum_congr rfl fun i _ ↦ (hblock i.1 (by omega)).2
    have hlt_all : ∀ (y₁ y₂ : Fin (2 * m)) (k₁ : Fin (vertexWeight β₁ w₁ y₁))
        (k₂ : Fin (vertexWeight β₂ w₂ y₂)),
        (expandFinEquiv β₁ w₁ ⟨y₁, k₁⟩).1 = (expandFinEquiv β₂ w₂ ⟨y₂, k₂⟩).1 →
        y₁ = y₂ := by
      intro y₁ y₂ k₁ k₂ hveq
      have hw_y₁ : vertexWeight β₁ w₁ y₁ = vertexWeight β₂ w₂ y₁ := (hblock y₁.1 y₁.2).2
      have hval1 : (expandFinEquiv β₁ w₁ ⟨y₁, k₁⟩).1 =
          (expandFinEquiv β₂ w₂ ⟨y₁, ⟨k₁.1, hw_y₁ ▸ k₁.2⟩⟩).1 := by
        rw [expandFinEquiv_val, expandFinEquiv_val]; dsimp; rw [hsum_all y₁]
      exact congrArg Sigma.fst ((expandFinEquiv β₂ w₂).injective (Fin.ext (hval1.symm.trans hveq)))
    have hval0 := (hstart_eq
      (expandFinEquiv β₁ w₁ ⟨x, ⟨0, vertexWeight_pos β₁ w₁ x⟩⟩)
      (expandFinEquiv β₂ w₂ ⟨x, ⟨0, vertexWeight_pos β₂ w₂ x⟩⟩) (by
        rw [expandFinEquiv_val, expandFinEquiv_val]; dsimp; rw [hsum_all x])).2.2
    rw [expandMatching_val_apply, expandMatching_val_apply] at hval0
    exact hlt_all _ _ _ _ hval0
  subst hβ_eq
  refine ⟨rfl, funext fun r ↦ ?_⟩
  have hx := (hblock (startOrderIso β₁ r).1.1 (startOrderIso β₁ r).1.2).2
  have hxs := (startOrderIso β₁ r).2
  rw [vertexWeight_of_isStart β₁ w₁ hxs, vertexWeight_of_isStart β₁ w₂ hxs,
    arcIndexOfStart_startOrderIso] at hx
  omega

/-- Injectivity of `expandMatching` on pairs `(β, w)` of a `pattern21`-avoiding base matching `β`
and weight function `w` with `totalExtra w = k`. -/
theorem expandMatching_inj {m k : ℕ} :
    Set.InjOn
      (fun p : {β : TauCeti.PerfectMatching (Fin (2 * m)) //
          occurrenceCount β pattern21 = 0} ×
        {w : Fin m → ℕ // totalExtra w = k} ↦
        TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) (congrArg (m + ·) p.2.2)))
          (expandMatching p.1.1 p.2.1))
      Set.univ := by
  rintro ⟨⟨β₁, hβ₁⟩, ⟨w₁, hw₁⟩⟩ _ ⟨⟨β₂, hβ₂⟩, ⟨w₂, hw₂⟩⟩ _ heq
  have heq' : TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·)
      (congrArg (m + ·) (hw₁.trans hw₂.symm)))) (expandMatching β₁ w₁) =
      expandMatching β₂ w₂ := by
    have hcongr : ∀ (a b c : ℕ) (ha : a = c) (hb : b = c)
        (μ : TauCeti.PerfectMatching (Fin (2 * a)))
        (ν : TauCeti.PerfectMatching (Fin (2 * b))),
        TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) ha)) μ =
          TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) hb)) ν →
        TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) (ha.trans hb.symm))) μ = ν := by
      intro a b c ha hb μ ν h
      subst ha hb
      simpa using h
    exact hcongr _ _ _ (congrArg (m + ·) hw₁) (congrArg (m + ·) hw₂) _ _ heq
  obtain ⟨rfl, rfl⟩ := expandMatching_inj_aux β₁ hβ₁ w₁ β₂ hβ₂ w₂ (hw₁.trans hw₂.symm) heq'
  rfl

end ArcExpansion

end Papers.arxiv_2404_18802
