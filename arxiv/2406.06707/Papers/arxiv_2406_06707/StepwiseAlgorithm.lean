module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teddy Meissner, Karl Glasner, "Simultaneous
   model discovery and state estimation under high data corruption", arXiv:2406.06707,
   https://arxiv.org/abs/2406.06707, DOI: https://doi.org/10.1137/24m1681008. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.WithBot
public import Papers.arxiv_2406_06707.SparseSelection

/-!
# Adaptive Stepwise Pruning with Forward Refinement and Backward Recovery

Lean 4 formalization of Algorithm 1 (*Adaptive Pruning with Forward Refinement and Backward
Recovery*), unconditional termination, incumbent optimality, and discrete-convex local-to-global
information-criterion optimality for Section 3.2 of Teddy Meissner and Karl Glasner, *Simultaneous
model discovery and state estimation under high data corruption* (`arXiv:2406.06707`,
`Manuscript.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06707.StepwiseMode`, `Papers.arxiv_2406_06707.leByMag`,
  `Papers.arxiv_2406_06707.updateMask`, `Papers.arxiv_2406_06707.topMask`: priority-sorted
  pruning and restoration (`card_updateMask_forward`, `card_updateMask_backward`,
  `updateMask_topMask_forward`, `updateMask_topMask_backward`).
* `Papers.arxiv_2406_06707.StepwiseState`, `Papers.arxiv_2406_06707.initStepwiseState`,
  `Papers.arxiv_2406_06707.stepwiseStep`, `Papers.arxiv_2406_06707.stepwiseMaxFuel`:
  loop semantics, termination (`halted_iterate_stepwiseMaxFuel`, `halted_iterate_of_le`), and
  incumbent optimality (`icOf_mStar_le_of_evaluated`).
* `Papers.arxiv_2406_06707.IsDiscreteConvex`,
  `Papers.arxiv_2406_06707.isMinOn_univ_of_isDiscreteConvex`: discrete-convex local-to-global
  optimality on $\{0, \ldots, p\}$.

## Source correspondence

*  (lines 491–533): `StepwiseMode`, `leByMag`, `updateMask`,
  `card_updateMask_forward`, `card_updateMask_backward`, `StepwiseState`, `initStepwiseState`,
  `stepwiseStep`, `halted_iterate_stepwiseMaxFuel`, `icOf_mStar_le_of_evaluated`.
*  (lines 480–487): `IsDiscreteConvex`,
  `isMinOn_univ_of_isDiscreteConvex`.
-/

public section

namespace Papers.arxiv_2406_06707

open EuclideanSpace Set

noncomputable section

/-! ### 1. Magnitude priority ordering and `updateMask` -/

/-- Search stage of adaptive stepwise subset selection (`forward` or `backward`). -/
inductive StepwiseMode where
  | forward
  | backward
  deriving DecidableEq, Repr

/-- Ascending lexicographic parameter-magnitude order on `Fin p`. -/
def leByMag {p : ℕ} (θDag : EuclideanSpace ℝ (Fin p)) (i j : Fin p) : Prop :=
  |θDag i| < |θDag j| ∨ (|θDag i| = |θDag j| ∧ i ≤ j)

theorem leByMag_def {p : ℕ} (θDag : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    leByMag θDag i j = (|θDag i| < |θDag j| ∨ (|θDag i| = |θDag j| ∧ i ≤ j)) := by rfl

/-- Descending lexicographic parameter-magnitude order dual to `leByMag`. -/
def geByMag {p : ℕ} (θDag : EuclideanSpace ℝ (Fin p)) (i j : Fin p) : Prop := leByMag θDag j i

theorem geByMag_def {p : ℕ} (θDag : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    geByMag θDag i j = leByMag θDag j i := by rfl

/-- Classical decidability of `leByMag`. -/
instance instDecidableRelLeByMag {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) :
    DecidableRel (leByMag θ) := fun _ _ ↦ Classical.propDecidable _

/-- Transitivity of `leByMag`. -/
instance instIsTransLeByMag {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) : IsTrans (Fin p) (leByMag θ) :=
  ⟨fun _ _ _ hab hbc ↦ by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h1.trans_eq e2)
    · exact Or.inl (e1.trans_lt h2)
    · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩⟩

/-- Antisymmetry of `leByMag`. -/
instance instAntisymmLeByMag {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) : Std.Antisymm (leByMag θ) :=
  ⟨fun _ _ hab hba ↦ by
    rcases hab with h1 | ⟨_, l1⟩ <;> rcases hba with h2 | ⟨e2, l2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd (h1.trans_eq e2) (lt_irrefl _)
    · exact absurd h2 (not_lt.mpr (by linarith))
    · exact le_antisymm l1 l2⟩

/-- Totality of `leByMag`. -/
instance instTotalLeByMag {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) : Std.Total (leByMag θ) :=
  ⟨fun i j ↦ by
    rcases lt_trichotomy |θ i| |θ j| with h | h | h
    · exact Or.inl (Or.inl h)
    · exact (le_total i j).imp (fun hij ↦ Or.inr ⟨h, hij⟩) (fun hji ↦ Or.inr ⟨h.symm, hji⟩)
    · exact Or.inr (Or.inl h)⟩

/-- Classical decidability of `geByMag`. -/
instance instDecidableRelGeByMag {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) :
    DecidableRel (geByMag θ) := fun _ _ ↦ Classical.propDecidable _

/-- Transitivity of `geByMag`. -/
instance instIsTransGeByMag {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) : IsTrans (Fin p) (geByMag θ) :=
  ⟨fun a b c hab hbc ↦ (instIsTransLeByMag θ).trans c b a hbc hab⟩

/-- Antisymmetry of `geByMag`. -/
instance instAntisymmGeByMag {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) : Std.Antisymm (geByMag θ) :=
  ⟨fun a b hab hba ↦ (instAntisymmLeByMag θ).antisymm a b hba hab⟩

/-- Totality of `geByMag`. -/
instance instTotalGeByMag {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) : Std.Total (geByMag θ) :=
  ⟨fun a b ↦ (instTotalLeByMag θ).total b a⟩

/-- Mask update rule removing the $\min(k, |M^*|)$ smallest active terms in `forward` mode and
restoring the $\min(k, p - |M^*|)$ largest masked terms in `backward` mode. -/
def updateMask {p : ℕ} (θDag : EuclideanSpace ℝ (Fin p)) (MStar : Finset (Fin p))
    (k : ℕ) (mode : StepwiseMode) : Finset (Fin p) :=
  match mode with
  | .forward => ((MStar.sort (leByMag θDag)).drop k).toFinset
  | .backward => MStar ∪ (((Finset.univ \ MStar).sort (geByMag θDag)).take k).toFinset

theorem updateMask_def {p : ℕ} (θDag : EuclideanSpace ℝ (Fin p)) (MStar : Finset (Fin p))
    (k : ℕ) (mode : StepwiseMode) :
    updateMask θDag MStar k mode = match mode with
      | .forward => ((MStar.sort (leByMag θDag)).drop k).toFinset
      | .backward => MStar ∪ (((Finset.univ \ MStar).sort (geByMag θDag)).take k).toFinset := by
  rfl

/-- Forward `updateMask` returns a subset of $M^*$. -/
theorem updateMask_forward_subset {p : ℕ} (θDag : EuclideanSpace ℝ (Fin p))
    (MStar : Finset (Fin p)) (k : ℕ) : updateMask θDag MStar k .forward ⊆ MStar := fun _ hi ↦
  (Finset.mem_sort (leByMag θDag)).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hi))

/-- Exact cardinality of `updateMask` in `forward` mode: $|M^*| - \min(k, |M^*|)$. -/
theorem card_updateMask_forward {p : ℕ} (θDag : EuclideanSpace ℝ (Fin p))
    (MStar : Finset (Fin p)) (k : ℕ) :
    (updateMask θDag MStar k .forward).card = MStar.card - min k MStar.card := by
  rw [updateMask_def]; dsimp only
  rw [List.toFinset_card_of_nodup
      ((MStar.sort_nodup (leByMag θDag)).sublist (List.drop_sublist k _)),
    List.length_drop, Finset.length_sort]; omega

/-- Backward `updateMask` returns a superset of $M^*$. -/
theorem subset_updateMask_backward {p : ℕ} (θDag : EuclideanSpace ℝ (Fin p))
    (MStar : Finset (Fin p)) (k : ℕ) : MStar ⊆ updateMask θDag MStar k .backward :=
  Finset.subset_union_left

/-- Exact cardinality of `updateMask` in `backward` mode: $|M^*| + \min(k, p - |M^*|)$. -/
theorem card_updateMask_backward {p : ℕ} (θDag : EuclideanSpace ℝ (Fin p))
    (MStar : Finset (Fin p)) (k : ℕ) :
    (updateMask θDag MStar k .backward).card = MStar.card + min k (p - MStar.card) := by
  rw [updateMask_def]; dsimp only
  have hdisj : Disjoint MStar (((Finset.univ \ MStar).sort (geByMag θDag)).take k).toFinset :=
    Finset.disjoint_left.mpr fun _ hiM hir ↦
      (Finset.mem_sdiff.mp ((Finset.mem_sort (geByMag θDag)).mp
        (List.mem_of_mem_take (List.mem_toFinset.mp hir)))).2 hiM
  rw [Finset.card_union_of_disjoint hdisj,
    List.toFinset_card_of_nodup
      (((Finset.univ \ MStar).sort_nodup (geByMag θDag)).sublist (List.take_sublist k _)),
    List.length_take, Finset.length_sort, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin]

/-- Nested subset mask $M_m$ containing the $\min(m, p)$ highest-priority terms under `geByMag`. -/
def topMask {p : ℕ} (θ₀ : EuclideanSpace ℝ (Fin p)) (m : ℕ) : Finset (Fin p) :=
  (((Finset.univ : Finset (Fin p)).sort (geByMag θ₀)).take m).toFinset

theorem topMask_def {p : ℕ} (θ₀ : EuclideanSpace ℝ (Fin p)) (m : ℕ) :
    topMask θ₀ m = (((Finset.univ : Finset (Fin p)).sort (geByMag θ₀)).take m).toFinset := by rfl

@[simp] theorem topMask_zero {p : ℕ} (θ₀ : EuclideanSpace ℝ (Fin p)) : topMask θ₀ 0 = ∅ := by
  simp [topMask_def]

@[simp] theorem topMask_of_le {p : ℕ} (θ₀ : EuclideanSpace ℝ (Fin p)) {m : ℕ} (hm : p ≤ m) :
    topMask θ₀ m = Finset.univ := by
  rw [topMask_def, List.take_of_length_le (by simp [Finset.length_sort, hm]), Finset.sort_toFinset]

/-- For $m \le p$, `topMask θ₀ m` has cardinality $m$. -/
theorem card_topMask {p : ℕ} (θ₀ : EuclideanSpace ℝ (Fin p)) {m : ℕ} (hm : m ≤ p) :
    (topMask θ₀ m).card = m := by
  rw [topMask_def,
    List.toFinset_card_of_nodup
      (((Finset.univ : Finset (Fin p)).sort_nodup (geByMag θ₀)).sublist (List.take_sublist m _)),
    List.length_take, Finset.length_sort, Finset.card_univ, Fintype.card_fin, min_eq_left hm]

/-- Monotonicity of `topMask θ₀` in $m$. -/
theorem topMask_mono {p : ℕ} (θ₀ : EuclideanSpace ℝ (Fin p)) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    topMask θ₀ m₁ ⊆ topMask θ₀ m₂ := fun _ hi ↦
  List.mem_toFinset.mpr ((List.take_sublist_take_left h).subset (List.mem_toFinset.mp hi))

/-- Forward `updateMask` along `θ₀` maps `topMask θ₀ m` ($m \le p$) to `topMask θ₀ (m - k)`. -/
theorem updateMask_topMask_forward {p : ℕ} (θ₀ : EuclideanSpace ℝ (Fin p)) {m : ℕ} (hm : m ≤ p)
    (k : ℕ) : updateMask θ₀ (topMask θ₀ m) k .forward = topMask θ₀ (m - k) := by
  set L := (Finset.univ : Finset (Fin p)).sort (geByMag θ₀)
  have hsort : (topMask θ₀ m).sort (leByMag θ₀) = (L.take m).reverse := by
    refine List.Perm.eq_of_pairwise
      (fun a b _ _ hab hba ↦ (instAntisymmLeByMag θ₀).antisymm a b hab hba)
      (Finset.pairwise_sort _ _)
      (List.pairwise_reverse.mpr
        ((Finset.pairwise_sort Finset.univ (geByMag θ₀)).sublist (List.take_sublist m L))) ?_
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (List.nodup_reverse.mpr
        ((Finset.sort_nodup Finset.univ (geByMag θ₀)).sublist (List.take_sublist m L)))]
    intro a; simp [topMask_def, L]
  rw [updateMask_def]; dsimp only
  rw [hsort, List.drop_reverse, List.length_take,
    show L.length = p by simp [L, Finset.length_sort], min_eq_left hm,
    List.toFinset_reverse, List.take_take, min_eq_left (Nat.sub_le m k), topMask_def]

/-- Backward `updateMask` along `θ₀` maps `topMask θ₀ m` to `topMask θ₀ (m + k)`. -/
theorem updateMask_topMask_backward {p : ℕ} (θ₀ : EuclideanSpace ℝ (Fin p)) (m k : ℕ) :
    updateMask θ₀ (topMask θ₀ m) k .backward = topMask θ₀ (m + k) := by
  set L := (Finset.univ : Finset (Fin p)).sort (geByMag θ₀)
  have hL_nodup : L.Nodup := Finset.sort_nodup Finset.univ (geByMag θ₀)
  have hsort : (Finset.univ \ topMask θ₀ m).sort (geByMag θ₀) = L.drop m := by
    refine List.Perm.eq_of_pairwise
      (fun a b _ _ hab hba ↦ (instAntisymmGeByMag θ₀).antisymm a b hab hba)
      (Finset.pairwise_sort _ _)
      ((Finset.pairwise_sort Finset.univ (geByMag θ₀)).sublist (List.drop_sublist m L)) ?_
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (hL_nodup.sublist (List.drop_sublist m L))]
    intro a
    have hsplit : L = L.take m ++ L.drop m := (List.take_append_drop m L).symm
    have hnd : (L.take m ++ L.drop m).Nodup := hsplit ▸ hL_nodup
    have haL : a ∈ L := (Finset.mem_sort (geByMag θ₀)).mpr (Finset.mem_univ a)
    rw [hsplit, List.mem_append] at haL
    rw [Finset.mem_sort, Finset.mem_sdiff, topMask_def, List.mem_toFinset]
    exact ⟨fun ⟨_, hnot⟩ ↦ haL.resolve_left hnot, fun hdrop ↦
      ⟨Finset.mem_univ a, fun htake ↦ (List.nodup_append.mp hnd).2.2 a htake a hdrop rfl⟩⟩
  rw [updateMask_def]; dsimp only
  rw [hsort, topMask_def, topMask_def, ← List.toFinset_append, ← List.take_add]

/-! ### 2. Stepwise transition system, unconditional termination, and incumbent optimality -/

/-- State record of the adaptive stepwise selection loop. -/
@[ext]
structure StepwiseState (p : ℕ) where
  /-- Next candidate mask $M'$ to evaluate. -/
  mCand : Finset (Fin p)
  /-- Best mask $M^*$ accepted so far. -/
  mStar : Finset (Fin p)
  /-- Best information-criterion score $IC^*$ accepted so far ($\top = +\infty$ initially). -/
  icStar : WithTop ℝ
  /-- Current block pruning/restoration step size $k$. -/
  k : ℕ
  /-- Active selection stage (`forward` or `backward`). -/
  mode : StepwiseMode
  /-- Adaptive control toggle governing step reduction and backward recovery. -/
  adaptive : Bool
  /-- Termination indicator set upon executing `break`. -/
  halted : Bool

/-- Initial state $(\mathbf{1}, \mathbf{1}, \infty, k_0, \mathrm{forward}, \mathrm{True},
\mathrm{False})$. -/
def initStepwiseState (p k₀ : ℕ) : StepwiseState p :=
  ⟨Finset.univ, Finset.univ, ⊤, k₀, .forward, true, false⟩

theorem initStepwiseState_def (p k₀ : ℕ) :
    initStepwiseState p k₀ = ⟨Finset.univ, Finset.univ, ⊤, k₀, .forward, true, false⟩ := by rfl

/-- Single iteration of adaptive stepwise subset selection with score oracle `icOf` and ranking
oracle `thetaDag`. Halted states are fixed points. -/
def stepwiseStep {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) (st : StepwiseState p) :
    StepwiseState p :=
  if st.halted then st
  else
    let ic' : WithTop ℝ := (icOf st.mCand : WithTop ℝ)
    if ic' < st.icStar then
      let adaptive' := if st.adaptive && decide (st.k = 1) then false else st.adaptive
      ⟨updateMask (thetaDag st) st.mCand st.k st.mode, st.mCand, ic', st.k, st.mode,
        adaptive', false⟩
    else if st.adaptive && decide (1 < st.k) then
      { st with k := 1, mCand := updateMask (thetaDag st) st.mStar 1 st.mode }
    else if st.adaptive && decide (st.k = 1) then
      { st with mode := .backward, adaptive := false,
                mCand := updateMask (thetaDag st) st.mStar 1 .backward }
    else { st with halted := true }

theorem stepwiseStep_def {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) (st : StepwiseState p) :
    stepwiseStep icOf thetaDag st =
      if st.halted then st
      else
        let ic' : WithTop ℝ := (icOf st.mCand : WithTop ℝ)
        if ic' < st.icStar then
          let adaptive' := if st.adaptive && decide (st.k = 1) then false else st.adaptive
          ⟨updateMask (thetaDag st) st.mCand st.k st.mode, st.mCand, ic', st.k, st.mode,
            adaptive', false⟩
        else if st.adaptive && decide (1 < st.k) then
          { st with k := 1, mCand := updateMask (thetaDag st) st.mStar 1 st.mode }
        else if st.adaptive && decide (st.k = 1) then
          { st with mode := .backward, adaptive := false,
                    mCand := updateMask (thetaDag st) st.mStar 1 .backward }
        else { st with halted := true } := by rfl

theorem stepwiseStep_of_halted {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) {st : StepwiseState p}
    (h : st.halted = true) : stepwiseStep icOf thetaDag st = st := by simp [stepwiseStep, h]

/-- Once `halted = true`, all subsequent iterates of `stepwiseStep` fix `st`. -/
theorem stepwiseStep_iterate_of_halted {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) {st : StepwiseState p}
    (h : st.halted = true) (n : ℕ) : (stepwiseStep icOf thetaDag)^[n] st = st := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, stepwiseStep_of_halted icOf thetaDag h]

/-- `icStar` is monotonically nonincreasing across every `stepwiseStep`. -/
theorem stepwiseStep_icStar_le {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) (st : StepwiseState p) :
    (stepwiseStep icOf thetaDag st).icStar ≤ st.icStar := by
  by_cases hh : st.halted = true
  · simp [stepwiseStep, hh]
  · simp only [Bool.not_eq_true] at hh
    simp only [stepwiseStep, hh, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : (icOf st.mCand : WithTop ℝ) < st.icStar
    · simp [hlt, hlt.le]
    · simp only [hlt, ↓reduceIte]
      split_ifs <;> exact le_rfl

private lemma stepwiseStep_iterate_icStar_anti {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) (st : StepwiseState p)
    {s t : ℕ} (hst : s ≤ t) :
    ((stepwiseStep icOf thetaDag)^[t] st).icStar ≤
      ((stepwiseStep icOf thetaDag)^[s] st).icStar := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    exact (stepwiseStep_icStar_le icOf thetaDag _).trans (ih (Nat.le_add_right s d))

private lemma stepwiseStep_icStar_le_icOf_mCand {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) {st : StepwiseState p}
    (h : st.halted = false) :
    (stepwiseStep icOf thetaDag st).icStar ≤ (icOf st.mCand : WithTop ℝ) := by
  simp only [stepwiseStep, h, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : (icOf st.mCand : WithTop ℝ) < st.icStar
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    split_ifs <;> exact not_lt.mp hlt

private def ValidStepwiseInv {p : ℕ} (icOf : Finset (Fin p) → ℝ) (st : StepwiseState p) : Prop :=
  1 ≤ st.k ∧ (st.adaptive = true → st.mode = .forward) ∧ (st.adaptive = false → st.k = 1) ∧
  (st.icStar = ⊤ ∨ st.icStar = (icOf st.mStar : WithTop ℝ)) ∧
  (st.icStar ≠ ⊤ → st.halted = false →
    match st.mode with
    | .forward => st.mCand.card = st.mStar.card - min st.k st.mStar.card
    | .backward => st.mCand.card = st.mStar.card + min 1 (p - st.mStar.card))

private lemma validStepwiseInv_init (p : ℕ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (icOf : Finset (Fin p) → ℝ) :
    ValidStepwiseInv icOf (initStepwiseState p k₀) :=
  ⟨hk₀, fun _ ↦ rfl, fun h ↦ Bool.noConfusion h, Or.inl rfl, fun h ↦ absurd rfl h⟩

/-- Integer Lyapunov potential strictly decreasing on every non-halted step. -/
def stepwisePotential (p : ℕ) (st : StepwiseState p) : ℕ :=
  if st.halted then 0
  else if st.icStar = ⊤ then 2 * p + 5
  else match st.mode with
    | .forward =>
        (p + 2) + st.mStar.card + (if st.adaptive then (if 1 < st.k then 2 else 1) else 0)
    | .backward => (p - st.mStar.card) + 1

private lemma validStepwiseInv_and_potential_lt {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) {st : StepwiseState p}
    (hinv : ValidStepwiseInv icOf st) (hnh : st.halted = false) :
    ValidStepwiseInv icOf (stepwiseStep icOf thetaDag st) ∧
      stepwisePotential p (stepwiseStep icOf thetaDag st) < stepwisePotential p st := by
  obtain ⟨hk, had_mode, hnad_k, hic_eq, hcard⟩ := hinv
  have hstar_le : st.mStar.card ≤ p := (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
  have hcand_le : st.mCand.card ≤ p := (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
  simp only [stepwiseStep, hnh, Bool.false_eq_true, ↓reduceIte]
  set ic' : WithTop ℝ := (icOf st.mCand : WithTop ℝ)
  have hic'_ne : ic' ≠ ⊤ := WithTop.coe_ne_top
  by_cases hlt : ic' < st.icStar
  · simp only [hlt, ↓reduceIte]
    refine ⟨⟨hk, ?_, ?_, Or.inr rfl, ?_⟩, ?_⟩
    · intro had'; by_cases h1 : st.adaptive && decide (st.k = 1) <;> simp_all
    · intro hnad'
      by_cases h1 : st.adaptive && decide (st.k = 1)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.2
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnad'; exact hnad_k hnad'
    · intro _ _; cases hm : st.mode
      · exact card_updateMask_forward (thetaDag st) st.mCand st.k
      · have had_f : st.adaptive = false := by
          cases ha : st.adaptive
          · rfl
          · exfalso; have := had_mode ha; rw [hm] at this; cases this
        rw [hnad_k had_f]; exact card_updateMask_backward (thetaDag st) st.mCand 1
    · rcases hic_eq with htop | hic_star
      · cases hm : st.mode
        · simp only [stepwisePotential, hnh, htop, hic'_ne, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> omega
        · simp only [stepwisePotential, hnh, htop, hic'_ne, Bool.false_eq_true, ↓reduceIte]
          omega
      · have hne : st.icStar ≠ ⊤ := hic_star ▸ WithTop.coe_ne_top
        have hne_m : st.mCand ≠ st.mStar := by
          intro he; dsimp [ic'] at hlt; rw [he, hic_star] at hlt; exact lt_irrefl _ hlt
        have hc := hcard hne hnh
        cases hm : st.mode
        · rw [hm] at hc
          have : 0 < st.mStar.card := by
            by_contra h0
            exact hne_m ((Finset.card_eq_zero.mp (by omega)).trans
              (Finset.card_eq_zero.mp (by omega)).symm)
          simp only [stepwisePotential, hnh, hne, hic'_ne, hm, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp_all <;> omega
        · rw [hm] at hc
          have : st.mStar.card < p := by
            by_contra hge
            exact hne_m ((Finset.eq_univ_of_card st.mCand (by simp; omega)).trans
              (Finset.eq_univ_of_card st.mStar (by simp; omega)).symm)
          simp only [stepwisePotential, hnh, hne, hic'_ne, hm, Bool.false_eq_true, ↓reduceIte]
          omega
  · simp only [hlt, ↓reduceIte]
    have hne : st.icStar ≠ ⊤ := fun ht ↦ hlt (ht ▸ WithTop.coe_lt_top _)
    by_cases hb1 : (st.adaptive && decide (1 < st.k)) = true
    · simp only [hb1, ↓reduceIte]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
      have hmf : st.mode = .forward := had_mode hb1.1
      refine ⟨⟨le_rfl, fun _ ↦ hmf, fun h ↦ Bool.noConfusion (hb1.1.symm.trans h), hic_eq,
        fun _ _ ↦ hmf ▸ card_updateMask_forward (thetaDag st) st.mStar 1⟩, ?_⟩
      simp [stepwisePotential, hnh, hne, hmf, hb1.1, hb1.2]
    · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      by_cases hb2 : (st.adaptive && decide (st.k = 1)) = true
      · simp only [hb2, ↓reduceIte]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2
        have hmf : st.mode = .forward := had_mode hb2.1
        refine ⟨⟨by omega, fun h ↦ Bool.noConfusion h, fun _ ↦ hb2.2, hic_eq,
          fun _ _ ↦ card_updateMask_backward (thetaDag st) st.mStar 1⟩, ?_⟩
        simp only [stepwisePotential, hnh, hne, hmf, hb2.1, hb2.2, lt_irrefl, ↓reduceIte,
          Bool.false_eq_true]; omega
      · simp only [hb2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hk, had_mode, hnad_k, hic_eq, fun _ hh ↦ Bool.noConfusion hh⟩, ?_⟩
        cases hm : st.mode
        · simp only [stepwisePotential, hnh, hne, hm, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> omega
        · simp only [stepwisePotential, hnh, hne, hm, Bool.false_eq_true, ↓reduceIte]
          omega

/-- Universal fuel bound $2p + 5$ guaranteeing termination for every $p$ and $k_0 \ge 1$. -/
def stepwiseMaxFuel (p : ℕ) : ℕ := 2 * p + 5

theorem stepwiseMaxFuel_def (p : ℕ) : stepwiseMaxFuel p = 2 * p + 5 := by rfl

private lemma halted_of_potential_le {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) :
    ∀ (fuel : ℕ) (st : StepwiseState p), ValidStepwiseInv icOf st →
      stepwisePotential p st ≤ fuel → ((stepwiseStep icOf thetaDag)^[fuel] st).halted = true
  | 0, st, hinv, hle => by
    cases hh : st.halted
    · exact absurd hle (not_le.mpr
        (Nat.zero_lt_of_lt (validStepwiseInv_and_potential_lt icOf thetaDag hinv hh).2))
    · exact hh
  | fuel + 1, st, hinv, hle => by
    cases hh : st.halted
    · rw [Function.iterate_succ_apply]
      have ⟨hinv', hlt⟩ := validStepwiseInv_and_potential_lt icOf thetaDag hinv hh
      exact halted_of_potential_le icOf thetaDag fuel _ hinv' (by omega)
    · rw [stepwiseStep_iterate_of_halted icOf thetaDag hh]; exact hh

/-- Unconditional termination: for any $p$, $k_0 \ge 1$, `icOf`, and `thetaDag`, the stepwise
selection loop halts within `stepwiseMaxFuel p = 2 * p + 5` iterations. -/
theorem halted_iterate_stepwiseMaxFuel {p k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (icOf : Finset (Fin p) → ℝ) (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) :
    ((stepwiseStep icOf thetaDag)^[stepwiseMaxFuel p] (initStepwiseState p k₀)).halted = true :=
  halted_of_potential_le icOf thetaDag (stepwiseMaxFuel p) (initStepwiseState p k₀)
    (validStepwiseInv_init p hk₀ icOf)
    (by simp [stepwisePotential, initStepwiseState_def, stepwiseMaxFuel_def])

/-- The loop remains halted at every iteration count $N \ge 2p + 5$ (including $p / k_0 + 2p +
5$). -/
theorem halted_iterate_of_le {p k₀ N : ℕ} (hk₀ : 1 ≤ k₀) (hN : stepwiseMaxFuel p ≤ N)
    (icOf : Finset (Fin p) → ℝ) (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) :
    ((stepwiseStep icOf thetaDag)^[N] (initStepwiseState p k₀)).halted = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm, Function.iterate_add_apply,
    stepwiseStep_iterate_of_halted icOf thetaDag (halted_iterate_stepwiseMaxFuel hk₀ icOf thetaDag)]
  exact halted_iterate_stepwiseMaxFuel hk₀ icOf thetaDag

private lemma validStepwiseInv_iterate {p k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (icOf : Finset (Fin p) → ℝ) (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    ValidStepwiseInv icOf ((stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)) := by
  induction t with
  | zero => exact validStepwiseInv_init p hk₀ icOf
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set st := (stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)
    cases hh : st.halted
    · exact (validStepwiseInv_and_potential_lt icOf thetaDag ih hh).1
    · rwa [stepwiseStep_of_halted icOf thetaDag hh]

/-- Whenever `adaptive = true` along an iterate starting from `initStepwiseState p k₀` ($k_0 \ge
1$), the active search mode is `.forward`. -/
theorem stepwiseStep_iterate_mode_of_adaptive {p k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (icOf : Finset (Fin p) → ℝ) (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) (t : ℕ)
    (had : ((stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)).adaptive = true) :
    ((stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)).mode = .forward :=
  (validStepwiseInv_iterate hk₀ icOf thetaDag t).2.1 had

/-- At any iteration $t > s$ where step $s$ was non-halted, the incumbent model `mStar` achieves
`icOf mStar ≤ icOf mCand` for the candidate evaluated at step $s$. -/
theorem icOf_mStar_le_of_evaluated {p k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (icOf : Finset (Fin p) → ℝ) (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p))
    {s t : ℕ} (hst : s < t)
    (hnh : ((stepwiseStep icOf thetaDag)^[s] (initStepwiseState p k₀)).halted = false) :
    icOf ((stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)).mStar ≤
      icOf ((stepwiseStep icOf thetaDag)^[s] (initStepwiseState p k₀)).mCand := by
  have h1 : ((stepwiseStep icOf thetaDag)^[1] (initStepwiseState p k₀)).icStar ≠ ⊤ := by
    simp [stepwiseStep, initStepwiseState_def]
  have ht_ne : ((stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)).icStar ≠ ⊤ := fun ht ↦
    h1 (top_le_iff.mp (ht ▸ stepwiseStep_iterate_icStar_anti icOf thetaDag
      (initStepwiseState p k₀) (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hst))))
  have hic_eq := (validStepwiseInv_iterate hk₀ icOf thetaDag t).2.2.2.1.resolve_left ht_ne
  have hchain : ((stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)).icStar ≤
      (icOf ((stepwiseStep icOf thetaDag)^[s] (initStepwiseState p k₀)).mCand : WithTop ℝ) :=
    (stepwiseStep_iterate_icStar_anti icOf thetaDag (initStepwiseState p k₀)
      (Nat.succ_le_of_lt hst)).trans
      (Function.iterate_succ_apply' _ s _ ▸ stepwiseStep_icStar_le_icOf_mCand icOf thetaDag hnh)
  exact WithTop.coe_le_coe.mp (hic_eq ▸ hchain)

/-! ### 3. Discrete-convex local-to-global BIC optimality -/

/-- Discrete convexity of $B : \{0, \ldots, p\} \to \mathbb{R}$ via nonnegative second
differences: $B(n + 1) - B(n) \le B(n + 2) - B(n + 1)$. -/
def IsDiscreteConvex {p : ℕ} (B : Fin (p + 1) → ℝ) : Prop :=
  ∀ (n : ℕ) (hn : n + 2 ≤ p),
    B ⟨n + 1, by omega⟩ - B ⟨n, by omega⟩ ≤ B ⟨n + 2, by omega⟩ - B ⟨n + 1, by omega⟩

theorem isDiscreteConvex_def {p : ℕ} (B : Fin (p + 1) → ℝ) :
    IsDiscreteConvex B = ∀ (n : ℕ) (hn : n + 2 ≤ p),
      B ⟨n + 1, by omega⟩ - B ⟨n, by omega⟩ ≤ B ⟨n + 2, by omega⟩ - B ⟨n + 1, by omega⟩ := by rfl

private lemma discreteConvex_diff_mono {p : ℕ} {B : Fin (p + 1) → ℝ} (hB : IsDiscreteConvex B)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 1 ≤ p) :
    B ⟨i + 1, by omega⟩ - B ⟨i, by omega⟩ ≤ B ⟨j + 1, by omega⟩ - B ⟨j, by omega⟩ := by
  have aux : ∀ d : ℕ, (hd : i + d + 1 ≤ p) →
      B ⟨i + 1, by omega⟩ - B ⟨i, by omega⟩ ≤ B ⟨i + d + 1, by omega⟩ - B ⟨i + d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have heq : (⟨i + (d + 1) + 1, by omega⟩ : Fin (p + 1)) = ⟨i + d + 2, by omega⟩ :=
        Fin.ext (by simp; omega)
      have heq' : (⟨i + (d + 1), by omega⟩ : Fin (p + 1)) = ⟨i + d + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq, heq']
      exact (ih (by omega)).trans (hB (i + d) (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact aux d hj

/-- Under `IsDiscreteConvex B`, any interior cardinality $0 < n^* < p$ satisfying
$B(n^*) \le B(n^* - 1)$ and $B(n^*) \le B(n^* + 1)$ globally minimizes $B$ over $\{0, \ldots,
p\}$. -/
theorem isMinOn_univ_of_isDiscreteConvex {p : ℕ} {B : Fin (p + 1) → ℝ}
    (hB : IsDiscreteConvex B) {nStar : Fin (p + 1)} (hpos : 0 < nStar.1) (hlt : nStar.1 < p)
    (hleft : B nStar ≤ B ⟨nStar.1 - 1, by omega⟩)
    (hright : B nStar ≤ B ⟨nStar.1 + 1, by omega⟩) : IsMinOn B univ nStar := by
  rw [isMinOn_iff]; intro m _
  rcases le_or_gt nStar.1 m.1 with hge | hsm
  · have hind : ∀ t : ℕ, (ht : nStar.1 + t ≤ p) → B nStar ≤ B ⟨nStar.1 + t, by omega⟩ := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hstep := discreteConvex_diff_mono hB (Nat.le_add_right nStar.1 t) (by omega)
        have he1 : (⟨nStar.1 + (t + 1), by omega⟩ : Fin (p + 1)) = ⟨nStar.1 + t + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        have he0 : (⟨nStar.1, by omega⟩ : Fin (p + 1)) = nStar := Fin.ext rfl
        rw [he0] at hstep; rw [he1]; linarith [ih (by omega)]
    rw [show m = ⟨nStar.1 + (m.1 - nStar.1), by omega⟩ from Fin.ext (by simp; omega)]
    exact hind (m.1 - nStar.1) (by omega)
  · have hind : ∀ t : ℕ, (ht : t ≤ nStar.1) → B nStar ≤ B ⟨nStar.1 - t, by omega⟩ := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hstep := discreteConvex_diff_mono hB
          (show nStar.1 - (t + 1) ≤ nStar.1 - 1 by omega) (by omega)
        have he1 : (⟨nStar.1 - (t + 1) + 1, by omega⟩ : Fin (p + 1)) =
            ⟨nStar.1 - t, by omega⟩ := Fin.ext (by simp; omega)
        have he2 : (⟨nStar.1 - 1 + 1, by omega⟩ : Fin (p + 1)) = nStar := Fin.ext (by simp; omega)
        rw [he1, he2] at hstep; linarith [ih (by omega)]
    rw [show m = ⟨nStar.1 - (nStar.1 - m.1), by omega⟩ from Fin.ext (by simp; omega)]
    exact hind (nStar.1 - m.1) (by omega)

end

end Papers.arxiv_2406_06707
