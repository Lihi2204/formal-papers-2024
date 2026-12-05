module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08714.ConcreteModel
public import Papers.arxiv_2410_08714.JumpDecomposition

/-!
# Partial-Revelation Cylinder Invariant for the Concrete σ-MultiQueue

This internal helper module develops the partially revealed queue configuration (`RevealedState`),
its cylinder event (`cylinderSet`), and the exact one-step cylinder-measure transition formula
`initAssignMeasure_nextRevealed` matching `jumpWeight` from `JumpDecomposition.lean`
(Figure 3(b)–(d) in `arXiv:2410.08714`, `main.tex`, lines 296–331).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2410_08714

/-! ### Partial-revelation cylinder invariant -/

/-- A partially revealed MultiQueue configuration (Figure 3(b) in `main.tex`, lines 298–306):
the finite set of deleted `(element, queue)` pairs, the strictly increasing current top-elements
`tops`, and the queue-label permutation `perm`. -/
structure RevealedState (n : ℕ) where
  /-- Finite set of `(element, queue)` pairs already deleted and revealed. -/
  deleted : Finset (ℕ × Fin n)
  /-- Strictly increasing vector of the `n` currently revealed queue top elements. -/
  tops : Fin n → ℕ
  /-- Permutation matching each sorted rank `i : Fin n` to the queue holding `tops i`. -/
  perm : Equiv.Perm (Fin n)
  deriving DecidableEq

/-- `RevealedState n` is countable. -/
instance countable_revealedState (n : ℕ) : Countable (RevealedState n) := by
  refine Function.Injective.countable
    (f := fun R : RevealedState n => (R.deleted, R.tops, R.perm)) ?_
  intro R₁ R₂ h
  rcases R₁ with ⟨d₁, t₁, p₁⟩
  rcases R₂ with ⟨d₂, t₂, p₂⟩
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Set of deleted natural numbers recorded in a `RevealedState`. -/
def delElems {n : ℕ} (R : RevealedState n) : Finset ℕ :=
  R.deleted.image Prod.fst

/-- Gap vector extracted from a `RevealedState`. -/
def gapOf {n : ℕ} (R : RevealedState n) : State n :=
  fun i =>
    ((Finset.Ioo (R.tops ⟨i.1, by omega⟩) (R.tops ⟨i.1 + 1, by omega⟩)).filter
      (· ∉ delElems R)).card

/-- Well-formedness of a partially revealed state. -/
structure IsValidRevealed {n : ℕ} [NeZero n] (R : RevealedState n) : Prop where
  strictMono_tops : StrictMono R.tops
  deleted_func : ∀ p ∈ R.deleted, ∀ q ∈ R.deleted, p.1 = q.1 → p.2 = q.2
  tops_not_del : ∀ i : Fin n, R.tops i ∉ delElems R
  del_lt_last : ∀ p ∈ R.deleted, p.1 < R.tops ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- Cylinder event of assignments `c : ℕ → Fin n` consistent with a revealed state `R`. -/
def cylinderSet {n : ℕ} (R : RevealedState n) : Set (ℕ → Fin n) :=
  {c | (∀ p ∈ R.deleted, c p.1 = p.2) ∧
       (∀ i : Fin n, c (R.tops i) = R.perm i) ∧
       (∀ i : Fin n, ∀ x < R.tops i, x ∉ delElems R → c x ≠ R.perm i)}

/-- Allowed queue assignments at coordinate `x : ℕ` in `cylinderSet R`. -/
private def allowedAt {n : ℕ} (R : RevealedState n) (x : ℕ) : Finset (Fin n) :=
  by
    classical
    exact if hdel : ∃ q : Fin n, (x, q) ∈ R.deleted then
      {Classical.choose hdel}
    else if htop : ∃ i : Fin n, R.tops i = x then
      {R.perm (Classical.choose htop)}
    else
      Finset.univ.filter fun q => ∀ i : Fin n, x < R.tops i → q ≠ R.perm i

/-- `cylinderSet R` is an explicit finite-support product cylinder over `Finset.range N` for any
`N > R.tops (n - 1)`. -/
private theorem cylinderSet_eq_pi {n : ℕ} [NeZero n] {R : RevealedState n}
    (hR : IsValidRevealed R) {N : ℕ}
    (hN : R.tops ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < N) :
    cylinderSet R = Set.pi (Finset.range N : Set ℕ) (fun x => (allowedAt R x : Set (Fin n))) := by
  classical
  ext c
  simp only [cylinderSet, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨hdel, htop, hlt⟩ x _
    unfold allowedAt
    split_ifs with hd ht
    · have hmem : (x, Classical.choose hd) ∈ R.deleted := Classical.choose_spec hd
      simp [hdel _ hmem]
    · have hteq : R.tops (Classical.choose ht) = x := Classical.choose_spec ht
      simp only [Finset.mem_singleton]
      exact (congrArg c hteq).symm.trans (htop (Classical.choose ht))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hxi
      have hxnd : x ∉ delElems R := by
        intro hmem
        obtain ⟨⟨y, q⟩, hq, hxy⟩ := Finset.mem_image.mp hmem
        dsimp only at hxy
        subst hxy
        exact hd ⟨q, hq⟩
      exact hlt i x hxi hxnd
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hp_lt : p.1 < N := (hR.del_lt_last p hp).trans hN
      have hmem := hall p.1 hp_lt
      unfold allowedAt at hmem
      have hd : ∃ q : Fin n, (p.1, q) ∈ R.deleted := ⟨p.2, hp⟩
      simp only [hd, ↓reduceDIte, Finset.mem_singleton] at hmem
      have hch : (p.1, Classical.choose hd) ∈ R.deleted := Classical.choose_spec hd
      rw [hmem]
      exact hR.deleted_func _ hch p hp rfl
    · intro i
      have hi_le : R.tops i ≤ R.tops ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
        hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      have hi_lt : R.tops i < N := lt_of_le_of_lt hi_le hN
      have hmem := hall (R.tops i) hi_lt
      unfold allowedAt at hmem
      have hnd : ¬ ∃ q : Fin n, (R.tops i, q) ∈ R.deleted := by
        rintro ⟨q, hq⟩
        exact hR.tops_not_del i (Finset.mem_image.mpr ⟨(R.tops i, q), hq, rfl⟩)
      have ht : ∃ j : Fin n, R.tops j = R.tops i := ⟨i, rfl⟩
      simp only [hnd, ↓reduceDIte, ht, Finset.mem_singleton] at hmem
      have hjeq : Classical.choose ht = i :=
        hR.strictMono_tops.injective (Classical.choose_spec ht)
      rw [hmem, hjeq]
    · intro i x hxi hxnd
      have hi_le : R.tops i ≤ R.tops ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
        hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      have hx_lt : x < N := (lt_of_lt_of_le hxi hi_le).trans hN
      have hmem := hall x hx_lt
      unfold allowedAt at hmem
      have hnd : ¬ ∃ q : Fin n, (x, q) ∈ R.deleted := by
        rintro ⟨q, hq⟩
        exact hxnd (Finset.mem_image.mpr ⟨(x, q), hq, rfl⟩)
      by_cases ht : ∃ j : Fin n, R.tops j = x
      · simp only [hnd, ↓reduceDIte, ht, Finset.mem_singleton] at hmem
        have hjeq : R.tops (Classical.choose ht) = x := Classical.choose_spec ht
        have hjne : Classical.choose ht ≠ i := fun h => by rw [h] at hjeq; omega
        rw [hmem]
        exact R.perm.injective.ne hjne
      · simp only [hnd, ↓reduceDIte, ht, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem i hxi

/-- Exact measure of `cylinderSet R` under `initAssignMeasure n`. -/
private theorem initAssignMeasure_cylinderSet {n : ℕ} [NeZero n] {R : RevealedState n}
    (hR : IsValidRevealed R) {N : ℕ}
    (hN : R.tops ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < N) :
    initAssignMeasure n (cylinderSet R) =
      ∏ x ∈ Finset.range N, ((allowedAt R x).card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
  rw [cylinderSet_eq_pi hR hN, initAssignMeasure_pi]

/-- `cylinderSet R` is measurable. -/
theorem measurableSet_cylinderSet {n : ℕ} [NeZero n] {R : RevealedState n}
    (hR : IsValidRevealed R) :
    MeasurableSet (cylinderSet R) := by
  rw [cylinderSet_eq_pi hR (Nat.lt_succ_self _)]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.of_discrete

/-- Cardinality of `allowedAt R x` at a deleted element is `1`. -/
private theorem card_allowedAt_del {n : ℕ} {R : RevealedState n} {x : ℕ} (hx : x ∈ delElems R) :
    (allowedAt R x).card = 1 := by
  classical
  obtain ⟨⟨y, q⟩, hq, hxy⟩ := Finset.mem_image.mp hx
  dsimp only at hxy
  subst hxy
  unfold allowedAt
  have hd : ∃ q : Fin n, (y, q) ∈ R.deleted := ⟨q, hq⟩
  simp [hd]

/-- Cardinality of `allowedAt R x` at a top-element is `1`. -/
private theorem card_allowedAt_top {n : ℕ} [NeZero n] {R : RevealedState n}
    (hR : IsValidRevealed R) (j : Fin n) :
    (allowedAt R (R.tops j)).card = 1 := by
  classical
  have hnd : ¬ ∃ q : Fin n, (R.tops j, q) ∈ R.deleted := by
    rintro ⟨q, hq⟩; exact hR.tops_not_del j (Finset.mem_image.mpr ⟨(R.tops j, q), hq, rfl⟩)
  have ht : ∃ i : Fin n, R.tops i = R.tops j := ⟨j, rfl⟩
  unfold allowedAt
  simp [hnd, ht]

/-- Cardinality of `allowedAt R x` below `R.tops 0` for a non-deleted element is `0`. -/
private theorem card_allowedAt_lt_first {n : ℕ} [NeZero n] {R : RevealedState n}
    (hR : IsValidRevealed R) {x : ℕ} (hxnd : x ∉ delElems R)
    (hlt : x < R.tops ⟨0, NeZero.pos n⟩) :
    (allowedAt R x).card = 0 := by
  classical
  have hnd : ¬ ∃ q : Fin n, (x, q) ∈ R.deleted := by
    rintro ⟨q, hq⟩; exact hxnd (Finset.mem_image.mpr ⟨(x, q), hq, rfl⟩)
  have hnt : ¬ ∃ j : Fin n, R.tops j = x := by
    rintro ⟨j, hj⟩
    have hle : R.tops ⟨0, NeZero.pos n⟩ ≤ R.tops j :=
      hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1))
    omega
  unfold allowedAt
  simp only [hnd, hnt, ↓reduceDIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_imp_iff, not_forall, Classical.not_not]
  intro q
  refine ⟨R.perm.symm q, ?_, (R.perm.apply_symm_apply q).symm⟩
  exact lt_of_lt_of_le hlt
    (hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))

/-- Cardinality of `allowedAt R x` when `x` is a non-deleted non-top element in interval
`(R.tops k, R.tops (k + 1))` (or `> R.tops (n - 1)` for `k = n - 1`). -/
private theorem card_allowedAt_interval {n : ℕ} [NeZero n] {R : RevealedState n}
    (hR : IsValidRevealed R) (x : ℕ) (hxnd : x ∉ delElems R)
    (k : Fin n) (hlo : R.tops k < x) (hhi : ∀ h : k.1 + 1 < n, x < R.tops ⟨k.1 + 1, h⟩) :
    (allowedAt R x).card = k.1 + 1 := by
  classical
  have hxnt : ∀ j : Fin n, R.tops j ≠ x := by
    intro j hj
    by_cases hjk : j.1 ≤ k.1
    · have := hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr hjk); omega
    · have hlt_n : k.1 + 1 < n := by omega
      have h1 := hhi hlt_n
      have h2 := hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega :
        (⟨k.1 + 1, hlt_n⟩ : Fin n).1 ≤ j.1))
      omega
  have hnd : ¬ ∃ q : Fin n, (x, q) ∈ R.deleted := by
    rintro ⟨q, hq⟩; exact hxnd (Finset.mem_image.mpr ⟨(x, q), hq, rfl⟩)
  have hnt : ¬ ∃ j : Fin n, R.tops j = x := by rintro ⟨j, hj⟩; exact hxnt j hj
  unfold allowedAt
  simp only [hnd, hnt, ↓reduceDIte]
  have heq : (Finset.univ.filter fun q : Fin n => ∀ i : Fin n, x < R.tops i → q ≠ R.perm i) =
      (Finset.univ.filter (fun j : Fin n => j.1 ≤ k.1)).image R.perm := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hq
      refine ⟨R.perm.symm q, ?_, R.perm.apply_symm_apply q⟩
      by_contra hgt
      have hge : k.1 + 1 ≤ (R.perm.symm q).1 := by omega
      have hlt_n : k.1 + 1 < n := lt_of_le_of_lt hge (R.perm.symm q).2
      have hxlt : x < R.tops (R.perm.symm q) :=
        lt_of_lt_of_le (hhi hlt_n) (hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr hge))
      exact hq (R.perm.symm q) hxlt (R.perm.apply_symm_apply q).symm
    · rintro ⟨j, hjk, rfl⟩ i hxi heq
      have hji : j = i := R.perm.injective heq
      subst hji
      have := hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr hjk)
      omega
  rw [heq, Finset.card_image_of_injective _ R.perm.injective]
  have hbij : (Finset.univ.filter fun j : Fin n => j.1 ≤ k.1).image Fin.val =
      Finset.range (k.1 + 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; omega
    · intro hm; exact ⟨⟨m, by omega⟩, by dsimp only; omega, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]

/-- Updated revealed state after deleting `R.tops i` and discovering that the new top of queue
`R.perm i` is `y` inside interval `k` (`i ≤ k`, `R.tops k < y`, `y < R.tops (k+1)` if `k+1 < n`). -/
def nextRevealed {n : ℕ} (R : RevealedState n) (i k : Fin n) (hik : i.1 ≤ k.1)
    (y : ℕ) : RevealedState n where
  deleted := insert (R.tops i, R.perm i) R.deleted
  tops := fun j =>
    if j.1 < i.1 then R.tops j
    else if hjk : j.1 < k.1 then R.tops ⟨j.1 + 1, by omega⟩
    else if j.1 = k.1 then y
    else R.tops j
  perm :=
    { toFun := fun j =>
        if j.1 < i.1 then R.perm j
        else if hjk : j.1 < k.1 then R.perm ⟨j.1 + 1, by omega⟩
        else if j.1 = k.1 then R.perm i
        else R.perm j
      invFun := fun q =>
        let j := R.perm.symm q
        if j.1 < i.1 then j
        else if j.1 = i.1 then k
        else if j.1 ≤ k.1 then ⟨j.1 - 1, by omega⟩
        else j
      left_inv := fun j => by
        dsimp only
        by_cases h1 : j.1 < i.1
        · simp [h1]
        · by_cases h2 : j.1 < k.1
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Equiv.symm_apply_apply]
            have h3 : ¬ j.1 + 1 < i.1 := by omega
            have h4 : j.1 + 1 ≠ i.1 := by omega
            have h5 : j.1 + 1 ≤ k.1 := by omega
            simp only [h3, h4, h5, ↓reduceIte]
            exact Fin.ext (by dsimp only; omega)
          · by_cases h3 : j.1 = k.1
            · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
              simp only [h3, ↓reduceIte, Equiv.symm_apply_apply]
              have h4 : ¬ i.1 < i.1 := lt_irrefl _
              simp only [h4, ↓reduceIte]
              exact Fin.ext h3.symm
            · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, Equiv.symm_apply_apply]
              have h5 : j.1 ≠ i.1 := by omega
              have h6 : ¬ j.1 ≤ k.1 := by omega
              simp only [h5, h6, ↓reduceIte]
      right_inv := fun q => by
        dsimp only
        have haux : ∀ j : Fin n,
            (let j' : Fin n :=
              if j.1 < i.1 then j
              else if j.1 = i.1 then k
              else if j.1 ≤ k.1 then ⟨j.1 - 1, by omega⟩
              else j
             if j'.1 < i.1 then R.perm j'
             else if hjk : j'.1 < k.1 then R.perm ⟨j'.1 + 1, by omega⟩
             else if j'.1 = k.1 then R.perm i
             else R.perm j') = R.perm j := by
          intro j
          by_cases h1 : j.1 < i.1
          · simp only [h1, ↓reduceIte]
          · by_cases h2 : j.1 = i.1
            · have hji : j = i := Fin.ext h2
              have h3 : ¬ k.1 < i.1 := by omega
              have h4 : ¬ k.1 < k.1 := lt_irrefl _
              simp only [h1, ↓reduceIte]
              simp only [h2, ↓reduceIte]
              simp only [h3, h4, ↓reduceDIte, ↓reduceIte, hji]
            · by_cases h3 : j.1 ≤ k.1
              · have h4 : ¬ j.1 - 1 < i.1 := by omega
                have h5 : j.1 - 1 < k.1 := by omega
                simp only [h1, h2, h3, ↓reduceIte]
                simp only [h4, h5, ↓reduceDIte, ↓reduceIte]
                congr 1; exact Fin.ext (by dsimp only; omega)
              · have h4 : ¬ j.1 < k.1 := by omega
                have h5 : j.1 ≠ k.1 := by omega
                simp only [h1, h2, h3, ↓reduceIte]
                simp only [h4, h5, ↓reduceDIte, ↓reduceIte]
        simpa using haux (R.perm.symm q) }

/-- `delElems (nextRevealed R i k hik y) = insert (R.tops i) (delElems R)`. -/
theorem delElems_nextRevealed {n : ℕ} (R : RevealedState n) (i k : Fin n)
    (hik : i.1 ≤ k.1) (y : ℕ) :
    delElems (nextRevealed R i k hik y) = insert (R.tops i) (delElems R) := by
  simp [delElems, nextRevealed]

/-- `nextRevealed` preserves `IsValidRevealed`. -/
theorem nextRevealed_valid {n : ℕ} [NeZero n] {R : RevealedState n}
    (hR : IsValidRevealed R) (i k : Fin n) (hik : i.1 ≤ k.1) (y : ℕ)
    (hlo : R.tops k < y) (hhi : ∀ h : k.1 + 1 < n, y < R.tops ⟨k.1 + 1, h⟩)
    (hynd : y ∉ delElems R) :
    IsValidRevealed (nextRevealed R i k hik y) := by
  have hmono : StrictMono (nextRevealed R i k hik y).tops := by
    intro a b hab
    have hab' : a.1 < b.1 := hab
    dsimp only [nextRevealed]
    split_ifs with ha1 ha2 ha3 hb1 hb2 hb3
    all_goals try (exact hR.strictMono_tops (Fin.mk_lt_mk.mpr (by omega)))
    all_goals try (
      have : R.tops ⟨a.1 + 1, by omega⟩ ≤ R.tops k :=
        hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      omega)
    all_goals try (
      have : R.tops a ≤ R.tops k :=
        hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by omega))
      omega)
    have hkb : k.1 + 1 < n := by omega
    have h1 : y < R.tops ⟨k.1 + 1, hkb⟩ := hhi hkb
    have h2 : R.tops ⟨k.1 + 1, hkb⟩ ≤ R.tops b :=
      hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    omega
  refine ⟨hmono, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    simp only [nextRevealed, Finset.mem_insert] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · exfalso; exact hR.tops_not_del i (Finset.mem_image.mpr ⟨q, hq, hpq.symm⟩)
    · exfalso; exact hR.tops_not_del i (Finset.mem_image.mpr ⟨p, hp, hpq⟩)
    · exact hR.deleted_func p hp q hq hpq
  · intro j
    rw [delElems_nextRevealed, Finset.mem_insert]
    rintro (heq | hdel)
    · dsimp only [nextRevealed] at heq
      split_ifs at heq with h1 h2 h3
      · exact (hR.strictMono_tops (Fin.mk_lt_mk.mpr h1)).ne heq
      · exact (hR.strictMono_tops (Fin.mk_lt_mk.mpr (by omega))).ne' heq
      · have hle : R.tops i ≤ R.tops k := hR.strictMono_tops.monotone hik; omega
      · exact (hR.strictMono_tops (Fin.mk_lt_mk.mpr (by omega))).ne' heq
    · dsimp only [nextRevealed] at hdel
      split_ifs at hdel with h1 h2 h3
      · exact hR.tops_not_del j hdel
      · exact hR.tops_not_del ⟨j.1 + 1, by omega⟩ hdel
      · exact hynd hdel
      · exact hR.tops_not_del j hdel
  · intro p hp
    have hn : 0 < n := NeZero.pos n
    have hlast_ge : R.tops ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤
        (nextRevealed R i k hik y).tops ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      dsimp only [nextRevealed]
      split_ifs with h1 h2 h3
      · exact le_rfl
      · omega
      · have hkeq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
        rw [← hkeq]; exact le_of_lt hlo
      · exact le_rfl
    simp only [nextRevealed, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · dsimp only
      by_cases hilast : i.1 < n - 1
      · exact lt_of_lt_of_le (hR.strictMono_tops (Fin.mk_lt_mk.mpr hilast)) hlast_ge
      · have hieq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
        have hkeq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
        have htop_last :
            (nextRevealed R i k hik y).tops ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = y := by
          dsimp only [nextRevealed]
          have h1 : ¬ n - 1 < i.1 := by omega
          have h2 : ¬ n - 1 < k.1 := by omega
          have h3 : n - 1 = k.1 := by omega
          simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          simp only [h3, ↓reduceIte]
        rw [htop_last, hieq, ← hkeq]
        exact hlo
    · exact lt_of_lt_of_le (hR.del_lt_last p hp) hlast_ge

/-- The cylinder of `nextRevealed` is contained in the cylinder of `R`. -/
theorem cylinderSet_nextRevealed_subset {n : ℕ} [NeZero n] {R : RevealedState n}
    (hR : IsValidRevealed R) (i k : Fin n) (hik : i.1 ≤ k.1) (y : ℕ)
    (hlo : R.tops k < y) :
    cylinderSet (nextRevealed R i k hik y) ⊆ cylinderSet R := by
  intro c ⟨hdel, htop, hlt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact hdel p (Finset.mem_insert_of_mem hp)
  · intro j
    by_cases h1 : j.1 < i.1
    · have hj := htop j
      dsimp only [nextRevealed, Equiv.coe_fn_mk] at hj
      simpa only [h1, ↓reduceIte] using hj
    · by_cases h2 : j = i
      · subst h2
        exact hdel (R.tops j, R.perm j) (Finset.mem_insert_self _ _)
      · by_cases h3 : j.1 ≤ k.1
        · let j' : Fin n := ⟨j.1 - 1, by omega⟩
          have hj := htop j'
          dsimp only [nextRevealed, Equiv.coe_fn_mk, j'] at hj
          have ha : ¬ j.1 - 1 < i.1 := by
            have : j.1 ≠ i.1 := fun h => h2 (Fin.ext h); omega
          have hb : j.1 - 1 < k.1 := by omega
          simp only [ha, hb, ↓reduceIte, ↓reduceDIte] at hj
          have hjeq : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          rwa [hjeq] at hj
        · have hj := htop j
          dsimp only [nextRevealed, Equiv.coe_fn_mk] at hj
          have ha : ¬ j.1 < k.1 := by omega
          have hb : j.1 ≠ k.1 := by omega
          simpa only [h1, ha, hb, ↓reduceIte, ↓reduceDIte] using hj
  · intro j x hxi hxnd
    by_cases hxeq : x = R.tops i
    · subst hxeq
      have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hxi
      have hci : c (R.tops i) = R.perm i := hdel (R.tops i, R.perm i) (Finset.mem_insert_self _ _)
      rw [hci]
      exact R.perm.injective.ne hij
    · have hxnd' : x ∉ delElems (nextRevealed R i k hik y) := by
        rw [delElems_nextRevealed, Finset.mem_insert]; push Not; exact ⟨hxeq, hxnd⟩
      by_cases h1 : j.1 < i.1
      · have h := hlt j x (by dsimp only [nextRevealed]; simpa only [h1, ↓reduceIte] using hxi)
          hxnd'
        dsimp only [nextRevealed, Equiv.coe_fn_mk] at h
        simpa only [h1, ↓reduceIte] using h
      · by_cases h2 : j = i
        · subst h2
          have hxk : x < y := lt_of_lt_of_le hxi (hR.strictMono_tops.monotone hik) |>.trans hlo
          have h := hlt k x (by
            dsimp only [nextRevealed]
            have ha : ¬ k.1 < j.1 := by omega
            have hb : ¬ k.1 < k.1 := lt_irrefl _
            simpa only [ha, hb, ↓reduceIte, ↓reduceDIte] using hxk) hxnd'
          dsimp only [nextRevealed, Equiv.coe_fn_mk] at h
          have ha : ¬ k.1 < j.1 := by omega
          have hb : ¬ k.1 < k.1 := lt_irrefl _
          simpa only [ha, hb, ↓reduceIte, ↓reduceDIte] using h
        · by_cases h3 : j.1 ≤ k.1
          · let j' : Fin n := ⟨j.1 - 1, by omega⟩
            have ha : ¬ j.1 - 1 < i.1 := by
              have : j.1 ≠ i.1 := fun h => h2 (Fin.ext h); omega
            have hb : j.1 - 1 < k.1 := by omega
            have hjeq : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
            have h := hlt j' x (by
              dsimp only [nextRevealed, j']
              simp only [ha, hb, ↓reduceIte, ↓reduceDIte, hjeq]
              exact hxi) hxnd'
            dsimp only [nextRevealed, Equiv.coe_fn_mk, j'] at h
            simp only [ha, hb, ↓reduceIte, ↓reduceDIte, hjeq] at h
            exact h
          · have ha : ¬ j.1 < k.1 := by omega
            have hb : j.1 ≠ k.1 := by omega
            have h := hlt j x (by
              dsimp only [nextRevealed]
              simpa only [h1, ha, hb, ↓reduceIte, ↓reduceDIte] using hxi) hxnd'
            dsimp only [nextRevealed, Equiv.coe_fn_mk] at h
            simpa only [h1, ha, hb, ↓reduceIte, ↓reduceDIte] using h

/-- Helper: splitting `Ioo a c` filtered by `∉ insert b D` at midpoint `b ∈ (a, c)`. -/
private theorem card_filter_Ioo_split_excl {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (D : Finset ℕ) :
    ((Finset.Ioo a c).filter (· ∉ insert b D)).card =
      ((Finset.Ioo a b).filter (· ∉ D)).card + ((Finset.Ioo b c).filter (· ∉ D)).card := by
  have hunion :
      (Finset.Ioo a c).filter (· ∉ insert b D) =
        ((Finset.Ioo a b).filter (· ∉ D)) ∪ ((Finset.Ioo b c).filter (· ∉ D)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, not_or, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne, hnd⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨h1, hlt⟩, hnd⟩
      · exact Or.inr ⟨⟨hgt, h2⟩, hnd⟩
    · rintro (⟨⟨h1, h2⟩, hnd⟩ | ⟨⟨h1, h2⟩, hnd⟩)
      · exact ⟨⟨h1, h2.trans hbc⟩, h2.ne, hnd⟩
      · exact ⟨⟨hab.trans h1, h2⟩, h1.ne', hnd⟩
  have hdisj : Disjoint ((Finset.Ioo a b).filter (· ∉ D)) ((Finset.Ioo b c).filter (· ∉ D)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hx1 hx2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Helper: splitting `Ioo a c` filtered by `∉ D` at midpoint `b ∈ (a, c)` with `b ∉ D`. -/
private theorem card_filter_Ioo_split_incl {a b c : ℕ} (hab : a < b) (hbc : b < c)
    {D : Finset ℕ} (hb : b ∉ D) :
    ((Finset.Ioo a c).filter (· ∉ D)).card =
      ((Finset.Ioo a b).filter (· ∉ D)).card + 1 + ((Finset.Ioo b c).filter (· ∉ D)).card := by
  have hunion :
      (Finset.Ioo a c).filter (· ∉ D) =
        insert b (((Finset.Ioo a b).filter (· ∉ D)) ∪ ((Finset.Ioo b c).filter (· ∉ D))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases lt_trichotomy x b with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨⟨h1, hlt⟩, h3⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨⟨hgt, h2⟩, h3⟩)
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨hab, hbc⟩, hb⟩
      · exact ⟨⟨h1, h2.trans hbc⟩, h3⟩
      · exact ⟨⟨hab.trans h1, h2⟩, h3⟩
  have hnotmem : b ∉ ((Finset.Ioo a b).filter (· ∉ D)) ∪ ((Finset.Ioo b c).filter (· ∉ D)) := by
    simp
  have hdisj : Disjoint ((Finset.Ioo a b).filter (· ∉ D)) ((Finset.Ioo b c).filter (· ∉ D)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hx1 hx2
    omega
  rw [hunion, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj]
  omega

/-- The gap vector of `nextRevealed R i k hik y` equals `jumpState (gapOf R) i k m`. -/
theorem gapOf_nextRevealed {n : ℕ} [NeZero n] {R : RevealedState n}
    (hR : IsValidRevealed R) (i k : Fin n) (hik : i.1 ≤ k.1) (y : ℕ)
    (hlo : R.tops k < y) (hhi : ∀ h : k.1 + 1 < n, y < R.tops ⟨k.1 + 1, h⟩)
    (hynd : y ∉ delElems R) :
    gapOf (nextRevealed R i k hik y) =
      jumpState (gapOf R) i k (((Finset.Ioo (R.tops k) y).filter (· ∉ delElems R)).card) := by
  funext j
  rw [jumpState_apply]
  unfold gapOf
  rw [delElems_nextRevealed]
  have hnot_in : ∀ a b : ℕ, (R.tops i ≤ a ∨ b ≤ R.tops i) →
      (Finset.Ioo a b).filter (· ∉ insert (R.tops i) (delElems R)) =
        (Finset.Ioo a b).filter (· ∉ delElems R) := by
    intro a b hab
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by omega, h3⟩
  dsimp only [nextRevealed]
  by_cases hj1 : j.1 + 1 < i.1
  · have hja : j.1 < i.1 := by omega
    simp only [hj1, hja, ↓reduceIte]
    rw [hnot_in _ _ (Or.inr (le_of_lt (hR.strictMono_tops (Fin.mk_lt_mk.mpr hj1))))]
  · by_cases hj2 : j.1 + 1 = i.1
    · have hja : j.1 < i.1 := by omega
      by_cases hik_eq : i = k
      · subst hik_eq
        simp only [hj1, hja, ↓reduceIte, ↓reduceDIte]
        simp only [hj2, ↓reduceIte]
        have h1 : R.tops ⟨j.1, by omega⟩ < R.tops i :=
          hR.strictMono_tops (Fin.mk_lt_mk.mpr (by omega))
        have hieq : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
        rw [hieq]
        exact card_filter_Ioo_split_excl h1 hlo (delElems R)
      · have hik_lt : i.1 < k.1 := lt_of_le_of_ne hik (fun h => hik_eq (Fin.ext h))
        have hi_lt : i.1 < n - 1 := by omega
        have hjb2 : j.1 + 1 < k.1 := by omega
        simp only [hj1, hja, hjb2, hik_eq, hi_lt, ↓reduceIte, ↓reduceDIte]
        simp only [hj2, ↓reduceIte]
        have h1 : R.tops ⟨j.1, by omega⟩ < R.tops i :=
          hR.strictMono_tops (Fin.mk_lt_mk.mpr (by omega))
        have h2 : R.tops i < R.tops ⟨i.1 + 1, by omega⟩ :=
          hR.strictMono_tops (Fin.mk_lt_mk.mpr (by omega))
        have hieq : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
        rw [hieq]
        exact card_filter_Ioo_split_excl h1 h2 (delElems R)
    · have hja : ¬ j.1 < i.1 := by omega
      by_cases hj3 : j.1 + 1 < k.1
      · have hja2 : j.1 < k.1 := by omega
        simp only [hj1, hj2, hja, hja2, hj3, ↓reduceIte, ↓reduceDIte]
        have hle : R.tops i ≤ R.tops ⟨j.1 + 1, by omega⟩ :=
          hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
        rw [hnot_in _ _ (Or.inl hle)]
      · by_cases hj4 : j.1 + 1 = k.1
        · have hja2 : j.1 < k.1 := by omega
          simp only [hj1, hj2, hja, hja2, hj3, ↓reduceIte, ↓reduceDIte]
          simp only [hj4, ↓reduceIte]
          have hkeq : (⟨k.1, by omega⟩ : Fin n) = k := Fin.ext rfl
          rw [hkeq]
          exact congrArg Finset.card (hnot_in _ _ (Or.inl (hR.strictMono_tops.monotone hik)))
        · by_cases hj5 : j.1 = k.1
          · have hja2 : ¬ j.1 < k.1 := by omega
            have hjb3 : j.1 + 1 ≠ k.1 := by omega
            simp only [hj1, hj2, hja, hja2, hj3, hjb3, ↓reduceIte, ↓reduceDIte]
            simp only [hj5, ↓reduceIte]
            have hkeq : (⟨j.1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; exact hj5)
            have hle : R.tops i ≤ y := le_of_lt ((hR.strictMono_tops.monotone hik).trans_lt hlo)
            rw [hnot_in _ _ (Or.inl hle)]
            have hlt2 : y < R.tops ⟨j.1 + 1, by omega⟩ := by
              have hlt_n : k.1 + 1 < n := by omega
              convert hhi hlt_n using 2; exact Fin.ext (by dsimp only; omega)
            have hsplit := card_filter_Ioo_split_incl hlo hlt2 hynd
            have hkj : (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨j.1 + 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hk0 : (⟨k.1, by omega⟩ : Fin n) = k := Fin.ext rfl
            rw [hkj, hk0, hsplit]
            omega
          · have hja2 : ¬ j.1 < k.1 := by omega
            simp only [hj1, hj2, hja, hja2, hj3, hj4, hj5, ↓reduceIte, ↓reduceDIte]
            have hle : R.tops i ≤ R.tops ⟨j.1, by omega⟩ :=
              hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
            rw [hnot_in _ _ (Or.inl hle)]

/-- Exact cylinder-measure transition formula:
`initAssignMeasure n (cylinderSet (nextRevealed R i k hik y)) =
  initAssignMeasure n (cylinderSet R) * jumpWeight (gapOf R) i k m`. -/
theorem initAssignMeasure_nextRevealed {n : ℕ} [NeZero n] {R : RevealedState n}
    (hR : IsValidRevealed R) (i k : Fin n) (hik : i.1 ≤ k.1) (y : ℕ)
    (hlo : R.tops k < y) (hhi : ∀ h : k.1 + 1 < n, y < R.tops ⟨k.1 + 1, h⟩)
    (hynd : y ∉ delElems R) :
    initAssignMeasure n (cylinderSet (nextRevealed R i k hik y)) =
      initAssignMeasure n (cylinderSet R) *
        jumpWeight (gapOf R) i k
          (((Finset.Ioo (R.tops k) y).filter (· ∉ delElems R)).card) := by
  classical
  have hn : 0 < n := NeZero.pos n
  let R' := nextRevealed R i k hik y
  have hR' : IsValidRevealed R' := nextRevealed_valid hR i k hik y hlo hhi hynd
  let N : ℕ := max (R.tops ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) y + 1
  have hN_R : R.tops ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < N := by omega
  have hN_R' : R'.tops ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < N := by
    dsimp only [R', nextRevealed]
    split_ifs <;> omega
  rw [initAssignMeasure_cylinderSet hR' hN_R', initAssignMeasure_cylinderSet hR hN_R]
  let J : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun j : Fin (n - 1) => i.1 ≤ j.1 ∧ j.1 < k.1)
  let A : Fin (n - 1) → Finset ℕ := fun j =>
    (Finset.Ioo (R.tops ⟨j.1, by omega⟩) (R.tops ⟨j.1 + 1, by omega⟩)).filter (· ∉ delElems R)
  let B : Finset ℕ := (Finset.Ioo (R.tops k) y).filter (· ∉ delElems R)
  let r : ℕ → ℝ≥0∞ := fun x =>
    if hA : ∃ j ∈ J, x ∈ A j then
      (((Classical.choose hA).1 : ℕ) : ℝ≥0∞) / (((Classical.choose hA).1 + 1 : ℕ) : ℝ≥0∞)
    else if x ∈ B then
      ((k.1 : ℕ) : ℝ≥0∞) / ((k.1 + 1 : ℕ) : ℝ≥0∞)
    else if x = y then
      (((k.1 + 1 : ℕ) : ℝ≥0∞))⁻¹
    else 1
  have hA_disj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (A j₁) (A j₂) := by
    intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [A, Finset.mem_filter, Finset.mem_Ioo] at hx1 hx2
    by_cases hlt : j₁.1 < j₂.1
    · have := hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega :
        (⟨j₁.1 + 1, by omega⟩ : Fin n).1 ≤ (⟨j₂.1, by omega⟩ : Fin n).1))
      omega
    · have hgt : j₂.1 < j₁.1 := lt_of_le_of_ne (by omega) (fun h => hne (Fin.ext h.symm))
      have := hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega :
        (⟨j₂.1 + 1, by omega⟩ : Fin n).1 ≤ (⟨j₁.1, by omega⟩ : Fin n).1))
      omega
  have hA_sub : ∀ j ∈ J, A j ⊆ Finset.range N := by
    intro j hj x hx
    simp only [A, Finset.mem_filter, Finset.mem_Ioo] at hx
    simp only [Finset.mem_range]
    have hle : R.tops ⟨j.1 + 1, by omega⟩ ≤ R.tops ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    omega
  have hB_sub : B ⊆ Finset.range N := by
    intro x hx
    simp only [B, Finset.mem_filter, Finset.mem_Ioo] at hx
    simp only [Finset.mem_range]
    omega
  have hy_mem : y ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hAB_disj : ∀ j ∈ J, Disjoint (A j) B := by
    intro j hj
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [A, B, Finset.mem_filter, Finset.mem_Ioo] at hxA hxB
    have hle : R.tops ⟨j.1 + 1, by omega⟩ ≤ R.tops k :=
      hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    omega
  have hAy_not : ∀ j ∈ J, y ∉ A j := by
    intro j hj hyA
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [A, Finset.mem_filter, Finset.mem_Ioo] at hyA
    have hle : R.tops ⟨j.1 + 1, by omega⟩ ≤ R.tops k :=
      hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    omega
  have hBy_not : y ∉ B := by simp [B]
  -- Helper: evaluate `r` on each region
  have hr_A : ∀ j ∈ J, ∀ x ∈ A j,
      r x = ((j.1 : ℕ) : ℝ≥0∞) / ((j.1 + 1 : ℕ) : ℝ≥0∞) := by
    intro j hj x hx
    have hex : ∃ j' ∈ J, x ∈ A j' := ⟨j, hj, hx⟩
    dsimp only [r]
    simp only [hex, ↓reduceDIte]
    obtain ⟨hj', hx'⟩ := Classical.choose_spec hex
    have heq : Classical.choose hex = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hA_disj _ hj' j hj hne) hx' hx
    rw [heq]
  have hr_B : ∀ x ∈ B, r x = ((k.1 : ℕ) : ℝ≥0∞) / ((k.1 + 1 : ℕ) : ℝ≥0∞) := by
    intro x hx
    have hnotA : ¬ ∃ j ∈ J, x ∈ A j := by
      rintro ⟨j, hj, hxA⟩; exact Finset.disjoint_left.mp (hAB_disj j hj) hxA hx
    dsimp only [r]
    simp only [hnotA, hx, ↓reduceDIte, ↓reduceIte]
  have hr_y : r y = (((k.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    have hnotA : ¬ ∃ j ∈ J, y ∈ A j := by rintro ⟨j, hj, hyA⟩; exact hAy_not j hj hyA
    dsimp only [r]
    simp only [hnotA, hBy_not, ↓reduceDIte, ↓reduceIte]
  -- Pointwise identity: `w' x = w x * r x` for every `x ∈ Finset.range N`
  have hpt : ∀ x ∈ Finset.range N,
      ((allowedAt R' x).card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ =
        (((allowedAt R x).card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) * r x := by
    intro x _
    by_cases hA : ∃ j ∈ J, x ∈ A j
    · obtain ⟨j, hj, hxA⟩ := hA
      rw [hr_A j hj x hxA]
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [A, Finset.mem_filter, Finset.mem_Ioo] at hxA
      have hcardR : (allowedAt R x).card = j.1 + 1 :=
        card_allowedAt_interval hR x hxA.2 ⟨j.1, by omega⟩ hxA.1.1 (fun _ => hxA.1.2)
      have hxnd' : x ∉ delElems R' := by
        rw [delElems_nextRevealed, Finset.mem_insert]
        rintro (rfl | hdel)
        · have := hR.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr hj.1 :
            i ≤ (⟨j.1, by omega⟩ : Fin n))
          omega
        · exact hxA.2 hdel
      have hcardR' : (allowedAt R' x).card = j.1 := by
        by_cases hj0 : j.1 = 0
        · rw [hj0]
          have htop0 : R'.tops ⟨0, hn⟩ = R.tops ⟨1, by omega⟩ := by
            dsimp only [R', nextRevealed]
            have h1 : ¬ (0 : ℕ) < i.1 := by omega
            have h2 : (0 : ℕ) < k.1 := by omega
            simp [h1, h2]
          refine card_allowedAt_lt_first hR' hxnd' ?_
          rw [htop0]; convert hxA.1.2 using 2; exact Fin.ext (by dsimp only; omega)
        · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
          have hlo' : R'.tops ⟨j.1 - 1, by omega⟩ < x := by
            dsimp only [R', nextRevealed]
            by_cases hji : j.1 - 1 < i.1
            · simp only [hji, ↓reduceIte]
              have hlt : R.tops ⟨j.1 - 1, by omega⟩ < R.tops ⟨j.1, by omega⟩ :=
                hR.strictMono_tops (Fin.mk_lt_mk.mpr (by omega))
              exact hlt.trans hxA.1.1
            · have hjk' : j.1 - 1 < k.1 := by omega
              simp only [hji, hjk', ↓reduceIte, ↓reduceDIte]
              convert hxA.1.1 using 2; exact Fin.ext (by dsimp only; omega)
          have hhi' : ∀ h : (j.1 - 1) + 1 < n, x < R'.tops ⟨(j.1 - 1) + 1, h⟩ := by
            intro h
            dsimp only [R', nextRevealed]
            have h1 : ¬ (j.1 - 1) + 1 < i.1 := by omega
            have h2 : (j.1 - 1) + 1 < k.1 := by omega
            simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
            convert hxA.1.2 using 2; exact Fin.ext (by dsimp only; omega)
          have := card_allowedAt_interval hR' x hxnd' ⟨j.1 - 1, by omega⟩ hlo' hhi'
          dsimp only at this
          omega
      rw [hcardR, hcardR', mul_right_comm,
        ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
          (ENNReal.natCast_ne_top _)]
    · by_cases hxB : x ∈ B
      · rw [hr_B x hxB]
        simp only [B, Finset.mem_filter, Finset.mem_Ioo] at hxB
        have hcardR : (allowedAt R x).card = k.1 + 1 :=
          card_allowedAt_interval hR x hxB.2 k hxB.1.1 (fun h => hxB.1.2.trans (hhi h))
        have hxnd' : x ∉ delElems R' := by
          rw [delElems_nextRevealed, Finset.mem_insert]
          rintro (rfl | hdel)
          · have := hR.strictMono_tops.monotone hik; omega
          · exact hxB.2 hdel
        have hcardR' : (allowedAt R' x).card = k.1 := by
          by_cases hk0 : k.1 = 0
          · rw [hk0]
            have htop0 : R'.tops ⟨0, hn⟩ = y := by
              dsimp only [R', nextRevealed]
              have h1 : ¬ (0 : ℕ) < i.1 := by omega
              have h2 : ¬ (0 : ℕ) < k.1 := by omega
              have h3 : (0 : ℕ) = k.1 := hk0.symm
              simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
              simp only [h3, ↓reduceIte]
            exact card_allowedAt_lt_first hR' hxnd' (htop0 ▸ hxB.1.2)
          · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
            have hlo' : R'.tops ⟨k.1 - 1, by omega⟩ < x := by
              dsimp only [R', nextRevealed]
              by_cases hki : k.1 - 1 < i.1
              · simp only [hki, ↓reduceIte]
                have hlt : R.tops ⟨k.1 - 1, by omega⟩ < R.tops k :=
                  hR.strictMono_tops (Fin.mk_lt_mk.mpr (by omega))
                exact hlt.trans hxB.1.1
              · have hkk : k.1 - 1 < k.1 := by omega
                simp only [hki, hkk, ↓reduceIte, ↓reduceDIte]
                convert hxB.1.1 using 2; exact Fin.ext (by dsimp only; omega)
            have hhi' : ∀ h : (k.1 - 1) + 1 < n, x < R'.tops ⟨(k.1 - 1) + 1, h⟩ := by
              intro h
              dsimp only [R', nextRevealed]
              have h1 : ¬ (k.1 - 1) + 1 < i.1 := by omega
              have h2 : ¬ (k.1 - 1) + 1 < k.1 := by omega
              have h3 : (k.1 - 1) + 1 = k.1 := by omega
              simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
              simp only [h3, ↓reduceIte]
              exact hxB.1.2
            have := card_allowedAt_interval hR' x hxnd' ⟨k.1 - 1, by omega⟩ hlo' hhi'
            dsimp only at this
            omega
        rw [hcardR, hcardR', mul_right_comm,
          ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
            (ENNReal.natCast_ne_top _)]
      · by_cases hxy : x = y
        · subst hxy
          rw [hr_y]
          have hcardR : (allowedAt R x).card = k.1 + 1 :=
            card_allowedAt_interval hR x hynd k hlo hhi
          have htop_k : R'.tops k = x := by
            dsimp only [R', nextRevealed]
            have h1 : ¬ k.1 < i.1 := by omega
            simp only [h1, lt_irrefl, ↓reduceIte, ↓reduceDIte]
          have hcardR' : (allowedAt R' x).card = 1 := by
            rw [← htop_k]; exact card_allowedAt_top hR' k
          rw [hcardR, hcardR', Nat.cast_one, mul_right_comm,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
              (ENNReal.natCast_ne_top _)]
        · have hr1 : r x = 1 := by
            dsimp only [r]; simp only [hA, hxB, hxy, ↓reduceDIte, ↓reduceIte]
          rw [hr1, mul_one]
          congr 2
          by_cases hxdel : x ∈ delElems R
          · have hxdel' : x ∈ delElems R' := by
              rw [delElems_nextRevealed]; exact Finset.mem_insert_of_mem hxdel
            rw [card_allowedAt_del hxdel, card_allowedAt_del hxdel']
          · by_cases hxtop : ∃ j : Fin n, R.tops j = x
            · obtain ⟨j, rfl⟩ := hxtop
              rw [card_allowedAt_top hR j]
              by_cases hji : j = i
              · subst hji
                have hmem' : R.tops j ∈ delElems R' := by
                  rw [delElems_nextRevealed]; exact Finset.mem_insert_self _ _
                exact card_allowedAt_del hmem'
              · have hex' : ∃ j' : Fin n, R'.tops j' = R.tops j := by
                  by_cases h1 : j.1 < i.1
                  · refine ⟨j, ?_⟩; dsimp only [R', nextRevealed]; simp [h1]
                  · by_cases h2 : j.1 ≤ k.1
                    · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
                      dsimp only [R', nextRevealed]
                      have ha : ¬ j.1 - 1 < i.1 := by
                        have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); omega
                      have hb : j.1 - 1 < k.1 := by omega
                      simp only [ha, hb, ↓reduceIte, ↓reduceDIte]
                      congr 1; exact Fin.ext (by dsimp only; omega)
                    · refine ⟨j, ?_⟩
                      dsimp only [R', nextRevealed]
                      have ha : ¬ j.1 < k.1 := by omega
                      have hb : j.1 ≠ k.1 := by omega
                      simp [h1, ha, hb]
                obtain ⟨j', hj'⟩ := hex'
                rw [← hj']; exact card_allowedAt_top hR' j'
            · push Not at hxtop
              have hxnd' : x ∉ delElems R' := by
                rw [delElems_nextRevealed, Finset.mem_insert]
                rintro (rfl | hdel)
                · exact hxtop i rfl
                · exact hxdel hdel
              by_cases hlt0 : x < R.tops ⟨0, hn⟩
              · have htop0_ge : R.tops ⟨0, hn⟩ ≤ R'.tops ⟨0, hn⟩ := by
                  dsimp only [R', nextRevealed]
                  split_ifs with h1 h2 h3
                  · exact le_rfl
                  · exact le_of_lt (hR.strictMono_tops (Fin.mk_lt_mk.mpr (by omega)))
                  · have hkeq : k = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
                    rw [← hkeq]; exact le_of_lt hlo
                  · exact le_rfl
                rw [card_allowedAt_lt_first hR hxdel hlt0,
                  card_allowedAt_lt_first hR' hxnd' (lt_of_lt_of_le hlt0 htop0_ge)]
              · -- `x > R.tops 0`, find the largest `t : Fin n` with `R.tops t < x`
                have hnonempty : (Finset.univ.filter fun t : Fin n => R.tops t < x).Nonempty := by
                  refine ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                  have hne := hxtop ⟨0, hn⟩
                  omega
                let t := (Finset.univ.filter fun t : Fin n => R.tops t < x).max' hnonempty
                have ht_lo : R.tops t < x :=
                  (Finset.mem_filter.mp (Finset.max'_mem _ hnonempty)).2
                have ht_hi : ∀ h : t.1 + 1 < n, x < R.tops ⟨t.1 + 1, h⟩ := by
                  intro h
                  have hnotmem : (⟨t.1 + 1, h⟩ : Fin n) ∉
                      Finset.univ.filter (fun u : Fin n => R.tops u < x) := by
                    intro hmem
                    have hle := Finset.le_max' _ _ hmem
                    have : t.1 + 1 ≤ t.1 := hle
                    omega
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
                  have hne := hxtop ⟨t.1 + 1, h⟩
                  omega
                rw [card_allowedAt_interval hR x hxdel t ht_lo ht_hi]
                by_cases hti : t.1 < i.1
                · refine card_allowedAt_interval hR' x hxnd' t ?_ ?_
                  · dsimp only [R', nextRevealed]; simpa only [hti, ↓reduceIte] using ht_lo
                  · intro h
                    dsimp only [R', nextRevealed]
                    split_ifs with h1 h2 h3
                    · exact ht_hi h
                    · exact (ht_hi h).trans (hR.strictMono_tops (Fin.mk_lt_mk.mpr (by omega)))
                    · have hkeq : k = ⟨t.1 + 1, h⟩ := Fin.ext (by dsimp only; omega)
                      exact (ht_hi h).trans (hkeq ▸ hlo)
                    · exact ht_hi h
                · by_cases htk : t.1 < k.1
                  · exfalso
                    refine hA ⟨⟨t.1, by omega⟩, ?_, ?_⟩
                    · simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨by omega, htk⟩
                    · simp only [A, Finset.mem_filter, Finset.mem_Ioo]
                      exact ⟨⟨ht_lo, ht_hi (by omega)⟩, hxdel⟩
                  · by_cases htk_eq : t = k
                    · subst htk_eq
                      have hy_lt_x : y < x := by
                        by_contra hle
                        have hlt : x < y := lt_of_le_of_ne (by omega) hxy
                        exact hxB (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨ht_lo, hlt⟩, hxdel⟩)
                      refine card_allowedAt_interval hR' x hxnd' t ?_ ?_
                      · dsimp only [R', nextRevealed]
                        have h1 : ¬ t.1 < i.1 := by omega
                        have h2 : ¬ t.1 < t.1 := lt_irrefl _
                        simpa [h1, h2] using hy_lt_x
                      · intro h
                        dsimp only [R', nextRevealed]
                        have h1 : ¬ t.1 + 1 < i.1 := by omega
                        have h2 : ¬ t.1 + 1 < t.1 := by omega
                        have h3 : t.1 + 1 ≠ t.1 := by omega
                        simpa [h1, h2, h3] using ht_hi h
                    · have htk_gt : k.1 < t.1 :=
                        lt_of_le_of_ne (by omega) (fun h => htk_eq (Fin.ext h.symm))
                      refine card_allowedAt_interval hR' x hxnd' t ?_ ?_
                      · dsimp only [R', nextRevealed]
                        have h1 : ¬ t.1 < i.1 := by omega
                        have h2 : ¬ t.1 < k.1 := by omega
                        have h3 : t.1 ≠ k.1 := by omega
                        simpa [h1, h2, h3] using ht_lo
                      · intro h
                        dsimp only [R', nextRevealed]
                        have h1 : ¬ t.1 + 1 < i.1 := by omega
                        have h2 : ¬ t.1 + 1 < k.1 := by omega
                        have h3 : t.1 + 1 ≠ k.1 := by omega
                        simpa [h1, h2, h3] using ht_hi h
  rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib]
  congr 1
  -- Evaluate `∏ x ∈ Finset.range N, r x = jumpWeight (gapOf R) i k B.card`
  let S : Finset ℕ := (J.biUnion A) ∪ B ∪ {y}
  have hS_sub : S ⊆ Finset.range N := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton] at hx
    rcases hx with (⟨j, hj, hxA⟩ | hxB) | rfl
    · exact hA_sub j hj hxA
    · exact hB_sub hxB
    · exact hy_mem
  have hr_outside : ∀ x ∈ Finset.range N, x ∉ S → r x = 1 := by
    intro x _ hxS
    simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton, not_or] at hxS
    dsimp only [r]
    simp only [hxS.1.1, hxS.1.2, hxS.2, ↓reduceDIte, ↓reduceIte]
  rw [← Finset.prod_subset hS_sub hr_outside]
  have hdisj_y : Disjoint ((J.biUnion A) ∪ B) {y} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_biUnion, not_or]
    exact ⟨fun ⟨j, hj, hyA⟩ => hAy_not j hj hyA, hBy_not⟩
  have hdisj_AB : Disjoint (J.biUnion A) B := by
    rw [Finset.disjoint_biUnion_left]; exact hAB_disj
  dsimp only [S]
  rw [Finset.prod_union hdisj_y, Finset.prod_union hdisj_AB, Finset.prod_singleton, hr_y,
    Finset.prod_biUnion (fun j₁ hj₁ j₂ hj₂ hne => hA_disj j₁ hj₁ j₂ hj₂ hne)]
  have hprodA :
      ∏ j ∈ J, ∏ x ∈ A j, r x =
        ∏ j ∈ J, (((j.1 : ℕ) : ℝ≥0∞) / ((j.1 + 1 : ℕ) : ℝ≥0∞)) ^ (gapOf R j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.prod_congr rfl (hr_A j hj), Finset.prod_const]
    rfl
  have hprodB :
      ∏ x ∈ B, r x = (((k.1 : ℕ) : ℝ≥0∞) / ((k.1 + 1 : ℕ) : ℝ≥0∞)) ^ B.card := by
    rw [Finset.prod_congr rfl hr_B, Finset.prod_const]
  rw [hprodA, hprodB, mul_assoc, jumpWeight_eq]

/-- Equation `delElems R = R.deleted.image Prod.fst`. -/
theorem delElems_eq {n : ℕ} (R : RevealedState n) : delElems R = R.deleted.image Prod.fst := by rfl

/-- Coordinate equation for `gapOf`. -/
theorem gapOf_apply {n : ℕ} (R : RevealedState n) (i : Fin (n - 1)) :
    gapOf R i =
      ((Finset.Ioo (R.tops ⟨i.1, by omega⟩) (R.tops ⟨i.1 + 1, by omega⟩)).filter
        (· ∉ delElems R)).card := by rfl

/-- Membership characterization for `cylinderSet R`. -/
theorem mem_cylinderSet_iff {n : ℕ} (R : RevealedState n) (c : ℕ → Fin n) :
    c ∈ cylinderSet R ↔
      (∀ p ∈ R.deleted, c p.1 = p.2) ∧
      (∀ i : Fin n, c (R.tops i) = R.perm i) ∧
      (∀ i : Fin n, ∀ x < R.tops i, x ∉ delElems R → c x ≠ R.perm i) := by rfl

/-- Deleted set of `nextRevealed`. -/
theorem nextRevealed_deleted {n : ℕ} (R : RevealedState n) (i k : Fin n) (hik : i.1 ≤ k.1)
    (y : ℕ) :
    (nextRevealed R i k hik y).deleted = insert (R.tops i, R.perm i) R.deleted := by rfl

/-- Tops vector of `nextRevealed`. -/
theorem nextRevealed_tops {n : ℕ} (R : RevealedState n) (i k : Fin n) (hik : i.1 ≤ k.1)
    (y : ℕ) (j : Fin n) :
    (nextRevealed R i k hik y).tops j =
      if j.1 < i.1 then R.tops j
      else if hjk : j.1 < k.1 then R.tops ⟨j.1 + 1, by omega⟩
      else if j.1 = k.1 then y
      else R.tops j := by rfl

/-- Permutation of `nextRevealed`. -/
theorem nextRevealed_perm {n : ℕ} (R : RevealedState n) (i k : Fin n) (hik : i.1 ≤ k.1)
    (y : ℕ) (j : Fin n) :
    (nextRevealed R i k hik y).perm j =
      if j.1 < i.1 then R.perm j
      else if hjk : j.1 < k.1 then R.perm ⟨j.1 + 1, by omega⟩
      else if j.1 = k.1 then R.perm i
      else R.perm j := by rfl

end Papers.arxiv_2410_08714
