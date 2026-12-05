module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Evetts, Maarten Lathouwers, "Twisted
   conjugacy growth series of virtually abelian groups", arXiv:2410.18753,
   https://arxiv.org/abs/2410.18753, DOI: https://doi.org/10.1112/blms.70165. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18753.CosetReps
public import PaperLib.Computability.Automata.ParikhExt
public import PaperLib.Combinatorics.LatticePolytope.PolyhedralGrowth
public import PaperLib.RingTheory.PowerSeries.NRational
public import Mathlib.Computability.DFA

import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Relative Growth of Rational Subsets and Twisted Conjugacy Classes

This module formalizes Definition 4.9, Proposition 4.10, and Theorem B of Evetts and Lathouwers,
*Twisted conjugacy growth series of virtually abelian groups* (`arXiv:2410.18753`), entirely
under standard Lean axioms:

- **Definition 4.9 (`IsRationalSubset`, `RationalSubsetDesc`)**: Rational subsets of a monoid and
  computable finite-automaton descriptions relative to a `VirtuallyAbelianPresentation`, together
  with equivalence proofs (`exists_rationalSubsetDesc_of_isRationalSubset`,
  `RationalSubsetDesc.isRationalSubset_toSet`).
- **Product automaton and Parikh image (`RationalSubsetDesc.cosetCoordsDesc`)**: For each coset
  index `j : Fin P.index`, a computable polyhedral description of the coordinate set of a rational
  subset in the `j`-th coset (`RationalSubsetDesc.toSet_cosetCoordsDesc`).
- **Proposition 4.10 (`RationalSubsetDesc.growthNRational`,
  `relativeGrowthSeries_isNRational_of_isRationalSubset`)**: Explicit computable `ℕ`-rational
  expression and abstract `ℕ`-rationality for the weighted relative growth series of any rational
  subset of a finitely generated virtually abelian group.
- **Theorem B (`VirtuallyAbelianPresentation.twistedConjClassRationalDesc`,
  `VirtuallyAbelianPresentation.twistedConjClassGrowthNRational`,
  `relativeGrowthSeries_twistedConjClass_isNRational`)**: Explicit rational description, computable
  `ℕ`-rational expression, and `ℕ`-rationality for the relative growth series of every twisted
  conjugacy class.
-/

public section

namespace Papers.arxiv_2410_18753

/-! ### Definition 4.9: Rational Subsets and Computable Descriptions -/

section RationalSubsets

/-- A subset `U ⊆ G` of a monoid `G` is *rational* if it is the evaluation image of a regular
language over a finite subset `A ⊆ G`. -/
def IsRationalSubset {G : Type*} [Monoid G] (U : Set G) : Prop :=
  ∃ (A : Finset G) (L : Language A), L.IsRegular ∧ wordEval '' L = U

/-- Unfolding characterization of `IsRationalSubset`. -/
@[simp]
theorem isRationalSubset_iff {G : Type*} [Monoid G] (U : Set G) :
    IsRationalSubset U ↔ ∃ (A : Finset G) (L : Language A), L.IsRegular ∧ wordEval '' L = U :=
  Iff.rfl

/-- Computable finite-automaton description of a rational subset relative to a presentation `P`. -/
structure RationalSubsetDesc (P : VirtuallyAbelianPresentation) : Type where
  /-- Size of the finite alphabet of normal-form letters. -/
  numLetters : ℕ
  /-- Number of states of the deterministic finite automaton. -/
  numStates : ℕ
  /-- Normal-form words assigned to alphabet letters. -/
  letters : Fin numLetters → NormalFormWord P.rank P.index
  /-- Initial state of the automaton. -/
  start : Fin numStates
  /-- Deterministic transition function. -/
  step : Fin numStates → Fin numLetters → Fin numStates
  /-- Accepting-state indicator. -/
  accept : Fin numStates → Bool

namespace RationalSubsetDesc

variable {P : VirtuallyAbelianPresentation}

/-- The underlying deterministic finite automaton of a `RationalSubsetDesc`. -/
def toDFA (D : RationalSubsetDesc P) : DFA (Fin D.numLetters) (Fin D.numStates) where
  step := D.step
  start := D.start
  accept := {q | D.accept q = true}

/-- Step function of `D.toDFA`. -/
@[simp]
theorem toDFA_step (D : RationalSubsetDesc P) (q : Fin D.numStates) (a : Fin D.numLetters) :
    D.toDFA.step q a = D.step q a := by rfl

/-- Start state of `D.toDFA`. -/
@[simp]
theorem toDFA_start (D : RationalSubsetDesc P) : D.toDFA.start = D.start := by rfl

/-- Accepting-state membership in `D.toDFA`. -/
@[simp]
theorem mem_toDFA_accept (D : RationalSubsetDesc P) (q : Fin D.numStates) :
    q ∈ D.toDFA.accept ↔ D.accept q = true := Iff.rfl

/-- Computable decidability of acceptance in `D.toDFA`. -/
@[instance_reducible]
def decidablePredToDFAAccept (D : RationalSubsetDesc P) :
    DecidablePred (· ∈ D.toDFA.accept) :=
  fun q ↦ inferInstanceAs (Decidable (D.accept q = true))

/-- The subset of `G` described by `D` under a realization `R`. -/
def toSet (D : RationalSubsetDesc P) {G : Type*} [Group G] {φ : G →* G}
    {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω) : Set G :=
  (fun w : List (Fin D.numLetters) ↦ R.decomp.evalNF (P.evalNFList (w.map D.letters))) ''
    D.toDFA.accepts

/-- Unfolding identity for `RationalSubsetDesc.toSet`. -/
theorem toSet_def (D : RationalSubsetDesc P) {G : Type*} [Group G] {φ : G →* G}
    {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω) :
    D.toSet R =
      (fun w : List (Fin D.numLetters) ↦ R.decomp.evalNF (P.evalNFList (w.map D.letters))) ''
        D.toDFA.accepts := by rfl

/-- Membership characterization for `RationalSubsetDesc.toSet`. -/
@[simp]
theorem mem_toSet_iff (D : RationalSubsetDesc P) {G : Type*} [Group G] {φ : G →* G}
    {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω) (g : G) :
    g ∈ D.toSet R ↔
      ∃ w ∈ D.toDFA.accepts, R.decomp.evalNF (P.evalNFList (w.map D.letters)) = g := Iff.rfl

/-- Every `RationalSubsetDesc` evaluates to a rational subset of `G`. -/
theorem isRationalSubset_toSet (D : RationalSubsetDesc P) {G : Type*} [Group G] {φ : G →* G}
    {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω) :
    IsRationalSubset (D.toSet R) := by
  classical
  let f : Fin D.numLetters → G := fun a ↦ R.decomp.evalNF (D.letters a)
  let A : Finset G := Finset.univ.image f
  let f' : Fin D.numLetters → A := fun a ↦ ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
  let N : NFA A (Fin D.numStates) :=
    { step := fun q b ↦ {q' | ∃ a : Fin D.numLetters, f' a = b ∧ D.step q a = q'}
      start := {D.start}
      accept := {q | D.accept q = true} }
  have hevalFrom : ∀ (u : List A) (S₀ : Set (Fin D.numStates)),
      N.evalFrom S₀ u = {q' | ∃ q ∈ S₀, ∃ w : List (Fin D.numLetters),
        w.map f' = u ∧ D.toDFA.evalFrom q w = q'} := fun u ↦ by
    induction u with
    | nil =>
      intro S₀; ext q'
      simp only [NFA.evalFrom_nil, Set.mem_ofPred_eq]
      constructor
      · intro hq'; exact ⟨q', hq', [], rfl, rfl⟩
      · rintro ⟨q, hq, w, hw, rfl⟩
        rw [List.map_eq_nil_iff.mp hw]; exact hq
    | cons b u ih =>
      intro S₀; ext q'
      rw [NFA.evalFrom_cons, ih]
      simp only [NFA.stepSet, Set.mem_ofPred_eq, Set.mem_iUnion, N]
      constructor
      · rintro ⟨q₁, ⟨q₀, hq₀, a, rfl, rfl⟩, w, rfl, rfl⟩
        exact ⟨q₀, hq₀, a :: w, rfl, rfl⟩
      · rintro ⟨q₀, hq₀, w, hw, rfl⟩
        cases w with
        | nil => simp at hw
        | cons a w' =>
          simp only [List.map_cons, List.cons.injEq] at hw
          exact ⟨D.step q₀ a, ⟨q₀, hq₀, a, hw.1, rfl⟩, w', hw.2, rfl⟩
  have hNacc : ∀ u : List A, u ∈ N.accepts ↔ ∃ w ∈ D.toDFA.accepts, w.map f' = u := fun u ↦ by
    rw [NFA.mem_accepts, hevalFrom]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, DFA.mem_accepts, DFA.eval, N]
    constructor
    · rintro ⟨q', hacc, q, rfl, w, rfl, rfl⟩
      exact ⟨w, hacc, rfl⟩
    · rintro ⟨w, hacc, rfl⟩
      exact ⟨D.toDFA.evalFrom D.start w, hacc, D.start, rfl, w, rfl, rfl⟩
  have hreg : N.accepts.IsRegular :=
    Language.isRegular_iff.mpr ⟨Set (Fin D.numStates), inferInstance, N.toDFA, N.toDFA_correct⟩
  refine ⟨A, N.accepts, hreg, ?_⟩
  ext g
  simp only [mem_toSet_iff]
  have hev : ∀ w : List (Fin D.numLetters),
      wordEval (w.map f') = R.decomp.evalNF (P.evalNFList (w.map D.letters)) := fun w ↦ by
    simp only [wordEval_def, R.evalNF_evalNFList, List.map_map]
    rfl
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (hNacc u).mp hu
    exact ⟨w, hw, (hev w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.map f', (hNacc (w.map f')).mpr ⟨w, hw, rfl⟩, hev w⟩

end RationalSubsetDesc

/-- Every rational subset of `G` admits a `RationalSubsetDesc` relative to any realization `R`. -/
theorem exists_rationalSubsetDesc_of_isRationalSubset {P : VirtuallyAbelianPresentation}
    {G : Type*} [Group G] {φ : G →* G} {S : Finset G} {ω : S → ℕ+}
    (R : Realizes P G φ S ω) {U : Set G} (hU : IsRationalSubset U) :
    ∃ D : RationalSubsetDesc P, D.toSet R = U := by
  classical
  obtain ⟨A, L, hL, hLU⟩ := hU
  obtain ⟨σ, hfin, M, hML⟩ := Language.isRegular_iff.{_, 0}.mp hL
  let eA : A ≃ Fin A.card := A.equivFin
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let D : RationalSubsetDesc P :=
    { numLetters := A.card
      numStates := Fintype.card σ
      letters := fun a ↦ R.decomp.normalForm (eA.symm a).1
      start := eσ M.start
      step := fun q a ↦ eσ (M.step (eσ.symm q) (eA.symm a))
      accept := fun q ↦ decide (eσ.symm q ∈ M.accept) }
  have hevalFrom : ∀ (w : List (Fin A.card)) (q : σ),
      D.toDFA.evalFrom (eσ q) w = eσ (M.evalFrom q (w.map eA.symm)) := fun w ↦ by
    induction w with
    | nil => intro q; rfl
    | cons a w ih =>
      intro q
      change D.toDFA.evalFrom (eσ (M.step (eσ.symm (eσ q)) (eA.symm a))) w =
        eσ (M.evalFrom (M.step q (eA.symm a)) (w.map eA.symm))
      rw [eσ.symm_apply_apply, ih]
  have hacc : ∀ w : List (Fin A.card), w ∈ D.toDFA.accepts ↔ w.map eA.symm ∈ M.accepts := fun w ↦ by
    simp only [DFA.mem_accepts, DFA.eval, D.toDFA_start, D.mem_toDFA_accept]
    change D.accept (D.toDFA.evalFrom (eσ M.start) w) = true ↔ _
    rw [hevalFrom]
    simp [D]
  have hword : ∀ w : List (Fin A.card),
      R.decomp.evalNF (P.evalNFList (w.map D.letters)) = wordEval (w.map eA.symm) := fun w ↦ by
    simp only [R.evalNF_evalNFList, wordEval_def, List.map_map]
    congr 1; apply List.map_congr_left
    intro a _
    simp [D, R.decomp.evalNF_normalForm]
  refine ⟨D, ?_⟩
  rw [← hLU, ← hML]
  ext g
  simp only [RationalSubsetDesc.mem_toSet_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.map eA.symm, (hacc w).mp hw, (hword w).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ M.accepts := hu
    refine ⟨u.map eA, (hacc (u.map eA)).mpr ?_, ?_⟩
    · simpa [List.map_map] using hu'
    · rw [hword]; simp [List.map_map]

end RationalSubsets

/-! ### Product Automaton and Polyhedral Coordinate Sets per Coset -/

section CosetCoords

private theorem evalNFList_eq_foldl {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
    {φ : G →* G} {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω)
    (l : List (NormalFormWord P.rank P.index)) :
    P.evalNFList l = l.foldl P.mulNormalForm P.identityNF := by
  apply R.decomp.evalNF_injective
  rw [R.evalNF_evalNFList]
  have hfold : ∀ (m : List (NormalFormWord P.rank P.index))
      (acc : NormalFormWord P.rank P.index),
      R.decomp.evalNF (m.foldl P.mulNormalForm acc) =
        R.decomp.evalNF acc * (m.map R.decomp.evalNF).prod := fun m ↦ by
    induction m with
    | nil => intro acc; simp
    | cons u m ih =>
      intro acc
      rw [List.foldl_cons, ih, R.evalNF_mulNormalForm, List.map_cons, List.prod_cons, mul_assoc]
  rw [hfold, R.evalNF_identityNF, one_mul]

namespace RationalSubsetDesc

variable {P : VirtuallyAbelianPresentation}

/-- Encode `Option (Fin m × Fin D)` into `Fin (m * D + 1)`, with `none` at `Fin.last`. -/
private def encodeProdState {m D : ℕ} : Option (Fin m × Fin D) → Fin (m * D + 1)
  | none => Fin.last (m * D)
  | some p => (finProdFinEquiv p).castSucc

/-- Decode `Fin (m * D + 1)` into `Option (Fin m × Fin D)`. -/
private def decodeProdState {m D : ℕ} : Fin (m * D + 1) → Option (Fin m × Fin D) :=
  Fin.lastCases none (fun k ↦ some (finProdFinEquiv.symm k))

private theorem decodeProdState_encodeProdState {m D : ℕ} (x : Option (Fin m × Fin D)) :
    decodeProdState (encodeProdState x) = x := by
  cases x with
  | none => exact Fin.lastCases_last ..
  | some p =>
    rw [encodeProdState, decodeProdState, Fin.lastCases_castSucc, finProdFinEquiv.symm_apply_apply]

/-- Coordinate increment in `ℤ^n` when multiplying a normal form in coset `t` on the right by
`D.letters a`. -/
private def coordStep (D : RationalSubsetDesc P) (ta : Fin (P.index * D.numLetters)) :
    Fin P.rank → ℤ :=
  let p := finProdFinEquiv.symm ta
  (P.conjMatrix p.1).mulVec (D.letters p.2).coords +
    (P.transMul p.1 (D.letters p.2).transIdx).coords

private theorem coordStep_apply (D : RationalSubsetDesc P) (t : Fin P.index)
    (a : Fin D.numLetters) :
    D.coordStep (finProdFinEquiv (t, a)) =
      (P.conjMatrix t).mulVec (D.letters a).coords +
        (P.transMul t (D.letters a).transIdx).coords := by
  simp only [coordStep, finProdFinEquiv.symm_apply_apply]

/-- Boolean acceptance indicator for the coset product automaton targeting coset `j`. -/
private def cosetAcceptBool (D : RationalSubsetDesc P) (j : Fin P.index)
    (s : Fin (D.numStates * P.index + 1)) : Bool :=
  match decodeProdState s with
  | none => false
  | some (q, t) => D.accept q && (t == j)

/-- Product DFA tracking both the state of `D` and the current transversal index, reading pairs
`(t, a)` whose first component matches the current transversal index and accepting in coset `j`. -/
def cosetDFA (D : RationalSubsetDesc P) (j : Fin P.index) :
    DFA (Fin (P.index * D.numLetters)) (Fin (D.numStates * P.index + 1)) where
  start := encodeProdState (some (D.start, P.zeroTrans))
  step s ta :=
    match decodeProdState s with
    | none => encodeProdState none
    | some (q, t') =>
      let p := finProdFinEquiv.symm ta
      if p.1 = t' then
        encodeProdState (some (D.step q p.2, (P.transMul t' (D.letters p.2).transIdx).transIdx))
      else
        encodeProdState none
  accept := {s | D.cosetAcceptBool j s = true}

/-- Computable decidability of acceptance in `D.cosetDFA j`. -/
@[instance_reducible]
private def decidablePredCosetDFAAccept (D : RationalSubsetDesc P) (j : Fin P.index) :
    DecidablePred (· ∈ (D.cosetDFA j).accept) :=
  fun s ↦ inferInstanceAs (Decidable (D.cosetAcceptBool j s = true))

/-- Annotate a word `w` with the running transversal index starting from `t`. -/
private def annotate (D : RationalSubsetDesc P) :
    Fin P.index → List (Fin D.numLetters) → List (Fin (P.index * D.numLetters))
  | _, [] => []
  | t, a :: w =>
      finProdFinEquiv (t, a) :: D.annotate (P.transMul t (D.letters a).transIdx).transIdx w

private theorem cosetDFA_evalFrom_none (D : RationalSubsetDesc P) (j : Fin P.index)
    (v : List (Fin (P.index * D.numLetters))) :
    (D.cosetDFA j).evalFrom (encodeProdState none) v = encodeProdState none := by
  induction v with
  | nil => rfl
  | cons ta v ih =>
    change (D.cosetDFA j).evalFrom ((D.cosetDFA j).step (encodeProdState none) ta) v = _
    have hstep : (D.cosetDFA j).step (encodeProdState none) ta = encodeProdState none := by
      simp only [cosetDFA, decodeProdState_encodeProdState]
    rw [hstep, ih]

private theorem cosetDFA_evalFrom_annotate (D : RationalSubsetDesc P) (j : Fin P.index)
    (w : List (Fin D.numLetters)) :
    ∀ (q : Fin D.numStates) (u : NormalFormWord P.rank P.index),
      (D.cosetDFA j).evalFrom (encodeProdState (some (q, u.transIdx))) (D.annotate u.transIdx w) =
        encodeProdState (some (D.toDFA.evalFrom q w,
          ((w.map D.letters).foldl P.mulNormalForm u).transIdx)) ∧
      u.coords + ((D.annotate u.transIdx w).map D.coordStep).sum =
        ((w.map D.letters).foldl P.mulNormalForm u).coords := by
  induction w with
  | nil =>
    intro q u
    simp [annotate]
  | cons a w ih =>
    intro q u
    let u' := P.mulNormalForm u (D.letters a)
    have hu'_trans : u'.transIdx = (P.transMul u.transIdx (D.letters a).transIdx).transIdx := by
      rw [show u' = P.mulNormalForm u (D.letters a) from rfl, P.mulNormalForm_apply]
    have hu'_coords : u'.coords = u.coords + D.coordStep (finProdFinEquiv (u.transIdx, a)) := by
      rw [show u' = P.mulNormalForm u (D.letters a) from rfl, P.mulNormalForm_apply,
        D.coordStep_apply, add_assoc]
    have hstep : (D.cosetDFA j).step (encodeProdState (some (q, u.transIdx)))
        (finProdFinEquiv (u.transIdx, a)) = encodeProdState (some (D.step q a, u'.transIdx)) := by
      simp only [cosetDFA, decodeProdState_encodeProdState, finProdFinEquiv.symm_apply_apply,
        ↓reduceIte, hu'_trans]
    obtain ⟨ih_eval, ih_sum⟩ := ih (D.step q a) u'
    refine ⟨?_, ?_⟩
    · change (D.cosetDFA j).evalFrom
        ((D.cosetDFA j).step (encodeProdState (some (q, u.transIdx)))
          (finProdFinEquiv (u.transIdx, a)))
        (D.annotate (P.transMul u.transIdx (D.letters a).transIdx).transIdx w) = _
      rw [hstep, ← hu'_trans, ih_eval]
      rfl
    · simp only [annotate, List.map_cons, List.sum_cons, List.foldl_cons]
      rw [← hu'_trans, ← add_assoc, ← hu'_coords]
      exact ih_sum

private theorem eq_annotate_of_evalFrom_ne_none (D : RationalSubsetDesc P) (j : Fin P.index)
    (v : List (Fin (P.index * D.numLetters))) :
    ∀ (q : Fin D.numStates) (t : Fin P.index),
      (D.cosetDFA j).evalFrom (encodeProdState (some (q, t))) v ≠ encodeProdState none →
      v = D.annotate t (v.map fun ta ↦ (finProdFinEquiv.symm ta).2) := by
  induction v with
  | nil => intro _ _ _; rfl
  | cons ta v ih =>
    intro q t hne
    set p := finProdFinEquiv.symm ta with hp
    by_cases hpt : p.1 = t
    · have hta : ta = finProdFinEquiv (t, p.2) := by
        rw [← hpt, hp, finProdFinEquiv.apply_symm_apply]
      have hstep : (D.cosetDFA j).step (encodeProdState (some (q, t))) ta =
          encodeProdState (some (D.step q p.2,
            (P.transMul t (D.letters p.2).transIdx).transIdx)) := by
        simp only [cosetDFA, decodeProdState_encodeProdState, ← hp, hpt, ↓reduceIte]
      have hne' : (D.cosetDFA j).evalFrom
          (encodeProdState (some (D.step q p.2,
            (P.transMul t (D.letters p.2).transIdx).transIdx))) v ≠ encodeProdState none := by
        rwa [DFA.evalFrom_cons, hstep] at hne
      have ih' := ih (D.step q p.2) (P.transMul t (D.letters p.2).transIdx).transIdx hne'
      simp only [List.map_cons, annotate, ← hp]
      rw [← ih', ← hta]
    · exfalso
      have hstep : (D.cosetDFA j).step (encodeProdState (some (q, t))) ta =
          encodeProdState none := by
        simp only [cosetDFA, decodeProdState_encodeProdState, ← hp, hpt, ↓reduceIte]
      rw [DFA.evalFrom_cons, hstep, D.cosetDFA_evalFrom_none] at hne
      exact hne rfl

/-- Computable polyhedral description of the `ℤ^n`-coordinates of elements of `D` in coset `j`. -/
def cosetCoordsDesc (D : RationalSubsetDesc P) (j : Fin P.index) :
    PolyhedralSet.Desc P.rank :=
  @PaperLib.DFA.evalSumPolyhedralDesc (P.index * D.numLetters) (D.numStates * P.index + 1) P.rank
    (D.cosetDFA j) (D.decidablePredCosetDFAAccept j) D.coordStep

/-- Realized characterization of `(D.cosetCoordsDesc j).toSet`: it is precisely the set of
`ℤ^n`-coordinates of elements of `D.toSet R` lying in the `j`-th coset `ℤ^n · t_j`. -/
theorem toSet_cosetCoordsDesc (D : RationalSubsetDesc P) {G : Type*} [Group G] {φ : G →* G}
    {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω) (j : Fin P.index) :
    (D.cosetCoordsDesc j).toSet = {x : Fin P.rank → ℤ | R.decomp.evalNF ⟨x, j⟩ ∈ D.toSet R} := by
  rw [cosetCoordsDesc, PaperLib.DFA.toSet_evalSumPolyhedralDesc]
  ext x
  simp only [Set.mem_ofPred_eq, mem_toSet_iff]
  have hfold_eq : ∀ w : List (Fin D.numLetters),
      (w.map D.letters).foldl P.mulNormalForm P.identityNF = P.evalNFList (w.map D.letters) :=
    fun w ↦ (evalNFList_eq_foldl R (w.map D.letters)).symm
  have hid_trans : P.identityNF.transIdx = P.zeroTrans := by rw [P.identityNF_eq]
  have hid_coords : P.identityNF.coords = 0 := by rw [P.identityNF_eq]
  constructor
  · rintro ⟨v, hv_acc, hv_sum⟩
    have hv_ne : (D.cosetDFA j).evalFrom (encodeProdState (some (D.start, P.zeroTrans))) v ≠
        encodeProdState none := by
      intro hnone
      have hacc : D.cosetAcceptBool j (encodeProdState none) = true := by
        have hv' : (D.cosetDFA j).eval v ∈ (D.cosetDFA j).accept := hv_acc
        change D.cosetAcceptBool j
          ((D.cosetDFA j).evalFrom (encodeProdState (some (D.start, P.zeroTrans))) v) = true at hv'
        rwa [hnone] at hv'
      simp [cosetAcceptBool, decodeProdState_encodeProdState] at hacc
    let w : List (Fin D.numLetters) := v.map fun ta ↦ (finProdFinEquiv.symm ta).2
    have hv_eq : v = D.annotate P.zeroTrans w :=
      D.eq_annotate_of_evalFrom_ne_none j v D.start P.zeroTrans hv_ne
    obtain ⟨heval, hsum⟩ := D.cosetDFA_evalFrom_annotate j w D.start P.identityNF
    rw [hid_trans, hfold_eq w] at heval
    rw [hid_trans, hid_coords, zero_add, hfold_eq w] at hsum
    have hacc_bool : D.cosetAcceptBool j (encodeProdState
        (some (D.toDFA.evalFrom D.start w, (P.evalNFList (w.map D.letters)).transIdx))) = true := by
      have hv' : (D.cosetDFA j).eval v ∈ (D.cosetDFA j).accept := hv_acc
      change D.cosetAcceptBool j
        ((D.cosetDFA j).evalFrom (encodeProdState (some (D.start, P.zeroTrans))) v) = true at hv'
      rw [hv_eq] at hv'
      rwa [heval] at hv'
    simp only [cosetAcceptBool, decodeProdState_encodeProdState, Bool.and_eq_true,
      beq_iff_eq] at hacc_bool
    refine ⟨w, hacc_bool.1, congrArg R.decomp.evalNF (NormalFormWord.ext ?_ hacc_bool.2)⟩
    rw [← hsum, ← hv_eq]
    exact hv_sum
  · rintro ⟨w, hw_acc, hw_eval⟩
    have hw_eq : P.evalNFList (w.map D.letters) = ⟨x, j⟩ := R.decomp.evalNF_injective hw_eval
    obtain ⟨heval, hsum⟩ := D.cosetDFA_evalFrom_annotate j w D.start P.identityNF
    rw [hid_trans, hfold_eq w, hw_eq] at heval
    rw [hid_trans, hid_coords, zero_add, hfold_eq w, hw_eq] at hsum
    refine ⟨D.annotate P.zeroTrans w, ?_, hsum⟩
    change D.cosetAcceptBool j
      ((D.cosetDFA j).evalFrom (encodeProdState (some (D.start, P.zeroTrans)))
        (D.annotate P.zeroTrans w)) = true
    rw [heval]
    simp [cosetAcceptBool, decodeProdState_encodeProdState,
      show D.accept (D.toDFA.evalFrom D.start w) = true from hw_acc]

end RationalSubsetDesc

end CosetCoords

/-! ### Proposition 4.10: Relative Growth Series of a Rational Subset -/

section RelativeGrowthRational

private theorem subgroupOfGens_elim0 {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
    {φ : G →* G} {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω) :
    R.subgroupOfGens (Fin.elim0 : Fin 0 → Fin P.rank → ℤ) = ⊥ := by
  ext g
  simp only [Subgroup.mem_bot]
  constructor
  · intro hg
    obtain ⟨z, rfl⟩ := R.decomp.exists_evalCoords_eq (R.subgroupOfGens_le Fin.elim0 hg)
    obtain ⟨_, hlam⟩ := (R.evalCoords_mem_subgroupOfGens_iff Fin.elim0 z).mp hg
    have hz : z = 0 := funext fun i ↦ by simpa using hlam i
    rw [hz, R.decomp.evalCoords_zero]
  · rintro rfl
    exact (R.subgroupOfGens Fin.elim0).one_mem

private theorem subsetWeight_singleton {G : Type*} [Monoid G] (S : Finset G) (ω : S → ℕ+)
    (g : G) : subsetWeight S ω {g} = elemWeight S ω g := by
  rw [subsetWeight_eq_sInf, Set.image_singleton, csInf_singleton]

namespace RationalSubsetDesc

variable {P : VirtuallyAbelianPresentation}

/-- Computable polyhedral description of the unique geodesic `π`-patterned words representing
elements of `D`. -/
def patternGeodesicDesc (D : RationalSubsetDesc P) (π : List (Fin P.yGenList.length)) :
    PolyhedralSet.Desc (P.patternDim π) :=
  ((P.uniqueCosetDesc Fin.elim0 π).inter
    ((D.cosetCoordsDesc (P.patternTrans π)).preimage (P.wordMatrixA0 π) (P.wordVecB0 π))).inter
      (PolyhedralSet.Desc.natOrthant (P.patternDim π))

/-- Membership characterization for `(D.patternGeodesicDesc π).toSet` on nonnegative integer
exponent vectors. -/
theorem mem_toSet_patternGeodesicDesc_iff (D : RationalSubsetDesc P) {G : Type*} [Group G]
    {φ : G →* G} {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω)
    (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    (fun i ↦ (v i : ℤ)) ∈ (D.patternGeodesicDesc π).toSet ↔
      v ∈ P.uniqueCosetSet Fin.elim0 π ∧ R.decomp.evalNF (P.evalPatternedWord π v) ∈ D.toSet R := by
  simp only [patternGeodesicDesc, PolyhedralSet.Desc.toSet_inter,
    PolyhedralSet.Desc.toSet_preimage, PolyhedralSet.Desc.toSet_natOrthant,
    P.toSet_uniqueCosetDesc, D.toSet_cosetCoordsDesc R, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_image, Set.mem_ofPred_eq]
  rw [R.evalPatternedWord_eq π v]
  constructor
  · rintro ⟨⟨⟨v', hv', hv'eq⟩, hD⟩, _⟩
    have hv_eq : v' = v := funext fun i ↦ Int.ofNat.inj (congrFun hv'eq i)
    exact ⟨hv_eq ▸ hv', hD⟩
  · rintro ⟨hv, hD⟩
    exact ⟨⟨⟨v, hv, rfl⟩, hD⟩, fun i ↦ Int.natCast_nonneg (v i)⟩

/-- Explicit computable `ℕ`-rational expression for the weighted relative growth series of a
rational subset `D`. -/
def growthNRational (D : RationalSubsetDesc P) : PowerSeries.NRationalExpr :=
  PowerSeries.NRationalExpr.listSum
    (P.allPatterns.map fun π ↦
      (D.patternGeodesicDesc π).weightedBallNRational (P.weightVecA π) (P.weightConstB π))

/-- The computable `ℕ`-rational expression `D.growthNRational` is always well-formed. -/
theorem wellFormed_growthNRational (D : RationalSubsetDesc P) :
    D.growthNRational.WellFormed := by
  refine PowerSeries.NRationalExpr.wellFormed_listSum ?_
  intro e he
  obtain ⟨π, _, rfl⟩ := List.mem_map.mp he
  exact (D.patternGeodesicDesc π).wellFormed_weightedBallNRational _ _

/-- `D.growthNRational` evaluates to the weighted relative growth series of `D.toSet R`. -/
theorem eval_growthNRational (D : RationalSubsetDesc P) {G : Type*} [Group G] {φ : G →* G}
    {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) :
    D.growthNRational.eval = relativeGrowthSeries S ω (D.toSet R) := by
  classical
  have hbot : R.subgroupOfGens (Fin.elim0 : Fin 0 → Fin P.rank → ℤ) = ⊥ := subgroupOfGens_elim0 R
  have hwt : ∀ (π : List (Fin P.yGenList.length)) (hπ : π ∈ P.allPatterns)
      (v : Fin (P.patternDim π) → ℕ), v ∈ P.uniqueCosetSet Fin.elim0 π →
      P.weightPatternedWord π v = elemWeight S ω (R.decomp.evalNF (P.evalPatternedWord π v)) := by
    intro π hπ v hv
    have h1 := R.weightPatternedWord_eq_subsetWeight_of_mem_uniqueCosetSet hgen Fin.elim0 hπ hv
    rw [hbot] at h1
    have hsing : {x : G | ∃ h ∈ (⊥ : Subgroup G),
        x = h * R.decomp.evalNF (P.evalPatternedWord π v)} =
        {R.decomp.evalNF (P.evalPatternedWord π v)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Subgroup.mem_bot, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hh, hx⟩ ↦ by rw [hx, hh, one_mul], fun hx ↦ ⟨1, rfl, by rw [hx, one_mul]⟩⟩
    rw [hsing, subsetWeight_singleton] at h1
    exact h1
  ext r
  rw [coeff_relativeGrowthSeries, relativeGrowth_apply, growthNRational,
    PowerSeries.NRationalExpr.eval_listSum, List.map_map, map_list_sum, List.map_map]
  have hterm : ∀ π : List (Fin P.yGenList.length),
      PowerSeries.coeff r
        (((D.patternGeodesicDesc π).weightedBallNRational (P.weightVecA π) (P.weightConstB π)).eval)
      = (Set.ncard {v : Fin (P.patternDim π) → ℕ |
          v ∈ P.uniqueCosetSet Fin.elim0 π ∧
          R.decomp.evalNF (P.evalPatternedWord π v) ∈ D.toSet R ∧
          P.weightPatternedWord π v ≤ r} : ℤ) := fun π ↦ by
    rw [PolyhedralSet.Desc.eval_weightedBallNRational, PolyhedralSet.weightedBallSeries_def,
      PowerSeries.coeff_mk]
    congr 2
    ext v
    simp only [Set.mem_ofPred_eq, D.mem_toSet_patternGeodesicDesc_iff R, P.weightPatternedWord_eq,
      and_assoc]
  have hmap : (P.allPatterns.map ((PowerSeries.coeff r) ∘ PowerSeries.NRationalExpr.eval ∘ fun π ↦
      (D.patternGeodesicDesc π).weightedBallNRational (P.weightVecA π) (P.weightConstB π))) =
      P.allPatterns.map fun π ↦ (Set.ncard {v : Fin (P.patternDim π) → ℕ |
          v ∈ P.uniqueCosetSet Fin.elim0 π ∧
          R.decomp.evalNF (P.evalPatternedWord π v) ∈ D.toSet R ∧
          P.weightPatternedWord π v ≤ r} : ℤ) :=
    List.map_congr_left fun π _ ↦ hterm π
  rw [hmap]
  let B : Set G := {g : G | g ∈ D.toSet R ∧ elemWeight S ω g ≤ r}
  have hBfin : B.Finite := (finite_ball ω hgen r).subset fun _ hg ↦ hg.2
  let E (π : List (Fin P.yGenList.length)) : Set G :=
    {g ∈ B | ∃ v ∈ P.uniqueCosetSet Fin.elim0 π, R.decomp.evalNF (P.evalPatternedWord π v) = g}
  have hcard_eq : ∀ π ∈ P.allPatterns,
      Set.ncard {v : Fin (P.patternDim π) → ℕ |
        v ∈ P.uniqueCosetSet Fin.elim0 π ∧
        R.decomp.evalNF (P.evalPatternedWord π v) ∈ D.toSet R ∧
        P.weightPatternedWord π v ≤ r} = Set.ncard (E π) := fun π hπ ↦ by
    refine Set.ncard_congr (fun v _ ↦ R.decomp.evalNF (P.evalPatternedWord π v))
      (fun v hv ↦ ⟨⟨hv.2.1, (hwt π hπ v hv.1).symm ▸ hv.2.2⟩, v, hv.1, rfl⟩)
      (fun v₁ v₂ hv₁ hv₂ heq ↦ ?_)
      (fun g hg ↦ ?_)
    · have hu := R.existsUnique_uniqueCosetSet hgen Fin.elim0
        (R.decomp.evalNF (P.evalPatternedWord π v₁))
      have h1 : (⟨π, v₁⟩ : Σ π, Fin (P.patternDim π) → ℕ) = ⟨π, v₂⟩ :=
        hu.unique ⟨hπ, hv₁.1, by rw [hbot, Subgroup.mem_bot, mul_inv_cancel]⟩
          ⟨hπ, hv₂.1, by rw [hbot, Subgroup.mem_bot, ← heq, mul_inv_cancel]⟩
      exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    · obtain ⟨⟨hgD, hgr⟩, v, hvU, rfl⟩ := hg
      exact ⟨v, ⟨hvU, hgD, (hwt π hπ v hvU).le.trans hgr⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (P.allPatterns.toFinset : Set (List (Fin P.yGenList.length)))
      E := by
    intro π₁ hπ₁ π₂ hπ₂ hne
    rw [Finset.mem_coe, List.mem_toFinset] at hπ₁ hπ₂
    refine Set.disjoint_left.mpr fun g hg₁ hg₂ ↦ hne ?_
    obtain ⟨_, v₁, hv₁, rfl⟩ := hg₁
    obtain ⟨_, v₂, hv₂, heq⟩ := hg₂
    have hu := R.existsUnique_uniqueCosetSet hgen Fin.elim0
      (R.decomp.evalNF (P.evalPatternedWord π₁ v₁))
    have h1 : (⟨π₁, v₁⟩ : Σ π, Fin (P.patternDim π) → ℕ) = ⟨π₂, v₂⟩ :=
      hu.unique ⟨hπ₁, hv₁, by rw [hbot, Subgroup.mem_bot, mul_inv_cancel]⟩
        ⟨hπ₂, hv₂, by rw [hbot, Subgroup.mem_bot, heq, mul_inv_cancel]⟩
    exact (Sigma.mk.inj_iff.mp h1).1
  have hunion : (⋃ π ∈ P.allPatterns.toFinset, E π) = B := by
    ext g
    simp only [Set.mem_iUnion, List.mem_toFinset, E, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, hgB, _⟩; exact hgB
    · intro hgB
      obtain ⟨⟨π, v⟩, ⟨hπ, hvU, hvEq⟩, _⟩ := R.existsUnique_uniqueCosetSet hgen Fin.elim0 g
      rw [hbot, Subgroup.mem_bot, mul_inv_eq_one] at hvEq
      exact ⟨π, hπ, hgB, v, hvU, hvEq⟩
  have hsum_ncard : ∀ (l : List (List (Fin P.yGenList.length))),
      l.Nodup → (∀ π ∈ l, π ∈ P.allPatterns) →
      (l.map fun π ↦ Set.ncard (E π)).sum = Set.ncard (⋃ π ∈ l, E π) := fun l ↦ by
    induction l with
    | nil => intro _ _; simp
    | cons π l ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, ih hnd.2 (fun μ hμ ↦ hsub μ (List.mem_cons_of_mem _ hμ))]
      have hEq : (⋃ μ ∈ π :: l, E μ) = E π ∪ ⋃ μ ∈ l, E μ := by
        ext g; simp
      rw [hEq]
      have hdj : Disjoint (E π) (⋃ μ ∈ l, E μ) := by
        rw [Set.disjoint_iUnion_right]; intro μ
        rw [Set.disjoint_iUnion_right]; intro hμl
        have hne : π ≠ μ := fun h ↦ hnd.1 (h ▸ hμl)
        exact hdisj (Finset.mem_coe.mpr (List.mem_toFinset.mpr (hsub π List.mem_cons_self)))
          (Finset.mem_coe.mpr (List.mem_toFinset.mpr (hsub μ (List.mem_cons_of_mem _ hμl)))) hne
      have hfin1 : (E π).Finite := hBfin.subset fun _ hg ↦ hg.1
      have hfin2 : (⋃ μ ∈ l, E μ).Finite :=
        hBfin.subset fun _ hg ↦ by
          simp only [Set.mem_iUnion] at hg
          obtain ⟨_, _, hgB, _⟩ := hg; exact hgB
      exact (Set.ncard_union_eq hdj hfin1 hfin2).symm
  have hlist_nat :
      (P.allPatterns.map fun π ↦ Set.ncard {v : Fin (P.patternDim π) → ℕ |
        v ∈ P.uniqueCosetSet Fin.elim0 π ∧
        R.decomp.evalNF (P.evalPatternedWord π v) ∈ D.toSet R ∧
        P.weightPatternedWord π v ≤ r}).sum = Set.ncard B := by
    rw [List.map_congr_left hcard_eq, hsum_ncard P.allPatterns P.nodup_allPatterns (fun _ h ↦ h)]
    have hbi : (⋃ π ∈ P.allPatterns, E π) = ⋃ π ∈ P.allPatterns.toFinset, E π := by
      ext g; simp
    rw [hbi, hunion]
  have hcast :
      (P.allPatterns.map fun π ↦ (Set.ncard {v : Fin (P.patternDim π) → ℕ |
        v ∈ P.uniqueCosetSet Fin.elim0 π ∧
        R.decomp.evalNF (P.evalPatternedWord π v) ∈ D.toSet R ∧
        P.weightPatternedWord π v ≤ r} : ℤ)).sum = (Set.ncard B : ℤ) := by
    rw [← hlist_nat, Nat.cast_list_sum, List.map_map]; rfl
  exact hcast

/-- Explicit polynomial numerator/denominator specification for `D.growthNRational`. -/
theorem toPolyPair_growthNRational_spec (D : RationalSubsetDesc P) {G : Type*} [Group G]
    {φ : G →* G} {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) :
    ((D.growthNRational.toPolyPair.2 : Polynomial ℤ) : PowerSeries ℤ) *
        relativeGrowthSeries S ω (D.toSet R) =
      ((D.growthNRational.toPolyPair.1 : Polynomial ℤ) : PowerSeries ℤ) ∧
    D.growthNRational.toPolyPair.2.coeff 0 = 1 := by
  have hwf := D.wellFormed_growthNRational
  refine ⟨?_, hwf.coeff_zero_den⟩
  rw [← D.eval_growthNRational R hgen]
  exact hwf.toPolyPair_spec

end RationalSubsetDesc

/-- The weighted relative growth series of any rational subset of a finitely generated virtually
abelian group is `ℕ`-rational. -/
theorem relativeGrowthSeries_isNRational_of_isRationalSubset
    {G : Type*} [Group G] [Group.FG G] (hva : Group.IsVirtuallyAbelian G)
    (S : Finset G) (hgen : Submonoid.closure (S : Set G) = ⊤) (ω : S → ℕ+)
    {U : Set G} (hU : IsRationalSubset U) :
    PowerSeries.IsNRational (relativeGrowthSeries S ω U) := by
  obtain ⟨P, hP, _, _⟩ := exists_presentation hva (MonoidHom.id G) S ω
  obtain ⟨R⟩ := (describes_iff P G (MonoidHom.id G) S ω).mp hP
  obtain ⟨D, hD⟩ := exists_rationalSubsetDesc_of_isRationalSubset R hU
  rw [← hD, ← D.eval_growthNRational R hgen]
  exact D.wellFormed_growthNRational.isNRational_eval

end RelativeGrowthRational

/-! ### Theorem B: Twisted Conjugacy Classes are Rational with Computable `ℕ`-Rational Growth -/

section TwistedConjugacyRelativeGrowth

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Coset representative `a_j = t_j · u · φ(t_j)⁻¹` in normal form for `j : Fin P.index`. -/
def twistedCosetRep (u : NormalFormWord P.rank P.index) (j : Fin P.index) :
    NormalFormWord P.rank P.index :=
  P.mulNormalForm (P.mulNormalForm ⟨0, j⟩ u) (P.invNormalForm (P.applyEndo ⟨0, j⟩))

/-- Unfolding identity for `twistedCosetRep`. -/
theorem twistedCosetRep_apply (u : NormalFormWord P.rank P.index) (j : Fin P.index) :
    P.twistedCosetRep u j =
      P.mulNormalForm (P.mulNormalForm ⟨0, j⟩ u) (P.invNormalForm (P.applyEndo ⟨0, j⟩)) := by rfl

/-- Integer matrix `I - T_{a_j} Φ` whose column span in `ℤ^n` equals the twisted subgroup
`H(a_j)`. -/
def twistedCosetMatrix (u : NormalFormWord P.rank P.index) (j : Fin P.index) :
    Matrix (Fin P.rank) (Fin P.rank) ℤ :=
  (1 : Matrix (Fin P.rank) (Fin P.rank) ℤ) -
    P.conjMatrix (P.twistedCosetRep u j).transIdx * P.endoMatrix

/-- Unfolding identity for `twistedCosetMatrix`. -/
theorem twistedCosetMatrix_apply (u : NormalFormWord P.rank P.index) (j : Fin P.index) :
    P.twistedCosetMatrix u j =
      (1 : Matrix (Fin P.rank) (Fin P.rank) ℤ) -
        P.conjMatrix (P.twistedCosetRep u j).transIdx * P.endoMatrix := by rfl

/-- Letter assigned to `(j, k) : Fin P.index × Fin (2 * P.rank + 1)` in the twisted conjugacy
class automaton: `k = 0` gives `a_j`, `1 ≤ k ≤ n` gives `+c_{j,k-1}`, and `n < k ≤ 2n` gives
`-c_{j,k-1-n}`. -/
private def twistedClassLetter (u : NormalFormWord P.rank P.index)
    (a : Fin (P.index * (2 * P.rank + 1))) : NormalFormWord P.rank P.index :=
  let p := finProdFinEquiv.symm a
  let j := p.1
  let k := p.2
  if h0 : k.1 = 0 then
    P.twistedCosetRep u j
  else if h1 : k.1 - 1 < P.rank then
    ⟨fun r ↦ P.twistedCosetMatrix u j r ⟨k.1 - 1, h1⟩, P.zeroTrans⟩
  else
    ⟨fun r ↦ -(P.twistedCosetMatrix u j r ⟨k.1 - 1 - P.rank, by omega⟩), P.zeroTrans⟩

/-- Transition function for the twisted conjugacy class DFA accepting `⋃_j B_j^* · a_j`. -/
private def twistedClassStep (q : Fin (P.index + 3))
    (a : Fin (P.index * (2 * P.rank + 1))) : Fin (P.index + 3) :=
  let p := finProdFinEquiv.symm a
  let j := p.1
  let k := p.2
  if q.1 = 0 then
    if k.1 = 0 then ⟨P.index + 1, by omega⟩ else ⟨j.1 + 1, by omega⟩
  else if q.1 ≤ P.index then
    if j.1 + 1 = q.1 then
      if k.1 = 0 then ⟨P.index + 1, by omega⟩ else ⟨j.1 + 1, by omega⟩
    else ⟨P.index + 2, by omega⟩
  else
    ⟨P.index + 2, by omega⟩

/-- Underlying DFA with explicit alphabet and state types for the twisted conjugacy class
construction. -/
private def twistedClassDFA :
    DFA (Fin (P.index * (2 * P.rank + 1))) (Fin (P.index + 3)) where
  start := ⟨0, by omega⟩
  step := P.twistedClassStep
  accept := {q | decide (q.1 = P.index + 1) = true}

/-- Computable `RationalSubsetDesc` generating the `φ`-twisted conjugacy class `[u]_φ` via the
rational expression `⋃_j B_j^* · a_j`. -/
def twistedConjClassRationalDesc (u : NormalFormWord P.rank P.index) : RationalSubsetDesc P where
  numLetters := P.index * (2 * P.rank + 1)
  numStates := P.index + 3
  letters := P.twistedClassLetter u
  start := ⟨0, by omega⟩
  step := P.twistedClassStep
  accept q := decide (q.1 = P.index + 1)

private theorem twistedClassDFA_evalFrom_dead
    (v : List (Fin (P.index * (2 * P.rank + 1)))) :
    P.twistedClassDFA.evalFrom ⟨P.index + 2, by omega⟩ v = ⟨P.index + 2, by omega⟩ := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have hstep : P.twistedClassDFA.step ⟨P.index + 2, by omega⟩ a = ⟨P.index + 2, by omega⟩ := by
      have h1 : ¬ (P.index + 2 = 0) := by omega
      have h2 : ¬ (P.index + 2 ≤ P.index) := by omega
      simp only [twistedClassDFA, twistedClassStep, h1, h2, ↓reduceIte]
    rw [DFA.evalFrom_cons, hstep, ih]

private theorem twistedClassDFA_evalFrom_accept_eq_iff
    (v : List (Fin (P.index * (2 * P.rank + 1)))) :
    P.twistedClassDFA.evalFrom ⟨P.index + 1, by omega⟩ v = ⟨P.index + 1, by omega⟩ ↔ v = [] := by
  cases v with
  | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | cons a v =>
    have hstep : P.twistedClassDFA.step ⟨P.index + 1, by omega⟩ a = ⟨P.index + 2, by omega⟩ := by
      have h1 : ¬ (P.index + 1 = 0) := by omega
      have h2 : ¬ (P.index + 1 ≤ P.index) := by omega
      simp only [twistedClassDFA, twistedClassStep, h1, h2, ↓reduceIte]
    rw [DFA.evalFrom_cons, hstep, P.twistedClassDFA_evalFrom_dead]
    constructor
    · intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · intro h; cases h

private theorem twistedClassDFA_evalFrom_loop_gen (j : Fin P.index)
    (ks : List (Fin (2 * P.rank))) :
    P.twistedClassDFA.evalFrom ⟨j.1 + 1, by omega⟩
      (ks.map fun c ↦ finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩)) = ⟨j.1 + 1, by omega⟩ := by
  induction ks with
  | nil => rfl
  | cons c ks ih =>
    have h1 : ¬ (j.1 + 1 = 0) := by omega
    have h2 : j.1 + 1 ≤ P.index := by omega
    have h3 : ¬ (c.1 + 1 = 0) := by omega
    have hstep : P.twistedClassDFA.step ⟨j.1 + 1, by omega⟩
        (finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩)) = ⟨j.1 + 1, by omega⟩ := by
      simp only [twistedClassDFA, twistedClassStep, finProdFinEquiv.symm_apply_apply, h1, h2, h3,
        ↓reduceIte]
    rw [List.map_cons, DFA.evalFrom_cons, hstep, ih]

private theorem twistedClassDFA_evalFrom_loop_iff (j : Fin P.index)
    (v : List (Fin (P.index * (2 * P.rank + 1)))) :
    P.twistedClassDFA.evalFrom ⟨j.1 + 1, by omega⟩ v = ⟨P.index + 1, by omega⟩ ↔
      ∃ ks : List (Fin (2 * P.rank)),
        v = (ks.map fun c ↦ finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩)) ++
          [finProdFinEquiv (j, ⟨0, by omega⟩)] := by
  induction v with
  | nil =>
    constructor
    · intro h; rw [DFA.evalFrom_nil] at h; have := congrArg Fin.val h; dsimp only at this; omega
    · rintro ⟨ks, hks⟩; cases ks <;> simp at hks
  | cons a v ih =>
    constructor
    · intro hacc
      set p := finProdFinEquiv.symm a with hp
      have h0 : ¬ (j.1 + 1 = 0) := by omega
      have hjle : j.1 + 1 ≤ P.index := by omega
      by_cases hjp : p.1.1 + 1 = j.1 + 1
      · have hp1 : p.1 = j := Fin.ext (by omega)
        by_cases hk0 : p.2.1 = 0
        · have hp2 : p.2 = ⟨0, by omega⟩ := Fin.ext hk0
          have ha : a = finProdFinEquiv (j, ⟨0, by omega⟩) := by
            rw [← hp1, ← hp2, hp, finProdFinEquiv.apply_symm_apply]
          have hstep : P.twistedClassDFA.step ⟨j.1 + 1, by omega⟩ a = ⟨P.index + 1, by omega⟩ := by
            simp only [twistedClassDFA, twistedClassStep, ← hp, h0, hjle, hjp, hk0, ↓reduceIte]
          rw [DFA.evalFrom_cons, hstep, P.twistedClassDFA_evalFrom_accept_eq_iff] at hacc
          subst hacc
          exact ⟨[], by simp [ha]⟩
        · let c : Fin (2 * P.rank) := ⟨p.2.1 - 1, by omega⟩
          have hp2 : p.2 = ⟨c.1 + 1, by omega⟩ := Fin.ext (by simp only [c]; omega)
          have ha : a = finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩) := by
            rw [← hp1, ← hp2, hp, finProdFinEquiv.apply_symm_apply]
          have hstep : P.twistedClassDFA.step ⟨j.1 + 1, by omega⟩ a = ⟨j.1 + 1, by omega⟩ := by
            simp only [twistedClassDFA, twistedClassStep, ← hp, h0, hjle, hjp, hk0, ↓reduceIte]
          rw [DFA.evalFrom_cons, hstep] at hacc
          obtain ⟨ks, rfl⟩ := ih.mp hacc
          exact ⟨c :: ks, by simp [ha]⟩
      · exfalso
        have hstep : P.twistedClassDFA.step ⟨j.1 + 1, by omega⟩ a = ⟨P.index + 2, by omega⟩ := by
          simp only [twistedClassDFA, twistedClassStep, ← hp, h0, hjle, hjp, ↓reduceIte]
        rw [DFA.evalFrom_cons, hstep, P.twistedClassDFA_evalFrom_dead] at hacc
        have := congrArg Fin.val hacc; dsimp only at this; omega
    · rintro ⟨ks, hks⟩
      rw [hks, DFA.evalFrom_of_append, P.twistedClassDFA_evalFrom_loop_gen]
      have h0 : ¬ (j.1 + 1 = 0) := by omega
      have hjle : j.1 + 1 ≤ P.index := by omega
      change P.twistedClassDFA.step ⟨j.1 + 1, by omega⟩ (finProdFinEquiv (j, ⟨0, by omega⟩)) = _
      simp only [twistedClassDFA, twistedClassStep, finProdFinEquiv.symm_apply_apply, h0, hjle,
        ↓reduceIte]

private theorem mem_twistedClassDFA_accepts_iff (w : List (Fin (P.index * (2 * P.rank + 1)))) :
    w ∈ P.twistedClassDFA.accepts ↔
      ∃ (j : Fin P.index) (ks : List (Fin (2 * P.rank))),
        w = (ks.map fun c ↦ finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩)) ++
          [finProdFinEquiv (j, ⟨0, by omega⟩)] := by
  have hacc_eq : ∀ q : Fin (P.index + 3),
      q ∈ P.twistedClassDFA.accept ↔ q = ⟨P.index + 1, by omega⟩ := fun q ↦ by
    change decide (q.1 = P.index + 1) = true ↔ q = ⟨P.index + 1, by omega⟩
    rw [decide_eq_true_eq, Fin.ext_iff]
  rw [DFA.mem_accepts, DFA.eval, hacc_eq]
  change P.twistedClassDFA.evalFrom ⟨0, by omega⟩ w = ⟨P.index + 1, by omega⟩ ↔ _
  constructor
  · intro hacc
    cases w with
    | nil =>
      rw [DFA.evalFrom_nil] at hacc
      have := congrArg Fin.val hacc; dsimp only at this; omega
    | cons a w =>
      set p := finProdFinEquiv.symm a with hp
      by_cases hk0 : p.2.1 = 0
      · have hp2 : p.2 = ⟨0, by omega⟩ := Fin.ext hk0
        have ha : a = finProdFinEquiv (p.1, ⟨0, by omega⟩) := by
          rw [← hp2, hp, finProdFinEquiv.apply_symm_apply]
        have hstep : P.twistedClassDFA.step ⟨0, by omega⟩ a = ⟨P.index + 1, by omega⟩ := by
          simp only [twistedClassDFA, twistedClassStep, ← hp, hk0, ↓reduceIte]
        rw [DFA.evalFrom_cons, hstep, P.twistedClassDFA_evalFrom_accept_eq_iff] at hacc
        subst hacc
        exact ⟨p.1, [], by simp [ha]⟩
      · let c : Fin (2 * P.rank) := ⟨p.2.1 - 1, by omega⟩
        have hp2 : p.2 = ⟨c.1 + 1, by omega⟩ := Fin.ext (by simp only [c]; omega)
        have ha : a = finProdFinEquiv (p.1, ⟨c.1 + 1, by omega⟩) := by
          rw [← hp2, hp, finProdFinEquiv.apply_symm_apply]
        have hstep : P.twistedClassDFA.step ⟨0, by omega⟩ a = ⟨p.1.1 + 1, by omega⟩ := by
          simp only [twistedClassDFA, twistedClassStep, ← hp, hk0, ↓reduceIte]
        rw [DFA.evalFrom_cons, hstep, P.twistedClassDFA_evalFrom_loop_iff] at hacc
        obtain ⟨ks, rfl⟩ := hacc
        exact ⟨p.1, c :: ks, by simp [ha]⟩
  · rintro ⟨j, ks, rfl⟩
    cases ks with
    | nil =>
      change P.twistedClassDFA.step ⟨0, by omega⟩ (finProdFinEquiv (j, ⟨0, by omega⟩)) = _
      simp only [twistedClassDFA, twistedClassStep, finProdFinEquiv.symm_apply_apply, ↓reduceIte]
    | cons c ks =>
      have hc : ¬ (c.1 + 1 = 0) := by omega
      have hstep : P.twistedClassDFA.step ⟨0, by omega⟩
          (finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩)) = ⟨j.1 + 1, by omega⟩ := by
        simp only [twistedClassDFA, twistedClassStep, finProdFinEquiv.symm_apply_apply, hc,
          ↓reduceIte]
      rw [List.map_cons, List.cons_append, DFA.evalFrom_cons, hstep]
      exact (P.twistedClassDFA_evalFrom_loop_iff j _).mpr ⟨ks, rfl⟩

/-- Explicit computable `ℕ`-rational expression for the weighted relative growth series of the
`φ`-twisted conjugacy class `[u]_φ`. -/
def twistedConjClassGrowthNRational (u : NormalFormWord P.rank P.index) :
    PowerSeries.NRationalExpr :=
  (P.twistedConjClassRationalDesc u).growthNRational

/-- `P.twistedConjClassGrowthNRational u` is always well-formed. -/
theorem wellFormed_twistedConjClassGrowthNRational (u : NormalFormWord P.rank P.index) :
    (P.twistedConjClassGrowthNRational u).WellFormed :=
  (P.twistedConjClassRationalDesc u).wellFormed_growthNRational

end VirtuallyAbelianPresentation

private theorem evalNF_twistedCosetRep {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
    {φ : G →* G} {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω)
    (u : NormalFormWord P.rank P.index) (j : Fin P.index) :
    R.decomp.evalNF (P.twistedCosetRep u j) =
      R.decomp.trans j * R.decomp.evalNF u * (φ (R.decomp.trans j))⁻¹ := by
  rw [P.twistedCosetRep_apply, R.evalNF_mulNormalForm, R.evalNF_mulNormalForm,
    R.evalNF_invNormalForm, R.evalNF_applyEndo, SubgroupTransversal.evalNF_apply]
  simp [R.decomp.evalCoords_zero]

private theorem mem_twistedSubgroup_evalNF_twistedCosetRep_iff {P : VirtuallyAbelianPresentation}
    {G : Type*} [Group G] {φ : G →* G} {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω)
    (u : NormalFormWord P.rank P.index) (j : Fin P.index) (y : G) :
    y ∈ twistedSubgroup R.decomp.subgroup R.decomp.normal R.decomp.fullyCharacteristic φ
        (R.decomp.evalNF (P.twistedCosetRep u j)) ↔
      ∃ v : Fin P.rank → ℤ,
        y = R.decomp.evalCoords ((P.twistedCosetMatrix u j).mulVec v) := by
  rw [mem_twistedSubgroup_iff]
  have hformula : ∀ v : Fin P.rank → ℤ,
      R.decomp.evalCoords v *
        (R.decomp.evalNF (P.twistedCosetRep u j) * φ (R.decomp.evalCoords v) *
          (R.decomp.evalNF (P.twistedCosetRep u j))⁻¹)⁻¹ =
      R.decomp.evalCoords ((P.twistedCosetMatrix u j).mulVec v) := fun v ↦ by
    rw [← R.evalCoords_endoMatrix v]
    have hconj : R.decomp.evalNF (P.twistedCosetRep u j) *
        R.decomp.evalCoords (P.endoMatrix.mulVec v) *
        (R.decomp.evalNF (P.twistedCosetRep u j))⁻¹ =
        R.decomp.evalCoords
          ((P.conjMatrix (P.twistedCosetRep u j).transIdx * P.endoMatrix).mulVec v) := by
      rw [R.evalNF_mul_evalCoords, mul_inv_cancel_right, Matrix.mulVec_mulVec]
    rw [hconj, ← R.decomp.evalCoords_neg, ← R.decomp.evalCoords_add, ← sub_eq_add_neg,
      P.twistedCosetMatrix_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · rintro ⟨x, hxN, rfl⟩
    obtain ⟨v, rfl⟩ := R.decomp.exists_evalCoords_eq hxN
    exact ⟨v, hformula v⟩
  · rintro ⟨v, rfl⟩
    exact ⟨R.decomp.evalCoords v, R.decomp.evalCoords_mem v, hformula v⟩

/-- The explicit `RationalSubsetDesc` `P.twistedConjClassRationalDesc u` evaluates to the exact
`φ`-twisted conjugacy class `[evalNF u]_φ`. -/
theorem toSet_twistedConjClassRationalDesc {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
    {φ : G →* G} {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω)
    (u : NormalFormWord P.rank P.index) :
    (P.twistedConjClassRationalDesc u).toSet R =
      {h : G | MonoidHom.IsTwistedConj φ (R.decomp.evalNF u) h} := by
  rw [twistedConj_eq_iUnion_twistedConjSet R.decomp φ (R.decomp.evalNF u)]
  ext h
  change (∃ w : List (Fin (P.index * (2 * P.rank + 1))),
      w ∈ P.twistedClassDFA.accepts ∧
      R.decomp.evalNF (P.evalNFList (w.map (P.twistedClassLetter u))) = h) ↔ _
  simp only [Set.mem_iUnion,
    twistedConjSet_coset_eq_twistedSubgroup_coset R.decomp.subgroup R.decomp.normal
      R.decomp.fullyCharacteristic,
    Set.mem_ofPred_eq, ← evalNF_twistedCosetRep R u,
    mem_twistedSubgroup_evalNF_twistedCosetRep_iff R u]
  let H (j : Fin P.index) :=
    twistedSubgroup R.decomp.subgroup R.decomp.normal R.decomp.fullyCharacteristic φ
      (R.decomp.evalNF (P.twistedCosetRep u j))
  have hgen_eval : ∀ (j : Fin P.index) (c : Fin (2 * P.rank)),
      R.decomp.evalNF (P.twistedClassLetter u (finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩))) =
      if hc : c.1 < P.rank then
        R.decomp.evalCoords (fun r ↦ P.twistedCosetMatrix u j r ⟨c.1, hc⟩)
      else
        R.decomp.evalCoords (fun r ↦ -(P.twistedCosetMatrix u j r ⟨c.1 - P.rank, by omega⟩)) :=
    fun j c ↦ by
      simp only [VirtuallyAbelianPresentation.twistedClassLetter, finProdFinEquiv.symm_apply_apply,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      split_ifs with hc <;>
        simp [SubgroupTransversal.evalNF_apply, R.trans_zeroTrans]
  have hrep_eval : ∀ j : Fin P.index,
      R.decomp.evalNF (P.twistedClassLetter u (finProdFinEquiv (j, ⟨0, by omega⟩))) =
        R.decomp.evalNF (P.twistedCosetRep u j) := fun j ↦ by
    simp only [VirtuallyAbelianPresentation.twistedClassLetter, finProdFinEquiv.symm_apply_apply,
      ↓reduceDIte]
  constructor
  · rintro ⟨w, hw_acc, rfl⟩
    obtain ⟨j, ks, rfl⟩ := (P.mem_twistedClassDFA_accepts_iff w).mp hw_acc
    refine ⟨j, ?_⟩
    rw [List.map_append, R.evalNF_evalNFList_append]
    have hlast : R.decomp.evalNF (P.evalNFList
        (([finProdFinEquiv (j, ⟨0, by omega⟩)]).map (P.twistedClassLetter u))) =
        R.decomp.evalNF (P.twistedCosetRep u j) := by
      rw [R.evalNF_evalNFList, List.map_singleton, List.map_singleton, List.prod_singleton]
      exact hrep_eval j
    rw [hlast]
    clear hw_acc
    have hprefix_mem : R.decomp.evalNF (P.evalNFList
        ((ks.map fun c ↦ finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩)).map
          (P.twistedClassLetter u))) ∈ H j := by
      rw [R.evalNF_evalNFList, List.map_map, List.map_map]
      induction ks with
      | nil => simp [(H j).one_mem]
      | cons c ks ih =>
        rw [List.map_cons, List.prod_cons]
        refine (H j).mul_mem ?_ ih
        change R.decomp.evalNF
          (P.twistedClassLetter u (finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩))) ∈ H j
        rw [hgen_eval j c]
        split_ifs with hc
        · rw [mem_twistedSubgroup_evalNF_twistedCosetRep_iff R u j]
          refine ⟨Pi.single ⟨c.1, hc⟩ 1, congrArg R.decomp.evalCoords ?_⟩
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        · rw [mem_twistedSubgroup_evalNF_twistedCosetRep_iff R u j]
          refine ⟨Pi.single ⟨c.1 - P.rank, by omega⟩ (-1), congrArg R.decomp.evalCoords ?_⟩
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨v, hv⟩ := (mem_twistedSubgroup_evalNF_twistedCosetRep_iff R u j _).mp hprefix_mem
    exact ⟨_, ⟨v, hv⟩, rfl⟩
  · rintro ⟨j, _, ⟨v, rfl⟩, rfl⟩
    let ks : List (Fin (2 * P.rank)) :=
      (List.finRange P.rank).flatMap fun l ↦
        if 0 ≤ v l then List.replicate (v l).toNat ⟨l.1, by omega⟩
        else List.replicate (-v l).toNat ⟨P.rank + l.1, by omega⟩
    let w : List (Fin (P.index * (2 * P.rank + 1))) :=
      (ks.map fun c ↦ finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩)) ++
        [finProdFinEquiv (j, ⟨0, by omega⟩)]
    refine ⟨w, (P.mem_twistedClassDFA_accepts_iff w).mpr ⟨j, ks, rfl⟩, ?_⟩
    dsimp only [w]
    rw [List.map_append, R.evalNF_evalNFList_append]
    have hlast : R.decomp.evalNF (P.evalNFList
        (([finProdFinEquiv (j, ⟨0, by omega⟩)]).map (P.twistedClassLetter u))) =
        R.decomp.evalNF (P.twistedCosetRep u j) := by
      rw [R.evalNF_evalNFList, List.map_singleton, List.map_singleton, List.prod_singleton]
      exact hrep_eval j
    rw [hlast]
    congr 1
    have hpiece : ∀ l : Fin P.rank,
        ((if 0 ≤ v l then List.replicate (v l).toNat ⟨l.1, by omega⟩
          else List.replicate (-v l).toNat ⟨P.rank + l.1, by omega⟩).map
          fun c : Fin (2 * P.rank) ↦ R.decomp.evalNF (P.twistedClassLetter u
            (finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩)))).prod =
        R.decomp.evalCoords (fun r ↦ P.twistedCosetMatrix u j r l * v l) := fun l ↦ by
      split_ifs with hl
      · rw [List.map_replicate, List.prod_replicate, hgen_eval j ⟨l.1, by omega⟩]
        simp only [l.2, ↓reduceDIte, ← R.decomp.evalCoords_nsmul]
        congr 1; funext r
        simp [Pi.smul_apply, Int.toNat_of_nonneg hl, mul_comm]
      · rw [List.map_replicate, List.prod_replicate, hgen_eval j ⟨P.rank + l.1, by omega⟩]
        have hnot : ¬ (P.rank + l.1 < P.rank) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, ← R.decomp.evalCoords_nsmul]
        congr 1; funext r
        have hneg : ((-v l).toNat : ℤ) = -v l := Int.toNat_of_nonneg (by omega)
        simp only [Pi.smul_apply, nsmul_eq_mul, hneg]; ring
    have hflat : ∀ ls : List (Fin P.rank),
        ((ls.flatMap fun l ↦
            if 0 ≤ v l then List.replicate (v l).toNat ⟨l.1, by omega⟩
            else List.replicate (-v l).toNat ⟨P.rank + l.1, by omega⟩).map
          fun c : Fin (2 * P.rank) ↦ R.decomp.evalNF (P.twistedClassLetter u
            (finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩)))).prod =
        R.decomp.evalCoords (fun r ↦ (ls.map fun l ↦ P.twistedCosetMatrix u j r l * v l).sum) :=
      fun ls ↦ by
        induction ls with
        | nil =>
          simp only [List.flatMap_nil, List.map_nil, List.prod_nil, List.sum_nil]
          exact R.decomp.evalCoords_zero.symm
        | cons l ls ih =>
          rw [List.flatMap_cons, List.map_append, List.prod_append, hpiece l, ih,
            ← R.decomp.evalCoords_add]
          rfl
    rw [R.evalNF_evalNFList, List.map_map, List.map_map]
    change (ks.map fun c : Fin (2 * P.rank) ↦ R.decomp.evalNF
      (P.twistedClassLetter u (finProdFinEquiv (j, ⟨c.1 + 1, by omega⟩)))).prod = _
    rw [hflat]
    rfl

/-- Every `φ`-twisted conjugacy class in a finitely generated virtually abelian group is a
rational subset. -/
theorem isRationalSubset_twistedConjClass {G : Type*} [Group G] [Group.FG G]
    (hva : Group.IsVirtuallyAbelian G) (φ : G →* G) (g : G) :
    IsRationalSubset {h : G | MonoidHom.IsTwistedConj φ g h} := by
  obtain ⟨P, hP, _, _⟩ := exists_presentation hva φ ∅ (fun x ↦ nomatch x.2)
  obtain ⟨R⟩ := (describes_iff P G φ ∅ (fun x ↦ nomatch x.2)).mp hP
  have hEq := toSet_twistedConjClassRationalDesc R (R.decomp.normalForm g)
  rw [R.decomp.evalNF_normalForm] at hEq
  rw [← hEq]
  exact (P.twistedConjClassRationalDesc (R.decomp.normalForm g)).isRationalSubset_toSet R

/-- `P.twistedConjClassGrowthNRational u` evaluates to the weighted relative growth series of the
twisted conjugacy class `[evalNF u]_φ`. -/
theorem eval_twistedConjClassGrowthNRational {P : VirtuallyAbelianPresentation} {G : Type*}
    [Group G] {φ : G →* G} {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) (u : NormalFormWord P.rank P.index) :
    (P.twistedConjClassGrowthNRational u).eval =
      relativeGrowthSeries S ω {h : G | MonoidHom.IsTwistedConj φ (R.decomp.evalNF u) h} := by
  rw [VirtuallyAbelianPresentation.twistedConjClassGrowthNRational,
    (P.twistedConjClassRationalDesc u).eval_growthNRational R hgen,
    toSet_twistedConjClassRationalDesc R u]

/-- Explicit polynomial numerator/denominator specification for the twisted conjugacy relative
growth expression `P.twistedConjClassGrowthNRational u`. -/
theorem toPolyPair_twistedConjClassGrowthNRational_spec {P : VirtuallyAbelianPresentation}
    {G : Type*} [Group G] {φ : G →* G} {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) (u : NormalFormWord P.rank P.index) :
    (((P.twistedConjClassGrowthNRational u).toPolyPair.2 : Polynomial ℤ) : PowerSeries ℤ) *
        relativeGrowthSeries S ω {h : G | MonoidHom.IsTwistedConj φ (R.decomp.evalNF u) h} =
      (((P.twistedConjClassGrowthNRational u).toPolyPair.1 : Polynomial ℤ) : PowerSeries ℤ) ∧
    (P.twistedConjClassGrowthNRational u).toPolyPair.2.coeff 0 = 1 := by
  rw [← toSet_twistedConjClassRationalDesc R u]
  exact (P.twistedConjClassRationalDesc u).toPolyPair_growthNRational_spec R hgen

/-- The weighted relative growth series of every `φ`-twisted conjugacy class in a finitely
generated virtually abelian group is `ℕ`-rational. -/
theorem relativeGrowthSeries_twistedConjClass_isNRational
    {G : Type*} [Group G] [Group.FG G] (hva : Group.IsVirtuallyAbelian G)
    (S : Finset G) (hgen : Submonoid.closure (S : Set G) = ⊤) (ω : S → ℕ+)
    (φ : G →* G) (g : G) :
    PowerSeries.IsNRational
      (relativeGrowthSeries S ω {h : G | MonoidHom.IsTwistedConj φ g h}) :=
  relativeGrowthSeries_isNRational_of_isRationalSubset hva S hgen ω
    (isRationalSubset_twistedConjClass hva φ g)

end TwistedConjugacyRelativeGrowth

end Papers.arxiv_2410_18753
