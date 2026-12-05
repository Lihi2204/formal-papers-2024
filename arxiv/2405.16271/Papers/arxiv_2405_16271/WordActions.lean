module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Levin, Alexander Zuevsky, "The
   hierarchies of identities and closed products for multiple complexes", arXiv:2405.16271,
   https://arxiv.org/abs/2405.16271. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_16271/README.md.
-/

public import Papers.arxiv_2405_16271.Defs

import Mathlib.Data.Finset.Card

/-!
# Differential Word Actions and Commutation Normal Forms

This module formalizes the slot-distributed action of sequences of directional derivations on
tuples of algebra elements, together with normal-form reduction of differential words under scalar
commutation relations, from Levin and Zuevsky, *The hierarchies of identities and closed products
for multiple complexes* (`arXiv:2405.16271`, Section 2).

## Main declarations

* `Papers.arxiv_2405_16271.dirSeqToWord`, `Papers.arxiv_2405_16271.consDir`,
  `Papers.arxiv_2405_16271.applyWordTuple`, `Papers.arxiv_2405_16271.slotWords`,
  `Papers.arxiv_2405_16271.slotDirSeq`:
  conversion of direction sequences into differential words, merged prepending, entrywise word
  action on `l`-tuples, and slot-assigned word / direction subsequences.
* `Papers.arxiv_2405_16271.evalDiffWord_slotWords_eq_slotDirSeq`,
  `Papers.arxiv_2405_16271.evalDiffWord_dirSeqToWord_replicate`,
  `Papers.arxiv_2405_16271.slotDirSeq_replicate`,
  `Papers.arxiv_2405_16271.evalDiffWord_slotWords_replicate`:
  compatibility of merged and unmerged word evaluation and constant-direction specializations.
* `Papers.arxiv_2405_16271.applyWordTuple_slotWords_emb_apply`,
  `Papers.arxiv_2405_16271.applyWordTuple_slotWords_emb_of_not_mem`,
  `Papers.arxiv_2405_16271.multiProd_applyWordTuple_slotWords_eq_zero_of_not_injective`:
  evaluation of slot-word actions on injective assignments and vanishing for non-injective
  assignments under vanishing pairwise compositions.
* `Papers.arxiv_2405_16271.iterated_deriv_comm_of_satisfiesCommRel`,
  `Papers.arxiv_2405_16271.evalDiffWord_eq_smul_normalForm`:
  commutation of iterated directional derivations and normal-form reduction of differential words
  under scalar commutation relations.

## Source correspondence

* `identZ.tex` (Section 2,
  lines 1555–1860):
  - Iterated directional differential words and slot assignments (`\eqref{pirdos}`,
    `\eqref{hier}`): `dirSeqToWord`, `consDir`, `applyWordTuple`, `slotWords`, `slotDirSeq`.
  - Commutation normal-form reduction (`\eqref{roda}`):
    `iterated_deriv_comm_of_satisfiesCommRel`, `evalDiffWord_eq_smul_normalForm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_16271

/-! ### Differential word actions on tuples and commutation normal forms -/

section DiffWordActions

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Convert a list of differential directions `[a₁, …, aₙ]` into the differential word
`[(a₁, 1), …, (aₙ, 1)]`. -/
def dirSeqToWord (dirs : List DiffDir) : DiffWord :=
  dirs.map fun a ↦ (a, 1)

/-- Defining equation of `dirSeqToWord`. -/
theorem dirSeqToWord_def (dirs : List DiffDir) :
    dirSeqToWord dirs = dirs.map fun a ↦ (a, 1) :=
  (rfl)

@[simp]
theorem dirSeqToWord_nil : dirSeqToWord [] = [] :=
  (rfl)

@[simp]
theorem dirSeqToWord_cons (a : DiffDir) (dirs : List DiffDir) :
    dirSeqToWord (a :: dirs) = (a, 1) :: dirSeqToWord dirs :=
  (rfl)

/-- Evaluating a single-step cons of `dirSeqToWord` applies the outermost derivation `d a`. -/
theorem evalDiffWord_dirSeqToWord_cons (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (a : DiffDir) (dirs : List DiffDir) (x : A) :
    evalDiffWord d (dirSeqToWord (a :: dirs)) x =
      (d a : Module.End R A) (evalDiffWord d (dirSeqToWord dirs) x) := by
  simp

/-- Prepend a single differential direction `a` to a differential word `J`, merging consecutive
identical directions `(a, r)` into `(a, r + 1)`. -/
def consDir (a : DiffDir) : DiffWord → DiffWord
  | [] => [(a, 1)]
  | (b, r) :: J' => if a = b then (a, r + 1) :: J' else (a, 1) :: (b, r) :: J'

@[simp]
theorem consDir_nil (a : DiffDir) : consDir a [] = [(a, 1)] :=
  (rfl)

@[simp]
theorem consDir_cons (a b : DiffDir) (r : ℕ) (J' : DiffWord) :
    consDir a ((b, r) :: J') =
      if a = b then (a, r + 1) :: J' else (a, 1) :: (b, r) :: J' :=
  (rfl)

/-- Prepending a direction via `consDir` corresponds to applying `d a` to the evaluated word. -/
theorem evalDiffWord_consDir (d : DiffDir → TauCeti.derivationLieAlgebra R A) (a : DiffDir)
    (J : DiffWord) (x : A) :
    evalDiffWord d (consDir a J) x = (d a : Module.End R A) (evalDiffWord d J x) := by
  cases J with
  | nil => simp
  | cons br J' =>
    rcases br with ⟨b, r⟩
    by_cases hab : a = b
    · subst hab
      simp [pow_succ']
    · simp [hab]

/-- Apply a slot-indexed family of differential words `W : Fin l → DiffWord` entrywise to a tuple
`f : Fin l → A`. -/
def applyWordTuple (d : DiffDir → TauCeti.derivationLieAlgebra R A) {l : ℕ}
    (W : Fin l → DiffWord) (f : Fin l → A) : Fin l → A :=
  fun i ↦ evalDiffWord d (W i) (f i)

/-- Defining equation of `applyWordTuple`. -/
theorem applyWordTuple_def (d : DiffDir → TauCeti.derivationLieAlgebra R A) {l : ℕ}
    (W : Fin l → DiffWord) (f : Fin l → A) :
    applyWordTuple d W f = fun i ↦ evalDiffWord d (W i) (f i) :=
  (rfl)

@[simp]
theorem applyWordTuple_apply (d : DiffDir → TauCeti.derivationLieAlgebra R A) {l : ℕ}
    (W : Fin l → DiffWord) (f : Fin l → A) (i : Fin l) :
    applyWordTuple d W f i = evalDiffWord d (W i) (f i) :=
  (rfl)

/-- Applying the family of empty words leaves a tuple unchanged. -/
theorem applyWordTuple_nil (d : DiffDir → TauCeti.derivationLieAlgebra R A) {l : ℕ}
    (f : Fin l → A) :
    applyWordTuple d (fun _ ↦ []) f = f := by
  ext i
  simp

/-- Updating slot `i` of `applyWordTuple d W f` by applying `d a` equals prepending `a` to the
word at slot `i`. -/
theorem update_applyWordTuple_eq (d : DiffDir → TauCeti.derivationLieAlgebra R A) {l : ℕ}
    (W : Fin l → DiffWord) (f : Fin l → A) (i : Fin l) (a : DiffDir) :
    Function.update (applyWordTuple d W f) i
        ((d a : Module.End R A) (applyWordTuple d W f i)) =
      applyWordTuple d (Function.update W i (consDir a (W i))) f := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [evalDiffWord_consDir]
  · simp [hji]

/-- Slot-indexed differential words obtained by assigning each step of `dirs` to an active slot in
`S` via `π : Fin dirs.length → S`, with `π 0` receiving the outermost differential `dirs[0]`. -/
def slotWords {l : ℕ} {S : Finset (Fin l)} :
    (dirs : List DiffDir) → (Fin dirs.length → S) → (Fin l → DiffWord)
  | [], _ => fun _ ↦ []
  | a :: dirs', π =>
    let W := slotWords dirs' (fun k ↦ π k.succ)
    Function.update W (π 0).1 (consDir a (W (π 0).1))

@[simp]
theorem slotWords_nil {l : ℕ} {S : Finset (Fin l)} (π : Fin 0 → S) :
    slotWords ([] : List DiffDir) π = fun _ ↦ [] :=
  (rfl)

/-- Recursive step equation for `slotWords` on a nonempty list of directions. -/
theorem slotWords_cons {l : ℕ} {S : Finset (Fin l)} (a : DiffDir) (dirs' : List DiffDir)
    (π : Fin (a :: dirs').length → S) :
    slotWords (a :: dirs') π =
      Function.update (slotWords dirs' (fun k ↦ π k.succ)) (π 0).1
        (consDir a (slotWords dirs' (fun k ↦ π k.succ) (π 0).1)) :=
  (rfl)

/-- Recursive step equation for `slotWords` along `Fin.cons`. -/
theorem slotWords_cons_finCons {l : ℕ} {S : Finset (Fin l)} (a : DiffDir)
    (dirs' : List DiffDir) (s : S) (π' : Fin dirs'.length → S) :
    slotWords (a :: dirs') (Fin.cons s π') =
      Function.update (slotWords dirs' π') s.1 (consDir a (slotWords dirs' π' s.1)) := by
  rw [slotWords_cons]
  rfl

/-- Slots outside `S` receive the empty differential word under `slotWords`. -/
theorem slotWords_eq_nil_of_notMem {l : ℕ} {S : Finset (Fin l)} (dirs : List DiffDir)
    (π : Fin dirs.length → S) {j : Fin l} (hj : j ∉ S) :
    slotWords dirs π j = [] := by
  induction dirs with
  | nil => rfl
  | cons a dirs' ih =>
    have hne : j ≠ (π 0).1 := fun hEq ↦ hj (hEq ▸ (π 0).2)
    rw [slotWords_cons, Function.update_of_ne hne]
    exact ih (fun k ↦ π k.succ)

/-- The subsequence of directions in `dirs` assigned to slot `i` by `π`, ordered outermost first. -/
def slotDirSeq {l : ℕ} {S : Finset (Fin l)} :
    (dirs : List DiffDir) → (Fin dirs.length → S) → Fin l → List DiffDir
  | [], _, _ => []
  | a :: dirs', π, i =>
    if (π 0).1 = i then a :: slotDirSeq dirs' (fun k ↦ π k.succ) i
    else slotDirSeq dirs' (fun k ↦ π k.succ) i

@[simp]
theorem slotDirSeq_nil {l : ℕ} {S : Finset (Fin l)} (π : Fin 0 → S) (i : Fin l) :
    slotDirSeq ([] : List DiffDir) π i = [] :=
  (rfl)

/-- Recursive step equation for `slotDirSeq` on a nonempty list of directions. -/
theorem slotDirSeq_cons {l : ℕ} {S : Finset (Fin l)} (a : DiffDir) (dirs' : List DiffDir)
    (π : Fin (a :: dirs').length → S) (i : Fin l) :
    slotDirSeq (a :: dirs') π i =
      if (π 0).1 = i then a :: slotDirSeq dirs' (fun k ↦ π k.succ) i
      else slotDirSeq dirs' (fun k ↦ π k.succ) i :=
  (rfl)

/-- Evaluating the merged differential word `slotWords dirs π i` agrees with evaluating the
unmerged direction subsequence `slotDirSeq dirs π i`. -/
theorem evalDiffWord_slotWords_eq_slotDirSeq (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {l : ℕ} {S : Finset (Fin l)} (dirs : List DiffDir) (π : Fin dirs.length → S)
    (i : Fin l) (x : A) :
    evalDiffWord d (slotWords dirs π i) x =
      evalDiffWord d (dirSeqToWord (slotDirSeq dirs π i)) x := by
  induction dirs with
  | nil => simp
  | cons a dirs' ih =>
    by_cases hi : (π 0).1 = i
    · rw [slotWords_cons, hi, Function.update_self, evalDiffWord_consDir]
      simp only [slotDirSeq_cons, hi, ↓reduceIte, evalDiffWord_dirSeqToWord_cons]
      rw [ih (fun k ↦ π k.succ)]
    · have hne : i ≠ (π 0).1 := Ne.symm hi
      rw [slotWords_cons, Function.update_of_ne hne]
      simp only [slotDirSeq_cons, hi, ↓reduceIte]
      exact ih (fun k ↦ π k.succ)

/-- Evaluating `m` repeated copies of direction `a` equals `(d a) ^ m`. -/
theorem evalDiffWord_dirSeqToWord_replicate (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (a : DiffDir) (m : ℕ) (x : A) :
    evalDiffWord d (dirSeqToWord (List.replicate m a)) x = ((d a : Module.End R A) ^ m) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, evalDiffWord_dirSeqToWord_cons, ih, pow_succ', mul_apply_eq_comp]

private def slotIndices {l : ℕ} {S : Finset (Fin l)} :
    {n : ℕ} → (Fin n → S) → Fin l → List (Fin n)
  | 0, _, _ => []
  | _ + 1, π, i =>
    let rest := (slotIndices (fun k ↦ π k.succ) i).map Fin.succ
    if (π 0).1 = i then 0 :: rest else rest

private lemma slotDirSeq_eq_map_slotIndices {l : ℕ} {S : Finset (Fin l)} (dirs : List DiffDir)
    (π : Fin dirs.length → S) (i : Fin l) :
    slotDirSeq dirs π i = (slotIndices π i).map fun k ↦ dirs[k] := by
  induction dirs with
  | nil => rfl
  | cons a dirs' ih =>
    simp only [slotDirSeq_cons, slotIndices]
    split_ifs with h
    · simp [ih (fun k ↦ π k.succ)]
    · simp [ih (fun k ↦ π k.succ)]

private lemma mem_slotIndices_iff {l : ℕ} {S : Finset (Fin l)} {n : ℕ}
    (π : Fin n → S) (i : Fin l) (k : Fin n) :
    k ∈ slotIndices π i ↔ (π k).1 = i := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ ?_ k
    · simp only [slotIndices]
      split_ifs with h
      · simp [h]
      · simp [h]
    · intro k'
      simp only [slotIndices]
      split_ifs with h
      · simp [ih (fun j ↦ π j.succ) k']
      · simp [ih (fun j ↦ π j.succ) k']

private lemma slotIndices_pairwise_lt {l : ℕ} {S : Finset (Fin l)} {n : ℕ}
    (π : Fin n → S) (i : Fin l) :
    (slotIndices π i).Pairwise (· < ·) := by
  induction n with
  | zero => simp [slotIndices]
  | succ n ih =>
    have hrest : ((slotIndices (fun k ↦ π k.succ) i).map Fin.succ).Pairwise (· < ·) :=
      List.Pairwise.map Fin.succ (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
        (ih (fun k ↦ π k.succ))
    simp only [slotIndices]
    split_ifs
    · refine List.pairwise_cons.mpr ⟨?_, hrest⟩
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact Fin.succ_pos y
    · exact hrest

private lemma slotIndices_length_eq_card {l : ℕ} {S : Finset (Fin l)} {n : ℕ}
    (π : Fin n → S) (i : Fin l) :
    (slotIndices π i).length = (Finset.univ.filter fun k : Fin n ↦ (π k).1 = i).card := by
  have hnodup : (slotIndices π i).Nodup :=
    (slotIndices_pairwise_lt π i).imp fun h ↦ ne_of_lt h
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext k
  simp [mem_slotIndices_iff]

/-- For a constant direction list `List.replicate n a`, `slotDirSeq` repeats `a` as many times as
`π` hits slot `i`. -/
theorem slotDirSeq_replicate {l : ℕ} {S : Finset (Fin l)} (n : ℕ) (a : DiffDir)
    (π : Fin (List.replicate n a).length → S) (i : Fin l) :
    slotDirSeq (List.replicate n a) π i =
      List.replicate (Finset.univ.filter fun k ↦ (π k).1 = i).card a := by
  rw [slotDirSeq_eq_map_slotIndices, ← slotIndices_length_eq_card π i]
  refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
  intro b hb
  rw [List.mem_map] at hb
  obtain ⟨k, -, rfl⟩ := hb
  simp

/-- Evaluating `slotWords` on `List.replicate n a` yields the `c`-th iterate of `d a`, where `c`
is the number of steps assigned to slot `i`. -/
theorem evalDiffWord_slotWords_replicate (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {l : ℕ} {S : Finset (Fin l)} (n : ℕ) (a : DiffDir)
    (π : Fin (List.replicate n a).length → S) (i : Fin l) (x : A) :
    evalDiffWord d (slotWords (List.replicate n a) π i) x =
      ((d a : Module.End R A) ^ (Finset.univ.filter fun k ↦ (π k).1 = i).card) x := by
  rw [evalDiffWord_slotWords_eq_slotDirSeq, slotDirSeq_replicate,
    evalDiffWord_dirSeqToWord_replicate]

private lemma evalDiffWord_dirSeqToWord_map_eq_zero_of_pairwise_lt
    (d : DiffDir → TauCeti.derivationLieAlgebra R A) (dirs : List DiffDir) {φ : A}
    (hzero : ∀ r s : Fin dirs.length, r < s →
      (d dirs[r] : Module.End R A) ((d dirs[s] : Module.End R A) φ) = 0)
    (L : List (Fin dirs.length)) (hpair : L.Pairwise (· < ·)) (hlen : 2 ≤ L.length) :
    evalDiffWord d (dirSeqToWord (L.map fun k ↦ dirs[k])) φ = 0 := by
  match L with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [r, s] =>
    have hrs : r < s := by
      simpa [List.pairwise_cons] using hpair
    simp only [List.map_cons, List.map_nil, evalDiffWord_dirSeqToWord_cons, dirSeqToWord_nil,
      evalDiffWord_nil, LinearMap.id_apply]
    exact hzero r s hrs
  | r :: s :: t :: rest =>
    have htail_pair : (s :: t :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    have htail_len : 2 ≤ (s :: t :: rest).length := by simp
    have ih := evalDiffWord_dirSeqToWord_map_eq_zero_of_pairwise_lt d dirs hzero
      (s :: t :: rest) htail_pair htail_len
    rw [List.map_cons, evalDiffWord_dirSeqToWord_cons, ih, map_zero]

/-- On an injective assignment `emb : Fin dirs.length ↪ T`, slot `(emb r).1` receives the single
differential `d dirs[r]`. -/
theorem applyWordTuple_slotWords_emb_apply (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {l : ℕ} {T : Finset (Fin l)} (dirs : List DiffDir) (emb : Fin dirs.length ↪ T)
    (f : Fin l → A) (r : Fin dirs.length) :
    applyWordTuple d (slotWords dirs emb) f (emb r).1 =
      (d dirs[r] : Module.End R A) (f (emb r).1) := by
  rw [applyWordTuple_apply, evalDiffWord_slotWords_eq_slotDirSeq, slotDirSeq_eq_map_slotIndices]
  have hmem : ∀ k : Fin dirs.length, k ∈ slotIndices emb (emb r).1 ↔ k = r := by
    intro k
    rw [mem_slotIndices_iff]
    constructor
    · intro h
      exact emb.injective (Subtype.ext h)
    · intro h
      rw [h]
  have hnodup : (slotIndices emb (emb r).1).Nodup :=
    (slotIndices_pairwise_lt emb (emb r).1).imp fun h ↦ ne_of_lt h
  have hlist : slotIndices emb (emb r).1 = [r] := by
    cases hL : slotIndices emb (emb r).1 with
    | nil =>
      have hr : r ∈ slotIndices emb (emb r).1 := (hmem r).mpr rfl
      rw [hL] at hr
      simp at hr
    | cons a rest =>
      have ha : a = r := (hmem a).mp (by rw [hL]; simp)
      subst ha
      cases rest with
      | nil => rfl
      | cons b rest' =>
        have hb : b = a := (hmem b).mp (by rw [hL]; simp)
        subst hb
        rw [hL] at hnodup
        simp at hnodup
  rw [hlist]
  simp

/-- On an injective assignment `emb : Fin dirs.length ↪ T`, every slot outside the range of `emb`
remains untouched. -/
theorem applyWordTuple_slotWords_emb_of_not_mem (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {l : ℕ} {T : Finset (Fin l)} (dirs : List DiffDir) (emb : Fin dirs.length ↪ T)
    (f : Fin l → A) {i : Fin l} (hi : ∀ r, (emb r).1 ≠ i) :
    applyWordTuple d (slotWords dirs emb) f i = f i := by
  rw [applyWordTuple_apply, evalDiffWord_slotWords_eq_slotDirSeq, slotDirSeq_eq_map_slotIndices]
  have hnil : slotIndices emb i = [] := by
    cases hL : slotIndices emb i with
    | nil => rfl
    | cons r _ =>
      have hr : (emb r).1 = i := (mem_slotIndices_iff emb i r).mp (by rw [hL]; simp)
      exact absurd hr (hi r)
  rw [hnil]
  simp

/-- If pairwise compositions vanish on `φ` and `f` equals `φ` on `T`, then every non-injective
assignment `π : Fin dirs.length → T` yields a vanishing multiple product. -/
theorem multiProd_applyWordTuple_slotWords_eq_zero_of_not_injective
    (d : DiffDir → TauCeti.derivationLieAlgebra R A) {l : ℕ} {T : Finset (Fin l)} {f : Fin l → A}
    {φ : A} (hT : ∀ i ∈ T, f i = φ) (dirs : List DiffDir)
    (hzero : ∀ r s : Fin dirs.length, r < s →
      (d dirs[r] : Module.End R A) ((d dirs[s] : Module.End R A) φ) = 0)
    {π : Fin dirs.length → T} (hnotinj : ¬ Function.Injective π) :
    multiProd R l (applyWordTuple d (slotWords dirs π) f) = 0 := by
  change ¬ ∀ r s, π r = π s → r = s at hnotinj
  push Not at hnotinj
  obtain ⟨r, s, hrs_eq, hrs_ne⟩ := hnotinj
  refine multiProd_eq_zero_of_exists_zero R ⟨(π r).1, ?_⟩
  rw [applyWordTuple_apply, evalDiffWord_slotWords_eq_slotDirSeq, slotDirSeq_eq_map_slotIndices,
    hT (π r).1 (π r).2]
  have hlen : 2 ≤ (slotIndices π (π r).1).length := by
    rw [slotIndices_length_eq_card]
    have hpair_sub : ({r, s} : Finset (Fin dirs.length)) ⊆
        Finset.univ.filter (fun k ↦ (π k).1 = (π r).1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with rfl | rfl
      · rfl
      · exact congrArg Subtype.val hrs_eq.symm
    have hcard : 2 = ({r, s} : Finset (Fin dirs.length)).card := (Finset.card_pair hrs_ne).symm
    exact hcard.le.trans (Finset.card_le_card hpair_sub)
  exact evalDiffWord_dirSeqToWord_map_eq_zero_of_pairwise_lt d dirs hzero
    (slotIndices π (π r).1) (slotIndices_pairwise_lt π (π r).1) hlen

/-- Commuting iterated powers of two directional derivations under a scalar commutation relation
`d a (d b x) = coeff a b • d b (d a x)`. -/
theorem iterated_deriv_comm_of_satisfiesCommRel {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (hcomm : SatisfiesCommRel d coeff)
    (a b : DiffDir) (r s : ℕ) (x : A) :
    ((d a : Module.End R A) ^ r) (((d b : Module.End R A) ^ s) x) =
      coeff a b ^ (r * s) • ((d b : Module.End R A) ^ s) (((d a : Module.End R A) ^ r) x) := by
  have hstep : ∀ (m : ℕ) (y : A),
      (d a : Module.End R A) (((d b : Module.End R A) ^ m) y) =
        coeff a b ^ m • ((d b : Module.End R A) ^ m) ((d a : Module.End R A) y) := by
    intro m
    induction m with
    | zero =>
      intro y
      simp
    | succ m ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, hcomm.apply a b, ih, map_smul, smul_smul, pow_succ',
        mul_apply_eq_comp]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hstep s, smul_smul, ← pow_add, add_mul,
      one_mul, add_comm (r * s) s]
    rfl

/-- Under a scalar commutation relation, every differential word evaluates to a scalar multiple of
the normal form `(d .horiz)^r ∘ (d .vert)^s`. -/
theorem evalDiffWord_eq_smul_normalForm {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (hcomm : SatisfiesCommRel d coeff) (J : DiffWord) :
    ∃ c : R, ∀ x : A,
      evalDiffWord d J x =
        c • ((d .horiz : Module.End R A) ^
            (J.map fun ar ↦ if ar.1 = .horiz then ar.2 else 0).sum)
          (((d .vert : Module.End R A) ^
            (J.map fun ar ↦ if ar.1 = .vert then ar.2 else 0).sum) x) := by
  induction J with
  | nil =>
    exact ⟨1, fun x ↦ by simp⟩
  | cons ar J' ih =>
    rcases ar with ⟨a, r⟩
    obtain ⟨c', hc'⟩ := ih
    cases a with
    | horiz =>
      refine ⟨c', fun x ↦ ?_⟩
      simp only [evalDiffWord_cons, LinearMap.comp_apply, List.map_cons, List.sum_cons,
        ↓reduceIte, reduceCtorEq, zero_add]
      rw [hc' x, map_smul, pow_add, mul_apply_eq_comp]
    | vert =>
      refine ⟨c' * coeff .vert .horiz ^
          (r * (J'.map fun ar ↦ if ar.1 = .horiz then ar.2 else 0).sum), fun x ↦ ?_⟩
      simp only [evalDiffWord_cons, LinearMap.comp_apply, List.map_cons, List.sum_cons,
        ↓reduceIte, reduceCtorEq, zero_add]
      rw [hc' x, map_smul, iterated_deriv_comm_of_satisfiesCommRel hcomm .vert .horiz,
        smul_smul, pow_add, mul_apply_eq_comp]

end DiffWordActions

end Papers.arxiv_2405_16271
