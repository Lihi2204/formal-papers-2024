/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meike Weiß, Alice C. Niemeyer, "Strong
   Embeddings of 3-Connected Cubic Planar Graphs on Surfaces of non-negative Euler
   Characteristic", arXiv:2407.17972, https://arxiv.org/abs/2407.17972, DOI:
   https://doi.org/10.46298/dmtcs.16872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17972.StrongBipartite

import Mathlib.Tactic.FinCases

/-!
# Klein Bottle Degree-One Obstructions and $A_3, A_6$ Strongness

Formalizes the first part of Section 3.4 of Weiß–Niemeyer (`arXiv:2407.17972`) under standard Lean
axioms:

1. **Bridge / degree-one non-strongness**: twisted subgraphs isomorphic to $K_{2,1}$, $A_1$, $A_2$,
   or $A_4$ never yield strong re-embeddings
   (`not_isStrong_reembed_of_completeBipartiteGraph_two_one`, `not_isStrong_reembed_of_kleinA1`,
   `not_isStrong_reembed_of_kleinA2`, `not_isStrong_reembed_of_kleinA4`).
2. **Polymorphic finite-dart verifier (`checkCfg`, `strongTarget_of_checkCfg`)**: reduces
   `IsStrongSphericalTarget K` on any connected target graph $K$ without isolated vertices to an
   executable pure-kernel face-walk check across spherical rotation maps of $K$.
3. **Lemma `lemma:Bstrong` ($A_3$ and $A_6$ cases)**: `kleinA3` and `kleinA6` satisfy
   `IsStrongSphericalTarget` (`isStrongSphericalTarget_kleinA3`, `isStrong_reembed_of_kleinA3`,
   `isStrongSphericalTarget_kleinA6`, `isStrong_reembed_of_kleinA6`).

## Main declarations

* `Papers.«arxiv-2407.17972».not_isStrong_reembed_of_completeBipartiteGraph_two_one`,
  `Papers.«arxiv-2407.17972».not_isStrong_reembed_of_kleinA1`,
  `Papers.«arxiv-2407.17972».not_isStrong_reembed_of_kleinA2`,
  `Papers.«arxiv-2407.17972».not_isStrong_reembed_of_kleinA4`: Section 3.4 degree-1 non-strongness.
* `Papers.«arxiv-2407.17972».isStrongSphericalTarget_kleinA3`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_of_kleinA3`: Lemma `lemma:Bstrong` ($A_3$ case).
* `Papers.«arxiv-2407.17972».isStrongSphericalTarget_kleinA6`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_of_kleinA6`: Lemma `lemma:Bstrong` ($A_6$ case).

## Source map

* Section 3.4, `Strong_Graph_Embeddings.tex` (lines 470–480):
  degree-1 non-strongness of $K_{2,1}, A_1, A_2, A_4$.
* Lemma `lemma:Bstrong`, `Strong_Graph_Embeddings.tex`
  (`\label{lemma:Bstrong}`, lines 480–535): $A_3$ and $A_6$ cases.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

/-- Local decidable adjacency instance on `completeBipartiteGraph`. -/
local instance instDecidableRelCompleteBipartiteGraphAdjKlein (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun _ _ ↦ by
  dsimp only [completeBipartiteGraph]; infer_instance

/-! ### 1. Degree-One Obstructions for $K_{2,1}$, $A_1$, $A_2$, and $A_4$ -/

private lemma not_isStrong_reembed_of_exists_degree_one {V W : Type*} [Finite V] [Fintype W]
    {G : SimpleGraph V} {K : SimpleGraph W} [DecidableRel K.Adj] {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g K))
    (hdeg1 : ∃ u : W, K.degree u = 1) :
    ¬ (EmbeddingScheme.reembed M T).IsStrong := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have _ : Fintype (twistedSubgraph hM h3 T).verts := Fintype.ofFinite _
  obtain ⟨e⟩ := hIso
  obtain ⟨u, hu⟩ := hdeg1
  exact not_isStrong_of_degree_one_or_K11m hM h3 T
    (Or.inl ⟨e.symm u, by convert (e.symm.degree_eq u).trans hu⟩)

/-- Section 3.4: if `twistedSubgraph hM h3 T` is isomorphic to $K_{2,1}$, then
`EmbeddingScheme.reembed M T` is not strong. -/
theorem not_isStrong_reembed_of_completeBipartiteGraph_two_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g completeBipartiteGraph (Fin 2) (Fin 1))) :
    ¬ (EmbeddingScheme.reembed M T).IsStrong :=
  not_isStrong_reembed_of_exists_degree_one hM h3 T hIso
    ⟨.inl 0, completeBipartiteGraph_degree_inl 0⟩

/-- Section 3.4: if `twistedSubgraph hM h3 T` is isomorphic to $A_1$, then
`EmbeddingScheme.reembed M T` is not strong. -/
theorem not_isStrong_reembed_of_kleinA1 {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g kleinA1)) :
    ¬ (EmbeddingScheme.reembed M T).IsStrong :=
  not_isStrong_reembed_of_exists_degree_one hM h3 T hIso exists_degree_one_kleinA1

/-- Section 3.4: if `twistedSubgraph hM h3 T` is isomorphic to $A_2$, then
`EmbeddingScheme.reembed M T` is not strong. -/
theorem not_isStrong_reembed_of_kleinA2 {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g kleinA2)) :
    ¬ (EmbeddingScheme.reembed M T).IsStrong :=
  not_isStrong_reembed_of_exists_degree_one hM h3 T hIso exists_degree_one_kleinA2

/-- Section 3.4: if `twistedSubgraph hM h3 T` is isomorphic to $A_4$, then
`EmbeddingScheme.reembed M T` is not strong. -/
theorem not_isStrong_reembed_of_kleinA4 {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g kleinA4)) :
    ¬ (EmbeddingScheme.reembed M T).IsStrong :=
  not_isStrong_reembed_of_exists_degree_one hM h3 T hIso exists_degree_one_kleinA4

/-! ### 2. $A_3$ Strongness via Clique-Component Criterion -/

/-- `kleinA3` ($K_4 \sqcup K_4$) satisfies `IsStrongSphericalTarget`. -/
theorem isStrongSphericalTarget_kleinA3 : IsStrongSphericalTarget kleinA3 := by
  have hstep : ∀ a b : Fin 8, kleinA3.Adj a b → (a.1 < 4 ↔ b.1 < 4) := by decide
  have hadj : ∀ u v : Fin 8, u ≠ v → (u.1 < 4 ↔ v.1 < 4) → kleinA3.Adj u v := by decide
  have hwalk : ∀ {x y : Fin 8}, kleinA3.Walk x y → (x.1 < 4 ↔ y.1 < 4) := by
    intro x y p
    induction p with
    | nil => exact Iff.rfl
    | @cons a b c hab _ ih => exact (hstep a b hab).trans ih
  refine isStrongSphericalTarget_of_card_dart_and_cliqueComp
    (fun v ↦ by fin_cases v <;> decide)
    (fun u v hne ⟨p⟩ ↦ hadj u v hne (hwalk p)) ?_
  rw [finrank_range_laplacianZMod2_kleinA3]
  have hd : Fintype.card kleinA3.Dart = 24 := by
    have h2 := RotationMap.two_mul_card_edgeSet_eq_card_dart kleinA3
    have he : Nat.card kleinA3.edgeSet = 12 := by
      rw [Nat.card_eq_fintype_card, ← kleinA3.edgeFinset_card]; decide
    rw [← Nat.card_eq_fintype_card]; omega
  rw [hd]; decide

/-- If `twistedSubgraph hM h3 T` is isomorphic to $A_3$, then `EmbeddingScheme.reembed M T` is
strong. -/
theorem isStrong_reembed_of_kleinA3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g kleinA3)) :
    (EmbeddingScheme.reembed M T).IsStrong :=
  isStrong_reembed_of_isStrongSphericalTarget hM h3 hcubic T hIso isStrongSphericalTarget_kleinA3

/-! ### 3. Polymorphic Finite-Dart Verifier for Connected Target Graphs -/

/-- Orbit-minimum boolean test on ranked darts. -/
def isMinOrb {D : Type} (rkD : D → ℕ) (σ : D → D) (rx : ℕ) : ℕ → D → Bool
  | 0, _ => true
  | k + 1, y =>
    let ry := rkD y
    if Nat.beq ry rx then true
    else if Nat.ble (ry + 1) rx then false
    else isMinOrb rkD σ rx k (σ y)

/-- Counts permutation orbits on a ranked dart list. -/
def countOrbits {D : Type} (rkD : D → ℕ) (N : ℕ) (σ : D → D) : List D → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc =>
    countOrbits rkD N σ xs (if isMinOrb rkD σ (rkD x) N (σ x) then acc + 1 else acc)

/-- Orbit-membership boolean test on ranked darts. -/
def inOrb {D : Type} (rkD : D → ℕ) (σ : D → D) (rt : ℕ) : ℕ → D → Bool
  | 0, _ => false
  | k + 1, y => if Nat.beq (rkD y) rt then true else inOrb rkD σ rt k (σ y)

/-- Ranked equality test on `(D × Bool)` face-walk states. -/
def eqSt {D : Type} (rkD : D → ℕ) (a b : D × Bool) : Bool :=
  Nat.beq (rkD a.1) (rkD b.1) && Bool.beq a.2 b.2

/-- Enumerates face-walk states along `stepF` until returning to `r`. -/
def walkStates {D : Type} (rkD : D → ℕ) (stepF : D × Bool → D × Bool)
    (r : D × Bool) : ℕ → D × Bool → List (D × Bool)
  | 0, _ => []
  | k + 1, y => if eqSt rkD y r then [r] else y :: walkStates rkD stepF r k (stepF y)

/-- Pairwise model-face simplicity and non-adjacency criterion (Lemma `lemma:Bstrong`). -/
def pairOk {D : Type} {Vn : ℕ} (rkD : D → ℕ) (N : ℕ)
    (fstF sndF : D → Fin Vn) (symF fpF : D → D) (adjB : Fin Vn → Fin Vn → Bool)
    (r1 r2 : D × Bool) : Bool :=
  let e1a := (fstF r1.1).1; let e1b := (sndF r1.1).1
  let e2a := (fstF r2.1).1; let e2b := (sndF r2.1).1
  let edgeNe := !((Nat.beq e1a e2a && Nat.beq e1b e2b) || (Nat.beq e1a e2b && Nat.beq e1b e2a))
  let cd1 := if r1.2 then r1.1 else symF r1.1
  let cd2 := if r2.2 then r2.1 else symF r2.1
  let abc :=
    (!Nat.beq e1b e2b && adjB (sndF r1.1) (sndF r2.1)) ||
    (Nat.beq e1b e2b && Bool.beq r1.2 r2.2 && !Nat.beq (rkD r1.1) (rkD r2.1)) ||
    !(inOrb rkD fpF (rkD cd2) N cd1)
  edgeNe && abc

/-- Checks a binary boolean predicate across all ordered pairs in a list. -/
def allPairs {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (f x) && allPairs f xs

/-- Finite-dart configuration checker for `IsStrongSphericalTarget` (Lemma `lemma:Bstrong`). -/
def checkCfg {D : Type} {Vn : ℕ} (rkD : D → ℕ) (allD : List D) (N : ℕ)
    (fstF sndF : D → Fin Vn) (symF : D → D) (adjB : Fin Vn → Fin Vn → Bool)
    (targetF : ℕ) (rotF invF : D → D) : Bool :=
  let fpF := fun x ↦ rotF (symF x)
  if !Nat.beq (countOrbits rkD N fpF allD 0) targetF then true
  else
    let stepF : D × Bool → D × Bool := fun q ↦
      if q.2 then (rotF (symF q.1), false) else (invF (symF q.1), true)
    let chk (r : D × Bool) : Bool :=
      allPairs (pairOk rkD N fstF sndF symF fpF adjB) (walkStates rkD stepF r (2 * N) (stepF r))
    allD.all (fun d ↦ chk (d, false) && chk (d, true))

private lemma countOrbits_eq_add_filter {D : Type} (rkD : D → ℕ) (N : ℕ) (σ : D → D) :
    ∀ (xs : List D) (acc : ℕ),
      countOrbits rkD N σ xs acc =
        acc + (xs.filter fun x ↦ isMinOrb rkD σ (rkD x) N (σ x)).length
  | [], acc => by simp [countOrbits]
  | x :: xs, acc => by
    simp only [countOrbits, List.filter_cons]
    split_ifs with h
    · rw [countOrbits_eq_add_filter rkD N σ xs (acc + 1), List.length_cons]; omega
    · rw [countOrbits_eq_add_filter rkD N σ xs acc]

private lemma inOrb_true_of_iterate {D : Type} (rkD : D → ℕ) (σ : D → D) (target : D) :
    ∀ {r k : ℕ} (y : D), r < k → (σ^[r]) y = target → inOrb rkD σ (rkD target) k y = true
  | 0, k + 1, y, _, hy => by
    rw [Function.iterate_zero_apply] at hy; subst hy
    simp [inOrb]
  | r + 1, k + 1, y, hrk, hy => by
    dsimp only [inOrb]
    by_cases heq : Nat.beq (rkD y) (rkD target) = true
    · simp [heq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      rw [Function.iterate_succ_apply] at hy
      exact inOrb_true_of_iterate rkD σ target (σ y) (by omega) hy

private lemma allPairs_getElem {α : Type} {f : α → α → Bool} :
    ∀ {l : List α}, allPairs f l = true →
      ∀ {a b : ℕ} (ha : a < l.length) (hb : b < l.length), a < b → f l[a] l[b] = true
  | [], _, a, _, ha, _, _ => absurd ha (by simp)
  | x :: xs, hall, 0, b + 1, _, hb, _ => by
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true] at hall
    have hb' : b < xs.length := by simpa using hb
    exact hall.1 xs[b] (List.getElem_mem _)
  | _ :: xs, hall, a + 1, b + 1, ha, hb, hab => by
    simp only [allPairs, Bool.and_eq_true] at hall
    exact allPairs_getElem hall.2 (by simpa using ha) (by simpa using hb) (by omega)

private lemma walkStates_eq_map_range {D : Type} (rkD : D → ℕ)
    (hrk_inj : ∀ x y : D, rkD x = rkD y → x = y)
    (stepF : D × Bool → D × Bool) (r : D × Bool) {L : ℕ} (hLpos : 0 < L)
    (hper : (stepF^[L]) r = r) (hmin : ∀ j : ℕ, 0 < j → j < L → (stepF^[j]) r ≠ r) :
    ∀ (m k : ℕ), m < L → m + 1 ≤ k →
      walkStates rkD stepF r k ((stepF^[L - m]) r) =
        (List.range (m + 1)).map fun j ↦ (stepF^[L - m + j]) r
  | 0, k + 1, _, _ => by
    have hbr : eqSt rkD ((stepF^[L - 0]) r) r = true := by
      rw [Nat.sub_zero, hper]
      dsimp only [eqSt]
      rw [Nat.beq_refl]
      cases r.2 <;> rfl
    rw [walkStates, hbr]
    simp [hper]
  | m + 1, k + 1, hmL, hmk => by
    set y := (stepF^[L - (m + 1)]) r
    have hy_ne : y ≠ r := hmin (L - (m + 1)) (by omega) (by omega)
    have heq_false : eqSt rkD y r = false := by
      by_contra htr
      simp only [Bool.not_eq_false, eqSt, Bool.and_eq_true, Nat.beq_eq] at htr
      have hb : y.2 = r.2 := by
        have h2 := htr.2; revert h2; cases y.2 <;> cases r.2 <;> decide
      exact hy_ne (Prod.ext (hrk_inj _ _ htr.1) hb)
    have hnext : stepF y = (stepF^[L - m]) r := by
      change (stepF^[1]) ((stepF^[L - (m + 1)]) r) = _
      rw [← Function.iterate_add_apply, show 1 + (L - (m + 1)) = L - m by omega]
    rw [walkStates, heq_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hnext,
      walkStates_eq_map_range rkD hrk_inj stepF r hLpos hper hmin m k (by omega) (by omega)]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    rcases i with _ | j
    · simp [y]
    · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      congr 1; omega

/-- Soundness of `checkCfg` for proving model-corner face simplicity on spherical targets. -/
lemma strongTarget_of_checkCfg {D : Type} {Vn N targetF : ℕ}
    {K : SimpleGraph (Fin Vn)} [DecidableRel K.Adj] [Nonempty K.Dart]
    (hconn : K.Connected) (hni : ∀ u : Fin Vn, ∃ v, K.Adj u v)
    (hcardE : Nat.card K.edgeSet = N / 2) (hcardD : Fintype.card K.Dart = N)
    (heuler : Vn + (N / 2) + targetF = N + 2)
    (rkD : D → ℕ) (hrk_inj : ∀ x y : D, rkD x = rkD y → x = y)
    (allD : List D) (hall_nd : allD.Nodup) (hall_mem : ∀ x : D, x ∈ allD)
    (eD : K.Dart ≃ D)
    (fstF sndF : D → Fin Vn) (symF : D → D) (adjB : Fin Vn → Fin Vn → Bool)
    (hfst : ∀ d : K.Dart, d.fst = fstF (eD d))
    (hsnd : ∀ d : K.Dart, d.snd = sndF (eD d))
    (hsym : ∀ d : K.Dart, eD d.symm = symF (eD d))
    (hadj : ∀ u v : Fin Vn, adjB u v = true ↔ K.Adj u v)
    (ρ : RotationMap K) (hρ : ρ.IsSpherical)
    (rotF invF : D → D)
    (hrot : ∀ d : K.Dart, eD (ρ.rot d) = rotF (eD d))
    (hinv : ∀ d : K.Dart, eD (ρ.rot⁻¹ d) = invF (eD d))
    (hchk : checkCfg rkD allD N fstF sndF symF adjB targetF rotF invF = true) :
    ∀ r : K.Dart × Bool, (EmbeddingScheme.reembed ρ Set.univ).IsEdgeSimpleFace r ∧
      ∀ i₁ i₂ : Fin ((EmbeddingScheme.reembed ρ Set.univ).faceWalkLen r), i₁ ≠ i₂ →
        let r₁ := (EmbeddingScheme.reembed ρ Set.univ).faceWalkState r i₁.1
        let r₂ := (EmbeddingScheme.reembed ρ Set.univ).faceWalkState r i₂.1
        (r₁.1.snd ≠ r₂.1.snd ∧ K.Adj r₁.1.snd r₂.1.snd) ∨
        (r₁.1.snd = r₂.1.snd ∧ r₁.2 = r₂.2 ∧ r₁.1 ≠ r₂.1) ∨
        modelCornerFace ρ r₁ ≠ modelCornerFace ρ r₂ := by
  classical
  let _ : Fintype D := Fintype.ofEquiv K.Dart eD
  have hcardD_type : Fintype.card D = N := (Fintype.card_congr eD).symm.trans hcardD
  let fpF : D → D := fun x ↦ rotF (symF x)
  let π : Perm D := eD.permCongr ρ.facePerm
  have hπ_apply : ∀ x : D, π x = fpF x := fun x ↦ by
    change eD (ρ.rot (eD.symm x).symm) = rotF (symF x)
    rw [hrot, hsym, eD.apply_symm_apply]
  have hπ_iter : ∀ (m : ℕ) (x : D), (π^[m]) x = (fpF^[m]) x := fun m x ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hπ_apply]
  have horb_ρ : orbitCount ρ.facePerm = targetF := by
    have hs := (ρ.isSpherical_iff_of_connected hconn).mp hρ
    rw [ρ.orbitCount_rot_eq_card hni, RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet,
      Nat.card_eq_fintype_card (α := Fin Vn), Fintype.card_fin, hcardE,
      Nat.card_eq_fintype_card (α := K.Dart), hcardD] at hs
    omega
  have horb_π : orbitCount π = targetF := (eD.orbitCount_permCongr ρ.facePerm).trans horb_ρ
  have hisMin_iff : ∀ x : D,
      isMinOrb rkD fpF (rkD x) N (fpF x) = true ↔ ∀ y : D, π.SameCycle x y → rkD x ≤ rkD y := by
    intro x; constructor
    · intro hloop y hsc
      obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq
      set p := Function.minimalPeriod π x
      have hp_pos : 0 < p :=
        Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts x)
      have hp_le : p ≤ N := hcardD_type ▸ Function.minimalPeriod_le_card
      let r := m % p
      have hr_lt : r < p := Nat.mod_lt m hp_pos
      have hr_eq : (π^[r]) x = (π ^ m) x := by
        dsimp only [r, p]; rw [Function.iterate_mod_minimalPeriod_eq, Perm.coe_pow]
      rw [← hr_eq]
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0, Function.iterate_zero_apply]
      · have hstep : ∀ t : ℕ, t < r →
            rkD x ≤ rkD ((π^[t + 1]) x) ∧
              isMinOrb rkD fpF (rkD x) (N - (t + 1)) (fpF ((π^[t + 1]) x)) = true := by
          intro t; induction t with
          | zero =>
            intro h0r
            have h1_ne : π x ≠ x := fun h ↦ by
              have h0 := Function.iterate_injOn_Iio_minimalPeriod (f := π) (x := x)
                (show 1 < p by omega) hp_pos (by simpa using h)
              omega
            have hbeq : Nat.beq (rkD (fpF x)) (rkD x) = false := by
              rw [← hπ_apply x, Bool.eq_false_iff]; intro h
              exact h1_ne (hrk_inj _ _ (Nat.beq_eq.mp h))
            have hN1 : N = (N - 1) + 1 := by omega
            rw [hN1] at hloop
            dsimp only [isMinOrb] at hloop
            rw [hbeq] at hloop; simp only [Bool.false_eq_true, ↓reduceIte] at hloop
            by_cases hble : Nat.ble (rkD (fpF x) + 1) (rkD x) = true
            · rw [hble] at hloop; cases hloop
            · simp only [Bool.not_eq_true] at hble
              rw [hble] at hloop; simp only [Bool.false_eq_true, ↓reduceIte] at hloop
              have hle : rkD x ≤ rkD (fpF x) := by
                have hnot : ¬ rkD (fpF x) + 1 ≤ rkD x := fun h ↦ by
                  rw [Nat.ble_eq.mpr h] at hble; cases hble
                omega
              rw [Function.iterate_one, hπ_apply]
              exact ⟨hle, hloop⟩
          | succ t ih =>
            intro htr
            obtain ⟨_, hloop_t⟩ := ih (by omega)
            set z := (π^[t + 2]) x
            have hz_eq : fpF ((π^[t + 1]) x) = z := by
              rw [← hπ_apply]
              exact (Function.iterate_succ_apply' (↑π) (t + 1) x).symm
            rw [hz_eq] at hloop_t
            have hz_ne : z ≠ x := fun h ↦ by
              have h0 := Function.iterate_injOn_Iio_minimalPeriod (f := π) (x := x)
                (show t + 2 < p by omega) hp_pos h
              omega
            have hbeq : Nat.beq (rkD z) (rkD x) = false := by
              rw [Bool.eq_false_iff]; intro h; exact hz_ne (hrk_inj _ _ (Nat.beq_eq.mp h))
            have hNt : N - (t + 1) = (N - (t + 2)) + 1 := by omega
            rw [hNt] at hloop_t
            dsimp only [isMinOrb] at hloop_t
            rw [hbeq] at hloop_t; simp only [Bool.false_eq_true, ↓reduceIte] at hloop_t
            by_cases hble : Nat.ble (rkD z + 1) (rkD x) = true
            · rw [hble] at hloop_t; cases hloop_t
            · simp only [Bool.not_eq_true] at hble
              rw [hble] at hloop_t; simp only [Bool.false_eq_true, ↓reduceIte] at hloop_t
              have hnot : ¬ rkD z + 1 ≤ rkD x := fun h ↦ by
                rw [Nat.ble_eq.mpr h] at hble; cases hble
              exact ⟨by omega, hloop_t⟩
        have hres := (hstep (r - 1) (by omega)).1
        rwa [Nat.sub_add_cancel hr_pos] at hres
    · intro hmin
      have haux : ∀ (k : ℕ) (y : D), π.SameCycle x y →
          isMinOrb rkD fpF (rkD x) k y = true := fun k ↦ by
        induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro y hsc
          dsimp only [isMinOrb]
          by_cases hbeq : Nat.beq (rkD y) (rkD x) = true
          · simp [hbeq]
          · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            have hle := hmin y hsc
            have hble : Nat.ble (rkD y + 1) (rkD x) = false := by
              rw [Bool.eq_false_iff]; intro hb
              have h1 := Nat.ble_eq.mp hb
              have hne : rkD y ≠ rkD x := fun h ↦ by simp [h] at hbeq
              omega
            rw [hble]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (fpF y) (hsc.trans ⟨1, hπ_apply y⟩)
      exact haux N (fpF x) ⟨1, hπ_apply x⟩
  have hcnt_eq : countOrbits rkD N fpF allD 0 = targetF := by
    rw [countOrbits_eq_add_filter, zero_add, ← horb_π, TauCeti.orbitCount_def]
    let P (x : D) : Bool := isMinOrb rkD fpF (rkD x) N (fpF x)
    let fl := allD.filter P
    have hfl_nd : fl.Nodup := hall_nd.filter P
    have hfl_mem : ∀ x : D, x ∈ fl ↔ P x = true := fun x ↦ by
      simp [fl, hall_mem x]
    have hlen_card : fl.length = Fintype.card {x : D // P x = true} := by
      rw [← Fintype.card_fin fl.length]
      refine Fintype.card_congr (Equiv.ofBijective
        (fun i : Fin fl.length ↦ ⟨fl[i], (hfl_mem _).mp (List.getElem_mem _)⟩)
        ⟨fun i j h ↦ (List.nodup_iff_injective_getElem.mp hfl_nd) (congrArg Subtype.val h),
         fun ⟨x, hx⟩ ↦ by
           obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hfl_mem x).mpr hx)
           exact ⟨⟨i, hi⟩, rfl⟩⟩)
    rw [hlen_card, Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.ofBijective (fun x : {x : D // P x = true} ↦ Quotient.mk _ x.1)
      ⟨fun x₁ x₂ h ↦ Subtype.ext <| hrk_inj _ _ <| le_antisymm
        (((hisMin_iff x₁.1).mp x₁.2) x₂.1 (Quotient.exact h))
        (((hisMin_iff x₂.1).mp x₂.2) x₁.1 (Quotient.exact h).symm),
       fun q ↦ Quotient.inductionOn q fun z ↦ by
         let S : Finset ℕ := (Finset.univ.filter (π.SameCycle z ·)).image rkD
         have hSne : S.Nonempty := ⟨rkD z, Finset.mem_image.mpr
           ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.SameCycle.refl _ _⟩, rfl⟩⟩
         obtain ⟨x, hx_mem, hx_rk⟩ := Finset.mem_image.mp (S.min'_mem hSne)
         have hzx : π.SameCycle z x := (Finset.mem_filter.mp hx_mem).2
         have hxmin : P x = true := (hisMin_iff x).mpr fun y hxy ↦ by
           rw [hx_rk]
           exact S.min'_le (rkD y) (Finset.mem_image.mpr
             ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx.trans hxy⟩, rfl⟩)
         exact ⟨⟨x, hxmin⟩, Quotient.sound hzx.symm⟩⟩)
  dsimp only [checkCfg] at hchk
  rw [hcnt_eq, Nat.beq_refl] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rw [List.all_eq_true] at hchk
  let E_K := EmbeddingScheme.reembed ρ Set.univ
  let stepF : D × Bool → D × Bool := fun q ↦
    if q.2 then (rotF (symF q.1), false) else (invF (symF q.1), true)
  let es : K.Dart × Bool ≃ D × Bool :=
    { toFun := fun q ↦ (eD q.1, q.2)
      invFun := fun q ↦ (eD.symm q.1, q.2)
      left_inv := fun ⟨d, b⟩ ↦ Prod.ext (eD.symm_apply_apply d) rfl
      right_inv := fun ⟨d, b⟩ ↦ Prod.ext (eD.apply_symm_apply d) rfl }
  have hstep_es : ∀ q : K.Dart × Bool, es (E_K.faceStep q) = stepF (es q) := by
    rintro ⟨d, _ | _⟩
    · have hs := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ (ρ.rot⁻¹ d.symm)).mpr
        (Set.mem_univ _)
      change (eD (E_K.faceStep (d, false)).1, (E_K.faceStep (d, false)).2) =
        (invF (symF (eD d)), true)
      rw [E_K.faceStep_apply d false, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_false, hs, hinv, hsym]
      rfl
    · have hs := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ (ρ.rot d.symm)).mpr
        (Set.mem_univ _)
      change (eD (E_K.faceStep (d, true)).1, (E_K.faceStep (d, true)).2) =
        (rotF (symF (eD d)), false)
      rw [E_K.faceStep_apply d true, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_true, hs, hrot, hsym]
      rfl
  have hiter_es : ∀ (k : ℕ) (q : K.Dart × Bool),
      es ((E_K.faceStep^[k]) q) = (stepF^[k]) (es q) := fun k q ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep_es, ih]
  intro r
  set L := E_K.faceWalkLen r
  have hLpos : 0 < L := E_K.faceWalkLen_pos r
  have hL_le : L ≤ 2 * N := by
    have hc : Fintype.card (K.Dart × Bool) = 2 * N := by
      rw [Fintype.card_prod, hcardD, Fintype.card_bool]; ring
    exact hc ▸ Function.minimalPeriod_le_card
  have hper_es : (stepF^[L]) (es r) = es r := by
    rw [← hiter_es L r]
    exact congrArg es (Function.iterate_minimalPeriod (f := E_K.faceStep) (x := r))
  have hmin_es : ∀ j : ℕ, 0 < j → j < L → (stepF^[j]) (es r) ≠ es r := fun j hj0 hjL h ↦ by
    rw [← hiter_es j r, es.injective.eq_iff] at h
    have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := E_K.faceStep) (x := r) hjL hLpos h
    omega
  have hws_eq : walkStates rkD stepF (es r) (2 * N) (stepF (es r)) =
      (List.range L).map fun j ↦ (stepF^[j + 1]) (es r) := by
    have hw := walkStates_eq_map_range rkD hrk_inj stepF (es r) hLpos hper_es hmin_es
      (L - 1) (2 * N) (by omega) (by omega)
    rw [show L - (L - 1) = 1 by omega, Function.iterate_one,
      show L - 1 + 1 = L by omega] at hw
    rw [hw]; apply List.map_congr_left; intro j _; rw [add_comm 1 j]
  have hchk_r : allPairs (pairOk rkD N fstF sndF symF fpF adjB)
      (walkStates rkD stepF (es r) (2 * N) (stepF (es r))) = true := by
    have hd_both := hchk (eD r.1) (hall_mem _)
    simp only [Bool.and_eq_true] at hd_both
    rcases r with ⟨d, _ | _⟩ <;> [exact hd_both.1; exact hd_both.2]
  rw [hws_eq] at hchk_r
  let idx (i : Fin L) : ℕ := if i.1 = 0 then L - 1 else i.1 - 1
  have hidx_lt : ∀ i : Fin L, idx i < L := fun i ↦ by dsimp only [idx]; split_ifs <;> omega
  have hidx_state : ∀ i : Fin L,
      (stepF^[idx i + 1]) (es r) = es (E_K.faceWalkState r i.1) := fun i ↦ by
    change _ = es ((E_K.faceStep ^ i.1) r)
    rw [Perm.coe_pow, hiter_es]
    dsimp only [idx]
    split_ifs with h0
    · rw [h0, Function.iterate_zero_apply, show L - 1 + 1 = L by omega, hper_es]
    · rw [show i.1 - 1 + 1 = i.1 by omega]
  have hpair_decode : ∀ q₁ q₂ : K.Dart × Bool,
      pairOk rkD N fstF sndF symF fpF adjB (es q₁) (es q₂) = true →
        q₁.1.edge ≠ q₂.1.edge ∧
        ((q₁.1.snd ≠ q₂.1.snd ∧ K.Adj q₁.1.snd q₂.1.snd) ∨
         (q₁.1.snd = q₂.1.snd ∧ q₁.2 = q₂.2 ∧ q₁.1 ≠ q₂.1) ∨
         modelCornerFace ρ q₁ ≠ modelCornerFace ρ q₂) := by
    intro q₁ q₂ hp
    change pairOk rkD N fstF sndF symF fpF adjB (eD q₁.1, q₁.2) (eD q₂.1, q₂.2) = true at hp
    dsimp only [pairOk] at hp
    simp only [Bool.and_eq_true] at hp
    obtain ⟨hne_e, habc⟩ := hp
    refine ⟨?_, ?_⟩
    · intro hed
      change s(q₁.1.fst, q₁.1.snd) = s(q₂.1.fst, q₂.1.snd) at hed
      rw [hfst q₁.1, hsnd q₁.1, hfst q₂.1, hsnd q₂.1, Sym2.eq_iff] at hed
      rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [congrArg Fin.val h1, congrArg Fin.val h2] at hne_e; simp at hne_e
      · rw [congrArg Fin.val h1, congrArg Fin.val h2] at hne_e; simp at hne_e
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at habc
      rcases habc with (⟨hv_ne, hv_adj⟩ | ⟨⟨hv_eq, hs_eq⟩, hd_ne⟩) | hface_false
      · refine Or.inl ⟨fun hv ↦ ?_, ?_⟩
        · rw [hsnd q₁.1, hsnd q₂.1] at hv
          rw [congrArg Fin.val hv] at hv_ne; simp at hv_ne
        · rw [hsnd q₁.1, hsnd q₂.1]; exact (hadj _ _).mp hv_adj
      · refine Or.inr (Or.inl ⟨?_, by revert hs_eq; cases q₁.2 <;> cases q₂.2 <;> decide,
          fun hd ↦ ?_⟩)
        · rw [hsnd q₁.1, hsnd q₂.1]; exact Fin.ext (Nat.beq_eq.mp hv_eq)
        · rw [hd] at hd_ne; simp at hd_ne
      · refine Or.inr (Or.inr fun hcf ↦ ?_)
        let cd (q : K.Dart × Bool) : K.Dart := if q.2 then q.1 else q.1.symm
        have hcd_eD : ∀ q : K.Dart × Bool,
            (if q.2 then eD q.1 else symF (eD q.1)) = eD (cd q) := by
          rintro ⟨d, _ | _⟩ <;> [exact (hsym d).symm; rfl]
        have hcd_face : ∀ q : K.Dart × Bool, ρ.faceOf (cd q) = modelCornerFace ρ q := by
          rintro ⟨d, _ | _⟩ <;> rfl
        have hsc : π.SameCycle (eD (cd q₁)) (eD (cd q₂)) := by
          obtain ⟨z, hz⟩ := ρ.faceOf_eq_iff.mp ((hcd_face q₁).trans (hcf.trans (hcd_face q₂).symm))
          refine ⟨z, ?_⟩
          have ha := Equiv.Perm.ext_iff.mp (map_zpow eD.permCongrHom ρ.facePerm z) (eD (cd q₁))
          simp only [π, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply,
            hz] at ha ⊢
          exact ha.symm
        obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
        set p := Function.minimalPeriod π (eD (cd q₁))
        have hp_pos : 0 < p :=
          Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)
        have hp_le : p ≤ N := hcardD_type ▸ Function.minimalPeriod_le_card
        have hr_lt : m % p < N := lt_of_lt_of_le (Nat.mod_lt m hp_pos) hp_le
        have hfp_it : (fpF^[m % p]) (eD (cd q₁)) = eD (cd q₂) := by
          rw [← hπ_iter, show p = Function.minimalPeriod π (eD (cd q₁)) from rfl,
            Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hm]
        have htrue := inOrb_true_of_iterate rkD fpF (eD (cd q₂)) (eD (cd q₁)) hr_lt hfp_it
        rw [hcd_eD q₁, hcd_eD q₂, htrue] at hface_false
        cases hface_false
  have hboth : ∀ i₁ i₂ : Fin L, i₁ ≠ i₂ →
      (E_K.faceWalkState r i₁.1).1.edge ≠ (E_K.faceWalkState r i₂.1).1.edge ∧
      (let r₁ := E_K.faceWalkState r i₁.1
       let r₂ := E_K.faceWalkState r i₂.1
       (r₁.1.snd ≠ r₂.1.snd ∧ K.Adj r₁.1.snd r₂.1.snd) ∨
       (r₁.1.snd = r₂.1.snd ∧ r₁.2 = r₂.2 ∧ r₁.1 ≠ r₂.1) ∨
       modelCornerFace ρ r₁ ≠ modelCornerFace ρ r₂) := by
    intro i₁ i₂ hne
    have hidx_ne : idx i₁ ≠ idx i₂ := by
      dsimp only [idx]
      have hv := Fin.val_ne_of_ne hne
      have h1 := i₁.2; have h2 := i₂.2
      split_ifs <;> omega
    have hlt_ws : ∀ i : Fin L,
        idx i < ((List.range L).map fun j ↦ (stepF^[j + 1]) (es r)).length :=
      fun i ↦ by simp [hidx_lt i]
    rcases lt_trichotomy (idx i₁) (idx i₂) with hlt | heq | hgt
    · have hp := allPairs_getElem hchk_r (hlt_ws i₁) (hlt_ws i₂) hlt
      simp only [List.getElem_map, List.getElem_range, hidx_state] at hp
      exact hpair_decode _ _ hp
    · exact absurd heq hidx_ne
    · have hp := allPairs_getElem hchk_r (hlt_ws i₂) (hlt_ws i₁) hgt
      simp only [List.getElem_map, List.getElem_range, hidx_state] at hp
      obtain ⟨he, habc⟩ := hpair_decode _ _ hp
      refine ⟨he.symm, ?_⟩
      rcases habc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
      · exact Or.inr (Or.inr h1.symm)
  refine ⟨?_, fun i₁ i₂ hne ↦ (hboth i₁ i₂ hne).2⟩
  rw [EmbeddingScheme.isEdgeSimpleFace_def]
  intro i₁ i₂ hed
  by_contra hne
  exact (hboth i₁ i₂ hne).1 hed

private inductive C2 where | d0 | d1
  deriving DecidableEq

private inductive C6 where | d0 | d1 | d2 | d3 | d4 | d5
  deriving DecidableEq

/-- Minimal period of a single-cycle permutation invariant on a nodup list equals its length. -/
lemma perm_minimalPeriod_eq_list_length {D : Type} (f : Perm D)
    {a : D} {L : List D} (hnd : L.Nodup) (ha : a ∈ L)
    (hclosed : ∀ x ∈ L, f x ∈ L) (hsc : ∀ y ∈ L, f.SameCycle a y) :
    Function.minimalPeriod f a = L.length := by
  classical
  let S : Finset D := L.toFinset
  let fS : Perm S :=
    { toFun := fun x ↦ ⟨f x.1, List.mem_toFinset.mpr (hclosed x.1 (List.mem_toFinset.mp x.2))⟩
      invFun := fun x ↦ ⟨f⁻¹ x.1, by
        have hinj : Function.Injective (fun u : S ↦ (⟨f u.1,
            List.mem_toFinset.mpr (hclosed u.1 (List.mem_toFinset.mp u.2))⟩ : S)) :=
          fun u₁ u₂ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h))
        obtain ⟨u, hu⟩ := (Finite.injective_iff_bijective.mp hinj).2 x
        have hyx : f u.1 = x.1 := congrArg Subtype.val hu
        rw [← hyx]
        change f.symm (f u.1) ∈ S
        rw [f.symm_apply_apply]
        exact u.2⟩
      left_inv := fun x ↦ Subtype.ext (f.left_inv x.1)
      right_inv := fun x ↦ Subtype.ext (f.right_inv x.1) }
  have hfS_it : ∀ n : ℕ, ((fS^[n]) ⟨a, List.mem_toFinset.mpr ha⟩).1 = (f^[n]) a := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg f ih
  have hfS_zpow : ∀ (z : ℤ) (u : S), ((fS ^ z) u).1 = (f ^ z) u.1 := by
    intro z
    induction z using Int.induction_on with
    | zero => intro _; rfl
    | succ n ih =>
      intro u
      rw [show (n : ℤ) + 1 = 1 + n by omega, zpow_add, zpow_add, zpow_one, zpow_one,
        Perm.mul_apply, Perm.mul_apply]
      exact congrArg f (ih u)
    | pred n ih =>
      intro u
      rw [show -(n : ℤ) - 1 = -1 + -n by omega, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply]
      exact congrArg (↑f⁻¹) (ih u)
  have hper_eq : Function.minimalPeriod f a =
      Function.minimalPeriod fS ⟨a, List.mem_toFinset.mpr ha⟩ := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, Subtype.ext_iff, hfS_it]
  rw [hper_eq]
  set aS : S := ⟨a, List.mem_toFinset.mpr ha⟩
  set p := Function.minimalPeriod fS aS
  have hp_pos : 0 < p :=
    Function.minimalPeriod_pos_of_mem_periodicPts (fS.injective.mem_periodicPts aS)
  have hcardS : Fintype.card S = L.length := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup hnd]
  have hp_le : p ≤ L.length := hcardS ▸ Function.minimalPeriod_le_card
  refine le_antisymm hp_le ?_
  rw [← hcardS, ← Fintype.card_fin p]
  refine Fintype.card_le_of_surjective
    (fun i : Fin p ↦ (fS^[i.1]) aS) fun y ↦ ?_
  obtain ⟨z, hz⟩ := hsc y.1 (List.mem_toFinset.mp y.2)
  have hscS : fS.SameCycle aS y := ⟨z, Subtype.ext ((hfS_zpow z aS).trans hz)⟩
  obtain ⟨m, hm⟩ := hscS.exists_nat_pow_eq
  refine ⟨⟨m % p, Nat.mod_lt m hp_pos⟩, ?_⟩
  dsimp only [p]
  rw [Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hm]

/-- Any transitive permutation on a 3-element nodup list is one of the 2 cyclic 3-cycles. -/
lemma exists_three_cycle_order {D : Type} (f : Perm D)
    {d₀ d₁ d₂ : D} (hnd : [d₀, d₁, d₂].Nodup)
    (hclosed : ∀ x ∈ [d₀, d₁, d₂], f x ∈ [d₀, d₁, d₂])
    (hsc : ∀ y ∈ [d₀, d₁, d₂], f.SameCycle d₀ y) :
    (f d₀ = d₁ ∧ f d₁ = d₂ ∧ f d₂ = d₀) ∨ (f d₀ = d₂ ∧ f d₂ = d₁ ∧ f d₁ = d₀) := by
  have hp3 : Function.minimalPeriod f d₀ = 3 :=
    perm_minimalPeriod_eq_list_length f hnd (by simp) hclosed hsc
  have hper : f (f (f d₀)) = d₀ := by
    change (f^[3]) d₀ = d₀; rw [← hp3]; exact Function.iterate_minimalPeriod
  have hinj_it : ∀ i j : ℕ, i < 3 → j < 3 → (f^[i]) d₀ = (f^[j]) d₀ → i = j :=
    fun i j hi hj h ↦ Function.iterate_injOn_Iio_minimalPeriod (hp3 ▸ hi) (hp3 ▸ hj) h
  have hne1 : f d₀ ≠ d₀ := fun h ↦ by have := hinj_it 1 0 (by decide) (by decide) h; omega
  have hne2 : f (f d₀) ≠ d₀ := fun h ↦ by have := hinj_it 2 0 (by decide) (by decide) h; omega
  have hne12 : f (f d₀) ≠ f d₀ := f.injective.ne hne1
  have hm1 := hclosed d₀ (by simp)
  have hm2 := hclosed (f d₀) hm1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
  rcases hm1 with h | h | h
  · exact absurd h hne1
  · left
    rcases hm2 with g | g | g
    · exact absurd g hne2
    · exact absurd (g.trans h.symm) hne12
    · rw [h] at g hper; rw [g] at hper; exact ⟨h, g, hper⟩
  · right
    rcases hm2 with g | g | g
    · exact absurd g hne2
    · rw [h] at g hper; rw [g] at hper; exact ⟨h, g, hper⟩
    · exact absurd (g.trans h.symm) hne12

private lemma exists_four_cycle_order {D : Type} (f : Perm D)
    {d₀ d₁ d₂ d₃ : D} (hnd : [d₀, d₁, d₂, d₃].Nodup)
    (hclosed : ∀ x ∈ [d₀, d₁, d₂, d₃], f x ∈ [d₀, d₁, d₂, d₃])
    (hsc : ∀ y ∈ [d₀, d₁, d₂, d₃], f.SameCycle d₀ y) :
    (f d₀ = d₁ ∧ f d₁ = d₂ ∧ f d₂ = d₃ ∧ f d₃ = d₀) ∨
    (f d₀ = d₁ ∧ f d₁ = d₃ ∧ f d₃ = d₂ ∧ f d₂ = d₀) ∨
    (f d₀ = d₂ ∧ f d₂ = d₁ ∧ f d₁ = d₃ ∧ f d₃ = d₀) ∨
    (f d₀ = d₂ ∧ f d₂ = d₃ ∧ f d₃ = d₁ ∧ f d₁ = d₀) ∨
    (f d₀ = d₃ ∧ f d₃ = d₁ ∧ f d₁ = d₂ ∧ f d₂ = d₀) ∨
    (f d₀ = d₃ ∧ f d₃ = d₂ ∧ f d₂ = d₁ ∧ f d₁ = d₀) := by
  have hp4 := perm_minimalPeriod_eq_list_length f hnd (by simp) hclosed hsc
  have hp4' : Function.minimalPeriod f d₀ = 4 := hp4
  have hper : f (f (f (f d₀))) = d₀ := by
    change (f^[4]) d₀ = d₀; rw [← hp4']; exact Function.iterate_minimalPeriod
  have hinj_it : ∀ i j : ℕ, i < 4 → j < 4 → (f^[i]) d₀ = (f^[j]) d₀ → i = j :=
    fun i j hi hj h ↦ Function.iterate_injOn_Iio_minimalPeriod (hp4' ▸ hi) (hp4' ▸ hj) h
  set x₁ := f d₀; set x₂ := f x₁; set x₃ := f x₂
  have hx10 : x₁ ≠ d₀ := fun h ↦ by have := hinj_it 1 0 (by decide) (by decide) h; omega
  have hx20 : x₂ ≠ d₀ := fun h ↦ by have := hinj_it 2 0 (by decide) (by decide) h; omega
  have hx30 : x₃ ≠ d₀ := fun h ↦ by have := hinj_it 3 0 (by decide) (by decide) h; omega
  have hx21 : x₂ ≠ x₁ := fun h ↦ by have := hinj_it 2 1 (by decide) (by decide) h; omega
  have hx31 : x₃ ≠ x₁ := fun h ↦ by have := hinj_it 3 1 (by decide) (by decide) h; omega
  have hx32 : x₃ ≠ x₂ := fun h ↦ by have := hinj_it 3 2 (by decide) (by decide) h; omega
  have hm1 : x₁ ∈ [d₀, d₁, d₂, d₃] := hclosed d₀ (by simp)
  have hm2 : x₂ ∈ [d₀, d₁, d₂, d₃] := hclosed x₁ hm1
  have hm3 : x₃ ∈ [d₀, d₁, d₂, d₃] := hclosed x₂ hm2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2 hm3
  rcases hm1 with h1 | h1 | h1 | h1
  · exact absurd h1 hx10
  · rcases hm2 with h2 | h2 | h2 | h2
    · exact absurd h2 hx20
    · exact absurd (h2.trans h1.symm) hx21
    · rcases hm3 with h3 | h3 | h3 | h3
      · exact absurd h3 hx30
      · exact absurd (h3.trans h1.symm) hx31
      · exact absurd (h3.trans h2.symm) hx32
      · exact Or.inl ⟨h1, h1 ▸ h2, h2 ▸ h3, h3 ▸ hper⟩
    · rcases hm3 with h3 | h3 | h3 | h3
      · exact absurd h3 hx30
      · exact absurd (h3.trans h1.symm) hx31
      · exact Or.inr (Or.inl ⟨h1, h1 ▸ h2, h2 ▸ h3, h3 ▸ hper⟩)
      · exact absurd (h3.trans h2.symm) hx32
  · rcases hm2 with h2 | h2 | h2 | h2
    · exact absurd h2 hx20
    · rcases hm3 with h3 | h3 | h3 | h3
      · exact absurd h3 hx30
      · exact absurd (h3.trans h2.symm) hx32
      · exact absurd (h3.trans h1.symm) hx31
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h1 ▸ h2, h2 ▸ h3, h3 ▸ hper⟩))
    · exact absurd (h2.trans h1.symm) hx21
    · rcases hm3 with h3 | h3 | h3 | h3
      · exact absurd h3 hx30
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h1 ▸ h2, h2 ▸ h3, h3 ▸ hper⟩)))
      · exact absurd (h3.trans h1.symm) hx31
      · exact absurd (h3.trans h2.symm) hx32
  · rcases hm2 with h2 | h2 | h2 | h2
    · exact absurd h2 hx20
    · rcases hm3 with h3 | h3 | h3 | h3
      · exact absurd h3 hx30
      · exact absurd (h3.trans h2.symm) hx32
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h1 ▸ h2, h2 ▸ h3, h3 ▸ hper⟩))))
      · exact absurd (h3.trans h1.symm) hx31
    · rcases hm3 with h3 | h3 | h3 | h3
      · exact absurd h3 hx30
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h1 ▸ h2, h2 ▸ h3, h3 ▸ hper⟩))))
      · exact absurd (h3.trans h2.symm) hx32
      · exact absurd (h3.trans h1.symm) hx31
    · exact absurd (h2.trans h1.symm) hx21

/-! ### 4. $A_6$ Strongness -/

private inductive D20 where
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9 | d10 | d11 | d12 | d13 | d14 | d15 | d16
  | d17 | d18 | d19
  deriving DecidableEq
private def rkD20 : D20 → ℕ
  | .d0 => 0 | .d1 => 1 | .d2 => 2 | .d3 => 3 | .d4 => 4 | .d5 => 5 | .d6 => 6 | .d7 => 7
  | .d8 => 8 | .d9 => 9 | .d10 => 10 | .d11 => 11 | .d12 => 12 | .d13 => 13 | .d14 => 14
  | .d15 => 15 | .d16 => 16 | .d17 => 17 | .d18 => 18 | .d19 => 19
private def fstA6 : D20 → Fin 6
  | .d0 => 0 | .d1 => 0 | .d2 => 0 | .d3 => 1 | .d4 => 1 | .d5 => 1 | .d6 => 2 | .d7 => 2
  | .d8 => 2 | .d9 => 2 | .d10 => 3 | .d11 => 3 | .d12 => 3 | .d13 => 3 | .d14 => 4 | .d15 => 4
  | .d16 => 4 | .d17 => 5 | .d18 => 5 | .d19 => 5
private def sndA6 : D20 → Fin 6
  | .d0 => 1 | .d1 => 2 | .d2 => 3 | .d3 => 0 | .d4 => 2 | .d5 => 3 | .d6 => 0 | .d7 => 1
  | .d8 => 4 | .d9 => 5 | .d10 => 0 | .d11 => 1 | .d12 => 4 | .d13 => 5 | .d14 => 2 | .d15 => 3
  | .d16 => 5 | .d17 => 2 | .d18 => 3 | .d19 => 4
private def symA6 : D20 → D20
  | .d0 => .d3 | .d1 => .d6 | .d2 => .d10 | .d3 => .d0 | .d4 => .d7 | .d5 => .d11 | .d6 => .d1
  | .d7 => .d4 | .d8 => .d14 | .d9 => .d17 | .d10 => .d2 | .d11 => .d5 | .d12 => .d15
  | .d13 => .d18 | .d14 => .d8 | .d15 => .d12 | .d16 => .d19 | .d17 => .d9 | .d18 => .d13
  | .d19 => .d16
private def prodToD20 : Fin 6 → Fin 6 → D20
  | 0, 1 => .d0 | 0, 2 => .d1 | 0, 3 => .d2 | 1, 0 => .d3 | 1, 2 => .d4 | 1, 3 => .d5
  | 2, 0 => .d6 | 2, 1 => .d7 | 2, 4 => .d8 | 2, 5 => .d9 | 3, 0 => .d10 | 3, 1 => .d11
  | 3, 4 => .d12 | 3, 5 => .d13 | 4, 2 => .d14 | 4, 3 => .d15 | 4, 5 => .d16 | 5, 2 => .d17
  | 5, 3 => .d18 | 5, 4 => .d19 | _, _ => .d0
private def allD20 : List D20 :=
  [
  .d0, .d1, .d2, .d3, .d4, .d5, .d6, .d7, .d8, .d9, .d10, .d11, .d12, .d13, .d14, .d15, .d16,
  .d17, .d18, .d19]
private def rotA6_v0 : C2 → D20 → D20
  | .d0, .d0 => .d1 | .d0, .d1 => .d2 | .d0, .d2 => .d0 | .d1, .d0 => .d2 | .d1, .d2 => .d1
  | .d1, .d1 => .d0 | _, d => d
private def invA6_v0 : C2 → D20 → D20
  | .d0, .d0 => .d2 | .d0, .d1 => .d0 | .d0, .d2 => .d1 | .d1, .d0 => .d1 | .d1, .d2 => .d0
  | .d1, .d1 => .d2 | _, d => d
private def rotA6_v1 : C2 → D20 → D20
  | .d0, .d3 => .d4 | .d0, .d4 => .d5 | .d0, .d5 => .d3 | .d1, .d3 => .d5 | .d1, .d5 => .d4
  | .d1, .d4 => .d3 | _, d => d
private def invA6_v1 : C2 → D20 → D20
  | .d0, .d3 => .d5 | .d0, .d4 => .d3 | .d0, .d5 => .d4 | .d1, .d3 => .d4 | .d1, .d5 => .d3
  | .d1, .d4 => .d5 | _, d => d
private def rotA6_v4 : C2 → D20 → D20
  | .d0, .d14 => .d15 | .d0, .d15 => .d16 | .d0, .d16 => .d14 | .d1, .d14 => .d16
  | .d1, .d16 => .d15 | .d1, .d15 => .d14 | _, d => d
private def invA6_v4 : C2 → D20 → D20
  | .d0, .d14 => .d16 | .d0, .d15 => .d14 | .d0, .d16 => .d15 | .d1, .d14 => .d15
  | .d1, .d16 => .d14 | .d1, .d15 => .d16 | _, d => d
private def rotA6_v5 : C2 → D20 → D20
  | .d0, .d17 => .d18 | .d0, .d18 => .d19 | .d0, .d19 => .d17 | .d1, .d17 => .d19
  | .d1, .d19 => .d18 | .d1, .d18 => .d17 | _, d => d
private def invA6_v5 : C2 → D20 → D20
  | .d0, .d17 => .d19 | .d0, .d18 => .d17 | .d0, .d19 => .d18 | .d1, .d17 => .d18
  | .d1, .d19 => .d17 | .d1, .d18 => .d19 | _, d => d
private def rotA6_v2 : C6 → D20 → D20
  | .d0, .d6 => .d7 | .d0, .d7 => .d8 | .d0, .d8 => .d9 | .d0, .d9 => .d6 | .d1, .d6 => .d7
  | .d1, .d7 => .d9 | .d1, .d9 => .d8 | .d1, .d8 => .d6 | .d2, .d6 => .d8 | .d2, .d8 => .d7
  | .d2, .d7 => .d9 | .d2, .d9 => .d6 | .d3, .d6 => .d8 | .d3, .d8 => .d9 | .d3, .d9 => .d7
  | .d3, .d7 => .d6 | .d4, .d6 => .d9 | .d4, .d9 => .d7 | .d4, .d7 => .d8 | .d4, .d8 => .d6
  | .d5, .d6 => .d9 | .d5, .d9 => .d8 | .d5, .d8 => .d7 | .d5, .d7 => .d6 | _, d => d
private def invA6_v2 : C6 → D20 → D20
  | .d0, .d6 => .d9 | .d0, .d7 => .d6 | .d0, .d8 => .d7 | .d0, .d9 => .d8 | .d1, .d6 => .d8
  | .d1, .d7 => .d6 | .d1, .d9 => .d7 | .d1, .d8 => .d9 | .d2, .d6 => .d9 | .d2, .d8 => .d6
  | .d2, .d7 => .d8 | .d2, .d9 => .d7 | .d3, .d6 => .d7 | .d3, .d8 => .d6 | .d3, .d9 => .d8
  | .d3, .d7 => .d9 | .d4, .d6 => .d8 | .d4, .d9 => .d6 | .d4, .d7 => .d9 | .d4, .d8 => .d7
  | .d5, .d6 => .d7 | .d5, .d9 => .d6 | .d5, .d8 => .d9 | .d5, .d7 => .d8 | _, d => d
private def rotA6_v3 : C6 → D20 → D20
  | .d0, .d10 => .d11 | .d0, .d11 => .d12 | .d0, .d12 => .d13 | .d0, .d13 => .d10
  | .d1, .d10 => .d11 | .d1, .d11 => .d13 | .d1, .d13 => .d12 | .d1, .d12 => .d10
  | .d2, .d10 => .d12 | .d2, .d12 => .d11 | .d2, .d11 => .d13 | .d2, .d13 => .d10
  | .d3, .d10 => .d12 | .d3, .d12 => .d13 | .d3, .d13 => .d11 | .d3, .d11 => .d10
  | .d4, .d10 => .d13 | .d4, .d13 => .d11 | .d4, .d11 => .d12 | .d4, .d12 => .d10
  | .d5, .d10 => .d13 | .d5, .d13 => .d12 | .d5, .d12 => .d11 | .d5, .d11 => .d10 | _, d => d
private def invA6_v3 : C6 → D20 → D20
  | .d0, .d10 => .d13 | .d0, .d11 => .d10 | .d0, .d12 => .d11 | .d0, .d13 => .d12
  | .d1, .d10 => .d12 | .d1, .d11 => .d10 | .d1, .d13 => .d11 | .d1, .d12 => .d13
  | .d2, .d10 => .d13 | .d2, .d12 => .d10 | .d2, .d11 => .d12 | .d2, .d13 => .d11
  | .d3, .d10 => .d11 | .d3, .d12 => .d10 | .d3, .d13 => .d12 | .d3, .d11 => .d13
  | .d4, .d10 => .d12 | .d4, .d13 => .d10 | .d4, .d11 => .d13 | .d4, .d12 => .d11
  | .d5, .d10 => .d11 | .d5, .d13 => .d10 | .d5, .d12 => .d13 | .d5, .d11 => .d12 | _, d => d

private def adjBA6 (u v : Fin 6) : Bool := decide (kleinA6.Adj u v)

private def rotA6 (x0 x1 x4 x5 : C2) (x2 x3 : C6) (d : D20) : D20 :=
  match fstA6 d with
  | 0 => rotA6_v0 x0 d | 1 => rotA6_v1 x1 d | 2 => rotA6_v2 x2 d
  | 3 => rotA6_v3 x3 d | 4 => rotA6_v4 x4 d | 5 => rotA6_v5 x5 d

private def invA6 (x0 x1 x4 x5 : C2) (x2 x3 : C6) (d : D20) : D20 :=
  match fstA6 d with
  | 0 => invA6_v0 x0 d | 1 => invA6_v1 x1 d | 2 => invA6_v2 x2 d
  | 3 => invA6_v3 x3 d | 4 => invA6_v4 x4 d | 5 => invA6_v5 x5 d

private def batchA6 (x0 : C2) (x2 : C6) : Bool :=
  [C2.d0, C2.d1].all fun x1 ↦ [C2.d0, C2.d1].all fun x4 ↦ [C2.d0, C2.d1].all fun x5 ↦
    [C6.d0, C6.d1, C6.d2, C6.d3, C6.d4, C6.d5].all fun x3 ↦
      checkCfg rkD20 allD20 20 fstA6 sndA6 symA6 adjBA6 6
        (rotA6 x0 x1 x4 x5 x2 x3) (invA6 x0 x1 x4 x5 x2 x3)
private lemma batchA6_0_0 : batchA6 .d0 .d0 = true := rfl
private lemma batchA6_0_1 : batchA6 .d0 .d1 = true := rfl
private lemma batchA6_0_2 : batchA6 .d0 .d2 = true := rfl
private lemma batchA6_0_3 : batchA6 .d0 .d3 = true := rfl
private lemma batchA6_0_4 : batchA6 .d0 .d4 = true := rfl
private lemma batchA6_0_5 : batchA6 .d0 .d5 = true := rfl
private lemma batchA6_1_0 : batchA6 .d1 .d0 = true := rfl
private lemma batchA6_1_1 : batchA6 .d1 .d1 = true := rfl
private lemma batchA6_1_2 : batchA6 .d1 .d2 = true := rfl
private lemma batchA6_1_3 : batchA6 .d1 .d3 = true := rfl
private lemma batchA6_1_4 : batchA6 .d1 .d4 = true := rfl
private lemma batchA6_1_5 : batchA6 .d1 .d5 = true := rfl

private lemma checkCfg_a6_all (x0 x1 x4 x5 : C2) (x2 x3 : C6) :
    checkCfg rkD20 allD20 20 fstA6 sndA6 symA6 adjBA6 6
      (rotA6 x0 x1 x4 x5 x2 x3) (invA6 x0 x1 x4 x5 x2 x3) = true := by
  have hb : batchA6 x0 x2 = true := by
    cases x0 <;> cases x2
    · exact batchA6_0_0
    · exact batchA6_0_1
    · exact batchA6_0_2
    · exact batchA6_0_3
    · exact batchA6_0_4
    · exact batchA6_0_5
    · exact batchA6_1_0
    · exact batchA6_1_1
    · exact batchA6_1_2
    · exact batchA6_1_3
    · exact batchA6_1_4
    · exact batchA6_1_5
  dsimp only [batchA6] at hb
  rw [List.all_eq_true] at hb
  have h1 := hb x1 (by cases x1 <;> simp); rw [List.all_eq_true] at h1
  have h4 := h1 x4 (by cases x4 <;> simp); rw [List.all_eq_true] at h4
  have h5 := h4 x5 (by cases x5 <;> simp); rw [List.all_eq_true] at h5
  exact h5 x3 (by cases x3 <;> simp)

private lemma d20_adj (x : D20) : kleinA6.Adj (fstA6 x) (sndA6 x) := by
  cases x <;> decide

private lemma d20_prod_inv : ∀ u v : Fin 6, kleinA6.Adj u v →
    fstA6 (prodToD20 u v) = u ∧ sndA6 (prodToD20 u v) = v := by
  decide

private lemma prodToD20_inv (x : D20) : prodToD20 (fstA6 x) (sndA6 x) = x := by
  cases x <;> rfl

private def dartEquivA6 : kleinA6.Dart ≃ D20 where
  toFun d := prodToD20 d.fst d.snd
  invFun x := ⟨(fstA6 x, sndA6 x), d20_adj x⟩
  left_inv d := Dart.ext _ _ (Prod.ext (d20_prod_inv d.fst d.snd d.adj).1
    (d20_prod_inv d.fst d.snd d.adj).2)
  right_inv := prodToD20_inv

private lemma rkD20_inj (x y : D20) (h : rkD20 x = rkD20 y) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

private lemma allD20_nodup : allD20.Nodup := by decide

private lemma allD20_mem (x : D20) : x ∈ allD20 := by cases x <;> simp [allD20]

private lemma invA6_left (x0 x1 x4 x5 : C2) (x2 x3 : C6) (d : D20) :
    invA6 x0 x1 x4 x5 x2 x3 (rotA6 x0 x1 x4 x5 x2 x3 d) = d := by
  cases d <;> [cases x0; cases x0; cases x0; cases x1; cases x1; cases x1;
    cases x2; cases x2; cases x2; cases x2;
    cases x3; cases x3; cases x3; cases x3;
    cases x4; cases x4; cases x4; cases x5; cases x5; cases x5] <;> rfl

/-- `kleinA6` satisfies `IsStrongSphericalTarget`. -/
theorem isStrongSphericalTarget_kleinA6 : IsStrongSphericalTarget kleinA6 := by
  have hconn : kleinA6.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hr0 : ∀ w : Fin 6, kleinA6.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact Reachable.refl 0
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : kleinA6.Adj 0 2)).trans (Adj.reachable (by decide))
      · exact (Adj.reachable (by decide : kleinA6.Adj 0 2)).trans (Adj.reachable (by decide))
    exact (hr0 u).symm.trans (hr0 v)
  have hcardE : Nat.card kleinA6.edgeSet = 10 := by
    rw [Nat.card_eq_fintype_card, ← kleinA6.edgeFinset_card]; decide
  have hcardD : Fintype.card kleinA6.Dart = 20 := by
    have h2 := RotationMap.two_mul_card_edgeSet_eq_card_dart kleinA6
    rw [← Nat.card_eq_fintype_card]; omega
  have hfst : ∀ d : kleinA6.Dart, d.fst = fstA6 (dartEquivA6 d) :=
    fun d ↦ (d20_prod_inv d.fst d.snd d.adj).1.symm
  have hsnd : ∀ d : kleinA6.Dart, d.snd = sndA6 (dartEquivA6 d) :=
    fun d ↦ (d20_prod_inv d.fst d.snd d.adj).2.symm
  have hsym : ∀ d : kleinA6.Dart, dartEquivA6 d.symm = symA6 (dartEquivA6 d) := fun d ↦ by
    obtain ⟨x, rfl⟩ := dartEquivA6.symm.surjective d
    rw [dartEquivA6.apply_symm_apply]
    cases x <;> rfl
  have _ : Nonempty kleinA6.Dart := ⟨⟨(0, 1), by decide⟩⟩
  intro ρ hρ
  let f : Perm D20 := dartEquivA6.permCongr ρ.rot
  have hf_fst : ∀ x : D20, fstA6 (f x) = fstA6 x := fun x ↦ by
    change fstA6 (dartEquivA6 (ρ.rot (dartEquivA6.symm x))) = _
    rw [← hfst, ρ.fst_rot]; rfl
  have hf_sc : ∀ x y : D20, fstA6 x = fstA6 y → f.SameCycle x y := fun x y hxy ↦ by
    obtain ⟨z, hz⟩ := ρ.sameCycle_rot (show (dartEquivA6.symm x).fst = (dartEquivA6.symm y).fst
      from hxy)
    refine ⟨z, ?_⟩
    have hm := Equiv.Perm.ext_iff.mp (map_zpow dartEquivA6.permCongrHom ρ.rot z) x
    simp only [f, Equiv.permCongrHom_coe, Equiv.permCongr_apply, hz,
      dartEquivA6.apply_symm_apply] at hm ⊢
    exact hm.symm
  have hlist_fst : ∀ (u : Fin 6) (L : List D20),
      (∀ z : D20, z ∈ L ↔ fstA6 z = u) →
      (∀ x ∈ L, f x ∈ L) ∧ (∀ x ∈ L, ∀ y ∈ L, f.SameCycle x y) := fun u L hL ↦
    ⟨fun x hx ↦ (hL _).mpr ((hf_fst x).trans ((hL x).mp hx)),
     fun x hx y hy ↦ hf_sc x y (((hL x).mp hx).trans ((hL y).mp hy).symm)⟩
  have hv0 : ∃ c : C2, ∀ x ∈ [D20.d0, .d1, .d2], f x = rotA6_v0 c x := by
    have hmem : ∀ z : D20, z ∈ [D20.d0, .d1, .d2] ↔ fstA6 z = 0 := fun z ↦ by cases z <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 0 [D20.d0, .d1, .d2] hmem
    rcases exists_three_cycle_order f (by decide) hcl (hsc .d0 (by simp)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h2; exact h1]
  obtain ⟨x0, hx0⟩ := hv0
  have hv1 : ∃ c : C2, ∀ x ∈ [D20.d3, .d4, .d5], f x = rotA6_v1 c x := by
    have hmem : ∀ z : D20, z ∈ [D20.d3, .d4, .d5] ↔ fstA6 z = 1 := fun z ↦ by cases z <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 1 [D20.d3, .d4, .d5] hmem
    rcases exists_three_cycle_order f (by decide) hcl (hsc .d3 (by simp)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h2; exact h1]
  obtain ⟨x1, hx1⟩ := hv1
  have hv4 : ∃ c : C2, ∀ x ∈ [D20.d14, .d15, .d16], f x = rotA6_v4 c x := by
    have hmem : ∀ z : D20, z ∈ [D20.d14, .d15, .d16] ↔ fstA6 z = 4 := fun z ↦ by cases z <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 4 [D20.d14, .d15, .d16] hmem
    rcases exists_three_cycle_order f (by decide) hcl (hsc .d14 (by simp)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h2; exact h1]
  obtain ⟨x4, hx4⟩ := hv4
  have hv5 : ∃ c : C2, ∀ x ∈ [D20.d17, .d18, .d19], f x = rotA6_v5 c x := by
    have hmem : ∀ z : D20, z ∈ [D20.d17, .d18, .d19] ↔ fstA6 z = 5 := fun z ↦ by cases z <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 5 [D20.d17, .d18, .d19] hmem
    rcases exists_three_cycle_order f (by decide) hcl (hsc .d17 (by simp)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h2; exact h1]
  obtain ⟨x5, hx5⟩ := hv5
  have hv2 : ∃ c : C6, ∀ x ∈ [D20.d6, .d7, .d8, .d9], f x = rotA6_v2 c x := by
    have hmem : ∀ z : D20, z ∈ [D20.d6, .d7, .d8, .d9] ↔ fstA6 z = 2 :=
      fun z ↦ by cases z <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 2 [D20.d6, .d7, .d8, .d9] hmem
    rcases exists_four_cycle_order f (by decide) hcl (hsc .d6 (by simp)) with
        ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h1; exact h2; exact h3]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h1; exact h3; exact h2]
    · refine ⟨.d2, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h2; exact h1; exact h3]
    · refine ⟨.d3, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h3; exact h1; exact h2]
    · refine ⟨.d4, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h2; exact h3; exact h1]
    · refine ⟨.d5, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h3; exact h2; exact h1]
  obtain ⟨x2, hx2⟩ := hv2
  have hv3 : ∃ c : C6, ∀ x ∈ [D20.d10, .d11, .d12, .d13], f x = rotA6_v3 c x := by
    have hmem : ∀ z : D20, z ∈ [D20.d10, .d11, .d12, .d13] ↔ fstA6 z = 3 :=
      fun z ↦ by cases z <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 3 [D20.d10, .d11, .d12, .d13] hmem
    rcases exists_four_cycle_order f (by decide) hcl (hsc .d10 (by simp)) with
        ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h1; exact h2; exact h3]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h1; exact h3; exact h2]
    · refine ⟨.d2, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h2; exact h1; exact h3]
    · refine ⟨.d3, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h3; exact h1; exact h2]
    · refine ⟨.d4, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h2; exact h3; exact h1]
    · refine ⟨.d5, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact h0; exact h3; exact h2; exact h1]
  obtain ⟨x3, hx3⟩ := hv3
  have hf_eq : ∀ z : D20, f z = rotA6 x0 x1 x4 x5 x2 x3 z := fun z ↦ by
    cases z
    · exact hx0 _ (by simp)
    · exact hx0 _ (by simp)
    · exact hx0 _ (by simp)
    · exact hx1 _ (by simp)
    · exact hx1 _ (by simp)
    · exact hx1 _ (by simp)
    · exact hx2 _ (by simp)
    · exact hx2 _ (by simp)
    · exact hx2 _ (by simp)
    · exact hx2 _ (by simp)
    · exact hx3 _ (by simp)
    · exact hx3 _ (by simp)
    · exact hx3 _ (by simp)
    · exact hx3 _ (by simp)
    · exact hx4 _ (by simp)
    · exact hx4 _ (by simp)
    · exact hx4 _ (by simp)
    · exact hx5 _ (by simp)
    · exact hx5 _ (by simp)
    · exact hx5 _ (by simp)
  have hrot : ∀ d : kleinA6.Dart, dartEquivA6 (ρ.rot d) = rotA6 x0 x1 x4 x5 x2 x3 (dartEquivA6 d) :=
    fun d ↦ by
      rw [← hf_eq (dartEquivA6 d)]
      change _ = dartEquivA6 (ρ.rot (dartEquivA6.symm (dartEquivA6 d)))
      rw [dartEquivA6.symm_apply_apply]
  have hinv : ∀ d : kleinA6.Dart,
      dartEquivA6 (ρ.rot⁻¹ d) = invA6 x0 x1 x4 x5 x2 x3 (dartEquivA6 d) := fun d ↦ by
    have h1 := hrot (ρ.rot⁻¹ d)
    rw [show ρ.rot (ρ.rot⁻¹ d) = d from ρ.rot.right_inv d] at h1
    have h2 := congrArg (invA6 x0 x1 x4 x5 x2 x3) h1
    rw [invA6_left] at h2
    exact h2.symm
  exact strongTarget_of_checkCfg hconn kleinA6_no_isolated hcardE hcardD (by decide)
    rkD20 rkD20_inj allD20 allD20_nodup allD20_mem dartEquivA6
    fstA6 sndA6 symA6 adjBA6 hfst hsnd hsym (fun _ _ ↦ decide_eq_true_iff) ρ hρ
    (rotA6 x0 x1 x4 x5 x2 x3) (invA6 x0 x1 x4 x5 x2 x3) hrot hinv
    (checkCfg_a6_all x0 x1 x4 x5 x2 x3)

/-- If `twistedSubgraph hM h3 T` is isomorphic to $A_6$, then `EmbeddingScheme.reembed M T` is
strong. -/
theorem isStrong_reembed_of_kleinA6 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g kleinA6)) :
    (EmbeddingScheme.reembed M T).IsStrong :=
  isStrong_reembed_of_isStrongSphericalTarget hM h3 hcubic T hIso isStrongSphericalTarget_kleinA6

end Papers.arxiv_2407_17972
