module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Vernitski, "Gauss diagrams as cubic
   graphs: The choice of the Hamiltonian cycle matters", arXiv:2407.09144,
   https://arxiv.org/abs/2407.09144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09144.Interlacement
import Mathlib.Tactic.FinCases

/-!
# Minimality of the 10-Vertex Examples

This module formalizes Vernitski's minimality statement from Section 1 of *Gauss diagrams as cubic
graphs: The choice of the Hamiltonian cycle matters* (`arXiv:2407.09144`): every Gauss diagram
`(G, H)` on fewer than `10` vertices has either `6` vertices (unique chord matching
`trefoilMatching`, corresponding to the trefoil curve $3_1$) or `8` vertices (unique chord matching
up to a single cyclic shift `figureEightMatching`, corresponding to the figure-eight curve $4_1$).

Consequently, on every cubic bipartite Hamiltonian graph with fewer than `10` vertices:
* every Hamiltonian cycle produces a planar-realizable Gauss diagram;
* any two Hamiltonian cycles induce dihedral-equivalent chord matchings with isomorphic
  interlacement graphs.

This proves that the `10`-vertex `5`-Möbius ladder examples in Sections 2 and 3 are strictly
minimal in size.

## Main declarations

* `trefoilMatching` and `figureEightMatching`: the canonical chord matchings on `Fin 6` and
  `Fin 8`.
* `isRealizableMatching_trefoilMatching` and `isRealizableMatching_figureEightMatching`: planar
  realizability of the trefoil and figure-eight chord matchings.
* `chordMatching_eq_trefoilMatching` and `chordMatching_eq_figureEightMatching_or_rot`: complete
  classification of chord matchings of cubic bipartite Hamiltonian graphs on `6` and `8` vertices.
* `isRealizable_of_card_lt_ten`: every Gauss diagram with `< 10` vertices is planar realizable.
* `isDihedralEquiv_chordMatching_of_card_lt_ten` and `interlaceGraphEquiv_of_card_lt_ten`: any two
  Hamiltonian cycles in a cubic bipartite graph with `< 10` vertices yield dihedral-equivalent chord
  matchings and isomorphic interlacement graphs.

## Source correspondence

* Section 1 (`sec:intro`): minimality claim ("These examples are minimal in size") for the
  `10`-vertex examples in Sections 2 and 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_09144

open Equiv Equiv.Perm TauCeti

section CanonicalMatchings

private def trefoilFn (i : Fin 6) : Fin 6 :=
  ⟨(i.val + 3) % 6, Nat.mod_lt _ (by omega)⟩

private theorem trefoilFn_involutive : Function.Involutive trefoilFn := by
  intro i
  fin_cases i <;> decide

private theorem trefoilFn_ne (i : Fin 6) : trefoilFn i ≠ i := by
  fin_cases i <;> decide

/-- The unique chord matching of a `6`-vertex cubic bipartite Hamiltonian graph (the trefoil curve
`3_1`), pairing `0 ↔ 3`, `1 ↔ 4`, and `2 ↔ 5`. -/
def trefoilMatching : PerfectMatching (Fin 6) :=
  PerfectMatching.ofInvolutive trefoilFn_involutive trefoilFn_ne

/-- Formula for `trefoilMatching.val` on `Fin 6`. -/
@[simp]
theorem trefoilMatching_val_apply (i : Fin 6) :
    trefoilMatching.val i = ⟨(i.val + 3) % 6, Nat.mod_lt _ (by omega)⟩ := by
  rw [trefoilMatching, PerfectMatching.ofInvolutive_apply]
  rfl

private def figureEightFn : Fin 8 → Fin 8 := ![3, 6, 5, 0, 7, 2, 1, 4]

private theorem figureEightFn_involutive : Function.Involutive figureEightFn := by
  intro i
  fin_cases i <;> decide

private theorem figureEightFn_ne (i : Fin 8) : figureEightFn i ≠ i := by
  fin_cases i <;> decide

/-- The canonical chord matching of an `8`-vertex cubic bipartite Hamiltonian graph (the
figure-eight curve `4_1`), pairing `0 ↔ 3`, `1 ↔ 6`, `2 ↔ 5`, and `4 ↔ 7`. -/
def figureEightMatching : PerfectMatching (Fin 8) :=
  PerfectMatching.ofInvolutive figureEightFn_involutive figureEightFn_ne

/-- Explicit evaluation of `figureEightMatching.val` on `Fin 8`. -/
@[simp]
theorem figureEightMatching_val_apply (i : Fin 8) :
    figureEightMatching.val i =
      ⟨if i.val % 2 = 0 then (i.val + 3) % 8 else (i.val + 5) % 8, by
        split_ifs <;> exact Nat.mod_lt _ (by omega)⟩ := by
  rw [figureEightMatching, PerfectMatching.ofInvolutive_apply]
  fin_cases i <;> decide

end CanonicalMatchings

section FaceCountComputation

private theorem sameCycle_iff_exists_pow_lt {m : ℕ} (σ : Equiv.Perm (Fin m)) (x y : Fin m) :
    σ.SameCycle x y ↔ ∃ k : Fin m, (σ ^ k.val) x = y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hfin : ∃ j < m, (σ ^ j) x = y := by
      by_cases hkm : k < m
      · exact ⟨k, hkm, hk⟩
      · have hnotinj : ¬ Function.Injective (fun j : Fin (m + 1) ↦ (σ ^ j.val) x) := by
          intro hinj
          have hcard := Fintype.card_le_of_injective _ hinj
          simp at hcard
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨a, b, hab, hne⟩ := hnotinj
        have hord : ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ (σ ^ p) x = x := by
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
            have heq : (σ ^ a.val) ((σ ^ (b.val - a.val)) x) = (σ ^ a.val) x := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
              exact hab.symm
            exact (σ ^ a.val).injective heq
          · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
            have heq : (σ ^ b.val) ((σ ^ (a.val - b.val)) x) = (σ ^ b.val) x := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
              exact hab
            exact (σ ^ b.val).injective heq
        obtain ⟨p, hp0, hpm, hpx⟩ := hord
        have hpow_mul : ∀ q : ℕ, (σ ^ (p * q)) x = x := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpx, ih]
        refine ⟨k % p, lt_of_lt_of_le (Nat.mod_lt k hp0) hpm, ?_⟩
        have hdiv : k = k % p + p * (k / p) := (Nat.mod_add_div k p).symm
        rw [hdiv, pow_add, Equiv.Perm.mul_apply, hpow_mul] at hk
        exact hk
    obtain ⟨j, hjm, hj⟩ := hfin
    exact ⟨⟨j, hjm⟩, hj⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k.val : ℤ), by simp⟩

private theorem orbitCount_eq_card_minima {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    orbitCount σ = (Finset.univ.filter fun x : Fin m ↦ ∀ k : Fin m, x ≤ (σ ^ k.val) x).card := by
  rw [orbitCount_def]
  let S := Finset.univ.filter fun x : Fin m ↦ ∀ k : Fin m, x ≤ (σ ^ k.val) x
  have hbij : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ S) := by
    let qOf : S → Quotient (Equiv.Perm.SameCycle.setoid σ) := fun x ↦ ⟦x.val⟧
    have hinj : Function.Injective qOf := by
      intro x y hxy
      apply Subtype.ext
      have hsc : σ.SameCycle x.val y.val := Quotient.exact hxy
      obtain ⟨k₁, hk₁⟩ := (sameCycle_iff_exists_pow_lt σ x.val y.val).mp hsc
      obtain ⟨k₂, hk₂⟩ := (sameCycle_iff_exists_pow_lt σ y.val x.val).mp hsc.symm
      have hle1 : x.val ≤ y.val := hk₁ ▸ (Finset.mem_filter.mp x.prop).2 k₁
      have hle2 : y.val ≤ x.val := hk₂ ▸ (Finset.mem_filter.mp y.prop).2 k₂
      exact le_antisymm hle1 hle2
    have hsurj : Function.Surjective qOf := by
      intro q
      induction q using Quotient.ind with
      | _ a =>
        let orb : Finset (Fin m) := Finset.univ.image fun k : Fin m ↦ (σ ^ k.val) a
        have hne : orb.Nonempty := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact Fin.elim0 a
          · exact ⟨(σ ^ 0) a, Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
        let x := orb.min' hne
        have hx_mem : x ∈ orb := Finset.min'_mem orb hne
        obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp hx_mem
        have hsc_ax : σ.SameCycle a x :=
          (sameCycle_iff_exists_pow_lt σ a x).mpr ⟨k₀, hk₀⟩
        have hx_min : x ∈ S := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun k ↦ ?_⟩
          have hsc : σ.SameCycle a ((σ ^ k.val) x) :=
            hsc_ax.trans ((sameCycle_iff_exists_pow_lt σ x _).mpr ⟨k, rfl⟩)
          obtain ⟨j, hj⟩ := (sameCycle_iff_exists_pow_lt σ a _).mp hsc
          exact Finset.min'_le orb _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        exact ⟨⟨x, hx_min⟩, Quotient.sound hsc_ax.symm⟩
    exact ⟨(Equiv.ofBijective qOf ⟨hinj, hsurj⟩).symm⟩
  obtain ⟨e⟩ := hbij
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private def faceStepFn {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (sign : Fin n → ℤˣ) (p : Fin (2 * n) × Bool) : Fin (2 * n) × Bool :=
  let i := p.1
  let b := p.2
  let ov := canonicalOver M i
  let s := sign (chordRank M i)
  let b' := if s = 1 then (ov == b) else !(ov == b)
  let j := M.val i
  if b' then (finRotate (2 * n) j, false) else ((finRotate (2 * n)).symm j, true)

private theorem crossingVisit_toBasedOrientedGaussCode {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (sign : Fin n → ℤˣ)
    (c : Fin n) (s : Fin 4) :
    (toBasedOrientedGaussCode M sign).crossingVisit c s =
      if s = 0 ∨ s = 2 then firstVisit M c else secondVisit M c := by
  let D := toBasedOrientedGaussCode M sign
  have hv : D.visit (D.crossingVisit c s) = c := D.visit_crossingVisit c s
  have hov : D.over (D.crossingVisit c s) = decide (s = 0 ∨ s = 2) := D.over_crossingVisit c s
  have hfst : D.visit (firstVisit M c) = c := toBasedOrientedGaussCode_visit_firstVisit M sign c
  have hpart : D.partner = M := toBasedOrientedGaussCode_partner M sign
  have hmem := (D.visit_eq_iff (firstVisit M c) (D.crossingVisit c s)).mp (hfst.trans hv.symm)
  rw [hpart] at hmem
  have hov1 : D.over (firstVisit M c) = true := by
    rw [toBasedOrientedGaussCode_over]
    exact decide_eq_true (firstVisit_lt_secondVisit M c)
  have hov2 : D.over (secondVisit M c) = false := by
    rw [toBasedOrientedGaussCode_over]
    change canonicalOver M (M.val (firstVisit M c)) = false
    rw [canonicalOver_partner]
    have h1 : canonicalOver M (firstVisit M c) = true :=
      decide_eq_true (firstVisit_lt_secondVisit M c)
    rw [h1]
    rfl
  split_ifs with hs
  · rcases hmem with heq | heq
    · exact heq
    · have heq' : D.crossingVisit c s = secondVisit M c := heq
      rw [heq', hov2, decide_eq_true hs] at hov
      exact (Bool.false_ne_true hov).elim
  · rcases hmem with heq | heq
    · rw [heq, hov1, decide_eq_false hs] at hov
      exact (Bool.false_ne_true hov.symm).elim
    · exact heq

private theorem facePerm_visitHalfEdge {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (sign : Fin n → ℤˣ)
    (p : Fin (2 * n) × Bool) :
    (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.facePerm
      (visitHalfEdgeEquiv n p) =
      visitHalfEdgeEquiv n (faceStepFn M sign p) := by
  let D := toBasedOrientedGaussCode M sign
  have hcross : ∀ (c : Fin n) (s : Fin 4),
      D.toOrientedPDCode.toPDCode.facePerm
        (visitHalfEdgeEquiv n (D.crossingVisit c s, D.crossingOutgoing c s)) =
      D.toOrientedPDCode.edgePair.val
        (visitHalfEdgeEquiv n (D.crossingVisit c (s + 1), D.crossingOutgoing c (s + 1))) := by
    intro c s
    rw [PDCode.facePerm_apply, ← D.toOrientedPDCode_crossing c s,
      PDCode.crossingRotation_crossing, PDCode.crossing_apply, D.toOrientedPDCode_crossing]
  obtain ⟨x, hx⟩ := D.toOrientedPDCode.toPDCode.halfEdge.surjective (visitHalfEdgeEquiv n p)
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
  rw [D.toOrientedPDCode_crossing c s] at hx
  have hp : p = (D.crossingVisit c s, D.crossingOutgoing c s) :=
    (visitHalfEdgeEquiv n).injective hx.symm
  subst hp
  rw [hcross c s, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge]
  congr 1
  have hc_eq : chordRank M (D.crossingVisit c s) = c := by
    have := D.visit_crossingVisit c s
    rwa [toBasedOrientedGaussCode_visit] at this
  have hs_eq : sign (chordRank M (D.crossingVisit c s)) = D.sign c := by
    rw [hc_eq, toBasedOrientedGaussCode_sign]
  have hov_eq : canonicalOver M (D.crossingVisit c s) = decide (s = 0 ∨ s = 2) := by
    have := D.over_crossingVisit c s
    rwa [toBasedOrientedGaussCode_over] at this
  have hpart_eq : M.val (D.crossingVisit c s) = D.crossingVisit c (s + 1) := by
    rw [crossingVisit_toBasedOrientedGaussCode M sign c s,
      crossingVisit_toBasedOrientedGaussCode M sign c (s + 1)]
    fin_cases s
    · rfl
    · exact M.apply_apply (firstVisit M c)
    · rfl
    · exact M.apply_apply (firstVisit M c)
  have hsign_out :
      (if D.sign c = 1 then (decide (s = 0 ∨ s = 2) == D.crossingOutgoing c s)
        else !(decide (s = 0 ∨ s = 2) == D.crossingOutgoing c s)) =
      D.crossingOutgoing c (s + 1) := by
    rw [D.crossingOutgoing_def c s, D.crossingOutgoing_def c (s + 1)]
    by_cases hsc : D.sign c = 1
    · fin_cases s <;> simp [hsc]
    · fin_cases s <;> simp [hsc]
  simp only [faceStepFn, hs_eq, hov_eq, hsign_out, hpart_eq]

private theorem facePerm_eq_conj {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (sign : Fin n → ℤˣ) (σ : Equiv.Perm (Fin (2 * n) × Bool))
    (hσ : ∀ p, σ p = faceStepFn M sign p) :
    (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.facePerm =
      (visitHalfEdgeEquiv n).permCongr σ := by
  apply Equiv.ext
  intro h
  obtain ⟨p, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hσ p]
  exact facePerm_visitHalfEdge M sign p

private def pairFinEquiv (n : ℕ) : Fin (2 * n) × Bool ≃ Fin (4 * n) where
  toFun p := ⟨p.1.val + if p.2 then 2 * n else 0, by split_ifs <;> omega⟩
  invFun k :=
    if h : k.val < 2 * n then (⟨k.val, h⟩, false) else (⟨k.val - 2 * n, by omega⟩, true)
  left_inv := by
    rintro ⟨i, b⟩
    cases b
    · simp [i.isLt]
    · have hnot : ¬ (i.val + 2 * n < 2 * n) := by omega
      simp [hnot]
  right_inv := by
    intro k
    by_cases h : k.val < 2 * n
    · ext
      simp [h]
    · ext
      simp only [h, ↓reduceDIte, ↓reduceIte]
      omega

private theorem faceCount_eq_card_minima_of_perm {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (sign : Fin n → ℤˣ)
    (τ : Equiv.Perm (Fin (4 * n)))
    (hτ : ∀ p : Fin (2 * n) × Bool,
      τ (pairFinEquiv n p) = pairFinEquiv n (faceStepFn M sign p)) :
    (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.faceCount =
      (Finset.univ.filter fun x : Fin (4 * n) ↦
        ∀ k : Fin (4 * n), x ≤ (τ ^ k.val) x).card := by
  let σ : Equiv.Perm (Fin (2 * n) × Bool) := (pairFinEquiv n).symm.permCongr τ
  have hσ : ∀ p, σ p = faceStepFn M sign p := by
    intro p
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_symm]
    apply (pairFinEquiv n).injective
    rw [(pairFinEquiv n).apply_symm_apply]
    exact hτ p
  have hface := facePerm_eq_conj M sign σ hσ
  rw [PDCode.faceCount_def, hface, Equiv.orbitCount_permCongr,
    Equiv.orbitCount_permCongr, orbitCount_eq_card_minima τ]

private theorem firstVisit_eq_of_strictMono {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (f : Fin n → Fin (2 * n)) (hf : StrictMono f)
    (hrange : ∀ i : Fin (2 * n), i < M.val i ↔ ∃ c : Fin n, f c = i) :
    firstVisit M = f := by
  refine ((strictMono_firstVisit M).range_inj_of_wellFoundedLT hf).mp ?_
  ext i
  simp only [Set.mem_range]
  rw [← hrange i]
  constructor
  · rintro ⟨c, rfl⟩
    exact firstVisit_lt_secondVisit M c
  · intro hi
    refine ⟨chordRank M i, ?_⟩
    rw [firstVisit_chordRank, min_eq_left hi.le]

private theorem chordRank_eq_of_firstVisit {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (f : Fin n → Fin (2 * n)) (hf : firstVisit M = f) (g : Fin (2 * n) → Fin n)
    (hg : ∀ i : Fin (2 * n), f (g i) = min i (M.val i)) :
    ∀ i : Fin (2 * n), chordRank M i = g i := by
  intro i
  apply (strictMono_firstVisit M).injective
  rw [firstVisit_chordRank, hf, hg]

end FaceCountComputation

section SmallRealizability

private def trefoilSign : Fin 3 → ℤˣ := ![1, -1, 1]

private def trefoilFirstFn : Fin 3 → Fin 6 := ![0, 1, 2]

private def trefoilRankFn : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]

private theorem trefoilMatching_chordRank (i : Fin 6) :
    chordRank (n := 3) trefoilMatching i = trefoilRankFn i := by
  have hfv : firstVisit (n := 3) trefoilMatching = trefoilFirstFn := by
    refine firstVisit_eq_of_strictMono (n := 3) trefoilMatching trefoilFirstFn ?_ ?_
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [trefoilFirstFn]
    · intro x
      rw [trefoilMatching_val_apply]
      fin_cases x <;> decide
  exact chordRank_eq_of_firstVisit (n := 3) trefoilMatching trefoilFirstFn hfv trefoilRankFn
    (fun x ↦ by rw [trefoilMatching_val_apply]; fin_cases x <;> decide) i

private def trefoilFaceFun : Fin 12 → Fin 12 := ![8, 5, 10, 1, 6, 3, 4, 9, 0, 11, 2, 7]

private def trefoilFaceInv : Fin 12 → Fin 12 := ![8, 3, 10, 5, 6, 1, 4, 11, 0, 7, 2, 9]

private def trefoilFacePerm : Equiv.Perm (Fin 12) where
  toFun := trefoilFaceFun
  invFun := trefoilFaceInv
  left_inv := by intro x; fin_cases x <;> decide
  right_inv := by intro x; fin_cases x <;> decide

private def faceStepOfFn {n : ℕ} (valFn : Fin (2 * n) → Fin (2 * n))
    (rankFn : Fin (2 * n) → Fin n) (sign : Fin n → ℤˣ)
    (p : Fin (2 * n) × Bool) : Fin (2 * n) × Bool :=
  let i := p.1
  let b := p.2
  let ov := decide (i < valFn i)
  let s := sign (rankFn i)
  let b' := if s = 1 then (ov == b) else !(ov == b)
  let j := valFn i
  if b' then (finRotate (2 * n) j, false) else ((finRotate (2 * n)).symm j, true)

private theorem faceStepFn_eq_ofFn {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (valFn : Fin (2 * n) → Fin (2 * n)) (rankFn : Fin (2 * n) → Fin n) (sign : Fin n → ℤˣ)
    (hval : ∀ i, M.val i = valFn i) (hrank : ∀ i, chordRank M i = rankFn i)
    (p : Fin (2 * n) × Bool) :
    faceStepFn M sign p = faceStepOfFn valFn rankFn sign p := by
  have hov : canonicalOver M p.1 = decide (p.1 < valFn p.1) := by
    change decide (p.1 < M.val p.1) = decide (p.1 < valFn p.1)
    rw [hval]
  simp only [faceStepFn, faceStepOfFn, hov, hval, hrank]

/-- The trefoil chord matching `trefoilMatching` on `Fin 6` is planar realizable (representing
the trefoil curve `3_1`). -/
theorem isRealizableMatching_trefoilMatching : IsRealizableMatching (n := 3) trefoilMatching := by
  rw [isRealizableMatching_iff_exists_sign_isPlanar (by omega)]
  refine ⟨trefoilSign, ?_⟩
  rw [isPlanar_toOrientedPDCode_iff_faceCount (by omega)]
  have hτ : ∀ p : Fin (2 * 3) × Bool,
      trefoilFacePerm (pairFinEquiv 3 p) =
        pairFinEquiv 3 (faceStepFn (n := 3) trefoilMatching trefoilSign p) := by
    rintro ⟨i, b⟩
    rw [faceStepFn_eq_ofFn (n := 3) trefoilMatching trefoilFn trefoilRankFn trefoilSign
      (fun x ↦ trefoilMatching_val_apply x) trefoilMatching_chordRank]
    fin_cases i <;> cases b <;> decide
  rw [faceCount_eq_card_minima_of_perm (n := 3) trefoilMatching trefoilSign trefoilFacePerm hτ]
  decide

private def figureEightSign : Fin 4 → ℤˣ := ![1, 1, -1, 1]

private def figureEightFirstFn : Fin 4 → Fin 8 := ![0, 1, 2, 4]

private def figureEightRankFn : Fin 8 → Fin 4 := ![0, 1, 2, 0, 3, 2, 1, 3]

private theorem figureEightMatching_chordRank (i : Fin 8) :
    chordRank (n := 4) figureEightMatching i = figureEightRankFn i := by
  have hfv : firstVisit (n := 4) figureEightMatching = figureEightFirstFn := by
    refine firstVisit_eq_of_strictMono (n := 4) figureEightMatching figureEightFirstFn ?_ ?_
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [figureEightFirstFn]
    · intro x
      rw [figureEightMatching_val_apply]
      fin_cases x <;> decide
  exact chordRank_eq_of_firstVisit (n := 4) figureEightMatching figureEightFirstFn hfv
    figureEightRankFn (fun x ↦ by rw [figureEightMatching_val_apply]; fin_cases x <;> decide) i

private def figureEightFaceFun : Fin 16 → Fin 16 :=
  ![10, 13, 6, 1, 14, 9, 2, 5, 4, 7, 12, 15, 0, 3, 8, 11]

private def figureEightFaceInv : Fin 16 → Fin 16 :=
  ![12, 3, 6, 13, 8, 7, 2, 9, 14, 5, 0, 15, 10, 1, 4, 11]

private def figureEightFacePerm : Equiv.Perm (Fin 16) where
  toFun := figureEightFaceFun
  invFun := figureEightFaceInv
  left_inv := by intro x; fin_cases x <;> decide
  right_inv := by intro x; fin_cases x <;> decide

/-- The figure-eight chord matching `figureEightMatching` on `Fin 8` is planar realizable
(representing the figure-eight curve `4_1`). -/
theorem isRealizableMatching_figureEightMatching :
    IsRealizableMatching (n := 4) figureEightMatching := by
  rw [isRealizableMatching_iff_exists_sign_isPlanar (by omega)]
  refine ⟨figureEightSign, ?_⟩
  rw [isPlanar_toOrientedPDCode_iff_faceCount (by omega)]
  have hτ : ∀ p : Fin (2 * 4) × Bool,
      figureEightFacePerm (pairFinEquiv 4 p) =
        pairFinEquiv 4 (faceStepFn (n := 4) figureEightMatching figureEightSign p) := by
    rintro ⟨i, b⟩
    rw [faceStepFn_eq_ofFn (n := 4) figureEightMatching figureEightFn figureEightRankFn
      figureEightSign (fun x ↦ by rw [figureEightMatching, PerfectMatching.ofInvolutive_apply])
      figureEightMatching_chordRank]
    fin_cases i <;> cases b <;> decide
  rw [faceCount_eq_card_minima_of_perm (n := 4) figureEightMatching figureEightSign
    figureEightFacePerm hτ]
  decide

end SmallRealizability

section Classification

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem chordMatching_val_ne_rot_and_symm
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) (i : Fin (2 * n)) :
    (chordMatching G hreg H hH n hn).val i ≠ finRotate (2 * n) i ∧
      (chordMatching G hreg H hH n hn).val i ≠ (finRotate (2 * n)).symm i :=
  ((chordMatching_val_eq_iff G hreg H hH n hn i _).mp rfl).2

/-- Every cubic bipartite Hamiltonian graph on `6` vertices has chord matching identically equal
to `trefoilMatching` for every choice of Hamiltonian cycle `H`. -/
theorem chordMatching_eq_trefoilMatching
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbip : G.IsBipartite) {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (hcard : Fintype.card V = 6) :
    chordMatching G hreg H hH 3 hcard = trefoilMatching := by
  set M := chordMatching G hreg H hH 3 hcard
  have hval : ∀ i : Fin 6, M.val i = trefoilMatching.val i := by
    intro i
    have hpar := chordMatching_bipartite_parity G hreg hbip H hH 3 hcard i
    obtain ⟨hne1, hne2⟩ := chordMatching_val_ne_rot_and_symm G hreg H hH 3 hcard i
    rw [trefoilMatching_val_apply]
    generalize hj : M.val i = j at hpar hne1 hne2
    fin_cases i <;> fin_cases j <;>
      first
      | decide
      | exact (hpar (by decide)).elim
      | exact (hne1 (by decide)).elim
      | exact (hne2 (by decide)).elim
  exact Subtype.ext (Equiv.ext hval)

/-- Every cubic bipartite Hamiltonian graph on `8` vertices has chord matching equal to either
`figureEightMatching` or its single cyclic shift `PerfectMatching.congr (finRotate 8)
figureEightMatching`. -/
theorem chordMatching_eq_figureEightMatching_or_rot
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbip : G.IsBipartite) {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (hcard : Fintype.card V = 8) :
    chordMatching G hreg H hH 4 hcard = figureEightMatching ∨
      chordMatching G hreg H hH 4 hcard =
        PerfectMatching.congr (finRotate 8) figureEightMatching := by
  set M := chordMatching G hreg H hH 4 hcard
  have hcand : ∀ i : Fin 8,
      (M.val i).val % 2 ≠ i.val % 2 ∧
      M.val i ≠ finRotate 8 i ∧
      M.val i ≠ (finRotate 8).symm i := fun i ↦
    ⟨chordMatching_bipartite_parity G hreg hbip H hH 4 hcard i,
      chordMatching_val_ne_rot_and_symm G hreg H hH 4 hcard i⟩
  have h0 : M.val 0 = 3 ∨ M.val 0 = 5 := by
    obtain ⟨hpar, hne1, hne2⟩ := hcand 0
    generalize hj : M.val 0 = j at hpar hne1 hne2
    fin_cases j <;>
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact (hpar (by decide)).elim
      | exact (hne1 (by decide)).elim
      | exact (hne2 (by decide)).elim
  have h2 : M.val 2 = 5 ∨ M.val 2 = 7 := by
    obtain ⟨hpar, hne1, hne2⟩ := hcand 2
    generalize hj : M.val 2 = j at hpar hne1 hne2
    fin_cases j <;>
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact (hpar (by decide)).elim
      | exact (hne1 (by decide)).elim
      | exact (hne2 (by decide)).elim
  have h4 : M.val 4 = 7 ∨ M.val 4 = 1 := by
    obtain ⟨hpar, hne1, hne2⟩ := hcand 4
    generalize hj : M.val 4 = j at hpar hne1 hne2
    fin_cases j <;>
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact (hpar (by decide)).elim
      | exact (hne1 (by decide)).elim
      | exact (hne2 (by decide)).elim
  have h6 : M.val 6 = 1 ∨ M.val 6 = 3 := by
    obtain ⟨hpar, hne1, hne2⟩ := hcand 6
    generalize hj : M.val 6 = j at hpar hne1 hne2
    fin_cases j <;>
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact (hpar (by decide)).elim
      | exact (hne1 (by decide)).elim
      | exact (hne2 (by decide)).elim
  rcases h0 with h0 | h0
  · left
    have h6' : M.val 6 = 1 :=
      h6.resolve_right fun h ↦ by
        have := M.val.injective (h.trans h0.symm)
        exact absurd this (by decide)
    have h4' : M.val 4 = 7 :=
      h4.resolve_right fun h ↦ by
        have := M.val.injective (h.trans h6'.symm)
        exact absurd this (by decide)
    have h2' : M.val 2 = 5 :=
      h2.resolve_right fun h ↦ by
        have := M.val.injective (h.trans h4'.symm)
        exact absurd this (by decide)
    have h3' : M.val 3 = 0 := by rw [← h0, M.apply_apply]
    have h1' : M.val 1 = 6 := by rw [← h6', M.apply_apply]
    have h7' : M.val 7 = 4 := by rw [← h4', M.apply_apply]
    have h5' : M.val 5 = 2 := by rw [← h2', M.apply_apply]
    apply Subtype.ext
    apply Equiv.ext
    intro i
    fin_cases i <;> simp [h0, h1', h2', h3', h4', h5', h6', h7']
  · right
    have h2' : M.val 2 = 7 :=
      h2.resolve_left fun h ↦ by
        have := M.val.injective (h.trans h0.symm)
        exact absurd this (by decide)
    have h4' : M.val 4 = 1 :=
      h4.resolve_left fun h ↦ by
        have := M.val.injective (h.trans h2'.symm)
        exact absurd this (by decide)
    have h6' : M.val 6 = 3 :=
      h6.resolve_left fun h ↦ by
        have := M.val.injective (h.trans h4'.symm)
        exact absurd this (by decide)
    have h5' : M.val 5 = 0 := by rw [← h0, M.apply_apply]
    have h7' : M.val 7 = 2 := by rw [← h2', M.apply_apply]
    have h1' : M.val 1 = 4 := by rw [← h4', M.apply_apply]
    have h3' : M.val 3 = 6 := by rw [← h6', M.apply_apply]
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rw [PerfectMatching.congr_val_apply]
    fin_cases i <;>
      simp [h0, h1', h2', h3', h4', h5', h6', h7', finRotate_apply, finRotate_symm_apply]

/-- Every Gauss diagram `(G, H)` with fewer than `10` vertices is planar realizable. Thus any
cubic bipartite Hamiltonian graph admitting both a realizable and an unrealizable Hamiltonian
cycle must have at least `10` vertices. -/
theorem isRealizable_of_card_lt_ten
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbip : G.IsBipartite) (hlt : Fintype.card V < 10)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) :
    IsRealizable G hreg H hH n hn := by
  have ⟨hge, _⟩ := six_le_card_of_cubic_bipartite_hamiltonian hreg hbip H hH
  have hn_cases : n = 3 ∨ n = 4 := by omega
  change IsRealizableMatching (chordMatching G hreg H hH n hn)
  rcases hn_cases with rfl | rfl
  · rw [chordMatching_eq_trefoilMatching G hreg hbip H hH hn]
    exact isRealizableMatching_trefoilMatching
  · rcases chordMatching_eq_figureEightMatching_or_rot G hreg hbip H hH hn with hM | hM
    · rw [hM]
      exact isRealizableMatching_figureEightMatching
    · rw [hM]
      exact isRealizableMatching_congr_finRotate (n := 4) figureEightMatching
        isRealizableMatching_figureEightMatching

/-- Any two Hamiltonian cycles in a cubic bipartite graph with fewer than `10` vertices induce
dihedral-equivalent chord matchings. -/
theorem isDihedralEquiv_chordMatching_of_card_lt_ten
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbip : G.IsBipartite) (hlt : Fintype.card V < 10)
    {v₁ v₂ : V} (H₁ : G.Walk v₁ v₁) (hH₁ : H₁.IsHamiltonianCycle)
    (H₂ : G.Walk v₂ v₂) (hH₂ : H₂.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) :
    IsDihedralEquiv (chordMatching G hreg H₁ hH₁ n hn)
      (chordMatching G hreg H₂ hH₂ n hn) := by
  have ⟨hge, _⟩ := six_le_card_of_cubic_bipartite_hamiltonian hreg hbip H₁ hH₁
  have hn_cases : n = 3 ∨ n = 4 := by omega
  rcases hn_cases with rfl | rfl
  · rw [chordMatching_eq_trefoilMatching G hreg hbip H₁ hH₁ hn,
      chordMatching_eq_trefoilMatching G hreg hbip H₂ hH₂ hn]
  · have hEq : ∀ {v : V} (H : G.Walk v v) (hH : H.IsHamiltonianCycle),
        IsDihedralEquiv figureEightMatching (chordMatching G hreg H hH 4 hn) := by
      intro v H hH
      rcases chordMatching_eq_figureEightMatching_or_rot G hreg hbip H hH hn with hM | hM
      · rw [hM]
      · rw [hM]
        exact isDihedralEquiv_congr_finRotate figureEightMatching
    exact (hEq H₁ hH₁).symm.trans (hEq H₂ hH₂)

/-- Any two Hamiltonian cycles in a cubic bipartite graph with fewer than `10` vertices produce
isomorphic interlacement graphs. Thus any cubic bipartite Hamiltonian graph admitting two
Hamiltonian cycles corresponding to non-equivalent curves must have at least `10` vertices. -/
theorem interlaceGraphEquiv_of_card_lt_ten
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbip : G.IsBipartite) (hlt : Fintype.card V < 10)
    {v₁ v₂ : V} (H₁ : G.Walk v₁ v₁) (hH₁ : H₁.IsHamiltonianCycle)
    (H₂ : G.Walk v₂ v₂) (hH₂ : H₂.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) :
    Nonempty (gaussInterlaceGraph G hreg H₁ hH₁ n hn ≃g
      gaussInterlaceGraph G hreg H₂ hH₂ n hn) := by
  rw [gaussInterlaceGraph_def, gaussInterlaceGraph_def]
  exact interlaceGraphEquiv_of_dihedralEquiv
    (isDihedralEquiv_chordMatching_of_card_lt_ten G hreg hbip hlt H₁ hH₁ H₂ hH₂ n hn)

end Classification

end Papers.arxiv_2407_09144
