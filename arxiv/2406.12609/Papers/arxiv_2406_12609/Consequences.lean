module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Szewczak, Tomasz Weiss, Lyubomyr
   Zdomskyy, "Small Hurewicz and Menger sets which have large continuous images",
   arXiv:2406.12609, https://arxiv.org/abs/2406.12609, DOI:
   https://doi.org/10.1016/j.apal.2026.103746. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12609.HurewiczSet

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Baire.Perfect

/-!
# Nowik's Theorem, Countably Perfectly Meager Sets, and Everywhere Meager Consequences

This module formalizes Theorem 1.1 and Section 4 ("More consequences") of
Piotr Szewczak, Tomasz Weiss, and Lyubomyr Zdomskyy, *"Small Hurewicz and Menger sets which have
large continuous images"* (`arXiv:2406.12609`), proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2406_12609.exists_cantor_complement_homeomorph_of_perfect`,
  `Papers.arxiv_2406_12609.exists_isOpen_superset_not_cantorTranslate_subset`,
  `Papers.arxiv_2406_12609.IsHurewiczSet.isPMT_of_not_exists_continuous_surjective`,
  `Papers.arxiv_2406_12609.IsHurewiczSet.isPMT_of_not_exists_continuousOn_surjective`,
  `Papers.arxiv_2406_12609.IsHurewiczSet.isPMT_of_card_lt_continuum`:
  topological direct-complement decomposition in `(ℕ → Bool, cantorXor)` for arbitrary nonempty
  perfect subsets, Nowik's Theorem 1.1 that every Hurewicz subset of `ℕ → Bool` with no continuous
  surjection onto `ℕ → Bool` is PMT, and the Section 4.1 affirmative resolution of Problem 1.2 for
  Hurewicz subsets of cardinality `< 𝔠`.
- `Papers.arxiv_2406_12609.IsUniversallyMeager.image_homeomorph`,
  `Papers.arxiv_2406_12609.isUniversallyMeager_image_homeomorph_iff`,
  `Papers.arxiv_2406_12609.isCountablyPerfectlyMeager_iff_forall_perfect_countable`,
  `Papers.arxiv_2406_12609.IsHurewiczSet.isCountablyPerfectlyMeager_of_isTotallyImperfect`:
  homeomorphism invariance of universally meager sets, equivalence of the sequence and countable
  translate characterizations of countably perfectly meager sets, and the Pol--Zakrzewski theorem
  that every totally imperfect Hurewicz subset of a compact metric space is countably perfectly
  meager.
- `Papers.arxiv_2406_12609.exists_homeomorph_not_isEverywhereMeager_of_continuous_not_isMeagre`,
  `Papers.arxiv_2406_12609.exists_hurewicz_totallyImperfect_not_isEverywhereMeager`,
  `Papers.arxiv_2406_12609.exists_hurewicz_totallyImperfect_not_isEverywhereMeager_of_ch`,
  `Papers.arxiv_2406_12609.isMeagre_of_card_lt_boundingNumber`,
  `Papers.arxiv_2406_12609.isEverywhereMeager_of_card_lt_boundingNumber`,
  `Papers.arxiv_2406_12609.cofNull_eq_boundingNumber_and_continuum_of_ch`:
  Lemma 4.2, Corollary 4.3 separating countably perfectly meager (totally
  imperfect Hurewicz) sets from everywhere meager sets under `cov(𝒩) = 🄱 = 𝔠` and under CH, and
  the cardinal bound `🄱 ≤ non(ℳ)` showing that every set of cardinality `< 🄱` is everywhere
  meager.

## Source correspondence

- Section 1 (`SmallHM_final.tex`, lines 108–110):
  `IsHurewiczSet.isPMT_of_not_exists_continuous_surjective`.
- Section 4.1 (`SmallHM_final.tex`, lines 497–503):
  `IsHurewiczSet.isPMT_of_card_lt_continuum`.
- Section 4.2 (`SmallHM_final.tex`, lines 517–560):
  `isCountablyPerfectlyMeager_iff_forall_perfect_countable`,
  `IsHurewiczSet.isCountablyPerfectlyMeager_of_isTotallyImperfect`,
  `exists_homeomorph_not_isEverywhereMeager_of_continuous_not_isMeagre`,
  `exists_hurewicz_totallyImperfect_not_isEverywhereMeager` (Corollary 4.3, under the Theorem 2.1
  hypothesis `cov(𝒩) = 🄱 = 𝔠` invoked on line 552; line 547 writes `\cof(\cN)` as a macro typo
  for `\cov(\cN)`; see `Papers/arxiv_2406_12609/README.md`), and
  `isUniversallyMeager_image_homeomorph_iff`.
-/

public section

open Filter Function Set TopologicalSpace
open scoped Cardinal Topology

namespace Papers.arxiv_2406_12609

/-! ### 1. Topological direct complements of perfect sets and Nowik's Theorem 1.1 -/

section NowikTheorem

private def xorRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xor (xorRange f n) (f n)

private lemma xorRange_congr {f g : ℕ → Bool} {m : ℕ} (h : ∀ t < m, f t = g t) :
    xorRange f m = xorRange g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorRange, ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht), h m (Nat.lt_succ_self m)]

private lemma xorRange_xor (f g : ℕ → Bool) (m : ℕ) :
    xorRange (fun t ↦ xor (f t) (g t)) m = xor (xorRange f m) (xorRange g m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorRange, ih]
    cases xorRange f m <;> cases xorRange g m <;> cases f m <;> cases g m <;> rfl

private lemma xorRange_eq_false_of_forall {f : ℕ → Bool} {m : ℕ} (h : ∀ t < m, f t = false) :
    xorRange f m = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [xorRange, ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht), h m (Nat.lt_succ_self m)]

private lemma continuous_xorRange {α : Type*} [TopologicalSpace α] {F : ℕ → α → Bool}
    (hF : ∀ t, Continuous (F t)) (m : ℕ) :
    Continuous (fun a ↦ xorRange (fun t ↦ F t a) m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    have hxor : Continuous (fun p : Bool × Bool ↦ xor p.1 p.2) := continuous_of_discreteTopology
    exact hxor.comp (ih.prodMk (hF m))

private lemma exists_unitriangular_parity_weights :
    ∀ (m : ℕ) (δ : ℕ → ℕ → Bool) (target : ℕ → Bool),
      (∀ i < m, δ i i = true) →
      (∀ i < m, ∀ t < i, δ i t = false) →
      ∃ ℓ : ℕ → Bool, ∀ i < m, xorRange (fun t ↦ δ i t && ℓ t) m = target i
  | 0, _, _, _, _ => ⟨fun _ ↦ false, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | m + 1, δ, target, hdiag, hlow => by
    obtain ⟨ℓ₀, hℓ₀⟩ := exists_unitriangular_parity_weights m δ
      (fun i ↦ xor (target i) (δ i m && target m))
      (fun i hi ↦ hdiag i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hlow i (Nat.lt_succ_of_lt hi))
    refine ⟨fun t ↦ if t < m then ℓ₀ t else target m, fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · have hpre : xorRange (fun t ↦ δ i t && if t < m then ℓ₀ t else target m) m =
          xorRange (fun t ↦ δ i t && ℓ₀ t) m :=
        xorRange_congr fun t ht ↦ by simp [ht]
      simp only [xorRange, hpre, hℓ₀ i hlt, lt_irrefl, ↓reduceIte]
      cases target i <;> cases (δ i m && target m) <;> rfl
    · have hzero : xorRange (fun t ↦ δ i t && if t < i then ℓ₀ t else target i) i = false :=
        xorRange_eq_false_of_forall fun t ht ↦ by simp [hlow i (Nat.lt_succ_self i) t ht]
      rw [xorRange, hzero]
      simp [hdiag i (Nat.lt_succ_self i)]

private lemma bool_xor_swap_diff (a b c d : Bool) (h : xor a b = xor c d) :
    xor b d = xor a c := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma bool_xor_cross_eq (a b c d : Bool) (h : xor a b = xor c d) :
    xor c b = xor a d := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

private def childIdx {k : ℕ} (i : Fin (2 ^ k)) (b : Bool) : Fin (2 ^ (k + 1)) :=
  ⟨2 * i.1 + cond b 1 0, by have := i.2; cases b <;> simp [Nat.pow_succ] <;> omega⟩

private def branchIdx (σ : ℕ → Bool) : ∀ k : ℕ, Fin (2 ^ k)
  | 0 => ⟨0, Nat.one_pos⟩
  | k + 1 => childIdx (branchIdx σ k) (σ k)

private lemma branchIdx_congr {σ₁ σ₂ : ℕ → Bool} {k : ℕ} (h : ∀ j < k, σ₁ j = σ₂ j) :
    branchIdx σ₁ k = branchIdx σ₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [branchIdx, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)]

private def finBranchIdx : ∀ k : ℕ, (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, Nat.one_pos⟩
  | k + 1, pref => childIdx (finBranchIdx k (fun j ↦ pref j.castSucc)) (pref (Fin.last k))

private lemma finBranchIdx_eq_branchIdx (σ : ℕ → Bool) :
    ∀ k : ℕ, finBranchIdx k (fun j : Fin k ↦ σ j.1) = branchIdx σ k
  | 0 => rfl
  | k + 1 => by simp [finBranchIdx, branchIdx, finBranchIdx_eq_branchIdx σ k]

private lemma exists_perfect_cylinder_split {P : Set (ℕ → Bool)} (hP : Perfect P)
    {x : ℕ → Bool} (hx : x ∈ P) (M : ℕ) :
    ∃ x' : ℕ → Bool, x' ∈ P ∧ (∀ j < M, x' j = x j) ∧ ∃ r : ℕ, x' r ≠ x r := by
  let U : Set (ℕ → Bool) := PiNat.wordCylinder (PiNat.res x M).reverse
  have hxU : x ∈ U := by
    change x ∈ PiNat.wordCylinder (PiNat.res x M).reverse
    rw [PiNat.wordCylinder_reverse_res]
    exact PiNat.self_mem_cylinder x M
  obtain ⟨x', ⟨hx'U, hx'P⟩, hne⟩ := preperfect_iff_nhds.mp hP.acc x hx U
    ((PiNat.isOpen_wordCylinder _).mem_nhds hxU)
  change x' ∈ PiNat.wordCylinder (PiNat.res x M).reverse at hx'U
  rw [PiNat.wordCylinder_reverse_res] at hx'U
  exact ⟨x', hx'P, PiNat.mem_cylinder_iff.mp hx'U, Function.ne_iff.mp hne⟩

private structure SkewStage (P : Set (ℕ → Bool)) (k : ℕ) where
  N : ℕ
  pts : Fin (2 ^ k) → ℕ → Bool
  pts_mem : ∀ i, pts i ∈ P

private noncomputable def buildSkewStep {P : Set (ℕ → Bool)} (hP : Perfect P) {k : ℕ}
    (st : SkewStage P k) :
    {res : SkewStage P (k + 1) × (ℕ → ℕ) × (ℕ → Bool) //
      st.N < res.1.N ∧
      (∀ t < 2 ^ k, res.2.1 t < res.1.N) ∧
      (∀ i : Fin (2 ^ k), ∀ b : Bool, ∀ j < st.N,
        res.1.pts (childIdx i b) j = st.pts i j) ∧
      (∀ i : Fin (2 ^ k),
        xorRange (fun t ↦
          xor (res.1.pts (childIdx i false) (res.2.1 t))
              (res.1.pts (childIdx i true) (res.2.1 t)) && res.2.2 t) (2 ^ k) = true)} := by
  classical
  let m : ℕ := 2 ^ k
  have hm_pos : 0 < m := Nat.two_pow_pos k
  let splitPair (i : Fin m) (M_cur : ℕ) : (ℕ → Bool) × ℕ :=
    ((exists_perfect_cylinder_split hP (st.pts_mem i) M_cur).choose,
     Nat.find (exists_perfect_cylinder_split hP (st.pts_mem i) M_cur).choose_spec.2.2)
  let stepAux : ℕ → ℕ × ((ℕ → Bool) × ℕ) :=
    Nat.rec (st.N, (st.pts ⟨0, hm_pos⟩, st.N)) fun t prev ↦
      let M_cur := if t = 0 then st.N else prev.2.2 + 1
      (M_cur, if ht : t < m then splitPair ⟨t, ht⟩ M_cur else (st.pts ⟨0, hm_pos⟩, M_cur))
  let M_at : ℕ → ℕ := fun t ↦ (stepAux (t + 1)).1
  let xSplit : ℕ → (ℕ → Bool) := fun t ↦ (stepAux (t + 1)).2.1
  let r_at : ℕ → ℕ := fun t ↦ (stepAux (t + 1)).2.2
  have hM_zero : M_at 0 = st.N := rfl
  have hM_succ : ∀ t : ℕ, M_at (t + 1) = r_at t + 1 := fun _ ↦ rfl
  have hspec_lt : ∀ (t : ℕ) (ht : t < m),
      xSplit t ∈ P ∧ (∀ j < M_at t, xSplit t j = st.pts ⟨t, ht⟩ j) ∧
      M_at t ≤ r_at t ∧ (∀ j < r_at t, xSplit t j = st.pts ⟨t, ht⟩ j) ∧
      xSplit t (r_at t) ≠ st.pts ⟨t, ht⟩ (r_at t) := fun t ht ↦ by
    let hex := exists_perfect_cylinder_split hP (st.pts_mem ⟨t, ht⟩) (M_at t)
    have hpair : (stepAux (t + 1)).2 = splitPair ⟨t, ht⟩ (M_at t) :=
      dite_eq_left_of_eq_true (eq_true ht)
    have h1 : xSplit t = hex.choose := congr_arg Prod.fst hpair
    have h2 : r_at t = Nat.find hex.choose_spec.2.2 := congr_arg Prod.snd hpair
    have hsp := hex.choose_spec
    have hmin : ∀ j < r_at t, xSplit t j = st.pts ⟨t, ht⟩ j := fun j hj ↦ by
      rw [h1]; exact not_not.mp (Nat.find_min hex.choose_spec.2.2 (h2 ▸ hj))
    have hne_r : xSplit t (r_at t) ≠ st.pts ⟨t, ht⟩ (r_at t) := by
      rw [h1, h2]; exact Nat.find_spec hex.choose_spec.2.2
    have hle_Mr : M_at t ≤ r_at t := by_contra fun hlt ↦
      hne_r (h1 ▸ hsp.2.1 (r_at t) (Nat.lt_of_not_ge hlt))
    exact ⟨h1 ▸ hsp.1, fun j hj ↦ h1 ▸ hsp.2.1 j hj, hle_Mr, hmin, hne_r⟩
  have hM_mono : ∀ t ≤ m, st.N + t ≤ M_at t := by
    intro t; induction t with
    | zero => intro _; simp [hM_zero]
    | succ t ih =>
      intro hle
      have ht : t < m := Nat.lt_of_succ_le hle
      have h1 := ih (Nat.le_of_lt ht)
      have h2 := (hspec_lt t ht).2.2.1
      rw [hM_succ]; omega
  let newPts : Fin (2 ^ (k + 1)) → ℕ → Bool := fun j ↦
    let p : Fin m := ⟨j.1 / 2, by have := j.2; simp [m, Nat.pow_succ] at this ⊢; omega⟩
    if j.1 % 2 = 0 then st.pts p else xSplit p.1
  have hnewPts_false : ∀ i : Fin m, newPts (childIdx i false) = st.pts i := fun i ↦ by
    have hdiv : (2 * i.1) / 2 = i.1 := by omega
    have hmod : (2 * i.1) % 2 = 0 := by omega
    dsimp only [newPts, childIdx, cond]
    simp only [Nat.add_zero, hmod, ↓reduceIte]
    congr 1; ext; exact hdiv
  have hnewPts_true : ∀ i : Fin m, newPts (childIdx i true) = xSplit i.1 := fun i ↦ by
    have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
    have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
    dsimp only [newPts, childIdx, cond]
    simp [hmod, hdiv]
  have hnewPts_mem : ∀ j : Fin (2 ^ (k + 1)), newPts j ∈ P := fun j ↦ by
    let p : Fin m := ⟨j.1 / 2, by have := j.2; simp [m, Nat.pow_succ] at this ⊢; omega⟩
    dsimp only [newPts]
    split_ifs
    · exact st.pts_mem p
    · exact (hspec_lt p.1 p.2).1
  have hM_le_all : ∀ {a b : ℕ}, a ≤ b → b ≤ m → M_at a ≤ M_at b := by
    intro a b hab
    induction hab with
    | refl => intro _; exact le_rfl
    | @step c _ ih =>
      intro hcm
      have hlt_c : c < m := Nat.lt_of_succ_le hcm
      have h1 := ih (Nat.le_of_lt hlt_c)
      have h2 := (hspec_lt c hlt_c).2.2.1
      rw [hM_succ]; omega
  let δ : ℕ → ℕ → Bool := fun i t ↦
    if hi : i < m then
      xor (st.pts ⟨i, hi⟩ (r_at t)) (xSplit i (r_at t))
    else true
  have hδ_diag : ∀ i < m, δ i i = true := fun i hi ↦ by
    simp only [δ, hi, ↓reduceDIte]
    have hne := (hspec_lt i hi).2.2.2.2
    cases hx : st.pts ⟨i, hi⟩ (r_at i) <;> cases hy : xSplit i (r_at i) <;> simp_all
  have hδ_low : ∀ i < m, ∀ t < i, δ i t = false := fun i hi t hti ↦ by
    simp only [δ, hi, ↓reduceDIte]
    have hrt_lt_Mi : r_at t < M_at i := by
      have h1 : r_at t < M_at (t + 1) := by rw [hM_succ]; omega
      exact h1.trans_le (hM_le_all (Nat.succ_le_of_lt hti) (Nat.le_of_lt hi))
    have heq := (hspec_lt i hi).2.1 (r_at t) hrt_lt_Mi
    rw [heq, Bool.xor_self]
  let hℓ_ex := exists_unitriangular_parity_weights m δ (fun _ ↦ true) hδ_diag hδ_low
  let ℓ := hℓ_ex.choose
  have hℓ := hℓ_ex.choose_spec
  refine ⟨(⟨M_at m, newPts, hnewPts_mem⟩, r_at, ℓ), ?_, ?_, ?_, ?_⟩
  · dsimp only
    have := hM_mono m le_rfl
    omega
  · dsimp only
    intro t ht
    have h1 : r_at t < M_at (t + 1) := by rw [hM_succ]; omega
    exact h1.trans_le (hM_le_all (Nat.succ_le_of_lt ht) le_rfl)
  · dsimp only
    intro i b j hj
    cases b
    · rw [hnewPts_false i]
    · rw [hnewPts_true i]
      have hN_le : st.N ≤ M_at i.1 := by
        have := hM_mono i.1 (Nat.le_of_lt i.2); omega
      exact (hspec_lt i.1 i.2).2.1 j (hj.trans_le hN_le)
  · dsimp only
    intro i
    have hi_m : i.1 < m := i.2
    have hcongr : xorRange (fun t ↦
        xor (newPts (childIdx i false) (r_at t))
            (newPts (childIdx i true) (r_at t)) && ℓ t) m =
        xorRange (fun t ↦ δ i.1 t && ℓ t) m :=
      xorRange_congr fun t _ ↦ by
        rw [hnewPts_false i, hnewPts_true i]
        simp only [δ, hi_m, ↓reduceDIte]
    exact hcongr.trans (hℓ i.1 hi_m)

/-- Topological direct-complement theorem in `(ℕ → Bool, cantorXor)`: for every nonempty perfect
subset `P ⊆ ℕ → Bool`, there exist a nonempty compact subset `C ⊆ ℕ → Bool` (closed under
`cantorXor`) and a continuous map `q : (ℕ → Bool) → (ℕ → Bool)` with `range q ⊆ P` such that
`(c, σ) ↦ cantorXor c (q σ)` is a homeomorphism `C × (ℕ → Bool) ≃ₜ (ℕ → Bool)`. -/
theorem exists_cantor_complement_homeomorph_of_perfect {P : Set (ℕ → Bool)}
    (hPne : P.Nonempty) (hP : Perfect P) :
    ∃ (C : Set (ℕ → Bool)) (q : (ℕ → Bool) → (ℕ → Bool)),
      C.Nonempty ∧ IsCompact C ∧ (∀ σ, q σ ∈ P) ∧ Continuous q ∧
      ∃ e : C × (ℕ → Bool) ≃ₜ (ℕ → Bool),
        ∀ p : C × (ℕ → Bool), e p = cantorXor p.1.1 (q p.2) := by
  classical
  let init : SkewStage P 0 := ⟨0, fun _ ↦ hPne.some, fun _ ↦ hPne.some_mem⟩
  let towerStage : ∀ k : ℕ, SkewStage P k :=
    Nat.rec init fun _ st ↦ (buildSkewStep hP st).1.1
  let rAt : ∀ k : ℕ, ℕ → ℕ := fun k ↦ (buildSkewStep hP (towerStage k)).1.2.1
  let ℓAt : ∀ k : ℕ, ℕ → Bool := fun k ↦ (buildSkewStep hP (towerStage k)).1.2.2
  have hstep_spec : ∀ k : ℕ,
      (towerStage k).N < (towerStage (k + 1)).N ∧
      (∀ t < 2 ^ k, rAt k t < (towerStage (k + 1)).N) ∧
      (∀ i : Fin (2 ^ k), ∀ b : Bool, ∀ j < (towerStage k).N,
        (towerStage (k + 1)).pts (childIdx i b) j = (towerStage k).pts i j) ∧
      (∀ i : Fin (2 ^ k),
        xorRange (fun t ↦
          xor ((towerStage (k + 1)).pts (childIdx i false) (rAt k t))
              ((towerStage (k + 1)).pts (childIdx i true) (rAt k t)) && ℓAt k t) (2 ^ k) = true) :=
    fun k ↦ (buildSkewStep hP (towerStage k)).2
  have hN_mono : StrictMono fun k ↦ (towerStage k).N :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep_spec k).1
  have hN_ge_id : ∀ k : ℕ, k ≤ (towerStage k).N := hN_mono.id_le
  have hpts_agree : ∀ {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (σ : ℕ → Bool) {j : ℕ}
      (hj : j < (towerStage k₁).N),
      (towerStage k₂).pts (branchIdx σ k₂) j = (towerStage k₁).pts (branchIdx σ k₁) j := by
    intro k₁ k₂ hle σ j hj
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      have hj_m : j < (towerStage m).N := hj.trans_le (hN_mono.monotone hm)
      exact ((hstep_spec m).2.2.1 (branchIdx σ m) (σ m) j hj_m).trans ih
  let q : (ℕ → Bool) → (ℕ → Bool) := fun σ n ↦ (towerStage (n + 1)).pts (branchIdx σ (n + 1)) n
  have hq_eq_stage : ∀ (k : ℕ) (σ : ℕ → Bool) {j : ℕ} (hj : j < (towerStage k).N),
      q σ j = (towerStage k).pts (branchIdx σ k) j := fun k σ {j} hj ↦ by
    dsimp only [q]
    have hj1 : j < (towerStage (j + 1)).N := Nat.lt_succ_self j |>.trans_le (hN_ge_id (j + 1))
    rcases le_total (j + 1) k with hle | hge
    · exact (hpts_agree hle σ hj1).symm
    · exact hpts_agree hge σ hj
  have hq_cont : Continuous q := by
    refine continuous_pi fun n ↦ continuous_def.mpr fun S _ ↦ ?_
    rw [isOpen_iff_forall_mem_open]
    intro σ hσ
    let U : Set (ℕ → Bool) := PiNat.wordCylinder (PiNat.res σ (n + 1)).reverse
    have hσU : σ ∈ U := by
      change σ ∈ PiNat.wordCylinder (PiNat.res σ (n + 1)).reverse
      rw [PiNat.wordCylinder_reverse_res]
      exact PiNat.self_mem_cylinder σ (n + 1)
    refine ⟨U, fun σ' hσ' ↦ ?_, PiNat.isOpen_wordCylinder _, hσU⟩
    change σ' ∈ PiNat.wordCylinder (PiNat.res σ (n + 1)).reverse at hσ'
    rw [PiNat.wordCylinder_reverse_res] at hσ'
    change q σ' n ∈ S
    have heq_n : q σ' n = q σ n := by
      dsimp only [q]
      rw [branchIdx_congr (PiNat.mem_cylinder_iff.mp hσ')]
    rwa [heq_n]
  have hq_mem : ∀ σ : ℕ → Bool, q σ ∈ P := fun σ ↦ by
    rw [← hP.closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨V, ⟨z, d, rfl⟩, hqV, hVU⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open
        (mem_interior_iff_mem_nhds.mpr hU) isOpen_interior
    have hcyl_eq : PiNat.cylinder z d = PiNat.cylinder (q σ) d :=
      (PiNat.mem_cylinder_iff_eq.mp hqV).symm
    refine ⟨(towerStage d).pts (branchIdx σ d),
      (hVU.trans interior_subset) ?_, (towerStage d).pts_mem _⟩
    rw [hcyl_eq, PiNat.mem_cylinder_iff]
    intro j hj
    exact (hq_eq_stage d σ (hj.trans_le (hN_ge_id d))).symm
  let C : Set (ℕ → Bool) :=
    {c : ℕ → Bool | ∀ k : ℕ, xorRange (fun t ↦ (c (rAt k t) && ℓAt k t)) (2 ^ k) = false}
  have hzero_C : (fun _ : ℕ ↦ false) ∈ C := fun k ↦
    xorRange_eq_false_of_forall fun _ _ ↦ rfl
  have hC_xor : ∀ {c₁ c₂ : ℕ → Bool}, c₁ ∈ C → c₂ ∈ C → cantorXor c₁ c₂ ∈ C :=
    fun {c₁ c₂} hc₁ hc₂ k ↦ by
      have hdist : (fun t ↦ (xor (c₁ (rAt k t)) (c₂ (rAt k t)) && ℓAt k t)) =
          fun t ↦ xor (c₁ (rAt k t) && ℓAt k t) (c₂ (rAt k t) && ℓAt k t) := by
        ext t; cases c₁ (rAt k t) <;> cases c₂ (rAt k t) <;> cases ℓAt k t <;> rfl
      change xorRange (fun t ↦ (xor (c₁ (rAt k t)) (c₂ (rAt k t)) && ℓAt k t)) (2 ^ k) = false
      rw [hdist, xorRange_xor, hc₁ k, hc₂ k]; rfl
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ k : ℕ,
        (fun c : ℕ → Bool ↦ xorRange (fun t ↦ c (rAt k t) && ℓAt k t) (2 ^ k)) ⁻¹' {false} := by
      ext c; simp [C]
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_singleton.preimage ?_
    exact continuous_xorRange
      (fun t ↦ (continuous_of_discreteTopology (f := fun b : Bool ↦ b && ℓAt k t)).comp
        (continuous_apply (rAt k t))) (2 ^ k)
  have hC_comp : IsCompact C := hC_closed.isCompact
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_comp
  let Φ : C × (ℕ → Bool) → ℕ → Bool := fun p ↦ cantorXor p.1.1 (q p.2)
  have hΦ_cont : Continuous Φ :=
    continuous_cantorXor.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hq_cont.comp continuous_snd))
  have hΦ_inj : Injective Φ := by
    rintro ⟨⟨c₁, hc₁⟩, σ₁⟩ ⟨⟨c₂, hc₂⟩, σ₂⟩ hEq
    have hσ_eq : σ₁ = σ₂ := by
      by_contra hne
      have hex_k : ∃ k : ℕ, σ₁ k ≠ σ₂ k := Function.ne_iff.mp hne
      let k := Nat.find hex_k
      have hk_ne : σ₁ k ≠ σ₂ k := Nat.find_spec hex_k
      have hk_eq : branchIdx σ₁ k = branchIdx σ₂ k :=
        branchIdx_congr fun j hj ↦ not_not.mp (Nat.find_min hex_k hj)
      let i : Fin (2 ^ k) := branchIdx σ₁ k
      have hdiff_eq : cantorXor (q σ₁) (q σ₂) = cantorXor c₁ c₂ :=
        funext fun n ↦ bool_xor_swap_diff (c₁ n) (q σ₁ n) (c₂ n) (q σ₂ n) (congr_fun hEq n)
      have hc_par : xorRange (fun t ↦ cantorXor (q σ₁) (q σ₂) (rAt k t) && ℓAt k t) (2 ^ k) =
          false := by
        rw [hdiff_eq]; exact hC_xor hc₁ hc₂ k
      have hq_par : xorRange (fun t ↦ cantorXor (q σ₁) (q σ₂) (rAt k t) && ℓAt k t) (2 ^ k) =
          true := by
        have hcongr : xorRange (fun t ↦ cantorXor (q σ₁) (q σ₂) (rAt k t) && ℓAt k t) (2 ^ k) =
            xorRange (fun t ↦
              xor ((towerStage (k + 1)).pts (childIdx i false) (rAt k t))
                  ((towerStage (k + 1)).pts (childIdx i true) (rAt k t)) && ℓAt k t) (2 ^ k) :=
          xorRange_congr fun t ht ↦ by
            have hrt_lt : rAt k t < (towerStage (k + 1)).N := (hstep_spec k).2.1 t ht
            rw [cantorXor_apply, hq_eq_stage (k + 1) σ₁ hrt_lt, hq_eq_stage (k + 1) σ₂ hrt_lt]
            change (xor ((towerStage (k + 1)).pts (childIdx (branchIdx σ₁ k) (σ₁ k)) (rAt k t))
                        ((towerStage (k + 1)).pts (childIdx (branchIdx σ₂ k) (σ₂ k)) (rAt k t)) &&
                    ℓAt k t) = _
            rw [← hk_eq]
            change (xor ((towerStage (k + 1)).pts (childIdx i (σ₁ k)) (rAt k t))
                        ((towerStage (k + 1)).pts (childIdx i (σ₂ k)) (rAt k t)) && ℓAt k t) = _
            cases h1 : σ₁ k <;> cases h2 : σ₂ k
            · exact False.elim (hk_ne (h1.trans h2.symm))
            · rfl
            · rw [Bool.xor_comm]
            · exact False.elim (hk_ne (h1.trans h2.symm))
        exact hcongr.trans ((hstep_spec k).2.2.2 i)
      exact Bool.false_ne_true (hc_par.symm.trans hq_par)
    subst hσ_eq
    refine Prod.ext (Subtype.ext ?_) rfl
    have hc_eq : cantorXor (cantorXor c₁ (q σ₁)) (q σ₁) =
        cantorXor (cantorXor c₂ (q σ₁)) (q σ₁) := congr_arg (fun y ↦ cantorXor y (q σ₁)) hEq
    simpa using hc_eq
  have hΦ_surj : Surjective Φ := fun z ↦ by
    let prefSeq : ∀ k : ℕ, Fin k → Bool :=
      Nat.rec Fin.elim0 fun k pref ↦
        let i : Fin (2 ^ k) := finBranchIdx k pref
        let b : Bool := xorRange (fun t ↦
          xor (z (rAt k t)) ((towerStage (k + 1)).pts (childIdx i false) (rAt k t)) &&
            ℓAt k t) (2 ^ k)
        fun j ↦ if hj : j.1 < k then pref ⟨j.1, hj⟩ else b
    let σ : ℕ → Bool := fun k ↦ prefSeq (k + 1) (Fin.last k)
    have hpref_eq : ∀ (k : ℕ) (j : Fin k), prefSeq k j = σ j.1 := by
      have hsnoc : ∀ {a b : ℕ} (hle : a ≤ b) (j : Fin a),
          prefSeq b ⟨j.1, j.2.trans_le hle⟩ = prefSeq a j := by
        intro a b hle
        induction hle with
        | refl => intro _; rfl
        | @step m hm ih =>
          intro j
          have hlt_m : j.1 < m := j.2.trans_le hm
          have hstep : prefSeq (m + 1) ⟨j.1, j.2.trans_le (Nat.le_succ_of_le hm)⟩ =
              prefSeq m ⟨j.1, hlt_m⟩ := by
            change (if hj : j.1 < m then prefSeq m ⟨j.1, hj⟩ else _) = prefSeq m ⟨j.1, hlt_m⟩
            simp [hlt_m]
          exact hstep.trans (ih j)
      intro k j
      have h1 := hsnoc (Nat.succ_le_of_lt j.2) (⟨j.1, Nat.lt_succ_self j.1⟩ : Fin (j.1 + 1))
      have hfin : (⟨j.1, (Nat.lt_succ_self j.1).trans_le (Nat.succ_le_of_lt j.2)⟩ : Fin k) = j :=
        Fin.ext rfl
      rw [hfin] at h1
      exact h1
    let c : ℕ → Bool := cantorXor z (q σ)
    have hc_mem : c ∈ C := fun k ↦ by
      let i : Fin (2 ^ k) := branchIdx σ k
      have hi_eq : finBranchIdx k (prefSeq k) = i := by
        have hfun : prefSeq k = fun j : Fin k ↦ σ j.1 := funext (hpref_eq k)
        rw [hfun, finBranchIdx_eq_branchIdx]
      have hσk : σ k = xorRange (fun t ↦
          xor (z (rAt k t))
            ((towerStage (k + 1)).pts (childIdx (finBranchIdx k (prefSeq k)) false) (rAt k t)) &&
            ℓAt k t) (2 ^ k) := by
        change (if hj : (Fin.last k).1 < k then prefSeq k ⟨(Fin.last k).1, hj⟩ else _) = _
        split_ifs with hj
        · exact False.elim (lt_irrefl k hj)
        · rfl
      rw [hi_eq] at hσk
      have hcongr : xorRange (fun t ↦ c (rAt k t) && ℓAt k t) (2 ^ k) =
          xorRange (fun t ↦
            xor (z (rAt k t)) ((towerStage (k + 1)).pts (childIdx i (σ k)) (rAt k t)) &&
              ℓAt k t) (2 ^ k) :=
        xorRange_congr fun t ht ↦ by
          have hrt_lt : rAt k t < (towerStage (k + 1)).N := (hstep_spec k).2.1 t ht
          simp only [c, cantorXor_apply, hq_eq_stage (k + 1) σ hrt_lt]
          rfl
      rw [hcongr]
      cases hbit : σ k
      · rw [hbit] at hσk; exact hσk.symm
      · have hsplit : (fun t ↦
            xor (z (rAt k t)) ((towerStage (k + 1)).pts (childIdx i true) (rAt k t)) &&
              ℓAt k t) =
            fun t ↦ xor
              (xor (z (rAt k t)) ((towerStage (k + 1)).pts (childIdx i false) (rAt k t)) &&
                ℓAt k t)
              (xor ((towerStage (k + 1)).pts (childIdx i false) (rAt k t))
                   ((towerStage (k + 1)).pts (childIdx i true) (rAt k t)) && ℓAt k t) := by
          ext t
          cases z (rAt k t) <;>
            cases (towerStage (k + 1)).pts (childIdx i false) (rAt k t) <;>
            cases (towerStage (k + 1)).pts (childIdx i true) (rAt k t) <;>
            cases ℓAt k t <;> rfl
        rw [hsplit, xorRange_xor, ← hσk, hbit, (hstep_spec k).2.2.2 i]; rfl
    refine ⟨(⟨c, hc_mem⟩, σ), ?_⟩
    change cantorXor (cantorXor z (q σ)) (q σ) = z
    exact cantorXor_cancel_right z (q σ)
  let e : C × (ℕ → Bool) ≃ₜ (ℕ → Bool) :=
    hΦ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)
  exact ⟨C, q, ⟨fun _ ↦ false, hzero_C⟩, hC_comp, hq_mem, hq_cont, e, fun _ ↦ rfl⟩

/-- If `X ⊆ ℕ → Bool` admits no continuous surjection onto `ℕ → Bool`, then for every nonempty
perfect subset `P ⊆ ℕ → Bool` there exists an open superset `G ⊇ X` containing no coset translate
`cantorTranslate t P`. -/
theorem exists_isOpen_superset_not_cantorTranslate_subset {X P : Set (ℕ → Bool)}
    (hno : ∀ f : X → (ℕ → Bool), Continuous f → ¬ Surjective f)
    (hPne : P.Nonempty) (hP : Perfect P) :
    ∃ G : Set (ℕ → Bool), IsOpen G ∧ X ⊆ G ∧ ∀ t : ℕ → Bool, ¬ cantorTranslate t P ⊆ G := by
  obtain ⟨C, q, _, hC_comp, hq_mem, _, e, he_apply⟩ :=
    exists_cantor_complement_homeomorph_of_perfect hPne hP
  let π₂ : (ℕ → Bool) → (ℕ → Bool) := Prod.snd ∘ e.symm
  have hπ₂_cont : Continuous π₂ := continuous_snd.comp e.symm.continuous
  have hnot_surj : ¬ Surjective (fun x : X ↦ π₂ x.1) :=
    hno (fun x ↦ π₂ x.1) (hπ₂_cont.comp continuous_subtype_val)
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ℕ → Bool, ∀ x : X, π₂ x.1 ≠ σ₀ := by
    by_contra hall; push Not at hall; exact hnot_surj hall
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_comp
  let K₀ : Set (C × (ℕ → Bool)) := Set.univ ×ˢ {σ₀}
  have hK₀_comp : IsCompact K₀ := isCompact_univ.prod isCompact_singleton
  let D : Set (ℕ → Bool) := e '' K₀
  have hD_comp : IsCompact D := hK₀_comp.image e.continuous
  refine ⟨Dᶜ, hD_comp.isClosed.isOpen_compl, fun x hxX hxD ↦ ?_, fun t hsub ↦ ?_⟩
  · rcases hxD with ⟨⟨c, σ⟩, ⟨-, rfl⟩, hEq⟩
    refine hσ₀ ⟨x, hxX⟩ ?_
    dsimp only [π₂, Function.comp_apply]
    rw [← hEq, e.symm_apply_apply]
  · let p_symm := e.symm (cantorXor t (q σ₀))
    let c' : C := p_symm.1
    let σ' : ℕ → Bool := p_symm.2
    have hEq_t : cantorXor c'.1 (q σ') = cantorXor t (q σ₀) := by
      have h := (he_apply p_symm).symm.trans (e.apply_symm_apply (cantorXor t (q σ₀)))
      exact h
    have hd_mem : cantorXor c'.1 (q σ₀) ∈ D :=
      ⟨(c', σ₀), ⟨trivial, rfl⟩, he_apply (c', σ₀)⟩
    have htr_eq : cantorXor t (q σ') = cantorXor c'.1 (q σ₀) :=
      funext fun n ↦ bool_xor_cross_eq (c'.1 n) (q σ' n) (t n) (q σ₀ n) (congr_fun hEq_t n)
    have hmem_G : cantorXor t (q σ') ∈ Dᶜ :=
      hsub ⟨q σ', hq_mem σ', rfl⟩
    exact hmem_G (htr_eq ▸ hd_mem)

/-- Equivalence between subspace continuous surjections `X → (ℕ → Bool)` and ambient `ContinuousOn`
maps `(ℕ → Bool) → (ℕ → Bool)` sending `X` onto `Set.univ`. -/
theorem exists_continuous_surjective_cantor_iff_exists_continuousOn {E : Type*}
    [TopologicalSpace E] {X : Set E} :
    (∃ f : X → (ℕ → Bool), Continuous f ∧ Surjective f) ↔
      ∃ g : E → (ℕ → Bool), ContinuousOn g X ∧ g '' X = Set.univ := by
  classical
  refine ⟨fun ⟨f, hf, hsurj⟩ ↦ ?_, fun ⟨g, hg, himg⟩ ↦ ?_⟩
  · let g : E → (ℕ → Bool) := fun x ↦ if hx : x ∈ X then f ⟨x, hx⟩ else fun _ ↦ false
    have hres : X.domRestrict g = f := funext fun x ↦ by simp [g, x.2]
    refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr (hres.symm ▸ hf),
      eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x.1, x.2, by simp [g, x.2]⟩
  · refine ⟨X.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg, fun y ↦ ?_⟩
    rcases himg.symm ▸ mem_univ y with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Nowik's Theorem 1.1: every Hurewicz subset `X ⊆ ℕ → Bool` that cannot be
mapped continuously onto `ℕ → Bool` is perfectly meager in the transitive sense (`IsPMT`). -/
theorem IsHurewiczSet.isPMT_of_not_exists_continuous_surjective {X : Set (ℕ → Bool)}
    (hH : IsHurewiczSet X)
    (hno : ∀ f : X → (ℕ → Bool), Continuous f → ¬ Surjective f) :
    IsPMT X := by
  rw [isPMT_iff_forall_seq_perfect]
  intro P hP
  choose G hG_open hXG hG_avoid using fun n : ℕ ↦
    exists_isOpen_superset_not_cantorTranslate_subset hno (hP n).1 (hP n).2
  obtain ⟨F_all, hF_fsig, hXF, hFG⟩ :=
    isHurewiczSet_iff_forall_isGδ_exists_isFsigma.mp hH (⋂ n, G n)
      (IsGδ.iInter_of_isOpen hG_open) (subset_iInter hXG)
  obtain ⟨F, hF_comp, rfl⟩ := isFsigma_iff_isSigmaCompact.mp hF_fsig
  refine ⟨F, hF_comp, hXF, fun n m t hsub ↦ hG_avoid n t ?_⟩
  exact hsub.trans ((subset_iUnion F m).trans (hFG.trans (iInter_subset G n)))

/-- Ambient `ContinuousOn` formulation of Nowik's Theorem 1.1. -/
theorem IsHurewiczSet.isPMT_of_not_exists_continuousOn_surjective {X : Set (ℕ → Bool)}
    (hH : IsHurewiczSet X)
    (hno : ∀ g : (ℕ → Bool) → (ℕ → Bool), ContinuousOn g X → g '' X ≠ Set.univ) :
    IsPMT X :=
  hH.isPMT_of_not_exists_continuous_surjective fun f hf hsurj ↦ by
    obtain ⟨g, hg_cont, hg_img⟩ :=
      exists_continuous_surjective_cantor_iff_exists_continuousOn.mp ⟨f, hf, hsurj⟩
    exact hno g hg_cont hg_img

/-- Affirmative resolution of Problem 1.2 under a strict continuum cardinality
bound (`SmallHM_final.tex`, lines 500–503): every Hurewicz subset `X ⊆ ℕ → Bool` of cardinality
`#X < 𝔠` cannot map onto `ℕ → Bool` and is therefore PMT. -/
theorem IsHurewiczSet.isPMT_of_card_lt_continuum {X : Set (ℕ → Bool)}
    (hH : IsHurewiczSet X) (hcard : #X < 𝔠) :
    IsPMT X := by
  refine hH.isPMT_of_not_exists_continuous_surjective fun f _ hsurj ↦ ?_
  have hc : #(ℕ → Bool) = 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.lift_id', Cardinal.two_power_aleph0]
  exact hcard.not_ge (hc ▸ Cardinal.mk_le_of_surjective hsurj)

end NowikTheorem

/-! ### 2. Universally meager invariance, countably perfectly meager sets, and Pol--Zakrzewski -/

section CountablyPerfectlyMeagerAndPolZakrzewski

/-- Universally meager subsets of Borel spaces are preserved under homeomorphisms
(`SmallHM_final.tex`, line 558). -/
theorem IsUniversallyMeager.image_homeomorph {E E' : Type}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace E'] [MeasurableSpace E'] [BorelSpace E']
    {A : Set E} (hA : IsUniversallyMeager A) (e : E ≃ₜ E') :
    IsUniversallyMeager (e '' A) := by
  rw [isUniversallyMeager_iff] at hA ⊢
  intro Y _ _ _ _ _ eY
  have heq : eY '' (e '' A) = (e.toMeasurableEquiv.trans eY) '' A := by
    ext y; simp [Homeomorph.toMeasurableEquiv]
  rw [heq]
  exact hA Y (e.toMeasurableEquiv.trans eY)

/-- Homeomorphisms between Borel spaces preserve and reflect `IsUniversallyMeager`. -/
theorem isUniversallyMeager_image_homeomorph_iff {E E' : Type}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace E'] [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₜ E') {A : Set E} :
    IsUniversallyMeager (e '' A) ↔ IsUniversallyMeager A :=
  ⟨fun h ↦ (by ext x; simp : e.symm '' (e '' A) = A) ▸ h.image_homeomorph e.symm,
   fun h ↦ h.image_homeomorph e⟩

private lemma perfect_inter_isClopen_cantor {P C : Set (ℕ → Bool)}
    (hP : Perfect P) (hC : IsClopen C) : Perfect (P ∩ C) :=
  ⟨hP.closed.inter hC.isClosed, preperfect_iff_nhds.mpr fun x ⟨hxP, hxC⟩ U hU ↦ by
    obtain ⟨y, ⟨⟨hyU, hyC⟩, hyP⟩, hyx⟩ :=
      preperfect_iff_nhds.mp hP.acc x hxP (U ∩ C) (inter_mem hU (hC.isOpen.mem_nhds hxC))
    exact ⟨y, ⟨hyU, hyP, hyC⟩, hyx⟩⟩

/-- Equivalence of the sequence and countable-translate characterizations of countably perfectly
meager subsets of `ℕ → Bool` (`SmallHM_final.tex`, lines 517–518). -/
theorem isCountablyPerfectlyMeager_iff_forall_perfect_countable {X : Set (ℕ → Bool)} :
    IsCountablyPerfectlyMeager X ↔
      ∀ (P Q : Set (ℕ → Bool)), P.Nonempty → Perfect P → Q.Countable →
        ∃ F : Set (ℕ → Bool), IsFsigma F ∧ X ⊆ F ∧
          ∀ q ∈ Q, IsMeagre (((↑) : cantorTranslate q P → ℕ → Bool) ⁻¹' F) := by
  classical
  rw [isCountablyPerfectlyMeager_iff]
  refine ⟨fun hCPM P Q hPne hP hQ ↦ ?_, fun hPQ P hP ↦ ?_⟩
  · rcases Q.eq_empty_or_nonempty with rfl | hQne
    · exact ⟨Set.univ, isFsigma_of_isClosed isClosed_univ, subset_univ X,
        fun _ hq ↦ False.elim hq⟩
    · obtain ⟨q, rfl⟩ := hQ.exists_eq_range hQne
      obtain ⟨F, hF_fsig, hXF, hmeag⟩ := hCPM (fun n ↦ cantorTranslate (q n) P) fun n ↦
        ⟨nonempty_cantorTranslate_iff.mpr hPne, perfect_cantorTranslate_iff.mpr hP⟩
      exact ⟨F, hF_fsig, hXF, by rintro _ ⟨n, rfl⟩; exact hmeag n⟩
  · let Valid := {nw : ℕ × List Bool // (P nw.1 ∩ PiNat.wordCylinder nw.2).Nonempty}
    have : Nonempty Valid := ⟨⟨(0, []), by
      rw [PiNat.wordCylinder_nil, inter_univ]; exact (hP 0).1⟩⟩
    obtain ⟨enumV, henumV⟩ := exists_surjective_nat Valid
    let z₀ : ℕ → Bool := fun _ ↦ false
    let s : ℕ → List Bool := fun j ↦ List.replicate j false ++ [true]
    let D : ℕ → Set (ℕ → Bool) := fun j ↦ PiNat.wordCylinder (s j)
    have hs_len : ∀ j, (s j).length = j + 1 := fun j ↦ by simp [s]
    have hs_lt : ∀ {j i : ℕ} (hi : i < j), (s j)[i]'(by rw [hs_len]; omega) = false :=
      fun hi ↦ by rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate]
    have hs_eq : ∀ j : ℕ, (s j)[j]'(by rw [hs_len]; omega) = true := fun j ↦ by
      have hlen : (List.replicate j false).length ≤ j := by simp
      simp [s, List.getElem_append_right hlen]
    have hD_lt : ∀ {j i : ℕ} {x : ℕ → Bool}, x ∈ D j → i < j → x i = false := fun hx hi ↦
      (PiNat.mem_wordCylinder_iff.mp hx _ (by rw [hs_len]; omega)).trans (hs_lt hi)
    have hD_eq : ∀ {j : ℕ} {x : ℕ → Bool}, x ∈ D j → x j = true := fun {j x} hx ↦
      (PiNat.mem_wordCylinder_iff.mp hx j (by rw [hs_len]; omega)).trans (hs_eq j)
    have hz₀_not_D : ∀ j, z₀ ∉ D j := fun _ h ↦ Bool.false_ne_true (hD_eq h)
    have hD_disj : ∀ {j₁ j₂ : ℕ} {x : ℕ → Bool}, x ∈ D j₁ → x ∈ D j₂ → j₁ = j₂ := by
      intro j₁ j₂ x h₁ h₂; rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact False.elim (Bool.false_ne_true ((hD_lt h₂ hlt).symm.trans (hD_eq h₁)))
      · rfl
      · exact False.elim (Bool.false_ne_true ((hD_lt h₁ hgt).symm.trans (hD_eq h₂)))
    have hD_part : ∀ {x : ℕ → Bool}, x ≠ z₀ → ∃ j, x ∈ D j := fun {x} hx ↦ by
      have hex : ∃ k, x k = true := by_contra fun hall ↦ by
        push Not at hall; exact hx (funext fun k ↦ Bool.eq_false_iff.mpr (hall k))
      refine ⟨Nat.find hex, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
      rw [hs_len] at hi; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · rw [hs_lt hlt]; exact Bool.eq_false_iff.mpr (Nat.find_min hex hlt)
      · rw [hs_eq]; exact Nat.find_spec hex
    let a : ℕ → ℕ → Bool := fun j ↦ (enumV j).2.some
    have ha_mem : ∀ j, a j ∈ P (enumV j).1.1 ∩ PiNat.wordCylinder (enumV j).1.2 :=
      fun j ↦ (enumV j).2.some_mem
    let L : ℕ → ℕ := fun j ↦ max (enumV j).1.2.length (j + 1)
    let w' : ℕ → List Bool := fun j ↦ (PiNat.res (a j) (L j)).reverse
    let R : ℕ → Set (ℕ → Bool) := fun j ↦ P (enumV j).1.1 ∩ PiNat.wordCylinder (w' j)
    have ha_R : ∀ j, a j ∈ R j := fun j ↦
      ⟨(ha_mem j).1, by rw [PiNat.wordCylinder_reverse_res]; exact PiNat.self_mem_cylinder _ _⟩
    have hR_sub : ∀ j, R j ⊆ P (enumV j).1.1 ∩ PiNat.wordCylinder (enumV j).1.2 := by
      intro j x ⟨hxP, hxw'⟩
      refine ⟨hxP, ?_⟩
      rw [PiNat.mem_wordCylinder_iff]
      intro i hi
      have hiL : i < L j := hi.trans_le (le_max_left _ _)
      have hxa : x i = a j i := by
        rw [PiNat.wordCylinder_reverse_res] at hxw'
        exact PiNat.mem_cylinder_iff.mp hxw' i hiL
      exact hxa.trans (PiNat.mem_wordCylinder_iff.mp (ha_mem j).2 i hi)
    let z : ℕ → ℕ → Bool := fun j ↦ PiNat.prependWord (s j) z₀
    let u : ℕ → ℕ → Bool := fun j ↦ cantorXor (z j) (a j)
    let Qj : ℕ → Set (ℕ → Bool) := fun j ↦ cantorTranslate (u j) (R j)
    have hQj_sub_D : ∀ j, Qj j ⊆ D j := by
      rintro j _ ⟨y, ⟨-, hyw'⟩, rfl⟩
      rw [PiNat.wordCylinder_reverse_res] at hyw'
      refine PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_
      have hiL : i < L j := by rw [hs_len] at hi; exact hi.trans_le (le_max_right _ _)
      have hya : y i = a j i := PiNat.mem_cylinder_iff.mp hyw' i hiL
      have hzi : cantorXor (u j) y i = z j i := by
        simp only [u, cantorXor_apply, hya]
        cases z j i <;> cases a j i <;> rfl
      exact hzi.trans (PiNat.mem_wordCylinder_iff.mp
        (PiNat.prependWord_mem_wordCylinder (s j) z₀) i hi)
    have hz_Qj : ∀ j, z j ∈ Qj j := fun j ↦
      ⟨a j, ha_R j, by
        ext i; simp only [u, cantorXor_apply]; cases z j i <;> cases a j i <;> rfl⟩
    have hQj_perf : ∀ j, Perfect (Qj j) := fun j ↦
      perfect_cantorTranslate_iff.mpr
        (perfect_inter_isClopen_cantor (hP (enumV j).1.1).2 (PiNat.isClopen_wordCylinder (w' j)))
    let P_glued : Set (ℕ → Bool) := insert z₀ (⋃ j, Qj j)
    have hPg_closed : IsClosed P_glued := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
      obtain ⟨j₀, hxj₀⟩ := hD_part (fun hEq ↦ hx (Or.inl hEq))
      refine ⟨D j₀ \ Qj j₀, ?_, (PiNat.isClopen_wordCylinder (s j₀)).isOpen.sdiff
        (hQj_perf j₀).closed, ⟨hxj₀, fun hmem ↦ hx (Or.inr (mem_iUnion.mpr ⟨j₀, hmem⟩))⟩⟩
      rintro y ⟨hyD, hy_notQj⟩ hyP
      rcases mem_insert_iff.mp hyP with rfl | hyU
      · exact hz₀_not_D j₀ hyD
      · rcases mem_iUnion.mp hyU with ⟨k, hyk⟩
        exact hy_notQj (hD_disj (hQj_sub_D k hyk) hyD ▸ hyk)
    have hPg_perf : Perfect P_glued := ⟨hPg_closed, preperfect_iff_nhds.mpr fun x hx U hU ↦ by
      rcases mem_insert_iff.mp hx with rfl | hxU
      · obtain ⟨V, ⟨_, m, rfl⟩, hz₀V, hVU⟩ :=
          (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open
            (mem_interior_iff_mem_nhds.mpr hU) isOpen_interior
        have hcyl : PiNat.wordCylinder (PiNat.res z₀ m).reverse ⊆ U := by
          rw [PiNat.wordCylinder_reverse_res, PiNat.mem_cylinder_iff_eq.mp hz₀V]
          exact hVU.trans interior_subset
        have hres : (PiNat.res z₀ m).reverse = List.replicate m false := by
          rw [PiNat.reverse_res]; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [z₀]
        have hsubD : D m ⊆ U :=
          ((List.prefix_append (List.replicate m false) [true]).wordCylinder_subset).trans
            (hres ▸ hcyl)
        exact ⟨z m, ⟨hsubD (hQj_sub_D m (hz_Qj m)), Or.inr (mem_iUnion.mpr ⟨m, hz_Qj m⟩)⟩,
          fun hEq ↦ hz₀_not_D m (hEq ▸ hQj_sub_D m (hz_Qj m))⟩
      · rcases mem_iUnion.mp hxU with ⟨j, hxj⟩
        obtain ⟨y, ⟨hyU, hyQj⟩, hyx⟩ := preperfect_iff_nhds.mp (hQj_perf j).acc x hxj U hU
        exact ⟨y, ⟨hyU, Or.inr (mem_iUnion.mpr ⟨j, hyQj⟩)⟩, hyx⟩⟩
    obtain ⟨F, hF_fsig, hXF, hF_meag⟩ :=
      hPQ P_glued (range u) ⟨z₀, mem_insert _ _⟩ hPg_perf (countable_range u)
    obtain ⟨K, hK_closed, rfl⟩ := isFsigma_iff.mp hF_fsig
    refine ⟨⋃ m, K m, isFsigma_iff.mpr ⟨K, hK_closed, rfl⟩, hXF, fun n ↦ ?_⟩
    rw [preimage_iUnion]
    refine isMeagre_iUnion fun m ↦ ?_
    let Sm : Set (P n) := ((↑) : P n → ℕ → Bool) ⁻¹' K m
    refine (((hK_closed m).preimage continuous_subtype_val).isNowhereDense_iff.mpr
      (eq_empty_iff_forall_notMem.mpr fun q₀ hq₀ ↦ ?_)).isMeagre
    obtain ⟨O, hOo, hO_eq⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior Sm))
    have hq₀_O : q₀.1 ∈ O := by change q₀ ∈ ((↑) : P n → ℕ → Bool) ⁻¹' O; rwa [hO_eq]
    obtain ⟨V, ⟨_, d, rfl⟩, hq₀V, hVO⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open hq₀_O hOo
    let w₀ : List Bool := (PiNat.res q₀.1 d).reverse
    have hcyl_O : PiNat.wordCylinder w₀ ⊆ O := by
      rw [PiNat.wordCylinder_reverse_res, PiNat.mem_cylinder_iff_eq.mp hq₀V]; exact hVO
    obtain ⟨j, hj_eq⟩ := henumV ⟨(n, w₀), ⟨q₀.1, q₀.2, by
      rw [PiNat.wordCylinder_reverse_res]; exact PiNat.self_mem_cylinder _ _⟩⟩
    have hn_eq : (enumV j).1.1 = n := congr_arg (fun v : Valid ↦ v.1.1) hj_eq
    have hw_eq : (enumV j).1.2 = w₀ := congr_arg (fun v : Valid ↦ v.1.2) hj_eq
    have hRj_sub_Km : R j ⊆ K m := by
      intro y hyR
      obtain ⟨hyP', hyw⟩ := hR_sub j hyR
      rw [hn_eq] at hyP'; rw [hw_eq] at hyw
      have hy_int : (⟨y, hyP'⟩ : P n) ∈ interior Sm := by
        rw [← hO_eq]; exact hcyl_O hyw
      exact show y ∈ K m from interior_subset (s := Sm) hy_int
    let Zj := cantorTranslate (u j) P_glued
    have : CompactSpace Zj :=
      isCompact_iff_compactSpace.mp (isCompact_cantorTranslate_iff.mpr hPg_closed.isCompact)
    let Oj : Set Zj := ((↑) : Zj → ℕ → Bool) ⁻¹' cantorTranslate (u j) (D j)
    have hOj_open : IsOpen Oj := ((cantorXorHomeomorph (u j)).isOpen_image.mpr
      (PiNat.isClopen_wordCylinder (s j)).isOpen).preimage continuous_subtype_val
    have hOj_ne : Oj.Nonempty := ⟨⟨a j, mem_cantorTranslate_iff.mpr
      (by
        have hza : cantorXor (u j) (a j) = z j := by
          ext i; simp only [u, cantorXor_apply]; cases z j i <;> cases a j i <;> rfl
        rw [hza]; exact Or.inr (mem_iUnion.mpr ⟨j, hz_Qj j⟩))⟩,
      mem_cantorTranslate_iff.mpr (by
        have hza : cantorXor (u j) (a j) = z j := by
          ext i; simp only [u, cantorXor_apply]; cases z j i <;> cases a j i <;> rfl
        rw [hza]; exact hQj_sub_D j (hz_Qj j))⟩
    have hOj_sub : Oj ⊆ ((↑) : Zj → ℕ → Bool) ⁻¹' (⋃ r, K r) := by
      intro y hyOj
      have hyD : cantorXor (u j) y.1 ∈ D j := mem_cantorTranslate_iff.mp hyOj
      rcases mem_insert_iff.mp (mem_cantorTranslate_iff.mp y.2) with hEq | hyU
      · exact False.elim (hz₀_not_D j (hEq ▸ hyD))
      · rcases mem_iUnion.mp hyU with ⟨k, hyk⟩
        have hjk : k = j := hD_disj (hQj_sub_D k hyk) hyD
        subst hjk
        have hy_R : y.1 ∈ R k := by
          rcases hyk with ⟨r, hr, hr_eq⟩
          have hyr : y.1 = r := by
            have := congr_arg (cantorXor (u k)) hr_eq
            simpa using this.symm
          exact hyr ▸ hr
        exact mem_iUnion.mpr ⟨m, hRj_sub_Km hy_R⟩
    exact not_isMeagre_of_isOpen hOj_open hOj_ne ((hF_meag (u j) (mem_range_self j)).mono hOj_sub)

/-- Pol--Zakrzewski theorem (`SmallHM_final.tex`, lines 519 and 554): every totally imperfect
Hurewicz subset of a compact metrizable space (in particular of Cantor space `ℕ → Bool`) is
countably perfectly meager (`IsCountablyPerfectlyMeager`). -/
theorem IsHurewiczSet.isCountablyPerfectlyMeager_of_isTotallyImperfect {E : Type*}
    [TopologicalSpace E] [MetrizableSpace E] [CompactSpace E] {X : Set E}
    (hH : IsHurewiczSet X) (hTI : Descriptive.IsTotallyImperfect X) :
    IsCountablyPerfectlyMeager X := by
  classical
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  have hPM : IsPerfectlyMeager X := hH.isPerfectlyMeager_of_isTotallyImperfect hTI
  rw [isCountablyPerfectlyMeager_iff]
  intro P hP
  have hex_A : ∀ n : ℕ, ∃ An : Set E,
      An.Countable ∧ Disjoint An X ∧ Dense (((↑) : P n → E) ⁻¹' An) := fun n ↦ by
    have : CompactSpace (P n) := isCompact_iff_compactSpace.mp (hP n).2.closed.isCompact
    have : Nonempty (P n) := (hP n).1.to_subtype
    let Yn : Set (P n) := ((↑) : P n → E) ⁻¹' X
    have hYn_meag : IsMeagre Yn := isPerfectlyMeager_iff.mp hPM (P n) (hP n).1 (hP n).2
    have hYc_dense : Dense Ynᶜ := dense_of_mem_residual hYn_meag
    have : Nonempty (↑(Ynᶜ)) := hYc_dense.nonempty.to_subtype
    obtain ⟨sn, hsn_cnt, hsn_dense⟩ := exists_countable_dense (↑(Ynᶜ))
    let An : Set E := (fun z : ↑(Ynᶜ) ↦ z.1.1) '' sn
    refine ⟨An, hsn_cnt.image _, disjoint_left.mpr ?_, dense_iff_inter_open.mpr fun O hOo hOne ↦ ?_⟩
    · rintro _ ⟨z, -, rfl⟩ hxX
      exact z.2 hxX
    · obtain ⟨p, hpO, hpYc⟩ := hYc_dense.inter_open_nonempty O hOo hOne
      obtain ⟨z, hzO, hz_sn⟩ := hsn_dense.inter_open_nonempty
        (((↑) : ↑(Ynᶜ) → P n) ⁻¹' O) (hOo.preimage continuous_subtype_val) ⟨⟨p, hpYc⟩, hpO⟩
      exact ⟨z.1, hzO, ⟨z, hz_sn, rfl⟩⟩
  choose An hAn_cnt hAn_disj hAn_dense using hex_A
  let A : Set E := ⋃ n, An n
  have hA_cnt : A.Countable := countable_iUnion hAn_cnt
  have hAc_Gδ : IsGδ Aᶜ := isFsigma_iff_isGδ_compl.mp (isFsigma_of_countable hA_cnt)
  have hX_sub_Ac : X ⊆ Aᶜ := fun x hxX hxA ↦ by
    rcases mem_iUnion.mp hxA with ⟨n, hxn⟩
    exact disjoint_left.mp (hAn_disj n) hxn hxX
  obtain ⟨F, hF_fsig, hXF, hFAc⟩ :=
    isHurewiczSet_iff_forall_isGδ_exists_isFsigma.mp hH Aᶜ hAc_Gδ hX_sub_Ac
  obtain ⟨K, hK_closed, rfl⟩ := isFsigma_iff.mp hF_fsig
  refine ⟨⋃ m, K m, isFsigma_iff.mpr ⟨K, hK_closed, rfl⟩, hXF, fun n ↦ ?_⟩
  rw [preimage_iUnion]
  refine isMeagre_iUnion fun m ↦ ?_
  let Sm : Set (P n) := ((↑) : P n → E) ⁻¹' K m
  refine (((hK_closed m).preimage continuous_subtype_val).isNowhereDense_iff.mpr
    (eq_empty_iff_forall_notMem.mpr fun p hp_int ↦ ?_)).isMeagre
  obtain ⟨q, hq_int, hq_An⟩ :=
    (hAn_dense n).inter_open_nonempty (interior Sm) isOpen_interior ⟨p, hp_int⟩
  have hq_Km : q.1 ∈ K m := interior_subset (s := Sm) hq_int
  exact hFAc (mem_iUnion.mpr ⟨m, hq_Km⟩) (mem_iUnion.mpr ⟨n, hq_An⟩)

end CountablyPerfectlyMeagerAndPolZakrzewski

/-! ### 3. Non-everywhere-meager homeomorphic copies (`lem:em`) and Corollary 4.3 -/

section EverywhereMeagerConsequences

private lemma isMeagre_image_homeomorph {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (ψ : α ≃ₜ β) {S : Set α} (hS : IsMeagre S) : IsMeagre (ψ '' S) := by
  change (ψ '' S)ᶜ ∈ residual β
  have heq : (ψ '' S)ᶜ = ψ.symm ⁻¹' Sᶜ := by
    ext y; simp only [mem_compl_iff, mem_image, mem_preimage, not_exists, not_and]
    exact ⟨fun h hs ↦ h (ψ.symm y) hs (ψ.apply_symm_apply y),
      fun h x hx hxy ↦ h (hxy ▸ (ψ.symm_apply_apply x).symm ▸ hx)⟩
  rw [heq]
  exact tendsto_residual_of_isOpenMap ψ.symm.continuous ψ.symm.isOpenMap hS

private lemma infinite_oddNatSet : {k : ℕ | k % 2 = 1}.Infinite :=
  infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n + 1)
    (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega) (fun n ↦ by simp [Nat.add_mod])

/-- Lemma 4.2 (`\label{lem:em}`, `SmallHM_final.tex`, lines 522–542): if `X ⊆ ℕ → Bool` admits a
continuous map `f : X → (ℕ → Bool)` whose range is not meager in `ℕ → Bool`, then `X` has a
homeomorphic copy `Z ⊆ ℕ → Bool` that is not everywhere meager (`¬ IsEverywhereMeager Z`). -/
theorem exists_homeomorph_not_isEverywhereMeager_of_continuous_not_isMeagre
    {X : Set (ℕ → Bool)} {f : X → (ℕ → Bool)} (hf : Continuous f)
    (hnot_meag : ¬ IsMeagre (range f)) :
    ∃ Z : Set (ℕ → Bool), Nonempty (X ≃ₜ Z) ∧ ¬ IsEverywhereMeager Z := by
  let Y : Set ((ℕ → Bool) × (ℕ → Bool)) := range fun x : X ↦ (x.1, f x)
  let invY : Y → X := fun y ↦ ⟨y.1.1, by
    rcases y.2 with ⟨x, hEq⟩
    rw [← (Prod.mk.inj hEq).1]; exact x.2⟩
  let eXY : X ≃ₜ Y :=
    { toFun := fun x ↦ ⟨(x.1, f x), ⟨x, rfl⟩⟩
      invFun := invY
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext <| Prod.ext rfl <| by
        rcases y.2 with ⟨x, hEq⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
        have hx : invY y = x := Subtype.ext h1.symm
        exact (congr_arg f hx).trans h2
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.prodMk hf) _
      continuous_invFun := Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _ }
  let Z : Set (ℕ → Bool) := cantorSquareAddHomeomorph '' Y
  let eYZ : Y ≃ₜ Z := cantorSquareAddHomeomorph.image Y
  refine ⟨Z, ⟨eXY.trans eYZ⟩, fun hEM ↦ hnot_meag ?_⟩
  let b : Set ℕ := {k : ℕ | k % 2 = 1}
  have hm_b : IsMeagre ((fun (z : ℕ → Bool) (i : b) ↦ z i.1) '' Z) :=
    isEverywhereMeager_iff.mp hEM b infinite_oddNatSet
  let bIdx : ℕ → b := fun n ↦ ⟨2 * n + 1, by simp [b, Nat.add_mod]⟩
  let ψ_b : (b → Bool) ≃ₜ (ℕ → Bool) :=
    { toFun := fun g n ↦ g (bIdx n)
      invFun := fun y i ↦ y (i.1 / 2)
      left_inv := fun g ↦ funext fun ⟨k, hk⟩ ↦ by
        have hk_eq : 2 * (k / 2) + 1 = k := by simp [b] at hk; omega
        exact congr_arg g (Subtype.ext hk_eq)
      right_inv := fun y ↦ funext fun n ↦
        congr_arg y (by omega : (2 * n + 1) / 2 = n)
      continuous_toFun := continuous_pi fun n ↦ continuous_apply (bIdx n)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (i.1 / 2) }
  have himg_eq : ψ_b '' ((fun (z : ℕ → Bool) (i : b) ↦ z i.1) '' Z) = range f := by
    ext y; simp only [mem_image, mem_range, Z, Y]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, ⟨z, ⟨p, ⟨x, hp⟩, hz⟩, hg⟩, hy⟩
      subst hp hz hg hy
      refine ⟨x, funext fun n ↦ ?_⟩
      change f x n = cantorSquareAddHomeomorph (x.1, f x) (2 * n + 1)
      simp [cantorSquareAddHomeomorph_apply]
    · rintro ⟨x, hy⟩
      subst hy
      refine ⟨fun i ↦ cantorSquareAddHomeomorph (x.1, f x) i.1,
        ⟨cantorSquareAddHomeomorph (x.1, f x), ⟨(x.1, f x), ⟨x, rfl⟩, rfl⟩, rfl⟩,
        funext fun n ↦ ?_⟩
      change cantorSquareAddHomeomorph (x.1, f x) (2 * n + 1) = f x n
      simp [cantorSquareAddHomeomorph_apply]
  rw [← himg_eq]
  exact isMeagre_image_homeomorph ψ_b hm_b

/-- Corollary 4.3 (`SmallHM_final.tex`, lines 546–555, with the Theorem 2.1 hypothesis
`cov(𝒩) = 🄱 = 𝔠` invoked on line 552): under $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} =
\mathfrak{c}$, there exists a totally imperfect Hurewicz (and hence countably perfectly meager)
subset of `ℕ → Bool` that is not everywhere meager. -/
theorem exists_hurewicz_totallyImperfect_not_isEverywhereMeager
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠) :
    ∃ Y : Set (ℕ → Bool),
      IsHurewiczSet Y ∧
      Descriptive.IsTotallyImperfect Y ∧
      IsCountablyPerfectlyMeager Y ∧
      ¬ IsEverywhereMeager Y := by
  obtain ⟨X_sq, hH_sq, -, hTI_sq, hproj_sq, -, -, -⟩ := exists_hurewicz_master_cantorSquare hcov hb
  let X₀ : Set (ℕ → Bool) := cantorSquareAddHomeomorph '' X_sq
  have hH₀ : IsHurewiczSet X₀ :=
    (isHurewiczSet_image_homeomorph_iff cantorSquareAddHomeomorph).mpr hH_sq
  have hTI₀ : Descriptive.IsTotallyImperfect X₀ :=
    (Homeomorph.isTotallyImperfect_image_iff cantorSquareAddHomeomorph).mpr hTI_sq
  let f : X₀ → (ℕ → Bool) := fun x ↦ (cantorSquareAddHomeomorph.symm x.1).1
  have hf_cont : Continuous f :=
    continuous_fst.comp (cantorSquareAddHomeomorph.symm.continuous.comp continuous_subtype_val)
  have hf_range : range f = Set.univ := by
    refine eq_univ_iff_forall.mpr fun z ↦ ?_
    rcases hproj_sq.symm ▸ mem_univ z with ⟨p, hpX, rfl⟩
    refine ⟨⟨cantorSquareAddHomeomorph p, mem_image_of_mem _ hpX⟩, ?_⟩
    simp [f]
  have hnot_meag : ¬ IsMeagre (range f) := by
    rw [hf_range]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  obtain ⟨Y, ⟨e⟩, hnotEM⟩ :=
    exists_homeomorph_not_isEverywhereMeager_of_continuous_not_isMeagre hf_cont hnot_meag
  have hHY : IsHurewiczSet Y := (isHurewiczSet_of_homeomorph e).mp hH₀
  have hTIY : Descriptive.IsTotallyImperfect Y := by
    rw [Descriptive.isTotallyImperfect_iff]
    intro P hP hPne hPY
    have : CompactSpace P := isCompact_iff_compactSpace.mp hP.closed.isCompact
    let incl : P → Y := fun p ↦ ⟨p.1, hPY p.2⟩
    have hincl_cont : Continuous incl :=
      Continuous.subtype_mk continuous_subtype_val fun p ↦ hPY p.2
    have hincl_inj : Injective incl := fun p₁ p₂ h ↦
      Subtype.ext (congr_arg (Subtype.val : Y → ℕ → Bool) h)
    let φP : P → (ℕ → Bool) := fun p ↦ (e.symm (incl p)).1
    have hφP_cont : Continuous φP :=
      continuous_subtype_val.comp (e.symm.continuous.comp hincl_cont)
    have hφP_inj : Injective φP :=
      Subtype.val_injective.comp (e.symm.injective.comp hincl_inj)
    have hce : Topology.IsClosedEmbedding φP := hφP_cont.isClosedEmbedding hφP_inj
    obtain ⟨eP⟩ := nonempty_homeomorph_cantorSpace_iff_nonempty_perfect.mpr ⟨hPne, hP⟩
    obtain ⟨hQne, hQperf⟩ := nonempty_homeomorph_cantorSpace_iff_nonempty_perfect.mp
      ⟨hce.isEmbedding.toHomeomorph.symm.trans eP⟩
    refine Descriptive.isTotallyImperfect_iff.mp hTI₀ (range φP) hQperf hQne ?_
    rintro _ ⟨p, rfl⟩
    exact (e.symm (incl p)).2
  exact ⟨Y, hHY, hTIY, hHY.isCountablyPerfectlyMeager_of_isTotallyImperfect hTIY, hnotEM⟩

/-- Under the Continuum Hypothesis `Cardinal.continuum.{0} = Cardinal.aleph 1`, the literal
Corollary 4.3 hypothesis `cofNull = Cardinal.boundingNumber ∧ Cardinal.boundingNumber = 𝔠` holds
unconditionally. -/
theorem cofNull_eq_boundingNumber_and_continuum_of_ch
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    cofNull = Cardinal.boundingNumber ∧ Cardinal.boundingNumber = 𝔠 := by
  have hb : Cardinal.boundingNumber = 𝔠 :=
    le_antisymm Cardinal.boundingNumber_le_continuum
      (by rw [hCH]; exact Cardinal.aleph_one_le_boundingNumber)
  have hc : cofNull = 𝔠 :=
    le_antisymm cofNull_le_continuum (by rw [hCH]; exact aleph_one_le_cofNull)
  exact ⟨hc.trans hb.symm, hb⟩

/-- Continuum Hypothesis specialization of Corollary 4.3 (`SmallHM_final.tex`, lines 546–555). -/
theorem exists_hurewicz_totallyImperfect_not_isEverywhereMeager_of_ch
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ Y : Set (ℕ → Bool),
      IsHurewiczSet Y ∧
      Descriptive.IsTotallyImperfect Y ∧
      IsCountablyPerfectlyMeager Y ∧
      ¬ IsEverywhereMeager Y := by
  obtain ⟨hcov, hb⟩ := covNull_eq_boundingNumber_and_continuum_of_ch hCH
  exact exists_hurewicz_totallyImperfect_not_isEverywhereMeager hcov hb

/-! ### 4. Cardinal bound `#Z < 🄱 → IsEverywhereMeager Z` -/

private def eventuallyTrueSet : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∃ k₀ : ℕ, ∀ m ≥ k₀, x m = true}

private lemma countable_eventuallyTrueSet : eventuallyTrueSet.Countable := by
  let padTrue : List Bool → ℕ → Bool := fun w ↦ PiNat.prependWord w (fun _ ↦ true)
  refine (countable_range padTrue).mono fun x ⟨k₀, hxk₀⟩ ↦ ?_
  let w : List Bool := List.ofFn fun i : Fin k₀ ↦ x i
  refine ⟨w, funext fun m ↦ ?_⟩
  have hlen : w.length = k₀ := List.length_ofFn
  rcases lt_or_ge m k₀ with hlt | hge
  · change PiNat.prependWord w (fun _ ↦ true) m = x m
    rw [PiNat.prependWord_apply_of_lt (hlen ▸ hlt)]; simp [w]
  · change PiNat.prependWord w (fun _ ↦ true) m = x m
    rw [PiNat.prependWord_apply_of_le (hlen ▸ hge), hxk₀ m hge]

private def blockFalseSet (N₀ : ℕ) (f : ℕ → ℕ) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∀ n ≥ N₀, ∃ m ∈ Finset.Icc n (max n (f n)), x m = false}

private lemma isMeagre_iUnion_blockFalseSet (f : ℕ → ℕ) :
    IsMeagre (⋃ N₀ : ℕ, blockFalseSet N₀ f) := by
  refine isMeagre_iUnion fun N₀ ↦ ?_
  have hcl : IsClosed (blockFalseSet N₀ f) := by
    have heq : blockFalseSet N₀ f =
        ⋂ n : {n : ℕ // N₀ ≤ n},
          ⋃ m ∈ Finset.Icc n.1 (max n.1 (f n.1)), {x : ℕ → Bool | x m = false} := by
      ext x; simp [blockFalseSet]
    rw [heq]
    exact isClosed_iInter fun n ↦ (Finset.finite_toSet _).isClosed_biUnion fun m _ ↦
      isClosed_singleton.preimage (continuous_apply m)
  refine (hcl.isNowhereDense_iff.mpr ?_).isMeagre
  rw [eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  obtain ⟨V, ⟨z, k, rfl⟩, hx₀V, hVsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open
      hx₀ isOpen_interior
  have hcyl_eq : PiNat.cylinder z k = PiNat.cylinder x₀ k :=
    (PiNat.mem_cylinder_iff_eq.mp hx₀V).symm
  let y : ℕ → Bool := fun m ↦ if m < k then x₀ m else true
  have hy_cyl : y ∈ PiNat.cylinder z k := by
    rw [hcyl_eq, PiNat.mem_cylinder_iff]; intro m hm; simp [y, hm]
  obtain ⟨m, hm_Icc, hym⟩ :=
    (interior_subset (hVsub hy_cyl) : y ∈ blockFalseSet N₀ f) (max N₀ k) (le_max_left N₀ k)
  have hmk : k ≤ m := (le_max_right N₀ k).trans (Finset.mem_Icc.mp hm_Icc).1
  have hy_true : y m = true := by simp [y, Nat.not_lt.mpr hmk]
  exact Bool.false_ne_true (hym.symm.trans hy_true)

/-- Every subset `Z ⊆ ℕ → Bool` of cardinality strictly less than $\mathfrak{b}$
(`Cardinal.boundingNumber`) is meager in `ℕ → Bool` ($\mathfrak{b} \le \mathrm{non}(\mathcal{M})$).
-/
theorem isMeagre_of_card_lt_boundingNumber {Z : Set (ℕ → Bool)}
    (hcard : #Z < Cardinal.boundingNumber) : IsMeagre Z := by
  classical
  let Z' : Set (ℕ → Bool) := Z \ eventuallyTrueSet
  have hex_false : ∀ (z : Z') (n : ℕ), ∃ m : ℕ, n ≤ m ∧ z.1 m = false := fun z n ↦ by
    have hz_not : ¬ ∃ k₀ : ℕ, ∀ m ≥ k₀, z.1 m = true := z.2.2
    push Not at hz_not
    obtain ⟨m, hnm, hzm⟩ := hz_not n
    exact ⟨m, hnm, Bool.eq_false_iff.mpr hzm⟩
  let g : Z' → (ℕ → ℕ) := fun z n ↦ Nat.find (hex_false z n)
  have hcard_g : #(range g) < Cardinal.boundingNumber :=
    Cardinal.mk_range_le.trans_lt ((Cardinal.mk_le_mk_of_subset sdiff_subset).trans_lt hcard)
  obtain ⟨f, hf⟩ := Topology.isEventuallyBoundedSeq_iff.mp
    (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hcard_g)
  have hZ'_sub : Z' ⊆ ⋃ N₀ : ℕ, blockFalseSet N₀ f := fun z hz ↦ by
    let z' : Z' := ⟨z, hz⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hf (g z') (mem_range_self z'))
    refine mem_iUnion.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hspec := Nat.find_spec (hex_false z' n)
    have hle : g z' n ≤ f n := hN₀ n hn
    exact ⟨g z' n,
      Finset.mem_Icc.mpr ⟨hspec.1, hle.trans (le_max_right n (f n))⟩, hspec.2⟩
  refine (countable_eventuallyTrueSet.isMeagre.union (isMeagre_iUnion_blockFalseSet f)).mono ?_
  intro z hz
  by_cases hzt : z ∈ eventuallyTrueSet
  · exact Or.inl hzt
  · exact Or.inr (hZ'_sub ⟨hz, hzt⟩)

/-- Every subset `Y ⊆ ℕ → Bool` of cardinality strictly less than $\mathfrak{b}$
(`Cardinal.boundingNumber`) is everywhere meager (`IsEverywhereMeager Y`). -/
theorem isEverywhereMeager_of_card_lt_boundingNumber {Y : Set (ℕ → Bool)}
    (hcard : #Y < Cardinal.boundingNumber) : IsEverywhereMeager Y := by
  rw [isEverywhereMeager_iff]
  intro a ha
  have : Infinite a := ha.to_subtype
  let e_idx : ℕ ≃o a := Nat.Subtype.orderIsoOfNat a
  let ψ : (ℕ → Bool) ≃ₜ (a → Bool) :=
    { toFun := fun x i ↦ x (e_idx.symm i)
      invFun := fun g n ↦ g (e_idx n)
      left_inv := fun x ↦ funext fun n ↦ by simp
      right_inv := fun g ↦ funext fun i ↦ by simp
      continuous_toFun := continuous_pi fun i ↦ continuous_apply (e_idx.symm i)
      continuous_invFun := continuous_pi fun n ↦ continuous_apply (e_idx n) }
  let resA : (ℕ → Bool) → (a → Bool) := fun x i ↦ x i.1
  let Z : Set (ℕ → Bool) := (ψ.symm ∘ resA) '' Y
  have hZ_meag : IsMeagre Z :=
    isMeagre_of_card_lt_boundingNumber (Cardinal.mk_image_le.trans_lt hcard)
  have himg : ψ '' Z = resA '' Y := by
    ext g; simp [Z]
  rw [← himg]
  exact isMeagre_image_homeomorph ψ hZ_meag

end EverywhereMeagerConsequences

end Papers.arxiv_2406_12609
