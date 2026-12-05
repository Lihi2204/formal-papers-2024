module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Admissable sets do not exist
   for all parameters", arXiv:2403.00478, https://arxiv.org/abs/2403.00478. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00478.Types
public import Papers.arxiv_2403_00478.UpperBound

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Admissible Sets: Main Finiteness Theorem and Known Parameter Constructions

This module formalizes Section 1 and Section 4 of Luke
Pebody, *Admissible sets do not exist for all parameters* (`arXiv:2403.00478`): the coordinate
step-down constructions $S_1$ and $S_2$, the main theorem that only finitely many pairs $(m, w)$
with $4 \le w \le m - 2$ admit $I(m, w)$ admissible sets, the asymptotic refutation of Tyrrell's
$I(31k, 28k)$ family, explicit constructions of $I(m, 1)$, $I(m, 2)$, $I(m, 3)$, $I(m, m - 1)$,
and $I(m, m)$ admissible sets for all boundary parameters, and a counterexample/repair for the
Section 4 `type 123` typographical discrepancy.

## Main declarations

- `Papers.arxiv_2403_00478.dropLastVec`, `Papers.arxiv_2403_00478.stepDownZero`,
  `Papers.arxiv_2403_00478.stepDownNonzero`: coordinate-deletion maps sending an $I(n + 1, w)$
  admissible set to $I(n, w)$ and $I(n, w - 1)$ admissible sets (`isIAdmissible_stepDownZero`,
  `isIAdmissible_stepDownNonzero`).
- `finite_isIAdmissible_between_four_and_sub_two`: Theorem 1, proving finiteness of
  `{p : ℕ × ℕ | 4 ≤ p.2 ∧ p.2 + 2 ≤ p.1 ∧ ∃ A, IsIAdmissible p.1 p.2 A}`.
- `Papers.arxiv_2403_00478.eventually_not_isIAdmissible_31_28`: nonexistence of $I(31k, 28k)$
  admissible sets for sufficiently large $k$.
- `Papers.arxiv_2403_00478.monotypeSet`, `Papers.arxiv_2403_00478.isIAdmissible_type1`,
  `Papers.arxiv_2403_00478.isIAdmissible_type12`,
  `Papers.arxiv_2403_00478.isIAdmissible_type121`,
  `Papers.arxiv_2403_00478.subOneVec`, `Papers.arxiv_2403_00478.isIAdmissible_sub_one`,
  `Papers.arxiv_2403_00478.isIAdmissible_self`,
  `Papers.arxiv_2403_00478.exists_isIAdmissible_of_not_between`: constructions covering all
  parameters $0 < w \le m$ outside $4 \le w \le m - 2$.
- `Papers.arxiv_2403_00478.HasNatType`,
  `Papers.arxiv_2403_00478.not_isIAdmissible_natType123`: counterexample confirming that weight-3
  vectors of type `123` do not exist in $\{0, 1, 2\}^m$ for $m \ge 3$ (while `type 121` works).

## Source correspondence

Corresponds to Theorem 1 (`\label{T:main}`, `admissable.tex:98-100`) and Section 4
(`admissable.tex:256-309`) of `arXiv:2403.00478`.

## Formalization Notes

- Section 4 (`admissable.tex:270`) writes $I((m - w) - 4, 4)$ in the proof of Theorem 1; the
  iterated step-down construction $S_2$ ($w - 4$ steps) yields $I(m - w + 4, 4)$, giving
  $m - w + 4 < C_1$.
- Section 4 (`admissable.tex:285`) refers to vectors of weight $3$ and type `123`, whereas the
  Abstract (`admissable.tex:63-64`) correctly gives type `121` (since vector entries lie in
  $\{0, 1, 2\}$). `not_isIAdmissible_natType123` records the empty-set counterexample for `123`,
  and `isIAdmissible_type121` proves the `121` construction for all $m$.
-/

@[expose] public section

namespace Papers.arxiv_2403_00478

/-! ### 1. Step-Down Reductions $S_1$ and $S_2$ -/

section StepDown

/-- Projection of a vector in `{0, 1, 2}^(n + 1)` onto its first `n` coordinates. -/
def dropLastVec {n : ℕ} (v : Fin (n + 1) → Fin 3) : Fin n → Fin 3 :=
  fun i ↦ v i.castSucc

/-- Definitional equality for `dropLastVec`. -/
lemma dropLastVec_def {n : ℕ} (v : Fin (n + 1) → Fin 3) :
    dropLastVec v = fun i ↦ v i.castSucc := rfl

/-- Evaluation of `dropLastVec`. -/
@[simp, grind =]
lemma dropLastVec_apply {n : ℕ} (v : Fin (n + 1) → Fin 3) (i : Fin n) :
    dropLastVec v i = v i.castSucc := rfl

/-- The subset $S_1$ obtained from `A` by restricting vectors with last coordinate `0` to the first
`n` coordinates. -/
def stepDownZero {n : ℕ} (A : Finset (Fin (n + 1) → Fin 3)) : Finset (Fin n → Fin 3) :=
  (A.filter (fun v ↦ v (Fin.last n) = 0)).image dropLastVec

/-- Definitional equality for `stepDownZero`. -/
lemma stepDownZero_def {n : ℕ} (A : Finset (Fin (n + 1) → Fin 3)) :
    stepDownZero A = (A.filter (fun v ↦ v (Fin.last n) = 0)).image dropLastVec := rfl

/-- The subset $S_2$ obtained from `A` by restricting vectors with nonzero last coordinate to the
first `n` coordinates. -/
def stepDownNonzero {n : ℕ} (A : Finset (Fin (n + 1) → Fin 3)) : Finset (Fin n → Fin 3) :=
  (A.filter (fun v ↦ v (Fin.last n) ≠ 0)).image dropLastVec

/-- Definitional equality for `stepDownNonzero`. -/
lemma stepDownNonzero_def {n : ℕ} (A : Finset (Fin (n + 1) → Fin 3)) :
    stepDownNonzero A = (A.filter (fun v ↦ v (Fin.last n) ≠ 0)).image dropLastVec := rfl

/-- Membership characterization for `stepDownZero`. -/
@[simp, grind =]
lemma mem_stepDownZero {n : ℕ} {A : Finset (Fin (n + 1) → Fin 3)} {u : Fin n → Fin 3} :
    u ∈ stepDownZero A ↔ ∃ v ∈ A, v (Fin.last n) = 0 ∧ dropLastVec v = u := by
  rw [stepDownZero_def, Finset.mem_image]
  simp only [Finset.mem_filter, and_assoc]

/-- Membership characterization for `stepDownNonzero`. -/
@[simp, grind =]
lemma mem_stepDownNonzero {n : ℕ} {A : Finset (Fin (n + 1) → Fin 3)} {u : Fin n → Fin 3} :
    u ∈ stepDownNonzero A ↔ ∃ v ∈ A, v (Fin.last n) ≠ 0 ∧ dropLastVec v = u := by
  rw [stepDownNonzero_def, Finset.mem_image]
  simp only [Finset.mem_filter, and_assoc]

private lemma vecSupp_map_castSucc_eq {n : ℕ} {v : Fin (n + 1) → Fin 3}
    (hv : v (Fin.last n) = 0) :
    (vecSupp (dropLastVec v)).map Fin.castSuccEmb = vecSupp v := by
  ext j
  simp only [Finset.mem_map, mem_vecSupp, dropLastVec_apply, Fin.castSuccEmb_apply]
  refine ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi, fun hj ↦ ?_⟩
  by_cases hlast : j = Fin.last n
  · subst hlast; exact absurd hv hj
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
    exact ⟨i, hj, rfl⟩

private lemma vecSupp_map_castSucc_erase_eq {n : ℕ} {v : Fin (n + 1) → Fin 3} :
    (vecSupp (dropLastVec v)).map Fin.castSuccEmb = (vecSupp v).erase (Fin.last n) := by
  ext j
  simp only [Finset.mem_map, mem_vecSupp, dropLastVec_apply, Fin.castSuccEmb_apply,
    Finset.mem_erase]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Fin.castSucc_ne_last i, hi⟩
  · rintro ⟨hne, hj⟩
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact ⟨i, hj, rfl⟩

private lemma last_notMem_map_castSucc {n : ℕ} (S : Finset (Fin n)) :
    Fin.last n ∉ S.map Fin.castSuccEmb := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact Fin.castSucc_ne_last i hi

private lemma isThreeClash_of_dropLastVec_zero {n : ℕ} {v₁ v₂ v₃ : Fin (n + 1) → Fin 3}
    (h₁ : v₁ (Fin.last n) = 0) (h₂ : v₂ (Fin.last n) = 0) (h₃ : v₃ (Fin.last n) = 0)
    (hc : IsThreeClash (dropLastVec v₁) (dropLastVec v₂) (dropLastVec v₃)) :
    IsThreeClash v₁ v₂ v₃ := by
  refine ⟨fun h ↦ hc.1 (congrArg dropLastVec h),
    fun h ↦ hc.2.1 (congrArg dropLastVec h),
    fun h ↦ hc.2.2.1 (congrArg dropLastVec h), fun j ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i ↦ hc.2.2.2 i) j
  rw [h₁, h₂, h₃]
  decide

private lemma isThreeClash_of_dropLastVec_nonzero {n : ℕ} {v₁ v₂ v₃ : Fin (n + 1) → Fin 3}
    (h₁ : v₁ (Fin.last n) ≠ 0) (h₂ : v₂ (Fin.last n) ≠ 0) (h₃ : v₃ (Fin.last n) ≠ 0)
    (hc : IsThreeClash (dropLastVec v₁) (dropLastVec v₂) (dropLastVec v₃)) :
    IsThreeClash v₁ v₂ v₃ := by
  refine ⟨fun h ↦ hc.1 (congrArg dropLastVec h),
    fun h ↦ hc.2.1 (congrArg dropLastVec h),
    fun h ↦ hc.2.2.1 (congrArg dropLastVec h), fun j ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i ↦ hc.2.2.2 i) j
  exact (isClashCoord_iff_cases _ _ _).mpr (Or.inr (Or.inl ⟨h₁, h₂, h₃⟩))

/-- Restricting an `I(n + 1, w)` admissible set to vectors with `0` in the last coordinate yields
an `I(n, w)` admissible set. -/
theorem isIAdmissible_stepDownZero {n w : ℕ} {A : Finset (Fin (n + 1) → Fin 3)}
    (hA : IsIAdmissible (n + 1) w A) :
    IsIAdmissible n w (stepDownZero A) := by
  have hI : IsI n w (stepDownZero A) := by
    rw [isI_iff]
    constructor
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rcases Finset.mem_filter.mp hv with ⟨hvA, hv0⟩
      rw [← Finset.card_map Fin.castSuccEmb, vecSupp_map_castSucc_eq hv0]
      exact hA.1.1 v hvA
    · intro S hS
      let S' : Finset (Fin (n + 1)) := S.map Fin.castSuccEmb
      have hS'card : S'.card = w := (Finset.card_map Fin.castSuccEmb).trans hS
      obtain ⟨v, ⟨hvA, hvS'⟩, hvuniq⟩ := hA.1.2 S' hS'card
      have hv0 : v (Fin.last n) = 0 := by
        by_contra hne
        have hmem : Fin.last n ∈ S' := hvS' ▸ (mem_vecSupp.mpr hne)
        exact last_notMem_map_castSucc S hmem
      have humem : dropLastVec v ∈ stepDownZero A :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, hv0⟩, rfl⟩
      have husupp : vecSupp (dropLastVec v) = S := by
        apply Finset.map_injective Fin.castSuccEmb
        exact (vecSupp_map_castSucc_eq hv0).trans hvS'
      refine ⟨dropLastVec v, ⟨humem, husupp⟩, ?_⟩
      rintro u ⟨huA, huS⟩
      rcases Finset.mem_image.mp huA with ⟨v', hv', rfl⟩
      rcases Finset.mem_filter.mp hv' with ⟨hv'A, hv'0⟩
      have hv'S' : vecSupp v' = S' := by
        rw [← vecSupp_map_castSucc_eq hv'0, huS]
      rw [hvuniq v' ⟨hv'A, hv'S'⟩]
  rw [isIAdmissible_iff_no_threeClash hI]
  intro u₁ hu₁ u₂ hu₂ u₃ hu₃ hc
  rcases Finset.mem_image.mp hu₁ with ⟨v₁, hv₁, rfl⟩
  rcases Finset.mem_image.mp hu₂ with ⟨v₂, hv₂, rfl⟩
  rcases Finset.mem_image.mp hu₃ with ⟨v₃, hv₃, rfl⟩
  rcases Finset.mem_filter.mp hv₁ with ⟨hv₁A, hv₁0⟩
  rcases Finset.mem_filter.mp hv₂ with ⟨hv₂A, hv₂0⟩
  rcases Finset.mem_filter.mp hv₃ with ⟨hv₃A, hv₃0⟩
  exact hA.2.2 v₁ hv₁A v₂ hv₂A v₃ hv₃A (isThreeClash_of_dropLastVec_zero hv₁0 hv₂0 hv₃0 hc)

/-- Restricting an `I(n + 1, w)` admissible set (`0 < w`) to vectors with nonzero last coordinate
yields an `I(n, w - 1)` admissible set. -/
theorem isIAdmissible_stepDownNonzero {n w : ℕ} (hw : 0 < w)
    {A : Finset (Fin (n + 1) → Fin 3)} (hA : IsIAdmissible (n + 1) w A) :
    IsIAdmissible n (w - 1) (stepDownNonzero A) := by
  have hI : IsI n (w - 1) (stepDownNonzero A) := by
    rw [isI_iff]
    constructor
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rcases Finset.mem_filter.mp hv with ⟨hvA, hvne⟩
      have hcard := hA.1.1 v hvA
      rw [← Finset.card_map Fin.castSuccEmb, vecSupp_map_castSucc_erase_eq,
        Finset.card_erase_of_mem (mem_vecSupp.mpr hvne), hcard]
    · intro S hS
      let S' : Finset (Fin (n + 1)) :=
        (S.map Fin.castSuccEmb).cons (Fin.last n) (last_notMem_map_castSucc S)
      have hS'card : S'.card = w := by
        rw [Finset.card_cons, Finset.card_map, hS]
        omega
      obtain ⟨v, ⟨hvA, hvS'⟩, hvuniq⟩ := hA.1.2 S' hS'card
      have hvne : v (Fin.last n) ≠ 0 := by
        rw [← mem_vecSupp, hvS']
        exact Finset.mem_cons_self _ _
      have humem : dropLastVec v ∈ stepDownNonzero A :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, hvne⟩, rfl⟩
      have husupp : vecSupp (dropLastVec v) = S := by
        apply Finset.map_injective Fin.castSuccEmb
        rw [vecSupp_map_castSucc_erase_eq, hvS']
        exact Finset.erase_cons (last_notMem_map_castSucc S)
      refine ⟨dropLastVec v, ⟨humem, husupp⟩, ?_⟩
      rintro u ⟨huA, huS⟩
      rcases Finset.mem_image.mp huA with ⟨v', hv', rfl⟩
      rcases Finset.mem_filter.mp hv' with ⟨hv'A, hv'ne⟩
      have hv'S' : vecSupp v' = S' := by
        have hmap := vecSupp_map_castSucc_erase_eq (v := v')
        rw [huS] at hmap
        have hlast : Fin.last n ∈ vecSupp v' := mem_vecSupp.mpr hv'ne
        rw [← Finset.insert_erase hlast, ← hmap]
        exact (Finset.cons_eq_insert (Fin.last n) (S.map Fin.castSuccEmb)
          (last_notMem_map_castSucc S)).symm
      rw [hvuniq v' ⟨hv'A, hv'S'⟩]
  rw [isIAdmissible_iff_no_threeClash hI]
  intro u₁ hu₁ u₂ hu₂ u₃ hu₃ hc
  rcases Finset.mem_image.mp hu₁ with ⟨v₁, hv₁, rfl⟩
  rcases Finset.mem_image.mp hu₂ with ⟨v₂, hv₂, rfl⟩
  rcases Finset.mem_image.mp hu₃ with ⟨v₃, hv₃, rfl⟩
  rcases Finset.mem_filter.mp hv₁ with ⟨hv₁A, hv₁ne⟩
  rcases Finset.mem_filter.mp hv₂ with ⟨hv₂A, hv₂ne⟩
  rcases Finset.mem_filter.mp hv₃ with ⟨hv₃A, hv₃ne⟩
  exact hA.2.2 v₁ hv₁A v₂ hv₂A v₃ hv₃A (isThreeClash_of_dropLastVec_nonzero hv₁ne hv₂ne hv₃ne hc)

/-- Iterated `S₁` step-down: if an `I(m, w)` admissible set exists and `k ≤ m`, then an
`I(m - k, w)` admissible set exists. -/
theorem exists_isIAdmissible_sub_left :
    ∀ k m w : ℕ, k ≤ m →
      (∃ A : Finset (Fin m → Fin 3), IsIAdmissible m w A) →
      ∃ B : Finset (Fin (m - k) → Fin 3), IsIAdmissible (m - k) w B
  | 0, m, _, _, h => by simpa using h
  | k + 1, 0, _, hk, _ => by omega
  | k + 1, m + 1, w, hk, ⟨A, hA⟩ => by
    have hstep : ∃ B, IsIAdmissible m w B := ⟨stepDownZero A, isIAdmissible_stepDownZero hA⟩
    rw [Nat.succ_sub_succ_eq_sub]
    exact exists_isIAdmissible_sub_left k m w (by omega) hstep

/-- Iterated `S₂` step-down: if an `I(m, w)` admissible set exists with `k ≤ m` and `k ≤ w`,
then an `I(m - k, w - k)` admissible set exists. -/
theorem exists_isIAdmissible_sub_both :
    ∀ k m w : ℕ, k ≤ m → k ≤ w →
      (∃ A : Finset (Fin m → Fin 3), IsIAdmissible m w A) →
      ∃ B : Finset (Fin (m - k) → Fin 3), IsIAdmissible (m - k) (w - k) B
  | 0, m, w, _, _, h => by simpa using h
  | k + 1, 0, _, hkm, _, _ => by omega
  | k + 1, _, 0, _, hkw, _ => by omega
  | k + 1, m + 1, w + 1, hkm, hkw, ⟨A, hA⟩ => by
    have hstep : ∃ B, IsIAdmissible m w B :=
      ⟨stepDownNonzero A, isIAdmissible_stepDownNonzero (Nat.succ_pos w) hA⟩
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
    exact exists_isIAdmissible_sub_both k m w (by omega) (by omega) hstep

end StepDown

/-! ### 2. Main Finiteness Theorem (Theorem 1) and Asymptotic $I(31k, 28k)$ Bound -/

section MainTheorem

/-- Quantitative bound on `m - w + 4` for any `I(m, w)` admissible set with `4 ≤ w ≤ m`. -/
theorem sub_add_four_lt_ramseyFourTypeBound {m w : ℕ} (hw : 4 ≤ w) (hwm : w ≤ m)
    (h : ∃ A : Finset (Fin m → Fin 3), IsIAdmissible m w A) :
    m - w + 4 < ramseyFourTypeBound := by
  have hB : ∃ B : Finset (Fin (m - (w - 4)) → Fin 3),
      IsIAdmissible (m - (w - 4)) (w - (w - 4)) B :=
    exists_isIAdmissible_sub_both (w - 4) m w (by omega) (by omega) h
  have hm_eq : m - (w - 4) = m - w + 4 := by omega
  have hw_eq : w - (w - 4) = 4 := by omega
  rw [hm_eq, hw_eq] at hB
  by_contra hge
  exact no_isIAdmissible_four_of_le_hypergraphRamsey (Nat.le_of_not_lt hge) hB

/-- Quantitative bound on `w + 2` for any `I(m, w)` admissible set with `w + 2 ≤ m`. -/
theorem add_two_lt_ramseyThreeTripleBound {m w : ℕ} (hwm : w + 2 ≤ m)
    (h : ∃ A : Finset (Fin m → Fin 3), IsIAdmissible m w A) :
    w + 2 < ramseyThreeTripleBound := by
  have hB : ∃ B : Finset (Fin (m - (m - (w + 2))) → Fin 3),
      IsIAdmissible (m - (m - (w + 2))) w B :=
    exists_isIAdmissible_sub_left (m - (w + 2)) m w (by omega) h
  have hm_eq : m - (m - (w + 2)) = w + 2 := by omega
  have hw_eq : w = (w + 2) - 2 := by omega
  rw [hm_eq, hw_eq] at hB
  by_contra hge
  exact no_isIAdmissible_sub_two_of_le_hypergraphRamsey (Nat.le_of_not_lt hge) hB

/-- There exist only finitely many pairs `(m, w)` with `4 ≤ w ≤ m - 2` for which an `I(m, w)`
admissible set exists. -/
theorem finite_isIAdmissible_between_four_and_sub_two :
    Set.Finite
      {p : ℕ × ℕ | 4 ≤ p.2 ∧ p.2 + 2 ≤ p.1 ∧
        ∃ A : Finset (Fin p.1 → Fin 3), IsIAdmissible p.1 p.2 A} := by
  refine ((Finset.range (ramseyFourTypeBound + ramseyThreeTripleBound)).product
    (Finset.range ramseyThreeTripleBound)).finite_toSet.subset ?_
  rintro ⟨m, w⟩ ⟨hw4, hwm, hex⟩
  have h1 : m - w + 4 < ramseyFourTypeBound :=
    sub_add_four_lt_ramseyFourTypeBound hw4 (by omega) hex
  have h2 : w + 2 < ramseyThreeTripleBound :=
    add_two_lt_ramseyThreeTripleBound hwm hex
  have hlt1 : m < ramseyFourTypeBound + ramseyThreeTripleBound := by omega
  have hlt2 : w < ramseyThreeTripleBound := by omega
  simpa [Finset.mem_coe] using ⟨hlt1, hlt2⟩

/-- Nonexistence of `I(31k, 28k)` admissible sets for all sufficiently large `k`. -/
theorem eventually_not_isIAdmissible_31_28 :
    ∃ K : ℕ, ∀ k ≥ K,
      ¬ ∃ A : Finset (Fin (31 * k) → Fin 3), IsIAdmissible (31 * k) (28 * k) A := by
  refine ⟨ramseyThreeTripleBound + 1, fun k hk hex ↦ ?_⟩
  have h2 := add_two_lt_ramseyThreeTripleBound (by omega : 28 * k + 2 ≤ 31 * k) hex
  omega

end MainTheorem

/-! ### 3. Known Constructions for Parameters Outside $4 \le w \le m - 2$ -/

section KnownConstructions

/-- The set of all vectors in `{0, 1, 2}^m` of support size `w` and prefix type `t`. -/
noncomputable def monotypeSet {m k : ℕ} (w : ℕ) (t : Fin k → Fin 3) :
    Finset (Fin m → Fin 3) :=
  @Finset.filter (Fin m → Fin 3) (fun v ↦ (vecSupp v).card = w ∧ HasType t v)
    (Classical.decPred _) Finset.univ

/-- Definitional equality for `monotypeSet`. -/
lemma monotypeSet_def {m k : ℕ} (w : ℕ) (t : Fin k → Fin 3) :
    monotypeSet (m := m) w t =
      @Finset.filter (Fin m → Fin 3) (fun v ↦ (vecSupp v).card = w ∧ HasType t v)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `monotypeSet`. -/
@[simp, grind =]
lemma mem_monotypeSet {m k : ℕ} {w : ℕ} {t : Fin k → Fin 3} {v : Fin m → Fin 3} :
    v ∈ monotypeSet w t ↔ (vecSupp v).card = w ∧ HasType t v := by
  rw [monotypeSet_def]
  simp

private noncomputable def vecOfTypeAndSupp {m w : ℕ} (t : Fin w → Fin 3)
    (S : Finset (Fin m)) (hS : S.card = w) : Fin m → Fin 3 := by
  classical
  exact fun j ↦ if h : ∃ i : Fin w, S.orderEmbOfFin hS i = j then t h.choose else 0

private lemma range_orderEmbOfFin_eq {m w : ℕ} (S : Finset (Fin m)) (hS : S.card = w) :
    Finset.univ.map (S.orderEmbOfFin hS).toEmbedding = S :=
  Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ let ⟨i, _, hi⟩ := Finset.mem_map.mp hx; hi ▸ Finset.orderEmbOfFin_mem S hS i)
    (by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hS])

private lemma vecSupp_vecOfTypeAndSupp {m w : ℕ} {t : Fin w → Fin 3} (ht : ∀ i, t i ≠ 0)
    (S : Finset (Fin m)) (hS : S.card = w) :
    vecSupp (vecOfTypeAndSupp t S hS) = S := by
  classical
  ext j
  simp only [mem_vecSupp, vecOfTypeAndSupp]
  split_ifs with h
  · exact ⟨fun _ ↦ h.choose_spec ▸ Finset.orderEmbOfFin_mem S hS h.choose, fun _ ↦ ht _⟩
  · refine ⟨fun h0 ↦ absurd rfl h0, fun hjS ↦ ?_⟩
    exfalso
    apply h
    have hmem : j ∈ Finset.univ.map (S.orderEmbOfFin hS).toEmbedding := by
      rwa [range_orderEmbOfFin_eq S hS]
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
    exact ⟨i, hi⟩

private lemma orderEmb_castLE_eq {m w : ℕ} {v : Fin m → Fin 3} {S : Finset (Fin m)}
    (hS : S.card = w) (hsupp : vecSupp v = S) (hcard : w ≤ (vecSupp v).card) (i : Fin w) :
    (vecSupp v).orderEmbOfFin rfl (Fin.castLE hcard i) = S.orderEmbOfFin hS i := by
  let f : Fin w → Fin m := fun a ↦ (vecSupp v).orderEmbOfFin rfl (Fin.castLE hcard a)
  have hf_mem : ∀ a, f a ∈ S := fun a ↦ by
    rw [← hsupp]
    exact Finset.orderEmbOfFin_mem _ rfl _
  have hf_mono : StrictMono f := fun a b hab ↦
    ((vecSupp v).orderEmbOfFin rfl).strictMono hab
  exact congrFun (Finset.orderEmbOfFin_unique hS hf_mem hf_mono) i

private lemma hasType_vecOfTypeAndSupp {m w : ℕ} {t : Fin w → Fin 3} (ht : ∀ i, t i ≠ 0)
    (S : Finset (Fin m)) (hS : S.card = w) :
    HasType t (vecOfTypeAndSupp t S hS) := by
  classical
  have hsupp : vecSupp (vecOfTypeAndSupp t S hS) = S := vecSupp_vecOfTypeAndSupp ht S hS
  have hcard : w ≤ (vecSupp (vecOfTypeAndSupp t S hS)).card := by rw [hsupp, hS]
  refine ⟨hcard, fun i ↦ ?_⟩
  rw [orderEmb_castLE_eq hS hsupp hcard i]
  dsimp only [vecOfTypeAndSupp]
  split_ifs with hex
  · exact congrArg t ((S.orderEmbOfFin hS).injective hex.choose_spec)
  · exact absurd ⟨i, rfl⟩ hex

private lemma eq_vecOfTypeAndSupp {m w : ℕ} {t : Fin w → Fin 3} (ht : ∀ i, t i ≠ 0)
    {S : Finset (Fin m)} (hS : S.card = w) {v : Fin m → Fin 3}
    (hvS : vecSupp v = S) (hvt : HasType t v) :
    v = vecOfTypeAndSupp t S hS := by
  classical
  funext j
  by_cases hj : j ∈ S
  · have hmem : j ∈ Finset.univ.map (S.orderEmbOfFin hS).toEmbedding := by
      rwa [range_orderEmbOfFin_eq S hS]
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
    subst hi
    have hemb := orderEmb_castLE_eq hS hvS hvt.1 i
    have hvi : v (S.orderEmbOfFin hS i) = t i := by
      rw [← hemb]
      exact hvt.2 i
    have hvi' : vecOfTypeAndSupp t S hS (S.orderEmbOfFin hS i) = t i := by
      dsimp only [vecOfTypeAndSupp]
      split_ifs with hex
      · exact congrArg t ((S.orderEmbOfFin hS).injective hex.choose_spec)
      · exact absurd ⟨i, rfl⟩ hex
    exact hvi.trans hvi'.symm
  · have h1 : v j = 0 := by by_contra hne; exact hj (hvS ▸ mem_vecSupp.mpr hne)
    have h2 : vecOfTypeAndSupp t S hS j = 0 := by
      by_contra hne
      exact hj ((vecSupp_vecOfTypeAndSupp ht S hS) ▸ mem_vecSupp.mpr hne)
    exact h1.trans h2.symm

/-- For any nonzero type `t : Fin w → Fin 3`, `monotypeSet w t` is an `I(m, w)` set. -/
theorem isI_monotypeSet {m w : ℕ} {t : Fin w → Fin 3} (ht : ∀ i, t i ≠ 0) :
    IsI m w (monotypeSet w t) := by
  rw [isI_iff]
  constructor
  · intro v hv
    exact (mem_monotypeSet.mp hv).1
  · intro S hS
    refine ⟨vecOfTypeAndSupp t S hS, ⟨mem_monotypeSet.mpr ⟨by
      rw [vecSupp_vecOfTypeAndSupp ht S hS, hS], hasType_vecOfTypeAndSupp ht S hS⟩,
      vecSupp_vecOfTypeAndSupp ht S hS⟩, ?_⟩
    rintro v ⟨hvA, hvS⟩
    exact eq_vecOfTypeAndSupp ht hS hvS (mem_monotypeSet.mp hvA).2

/-- Weight-`1` type `1`. -/
def type1 : Fin 1 → Fin 3 := ![1]

/-- Weight-`2` type `12`. -/
def type12 : Fin 2 → Fin 3 := ![1, 2]

/-- Weight-`3` type `121`. -/
def type121 : Fin 3 → Fin 3 := ![1, 2, 1]

/-- Definitional equality for `type1`. -/
lemma type1_def : type1 = ![1] := rfl

/-- Definitional equality for `type12`. -/
lemma type12_def : type12 = ![1, 2] := rfl

/-- Definitional equality for `type121`. -/
lemma type121_def : type121 = ![1, 2, 1] := rfl

private lemma mem_vecSupp_iff_exists_emb {m : ℕ} {v : Fin m → Fin 3} {j : Fin m} :
    j ∈ vecSupp v ↔ ∃ k : Fin (vecSupp v).card, (vecSupp v).orderEmbOfFin rfl k = j := by
  constructor
  · intro hj
    have hmem : j ∈ Finset.univ.map ((vecSupp v).orderEmbOfFin rfl).toEmbedding := by
      rwa [range_orderEmbOfFin_eq (vecSupp v) rfl]
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmem
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact Finset.orderEmbOfFin_mem _ rfl k

private lemma eq_zero_of_ne_emb_one {m : ℕ} {v : Fin m → Fin 3} (hc : (vecSupp v).card = 1)
    {j : Fin m} (h0 : j ≠ (vecSupp v).orderEmbOfFin rfl ⟨0, by omega⟩) :
    v j = 0 := by
  by_contra hne
  obtain ⟨k, rfl⟩ := mem_vecSupp_iff_exists_emb.mp (mem_vecSupp.mpr hne)
  have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by have := k.2; omega)
  exact h0 (congrArg _ hk0)

private lemma eq_zero_of_ne_emb_two {m : ℕ} {v : Fin m → Fin 3} (hc : (vecSupp v).card = 2)
    {j : Fin m}
    (h0 : j ≠ (vecSupp v).orderEmbOfFin rfl ⟨0, by omega⟩)
    (h1 : j ≠ (vecSupp v).orderEmbOfFin rfl ⟨1, by omega⟩) :
    v j = 0 := by
  by_contra hne
  obtain ⟨k, rfl⟩ := mem_vecSupp_iff_exists_emb.mp (mem_vecSupp.mpr hne)
  have hlt : k.1 = 0 ∨ k.1 = 1 := by have := k.2; omega
  rcases hlt with hk | hk
  · exact h0 (congrArg _ (Fin.ext hk))
  · exact h1 (congrArg _ (Fin.ext hk))

private lemma eq_zero_of_ne_emb_three {m : ℕ} {v : Fin m → Fin 3} (hc : (vecSupp v).card = 3)
    {j : Fin m}
    (h0 : j ≠ (vecSupp v).orderEmbOfFin rfl ⟨0, by omega⟩)
    (h1 : j ≠ (vecSupp v).orderEmbOfFin rfl ⟨1, by omega⟩)
    (h2 : j ≠ (vecSupp v).orderEmbOfFin rfl ⟨2, by omega⟩) :
    v j = 0 := by
  by_contra hne
  obtain ⟨k, rfl⟩ := mem_vecSupp_iff_exists_emb.mp (mem_vecSupp.mpr hne)
  have hlt : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by have := k.2; omega
  rcases hlt with hk | hk | hk
  · exact h0 (congrArg _ (Fin.ext hk))
  · exact h1 (congrArg _ (Fin.ext hk))
  · exact h2 (congrArg _ (Fin.ext hk))

private lemma isClashCoord_one_zero_eq {z : Fin 3} (h : IsClashCoord 1 0 z) : z = 1 := by
  fin_cases z <;> first | rfl | exact absurd h (by decide)

private lemma isClashCoord_two_zero_eq {z : Fin 3} (h : IsClashCoord 2 0 z) : z = 2 := by
  fin_cases z <;> first | rfl | exact absurd h (by decide)

private lemma isClashCoord_zero_two_eq {z : Fin 3} (h : IsClashCoord 0 2 z) : z = 2 := by
  fin_cases z <;> first | rfl | exact absurd h (by decide)

private lemma not_isClashCoord_x_zero_zero {x : Fin 3} (hx : x ≠ 0) (h : IsClashCoord x 0 0) :
    False := by
  fin_cases x
  · exact absurd rfl hx
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private lemma one_active_not_isThreeClash {m : ℕ} {a b c : Fin m → Fin 3} {i₀ : Fin m}
    (hcl : IsThreeClash a b c) (ha : i₀ ∈ vecSupp a)
    (hb : i₀ ∉ vecSupp b) (hc : i₀ ∉ vecSupp c) : False := by
  have hai : a i₀ ≠ 0 := mem_vecSupp.mp ha
  have hbi : b i₀ = 0 := by by_contra hne; exact hb (mem_vecSupp.mpr hne)
  have hci : c i₀ = 0 := by by_contra hne; exact hc (mem_vecSupp.mpr hne)
  have hcoord := hcl.2.2.2 i₀
  rw [hbi, hci] at hcoord
  exact not_isClashCoord_x_zero_zero hai hcoord

private lemma not_isClashCoord_one_two_zero (h : IsClashCoord 1 2 0) : False := by
  exact absurd h (by decide)

private lemma eq_of_type_two_coords_eq {m : ℕ} {v₁ v₂ : Fin m → Fin 3}
    (hc₁ : (vecSupp v₁).card = 2) (hc₂ : (vecSupp v₂).card = 2)
    (ht₁ : HasType type12 v₁) (ht₂ : HasType type12 v₂)
    (he0 : (vecSupp v₁).orderEmbOfFin rfl ⟨0, by omega⟩ =
      (vecSupp v₂).orderEmbOfFin rfl ⟨0, by omega⟩)
    (he1 : (vecSupp v₁).orderEmbOfFin rfl ⟨1, by omega⟩ =
      (vecSupp v₂).orderEmbOfFin rfl ⟨1, by omega⟩) :
    v₁ = v₂ := by
  have hsupp : vecSupp v₁ = vecSupp v₂ := by
    ext j
    simp only [mem_vecSupp_iff_exists_emb]
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k.1 = 0 ∨ k.1 = 1 := by have := k.2; omega
      rcases hk with hk0 | hk1
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [← he0]; exact congrArg _ (Fin.ext hk0.symm)
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [← he1]; exact congrArg _ (Fin.ext hk1.symm)
    · rintro ⟨k, rfl⟩
      have hk : k.1 = 0 ∨ k.1 = 1 := by have := k.2; omega
      rcases hk with hk0 | hk1
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [he0]; exact congrArg _ (Fin.ext hk0.symm)
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [he1]; exact congrArg _ (Fin.ext hk1.symm)
  exact (eq_vecOfTypeAndSupp (fun i ↦ by fin_cases i <;> decide) hc₂ hsupp ht₁).trans
    (eq_vecOfTypeAndSupp (fun i ↦ by fin_cases i <;> decide) hc₂ rfl ht₂).symm

private lemma isIAdmissible_monotypeSet {m w : ℕ} {t : Fin w → Fin 3}
    (ht : ∀ i, t i ≠ 0)
    (hno : ∀ v₁ v₂ v₃ : Fin m → Fin 3,
      (vecSupp v₁).card = w → HasType t v₁ →
      (vecSupp v₂).card = w → HasType t v₂ →
      (vecSupp v₃).card = w → HasType t v₃ →
      ¬ IsThreeClash v₁ v₂ v₃) :
    IsIAdmissible m w (monotypeSet w t) := by
  have hI : IsI m w (monotypeSet w t) := isI_monotypeSet ht
  rw [isIAdmissible_iff_no_threeClash hI]
  intro v₁ hv₁ v₂ hv₂ v₃ hv₃ hc
  rcases mem_monotypeSet.mp hv₁ with ⟨hc₁, ht₁⟩
  rcases mem_monotypeSet.mp hv₂ with ⟨hc₂, ht₂⟩
  rcases mem_monotypeSet.mp hv₃ with ⟨hc₃, ht₃⟩
  exact hno v₁ v₂ v₃ hc₁ ht₁ hc₂ ht₂ hc₃ ht₃ hc

/-- For every `m`, the vectors of weight `1` and type `1` form an `I(m, 1)` admissible set. -/
theorem isIAdmissible_type1 (m : ℕ) :
    IsIAdmissible m 1 (monotypeSet 1 type1) := by
  refine isIAdmissible_monotypeSet (fun i ↦ by fin_cases i; decide)
    fun v₁ v₂ v₃ hc₁ ht₁ hc₂ ht₂ hc₃ ht₃ hc ↦ ?_
  let a₁ := (vecSupp v₁).orderEmbOfFin rfl ⟨0, by omega⟩
  let a₂ := (vecSupp v₂).orderEmbOfFin rfl ⟨0, by omega⟩
  let a₃ := (vecSupp v₃).orderEmbOfFin rfl ⟨0, by omega⟩
  have hs₁ : vecSupp v₁ = {a₁} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.orderEmbOfFin_mem _ _ _, fun x hx ↦ ?_⟩
    obtain ⟨k, rfl⟩ := mem_vecSupp_iff_exists_emb.mp hx
    exact congrArg _ (Fin.ext (by have := k.2; omega))
  have hs₂ : vecSupp v₂ = {a₂} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.orderEmbOfFin_mem _ _ _, fun x hx ↦ ?_⟩
    obtain ⟨k, rfl⟩ := mem_vecSupp_iff_exists_emb.mp hx
    exact congrArg _ (Fin.ext (by have := k.2; omega))
  have hs₃ : vecSupp v₃ = {a₃} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.orderEmbOfFin_mem _ _ _, fun x hx ↦ ?_⟩
    obtain ⟨k, rfl⟩ := mem_vecSupp_iff_exists_emb.mp hx
    exact congrArg _ (Fin.ext (by have := k.2; omega))
  have hv₁a₁ : v₁ a₁ = 1 := ht₁.apply 0 (by omega)
  have ha₁₂ : a₁ ≠ a₂ := by
    intro h
    have hsupp : vecSupp v₁ = vecSupp v₂ := by rw [hs₁, hs₂, h]
    exact hc.1 ((eq_vecOfTypeAndSupp (fun i ↦ by fin_cases i; decide) hc₂ hsupp ht₁).trans
      (eq_vecOfTypeAndSupp (fun i ↦ by fin_cases i; decide) hc₂ rfl ht₂).symm)
  have ha₁₃ : a₁ ≠ a₃ := by
    intro h
    have hsupp : vecSupp v₁ = vecSupp v₃ := by rw [hs₁, hs₃, h]
    exact hc.2.1 ((eq_vecOfTypeAndSupp (fun i ↦ by fin_cases i; decide) hc₃ hsupp ht₁).trans
      (eq_vecOfTypeAndSupp (fun i ↦ by fin_cases i; decide) hc₃ rfl ht₃).symm)
  have hv₂a₁ : v₂ a₁ = 0 := eq_zero_of_ne_emb_one hc₂ ha₁₂
  have hv₃a₁ : v₃ a₁ = 0 := eq_zero_of_ne_emb_one hc₃ ha₁₃
  have hclash := hc.2.2.2 a₁
  rw [hv₁a₁, hv₂a₁, hv₃a₁] at hclash
  exact (by decide : ¬ IsClashCoord 1 0 0) hclash

private lemma min_eq_fst_of_le {m w : ℕ} {v : Fin m → Fin 3} (hw : 0 < w)
    (hcv : (vecSupp v).card = w) {i₀ : Fin m}
    (hmin : ∀ j ∈ vecSupp v, i₀ ≤ j) (hi₀ : i₀ ∈ vecSupp v) :
    (vecSupp v).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ := by
  let a := (vecSupp v).orderEmbOfFin rfl ⟨0, by omega⟩
  have ha_mem : a ∈ vecSupp v := Finset.orderEmbOfFin_mem _ _ _
  have h1 : i₀ ≤ a := hmin a ha_mem
  obtain ⟨k, hk⟩ := mem_vecSupp_iff_exists_emb.mp hi₀
  have h2 : a ≤ i₀ :=
    hk ▸ ((vecSupp v).orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  exact le_antisymm h2 h1

private lemma two_active_type12_contra {m : ℕ} {u₁ u₂ u₃ : Fin m → Fin 3}
    (hcu₁ : (vecSupp u₁).card = 2) (hcu₂ : (vecSupp u₂).card = 2) (hcu₃ : (vecSupp u₃).card = 2)
    (htu₁ : HasType type12 u₁) (htu₂ : HasType type12 u₂) (htu₃ : HasType type12 u₃)
    (hcu : IsThreeClash u₁ u₂ u₃) {i₀ : Fin m}
    (hmin₁ : ∀ j ∈ vecSupp u₁, i₀ ≤ j) (hmin₂ : ∀ j ∈ vecSupp u₂, i₀ ≤ j)
    (hi₁ : i₀ ∈ vecSupp u₁) (hi₂ : i₀ ∈ vecSupp u₂) :
    False := by
  have he₁₀ : (vecSupp u₁).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ :=
    min_eq_fst_of_le (by omega) hcu₁ hmin₁ hi₁
  have he₂₀ : (vecSupp u₂).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ :=
    min_eq_fst_of_le (by omega) hcu₂ hmin₂ hi₂
  let j₁ := (vecSupp u₁).orderEmbOfFin rfl ⟨1, by omega⟩
  let j₂ := (vecSupp u₂).orderEmbOfFin rfl ⟨1, by omega⟩
  have hj₁₂ : j₁ ≠ j₂ := fun heq ↦
    hcu.1 (eq_of_type_two_coords_eq hcu₁ hcu₂ htu₁ htu₂ (he₁₀.trans he₂₀.symm) heq)
  have hi₀_lt_j₁ : i₀ < j₁ := by
    rw [← he₁₀]
    exact ((vecSupp u₁).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
  have hi₀_lt_j₂ : i₀ < j₂ := by
    rw [← he₂₀]
    exact ((vecSupp u₂).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
  have hu₁j₁ : u₁ j₁ = 2 := htu₁.apply 1 (by omega)
  have hu₂j₁ : u₂ j₁ = 0 :=
    eq_zero_of_ne_emb_two hcu₂ (by rw [he₂₀]; exact hi₀_lt_j₁.ne') hj₁₂
  have hu₃j₁ : u₃ j₁ = 2 := by
    have hcl := hcu.2.2.2 j₁
    rw [hu₁j₁, hu₂j₁] at hcl
    exact isClashCoord_two_zero_eq hcl
  have hu₁j₂ : u₁ j₂ = 0 :=
    eq_zero_of_ne_emb_two hcu₁ (by rw [he₁₀]; exact hi₀_lt_j₂.ne') hj₁₂.symm
  have hu₂j₂ : u₂ j₂ = 2 := htu₂.apply 1 (by omega)
  have hu₃j₂ : u₃ j₂ = 2 := by
    have hcl := hcu.2.2.2 j₂
    rw [hu₁j₂, hu₂j₂] at hcl
    exact isClashCoord_zero_two_eq hcl
  have hj₁_mem : j₁ ∈ vecSupp u₃ := mem_vecSupp.mpr (by rw [hu₃j₁]; decide)
  have hj₂_mem : j₂ ∈ vecSupp u₃ := mem_vecSupp.mpr (by rw [hu₃j₂]; decide)
  obtain ⟨k₁, hk₁⟩ := mem_vecSupp_iff_exists_emb.mp hj₁_mem
  obtain ⟨k₂, hk₂⟩ := mem_vecSupp_iff_exists_emb.mp hj₂_mem
  have hk₁1 : k₁ = ⟨1, by omega⟩ := by
    have hlt : k₁.1 = 0 ∨ k₁.1 = 1 := by have := k₁.2; omega
    rcases hlt with h0 | h1
    · have hv : u₃ j₁ = 1 := by
        rw [← hk₁, show k₁ = ⟨0, by omega⟩ from Fin.ext h0]
        exact htu₃.apply 0 (by omega)
      rw [hu₃j₁] at hv; exact absurd hv (by decide)
    · exact Fin.ext h1
  have hk₂1 : k₂ = ⟨1, by omega⟩ := by
    have hlt : k₂.1 = 0 ∨ k₂.1 = 1 := by have := k₂.2; omega
    rcases hlt with h0 | h1
    · have hv : u₃ j₂ = 1 := by
        rw [← hk₂, show k₂ = ⟨0, by omega⟩ from Fin.ext h0]
        exact htu₃.apply 0 (by omega)
      rw [hu₃j₂] at hv; exact absurd hv (by decide)
    · exact Fin.ext h1
  have heq₁ : (vecSupp u₃).orderEmbOfFin rfl ⟨1, by omega⟩ = j₁ := hk₁1 ▸ hk₁
  have heq₂ : (vecSupp u₃).orderEmbOfFin rfl ⟨1, by omega⟩ = j₂ := hk₂1 ▸ hk₂
  exact hj₁₂ (heq₁.symm.trans heq₂)

private lemma no_threeClash_type12_aux {m : ℕ} {v₁ v₂ v₃ : Fin m → Fin 3}
    (hc₁ : (vecSupp v₁).card = 2) (hc₂ : (vecSupp v₂).card = 2) (hc₃ : (vecSupp v₃).card = 2)
    (ht₁ : HasType type12 v₁) (ht₂ : HasType type12 v₂) (ht₃ : HasType type12 v₃)
    (hc : IsThreeClash v₁ v₂ v₃) : False := by
  let U : Finset (Fin m) := vecSupp v₁ ∪ vecSupp v₂ ∪ vecSupp v₃
  have hUne : U.Nonempty :=
    ⟨(vecSupp v₁).orderEmbOfFin rfl ⟨0, by omega⟩,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.orderEmbOfFin_mem _ _ _))⟩
  let i₀ := U.min' hUne
  have hmin₁ : ∀ j ∈ vecSupp v₁, i₀ ≤ j := fun j hj ↦
    Finset.min'_le U j (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
  have hmin₂ : ∀ j ∈ vecSupp v₂, i₀ ≤ j := fun j hj ↦
    Finset.min'_le U j (Finset.mem_union_left _ (Finset.mem_union_right _ hj))
  have hmin₃ : ∀ j ∈ vecSupp v₃, i₀ ≤ j := fun j hj ↦
    Finset.min'_le U j (Finset.mem_union_right _ hj)
  have hi₀_mem : i₀ ∈ U := Finset.min'_mem U hUne
  by_cases h1 : i₀ ∈ vecSupp v₁ <;> by_cases h2 : i₀ ∈ vecSupp v₂ <;> by_cases h3 : i₀ ∈ vecSupp v₃
  · have he₁₀ : (vecSupp v₁).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ :=
      min_eq_fst_of_le (by omega) hc₁ hmin₁ h1
    have he₂₀ : (vecSupp v₂).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ :=
      min_eq_fst_of_le (by omega) hc₂ hmin₂ h2
    have he₃₀ : (vecSupp v₃).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ :=
      min_eq_fst_of_le (by omega) hc₃ hmin₃ h3
    let j₁ := (vecSupp v₁).orderEmbOfFin rfl ⟨1, by omega⟩
    let j₂ := (vecSupp v₂).orderEmbOfFin rfl ⟨1, by omega⟩
    let j₃ := (vecSupp v₃).orderEmbOfFin rfl ⟨1, by omega⟩
    have hj₁₂ : j₁ ≠ j₂ := fun heq ↦
      hc.1 (eq_of_type_two_coords_eq hc₁ hc₂ ht₁ ht₂ (he₁₀.trans he₂₀.symm) heq)
    have hj₁₃ : j₁ ≠ j₃ := fun heq ↦
      hc.2.1 (eq_of_type_two_coords_eq hc₁ hc₃ ht₁ ht₃ (he₁₀.trans he₃₀.symm) heq)
    have hi₀_lt_j₁ : i₀ < j₁ := by
      rw [← he₁₀]
      exact ((vecSupp v₁).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
    have hv₁j₁ : v₁ j₁ = 2 := ht₁.apply 1 (by omega)
    have hv₂j₁ : v₂ j₁ = 0 :=
      eq_zero_of_ne_emb_two hc₂ (by rw [he₂₀]; exact hi₀_lt_j₁.ne') hj₁₂
    have hv₃j₁ : v₃ j₁ = 0 :=
      eq_zero_of_ne_emb_two hc₃ (by rw [he₃₀]; exact hi₀_lt_j₁.ne') hj₁₃
    have hcl := hc.2.2.2 j₁
    rw [hv₁j₁, hv₂j₁, hv₃j₁] at hcl
    exact (by decide : ¬ IsClashCoord 2 0 0) hcl
  · exact two_active_type12_contra hc₁ hc₂ hc₃ ht₁ ht₂ ht₃ hc hmin₁ hmin₂ h1 h2
  · exact two_active_type12_contra hc₁ hc₃ hc₂ ht₁ ht₃ ht₂ hc.swap₂₃ hmin₁ hmin₃ h1 h3
  · exact one_active_not_isThreeClash hc h1 h2 h3
  · exact two_active_type12_contra hc₂ hc₃ hc₁ ht₂ ht₃ ht₁ hc.swap₁₂.swap₂₃ hmin₂ hmin₃ h2 h3
  · exact one_active_not_isThreeClash hc.swap₁₂ h2 h1 h3
  · exact one_active_not_isThreeClash hc.swap₂₃.swap₁₂ h3 h1 h2
  · simp only [U, Finset.mem_union] at hi₀_mem
    rcases hi₀_mem with (h | h) | h <;> contradiction

/-- For every `m`, the vectors of weight `2` and type `12` form an `I(m, 2)` admissible set. -/
theorem isIAdmissible_type12 (m : ℕ) :
    IsIAdmissible m 2 (monotypeSet 2 type12) :=
  isIAdmissible_monotypeSet (fun i ↦ by fin_cases i <;> decide)
    fun _ _ _ hc₁ ht₁ hc₂ ht₂ hc₃ ht₃ hc ↦
      no_threeClash_type12_aux hc₁ hc₂ hc₃ ht₁ ht₂ ht₃ hc

private lemma hasType_erase_min_of_type121 {m : ℕ} {v : Fin m → Fin 3}
    (hcv : (vecSupp v).card = 3) (htv : HasType type121 v) {i₀ : Fin m}
    (he0 : (vecSupp v).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀) :
    let u : Fin m → Fin 3 := fun j ↦ if j = i₀ then 0 else starFin3 (v j)
    (vecSupp u).card = 2 ∧ HasType type12 u := by
  intro u
  have hsupp : vecSupp u = (vecSupp v).erase i₀ := by
    ext j
    simp only [u, mem_vecSupp, Finset.mem_erase, ne_eq]
    by_cases hj : j = i₀
    · simp [hj]
    · simp [hj]
  have hcard : (vecSupp u).card = 2 := by
    rw [hsupp, Finset.card_erase_of_mem (he0 ▸ Finset.orderEmbOfFin_mem _ _ _), hcv]
  refine ⟨hcard, by omega, fun i ↦ ?_⟩
  let e₁ := (vecSupp v).orderEmbOfFin rfl ⟨1, by omega⟩
  let e₂ := (vecSupp v).orderEmbOfFin rfl ⟨2, by omega⟩
  have he₁₂ : e₁ < e₂ :=
    ((vecSupp v).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 1 < 2))
  have he₀₁ : i₀ < e₁ :=
    he0 ▸ ((vecSupp v).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
  have he₀₂ : i₀ < e₂ := he₀₁.trans he₁₂
  let g : Fin 2 → Fin m := fun a ↦ if a = 0 then e₁ else e₂
  have hg_mem : ∀ a, g a ∈ vecSupp u := fun a ↦ by
    rw [hsupp, Finset.mem_erase]
    fin_cases a
    · exact ⟨he₀₁.ne', Finset.orderEmbOfFin_mem _ _ _⟩
    · exact ⟨he₀₂.ne', Finset.orderEmbOfFin_mem _ _ _⟩
  have hg_mono : StrictMono g := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · exact he₁₂
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  let f : Fin 2 → Fin m := fun a ↦ (vecSupp u).orderEmbOfFin rfl (Fin.castLE (by omega) a)
  have hf_mem : ∀ a, f a ∈ vecSupp u := fun _ ↦ Finset.orderEmbOfFin_mem _ rfl _
  have hf_mono : StrictMono f := fun a b hab ↦
    ((vecSupp u).orderEmbOfFin rfl).strictMono hab
  have hfg : f = g :=
    (Finset.orderEmbOfFin_unique hcard hf_mem hf_mono).trans
      (Finset.orderEmbOfFin_unique hcard hg_mem hg_mono).symm
  change u (f i) = type12 i
  rw [hfg]
  fin_cases i
  · change (if (if (0 : Fin 2) = 0 then e₁ else e₂) = i₀ then 0
      else starFin3 (v (if (0 : Fin 2) = 0 then e₁ else e₂))) = type12 0
    have h0 : (0 : Fin 2) = 0 := rfl
    have hv1 : v e₁ = 2 := htv.apply 1 (by omega)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h he₀₁.ne'), hv1]
    decide
  · change (if (if (1 : Fin 2) = 0 then e₁ else e₂) = i₀ then 0
      else starFin3 (v (if (1 : Fin 2) = 0 then e₁ else e₂))) = type12 1
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    have hv2 : v e₂ = 1 := htv.apply 2 (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h he₀₂.ne'), hv2]
    decide

private lemma type121_two_unique {m : ℕ} {u : Fin m → Fin 3} (hcu : (vecSupp u).card = 3)
    (htu : HasType type121 u) {a b : Fin m} (ha : u a = 2) (hb : u b = 2) : a = b := by
  have ha_mem : a ∈ vecSupp u := mem_vecSupp.mpr (by rw [ha]; decide)
  have hb_mem : b ∈ vecSupp u := mem_vecSupp.mpr (by rw [hb]; decide)
  obtain ⟨ka, hka⟩ := mem_vecSupp_iff_exists_emb.mp ha_mem
  obtain ⟨kb, hkb⟩ := mem_vecSupp_iff_exists_emb.mp hb_mem
  have hka1 : ka = ⟨1, by omega⟩ := by
    have hlt : ka.1 = 0 ∨ ka.1 = 1 ∨ ka.1 = 2 := by have := ka.2; omega
    rcases hlt with h0 | h1 | h2
    · have hv : u a = 1 := by
        rw [← hka, show ka = ⟨0, by omega⟩ from Fin.ext h0]; exact htu.apply 0 (by omega)
      rw [ha] at hv; exact absurd hv (by decide)
    · exact Fin.ext h1
    · have hv : u a = 1 := by
        rw [← hka, show ka = ⟨2, by omega⟩ from Fin.ext h2]; exact htu.apply 2 (by omega)
      rw [ha] at hv; exact absurd hv (by decide)
  have hkb1 : kb = ⟨1, by omega⟩ := by
    have hlt : kb.1 = 0 ∨ kb.1 = 1 ∨ kb.1 = 2 := by have := kb.2; omega
    rcases hlt with h0 | h1 | h2
    · have hv : u b = 1 := by
        rw [← hkb, show kb = ⟨0, by omega⟩ from Fin.ext h0]; exact htu.apply 0 (by omega)
      rw [hb] at hv; exact absurd hv (by decide)
    · exact Fin.ext h1
    · have hv : u b = 1 := by
        rw [← hkb, show kb = ⟨2, by omega⟩ from Fin.ext h2]; exact htu.apply 2 (by omega)
      rw [hb] at hv; exact absurd hv (by decide)
  have heqa : (vecSupp u).orderEmbOfFin rfl ⟨1, by omega⟩ = a := hka1 ▸ hka
  have heqb : (vecSupp u).orderEmbOfFin rfl ⟨1, by omega⟩ = b := hkb1 ▸ hkb
  exact heqa.symm.trans heqb

private lemma two_active_type121_eq_mid_contra {m : ℕ} {u₁ u₂ u₃ : Fin m → Fin 3}
    (hcu₁ : (vecSupp u₁).card = 3) (hcu₂ : (vecSupp u₂).card = 3)
    (hcu₃ : (vecSupp u₃).card = 3)
    (htu₁ : HasType type121 u₁) (htu₂ : HasType type121 u₂) (htu₃ : HasType type121 u₃)
    (hcu : IsThreeClash u₁ u₂ u₃) {i₀ : Fin m}
    (he₁₀ : (vecSupp u₁).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀)
    (he₂₀ : (vecSupp u₂).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀)
    (hj : (vecSupp u₁).orderEmbOfFin rfl ⟨1, by omega⟩ =
      (vecSupp u₂).orderEmbOfFin rfl ⟨1, by omega⟩) :
    False := by
  let j₁ := (vecSupp u₁).orderEmbOfFin rfl ⟨1, by omega⟩
  let k₁ := (vecSupp u₁).orderEmbOfFin rfl ⟨2, by omega⟩
  let j₂ := (vecSupp u₂).orderEmbOfFin rfl ⟨1, by omega⟩
  let k₂ := (vecSupp u₂).orderEmbOfFin rfl ⟨2, by omega⟩
  have hi₀_lt_j₁ : i₀ < j₁ :=
    he₁₀ ▸ ((vecSupp u₁).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
  have hj₁_lt_k₁ : j₁ < k₁ :=
    ((vecSupp u₁).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 1 < 2))
  have hi₀_lt_j₂ : i₀ < j₂ :=
    he₂₀ ▸ ((vecSupp u₂).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
  have hj₂_lt_k₂ : j₂ < k₂ :=
    ((vecSupp u₂).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 1 < 2))
  have hk₁₂ : k₁ ≠ k₂ := fun hkeq ↦ by
    have hsupp : vecSupp u₁ = vecSupp u₂ := by
      ext x
      simp only [mem_vecSupp_iff_exists_emb]
      constructor
      · rintro ⟨k, rfl⟩
        have hlt : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by have := k.2; omega
        rcases hlt with h0 | h1 | h2
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [he₂₀, ← he₁₀]; exact congrArg _ (Fin.ext h0.symm)
        · refine ⟨⟨1, by omega⟩, ?_⟩
          rw [show k = ⟨1, by omega⟩ from Fin.ext h1]; exact hj.symm
        · refine ⟨⟨2, by omega⟩, ?_⟩
          rw [show k = ⟨2, by omega⟩ from Fin.ext h2]; exact hkeq.symm
      · rintro ⟨k, rfl⟩
        have hlt : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by have := k.2; omega
        rcases hlt with h0 | h1 | h2
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [he₁₀, ← he₂₀]; exact congrArg _ (Fin.ext h0.symm)
        · refine ⟨⟨1, by omega⟩, ?_⟩
          rw [show k = ⟨1, by omega⟩ from Fin.ext h1]; exact hj
        · refine ⟨⟨2, by omega⟩, ?_⟩
          rw [show k = ⟨2, by omega⟩ from Fin.ext h2]; exact hkeq
    exact hcu.1 ((eq_vecOfTypeAndSupp (fun i ↦ by fin_cases i <;> decide)
      hcu₂ hsupp htu₁).trans
      (eq_vecOfTypeAndSupp (fun i ↦ by fin_cases i <;> decide) hcu₂ rfl htu₂).symm)
  have hu₁k₁ : u₁ k₁ = 1 := htu₁.apply 2 (by omega)
  have hu₂k₁ : u₂ k₁ = 0 := eq_zero_of_ne_emb_three hcu₂
    (by rw [he₂₀]; exact (hi₀_lt_j₁.trans hj₁_lt_k₁).ne')
    (fun h ↦ hj₁_lt_k₁.ne' (h.trans hj.symm)) hk₁₂
  have hu₃k₁ : u₃ k₁ = 1 := by
    have hcl := hcu.2.2.2 k₁
    rw [hu₁k₁, hu₂k₁] at hcl
    exact isClashCoord_one_zero_eq hcl
  have hu₁k₂ : u₁ k₂ = 0 := eq_zero_of_ne_emb_three hcu₁
    (by rw [he₁₀]; exact (hi₀_lt_j₂.trans hj₂_lt_k₂).ne')
    (fun h ↦ hj₂_lt_k₂.ne' (h.trans hj)) hk₁₂.symm
  have hu₂k₂ : u₂ k₂ = 1 := htu₂.apply 2 (by omega)
  have hu₃k₂ : u₃ k₂ = 1 := by
    have hcl := hcu.2.2.2 k₂
    rw [hu₁k₂, hu₂k₂] at hcl
    exact isClashCoord_one_zero_eq (isClashCoord_swap₁₂ hcl)
  let e₃₁ := (vecSupp u₃).orderEmbOfFin rfl ⟨1, by omega⟩
  have he₃₁_val : u₃ e₃₁ = 2 := htu₃.apply 1 (by omega)
  have hk₁_mem : k₁ ∈ vecSupp u₃ := mem_vecSupp.mpr (by rw [hu₃k₁]; decide)
  have hk₂_mem : k₂ ∈ vecSupp u₃ := mem_vecSupp.mpr (by rw [hu₃k₂]; decide)
  obtain ⟨m₁, hm₁⟩ := mem_vecSupp_iff_exists_emb.mp hk₁_mem
  obtain ⟨m₂, hm₂⟩ := mem_vecSupp_iff_exists_emb.mp hk₂_mem
  have hm₁_ne1 : m₁ ≠ ⟨1, by omega⟩ := fun h ↦ by
    have h2 : u₃ k₁ = 2 := by rw [← hm₁, h]; exact he₃₁_val
    rw [hu₃k₁] at h2; exact absurd h2 (by decide)
  have hm₂_ne1 : m₂ ≠ ⟨1, by omega⟩ := fun h ↦ by
    have h2 : u₃ k₂ = 2 := by rw [← hm₂, h]; exact he₃₁_val
    rw [hu₃k₂] at h2; exact absurd h2 (by decide)
  have hm₁₂ : m₁ ≠ m₂ := fun h ↦ hk₁₂ (hm₁.symm.trans (by rw [h]; exact hm₂))
  have hpair : (m₁ = ⟨0, by omega⟩ ∧ m₂ = ⟨2, by omega⟩) ∨
      (m₁ = ⟨2, by omega⟩ ∧ m₂ = ⟨0, by omega⟩) := by
    have h1 : m₁.1 = 0 ∨ m₁.1 = 1 ∨ m₁.1 = 2 := by have := m₁.2; omega
    have h2 : m₂.1 = 0 ∨ m₂.1 = 1 ∨ m₂.1 = 2 := by have := m₂.2; omega
    rcases h1 with a1 | a1 | a1 <;> rcases h2 with a2 | a2 | a2
    · exact absurd (Fin.ext (a1.trans a2.symm)) hm₁₂
    · exact absurd (Fin.ext a2) hm₂_ne1
    · exact Or.inl ⟨Fin.ext a1, Fin.ext a2⟩
    · exact absurd (Fin.ext a1) hm₁_ne1
    · exact absurd (Fin.ext a1) hm₁_ne1
    · exact absurd (Fin.ext a1) hm₁_ne1
    · exact Or.inr ⟨Fin.ext a1, Fin.ext a2⟩
    · exact absurd (Fin.ext a2) hm₂_ne1
    · exact absurd (Fin.ext (a1.trans a2.symm)) hm₁₂
  have he₃₁_gt : i₀ < e₃₁ ∧ j₁ < e₃₁ ∧ e₃₁ ≠ k₁ ∧ e₃₁ ≠ k₂ := by
    have hlt_k₁_or : k₁ < e₃₁ ∧ e₃₁ < k₂ ∨ k₂ < e₃₁ ∧ e₃₁ < k₁ := by
      rcases hpair with ⟨hm10, hm22⟩ | ⟨hm12, hm20⟩
      · left
        have hlt01 : ((vecSupp u₃).orderEmbOfFin rfl) m₁ < e₃₁ := by
          rw [hm10]
          exact ((vecSupp u₃).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
        have hlt12 : e₃₁ < ((vecSupp u₃).orderEmbOfFin rfl) m₂ := by
          rw [hm22]
          exact ((vecSupp u₃).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 1 < 2))
        exact ⟨hm₁ ▸ hlt01, hm₂ ▸ hlt12⟩
      · right
        have hlt01 : ((vecSupp u₃).orderEmbOfFin rfl) m₂ < e₃₁ := by
          rw [hm20]
          exact ((vecSupp u₃).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
        have hlt12 : e₃₁ < ((vecSupp u₃).orderEmbOfFin rfl) m₁ := by
          rw [hm12]
          exact ((vecSupp u₃).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 1 < 2))
        exact ⟨hm₂ ▸ hlt01, hm₁ ▸ hlt12⟩
    rcases hlt_k₁_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hi₀_lt_j₁.trans (hj₁_lt_k₁.trans h1), hj₁_lt_k₁.trans h1, h1.ne', h2.ne⟩
    · exact ⟨hi₀_lt_j₂.trans (hj₂_lt_k₂.trans h1),
        hj.trans_lt (hj₂_lt_k₂.trans h1), h2.ne, h1.ne'⟩
  have hu₁e : u₁ e₃₁ = 0 := eq_zero_of_ne_emb_three hcu₁
    (by rw [he₁₀]; exact he₃₁_gt.1.ne') he₃₁_gt.2.1.ne' he₃₁_gt.2.2.1
  have hu₂e : u₂ e₃₁ = 0 := eq_zero_of_ne_emb_three hcu₂
    (by rw [he₂₀]; exact he₃₁_gt.1.ne') (fun h ↦ he₃₁_gt.2.1.ne' (h.trans hj.symm))
    he₃₁_gt.2.2.2
  have hcl := hcu.2.2.2 e₃₁
  rw [hu₁e, hu₂e, he₃₁_val] at hcl
  exact (by decide : ¬ IsClashCoord 0 0 2) hcl

private lemma two_active_type121_lt_mid_contra {m : ℕ} {a₁ a₂ u₃ : Fin m → Fin 3}
    (hca₁ : (vecSupp a₁).card = 3) (hca₂ : (vecSupp a₂).card = 3)
    (hcu₃ : (vecSupp u₃).card = 3)
    (hta₁ : HasType type121 a₁) (hta₂ : HasType type121 a₂) (htu₃ : HasType type121 u₃)
    (hca : IsThreeClash a₁ a₂ u₃) {i₀ : Fin m}
    (ha₁₀ : (vecSupp a₁).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀)
    (ha₂₀ : (vecSupp a₂).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀)
    (hlt : (vecSupp a₁).orderEmbOfFin rfl ⟨1, by omega⟩ <
      (vecSupp a₂).orderEmbOfFin rfl ⟨1, by omega⟩) :
    False := by
  let x₁ := (vecSupp a₁).orderEmbOfFin rfl ⟨1, by omega⟩
  let y₁ := (vecSupp a₁).orderEmbOfFin rfl ⟨2, by omega⟩
  let x₂ := (vecSupp a₂).orderEmbOfFin rfl ⟨1, by omega⟩
  let y₂ := (vecSupp a₂).orderEmbOfFin rfl ⟨2, by omega⟩
  have hi₀x₁ : i₀ < x₁ :=
    ha₁₀ ▸ ((vecSupp a₁).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
  have hx₂y₂ : x₂ < y₂ :=
    ((vecSupp a₂).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide : 1 < 2))
  have ha₁x₁ : a₁ x₁ = 2 := hta₁.apply 1 (by omega)
  have ha₂x₁ : a₂ x₁ = 0 := eq_zero_of_ne_emb_three hca₂
    (by rw [ha₂₀]; exact hi₀x₁.ne') hlt.ne (hlt.trans hx₂y₂).ne
  have hu₃x₁ : u₃ x₁ = 2 := by
    have hcl := hca.2.2.2 x₁
    rw [ha₁x₁, ha₂x₁] at hcl
    exact isClashCoord_two_zero_eq hcl
  have ha₂x₂ : a₂ x₂ = 2 := hta₂.apply 1 (by omega)
  have ha₁x₂ : a₁ x₂ ≠ 2 := by
    intro h2
    have hx₂_mem : x₂ ∈ vecSupp a₁ := mem_vecSupp.mpr (by rw [h2]; decide)
    obtain ⟨k, hk⟩ := mem_vecSupp_iff_exists_emb.mp hx₂_mem
    have hlt3 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by have := k.2; omega
    rcases hlt3 with hk0 | hk1 | hk2
    · have hv : a₁ x₂ = 1 := by
        rw [← hk, show k = ⟨0, by omega⟩ from Fin.ext hk0]; exact hta₁.apply 0 (by omega)
      rw [h2] at hv; exact absurd hv (by decide)
    · exact hlt.ne' (hk.symm.trans (congrArg _ (Fin.ext hk1)))
    · have hv : a₁ x₂ = 1 := by
        rw [← hk, show k = ⟨2, by omega⟩ from Fin.ext hk2]; exact hta₁.apply 2 (by omega)
      rw [h2] at hv; exact absurd hv (by decide)
  rcases eq_or_ne (a₁ x₂) 0 with h10 | h1ne0
  · have hu₃x₂ : u₃ x₂ = 2 := by
      have hcl := hca.2.2.2 x₂
      rw [h10, ha₂x₂] at hcl
      exact isClashCoord_zero_two_eq hcl
    exact hlt.ne (type121_two_unique hcu₃ htu₃ hu₃x₁ hu₃x₂)
  · have ha₁x₂_1 : a₁ x₂ = 1 := by
      have : (a₁ x₂).1 < 3 := Fin.isLt _
      have hval : (a₁ x₂).1 = 0 ∨ (a₁ x₂).1 = 1 ∨ (a₁ x₂).1 = 2 := by omega
      rcases hval with hv0 | hv1 | hv2
      · exact absurd (Fin.ext hv0) h1ne0
      · exact Fin.ext hv1
      · exact absurd (Fin.ext hv2) ha₁x₂
    have hx₂_eq_y₁ : x₂ = y₁ := by
      obtain ⟨k, hk⟩ := mem_vecSupp_iff_exists_emb.mp (mem_vecSupp.mpr h1ne0)
      have hlt3 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by have := k.2; omega
      rcases hlt3 with hk0 | hk1 | hk2
      · have h_eq_i₀ : x₂ = i₀ :=
          hk.symm.trans (by rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; exact ha₁₀)
        exact absurd h_eq_i₀ (hi₀x₁.trans hlt).ne'
      · have h_eq_x₁ : x₂ = x₁ := hk.symm.trans (congrArg _ (Fin.ext hk1))
        exact absurd h_eq_x₁ hlt.ne'
      · exact hk.symm.trans (congrArg _ (Fin.ext hk2))
    have hu₃x₂_ne0 : u₃ x₂ ≠ 0 := fun hz ↦ by
      have hcl := hca.2.2.2 x₂
      rw [ha₁x₂_1, ha₂x₂, hz] at hcl
      exact not_isClashCoord_one_two_zero hcl
    have hu₃x₂_ne2 : u₃ x₂ ≠ 2 := fun h2 ↦ hlt.ne (type121_two_unique hcu₃ htu₃ hu₃x₁ h2)
    have hu₃x₂_1 : u₃ x₂ = 1 := by
      have : (u₃ x₂).1 < 3 := Fin.isLt _
      have hval : (u₃ x₂).1 = 0 ∨ (u₃ x₂).1 = 1 ∨ (u₃ x₂).1 = 2 := by omega
      rcases hval with hv0 | hv1 | hv2
      · exact absurd (Fin.ext hv0) hu₃x₂_ne0
      · exact Fin.ext hv1
      · exact absurd (Fin.ext hv2) hu₃x₂_ne2
    have hx₁_mem : x₁ ∈ vecSupp u₃ := mem_vecSupp.mpr (by rw [hu₃x₁]; decide)
    obtain ⟨kx₁, hkx₁⟩ := mem_vecSupp_iff_exists_emb.mp hx₁_mem
    have hkx₁1 : kx₁ = ⟨1, by omega⟩ := by
      have hlt3 : kx₁.1 = 0 ∨ kx₁.1 = 1 ∨ kx₁.1 = 2 := by have := kx₁.2; omega
      rcases hlt3 with hk0 | hk1 | hk2
      · have hv : u₃ x₁ = 1 := by
          rw [← hkx₁, show kx₁ = ⟨0, by omega⟩ from Fin.ext hk0]
          exact htu₃.apply 0 (by omega)
        rw [hu₃x₁] at hv; exact absurd hv (by decide)
      · exact Fin.ext hk1
      · have hv : u₃ x₁ = 1 := by
          rw [← hkx₁, show kx₁ = ⟨2, by omega⟩ from Fin.ext hk2]
          exact htu₃.apply 2 (by omega)
        rw [hu₃x₁] at hv; exact absurd hv (by decide)
    have hx₂_mem : x₂ ∈ vecSupp u₃ := mem_vecSupp.mpr (by rw [hu₃x₂_1]; decide)
    obtain ⟨kx₂, hkx₂⟩ := mem_vecSupp_iff_exists_emb.mp hx₂_mem
    have hkx₂2 : kx₂ = ⟨2, by omega⟩ := by
      have hlt3 : kx₂.1 = 0 ∨ kx₂.1 = 1 ∨ kx₂.1 = 2 := by have := kx₂.2; omega
      rcases hlt3 with hk0 | hk1 | hk2
      · have hlt_x : (vecSupp u₃).orderEmbOfFin rfl kx₂ < x₁ := by
          have hval_lt : kx₂.1 < kx₁.1 := by
            have hk1val : kx₁.1 = 1 := congrArg Fin.val hkx₁1
            omega
          exact hkx₁ ▸ ((vecSupp u₃).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hval_lt)
        rw [hkx₂] at hlt_x
        exact absurd hlt_x (lt_asymm hlt)
      · have hv : u₃ x₂ = 2 := by
          rw [← hkx₂, show kx₂ = ⟨1, by omega⟩ from Fin.ext hk1]
          exact htu₃.apply 1 (by omega)
        rw [hu₃x₂_1] at hv; exact absurd hv (by decide)
      · exact Fin.ext hk2
    have hlt_x₁_y₂ : x₁ < y₂ := hlt.trans hx₂y₂
    have hy₂_ne_y₁ : y₂ ≠ y₁ := hx₂_eq_y₁ ▸ hx₂y₂.ne'
    have hy₂_mem_check : a₁ y₂ = 0 := eq_zero_of_ne_emb_three hca₁
      (by rw [ha₁₀]; exact (hi₀x₁.trans hlt_x₁_y₂).ne')
      hlt_x₁_y₂.ne' hy₂_ne_y₁
    have ha₂y₂ : a₂ y₂ = 1 := hta₂.apply 2 (by omega)
    have hu₃y₂ : u₃ y₂ = 1 := by
      have hcl := hca.2.2.2 y₂
      rw [hy₂_mem_check, ha₂y₂] at hcl
      exact isClashCoord_one_zero_eq (isClashCoord_swap₁₂ hcl)
    have hy₂_mem : y₂ ∈ vecSupp u₃ := mem_vecSupp.mpr (by rw [hu₃y₂]; decide)
    obtain ⟨ky₂, hky₂⟩ := mem_vecSupp_iff_exists_emb.mp hy₂_mem
    have hky₂2 : ky₂ = ⟨2, by omega⟩ := by
      have hlt3 : ky₂.1 = 0 ∨ ky₂.1 = 1 ∨ ky₂.1 = 2 := by have := ky₂.2; omega
      rcases hlt3 with hk0 | hk1 | hk2
      · have hlt_y : (vecSupp u₃).orderEmbOfFin rfl ky₂ < x₁ := by
          have hval_lt : ky₂.1 < kx₁.1 := by
            have hk1val : kx₁.1 = 1 := congrArg Fin.val hkx₁1
            omega
          exact hkx₁ ▸ ((vecSupp u₃).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hval_lt)
        rw [hky₂] at hlt_y
        exact absurd hlt_y (lt_asymm hlt_x₁_y₂)
      · have hv : u₃ y₂ = 2 := by
          rw [← hky₂, show ky₂ = ⟨1, by omega⟩ from Fin.ext hk1]
          exact htu₃.apply 1 (by omega)
        rw [hu₃y₂] at hv; exact absurd hv (by decide)
      · exact Fin.ext hk2
    have heq_x₂ : (vecSupp u₃).orderEmbOfFin rfl ⟨2, by omega⟩ = x₂ := hkx₂2 ▸ hkx₂
    have heq_y₂ : (vecSupp u₃).orderEmbOfFin rfl ⟨2, by omega⟩ = y₂ := hky₂2 ▸ hky₂
    exact hx₂y₂.ne (heq_x₂.symm.trans heq_y₂)

private lemma two_active_type121_contra {m : ℕ} {u₁ u₂ u₃ : Fin m → Fin 3}
    (hcu₁ : (vecSupp u₁).card = 3) (hcu₂ : (vecSupp u₂).card = 3)
    (hcu₃ : (vecSupp u₃).card = 3)
    (htu₁ : HasType type121 u₁) (htu₂ : HasType type121 u₂) (htu₃ : HasType type121 u₃)
    (hcu : IsThreeClash u₁ u₂ u₃) {i₀ : Fin m}
    (hmin₁ : ∀ j ∈ vecSupp u₁, i₀ ≤ j) (hmin₂ : ∀ j ∈ vecSupp u₂, i₀ ≤ j)
    (hi₁ : i₀ ∈ vecSupp u₁) (hi₂ : i₀ ∈ vecSupp u₂) :
    False := by
  have he₁₀ : (vecSupp u₁).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ :=
    min_eq_fst_of_le (by omega) hcu₁ hmin₁ hi₁
  have he₂₀ : (vecSupp u₂).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ :=
    min_eq_fst_of_le (by omega) hcu₂ hmin₂ hi₂
  by_cases hj : (vecSupp u₁).orderEmbOfFin rfl ⟨1, by omega⟩ =
      (vecSupp u₂).orderEmbOfFin rfl ⟨1, by omega⟩
  · exact two_active_type121_eq_mid_contra hcu₁ hcu₂ hcu₃ htu₁ htu₂ htu₃ hcu he₁₀ he₂₀ hj
  · rcases lt_or_gt_of_ne hj with hj₁₂ | hj₂₁
    · exact two_active_type121_lt_mid_contra hcu₁ hcu₂ hcu₃ htu₁ htu₂ htu₃ hcu he₁₀ he₂₀ hj₁₂
    · exact two_active_type121_lt_mid_contra hcu₂ hcu₁ hcu₃ htu₂ htu₁ htu₃
        hcu.swap₁₂ he₂₀ he₁₀ hj₂₁

/-- For every `m`, the vectors of weight `3` and type `121` form an `I(m, 3)` admissible set. -/
theorem isIAdmissible_type121 (m : ℕ) :
    IsIAdmissible m 3 (monotypeSet 3 type121) := by
  refine isIAdmissible_monotypeSet (fun i ↦ by fin_cases i <;> decide)
    fun v₁ v₂ v₃ hc₁ ht₁ hc₂ ht₂ hc₃ ht₃ hc ↦ ?_
  let U : Finset (Fin m) := vecSupp v₁ ∪ vecSupp v₂ ∪ vecSupp v₃
  have hUne : U.Nonempty :=
    ⟨(vecSupp v₁).orderEmbOfFin rfl ⟨0, by omega⟩,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.orderEmbOfFin_mem _ _ _))⟩
  let i₀ := U.min' hUne
  have hmin₁ : ∀ j ∈ vecSupp v₁, i₀ ≤ j := fun j hj ↦
    Finset.min'_le U j (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
  have hmin₂ : ∀ j ∈ vecSupp v₂, i₀ ≤ j := fun j hj ↦
    Finset.min'_le U j (Finset.mem_union_left _ (Finset.mem_union_right _ hj))
  have hmin₃ : ∀ j ∈ vecSupp v₃, i₀ ≤ j := fun j hj ↦
    Finset.min'_le U j (Finset.mem_union_right _ hj)
  have hi₀_mem : i₀ ∈ U := Finset.min'_mem U hUne
  by_cases h1 : i₀ ∈ vecSupp v₁ <;> by_cases h2 : i₀ ∈ vecSupp v₂ <;> by_cases h3 : i₀ ∈ vecSupp v₃
  · have he₁₀ : (vecSupp v₁).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ :=
      min_eq_fst_of_le (by omega) hc₁ hmin₁ h1
    have he₂₀ : (vecSupp v₂).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ :=
      min_eq_fst_of_le (by omega) hc₂ hmin₂ h2
    have he₃₀ : (vecSupp v₃).orderEmbOfFin rfl ⟨0, by omega⟩ = i₀ :=
      min_eq_fst_of_le (by omega) hc₃ hmin₃ h3
    have hv₁i₀ : v₁ i₀ = 1 := by rw [← he₁₀]; exact ht₁.apply 0 (by omega)
    have hv₂i₀ : v₂ i₀ = 1 := by rw [← he₂₀]; exact ht₂.apply 0 (by omega)
    have hv₃i₀ : v₃ i₀ = 1 := by rw [← he₃₀]; exact ht₃.apply 0 (by omega)
    let u₁ : Fin m → Fin 3 := fun j ↦ if j = i₀ then 0 else starFin3 (v₁ j)
    let u₂ : Fin m → Fin 3 := fun j ↦ if j = i₀ then 0 else starFin3 (v₂ j)
    let u₃ : Fin m → Fin 3 := fun j ↦ if j = i₀ then 0 else starFin3 (v₃ j)
    obtain ⟨hcu₁, htu₁⟩ := hasType_erase_min_of_type121 hc₁ ht₁ he₁₀
    obtain ⟨hcu₂, htu₂⟩ := hasType_erase_min_of_type121 hc₂ ht₂ he₂₀
    obtain ⟨hcu₃, htu₃⟩ := hasType_erase_min_of_type121 hc₃ ht₃ he₃₀
    have eq_of_u_eq : ∀ {a b : Fin m → Fin 3}, a i₀ = 1 → b i₀ = 1 →
        (fun j ↦ if j = i₀ then 0 else starFin3 (a j)) =
          (fun j ↦ if j = i₀ then 0 else starFin3 (b j)) → a = b := by
      intro a b ha hb heq
      funext j
      by_cases hj : j = i₀
      · subst hj; exact ha.trans hb.symm
      · have h := congrFun heq j
        change (if j = i₀ then 0 else starFin3 (a j)) =
          (if j = i₀ then 0 else starFin3 (b j)) at h
        rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hj),
          ite_eq_right_iff.mpr (fun he ↦ absurd he hj)] at h
        exact starFin3_injective h
    have hclash_u : IsThreeClash u₁ u₂ u₃ := by
      refine ⟨fun h ↦ hc.1 (eq_of_u_eq hv₁i₀ hv₂i₀ h),
        fun h ↦ hc.2.1 (eq_of_u_eq hv₁i₀ hv₃i₀ h),
        fun h ↦ hc.2.2.1 (eq_of_u_eq hv₂i₀ hv₃i₀ h), fun j ↦ ?_⟩
      by_cases hj : j = i₀
      · change IsClashCoord (if j = i₀ then 0 else starFin3 (v₁ j))
          (if j = i₀ then 0 else starFin3 (v₂ j))
          (if j = i₀ then 0 else starFin3 (v₃ j))
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hj hne),
          ite_eq_left_iff.mpr (fun hne ↦ absurd hj hne),
          ite_eq_left_iff.mpr (fun hne ↦ absurd hj hne)]
        decide
      · change IsClashCoord (if j = i₀ then 0 else starFin3 (v₁ j))
          (if j = i₀ then 0 else starFin3 (v₂ j))
          (if j = i₀ then 0 else starFin3 (v₃ j))
        rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hj),
          ite_eq_right_iff.mpr (fun he ↦ absurd he hj),
          ite_eq_right_iff.mpr (fun he ↦ absurd he hj)]
        have hst := isClashCoord_starFin3_iff (v₁ j) (v₂ j) (v₃ j)
        exact hst.mpr (hc.2.2.2 j)
    exact no_threeClash_type12_aux hcu₁ hcu₂ hcu₃ htu₁ htu₂ htu₃ hclash_u
  · exact two_active_type121_contra hc₁ hc₂ hc₃ ht₁ ht₂ ht₃ hc hmin₁ hmin₂ h1 h2
  · exact two_active_type121_contra hc₁ hc₃ hc₂ ht₁ ht₃ ht₂ hc.swap₂₃ hmin₁ hmin₃ h1 h3
  · exact one_active_not_isThreeClash hc h1 h2 h3
  · exact two_active_type121_contra hc₂ hc₃ hc₁ ht₂ ht₃ ht₁ hc.swap₁₂.swap₂₃ hmin₂ hmin₃ h2 h3
  · exact one_active_not_isThreeClash hc.swap₁₂ h2 h1 h3
  · exact one_active_not_isThreeClash hc.swap₂₃.swap₁₂ h3 h1 h2
  · simp only [U, Finset.mem_union] at hi₀_mem
    rcases hi₀_mem with (h | h) | h <;> contradiction

/-- The vector `v(i)` in `{0, 1, 2}^m` having `0` at coordinate `i`, `1` at `j > i`, and `2` at
`j < i`. -/
def subOneVec {m : ℕ} (i : Fin m) : Fin m → Fin 3 :=
  fun j ↦ if i < j then 1 else if j < i then 2 else 0

/-- Definitional equality for `subOneVec`. -/
lemma subOneVec_def {m : ℕ} (i : Fin m) :
    subOneVec i = fun j ↦ if i < j then 1 else if j < i then 2 else 0 := rfl

/-- Evaluation of `subOneVec`. -/
@[simp, grind =]
lemma subOneVec_apply {m : ℕ} (i j : Fin m) :
    subOneVec i j = if i < j then 1 else if j < i then 2 else 0 := rfl

private lemma vecSupp_subOneVec {m : ℕ} (i : Fin m) :
    vecSupp (subOneVec i) = Finset.univ.erase i := by
  ext j
  simp only [mem_vecSupp, subOneVec_apply, Finset.mem_erase, Finset.mem_univ, and_true]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.ne']
  · simp
  · simp [hij, hij.ne, not_lt.mpr hij.le]

/-- For every `m ≥ 1`, `{subOneVec i | i : Fin m}` is an `I(m, m - 1)` admissible set. -/
theorem isIAdmissible_sub_one (m : ℕ) (hm : 1 ≤ m) :
    IsIAdmissible m (m - 1) (Finset.univ.image (subOneVec (m := m))) := by
  have hI : IsI m (m - 1) (Finset.univ.image (subOneVec (m := m))) := by
    rw [isI_iff]
    constructor
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      rw [vecSupp_subOneVec, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
    · intro S hS
      have hcompl_card : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcompl_card
      have hiS : S = Finset.univ.erase i := by
        ext j
        have hj : j ∈ Finset.univ \ S ↔ j = i := by rw [hi, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true] at hj ⊢
        tauto
      refine ⟨subOneVec i, ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
        (vecSupp_subOneVec i).trans hiS.symm⟩, ?_⟩
      rintro u ⟨huA, huS⟩
      rcases Finset.mem_image.mp huA with ⟨j, _, rfl⟩
      rw [vecSupp_subOneVec, hiS] at huS
      have hj_eq : j = i := by
        by_contra hne
        have hmem : i ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i⟩
        rw [huS] at hmem
        exact (Finset.notMem_erase i Finset.univ) hmem
      rw [hj_eq]
  rw [isIAdmissible_iff_no_threeClash hI]
  intro v₁ hv₁ v₂ hv₂ v₃ hv₃ hc
  rcases Finset.mem_image.mp hv₁ with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp hv₂ with ⟨i₂, _, rfl⟩
  rcases Finset.mem_image.mp hv₃ with ⟨i₃, _, rfl⟩
  have hne₁₂ : i₁ ≠ i₂ := fun h ↦ hc.1 (congrArg subOneVec h)
  have hne₁₃ : i₁ ≠ i₃ := fun h ↦ hc.2.1 (congrArg subOneVec h)
  have hne₂₃ : i₂ ≠ i₃ := fun h ↦ hc.2.2.1 (congrArg subOneVec h)
  have middle_contra : ∀ {a b c : Fin m}, a < b → b < c →
      IsClashCoord (subOneVec a b) (subOneVec b b) (subOneVec c b) → False := by
    intro a b c hab hbc hcl
    have h1 : subOneVec a b = 1 := by simp [subOneVec_apply, hab]
    have h2 : subOneVec b b = 0 := by simp [subOneVec_apply]
    have h3 : subOneVec c b = 2 := by simp [subOneVec_apply, hbc, not_lt.mpr hbc.le]
    rw [h1, h2, h3] at hcl
    exact (by decide : ¬ IsClashCoord 1 0 2) hcl
  rcases lt_or_gt_of_ne hne₁₂ with h₁₂ | h₂₁
  · rcases lt_or_gt_of_ne hne₁₃ with h₁₃ | h₃₁
    · rcases lt_or_gt_of_ne hne₂₃ with h₂₃ | h₃₂
      · exact middle_contra h₁₂ h₂₃ (hc.2.2.2 i₂)
      · exact middle_contra h₁₃ h₃₂ (isClashCoord_swap₂₃ (hc.2.2.2 i₃))
    · exact middle_contra h₃₁ h₁₂ (isClashCoord_swap₁₂ (isClashCoord_swap₂₃ (hc.2.2.2 i₁)))
  · rcases lt_or_gt_of_ne hne₁₃ with h₁₃ | h₃₁
    · exact middle_contra h₂₁ h₁₃ (isClashCoord_swap₁₂ (hc.2.2.2 i₁))
    · rcases lt_or_gt_of_ne hne₂₃ with h₂₃ | h₃₂
      · exact middle_contra h₂₃ h₃₁ (isClashCoord_swap₂₃ (isClashCoord_swap₁₂ (hc.2.2.2 i₃)))
      · exact middle_contra h₃₂ h₂₁
          (isClashCoord_swap₂₃ (isClashCoord_swap₁₂ (isClashCoord_swap₂₃ (hc.2.2.2 i₂))))

/-- For every `m`, the singleton `{fun _ ↦ 1}` is an `I(m, m)` admissible set. -/
theorem isIAdmissible_self (m : ℕ) :
    IsIAdmissible m m ({fun _ : Fin m ↦ (1 : Fin 3)} : Finset (Fin m → Fin 3)) := by
  let v₀ : Fin m → Fin 3 := fun _ ↦ 1
  have hsupp : vecSupp v₀ = Finset.univ := by
    ext i; simp [v₀]
  have hI : IsI m m ({v₀} : Finset (Fin m → Fin 3)) := by
    rw [isI_iff]
    constructor
    · intro v hv
      rw [Finset.mem_singleton] at hv
      rw [hv, hsupp, Finset.card_univ, Fintype.card_fin]
    · intro S hS
      have hSuniv : S = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simp [hS])
      refine ⟨v₀, ⟨Finset.mem_singleton_self v₀, hsupp.trans hSuniv.symm⟩, ?_⟩
      rintro u ⟨hu, _⟩
      exact Finset.mem_singleton.mp hu
  rw [isIAdmissible_iff_no_threeClash hI]
  intro v₁ hv₁ v₂ hv₂ _ _ hc
  rw [Finset.mem_singleton] at hv₁ hv₂
  exact hc.1 (hv₁.trans hv₂.symm)

/-- For every parameter pair `(m, w)` with `0 < w ≤ m` outside the range `4 ≤ w ≤ m - 2`, an
`I(m, w)` admissible set exists. -/
theorem exists_isIAdmissible_of_not_between {m w : ℕ} (hw : 0 < w) (hwm : w ≤ m)
    (hnot : ¬ (4 ≤ w ∧ w + 2 ≤ m)) :
    ∃ A : Finset (Fin m → Fin 3), IsIAdmissible m w A := by
  have hcases : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = m - 1 ∨ w = m := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨monotypeSet 1 type1, isIAdmissible_type1 m⟩
  · exact ⟨monotypeSet 2 type12, isIAdmissible_type12 m⟩
  · exact ⟨monotypeSet 3 type121, isIAdmissible_type121 m⟩
  · exact ⟨Finset.univ.image (subOneVec (m := m)), isIAdmissible_sub_one m (by omega)⟩
  · exact ⟨{fun _ : Fin w ↦ 1}, isIAdmissible_self w⟩

end KnownConstructions

/-! ### 4. Compiled-Source Typo Counterexample (`type 123` vs `type 121`) -/

section SourceErrataWitness

/-- Natural-number-valued prefix type predicate: `v` has at least `k` nonzero coordinates and its
`i`-th nonzero entry has natural value `t i`. -/
def HasNatType {m k : ℕ} (t : Fin k → ℕ) (v : Fin m → Fin 3) : Prop :=
  ∃ h : k ≤ (vecSupp v).card,
    ∀ i : Fin k, (v ((vecSupp v).orderEmbOfFin rfl (Fin.castLE h i)) : ℕ) = t i

/-- Definitional equality for `HasNatType`. -/
lemma hasNatType_def {m k : ℕ} (t : Fin k → ℕ) (v : Fin m → Fin 3) :
    HasNatType t v =
      (∃ h : k ≤ (vecSupp v).card,
        ∀ i : Fin k, (v ((vecSupp v).orderEmbOfFin rfl (Fin.castLE h i)) : ℕ) = t i) := rfl

/-- Counterexample witnessing that for every `m ≥ 3`, the set of weight-`3` vectors in
`{0, 1, 2}^m` of type `![1, 2, 3]` is empty and hence does not form an `I(m, 3)` admissible set
(whereas `type 121` forms an `I(m, 3)` admissible set). -/
theorem not_isIAdmissible_natType123 {m : ℕ} (hm : 3 ≤ m) :
    ∀ A : Finset (Fin m → Fin 3),
      (∀ v, v ∈ A ↔ (vecSupp v).card = 3 ∧ HasNatType ![1, 2, 3] v) →
      ¬ IsIAdmissible m 3 A := by
  intro A hA hadm
  have hS : (Finset.image (Fin.castLE hm) (Finset.univ : Finset (Fin 3))).card = 3 := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨v, ⟨hvA, _⟩, _⟩ := hadm.1.2 _ hS
  have hnat := (hA v).mp hvA
  have h3 := hnat.2.2 ⟨2, by decide⟩
  have hlt : (v ((vecSupp v).orderEmbOfFin rfl (Fin.castLE hnat.2.1 ⟨2, by decide⟩)) : ℕ) < 3 :=
    Fin.isLt _
  have hval : (![1, 2, 3] : Fin 3 → ℕ) ⟨2, by decide⟩ = 3 := rfl
  omega

end SourceErrataWitness

end Papers.arxiv_2403_00478
