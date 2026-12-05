module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Dhar, "Classification of Certain
   Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy", arXiv:2406.17833,
   https://arxiv.org/abs/2406.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17833.Invariants

/-!
# Star-Matrix Products, Derived Series, and Lower Central Series

This module formalizes Section 2.1 Observation `multiplication by star matrix` of
`arXiv:2406.17833`, relating matrix-support multiplication (`supportMul`), iterated linear powers
(`supportPow`), and iterated squarings (`supportSqPow`) to the commutator `[N, N]`, lower central
series `lcsTerm N k` ($N^{k+1}$), and derived series `derivedTerm N k` ($N^{(k)} = N^{2^k}$) of
any purely nilpotent standard regular subalgebra `N = mkStdRegular S hc ∅`.

## Main declarations

* `supportMul`, `supportPow`, `supportSqPow`: star-matrix product $S \cdot T$, linear powers
  $S^{k+1}$, and squaring powers $S^{2^k}$ on `upperPairs n`.
* `isTransClosed_supportMul`, `isTransClosed_supportPow`, `isTransClosed_supportSqPow`:
  transitivity preservation.
* `commutatorSub_mkStdRegular_nilpotent`: `[N_S, N_S] = N_{S \cdot S}`.
* `derivedTerm_mkStdRegular_nilpotent`: `derivedTerm N_S k = N_{S^{2^k}}`.
* `lcsTerm_mkStdRegular_nilpotent`: `lcsTerm N_S k = N_{S^{k+1}}`.

## Source correspondence

Corresponds to Section 2.1 (Observation `multiplication by star matrix`) of `arXiv:2406.17833`.

## Formalization notes

In `multiplication by star matrix`, for a purely nilpotent regular subalgebra $N$, the $k$-th term
of the derived series has star support $N^{2^k}$ (`supportSqPow`), whereas the linear powers
$N^{k+1}$ (`supportPow`) used in the inductive proofs of Sections 4.1, 4.2, and 4.4 are the terms of
the lower central series `lcsTerm N k`. Both exact formulas are proved here. See
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-- Support product of two subsets of `upperPairs n`: `(i, j)` lies in `supportMul S T` iff
there exists `k` with `(i, k) ∈ S` and `(k, j) ∈ T`. -/
def supportMul {n : ℕ} (S T : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  (upperPairs n).filter fun p ↦ ∃ k : Fin n, (p.1, k) ∈ S ∧ (k, p.2) ∈ T

@[simp]
lemma mem_supportMul_iff {n : ℕ} {S T : Finset (Fin n × Fin n)} {p : Fin n × Fin n} :
    p ∈ supportMul S T ↔ p ∈ upperPairs n ∧ ∃ k : Fin n, (p.1, k) ∈ S ∧ (k, p.2) ∈ T := by
  simp [supportMul]

lemma supportMul_subset_upperPairs {n : ℕ} (S T : Finset (Fin n × Fin n)) :
    supportMul S T ⊆ upperPairs n :=
  Finset.filter_subset _ _

lemma isTransClosed_supportMul {n : ℕ} {S T : Finset (Fin n × Fin n)}
    (hST : supportMul S T ⊆ S) (hcS : IsTransClosed S) :
    IsTransClosed (supportMul S T) := by
  rw [isTransClosed_def]
  intro i k j hik hkj
  rw [mem_supportMul_iff] at hik hkj ⊢
  obtain ⟨hik_u, m₁, hm1S, hm1T⟩ := hik
  obtain ⟨hkj_u, m₂, hm2S, hm2T⟩ := hkj
  have h1 : (i, k) ∈ S := hST (mem_supportMul_iff.mpr ⟨hik_u, m₁, hm1S, hm1T⟩)
  have h2 : (i, m₂) ∈ S := (isTransClosed_def S).mp hcS i k m₂ h1 hm2S
  have hik_lt : i < k := mem_upperPairs_iff.mp hik_u
  have hkj_lt : k < j := mem_upperPairs_iff.mp hkj_u
  exact ⟨mem_upperPairs_iff.mpr (lt_trans hik_lt hkj_lt), m₂, h2, hm2T⟩

/-- Iterated linear power `S^{k+1}` of a star support (`supportPow S 0 = S`,
`supportPow S (k + 1) = supportMul S (supportPow S k)`), corresponding to the lower central
series `L^k`. -/
def supportPow {n : ℕ} (S : Finset (Fin n × Fin n)) : ℕ → Finset (Fin n × Fin n)
  | 0 => S
  | k + 1 => supportMul S (supportPow S k)

/-- Iterated squaring `S^{2^k}` of a star support (`supportSqPow S 0 = S`,
`supportSqPow S (k + 1) = supportMul (supportSqPow S k) (supportSqPow S k)`), corresponding to the
derived series `L^{(k)}`. -/
def supportSqPow {n : ℕ} (S : Finset (Fin n × Fin n)) : ℕ → Finset (Fin n × Fin n)
  | 0 => S
  | k + 1 => supportMul (supportSqPow S k) (supportSqPow S k)

@[simp]
lemma supportPow_zero {n : ℕ} (S : Finset (Fin n × Fin n)) : supportPow S 0 = S := by rfl

@[simp]
lemma supportPow_succ {n : ℕ} (S : Finset (Fin n × Fin n)) (k : ℕ) :
    supportPow S (k + 1) = supportMul S (supportPow S k) := by rfl

@[simp]
lemma supportSqPow_zero {n : ℕ} (S : Finset (Fin n × Fin n)) : supportSqPow S 0 = S := by rfl

@[simp]
lemma supportSqPow_succ {n : ℕ} (S : Finset (Fin n × Fin n)) (k : ℕ) :
    supportSqPow S (k + 1) = supportMul (supportSqPow S k) (supportSqPow S k) := by rfl

lemma supportMul_transClosed_subset {n : ℕ} {S T : Finset (Fin n × Fin n)}
    (hc : IsTransClosed S) (hT : T ⊆ S) : supportMul S T ⊆ S := by
  intro ⟨i, j⟩ hij
  obtain ⟨_, k, hik, hkj⟩ := mem_supportMul_iff.mp hij
  exact (isTransClosed_def S).mp hc i k j hik (hT hkj)

lemma supportPow_subset {n : ℕ} {S : Finset (Fin n × Fin n)} (hc : IsTransClosed S) :
    ∀ k : ℕ, supportPow S k ⊆ S
  | 0 => Finset.Subset.rfl
  | k + 1 => supportMul_transClosed_subset hc (supportPow_subset hc k)

lemma supportSqPow_subset {n : ℕ} {S : Finset (Fin n × Fin n)} (hc : IsTransClosed S) :
    ∀ k : ℕ, supportSqPow S k ⊆ S
  | 0 => Finset.Subset.rfl
  | k + 1 => by
    intro ⟨i, j⟩ hij
    obtain ⟨_, m, him, hmj⟩ := mem_supportMul_iff.mp hij
    exact (isTransClosed_def S).mp hc i m j (supportSqPow_subset hc k him)
      (supportSqPow_subset hc k hmj)

lemma isTransClosed_supportPow {n : ℕ} {S : Finset (Fin n × Fin n)} (hc : IsTransClosed S) :
    ∀ k : ℕ, IsTransClosed (supportPow S k)
  | 0 => hc
  | k + 1 => by
    rw [isTransClosed_def]
    intro i m j him hmj
    obtain ⟨him_u, _, _, _⟩ := mem_supportMul_iff.mp him
    obtain ⟨hmj_u, r₂, hr3, hr4⟩ := mem_supportMul_iff.mp hmj
    have himS : (i, m) ∈ S := supportPow_subset hc (k + 1) him
    have hi_r2 : (i, r₂) ∈ S := (isTransClosed_def S).mp hc i m r₂ himS hr3
    have him_lt : i < m := mem_upperPairs_iff.mp him_u
    have hmj_lt : m < j := mem_upperPairs_iff.mp hmj_u
    exact mem_supportMul_iff.mpr ⟨mem_upperPairs_iff.mpr (lt_trans him_lt hmj_lt), r₂, hi_r2, hr4⟩

lemma isTransClosed_supportSqPow {n : ℕ} {S : Finset (Fin n × Fin n)} (hc : IsTransClosed S) :
    ∀ k : ℕ, IsTransClosed (supportSqPow S k)
  | 0 => hc
  | k + 1 => by
    have ih := isTransClosed_supportSqPow hc k
    have hsub : supportMul (supportSqPow S k) (supportSqPow S k) ⊆ supportSqPow S k :=
      supportMul_transClosed_subset ih Finset.Subset.rfl
    exact isTransClosed_supportMul hsub ih

lemma isTransClosed_supportMul_self {n : ℕ} {S : Finset (Fin n × Fin n)} (hc : IsTransClosed S) :
    IsTransClosed (supportMul S S) :=
  isTransClosed_supportMul (supportMul_transClosed_subset hc Finset.Subset.rfl) hc

private lemma mem_strictlyUpperSL_of_mem_mkStdRegular_empty {n : ℕ}
    {S : Finset (Fin n × Fin n)} {hc : IsTransClosed S} {X : sl (Fin n) ℂ}
    (hX : X ∈ mkStdRegular S hc ∅) : X ∈ strictlyUpperSL n := by
  have hx := mem_mkStdRegular_iff.mp hX
  have hd0 : diagPart X = 0 := by
    rw [eq_sum_corootCoord_hSimple (diagPart_mem_diagSL X)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [corootCoord_diagPart, hx.2.2 i (Finset.notMem_empty i), zero_smul]
  have h1 := strictUpperPart_mem_strictlyUpperSL hx.1
  have h2 : strictUpperPart X = X := by
    have hsum := diagPart_add_strictUpperPart X
    rw [hd0, zero_add] at hsum
    exact hsum
  rwa [h2] at h1

/-- Bracket of a purely nilpotent standard regular subalgebra `N = mkStdRegular S hc ∅` with itself
is `mkStdRegular (supportMul S S) _ ∅`. -/
theorem commutatorSub_mkStdRegular_nilpotent {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) :
    commutatorSub (mkStdRegular S hc ∅) =
      mkStdRegular (supportMul S S) (isTransClosed_supportMul_self hc) ∅ := by
  let N := mkStdRegular S hc ∅
  let M := mkStdRegular (supportMul S S) (isTransClosed_supportMul_self hc) ∅
  have hlie : ∀ x y : N, ⁅x.1, y.1⁆ ∈ M := by
    intro x y
    have hx := mem_mkStdRegular_iff.mp x.2
    have hy := mem_mkStdRegular_iff.mp y.2
    have hxsu : x.1 ∈ strictlyUpperSL n := mem_strictlyUpperSL_of_mem_mkStdRegular_empty x.2
    have hysu : y.1 ∈ strictlyUpperSL n := mem_strictlyUpperSL_of_mem_mkStdRegular_empty y.2
    have hbr_su : ⁅x.1, y.1⁆ ∈ strictlyUpperSL n := (strictlyUpperSL n).lie_mem hxsu hysu
    change ⁅x.1, y.1⁆ ∈ mkStdRegular (supportMul S S) (isTransClosed_supportMul_self hc) ∅
    rw [mem_mkStdRegular_iff]
    refine ⟨strictlyUpperSL_le_upperSL n hbr_su, ?_, ?_⟩
    · intro ⟨i, j⟩ hij hnot
      rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hterm : ∀ A B : sl (Fin n) ℂ,
          A ∈ strictlyUpperSL n → B ∈ strictlyUpperSL n →
          (∀ p ∈ upperPairs n, p ∉ S → A.val p.1 p.2 = 0) →
          (∀ p ∈ upperPairs n, p ∉ S → B.val p.1 p.2 = 0) →
          A.val i k * B.val k j = 0 := by
        intro A B hAsu hBsu hAS hBS
        by_cases hik : i < k
        · by_cases hkj : k < j
          · by_cases h1 : (i, k) ∈ S
            · have h2 : (k, j) ∉ S := fun h2 ↦
                hnot (mem_supportMul_iff.mpr ⟨hij, k, h1, h2⟩)
              rw [hBS (k, j) (mem_upperPairs_iff.mpr hkj) h2, mul_zero]
            · rw [hAS (i, k) (mem_upperPairs_iff.mpr hik) h1, zero_mul]
          · rw [mem_strictlyUpperSL_iff.mp hBsu k j (not_lt.mp hkj), mul_zero]
        · rw [mem_strictlyUpperSL_iff.mp hAsu i k (not_lt.mp hik), zero_mul]
      rw [hterm x.1 y.1 hxsu hysu hx.2.1 hy.2.1, hterm y.1 x.1 hysu hxsu hy.2.1 hx.2.1, sub_self]
    · intro i _
      have hd0 := diagPart_eq_zero_of_mem_strictlyUpperSL hbr_su
      rw [← corootCoord_diagPart, hd0, corootCoord_zero]
  let Mideal : LieIdeal ℂ N :=
    { toSubmodule := M.toSubmodule.comap N.incl.toLinearMap
      lie_mem := fun {x y} _ ↦ hlie x y }
  apply le_antisymm
  · intro Z hZ
    obtain ⟨z, hz, rfl⟩ := mem_commutatorSub_iff.mp hZ
    have hle : (LieAlgebra.derivedSeries ℂ N 1 : LieIdeal ℂ N) ≤ Mideal := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
      intro a _ b _
      exact hlie a b
    exact hle hz
  · intro Z hZ
    have hZsub : Z ∈ M.toSubmodule := hZ
    rw [mkStdRegular_toSubmodule_eq_span (supportMul S S) (supportMul_subset_upperPairs S S)
      (isTransClosed_supportMul_self hc) ∅] at hZsub
    have hle : Submodule.span ℂ
        ({X | ∃ (p : Fin n × Fin n) (hp : p ∈ supportMul S S),
          X = eMat p.1 p.2 (ne_of_lt (mem_upperPairs_iff.mp
            (supportMul_subset_upperPairs S S hp)))} ∪
          (hSimple '' ((∅ : Finset (Fin (n - 1))) : Set (Fin (n - 1))))) ≤
        (commutatorSub N).toSubmodule := by
      rw [Submodule.span_le]
      rintro X (⟨⟨i, j⟩, hij, rfl⟩ | ⟨_, hi, _⟩)
      · obtain ⟨hij_u, k, hik, hkj⟩ := mem_supportMul_iff.mp hij
        have hik_lt : i < k := mem_upperPairs_iff.mp (hS hik)
        have hkj_lt : k < j := mem_upperPairs_iff.mp (hS hkj)
        have hij_lt : i < j := mem_upperPairs_iff.mp hij_u
        have h1 : eMat i k (ne_of_lt hik_lt) ∈ N := (eMat_mem_mkStdRegular_iff hik_lt).mpr hik
        have h2 : eMat k j (ne_of_lt hkj_lt) ∈ N := (eMat_mem_mkStdRegular_iff hkj_lt).mpr hkj
        change eMat i j (ne_of_lt hij_lt) ∈ commutatorSub N
        rw [mem_commutatorSub_iff]
        refine ⟨⁅(⟨eMat i k (ne_of_lt hik_lt), h1⟩ : N),
          ⟨eMat k j (ne_of_lt hkj_lt), h2⟩⁆, ?_, ?_⟩
        · rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            LieAlgebra.derivedSeriesOfIdeal_zero]
          exact LieSubmodule.lie_mem_lie trivial trivial
        · exact lie_eMat_eMat_of_eq (ne_of_lt hik_lt) (ne_of_lt hkj_lt) (ne_of_lt hij_lt)
      · simp at hi
    exact hle hZsub

private lemma derivedTerm_succ_eq_commutatorSub {n : ℕ} (N : LieSubalgebra ℂ (sl (Fin n) ℂ))
    (k : ℕ) : derivedTerm N (k + 1) = commutatorSub (derivedTerm N k) := by
  have hcomm : ∀ I : LieIdeal ℂ N,
      ((⁅I, I⁆ : LieIdeal ℂ N).toLieSubalgebra.map N.incl) =
        commutatorSub (I.toLieSubalgebra.map N.incl) := by
    intro I
    apply le_antisymm
    · let Msub := I.toLieSubalgebra.map N.incl
      have hjac : ∀ (x : N) (a b : Msub), ⁅x.1, ⁅a.1, b.1⁆⁆ ∈ commutatorSub Msub := by
        intro x a b
        rcases a.2 with ⟨a', ha', ha_eq⟩
        rcases b.2 with ⟨b', hb', hb_eq⟩
        have ha_val : a'.1 = a.1 := ha_eq
        have hb_val : b'.1 = b.1 := hb_eq
        have hxa : ⁅x, a'⁆ ∈ I := LieSubmodule.lie_mem I ha'
        have hxb : ⁅x, b'⁆ ∈ I := LieSubmodule.lie_mem I hb'
        have h1 : (⁅x, a'⁆ : N).1 ∈ Msub := ⟨⁅x, a'⁆, hxa, rfl⟩
        have h2 : (⁅x, b'⁆ : N).1 ∈ Msub := ⟨⁅x, b'⁆, hxb, rfl⟩
        have hm1 : ⁅(⟨(⁅x, a'⁆ : N).1, h1⟩ : Msub), b⁆ ∈ LieAlgebra.derivedSeries ℂ Msub 1 := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            LieAlgebra.derivedSeriesOfIdeal_zero]
          exact LieSubmodule.lie_mem_lie trivial trivial
        have hm2 : ⁅a, (⟨(⁅x, b'⁆ : N).1, h2⟩ : Msub)⁆ ∈ LieAlgebra.derivedSeries ℂ Msub 1 := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            LieAlgebra.derivedSeriesOfIdeal_zero]
          exact LieSubmodule.lie_mem_lie trivial trivial
        have hsum : ⁅(⁅x, a'⁆ : N).1, b.1⁆ + ⁅a.1, (⁅x, b'⁆ : N).1⁆ ∈ commutatorSub Msub :=
          (commutatorSub Msub).add_mem (mem_commutatorSub_iff.mpr ⟨_, hm1, rfl⟩)
            (mem_commutatorSub_iff.mpr ⟨_, hm2, rfl⟩)
        have hjac0 : ⁅⁅x.1, a'.1⁆, b'.1⁆ = ⁅x.1, ⁅a'.1, b'.1⁆⁆ - ⁅a'.1, ⁅x.1, b'.1⁆⁆ :=
          lie_lie x.1 a'.1 b'.1
        have heq : ⁅x.1, ⁅a.1, b.1⁆⁆ = ⁅(⁅x, a'⁆ : N).1, b.1⁆ + ⁅a.1, (⁅x, b'⁆ : N).1⁆ := by
          rw [← ha_val, ← hb_val]
          change ⁅x.1, ⁅a'.1, b'.1⁆⁆ = ⁅⁅x.1, a'.1⁆, b'.1⁆ + ⁅a'.1, ⁅x.1, b'.1⁆⁆
          rw [hjac0, sub_add_cancel]
        rwa [heq]
      have hKideal : ∀ (x : N) (y : Msub),
          y ∈ LieAlgebra.derivedSeries ℂ Msub 1 → ⁅x.1, y.1⁆ ∈ commutatorSub Msub := by
        intro x
        let Lx : LieIdeal ℂ Msub :=
          { toSubmodule :=
              { carrier := {y : Msub | ⁅x.1, y.1⁆ ∈ commutatorSub Msub}
                add_mem' := fun {u v} hu hv ↦ by
                  change ⁅x.1, u.1 + v.1⁆ ∈ commutatorSub Msub
                  rw [lie_add]; exact (commutatorSub Msub).add_mem hu hv
                zero_mem' := by
                  change ⁅x.1, (0 : Msub).1⁆ ∈ commutatorSub Msub
                  simp
                smul_mem' := fun c {u} hu ↦ by
                  change ⁅x.1, c • u.1⁆ ∈ commutatorSub Msub
                  rw [lie_smul]; exact (commutatorSub Msub).smul_mem c hu }
            lie_mem := fun {a b} _ ↦ hjac x a b }
        intro y hy
        have hle : LieAlgebra.derivedSeries ℂ Msub 1 ≤ Lx := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
          intro a _ b _
          exact hjac x a b
        exact hle hy
      let K : LieIdeal ℂ N :=
        { toSubmodule := (commutatorSub Msub).toSubmodule.comap N.incl.toLinearMap
          lie_mem := fun {x y} hy ↦ by
            rcases mem_commutatorSub_iff.mp hy with ⟨z, hz, hz_eq⟩
            have hz_val : z.1 = y.1 := hz_eq
            have hmem := hKideal x z hz
            change ⁅x.1, y.1⁆ ∈ commutatorSub Msub
            rwa [← hz_val] }
      rintro Z ⟨z, hz, rfl⟩
      have hle : (⁅I, I⁆ : LieIdeal ℂ N) ≤ K := by
        rw [LieSubmodule.lie_le_iff]
        intro a ha b hb
        have ha' : a.1 ∈ Msub := ⟨a, ha, rfl⟩
        have hb' : b.1 ∈ Msub := ⟨b, hb, rfl⟩
        change ⁅a.1, b.1⁆ ∈ commutatorSub Msub
        rw [mem_commutatorSub_iff]
        refine ⟨⁅(⟨a.1, ha'⟩ : Msub), ⟨b.1, hb'⟩⁆, ?_, rfl⟩
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie trivial trivial
      exact hle hz
    · intro Z hZ
      obtain ⟨z, hz, rfl⟩ := mem_commutatorSub_iff.mp hZ
      let J : LieIdeal ℂ (I.toLieSubalgebra.map N.incl) :=
        { toSubmodule := ((⁅I, I⁆ : LieIdeal ℂ N).toLieSubalgebra.map N.incl).toSubmodule.comap
            (I.toLieSubalgebra.map N.incl).incl.toLinearMap
          lie_mem := fun {x y} hy ↦ by
            rcases x.2 with ⟨x', hx', hx_eq⟩
            rcases hy with ⟨y', hy', hy_eq⟩
            have hx_val : x'.1 = x.1 := hx_eq
            have hy_val : y'.1 = y.1 := hy_eq
            refine ⟨⁅x', y'⁆, LieSubmodule.lie_mem _ hy', ?_⟩
            change ⁅x'.1, y'.1⁆ = ⁅x.1, y.1⁆
            rw [hx_val, hy_val] }
      have hle : LieAlgebra.derivedSeries ℂ (I.toLieSubalgebra.map N.incl) 1 ≤ J := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
        intro a _ b _
        rcases a.2 with ⟨a', ha', ha_eq⟩
        rcases b.2 with ⟨b', hb', hb_eq⟩
        have ha_val : a'.1 = a.1 := ha_eq
        have hb_val : b'.1 = b.1 := hb_eq
        refine ⟨⁅a', b'⁆, LieSubmodule.lie_mem_lie ha' hb', ?_⟩
        change ⁅a'.1, b'.1⁆ = ⁅a.1, b.1⁆
        rw [ha_val, hb_val]
      exact hle hz
  have heq : LieAlgebra.derivedSeries ℂ N (k + 1) =
      ⁅LieAlgebra.derivedSeries ℂ N k, LieAlgebra.derivedSeries ℂ N k⁆ := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
  rw [derivedTerm_def, derivedTerm_def, heq]
  exact hcomm (LieAlgebra.derivedSeries ℂ N k)

/-- Observation `multiplication by star matrix` (derived series): for a purely nilpotent regular
subalgebra `N = mkStdRegular S hc ∅`, its `k`-th derived series term has star support
`supportSqPow S k` (corresponding to `N^{2^k}`). -/
theorem derivedTerm_mkStdRegular_nilpotent {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) :
    ∀ k : ℕ, derivedTerm (mkStdRegular S hc ∅) k =
      mkStdRegular (supportSqPow S k) (isTransClosed_supportSqPow hc k) ∅
  | 0 => by
    rw [derivedTerm_zero]; rfl
  | k + 1 => by
    have ih := derivedTerm_mkStdRegular_nilpotent S hS hc k
    rw [derivedTerm_succ_eq_commutatorSub, ih]
    exact commutatorSub_mkStdRegular_nilpotent (supportSqPow S k)
      (Finset.Subset.trans (supportSqPow_subset hc k) hS) (isTransClosed_supportSqPow hc k)

private lemma supportPow_comm_left {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) :
    ∀ m : ℕ, supportMul (supportPow S m) S = supportMul S (supportPow S m)
  | 0 => rfl
  | m + 1 => by
    have ihm := supportPow_comm_left hS hc m
    ext ⟨i, j⟩
    simp only [supportPow, mem_supportMul_iff]
    constructor
    · rintro ⟨hij, r, ⟨_, q, hiq, hqr⟩, hrj⟩
      refine ⟨hij, q, hiq, ?_⟩
      have hq_lt : q < j := lt_trans (mem_upperPairs_iff.mp (hS (supportPow_subset hc m hqr)))
        (mem_upperPairs_iff.mp (hS hrj))
      have hqj : (q, j) ∈ supportMul (supportPow S m) S :=
        mem_supportMul_iff.mpr ⟨mem_upperPairs_iff.mpr hq_lt, r, hqr, hrj⟩
      rw [ihm] at hqj
      exact mem_supportMul_iff.mp hqj
    · rintro ⟨hij, q, hiq, hqj_raw⟩
      have hqj : (q, j) ∈ supportMul S (supportPow S m) := mem_supportMul_iff.mpr hqj_raw
      rw [← ihm] at hqj
      obtain ⟨_, r, hqr, hrj⟩ := mem_supportMul_iff.mp hqj
      have hir_lt : i < r := lt_trans (mem_upperPairs_iff.mp (hS hiq))
        (mem_upperPairs_iff.mp (hS (supportPow_subset hc m hqr)))
      exact ⟨hij, r, ⟨mem_upperPairs_iff.mpr hir_lt, q, hiq, hqr⟩, hrj⟩

private lemma supportMul_supportPow_subset {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hc : IsTransClosed S) : ∀ m : ℕ, supportMul S (supportPow S m) ⊆ supportPow S m
  | 0 => supportMul_transClosed_subset hc Finset.Subset.rfl
  | m + 1 => by
    intro ⟨a, b⟩ hab
    obtain ⟨hab_u, q, haq, hqb⟩ := mem_supportMul_iff.mp hab
    obtain ⟨_, w, hqw, hwb⟩ := mem_supportMul_iff.mp hqb
    exact mem_supportMul_iff.mpr ⟨hab_u, w,
      (isTransClosed_def S).mp hc a q w haq hqw, hwb⟩

/-- Lower central series version of Observation `multiplication by star matrix`: for a purely
nilpotent regular subalgebra `N = mkStdRegular S hc ∅`, its `k`-th lower central series term
`lcsTerm N k` equals `mkStdRegular (supportPow S k) _ ∅` (corresponding to `N^{k+1}`). -/
theorem lcsTerm_mkStdRegular_nilpotent {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) :
    ∀ k : ℕ, lcsTerm (mkStdRegular S hc ∅) k =
      mkStdRegular (supportPow S k) (isTransClosed_supportPow hc k) ∅
  | 0 => by rw [lcsTerm_zero]; rfl
  | k + 1 => by
    let N := mkStdRegular S hc ∅
    have ih := lcsTerm_mkStdRegular_nilpotent S hS hc k
    let T := supportPow S k
    have hTsub : T ⊆ S := supportPow_subset hc k
    have hTu : T ⊆ upperPairs n := Finset.Subset.trans hTsub hS
    have hcT : IsTransClosed T := isTransClosed_supportPow hc k
    have hcST : IsTransClosed (supportMul S T) := isTransClosed_supportPow hc (k + 1)
    let M := mkStdRegular (supportMul S T) hcST ∅
    have hcomm_sup : supportMul T S = supportMul S T := supportPow_comm_left hS hc k
    have hbr_mem : ∀ (a b : N), b.1 ∈ mkStdRegular T hcT ∅ → ⁅a.1, b.1⁆ ∈ M := by
      intro a b hbM
      have ha := mem_mkStdRegular_iff.mp a.2
      have hb' := mem_mkStdRegular_iff.mp hbM
      have hasu : a.1 ∈ strictlyUpperSL n := mem_strictlyUpperSL_of_mem_mkStdRegular_empty a.2
      have hbsu : b.1 ∈ strictlyUpperSL n := mem_strictlyUpperSL_of_mem_mkStdRegular_empty hbM
      have hbr_su : ⁅a.1, b.1⁆ ∈ strictlyUpperSL n := (strictlyUpperSL n).lie_mem hasu hbsu
      change ⁅a.1, b.1⁆ ∈ mkStdRegular (supportMul S T) hcST ∅
      rw [mem_mkStdRegular_iff]
      refine ⟨strictlyUpperSL_le_upperSL n hbr_su, ?_, ?_⟩
      · intro ⟨i, j⟩ hij hnot
        rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have h1 : a.1.val i r * b.1.val r j = 0 := by
          by_cases hir : i < r
          · by_cases hrj : r < j
            · by_cases haS : (i, r) ∈ S
              · have hbT : (r, j) ∉ T := fun hbT ↦
                  hnot (mem_supportMul_iff.mpr ⟨hij, r, haS, hbT⟩)
                rw [hb'.2.1 (r, j) (mem_upperPairs_iff.mpr hrj) hbT, mul_zero]
              · rw [ha.2.1 (i, r) (mem_upperPairs_iff.mpr hir) haS, zero_mul]
            · rw [mem_strictlyUpperSL_iff.mp hbsu r j (not_lt.mp hrj), mul_zero]
          · rw [mem_strictlyUpperSL_iff.mp hasu i r (not_lt.mp hir), zero_mul]
        have h2 : b.1.val i r * a.1.val r j = 0 := by
          by_cases hir : i < r
          · by_cases hrj : r < j
            · by_cases hbT : (i, r) ∈ T
              · have haS : (r, j) ∉ S := fun haS ↦ by
                  have hmem : (i, j) ∈ supportMul T S :=
                    mem_supportMul_iff.mpr ⟨hij, r, hbT, haS⟩
                  rw [hcomm_sup] at hmem
                  exact hnot hmem
                rw [ha.2.1 (r, j) (mem_upperPairs_iff.mpr hrj) haS, mul_zero]
              · rw [hb'.2.1 (i, r) (mem_upperPairs_iff.mpr hir) hbT, zero_mul]
            · rw [mem_strictlyUpperSL_iff.mp hasu r j (not_lt.mp hrj), mul_zero]
          · rw [mem_strictlyUpperSL_iff.mp hbsu i r (not_lt.mp hir), zero_mul]
        rw [h1, h2, sub_self]
      · intro i _
        have hd0 := diagPart_eq_zero_of_mem_strictlyUpperSL hbr_su
        rw [← corootCoord_diagPart, hd0, corootCoord_zero]
    have hMsubT : ∀ X ∈ M, X ∈ mkStdRegular T hcT ∅ := by
      intro X hX
      have hX' := mem_mkStdRegular_iff.mp hX
      rw [mem_mkStdRegular_iff]
      exact ⟨hX'.1, fun p hp hpT ↦ hX'.2.1 p hp fun hpM ↦
        hpT (supportMul_supportPow_subset hc k hpM), hX'.2.2⟩
    let Mideal : LieIdeal ℂ N :=
      { toSubmodule := M.toSubmodule.comap N.incl.toLinearMap
        lie_mem := fun {x y} hy ↦ hbr_mem x y (hMsubT y.1 hy) }
    apply le_antisymm
    · intro Z hZ
      obtain ⟨z, hz, rfl⟩ := mem_lcsTerm_iff.mp hZ
      have hle : LieModule.lowerCentralSeries ℂ N N (k + 1) ≤ Mideal := by
        rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
        intro a _ b hb
        have hbM : b.1 ∈ mkStdRegular T hcT ∅ := by
          rw [← ih]; exact mem_lcsTerm_iff.mpr ⟨b, hb, rfl⟩
        exact hbr_mem a b hbM
      exact hle hz
    · intro Z hZ
      have hZsub : Z ∈ M.toSubmodule := hZ
      rw [mkStdRegular_toSubmodule_eq_span (supportMul S T) (supportMul_subset_upperPairs S T)
        hcST ∅] at hZsub
      have hle : Submodule.span ℂ
          ({X | ∃ (p : Fin n × Fin n) (hp : p ∈ supportMul S T),
            X = eMat p.1 p.2 (ne_of_lt (mem_upperPairs_iff.mp
              (supportMul_subset_upperPairs S T hp)))} ∪
            (hSimple '' ((∅ : Finset (Fin (n - 1))) : Set (Fin (n - 1))))) ≤
          (lcsTerm N (k + 1)).toSubmodule := by
        rw [Submodule.span_le]
        rintro X (⟨⟨i, j⟩, hij, rfl⟩ | ⟨_, hi, _⟩)
        · obtain ⟨hij_u, r, hir, hrj⟩ := mem_supportMul_iff.mp hij
          have hir_lt : i < r := mem_upperPairs_iff.mp (hS hir)
          have hrj_lt : r < j := mem_upperPairs_iff.mp (hTu hrj)
          have hij_lt : i < j := mem_upperPairs_iff.mp hij_u
          have h1 : eMat i r (ne_of_lt hir_lt) ∈ N := (eMat_mem_mkStdRegular_iff hir_lt).mpr hir
          have h2M : eMat r j (ne_of_lt hrj_lt) ∈ lcsTerm N k := by
            rw [ih]; exact (eMat_mem_mkStdRegular_iff hrj_lt).mpr hrj
          rcases mem_lcsTerm_iff.mp h2M with ⟨b, hb, hb_eq⟩
          have hb_val : b.1 = eMat r j (ne_of_lt hrj_lt) := hb_eq
          change eMat i j (ne_of_lt hij_lt) ∈ lcsTerm N (k + 1)
          rw [mem_lcsTerm_iff]
          refine ⟨⁅(⟨eMat i r (ne_of_lt hir_lt), h1⟩ : N), b⁆, ?_, ?_⟩
          · rw [LieModule.lowerCentralSeries_succ]
            exact LieSubmodule.lie_mem_lie trivial hb
          · change ⁅eMat i r (ne_of_lt hir_lt), b.1⁆ = eMat i j (ne_of_lt hij_lt)
            rw [hb_val]
            exact lie_eMat_eMat_of_eq (ne_of_lt hir_lt) (ne_of_lt hrj_lt) (ne_of_lt hij_lt)
        · simp at hi
      exact hle hZsub

end

end Papers.arxiv_2406_17833
