module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxin Zhang, "Characteristic Polynomials
   of Deformations of Coxeter Arrangements Via Levels of Regions", arXiv:2411.03756,
   https://arxiv.org/abs/2411.03756, DOI: https://doi.org/10.1007/s00454-026-00826-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03756.MCatalanBijection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Region Levels and Characteristic Polynomial of $m$-Catalan Arrangements

Unconditional formalization of Theorem 3.4 and the explicit characteristic polynomial of the
$m$-Catalan arrangement $\mathcal{C}_{n,[m]}$ from Section 3.3 of `arXiv:2411.03756` (Ningxin
Zhang, *Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels of
Regions*), proved under standard Lean axioms.

## Proof structure

1. **Exact region level**: For `1 ≤ n` and `1 ≤ m`, computing the recession cone of a fundamental
   chamber region `R` shows `regionLevel R.1 = subdiagHitCount (regionToSubdiagHit R)`.
2. **Theorem 3.4 and characteristic polynomial**: Combining the Weyl-chamber symmetry and bijection
   in `MCatalanBijection.lean` with the generating-series and Lagrange–Bürmann enumeration in
   `MCatalanEnumeration.lean` proves `mul_regionLevelCount_mCatalanArrangement`,
   `regionLevelCount_mCatalanArrangement`, and `charPolyRat_mCatalanArrangement`.

## Main declarations

- **Region level identification**: `regionLevel_chamberRegion_eq_subdiagHitCount`.
- **Theorem 3.4 and $m$-Catalan characteristic polynomial**:
  `mul_regionLevelCount_mCatalanArrangement`, `regionLevelCount_mCatalanArrangement`,
  `charPolyRat_mCatalanArrangement`.

## Source correspondence

- `main.tex` Section 3.3 (lines 427–437): Theorem 3.4 and the
  resulting explicit characteristic polynomial of $\mathcal{C}_{n,[m]}$.

## Formalization Notes

None (the standard index bounds $1 \le n$ and $1 \le m$ are stated explicitly as hypotheses).
-/

public section

namespace Papers.arxiv_2411_03756

open scoped Finset Polynomial
open HyperplaneArrangement
open Module (finrank)

/-! ### 1. Exact region level via the recession cone -/

section RegionLevel

private lemma regionLevel_eq_finrank_span_recession {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (R : Region A) :
    regionLevel R =
      finrank ℝ (Submodule.span ℝ
        {v : EuclideanSpace ℝ (Fin n) | ∀ y ∈ R, ∀ t : ℝ, 0 ≤ t → y + t • v ∈ R}) := by
  obtain ⟨σ, hne, hEq⟩ := (isRegion_iff_exists_openSignChamber A (R : Set _)).mp R.isRegion
  rw [regionLevel_eq_subsetLevel, hEq, openSignChamber_def]
  rw [openSignChamber_def] at hEq
  rw [hEq] at hne
  have hrec := recessionSet_openPolyhedron_eq (g := fun H : ↥A ↦
      if σ H then H.1.toDualPair.1 else -H.1.toDualPair.1)
    (d := fun H : ↥A ↦ if σ H then H.1.toDualPair.2 else -H.1.toDualPair.2) hne
  rw [← hEq] at hrec
  simp only [SetLike.mem_coe] at hrec
  rw [subsetLevel_openPolyhedron _ _ hne, ← hrec]

private lemma pointSubdiagFun_eq_mul_iff {n m : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i j : Fin n, i < j → x i < x j) (j : Fin n) :
    pointSubdiagFun n m x j = m * j.val ↔
      ∀ h : 0 < j.val, (m : ℝ) < x j - x ⟨j.val - 1, by omega⟩ := by
  classical
  let Pj := Finset.univ.filter fun p : Fin n × Fin m ↦ p.1 < j
  have hPj_card : Pj.card = m * j.val := by
    have hprod : Pj =
        (Finset.univ.filter fun i : Fin n ↦ i < j) ×ˢ (Finset.univ : Finset (Fin m)) := by
      ext p
      simp [Pj]
    rw [hprod, Finset.card_product, card_fin_filter_lt, Finset.card_fin, Nat.mul_comm]
  rw [pointSubdiagFun_eq_filter_lt hx]
  change (Pj.filter fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j).card = m * j.val ↔ _
  rw [← hPj_card]
  have hiff_all :
      (Pj.filter fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j).card = Pj.card ↔
        ∀ p ∈ Pj, x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j := by
    constructor
    · intro hcard p hp
      have hset := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Pj) hcard.ge
      rw [← hset] at hp
      exact (Finset.mem_filter.mp hp).2
    · intro hall
      have hset : (Pj.filter fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j) = Pj :=
        Finset.filter_true_of_mem hall
      rw [hset]
  rw [hiff_all]
  constructor
  · intro hall hj
    let p : Fin n × Fin m := (⟨j.val - 1, by omega⟩, ⟨m - 1, by omega⟩)
    have hp : p ∈ Pj := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩
    have hlt := hall p hp
    have hm_eq : ((p.2.val + 1 : ℕ) : ℝ) = (m : ℝ) := by
      have hN : m - 1 + 1 = m := by omega
      exact_mod_cast hN
    dsimp only [p] at hlt hm_eq
    linarith
  · intro hgap p hp
    have hp_lt : p.1.val < j.val := (Finset.mem_filter.mp hp).2
    have hj_pos : 0 < j.val := by omega
    have hprev_le : p.1 ≤ ⟨j.val - 1, by omega⟩ :=
      Fin.le_def.mpr (show p.1.val ≤ j.val - 1 by omega)
    have hx_le : x p.1 ≤ x ⟨j.val - 1, by omega⟩ := by
      rcases eq_or_lt_of_le hprev_le with heq | hlt
      · rw [heq]
      · exact (hx _ _ hlt).le
    have hr_le : ((p.2.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (p.2.isLt : p.2.val + 1 ≤ m)
    have hg := hgap hj_pos
    linarith

private lemma gap_ne_m_of_mem_mCatalan {n m : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ setAffineComplement (mCatalanArrangement n m))
    {k : Fin n} (hk : 0 < k.val) :
    x k - x ⟨k.val - 1, by omega⟩ ≠ (m : ℝ) := by
  have hne : (⟨k.val - 1, by omega⟩ : Fin n) ≠ k := by
    intro h
    have := congrArg Fin.val h
    dsimp only at this
    omega
  let r : Fin m := ⟨m - 1, by omega⟩
  have hsh := mCatalan_ne_shift hx hne r
  have hm_eq : ((r.val + 1 : ℕ) : ℝ) = (m : ℝ) := by
    have hN : m - 1 + 1 = m := by omega
    exact_mod_cast hN
  rw [hm_eq] at hsh
  intro heq
  apply hsh
  linarith

private lemma eq_of_step_eq {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {i j : Fin n} (hij : i ≤ j)
    (hstep : ∀ k : Fin n, i.val < k.val → k.val ≤ j.val →
      v ⟨k.val - 1, by omega⟩ = v k) :
    v i = v j := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  have haux : ∀ m : ℕ, ∀ hm : m < n, a ≤ m →
      (∀ k : Fin n, a < k.val → k.val ≤ m → v ⟨k.val - 1, by omega⟩ = v k) →
      v ⟨a, ha⟩ = v ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm ham _
      have : a = 0 := by omega
      subst this
      rfl
    | succ m' ih =>
      intro hm ham hst
      rcases eq_or_lt_of_le ham with rfl | hlt
      · rfl
      · have h1 : v ⟨a, ha⟩ = v ⟨m', by omega⟩ :=
          ih (by omega) (by omega) fun k hk1 hk2 ↦ hst k hk1 (by omega)
        have h2 : v ⟨m', by omega⟩ = v ⟨m' + 1, hm⟩ := by
          simpa using hst ⟨m' + 1, hm⟩ (by omega) le_rfl
        exact h1.trans h2
  exact haux b hb hij hstep

private noncomputable def stepVec (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if j ≤ i then (1 : ℝ) else 0

private lemma stepVec_apply (n : ℕ) (j i : Fin n) :
    stepVec n j i = if j ≤ i then (1 : ℝ) else 0 := by
  rfl

private lemma finset_sum_stepVec_eval {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ j : Fin n,
      (if j.val = 0 then v j else v j - v ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) •
        stepVec n j) i = v i := by
  classical
  have heval : ∀ (S : Finset (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin n)) (k : Fin n),
      (∑ j ∈ S, f j) k = ∑ j ∈ S, f j k := by
    intro S f k
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  let c : Fin n → ℝ := fun j ↦
    if j.val = 0 then v j else v j - v ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  change (∑ j : Fin n, c j • stepVec n j) i = v i
  rw [heval]
  have hterm : ∀ j : Fin n, (c j • stepVec n j) i = if j ≤ i then c j else 0 := by
    intro j
    simp only [PiLp.smul_apply, smul_eq_mul, stepVec_apply, mul_ite, mul_one, mul_zero]
  simp only [hterm, ← Finset.sum_filter]
  have hsum : ∀ (k : ℕ) (hk : k < n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨k, hk⟩), c j = v ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hset : (Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ by rw [h]⟩
      rw [hset, Finset.sum_singleton]
      simp [c]
    | succ k' ih =>
      intro hk
      let last : Fin n := ⟨k' + 1, hk⟩
      have hset : (Finset.univ.filter fun j : Fin n ↦ j ≤ last) =
          insert last (Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨k', by omega⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, last]
        constructor
        · intro hle
          have hv : j.val ≤ k' + 1 := hle
          rcases eq_or_lt_of_le hv with heq | hlt
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (Fin.mk_le_mk.mpr (by omega))
        · rintro (rfl | hle)
          · exact le_rfl
          · exact le_trans hle (Fin.mk_le_mk.mpr (Nat.le_succ k'))
      have hnot : last ∉ Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨k', by omega⟩ := by
        simp [last, Fin.le_def]
      rw [hset, Finset.sum_insert hnot, ih (by omega)]
      dsimp only [c, last]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring
  rcases i with ⟨k, hk⟩
  exact hsum k hk

/-- The level of a fundamental-chamber region `R` of `\mathcal{C}_{n,[m]}` equals the diagonal
hit count of its associated subdiagonal sequence. -/
theorem regionLevel_chamberRegion_eq_subdiagHitCount {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (R : ChamberRegion n m) :
    regionLevel R.1 = subdiagHitCount (regionToSubdiagHit R) := by
  classical
  let x := R.1.nonempty.some
  have hx : x ∈ R.1 := R.1.nonempty.some_mem
  have hxC : x ∈ setAffineComplement (mCatalanArrangement n m) :=
    R.1.subset_setAffineComplement hx
  let Hx : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ pointSubdiagFun n m x j = m * j.val
  have h0_mem : (⟨0, hn⟩ : Fin n) ∈ Hx := by
    simp [Hx, pointSubdiagFun_zero (R.2 x hx) hn]
  have hHx_iff : ∀ k : Fin n, ∀ hk : 0 < k.val,
      k ∉ Hx ↔ x k - x ⟨k.val - 1, by omega⟩ < (m : ℝ) := by
    intro k hk
    simp only [Hx, Finset.mem_filter, Finset.mem_univ, true_and,
      pointSubdiagFun_eq_mul_iff hm (R.2 x hx)]
    have hne := gap_ne_m_of_mem_mCatalan hm hxC hk
    constructor
    · intro hnot
      have hnot_gt : ¬ ((m : ℝ) < x k - x ⟨k.val - 1, by omega⟩) := fun hgt ↦
        hnot (fun _ ↦ hgt)
      exact lt_of_le_of_ne (not_lt.mp hnot_gt) hne
    · intro hlt hall
      exact lt_asymm hlt (hall hk)
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    {v | (∀ i j : Fin n, i ≤ j → v i ≤ v j) ∧
      ∀ k : Fin n, ∀ hk : 0 < k.val, k ∉ Hx → v ⟨k.val - 1, by omega⟩ = v k}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {v | ∀ k : Fin n, ∀ hk : 0 < k.val, k ∉ Hx → v ⟨k.val - 1, by omega⟩ = v k}
      add_mem' := fun {u v} hu hv k hk hnot ↦ by
        simp only [PiLp.add_apply, hu k hk hnot, hv k hk hnot]
      zero_mem' := fun _ _ _ ↦ rfl
      smul_mem' := fun r {v} hv k hk hnot ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, hv k hk hnot] }
  have hrec_eq :
      {v : EuclideanSpace ℝ (Fin n) | ∀ y ∈ R.1, ∀ t : ℝ, 0 ≤ t → y + t • v ∈ R.1} = K := by
    ext v
    simp only [Set.mem_ofPred_eq, K]
    constructor
    · intro hv
      have hmono : ∀ i j : Fin n, i ≤ j → v i ≤ v j := by
        intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · by_contra hgt
          push Not at hgt
          let t : ℝ := (x j - x i) / (v i - v j)
          have hden : 0 < v i - v j := by linarith
          have ht : 0 ≤ t := div_nonneg (by linarith [R.2 x hx i j hlt]) hden.le
          have hmem := hv x hx t ht
          have hlt' := R.2 _ hmem i j hlt
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hlt'
          have hmul : t * (v i - v j) = x j - x i := div_mul_cancel₀ _ hden.ne'
          linarith
      refine ⟨hmono, fun k hk hnot ↦ ?_⟩
      let k' : Fin n := ⟨k.val - 1, by omega⟩
      have hle : v k' ≤ v k := hmono k' k (Fin.mk_le_mk.mpr (by omega))
      have hgap : x k - x k' < (m : ℝ) := (hHx_iff k hk).mp hnot
      by_contra hne
      have hlt : v k' < v k := lt_of_le_of_ne hle hne
      let t : ℝ := ((m : ℝ) - (x k - x k')) / (v k - v k')
      have hden : 0 < v k - v k' := by linarith
      have ht : 0 ≤ t := div_nonneg (by linarith) hden.le
      have hmem := hv x hx t ht
      have hk_ne : k ≠ k' := by
        intro h
        have := congrArg Fin.val h
        dsimp only [k'] at this
        omega
      let rm : Fin m := ⟨m - 1, by omega⟩
      have hm_eq : ((rm.val + 1 : ℕ) : ℝ) = (m : ℝ) := by
        have hN : m - 1 + 1 = m := by omega
        exact_mod_cast hN
      have hH : typeAHyperplane n k k' hk_ne (m : ℝ) ∈ mCatalanArrangement n m :=
        mem_mCatalanArrangement_iff.mpr
          ⟨k, k', hk_ne, (m : ℝ), Or.inr ⟨rm, Or.inl hm_eq.symm⟩, rfl⟩
      have hlt' := sub_lt_of_mem_region_of_mem hk_ne hH hx hmem hgap
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hlt'
      have hmul : t * (v k - v k') = (m : ℝ) - (x k - x k') := div_mul_cancel₀ _ hden.ne'
      linarith
    · rintro ⟨hmono, hflat⟩ y hy t₀ ht₀
      let ray : Set (EuclideanSpace ℝ (Fin n)) := (fun t : ℝ ↦ y + t • v) '' Set.Ici (0 : ℝ)
      have hray_sub : ray ⊆ setAffineComplement (mCatalanArrangement n m) := by
        rintro _ ⟨t, ht, rfl⟩
        rw [Set.mem_Ici] at ht
        rw [mem_setAffineComplement_iff]
        intro H hH
        obtain ⟨i, j, hij, a, ha, rfl⟩ := mem_mCatalanArrangement_iff.mp hH
        have hpair : ∀ (i₀ j₀ : Fin n) (h0 : i₀ < j₀) (a₀ : ℝ),
            (a₀ = 0 ∨ ∃ r : Fin m, a₀ = ((r.val + 1 : ℕ) : ℝ) ∨ a₀ = -((r.val + 1 : ℕ) : ℝ)) →
            y + t • v ∉ typeAHyperplane n i₀ j₀ h0.ne a₀ := by
          intro i₀ j₀ h0 a₀ ha₀
          rw [mem_typeAHyperplane_iff]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hvle : v i₀ ≤ v j₀ := hmono i₀ j₀ h0.le
          have hylt : y i₀ < y j₀ := R.2 y hy i₀ j₀ h0
          rcases ha₀ with rfl | ⟨r, rfl | rfl⟩
          · have : y i₀ + t * v i₀ - (y j₀ + t * v j₀) < 0 := by nlinarith
            exact this.ne
          · have hpos : (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := by positivity
            have : y i₀ + t * v i₀ - (y j₀ + t * v j₀) < ((r.val + 1 : ℕ) : ℝ) := by nlinarith
            exact this.ne
          · by_cases hveq : v i₀ = v j₀
            · have hy_ne := mCatalan_ne_shift (R.1.subset_setAffineComplement hy) h0.ne r
              intro heq
              rw [hveq] at heq
              apply hy_ne
              linarith
            · have hex : ∃ k : Fin n, i₀.val < k.val ∧ k.val ≤ j₀.val ∧ k ∈ Hx := by
                by_contra hnone
                push Not at hnone
                exact hveq (eq_of_step_eq h0.le fun k hk1 hk2 ↦
                  hflat k (by omega) (hnone k hk1 hk2))
              obtain ⟨k, hk1, hk2, hkHx⟩ := hex
              have hk_pos : 0 < k.val := by omega
              let k' : Fin n := ⟨k.val - 1, by omega⟩
              have hxgap : (m : ℝ) < x k - x k' :=
                (pointSubdiagFun_eq_mul_iff hm (R.2 x hx) k).mp
                  (Finset.mem_filter.mp hkHx).2 hk_pos
              have hk_ne : k ≠ k' := by
                intro h
                have := congrArg Fin.val h
                dsimp only [k'] at this
                omega
              let rm : Fin m := ⟨m - 1, by omega⟩
              have hm_eq : ((rm.val + 1 : ℕ) : ℝ) = (m : ℝ) := by
                have hN : m - 1 + 1 = m := by omega
                exact_mod_cast hN
              have hHm : typeAHyperplane n k k' hk_ne (m : ℝ) ∈ mCatalanArrangement n m :=
                mem_mCatalanArrangement_iff.mpr
                  ⟨k, k', hk_ne, (m : ℝ), Or.inr ⟨rm, Or.inl hm_eq.symm⟩, rfl⟩
              have hygap : (m : ℝ) < y k - y k' :=
                lt_sub_of_mem_region_of_mem hk_ne hHm hx hy hxgap
              have hy_i : y i₀ ≤ y k' := by
                rcases eq_or_lt_of_le (show i₀ ≤ k' from Fin.mk_le_mk.mpr (by omega)) with
                  heq | hlt
                · rw [heq]
                · exact (R.2 y hy _ _ hlt).le
              have hy_j : y k ≤ y j₀ := by
                rcases eq_or_lt_of_le (show k ≤ j₀ from Fin.mk_le_mk.mpr hk2) with
                  heq | hlt
                · rw [heq]
                · exact (R.2 y hy _ _ hlt).le
              have hr_le : ((r.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast (r.isLt : r.val + 1 ≤ m)
              have : y i₀ + t * v i₀ - (y j₀ + t * v j₀) < -((r.val + 1 : ℕ) : ℝ) := by nlinarith
              exact this.ne
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hpair i j hlt a ha
        · rw [← typeAHyperplane_swap hij a]
          refine hpair j i hgt (-a) ?_
          rcases ha with rfl | ⟨r, rfl | rfl⟩
          · exact Or.inl neg_zero
          · exact Or.inr ⟨r, Or.inr rfl⟩
          · exact Or.inr ⟨r, Or.inl (neg_neg _)⟩
      have hray_conn : IsPreconnected ray :=
        (isPreconnected_Ici (a := (0 : ℝ))).image _
          (by fun_prop : Continuous fun t : ℝ ↦ y + t • v).continuousOn
      have hy_ray : y ∈ ray := ⟨0, le_rfl, by simp⟩
      have hmem_ray : y + t₀ • v ∈ ray := ⟨t₀, ht₀, rfl⟩
      have hR_eq : (R.1 : Set _) =
          connectedComponentIn (setAffineComplement (mCatalanArrangement n m)) y := by
        rw [eq_regionOfPoint_of_mem hy, coe_regionOfPoint]
      rw [← SetLike.mem_coe, hR_eq]
      exact hray_conn.subset_connectedComponentIn hy_ray hray_sub hmem_ray
  have hspan_eq : Submodule.span ℝ K = W := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ hv.2) ?_
    intro v hv
    have hstep_mem : ∀ j ∈ Hx, stepVec n j ∈ K := by
      intro j hj
      refine ⟨fun i₁ i₂ hi ↦ ?_, fun k hk hnot ↦ ?_⟩
      · simp only [stepVec_apply]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (le_trans h1 hi) h2
        · exact zero_le_one
        · exact le_rfl
      · simp only [stepVec_apply]
        have hjk : j ≠ k := fun h ↦ hnot (h ▸ hj)
        have hiff : j ≤ ⟨k.val - 1, by omega⟩ ↔ j ≤ k := by
          constructor
          · exact fun h ↦ le_trans h (Fin.mk_le_mk.mpr (by omega))
          · intro hle
            have hlt : j.val < k.val := lt_of_le_of_ne hle (fun h ↦ hjk (Fin.ext h))
            exact Fin.mk_le_mk.mpr (by omega)
        simp [hiff]
    let c : Fin n → ℝ := fun j ↦
      if j.val = 0 then v j else v j - v ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hv_eq : v = ∑ j ∈ Hx, c j • stepVec n j := by
      have hfull : v = ∑ j : Fin n, c j • stepVec n j := by
        ext i
        exact (finset_sum_stepVec_eval v i).symm
      rw [hfull]
      symm
      refine Finset.sum_subset (Finset.subset_univ Hx) fun j _ hjNot ↦ ?_
      have hj0 : 0 < j.val := by
        by_contra h0
        have hjeq : j = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
        exact hjNot (hjeq ▸ h0_mem)
      have hcj : c j = 0 := by
        dsimp only [c]
        rw [ite_eq_right hj0.ne', sub_eq_zero, hv j hj0 hjNot]
      rw [hcj, zero_smul]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (hstep_mem j hj))
  have hS_ne : ∀ i : Fin n, (Hx.filter (· ≤ i)).Nonempty := fun i ↦
    ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨h0_mem, Fin.le_def.mpr (Nat.zero_le _)⟩⟩
  let prevHit : Fin n → ↥Hx := fun i ↦
    ⟨(Hx.filter (· ≤ i)).max' (hS_ne i),
      (Finset.mem_filter.mp (Finset.max'_mem (Hx.filter (· ≤ i)) (hS_ne i))).1⟩
  have hprevHit_le : ∀ i : Fin n, (prevHit i).1 ≤ i := fun i ↦
    (Finset.mem_filter.mp (Finset.max'_mem (Hx.filter (· ≤ i)) (hS_ne i))).2
  have hprevHit_self : ∀ j : ↥Hx, prevHit j.1 = j := by
    intro j
    refine Subtype.ext (le_antisymm (hprevHit_le j.1) ?_)
    exact Finset.le_max' (Hx.filter (· ≤ j.1)) j.1 (Finset.mem_filter.mpr ⟨j.2, le_rfl⟩)
  have hprevHit_step : ∀ k : Fin n, ∀ hk : 0 < k.val, k ∉ Hx →
      prevHit ⟨k.val - 1, by omega⟩ = prevHit k := by
    intro k hk hnot
    refine Subtype.ext ?_
    have hset : Hx.filter (· ≤ ⟨k.val - 1, by omega⟩) = Hx.filter (· ≤ k) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · exact fun ⟨hj, hle⟩ ↦ ⟨hj, le_trans hle (Fin.mk_le_mk.mpr (by omega))⟩
      · rintro ⟨hj, hle⟩
        have hjk : j ≠ k := fun h ↦ hnot (h ▸ hj)
        have hlt : j.val < k.val := lt_of_le_of_ne hle (fun h ↦ hjk (Fin.ext h))
        exact ⟨hj, Fin.mk_le_mk.mpr (by omega)⟩
    dsimp only [prevHit]
    have hmax : ∀ {s₁ s₂ : Finset (Fin n)} {h₁ : s₁.Nonempty} {h₂ : s₂.Nonempty},
        s₁ = s₂ → s₁.max' h₁ = s₂.max' h₂ := by
      rintro s _ h₁ h₂ rfl
      rfl
    exact hmax hset
  let eW : W ≃ₗ[ℝ] (↥Hx → ℝ) :=
    { toFun := fun v j ↦ v.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 fun i ↦ f (prevHit i), fun k hk hnot ↦ by
          change f (prevHit ⟨k.val - 1, by omega⟩) = f (prevHit k)
          rw [hprevHit_step k hk hnot]⟩
      left_inv := fun v ↦ by
        refine Subtype.ext (by
          ext i
          change v.1 (prevHit i).1 = v.1 i
          refine eq_of_step_eq (hprevHit_le i) fun k hk1 hk2 ↦ ?_
          have hkNot : k ∉ Hx := by
            intro hkMem
            have hmem : k ∈ Hx.filter (· ≤ i) := Finset.mem_filter.mpr ⟨hkMem, hk2⟩
            have hle : k ≤ (prevHit i).1 := Finset.le_max' (Hx.filter (· ≤ i)) k hmem
            have : k.val ≤ (prevHit i).1.val := hle
            omega
          exact v.2 k (by omega) hkNot)
      right_inv := fun f ↦ by
        funext j
        change f (prevHit j.1) = f j
        rw [hprevHit_self j] }
  rw [regionLevel_eq_finrank_span_recession, hrec_eq, hspan_eq, LinearEquiv.finrank_eq eW,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, subdiagHitCount_def]
  congr 1
  ext j
  simp only [Hx, Finset.mem_filter, Finset.mem_univ, true_and, regionToSubdiagHit_apply R hx j]

end RegionLevel

/-! ### 2. Theorem 3.4 and unconditional $m$-Catalan characteristic polynomial -/

section MainTheorems

/-- Division-free region-level enumeration formula for the `m`-Catalan arrangement
`\mathcal{C}_{n,[m]}`: for `1 ≤ n`, `1 ≤ m`, and `k ≤ n`,
`((m + 1) * n - k) * r_k(\mathcal{C}_{n,[m]}) = n! * m * k * \binom{(m + 1) * n - k}{m * n}`. -/
theorem mul_regionLevelCount_mCatalanArrangement {n m k : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : k ≤ n) :
    ((m + 1) * n - k) * regionLevelCount (mCatalanArrangement n m) k =
      n.factorial * m * k * Nat.choose ((m + 1) * n - k) (m * n) := by
  classical
  rw [regionLevelCount_mCatalanArrangement_eq_factorial_mul]
  let e : {R : ChamberRegion n m // regionLevel R.1 = k} ≃
      {s : SubdiagHitSeq n m // subdiagHitCount s = k} :=
    { toFun := fun R ↦ ⟨chamberRegionEquivSubdiagHit n m R.1, by
        rw [chamberRegionEquivSubdiagHit_apply,
          ← regionLevel_chamberRegion_eq_subdiagHitCount hn hm R.1, R.2]⟩
      invFun := fun s ↦ ⟨(chamberRegionEquivSubdiagHit n m).symm s.1, by
        rw [regionLevel_chamberRegion_eq_subdiagHitCount hn hm,
          ← chamberRegionEquivSubdiagHit_apply, Equiv.apply_symm_apply, s.2]⟩
      left_inv := fun R ↦ Subtype.ext (Equiv.symm_apply_apply _ R.1)
      right_inv := fun s ↦ Subtype.ext (Equiv.apply_symm_apply _ s.1) }
  rw [Fintype.card_congr e]
  calc
    ((m + 1) * n - k) *
        (n.factorial * Fintype.card {s : SubdiagHitSeq n m // subdiagHitCount s = k})
      = n.factorial * (((m + 1) * n - k) *
          Fintype.card {s : SubdiagHitSeq n m // subdiagHitCount s = k}) := by ring
    _ = n.factorial * (m * k * Nat.choose ((m + 1) * n - k) (m * n)) := by
          rw [mul_card_subdiagHitSeq_eq_choose hn hm hk]
    _ = n.factorial * m * k * Nat.choose ((m + 1) * n - k) (m * n) := by ring

/-- Rational region-level enumeration formula for the `m`-Catalan arrangement
`\mathcal{C}_{n,[m]}` for `1 ≤ n`, `1 ≤ m`, and `k ≤ n`. -/
theorem regionLevelCount_mCatalanArrangement {n m k : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : k ≤ n) :
    (regionLevelCount (mCatalanArrangement n m) k : ℚ) =
      ((n.factorial * m * k * Nat.choose ((m + 1) * n - k) (m * n) : ℕ) : ℚ) /
        (((m + 1) * n - k : ℕ) : ℚ) := by
  have hden_pos : 0 < (m + 1) * n - k := by
    have : 2 * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hden_ne : (((m + 1) * n - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  have hcntQ : (((m + 1) * n - k : ℕ) : ℚ) * (regionLevelCount (mCatalanArrangement n m) k : ℚ) =
      ((n.factorial * m * k * Nat.choose ((m + 1) * n - k) (m * n) : ℕ) : ℚ) := by
    exact_mod_cast mul_regionLevelCount_mCatalanArrangement hn hm hk
  rw [eq_div_iff hden_ne, mul_comm]
  exact hcntQ

/-- Unconditional explicit characteristic polynomial of the `m`-Catalan arrangement
`\mathcal{C}_{n,[m]}` for `1 ≤ n` and `1 ≤ m`. -/
theorem charPolyRat_mCatalanArrangement {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    charPolyRat (mCatalanArrangement n m) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n - k) *
          (((n.factorial * m * k * Nat.choose ((m + 1) * n - k) (m * n) : ℕ) : ℚ) /
            (((m + 1) * n - k : ℕ) : ℚ))) • choosePoly k := by
  rw [charPolyRat_eq_of_isNondegTypeADeformation (isNondegTypeADeformation_mCatalanArrangement m)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [regionLevelCount_mCatalanArrangement hn hm hkn]

end MainTheorems

end Papers.arxiv_2411_03756
