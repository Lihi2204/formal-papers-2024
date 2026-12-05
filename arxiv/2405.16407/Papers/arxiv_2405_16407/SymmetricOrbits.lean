module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Liang, Jingyu Lu, Manolis C. Tsakiris,
   Lihong Zhi, "Unlabeled Sensing Using Rank-One Moment Matrix Completion", arXiv:2405.16407,
   https://arxiv.org/abs/2405.16407. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16407.ZariskiGeometry
public import Papers.arxiv_2405_16407.GenericRecovery
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Closed Symmetric Orbit Variety and Birationality of `γ`

This file formalizes the closedness of `β(D_{n+1}(A | y))` (eq. (11), `arxiv.tex:531`) and the
projection morphisms `γ` (`\label{gamma}`) and `δ` (`\label{deta}`) with open-locus birationality
of `γ` (`\label{2.2}`) from Hao Liang, Jingyu Lu, Manolis C. Tsakiris, and Lihong Zhi,
*Unlabeled Sensing Using Rank-One Moment Matrix Completion* (`arXiv:2405.16407v1`), under standard
Lean axioms:

1. **Closedness of `β(D_{n+1}(A | y))` (`arxiv.tex:531`)**:
   `betaMap_detVariety_eq_zariskiClosure` proves
   `β(D_{n+1}(A | y)) = cl(β(D_{n+1}(A | y))) = cl(g(K^{m×n} × K^n))` over any algebraically
   closed characteristic-zero field `K`.
2. **Morphisms `γ` (`\label{gamma}`) and `δ` (`\label{deta}`), and birationality of `γ`
   (`\label{2.2}`)**:
   `gammaMap`, `deltaMap`, `gammaMap_gMap`, `deltaMap_gammaMap_gMap`,
   `fieldKAp_n_succ_eq_fieldKAp_m`, and `gammaMap_open_bijection`.

## Source correspondence

* Section 2 (`\label{gamma}`, `\label{gamma_mapping}`), Section 2.1 (`arxiv.tex:531`), and
  Section 2.2 (`\label{2.2}`, `\label{deta}`, `\label{delta_mapping}`) of
  `arxiv.tex` (`arXiv:2405.16407v1`).
-/

namespace Papers.arxiv_2405_16407

open MvPolynomial
open scoped Matrix

public section SymmetricOrbits

private noncomputable def betaPolySym (m n : ℕ) (K : Type*) [CommRing K] :
    (Fin m × Fin n) ⊕ Fin m → MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K :=
  Sum.elim (fun ij ↦ X (.inl ij)) (fun k ↦ ∑ i : Fin m, X (.inr i) ^ (k.1 + 1))

private lemma aeval_betaPolySym_eq {m n : ℕ} {K : Type*} [CommRing K]
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    (fun s ↦ aeval (prodArrowEquiv m n K p) (betaPolySym m n K s)) =
      prodArrowEquiv m n K (betaMap p) := by
  ext s
  rcases s with ⟨i, j⟩ | k <;> simp [betaPolySym]

private noncomputable def newtonEsymm {K : Type*} [Field K] (zNat : ℕ → K) : ℕ → K
  | 0 => 1
  | k + 1 =>
    ((-1 : K) ^ (k + 2) *
      ∑ a ∈ (Finset.antidiagonal (k + 1)).attach,
        if _ha : a.1.1 < k + 1 then
          (-1 : K) ^ a.1.1 * newtonEsymm zNat a.1.1 * zNat a.1.2
        else 0) / ((k + 1 : ℕ) : K)
termination_by k => k
decreasing_by exact _ha

private lemma exists_vec_powerSums_eq {m : ℕ} {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (z : Fin m → K) :
    ∃ η : Fin m → K, ∀ k : Fin m, ∑ i : Fin m, η i ^ (k.1 + 1) = z k := by
  let zNat : ℕ → K := fun j ↦ if h : 1 ≤ j ∧ j ≤ m then z ⟨j - 1, by omega⟩ else 0
  let e : ℕ → K := newtonEsymm zNat
  have he0 : e 0 = 1 := by simp [e, newtonEsymm]
  have he_succ : ∀ k : ℕ, 1 ≤ k →
      (k : K) * e k = (-1 : K) ^ (k + 1) *
        ∑ a ∈ (Finset.antidiagonal k).filter (·.1 < k), (-1 : K) ^ a.1 * e a.1 * zNat a.2 := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hk0 : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')
    have hdef : e (k' + 1) = ((-1 : K) ^ (k' + 2) *
        ∑ a ∈ (Finset.antidiagonal (k' + 1)).attach,
          if a.1.1 < k' + 1 then (-1 : K) ^ a.1.1 * e a.1.1 * zNat a.1.2 else 0) /
        ((k' + 1 : ℕ) : K) := by
      dsimp only [e]
      rw [newtonEsymm]
      rfl
    rw [hdef, mul_div_cancel₀ _ hk0]
    congr 1
    rw [Finset.sum_attach (Finset.antidiagonal (k' + 1))
      (fun a ↦ if a.1 < k' + 1 then (-1 : K) ^ a.1 * e a.1 * zNat a.2 else 0),
      Finset.sum_filter]
  let P : Polynomial K :=
    ∑ j ∈ Finset.range (m + 1), Polynomial.C ((-1 : K) ^ j * e j) * Polynomial.X ^ (m - j)
  have hP_deg : P.natDegree = m := by
    have hlead : P = Polynomial.X ^ m +
        ∑ j ∈ (Finset.range (m + 1)).erase 0,
          Polynomial.C ((-1 : K) ^ j * e j) * Polynomial.X ^ (m - j) := by
      dsimp only [P]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ m))]
      simp [he0]
    rw [hlead]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · refine (Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_).trans
        (Polynomial.natDegree_X_pow m)
      rw [Polynomial.natDegree_X_pow]
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.pos_of_ne_zero hm0, fun j hj ↦ ?_⟩
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    change Polynomial.lcoeff K m P = 1
    dsimp only [P]
    rw [map_sum, Finset.sum_eq_single 0]
    · simp [he0]
    · intro j hj hj0
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with heq
      · omega
      · ring
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hroots_card : P.roots.card = m :=
    (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm.trans hP_deg
  let L : List K := P.roots.toList
  have hlen : L.length = m := by
    rw [Multiset.length_toList]
    exact hroots_card
  let η : Fin m → K := fun i ↦ L.get (i.cast hlen.symm)
  have hη_map : Finset.univ.val.map η = P.roots := by
    have hlist : List.ofFn η = L := by
      refine List.ext_get (by simp [hlen]) fun i hi1 hi2 ↦ ?_
      simp [η]
    have huniv : (Finset.univ : Finset (Fin m)).val = ↑(List.finRange m) := rfl
    rw [huniv, Multiset.map_coe, ← List.ofFn_eq_map, hlist, Multiset.coe_toList]
  have hP_prod : P = (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    simpa [hP_monic.leadingCoeff] using Polynomial.Splits.eq_prod_roots hsplits
  have hesymm_eq : ∀ j ≤ m, (Finset.univ.val.map η).esymm j = e j := by
    intro j hj
    have hcoeff_prod : P.coeff (m - j) =
        (-1 : K) ^ j * (Finset.univ.val.map η).esymm j := by
      rw [hP_prod, ← hη_map, Multiset.map_map]
      have hcard_η : (Finset.univ.val.map η).card = m := by simp
      have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map η)
        (k := m - j) (by rw [hcard_η]; omega)
      rw [hcard_η, show m - (m - j) = j by omega] at h
      simpa [Function.comp_def] using h
    have hcoeff_P : P.coeff (m - j) = (-1 : K) ^ j * e j := by
      change Polynomial.lcoeff K (m - j) P = (-1 : K) ^ j * e j
      dsimp only [P]
      rw [map_sum, Finset.sum_eq_single j]
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ↓reduceIte, mul_one]
      · intro i hi hij
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with heq
        · omega
        · ring
      · intro hj_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj_not
    have hsign_ne : (-1 : K) ^ j ≠ 0 := pow_ne_zero j (neg_ne_zero.mpr one_ne_zero)
    exact mul_left_cancel₀ hsign_ne (hcoeff_prod.symm.trans hcoeff_P)
  have hnewton_η : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∑ i : Fin m, η i ^ k = zNat k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hkm
      have hmul := congrArg (aeval η) (MvPolynomial.mul_esymm_eq_sum (Fin m) K k)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
        MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, aeval_X] at hmul
      rw [hesymm_eq k hkm, he_succ k hk1] at hmul
      have hsign : (-1 : K) ^ (k + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hsum_eq := mul_left_cancel₀ hsign hmul
      have hmem0 : ((0, k) : ℕ × ℕ) ∈ (Finset.antidiagonal k).filter (·.1 < k) := by
        simp; omega
      rw [← Finset.add_sum_erase _ _ hmem0] at hsum_eq
      conv_rhs at hsum_eq => rw [← Finset.add_sum_erase _ _ hmem0]
      have hrest_eq :
          (∑ a ∈ ((Finset.antidiagonal k).filter (·.1 < k)).erase (0, k),
            (-1 : K) ^ a.1 * (Finset.univ.val.map η).esymm a.1 * ∑ x : Fin m, η x ^ a.2) =
          (∑ a ∈ ((Finset.antidiagonal k).filter (·.1 < k)).erase (0, k),
            (-1 : K) ^ a.1 * e a.1 * zNat a.2) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_ne : a ≠ (0, k) := (Finset.mem_erase.mp ha).1
        have ha_mem := (Finset.mem_erase.mp ha).2
        have ha_sum : a.1 + a.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha_mem).1
        have ha_lt : a.1 < k := (Finset.mem_filter.mp ha_mem).2
        have ha1_pos : 1 ≤ a.1 := by
          rcases Nat.eq_zero_or_pos a.1 with h0 | hp
          · exfalso; apply ha_ne; ext <;> omega
          · exact hp
        rw [hesymm_eq a.1 (by omega), ih a.2 (by omega) (by omega) (by omega)]
      rw [hrest_eq] at hsum_eq
      have hhead := (add_right_cancel hsum_eq).symm
      simpa [he0, Multiset.esymm_zero] using hhead
  refine ⟨η, fun k ↦ ?_⟩
  have hk := hnewton_η (k.1 + 1) (Nat.succ_pos k.1) k.2
  have hz : zNat (k.1 + 1) = z k := by
    simp [zNat, k.2]
  exact hk.trans hz

private lemma symmetric_in_y_mem_range_betaPolySym {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    (F : MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K)
    (hsym : ∀ σ : Equiv.Perm (Fin m),
      MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin m × Fin n)) σ) F = F) :
    ∃ Q : MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K,
      aeval (betaPolySym m n K) Q = F := by
  let sw : ((Fin m × Fin n) ⊕ Fin m) ≃ (Fin m ⊕ (Fin m × Fin n)) := Equiv.sumComm _ _
  let φ_tower : MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K ≃ₐ[K]
      MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) K) :=
    (MvPolynomial.renameEquiv K sw).trans (MvPolynomial.sumAlgEquiv K (Fin m) (Fin m × Fin n))
  let F_A : MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) K) := φ_tower F
  have hcomm_hom : ∀ σ : Equiv.Perm (Fin m),
      φ_tower.symm.toAlgHom.comp
        ((MvPolynomial.rename (R := MvPolynomial (Fin m × Fin n) K) σ).restrictScalars K) =
        (MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) σ)).comp φ_tower.symm.toAlgHom := by
    intro σ
    apply MvPolynomial.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro ij
      change φ_tower.symm (MvPolynomial.rename σ (MvPolynomial.C (X ij))) =
        MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) σ) (φ_tower.symm (MvPolynomial.C (X ij)))
      simp [φ_tower, sw]
    · intro i
      change φ_tower.symm (MvPolynomial.rename σ (X i)) =
        MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) σ) (φ_tower.symm (X i))
      simp [φ_tower, sw]
  have hFA_sym : MvPolynomial.IsSymmetric F_A := by
    intro σ
    apply φ_tower.symm.injective
    have h := AlgHom.congr_fun (hcomm_hom σ) F_A
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.restrictScalars_apply] at h
    rw [h, φ_tower.symm_apply_apply, hsym σ]
  let P_sub : Subalgebra (MvPolynomial (Fin m × Fin n) K)
      (MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) K)) :=
    Algebra.adjoin (MvPolynomial (Fin m × Fin n) K)
      (Set.range fun k : Fin m ↦
        MvPolynomial.psum (Fin m) (MvPolynomial (Fin m × Fin n) K) (k.1 + 1))
  have hesymm_mem : ∀ k : ℕ, k ≤ m →
      MvPolynomial.esymm (Fin m) (MvPolynomial (Fin m × Fin n) K) k ∈ P_sub := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkm
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [MvPolynomial.esymm_zero]; exact P_sub.one_mem
      · have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
        have hnewton := MvPolynomial.mul_esymm_eq_sum (Fin m) (MvPolynomial (Fin m × Fin n) K) k
        have hinv : MvPolynomial.C (MvPolynomial.C ((k : K)⁻¹) : MvPolynomial (Fin m × Fin n) K) *
            ((k : MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) K)) *
              MvPolynomial.esymm (Fin m) (MvPolynomial (Fin m × Fin n) K) k) =
            MvPolynomial.esymm (Fin m) (MvPolynomial (Fin m × Fin n) K) k := by
          rw [← mul_assoc]
          have hc : MvPolynomial.C (MvPolynomial.C ((k : K)⁻¹) : MvPolynomial (Fin m × Fin n) K) *
              (k : MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) K)) = 1 := by
            rw [← MvPolynomial.C_eq_natCast, ← map_mul, ← MvPolynomial.C_eq_natCast,
              ← map_mul, inv_mul_cancel₀ hk0, map_one, map_one]
          rw [hc, one_mul]
        rw [← hinv, hnewton]
        refine P_sub.mul_mem (P_sub.algebraMap_mem _) (P_sub.mul_mem ?_ ?_)
        · exact P_sub.pow_mem (P_sub.neg_mem P_sub.one_mem) _
        · refine P_sub.sum_mem fun a ha ↦ ?_
          have ha_sum : a.1 + a.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
          have ha_lt : a.1 < k := (Finset.mem_filter.mp ha).2
          refine P_sub.mul_mem (P_sub.mul_mem
            (P_sub.pow_mem (P_sub.neg_mem P_sub.one_mem) _) (ih a.1 ha_lt (by omega))) ?_
          refine Algebra.subset_adjoin ⟨⟨a.2 - 1, by omega⟩, ?_⟩
          dsimp only
          rw [show a.2 - 1 + 1 = a.2 by omega]
  obtain ⟨q_e, hq_e⟩ := MvPolynomial.esymmAlgHom_surjective (MvPolynomial (Fin m × Fin n) K)
    (by simp : Fintype.card (Fin m) ≤ m) ⟨F_A, hFA_sym⟩
  have hes_sub : ∀ q : MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) K),
      (MvPolynomial.esymmAlgHom (Fin m) (MvPolynomial (Fin m × Fin n) K) m q).1 ∈ P_sub := by
    intro q
    dsimp only [MvPolynomial.esymmAlgHom]
    induction q using MvPolynomial.induction_on with
    | C a => simpa using P_sub.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact P_sub.add_mem hp hq
    | mul_X p k hp =>
      rw [map_mul, aeval_X]
      exact P_sub.mul_mem hp (hesymm_mem (k.1 + 1) k.2)
  have hFA_mem : F_A ∈ P_sub := by
    have h := hes_sub q_e
    rwa [hq_e] at h
  have hrange : (MvPolynomial.aeval (fun k : Fin m ↦
      MvPolynomial.psum (Fin m) (MvPolynomial (Fin m × Fin n) K) (k.1 + 1))).range = P_sub :=
    (Algebra.adjoin_range_eq_range_aeval (MvPolynomial (Fin m × Fin n) K) _).symm
  rw [← hrange] at hFA_mem
  obtain ⟨Q_A, hQ_A⟩ := hFA_mem
  have hbeta_hom : (aeval (betaPolySym m n K)).comp φ_tower.symm.toAlgHom =
      φ_tower.symm.toAlgHom.comp
        ((MvPolynomial.aeval (fun k : Fin m ↦
          MvPolynomial.psum (Fin m) (MvPolynomial (Fin m × Fin n) K) (k.1 + 1))).restrictScalars
          K) := by
    apply MvPolynomial.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro ij
      change aeval (betaPolySym m n K) (φ_tower.symm (MvPolynomial.C (X ij))) =
        φ_tower.symm ((MvPolynomial.aeval (fun k : Fin m ↦
          MvPolynomial.psum (Fin m) (MvPolynomial (Fin m × Fin n) K) (k.1 + 1)))
          (MvPolynomial.C (X ij)))
      simp [φ_tower, sw, betaPolySym]
    · intro k
      change aeval (betaPolySym m n K) (φ_tower.symm (X k)) =
        φ_tower.symm ((MvPolynomial.aeval (fun k : Fin m ↦
          MvPolynomial.psum (Fin m) (MvPolynomial (Fin m × Fin n) K) (k.1 + 1))) (X k))
      simp [φ_tower, sw, betaPolySym, MvPolynomial.psum]
  refine ⟨φ_tower.symm Q_A, ?_⟩
  have happ := AlgHom.congr_fun hbeta_hom Q_A
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.restrictScalars_apply] at happ
  change aeval (fun k : Fin m ↦
    MvPolynomial.psum (Fin m) (MvPolynomial (Fin m × Fin n) K) (k.1 + 1)) Q_A = F_A at hQ_A
  rw [happ, hQ_A, φ_tower.symm_apply_apply]

/-- Over any algebraically closed characteristic-zero field `K` (such as `ℂ`), `β(D_{n+1}(A | y))`
is Zariski-closed and equals `cl(β(D_{n+1}(A | y))) = cl(g(K^{m×n} × K^n))` (`arxiv.tex:531`). -/
theorem betaMap_detVariety_eq_zariskiClosure {m n : ℕ} (K : Type*)
    [Field K] [CharZero K] [IsAlgClosed K] :
    prodArrowEquiv m n K '' (betaMap '' detVariety m n K) =
      zariskiClosure K (prodArrowEquiv m n K '' Set.range gMap) := by
  classical
  have _ : Infinite K := CharZero.infinite K
  rw [← zariskiClosure_betaMap_detVariety_eq_range_gMap K]
  apply le_antisymm ((zariskiClosure K).le_closure _)
  intro w hw
  let q := (prodArrowEquiv m n K).symm w
  have hw_eq : prodArrowEquiv m n K q = w := (prodArrowEquiv m n K).apply_symm_apply w
  rcases q with ⟨A₀, z₀⟩
  obtain ⟨η₀, hη₀⟩ := exists_vec_powerSums_eq z₀
  have hbeta_η₀ : betaMap (A₀, η₀) = (A₀, z₀) := Prod.ext rfl (funext hη₀)
  by_contra hnot_mem
  have hnot_union : (A₀, η₀) ∉ unionDetVariety m n K := by
    intro hunion
    rcases mem_unionDetVariety_iff.mp hunion with ⟨σ, hσ⟩
    rw [mem_permDetVariety_iff] at hσ
    apply hnot_mem
    rw [← hw_eq, ← hbeta_η₀]
    refine ⟨betaMap (A₀, permuteVec σ⁻¹ η₀), ⟨(A₀, permuteVec σ⁻¹ η₀), hσ, rfl⟩, ?_⟩
    congr 1
    exact (betaMap_eq_iff_exists_permFiber.mpr ⟨σ, by simp [← permuteVec_mul]⟩).symm
  have hnot_cl : prodArrowEquiv m n K (A₀, η₀) ∉
      zariskiClosure K (prodArrowEquiv m n K '' unionDetVariety m n K) := by
    rw [(zariskiClosure_isClosed_unionDetVariety K).closure_eq]
    rintro ⟨p, hp, heq⟩
    exact hnot_union ((prodArrowEquiv m n K).injective heq ▸ hp)
  rw [mem_zariskiClosure_iff] at hnot_cl
  push Not at hnot_cl
  obtain ⟨G, hG_zero, hG_ne⟩ := hnot_cl
  let actPoly : Equiv.Perm (Fin m) →
      MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K →ₐ[K]
      MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K :=
    fun σ ↦ MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin m × Fin n)) σ)
  let N := Fintype.card (Equiv.Perm (Fin m))
  let H_poly : Polynomial (MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K) :=
    ∏ σ : Equiv.Perm (Fin m), (Polynomial.X - Polynomial.C (actPoly σ G))
  have hcoeff_sym : ∀ d : ℕ, ∀ τ : Equiv.Perm (Fin m),
      actPoly τ (H_poly.coeff d) = H_poly.coeff d := by
    intro d τ
    have hmap : Polynomial.map (actPoly τ).toRingHom H_poly = H_poly := by
      dsimp only [H_poly]
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hcomp : ∀ σ : Equiv.Perm (Fin m), actPoly τ (actPoly σ G) = actPoly (τ * σ) G := by
        intro σ
        dsimp only [actPoly]
        rw [MvPolynomial.rename_rename]
        have hfun : ⇑((Equiv.refl (Fin m × Fin n)).sumCongr τ) ∘
              ⇑((Equiv.refl (Fin m × Fin n)).sumCongr σ) =
            ⇑((Equiv.refl (Fin m × Fin n)).sumCongr (τ * σ)) := by
          ext s; rcases s with _ | _ <;> rfl
        rw [hfun]
      simp_rw [hcomp]
      exact Equiv.prod_comp (Equiv.mulLeft τ)
        (fun σ ↦ Polynomial.X - Polynomial.C (actPoly σ G))
    simpa using congrArg (fun P ↦ P.coeff d) hmap
  have hcoeff_vanish_det : ∀ d < N, ∀ p ∈ detVariety m n K,
      aeval (prodArrowEquiv m n K p) (H_poly.coeff d) = 0 := by
    intro d hd ⟨A, y⟩ hdet
    have heval_G : ∀ σ : Equiv.Perm (Fin m),
        eval (prodArrowEquiv m n K (A, y)) (actPoly σ G) = 0 := by
      intro σ
      rw [← aeval_eq_eval]
      dsimp only [actPoly]
      rw [aeval_rename]
      have hperm : prodArrowEquiv m n K (A, y) ∘ Equiv.sumCongr (Equiv.refl _) σ =
          prodArrowEquiv m n K (permFiber σ⁻¹ (A, y)) := by
        ext s; rcases s with ⟨i, j⟩ | i <;> simp [permuteVec_apply]
      rw [hperm]
      refine hG_zero _ ⟨permFiber σ⁻¹ (A, y), ?_, rfl⟩
      exact mem_unionDetVariety_iff.mpr ⟨σ⁻¹, ⟨(A, y), hdet, rfl⟩⟩
    have hmap_eval : Polynomial.map (aeval (prodArrowEquiv m n K (A, y))).toRingHom H_poly =
        (Polynomial.X : Polynomial K) ^ N := by
      dsimp only [H_poly, N]
      rw [Polynomial.map_prod]
      simp [heval_G]
    have hc := congrArg (fun P ↦ P.coeff d) hmap_eval
    simpa [Polynomial.coeff_X_pow, hd.ne] using hc
  have hcoeff_eta_zero : ∀ d < N,
      eval (prodArrowEquiv m n K (A₀, η₀)) (H_poly.coeff d) = 0 := by
    intro d hd
    obtain ⟨Q_d, hQ_d⟩ := symmetric_in_y_mem_range_betaPolySym (H_poly.coeff d) (hcoeff_sym d)
    have hQ_vanish : ∀ v ∈ prodArrowEquiv m n K '' (betaMap '' detVariety m n K),
        aeval v Q_d = 0 := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [← aeval_betaPolySym_eq p]
      have hbind := (aeval_bind₁ (prodArrowEquiv m n K p) (betaPolySym m n K) Q_d).symm
      change aeval (fun s ↦ aeval (prodArrowEquiv m n K p) (betaPolySym m n K s)) Q_d =
        aeval (prodArrowEquiv m n K p) (aeval (betaPolySym m n K) Q_d) at hbind
      rw [hbind, hQ_d]
      exact hcoeff_vanish_det d hd p hp
    have hw_zero : aeval w Q_d = 0 := mem_zariskiClosure_iff.mp hw Q_d hQ_vanish
    rw [← hw_eq, ← hbeta_η₀, ← aeval_betaPolySym_eq (A₀, η₀)] at hw_zero
    have hbind := (aeval_bind₁ (prodArrowEquiv m n K (A₀, η₀)) (betaPolySym m n K) Q_d).symm
    change aeval (fun s ↦ aeval (prodArrowEquiv m n K (A₀, η₀)) (betaPolySym m n K s)) Q_d =
      aeval (prodArrowEquiv m n K (A₀, η₀)) (aeval (betaPolySym m n K) Q_d) at hbind
    rw [hbind, hQ_d, aeval_eq_eval] at hw_zero
    exact hw_zero
  let P_eta : Polynomial K :=
    Polynomial.map (aeval (prodArrowEquiv m n K (A₀, η₀))).toRingHom H_poly
  have hP_eta_eq : P_eta = Polynomial.X ^ N := by
    have hmonic : H_poly.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦
      Polynomial.monic_X_sub_C _
    have hdeg : H_poly.natDegree = N := by
      dsimp only [H_poly, N]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp
    ext d
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    rcases lt_trichotomy d N with hd | rfl | hd
    · simp [hd.ne, hcoeff_eta_zero d hd]
    · simp only [↓reduceIte]
      have hlead : H_poly.coeff N = 1 := by rw [← hdeg]; exact hmonic.leadingCoeff
      simp [hlead]
    · simp only [hd.ne', ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hd), map_zero]
  let valG : K := aeval (prodArrowEquiv m n K (A₀, η₀)) G
  have hroot : P_eta.eval valG = 0 := by
    dsimp only [P_eta, H_poly]
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : Equiv.Perm (Fin m))) ?_
    have h1 : actPoly 1 G = G := by
      dsimp only [actPoly]
      have hid : Equiv.sumCongr (Equiv.refl (Fin m × Fin n)) (1 : Equiv.Perm (Fin m)) =
          Equiv.refl _ := by ext x; rcases x with _ | _ <;> rfl
      rw [hid]
      exact MvPolynomial.rename_id_apply G
    simp [h1, valG]
  rw [hP_eta_eq, Polynomial.eval_X_pow] at hroot
  exact hG_ne (eq_zero_of_pow_eq_zero hroot)

/-- The projection morphism `γ : K^{m×n} × K^m → K^{m×n} × K^{n+1}` truncating `(p₁, ..., pₘ)`
to `(p₁, ..., p_{n+1})` for `n + 1 ≤ m` (`\label{gamma}`). -/
def gammaMap {m n : ℕ} (hmn : n + 1 ≤ m) {K : Type*}
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) :=
  (p.1, fun k ↦ p.2 (Fin.castLE hmn k))

@[simp] lemma gammaMap_apply {m n : ℕ} (hmn : n + 1 ≤ m) {K : Type*}
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    gammaMap hmn p = (p.1, fun k ↦ p.2 (Fin.castLE hmn k)) := by
  rfl

/-- Factorization `f = γ ∘ g`: `gammaMap hmn (gMap (A, ξ)) = fMap A ξ` (`arxiv.tex:304-309`). -/
theorem gammaMap_gMap {m n : ℕ} (hmn : n + 1 ≤ m) {K : Type*} [CommRing K]
    (A : Matrix (Fin m) (Fin n) K) (ξ : Fin n → K) :
    gammaMap hmn (gMap (A, ξ)) = fMap A ξ := by
  ext1
  · simp
  · ext k
    simp

/-- The projection morphism `δ : K^{m×n} × K^{n+1} → K^{m×n} × K^n` truncating
`(p₁, ..., p_{n+1})` to `(p₁, ..., pₙ)` (`\label{deta}`). -/
def deltaMap {m n : ℕ} {K : Type*}
    (q : Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K)) :
    Matrix (Fin m) (Fin n) K × (Fin n → K) :=
  (q.1, fun k ↦ q.2 (Fin.castSucc k))

@[simp] lemma deltaMap_apply {m n : ℕ} {K : Type*}
    (q : Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K)) :
    deltaMap q = (q.1, fun k ↦ q.2 (Fin.castSucc k)) := by
  rfl

/-- Pointwise evaluation `(δ ∘ γ ∘ g)(A, ξ) = (A, p₁(Aξ), ..., pₙ(Aξ))`. -/
theorem deltaMap_gammaMap_gMap {m n : ℕ} (hmn : n + 1 ≤ m) {K : Type*} [CommRing K]
    (A : Matrix (Fin m) (Fin n) K) (ξ : Fin n → K) :
    deltaMap (gammaMap hmn (gMap (A, ξ))) =
      (A, fun k : Fin n ↦ ∑ i : Fin m, (A *ᵥ ξ) i ^ (k.1 + 1)) := by
  ext1
  · simp
  · ext k
    simp

/-- Function-field birationality of `γ`:
`K(A, p₁(Ax), ..., p_{n+1}(Ax)) = K(A, p₁(Ax), ..., pₘ(Ax))` for `0 < n` and `n + 1 ≤ m` over a
characteristic-zero field `K` (`\label{2.2}`). -/
theorem fieldKAp_n_succ_eq_fieldKAp_m {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m) (K : Type*)
    [Field K] [CharZero K] :
    fieldKAp m n K (n + 1) = fieldKAp m n K m := by
  rw [fieldKAp_n_succ_eq_top hn hmn K, fieldKAp_m_eq_top hn hmn K]

/-- Open-locus birationality of `γ` (`\label{gamma}`, `\label{2.2}`): for `0 < n` and `n + 1 ≤ m`
over a characteristic-zero field `K`, there exist explicit rational-inverse polynomials `H` and
`num` such that `γ` restricts to a bijection between Zariski-dense open subsets `Vg ⊆ range gMap`
and `Vf ⊆ range fMap` with explicit two-sided rational inverse `gammaInv = gMap ∘ gInv`. -/
theorem gammaMap_open_bijection {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    ∃ (H : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
      (num : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K),
      let fU : Matrix (Fin m) (Fin n) K × (Fin n → K) →
          Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) := fun p ↦ fMap p.1 p.2
      let Vf : Set (Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K)) :=
        {q ∈ Set.range fU | eval (succArrowEquiv m n K q) H ≠ 0}
      let Vg : Set (Matrix (Fin m) (Fin n) K × (Fin m → K)) :=
        {r ∈ Set.range gMap | gammaMap hmn r ∈ Vf}
      let gammaInv : Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) →
          Matrix (Fin m) (Fin n) K × (Fin m → K) := fun q ↦
        gMap (q.1, fun j ↦ eval (succArrowEquiv m n K q) (num j) /
          eval (succArrowEquiv m n K q) H)
      Vg.Nonempty ∧ Vf.Nonempty ∧
        zariskiClosure K (prodArrowEquiv m n K '' Vg) =
          zariskiClosure K (prodArrowEquiv m n K '' Set.range gMap) ∧
        zariskiClosure K (succArrowEquiv m n K '' Vf) =
          zariskiClosure K (succArrowEquiv m n K '' Set.range fU) ∧
        Set.BijOn (gammaMap hmn) Vg Vf ∧
        (∀ r ∈ Vg, gammaInv (gammaMap hmn r) = r) ∧
        (∀ q ∈ Vf, gammaMap hmn (gammaInv q) = q) := by
  obtain ⟨H, num, hspec⟩ := fMap_open_bijection_and_remark hn hmn K
  refine ⟨H, num, ?_⟩
  intro fU Vf Vg gammaInv
  have hflat1 : (fun p : Matrix (Fin m) (Fin n) K × (Fin n → K) ↦
      Sum.elim (fun ij : Fin m × Fin n ↦ p.1 ij.1 ij.2) p.2) = ⇑(varArrowEquiv m n K) := by
    ext _ s; rcases s with _ | _ <;> simp
  have hflat2 : (fun q : Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) ↦
      Sum.elim (fun ij : Fin m × Fin n ↦ q.1 ij.1 ij.2) q.2) = ⇑(succArrowEquiv m n K) := by
    ext _ s; rcases s with _ | _ <;> simp
  dsimp only at hspec
  simp_rw [hflat1, hflat2, congrFun hflat2] at hspec
  rcases hspec with ⟨_, hVf_ne, hdense_U1, hdense_Vf, _, hleft, hright, _⟩
  let gInv : Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) →
      Matrix (Fin m) (Fin n) K × (Fin n → K) := fun q ↦
    (q.1, fun j ↦ eval (succArrowEquiv m n K q) (num j) / eval (succArrowEquiv m n K q) H)
  let U1 : Set (Matrix (Fin m) (Fin n) K × (Fin n → K)) := fU ⁻¹' Vf
  have hleft_γ : ∀ r ∈ Vg, gammaInv (gammaMap hmn r) = r := by
    rintro _ ⟨⟨⟨A, ξ⟩, rfl⟩, hrVf⟩
    have hpU1 : (A, ξ) ∈ U1 := by
      dsimp only [U1, Set.mem_preimage, fU]
      rwa [gammaMap_gMap] at hrVf
    dsimp only [gammaInv]
    rw [gammaMap_gMap]
    exact congrArg gMap (hleft (A, ξ) hpU1)
  have hright_γ : ∀ q ∈ Vf, gammaMap hmn (gammaInv q) = q := by
    intro q hq
    dsimp only [gammaInv]
    rw [gammaMap_gMap]
    exact hright q hq
  have hmaps_inv : ∀ q ∈ Vf, gammaInv q ∈ Vg := by
    intro q hq
    exact ⟨⟨gInv q, rfl⟩, by rw [hright_γ q hq]; exact hq⟩
  obtain ⟨q₀, hq₀⟩ := hVf_ne
  have hVg_ne : Vg.Nonempty := ⟨gammaInv q₀, hmaps_inv q₀ hq₀⟩
  have hbij : Set.BijOn (gammaMap hmn) Vg Vf := by
    refine ⟨fun _ hr ↦ hr.2, ?_, fun q hq ↦ ⟨gammaInv q, hmaps_inv q hq, hright_γ q hq⟩⟩
    intro r₁ hr₁ r₂ hr₂ heq
    rw [← hleft_γ r₁ hr₁, heq, hleft_γ r₂ hr₂]
  have hdense_Vg : zariskiClosure K (prodArrowEquiv m n K '' Vg) =
      zariskiClosure K (prodArrowEquiv m n K '' Set.range gMap) := by
    apply le_antisymm
    · exact (zariskiClosure K).monotone (Set.image_mono fun _ hr ↦ hr.1)
    · have hcl_closed : (zariskiClosure K).IsClosed
          (zariskiClosure K (prodArrowEquiv m n K '' Vg)) := by
        rw [zariskiClosure_apply]
        exact zariskiClosure_isClosed_zeroLocus _
      rw [hcl_closed.closure_le_iff]
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      let gPoly : (Fin m × Fin n) ⊕ Fin m → PolyRing m n K :=
        Sum.elim (fun ij ↦ X (.inl ij)) (fun k ↦ axPowerSum m n K (k.1 + 1))
      have hgPoly_eq : ∀ u : Matrix (Fin m) (Fin n) K × (Fin n → K),
          (fun s ↦ aeval (varArrowEquiv m n K u) (gPoly s)) = prodArrowEquiv m n K (gMap u) := by
        intro ⟨A, ξ⟩
        ext s
        rcases s with ⟨i, j⟩ | k
        · simp [gPoly]
        · simp [gPoly, axPowerSum_def, axEntry_def, Matrix.mulVec, dotProduct]
      have hp_univ : varArrowEquiv m n K p ∈ zariskiClosure K (varArrowEquiv m n K '' U1) := by
        rw [hdense_U1]; trivial
      have himg := image_zariskiClosure_subset_zariskiClosure_image gPoly
        (varArrowEquiv m n K '' U1) ⟨varArrowEquiv m n K p, hp_univ, rfl⟩
      change (fun s ↦ aeval (varArrowEquiv m n K p) (gPoly s)) ∈ _ at himg
      rw [hgPoly_eq p] at himg
      refine (zariskiClosure K).monotone ?_ himg
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      change (fun s ↦ aeval (varArrowEquiv m n K u) (gPoly s)) ∈ _
      rw [hgPoly_eq u]
      refine ⟨gMap u, ⟨⟨u, rfl⟩, ?_⟩, rfl⟩
      rcases u with ⟨A, ξ⟩
      rw [gammaMap_gMap]
      exact hu
  exact ⟨hVg_ne, ⟨q₀, hq₀⟩, hdense_Vg, hdense_Vf, hbij, hleft_γ, hright_γ⟩

end SymmetricOrbits

end Papers.arxiv_2405_16407
