module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_13053.PowerCone

/-!
# Semialgebraic Separating Invariants via Power-Law Cones

This module completes the unconditional semialgebraic separating-invariant sufficiency theorem
`exists_semialgebraic_separating_invariant` used in **Proposition 14(3)**
(`thm:last-sec-invariants`) and **Proposition 15** (`thm:rsp-inv`) of Karimov
(`arXiv:2410.13053`), working purely under standard Lean axioms.

Given a commuting decomposition `(C, D)` of `M` over `(ℝ ∩ ℚ̄)^{d × d}` and semialgebraic sets
`S, T ⊆ ℝ^d` satisfying trajectory safety (`∀ n, Disjoint (M^n · S) T`) and eventual disjointness
of `𝒟 · S` from `C^{-n} · T`, we encode `Q(y, s)` and the bad set in `langOR`, eliminate
quantifiers via `elimQuantifiers`, apply `exists_forward_invariant_cone_avoiding` to obtain a
forward-invariant cone `W`, and form the semialgebraic separating invariant
`ℐ = (⋃ k < N*, M^k · S) ∪ { Q(y, s) A x | (y, s) ∈ W, A ∈ 𝒟, x ∈ S }`.

## Main results

* `Papers.arxiv_2410_13053.exists_semialgebraic_separating_invariant`: unconditional existence of
  a semialgebraic separating invariant under trajectory safety and eventual disjointness of
  `𝒟 · S` from `C^{-n} · T`.
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language
open scoped Matrix

public section

/-! ### `langOR` encoding of `Q(y, s)`, `Bad`, and the separating invariant `ℐ` -/

/-- `langOR` formula on `Fin (m + 1 + d * d)` asserting that the last `d * d` coordinates form
`scalingParamMat C ρ E y s` for the unique primary decomposition `(ρ, E)` of `C` represented by
`φC` (with `m` distinct positive eigenvalues). -/
private def scalingParamMatFormula {d : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1)) (m : ℕ) :
    langOR.Formula (Fin (m + 1 + d * d)) :=
  -- Existentials (total `K`):
  --   [0, d*d)                   : C
  --   [offR, offR + m)           : r_0..r_{m-1}
  --   [offW, offW + m)           : w_j = r_j⁻¹
  --   [offF, offF + 1)           : cInv = (d!)⁻¹
  --   [offE, offE + (m+1)*d*d)   : E_0..E_m
  let offR := d * d
  let offW := offR + m
  let offF := offW + m
  let offE := offF + 1
  let K := offE + (m + 1) * (d * d)
  let N := K + (m + 1 + d * d)
  let Cmat := orMatVar (n := N) d 0 (by omega)
  let rs : Fin m → langOR.Term (Fin N ⊕ Fin 0) := fun j ↦ orFreeVar ⟨offR + j.val, by omega⟩
  let ws : Fin m → langOR.Term (Fin N ⊕ Fin 0) := fun j ↦ orFreeVar ⟨offW + j.val, by omega⟩
  let cInv : langOR.Term (Fin N ⊕ Fin 0) := orFreeVar ⟨offF, by omega⟩
  let Es : Fin (m + 1) → Matrix (Fin d) (Fin d) (langOR.Term (Fin N ⊕ Fin 0)) := fun i ↦
    orMatVar (n := N) d (offE + i.val * (d * d)) (by
      have h1 : (i.val + 1) * (d * d) ≤ (m + 1) * (d * d) := Nat.mul_le_mul_right _ i.isLt
      have h2 : i.val * (d * d) + d * d = (i.val + 1) * (d * d) := by ring
      omega)
  let ys : Fin m → langOR.Term (Fin N ⊕ Fin 0) := fun j ↦ orFreeVar ⟨K + j.val, by omega⟩
  let sVar : langOR.Term (Fin N ⊕ Fin 0) := orFreeVar ⟨K + m, by omega⟩
  let Qmat := orMatVar (n := N) d (K + m + 1) (by omega)
  let embC : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  let hW := orAndList ((List.finRange m).map fun j ↦ orEq (orMul (ws j) (rs j)) orOne)
  let hF := orEq (orMul cInv (orNatCast (Nat.factorial d))) orOne
  let hE_sum := orMatEq (orMatFinSum d (m + 1) Es) (orMatOne d)
  let hE_idem := orAndList ((List.finRange (m + 1)).map fun i ↦
    orMatEq (orMatMul (Es i) (Es i)) (Es i))
  let hE_comm := orAndList ((List.finRange (m + 1)).map fun i ↦
    orMatEq (orMatMul Cmat (Es i)) (orMatMul (Es i) Cmat))
  let hE_nilp0 := orMatEq (orMatPow (orMatMul Cmat (Es 0)) d) (orMatZero d)
  let hE_nilp := orAndList ((List.finRange m).map fun j ↦
    orMatEq (orMatPow (orMatMul (orMatSub Cmat (orMatSmul (rs j) (orMatOne d))) (Es j.succ)) d)
      (orMatZero d))
  let Qterm : Matrix (Fin d) (Fin d) (langOR.Term (Fin N ⊕ Fin 0)) :=
    orMatFinSum d m fun j ↦
      orMatSmul (ys j) (orMatFinSum d d fun r ↦
        let mult := orMul (orMul cInv (orNatCast (Nat.factorial d / Nat.factorial r.val)))
          (orMul (orFallFactR sVar r.val) (orPow (ws j) r.val))
        orMatSmul mult (orMatMul (orMatPow (orMatSub Cmat (orMatSmul (rs j) (orMatOne d))) r.val)
          (Es j.succ)))
  orExistsMany K
    (orAnd
      (orAnd (orRelabel embC (bundleMatrixFormula φC)) (isAllPosRootsFormula Cmat m rs))
      (orAnd (orAnd hW (orAnd hF (orAnd hE_sum (orAnd hE_idem hE_comm))))
        (orAnd (orAnd hE_nilp0 hE_nilp) (orMatEq Qmat Qterm))))

private theorem realizeOR_scalingParamMatFormula {d m : ℕ}
    {φC : Fin d → Fin d → langOR.Formula (Fin 1)} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : RepresentsMatrix φC C) {ρ : Fin m → ℝ} {E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_st : StrictMono ρ) (hρ_pos : ∀ j, 0 < ρ j)
    (hρ_all : ∀ r : ℝ, (0 < r ∧ C.charpoly.IsRoot r) ↔ r ∈ Set.range ρ)
    (hE_sum : (∑ i : Fin (m + 1), E i) = 1) (hE_idem : ∀ i, E i * E i = E i)
    (hE_comm : ∀ i, C * E i = E i * C) (hE_nilp0 : (C * E 0) ^ d = 0)
    (hE_nilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    (y : Fin m → ℝ) (s : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    RealizeOR (scalingParamMatFormula φC m) (Fin.addCases (Fin.snoc y s) (flattenMatrix Q)) ↔
      Q = scalingParamMat C ρ E y s := by
  let offR := d * d
  let offW := offR + m
  let offF := offW + m
  let offE := offF + 1
  let K := offE + (m + 1) * (d * d)
  let N := K + (m + 1 + d * d)
  let tail : Fin (m + 1 + d * d) → ℝ := Fin.addCases (Fin.snoc y s) (flattenMatrix Q)
  simp only [scalingParamMatFormula, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orRelabel,
    realizeOR_bundleMatrixFormula hC, realizeOR_isAllPosRootsFormula, realizeOR_orAndList,
    List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    realizeOR_orEq, realizeTermOR_orMul, realizeTermOR_orOne, realizeTermOR_orNatCast,
    realizeTermOR_orFreeVar, realizeTermOR_orPow, realizeOR_orMatEq, realizeMatTerm_orMatFinSum,
    realizeMatTerm_orMatOne, realizeMatTerm_orMatMul, realizeMatTerm_orMatPow,
    realizeMatTerm_orMatSub, realizeMatTerm_orMatSmul, realizeMatTerm_orMatZero]
  have hy_val : ∀ (w : Fin K → ℝ) (j : Fin m),
      Fin.addCases w tail ⟨K + j.val, by omega⟩ = y j := fun w j ↦ by
    have hidx : (⟨K + j.val, by omega⟩ : Fin N) =
        Fin.natAdd K (Fin.castAdd (d * d) ⟨j.val, by omega⟩) := rfl
    rw [hidx, Fin.addCases_right]
    simp only [tail, Fin.addCases_left]
    rw [Fin.snoc]; simp [j.isLt]
  have hs_val : ∀ w : Fin K → ℝ,
      RealizeTermOR (orFreeVar (n := N) ⟨K + m, by omega⟩)
        (Sum.elim (Fin.addCases w tail) default) =
        s := fun w ↦ by
    rw [realizeTermOR_orFreeVar]
    have hidx : (⟨K + m, by omega⟩ : Fin N) =
        Fin.natAdd K (Fin.castAdd (d * d) (Fin.last m)) := rfl
    rw [hidx, Fin.addCases_right]
    simp only [tail, Fin.addCases_left, Fin.snoc_last]
  have hQ_val : ∀ w : Fin K → ℝ,
      realizeMatTerm (orMatVar (n := N) d (K + m + 1) (by omega)) (Fin.addCases w tail) = Q :=
    fun w ↦ by
      ext a b
      rw [realizeMatTerm_orMatVar]
      have hidx : (⟨K + m + 1 + (finProdFinEquiv (a, b)).val, by
          have := (finProdFinEquiv (a, b)).isLt; omega⟩ : Fin N) =
          Fin.natAdd K (Fin.natAdd (m + 1) (finProdFinEquiv (a, b))) := by
        apply Fin.ext; dsimp; omega
      rw [hidx, Fin.addCases_right]
      simp only [tail, Fin.addCases_right, flattenMatrix_finProdFinEquiv]
  have hstrict_uniq : ∀ ρ₁ : Fin m → ℝ, StrictMono ρ₁ →
      (∀ r : ℝ, (0 < r ∧ C.charpoly.IsRoot r) ↔ r ∈ Set.range ρ₁) → ρ₁ = ρ := by
    intro ρ₁ hst₁ hall₁
    have hrange : Set.range ρ₁ = Set.range ρ := by ext r; rw [← hall₁ r, ← hρ_all r]
    have hfin : Finset.univ.image ρ₁ = Finset.univ.image ρ := by
      apply Finset.coe_injective
      simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hrange
    have hperm : (List.ofFn ρ₁).Perm (List.ofFn ρ) := by
      rw [← Multiset.coe_eq_coe]
      have hnd : ∀ f : Fin m → ℝ, StrictMono f →
          (↑(List.ofFn f) : Multiset ℝ) = (Finset.univ.image f).val := fun f hf ↦
        (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hf.injective))
          (Finset.univ.image f).nodup).mpr fun x ↦ by simp [List.mem_ofFn]
      rw [hnd ρ₁ hst₁, hnd ρ hρ_st, hfin]
    have hp : ∀ f : Fin m → ℝ, StrictMono f → (List.ofFn f).Pairwise (· ≤ ·) := fun f hf ↦
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        simp only [List.length_ofFn] at hi hj; simp only [List.getElem_ofFn]
        exact (hf (Fin.mk_lt_mk.mpr hij)).le
    have hlist := hperm.eq_of_pairwise (fun _ _ _ _ a b ↦ le_antisymm a b)
      (hp ρ₁ hst₁) (hp ρ hρ_st)
    funext i
    simpa [List.getElem?_ofFn] using congrArg (fun L ↦ L[i.val]?) hlist
  have hfact_coeff : ∀ (r : Fin d) (j : Fin m),
      (Nat.factorial d : ℝ)⁻¹ * ((Nat.factorial d / Nat.factorial r.val : ℕ) : ℝ) *
        (fallFactR s r.val * (ρ j)⁻¹ ^ r.val) =
      binomR s r.val * (ρ j)⁻¹ ^ r.val := fun r j ↦ by
    have hdvd : Nat.factorial r.val ∣ Nat.factorial d := Nat.factorial_dvd_factorial r.isLt.le
    have hfr : (Nat.factorial r.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdiv : ((Nat.factorial d / Nat.factorial r.val : ℕ) : ℝ) =
        (Nat.factorial d : ℝ) / (Nat.factorial r.val : ℝ) :=
      Nat.cast_div hdvd hfr
    have hfd : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hbm := binomR_mul_factorial s r.val
    rw [hdiv, ← hbm]
    field_simp [hfd, hfr]
  constructor
  · rintro ⟨w, ⟨hCw_flat, _, hst_w, hall_w⟩, ⟨hW, hF, hEsum_w, hEidem_w, hEcomm_w⟩,
      ⟨hEnilp0_w, hEnilp_w⟩, hQ_eq⟩
    let v : Fin N → ℝ := Fin.addCases w tail
    have hCw : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v = C := by
      ext a b
      rw [realizeMatTerm_orMatVar]
      have := congrFun hCw_flat (finProdFinEquiv (a, b))
      rw [Function.comp_apply, flattenMatrix_finProdFinEquiv] at this
      simpa [v] using this
    rw [hCw] at hall_w hEcomm_w hEnilp0_w hEnilp_w hQ_eq
    have hr_eq : (fun j : Fin m ↦ v ⟨offR + j.val, by omega⟩) = ρ :=
      hstrict_uniq _ hst_w hall_w
    have hw_eq : ∀ j : Fin m, v ⟨offW + j.val, by omega⟩ = (ρ j)⁻¹ := fun j ↦ by
      have hWj : v ⟨offW + j.val, by omega⟩ * v ⟨offR + j.val, by omega⟩ = 1 := hW j
      rw [congrFun hr_eq j] at hWj
      exact eq_inv_of_mul_eq_one_left hWj
    have hF_eq : v ⟨offF, by omega⟩ = (Nat.factorial d : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left hF
    let Ew : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ := fun i ↦
      realizeMatTerm (orMatVar (n := N) d (offE + i.val * (d * d)) (by
        have h1 : (i.val + 1) * (d * d) ≤ (m + 1) * (d * d) := Nat.mul_le_mul_right _ i.isLt
        have h2 : i.val * (d * d) + d * d = (i.val + 1) * (d * d) := by ring
        omega)) v
    have hEw_nilp : ∀ j : Fin m,
        ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * Ew j.succ) ^ d = 0 := fun j ↦ by
      have h : ((C - v ⟨offR + j.val, by omega⟩ • 1) * Ew j.succ) ^ d = 0 := hEnilp_w j
      rwa [congrFun hr_eq j] at h
    have hEw_eq : Ew = E :=
      primaryProj_unique hρ_st hρ_pos hEsum_w hEidem_w hEcomm_w hEnilp0_w hEw_nilp
        hE_sum hE_idem hE_comm hE_nilp0 hE_nilp
    rw [hQ_val w] at hQ_eq
    rw [hQ_eq, scalingParamMat_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change v ⟨K + j.val, by omega⟩ • ∑ r : Fin d,
      ((v ⟨offF, by omega⟩ * ((Nat.factorial d / Nat.factorial r.val : ℕ) : ℝ)) *
        (RealizeTermOR (orFallFactR (orFreeVar (n := N) ⟨K + m, by omega⟩) r.val)
          (Sum.elim v default) * v ⟨offW + j.val, by omega⟩ ^ r.val)) •
      ((C - v ⟨offR + j.val, by omega⟩ • 1) ^ r.val * Ew j.succ) = _
    rw [show v ⟨K + j.val, by omega⟩ = y j from hy_val w j, hEw_eq]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [realizeTermOR_orFallFact_real,
      show RealizeTermOR (orFreeVar (n := N) ⟨K + m, by omega⟩) (Sum.elim v default) = s from
        hs_val w, hF_eq, hw_eq j, congrFun hr_eq j]
    congr 1
    exact hfact_coeff r j
  · intro hQ
    let w : Fin K → ℝ := fun idx ↦
      if h1 : idx.val < offR then flattenMatrix C ⟨idx.val, h1⟩
      else if h2 : idx.val < offW then ρ ⟨idx.val - offR, by omega⟩
      else if h3 : idx.val < offF then (ρ ⟨idx.val - offW, by omega⟩)⁻¹
      else if h4 : idx.val < offE then (Nat.factorial d : ℝ)⁻¹
      else
        let rel := idx.val - offE
        if hd0 : d * d = 0 then 0
        else
          let blk := rel / (d * d)
          let rem := rel % (d * d)
          if hblk : blk < m + 1 then
            flattenMatrix (E ⟨blk, hblk⟩) ⟨rem, Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)⟩
          else 0
    let v : Fin N → ℝ := Fin.addCases w tail
    have hleft : ∀ (t : ℕ) (ht : t < K), v ⟨t, by omega⟩ = w ⟨t, ht⟩ := fun t ht ↦ by
      have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd (m + 1 + d * d) ⟨t, ht⟩ := rfl
      rw [hidx]; exact Fin.addCases_left _
    have hwC : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v = C := by
      ext a b
      rw [realizeMatTerm_orMatVar]
      have hlt := (finProdFinEquiv (a, b)).isLt
      rw [show (⟨0 + (finProdFinEquiv (a, b)).val, by omega⟩ : Fin N) =
          ⟨(finProdFinEquiv (a, b)).val, by omega⟩ by apply Fin.ext; simp]
      rw [hleft _ (by omega)]
      simp only [w, offR, hlt, ↓reduceDIte]
      have hfin : (⟨(finProdFinEquiv (a, b)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (a, b) :=
        rfl
      rw [hfin, flattenMatrix_finProdFinEquiv]
    have hwR : (fun j : Fin m ↦ v ⟨offR + j.val, by omega⟩) = ρ := by
      funext j
      rw [hleft _ (by omega)]
      have h1 : ¬(offR + j.val < offR) := by omega
      have h2 : offR + j.val < offW := by omega
      simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hwW : ∀ j : Fin m, v ⟨offW + j.val, by omega⟩ = (ρ j)⁻¹ := fun j ↦ by
      rw [hleft _ (by omega)]
      have h1 : ¬(offW + j.val < offR) := by omega
      have h2 : ¬(offW + j.val < offW) := by omega
      have h3 : offW + j.val < offF := by omega
      simp only [w, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hwF : v ⟨offF, by omega⟩ = (Nat.factorial d : ℝ)⁻¹ := by
      rw [hleft _ (by omega)]
      have h1 : ¬(offF < offR) := by omega
      have h2 : ¬(offF < offW) := by omega
      have h3 : ¬(offF < offF) := by omega
      have h4 : offF < offE := by omega
      simp only [w, h1, h2, h3, h4, ↓reduceDIte]
    have hwE : ∀ i : Fin (m + 1),
        realizeMatTerm (orMatVar (n := N) d (offE + i.val * (d * d)) (by
          have h1 : (i.val + 1) * (d * d) ≤ (m + 1) * (d * d) := Nat.mul_le_mul_right _ i.isLt
          have h2 : i.val * (d * d) + d * d = (i.val + 1) * (d * d) := by ring
          omega)) v = E i := fun i ↦ by
      ext a b
      rw [realizeMatTerm_orMatVar]
      have hlt := (finProdFinEquiv (a, b)).isLt
      have hdd_pos : 0 < d * d := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hdd_ne : d * d ≠ 0 := hdd_pos.ne'
      have hbound : i.val * (d * d) + (finProdFinEquiv (a, b)).val < (m + 1) * (d * d) := by
        have h1 : (i.val + 1) * (d * d) ≤ (m + 1) * (d * d) := Nat.mul_le_mul_right _ i.isLt
        have h2 : i.val * (d * d) + d * d = (i.val + 1) * (d * d) := by ring
        omega
      rw [hleft _ (by omega)]
      have h1 : ¬(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val < offR) := by omega
      have h2 : ¬(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val < offW) := by omega
      have h3 : ¬(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val < offF) := by omega
      have h4 : ¬(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val < offE) := by omega
      dsimp only [w]
      simp only [h1, h2, h3, h4, hdd_ne, ↓reduceDIte]
      have hrel : offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE =
          (finProdFinEquiv (a, b)).val + d * d * i.val := by ring_nf; omega
      have hdiv : (offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE) / (d * d) =
          i.val := by
        rw [hrel, Nat.add_mul_div_left _ _ hdd_pos, Nat.div_eq_of_lt hlt, zero_add]
      have hmod : (offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE) % (d * d) =
          (finProdFinEquiv (a, b)).val := by
        rw [hrel, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hblk : (offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE) / (d * d) <
          m + 1 := by rw [hdiv]; exact i.isLt
      simp only [hblk, ↓reduceDIte]
      have hfin_i : (⟨(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE) / (d * d),
          hblk⟩ : Fin (m + 1)) = i := Fin.ext hdiv
      have hfin_k : (⟨(offE + i.val * (d * d) + (finProdFinEquiv (a, b)).val - offE) % (d * d),
          Nat.mod_lt _ (Nat.pos_of_ne_zero hdd_ne)⟩ : Fin (d * d)) = finProdFinEquiv (a, b) :=
        Fin.ext hmod
      rw [hfin_i, hfin_k, flattenMatrix_finProdFinEquiv]
    refine ⟨w, ⟨?_, fun j ↦ ?_, ?_, fun r ↦ ?_⟩,
      ⟨fun j ↦ ?_, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, ⟨?_, fun j ↦ ?_⟩, ?_⟩
    · ext k
      have hk := congrFun (congrFun hwC (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
      rw [realizeMatTerm_orMatVar] at hk
      have heq : (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)).val =
          k.val := by rw [Prod.mk.eta, Equiv.apply_symm_apply]
      rw [Function.comp_apply, flattenMatrix_apply]
      refine Eq.trans ?_ hk
      congr 1; apply Fin.ext; dsimp; omega
    · change 0 < v ⟨offR + j.val, by omega⟩; rw [congrFun hwR j]; exact hρ_pos j
    · change StrictMono (fun j : Fin m ↦ v ⟨offR + j.val, by omega⟩); rw [hwR]; exact hρ_st
    · change (0 < r ∧ (realizeMatTerm _ v).charpoly.IsRoot r) ↔
        r ∈ Set.range (fun j : Fin m ↦ v ⟨offR + j.val, by omega⟩)
      rw [hwC, hwR]; exact hρ_all r
    · change v ⟨offW + j.val, by omega⟩ * v ⟨offR + j.val, by omega⟩ = 1
      rw [hwW j, congrFun hwR j, inv_mul_cancel₀ (hρ_pos j).ne']
    · change v ⟨offF, by omega⟩ * (Nat.factorial d : ℝ) = 1
      rw [hwF, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]
    · change (∑ i : Fin (m + 1), realizeMatTerm _ v) = 1
      exact (Finset.sum_congr rfl fun i _ ↦ hwE i).trans hE_sum
    · change realizeMatTerm _ v * realizeMatTerm _ v = realizeMatTerm _ v
      rw [hwE i]; exact hE_idem i
    · change realizeMatTerm _ v * realizeMatTerm _ v = realizeMatTerm _ v * realizeMatTerm _ v
      rw [hwC, hwE i]; exact hE_comm i
    · change (realizeMatTerm _ v * realizeMatTerm _ v) ^ d = 0
      rw [hwC, hwE 0]; exact hE_nilp0
    · change ((realizeMatTerm _ v - v ⟨offR + j.val, by omega⟩ • 1) * realizeMatTerm _ v) ^ d = 0
      rw [hwC, congrFun hwR j, hwE j.succ]; exact hE_nilp j
    · rw [hQ_val w]
      conv_lhs => rw [hQ, scalingParamMat_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = v ⟨K + j.val, by omega⟩ • ∑ r : Fin d,
        ((v ⟨offF, by omega⟩ * ((Nat.factorial d / Nat.factorial r.val : ℕ) : ℝ)) *
          (RealizeTermOR (orFallFactR (orFreeVar (n := N) ⟨K + m, by omega⟩) r.val)
            (Sum.elim v default) * v ⟨offW + j.val, by omega⟩ ^ r.val)) •
        ((realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v -
            v ⟨offR + j.val, by omega⟩ • 1) ^ r.val *
          realizeMatTerm (orMatVar (n := N) d (offE + j.succ.val * (d * d)) (by
            have h1 : (j.succ.val + 1) * (d * d) ≤ (m + 1) * (d * d) :=
              Nat.mul_le_mul_right _ j.succ.isLt
            have h2 : j.succ.val * (d * d) + d * d = (j.succ.val + 1) * (d * d) := by ring
            omega)) v)
      rw [show v ⟨K + j.val, by omega⟩ = y j from hy_val w j]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [realizeTermOR_orFallFact_real,
        show RealizeTermOR (orFreeVar (n := N) ⟨K + m, by omega⟩) (Sum.elim v default) = s from
          hs_val w, hwF, hwW j, hwC, congrFun hwR j, hwE j.succ]
      congr 1
      exact (hfact_coeff r j).symm

/-- `langOR` formula encoding the bad set `{ (y, s) | (Q(y, s) · (𝒟 · S)) ∩ T ≠ ∅ }`. -/
private def badSetFormula {d : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1)) (m : ℕ)
    (φ𝒟 : langOR.Formula (Fin (d * d))) (φS φT : langOR.Formula (Fin d)) :
    langOR.Formula (Fin (m + 1)) :=
  -- Existentials `K = d*d + d*d + d + d`: `Q`, `A`, `x`, `v`.
  let K := d * d + d * d + d + d
  let N := K + (m + 1)
  let Qmat := orMatVar (n := N) d 0 (by omega)
  let Amat := orMatVar (n := N) d (d * d) (by omega)
  let xVec := orVecVar (n := N) d (d * d + d * d) (by omega)
  let vVec := orVecVar (n := N) d (d * d + d * d + d) (by omega)
  let embQ : Fin (m + 1 + d * d) → Fin N := fun idx ↦
    if h : idx.val < m + 1 then ⟨K + idx.val, by omega⟩ else ⟨idx.val - (m + 1), by omega⟩
  let embA : Fin (d * d) → Fin N := fun k ↦ ⟨d * d + k.val, by omega⟩
  let embS : Fin d → Fin N := fun i ↦ ⟨d * d + d * d + i.val, by omega⟩
  let embT : Fin d → Fin N := fun i ↦ ⟨d * d + d * d + d + i.val, by omega⟩
  orExistsMany K
    (orAnd (orRelabel embQ (scalingParamMatFormula φC m))
      (orAnd (orRelabel embA φ𝒟)
        (orAnd (orRelabel embS φS)
          (orAnd (orRelabel embT φT)
            (orVecEq vVec (orMatMulVec (orMatMul Qmat Amat) xVec))))))

/-- `langOR` formula encoding `ℐ_tail = { Q(y, s) A x | (y, s) ∈ W, A ∈ 𝒟, x ∈ S }`. -/
private def tailInvariantFormula {d : ℕ} (φC : Fin d → Fin d → langOR.Formula (Fin 1)) (m : ℕ)
    (φW : langOR.Formula (Fin (m + 1))) (φ𝒟 : langOR.Formula (Fin (d * d)))
    (φS : langOR.Formula (Fin d)) : langOR.Formula (Fin d) :=
  -- Existentials `K = (m + 1) + d*d + d*d + d`: `(y, s)`, `Q`, `A`, `x`.
  let offQ := m + 1
  let offA := offQ + d * d
  let offX := offA + d * d
  let K := offX + d
  let N := K + d
  let Qmat := orMatVar (n := N) d offQ (by omega)
  let Amat := orMatVar (n := N) d offA (by omega)
  let xVec := orVecVar (n := N) d offX (by omega)
  let vVec := orVecVar (n := N) d K (by omega)
  let embW : Fin (m + 1) → Fin N := fun idx ↦ ⟨idx.val, by omega⟩
  let embQ : Fin (m + 1 + d * d) → Fin N := fun idx ↦ ⟨idx.val, by omega⟩
  let embA : Fin (d * d) → Fin N := fun k ↦ ⟨offA + k.val, by omega⟩
  let embS : Fin d → Fin N := fun i ↦ ⟨offX + i.val, by omega⟩
  orExistsMany K
    (orAnd (orRelabel embW φW)
      (orAnd (orRelabel embQ (scalingParamMatFormula φC m))
        (orAnd (orRelabel embA φ𝒟)
          (orAnd (orRelabel embS φS)
            (orVecEq vVec (orMatMulVec (orMatMul Qmat Amat) xVec))))))

/-- `langOR` formula encoding `⋃ k < N*, matImage (M ^ k) S`. -/
private def prefixOrbitFormula {d : ℕ} (φM : Fin d → Fin d → langOR.Formula (Fin 1))
    (φS : langOR.Formula (Fin d)) (Nstar : ℕ) : langOR.Formula (Fin d) :=
  let K := d * d + d
  let N := K + d
  let Mmat := orMatVar (n := N) d 0 (by omega)
  let xVec := orVecVar (n := N) d (d * d) (by omega)
  let vVec := orVecVar (n := N) d K (by omega)
  let embM : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  let embS : Fin d → Fin N := fun i ↦ ⟨d * d + i.val, by omega⟩
  orExistsMany K
    (orAnd (orRelabel embM (bundleMatrixFormula φM))
      (orAnd (orRelabel embS φS)
        (orOrList ((List.finRange Nstar).map fun k ↦
          orVecEq vVec (orMatMulVec (orMatPow Mmat k.val) xVec)))))

/-- **Main Theorem of `PowerConeInvariant`**: Given a commuting decomposition `(C, D)` of `M` over
`(ℝ ∩ ℚ̄)^{d × d}` and semialgebraic sets `S, T ⊆ ℝ^d` such that every step `M^n · S` is disjoint
from `T` and `𝒟 · S` is eventually disjoint from `C^{-n} · T`, there exists a parameter-free
semialgebraic `M`-invariant `ℐ` separating `S` from `T`. -/
theorem exists_semialgebraic_separating_invariant {d : ℕ} {M C D : Matrix (Fin d) (Fin d) ℝ}
    (hCD : IsDecomposition M C D) (hC_alg : IsRealAlgMatrix C) (hD_alg : IsRealAlgMatrix D)
    {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hS_semi : IsSemialgebraicZero S) (hT_semi : IsSemialgebraicZero T)
    (hsafe : ∀ n : ℕ, Disjoint (matImage (M ^ n) S) T)
    (hev : ∃ N₀ : ℕ, ∀ n ≥ N₀, Disjoint (matSetImage (rotClosure D) S) (matPreimage (C ^ n) T)) :
    ∃ ℐ : Set (EuclideanSpace ℝ (Fin d)), IsSemialgebraicZero ℐ ∧ SeparatesInvariant M S T ℐ := by
  obtain ⟨φC, hC⟩ := exists_representsMatrix_of_isRealAlgMatrix hC_alg
  obtain ⟨φD, hD⟩ := exists_representsMatrix_of_isRealAlgMatrix hD_alg
  have hM_alg : IsRealAlgMatrix M := by
    intro i j
    rw [hCD.2.2.1, Matrix.mul_apply]
    exact Finset.sum_induction _ (fun x : ℝ ↦ IsAlgebraic ℚ x)
      (fun _ _ ha hb ↦ ha.add hb) isAlgebraic_zero fun k _ ↦ (hC_alg i k).mul (hD_alg k j)
  obtain ⟨φM, hM⟩ := exists_representsMatrix_of_isRealAlgMatrix hM_alg
  obtain ⟨φS, hS⟩ := hS_semi
  obtain ⟨φT, hT⟩ := hT_semi
  have h𝒟 : RepresentsMatrixSet (computeRotationClosure φD) (rotClosure D) :=
    computeRotationClosure_spec hD hCD.2.1
  obtain ⟨m, ρ, E, _, hρ_st, hρ_pos, hρ_all, hE_sum, hE_idem, hE_orth, hE_comm, hE_nilp0,
    hE_nilp⟩ := exists_scaling_primary_decomposition hCD.1
  let φ𝒟 := computeRotationClosure φD
  -- Characterize `badSetFormula`.
  have hbad_iff : ∀ (y : Fin m → ℝ) (s : ℝ),
      RealizeOR (badSetFormula φC m φ𝒟 φS φT) (Fin.snoc y s) ↔
        ∃ A ∈ rotClosure D, ∃ x ∈ S,
          Matrix.toEuclideanLin (scalingParamMat C ρ E y s * A) x ∈ T := by
    intro y s
    let K := d * d + d * d + d + d
    let N := K + (m + 1)
    simp only [badSetFormula, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orRelabel,
      realizeOR_orVecEq, realizeVecTerm_orMatMulVec, realizeMatTerm_orMatMul]
    constructor
    · rintro ⟨w, hQ_form, hA_form, hS_form, hT_form, hv_eq⟩
      let v : Fin N → ℝ := Fin.addCases w (Fin.snoc y s)
      let Q : Matrix (Fin d) (Fin d) ℝ := realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v
      let A : Matrix (Fin d) (Fin d) ℝ := realizeMatTerm (orMatVar (n := N) d (d * d) (by omega)) v
      let x : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d + d * d) (by omega)) v)
      let u : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d + d * d + d) (by omega)) v)
      have hQ_arg : (v ∘ fun idx : Fin (m + 1 + d * d) ↦
          if h : idx.val < m + 1 then (⟨K + idx.val, by omega⟩ : Fin N)
          else ⟨idx.val - (m + 1), by omega⟩) =
          Fin.addCases (Fin.snoc y s) (flattenMatrix Q) := by
        ext idx
        simp only [Function.comp_apply]
        split_ifs with h1
        · let j : Fin (m + 1) := ⟨idx.val, h1⟩
          have hL : (⟨K + idx.val, by omega⟩ : Fin N) = Fin.natAdd K j := rfl
          have hR : idx = Fin.castAdd (d * d) j := rfl
          rw [hL, hR, Fin.addCases_left]
          exact Fin.addCases_right _
        · let k : Fin (d * d) := ⟨idx.val - (m + 1), by omega⟩
          have hL : (⟨idx.val - (m + 1), by omega⟩ : Fin N) = ⟨k.val, by omega⟩ := rfl
          have hR : idx = Fin.natAdd (m + 1) k := by apply Fin.ext; dsimp [k]; omega
          rw [hL, show Fin.addCases (Fin.snoc y s) (flattenMatrix Q) idx = flattenMatrix Q k by
            rw [hR, Fin.addCases_right], flattenMatrix_apply]
          simp only [Q, realizeMatTerm_orMatVar]
          have heq :
              (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)).val =
                k.val := by rw [Prod.mk.eta, Equiv.apply_symm_apply]
          congr 1; apply Fin.ext; dsimp; omega
      have hQ_eq : Q = scalingParamMat C ρ E y s := by
        rw [show (Fin.addCases w (Fin.snoc y s) ∘ _) = _ from hQ_arg] at hQ_form
        exact (realizeOR_scalingParamMatFormula hC hρ_st hρ_pos hρ_all hE_sum hE_idem hE_comm
          hE_nilp0 hE_nilp y s Q).mp hQ_form
      have hA_arg : (v ∘ fun k : Fin (d * d) ↦ (⟨d * d + k.val, by omega⟩ : Fin N)) =
          flattenMatrix A := by
        ext k
        simp only [Function.comp_apply, flattenMatrix_apply, A, realizeMatTerm_orMatVar]
        have heq : (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)).val =
            k.val := by rw [Prod.mk.eta, Equiv.apply_symm_apply]
        congr 1; apply Fin.ext; dsimp; omega
      have hA_mem : A ∈ rotClosure D := (h𝒟 A).mp (by rwa [← hA_arg])
      have hx_arg : (v ∘ fun i : Fin d ↦ (⟨d * d + d * d + i.val, by omega⟩ : Fin N)) = x.ofLp := by
        ext i; change _ = realizeVecTerm _ v i; rw [realizeVecTerm_orVecVar]; rfl
      have hx_mem : x ∈ S := (hS x).mp (by rwa [← hx_arg])
      have hu_arg : (v ∘ fun i : Fin d ↦ (⟨d * d + d * d + d + i.val, by omega⟩ : Fin N)) =
          u.ofLp := by
        ext i; change _ = realizeVecTerm _ v i; rw [realizeVecTerm_orVecVar]; rfl
      have hu_mem : u ∈ T := (hT u).mp (by rwa [← hu_arg])
      have hu_eq : u = Matrix.toEuclideanLin (scalingParamMat C ρ E y s * A) x := by
        ext i
        rw [← hQ_eq]
        exact congrFun hv_eq i
      exact ⟨A, hA_mem, x, hx_mem, hu_eq ▸ hu_mem⟩
    · rintro ⟨A, hA_mem, x, hx_mem, hu_mem⟩
      let Q := scalingParamMat C ρ E y s
      let u := Matrix.toEuclideanLin (Q * A) x
      let w : Fin K → ℝ := fun idx ↦
        if h1 : idx.val < d * d then flattenMatrix Q ⟨idx.val, h1⟩
        else if h2 : idx.val < d * d + d * d then flattenMatrix A ⟨idx.val - d * d, by omega⟩
        else if h3 : idx.val < d * d + d * d + d then x.ofLp ⟨idx.val - (d * d + d * d), by omega⟩
        else u.ofLp ⟨idx.val - (d * d + d * d + d), by omega⟩
      let v : Fin N → ℝ := Fin.addCases w (Fin.snoc y s)
      have hleft : ∀ (t : ℕ) (ht : t < K), v ⟨t, by omega⟩ = w ⟨t, ht⟩ := fun t ht ↦ by
        have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd (m + 1) ⟨t, ht⟩ := rfl
        rw [hidx]; exact Fin.addCases_left _
      have hwQ : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v = Q := by
        ext a b; rw [realizeMatTerm_orMatVar]
        have hlt := (finProdFinEquiv (a, b)).isLt
        rw [show (⟨0 + (finProdFinEquiv (a, b)).val, by omega⟩ : Fin N) =
            ⟨(finProdFinEquiv (a, b)).val, by omega⟩ by apply Fin.ext; simp]
        rw [hleft _ (by omega)]
        simp only [w, hlt, ↓reduceDIte]
        have hfin : (⟨(finProdFinEquiv (a, b)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (a, b) :=
          rfl
        rw [hfin, flattenMatrix_finProdFinEquiv]
      have hwA : realizeMatTerm (orMatVar (n := N) d (d * d) (by omega)) v = A := by
        ext a b; rw [realizeMatTerm_orMatVar]
        have hlt := (finProdFinEquiv (a, b)).isLt
        rw [hleft _ (by omega)]
        have h1 : ¬(d * d + (finProdFinEquiv (a, b)).val < d * d) := by omega
        have h2 : d * d + (finProdFinEquiv (a, b)).val < d * d + d * d := by omega
        simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hfin : (⟨(finProdFinEquiv (a, b)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (a, b) :=
          rfl
        rw [hfin, flattenMatrix_finProdFinEquiv]
      have hwX : realizeVecTerm (orVecVar (n := N) d (d * d + d * d) (by omega)) v = x.ofLp := by
        ext i; rw [realizeVecTerm_orVecVar, hleft _ (by omega)]
        have h1 : ¬(d * d + d * d + i.val < d * d) := by omega
        have h2 : ¬(d * d + d * d + i.val < d * d + d * d) := by omega
        have h3 : d * d + d * d + i.val < d * d + d * d + d := by omega
        simp only [w, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hwU : realizeVecTerm (orVecVar (n := N) d (d * d + d * d + d) (by omega)) v =
          u.ofLp := by
        ext i; rw [realizeVecTerm_orVecVar, hleft _ (by omega)]
        have h1 : ¬(d * d + d * d + d + i.val < d * d) := by omega
        have h2 : ¬(d * d + d * d + d + i.val < d * d + d * d) := by omega
        have h3 : ¬(d * d + d * d + d + i.val < d * d + d * d + d) := by omega
        simp only [w, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
      refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
      · have hQ_arg : (v ∘ fun idx : Fin (m + 1 + d * d) ↦
            if h : idx.val < m + 1 then (⟨K + idx.val, by omega⟩ : Fin N)
            else ⟨idx.val - (m + 1), by omega⟩) =
            Fin.addCases (Fin.snoc y s) (flattenMatrix Q) := by
          ext idx; simp only [Function.comp_apply]
          split_ifs with h1
          · let j : Fin (m + 1) := ⟨idx.val, h1⟩
            have hL : (⟨K + idx.val, by omega⟩ : Fin N) = Fin.natAdd K j := rfl
            have hR : idx = Fin.castAdd (d * d) j := rfl
            rw [hL, hR, Fin.addCases_left]; exact Fin.addCases_right _
          · let k : Fin (d * d) := ⟨idx.val - (m + 1), by omega⟩
            have hk : k.val < d * d := k.isLt
            have hL : (⟨idx.val - (m + 1), by omega⟩ : Fin N) = ⟨k.val, by omega⟩ := rfl
            have hR : idx = Fin.natAdd (m + 1) k := by apply Fin.ext; dsimp [k]; omega
            have hRHS : Fin.addCases (Fin.snoc y s) (flattenMatrix Q) idx = flattenMatrix Q k := by
              rw [hR, Fin.addCases_right]
            rw [hL, hRHS, hleft k.val (by omega)]
            simp only [w, hk, ↓reduceDIte]
        rw [show (Fin.addCases w (Fin.snoc y s) ∘ _) = _ from hQ_arg]
        exact (realizeOR_scalingParamMatFormula hC hρ_st hρ_pos hρ_all hE_sum hE_idem hE_comm
          hE_nilp0 hE_nilp y s Q).mpr rfl
      · have hA_arg : (v ∘ fun k : Fin (d * d) ↦ (⟨d * d + k.val, by omega⟩ : Fin N)) =
            flattenMatrix A := by
          ext k; rw [Function.comp_apply, hleft _ (by omega)]
          have h1 : ¬(d * d + k.val < d * d) := by omega
          have h2 : d * d + k.val < d * d + d * d := by omega
          simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [show (Fin.addCases w (Fin.snoc y s) ∘ _) = _ from hA_arg]
        exact (h𝒟 A).mpr hA_mem
      · have hx_arg : (v ∘ fun i : Fin d ↦ (⟨d * d + d * d + i.val, by omega⟩ : Fin N)) =
            x.ofLp := by
          ext i; have := congrFun hwX i; rw [realizeVecTerm_orVecVar] at this; exact this
        rw [show (Fin.addCases w (Fin.snoc y s) ∘ _) = _ from hx_arg]
        exact (hS x).mpr hx_mem
      · have hu_arg : (v ∘ fun i : Fin d ↦ (⟨d * d + d * d + d + i.val, by omega⟩ : Fin N)) =
            u.ofLp := by
          ext i; have := congrFun hwU i; rw [realizeVecTerm_orVecVar] at this; exact this
        rw [show (Fin.addCases w (Fin.snoc y s) ∘ _) = _ from hu_arg]
        exact (hT u).mpr hu_mem
      · change realizeVecTerm _ v = _
        rw [hwQ, hwA, hwX, hwU]; rfl
  -- Apply `elimQuantifiers` + `exists_forward_invariant_cone_avoiding` to `badSetFormula`.
  let ψBad := elimQuantifiers (badSetFormula φC m φ𝒟 φS φT)
  have hev_bad : ∃ N₀' : ℕ, ∀ n ≥ N₀', ¬ RealizeOR ψBad (Fin.snoc (fun j ↦ ρ j ^ n) (n : ℝ)) := by
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨max N₀ d, fun n hn hbad ↦ ?_⟩
    rw [realizeOR_elimQuantifiers, hbad_iff] at hbad
    obtain ⟨A, hA, x, hx, hTmem⟩ := hbad
    rw [scalingParamMat_pow_eq hρ_pos hE_sum hE_idem hE_orth hE_comm hE_nilp0 hE_nilp
      (le_trans (le_max_right _ _) hn)] at hTmem
    have hpre : Matrix.toEuclideanLin A x ∈ matPreimage (C ^ n) T := by
      rw [mem_matPreimage]
      have hlin : Matrix.toEuclideanLin (C ^ n) (Matrix.toEuclideanLin A x) =
          Matrix.toEuclideanLin (C ^ n * A) x := by
        ext i
        change (C ^ n *ᵥ (A *ᵥ x.ofLp)) i = ((C ^ n * A) *ᵥ x.ofLp) i
        rw [Matrix.mulVec_mulVec]
      rwa [hlin]
    have himg : Matrix.toEuclideanLin A x ∈ matSetImage (rotClosure D) S :=
      mem_matSetImage.mpr ⟨A, hA, x, hx, rfl⟩
    exact Set.disjoint_left.mp (hN₀ n (le_trans (le_max_left _ _) hn)) himg hpre
  obtain ⟨φW, ⟨N₁, hN₁⟩, hW_step, hW_avoid⟩ :=
    exists_forward_invariant_cone_avoiding hρ_pos (isQF_elimQuantifiers _) hev_bad
  let Nstar : ℕ := max 1 (max N₁ d)
  let ℐ_tail : Set (EuclideanSpace ℝ (Fin d)) :=
    { u | ∃ (y : Fin m → ℝ) (s : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)),
        RealizeOR φW (Fin.snoc y s) ∧ A ∈ rotClosure D ∧ x ∈ S ∧
        u = Matrix.toEuclideanLin (scalingParamMat C ρ E y s * A) x }
  let ℐ_pre : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ k : Fin Nstar, matImage (M ^ k.val) S
  let ℐ : Set (EuclideanSpace ℝ (Fin d)) := ℐ_pre ∪ ℐ_tail
  -- Verify `RepresentsSet` for `ℐ_pre` and `ℐ_tail`.
  have hpre_rep : RepresentsSet (prefixOrbitFormula φM φS Nstar) ℐ_pre := by
    intro u
    let K := d * d + d
    let N := K + d
    simp only [prefixOrbitFormula, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orRelabel,
      realizeOR_bundleMatrixFormula hM, realizeOR_orOrList, List.mem_map, List.mem_finRange,
      true_and, exists_exists_eq_and, realizeOR_orVecEq, realizeVecTerm_orMatMulVec,
      realizeMatTerm_orMatPow, ℐ_pre, Set.mem_iUnion, mem_matImage]
    constructor
    · rintro ⟨w, hMw_flat, hxS, k, hu_eq⟩
      let v : Fin N → ℝ := Fin.addCases w u.ofLp
      have hMw : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v = M := by
        ext a b; rw [realizeMatTerm_orMatVar]
        have := congrFun hMw_flat (finProdFinEquiv (a, b))
        rw [Function.comp_apply, flattenMatrix_finProdFinEquiv] at this
        simpa [v] using this
      let x : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d) (by omega)) v)
      have hx_arg : (v ∘ fun i : Fin d ↦ (⟨d * d + i.val, by omega⟩ : Fin N)) = x.ofLp := by
        ext i; change _ = realizeVecTerm _ v i; rw [realizeVecTerm_orVecVar]; rfl
      have hu_vec : realizeVecTerm (orVecVar (n := N) d K (by omega)) v = u.ofLp := by
        ext i; rw [realizeVecTerm_orVecVar]
        have hidx : (⟨K + i.val, by omega⟩ : Fin N) = Fin.natAdd K i := rfl
        rw [show v (⟨K + i.val, by omega⟩ : Fin N) = Fin.addCases w u.ofLp (Fin.natAdd K i) from
          congrArg v hidx, Fin.addCases_right]
      rw [hMw, hu_vec] at hu_eq
      refine ⟨k, x, (hS x).mp (by rwa [← hx_arg]), ?_⟩
      ext i; exact (congrFun hu_eq i).symm
    · rintro ⟨k, x, hxS, hu_eq⟩
      let w : Fin K → ℝ := Fin.addCases (flattenMatrix M) x.ofLp
      let v : Fin N → ℝ := Fin.addCases w u.ofLp
      have hleft : ∀ (t : ℕ) (ht : t < K), v ⟨t, by omega⟩ = w ⟨t, ht⟩ := fun t ht ↦ by
        have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd d ⟨t, ht⟩ := rfl
        rw [hidx]; exact Fin.addCases_left _
      have hwM : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v = M := by
        ext a b; rw [realizeMatTerm_orMatVar]
        have hlt := (finProdFinEquiv (a, b)).isLt
        rw [show (⟨0 + (finProdFinEquiv (a, b)).val, by omega⟩ : Fin N) =
            ⟨(finProdFinEquiv (a, b)).val, by omega⟩ by apply Fin.ext; simp]
        rw [hleft _ (by omega)]
        have hidx : (⟨(finProdFinEquiv (a, b)).val, by omega⟩ : Fin K) =
            Fin.castAdd d (finProdFinEquiv (a, b)) := rfl
        rw [hidx]; simp only [w, Fin.addCases_left, flattenMatrix_finProdFinEquiv]
      have hwX : realizeVecTerm (orVecVar (n := N) d (d * d) (by omega)) v = x.ofLp := by
        ext i; rw [realizeVecTerm_orVecVar, hleft _ (by omega)]
        have hidx : (⟨d * d + i.val, by omega⟩ : Fin K) = Fin.natAdd (d * d) i := rfl
        rw [hidx]; simp [w]
      have hwU : realizeVecTerm (orVecVar (n := N) d K (by omega)) v = u.ofLp := by
        ext i; rw [realizeVecTerm_orVecVar]
        have hidx : (⟨K + i.val, by omega⟩ : Fin N) = Fin.natAdd K i := rfl
        rw [show v (⟨K + i.val, by omega⟩ : Fin N) = Fin.addCases w u.ofLp (Fin.natAdd K i) from
          congrArg v hidx, Fin.addCases_right]
      refine ⟨w, ?_, ?_, k, ?_⟩
      · ext t
        rw [Function.comp_apply, show Fin.addCases w u.ofLp ⟨t.val, by omega⟩ = w ⟨t.val, by omega⟩
          from hleft t.val (by omega)]
        have hidx : (⟨t.val, by omega⟩ : Fin K) = Fin.castAdd d t := rfl
        rw [hidx]; simp [w]
      · have hx_arg : (v ∘ fun i : Fin d ↦ (⟨d * d + i.val, by omega⟩ : Fin N)) = x.ofLp := by
          ext i; have := congrFun hwX i; rw [realizeVecTerm_orVecVar] at this; exact this
        rw [show (Fin.addCases w u.ofLp ∘ _) = _ from hx_arg]
        exact (hS x).mpr hxS
      · change realizeVecTerm _ v = _
        rw [hwM, hwX, hwU, ← hu_eq]; rfl
  have htail_rep : RepresentsSet (tailInvariantFormula φC m φW φ𝒟 φS) ℐ_tail := by
    intro u
    let offQ := m + 1
    let offA := offQ + d * d
    let offX := offA + d * d
    let K := offX + d
    let N := K + d
    simp only [tailInvariantFormula, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orRelabel,
      realizeOR_orVecEq, realizeVecTerm_orMatMulVec, realizeMatTerm_orMatMul, ℐ_tail,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hW_form, hQ_form, hA_form, hS_form, hv_eq⟩
      let v : Fin N → ℝ := Fin.addCases w u.ofLp
      let y : Fin m → ℝ := fun j ↦ v ⟨j.val, by omega⟩
      let s : ℝ := v ⟨m, by omega⟩
      let Q : Matrix (Fin d) (Fin d) ℝ := realizeMatTerm (orMatVar (n := N) d offQ (by omega)) v
      let A : Matrix (Fin d) (Fin d) ℝ := realizeMatTerm (orMatVar (n := N) d offA (by omega)) v
      let x : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d offX (by omega)) v)
      have hW_arg : (v ∘ fun idx : Fin (m + 1) ↦ (⟨idx.val, by omega⟩ : Fin N)) = Fin.snoc y s := by
        ext idx; simp only [Function.comp_apply]
        by_cases h1 : idx.val < m
        · rw [Fin.snoc]; simp [h1, y]
        · have hi : idx = Fin.last m := Fin.ext (by have := idx.isLt; simp [Fin.last]; omega)
          rw [hi, Fin.snoc_last]; rfl
      have hW_hold : RealizeOR φW (Fin.snoc y s) := by rwa [← hW_arg]
      have hQ_arg : (v ∘ fun idx : Fin (m + 1 + d * d) ↦ (⟨idx.val, by omega⟩ : Fin N)) =
          Fin.addCases (Fin.snoc y s) (flattenMatrix Q) := by
        ext idx; simp only [Function.comp_apply]
        by_cases h1 : idx.val < m + 1
        · have hR : idx = Fin.castAdd (d * d) ⟨idx.val, h1⟩ := rfl
          rw [hR, Fin.addCases_left]
          exact congrFun hW_arg ⟨idx.val, h1⟩
        · let k : Fin (d * d) := ⟨idx.val - (m + 1), by omega⟩
          have hL : (⟨idx.val, by omega⟩ : Fin N) = ⟨offQ + k.val, by omega⟩ := by
            apply Fin.ext; dsimp [offQ, k]; omega
          have hR : idx = Fin.natAdd (m + 1) k := by apply Fin.ext; dsimp [k]; omega
          rw [hL, show Fin.addCases (Fin.snoc y s) (flattenMatrix Q) idx = flattenMatrix Q k by
            rw [hR, Fin.addCases_right], flattenMatrix_apply]
          simp only [Q, realizeMatTerm_orMatVar]
          have heq :
              (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)).val =
                k.val := by rw [Prod.mk.eta, Equiv.apply_symm_apply]
          congr 1; apply Fin.ext; dsimp; omega
      have hQ_eq : Q = scalingParamMat C ρ E y s :=
        (realizeOR_scalingParamMatFormula hC hρ_st hρ_pos hρ_all hE_sum hE_idem hE_comm
          hE_nilp0 hE_nilp y s Q).mp (by rwa [← hQ_arg])
      have hA_arg : (v ∘ fun k : Fin (d * d) ↦ (⟨offA + k.val, by omega⟩ : Fin N)) =
          flattenMatrix A := by
        ext k; simp only [Function.comp_apply, flattenMatrix_apply, A, realizeMatTerm_orMatVar]
        have heq : (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)).val =
            k.val := by rw [Prod.mk.eta, Equiv.apply_symm_apply]
        congr 1; apply Fin.ext; dsimp; omega
      have hx_arg : (v ∘ fun i : Fin d ↦ (⟨offX + i.val, by omega⟩ : Fin N)) = x.ofLp := by
        ext i; change _ = realizeVecTerm _ v i; rw [realizeVecTerm_orVecVar]; rfl
      have hu_vec : realizeVecTerm (orVecVar (n := N) d K (by omega)) v = u.ofLp := by
        ext i; rw [realizeVecTerm_orVecVar]
        have hidx : (⟨K + i.val, by omega⟩ : Fin N) = Fin.natAdd K i := rfl
        rw [show v (⟨K + i.val, by omega⟩ : Fin N) = Fin.addCases w u.ofLp (Fin.natAdd K i) from
          congrArg v hidx, Fin.addCases_right]
      rw [hu_vec] at hv_eq
      refine ⟨y, s, A, x, hW_hold, (h𝒟 A).mp (by rwa [← hA_arg]), (hS x).mp (by rwa [← hx_arg]), ?_⟩
      ext i; rw [← hQ_eq]; exact congrFun hv_eq i
    · rintro ⟨y, s, A, x, hW_hold, hA_mem, hx_mem, hu_eq⟩
      let Q := scalingParamMat C ρ E y s
      let w : Fin K → ℝ := fun idx ↦
        if h1 : idx.val < offQ then Fin.snoc (α := fun _ ↦ ℝ) y s ⟨idx.val, h1⟩
        else if h2 : idx.val < offA then flattenMatrix Q ⟨idx.val - offQ, by omega⟩
        else if h3 : idx.val < offX then flattenMatrix A ⟨idx.val - offA, by omega⟩
        else x.ofLp ⟨idx.val - offX, by omega⟩
      let v : Fin N → ℝ := Fin.addCases w u.ofLp
      have hleft : ∀ (t : ℕ) (ht : t < K), v ⟨t, by omega⟩ = w ⟨t, ht⟩ := fun t ht ↦ by
        have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd d ⟨t, ht⟩ := rfl
        rw [hidx]; exact Fin.addCases_left _
      have hwQ : realizeMatTerm (orMatVar (n := N) d offQ (by omega)) v = Q := by
        ext a b; rw [realizeMatTerm_orMatVar]
        have hlt := (finProdFinEquiv (a, b)).isLt
        rw [hleft _ (by omega)]
        have h1 : ¬(offQ + (finProdFinEquiv (a, b)).val < offQ) := by omega
        have h2 : offQ + (finProdFinEquiv (a, b)).val < offA := by omega
        simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hfin : (⟨(finProdFinEquiv (a, b)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (a, b) :=
          rfl
        rw [hfin, flattenMatrix_finProdFinEquiv]
      have hwA : realizeMatTerm (orMatVar (n := N) d offA (by omega)) v = A := by
        ext a b; rw [realizeMatTerm_orMatVar]
        have hlt := (finProdFinEquiv (a, b)).isLt
        rw [hleft _ (by omega)]
        have h1 : ¬(offA + (finProdFinEquiv (a, b)).val < offQ) := by omega
        have h2 : ¬(offA + (finProdFinEquiv (a, b)).val < offA) := by omega
        have h3 : offA + (finProdFinEquiv (a, b)).val < offX := by omega
        simp only [w, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hfin : (⟨(finProdFinEquiv (a, b)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (a, b) :=
          rfl
        rw [hfin, flattenMatrix_finProdFinEquiv]
      have hwX : realizeVecTerm (orVecVar (n := N) d offX (by omega)) v = x.ofLp := by
        ext i; rw [realizeVecTerm_orVecVar, hleft _ (by omega)]
        have h1 : ¬(offX + i.val < offQ) := by omega
        have h2 : ¬(offX + i.val < offA) := by omega
        have h3 : ¬(offX + i.val < offX) := by omega
        simp only [w, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hwU : realizeVecTerm (orVecVar (n := N) d K (by omega)) v = u.ofLp := by
        ext i; rw [realizeVecTerm_orVecVar]
        have hidx : (⟨K + i.val, by omega⟩ : Fin N) = Fin.natAdd K i := rfl
        rw [show v (⟨K + i.val, by omega⟩ : Fin N) = Fin.addCases w u.ofLp (Fin.natAdd K i) from
          congrArg v hidx, Fin.addCases_right]
      refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
      · have hW_arg : (v ∘ fun idx : Fin (m + 1) ↦ (⟨idx.val, by omega⟩ : Fin N)) =
            Fin.snoc y s := by
          ext idx; rw [Function.comp_apply, hleft _ (by omega)]
          simp only [w, offQ, idx.isLt, ↓reduceDIte]
        rw [show (Fin.addCases w u.ofLp ∘ _) = _ from hW_arg]; exact hW_hold
      · have hQ_arg : (v ∘ fun idx : Fin (m + 1 + d * d) ↦ (⟨idx.val, by omega⟩ : Fin N)) =
            Fin.addCases (Fin.snoc y s) (flattenMatrix Q) := by
          ext idx; rw [Function.comp_apply, hleft _ (by omega)]
          by_cases h1 : idx.val < m + 1
          · have hR : idx = Fin.castAdd (d * d) ⟨idx.val, h1⟩ := rfl
            have hRHS : Fin.addCases (Fin.snoc (α := fun _ ↦ ℝ) y s) (flattenMatrix Q) idx =
                Fin.snoc (α := fun _ ↦ ℝ) y s ⟨idx.val, h1⟩ :=
              (congrArg (Fin.addCases (Fin.snoc (α := fun _ ↦ ℝ) y s) (flattenMatrix Q)) hR).trans
                (Fin.addCases_left _)
            rw [hRHS]
            simp only [w, offQ, h1, ↓reduceDIte]
          · have hR : idx = Fin.natAdd (m + 1) ⟨idx.val - (m + 1), by omega⟩ := by
              apply Fin.ext; dsimp; omega
            have hRHS : Fin.addCases (Fin.snoc (α := fun _ ↦ ℝ) y s) (flattenMatrix Q) idx =
                flattenMatrix Q ⟨idx.val - (m + 1), by omega⟩ :=
              (congrArg (Fin.addCases (Fin.snoc (α := fun _ ↦ ℝ) y s) (flattenMatrix Q)) hR).trans
                (Fin.addCases_right _)
            rw [hRHS]
            have h2 : idx.val < offA := by omega
            simp only [w, offQ, h1, h2, ↓reduceDIte]
        rw [show (Fin.addCases w u.ofLp ∘ _) = _ from hQ_arg]
        exact (realizeOR_scalingParamMatFormula hC hρ_st hρ_pos hρ_all hE_sum hE_idem hE_comm
          hE_nilp0 hE_nilp y s Q).mpr rfl
      · have hA_arg : (v ∘ fun k : Fin (d * d) ↦ (⟨offA + k.val, by omega⟩ : Fin N)) =
            flattenMatrix A := by
          ext k; rw [Function.comp_apply, hleft _ (by omega)]
          have h1 : ¬(offA + k.val < offQ) := by omega
          have h2 : ¬(offA + k.val < offA) := by omega
          have h3 : offA + k.val < offX := by omega
          simp only [w, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [show (Fin.addCases w u.ofLp ∘ _) = _ from hA_arg]; exact (h𝒟 A).mpr hA_mem
      · have hx_arg : (v ∘ fun i : Fin d ↦ (⟨offX + i.val, by omega⟩ : Fin N)) = x.ofLp := by
          ext i; have := congrFun hwX i; rw [realizeVecTerm_orVecVar] at this; exact this
        rw [show (Fin.addCases w u.ofLp ∘ _) = _ from hx_arg]; exact (hS x).mpr hx_mem
      · change realizeVecTerm _ v = _
        rw [hwQ, hwA, hwX, hwU, hu_eq]; rfl
  -- Verify `IsSemialgebraicZero ℐ` and `SeparatesInvariant M S T ℐ`.
  refine ⟨ℐ, ⟨orOr (prefixOrbitFormula φM φS Nstar) (tailInvariantFormula φC m φW φ𝒟 φS), fun u ↦ by
      rw [realizeOR_orOr, hpre_rep u, htail_rep u]; rfl⟩, ⟨?_, ?_, ?_⟩⟩
  · -- `IsInvariant M ℐ`: `matImage M ℐ ⊆ ℐ`.
    intro v hv
    rw [mem_matImage] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rcases hu with hu_pre | hu_tail
    · rw [Set.mem_iUnion] at hu_pre
      obtain ⟨k, hk⟩ := hu_pre
      rw [mem_matImage] at hk
      obtain ⟨x, hxS, rfl⟩ := hk
      have hstep_eq : Matrix.toEuclideanLin M (Matrix.toEuclideanLin (M ^ k.val) x) =
          Matrix.toEuclideanLin (M ^ (k.val + 1)) x := by
        ext i
        change (M *ᵥ (M ^ k.val *ᵥ x.ofLp)) i = (M ^ (k.val + 1) *ᵥ x.ofLp) i
        rw [Matrix.mulVec_mulVec, ← pow_succ']
      rw [hstep_eq]
      by_cases hlt : k.val + 1 < Nstar
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨k.val + 1, hlt⟩, mem_matImage.mpr ⟨x, hxS, rfl⟩⟩)
      · have hkeq : k.val + 1 = Nstar := by omega
        rw [hkeq]
        refine Or.inr ⟨fun j ↦ ρ j ^ Nstar, (Nstar : ℝ), D ^ Nstar, x,
          hN₁ Nstar (le_trans (le_max_left _ _) (le_max_right _ _)),
          pow_mem_rotClosure D Nstar, hxS, ?_⟩
        rw [scalingParamMat_pow_eq hρ_pos hE_sum hE_idem hE_orth hE_comm hE_nilp0 hE_nilp
          (le_trans (le_max_right _ _) (le_max_right _ _))]
        have hMpow : M ^ Nstar = C ^ Nstar * D ^ Nstar := by
          rw [hCD.2.2.1]; exact (show Commute C D from hCD.2.2.2).mul_pow Nstar
        rw [hMpow]
    · obtain ⟨y, s, A, x, hW_hold, hA_mem, hx_mem, rfl⟩ := hu_tail
      refine Or.inr ⟨fun j ↦ ρ j * y j, s + 1, D * A, x, hW_step y s hW_hold,
        mul_mem_rotClosure D hA_mem, hx_mem, ?_⟩
      have hcomm_DQ := scalingParamMat_comm_of_comm_C hρ_st hρ_pos hE_sum hE_idem hE_comm
        hE_nilp0 hE_nilp hCD.2.2.2.symm y s
      have hmat_eq : M * (scalingParamMat C ρ E y s * A) =
          scalingParamMat C ρ E (fun j ↦ ρ j * y j) (s + 1) * (D * A) := by
        calc M * (scalingParamMat C ρ E y s * A)
            = C * (D * scalingParamMat C ρ E y s) * A := by
              rw [hCD.2.2.1]; simp only [Matrix.mul_assoc]
          _ = C * (scalingParamMat C ρ E y s * D) * A := by rw [hcomm_DQ]
          _ = (C * scalingParamMat C ρ E y s) * (D * A) := by simp only [Matrix.mul_assoc]
          _ = scalingParamMat C ρ E (fun j ↦ ρ j * y j) (s + 1) * (D * A) := by
              rw [mul_scalingParamMat hρ_pos hE_idem hE_comm hE_nilp]
      ext i
      change (M *ᵥ ((scalingParamMat C ρ E y s * A) *ᵥ x.ofLp)) i =
        ((scalingParamMat C ρ E (fun j ↦ ρ j * y j) (s + 1) * (D * A)) *ᵥ x.ofLp) i
      rw [Matrix.mulVec_mulVec, hmat_eq]
  · -- `S ⊆ ℐ`.
    intro x hx
    refine Or.inl (Set.mem_iUnion.mpr ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩,
      mem_matImage.mpr ⟨x, hx, ?_⟩⟩)
    ext i; simp [pow_zero]
  · -- `Disjoint ℐ T`.
    refine Set.disjoint_left.mpr fun u hu huT ↦ ?_
    rcases hu with hu_pre | hu_tail
    · rw [Set.mem_iUnion] at hu_pre
      obtain ⟨k, hk⟩ := hu_pre
      exact Set.disjoint_left.mp (hsafe k.val) hk huT
    · obtain ⟨y, s, A, x, hW_hold, hA_mem, hx_mem, rfl⟩ := hu_tail
      have hbad : RealizeOR ψBad (Fin.snoc y s) := by
        rw [realizeOR_elimQuantifiers, hbad_iff]
        exact ⟨A, hA_mem, x, hx_mem, huT⟩
      exact hW_avoid y s hW_hold hbad

end

end Papers.arxiv_2410_13053
