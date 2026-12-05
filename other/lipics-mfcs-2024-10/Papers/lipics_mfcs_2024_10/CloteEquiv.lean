module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and Juha
   Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary Differential
   Equations", lipics-mfcs-2024-10, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.CloteArith

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional Algebraic Equivalences `A₀ = ACDL = ACDL₁` and `TC₀ = TCDL`

This module closes Clote's algebras `A₀` and `TC₀` under `ℓ-ODE₃` and `ℓ-ODE₂` and proves the
unconditional equivalences `A₀ = ACDL = ACDL₁` and `TC₀ = TCDL`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

section CloteSimulations

variable {m : Bool}

theorem inCloteAlg_lengthODE3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} (hg : InCloteAlg m g) :
    InCloteAlg m (lengthODE3 g) := by
  let P : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun j v ↦
    bitOf (g (Fin.tail v)) (binLen (v 0) + j)
  have hP : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦ P (binLen (w 0)) (Fin.tail w)) := by
    have hidx : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦ binLen (w 1) + binLen (w 0)) :=
      inCloteAlg_of_lenAdd (.proj (p + 2) 1) (.proj (p + 2) 0)
    have hg' : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦ g (Fin.tail (Fin.tail w))) :=
      InCloteAlg.comp (gs := fun i w ↦ w i.succ.succ) hg (fun i ↦ .proj (p + 2) i.succ.succ)
    exact inCloteAlg_of_bitOf hg' hidx
  have hW : InCloteAlg m (fun v : Fin (p + 1) → ℕ ↦ g (Fin.tail v)) :=
    InCloteAlg.comp (gs := fun i v ↦ v i.succ) hg (fun i ↦ .proj (p + 1) i.succ)
  have hba := inCloteAlg_bitAssemble (fun v : Fin (p + 1) → ℕ ↦ g (Fin.tail v)) P hW hP
    (fun _ _ ↦ bitOf_le_one _ _)
  have heq : lengthODE3 g =
      fun v : Fin (p + 1) → ℕ ↦ ∑ j ∈ Finset.range (binLen (g (Fin.tail v))), P j v * 2 ^ j := by
    funext v
    dsimp only [P]
    rw [← Fin.cons_self_tail v, lengthODE3_eq_div]
    simp only [Fin.cons_zero, Fin.tail_cons]
    generalize Fin.tail v = y
    generalize v 0 = x
    have hsplit : Finset.range (binLen (g y)) =
        Finset.range (binLen (g y / 2 ^ binLen x)) ∪
          Finset.Ico (binLen (g y / 2 ^ binLen x)) (binLen (g y)) := by
      have hbl : binLen (g y / 2 ^ binLen x) ≤ binLen (g y) :=
        binLen_mono (Nat.div_le_self _ _)
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hcongr : ∀ j, bitOf (g y) (binLen x + j) = bitOf (g y / 2 ^ binLen x) j := by
      intro j
      rw [bitOf_eq_div_mod, bitOf_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add,
        add_comm (binLen x) j]
    simp_rw [hcongr]
    rw [hsplit, Finset.sum_union (Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
      rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hb; omega)]
    rw [sum_bitOf_mul_two_pow]
    have hz : ∑ j ∈ Finset.Ico (binLen (g y / 2 ^ binLen x)) (binLen (g y)),
        bitOf (g y / 2 ^ binLen x) j * 2 ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rw [bitOf_eq_zero_of_ge hj.1, zero_mul]
    rw [hz, add_zero]
  rw [heq]
  exact hba

theorem inCloteAlg_lengthODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ}
    {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InCloteAlg m g) (hk : InCloteAlg m k) (hh : InCloteAlg m h)
    (hb : ∀ v, h v ≤ 1) (hk0 : ∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) :
    InCloteAlg m (lengthODE2 g k h) := by
  let W : (Fin (p + 1) → ℕ) → ℕ := fun v ↦
    2 ^ binLen (smash (k (Fin.tail v)) (v 0)) * s1 (g (Fin.tail v))
  have hg_tail : InCloteAlg m (fun v : Fin (p + 1) → ℕ ↦ g (Fin.tail v)) :=
    InCloteAlg.comp (gs := fun i v ↦ v i.succ) hg (fun i ↦ .proj (p + 1) i.succ)
  have hk_tail : InCloteAlg m (fun v : Fin (p + 1) → ℕ ↦ k (Fin.tail v)) :=
    InCloteAlg.comp (gs := fun i v ↦ v i.succ) hk (fun i ↦ .proj (p + 1) i.succ)
  have hW : InCloteAlg m W :=
    inCloteAlg_of_lshift
      (inCloteAlg_of_smash hk_tail (.proj (p + 1) 0))
      (inCloteAlg_of_s1 hg_tail)
  let hShift : (Fin (p + 1) → ℕ) → ℕ := fun v ↦
    2 ^ (binLen (k (Fin.tail v)) * binLen (v 0)) * g (Fin.tail v)
  have hhShift : InCloteAlg m hShift := by
    let P : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun j v ↦
      if binLen (div2 (smash (k (Fin.tail v)) (v 0))) ≤ j
      then bitOf (g (Fin.tail v)) (j - binLen (div2 (smash (k (Fin.tail v)) (v 0))))
      else 0
    have hP : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦ P (binLen (w 0)) (Fin.tail w)) := by
      let S : (Fin (p + 2) → ℕ) → ℕ := fun w ↦ div2 (smash (k (Fin.tail (Fin.tail w))) (w 1))
      have hk2 : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦ k (Fin.tail (Fin.tail w))) :=
        InCloteAlg.comp (gs := fun i w ↦ w i.succ.succ) hk (fun i ↦ .proj (p + 2) i.succ.succ)
      have hg2 : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦ g (Fin.tail (Fin.tail w))) :=
        InCloteAlg.comp (gs := fun i w ↦ w i.succ.succ) hg (fun i ↦ .proj (p + 2) i.succ.succ)
      have hS : InCloteAlg m S :=
        inCloteAlg_of_div2 (inCloteAlg_of_smash hk2 (.proj (p + 2) 1))
      have hle : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦
          if binLen (S w) ≤ binLen (w 0) then 1 else 0) :=
        inCloteAlg_of_leLen hS (.proj (p + 2) 0)
      have hsubLen : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦
          alpha (binLen (w 0) - binLen (S w))) :=
        inCloteAlg_of_alphaLenSub (.proj (p + 2) 0) hS
      have hsubLenVal : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦ binLen (w 0) - binLen (S w)) := by
        have heq : (fun w : Fin (p + 2) → ℕ ↦ binLen (w 0) - binLen (S w)) =
            fun w ↦ binLen (alpha (binLen (w 0) - binLen (S w))) := by
          funext w; rw [binLen_alpha]
        rw [heq]; exact inCloteAlg_of_binLen hsubLen
      have hbit : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦
          bitOf (g (Fin.tail (Fin.tail w))) (binLen (w 0) - binLen (S w))) :=
        inCloteAlg_of_bitOf hg2 hsubLenVal
      have heqP : (fun w : Fin (p + 2) → ℕ ↦ P (binLen (w 0)) (Fin.tail w)) = fun w ↦
          if cosgNat (if binLen (S w) ≤ binLen (w 0) then 1 else 0) = 0
          then bitOf (g (Fin.tail (Fin.tail w))) (binLen (w 0) - binLen (S w)) else 0 := by
        funext w
        dsimp only [P, S]
        have hw1 : Fin.tail w 0 = w 1 := rfl
        rw [hw1]
        by_cases hcond : binLen (div2 (smash (k (Fin.tail (Fin.tail w))) (w 1))) ≤ binLen (w 0) <;>
          simp [hcond, cosgNat, sgNat]
      rw [heqP]
      exact inCloteAlg_of_if (inCloteAlg_of_cosg hle) hbit (.constZero (p + 2))
    have hba := inCloteAlg_bitAssemble W P hW hP (fun j v ↦ by
      dsimp [P]; split_ifs <;> [exact bitOf_le_one _ _; exact Nat.zero_le _])
    have heq : hShift =
        fun v : Fin (p + 1) → ℕ ↦ ∑ j ∈ Finset.range (binLen (W v)), P j v * 2 ^ j := by
      funext v
      dsimp only [hShift, P, W]
      have hS_len : binLen (div2 (smash (k (Fin.tail v)) (v 0))) =
          binLen (k (Fin.tail v)) * binLen (v 0) := by
        simp [div2, smash, binLen_div_two]
      have hW_len : binLen (2 ^ binLen (smash (k (Fin.tail v)) (v 0)) * s1 (g (Fin.tail v))) =
          binLen (g (Fin.tail v)) + 1 + (binLen (k (Fin.tail v)) * binLen (v 0) + 1) := by
        dsimp only [s1, smash]
        rw [mul_comm, binLen_mul_two_pow_of_pos (by omega), binLen_s1, binLen_two_pow]
      simp_rw [hS_len]
      set K := binLen (k (Fin.tail v)) * binLen (v 0)
      set G := g (Fin.tail v)
      have hrange : K + binLen G ≤ binLen (W v) := by
        dsimp only [W]; rw [hW_len]; omega
      have hsplit : Finset.range (binLen (W v)) =
          Finset.range K ∪ Finset.Ico K (K + binLen G) ∪
            Finset.Ico (K + binLen G) (binLen (W v)) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hsplit]
      have hd1 : Disjoint (Finset.range K ∪ Finset.Ico K (K + binLen G))
          (Finset.Ico (K + binLen G) (binLen (W v))) :=
        Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at ha hb; omega
      have hd2 : Disjoint (Finset.range K) (Finset.Ico K (K + binLen G)) :=
        Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega
      rw [Finset.sum_union hd1, Finset.sum_union hd2]
      have h1 : ∑ j ∈ Finset.range K,
          (if K ≤ j then bitOf G (j - K) else 0) * 2 ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' : j < K := Finset.mem_range.mp hj
        have : ¬(K ≤ j) := by omega
        simp [this]
      have h3 : ∑ j ∈ Finset.Ico (K + binLen G) (binLen (W v)),
          (if K ≤ j then bitOf G (j - K) else 0) * 2 ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hkj : K ≤ j := by omega
        have hge : binLen G ≤ j - K := by omega
        simp only [hkj, ite_true, bitOf_eq_zero_of_ge hge, zero_mul]
      have h2 : ∑ j ∈ Finset.Ico K (K + binLen G),
          (if K ≤ j then bitOf G (j - K) else 0) * 2 ^ j = 2 ^ K * G := by
        calc ∑ j ∈ Finset.Ico K (K + binLen G),
              (if K ≤ j then bitOf G (j - K) else 0) * 2 ^ j
            = ∑ u ∈ Finset.range (binLen G), bitOf G u * 2 ^ (K + u) := by
              refine Finset.sum_bij (fun j _ ↦ j - K) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
              · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
              · intro u hu; rw [Finset.mem_range] at hu
                refine ⟨K + u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j hj; rw [Finset.mem_Ico] at hj
                simp only [hj.1, ite_true, show K + (j - K) = j by omega]
          _ = 2 ^ K * ∑ u ∈ Finset.range (binLen G), bitOf G u * 2 ^ u := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [pow_add]; ring
          _ = 2 ^ K * G := by rw [sum_bitOf_mul_two_pow]
      rw [h1, h3, zero_add, add_zero, h2]
    rw [heq]
    exact hba
  let tailSum : (Fin (p + 1) → ℕ) → ℕ := fun v ↦
    ∑ u ∈ Finset.range (binLen (v 0)),
      2 ^ (binLen (k (Fin.tail v)) * (binLen (v 0) - 1 - u)) *
        h (Fin.cons (alpha u) (Fin.tail v))
  have htailSum : InCloteAlg m tailSum := by
    let P_bit : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun j v ↦
      if ∃ u < binLen (v 0),
        sgNat (if binLen (k (Fin.tail v)) * (binLen (v 0) - 1 - u) = j ∧
            h (Fin.cons (alpha u) (Fin.tail v)) = 1 then 1 else 0) = 1
      then 1 else 0
    have hP_bit : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦ P_bit (binLen (w 0)) (Fin.tail w)) := by
      let Q : ℕ → (Fin (p + 2) → ℕ) → ℕ := fun u w ↦
        let j := binLen (w 0)
        let v := Fin.tail w
        if sgNat (if 0 < k (Fin.tail v) then 1 else 0) = 1 ∧
           sgNat (if binLen (div2 (smash (k (Fin.tail v)) (alpha (binLen (v 0) - 1 - u)))) = j
             then 1 else 0) = 1 ∧
           sgNat (h (Fin.cons (alpha u) (Fin.tail v))) = 1
        then 1 else 0
      have hQ : InCloteAlg m (fun z : Fin (p + 3) → ℕ ↦ Q (binLen (z 0)) (Fin.tail z)) := by
        let lenXsub1subU : (Fin (p + 3) → ℕ) → ℕ := fun z ↦
          alpha (binLen (alpha (binLen (z 2) - 1)) - binLen (z 0))
        have hlenXsub : InCloteAlg m lenXsub1subU :=
          inCloteAlg_of_alphaLenSub
            (inCloteAlg_of_alphaLenSub (.proj (p + 3) 2) (inCloteAlg_constOne (p + 3)))
            (.proj (p + 3) 0)
        have hk3 : InCloteAlg m (fun z : Fin (p + 3) → ℕ ↦
            k (Fin.tail (Fin.tail (Fin.tail z)))) :=
          InCloteAlg.comp (gs := fun i z ↦ z i.succ.succ.succ) hk
            (fun i ↦ .proj (p + 3) i.succ.succ.succ)
        have hlenXsubVal : InCloteAlg m (fun z : Fin (p + 3) → ℕ ↦
            alpha (binLen (z 2) - 1 - binLen (z 0))) := by
          have heq : (fun z : Fin (p + 3) → ℕ ↦ alpha (binLen (z 2) - 1 - binLen (z 0))) =
              lenXsub1subU := by
            funext z; dsimp only [lenXsub1subU]; rw [binLen_alpha]
          rw [heq]; exact hlenXsub
        have hprodLen : InCloteAlg m (fun z : Fin (p + 3) → ℕ ↦
            binLen (k (Fin.tail (Fin.tail (Fin.tail z)))) *
              binLen (alpha (binLen (z 2) - 1 - binLen (z 0)))) :=
          inCloteAlg_of_lenMul hk3 hlenXsubVal
        have heq_len_eq : InCloteAlg m (fun z : Fin (p + 3) → ℕ ↦
            if binLen (div2 (smash (k (Fin.tail (Fin.tail (Fin.tail z))))
                (alpha (binLen (z 2) - 1 - binLen (z 0))))) = binLen (z 1) then 1 else 0) := by
          have heq_fn : (fun z : Fin (p + 3) → ℕ ↦
              if binLen (div2 (smash (k (Fin.tail (Fin.tail (Fin.tail z))))
                  (alpha (binLen (z 2) - 1 - binLen (z 0))))) = binLen (z 1) then 1 else 0) =
              fun z ↦ if binLen (k (Fin.tail (Fin.tail (Fin.tail z)))) *
                  binLen (alpha (binLen (z 2) - 1 - binLen (z 0))) = binLen (z 1)
                then 1 else 0 := by
            funext z; simp [div2, smash, binLen_div_two]
          rw [heq_fn]
          exact inCloteAlg_of_eqNat hprodLen (inCloteAlg_of_binLen (.proj (p + 3) 1))
        have hk_pos : InCloteAlg m (fun z : Fin (p + 3) → ℕ ↦
            sgNat (k (Fin.tail (Fin.tail (Fin.tail z))))) :=
          inCloteAlg_of_sg hk3
        have hh_val : InCloteAlg m (fun z : Fin (p + 3) → ℕ ↦
            h (Fin.cons (alpha (binLen (z 0))) (Fin.tail (Fin.tail (Fin.tail z))))) := by
          let gs : Fin (p + 1) → (Fin (p + 3) → ℕ) → ℕ :=
            Fin.cons (fun z ↦ alpha (binLen (z 0))) (fun i z ↦ z i.succ.succ.succ)
          have hgs : ∀ i, InCloteAlg m (gs i) :=
            Fin.cases (inCloteAlg_of_ones (.proj (p + 3) 0))
              (fun i ↦ .proj (p + 3) i.succ.succ.succ)
          have hc := InCloteAlg.comp (gs := gs) hh hgs
          convert hc using 1
          funext z; congr 1; funext i
          induction i using Fin.cases with | zero => rfl | succ j => rfl
        have heq_q : (fun z : Fin (p + 3) → ℕ ↦ Q (binLen (z 0)) (Fin.tail z)) = fun z ↦
            if sgNat (sgNat (k (Fin.tail (Fin.tail (Fin.tail z))))) = 1 ∧
               sgNat (if sgNat (if binLen (div2 (smash (k (Fin.tail (Fin.tail (Fin.tail z))))
                  (alpha (binLen (z 2) - 1 - binLen (z 0))))) = binLen (z 1) then 1 else 0) = 1 ∧
                  sgNat (h (Fin.cons (alpha (binLen (z 0)))
                    (Fin.tail (Fin.tail (Fin.tail z))))) = 1
                  then 1 else 0) = 1
            then 1 else 0 := by
          funext z
          dsimp only [Q]
          have h0 : Fin.tail z 0 = z 1 := rfl
          have h1 : Fin.tail (Fin.tail z) 0 = z 2 := rfl
          rw [h0, h1]
          by_cases h1c : 0 < k (Fin.tail (Fin.tail (Fin.tail z))) <;>
            by_cases h2c : binLen (div2 (smash (k (Fin.tail (Fin.tail (Fin.tail z))))
                (alpha (binLen (z 2) - 1 - binLen (z 0))))) = binLen (z 1) <;>
            by_cases h3c : 0 < h (Fin.cons (alpha (binLen (z 0)))
                (Fin.tail (Fin.tail (Fin.tail z)))) <;>
            simp [h1c, h2c, h3c, sgNat]
        rw [heq_q]
        exact inCloteAlg_of_and01 hk_pos (inCloteAlg_of_and01 heq_len_eq hh_val)
      have hex := inCloteAlg_exists_lt_binLen (fun w : Fin (p + 2) → ℕ ↦ w 1) Q
        (.proj (p + 2) 1) hQ (fun _ _ ↦ by dsimp [Q]; split_ifs <;> omega)
      have heq_p : (fun w : Fin (p + 2) → ℕ ↦ P_bit (binLen (w 0)) (Fin.tail w)) =
          fun (w : Fin (p + 2) → ℕ) ↦
            if ∃ u < binLen (w 1), sgNat (Q u w) = 1 then 1 else 0 := by
        funext w
        dsimp only [P_bit, Q]
        congr 1
        refine propext (exists_congr fun u ↦ and_congr_right fun hu ↦ ?_)
        have hw1 : Fin.tail w 0 = w 1 := rfl
        rw [hw1]
        have hdiv : binLen (div2 (smash (k (Fin.tail (Fin.tail w)))
            (alpha (binLen (w 1) - 1 - u)))) =
            binLen (k (Fin.tail (Fin.tail w))) * (binLen (w 1) - 1 - u) := by
          simp [div2, smash, binLen_div_two, binLen_alpha]
        rw [hdiv]
        have hhval := hb (Fin.cons (alpha u) (Fin.tail (Fin.tail w)))
        by_cases heq_j : binLen (k (Fin.tail (Fin.tail w))) * (binLen (w 1) - 1 - u) =
            binLen (w 0)
        · interval_cases hv : h (Fin.cons (alpha u) (Fin.tail (Fin.tail w)))
          · simp [heq_j, sgNat]
          · have hkn0 : 0 < k (Fin.tail (Fin.tail w)) :=
              Nat.pos_of_ne_zero (hk0 (alpha u) (Fin.tail (Fin.tail w)) (by rw [hv]; omega))
            simp [heq_j, hkn0, sgNat]
        · simp [heq_j, sgNat]
      rw [heq_p]
      exact hex
    have hba := inCloteAlg_bitAssemble W P_bit hW hP_bit
      (fun _ _ ↦ by dsimp [P_bit]; split_ifs <;> omega)
    have heq_tail : tailSum =
        fun v : Fin (p + 1) → ℕ ↦ ∑ j ∈ Finset.range (binLen (W v)), P_bit j v * 2 ^ j := by
      classical
      funext v
      dsimp only [tailSum, P_bit]
      by_cases hkn0 : k (Fin.tail v) = 0
      · have hzero1 : ∀ u ∈ Finset.range (binLen (v 0)),
            h (Fin.cons (alpha u) (Fin.tail v)) = 0 := by
          intro u _
          by_contra hne
          exact hk0 (alpha u) (Fin.tail v) hne hkn0
        have hsum1 : ∑ u ∈ Finset.range (binLen (v 0)),
            2 ^ (binLen (k (Fin.tail v)) * (binLen (v 0) - 1 - u)) *
              h (Fin.cons (alpha u) (Fin.tail v)) = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by rw [hzero1 u hu, mul_zero]
        have hsum2 : ∑ j ∈ Finset.range (binLen (W v)),
            (if ∃ u < binLen (v 0),
              sgNat (if binLen (k (Fin.tail v)) * (binLen (v 0) - 1 - u) = j ∧
                h (Fin.cons (alpha u) (Fin.tail v)) = 1 then 1 else 0) = 1
              then 1 else 0) * 2 ^ j = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hno : ¬∃ u < binLen (v 0),
              sgNat (if binLen (k (Fin.tail v)) * (binLen (v 0) - 1 - u) = j ∧
                h (Fin.cons (alpha u) (Fin.tail v)) = 1 then 1 else 0) = 1 := by
            rintro ⟨u, hu, hsg⟩
            rw [hzero1 u (Finset.mem_range.mpr hu)] at hsg
            simp [sgNat] at hsg
          simp [hno]
        rw [hsum1, hsum2]
      · have hklen : 0 < binLen (k (Fin.tail v)) := binLen_pos_iff.mpr (Nat.pos_of_ne_zero hkn0)
        have hW_ge : binLen (k (Fin.tail v)) * binLen (v 0) < binLen (W v) := by
          dsimp only [W, s1, smash]
          conv_rhs => rw [mul_comm, binLen_mul_two_pow_of_pos (by omega), binLen_s1, binLen_two_pow]
          omega
        let jOf : ℕ → ℕ := fun u ↦ binLen (k (Fin.tail v)) * (binLen (v 0) - 1 - u)
        have hjOf_lt : ∀ u ∈ Finset.range (binLen (v 0)),
            jOf u ∈ Finset.range (binLen (W v)) := by
          intro u hu
          have hum : u < binLen (v 0) := Finset.mem_range.mp hu
          rw [Finset.mem_range]
          dsimp only [jOf]
          have hle1 : binLen (v 0) - 1 - u < binLen (v 0) := by omega
          have hle2 : binLen (k (Fin.tail v)) * (binLen (v 0) - 1 - u) ≤
              binLen (k (Fin.tail v)) * binLen (v 0) :=
            Nat.mul_le_mul_left _ (le_of_lt hle1)
          omega
        have hjOf_inj : ∀ u₁ ∈ Finset.range (binLen (v 0)), ∀ u₂ ∈ Finset.range (binLen (v 0)),
            jOf u₁ = jOf u₂ → u₁ = u₂ := by
          intro u₁ hu₁ u₂ hu₂ heq
          have h1 : u₁ < binLen (v 0) := Finset.mem_range.mp hu₁
          have h2 : u₂ < binLen (v 0) := Finset.mem_range.mp hu₂
          dsimp only [jOf] at heq
          have hsub : binLen (v 0) - 1 - u₁ = binLen (v 0) - 1 - u₂ :=
            Nat.eq_of_mul_eq_mul_left hklen heq
          omega
        have hp_iff : ∀ j ∈ Finset.range (binLen (W v)),
            (if ∃ u < binLen (v 0),
              sgNat (if binLen (k (Fin.tail v)) * (binLen (v 0) - 1 - u) = j ∧
                h (Fin.cons (alpha u) (Fin.tail v)) = 1 then 1 else 0) = 1
              then 1 else 0) =
            if ∃ u ∈ Finset.range (binLen (v 0)), jOf u = j ∧
              h (Fin.cons (alpha u) (Fin.tail v)) = 1 then 1 else 0 := by
          intro j _
          congr 1
          refine propext (exists_congr fun u ↦ ?_)
          simp only [Finset.mem_range, jOf]
          constructor
          · rintro ⟨hu, hsg⟩
            refine ⟨hu, ?_⟩
            by_contra hnot
            simp [hnot, sgNat] at hsg
          · rintro ⟨hu, heq, hh1⟩
            exact ⟨hu, by simp [heq, hh1, sgNat]⟩
        have hLHS_eq : ∑ j ∈ Finset.range (binLen (W v)),
            (if ∃ u < binLen (v 0),
              sgNat (if binLen (k (Fin.tail v)) * (binLen (v 0) - 1 - u) = j ∧
                h (Fin.cons (alpha u) (Fin.tail v)) = 1 then 1 else 0) = 1
              then 1 else 0) * 2 ^ j =
            ∑ j ∈ Finset.range (binLen (W v)),
              (if ∃ u ∈ Finset.range (binLen (v 0)), jOf u = j ∧
                h (Fin.cons (alpha u) (Fin.tail v)) = 1 then 1 else 0) * 2 ^ j :=
          Finset.sum_congr rfl fun j hj ↦ by congr 1; exact hp_iff j hj
        rw [hLHS_eq]
        have hLHS_filter : ∑ j ∈ Finset.range (binLen (W v)),
            (if ∃ u ∈ Finset.range (binLen (v 0)), jOf u = j ∧
              h (Fin.cons (alpha u) (Fin.tail v)) = 1 then 1 else 0) * 2 ^ j =
            ∑ j ∈ (Finset.range (binLen (v 0))).image jOf,
              (if ∃ u ∈ Finset.range (binLen (v 0)), jOf u = j ∧
                h (Fin.cons (alpha u) (Fin.tail v)) = 1 then 1 else 0) * 2 ^ j := by
          symm
          refine Finset.sum_subset (Finset.image_subset_iff.mpr hjOf_lt) ?_
          intro j _ hj_not
          have hno : ¬∃ u ∈ Finset.range (binLen (v 0)), jOf u = j ∧
              h (Fin.cons (alpha u) (Fin.tail v)) = 1 := by
            rintro ⟨u, hu, heq, _⟩
            exact hj_not (Finset.mem_image.mpr ⟨u, hu, heq⟩)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno, zero_mul]
        rw [hLHS_filter, Finset.sum_image hjOf_inj]
        symm
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hbh := hb (Fin.cons (alpha u) (Fin.tail v))
        interval_cases hv : h (Fin.cons (alpha u) (Fin.tail v))
        · have hno : ¬∃ u' ∈ Finset.range (binLen (v 0)), jOf u' = jOf u ∧
              h (Fin.cons (alpha u') (Fin.tail v)) = 1 := by
            rintro ⟨u', hu', heq, hh1⟩
            have := hjOf_inj u' hu' u hu heq
            subst this
            omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno, zero_mul, mul_zero]
        · have hyes : ∃ u' ∈ Finset.range (binLen (v 0)), jOf u' = jOf u ∧
              h (Fin.cons (alpha u') (Fin.tail v)) = 1 :=
            ⟨u, hu, rfl, hv⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hyes h, one_mul, mul_one]
    rw [heq_tail]
    exact hba
  have heq : lengthODE2 g k h = fun v ↦ hShift v + tailSum v := by
    funext v
    rw [← Fin.cons_self_tail v, lengthODE2_eq_sum]
    simp only [Fin.tail_cons, Fin.cons_zero, hShift, tailSum]
  rw [heq]
  exact inCloteAlg_of_add hhShift htailSum

theorem inCloteAlg_of_inACDL {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDL f) :
    InCloteAlg m f := by
  induction hf with
  | constZero p => exact .constZero p
  | constOne p => exact inCloteAlg_constOne p
  | proj p i => exact .proj p i
  | binLen => exact .binLen
  | add => exact inCloteAlg_add
  | sub => exact inCloteAlg_sub
  | div2 => exact inCloteAlg_div2
  | sg => exact inCloteAlg_sgNat
  | mul hm => cases hm
  | smash hs => rcases hs with h | h <;> cases h
  | extraFn h => exact False.elim h
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | ode1 hm => cases hm
  | ode2 _ _ _ _ hh hk ihg ihk ihh => exact inCloteAlg_lengthODE2 ihg ihk ihh hh hk
  | ode2Star hm => cases hm
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact inCloteAlg_lengthODE3 ihg

/-- `ACDL ⊆ A₀` (Section 3.2). -/
theorem inA0_of_inACDL {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDL f) : InA0 f :=
  inCloteAlg_of_inACDL hf

/-- Unconditional equivalence `A₀ = ACDL` (Section 3.2). -/
theorem inA0_iff_inACDL {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InA0 f ↔ InACDL f :=
  ⟨inACDL_of_inA0, inA0_of_inACDL⟩

/-- Unconditional equivalence `A₀ = ACDL₁` (Corollary 19 algebra side). -/
theorem inA0_iff_inACDL1 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InA0 f ↔ InACDL1 f :=
  ⟨inACDL1_of_inA0, fun h ↦ inA0_of_inACDL (inACDL_of_inACDL1 h)⟩

theorem inACDL_iff_inACDL1 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InACDL f ↔ InACDL1 f :=
  (inA0_iff_inACDL f).symm.trans (inA0_iff_inACDL1 f)

/-- `TCDL ⊆ TC₀` (Section 3.3). -/
theorem inTC0_of_inTCDL {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InTCDL f) : InTC0 f := by
  induction hf with
  | constZero p => exact .constZero p
  | constOne p => exact inCloteAlg_constOne p
  | proj p i => exact .proj p i
  | binLen => exact .binLen
  | add => exact inCloteAlg_add
  | sub => exact inCloteAlg_sub
  | div2 => exact inCloteAlg_div2
  | sg => exact inCloteAlg_sgNat
  | mul _ => exact .mul rfl
  | smash hs => rcases hs with h | h <;> cases h
  | extraFn h => exact False.elim h
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | ode1 hm => cases hm
  | ode2 _ _ _ _ hh hk ihg ihk ihh => exact inCloteAlg_lengthODE2 ihg ihk ihh hh hk
  | ode2Star hm => cases hm
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact inCloteAlg_lengthODE3 ihg

/-- Unconditional equivalence `TC₀ = TCDL` (Section 3.3). -/
theorem inTC0_iff_inTCDL {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InTC0 f ↔ InTCDL f :=
  ⟨inTCDL_of_inTC0, inTC0_of_inTCDL⟩

end CloteSimulations

end Papers.lipics_mfcs_2024_10
