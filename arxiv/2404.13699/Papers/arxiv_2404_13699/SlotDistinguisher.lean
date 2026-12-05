module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.SVSIConstruction
import Papers.arxiv_2404_13699.QuantumGadgets
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slot Distinguisher for the EFI-to-SV-SI-OWSG Hybrid Reduction

This module constructs the non-uniform QPT slot distinguisher used in the hybrid proof of
computational non-invertibility for `svsiCore` (`EFIToIVOWSG.lean`, Lemma 3,
`lem:efi-to-sv-si-owsg`).

## Main results

* `Papers.arxiv_2404_13699.exists_distinguisher_for_slot`
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Crypto Cslib.Quantum Finset Filter Turing.MultiTapeTM
open scoped BigOperators NNReal ComplexOrder

section SlotDist

private abbrev sdL (t m : ℕ → ℕ) (n : ℕ) : ℕ := t n * (n * m n)
private abbrev sdGAncOff (E : EFIPair) (n : ℕ) : ℕ := E.stateWires n + 1
private abbrev sdInOff (E : EFIPair) (t m : ℕ → ℕ) (n : ℕ) : ℕ :=
  E.stateWires n + 1 + sdL t m n * E.ancWires n
private abbrev sdEqAncOff (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id) (n : ℕ) : ℕ :=
  sdInOff E t m n + A.totalWires n
private abbrev sdOutQ (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id) (n : ℕ) : ℕ :=
  sdEqAncOff E t m A n + n
private abbrev sdDAdv (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id) (n : ℕ) : ℕ :=
  (1 + sdL t m n * E.ancWires n) + (sdL t m n * E.stateWires n + A.adviceWires n)
private abbrev sdDAnc
    (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id) (n : ℕ) : ℕ :=
  A.ancWires n + n + 1

private lemma sd_htot (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id) (n : ℕ) :
    E.stateWires n + (sdDAdv E t m A n + sdDAnc E t m A n) = sdOutQ E t m A n + 1 := by
  have hLs : sdL t m n * E.stateWires n = t n * (n * m n * E.stateWires n) := Nat.mul_assoc _ _ _
  dsimp only [sdDAdv, sdDAnc, sdOutQ, sdEqAncOff, sdInOff, sdL] at hLs ⊢
  rw [NonUniformQPTAdversary.totalWires_eq]
  omega

private abbrev sdAdvEquiv (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id) (n : ℕ) :
    (Fin (sdDAdv E t m A n) → Bool) ≃
      ((Fin 1 → Bool) × (Fin (sdL t m n) → Fin (E.ancWires n) → Bool)) ×
      ((Fin (sdL t m n) → Fin (E.stateWires n) → Bool) × (Fin (A.adviceWires n) → Bool)) :=
  (splitBitsEquiv (1 + sdL t m n * E.ancWires n)
      (sdL t m n * E.stateWires n + A.adviceWires n)).trans
    (Equiv.prodCongr
      ((splitBitsEquiv 1 (sdL t m n * E.ancWires n)).trans
        (Equiv.prodCongr (Equiv.refl _) (tensorBitsEquiv (E.ancWires n) (sdL t m n))))
      ((splitBitsEquiv (sdL t m n * E.stateWires n) (A.adviceWires n)).trans
        (Equiv.prodCongr (tensorBitsEquiv (E.stateWires n) (sdL t m n)) (Equiv.refl _))))

private noncomputable def sdAdvice (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id)
    (l₀ : ∀ n, 0 < t n * (n * m n) → Fin (t n * (n * m n)))
    (β : ∀ n, Fin (t n * (n * m n)) → Bool) (n : ℕ) : Qubits (sdDAdv E t m A n) :=
  if hL : 0 < sdL t m n then
    let lIdx := l₀ n hL
    WithLp.toLp 2 fun q =>
      let p := sdAdvEquiv E t m A n q
      if p.1.1 = (fun _ => false) ∧ p.1.2 lIdx = (fun _ => false) ∧
          p.2.1 lIdx = (fun _ => false) then
        (∏ u ∈ Finset.univ.erase lIdx,
          (E.pureVec (β n u) n).ofLp
            ((splitBitsEquiv (E.stateWires n) (E.ancWires n)).symm (p.2.1 u, p.1.2 u))) *
        (A.advice n).ofLp p.2.2
      else 0
  else ket fun _ => false

private def sdGates (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id)
    (l₀ : ∀ n, 0 < t n * (n * m n) → Fin (t n * (n * m n)))
    (k₀ : ∀ n, Fin n → Bool) (n : ℕ) : List QGateCode :=
  if hL : 0 < sdL t m n then
    swapLayer 0 (sdInOff E t m n + (l₀ n hL).1 * E.stateWires n) (E.stateWires n) ++
      (A.gates n).map (QGateCode.mapWires fun w => sdInOff E t m n + w) ++
      eqCheckCircuit (sdInOff E t m n) (sdEqAncOff E t m A n) (sdOutQ E t m A n)
        (List.ofFn (k₀ n)) ++
      swapLayer 0 (sdOutQ E t m A n) 1
  else []

private lemma norm_sdAdvice (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id)
    (l₀ : ∀ n, 0 < t n * (n * m n) → Fin (t n * (n * m n)))
    (β : ∀ n, Fin (t n * (n * m n)) → Bool) (n : ℕ) :
    ‖sdAdvice E t m A l₀ β n‖ = 1 := by
  let L := sdL t m
  let s := E.stateWires
  let a := E.ancWires
  let dAdv := sdDAdv E t m A
  let advEquiv := sdAdvEquiv E t m A
  dsimp only [sdAdvice]
  change ‖if hL : 0 < L n then
      let lIdx := l₀ n hL
      WithLp.toLp 2 fun q =>
        let p := advEquiv n q
        if p.1.1 = (fun _ => false) ∧ p.1.2 lIdx = (fun _ => false) ∧
            p.2.1 lIdx = (fun _ => false) then
          (∏ u ∈ Finset.univ.erase lIdx,
            (E.pureVec (β n u) n).ofLp ((splitBitsEquiv (s n) (a n)).symm (p.2.1 u, p.1.2 u))) *
          (A.advice n).ofLp p.2.2
        else 0
    else ket fun _ => false‖ = 1
  split_ifs with hL
  · let lIdx := l₀ n hL
    have hsq : ‖(WithLp.toLp 2 fun q =>
        let p := advEquiv n q
        if p.1.1 = (fun _ => false) ∧ p.1.2 lIdx = (fun _ => false) ∧
            p.2.1 lIdx = (fun _ => false) then
          (∏ u ∈ Finset.univ.erase lIdx,
            (E.pureVec (β n u) n).ofLp ((splitBitsEquiv (s n) (a n)).symm (p.2.1 u, p.1.2 u))) *
          (A.advice n).ofLp p.2.2
        else 0 : Qubits (dAdv n))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← (advEquiv n).symm.sum_comp]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => false)
        (fun b0 _ hb0 => Finset.sum_eq_zero fun fa _ => Finset.sum_eq_zero fun xs _ =>
          Finset.sum_eq_zero fun adv _ => by simp [hb0])
        (fun h => (h (Finset.mem_univ _)).elim)]
      -- Separate `fa` and `xs` into product over `Fin (L n)` of `(x_u, a_u)` pairs
      let ePair : ((Fin (L n) → Fin (a n) → Bool) × (Fin (L n) → Fin (s n) → Bool)) ≃
          (Fin (L n) → Fin (s n + a n) → Bool) :=
        { toFun := fun p u => (splitBitsEquiv (s n) (a n)).symm (p.2 u, p.1 u)
          invFun := fun g =>
            (fun u => (splitBitsEquiv (s n) (a n) (g u)).2,
             fun u => (splitBitsEquiv (s n) (a n) (g u)).1)
          left_inv := fun p => by ext u j <;> simp
          right_inv := fun g => by funext u; simp }
      have hstep :
          (∑ fa : Fin (L n) → Fin (a n) → Bool, ∑ xs : Fin (L n) → Fin (s n) → Bool,
            ∑ adv : Fin (A.adviceWires n) → Bool,
              ‖if (fun _ : Fin 1 => false) = (fun _ => false) ∧
                  fa lIdx = (fun _ => false) ∧ xs lIdx = (fun _ => false) then
                (∏ u ∈ Finset.univ.erase lIdx,
                  (E.pureVec (β n u) n).ofLp ((splitBitsEquiv (s n) (a n)).symm (xs u, fa u))) *
                (A.advice n).ofLp adv
              else 0‖ ^ 2) =
          ∑ g : Fin (L n) → Fin (s n + a n) → Bool,
            if g lIdx = (fun _ => false) then
              ∏ u ∈ Finset.univ.erase lIdx, ‖(E.pureVec (β n u) n).ofLp (g u)‖ ^ 2
            else 0 := by
        rw [← Fintype.sum_prod_type', ← ePair.symm.sum_comp]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hcond_iff :
            ((ePair.symm g).1 lIdx = (fun _ => false) ∧ (ePair.symm g).2 lIdx = (fun _ => false)) ↔
              g lIdx = (fun _ => false) := by
          constructor
          · rintro ⟨h1, h2⟩
            change (splitBitsEquiv (s n) (a n) (g lIdx)).2 = fun _ => false at h1
            change (splitBitsEquiv (s n) (a n) (g lIdx)).1 = fun _ => false at h2
            have hinv := (splitBitsEquiv (s n) (a n)).symm_apply_apply (g lIdx)
            have hp : splitBitsEquiv (s n) (a n) (g lIdx) =
                (fun _ => false, fun _ => false) := Prod.ext h2 h1
            rw [← hinv, hp]; funext i
            refine Fin.addCases (fun j => by rw [splitBitsEquiv_symm_castAdd])
              (fun j => by rw [splitBitsEquiv_symm_natAdd]) i
          · intro h
            change (splitBitsEquiv (s n) (a n) (g lIdx)).2 = (fun _ => false) ∧
              (splitBitsEquiv (s n) (a n) (g lIdx)).1 = (fun _ => false)
            rw [h]
            exact ⟨funext fun i => by rw [splitBitsEquiv_snd],
              funext fun i => by rw [splitBitsEquiv_fst]⟩
        by_cases hg : g lIdx = (fun _ => false)
        · have hpair : (fun _ : Fin 1 => false) = (fun _ => false) ∧
              (ePair.symm g).1 lIdx = (fun _ => false) ∧
              (ePair.symm g).2 lIdx = (fun _ => false) := ⟨rfl, hcond_iff.mpr hg⟩
          rw [ite_eq_left hg]
          have hite_sum :
              (∑ adv : Fin (A.adviceWires n) → Bool,
                ‖if (fun _ : Fin 1 => false) = (fun _ => false) ∧
                    (ePair.symm g).1 lIdx = (fun _ => false) ∧
                    (ePair.symm g).2 lIdx = (fun _ => false) then
                  (∏ u ∈ Finset.univ.erase lIdx,
                    (E.pureVec (β n u) n).ofLp
                      ((splitBitsEquiv (s n) (a n)).symm
                        ((ePair.symm g).2 u, (ePair.symm g).1 u))) *
                  (A.advice n).ofLp adv
                else 0‖ ^ 2) =
              ∑ adv : Fin (A.adviceWires n) → Bool,
                ‖(∏ u ∈ Finset.univ.erase lIdx,
                  (E.pureVec (β n u) n).ofLp
                    ((splitBitsEquiv (s n) (a n)).symm ((ePair.symm g).2 u, (ePair.symm g).1 u))) *
                  (A.advice n).ofLp adv‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => by rw [ite_eq_left hpair]
          rw [hite_sum]
          simp_rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
          rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, A.norm_advice n, one_pow, mul_one]
          refine Finset.prod_congr rfl fun u _ => ?_
          change ‖(E.pureVec (β n u) n).ofLp
            ((splitBitsEquiv (s n) (a n)).symm
              ((splitBitsEquiv (s n) (a n) (g u)).1, (splitBitsEquiv (s n) (a n) (g u)).2))‖ ^ 2 = _
          rw [Prod.mk.eta, Equiv.symm_apply_apply]
        · have hneg : ¬((fun _ : Fin 1 => false) = (fun _ => false) ∧
              (ePair.symm g).1 lIdx = (fun _ => false) ∧
              (ePair.symm g).2 lIdx = (fun _ => false)) := fun h => hg (hcond_iff.mp h.2)
          rw [ite_eq_right hg]
          exact Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hneg]; simp
      rw [hstep]
      have hprod :
          (∑ g : Fin (L n) → Fin (s n + a n) → Bool,
            if g lIdx = (fun _ => false) then
              ∏ u ∈ Finset.univ.erase lIdx, ‖(E.pureVec (β n u) n).ofLp (g u)‖ ^ 2
            else 0) =
          ∏ u : Fin (L n),
            ∑ v : Fin (s n + a n) → Bool,
              if u = lIdx then (if v = fun _ => false then (1 : ℝ) else 0)
              else ‖(E.pureVec (β n u) n).ofLp v‖ ^ 2 := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ lIdx)]
        simp only [↓reduceIte]
        by_cases hg : g lIdx = fun _ => false
        · simp only [hg, ↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
        · simp [hg]
      rw [hprod]
      refine Finset.prod_eq_one fun u _ => ?_
      split_ifs
      · simp
      · rw [← EuclideanSpace.norm_sq_eq, E.norm_pureVec, one_pow]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun q =>
        let p := advEquiv n q
        if p.1.1 = (fun _ => false) ∧ p.1.2 lIdx = (fun _ => false) ∧
            p.2.1 lIdx = (fun _ => false) then
          (∏ u ∈ Finset.univ.erase lIdx,
            (E.pureVec (β n u) n).ofLp ((splitBitsEquiv (s n) (a n)).symm (p.2.1 u, p.1.2 u))) *
          (A.advice n).ofLp p.2.2
        else 0 : Qubits (dAdv n))]
  · exact norm_ket _

private noncomputable abbrev slotDistinguisher (E : EFIPair) (t m : ℕ → ℕ)
    (ht : PolynomiallyBounded t) (hm : PolynomiallyBounded m)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id)
    (l₀ : ∀ n, 0 < t n * (n * m n) → Fin (t n * (n * m n)))
    (β : ∀ n, Fin (t n * (n * m n)) → Bool)
    (k₀ : ∀ n, Fin n → Bool) : NonUniformQPTDistinguisher E.stateWires where
  adviceWires := sdDAdv E t m A
  ancWires := sdDAnc E t m A
  gates := sdGates E t m A l₀ k₀
  advice := sdAdvice E t m A l₀ β
  norm_advice := norm_sdAdvice E t m A l₀ β
  adviceWires_poly := by
    have hL_poly : PolynomiallyBounded (sdL t m) := ht.mul (PolynomiallyBounded.id.mul hm)
    have hs_poly : PolynomiallyBounded E.stateWires := E.stateWires_poly.polynomiallyBounded
    have ha_poly : PolynomiallyBounded E.ancWires := E.ancWires_poly.polynomiallyBounded
    exact ((PolynomiallyBounded.const 1).add (hL_poly.mul ha_poly)).add
      ((hL_poly.mul hs_poly).add A.adviceWires_poly)
  ancWires_poly := (A.ancWires_poly.add PolynomiallyBounded.id).add (PolynomiallyBounded.const 1)
  gates_poly := by
    have hs_poly : PolynomiallyBounded E.stateWires := E.stateWires_poly.polynomiallyBounded
    have hb : PolynomiallyBounded
        (fun n => 3 * E.stateWires n + (A.gates n).length + (4 * n + 1) + 3) :=
      ((((PolynomiallyBounded.const 3).mul hs_poly).add A.gates_poly).add
        (((PolynomiallyBounded.const 4).mul PolynomiallyBounded.id).add
          (PolynomiallyBounded.const 1))).add (PolynomiallyBounded.const 3)
    exact hb.mono (Filter.Eventually.of_forall fun n => by
      dsimp only [sdGates]
      split_ifs with hL
      · simp only [List.length_append, List.length_map, length_swapLayer]
        have heq_le := length_eqCheckCircuit_le (sdInOff E t m n) (sdEqAncOff E t m A n)
          (sdOutQ E t m A n) (List.ofFn (k₀ n))
        simp only [List.length_ofFn] at heq_le
        omega
      · simp)
  wellFormed := fun n g hg => by
    rw [sd_htot E t m A n]
    dsimp only [sdGates] at hg
    split_ifs at hg with hL
    · simp only [List.mem_append] at hg
      have hl_lt := (l₀ n hL).2
      have hLs_eq : sdL t m n * E.stateWires n = t n * (n * m n * E.stateWires n) :=
        Nat.mul_assoc _ _ _
      have htotA : A.totalWires n =
          t n * (n * m n * E.stateWires n) + (A.adviceWires n + A.ancWires n) := rfl
      rcases hg with ((hg | hg) | hg) | hg
      · have : ((l₀ n hL).1 + 1) * E.stateWires n ≤ sdL t m n * E.stateWires n :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hl_lt)
        exact wellFormed_swapLayer (by dsimp only [sdInOff, sdOutQ, sdEqAncOff]; omega)
          (by dsimp only [sdOutQ, sdEqAncOff]; nlinarith)
          (Or.inl (by dsimp only [sdInOff]; omega)) g hg
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact QGateCode.wellFormed_mapWires
          (fun w hw => by dsimp only [sdOutQ, sdEqAncOff]; omega)
          (fun _ _ _ _ heq => by omega) (A.wellFormed n g' hg')
      · have hout_le : n ≤ A.totalWires n := A.out_le n
        refine wellFormed_eqCheckCircuit (List.ofFn (k₀ n)) ?_ ?_ ?_ ?_ ?_ ?_ g hg <;>
          simp only [List.length_ofFn, sdOutQ, sdEqAncOff, sdInOff] <;> omega
      · exact wellFormed_swapLayer (by dsimp only [sdOutQ, sdEqAncOff, sdInOff]; omega)
          (by omega) (Or.inl (by dsimp only [sdOutQ, sdEqAncOff, sdInOff]; omega)) g hg
    · simp at hg
  totalWires_pos := fun n => by rw [sd_htot E t m A n]; omega

private abbrev sdAEmb (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id) (n : ℕ) :
    Fin (A.totalWires n) ↪ Fin (E.stateWires n + (sdDAdv E t m A n + sdDAnc E t m A n)) where
  toFun w := ⟨sdInOff E t m n + w.1, by
    rw [sd_htot E t m A n]; dsimp only [sdOutQ, sdEqAncOff]; omega⟩
  inj' w₁ w₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private abbrev sdBgState (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id) (n : ℕ)
    (fAnc : Fin (sdL t m n) → Fin (E.ancWires n) → Bool) :
    Fin (E.stateWires n + (sdDAdv E t m A n + sdDAnc E t m A n)) → Bool := fun r =>
  if h3 : sdGAncOff E n ≤ r.1 ∧ r.1 < sdGAncOff E n + sdL t m n * E.ancWires n then
    fAnc ⟨(r.1 - sdGAncOff E n) / E.ancWires n, by
      have hapos : 0 < E.ancWires n := by
        by_contra h0; push Not at h0; have : E.ancWires n = 0 := by omega
        rw [this, mul_zero] at h3; omega
      exact (Nat.div_lt_iff_lt_mul hapos).mpr (by omega)⟩
      ⟨(r.1 - sdGAncOff E n) % E.ancWires n, by
        have hapos : 0 < E.ancWires n := by
          by_contra h0; push Not at h0; have : E.ancWires n = 0 := by omega
          rw [this, mul_zero] at h3; omega
        exact Nat.mod_lt _ hapos⟩
  else false

private noncomputable def sdSlice (E : EFIPair) (b : Bool) (n : ℕ)
    (rAnc : Fin (E.ancWires n) → Bool) : Qubits (E.stateWires n) :=
  WithLp.toLp 2 fun x =>
    (E.pureVec b n).ofLp ((splitBitsEquiv (E.stateWires n) (E.ancWires n)).symm (x, rAnc))

private noncomputable def sdAState (E : EFIPair) (t m : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id)
    (l₀ : ∀ n, 0 < t n * (n * m n) → Fin (t n * (n * m n)))
    (β : ∀ n, Fin (t n * (n * m n)) → Bool)
    (n : ℕ) (hL : 0 < t n * (n * m n)) (b : Bool)
    (fAnc : Fin (sdL t m n) → Fin (E.ancWires n) → Bool)
    (rAnc : Fin (E.ancWires n) → Bool) : Qubits (A.totalWires n) :=
  WithLp.toLp 2 fun w =>
    let lIdx := l₀ n hL
    let p := splitBitsEquiv (t n * (n * m n * E.stateWires n)) (A.adviceWires n + A.ancWires n) w
    let xIn := flatSlotsEquiv (t n) n (m n) (E.stateWires n) p.1
    (sdSlice E b n rAnc).ofLp (xIn lIdx) *
      (∏ u ∈ Finset.univ.erase lIdx,
        (E.pureVec (β n u) n).ofLp
          ((splitBitsEquiv (E.stateWires n) (E.ancWires n)).symm (xIn u, fAnc u))) *
      (A.auxState n).ofLp p.2

private lemma slotDist_eval_WSwap (E : EFIPair) (t m : ℕ → ℕ)
    (ht : PolynomiallyBounded t) (hm : PolynomiallyBounded m)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id)
    (l₀ : ∀ n, 0 < t n * (n * m n) → Fin (t n * (n * m n)))
    (β : ∀ n, Fin (t n * (n * m n)) → Bool)
    (k₀ : ∀ n, Fin n → Bool) (n : ℕ) (hL : 0 < t n * (n * m n)) (b : Bool)
    (rAnc : Fin (E.ancWires n) → Bool) :
    let D := slotDistinguisher E t m ht hm A l₀ β k₀
    let N := D.totalWires n
    let lIdx := l₀ n hL
    let WSwap := swapLayer 0 (sdInOff E t m n + lIdx.1 * E.stateWires n) (E.stateWires n)
    let inVec : Qubits N := WithLp.toLp 2
      ((reindexMatrix (splitBitsEquiv (E.stateWires n) (D.adviceWires n + D.ancWires n)).symm *
        appendPureIsometry (D.auxState n)) *ᵥ (sdSlice E b n rAnc).ofLp)
    let A_emb : Fin (A.totalWires n) ↪ Fin N := sdAEmb E t m A n
    let bgState : (Fin (sdL t m n) → Fin (E.ancWires n) → Bool) → Fin N → Bool :=
      sdBgState E t m A n
    QGateCode.eval N WSwap inVec =
      ∑ fAnc : Fin (sdL t m n) → Fin (E.ancWires n) → Bool,
        if fAnc lIdx = fun _ => false then
          ∑ w : Fin (A.totalWires n) → Bool,
            (sdAState E t m A l₀ β n hL b fAnc rAnc).ofLp w •
              ket (glue A_emb w (bgState fAnc))
        else 0 := by
  intro D N lIdx WSwap inVec A_emb bgState
  let L : ℕ → ℕ := fun n => t n * (n * m n)
  let s : ℕ → ℕ := E.stateWires
  let a : ℕ → ℕ := E.ancWires
  let gAncOff : ℕ → ℕ := fun n => s n + 1
  let inOff : ℕ → ℕ := fun n => s n + 1 + L n * a n
  let eqAncOff : ℕ → ℕ := fun n => inOff n + A.totalWires n
  let outQ : ℕ → ℕ := fun n => eqAncOff n + n
  let dAdv : ℕ → ℕ := fun n => (1 + L n * a n) + (L n * s n + A.adviceWires n)
  let dAnc : ℕ → ℕ := fun n => A.ancWires n + n + 1
  let advEquiv := sdAdvEquiv E t m A
  let mkAdvice := sdAdvice E t m A l₀ β
  let slice := sdSlice E b n
  let A_state := sdAState E t m A l₀ β n hL b
  have hN : N = outQ n + 1 := sd_htot E t m A n
  have hLs_eq : L n * s n = t n * (n * m n * s n) := Nat.mul_assoc _ _ _
  have htotA : A.totalWires n = t n * (n * m n * s n) + (A.adviceWires n + A.ancWires n) := rfl
  have hA_val (w : Fin (A.totalWires n)) : (A_emb w).1 = inOff n + w.1 := rfl
  -- Unitary involution `WSwap` swaps `[0, s)` and `[inOff + lIdx * s, inOff + (lIdx + 1) * s)`
  have hl_s : (lIdx.1 + 1) * s n ≤ L n * s n :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt lIdx.2)
  have h0_le : 0 + s n ≤ N := by rw [hN]; dsimp only [inOff, outQ, eqAncOff]; omega
  have hsw_le : inOff n + lIdx.1 * s n + s n ≤ N := by
    rw [hN]; dsimp only [outQ, eqAncOff]; nlinarith [htotA, hLs_eq, hl_s]
  have hswap_self (X : Fin N → Bool) :
      QGateCode.eval N WSwap (ket X) =
        ket (glue (blockEmb 0 h0_le)
          (fun j => X (blockEmb (inOff n + lIdx.1 * s n) hsw_le j))
          (glue (blockEmb (inOff n + lIdx.1 * s n) hsw_le)
            (fun j => X (blockEmb 0 h0_le j))
            X)) :=
    eval_swapLayer_ket h0_le hsw_le (Or.inl (by dsimp only [inOff]; omega)) X
  let sw (X : Fin N → Bool) : Fin N → Bool :=
    glue (blockEmb 0 h0_le)
      (fun j => X (blockEmb (inOff n + lIdx.1 * s n) hsw_le j))
      (glue (blockEmb (inOff n + lIdx.1 * s n) hsw_le)
        (fun j => X (blockEmb 0 h0_le j)) X)
  have hsw_invol (X : Fin N → Bool) : sw (sw X) = X := by
    funext r
    dsimp only [sw]
    simp only [glue_blockEmb_apply]
    by_cases h1 : 0 ≤ r.1 ∧ r.1 < 0 + s n
    · have h2 : ¬(inOff n + lIdx.1 * s n ≤ r.1 ∧ r.1 < inOff n + lIdx.1 * s n + s n) := by
        dsimp only [inOff]; omega
      rw [dite_eq_left h1, dite_eq_right (by rw [blockEmb_apply_val]; dsimp only [inOff]; omega),
        dite_eq_left (by rw [blockEmb_apply_val]; omega)]
      congr 1; apply Fin.ext; simp only [blockEmb_apply_val]; omega
    · by_cases h2 : inOff n + lIdx.1 * s n ≤ r.1 ∧ r.1 < inOff n + lIdx.1 * s n + s n
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left (by rw [blockEmb_apply_val]; omega)]
        congr 1; apply Fin.ext; simp only [blockEmb_apply_val]; omega
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
  have hsw_apply (r : Fin N → Bool) :
      (QGateCode.eval N WSwap inVec).ofLp r = inVec.ofLp (sw r) := by
    have hexp : inVec = ∑ X : Fin N → Bool, inVec.ofLp X • ket X := by
      ext Y; simp [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, ket_apply]
    conv_lhs => rw [hexp, QGateCode.eval_eq_unitaryEquiv, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [map_smul, ← QGateCode.eval_eq_unitaryEquiv, hswap_self]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    have hsw_eq (X : Fin N → Bool) :
        (glue (blockEmb 0 h0_le) (fun j => X (blockEmb (inOff n + lIdx.1 * s n) hsw_le j))
          (glue (blockEmb (inOff n + lIdx.1 * s n) hsw_le)
            (fun j => X (blockEmb 0 h0_le j)) X)) = sw X := rfl
    simp_rw [hsw_eq]
    rw [Finset.sum_eq_single (sw r)
      (fun X _ hX => ite_eq_right fun h => hX (by rw [← hsw_invol X, ← h]))
      (fun h => (h (Finset.mem_univ _)).elim)]
    rw [hsw_invol, ite_eq_left rfl]
  have hinVec_apply (Y : Fin N → Bool) :
      inVec.ofLp Y =
        (slice rAnc).ofLp (splitBitsEquiv (s n) (dAdv n + dAnc n) Y).1 *
          (D.auxState n).ofLp (splitBitsEquiv (s n) (dAdv n + dAnc n) Y).2 := by
    dsimp only [inVec]
    rw [← Matrix.mulVec_mulVec]
    change (reindexMatrix _ *ᵥ (WithLp.toLp 2 (appendPureIsometry (D.auxState n) *ᵥ
      (slice rAnc).ofLp)).ofLp) Y = _
    rw [reindexMatrix_mulVec, Equiv.symm_symm, WithLp.ofLp_toLp, appendPureIsometry_mulVec]
  ext r
  rw [WithLp.ofLp_sum, Finset.sum_apply, hsw_apply r, hinVec_apply (sw r)]
  -- Unpack `sw r` into prefix `r_0`, bit `s n`, `fAnc`, `w` (`xIn`, `adv`, `ancA`), `eqAnc`, `outQ`
  let wStar : Fin (A.totalWires n) → Bool := r ∘ A_emb
  let fStar : Fin (L n) → Fin (a n) → Bool := fun u j =>
    r ⟨gAncOff n + u.1 * a n + j.1, by
      have : (u.1 + 1) * a n ≤ L n * a n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt u.2)
      have := j.2
      rw [hN]; dsimp only [outQ, eqAncOff, inOff, gAncOff]; nlinarith⟩
  have hglue_iff (fA : Fin (L n) → Fin (a n) → Bool) (w : Fin (A.totalWires n) → Bool) :
      r = glue A_emb w (bgState fA) ↔
        fA = fStar ∧ w = wStar ∧
        (∀ j : Fin (s n), r ⟨j.1, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ = false) ∧
        r ⟨s n, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ = false ∧
        (∀ j : Fin n, r ⟨eqAncOff n + j.1, by rw [hN]; dsimp only [outQ]; omega⟩ = false) ∧
        r ⟨outQ n, by rw [hN]; omega⟩ = false := by
    constructor
    · intro hr
      refine ⟨funext fun u => funext fun j => ?_,
        funext fun i => by dsimp only [wStar, Function.comp_apply]; rw [hr, glue_apply_emb],
        fun j => ?_, ?_, fun j => ?_, ?_⟩
      · have hlt : u.1 * a n + j.1 < L n * a n := by
          have : (u.1 + 1) * a n ≤ L n * a n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt u.2)
          have := j.2
          nlinarith
        have hapos : 0 < a n := by omega
        have hidx := congrFun hr ⟨gAncOff n + u.1 * a n + j.1, by
          rw [hN]; dsimp only [outQ, eqAncOff, inOff, gAncOff]; omega⟩
        rw [glue_of_not _ _ _ (fun i h => by
          have := (hA_val i).symm.trans (congrArg Fin.val h)
          dsimp only [inOff, gAncOff] at this; omega)] at hidx
        dsimp only [bgState, sdBgState, sdGAncOff, sdL, gAncOff, L, s, a] at hidx ⊢
        rw [dite_eq_left (by dsimp only [gAncOff, L, s, a] at hlt ⊢; omega)] at hidx
        have hd : (gAncOff n + u.1 * a n + j.1 - gAncOff n) / a n = u.1 := by
          rw [show gAncOff n + u.1 * a n + j.1 - gAncOff n = j.1 + u.1 * a n by omega,
            Nat.add_mul_div_right _ _ hapos, Nat.div_eq_of_lt j.2, zero_add]
        have hmd : (gAncOff n + u.1 * a n + j.1 - gAncOff n) % a n = j.1 := by
          rw [show gAncOff n + u.1 * a n + j.1 - gAncOff n = j.1 + u.1 * a n by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        have h1 : (⟨(gAncOff n + u.1 * a n + j.1 - gAncOff n) / a n,
            by rw [hd]; exact u.2⟩ : Fin (L n)) = u :=
          Fin.ext hd
        have h2 : (⟨(gAncOff n + u.1 * a n + j.1 - gAncOff n) % a n,
            by rw [hmd]; exact j.2⟩ : Fin (a n)) = j :=
          Fin.ext hmd
        rw [h1, h2] at hidx; exact hidx.symm
      · rw [hr, glue_of_not _ _ _ (fun i h => by
          have := (hA_val i).symm.trans (congrArg Fin.val h); dsimp only [inOff] at this; omega)]
        dsimp only [bgState, sdBgState, sdGAncOff, sdL]
        rw [dite_eq_right (by have := j.2; dsimp only [s] at this; omega)]
      · rw [hr, glue_of_not _ _ _ (fun i h => by
          have := (hA_val i).symm.trans (congrArg Fin.val h); dsimp only [inOff] at this; omega)]
        dsimp only [bgState, sdBgState, sdGAncOff, sdL]
        rw [dite_eq_right (by dsimp only [s]; omega)]
      · rw [hr, glue_of_not _ _ _ (fun i h => by
          have := (hA_val i).symm.trans (congrArg Fin.val h)
          dsimp only [eqAncOff] at this; omega)]
        dsimp only [bgState, sdBgState, sdGAncOff, sdL]
        rw [dite_eq_right (by dsimp only [eqAncOff, inOff, L, s, a]; omega)]
      · rw [hr, glue_of_not _ _ _ (fun i h => by
          have := (hA_val i).symm.trans (congrArg Fin.val h)
          dsimp only [outQ, eqAncOff] at this; omega)]
        dsimp only [bgState, sdBgState, sdGAncOff, sdL]
        rw [dite_eq_right (by dsimp only [outQ, eqAncOff, inOff, L, s, a]; omega)]
    · rintro ⟨rfl, rfl, h1, h2, h3, h4⟩
      funext r'
      by_cases hm : inOff n ≤ r'.1 ∧ r'.1 < eqAncOff n
      · have he : A_emb ⟨r'.1 - inOff n, by dsimp only [eqAncOff] at hm; omega⟩ = r' :=
          Fin.ext (by rw [hA_val]; dsimp only; omega)
        conv_rhs => rw [← he]; rw [glue_apply_emb]
        dsimp only [wStar, Function.comp_apply]
        rw [he]
      · rw [glue_of_not _ _ _ (fun i hi => hm (by
          have := (hA_val i).symm.trans (congrArg Fin.val hi)
          dsimp only [eqAncOff] at this ⊢; omega))]
        dsimp only [bgState, sdBgState, sdGAncOff, sdL]
        by_cases ha3 : gAncOff n ≤ r'.1 ∧ r'.1 < gAncOff n + L n * a n
        · have hapos : 0 < a n := by
            by_contra h0; push Not at h0; have : a n = 0 := by omega
            rw [this, mul_zero] at ha3; omega
          have ha3' : E.stateWires n + 1 ≤ r'.1 ∧
              r'.1 < E.stateWires n + 1 + t n * (n * m n) * E.ancWires n := ha3
          rw [dite_eq_left ha3']; dsimp only [fStar]; congr 1; apply Fin.ext
          dsimp only [gAncOff, s, a]
          have hdm := Nat.div_add_mod' (r'.1 - (E.stateWires n + 1)) (E.ancWires n); omega
        · have ha3' : ¬(E.stateWires n + 1 ≤ r'.1 ∧
              r'.1 < E.stateWires n + 1 + t n * (n * m n) * E.ancWires n) := ha3
          rw [dite_eq_right ha3']
          by_cases hr0 : r'.1 < s n
          · exact h1 ⟨r'.1, hr0⟩
          · by_cases hrs : r'.1 = s n
            · exact (congrArg r (Fin.ext hrs)).trans h2
            · by_cases hre : r'.1 < outQ n
              · exact (congrArg r (Fin.ext (by
                  dsimp only [outQ, eqAncOff, inOff, gAncOff] at hre ha3 hm ⊢; omega))).trans
                  (h3 ⟨r'.1 - eqAncOff n, by
                    dsimp only [outQ, eqAncOff, inOff, gAncOff] at hre ha3 hm ⊢; omega⟩)
              · have hro : r' = ⟨outQ n, by rw [hN]; omega⟩ :=
                  Fin.ext (by have hr2 : r'.1 < outQ n + 1 := hN ▸ r'.2; dsimp only; omega)
                exact (congrArg r hro).trans h4
  -- Check coordinates of `sw r`
  let pSw := splitBitsEquiv (s n) (dAdv n + dAnc n) (sw r)
  let qSw := splitBitsEquiv (dAdv n) (dAnc n) pSw.2
  let advP := advEquiv n qSw.1
  have hpSw1 : pSw.1 = flatSlotsEquiv (t n) n (m n) (s n)
      (splitBitsEquiv (t n * (n * m n * s n)) (A.adviceWires n + A.ancWires n) wStar).1 lIdx := by
    funext j
    dsimp only [pSw]
    rw [splitBitsEquiv_fst, flatSlotsEquiv_apply, splitBitsEquiv_fst]
    dsimp only [sw, wStar, Function.comp_apply]
    rw [glue_blockEmb_apply, dite_eq_left (by simp only [Fin.val_castAdd]; omega)]
    congr 1; apply Fin.ext
    rw [blockEmb_apply_val, hA_val]; simp only [Fin.val_castAdd]; omega
  have hadvP11 : advP.1.1 =
      fun _ => r ⟨s n, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ := by
    funext j; fin_cases j
    simp only [advP, advEquiv, qSw, pSw, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_fst, Equiv.refl_apply]
    rw [splitBitsEquiv_fst, splitBitsEquiv_fst, splitBitsEquiv_fst, splitBitsEquiv_snd]
    dsimp only [sw]
    rw [glue_blockEmb_apply, dite_eq_right (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega),
      glue_blockEmb_apply,
      dite_eq_right (by simp only [Fin.val_natAdd, Fin.val_castAdd]; dsimp only [inOff]; omega)]
    exact congrArg r (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega))
  have hadvP12 : advP.1.2 = fStar := by
    funext u j
    simp only [advP, advEquiv, qSw, pSw, fStar, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd]
    rw [tensorBitsEquiv_apply, splitBitsEquiv_snd, splitBitsEquiv_fst, splitBitsEquiv_fst,
      splitBitsEquiv_snd]
    dsimp only [sw]
    have hlt_a : u.1 * a n + j.1 < L n * a n :=
      calc u.1 * a n + j.1 < u.1 * a n + a n := Nat.add_lt_add_left j.2 _
        _ = (u.1 + 1) * a n := by ring
        _ ≤ L n * a n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt u.2)
    rw [glue_blockEmb_apply, dite_eq_right (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega),
      glue_blockEmb_apply,
      dite_eq_right (by
        simp only [Fin.val_natAdd, Fin.val_castAdd]
        dsimp only [inOff, L, s, a] at hlt_a ⊢; omega)]
    congr 1; apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_castAdd]; dsimp only [gAncOff, s, a]; omega
  have hadvP21 (u : Fin (L n)) :
      advP.2.1 u = if u = lIdx then
        (fun j : Fin (s n) => r ⟨j.1, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩)
      else flatSlotsEquiv (t n) n (m n) (s n)
        (splitBitsEquiv (t n * (n * m n * s n)) (A.adviceWires n + A.ancWires n) wStar).1 u := by
    funext j
    have hlt : u.1 * s n + j.1 < L n * s n :=
      calc u.1 * s n + j.1 < u.1 * s n + s n := Nat.add_lt_add_left j.2 _
        _ = (u.1 + 1) * s n := by ring
        _ ≤ L n * s n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt u.2)
    simp only [advP, advEquiv, qSw, pSw, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd]
    rw [tensorBitsEquiv_apply, splitBitsEquiv_fst, splitBitsEquiv_snd, splitBitsEquiv_fst,
      splitBitsEquiv_snd]
    dsimp only [sw]
    have hge1 : ¬(0 ≤ (Fin.natAdd (s n) (Fin.castAdd (dAnc n) (Fin.natAdd (1 + L n * a n)
          (Fin.castAdd (A.adviceWires n) ⟨u.1 * s n + j.1, hlt⟩)))).1 ∧
        (Fin.natAdd (s n) (Fin.castAdd (dAnc n) (Fin.natAdd (1 + L n * a n)
          (Fin.castAdd (A.adviceWires n) ⟨u.1 * s n + j.1, hlt⟩)))).1 < 0 + s n) := by
      simp only [Fin.val_natAdd, Fin.val_castAdd]; omega
    rw [glue_blockEmb_apply, dite_eq_right hge1, glue_blockEmb_apply]
    by_cases hu : u = lIdx
    · subst hu
      rw [ite_eq_left rfl,
        dite_eq_left (by
          simp only [Fin.val_natAdd, Fin.val_castAdd]
          dsimp only [inOff, L, s, a, sdL]; omega)]
      congr 1; apply Fin.ext
      rw [blockEmb_apply_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]
      dsimp only [inOff, L, s, a, sdL]; omega
    · have hne : ¬(inOff n + lIdx.1 * s n ≤ (Fin.natAdd (s n) (Fin.castAdd (dAnc n)
            (Fin.natAdd (1 + L n * a n) (Fin.castAdd (A.adviceWires n)
              ⟨u.1 * s n + j.1, hlt⟩)))).1 ∧
          (Fin.natAdd (s n) (Fin.castAdd (dAnc n) (Fin.natAdd (1 + L n * a n)
            (Fin.castAdd (A.adviceWires n) ⟨u.1 * s n + j.1, hlt⟩)))).1 <
            inOff n + lIdx.1 * s n + s n) := by
        simp only [Fin.val_natAdd, Fin.val_castAdd]
        intro ⟨h1, h2⟩
        have hlu : u.1 = lIdx.1 := by
          have h1' : lIdx.1 * s n ≤ u.1 * s n + j.1 := by
            dsimp only [inOff, L, s, a, sdL] at h1 ⊢; omega
          have h2' : u.1 * s n + j.1 < (lIdx.1 + 1) * s n := by
            have : lIdx.1 * s n + s n = (lIdx.1 + 1) * s n := by ring
            dsimp only [inOff, L, s, a, sdL] at h2 this ⊢; omega
          by_contra hneq
          rcases lt_or_gt_of_ne hneq with h | h
          · have hle : (u.1 + 1) * s n ≤ lIdx.1 * s n :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
            have heq : u.1 * s n + s n = (u.1 + 1) * s n := by ring
            have hj2 : j.1 < s n := j.2
            dsimp only [s] at hj2 hle heq h1' ⊢; omega
          · have : (lIdx.1 + 1) * s n ≤ u.1 * s n :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
            omega
        exact hu (Fin.ext hlu)
      rw [ite_eq_right hu, dite_eq_right hne, flatSlotsEquiv_apply, splitBitsEquiv_fst]
      dsimp only [wStar, Function.comp_apply]
      congr 1; apply Fin.ext; rw [hA_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]
      dsimp only [inOff, L, s, a, sdL]; omega
  have hadvP22 : advP.2.2 =
      (splitBitsEquiv (A.adviceWires n) (A.ancWires n)
        (splitBitsEquiv (t n * (n * m n * s n)) (A.adviceWires n + A.ancWires n) wStar).2).1 := by
    funext j
    simp only [advP, advEquiv, qSw, pSw, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_snd, Equiv.refl_apply]
    rw [splitBitsEquiv_snd, splitBitsEquiv_snd, splitBitsEquiv_fst, splitBitsEquiv_snd,
      splitBitsEquiv_fst, splitBitsEquiv_snd]
    dsimp only [sw, wStar, Function.comp_apply]
    have hl_s' : lIdx.1 * s n + s n ≤ L n * s n := by
      have : lIdx.1 * s n + s n = (lIdx.1 + 1) * s n := by ring
      omega
    rw [glue_blockEmb_apply, dite_eq_right (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega),
      glue_blockEmb_apply,
      dite_eq_right (by
        simp only [Fin.val_natAdd, Fin.val_castAdd]
        dsimp only [inOff, L, s, a, sdL] at hl_s' ⊢; omega)]
    congr 1; apply Fin.ext; rw [hA_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]
    dsimp only [inOff, L, s, a, sdL] at hLs_eq ⊢; omega
  have hqSw2_iff : (qSw.2 = fun _ => false) ↔
      ((splitBitsEquiv (A.adviceWires n) (A.ancWires n)
          (splitBitsEquiv (t n * (n * m n * s n)) (A.adviceWires n + A.ancWires n) wStar).2).2 =
          (fun _ => false)) ∧
        (∀ j : Fin n, r ⟨eqAncOff n + j.1, by rw [hN]; dsimp only [outQ]; omega⟩ = false) ∧
        r ⟨outQ n, by rw [hN]; omega⟩ = false := by
    have hqSw_val (i : Fin (dAnc n)) :
        qSw.2 i = r ⟨inOff n + L n * s n + A.adviceWires n + i.1, by
          rw [hN]; dsimp only [outQ, eqAncOff, inOff, dAnc] at i ⊢; omega⟩ := by
      dsimp only [qSw, pSw]
      rw [splitBitsEquiv_snd, splitBitsEquiv_snd]
      dsimp only [sw]
      have hl_s' : lIdx.1 * s n + s n ≤ L n * s n := by
        have : lIdx.1 * s n + s n = (lIdx.1 + 1) * s n := by ring
        omega
      rw [glue_blockEmb_apply, dite_eq_right (by simp only [Fin.val_natAdd]; omega),
        glue_blockEmb_apply,
        dite_eq_right (by simp only [Fin.val_natAdd]; dsimp only [dAdv, inOff]; omega)]
      congr 1; apply Fin.ext; simp only [Fin.val_natAdd]; dsimp only [dAdv, inOff]; omega
    have hw2_val (j : Fin (A.ancWires n)) :
        (splitBitsEquiv (A.adviceWires n) (A.ancWires n)
          (splitBitsEquiv (t n * (n * m n * s n)) (A.adviceWires n + A.ancWires n) wStar).2).2 j =
        r ⟨inOff n + L n * s n + A.adviceWires n + j.1, by
          rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ := by
      rw [splitBitsEquiv_snd, splitBitsEquiv_snd]
      dsimp only [wStar, Function.comp_apply]
      congr 1; apply Fin.ext; rw [hA_val]; simp only [Fin.val_natAdd]; omega
    constructor
    · intro h
      refine ⟨funext fun j => ?_, fun j => ?_, ?_⟩
      · rw [hw2_val j]
        have h1 := congrFun h ⟨j.1, by dsimp only [dAnc]; omega⟩
        rw [hqSw_val] at h1; exact h1
      · have h1 := congrFun h ⟨A.ancWires n + j.1, by dsimp only [dAnc]; omega⟩
        rw [hqSw_val] at h1
        exact (congrArg r (Fin.ext (by dsimp only [eqAncOff]; omega))).trans h1
      · have h1 := congrFun h ⟨A.ancWires n + n, by dsimp only [dAnc]; omega⟩
        rw [hqSw_val] at h1
        exact (congrArg r (Fin.ext (by dsimp only [outQ, eqAncOff]; omega))).trans h1
    · rintro ⟨h1, h2, h3⟩
      funext i
      rw [hqSw_val i]
      by_cases hi1 : i.1 < A.ancWires n
      · have hj := congrFun h1 ⟨i.1, hi1⟩
        rw [hw2_val] at hj; exact hj
      · by_cases hi2 : i.1 < A.ancWires n + n
        · exact (congrArg r (Fin.ext (by dsimp only [eqAncOff]; omega))).trans
            (h2 ⟨i.1 - A.ancWires n, by omega⟩)
        · have : i.1 = A.ancWires n + n := by have := i.2; dsimp only [dAnc] at this; omega
          exact (congrArg r (Fin.ext (by dsimp only [outQ, eqAncOff]; omega))).trans h3
  -- Match LHS and RHS entrywise!
  have haux_val : (D.auxState n).ofLp pSw.2 =
      (mkAdvice n).ofLp qSw.1 * (ket fun _ : Fin (dAnc n) => false).ofLp qSw.2 :=
    D.auxState_apply n pSw.2
  rw [haux_val, hpSw1]
  dsimp only [mkAdvice, sdAdvice]
  rw [dite_eq_left hL]
  dsimp only [advP] at hadvP11 hadvP12 hadvP21 hadvP22
  by_cases hcond : fStar lIdx = (fun _ => false) ∧
      (∀ j : Fin (s n), r ⟨j.1, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ = false) ∧
      r ⟨s n, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ = false ∧
      (∀ j : Fin n, r ⟨eqAncOff n + j.1, by rw [hN]; dsimp only [outQ]; omega⟩ = false) ∧
      r ⟨outQ n, by rw [hN]; omega⟩ = false
  · -- RHS collapses to `(fStar, wStar)`
    have hRHS :
        (∑ fAnc : Fin (L n) → Fin (a n) → Bool,
          (if fAnc lIdx = fun _ => false then
            ∑ w : Fin (A.totalWires n) → Bool,
              (A_state fAnc rAnc).ofLp w • ket (glue A_emb w (bgState fAnc))
          else 0).ofLp r) = (A_state fStar rAnc).ofLp wStar := by
      rw [Finset.sum_eq_single fStar
        (fun fA _ hfA => by
          split_ifs
          · rw [WithLp.ofLp_sum, Finset.sum_apply]
            refine Finset.sum_eq_zero fun w _ => ?_
            simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
              mul_zero]
            exact ite_eq_right fun h => hfA ((hglue_iff fA w).mp h).1
          · rfl)
        (fun h => (h (Finset.mem_univ _)).elim)]
      rw [ite_eq_left hcond.1, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single wStar
        (fun w _ hw => ite_eq_right fun h => hw ((hglue_iff fStar w).mp h).2.1)
        (fun h => (h (Finset.mem_univ _)).elim)]
      exact ite_eq_left ((hglue_iff fStar wStar).mpr ⟨rfl, rfl, hcond.2⟩)
    rw [hRHS]
    have hadv_cond : advEquiv n qSw.1 |>.1.1 = (fun _ => false) ∧
        (advEquiv n qSw.1).1.2 lIdx = (fun _ => false) ∧
        (advEquiv n qSw.1).2.1 lIdx = (fun _ => false) := by
      refine ⟨by rw [hadvP11, hcond.2.2.1], by rw [hadvP12]; exact hcond.1, ?_⟩
      rw [hadvP21 lIdx, ite_eq_left rfl]; exact funext hcond.2.1
    dsimp only
    rw [ite_eq_left_iff.mpr fun h => (h hadv_cond).elim]
    have hprod_eq :
        (∏ u ∈ Finset.univ.erase lIdx,
          (E.pureVec (β n u) n).ofLp
            ((splitBitsEquiv (s n) (a n)).symm ((advEquiv n qSw.1).2.1 u,
              (advEquiv n qSw.1).1.2 u))) =
        ∏ u ∈ Finset.univ.erase lIdx,
          (E.pureVec (β n u) n).ofLp
            ((splitBitsEquiv (s n) (a n)).symm
              (flatSlotsEquiv (t n) n (m n) (s n)
                (splitBitsEquiv (t n * (n * m n * s n)) (A.adviceWires n + A.ancWires n) wStar).1
                u, fStar u)) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [hadvP21 u, ite_eq_right (Finset.mem_erase.mp hu).1, hadvP12]
    rw [hprod_eq, hadvP22]
    dsimp only [A_state, sdAState, slice, s, a, lIdx]
    rw [NonUniformQPTAdversary.auxState_apply, ket_apply, ket_apply]
    by_cases hancA : (splitBitsEquiv (A.adviceWires n) (A.ancWires n)
        (splitBitsEquiv (t n * (n * m n * E.stateWires n))
          (A.adviceWires n + A.ancWires n) wStar).2).2 =
        fun _ => false
    · have hq0 : qSw.2 = fun _ => false := hqSw2_iff.mpr ⟨hancA, hcond.2.2.2⟩
      simp only [hq0, hancA, ↓reduceIte, mul_one]; ring
    · have hq0 : qSw.2 ≠ fun _ => false := fun h => hancA (hqSw2_iff.mp h).1
      simp [hq0, hancA]
  · -- Outside `hcond`, both sides vanish
    have hRHS0 :
        (∑ fAnc : Fin (L n) → Fin (a n) → Bool,
          (if fAnc lIdx = fun _ => false then
            ∑ w : Fin (A.totalWires n) → Bool,
              (A_state fAnc rAnc).ofLp w • ket (glue A_emb w (bgState fAnc))
          else 0).ofLp r) = 0 := by
      refine Finset.sum_eq_zero fun fA _ => ?_
      split_ifs with hfL
      · rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun w _ => ?_
        simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
        exact ite_eq_right fun h => hcond (by
          have hm := (hglue_iff fA w).mp h
          exact ⟨hm.1 ▸ hfL, hm.2.2⟩)
      · rfl
    rw [hRHS0]
    dsimp only
    by_cases hadv_c : (advEquiv n qSw.1).1.1 = (fun _ => false) ∧
        (advEquiv n qSw.1).1.2 lIdx = (fun _ => false) ∧
        (advEquiv n qSw.1).2.1 lIdx = (fun _ => false)
    · have hf1 : fStar lIdx = fun _ => false := hadvP12 ▸ hadv_c.2.1
      have hr0 : ∀ j : Fin (s n),
          r ⟨j.1, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ = false := by
        have := hadv_c.2.2; rw [hadvP21 lIdx, ite_eq_left rfl] at this
        exact fun j => congrFun this j
      have hrs : r ⟨s n, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ = false := by
        have := hadv_c.1; rw [hadvP11] at this; exact congrFun this 0
      have hq_ne : qSw.2 ≠ fun _ => false := fun hq0 =>
        hcond ⟨hf1, hr0, hrs, (hqSw2_iff.mp hq0).2⟩
      simp [ket_apply, hq_ne]
    · rw [ite_eq_right hadv_c, zero_mul, mul_zero]

/-- Given a key adversary `A`, a slot index `l₀ < L`, a fixed bit vector `β`, and a target key `k₀`,
there exists a non-uniform QPT distinguisher `D` on `E.stateWires` whose acceptance probability on
`E.state b n` equals `A.outputProb n (flatProdState E t m n (Function.update β l₀ b)) k₀`. -/
theorem exists_distinguisher_for_slot (E : EFIPair) (t m : ℕ → ℕ)
    (ht : PolynomiallyBounded t) (hm : PolynomiallyBounded m)
    (A : NonUniformQPTKeyAdversary (fun n => t n * (n * m n * E.stateWires n)) id)
    (l₀ : ∀ n, 0 < t n * (n * m n) → Fin (t n * (n * m n)))
    (β : ∀ n, Fin (t n * (n * m n)) → Bool)
    (k₀ : ∀ n, Fin n → Bool) :
    ∃ D : NonUniformQPTDistinguisher E.stateWires,
      ∀ n (hL : 0 < t n * (n * m n)) (b : Bool),
        D.acceptProb n (E.state b n) =
          A.outputProb n (flatProdState E t m n (Function.update (β n) (l₀ n hL) b)) (k₀ n) := by
  let D := slotDistinguisher E t m ht hm A l₀ β k₀
  refine ⟨D, fun n hL b => ?_⟩
  let L : ℕ → ℕ := fun n => t n * (n * m n)
  let s : ℕ → ℕ := E.stateWires
  let a : ℕ → ℕ := E.ancWires
  let gAncOff : ℕ → ℕ := fun n => s n + 1
  let inOff : ℕ → ℕ := fun n => s n + 1 + L n * a n
  let eqAncOff : ℕ → ℕ := fun n => inOff n + A.totalWires n
  let outQ : ℕ → ℕ := fun n => eqAncOff n + n
  let dAdv : ℕ → ℕ := fun n => (1 + L n * a n) + (L n * s n + A.adviceWires n)
  let dAnc : ℕ → ℕ := fun n => A.ancWires n + n + 1
  set N := D.totalWires n
  have hN : N = outQ n + 1 := sd_htot E t m A n
  have hLs_eq : L n * s n = t n * (n * m n * s n) := Nat.mul_assoc _ _ _
  let lIdx := l₀ n hL
  let β' := Function.update (β n) lIdx b
  let slice := sdSlice E b n
  have hEst_sum : E.state b n = ∑ rAnc : Fin (a n) → Bool, pureState (slice rAnc) := by
    ext x y; simp [EFIPair.state_eq, partialTraceSuffix_apply, pureState_apply, slice, sdSlice]; rfl
  rw [NonUniformQPTDistinguisher.acceptProb_eq_outputState,
    NonUniformQPTAdversary.outputState_eq, hEst_sum, Matrix.mul_sum, Matrix.sum_mul]
  simp only [POVM.densityProb, Matrix.mul_sum, trace_sum, Complex.re_sum]
  let WSwap : List QGateCode := swapLayer 0 (inOff n + lIdx.1 * s n) (s n)
  let WA : List QGateCode := (A.gates n).map (QGateCode.mapWires fun w => inOff n + w)
  let W2 : List QGateCode :=
    eqCheckCircuit (inOff n) (eqAncOff n) (outQ n) (List.ofFn (k₀ n)) ++ swapLayer 0 (outQ n) 1
  have hgates_eq : D.gates n = WSwap ++ WA ++ W2 := by
    dsimp only [D, slotDistinguisher, sdGates, WSwap, WA, W2, lIdx]
    rw [dite_eq_left hL]; simp [List.append_assoc]; rfl
  have htotA : A.totalWires n = t n * (n * m n * s n) + (A.adviceWires n + A.ancWires n) := rfl
  let A_emb : Fin (A.totalWires n) ↪ Fin N := sdAEmb E t m A n
  have hA_val (w : Fin (A.totalWires n)) : (A_emb w).1 = inOff n + w.1 := rfl
  let bgState : (Fin (L n) → Fin (a n) → Bool) → Fin N → Bool := sdBgState E t m A n
  let A_state := sdAState E t m A l₀ β n hL b
  let A_out (fAnc : Fin (L n) → Fin (a n) → Bool) (rAnc : Fin (a n) → Bool) :
      Qubits (A.totalWires n) :=
    QGateCode.eval (A.totalWires n) (A.gates n) (A_state fAnc rAnc)
  let inVec (rAnc : Fin (a n) → Bool) : Qubits N :=
    WithLp.toLp 2
      ((reindexMatrix (splitBitsEquiv (s n) (dAdv n + dAnc n)).symm *
        appendPureIsometry (D.auxState n)) *ᵥ (slice rAnc).ofLp)
  have hWSwap_eq (rAnc : Fin (a n) → Bool) :
      QGateCode.eval N WSwap (inVec rAnc) =
        ∑ fAnc : Fin (L n) → Fin (a n) → Bool,
          if fAnc lIdx = fun _ => false then
            ∑ w : Fin (A.totalWires n) → Bool,
              (A_state fAnc rAnc).ofLp w • ket (glue A_emb w (bgState fAnc))
          else 0 :=
    slotDist_eval_WSwap E t m ht hm A l₀ β k₀ n hL b rAnc
  -- Step 2: Evaluate `W2` on any basis vector with clean `eqAnc` and `outQ`
  have hW2_bit0 (X : Fin N → Bool)
      (heq0 : ∀ i : Fin n, X ⟨eqAncOff n + i.1, by rw [hN]; dsimp only [outQ]; omega⟩ = false)
      (hout0 : X ⟨outQ n, by rw [hN]; omega⟩ = false) :
      QGateCode.eval N W2 (ket X) =
        ket (glue (blockEmb 0 (by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega : 0 + 1 ≤ N))
          (fun _ => decide (∀ i : Fin n, X ⟨inOff n + i.1, by
            have := A.out_le n; rw [hN]; dsimp only [outQ, eqAncOff]; omega⟩ = k₀ n i))
          (glue (blockEmb (outQ n) (by rw [hN] : outQ n + 1 ≤ N))
            (fun _ => X ⟨0, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩) X)) := by
    have hout_le : n ≤ A.totalWires n := A.out_le n
    rw [show W2 = eqCheckCircuit (inOff n) (eqAncOff n) (outQ n) (List.ofFn (k₀ n)) ++
        swapLayer 0 (outQ n) 1 from rfl, QGateCode.eval_append]
    rw [eval_eqCheckCircuit_ket (List.ofFn (k₀ n))
      (by rw [hN]; simp only [List.length_ofFn, eqAncOff, outQ]; omega)
      (by rw [hN]; simp only [List.length_ofFn, eqAncOff, outQ]; omega)
      (by rw [hN]; omega)
      (Or.inl (by simp only [List.length_ofFn, eqAncOff]; omega))
      (Or.inr (by simp only [List.length_ofFn, eqAncOff, outQ]; omega))
      (Or.inr (by simp only [List.length_ofFn, eqAncOff, outQ]; omega))
      X (fun j => heq0 ⟨j.1, by have := j.2; simp only [List.length_ofFn] at this; exact this⟩)]
    rw [eval_swapLayer_ket (by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega) (by rw [hN])
      (Or.inl (by dsimp only [outQ, eqAncOff, inOff]; omega))]
    congr 1; funext r
    have hmatch_iff :
        decide (∀ j : Fin (List.ofFn (k₀ n)).length,
            X ⟨inOff n + j.1, by
              have := j.2; rw [hN]; simp only [List.length_ofFn, outQ, eqAncOff] at this ⊢; omega⟩ =
              (List.ofFn (k₀ n))[j]) =
          decide (∀ i : Fin n, X ⟨inOff n + i.1, by
            rw [hN]; dsimp only [outQ, eqAncOff]; omega⟩ = k₀ n i) := by
      simp only [decide_eq_decide]
      constructor
      · intro h i; simpa [List.getElem_ofFn] using h ⟨i.1, by simp⟩
      · intro h j
        have hj : j.1 < n := by have := j.2; simp only [List.length_ofFn] at this; exact this
        simpa [List.getElem_ofFn] using h ⟨j.1, hj⟩
    have hne0out : (⟨0, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ : Fin N) ≠
        ⟨outQ n, by rw [hN]; omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp [outQ, eqAncOff, inOff] at this; omega
    simp only [glue_blockEmb_apply]
    by_cases hr0 : r.1 = 0
    · simp only [dite_eq_left (show 0 ≤ r.1 ∧ r.1 < 0 + 1 by omega)]
      have heqo : blockEmb (N := N) (m := 1) (outQ n) (by rw [hN]) ⟨r.1 - 0, by omega⟩ =
          ⟨outQ n, by rw [hN]; omega⟩ := Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega)
      rw [heqo, Function.update_self, hout0, Bool.false_xor, hmatch_iff]
    · by_cases hro : r.1 = outQ n
      · simp only [dite_eq_right (show ¬(0 ≤ r.1 ∧ r.1 < 0 + 1) by omega),
          dite_eq_left (show outQ n ≤ r.1 ∧ r.1 < outQ n + 1 by omega)]
        have heq0 : blockEmb (N := N) (m := 1) 0
            (by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega)
            ⟨r.1 - outQ n, by omega⟩ =
            ⟨0, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ :=
          Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega)
        rw [heq0, Function.update_of_ne hne0out]
      · simp only [dite_eq_right (show ¬(0 ≤ r.1 ∧ r.1 < 0 + 1) by omega),
          dite_eq_right (show ¬(outQ n ≤ r.1 ∧ r.1 < outQ n + 1) by omega)]
        rw [Function.update_of_ne (show r ≠ ⟨outQ n, by rw [hN]; omega⟩ from
          fun h => hro (congrArg Fin.val h))]
  -- Step 3: Evaluate `W2 ∘ WA ∘ WSwap` on `inVec rAnc`
  let kVec (fAnc : Fin (L n) → Fin (a n) → Bool) (w : Fin (A.totalWires n) → Bool) : Fin N → Bool :=
    glue (blockEmb 0 (by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega : 0 + 1 ≤ N))
      (fun _ => decide (∀ i : Fin n, w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩ = k₀ n i))
      (glue (blockEmb (outQ n) (by rw [hN] : outQ n + 1 ≤ N))
        (fun _ => false) (glue A_emb w (bgState fAnc)))
  have hexec_eq (rAnc : Fin (a n) → Bool) :
      WithLp.toLp 2 (D.execIsometry n *ᵥ (slice rAnc).ofLp) =
        ∑ fAnc : Fin (L n) → Fin (a n) → Bool,
          if fAnc lIdx = fun _ => false then
            ∑ w : Fin (A.totalWires n) → Bool, (A_out fAnc rAnc).ofLp w • ket (kVec fAnc w)
          else 0 := by
    have hmul : WithLp.toLp 2 (D.execIsometry n *ᵥ (slice rAnc).ofLp) =
        QGateCode.eval N (D.gates n) (inVec rAnc) := by
      ext r
      rw [NonUniformQPTAdversary.execIsometry_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        QGateCode.eval_eq_unitaryEquiv]
      rfl
    rw [hmul, hgates_eq, QGateCode.eval_append (gs₁ := WSwap ++ WA) (gs₂ := W2),
      QGateCode.eval_append (gs₁ := WSwap) (gs₂ := WA), hWSwap_eq rAnc,
      QGateCode.eval_eq_unitaryEquiv, QGateCode.eval_eq_unitaryEquiv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun fAnc _ => ?_
    split_ifs with hfL
    · rw [map_sum]
      have hWA_eval :
          (∑ w : Fin (A.totalWires n) → Bool,
            unitaryEquiv (QGateCode.unitary N WA)
              ((A_state fAnc rAnc).ofLp w • ket (glue A_emb w (bgState fAnc)))) =
          ∑ w : Fin (A.totalWires n) → Bool,
            (A_out fAnc rAnc).ofLp w • ket (glue A_emb w (bgState fAnc)) := by
        have hstep (w : Fin (A.totalWires n) → Bool) :
            unitaryEquiv (QGateCode.unitary N WA) (ket (glue A_emb w (bgState fAnc))) =
              ∑ w' : Fin (A.totalWires n) → Bool,
                (QGateCode.eval (A.totalWires n) (A.gates n) (ket w)).ofLp w' •
                  ket (glue A_emb w' (bgState fAnc)) := by
          rw [← QGateCode.eval_eq_unitaryEquiv,
            QGateCode.eval_mapWires_ket A_emb (fun w => inOff n + w) (fun _ => rfl)
              (A.wellFormed n),
            glue_comp]
          refine Finset.sum_congr rfl fun w' _ => ?_
          congr 2; funext r
          by_cases hm : ∃ i, A_emb i = r
          · obtain ⟨i, rfl⟩ := hm; rw [glue_apply_emb, glue_apply_emb]
          · push Not at hm; rw [glue_of_not _ _ _ hm, glue_of_not _ _ _ hm, glue_of_not _ _ _ hm]
        simp_rw [map_smul, hstep, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        have hlin : A_out fAnc rAnc =
            ∑ w : Fin (A.totalWires n) → Bool,
              (A_state fAnc rAnc).ofLp w • QGateCode.eval (A.totalWires n) (A.gates n) (ket w) := by
          have hexp : A_state fAnc rAnc =
              ∑ w : Fin (A.totalWires n) → Bool, (A_state fAnc rAnc).ofLp w • ket w := by
            ext w'
            simp [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, ket_apply]
          dsimp only [A_out]
          conv_lhs => rw [hexp, QGateCode.eval_eq_unitaryEquiv, map_sum]
          refine Finset.sum_congr rfl fun w _ => by
            rw [map_smul, ← QGateCode.eval_eq_unitaryEquiv]
        rw [hlin, WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [hWA_eval, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul, ← QGateCode.eval_eq_unitaryEquiv, hW2_bit0 _
        (fun i => by
          rw [glue_of_not _ _ _ (fun j hj => by
            have := (hA_val j).symm.trans (congrArg Fin.val hj)
            dsimp only [eqAncOff] at this; omega)]
          dsimp only [bgState, sdBgState, sdGAncOff, sdL]
          rw [dite_eq_right (by dsimp only [eqAncOff, inOff, L, s, a]; omega)])
        (by
          rw [glue_of_not _ _ _ (fun j hj => by
            have := (hA_val j).symm.trans (congrArg Fin.val hj)
            dsimp only [outQ, eqAncOff] at this; omega)]
          dsimp only [bgState, sdBgState, sdGAncOff, sdL]
          rw [dite_eq_right (by dsimp only [outQ, eqAncOff, inOff, L, s, a]; omega)])]
      have h0 : glue A_emb w (bgState fAnc)
          ⟨0, by rw [hN]; dsimp only [outQ, eqAncOff, inOff]; omega⟩ = false := by
        rw [glue_of_not _ _ _ (fun j hj => by
          have := (hA_val j).symm.trans (congrArg Fin.val hj); dsimp only [inOff] at this; omega)]
        dsimp only [bgState, sdBgState, sdGAncOff, sdL]; rw [dite_eq_right (by omega)]
      have hin (i : Fin n) :
          glue A_emb w (bgState fAnc) ⟨inOff n + i.1, by
            have := A.out_le n; rw [hN]; dsimp only [outQ, eqAncOff]; omega⟩ =
            w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩ := by
        have he : A_emb ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩ =
            ⟨inOff n + i.1, by have := A.out_le n; rw [hN]; dsimp only [outQ, eqAncOff]; omega⟩ :=
          rfl
        rw [← he, glue_apply_emb]
      simp_rw [h0, hin]; rfl
    · simp
  -- Step 4: Collapse bit-0 measurement probability per `rAnc` using injectivity of `kVec`
  have hkVec_inj (f₁ f₂ : Fin (L n) → Fin (a n) → Bool) (hf1 : f₁ lIdx = fun _ => false)
      (hf2 : f₂ lIdx = fun _ => false) (w₁ w₂ : Fin (A.totalWires n) → Bool)
      (h : kVec f₁ w₁ = kVec f₂ w₂) : f₁ = f₂ ∧ w₁ = w₂ := by
    have hw : w₁ = w₂ := funext fun j => by
      have hr := congrFun h (A_emb j)
      have hne0 : ¬(0 ≤ (A_emb j).1 ∧ (A_emb j).1 < 0 + 1) := by
        rw [hA_val]; dsimp only [inOff]; omega
      have hneo : ¬(outQ n ≤ (A_emb j).1 ∧ (A_emb j).1 < outQ n + 1) := by
        rw [hA_val]; dsimp only [outQ, eqAncOff]; omega
      dsimp only [kVec] at hr
      rw [glue_blockEmb_apply, dite_eq_right hne0, glue_blockEmb_apply, dite_eq_right hneo,
        glue_blockEmb_apply, dite_eq_right hne0, glue_blockEmb_apply, dite_eq_right hneo,
        glue_apply_emb, glue_apply_emb] at hr
      exact hr
    refine ⟨funext fun u => funext fun j => ?_, hw⟩
    by_cases hu : u = lIdx
    · subst hu; rw [hf1, hf2]
    · have hlt : u.1 * a n + j.1 < L n * a n :=
        calc u.1 * a n + j.1 < u.1 * a n + a n := Nat.add_lt_add_left j.2 _
          _ = (u.1 + 1) * a n := by ring
          _ ≤ L n * a n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt u.2)
      have hapos : 0 < a n := by omega
      let idxR : Fin N := ⟨gAncOff n + u.1 * a n + j.1, by
        rw [hN]; dsimp only [outQ, eqAncOff, inOff, gAncOff]; omega⟩
      have hr := congrFun h idxR
      have hne0 : ¬(0 ≤ idxR.1 ∧ idxR.1 < 0 + 1) := by dsimp [idxR, gAncOff]; omega
      have hneo : ¬(outQ n ≤ idxR.1 ∧ idxR.1 < outQ n + 1) := by
        dsimp [idxR, outQ, eqAncOff, inOff, gAncOff]; omega
      have hnotA : ∀ i, A_emb i ≠ idxR := fun i hi => by
        have := (hA_val i).symm.trans (congrArg Fin.val hi)
        dsimp only [idxR, inOff, gAncOff] at this; omega
      dsimp only [kVec] at hr
      rw [glue_blockEmb_apply, dite_eq_right hne0, glue_blockEmb_apply, dite_eq_right hneo,
        glue_blockEmb_apply, dite_eq_right hne0, glue_blockEmb_apply, dite_eq_right hneo,
        glue_of_not _ _ _ hnotA, glue_of_not _ _ _ hnotA] at hr
      dsimp only [bgState, sdBgState, sdGAncOff, sdL, idxR] at hr
      rw [dite_eq_left (by dsimp only [gAncOff, L, s, a] at hlt ⊢; omega),
        dite_eq_left (by dsimp only [gAncOff, L, s, a] at hlt ⊢; omega)] at hr
      have hd : (gAncOff n + u.1 * a n + j.1 - gAncOff n) / a n = u.1 := by
        rw [show gAncOff n + u.1 * a n + j.1 - gAncOff n = j.1 + u.1 * a n by omega,
          Nat.add_mul_div_right _ _ hapos, Nat.div_eq_of_lt j.2, zero_add]
      have hmd : (gAncOff n + u.1 * a n + j.1 - gAncOff n) % a n = j.1 := by
        rw [show gAncOff n + u.1 * a n + j.1 - gAncOff n = j.1 + u.1 * a n by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      have h1 : (⟨(gAncOff n + u.1 * a n + j.1 - gAncOff n) / a n,
          by rw [hd]; exact u.2⟩ : Fin (L n)) = u :=
        Fin.ext hd
      have h2 : (⟨(gAncOff n + u.1 * a n + j.1 - gAncOff n) % a n,
          by rw [hmd]; exact j.2⟩ : Fin (a n)) = j :=
        Fin.ext hmd
      rw [h1, h2] at hr; exact hr
  have hkVec_bit0 (fAnc : Fin (L n) → Fin (a n) → Bool) (w : Fin (A.totalWires n) → Bool) :
      kVec fAnc w ⟨0, D.totalWires_pos n⟩ =
        decide (∀ i : Fin n, w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩ = k₀ n i) := by
    dsimp only [kVec]; rw [glue_blockEmb_apply]
    exact dite_eq_left (show 0 ≤ (⟨0, D.totalWires_pos n⟩ : Fin N).1 ∧
      (⟨0, D.totalWires_pos n⟩ : Fin N).1 < 0 + 1 by dsimp; omega)
  have hprob_slice (rAnc : Fin (a n) → Bool) :
      ((measBit0POVM N (D.totalWires_pos n)).effect true *
          (D.execIsometry n * pureState (slice rAnc) * (D.execIsometry n)ᴴ)).trace.re =
        ∑ fAnc : Fin (L n) → Fin (a n) → Bool,
          if fAnc lIdx = fun _ => false then
            ∑ w : Fin (A.totalWires n) → Bool,
              if (fun i : Fin n => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩) = k₀ n then
                ‖(A_out fAnc rAnc).ofLp w‖ ^ 2
              else 0
          else 0 := by
    let outV : Qubits N := WithLp.toLp 2 (D.execIsometry n *ᵥ (slice rAnc).ofLp)
    have hconj : D.execIsometry n * pureState (slice rAnc) * (D.execIsometry n)ᴴ =
        pureState outV := by
      ext w₁ w₂
      simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply, outV, Matrix.mulVec,
        dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => by ring
    rw [hconj, ← POVM.densityProb, measBit0POVM_densityProb_true]
    have hout_norm (x : Fin N → Bool) :
        ‖outV.ofLp x‖ ^ 2 =
          ∑ fAnc : Fin (L n) → Fin (a n) → Bool,
            if fAnc lIdx = fun _ => false then
              ∑ w : Fin (A.totalWires n) → Bool,
                if x = kVec fAnc w then ‖(A_out fAnc rAnc).ofLp w‖ ^ 2 else 0
            else 0 := by
      have hout_x : outV.ofLp x =
          ∑ fAnc : Fin (L n) → Fin (a n) → Bool,
            if fAnc lIdx = fun _ => false then
              ∑ w : Fin (A.totalWires n) → Bool,
                if x = kVec fAnc w then (A_out fAnc rAnc).ofLp w else 0
            else 0 := by
        change (WithLp.toLp 2 (D.execIsometry n *ᵥ (slice rAnc).ofLp)).ofLp x = _
        rw [hexec_eq rAnc, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun fAnc _ => ?_
        split_ifs <;> simp [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, ket_apply]
      rw [hout_x]
      by_cases hex : ∃ (f0 : Fin (L n) → Fin (a n) → Bool) (w0 : Fin (A.totalWires n) → Bool),
          f0 lIdx = (fun _ => false) ∧ x = kVec f0 w0
      · obtain ⟨f0, w0, hf0, rfl⟩ := hex
        rw [Finset.sum_eq_single f0
          (fun f _ hf => by
            split_ifs with hfl
            · exact Finset.sum_eq_zero fun w _ =>
                ite_eq_right_iff.mpr fun h => (hf (hkVec_inj f0 f hf0 hfl w0 w h).1.symm).elim
            · rfl)
          (fun h => (h (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single f0
          (fun f _ hf => by
            split_ifs with hfl
            · exact Finset.sum_eq_zero fun w _ =>
                ite_eq_right_iff.mpr fun h => (hf (hkVec_inj f0 f hf0 hfl w0 w h).1.symm).elim
            · rfl)
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [hf0, ↓reduceIte]
        rw [Finset.sum_eq_single w0
          (fun w _ hw => ite_eq_right_iff.mpr fun h =>
            (hw (hkVec_inj f0 f0 hf0 hf0 w0 w h).2.symm).elim)
          (fun h => (h (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single w0
          (fun w _ hw => ite_eq_right_iff.mpr fun h =>
            (hw (hkVec_inj f0 f0 hf0 hf0 w0 w h).2.symm).elim)
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      · push Not at hex
        have h0L : (∑ fAnc : Fin (L n) → Fin (a n) → Bool,
            if fAnc lIdx = fun _ => false then
              ∑ w : Fin (A.totalWires n) → Bool,
                if x = kVec fAnc w then (A_out fAnc rAnc).ofLp w else 0
            else 0) = 0 :=
          Finset.sum_eq_zero fun f _ => by
            split_ifs with hfl
            · exact Finset.sum_eq_zero fun w _ => ite_eq_right_iff.mpr fun h => (hex f w hfl h).elim
            · rfl
        have h0R : (∑ fAnc : Fin (L n) → Fin (a n) → Bool,
            if fAnc lIdx = fun _ => false then
              ∑ w : Fin (A.totalWires n) → Bool,
                if x = kVec fAnc w then ‖(A_out fAnc rAnc).ofLp w‖ ^ 2 else 0
            else 0) = 0 :=
          Finset.sum_eq_zero fun f _ => by
            split_ifs with hfl
            · exact Finset.sum_eq_zero fun w _ => ite_eq_right_iff.mpr fun h => (hex f w hfl h).elim
            · rfl
        rw [h0L, h0R]; simp
    simp_rw [hout_norm]
    have hinner (x : Fin N → Bool) :
        (if x ⟨0, D.totalWires_pos n⟩ = true then
          ∑ fAnc : Fin (L n) → Fin (a n) → Bool,
            if fAnc lIdx = fun _ => false then
              ∑ w : Fin (A.totalWires n) → Bool,
                if x = kVec fAnc w then ‖(A_out fAnc rAnc).ofLp w‖ ^ 2 else 0
            else 0
        else 0) =
        ∑ fAnc : Fin (L n) → Fin (a n) → Bool,
          if fAnc lIdx = fun _ => false then
            ∑ w : Fin (A.totalWires n) → Bool,
              if x ⟨0, D.totalWires_pos n⟩ = true ∧ x = kVec fAnc w then
                ‖(A_out fAnc rAnc).ofLp w‖ ^ 2
              else 0
          else 0 := by
      by_cases hx0 : x ⟨0, D.totalWires_pos n⟩ = true
      · simp only [hx0, ↓reduceIte, true_and]
      · rw [ite_eq_right hx0]
        symm
        have hx0' : x 0 ≠ true := hx0
        exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp [hx0']
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun fAnc _ => ?_
    by_cases hfL : fAnc lIdx = fun _ => false
    · simp only [hfL, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single (kVec fAnc w)
        (fun x _ hx => by simp [hx])
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [hkVec_bit0, and_true, decide_eq_true_eq]
      have hiff : (∀ i : Fin n, w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩ = k₀ n i) ↔
          (fun i : Fin n => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩) = k₀ n :=
        ⟨fun h => funext h, fun h i => congrFun h i⟩
      by_cases h : (fun i : Fin n => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩) = k₀ n
      · rw [ite_eq_left_iff.mpr fun hc => (hc (hiff.mpr h)).elim,
          ite_eq_left_iff.mpr fun hc => (hc h).elim]
      · rw [ite_eq_right_iff.mpr fun hc => (h (hiff.mp hc)).elim,
          ite_eq_right_iff.mpr fun hc => (h hc).elim]
    · simp [hfL]
  -- Step 5: Match the sum over `(rAnc, fAnc)` to `A.outputProb n (flatProdState E t m n β') (k₀ n)`
  dsimp only [N] at hprob_slice
  simp_rw [hprob_slice]
  let flatSlice (gAnc : Fin (L n) → Fin (a n) → Bool) : Qubits (t n * (n * m n * s n)) :=
    WithLp.toLp 2 fun x =>
      ∏ u : Fin (L n), (E.pureVec (β' u) n).ofLp
        ((splitBitsEquiv (s n) (a n)).symm (flatSlotsEquiv (t n) n (m n) (s n) x u, gAnc u))
  have hflat_decomp :
      flatProdState E t m n β' =
        ∑ gAnc : Fin (L n) → Fin (a n) → Bool, pureState (flatSlice gAnc) := by
    ext x y
    simp only [flatProdState_eq, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      piProdMatrix_apply, Matrix.sum_apply, pureState_apply, flatSlice]
    have hfac (u : Fin (L n)) :
        E.state (β' u) n (flatSlotsEquiv (t n) n (m n) (s n) x u)
          (flatSlotsEquiv (t n) n (m n) (s n) y u) =
        ∑ gu : Fin (a n) → Bool,
          (E.pureVec (β' u) n).ofLp
            ((splitBitsEquiv (s n) (a n)).symm (flatSlotsEquiv (t n) n (m n) (s n) x u, gu)) *
          star ((E.pureVec (β' u) n).ofLp
            ((splitBitsEquiv (s n) (a n)).symm (flatSlotsEquiv (t n) n (m n) (s n) y u, gu))) := by
      rw [EFIPair.state_eq, partialTraceSuffix_apply]; simp [pureState_apply]; rfl
    dsimp only [s, a] at hfac ⊢
    simp_rw [hfac]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun gAnc _ => ?_
    rw [Finset.prod_mul_distrib, Complex.star_def, map_prod (starRingEnd ℂ)]
    rfl
  rw [NonUniformQPTKeyAdversary.outputProb_eq_outputState, NonUniformQPTAdversary.outputState_eq,
    hflat_decomp, Matrix.mul_sum, Matrix.sum_mul]
  simp only [POVM.densityProb, Matrix.mul_sum, trace_sum, Complex.re_sum]
  have hA_slice (gAnc : Fin (L n) → Fin (a n) → Bool) :
      ((measPrefixPOVM (A.totalWires n) n (A.out_le n)).effect (k₀ n) *
          (A.execIsometry n * pureState (flatSlice gAnc) * (A.execIsometry n)ᴴ)).trace.re =
        ∑ w : Fin (A.totalWires n) → Bool,
          if (fun i : Fin n => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩) = k₀ n then
            ‖(A_out (Function.update gAnc lIdx (fun _ => false)) (gAnc lIdx)).ofLp w‖ ^ 2
          else 0 := by
    let outA : Qubits (A.totalWires n) :=
      A_out (Function.update gAnc lIdx (fun _ => false)) (gAnc lIdx)
    have hA_eq : WithLp.toLp 2 (A.execIsometry n *ᵥ (flatSlice gAnc).ofLp) = outA := by
      have hin_eq : WithLp.toLp 2 ((reindexMatrix
          (splitBitsEquiv (t n * (n * m n * s n)) (A.adviceWires n + A.ancWires n)).symm *
          appendPureIsometry (A.auxState n)) *ᵥ (flatSlice gAnc).ofLp) =
          A_state (Function.update gAnc lIdx (fun _ => false)) (gAnc lIdx) := by
        ext w
        rw [← Matrix.mulVec_mulVec]
        change (reindexMatrix _ *ᵥ (WithLp.toLp 2 (appendPureIsometry (A.auxState n) *ᵥ
          (flatSlice gAnc).ofLp)).ofLp) w = _
        rw [reindexMatrix_mulVec, Equiv.symm_symm, WithLp.ofLp_toLp, appendPureIsometry_mulVec]
        dsimp only [A_state, sdAState, flatSlice, slice, sdSlice]
        let p := splitBitsEquiv (t n * (n * m n * s n)) (A.adviceWires n + A.ancWires n) w
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ lIdx)]
        have hβl : β' lIdx = b := Function.update_self ..
        rw [hβl]
        have hprod : (∏ u ∈ Finset.univ.erase lIdx,
            (E.pureVec (β' u) n).ofLp ((splitBitsEquiv (s n) (a n)).symm
              (flatSlotsEquiv (t n) n (m n) (s n) p.1 u, gAnc u))) =
          ∏ u ∈ Finset.univ.erase lIdx,
            (E.pureVec (β n u) n).ofLp ((splitBitsEquiv (s n) (a n)).symm
              (flatSlotsEquiv (t n) n (m n) (s n) p.1 u,
                Function.update gAnc lIdx (fun _ => false) u)) := by
          refine Finset.prod_congr rfl fun u hu => ?_
          have hne := (Finset.mem_erase.mp hu).1
          simp [β', Function.update_of_ne hne]
        rw [hprod]
      ext w
      rw [NonUniformQPTAdversary.execIsometry_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      dsimp only [outA, A_out]
      rw [QGateCode.eval_eq_unitaryEquiv, unitaryEquiv_apply, ← hin_eq]
    have hconj : A.execIsometry n * pureState (flatSlice gAnc) * (A.execIsometry n)ᴴ =
        pureState outA := by
      ext w₁ w₂
      rw [← hA_eq]
      simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => by ring
    rw [hconj, ← POVM.densityProb, measPrefixPOVM_densityProb_pureState]
  have hRHS_sum :
      (∑ gAnc : Fin (L n) → Fin (a n) → Bool,
        ((measPrefixPOVM (A.totalWires n) (id n) (A.out_le n)).effect (k₀ n) *
          (A.execIsometry n * pureState (flatSlice gAnc) * (A.execIsometry n)ᴴ)).trace.re) =
      ∑ gAnc : Fin (L n) → Fin (a n) → Bool,
        ∑ w : Fin (A.totalWires n) → Bool,
          if (fun i : Fin n => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩) = k₀ n then
            ‖(A_out (Function.update gAnc lIdx (fun _ => false)) (gAnc lIdx)).ofLp w‖ ^ 2
          else 0 :=
    Finset.sum_congr rfl fun gAnc _ => hA_slice gAnc
  rw [hRHS_sum]
  let eF : (Fin (L n) → Fin (a n) → Bool) ≃
      ((Fin (a n) → Bool) × { f : Fin (L n) → Fin (a n) → Bool // f lIdx = fun _ => false }) :=
    { toFun := fun g => (g lIdx, ⟨Function.update g lIdx (fun _ => false), Function.update_self ..⟩)
      invFun := fun p => Function.update p.2.1 lIdx p.1
      left_inv := fun g => by
        funext u
        by_cases hu : u = lIdx
        · subst hu; simp
        · simp [Function.update_of_ne hu]
      right_inv := fun ⟨rAnc, ⟨fAnc, hf⟩⟩ => by
        refine Prod.ext (by simp) (Subtype.ext (funext fun u => ?_))
        by_cases hu : u = lIdx
        · subst hu; simp [hf]
        · simp [Function.update_of_ne hu] }
  rw [← eF.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rAnc _ => ?_
  have hsub_eq :
      (∑ y : { f : Fin (L n) → Fin (a n) → Bool // f lIdx = fun _ => false },
        ∑ w : Fin (A.totalWires n) → Bool,
          if (fun i : Fin n => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩) = k₀ n then
            ‖(A_out (Function.update (eF.symm (rAnc, y)) lIdx (fun _ => false))
              ((eF.symm (rAnc, y)) lIdx)).ofLp w‖ ^ 2
          else 0) =
      ∑ y : { f : Fin (L n) → Fin (a n) → Bool // f lIdx = fun _ => false },
        ∑ w : Fin (A.totalWires n) → Bool,
          if (fun i : Fin n => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩) = k₀ n then
            ‖(A_out y.1 rAnc).ofLp w‖ ^ 2
          else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hupd1 : Function.update (Function.update y.1 lIdx rAnc) lIdx (fun _ => false) = y.1 := by
      funext u
      by_cases hu : u = lIdx
      · subst hu; simp [y.2]
      · simp [Function.update_of_ne hu]
    have hupd2 : Function.update y.1 lIdx rAnc lIdx = rAnc := Function.update_self ..
    simp only [eF, Equiv.coe_fn_symm_mk, hupd1, hupd2]
  rw [hsub_eq, ← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun f : Fin (L n) → Fin (a n) → Bool =>
      f lIdx = fun _ => false)
    (fun f => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun fAnc => ∑ w : Fin (A.totalWires n) → Bool,
      if (fun i : Fin n => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.out_le n)⟩) = k₀ n then
        ‖(A_out fAnc rAnc).ofLp w‖ ^ 2
      else 0)


end SlotDist

end Papers.arxiv_2404_13699
